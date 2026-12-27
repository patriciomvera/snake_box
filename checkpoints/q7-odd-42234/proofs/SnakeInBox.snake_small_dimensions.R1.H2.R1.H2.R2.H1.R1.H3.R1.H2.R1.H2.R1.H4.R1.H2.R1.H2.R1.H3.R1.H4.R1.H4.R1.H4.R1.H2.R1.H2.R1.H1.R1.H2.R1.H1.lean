import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139104396091597) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 14630821978) (lf 125906229436579) (lf 125906229436579)) (lf 35738222026797) (lf 132505178595529)) (node (node (lf 1302663) (lf 132507192074449) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 12886089792) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9371810785588751483038) (lf 51133398212635)) (node (node (lf 7896026202252887867526) (lf 8658083905) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040452267) (lf 15704948842) (lf 16040452267) (lf 16040452267)) (lf 56630151028807) (lf 141302345490649)) (node (node (lf 4228128799) (lf 3211559) (lf 4228128799) (lf 4228128799)) (node (lf 105015777091751) (lf 131955757547606) (lf 105015777091751) (lf 105015777091751)) (lf 120410416439491) (lf 9076843046387410583718))) (node (node (node (lf 73733) (lf 62129856897103) (lf 73733) (lf 73733)) (node (lf 56628540137507) (lf 1187847) (lf 56628540137507) (lf 56628540137507)) (lf 139101174472877) (lf 14295793812)) (node (node (lf 1204243) (lf 9445818463007429755056) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 15704662122) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744825) (lf 53332690034767)) (node (node (lf 119307280507017) (lf 141304224555201) (lf 119307280507017) (lf 119307280507017)) (node (lf 91882494649641645356941328) (lf 139650191573046) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 127008023044291) (lf 15369789635)) (node (node (lf 14966579351) (lf 3195205) (lf 14966579351) (lf 14966579351)) (node (lf 9076653868811560468630) (lf 15436906598) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315497029) (lf 128108608659625))) (node (node (node (lf 1630343) (lf 132507192090831) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 13422878792) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356211743) (lf 999917878962077846)) (node (node (lf 99516339626131) (lf 141304224653501) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315267629) (lf 123155503644696) (lf 7315267629) (lf 7315267629)) (lf 4765294659) (lf 105785658228184424664121374)) (node (node (lf 10404224882845128286226) (lf 3178761) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12282405043) (lf 119859653066816) (lf 12282405043) (lf 12282405043)) (lf 128106595147973) (lf 128108474179749)) (node (node (lf 123705863954585) (lf 3285391) (lf 123705863954585) (lf 123705863954585)) (lf 101717107875993) (lf 6375989323) (lf 59930564976683))) (node (node (node (lf 9887797121271134814212) (lf 8855513644349823500462) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222823) (lf 16107233392) (lf 101716705222823) (lf 101716705222823)) (lf 140200686117051) (lf 119311441764553)) (node (node (lf 47830836371475) (lf 141304358953151) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288719403) (lf 15302197288) (lf 3288719403) (lf 3288719403)) (lf 117111747289283) (lf 140202699579551)) (node (node (lf 1286173) (lf 3227925) (lf 1286173) (lf 1286173)) (node (lf 103916265447573) (lf 16913072200) (lf 103916265447573) (lf 103916265447573)) (lf 8560262138234951729288) (lf 128108608643271)) (node (node (lf 11476967587) (lf 11275378728) (lf 11476967587) (lf 11476967587)) (lf 32989308600346) (lf 8781650092566125297862) (lf 1071985919098699946)))) (node (node (node (node (lf 9518817198302440767492) (lf 9298240007368016167116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 1867909) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187765) (lf 132506252353741)) (node (node (lf 1695903) (lf 141303419347153) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 1736849) (lf 1400875) (lf 1400875)) (lf 35738356260913) (lf 51683154018330)) (node (node (lf 18143619768329) (lf 8657969249) (lf 18143619768329) (lf 18143619768329)) (node (lf 8781505959783715651750) (lf 102266795671606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687948871) (lf 141302345490593)) (node (node (lf 4228112407) (lf 3195179) (lf 4228112407) (lf 4228112407)) (node (lf 135802102669479) (lf 15302606938) (lf 135802102669479) (lf 135802102669479)) (lf 981897982156300482) (lf 7584161895))) (node (node (node (lf 1122437) (lf 69826438324327) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 10201653272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7084401006900703232156) (lf 51682952798278)) (node (node (lf 10134659219) (lf 16510632114) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 2064529) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728441) (lf 69825498701911)) (node (node (lf 119307817394325) (lf 1157564759124213952) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751783081) (lf 117660227125306) (lf 106114751783081) (lf 106114751783081)) (lf 8486466154191170060422) (lf 15504007331)) (node (node (lf 35736342749209) (lf 3342663) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362543159) (lf 17047519358) (lf 4362543159) (lf 4362543159)) (lf 13758980293) (lf 132506789388489))) (node (node (node (lf 110512261243017) (lf 132507192058031) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 14362402902) (lf 1384489) (lf 1384489)) (lf 34638576148527) (lf 1108007568553853078)) (node (node (lf 117108525703317) (lf 140754468831420) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686315) (lf 131951596797976) (lf 11879686315) (lf 11879686315)) (lf 13624713411) (lf 123710025195679)) (node (node (lf 102814874558611) (lf 3195149) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550856883) (lf 128655746220096) (lf 12550856883) (lf 12550856883)) (lf 114912455614601) (lf 1044961022799544484)) (node (node (lf 123708011454621) (lf 3187075) (lf 123708011454621) (lf 123708011454621)) (lf 106115288604825) (lf 7449862223) (lf 495455339819909162))) (node (node (node (lf 1417373) (lf 1974385) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 17046757502) (lf 128105521160359) (lf 128105521160359)) (lf 140200686117039) (lf 119311441666201)) (node (node (lf 84023517546408279781031942) (lf 140204310388959) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3154468903) (lf 16912810024) (lf 3154468903) (lf 3154468903)) (lf 125907840344261) (lf 9371954918371161129118)) (node (node (lf 4093911069) (lf 3227927) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163571348) (lf 15034122336) (lf 846777897163571348) (lf 846777897163571348)) (lf 58829979623499) (lf 131407277777063)) (node (node (lf 12013854883) (lf 12214902838) (lf 12013854883) (lf 12013854883)) (lf 103916399648939) (lf 62127843434569) (lf 132507057873125)))) (node (node (node (node (lf 1204359) (lf 9298226494919463764140) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 15704563818) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 103916399665325) (lf 8855446076609906966672)) (node (node (lf 139273) (lf 141303419314353) (lf 139273) (lf 139273)) (node (lf 58827831861283) (lf 14630920282) (lf 58827831861283) (lf 58827831861283)) (lf 4722659250934311747632) (lf 122060489179290)) (node (node (lf 3246879172297385738248) (lf 141304359002353) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 62126769446959) (lf 117659958689846) (lf 62126769446959) (lf 62126769446959)) (lf 113812943986883) (lf 1153045214564909264)) (node (node (lf 10805829787) (lf 3211569) (lf 10805829787) (lf 10805829787)) (node (lf 105015642742935) (lf 16913219674) (lf 105015642742935) (lf 105015642742935)) (lf 1679437) (lf 7047274537))) (node (node (node (lf 1105927) (lf 69826438324271) (lf 1105927) (lf 1105927)) (node (lf 100617059377319) (lf 1474695) (lf 100617059377319) (lf 100617059377319)) (lf 9298010295745849426076) (lf 122610110881991)) (node (node (lf 12013723795) (lf 16577781975) (lf 12013723795) (lf 12013723795)) (node (lf 1053944578930204834) (lf 12080840728) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197630113) (lf 52232909938767)) (node (node (lf 7969714099905612644488) (lf 3187075) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132503030833321) (lf 126456320278586) (lf 132503030833321) (lf 132503030833321)) (lf 44535120453641) (lf 130307766132963)) (node (node (lf 53328528777241) (lf 3178833) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362543145) (lf 139653412798566) (lf 4362543145) (lf 4362543145)) (lf 15906480325) (lf 1080992019110461640))) (node (node (node (lf 237585) (lf 131407411994831) (lf 237585) (lf 237585)) (node (lf 3837138962656239321096) (lf 15033491552) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 69823216705567) (lf 5973401673)) (node (node (lf 7822122132367603810436) (lf 70377267904606) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879686309) (lf 100066832859176) (lf 11879686309) (lf 11879686309)) (lf 15235375299) (lf 140202833862863)) (node (node (lf 120407194820755) (lf 3162383) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550824083) (lf 14228717640) (lf 12550824083) (lf 12550824083)) (lf 128107132035269) (lf 61029942616103)) (node (node (lf 8265006124671624773776) (lf 1089543) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 864792845495894168) (lf 14966989007) (lf 130307900334251))) (node (node (node (lf 253969) (lf 62129722499121) (lf 253969) (lf 253969)) (node (lf 101716168319113) (lf 11275477032) (lf 101716168319113) (lf 101716168319113)) (lf 140200551866551) (lf 123709622395033)) (node (node (lf 100615985504407) (lf 1153061708850118878) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449600047) (lf 12886376512) (lf 7449600047) (lf 7449600047)) (lf 8412634141899923931268) (lf 53332690051105)) (node (node (lf 10537361557) (lf 3277083) (lf 10537361557) (lf 10537361557)) (node (lf 1499191) (lf 16107864176) (lf 1499191) (lf 1499191)) (lf 12175328513094859710530) (lf 131407143526599)) (node (node (lf 8338730055520019054755) (lf 12885991488) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911276699) (lf 62128917192781) (lf 139104127639781)))) (node (node (node (node (lf 1597587) (lf 69826572574827) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 2064517) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021021) (lf 14497259716)) (node (node (lf 1187977) (lf 9445818464107210014896) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 1867921) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421857) (lf 53332555816989)) (node (node (lf 84122774184073) (lf 141304358904001) (lf 84122774184073) (lf 84122774184073)) (node (lf 62126769446953) (lf 126456051843126) (lf 62126769446953) (lf 62126769446953)) (lf 127007486189767) (lf 9445746397715736690848)) (node (node (lf 10671579287) (lf 3277119) (lf 10671579287) (lf 10671579287)) (node (lf 9076653869361651925158) (lf 128657893703776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7315497035) (lf 62129453998121))) (node (node (node (lf 581639) (lf 110621361578709332567638062) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 12483354682) (lf 127005338427555) (lf 127005338427555)) (lf 35738356244527) (lf 119311441649815)) (node (node (lf 1243008891726479364) (lf 1056873) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4094009387) (lf 109961363914776) (lf 4094009387) (lf 4094009387)) (lf 9445602264933595480224) (lf 69825364451359)) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (node (lf 8855234388183685070992) (lf 139650460008506) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 3837319128084159971336) (lf 130307497681061)) (node (node (lf 87046200935750735069642768) (lf 3342685) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 101717107974313) (lf 16913399920) (lf 101717107974313) (lf 101717107974313)) (lf 5436465223) (lf 1080992018976014504))) (node (node (node (lf 368645) (lf 140203773452495) (lf 368645) (lf 368645)) (node (lf 97318121824421) (lf 15436144742) (lf 97318121824421) (lf 97318121824421)) (lf 96114251522628260181950494) (lf 53332287234073)) (node (node (lf 47830433718291) (lf 576530578674532414) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906218149) (lf 14228455464) (lf 15906218149) (lf 15906218149)) (lf 1459208065340948484) (lf 122610245099679)) (node (node (lf 981871590655615122) (lf 3293455) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996995749) (lf 15302459464) (lf 103915996995749) (lf 103915996995749)) (lf 128107668971721) (lf 57181517430822)) (node (node (lf 2617548835) (lf 1187973) (lf 2617548835) (lf 2617548835)) (lf 279256166205571098) (lf 16040714443) (lf 1071986469458690250))) (node (node (node (lf 9961593105864873607174) (lf 4722875450107657584688) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289417) (lf 12215001142) (lf 128104984289417) (lf 128104984289417)) (lf 140200551833759) (lf 1008925627905540248)) (node (node (lf 118209782145171) (lf 1148553160883421374) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819243183) (lf 14631207002) (lf 12819243183) (lf 12819243183)) (lf 1630279) (lf 4722803383716721393696)) (node (node (lf 12684861589) (lf 3195173) (lf 12684861589) (lf 12684861589)) (node (lf 34088619008038) (lf 123159664394326) (lf 34088619008038) (lf 34088619008038)) (lf 129206509478091) (lf 131407143297191)) (node (node (lf 99517145063587) (lf 1736837) (lf 99517145063587) (lf 99517145063587)) (lf 855787295844155546) (lf 101553901350691461298487312) (lf 139104127639725))))) (node (node (node (node (node (lf 286725) (lf 139104396091565) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 15033171973) (lf 99517413531813) (lf 99517413531813)) (lf 35738222026781) (lf 132506252353743)) (node (node (lf 1433735) (lf 132507192074417) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 13422362641) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371810785588483047582) (lf 52232909840411)) (node (node (lf 7896026205551489900678) (lf 70927023743073) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819226791) (lf 16107602032) (lf 12819226791) (lf 12819226791)) (lf 56630687899719) (lf 123710025179297)) (node (node (lf 6375612447) (lf 3227943) (lf 6375612447) (lf 6375612447)) (node (lf 105015777091735) (lf 16913186902) (lf 105015777091735) (lf 105015777091735)) (lf 129206509461699) (lf 9076870068535266164902))) (node (node (node (lf 172037) (lf 62129856897071) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 1105937) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472861) (lf 118761551593620)) (node (node (lf 1543675923) (lf 2023651) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 16107044881) (lf 102816082649251) (lf 102816082649251)) (lf 106115691323553) (lf 69825498701915)) (node (node (lf 119309428007063) (lf 141303419248833) (lf 119309428007063) (lf 119309428007063)) (node (lf 97318524526761) (lf 105565599039546) (lf 97318524526761) (lf 97318524526761)) (lf 127008023109831) (lf 15369789603)) (node (node (lf 14966841503) (lf 3342661) (lf 14966841503) (lf 14966841503)) (node (lf 1515577) (lf 15705342058) (lf 1515577) (lf 1515577)) (lf 7315628109) (lf 132506789404873))) (node (node (node (lf 1122313) (lf 132507192090799) (lf 1122313) (lf 1122313)) (node (lf 8486322021408760414342) (lf 1736711) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823350956087) (lf 1108007568621101206)) (node (node (lf 117108525670547) (lf 17181941996) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009381) (lf 15302066200) (lf 4094009381) (lf 4094009381)) (lf 5033730115) (lf 123710025195735)) (node (node (lf 10404368998033204142098) (lf 3211529) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550840499) (lf 123158187999296) (lf 12550840499) (lf 12550840499)) (lf 110514274869385) (lf 130307497435301)) (node (node (lf 123708011454623) (lf 3309935) (lf 123708011454623) (lf 123708011454623)) (lf 106115288703145) (lf 7449731147) (lf 61030076604459))) (node (node (node (lf 1286289) (lf 9372026984762365821102) (lf 1286289) (lf 1286289)) (node (lf 97318121824393) (lf 2064391) (lf 97318121824393) (lf 97318121824393)) (lf 106115691372719) (lf 119311441764505)) (node (node (lf 47832446984211) (lf 141304358887647) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288719399) (lf 126455112319016) (lf 3288719399) (lf 3288719399)) (lf 125907840311491) (lf 9371954918371161194702)) (node (node (lf 4093878299) (lf 3277077) (lf 4093878299) (lf 4093878299)) (node (lf 101716973625493) (lf 139651399532616) (lf 101716973625493) (lf 101716973625493)) (lf 8560262142083443769480) (lf 128108608643239)) (node (node (lf 12013838499) (lf 1474565) (lf 12013838499) (lf 12013838499)) (lf 34088820228122) (lf 1712209) (lf 1941613)))) (node (node (node (node (lf 1204357) (lf 9298240007368016167084) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 15435874309) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557187757) (lf 132506252353737)) (node (node (lf 1695919) (lf 141303419347121) (lf 1695919) (lf 1695919)) (node (lf 32438613270563) (lf 14362001425) (lf 32438613270563) (lf 32438613270563)) (lf 35738356162593) (lf 122610245001371)) (node (node (lf 31338296188951) (lf 8657969217) (lf 31338296188951) (lf 31338296188951)) (node (lf 1450033) (lf 105565330604086) (lf 1450033) (lf 1450033)) (lf 98530627489893313900199942) (lf 141302345441489)) (node (node (lf 6375596055) (lf 3260715) (lf 6375596055) (lf 6375596055)) (node (lf 135802102669463) (lf 126458467762266) (lf 135802102669463) (lf 135802102669463)) (lf 1053955576194228418) (lf 62129454243913))) (node (node (node (lf 1220741) (lf 61030076833871) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 11274616839) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401697964) (lf 51682952798230)) (node (node (lf 10403094675) (lf 17114783975) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 17046683665) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197728433) (lf 53332690001951)) (node (node (lf 119307280490633) (lf 1157564758318907584) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030849705) (lf 119859250413626) (lf 132503030849705) (lf 132503030849705)) (lf 8486466157489772093574) (lf 15772442819)) (node (node (lf 53328528793625) (lf 3195211) (lf 53328528793625) (lf 53328528793625)) (node (lf 3825655849) (lf 128658296356966) (lf 3825655849) (lf 3825655849)) (lf 15906480331) (lf 132506789388457))) (node (node (node (lf 6198790635083801870468) (lf 140203907735759) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 14630469639) (lf 57727649128487) (lf 57727649128487)) (lf 34638576148511) (lf 1777753)) (node (node (lf 117110136316053) (lf 16980476092) (lf 117110136316053) (lf 117110136316053)) (node (lf 11611234469) (lf 16912678936) (lf 11611234469) (lf 11611234469)) (lf 15235326147) (lf 123710025162959)) (node (node (lf 120407060603027) (lf 3244301) (lf 120407060603027) (lf 120407060603027)) (node (lf 12282388643) (lf 131954281152576) (lf 12282388643) (lf 12282388643)) (lf 128107668906183) (lf 1062975421309026468)) (node (node (lf 123708011454617) (lf 3219847) (lf 123708011454617) (lf 123708011454617)) (lf 864792845495992488) (lf 4058707078566841499718) (lf 60480320782378))) (node (node (node (lf 1679517) (lf 70926084202605) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 10200743953) (lf 101716705222821) (lf 101716705222821)) (lf 140200686117023) (lf 123709622493385)) (node (node (lf 87421443301523) (lf 140204310388927) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243499) (lf 139649252048936) (lf 4228243499) (lf 4228243499)) (lf 125908377215173) (lf 9371954918370892693662)) (node (node (lf 6241394717) (lf 3277079) (lf 6241394717) (lf 6241394717)) (node (lf 828761849185206420) (lf 1867988) (lf 828761849185206420) (lf 828761849185206420)) (lf 58829979639883) (lf 135805324288199)) (node (node (lf 15235080355) (lf 12482723845) (lf 15235080355) (lf 15235080355)) (lf 103916399648923) (lf 62128917192783) (lf 139104396091627)))) (node (node (node (node (lf 1335431) (lf 9298240007367613317292) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 16107044869) (lf 1368103) (lf 1368103)) (lf 103916399665309) (lf 8855446076609906933904)) (node (node (lf 270353) (lf 132506789224625) (lf 270353) (lf 270353)) (node (lf 10994520702001000833058) (lf 15033171985) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4722659250934311747616) (lf 14698496154)) (node (node (lf 3246879176145877778440) (lf 141304359002337) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 35737416605737) (lf 119858981978166) (lf 35737416605737) (lf 35737416605737)) (lf 118210990497987) (lf 1013431976446263456)) (node (node (lf 10805829783) (lf 3309873) (lf 10805829783) (lf 10805829783)) (node (lf 135802505322663) (lf 139652607492186) (lf 135802505322663) (lf 135802505322663)) (lf 5436448843) (lf 57731273269289))) (node (node (node (lf 73735) (lf 69826438291535) (lf 73735) (lf 73735)) (node (lf 127005338443943) (lf 12214255623) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808193998979228) (lf 135804653084887)) (node (node (lf 12013756563) (lf 16577781943) (lf 12013756563) (lf 12013756563)) (node (lf 1053944579064422562) (lf 100065759117336) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7121298999747529801888) (lf 69825364451415)) (node (node (lf 7969822186296669536392) (lf 3195139) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132504104607917) (lf 128655343566906) (lf 132504104607917) (lf 132504104607917)) (lf 3837319128084159971396) (lf 128108474425541)) (node (node (lf 53330676293661) (lf 3211601) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362543129) (lf 131957099724906) (lf 4362543129) (lf 4362543129)) (lf 1062963875027697860) (lf 1080992019110461608))) (node (node (node (lf 368657) (lf 131407411994799) (lf 368657) (lf 368657)) (node (lf 3837174991453258285064) (lf 1867783) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 69823216672815) (lf 48934106505241)) (node (node (lf 7822230220957683957892) (lf 70377267904574) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685025453) (lf 102265856147496) (lf 12685025453) (lf 12685025453)) (lf 1017924579749298371) (lf 140202833862815)) (node (node (lf 120409073901723) (lf 3211535) (lf 120409073901723) (lf 120409073901723)) (node (lf 6863008549520194945170) (lf 117661166649416) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 128107668906181) (lf 61029808136231)) (node (node (lf 8265006124671624741008) (lf 139269) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 864792845361676440) (lf 16040730831) (lf 130307900137643))) (node (node (node (lf 385041) (lf 4722875450107926216784) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 1474577) (lf 128105521160357) (lf 128105521160357)) (lf 140200551866543) (lf 1008925627905638600)) (node (node (lf 118208171548823) (lf 1153061708850118846) (lf 118208171548823) (lf 118208171548823)) (node (lf 4058562945784431853606) (lf 13423247432) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 8412670170696942895236) (lf 53332689952801)) (node (node (lf 12684861595) (lf 3178785) (lf 12684861595) (lf 12684861595)) (node (lf 34638441930791) (lf 2064596) (lf 34638441930791) (lf 34638441930791)) (lf 12175328519691929477186) (lf 131407143526567)) (node (node (lf 1351717) (lf 13422362629) (lf 1351717) (lf 1351717)) (lf 105015911211163) (lf 62128917192777) (lf 130307900350669)))) (node (node (node (node (lf 1597603) (lf 62129856929871) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 17046683653) (lf 30239724216359) (lf 30239724216359)) (lf 106115557138605) (lf 118761551593620)) (node (node (lf 1319057) (lf 8892402629997261095088) (lf 1319057) (lf 1319057)) (node (lf 129204361732267) (lf 15435874321) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744829) (lf 1567303803656044572)) (node (node (lf 101715094462613) (lf 141304358772929) (lf 101715094462613) (lf 101715094462613)) (node (lf 91880723694654925561987088) (lf 128655075131446) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127008023060679) (lf 1153045214162190496)) (node (node (lf 12819095707) (lf 3309887) (lf 12819095707) (lf 12819095707)) (node (lf 9076653869361651925142) (lf 131956428636256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 5436448837) (lf 7047028777))) (node (node (node (lf 1122439) (lf 110621361574202983892762670) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 12885426183) (lf 127005875298467) (lf 127005875298467)) (lf 35738356244511) (lf 135804653068487)) (node (node (lf 86321931657363) (lf 1056857) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234859) (lf 14228324376) (lf 7315234859) (lf 7315234859)) (lf 9445602264933327044768) (lf 69825364418639)) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (node (lf 8855301943827497320592) (lf 109964048269376) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 3837319128084159954952) (lf 125909316706469)) (node (node (lf 87046201075363972919820304) (lf 3277151) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 101717107974297) (lf 139654083887216) (lf 101717107974297) (lf 101717107974297)) (lf 6376005711) (lf 1925227))) (node (node (node (lf 630789) (lf 140203773452463) (lf 630789) (lf 630789)) (node (lf 101716168335525) (lf 15704342535) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405495) (lf 6510288921)) (node (node (lf 30238650343447) (lf 69826371108926) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906349229) (lf 117659019165736) (lf 15906349229) (lf 15906349229)) (lf 112713432342723) (lf 140202699612367)) (node (node (lf 981886983952629915) (lf 3326223) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103915996995733) (lf 126457259802696) (lf 103915996995733) (lf 103915996995733)) (lf 8560262142083443769540) (lf 495453140528185382)) (node (node (lf 2886000675) (lf 10200743941) (lf 2886000675) (lf 2886000675)) (lf 34088887476266) (lf 14966972615) (lf 1071986469458690218))) (node (node (node (lf 1302673) (lf 4722875449008145956912) (lf 1302673) (lf 1302673)) (node (lf 128105521160329) (lf 12482723857) (lf 128105521160329) (lf 128105521160329)) (lf 7084410014100092207262) (lf 1008925627771322520)) (node (node (lf 118209782210711) (lf 2105473) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040468655) (lf 15033860192) (lf 16040468655) (lf 16040468655)) (lf 47833655337027) (lf 4722803383716452892704)) (node (node (lf 846764701413228692) (lf 3227941) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 34088619008022) (lf 15302574166) (lf 34088619008022) (lf 34088619008022)) (lf 120410282221763) (lf 9076870068535266394310)) (node (node (lf 125905424130211) (lf 14362001413) (lf 125905424130211) (lf 125905424130211)) (lf 846779546229620890) (lf 114912858317001) (lf 139104396091621))))) (node (node (node (node (node (lf 548869) (lf 139104127590605) (lf 548869) (lf 548869)) (node (lf 125905692598437) (lf 15033475168) (lf 125905692598437) (lf 125905692598437)) (lf 1423171021246398492) (lf 123709085556937)) (node (node (lf 1695879) (lf 132507191877809) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 13422960712) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371806279240076607646) (lf 51683221266506)) (node (node (lf 7896026205551422750854) (lf 70927023743041) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040452263) (lf 2064564) (lf 16040452263) (lf 16040452263)) (lf 56630151012419) (lf 141302345490641)) (node (node (lf 2080595991) (lf 3260711) (lf 2080595991) (lf 2080595991)) (node (lf 135802505339063) (lf 139652339056726) (lf 135802505339063) (lf 135802505339063)) (lf 129207314800843) (lf 9076870067985174806694))) (node (node (node (lf 303109) (lf 69826572574799) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 1187975) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100905971885) (lf 1761367)) (node (node (lf 1812127763) (lf 2023603) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 16107315312) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744817) (lf 53332690034719)) (node (node (lf 88520954912905) (lf 1157564759124345056) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783085) (lf 109963645616186) (lf 106114751783085) (lf 106114751783085)) (lf 7896134315035445444742) (lf 15772475619)) (node (node (lf 8191210140627843104918) (lf 3162439) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35737953558569) (lf 16107995248) (lf 35737953558569) (lf 35737953558569)) (lf 3984911095072614334532) (lf 132506789404841))) (node (node (node (lf 40134926082057) (lf 140203907735783) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707362447494) (lf 1736839) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823350956079) (lf 1108004270018969750)) (node (node (lf 117110136283283) (lf 140754468831420) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315234853) (lf 126454038577176) (lf 7315234853) (lf 7315234853)) (lf 5033746499) (lf 123710025195727)) (node (node (lf 102815008792731) (lf 3227913) (lf 102815008792731) (lf 102815008792731)) (node (lf 12148170915) (lf 15302393920) (lf 12148170915) (lf 12148170915)) (lf 119311039013063) (lf 1062977070778040516)) (node (node (lf 106113677893785) (lf 3342703) (lf 106113677893785) (lf 106113677893785)) (lf 106115288703129) (lf 6375989319) (lf 60480388161610))) (node (node (node (lf 1417361) (lf 9372026984762097385646) (lf 1417361) (lf 1417361)) (node (lf 128104984289447) (lf 2064519) (lf 128104984289447) (lf 128104984289447)) (lf 106115691372703) (lf 123709622509769)) (node (node (lf 47832447049751) (lf 141304358887615) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228259887) (lf 128654135607336) (lf 4228259887) (lf 4228259887)) (lf 125908377182403) (lf 8265145767599913156766)) (node (node (lf 6241361947) (lf 3162391) (lf 6241361947) (lf 6241361947)) (node (lf 103915996881045) (lf 14363033686) (lf 103915996881045) (lf 103915996881045)) (lf 8560262142083443753096) (lf 135805726957799)) (node (node (lf 15235063971) (lf 1474693) (lf 15235063971) (lf 15235063971)) (lf 105016045559979) (lf 53331750412365) (lf 62129722712141)))) (node (node (node (node (lf 1335429) (lf 8855504637150434525356) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 15436128358) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557187741) (lf 8265082710607389065360)) (node (node (lf 927837191354318982) (lf 132507057660081) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831877675) (lf 14362484822) (lf 58827831877675) (lf 58827831877675)) (lf 35738221944865) (lf 14899962058)) (node (node (lf 48930482233367) (lf 8657838145) (lf 48930482233367) (lf 48930482233367)) (node (lf 35737416622121) (lf 109963377180726) (lf 35737416622121) (lf 35737416622121)) (lf 98531217821732469624815622) (lf 123709622460577)) (node (node (lf 6375858207) (lf 3309867) (lf 6375858207) (lf 6375858207)) (node (lf 105015642841255) (lf 128657491050586) (lf 105015642841255) (lf 105015642841255)) (lf 1053962173398221003) (lf 62129454243881))) (node (node (node (lf 1351813) (lf 61030076833839) (lf 1351813) (lf 1351813)) (node (lf 100616656707747) (lf 11275395112) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808194401697948) (lf 48384350666774)) (node (node (lf 12013707411) (lf 17114783959) (lf 12013707411) (lf 12013707411)) (node (lf 1053937981860438178) (lf 17046839422) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728417) (lf 69825498701903)) (node (node (lf 119309428007061) (lf 1157563658807279808) (lf 119309428007061) (lf 119309428007061)) (node (lf 132504104607919) (lf 123157785346106) (lf 132504104607919) (lf 132504104607919)) (lf 8486466157489704943750) (lf 15772442787)) (node (node (lf 53330676293663) (lf 3260747) (lf 53330676293663) (lf 53330676293663)) (node (lf 3825655833) (lf 131956831289446) (lf 3825655833) (lf 3825655833)) (lf 14027432133) (lf 128108474212521))) (node (node (node (lf 7379382255801213173892) (lf 140203907735727) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2066251531580122365960) (lf 14630838362) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 69823216705591) (lf 53332287348809)) (node (node (lf 117110136348821) (lf 2089087) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992683) (lf 139648178307096) (lf 12684992683) (lf 12684992683)) (lf 13624729795) (lf 140202833862871)) (node (node (lf 120409073885339) (lf 3260685) (lf 120409073885339) (lf 120409073885339)) (node (lf 12282388627) (lf 16913006656) (lf 12282388627) (lf 12282388627)) (lf 119310502125705) (lf 1062977070777794724)) (node (node (lf 7084274890716363292816) (lf 57349) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 864792845495992472) (lf 14027448523) (lf 131407546245323))) (node (node (node (lf 1679533) (lf 62129856946225) (lf 1679533) (lf 1679533)) (node (lf 97318121808009) (lf 10201735192) (lf 97318121808009) (lf 97318121808009)) (lf 105015911309487) (lf 123709622493337)) (node (node (lf 100615582834835) (lf 140204310257855) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243495) (lf 12215287862) (lf 4228243495) (lf 4228243495)) (lf 125908377247941) (lf 9371950412022486253726)) (node (node (lf 4093878293) (lf 3162395) (lf 4093878293) (lf 4093878293)) (node (lf 846776247694688404) (lf 15436775526) (lf 846776247694688404) (lf 846776247694688404)) (lf 58829979607107) (lf 135805324288167)) (node (node (lf 12013887651) (lf 12483338298) (lf 12013887651) (lf 12013887651)) (lf 103916399583387) (lf 53331750395977) (lf 132507057873101)))) (node (node (node (node (lf 1597575) (lf 1957999) (lf 1597575) (lf 1597575)) (node (lf 25841275035683) (lf 16107217008) (lf 25841275035683) (lf 25841275035683)) (lf 139100906021045) (lf 8855446076609772716176)) (node (node (lf 401425) (lf 141303419117745) (lf 401425) (lf 401425)) (node (lf 10994736874783114616866) (lf 15033573472) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4722659250934043246624) (lf 122060489179290)) (node (node (lf 3246879176145877762056) (lf 141304359002305) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 62125695672361) (lf 123157516910646) (lf 62125695672361) (lf 62125695672361)) (lf 127007083520195) (lf 1153045214564909216)) (node (node (lf 12819112095) (lf 3178813) (lf 12819112095) (lf 12819112095)) (node (lf 135801968320663) (lf 15302656096) (lf 135801968320663) (lf 135801968320663)) (lf 5167996997) (lf 7584161865))) (node (node (node (lf 188423) (lf 69826438291503) (lf 188423) (lf 188423)) (node (lf 127005875314855) (lf 12214919222) (lf 127005875314855) (lf 127005875314855)) (lf 1564735) (lf 122610110881943)) (node (node (lf 801725406134829203) (lf 16577650871) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1417261) (lf 102264782405656) (lf 1417261) (lf 1417261)) (lf 9445602264933595545776) (lf 52232909938719)) (node (node (lf 7969822190145161576584) (lf 3219847) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132504104607913) (lf 131953878499386) (lf 132504104607913) (lf 132504104607913)) (lf 3246987285079943315464) (lf 128108474425509)) (node (node (lf 53330676293657) (lf 3342673) (lf 53330676293657) (lf 53330676293657)) (node (lf 3825541145) (lf 16913350762) (lf 3825541145) (lf 3825541145)) (lf 1695823) (lf 1049465172316979368))) (node (node (node (lf 630801) (lf 140203773485263) (lf 630801) (lf 630801)) (node (lf 3837174995301750325256) (lf 1867911) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 69823216672799) (lf 5973401625)) (node (node (lf 1237015) (lf 70377267773502) (lf 1237015) (lf 1237015)) (node (lf 15906250925) (lf 105564391079976) (lf 15906250925) (lf 15906250925)) (lf 1613893) (lf 122610245099727)) (node (node (lf 120409073868947) (lf 3244303) (lf 120409073868947) (lf 120409073868947)) (node (lf 101716973740197) (lf 119860189937736) (lf 101716973740197) (lf 101716973740197)) (lf 119310502109321) (lf 60480119693382)) (node (node (lf 8265006124671490523280) (lf 1187845) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1531963) (lf 13893198023) (lf 131407411765419))) (node (node (node (lf 647185) (lf 4722875450107926216752) (lf 647185) (lf 647185)) (node (lf 128104447385737) (lf 1474705) (lf 128104447385737) (lf 128104447385737)) (lf 140200551866527) (lf 1008925627905638552)) (node (node (lf 118209782161559) (lf 1153061708849987774) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702699) (lf 1736884) (lf 11879702699) (lf 11879702699)) (lf 8412670172895966150788) (lf 53332555735073)) (node (node (lf 10805813397) (lf 3277089) (lf 10805813397) (lf 10805813397)) (node (lf 34638441930775) (lf 17047388286) (lf 34638441930775) (lf 34638441930775)) (lf 113813212455107) (lf 135805726941383)) (node (node (lf 1315075282931302404) (lf 13422862408) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 855787295844221098) (lf 101553310987325458780586000) (lf 130307900350637)))) (node (node (node (node (lf 873787397950718084) (lf 62129856929839) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 17046741118) (lf 56628003282983) (lf 56628003282983)) (lf 106115557138589) (lf 14497259668)) (node (node (lf 1450129) (lf 9445818464107209818288) (lf 1450129) (lf 1450129)) (node (lf 102815948431523) (lf 15436226662) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389105) (lf 1826911)) (node (node (lf 119307280507029) (lf 141304224686305) (lf 119307280507029) (lf 119307280507029)) (node (lf 91882494582086001678942224) (lf 131953610063926) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 118211393151171) (lf 15504023779)) (node (node (lf 14966579355) (lf 3350935) (lf 14966579355) (lf 14966579355)) (node (lf 9076626847213796245654) (lf 16913268832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241787981) (lf 132506789404901))) (node (node (node (lf 1237127) (lf 132507192090855) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 12886007872) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956091) (lf 122609976533143)) (node (node (lf 99516071190675) (lf 1056825) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703013) (lf 117657945423896) (lf 3288703013) (lf 3288703013)) (lf 9445602263833815416992) (lf 69825364418591)) (node (node (lf 50031738740763) (lf 3326211) (lf 50031738740763) (lf 50031738740763)) (node (lf 8855301943827497287824) (lf 14228652096) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 114912455614661) (lf 130307766132933)) (node (node (lf 106113677910173) (lf 3318163) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288719529) (lf 17047715966) (lf 106115288719529) (lf 106115288719529)) (lf 7449747535) (lf 61030211084363))) (node (node (node (lf 368669) (lf 9372026984762366017742) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 15704580202) (lf 92919941079177) (lf 92919941079177)) (lf 106115691405487) (lf 5973286937)) (node (node (lf 47830836387863) (lf 141304358953199) (lf 47830836387863) (lf 47830836387863)) (node (lf 8707709976289488486564) (lf 119858042454056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111478853827) (lf 140202699612319)) (node (node (lf 981886983818403986) (lf 3178773) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 99517816152213) (lf 128656283091016) (lf 99517816152213) (lf 99517816152213)) (lf 7969930299079227113608) (lf 60480052314150)) (node (node (lf 23092294615075) (lf 10201636888) (lf 23092294615075) (lf 23092294615075)) (lf 34088887476250) (lf 16040714439) (lf 1071986469458493610))) (node (node (node (lf 1433745) (lf 141303419363565) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 12483436602) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588751548590) (lf 1794139)) (node (node (lf 6715326495144419672198) (lf 8658083953) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11745452199) (lf 1867956) (lf 11745452199) (lf 11745452199)) (lf 56629748359235) (lf 4722803382616941264928)) (node (node (lf 1302559) (lf 3309861) (lf 1302559) (lf 1302559)) (node (lf 30790016876566) (lf 126458199326806) (lf 30790016876566) (lf 30790016876566)) (lf 129206375243971) (lf 9076870068535266394278)) (node (node (lf 99517413499043) (lf 14362386518) (lf 99517413499043) (lf 99517413499043)) (lf 855786745484361882) (lf 123709085573325) (lf 132507057823949))))) (node (node (node (node (node (lf 548899) (lf 139104127590573) (lf 548899) (lf 548899)) (node (lf 125906229469349) (lf 1867781) (lf 125906229469349) (lf 125906229469349)) (lf 1423172670715166748) (lf 132505178579145)) (node (node (lf 1433759) (lf 141303419347177) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 1736721) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1581121) (lf 51683221266458)) (node (node (lf 1253401) (lf 70927023611969) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 17047126142) (lf 16040583343) (lf 16040583343)) (lf 56630687883331) (lf 123710025113761)) (node (node (lf 4228112411) (lf 3162411) (lf 4228112411) (lf 4228112411)) (node (lf 101717107859607) (lf 123159932829786) (lf 101717107859607) (lf 101717107859607)) (lf 129207314768067) (lf 1908841))) (node (node (node (lf 565253) (lf 69826572574767) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 10200743943) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100905971869) (lf 52232641372183)) (node (node (lf 14295127719955) (lf 1859763) (lf 14295127719955) (lf 14295127719955)) (node (lf 129205167055019) (lf 2064401) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744801) (lf 53332690001999)) (node (node (lf 101715631349909) (lf 1157564759124345024) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030849709) (lf 14228602938) (lf 132503030849709) (lf 132503030849709)) (lf 8486430125394151096454) (lf 15504007363)) (node (node (lf 1318945) (lf 3227975) (lf 1318945) (lf 1318945)) (node (lf 35737953558553) (lf 2064612) (lf 35737953558553) (lf 35737953558553)) (lf 14027432139) (lf 128108608430249))) (node (node (node (lf 79790579942186610048679940) (lf 132507192058063) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 14362001415) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823350956063) (lf 9076798002144061472918)) (node (node (lf 99516339658901) (lf 17181941948) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315365933) (lf 128653061865496) (lf 7315365933) (lf 7315365933)) (lf 13356277955) (lf 140202833862875)) (node (node (lf 120407194837147) (lf 3178765) (lf 120407194837147) (lf 120407194837147)) (node (lf 12148170899) (lf 126456722931776) (lf 12148170899) (lf 12148170899)) (lf 128107132035271) (lf 1062977070778040484)) (node (node (lf 123705863938201) (lf 3252619) (lf 123705863938201) (lf 123705863938201)) (lf 101716973658265) (lf 7449731143) (lf 60480388161578))) (node (node (node (lf 1679505) (lf 9372022478413690945710) (lf 1679505) (lf 1679505)) (node (lf 101716168335497) (lf 17046683655) (lf 101716168335497) (lf 101716168335497)) (lf 140200686117047) (lf 123709622509721)) (node (node (lf 84022336846697872777953286) (lf 141304358756543) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449485359) (lf 131952670539816) (lf 7449485359) (lf 7449485359)) (lf 117111747322053) (lf 9371954918371161194654)) (node (node (lf 2214830101) (lf 3211543) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163571364) (lf 14631469146) (lf 846777897163571364) (lf 846777897163571364)) (lf 1663051) (lf 131407277777095)) (node (node (lf 11476983971) (lf 12214255621) (lf 11476983971) (lf 11476983971)) (lf 105016045559963) (lf 53331750412361) (lf 62129722712109)))) (node (node (node (node (lf 1597573) (lf 9298240007368015970476) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 15704342533) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472891) (lf 8855378520966094717072)) (node (node (lf 1187857) (lf 141303419314385) (lf 1187857) (lf 1187857)) (node (lf 58827831894059) (lf 14630469649) (lf 58827831894059) (lf 58827831894059)) (lf 70922862469153) (lf 14899962010)) (node (node (lf 3246879176145877778452) (lf 70926084087873) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 62125695688745) (lf 14228570166) (lf 62125695688745) (lf 62125695688745)) (lf 98531217821735768159698950) (lf 141302345441441)) (node (node (lf 3468267126628559306774) (lf 3178801) (lf 3468267126628559306774) (lf 3468267126628559306774)) (node (lf 105015642841239) (lf 131956025983066) (lf 105015642841239) (lf 105015642841239)) (lf 1053962173263995074) (lf 7047274569))) (node (node (node (lf 1613957) (lf 69826438324303) (lf 1613957) (lf 1613957)) (node (lf 127004935774371) (lf 1474567) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401632412) (lf 423386749323493398)) (node (node (lf 10403111059) (lf 17114783927) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064430763) (lf 92369177608216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197695649) (lf 69825498701855)) (node (node (lf 6789122479188201341064) (lf 3162371) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751766697) (lf 15302344762) (lf 106114751766697) (lf 106114751766697)) (lf 1646665) (lf 8634112179769926238370)) (node (node (lf 35736342732825) (lf 3342667) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737953443865) (lf 16913317990) (lf 35737953443865) (lf 35737953443865)) (lf 15906513101) (lf 132506789159081))) (node (node (node (lf 7379454313395251101828) (lf 140203773485287) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837174995301750325284) (lf 15033171975) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 69823216705583) (lf 6510288983)) (node (node (lf 6641530511650192507012) (lf 69826438225983) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906218155) (lf 12080971816) (lf 15906218155) (lf 15906218155)) (lf 15235342531) (lf 123710025162911)) (node (node (lf 102815008776339) (lf 3326221) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550824099) (lf 139650862661696) (lf 12550824099) (lf 12550824099)) (lf 119311039013061) (lf 1892455)) (node (node (lf 8264866511433774596240) (lf 1105925) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 833265998702641304) (lf 14027448519) (lf 131407546245291))) (node (node (node (lf 918828892453732484) (lf 62129856716849) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 11274616849) (lf 128104984289445) (lf 128104984289445)) (lf 105015911309471) (lf 119311307448473)) (node (node (lf 118207768879251) (lf 140203773386943) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468967) (lf 12483723322) (lf 7449468967) (lf 7449468967)) (lf 7822338331541218279556) (lf 1843297)) (node (node (lf 10805813403) (lf 3195163) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163456660) (lf 15705210986) (lf 846777897163456660) (lf 846777897163456660)) (lf 12175256455500821782594) (lf 128108608413863)) (node (node (lf 15235113123) (lf 12885426181) (lf 15235113123) (lf 15235113123)) (lf 105015911276715) (lf 62127843418185) (lf 132507057873069)))) (node (node (node (node (lf 1335443) (lf 62129856929895) (lf 1335443) (lf 1335443)) (node (lf 30239321546787) (lf 2064389) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021037) (lf 119311307415701)) (node (node (lf 663569) (lf 9445818464107210014928) (lf 663569) (lf 663569)) (node (lf 96218878664867) (lf 1867793) (lf 96218878664867) (lf 96218878664867)) (lf 4722659249834531618848) (lf 53332555817037)) (node (node (lf 88520954929301) (lf 141304358904033) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446957) (lf 15302311990) (lf 62126769446957) (lf 62126769446957)) (lf 118211393167559) (lf 1153045214564843680)) (node (node (lf 14966595743) (lf 3277117) (lf 14966595743) (lf 14966595743)) (node (lf 7010591510958326464662) (lf 126458870415456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6241755211) (lf 7584161833))) (node (node (node (lf 319495) (lf 110620845065368920025317422) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 12482723847) (lf 100617059360931) (lf 100617059360931)) (lf 35738356244535) (lf 135804250415303)) (node (node (lf 1220629) (lf 1144050110474928310) (lf 1220629) (lf 1220629)) (node (lf 3288703019) (lf 105563317338136) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595545760) (lf 69825364451407)) (node (node (lf 7969822190145161560200) (lf 3227907) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7084346957107568115856) (lf 16912957498) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 3837319124235667931144) (lf 130307497681093)) (node (node (lf 87045020344130017658339344) (lf 3178845) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288719541) (lf 139653681234026) (lf 106115288719541) (lf 106115288719541)) (lf 5436465227) (lf 1080992019110232232))) (node (node (node (lf 237573) (lf 140203773485231) (lf 237573) (lf 237573)) (node (lf 3837174995301750308872) (lf 15435874311) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 96111964126363120197550110) (lf 6510288969)) (node (node (lf 30238247673875) (lf 576530578674532414) (lf 30238247673875) (lf 30238247673875)) (node (lf 12684992677) (lf 109962437656616) (lf 12684992677) (lf 12684992677)) (lf 42336097181763) (lf 140202699612375)) (node (node (lf 837756402579759250) (lf 3260687) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101716973740181) (lf 123158724870216) (lf 101716973740181) (lf 101716973740181)) (lf 128106595131529) (lf 60480119693350)) (node (node (lf 1335331) (lf 1089553) (lf 1335331) (lf 1335331)) (lf 34638576050203) (lf 14966972619) (lf 129207851638955))) (node (node (node (lf 647215) (lf 4722875450107926020144) (lf 647215) (lf 647215)) (node (lf 128105521225897) (lf 12214255633) (lf 128105521225897) (lf 128105521225897)) (lf 140200551833775) (lf 977398781112287384)) (node (node (lf 100615985488019) (lf 1153061708313116862) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702695) (lf 14362771542) (lf 11879702695) (lf 11879702695)) (lf 8412670172896167501956) (lf 4722803383716721393744)) (node (node (lf 12684894365) (lf 3178789) (lf 12684894365) (lf 12684894365)) (node (lf 34638307581975) (lf 119861129461846) (lf 34638307581975) (lf 34638307581975)) (lf 120410416455883) (lf 135805726941351)) (node (node (lf 95119098552483) (lf 1736709) (lf 95119098552483) (lf 95119098552483)) (lf 855787295844221082) (lf 101553901283135817486237712) (lf 139104127639757)))) (node (node (node (node (lf 1089541) (lf 69826572574823) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 139271) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472885) (lf 118761551593620)) (node (node (lf 1712273) (lf 9445818464106941382832) (lf 1712273) (lf 1712273)) (node (lf 129204227498147) (lf 15704342545) (lf 129204227498147) (lf 129204227498147)) (lf 106115691389089) (lf 53332690034775)) (node (node (lf 101715631349911) (lf 141304224686273) (lf 101715631349911) (lf 101715631349911)) (node (lf 91882494649641645491191824) (lf 16912924726) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 127007486173379) (lf 15772459235)) (node (node (lf 12819095703) (lf 3178821) (lf 12819095703) (lf 12819095703)) (node (lf 9076653869361651826838) (lf 139653010145376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7315529805) (lf 128108608659657))) (node (node (node (lf 1368199) (lf 140203907735787) (lf 1368199) (lf 1368199)) (node (lf 6715398561535624495238) (lf 13422362631) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356211759) (lf 1108007568621101254)) (node (node (lf 117108257235091) (lf 860217) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094042157) (lf 119856968712216) (lf 4094042157) (lf 4094042157)) (lf 1597507) (lf 105784551419033653416149022)) (node (node (lf 50031738707987) (lf 3350935) (lf 50031738707987) (lf 50031738707987)) (node (lf 8855301943827363070096) (lf 117660629778496) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 119310502125765) (lf 130307766132901)) (node (node (lf 106113677910169) (lf 3342687) (lf 106113677910169) (lf 106113677910169)) (lf 106115288719513) (lf 5302214727) (lf 61030211084331))) (node (node (node (lf 630813) (lf 9372026984762366017710) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 16107044871) (lf 128104447402149) (lf 128104447402149)) (lf 106115691405471) (lf 123709622509781)) (node (node (lf 47832447000599) (lf 141304358953183) (lf 47832447000599) (lf 47832447000599)) (node (lf 1433647) (lf 123156577386536) (lf 1433647) (lf 1433647)) (lf 125907571876035) (lf 140202699579599)) (node (node (lf 981886983952621714) (lf 3195157) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916265447589) (lf 131954818023496) (lf 103916265447589) (lf 103916265447589)) (lf 8560226109437932765320) (lf 131407277777123)) (node (node (lf 11208532131) (lf 11274616837) (lf 11208532131) (lf 11208532131)) (lf 279256166205571098) (lf 16040845519) (lf 1062978719843958954))) (node (node (node (lf 1695889) (lf 141303419363561) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 12885426193) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371810785588751548574) (lf 52233044189259)) (node (node (lf 7895918115861830975622) (lf 8658083937) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226795) (lf 15436513382) (lf 12819226795) (lf 12819226795)) (lf 47834058006599) (lf 123710025179345)) (node (node (lf 2214846487) (lf 3162407) (lf 2214846487) (lf 2214846487)) (node (lf 279253966913847318) (lf 128657222615126) (lf 279253966913847318) (lf 279253966913847318)) (lf 129207314784459) (lf 8781695141208057757862)) (node (node (lf 125905692565667) (lf 14630469637) (lf 125905692565667) (lf 125905692565667)) (lf 1548349) (lf 123709085573321) (lf 132507057823917))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c012802104ae172c06f89e7021a069c0c2813901aa27544e7805713a6000c00089cd05c6092c4f58141069225bc49a895312ce260403c82290b6a016c62f8c4d036a27fc5078a030ae60ff4153808d0d9206922b9c9d5139e11bc236808c84970b8c2e580df13ce092c086818501aa015c4e98003000227342b9807912a2254c4aa8931126a24e44b98c5312de260c0a1822918e2084c02b89d313de06ec34f86290ea6234450d88af08ce0e7c49dc3b713c515ce0c28c5718e2016e171818500b6016402b89d3000a000462f814312da25bc4b88931126a24ec4b9898f12ce26044d681bb063e3134410857317b5315e17189e70426015c0018001139a282c11488b312fe26044988935131e314c4b781430d6218a462884f90b72171c4f988d11436315c18c8a130f4621143c14c5780b2274c4f7831f10e6285c4c2c7e312cb245446145cb84960434085818501aa015c00089cd18ae03a44b2896712d225ac4988935127224ec4b78955130a05042e5814298e727cc636c51b0a19172e4fd89e7116a274c0128021139a31b410e807904ae263c4b98c5318a227cc2e58c71891631c22e5c05900ae274c0dd831f0d4220842f586f70d02172c4fb84f90a1931c624683da98df13ac2b24c6d804a008400189cd04520b8c12b4c5781aa0614086821b043e282c4fd848f13e631444e98027004200144e6807912aa24e44d3850f0a6d313e3f888c4891f22c4627424b8496315c3c8810b091d315e125818505d2084c086810b00ae274c0018001139a282c62b89e7045222cc4c08983130a24d449c893b12de25544b5814300f203a4358848f18cf1e1c503871d0f0213e43144c579416084c08580df13f6123c625c78711621e6c50389f30e3a262e28d8780891f0094010825687af271c4d3424b830a0ba462583d70426043406a805900ae274c0018001139a262c0a1824b13ce315c4fd848f18be01e44a989351312319c14a4c6b8a0614da633c9d3139a01e44a8893113c60d046298a07142e319c1ce88af143631a641488d298cf0edc4f781b50632280c632ca1318c71fec630c91d1185317e35885090c51123e4f382e90426274c00189cd141608a4459897f130624c449c895500f216d4358848e98b71f8c3e2448f93aa273c62989e306820e8446a848e98af279c174821301aa01644e980030002273431288b501d225944b3896912d624c449a8939127626244aa8985052a01e411485b5105627544e78c5313c60d041d088d3091f286c23c84770119092e02b818500020ba4625898b0286092c1eb810d01aa274c0138021000a273406f821f13f6282c45889e3091e01e44aa8939134e143c29b89f3189f146c4d2c9f70a1b1984322448f81be27ec10f8a0b1162092c1748213021a035402c8003091e283c14a8725130e24c46298c5113e6146c62d878511aa213c50d448f81be087c125830b042604340d380d518ae24c44d28c4f091e27bc2868c5d98a227ca286c56b13f6282c4588005139a14bc28d850d18b631742e588db18be286a627c56b13f6282c458830b034e00144e68c5113e6143428d8c5b11aa286c62e85cb18be313c4f74c5f8bc6317c50185eb142624643d18845113d317e48d86650d9a1c6262ec81510361e0c3d18a1298b71a7435086470cca280a628c0270042314262cc41f0979262e12582e900b2274c00189cd12da25bc4b88931126a24ec4a989671302262c03c829513c6313462bc24b0426043406a80270042037c10f89fb1416315c62889f298af22c44c789730a36314c62b8319189e284c40a87a30f05315e02c805713a627bc0dd831f0bd6206c4398bf50fc6286c50b891518ab107c4624c53931e25cc02c805713a6123c0dd8909063d314629b85b90a75313e0da848f14062fd43328a1b0d9a191a626c0030002273407482290a1220ac3aa4c4b80b2015c001800102820a4c4b889c113153126276861706da1074623c41b00dd31163a487470b621ffc0374c438e921d1c2d884ee987b177461e4c4190b617740464c3f85521f8261ec307011930ee2d582cf00dd30e640b8b96986f16ac4614c3587d61a3a619c29907f130c639188a8985f212c48888f0985b03940718bec9857205c4394c29915a11d437088f8984f068c3474c2582aa1a3a611c45f07ed308606f837a983f087c1bc4c1d918a23744544c1b9156306639288a8982f10645ff4c158fb61f8416d85ab00dd304e33486449823254c607c061129324d44a44c0d84660c22605c8170ead24be497800898131cac2c387de980f0024030892f1392251a602c951139226c2601c4f90c9618a2600c5030ea92ffe3fc87f700dd2ff62c28bfb8db61a325fcc34308120fda5fbc8a7114a2f8a5fac44d11a52fce28d863e97e314445f7c58109a52fb6110822317d7002403c89331396254a5f4c95300f12f9e26584c90fb12f9607a864497c708d43c04be18e421c8c00e8bdf818a18725eec0cb0c3d2f6e28486a70bd6172a5ecc2070e912f5e57f878916052f3e5e38bc9179e081c5eacb0b17a70ec45684bd196da1e245b84bcf97920eac1d4820715a92f363258bc10c3213ac5e5cbcb16f2195c5a94bcb8c9e19445ab4bc987460d9c5e3caed07522bc25e2cba10f122e925e1cb7b0c9e2e525e0cb650c9e2da25dfc02b015605c40ab807b00dd) (q (ReplayFast.packedGroup 6 0x24ee02b8185000227341ba837101d225a449c895513f622d400180d512762f6e21a8c8b07460e6c1a089e292a7146c3bd493b91f622d44ea89cf13a627344b783b50766277c4f189ef021a08d411889811416119c2328a1b011a16d403c883511a5015e0008185139a0dd41b880e912d224e44aa89fb116a03544ea89cf13a6192c32d865d12a627dc50189f31436143428d86430bb6144c50586cf17b6023416f8079106632ac21a8057073624ec4f74cab8c9622d4321869d12a6236c50d4c9f86060232648c4f90ea90dd64fd8003004600844f38c9113de327c1ba8c93022932a62de88d0994b1a744684ca18d86190a49ac935140d327e0018ca31942035432d865d140627cc64f864b11763292653c80300dd329664c88b114162354469869d103e284c30587109943000c6508ca3875a25ba650c65b1406248450b4c9f92a6286a64ec4eb0e911d76414875c9937139c30c4c91992632424b6c9c912d932663218c978d3a2352649c64b0cba27dc64989f2992b0d0c1fb4c938c3213ac5034953915a196c4fb8953140532464f383a71917000c4b7c02300420452285c8d50b92234a203c9cb12dd000e06a850b01be000c2034c898692322a203c9ef13ce069c6448a03080e10d42338a1b191f1aa447f88d4991b15d4269440793de279c50b89d513c6107c1a083b7080e12cc1b38397123e0bdc16882590671322e20783f6991327bc50b892113c6321e20f88c6990b18a42e388d099071acc46a4407883e0edc25b424d866a12ea085c9eb08e2286a001c1b51406142c06f89e70006042c09c80d5080e10d463b824d13c6285c50d88a5087a27ac640c41507ed31fe1a4839a98fb13b43108c7b86ca1d2a632c7890ead101e2858139036a280c63b84071435093650b8a070ea2277c1268c6498f31fec461424d804a008418c824c98ef275400f8a0713c6285c489805b918e230c212842700b5319e27086188a17142c21a89fb027203544fb89e3142e319c4f7841f18ea286c5fc89eb089a279c45a898098eb24544634c71900e01ba633c9fb01aa06d402b8a0314363176456895280af061402b8001139a10f4221814101d225bc4e5896698af21144794c538a421922628c46117f1142e4fd8003021603541bc89e7116a142c5058a0713c6313638e8be1868222a24d3c8ff134b1a8c46a4995836a240450188d50cbe1a74321498186820edc1cd49538cbe1b34321450b93f6009401089530a16277a4a9c8b50ea327544e7801f140e27dc4f18a1706820ee40868207045a0d9c1b58425084e0314037801d09da2014390874a8a171e44129448f8db21922113c3350979016e402806e8007035402d800301be089c4f389df042610d44f1834107720e5a113c9e713be084c11344079202235434e86b30d1e27fa113c407141622cc113440793aa007c4f18a0706820ee4086820706d6228c4578367143605e402c8a130f563112001c05b13be084c06a89fb091e000c4fd805b06ee277c20388b10ea2282a203c78713be084c0838751080e282c2858a0b0f0e084c3c0877d0a3620544f98795142621144c047518f0e084c08387510f121e3c50989f312a6101e20389ee930710840374953834e06d450186650c16254c38c86cd1303312c50d495391f6245c4698a1a800727ec02d89df04260354001848f93ce22d4113c9e3021b0d041dc839c8007016c086818501aa0ddc4fd8107004e008400181b51406089c45888ad1416286c4808a0711a61d4c29b893513e5089e4ef89fb020e000c0da8a03044e084c2478a0712a6273c4fb865f0c861914365852712ff139430c495393f6281c0da8a03126b19944fb824b89d61862113c227116222b45058a1b00b2092a113c0270042089c5058a070f5a1eac4f98a1300b2286c366853709f21922001c9fb13be084c4f78003116222b45058a1b140e016450987ab080d016647e8005903e234a001c9ef13be084c02b8001000605044b7893512a6101c4e989cd000a089c03c82231415000e4f789df0426000c02c840793aa273c00f8407140e27dc4f18a17009a081c1e189a4891f009c010848f13e614dc27c87810a171c745034407940e278c10383c3050501664ef89d3139a00141138a0b044601e44a88931132a0162125ca130f56281a02cc05900ae101c1ed42278f42281a002c97f18b9000e4f789fb13be084c4ea89cf00b2015c4e9801f000a000c4e682e913c60f0c125898100f225444a98955126224d449c89731312260c4d381bb052a089c503820717c209fc1418335009a284c29788170a161d525f0c7ad0f5627cc50989090be6205c43c49a589d6107c3a488a706cd26064f189df18a227cc4bf8980930f1b5c3244981939e007c50389f7040e19842758be10e9125fe3d68a068ae714043aa424b85d201644e98003139a0c6c4c7893112a225fc4c38079044e0a54415875509f214044d289f280b704340c280d500b6092c06f89e70f0e084c4ea89cf0f2e1e443cd8a131416281c4f988b30e3a1e043be85150a3220544228849011a286c2b9898105da2f6c1d0846513de312e48088d297b7273c00f89ad869a0d2c00e498193a6000c4e68079045225542e5c9c7130515ce3c88a0b0f2e284c4f388b30f0e084c503871d0efa211450d86bb18cd092e02d821313f61e446258a0a80b7) (ReplayFast.packedGroup 6 0x36ae45588f09b531a7c6ab4da78ff635126afc09f013a1e1c6af4da5905223426d1c44d11a9368648a8ce89b3f027404d8435086e12ec5404d9d8d3e18aa6cdc55d150936661b4836d040e0f426cbc0d506f536563a2876709a5364e45686429a7734ec1bd4d9191d21f626c7c0cb026d363621a88d49b17027404d89151a2536261a588a89b0f205c3aa4c3f8e5a30fa6c2c9090be6195c37b4d8387fe1f8c4624d819b0212526bfc4351afe21d26c0c4351aff20544794d7d8a42134a6bdc0c506d935e610387b69aef03d466f4d5d8cb635726bac3cb01960f426b2cd65115135ce40f88d09ae3087c3ab4d6f8be61bda6b6c09b013203d41df81349ad71c943ec4c59813a026c1d183a918b22a026b4c0f50269359e09681230169359600b80190e5d358e26784cb0abd358609a8a6c9abf22843fd8a989abb06d437c4d5b863209526acc0d50c55355e06f862a9aab0c6443a4d538d8e1c5a6a8c81911a11d4648387509a9f0ffc4654d4d84761e126a5c23b0f0135260da8cc09a8f162c34a4d45922223124c3c8ad130d350e48888c29a831cbc4544d3f90521d5269ec6a911a134ee06f8a6c9a7317cc4394d37921e17cc43d4d358a061d62699c8290ead34c61db84bc9a5f037c6944d2d8136026403d8a2501960dac097834706820412695c21f0eb134a621b837a9a4f0d141a3801c9a4b23041fa4933939624ca691c1b5092d34860d98c11982201e268fc7cb0f8e16642b74d1d9052277a68dc1b50df534661098756928f251c0304d178d3a1a8c3468a90926310d41fa492f926224ba68ac5030c51344e23384ba906f01e441b8959137a270a688c28d05221a1c342813b027e15b42b48c0691af241421e88d6885b13242d484f4885710b4034842a9a1f077c1c3836a99e3247c6784bdb8c122f6a686c0b101f9342e1de8d09846a0a124c1c4231305341e2d785ad0e89341611c87809a07212411c877c9a030ef41cc4cfd99fa33fe40288c299fb31c44614cfb986e162267cc8f111ea11ac61e4ccd8a46333267bcba516b21e645704cf59092227a677c8c3100a201c6774cf38e3a1d22678c8c310062004677c06f0846231a2a2c6430a8a1922676c5d90b9a227a675c84b0c02227a674c46711e9339e1e481cb02693396338871899c7107c1b44ce18a321dea66fc6630c893376365871099b70cd425a4cd989be1d2266bc32f050d3356115828299a708b41ce4cd18a3e1e14667c81511a5191e36585170c8d3336423877a99931f8c3a24cb3902a2342658c2130f09324e27c8784991f13ac3114a13889a015a4efc44311a52666109839c8ea31aa422bc44311a9042e18c82568003042c06f89e7196200044f1405b80f2115c4ab89c1133100060008c930216037c3a8805b13de279c45289d5003e0edc50389f7142e107c1b48367019a082403788051195016e4f189e7115e286c4528a07142e016c4ef83b9040e0d9c1ff841513d610f41ee47518216037c4f380d50ea227bc5098a1b08ce32ca509c9ef13aa273c00f8a0713ee278c50b834113020edc20f843508c611941ce836906ce023406680c503be0824647801d00de280c27188050aea17f42d947518216037c4f38c9301aa1d4450389e3142e277c02dc9d5003e33245018a1300b5332e3598ca9887a2352509c91d19521e5c5094cc98046008463b4cc7884a2312651c427084a328a639c789180124d638f88a8821727ec06a89d5139e007c4f1893513ce22d41a0810b13de26041db846308ca0e740468751140e27dc50b841f06d20d9c06680c50412080400e806f04821c9c28e84e31919265610387ab0e3e1fa43a3410b93c624d44f3834113f622d4649800101aa0094011802107661d444fb89df18e6095c129811509161234109899507ba042c1d04ca987660094011802104ae045418c81b5142624745014c738f221e6c639496f8b7632a249ac9e3192625bc49a89ef190e285a662c3c30499089e1e1822699472004037493593f6275450389f7142e328c0d381b5140624d432f87150e36186446186cb09da1fec3074c77836a04524b7c9e313f6324c06a88fb12de27bc50b89151242247c50d8a03142631dc4588a0b103e1e2402c83770ead31de1d68c7698e731cc5054c778046008408a8c7711aa2344226881f103227ac5058a0f0686306265dc02700421e5465d4cc3868610241b34c8b87860cd42594c77804e008434e86f313ee190c324866109f2322a4b7c9fb01aa285c4fb896f036a280c63b891d1436284c2218059141622c44ca496f875a324c4b7495b937e24fe03c893f12b533062f986fa997f055434a4cbd898e149a65dc5f30a7532e60aa83fc996f103c4634cb58ffa01ba659c98113c5000e41988d08003000c00080df13ce19544b78cb1876a0ecc4ef89e313de0d041d18a07142e081c653c41f06cd31fe275874497b71ff445049d39002329a4e6c8af08ce260249dc45b18fd24e611a877c86eb0d2423883f680af1aa446a40018006061406a8001139a27ec1ba8371116a03a44b4893912aa015c49d8bdb116a27544e789d3139a25bc1d183b50766277c4f189ef021a08d411883411302282c2338465143602342da8079106a234c47f88fd142e280c509841f0d96180c19a83670c92097c657c5dd113d32b636f8cab90b223c2645c53513e5))) (q (q (ReplayFast.packedGroup 6 0x724bdc9cf00390216042801c807b00f400e4061933a0182004c99d001101e64de8078929b27044a6493d938224f249bc9c7126d25e64e3897a92d3271c4b44961938e25824a2c9c71289257e4e589aa92b3272c4c44957939625e24a7c9cb12bd01e64ac8078929b255c03c4061929e01824a5c94b00c124f64a68060801324f40044937926e0022762c789142a1e1c3c88ae7040e1e3c5af84eb0e921c845308723003a3afe06286209d0f0eb46104c49805e31226cac7271b2930b601a8c2c97db00dc5f64e2b808238aa6b2c0b31ac937ae00a8dea9abb24346ae4cf9808233e271dc71f1d0d328e3fd8ca29a1f0d2c6874d1d92023472719c81718e5315e4558c569c3b0d2c7194d5f916638ea682c3bf1c3932061a18c80989b22cc6264d039222357a65dc7291a0531063948d048a1f195c65d43218082310218fc095063d0c7604a831c8637025419041b7812606da0ddc093037506e604981b88173008c05c41f5812a0c6a012c02503e903a601a80e881cf00d40734225806e0892114c0370451136601c850e804f009c26c45f5812e17d2023c021008d17e604b85f88bef025c2fb4e678596399a720c09d1d7d386e1e18e409b43027c70d4cbd808232f2686c8af1b4131b601e8d0c8c2b22c46364613813e184a296c0410a59149602085248a530104294452b808214aa293c0410a4d13ce01784f2809f00ec0274611813e1852306c09f0c19183e04f8610819f027c307402b8056033a068c02b01a1034e01580d28673027419c4337813a0cda19ec09d06790cfe04e833e839b026c0e641d38136074a025c03b0095075604d81d4809b00ec02641cf8136073a61ec041187903f601e80fc81ff00f407f4103807a040a080c03d0201091601f8244847f00fc11f4105807a0412277c02f09dd0cee04e833a842300b410841d181360742121c03f0485091e01f8246848300fc12044f5805e13d2278c02f09e113de01784f6841f00b4107420d805a0832105c02d0415391e04d8e469c1716a4705442d805e10b2761c1f904060ab2760c6551aad3afe164833a9d7b1c7c3f987469d7701b42194eb9809204d275bcb6f1d6b20644694eb38b0a1a32758c5230f093abe2818dcc9d5b1fac4624eab8bbe174444f4ea99132174c4504ea7886a234a752c5850e4a21443ec4ea38e4a1e12750c5850bc13a7e26387809d3b012409b4ccd9162333274dc6b311a1254e45889529d331fec5b94e978fa61a4a74ac8b111513a4e10287469d230a243e34e8f82de12da746c8ab11e53a2e26f84d29d1313a43a64e878fe61f642d487449d0b06741fb4e838fda1fbc0374e818fc621d273fc2a107e925464a880789cfb0b3c1564e7b8da223da73cc8ad0d9a23d273bc5390a76130426c4e7585e20bbc1bc4e738d5e2352738c1e107e939be26a85329cdb1a8c6a84e439c860f0c57a4e6b9bea0df2499c9330011264634e864892930c6c0308949132139a617282e306f126864e589a09ccf07841074e65809204ba731c1e903ce0fd2730c8a70e3e1c8c72fc2ad07e9397627c877a9cb7037c55d4e59909e23e272bc81511f1395617e83fc9ca708843ab4e518d3a35445b74c05980a01e2727c2a907e9393626f87449bcb0d446f24e4b8a2618fa724c6d711f1391e0c8816f039d3916491860b113d390e5b58af51c83081c6614e3f89d21d1271ec3fd07ea05cc60a4cb58fc621ea405c7ff19692026404806d101538ee11a83989c7311341ee4e3797ea234c71ac43d161538ce11d83a088ff01ac034880c88fb1a3416d8173186e01ba1cfc47f010e11f21cbc39f114a0e5a49cc8b3127138c635e88d49a971ca44598d4a9c5f037c329862c9c5b044408781b515be01145ab4e2b8a4a173c2ee889a9c530c041564e278d4e1bec2dc86289c4b12a424d83989c4701ac03684289c43068c2404e1f86d60d9c0bc80d09c3b1194078839a9887310c01787489c3716bc3064e19886e0de264fc03f193d385e4268e1588e623ca709c32b109a227a708c2d30851383e23c86e111e938360cf86489bb700644e4c01b1bb525464e489509c1713242c54e09805605e44e94ca39412328c57e4e07805600bc3104d8b91f223c4230892c92d701e40738957138225aa62cc915074631646c58a789c0b11c41d04e03863221ea6cdc09f013213e42818d9a9c030d241d04d2793b228946934dff909e23c26fec349115137ee18c84949bbf19846ef4df9905235c26fbc4f91beb03543244df3840e1d2a3ebc7d707f937c640f8819153a1c945504def840e09f26cfc44d1b3e10dc5568915150137b60598156935b276451289ac9bd722c400c852101fa19226f4c81510e5379e4ec8a251a4e22a26f2c0af07ed378e21a84949bc3205c5504ddf91622fca6d5c911108a36aa6eec09f0132289403f85630aca13742964ddb86a622a26b7c64d1add376602282529baf011429b4dd5808a135429b4dd38d3e193c3144c6f813e02646374dd18a06373e2f985329b9b1acc3144dcb868e22a26e4c6a311fe23426e3c6a311a1371627c8dc3915a18fa6e0ca8d0cbe2a226dfc71d040e1e843a44dbd887a234a6ddc8ad11e136e621a80589af335e43a54db78f421d126dac37b185a0de262ccc5914e925564aa80789b67140c3164db18f1e30026d7c79d0e8936b653a83c51501) (ReplayFast.packedGroup 6 0x17c42d088729ef307cc7bc4ff789f618a27fac4eb1fe7198430c4ff18e3a1eda7f7c6630c393fb617282549f933f240dc4feb8b4621ca7f4c5a90d253f9e7a48a8a8bd7025c2f54fe5869a0d2c4f64fe39dae1a4a7f0c04f026d3f7e2ea858a9f973f2c3464fdd8fd21d127edc74b140a1f7a7ecc34d115135de45a8d769faf1e7438e87fb0e8d3f3634c8fcc9fab19342f98d6f02d61bea2f7c5ef0fca21ca7e9c34b1fa31cb44544fcf85120f6a7e6c13b0d0d324e1098c929f97067434941b7836e3f264a689749f8f1bec2ce86f89f8b08f43c24fc381aa04427e0c23707313efe0b880ab00553ef60228f538a723d4c29d4f1d807200cc78e8a3e9f771e7c4a94fb98fe2232a7dbc7f10e953ed632186490a2619ea7d9c8271e413ec6228844f17d13ebe337824a9f5b169c3064fab836a124a7d4ca750022005400989d09f4f1c7463f4fa5877e287e07a88b5073500262b889af00c2287c0044185830a02940a14fa3831206040894fa1802627027cfc663116a03d41cd8cdf072e0d2c1a68619098e00fa011c023004200040884f9d89d61d327a4c8b51e91321635d8c849f37171c3144f998d76000a7aec8c3118e3d7423e4f979606207c57f4f95960220645814f9389f214ca7c8c7a312a53e3e3ee8b009f1b20a45cc4f8b973620645cc4f898e3e1d1a7c3c1e705553e165a7843716413e0e1a5834d13b93dfe45980f51efd3e0645a8f7d0476192436a8f6c9eff19a428d86449efb08ec2918f6c9ef7024404a82569e8f22d47a34f7989aa1d2a7bbc81f168d3dd65d2881917453dce5a4881916953dc6396829f0fb53dbe0cb84b89edb0054008803e9ed7011412a4f638e3a1fa47b14f698e3e1fd43a54f67808a14ea7b2c71d1ec71e743a34f61954235445524f5d8846260c61b85b10d263d74310447d918e230c23e868e9ebf175c7054f5d81563b5a7adc81917e93d665cb881f17353d5e40f8bf49eab32a45784f53898213625f2c8b517c93d462f98f4f903221ca7a6ca9b14ae30427a5c1b502253d263318f4781ea190a7a2c21d04322faa7a1c6630c313d064a38f3f8d2e17b437b4f3d8e921d1416c820a9e77341c3064f398632124279bc0f507353cd612b825503b208a2799c31914113cc63f888c29e5f2ecc2f98b5c9e5b34441ed4f2b889a307a794c44d06f53c9e2ee85249e4b1e5c18c8d369e4713942694f21861e21e278fc8a70735301e21e8056827f04fc6034f1d8be614e278dc09701261bea548cb9516f61a7c5c444079522005400880131355050620381409e33230c463842317fd3c5e61b84d31e2b16c44614f13836e24f44ba4f1195f21a7c57b4407880e2fa2787caf107622b3a786cacf07562bb2785cf0b1e1a2e1c3598b789e1b1a8c3548b769e172e7c5c2869f17253c2614d87dc9e0f1b7c37080149e0b17442ed85629e070aa471e45eb8be217ac6084f01886e0f722a7c54f0aa6226a77fc0cd083a0da277ecefd15a20ed45594efd875a0eac5574efb876a011412b4ef9832e073a77bc80b00de13b43a54ef586020c140f84ef384721e12778c2a91d061f6a777ce830fb13bb626e86789dd7022c2eb8ee98fc228341554ee78bb6175c2694ee5810202143724ee3808200f432241038342040a770c5d10c253b7e2ed852c9dab38d476a4edd887a11345854e3591aa368c71a4edb9b462c746a88b1a9db3205c3e24ed7833a055a76acb2308ae2c22769c5f3008a14e2768c5df10ca3b3e04386ea9d9b1cb4373c34511511b8e37380890dc53b2e43f88870fb13b2639588a89d8f068407f4e679cce195c32e8ac09ccf2d5c32d8ab89c83139c2ae4e1d89ba157267ec7270ef530e661c8b9899130d1445481e506cd29a61b4836f068a0832027c099009d299638f84e50b0e18843ec8a0d0d261fcc5df4a61972a196c5614a5d802e0bf415580650021296655f80df162529065208b790caa2b0252ac01b03da16243f04a5181f20e6a526c33905aa291616487da9483193c32d8abc945b13242708a2c944b005c1a38a24947b2bec3278af694730d4c01e803f072d28d603581569463010401f8784945b1f64506881294531d2c502c1e1140928960628a2386d60da416b820c943b161c2bf84f10c31286621b83a50921285638f84e51423161c2694a0d8fb20b3c3f04a09836a0ebc24b4a058596082a500c437074a307a4fecbe70e3e13b42c487d893f3248467e401d942a00724fac9fd148927c64fc8a4093db27c451e49e993d228d24f2ca19147127865028a3093bb287451649d9942228a24ebc9f5144927464f28a22939f27744e749cb941a272a4e3ca09138d27064f089c0937b27b44de49ab940226aa4cec8b31c39262622d8c8892f727644ce403b93ae2622014c029007500c64e88030803f007c4bd4a49805a399a046c2f51c81013e014804e809700a4025404d80520132023c0910066011a00ac0150119004e009808c80230044046401d94c20072522ca4900392906522801c947b28f400e4a35946a007251cca65003928c6528801c945b29a400e4a2994ba0072512ca410039288e518801c939f28a400e49cb94b200724e3ca5500392706516801c937b28e400e49ab949a00724ceca2500392626511801c8107020c00e408181020072020c041003900fe01f801c807700ec00e40318062)) (q (ReplayFast.packedGroup 6 0x1a4c4638ee512261bb2374c00b13ae438c40287fb003a404c89987f113b21f8c45288a7007e010437486210e7a1e044e58e33102e27d443990750be62782374c00b21c620143fd801d2026192c89480850fe2162c4bd89f9010205c406481790d26231c38089e10cf21ba46a4891513d944a600590e3100a1fec00e90130fe227644bd89f9114a229c01f803d008219244fa914513ae38cc4e587810e7a44a2809c8fb202545162758621019a2742894c6210c32002c01e88a5008219244fa88a702f203240b888c70cf21a3c48989ab13ba44a474d51438cde00aa871c97b138e438c4e851418b52162284fc2cd213d44fe169833aa267002c45288a7007e01043c38789226544f61858280a2770ecc7d5512782e6055a871c00b1196419c1ad8ea389da18826a4c00b114a00f4020864919be143434e89cf1a92275a498c00b007e00f464388fb122a24844ee89e11d4624c41a08397073a10d445a91269263002c6438915083e02040418931090a438c4655139902a2fd289bc2cb055544a60059128a2671e044e550e39d46321c48a89dd083e438c1b3800b1d46321c48a89dd2266107c041897b21c60b641b489c7040e27e419c8175096524c6643891513ba23ec899801d083e232c1a1912b126220644ec4ea38016321c49089e1122a277447d9133003a107c04183b7094227a475189bd06860fd4465912b1cf93a8e005803f008211345098bf500b227d440a8819139622c475189d8a26b032c4f85133923e321a898c175097137be1e18deea1c744ac1a18341137a27a42269131084e231c47d8343137a0d044f4844d114a229c89589d921c6002c01f8887123e21f43be89ed1a3a272a898c00b13b225ec4e9801d103223f4469512f8e4a22cc3c2512d8e4a22ac3c2512b8fe2271a894c815103e28c44e5512780ae27d2892c8b10f09448e2508c80a237002c88d49318016020c73e893111a5448635486f6a23f244c461511d8c5a1714315511b92423c62809c00b12f6242c4f2901313d944661de8396a22f037c08751158e4a214c84b5113909e23ca888c91111e5443e0cc80fea21b1acc6a8510b8f4a24e2884c5030d3e18a2883c5270c91441610980d50741440e07d83a0a2030aac3ed4f939f2618fa87fc4b70966224449250fd886a23e24ccc0d5133143ee359862aa1f311c447950f7922223d2674c8af19d143d642087d8a1d708d46af90eb04f943ce34690f18bbe1f62877c18103062352876c3910c9143ae17c833aa1d323e443f88f4a1cf11c447c50e586060902871ceb50039438648c846711e5437e17682e3092143761dc83989f6f1c7c7db437f81aa084c1bf50db882a0db286cc31921af17cc43c50d588e60fd2869c2bd0921434634f86faa19f241c3518456a19b1e943be50cb854e0ff22f8c5f1008d43262e28754a18f0c1c24150c5854e11cc1fe50c38d7613fc3144137826e064c08250c191aa142c4ad50bf8886016285ec69f1d8142ee18083fca17320bc4a850b785fa0ab222ac455132f036c1bd493d927a265a66dc91f19b542d6072862aa1671b7434650b1881e0fd2857c41f06d942b620483f4a1570bec19c50a98d3a23e2853ce6910f135be34f8d6ea14b12540b48490a147244c47850a18cd2190a84fc3e9055542761888e7510e9426e452846112361b1c47a4e078d3e41da007c921118d00361188463072d002e007800d0016381a84cc4531cea234a84bc2a70fb5381e70389f0a12b110c1bc509383621bf2848c1a3033a0fe2847c6d1185d42360cf812ea1171dec844c781109208fa50cc3191431421e2818d86a10b04dc099819303a1420e1c68784a1032144774507f8bae1a4a83ec1d5039a1c0c0ca88f4a0f7065c0e85079920e1aa476a5077921e35ba83ac65f0c3941ce3fa87f300dd41c60358069102141be281906d8f261d62835c5031c5d41a6283850917d5419e212842700dd419620b84191e2a01ba831c60b0ac54186263852ca0bf0b3c1fd505d87ee0b341fe42e983221c4a149c2e903b60a4a82dcc9507f60bfc73e5059840e1d1a82bc3190f2e21e282ac1970399414e23883f4a0a3081c3fa87f306ce0dac0bc806ea09f2a54009801113c1413645686df10b223e2825c91b1cf141260cc80fca08f17140c68be8a08b0dec176837c89f713ec3164c479dfe311a821c0490ac1410639f87410b653ba64538ee8a07f139c7f9503d8026005401e503b907a1df266ec60319b940e62768daea06f025c048853b15051ade35b88d0a06b1acc5bd50338c121c6a818c333097140be054802aa05b0ccc44e502b8b9a033a814c2db0851409e2a084c709e1256e4ad86bea04b13342ea8524a0471c5438d85d1019d40864688d51103e2eaa7e7cfcf0fb5407e4d885f4a03b1b3c3658f6ca037025c04a8878a033026c04f8716a02f113c638c82711a527e64028c70805f05d438d402d93f21c7c3f8802d005e1d2a80ac09b013e1c6a627c039006a18b24fccc4f084627e2809c983118d3eee38e8fbaa0231944314500f8b8a14e2806c66b04952fce3328bf29f7b19647de4fc186963f02805c31510f540264ab879b004a3bea177c2e705de0952803c3af036a1252802caff15da113402c50038c3240062648fff8b5213c27fec68f1ff73efc3104fa78f3e3e9a7fcc5030a6517c64a2894a8b43) (ReplayFast.packedGroup 6 0xac8ce8bbf055a10d41a18d24a36f20644ef51b592422a045568aa500fa01ec03f8a99236a10f453e8d5115423ee420a8fa8a36b23545564bdf97be2a628d9c36b0152354a8d3c4cf0a4d4066057868e9be3133c2964d61817a04ba68bc913118d21b63f1886d11960ffc2484d03874209a41cd4bdf8e421c8c4bd8a8914ea03145ef87330c412f7e5ef8a890e461c844bd8a75018a1c7454e871f15422aa404e80991a06469c55288170eaa1d5c27c82131ac22a147198a8d1a2e188430e8a9509aa1cec33185f3050229b47b38a7097bf29d454487230c962f7c30c4d61813e0264275855e8deb415c18c86f5092d345e546871d153a1c8c390897b0e3e2a845548d61114601fc6f8891312422ab45408d511a3a1a7468b8a790cca03e48834df1a03224cc6f851a7813e027403e807f0ff6226c450891110cd340e38e8a9d0e3e2aa404f809d00fa01fc3c48aa51a061fec8d351b182aa0fea8d7c62101561a3a8d6c8a711460ef41cd4df1955a1a746f851ab817e19e28d4c6511a29469e433889aa343132c27a4df19be235844684d179146027c04d807d00f601fc033869d23421c4c5468a950c7e190c3518d17099e101c2c5868f0e5a02bc4bd519982aa1a4a6fdc2470501377605b81149b5b132c2784d9b89961bb26b0c8fb1ac22a944858a81155201f403d807f190e3ea26b0caa911f631e454c4933951a1b3480c42159cc608fa070cd9b153a03843288a89150a2a643cf8c6e81c3377454280e123423fda070d1a123521e1c8cc91a701aa366c54e8a990f4229c46b08dad0f3a2a946ee8a8500fa01ec03f80e11f52172c54e8a791166035451089d51bf629b406c8045126e085479a8319150236344c040e1a33237745428d9b153a46a454c879d154a430c3c391a701aa1e845388d611b5a29e4510808f01c224cc53a8dfb14da03740228955042b0c3c10a82549bf7026c04c83bb0269038606a8a210136026404780d901c229b44aa8135104e0efc46c8445150124ce8d380d51b362a748d48a990f4229c46b08a2113aa24cc4b38dfa9ac3026c04c8d609bf746646ee8a851b362a748d48a990f3a2a948618dad0f4229c43c391a71442023c6fd80dd008a2554413830f11b20bb412a4dfb94f2035404d809914da039c09a818902fe0efc6fd8a809b5b366c54e91a915321e7455287a114e2469c06a8ddd150a4664510809b0132023c4ea80df01ca038c53681351b5a46847fb90c323562faa6d6c3ab042e42546d651ab88a6209c46c4bdf89ca2f7a8d4cd9b153a2a2454c8a750e3a46a43a2874709ca08045efcbdf12f546a654c8aa923321fc43fd8aa1154a46846a8478391461e0a8d3d1a10c5546961da80450221468e45988a89bbb377454c4d6187460ed46b04ddd9b362a743cf8c6f1511366e31291a32342469454c8d15150a2a243a786251bba1ea42758aa51b36207c3aa51a58ca22a24542824b1531468e3a7809f013201fc3c3878f20c22a128d0c6a9152a026c34e809f0e25467e2fb86faa33b019403388cb0d1e2efc20a8fbea337032c30e50618ac641842b2519991f623fc80a8a94a32f116c8ca817117f146561db8368a3270cd444c514d8f4245328c8c42317fd463e20a918d86860fd2889c8ab2225462e47e88d09fff2f9c7ff518996122ce46fc8b32a30f0e74872839aa30b0064068518385521f7a8bdc36b06ce05e48bd518186860d9c8bfc411082601ba8bec3450e460dac1b387470e9205e42d8917b85b601ba8bcc93f138945de1a7835113d145d61728c70a2e70c1c242808910c5194e3298d14830f1c8c3a541658db2054434741418d121a140c38165028145c646388c30832274a8b7cbff084e231a8b6c7e50ad21f128b5c6210e860db28b4c60b0cd61c428b3c65f0c7d45963d2916384661df28b0c915195a45748ac86e122bf11ac47a515d922a216c8adc46911e5456653c8013002200544f451578e421c8c4f4515591a6142c87782e717d1454e5a68901177945465a68b371c322c7a8a7c3470e4a22941a28a3106820d0c77485ab099213343bd8785047e36fc8a6c7a51025452e0658368a293182c491871a996311345fa8379102a32c28a3c0c5019a056283fd07f0d1d273e5368013002a00444e7514582f200aa899caf31a2a2bda894c8171601438e5678aff15da2bc4839ca0115dd419e60f8b7c9a93244c6a45065862e3042828c3ff092d002e0059064988f002c623503d8016419a80ec00b2039404e005903c93f3002c4fc4f9f801641ca7c0c00b20a111f6005847c9efb002c7cf4f1980163c627b6c00b1ef93d760058f6c9e07002c7c04ef780163d72778c00b1ded3bbe0058ef09dcb002c78140838016020a771c00b1ddd02060058080807b002c01e4a39801628e2042c00b010900fe005803e9d07002c771404180160102518c00b1461202e005880a9c7b002c71e4e1f80163a0a6a9c00b1c3d274e00589d299df002c67749838016260a678c00b19e130ee0058c3a988b002c622406f801601ba60ac00b18292ffe0058bfe982f002c60b4d49813e026c6a94c038d3a300a374c6e9138d1bb62d884f08dd3002c04290e30fe220142c5897b13f2229401e804122521bb4374850d09d619ac3108ee502e21a4a376c00b010a438c3f888050b1625ec4fc88a501023b8c30e817102f2)))) (q (q (q (ReplayFast.packedGroup 6 0x2a544878a21011e275418c90570762125c40e881b126706b46904063953229d41ac8bdf00ca018c7198a8d151213949028d27126537a61ef8a9514ea2a04552890f0be637a46158a9c9bd30f7c54a8aa514ea2a0448785f306b214bc54c8067242613bc2638de9151a46f49134de987be2a5453a8a81121e17cc54c91bd1bd1484e03e807b00fe48b47d451bd9c0646f27a7c3df152a2a942f9835909aa2a645ef87e3244a1cf455086570f2a3d3c544922f115a484c40a88170a66397454e522f95320d64272852f00fe2a342928de8a45b2a641ac84e517be22ac6f34de98f2a0f7c54a8a751502243c2f98bdf1c662a744558de90ef5489e1ac80670a5e13bc263879507be2a5453a8a81121e17cc4568873102a205c67e8a9c9e9f3d3c5564933926610a2911c1ed12f60d441554a759552488c8f08a74a4472ab47a78aad07be2a5447f8a751552107c464891f154a482e54c841f1f72482a7a7c3df152a23fc3f191df244a2a9455085f30f2a3d3a909c3df152a1f8c8ef8aa50be62424439435986b22a641ef8a9517be019403387450fc6477c9128aa51542203c484879524262a749108dbf244629c2909cbdf15320d643a291df154a1e541ef8a95121217cc9128aa10fc630aa69dc045075e095a695d22915590d661ef8359151a14bc54c807d00f601fc69587a10f3a2a94913873f1a762a849098aad01c219cc33c8fa92457032c310521395322f7c03e80651156213c3ed8a0503c20aac6cfc343126934ee538807d00f601fc7d483df152a24245468bdf0136026403d8aa924522ab4455921314f222a41d58343068e0d741aa8a7d020a04bc6cf8d3aa4531aa46a852278f0e34ac54c87a114e21e7455283df152a24245ef806500ce1d2c3f192251542203c53a922387be2a542f98e031ea22a048f08aac9a570d64546878715322f7c54e8d2b154a488c8438aa10e96489654c87f11551488e695807f00fa01ec54c852f0f6e081c7d4521d915e0d2423883989a570d645468a9d0a061e1c54c87ab14e248746958a78a44301f403d807f1f51487603e807b00fe3ea41ac8a8d153a48745569213915e484a90fc64d1a2948761ef8a952433193490ac6a91a290d6654c8bdf06b22a943d5879d14e2477c90a83a3076a0eac53a8a6d14f20d0445a80f5242e1d2c0ef9186a42b0d6455291df15321e7454e87ab14e21e1c5ef807d14ea1d2c1008241242a485c53c821f243222b45568d3315422a645ef874b040201f40328757102a1f6c1558aa9243710547dc5219a43203541be521995322f7c8ef874b01360264454835d06aa04ba90bc341116a03d41dd839ca42b2a645ef91df0e9607cc536804504a6087c53c88b524272f7c5f0520d802e00aa8efca990ff62aa21acc3df10d2477c3f1920d06b2484649588c315510d668ef87e315322f7c4568aa911961d2c5ef807d00f601fc45483591f5148368ef87e3241a2aa2907c6ad104a462a906c3df152a242454c807d00f601fc9058fb9083e3ea2905c965155a0f7c54a807d00f6018c03f806715423544351869d080e1a3c34688cb0b16103c904c01902ad477e1ef8a95121217cc3c3807d00f601fc439887b155220548ef92071542206455691e11f51481e54c8bdf00fa01943f887db1f721d2c0f0840f0555477e54c881517be01940318a81063229c43d08a9d103e205c5568aa1115a1fc43ed8fb923be10a41f488a89ea31e647a85205915a22a2901c4e50c41480606591ff878e0daa499c351126547f610391fb87860d9a8fcc8ab115147de16182bf049d47d60f4823ea3e7193c6ce51f183c2083249ec4151195101649e8404a3df19bc30e51ed85521f6a8f5c64b23362a228f4c0cb06d9479e06a8986a3cb08b41cc51e3878e19bc0658e9ca3bb005c8ee51e1922a321a8efcbdf00fa019446587db082a3b3415551dd83be354a8edc0db022545e68bc883aa3b3119c68051cda39a1f6a8ebc0190055475616082c7092d168e2d1859f0df9474e1cc91d183be08328e7c9291139473603d8063239a005c1548156a39b01f4032897b02aa0aaa8e5c4cd0a4d47263f588c29bfb22d46fe4a2d89ca28b28e3c2ab238b21943ed51c3802e055a1efc3df1551470646a91bf831218aa8dec7a114e141961889064a377079c1fe51b5877a357a7cdc5c91f354676100836c9b831e64085c045075e042a664c4d5199124ce1a7897a8b7716ec2e4887287bf027c04d893311f6247448991b50d3a1c4c1ef8dc0a02b20646de43df926623ec489891d236a2ab403e807b00fe1acc20383df153135262c3868c92672a644998aad1186027c04d87170d3a1fec3f88aa51542300e47e8d50935b240465449339532467445588c3126601fc6a4809f01361c5c34e90150c962f7c03387f10b1a2a243368a6d18063c8c6ab8a79135a22a25f1c7a117c535fe6bf8490a3730c6424b519d9266027c04d87170d3a405454e91a9150a19ac5444bbf8f0a1dec13487b887bf026c04f91b50d3a1c4c4908a81155a2a945ef8a890cda1a3c32f81390d1a2efc3f88fb90b0e0ffc8ce8815119e1f6c14483ed07be29f28ceca6d07662a345568bdf00fa01ec03f8dbd14fa0f9c0aa83ed01fe25ec3ed8865133a29e4692c44318412efe346868f00fa0194031807f00ce2a84705858b1032188400c801b11a6) (ReplayFast.packedGroup 6 0xc041fe817302b149961e08f36a4c70b641b6526191e633841d0525f8b62188292ec063040e41643a485b122f5496e5dd8443169545fe031917ea4b30b6c16c836ea4af031c1e28a68a4ab229c4518c310e422702929c06317fe1f6a928c63f0c9219a407e524f80c601bc2bd868c9f43018c00a8fa0a49b018c81e87fb1c7d34ae03188b3073a1e04695877ca497176434652498c86491e05480fca48b11cc1fa830111f13a160d18e848bcf14042f38538a4872294453878119fa4906182823ea47f1874310866b09e148f60318011002a44aa91dc7df0fb20c04155523980c6004c0088015137948d63ec92350fb948de21b83a91b6948d6396923385fe0aaa8b7c06322de230a836c21f20d948c62ea84cd0b1148be00d8583055948b6031857f00de051c347498b8f4e262a914c0f90741489e0fd8ef4a44b0d441a789d0a4471494910c01901fd484e42d88f8a4231c5438b8665019d3e1e0cc8f86a41705d40e65207834644b28f5c79d0ef9477e3cf877ca39b05341fd51cb85421f6a8dec5170c7d460e4148b009a4b1ebc69251659df604d289bc3ad15d944b60cd868ea25311e423b8fa8a22f212c478510f8f5e228284fc1a30e2d3eb62e68faca0f303ac0405069887a2bc2680c2311a01415e0d685eaa0a708bc1415049847a1df2823c2d707e940e611c81f09f0f02bc0ab4f6180c600448094f5d85fe1f827a7cb0322522bfa7a6c5cd0b4e183a7a2c42d0d193c8e11883989df707440e98175009204ca779c1790865379e23b8de69dd71b7c6f4c85511e1379e42b88f29b370c1c4304d6d80c6004c00a801113c935862968d2d8ac2158c2d684f49a57067c61e4d2780920a1a692c04905093386182807a995b03ec321407b80c601ea64fc48720f129461d38d2490db240c914485f869a29423c1c06302e201ba3bfc7830efd217642e808b10bd21ae435886c98df1e446b84c59807241a25efc0371e8906de04981b6945b132c5164a55914e2952505ca0b1e992ab63fe90389553242c82b4aa58bbe3baa550c79b1df52a764568cac953321248b24a958072411a546c7291de5294645a8a5095131cb48c14a85909e44b2006c3bd00192a061a4905294fb1c847914a7985fa3e1a53ac5d5239529c639b8d9a94db07b484f497b83c244da46bc0af209118de2b085cf0ac90f7e0318013002200544e540e180c6004c008801513d90276670807e813302bc887407f80c6004400a8013146101f60318c9e80f7004c7ae406380fe01ec03e80631f51023e105874a80cf22d4454406589d61882031c08f013a29c403183b11501018e047809d14e20ed453683a3153218dc03182011a5a2a22031c067011e027453883ab14f20d041d18063150a2a6403e897b09be01943cf824101322ab4233809b915e0e6204cc3df152a2a640318a850f522a94484879f153a02745388637151a03846b9406595322f7c032874480cf023c04e8a71076a29b41d58a790746026c04c80ed1ac1019604e8a710c6e2a3404783df152a019403391df244a2a94550880f12123164695409d811e0e8c0318a851532027404c82070f5a0a1a31bc08f00c62a141d583b514f229b43348d6c81c3023c1ef8a950d522ab462c8aa8811f023c540863701c247845544359876e119c1cc40e19532018c542879f07be2a543d48aa512121eb4538878700fa01fc556886511ae03841ac8a8d24522a849038aa881c32a745528aad103e0f7c54a8909013a026c53a8a8d0d52038446c8675155210d41e2841f096529d61ef8a95153a2a94556881f121235c43ab8a7904260d041db88b51d4e0e6246bca9900c62a143d48aa507be2a54484873d24162aa231bc063150a2a6446b8aad14fa0f7c54a8637151a1aa447f8a9917be1d148ef92251ec1235e0478a8115322f7c032806718de1d148ef922523c2203a31bca8906b3018c5428ff51531027e2268378811f2a640318a8507be2a540478a79121a2aa404f87870f5a1ea43cf8a71154a2a7418c835914e9027e46b8a8d00c62a145ef809f013231bc2b2855f0c6e144c6f34c6f80c62a1453e8a9891af2a2469383df152a023c53c88d71532018c54284eb18de188433780b714da37860da91169a4f0f7c54a890d011e29e454c8063150a2f7c3c387ad0f521e7c5388aa5153a0c6410f824f06b207cc3a58a7d89d62a2253ac8cb07fe105450c8a7c91af0f7c54a865b23d629b2047c3411512023c5ef88a8811f2a640318a8509d60f7c54a890d115e22d45568a8d1552023c8ef9225154a48a4550408f91662a7454c8063150a2f7c3a287a9154a121c1ef8a95115e22d4556808f151a1aa440f841511ae29f21acc7e3244a378443a40639552018c8ef83591a862ab21acc3df152a29d45408063121a477c1ac8bdf00fa01ec03f92211196105453e8ca91b7a1a743518815080e1a343478e0b09924732690c7ab20b1018e0318f4f14ea0f7c9084a219256230a4eac34f1151023e1ef892b1189018e5448f4f00c62a840478a9d154a1e541ef8a950cae17cc1ac84d515322f7c27289d5240a3fe454649d580fe01f403d8d271f51023e1ac8bdf00fa01944278be70fb6488c60d40639e9e2aa44658aa51e9e1e546f487e50fce0f7c54a8a9914ea2a042f98bdf00fa01ec03f83ff00c62a740478a710f4241647d4408f87be)) (q (ReplayFast.packedGroup 6 0x6c2bb85cd085a13c4335861d0e26482c0658afca75715dc9468926a753106403753a78b5a13ba9d2c8b10c894e8e037857f1dc547368bf91cca7430c0c241539f833202bc082539d80d601b4218539b8f5231fa9ccc20707860dba9cbc8170f121d529cac71d0c8a190c2ed91a6a72706ac37c818b02254e4610e882d0ead4e3e49181cb0cce0f149c784bd065a1c5436786cb26354e3e33381cb20664ada98dc013263540ce4919032a71b16b438d538b88c612ea9c4c3350f4a0a1286dc34321b54e1e83f8e0b0d254e16962836ca707231c46187f113f205cc0bc9381a0fe1a4c7058620a6ff23ec4858b4f19de2ef29bec89d112e0bd416487ab066d4aee03792b72575414e0fc905299cb182c672537b8f5649729bcc8a9068a0d1c0205377914e0daa999c71d045e4cca9bac71d0ef61e143d0823ea6e70d1c1a2933a999321cc6648532a6e3198c8cd536f84060dba9b6cdc30c86148c0798f608be306cc0da85f0a6d7032c9345057a0ae12529b4c7850efe1c743dc53678e3a1e843be413f827604fa79cc90b07623ce2971c51b25c54d96181823ea6bb1b849ae53639bbe185437086df1ec14d8608b9246a6bf244494f535d8dbe01ea947c71d251d4d6e07683d2a6b30d341a586e8a6af11e436988f8a6ab17cc5545353833a0d241fe8e85059a0ab2769cacb17723b4c5ce52e78dc21b7c9a9823d25ce229c1a5933b0f094b9e11e83a125ce18f45465353869a004411e9228a6a30d2c0405111909a44428dec66123794d3e026827ca69b08c41d0534b88ee11e400a534984620e5a9a3c7010c314d163d3851517ed4d0e3d39270a6831b448515339a62e1b8499c533f802a1474966527190b249c299ec47901e20e5a866c84521994cee2908040a5ab03ec96a5339a62e1b7c00852e7a2060e8491492d525ce4cbc01e510388f2440a99bc1b5173d4c7698c931ca66b33843c04be38e3a2f8a999c7a10f014cc607d846507414c46291846508c64c42997c5210f094cb638d86cb019d4cae1de8f36a653116c1fb5323846a0ef43d29322a64f260c46453258c2a03e497353239a5646d2990cbbb12122e7a98fc175039d4c760d185df060e4c6e008801513b94c662ef81a3060e004a161c2c30626095a98bc0f90c914c5619782aea627119403e8341076e118c7b0839ca623004c980530f90a621447b0530d969e242c5dd530b913e225c16a8336a6131b8407d87790c914c1e422891911ed4c162c3923a9d233a441fa530386820ee46af53018a42148c0088040a5ff0054008801313e94bf61a083b91e6d1d86936807f0ec2192297dc90d01c139ee11e807b10b239ea97cc23d1eda1922074c0a301d14bde20185eaa5eb10740e752f3909a212c80952f1850a0a0c168833aa5df215447c4f2386820ee479152ed80de4bae2768618a5d301ac0ba80cf0e254b9e39487270079354e6a980d100d208326ecc3b51bb102763be823d01394b961688338a5c71e9c3bf52e18b9e149296fc6790c394b76336861ca5b708041b552d9847a4b5e23b8398a5ab216442d8f60a5a724b447852d1809e19cc09952cf841245ec3a552cd9e0e1922965c5170c814b265d88aeb160e36fc5d4522d8d9248b2963c8430656226a962c347068a2772961c6930d1a067437552c185ee0ce295fc7dd0fb207bc15550b9906242e295ece1711e6212c7b052bb818e0da279bc23511660e72323c671068222d490b80f51e6e3414323807ca573224444382dca56f107420d806ea56b1a3c346814d0afe01ba959c90d227539fe20b8e7e9cf3244c73c52b187720d048bd52afa55a2adc1d48ab2a55b0ecc1d68b0aa5572b1c1d98b48a0ab1c6c82a8710a5530b3415752a7916611dc90952a3921e4a8a952c1fb0e914a8e18c9006a54307e41b3529f918e230c400903c9e4f1df47938780854b0a94009529d887a269a94dc7850efa1e7c292529990b623ca94bc23b045a1eda94ac9f911954a4e4478714a5231034205806ea51f1e7c04e528d91964a2e20c9289882e01ba943c8c7118610644fc4c9d8f5a3272942c56918214a0e4889170a5030d9c6ba836ca4ff24748b850d38d6646a241bc8d30a1620da161c2c321a549f61d28217212949ee337824b15f949e60ac806f0336105c93bc29d07e949d61f99232a3df21044218010a32302fc8f7406380c646428bdc06322f546060319180a2e3018c8b8517d80c645f288dc0632235002e031800a988f018c623503d80c640f280ec0632039404e031901293f3018c4fc4f9f80c63e7a016c06300593e060318f8088fb018c23e4f1980c63c627b6c0631ed93c0e0318f029def018c77b4ef180c63bc2777c0631ddd3b960318ee49dc7018c771401380c6004a008c0630021005603180149e0f018c783480b80c6202a71ec0631c79387e0318e1e9947018c6514e0980c638224e9c06313a533be0318cee99f3018c67c498380c6260a678c06319e131260318c488643018c1904c3b80c630ea622c0631889012e031804a809b018c0264c3d80c630f2037c06300dd30560318c1497ff018c5ff4c1780c6305a939c7a3108e49c628c877ea4df2e446418bbca4db018c03d8011002a004c020877e9ad30f046b4526b8fd61f72934c6630c3d499e3288db2a48b0d244568c5d0d9a197c07c80fb11f218fc2ee8f61248a) (ReplayFast.packedGroup 6 0xda2a18c5510b5a1832a17c011003950b600a8011138d50ae10f8c0aa8534c84a13c8fd11fe2e6aa12c34119c528d600a8011146a13d2a11c1731f0d4c560559314a83f2ef45dc89031739505e32286ea98d701ac036842e87270e4c9038013283e31aa9fdc1fd05b931ae635938707ce232c1c98e0b0d1a1a74903801308e6117421a93dba2a63f8e46a8bbc98d70e4c7f1920700260bfc18394170e461d0427584ed0fb64f6c70593870d1a31ac0b988cb00fa004c17f872303e22294183801b0c622a341a583450fb60be421a9423073e5094a1386ff28164feaa13c8fb0c1a22749d754258d3a4f7a318c6310a49508e17c83070036239c36386d70c1a149444e8a8d2775508618c8b44a7b7005c9ed9386a82f505ca0fc72d2821505e0438fe30036005c9c38157262a01ac9dc84f09fc70e4c00d8fe3282e1c8c3a09419283a004c0a981a30d22382c2bf82a909de1f6c3cf87a910c950761a7830328370a8c0f8541988e611d400954179fc62e9ca0ac93d15f9503e46583e70d25503646a8ba8a81324f45d34fe38036005ca04873309ea10b40358fe30d1950261c99409281a1d043cf87ad0f52503c70594110026068ca08912d0025504e46a88d327a6207c9ea5411860e0bfc3ed540f98d61a340d19319002601f43ec82ff03e20d2c34981731196500aa06c01b09ea10b40358c6aa817248c44e5409803613bc03585a918d731ac9e8c1a303361a42635c01702ae1a4a1c9c39327a231ac2a98089002e41fc9edd3150c394f5e1a593ff019a07f4037531582e2055a635c0890726022c63584850696005c9eb87230e82501498a86d50bae177c3ec907f27b6055c03482aea62b3acc044808b090a1c8ca02834b002e41fc4548157116a01a415793da82330d2c3db9297262a0ef41ce804d0232048430e531586961edc94b83bd03e24c5413e5407a7d22ef2a02c34b23454f5e04483930036005c278806b02ae41fa635d3d10726022c04480170db62ff4346907f0aee17542ec815700d205c40b9816f055e232c63593b98aa61872635c01b09aa13c439187410c3a192c9eb9405280e1e1c3db9409114a07a41a588f108f61294250827d00864ee45d68b5f18d62e02a04c8a903e222bc470826904ca12f423d540791561e140f488a8a80b1c8c3d5879d27de22941a588f1123211ea9f7c8a903e222bc12253d7930e4814331834b18d94f461c9808b0112006c3c393ef0e461d049e885770baa16142ec85cd0bae13bc2a9879f0f5a1ea4a0284850902501ca0093d70e22129c3895407916a18faa02d405223e2dcaa02d405119640f44b2847b06964aa40f88213280d034e099813502ea034aa03cb0315fe302c5805405a5a6500e5dc8bb515d22c7c5d793f7902e31ba969c8af08ce4b4a9facb6f1a662db29e8c39327de02240458bfb090a12043a08723086a4f449fb86d50d8a177c3ec93f509d24f5ca00c98311954ffe95b93fd876e0d9a9fac34b003613bc94b93f4a7ef4fdc04480170d22055c0b988cb27f72ef45d7805917714fe62a985410c7d4fde1a587410e46022c00d8ea50f3e08ec27793f583e201b415753d181120e4c0458bfb09024fbc00d8017086a1ea467884ef00d6055c9e88690a7e32ef45da8d33175d4fbe1c9808b011210b400b801b09ea01ac0ab93f1090201b49f786910daa1b142ef923527ae4fce465849b11854fc636d8690a7df10b40458089086a2fec24086910d3a1b146788f44a7a31a743628f45977a4fa446a439381160d3c7a2907f07e64f4439187410f561e740f888a9072609129f6c5031a7d4fae250849d11394fa647f8b9ca7cf0f148a553e591a64f8e5d1882917414f8648b8710a7bf235458353dd9a662e8a8e7c337239d4f6e45481f1072622da9eccbbd17061aa45ce53c7a78e2dea9eacb970d522df29e9cbbb17021aa45cd53ab970218a49d0cbad0a062d7a7a2cf45069e02249e887230e824eac83f84eb09da0fcc1f3814d115207c4037876d252e4e8416e832f0f6d4eae7a293ab0daa175c3628a8927924f5a9e0c409275b103c58253aba7a23d149e093d3275a154c2a085510f3e4f542c293ab27af2ee45de8b83176a21b45ce53d5951221742f053ada7a61d043918f45069e006c27793ad0b522a24348885d07e61da40f853d38e821c8c1a7808b003637f4454868d0d1e22c42bb83f309de07c43d68244a7571c4438984a727554f4683f83e7279f232c5d353cd8eda07c29e5cba72793232c461840f12554f1e3548b94a78b22dc45453c386ce0db41e380d09e8b1b6c7a293c1a78215dc94653c18d224efe1f388caa77b1ec445593b18e5222a27a2c34f1e8a1c8c3a093b120fe13ac27683f307ce05348fc87b703e201bc13282dca7633d143a087230db611c41a7808b276232ac9de87ad048a07c41f9868ea77b1d04391834f003613bc3db85a90d220fcc1f381f104d20d9c58253bb97724ee65c18b61276f2ebc7198bb4a76b2cfc5a58b3b168e38cc5a453b395fe2bdc5818b011c662bca9d8c723069e238445453ad8e821c8c1a7801b09de16a42d686910bc20fcc294876f03e13d167a283e720fd3d1636d93ad19561ecc3d88f450db60d3c83f84e707e60534346806f0bb207dc47882dd114609940f853af977224245ce4cab915632aa9d6c6db0d1a118449686db0112))) (q (q (ReplayFast.packedGroup 6 0x2e9aa69c2b106121d8c45454d1886e2d12a67d4cf103e20645d554cf975a20a45d954cd89ca2dcaa65c2ff05f20b72a64c8b10c7d531e23986db002953161a491a2a9870a843ef54c18f561ebc27854bf96fe1aa45cc54bd916222a41a8834f1d0552ee63493d4a973235c32054b7973a24345a64ea18db6215475054b5907e1f6aa59c6d71b853ffe1a18ffea963067c7b054af960e52b6581800515fd52ae2ef8864a9531ccc4558ea50f42306c427943d23ea1e12a53c01313e152961d58c1ea94722a47668347010152864578be0a93f0fcc990549d810611eaa4dc8a5068a0d1c741549596de52545ba549980fa1e12a4bc36d06ce0eec068549598d22db27f4c0891fd1524e1dc9446a9230e145f0548fa9162c12a46cb2901be2ad2a45d2b727314ffe1a093fea91307c40415487922a33baa42cb4d12162ee2a41c3bb288d51ee7a288a8a8870d04a215477833e066c040834d0169513658f8baf183e2ba29edd2b706d14f465ce890716993fa604584849e8b0d2c1a68084954b2e743278b8287e723f44808b4a87270e4c7a28aa51fd21ccc3a0941127a20fcc272920727b6512c4f253db91d6504461292b50d1e021415083e707e21f6c16e893511061d9443248eb91d623bc47687db07de22a2475d2b50d1e0a841f887db11d624d29e8cfb9082e10641f2806f0b521f7a1f9cf451fd21ccca088aa507264f440d1944b07e6137c4f243f3a7a2068c5528f451fd21ccca08946507e54f467a28aa50726352461289e49fff45fc1b64fe9954a3ffc465841708320f9c7f4806e9fff4f449038aa527b63ffca258f45072651ec903900107e70fcc2ef8d6c9fff4f445528f4507260c1c17f94111ffe0fcc45381550afe40041fd85530c3a030c037940f882e2e9a9edcaa51e8a0e4c6a48c25138d4f465528f45072610b49e891990d1a3ffc1f985df002a503c4f243f38fba0fcc3494fff860e2f9c0414aa59e8a0e4c7ff8733282251dc272920709da4f6ca268fff28ee13941c992071e8a1ccca0893db154a520600889e4a8ff004489453dba8221a3c9ed815702e651f646589e4a8ef3d147ff873328220e4ca3b81a3154a00548d084e91ada51364619401289951de7a28fff0e6650441c98d49225a27c49edceb300214686a3293db09dd3ffe7a283932342481ca3b8fff1196230ca3c849b289b239c2404fffa8ee0e4c7a291a1240e51e4a268019002241fc2ef931527723ffaa26c3931e8a4684903944d28f713744f2544da0021a4c0ab806b00d236b491d4fff9ffe513427854798d1a1a3c8009315277151de1c98f4523420c1c7ec8be71ffe020c2a9861d018a2bf2a22c8c31609468621693d11fb251143468aa50bbe4684a26c06d246951162168a350d254f6e036923a9fb30c1c78492349e8b3f647a288cb07ce4e1a894c9dd0d3a511446a4f4587264f6c3a08fd9289a514c21a91291e8a4fcaa26c08b05fe0be470591990d26020c1f3814d09c6517aa25c0110bae46629f9cc2528921a32894d45308e644a42399453184a5124a254fd99fb24fcca265473976e2d8c5dd8bb11c662e12a26d3db16e613b4272944d1fb2514c3a0839328e612140418b0528eb4adc6bdc3471af551ce9ed8b7309da3f643a08c47960a0d041db8c4706cd51c65da8b83175e4fb45b0545996c62bac5d88b8528b22b32a37cbb5163e2ebc6fc8ae8a8db048413e5189966246245695445a88a501aa35c86300fd51a63288b50a8cf2ef447e8bb89f2b3e5458354658b52132427754639662207c59a546198162ee2a2ecf61197a1922a26cfd927b60e4ca2684eb09da4e1ca2e88ab11d622b447688e10d1a382c2e69449029601bc81693baa8bb514c98a8fd908d2119c9ed87410e660e4ca0688a90db623bc36380b300fe50c41a992b706de4e649f587b6a89b11a42338733289a22ac476868d0b52132427787ad0f52500a833cb1120ce2b6aa2dd2b706d95136a29940d22531b6c6b64fd9a8a64f6c399843522520e7c240808b1c16513434e8fd91186232c34988fb02e64c540ab834d00ce1bac380861d28b53f66a2991290902022c705839305f20bfc1cf93db0e821ccca2e84e509da020ca318fd9070a1a4ca23814b28c1518e06280c328c310aca2fc2dd00dd5176a26869d225210d48a9945b91aa2dd2a2cc5031bad515e1a091b307395136a2991290902022c4edce0b0d19008e01189daa253513447693db0e6623bca2986db00fa1b5ca1e87850d8e50c470588e711860e4c45486930166515c8948352a8af1ccc5f0847b05f2020c44e84df277551565948ec11569514e0448e0b27a151465a48c69168d5136a26868f0d1a066c705944f811611eaa26d3db0e660e4c457940d91521a3c34680b328914f6e1c98435240e50349c3815507ce232ca24868d27b611742308f45a88a3d129edd40d07264e1c0aa94490d1a0f9c4659207086a51349ed506f843e41ba9edc69d27b55136239944b97f635b2a24ce0b09920212a06cb6b240e10d45d3938711864c5447d861d0aa64004346869d11ce5032a23c34106d550fe32f943ea307460c57f4fe3886a3f8aa22c6c51ad9510e1db8a229e8b1a747a25441a62a4e1aa1fc8b50c8618fc7b080f90a3a0102a1ec541287150ee37f8701113950e62638524a86f02bc07f5435976a20a45d75433878e) (ReplayFast.packedGroup 6 0x1b5c40a88570022004c97f83df1802275a3b1cb7305662ff4a1882e90e821ccc41f951f0fb61d8c4f6868f11be22749be8333065a0aaa4f6c83f0fb6547ca1095131de11d8e15982e90e6620fc5fe951f0f561e741c988a911e624643b189ed2aaf0d1c582476397c22c12159c2e916e613ac3a08393270e4c5430e82b30ec6229445588ad0f6e19e48ff8b049d1f05cc747550d84ca12ca3b1d3150e6622a4a968ded01661b5c36d806902e605bc33c943d0ec654349cf95570f6e09e61e4812f04f212caaabc7a109e642ac47184b8aa1b2f841a583bf14711d8e36d892d11e61d8c4308083068a2c123b1c6db10b635b2159c2e916e613ac3d5804f0f3a4e1c98a861d0e821ccc1c982b30dae1b6c33c94310ec6229445788df11d24e7c44e9557029654341968fa100264bfc1ef915920de275aaabcef1064e536aa86c17302de0db4780c3cb025d1d8e3d5804f0f3a4c544548ded016605cc0b78763273e04bc78089190972220c4794f0187460f2c1a2950c8ec72f841a589d085671eac3ce938702721d04399868d2a5a382c38488a5115e022c48c82450ec63bc40ab801705664ae41ff8b37169a3c0458f554f96522c4459f843720cd54de5868d1516313fe65868ff9163144c60bc9130aa630304a2d5513aa7a536aa10c069029638d604182aa9b233c6c5494a359b221a32518d4652342554c00947639c16022c034814b055e07c4a2447099c16530436d88f68aaf2d2c21b8b1c8aa3544c5874541a8422b82279c07f151a28c2174cba70ec613cc0448fcb1c1615fc80088cb1306154c2a888c30a8224ac36482e90d1d15065d384f31f9610b480085530c3a0224705857f119640f436e868f24f63efa279cba7146a150427988cb118651e4380861d2a2e15fca9b44f5a9d22ea2279ca350a82553c5d38763072613d4279842d2a6201ac03685530aae1a3434995170f6637b40ab8f870d3a1b1436180172476228c461911b202623ec384813128aa38d45ba5455a8aa2c222a0cba70ec615043d88b6b1196139ca9bd03d15f954ce054803caa2710dc59e4541946a1d8c1c98ea52a6254dc3dc94790aa61504a9995350dd528d65d394ed146a534c5b5534987724d22a69d5030e02230a9dec3d1144528d65d394ed0d3a1d8c51a87b10aa6540c27a842d00d61a4c9de94292a254ef60ab88c311be359251acba729da1a743b18393146a2dac46594d9270e230c0b9855311f624ac6f687b9236a3dc67b88ba8946b2e9ca76876307261b6c36b88ab1c161a4ca8b8a3511961874461896502e6154c33c88e31bda536c27887b9277a22a4119806d1c460ac41e3830904de4dda51ad43d115613d42798a3500d601b43d3915d10b637b419f8a8d29a555560ab82a50bbe1a42a8cd5530afe547c3ed829b2a31554e3ec83010fbd55465978bf5162d553e36394e70d1a1a3c2a98551085a1c4c0c89478aa9b552c40f8b1d1b462cd2aa5cb311b462c62aa4c29b2a92020a8e3c013238d552611581f0aa8f215ca8f8082aa8b07dc0f85543966e38dc5de5541810e2194a8e553f810e2192a9ec85705361f6aa9dd4db2a7305440405351869a4d42a9bc7a71d4a1c9480084f129ce1f64349806b10a60674a6d5535aa6a39664558e58aa6b1c9475291130dba238c54288ab0fb60bf403f55338e4a3a9445894c90c2a1b647b0930f0fb61e1414d8a78aa631c9475284f5085a01b43ef8fcb054a48ea809d01304620e641d083c1286d54be42d82330f0954b647c94c10d1954aea6f8bbcaa53080c1b355278d8618faa92c9270e2e06440e655139752537ea6788d0a9b3540ca6c54c18bb2382a7b8cedb165d1d8e1c994df174e350c7b894c10f5e01ac03685a909e6539c34995171f96232c678869d02723b5c0578ded0c3a47241ff8e2323de1d8c47d8701257e1f7404582890dd6198ca0b8e35165a2c8c55a8b09255e06d42218492a82f2ce45a78b2107b310dc1ec4f71a9be54543d185410aa60e4c5d38d43239233c446588fb10fe2474a0b84e70c3a40f4a8b951302f210a42c2869d1ee20b3492988a3114e54843758087034209041d08ed5160d548e59184431611505e27a842d00d601b434686931f961f6495f8ed7015e228c0459416aa4319140548e82aa3f1cb415287daaa3b051c0a89511aa2201baa8dc19902a20e840f38080a6b70e841cc935b007934f65a78b3f1a7a2d0aa8cc06f0556030c04155178d1a54043495515a0021ed441e8d6aaa271a3ca3c8783015654467b8808093db272c4f689c1137a28044f4550fa62a0db2a86c9cb13da27044de89e9086e307aa85c34106960d344e8550997062ebc68a8b60aa0f10dc58f550596fe2e64a708056a9ff113458754df974e53b4a6f8ba9118623eca7f5503a70e1874a80c19d262953fe34e94fd91aa33c4a7447638ec61ed41dc949304be0e5a3b1c8b311521d8c1d054fb957a194455c50138022404c03d83a0a9f33e1c34954f7916a1912a7acb37089a2c7aa79cc01170553c62a985510e2153be59b8baf176a2c7c4148bf4a9db1a34a6c842ca9d7197c65054e9965e10f45a254e7a0021a3264fcc9f1705539659b843d1699538e4148dbca9c32ccc21e8b48a9bf350c5d354dd865a2272a6dc01102ad513659b8ae9163e2d341d5843728995366346947929af022470554d59222)) (q (ReplayFast.packedGroup 6 0x2b405880112aee337c0e9556386a635b40f681e92a3e0bec16e956300de198cabac0c90c393a3e4548e8f0c66004430e95530186546403787d505f60b72aacc5272756549434793150c3a327c33188d70c9222947478011029655d2747ce8f2ab15496a4480cf28ba1b0c45b88a92ac25494aa6c0ad002218743819576aa4b0d4c6b681ed03d2547c17d82dd2ac601bca8dc0c925b9517649395250cda1c429d5d567273a327a879c58521e50c9614d832505b93cae1d58f2aa69f553446851c7937a020c4f4844d22513a3e15293aa9473374404682e90e821ccc1c9954928ba1edcaa18a39077a13b49a7892521fe12d4194832f00de3a3c0de907f238d4d3e3db94892ace4d3ca88834b252e0a940f85511807a00fc88c545d85d2313458251a191663a94a3291a114621f7c1a5899d2a3606843484a39947255246e8808d28ce0ba43a0873307261edcaa184ed2af2185ca2e95112afe43c62c290f0aaff1a7437595730cc6074cabb55118112021c9a881970342067443280b502f65442a2ec68f0d1a161453a954128ba19e41e0957f238e01a4a6d557f84620e5c057803d06963bd4a8f545d916a517498b88a90696020aabec43d2af72cb43548b28aaf31874a8b85852af21a3c34e9467166e2d346548bbc9eef3ddc5a55579aa824c5251cc08d124e55241748733072655e43d08ea5116655ec2768c4d1152033c9a8834b069a28e4ab8866d07a555ee75284ef234228c42d6899d0d92064c38b5579811a249caa48dd105d21d0439983930f6e550c27694892ace033cab886170cda54943818d6d2aef554c345817b2aeb01bc14d832305b955ce070923919524c6aa92c9270d1e1c5c0b79524aae3187438d920b024e02fc08b8397252e00faab6c34107720d9a6e8c2e91ba255b45b9556f85a610c2ab6c4ed2ad155ae4688b06aad34adc582555591a22ec45c28c0116c5508e361865f2845550ea3284ef23421f643ef955300d6005caaa808910c938d60b98dec9ba302346e882e90e821ccc635842b1c6a1e7c3d08ea509de558445495431162327e5ce8b4d193e2ef2ab0c8a5068a0d1ca519558aa8722a43b287db059a01bc066836b25ba0f4271ac42b18d6374404682e90e821cccaa484ef1c6a22941a2834729460214aac4e35885631aca3388a9116e4e7471a80c50c3a18cc3478173085e0b343ed88152a8538d6893907f1c6955660418d6ca8471a3ca118640a73b0224aa086d90d1d37461748733072637449ce88b3160a4adc1a083b70b520e643b487d8a73b374404682e90e821ccc1c9956913b61edc1de9561273a55acaac88a9116a55b42c287d91da21a32ab6d34f1c6955ae04480872a82219434787db03420b3453c8396aad3374404682e90e821ccc1c995490f6e55849ce94892ace4d3c71a9559914a0d2caac534f877a0044118800d065203b49a75567a9121b24aa0868eaac34adca4985a92a2d55264ed82e8a9131614362868c9c6b4eac15282cd1c694eae3ed8ce1291221926e8c2e908563134215834118d6023417487410e66276c27787b72926545c0bc80c50b0a10bc16695492389276e2758b72811b0ba4399808d290e230c4658d431ba2276c9d5953502e637b445488ad11be1a342d4903d115655849d95565964a2cc45948e33166954d634786930db6382a9d5c8af11520d2c1a69449224e1a4a6e8c2e9011a232c461911f1a86521c399839309aa1e1c5fe95650d3a1b7436b88df11c650f4454951f0fb21f6ca9a85a914da40f4041834d2ac22f2c9d58bcb1ba155965fe82e9011a232c461911f1a86521c399839309aa1e1c3478e590d1a05cc2d48f8700de40f4a9e82cd29b6494c46e88a926a25584293898717962c0c6e8caf715e62bec6e88afeaac701341e6827caac31eb4871555f96fa355c562555d96fe355c56343d9965a2d0c1ec8b14aab713a4aa3d03d15e90b0643c82c110e5544e55d8ad91e662cf2859cb650caa2aea52ecadb170246e459f408d8726023436e82e913c2276c72c808701121d0439984d50f0e42cc34785a903220544a8e80810faa297445288ad11ba4fbc3d680cf0e2e2f2ca36cbb9173a2ebc5c18dd116c1359e281875a94bb023417489db0e6628d6a518b0493b71b7404489da93c31b7404490b30d1e16a4705883f2a390236174873307262dcc27684eb011a1b1c347931520ea27845fe951313db00440a5953d00dd2786363868d056654b445593ba8ec72c3458e8b19163638cc58842b38d8e245c3848279907e23da046c2e916e613ac27687410e660e4c1598bfd0ec627b445288ab115a28d43db808d04f2004442b953d2a320ca43ed806f0c3a29740a58d6684f31e1c1c982e90e661d045b984eb05661d8c4f688a5115e22b451a88ab0f6e02345e58bfd09aa041413c868f11d2547c00e89e113ea275c6e889ca84f34c540ab861d02e605bc13c8678811b2ff449695130022215ca9e95190fb623dc53c861d011a1a2c6b3c6791ace51b405a5513aa8e35b24f6c76316e60acc5fe82e909d613b439983930f0e22a44f6892d2a261b5c471943d2a3e1f6ca9a87b72ab2555caad4ff9961a2c5458885f31ff1556e01f808300520d4c155832f1bdd55665f0834d077a28e2a89cbfd0d1e23e472c93150166338442b87b700263d84a45911906a527b688988f511e6) (ReplayFast.packedGroup 6 0x1e843ce808d01fa230c465829b0e660e4c51892c59256500420f84ed15e928c646583ff118623ec4908a3109da40f48d08b0315de2bc45678a1915d946864599359115128c67529465234228c43ec87df0d92205414486910272505c961ce3715a62cd45918b0908863ce289cc2e9011a03f4465829b0e661e1c89c87ab2a8613b446188cb130624ac8798527284640f447d8b0725862bc421e94aea5872c945988b3523f72ca48f7c81f18013dde6548f7711a144e646188cb053623ec3a087330f6e33c443f8ecb0fb616a4a3282cd207a3bc40b9868f0d3a3d565838c9f9eaa2bba14dc4eb2ab503f604682e90f0e0a6c07e879d0f56327ca378bbca253037c794502b97622bac5b18b2120de2e127c1d54b1b4a2ccc5728f2b1635327e58282e9193e22d43998be09db72e5c59694e31685327e04682e901fa0a6c5de879d14731ea43c3947093e70e6408d83a0937753ec32e865516a51afe592843d167516d62da8d3f1a6620a4634803904261f2c0c682ed0512076c4a681f11376021435f80a10a0627cc62c49db8cda466a08cc8d111aa0464a7047d580f63d841cb41199052293207eca390536023417483930232276c64f8b73160a40ac4928f8309da4adc07e93ab291e4e1a07ed02b1f06519c3a0873309aa1e1c3db88b10faa13b4a3a937101fa0c9434e8edb1892190a3eacbbb15d62d8c5cf93710cae17cc3ea502ba88241d27c1d4670e821ccc7c194670f6e22c45de8b0526e20f4476a869d1db60dac30b92489fcb1b0c3464f83977a1e84a774c9f993e2dca781d2b723f5327e64f87410e662c145de94671b123b6c276944128b53b6e45283452819362634e83259db60c945994c9f93b6327a66fcbb9175e53d40024c9f96e613b464f8bbd28ce0e1c8154c4797762edc5d88aeb27ee2c821c3c69d1da9046651c829b011a0ba43a0873307260e1c45a8c4719be1edc7818d89077a217ca888fc1023136263db88b51f0603e46c4803c9f0b482c38a4f839a063e0c1a5834d1fca503404189bd087a44a2781d4651ba3519c5de8d67a99e374266fc7330726337c07c94050079337e45a8d671e0651ac7a283a0988f22d43cf93f90d3a519ca95438785d21d04046829b2a920e1c3d08f8509da311ca3994cf28ce337c468869d20575174815868c9f0b5194a3994cf28ce3746652868c870f0ba43a08b7309da311c17483930e66023414d8a392a922dcc3db83871ba23e14a0280852a6603b496f4f859c164b0a747c0af007937464598d6728f651aa1c3c08d05d20e4c3998741053628e4aa48b7309da1edc4598dd11d1e1b14a0280852a6602bc34894c10baa1e141c3944716093a3e4938b730f6e22cca338e0b287a51ac067823d2ae24da43368815286e1a4434e88d11779374617483930e66023414d8a392a921edc459899d1ace51ac362940c9acf2674459823d01060d341d04d3d9f0a2ce2526cb31087a2d1a51cc29b0112382c7e54a35a99e1d8c5fa8883aaca2cca3eacf67159910ae0cc8648864b354459a429b811a0ba43a08733064a1e743d58b7309da43cc526842b05364e7442191ef22b20f7c91c931b1e563e8214dc42b05d21ccc5b990f3011a0c943a0829b286244e2215ca4d05d21ccc5b990f309da0234192879d0f521d0451c943108561f54a8e868f0db222dc51a47d59472501c7e58787102a220c3ea868f0d3a1b64aaa47d5aad23a3a215c7ab0f3a021c1228a391f961ea43c389291ace205444187d508561a3c34e86d91a7910ae0a88e8f010210ac1a281f0949b0ba43998b7321e613b404683250e82293496294311ba244e689c89291acd4b166e8829aa38f1c1c25c429ba1e644e43ed951f238e0a6c34792c50c3a54640709239087a51fa962c7010dfe359a14dd4211de20a6ca6d51c7a1e6547c3ed931b13ba546417a829b0c3a50ec778814b0d1d44e68a988151086038491c8dbd26352936174873316e643cc276808d064a1d049a888a9116a28e4a188a4d1ba34ffc5824a4d94721e743d48787125229346b3d37d0fb529367e588150faa2934347869d1a7b454caaa4a4d82a202040f8821322a6293466fcd3d1b7a2cda526cbb116c6359c5c24a398d921a3ca8e819110fe220438b4325811a0ba43a087331ba228e466f87a116e613b452695250f423a943cf91c728ce229489c8f0d258a1f6ca8f807f05fa0c94a8c93690d1e18c430e52c590a61d9c8ac923919624c6a89cc8a528ea3b34962937909e626f489c89e8aa4b3a948e388a90eca4e76a8f939d1609517e0bd806e864b5084037832529b54e76a3a89e4949b0ba43998741011a374451c8cdf0f423a941c98b7309da471ca2f8925273a021ca8e8a4d1ede1a3aa2fc6c90d1e54749cec7651469471e582956125013a3ea8e81470faa517a66fc08d1472374417487410e660e4caa487b72a8613b48798cdf1d1e4e7449293ab2a4a22a4aa0868f2aae471c582554182de37b2a92c8b7291e1a3c319861d02ea01bc77c832f079212d2a47d3151fde391a9d5d0ff04ee12e29ced0f319be3a3ca33939d0d1e1b0c45b88a92a9a1b0c45b88a90d3a43cc8e383532a3e2054ab551c79d9a471c962539da62a523a747d0f3010e559c9ce954110ca249445b868f0fb622a40cb81ed05560cbc25c4cdfa756549429395590dd63a3c45295612ac6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1baab0cb690be62d42aadc16d128d556656c821f161d51667ff834305965162a83d507166d555e41f8be6aaab2d345d78bb51a3a2c7a3b2d4dd0ec95536020803d0c8144ce8998afeaa972c9456b8b5b161a280459d554986020bf489255438db61b7494c8014aa5f24245a54c33882e30caa4bc341292d54ae45a8be093eb41bc4fa55258daa1b6400a55198bbe218aa8ac343115152be19684b8a7a34f445de5293a24e543a8e2d2930e25023604684c9003252bc8e286931f96449c4654ef982ea3be2a82cb510cae2da294cc8ab25315346a688b2e9f8b22cc7e254fb9642355c566530d87e64c32a71d4e3120223fc5a154e3973e24345a754afa38a02342648693029a52bc5b592899196138494454dd91a22354414947aa95f138c94488caa9531ee4a2ec8ab2a5d51668bf83f4a8832ef4a18c8d50eca354492d540d8f3a2e9a9e6c69d282d2f565ea93cb87520eac56a53ab8ba2177c44e51c5811a53345d347659692115c58d43939f9643ccaa9801481a71ccc454408da38a0e4c04680d327964f349d58764a79b2a2434593f48ecb4f343b287d7914e1a2c3eb53cda81a16a49458b049c9f0d3c72751c5a756232c58243e9a81a1a2c9fa90f307d20ff415082a700de05e44f293cd28950fa61a883e901064712a02d3e50d1650141fb540d8d260fb43ef53f5869e51029e6c1a101694f2e06993ab279a2c124f0c22b061127763ab8afe885b213448c94dc81a7034c9d58afc872b46644e340d3885a02349d584d50f0e1ccc3a089dd002e0d3c45493cb0f561ea402789e128ba230c678927f119623ec20b84191de2523ca3286931f960fb40f88213281a022c36a8245179619cc1c4839501a64fd4a2c540d8d3a0d3c8e78b0711aa51ec6998b0093c302341a788a913c252a436d86c711be50c4a0654a9869e1a34a478e0b053a022c9f753cb811a1ccc4ee834f11521d0421693ab27962c149e488cb082e523c36286c30d92473c45b548f8d1a1a3c2d4814d00dd511658d844316914f2e046873313ba0d3c45493ab07264f2c34688df28894f2ea9a814d069e16a4037829d07ea105c58249dd811a4eac9f98f5f0ecb46644e8442d811a0e4c4ee8ea5222a4f2c3b2842d069e0aa4009940f82a60ff23b2c7a30f4a5452216c9dd0e4a02349d58393085a503c39288a50eca232c73f87d9083216a4037540fa91e27429e6c08d29a64ad2216d3cb011a10b43d39001279910b64ee93cb011a1c949d583930f72154ca0794a9114a1d949e687db0b5210b434582a100de18740bc83f6a9532794a47c3511151503e61289d0a7972774392808d07264f2c1a78ee50eca24d29e5c9dd011a445439294c527961e74a2e8fb92792105c20c92b500de1b24276944b13e150161a889e4a79b46644f253cb872622ac4278e492951277604693ab13ba4f2c3d187a5200213c49c3919900da08444e8834f0e52501446588a907da4f32a02c9dd174d4f2e4ee808d0726523c9c3815302aa52bc4e3940f0f4e539c9e5822f0e520d3c3628013280a0a8c13783090eca22a2a07c34f270e05343dc84e700de0a74a0783f4a95f22aca9686d70db650f44e387290026216c279548f93ba2daaa3ec34f280b1ca4a0282390025277604687330e821e74a57938709da054c0aa814d00de51f4a4788a90eda52ec4ee94d3882e232aa5dc29d03e12776a47808527e61a744ee547d82aa51f2a57c79f011a1ccc3ce8741275651948cc869328fa523c454876d160a232c1f681f113e1523e452834f28d52776a3388a90eda50144ee801d1aa22762a3ed1f907d60d3ca3e546b81060214040946aa8ff2ee440c8bbca4b7496c58e547b968e110c58c541ba8360072a38d537162149de037840b24ed51769d58b04a3732ecc5a491b915c9510615483fca8130d0c20493e6a7574eaca20808d0c2e50243a0944789da3ffaa20c08d27560e4c49e861d019a03145d3834309da45fc03783f5053a279251aca350d1950de1b6812d06cd508e4eb89cb003a27d4a0dce3313b1505e9f188d0a81b004ca028ef505ee22728e7c013046e5012433c867239d5016a0d801293bb2774a0d931aa7c31b1c9f053f9951202149f2c7d92aa621929d5c08d127a2dca9ced4e927c93b3e0458ecea6b308f41cc52c5aa66461a90cd517270e382c90ac089262944e65a48b1b175628045724a318d263f2c6f645b5864a2dd2277cad914022c3a07ec011002603f21c3c4f91a7d0ba65dc94e500b10a6e5ab8b7918022e5a07ec0811ad90236174808d01fa230c46585b50f3a4b1417485b50f421e740468a3101fa230c465829b07fe23ec3998921070e13b48d0903d160e3e549614387a8ca13bc7118b75189a0e1c3464d679e6a01140dc45b5811a28c417480fd1186232c47d85b51ace13b481e8983160e3e0e5778af1230636f26b3c29b11f61ccca328d670f5633c45ba91390d261a347e5869d1c6a019c7c151399796541476d921922722c9459892151651486659f8b4724322cea89cc43d297632a26b3c8fb1ace2dd251ac633115116d60468a3105d203f446188cb053623ec3a0873309aa1e1c33e86ef123a24843db8a3509da4e1ca69903d0d1a159c7058089262a38d4583861d299e192c81b88d311a253842da8a4c946b1d04a3284ef1c463f94a398a352a2e524a518d13905d2) (ReplayFast.packedGroup 6 0x1e1c5d78bb516c251bc414958129e75554a795581876e53946345555868222d45f087210e461cd49629376a9bb2c945988b33105234fc60088d109f22ca434e9491916a4c5c5f0544b8e7a023251ac3e9146a4d6e3f98f9f160a05341a1917f1d2e0fea6e8c8d511a2496c40f947a946b4d6c1f4873f0e622c1451a944b0b563742a25c343101e45fc8c082cf29220fd251acb0526b60fa439e873128961eb41a194dd101e16ac51a8b72a9bb0d0ca338411059e0fd421a93f9188d512e582935b07d21edc70d944b101e16ac5de868d0d3a519ca184a358c3222a451a88b6a8970d0c20882cf07ea10d4a2546338c661862a25d46727f22ef2205c40b059e0fd2a02c43527f3533c46953e5aaaa2ef29adc3e90e7e1ff49ad880aa6530d24994535b960a3ffc0668b729127228c87486c70f521b5c5828cbf16e51f563d487ab07d202343a58b0504021f54239847108ea224c92ad44b1849224e5fd89f48fab02343a58b05040208241a187a907d249548bf840906be1f5444785b3112622a446f868e912745fc2bb820102aa054c1f694a111251f561f487d507fa56042d386928fab05540a983ed17f6224c4578e170fa9224e3d487ab048627d44268083061215ec449904093eb00548ac83df1f423d844eb8041130e27d292ac3432af20fd40aa814d055a2fec0378083115215ec26988ad0a55455e23984751f512feeac48bfaa22f1b6c88b50b796c2140c5c14a39909622721f9c84b11ed0fa604683e907e61c7c3a5893d11862704acf8a391f721064037857f23324fe251cc2d71f71270638f87ab10fe28143ed43f387e6455c1f443f393820fcc51c83e9118623ec3d694cf26b61c8c39095a10d3a566a4e0c3f314720fa404687b727921c8c39088a71146533c461893d119623ec4908419082e01bc30285b313821a74345940511b210d485b49c1984a1a3c1f389c0a1e311bc236801287e728e41f490f111f633bc1f950f187d202343a5893d1472533c87881fb040a230c9e488cb083201bc92a89d126b732946125255ab3a15ec3829040a1e30fa4046874b127a28e4a67885d0f6e281487881ff03be230c9e488cb1242106419f806f0c0a16cc2bb8ea729b943c63a5893d21e128e61f48a3922af24f45834a3987d224f49f287230e42229c45183e924fe33c4a7187ab011a1e1c8ab869d24aa230c465888f0832105c03785b30d165684a0290b708de28e285bc3fd216e4d6aad0c9d91b4a272a92ac0890116512c04251578e461c8445388a3184a232c347957124aa27644e5803f07ce37e41d09156ab2f309404253e587d224f458387ab011a0fa43a5893d140a49fc67894e327ca07fc0ef88c31196223c43f8891083201bc2d9857729ba10d41f38c970d1d52fe46a93d518d252faa6ec34f07fa0c240a98012a7cb0fa449e93e4a80b537458051b186a246c29f2c08d07d21d2c3d590f184160b5c4654867a2fe0fda1f4d5970e3e219cad090f107d250440d18d6c87d343c49f285870d1615fc9fa83e928095686acb871f10ce0234ad0959f184a27940ff92b4ab431c7c3a5559f8b0e134c3ec85dd27c9565e5de886728ce5684acb94cf2b461eb4acf55a391a610d461289c0ab43219ca339597160a02343a58201041230945b9862113ca1a3c346857b0f05567e612959b8e461c844519571010a272c4ec80410102020c4eb801d0c92566aacec68f0d1a05342bd806eab3738cc97f5599976a361c5dc55978d3a537a4e0c7230e42229c4519571139600fc4e083a118de455a8a1c621228618625f8cbf101095656046874aab23102c73194ba895b1c442568712ab1f1c5c2ac8714aaef2814abb820a90cf5644433871f212e1eac0468b0506861d2c10082412b1e068c0d086d91d0a0d7c1cb93c4ab270f1495d559190ce1c7c0468b050e96082495a558f8e3e425c87a8d6cab1b004c00a801125fe19444eb5177869245da84bc843212d411e823820aab1729d43245107802a3d8488350f58b0a43d2433cbbd10ce1ea4046958b160a563447d940722a62dcc36286c9081218646b68703295f1174a57558d8d3a2dccac7958d175d563e3258618ab1b23444148b5d1a2a2dfaac5c8670d86501c34e943511a128e6236801090cf2ef451c8b730f520234433957f960a32fe30c8621019619e2433cb730f5202345828c2510ce32fa87fc2091ffd32fe347868d0c4229d4abf874b041208043c1857b1395219e3d48b73011a2c149b58787197e1eac4338b5d15ca2c6c563821f1bb207cc3a587210e4630944ec4867960a28e4a0387871a7e31a427c8435184a2dcc046936b14721eacabf874b0d1e1a34310814d1c8e219c1b1836521fd32fe6fe87210e4632fc98bc8b5262e55fa18fc951131e0c7a51ccb730f521eac434808d0f0e1bbc30c86210c9619b432f80b714722aac5338bb1176e2bac5b18b85159a140c1da80450a7214dc3aa9391022216f42cd80dd180a17e2ac4c5810109561e2c08014ab0b1c8439180831cc1560e390872313e15606714937caaff228cab8864890cf0824100806f0aee15ec2d3808310cd55e664a83fb05fe0ab265fca75197e0102abbc2d707f155c63908723007955ae00a81530d2955a642688f6aacf55941ee8edd9dba34f2ab2cb3316722cc45918d1d16113c060278f00aac740f4a1b5031a062)) (q (ReplayFast.packedGroup 6 0x40f446355c382a61a3a772c72d069e3b92961c25f2586570c3f58ba6ab87097c3da92c32b7657047f295b515f94fee14f93faa773404406693b8ab831fb42bf95bf8c0e139c2d955bd8126025424a55bb84be2daaadcd28b0fd6232a7d0c0111f4156de60f8b0ea753559c73f93a8ab6b40f446555b3936217daad8d17f0686559e1fb83f5029a559aad7ce7f256956ae06a810e94231cac5085567854201baa88c039006e1d62a48c57f0b654e3e3358618a3e30b2c8f852c3a586097c5d38cf1253e4f8c5a28887127a36f4597537f83661bf2967c65b0229339649181cb19c94b0e12f8afca477247446451af832205bc0e6502b8c4219bc7df4fe584be2e9a66fc65f0c31329e06a811298c72aec32e8b50988f4c4c1cd4c0580da4b3a51ac57b0105112e1d883b3155d0fa659888291665097e225825f07d223ec9bf8cef1776318ca7143e984be112ca2583e904be112c51a8cef12422e7c6788bbb1762512c3c38bb7102e337c20f8c050f5a0f0c1038b6306ce17cc453874b0fc621ca602c25f089628d466f902b19e2311a51ac25f0896512c51a83e98e3e1fc41f4874b14422c1a51ac25f194e2eec5d8844b28962edc40b8c050f5a337c10391af146a1f8c4fc8427118e51cc49594911fc928d6465874b07fe230c4959473146a3f943618a75262d28d6a3986c3146a1a3a8d7cc0504be1eb45b18ca717762ec45db881728e6097c225878707d21f8c4fc8873029a17cc34786c3173d301612f8ca717762ec45db8817169e1e1c575831919be3a0412f8ca717762ec440b8b4f15d60c648d78b390f6e14bc5338aab08961e1c46583ff207a1644461892b0dde2aa49c88d871e7216e42fa843b180946be12f8ca717761e1c74083e899bf097c5834ca784be112c3fd83e9194d28865108fb8994f2ec43d58aeb169e2ce45008b21160e1feca2588cb19be4b141b28ca699bf0d84653c62116e9097e225825f11f633bc4e0d4e318c64c3212fd44b0896097c3f8871f0e9627049c78ca7040e07ec102923b0afe3ee403781731f2e337a653d44b0896097c3f8871f0e9627049c787b7194e46bc20f8fb8a35f1fc438f8a050fbe15fca004ca78fe2232c461892b201a2bd4510c2d70fe21c7c100903d0afe48ea12fcca7271e112ca25825f068240ac51083b9040e0dacab68427207a27e43a588a30e421c8ca8b95330aee340c086920700f940ae1a083b7083e0d9c6c4c73f11952886653825f06822704a67938f089604649fc869d29c228843f189f90e7e109c1b6817129221a42510d38f13821edca67844b118624ac8068b271b7a2cf212fcca713824e3c2258d89144233bc49087ad299e1e1c9fc94df086a1a7412f87e30d1a159c802c7c508432ecc5cc8f2f10e5097e3d6944b1196108c210924f200a097c94b874b20565442802d1191f0e1a3a510c9c1299e4e3c08c93f914421a74a7087e32acd3e0e30c865f125528866c4938f13824fe452687ad0d7e0464a67844b0f0e288433e86ef031a30043aa875700721404176895b20362a8a6c4c9c1271e112ca2587b71b1227e4a6f869d15ea18840b8868e9b133e0ca6f869d1196108c57a91af2285329e4e0938f0896512c80292c3194e27e44029555291605c46c4868e994f081c3a588a72aaa0f0c65352c3a00a27049c7844b25861f8ca6795ab2b0156b61d195a11df956aea67832517ea1a7458d9567a9221a32aaad4cf2aa94b0ea6788cb07fe107c9615565963a2b4479c8b0aa00b27049c79004aaab38dcab2500595de401458154dd8d921a3aa48c5670f894e3e22583e913f205344e087f1299e337e468869d0d1d2706225944b0ff60fa44e08cdf0e3e1d2c104820124763ee42bf903c99bf27042258c630ff60fa467887a90f56512c3c39491271e337c4148b6f119632fc31083612aa9337e3c387a919e253746318cdea71f4e3c8c4549196da232c310903d06ca0314a8b857b0e961c8c4e5538f9c6e20a45728b1b14022d2266fcdbd02322d0c34e86a919be2cfa51ac1392acd270622587fb07d233c4a258f830ff61c7c3a589c11185112e5de844b28ce512c3c38b05146a0d04ad587ad07723e045d78bb9103e4e3ca4886c319bd56ae5d7844b1772207c5b98a35160a519c3c387b7201a524438f88d12a564f62ad4c66f17b952465d78bb9103e1d54a6f84f90d3a52449ec4f81840e1c7c7c0874aab4f03b401e55a58c962f045ee8a40a58b0d043a5836b11461c8439192c499bf54ac6489316946b112ca338a3519bd568e39f87f322f55686063836eab032cc45698c6f161153ce324854b0c854e3e5d78b61177247bc5c1502ba03246b2225d44b160a112c3f4871f0e96082451a8201247615fc0378b73202303343104fed927e26d49c749bf831626fa360c21d1fd9112e3d487ab146a1e1c5829581280e454ca798bb116722edc5b1844b076e55545c28651205620ac41686c12b42499a4dfc18302251b065b18b851762140c5338aab0dde19f449f89bf0d8240429c7c5370a72166c2fc502b98022e12225cbb1176e2d8c5758a671556121c434902b16424e3c1d5821f159a01141298255272241b43ab8379057a171c225831ea9e71ea43d58787175e2ed45b0882928de0edca795581ab022ef2ad0c18b1a29567e32880dd234956260d78c10ab032c1451a87a90f56) (ReplayFast.packedGroup 6 0x134c04256438112021c4305641923633a2acdcba70f5a4d442ac87d504be1e1cacd88ad2775566e5dc8baf176a205c5b08e3317061d5427c86492966199c34780af11ae566ca508b04a6a315645d387d526a22dcab1fc91b22bd563e21a8f38ab0348b43465351a8964034ac087b68ab32dcc2ac87d526a258fc43080872b1d58fe5b980892b1f2e9ca2595faa6a32e9cac787ad0ab2097c42b88550e3e20543c38d49175e35b45749351115e35c458f535195d22ebc454935118de2c7aac7cba728961f543db8b732b033a8434786210d1a15fc3c14ea1840a3da22accba70faa097ca7885591d421eb4a014ea196e61f542ac8ba72776512c12f88ad2c5639222accba728961f5475087b716e61564afd4ea184be1f545d3944b0f5a3a84309958f0a562dcc347963f2bf5547eac08b31166a205c59949edaa3e27b4041559787863e02ac7c25f1b76565c4964ea18e3e022c2c2958f0fc21f6415581ed0fe6006c3088ea1240a14a22acc24b0d1e15642a5963f828e3e7c50a94912a39565e4568e492b2e581c23494f3220d563e2c28a0ca9e322bc96988f893eb1a3ca78958f032227d2b05c8af11ea0c1cb055357a6ae11dc6b6563d832a067c09a563b878607e41b753db87864f6ab19c46908d635b2b02c32f096551e6a3c95faab2f11a4b038f60a1d322b48de49f58d1e19ac98a861a9127213423488f68fab581412f90e92c5a565c5b9825f0d8e1b5c36e86db2c5a1ea43d5944b2c66224c4fa87d510164af630c8621019219e24fac25f0f521eac45188a70e46385c95e89f49127097cb16944b110e239c44987d493eb00444fa5597ac0a565c8745609984a0202acbc25f2c7a350c12f963d2c7658243d487ab28961f5439188932b2e3094239847513e958f6405814d0d1d565e39087232b2d58ee38f883f0fd21f6c15092b4a1eb1c7c87a50e9ac0a097cb1690e8ac6f1b1cb1b56338d8e1b5c38f883f0fd258cc3ed50e984be43a436396050f5258de36b869d17965422b19ccbf145143a6b02825f21d258b63fd8d42a1d358143d4944b04be58b487488ad2c6623dc440963716e558e6347871729b706440b794daac6f55fcb1ac68f0c421c5c0c89314ac67581412f962d21d2246445787ab289958c6aac8379161d58be41f87e92c5158b6b168b72aa1f1cd4a87868eac5b5814a25962b8d1e18840cd9314ac531c7ca0887db2c4f25ec3a555d78b0a575a95cc411257158963f58d42ac471a7437b5621915a3922b0fc4692221438645790e0ac1f36e4afd52bd88e222bc95e9260ac1311c4b0451178dae445cb07561dab7a29fa873c8af21cd586e5a28b9516f62c5c6f08ac2ac332d345ce8b1f170637845655603ac062dfab02d605174e2a545b55617985e22bcb095117915a53b4a79911721d22134a585615909a50b6009942cac270224045884b08f623da6a3d4db002a351ab08d5870b15583e36b88ad29da445c874884d2c0e441ab06c47711e5582e23c8d6cac1322bc87456078dae067c0cd958b0d295816a6a825eac072d245cc8ac71bc22c6a18ec0450639562e45694f32b1558060e48716abff0f2425d55fd88e63b940414de7915e379aafdc68f262a18821c9c72b0b0e0e4aafcc8a506d157d61e395f5026557de45280c7286557d613a836ea9db1b5c6dd53b9a2f648f61b680c707a136e623586dd11ed0a4e077803c84bf097c5d4829304be36e447e8ba49fcb32dc77b4db99fca097c14987b116d62e8457e95f31b724ee4495841f119611fc5d18da518d21a74a7693c69b73097c5b582930f623f9457e8ba1174a19ac30e938f247a5364062808d0b6213744e3880d053a36e48c754ed886a1a347f98c3b231e53b2af9c8c71186105481e85b10b56576ea8b8620a77345bc495841f11964ee45ff523dabb6446c91e94e900b157c660b88c6abdf1a3ca7980af224d57b657d865b156157ae17e81e7048d57a60aa8084abcf19bc30c55e590da2bdaaf1c22d04f9578616b82d304f93a5e20f836706de0d1420f88cb0fee2ffc3fc8e970182545c2c389309d2f053474b91ccabbf1f4c0f8523d80d656d403483432752473495a82ff05521b14364923cabbb15dc2bd852cabb72ffc04688cb22de40f4460860529215766307855cabaf283495a55d5973a196c56555bb855207c2a4dc17502ee0da2725c8a51c96526a149c25f05262ea2704ce09118556e648f88c9097a07144e954bb8cde466a9f1c8c7110e232a95cc29d03fa4ae29e6c34f29754e061a783fa9edf068c7b752c385fe0fda827c29907e90a4e14988fb2b763f9454ac8c72392230c4e98e0902e64e02544cf870c91256600a904e8b8b005c06842ed8786080c13e429384be2a249e68a891fca4b0c3d7825f27c60a4c5978cf11b7a2d12149c78707aa2e8c5ac93e317422a5c33e8d331a7e369463482ed0b8a13f454a895912be1a3468f856705260aec3e254fd92b2257c1498d1e951357547f2825f29fa1fac04695b900d601b42bf949123322a2444089c70e564e8aaeac25f1fca1a745b587eb011a1a3c34688cb1a92230c310857f10fe1e0ca8e84172629574e5a986a916ad47961a591e4aba34a44ab355cf964e32a459e55cd83824c52ae5c41104060d0c1b355c9810a162a982c01b0e564c12113c923044d571e023853aa39b0d0c8e6806eab8b))) (q (q (ReplayFast.packedGroup 6 0x22ac8b054c790ae57f2a12c6d32c7d0bb619782eca58b1d3c962535991664d62a10c14d28414e5632f9526a67f068ca635339915a4ce2966c8ad25994cc6456933ea19b22ac8664bf391622fca96cc8a3272935363948d4ca4cb22bc96c51df8e3a477a881c8ad2205476645791d8a45322d499852278e46489a884c8b524c919363269108a42722ac9095197916a48a24c5c8b113153db61a09196894f129c6434eef847a3db276ec72d1ddd3a861ea8edc9127246444945598e4615626cdcea11b354b6e1db94248c63176c3184be391662f8a917c34525b54576045922e9c6b22ac8ae4aad8e3a2ab2016c92100590fae1f58e34aa830644aa0531d91de4c72912c3432449450626491409a4f0f2469356898126025424b4f898fe23e22b43c6ab035a1be2b42c82117d15a0e416822384461d5ab40c6a91b4943d63f490f4ace31c7c3f887452ce21d1ab3fc71f0fe228843a3567d8d1a51943a4874d114e20148bd4e8991823a2481e555faabe2c62b3dd679119605cc21456798b562032b1ac8a11d5218324b6d6351605050e4b681429cb7396c5b25677a2fa081c14382830652091ab3ac2072ad945f6100917cace708046215671a8ca59b6aa9897b0fbd59aea2788f8874f0e9c697566589f2178c2ad40d1815605c406856618a5a157ab2dd65b166958d6578890f15f5581e4638cff207957bea4895b4abb30b6492c8367015a0342ac5c303048d55465dc881f1779551e5d2881f175154fe044953e8dcf1c8c373553b80820214aec552faaa22ea2962d4cf102e2eda39ac7350e624b12a17c013285d547ea998a22aa1f0b44169836ca9ff077c01f5351a9fe2c9a927c63f14ea1a3289cd183160d1ed659b8ae9169a280458f412184be04843da91392c9e5894750964d1b3544e69a887b4a22f2cb44868b22a0271eb45b54ea1921624345cd4d9baa5e2d0a4fac8ad1b76366c47a47b5824223ec23e89f50f6a1ea45d347b596e6097c09089f51d4223ec88b87b5289655fc80288812c694016b1588f69d4327d43d58ba693eb04849d789f516e536e6b218db893eb048447d825f13ea1ec4a25962b2bf6590c47b4d9ba496366a6c4cd492a721a3a2acc80703fe1d2a19fc2090e9504862ac825f0faa3a84af7948728960cfc40a96432bf6048423e868f0d1a239446e85670bb233846c49005119659ac3f183412a3e1f1489c5005827238d40b98f870742547c2a8950e9b131f5475095ef28960cfcb2195fb15e9048612f85590faa3a84b2795ef28960cfcb2195fb102a521c3c387ad08fa1a3c34688e511ba04e498a85670bb2218467082fb024240149d982072026229c6c4874aa02759949da9661086e1d8a802d0131c6a39264658d898fc64012090c7ad04be1a3453a868f2b1652cc7c3867b024604840b98d8904f936d62ec858a867f156412f87d51d4257bca43944b1c9211f4347868d2c0e1edcaa3966d1b6a228c45288e12cd623040b98425207a1d2c19f924f0aee080412182b1061254eab35c8cb13f21cfcb35566f8c4240444fc95ad98f6232a6dac68f0272521ca25878711f210d4903962b08f6543c1a283471c6a37b404188cb097e1cfcad6951f227236d4b2dcbad16962c745008ae69b6b27dc6da550f9152543c1ff83dd2cb559b6347944b20562bd2b29c9f911961d2c16b8428aa8f1564347825f1d4257bc346944b115e594cb2b95fb2b0e59b445487311196449c00885772a8d59b66f68f4500d6162ab2dcb3515a63ce4591560784be1a342b385590d1e1f54750964f2bde392423e944b0f5a581c9d982072cb623e445188a50e9627e4460966b82e20db2b2dc7ad28961e1c3ea825f290e2f3409c93b3197e19cc103939f086a481c23d93152cca229c1a283471c6a1d2c04195f50fc612fc95796610046596cb34d6671635596e80296551b6a596ab33cb7f18422b1ab32c36d07fe0f74b305663973206d4563566196622cd45928b33210e2ca2b03d653262a4ecca79c2072925392612f9487115a3924b03868f0d1a4c54ac596611f0e02bca2788d700d605ccab894f30b16232c4548a7500361cfca59835302460dbab30c8ad1c92595c07c838f2b0e30c401e565f9b3623d2af7c7d51d4257bcb21947916d553ce45694f31f0e02bc03592510a26162aaf7c7d50f623a842ac825f16d62bf4a3c94bb165e2b0c8f095ef2ca64abc5a28b7b1a5e2c5ab2ecb4907522c6ab2dcaa314be2eb45a58b1d105648dab2acb7d102e2e026dacb6d16ca59546da55ef8d1e22b4a7996071f0e57bcb2cc47f119536d65b68a43150e2d946da8b0ea89f0224a275657915e11dc47c56558a12361ab03c8ad2c0e3922b29c8af08f223e2750c5590faa3a843d987f10e3e512c3a58a21140a1f7c2bf96519f721a3c16b940382e601ba750c55904be500ca2587f10e3e3a84a43874b040e3ee421481730d1d500e2ac940304bd593e489847ca8072dac57e940328f245bc3478d4902a2020446e8ecca05740ac30c564d922a3c62b25c57f0fb15926070843722b1566e101956ca8071a3ca3c8d490d1a051c2bf8bff2a3915663ea825f0f0e156437793512b361edc2978bb9142e298c5538baf166e2ba45da9403102e59045a683b106322aa443a8d872722167c3f385b90bea26c44d98951181e10ec8525647877603fab22c5dd0bb2) (ReplayFast.packedGroup 6 0x32fc10595e9064223be119936687d723bc23088ab0db61b74a0786c70dba1b6c45586210c3219e40968129017e50b404187272ea622a4b9c869307d612ca477c6190d8e19e4bb98cbf11561b6c36e940f0d8e188405f97751c2a23bcaa157759dc222ac471926d01061c9cba9877d2d8a08cc3f18ba52eea2d12bbbcf2515c95dd65ac8b951e4a2b82bb9c8ab0db61b74363892d1c2a216ca1657718d1a162c347806b1f0d5dbe36d86dd2ea95db60568352aed708cc3bf5239a2b24bfc07089cf074e48e2aa1d54313a1385670a926caed306d4561566ba25a23e2953c8592cd5351e95388590ed24cf46a35767869630c2af4c6db0dba005234ac6db10aa1614aeb86950e5657a2b24c4351cad5276b249238942b1c7c6e586e7289e14ac50a949caecb545c30e549da9465272bb1d0012ec21f72508ca111d7e020abb0d00114e21f82bafcac3162e2cbc1d38b7aaebb2b145be8b31074e2c62badca7101195d668a283f8aa6b54d43104ef991ea3be425b575788d24a62898d1310055458e4299162aeab1494b885753ae1e1334b884d539aa6288aba8c8530fc15d3e020803f01065c8c3bf872510c55d361bc8b1cae97006c009852510b62a32a07c729069e004ca0c885b281d5d2642d80830a2a33f2ba3c4732425544e5b4951316e15d1642c851f0ef55d0e24196acae83021c04083512d595cfe65d8012ae7b2d342218b1eae77176c2ef877aad5b5ab41fe573985f60bdc3be573785fa0c043be5715ae2a2dc2b9ac2a10fde1f6ab99cf7517515cc629e8712ae5f1de444d4ebb80d63aeab96c5d90baa3532b95c29d07f55ca6b88807d187a1df2b93c30710c55c965b28b69167a1d445875723807e01043c057218d1a1a3c0a99711099a01025f7c51f17dd2d4e5a98b5716be21b45ae571f802a004cb6d571d8e4e1ca4b6d571b81160224ac3868cae331e043bd830510c54cd699a84f2ae2f1454921571590322dba7c5cf8b173d503e3be823903ce503c9365713984a1a349f9804100523d342af57118f0233843bd570f8bb217543bd570d8efa17743c0570b8d1e05344fc8745119613a494557098d2a05541f896ff11515c1e2ec89d50d2a0554b7f9644ae0b1e346aa5703822e1c4ab80c7210e46020ab7fc7210e460212b7ed6b92d7d32e61a88cb8adf73cf426f8082913f180c362889f2df3128c38b56f796f62d645d08b1720de2b82b7ac8a511460a9c71e56f3866e0b2416983f4ade30b6410756ef984a0a8c14c959d01055bb60268286add75b9c3a296e98b5601bab73c74905b21d12b72cb83175e2d84b71cacb20d62c7ab70c20906d9557619684632ab95b7e18287e0941f283c52d8a9f18215b765038a53152e3042b6dc041007a1922108c2111de95b6619596d784620a12b6acb2d16862c545008ade93ab1c8c4ea52c3a5860feaab8c6430c7e03bc289957113aa3a0ab69c8a1112e0bec19b56d181f63d827e8c34f1fa15b36b668642ad8318fc3218a752d815b3e2b185610b5a183ab66c8d70d1d5b2e21a8c68994f329c32456c98ac2132c69653dda7ba2e82748c7e311823a42b63c3a5159d5b1646585b3251551ee24183f491b32364a3d88d91b4a5112b61c57b25155b0646b8694ad7f0b6c2194cd381ea334a27bc5b109ed57c6af888c2aabb12ec25a8177039d3b0e76191f0a9f75574b4094faa3732d24b3191b8ad7b3094ace89d891b3533c46c556ba18a004ca0c956aad771ff471f56b980d601a440756b78e3e0d0c10095baad6b01a41048c44ad67181c2af56b1868645fc8c083690412031c03751cd882a24f44fc8805100e05348e68c8120b60a8c6138482ad5f1d2c0468746a1af1e2c86b4e0580f600547b0915922ee3812b56d05d05595aae21f831109295aa62f9906510f15a9e2838754ad4b11d447a56a3836a329a0d8c1b10df158261888874a98f35b423a956aa18b531c1a88155218955ae0a993f5010e1b74b0485872ad5531e42b82a7298e1cac2c387e0ad4323544688435102a3b92926c7fb249a232ab4fc20722fa5a6ab4ec7f114425654b3f569b850e0a0c17b82469f833c8c1a0839b1f823b24a8f4fdd8e3e3f7271cc1851c715a661a28082ad2f2b0c6ab8b16ad2b081c8d95693829605eab48cbbd1ae62ee26d0cda11131529e0088015294d275e00880150026275ab47c81716dd5a3638f87e928215a2e00c801b06a558fe2d7860eac670cbc1028d26a8272334a095279802e49e239ac7330e6917c604985f0a5cf11dc97351a58cba46926ecc79b1bb11d8645887609ea3068c7a8524d8f52493292bc41d24ad4c261a39308a58b21a49624d4d91663532775c8ad1dd5465e1a691969edb104c7b65617909e53b43929113153a22b447886e100fe0bfc3f094110b5601f49188784abfb247494f4cff9242003c67f8982a9b3536430c5431919a50c2475c71f11d5455604a9154a6af22bc9ab553b805254ea93cd27902b9498645792608e6b1c7439a431f812a0c7aabcc3432af156461a79590aa07540c30c45f1804217c2973c85b25cd4db63ca8d36a5f322d497c535391624db23b0cf610ec13d4604393529207240c7a8525780d2495a82dc34320b554c64889616aa4f58cca42545980da5162984c06b2a61473e1a591ce8eef1ddc98446478776191a921c01b248549162389244a2c3)) (q (ReplayFast.packedGroup 6 0x463c57e43f18d8e1b5cbba43cb8dba1b6caf480130e5d0e365d3800b118d0c8636e86db0dae4cfc239941907be4bfc008941b13ad07765d08ba516b238cc5d1416591520d0c57e40b3ac4a2e9a03fc07f0166059436b81dd1cb21c944558bfd0d1e58ac0cd944b2e510776059807f0dae0f2c0b2c84f0e4a1b5cba395d718521d82059c07f0dae22ac0b2871d016621143ce9621199a5364b9440b382ca01fc36b88ab03ba216442d83210e3a22a4346868f298236d405995fb267610aa190c8ab0e3a22a436b89d506a20d0c99d96db0c92139400a80f31ff907760b2807f03ba5884455871d11521b5c346868f19ee58ac0cd80b30ec2512c70a41dd864207741f841658a1e22ac03f86d70d1e0e3434690012bf606640b2848f0a420104b8e88a9068a2bf21c6c07f06420e3436b88ab07e22164612971d11561a3cb908153281d0fc636b9747185249b2190c6d7115653ac3479395015e0664291852106420104bb894192c410e3603f86d711561a34347900103ba0e343b3842b28f10e3636b875e83bb1b5c347868d11565d1c61281532b0e5b6c9df801310b2362a03fc1dd00fe1b1c3478bfd1a9239640cd8525051701f4542407f871a077403f828b1cb23524427872511562ff4b15852528961dea145c1dd1836213c392807f11561b6c36e828b14ca1494279944b015a18821c6c1dd00fe0e341e5d4e72c5639621c6c1dd109e1c9403f88ab0db61b741f8838d152a2a6430d83cb2edd186e42787250c36161c2928a8500fa0bf488988870fb5186e39297511d960bfc889438d8db61b740ee8725109e0fc403f838d115652a4b88438d8a4a131c61a861883bb01fc45581dd0c3650f438e88a9071a351cb27974a871b22ac42288f111f253643be8919071a54d26a3cd47115650f430d81dd2e971a34b3dc71d2e1e382c3a296b92dd5351ea1e871d0c36077403f88ab290e1a346a3970f1c1550f60ee89b72879550e3ca8b58aa6b22ac47c92a72a6a1c9cb945535915623e423d92a7060614943bf54d9915659aaa1ec1dd0d1a4004bba540d865e12cc12d82dca0f71c9c39480808c37186ca2588ab0e3a22a43d0879d0f0e077403f868d0d1e02ccb1595fb0c42186447a88f9028e23ec40a87691b6a02042bd806f20f6593ca12866d005608243a587e3267b2ee45748d55169941ee33c940d025a4cf26dac01b03c636d42d5874a9a8f1a3c65f95fb028e594a67bc68d0116021c70595fa8c37143c30d49c99a722d8230dc1dd0c3626deb278ba68ebf22ac3af461b8c362e9a3afd62b11f1186e0ee868d200232fc347807f115611f430c8621122a51e4b158679015604b40b8967b011223e4036875f1a8e27242c541dd83ba26dc3ce828a8797013c00c87272ea633f43be95170d26131c11e861b02ae4e7c65f83cb0cf205bc0974a9592325d5a4dbc1dd0a1f2e9c1cac911152907761ca81dd051722ac36d86dd2e961c74aa184e52edd077614581dd174d0a2e36e86db28590776363807f2a0619e436d943d0e4e14941ca88ab0dba5d2c34e867d10b6020c71a877f014202fc109807d046608f4310953511e6013c9cf84d509e21bb40a588fb0b22232c83d83ff025e0e8c5978cf717962deca6c81dd0aae5d320eed0371e3a5d6c6c285f30a1e3fdc7ea869b136e26e4bbe892f00c20a2c16281dcaefb150443d575b96762c3450c8ad6a9b32c5470c8b42a87b0e5436e86db00fe22acbb797112ea6131caed51ab9b0a2d821cac6db0dba0e548d583f10e3a50b28d5c6db0dba238ca1693831ad90e5645586db0dba5d2c363807f072a1c9c38e975b29b2020c8d58620872b216c45586db0dba5d2c363807f072a22a4bbe8525287a13cabbec4e5281a18847e284cd2a2d0e5603f977d0db61ee4404945d011a0e54292577d90b622ac36d86dd2e961b1c03f9503115230d4a2e8fc50f725034374943d815a02cca9a540d8032139465f8352986b18c42638395899a576a03fc8ab072a1c9442790c507e2575c72c847500fd0fc645586db0dba01fa1cac3f1186a0e546d5940c97df1c9c5f78014986b22ac36e86db2e961b1c1ca83f10f3a30d4a1692831c2e020c48c888706a205548cc808d2586162c65f8eba986b0fc494186c7072a4cfc62b8887011a55fa1f8c395115650f4bbe871d13aa1e8445588a906860d44ba393f30d1a1a3c310861917f630d40a9814d07e200ac00a858b00fe23d4336812d02524efc036892d215612cabbec395287a5d1c347868d184a054cac38ba7277f22acbbd91f90e521d7cae488f90b564efabbdc34f0dd150f645586db0dba5d2ca1e871d11520d44bbd95e90dd235b2bbdc8ab287a1c74454834306a21b1c36e86db2e963b8404184e50c42186433c80c9160a5b0e4fc88cb2d865b12a1ec6db072a1ee4bbd943d011a5d6c376945d2bd15dee3639775997e2bf21f5cafb160634dc579439591560facba2839529cd5d1638e84e513aa5dd4454439587d622ac36d86dd1ebe503ca1c97110e4e1c741ca526da4da1a346128e14a9ab22ac393974487d70fac455977929a938564558e14aef31c744ea96e711525674bbac3512e4553561f5974711561a3c3468c2502a650b470ad70f0e522fea1f5c8ab0db61b74a07954307d62114a6a8e14aee7183444d55438d8e1b7436d88ab0e3a5b9c3a4976f2e22) (ReplayFast.packedGroup 6 0x21ca76962108d224b41c6d5fb29ce13b4b288f8885670594159964d0dae1b1c5e5869d00fe5422159c6c702ca0acc47d94b72392366a159c1650d8e0acc03f87d5072a1b5c5e5838d0d362e9c38f87e920b22ebca5087b48e1303b41f8469b8dba1b6c36b869d218a275c1ef8d1525fd127e70288af22b10e3661882b38d8e1b5c24f8cbf09aa01fc0b28bcb071a1a6c5d78b610f1e1a7438488a3114a22bc47482b3145a1d7c3eb86792eca187450e80cd28963e7c82c47d7819650cc8ff8c6b040e13c23afd3cb1a2a553a384c1650db61b7436b86c7125a3b3438495e929011c260b2807f10ae379c51688f3142a0bfc80086ed0fb91a6e36b86c717961b7436d816500fe4314ab595e912b200444eb83df25fe00743c785030be639bc65f449f960a0e360b2838d2706230c4638bff02e605e434983cba00218821c6c6c70dae2f2c03f86dd0db61a740b287bb119a19f4157875f197e13541e5838d16b22e5490f8b7a87e30eec1cd438d94ae2a6c5a38b5b16fa2e5c5d683df05be0e321e5d44b2cfd0e362f987951b0a14cc7ea86fb09fe06b449f89b9138a1a6c41d8fea85673fe458e42af91be238c47386dd218a49547e895e90dd222a49d487d70fee1f7434983ed119505960b2807f055e1a3453a82b3115a4e52159c2af0796246c0b2868d0d1e01fc24f87d511260acc1c6884b2982536cb1c95fb0c1222140a3846b00de12e420d83f0871b246c346900511ee227c70542b3923611840a9814d05660e3224fc2af02ca0f2c48d868d2c9e1a3c03f8db9194e4c5458295fb0b521c24a608e0b256e23c42e695f9093e1c5a676c7890f1e2d7a653c91b0d1a1a3c2308155213623dc38485d910c2186431096ef05f619b41fa840922610f2e0b282af0d1a593c03f8ced024233dc9dd8917194e18243018e0b0b16404480284d100de2054b5a83ca9daf2e845ac8db116f533de0b282af2c9e2c12676c165055e593c03f93bb0d1e054c3468917194e1824301858b2b0e11ccab44ca7922e1a3c9f087170cda46ba5fdc68d0d1e05346a390e708e2463ca608ffa8a6313e42988ca693a30cc4101828687cf11843ea8919066623dc47a884b114a183420588a087972ebc5c18b6107963002157c16500fe1a343478a7519ee0abc1f388ad249e192433180af03323d8446b92f317f6439cafd976720010f9e03f82af0faa33dc0b2868f0d1a27441f3891919d24e7c76b92191c161c24676861d093a0cd425186791def013c0974ed782ca1a3c65f83f1033657ea1f8c919072a1a3c47b884b29b657ec3108619028e3efc09683f087cf274403f82af0faa33dc0b2868f0d1a0f9c90c90012982382c2d480890b9a187433c8ed71dee54b4a2794a10e76520a77bc8a3114a5ad430d806f066e052c44d874325253b5e1578c31872a2c124e8c07f055e1f540b2868f0d1a05344e883e6871b23dc47a838d11465baa4e8d00127e6523c40587638e4607fc3a343e7855e0e54abf43cb8f1e2d621c6c84b2c290abe67b807f02ca1a3453a868f055e22b492786490cc602bc0cc8f6111ae2fecac385d91e8a439c61890012bf50abe67b81650d1e1a3403f82af1b6a0e341e59219200253042d494f10c3a4e7c33c8b05256e522c9f383c5009e5504097438d88c230940a681532b0e508c1a780130aee49da157c07f277633dc0b2868f0d1a01fc1f38121071a274490c94c11c1613242d4861d01120abc47c847b1e8a22a453895b527650abe33c85a911462294457939f1d7601a40a5816f055e51249da87630402558a3b1cbc71e0207ec0f882130ec638644414ebb93f201bc46582d70e8d0e36800838c87cf059423e8cf70d1e1a3403f8c25029a054cac3977b1a8e3aec47083e71152232c53889f92ee93aeeac383f5251615dc1ef92ff13ae004ca0d4d4787da30ec4654cf780fe05943468a750d1e022c0438e0b19ee11a46a388ad249e1924331962111ea235c67083012bf60d247128a809a8f059467b8db51126351a6dac91508f933de03f81650d1a29d43478cf7109a36d4456924f0c92198cb10847711ad36d667b807f0faa0e540b2868d0116382c043868f197e57ec426808b08e60534b7788f9114a0fd4b5f84331d760c9cbb94cf78116059403f8cf7125a36d4456965f1b7536d667b8d4780fe4eea67bc08b0c2605943468e0b010e1a3c03f86212bf605c405584732dde463c57e96c313f25c04041874b0e8a07ec3db4c35835a419254cc0cb06dd2a56457976682cb059403f83952c6d274665f86210c32545c33c80c9017e5bac390872313a129961a78013054650641fa461b878e49720b2c07f0dae05949dd43f1896e55bc25d41658dae1b1c0b283f1290e540c33c861b270e13b4272938311be01fc53286e72b6a508c0a589f894cb1b5c03f93b28ebf1b5c3638bcb0d3a01fc899461b997e1884a8b80c9017e594c4fc87210e46232c71195c887e30fc403f86d727750fc60b286c71dc21b5c03f938311ce237c4ea83f11ebe13948cc942287e3188430c8679019202fc4fc96c32d8a5dec041868b2d5905960b286dd00fe0fc49c38ba7064210ac46f88c3118e57cc23f90288857359489396591dad0fc636386d7079701fc1c6ccbf27650c8648a8ef682cb1b5c363816511be0e34bba4165974e01fc190816507960fc4265872f0546)))) (q (q (q (ReplayFast.packedGroup 6 0x594c0bc8fb8855f0abcaf840fd81fa0546363807f201a26da095ce47096503f603f815109d603f409589cb09ce2f345d34bfb97462e9476c8ba097e322ac346952d2982382ca29847b11e2385495b84a1068e0da25e6d2190d1e1a34a6b8c4082a3272c09580fd179a2fc4808807f02a204845fd88a32dd61a325fdc68f0f9657ea0a8c8ab02a21e7c38e86e711d2372cb914bf1974e2f3603f89cb2b5204ac07e868f1b6a57ec7f986212b4a02dc5f887cb114622bcb378bcc97e3188405b807f1fe6569475f95fb1b6a56a4455907b2cde22a41a08bcda55e586a5e4d75f1689272e4e5807f155f13ac57e49cb81fa05960b2807e93731e7c38e96e68f97590c0cd88f887cf0c2c16e433d87923ae2135c06b0af602040ab4165abce3ff2095c0fd02ca04ac03f84eb20220cf43e5826b184a0d0c346868f0c42054c4dc806d08222f341f396109373054c3c185770b5626e40c3c201030d26e6ace96bd13d2020c4e5801d2e26205c3d68c6f1f410cf64fc893c82cb04ac07e81651372202403f84e722fe13741a1868d27e6523c50a858b0bb20a740fe8d8b07ea0b748c088a308c22abc19e49b9825601fc0b284e722fe13741a180fd1b6a24f434694bb291e0b642c58bfb06422f2487489b882cb05945d34bcd88e6413a557c2612a892856b7790d4913f228c47a416581fa04ac03f95a91b6a3fcc3108bfb255e56940b247cb84d601fc27588af29e20d24454970710c23094b8043e7811601fc27596ff17e25b9c0ff829d069e1eb49f7412b80fe03f457e84eb025509ae03f84eb11561e7cbbc412b8d1e30940a6914281fb01fc07e84eb0dae1a741258621179a19bc05b812b1d7e3b1c13583e7139a1f265c18acb1d822c7a1f3c3e70e461c844f243e7a9420f9a24fc95925fe273c070849f0d370eb46f042778e3a47e2135c6d700fe092c33784eb1d7e3b1c80886dd0db6521c9c1966f13f2239c46f88a70e461c84b80893d007e0e8491c412b82562c120a8c8ab0f3e59ea095c0fd00fe13ac310824b0cde3efc34986d70dba1b6ca43938311ce238c46f812b02a209dc2c5872111522bfc5818b012bd209ac3c48353902e346213bc805113d09ae2758621049619bc7df8693114e02b4b29869b1d8e01a42c5801b06a60ac41cb830907a609dc135874882a31e7c67991df03be31da095c0fd2706237c473807f09d61884125866f1f7e1b7436d89d5025657a4008977b2d5904ae03f80fd2706239c2758a1511be521c31080b7049619bc36b8bcd05fa2c0c0958b4925562b1cb31810f2c060354700412b80fe03f49c188e709d6285417a82fd05121b5c310824b0cde3efc34986dd11c6237c4ea8c7711d6521c7a68567016e2f3461c87c906a202a41d08bc7079a0544025855f0f0e2abc09587ca82a313ac31080b7049619bc5e681508f9303f436b8bcd00fe092c33784eb0c423efc34985670dba4e0c47188df13aa31dc4738a15051230e417a82fd1866521c05b91452b0a232c1ba87e3079a1f243c381512df51f265e38151155e1f24095d655102e04aa557cac5156650ac5574151978e1eb4142804302a22bdc5588ca781be044261ccc390f95285665c8a1498ef1e7c38e91df251e08cc79e4c41ab6a11fc4068ded064130fe2a18280943b11dc1d04a158c3218843378fbf2eb110ae45784771e4623cca21892c81fb1b7436d942d00fe2bf407e83471d7e03142739387029601bc5d38321ab6a40f493140fd974e2bf407e86dd00fe57cca8188df064213749c385530a7e020c620842a864301fc57e95f311be239ca5d80fd06421b5c76386212a2e28541a083a1115208dc268803e942b52ec4e2d2af137302dc520961a91d7133476f48e98a2a134a44fc3211c46232a41dc7b30ebf012c2af469b80d6139c8a140fd8dba1b6c07e942c87cf4abcb0c438da3f20ace3938729010503f65d3941508e61b5c03f880908fe03f4a5d834323c2463c64095f31482026414c82fd11be01bc1d092af24be059605b961a82a32c545598c77161504ae58c8de1168d03f636e86db00fe03f4095858b2516466453280828257139c2d5902b0d2503f600c84dd228502ce234885711ed01fe0b282b301663524347807f071a04ac1f3812102a20f9c0b282b30d1a15fc6a48bfd0d1e57ec07e88570d3503f60b28bfd05663524b2780fc8d371c7c4f68f9f0e86052cb4c929287cf0594159868d0afe4ad4ad887f511d50546ac081510fea1d8c040438d856626dc059c2b302ca01fc1c6883f0faa0f9c34a80b30e3e1fa487a8fdd1c761d1c3ed95570d1e27b44bd46959a921a34347857f028e387ca8e40b382ca02cc1c643e780fe1f540b282b3107e4ad434a90e700da1fbcb9a83e70c1a226c45188a705a60b4419888f92502455a1c6c2b302ca01fc3af869b113e02241c647d7974e08247b4475f825601fc159875f024205945e587d710762ebc676946c82571d7c0958b048ebf0acc0b292b5218a1a543af94c6913f0594159807f115a2ff4883483b89aa32fa3ebd67f29ce32fa34ac8550b0a30fc34a438d9a921a3c2938199130d04ae03f82b30242059423e868f1b6a3524346838d0afe051c6c4815100de2ffc39688cb2a3a1d8c16982d711ba40044548fd30c4218640f4802b02560a04871475f8ff2534a34dc07f05660594862812110ae) (ReplayFast.packedGroup 6 0x25aa442c47300fe595c47c9559114614263d6970a893f01fc4428509056601fc5b6862517820b7c1c6848716ae2f445b888df2cae205442b849f16dd2d5e03f8694910b221459e4509856601fc5b68625071a11cc5578bd116e243145b78817093f1d542838509093e2bd2557c84d122223da51ac401181d289639387850dbb133434642b38c4a0e34909830310b622ac03f808b056600645b586db8e3a4a6a159c62510b6484c18188ab05661e14045807f0d1a133429291df16d50e3636e86db071a284250ecfa9021a3e82508c07f294d25ae1ff8f3888f700d44b5438d871a11ec03f964d16e511ee03f847b16e523ae2f18d1a91bf2d940718b2688f70e34b12847a8daf1fc4aca8f8888f70e3486286d700fe11ec5e082df0db61a745b28b6d17a22c9c07188af08ee237c453871f0e5637c4475850315ea2d447918fc10f660eec33a804b1a5923ae31791050eb1237e03f869d05be1b5c5b290c5164e038ca508af481c72cf454389f7161e15441d4837906f6088407180e518b218a2445c4010bd511ee03f86d717820e34862847b15e910c625a84bb25224adc16d817708610e361c6888580fe2daca438b728d2b4d7c57a468b915e58321c6c07f071a03f49af8b728aab2e5c3c78b56871b1b5c03f8b65071a01fc5e8807f16de01fc5b886d7071a03f403f869d16da205c3aa85090a0e127e54389f71782302c109862b01aa30b424f8b0e8a1f01fc5b5449f915e0d0450e438d81fa0e3403f86d7178211ee42d88ab0dae1a7403f8b6b16ca2cf4593871d189a2c3c2a883a906f2324c31443958be613fc69b8c350df50e3642d88ab08e60d0c479892d190205541c643818f4e5daa193d56116e105966768b5b0f2a2eb20a8cb6516e22d448438b6c81fb2bd403fc07f01fa0544363891722d105460a88bfd02ca0e0407e883f0d2a143a0b2c38101fa054441f965711264314043807f2b823524347931502ca52ecafd861d064e052c0b980831d9a0d14afc868b06d90e0636e86db01fa0e546b6815102ca01fc07e842b2b8220fc1ca847b07022abc808447b82ca01fc0a880fd08560e5446f8aaf08f50c9e70f806f064e153a23dcecd218a1b5c03f86211d7e2844a8b974911d50e0670f806f064e2262135c88b05ea1f6a0abc4b9024e12d20a8c0fd072a01fc215815102ae09ac27584e719d61a32135c15101fa055c48c8ce900fe0594ad48c31202210ac346868f1c8e09ac67b962b108a0e0495b90308703181c2d595dd1142157c19a804a84d701fcad480fd1232224c230840902a6322c98388f70972561c025884b110a59820abc16502a201fc07e842b0d1a1a3ca5d826b09d6382c044808b093e486430e85550702055ca968d6508f651248938341294207941b64157a432382c044807f09ce13ac07e88a5115e055c1e895f9144a449a0abce0b011602240ab814b289207e4949415780de055c1018331002e37ea1c0d2190d1e01fca5d868d1c1643a404c85d50116530427384eb11562fc46a692fd24e254b41a083811445127e0b2807f29760544346826b1c1643a452080fd072a5304273834327e6523c873917f03fa0db41b380b71a4509ae0b2807f29760544347868d01fa10ac1ca8ebf202218643108ff30c9602dc51a884d1096127c5d396eb0e461c8413595c8893f054c24f4a3582ca01fc80881510d1a03f42158395146a58ac47c88a32dd62e9a51ac15121ce05941a18621016e1864325807f1fe64044a5d868d01fa10ac1ca8a350c0215dc2ea855f00de45fc02595291a470e8cb0c4a35a1ce1a3c0a98621016e1864325807f1fe652ec51a84731a4528d6873868f02a60d0c31080b70c32192c03f8ff31d7e52ec34680fd11f222ac6918a15146a45fc02586072bba157a691c9cf01c2256497f869b22b128d61a196ef142a0cac4f08a3522fd33ae48c94c11c16180467588970666204267bc0fd1232583a63bc23524e131061568a80986301fc45686612d9926de33790428fab0124140415181fa01fc0a88395155d10ae3d187d482a3054475f816482a301fc21584eb02a110ae21586db0dba03f4287c3951ad910ae0b2901101fa01fc0a8970110164e6a157c8af08ee08dc1a583a082cb30c407e41518a1e03f60a880fd00fe059427584e7136e10ac1578ba7002e362462042af82ca26dc21580fd00fe13742738aaf00fe36d4ada903d29762ffc89580cd068a0abc619c36d06d21a2e0fc83d0885726dc03f816509ce13ac07e86d70db61b746198017068e03140088857188210ac8c88103016a1a2c0a5806f1e120b6c16c8d7a9883031403f964d2b6a40f48c881d32d262ffa619c9b700fe059427384dd09d603f45d395b522de44ac46f8ecc8a832e945ca8ac315c215045048b4497932cb455a8d2316452abe2758ba6936f01fc55781648faf5d745a342af915e3f4a0b2c2af01fa01fc5fe8d490d1a1a3c2bf81652976404475f86191fe61884037864b016e1f5c4db95fb2c56020472c872d1d9a0d140fe829f115e3da49f78f03179126de07e81532b62118424f47d7810e43140ab416582ca0abe4db82af01fa30cc80886212a2e15fc3eb806e98731eb49524c33855e2c125e6c4772699272e89b8ab0936f0abc36e86db01fa43146b642af81fa188415795170afe26dc8088bff2b6926deb268afd0e3e)) (q (ReplayFast.packedGroup 6 0x1b7600a801100262762363cad5076a2ada03fc31904363f2424a407780fe1b7403b86c708f92fc638e937880ff01fc03b891316e52d5e45196ae952b355c565407780ee1b72508c1bf2bfd127e426868a80ef01fc24f807716ae366a4c3c7a90c191dde97d89588a1f1334292438d8eee440a159c7ff113501de03f807716e5048638e879d0ef501de090838d1d660e3403b81210a1e261c54a82b314221a3499c85770b025722508c38d0242175434649878a1e521c0908077071a261c925944f2c41261e287812100ee22b41c680891956261c6129250930f01dc1c688ad0242143c655898705662754618807f142203bcb7f8bf0995722b42ee85d52e125882618c8ad0a4621649ba4a11915a01fc33d96c093eb084c89e84948243048436e448f84264332090c38d056601dc4568bd3240e0e341598077091e28444fa812100fe5884618850f0e3e3e24b38874509d25942632c0f3214130c63e6868c98135b545cb4bfd878e09fa4fac38d056601dc24788ad17a601fc3928d4929462bd23b8d1a7197a1d12247c38d00ee0acc4568bd3225a1b741c682b300ee22b45e9962121ee218424792d50eee261c4ce91972675123e15980772c420e3445690f710c223d448a881513ea30c45e9807f164e2c3c59e855116e20ea42479771130e13e43b3851b0ee20c9c5a8879519922daa247c8ad0a42365c2474bd380225c7a508c8ad256a1fe41508417236230245088e4f2db52846456847528320054b6d49f5871a0acc03f95c3294d01de03f807716e509e648c82788d57079c11f407780ee1aac03f850f0e3e5a7457a499b886e56f2355c077071a0acc03f95c317fa529a353cc65177101de03f807716e51a563c88756821b1ca4511407780fe127c03b810d00fe0e34159817d915e2dc487b8c2f13e9043603f810d16c905468529056821b01fc5e0817d00ee1a54353838d056604845088b69115e2dbc59e8af516d6581c92588f9086a04341d183b115b2081c4cd967c821b581c40b807f148627dc3c48869115e1a6c6058151042604344cd8ad906322aa49c890a50bd5043635581ad0c56125406a8319021a2b62508c869115e218447c89f588f2529a4cdc2071d1255b2353c07f16d91a5603f82b300ee22bc238817d10d20e34873964315ea10548c78c81029a05544cd949703ce142616582ac81fb205c34d96830bd62fa443987e5181d038e10383c706cd01de03b807f0d2a2dc203bc07f16de05f403f8bc101fa2d9443489f7150e290c5b48b6d164e2cf45878bd1102e142403b86a701c503f603f80fd16c91a6e18b87e710e903f6434817d00fe2f0407e8343082a27d45e287890f2e2f4c5a38b1915c6081c86d8367016e0f1c34d8ac493eb03f40be807f1782143c20a834316d22db459e8b0f1816556410389f482fb0acc1c688ab02fa245447a8cab08d628421f8c34107e133de40e8f2082fb143c07e8c4d02f932e60f9824e98b308d49b343f181e20fc20bec38d1b5601fc0be8b7091171f9c18a887482fb143c62c838d11564a9c03f82b3294e2c9c2a88b0f15ea01fc59e83a9164e0de4109807f167a0ea40be8b69148627dc38e88ab11521b9c1a389f1197220546758ad906323ce410d8aa9214a222a675c71d0f423a7c6df4cb991560e34b354c93a9a22c5a62cc8ab00fe143c38e8bf1aa2a2bd2512c7950f2e2b5a4fad0db06ce02dc1e3869b157527b65d288df8f2e2b8241dd54317490ace15986dd80fe2dca22cc71d23d50ace46f838d00fe116415986dd024227b45b546dd871a1164159885700fe484c39282ff0fb61fc45b542b3856601fc5b842b38116021c1c682b30dba11dcb2b8ce1232e1a347058f4d144a27d45d5878910765c04a958b0090772eacb2b881508ee22b403f875509f2261c31f80f5160219ec791883a93eb022c043838d11be0acc36e84772cae33848cb868d1c16159c40a8a25024201fc3e28b6b0fc65c043a246dd80fe2dc446f82b3071a28944fa8915024222b40458bf116662eac5a4965d163610dca528ae506f20dec10980d5130e190c36e868f0a4e19a42a69663092a2c041858281040e07e46b2808297e3237c1598a25071a27d448a8bf0986b2cb458a843716852fc603f8b6d164e2cf42a88bd1161e0ea45f84c31915a01fc32595052966190c289977097e3361c1bd84f923cd289615988ad11be021c045838d00fe484c42d8e3508ee0c0c51297710d1e261c32193150a3619ec5b5871d26ce22a49bc95411e010ace159807f16c9237e03f8b7300fe0e3446f8af497a72e5c3c48b9a955f1aac85a42b380fe0acc5b94a1587522f4a4f6c0870116215c38f87f11c7654f498289ed0d1d266e1a083992c8e0e8246fc343082a2852442c5ef2d510ace03f82b3167a127ea438b6a85670e341598459922211f2159c07f08b22c9c159838d02422da424f86a716da290c54389f717a22dc428788df16de221440b84770a122c3a46fc07f2cfe2bd2442c07f16e22f44593838d16da290c54389f70c4a021c0458b6f15ea205c2848b0f115e595c1a08ce107420e641dd901901fd1426b53923688b30b7c03f8a43150e2da424f86a70d5601e44cd82b316da0e342398aaf17a22dac03f90c516de11cc5578b71102e0f5416f88cd1c662d443ab8885060232e4b80850915b255649fb8a8108b2) (ReplayFast.packedGroup 6 0x6fe28a84df0abd04a603789f91c7d03ae02483c91fd60cd49c48d2700f606fc07582d905960b5ca0684bd2c7a247c67340eb8092003419a83c92712349c11780eb037e01bc107812929fe145426f855f09b6284425e819f02f204ba26dc8891d1104a61e480bb1d6503ae035806d0c0e083c274880b2e5e157a006c00d0cde2dcc375812900de03ac1e480490f4e414c7f58ec71cca02f4498851509b6157a094c0eb0f4e1b92075c00d0cde404c075411d914e134a075cd61083e1bac00686690cde03ac1e480491e060cbc194806f1cca02f4094811d12623b1c6b185111e4250dc12c8f4d278a11941cb4f4d922a11ac25b4f2186820d74b4d4e65883e03ac1e4804919c63994b1d8347037e14444984f039f920032763c41f0b5e232a75cc0bd126135860068ce78cde2dca288c4db002a14447f246eb81d60f2406381c51cc91b96101832f1a4d003600680eb00920f2409980cb16e5157605e913482af1b9403b86ea801b15740758049079204cc05e80cb1ac20474498833d037e144400a8329001a01f46f78b6a801b03ac19e8049079204cc05e80cb1ac2047449881bf0a2200540068329099e144c28a841f02ae245445b8ce706ba22a2673c049079203ac09980bd0196358408e8931067a06fc288801506523ae22aec049079203ac09980bd0196358408e8931083e339c2ae806f04060cbc75cd0131a4d157626d85610aba1ebc2fd963f119535861e480c71a5b071474e40eba97603aa66ac07704bd03ae80980ea823b07e41a2841f278503ae075811d0792012466a808901e603c40df967723c634b400d8d609a5b04741e48cd5037e3a7406380f301d603c4024967701124184b4d820306ca01bc2d793ce99ab03ac08e83c90092335474e8f211fa207146968f610a2e14442e78f030aca005c076969b040601bc2738b6a9a5b04747908ec701d60f2402483291a4e0a140fc82311d7203bc289863d2db53356075811d0792012406580bd018e045c66a95331e9a158428885131ec2041419496d699ab006c0fc917d19aa004c78185171a593d36a9984db256e01bc1978f4c81d704741e480490f4e414c7f580eb1ec2146479085630ac2032c05e95330ba6137cb64893912a60412075c7a707920124829811d01d6067c0df80811d3a145406385630ac216b495b960500dd3fae119832905093f962fd855e9ed3522c2748dbe823b0f2408e866f1ed20dbc20f8b729fa353cc3d696769f933da46934fc1860a091a7b4c2070cde2daa7a6cf45050a12cc1c882469e8b022c0438329050a01f42594f218792012474e85630ac207142d68f09a56e4dbc0374eb9848e022c0438eb89e0700f40828f0183f208b41414ec78792229467188a324ba2e9a75cc52d00320412759c0eb037e399274fc30d0872401a744c71d0f3e1d12737d5fd2619394632180f317a539261a183692302033416c806e9c2b231c43e88ca94ab07b44538a550fb616ac3f04e0583d22294453970d0efa214c3e68fcb0025380647188e50349370e6e186450dbe1b84058803d1ec2215c52a4db590aa213c2934d898d661a8c594865f165935ee68b911f02f227e2598c61702e23efc5ff95ee948b1c7474a48d991b22bac5d892c518dd2366a678bf5166231bc569447d974e2e945d18d8902d611f4347868d11b237fc5228bc52a86377c677d3c71aa129163468dff0d1e354452293c70cc23fcc6ef861d1c1616a426e9219174205c405591bd280201bcaa6805911460b6421a9590948b20646ff868d0ace400430c93c70cc63ff420f8e4891b301dc4958cef20021864336865f11b22b245dd8b4b163a29445c048d9962e400430c866d255e197c03b88d9176e51145224cef80ee19ac9c7861d1c1616a426e921902e202ac044808b25165dec6a3947a948b400430c866d2ccd23666c488190e73234c2218b4482d705ac47d807728ce4c346778e01285105ae0b58b7102d623646da8bb90e722c0a0b5cdb511b21a7403b816b19fe29120b5c16b00ee39445ba4181830205fc1bd416b8d3a01dc5228db511b205ac34e8e1529bd1ce620f8e051196228c39087390dce35ec4984e158d3a1c747028d511601381620f966f119613b42728f5f270e1d0c4fc947512623f2c0a68345252505ae6da88d9090e1a7403b8b9f1c0a385403b8bb10f122edc590968302d5385603b864b0cae092c5b1416b80ee2c845db8bb1258a31bc5558a1b1c2a05ac7fa8b6282d71e246c285f321ae17bc37d82c102d6252270ac07717622c84a398b85049619bca7d4e0580ee36d446c871d160e01dc20f966f119613947af938713f21d0c9c2814d2a2d38064908c8715f937fe4908fe49b6b2e9434e8d8900ee5ccc8c54d8980ee2ea246ccd8900ee36d49f2869d1bfe1b0c46c807717622e145ba91a9201a2d8a6ffc07712564e0cb038af49bf71a7446c8ba89be357cc57e4db58d3a01dca208d891bf61c746da869d064a37c26fdcd890e3a36d403b91cd15e937c603b8b749b6b01dc9c1892b0e024d1ca8184ed270e512c0a68eba9b131a7403b8d890d3a01dc6da4de19aa22e8a6dcd7332a5d36d65d18d51175136265dd8b4b08ae2c72522cbbd1aa22ed23f7c7ef148a22626b2c2090e8d348e4558dfe99930054a174a1d9ec201ec50e4cab90ae595a618c7a120b12766457847111e9))) (q (q (ReplayFast.packedGroup 6 0x1c743c045f7800a4c6c12485f6999f001498d893101c2092400a801300220ea42fb89e897a70b5419d4a1d8d3a33023bbc0e1002a004c008877712162794afe8cc88ae310d4002931b00ee24c41248015002600444f28571293a17de4578a1c8ae33ea400a8013002215c4895893c8ae3005400980111f524894b56815900d2104c72f4005800a35b20a0c6b3028218a42628570800b233449880e11ec20054009807b00222f4c4f485f7003a001421a843d137a45dc1d088b511664bfc1ef8865103e46c435989ab228644f436e40058026004400a85f7003a2f4c4f4893101c22404020807b199e3ad436e912f000a0f7a667c931199e03827ccc43d24fe26f22fbc5f7217e25625e9c5f712b224c45e983df1f32332485fd5fd1f513e6685f80e097a724c44668371090603842218bd31f321e84a16516b8fee592a667c901199d3e660708901119a004c00a8011008201ec3bf974f102a218c45288b11b7a46c497f89bd0d3a1acc73f92b513552f4e49880e11202004c00a8011008201ec3d28761999e1dfa2fbc8cd1262038448087612ae6472c6b686ef005600540098011007600c47b0807b08ae23544f49177086a111c22283a1072e22d445983c125fe055c1ef89cf2d023e6440f81b50dba25447e386fb1cfe26c42fb92b50c9a101a3b0c931239635b440a80e11202233400a8013002200a403d869d0d521a8c46792ff135644dc8b5876104be45642418bd307be3474451881f0dba33243f587d90fb615fc9d482ab12f60b2414051cb9262465c8d8c0e123332404468519781c2240446680150026004434e86a90d464bfc4d58bd3114a22d4458915909060f7c4f28dbd1a3a26f4ad786dca3232ffc465516b914a23fc00a80130022015c46a92ff0d3a5b6a660c909198124c600a8013002227944988fa8a28b004c00a8011008201ec3c38789285a0f7c38e88ab0f01391619a87af1c893a0e06481c70261390668b82db223d00fe3028e408057004c008801500560074325803f11f623f4484890b263627944ac80e11d064bfc32a89f1139e345c0e58983271a1862741c8ad1d0500fe0098011002a00ac00e864b00823d8401f954d274a3a0c34e83df115a35cc98d403f8026004400a92ff2b1a19544f889cf29763ea2015c013002a00444f8802b00260054008803f139e19744eb87a9138d00fe325803e8057192c0098015002200ac4eb865d13e2273c01fd19b1f5100ae3258013002a004402080290ac227c4275942c803f403427580410052007c3d487fb0ac2157c3378607007e188200fc01f0e3a228c2758ff30dd20104042802904961884337802b0c1e157c398803f919656d48a2402b807a02040428083005200fc03588050056232c498893d227e0d941b0923904fa461a00fc0850102020c2758ff325fe00744ac86e9007a007c035806d100a04a47d3874b0f5a0f7c66a8fa10416101c498893d12121a7c07089bd2ae6280446589e906be22bc8c3401f810a020404184eb1fe64bfc00e8959008200ec014801f0c1e54ec2af864b0cde1e1c3cf87ad139e0f7c66a8fa1080e16246e98d9d18be141c06c80dd17be302c36e87f10e965b14b365169802a45dc008801313d21c7c20380411ec201ec64188d1086a20541cb83a122d244bc1ef881f19921fa43ec91410b123f743a5806b0f560564105835f07ed3ab648f8eaca2d3228c3fa91caa2af240407080150026004447e8cc919e227928a1c0110026005401d80310886111c222890513d222d445992ff07be1e2446886bb0d361d5cb5394fd17d144f645288a3086a38f4150913d00de15fc3ec87f71ad944f6452843500d64ea46b65137802a004c00888d500ae1a7497f88b52db544d631f86450db21b5446b8f6118da4b0a818d3d1206144ce45788f111e61b449ab51318d3a1b34a84512d8cca146c3204c2d985a1d62893c66d12fd44164e980cd20e93a6674c8bd081e70d0492e40ef81e603bcb9f803c9b434014b9c88491b4143d6458863d03425c42805c7e72015438e97284b29e070d041a28c6d26763c0a86ad2410f01431e5f18521046a1e84458871d2e1a31648cb97230696267491396d0a18b207c8c550b5914a228c1e1925ca1432294066916aa137107c3fd891f1189219e4528866a11715ac41587c4a1130f0cae55087951e01dc555507b8d521a7c5908077162541860d98163092d415e3598d72946b100c51a5053977a1a8c5c8504facc62d22821cb43162a2b041d38b2ca0632d348188b1e9aa7066c24040a9944602a46a95031977a4f6422b502b95962e7458f8b91217a2e0a814c727098e422a80cc3fb07ea066c8635013886a0fd469e4ea18a4a4b8404590129a7b34f4750952294b329645bb5013908e4c2a803cea106f14016b9c8cf49ff31c7484481209fcb022c19b4fd18efa226cb9c823e9f931b343884f718b8e0b027a6c23123b13bce82e8ef307ed3c860bb819103a13c0e0d0863e9d13191431f81a11d110d46945835107ed38de71b952311a53b1e1a7972a9d6754a40374e89a48e1872732c20900dd38fe0ef8f269ac708d44c54d278ff64e6a1a8c3512ef5339e27e850117d506c634c81b0987b107c4954a118d964b2a375d70f0b151b962488493061a5622288ca792dbd136e0d0815685973c2c7b8420f8e3a24e45f184651879) (ReplayFast.packedGroup 6 0x229c544806d0b561884065835d009a1ba44048dff023a528c041c085010600126ffc7a10f4a20241e1876f0ece09f4194914e8dd30d1c1a288a70dd2321c2698921267632fa544c7a10f4e1e941a3834106860d1445283c3256e3e64404847f101a1ba4784832f01960134176876f0ed204747d08fa90b1a37fc0b58cbf15121a3a7d4c0891fd212cc25a8921039d3e8645288a700ee24542c68ee711e13e663d08063019a2ffc5d34195897a065421844a780c60d741a288a5019a2ffc06580c50e4a0f0cb918cd7094e01bc1978287009a145447487cd0ef5335e2d884dd00de013466b44a7914a1c948b1806d0b56453c26988e90ef2013414140638e4a129c7d088a522c6018c92f8f989f43497c9ed4f9987864964a4593db102620f48a74063894e0f0c39287f117fe018c3fb8ce306de57e4b1d8e49068e1ba44bd862109ba131cbb0878110a2096467081bd1ef305ec0cd84b2894f0f0c7bc84a71f4259345ff80630fee4b6c1b7817b1c9209bc259819b09093de63d087a50786496442982331f321c9403187f72bf21e148138620894f3de41e1800510a23e845ff8063094e338c0b7963b192a0d1c37485831dd13e863d087a5078649647ccd25f10253de61e181bd24be3c227b0c3a716713bee035903d2bed169e2d387d89bd3051c3494a4994920a0219ec1cb0ce20cf26b6c8b3046a1e946b64d839092211c0024d6d8e4a40ea6b4c91b2ead34ee36f86e10a360e0400242c985920ce2667d23511f133261dd8a1e98ef197c48b8c5d0d9a1c540c99360943b245c36688f6805f00bc82a49f18ff634824f4c1df047d279606a8c5c93af2d3c03b8b40939f11dc23c8c770009271e53c87e0937b0f1c02487ad040e186c8be969f19e622941a384df2e45065e0248f4701ea35a40cb8efa935701dc4d587db0fb248cc0369230935701dc3f987f5246248cc3f049598dc21b7c50e477791a20bc446a424d87920932398c64f0df11b763d68c7e8d7700143688de889e72c8474d8b1087bf11e4002425fad1e2dc2098d69716f50386a2788f30bbe23d203dc5b10c310106045848280770d0c20a83fb2af20b3c49e4031819a2ffa014c6190c3a16c43c1401f9e0a5b3a00ec415118d005669d8f791ecd00460da86590df900160088013002a01040028fa1003e0f7c014931b115600c400e9145285a1c742799335102a1e7c4eb89e5126203844858d5521b21f8c88f8958806300a498d8013002a0044020801f07be22ac4228121138d00a68ab8d6d0e62233400f83df0026005400880411ec201ec243802900761c94a1687f100622054897912509e61f6c24192ff114a320c4d586d722d64ea44bd4031803e0f7c7b08015002601ec00880308077004403d8013002a3d8400f83df00821b74018881510321dfc664879d138d00a621e8028806336f44698029937a10d422189e922ee22cc1d0401f800a3e8400a8013002200ec0188f6100f61e4400f931b126203844808a1d13d2097c21a843d088e11144de9177074222d497f80290262465c35d8959127e26d44f28f99003a2aa4b82859f180217d2098c0291262038400f9199263500a600a8011002628744f4807b04be10d47b0893101c2007c98d843d137a45dc1d088b525fe240441488cf0dba00a48b489c6805301ec00a8011002628744f4825f086a3d8449880e1003e4c6c21e89bd22ee0e8445188290dba205440f8cc92e6a38f400296f3116a0e5c01493a300d65084ad893a92ace3bcc347869307a605dc0ab87d3287604c212fc0150022004c50e89e91262038400f931b12021d3c020802900b2235489b8cc912b2333c97f8c831356097c4e785030eed273e3a7801f0022004c00a893101c24c6c480805911aa28744f49137199e4bfc64189ab04be256466480410052273c3bbc9d70eee27c24e7c01f263600147d0893101c21e44015890111a620d4285801500260044018803b11aa016450e89e9226e333c97f86bd12b232744e789f113b63ea2667c9590d3a00540088013143a27a4a1f89f0993b01147f64a1d800a3e8449880e10762007c98d821f21291dde3359062803f00540098011003e271a2fbc8172e09007e00a80130022007c4f844078fe21c7c7ed401f9ada00147d08015002600443bb80e10bee28044de801f1e621b749fb92831991007e00a8011002600147d085f7003e275c3748077080e244c4888959003a19349fb92ff0dba22b449a45f78bee1ddc00a80130022007c4eb86e900ee101c3a78f6100f627a445783a1086a287448988e712b2193488392fe943b00147d080e11e621b7450e8cc9253e3ea250ec7911e72205c6c18d548eef005400880130dd200147d08f61122a33c4b26801d0dba205c63789e908ce49822fbc5f70e6324c407045f7890e1ddc7d445719156397a002c013002a00444f8942d000a4c6c7d482070bee456439885711146229445588ad24020f7c97f89cf01be499c64e89d68e6324c43bb457180f6004c00a8011008250b472f83df0bee45647d4820713e2001498d893101c200ac4f286e9003e48044eb88a9139e15c43d58731003a230c835891325fe256488381b5143915c62fb9159285a3ea41038ccf0026005400889f10ae2001498d893101c200a47b0807b05060a041e3830b139e12540da895918ba308497f4e5f8f42)) (q (ReplayFast.packedGroup 6 0x320a75bcb6b0e3a2dcc57a8eb715b230c4402903d1a2e2bd45b98b6b0e3a30c40418b3d100a081c9588b0f01da2dc448587f116ea5c544ef51458182020275bcb7316d63adc67f8b3ca287201c6b24eb781da2dac5b98af51d6e201481e90291a2e2dd2814cb7316d61fc43f18b7112161e5cb8a8d549d6f03b45b8890b16d62dcc57a911f127a2dd4593843d1fa23ee475b4fd1887a25ac5b840ed96d61c745b98af50f3a1fec4f896b501da2474464841f207a341e68396d281db450c07688ab116222ccb928b7481db2da48a18b3d121a2bd45b98b6b0e3a27c456c879d0ff61d1c10081f30e8a3f448148b5101da04843c08815108a360c1098b751bb2234c55d843507e103b657a8b7316d627c456c8b512a0a1e6c1a084d509f2131c29b8081008a2aec1dd80bd01da019c968502995ea2dac38e924d16e53fe627c851b22993f465b49143167a24345b58af50e3a1e745b987fb0e8e08044f887452d6a2c3c7fc9029228a5b4c7e88911102a277c5ba514d9ba62d928a2c53d274d450e5b58af521362dca89bc6d1226d44f625b84bd05f20ce2277c4ef167944de3698004995f14949708caea257006c3948f26a20f1cec3104843a28217643ed40a38226045405180b8908321044218004a1b348b47e5404181120102865c34307f542fe3ed85d90fbd3ac64288eb0a1671f6c3f085ab0b11427e7df83f6a11b0ef449d508188da432a838c8690dde2d3ca4f90d8a0c702240458480802b0c643cc8e030fc6005281dc43506a12fde5fb8f36a04f0fec1fa819b09053fb623f88c49fb711d423980049f531b840024f99921e3e624b6cb0315622bec4b68af115e63e662f980109ef3030c0404c259a9230940404f09ad222eba781c71d19e61d1c2d8917a9d874b0425d41cfa936073a75fc2a9270120d641a844f11a53ae649196009d6711ac2348930987313ac61c4e97832605ea706c4dd0ab537fea6486cb274a43d4a644deb83261c4a0dec8530c96092c0de89ba9b1b1d1c3a2820909da01ba66bc0cd0c39318e77a951910c61774a6441bd91621c745228dcb037930665668819158d2a260cf88f893a31c448b788c30b5e2032429cc63216622c432588530c8a53240d08b6b0e3a1e7c4e84a2d85b208324e8d73b2e211ba63d086e8837b3c0c0de49c78e4a213c4e38a8490a742cc28d8c6290274cec29180050812117c0a78c948b6b2ea45ca86a3171113de4528366890b08bc0f842cb88be0fd213ac85104df214c0024137810604047cf8ba6823b117c002410180d601a420e80c72732204a041c3c3083e04044e8811d01061fdc5ff87f9038a3bec063959306de58ec96d8343068e020409b891502f609bc2599275033612140af85872ea109be194826f04da16d40cc812e826f12f425b832904de09b484685b4823b107c1e183352b71020e1e1810113a2003420f8063190e23ec48a8921145a49641b7939906d257e4b1d92db2cf211fc27b834701060474165933b04ea19cc09b95f49463021c76142cb9832020445483431512133451882ca983322c499d8a898ef65914b8c4a2d8202018c06389f916d5274645387270e523ae467144a78efa5c3443141018202321a0dec8b1068a4cec322410180c604043d08b6a8203018c08090b516d5040648f8915083e0f0c08081bd1912129c4538341068e020c99d971901125cec6f544a7883e0f0c644891f122a23ec0318ce311522914068872720b654cc9958db8837b1c944548bff037a030439287f1122a23ec1a2834306824cec3bd8259902a54ba119c1a31c1906f6392916317fe107c1e1836f06d258ec1a1834722564cec2da8781037a09647bc41019242245447d841f00c60f0c119872517fe458c080836f06d258ec1a18347225616d40de817b0336051c2598f0b04b22dd4659877c8203018c119872522c62ffc48a892111f60f0c0b880c102ea129c1a2834306820d7489581011d2e1b8c7858b750b6a36340d245b58e4a0014ba99080894f3064119c2331242247c48a88fb083e018c1e184a70b6a1ba638e925c8b6b36fc45383430682020c2da84df28725c622dac8a72e1e5cec3468f0b0b69129e23f95d9101908ce031880516d5020e4538345068e51aa031c3c300c602142d885ab0b5e3afc119841f06ce452c0fc80810e4e23a4269804d0a3e4cec0418feb000a32fc49081c3213e12da176c8b326264c0a041c76b1151020604080828467018c04285b11b7e2e9a0cac973037502161e18eff256e3aca031c3c3114e22941a2834700c65c8c2538085032a13942d890711e12032c1ae8cd6832b021403184a7114a0d1c1a288a72e460f0c6df8809066a06542d588e90c42032c1ae96ec832b021403184a71b7e202419a9071114a0d1c1a288a72e460f0c95b8f0900de032c4e8804d0a2a23a43bd975310fa0652042c063094e22941a38345114e5c8c1e18cf1010a36fc23f82ed101a3c2416c80cb04650bb645385ab11d21ba2119c80d065e0a1c13f804d04661454474877b2e1e218c03b858c810b0f0c27285b108fe203478482d90196335a031c341068622941e187a50f4202142d8902705da018c23f8f092432032c30b91e1190e3a2447d89210595018e018806285db1e9c3d085b109e21e94404914d145a018c3b480cb009a0bb2042c7a10f4e1e941a38345114a) (ReplayFast.packedGroup 6 0x2f443487ab12221d5c60082132ab22d9424f910302fa1b7c00240bd891213bc5a88b6916e62bd420f8b3d121a40f42c88415164e0ffc01d801d19aa2d9c3c38b6d13ee2a1c5218b710f6e0c9c05e8b0f0aa20f7416087551ca613f409f40bd95ea2dac103803b003a1e1c5b688af077202f468c9456817b53cc05e9583294113be2448b7315ea107c59e8b6b082a2c9c1ff801d0f0e00ec5b687ad0f522b645b884ef115e158468c83bb2b1e0e622b0cb3d16d22434a89448996d62dcc57a84890a0b345c21389f9223d122601d8b6d16e62bd45ba85050912105420f8b27167a10f4625448996ea00745b58b7315ea12242b08b3d0e1255b456c88d90ff640a246ccaf5003a2dcc5b584890ac22cf401d8b6d0a0a254c5ba470996ea240457a8b7300762db42828b6b0e7e240a2b0c921076e0d9c39f88c889132bd45b9803b16da14145ba801d0f0e2dac5878489005a2dbc6fc91fd15b114165ba881f2bfa2dc2244cb0f167a03b62218c4a803b00ec5b68b6b16e62bd40768b3d0a0a1fc43fd880516de40f400e8d1716ea40a456c82072562158200ec03b16da03b459e870909122c9c00e843508e223645878a152ab20de200ecb7315ea2dac2448b27003a14143fd803b16da1fc412f8e9116dd122638480ed167a2dac5b985050ff62dc44858af5100a40f401d8b6d0fe2097c5b78e9913f21f8c5e784350aa222bc61f8de5091221d261fc0c719712f3e0768b3d16d62dcc28287fb16e2242c3f88b6f0fc600ec5b688d90bee2b6246cc70900ee2d9c5b480ed167a2dac5b985050ff62dc448589f902c22bd4402903d0fe22dbc01d8e990fc62db44fb8a871486081c958917b161e2f3c1e38abb2116265c07e470996e62bd45b585050ff62dc40768b3d00762db45ba892b003a2c9c21e80588a0b03b45b98af50a0a23643848b73167a2bd45b591431a862dd43a382010e8a0f5421e8c3f2cfe59c4b3696bb09be16242ec808b220130fe59e8b75120200eca4a4bd1923a5b4c46486092079236657a8b6b0a0a416456c80ed11b22dd459e8b7315ea24f44658fd1164d23660768b3d15ea2dac282905915b20ec401d8b6d11b25284adb48d995ea141407694a116e62bd42a88709927a2c9a282c0ed00762dcc61f8b751a862f4457a8b7316d603b446c8c3f16ea350c28284350e3e00ec5b6825f0e12154468e8b268e132dcc0768c3f16ea447c5b5871f16de560c4518709086a350c282470996e6350c57a870900762db46f283ff19ed379659e8b711216302ca89821321b93476ac188a3082a463c64a8de51cc202ac17e90db0742081c5878d7115b114160768c3f16ea01dc5b38b6b0e3e2dbc5b98af519ee0ffc81e85910a0a1054593450587ba0f6c146850499ef232c5b94cb987760da2282c28f052200ec5e88b7116da27dc5438a43027a04ec09f894712a214146c34c3f80762db45b5871f16de20a459e895392022dcc57a8903927a36f459348d996e62bd403695b48ac3347458740ed96e62bd420f88cb16e62dac67f8af516e62dac40388052b261fc401d8b6d0ff6097c5b88b6f1d3227e43f18b691212030410387430096361c27c88730bc6157c19340c196e2242420f93ff28b60d9c58781710786478446c9123196d00ee5b58b7315ea1c740768b711d6e2da4484803b167a107c61f87e30fe2020c40289f9100e2dbc56c87971972564c4298abb009633dc481895301820204100917d27fe516c0b888c723c212845ba8c8126a23ad2060c71d16e22da448487e30fe22dbc0418ad90f2e27e44298abb1206012c98480c10e864b6c2b08ff916ce052c0b5868e8ac315842af49538e3a137c28a81bf0ac31584b1f86750ba6254a481cb6916a25584481804510e62dd429c88151156397267bc08315b21fc45b787e30f3e2d444818ceba3c22dd265ccaf516d63adc0768b7116d2242401d8b3d16e630fc041880515b21e5c3f887e30e3a22941a1834506820d1c5938b0f01020eac65c924319621e7c39e8b752ac2134c43988151f4132e657a8b6b1d6e00ec59e8b73083e30fc04189f91972214c1a08b0f068e0d1427c933b16ca396c3164cb9868a0d1c0408341078a0714063836f0e7e490c99d85150ce63f8261fcaf516e600ec59e87bf883e232a01dc0ed16e23adc5b58c3f0f3e558401d8ad907621e5c5b489092a0a2aa45a88f25102a453c5ba87e30e3a0c644558af516e601dc5b38cb90f0a084c12781f30e9651946b58b6f0f7e33dc3f284d50a66171c16289f7150e290c49e88cb10d62c9c1ff843b07c22544830894699731c7427c8dd316ca14849bc4c3f80762b640768b71229e2dd44558eb716d22dac38e8af5187e1e043be881519d61f8c65c874499d71e5c4848d549973131c9bc4c3f81da2dc401d8ad9090e3adc5b48b6b0e3a2dcc57a8213187e1d1c67987e3100a27e4792903d16a2137c65c8081068a45f411d923c99730d1c060836c987f03b45b8803b15b20c641d88797197100ee8a78b75090e03b45b5871d16e62bd43d08c31040e450c3f88c3f045e33ac59383430076436c30d80d099d72bd45b580ed090e453c5ba8b730e3a1e848a18c3f042630c4402820725622c3c1d48e18987f081c6df87a111561c742b8936719d6216c621833b187d453e24380ed1d6e2dac5b98af5119a24acb03514d8886)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44dcb208b4c8ab724fc4da859c869b2ebc62f86ef154e298c40a88231cae44cc49f869d226e44c448d87010e0a26d468a8629055e2d3427c859d0e7e2ba43d68bcd0ab60d34888459d8bea164c2ce86849b031fc45c18e83159619540098b910fd22ee45d78789154e298c50b8f9f02c21f8c9d78b9d22d2467c4968b4d1b960ecc6ae86971e12317c6ce8ec101ba2c7c83288af1b0221d28cfc7f1002645a45ce87e9275e2e0c7418acb0caa2e447848d9d1d82035458f89cd16093a0e3f88e83154a004c8b4950923333ebc00e51978116021c0ab8caa9d071fc43f48e831f3d45ee47d94671bce15428bbd26716c13a0e5c18bb9175e1e2400e80c90cda188c2758b610ca2140c74180d524cd3a0e064866d0c46135474180430a6d45a65c88b9d0d3e2e0a784d0531e1144069128934a0472ee45de8baf1722415c5c14f7791a23ddca314ffd8392408a7e8d73d17793f167e88aec9c0b3c1c31f4dcb973a2d340da8aca9a9334e46aa8b3a9573557ca9b862b1a2a037c55c46bb9bce11e435d4c73840207c254ad44f25dd217e6e58ec901011e365888443167d1cfe3c68e0287171a8c5c54389963e2a545c14347897a440425b4013a2d200ec626801322d21c7c01d952b0fe201dc3f48bb9177a4f648628bae807701dc8b487f10fd2004ca0f9163177a2cdca7a8b1f02962ebc6d1803b27b1052e5de955111a500ee38f803b0b0e352429095252a925d4201dc71f116222a4373803a818722d442f91e5010102d640f8b8318e62d82009d16922c600748bb80c30026335403b8f9f0fe61c7c80880cd0e8602d4040834522fa1b9c1b688b702e60e24aef8692816b033403b814b068e372c8bd80b5071622da36dc14b01010a968be914506d1040e1008b0481871fd43f986c30d1e1e0c83a801c802700740618f9f0e3e52240818de9054a004a081c7f529123e7ca8d900d0186006c38f922d0fa61f340098239020618648088ffd0cbe18c436d877f114a1cfc0f841038e3e512c3a18e0503e1030e3fa91631f3e1c7c00e900d2a3652248bb80810296030c349868f0c3a188483a922d0f9a18c4a2580051f8a5d5408188a5016945de2c384e52bb50a961529750a2d31fc458251638fe24d6a8acc77f116d455e0e586710e2528463328a10a11722bc1cc82f70aa1283631286ef0d3e422c9e949c78e4a28344e3514fa6664dd2891cfc7233d444626f8080a2030be497250dd97722c0c06592daa1ab1c743d0808320b1423e0318c30a11701dc5c7507b8196520a830d7292e1a5cec1c892f8a06b1074259502983465ca27fcc6190c3a4e1c27387829f1b2e5c7c68b9e9fdb06cc37d4fe19b061dfa7e8caf108862c1a7d0cb1520f62c426f2c8a7068a3792788c06b08fe56d277cc52119f93ade0bc82d706ca10a274cc3fb25860ab2057c34908e2276447985df2c862184930830115020ff420c80af02b13a4618182449d031b346dd4e5d8dbe212c6dd4e5b97722d345658b9d1f322d8242bc85510ae0012729d32d0e29383e3518da49c1308bc4c54de586820d1c99d89529b5f15ac9424d7395ae2b6c68a8ae29a3b231c704861c9a33423c65c849f07bd33de5a0843d165533ae05a80809973444489b90f697e323cc0d188f081ef11ac25c403d81ee00f25e7d03517112dbe5838ab115f22bdc57686b31aad2da618282f711310fae18c886915e61e641f54b518396248c25e4b3d810e5572593c7a92d752c3e24f855095b3426c92b89d2957703546ce44ab913612ac44b4a15865a4e2a2a8c8af19d250942a849f7887210ec20092f693e31c948d14953a1aa1dea481c4271f7123661e395a08e13107c49088c88ac3109c7f645518da2001227eceeb1bce383c00244ef95ee3c443548077160d12262908bf0864f006c391967284bf138c037417d8346055a08bc2d1066d03f638e8dae81830cdc44d409b868a00ee1a38080803b2dcc5b5809b16ea0074b168b70803b2bd45b98b6b01362dd4282801d068a0d1c04088a700762db443487890182081c07e81170fc605f43d68cd882fb2da44848869064e21ca08bc2070e96138cada40fd902a097c3f88be71f6d030657a801d06822c3c0608b3d07520d0c5938551007658c45b640c195ea2dcc675809b95ea00741a0834300762db49a8809b00b22dc204dcaf5003a0d045878343164e229c01d8b6d16d62dcc4f88f2b15b1007601d8b7315ea007466a8b6709122da404d8b750d4623fc0608415083e573a060c48916d2026c5ba88ff0076007466a8b670d462db40608d7316e1030600e93e316e5026e5b9809b118e244404d848916d200ec00e8cd516ce1e1c5b68b6b16e62bd44fb8a8714862dc448480c1167a045c103956d0f5a0d9c5878b512a0a0f1c55d81b519823e6435086a50d3203f47dc8b6e822f2bd45b98b6b007600742448b690136030408b88cb100a27e439f93b8818324548b788c5100a27e439f80c0822f00ec5b8809b16e612245b68b6b15ea22bc0be84ef167a0edc96d8467122a273477c8117096d13be56c848916d2242400e878706323a0404d8cf682fb097c05ec71f2941026e5b9803b16da2dac57a8415083e1094213903d164e2cf44fc80bd102a350c12f871f24a61f6453c85a91f6e58a4103835f15b2280404d8b0e817b2dcc00e878700762db45b584ef16a2) (q (ReplayFast.packedGroup 6 0x1d3c57696c7159e29cc4f18a2f160220c44178ca115e601143cd88d5058626fc85c893f12b626a40da8fbd022a124c2f6955a906f2be457b8acf15da2bc4b638077160e312c40a8fc5156220dc5798ca19f762bf241bcaf115f22bdc6508869116201dc583890114e628bc022865d106e2c04418882f11aa1a744df86432d46256a41bcaf100ee2c1c480874f14e628bc3dd8e7508aa20da650c8b116064a8c57d8d971941312e4668fc518962bc297fc20505014bee8eb920d2a414be6669901ca5ef0b3c1fc47158d9a1c52411c8232d094bd603787110b5a1862979c30729614b4e47988f108e644da968c8f10d1644da965d34117e21a2c00252b183860012953c4c71e794a960e184b70976106c19c529b8e4e03e2949c6b501ba18aa8b2c32b010e0124692822b05264592632c8ad1f5243a463280049ce7111c7394e0d8a263832942c6cb237932b645a86cf1959452e1dd914aa507144c26e89b69f531b7c7d4510f92460cd4305910e9473180c51c5277922e385c93ad13711e120ce4588832a4df054c5fc526d8f4a442c19a92550e4e38aa931cd4d116603e41c887270f0949563d282350efd420e45988a72105357e6c1807d0efd152611a9273018a1e8c6af8f37033e00146c182f92db20e042a4889a9473246451c525388ce272466252518db21b54002524f8782493a077c5210a4622c4077524f81ea2fdc79b85212a15470635e91c0a49b118c2328004988f0d04623524b92464adc25b84b503920ccc0375245a26e23da864c8ab108a1e747b2891908b22da44f4493b9eda0edc22d893b17f23c7e78f819913553c7e747819902b1344e4518f1e9267246c68948338cbe148c31f459f8dee1be42cf89328007000c41990c88d771aec47951c9923a4722920cd2b073148f63d08cd4a4731ae422388d48aa33d342a8424d8396248c126417d8bae05f291bc69d1bbd48ce0cf80fea45b3bbc1d052279d9a020290cc1df0415481e1d78319036a28248ea8404a40303cca79917d23d71c840404f85819e02242e88f84a3cf072c1df84baa3b32bbc2828b2e9bcf22bc6f34b318c4218649a3866d0e162cc434745c98b9247622ddc5f31a7221ec2dd91d985ce25428e6c09b06d9472e2be80a0a03b485c74182312039331619a891908ce27347b78cc503264bd27b7c467077a12d2498c3350c161ebc72288a113a63ae40e485df1ede12e41838930a36300744ed8aee9a3322bc68c4e31888e38c28d5c827088a234a8d1c6af21de1be2107c7a1041e46d28cfc3c122f719a40cb4de792261aec6f3913711e945de4558dab0f4a211462b80e117e21b3489b902900fa384c393877f0c164b82899c7270e5254ca898cf9f1b1944460319058a1031874064897f13f24bb43b180bea097033c2e786cb0c7d401e32f897e9d07199c7a343a5973a17cc5dc407f874a01fa372c3af0dc9221648788849ca7243cb544151921e054205ac0b5177902be03b80ae9b8701dc6e14dd1919a374255cc625157136d61b890068f9706743e54d8b8136547a4e3c84f138d33063c88df885f7195c660426b85f609aa669c34b19a536060a7974098e70d146394c3f868230fa6b5c077248933261a4908093930d04664415d909e35aa062d3452a150206062808082930524040414f829e020207cc0f9010102ee05d8080817f02fc040415582aa0202056c0ad010102c60588080815702ac04040a18142020200cc01902b9056600c815882bf00640af4017802e05724d5c01702b103fe00b80fe820b005c082473f95d237645b0470588f201f2085cbb915d22d340858b608d0b2b2c57491a516c117d645686448ab71fc45b9834d8fe2156c3f49485069a2ee45d7878900261f8c2fa864b0cc6197c3308dcb173a24b45b085f31a723c2437d88150d3a36ea2fac34d0ab6004c7cf87f30fe21fa438f861909d613942fa88ad240a370c88085271b6a1cfa2fad485124e17d47848b9c8beb41d40ba8e528ab70d343f88f9f003a156c32f8cd71609156e1a6801d0fd21fc42ad8bb9175e1e240098b91154e298c50b8f9f02c21f8c38f8b9d0e0a2054aa88823104217d490286971356192c331866115962d842f9887b06161a1434e86df0df63acc0d381ab17d2303c18a8ae90b3a2c12342c7e90fe2554445688151cae4b4c6c5846b0d0a31b432449ab8e3e481445680130fe6092c4bf8dc32202149c39fc6850dbe4bba382cb9d0f121c1430c84eb13911c165ce87890cc227222fac7e90fe22ee438f88152aa222b490285f50d3a395c9698d8b08d61a1431f86490cc631b2342c0130fe61c7c91889ab03da1f822facb9d0bea186427591aa8beb2e7433091aa8b3b0f0c81a455b91f6519c9d78eeb2a4e412a1a6c7f10fd22ebc5c18e83159636041a6948522f62c7c5b980df0fd21fc432a8f9f0ab61a74315455b81be52140e488fb0e2a19ac8bb434d9b021fc45c18e8315962ebc1a68b1f01be156a1a6c7f10fd22ee45d7801317222e0c82b8bbd115e36041a6855ba4ce2d848068b72869b1fc45c18013069a10d49378467169a007458283410fe21fa45dc8f9f0e3e033442f94f304022ba44b5836c869b1fc45c18e831596037406a865500262e445d78c5f1b021bbc3f48bb90f122a9c53187e320ae2ef41a6887310ea167460087550c4e156a2cec2df0622) (ReplayFast.packedGroup 6 0x5a2453f403b80762a9a9e7d2b709ce188a9e5c6570cb62a1c54194bb14d54f1626a9036a437037c0894cb5812a025c3cb921b03e632d43a34bef87ea0a9c727956702aa054c5f780050b623a9219cc7250fd20ce290dc7971ef500ee54b872500761fc4539893d1f121fc43a2966d0b5256d2510d21b14414f0e4859688a77f137430f4a558caa1d9a01dc05300aa01c4039807500a200ecb6e4767950e032c535403b8f0e1e743cf8a8300761d9c45988b114ee2a2c1d5865114a91d9e539803b0f3e2a0c3ce87870ece29540de865727732a1c4ed8a928ecf0ed43b38a6a94ab2a8c39280950122025c12a8f7b0a76084c0f984d5150a3edc3a5946719691d9e01d83a307620eac53f8a770682568c682876f0ed208ec11e8767000a0dac1b4820908124adc15585790fb91dbe3928785261e0e723b3c7250ed208ec11e855d000a160c3ec403b8f3e2a0c3c3876b0ece1dbc27c87252752192c32e8651150e29ac54588a90a423ac4a8593b914aa078c01d96aea77302fc30e53a98122025c29c41f5a2ea07d26b2c71f1ac946561a09194a74f026c0424cc38786330a9d1c71f00261e6463f53958cd6326a9c6cc9b00dd4e2e3c993eca70b1c7cb5740b38d9a246c0599384a713246c455884f26e94e1648d88ad1dd64e06a128004a6f3245c5874a39922e23dc7598a390c065be29bac8f311e211a489b52d1915e4b429b0c71f29694d6e3d59192a6af175c8a0874aa6a317cc73b5029ae7640a29a6c72506714d16545933f8d521bea99dcaab2643207c43c4a4b80ee292a29bc79b0a6d4b161a0921721ca287a86fc4dd23ae187a6f9cec9010137a69f98f5f0d2531ee3ce8cd49847054c6114b75883e26fc8c8847c937f0d049fe49579f96055c346480f8e8a5b9c40747998f3e335200acbbd12564c845dd8b9f160e255c5b18b4f175245bc4df8015258a2dd43108837019a1e644fc8df315d500565d485f30cae2ec438e92c9002a2b34915801c937f2dd427695c492af2c1c4958ba9003a1b962758621106e03344fc8c7b11910bce18890df0872207414782f282db05e46f4858719d505a60a994dc80bf1e6c022816900be01744ab88d311aa26fc37282ef008a1e6c02e831f02da2fa24abc79b008a114421e844f1f620c7c0b6c957154209540ec802482d305a40b68114a673234474d8bf50d3a2bdc7418aeca66b02fc30f532d85ae05e4037532b83f6081403786db0d1d4c6e5c786a317354c4e5648b4b163a0e9c5c051458e3e0d8c8a28f9f0e8d4c26302930589d21592944c97b01164502421c71f1f121fc4502874510861f7a93ed225115148461a097170135481e30e861901922ffc9445203836a0ebc0895071859a1f7277ac7db0fbe17642c448659dea21925f5c3f508de11b400240dd81ba03645f547998f3241c28f5c08b2871479e045808702ae5d1a4e7c9cf2605441e2ed877ea17302041b44f41914e1ca439380810219241e393872901011ade3518659120e0c4c35b81b11e8142ae5c788191719428e5d08ba3102e2e9284ac0d5139941ce5ad881716b93f0e5d78bb9102e2ed27ddd551175d1a2e58a8b9f1f162fd219cc83d0fb50b4e23383bf0396479c25b82d3067242ac34546b7a472254485c86b69de73efc7794db5953a0daa6cbcb4d168a20c457849d78d3e1aa44eb46b58d621ad44aa4ca1904a1ada625d07518ba02dc7e14a9da406026a418c831133327e44bec0cd084e18843a184e5239920c6418882f106e56b24b6d1a51332376241bc72323d520c6310882f89da56d2370c8a701361796272874a8b7b0d0c49e89f9100a03348508fff220e22a22cdc6a10d2e179437b44418d9a484221fcad1161a4d54585408f80da2014047437f95da2b3c1638aff06fe3f14a52437f86fe2be45828acf058e2bfc5588aed15e2110440a8af50b362bec50090bd15de2bdc2de89111e9e10fc57e45bd915a36ec47984731f51166e57f8af1122641cc93f95f11e9d11066378aec887f0d34798871f12221f6c5028fb71f1213ac3db437f858e2bfc56780771f8a529457642c7960a166c5588af115da0b1c57b83a715de0dfc5838fc51202320a1bfc8ab06fe2bec48992d310b2216c1f5d1372d4a00121bfd0bd15ed0b1e2cd8ab115da2bc45678a7313c628bc2de8b0306321e5c485837f0dc22becaf681b52546110421f843714120fac163882f03621a746ef8af4905f10142f585a31c050b1e4858797058e355440a8ca087d72ac45788afb036a2c0c53989e307d625b42d18699240d1b8645889131cf21b3454e90a325e6317400e437f95e216f4581890b159e1e5c2cd8ab115da5b1c5398a2f160e3f14625927d0dc220547ca8827104a2bec39288d524721a7403c897d06fe2bcc0228dc1058600921bfc51b225a0dfc89245bd8b362bb457896c70b7a2c1c62586e115da22c440a8afb15fa247422c9287042636d457746e1a19e2bc22dec8b11b5621144888a9d18ae1b8403e845915f9166e57c859b15da2ac403b8b0714a22bc22cdcaf711622b3c5768af12d8e2be403b8b07189620547e28ab1106e192c41787251152166c5798f910cca2c0c9518afa8b3720544808a7313c628bc022879b212a39d422a82c30426449427c85210a7214dc91285bd0b362bbc5f48a350dc920be3258af7102a2be403b8b071202))) (q (q (ReplayFast.packedGroup 6 0x25c37d83a914ee0ecc535803b14de34c435487870f122a2c9278a9a8e1300ac549803b14de336c5518909154e3dec48a8aab2136339453b83ad14e629ac20f87091032207c54f8a9b026e232a672cce51a61426e0158a93279629ca7bdc8c7083e29ca7b7c07500e601c402a805100a6081cb6e4d319ef6406a66dccdb14e5321e48c8c8699b700ec53783a3005634c453583ad14ee2a9c19a92db083e247c66d84bd08ca4c7a698c03b14de0cd41d18aa7083e56e2015c02b14ee0ea456cca7f152e33fc5534829a4222a7a384c8fd007629bc0068a830f2a406a015c02b0746283c53583b314e629fc4148709154633941a0803b14de34c4555891b08ce2b648458f6e9a632a8c04a809711fa21e2384c03b14de1c245534d0b908e0bb2414c03b14de20548a48aa3066a3914541804d10521e1c3c78d0b153520a601d8a6f22922a8c40a8e4515060d0484d8aab012201d4039807100aa014404b8053206e14e426a84f924aa282c4148a9f1f025b72384c923066a107c69881c913a61c228a4c03b14de0d0440a909b155633947bd509b9236119c7a69244941f283c5394f7b902a00ec5378091012e206440f8a9f153608d445987250f0a24e427c87a70a722a0a672c03b14de1e543c48a83152e2a6c062820e95b3107c5534a558f5a03ca507c9db150d00ae1d1803b14de00ac53f83b3075229ac53b8a7309c62a2c52a92dd150d138e45a92f88057192c0158a830cba29ac543919b14e500ae01d8a6f005629dc1d68a73001a29aa015c02b0c9600ec5378a73150e326c9d3402b89c62a2c45a864b007629bc2898cad0c7e1b2c015924d1e4629ca271c03b14de19543288a6b150600345394251a4ca542a01dcad909c60eac1d883b514e629dc53f8a6b21362a2c01d864b0ca229545438a83279e452a01dd09b15160944049809700762a4c47f933e8077426c5458ad9076a29ac1d88a7f04a201c4039805300ea014402a803b1416072c9678a0f27162a0c3388ce511fa45245514ce580e201cc029807500a2015401d8a0b04a2426c54592cf141e4e2c5418ad9076a29ac1d88a7f04a201c4039805300ea014402a803b14163dec6d28aa30d3a3392967cad9076229fc908d11b154d3dee128807100e6014c03a805100aa00ec50587911ef5426e56c83b514d60eac53b8a7309c60e8c01d8249242e4b140ef93e1154d2b6684d8ad9154d426e128807100e6014c03a805100aa00ec5058791154623f47bdc81f20352b665398ad92bfa2a4a56cc25111fe29cc9e8807100e6014c03a805100aa00ec505809501221e4412a821f14ee0d047bd81f301262b627f3c341083e4ff2693cfe7150d09465398aab04a22a8c9af8aa686b322bc1a0835884a32a9c029805500e201cc03a8051155629cc12885052db90946555825114fe4784539425180e201cc029807500a2015401d8a0b0f22025404883b104aa094453983b100e201cc029807500a2015401d8a0b0f223dec0f98a9306820ec4048809327860ffc56cc36d06ce02dc1dd92cf14d5147e35194de84a3087c53b403b94e609441a08a77068629ec28f8095012600ec53f91431a4d214e272922a807700ec55388fb190d00ee429909b04a20d0453b834314f6014c03a805500e60144038803b141e09245538ad9089a47845554ad9812a025c20f8f17118a1f8c56c887b15453c5e48a891f15563ad4551485384a20d0453b834314f6014c03a805500e60144038803b141e214c47d8aa71e2e29fc48a891f15563d6c5514f1784a20d0c53d834114ee214c47d851f1335349e21b849490a72a9c9088a6b04a2026c1248f170cba214c6934f1784a20d0453b809b0a3e229c78b48538c9606f442987b924cb137430c4f178122024c08980df1516148478b95c4a4234a7c553509b84a209243c3879b1a4f4844541451f84a2138e1d58a73068229da128c05300ea0154039805100e25b7412886471a4e2a8a1b5c647154623ec4808a7f154e1fec993425184a22a0c3cd836b03e63dec84d8aab11560dac38e83a307560ec41da8a7314ee29fc5358209040227349328d052b26569c002857509c6147c269509b84a22a0c3cd805300ea0154039805100e200ec5078d271546206480d4d2784a22a0c3cd836b03e63dec1d88a7314fe426c5534cb5803a2ab45538a730ff656d2128c36b27ca349c0f98aa30f3e1c743cb864704a222cc53b83ab1969094604a80910f02084c12853e586d607cc029807500aa01cc02880710076283c04a80970a32349c55187970c8e21e440c8aab11564f92323c90b1212191c55353e5812a02447bd825107460eac1d8821314ee29fc92683989a4f1c745438d27154d0dae1b58a72a7a7570c347973f02a9191e53f8cff15250dae55393e106d6191c029807500aa01cc028807127a65b729f0c3a307620d9c20f8a7ea7a71c7405b80910126045453580c713f21d2c3a384d50f0e1e7c81b436b86d629ac1da93d286d70dac53f83b122860db41ff9688a2874f84553436b878a0daa323d14307460eac1d883b514ee29fc535836b27962a4c52a87671516191c541514380a601d402a807300a201c49e9876715062a9cb6e871d037a1e7c063914302511d9e32e8766a7a74f4c553836d083e29fc9f0c90d12162a4cafe8aa2a7b71fec55353d3954e0db49e8c3ff083e) (ReplayFast.packedGroup 6 0x1b9601d8a6f003a2a9c5398a97083e1eb49cc820709d620dc3a446278ec229ec3138a0f16ae2a0c6118aab133629fc00e8aa714e62a5c48a86e49337065c53b802b1335308e3b08a7b0c4e283c5ab8a83032e233445b8a870cc239fa5abc07100e6014c03a805100aa282c45288a3032e29dc5ab8a8b115a2aac2268a871a4a29cc0cb8a77089a34c4551878f005600ec5378091012e0f0c0428eff17ea31a41bc88150ea62a7c77185390b52192c3b3861e96af01c4039805300ea014402a8a0b0ca23092498c8fb007629bc47f890111fa2a4c53f8aa71546443c49888011305283e5078a1394fe450c5394a0f9d3a01c4039805300ea014402a88298c8e5b72313c8ab1556189c47e8cb51545189e3b08a7b10522a0c4558aab032e29dc4588a8b0ca2113404980950056125453f88d5007629bc04880971e52189c29c8787152e42d45394829832e29dc3b08a7b11562aac226802b2c3a1d8453d803b14de065c53b88ab155611344588a8b17ea284c40a8a931c8a2a8c75a88288ec300ec5378b57086a283c6118a7f08ba117c2308005155648446b08a831ede2a8c6988a9b0f4e14643b04f6f96ae10d46118f169ac310d46118a7f08c22aac908845d08be00140cb8d61151622dc6418a8f1ede3a7674e8aa29edf025404b879510f63ad43f18ea5153d35869088c2314fe228c01d8a6f00ea01cc038805500a2014c4588a0b1a622a8c19a8c69153e2104b9a8d610d96180ca058eb91c3d35869088d60984700acade890d121645ea507ca87184622c45074d2599da29fa611cb57086a308c53f8d25152624346764d259a4a2a0c3288a8b115a2aac9088cec9a4b4e5467692111556486c5534c2380e201cc029807500a20154505864b16ae065c22e845f08c2001455588b7242234c45518c231526248c66e4c23807629bc19a86570cb62a0c5358bef879234925abc02b012a01d4039807100aa024c028805316ae308c5058bef249e48446988aa3092a3c5e53f8e9d99e22a9a73fd2cf003934c604a809726112fbe5f788fb1a622a8c4858aa7196e29fa698c8fb22e22a9a5f7c07100e6014c03a805100aa282c0158bef151622b4555961d114a31a454f8aa71a6239fc6b0ca931b22269c34e92b5151d2fbe5f78197005600ec53780950126189445b88cd092a421c53f91491a623dec5358d6114e5308e5ab88a5114600ac04a8093115622c45558a8b1d3a2a8c47e849519063ad453f8a8f153e57442bf8f6f2aa63a940028c23081e2a9a74ec8b1151622ac5558b5717de49cc78b80eb0c9e3a7278bc8ff1d3b2a4c93f8aa681d700ec53787a7005602540498f7b092a29ac0758a7e996b32d454b4bef80563a745498bef14fe2434ade4bef9d3a2a4c5418aa7114a103c1fb8cb711f6247c48a8aa31556434454d8f17153e2fbc4d38a8ea1a3025404b878f26413a7674e8ced1216455a676c02b2b792d5e0cb8a77007629bc04a807500e601c402a8051012e014c5ab924f088629fc54392f91506195c328865d15262a2c53588b121a209345058aa319da4c82984c81f0f1221e297ccb570c964b3e03a807300e20154028805304965b72927caab115a283e545864f0caa2a4c5078a6aa4374a2c68b521191fe23f48bdca9322af2a9c93f8aa2a1a3065c53b844314fe23ec65b8aa69aa705240374b5780ea01cc038805500a2014c5ab8aab1156282c8688d52a2932a4c34f8d909aa700ec5378a971aa6081c53950d18fc6025404b90d1152e4f6c551878910f5434603a807300e2015402880532dba191c9ed8aa2a137093453f4f7b832e29dc01580910126486a7b7c06b00ea01cc038805500a2014c7cf96dc96af22940cb8a770126025c2218a7f1ede2a4c47f86fb0d3a1c243518a8b151e22c466a868f029a1a345ab840b2dd12d5e346868f029a228c01d8a6f152e2d5cb758205291d3dbe0cb8a7708863a7653f8d31154d354e451803b14de1d1c3a587870f5a4f12698c921196d065e0cb8a729a4f0b3c0144ce5886a56f266dc90911fe2a8c5538aab0ff62592612c78f0a064ea219ec1cb077a19c43d6833d00923a74b1980f1261201bc0bc8f45000a17fc78291568e0b176c9264197832e00ec537801d1ede41ea0cbc197007629bc015809101261c1453547098d3e1aa48434705952e3774a7944e387721eb49004197807629bc015864b032e29ac32d865d0caa2a4c5438a83151632b445a9285000a3c8c23b8435249a2aac53f89012b79065e0cb8a8b0c9e4ee20cbc03b14de0ee427193cb152500ae01d8a6f074600ac549870914fe0ecc1d48a6b14ee1c14325864f0cae2a2c0cb8a828e0b1c2453f83a914ee309455588af19b62a8c53983b314d6339454589c9242e11dc382935d185e3d245b94ce5984a421c3848a7f00562a4c4868093012e4342612c70914fe00ac549890d0126025c9a2870914fe29cc1d48a77076629ac01583a3007629bc03a807300e201540288053242e08d45058c250f1e45ec5414c2580e201cc029807500a2015401d8a6f0e1229fc1d48a77076629ac5399217046a282c45a83a319a608c410989c9086a23340158a93121a024c04b8d33153e269c37d8a8f0d3a30946a9868e99b71c2453f83a914ee0ecc535802b1526243404980970df61a7466d90870d3e349a66dc02b15261c2453f890d0126)) (q (ReplayFast.packedGroup 6 0x191c015803b14de093453f83c3001a0244541876127a22a9a048c03b14de081c3b38db5150d00360e08aa30c8e00ec5378095012e21ec048879514d60034541409183822a8c323802b007629bc04a80910126025c43d87950f122a0c54d8115016e3da2126c0eb0426065c53b802b049a386453d424d849a2a7c3f88aa6849b0d0c01d8a6f040e1f8c0e08aa30c8e00ac0488093012e093454d87a10e3a36fc30d85b114d606f46ee8ffe849b1e2461541c1a7b614d43138a7f049a00ec53787ab01d6065c0158095012607045558de306d5070629a862703810dae48b8b69248a44dc422889f06d6091a313c24d14fe24045558aa70ff6447a126ca871526093429a8a7f184a2aac01d8a6f0f56065c53b86e5151622b46768435086e29ec4ea862719723c6a313c03b14de192c32b865b150629ac2759283266914d629a891f154d14d663c8aa686d7077c3a3424d921a336c53f40eb950e14d412688fb007629bc3d7864715461c2454980eb155624041b58a7f066a2f6a075c24d0f5e191c55180eb1506189c01d8a6f10521e3c54d884526cd20a63d780eb1506189c048809710c61944414853890c709343d7864715461c2454981971516197c38a47af80ea01cc038805500a2014cb6e471598ee187229ac03b14de01d4039807100aa014402989310a691c264868f168a6b14d412680eb1546191c3d84535849a189c01d8a6f0f4a2a8c47e890915562a9c54987af10b24d02126c03b14de01d4039807100aa0144029824d0a6a1e84b6e4535950e1c24549853514d62a5c3ea8aa68a6b2a1c0758a830cba218c54587091526189c01580910126025c32f8115022602dc06a864509f214d426a8622849b093469280eb150621dc32e8a6b0c9601c4039805300ea014402a8a0b10c62a2c3848a9303961c5401d8a6f0792072c5558d3115460cd45a8903313062a9a126c0eb150621dc32e8a6b0c9601c4039805300ea014402a8a0b0f1e218c54587091526189c0cb8a77012a025c1268aa3133629fc0e5933b0e2b246c38a499b832e29dc21a8443155639e4553424d886a00ec537824d14fe110c21b8aab07d629ea43bc07100e6014c03a805100aa282c3848a930c4e065c53b88771546266c5098aab07d629ec5248435086e283c53f4a49832e29dc31387091526284c555886315161b340758a830f1e025c048802b0a7213e46fa837a942721dc5518709152600ec537807500e601c402a805100a6309453f8923141e10d46348a9f11a620548c987e92db9283e0758709152600ec537824d066a013414283c314e5266e038807300a601d40288055141621dc551803b14de24c63d596dc90ef03ac541878f0056218c54587091526189c04a80932036434440a881715562a7c36680b311f2378c53f486380ea01cc038805500a2014cb6e80eb150619443848a930c4e00ec5378091012e3dec53588290a721e3c3ca8a9b15461c749b390cd102a2aac4698c25086a426a414c03b14de13e42818e5f15351f5633690808e131b9438447198c4213b4272903d23991c2654580eb1506195c313819714ee00ec5378091012e3c6c34e8a970e1213e429c87870f1e1e5454d8aa30a461c749b38521219a20545558bf50d4629ec9e98a8e8e1303ac54186571e361a7454b8627007629bc03a807300e2015402880531cbe282c3c7903709aa2a1c545802b0122024c31f86630c42377453540eb80ea01cc038805500a2014c07596dc8dcb193c3848f1a81d703ac54989310dca2a6c01d8a6f0e3a262c545864f0e123642075c931012a025c0758aa30e3220543ea8089010e20a443188770fc6447c553482992621c6454b86e51536213c555819714ee00ac4148c2314fd20a60168aa68fab1c6456c8931007629bc3728a9b0f4e20a400292710fa920a642d87d5984a2aaa38cc6e51536189c03a807300e20154028805323be5b72075c03b14de1b9454d87a70c4e065c53b92730c1620a455580eb2e7e360c00291df1c8a4b8c1958a7f1516226c2218e8714d61f5454389db2de103ae01d8a6f0dca2a6c3138829155624c407589230383309453f40eb807629bc3728a9b0c4e20a4555860b126200ac048809301d620546128a7f1336070c53581c111a23dec089869d1516035489641c18c96195438c86cf151503ae01d8a6f0c4e1b9454d88291556182c9398931032e29dc72292e314fe2a2c2218e8701d629ac32581c10e3520a630587a7122e20a2498c03b14de1b9454d87a70c4e23ec4988a0f15562a4c9a187af1546182c414c8451c2649d23d7c90b154e29fc71a93808dcb01d4039807100aa014402986e5141e2a4c3d7882915451ebe4988aab11f600ec5378a130f5e182c70991371c8a212c00281c30e2d283e4988aab121a242453f8aa3154e321c53946e58dca29fc3138bef152630948438aab007629bc50787af005602540498495086a2a1c65a8cd90c96196c3278a6b151601249418c6522ca0cac4268309078e292266ccd9119731a7487b8aa6996b092c325866122922a2a612c19714ee00ac6114bef94fe065c53b802b17de2aac611c4432b792fbe53f8a0f154e00ac6728cb887d7245c93b8e1710960faa507ca0f154d2d5e41b8620941f2a8c3c48a7f0056025404b887b2d121f8c6a7499b866a2fba3b0c7ad040e0d9c4538cd90135) (ReplayFast.packedGroup 6 0x133470584d12dde56748bf86211152463405b80cb086a0c0c22e830702d23014b75923d1ae905a65658077177a2c7c8a9847d11a650d4458877f17061e943d180df0d0904b60438153025a006c53781690686309cb56416994de04b400d815302d23f2c3478de90af63d440b58a7b2516200c4654a6f825a161c7e5416d88de5ab2096c153025a1a3a0b4c393174d04b60969225034606840b68fca825b489404495c303463f2c2c5806b02a60ff46c081e7270e3a140d086d90c4218640b4920d025a0e5c537416980ee05a40a9926f19020d841cb903094df1a740b493ad00ee538c7e293de8727054c0448a6f0726489453b83fd11461a3c7e581a102da162c6c085ab03c25aba0b6c15307ee41742bf93f502da01ba1c9ca7322c60e4a539c4e50e42006c5378153010e5ab41a18a7314f61a3a539d6e7247a29ca53dc01b010e0ab47e58621212215ec9458179252210ca53bc9d522023602539d5770e960b6c97b4a6f82a6309a535c68d1f9616cc00285fb1dc1299e0aa869294c7246423388f6845308a42e5895494bf001403e82ff18e5050e0d981ad028624c252dcb450ea22e5252bc93712a9294e8218b78949f0d941b0828694970af418f4a49848e4bc2523c92f1261290e4a88930947f07f49e6405f80f601ba006c00d1e2500ce019800d00bd1ad6019800d0d690376019800d01b928ee019800d2181167e019800d0b3d1ade00680330d6d208e019800d104516ee019800d0b7528de00680331b5d172600680330b91016e019800d00b528d60068a3493ef00cc4fb4a33806600346734a2f801a00cc8bc4141801a00cc0a04a2b801a30b2513c033001a327203fc00d006601fa0a8c03302a10e56006803307292216019800d110911ee006847a942700cc0068e52929300344a44a0f80660034832431f80660c7a4adc00d0066256a09fc033001a04fa202c00d0809282e019915493bf00cc0068fb0836f00cc0db45eb806617aa4ebc00d00663cb249bc033126d24be019892e933700cc0068be892ab00cc006895492a300340198950927f00cc006893e929b00cc006894c80f300cc006807880c30034030494b801a252a4a3c00d181d24c60068946913f00345ef4877806600346884863801a2fb2018d5b500621872414cb4313ae2cfa3c5c42117561e2c5ae47938f2630023d7c64b1782466c5204767969a2c7c5de943513bd1d7e338875e8dcb0e7491983988d7722bc41f86ba8c9f4d3c5d4453787861d8201bc9191cba00da29ac08b1fd2438a164c2f505910a9600e866f01964f3c15244bd883e46447dc9256830b19bc152416387b60f8c0b18184854b0a949f34197813619bc0cb436b897a0b5489e42a58136065e06593be812f1b2c3678004806700cc53140379126001201ac09b054900ce0198a3b1486065c52b8a53006e00d452f8039923e2ab49934035806a293c0cb8a5714a6290c01b8fa706d628fa01bc035149e294c0198a3b14861f8c3fd87f114be296c01b891514ce206404b824b0072192c3724097921228fc01dc7951a7100e65218ff5148d00de5298033147620144c188c6806b294c0198cff147500ce0198a33075200dc01a837c806700ec5138033148e193c5218035007219b43d7862c807700cc04b8a46806700cc5338537149e00ec51383b30a6900ee0cb8a571166290c3318f4925ce00ea29bc03314ce065c52b8a430d9a317441992d501f6595c002403392021d9c5158829148e00cc5278537144e218c51f865d10ee294a431ca430cbe32b40cb8a571166146c6ef8615250a1a74002823d11a220548928a8d253514de521865f195a065c52b8d771dde485c51740339052291c0cb8a570066195c32d8a3f1efe289a019c76714560ec40198535144d00ce4148a470ece28ac1d8819714ae00dc019803914a63dfc38e8a3f0f3614dc431464f949e193c37248299052313a43bc19714ae1c741d88037006600e43cd8dd90a6f07cc6ad853714be13543ce874890c700dc019879b04a520a6521864b0f5f194451f824b14a51d9e529819714ae22cc62c88150e3a24046de94c5146d1c2628d87a7077a358c5fb8d4b253502764598d051b0602721b5c79506d50b4e48d8b0f05a51b9601a80390c5e36743548a4b14cd191e4798dbb28223ea2313cce90c37127c7d44535806600d432d8f4a87e71b7c1f9436b8a5e195c78e43538d963a0a13fc8b50782334a126c20707860cd43d5917d050e09fc0e093992ada1d84ac5804d024a322a0e0c3c30f56081c19a828722fa4adc20e87fd188a1d34390937709d215740264197945e298c52995110f0e1e243c7879114be28fc51587fb040e3e7452140eb8e422f8204bc655189d02563d18cf505f2315a049c6db19d502461a0823526060ee497e8d2b22660da203ad46916c901ce23a83f507ee0514727814f0e5601545ff8c1d0fb101c62778afa80ab0aa4150814f028a15f40374053810e02245f5902680a32fd47d088d080773ea49a94021801a00840198c10801b01d4039807100aa0144029800d2db900ae45583ea801b03ac0cb807500e601c402a805100a607045518647001a00ac505878900762a7c38f901b102a57ac3ed403b83822a8c038807300a601d402880550056282c3c4835301d500ae006803b14de1c746188a72801b29cc3f181c11546)))) (q (q (q (ReplayFast.packedGroup 6 0x11f679c8ae0885f2e9400e842f09ce2d6400983dd0d023612217cafd003a1884065913b15850d5639687de811b324c1ee4031a94222bc68988f907420ee43b982408027159c0468013006201dc465869307fe04e41aa8afd175224f420f8b2f072753a41ee4355803a1a4c346869d1f96230c0b5835509da16cc3108619268e17447df866302ad0d5603b8b07118623ec46594012516327a0b5c01d2b6a13b40494031802602342b38af9171200c4049c01d0c32188406688371b1a1d2c104820106ca01bc04088c90b6629f444785470e16173c3094031811a2be4009801d105e2e22009c08d003a024c0098af913322e22009c567003a1a34349803113f2004c3fd817102d61884275873709ca1d0c8d0950b04c6019c9d940318ace1a4c346869d00ee2ea40188cf113a62d140a68ca9165d00c603b8ba90ace1a3434e8ba500621fdc6f04031803a2bf4af988c100ee2ea42b386930d1a1a74018892b06aa0b640378783029a4b6c5978da3162d0d5634e80771fce2dd40669011029a42bc1b7809b0786193c26384dd0f72490a018c01d2be623047e586930d1a1b1438080052eca00a4018829906862fac0b54093803a23ec04993831be1024e47d8af917122014ae2408d8ace00745828ba7172201dc046809328ce454c405901119ae13943a1809b1891024e5828ba70ace0e4c0468077177a234c0098bb500ee0074a3f87c310161ff4066901109ca1d0c04d8fff06da2cdc1ff83da811b1a341c98ba7160a007434e847d011a024c1aa80cd106e15ba1aac077177a00745d38b050c4213b4272806f01363bfc8a988d48127080400e835506c60d7c30e862109d613b4272806f0db6024c0bd863502461c0c33c408d803a2c149c283852d5e023466a88a70e421c8c41b97650e9a1a4c1b68c490db610ba23ec3930d3a01dc5de8ba7160a08249c28385286a236a1c9c077177a2e9c582801d086a165423e868d07265394a7a83b71dfe15bca7c8d128adf0074b578d8d0412512c63d879900de18642d986ff1dc10e4e04683930e3e554c879800488fb11f42b7459586860d04a7a456f80ee2e9c0098bb5160a2ef42b7880b28fe462c5dc456f803a01ac066901109ca1d0c04d8fff28b6539223ec69d0d190bae6a885c11d6a10d40c688cd003a18cc175893f133626bc2b7867d221a0fb4215847d100a27e40b08595128d18ce3f188190f8d1656144828d1b124a2c8c783f915ee2bec0b8907488fb280c32f89fa885716d432f8b7a87db2e0c32f8b9c804f165401343858e3a5aba133c7210e461572131c0cd0e3105b64598c5882d30d240b68004825b1ff43a6408d84c602348bf84ed174d02360b48263270e05541a1808d06ce077c319408d82d2098c9c3815504ce0fb404c808d0856053409683b9070a46344ce829d054633540378337000a139c2d885ad0bbe11f21c2c16904c64e1c0aa826707da02341dc804b00ee02642158343263211b487883850d8a176c2e888a9125235340f28cd506da4c2c30b801f277518ce0b48263270e055413383ed01320234215834319120da41b383971166185c0fe81f9263211b48788cd5066e00a47fc85d108fb226c9dd442b88b60edc7318396811b05a4131938702aa01dc0a6869d068604b4215847d0e5222a424e863328fa0db404586c50bbe176c30b9407011a1dfc7f18214811b1ca4046876d279a00a2319c1df03fa0784037918d0b624c6422e808d220e001224ec1f9198511f6215816904c64e1c0aa826707da0d0c096807719aa22dc4548c8903de07941e1918d06da012c22e849d0942185c0028eab1e0a4eea215c16904c64e1c0aa826700ee05341a1915308fa0a8c8c69019085622a4394876689ef2b1432a8b7c89072b0c32a8b7a8857022c096807d00ee228c45b941d03fa01bc27385b10a4a10aa23ec343025a01dc0028483204e177c2ed8e63053a07bc03788a90b6222dc215c08d0efd0fb61a180772812032c4ed914b06da3b3c0f0902684cf4dc4928816904c64e1c0aa82a3231a0be422e86d5025a01f41a18beb04ce228c52f8ba684cf0d0c4548c8903ca1ca41e8836d19aa0a0430b804d0a8644d2131c2630c4220dc5d3426382d20d0c09688a908fa18cc36286d50bbe17442eb826301160d0c454816900ee41fc3108cbf14ce032c1f6826719aa1e8c3b6880914d628fc3c142678abe012c0fc84f72ada099c8ac43ed840210aa131c0770c661b142eb85d10daa04b40b48343115211f48bf84090d2616cc4948621197e299c1f6836503e2098c404842b8f321d22131c5d10bbe022c2158eab0abe098c9854633868622a4319812d000a05a41a188a900ee188404082a30c7631cc5d3463b846e08e445b447d80ee176c31d80050a4a4e3c767416980ee0d0c09681690ed622a45d384e51dce001453791530c6611f2295d17f258511f609684e51dce29cc1a188a9000a29bc80880771d9e403423e94c519aa14acb7584d288fb1394808869d00ee22dc3a78dbf07a23014037857b155a134c23e8f0303e650c49648b4f159a2d8c6e08bba94e7276c9b5815694df10241a1807708ba4b0c8c6814d05320bd403784e10c66186476787010e0612e23b5c721174d05a6096816906865674b8d8411000a5bbc5f5416982d21a3223ec76b19a905a6347814d068604b4ac385810af6) (ReplayFast.packedGroup 6 0x17cc8868af3160e0aec0b880c9156242f457683750ed62bba15dc06500390abe4fc897d003904c648680130d3e007c2b3801d0d0e1be437b8139034e06d42f185930b6e04c455882af207a232c4fc80cd02f50abe27688050b6504c6486869f0dee178c37c81b3034e1a1c09c9687090e04c44f182af07fe0aec15f87e313f21fc43fd88c108322c045778c9f10ee275c58387c7086a20547468f4e857f007424382bf160e327c94584ed2d890afe00e84871a862c0c83b8af309d619bcb62862302f210a215dc3ff13c60ad416d8417059a251c577899b0872275c580871f0fbd0abe48686f9034e04c44f186f70bc606ccb43801d055e0ad4403894713361ddc5838d45160641dc57984eb0cde156499a862909f229f2157c1dd13f201bc27685b283bb03240bd4131803a48ac06584ed0e3240f4104945e811b0684636401f802619f415d8131003e33c457e91e1083e023400785b4811b2bf48f08ba9174a23f4046911b1bc1023657e91e117522e9447e801d011a2c5c96d80cd055d023657e91e117522e9447e88d515fa00749b88b9523c22ea45d288fd0fc610d42268b2f068632048c7840b1c8e00a43308b59107617cc01d887b102a551c7ba830b17422ffcb5087d1054e40d44588813177d007e57e801d02624dc456182bb0fc6004c5a2808d003e2c5c1c981dd207a10ac68b8b9514c20afc21a94d1231e0d0c16792050fa2203215fc1b5174a242c1d98a07003a4a8c570842f1aba1a641bd909d0df6124c24a80db057e17aa217c78710762f149b1851b10b65daa215cb4507262e94485801f162e023422b8ba88727007c58b8afd003a04c49b88ac3168a0ecc15d8a070026274c3f5910526be05845d18b9529c62ea42b481b50726110c1ea8493092a0afc202401f811a2d1457e801d02620aec00f8ba90856274c88280cd172a187431083930cc229c46fe442b95fa2d140ee8ba5003e2ea4480801d2b8a24ac32f8cd7055f2ffc6f0401f916a2bf400e93710fc64d7c5d281dd085657143668fa90dbe239c5ca8f2325ce58fc570804b0f663c945ac86611c1a187400f80810c7a0aba215cafd003a4dc456183b3174a077481e8d17172a29840da842f0cc2151a0eec01d15fa16c466f856e811b2d1457e801d02624dc415d80130cfa1a7433f808d116a10ac2418ca303ba40f2241cafd003a4dc456183b31a2e231c5ca8a61122206d45d2842f0cc23e645ac442f95fa00749b88ac30c3a190c05b95aa885722d434e801d0c4a16d421590750c3232b431f920b098e1c4c29e86ec811b004c3418b45011a2bf4009867d118e10bc48895fd0b6910be46388fb162e004c33f869d15fa007409882bb0cfa2e940ee842f1fe619846ef84dd0c3a392c5d08bc50102033493c8bff00de2e8c8518ec71b0e3714a97442f974a2bf400e937115862d647cc8b9520ea345c0668ba917fe110c7ba88d283bb2e9457e801d26e22b0c2d8903f0c322d6432f8f991729023657e83ff082a0234597413185762bf4009867d003a2dec098869d179e2a445d48e412bfa478468b891313a240f4213916f0cda19ac2d7871720fa22ac0ee413196f60aec57e80130cfa00740988343082a231c217892127ce2e545618483217a2c5a241c4151eda4b6c994845b137e2ffc8a38a31231d10be0988afd082a0d0c5bd82bb0026159c2178ba91a2e2e542418ac3217a2c5c4578a8106ea11c404c839b07420ee473182fd1cfa306c1204483882a0d0c319442f885e2bf420a88c711f60d0c3198b7b1586120c6ab8b1711a22334aa38f7517421c94a62442f95fa1054463834316f619f400e880113a6244470a95fd111239240668ba917861b8c7ff8a5b162e0ee48f88beb0bc213e46e6413195fa10bc5d491e1168a04c447d890b253e2e92098cafd085e2ea48f082bb0026007431a88c722de4a7cae2856107fe2e8c2c885b10b5e15ac9158ba5168a2ea45978b7b140e2b0c24181310766194c3b38b948ca722bc561801d25a2415483e866b0e2e2d6498e91370ca64a645d04767836a3f3424984970876283a31acafd085e2ea48f082bb0fc6244c4888b9517862dec5d28635168a2cbc5038afd002600747e687670b2617cc5ac876b29762b0a3b5d293076606d4507849513ee125a3b3cba5140e1bdc37d8697034e06d40d68ac3141e21ec41d91e311bd18ee0d68a0e8c6b16fc314442f85762bf431d842f174645bc47d8b2f11aa368ca7492db162d10be31a8cf1085d18ee57e801d019a2ffc4e98ba30c6b300c5d24291851e0a4406e4633803a032ca5d862106da50cc37682d900360832217cb2f135a2d121c9c013165e4a745a242bb95fa24f4009867d003a232cada83ff083e2d1415d867f0d0610bc9b8903f15862d641c98b950b6a350c7cc8ba487272cbc88f8393175110be5e78a91223e2ea215dcafd003a232c20f8b45118623ecada893d165e10bca748ba91226350c2b782ba891719bc31142bb972a16441ff8afd0ace00743d782bb2976139c56188eb0b650aee57e87af16f62e945ca843b0872004c5ac883b0be63f3470386fb0d02122c1f08d3710f20aec2e196dc8adf2e945ca9371158606d481f854785f62d62217cafd1196107c5a288c311f624f4597842f19522ea2217cafd1196107c5a283ff118623ecada893d165e244c6a1842f1729)) (q (ReplayFast.packedGroup 6 0x19b41f687c7267a21d444582eb05c20c2c5de842f163e0edc49987032c81156600e801f160a024c5b0856117720afc2ac8b1e8ac3194432e8b8326d62b2a2acc01f15d2004c2b5856d01262e9c50b8b05003a1f1c43a888b05c22f74565842f1706187c05b90070d0a020406d80d703ae295a217cae916c22b2c02283ab142e4a4c06f8a370d0a059c08942bf974e2c1400e933d27fe01b49764093803e2e9c00e900d003e2e9c049824b0039024e00f8b9d057e024c5d3801d09d62c14009867d0c9619843378b8322d21f242718ae9085e372c2ac879717721884066880a8ab3012c3f184eb1ba61bec27c85e30abe1ea43cf933d069a3f0a217cb0506822e9c00e83b71dfe3e7c4058bb5177221b46ce909517790cfe1038ae8857f024c00f8ba7003a13ac3108b05003a033440593af01a7403400e4093803e2e9c069809282d7033441b833f00dd034e00e8b0509d62d5c00e84eb27364e3c9d74093803e00745d38b050ace024c035806d01a608040b58837010231fc53e854b25d905ae00e8065174d034e00e8ba7160a13ac5ab874a8127007c5d3801d09d62c1404980d30e96229c41b836c81a700745d38b0509d60824808806e8127007c00e8b05174e034c57484eb01262d5c9cd40d3840e1eb47ce4093803e2c1400e8ba71f4e2ee495b8b4d22fe2cdc1ff84eb0a5e159c069813101261bbc95b8b4d06320ec41ff84971f5e372a098c43b1e71024e009801f160a00745d38baf1d8a2ed45d793910125034e38f966d0e95024e5dc8bb51f8615ac2b48aa912a2407a00fc567003a007c09880d309d6024c8068afa81270abc04940d3803e034c2b3816a81a7034c4658013003e00740988afb01a63ee458085690ada345c5838af313c627e440287fb02c22c0c7ca879511fa0afc6cb892105d63ff215fc8fd00261a6c8d59239146d034e2178ab102622bec57989e301a6007c009801d07fe0afc3f189f90fe21fec4608161084605e45808b0315e241d42b585690f2a242c1d98af7276644349498b07141e22ac6bf42bf82622bec88f8b07003e004c2b38cff18c2230c986855925162bbc15f8c9e8ab3007427685b30e164bac00e42bf8d060afa217c13115f60074336801f0faa186439e88cb003a04c457d801f0cda18643ea873d09da4b746bd8b070ab2032403787330026159c94582cd0fbe10ba2acc01d11f6240446489831b2d10be8d8801d0faa4b746bd856126722c1a15fc3ff130641a41ee40d38262007c00e864b117610bc5798afb0ca2197457b8ab10c3218743ea8d7b0e7a2c1c06988b51162318467f8fc52959034e00f864b085e2bcc32e8ab11176034c00e813115f6007c30e8d7b0c321f5439e84ed12fe004c912950b119633fc8d883ff057e3f142ac40d3803e0074325842f15e604c457d86190cba2ac406987d4885f192c00e86190c3a13b4066903d252904c600f801d0dde04c432b842f1796399c9b88af2885f0074325824a8263007c2b3801d026205ac57b8ff50b6a23ec09885670026007c0b58af713c62bcc2cb842f0b8219fc35186a5160e25944888af116061e542f9856f160215a431987bd0dfa06cc31146338be64dfc442456f915a1c7caa987df0ade24d2217c567003e04c40b58af30b2e16d457b842f16021c7caa987d90fbe2054580871f11f6234458392050adf29b47dc442f8ace007c098816b15e6165c2da8af70dde1eec2178633123e15ba319cb0711f6007c00e892b1b4a2bfc38e88b10f3a1d14ba28c9e885f159c009801f02d62bcc2cb85b512ca24445788b030ad215ac6c28699085d165e2da85670026007c0b589e30fc627e43f887fb02c22c04581856b0ad2188c2b789150b2d188e4f186a30d4a2c1c48a8af1141e4db22dac1310ace004c00f816b15ee00747988b010ad615a446187e313f21fec58189091fea2bcc2da869d0d462c1c6dd8815007516d6581816113c6231c211859787262bc22b7cb0312122c046a88b068ac32c1c7ca879d2305156634183dc8a8f3adc3a5416b855e05aa241caeb253a2b4a22bcccd1b064124002442b855e232215fd28b1ea90aee3d48f9c8263004c34f801f003a04c46cb82bb057e27e43f887fb08462c0458189091aa231d458342bf8ace007c009869f003a04c46cb82bb057e0ffc207898315de13b42d989650bc62c1c47f912111a21a0440a83e105121f0c7c742bf803e004c00e81311b2e0aec678869f160624244b28fb9160e3e5446842bb883e0abc4654131803e159c00e82bf026240f42768805012504c615f801302621a642cb890d090e1a7c00f8567003a0aec22b8d431eaa2c1c94588d1155a2054215913888af04c42cb80130d320afc15d869f003e159c00e8b0308ae2bcc7d384831e9e007427583ff121a121c31484f90a8e01943d68f9d136e3adc55888eb2d89151e4868487159e3c3c37a448389d61c7c36e840688af004c34f801f0ace10bc907856b23522c1c580815d15fd10be17d81ad0f2a278c2b38393142620543de8b0108571c7c3ec42bb93c6004c34f801f0fc627e43f887fb02f22c04581856b05760e4c57942bf802604c434c8597121a1a7c00f801d1f72232c3f189f90ff60abc4f18b01160615ac1c98af30576032455881b5057e1bea1c9c79505f618ec69b42bf9f72243400e89f90ff60abc4f18b011606) (ReplayFast.packedGroup 6 0x740538341077248043d594670aa25212053c01f160a2e9c377809316c2159c00e8b1f014e04c404d89db159604fc05c84ed00de4e9c0668b4d20ea0b845c1413f974e2c1400e8bb9290a02141e184ed1f0236fc9db802482632e9c3778b61003a29f4272912709f200947178aca814f2c1410388fb003a01b4053872114fa13943a580b905aa519ca4288cd010a0f0c452843119f24c749ba40a780d201b4582820711f600749d389db290a01343d5880b06623d943b182811f822262004c6ef003e024c5d38b05002600740048207026213b427293a701362d344ed8acb009a0ecc05383ed1706335c976813f29e60db47ff950f163e0ffc59b9151086e34a410983dd01aa0a043418c5d0f421eac9a78bbc827f0ad400f8b05003a4e9c5a6809b174e081c50b8013106e02040eb82e3163e0bac1a68c73279a0a2414f8b37176a10dc2b68569027e0f8a1a6c01d042608bc1348baf2d6a44c47e1875685d74604a94915104265782053c01f160a00749d38b4d15960ecc049804d174e081c17080b7019a020403781d7014e0b8eab683b9045a5782053c625003e024c5b08acb0cba285c0098b1f0f92037c341904509f6029c49b86b485c3081ca798fff163e0e9c59b4131803e2c145d38009040e1bbc0498b61003a36fc5d781310e9620dc4ed94f32dc60baa098c01f0ace2c145d3800901722ee46df8baf003a024c5b086ef069a2ed47198025803a0fb430c4009803e2e9c58285670012009405cc0b905e500ce3fe803281730074066883710161d2c104806f006718242d940258012007c574809316c22e9c5828567003a135427684e5004a00cc05b80cb019a20dc30b80810d0a2b2c405806f1b1a080406a8045076a3d945d78f671bae045485b85e309f2069c62594f70e362ef476592b929dd00ce0048025003e2c145d3801d09ca026c27684d510d2024c57486ef16c2285c0098131159601141da8f671bae164c2db85f9136226cc4da894f01723ffca2d8b37169a0b8415a87ff128e3d9401981af175e2ef408989e5216d0b8650b801d20ea01bc5c18161252601844a88439058502e65d3801d09ca13b45748b61160a07cc10482010e7e2a8483a806f01420b8c5c181610172567c4a84131a5ba0072012c01f160a0074049802516c1002600f809316c22c1400e8009004b192c32e919b1595002600f8b05174e00741f084e5013613b426a856701262d845748bb9001200942e18a17002604c405b80cb019a20dc30b80810d0a2b2c0eb80d5008a0ed41708d8d05de375c3db84f9098a4e9406e8b8282632e9c582801d1b6a3ffca2d836d07462cdc5a683ff02620c6450c8f39163e10e483d89551596172c0228dd71e6a1d4c6ad43e1803e2e9c049856716c22ba45dc8009004a0afc00e8b050ac2004c17082f38c420072175c01d07da187a013c01f01262d8402283a30b862c1400e886f063214ec29c8d970982009c1db899f163e25447d1899685c3170c5dc8ae916c22e9c50b80b7019603343428acb1f3e035402283b5176a0bbc08a856928fe205c0bf8c5d133625545c189a10b96037c73b886f1e6900965d38b05003a07cc10089db159619740228aa110de0b82004c01f17722ba4377809316c22e9c5828567003a002401281f30402276c565865d008a2a8443882e18a7614e426a84f90c4229f404040258fc6024c00f8ba7003a0afc276801f160a2e9c00e80930fc60afc272809b09aa2ba45b08025256e4ffc624945b27ce2c7c05b80cd106e2b2c3428d8d0cba035406f87b717064e9427c8dd6804b007c5dc8ae9169a2e9c00e80930fc60afc27282e10e8e1edc3f1801f0026159c00e8025176a05745de8e9b1b7a0fb45c194bd166d00961d88599003e024c5b08ba7142e2c1400e87e70f820bac05b80cb01022b2c0de81d7008a370408a8025035e25e44a542eb8762007c50b8b0500263ffc1b68b3707fe04c417983e1027628da170c01f17722e9c50b8b050026007438f87230e3a20dc5da80a1175e3ffc1b6856d0ad62cdc1ff8131113e1a9a15fc74b1fe21d32004c01f01262e9c5828567003a0afc5da871f00120b843a590111f3d0b865d3871f160a007427682e10fea3594a6187b7166e05745de933d27fe2fd458f42e1960a2e9c00e84e5013613b42ac4009803e0afc5da8bb915d2024c5b08ba7142e2c142b3801d03e6082410089db1596197439f933d10ea21cc18a85e30b2616dc17084d509da13946eb92b700de020405084c502c246540048217163d0b8600e8621019a3e7c2d9806e857f007c5dc8ae90dde024c5d38a17160a004c00e856d0ad615a415f81f3041208044ed8acb0e7e1f1c43a888b05c2076c17586190c420fb405b80dd0d090bae27684e500de02840b08a46857f1eec00f8bb915d21bbc0498ba7160a004c00e82bf05d6192c32f866d07da1f1c99e887511164eec170871d085e1d2c58f834118910bae15f801f003a18645d38b05003a13b4272809b003a0bac2acc06f267a0f9e066945a85d72ee43e3933d10ea0a2495b83e6857f004c2b687bb0126007c5d38a17160a0074b5c82eb09da139439b806f01360ad416d82cf06da02dc065861701021a1456582bf03ae31cc58f821301ae1cfc497897700490bae3dd801f2d72004c2b4856d17722ba4377809316c22c1400e85610ab2))) (q (q (ReplayFast.packedGroup 6 0x269c5de403396c2011412483ad0e7e095473482bd127e0c7c4d485f31f79009e009801f00122e740538acb00b62c7c0498b610cae00941d690bd142e00cc18981b11e7e0cfc5748045004e2ebc1ef818f07c21cfc12a8e69057a290a0c7d3931f46060406d8681031d0f8610d8213170622c40228ba7142e0bac4a88bbd133e234473b881508b20e921efc5bf0b6e14e219fcba7160a007410383c3169a188427684e51ffe026c59b836d086e0ffc89d4027803e024c5b08009173a195c02d8b1f014e2b2c1d68249008a087c60f8d7107a2179c39f837d04aa06243608027090e292a189c033003e004c0048b9d014e2b2c02d8b1f01262d8432b8025075a42f45c18ba7160a19f434e85c10cfe1a9482988ad06262ebc19f8ae9043e41b46fb837c867f22b40268acb173a2d8410383c3169a372c72d80110f5614c43ac875504262054140830b21fa1252189cb83115a2d84582871d2a2a0c4c57483c31cb6123c8a84313970622b45658b1f04920f44175837d06f2035421a8649260e13e476942eb8e9e2e0c4568b9d0426086c1754033803e004c0048b9d014e2b2c02d8b1f01262d8432b8025075a42f45c1801d174e2c1433e8db503e6081c39f8ae90426087c10d8aa1175e22c401985c10d4a414c175c93f13523ef41d2884508b100ce00e8db5040e2ba45658b9d142e06c479f8033169a0bac18982df92c2252a019c01d1b6a188427684e500661d0495b8034814f007c02d8b1f174e2c1400e80cb014e0e8c1d5833f1b69029e0048013003e0f845c18b05003a032c5ce8ba70ace374c16f84f91b2e29f41e2809b014d0b7e00f809316c200245ce865700260f8402d8b1f174e433c5de82df07be5424455834c87c32c149b8801c87bf2c1400e867d26e245a216fc01f00122e74009805b163e024c5b08657219e2ef4582801d019619f45dc83a505be1a748b488ad24d2198c26a8f9285bf007c0048b9d0026016c58f809316c2195c01290cf142e2c1400e8d8505f63cfc34c81ad26e22e0c3268dd3072a16fc5098e750f7a28ba02dc025003e024c5b08009173a195c5d38b05002619f400e805b169a0b7c5dc82f3019641ec9b894f303e645a457483b1063218849aa824f2a121cec3a0881504260e26459877c85e72d345ce8acb1b963e6433f82fa85bf007c00980930012009402d8b4d16c22e7432b8ba7142e2c1400e82b515d20ec417988af069a4dc45658dcb008a045405b83891bae14ec2df85310b261a747d482eb03620b7c4ae8961129625447d182c28713007426a8620869b2d845ce86570cfa2e0c8b495091ba6211427c812085e7007c0498b6100122e7432b80250026016c5a6801d160a2e9c15a8ae9076219f45de905324721ddc94e89a711a22cdc21a85c312a2257417583bb0682007450f96b1155a5422175cb9d1596372c02281b101450ad63d5820f8772480202dcb05174e0d0400e83b71dfe04c402d8ea2826339949ff405b803a2e9c582883706822e745b0867d0b2204c41d2805b027f22bc454405b977200745d38b05106e121c1a083710cfa2ef402d820f00ce408a02dcb05003a032c56580b716c2195c50b8ae90d0a01147d98e77241e269c4d0818913be016a098c06d160a00740658acb174e20dc05b8341076e3bfc4058aad1de234845d781f315d225b445788b520a6487c5c140258012007c5d38b05003a23ec9d79407296e00941a083b706b23bfc4058131019620dc59e8cc51b1a1e741208201027e4f5a098c341003a0edc053ceff014d0096004801f01262e9c0128130827f01b47784131a96e501c582801d026204fc05340338066007209fcb83163e52dca0393af16c22c1400e806b00d2522c17984e50136516cac98743159643248358bae82630074098862100d60074272809b28b61cec9024131803a029e179803389da139495b806f01365b82012c01f163e0024a5b9407275e024c5b08ba7160a159c00e80cd106e202c69090c915d22ebc8378b83004a020453e84f920d9009645686e68013007c0498b61174e2c14009801d001223ec45d88bd014e2ba40198b1f004a13b42728131016e032c066861701022b2c037804505d62e0c15a9153256e04fa15ac8ad05690bae00f8acb194e2c7a15ac01d0e2a412c7e4413f960a2e9c1008bbd28ce0ccc40593fb1eca2ed46608bae82632c1400e84e5013613b458f8b6120ea2e0c098945b256e1d0439d93e7159641ac06f8baf06fa084c79388ab177a1acc1c44131803a41d427288fb160a454ca4289db07a25b94917871d11561e747508952817321140904025803e029c57488bd1176007c3778025163e024c5b08b05003a276c3108acb016e01146534033801222ec47d86ef003e024c5b08ba7160a00741a0803328ce52141db89cd06b2119c06a908b096a12ec95b81c309da39ec0128db3175d00ce00f8b05068200240538ae91176024c5d38567003a02e409883b71dfe01bc27680328263007c00488fb22a64b44426884b026102e6582834111f62d8400e806d00d208243ff907b27fe3d945659153175e011405c84d5027e5ad415a82eb113a543c30b905485d72d842f1853a85c711dc1ef42b5803a205444082b505c3197c7e442b596c21e4c5c1413f8ffe0d0400e88370e664b4424f950f1d5204c689b960a814f23ec00f8ba7160a) (ReplayFast.packedGroup 6 0x23ca015c917162251c431488ab2712444c0158d2309f2068c070828a8deb16dc3ed46f3868227c2372c4ed245511ce9d5953087cb11d4239800510961fac3728c2f0bae0f943ee46e58fd6228c3ed83e587ca231236bc0770fd620fc5f88647000a1cac67d8fd88d8f36ac4228c5724aa176c17146c18ff63f5c3ce820917a11ad622586c688d711ac13c46ab876a3daa22acabf16560eb4894844d08aa28ea34dce1b040e42d482c80f324ba1d242d8809b2916137c2729185098e0134b3b8287010633f419a96b9102a213ca338b1f166e2fd45de469184ce4dda2f6c5ed0de628d424946838d3e1cc2340c8a526e919fe03c89928cef031c1338c448ca70edc3048603249a492a287cef30c390916b87850e821b1ca4393855d0219090e12182451d220c14772464fa5ce3ea2274c7611b7e13a495b4623a3ae1bb2017c02f0b5a3e120dcc623037118d649f89b48c672544ad94623929a25d2309c33f010117e653888a88bcf068c03e40b5816a2ee22e1d4f3230d16de17e86aa8b3b077c120456d808a480a288c75f12a60fc433b44bd810e11d4b5644b18e4222b4a8a4345868a4672257c12d17350dbe0b98f1e850b4884a9940e9808a3a7c2b680e883bb352469c8ad6838b33c478c911b2c9a16dc20f85bf0b861fc45ff87f70ff2033496d8285097a23641e29371038a07749d3939f0c4204bc264826d0b3a3fa40cd895702bd0a1606687b1009a0dbc3108a7109e2131c264801b145a18741e180850cf257e425784b1050a144412344af82f63d1446b8ee9295619221b7c0cd11f6516c1b786210c3a229404d84af098e19e40bd864f11ae26422e1c7bf0b6d17061e28a9887173d641c5931a8b7f593488d8cf127920d0c78c87f117fe1fdc77f80cd010a128486d91f1231d16de2db911b19e216fc57d8f971b922be22dfccd50b6a2bf22dbd64d160d0e2e40f838a879303241e44083883e020c46545b58e3e1fc43a284ed0aa1166647d88c7296d165e3d78a3c87930f2469645938782569c1ce456f91f64a7c6cd456d92d225522b5c7a3108a02549854559adea491229dc8251335114e2298c7089f7205485444c58426205422c4385940a411a0bec8f302fa1f62137c3432159082e045808702ad00b638e87f104de00b41058fb918fa56d2137cf310fe209bcada8fb9155a30f2137c26f1e6223ec105853b160e2be457d86a3098909be3f88fa70e3a1b5c7528a21041600e4a00861309da5242105c20b0fe21c747dc826f00da01a420b82d7059a594c1c284e51de909be2ac8fb923923cc447d87f11f4e1c74137856b057e0e1427684fb2516365c5838af915ee332c577456b9f723cc447d87f10e82281459887db09f620545838af91d362bda137c7f10e3a3e244218a050fb63a9486c826e8ab33ee43f88f310e3a1e847c4874509da139499691a10faa187483a864b0e024cac5b7420b960a1fc47d38f310e3a24ac3ce8fd7107a0ce43ec8a051f5a4b1c105897a8a772c14576871d007214ea2a8c9831f7114ee582911b160e1fc429d93c915dd14ee88d8afb089a2fd44d3881515f245aca0045318e3a38fc3a344fb8e3e007483a865f02f218644bf92ed09da0b3477a420b8e3a0074465928b082e10642768aad0c321d143a5862127921e84105866d2419131662687f10e3a00748d084e50e8a1d2c3d08a0519661f6a1a3c70b0e1a0d1a261d59709da02120cad20d0c410446088811312a2059c0ca44c19f22377c30a87a3108e43d224fd105247500e63fd8038875f107c21540e9836a0ebc90180e90229123e34e86911e1510c67de83d712a9042e0858aca885f3b346f9434b86961b921f6d50b01f2461a1f0c2e311ca239c2f043dfa0e248d21bec1b3035a22121bdd50b07410dde36f90e885bf022c42580c085870b0c16f80a2867f0d149d8432983f2524a18fc34122950c4e1e3936e85e7020430e42d18e4a0b42175c2131c310b4642887e0857b022c0439754844755d45ff418fa0f233aa096ca0d1701029e04588a923ea5c32007c41f001d024e40095be80b7032c1e382071b6900ceb6996351fca1832013c4ed0259009632192e9205d007e16a92fe802701a415982d11889002600e801f160a2e9c0498b6100121e1c45c88bf0f361e543c78ae917722ebc10382b5155a3d946df8b1f1016018c27280cd169a026c8ff8fff06da013459b83ff086e1244185828104264542004c01f01262d845d38b050026007400480a7004e033441b803315d20094618880b00c60bcc5dc4025803e00cc5748027016e004c0048b9d014e2b2c02d8b1f01262d8432b8025075a42f45c1804d174e2c1433e8baf0446036c0c74223975e2b2c5ce837b06fa043c21a82131b9609346f78bb91e120c2c19488ad12b2395c86b418f803e016c58f80a715960eb40498b610446009c5d38a17160a159c00e80d7057a063c2e18754844739d411142bd803e016c58f80a71596035c013809316c200245ce8657174e285c58280130ace007403c89c3031e1d643aa837710c6269c2b684c31b9e20e20c7c4f9031d00ce01380b7003e024c5b08009173a195c02d8b1f014e2b2c1d68ba7142e2c140098567003a01148d283df022a036c06b81b500662ebc8368c1f09f21b040c7ca7d1466075c040403381b62e745b090bd174e1d3c01982eb06ee)) (q (ReplayFast.packedGroup 6 0x471a274c4e9171106ee0c081ba8a2b22ac48d8d69284a14549ba45199156246c3408d69284a145642c800489d31e5c3ca8add16aa123e1e184e888f72e4467f8b8888ab377c30a90750d9e491a21fc24d15b90d5684c845483270edc1a0924d0966073c0c98087188e0e5c459859c80bf01b402f86190b520d52113cc6705e506160e5866d2066363c95b8227030a013a1a7c3b313b62afa138c7ad040e1a4407989bc84db44dc49640af922622bc6f392d3015e23d442d9136837f22bc87b953105c506561a795ba82eb0074081c79f0e3a31fc08181750fe213ac6df8b0482eb040c14884eb1b7e1e7c38e89b900ca09b40ba879f0e3a092c33784eb020636fc4dc843f00ca3efc1488cf30a2a23a48eb81bf08f6065412e8e290bb20fe42b8972682eb05d408184eb1b7e0a443cf871d137210fc0328271115222ac459917308f609b67bc826c88f7040c3cf84eb19e614540df825d0efd05d608184eb1b7e0a44032817504e30314bb641758f3e1c7427581031b7e26e445488ab02ea09b60948b0482eb040c3cf871d18fe13ac21f80650522403467996b9032a3de40ba88c7037e24ac138826d096510fe08184eb1b7e1e7c21f42c79b064a3a0cac17900c9040e3cf871d09d633cc63f81950ff6040c3cf871d18fe065440584eb20223cf20f1d737055906563cf871d049619bc02584eb19e631fc0df819513f218847bc81e323f20b1c4599766858f1e7c38e8ff5049631fc0ca89f909d6188406687f1100a19bc02581bf201a33cc16380cd079e3de40f18a0502ea4cb47df83fb0a6a2c1ca14858b091e0c920cac79f0e3a13ac0ca847b202244c20dfd00d09d61e7c38e8c7f037e23a42e6963e88f71e7c2758cf304021c7463f96b90c425bac4748080832b1e7c38e824b0cde012c27589b919e631fc90c8f3d140a006c0f1847b2d72065223dc79f0e3a40342758c7f274611ec3bf8519216511ee42888a92c7e1dd42af443f8e3a31fc1c8c7fb16090c561c88d2a861f1e7c459871d0a3603ec07c84df2ea6134a15fc3c30d350abe3ef87db2a7e176467042918e4630e2129c6190c3a139c7bc806e82c31c74888805b255d042638c8617106e1d2a073c0e70cde19ac3308fa10f922c5c57684eb02120abc31088cb127a20dc2a340e781ce00ae58e802b163d02e640e899a80572c34050865f162219b40158b1b223e345c3f183ff0172242c0b08b0a817302e40b0ccff162d02e64898795156601dc589864b13ce2c2c9568e3325262c644558d7f017221cc2f785e30bd2283c0b081af20fa124c38b843502ff4a6489b40b99226279c40a8f9b11e223cc969869d086a2c243158ff705220f6a050cb0d00562c6c03b8b1313ce2c5405c80a1156619e445680e7163a1e542f9817f16164ab40da801105f61a6434b869d0d421a944428a0f0dad05fe58f91611632205c4c2803a81cf2c7c9af8aec814302e40158b1b0c96198c05040b9962a243458f8909161633c458e40a1820e3e8403b8b11162a2c345898d9d1ba651c427c84ff115602e456880a1163a21140908b1681433cfc4f387950be63f5417d817f01ce02943448b170ace4ccc53e80a081cf039c23d8967103a0b044a340b9961a01dc5898f3f1b3a2c5c4558b0d00ee2c4c6e984ff09f2042412980b91639094e586879b0492279c21f85f31faa0bec40e900b02fe290a084d487163d00ae325802b15a20424336866f0cc62c5415f8fa1161a01dc5898f3f163e59345858b1113ce374ca3884f91156213c392945d0ef61e1c3d28b1d1faa0e5460d87e3119629b43ed41098056192c5598253061e2c3433c831502111b5eb248494821322b415f8b1515a22c5c90281090dae2c742f98b1f2c9a346c58546f5a40a22b447c87db07de1f6c3ec962903da29d427280b10c911b5e4568077107e1eac7ee87e90c8e13944fe891922021b7c54a4109962e2b4434e8109163a20fc3d587e911f21f6c3a3968d07de25ea084c07716262c5c08485f30d4a1a844f38b0b255a06d400886990d2e2c7c50790511f710c3e0158ad1061e0c5638f8b16861f2c5c36b86dc857f2c544868b1f2c9a2c2a145c09b10bd094e58f911f0fe22c5a084d64d163d00ae3258249162e1c7c084883f0fd21f6c9cd85b7161a1e6c1278b1904a622b4588850305162acc33c8045122e14e401585e30d3a28e49be428b84a622b45888b17021220fc124871f0fd21f6c2db824f16324e6c5868077162619b43268b1484a72c5c084883f04921c7c3f487db0b6e093c58c939b161a094c588828b1f42487c58a428b922e4dd447886ff26f9094e084828b163d093e455845882132c5c36b807716262c5c58e8109161a1e5c38f82490c96093c336865f15662c441298b190f6e140c6ea874484a72c3458e871f049201dc4559389109e057458587db1b8216dc0f99369057e13b4918424f80ee2c4c58b8b1d02122c343cb871f0492192c58a85f3049e22b43318ab3008a3d9c29c84d509f21d1415f87b703e6213c9b482131bb1093e58a82491f4201dc5888b131ba651c427c88ab109e1bd49b441098f2e1c7c124864b13ce19bc275866b0cc22acc77e8b1516223e8448492931b3a374c0d880d90dae3e9c3a58b1903e6317c283889f049e094c1878315021217ac37d46d78fe22c7a145c8ad107e2444af88eeb0dae) (ReplayFast.packedGroup 6 0x15b632c856c87f71cac3e8814907f5167e41b82c68907120c56a448d8d36187218ec81d2c110c1e1a0839d23ba461a163c6210e3213b43a195b4856f3b941a18e3d0fd20d543ec8055192908961098a8483071bdc31485b90b3d00460088af881af1fa438f87db27361f647d6937c80731cb48f64007844a076c0038d1e8023004459585e51721004606b88cd03062e1c01c8b41121a2be400883a907620ecc5898add157e0d04654869d1e1622d407a92170c924bf41098b89126a13e45c5875d171900460c18b8715f2004432b865b16ce2d54a5d8abe8023004400e4263887a282c2468947056e0f6a008c26300722d040c18b87121a2be406b843d119a27fc5c491a31b7a32a42858f0b1fea4dc45aa8abf036a004424a85ed05ce266a131cb9100722d040c18b87121a2be406b843d119a00745c482c71ce636f46548f0b0de24dc42498495157e0ffc200840305ce17244ae898f0146060c5c38039168224347dc8ff5171a2d5475a831c81af035c5c84221906e1ceca2340db8cc2323a06bcaf91712183459580d7207a036c5b3814389da2d5a071c7230e3a228c13395a70776170a06dcb9315f22e243068b2b01ae40f42c883ff03062e1c01c8b41121a27fca508b130752029621b8d2907b60f742498491056e02940a140d79726369c5c780d7114a0d0404d80e3157e1c5456e820701b6043e13189f90965036e01c8b4103062e1c55f81b50cb62c4c21b83a9121a27fc69484952d56124c06a8a5901b60c5c20185eb0df61a747da40e390a62d9a06bcb9301ae2afc0718add00722d040878b13140209dc5c5410fa2962d9a06bcda7171e060c5c38039168224344ff865b076606d438a8add040e0db4ab68fb9016e2c4c5c683a7086e2ddc70c8d29022a043cb5584950426035c021830b060e0a043d087ad17162d541108a331b0d1c5601c8b4103062e1c0da865b121a27fc9518f33086a10dc4fb8b130df62aa445784fa8c1b2be42f2cb89082a16f45b345718f2e095a282c0cb286513a618c890d25463ccc1ff89f710f61f8c46544b38e4217921f2c83f12221fac6a283e511e64a2c20c88a3186e3b8a21fc83f122223cc47b889d11464eac2b8860c807300e457c42698a4222c43c28ef904d254321d7c5eb001a1bea1c5c8b10e4a08d4758924d236a4464a8580fb261e4cba163c183170e195c2cb8ff516a900e601c8b90807b10241a1836d06d20f0c106403980722e3420f8fb9171100e65c4838b172200f40c18b8716ee21b438a8b8f171600e45b3403d807a2e4201bc8ad123200dc7d4884d22b500de48c88ad22be00da01ec03d123e0b1a1c5c38b172100f65c88183170e2e3c484803d07163d6c59583431712386c5228add27ee2e2a1c5d1e117250b1e1d78b88807b2c4c1c58213058e13e4259803d171610fc3ac403d876e22d42918521047608f4980803d188d12ce16384f907162c4c5c784b3046a4e5c5c544b3858e0e2c5898b9103063f9c20f81df17120824960830f26224392163cb130a0a0b1a187c341076e22d44e48981096603ec0e742c7858e0e2c1098b13116a060c5c38b8b18162e3c18788ff17262e44929961f0b3a3f9a187cb130716084c1638c0b171e0edc0c1830f1a661d5c5c988151232298c59e8fa8861f03d44e489cd086a31a45c942c7858e2e2c21f8789171d0b1e3c3838b162622d46a5823509d208f456e8b8f0f362d545c482c7061e08cc4c0443f97161e4421f8b8887172c4c45a83b706b22e4c0c18b8711fe1d24926843506820e74469881507162e346348b8b0ebf148c931438b96260e2c5c78b91083e3ab21c5c8b5076e0d645c98183170e23fc3a4924d086a0d0491488691d6a234c46a8b8d0716148c3b74749876e0d041cc47318752036c694471591fe5a0236bc0d513391a060b989aa8bd3067425e450595f231345c4447b9222315a087c1a901b6043a1a7d3730c7d060e57c8b8916ce0d3c0c18b930a0a2e421aacc7d22fd0d3e23d834f1681060e1aa8b130e6222cc3a7847b16821a0438a83190dae2d543ca88691712240437791ab030633dc1a485e9126a42aa2f4c47b0dde2d0436b8b5512020d5434087950e2a0c64398874f2356060c2238b67155217a44aa85cb1e6a011455f89db15f1060e85288d50a1612540c1895112aa25cc2e58d668e631a0423d8b4112022e2c40f88d111a61a045c5881f0e2a1b5c5aa847b1682111c22286ef155217a43c9895a8e2b1b5c5aa86810f2a2d9c5c48355162611ec56e8af9041e53cc1dc87a1019a2e2c02c8cf723de572c5bb86c18cbe4bb2340cb8f16ce2e241aa8b130d022b7415a8af88d032e3c5c4824915f22e4423d8b41120249fc36091c919ee2e2c6348b8c86ab2e2457c868108f62d0422183a912022d9c3778b9113b63ad45c687f1127a0d52340cb8f0d022e42129d26504a51c36a9986f9230d15ae30589170ad51be605f808107a518be93282f28a073fdc28187550c5e208451546d7803a40345c4434f869e2be2367c3bb1902034486d469ba40e02fa344c34917d60dbe1b783fc8d0357f457c4307971e1e5c3ca878917122b745aa8b8b0e3a262a0d1c3070346177c00245a78c161ea444b4055854e0a8402a80050af245746a945718b5e169a29ac8af2595047622e811c88d3248c3018609000a4adc4498469065a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x469a0b4cfa921da23e2091c8ad0a2e144c171837a820b187431086610dd902ee7bc80bb0cf50156b12805480ef191c0be4055974e20fc03b871f0fd205a43ec8055122e04149ad812304f249142eb86d3085a45042348a28824720fc02a8917020a4dd43f488ed1471041602a89170e3e20fc3f487d902d201dc9be860322820414b46800508ea58ba082c055122e20fc3f4816926fa180c38f87d900ee18242c48e810b4e0914091855911ee1a7437f82990bca1eac03a8bd52a96553c68a8b6c80ab04141518169054e20fc3f4871f0fb2015423a80050b0617349be88e124f9015608282a304d605a441f87e900721c7c3ec805504c20dbc7ee874b0f521eac0279577192a0d7c2098365210a0adc339436f820a0f940b4883f0fd200e438f87d900aa01dc8a085a90bae4bbc4338b0486c31dcc5ce42a382d220fc3f480390e3e1f6402a807708c224649ad8c5104f255dc9ab426b803a09ac4528169107e1fa408280390e3e1f6402a83e504c24e6c06b867911c218641fb850f0b5245fa135c83f0fd2041438f826104d64e6c33c85e5220109ae08283e516e50416082826b04c2165c38f883f0fd21f640b4807705321ea43ce87ab1f5a0a8c4bd874b0b5251941b082791232438481693eb086a23c477e806f114a3bfc833807115710d8638f883f0fd21f6403b8169054625ec3a5914105321ea43d5879d020a09ac13080112a620d84457834c86c34abcaa58c090fae1934aa742a38e3e20fc3f487d900ee05a414c87a9020a098417f919705ea10fc81542998fd21c7c14c41058e3e20fc3f487d902d201dc08287a905331d1c9448fdc820b1c7c41f87e90fb205a47d6810511360bd44bd8746820b1c7c41f87e90fb23eb4135826102d21eac027829904f22464870842d08d640b49f5889d12f60aac251874b020a04d4a328617025d0a663d5883f0e3e1fa43ec8261048a3eb40b4937d12220074582944d20f6465c4bd426b84c21c7c41f87e90fb205a403b85d704164504b1341ef915a30a401c82a7000a3ea40f74261907e1c7c456816904c223e413583ef240909ae456883f04c223e4b4687e90e3e1f640b4897b0e8e1d2c7b187a90dea5192130c7e9107e1c7c4568647122200dc3ec816900ee3ea436f82a704d60bf48a0824f04c21ea47ee42619f5a226c3d58baf160a2f843da4245915604843ce824483df160c2ea82930c9105a63f493608247245c35d40f181e22e9a08fc349115e1f2c1c68c2881e311c41a488af00ee0044078811f21ce048c0b482a303ce44dc7d483a1173a2a9455d8b82824711c41a488af02460e840f78e552d5907be1a48471115e048c1d082130736047c3ba90e701e22ed403b81ef179a08f417e8ae9175e0fd43c8817309520564055826107d65182130c349115e2f345748471074208f45d787910426082c130826d89f21d62130c8af069211c41cd8b731aee37f41e982210c4107be457834908e2048c1cd811f0eea439c0788005226e176c2e881ef07ea05cc254826d0242202c13041ef823e439c89b80f1000a1744457834908e2048c3ba8e7d04ee0982091c471069201dc2e180f108e20d2403b808b0d120bf414c921d03de3a647478361024648821b0c4b1160907be03b847101161a2417e921d0532047c3ba90e7069222bc712836f08660d845f081ef0e4203e4105436f823e1dd403b808b21ce01ac0bc858d06dd048e091897f16e50dbe0f7820b01f218f453e8b7283df1c0430e8b72823f03c42388349023e07bc1b790bb2d590dbe03b8f1f00d205cc7148a8083df20542388349115e0e841098ce1109621643538bae823f03c42388349115e01dc0b481e7023e0e820b4c3f50d020ff208fc34900ee11c41b7921d01e20c04002884b0bbe27640b480ff077e048c08f85ed125905a603b88af02d224ec5824169925a35ac00e40f188e20d2445780770112021c25e81a103321a2407880fb21ce582c0b483f703c207bc00d836f243a38942889643227e17a499987a126060a0429296fd0a861d322f4c6e707a5144643e887f0e8d12f62388349115e0e8425e90e71ea206748dd44bd915e0d2423883a10426205425e8d81045a26745748695175d12f6457834908e20e6c1d080870112006c39085e9097a582c0a281910ed621143bc876917c60e34a6687451cfa0fd416d84a900de5afc49685af0b561c4c53e85108ed702241a4801b115e11c41d0808710c21dac120477b8fb601543ec426187360e84120908d1a06098444d892c8eef02ec675426d91e609b447c4775915e43e23b9cb830b2e36722acc9170ab20faa3b7c9170e2d1db65ce8dcb22450fce50e83f3109a00123b5c01d160a0ad45d34767908a4b423b1c69d00d23884a6581190fc62d3c5d88bbd15d62edc4e985f71775187e30f836906da132c0f28203052603e41e847619b2e0072062c2351166031438e92408ebb2ef45d48b070b7b10542de4719921e3cca38ac07700211436bb48b44811b026c7258513011a143237bc35d1be51bc670088568c7706cc31d469ba99202349d2410d914e0432284d0a5092a142c91c81b883c3078428446598b6e4d941fc460d8f9e40621fdc8a707f517b62ef85d30e2517965f386188b932bc45799355159d170eb568f1f00d205cc620436f83ce0dbc73141958e5a06522dcd17f1c91) (ReplayFast.packedGroup 6 0x9240a885390a6602c416088790b4217c4188802185f61bf435286a10d320082058cb0317ae010c57f81511b0e2c042ad871f102a02c453a87d882a31c540218af315fe2f5c18a8af11606193457b88ad09f214040a88f4f0ab602c20a8c5f30cae242c4f1887901b61a7431f41238c761bf206dc5f30df63cfc31d40b1822a1c540218af315fe193457b88ad102a3d3c38f85f501b61d2c0fd88a90162179457a40db8fb222b45f380da822b1c540218af315fe2f5c18a8af116061bbc32b864d15ee22b42f98acf0596172479284d5102a3d3c3f185330e3e13e45f387d901b716a43b488a880870c5437781a315e22c0c4858bd715fe278c38a87770086141c06d8acf0632045457b859700e209542b88dd31b3a08743a98aa91aaa0b140c181510d3206242f541158eee2f5c18a8af11606242c28380db00962b3c02186ef03462bfc6ad88ad0426087c57680f50246191206dc0430e2a152418a86ef03462bc402487ad156257b40da8115016e1de406d8af48ef31bbc57b80711ba6599437d45078eee010c18a8af10dde068c325850700922ac40da8115016e1de403286748eef1c5418a8af11606242c2a487770a0e1eb43bc864b0dde2bdc0388dd309f22bd42af866f0bc6346c558450797ae0c545788b0312161bbc0d1864b15fe278c38a8acf06321de457b80711ba6367462f850715ea19bc55881b52546282494981b101b21bec7e389f7113e47dc20247798cc22bd2165cacf062a2bc4581890b17ae380c55487e3102a3d3c38f87db059628147db892c8eef092c57a454989d62bd218acb05290e2bf2086c71d021903163d183410eea22cc1ce839924e60c540cf871d0e4e44cc0028d8b06d211b42a480c5100231aa3bac8b30e5208ec92040c5877235b4062854924b201bc408842701210c0e90b830313911dce0e387128c4f19b4313476b812e3a0a18dc2a70a6907d60fa831a8dcf1b9c42e46bb876e1aea2aad2ab0aa91a561f286948ed322b46e1408d8cc202320b0c7a102c10c860368320807300e43bd46c792221b1a18ac38306291d6e4528de48ba323bc2e840e38e42038a057c471015d151645885448cfb1b2c41944fd915a13f200cc67d0031005e33e80168dc719f44d541598cfa05620afc67d02bd163e33e858e8b1b19f42c645898cfa16220adc67d02b51a4e33e86e280231a4c008468f8d1e004237fd539002105560aa80108db71b6c00845818b0200420a3c147002105360a6801082a7054c008457b8af6004236cc6d900211b2636480108d8b1b1400846c38d8600422c2c58500211b5636a80108aef15dc00845878b0e00422bfc57f00211ade39388b1003614844a9430d861a1ada373c72918c51b7e434878a8d770d0484546698cd255c22aacd9b237105a645781688537155414d42698e4e09a2298c01b0a611aae04392a48d2b245c8bb468d9d4214a2345c08b1b411a2688b8bc88a83366c2a04681a90a4cf2046c197011911ce488847282c3083c0b0467387aa4d3a04ec7a30139193ea14868a8c23412c308464791664182313c91d1a3913de27b955e8bd30b8c93045e78cd64e32244c8b109110e3e3cd86aa862b0e3c18a43ed916a0fb201dc9090075115e45984568b27542c2c942cb915a191a06ec3bb2589014e16580528003000406e45df920a46aa2e8c16d229d17369bc8cc48b87025ca1f446388c63402071c09b01c502be93f80ae830b0f140c243c98cde0f22016c02d0039169e38e908e8b071e9c4e74559877229522a2c727265d150e48c86268a6b0d245f545258cc23832288c3b7188d143e38e8f40897b0ee4780427f84fe4072254c8ad1c09128e459904881e70ee4079403f8cd600fa1e0c7252ea10a8e1e082a2837f34340df4271878e09c2127c845049d11ae3fa8d64887f244c29a44338e4631ca1fec7291c110fbe4588ef887cb244468c437b8e3a30c21b7c8ab0c9d0d7e45792d6854703d41f2426da212179c15142338d1a00420d1caf107662ac40d1835f15e5068e0d18af706de0dea0d1caf107662ac457d8f0f178e0e8c07a919f15e60f9457f878f0466084c118826d102a068c88483492a162bbc3ad84f907de4b3421e8b0684db3c3c5e3823304622bcc45a8af107662ac413691092a160ff45838f0711f10ff65e38f0f15e20ecc5588af3074603d413f83e515fe08cc136910906922bbc11882130f1e10f469983ef160229d4774426d9e1e2f1c10983a315e20ecc55880f507ca2bfc3c7843504da0fbe7878bc7046203d445a864926ba494458389a7002108ce1d18bc71e1e2bc41d98ab101ea2bcc45a890d05460e5c1a4950b03460fbc32482330d3a3d5423b933087df2f1ca858349114e2bcc1d18f0f15e20ecc55880f504fe0f9457f878f09f2147453a82e3160e34fc5808f5d1dd1068e1d18bc71e1e2bc41d98ab101ea0f9457f878f116a20540d18c910c910f9645a82351e6e0e5c453950b0a424cbc0d1864886f72bec32b8af1121a1894038921f15fe3c3c5e383a30c5218ac27c80d5072e3cdc1a4950b21063d5442c934a86df3c3c5e38213046a2bfc1b78af30f1e34d21b7caf107662ac41afd27b003906fe48889d9037d0ade32485cf0a8a149a151c8b501ea0f041ce4299978a4f7213cc7210e4603e2135c293182509860668104848b0a4c3bb417d8e4a)) (q (ReplayFast.packedGroup 6 0x37443085dd0ba617640b4911f16d6481431f95b5119616cc1ff84e10c2e1cbc194854081bb3ea406e81699e922daa06ecfa9115e23e4171843f0fc600c4686834101ba0ee4465903d084e44fc0f39205237a1ec40268a4f25e212f43108169098e1cba0f3cfa9115e23e4171834103ce171419441e79f5222a439784cf09a212a42f085fb0cf5037645788f905c6343421f8435168a1c5406e91bd003903765ac8e67178a1f8c225802301ba428c5d08021172903765648b9b1a9e4aca018cfa9115e0d0438a84fd01ba3b247e9922701f233ac018864903360b8c23888e50baa056c0348cce81bb379c27e8fa91a1a22bc1a0871501ba215442b88e522060fc407d839b0772167412086cf00361cb40f387df0b1201ac0ea80170de103766f38fa9115e23e417190e706823f4c454872b01f219246c985170baa19ec1ef8ccf01ba1574189418983122e9a162c6610c3901d62cb89bb13b601d20bbc85902ee04820f6c9172489068e5128ae70f362d7a0bbc5db0b9e4c1c0d140778fc6011c0bb807708ce0b8c23b8471058a07b46268ba485970b8c42c88af06de148c931864883db011c0bb8077115e0b8c42c93410e2a07b42c192fd02da2d6406a8b950cae36743af8b7a83db011c0bb807708ce22bc1718859268210d40f68b4515c22e549518ac308fa0ffc18f8b6a858b1b1c4888473198e0cda03bc17700ee095648980b080ef05dc23d87e3008e01dc47d8c551b3501de02388af067e01da10ed2a903e101de0bb87e3008e01dc0f68b6b12ca0d040bf8597260611ec457871511521c9c086850f120e0e8c5d28b7b172a27b4011869f1b3a03546758139043a413c5728b49158e15547e391d509d206c4202421d93da1f9c3f28687168a2b0c57085410d3213a420241ed989a011a0d1c37b0f3a5ad416f410d8e521c9c1a083bb2b4e3cdc086417782ee1c745d3417f915e0dbc82688f924260e340024177a942011a070c73f159501de02387252941011e582804381c2010c03b8727008e2bec4558913087e4b4c6ed40e182a22b3c18a80e11606011c57d804311562bc442d9137160a244c47a843512d6231a0a8c077008605dc26684c702a2213c5808afd102a002462d8d9482ef05dc0a8804300ee1c9c45583150f02084c11a8bc715da010c42c804715f60c545788e1915de3f6c0bf80b082ef05dc0214151808e2bec0a8817f92262c120a8c04302a205de3d08afc82a3011c57d804311564b4c03b87271272376a070c04300ee1c9c0238afb11560c5457883eb122e2bbc0708767219a2f1c1758aec81c3010c42280770e4e006c4558afd0f3a4a9c09040db808601dc393804715f622ac18a8af112162c0c58283eb07ca376a03bc0431156011c57d807716060fac18a80e101b615aa070c04715f601dc5818917008622ac422831501c22bf43ce81211d021a32070c0431156011c57d807716060fac18a80db8d2a2c1203bc077160902c645580b080ef2bf4021817500ed02c60bf88f480ef010c4558afd00ee1e8438e80b12a1608d45228f2681630c5402188ab008e2bec4348afd00ee1e84489871d250e231c71188c313f22bc40bb8aef178e2bb40708e190882084c7934077808e2bec03b87e3016101de18a8af1159e0c643cb8f0f008e2bec02188ab12162c1448988c707fe35fa023c043008e2bcc00e810315f9011e18a86ef03462bc448680431156278c38a865700ee2c0402387e300122c1457e87fb16064db47928acf0f8a205440d816d26ce036c57682130d3a43f41bc41238cae24342f98fed02a1011e0238b031a862c12023c0771602195c18a86ef03462bc448680430e9e278c38a87950be6048c79f82fb1fda06b40da81510fce02e44a380611036250c4d19355008e39da0a8c393103600ea091c657121a1e542f989e30d4a1a8434f815126da3c942dd831d128225541eb81151f32048c02385690b4a14e426b84d8822b1a5c08a41518d421a9432b890d0f2a2c142f989e3017205446a7849681731f9c3f281b306fa251c05c4077862a1bbc57880430e9e1c5446687bb00aa2c0c03b892d03da1a7435286a109de396412a87e300861c94427821d240909569b6803b062228ba10ec7db1196504453641ed862a1bbc02a8077125a2bc40d18b030086213c39287bb0e9e278c17d81b515ea2ac40df8af71fde481433182230c321f6c5f381ed017d06fe32b890d0f2a0bec0d685f31fda1c5479f88cd1ba613fc1ca8a13145e0bc443540778cae0c54578890d0dde015458187950086213c39288ab13c61c54b0b8d2315ee01c403b8fd51ba63cfc3f183948247243432b85f302464db2021c04315f90626488861b037d010e0c4804283df20ac2b94189ac5a2c12021cb0500862bec5818aff03122c040f787e300123b620f7d11f15f506263f8911e83071d143a587ad140902c688f8b0480870c545788b0312162f5c57f89e30e2a1bbc0218af30cae17cc3268af70162008440a8f4f0ab6060c34e86fb036a2bd43318ab083071c7c3ed87d9115a1bd447c867b28ca07bcb1440218be6195c4858aa910e621e418880210a02036c3528955128a054431d81b50b42571a0a8c6fd0b46045634c8a0e804317cc485887906220b0455486570a7214cc2d085f1004102c65eb831515e22c0c485804315e6195c2f98715022a) (ReplayFast.packedGroup 6 0x1d8441883a9162d0e4e4ed94bb125632fc46185b12b8906360c691be835f06bc507435786463efc008868f0b524d1a191c61d0c421c042d4823284f7157c2769400845708ac5e28ba517462e848518d871dae13e445686cd22ce2daa115c715172a2d645d28ba11cce2f1401190a3004107de5e280230ec22e945ca8ba1214600845ac411b80360d5cb4d4049915a198481f808d015a40f4101836d009200c2056c80d070101263668377207e183c48a88ad00921ecc6ba8525008e020481e8c88809340fc33088ad009202b481e8203011a14942898e1d04f60d9a018d03f12260ddc488860f0cc222b46ef86430c7e144ca998031009207dca5d903d2ada4924b218a888063377c4888661115a190c31f85132a6640fc48a80471c9640f40fe9281006200245fd404980d222b41c980ad0c8640bca99804918ca046c0fb822b064609f21c9c51321be012470e40ad91c63ea445683231a760e4c14b80ac872722b47d488e711c6278469d80ad815a35021c0c06f0c3a05e4465426bae4e52620b8c51b0cca22c442487a30c160fbc1c08a8d0ac609ac02541479e923df43828d76814f509c4d384ef014e260c207842311aa234c02b869d04661a3c2d4857f1f0e186431094cf072616d2053d42711aa269c46594270d3a1aa4119868f028e16ac11c84a70b6a16ec4fc81710c424fe42648a711c16530439e88b10ba2468405345bb8d1e08cc277942708fe400461d86190c42198c0cd8fbf231e3e1c1c993f88b6b12bc75a8b7e847346447dc81710795051e465868f0466509c2da91911f721fe42c285870f9a051c0b886db0052001431081050a7e154ca0982390efd16d6a1393f90206377c9e344efa84e23344958c970943230c46382db04661a3c61b9402833710d4a1388cd0942235434e82330d1e066c98a86210c3a16a4800867913063ee446593f91c1629c439e86471fd112869e4811d08ba32dc25084ef0cf2187403d85b91f7e1a3c2eb801089df0f5c119868f0aee16040a685b909de27e49068104845f1614119401f819a0dec3d08dbf09da13940378081045e007a2d2c09b254202022d1c8a70e5a1cac85c45a18afe1f7a2b9c2070dc2130a2b8ca9d06d114460088233033a37b201cc03917f110262048511222a04740028153192915a60a685691dba05522b4c5870e561f622afc71d1b6d0dce3338372832b07ec11781948aab554c00286c9046514ee413853a8a231c94428851087231a74119415182a22bf21b9c0971ca105461b98f0d02a22c1c1c887ab0f423e5a1c8caf506e63c340a88bc707223e542da8b0487230e447868373102a2f1c19a8899123e2c121b9c8bf15ea3c345768151160e0e444e58bc715fa22f458288d111a61554038837313ba198c3d090808aab2484461439187222bf22a7cf5b15dd0f2642d88ee8723011c1c8854f0fc62c0c1e48af3160a1fc47ca803a879315544e58bc71e1a0f2457a455593f22c122a7cbc715f633fc58245498e3a333229ecfb9046615fc4c1453380de053434745318b0a14b636282328a4f4bb4064907483eb1abc35688cf10f20b048ba867f03e9145e2bf82328253108c09445118b0a1f62032c14d0021010e288806509d61eb45ec81031fea40340218291a852145a032c511052201943908f7913f2230c47d859f02063fd480680430a2f2bfc5808b0715ee5a0457d4511960a1eb42758b5717b1141e04b8527019e00146f5864082db05b4b9390c68867020466b8433052e4bb2047c71d189a023a280c8b526b25b441cd44fd922e0224045860310961dbc44e8897039a1eac034833689df055434744d9915e23d4968884b05c5045e6c1910b0946001430181171135135e1dd96b089ab1c9c6be44578e3a1e7422b44cd916a459a182c32d060a2272180c32d06022272255c6c50e25097e0a6825f02a9129e2668fde88f71eac23d44a5aa161c3222fceb70c410e1659396b5257505fe165817e82ef0dec38e88ab0f3a3d9412788450e8a08049b2823f024205dcb9c889b0a7a3cea15ec8b112a65c4407d8510829f22cc11a84a68027040c556879d0952004c9488f65029e117c22e8d8313d23f849708e2b094a225a0a7c79d095248947b28e710952489438e838507ee05246c64013a5223d943ce871d08b622cc15e853103c20fe40a781491b065d5403781210b9e004a254c72109ca1d1223ec71d0f423a4a23dc2071a4208843a6447782aa33aa239c0cb240a0884934447189660202225c2b500960edc39088370e6a465430e84ab0cf2157c2ee852c81d7313445a80eb07d911063039304880b0edc77f813109da188430c8837273654ac33c43eb9f7e188430e84eb09ca19e40aa87231bf90f8e86592c303c10f7e04381e100a50f5e36c86d500090e560ce815a8727198c45886491f7e1484309438d84665404008437d9ebe382c90a868e863b3d7c2d4900129821a3cada854f02e63842175c7290e4e02fa16fc66f19350906b5681e784161a3a0c4c349082a452a0b4c415068647a206ec3db07c628d409e899a806306243f188af008e00c423b83031e462e9c88f80dd102a0c141808749231e2e945ca8b45140e2b0c5978ae125462aa44fb871881bb1f8c5d3911f115e11dc79188f3122a0c0c3f188cb07fe1502018c18900ee011c5d38fa90fc622bc1a08d0d0062))) (q (q (ReplayFast.packedGroup 6 0xd0c2829371240a22b4026833b14e21ec4310824703d60f449408c89145907ae0f5836303f22922123c7150116021c9618a6502b21cba0f5cbd3050207ac12345058686024c1638d170a4a14140b496f68a4b271496f443f8d4604621bbcb2d1f1636f217ccb2f19523dcc46842cf8b5a184214cc3770a49024e14c8341118e232c16788b50bf2024a167c8cb118e0a6418f82cf25be10fc49542cf919626645d482992bfa0b3c17c852596922cfc8868b4a85f30a6416795fd05f20dde1bb8b7f1702405459443778d66320c65494e1221a2cd217cc8cb133257f478887e306820ddc17c86ed0c42020427894cf1d362dfc5c08b7d0bee2b6a278c8b3067d13462d5858e85f3006c82d8159010e39f402942cf91962664afe8f110fc6231c1a082cf05f21bb43109347071a020434785ab238602242c542f985f208cc008819d24110be62b384d1115222cca6793f90f8a5382167c8cb133257f478888c706ee1ee416786ed0c424d1c0408233187640948c78d4b28090b3e46589992bfa3c44463801b20b60be429a8d47059e08cc380802885f31604296429985f20a643b08019119657f44cc8f1113b62ea421594310d3a134c1198c3b09e234f42928547a6262cd2278c42b0686404c27885259d6a59a2278cac914a22c72269c6b3286110ae5bf8b11236e2e021f7c9a719062de21c8cb21159a3d845c242f983422ea414c81a11196231c49589d3019a4b7c43e8887100632fc17c9001172a10ac269839102310a661f784f117524dc4278865f0c32127c02688cb00f61bb405684c705b20b5474488a511624a043d8828104260a62278d075019a4a5226dcb951a7a269a269cd3d134e3e3471b43ef8342231c465892b0126274c400888710fa400427883ef172a2ea42158d3d0232269c1c8442b80ca1a8c3b241a18856068449540938c421864066865f0125132691386208917032c245442f868222d42179074897b232c8c886ed2021050e81e8415100a13b40a185470c410dde68b8341077216d4ab681f906d21694abc83df02b2157a018c341207e0ddc9028661101a0b8c30e862f059e0b5401881eb11c60c247d444818036026c8c880cd18650fee2bf838c86bf197c30c822720021cb476687d911622194a9f81cd0bd909864568261011a3b220a4c8d71d2e31b2039c415068624f403991910ff21fdc2dc81d3019a0f440bd8fff03f20fec0a480290c42481477643298cc20ca430a420d8c420cec2d886ed098e01bc5df925882d322ac9b880cb26be0d0c0b48505064247443dc912b04190cee53889070c41012646388ad0cc218bc02483d119110126456935f0cc218bc19f80488653241c30f42f98196466c31086ed0036131c67e88a51df60834a1b42c7858e167c2de80cd13f256d446584ed0a8d06863fd95b5058e167c465806b00da0d947784157915e0e6c9109643034223e200cc4c902ae00641a0813f0b3e176a141c34103f20be2118c8b506820e6c79180fb000a47940eac2270102185c31c8c8c83132b044d28acc821301ac1a082308033055c2cc8189003240fc02684c9116a0e8c35a806b068216ec454859f0b9e0424400929f03aa08c6194862109c203e40618ceb28ee056a116c84124d5075645a834106ca0be4240808109a216cc4478895149d04262cc83a30992055c35a8189003222d41a088a90b3e16ec81f81091256230c92f8365120e08c20c4c599021201ac20a893d118e024e4e9892a80330e8c26481570d6a0d040848599031209f4273861900d60754036835f097a10d414183972692344c11680810032024c269892b0676152c2a68a4f118d0066035857b0aea006434981a500090a0e03580d51f0e0a0c1c6857709b61a3a25ec4bd076620a446a8b4e897b2b04566805715790a0e520828307660d2e55a8abd19962b32141c8290a4909f60268679197e089c03d84ed045a07e41a584bd04fa22cc3d88891118506262e992de82af1664084806b09920d041d1907b0196062418f9371050607e431085a909c2569c6758f21025e09742c98397115e51dc831815b02ae08ca141c10926e213240c4835f05064d7c2ec876107622b7c56d8c0715a517665a783b115d5122e273848a8507166437284c920f60d0406583a3144607949b8813f072504264ed86b50bba1664035806d0746132435a85e7009a1794afe834121d608c4402810925d908c602687b10bb20a0c118913e8bcb13241a083a3063e0d9c35a85dd840e176e5a283b3158516662648341074640f418f836906ce033403782030d6910fe06689d286bf23ec2cc903d06be3c54310435f8ade166481e842711f613241a083a30196176c98688af223e10fc2d7905520fa1c5c36886d3226e33841af45dbabfa15ba2ccc4c906820e8c1b480cd0b3223ec4648d1713a64c322ecc04d0f620a1a2ebc8c7186e10541c645d386d21884273903c869708b41a545cf899222d41a083a326e201342dd8415207a173c31083292002138407c8233073a08c41eb45cf86823adc1c682f90b9315ec04045bb89920d0445a88a907460da42d288c71196033426589d31f0516d6212959a85f308b417c91e4890322d41a0861709c2089c061822d05f30e7413e819f05f212022afc0cd082a572c49e88c70b4a01bc2d584e1268e08ca292c62b167d0c4e21283128993) (ReplayFast.packedGroup 6 0x2e7a076c9a71729006e050801b22de24ac018903d082a34f41ff857f0466004434e819d027208b414483d911aa0792050c031084e10942f380310036024c8e4903d0fee050c2c88427082a006405090751d6e0d6c1af40a19a7a26ec2a3802301ba320c02c80a10e4a2df206ec391169d0286469850b190620544138b3f1652305414480dc812740f420a857f071a01ca00dc031082a34f481e83ff0032006c049903f14a6079476a805710523eac55e4093803600c420a8d3d02860ffc04981490312269c9598b4e812700640188415207a050c00d80a11a7a057c400839f0b22109c21283ff02fa03b445881970562024c310831d0612138428882330dfe4ef41eb8d8306563032076ce67004634f407681a103cb2d3c9598acc8343234ca2883e90922124c0d98262832f22c419f40a18cf202840bec20d0c39057e00a815f09dd006eafe801a82d3109c21285e6803700c420a8d3d0286006c9fc8ba881cf4fe4a39401b8062006c83a88b101270d6c0b4401b806240f40a184151a7a0ffc00c822b00e608341c685d71d6e0d6c483801b0e0215ecab2868f01020de498a8213010e0872039c62106463c5200dd03d082a3adc106838d0bae1c042bd868f01024c5400d8087255100c604994bb0062232c8c88fb90fd603340be8d1700e60d041b68369077227b48f88a81140e2b0c5a28b95174a2b842748b2e80e705f468b80312322232c7dc8093003201cc24082610c5e039c5618b7b192630820bec0312322033446587eb22de024c155892a80935cb41684031812605f49af82c70062065c065848b11960c84406403182fa0b1c024803106820da41dc836d119628b40f294a0823f47cc5ca4049806205f4163935f0126232c31084e709ba203404d811e806305f4163935f0126231c46581a1006201220d0c17d11961f8c163935f0342096c1408b45174a2b84851970517410a06465825b0682231c9af83b90b6a1694a50880d2cf2133c0ab85af07c1096e48394a0834305f468b82c7138905f60be94bb012505f60be8093058a06820efce9b11a21a8c5bc41a1812605f415581df050206844658e1527c6200c12d834106da0da41dc8a2d23a207941c48b951752046ca0b425b8c3a188426e853f01360db41b483d103f2096c3bf88b71a810a06155828083bf024c0be82ab0342231c46582590c3a1884495888710fa137429f809b06da0c240a686db03be1dfc9ce8ba8861300447af868e855719ac30e42038d462e520bec17d019a09620fec43f1db62e620bec0cd012605f481f806f0cc2127c7f9862f09ba07f404d83670dce080c02982ab116a32b4acd9285000a08dc14b81f10652232c16a830907061d8c32142ab893e024c8068ba908aa5552029c29d1d8e014c37142039fe640fc03786610d8608341018ec70466235c5088e0a82fb03340be825984b20a0208cc11907de55f441442819256231a139c4d308562cfa12cc9d31195091e053801482fb024c335817d041a4034afe822b85322ea200dc01b0136241c242420d871a0df430c417d812619ac317801b013603340be85e704070a7476380530a6a46bc37185ff095505f649e899924fe024c335862f019a179c00d809b00da07f414e8ec700a6409c371808b0b1651f46fd823282b70e540ad8649011205f20fbc22b168907ae23a815883bb0fbc5d441d391aa2e7a0b4c9071151047e1b681fd023d03b65cf8b431f1a03b458a415f802a50c43518f8b0e722c5208fc11f06d9052626d8b9e823f080c9de411b8d3e1a8c5c240a19a7a0fbc0c48b9f164242f45c24093812646447dc80cd0142345c08f84bd25be046c39583412409047e0508d1726e232fc0498fb90142345c9b88715023e2e545ac8b7b0c9a2e8208fcfb911961bb4263900102d2271a08dcd170e2a46440668fb9097a01cc96f86210e56131c9028149259a021c0e9815f02f502860498fb911961fac8c880cd00d645bc49580a106820db41b483b9145a006c91f40a181263ee4465916f0fd624ac4ed9191019a41d4034806b09021874310923f0e1e1c045389001098e05ec119811b2a2a028445b411b82be021c15582592ec502861a185b91ffe4ef412d82730c1a1dfa049c01901264d7c1638d1711963c440508341063e046c9028b9514e2188408f8505016e1f8c41d831f1cce0d040bf8b95240a189445783710e2a1a7435286a103d608340ee84f90c9207dc6448a2d06cd08365ae8b492eee2eca0eec1dd1696361c5a341dd841a07746c390731e4a2b8a106cac916be2cd40748ae683ef399c45780d5070623e440a81dd169638b456441eb816e0c7c1dc85a5099e1924561850d2b55047e0bf871506ea2a04123811f0dc639f208dc341027e29c465f40a18126232c9af82c71e22231c68b871500320a041899371115a399c08d86ed165e131c74480a10c2e07dc10688e30c920354694876082371f8c41d93710c420cec3d88b950a4a1a7408d965b2146077208dc04d115a07ac902809b06ba046a0f5c04d03d6022c04391a7248e1922292cb950a0b2d645d2850d05f50cee4568715067e020426a85ab0b1a513c82643138502024c465935f058e345c38a8525019632fc5e587e314e216c43768b9516f6203400d84c70d3e0c8418988a50f72254c9da954b2cb63c946b9428181260b1c9af8f111196)) (q (ReplayFast.packedGroup 6 0x5a846e8895f0e4a05048e587d880af04f464180930a1604ec59f40258032003400d805720ea197c30c84ed01724a2c69e80248173006400d8057001a41d47df80b91a7a003400c805720ea00960128b06801300245808f950f89009632f93f9286219f4458869d004902e632f861909da25fc1a8922500822914961850680af00341398b06805711fc3114019801a006401580571f721c7c3f8800b01ba3b5471b869d102a1a3c3ed8173059a10a202bc00d0032015c00580dd1daa1a743478233014b3efc1e540578056003400c88c72322015c06e8ed50d3a1a3c11c823280af01940a69001268e1a3a015c00d003200ac02b407382f205cc184862080af006c006804d079a231c4658357100e00c47df80290c421c04272873d0e8608cc2c5808b17a60a1c1bf40318d1e0c249a3402b801634f406e85471d6a2c02005d28b06ae30dc0058ffb0021006e0068afc803341d43618fbf0d1d0036163800d00324d7c3b0890b174900660068e6f0add00360188425084e050c00d80cb26e200ac4ed800d068241ec1dd801901aa2dec08f8714803322bc1cd839d08f247440e8825d025d003600c8031207a050c00d848b00564d7c41d937113b61c540838591082a015c4f78b23167e2cec5a58b4310522c2c6e985f31f9a0bec0c084ff036e003473a82c080af0064018903d0286006c245802b26be20ec9b889db179610541ff80570f76029461a813900e62c4421b8b2880e71c5434f8073086e279c586864d037d0296018814300364dc45bd801900620ffc81e81430036122c015935f13b6124c248841500ae1c542c88b95036606b46e980a506220c5cb6e84ff16b1029627c974d044a4e82039c7150d3e27ac59a8b09164a140c0df405799264dc45bd848b1076124c38a8591172a1a7c6e981ad140e2d645d28ba309fe02e4091402b806240f400d93710916050c212841500e62d3c59f8b3b00562d0c41480571daa46a421a834120f60eec5a388b32606474a039c031207a006c9b8848b0196050c212841507fe0064015807320f60eec06c916f0fee24ac05280ff086a03b408d811901aa47cc08a41199a260f2cb3640ff97960fbc2498b63170a2e7c0d3864d1b3a2ec406a8d6d1ded0366018903d0286006c245937100562f2c03983bb0682105406c81dd086a03b408d80ff022b2e146548b2881ff046c6ce80d5073622cc21f8bb11a2a2d8a076cb9f087a2cb206cc01b00e60eec83d802b006240f49b8848b0196050c2138415072605243108801063a0c241198f211f0e082c710812f072e09740274073806240f400d93710056050c21284151a7a01cc8b7892b03ba02963fb857f04660044105819d10824afa039c031082a34f400d93710056050c0ee8031207a006c9b8802b0196050c2c8841507fe00641c981490c42200418e82330d3a34f40e98ed514362c840528b388057276c00dc031207a050c00c801b068201cc38a935f005640fc0ad817f03ed00ae3b08031003601cc4578341207a03b4273802b1d921322015c031003601cc06c8143172a143400c8031207a050c039871526be006c06c80ed148200ac5ca8023086a14bc45783410b220ffc24b80ff14ba04fc1dc858323ca055c39740ff85ca063434f86831c4e1bec08a8632805700c41ff814300e6006c06c8019005503b6018801b00e603649af903d02860ffc2a083b904f903664578341207a109c489911f0b6216bc170905520fa1c5c36886d30bd2488407f95330c4101ce3b08073006240f406c903f028610545d48b9516f6301c59740d98062050c5a280310036036408c815b003201cc7338143004610541ff80ed031200c40a18ba8831310d40fe86bf29c210f49818b2d156a1a24186848282b722d41a08427082a3f4c7649227115203e40ad8cea81db124c0768188823300c40a18b450062105481e80d90032050c0398e670c4a16441ff84f500461244249811903134cdc566411991aa234c28590ef05ce256c0da81b304c62ad206cc0731cce006c018903d0b2210541ff80190cf2089c0eb814902321eec06c8b3b169e2adc5a18b23167e20a41f7844f23e632147fb800081b3399c0c4834b0352077c21e80d90b8e3734594411983422d3c5a18b3f07de04648f984350dad06860eb8e6703120d2c0d081a996722d8c5c28b9f08721a7c6e991f31fee13fc00041a1886a077c08c843d119e26746ac8b2883130d2c1f79337092505260be83fb0c3901ce0188427084a179cafe8031028610540a484f500e503662238445087a266c594895f21f603640a04169977610f459a415fa76a51cc21e8882829300c481e81430036109c20a865f085e186465685ad039a2ea4389869d05f101ce018903d003616441ff80191376008c0398093027a039c09d8b4f19062cfa09dc4910276124a09ecabd19062b3209dc1a9035d039e6508b63170a028627f86b10c51024e5dd8c83170101ce81e841500e6024c1c6857b010213c4073401b803600c40a1841500320ffc64980a08273155c59a40a18ec200ae5ca850d0925006e00d935f0e2a00c481e81430b22109c20a83ff0032244c88f916f0fc616bc0b491d920aa00ac32f8a070a8e028421a843704aa4ed2050c3db07ba599c146828f027a04ec51b893112a2206c3e2401b814200c420a8d3d02860ffc00d84db03ca) (ReplayFast.packedGroup 6 0x9e4321401b91620d3a005c00b003900560a69294801b1714068905a8017002c00680db00362704005c00d008e1d84006800b160e2bec0128aef253a0094005801b002a00343fd807311960ffc02b84eb08be0aea02bcb0715de10f457d92b315623d5434e80710d1e08cc3318fef262a066453a8640804b002c00d8015001a1fec57d8b0700e60094351805715e64e6c38f913911a1015e58386a315fe433c468864d15da44e457b871f1bf90096005801b002a00343fd807315fe2c1c02b9139160202bc579939b004a229cb65805e815f2c1c3c78db10eaa234c4688af709f23f1434e93171bf901ce00d80150ff62ab4006800b160e2bec9468aef087a269c3ce87fb09523f5c556871d0206232c75d82d700e605cc1c0934d107a1a3c3188a790efd0056005801b002a24ac7989287015e10f41238376815f2cb45998b351032371c468869d094102b62ea8588814b22ac0bf836f0596542c47c852125aa1922049c6992125009602b8661001a024c0128ff2812719bc16f861d2516032412c405f80ae003402f928b0832139c16f86211f7e4834120405f84b205341fb4057abe224ac3f588cb00624a2a029d6792791010607f868f0466198c05240318afe0044011c56902a6210200cc6791f7e0c2430c4017829a0c2495e400b801a005c00583e51a2e02bc720911f1bce388c037880d02f2188427287372a1604fa005c023002e002c83a88b50cbe32b430c801917ca0d4c07a84c7000a542c05f823713e60bfc018900d0a4e4b640ff81f08063005c00588b5003203d432f861917ca131ca858cad06a6001483a80bf046e27cc2368f4704da00340208031160d010665e87b905d65ca200cc00b20ea197c30c8017195a22d40068fbf24160064806897f09da0b3ca858713126a1a7404b86cb0082014c7bb8b0680a722d438e823d02da0f4c1ce83990c7a09aa020c46d06a100660059075002e197c656920b001a186445a801900824a1412884dd000a015c34e88b5160e00c481780f900d2014c7bb4057ae6218fa029c51b07fa1ca41088d4c8063185401886428083003400b800b20ea197c656920b0032186445a82cf0e261a7404b800d160e0be446888152ec63ddc17e89f10a8a542a00cd0751f7e197c30c8cad116a0d2400c8dfd059e132c6d6871300d6025c906902f25f611b4664922d0e5d002e006801700160064335861909ba18741288b070082032405f85e700a627c48c88bff0e5a0a7c75b82af03e1014e005866b002e003400c80cf160d0106006801700820a644f880dd15ed010630e800d1f7e005c02b868f13e200c634e8f76803319ac30c84dd09ce187480682512516232c00c8115019202fc08d80d9015a046402982d905aa17fc36282330e26129c09381250ac6578c3d940198c32137427380b91f7e0362005c01b002e002c336912725ba420430c950b017e032439e87410e664a5c97681f1059a232a005c00b001a0064583801b002e0a6407687f11f721c7c40a87d90fb640941668a79225e3ddc4678040803300640068b068033005c00d80190e3e002c79880930b0e468400683571f721fc47bb869d0d1e05cc75d806f0f0e0b343ed881511a61afc5268031167e47bc5a540319b7a47ec0b440198016006c00b801928e6057c9fc4019801a1c748d084e52ca618840398fbf0062231a005c01b001619b4073400b802e006c006800b00321fc47dc84172516106427692ed00be1882005d28700163ee44658031029a27e208dc2eb298904664658d270a6903b674d88d3167e10f459440dd8d663dda049c38d04661c0430e405fabe21c3c3858701119610649458fbf0c2e40bc66496c50af2001423781a48083024c641805916f9006657b8b07160244345814017802e00340234017803219b402f8017123a182c38d81c713a6230a00bc05f003203b400b8fef1fe6137405f80c9207e01bc336811517fe1cb414f87df0fb642fc2c486c31bbe1a3ca9f9314802f00640768fef00be3fcc26e80bf019240fc336804102fa005c06e404180de4894945829d00a60fd436180410b1608ca08ac2df04464a32067c29902f9017e02f86270031017e00c866d001a03b47f78f43019204548c88bff00be388c21482cd0232449c38f87df217e162406786c30e2657343474119a00236b43ef4115801a2c1c00c81151a7a00340768f431fde2bf4276866d1daa4fe434e867d1162033cb818642822b00640768f431fde19b4073875d28621a7408a93f90ec2110c58b411585d6532426394bc81db003458380190cda03b400d80e7001a3ee471187f10e3e449c33692dd070202fc14f87db102a38da07fd0030465017e8c8928b0cda1234154805e81db0064336800d00362c1c073827302f9039e30c908109da1cf494640dd9fea3fcc26e903f1752036469e9431246e4fe206cd28b244a02b482f88ca80330064335824b003502e67df80b902f2105c90682528173464475f806904a5015e30c80258c3a3efc18440198032008e48e800d18f22bf200cc019004a008c83a865f0c32006c7dc871f0fe225fc276817900de0b343ef90bf0b11008e0128019001a006c7dc8b0707fe1fc438f800d004634f471b8c83102a3f3c594402382a226ec01183ff13764a2c60b859100ae496c073878d0b220f543dd8e9b0d66470440a82f10a76)))) (q (q (q (ReplayFast.packedGroup 6 0x281400c85a10aa1006601587f10e3e02ec4188015005228143ed8815001e50a46e3801880531fc40058fb7096613aca8589f10389006601588310079005600a8b71002a00ac4188b02802b007401588310056003c01680150032040c1484019802a00b400786790052006430e4029a852077c7c5881918322c6c85e8b7e802b00b4014802b001e50a402480411fea068c5808d510d3a005407f9188809300b401483cf0056003ca14800b1162040c0d1804103360124192869d0d1e08cc7df88d70c4219242918e0a8093291445894290016103c4ea8015244a4f2408c869d0fc615146a8881508410106007942900e200b6015800f2852002c3f8871f008200b40e284eb03061f6c40a8ed103be14f2020c02b00160124016c02d005500a6015800f2852002c014841f01b603b410393991c3614dc04d8041299e043c8c2806b2b6a033c09187e300750106076809b0016107c9cc80bb12064612014c01d00a2003c0538249005650a40058487008619e40208b530f2a00a4a6794bf16020a6c0648d50805300ac021800f2852002c13d880713f22014014801712fe40ec1f74051801e029c0159429007a0374082806500a20232082c6a3218a13da06ec0bb0e3e1fc400587a108fa0374032967102523ee206ec00b03be205471d855081771c7c3f8800b0dba09ec0e240a78056003ca148105007a02ec053851f023e1a7400a80dc824b002c11988cb0b52260a091cb5b161a3d5c59240158016103c00a868e823f047c00540a7820a02ec01e82490056003ca14800b090e3fd40b280a7160235440fa85f315e5047e721832481772bd4458802b0f421c7401e8105001e50a40538435023e07ec10281e303f63fd40058a4504f627e43a184230c3218847df80bb07f25a2a08fc71d0e8e33cc40284e50dd65d14192869d0d4608ca082c02b005a007400580499fea071201ec00f15f500ae5d280490056002c57e83b71fce0d0420f800f285200f45d18d511d6a4f1c21a88b5061e0e6417b92e4807b0124015800b15fa3f9c96d800f285207e45ca9733174604146778ba117460d04005841f2b363f9c0fc88b508c60ab408f8bc525b6372401e83d701f6046e98a868e820b22cc98192fd05da08d421a913319a254ca024c02b00162bf47f3841f001e049c08d8049024a04145d0411b801e2bf4093802b00160edc7f392db285207e408d8ba1103e048c08241278056002c20f8c3f2321049600583b7068222d409283071d9a02a2092c8b500163f9c96d81c5207e4f5c37b4049876e0d04024924d03264d6497240498e4a47c485f80491459048e1a088b511521cac75380c2823f002c22d90b082374c0c97e838b08ca0a12082d3c7218900f66e483d7070e1922015c105001e50a46dc802b00162bf4152801d00160f1420f93e7019617042d181c5007a026c53491f10f72490c3fc87df0eb6409201ec03d00150456020866302f904165d2800b0056003c08a9733172a2bf41528b5900761f8c49e40c98be607d2029c3d7019100ae0078053020a2e94029802b001e50a457e8b95162e2cbc22680591742368c4d393c70e4a22c4454809b0eb6161c29087b909aa154c34d40538056003c08a8afd023e2c745d98ac900a62dc44f68ae7001e37e45d68b9b0686002c053843504de47c4857811b025a355c5c0411f962e2bf41a181150056003ca14800b2e662e8c57093f711a635445d08435278e09bc08f91f1023642ba08fc3430016103c49e847f032e003451690ae8237241c74a4119842a0bdc0958658822b007400585bf15f90416a148db8819f2c545968f57172d0326117868f02a60012015c02b00390236abd945480a3014433988cf2825020e119868f14ea52e2032c00b081e232c8c880650b0e16143e99225023a42c2015c00f14c200aa029cac90cb62e6a015c02b00a60234041817d0cc201060079429064a033c7d080412af5020e015808315f90236029802b01922bf2041c00b083e0f0c2d1808d0106464445b80cd1d9a0a2c26e86208193002c046800f2852077c1f788cf01064d3a046c00b207e0214452808c80a7003ca14800b081e2bf41e185bf2112330c24e834319c6014c1f183df01023bfc0418159299e32941194041889a029a015cafd001600ac01ec083038900ae020803d001e19e430e802b01920832015d3c90c3200ac30e4041801e50a401e8ba5020a0c94067869d0d460102082c00b081e20ec124800f2852121c9e487e3022a2e647978421014e07d437d8815299e10d40d38269020a489484f4115a852354434e8203008100f608a800f285200f46dc40cf8c9e2cb201ec00b0786107ca149089198612741a183e307be00f40408eff2792020c0ac87e3299e033c36f411580160f0c20f800f163a2e6c0538435089a2cd4661826f1902078417a812a81ff3d6c57640dd81ba2c0a076c00b083e47f206ec8fd1602153c57640dba1aa002a06cd0250465033e6a88eb50d3a10d4119840b2cf103265d280c911fa033c19286b316fd033e47e80ce801f003c67f800a801f2bf4007800a819f20647ad84f281932ce45848b29291a43ea05fc8af0da244dc1718f2281730d041dc86e880e720f403940af8366100c249407391621162038cb011cda2bea02fc727195d015e71b84c506f1011e0a986c90d1d009645a86c31bfa) (ReplayFast.packedGroup 6 0x8f2120c02b019e093404680a7039e074211cc02b06820edc77f8239026104d601581cb078a199c09a41cf84b209040e7423989da01b438f87f30bce070e0158d791b190126015892306820edc3298eff101604c427681870c4216cc41b80810aea1d2c9268365096e12d40e1804882f700ac1a083b71dfe04c4276880b04ba4e6c303844a802f00ac00b826110160724310883702f5072601584ed09ca1d0411c417b80561d2c310816b010218242bd9040802f00ac0e4841d019a05ec3108345002d0986015880b1b1a12a44538723106e0bcc310873b189109660158653076e0d0477f880b026213b40c385b30b92188201ac7a904ba19d402584410056097402587a9076e4adc09893ff006a1c8426f85650c6e09643a2425d80560edc3d4834101c60e120e7c02b076e0d0477f880b026213b43108cbf106e4e6a07dc02b068222d41db8069026201b43a48fa5130203ec8d981cf040e3b0a034c02b076e0d04034841d293659d489e425b8056038c11e4259911a064a12ac02b0cbe335c976806d0262106c104892310160ccc25982dd013657aca2d8433106e025c6228cdd25624712075c02b076e09547fa87b722fa03aa12ac02b29e620dca954109805609341a083b71dfe04c440584ed030e03aa041c65f0d860424041425380560d0445a83b71dfe45f409883ed230e25fc2bd863914f9094601583c3040e36d40668f9f0ae5091e01583c3040e36d441b834127fe130ca028230848300ac11b8341076e3bfc4058404847b54ac015423981360204a2d4237a6e200aa117c02b0cd618ba08dc9230cbe046c66e924c823700ac32983b7116a197c66b8749249601b403d92f5060a025a084c65f02361872002c02b0772197c65688b50682118c0428097000a042431f85fd0a3a12b42d2411b8d8632b408d422d831a0082115c63f09f205b2113c467236908964b981ba84471c7c3f9857f0a62155210ec6c30a2e14ca0dac4510369085687791da8423166c2184061a6a2267c4d189511ee20182106ce75214d0816096805884070cf404a81ff8f1247ba0fec6c31d0506fe4b7900e808f011c2988004804b197c80680250cbe06fa0fcc6bd08a223520d5c6a5035607e20fdc71501b6033c08a8815031a39d4411871f0ab617ac4a386dd0d2e588c37a41f985f63fd404a41f780b2036a064c123282623449ea84af2ba603248f78b7883eb051c04780cf23520252058c84500161c743ce88ab016240a447841f18d1a535417141e59f524c1a0f1c5131d15077e1f9865f1959077608f808f02e6320a0ebcc83011d074e053812d011e037461080e683a33cac07341cd819e03be04790d3012903663ce80d90efd00b645886671bfe03bc01641c79d72202a0e2c0cf012a023c0a18db0837f1b0c04141b7869222d46fe89d50e4209e42528476823b04fc06781471b4a0412070c725008e14c413a8005023a5bd415380e0836b1ae446a40e18782161c93e4009801203820d9c0092a0d06be00495d481e3002407841ad80120d820d4c0090ed902d600480b4834f00242b041a580121652085c0090215068e004834c8343002485b419d8012203a0cdc00928fd06660048fba831b00247e1418980121cfa0c1c0090d09052e004814a830300241d2417f8012372a0bec009206105ce0048fd082030024080416d801256620b4c0090d4d057e00493f082b70024340415780121ed20a9c0092d71054600482e8829f0024a784149801252120a3c00927b1050e004943482830024a33413f8012501a09ec0092a1104ee004946e827300249dd412f80125132096c00929e904ae00494b682530024a724127801231aa092c00927d1048e00493ae823f00248a941198012454208ac009142d043e0048926820b00245da40ff80122492076c0091251039e0048b1e81bb002456540db80122ee2067c009175d02ee0048b9c814f00245de409580122d82047c009170502360048ae88063002459b40078fda00c2001c009175e000c4aa85cb127e26bc5da94351c1e001c699407185c6180c170406b80122e746d48aca80cf1c944558a8528ba084c7d48e6a80cb1acc76040518fb61fbc44c82f5066d00660e4801880930cb400240419246072c50a876a8047053470f8022807b245c338860b012a44dc388402d8d86190a00cc40d003100ae0048b0480172e9c004c00b19e20022014c1c308ca12ea00cc11d0971003e1de82a3009a3422004c00b001247840058315001300740048831001d00260048ba8802f139436d400f960e002600480190055002600e80090056002c7d7801721ba002c004802b00523ebc00b83bf028e003c0168afb2bca2c0200bc029005600b40078009022a4f2407389f90cc6005a016c00b01763ee44c184ed0afe101a014c01d00822c0a00cc83100390026004802b003220c45b840199606002600e802b1062002200ad24d0a01002600c80150056003ca148041005a05f400494cf194a1a3c7df862109ca13ac092950b0cf21cdc0334009805200ac00a801900161c7445991a12ece1394047898311961f8c0044029801e00ac00a8041005200b600583eb131100a6020800f001600640158043033600540268029077a50a40be90210cf21a74061868f09ca3fea014c3bd0e3a1e847f5814e80330054015800b0fe21c7c05d88310052)) (q (ReplayFast.packedGroup 6 0x1004804405d8056035405d86250f2a1d3c243813501ba06f40228f5310de402402e80a280f3039c0538175011e1944861901703f23ad404f8f29129a01e44b8898d02c505d601588b101ce1c7405384891961058e0b181db052a0ae402e8e3881f300ac45983b9046a4bf41518545009a0a0c07c40d982ea002a02bc0a70002002c02b80d901ce04b40d881a903b9026e0158aad0f3a152452284890b1a29f404d41b180561e740c58c83011e1d6c52240d98056313400040578002002c0d280a7006206bc073812d03621d846d180570d3a36f408c88b1102a084c06c41b1802e00720d7c001027b04f400541a99162015a0d2c00b02ea000201ac02b086a04b40d291b511660edc3a489810476035401a8a23016e060a0abc7a5066a003c0ab41698a1e05a2019c0ed1a0e00ca0b8c02b01720dec6df805b02a616c4272804d00de026c00f82db1b3104de015871d0f4204dc15f416b8056246c0b840a38376028a0aec02b030e1d143a586210c3202040b5836306ca15f41a3904082a3057442787db02a216dc8128a8482f700ac0c5879d0e3a22ac48c824f016605ea0cbc02b03161e7438e84890579062e015879d0e3a0dec15f820703822364405417b847e021c34584692009005e0158aad256e1e74074806f019a0d142d3871d002e18842b8861d09ca0f1404d86db0cf233ac6668639057901ce3ce80e9107a0ce47b18fdd14f225ec03991eb0efd05c61db846706b21aac73d416d80560edc1a088b1073a260432484651ddd05a601588b317c1055e0158d0b24d9054601588b10e4a065c37987db051616dc2a2407d8056272490b823b00fa1574a3b413d989a00aa074c02b0e3a5ad2062c02b046a0ee406240d397e605c404b40b3908a4382048c09100550276015871d0a920af2041c02b0682043404e4021a64a1302000c0b3019e008404a80d301ba023c041800124ce037c0738139017a002a010c0e9004102f605e802a81d30074335824b001502ce00080db019e1e240188021010602cc3b0801d00561b3445680cf0cbe317431f80d509f234a40b680e7195632b476685c28167036c0678789003a02cc36688ad0cbe08aa069c12f004102be01581cb078a246c23386bb126501c64ed802a804300740388083000200c406e81af01a605fc3b080cf01b61e2409180bb022a1c5400580e901ce055c0d990bd0e62124c057808f08023fd40fd8021012903a601580cf01b61e2408a8715068222bc074808d09c6025449a822c81d3045438c92a3086a27dc55484fb0df5034e00e8487019e036c3c481230176045438a800b01d202540c0864d0126023c456813d01ce0834069818d020a0b0486b93f722da2522069c02b0ab6034a09ec02b019e0d041ac8935042606340b440e981761c54074817b01cd03a601580bb0e2a273406a91f31fea023a069c251126a1edc254809a80c3018429c40bf805659d44df91950f6e0804254808080e3007401580cf0106002c02d82371f5e0234047809500e241bc073407180560d0445780e3115100d601580cb1a1e510a000c083019e00d407480bf011a054400580d3003a055c04a80cf00aa0414038808f0f262054416882b00561c5404780cf034222bc1a080dd012a19743c880550eb204f4933821304321a7406a8001074212fc17185290c06178426884fc82a303a4097c02b024f276c00e40bf81d200d40678083048e037400587ab017e039c0698095003a049c094d06b011d049e48b88ad0d9a584c12040e9806a1d840418055020a00c406781150e2a04ac05d8127011a1e4409480dd02fe06bc9c88a01001604bc04a804503de19342b680e9031610ec79f81b1058504be0d7817f01ba02ec09588690a5e00747fa808f0d3e4a4c7138635035104a60938035025e002c0938083115e04a400e4127805602ec01a812b0ec2020c123817f035e002c10387ab024e01340a881b313ea0462093c7ab01ba1c5409380e7003a3fd46d4808e848f00ac005805b003900d60678083006a4de40738247011a002c069809520de007412a808e848f00ac126800a83bf061400e4035819e020c01a809501761c543268037011d00d605d871502f20374005803501ce00740bdcff5217a023a01ac02b049a150c0bd803482f30a94015412780560d0410384e301e653ccb3a83b92366049c0bc8d1300de0b8c198884b0c020aca038c91700e2077a120c02b0cbe18fc66b880b0ee1054601582b5003904a601583bb068241ec0658201230e188427295a682134dec01540bf805602fc48b84d88107020c06780a702a201d600e802b014e020c09487610062047c0058075025e26540a18e3680eb00ac43480a7019e0ad4046879118d220d4654850b020a156c38f823d2736023c0a38095034201d435481f913b6289c06e40838056033c0538083021205040cc80db00b2234421a812d0d66023c45a8749042605a2102d057011d07466e380ba82130074015800b019e042412a900d030a0124047809501ba41ac07341098056002c126808d014e00c406781d1014e020c05d86a3001604242cb817b0279020e00e802b019e090406d80a70016081480689db0106016409682390389081612080db014e033c005820500d300ac07f81990282029c034813111a2051c123903f0f6e094a120c00b0062090400e423d8e3e) (ReplayFast.packedGroup 6 0x5a5400540058056003c01f85cd115e00041d1846723ca0d041138359139a3bfc042800529e6138c1078051106e020413282310cf2488448d8028800b00ac1a0808500da00041d18eff001e00fc4e680d5044e1c5400280dd019e023c32a862d0342179c0d640058056003c1a08227007e17345e2835904263d3438a80051f52053c40a8757019d00fe007802b139a03d405780d5035a1c52007c001001e00c4000800f048e00563b083b301b9003e00e80150002003c02e403b805619ac0818ff50c0a00fc117897f1dbe080425689be801f00ac00a800f000205e401d8237006a02d462680ce807700ac007801500020e8c0bc87b9019600ec01a80b5019e00ac1a08775288500ee015801500020e8c0bc804f0196198c09980f50069005600e802b002a00040b0800a802b007401d8015000201c4010403b80560054007814100020e8c1a0800b040e00ec02080cf014e036c047814b03fe080c21a8095236646b42ac4041805600ec0059675083a53cc1038341002a00041d188b504fe118c8c291b3012e030c15b849b09321c5a01dc02b001659d495b841d002a003c806823900a2197c0e29472802b00ac0078001074603fc00a804100161c74247805702c21e841bd8dbf040e310c01d88a5026e04042d884c700de4adc2e8832f22e612d2020c02b002a02e400540158002091c010800f014e0924243801502ca01040cc80c880a300aca79883709da01ec0e140418056002c1038247002a003c1a080ff014e050400083a3116a010433d80fb236610d464c4041801e03aa00ac02b0682091c00780a7028200041d1800b2cea138c3d6820701e64adc8d98ebd280a344a007c001001e00f40078001002a00d604683ab01cd008607383ad01b9005603a818b0015003e00a8001001e0e8c03a803100560d043d280c5046a4c0c97e90631a56067c6af810d24450056015800f068201d400083a3002a1ad450f830320c6388407a88b318a601f200ac02b018a4c0c97e80f920c64bca007c01d005601d400083a30042003c01a818500b9003e01583410082046c00780150112211c29186cb08ae3534054816c8043029c010801c806b00ac1a088b30f4a08d4991833505da342c92a809124e6389402f402180560d0403a800107463bfc0108aad0261008603a8051004204fc000805d028e020c01a88d480a300ac11a82ed24e60142010c0750002008400e401580560d0400a400f8f4a1c2419a800e804300ac1d1802100a205a202ec08d076a0372028c02b00c6055a01ec7610752039a018c76107620232016c7d90fb601442bf8585130e4df200dc02b0cd608bc30c861d09ce4f5a00bc7a91c990006000801b002e1c54016808f0062052409184870dde146406c80950ca2002c01e80e700ae023409780dd008a037c82280a12526044202bc02b07861ba201ec519044e05aa018c017005a023c000801b11f600c401e8057016204aa02bc00b049e05ec11d8066807b015c3b0812b0ad600f406280dd1a5e039a02bc02b0166039c15280dd0caa14540358714805b000400b801b005a052428a8122807700ac3d082be805b006c47d8017000221140168e81025500b601b80178056006c0a0811f027e005c0d781df03a5005e015801b027e047c0a088fb0002034c01d800b0f3a01cc0c585490d6e005c04d8327032d005e01580d3012a062c046879b0f3a1c7402b80170d8600b41938c4301ba02740f9804509f214e412b85e30616071c45040578056197400e818501b900ee08d801c803700c408a800100ae1c54005801b011e069404a865100c2036c02e80e7014200ec3b0811903660e9c694821301ba039403b808d0632286410d90a50802254403f89310d2e35ba03bc02b11561e841bd820707922f4c5fe403b803a00ac243805d01ce025432880db0f2a1c5438e85a7011a00ec08280770dde01c406e8c2101be4a4c0228449223a060c089895102ce089203bc0db022a02ec0c090bd0d3e3f54557820d20163cfc1d7403b81ce025432880db0f2a1c54466874f0f7605449c487e3017606046e98aaf0076083427f8a2e80bb00ac04a80db0f2a1c543a78371017201dc02e808d0ec2056c79280bb024e02543288f9b011a036c3b083190f2a03740859293008a0e3c0ec82ef0451018600d81a500ae0004005824f0426018408c806780561e74127818b02f64324193820103d2202c3fe83e680c300ac455884502421e7438a871d017202cc25181a3122e07c40f6401b803a00ac033808d034a027c06d800100ae002c01880a501ce006c3b081b3063234a424a80d518ba4dc40bf401b812a036c3ca801b0c4a1c5408a874f0a2a08dc05d818101ba08340498045035608440304067834a027c0008057001602940738067003a00ac1bd806302e1006e015871d1156192c0de8657003a02ec0d38c5d0cfa1b341b9852709ca0a4c00d8209052e40e204fc00100ae002c0d280a50e3a22ac127879d0426333408c817b1d6632ec0f240678056019c9b98c1a80bb00ac1a0822700b901e6015808f003a195418f80dc80bb00ac38a89cd02d603548f980ba80af00c400080a700ae036c0d28095001606bc073812d00f2075c053850b202e06d449f89a9129a25d44b188d3102a266c4d388b1012a027c794821326ce0234027821700ba1d8418c85091e72))) (q (q (ReplayFast.packedGroup 6 0x2c06780a70e3e156c11e939b01dd001e000800b0046005405380070276000400b801102f9001e000800b004600540538007036e0714806811c802b033c053800f01ba002c00a812502820124806825501ce04a404a40158016000403b80a700a2066400a81d1003604ec00080770e3e156c023824302ba016c04981c90169006e00580a700a20664007800100ee00540e8804b2782033c22d807d0056031c047807900763abc04a401580a2002c0008077014e006c09d8001002a014c023401b800201dc9e0806900d601f400d805d004e4bb405f87030e020daa028c00b000201dc04680cf00a2039c10f815f019e000403b808d01ce087c9e0800f007e1c7c2ad82432736024c00481f3000a0102028c051001600049e080a708b601f402480c31016074405988150072050a028c00b000201dc05381cf00a2005c09d4057807e015c38e83390f3a1fa441e85b71fba03e43ec877f1c762f9c056405f80ce000202ed3c100fa030c05c80c7265200c4055857b046500f6111807f007900ae45a800f000200fc9e0807700d601f4061807301b2017c00e8027018e1b0405992c1006200ac06a405b8cbe028c360402780da00cc0524023805a1eac07d80271016018404240078046004402e800701da035c04e846f108101460e788b7012e038c027c0b30c41011e0008077008e000400a93c1001e02e4035845b2652167404c8396808f22dc031403d8a620c6c0234017807e001c011807f2586014a00ac45d054e0312007c015001e1d840a48001007e013c073800b002e0144047914d00b6029a00bc00b001e013c00a80db000200fc38a803d014e05cc0468017019a0164067405b80b609dc067405b80a2023c123808d0016013c073906f0201014611b801c807b003c3b0801501b60c64005804f007a05240838001007e1c5402d80cf148a023c0b980a70a16014202dc00f02e6029c00a81f680a3039c3b080a702e6177c7188751214a06e424a404f809e002c00e801501b6003c3b0805b00e23ebc04680bb1e4a0252027c7e3001600740288000802b04bc000803f0016013c00a805501e203d408480cf049e1e748f380eb13d21ff406980848213005438a80f5011e02ec34f859700163454080d199012903d6000803f0016005407a801c80570754015400d801a00aa07fc3e3005503f60c3802a81f711ec01540f9881200aa07ac473005500e601c802a803f007c01540f39b3200aa075c1770055039642f802a81c7088401540d98e9200aa06ac1930055034e33b802a819b1ba401540cb88d200aa064c4b10055016e02d802a818f04c401540c584de00aa061d195005503061a2802a817326fc01540b588d600aa059c837005502c68a2802a815f36d401540a998a200aa040c081005502968c0802a8147335c01540a186f600aa04fc1bd00550276433802a813742840154097aa2a00aa049d6b700550246ae5802a8113516401540859ffe00aa041d281005501fe8bf802a80fb3db4015407ba0b200aa03bce1b005501d66df802a80e72604015406b876e00aa030c0cd0055017e1b3802a80830db4015403f868600aa01ac411005500ce104802a80630804015402d840e00aa014c3b90055005e1e3802a802b003c000800b014e005401680170052019c0ee4017805a029c00b81cd0002002c00a80610039005e01580010686002c027808d019e1e440168015014e003c01a860b03ba04ec3f48016805b00ac00a800b000201c4016871d0f3a00fcb5a806a805b00ac00a80a700020d0c005804f011a033c3c8802d012a00c404781c520de088c26b80e6806300ac1a1804f03fa00c409d402d8056029c1a1804f006a010409d88b700b9005601580a700020d0c005804f001e047c05d80150d4600b4067871d0f3a03a402f80330ffa135c0b988d480bf002c000800f002a02ec0538761006a433c073402d805602ec00e8faf26e20254326808e802b00ac00083430016013c007801500be00b438e879d01d200ca016c02b00020d0c005804f001e023400a80950f36017c016825b03e900b607680a7023e05cc09d88d30e3e2054016406b864e01aa018c02b0446008c018821c80d7017c07e801104be0c22033c02b06862912014c02b0f3a1c741a183bb09ae22cc78187fd0052045a031c02b06861c7c12196b710bd0186015866701964dac29384ed21fd017e01587e91016104c0a680c7068a416a02ecd9f0055014601580e306aa0c7a027c02b078e081c3488108802f00ac01a87a904e20d0c38f846b0486013c59380172d6e210403781450489013e01587e90e3e425c23580c0807f1c74008803e808300ac30586710f521b0c3b9866911462c9cb5a806e802b00ac0768271068601043f4871f002a008c00b802d0aba063c4204041805600d41a1803f0e421c8c133815519d641e414981e72e8500fe01587a9164e5ad48bf806f029a031c1a29578806b00ac0718b2709ad00c68bf82a121950046015834300460042014c46f07e1004600880470afe14aa00ac02b00460aa475f872d22fe1fb42d0400f80560004a04801c800b11c40154001801e001400a8000801f0004002824700610016002800100ba00ac002800f0e2a000401a89cd05a6035407a81ac800b007401580050002002c02d8020800b00ac007800107460d044e6803f000a) (ReplayFast.packedGroup 5 0x1e4406d808d00460072001c0030016000401f8277003a0004001800b001e00fc002800701e200240479205002202cc0794009800e00240c68001000603c4073800f01ba033c00580df18de499c046804301290046005800100fe13b4001803f009e4812004c0010006001c07880e7000a033c005800f0046023400483d1043e01fc27687fd01fa004c008808e8027002c0008005000e008c004807f09da033c00180f101ce0234007804b01ba195406f906f0c5a025427c87a92d65004600780dd0006002c00080c9207e02040c481f3015d001e00780dd019e00040018715001600fc38f855b240a023c05e80e720d642f404a80bb09d603f41174005819e0004001800b08c201dc00280c5011a0b2400380f1031a35c407340098002002c00180f1001e0f440138715007e03cc04180610062002407f81eb0155002638a803f07ea0fdc15680ab010e0562003c46101524f0401f871f1c9e0394003803910ae23740c880f6800f1c7c01f93c11c9e039404d8f9e800b00040018461018a02a49e0800b001e00fc02a80371232001406880c10082022471481e111ee022c19694af04161c1c00c880b08590016001891900aa000423080c501521c54005800f000a05bc0c88e4710161b8c0ac80cb06020ab40408088800b4f0401f84b9295e0ccc73081e1008201847784003803a029c00780dd0016000c00280e7000e1d8402f8a51011d001e00780050042039c00580030206025404f80a701ba04540008077011a011400380db0282114c10a8009020a066c6a8888b0bde06fc4a889310022037c02f808e8023025406e808d008a044c0b381828013000403b8103001e037402f808f00ca037c07081830cf202dc30e4007800201dc9e0803f0f3a2ab402b80e900de019c030801300821d0c3104005827a000e05380cf002a001406d800302e60162001c015000a043c06d811f019e029c0058001000e04140018017001208140078001007e016c32f806d006a00cc02080b300221edc017819c802300fc02d803500660104059865f195a009c03688b5250a16348e781e30df10026014809100b60812001c007000a003c00580010006403401281388007033c0038371000a036c00a8761023e029c00580010176016422384450006047412481b6800f00140cc8015023e029c0058001047a023c74d88d1007a051a002c015014e002c00780010046001c1e8813b019e0004011808d01ce087c007871f0ab6090c9cd8093001207cc00280ae800f001c00780dd002a047c06780a7001600440828143002e403404a865d1d5e023c3aa88d109f21a742664017814e383c05d4011800e)) (q (ReplayFast.packedGroup 2 0x3406d800b0f2e1e5438e808d012a01ec0168075000e16c40048084801b002c00e8005000600040818023012a1e6c046400980fe137c004815300190026000802d000a028403a85b1010a00fc06680030f0e06540584007800200b400280a100ea16c4042800f0206013400f40058006000400580cf0f12) (ReplayFast.packedGroup 0 0x2003c0018787000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h60 h105 h110 h125 h188
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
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
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z880,Z3922,Z880,Z880⟩,Z1483,Z2043⟩,⟨⟨(R u71 Z308 71),Z2891,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,Z3990,Z1000,Z1000⟩,Z1584,Z2285⟩,⟨⟨Z524,(R u60 Z3271 60),Z524,Z524⟩,⟨(R u71 Z1152 71),(R Z4058 u26 26),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1752,Z2467⟩,⟨⟨(R u7 Z694 7),Z3500,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1353,Z4128,Z1353,Z1353⟩,Z1889,Z2644⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2812,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z913,Z3940,Z913,Z913⟩,Z1522,(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨Z368,Z2911,Z368,Z368⟩,⟨Z1039,Z4006,Z1039,Z1039⟩,Z1620,Z2384⟩,⟨⟨Z562,Z3306,Z562,Z562⟩,⟨Z1189,Z4076,Z1189,Z1189⟩,Z1786,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z730 71),Z3633,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1374,(R Z4147 u50 50),Z1374,Z1374⟩,(R u6 Z1924 6),Z2677⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,Z3956,Z947,Z947⟩,Z1540,(R Z2218 u105 105)⟩,⟨⟨Z453,Z3199,Z453,Z453⟩,⟨(R u6 Z1073 6),Z4024,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1644 1),Z2406⟩,⟨⟨(R Z601 u5 5),Z3351,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1246 121),Z4093,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1828,Z2583⟩,⟨⟨Z772,Z3823,Z772,Z772⟩,Z1409,(R u7 Z1973 7),Z2710⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2855,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z982,Z3972,Z982,Z982⟩,Z1564,Z2251⟩,⟨⟨Z487,Z3244,Z487,Z487⟩,⟨(R u7 Z1113 7),(R Z4041 u50 50),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1724,Z2427⟩,⟨⟨Z633,Z3415,Z633,Z633⟩,⟨Z1307,(R Z4111 u62 62),Z1307,Z1307⟩,Z1849,Z2623⟩,⟨⟨(R u65 Z824 65),Z3906,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R (R Z1453 u25 25) u61 61) u157 157),Z2005,(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2800,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z889,(R Z3926 u50 50),Z889,Z889⟩,Z1508,Z2051⟩,⟨⟨(R u71 Z312 71),Z2899,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,(R Z3994 u42 42),Z1004,Z1004⟩,Z1589,(R (R (R Z2302 u41 41) u61 61) u173 173)⟩,⟨⟨Z532,(R u60 Z3281 60),Z532,Z532⟩,⟨Z1158,Z4063,Z1158,Z1158⟩,Z1763,Z2471⟩,⟨⟨(R u7 Z703 7),Z3519,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1357,(R Z4133 u50 50),Z1357,Z1357⟩,(R Z1900 u69 69),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2817,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z924,Z3944,Z924,Z924⟩,Z1528,(R (R (R Z2191 u41 41) u59 59) u171 171)⟩,⟨⟨(R u65 Z396 65),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,(R Z4012 u62 62),Z1048,Z1048⟩,Z1626,Z2388⟩,⟨⟨Z566,(R Z3313 u124 124),Z566,Z566⟩,⟨Z1194,Z4080,Z1194,Z1194⟩,Z1796,(R u121 Z2529 121)⟩,⟨⟨Z745,Z3651,Z745,Z745⟩,⟨(R u60 Z1382 60),(R Z4152 u50 50),(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u70 Z1938 70),Z2685⟩⟩,⟨⟨⟨Z187,Z2839,Z187,Z187⟩,⟨Z951,Z3960,Z951,Z951⟩,Z1545,(R Z2222 u105 105)⟩,⟨⟨Z460,(R (R Z3208 u110 110) u125 125),Z460,Z460⟩,⟨(R u70 Z1086 70),Z4028,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1673 65),Z2412⟩,⟨⟨Z612,Z3373,Z612,Z612⟩,⟨(R u121 Z1255 121),Z4097,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1832,(R Z2591 u122 122)⟩,⟨⟨Z781,Z3866,Z781,Z781⟩,Z1418,(R u7 Z1978 7),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2859,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z3978,Z986,Z986⟩,Z1569,Z2258⟩,⟨⟨Z500,Z3254,Z500,Z500⟩,⟨(R u7 Z1122 7),(R Z4046 u62 62),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1731,Z2432⟩,⟨⟨(R u6 Z647 6),Z3425,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1318 u122 122),(R Z4115 u42 42),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1860,Z2627⟩,⟨⟨(R u65 Z832 65),Z3910,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1459,Z2017,Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2804,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z3930,Z897,Z897⟩,Z1512,Z2061⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2903,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1022,Z3998,Z1022,Z1022⟩,(R Z1609 u160 160),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R Z551 u140 140),Z3292,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1172,Z4067,Z1172,Z1172⟩,Z1773,(R Z2482 u110 110)⟩,⟨⟨(R u71 Z714 71),Z3546,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1365,(R Z4138 u62 62),Z1365,Z1365⟩,Z1905,(R u60 Z2656 60)⟩⟩,⟨⟨⟨Z88,Z2821,Z88,Z88⟩,⟨Z929,(R Z3948 u26 26),Z929,Z929⟩,Z1532,Z2201⟩,⟨⟨(R u65 Z408 65),(R u121 Z3039 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1055 u69 69),(R Z4016 u26 26),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1633,Z2393⟩,⟨⟨Z575,Z3318,Z575,Z575⟩,⟨Z1202,Z4084,Z1202,Z1202⟩,Z1806,Z2568⟩,⟨⟨Z752,Z3689,Z752,Z752⟩,⟨(R u60 Z1393 60),Z4157,(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R u70 Z1950 70),(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2844,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z974 u148 148),Z3964,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1550,(R u60 Z2231 60)⟩,⟨⟨Z469,(R (R (R Z3232 u59 59) u61 61) u191 191),Z469,Z469⟩,⟨(R u70 Z1095 70),Z4033,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1685 65),Z2416⟩,⟨⟨Z619,Z3382,Z619,Z619⟩,⟨(R u121 Z1261 121),(R Z4102 u42 42),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1837,Z2601⟩,⟨⟨Z789,Z3897,Z789,Z789⟩,(R Z1426 u124 124),(R u71 Z1993 71),Z2733⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2875,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z991,Z3982,Z991,Z991⟩,Z1573,Z2267⟩,⟨⟨Z506,(R Z3258 u125 125),Z506,Z506⟩,⟨(R u7 Z1130 7),(R Z4050 u26 26),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1742,Z2439⟩,⟨⟨(R u70 Z664 70),Z3446,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1322,(R Z4119 u42 42),Z1322,Z1322⟩,(R Z1875 u5 5),Z2632⟩,⟨⟨Z840,Z3914,Z840,Z840⟩,Z1466,Z2025,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2808,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,(R Z3936 u62 62),Z902,Z902⟩,Z1517,(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2907,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1032,(R Z4002 u50 50),Z1032,Z1032⟩,Z1616,Z2333⟩,⟨⟨Z555,Z3299,Z555,Z555⟩,⟨Z1181,Z4071,Z1181,Z1181⟩,Z1778,Z2486⟩,⟨⟨(R u71 Z723 71),Z3610,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1370,Z4142,Z1370,Z1370⟩,(R u6 Z1915 6),Z2666⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,Z3952,Z937,Z937⟩,Z1536,Z2205⟩,⟨⟨(R (R Z446 u26 26) u42 42),(R u60 (R u58 Z3063 58) 60),(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R u6 Z1065 6),Z4020,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1637,Z2398⟩,⟨⟨Z580,Z3322,Z580,Z580⟩,⟨Z1212,Z4089,Z1212,Z1212⟩,(R Z1824 u164 164),Z2574⟩,⟨⟨Z761,Z3749,Z761,Z761⟩,⟨Z1403,(R Z4163 u62 62),Z1403,Z1403⟩,(R u7 Z1965 7),(R Z2699 u124 124)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2849,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z978,Z3968,Z978,Z978⟩,Z1560,Z2241⟩,⟨⟨Z478,(R (R Z3236 u59 59) u191 191),Z478,Z478⟩,⟨(R u70 Z1102 70),(R Z4037 u42 42),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1718 u42 42) u50 50),Z2421⟩,⟨⟨(R Z628 u69 69),Z3388,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1300,(R Z4106 u50 50),Z1300,Z1300⟩,Z1842,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨(R u1 Z795 1),Z3902,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1449 u25 25) u157 157),(R u71 Z2000 71),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z2884 u184 184),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z996,Z3986,Z996,Z996⟩,Z1579,(R Z2274 u124 124)⟩,⟨⟨Z516,(R Z3263 u125 125),Z516,Z516⟩,⟨(R u71 Z1144 71),(R Z4054 u26 26),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1746,(R Z2458 u176 176)⟩,⟨⟨(R u70 Z676 70),Z3489,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),Z4124,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R (R Z1344 u25 25) u59 59) u155 155)⟩,Z1881,Z2639⟩,⟨⟨Z873,(R Z3918 u42 42),Z873,Z873⟩,(R Z1478 u125 125),Z2035,Z2788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2794,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z3923,Z882,Z882⟩,Z1484,Z2045⟩,⟨⟨(R u71 Z309 71),Z2892,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z3991,Z1001,Z1001⟩,Z1585,Z2291⟩,⟨⟨Z525,Z3272,Z525,Z525⟩,⟨(R u71 Z1153 71),(R Z4059 u26 26),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1754,Z2468⟩,⟨⟨(R u7 Z695 7),Z3501,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1354,(R Z4130 u62 62),Z1354,Z1354⟩,Z1890,Z2645⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2813,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z916,Z3941,Z916,Z916⟩,Z1523,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨(R u1 Z370 1),(R u121 Z2936 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1041,Z4007,Z1041,Z1041⟩,Z1621,Z2385⟩,⟨⟨Z563,Z3310,Z563,Z563⟩,⟨Z1190,Z4077,Z1190,Z1190⟩,Z1789,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z732 71),Z3641,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1375,(R Z4148 u50 50),Z1375,Z1375⟩,(R u6 Z1925 6),Z2679⟩⟩,⟨⟨⟨Z141,Z2836,Z141,Z141⟩,⟨Z948,(R Z3957 u42 42),Z948,Z948⟩,Z1541,(R Z2219 u105 105)⟩,⟨⟨Z454,(R (R (R Z3205 u110 110) u122 122) u125 125),Z454,Z454⟩,⟨(R u6 Z1074 6),(R Z4025 u50 50),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1647 1),Z2409⟩,⟨⟨(R Z602 u5 5),Z3352,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1249 121),Z4094,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1829,Z2586⟩,⟨⟨Z775,Z3824,Z775,Z775⟩,Z1412,(R u7 Z1974 7),Z2716⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2856,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z983,(R Z3975 u62 62),Z983,Z983⟩,Z1565,Z2253⟩,⟨⟨Z490,Z3245,Z490,Z490⟩,⟨(R u7 Z1116 7),Z4042,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1725,Z2429⟩,⟨⟨(R u6 Z641 6),Z3417,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1309,Z4112,Z1309,Z1309⟩,Z1850,Z2624⟩,⟨⟨(R u65 Z826 65),(R Z3907 u26 26),(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R (R Z1454 u25 25) u61 61) u157 157),Z2011,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2801,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,Z3927,Z892,Z892⟩,Z1509,Z2054⟩,⟨⟨(R u71 Z313 71),Z2900,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1009,Z3995,Z1009,Z1009⟩,Z1595,Z2317⟩,⟨⟨Z533,(R u60 Z3282 60),Z533,Z533⟩,⟨Z1163,Z4064,Z1163,Z1163⟩,Z1768,Z2478⟩,⟨⟨(R u7 Z704 7),Z3522,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1358,Z4134,Z1358,Z1358⟩,(R Z1901 u69 69),Z2653⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2818,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z3945,Z925,Z925⟩,Z1529,(R (R (R Z2193 u41 41) u59 59) u171 171)⟩,⟨⟨(R u65 Z399 65),(R u121 Z3036 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z4013,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1628,Z2389⟩,⟨⟨Z568,(R Z3315 u124 124),Z568,Z568⟩,⟨Z1196,Z4081,Z1196,Z1196⟩,Z1797,(R u121 Z2531 121)⟩,⟨⟨Z746,Z3663,Z746,Z746⟩,⟨(R u60 Z1384 60),Z4153,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u70 Z1941 70),Z2686⟩⟩,⟨⟨⟨Z188,Z2840,Z188,Z188⟩,⟨Z958,Z3961,Z958,Z958⟩,Z1546,Z2223⟩,⟨⟨Z463,(R (R (R Z3209 u110 110) u122 122) u125 125),Z463,Z463⟩,⟨(R u70 Z1089 70),(R Z4030 u62 62),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1676 65),Z2413⟩,⟨⟨Z613,Z3375,Z613,Z613⟩,⟨(R u121 Z1257 121),Z4098,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1833,(R Z2592 u122 122)⟩,⟨⟨Z784,Z3868,Z784,Z784⟩,(R Z1423 u124 124),(R Z1979 u167 167),(R (R (R Z2726 u49 49) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2861,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,Z3979,Z988,Z988⟩,Z1570,Z2260⟩,⟨⟨Z501,Z3255,Z501,Z501⟩,⟨(R u7 Z1124 7),Z4047,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1733,Z2433⟩,⟨⟨(R u6 Z648 6),Z3427,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1319 u122 122),(R (R Z4116 u42 42) u50 50),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1866,Z2628⟩,⟨⟨(R u65 Z834 65),Z3911,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1460,Z2019,Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2805,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z3931,Z898,Z898⟩,Z1513,Z2062⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2904,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1025 u5 5),Z3999,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1610 u160 160),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨(R Z552 u140 140),Z3293,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1174,Z4068,Z1174,Z1174⟩,Z1774,(R Z2483 u110 110)⟩,⟨⟨(R u71 Z717 71),Z3550,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1366,Z4139,Z1366,Z1366⟩,(R u6 Z1909 6),Z2657⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z931,Z3949,Z931,Z931⟩,Z1533,Z2202⟩,⟨⟨(R u65 Z411 65),(R u121 Z3040 121),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1056 u69 69),Z4017,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1634,Z2394⟩,⟨⟨Z577,Z3319,Z577,Z577⟩,⟨Z1204,Z4085,Z1204,Z1204⟩,(R Z1820 u164 164),Z2570⟩,⟨⟨Z755,Z3690,Z755,Z755⟩,⟨(R u60 Z1394 60),Z4158,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R Z1952 u110 110),(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2845,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z975 u148 148),(R Z3965 u50 50),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1552,Z2232⟩,⟨⟨Z472,(R (R (R Z3233 u59 59) u61 61) u191 191),Z472,Z472⟩,⟨(R u70 Z1097 70),Z4034,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1687 u105 105),Z2418⟩,⟨⟨Z622,Z3384,Z622,Z622⟩,⟨Z1263,Z4103,Z1263,Z1263⟩,Z1839,Z2613⟩,⟨⟨Z790,Z3899,Z790,Z790⟩,(R Z1427 u124 124),(R u71 Z1994 71),Z2736⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z2880 u184 184),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,(R Z3983 u26 26),Z992,Z992⟩,Z1575,(R Z2270 u124 124)⟩,⟨⟨Z507,(R Z3259 u125 125),Z507,Z507⟩,⟨(R Z1132 u151 151),(R Z4051 u26 26),(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1743,Z2444⟩,⟨⟨(R u70 Z667 70),Z3469,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1327,(R (R Z4121 u42 42) u62 62),Z1327,Z1327⟩,(R Z1877 u5 5),Z2633⟩,⟨⟨Z845,Z3915,Z845,Z845⟩,Z1468,Z2028,Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2809,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,Z3937,Z903,Z903⟩,Z1518,(R (R Z2165 u105 105) u110 110)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2908,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1034,Z4003,Z1034,Z1034⟩,Z1617,(R (R Z2354 u42 42) u62 62)⟩,⟨⟨Z556,Z3300,Z556,Z556⟩,⟨Z1184,Z4072,Z1184,Z1184⟩,Z1780,(R Z2487 u110 110)⟩,⟨⟨(R u71 Z726 71),Z3611,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1371,Z4143,Z1371,Z1371⟩,(R u6 Z1918 6),(R u60 Z2667 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2832,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z939,Z3953,Z939,Z939⟩,Z1537,Z2213⟩,⟨⟨Z448,(R u60 (R u58 Z3064 58) 60),Z448,Z448⟩,⟨(R u6 Z1067 6),(R Z4021 u42 42),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1638,Z2399⟩,⟨⟨Z590,Z3324,Z590,Z590⟩,⟨Z1213,Z4090,Z1213,Z1213⟩,(R Z1825 u164 164),Z2577⟩,⟨⟨Z763,Z3754,Z763,Z763⟩,⟨Z1404,Z4164,Z1404,Z1404⟩,(R u7 Z1967 7),Z2700⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2850,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z979,Z3969,Z979,Z979⟩,Z1561,(R u60 Z2242 60)⟩,⟨⟨Z480,(R (R (R Z3237 u59 59) u61 61) u191 191),Z480,Z480⟩,⟨(R u70 Z1103 70),Z4038,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1720,Z2422⟩,⟨⟨(R Z630 u69 69),Z3390,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1301,Z4107,Z1301,Z1301⟩,Z1846,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u1 Z804 1),Z3903,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R (R Z1450 u25 25) u61 61) u157 157),(R u71 Z2002 71),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z2885 u184 184),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z997,Z3987,Z997,Z997⟩,Z1581,(R Z2275 u124 124)⟩,⟨⟨Z519,Z3264,Z519,Z519⟩,⟨(R u71 Z1146 71),(R Z4055 u26 26),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1748,(R Z2460 u176 176)⟩,⟨⟨(R Z682 u110 110),Z3491,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),(R Z4125 u50 50),(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R (R Z1345 u25 25) u59 59) u155 155)⟩,Z1883,Z2641⟩,⟨⟨Z875,Z3919,Z875,Z875⟩,(R Z1479 u125 125),Z2038,Z2790⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2796,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,Z3924,Z884,Z884⟩,(R (R Z1506 u26 26) u62 62),Z2048⟩,⟨⟨(R u71 Z310 71),Z2895,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z3992,Z1002,Z1002⟩,Z1586,(R (R (R Z2297 u41 41) u61 61) u173 173)⟩,⟨⟨Z526,Z3273,Z526,Z526⟩,⟨(R u71 Z1155 71),(R (R Z4061 u26 26) u62 62),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1758,Z2469⟩,⟨⟨(R u7 Z697 7),Z3503,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1355,Z4131,Z1355,Z1355⟩,Z1892,Z2646⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2814,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z919,Z3942,Z919,Z919⟩,Z1525,Z2170⟩,⟨⟨(R u1 Z379 1),(R u121 Z2938 121),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z4008,Z1043,Z1043⟩,Z1622,Z2386⟩,⟨⟨Z564,(R Z3311 u124 124),Z564,Z564⟩,⟨Z1191,Z4078,Z1191,Z1191⟩,Z1794,(R u121 Z2525 121)⟩,⟨⟨Z735,Z3642,Z735,Z735⟩,⟨Z1380,(R Z4149 u50 50),Z1380,Z1380⟩,(R Z1926 u166 166),Z2680⟩⟩,⟨⟨⟨Z161,Z2837,Z161,Z161⟩,⟨Z949,(R Z3958 u42 42),Z949,Z949⟩,Z1543,(R Z2220 u105 105)⟩,⟨⟨Z457,(R (R Z3206 u122 122) u125 125),Z457,Z457⟩,⟨(R u6 Z1076 6),Z4026,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1653 1),Z2410⟩,⟨⟨Z609,Z3353,Z609,Z609⟩,⟨(R u121 Z1251 121),(R Z4095 u50 50),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1830,(R Z2588 u122 122)⟩,⟨⟨Z777,Z3825,Z777,Z777⟩,Z1413,(R u7 Z1976 7),(R (R (R Z2721 u49 49) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2857,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z984,(R Z3976 u62 62),Z984,Z984⟩,Z1566,Z2254⟩,⟨⟨Z493,Z3246,Z493,Z493⟩,⟨(R u7 Z1118 7),Z4043,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1727,Z2430⟩,⟨⟨(R u6 Z642 6),Z3422,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1312,(R Z4113 u42 42),Z1312,Z1312⟩,Z1851,Z2625⟩,⟨⟨(R u65 Z828 65),(R Z3908 u26 26),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1456,Z2013,Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2802,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z3928,Z894,Z894⟩,Z1510,Z2059⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2901,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1013,Z3996,Z1013,Z1013⟩,Z1601,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z534,(R u60 Z3283 60),Z534,Z534⟩,⟨Z1168,Z4065,Z1168,Z1168⟩,Z1770,Z2479⟩,⟨⟨(R u7 Z706 7),Z3524,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1359,Z4135,Z1359,Z1359⟩,(R Z1902 u69 69),Z2654⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2819,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z926,Z3946,Z926,Z926⟩,Z1530,(R (R (R Z2194 u41 41) u59 59) u171 171)⟩,⟨⟨(R u65 Z402 65),(R u121 Z3037 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1053 u69 69),Z4014,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1629,Z2390⟩,⟨⟨Z569,(R Z3316 u124 124),Z569,Z569⟩,⟨Z1198,Z4082,Z1198,Z1198⟩,Z1798,(R u121 Z2532 121)⟩,⟨⟨Z749,Z3666,Z749,Z749⟩,⟨(R u60 Z1385 60),Z4154,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u70 Z1944 70),Z2689⟩⟩,⟨⟨⟨Z189,Z2841,Z189,Z189⟩,⟨(R Z972 u148 148),Z3962,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1547,Z2228⟩,⟨⟨Z466,Z3211,Z466,Z466⟩,⟨(R u70 Z1091 70),Z4031,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1679 65),Z2414⟩,⟨⟨Z616,Z3376,Z616,Z616⟩,⟨(R u121 Z1258 121),(R Z4100 u62 62),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1834,(R Z2593 u122 122)⟩,⟨⟨Z786,Z3895,Z786,Z786⟩,(R Z1424 u124 124),(R u71 Z1988 71),Z2729⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2863,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z989,Z3980,Z989,Z989⟩,Z1571,Z2262⟩,⟨⟨Z503,Z3256,Z503,Z503⟩,⟨(R u7 Z1127 7),(R Z4048 u26 26),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1736,Z2434⟩,⟨⟨(R u6 Z650 6),Z3441,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1320 u122 122),(R Z4117 u42 42),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1869,Z2629⟩,⟨⟨(R u65 Z835 65),Z3912,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1462,Z2022,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,Z3932,Z899,Z899⟩,Z1514,Z2063⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2905,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1027 u5 5),Z4000,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1612 u160 160),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z553 u140 140),Z3294,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1176,Z4069,Z1176,Z1176⟩,Z1775,(R Z2484 u110 110)⟩,⟨⟨(R u71 Z720 71),Z3598,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1368,(R Z4140 u50 50),Z1368,Z1368⟩,(R u6 Z1912 6),(R u60 Z2664 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z933,Z3950,Z933,Z933⟩,Z1534,Z2203⟩,⟨⟨(R Z417 u105 105),(R u121 Z3041 121),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1057,Z4018,Z1057,Z1057⟩,Z1635,Z2395⟩,⟨⟨Z578,Z3320,Z578,Z578⟩,⟨Z1207,Z4086,Z1207,Z1207⟩,(R Z1821 u164 164),Z2571⟩,⟨⟨Z758,Z3696,Z758,Z758⟩,⟨(R u60 Z1395 60),(R Z4160 u62 62),(R u60 Z1395 60),(R u60 Z1395 60)⟩,Z1958,(R Z2697 u124 124)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2846,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z976 u148 148),(R Z3966 u50 50),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1553,(R u60 Z2233 60)⟩,⟨⟨Z474,(R (R (R Z3234 u59 59) u61 61) u191 191),Z474,Z474⟩,⟨(R u70 Z1099 70),Z4035,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1693,Z2419⟩,⟨⟨Z625,Z3385,Z625,Z625⟩,⟨Z1297,Z4104,Z1297,Z1297⟩,Z1840,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨Z791,Z3900,Z791,Z791⟩,Z1428,(R u71 Z1997 71),Z2742⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z2881 u184 184),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z993,(R Z3984 u26 26),Z993,Z993⟩,Z1576,(R Z2272 u124 124)⟩,⟨⟨Z510,(R Z3260 u125 125),Z510,Z510⟩,⟨(R u71 Z1139 71),(R (R Z4052 u26 26) u42 42),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1744,Z2450⟩,⟨⟨(R u70 Z670 70),Z3472,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1328,(R Z4122 u42 42),Z1328,Z1328⟩,Z1879,Z2637⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z3916,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,(R Z1476 u125 125),Z2033,Z2786⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2810,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,Z3938,Z905,Z905⟩,Z1519,(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2909,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1035,Z4004,Z1035,Z1035⟩,Z1618,Z2382⟩,⟨⟨Z557,Z3304,Z557,Z557⟩,⟨Z1186,Z4073,Z1186,Z1186⟩,Z1783,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z727 71),Z3613,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1372,(R Z4145 u62 62),Z1372,Z1372⟩,(R u6 Z1920 6),Z2674⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z3954,Z942,Z942⟩,Z1538,Z2214⟩,⟨⟨Z450,(R u60 (R u58 Z3065 58) 60),Z450,Z450⟩,⟨(R u6 Z1069 6),Z4022,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1639,Z2401⟩,⟨⟨Z596,Z3327,Z596,Z596⟩,⟨Z1214,(R Z4091 u42 42),Z1214,Z1214⟩,Z1826,Z2579⟩,⟨⟨Z768,Z3756,Z768,Z768⟩,⟨Z1406,(R Z4167 u62 62),Z1406,Z1406⟩,(R u7 Z1968 7),Z2703⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2853,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,Z3970,Z980,Z980⟩,Z1562,(R u60 Z2243 60)⟩,⟨⟨Z481,Z3242,Z481,Z481⟩,⟨Z1105,Z4039,Z1105,Z1105⟩,Z1721,Z2424⟩,⟨⟨(R Z631 u69 69),Z3412,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1303,Z4108,Z1303,Z1303⟩,Z1847,(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3904,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,(R (R (R Z1451 u25 25) u61 61) u157 157),(R u71 Z2003 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2887,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z3988,Z998,Z998⟩,Z1582,Z2276⟩,⟨⟨Z521,(R u60 Z3269 60),Z521,Z521⟩,⟨(R u71 Z1148 71),(R (R Z4056 u26 26) u50 50),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1749,(R Z2461 u176 176)⟩,⟨⟨Z686,Z3495,Z686,Z686⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),Z4126,(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R (R Z1346 u25 25) u59 59) u155 155)⟩,Z1884,Z2642⟩,⟨⟨Z876,Z3920,Z876,Z876⟩,(R Z1480 u125 125),Z2039,Z2791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2797,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z886,(R Z3925 u50 50),Z886,Z886⟩,(R (R Z1507 u26 26) u62 62),Z2049⟩,⟨⟨(R u71 Z311 71),Z2896,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,(R Z3993 u42 42),Z1003,Z1003⟩,Z1587,(R (R (R Z2299 u41 41) u61 61) u173 173)⟩,⟨⟨Z527,Z3274,Z527,Z527⟩,⟨(R u71 Z1156 71),(R Z4062 u26 26),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1760,Z2470⟩,⟨⟨(R u7 Z700 7),Z3517,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1356,Z4132,Z1356,Z1356⟩,Z1895,Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2815,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z921,Z3943,Z921,Z921⟩,Z1526,Z2188⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R u121 Z2943 121),(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨Z1045,(R Z4011 u62 62),Z1045,Z1045⟩,Z1623,Z2387⟩,⟨⟨Z565,(R Z3312 u124 124),Z565,Z565⟩,⟨Z1193,(R Z4079 u42 42),Z1193,Z1193⟩,Z1795,(R u121 Z2528 121)⟩,⟨⟨Z739,Z3645,Z739,Z739⟩,⟨Z1381,(R (R Z4151 u50 50) u62 62),Z1381,Z1381⟩,(R u70 Z1935 70),Z2683⟩⟩,⟨⟨⟨Z162,Z2838,Z162,Z162⟩,⟨Z950,Z3959,Z950,Z950⟩,Z1544,Z2221⟩,⟨⟨Z459,(R (R (R Z3207 u110 110) u122 122) u125 125),Z459,Z459⟩,⟨(R u6 Z1077 6),Z4027,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1670 65),Z2411⟩,⟨⟨Z610,Z3372,Z610,Z610⟩,⟨(R u121 Z1252 121),Z4096,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1831,(R Z2589 u122 122)⟩,⟨⟨Z778,Z3854,Z778,Z778⟩,Z1415,(R u7 Z1977 7),(R (R (R Z2722 u49 49) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2858,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z985,Z3977,Z985,Z985⟩,Z1567,Z2256⟩,⟨⟨Z495,Z3247,Z495,Z495⟩,⟨(R u7 Z1120 7),Z4044,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1730,Z2431⟩,⟨⟨(R u6 Z644 6),Z3424,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1317 u122 122),(R Z4114 u42 42),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1852,Z2626⟩,⟨⟨(R u65 Z830 65),Z3909,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1457,Z2016,Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2803,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,Z3929,Z896,Z896⟩,Z1511,Z2060⟩,⟨⟨Z315,Z2902,Z315,Z315⟩,⟨Z1019,Z3997,Z1019,Z1019⟩,Z1607,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨(R Z550 u140 140),Z3284,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1170,(R Z4066 u42 42),Z1170,Z1170⟩,Z1772,Z2480⟩,⟨⟨(R Z709 u143 143),Z3545,(R Z709 u143 143),(R Z709 u143 143)⟩,⟨Z1360,Z4136,Z1360,Z1360⟩,(R Z1903 u69 69),(R u60 Z2655 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2820,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z928,(R Z3947 u26 26),Z928,Z928⟩,Z1531,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u65 Z405 65),(R u121 Z3038 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1054 u69 69),Z4015,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1632,Z2392⟩,⟨⟨Z574,Z3317,Z574,Z574⟩,⟨Z1200,(R Z4083 u50 50),Z1200,Z1200⟩,Z1799,Z2537⟩,⟨⟨Z751,Z3670,Z751,Z751⟩,⟨Z1392,(R Z4156 u62 62),Z1392,Z1392⟩,(R u70 Z1947 70),Z2692⟩⟩,⟨⟨⟨Z190,Z2843,Z190,Z190⟩,⟨(R Z973 u148 148),Z3963,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1549,(R u60 Z2229 60)⟩,⟨⟨Z468,Z3231,Z468,Z468⟩,⟨(R u70 Z1093 70),(R Z4032 u26 26),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1682 65),Z2415⟩,⟨⟨Z618,Z3380,Z618,Z618⟩,⟨(R u121 Z1260 121),Z4101,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1836,Z2594⟩,⟨⟨Z787,Z3896,Z787,Z787⟩,(R Z1425 u124 124),(R u71 Z1991 71),Z2730⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2869,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z3981,Z990,Z990⟩,Z1572,Z2264⟩,⟨⟨Z504,Z3257,Z504,Z504⟩,⟨(R u7 Z1129 7),(R Z4049 u26 26),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1741,Z2435⟩,⟨⟨(R u70 Z661 70),Z3443,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1321 u122 122),(R Z4118 u42 42),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1874 u5 5),Z2630⟩,⟨⟨(R u65 Z837 65),Z3913,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1465,Z2023,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2807,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z900,(R Z3935 u62 62),Z900,Z900⟩,Z1516,Z2158⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2906,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1031,(R Z4001 u50 50),Z1031,Z1031⟩,(R Z1613 u160 160),Z2331⟩,⟨⟨Z554,Z3298,Z554,Z554⟩,⟨Z1178,(R Z4070 u50 50),Z1178,Z1178⟩,Z1777,(R Z2485 u110 110)⟩,⟨⟨(R u71 Z721 71),Z3602,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1369,Z4141,Z1369,Z1369⟩,(R u6 Z1914 6),(R u60 Z2665 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2829,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z3951,Z935,Z935⟩,Z1535,Z2204⟩,⟨⟨Z421,(R Z3050 u124 124),Z421,Z421⟩,⟨(R u6 Z1060 6),Z4019,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1636,Z2396⟩,⟨⟨Z579,Z3321,Z579,Z579⟩,⟨Z1210,(R Z4088 u62 62),Z1210,Z1210⟩,(R Z1823 u164 164),Z2573⟩,⟨⟨Z760,Z3742,Z760,Z760⟩,⟨Z1402,Z4161,Z1402,Z1402⟩,(R u7 Z1962 7),(R Z2698 u124 124)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2847,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z977 u148 148),Z3967,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1555,(R u60 Z2240 60)⟩,⟨⟨Z477,(R (R Z3235 u61 61) u191 191),Z477,Z477⟩,⟨(R u70 Z1100 70),Z4036,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1694,Z2420⟩,⟨⟨(R Z627 u69 69),Z3386,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1298,Z4105,Z1298,Z1298⟩,Z1841,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨Z792,Z3901,Z792,Z792⟩,Z1442,(R u71 Z1999 71),Z2745⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z2883 u184 184),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z995,Z3985,Z995,Z995⟩,Z1578,(R Z2273 u124 124)⟩,⟨⟨Z512,(R Z3261 u125 125),Z512,Z512⟩,⟨(R u71 Z1142 71),(R Z4053 u26 26),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1745,(R Z2456 u176 176)⟩,⟨⟨(R u70 Z673 70),Z3488,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1339,Z4123,Z1339,Z1339⟩,Z1880,Z2638⟩,⟨⟨Z872,(R Z3917 u42 42),Z872,Z872⟩,(R Z1477 u125 125),Z2034,Z2787⟩⟩⟩,⟨⟨⟨⟨Z35,Z2811,Z35,Z35⟩,⟨Z907,Z3939,Z907,Z907⟩,Z1520,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2910,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1037,Z4005,Z1037,Z1037⟩,Z1619,Z2383⟩,⟨⟨Z559,Z3305,Z559,Z559⟩,⟨Z1187,(R Z4075 u62 62),Z1187,Z1187⟩,Z1784,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z729 71),Z3632,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1373,Z4146,Z1373,Z1373⟩,(R u6 Z1921 6),Z2676⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2834,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z945,Z3955,Z945,Z945⟩,Z1539,(R Z2217 u105 105)⟩,⟨⟨Z451,(R u60 (R u58 Z3067 58) 60),Z451,Z451⟩,⟨(R u6 Z1071 6),Z4023,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1640,Z2404⟩,⟨⟨Z599,Z3328,Z599,Z599⟩,⟨Z1215,Z4092,Z1215,Z1215⟩,Z1827,Z2580⟩,⟨⟨Z771,Z3757,Z771,Z771⟩,Z1407,(R u7 Z1971 7),Z2704⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2854,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,Z3971,Z981,Z981⟩,Z1563,Z2250⟩,⟨⟨Z484,Z3243,Z484,Z484⟩,⟨Z1110,Z4040,Z1110,Z1110⟩,Z1722,Z2425⟩,⟨⟨(R Z632 u69 69),Z3413,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1306,Z4109,Z1306,Z1306⟩,Z1848,Z2621⟩,⟨⟨(R u65 Z821 65),Z3905,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z2004 71),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2890,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,Z3989,Z999,Z999⟩,Z1583,Z2278⟩,⟨⟨Z522,(R u60 Z3270 60),Z522,Z522⟩,⟨(R u71 Z1150 71),(R Z4057 u26 26),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1751,Z2466⟩,⟨⟨(R u7 Z691 7),Z3498,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4127,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1886,Z2643⟩,⟨⟨Z878,Z3921,Z878,Z878⟩,Z1481,Z2042,Z2792⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
