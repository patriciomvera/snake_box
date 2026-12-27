import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2444671 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 9482770506747171700960) (lf 548899) (lf 548899)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (lf 129207314800843) (lf 66528037642313)) (node (node (lf 117108525670547) (lf 3359035) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288703145) (lf 138553095848026) (lf 106115288703145) (lf 106115288703145)) (lf 132506252353737) (lf 130307900350669)) (node (node (lf 1008911880453062800) (lf 3441003) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 106115691405495) (lf 104576584825608357357961242) (lf 13577312605488510992432)) (node (node (lf 128105521160357) (lf 1491079) (lf 128105521160357) (lf 128105521160357)) (lf 125907571876035) (lf 1144037465621381278) (lf 136904835801273))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 132504104607919) (lf 105565599039546) (lf 132504104607919) (lf 132504104607919)) (lf 7315628109) (lf 136905372803301)) (node (node (lf 102815008792731) (lf 3342661) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399583387) (lf 131956831289446) (lf 103916399583387) (lf 103916399583387)) (lf 12544200349672429731908) (lf 62129856929895)) (node (node (lf 99517145063587) (lf 3506547) (lf 99517145063587) (lf 99517145063587)) (lf 7084410014100092207262) (lf 51133398294605) (lf 9445818464107210014928)) (node (node (lf 102816082665643) (lf 12080783412) (lf 102816082665643) (lf 102816082665643)) (lf 6912794691) (lf 141302345490593) (lf 1711436586065559612))) (node (node (node (lf 1679517) (lf 3408153) (lf 1679517) (lf 1679517)) (node (lf 33538661834773) (lf 15302393920) (lf 33538661834773) (lf 33538661834773)) (lf 7449731147) (lf 1925227)) (node (node (lf 4093911069) (lf 3424597) (lf 4093911069) (lf 4093911069)) (lf 35738221977629) (lf 8120901717) (lf 132507192090855)) (node (node (lf 96218610196643) (lf 3441023) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744817) (lf 123709890977949) (lf 13651140118577370775602)) (node (node (lf 7315234859) (lf 16107315312) (lf 7315234859) (lf 7315234859)) (lf 99135754527523827993837576) (lf 15906709733) (lf 14093884496544365527102))) (node (node (node (lf 927837191354318982) (lf 3408169) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 35737953542185) (lf 139651399532616) (lf 35737953542185) (lf 35737953542185)) (lf 1712209) (lf 1071986469458493610)) (node (node (lf 12819112095) (lf 3342687) (lf 12819112095) (lf 12819112095)) (lf 106115557138605) (lf 8120967257) (lf 9372026984762366017742)) (node (node (lf 57727649128487) (lf 15033475168) (lf 57727649128487) (lf 57727649128487)) (lf 6644342851) (lf 6510338127) (lf 1040503)) (node (node (lf 3288719403) (lf 128654135607336) (lf 3288719403) (lf 3288719403)) (lf 50032947060803) (lf 131407277777095) (lf 141304359002305)))) (node (node (node (node (lf 1597573) (lf 9482770504547611443392) (lf 1597573) (lf 1597573)) (node (lf 62125695688745) (lf 12886392896) (lf 62125695688745) (lf 62125695688745)) (lf 1053962173398221003) (lf 13282196226605860044872)) (node (node (lf 270357) (lf 3277117) (lf 270357) (lf 270357)) (node (lf 1116994424628740264) (lf 128657893703776) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 8855446076609906933904) (lf 139104396091621)) (node (node (lf 2886000675) (lf 3285391) (lf 2886000675) (lf 2886000675)) (lf 106115691372719) (lf 122610379350171) (lf 141303419363565)) (node (node (lf 6789194545579406164104) (lf 14228185172) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747322053) (lf 53332690018337) (lf 8389615707))) (node (node (node (lf 1368199) (lf 3178765) (lf 1368199) (lf 1368199)) (node (lf 132504104607913) (lf 123157785346106) (lf 132504104607913) (lf 132504104607913)) (lf 15906480331) (lf 136904835899561)) (node (node (lf 120409073885339) (lf 3424585) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844155546) (lf 131957099724906) (lf 855787295844155546) (lf 855787295844155546)) (lf 12544200349672429617172) (lf 69826572574823)) (node (node (lf 125905692598437) (lf 3187075) (lf 125905692598437) (lf 125905692598437)) (lf 9371810785588483047582) (lf 68725718605853) (lf 9445818464106941382832)) (node (node (lf 129205167038635) (lf 13422362641) (lf 129205167038635) (lf 129205167038635)) (lf 127007083520195) (lf 123709622460577) (lf 17249050861))) (node (node (node (lf 647185) (lf 3162395) (lf 647185) (lf 647185)) (node (lf 11363464594523139899412) (lf 136352327729216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 100949364644900102929465414) (lf 59930565173291)) (node (node (lf 6241624093) (lf 3408215) (lf 6241624093) (lf 6241624093)) (lf 68723570810925) (lf 794713) (lf 140203907735783)) (node (node (lf 127005338443943) (lf 11274616837) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728441) (lf 139103053766861) (lf 2039989)) (node (node (lf 11879686315) (lf 17046683665) (lf 11879686315) (lf 11879686315)) (lf 119311039013063) (lf 128108474179749) (lf 141304358887615))) (node (node (node (lf 663569) (lf 3162411) (lf 663569) (lf 663569)) (node (lf 66524279119913) (lf 126458065109076) (lf 66524279119913) (lf 66524279119913)) (lf 62128917192781) (lf 68727060930667)) (node (node (lf 14966841503) (lf 3473761) (lf 14966841503) (lf 14966841503)) (lf 7084401006900703232156) (lf 136903762026697) (lf 9372026984762097385646)) (node (node (lf 89464347826477860678565896) (lf 15436128358) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13356277955) (lf 8523604059) (lf 66528373178424)) (node (node (lf 4228243499) (lf 139649252048936) (lf 4228243499) (lf 4228243499)) (lf 58829174300739) (lf 130857454854342) (lf 141304358904033)))) (node (node (node (node (lf 1335443) (lf 3195139) (lf 1335443) (lf 1335443)) (node (lf 62126769446953) (lf 15033876576) (lf 62126769446953) (lf 62126769446953)) (lf 5167996997) (lf 128108608659657)) (node (node (lf 466977) (lf 3408193) (lf 466977) (lf 466977)) (node (lf 34638710399019) (lf 139653010145376) (lf 34638710399019) (lf 34638710399019)) (lf 5704933443) (lf 139104396091565)) (node (node (lf 11476967587) (lf 3441009) (lf 11476967587) (lf 11476967587)) (lf 140200686117023) (lf 122060556427418) (lf 132507192074449)) (node (node (lf 8560118009301034123400) (lf 15704580202) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7822338331541218279556) (lf 12986944728738332016672) (lf 8523833403))) (node (node (node (lf 900799099506311300) (lf 3293453) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8855301943827363070096) (lf 131953878499386) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14832738501) (lf 132506789159081)) (node (node (lf 120409073868947) (lf 3342667) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738222026805) (lf 136355548954736) (lf 35738222026805) (lf 35738222026805)) (lf 121510330671253) (lf 69826572574767)) (node (node (lf 8412526037914533249156) (lf 3416479) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11806208975238779568160) (lf 68725987057741) (lf 974931)) (node (node (lf 129205167022243) (lf 14630469649) (lf 129205167022243) (lf 129205167022243)) (lf 1035937878814244998) (lf 9445746397716005126304) (lf 141304224522429))) (node (node (node (lf 1433745) (lf 3178785) (lf 1433745) (lf 1433745)) (node (lf 846777897163456660) (lf 119860189937736) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040730831) (lf 109412288176133265261609002)) (node (node (lf 14832345243) (lf 3359067) (lf 14832345243) (lf 14832345243)) (lf 106115557187757) (lf 53332287332425) (lf 140203907735727)) (node (node (lf 127005875298467) (lf 1491077) (lf 127005875298467) (lf 127005875298467)) (lf 7121298999747529801888) (lf 123709890928797) (lf 1876181)) (node (node (lf 11879686309) (lf 102265856147496) (lf 11879686309) (lf 11879686309)) (lf 128106595131529) (lf 57731273482311) (lf 140754603065534))) (node (node (node (lf 1712273) (lf 3309873) (lf 1712273) (lf 1712273)) (node (lf 8120705081) (lf 138552693194836) (lf 8120705081) (lf 8120705081)) (lf 101553901350691461298487312) (lf 68727060930605)) (node (node (lf 53330676293661) (lf 3408231) (lf 53330676293661) (lf 53330676293661)) (lf 9298010295745849426076) (lf 136354006204616) (lf 62129856946257)) (node (node (lf 128104447402149) (lf 16643981317) (lf 128104447402149) (lf 128104447402149)) (lf 1613893) (lf 123710025195727) (lf 66527433523256)) (node (node (lf 11879702699) (lf 109963242962996) (lf 11879702699) (lf 11879702699)) (lf 113813212455107) (lf 130857387475110) (lf 141304224751809)))) (node (node (node (node (lf 172037) (lf 3326211) (lf 172037) (lf 172037)) (node (lf 106114751783085) (lf 16107618416) (lf 106114751783085) (lf 106114751783085)) (lf 6241787981) (lf 132506789404841)) (node (node (lf 50031738724379) (lf 3391811) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178115550791936065562) (lf 16644866168) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1744981) (lf 9298240007368015970476)) (node (node (lf 29139809902627) (lf 3359091) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866543) (lf 1810525) (lf 132507057660081)) (node (node (lf 58827831894059) (lf 17046757502) (lf 58827831894059) (lf 58827831894059)) (lf 8412670172896167501956) (lf 123710025212065) (lf 2072701))) (node (node (node (lf 9887797121271134814212) (lf 3244303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1378133375302656034) (lf 109964048269376) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 1695823) (lf 8855486620552901755048)) (node (node (lf 2214830107) (lf 3211601) (lf 2214830107) (lf 2214830107)) (node (lf 68723570860085) (lf 139654620758136) (lf 68723570860085) (lf 68723570860085)) (lf 12618104422856315781190) (lf 69826438324303)) (node (node (lf 56627600613411) (lf 3539325) (lf 56627600613411) (lf 56627600613411)) (lf 106115691389105) (lf 105180088500219139439820828) (lf 1007667)) (node (node (lf 1053944578930204834) (lf 1867921) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 44535120453701) (lf 6913024067) (lf 69826438225983))) (node (node (node (lf 1695879) (lf 3309861) (lf 1695879) (lf 1695879)) (node (lf 12349530278) (lf 128656283091016) (lf 12349530278) (lf 12349530278)) (lf 14966972615) (lf 130307900137643)) (node (node (lf 14832345237) (lf 3277149) (lf 14832345237) (lf 14832345237)) (lf 103916399665309) (lf 5973385289) (lf 140203773485263)) (node (node (lf 8486322024707362447494) (lf 14227767301) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9445602264933327044768) (lf 9298167940976408625308) (lf 8523817079)) (node (node (lf 15906218149) (lf 119858042454056) (lf 15906218149) (lf 15906218149)) (lf 8560262138234951729288) (lf 108203214782563847118798886) (lf 140203706269886))) (node (node (node (lf 3557007381) (lf 3424565) (lf 3557007381) (lf 3557007381)) (node (lf 136901614297269) (lf 126458467762266) (lf 136901614297269) (lf 136901614297269)) (lf 132506252353743) (lf 139104396091627)) (node (node (lf 123708011454621) (lf 3228009) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956091) (lf 52233044189211) (lf 62129722695761)) (node (node (lf 101716168335497) (lf 17046683653) (lf 101716168335497) (lf 101716168335497)) (lf 11953832472922519257092) (lf 140202833862815) (lf 16712016057)) (node (node (lf 11745452199) (lf 15302295604) (lf 11745452199) (lf 11745452199)) (lf 129206375243971) (lf 62129454243881) (lf 141303956250849))))) (node (node (node (node (node (lf 141841429446660) (lf 9482770506747171700928) (lf 141841429446660) (lf 141841429446660)) (node (lf 16040583343) (lf 138550545711156) (lf 16040583343) (lf 16040583343)) (lf 129207314768067) (lf 66528037642281)) (node (node (lf 810733704834072708) (lf 3391803) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184565) (lf 139652607492186) (lf 136902151184565) (lf 136902151184565)) (lf 8265082710607389065360) (lf 130307900350637)) (node (node (lf 1335331) (lf 3457387) (lf 1335331) (lf 1335331)) (lf 106115691405487) (lf 104576584816600607743361050) (lf 13577312605488510795824)) (node (node (lf 128104447385737) (lf 12483354682) (lf 128104447385737) (lf 128104447385737)) (lf 117111747289283) (lf 1144036915530023070) (lf 1153058409375531192))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 106114751766697) (lf 109963645616186) (lf 106114751766697) (lf 106114751766697)) (lf 14027432139) (lf 132506789388489)) (node (node (lf 120407194837147) (lf 3162439) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911211163) (lf 136354877866086) (lf 105015911211163) (lf 105015911211163)) (lf 12544200349672429731860) (lf 69826572574827)) (node (node (lf 125905424130211) (lf 3539315) (lf 125905424130211) (lf 125905424130211)) (lf 9371810785588751548590) (lf 68725718605909) (lf 9445818464107210014896)) (node (node (lf 129204361732267) (lf 1490961) (lf 129204361732267) (lf 129204361732267)) (lf 6912860231) (lf 123709890961569) (lf 14020088513050138345532))) (node (node (node (lf 1679533) (lf 3424537) (lf 1679533) (lf 1679533)) (node (lf 11363464596172608782372) (lf 126456722931776) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6375989319) (lf 61030211084387)) (node (node (lf 6241394717) (lf 3490133) (lf 6241394717) (lf 6241394717)) (lf 68723839311925) (lf 729173) (lf 140203907735787)) (node (node (lf 100616656707747) (lf 3473791) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744801) (lf 121510733455565) (lf 2072825)) (node (node (lf 7315267629) (lf 16643981329) (lf 7315267629) (lf 7315267629)) (lf 99135754527527676485877768) (lf 130307766132933) (lf 14093884494345342271550))) (node (node (node (lf 139273) (lf 3424553) (lf 139273) (lf 139273)) (node (lf 4362543157) (lf 119860995244116) (lf 4362543157) (lf 4362543157)) (lf 62127843434569) (lf 129758144315562)) (node (node (lf 14966595743) (lf 3375457) (lf 14966595743) (lf 14966595743)) (lf 106115557138589) (lf 8120901705) (lf 9372026984762366017710)) (node (node (lf 57728185999399) (lf 1867781) (lf 57728185999399) (lf 57728185999399)) (lf 6644359235) (lf 8523620447) (lf 974951)) (node (node (lf 4228259887) (lf 131952670539816) (lf 4228259887) (lf 4228259887)) (lf 58829040083011) (lf 131407277777063) (lf 141304358969585)))) (node (node (node (node (lf 1204359) (lf 9482761497348356702400) (lf 1204359) (lf 1204359)) (node (lf 62126769446959) (lf 13423263816) (lf 62126769446959) (lf 62126769446959)) (lf 1053962173398212802) (lf 13282196226605859799080)) (node (node (lf 172041) (lf 3277119) (lf 172041) (lf 172041)) (node (lf 1116998273120764072) (lf 131956428636256) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 8855446076609772716176) (lf 132507057823949)) (node (node (lf 3422871587) (lf 3309935) (lf 3422871587) (lf 3422871587)) (lf 106115691372703) (lf 121510733373595) (lf 132507192107217)) (node (node (lf 8560118009301034123428) (lf 15033491552) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840344261) (lf 12986944728738600517712) (lf 8389615675))) (node (node (node (lf 1630343) (lf 3195149) (lf 1630343) (lf 1630343)) (node (lf 7084346957107568115856) (lf 15302344762) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14027432133) (lf 128108474212521)) (node (node (lf 102815008776339) (lf 3457353) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366643761306) (lf 136355146301546) (lf 103366643761306) (lf 103366643761306)) (lf 14564368581) (lf 62129856897103)) (node (node (lf 125906229469349) (lf 3219847) (lf 125906229469349) (lf 125906229469349)) (lf 9371806279240076607646) (lf 53332555767885) (lf 9445818463007429755056)) (node (node (lf 102816082649251) (lf 13422960712) (lf 102816082649251) (lf 102816082649251)) (lf 127007486189767) (lf 9445746397716005191888) (lf 17249050845))) (node (node (node (lf 647215) (lf 3195163) (lf 647215) (lf 647215)) (node (lf 11363464596172608667668) (lf 138551351017536) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448523) (lf 61030076801099)) (node (node (lf 10805813403) (lf 3424599) (lf 10805813403) (lf 10805813403)) (lf 68723570810909) (lf 8120901705) (lf 132507192058063)) (node (node (lf 127005875314855) (lf 11275378728) (lf 127005875314855) (lf 127005875314855)) (lf 106115557105825) (lf 139103053766813) (lf 2072805)) (node (node (lf 11611234469) (lf 17046839422) (lf 11611234469) (lf 11611234469)) (lf 119310502125705) (lf 15906676933) (lf 141304358756543))) (node (node (node (lf 1187977) (lf 3195179) (lf 1187977) (lf 1187977)) (node (lf 8120639541) (lf 128657088397396) (lf 8120639541) (lf 8120639541)) (lf 62128917192777) (lf 68726792478797)) (node (node (lf 999903581619609754) (lf 3490145) (lf 999903581619609754) (lf 999903581619609754)) (lf 9298023808194401697964) (lf 136904298930377) (lf 9372022478413690945710)) (node (node (lf 97318121824421) (lf 15704342533) (lf 97318121824421) (lf 97318121824421)) (lf 13624713411) (lf 69825364451407) (lf 66528373047352)) (node (node (lf 7449468971) (lf 12215287860) (lf 7449468971) (lf 7449468971)) (lf 58829979639883) (lf 130857454854310) (lf 141304358904001)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 91880723694654925561987088) (lf 1867958) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6241755211) (lf 128108608659625)) (node (node (lf 2214764553) (lf 3440961) (lf 2214764553) (lf 2214764553)) (node (lf 33539064487979) (lf 15436906598) (lf 33539064487979) (lf 33539064487979)) (lf 745555) (lf 9298240007368016167116)) (node (node (lf 11476983971) (lf 3457393) (lf 11476983971) (lf 11476983971)) (lf 105015911309487) (lf 999920078253801626) (lf 132507192074417)) (node (node (lf 8560118009301034107016) (lf 16107233392) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412634141899923931268) (lf 12986944727638820388896) (lf 8255266907))) (node (node (node (lf 237585) (lf 3326221) (lf 237585) (lf 237585)) (node (lf 3959857203) (lf 136351925076026) (lf 3959857203) (lf 3959857203)) (lf 15906480325) (lf 136904835670185)) (node (node (lf 837756402579759250) (lf 3457359) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311931) (lf 138554572243056) (lf 68723839311931) (lf 68723839311931)) (lf 14295802005) (lf 69826438324327)) (node (node (lf 8412526040113556504708) (lf 3441021) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11806208975238511067168) (lf 68725987057693) (lf 974899)) (node (node (lf 837765199746654370) (lf 15033171985) (lf 837765199746654370) (lf 837765199746654370)) (lf 1035941177416278150) (lf 9445746397715736690848) (lf 16980484285))) (node (node (node (lf 1695889) (lf 3211553) (lf 1695889) (lf 1695889)) (node (lf 105015777091751) (lf 123158724870216) (lf 105015777091751) (lf 105015777091751)) (lf 13893198023) (lf 109412288176132714901618730)) (node (node (lf 12684894365) (lf 3391835) (lf 12684894365) (lf 12684894365)) (lf 106115557187741) (lf 66526963769429) (lf 140203773485287)) (node (node (lf 127005875364007) (lf 12483338298) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933595545776) (lf 139103322218701) (lf 1876149)) (node (node (lf 12685025453) (lf 105564391079976) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443769540) (lf 61029942616135) (lf 140754602934462))) (node (node (node (lf 10403094675) (lf 3162419) (lf 10403094675) (lf 10403094675)) (node (lf 8120639529) (lf 139652204838996) (lf 8120639529) (lf 8120639529)) (lf 114912858317001) (lf 13429734148749316948012)) (node (node (lf 6510092321) (lf 3424615) (lf 6510092321) (lf 6510092321)) (lf 9298023808193998979228) (lf 136354476007624) (lf 62129856946225)) (node (node (lf 101716705222823) (lf 16644087928) (lf 101716705222823) (lf 101716705222823)) (lf 46734143692867) (lf 140202833862875) (lf 17249018089)) (node (node (lf 11879702695) (lf 116560312827956) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 1908841) (lf 141304224686305)))) (node (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 132503030849709) (lf 16644489336) (lf 132503030849709) (lf 132503030849709)) (lf 7315529805) (lf 136904835915977)) (node (node (lf 155035032059931) (lf 3178821) (lf 155035032059931) (lf 155035032059931)) (node (lf 94905178124557991190806554) (lf 16913301628) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 51132995624981) (lf 9298226494919463764140)) (node (node (lf 29140078370853) (lf 3391859) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866527) (lf 53332555817045) (lf 141303419314385)) (node (node (lf 58827831861283) (lf 11274616849) (lf 58827831861283) (lf 58827831861283)) (lf 1630279) (lf 141302345490649) (lf 68726792364093))) (node (node (node (lf 1417361) (lf 3260687) (lf 1417361) (lf 1417361)) (node (lf 1482805) (lf 116561118134336) (lf 1482805) (lf 1482805)) (lf 5436465223) (lf 9150634525732254580904)) (node (node (lf 1946378261) (lf 3342673) (lf 1946378261) (lf 1946378261)) (node (lf 68723570860077) (lf 139654889193596) (lf 68723570860077) (lf 68723570860077)) (lf 1777753) (lf 69826438324271)) (node (node (lf 56628003282983) (lf 3359103) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389089) (lf 123709890978005) (lf 811091)) (node (node (lf 1053944579064422562) (lf 15435874321) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 57729259987013) (lf 6913024035) (lf 14093884496544902529118))) (node (node (node (lf 1433759) (lf 3211559) (lf 1433759) (lf 1433759)) (node (lf 104465954168998) (lf 131954818023496) (lf 104465954168998) (lf 104465954168998)) (lf 16040714439) (lf 131407411765419)) (node (node (lf 14832607389) (lf 3211615) (lf 14832607389) (lf 14832607389)) (lf 139100906021045) (lf 8120901717) (lf 140203773485231)) (node (node (lf 8486322024707295297670) (lf 14228168788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602263833815416992) (lf 1826911) (lf 8121147495)) (node (node (lf 15906349229) (lf 123156577386536) (lf 15906349229) (lf 15906349229)) (lf 8560262142083443769480) (lf 108203214755541699262988326) (lf 141304359002361))) (node (node (node (lf 5704491029) (lf 3473717) (lf 5704491029) (lf 5704491029)) (node (lf 106115288719529) (lf 128657491050586) (lf 106115288719529) (lf 106115288719529)) (lf 123709085556937) (lf 132507057873101)) (node (node (lf 864779649745649808) (lf 3309929) (lf 864779649745649808) (lf 864779649745649808)) (lf 69823350956079) (lf 51133398278171) (lf 62129722695729)) (node (node (lf 128105521160359) (lf 17046741118) (lf 128105521160359) (lf 128105521160359)) (lf 11953868503918561476612) (lf 140202699612367) (lf 16711884985)) (node (node (lf 12819226795) (lf 126455917625396) (lf 12819226795) (lf 12819226795)) (lf 129207314784459) (lf 66527500755017) (lf 141303956250817))))) (node (node (node (node (node (lf 1204357) (lf 9482770506747171569856) (lf 1204357) (lf 1204357)) (node (lf 8781505959783715651750) (lf 139650057355316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 981897982156300482) (lf 62129453998121)) (node (node (lf 954848892909928580) (lf 3440955) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184553) (lf 15302656096) (lf 136902151184553) (lf 136902151184553)) (lf 8855378520966094717072) (lf 139104127639757)) (node (node (lf 2885984291) (lf 3309933) (lf 2885984291) (lf 2885984291)) (lf 106115691405471) (lf 104576584825607806998102042) (lf 13577312605488242360368)) (node (node (lf 101716705222793) (lf 12886007872) (lf 101716705222793) (lf 101716705222793)) (lf 125907840311491) (lf 1843297) (lf 8523849851))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 132503030833321) (lf 116560715481146) (lf 132503030833321) (lf 132503030833321)) (lf 13758980293) (lf 132506789388457)) (node (node (lf 102814874558611) (lf 3375433) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466222637226) (lf 138553901154406) (lf 104466222637226) (lf 104466222637226)) (lf 12544182333624451366932) (lf 62129856929871)) (node (node (lf 125905692565667) (lf 3252619) (lf 125905692565667) (lf 125905692565667)) (lf 9371810785588751548574) (lf 51133398294557) (lf 8892402629997261095088)) (node (node (lf 102815948431523) (lf 1491089) (lf 102815948431523) (lf 102815948431523)) (lf 12027736546106405347394) (lf 141302345474257) (lf 14020088513050138345532))) (node (node (node (lf 918828892453732484) (lf 3490073) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11363464596172608782356) (lf 128655746220096) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449731143) (lf 61030211084363)) (node (node (lf 4093878293) (lf 3539285) (lf 4093878293) (lf 4093878293)) (lf 68723839311917) (lf 6510288969) (lf 132507192090831)) (node (node (lf 127004935774371) (lf 3506559) (lf 127004935774371) (lf 127004935774371)) (lf 106115557171377) (lf 139103053766869) (lf 2040037)) (node (node (lf 7315234853) (lf 16644186232) (lf 7315234853) (lf 7315234853)) (lf 114912455614661) (lf 15638241477) (lf 115457101795695841518534718))) (node (node (node (lf 270353) (lf 3457321) (lf 270353) (lf 270353)) (node (lf 66524816023605) (lf 123159530176596) (lf 66524816023605) (lf 66524816023605)) (lf 62128917192783) (lf 130857655943338)) (node (node (lf 12819095707) (lf 3408225) (lf 12819095707) (lf 12819095707)) (lf 139101174472877) (lf 123709622493385) (lf 8855513644349823500462)) (node (node (lf 89464347826477860678582308) (lf 1867909) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 6644392003) (lf 69825498701903) (lf 2039929)) (node (node (lf 7449485359) (lf 136350717116456) (lf 7449485359) (lf 7449485359)) (lf 58829979623499) (lf 128108608413863) (lf 141304358969569)))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 1335431) (lf 1335431)) (node (lf 62125695672361) (lf 14228570196) (lf 62125695672361) (lf 62125695672361)) (lf 1679437) (lf 132506789404901)) (node (node (lf 466965) (lf 3350935) (lf 466965) (lf 466965)) (node (lf 1531963) (lf 136354475212896) (lf 1531963) (lf 1531963)) (lf 696403) (lf 132507057823917)) (node (node (lf 6644129827) (lf 3375473) (lf 6644129827) (lf 6644129827)) (lf 140200686117047) (lf 122610245001371) (lf 132507192107185)) (node (node (lf 8560081976655523119240) (lf 1867911) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377215173) (lf 12986944728738600517664) (lf 8523833451))) (node (node (node (lf 4899282953) (lf 3244301) (lf 4899282953) (lf 4899282953)) (node (lf 8855234388183685070992) (lf 126456320278586) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832771277) (lf 136905372803273)) (node (node (lf 120407194820755) (lf 3490121) (lf 120407194820755) (lf 120407194820755)) (node (lf 104466155389082) (lf 138554169589866) (lf 104466155389082) (lf 104466155389082)) (lf 14564368533) (lf 62129856897071)) (node (node (lf 6641602578041397330052) (lf 3375485) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1581121) (lf 68725987057749) (lf 1007735)) (node (node (lf 129204361715875) (lf 14227767313) (lf 129204361715875) (lf 129204361715875)) (lf 127007486173379) (lf 8302034753247350751392) (lf 17249050813))) (node (node (node (lf 148439304618000) (lf 3244315) (lf 148439304618000) (lf 148439304618000)) (node (lf 12685090997) (lf 139650862661696) (lf 12685090997) (lf 12685090997)) (lf 14027448519) (lf 58830516477995)) (node (node (lf 10537361557) (lf 3473751) (lf 10537361557) (lf 10537361557)) (lf 95507501207548606221221916) (lf 729161) (lf 132507192058031)) (node (node (lf 100617059360931) (lf 12080021509) (lf 100617059360931) (lf 100617059360931)) (lf 141300197728417) (lf 123709890928845) (lf 2072789)) (node (node (lf 12684992683) (lf 98967321215016) (lf 12684992683) (lf 12684992683)) (lf 128107132035269) (lf 1062977070777794724) (lf 140203773386943))) (node (node (node (lf 1319057) (lf 3244331) (lf 1319057) (lf 1319057)) (node (lf 4362543145) (lf 131955623329876) (lf 4362543145) (lf 4362543145)) (lf 101553310987325458780586000) (lf 68726792478765)) (node (node (lf 1318945) (lf 3514795) (lf 1318945) (lf 1318945)) (lf 9298023808194401697948) (lf 123159866671304) (lf 1974385)) (node (node (lf 101716168335525) (lf 15704563818) (lf 101716168335525) (lf 101716168335525)) (lf 13624729795) (lf 8523604047) (lf 545000433077911608)) (node (node (lf 4228243495) (lf 102266661453876) (lf 4228243495) (lf 4228243495)) (lf 58829979607107) (lf 1071984270166769830) (lf 141304358772929)))) (node (node (node (node (lf 1597603) (lf 3227907) (lf 1597603) (lf 1597603)) (node (lf 91882494649641645491191824) (lf 15436529766) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 7315497035) (lf 136905372803303)) (node (node (lf 10330573028833030733832) (lf 3522881) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 94905178124558541550665770) (lf 15705342058) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 680003) (lf 9298240007368016167084)) (node (node (lf 93469629776035) (lf 3482023) (lf 93469629776035) (lf 93469629776035)) (lf 105015911309471) (lf 120960977551514) (lf 132507191877809)) (node (node (lf 1400875) (lf 16644104312) (lf 1400875) (lf 1400875)) (lf 8412670170696942895236) (lf 123710025212113) (lf 8255266875))) (node (node (node (lf 368657) (lf 3162383) (lf 368657) (lf 368657)) (node (lf 3557187619) (lf 138550948364346) (lf 3557187619) (lf 3557187619)) (lf 15906611405) (lf 9150666052579048063176)) (node (node (lf 981871590655615122) (lf 3490127) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33539064504365) (lf 139654083887216) (lf 33539064504365) (lf 33539064504365)) (lf 990910679573102740) (lf 61030076833871)) (node (node (lf 8412526040113757855876) (lf 3473789) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11806208974138999439392) (lf 68725718556749) (lf 1007715)) (node (node (lf 1053937981860438178) (lf 15033573472) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1035941177349128326) (lf 9445746396616225063072) (lf 1153060608667254972))) (node (node (node (lf 1302663) (lf 3195173) (lf 1302663) (lf 1302663)) (node (lf 104465954168998) (lf 15302459464) (lf 104465954168998) (lf 104465954168998)) (lf 14966972619) (lf 131407546245323)) (node (node (lf 14832378013) (lf 3440987) (lf 14832378013) (lf 14832378013)) (lf 139101174472891) (lf 6510288981) (lf 131407411994831)) (node (node (lf 6715398561535624495238) (lf 12885991488) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9445602264933595545760) (lf 139103322218653) (lf 1745077)) (node (node (lf 15906250925) (lf 109962437656616) (lf 15906250925) (lf 15906250925)) (lf 7969930299079227113608) (lf 61029808365639) (lf 1153061708313116862))) (node (node (node (lf 10335977619) (lf 3375413) (lf 10335977619) (lf 10335977619)) (node (lf 106115288719541) (lf 123159932829786) (lf 106115288719541) (lf 106115288719541)) (lf 123709085573321) (lf 13429788193594314162220)) (node (node (lf 10625756967207516209168) (lf 3457383) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 1564735) (lf 1794139) (lf 62129856913489)) (node (node (lf 97318121824393) (lf 16912449541) (lf 97318121824393) (lf 97318121824393)) (lf 46734412128323) (lf 123710025195679) (lf 17249018041)) (node (node (lf 12819243183) (lf 119858847760436) (lf 12819243183) (lf 12819243183)) (lf 129206509478091) (lf 66528037642343) (lf 141304224686273)))) (node (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 106114751783081) (lf 16912924796) (lf 106114751783081) (lf 106114751783081)) (lf 6241755205) (lf 136904835915945)) (node (node (lf 155037179543579) (lf 3195205) (lf 155037179543579) (lf 155037179543579)) (node (lf 105016045559979) (lf 17047519358) (lf 105016045559979) (lf 105016045559979)) (lf 51133264076869) (lf 9298240007367613317292)) (node (node (lf 10773096719422698307588) (lf 3424627) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 140200551833775) (lf 68725987057755) (lf 141303419314353)) (node (node (lf 10994520702001000833058) (lf 11275477032) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5302198343) (lf 141302345490641) (lf 1711436586065690716))) (node (node (node (lf 1679505) (lf 3293455) (lf 1679505) (lf 1679505)) (node (lf 33538930286643) (lf 119859653066816) (lf 33538930286643) (lf 33538930286643)) (lf 6376005711) (lf 9150666052579047833768)) (node (node (lf 4093878299) (lf 3375445) (lf 4093878299) (lf 4093878299)) (lf 68723570860061) (lf 6510288981) (lf 69826438291535)) (node (node (lf 1324083581899038754) (lf 3383707) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 141300197744825) (lf 123709890977997) (lf 811059)) (node (node (lf 1417261) (lf 15436226662) (lf 1417261) (lf 1417261)) (lf 48933703852103) (lf 7181459523) (lf 14093884496544902529086))) (node (node (node (lf 1695903) (lf 3227943) (lf 1695903) (lf 1695903)) (node (lf 12752183462) (lf 136352864600136) (lf 12752183462) (lf 12752183462)) (lf 16040845519) (lf 130857723322570)) (node (node (lf 8117414157133615939732) (lf 3277151) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021037) (lf 66526963769417) (lf 140203773452495)) (node (node (lf 1384489) (lf 14630469637) (lf 1384489) (lf 1384489)) (lf 4765294659) (lf 6510338139) (lf 991351)) (node (node (lf 8707709976289488486564) (lf 15302197288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443753096) (lf 108203214782563847118569510) (lf 141304359002353))) (node (node (node (lf 5704687637) (lf 3506485) (lf 5704687637) (lf 5704687637)) (node (lf 136902151184567) (lf 131956025983066) (lf 136902151184567) (lf 136902151184567)) (lf 132505178579145) (lf 132507057873069)) (node (node (lf 1008894837821505680) (lf 3359083) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 69823216705583) (lf 52232909905995) (lf 62129722499121)) (node (node (lf 128104447402121) (lf 11275395112) (lf 128104447402121) (lf 128104447402121)) (lf 112713432342723) (lf 140202699612319) (lf 141303956185305)) (node (node (lf 16040452267) (lf 128654940913716) (lf 16040452267) (lf 16040452267)) (lf 120410416439491) (lf 66527500754985) (lf 141303956119745))))) (node (node (node (node (node (lf 1335429) (lf 9482770506746634698944) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 12483739706) (lf 1450033) (lf 1450033)) (lf 1053955576194228418) (lf 66527500509225)) (node (node (lf 954862087519248516) (lf 3522875) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 864792845495992488) (lf 126458870415456) (lf 864792845495992488) (lf 864792845495992488)) (lf 8855446076609906966672) (lf 139104127639725)) (node (node (lf 6644080675) (lf 3342701) (lf 6644080675) (lf 6644080675)) (lf 140200686117051) (lf 122610379350219) (lf 13577312604388730732592)) (node (node (lf 128105521225897) (lf 13422878792) (lf 128105521225897) (lf 128105521225897)) (lf 125908377182403) (lf 53332690051161) (lf 8389615723))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (node (lf 132504104607917) (lf 119859250413626) (lf 132504104607917) (lf 132504104607917)) (lf 14832738507) (lf 136904835899593)) (node (node (lf 120407060603027) (lf 3408201) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466222637210) (lf 139653412798566) (lf 104466222637210) (lf 104466222637210)) (lf 12544200348022960848916) (lf 62129856929839)) (node (node (lf 99517413531813) (lf 3449251) (lf 99517413531813) (lf 99517413531813)) (lf 9371810785588751483038) (lf 68725718605901) (lf 9445818464107209818288)) (node (node (lf 129204227498147) (lf 12886089792) (lf 129204227498147) (lf 129204227498147)) (lf 113812943986883) (lf 123709890896033) (lf 1711436585126035516))) (node (node (node (lf 385041) (lf 3522841) (lf 385041) (lf 385041)) (node (lf 11363446580124630417428) (lf 131954281152576) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449862223) (lf 61030211084331)) (node (node (lf 6241361941) (lf 3359063) (lf 6241361941) (lf 6241361941)) (lf 68723839311901) (lf 8120967257) (lf 132507192090799)) (node (node (lf 100617059377319) (lf 3539327) (lf 100617059377319) (lf 100617059377319)) (lf 106115557171361) (lf 121510733455517) (lf 2040021)) (node (node (lf 7315365933) (lf 16912449553) (lf 7315365933) (lf 7315365933)) (lf 128106595147973) (lf 15638241445) (lf 141304358887647))) (node (node (node (lf 401425) (lf 3522857) (lf 401425) (lf 401425)) (node (lf 3825639465) (lf 15302557780) (lf 3825639465) (lf 3825639465)) (lf 53331750395977) (lf 1941613)) (node (node (lf 14966579355) (lf 3440993) (lf 14966579355) (lf 14966579355)) (lf 139101174472861) (lf 136904298930389) (lf 9372026984762365821102)) (node (node (lf 89464347826477860678582280) (lf 15435874309) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 97322144410151951708749891) (lf 6376087631) (lf 66528373178456)) (node (node (lf 3154468903) (lf 138549740404776) (lf 3154468903) (lf 3154468903)) (lf 50033081278531) (lf 131407143297191) (lf 141304358969537)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 62126769446957) (lf 14631223386) (lf 62126769446957) (lf 62126769446957)) (lf 5436448843) (lf 136904835916005)) (node (node (lf 270345) (lf 3375425) (lf 270345) (lf 270345)) (node (lf 34638710399027) (lf 138553498501216) (lf 34638710399027) (lf 34638710399027)) (lf 6107603027) (lf 139104396091597)) (node (node (lf 11208532131) (lf 3408241) (lf 11208532131) (lf 11208532131)) (lf 140200686117039) (lf 122060556427466) (lf 141303419363561)) (node (node (lf 8560118005452542083208) (lf 15436144742) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377247941) (lf 12986944728738600452128) (lf 8523833435))) (node (node (node (lf 756683911430455428) (lf 3260685) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8855301943827497287824) (lf 128655343566906) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15906513101) (lf 136905372803241)) (node (node (lf 120409073901723) (lf 3162443) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548349) (lf 139653681234026) (lf 1548349) (lf 1548349)) (lf 14832804037) (lf 69826572574799)) (node (node (lf 8412490009117514285188) (lf 3391869) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11806208975238779568176) (lf 53332555767837) (lf 974947)) (node (node (lf 129205167055019) (lf 14228267092) (lf 129205167055019) (lf 129205167055019)) (lf 927851487757353094) (lf 9445746397716005191840) (lf 141304224653533))) (node (node (node (lf 1302673) (lf 3277083) (lf 1302673) (lf 1302673)) (node (lf 12685058213) (lf 116561655005256) (lf 12685058213) (lf 12685058213)) (lf 14966989007) (lf 109412288176133265261609034)) (node (node (lf 12684861595) (lf 3490135) (lf 12684861595) (lf 12684861595)) (lf 106115557187765) (lf 991321) (lf 140203907735759)) (node (node (lf 127005338427555) (lf 12080685108) (lf 127005338427555) (lf 127005338427555)) (lf 141300197695649) (lf 139103322218709) (lf 2072757)) (node (node (lf 15906218155) (lf 12215189544) (lf 15906218155) (lf 15906218155)) (lf 128107668906181) (lf 1892455) (lf 140754603065566))) (node (node (node (lf 1450129) (lf 3309867) (lf 1450129) (lf 1450129)) (node (lf 66524816023593) (lf 136353669906516) (lf 66524816023593) (lf 66524816023593)) (lf 101553901283135817486237712) (lf 68727060930637)) (node (node (lf 4362346525) (lf 3359079) (lf 4362346525) (lf 4362346525)) (lf 9298023808194401632412) (lf 136354476007636) (lf 62129856946281)) (node (node (lf 92919941079177) (lf 16107217008) (lf 92919941079177) (lf 92919941079177)) (lf 111063963566275) (lf 12913288357932669026382) (lf 545000433077911608)) (node (node (lf 7449600047) (lf 105565196386356) (lf 7449600047) (lf 7449600047)) (lf 12175256455500821782594) (lf 127558852591782) (lf 141304224751857)))) (node (node (node (node (lf 873787397950718084) (lf 3260675) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318524526761) (lf 15704965226) (lf 97318524526761) (lf 97318524526761)) (lf 5436448837) (lf 132506789404873)) (node (node (lf 1269787) (lf 3547567) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 16107995248) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6107586627) (lf 8855504637150434525356)) (node (node (lf 1351717) (lf 3539313) (lf 1351717) (lf 1351717)) (lf 140200551866551) (lf 122060489179290) (lf 141303419347177)) (node (node (lf 58827831877675) (lf 16912539772) (lf 58827831877675) (lf 58827831877675)) (lf 8412670172895966150788) (lf 141302345490653) (lf 8255135803))) (node (node (node (lf 630801) (lf 3211535) (lf 630801) (lf 630801)) (node (lf 3959840803) (lf 139650460008506) (lf 3959840803) (lf 3959840803)) (lf 8707854109071898132676) (lf 9150666052579048063144)) (node (node (lf 1286173) (lf 3178833) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 138555109113976) (lf 33539064504349) (lf 33539064504349)) (lf 5973368903) (lf 61030076833839)) (node (node (lf 1368103) (lf 3506557) (lf 1368103) (lf 1368103)) (lf 141300197744829) (lf 68725718556701) (lf 1007699)) (node (node (lf 1053944579064430763) (lf 1867793) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1646665) (lf 7181492323) (lf 2089087))) (node (node (node (lf 1433735) (lf 3227941) (lf 1433735) (lf 1433735)) (node (lf 12752191671) (lf 126457259802696) (lf 12752191671) (lf 12752191671)) (lf 16040714443) (lf 131407546245291)) (node (node (lf 12684861589) (lf 3490139) (lf 12684861589) (lf 12684861589)) (lf 103916399665325) (lf 66526426865737) (lf 131407411994799)) (node (node (lf 8486285992611741450374) (lf 13422862408) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933595480224) (lf 9298154428528259072156) (lf 1135043460841767092)) (node (node (lf 12684992677) (lf 116559507521576) (lf 12684992677) (lf 12684992677)) (lf 8560226109437932765320) (lf 108203214782563847118798918) (lf 1153061708313116862))) (node (node (node (lf 1220629) (lf 3391797) (lf 1220629) (lf 1220629)) (node (lf 101717107974313) (lf 15302606938) (lf 101717107974313) (lf 101717107974313)) (lf 132505178595529) (lf 132507057873125)) (node (node (lf 123708011454623) (lf 3506535) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244527) (lf 52233044189259) (lf 62129856716849)) (node (node (lf 128104984289447) (lf 16912523388) (lf 128104984289447) (lf 128104984289447)) (lf 46734412161093) (lf 140202833862863) (lf 16712016089)) (node (node (lf 16040468655) (lf 123157382692916) (lf 16040468655) (lf 16040468655)) (lf 120410282221763) (lf 62129454243913) (lf 141304224555201)))) (node (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (node (lf 132503030849705) (lf 17047142526) (lf 132503030849705) (lf 132503030849705)) (lf 7315497029) (lf 128108608430249)) (node (node (lf 87421711769747) (lf 3227973) (lf 87421711769747) (lf 87421711769747)) (node (lf 105016045559963) (lf 128658296356966) (lf 105016045559963) (lf 105016045559963)) (lf 51133264076821) (lf 1957999)) (node (node (lf 95119098552483) (lf 3473779) (lf 95119098552483) (lf 95119098552483)) (lf 140200551833759) (lf 53332555816989) (lf 132506789224625)) (node (node (lf 10994736874783114616866) (lf 12080021521) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6912811079) (lf 123710025113761) (lf 1711436586065690684))) (node (node (node (lf 1417373) (lf 3326223) (lf 1417373) (lf 1417373)) (node (lf 31339638579221) (lf 123158187999296) (lf 31339638579221) (lf 31339638579221)) (lf 7449747535) (lf 9150666052578913616040)) (node (node (lf 6241361947) (lf 3391829) (lf 6241361947) (lf 6241361947)) (lf 35738221977645) (lf 5973385289) (lf 110620845065368920025317422)) (node (node (lf 1324114368627269666) (lf 3408255) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 106115691323553) (lf 139103322218715) (lf 679987)) (node (node (lf 3020251173) (lf 15704342545) (lf 3020251173) (lf 3020251173)) (lf 99135754527527676485877828) (lf 7181459491) (lf 14093884496544902398014))) (node (node (node (lf 1695919) (lf 3309863) (lf 1695919) (lf 1695919)) (node (lf 1515577) (lf 138551887888456) (lf 1515577) (lf 1515577)) (lf 8781650092566125297862) (lf 130857723322538)) (node (node (lf 10805829787) (lf 3318163) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 6510288969) (lf 140203773452463)) (node (node (lf 57727112241189) (lf 15033171973) (lf 57727112241189) (lf 57727112241189)) (lf 5033730115) (lf 69825498701915) (lf 8523800679)) (node (node (lf 1433647) (lf 126455112319016) (lf 1433647) (lf 1433647)) (lf 1663051) (lf 108203214782563297027211302) (lf 141304359002337))) (node (node (node (lf 46732801187861) (lf 3522869) (lf 46732801187861) (lf 46732801187861)) (node (lf 136901614297257) (lf 136354072559706) (lf 136901614297257) (lf 136901614297257)) (lf 132506252353741) (lf 139104127639781)) (node (node (lf 1008911880453079184) (lf 3391851) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1432179870104240174) (lf 104576584825608357357961290) (lf 13577312605488510992464)) (node (node (lf 128104984289445) (lf 12080701492) (lf 128104984289445) (lf 128104984289445)) (lf 117111478853827) (lf 1008928926708908190) (lf 141303956185273)) (node (node (lf 12819226791) (lf 131953475846196) (lf 12819226791) (lf 12819226791)) (lf 129206509461699) (lf 57731273269289) (lf 141303419248833))))))
set_option maxRecDepth 524288 in
private def p2444671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1db25a1c74712b12d06465892712812cfe3ae876c8acf1d8c2498567074612e259ec74512c52cee30885ee967309e412c4b3584660ae41214b31927a23ba457c35f08220fbc1bc88af1252226a56dc45b15b52cae36f845b00c12c760d886649633051430e85ee962f1b043324b158eb21ef2588c92d161f24f447e4adb8406018232bc7e30f9d0b6e32b8a890f1a2a4416d8b310cae2a243c98a750f1a2a444c589b516560c6416d8787151e2b6c3e84ae78d422a1a2a4c4290a290b6e32b8a890f0e2a3c3c68a910a921f344c589b50f2629d459581fd054a0b5451f86d115161b7c543874305b62a322a4c5490cae2a243c68a910f2629d44da898b161e2c445734b0f8a92195c544879314ea2c3c588c4570a1d0b6e32b8a890f0e2a3c16d8b1513ed2c3e32b8a890f1a2a443c38a8f0fa61eb432b8a890f2629d44da898b054a0a9c0fe80af00c12bee0d082a895cf0c6c18c80608a93195c5448787151e1e4c53a8549136a25842a5804505ba262c57d82a5054e06840578ae700c12bee32b8a890f1a2c5a571c6cf15ab1f743e748f5922a23d2343cae30005195e32b86871521195e58c8a8f0cae2bec0d781b1035226d44c589610f1e2c4453a840308020fec00b8061008a02c42a58b368d0f26d457d86570352258458c8a8f0d0e0b7c022842705aa28fc58e87db15aa2a32343cb0f0d0e2bec32b81a9136a25842138045165b03441534b198cae2bec0d781b1035226d44c589610f0a1e245488a75080610041fd801700c2011459a80b10636036c1534b0f966a2a3c57d8657035e06c44da898b12c22c745878b2d147e2c6454587dd15221e3c53a84030802005c03080b1166f0a9c0748510966b195c57d81af036226d44c589610f0a1e245488a7508062cac00b8b3381621442596cb1d15f6195c32d81af136a262c5968a8f0f0a1e245488a75060e2cac3ec4b2d95f6195c0d781b1136a262c4b087e115221e3c53a84030802005c03080b116430c141534b1d95f6195c32d8659035e2c7454787b5053a2c443e88a90963b26d44c587850f122a4453a8b2b0f9d2c66587832d0dda2bec58c82a3163a2a3c40387890f96144453a4b1d8dda0cb45878b190e861a1c4044b1995f6195c32d81af136a262c1538b190e8620243ec80e708aa018258cca8f100e1e243ec850d14e92c3e57d86570cb606bc4da898b053a2c4454887ad0fb22a3c595878914e91a1659288c68caf2bec0d781a9136a262c4b08b190cae2a443c2878f151e29d405780a900c21a14022865d0a921174287465796322bec0d781a9136a262c4b08657151e1e2453a80af01522cac58780450a1e2ba621a865c8caf2bec58c82a30cae2c843e8465795d22bec58e865715b61ed2574cafb16320a8c4da898b165a2c3c0738ae8965b26d44b080d10d0a197258cc98b136a2c7458c851714ea1e3c5488789165a2a3a598c6870fb12cbe18d82a6965b0a9c18d8b0f0f9e2c863d4865c96332bec0d781a9163229d43c78a910d0e2c741534b19936a262c4b0851516562a443c28a8f1632152c0224b1d95f606bc4da898b05422c745488b21151e1e2453a8517165715f42bd806096430b5416d8a3f13ee1d0c3a68b2115192ca636187d0902320440014b27903a22fc2514b25904e22f2591c07d04892c86396876504ca2b4a58ecafb054206a44da89610f0a1e3c5478a7505be011458cc5490a292c262a4804495f72bec155898b136a2c245488b1d161e199432f8afb12c22c64547878914ea10040308b1f86320ab258ecb0915222bec18d82ac96330b7c3424b0995f626d44b08785151e2c241558b118f0a2a3c16f8b109613198c34282df05552bee4da898b12c22bec0678b09015e2c4c5878a910f0a2c4454786850cc52c4e32f866503b610a40224b0995f6033c4da896114ea2c4c3c48b08962f1a1c5484afb936a262c4b08afb015e02a41528b170cbe19943428401151e01843c28b1895f729d43c78afb15212c6e0ff811496330c645484b1781ca26d44c589610406018436c84571522198c3c2878f151e29d40548684962729d43c48a8f0f1e2a4433189b512c20a7c06782d505ba0b6c51f804513ee0fd458980e70cbe1b0c3698a8b150e2c5454687db0fa52c5639682650bea1da2589ca750f1e2a444da898b00c21b6c32f4b11936a25843c2878f151e29d416e83fb00892c3e36d86d900c12c3641b8b0b8072204c4154b098d0a2a3a583c6a10bb12036407880d00052c162018662960701fc580c00300722034494882895ff000c45b892910192bf60e782a495f70a94343c31714211a16343868500892be62008af78af6143a57ac2cf054d2bce2fa876695e30b0c3cf4adb8e862b6c5464aef8ec6175a576c3a715d70ff41b74ae78f1a1e4c5488a750af62b9c22b85170a1e0a8c574c7ab0fa52b9e3e787d90f562b96151851095c70134408892b106d2b8641b804c903f207c4994adf86d6197256ec1450bdd2b6e3ef87db0fc22b5451f4ad98bea1d6c3b44ad7829617ba56ac27115a91dbe3ae84cf0edd2b563ae874d15a72af43b54ad184e21daa567c9fb0bea27fa566c26514112b2e504826f139d2b2653485f514d92b1e26384cb14a52b162658a0a9587282413289ea95832a6454985f5152d2afe2638a84957b2af426084c714c92af653784bd1519) (ReplayFast.packedGroup 6 0x97264bc4c3094132563ce8c9397461282648c9271181323e36987ce9087249c4214c8d991a250a454c9271151323647a85d699171e343de4c898d3e197a63bc93118ed321e25c85d711ea2332642c0f306610cce07983329873131461c4c83986e1eea640c2f504a931fe3ae8761138a1f944e54c7d84e21da263dc4cf0ecd31e6498866718ef24bc3ce4913922a244a63ac39f08d60efa639c60118e3135c3b34b5b927a238c61748c391862d6c1224c6f86e21282636c2f90f7931ae354839f18d3232c3dd4c618c461caa41cc8390099300e25d8b4e933b09cc601899c98bb1f845ea48eb91da23aa621c7870cd21e7260fc0130162307a588cb110ca12fd6270876a807700ec5fb4be798ca163201dcc5d1886269c5f3803a97cb2f944ce4b75855e1e8201dc03b13412d1e3c582b90f4100ee62189a70eba00ec4e08c5d17ea01bc0358b4704be09a45ba89a5133a165c4da84c70ece17cc2fa8be597ca26f25a3c75d00e201ac5a787690976132c4dc85f3168d310e3ae8bf504e22d3c3b484cb137217cc63589aa8077317401d85970fc61fac4da89c5134e21963ae8c428a9f1e2c432403b8a9e31745fa8c61134e00ec631c747138900ee037875d18d21b2436189bd18c600ec63589ab099617ec3b34c6b80e201ac1c683dd09762e9a634c07100de318c3944c67862e1f42631c5f30eba1d9c3b484cb04de318a632c88b11c5318663089a498c726ac318899c98c301bc036830d06b2097c13e89c518bf133c5a7454f97ea014c02785450a9e15fa62ecbf500a6013c2c0853b0b052d1e5a389aa98b72cc44964c59927221fc1214c578dfe243649d893d12193156374865c98a72f243d04c5197921eea627c58d0f4231365b688e498971a84624c5b70bad311e26e8c458c021d9a621c4e115a131062698766984b1e346124c3f89a62bca61ec07d048d30ee2688c3988d6162a61bc94111e7249c4794c3589b61db2619c4db15a122fe46489311235207645f881d11ca1632618c4c1174d2fd64d78bf5138a13043ae806f00d61d9c3b585f304be09ac13989a1133a064c09589b88d0b1a1444a4c2f81e61632616c2110e0130ae34f8724985312342504c278aba162a612c6a30f7530662a2850e906b1e3460c480f901e20d40264c0380de01ac12f8c02984705442f84c2182a217ba60fc4070a2d225624684a2904b209444a4c1d880e145260dc6b30bad306635187611819305e5d187a4982b11ac3834c138d661762608c27506b52f9e5d489a4961b2c3402644158ca6194420a83ee96eb01bc036826517ce269a409c07d16e920464098810981f0c5c12e4c0d8ac61eea605c07d0495302630f85e8980f052c12e4829905200e2602c25f1645300e0c8814b134930061868bff82962f7a5fec48d17f701f42514bf98c4617325f9cbf317ef27145fac74513712fce4dc8753134212ec5f8c75d17df09ac3b54bed89762eba5f5c39f09712f9e5f389a497d324dc41184a297cf0c341ac490b85861e8235fc04d0d7e20f446f890a8f830be43e042ed86d610941cb42eb85da00fc1754bad88fe2eb25f2c27b05cf052c0c842e585ce0b925f1c6cd17c3053c2f54bdf84f609525eec7cf0fa60c4456d4bdb886a01142aa869a97b310c41c84bd788620e5a584ca9714aa18144ee403d8d9a1ca201dc03b007a01c434d872a91fb099c01680948a97152c584482788ae112c39444fd8f4a24b441388fd1232193c27e87408faf0c3c36887d697ab0c343e94877875617a2430c86110ed2f4e30b85ea97a308a41a94bcf84ca2d3a5e6c72b03ee1c82455c915115522b645685d697971e745e4cb5512592f1e3618656978b209c49d8b9a90c324c443048cb968212e2463c92711951a1634284b8911724f446342ff809a0bfc41d890911152f0e23085b097830e7c2eb483f816201d221fc43d087d12a600e80190951206e026881b107d2efe15c829691df23bc49e88a4977b04dc12d4bbb892615742804bb985ea095a5dbc8bf126223925dac75f0d7a1eea5d9c0b105591a2e345804490cf20944334863924e218a5b8c81f0f412d0e5a18b3d12e22d3c1358b7112992ec6347872a975f1d743b34bad8d161caa5d5c301054d2e2e3478b8a97530c345b44ba784e22d3a40fc81f10f12e961868256915b22b447b4ba3903e23025d0c30104ad2e7e0a585ea973b0c5c1534b9b8ac62e663b087be9687133c2618b4312e12e5e36e87ce972b052c5af4b9396aa238a5c8c1ff00c12c96592893a971f2e34448443f887e1eea5c6c93110ed2e2e3488044908b23b44224b898d521ef25c3c6b30bbd21264948848970b1efc22387bc9707013404e8837109724ac4254b8184fa095a5bfc25706920a9a5bec2d5054d111625c84450f752dee35787ba96f309fc12b4b77803a00645bac48d09492dce13c825690cb0acc3d0482190422192254c52d09512dc63a9896296df1b243e84b6d926224ba5b5c81d125e1e825b4c27504ad2d9e13f825896cb100c28b4b638a76144243fc82510fd2d86114819085cb0b940224b5f84ee0962411c82311852d764618b5b91da21f25acc8a716af24c445f4b55927a24ea5a9c51d0f412d463b087bc969f1d743b5485d924a21725a6c2951103209c4404b4b84ea09625a4c623168f0e341ee48ad8782208c4564b458eb6)) (q (ReplayFast.packedGroup 6 0x1226227848897b311641da4b878f121e1c53d4b7d8b6e1d7c6094ae79512147453d49998ebe28524cbca19184a285a4cacaaf156a2a9c4c9c6a10c9d264607380b292fb25f454b498f88d6326a4c6c45d0dd2262e02d85809313016402a8580930f1c3c38b865c930b1e2c3c28a3693072b1c54684df14b92586267896093032b9c544497f8c062a624bec669152924a64bd892912fa1e724a5c03b0a86252a4bec79f057227dc28e89f492f71e243c58a2692ef08b40ea896f8392197a4b6c4c7123525a65a389f892c31324546495793ee131c5004955808202ca4a9c02b005217c24a8c65d12621a72495c1111255253e301876e9297141c2a38931008924a64948a270f121e7249ec40306dd24c632e81cf0cc924ae0e5812c925328a428e8a26924f1d6c61f49258ebe2e1a00bc96f002d248e4ad892492432554491491f92a2248248ec977123d246e4b0891c923325cc48d491592f62462484c96d122923e64ab890891db253c47c48df92d223b246bc96511bd22364a588d680c3254c446402786022df200fc01f004d008e0118bd8805f007c0174031803e00c2007c00f00c1003600680608017002c03040179326005a492c989002d248e4c280169243260400b491f932e005a48ec98b002d246e4ca80169233266400b49159322005a484c987002d23e64bf801691db263c00b48df931a005a46bc97d002d22364c1801680af015c00b405580aa005a015c02b002d00a60148016804f009c00b405980b2005a01cc88d0071000e4468002809b237c026482f921220ba40cc9091031205e4848816902b249440a48d3924a23e242bc92510ad21ae495886a90ab24ac42a4239925208e2434c92910d121ce493887291a324c448d436792620d9a467c93111a5220e4988882907b24f441e4897927a2342443c897110d211e44b8846906723b441948b591da235a459c8ed119d112648a84488e83248c3a0489992421d02439c91d0e8120f648c87409077247c3a0444991661122419c8b508910d9e44c8366847321cc11c404d907a0132417c83b009900e64198038905b20b401c4819905e00e2001c8190005205e40b8002902b205400144fd8f0e13f262bc76118ad34c65698a8c998b00ac6624c8d8e66323261ac26b18692f760158bdc981b1d8460647c18f221f025bfc31716fd2e1e2db8b869a5f1d643b44cc38056330a676c7eb0fad2cae2638bce842b00ac595406780ce085207ac06501e9084e0338212823b006c08e4379803a0de2457c01d115d0dee00e837a88db01a4236447180d211c2237c06908dd32ce3c28af0962b1e1458a4bd9839633b25ebc071196500960128bd8891700945eb448980e212221dac02b07690ebe01583ae876300ac1d843b380560eca1cac0250729121e038848a890701c4241448580e2121a041c071090900860108082810b0084042422d80de08b2115c06f045508be037822e846301bc11840fb80da03ea07fc06d01fd00be013802e820301b40804031804e00c207ec06d01f92b6e0158ada82b300a40ac4155805205521c8c0250721021e0108086826b008c09a415b8052056a0abc02902ad0e5e0128396872700941c94399804a0e62099c023026504be011812e8263008c098412d804604b266fc06d19bd32962128ca485db00941764d2d81e6098c1984d2b81b61564694c04305e5349e20086629a4b13c42d54d2388021972690c45d089e1ca268fc72308a21caa68ec4010daa197268dc40108bd240e48a89029a172d546124879924e21e247fc93111fd20de065835490571e1468686b9009a20dc495882b1a1619b433580389a3306841024d1781ce0a9a68ac47f0b61344e33d867d008934460d482a49a1f073c0da4c49873e3122686c53305961e82685c79f0f3a0b2c1648531007101e603c82cb048934260638244906300e446f88309a0f15a4682c4930971340e3c38d018cd21e7a67fc51d14c516a62d4872a99fb1c8c217872898af11ac62b8c0c99f7038c1ac4cf996da232266accd50dfd33de6128cf59792310a679c0f906ad33c63c2879e913f249444f489d92562272677ccdd141933b6088813299d7044c152490d921a1c02674c7890a3a1e72673c6d30fb1339635987ba99c706c41524ce1855e0d4a66fc0df019603f266ec27b1741336e2498a6299b31ffc240872899af1c0466ac79f19a72db44874bbd977a176234ac2ad054a033c589468b8d1a1a2a349c69300861a52451c929114533460a58254999f1ef4666c2f91411332e3b08a1e99931d845534697808200fc34b43258aba27d2191c32500b60c8a663c93311ce14cc3d080c10b19323639c873d191a1ef2662c3af089a116c3924cc3862a2b6a660c5530aaa011265fc5610b2232f621d84b899770d2419b825485d3010402182e8997311ac35085f70cd21bfa65bc4bd185132d651782b3148932ce21784829237246c3a04b9180522e42658c6d1195f0c643e84cad843e1b443944cab863e1f4a654c233140d329e4ca8060994b0dac20348bf8e8222fc25c4ca389821d9a650c7d90f9e0c1c4054c418eba3102643c233048524ee3b18c869183250449d8927127a23044718c9f8b1a02260448894993b1f6c3e74b5b96b624ea606c785181930be3c2879c925f24bc49888e5185d1c1e1088706993700b41e14c9982a2) (q (ReplayFast.packedGroup 6 0x225c5aa88eb1b0e321c15a811917ea270c70589610abe37042c58ae116162044207849709fd0dd63a88a7683d708cc15c83751ba225744d88a630a5a2d1c496888116aa0a543de8b8503d637ca6e8c51d0abe2d1c686cbc90f7d0dd61ba8de7169b1d145334ad3968e2366499887916450dd61ba8ad314dd0dd617e8233057214b41ba8b4709a624cc4968a7f12e2270c43c889716aa157c2478c870f7613fc439811906cb11041b28686809b3744026886194e618263a88a9c809b37440268b4c818f08cc15c8b470f3e10843048539017e031c14b824510f2221229cc539103223620b4c11b056a070c4308168969b29943a88a84809b374427a82331b8a0ae41468985009a2d344cd89490ac61efc49f8b6d11062d1c686879f052e0a5429881c11be9380e006888c969b0a344c282671699369e0068918969b2d345e2c2330572369a5a6cbc509ea08cc15c8b470a62380c2b187bf128224fc43c88831b0e2d326d3cd0d126624b443c88811b4d119e2338b469c17343440f80789707159411982b911f624b44408b55052e0a545c187bc91f7159411982b9168e1e7c2988609161620c4570890511f61ef44a0893f10f2220c5a6cdf7052d23ee35d86b10ce518261198b4c88cf0a5c2988df6809b374402689d7012611963a389e487c724dc1e4c8eb0b19024e1358bf4809b37441468dc5130a099c02640678d662a8a026ce01099201343a389ac809b13d41e482b9046621e41228079190e046415a8d8710c61d9417e8e0b126a24b449b890311022d5447583e30f7601346fb8829053221a4304880e809b1eec17c82fd04660ae42988dc10b1a162c0268ae101261194233885f10e223ec0338da487c70bf411982b90aca1ee441c8ae1102a2c2c6d283e30cd616f43274e0b857208cc43c8079056a321c6c382fd168e1e7c2988df7105220c46fd880f120a15947058299110e251c3dd882b0d5e19ca705c8791b0e01e4298882910d20464704849510e53826324819e8793221449989411686158c3dd82b90f3e199c17c82fd09ea20ac7048747141a28ec535827d0791382617e882f15c2213c70443c98d3e10e45da86af14d229b430a85e90e4219743c184230792120a704cb470a620ae43cf8d0d0466381e58581c11b4538161c685cc8c131ae40cf40678d66019c304813f02cd380e4d68751136d38064b0876b1bff29bc6fec751153137ee64382b51bf304645804df7856a37d640c884f013912a611982b91be62e144a0893f10f22db44418daf056a2d1c14b8535095221244144df384660ae4417880f109e37cc5a3879f0a6a14dc4148b4d856a07045a688749be708cc499892d10f222042548296978b2f1449644a99b5e02721bac52d168e24cc64884a9126e23ac4968b5510f20ae46de8c871b5e0ad44e1811906e937466e28dd11bda37ba6f8c8f5107537be3a28a84888b15b422248cb8ada232c5da4ded8a5a2d1c4998deb992212f45fe4dd19bd6276c6e889e49bd712646f48a8d04d234c26f4c2671bcf14b46f2cb47126621e411982b916450dd61ba8dc18aca37021bac80f06ea2b826e2cdc51bbd378e4fe86a313fd378603d80949bbf280c6eec74b13f10dd64148375102137166e28dd99bb22a3a6edc6230e4537663a58a849baf2a2c3518a889b8b36846e28dd11bab2adc6e9c7451535374626a8bee9b9f044c0d94dc59b8a36825c7c2b1171d373646188949b8b1d0c6e28dcd04d627926e6c2671b89372e3518aaa9b8b1d0c6e24dc9852e371e04b85109b8b36f46e1c74b15311246407883915c220a46cb881506eb12441ba84a09b8310fc2c54dbf8e9629026dec4d30ed536ee3548a429b732a5c3518a949a5b29143518a46971f01f46968b8f048936de0d3865e9b6b01f41244db38e9627726d8c48d10e536be11982b71b5b01fc1224da19b4229c43a88a9a9b57038c1ab4da9801e002c0144da7848a02ec14b4da5909621ac0cf8da3813a0a626d0c74d0e96299a6cfc13704b92e0e0f58b829b3b11546524d999736366414b4d9b8d8217a26ccc887128d365e297852b1615365613482b584660ad25fdc4d517f5364e13787689b23181c52a4d8f84220cba15ac2b51b1b046c1214d8b892e1a1a6c4caa908d629626c3c0190036091a6b2c4bd091a25044a28c91118e35944394d859b0a299425f8a529b0b12f42628a4e9b07146c2514d818b6e35fe1cf893a9afb0844130832e9af7183c3138a569af316dc35988d11aef24fc3dd4d7588b60eba6b9c60f0bd135c61c3836e9adf0bf45864d6d85ee1a1a6b5c06900ca16426b4c13b02721a1a6b3c55d14ed359647584b9074a162a6b1cd4d14dd358626184c914c9357e1bc800311410e961b1843b09420ee420b83a49abb08cc4684d5b8ec229ca6acc7611539228e3a18a9a874b0de444d88a3101a16ec1d24d5791a224fa6aaca650aba298a6a9cc9111a935466a8826f04ca27326a8c9d304d227ba6a7c9cf04d227aa6a6c2690ed5352e6a585630ad229d26a5ca910aba2a0a6a4c1a30cc1351e546851d14fd3516227845907b5350e0d8869488cb11a42328b0c9a8309cc4e74d3f8ece1d6450f4d3d952214745414d3b81c603f269cc1fd0402045269bc14f0be134d60d88d130cbd34ce689865c9937017c22a8665126206ca61fc6170bd1304e3c58787145d) (ReplayFast.packedGroup 6 0x1e441198b3d027e022c499892d10f2220444b8b55166a091415a87bb184a04643578ae110d6067c14c80bb1616369440885271b160f8209fc745136d022e3c882b90f3e19a43378b471c6e2cf417e823302ca35bc41686af10ba1eec4a0893f1286218c43c8883166a09145c18119102a125c1f3887306c616e4224813f0df21bf4045816682cb0bf43c88233056e02fc43d8875104222045aa82990f761abc37986ef0b26046408481648fdf1d1454b40c797ea013406387ee9c4301fc6b748078ada394a063c2671c9a388440389c312e20ae43c882331532031c2b58e5500d324cc496887911022d5459a82b5052a390c3de811900d139562b582b90f2208cc5a38e3709f2149c29482971616221c57089471c85031e7108807138625c4063892d1be639463a88a6e818f388440389c312e20ae43c882330b0a031c6f988751c5937ce3c88b551c862e146f94e4d9c42201c3c88a991c9a21fc49c8b471c6e270c4b88dff0ada3942726c807057208cc706c7511c5a29ba323c2950c8e1ef23f7cbf51c42099c70687ef15321d447264e538f222d1c71b8e518a6e14d46b74e4f925a225c27f4e4d8fde38045374e4b910e24e2706c2b90f2208cc43a887f11022d5449c87bf0f7630945a3879f1c6e1fbc34f86af1556199c3378971138635bc05f8e0c9c93098c5914e47878e0da41c94bf59ba62fd2722c7bb184a1aa454f4db389961d9a5facbf51b66279a148c2910f79390e3c882fd1c831ac43de406d86ee0efa01dce4100da01c401d85b49c8301b403885b29c7b16dc4684bf59c4238f45fa4e3f807222ea282c50509fe02642908b009c7b201c6e14e219c422ac271dc26904c22922710c4cf1a99371603e84a497eb2adc559880784d21fbe3018768809b01347108a0513ee1fbc5fa88070ac61fec4f782f90f2227dc4e687bf128e20946e24e398bae1cec25c4dc584da3712403ce21140a27dc2b1880692d338dc4b488290a6219bc3ce49698a660af43d048079c4228144fb87ef17ea01343cc8969100d38de15d8dc18ce21e7a4b4cdc10f2225a43df4089992202226e0c2f5170227aa4b4c93f16da25a42968dc092d31d144b44c9f992223ac64f4e35989a1e725face2117e938ce26e87668fe31d444f947ef9c4228144fb804d140638cc3f887ef13fe158c4e689ef04220be43c889f70f7e0cce4a3882504da0cca719ce21140227341398e21140227dc501874d1b7a27ca718c5bb02721762714c36b084a0e4a710c063153a27a471087451571388654882691b7a218270fc4bd14e538761cf83be86eb11a420f86fe80c70dd40318dee9c1304347044e0b90f20912700c2331ba30ae47164b83906221bc15c82331c41119e15c879110ea21fc5aa89390f762d1c3cf86af0a6a14dc3388d6e80d32b84351806880c70dd43c8804d1c3e018c70089d70a5a2d1c499892d126e231c5aa88eb17361e4417c89d30ff6278c2b187bb18761a7c35489d513be186c70e85e880c7387c1ba804d1c0238a43c88dd1057208cc23387bf1c62018a40fc81f168d018e13380630f2208cc7058dd112b22e0a233c26700c608cc70582b9128224fc43c8b6d110638942334e29857208cc17c8e29147638c62968b471c5f24cc43c8e2d84ce2c8a714c7fb0ac638a2715c81f0489018e4d6852d00fa13540314e29857208cc1338e29126621e4122807d169938a63c8823304ce382c17e82b9168e1e7c298852d0a3a25644d68a6d0cd219c46b788310d5e21bc3dd8941127e21e44418e21966a37dc7104e27892a12e2106c20d0ce21c02712c01900360922711cb47189a162a710c2990232067a032c26300c9387e1ba8dd38e86374a70ec39b097a386e24684b89c3325046488bfa9c2f19743d7850e9c2b0be46bec2b11af9384e17c87be9c1f264428a4e018e8e0dd26f3c453080d3766707850e86eb37641ba89e504ce379c54643758126276c13483749bcf379c7004dd99bb2024c708cdc3156d147e28f80990a01383e07385149a13054c2f84021819a01cc01042b784660adc6844b8f88422c2a2c9cae100d321ac0cf406584662e3a031c06900ca018c2c980951086239a706c299032a197a6fac2731a5d37a615d879f03820a526e0c74713e507ae17e8ae0809b01340f589f30e8e37026e2c2f9190937060268bf5940227dc4e6827317e934c63df82fd0f421e742c58dc10576106c58641eb978a07ac13989cc99ff108c2414c85856632120f5c1eb178b2b4c50049a19342002c007800d11d92b4e3a289f883d736f44fb404d9b8a01340f543e187c213fa0f5c9e903d6218247dc75114e507ae6f48a90809b01346e281eb11f6276c4ec851d168e24cc648892913ae09ac232495d81221632494c48f17f523ee13381ea86cb14b467f41eb809a08cc6e282b9051a26140f589db133625244ec851d0abe37445a382fd126624b443c889716aa321c3dd88fb13ca0d943a389d686cb123c43984ff020e0d9247dcbf513b507ae0268dc503d629d41ba88fb0e8e299247dc233081f0ae42918ad286eb2a143a88d3083d701341468dc5130a07ac5e28dd112ba26c41ba887510fe2d5449c88fb0f7d0dd66e889b112ba2f1411982b9051a2e0c3df893f16da220c4948b47052e10846fb41eb83d61d1c17e81eb04660ae41ba851d168e24cc496893710f2)))) (q (q (ReplayFast.packedGroup 6 0x3ace0a9825c9d631e2c3cf4eaf82ae0972756c7870f413aa63f58ea89d57367c2ec4ea9861a1f42753c37316011bf637e83349d4b1e1c71e4ea38a461e243d04d8d891e148c25142bf857e3632750c2af054d3a7e2968b469d3b1b0c4054e9b835e0ab274cc85702393a5e0fc865e9d2b080c1944b1f835e2c7a749c5190b5d3a463c285230ad2343472c4e8f85860cba6fcc1b5055536b608d8df885830b046d6439d8ada0e7425c4e8d8d46322a745c2f3054d3a26161807d0a5a1354122887d10f2208c49984a30e6e242a743c07d09863732742c7fb0c5a1e0a741ce2b0f3d3a060aa85ea9cff05542f84e7d8d72203a73dc4530be139e615281f9036937061648dc09cef157c3c787bf0a020bd473ac097054d2f463fa8bd09ce714d43ce4e7183ce203a1f7c35f07dd110e247844291130cec2d742cd903222241664e6d815e39b428b4e6f815e1442736c65b0559110e03e84429cd70c1c734c2d50549399e0fb822c9ccb1f7c3e74419882e106461441658ada0592731c5730fa539862ae8c389cbf051c184825a9cbb06bc32f4e5b8eba2462636c79118d939663c2890a9caf03a407382a89cab15dc57148458f0a1aa466b477d873e00b42f9807d0986123443d887510fa22ac4458823108a0f0c5f584a311fa11842ad851901da16c43be85ac9ca714d45804aef873e16dc5774c65891a2fac6328c3a9c9b19e432e4e35897a03cc40e8bfc9c5f186c1d74e258fce2482703c3070fce1f4a6b4ce351871176e6b485da9bef039428b4df38ab61f4a6e2c83d1259369617c80649b43115428a4d8b81ca0c825f5c76317d52bbe3508aee9ac71a0c34080449a9b010401f869a98d31d8c1cf85ff005a176c5fac8ef07852fbe31683dc97070e841d1868696bb12342618dc4969302a428a48c3891a130c03e88c309492cf624083da96470da41da4b07890216d24b9c2a7039a0ab246cc0df0b5904260f381090339214e16380ef0669214607180fa90430c5c15248078f160b6c5144647936a0034005891a8b97144428b80db084e01122c9c27904a9110e15c852307cf09145ae84a286c3110c570418f829609fc0c741698b6e2c1a07ac593011601340b48b3d0c8e270c4b884bb05720be43c882330b0a394403e8e2d10ea21f443f88811046211449c8b470f3e148c29a85370cce0d8452e88fd01ea214442988491c0d05a6410808b009a0a342c9879902d20bac3ff803b05720be417e82330b0a00bc1f3844900fa38b44b989c310ea21f443f888b108a24e45a385cb0a3214dc52e84d911fa03b407a85af10a2156c407839d1c350f9e14685930f3205a417583e70ea2201a1f3c08b009a1ffc01d802f07ce256c2e5c08b0b9601320b4c5930116013446c816908922a6424c82b90f2208cc224807d1c5a21d443e887f104624e45a3879f0a6a199c278836196aa0be452487ff138612ec3c883b70902188c390848d0d3e129441e87bb06c20de42b6889d03d505a646c816908922a620b4c8d90932164c15c82f905ea022c3c88233009a1614224807d1c5a25cc4e28a4910fa21fc01787ff108a24e45a3879f0a32148c3338a7f0b96297426c88fd02d203b41ab85b50b5e088423c847f0e3e15d400783910b99236646c8b23167b12ec6a68a98964712ec3a88d6292931b042f548d985f2022c02688d91c76292417c8a411476269c01783e710ba28e246cc5930116013441087ff00761d444ad802f0b96201a431c4e31a99172e3ff803b0f22120431183dd0b960e2c390872b0d3e089c02280f90b6a16cc28c855b18a22d1a410c26710422a6242ec6071a5d05a66a689c304ce21f44228b43005a108447e885d018603d455188530bfe05a4585485d90fa21146a688fd143603b41ab8c99044e04b2410c4cf0ed5201e1338a6f149e138c3b545939ba6164a2b5c56b0f751bbe2b68bb48c8f12ec6a645939b421124708452788fe16d2254c3690721127e2b48a7688cf123c2804465844e1c9a1f3c48116910436533874b14e1022e0268bf500d2278c045810d018f031c4f2410d821a266c15c879104661194499892d10f222045aa82951c862e141f344659292266c15c879104662d1c71b85350a6e2c2c232887904d6091424f876a88cb1e444a08e43170a2b82224c4db17dd04364eb810d08c906fe08281bf033d0f860468248821b25244cd82b90f2208cc2c2810d1c861ef45c283e1126624b443c8881052a0f9e41c885704d6090c08281bf02390f8615c87910f3e1bbc1b1c26b1a5d043615c8233128224fc43c8b6d11062d1c3cf8e37052a0a5c33780bf106214e442c84fb10e6043408e826b0485022e063808a82cb1abc1ce8c68818f1d144ee408b93ca031c4f1826b057208cc04588d91292266c403408b8116275a063c9e513c609ac0634107820e0472063c94913360ae4119808b13ae119c591408b8ea22772034cbf5018e022c3f7816504ce01a215ac0bf0a7101a609f80bb16860ae43c88233056a01a405d8b4307c221d41b143e1968e148c6f943639c0202ea15ac791009615ac254416581161fbc05d82b9046638bc09f8b3d100d04663c888851282191a045c2b90f2208cc3f7808b0f7e250449f8b6d11062d1c3cf82970cde04fc133887904660ae405f8e251bee148c05d408b8fde099c04540bb8e8e2d32045c2fd0572) (q (ReplayFast.packedGroup 6 0x1f3a7c4c6db0fa13e1e10186e49f0b1f943b287d10fa615dc2bc8f8104ba3dc27c1c03b001a003c005891c9f0308046d44f4b873a28226d4c03b1b513d1e1b2879c9af31dd412b45058f2e14121d2c73b074903d611d80f492d31e2c4b4406982ba01a2045c7b70115018e11d806298371d7c6bc46e38ebe306a370c6e100be1b8a282c48f0a0903d60ae80f480d31edc0344c958f0e3252044c4c30111022e11d808a9bd31e2c6f440638f6e018a6bcc78d1af13d062fd8f409e4f1a847a54b318ec62cc21f8c3f11e4d11163b084449d2317ec7a344438466110a744c7611d2131a62668c68999f1e446674e138f22384a1cec2631d110afe3b0839c84c3098415f4e378f1638da28fc7970a3d326e22e8c9a983716dc60d4f698f163da2577c5f715dd3c8e3598f229e231b347884e5b8ec2396a7bfc6d30be1397e13d8e5e9c1307047044dcf83f2373a777c1111ddd3df63a2876315253dee3a28a929ef300ec006800b001e237a7bbc7451481248601d800d0016003c490487790ee3dd2708cdd31c213dd601d800b001e00344a94f738bce09727b8ca1d0e86286a7b7c9e502962a8a5c8c03b172136a60068da8908f211c4624f6d822e0dc42e64f6b84d22d3a79cc5b90742175a795c7bf05ea2da26dec52d196d023e0478590938b19b43358b0c937311ac2fb86a11e7126d62f98766935f0c5c12a404f802602ca01dc9b91e5626bc3a28753009e00ec4da89b90e8a271464fc4d3169d014e3ac8dbc80a324cc64f8936809f014c028804f134209ac4e24bb58f160ae474145658aca2ed256ec3af15b93da615c879e9ecf06c432f4f65828609527b1c50d054d3d8636187eb1ebf0c1c3e84f5d8d56203a7adc4e1169d3d6609b8b5e97a71b245e94f5798a61ef2768c52d185d318e3b08563091a14b425c8cf9185d2fce5f78b2307b526ae0a88135022901c61318ed080d7044c12e403b80d626bc631806b135e00ec4d584e500e1272e2658b4e807701ac4d78c63007627062658ba6934f124c2b48bea807700ec4d387fd138a138c01d89a70ffe27043f689cb0ffa2fcc4e24c7798ee232263fc2c717ef14dc3d043778a6a0ddc2504be58ce2083c38049a589fe1e741ef86670cb901ae035803a8217044c156406b97ee31fc2618ebd04e2269c4d287ff138201ac3b3406f82162052035c06f00d617cc2fa860317c911164458b550889140e04d835f0a053d565d18d8c9ea71e2c159879e9ea310f422386fe9e9f100c2874bf38eb2311201dcbf300752b5e3098ad69e9b099c4614f4b8bee16dc78c46fd8dfa16427a4c25d02f6095a7a3c75b1b653d1605882aa9e8722e42374f41899635fa64ac66919293ce679c86fe9e7f12346bf4f3d8a5a310a79ac52d185e3cd44964f3b8162145279cc91111e62bba79bccb90a5a243c5b68c429e6b2d546064f33891a3c62798c26b190d3cbe2498d571cb53cb6675815480e3133c03849bd8e6e1eea038c75d00e226762f98c7a80e301c44de875d133a1daa038c071098226bc795c751137101c65d785cf00e201ac02985f30bf626ac794c3db16460f72793c681070a197422d836e9e4b08a43914f078c263c1a75cc2591d72095a791c75f19153c860d886629e3f0b5c16c8044963719540ec8b1b0d29390618c86db0fb138e60d782a50406197a0f1c1e31c810af63ce87a10cde0af44144b319662222c71c4f1d805e0f5a5fec4c317f93c6e101832b00ba1b9a78cc4cd1afd3c5e21a80db0089125e24b88149e2b135c3b64f13890213942d54f118c323c3e0a485ea9e1b0c443e94f0b8fc23c2636f830f0fa12e164d2800d0016003c48f458984521caa2c3c5890f42161c3b54589927220943b58589066107963de8b8503ca2b82783c6190d393c1624087ff0b693c062f58f010bd13c0e1d4802a9e030ea40a8802a9dff00e448386729b4336842884efd88d214ac7744e2793e227fc2fb839f1276172e35089fc86bb0d747134005800a172a6b1c0051ac536a60028da89a6b001469a4d43800a350a02bc00500ad34ce0028d32929700144a54055800a015202cc00500b100a60028028805700140154953800a254a345c0050d1533060028cc08d2b001434a4d13800a344a5edc00517b52e2e0028b8a85cb0014172454b800a152a022c00500892c4e0028b129137226c1bc4efb81b603441544ef988660e4a77bc4cf175d3bd63c785690f753bce2128404931300144c44ef1819e02ca777c1cb03653bb612f825b123d3bae4b687669dd3158c2c54ee785861e9a772c4810c2e0f5a771c27b06023342770c005005208cc48f8c0f00c13b7e2758e84966b18bc3c1481f903e2cd272ec6d71cb93b7636987d09db71f743e84ed98e1616c276bc619173d3a5e0ab82011d2d3b561aa83510e3a2002769c4790e413b462968e890e7e2fea72dc78f0ad21efa4b2c7dd0fa5256e2968c28831f1b1432e40098c3a063a002c00512c9001e12f8256800b002400380050ea61d14476891904d6002400380050e8a24643a8895b09b6396c0048007000a1d143b589189d9f16ec40a4ecd8a1e3b2e22e865c9d931b642bd87d89cb7002400380050e8a396a763c2650ed13b163ec870f0fa53b0e2968bfa9d830c5c3ec4ebf84ca3af62608b4e9d7703ec2d94eb983fe055a75bc2110586335a75acb6d1121) (ReplayFast.packedGroup 6 0xacc642889116da2d4a820c02f07b540fe13b8f94a07b17ac0a98876a07711341d750398456331281bc153063a095281ac80b0f9d40ce50290318ea62a727d5c5751f5540be2468761117d40b6142835306aa088c06a80448c0f181c3b64e7d8d7639f2036c41900d93d0635985b71e812e3e0a5825885c71c7438b81dc85c30b8c170804483cb144428780a907f60112061c2c30f0a224c49989411d1e0cc4659890b038607940618b8e9d270b0c44989330662242c0768e92a05709fc0174d1185ba3442814c271141121462da88510b55289e3ca8793144d320e3598c8316f935d62f58d750bdd409e01783d4a04b06b400650238be217ac30883aea0431b7c3e8501f82a2050c31e501d85a60b44022501b8c2221da80cc2df05ba011280bc3e5161940560d282a4a0271f443e981fd08ba002a808c6c50d8e002a807c65d0cc607f43628af296a713d44bd8b52a01b27742fe8a9296372a3428d8a7e807700ec58d4f1780763c5a002c03b0009358e01d8d629a6b00ec69a4d438076350a699c03b1a65003601d800c801700ec005400f8076003a345c03b0d15330e01d8cc2998300ec660469580761a52689c03b1a252f6e01d8bda971700ec5c54bdd80762f72172c03b05c9152e01d854a842b00ec10a402f807600ba018c03b00612b6e01d8ada808b00ec0224b1380762c4a166c1c70599402e56990099402401e3a98a98a00b00ec15282a7035202a402250038c2e1b2c800c3ab0bd93ffe01d8da90016003c006802b0bd9151e01d85470a8601127fec4930aba2faa7fdc26515b13fe60eb81329b4f00ec0078da6994f00ec2bd857d194d3f7e3e88f1f9f02097278ec5af0b6610b40414ed980763c7a701c75d1869345e01d861b1e391c263848ed895e700ec0078e028f87334c37f475b8eb62bca396ca151422286c4938a188aa303a468b454d807615342a88044866703a417a8ab315761e4451a878d155a3fcc39689e70ab60c041898a4b1f06084422a84590ae22a3c7ef85f1154a1aa419987c29fbf2c7418981571a3a19942f482a30b823f7c28a4ff7898a2faa7fac5430a293fce7f98abb0f122a0a7f9c7850f1e2a027e2cab30f0a2ad27e0c6630cba07f40d9406180760034005800f00c13eee0fd81b2937b23d44a188f711661aa43b084c50ac626f45f54b35850a1fec59a4fb188a60db420243ff802a0ffc0da4fab80760fec02285410146144271fc61d0bd52e4e36f87d8969318342f54b158a4630ba568c6110bd51dae05482aa8eb306a432f40c595a6280426780c486831acc4fe40c595a628045688a050eb21d9c3b5834115a628045688a0505ea1a7c06289f71bba280c58a8941192227e43a88b4913e6023444a40c59bbe2b4c5008ad1140a1d6417a869f0ac61f0c4a288eb127e2db44a088c71922267c4a68785018a27cc3a889f8877703a40728510818b123429684b90f3a128c250858b0f42107c1dd86f9087611bc0e380c51c7d2d263a58a030ea227cc10185190a4627d45a48fc50a1d2d260748fba868300ec5698a0115a228143ac876b0ece0bd47d583410cce2e4c4fd89f90ea21d2c33b868b13e6280c4fe848d0f0a3c8c35985b7128224fc4398b6d11fe30bc3cf864f0ca2146429183df052627d45a489ec972717cc5698a01172627ac2f985eb06163fcc5c84b939f6235421a0cad314022b4450287590ece3eac17a834108c23f044fb856313f21d443a589f3140614b43c2858b17262e6a7e0c5f3090227c42fd86071f8227ea1a0cad314022b4450287590ed61d9c2f987210e4a0d047f8c27113dd3eae2f98ad3140227fc56786031f812b464f5830d13de2b4c5008c331f561d742bb895715a13fbe12f82589f5727ac63ec31f063a2682619c9eb063e0c3418e89a118661b747f98ff11fdd30ce4f5830d13de30cc5698a0113f62b3c3ad8c7c98673eac7f887cf0fd627bc5698a0113f21d4461989f29fe717cc5698a010bd22e7c1d589cd0c0e27c27f8cad30eba28027f7c9ef18fb2b4c63e8a009fdb1b3c3e74feb8c621caa7f4c03b0e461c84113847f19820b943da4fe7897e24cc7f2cc9118513f8e06c807497e72fcc7f0c03b030a00ba67fc44b19fd3f7e21a89509fbb1ddc3b985aa9fb709fc6684fd9815a326402a4fd784fa3f5607482568793135407983c89fa700ec2cf80f91a261c9a7e8c6151f853f3e0ca86509f9b31b45e48f529f9724cc6488cb69f9314b4617892d16aa1acc6064fc782a617aa7e2c4570a2203944d04fc381d217ac2f4845917213f067d889cc9f7f075c1524fbd8076100c1fd80a90162011458d80569f7715c44d04fb99ea63ede5e48e128d7f2d5444b87bf0f7613fc0f784410d7d3ed613e82549f67053c08a4ad38e922b4a7d8cb9f13d53ebe20183ae9d0b00ec316848109d63a142d58285005e2fbc1ed836909153eae36886cf1f5626827d6c427080d309e25e8c269f570c7c4f54fa9891a27ca7d3c48d1f4b37143ce4fa38a2e143c06880b294eb00fc2ac45cb93fe172c4fd436586ca29942918a749f4306ac1524f9f9f3a145c28780d1085a15627cec44b084612127cdc2ed0a2e143c06884310ab13e663c98f979be2312a40ec4d501e620745fd4f95828e09527c9c03b035e1a527c8c0d705e53e3e12e825704fe0ab408981569f1b0c747c44f8b8db2))) (q (ReplayFast.packedGroup 6 0x14c176850f01d20034887c3131425443650d910ba0521da2884c29f0a2943fe85c90fe935717144d551079a9e1dc2882c9850f2228d2881c20303f6197a4d5c015072e0bb402089aaa203261487fd0d3157526664cc8a1ea1fb1ffc39350e5898229ca871d09120af299c642d0cd09822a624d5c9ab186703a407285129357004487141b7863e0c74006405380a643946198c85079e0f341c681b7080219746f0850e836f017402f832b064e00442f98da1016600fc06581b70eaa1d1c06289ab21fa15c482b50fd8b5a415e84890d920ae43ee0318a2a9357187c4d550f9809a28aa82bc14320ad433e06680b2990b171464249bda12217cc3108629009a288c51b8a2d145e28a4518839f137a1b8a642c05d00a600540088393008202cc6d04c33a1ca014c02e80110be615ec57c850f1b420fcc22984570896025c05980cb0e9a43e41e7838d0b5a1d543a38c330f9e43ec64290ed21a1321687482f50be618c43f58961218e43f444890cf13ca28cc5468a491c76321287ecc13110628ac5dfc233177d43ee2f98c2321a143e600a85c5072543de4fd89fd15de27c2872c5c521c943d62d583430b5943ce55189e5146629245558ab70f2a0844350866919ad43c62468a0ca1df29ac2db8a68a1db0c3481a50eb891a2892874c75d0ec62a8a873c79d216342c453350e580a601741768011002a0e5c02090e381661452865c2ed0a29014e2e290cb0e8e014a870ca1f21be25043df50df91e6436e54a8a9314aa0e7c37150c195322b1e563876680a7014c2b885f312c24302869c7850f1a2ab2029c0532196368486980a900ba00542f9850f07e6112c1c983cf0c2e18c486d85ab0b5a1ffc07d50dba1b233243aa90db0602437686b8a98a1b725848678a98a1b32ae48578baea1af353c3b4406780ce2aaa86aca950d662a4a869c0150be615ec57b83f308960e4c1e790d30fd216aa869c31721a3258484f50cb80a60054865862d0c420e52865c5c52195433e6a88770a19717cc17690caa19b1d9c54c50cb8a1e15c4864cabd2181431e3b38ab6a18b1d9c55c50c38ece2a8a860cbaf153142fe11588050e4d0cce5518a691c0627ea029c0530e8e0cca85dca5f21762aca722d0b9152e2a746648e45128223cc54a8a9315de295285ecabb0ac62a3a199c0530e8a0cca85dcabb155a2a3c55289bd15dd42d655a8aa119062aa284acaa1073e296a199c053212a00541b885f3072e0bb41ca804308560f1c30d86330666372a664c75f199142ae54a85b715250cce2b88f210a2a0a8c199874902690cce02f83329c3f387c54843338ab61b8417a8115026e0564180874315a642ac55d8aad154a0ccc3af8c82a15742e484e8a97212224fc8558e45216942e63c28787155d014e2e28052a14f429c55850b5952236f453950a7955629bc8538a8ca1231d8c6644dcb9e421b8422f4053a12a00546d090b507e614342258393079e014c2d585ad06864242029d09500a63684151829f216a114c1f980a9008a115c200874d21762a6c4b08dcaa15b158c5464dcb92fa2a5c17a85f3215a372a85ac0531b420a7c3a680a905464254790850f08b215c422e90b50712011454d8a97217242ee31b811f03ba05dc08a50b992fa156c17a85f312c2372a85bcabf153142be54884c71571372e857811503ba05441038ccb153a1e143df894312262ebc6e58700a16b18d431f81450be1315e3518c5680a7425400a8371072e0bb41ca8041078e014a859c52d142142b654e81218ac62a12029cf210be6143c28a857108ba0a8c14f8abd215a014c3da88090602427a029ca9b0c6e17cc02981210ead014e0298756a16314b4542405394ce004408a814300a542b685690af821e17c2856c5f3022a054485150ab917a2d5454e87850f7d014e6658abd010a094412f8053150a14b42468767192a2aaa029cab51562014c54550a3957a427a84ac0150af6428c84a8745002a15ec85190950e8e15ec854c2ed0a1d429e2968c94a14b1d8c50a50a38a1e0fcc84750958b8a4252850ca0b1432285c50a8cb91421425684a857b0a1e115c3e7509d92fa427284fcbaf143542765b6909921371e1c54a509995e21e7451d852d147d425e3ae8a1aa12b15ec183805d002a202c28783f308960bb41c98da109ca02a4849c0fb0b5942461f98015211e1dcc401508f8e9a42362e2839685bf0b7c022508b88560e42844c25f04b22e12843c04507f634ca842c1ff0651420e552852314f14206020804305e141fe095828104a141f647f88f08d6f1d7413585fb0ed904ee09d86b70bb1414e00690528a4f1ffc293507b885610c42da4f978b6e3e5a83cc21d06120d6207ec0fd06ad41de6d08ca50a2941d6393872103e20724312822aa0e714745074127824e0942838c6130bd541be04c8b009b1f09bc6c7506d8fd61f42835c31f0af21f62834c6691d6d419e07382ad0aa207340da506585723da47258296a0c7025c5ce50618a362fea76dc6d11db5417e0a3825ca0bb0c7418f800ea0031b74800433185860cc282dcf810bdd41660a5905784f6096282ac1f50e4d414e005800f1229378622e80e904060032077c0ef1bc12d2e1858b9116954146394872103aa08aa827c8571059413636487eb0fa9412e2018fc09f9f3f3c152504984ee3342823c21119ad411606980faa087) (q (ReplayFast.packedGroup 6 0x22b65558a5d154627942db86b3073e00b44565179a2f2287a8bdc7a10a5a29ac6808a6ca2f327ac0458a06a0cb08cc8324d3fa12e435c8b64ac5958a34fa8aaca6f1556455455b4f41891a3d028bbcabd0ae2003c00584c1124545d63738f74a2e7328c2658a4ea2e3132c2608a4ea2cb45945394de39bc62812444c33d111145be5198aab15622804119866920c945b65198ab9011628028b5cd510ed1459e6518a3aa2cb12fc5305163955e298455a8aa7073e12342db86a11275455652e8a8d15463cdc558515395722aac52e8aa31e460e7c61b86e2a2332abc3348ab4a21f28e45218aef148d438611982b1052d429e398875d214e2ada6abca6f14662aac5518a01046612342db8d571e453fbe0268a369d8f29cc50284491571202602f832085d3014c2f982e90776202483b80b11d72143c7f78303060e3b1a7f7c2e91012014c83b80b11d72143c2ad874d07760bd42f98fef221e0ca474a908500ae0da41bf85f1199643fc2f990e0a21f0c648a94fef86260c5c763cec70ae2003c46b4ec78e8e458c4c4837f13053ae6652836b00b12026174874d05d20eec02982f510123fbc8878eb906563b1c665855b0eaa287c8a291189d730eec1848eb922aa1d1c87ac5f321a325848b14eb99d7243d41e790d0a1eb143c652844b21e93ae62f9916522ce09f475c5169a1be250275cc50f1c5218cc75c5167a12245728b2d1650c3643428b2d1391456143c714861f0eaa0132887c2e90e8e443a1a0c34113f5443e1dd880922ca0cac1018ec7221e07d47f787ff0e4e0f3421583930026167c2f98ccb07760cac0fa90770166033c1ad825f219545968878fef0776014c184915505d23fbc88787ff1e264342887c809221e0ba28b1d1392199443e8878747212245862f9915d953225843b3510f8be6185430b9109a2724302868ce290a1d428e02687671465424e1e38b989fdf0ba43a383bb10120c9c0ff85f31fdd3b1e02f8ca50a1d2e661b483ae90130ba4029907701ca20242bd87cd0f9615cc5cc915905ea07d418e8727012e1d548a289eb195228ac54d897d20c92e661e6842b09052026174907701ca014c2f9850f194a109422b836b0896017c1c9805903760f3c05380450eaa1d1c3e7880917320c843f690d097330394186909321d9202638e86310fd604c417581dc85d30bb41748b9922121dcc17482ed1732442488780530be63b1c40483010fee428a404c50f22121f2c619880922ab15c48ac4ec785d20bb45cc850f22121f2c2ad874f00a61fd438e87f322aa1454151829f01520314763837d0c6201148adc13103b93b1e55e91390be6456c8558ec70ece430c5378aab14ba1acc79f4ec7a27229347638ab8a2b744e42f98619153235443b6515585da14540588988a21344243da4b99a21e0ba4029915d1732284a73fc61d1cfd42a60058016973345548ad90a90ab643fc1768c3305ea0c048b0800f0ae22b4c54d909d153a24fc5cc5161872a186c319915f8ef23ae28aec05305d2443c8ad915521fe0bb4619912b05ea17cc316862f0c2a0e541cc800f0086143c22e855b21221dcc393822b060243828add15505da30cc2f9850f2292456600791578016235a8aac2ed18660c5c8a9caf71709443e88782e8a2a32b3450d50cb8ed22a62174c2e9219545362f98a6722723212865c2ed186617cc8a690cb225a255428785712292186c3199091229f1d2487c514d85da2bdc8a5c51512ab003c0058955072d40be1cf902ea29315c48a3d139219f2af486643238fea1c9a174c3230e860bb428a83230a1e0ba4867514199462ae289dd13b0f221e34517513b946e1e5455751398eba1d8455c51278eba2a8c3af8ab885d3016c18787cb009f1ed43a782e9019e013c1cb432385da1454287913906460c2450950cf8be6438c0ff820322752ce603990ce86470bb428a850f2282016c896855b03fe017c17a8323228e186c848914515362ce4893514785da145489683cf0a1e44ac40185810b6a450e06580faa283451417a831d0ae6450c8a05145982628d43ca8aaca287287404b897d15a6281c6549064a2830dc42f98abd212e44fe3b3913d957a29bc55b848d214d44ee4d585f0a273016c89681f503fe080c02f912b0e4e1f2c316913921fa160289cc5f30f963fbe54c875d06463fbc3b45137953a1efc49f8b6d153625f4873513592fa1e7a899c05b2263017c2c0512f994629c2896c3950732004c4aa512b879a10ac1cc512988561c9a88ecca314d54406020804305dd26ae1e383690729014e02983bb001a44044d585c9222d26ae4d587472239449e4be8a9d0f7e24fc5b6879f224b290416189f8a2471d74885511da202014c1dd800d06260c0c2f9909722162a62880c053077600340fd8b912202172408a5101a20626ac3a39100a223084452051019356016c0ff81fb223a04540088053194a3e8c88882f520ee02cc01f874d0eaa04d431881812202156c54c875d04b2287c88cc7bf153624fc5b69118a24303e4022511f8cd23da288ec05b002a00441c98041016641da88dc97d153544664be879f14560ae44fc5111a206014c0db89ab0be6329428785730e8e43424d5c053002a26ac88885c92226445c00680af01d2144c65283fb03620e4432f86110c461ba288bc1ff222b06ac08a511386320c6c00651119356) (ReplayFast.packedGroup 6 0x10c4c880e70022160402f845d02ae42fc12d827512af255c86c50a38be60e548ed85f30eaa44e485151dfa24e47768dd8a1aa3b7186489390c0a3b345444f550a3a14601345198a2309ba28a28ebca6115722a44719c75d1c65473e3e691cf239a18c48eb87ff237a43ea8ebcf9b0be6475686c875512af44e44ab50fb879e0f342d54957a1f6255a8e7d1cf237a143c28891cd194a109422582ed079e18c402e805f1e2616b43aa80cb05d601140598011026206ec17151d394560be452051d1815a002a8e7d1cd0c2e3e6c31887cd0be643a486c90fb0eaa255a8e6ce29072610c428751cb946a0be452551c9945e0be452251c78a8a122a8e2c2210e4d3bae2bd857d1dd5470e00580b2a37f15cc3f485ab237b14ec24551ab9b5209723e6c0530f9a17cc762857322bb43a48ae4b89a1d2415a48ac21f040a051c50947cd8c2e1b247148393072a1f443ec804100863fd438e857d0af602cc008800b03720d0e10281531425014e2e2805285d30ba435486a3153d0ba655086b31551014e02984af05d246ac3e6834306d20dac00a8b8900a610c428c8399225618b4319861b237a1b848df803f0e8615648e182f5062624528e1c00f238315c422f4915933243fc88d8914a37f011405480db1bf2284a8dec01506320c1c8db822f0a2e0344151829f008a07743a48130a36710c42578396922b245450e4b898b8a2e228cac1fb03ea0772885ca6f155629745588ab7097e46526fcc3131bf13aee28b80d10ab12e2617491ab0f9a0d0c1b4836b00a610c42f991b3171214ec1bf84870c6a3aec88447cd86d6198c8818adf0546145c07487cc9713014c89591ab06d20dac17485f306862e2429f910b237a449c86751bd862e46e684b90cea21717cc8a38ebb8632003c2bd86dd08bd2e2617491ab0686014c2188399079e44ac8d9851905ea446c8858f9b0a8246e487f8a991d761d7448a8327154a2acc55d893f17113aee2f991b91532187c75d9097237735043b44ebb8602200c75d51b98be60c5c84b9056a217442c8dbc3190af6003a8d9d1b3095e014a8dac1a90cc546ce02984310732185c17491ab06d60da489591b30be6438a885c0e90be643fc8a4910b001d46ce18c831b001e15ec367845ea36318943188392868703a41a151ab80a612bc8d551af98b62bba68dc57b0db2346a8d6c6c30cbd46ae02991a98b8a122a8d3d1030352197c33184010dd1469655b91a3955627945518ab1149228043c386690d423ada8d0cc43142d0ba62e282e8a33f141c32e845d0dd146765198b4714012d1600984031689466e4f48e2d140920765488a73140a207452651998a8201128cbcd27194645b28cac48d1929464e5a3918f93fe310c4fe4863a27245b4431918f011627cc63889f0a32324b45aa87670f7a2ae28c7ca2518e2288a195c05d065546366218a2ea31743dc4ff5189955a297c5528aef15650cf655e876722d90cee19d833d0b6545fe08a80569a4f2894539808b13e530ce1598a48896327945588a0120d22922174c05305d230cc074850722fe12c456f87cd88ba003a258c2e900a630cc283917f01d246242a38d27096214ec284918b0f9a252a8c5c0751311462624580151936003a619c053095e30ca693c1a71a4e00328c3c2b9056627ba8c2ca2b0a9e2902174c053095e0ba282ac20320a9255e89c89572145460e0a585f08657017c1954eeb994e003c6d9c75d001a002c7754327a2360c9a1a1c05d01ca329428b42e980a60bb44d5848b00260ba41a185170e8617cc6d9914ca303089c1914db381d214fc3e6857b001e41745c8830f0be242943a780c50e862af48a8876d15310d0e02984310732122c89589ab05da146417a83710be645141a18db301d2460400791490c5a186c8488a9b223624528c0d1450a32442c316861b153a452c54d911b228a0bd448a514b8ebe2a4a885ca9b03ea080c02f80e90ab6146417a85f30b0244e42cb87272236299c3ce8d0d228136ce0298c3385da122c0098b4585d2145a48ac79d125a2d5454e90d50f790d0e8a2801305d214642f9851701d21f2c3e6857b0ae62e44007905d0be207d418790a50e4e446c1a18a9b1ac21e744998fe501750d0e885913c864f2db43ce8a9a85d3034407280b280a717146d983bb064e0d0c8a5917d05d2014c48a837f11ad24567148c32868736cc1dd832705d2014c7a78b3303ca143c0d48e290e9a0f3c1e691810cbe24543b0805700b217cc5a28da71dd616b42d583430e1e200a8c0c05305d20c9c5998f4f00ae01641dd8317170936ce19382e905da30ce33182a30a292d16316861b0dd10c9e2e2832692db002c6d3875d1b650c9e8a5805305d230cc1dd896d0eaa1d1c25580c5064e2d1464d800a864f0cac193850f080244e45c8806120a6096413d888900c52d168a5805305d230cc1dd896d0be62d141bf8059122a1d1c3b08c7b1b4d2d167148515016600fc7e0496da296014c1748c33077617cc57c8b91001e002c0158f7f1ef21d8c3a384ab1b4e42244b685731dd525b62f98fa30a2238a405983cd019616b44b68b44a297440c1744c3385da30cc8bf914b1936143a8a5c2ed229545fe101865c85d317141744db39b66246261bcc371e453ae65998eb90a1d45f600584551e75447e5198aab156e2ac488f8a0090c729844f488631409))))) (q (q (q (ReplayFast.packedGroup 6 0x482627885aca40f28b417c8a42a15b42b455c5205891a29ca4b6c96d11f141d683a865ea407022c4f552019daa061c1ab4ecd88023b328ffc21903b9409681281149d97100476551fd940a09945264dbb9b76291a8fcc92100c2384c82951f7880247d62b8850ea2ff029c03a4e1d8cbe3e048bf86e89b132a7c52c8d891c39477e28885150af632926fdc5b91bf5070e38281c30dfd471e26784c314dd0a6614c829703d2067a5acc46b073e256c5ac83bea3731e2c8ef51418016029c8fa512185862882748ca1b14163a4450a51118d861f52755ca0b142211ac7554837819e20da851c7c706ad423e5058beb14293aae5058e1d14292b162d687ed2285236688889dc8dfb3dd406ecd3712a5013e06e91c7009e01746ec8ca507f6423a027c04f01ba1d348e3839705da01040218515158a02ca1e8c0f30df9013e06e91c7009e014c85183d10ae615c465285150e9a236469fd1210c6d23662f9839512aa187c3a78eb31a7d0f4606e91c72146156c02780530be60f4431b874d11b2253e55e8a67224e44ec855914105d21eec4a088f314263aac86148d98e9a15ec87a879921d22af43b38f7087a303743a683d101ba0e5430f91390e9e43e21e8c0dd238e428c02780530af6329428a874d212617cc1cb839512aa010c30f8f0b0dbe08c469b81b9040a054c8dc434f957a1d9a0c4c52d150d03764a791bd01ba15d48e68511079e0f3446c40dd809e03744a791f700a617cc8fc8571069e18d431b83d123e62a6489c8ff505da1d540c4865f04021da412f90d984aa284a0c4c1f903e2008c86c81889feb19740fe8662869f03744a791f723f244e42b89093009e0d3c7fa91fd00160034030905301161d5447651fd8dae197c8fdc1f90be147e606e894f23ee46f42f9850f05da1d5489c8a990ed209ac4fc51f7a37a15cc57c91cd0a1e14441e783cd07f616b406f80cb238647d68a38044a3e7002c00688d6a3df068c8f78056a3e3143403a4d498db635228f7c141022947b685f8056a357047c08a51618f421e2c515515d94622d1c4ff51478db6068c32f494f81ba253c7fa90e922c13fd630f8d1d069e38a41c991cd0cba3fd402086d701ce470a868d14719cd253e06e804f0c7e18dc1e3834f00a643448a38755129d451e68e8edd0afa1f1c7bf865f03f23dd2868c0dd009e18dc1a780530eaa339c4a7d139009a45b44e889ed146209a44a7434f9a3a122c1cb82ed0086198c6ec90251f8103760278053236603741a790d10aea15c4890ca1321eb417c8d550d1a24243d21a7d121236617cc8e683cf079a434487d85ad10060d3c12b8a12a24346cc2f991eb0ae615ec775909322ba404636f81490be10376027863f078e18dc02985f323da451c3aa90772022039c89c80dd0ae247747599174a02318fc1e683c7079e18dc28780dd194a404487d85ad00ba017c2f8880301f20d3c89080b2a28f0e5c17680410a1e14546ec9139228e15c48e18eb323b947b68f4875523d615cc77586df0be2054c84b90d7143547ae3ec90110a1d47a61b882ed0a1e15cc8f3cabd214f44f48538766a3c7449c89fcabd227d4486008825702a9404622b8ca49317262c37340dda27243e2027c0dd238e013c3a6839705da010428785151bb21974808899081ff158c50840dda366037407f804f0be644846ec83fb05da38a48d883cf0c2e3c143aa91e29e0b03dc78251e3a24e01348f15121809e014c89086c720221b147c0800d23cb097448f512181ba03fc02785f30cba0fec1768e29236212ac3aa83cd0c2e449c8f191210099478e51989d113da28dc8f0c2691a5d477e15c8298a2431ffc7828465224142fe812865e81bb46cc02780dd236218c40208043084a473428a8991158b00447e040dd81fe013c02985f3158a0f3430b912701ba3764176875509663a5c38790bf0aea41b285fc5f321f641b274bcdd907f6016c8e785110aea01d474b90bea39f028c0568e970089037606e86c70d8a3e04880c25d1709037632e865f08020fec17690250eaa12cc175915700ae07c40d18727008a201405385110b420372836c04d22d628ca6dbc50f239e1452562ce290c761b0432e40ffa366013c361805320da014c0278ac5079e0f348df86c30cba3b14176857d0a1a1d5425982eb01fe037484380751b6e235a74bcdb700a932a674b825c958b013c3618e290cb91f3665489ea809f1f3402985f3158a471c8519101079e0f3430b8631224e1d34176851501ce477c3f985b50f6a013c3a7834704ae286c6a7876d09b628328efcac5238e428c880874d0c2e1f34893863100a617cc8ef8abd0e9e286c6a7876ca3bf471c3a682ed0a2a0e5c02089910022039c2c0805f1d5d473e0738b38a2032b143a68394a147143c3a682ec958b1f3402985f3239e428c56283cf079a185c31891df153246f42ba8571227244041c491e30ffe3c1407c804523c211928f1d1390ed21d546a85101a37a15d42b89139194a0e5c28a80430082264459c91c3002204bc88087ff04421c9c8f0cf8121b2096a880d10123b71da412f82511aa1436612f8768958b1f348e790a3237a014c2f98393008243645628a1aa3ab1b3411090fca1b315c4652857521b218ec28a905f2385436628a8eb32385428e8e787cd00a617cc85183cd0c2e18c48ef91d509160e5c17685150082) (q (ReplayFast.packedGroup 6 0x1d489391d71231498e7b18eaaa01f3b3493191271ec63cec6ec900f1232487c47652638d8615f4720865d217e14345ce891ea4bf145415086629c8315f40588b1f22f92b3673580dd009e03f4029850f0a22079421284010352497c8d882a5035202bc59982d103ae38740578e41001a369c7bc89a121ea005c5668ad8a4bf171407e8e6b009e07940d48511015e143c20080dd00a617cc31b925f224e0a9459982d103ae49846a18d39001949868b58918a4bf1b0c3ec525d8282081292dc571218139ae2e28e6b01ba48762f98a99224e31ea8f5c9830ecd43ee2b890faa37f24b45aa8a9d1dd70ba43dd4e6ba43a1714027805323be02bc7358eeb0c6238a457b800d0da206ac0a0821f04093bae735804f23be02bc90e85c501ba03f402985f30c760f3c1e691eb0af63bac76d800c9dd746fc8ef80a91dd61b440d582a524a60bcc10d8205029a284a929c6d10fd647128f5c05323d539ae02791df015e48742e280dd01fa014c2f986370c6a43a48f5857b001a06ac9298e6b24af43d466852558ed2286a929d1df015e47ac2bd800d028202a48f48389008a047c63a521d809e014c2f98eb91b3a479679d89190eba475e0bf8768a1bb156c2b88983243a431283bca610996483280fc50f0a22109405480449ddb17cc0d28c75054a407c1688cd1943624368ec876882ff00a477640dd809e014c06e8d1d1cba05fc0d8800d072702bc156417f81ba17140278e5d1a3a17cc0bf861f1c523cec6ec891900521d74844876882ff171402780fd0be624340588f3b05da12cc03a40dd8b8a013c0bf8617239a38a46ec85f301fa186479d805301ba24341c98043026a494489c86cb0ae21164611898313571d9c50d490d923223b4446875d243d037630b8e291e7617cc8f28af70d92424c06e8eea82ff171402780fd00a626ac83b80af0162494c46b90dd0c3e473492b817e83033094351890c82ff156c0a2861f0be61d3487f91d7153649640069251035605fc0c082a5040a3344157869f212e495292cc45908ba17c292bc55b028a15c489c800d24a206ac0bf8181054a081466882af0d3e1d3487f8a9b143e49566289134a1bb41dc05485f30c7e0e2402281a5054a075c63a8151212e4372929d1eb0af6424c46b800d0dbe1bf24d5c5c5009e03f41cb839505da26ac021861f1e763764287813511ae494422e8c231425494688a814f001931d60d2811496231e1c3348b111a0123be63a88ef2311493e3e987d10af634e4372417182e20812926c05700b201548ba524b8ffe3492924cc491415491e91a8a6ca4770b0c68051f5834a01128d4c1b1055903f63aa91a901f9431e87490c6a3cb15cc762513f801a050488a40fd8e9203f2868c52d14d5093e88d8a9315362a5c4ee8a41152a42c43c386a104220c9c91d40fd8b8a0e5402780fd1e761d3c1b88b890c2e093c86888d71e4217cc87dd139227d43462e283951712185c3a789ab00a617cc86891e8849f17141ca8b890c2e0e5c021804f0e9e014c07e8f3b0be645e48f291e9049e0b3c15290fb00ae06d287dc2cf054a45e4675811123ea4452127c617100643ec2b888d7001a053c0d59115049e0a928f2c04f00a603f479d8f2100524792922c00d222a34e40f98726a48700340a69114a47b43a48675203923236ce02b805900aa36ca5c4c5c50be62e228bcc0af0aea144a8b1caa114d22a7c0c48c9498b7316c6805115a22a003285dc6c3210d41a679080591d5719747fa86e881fb1714176404f809e1d0c07e4e45953a42ec0908e4481fb013c3a380fc98ab022c4fc4b81a47a27460a9825481fb171407e804f072a18cc30d8eab13a22a748a590f893a33aac02785c5072a186c319862d01fa014c4e88b8122f12746755804f0b8a0e5430d86330c5a0f3c1cb804105da44ac24580fd00a631548a285f313a248f412b4eab8e92013a6c4c8a911e628446c486e3212a22a47554dd1a2c629ca4e8ca1d1332287c90189d1145a28dc51889ed144228bc354906898ab3fd47668c548efb1df46e8523d8efe21428bcd09122f103f691e80fca483183c30d923f8e8e0e5291ec743009d03f6027874701f93f2e11781dc81fb014c0278e6306e217141cb83950082010c31686331f961f9c3a487d30fa242042be8e6701f93f2e731923d0e9228ac5338a8515361e2c7e59226a47b398c5338a850a5a2a6a91dc90f0e012d666c28a23146a28a45168a2516b228c291cc18914d148de50e90b3a166283291acab30a5a2a2a0c4c1891549398e3f28e62809f17140275233951a297455c8983215a2e6c5a08bea9f6f3edc2a75231930a1e82917c54f179231b2916c9850f42461c51b89ed1cb22882915cca3144948a63b4826f2441489e3d0918713da242c5104c75954a2acc5478c7514bd48968c3912113d9488e3d0879d196a19a4518854f148d488665189d6a43f09a43b44ccf999e281a6ddc7911c2636ec3dd521d9306430c3b38aab14ba29bc79fc6b30b6e3cfa4adcaad1512256c535521b946627948a9921781ea28028e4c7bf242e4722303d127157227a45309165140a09a430352199b52096a90bc6b3240d48565178b7d1459484e3b4826522cd4846518808b13fd465e517808b13f943ce89c9196986743cc5198c33156d483e50f8ccd140d483689390c4a41728d4514852d1449) (ReplayFast.packedGroup 6 0x3bc46db80150be63ae440286170c62449c09791db1531201602980dd05c60dac6ec851500263bc44c880cb0b8a3ae401f804106d217cc1cc8ed50c32403c40291311ba1403e2b8800f22721b3468491dc9dab17cc89390cb04be1d5412b91d89d7339e476a85f31532097c3b74e798ffe15c41ab8221001d32161a8825f04f649520bdc21d06a205ec102470fa3921eea171c0dd06d6145405482e30e9e17146ec836900a617cc387857b001e321436f8f0b19a317c40a9909719a1321676d86350c6e0df402282dd042e1ed43e381708e1f03741b582e30b8a1d3c5668dd906d200540298c8500860df438786351cf20b5475c8a990eba18fc31a85f30b0249640a58cd09d73014c06e836b190a17141be870f0c7e37642b8800f20be284a73cc2a5036a39ae0fc81fd0be11c3e06e8c8500860dac17185c50e9a44ac5668dd906d200540298e6b0c321c3c16a8e7922620b543d68dd09cf31fcc75c470f8f6a1c3c73c85f0990b03741b5851501520b8c3a685c51bb2014c2f9804505ba0a940d09149001d0b8e06e836b159a37641b485f305c615ec00785c5190a47a41bf86351d6f404431f4c8581ba0dac17185731bb215ec00783690da2321430b89830be2054c4d5d0970be626aa642c5c50be643a486785c521d217cc1bf90c0915b07cc0ee4757855e0772171c0dd06d62b3428a80a91bb2014c2f982e3115a171475b8a67201e0df431f87572092425c642500f8be60dc42e290fb001e014c02281a10eae3b641524eb78b8a3adc7d0c75d15313ade2e2837f0c7e156c54d911b21fe0da475b82af0f3e2a744968b550f76265c34f91829d6f02a41c180450b8a0dfc02985f315323adc0078f6383420a9275bc57123d531ee168890d834247fa456c2e301ba17cc2e2863506fe438a171c0dd06d62b346ec851500a617cc63d870f0e3a0b8c30c88ad05423adc167890c9d6f1864306871d0e1e3d8c1b58515054237642f9901d121b20142b8800f227208140a98eb6915b0b8c30c86170c1a1c7438780a906d2005402985f3115a0a9480f804323f606d2456cf63002a04c402281dd0342003c2b8910885c702a42ad85f3224e0b8c15088ad15322a74486911d1db124362f9871d0e1e014c486901d06fa0e0c7d0900e921b2a64893880522d624342b8800f1b3b051c10248ada24e0dc42f98381070e18941c28ed9203a22b2171d12700a617cc1718d9d15721d9c3aa90e49b3b367454c82a51b3a449c2ad85f321ce44761be8383223a3d065498a551e82299a873d127002a17cc02281a1203e0dfc8bb8766a03f1d541cc42e39b3a1c7438780530be60b8c3188fa1001e05c40228383201f449c807901f153141de1a086b3154a0b0c521501fa42627e280ac48d17d5403e3ff858082e306840b881dc9f43449c2f9925a85c7367489380150be618ec098837d06fe011417181a1001e15c48674d9da24e17cc2e48381070e0e1486e8045001e06841714c7b81ba0dac5668515015237641b480531cd6186463d8d9d1db20b5c167842b1d733744366872703e617c275bca1b15961da26e8c00f04563a5a6cec2a51b3a07c46e84d9d802a3adc0da4c7b9cd6186406e836b0a2a37645668d9d0152014c75c8fa1001e1b3463d8043085647141794c7b9cd603741b58dd90be614540548acd1b3a18640298eb91f42003c36682a1008a074c10281531436425c63d4fa19d2e074c7d04eb9802a04c475c8fa1808a3d8e1c187569d733adc10d8dd103b93ade0078e9703920a9274bc44f08ba1c9a735c0dd06d614546ec8acd1b3a4872486ca99224e24326e8c1a103fa44a40224d9d81520dc42f985c907020e1c3068625070a449c02290dd001e068410d81dd1db20b4489388ad915a41dc55c4c83994629ca456d1c722d622b2566cdd91d9a3fd400748df843a497207ed1651ba1037606e80fd0a1e17147b140fd81ba1d0c02788df159a36746ec80dd01fa014c8078c830af6003471285c524821dcc927874703ae0e5431981349c4b1f8c6584c8381ba237c56682af2482156c74b85c5123b43fc54e82e9123a452c3dd491d927e2db489a8a9a921328144fd8c8313f9237e56680dd009e03f4029874311be3ae480a901e91bf367479d8dd91cd615ec46f8fa10019237e476891d21ce235c48480170cd21e1c02b85f30c1e18a446f86e5111a1a843e88eb71c49439e31088d69cd7367428a80a91bb2156c87f8e6b201e33ac15281a503560114006845908ba15c42f890910b8a446c7228389153646fc873500f9b3a3cec46b8f3b0c1e18a48af891e959b2b34027925f0b8a03747b1c74705d93a5e06e8e6b8c4218b491f4acd809e014c566850f084a4012566c053009e338c2e28f631e76235a06ece6b01ba013c02985f3159a3a5c92f842523ca475c2b98e4124053a5e06e8e9700a6013c7358acd23ca17cc766900f1e763aac2b99202a01f014c0278f6315993a5e0278e6b201e3a5c8d8842524bd3a5e8078053009e39ac56691e50b8a037407e85f30c760f3474b51e59e4214348d44e97a4be109480c8e970d86390432f90e924c206a416980449d2f497c2869127055a06a40d7865b008a0b4c06b92611d2e45f2807ce6b009e014c2f98ce3201e46c421291e4a01f03745668e6b009e03f402985f3201d475e92f850d23520ab40d4804501ae))) (q (ReplayFast.packedGroup 6 0x415c2f9837101ba14642b9913904620f3431d84310a8201142cc8597009e0e0c167855b00a60e04885833d01fa184c431922922ce0864170835681fb17cc89c922b01fa18f43b48fb7042e097c1ac9166879b03742188541008a16642ca8597009e0e0c11882cf0a32014c2f9821b0e4e1a7c1e6833d0ae643fc89c85750ab618ec54e87bb127e2db48c29231055e39e21e6c04f070603742cb859508621504022821b0e4e1b340fe82cf0ae643fc89c85990462156c28c80530be617241c0862503ba0cf41e6863b0c0e24b45ba433d81ba10c42a080450a12014c4b942cf809e005406e85070862014c1b885f315be2c147658ff50d3e0e0c007857d01c608c41678fc1007e07340e485590b6a3aac2e283990c3e44e43a7833c8b6b44e42f989870d821d2c1ab83990c62055c12e910c859f2af42be91390ab614640d4854b218a18ec3c287bb128232445d78a8d196e29ba118c4af01b9013e06e8053009e10c4846812f8a1225cc2a340dd81ba0dac09787430a1e253c06e836b159a04bc00980530be60b3c1188e6323be15f44c88ef1007e032c2e285b506fe18cc30d824f0c731f9c1ab8e670fa116d68ef899100820a3e3a3839884630b3c4a780dd06d62b340978053051e017c02d85810e8e0a3c1b58013046244ac31c83cf0a2a264406587730b6918e602d891484631d1c147836b002a004c1c0838500be020c314855b0be6183c07e91450c72156c6ab894111e642443708515132200fc0dc8231040a04dc85a92150ea6022c87b46398a2a1ff44c8883701961e042da428fa28a156c1b885f3070618e43a38955102618cc30e8a9d1b0a42ac848891d16b244dc14787c6902717cc4aa80151702204c30d81572122164c87c481395361d244094955802a18a4307815707022e042c989bc91df1d840264813a23635647f7804d232e48445118c57145118e622e86e6870715c42ba800e859f204c06e836b1bb2253c566812f00a60dc42f982cf070615ec00787470b8a18e4319861d15a643d46c288ef213a255231cc5c50be618e430d824e92b70abc15246398c721dcc8104955921e4282402d10f14890e0e40980dd06d637644a78acd025e014c898855b06d63764007845d0e8e2e043bc8256859f204c06e836b0a2a02a46ec894f0ab62b34097805306e217cc4aa857b0fce1f4400782cf20421a7c69f90ab070620143198cef1b0a23bc246916312760e7c52a48059a7e0054098863906fa33421c1c7e70fa207f41bf83830c72407466f880492ab204c06e836b1bb2253c566812f00a62554898895a99c34344544495b8ab6003c22e895b0c6618a430e8e4492b743fc00a8371170209f412a85c502ae2a6c30d8399153a36140218761036a0a941579135126624b46488b5512b61eec3518a9697030da400a8e7f143e43fc6ab8941127e25145b688eb143a2e0488d90b1185d2e062f98a1106e20e046c28d89154235ec534818918750b3e16782831849204e06e836b1bb215c40078acd00a604bc73185150152253c409874706d637642b8800f1cc643fc28a80a90ab6171489587770e92338454e8d571702332c4cb4d57a1223baa670c93f16da2a6c486ca97152a27e491d8a409027156c3fe8d3f10261874142821d19c22472409cd3f153a1d1c69f855b002a0dc43a48131121a186c7598ccb1025309615281f106a5204e54a8a67152e27e43f98c25164a204a486cd3f0c7224741be82af121934fe2e4838519a34074486c90d008933261108356929f03741b5894f025e18b4310801312aa0e644abc0411c1d20de41b8990929f04bc3a1812f0c2a18b431080dd06d62b346ec894f0be62a7487f855b1992255a642cfb51439255e86f894121aa1eea4aac747025d253e2bd8e25001d245689685148fe7295426c8a668f8f2954533902f152504be06e836b025e143a387c22904f60d42171d22922cd04be06e836906d6004c02985f305c604bc28a8dd9159a3bc43da874d0b8a1d3c896870f0fe615ec3f087c712aa33442f990e924ae18da3f9cdd90a2a44b438785f30fe6245430f8956922b156c2f9894e8fe717cc3fb857122722a6469f861f22d51c3e2f987dd0fea1fcc30b8631224e41b231acaab1546297453785b70d663cca303cb5511161c3c5308aa7240a45945f543cd8ffe449c86e8575001e088473c835905c2097c3038769224e28cc6ab921713c904be17180dd06d6014c2f98dd9159a04bc2bd8573001e0f34642880b2042245431a837f23d124561b88914990b0dac6ec857b001e15cc00a80130a2a264401f81b901963bc42f98805190a47a41bf863e990b0dc42f9891587020e1c4c190a6900b05ec10e90a2879b04bc2b9857b01ba0dac6ec800f002a2b3417180130a2a264401f81b906d2014c2f985c5079a0dfc400c617247918ee8978ab6879b1b4448a863b0be2054c54c8983212e26d2097c0dd06d6145417180131322032c0208acd1b6e376402983710be61714402812f100620041e783cd06fe16d45338c850c3e478a642cfa11532433426989db1b2628fa400c8030be644242b88083227216d425d90cc825f004c4c880cb007e3bc400a85f3100218fc097837f22722a6487991bb04ea0942400c5f3190a20049004c858ae2003c89c821d1909201602980dd05c60dac2e2851500262644065803f1bb2) (q (ReplayFast.packedGroup 6 0x1122ecc5470c6a45521b0c751123a24248aa80a9015e18d4022850f07ee0fcc89f8918841724545518aab0b6e014c5588ab70cd2270c19e862b05d243fc893828d0be606f40948eed12e602c40578919131a0a9415782d11a02335c5888a49126624b410588f316aa17646258eeb06c204224c6c19503421944431890307fa24d428785190f39245619e87510be63d24893891512ab328c6774915a3b234ba484c0b1166625cc15385170a8e18d406d84270ab10cf62f98053122a156c89390ff1dd624fc47f8b6d067a0ba44848aa315622adc55585b71a0219a41578fce92133bac4a088f30ed2435c12f8255026e42d4484826913be05a44f049158be6014c19e8915129f02bc48ec97313190cf6893833d123a469248ac5c712290d864358360922b014c31e90ff224e013c2f98751122a2a8c5588ab71556468c334891d129e26f44c680a9008a255488a813719d605a41578c5a92ab29bc23983f30a1e25546e549bd85a233ac63a494f94de253c4c680b10152246402283f70a1e0dbc4aac63507362af46318a8c929f010c01f897319a202c441b8862923b0c0450d49158c7a449c02785f3067a24744c680a9008a24544a7924321ad0d362d5834d0b59253e893847307e6253c21b4915867a26344aa8914931b00141534955816202a402b804507ee143c4a7c635069d245648a81b5176524762f991270c7a013c021803f123a33448b5491da24e0cf44b980b1122a069415282d122d524560ab9101106f2bb402c433da2d60c0486b4053a24e17cc3118053031e187c19e9053157220dc2ba91ea906f063c30f9053015e20dc7368511054e25cc06d9086906f0c5450f433d80a6187c0c78623067a20dc5518a5d156e218c3c28575151a2adc2ad87510aa229bc157852d091a1e8467c8ff6915b003400589a1243e223219ec0530c4618942f98837156e1e143a9818f0c3e218c55b8a5d1546449c50088ad0ea229bc25f848d031e187c43180af0a2e0fec2888519067a00147d5900505ea48ca19ec18f0c3e218c05781a9067a25cc32f8a4905ea1a7c8c8890a915b02bc49588ad025a46a418a8a1a915b075c15548638016369a41bc753102520ae057830501ee03aa409c625224e20062f9875106651f1e006800f0016132c47c463b83ca18d629e91988c3f440c2cc45b59f7e04b22ccc6c71f25063e200818e80a7014c3a88ab9224e17cc64140538ea6014a26bc3031991014e029855b0c46189489385f30ea20ccc31a43cf897e35fa199d2210ed2328c13489f280a71d4402940dd8d7620aa029c6230be6014c3a9912701ba29cc55c8c351409037655e912706661d9c06e43cd8d6624ea171c3fd00b10b761fe800e851f010c53a40dd94de297455590ad1e7d014e02986230c4a17cc147924b08fe144405480dd00890a3e31186250ea643fc89385f305c60b744b889c3154629bc52e8ab7155629245009153091a12fc17d828f073e24cc4658c7f138a2bc2171c5f322ca483216ec5f322d50a260eb82f280a714f42a080450c4618942f9805301bb1d4c89380dd05ea0c0486b915281bb407414482a5034a072c31d40538c4617cc0298a71156e297c26b90c680a717cc02786250c4614f42a080450a3243fc893875301ba0a3c1d883b31266250400a805f0f4216640ab805304ba0b7206ec51921fe449c147893312821e842cc82af01ba014e17a805285bb0a3c499859921fe1e848938a1f0b6a41dc9248a1481bb25cc15280b10a1602bc0e5836f01b90a3e89383cc81bb0a940d281a1059e0164880405380a628144858a4c80a741dc645404f8462013c06e8431095e0b72027c04f01ba014c14787d30f56014c118804f051e339c3e98ec501ba10c42e284af0be60dc454c875d0732479c30f87ed05c50c9e00780af0a2d0a3e06e84af0b8a4532118c7c70e8608c42e2804f00a61f1c1478e631f350a3e147823101ba10c42e283990f8e18cc1cb801500260f3c89582ed009e014c7cd85170a8202cc02d80df02ae16cc3bf90d8851f08c406e84310b8a1f1c147839722560bb4723804f0a32014c2f98f9b0a2e15040578045212246d4370845f001e0684370911b21fe42ac54e832705d22a4c478890f0bb204dc10282070e022a5a3e3c23117111e0652482c3140118ee12e82cf859e055a31cca6f14ba28cc5248fe70a9d181e55c8a33245e29222e4c5a706ad16d64788b6d22d6287c5008e591491166655789fd1cb22912144c7ff044e40741448352802f005c62288f8879b23cc8b58aa31572297455586b318910cf6113901d03b90b76307861b07310a3e310862d0731093e80e82a8809f013c3a182dd0afa15ec029804f1cc60a3c06e8507086217cc19e8559007e035406d85c507320e5c319861b001e18e47fa824e85bb013c3a1828f009e03742ad843100a6171416e9133067a0e5c1cc8559002a18cc30d803f131a467c0da8efb10250cf63a3804e85bb1714147804f01ba141c2ad84310a3246f429d838307323fd430d8a9d21fe355c193893e851f03740278621086218b414740fd94b631c4536404f809e0da416e80dd01fa14fc1188abd0be6171486642dd8eba43a489c9097194e1b7c68442cf83f222b210cc2dd15f503f611882cf06e217cc07e91e701ba10c411880fd0be61714400839881fb08c42f985732272) (ReplayFast.packedGroup 6 0x431e4ce8a98a18b1b443e850c1943642ee18f831d0826218a85ac31d10c5429e3aa8a009b4f1e546d350a386222e12265c4cb175d42862608a70a13b0c5c762508d862e3f7a83bcec1143941b682b8a5499c3338455649b58eba26d282bca93202a299a825c00d22b1411e18e87d0a05f0c7c7c1501f94823d4c515500fa16246127fbc0f90b613fbe18c8d4300ad3ac68c38eb089e713cc25a4fe78eba47aa7e9c75d22d53f3e18b83609f833e842bd84829f7f010402190ba9f431b0c3e74acd88062b3279fc00b123d26763ae899c9e431e9c3cf878b24153c4e188857d0fa93bee2468e789ddb2d5c5fe4ed584d627b275cc1a91e8939e63c88d5d1aed39b605880589abb1e446ae4e67948609944fd4e518f220be415882330ed12e264988b889c8b09ac4ff4e0f8eaa00826fdc31304b537d611b880c9ba304146d14dcb83520aaa6d5c0e91b55371e3b580a91b5f07ec1534da7846620f26c9ce5f1435362611086c71fa5191e00786469aff4074181835699cb1e34672405380a648726bdc941118e355e25f90149a7f08a414087ff05c20d4a697cdb112650a6604e82989a13133452e4cd184d60ada664c0152095322605985109907047c0d381dc9903100c4984c7187f63c8262dc3fb01b2011248dc9230a5a246a62bc0a90a2d30d6057897307792b9617d8ae48d7b1af41d185d697ef0c5418988629713151c0f24b81a03a4012579c00b15e50b7e8028d1105bd2dd645b846e96b334442a54b4b9db2401257dc54b03c92bb61658bf695cb31fc5864a7585aa1ed24bcc53b1e25245618082a491db037c8a1476796962da22edcb4b04ad014e3a5805284db09b4197405380a61d9c3158a610bb62ad455c8aa709961d6a438cdc7177d1d9e02991270be61d4c438419f8a6e14d441440538ea61d9c4bc862b14ba245455185db15621aa40298a33156e441489385f3140229d41cf88ed128224fc4798b6d11062f042ee85bb026e32040cf48ed8ece25e455191270bb6014c55886a9122a441447687bc94eb0ae411989c312e2097c13d8a4905f2030c43c824500fa39424e2c51701a2358a4cac753140125e62ed876700a6449c519808b201525561599046922b1d9c50d419f94662adc55889c312e2447c500919d1c6e19047b48bbf08e2108433380bf032a197c3318831080221bc37481df033d1d9e3a987669027034428b476780a6176c89385f3102618ac3a891730ecd23b617a8f48902717cc3a890f28bb7176c3a9862314c218944f48ab9224e17cc50282690ea23c5453945db8ea6014c88285db0cee188c31285f310262adc4768a5c91bb206c45d83c0902f205c46e48ed940228cc11982b913ca2a8c89380f50ed2099c1cf88a910f2324411982b9138625c43a88a6f1b5e12fc246806d1bf621ca3b4c88512820a543de8195191111c615c823305290f061e083c3082e11c22edc7530ed1170e1b985da8463170c11847698be6014c3128623224e1da4438cab913d2487c5024769a24e486c1b18df51399014e2e080528e2340745d545d98f0a28722e3c2d115f90ef62a3851086670c5c1de4213880e3cea0acc6230c4a014c10987510b8e1d4c1998319062e0c6c0ac8653170a17642bd8ae502290cce02785f31d8a15ec2be87690666003488a8cb1035633ac3f582ad01520bca199c57b076615f443883330fd632c48be800f0e210cce17980a9055a06d40fc825d066522b667c890a90e30a9415381b501621f1e286836f00ad1da62bd83b30afa25cc058850d06de1c449218333943643a419947119232248c02b802921123af2329d17d166517661718b84877b0c641b0c31b17090b8e1718af68427014c2f987510b8e1d4c1098635077a1fac6958361062e031484b915124a90ef631a8cb108260ef469583071d8a14242be82ad001a06d21dec41306c20c5c18d91130779104e2bd8fec877b32c40da8f450556247c2848fed001d0d8615385091d89084e021828f0ae61fa476287cf19620c5c18d87110d9e491460f800f123d082e1cf8a5e80a71d2c02941e187be194a07ec31506260032029c04f0be6014c07e8213041607847658361220603a443142139e4206c408483fb0802197c09280450dd202a488191a883c30784109891884171d4c07e8053224e17cc1058ecb1d56141c2018361220603a48be800d115a18ac4b643619d963aac201850707f6475c931420b80a6449c2f987670ed203f402781e1042641a42008361077a049410581e4877b23b402a805704d21f1c315888c86c341a4200810900aa015c0149088842702c44848b330a2e469c1fd8fe300890786201836f0cba116c75541099e4206c408a84010cbe080437440fd80a6449c14690ff01fa2ae455d81090ea62812084caaf154e2ad435085b7223225e44e485f306c22db447f8c431a0248ec6e089950ca20324209883110de21c4084816911e624443b4870104d2078410943618be623c448785d70dfe1da43b383bd04d2298431589e8867b2f2c3de40fd8ea603f2105c5470c6a2af207ec33d0c56014c2f980fd04160bd48a991270ece1d448e340fda1fe449c2ad8eeb128223cc1b0875101f90d865518a5d15622bbc55540fda1fe156c775894111e603f487b89552425082e19e862b00a624541058361024617645998919131b144428780a907ee)))) (q (q (ReplayFast.packedGroup 6 0x2a741748a95152e0a4452a477d824a415c31984630ef9415e2318ae91ce13f2e4ee806915393c4e8488985152e299c52a8a9d091a12fc1cf829582ca0a5275dcc3323ee020c72f90e49ce339c43af8a9c9ce328ac62a8a9c9c632acc3548aba9a372a5c3548a9c9a0328d45388abb151e292c50191cb00c933d621a869c8efb2a6c3be8a9c845b08b41ac4c8d85d21a845574c65801a42a25facbf50bad17762118082852316dc57788f111ea2db447f89431a020a4432842958d5228ac3c589b712c629048e982b31f9a31b49178c8d0ce219bc4a0893f0a6e23cc44188290bba39c414a4c3387f614f428747c38f861e7241ac7e717a91df66c28a55152e299c54290b102423192268ca97152a2a148588cf51069118e23181250c422a4a231c1250c42118c5e38a9d09a204943108a9a89a304943a381250c5a1344310862f14aa299c51589dd0e9227e4119877c977b29040908fb696071d240264ae98e920492268c1250c42118c5e391050ebe18b44b18a55136e299c5158a852162134409090571192231c5b688e71282331c698499d84662b4a231c463024a1d1c310862d0be642448558a9d14ce28ac86d848d11e23574569434186822812488d0d51539237e53586b314e5205e29e83f30a1d118e09287e30f9e1b4420987d30c42435c231463d836e41748ab44638c42284a1dac31120950dd60e881d706ad08c618f892083870e7c7cb41258be605644ce90c7024a2ac45198aab038608c43158a5d156e19a455186a10f2a16dc8748c49073e23c44798b6d11fe2444327865119720f7c54683750a76143a1bacab70f2a29bc2468d0105263e5a118c159133a04940e190c700a617cc558875113ca2aac55b866915461a8451987950b6e30cc2438a6f21d22a8c5468abd0a5a1e741ba8933143623cc18682751779070e3a590c682ef04a40ee4125a18e1d2c4ce8ab7218e056455880530be604940bb8af90386279485a869f0db6218c3a88753223229bc5468abd0a5a0dd20e1c05302ee143c2888af91e9e04944ce8ab7218e05645588aa30be618ac3a88a5d14de08c434f86db10c61d4c8749119151a14b423581c284630fec68d8d630cb2028c053886312320c3c46f4177824a2674863823102b2014c0bb84630c7a0ed4243d12914350ed636c875107690dd68748a330f162a8c4e18971140246741198933126a32444798db1122632dc44a8e310b7208341ba8b0288c7014c4ce81770d3e14645198ab70f16431c0ac8ab1154625c43db85f309ea18ac3a88a5d14de43a4246839f097e1d4c500919d038608cc499892d08c611ac4398b310ade16ec2dc8816838712fc2468a330f16270c4b88a01233a08cc4998935192221cc489889506ee16ec2dc81c3160505de09290c7046226740ac805315d21d440bb863d090e3c4c3a8830f0faa1fb41da44878802443c75d4177933a431c3a88ae9024a0564029862b02ee121c789c86306223c4c3f690bf0ab1121e641805282ef121c87d8634824b431c4ce815900a642d436c86db10c645347a785110a1e02b405183fb0caa196c48c8045024a1d4c17581771f9545364ce90c7156e1d448a650b5933a05640298a1b21e6443c85a514d94de14645198a49132a452e159878b0f4245264998c9117f9346e8e78d1b10c54506187831110c53e9e2968fa6a16b43cc83590b50fb136c68748db0987b28ec61e89eea27f115c2034f879cca14fc3ef850f08ae3e1c3e9480980ba202289bc31d0fb105de05180ad008a05dc02a5131942228345fd89eaa25f1f843e7512d88b6115c1b78058a257017402d86e4a2531fb45ea511d8246045288cc7ed1e19409e6b186550a82409a887c6d90802443687d910b8c6a143a691c6d91a45442631a8fab0a1d409e051851299933ac4503434f8eba0d3a4e2c5b906f10ed67cf89c5076a13bc81349c59e9e0a3c2018f4f138a332285fc0d501a203aa68dd0bf2282015a243c05f080243ec332865d03661a0400a84870762346a4c9c5b7132544068c9918d22b943ee2008930a1e743b43ec50e78406428a86ec7d30406435e82e831f23e5430650e902f8fa6080c817509d88022542177cb13039a0bba574c3fb15d141d637287d899070c3c3ec4177823e04540bb8c82a0cb03943ec5015861e0c447c14c798eba44ba400c78b20c918e621a850e8b8729c45fe8a0282b3014c863862310022a8c52e85c30e962adc31c855b0ae6329c3a88a8d1306435c53790150a5a2aac0ac88c90f0e31e231cc80100a642742e1d0c70e96431c4008aa300a6170c65386d10c72286c85d87d08c732adc311857313062a342ad8a3314ba1fac524875114de405429688c916da153a2e1d0c70e96200402990c11002014c50d907510022a8c8638717031e2aac2db843921ba014c3f58a49156e28cc53787e9151a14b42a7893311e6188c52e862513ca270c4b885f321d218e41cf85c2a0eb41d4762831f10c541d618e8ec49f830c6c48480549f7f1b0c33b8fbf1f82197c85f907508ca494c0d950e58a2216c4871c0df0196470a400d0c70ea61d743128800a1bf109c28b4ac78eba17cc3118ac688e31e2c23850dd8ea2431a86cc3191db5435e30f8d1301522c7a84ed09d1435204e20090cb10262be25c4c4011711434633c9102a19f1f747d050cb9a26063a860d0c11d89) (q (ReplayFast.packedGroup 6 0x1d2c5468ded156d11f623e8bb08a5f01fc29784a29fdf1aa473c4fbf80fe128a15ece3705793ec614690428b0f1d742c34f2f8f1e3cba465c76311953c5e2c28f169e2703a47894c8d8dda32326b5c6d30fca1f3c2b985770fa203a45c885f11eea07ec332910308523ec2698cd6b1a611afe3c786be95cb1e1457247698f221da215ec78b057916a63ff85a88efb1d8c3be4f99922e3efa00bc75d002d304e609916e9e2b16dc7cc4c6b8eba3c52433c76118d51d7e3af88669e431e6479049558f1625527f4c75d24513f2e60992229f7b36a48444ddd8e9e3772797c7611e5d05963b0816481eb1edc07a48cb8746232a7a6c787247530961818c249e2f1d740314f1380b6419a77ec6591f793a163fd8e84807706c401d4d89897a3bf2034c23b00d12f763b08bdc8b4316846c44c498aea409a409c57b10252f7e1858bde8d7b1d8435e4bc18ec6312209dc5b702751ade3b18bc089c7138c35b4c738eba31ca613c51b184d3bee3ff8fe8976b08cc5da4c478eba311a622c75d188933963af8ce49de71b6c7f74ebb8af24462646c5cf191939067208b329d271a448c04e71846646e25a2cb451e9d2efe3c58bbe9ccb03a48db44498eba1122710c48f20c1371613d90789b2f13147fe4ca38eba328a049c75d012534be2b98e64997f11641d743ff80be0ffa649c75501890fbe20883ee99171edc8824c7d86d63bca62ac1db1e2d2fce119852d0f1637145a34b83846a2e0a5eec56319c92f1e5718c7d12c92bfe5328a3b165627ca48bc677031d23066e2922691572e9c51d406d8e8601b2454c2451b4e21d2444c8751c9121f65398a4d140a2aec51b88a9152101b63a2806c90f711ac7114871a4722022433c6b31d4a24fc6454809a2922d1a31ec5b12286144a061c2f901850ed65598065856208cc24684bd01e601f413180651c92373417b887510fa2e3444588eb112232fc19a8ae1041e365a1b9c867122d0cee6499226852b20243ec429181aa03aa036c06d15350a0e3fc84eb076a1e0a036c3731182049414a87fd15262a5c5158763050629542fb8a130e922b4c41a829100da3aec7e542838ffa13ac19d8783153a0a0c1428c5486771ff42758783050a00bc7318bdd22320c3c444833b07b211d400791bc852b0dcc4608a6715262a5c515878b0ec6123443884bb09d629542fb839f142618f43f28295153921c65498763145629041b9878b118221ec3f28a9d1a36474c3de922f127e1464441887115a521ee5158a4105660dcc3c58a93118204943c1825f14261d2413f887b13f2277473182331c5a0bd443c8e928c7b0dcc78987491182398c31e87ce81870acc11980c290f709fc13c8e7087830e6c23083d286e70dcc1e0827d14250f065e38a2a876b1fe424085b30b56035431a80fb00ba016c5f9872b0e5219f437543739456230409287f90f062f1c1da909109d600c42c287490b522a4c56982b904661e2c25d86ed12c6299c52a8a9d13ba12341cf85ff005a38b47a688cb10f621d41b988ab107a0f042dd8afe8b5308a40c88193021e3fe4099835b03b216a23ebc7490f990ed63fc8e6308261f5c1da4bc79182284c5e3909115a608cc3a4918712c626dc05d8a41153a0be40614bc78ff2398c5e3865708260c7418f8c88856b37a415a8296918323046978835143a28ac4608d2f15a60ae4710892d21624582710c78b0fce2b4c3e982f50f9e20d44408bbf012e145c22b90e69a5f374c3a48d2f0e661d8c5348a8714860e744fd4d2f950a34bc39c878b144a2884705c39d13d934be5338d2f0e7a27e41ce8a409a5f299c6978a2b046627e2697c52d1a5d3726807893310e612345334c898016003c7d1913f0082109c64448c1950a2a4c4608a9a93332aec85e8efa9183266454e8a671ac214b468d812111823032061c26300fa382c0614999950a266454d4d99891a2ef67098b039aba24fa4ccd0910e92266485f8bbd0a5a2c0a5deca9d130a289451d89f304660acc17c8b9b127e220c6e44b03977a28aa4ccc74916060a1413e899921f12c0e54290910ff642fc3a4876515a6144404b8b0319be38449058233130a14b415c8a731c4208a41ac82f51b312c0e3b28e1119be025c515898515a61fec581823305722d1c114892d06b2220417a8296819b07dc375408580e6033404250bfa17e1fec86d50bfa17e436a86ecba300e1436e3a48ae8a1ab42f471a8a4a9a5f34bc9134bbd953a2ef454d50bfa1221d2409290bf050a43e285fd0570452453a85ac74110fe466a82bd057216a156282bc43520ad42d606d80d506b5415e216872a9c4301345124df189da1e0a231c5ff13b90496092874308c52ba65208a2b13f22a745338da51509118e0928745152604943a28462915314b48a5477d9be22f02231c1250e8e284c3be812515d2118c2f988351152398c3f287cf0c7a18cc54d869f0be62a5c51589dd14821e2c4aa897d221e437231eca9b063e0c7454b8a67145629544fc878b073e08cc3b1848d1f2e2a5436c863c91532a6c5338a2b13f242c48a58a408efb049482b863308c617cc3be9091052230cc4548a9b00db2b4c4c28a2b12c62a5c4db8a6714aa2a7468d848d073e12fc0b2806c91533f748fb808280db12fc28c8635168e06f4499892d192222a45aa889500da38843de42919536451451590912236) (ReplayFast.packedGroup 6 0x290c55281df240e3edc7dc87bf0a6a14dc49f8b6d110637a4238883110de38224afc4f50ab616142b9909105321cd44af89750e8a474c52a8d7b0f7d257e27a855b0b0a15cc84882990e7a15c42ba895f12ea36ec4a088790e8a2a6c15c83b492eb1d1454e495f8b6e257c3a28a9b148226dc4b180c292bf414c54e8aaf0cee1cba2eacf7b05ee1d0c2ea491b89d62c1a2eac1c100ca175470846218c5a246a2eac5750ae215cc2ad85d5169a18844cc90910f16257c31984c312e926663c587fd2122156c4af82850f0612ec27589758466123445f839f212a3fbc530495f8f160ae4119823b0116481485a46218f1617545a682332122123444c88b31aae257c310862d14a9257e48d9091091a130c44c88b30e8a41b248dc4eb09022cd4443c02f1e5121c631785a9850a16a459a45d5a122161427a8299091a08cc848823b110e0ae43c58899107a2344459892d10ea24fc6ab8eb123f2199c2ea872f12ea3924526472f8ff218b42408bcc8bab28e47098a60876b392452042b5843e175214cc233147626b44ac8a7314e20ac43c88fb705f23ee47098421127e2db444182b480cb07040328743053229a4516887115490a663a1829905ef1d1451542998e6a1cbc14c82f712360ed42ad8a6514e629b435487bb127e2db4693491b84762fa43a183b58e8a0ed2374c7fb050a08a4690858101d233ea1daca9b2162202217bc29904761d1457442998b6e15ec2be82990fce0ed43a182f6876b28bc5f2806085ef1f9c17b85b7076a0c3c3e886db155a338440443b58016003c0068f831236202217bd0ef17ca238214cc74305ee02ec37484f505310cee39d872f0e6a08ec25e852d244e0cec7118933003a324446383a509710a663978d61076a1cbc6f68a8b12be26cc51f82990a6e202217bc0bb0afa15ec3a185b70e7a0bda411c72917ae1c8a17bc741138e0c7450e89c7063a285c17b8a41073a2a123a0c9210c8e0e747c142f79112271a032c1c10ab60bdc5438a6912ce28b425e848d0466019455390910f223574439889911ca24fc49988230a5e1d0c0c48d3115490196032857b0afa1f9c7bc830f0fa23e043a08fb521491d060328a690e8228b2032ca69091a28b42ad8a4300ca2a9c8488bbc80cb3df42be857b1ef228b45218a691376259c543899900ca2a824ccc9c7063a285217bc1c105ee32146cc8999146e1d0c514848d2416322c5dc49999b323214581855b21221d0c246899918662a2c7f78a90933338c44cc4d99990a4244581855b144a29b45328a730f221aa43dd893f16da1d0c693cd991a4e16026ccc79114e20ae47b4917b0cce3b2a693c0e90476349c5bc8a0c990b1d8c2be857b160602ec6428a3100c21f9c18787d10db61d0c5179145146a482c3348ba397fa2e8c3ce4c858e8202ea5f2c30f1f111d062be857b0e861f9c3a090150fa23e046424741891a08cc15c878b0e8221fc61986471c5a284472f89da96071d8c3a18be5146a43ac5128a2924162c0c51b898517732fec45e8a0716aa09f45dc8b9a960715ec2be8b0300c12f9611d874317ca2fa43a28a850e8a2a6c619c48d17e52fa63fd8a0d009a08a43178d211fae16025f2c57b0afa2c0c5c2827d061a4862581c30f138d2386005800f11c10bde3b182f6938f1f8c8624975960636ea47cc00b001e003447c43b5951e292c4ba89c707692386006892291b71a8453548898cee440a443ca4b1b322aea17bc1c105ee374a3b4c2331c910bde3cc82f70dd32894510920b1452156c71a45d58c5e1c8a17bc74505ed121e24a83a1117d0bde3c582331b910706036812521d22a8c7fe82f70baa070454c85b70e962adc5558a6f090e286c11d90e922da28cc4048c330a323d3c8fb85111cbe1ba443191cf0146358a0e0ca990b6e2aac8138ab90cee1ffc519874b156e0ae439a823314de270c4b8823b038221d443c8b5512661da4377919d15da0bd407a81eb0a6a286c4f28b0b04f608a40de8353175a0d64069804483832a642db8aab204e2ae433b8a330e962adc15c823314de20ec45e8c91110224cc0e045d580da2a643a5806d05ee3ff4519823314de123455190e9156e1e2c15c883d0e8221cc49688870baa22242438ab90f3e199c0e048898476447a2eac06d14de43a45198233091a1e2c41e8875117a0ae454c81250baa19dc41dc07d16ba3db412441c1928228cc15c878b0466270c4b8823b09ea1e7c8ce8aed0dde1da429a8d6f03d607044258da28bab01b453790e9146608cc246878b10e6250441e892d1546270c4b88aab0baa20ec55c484d83ae173241dc2b90f161e7c5768f230dde19b43358d6e8bab3ff417b87ff00da17468078a1a8adf240c41d42f785ee111e3cc8e10887b24fc63642f780da222455b8a49238e01b455185b7155628cc3c58ffd0b0a29bc24690e9138625c427a904315620a6403f853717d231fa14cc5bb0b7216dc3c5848d053219c41078e37126624d449688c7122622042e884b9087a0bdc3548fcc887b111c21e870285ef15bc46d88e11096206c04e82f721c117462e885d517c90a66729878b056208cc485892d11022054426886d0531410e0368a3321d23ff48138ab914de270c4b880c2a04f1fa47d0488980da28cc55b878b14920ac41198a6f091a43a441e8888a01f42ec3e94ffd80da2ec65378a331532))) (q (ReplayFast.packedGroup 6 0x3f062fc8c2c9cdf0ca42ba80af1cde3f0488450e7a206469c19486350aea0792872d11b05d22a6c870c7850f7a24fc5b6912519e1437623a83a705ba470234cc6991c55436e41b838100b143562ba8fb8a1a3242402f901500ae432e88a892b179b2f3414450c588f215c43948227067e18d42d8446388c629522d4c62f006216a285fc8ed0b61118e2318a92a17b1e143df8bc919e142ee8b48e52a16b15c4852c57520953d5e3c28f56a13708ac0e481d305492bf623c8d1f0b5618d462a8afc9ec73d8c022498d8c6a263284cce2b1ec5425602d805f03fa3e0415682a5031a02a4144508983ea1ca283ecb33035606844c68056a0f306a46b18662a0db09fc5b38b9104ad3fbe7758941127e23cc5b68feea0cf088c09480310325418683e864ea0a70bd484891a7213a199c34f8a9d20871e1419e4e398c6a3ae4671900e80772ccc28791f703ca403c006803b1c72075c0844fef9fde201280ac4031e9e18d462a91b4a01f235c2018f4f0a7a0e644a8893d225a0eca7fec2e90f7a250449f88f316da20148c48fef9966462a7e0d1a7035231541554fb9900e02bc48491a900a9201e02d805d100d3ed6057805b062a3e3a68dd11b1a362a5a7d6c3070fa53e6602e8b02937f010401f869c91bf237c5344485890a1eea4b5c96b137e2c327cac963136e2c327c4c05d00b602bc02a8327036a109c1274f6d843e051c0c8448597921212215c52d085536be6d782aa96d70abc5b54f3986261662242d0b10f4110ae5208e5913f10f661ed83d908561212779c5171f5a144261bc3131f291b8e61b86e29dc3035c0434e53942a339450b4cb9942e282450c8cb9139d39461898315209538d60eb81349c63076409a4e2b83b60bca709c1db0a91376e0eb8e388f631ec480c83fb1e75372601482589b7738ac3d0418f8e8a063c3b2885f1b3335245094b258f0a14b42b187bf164a22526c9c4010a2926be13e89ae9af73b245c24d4984fa2e820c7c749031d349e5dc8c849a372a4c52089dd15362a542fc82110f0e1a8466b4d0d862e3d922ecc5d90f75338625e8a108d0b12343424bb1873a00348898bb08a931a7467a85488d33010401f8698997308440c04be99aca0d745f44c8b88263e0a642cda9181e2e1262bc5630a5a38d2619c97303692fa611a8d5e97af1d8c79c498f873e263a5e6c0a905592ee62be831b0fa5063e3a2818e88d311a4298858b189a3b9a0c7c743031e27e258fc31b17610e761ce80b1163d2ec605791a900b615f47e0880788060c9a1cec6db035e3bcc2018664831f1d94708818f073a42445428a9d0f0a299c2968a931482048468d8c511cb10e760c78a67073a2f3484d8bcd12fa10e427a909915262a148588a97152a24d424684bd192a244c4818a97152a25f465c8741915e264a1ceca670eca217c3a08739100e1e1c5d8839d148a2ee4490474194ce290454290b10e812f3657c8d23177b0a3c67a4bb986321b6c7c94bb18afa2c0a4ddc55112e63e4403a49b38f7e1eec17a869f1a851d0686e890a831f1d0c5698741136626ec5dc84550ab642443b2885f1762432c0c780a90cce145428c8d2b054e0bd45de8a8f21aa29c25dec7851a1a42625dcc55b14e62a449028abb0a5a20724d9c74113761d9442f8b07153a384454989b315a52c1e2008c57219526ee3a087430eca217c58385812266154407380e91a560ab44b9851505e6010406b807513752c1e3a1874115a61d9442f8b03153a412c5838bb19c222a4c4d9ca41024242c454a89b319c92c1e30f867d1a2607946958dc69607016c05785110a2e109c695828f0ab20aac06c883f137726ec2038015036926ee20181b100a926ce5e48e588e832b4c3a1876510be38943f18413136615f400588e1001e0034770874093671f8c71287d322260c6c8ac49998f161e4455d496782be4022438c7eb10e2104c6539141218921c63f587d30826450242fc15f2015141e283854b0f5e352239dcb731429188625e854f8a5a153a2eac7cb1f2a48622a7c92f0a9d070618e89c682bf07040328a6f21d22a8c51985d50aea15c42b988631572014c310815f0b6e2a64555873b1b26022a39dc7ff044219dc363872282bf15cc55c879100a608cc55190e91b6224044998dc302bd1af612e8a1a82bf15cc55c85750ae2218c246855b156e057c7f78ab082bf0ae42468d5d1192355c52e82330f2220f443a893f11e2077c4e189710ffe08842408cd90e561a7c36386670f8a2aac3d286510a6a14dc0cb819b106235bc42f83a30d7a01f42ef824902be04f2310c065038217542b98ab900a628cc1198a6f091a2a8c874855b14920ac431085b70b7216ec54c8aab0e7619fc7288c9110f220ea39dcab914920be411989c312e22adc7dc8fb71c26108429b893f16da220c6f48b008c432ae45de8a488bab01945d845a18db61fac11086771bb63e6214cd0d11db501960e080650baa0bdc2b990910ae215d42ad82990c423de455385a10116397c50a45a19ef21ff41108a1504fa1d1418490ab0b420d62310c7430e7a2d344ba862110e21d1439d8735152e295425f886690e31d14018823b1536295415c8d5711922e34716887113b918863fe909109d61884045895f850a18ce319878285331d0c39e87350ae642442b885750b0a156c27a829912be259c4dd8f79154e) (q (ReplayFast.packedGroup 6 0x344c4a980a916c920de3a1828f007618542f785e90d9a3e040da80af0e9234ac154439580761d0c41b83950e8a2d625bcc77306a52c661d58d1695d70eb45754395872a1d0c583c7451a990e5641b803b072a1d0c4848fb916322ef43708e5d0c362c1a58cc7430c1e1b843408b80906f0e5401d8b331bae2de470e924d0a1e017c22b814d07e6114c611861d203a3cb42f8477ba16644c2144c28924a10e563bd805f00ba1d1401d83950c360eac43b845118ea1d0c4848837002a2c642458d16906f3e6c41b4c758ef600ec3a28b331c3a016464c8a12872b1dec3a2803b0e860e545accb591a990e563a4874307292d6668e8b5917790e563a2803b0ef62de454e86931c3a0e545998059197240ec22984370a2602a402281a5054a0a2463a814502a238e66658e3899732a7488d803b163232645848ccb197138e688d8b091971387602f805d05ba143a65cca110ac632e25bccb330daa3d3c6a180588ef71d1401d87430e9224245818b790c361dec5de8d2b0dc20a948ba8afd03563c0a3bdc03b16f2186c48e80a90e861d2458189090ef645d457e907d075200ac15282891f652de63a187451bae2ef45bc8d4c9baf1d0c3a2877b1a9b2a74268c4d115351b864848fb91cba003c006802b0dc12de6484874500763ee472e8b07801e18f257ec5ef0bd2080437348d78c3a05242f7477b92121d1401d8fb91e9e18f430d86e100561dae6a186d700191b8682d86fc8c7b0ebc37e85998dae412a1c9c6e71cfd0ad63518a6a853f375c54842878bd6053c08983931ffd0a0e2f886fd02260e4a0c7ca67153a048470d41858bde3e042f440658c3a0ebc58c8064829b115c22985e880db17ac22d85ee80cb0ebc01485ee8077063c01d87e50ae6398c0368319063601942098c8480cb00ec3a287490e86063c2b987e500da398c70383170ae61f3c18d83330db2115c228911b0d2618f45208a9b0a3218d44fc82c31dce24cc49c8879104a098c506851705ea0a8c14f832f040e077408b8c0a80771d94569806500763524084c745142500ee3a287490e86063c01d87f9021215c42ba8283029a13ac31684810f063ca4143862d211243e40c2414d8506063c084855b007642443a28743029a42d42318a1d143e42ec2cc861f05ea199c68990bd055e371a0a6c283031e04242ba85710ab600ec3fc87450e8618bc0188b85043e1b840a69089210a3a5423f818d056a076434d414d843e18bc3a287490e8642540a68d4d05691b8684885990c3e06bc17a86671a26287450f876b07670abc85e4283831e04242b8803b0ff20a0c275862d09021e0c8158f288507063c08485710aea41b42ad803b0e8a42d479c87450176118c8558a551526244479941098e8a0424509414d843e42543918cfd21321a6a084c18f0e8a00ec14181090e921b840a683b305ea374c46b8519153a42443bd48d788f2017c3fc850f1fba115c828477ba24a24447ab43b3831e00ec141814d0dc2017c84d82570ff21de43bd8afc850718b4141414d8e861d140c78fb520960c4c484891d00761fe41d9825711da1dec2d985af04ba11fc285814d07320dbc01446e1831e3ed401d87f90e8a18bc141906d08f21b8405888ed0b622d9c29e863502860e64112912d0e511b8628885170c6a0894413410980761d0c0c78b07021218ec33e861f160e2e1484880af1f72442428882f5035219f428c8a1d0556197c50f82af0d3e3d5a084c7451e723ed4825403ba1221d143a48743031e00ec2ad810921fe2a6c54e8eeb127e2db448641098e8a15d43a1857120961d2470e81af021243bc8738e951c71042615282ad015214242868e2b20d100ee3a28a1302121d0c84887450e9200ec17a90e5153900ee0c787431f6a1d14084911b0dc200ec5338ad3123a242446b8a9b153a2de473784531ca2143a737c47509d61d148e082ed0a163f741e94b798e8a1d0c54e8a9b1f6a412c3a1874522362b4c5bc8e518a32443a5bcd07d054a0abc68d48d784fe43d482f8f6521ba235a084c7450e921d0c0c78b7903ca042473790e7040638e634e81db12a23bf46d7410983ca247448480a9200a405471582890212235a0f2c0430a7a07925bcc18f0e861d1484887491ba62de417a8e5123ee100429e863512a2469c34f866721c22a725bcc18f0e863ed43a28749123a02a45bc8e3923ee100429e8635200a38ac8da4e39a09606bc7c982a51f02434201dc7430e8a42443a4818f153600ec2ad85710aea2a7482587851426387488d8fee9c3b0c4c78f8f9280771d0c3a28a9b21221d24569803b153a43fc88d8ffd14820bd41618a1316f2346a01dc18f0e861d1454d87491c3a00ec1d883b320a63d3a01dce39007643bc73790e7073206bc34e81d903b624f488b8f45123d00ee48490d5201e00ec6718d4320a63e048654e399c7243bc73790e7073206bc34e81d903b624f47a291ee9c73242486a900f007606c46a1863520a63e048d54e1d831e1d0c3a28a9b0e923ed401d85410c6a06a48298e511c7224247158289202a3872829c6350352150429e851920a6100471c8e2b0cc5221e3fe84eb12be221a887d149185d06163168185170a1ca439581fd220b353471582a4a1133a548448328a1f318b40c28b850d8e1ca2877c53d07f645e474a832903f61992834cf3b159a41a2875c5b70ca1) (ReplayFast.packedGroup 6 0x332c1448a1d12b644d20f9c1f703e617aa144c92d16aa265c54e41a583f207f42f540d98e8600ec043845d08b235cc92c80d902a2284a06cc03b0e92021c22c845d1ae617a422a857100be017406c8d1d12a22ef4219865315d6262206cc57100be0174349804f15d62624329828f1a5606d47a2408781b200ec04381a50c2a1fe43658479029a1ca439081d52215069604380d90b3218f401d839501b2021c144874307261d1488d90ff0a3214f431a901d034a0a9417a830119962a6c0f2833d1539166606c83950076021c3a1828907261d1488d8ad321fe01b40a68151021e143c28c8635137a0bd454d8a1f0b322e8c15ac2b514d91666665833c872b021c06c8599072a18f6287844b1fb90e56043805f0076166430e822f0c3603643a183930e8a1d2414487650a3218d40d28395022a38d415282f50c790e563498151021e1d5c1ca45998076036404383930e8a0054144805f00ba1d0c3b2806d029a05140a8850f065246cc675859908ea2c62370c7fd09d60f6c4af802e872700ec04380d905121d0c1c9860f0d26013c575924d0076183c3a1876512122ccc17a85190c7b079488d90ff1c221e744968b5516a22a721c9c0d90076021c036814d0a1e145c29e80b100b20eb41b785e908a21d141cc84eb07b600bc0a58a128513100436a910c810f036401d80870c2a0a241c9801517c600341e5c0af1de50e4e01d80d9010e0a2430a833900522e044c6853d0726407431e882b001d0e4e06c803b010e18541448339005226341c9863d064e0db41e5463d8c2a016c0d08c7505490f2e1c9803b010e185406c828906722e0428c87430e9217a40c2869f015e1d1415382f5062a332c50e8a1f224a3d5a1c9c03b010e185406c828906722e0428c8029131a1d0c3fc82af03a63154391869f0d9a003c057891d05ea0c546658a1d1eae287a144c6c10c760a0e0d4867d0cbd076600a801100b60c143738282826b043c08881350be1073608781110bd604d65ac82a4810f073406c808700761d1409a861b0ee61ddc3bc8f1d0c7a284a09ac0151de602bc006814f035649443a287490e862bf463a828703ee0a940ec81d70ffa04d414281910f060f2c01841d9802a32e4203850f0a2e15040578288839b03643a180870076076430786930c3a1d2419c8131249a07344c6804318f60b448ba80af0e220e4a0e6c1cd03b10e4e19c924d0c3a183c3a481310e861a4c28b851106da18d41c981a1232a0aa20e6c1cd0076186c04380d90ee61ddc78e88ed123a36bc07091748c7b18f4370891c91b3236438041cd8076186c06c87430e9232e404182af010e183c30e87650ee61ddc3bc8fdd1e3a18d40e683950c7a0ab4370c25513a202bc6d4463d96b20c4c0708f7483b3021c06c874300762bf43a4833900562e041b683a90a7a18d4193805b18ea18f43a2869303b21ff463d901d205a04c20ecc0d90e8618d40d082a5007617ac34f87490eca0abc370825d03b11b860fb8031212918f60d087490eca07cc0a981490e8a1a4c09881dd18f61666157839583b207966dc8a9c83b32c2488d90ff1c22286446c8cd6810f00ec06c808703ca186c3a183950c761dcc3bb8f1d01c2003492881d91cb90e567dc876a83cb021c0d880d90e8600ec3b2863b007e1d140f282f518ea0c540578511055614641578b130d3e3dc4665839483cb3ee437081d924a1021e01d863d0c1e03643a181e50c76021c60f85991605307e5998eb90016315472e4b0392a6100c4a840878c7600fc3a480868c7b03643a1803b03ca18ec3a4803f0c7a021e4038055010e20fa31ecc7512121b8401486830806003c36b8950872b3d5c54e4339816218f459940d98076036430a8395183e00545f18b0300ba1b2c03688770bd2054481d83290ff61ca419c8df0998b34ac2884cb9808234a260fc03b01b2185458186cb029a17a428b83ad1cd92c0e06c8743072a00ec30a8b02960f0a3c2ac81b501b63d12582c401183d03663a180d9160a2c1a60fc6d516392c1601d87451a3a10045de850e8c7b437c60f40d9872a036431e83050606003231ec74300762c143078d4d00762c14307861d01b21d0c01d87490c7a00349288e311cb92c161ca874300762c0e63a83050c7b1d2458140d9872a00ec31e8305060631d406c91748c7b1d0c01d8cb90c36183c06c8a9d072a187431e80af22ea0c4c71c463d80761d241ca8cb901b22d643a185170a22109c1478d2b080e37e41b688370725036601d861b0c1e1d0c1ca80d9015e02c4151863d1e9e2ef458240d98076186c30787430a2e144421384030ab2036441f80550c7932e63a18395007631d43a48f9898eb06145c88adb0bd5318e06c883e96b3080c373483783fe17c21cac3950e86242401d8615106e017402f86cb00da053443b85e9075a113402c814502a2044c67582ad01522d643fd901d0c721c825acc39b0c2a426c66286670d162a746c28a1d141a318c50848378076185441b8b5917c6253c0064b598ff61d0c484803b0c2a2d640148b81051e3e240c2800f075208843668822906f00ec30a883717c6003405782a70202036c2884101820203aa41bc743121200ec30a8b5900522e0441b836d064e145c36680a90bd615640f98435085a1c92014c029005617ba5c0c50f0a2202bc0c2836d00552d6648486e10d82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202c5dc8b848b3315ec2be85730ea21664364898d1ffe1fac3ee87cb0eaa06940f982ad054a02a47158cb909061c922ccc57d0af626ec2cc899693771d344dd83070ae612242be8693131e1f0c19981a5086e407415249bb860e04ba4cbc74d0e8e15ec2be82870ae6202c4c686df0f863cfa4c7c57b0afa15224c6ccaf1ffd26263ec80e51de6145c4bbc36d0bd1256e02d87d901ca3bcc28b801506da39fa14ac6dd052924f636486568f8f1f1c4878b6d1dce463a46cc31d1d6520de18e9020905706ec8ad47c7961223621eccb2307b117562bd857d0ba91f0e2bd857d001d085e8928d1a8347068c10b82048eff2ed45034779926627ac52082c30f491dde2bd8b968ed713242fc898e81b3185406c463d8fce15f478645e18dae3c3a2ecc6d5213915261d781848727052c5b34333829a0db40c242798c3a052c13f8e3f0bde2b6c12d41018dae1992014c087005215f418d80af1772381c73187db054e331416c810083b30c6c0e640d98d923ffa014c087007615240ec8109062e0e4c014801301620ccc5d982a70af6404c64287db206e0e7413c80d887270c5c64c4029810e042418b803b00520e4c2bd8c85206e1dfc81040298212021c01d80290af6166664286df1f8d1526043803b0fce0c1c70390210af63212242c015001a0ebc36f8d36850f003488986df050d0e6618c9020872b1b7c02b83a90bd10e4e01d860f03b20ccc01d8087045a412c043803b0dba01645758c9d1f350cce01d8087045a00440588b330016145c36e840107e63274583422d86322e4a014c087007600a41098c751726003a109c6dd075a17a20ecc0871cc600ec2b987e503032e5c199413182a617b206cccb91a56084a043c087030215d401d81310c2a036437480e9015e016c7eb81d90d8246a474041d9807603640988181010e15d405780e90c2a3f5c66581350e86156c87f81cd050e154434f8745055e287c2428a1c839b016c21941818076021c0988615026a03643fd81810b01063e5f1800c830304d40c0800d072506063668221007a33f42cf8d7e8263021c09880e9015e00ec06c80e300b6060430e89730ee61de411641818e8a021c09880d91fae332c0c087430aea01742ad81cd03b20e6c1d7836d1bb20a3c67a865d0d3e063a0ecc087026215d40e68d8501b23f5c66580e9015e06048d4803b0e86016c2ad85e90bde1a7c0aa8cef03b201545d980750aa2196c03b82af1bb214641cc828915222ad41ca8a6087332acc52f8a8f072b22545db8c3883b3100c1b781d91bb10736043813101b203a4057818123522bd40e6805500ea3b842a842898f0a314c3dd418f9b0a2a7454d87850f762504463818e83b310c41cc41cd8302100c04381310aea00ec06c80e90e8637641478cf50cba1a7c28c80af00b6156c1d485ef06de0dc4218901d0e223cb46658cef143e35842ec8fe512810606043813101d202bc02d80d9007610cc02d805d0dce00540ec8e2f050d04c60988743010e00ec0c081cd0c1e1f1c1448b0500190a2601d808701b204c43a18181039a183c3e3828920950cf623587c285131d0c30787c70c3a496422a845d1a3a43ec0aa866512ee1524180827d05422de20e6c1350b01060601d87430ae2060430787c7209506062b88c75030a1dac2b88395072504c63a1803b039a183c30e80d9010e1d2409887730ef206042b88d4c830345d49288e35184904c601d81cd0c1e353401d81cd0c3a183c3a481310d26186c06c80870ae245d41818c7b030249341d78e6b1765060631a80d90076021c2b89175039a183c349804f051217941b685150152011421b859f01b200ec043857122ea0c0c3fe81cd0c1e446c2f9855b04ba1de46658a9706b2081c50f8181142d0a261818e6b06de14341fb824e839b00ec043813518ea45d40d282a50076021c87f855b055e1d147598ccb143e06ae50c8a9b226a24b46858a9481b3021c01d80d90c2a1d0c09a81ab002a2f8c0068575015e03a42a891a90e9234ac65c8c1c835700ec04380d90c2a04d43a1874903561b046cd8283210e02a40e685751055073663a83951ffd06ae01d808701b23c4c30a8749026a1d0c63a81ab0052002c0d28bb28357185409a8c75001e160436681a503e61fe43a291050e4504d622c845d0bd103663a180d9010e156c01d8749067a1d140d58779026a02bc0748fd523520a2209ac03b010e03643a4833d0e8a06ac30d861d002a003492887c71c6a0ebc09a41ab8356016c05780e923521b9c14341ab98ea003492881ab0f8e2f340e6433d80761d2406c8087067a183c31e85990f8e412c057877700aa100c6ec8bbd0cba013c2f0893c8b33166431ec03b067a183c06c80870c7a42943e3ce5d0dae06bc332850d1c2636ba31ec0870aea00ec19e860f0e9203642ad91750c7a179414487791bf50a266658a1d21fe0a24486463d867a00ec3078693009e03640438e6b0c7a2ecc3e382ac8c7b2d6441b433d867a036404385810c7a0cf401d8749010e02bc415c0e90eee00a42018dd91a560a9a3bbc0e913751d5e89287a08c7b0cf42ccc087226600ec06c808722ea02bc074843398660ab219ec03b01b2021c2ba818518ea0e4c1ca874506790e5636b81af0cca2ecc201802a872715d41c1800b00510cf601d80d9010e15d463a9175034a3acc87f80870ab6) (ReplayFast.packedGroup 6 0x260c874855b09320dec04790a686f7229c4528b6d16623d744b4408f8f1608cc243846b1c4614cc29885f7073e0efc1e1837b126e23ac047437b9c6e20b444f837a890f16e42434aeb82f6208c3a3857302aa15f42bd8aeb0d860564754871717092bae3a3857313062bac2e88bae95d715cc0aa8a57150e311c55048238e8e208c6fe4997873a321216ecf791f1a28520bdcaeb02f60b7489481550e8e3a422e8c5f50bf6296a16ec17b15d614ec28783df0e9a05543a382dd14ba2aac5518ab7132e2ac43f485d0932f16dc3c386a10cd2418457742dd8eaa05ec575853b0a1e2d8c4cb87e9160e11fc23c84070f9e1b4416e80e50fa5265e5758b0302aa2c8c25d8996964705ec29d850f16c605545828b39163344ac8324b078fd22d8c29d90be96071d1c0bd8aeb0a762d8c28780af160605547484b058a761d4471484b496073b0418b84571e3d2bae3a3898d1bf926ee7608a1a937311846154997975e2d3c73385fb147209944f8498f8fd61f4a4c6c1550e8e1d444c1896d95262ebc47cc5fb14a9120e5608bae82f71d1c6fe817b02aa1d1c0ac8573130615f42bd88230e2e120a411c75102aa1d545498a55148227e42fd82650edd1c5e36887eb0442208a35ec1370d79120e7bc88f90bf62eba0bdc7510e8e0554560857313061d3488d8baf14ba2aac5468ab113722a8a0b8c0ad1de505560bd81550a7615cc5b18af91e9e339c07283af17223dfa0aac75102f61b4c0b8848319ce1f3c5a281cf10260ebc7bf85e9172207fc30c871701ca0c7c32f83bd034e05520e7c1cf12af1b4c3e78ce70e8e151c2a290fb131a202c279c3111ee9073e67386d315f214440e780e51ee9120e0bd86d302e21d1c2bd857d064e252c24184f30bbb1b4c2ee8403075e3dfc5c881f91dba1c5c32f45dd8202261c0fd8edc890715ec2be848502f61b4c4a5832702e21d1c19c83af0e9a004c201895716050ce675b818482f71d444b6817b02e21d1c19c853b16c61d34287898f0fa62e4c3ec87e90fda1a7c36e911b09063224871890f015a265c25d85dd0b59265e4cb8b09175e2ac44f28c2d1491265e4cb836d0bde052c1a1ca1b067b40a45a743398e8e0ce42a281710a32260c1a1869f0d921d1c88d8a99228a0cf454b860114a90d0e19c85450e8e260c0bd87cf06861fac4dd875514c12b763ec829518e9298654c89bd9aa22d3a4ddc17b12da26ec0b885ed137926ee02e89888bdb1f644dd831d02963ffc22985ec937b05ec3ec896d02e2145c0728b9f1377085419043438fb21d1c8768a1286731d1c4c1896d02f605c43aa874d131e1f6434f86c906720d0c584498f8a1e05344c7434382e205ec4b687470e9a26341a186dd131e1f4c4058bff1425265e56e8054931f14440728c748687143c3ec8343062205347ba496d8ea225b219ecbaf14ba2a34558833d156d263636f8b930f9e0c3c405496d8e8e431a241d11b16da407c54d43438a22143c3ec80e50642052c73d8f748673446c8a28baf14ba2a345588ab71466280423582b919a9073e3a386df17261f3c187874d101505ee3a8817b0d9215cc2be857b06723ffc4b685470a86086c24188230e4a1f2c0e7834292db05ec2be86c906721d1c2b9817109e7263c19985e91b6e0da427945e58fd63c2219cc747153217cc3a385731fcd06e6009836d0bca145410280b3007e06e20bdc75102f5085636f8f0e82f705ec3a38573130615f42bd898f030a1f0c10a85eb02922a645848bae82f71d1c2ad85730be605ec28c854502e20ce238ed10714ba2a345588ab7146621ec5004339a28a1d444c1911b175e29745468ab11ad22ada0bdc5f30e8e15cc4c1817b0e8e2ebc653417b8ea205c43a687470dbe17cc2b989830af615f4242863f20220ebc1b687550026145404b80b31de200fc06581b902f60bd4187905d018a45443b88c13156d05ee3e8817b101505c60b886d3073a0c9c5c48ce706363dd2193c57b0afa3dd20b8c1710d920ce419387cf0fd21d1c4c189bd13551c6e575800e867315ec2be8339190a0c6409743398afa15ec24281710d920ce47ba874d1962015c3f580b11e7636bc203875519710ce60b883270d9239943e18b6f0e3a1c5c38d83390a1a0db48fd82ac8673013c1b78515086e17940548d19008905c63a88171064e0ce40278e2918321a4a19cc3270e8e18fc0b8822d0be60ce429d8b630a1e2ccc05782dd12da12140a286dd1cf525b6171896c86731d1c0b88983131a265c2a28ca10dba2a6419c8ef3015e121400b49978e8e260c0b8822d064e17cc28880af0e9a328436e8996931b05c41168aeb001e166618d894e82e31d442bd83270e8e18fc0b89093009e3be480887c282e315f42bd8c85064e1d1c31f857b0dbe05240b883af0be105c63a38573063240842cc83270c7e1b7c244901106da1454054874d0d26202c21b901d043a05c402245998a8e150c2a285090342093c40543278b321d444c6822d239a38a41098326931b16642bd857d173206122ccc7470b3226f44c686c90f9e1f643f487eb0ea2260c3aa80c522a22d3c54c498d8b3226f44dd898c937b08b476083170dba30d464249bb845a14ec5b1850f015e0b740a68548932f2ebc431498d8e9a16644c683070b321d1c65086dd0672260c116894f050e003c00b8862931b1d1c65086dd045a)) (q (ReplayFast.packedGroup 6 0x6e41ca8bb3016207e40f8903715ea2b440118d4e837317cc36f8215161217ac0a987531a9d02ce010804f0bca2af45378a6d19de275c3018bae809f008402786d1016600ec7e889c6816702cc01081b910be013c0ac8abd068622ac75e8ca304be0dec2fe8c31028f29044e9821f0256062c0a3833c86f730c45214343804202cc0dc885f009e2af43688aff137a3af412f8ac30baa411a19cca211b4e27ba0dcc0b3009e008455e81df0ab643640dc8aab151a29245518a6f156e16dc3c390090a5a2a8c4e1897121d2242c49988c71b622e0c70d41b9804202cc55e83390ea6299c651900d03720cf219cc021157a15f42bd8aff137a3af412f8ac30baa4232193c8f9152506e60a38c0e8167013c059860d0da217ac0a98021157a0d0a059c021157a06e454c8a41016609bc5a741b980422af40278a610c320852027c04f0e8a2a5c0278021007600a40dc8749009d06e66b086df0ab606e430d8fc7142508663ed8a1c837306e43ed8837142506e652a8a2b150a27e454d846b2162388a027c1b9200e013a0dcc04f0ea600840c181b911b2286a0dcc04f011e061e0c38753152d061e301875301672774509831d2091013e0108abd0ab6013c1db80b321d2061c4b88aab15622a345008a491546217c537848d0b6e06e410c86690a5a3d343c38fa708d232544998235118e0d746af421984322b020dcc31915622a8c87481b916da2a647a682198e962ada0dcc8f10d7a05a20c3c1871516291c0d3cb2b13fd061e059808f159e17d45438b2b1485060e55e84828167013c36f80b31532263456840b38dbe013c0108abd01662b440a489bc81671b7c1a789f901662a2c5958a46816717cc3018f0f13b9023e010834e809f008455e804f0166217c0478bae8167013c0108abd0afa15ec2ad86df016614640c1874b10161f4441b81ff18ea41c42f9871c83072a641a785f3042a2c22059c6df00422af4059880b0fa220dc0ff89ab0bd502ce027818703061f2c3a5857b0afa0ce41d7836d002614540598ef10d2e1ed20c3c74b042a008458490c883071d2c2bd857d090a1b7c02780210c7e05242f883af037218fc2f98abd030e40dc84f404f8afa15ec18c804f0dbe3e0412e8e90811f174452b86011541013e18c87d11016060c027808e8307152c2848218811f202c0108abd0e96060a027c04f06321f4440581a50f5a0a92027c31906f60c643e88489011e013c0d384370a1a1eb46d741a7a0320efa047c3190f521f42010c08f00421c5c2b987e912f1068e85b8b4e82fb40343b7417b8fd61f3a08fc14b2001031622985168103054c5e940238316008c1024073843e3672010c475004215cc29d850f07f61d1c047875116c62be42728081014e390403980ad096a470c36d87d9061e0c740628a991582448a040c75508ea00842b98b63011e1d443a6853b15f23d3c040874709ca047c88480550776037c0d38ce70b5e2b0454c87ed1fa646ac0a19122823f36a4431800d00563dfc267817c8103016c36d811f0345008601084750e8e020419384af02f62be48e88510864f0204047802107120e3423a857b0afa002c36d874d096647c44a840c5972231d472385f08103023c010838d0e8e020406283d482fb2b045d78918818b023c1c4837f071a11d44ab8ce70da62be41dd8c751c8e1bf2040c08f00420dfc1c684750e8e15ec2be80810e9a12bc255832712c205f436d811f018a18dc01783d8864f2b042bd839d176236cc65340818afa15ec36986fd064e254c1e38be08043008423a808112ae1d1c3a883d592c2060a0e7c05d08023e8a010c7550041068e02d839d016500860408511004212d425d874708ea1d440e78183a1d22b0486640818e8e020423a896102fa1b6c4a5417d8afa15ec0be40818eaa15f42bd874712c202040becca702833ef45a740818e8e023c23a89970a661d443a6857d0af61b6c040814122fe34ec23a86db0e8e25842be8075012e14344988ff50cca0bc4333819503f607c4809880b06a2097c5a78a0114662adc7b48e4b1ce1050608f8991018a145431b802f1f3a227c1eb411f808200fc4a8869d080647b2062c9910a2a100c1fd8057008a047c0a09024810311d436d8747011e265c29987510e9a15f42bd8077095a36dc20183fb1f3a227c1ea83d3090e060c0be902500ae208c0408045228e068c33380c5061e28748a8877e958b09ac4f545338eaa11d436983270e8e1d4446c85331435265e2be857b132e11d604787170a7615cc2728b630a1e2c0c652805d08ea2b142d54b038e2e15cc29d808f16c6139470784b488a7114c1b68ef295d701041fb805501651c5e3a887470e2e2a624c6c1531435260e18e825c92d3097c5a747178eaa1c5a44fc36d17b1105e20e84170b15208e18e905e8e2f1d1c299c9610a632fc44fc44878c6e0f0e01783d6877f371c7b1437b90161f42047c7510e8e023c54c417b8db6320c1bd4155963e218a047c08f02f626348138751011e26340bd853b15f2143c1fd808316c60efc06f85ad097605543a38482877f1d1c0aa8ac1011e263429d850f16c60efc59c8bed16090efe4c6817b0a762be44cb437b8e9a40d2047c8230ae615ec0aa874715d6329c0478ab102b21c5a047c74715d629742b98a8d02aa2a8c2fb817b194e0e74519839f03be1d3455b89c312e2) (q (ReplayFast.packedGroup 6 0x1b3c4a78c84843302bc597421580422af419e41a7969e1d4c5614147827a202c01187cf01022ee40a3413d8102008c09e87e118ba069c10a8a190f9e1f4c1888ae3191108560108abd05ba008c09e874b0dda2b0410c81a78fc23eb209ecdc3071a0204011813d034e291c4b28ae30461069e09e838d00460b7410a8ae315161d3c0d34215804602041498215069e41d2149ca8b0c8e0c7c4b242158e9e2cac5e3413d85ba008455e821480071e5441e82371ada1e5411b88110006216c458841503320a4c6c7813c842b1bb410a41cb839606d21c6ca1b01221d3c5618ebc87130c6c3ec42dd8102008c16e87e118ba1f4c5cb90a2869f0c7c0db905d21510b766e182dd1b7d0d0e0a5907085bb09c40108287957a2d3a120c6010c0627520fdc6dd2095061e0a2806c82b32a5c4bf89dc828f1b74642408f975e29ba040c021010200ec011802900b61b7c5c987cf063a0c3c3b98adc8103077c011802109ea056404090e9011e2a8c42f839d02561b4489b8a1a82572adc555878714de2a344e18ab1030e44f479e86690ac224d440d890311620fbc4c9408f80422af4011808f0da233b489b833c811f00840118081011e04940fd8abd028e04ac1438abd0eb5062e3ad8ab282572a848748abd00b6017c8618b4f0c06097c4ef82411f0207dc0c5812b089227ea120d137142907ee011802103f61b4467691370481023e0118319011e1b443ec408f8102008455e808f05ba17d42fe89e3169e097c61b8a1886771d4c4ff42dd9542180c4ef8b4f04be30dc50a414781661b440a34219975e217a0acc02302b20862143c05b00be286489b831d1e3d08666e1874b03f702040dcc021030505fe01187d882b31b4456a4147a26e2832015c013005617c2040c02300422af45c9831d00b6017c4d58c7480570db47d14023804215ec2be80230f86002c006802b010200ec825860f030902062be857b004600343e1800b0c8e0084470855b194e02047c18b85190a01843108921061a05fc64f4081804615ec2be8ca7004223843a784491341013e4d08b5f15e5005e005800d005636a437680171676412a011c023009e051c0408ce102b10206010803b01023b7436d81530ee617aa0acc1590042156c011839d009e00ec0408edd0fce051c5038a090a9e28420acc023009e008401d808104323b720a3c023009e008401d86db0122054c2f5860f14cd0206010803b0db615f42bd81ff03f631d47bf86650c363eba027c04f00461b6c0ac8ea903720e74010814710be43a455e855b091a0a1c040852d175e2b043a98acf05322d1c5f98e23126632444638b77074a386a14cca31124e28b2040c02300422af40278081028e0e7442f81b902b20a1c36d8ea91566249c55242878db63aa40d1ca870eb62a2a0acc1b900460e74010814710be013c040830f0db615f439687eb044205642d08cfd0e46034c12f81a28373008c1ce8021028e217c55e8a6903721d6c53641b98042008c1ce804f0afa168453341478042008c0278081157a0e742ad8147151a29bc55b852d00a228cc5a3900a828f008c0108abd0db6051c0a989b50bd5051e0118021157a2ebc5a785f30bc23502040c7e117c9013e0108abd00460e742be857b0ab6013c874885f010206e40ac8287053228fc5108a4b148612340a389ef06762fca14cc021157a013c011839d10be30c4143c02100460e7442f8241063a29a45d785fd13ae40fc5f889f28483283410fcc311411051e5d78b4f0bfa097c0a341b9957a202c7c682dd03132ebc2fa8a188103008c14c804f01021d2c560408180460e74010804f069e217a027c021157a008c36d857d0af6013c0c48a1b0102054c2ee85ea8313008c78886db175e2d3c2f985eb02a62b2a027c02300422af41ce857d0af6156c027880b1f1a3b7484b81ff18ea440c7bf85f30cce0e6c5d78a4914de28cc55b848d09720acc67c8f20809f062401186db0af6286c7c681530be2141c0278a988313008c0108abd175e17cc2f0874f137902460108a0c809f19fc5688acd075d008e010804f004600ec3f38f088047013c2ad802109ea008c87480911546217c0dc8871030f2aac55b878714de2a3455e8ab1227a19a479e8f37126624d446389031c36264c1d188ae8123008c0108abd009e0c3c0488edb0da21fac110815919fa1c8c4b480d386a60d6480e82e103b6034c1784091804643a40108abd009e156c0c3821f03122a2c554924715662a846518ac10bfa278c12088e50b1a024475e4241891a2d5c5b68ea5112a3ab403b82af048241fc567418983122a244938a9e8313328c2fa8a87154a06240288f3c843f008c0108abd042b1d2c24141b98fc20c3c16a82a503fa1f420c3c021016729b43ad8a68804700840278f0b0dbe179455e857d0af6156c01191450166061c5558ab1151a2adc334852d0f3a24cc49b88c711d630e452e81b915322b440c281530736425c70d41b9837229720c3c0b3009e1b7c2f28ebd194617cc0c382151f8e353a059c04f00421b7c2f28abd14de29b40598a0d14ce054c56840b3988a293a011c021009e3c2c2f28abd0afa15ec2ad80b300462aac5588a8d156e19a43c3852d0f3a24cc49b8c9111d6225461c807714ba06e4143883f072906e63088a98804702cc027830f0dbe17942be857b1d7a328c12f85f3050e) (ReplayFast.packedGroup 6 0xac00b8573034600840a3c6ed028d068e36f87ce831708d408e824a82ff461c4f6402b802e15cc01591370402260a015c02b1435051e50684c103122852015c017005600843f687e9141a13040d384c1090500ae00b805b00be15cc11686df172644dc0ff802b2046284a047c57d1955020636890468047382c5144017802e1d14010801700520204011803b028e339c36987cf0fce023c49e81831b1605fc30d85eb0a220a3c5de8dcf0cbd060e09584011a3a18e42ec417f8042005c011803b028e1b4c3e7802919ce2d140bf83af0ee617a20a3c0170e8a051a0bfc021005200ec3bb87e70529051e00b80210052023c0a3863d004605fc3e9831f0e9228345088a1d0f9a3d2c569417f82fe1f240c1808f002e1f8c0a380210076008c7cd8f9f034648dc0c541a380ba068c7ec8ef283470ea41c98d168317005c3f18021011e446c0a3863d00521d248a28a1d0ef23244878877a830705fc3e480170fc6051c31e805d011e0084014803b0102008c7cd8a13031614642888dd90306066e1b683ae8317008404780231f36005c0a3863d00ba00a401d80810316060c77985170a220fdc148855883071a4c05680a316e63264175805506de2bac02283930305062e00b81470c7a1a7c010808f2236290401d85e70b26096c13f8a970f8e2a6a0bfc017028e008c3ec831f00ba008401d895b1311051e0a38017004200a401d808100462e5c0a8c00f001a05fa0a3c021002e00ec040808f00463e6c38d87e31f3e00a40a387e706421f240a88c23031605fc22f805907e6142c7f1855882ff002c779817f1f45062e349802100521444287817f00b20fcc053804503161d24175818283170084014803b0c3a0b720c1c22f105505fe0058aeb080d054601080170052023c3f18a2b0046446c0a382f5018a025c047801715a6200454d4147802e008401d8081004607ec3ec408f8e86005a030c68d0e49012e30685e8802f008c0108abd002e012c030885f19ce1b4c3e78147080243ec04786651b9e17ac2f9844721da427a0a3c0170096008c010806110be02040958a1a811f100458b90fb130e373c2f540618046005c02580610db23b2420090fb0cca3eec00881ce80c30084047804b002e02040118151030604ac030830d028e2af4059817f0316068c14c87530a5a2af45d78809159d05fe5529239145a1d4c40489fa80c3008c040801703060084047804b02fe0bd45a281b7063e3e0c03088e10016191c490878b056618842c3825f1b91060e04081832146008400b8183004602040cd8a0d028e1cb20cfce37033e0af20cdcce70da613ca0c1c021157a069c0a8c017004202040118a130256060c18681508307008c04080171426023c86b817f8fb23a743e941518306051e3f59110827b199c691408f802e023c36c80230802385c3e7408f8e96005c0478023010204ac86781b88257339c369831f1ee9023e3a580170046433c04786d30371023e0bf8023225e020402583210f9e1eac1dd404b802e0204011804b011e0c5c7648fb91909023e02580170046023c36c88131941023e047831b01022e12047c04b0046005c7dc80811af5012e00b80810046012c18b8ec91a220b7c642854b07f602bc289404b802e012c36c808106c2008c04087d3170a201c05791a900aa2bec3d88eb88097008c1c4801701021f3c5c2840115ee2bec3d781a90cc1005e010813d028e005c5468a6f156e14b40258a3314362ea44048a008097005c0a3813d004213d404790e9154621c455b8aab14de2a34558913d02563cf40258935120608c2047c023028e0c1c00b80810fb21f4c36e81511435005e0a38021157a005c1868007800e2d3a00bc017011e04f40488a1d1426285c246875d142a16dc5088a070ea62fcc4f5408f8046051c183808f131e28620bdc26b13f5023e0108017141a1bb43964017828e04f4040802302f6023c0cd8017061a2f5487986dd02a2085491a8a3110122da44ff4215827a02040a3801700462f540bd90f30dba05440cd808f00422af410a8ba90a5a05ec8808933175e180c6008deb139908561868b69089227da0a8c1511909005e0a3808f0336005c10a82198ea6284a10ac02302f628442969101126632442968021091a44c200bc023028e05ec010813d157a328436e8023060e05ec0408a19123a02bc00780168337008409e8abd17e2280c3a98a9a82a30c3405782190866054465d408f8046051c0bd8021157a29b4048830d17e227cc82489d70c06023a0bdc6c902f5051e09e8023004208540a3885f14363b0418b87d310161b3c0cd42318f0e3cdc334874083370204011859910c5051e10a9007004604f411882f500422af410a8a8d149229bc55b852d01022aac3c3848d138625c4500890b126624b464888810a5e051c5198a1b063e11c443181990336065c21c849084631f643e986c91015051e10a8023028e1b244dd4215871a08c410a8293004204f42468abd228a0d3c3a98b4f1cce0ce42968a3f04ca27da19cc75d244e24b46188a450b6e0ce21a7cc311481085609e821500422af40408023069e1b241ca83430ea626f21cacb4f04be2e3c520826f13b90d3e4058b970fa6417418f8017069d0e3609e8021157a2e9c52542dd8fb20c7c2f68af68527008455e88aa8463085409e808100463b0418b87d31016)))) (q (q (ReplayFast.packedGroup 6 0xf1a1eac74520950f1e3c7856910cd0efe27583c682570efc3a3800d001e002c09543c78c5a2cf21dfc4cf10c504ae2618922803f2ebc2f9825f001e0034005801f1b520efc7bc875b0bfa04ac5b0888c877f097c007800d00160efc4468b8f123d0efe007800d00163dac4d08767123d0eee132804f123d0ebe3418758874f12542de88d0873b036c2ab439594e614b455d438d8b5616cc07dc0d501f50e261f586b50c9d0df63fe84eb12bd0d863c4836086f7158c2ae8361943e000c507426d84da1daa1a7c48d14c90cee2b18b9b1682386a19cc5691c350b7e902800305bd0b8e1d7903b00be0b8a190c5690f890b8e365905085bf123466d42dd83e600f215ec2b30f450256423809485332ed48908e8284df25cc7c882a684db22944458d96847f045c1254231963629ba0ffc36515022a3c28d8a7083f7053420341b996da33c20dbcb9f15ae0c2c56d41a787520e041eb418386fa003c1d38182834715fc001858082d32ac455181691555014e0018052830711cc1eb412785c2049c022415f88a211742d94155807605461c98a1e828f098c161813d8a463a1a048ca071ed227aa047ca33176a2802010ca1d0e96284a00bca1f0007000c00b85730fca008401d8777034600a46b58091011e0542048c109000500ae3a18a1c8007005c2b98021000600ac04886d9036e34bc40b87cf0fd204f40af81ff140104f6001802b012206dc51980170db234bc55b857300be1f3c3f68a49027a24e441287d900ba0c843f48ab105ea060c1a189e51afa2652048c02b0122005c2b980030f9e1f4c36d8863063e286a048c02b002e1f7c0a38021000615cc0aa809112cd05560158a1a828f00ac001839d02a900ae00180170ae600ac7c580030056051c0d380170ae63e3404787cf0d8604aa0d3c0170ae63e8450c41898cfa25bc3914147800600ac01080170ae6323c0c481471f1a0b720c4c0170ae6323c01081471f1a023c0c48f788057005c01087e90fda069c001802b002e00843ef87ed0fd207ec51d84c10372017c0db805d002e15cc36c8ec90642060c1a1901b0482328a0fdc21f03f504f609e8f52843f133c3ad41fb800600ac00b87e90fda1f7c0fd802114d2000c01580170ae61fb436c88170fbe1fa475e8e6703ff1d4c84e41fb80be06dc02e80170ae61b6476483210042060c1a1901b04823fa20dbc4010db2005c2b98b1d0c76145c6408e6c8057008400b87ed0fd200ac0d3ca6d1862291a095c00f18c900ae001802b002e15cc04880210fda04ac51d81ff148504ae00b800300561fb40c4812a809f36a4027418984e22b62095c0170ae6024401082bc81671b6c89b409199ce0c74095402b802e008450687ed043d000e00180b3005600843bb80170ae60244149885e8057000c55580170fbe2adc3c387e9156219a43f68a4903122a8c3508a1b005627942fc82111f82255466b890f14660abc47f8821032a43aa015c003004206244b38003155602cc00b87e915621f7c55b818915461e1c33486a1143600ac49a890321d6065449988f315de29742b9831712122a6486d8143223900ae00180170fbe2adc55587e9156219a43f68a49016601740158f4d18863d4c5008519146609dc3298d0d05c506260018aab002e1f7c55b87e9156219a43f68a49016615cc36e87d905ea024418b8a3305663d4c49c882503121b741a18a9883132794108826c8167000c01588630166023c50d40b38006005c3f68a490fbe2adc55587e9156219a401081b714663d4c4998879056629bc3b480032015024650d80038006008453584c104620a643bb8a9f082607ea001c26f002e15cc11882990eee049400180910d9e43143ea4091802e15cc001912904620a643bb80b3012213040c44091802e15cc89480908167005c2b991291429000e13780170ae608c414c87770872069c3cc914500421d7427a87cf08261a7c15e85b7067214647e58933126a24b449c8c9111e6240c41282df0006123426084a310e6120c3ad823f0675000e2db875d12b226b45128a3b14da2b2400180b285bf3af416f433988ae005c2b9850e85bf2b243b742bd86f629a20a8c0170ae6054214cc02b04620a6415e82dd802e15cc894808f12410af600b802b14123aec5c2429984de08c401580170ae60a640478c890f9d0a660108a0d09820cb419e426f805608c413780170ae60a4c5dc8c850826286214ac66b0cda20b2137c021002e15cc137814705270c5c3e9426f97721ddc6424231802e1fb43f48021045a291c51d84c103720084116823104be005c3f68a3b0fd2291c1378ca30c062e3c4e9429184e6274a137c0170fda2822118c021002e1fb475e8a3a84130824407422f9d7a29b2001c16918962f5c25b8002845b09c462f42159ea232f437f41ff89821d6a0fdc75b1551073e3378e7283731d6c52141b78056321400b85730b31069e01581a70372073c50e808f191606da0e7c0170ae61ddc86087ce8373073c01580170ae606e47c38e550e96412a0dcc1cf002e34bc01585730eee06e464441cf802e15cc3e9853f077506e63bb802b1a4d069e00b87e90fbe069c0dbcab3154a17d40108c78834f005c3ef87ed0042428450e8a4b169e097c1378b8f13cd00ae00b8573005606dc0d38a1a836f0c743e941a78042005c2b981a7141a087c6768a18834f) (q (ReplayFast.packedGroup 6 0x1a0c0b841558ea619fc0028d6301521a0c3408ab702aa29c40b8c5470a2a368432c86190559055650180a9143a1c4475f8a4a829302a42bf81410aa20c5406d82ad0cb212da002cd63015205242a58683000905266b180a916ca15846318054826710d41aa835301aa075402240c98f223caa060c0c1019211a207fcab30f123f140018a7c81cb2dc412140ad81d231d2043c7611569008e3a3802280db098c504405986f62842011c03b0c3a1d0c00187490046016414287fb04523c44032837d0dd2415c288850f19be209c1ac80e50281019659a85a909d901663a4803b0c3a01640188a1304fe052c00482e70bb2074409940598e861d24396802300761874001808715d213ac3fc84810f060e4c66580590d3e12b46678575143a24fc2d58b6d0a3248b202cc5eb02e61ca2011c7490076000c04387430e3a008c1c981552236287403287cd00b20ccc03e8d2d04c60a62032ca3b14e628946ad82b505f2166202cc9ef1bc628144f687611f99008e01180110e9200ec001808700da0194142861d0ffa0df4018839300b2064a032c03b00061d0c82c806480db01b43fe803b00061d0c1c9806480db087414280230076187400187430e3a1e0c1c980ad09da03fc15781491f363e7c0b88141075601b40ba83d682e3004c02e8170829304d42c080e901c60d52056c61d0026000c1be80ad026a32fc57e40ad844618d41be80130c3a0774288814d015a152202ccff900b1008e13c8743143a000c0438023002a00ec0bf8e3f029206ec0c383830e3a09e430e85e9143e0da438d81ab0e861a4c88d8749031a064419987fd01ee07746fb83588667332c9078599140d06463a4874322361a4c01d861d004606ac0018187002a09e40bf8e3f0e3a021c2f483a9143e05241c181bb031a00c46f181910326081c0ee920f1a5a2bc41318eb51d1d0776111910a8323378c3e6861d0e3a045c7fc81911a5a1ff402c419195e20b0c1318c58831b000c66580870e861c74142816d02e60bac90781dd0c6a144c04b8a070b3220046f1417f800600ec011818704f2332c04387490f9a1d0c88d861d0e3a1a7c19988d7029207cc1d48031143e06440c6825f050a045c6678941127e21e45b68c3d143a44d4578817e866700ec30e81ab0006021c1c186e700ba3e8a13cc03b0c3a000c13c8b9f00ba016c37341878e86000c6a6406589a2287a011c03b0e86446c3a4861d0006021c38e8055030e05142f586e703ee2d641998065193203fc1578023050a0d4466f8ef280471f345048a0d1a02461c01140658076187402a81450bd61a7c0c38003010e01941be8c9902aa483c66587bd127e2db43a043338076187402a8187000605142f58b590d3e1d0c88d8749010e1c742ad833300ca0df464c920f1996164c3a0ccc914390cce01d861d030e000c0a2898b0bd506ae00183f7066503fe50f8ccb01fe06aa396c00302a90cce199897703f50cce22b86e7227e016c199471d8e3a000c3a190fe8e3b1d0c36f418183021f4a36fcb870dbe2ab2239cf551215057e239850081f7057c22880fa8e2f03bc2928b2710811bfe33882c510891bf6291881e8dbf1e4c54046d994762fec51f46c78d8e2a2236bc6d90db60502366c0a105591b1e5358a7b1c4227f235ec3eb202d1ad62498a828d4742ac32988d08d3b124c53b469780ba016c37543b5876a2a4a040ce550d2e0204229407580ea015234bcedb0bca259232bc14103461b4432b43b593f228ac3b18233076919f618883568ca7289c517879714f5191e459908e8c7f1f9c7af463d810218822b9c43518aa15ca31dc5ed0fa118e613589cc8c432f5475d86208c6f1fdc3da46218aee0502192c3250ac6000c502461981d2068a303c1d1045518061e2908a8bcb15dc2f245ed88ba068a2f2c57902811776661825c8bb300546ba45d5989a39822e8c6c50d8e05022e3c01118423c0422d86e68b43393c3ce45998f7a2f24758432190e625041904593925a2d543e28a1e8b0f0b0c605457f86263a6a2bec2ab054a0394194457b91ce231c6cb4573854e171c06880448ac33d3c59980548a9f123c26c8d8d09420ddc03d8ea68a9706c415545338a3a393c674450d8ffe3fda005c311061e002a1bfc3a906fe0f4a284c607156d141e2678d0889e71e7455d44e59b1a148c60b432b8daa1b5c0a0416b860a050202cc05906560d4c10e816b0bd601b4373432b81c20cac63a405986b60d540b58f1b0bd5015e3518ab080ab015402c8057028112de0518514896b407418283568967052c30c8948895f29bc2918a7e895b1b343658140895716c42d7848109e1125602f805d0daa406a248c3ab187d122626684c3149d121e55b828915710f8e53e89ff15162acc264855d01e614743c483e3121512163f68f0881f703ec2d54483891e3e9223aca4d000628f208fc31d063e047c0a04473912e24b20f7c7bb03de1efa234c4c70b19117e0a085771f150f3e2478569079d0f362b483cc88a70c7c0a043b585be20f443a8a4105620ed4533441591b629b21eac8c7211d04ae20b84a08017002c57983d510c617f40958bae8827139459e43ef8f2638f21ddc5fd1c05002e1f7801f124205741ea8863001e003400583ba803f0f54431812b003e0fbe1ea886302562d3a1ecc2290c6233620a0c3d510c604ac0a043c78926) (ReplayFast.packedGroup 6 0x27e43a381ba85cf124c28e88ad097106ee31782f70e3a13244be8a67005212342968ec314ee22f4648888b126606ec4858a9d0b0e2902092c077005e25f43338481024a05bc54c872f09d61fe43a3814117de038c83d8396824b25f403b802f0bd60494128cc5f153105be03b85eb18bd049624084eb0ff21d1c5f7848b0b5501de5c7827f1532097c62f40238046000c54e8a8504f6397c26490910dd6114422e845b12fa08a43338ba1024a19643fd8a9905ce2fc452a89f916d22d7c17a833700ee05bc1ed875509dd01de3aa825114ce01dc59240239cbe25f411480030cce008c54c80530cb21c943ff8a8509c209ec4be82e714aa11dc5f885db13f119f63178449153119663918d1f0dd518be31785eb0476161432c80030cfa29da32cca9d0c5e08ec2c288ee8c5f19643178a9c8cb30ae4119828d0cb2284c1c98f7c8cb3000c53b8b53126625f415a849310e642ac3648ed7142518be2c281210ec218bc29686588c5f25f431782b90cce0a247db869f14821fec792467d950a14744fc82b904663a1c32cc74714cd036630a87e3106e1b2449e8b6f0e420c7c22780d88c43284c13e85a98616095a231c97d0cce118c30a86210c31118e50987490e8e25f413e86591dbe16a4231465994ce00ec53b8a93215625f413e8edf14aa095454e8911079d16262f985892019025601680948ca7191427f46198ffe12b476986188c4325f43ff86670e921d1c4fc8a670c4229541be8e851dbe120408c872b05ee0d142a8462194ce25f43a489f9076e16a408c8d9905ed04664ee85eb091a130c54a866b0cda1e1c4db896308860ae41198a771c5a3a1c001887510f214dc54e8d59161611140f5811886230c448264619895a0504110872285cf272c13883b7099623e454985f3139617ac12f897d148208a401882e7142517c6184830b028117ae4ee826704e617865698a988bb31ffc170835506a603e42ccc2270089164e2f287d48b0f1fac3648f5e8b0309d45d0456781ee19f22b0c6c1129206246e7454984e61dba199c33314560bdc5198751144a08ec76a8ebc89db0b0c75144d186122742266c4810ffe0b742568876892b115430c445f8c0a1c1a21ac10f02590f8e2b18590876715b45bd413b82760eca1e6c14f02010f1e079855d17ce365a1d9c4cd073e229c464856711b90eae45e84a2856b0ad43294395946a0244001897a8713026c280437b84f60d4a00fc229090218c41ec872b0cf21a243488b8b17b6143407c845d1b560d5c101801e86670ccc4f6433b8d620bec3de42558fca09f4310830d208e080412a43398fce20d418687d11fae17b2199c75314550af630981b7836e2ffa15ac00322750a662f287d2813f027c03a4287917a24b425187a514e1025604a84a2850b1e14698407b80f61c5a13cc4bd067508be2db83cc842f1e6410b421f8eca03d210ec0e716310776131858683ab16dc1c441cd8f160af20ddc761067106b605581cc816b1b0469940a58ec23bd202ac0a500a9027e04f8054815702ac02a40b181620152009c0130169004600880b4835719fc3a2867715662a9410f8ab68167017c02d81a30165064e3f68f8d0c410646540855d151d01466b0805082e315742358e610b2214740b8418d8f12283a0c3c4cd078d05d66698c1482e32a3c0798a4a82ab0f8c523414f9f1a0c7c22f41498fca040418d831908bd04063f287d30fa21b6c2f240cba10629a2006c7530019013e1ca8a90801b1d4433f800d000a013c3a28ab714662a345008ded14dd029e51b8a7313d22814133807d1769013e05380030cfe19dc00680050d061a043ae80cb13fe27b44f9804d1e0e31cc4f8815d186227bc4f58495029617845ef804e819700343b28abd17e1029e33b800d014e1d4406589ff089229b2065c765157a1d6c5f889fa814f1d44002885e801b1d443a28677014e003455887531c890036006800510be029c3a28003001a449c33b80cb14d21304861875304d62b3a065d1c70eb5029e3a28677014e08bc55840a7801a1d140538aa31d7a29a2053c00d000a2b6442f40919332261451a400d8122029c2008655019600340a781488197029c3418faa814f1d4404887450d0618d40028d63014e04043328dcf029201742b88513019617c480d844d2411052600a90228203024436a8c490019029e0d6810081231d443418635012201547a78383080604042e081a4812319fc00187450d0618d40028d630cce029c28891f70a2a156c2ba865502821d4c2e081851f8e0e6c50e9139141a286c2608e1b11922db404840058e8a00146b180a9000605242ba8571028215fc50f8005029215d42b88d6301521a0c31a81410a2a15fc00191390cfe156c0ba8a1c8293000c3a98d6301521a040aa817102922a345008ab914de286c3888c57149105260b881550cfe1d4c0028d630d02061c3ae80030ab6199c1438149143e1e143df893f16da48dc61741498eba156c05480030cce1c440a491fd1b261e143df85191795061e6b180a905ea3a8433b8753000a156c33f800302aa05c40c3875d0cce064c496893716aa23ac0c889ff140a27dc3c2852d09a631040c687ba83271e7c67887a7072a0b6a0c8c75302e211240c3418d8dea162a0c3c9f3012629920bfd1a91bc22c720bac6670cb20ab415582f5076505c60028d630152))) (q (ReplayFast.packedGroup 6 0x7fc56987451b0a2a6c52a887b1509070e55a8c8d154e070630781e483031b0432f4149829236bc288851508aa05020a4c0af166d04864078e7d0ad504062ae856308e903ee2f28120819714a4416402b8e8a00aa032c7cf208e1792015c02b04aa284a015c7e51426019418e85e50f9e284c032831d063e05042f287e5005603ea032c7e514260f3454a802b00ca1f4c15d855b0bca2a4c0e08a971e4e2954065827f0c65032e3f28a13079a1d2410b88a280cb000c34e402b805601943f28109063a0c7c2f28b97028100ae3a1806502120c7418f81410bca1f941e6802b09ce13ac3db82df00061d147f6810105ee2db40658763133a1a8a065caa501962a82080c8f11526295454a8aef152d00ae0808065062e00aa080c06506360c640a087e50bca1f3c367869f02921c7418b830703021edc27382df09d6000c08081c311e22db450c80cb11fe285c33489931432283c27b8c4281971e6454f80cb1885070e032831b063205043f285e50f9e1b3c18b8a19030201940a483170386285c5778a14838713ac03283171415040638e84bb141a040452c8a5b14a219a4847852318ed040625d81c3100a040416187492315040608081c38c8e23da080ca0d0e3a286408087990196148c2fb8bc114f504063d083d51265019627384eb09761f94080806503021f4412887d3225617942bb82011fbe1d243e9855b1ba61edc16f908f11922d5c506800303860cdc1cc8bfc83871e640018aa113f62a7c53480cb17fa22f4648888b1266423c7a689af1485019608087b709ce0b7c27584bb00060bdc0328f850e920aec7bd871d0ec6070c14389fd21ee25344cf89f3053227c2143c76303861e6438e82330572104c52c8a4f0b6e19a4291807d107a0a1a209c7630386104c1cf8f15028d070e38e89f514a208cc20981c285330a6447844138bee3dea1f7c44314d1070e53c81c314f50ed67e385928733148c507433793fa16dc71342bb8fca06ea032c0650fdd0a662918b5716da0fbc11b854f057619b43d24065820201940a3c7451529019619b82f709d6139c25d8003053229e4032873b13f501965348743154a08ec1198443028e099c52189df0e8a019219bc7e516dd051e552814714d10a662db87e509ce13ac080871d0532173c3db84e70e921d1412a83b4853316dc3db82df09761f5c3b185cf113222cc6f9908e84a31f9471282988377408414c41818fca06041cc85e482df0bdc5698761011504ee3db8087242104867e787d2818300b4478813a8017048454c800b0e8e130c533400b8016299c09080c08017048454c8077093200ec53b85230e3a002c520816f00fa11ca0b7c5e10243002c1168a408047010423f843110a1002e0058a990e8e002c54c874914ce002c54c8077007629dc24785230e3a42ac4be89f900462a740908a8502de0bdc5a38233125a3df441e416f8ff638942f28fac8243002c54c8023153a27e4533807712fa1fec2c2867d05ee18fc71283071f5a1b3c32b80e702dd008e4fc8a6700162a6403b803b14ee123c291802304a204845428a951c323392090c00b08c62a62011c00b153201dc0118a9d024200ec24f4121801603063a38a988047002c54c802308c62a12011c0031acd002e128800b11f20cdc5428e3314a9002e19b8a85098e2ebc19b800b153a048454284c7076e094403b8963037625f4376900d04522a544db866d19ca3d6c4a2825f11d6284c01182af0f3603047748469161603b445c835108de10e42f8402380ee0cdc806825100162a745428121152a3394509893f16da42e43d0851d004629da005c337150a094403b897d0cce1e6400187eb0dbe29dc28e84c70aba2ebc5a7900d0b12097c114846108ee162c00588e516d60d4a188c7ff04520c4219bc077066e0dfe2f5817c866f25f43ff82510cce08a41888a5511f2132a188c4811fd5094603b8a9282df3e3c509407780ee284a098c7e9196204662f287ce81b303dc3ff871508fe12d2049c579062101de0b7807704fa134403b813112fa199c30a87fb0e4217a42268621028101de06c8a9d012601dc4ee85eb0232217454c41bb8cd62a520c2c7611a0d046603b85eb01b22a745208761217204c44be86670e9218544fc82c3030a0bdc17c804d04661fe43a3872314ce081c2468e8f0232224c4398643152906160c2897d0c2a04c403b8fc70282199c18a86151f8e426c6bc8722830b25f430a81310bd225f43a489f90c2a01dc52080d9153a1d8485c8093076e0e6c1d682e30ff22a14090804d098a0b9c17b8a770e8e00a206cc09312fa199c0c2830d148203644e08a98830b25f433380d9026225f454c8ea916de29043f48865150904c64be816f0e9227e43648a9d0ec212b434f87470c42290416183930233299c08c8a2b005229dc24f85230511024e4be8a550126049636584908127295403b897d0c2e024c1d485e9030a1a7c3648a9d0ec205bc3a48125150a04840268c0d05ee24fc4a2831516da23ac12b827d148210ac26480f314ce1644274846106fd049601783be812725f452a8617024a024c25681310281024e03b802f12fa185c0dd89f904a20cdc54c80930826299c08c8a2a8127024c542433792fa0efc17b862f150909464be861718420c540d641bb8e9205be0b78a98824b0e6c52a80770bd604941288a850e92) (q (ReplayFast.packedGroup 6 0x6fe3c582b904660a5c73881e9037d0ea61d483c184d6317a1dfc03711a10ea65b6878b057200243d080031bfa12ba1ccc7e90c790e5e1a9908101a50c3e533852314ed0aee4b8868682771f443e7830f0bc9024e04986188177189479240ad801225c4019888308e22efc0cc80991619012627d8497020a39c201bc1c5209e041a004c747006e00245b682b900922a0c7518a72809300dc5b68799005604ea01bc009057500d609a80ac80131d1c5b6800901763a7c6f74009817600d4024803b171a0e5c3a282b90466002430e803680131ff43a282b904661e0c2758db51c5a00c45098117001227721cbc2b90466301201ac0351eed012602483318e8a29da09dc1ff168d01265a68b57008f148c5fe40379c5a277201ac0350dda2db472c888305f22efc05f8cb3084208cc6f48033171a098c6c38831120a19cc3208745001500d65b68e5911060be45df80bf1966108423882331bd200cc5c682b9006a0064418882910b221bc424803704c6321a01bc105023a396405f82f904760a340ae813b1e9a35f40df888f0d622d5404e84f90f8100d61318244806700dc0198047009200d47ca83310ea226b219bc39f0d662fd2198ceed171a148c4d88449138601f415c8233048a126401d826713360e4c4d14319808600fc2ab42bb800625d2136c74504d90a7e5cf829995ae052c2ee426d80062ae413682991522327c47d42998a761d4c0018ab90eba3b1a143ce5d028109b60018753140a1d141358ab884ab1834029425196ae2db457687370a5d06de54e8217156a2a443048a731572310449385f30c062a9c4f481b7143d085e52690af15722d3c1329032838731bc2e641c1903220b442785031029064606d80d7096e100c03a41718a7602bc2ba851080a3005402841559fe600a4048415197922c520a3c4c314e1047e65b84bd06e2162c1e08e1a820325144758941118e324465b84bd16ee36245f440a781ee12d202cc61b09d6008c24087450dc200bc26683a907ba46cc78240518cbe198c22b8404809f0a9418a83130281008e24087f90c5a13ac01783bf07ba0da401187450e8e0e5a00bc01700560a6200bc1c3050e005c0a88051002e374c0a381c302aa070434f8003042e013c5048a0f0a3a0162028c017028e070c0e0829f1422013e08f8fda802f374c0e181c10d3e05c40278017053e085c51f404f8f321d1488d4017850e05540a38dd302e21a7c38e8017009e2abc12a8a44809f1e6434f874705be014402784f314e6387c49b88eb020200a43a480a682eb17c412b4101992a272435286a7076e1a7c0ba8d4b0a66105c1f6831880a31e64001825504a23d1c08080511475005e14380171ba605c4143869f02ea147450f8a090c7e1d2417b874713d620245064175950628f431f874905ee1d1c4fa83651012298a0b8c1710576000c6e9819120e605d20c8c171142105d60aa8dd3142201662648a1700b224bc6214171865a374c3cc828702e2000c3a38749005221f20b8cdd3065a0a1c0b886b51a9634f43a38749103905c60a381c303821a7c0f28fc710ee1dd418f8fd50fb1051e0a38743143a0a640a38003141e05541368299028e1d0c505817102ea14748d04175828e28420b8c003126e23ac5078a11098a05c20a3c743038609b43a38393050e0b7c14c800302aa37bc0ff8147148a28e4525810118723134621414783fe361438e8331028e07fc0ba89d713b2279c2ea8f3c82eb11ac108860502ea2a040c88e6111ca23a4467891309fe191422f41758cd205d2198ca591352293c5288a5f0d4e1a9464a855d0cd216841f683e50633203c44d42bb850e287a14cc28712e909b60e1828703821a7c3a28a9d042f1f9c0f2c7d1039b3f0c3e741c39ba60554143826d0d3e070c0e682551429070e0e181550d420a1c136802b1302000c15d869f0e3a18fc3a4829883870c640aa86a1066232d417b81e50d5a1aac10b874703850cc6143815504da1a7c12a8a1686331d242e541cd83ca0554143826d0056260400182bb0e3a2a7c53c866901e613242ae84930b1a28544728b6d119e07343d18501145a0ba6157906285772604573851d0d4229e214cc9fd148a242c1318937127223ac412869f058603cc198833505ea1bdc3ec855b0b1d05561438ab50e921a7c3a180030056055412a8a18842f08cc03e82631c922ed45c68891042d0a1e3a28db8842f1bcc337867110a625aa044c4d50ac63ba42c686f1011224cc76841e5948e29143508a428387105453441c18e86085c30781c1000607920e0c2170c1e2a5410b860f1536085c30781c314aa070410b860f152e29dc015860f05762a120e0c1c1042d094651e851d149505d60ba8c42842f0ba4128826d0006085a136cc8d154d085e14c81c304a20a1c10b82e904da2a9c54f8a790056260415dc51d0baa310a136c6290d4229ec646802b13021a844f0826d050d0a661288a930d422a52143ca570d422962128c2e914322ad434f82550386296c10b82e9156a00ac54584df000629f428e8aa1078e291a0e1c2511432186c17481c284ab0c343f387d084a3189c54a86270c361a845494217954a2acc3508aac8387070c01580030d3e1c743a387490e8a2b4c3b981ff0fa21f3c18683170ab60bdc16f8233042e186c8558dd31efa230210bc749000600ac0aa82f70e8e) (ReplayFast.packedGroup 6 0x2d9406291510a3243fc03b8217077a28741e5c00b0f390ef64968b5512c2287c29883e11ca5085e2f785f30ede2a6203bc13f002a1d543a6815b062a01da0adc0af00b625cc153843303220bca03bc05b027e00540ad80030e9a05c43a880af05ea03a42888b650a3243fc50e80770f3a24b45aa8a1f1736284209fc171015e000c1e5842b0a220ef428c854512e606a417a8315060a04fc1578c550e8e197c84b869f143a3d5c10b442b879603a4097c12f084637621e5c05d079603a405782ad035a044c3a8825d1425015e02b8aaa884702bc153897307f646a40c88044882b02c428a44138fd60c343ea43f98cda19ac12a43e1951a42b42ae800314fd0f76475811e810f40741a94049810e012215dc08705750f560438efe8383021c0e043d3810e1a1a060c087018104860438120879b021c35e42ff810e0bfa1e3c0871b59067e043819e852b021c14a43bf810e2c02061c08701850ea60438ae4872f021c8374395810e39f2166c08705990e3e04386be86eb021c28241eb810e07aa1b1c08715c10d860438838866f021c40742fd810e206a177c087105d00e60438038856f021c4164297810e2c2a12ac0871051037604380dc84930e7c25f8684843f17fc35b42159b222772104c72720aa08aa0a7c6c31f1a053c2c941f58c620f4a0c4c189072907c675e876f13ae180c53641e58f0a0d820c6cb1303620bba01ec617007a07d45b7418992f61e5c5404181836206a405580a107f2011209fc05b00ba013c2be41318c623c92096c393021104760c68a1c810f021c09f89c2820f1b240f241058c62120465685e507b20c4411486cf028203dc2b38c550b6103ee3f4813119621b3c07d401f8622007c34782e480ab01540224087899e2d3c1358087133d03d63128bac819717f43b740bf80fa136447e409d86ea04b2043c753136d01e633b818080d31b0433c865f0cba1c8c390818903e2112c211822b02820b9402287b501a22c842b04053a06228144ba83c1157101263808215041100de1368a9c8067100c56691b50c6900261d4803300122ae413583a900662e3415c8233048a01f44304033806601e43ae8b6d0f160ae402987a1171a08ec78b8d5100c6032c01b403380f22db43c582b90f422e340ae8cd100f21d745b68f690f160ae43d08421020e071400d8033110608cc40c884f009237440344079820a041c5b6800900a63da43c582b90f4210844418a4905f211c40e2803300362efc05f8831120a01e440c884f04663cbc04e4079838a19243394069820e2db47b481c50f160ae43d084210066006c74c882c80a7041c00d8105075200240198883171a2db43c582b90466014c0438ab100d23da43d0804904d601e40e284210239014e02980f50eba018c0ae804916da1e2c15c87a10eba018c0ae8f690842041c0e2801b0066220c5c6823304d601e408ec819105a213c42b8dd1023903d65b6800900a62a3474f8dfe80a7002415c823301ea014c54c8b8d1c1902b62ff85b7066d014e00480f5015a014c3cc823b051a279450d87ff04f6092207ac585171a2db43c582b90f42032c1358037856e1d743c582330066041c00d8b6d05721e847b48421006e23440e28585171a091424d80490a71032e0838b6d1ed207143c582b90f4210843ae801b020a00cc4418b8d0466087c1348bbf048a0adc77f80f509360a5a056c5850be602b48f082548093041c5b68f69038a1e2c15c87a10842006c0198049019509560838b6d1ed207143c582b90f4210843ae801b00662e34119826b089201e429c8049105902b600480ad13ca189454c40ad80122e3411982b91c5a37fa029c2fd04aa002421c8107003604140198b6d0f160ae47b487a1084207140298a7f0a5235bc0568efe84ab17cc1b140538cce09540298d1d00150bf623c87ff020e045c0048b6d0f160ae47b487a10cce146468f8721044e1b1422e800b0a1a0bf42e680450716349217ec4790ffe0bf468f85cd044e0e3c2a6850d00890bf6346868b0a9a143214bc4fb0a71092611485f106b20e5c07b8311028200c47b641bf88f2347c3948d2118aa1c2207acb6d1ed20024441878b0466234407a864908e1041e5c682330572041a082cb8d057208cc082810787c2321a082c009075244e4082888316da0ae41d486ed1a061e2c6e087a11ed210840198529003620c443781bf09f62164124823311a2041c0348608820b092424c8b6d0f160ae400483a90f423da42108dc100662e3411d9139052e0f1c00d810502ba09a402682b70b0a14e2082c297078e2db43c582b90f423704681888302090a5e0048dfd049300241d4913916da00cc00483dd12e20ea4537819f10d221243c58aed15720efc15c87a11ed2220c5c6823307aa092424d83cd11a20bf414b43dd877e2db41d486ed0f16370415c8d030f42220c3ae83c707ba29cc034810587aa02fc73881bf020a3a6443643d580362db47b4878b05721e842108dc11a0600cc44188191062213c43783d487bb0f1c00d8b6d0f160ae4681803311062bb40cf884910d20f5604e81be879b2db43c58aed01390f1e15c8b8d1e610bf617e8e091b450efe5b6878b057200241d486ed0f423da42108dc100662e3427a8ea30a5212bc5398959105a1d740348f3100932db43c582b90f4214a47b484210066220c1198049077d))))) (q (q (q (ReplayFast.packedGroup 6 0x32044a5863500ee068a019c5ed0c6a0e0c01981a903b6080c154420b815e02a4201800520f23fd402283f102810646001809103221334105407796ca000c03b85711d9600345de420b800601ce00b8ab7214202445a78c7900e628741388a4b06022bd2039c01701222adc50182651ed6292c31c8a1d1dc601cc55285f51565064600b800301222adc28a83fb0292407476c8a4b179e280a03bcff31576064486940738e6a02447f980770ba201cc0a08191922e2a6a03bc01709662a9455b875d062a01dc0578fb914e20a9c8d489730ab615d42298423032237646898045086210b41058ebd1c36097c466825b11ea04dc32e869f0bbd082e00b839b041613bc0fa4073835e0c4c039422d802e2adc1168a4a88d311a419884d509b32d3c5f88ff089ab005c5468a4914022adc1318fb088d328844f68bcf05ed1136186844c8397000c19840f3856603ca0ccc6510332193a088c11103950676234819c89a3157c2658d7680a346a467180cf00a113362a18547203a372a028ce2b00a1132e5b68ce8899315a43b08288818b017402d80c4807700ec72d42f785ee28ca263c97515710f961f683e5077d131614b8f4284fb1f7413e44bd860e339a25bc65d19fe1c92251c0cf0021127e07381d88923114c5a740e18c56038201ec4810fd200f2198c33114fe133c24844978e46167439243ff8e161c343ff868f17160b942aa80f906ae16c410180e908ba0502117c7ff1a2a08ba07ac22901e90fd624086230e410c0e02a865c83031ffc0c082e50aa611fc34785b106961c9a0c0c7ff025a06045c5871919e5060623f87ff1df608bc38f85c8825b1ffc09687b50a1a2e2a02ac1af035206040a083f507fe01520b5c30302d51216114828106a504ee3f684851d7604ec36e814089230cc453f8b4f092e12420cfce43066e067a24bc75314ed12461988a7f04d627d2245c5e5101507163828701038a106c14b444592ca2b8c0ad43a594ee000c54e438d9d7a44f21bec4ad16910c663c0846a861f1b0439242cd8bf62f02148c4ff07da0f941e342858f0a239c4998941198e162c3ce87a1050a106c166427f8c762f5213ec6790d860f343e74213a06e084c0a041c784e20a420cdc79d0f4231fc0e3841f07a9005e00b8dd282eb0c44278416f87ca148427f415584ea11fc23c85f10bb104b67498cc081c304a4702407189161982028c1b119c632e4028403b9682061200bc7470e8a005c533402b829a066a014c20f0dfd005e5698745002e1264038802b12ea00a40b78331091e148c52a87f300fa128c45e812d1116269c549402995a61d1400b84990fe6277403e803b192221e46c683310052380417b403b8e8a277456982671266038401d8a1281c31e6424c807100560554569893315da224c442874512c625d452084ed1cb232cc1988535001600a432082f723a608cc70a8de907a900ee569807d0e8a126413e80e1061e00ec01482f7176a199c0058d1d02e903865698b47092d01662b4876116aa225c22284910a02212c04d40238a46008a00bc745002d008e8a484ec802f01c4275802b12ea126400b82f701c21fe4316878315a60164011827f199a05bc1988e89141105be096803a81c32b4c3a4801701c2489417b8071005625d45208d5901c708cc0618263003a230a070c0710056005c1be816f12e9005e6cc80710f321264070874900e200ac4ba849900520cc4291848f0f3205543ab892d16aa225c2b487611cb6029400b84ff0a020bd434f83df012e197415389bf1c55038601484eb09021fe43a4805901c616ac2d9838d063223b406a80e11d15038e27587f90c5a1e0c1d28749005200ac2c1855101c632e41ce891a874b120402e838d1a423f846a240598c5a120402c8e850dc211644434339912e119a038c74500e2284a084c4bd1c362ddc1d28c2680e31d143a48109067201c2226c7d31faa18ea038ca410212000c1988def0a5a11344998c9100e227e2226c7890ead110629680f2879314b45ad4393879224da084c1091bde25d43cc849902aa14b43a48ad307260bdc0148331091e157c2268497088212dc5aa88970f7e127c3dd44418abe123c29687991cb20b0c496828916aa225c3df81ef09fe140473b82f50882025c65c836312e6212c02280b7013512de45e86d8896b157c5aa87bf03de159417f449f83de13fc22082fe87272b4c0848def0a5a3a7c4998c9117f61d2424c8731091e01341c98330893725144758c3b020227c200bc01718a20f2a24bcd4905ed01661be805887bb25041ee8944892b02ac153449183de0d8a1c9c3930075122e2008140887f10fc19b8b7488eb11b401c88ba88e7043c0ab4471862e350a237c3c309e111ae55b8aab15622a8c2db86a1162111a6435836288c701fc1df40638ec2018a22fc15b0fa5114e3b28960807b185c364803d20a111363b08974814f43f423c847f014e0502225c6af06c50f7664888c707b911267ea85ec885724ac2da40f381e6313a1e6c7d1092a19721dec05f00b6068a18ec8cf119108be1728636842f0e7c11741998332065c1e641718af639820adc31d08a504fe26e877080af005c02b40c5818a0502097d00d175d031618a843280ef04fc00a80af00b601dc182891d025e10ca03bc0030e9a05c43a38755027e00543a880af02b603a418a8c930a22) (q (ReplayFast.packedGroup 6 0xc035821d059e004c0a08f4919ba05e42e6803306320e4422d845118060f6a035c0170ea61d440078b9d012e0c5c12e882103f2095c12f800d00060cc43db800500d6050436e82df1d82156c2f28365157a140446a88b5192224dc3638b4f18862ac2035c31704ba052c007882119d607e40da8043000600fc3a88557173a095c12f800d0f6e017424a849f01be102476082df0bce0dbc1b88381010601ac2d684bb03e20282035c017227a0e348f3824114d9003e18b825d001e044c0fc82a10865003e18b825704ba01d4007809f1932052c0a9806b00ee05043a9849f0d320d24149409f801e01d418b82ad04ae097410e85c10ea61a6466e834900ee3f7a007c075013e003c035c31704ae09742f1815318ce0d24019400f802e01d418b809f1e920ab4067809704ae097c12e800d00061edc002821d001e004c0ab805f040217147ef840b1d820d24405855b0b2e167421b87511db201aa04fc01700ea0c5c15680cf055e095c12f825d001a027c0a5827719ba05b417985cd06e202ac0708507002e2d3c5558ab1154629748d78d028157005c00187b705be471c5a780a1802e2aac55884af192a29ba04fc075062e0ab404b825704ba01dc04f821d1f023f7c76083490ab60c5c12b825f001a1edc00287530ea201ae16f81f100d5027e00b831704ba01dc03a82ad04ae097c00680030f6e32640a9805102820dc43a8849f01be02ac16f829307020e141a48083073a202c0f885ad15562ac42578a6f0976325203bc3170006017402f800f02ae1b7409a8ec080eb0c5c15680cf055e0034002868b00ee03ec18b825d00ea024410083bd1d8101d600b80fb062e0ab404b825d0006043c00780e71d8a01d2048c1570d92012c3068ec108b23c4c7ff4077802e033c34580fb012e0abc18b825704ba00147a4816d00eb17341b889610ea201c600183310f6e0d9416f87a1126624b4648889709423554280406b802e000c1988aab15621e04257815f1a0500de00b84b11555003618b8003001a01ac18b825d006e10cc0fc82ac806f005c18b825d156e00dc411815313ce2a942fe875118f100de18b825700ea319c760800d0282179422c844f00e20a9406783490066012c345803680e3005c03a8ec10bca2a3c0068141089e116418b825704be319c55b8d0f006e17a480d85f300e101d60068073802e2adc18b825d04ae3e0412f86cf0dba2acc56c8aa480d701ac007c2a509460ab2006c31704ba00347608f1301ce042a006c017062e095c12f825d156e00340d681431932279c0658aa4801b005c18b825704ba016c02e8015093e076481780a101be003436485e70bc62b5c55989e7001e014468782a518aa076c1a48045101610bc21485ad1ae211ba007c017156e180c00740518b9a1d4c215400f802e2adc1c38c78801b017400a849f205e016c37287eb0459001600286df000643fa002c017000a0cc47f981890f122adc00686d70db61b4c361831b154a03fc54d8051002a003c3a98a0304ba095c0ab827b1ff6292a028c00506621e247f9800d0da6062436b831b0db601448d48a1d12e60a9c12e825702ae09dc13d82f304de027a028c00503123fcc00686d701ce02ac0028ff3001a062436b831b0fa600147f98189001a1b5c18d8ce306621e2454d875300a20d245d08a1c80a70c0c32f4037802e095c12e815719ba3d240b987251015003600283310f1206247f99077002e00147f98189006e197c0d785e505b60cc43c4800d1496219455b400d800a0cc43c481891fe600dc32f800d0cba015450e8b7f18cd00de00b800506621e2455b81891fe600dc6b18677035603fc02982d3027612f416d800f06861604059855113ce280c80d860304d201c609f8a5e80a7001419887891fe6062401b8677143a0c5c7c98032806f00141988789153500ce00b87d109161f62007c0050239003600283310f1206247f98471143900160018091001e02bc01b80b10362001433286951ece3bf4200816b01fa0ca2002c0030122003c00684f5006e02c43c28033015e02a41368004801b003c0018091006e02c405780a9001a01c4002c00500a501c627a803280a731c476680450282376c69c4037800613d4048800f041600ce54d87850749003e0018033001e1e1420180370a2900ce00b8003012200cc02982a70556152c0d481490c6a151c0398abd00e201da039c0e90a2e316c03a40718006024402981490f0a00da029c00300a6005c55b8073149609c400b800300e62adc019809100e20b5c76c82d907f6063420a8265169d01ce019800301220b4480e83fb163a1054132819080e300cc0018091143a15fc039807501ae09bc715829d062a01c2039cb1d2352100407e40338006024401984010cb61954156910302820c540f28a1c8067145c0018091006605fc20a854700e6014e3c28052806706a415581db0cc5003e001809108062d9428a803304ca003c6404265802e2adc31a8547151e134c538400f88ba06a48da81db0552395c101800e801b000c048800d04ca02c2006c50b000602440d88663001a2a6a03bc0330006024403b80b10a162c7203bc017156e064452583130802145c2b880768627000c04881410afe2872019c003012200cc132c20b153500ce00b8ab703222d9452580330aea01de4328a8e80672d9400180910066) (ReplayFast.packedGroup 6 0x6941d842618dda1edc035878d01be035c0c8813f1ac212341ce83cd117a238c43a852f04c232dc6b2858b0f7607bc21f83b90c8622fa130c6ed01ae199c28c852d1baa0e4c1be826101650f363c68b55107a190c3dd406380c6052e0a58391869238420a5c39102960f2682c807282970e441d983c9001e1d4c5e2806b0d9601cc05980df0296369417b816904b90f2676b80728407189432c8723040607f41524391814203741d9806b00a616dc3c6815f12820e421e3c009201506760f4819c877b0ea479143b38ea2003a1d8c0b105590e9617b800d00e50e7620d8421083e3ba45db8cb6872700e4483867481bb01cc007875301b90e460c88ce481bb111c6ea800f01be0374296838c81bb111c5e2823305ee00342638dd50e7e003c06f80a101ba2fec1c6c75100d50376399873901be035c45e8c9116aa24cc06e81910f750e1e44b865286730ce445e43859cea119a1c1c0af054d0df63fa8a7486df1d3c5e2406d978a01b40788ed7018d0da63c988cf06d20fb427f4369919e23442338237072d0d963f4859286930284334809e83e327e43f881f1178a30c44f7433d8a46123c5b688cf134907c60f88bc508a60cf45a741f1978a27ac186836513fe07c45ff89cd0c0615220f8c36503e20d221b2c39913d50d265e28baf099e2f1219ecbc50356097c5d28ac486631b3c209432997220df218dc23311510c66380841b0e0907062ae81c084fb1e4c13e40c18ec603020e2c789038905be3c9816e862700fc83c430789ea160a181c4f50aad004627a801085cf13d420242e38a2a0cc216fc50f06610b6e2888330816302c419842d987fa0cc216bc50b0661028e0518330815302a419840af815e0cc2167c3f706610b162ba8330857715c419842b18a820cc2155c53f06610aa629e8330854314ec198429d88020cc2148c3f306610a2e201833085030fec198427f8f3200143d041f98f320014485415797422eac1a4830719ba0974156811303f2055c0138edd0019070628d8108803300640e0427d80320a42060c5ff018106663c98198838b157417340e38562038a00dc01b038902b63b080ac82431e34090407b891e01ea13cc7890b4109de3c4853284df0b8c1d8426d9e82003a132c78909a10936186827e842f124c10b42498ec60922120c0db165905be247816e84631d841d9422d8032118a10ecb4307a5075600d83c6803b00746af41058fd60412099cc550265007e3fb801e83631e4c0ea41278502049a0d3c611034d01560d8805484171b245a441ff899e003a040c7dd010107c65678bc483cb0da430041db8c72031a0ecc4ad1dad01de03b800c836f144c19841ab84d63fc20cdc5170661019e2fd8e32802f005c0334175802e05d20acc01702b1064600b83e0831b005c2354189802e06da0bfc017057505f600b850882f3005c2554173802e121a0b6c0170a0d023e00b808e82d3005c5fb415f802e36c20a7c0170f01052600b924a827f005c89c411d802e471a08cc0171d8d043e00b919c8217005c8b640ff802e425a07ec01721d103ce00b8f6e81e3005c71d40e9802e0a2a070c0171005037e00b8a8c81af005c4b840b3802e2922055c01709dd028600b8aaa813f005c5584083802e2972035c01714dd014e00b8aa28057005c5604013802e2a3455b8a6f0a5a000c2638971000a19043769139157a0f8424680131f6e0bdc015833108820b140298041081a0fec12a80b51546232c0358941127e32445b6819b1b7901ae0f7833680a7005c2968971065a1e041628b4b05ea1efc13c8941128a32444758dbd082e162c1dc843b098900ae00b852d0006131c7db82f707921efc17a80a50d3e26cc54c83930cee1e840298ea080270b1c0788c4e800f00ac2f44003800e020c009807700d6000c5428865002e25840028ab71466351c1f080f2800f01ac509809f0026114c18b8006813f005c0358a988123005c4b040838cf21f7400986c3079a2b5203bc06b148201ac3618ea91425004e0358013142501d600b84f080e7005c50d406b80d61fa4361807311120462039c06b0fd22ca2035c06b1ec21b0c33b806b04fa01cc32e800508a60f7c00183310f6e1d443a982df03fe01d42ad84550346154427f82af11aa22d464889370f42170a03acec1067901ae03984530d86000c03587530e961f643e782f50fd611a2035c0730d8619dc32e806b000611541de8c7d1dde2b1c2e64073802e2a3436186770cba0f7c001833109261d441188a6f0e96402c0388d5317f501c600b80030662124c1f08005156e351c27f406b8cee46b2009c7e9029d003618b825704be01ac00680fb0921003600b8013062e0974035814b04ae097c00681590edd01ae00b800d1531004e00b831704ae097c12e800d0026050c0be8a988027005c035800d062e095c12f825d026e0014219815719ba004c13b821d00662b0403990e900e224cc4864071802e23cc3b7816880d7005c18b825704ba01ac41181f9054a0d24126828a80d7016c02f908c802703ec18b825704be00340078abf169d003e00b8a98801b005c0078821062e09740fc811119d6343c5ce809704ae097c00680050ea21d4c00980fb01223d2466e85cd157a0dc40388b4f0f01004e00b87530ea2003c410831704ba33ac0fc81b5007e010c0888d0f032a2e7412b825f001a))) (q (ReplayFast.packedGroup 6 0x1ed46ea849900120ae442080770b5612ec0ba80c704ce110c0e59091091a036a03bc0f901da1ffc240847f0106011405f822706f6031a038c0a7093200d403187ff00e60284333851900e20aac660848f044e01dc04980ed0b4e04b405b835304be09ec13a80c7178a01f404a80e58c46003a05bc0f7095a014c2db808121221a7c26382f506020bdc1b7848f0f2608cc190409380c601c466082270556123c03980810a32029c01a87ff01420d5c60883010be22f1417b8479029216cc029909100fa12ec2db8da7075501de3ff872b1a3e169c03b40718a32029c24c80630ffe01cc3338005001e375403881490c1a024c30c85f1098e03dc1ab8355044e097c13a8137178a04742b48bfd088622f417b8897070901c66ea800f014e00d403180730cce01c404180a100a616dc28c84bf01ca02dc2f98625018e07f434f8713043e23c45ab820106020f1c17b42018ffe0d4c13a80dc83fb1ffc2098465098e085c09bc2a905620112072c7ff08fe11e42d385f10e1e0d5c06382270e2a17fc02284130562085c26340b780a612fc05085b70a321ffc39587210452088434f80c70bfe087c4788b5718520dc42e68473016e0cc42638201042e0ac205bc5f104b901c60298dd5001e029c24c803500c61ffc03980a10cce1204311831107ea1cac017822101fa047407285a3016e17c4375835503960a4c5d4825f00e20bda05bc69f0cce0c4424085b71baa19ac33680050a32035c21c833108b6131c1e1820106e202dc1588c2907f20a5c2b488bd10922d5444b87c508ce07ac04d40e587b6116c7944031862200c47b6865881b701f4133831a814f126401a80630cce029c23c80db01ca003a06dc66700c600d4053805d026e01cc198813f098e036c0a48053002e08040fe800e840311e43ff8d1f0e4208a4113845b018e011415484310ad20f0c04185ff1e6507f624685f30c4a188c0638083043e0f3c47882a9203a0b8417b8d5d1789052603184790ffe199c36587210c1a003a09bc0a1001e16dc1ca8052814f0abc24c803500e6018c0508667014e1cf400785b70b7a16fc02981490a32402c7089059018e19b43358137045a099c6e641498c1a1ffc0fd8618814f030424680a681830ecc03540a780e617c401a80630ffe029c1498ba9209a0bdc5e280fd0181029e053900a81cb1ffc2d8814906963182053c13f098e126415780630142199c06082f7203a0b540078dd501ea0394063811d002201f41338519055210c45fe8569118a029c43f823f0b99030615780a10cce08cc6d388bd10ea003c41d8e2d017718940634035806a003a056c07d063501de2f88356806b1d2c031832d0dda01cc2c280a11baa00d430686250c46014c0638083015a072c03b8ba905ee2f1400480c0815b375401a85f30c46183402986250176031c26380e50106018c0398309005a016c02f80a10b6e156c3ff8667060e05b410f8f33015a23c4035846105420804008825b05ee09d40048bc48177028404180630bca131c05d814103fa0aea05dc1fd058900d66ea80630ffe01cc0508667006a014c1a285f101761a7c3598497098e08841b240bb80e6199c03187ff068a02846ea803500a616dc05d814104421cac24081550b2a167c0418bc50022371417b80c7001223c410f434588f2117439040bb8142014c3ff8579058a1a5c26380bb07ea031c04185ff03fb05b410b40358c3200d402d82c501ce2da464c8bc50ea23f5409b843300d6097c22182f6826f1d4408e40a78be6183431180531b02020a008c0630ffe01cc3338301001e00441a2838317560a940548137008a089c0d080a70282117422b82de826f0c041a282a50ffe010c23f81fd026d0d161be800d0602407423f87ff04ae09741a2834704020e4c2d840f58ffe03d2008c66706fa3754039800d098e0394007806306da0042100c22104021c9a1b6d01d08fe0df400684c70ffe02842498569073a08848ea8bad00a617cc31185b706d90e7680e847f06fa00343ff839d0b620d1c5d0439da03a1ffc1c9834517410e563068618872711fc5d687271d2e183437541fd844207f4393401180c601cc333800f060202845d582a50022089c1108137836a33ac12e401186021ffc1ab80f901ee004409b436d9e32020a09bc3010ffe0d4c13d80c706ae03dc07c836d072643f423f80450342081409b872308c218343118053010616dc634439380be3c7a1b6c3010ffe029c0a086cb1d5d098615482b10b321ffc68f872b02d617220fdc0f702f1072623c82bb0b61070e0e4821b0af903663fb82d50f6a33041138efb0e56347c06c85a70297135c0a041078902318204ac06b0106122404a40e58692018c3ff800b0142035c333869f002e18343918721044e11fc1ca8045016e0fe206ecbfd178902f61b68de681271834049406380c60e42038c4431789018e0c88063098e072c2498063098e003c3a58dd5014219ac33680dd01ca072c06f8dd50a3a1bb402985b70f26035c07e883d113224b447188b3116a3ab46cb80710a0202f41f584c50122162a072c0a100c6131c0e5879301ba003c06f86670ea61d44708900b00d635841a4851d091e183436481070fd602cc0a7806d03f2039449981171922070a031d00b0722018c17b814b018e0ecc05080dd04c106960cd82db084e07ea0c7c141031e) (q (ReplayFast.packedGroup 6 0x1d2c6ea805303961fa42918092808712343338063002200d4007874b1baa00fc2ad80a10cd619b400280530166035c3db8017183602546728941127e231c5b68d5718fe020c14a84810c46013c021859b07ea1cac1a280cc809f234c37680d70c162df45eb806e8087014c6728941118e355c0418623090203f4021839b0986386a021c15d19ca25044638d572082020a01fc03501fa02840318073002200fc007874b00a602cc02187e9098e005c027875100d6031c2638dd50cd619b400280530b6e035c04a805b043e020a02dc0051baa131c063805b05ee03f4335866d00a616dc06b84810c4601741cd83a107460f0c03b8371070232440368f23127e2db463f8295102a1234081805f0a46325a036c2f7098e3754335866d01ae0bec1d48337125a0fe45aa806d014a040c02f405d81ae014c0028dd50cda19ac263809501fa16dc492813900e201dc02e815e80e3131c06b80051baa19b43358095124a04e4246856d18360176038805c812b23d447989430dde01da038c4c705f612346ea866d000a16dc06b806d07f208e419b880d05861bbc2b688cb07d224fc144849d06cd01b62638dd5000a14dc1638c7f099205cc49a856d12060b7c0ce81e080bb3c8c3718941127e251c4798b6d104a249463f816102c604e41fc8e8f0471016e07e80530b6e035c15982f918da250449f894711e62db4412875100d6057c63f823707f220345eb83a1124a05840b1832e809f131c6ea80b301ae1d44035848d00b60bdc0be82f9009e14dc3af83a11bea0fe202dc753029e019416d80af05be016c02f82d902d243d202dc14302460454151825c809f31b44a0893f11e600244928f591789010e01a80a10cce018c0398011007e003c3a58dd50cd619b402182f7009e016c263404f81fa02cc00b8c6d078e24fa021c0430e963754006804f0ea205e403a88ed0b5611e40b482a6809f131c00b87510902188c1fa806b0b621cac34b81f711da050422b81b70ea6053c032404381fa1d2c029804f05ee0034263801700860e7c041848107ea16c434b904480870abc6ea80050166028402e85f30ea201ac03282df05b6033c03680430ea60bca021c04303a6347c203406d859e0dac426804480cb148c264405f81620b6a02ec5b701ae175c47a88f312861bbc03b838c80b71f4c03286cf02b5013e3a5828d0ea60baa01ac011088e003c01a80950252031c3068753178a03c40e880430cce018c039805f00b6044402e811700e2375401f80b7017a01b43a8804f05be029c035406d8c1a3754059806d092d02de223800f006a1834333806300e6004402f805b022201c46ea80b300da012a053c6fd05ed025601a866700c601cc0088447001e183402f805b022201c46ea80b3012a01b636484c70d3e0174805804f016d017e2568ed71f8e050423c86070e4900d6007860d002201cc33385cd0ea200d4053804300bd00d6223800f0cce1d446ea80110ea6053c5e2860d0b9a01cc059806300ba3294060906b009601b426381e5006a1c9417b820705f20024448832e8183111c00886c9098e1a7c333800f0c1a173402e8ca50ea62f146ea80b3006a02de17b8009127e04fc6364035888e003c3a8806b00e2375401f8551006a0b7a038c447001e18346ea801100e6199c3a8806b00e21d4c2e682eb1972003426380a700b60c5405b8f73184210cc01a80ae816f183476b804b2136079439240a78c1a12b40258fc710ee12a2038c00f00e6075c03884ad012b3b5c5a48753086901c60398011088e003c0eb805b02221d4c03840358a4600d2038c05d05d60bcc0b486cc80bf18342568ed700963f1c43b8b99075a40e201fc44700c601c423c801100e6199c007803f004b017c02e86cb0c1a406c02583430e4a0eb411581d10b9a1d44012403f8142014c01f84c71baa19ac3368011001e01c421c85190166035c3a8806b00ee32443a980dc80ef24cc4a083bc807f018c038847900be0044039866703961fa404086cf001e164c390862504121d4401f4071876601dc0398063012a01c42f286c9001e054c5a4407180c601cc00880b300ee156c0388519098e111c01ac0a10f2601ac00880b3006a3752038c51903960aac09b84c7027e01c204ac06300ee16542cb855b0a320044059807301fa02540e582ab026e01c426340958142014c2db80fd00d6199c04984c7060e005c34b87210be60f3c0728082812702842db806b091a156c039806301ae199c040800d0bca003c6ea82f70da219b433583f506d2020c46484bf17d501de039806300ee131c3f4845e807f010c01f830280ef0ecc007874b1baa00140358519002202cc03180a1006a0aa409b80771cb2402a03bc073002202cc3b080a1000a375401a80710ada1edc2468933125a324403b82f702fa190c6d3900a80ef123406b866702d225cc057814103be068419b804f07f2075c76c8bc500fe225425384bf06e22fe404140719baa1edc7db82f702d225cc05781410342086c02782af02e61a7c00b8153040900d63b0848d01ae15a47db8035058e0fe44248071127e233c1c4407183de048201ac56909923ab41c3892c8023030401a80630ffe12640388179014e199c03187ff00e2003c24c803500e603dc00882f7072a01dc18683090be20cfc32c84790c4601d42d54077a016028402985b70ffe) (ReplayFast.packedGroup 6 0x12842ad848f009d04360868009144905be33b8103860202dc034869f0e2208ac1408180816f01a48d4865f0cba02dc08181af053a0b4c0b7404f80d2066c14e804e85671d440e842ab8cee12da0e8cc5f001d001600281d0822b001408a40a5800a029202dc0051775007e00f805a854f001419e42a3803e0c0a009c01f0025003600f800c806f001401b4033803e00ca14dc005093508c6002823080b3001402c418d803e063214ac005079500660028018820300140804293800a1592147c005067505ce00f817283df00140f740d3803e034a0e7c005039d0a2e0028dba850f00148754283800a1df20a3c01f028d057e002815e84f700147d34271800a2bb2136c01f051d09a600f91ca84bb00147cb425b800a31fa0f1c00503c509660028dc0849f00143774165800a0592126c00508cd091e0028af0847f00144654239800a359211bc00510e508be002883c845700143dd4221800a1ef2070c01f01c1085e00285008413001427f4207800a1efa102c01f0ab107f600f82f083c3007c17941df803e1a6a0ecc01f15350756002864e836b00143cf4199800a1e920c2c005096906062ad819a82a71ffc2e887210e4611e40a9407780ee0a1a031c00700c505be24a814082a708840a0413998ae02ca06ccd6101b1044e7718072811f01f4047411199223b0a051cbc520b2028a06cc01f000a037c6ea8191088102d600f82330749029e00284e48147099c0634099859614dc03f83e680d302a4689811080bb146404c404385a6085a013c7ff045209ec11181d8800b001400fc74b003e1d74007401f8e961d3c3a681e102a6009c3fb8043003e111c4fc8e0314cd007e223801f0be601a48064043801e009c021805d023a028c0538a128147009c051801f02a61ecc59f85f3201a12b477d40a78556054c3fb80a707fe2e2c07c81c90be20d5c0c082210271017600f805d1bb9010e00f804301b20174013815314ce2a7409d84c1016903660f88a048087007c4ee8a95004e036400f81e5005e1e3c4b189f914ce28ac24784db00fa08cc05a8e03042a15a40cc88c9030a0e6c7728371094a010c45e88c5112e369c43f816f0b7a075412340d99426007c0a987f7060208144fc8a670226120470185f3201a0b7406c8c991a1d044e533801f042a380a013c74f0226009c0394113804e077a05ad00d0ed9009e3a7802680ab09d409285da804f1d2c0a982370fea015405a82d50602009c1028cdf04ba135c1ab8113044e06d205ac00f08a6054c11b87f5003e02d418681f116de01748068b3e816b007c02689ed00ba124202ac00f02a608dc00f874d000619e40fe82d50602009c102837d19c6015406880b5195107f600f804d13da289402e8ebc8263124c06f806b1ac2360a040c93f03f9007e00f80ff027e082407e401f8e961d3c040823702a608ac00f81310126287c3a6813b040e003a040c237045604c40408a9c8457284c098823702a608a413d8a9d02a61fd4222830d19f60932098c1311425028e16280a2840f45c4193876c83bf114c0ef4131801e08dc10381530262007c3a7822e8263081c5498131040e1edc488800f02621d3411b822b026208dc11f874f0b9e08e2115c23f056a1d3c199822b0b9e0c9c85589f90466093c1a7877d14a5093e2e7856304da2a52115c15304f608a43fa863108fa0b945e8835b0be2337c6908827033504c611b815304f604c42d485d0826308ac33c815304521fd4393813119fe393211fc15304f60b541808bd0847342ac3db89110ad2124c4fc8e79145508de3a581e183c2003a117ca9313f2138c52a422d84d627f2115c1530cf208a43fa827b1cbe088c2e8814108f20c8a111c0f706160d6210bc16b06ad028e0a980f705560b6c11780a317150826600815281e303c414e8312840f41640a9420582a60c04734420184d627ca0f0c4cf0e9607820ccc2330ad21d745ab8b8d1106233c6ae83a7033236540b785bf06ea0a5c1cb83eb0c9a07ac14d41e183c200ac5d741fd8f1e0cb42b48e5b03de0bd417f8bff011507860f0874f169e054c0fbd05903cb09cc0ed41e18e9e077e0498b4e83af109417341d18ade1942056c5b7015906de6ab835d0039068603c8f111ddd04ae295812a8333123c2928fbe82fb02bc16282da82ef0fb40bf41538e96054a0bac41908e9057623d838b02b9058e08e8b4e82c305245e2415d850210da0adc2711481054e3a7874d001e299c26084d88293098c05941438152011209cc2c5028104b611a88148253035c01a80a10d420662088c111015e1742091c3c113fd04861cd8d0480db0b6403641178286096208ac523090503be72e80ee822302a40818d350161040e145865c81e306a48da816b05ae093a077c16b07060502072c22305a206a40bb40dd9fea050416282de80e30a74189807081b739747b3865d053a0a2c140816b0282033e80e8494819b1ac422540778daa01da060c55b05bd02de32e828305020112053c7f705561ed2052c7bb1372162a04cc523039102562b4852319ed024e562807280ef0a7432e4071826e01be14e806d85760b7a031c0a905c5017611d826903b5016e0028b6d04d61e74501404f82d60a9a01ac0350721010e29280990672128201fc0830932122401680ee806b003c1c680350086131a01ac499007e00d407e8063001e)))) (q (q (ReplayFast.packedGroup 6 0x1ac01684ed0a4601ec02c892c804f1834013831504ad00ee306829e804f12b481e401580260acc002802700760052013c11d004e010c5a7805e8077001400b81d115ae0e6c159811d004e301c17a803a808709a472d40278132131a00ac93f16da00540138e11028e26f2013c5232459005608689f280270acc0e880170c1a001400987ff004e0134185804300ea00540318241054615cc2188c9900a1018e07b87ff0a4e05e40738710802b010c159800502c60052021c1d10026005c15987ff009a0c2c013802f0902069c0218079193206b202fc2f7178a110c035404d8c1a12b481e8fc7009601d40a083ad08b240ec2d585b30e4203543454015978a005417b4017800a074462f8e11178a131c02680b3029e005c33b856909261d44035852300ca13b434f892d0cba225c1ef8208802f014c06b8e11014200d400b85b7048e24d4496890316aa0a1c0d881d519ca3c8c0f483ed09ee0d8409684fc809b317c02984c7178a38440218005002607442b482b300d6148c026808300fa0922026ce1100d6148c26385690ffe2f14311811d00fa2ff402f88bd0cee013444b831101ee093404b83050c4619dc8d4809d0b9a0e2c1c080ce80c30544115405f9c22363445e8b0f091e014c06b80a1006a005c2db80a7045e075416482cb046a0f92027c11b0495010e62f8005004b0bdc7088bc5057208cc0e88751027a01aa00ac06b1c2212242214011945a17ec51140078bf6282a002c01303a200143068c5f000e0044162807300860052003cc5f178a384400982f704660ae4003851905423a1c03540078026001c1628c5f05ee131c5e28e11056601ac07180b30ffe07ea003cc5f1c222f1417b84c701ae0744002860d0026009400382a1056201ac3458619011d001e00284ad18be0744306801300e63f1c0a0800703a10096256860d207a01ca008c60d095a004402782b1026e1a2c01280d90281013e00884ad00c6001e30682bb000d0046256804f0c1a1204008813700c2086c112909b024a0ca2008c48100be00bc0d3801080bf02ec80182bb00da051402f40d984361c8c2d2872480c712b43068141000e018c306868b03e6125a012c04f0c1a11e415d8007056204dc3458061004a074c0e14007800e0b7a05dcf11028100460928010809f013c07b82c5060a01a605780ea809f1ffc30684ad009e03e4034404f8ffe1834256804f00d31a2c390872308fe1662027c7ff05620b4c0e4814a80231834194818e800b004c0e882b3000a0a3462f8e11178a131c029806b002202cc0398043014200d400b85b7048e24cc49a892d02be240c5aa8235050e093c110819d032a0bd40de82a5055a02a40f040438cee01a4038861f02d205044b9813702f900461598c5f00d6014c2638bc5000a004c0e8804f0142004400b80430b6e031c24680bb01060e7c25f821f0bfe24ec478855b11fe0a1c0398195122a0b4480e8075026e11fc1a640bb80d6013c05085b7002238441db84810c4600bc05b88f100e602fc1eb839b017502fe1c58381203a1c4448a80a923ea02c205dc3011b3e177a05bc48d0b6e2d5c47f8ea516ba2ff40ea8235083a0d7c00e40999d7a29ca027c67700e205ac05b85d102fa0aa40788136808703d43128043203a0ac43458260800b0acc08c82b30026074462f8e1101ae2f14029806b05ee08cc00488c911e202b40278083091a12fc1cf82bf013202ec0508011002e16dc4928005045e079c0cb88bd06c60ddc14b40bb80d638445e2800911920744027808300a6355c2ad87ff10820ae411980751d0e14642d780ed01ee02fc05d804c81871ffc312822904460132056ce1101ae023e06180b2809f384415c8053009e028424680ac809f1ffc31184810cee013408380f7058a089c09b85b0808708a407a87ff203a080c34580f90392010a026c67702a5004e09f84911c220acc06c804f09220acc035848f01be131c2af8e11178a004c0e8808f009a0bdc03c80a10022036c1328277046a1ae435d8176811f1244159806b009e037c0098113011d036e247855f1c2202840088265022a192c13b408f891e131c2af8e110a3a2f142e786ed05ee043c15c8bf3125a05cc1c78643011d013e2488e110566013c06cc0b3029e032e06c806a809f124470880df056601ac29684c7178a0744009804f009a0bdc03c801122923b42027c06b03a2013c0088113011f2f140478e10818b04e45024015815e031400a81a480f3183436080790cee036c32e892b029a173456f81d6809f08a430686c10cee0c3c02780db034217341e28c08809f183436082aa80270744159812b009a032c7088bc5098e037c035852d009e02cc0a78013002e0644144404f80d6037c70880531ac2013c05080111f91013e06f8e110a5a0bdc06b816f128224fc4a28c9116da09444758ed104fe0abc164804e82df0bdc06f805300e60a4c196816f0abe081c0f782fe82732f3c52640cb825604e454380cb13b504e6159812b193e29a406589d682570acc2488e11178a131c06f806b027201ac06f8e11178a07446b081810256004400b8f348257014c03981038cee08a406f8e110a5a035c3128191091a040c4a089450472324446388eb046a36f409581b682070a341968103014a0614471418181be38442968bc51bca0bda027c6ed0c820f5420d841f0b16) (q (ReplayFast.packedGroup 6 0x66029848d047e1aa406b8e1104660024404893f0a6a08840cf81eb12662274648815f138a2d72000c0050126004c051801301be000c002809f178a384402980190396147407e819102e200f46b0800116ae23944ae400180d6124c06f8e11000200245f988c911ca070200ec013001d0066009805301be000c04f8e11098e003c84886a90ea201ac0c88027181900160028019027600140e5800300262f1470880df0a3a00741a48ce912663244159892900d5007600c81d1000a072c0098e1101be1474001809f0da60074159806b005e12f42ad82a711ca30ec0418611026a03fc0d180e702ad007600280190da607440e580131c22037c28e8003013e0acc035802f097a156c15388c911ca30ec04186110bd23584090401981fa004c0028019005a00140e5801300a607442498003178a384417b82b9003a0d2405085b71b4e24b40cc85230719007600980050032064c03940198026014c00281cb0006027c5e28e1101be1474159806b005e0a340b88001117a225c018805b05d201ca000cd61032201ac2478e1101be147406b8dbd026214bc00084cb04f22324472841102120d7c13d8235003900063378671007222841bc800106ba0c7400c402f80260acc0c0806a805b007c0394005827e004c025800500be0acc03580730026131c0018e11013e02540508569178a010c34f86af054e0202010c2f52085001600984c7000a020c00182b300d6123404f84bf02ca013406386050096074401a805700760a340508e1106922f1406b832d00fa00b40178941127e250c6488879118e2db44898377004201241388254805f3a3417f81e303da1c041b98166800b004c026804b03a2000c01a803b00e60c040178eb3017e0c0430885c7000a343c028404d8026013201dc0030026016201ac1d1009600d402f803b203a013c03880ee809f00ec80e86831ac604dc027405f80260744025800300b3042c15e8072809b0f24025c0030026131c04f8bc500a61aa401e806b00960bdc0268569008601ca026c013178a000c04f84c7007a01ac02582f7091a014c354800f006a3844196804d010617dc25f839f02ca01641a480a115de1b8c47882ff11fe07a4143405980b200ee154805e802300ec09b805f002201ca02fc681050201c406e404d80262f14001809f098e00f4035804b006a013402ec0130142000c7088349076e01ac246809f00a61aa42c28bc501ae0cb408e80b7047e243c49f822105fe078c0f48703031a0a1c16582c9120232440ba404d80262f14001809f098e00f4035804b05ee003c01a804d00b301cc80e801103522452026c2a90099011601d8137009a4074022804f815236bc00a404d8d020572025c05301ae38441198009127e390c118819f1266057c2dc85bb02fd010e7088523098e08ac0b9893f055e233c5d58097049900f600983b280771a0c0724035827e004c06f84c71c220acc0358191004e00d460640279c2214b400184c7013e2f1401383b7053500d60098e110a5a000c04f8bc517fa2edc044403180fa14b413f828b12661cfc08840278a5a0402009cc5f0126079482c801280430b24027401398be05ec1e089f90026317c2fa87511946080200fc1930019005e12c81cf04e20a5a00ac17d00de0502009c003024500460a18710800f09cc00940038006001c0d58160800f000c049800720b2076c008801384ce2f12008c003000e07dc04940078006001c0f880110026001c00183990125004e001800703e2004400380030126097c3f5844c802306ac0a440078006024c12f8011000e2f141338263018e02cc11487ff0026030c07a862500621ffc34580d301f217c40df835a8027003c003c0110006024c12f8007140a27ec0f281ab04521ffc00a80c301ea189411683410026005c79182f506b20d4c06980f903fa0c4483340178006097c04981ab03ca08a43ff80f5018608b46ef8941127e23cc16689f10ea20c4410086670d16034c00f80f900ba17c200ac00713f1004e1808086802342440018093002238445e284c700a6037c048826704c6031c059800f0ea201ac03e852d112a202445e82f716aa040c5ee80a08023001c4fb89fb0022019c4f840118006424400389fb140a27e40f286250ea227dc1928ddf129a06ac19684531f5202ac100852d175e0a141ee88c7181a174c25c400784d6000a002c2a50866407405781830161000e0e880050396000c0f880070e621ccc3ae80a1006a00442e786c90c1a082c02580ff001a0d0c07982f700261fa41da830d063e094c01e821304dd004e70882b901be064428e8199126624b443c88970486091428f827c802303f4003c00503e2072c0e8800718be02cc00a86c90c1a012c1cd80131c22037c00881c4802b317c7088007029e00140018035014207c405a81cb00a616dc249822f125a06d2009c7e90d9207340dd40078026001c03940118ea23582003c01300421244002813b002600140f882b3000e285450683bb139d001e1598491002600140f881cb020a03ec8b8800707de0042003c16d000e2cfa008ca23144a00446354013800a07c400181cb001a0acc0098e11016a0bdc207806a802700141cc8490800b04fc00282b302c601ca002c2b3002e00140e88013002a0a3408e803b01d2009c02180c5098d010e2498c5f1c222f140598083018e) (ReplayFast.packedGroup 5 0x5c49a89131266324417e88bb0b0a1edc0708007003208ac2ad801506921c0c230846d0b6612ec20c4015802a01a41954019800a000c34f801500ad004e0e887b7027e000c00080e1000a027c708814f01662f1406b80070012031c009810b04221d4403580cb003224fc4a1894716da244c412824703f213b400b83350cce146406680ed00ee1c141628bc28033000400280b31c22053c3db81d10012004c001813f02161d44065806b013e031c1088bc50116035c118828f05fa0cdc1b188bb002e24cc49a892d1272210c4898897104a3a3c19a82f5003615a429180190172093200dc585000200140598003013e084406b8e11002a1a7c10683190e0a095423683b7007d00561d78f93026e0052004c0050f6e04fc0038613173e1a7c004829905ed0026000800501662f147088009087900660018001000a38440a78ea3125a225c49988790a46123c04f80b3178a0bbc1b1884f0136085c3dc801b03b9004e0028e110002000c02b8036801b0c5c00686d3002500460028072800f001470880010166001c0f881cb0022008c03540138002000c7c98032800f001400080b3178a098c00284c70006027c02986a91c2200040a780b3178a035c00385852122004403580190bee17e400e8933126a24b4648887912262d54147823100260cdc45b801f0a6a2ff200fc46d003e19c41078702803f215414b82c100fe062a00ec005098e001c8488053178a000403580ad05ee000c04f86a91c2202cc0a78065001e035c0da8259039e005c33383490df61be400980711d5625144a383df104a3a3c1d483a30ada20ca00cc005098e000c04f80530d5200040598bc501ae424400c8933125a23cc5aa8bd7051e08c41b0812d1d9e057a00cc0051c22000405980530006027c26380290d522f1406b909104b6073c00b82b7002625044798bd7025a057c2dd83be80270a3c1188362802300141d9400780060624003800101662f1413180530006027c35480df1c2200040a780b3178a0644606893f128a251c5b688eb104a02441e88246800f00040d58490800b00040d58c5e8003004c00080050146024a000c001000a024c0018013013e2f147088053000e072c0c9801f0692028405a82f70b6e0ae407e84931b4e08dc4968901033214a40944007803a004c0298001000a000c04f8bc51c22131c8488007018e00f4035811d091a006404185f7030e0e7c01382f700220d240508aef04ba23c411e81b8804f17dc11f86a904660024141893f0b7216ec721821c8033004c5e280012122001400380c7007a01ac08e80530006027c26386a9003a024c1db801905ee017402285690085))) (q (ReplayFast.packedGroup 4 0x43a98a9d00021d4c229896d00021d4c00280ab0c62006400a85630eba008c499892d126e32444638b5511d6303446f852d023d005631882290cf6005400e4019800218c43a98c5f04be001451580ab0452114c3ae82e10036008c496893716aa23ac00f80bd05da07d423084770be200641a8401f800a08a400f851904da081406881df0336156c0524023a1620a5200fc00105be156c064401b800a006c14e801d8ece000200dc001022e006c16f8c9b0ecd006e72f826d040a03440d9819b0892199200cc0ed07c5005e10c8000802b11dc362872480272e54000401180aa0002006c08505b5002e00087ff04ea010407c82b10bb207242f840098ea60002003c00102aa1ffc13a82230cce002c2e88726800b1d540004003847600060008005178a02cc131800500e6001400184c7001200340034009800a000c26380250395000e0018005013e3844000814f01662f1400387b7027e07440088009018e042c108875100d6032c009893f128e2db4412824709da3a3c19a866706920bd40768077058a0052009c001000a02cc708814f0f6e000c008801303a200243a880cb00d6027c0638605042204fc0858bc501ae08c41478363002e24cc49c8c91104a3a3c19a82f501da011c0018001000a027c5e280d71c2202cc147823106c6) (q (ReplayFast.packedGroup 3 0xc62f800902b5000e00080030ea60762001c00300120dfa001c001043200043a9800300162a7400087530452001c3ae8005023a2ebc2f9832719b21a7c533856900c1002e00080032062000462f825f0ea608a4003875d000a002c1938ef680171ffc1ec83110d3e002c28c80210265002e00083d90d3e0c443ff800b0852003424285f105760052006c2af19e224b45aa80c10455002e000800b1a7e003415d85f0802b002c006829105bd0036000800d024d000e00b80010ea62a740008003002a1d4c229832d18be1d74542855d0a3a00144b18285192202346c68a66802b002400a8453025d00560008753150a) (ReplayFast.packedGroup 2 0x24007800903fe00040ad8b4e8003005c0018ba104ea0002001c0010ea6317c0ad80010ea6284c0008ba900021d4c62f815b00021d4c0028007000604740ac8bae800f005c82c80010ea6000c01580051946299a001c0091426000c62f80070026071a003c0010ea600140019059023a004410a8bae8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444671 : (runProg 6 (evenMask 217) (s2444671,get4 s2444671 0) p2444671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h11 h12 h43 h50 h58 h64 h122 h125 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2444671 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3311,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1155 71),Z4060,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1892,Z2664⟩,⟨⟨Z454,Z3589,Z454,Z454⟩,⟨Z1412,Z4138,Z1412,Z1412⟩,Z2054,Z2785⟩,⟨⟨(R Z791 u76 76),Z3805,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1561,Z2299,(R Z2881 u64 64)⟩,⟨⟨Z992,(R Z3950 u27 27),Z992,Z992⟩,Z1722,(R Z2433 u107 107),Z3098⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3335,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1198,Z4077,Z1198,Z1198⟩,(R u6 Z1925 6),Z2684⟩,⟨⟨Z609,Z3641,Z609,Z609⟩,⟨Z1462,Z4154,Z1462,Z1462⟩,(R Z2138 u58 58),Z2807⟩,⟨⟨Z873,Z3840,Z873,Z873⟩,Z1581,Z2334,Z2906⟩,⟨⟨Z1032,Z3984,Z1032,Z1032⟩,(R u43 Z1760 43),Z2471,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3433,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1275,(R Z4095 u50 50),Z1275,Z1275⟩,(R u7 Z1974 7),Z2700⟩,⟨⟨(R u6 Z647 6),Z3710,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1493,(R u43 Z2226 43),Z2833⟩,⟨⟨Z925,Z3883,Z925,Z925⟩,Z1622,Z2359,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u6 Z1067 6),Z4008,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1823,(R u122 Z2578 122),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3509,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1386,Z4112,Z1386,Z1386⟩,Z2011,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3757,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1518,(R u12 Z2242 12),Z2853⟩,⟨⟨Z958,Z3924,Z958,Z958⟩,(R u1 Z1650 1),(R u43 Z2387 43),(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨(R u7 Z1113 7),Z4043,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1857,Z2626,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3315,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1170,(R Z4064 u27 27),Z1170,Z1170⟩,(R Z1902 u69 69),(R Z2668 u50 50)⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3602,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,⟨(R Z1425 u76 76),Z4142,(R Z1425 u76 76),(R Z1425 u76 76)⟩,Z2062,Z2790⟩,⟨⟨(R u1 Z804 1),Z3823,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1565,Z2306,Z2887⟩,⟨⟨Z998,Z3958,Z998,Z998⟩,Z1730,Z2442,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3372,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1207,Z4082,Z1207,Z1207⟩,(R u70 Z1941 70),Z2688⟩,⟨⟨Z616,Z3654,Z616,Z616⟩,⟨(R Z1478 u125 125),Z4158,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2143 u58 58),Z2811⟩,⟨⟨Z884,Z3866,Z884,Z884⟩,Z1585,Z2339,Z2910⟩,⟨⟨Z1039,Z3991,Z1039,Z1039⟩,Z1775,Z2479,(R u122 Z3195 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3441,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1294 u58 58),Z4099,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1979,Z2707⟩,⟨⟨(R u6 Z653 6),Z3718,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1499,(R u43 (R u12 Z2230 12) 43),Z2837⟩,⟨⟨Z931,Z3905,Z931,Z931⟩,Z1626,Z2363,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u70 Z1086 70),Z4013,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1830,Z2583,Z3246⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3517,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1390,Z4117,Z1390,Z1390⟩,Z2025,Z2755⟩,⟨⟨(R u71 Z732 71),Z3761,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1528,Z2263,Z2857⟩,⟨⟨Z977,Z3928,Z977,Z977⟩,(R u65 Z1670 65),(R u43 Z2394 43),(R (R (R Z3074 u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z1124 7),Z4047,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1864,(R (R Z2641 u113 113) u123 123),Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3319,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1181,(R Z4069 u27 27),Z1181,Z1181⟩,(R u6 Z1912 6),Z2676⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3615,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,⟨Z1430,Z4146,Z1430,Z1430⟩,(R u57 Z2072 57),Z2794⟩,⟨⟨(R u65 Z824 65),Z3828,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1570,(R (R Z2325 u105 105) u125 125),Z2891⟩,⟨⟨Z1002,Z3970,Z1002,Z1002⟩,Z1741,(R Z2460 u64 64),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3378,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1215,Z4086,Z1215,Z1215⟩,(R u70 Z1949 70),Z2692⟩,⟨⟨Z625,Z3670,Z625,Z625⟩,⟨Z1482,Z4162,Z1482,Z1482⟩,Z2161,Z2815⟩,⟨⟨Z895,Z3875,Z895,Z895⟩,(R Z1610 u64 64),Z2343,(R u57 Z2921 57)⟩,⟨⟨Z1048,Z3997,Z1048,Z1048⟩,(R Z1796 u107 107),Z2485,Z3200⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3469,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1316 u89 89),Z4104,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u71 Z1994 71),Z2722⟩,⟨⟨(R u70 Z668 70),Z3733,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1509,Z2234,Z2841⟩,⟨⟨Z939,(R Z3910 u27 27),Z939,Z939⟩,Z1634,Z2368,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u70 Z1095 70),Z4034,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1841,Z2597,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3550,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u12 Z1394 12),Z4121,(R u12 Z1394 12),(R u12 Z1394 12)⟩,Z2035,Z2768⟩,⟨⟨Z755,Z3786,Z755,Z755⟩,Z1532,(R (R Z2273 u76 76) u107 107),Z2862⟩,⟨⟨Z981,Z3933,Z981,Z981⟩,Z1693,Z2410,(R (R (R Z3078 u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z1139 71),Z4051,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1879,(R (R Z2646 u113 113) u123 123),Z3303⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3327,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1191,(R Z4073 u27 27),Z1191,Z1191⟩,(R u6 Z1920 6),Z2680⟩,⟨⟨Z590,Z3623,Z590,Z590⟩,⟨Z1453,(R Z4150 u50 50),Z1453,Z1453⟩,Z2117,Z2803⟩,⟨⟨Z847,Z3833,Z847,Z847⟩,Z1575,Z2329,Z2901⟩,⟨⟨Z1019,Z3978,Z1019,Z1019⟩,Z1745,Z2465,Z3158⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3385,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z1237 u9 9) u27 27),Z4090,(R (R Z1237 u9 9) u27 27),(R (R Z1237 u9 9) u27 27)⟩,Z1958,Z2696⟩,⟨⟨(R u6 Z635 6),Z3690,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1488,Z4166,Z1488,Z1488⟩,(R u43 Z2191 43),Z2820⟩,⟨⟨Z902,Z3879,Z902,Z902⟩,Z1618,Z2351,(R u57 Z2925 57)⟩,⟨⟨(R Z1055 u69 69),(R Z4002 u50 50),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1800,(R u57 Z2502 57),Z3231⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3495,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R (R Z1372 u75 75) u89 89) u123 123),Z4108,(R (R (R Z1372 u75 75) u89 89) u123 123),(R (R (R Z1372 u75 75) u89 89) u123 123)⟩,(R u71 Z2002 71),Z2736⟩,⟨⟨(R u70 Z677 70),Z3746,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1513,(R u12 Z2238 12),Z2846⟩,⟨⟨Z949,Z3917,Z949,Z949⟩,Z1638,Z2381,(R u57 Z3000 57)⟩,⟨⟨(R u70 Z1102 70),Z4039,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1849,Z2616,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u12 Z433 12),Z3566,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨Z1405,Z4134,Z1405,Z1405⟩,Z2045,Z2781⟩,⟨⟨Z781,Z3795,Z781,Z781⟩,Z1538,Z2280,Z2871⟩,⟨⟨Z985,Z3937,Z985,Z985⟩,(R Z1716 u50 50),Z2418,(R u122 Z3093 122)⟩,⟨⟨(R u71 Z1148 71),(R Z4056 u50 50),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1884,Z2654,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3312,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u71 Z1156 71),Z4061,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1895,Z2665⟩,⟨⟨(R Z468 u76 76),Z3591,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1414,Z4139,Z1414,Z1414⟩,Z2059,Z2786⟩,⟨⟨Z792,Z3806,Z792,Z792⟩,Z1562,Z2301,(R Z2883 u64 64)⟩,⟨⟨Z993,Z3952,Z993,Z993⟩,Z1724,(R Z2434 u107 107),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3337,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1200,Z4078,Z1200,Z1200⟩,(R u70 Z1935 70),Z2685⟩,⟨⟨Z610,Z3642,Z610,Z610⟩,⟨Z1468,Z4155,Z1468,Z1468⟩,(R Z2140 u58 58),Z2808⟩,⟨⟨Z875,Z3841,Z875,Z875⟩,Z1582,Z2335,Z2907⟩,⟨⟨Z1034,(R Z3985 u27 27),Z1034,Z1034⟩,(R u43 Z1763 43),Z2474,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3434,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1291 u58 58),Z4096,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1976 7),Z2701⟩,⟨⟨(R u6 Z648 6),Z3713,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1494,(R u43 (R u12 Z2227 12) 43),Z2834⟩,⟨⟨Z926,Z3884,Z926,Z926⟩,Z1623,Z2360,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u6 Z1073 6),Z4009,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1824,Z2579,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3510,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u12 Z1387 12),Z4114,(R u12 Z1387 12),(R u12 Z1387 12)⟩,Z2017,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z721 71),Z3758,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1519,(R u12 Z2243 12),Z2854⟩,⟨⟨Z960,(R Z3925 u50 50),Z960,Z960⟩,(R u1 Z1656 1),(R u43 Z2388 43),(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨(R u7 Z1118 7),Z4044,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1858,Z2627,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3316,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1172,(R Z4065 u27 27),Z1172,Z1172⟩,(R Z1904 u69 69),(R Z2673 u50 50)⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3610,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,⟨(R Z1427 u76 76),Z4143,(R Z1427 u76 76),(R Z1427 u76 76)⟩,Z2063,Z2791⟩,⟨⟨(R u1 Z806 1),Z3824,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1566,Z2311,Z2888⟩,⟨⟨Z999,Z3964,Z999,Z999⟩,Z1731,(R Z2456 u64 64),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3373,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1210,(R Z4083 u50 50),Z1210,Z1210⟩,(R u70 Z1944 70),Z2689⟩,⟨⟨Z618,Z3656,Z618,Z618⟩,⟨(R (R Z1479 u89 89) u125 125),Z4159,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u122 Z2157 122),Z2812⟩,⟨⟨Z886,Z3868,Z886,Z886⟩,Z1586,Z2340,Z2911⟩,⟨⟨Z1041,Z3992,Z1041,Z1041⟩,Z1778,Z2482,(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3443,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1295 u58 58),Z4100,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1988 71),Z2712⟩,⟨⟨(R u70 Z661 70),Z3719,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1500,(R u43 Z2231 43),Z2838⟩,⟨⟨Z933,Z3906,Z933,Z933⟩,Z1627,Z2365,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u70 Z1089 70),Z4014,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1834,(R u122 Z2584 122),Z3247⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3519,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u12 Z1391 12),Z4118,(R u12 Z1391 12),(R u12 Z1391 12)⟩,Z2028,Z2761⟩,⟨⟨(R Z735 u75 75),Z3762,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1529,Z2266,Z2858⟩,⟨⟨Z978,Z3929,Z978,Z978⟩,(R u65 Z1673 65),Z2396,(R (R (R Z3075 u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z1126 7),(R Z4048 u27 27),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1866,(R (R Z2642 u113 113) u123 123),Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3320,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1184,(R (R Z4070 u27 27) u50 50),Z1184,Z1184⟩,(R u6 Z1914 6),Z2677⟩,⟨⟨(R u12 Z538 12),Z3616,(R u12 Z538 12),(R u12 Z538 12)⟩,⟨Z1433,(R Z4147 u50 50),Z1433,Z1433⟩,(R u57 (R u43 Z2076 43) 57),Z2800⟩,⟨⟨(R u65 Z830 65),Z3829,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1571,(R Z2326 u125 125),Z2892⟩,⟨⟨Z1003,Z3972,Z1003,Z1003⟩,Z1742,(R Z2461 u64 64),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3380,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u57 Z1223 57),Z4087,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1950 70),Z2693⟩,⟨⟨(R Z627 u69 69),Z3684,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1485,Z4163,Z1485,Z1485⟩,(R u122 Z2163 122),Z2817⟩,⟨⟨Z896,Z3876,Z896,Z896⟩,(R Z1612 u64 64),Z2345,(R u57 Z2922 57)⟩,⟨⟨(R Z1051 u69 69),Z3999,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1797 u107 107),Z2486,(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3470,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1353,Z4105,Z1353,Z1353⟩,(R u71 Z1997 71),Z2726⟩,⟨⟨(R u70 Z673 70),Z3735,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1510,Z2235,Z2843⟩,⟨⟨Z942,Z3912,Z942,Z942⟩,Z1635,Z2369,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u70 Z1097 70),Z4035,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1846,Z2600,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3553,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u12 Z1395 12),Z4122,(R u12 Z1395 12),(R u12 Z1395 12)⟩,Z2038,(R Z2776 u50 50)⟩,⟨⟨(R u12 Z758 12),Z3787,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1533,(R (R Z2274 u76 76) u107 107),Z2863⟩,⟨⟨Z982,Z3934,Z982,Z982⟩,Z1695,Z2411,(R u122 Z3089 122)⟩,⟨⟨(R u71 Z1142 71),Z4052,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,Z2647,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3328,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1193,(R Z4074 u27 27),Z1193,Z1193⟩,(R u6 Z1921 6),Z2681⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3632,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨Z1454,(R Z4151 u50 50),Z1454,Z1454⟩,Z2124,Z2804⟩,⟨⟨Z856,Z3835,Z856,Z856⟩,Z1576,Z2330,Z2902⟩,⟨⟨Z1022,Z3981,Z1022,Z1022⟩,Z1746,Z2467,Z3178⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3386,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1269,Z4091,Z1269,Z1269⟩,(R u7 Z1965 7),Z2697⟩,⟨⟨(R u6 Z638 6),Z3696,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1490,Z4167,Z1490,Z1490⟩,Z2223,Z2821⟩,⟨⟨Z905,Z3880,Z905,Z905⟩,Z1619,Z2356,(R u57 Z2926 57)⟩,⟨⟨(R Z1056 u69 69),Z4003,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1802,(R u57 Z2503 57),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3500,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1373 u75 75) u123 123),Z4109,(R (R Z1373 u75 75) u123 123),(R (R Z1373 u75 75) u123 123)⟩,(R u71 Z2003 71),Z2742⟩,⟨⟨(R u70 Z679 70),Z3752,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1514,(R u12 Z2239 12),Z2847⟩,⟨⟨Z950,Z3918,Z950,Z950⟩,Z1639,Z2382,(R u57 Z3001 57)⟩,⟨⟨(R u70 Z1103 70),Z4040,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1850,Z2618,Z3291⟩⟩,⟨⟨⟨(R u12 Z434 12),Z3568,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨Z1406,Z4135,Z1406,Z1406⟩,Z2048,Z2782⟩,⟨⟨(R Z786 u76 76),Z3799,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1543,Z2283,Z2872⟩,⟨⟨Z986,Z3938,Z986,Z986⟩,(R Z1718 u50 50),Z2422,(R u122 Z3094 122)⟩,⟨⟨(R u71 Z1150 71),Z4057,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1886,Z2655,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3313,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1158,Z4062,Z1158,Z1158⟩,(R Z1900 u69 69),Z2666⟩,⟨⟨(R Z469 u76 76),Z3593,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1419,(R Z4140 u50 50),Z1419,Z1419⟩,Z2060,Z2787⟩,⟨⟨(R u1 Z798 1),Z3816,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1563,Z2302,(R Z2884 u64 64)⟩,⟨⟨Z994,Z3954,Z994,Z994⟩,Z1725,Z2435,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3339,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1202,Z4079,Z1202,Z1202⟩,(R u70 Z1938 70),Z2686⟩,⟨⟨Z612,Z3652,Z612,Z612⟩,⟨(R (R Z1476 u89 89) u125 125),Z4156,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R Z2141 u58 58),Z2809⟩,⟨⟨Z878,Z3854,Z878,Z878⟩,Z1583,Z2336,Z2908⟩,⟨⟨Z1035,(R Z3986 u27 27),Z1035,Z1035⟩,(R Z1769 u3 3),Z2475,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3437,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1292 u58 58),Z4097,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1977 7),Z2703⟩,⟨⟨(R u6 Z650 6),Z3715,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1496,(R u43 Z2228 43),Z2835⟩,⟨⟨Z928,Z3885,Z928,Z928⟩,Z1624,Z2361,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u6 Z1076 6),Z4010,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1826,(R u122 Z2581 122),Z3237⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3512,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1388,Z4115,Z1388,Z1388⟩,Z2019,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3759,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1522,Z2260,Z2855⟩,⟨⟨Z973,(R Z3926 u50 50),Z973,Z973⟩,(R u1 Z1659 1),Z2390,Z3052⟩,⟨⟨(R u7 Z1120 7),Z4045,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1860,Z2630,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1176,(R Z4066 u27 27),Z1176,Z1176⟩,Z1905,Z2674⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3613,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,⟨Z1428,Z4144,Z1428,Z1428⟩,(R u57 (R u43 Z2067 43) 57),Z2792⟩,⟨⟨(R u1 Z811 1),Z3826,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1567,Z2317,Z2889⟩,⟨⟨Z1000,(R Z3966 u50 50),Z1000,Z1000⟩,Z1733,(R Z2458 u64 64),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3375,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1212,Z4084,Z1212,Z1212⟩,(R u70 Z1946 70),Z2690⟩,⟨⟨Z619,Z3658,Z619,Z619⟩,⟨(R (R Z1480 u89 89) u125 125),Z4160,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u122 Z2159 122),Z2813⟩,⟨⟨Z892,Z3873,Z892,Z892⟩,Z1587,Z2341,(R u57 Z2919 57)⟩,⟨⟨Z1043,Z3993,Z1043,Z1043⟩,Z1784,Z2483,(R u122 Z3197 122)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3445,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨(R u122 Z1308 122),Z4101,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R u71 Z1991 71),Z2719⟩,⟨⟨(R u70 Z664 70),Z3721,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1502,(R u43 (R u12 Z2232 12) 43),Z2839⟩,⟨⟨Z935,Z3907,Z935,Z935⟩,Z1629,Z2366,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u70 Z1091 70),Z4032,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1837,(R Z2590 u113 113),Z3257⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3521,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u12 Z1392 12),Z4119,(R u12 Z1392 12),(R u12 Z1392 12)⟩,Z2033,Z2762⟩,⟨⟨Z739,Z3763,Z739,Z739⟩,Z1530,(R (R Z2271 u76 76) u107 107),Z2859⟩,⟨⟨Z979,Z3930,Z979,Z979⟩,(R u65 Z1679 65),(R u43 Z2399 43),(R (R Z3076 u58 58) u188 188)⟩,⟨⟨(R u7 Z1127 7),Z4049,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1869,(R Z2643 u113 113),Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3321,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1187,(R Z4071 u27 27),Z1187,Z1187⟩,(R u6 Z1915 6),Z2678⟩,⟨⟨(R u12 Z553 12),Z3619,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1450,(R Z4148 u50 50),Z1450,Z1450⟩,(R u57 (R u43 Z2078 43) 57),Z2801⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3830,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1572,(R (R Z2327 u105 105) u125 125),Z2895⟩,⟨⟨Z1004,Z3974,Z1004,Z1004⟩,Z1743,Z2463,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3382,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u57 Z1225 57),Z4088,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1951 70),Z2694⟩,⟨⟨(R Z628 u69 69),Z3686,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1486,Z4164,Z1486,Z1486⟩,(R Z2165 u105 105),Z2818⟩,⟨⟨Z897,Z3877,Z897,Z897⟩,(R Z1613 u64 64),Z2346,(R u57 Z2923 57)⟩,⟨⟨(R Z1053 u69 69),Z4000,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1798 u107 107),Z2487,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3489,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4106 u50 50),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1999 71),Z2729⟩,⟨⟨(R u70 Z674 70),Z3737,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1511,(R u12 Z2236 12),Z2844⟩,⟨⟨Z945,Z3914,Z945,Z945⟩,Z1636,Z2371,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u70 Z1099 70),Z4036,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1847,Z2606,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z3563,(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,⟨Z1402,Z4132,Z1402,Z1402⟩,Z2042,(R Z2779 u50 50)⟩,⟨⟨(R Z763 u15 15),Z3789,(R Z763 u15 15),(R Z763 u15 15)⟩,Z1534,Z2276,Z2865⟩,⟨⟨Z983,Z3935,Z983,Z983⟩,Z1698,Z2412,(R u122 Z3091 122)⟩,⟨⟨(R u71 Z1144 71),Z4054,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1881,Z2652,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3331,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1194,(R Z4075 u27 27),Z1194,Z1194⟩,(R u6 Z1923 6),Z2682⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3633,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨Z1456,(R Z4152 u50 50),Z1456,Z1456⟩,Z2128,Z2805⟩,⟨⟨(R Z868 u50 50),Z3837,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1578,Z2332,Z2903⟩,⟨⟨(R Z1025 u5 5),Z3982,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u43 Z1751 43),Z2469,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3388,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1270,Z4093,Z1270,Z1270⟩,(R u7 Z1967 7),Z2698⟩,⟨⟨(R u6 Z641 6),Z3707,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1491,(R u43 Z2224 43),Z2823⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3881,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1620,Z2357,(R u57 Z2927 57)⟩,⟨⟨Z1057,Z4004,Z1057,Z1057⟩,Z1804,(R u57 Z2505 57),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3501,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R (R Z1374 u75 75) u89 89) u123 123),Z4110,(R (R (R Z1374 u75 75) u89 89) u123 123),(R (R (R Z1374 u75 75) u89 89) u123 123)⟩,(R u71 Z2004 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z682,Z3754,Z682,Z682⟩,Z1516,Z2240,Z2849⟩,⟨⟨Z951,Z3921,Z951,Z951⟩,(R u1 Z1644 1),(R u43 Z2383 43),(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨Z1105,(R Z4041 u50 50),Z1105,Z1105⟩,Z1851,Z2619,Z3292⟩⟩,⟨⟨⟨(R u12 Z437 12),Z3569,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨Z1408,Z4136,Z1408,Z1408⟩,Z2049,Z2783⟩,⟨⟨(R Z787 u76 76),Z3801,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1549,Z2287,Z2875⟩,⟨⟨Z987,Z3946,Z987,Z987⟩,Z1720,Z2424,Z3095⟩,⟨⟨(R u71 Z1152 71),Z4058,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1889,Z2656,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3314,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1163,(R Z4063 u27 27),Z1163,Z1163⟩,(R Z1901 u69 69),Z2667⟩,⟨⟨(R Z473 u76 76),Z3596,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R Z1422 u76 76),Z4141,(R Z1422 u76 76),(R Z1422 u76 76)⟩,Z2061,Z2788⟩,⟨⟨(R u1 Z802 1),Z3817,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1564,Z2304,(R Z2885 u64 64)⟩,⟨⟨Z995,Z3956,Z995,Z995⟩,Z1727,Z2436,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3341,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1204,Z4081,Z1204,Z1204⟩,(R u70 Z1940 70),Z2687⟩,⟨⟨Z613,Z3653,Z613,Z613⟩,⟨(R (R Z1477 u89 89) u125 125),Z4157,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2142 u58 58),Z2810⟩,⟨⟨Z882,Z3861,Z882,Z882⟩,Z1584,Z2337,Z2909⟩,⟨⟨Z1037,Z3990,Z1037,Z1037⟩,Z1773,Z2476,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3439,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1293 u58 58),Z4098,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1978 7),Z2704⟩,⟨⟨(R u6 Z651 6),Z3716,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1497,(R u43 Z2229 43),Z2836⟩,⟨⟨Z929,Z3886,Z929,Z929⟩,Z1625,Z2362,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u6 Z1077 6),Z4011,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1828,(R u122 Z2582 122),Z3245⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3515,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u12 Z1389 12),(R Z4116 u50 50),(R u12 Z1389 12),(R u12 Z1389 12)⟩,Z2022,Z2753⟩,⟨⟨(R u71 Z727 71),Z3760,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1523,Z2261,Z2856⟩,⟨⟨Z976,Z3927,Z976,Z976⟩,Z1661,(R u43 Z2393 43),(R (R (R Z3073 u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z1122 7),Z4046,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1863,Z2639,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3318,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1178,(R Z4068 u27 27),Z1178,Z1178⟩,(R u6 Z1909 6),Z2675⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3614,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,⟨Z1429,Z4145,Z1429,Z1429⟩,(R u57 Z2070 57),Z2793⟩,⟨⟨(R u65 Z821 65),Z3827,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1569,(R (R Z2323 u105 105) u125 125),Z2890⟩,⟨⟨Z1001,Z3968,Z1001,Z1001⟩,Z1736,(R Z2459 u64 64),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3376,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1214,Z4085,Z1214,Z1214⟩,(R u70 Z1947 70),Z2691⟩,⟨⟨Z622,Z3661,Z622,Z622⟩,⟨Z1481,Z4161,Z1481,Z1481⟩,(R u122 Z2160 122),Z2814⟩,⟨⟨Z894,Z3874,Z894,Z894⟩,(R Z1609 u64 64),Z2342,(R u57 Z2920 57)⟩,⟨⟨Z1045,Z3994,Z1045,Z1045⟩,(R Z1794 u107 107),Z2484,Z3198⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3446,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u122 Z1313 122),Z4102,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u71 Z1993 71),Z2721⟩,⟨⟨(R u70 Z667 70),Z3722,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1508,(R u43 (R u12 Z2233 12) 43),Z2840⟩,⟨⟨Z937,Z3908,Z937,Z937⟩,Z1632,Z2367,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u70 Z1093 70),(R Z4033 u27 27),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1839,Z2594,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3524,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1393,Z4120,Z1393,Z1393⟩,Z2034,Z2767⟩,⟨⟨(R u12 Z751 12),Z3784,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1531,(R (R Z2272 u76 76) u107 107),Z2860⟩,⟨⟨Z980,Z3932,Z980,Z980⟩,(R (R Z1687 u105 105) u113 113),(R Z2406 u15 15),(R (R Z3077 u64 64) u188 188)⟩,⟨⟨(R u7 Z1130 7),Z4050,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1874 u5 5),(R (R Z2644 u113 113) u123 123),Z3301⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3323,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1190,(R Z4072 u27 27),Z1190,Z1190⟩,(R u6 Z1918 6),Z2679⟩,⟨⟨Z580,Z3620,Z580,Z580⟩,⟨Z1451,(R Z4149 u50 50),Z1451,Z1451⟩,(R u57 Z2081 57),Z2802⟩,⟨⟨Z845,Z3832,Z845,Z845⟩,Z1573,(R (R Z2328 u105 105) u125 125),Z2896⟩,⟨⟨Z1013,Z3976,Z1013,Z1013⟩,Z1744,Z2464,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3384,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u57 Z1234 57),Z4089,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1952,Z2695⟩,⟨⟨Z633,Z3689,Z633,Z633⟩,⟨Z1487,Z4165,Z1487,Z1487⟩,(R u43 Z2172 43),Z2819⟩,⟨⟨Z898,Z3878,Z898,Z898⟩,Z1617,Z2348,(R u57 Z2924 57)⟩,⟨⟨(R Z1054 u69 69),(R Z4001 u50 50),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1799,(R u57 Z2499 57),Z3211⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3491,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R (R Z1371 u75 75) u89 89) u123 123),Z4107,(R (R (R Z1371 u75 75) u89 89) u123 123),(R (R (R Z1371 u75 75) u89 89) u123 123)⟩,(R u71 Z2000 71),Z2730⟩,⟨⟨(R u70 Z676 70),Z3739,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1512,Z2237,Z2845⟩,⟨⟨Z947,Z3916,Z947,Z947⟩,Z1637,Z2380,(R u122 Z2998 122)⟩,⟨⟨(R u70 Z1100 70),Z4037,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1848,Z2615,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z421,Z3564,Z421,Z421⟩,⟨Z1403,(R Z4133 u50 50),Z1403,Z1403⟩,Z2043,Z2780⟩,⟨⟨Z775,Z3791,Z775,Z775⟩,Z1536,Z2278,Z2869⟩,⟨⟨Z984,Z3936,Z984,Z984⟩,Z1704,Z2416,(R u122 Z3092 122)⟩,⟨⟨(R u71 Z1146 71),Z4055,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1883,Z2653,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3333,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1196,(R Z4076 u27 27),Z1196,Z1196⟩,(R u6 Z1924 6),Z2683⟩,⟨⟨Z607,Z3635,Z607,Z607⟩,⟨Z1457,Z4153,Z1457,Z1457⟩,Z2130,Z2806⟩,⟨⟨Z872,Z3839,Z872,Z872⟩,Z1579,Z2333,Z2904⟩,⟨⟨(R Z1027 u5 5),Z3983,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u43 Z1754 43),Z2470,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3390,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1272,Z4094,Z1272,Z1272⟩,(R u7 Z1968 7),Z2699⟩,⟨⟨(R u6 Z642 6),Z3708,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1492,(R u43 Z2225 43),Z2829⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3882,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1621,Z2358,(R u57 Z2928 57)⟩,⟨⟨(R u6 Z1063 6),Z4005,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1820,(R u57 Z2506 57),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3505,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1375,Z4111,Z1375,Z1375⟩,Z2005,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z714 71),Z3756,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1517,(R u12 Z2241 12),Z2850⟩,⟨⟨Z955,Z3923,Z955,Z955⟩,(R u1 Z1647 1),Z2385,(R u57 Z3010 57)⟩,⟨⟨Z1110,Z4042,Z1110,Z1110⟩,Z1852,Z2620,Z3293⟩⟩,⟨⟨⟨Z440,Z3570,Z440,Z440⟩,⟨Z1410,Z4137,Z1410,Z1410⟩,Z2051,Z2784⟩,⟨⟨(R Z790 u76 76),Z3803,(R Z790 u76 76),(R Z790 u76 76)⟩,(R (R Z1555 u15 15) u27 27),Z2297,(R Z2880 u64 64)⟩,⟨⟨Z990,Z3948,Z990,Z990⟩,Z1721,(R Z2430 u107 107),Z3096⟩,⟨⟨(R u71 Z1153 71),Z4059,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1890,Z2657,Z3310⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444671 ok2444671)
