import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2458781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15906726061) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 3457387) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187765) (lf 14967054535)) (node (node (lf 1695903) (lf 8121032793) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 12080701492) (lf 102816082649251) (lf 102816082649251)) (lf 96718788228421268288241696) (lf 9224371956933029675162)) (node (node (lf 84628054252200188107210772) (lf 3195139) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12550856883) (lf 136349643374616) (lf 12550856883) (lf 12550856883)) (lf 13893165251) (lf 17114587343)) (node (node (lf 1302559) (lf 3506485) (lf 1302559) (lf 1302559)) (node (lf 106115288719541) (lf 139651399532616) (lf 106115288719541) (lf 106115288719541)) (lf 15906611405) (lf 15235342503))) (node (node (node (lf 565253) (lf 69826438324271) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 3219847) (lf 1368103) (lf 1368103)) (lf 7084401006900703232156) (lf 66526426865737)) (node (node (lf 10134659219) (lf 17114816699) (lf 10134659219) (lf 10134659219)) (node (lf 90673421238059478307651620) (lf 15704580202) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 869299194305052832) (lf 68725987057693)) (node (node (lf 6789122479188201341064) (lf 3293453) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 99517816152213) (lf 102266661453876) (lf 99517816152213) (lf 99517816152213)) (lf 119311039013063) (lf 123710025212113)) (node (node (lf 14966579351) (lf 3473729) (lf 14966579351) (lf 14966579351)) (node (lf 106115288604825) (lf 136354475212896) (lf 106115288604825) (lf 106115288604825)) (lf 14966972615) (lf 15638241449))) (node (node (node (lf 110512261243017) (lf 17114718415) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786647049) (lf 1187845) (lf 26940786647049) (lf 26940786647049)) (lf 69823216705591) (lf 16711884953)) (node (node (lf 83418980732527781374738436) (lf 139104127525053) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243499) (lf 12483436602) (lf 4228243499) (lf 4228243499)) (lf 42336097181763) (lf 123709890928797)) (node (node (lf 102814874558611) (lf 3424537) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107859607) (lf 123157516910646) (lf 101717107859607) (lf 101717107859607)) (lf 113813212455107) (lf 15369789603)) (node (node (lf 106113677910169) (lf 3440975) (lf 106113677910169) (lf 106113677910169)) (lf 1414163272302936090) (lf 1745107) (lf 136904835670185))) (node (node (node (lf 1679517) (lf 130857454665904) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 15301640197) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866543) (lf 1558297154291458122)) (node (node (lf 7822230220957885309060) (lf 140204511576254) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416605737) (lf 16644186232) (lf 35737416605737) (lf 35737416605737)) (lf 125908377215173) (lf 69825498701855)) (node (node (lf 4093911069) (lf 3309863) (lf 4093911069) (lf 4093911069)) (node (lf 35737953558553) (lf 109964048269376) (lf 35737953558553) (lf 35737953558553)) (lf 5436448837) (lf 130307497681093)) (node (node (lf 11476967587) (lf 3318163) (lf 11476967587) (lf 11476967587)) (lf 1548349) (lf 119311307530437) (lf 9224444023324234301610)))) (node (node (node (node (lf 1597573) (lf 139104127639757) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 3162479) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665325) (lf 14967005335)) (node (node (lf 139273) (lf 16712007896) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 12885426183) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421881) (lf 1810525)) (node (node (lf 88520954929301) (lf 3260675) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824083) (lf 100066832859176) (lf 12550824083) (lf 12550824083)) (lf 1646665) (lf 70925010329681)) (node (node (lf 6375596059) (lf 3277113) (lf 6375596059) (lf 6375596059)) (node (lf 106115288719529) (lf 128657088397396) (lf 106115288719529) (lf 106115288719529)) (lf 5436465223) (lf 127558517047462))) (node (node (node (lf 1613957) (lf 16040943823) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 3441021) (lf 96218610196643) (lf 96218610196643)) (lf 9298010295745849426076) (lf 53332287234073)) (node (node (lf 10403111059) (lf 9372081034554964132026) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 16912539772) (lf 15906218155) (lf 15906218155)) (lf 4765294659) (lf 105181121517887267174711324)) (node (node (lf 7969822190145161576584) (lf 3244303) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103915996881045) (lf 119858847760436) (lf 103915996881045) (lf 103915996881045)) (lf 128107668906181) (lf 123709890961617)) (node (node (lf 35736342749209) (lf 3391811) (lf 35736342749209) (lf 35736342749209)) (node (lf 7084382990303170461848) (lf 138553766936676) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 1712209) (lf 16712016073))) (node (node (node (lf 237585) (lf 16040960177) (lf 237585) (lf 237585)) (node (lf 89464347790445215167578120) (lf 11275378728) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691405495) (lf 136903762026697)) (node (node (lf 117108257235091) (lf 1139548160517701820) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 13422960712) (lf 11879702695) (lf 11879702695)) (lf 55531042021443) (lf 139103053717661)) (node (node (lf 120407194820755) (lf 3162395) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642742935) (lf 138550679928886) (lf 105015642742935) (lf 105015642742935)) (lf 129206375243971) (lf 15772442819)) (node (node (lf 123705863938201) (lf 3375445) (lf 123705863938201) (lf 123705863938201)) (lf 138001528627387) (lf 1794259) (lf 59930564976683))) (node (node (node (lf 385041) (lf 2056371) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 16643981317) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7084410014100092207262) (lf 1558297154224209946)) (node (node (lf 87421443301523) (lf 70927023841377) (lf 87421443301523) (lf 87421443301523)) (node (lf 106114751783081) (lf 17046839422) (lf 106114751783081) (lf 106114751783081)) (lf 8412670170696942895236) (lf 140202833862875)) (node (node (lf 6241624093) (lf 3522857) (lf 6241624093) (lf 6241624093)) (node (lf 66524279136281) (lf 125357211287616) (lf 66524279136281) (lf 66524279136281)) (lf 7315497029) (lf 1062977070778040516)) (node (node (lf 12013854883) (lf 3490145) (lf 12013854883) (lf 12013854883)) (lf 68723839311931) (lf 121510599237781) (lf 68726792478821)))) (node (node (node (node (lf 1335443) (lf 15906676909) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 3375481) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021021) (lf 122060287918230)) (node (node (lf 1187977) (lf 136904768684216) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 14227767303) (lf 1417261) (lf 1417261)) (lf 106115691323553) (lf 53332555816989)) (node (node (lf 101715094462601) (lf 3514795) (lf 101715094462601) (lf 101715094462601)) (node (lf 33538661720085) (lf 119858042454056) (lf 33538661720085) (lf 33538661720085)) (lf 57730333810761) (lf 70925010214945)) (node (node (lf 10805829787) (lf 3473723) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297257) (lf 123159932829786) (lf 136901614297257) (lf 136901614297257)) (lf 100949364644900102929465414) (lf 66527500738633))) (node (node (node (lf 581639) (lf 1958063) (lf 581639) (lf 581639)) (node (lf 11745435815) (lf 3359103) (lf 11745435815) (lf 11745435815)) (lf 35738356244527) (lf 14564368585)) (node (node (lf 1220629) (lf 1711438235534458972) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 10201735192) (lf 12684992677) (lf 12684992677)) (lf 13356277955) (lf 123709890977949)) (node (node (lf 50031738724379) (lf 3195157) (lf 50031738724379) (lf 50031738724379)) (node (lf 828761849185206420) (lf 136351522422836) (lf 828761849185206420) (lf 828761849185206420)) (lf 8560262138234951729288) (lf 8302034753247350751392)) (node (node (lf 53328528777241) (lf 3162439) (lf 53328528777241) (lf 53328528777241)) (node (lf 9150449853405433495704) (lf 139653681234026) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 12396576851988690042896) (lf 15638241481))) (node (node (node (lf 9887797121271134814212) (lf 15906709713) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824421) (lf 12214902838) (lf 97318121824421) (lf 97318121824421)) (lf 106115691372719) (lf 123709622395033)) (node (node (lf 99516339658901) (lf 8523604031) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 14630920282) (lf 12819226795) (lf 12819226795)) (lf 55531042086981) (lf 9298167940976811278492)) (node (node (lf 981871590655615122) (lf 3211553) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855785096552431766) (lf 116560715481146) (lf 855785096552431766) (lf 855785096552431766)) (lf 129207314800843) (lf 57731139018789)) (node (node (lf 8264866511433774596240) (lf 3490133) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 138001528610987) (lf 14698569875) (lf 1630362445917274154))) (node (node (node (lf 9961593105864873607174) (lf 137454121795762) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 17046741118) (lf 58827831861283) (lf 58827831861283)) (lf 9371810785588483047582) (lf 122610379350171)) (node (node (lf 10671562903) (lf 70927023611969) (lf 10671562903) (lf 10671562903)) (node (lf 11879686313) (lf 102264782405656) (lf 11879686313) (lf 11879686313)) (lf 43435608825923) (lf 15101321375)) (node (node (lf 14832345243) (lf 3522861) (lf 14832345243) (lf 14832345243)) (node (lf 31339638497305) (lf 139650862661696) (lf 31339638497305) (lf 31339638497305)) (lf 13758980293) (lf 1062977070777794724)) (node (node (lf 8338730055520019054755) (lf 3424613) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860077) (lf 8117540287063797563540) (lf 68726792478765)))) (node (node (node (node (lf 1089541) (lf 139104127590573) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 3473785) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139101174472877) (lf 1777753)) (node (node (lf 1204243) (lf 16980599003) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 15033491552) (lf 7315267629) (lf 7315267629)) (lf 106115288670369) (lf 53332555767885)) (node (node (lf 119309428007061) (lf 3178765) (lf 119309428007061) (lf 119309428007061)) (node (lf 1387141674136010772) (lf 136350717116456) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 99135754527527676485861384) (lf 106390194929471084095471648)) (node (node (lf 10671579287) (lf 3350935) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184565) (lf 138553095848026) (lf 136902151184565) (lf 136902151184565)) (lf 16040730831) (lf 1621361843598065704))) (node (node (node (lf 1630343) (lf 16040943823) (lf 1630343) (lf 1630343)) (node (lf 12282355879) (lf 3539327) (lf 12282355879) (lf 12282355879)) (lf 35738356211743) (lf 16711950553)) (node (node (lf 29139004497941) (lf 1711436585126035516) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 12080783412) (lf 1433647) (lf 1433647)) (lf 13624729795) (lf 139103053766861)) (node (node (lf 10404368998033204142098) (lf 3211543) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835849238) (lf 105565330604086) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 58829979623499) (lf 1013430876934635680)) (node (node (lf 87046200935750735069642768) (lf 3539273) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 34638576050203) (lf 14027432137) (lf 128108474212521))) (node (node (node (lf 1286277) (lf 130857723298000) (lf 1286277) (lf 1286277)) (node (lf 128104984289447) (lf 14228168788) (lf 128104984289447) (lf 128104984289447)) (lf 140200686117023) (lf 1794139)) (node (node (lf 6641530511650192507012) (lf 140204578693311) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 15302008932) (lf 16040583343) (lf 16040583343)) (lf 125907840311491) (lf 53332690034767)) (node (node (lf 2214830107) (lf 3424547) (lf 2214830107) (lf 2214830107)) (node (lf 31339772813353) (lf 128655343566906) (lf 31339772813353) (lf 31339772813353)) (lf 1053962173398221003) (lf 1603338648727093284)) (node (node (lf 1335331) (lf 3440987) (lf 1335331) (lf 1335331)) (lf 9224227824150620029082) (lf 1531274456747122708) (lf 131407411962059))) (node (node (node (lf 1302663) (lf 2039929) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 10201653272) (lf 129204361732267) (lf 129204361732267)) (lf 70922862567457) (lf 122610245066955)) (node (node (lf 12282159251) (lf 70926620958785) (lf 12282159251) (lf 12282159251)) (node (lf 12282405043) (lf 119856968712216) (lf 12282405043) (lf 12282405043)) (lf 13490512067) (lf 17114587355)) (node (node (lf 12684861589) (lf 3375413) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023593) (lf 125357748158536) (lf 66524816023593) (lf 66524816023593)) (lf 14832771277) (lf 16040927399)) (node (node (lf 55528894275619) (lf 3228009) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311917) (lf 990910679573102740) (lf 13429788191944442740780))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139104127639781) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 3506539) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187757) (lf 14967054487)) (node (node (lf 1695919) (lf 8120901689) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 12214255623) (lf 129204361715875) (lf 129204361715875)) (lf 96718788228421268288176160) (lf 9224371956933029609626)) (node (node (lf 84628054252196339615170568) (lf 3219847) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12282388643) (lf 138548666662936) (lf 12282388643) (lf 12282388643)) (lf 13893165251) (lf 17114587295)) (node (node (lf 2214846491) (lf 3522869) (lf 2214846491) (lf 2214846491)) (node (lf 101717107974313) (lf 119860995244116) (lf 101717107974313) (lf 101717107974313)) (lf 8707854109071898132676) (lf 16040648871))) (node (node (node (lf 1122437) (lf 1648378493627121710) (lf 1122437) (lf 1122437)) (node (lf 25841275035683) (lf 3375485) (lf 25841275035683) (lf 25841275035683)) (lf 9298023808194401697964) (lf 48933972287513)) (node (node (lf 10403094675) (lf 16846250203) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 16643981319) (lf 11879686315) (lf 11879686315)) (lf 869299194036617376) (lf 68725718556749)) (node (node (lf 7969714099905612644488) (lf 3326221) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916265447589) (lf 105565196386356) (lf 103916265447589) (lf 103916265447589)) (lf 114912455614601) (lf 123710025212065)) (node (node (lf 14966841503) (lf 3506497) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184553) (lf 138553498501216) (lf 136902151184553) (lf 136902151184553)) (lf 16040714439) (lf 2040041))) (node (node (node (lf 6198790635083801870468) (lf 17114718383) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128457) (lf 1089553) (lf 57727649128457) (lf 57727649128457)) (lf 69823216705583) (lf 123709622493385)) (node (node (lf 83418980840616371454885892) (lf 139105000063196) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468971) (lf 12885426193) (lf 7449468971) (lf 7449468971)) (lf 46734143692867) (lf 139103322218701)) (node (node (lf 120407060603027) (lf 3473689) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642841255) (lf 125356540198966) (lf 105015642841255) (lf 105015642841255)) (lf 120410416455883) (lf 1925347)) (node (node (lf 123705863954585) (lf 3211601) (lf 123705863954585) (lf 123705863954585)) (lf 1414164371814563866) (lf 14698586323) (lf 1925227))) (node (node (node (lf 1679533) (lf 129757943038128) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 15301910628) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866527) (lf 1558297154291458074)) (node (node (lf 1237015) (lf 140203706269886) (lf 1237015) (lf 1237015)) (node (lf 11215841098488869093392) (lf 16912449553) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 125908377247941) (lf 69825364451407)) (node (node (lf 6241394717) (lf 3408169) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023607) (lf 116561118134336) (lf 66524816023607) (lf 66524816023607)) (lf 6241787981) (lf 125909316706469)) (node (node (lf 12013838499) (lf 3375457) (lf 12013838499) (lf 12013838499)) (lf 35738222026805) (lf 121510330785989) (lf 9224435015574619766954)))) (node (node (node (node (lf 1204359) (lf 139104127639725) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 3285391) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665309) (lf 14161600663)) (node (node (lf 270353) (lf 16712007864) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 12886007872) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421857) (lf 53332555817045)) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (node (lf 6863008549520194945170) (lf 102265856147496) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 57729796874311) (lf 70925010329633)) (node (node (lf 4228112407) (lf 3359035) (lf 4228112407) (lf 4228112407)) (node (lf 106115288719513) (lf 136353669906516) (lf 106115288719513) (lf 106115288719513)) (lf 6376005711) (lf 130857454583974))) (node (node (node (lf 73735) (lf 16040943791) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 3473789) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808193998979228) (lf 66526963769369)) (node (node (lf 12013723795) (lf 2072701) (lf 12013723795) (lf 12013723795)) (node (lf 11879686309) (lf 17046683655) (lf 11879686309) (lf 11879686309)) (lf 5033730115) (lf 123709890978005)) (node (node (lf 7969822190145161560200) (lf 3260687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 6936804533563976614036) (lf 123157382692916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8560262142083443769540) (lf 123709890896033)) (node (node (lf 53328528793625) (lf 3424579) (lf 53328528793625) (lf 53328528793625)) (node (lf 9150449853405433594024) (lf 139653278580836) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 53331750412365) (lf 16712016041))) (node (node (node (lf 368657) (lf 16040927441) (lf 368657) (lf 368657)) (node (lf 89464347826474012186542088) (lf 12080021509) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691405487) (lf 119311307448473)) (node (node (lf 99516339626131) (lf 139104060407996) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 14227767313) (lf 12819243183) (lf 12819243183)) (lf 46734412161093) (lf 9298167940976811344076)) (node (node (lf 120409073901723) (lf 3244315) (lf 120409073901723) (lf 120409073901723)) (node (lf 855785096552530086) (lf 139650191573046) (lf 855785096552530086) (lf 855785096552530086)) (lf 129207314784459) (lf 15772442787)) (node (node (lf 123708011454621) (lf 3391829) (lf 123708011454621) (lf 123708011454621)) (lf 103916399648939) (lf 1728707) (lf 61030076604459))) (node (node (node (lf 647185) (lf 1859795) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 16644087928) (lf 1400875) (lf 1400875)) (lf 9371810785588751548590) (lf 122610379350227)) (node (node (lf 100615582834835) (lf 70927023841345) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702697) (lf 92369177608216) (lf 11879702697) (lf 11879702697)) (lf 8412670172895966150788) (lf 123710025195679)) (node (node (lf 10805813403) (lf 3195179) (lf 10805813403) (lf 10805813403)) (node (lf 35737953542185) (lf 128655746220096) (lf 35737953542185) (lf 35737953542185)) (lf 7315628109) (lf 1062977070778040484)) (node (node (lf 15235080355) (lf 3514795) (lf 15235080355) (lf 15235080355)) (lf 33539064504365) (lf 119311307415701) (lf 59930565189709)))) (node (node (node (node (lf 1597587) (lf 16980484301) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 3408249) (lf 125906229469349) (lf 125906229469349)) (lf 106115557138605) (lf 118761350283414)) (node (node (lf 1319057) (lf 136904768684216) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 14228185172) (lf 3288703019) (lf 3288703019)) (lf 106115557171377) (lf 51133398294605)) (node (node (lf 119309428007063) (lf 3547567) (lf 119309428007063) (lf 119309428007063)) (node (lf 1387141674337476644) (lf 123156577386536) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 57729796874249) (lf 106390194929471084095537232)) (node (node (lf 10805829783) (lf 3506491) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297241) (lf 125358956118106) (lf 136901614297241) (lf 136901614297241)) (lf 14027448523) (lf 66527500738601))) (node (node (node (lf 1122439) (lf 17114718415) (lf 1122439) (lf 1122439)) (node (lf 12282306727) (lf 3383707) (lf 12282306727) (lf 12282306727)) (lf 35738356244511) (lf 16711885013)) (node (node (lf 29138736029715) (lf 1711438235534458940) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 11274616849) (lf 15906218149) (lf 15906218149)) (lf 13624713411) (lf 121510733455565)) (node (node (lf 50031738740763) (lf 3227925) (lf 50031738740763) (lf 50031738740763)) (node (lf 846776247694688404) (lf 138550545711156) (lf 846776247694688404) (lf 846776247694688404)) (lf 8560262142083443769480) (lf 1013431976714764448)) (node (node (lf 53330676293661) (lf 3408201) (lf 53330676293661) (lf 53330676293661)) (node (lf 9150449853405299277976) (lf 138555109113976) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 12396644407632502292496) (lf 15638241449))) (node (node (node (lf 1286289) (lf 15906709681) (lf 1286289) (lf 1286289)) (node (lf 101716168335525) (lf 12483338298) (lf 101716168335525) (lf 101716168335525)) (lf 106115691372703) (lf 136904298930329)) (node (node (lf 117108525703317) (lf 14093889002892771967038) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 15033171985) (lf 16040452267) (lf 16040452267)) (lf 117111478853827) (lf 9298154428528259072156)) (node (node (lf 981886983952629915) (lf 3277089) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 855784546461073558) (lf 119859250413626) (lf 855784546461073558) (lf 855784546461073558)) (lf 129207314768067) (lf 59930162274341)) (node (node (lf 8265006124671624773776) (lf 3539285) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 138001528610971) (lf 1744981) (lf 1630363545428901930))) (node (node (node (lf 1302673) (lf 1040505) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 1187847) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371806279240076607646) (lf 121510733439179)) (node (node (lf 12282175639) (lf 70926889590881) (lf 12282175639) (lf 12282175639)) (node (lf 12953460909) (lf 105563317338136) (lf 12953460909) (lf 12953460909)) (lf 1468216364241534982) (lf 140202833862863)) (node (node (lf 10805813397) (lf 3178801) (lf 10805813397) (lf 10805813397)) (node (lf 66524279119913) (lf 116561655005256) (lf 66524279119913) (lf 66524279119913)) (lf 14832738507) (lf 15638225095)) (node (node (lf 1351717) (lf 3457381) (lf 1351717) (lf 1351717)) (lf 35738221977645) (lf 990910679573217428) (lf 68726792429645)))) (node (node (node (node (lf 73733) (lf 9298226494919463764140) (lf 73733) (lf 73733)) (node (lf 8412526037914533249156) (lf 3506553) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139101174472861) (lf 53332287332425)) (node (node (lf 1543675923) (lf 16980598971) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 15301640199) (lf 4094009381) (lf 4094009381)) (lf 7121298999747529801888) (lf 68725987057749)) (node (node (lf 119307817394313) (lf 3195149) (lf 119307817394313) (lf 119307817394313)) (node (lf 11363464596172608667668) (lf 138549740404776) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 114912455614661) (lf 106390194929471083827036192)) (node (node (lf 12819095707) (lf 3375425) (lf 12819095707) (lf 12819095707)) (node (lf 101716973658265) (lf 139652607492186) (lf 101716973658265) (lf 101716973658265)) (lf 13893198023) (lf 1908965))) (node (node (node (lf 1122313) (lf 16040943791) (lf 1122313) (lf 1122313)) (node (lf 6715398561535624495238) (lf 3309953) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823350956087) (lf 15101272217)) (node (node (lf 46731190542357) (lf 14020102025498287898684) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 12214255633) (lf 3288719403) (lf 3288719403)) (lf 15235342531) (lf 139103053766813)) (node (node (lf 87421711769747) (lf 3227927) (lf 87421711769747) (lf 87421711769747)) (node (lf 101717107957927) (lf 109963377180726) (lf 101717107957927) (lf 101717107957927)) (lf 58829979639883) (lf 1876195)) (node (node (lf 87046201075363972919820304) (lf 3162443) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1414164371881812010) (lf 15101206733) (lf 16712016073))) (node (node (node (lf 1417349) (lf 130857723297968) (lf 1417349) (lf 1417349)) (node (lf 101716168335497) (lf 14630469637) (lf 101716168335497) (lf 101716168335497)) (lf 105015911309487) (lf 52233044189211)) (node (node (lf 7822122132367603810436) (lf 140203773386943) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8781505959783715651750) (lf 15704342545) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125908377182403) (lf 69825498701915)) (node (node (lf 1946378261) (lf 3162407) (lf 1946378261) (lf 1946378261)) (node (lf 31339772813337) (lf 136351925076026) (lf 31339772813337) (lf 31339772813337)) (lf 1053962173263995074) (lf 1603340847750348836)) (node (node (lf 2617548835) (lf 3490139) (lf 2617548835) (lf 2617548835)) (lf 9224227824150619963546) (lf 1531272257522401300) (lf 9224444023324234498250))) (node (node (node (lf 1433735) (lf 8658034793) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 11274616839) (lf 102815948431523) (lf 102815948431523)) (lf 70922862469153) (lf 138003676356763)) (node (node (lf 12282224791) (lf 14167680482238421270592) (lf 12282224791) (lf 12282224791)) (node (lf 12550840499) (lf 123155503644696) (lf 12550840499) (lf 12550840499)) (lf 13893181639) (lf 14967070879)) (node (node (lf 14832345237) (lf 3391797) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023577) (lf 128656283091016) (lf 66524816023577) (lf 66524816023577)) (lf 15906513101) (lf 15637995687)) (node (node (lf 29140078370853) (lf 3359083) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311901) (lf 14967054547) (lf 15906726117))))) (node (node (node (node (node (lf 1204357) (lf 130307900350669) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 3309933) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187741) (lf 14564253847)) (node (node (lf 927837191354318982) (lf 13872528070709319761976) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 12214919222) (lf 129205167055019) (lf 129205167055019)) (lf 96718788228421268019740704) (lf 9224362949183415074970)) (node (node (lf 84628054252200188107210760) (lf 3227907) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12282388627) (lf 139648178307096) (lf 12282388627) (lf 12282388627)) (lf 1630403) (lf 9371954918371161129118)) (node (node (lf 2214846487) (lf 3424567) (lf 2214846487) (lf 2214846487)) (node (lf 101717107974297) (lf 123159530176596) (lf 101717107974297) (lf 101717107974297)) (lf 1695823) (lf 130857454813382))) (node (node (node (lf 1220741) (lf 1958123) (lf 1220741) (lf 1220741)) (node (lf 10846928735012546469894) (lf 3391869) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 9298023808194401697948) (lf 66526426865689)) (node (node (lf 12013707411) (lf 16846250171) (lf 12013707411) (lf 12013707411)) (node (lf 11611234469) (lf 16644104312) (lf 11611234469) (lf 11611234469)) (lf 869298094524989600) (lf 68725718556701)) (node (node (lf 7969822190145161576596) (lf 3162383) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447573) (lf 109963242962996) (lf 103916265447573) (lf 103916265447573)) (lf 119311039013061) (lf 123710025179345)) (node (node (lf 8191210140627843104918) (lf 3522881) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184537) (lf 139653010145376) (lf 136902151184537) (lf 136902151184537)) (lf 16040845519) (lf 1908937))) (node (node (node (lf 7379382255801213173892) (lf 16040960233) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89462576903014139050622984) (lf 1187973) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823216705567) (lf 136904298930389)) (node (node (lf 86321931657363) (lf 139105000063164) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 12886089792) (lf 4228243495) (lf 4228243495)) (lf 55530236715075) (lf 139103322218653)) (node (node (lf 120409073885339) (lf 3490073) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642841239) (lf 128655075131446) (lf 105015642841239) (lf 105015642841239)) (lf 129206509478091) (lf 1859779)) (node (node (lf 123708011454623) (lf 3244369) (lf 123708011454623) (lf 123708011454623)) (lf 105016045559979) (lf 14295916739) (lf 61030211084363))) (node (node (node (lf 918828892453732484) (lf 2056419) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 15704342533) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833775) (lf 12765570287955624935450)) (node (node (lf 30238247673875) (lf 1148555359906676926) (lf 30238247673875) (lf 30238247673875)) (node (lf 11215908654132681342992) (lf 16912621692) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 7822338331541218279556) (lf 15101321435)) (node (node (lf 4093878293) (lf 3424553) (lf 4093878293) (lf 4093878293)) (node (lf 31339772715033) (lf 119859653066816) (lf 31339772715033) (lf 31339772715033)) (lf 7315529805) (lf 128108474179749)) (node (node (lf 15235063971) (lf 3408225) (lf 15235063971) (lf 15235063971)) (lf 35738222026797) (lf 121510330785941) (lf 9224444022773874507946)))) (node (node (node (node (lf 1335431) (lf 16980484325) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 3482023) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021045) (lf 14966907031)) (node (node (lf 401425) (lf 16711876792) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 13422362631) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691389105) (lf 53332555817037)) (node (node (lf 101715631349911) (lf 3449251) (lf 101715631349911) (lf 101715631349911)) (node (lf 1482805) (lf 105564391079976) (lf 1482805) (lf 1482805)) (lf 57730333745223) (lf 70925010313297)) (node (node (lf 6375596055) (lf 3391803) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184567) (lf 138552693194836) (lf 136902151184567) (lf 136902151184567)) (lf 7449731147) (lf 130857051930790))) (node (node (node (lf 188423) (lf 2089199) (lf 188423) (lf 188423)) (node (lf 11342766243) (lf 3506557) (lf 11342766243) (lf 11342766243)) (lf 1564735) (lf 66526426767385)) (node (node (lf 12013756563) (lf 70926889492541) (lf 12013756563) (lf 12013756563)) (node (lf 12685025453) (lf 17046757502) (lf 12685025453) (lf 12685025453)) (lf 5033746499) (lf 123709890977997)) (node (node (lf 1269787) (lf 3293455) (lf 1269787) (lf 1269787)) (node (lf 846777897163571364) (lf 125356405981236) (lf 846777897163571364) (lf 846777897163571364)) (lf 7969930299079227113608) (lf 123709622460577)) (node (node (lf 53330676293663) (lf 3457347) (lf 53330676293663) (lf 53330676293663)) (node (lf 9150449853405433594008) (lf 136355146301546) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 53331750412361) (lf 15638012073))) (node (node (node (lf 630801) (lf 16040927409) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582280) (lf 12080685108) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691405471) (lf 136903762026649)) (node (node (lf 117108525670547) (lf 2089087) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 14228267092) (lf 16040468655) (lf 16040468655)) (lf 55530505183301) (lf 8265136760400524181660)) (node (node (lf 120409073868947) (lf 3277083) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552530070) (lf 105565599039546) (lf 855785096552530070) (lf 855785096552530070)) (lf 120410416439491) (lf 1876069)) (node (node (lf 123708011454617) (lf 3424597) (lf 123708011454617) (lf 123708011454617)) (lf 105015911276699) (lf 1728659) (lf 1630363545496281162))) (node (node (node (lf 385055) (lf 1859763) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 16912523388) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588751548574) (lf 122610379350219)) (node (node (lf 10268893331) (lf 70927023808609) (lf 10268893331) (lf 10268893331)) (node (lf 12953460911) (lf 98966247473176) (lf 12953460911) (lf 12953460911)) (lf 8412670172896167501956) (lf 15101321423)) (node (node (lf 10537361557) (lf 3309867) (lf 10537361557) (lf 10537361557)) (node (lf 35737953542169) (lf 136352327729216) (lf 35737953542169) (lf 35737953542169)) (lf 100344827939109294114947140) (lf 1044961022799544484)) (node (node (lf 12013887651) (lf 3375461) (lf 12013887651) (lf 12013887651)) (lf 33539064504349) (lf 121510330671253) (lf 59930565189677)))) (node (node (node (node (lf 1597603) (lf 16980484269) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 3424633) (lf 125906229502117) (lf 125906229502117)) (lf 106115557138589) (lf 122060287819926)) (node (node (lf 1450129) (lf 17114833147) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 14630838362) (lf 7315234859) (lf 7315234859)) (lf 106115557171361) (lf 68725718605909)) (node (node (lf 101715631349909) (lf 3383707) (lf 101715631349909) (lf 101715631349909)) (node (lf 1387141674337476628) (lf 125355600674856) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 99135754527523827993837576) (lf 106389051217826615441096736)) (node (node (lf 12819112095) (lf 3522875) (lf 12819112095) (lf 12819112095)) (node (lf 106115288703145) (lf 128657491050586) (lf 106115288703145) (lf 106115288703145)) (lf 14027448519) (lf 57731139051561))) (node (node (node (lf 1237127) (lf 17114718383) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 3408255) (lf 11745419427) (lf 11745419427)) (lf 69823350956091) (lf 14564368537)) (node (node (lf 46730922074131) (lf 1711438235534327868) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 11275477032) (lf 15906349229) (lf 15906349229)) (lf 14161584323) (lf 139103053766869)) (node (node (lf 50031738707987) (lf 3277077) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 139650057355316) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262142083443753096) (lf 1013431976714698912)) (node (node (lf 53330676293657) (lf 3457353) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531963) (lf 139654620758136) (lf 1531963) (lf 1531963)) (lf 14027448521) (lf 136904835899593))) (node (node (node (lf 1417361) (lf 15906513073) (lf 1417361) (lf 1417361)) (node (lf 92919941079177) (lf 12885991488) (lf 92919941079177) (lf 92919941079177)) (lf 140200686117047) (lf 136903761928345)) (node (node (lf 117110136316053) (lf 140204578824415) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226791) (lf 15033573472) (lf 12819226791) (lf 12819226791)) (lf 125907571876035) (lf 9298167940976408625308)) (node (node (lf 981886983818403986) (lf 3293473) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515577) (lf 123157785346106) (lf 1515577) (lf 1515577)) (lf 981897982156300482) (lf 1603340847951945796)) (node (node (lf 8265006124671624741008) (lf 3359067) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7010609527555859234970) (lf 51132995510293) (lf 131407546245323))) (node (node (node (lf 1433745) (lf 991287) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 1187975) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1581121) (lf 121510733373595)) (node (node (lf 100615985488019) (lf 70926889590849) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953460905) (lf 109961363914776) (lf 12953460905) (lf 12953460905)) (lf 113812943986883) (lf 140202833862815)) (node (node (lf 12684894365) (lf 3211569) (lf 12684894365) (lf 12684894365)) (node (lf 66524279119897) (lf 119860189937736) (lf 66524279119897) (lf 66524279119897)) (lf 15906480331) (lf 15638225063)) (node (node (lf 29139809902627) (lf 3506533) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977629) (lf 972894631594852500) (lf 68726792429613)))) (node (node (node (node (lf 172037) (lf 1957999) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 3539321) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100905971885) (lf 66526963769429)) (node (node (lf 1812111379) (lf 17114816747) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 15301927012) (lf 7315234853) (lf 7315234853)) (lf 869299194305118384) (lf 53332555767837)) (node (node (lf 119309428072601) (lf 3244301) (lf 119309428072601) (lf 119309428072601)) (node (lf 103916265447603) (lf 139649252048936) (lf 103916265447603) (lf 103916265447603)) (lf 119310502125765) (lf 106390194929469984315408416)) (node (node (lf 14966579355) (lf 3408193) (lf 14966579355) (lf 14966579355)) (node (lf 136901614280873) (lf 125359358771296) (lf 136901614280873) (lf 136901614280873)) (lf 14966972619) (lf 16712016101))) (node (node (node (lf 40134926082057) (lf 140203773485263) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 1089543) (lf 1384489) (lf 1384489)) (lf 69823350956079) (lf 16711885001)) (node (node (lf 46732801155093) (lf 139105067180221) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 12215001142) (lf 3288719399) (lf 3288719399)) (lf 8338874188302428700867) (lf 123709890928845)) (node (node (lf 102815008792731) (lf 3375385) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091751) (lf 116560447045686) (lf 105015777091751) (lf 105015777091751)) (lf 58829979607107) (lf 15772459235)) (node (node (lf 88521357631641) (lf 3457357) (lf 88521357631641) (lf 88521357631641)) (lf 1414164371881811994) (lf 15101206729) (lf 16712016041))) (node (node (node (lf 1679493) (lf 1071986469257216176) (lf 1679493) (lf 1679493)) (node (lf 101716705222821) (lf 14630821978) (lf 101716705222821) (lf 101716705222821)) (lf 105015911309471) (lf 51133398212635)) (node (node (lf 7822230218758660702340) (lf 140204511707358) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1450033) (lf 15704662122) (lf 1450033) (lf 1450033)) (lf 117111747322053) (lf 53332690034719)) (node (node (lf 4093878299) (lf 3211559) (lf 4093878299) (lf 4093878299)) (node (lf 66524279136309) (lf 138550948364346) (lf 66524279136309) (lf 66524279136309)) (lf 1679437) (lf 13134568226422339960868)) (node (node (lf 1306066984232058915) (lf 3539291) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 9224218816401005428890) (lf 1531274456545656852) (lf 9224444023324234498218))) (node (node (node (lf 1695879) (lf 8658034777) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 11275395112) (lf 129204227498147) (lf 129204227498147)) (lf 96716463925156082222497824) (lf 9224371956933029675210)) (node (node (lf 6715326495144419672198) (lf 3162371) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170915) (lf 125354526933016) (lf 12148170915) (lf 12148170915)) (lf 13893181639) (lf 140202699612367)) (node (node (lf 14832607389) (lf 3424565) (lf 14832607389) (lf 14832607389)) (node (lf 66524279021593) (lf 136352864600136) (lf 66524279021593) (lf 66524279021593)) (lf 14832738501) (lf 16040878279)) (node (node (lf 55528357437477) (lf 3391851) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810925) (lf 14564352199) (lf 16980484331))))) (node (node (node (node (node (lf 1335429) (lf 130307900350637) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 3342701) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472891) (lf 14967005383)) (node (node (lf 1187857) (lf 136904835801273) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 12483354682) (lf 129205167022243) (lf 129205167022243)) (lf 96718788228420168508112928) (lf 9224371956382669815962)) (node (node (lf 84628054252200188107194376) (lf 3252619) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12550824099) (lf 98967321215016) (lf 12550824099) (lf 12550824099)) (lf 1695943) (lf 1843297)) (node (node (lf 2080595991) (lf 3211577) (lf 2080595991) (lf 2080595991)) (node (lf 136901614297269) (lf 125358553464916) (lf 136901614297269) (lf 136901614297269)) (lf 5436465227) (lf 130857454813350))) (node (node (node (lf 1351813) (lf 17114718443) (lf 1351813) (lf 1351813)) (node (lf 10846928735012479320070) (lf 3416479) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 9298023808194401632412) (lf 66526963769417)) (node (node (lf 14161191059) (lf 16846119099) (lf 14161191059) (lf 14161191059)) (node (lf 12684992683) (lf 16912449543) (lf 12684992683) (lf 12684992683)) (lf 1597507) (lf 105180088500219139439820828)) (node (node (lf 7969822186296669536392) (lf 3211535) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101716973625493) (lf 116560312827956) (lf 101716973625493) (lf 101716973625493)) (lf 128107132035269) (lf 123710025113761)) (node (node (lf 1318945) (lf 3547567) (lf 1318945) (lf 1318945)) (node (lf 136901614182553) (lf 136354743648356) (lf 136901614182553) (lf 136901614182553)) (lf 8781650092566125297862) (lf 1908905))) (node (node (node (lf 7379454313395251101828) (lf 16040960209) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678582308) (lf 10201636888) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 96114251522628260181950494) (lf 123709622493337)) (node (node (lf 99516071190675) (lf 139104999932092) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 13422362641) (lf 11879702699) (lf 11879702699)) (lf 55530505150531) (lf 139103053717709)) (node (node (lf 102815008776339) (lf 3522841) (lf 102815008776339) (lf 102815008776339)) (node (lf 100617327796375) (lf 136351656640566) (lf 100617327796375) (lf 100617327796375)) (lf 120410282221763) (lf 1859747)) (node (node (lf 106113677893785) (lf 3342673) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559963) (lf 14295916691) (lf 61030211084331))) (node (node (node (lf 253969) (lf 2056403) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 15704563818) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833759) (lf 1558296054712582170)) (node (node (lf 10256632915856606773254) (lf 70927023841401) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11879702701) (lf 17046683665) (lf 11879702701) (lf 11879702701)) (lf 8412634141899923931268) (lf 123710025195727)) (node (node (lf 6241361941) (lf 3457321) (lf 6241361941) (lf 6241361941)) (node (lf 66524279136297) (lf 123158187999296) (lf 66524279136297) (lf 66524279136297)) (lf 6241755205) (lf 130307497435301)) (node (node (lf 11476983971) (lf 3440993) (lf 11476983971) (lf 11476983971)) (lf 35738222026781) (lf 121510599237829) (lf 1941613)))) (node (node (node (node (lf 1597575) (lf 15906676941) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 3252619) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021037) (lf 122060287918278)) (node (node (lf 663569) (lf 136904768684216) (lf 663569) (lf 663569)) (node (lf 1053944579064422562) (lf 13422878792) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691389089) (lf 68725987057755)) (node (node (lf 119307817394327) (lf 3482023) (lf 119307817394327) (lf 119307817394327)) (node (lf 31339638464533) (lf 116559507521576) (lf 31339638464533) (lf 31339638464533)) (lf 44535120437257) (lf 53332555735073)) (node (node (lf 6375858207) (lf 3440955) (lf 6375858207) (lf 6375858207)) (node (lf 101717107875993) (lf 139652204838996) (lf 101717107875993) (lf 101717107875993)) (lf 7449731143) (lf 1908841))) (node (node (node (lf 319495) (lf 1958095) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 3539325) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244535) (lf 15101272277)) (node (node (lf 7748434236364146507923) (lf 68726792364093) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906250925) (lf 10200743953) (lf 15906250925) (lf 15906250925)) (lf 1450199766641705027) (lf 139103322218715)) (node (node (lf 32437539397651) (lf 3178773) (lf 32437539397651) (lf 32437539397651)) (node (lf 846777897163571348) (lf 128654940913716) (lf 846777897163571348) (lf 846777897163571348)) (lf 8560226109437932765320) (lf 1013431976714764496)) (node (node (lf 35736342732825) (lf 3490115) (lf 35736342732825) (lf 35736342732825)) (node (lf 9150418326558640242840) (lf 138554169589866) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 53331750395977) (lf 16712016101))) (node (node (node (lf 630813) (lf 16040730801) (lf 630813) (lf 630813)) (node (lf 89464347826477860678565896) (lf 12214255621) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200686117051) (lf 136904298930377)) (node (node (lf 117110136283283) (lf 8523735103) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 14630469649) (lf 11745452199) (lf 11745452199)) (lf 55531042054213) (lf 9298167940976811344028)) (node (node (lf 837756402579759250) (lf 3178785) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 828762948696850582) (lf 109963645616186) (lf 828762948696850582) (lf 828762948696850582)) (lf 129206509461699) (lf 59930430971973)) (node (node (lf 7084274890716363292816) (lf 3473749) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911211163) (lf 14698569923) (lf 1630363545496281130))) (node (node (node (lf 647199) (lf 1728691) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 17046683653) (lf 58827831894059) (lf 58827831894059)) (lf 9371810785588751483038) (lf 138003676373211)) (node (node (lf 100615985504407) (lf 70927023808577) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751766697) (lf 100065759117336) (lf 106114751766697) (lf 106114751766697)) (lf 1630279) (lf 17114603743)) (node (node (lf 12684861595) (lf 3457325) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023605) (lf 138551351017536) (lf 66524816023605) (lf 66524816023605)) (lf 14027432139) (lf 1062975421309026468)) (node (node (lf 15235113123) (lf 3391845) (lf 15235113123) (lf 15235113123)) (lf 68723570860085) (lf 990910679573217476) (lf 68726792478797)))) (node (node (node (node (lf 873787397950718084) (lf 139104127590605) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 3449251) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472885) (lf 122059885166742)) (node (node (lf 1712273) (lf 16980599019) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 15033171975) (lf 3288703013) (lf 3288703013)) (lf 106115557105825) (lf 51133398294557)) (node (node (lf 101715094446217) (lf 3211529) (lf 101715094446217) (lf 101715094446217)) (node (lf 1387139475112755220) (lf 128654135607336) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 99135754527527676485877768) (lf 106390194929471084095537184)) (node (node (lf 14966595743) (lf 3244351) (lf 14966595743) (lf 14966595743)) (node (lf 106115288703129) (lf 136354072559706) (lf 106115288703129) (lf 106115288703129)) (lf 14966989007) (lf 66527500509225))) (node (node (node (lf 1368199) (lf 17114718443) (lf 1368199) (lf 1368199)) (node (lf 12282290339) (lf 3441023) (lf 12282290339) (lf 12282290339)) (lf 35738356211759) (lf 15101272265)) (node (node (lf 46732801122323) (lf 14020102025498287898684) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 12080021521) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15235326147) (lf 121510733455517)) (node (node (lf 10404224882845128286226) (lf 3162391) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (lf 1663051) (lf 1013431976446263456)) (node (node (lf 87045020344130017658339344) (lf 3490121) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 34638710399019) (lf 139654889193596) (lf 34638710399019) (lf 34638710399019)) (lf 15101206735) (lf 136904835899561))) (node (node (node (lf 1679505) (lf 15638077617) (lf 1679505) (lf 1679505)) (node (lf 101716705222823) (lf 13422862408) (lf 101716705222823) (lf 101716705222823)) (lf 140200686117039) (lf 9150593986187708924056)) (node (node (lf 117110136348821) (lf 140204578824383) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 15301640209) (lf 16040452263) (lf 16040452263)) (lf 117111747289283) (lf 1826911)) (node (node (lf 1286173) (lf 3391779) (lf 1286173) (lf 1286173)) (node (lf 35737953558581) (lf 125356808634426) (lf 35737953558581) (lf 35737953558581)) (lf 1053955576194228418) (lf 1603340847951945764)) (node (node (lf 8265006124671490523280) (lf 3391835) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9224227824150620029098) (lf 1531274456747122756) (lf 138004616011947))) (node (node (node (lf 1695889) (lf 1040439) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 10200743943) (lf 102816082665643) (lf 102816082665643)) (lf 35738221944865) (lf 138003542139035)) (node (node (lf 10671546515) (lf 70926889394241) (lf 10671546515) (lf 10671546515)) (node (lf 7084346957107568115856) (lf 116558433779736) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13490512067) (lf 14967070927)) (node (node (lf 14832378013) (lf 3309873) (lf 14832378013) (lf 14832378013)) (node (lf 35737953443865) (lf 123158724870216) (lf 35737953443865) (lf 35737953443865)) (lf 14027432133) (lf 16040927431)) (node (node (lf 55528088969251) (lf 3539301) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311925) (lf 990909030104334484) (lf 13429720636300764741676)))) (node (node (node (node (lf 303109) (lf 69826438324303) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 3187075) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100905971869) (lf 53332287332377)) (node (node (lf 1812127763) (lf 17114816731) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 15704342535) (lf 7315365933) (lf 7315365933)) (lf 869299194305118368) (lf 68725987057741)) (node (node (lf 119309428007049) (lf 3260685) (lf 119309428007049) (lf 119309428007049)) (node (lf 103915996995749) (lf 100067638165556) (lf 103915996995749) (lf 103915996995749)) (lf 128106595147973) (lf 123710025212121)) (node (node (lf 12819095703) (lf 3440961) (lf 12819095703) (lf 12819095703)) (node (lf 136901614280857) (lf 128657893703776) (lf 136901614280857) (lf 136901614280857)) (lf 16040714443) (lf 15638241481))) (node (node (node (lf 79791760605864921497911300) (lf 140203773485231) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 1106053) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956063) (lf 14564270233)) (node (node (lf 46732801187861) (lf 139105067049149) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 12482723857) (lf 4228259887) (lf 4228259887)) (lf 1613893) (lf 139103322218709)) (node (node (lf 120407194837147) (lf 3408153) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091735) (lf 119858981978166) (lf 105015777091735) (lf 105015777091735)) (lf 12175328513094859710530) (lf 15369789635)) (node (node (lf 123705863954589) (lf 3490125) (lf 123705863954589) (lf 123705863954589)) (lf 11584834534455803985946) (lf 8265082710607389065360) (lf 15638012073))) (node (node (node (lf 1417373) (lf 130857723101360) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 15033475168) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866551) (lf 52232909840411)) (node (node (lf 7822230220957683957892) (lf 140204511707326) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416622121) (lf 16643981329) (lf 35737416622121) (lf 35737416622121)) (lf 125907840344261) (lf 69825498701903)) (node (node (lf 6241361947) (lf 3227943) (lf 6241361947) (lf 6241361947)) (node (lf 35737953558569) (lf 139650460008506) (lf 35737953558569) (lf 35737953558569)) (lf 7315497035) (lf 128108474425541)) (node (node (lf 11208532131) (lf 3277149) (lf 11208532131) (lf 11208532131)) (lf 9224227823600260169882) (lf 12544200349672429617172) (lf 8781713157805590528170))) (node (node (node (lf 1433759) (lf 8658034745) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 12080021511) (lf 129205167038635) (lf 129205167038635)) (lf 96718788228421268288241712) (lf 8191345281055680184474)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 12148170899) (lf 128653061865496) (lf 12148170899) (lf 12148170899)) (lf 1646791) (lf 140202699612319)) (node (node (lf 8117414157133615939732) (lf 3473717) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 94300641436780481776779288) (lf 138551887888456) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 15906480325) (lf 16040878247)) (node (node (lf 55528894308389) (lf 3441003) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810909) (lf 14564352151) (lf 15906726093))))))
set_option maxRecDepth 524288 in
private def p2458781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x98a6e7c68b0bad37363d687849b972ba46e4c82d10bd371e48c80509b8b07fc6104dc388aa36e26e0c8b51b7f28a4486897d062936f622784a09b7708cc6dcc875157936de1198d849b6b02f42ec4db38f22133c3aa4db1885a0f5a5f1c8ff17c536be6d38abc9b5b0f842528ac49b571f9c4314da990e62ba26d3c455094536961fb88f51169368e05e83149b4314bc5644d9f8eaa319c2eb4d9d84da09c43318661026204d429e853917c1366e0ff8d971b33316c3ab4d97817a07fc1b883169377287c4dd4425896615c42754423884a017c2114d958b861a0264ecd9318e2204c64e4d93918e23143648cfa9b2302ac07e4d8f87123636119826698e3106c6384d8b8af615dc3b44d898b9217043694d87906208d43c34d8587120d2a6bfcd7f1b071b0c40b88c29aff32bc6bf4d8183961b143994d7f918623143628c709afb301c2aa4d358a0e34d26bdc58100ca1b1440d4d798afa13926bbc5cb0a0a35d43c28617106220bc07d80849aeb005428287850f1220c411d4d738c722e726b8c63d0c722dda6b7c57d09d535b641888609ad7024c04b8ad50c721cda6b4cb810f2a2eaa6b3c78f004e00a452b879514c6359639d876c9ac3358440a881317da01946b1c41b118d358646188c508322fb26afc371007a041a6aec633171d356e44a8899176a1b6c5cb4bed8d762fb26acc457106a238a6abc8330b6a21826aac4551aa722544704d518ca21cda6a7c417065d353627e87849a9720b43c24d4999660c5a644c6351911351e376872e9a8b1e943c34d438f4e2f6a6a0c7a710c5202e0bb8581101534fe17a849c9a7b16f42994d3b85de09a269cc22b069d26d650689b49a6f1bb427d86149a6b20bc3c24d338fce1da2698c7a70f0d34be110878c9a5b13bc3c64d299a522212695c82d0f0d34a662f8a129a4f0ac40324d25873e222a691c221069d3486320888e9a3f209c46e4d1d8f76223a68dc9f3121e25fc18b4d19873e223268bc73d10e134561ca8c7a9953008400e8ca89a270bec200832c99370e5464d4d1187de0ef266dc5c919b5339667285de9a1f272c51389e49a1b05341ef4d0b901e0192684c417118d341e50e824b12d3244c4b44965942e2592682c3911a071ef44474d0199ee22d267fcc69184133f6270876899f7204c4054cf988aa320a67bcbcd12f933d65e689cc998711246614cf384661e1a678c75919ae258a677c701180533b627f878499d70fbc6294ce9846631b2673c2d5010933964e6871d19c724344f34ce1870e223266fc97b133933761cc888c92f7289c4bd4cdb8dca184266cc7bd1115335e51389ee99ab286c669c9eb128933463dd8888999f13fc30a4ccd89ba17ba665c90d1429252650f89489993219c3084cc78602101c1ec4cc5882e0e0424f4cc386020d32660c6f3197f22546014cbd8bde32ee43388c29973138c0324cb785f20e1c1a64cb587d222d2659c97f0496259e48789669963135c2f74caf90320192656c7ab19570e8c4454ca98d36177a653c1e1051532961198ca387120d42650c82d11bd327e2828616993b1b1c4614c9b85ea126a64cc2f50945325e5098c95944e2892649c633111d3246319888c991f18cc4444c8d8c66322e3ce888e991317043094c878c7a2222642c7bd18b9320e17c8381069932061c4845506a131fe2e0862f0dde184263ec6fb0c2d31ee17a84a498f318bc3084c77912a31ca63ac5530d0d260e489898298a30e8c6284c73905a2372638c41900c931be513897b062d31b617c8383069d31ae48889d098d3176c633c9f3141a273a632c31718c72744630c9eb1301317e51389ca98bb0e744474c5b97ea25fa62cc639111128c65198a3098af0bd41304c558df2185a629c68f1169314617a8266989f16dc39a4c4d860a0c0c00b495f941e257a625c38d111531263d7888a931724544c54c47901a2312622c381069d310e416878a9883007c00e8316987f0e344464c3d89fe30ca61dc79d111126de48889b69873200c44b88c4986f0e644454c3589fe1e22619c5c10c62184a618c82d10c13006600897a985f105c2524c2d85f20e1c1a74c2b8c7230a63d18888984f1e943c54c2589fe1ea431e878910d6184a611c3ef062530862678758983f194c4464c1d819e17ca60dc41300c9301e2b98c06983317043198610982f1db43b5857f10220192606c76d0ed615fc27245a38b46303260ac22d0f561e22609c8250fc930463f487cc981f28cc4fd4c0d85b20212605c747002d30261fb88eb1165301e2ba88c2980b1d044384c0390662372600ca2714252ffe57d80bd16552f4e5e9800297fb0c4c0f9876e97f7118c38188e497f302c418b4bf7829a1a025fac90f13e52fce30c860e97e31d0c4384bef9216272c2ec4bdf800608045ef4bed8d7201925f5c3070612005a5f4c7dd0fca0ad42ba806497cf18fc3094be583e607c2493c92712370144481c90312352f8e47e800297c3000c5efc05111fa287c48c480b902a0192404c80b101201925eec2fb08020f625edc86d17852f661fb88b297af13fc3074bd5899e2dda5e9c071120228844934bd1924e01c25e7c12d016202ba5e6c90d14512f2e25b84b30fb52f261168788978f03cc3094bc589fe2f0e119878897830dbc59c4bbf96722ef61bc8b0897772ee459c836f163d2ee61ae83631645) (q (ReplayFast.packedGroup 6 0x37f64398ae09bef155c3434dab88661f9c56e87e915ca03fc04b809500ae014c5228dab10be23144658867113217a43bb86cd01b61c7c0508616934b2254462443381622b7430c89a515c210cc3f387e915ca37f41948df71426242c4e5887315d237ac34485e90bb22b326fecadd08661fa457287e7134a2b8407f8053148a03842f48dfb90e62ba46f5c8951185378e3c78daa8867269457083e101fe02c40c5861900a629142198ab901c20dd42f5831b12fe243c4f987570f261e4455a8de3159110ce1f08329064a37ac3ab89ef13e2242c4868a13145237dc2198ae50d1222e26fbc4171bfa2b126f5c09501221e3c3c9826915692696058818b0c3218cc6f68acd1bee37aa489c913134937ce30c864f0c8a2b2456684cf1bd731a43ad48fd9142237a0c5c8fd15c207cc56e80950122380c0c58ac51bd62ae40ff8ab507461eac1344deb873218e432086331bda2b546fd8acd07c2105c57287e90d361d5445c8bcd979a27c20c5ce0311fa2b840c5890b136624fc0f986190c7218f432086331bda2b545648ab1159a06d46f587bd110e2ad40ff81fd03ee00f41bb8ab90a3237cc0834deb91fa2b843208ab10c722b540da8633159a18f45648ded1c06062c48589b3127e07cc30c8deb157a381c55a81ff03fa07dc01e83771572146408383871be716bc6f94e07812a02441c882689c0723f457081f3012a02443c7863d15921e5455a826918620e44700cae91bf321dc55e48fd8316242c50981f30c3223f45628e0115ca23d443989191bf22ba2700c6190316242c50988fd158a07cc6fec87315d222546d689191bf322146eec78f1861246643a8abd06aa0de448c8ab49b5b23e456a882d128b1bbc46e4919812a0244119825e91fb07cc04a809311fa2ad40ff8ab911ff21cc43a8ae9157a11541c084a291fb02540488875157a08cc1c4825e847f08fc23f44cd899a1d52219c74d15ba025c04a809300ae0154572881b120e23cc47a88e715aa2b1457487350946236c42f431d91ea241a0c5cddd156a37e457081ff157236b40c583851b71062e6d68df915c2377455a81ff144a27bc0f98add03162b3418e8ae50fd236cc564863715aa1a6c47988b0863b07cc4f78ddd156a07fc0fe81f71bf236b40c58acd15c21e4c55c89cb15ba18640298a45063a02c419280db013210cc56a8637159236cc26787e70bae1a2446544339c0629cc52080870866132400188fd11fe246402889118d3a1762219c7550bae1f9c344868b11922264568431d93de37e46ee8ab503e607fc6d6818b159a2ae44e5831d08662b5218ecae10c32025c04a809300ea01cc31b8ac91b66133c3f385d70d121cd47048dab10be180c377831d082e103423783b10ef20d4a219cadd13de37e45708ddd156a1e4c0f981ff03fa36b40c58acd1c062ac41aa8ab90c3229cc52080871c02285450d890d1222267c4a28e071c120f8420b8dfd081a2b141d880b501762b040da88f9066e01442408487123210cc12088ff020a24dc0734e09866621a44634e078c32377455a81ff157237e457087931b5a38040f98e0683172ac455a8ae10f262ae430c85d30c6218bc5648ad51c02285450d890d1222267c4f38945031636e2497c7550d1212fc2fb49078fd222ca0c5c03d06aa2ae45398a41010e0cdc1c082f9158a06d447c8107020a02c404d833307c21204243818b05be039c49b893b11fe241c4978929018601c40b385ad0e3938061aa888511f221d47004e078d122ac41aa8ae1142a24344cf89e71c0a0ccc1f08417081a22fc5628ac1036a23e42408717085a10d436b88e115d138065628381157936b66ee8ab51bf22b843c981ff157207dc0fe8a2513de07cc56e861914e629040438e0115ca1fa43aa84bf1c0e2ac41be8e090c6218bc2e08ac915aa00f426684c511e636b444288b11166014450d868907c2246448885f7065a23fc4a280b105f223f40818abd01ca000a704ce07159a37ec6d983e1159222e431b869b15a9381e31f8635159236cc5664e019bf22b844e586191c022ac431f863515922b342678e070162176a703c093012204840798db89c03377455a8df915c21e4c0ff8ab913de272c0f9861915ba0df4700862f15aa381c1f08417081a37f45628ac1016206d447c8331110a0be450a8abd121a10bc4cf84809c0f0cb4702c2f91b7137f61f084171bfa2b12700c0ff0f2607fc55c81f703fa07cc5668dfb07c2105c5628e031c0237ce53a8a45016237cc19884a705fa0bfc00b4e038fd613443aa4e018f2618646fe8ad50c6e2b246ffc4cf0bb537f61be81b511f2221450a8a1b121a24444cf8945090e09040834dfb80a62914196833505fe036a6fccddd156a27bc6f6863d15921e543aa8df78fce37ba6fac7a3111537ce5398a41010e02d405d8be09be31e8c6184dad812a024c35088b1117223dc6d64def812e02543d188629bbb07cc04a80911bba2b843d58263046637ac55e4ded8c7a18cc56484cf159937ae6188de990ee2ba26d5c097012a36aa6f3c1af017204026f2c00312ba240651089009bc7025c04887ad1bc313fc2974ddf8366249e49380709bbb07cc04a80910f4e36ec1314ddb85360a5c2434dd9873a09a26d7c09501260dbc1ae8daf1589375e05c83149bab0f8c2404dd386de0f8c1894c31812e02546184dd18f4e) (ReplayFast.packedGroup 6 0x2fae3ec8e9515c22fac73288991216172446e860f0eee22225f5ce650b92242c30786110fb2226470080f917d63a6a4a0ca1712812fae7468c4d09721a1a3ecce9515c239942e4890b00e629d403b805715ca2fac30887d91ad623a447b8ae9158a227c46e8e55111a209c1d28df701f92fae74a8ae100a6015c31986390da91f667308abd1cca1724485807300a601dc02b86111c2e3a5c3ec80ab17d6053c1858687002a155c6fc8d1f15d12fae732890b0b92183c5228a750a0a2faa3ecce651cc22af448585c90c223a5c3ec80ed1d353a5e43b889f15d11f6655e85c90c2201cc53a807700ae03f46f485c90c2202a43ec4e179cca3a5c74a8ae1121617243088e6100e629d403b80571c2e03f46c880a91bf22ba43ecc89f10e237dc34387d911b93a5e48580970126014c02b87370da9398674a8ae1121639843838d6a9cc33a545708e650b92242c0298a4500ae1a2436a86331832183c70180f91d2e3984574889f1d3203642fa84b1189a3a6e60588709d333a546708ae09cc32b943198e0315622b5456281b5119a2b142e4807500e6291453a85051816313400b8871046e229c560846f196a0fa421a834b144a0d545138e609d2f18cc61f4e959d2a36a2731c6311cc53a3e04b80950fce217c43188250f362b743f48ad8985f0254049835506c60d745628c2f157138d673288990b92242c03a8055148a29d403b80570a0a38d44388beb1d1e1a1c2ab87fd104a1f740f682889c6b1dcc3be8e349d2b20b474a4df7802602a46fb4e9592163994749c89f11b93a460798abc9d1f01cc02980ad029d31365228a7518993a36039805306020c140a74e8b8e763a2617c88709cd302a41ec4e659cd22b847328e889cd339a46144e899216025c734809300a6015c39b86d09d0f025c04a87e70fd221744128adc9d0b332c4424e83845a1e1a64bcc9711093a063ce87869cff18b44424e7d87ee22d273dc89511b939e64068097012a1ebc4314e778b82183a734c90b00a6015c73487071ad618bc5708e770da5318639d82130f421db24e8c9d118c20c5273bc87318ee2ba273ac09501260e646174e7387c60c52738c387189138761aa8daf1c3a2ae2494c92900e139be3cd87689cdb20b4735c45511c539a602980570d9a1b44732863315c1399e40689a49ccb21cc5748895121631ca671c1b511f21c5c671888493d327ac4f44e638b822f5a730c99d0901397e009814d1bed39761808db89cb72af472cc87515c1385e0498091073e193470b4e57866607cc3ab4e55812a024c22a838d0945394e1f088b49ca30fbc45a4e4f95ba209c42f4e4d8fce217a720c2fb07b1385e06a812a9c0f025c048878f0f22381a485c90b15d2385c4398e409c9725a41274e49836a0fdc722c717116a390e64a89e49c07024c04880f3072604a26d3c0950126369a50ac30107ad27be0588e3892cb25944f3490b921638ea486c0f31911242e721805300ae1bbc37c86d11bc6225470b8ad50b821b5c34487e71182203456c8e4515c2380c43a8abd186220b43d287a70f1e237c5648ab508aa189c5628379110a284c50a890b121a27bc4f387570eaa1c5c0ff84bf036a2ae42fa80d51561380e30c86350316380c5584e47875603541d84e459c7a385a721c05300ae1bbc37c86d11c2e2b5471d88c11c7e390671e8ae09c7f0254049887511f22af45628455094138f63198c289c77025c04a8dc89c7312fc2fa4e3783fe1d5a70bc05700a6385c37786f90d99385e70b8acd1b362ba268cc6411a31366e04b809510e621dc5708abd0f4638c4444888b10c627cc5648641070e1f9c4068ab515622ae456c87951b3538d604b809510c138ce04b80950f462182718c097012238be27f87a90c7a14ca716c63d111d38ae30f8e29836a1c5a713c0bd062d261650b89849c4b1ebc56c4e2383fe0c4c62d8c209c4303cc1c581289c3f1d0c3ed4e1d812a024c1aa8363185e2b1270dc0f3025138660298a4501e603e406d4e1780ae014c36a86e50da53856406876a9c27015452281e3042d384608c8113015d302e53a8a450e8a302a705c09301220d541bd81291561338e6718a149c1307fc3ac4e078a6a2b226f6c0b1017a0cbc55c4de3812e025441387fd10bd372e26785d699ff1a2439a49f3812a02441c88d8c921f1ad433e4433831618640588433156218d45668cff0caa2b2426785db139e243c4f9875b1bc6308267fcae1031610cc5588635159a02c430c863f15921e442678cfe9b570f844644915921a27342ec44338162062c30c84331b5624545728dcb1bda2b826f9c39d111537b60c58df315aa18643198ded159a1d6c34d8e089b972b9402b80550e9a206c04b80951c0e239c6e54e079b52380e6ee809501261d5c4f7890b1426221443a835506f62af456284550935245607f8433122a37c444a88c70bd230c441687a511ba1c7c32b4915810e025404b8a4114e62b7430c818b016236ac57484331c0e2b547058ad10db6380c463889b1582245456686331bf9383e4328e0d846e1e326d0c2370f1127ee04b80910f1e1e546d049158d1617644e489cf122a243c4ea89fb13e636743ab87cf0f1e20744304e0380ae014c7014e0b831610cc6d580b10c32226446386890bd22b346d48ae11bda1d6c704cc670bbd381e57480b11be637f2701c5e90d99))) (q (ReplayFast.packedGroup 6 0x78451f4a8b83fe308a336c66d0d6e29b40324a87819e2a16198832f05620862540c4e70bdd29f61b58a7983fe0c4a53ac7b5111d29b63ed82a90fc929760da8377090d28fe152821694671d146bb4a278e8a35d2510c8a71cbd287e44c8d60802f296400b4a0f94aa283a506ca511419282e5368a0a93f3297c4fc49eb94d627aa4f0ca7113c1276e53389da93af295c4eb49d5949a27524e0ca47138126fe53189be937b29244de49af94a626ba4d6ca5d1359285e2248c14810b29140424999948a2662019c0230065011e01180468087008c02140458046011200dc0890056006a042ca3f0109003e0078084801b0034042400b8016021200bca93002d283e5458016941b2a1400b4a0b9552005a4fcca99002d27ae552801693c32ab400b49db9542005a4ebca8f002d27565408016938329e400b49bf953a005a4deca7d002d26be5438016935b2a5400b499994ea005a03dc07b002d01e603c8016807300e400b4037806e005a019c033002d01f603e8016806b00d400b405193320142038c9e100e125564f08954923f282c48f490994162422001ca0b0005241650789049357283c4fc493b941e24ea499ca0f126525ae510896a92632884498495b943e256a49bca1f126d255e50b89569247285c4914959944e25620eeca2703b926a651389d6931b289c4c649a794662752150c9a7054126564d38994928f269c4a3496f93d625ba496c9eb125925c64f589da8adb28342b644af941a12ba495ca0d125516464e085908adb26f42b6496f937e15b2257c9ad095d25664d484ae92af26ac257492d935e12ba150c971054124ae4b782a083bb255c0ee492392b20772038c92d00e1247e495807080a3248c028491d923a0142484c91f00a1000e4848002920b24140014ecf914a3b5a711c7951c4535de0078d769aeb003c6ba480b8126202a72fc5d11cbd379e1b68de69d9300e47644ebb86063b3a6d7c38b1d75361e3a38d86998f0d546d74c159136331a172c08d05c9304e3a18c1285c7023417141b7811606da0ddc08b037506e604581b88183007406040c3803a030a073c02d01cd08960178224844f00bc11344f3806213ca2d9c747182916c604785b2807f023c2d8401b803600fa773c89d17e138b63da8e2c8af7025c2bd4e038c82380a68fc89d1a3d35e60148d7893e71eac4f94d6f805235ba6c8c0351b2113a601484e8808f00cc0234bfb91422fea2dfc0970b7d036601280d881bb009406e40db804a036a06fc02501bd0bde04a82f6839f024c0e741d581260752021c0330085075e04981d6808b00cc02241d1812607422d1c0390b4503f601a80fc847700dc11d44e580521392070c02501c1087e013821e83a7024c0e944eb805213aa273c02909cd13b601484ec843b009c10e4219804e086210dc0270435085e01382169d73024c7734e558ae2395275bceb91d6d109601484249e6b1edc4474f33836a0db42404f3182fa1b54797c06308553cb602081289e57154433e4f298a0e1e32793c7fd11893c960e384a49e4716942cb88609e43216c2cc88629deb226c77a4f1f8aa21d0c41c87da9e3b20b447e4f1b89621e2278cc3a31dc928065068a009e2f13fc31b852a9e2b13546b24f13808204aa4beca1712f927f651389fc9e2305ac24f4f0f833a0f62786c5bb0e69202e462880b118d3c2e3ff880100c93c2628385a6924b24940384f0785520a2a782c6ef11c13c0e35083ff11693c0605c83ff06293bfe0b38314924301444f089209dfb1a3c5c14efb8e5a218a77cc1cb0941240648080029207014448189749def02c418a4ef5880e2312779c1e903ce0f5a778c68f116139a60088309015239a41ea88a5051528965138a2511653bbe15283d69ddb336c30885cd02a13bae3e08e2c9cd30c247344ee98b9221c2773c19102d60742772c7b711153b8e3e088909dc314043074edf8a9e12f276ec5bd10c13b6e2da852e9db3137c3b44ed787be0f5c0b78be89dab22743ee4d0b9022342a4d8ca1f13613b4e45187dc9da308cc1a54ecf846e0d4a766c67d056a05bc603806488db067c0d18c1888d711b403f846a9d9728a44f386a1116a058438b4da18e8e3682764c45d0b453b1e1ec83d5114a0b4c1454ec58d921b1c0324ec38d861b140324ec180c2018c2104ebf834611ba75ec331065a05e406d4ebb88a603bc1a64eb9913e229c5af4eb7973622845a94eb596b20fa45b54c0d981a3ace014876c8af715ec2df4eb191ee39f2757c7bd1be5367e30d8d9e9397289c4e585d69d573aac6f88895105a31dc61487a311be1c0c300878b19cf00dc6734ead906a118446f4eab912a33ba750c1ff0c363a82754c025005217d2753c61b1b953a9631e8cd09d4707fc750c4cf18cd3a7e3d787709d3b230c431817d1d370ab42104e998b8218cc2f94e978af2217a74ac4671d1b1c0c4704e6183fe398471b4e65833e185a492ca1f1249398662d83129cab12cc2ab4e35804a05e467d4e1d804a00a42fb4a09943e28226d3c3551c3a369c55e4c678bae319c3ac4e178fd222c26fbc8250f0935ae67a85d6939b285c4e64beb860221c24f8ca1713e11f66732890b00e629d42e48e9515c21f6444c8beb0c8235ac30b8df710e236441a387a30f1137de4858e650b9235ac30b87d9113201dc02b8c0b0e8637da6b5ce350fb1) (q (ReplayFast.packedGroup 6 0x39ba844c4bf2111432e2dd8738a19312c427250c781420362862c2f310bd430e43388c69f9f07347e750c19446269c33050bf932a28ba85ec135026203027e7c38b1f9d42ee0e68732a1730db46d150b78a3e42d625884e6a1671bc43768fea805f00ac0178a9b216307fc1254caf817a357a40bc093012e1f6439a41bb902e32ba0c2c185037542a64f887569217242c85450af804a00a452c86bf0bf1242e049809712161ce2856c6bf215717042f94e21839a18ec71050a98126025c39b4fe3912e3f8a853c24f04960af417250a580a2271a851c6690cc204d4098869317c140961f69024a143219c2f9505d8e76417284fc6930bad42761b9836b16d9426e2e0902e97af18dc5eb50998f46223a84bc37720b112a631484a8a12b279c7658fbd1b8d424e1bb81b5090942462f7908f896642362b884e6a0a310d4828504d8f3e4132721ce430e31422e81e8e50a11302c42fb50878b8218c42f750858c6a17ca53ac65514e9420e67b8e50a1030dc46d1507f89c217d2839cc191d320284839507d9ca2390c389507b86da404a83cc63d17ad41de4d389e2a0eb0dc46eb83eb123541ce31985c31d3217bc82f80d90962365433f80611146166c2ab495392a619f2838c7fb0ed124ce49980c0a0df1dbc51f87e29c2b1e6c39d8e14a0cf1a44833506d886a41ae1f18f32a0d30c0c3a58870a0cf04c43315065807a14524a9c19d0d09247e0db891f12a5158e38d85630e2d418e11c878ca0c314dc3ed505f82da028c06c4519931a2672254c03d0a2e12a428c505d8f3e33b277fc3ed1dfd375e1f68dd6a0b709ac76943f187e222cc14a83baa0b310d482950578ade16fa82ac4c30bad414e1f49051836a1202827cab90016003c00689d49dfb1a6c77e504d8e7633f2825c177025541261c58fb6a08f0ef418a897d131d1a9e353890913bd4116007800b208700344de5041801a27aa81fc98d07793e4e7c980c0a07b28b44f487169f7b1a7c7de50378c6a40da81dc2f310c540e62d6871aa06f03cc1a68c8906a20c0c18285ef096200da81ac4e10ee140ce0798126a06326046698102a05f13842f7502d86260fac815c1f517c140a626d85eea04f25246e35025817e0c62811c0b70bb1408605d8106a03f1a241f088c6a03b1e94676409f813e039a387c98119a631ac4bf89b5017a187c01e84cf1b96357c3878518a03712fc3b650198e763e9480bc505181940560f38288a0270f8c7fa501196e210bc5a5500f93a217627cbc6411f2d4036181830513c1402e0799006a013172480282370c2e1bdc7f550078c7e13fc3095005846e141c7f55003811202341275001825a1a027ffcabd1c062ac27fec7af14c53fee1d2838d15dd3fe626785de9fef291c7efc3a51fbd3fd605e8f331fe7337c18a427d8e9609f47694ff187da3fbe05f83149fdb065c2504feb801e002c01b4fe58e761fec7f24fe9807a14627f3c73b1fcb1e6c3b54ecd9132231c4618ecd0d013f8e40488c49fc3167472a4fdf8c8222327eec4bf0bb53f6e34e869912353f6663185de9faf133c4e685d69fab02f46328fcc9fa71a647de4fd18f2a30827e7c0f302493f3630f8db489e702f457544a9895213ca7e5c0f3187927be66b897b0eb227bc18b4fc98b8218d47e3c0f30c213f160588e729f8716a442f4fc18c6a17ba7dfc1f31ba53ef62d787129f771db43b482b3042d3ee66c585be9f6f03cc1a643eb87d63ed60fd83129f67093c12681db044d3ec65b0838d16753ebe3d78c4a9f5b263c4ec8fab9b3a0eea7d4c5ad124d3e9e3d7876a91270e944494fa58e761e743c24fa38b8a136c25e4fa18f361e127cfc73b0ed13e762ca85be9f3711142218926800703040018934925707f41f282e104da24aa7ccc64d1f2f0e4c4464f95826a2f827c7c64d1f1d3e4e499891c9f23225c3fe88c29f13225c7c486c90d8e202463888c495a32b44007800b001a26b27c7c3a511193e364d38c0f1b3a1f3a0acc185013e056409b492b8fda24aa7c5c39311153e2644b88c3118e106c4044f87980e12f42bf857d11853e160db890912a53e0e4e689d89f033e041b38373163d3e06583835d16113dfe1f18a7c9ab7356c5d0427984f21f827becba10d1e2e5a7bdc7010e06003a7bcc5970b4214ca7bbcf4f0976184a7bac5250a5221727b9c9eb10ea28327b8c0d7082a0cba7b7cb450fd22d0a7b6c37d007a093a7b5cba50d1e2e6a7b4cbab0f262c727b3c19703a13d9668580651ec7138c3b74f6185a60b5c0f84f5f846a1e327aec2871e161f727adcf0b0fb53d66041859d1eaf1f9453682889eab1e943c24f538b42167425e4f5180ba01643688e1c9e9f00e401a86129e9b10d42208b389e973d147a4cbb10fd22eaa7a3c19d029d3d163aa8baa9e8710cc56c4f418fd21d5279fc877166d3cf63aa89be9d67009c7594f3b804e00941984f398e963cde17e88709daf17143a488709cbf397c76b86270c5a2bea76bcb770c562bd272fcba1160218a45be4d7789a614b26bac7450f09358617e887103ca0cb260ac32f066a0bf410c40478122011a556caad16120d845754aad86ee0d7c5774aa9800a001c1854aa58bea05ec2f74aa185fe171c438466d92161acc3364a9d81f20d3254cc2a30fb92a564d6868f13f12a1e00882ff150d2a4e030814e951f00e401b878c947f) (ReplayFast.packedGroup 6 0x188c2ef89cf13a62fd44c18755062a1f9c1f083e3118a226c4d74f5194a23d44759516783fe366418b470f817a1c3a867c0590052009402e85f5219e170c36851658f76453a8b1c3a50caa34728b0c1ff1fa136fe6df88b2a2bf1ef4899515d8516456e41882cf0f0d3cf65318009000e001453387e91e79456640f8924a2af1e6c6b25155813a04da8a7c029004616f431b8534a29b00a401286b52297170c2fb51438052008c3c791311acd45062e08ea8a15f00240038005002e191485750d78ca6435a893c009000e001434d91270b86005a894d13314913d468a591291ea14476198848906653d46002800700124534528914322963d448a24ff785da12827a8c005000e00248a088fd11be27545298867113e453c37780050012001c4d6914113aa282c1f78a5f1ea229647fb9147148e0e9488e888aa29b450c8a5912b912a44aa8a5d14314a200240038005229639ec505514b800e0014004914b13aa453452f915506ba0d6c5359153148d45568a68a5f22a2238c00380050012452c4ea88dd113e45140028009000e26b4455844f14a6454c4e091570c3245528abc0590052009402e85f5111a1b4c2478732a2ab19148a38a58a2a70e9460f514da2a2001c0028009229627548a7914ca2a3219c46e514f86aa0d741ac8a6b19b229228a6c7071156238c2278a53000e0014004914b13aa21d453588dd113e26b47a88a59229a3fde30f8ff6a29b439405e8ff6a29729e4012802706620ccc24488e2a287441c8a18e8ca2931bd44704e8d88b23a328a1ca510012001c0028867112a228444f8a0b14a626b48a18a5f1ea2296443a8a6b1fee187c8a089d506b6451e05e90e4a28329e401280272281450e8838a51038a00140048007113e225446a805900ba450c36987330c72451643a89eaa287219c3178ea8a2830e64198513f88020f5a89ec009000e0014344867d152944ee21686d711c90f2e1e58288a27315440425137850a1f72893c009000e0014344869b1c3a005a554c825203929e60048007000a29e44f58aa9221f21cc5384aa9a21e21a489b9127155221a4677513790d2328289ac82f0f0d44ce0118027224144c62de8534955302147568465155144be01280230386067c090512d8dea0212893c46308ce2aa2892c87313d5448e0d38120a21f0024003800514f227ac17c887514a1441e41a910e94f337d4614863d10da221c53c8a4d073a18e417c8a510732016c02e8d350b7e441c430910d8f0e0b2417b5107905a3aca80fc7851feb1e24418823a9d6721dc5384ce580b2009401191188e1f07fc387831694f30014003800914f2282c8838a5910d221b43d18eb31112222c53186190c7a190431c835514ae270452f84cf017a407c8928a4907460e4452a8a51036a44347558a71087623c47fa83e1118e1a242ef8ce513a6144c4a38106a21b1e8c445910714b221b47598a631112186431e8355001200140038641138202f453c8a0b14ae133c80f912514920e4452883a314aa18e452f88691d5629c421d88f11fea0f8446287e71e79407e43489f513ee31ac4c18315203e177a7fec6411a370e9c4464a798012001c0028a792226441c52c912d14c6133c7fe912714f21e3c0048007000a223488683f7141e3fdc1d180bd0c4626f489181ff115e346c3ae510da20e29648968a63224e443453c512d8f5e29e27fed12714f2441c52c8009000e001430c863d0c8218e452b89c114be02f434d91231ff944ae46f91298e061c0422b8084a247133c2ef89d313060c5c0ff9122a24f449c1aa888ca06700940119032a24f29e40048007000a19044e0837122471ef45244a7994f20d544454a79990e21b47598a63220e296452b84cf14f225fc4c08bf518d6448c8938a492252223c30c86390bbe1a6c52f5129a20e2964434886f0012001c00283a70722270431185df0d121a5434d89ad14be1b94340863921c21842893c86d1d66298c8838a59224b295c26781ff1ace1d62891ca5710da3acc531910714b200240038005017a291c320888f074a0e9c52a89bd07ee388a53cc86d1d66298c8838a590012001c0029123017a291c320888f074a0e9c52a89bd07ee29e2891c86d1d66298c0118009000e00140138315062e0fdc0ff8a0f14920e8c890c2f504d140c68188316a23f222488ec7af221a298a88dc64f19a1446609581270326074a88bc1b51b6a44566878716a2271eec4eb511186861e32887c833010944360048007000a1ef43dd89bd1c46295a885c4d109922f82884c59d0d09441e43786331d5144160909103832e074a880c62f2155201e1008756900b201c4028064a1ff035419750fd80c2017c40d50fb883a107c0324d27918a230c3b5817d1a4d43e63458fcca1ef317c2ed49d193a2176a87ac3d9054e0f7a879c5f5171d3c1e72083dd05a23c1a878c2130ed543be0ff90a8a1db229443880a5060e00e21fdc3fb035e121a875c197039d43a656a800d001627e25efc1f917bd37de3a18df687fb0ff43fa88b2a1cf0e1c1a550e587de1a5480750e38e02210447250e1833203f286fc18f17a14376119839104c9436e0598314997317cc2fa817d1971306e7b88c1a9eaf21a44368f56a1b300340078034a1af073409550d589ca1dc2869c8250f0d43460f98c22a19f009401485f89a8f16dc6a350cd89c6)))) (q (q (ReplayFast.packedGroup 6 0x37d44f58a9514b2017422f8ea92332297c509869b192a394a89ec0ef01093eae0138a79004a3eac1988a4c9f57457c0048007000a37d44f5878f110a284c66b8a9514b23eac3d38a489f571e3c0048007000a37143d289d69b8b45146e28a629d53017453c845f114223f41a588e105ae3eaa70ec63d11192a568578029004a2a546d2c5c10c5e17d254ac009000a001c4f591971382295452f8a95000e0014004918f13aa457c8a28a6300ba29e41a6834f085a369450583f71e66267c66588850f2608cc5244a9594be00240028007232e27048c789d514aa457c8a28a6300ba008c0138a95085a0d246d28a0b07ee3ccc4cf8ccb110a1e3c3c991709b4b10b42e0915f228a298c02e8009000e00148a68ea91c3a26b4318868914ae1e444428ce3143a1b6c4898a7120d6117c4d74a9580ba00140048007231e465c52f80fb0b82270452a81b52332286c4f48a95141645347548e1d135a180c34487170db6354c5384a959426325400380050012275452a805b00b222ac215913d152a36928ccd15f228a298c02e8a79110a1e4c7688a48a27b0fdc2e08a5f228a298c53c8009000e00145098a1d192a244c4838f3313b6228c8cc89af07ae0a1404285510dee44f473e519980b200141da8435196a053c53886890df236528cbc635206601728c4cda51415457e1aa8009000e00148c48a6b231e27548cb89c106e20db4524915f141d465e8c48a6b06aa465602e86412065464e02e8a791f6d46462d28084a31f29e479d518d80ba008c01390dd8f5643728c4c35500ba008c0139189231a01740048007000a0de48c28a0ea31b01741aa8a790012001c0028ed1069a26f41be80f3148d462e1f0869b1169448e02e8025004610b41a491230905462652487a7046609928c3c05d230b115488751838cfa16943ed51818f06185a8bfc38b01e6330a66dc0f30c76336a8b9c46508ce02128b5c1b5017a04028b4cf2311b94516014802722ad44be459912d992a267288fc05d14f21e3430583529ea30f8452a805d00b60164216845f08ca119c2408427010a06d46608a5e94a3115446f405d8012001c0028a5100ba4512759c5890b6137fe38e858b007d307e2618be080bb29447598009000a001c02e8a4d14f200940138331073e270419983e1223e37fc7a88a5500b6016431c8eab14be282c21381b511ee307c78e842d0901447e5288875185229aa881ca79004a009c7dac40d06653eae379912c9bff01745268a7906aa3cea672c6951169307e4ce8c95224e22d251ec6950bb124e61f98fb48c130a5c23f423f91ee1a6c728405d9bfe291c5288009000e001449c8f511bfe291c02e823f01e2016401280230246440c0ca8cc922d22384538423f94a23acc7a8805d14be294452a8a43147a00240038019000a08fc36b86f9135a182444a88a1113a282c5298a6711ee0fdc54a8e7d085e288c4c589a71f5518266ff8a47000a00240038a51127229e46ff8a471ea2017402c81d3047e18244388701010a001400480070df226b436b8a5f14a229545218a3d0052009400c8ce50bea2964345887514d60e9c8838ee70e7626f45338a63183e294c21783e31f5a25f47bf4c1f88c223f2522c28507bd182601280230bf61824091498591f23aac535423f847e441c73d423f9ea2017402c81d31bfe291c528830d00b600240038005141610ac8b5823f127319048a24339923624e211fcf5100ba37fc5238a51004a008c0048007000a339409180e3228a3d4452a83f700ba297c47b8dff148e29440048007000a42bc1d38a59137a1a6c758810d86ae28a4517897d130a244c189823f067101766ff8a4714a23d4452a83570012001c002863b148a282c1fb805d11ea29ac857911f14b1017602c8a4522d229c43778dff148e45fc31d8a5100ba44bc43a8a6b215e441c46e889f183e1b4c0868732a2d73d4452a8a5114f2016c0048007000a10b421789af11420f5c8b988e4a25f37fc52380050012001c8bf916914e21bbc02d8059061a3d44522842b141618ec52a8a5106ae29e46648eed22d610b4217912ea2ff18ec0128023038603c4091516b87ee18ec01280230012001c002812318fe336c0d38a59135a120434a899d192a39f2522ca51148a3aca897c3d9135d29166ff8a470c761bbc44a8e7b11c20b648978a45021a03c48b58736948b18ec52280250046048c30a81c30b4544be6ff8a47225e441a8bec6890e6545ee1fb88eb08fd45e614583dca05707ec8154fef87ea3fba8bbc89b119145d60d381229bab0d5c2178dd4a2e70b4c042883d051537fe5288009000e00146ff9144a2e3099452441db83b62f828b5c599010937fe5288f5114aa0d5c0048007000a37fc52f916b141645b48b7d0af002d45b61fb80bd0d36187c807512794be00240038005224e2a528b5d1691d5629c28b4c87714a142be31991409bff18e48a08a59215e1a2405e80ff14a23d4452a8357061a45a418a8dff14c6223444487b7075145a60048007000a0f841fb83e3141626bc44d88c69bff18e48a08a59017a0c344c08c6b01fe3d44446888907521f0452b86231bfd42be0028007001242bc505863922d13fe63118ff8a2d33d4452a83f714a20d5c88f50af8c7203fc5288f5114aa0d5c1868009000e0014857888d111202f41d4878f0f6e1f045318a57099e) (q (ReplayFast.packedGroup 6 0x26f43c98885142632541c08a550622282c18dc7f507f222ca188c009000e001402e8085003629341c189bd07022954170915f070e27ac8a28a630f26221450e89131432440c5298e1d125611fc4ed842d086a225c5388259906e237a00dc0050012001c00d8017228a298c8af825919960c440028009000e45ba12cc259090a001400480070036005c07f831b141629e43a1889718cb17044384485800a0024003801b002e096463283e107c626bc8578005000e002407f801b002e0c6c505889b1452267c23a830d010a27ac1d98c6914be06d402e823322be29e402d8023000e009c3d3826305ba0bac242828b1b6131a679d88c698cb001400480070036005c12c90af1452267c0028009000e006c00b80ff08ea0c3402e808522be0094011802713d60ecc11987a704c60b7424381b514be3cec8804a67908e1cd218dc475061a021418d8a6714522f62533c085061a11d418d914514c6457c0048007000a332c533831193d622143c8831094cf22ac8a28a630012001c002918d137a43bc6b386492286433a18dd14514c601740048007000a1fa44ed88250e860c6c48bc7a719e50c6e85783b284b300140048007228a298c02e808522be283c1c6838913d626f43c981ff110a284c4bd831307c2457c0048007000a021402e8a0f071a27ac8a28a63071226f43c988851426335c18d8a0b122e443c3f382591189245e8a28e3714c50c6e8af8009000e0014042805d071a27ac8a28a63071226f43c98885142626a44bd8cd703fe2a2c4d784490eae00140048007228a298c54589af07c229e43f388af0fd2299c4ed83d907ae20943a1812d050a1f6c29b8667135a052c89c401ba28a298c042915f00ba002400380050036283c1c6838913d626f43c98243910a284c4bd8d96803702f48a28a63061a03fc042915f0052008c0048007000a11d400d83f3063625ec4ce8a13122e26f41d982e114ba310c52f89d70c9e1ea4898401b817a4514531915f003607fc63280bd0486176a621c4cf18d24582121d15f017a4514531801b03fe31bc4ce893f08ea021418680ff047a0ecc0048007000a133c4eb831712fe2fd46da86891886193c52f9127036a1a2c5058107135a226446388c307c21f9c24382430ead310e00d8475010a0c3407f823d18520eca524c7a90052008c27f863d0a61006e8af8a49122e284c50d8cd30035245e0048007000a0174042839113d608cc8af914514c622143c7879110e6275c27f8c4314e1006e52480bd228a298c5218029004600240038019000a25ec7f790f709a2133c48d89d7122e1eb400d84ff020e14c40da863714bd0c6e1f9820106353cee0048007000a1a2435f91889ca71c1c8934e1d87c6293453c8025004e37161f0833294cf45145318009000e001454587e9135e22944ed432b81f60d4a188c9d70c62450212cd14514c600240038005113a225453387e914150216188915f228a298c02e8a790012001c002808504b20cac5388455069a37144de8e1d13d64664509897b2336228479d8a53151627526e2c311010a1efc899432b810a002400380051c3a449212cc3110012001c0028a0b04b229c4195888b22490cae042832b0f7629aa195c311221e096602e8a7908aa355412c81a10699096602e8a7908aa355444a834b11be0b5c8c8408594ae096452c915f010a1e3c0048007000a37144f5888514260c4402e8e532066443c0048005000e27048a28a63099e335c3c7805d14f211541a680fb1e7a297c1958a0b112a441c46f432b992a317c8a28a6314f200940048007000a009c34d918b1ff20cac05e89d49e7b017422a91450012001c00286ef1e79394e8a28a6314ae096452c84cf22be02143c78009000e00146e289eb110a284c66b831100ba29e4729834d01e6180c32b887314e23cf67828d55113a3cf45054e538012001c00289eb230e0c4212cd15f010a1e3c0048007000a37144f58885142625ec188805d230a45043178009000a001c8cb918f13d6017453c8059069a03ec30181d1221e017453c834b000e001400489d5228a298c02d80591ca6355412c8a529ca722844704259941610a4545849b04b229226e2c7a3010b02144458a6a810b0c448948085231e2932042ca5722be45145318791110a28644b38a1319ae0c440ff8757228a298c0ff8a570f22017453c87e7230e0d341a582210472091c16e8f210946064c0424a95898a1d62188cdc514a6295400380050012463c4ea83e31bea27ac8a28a63152a29648af805d14f20c444eb8e53224646641a6834b142625ec7bf8315149202f4117913d148d448e0038005001237d44f5910f1f5745cc02e4e539f5600a4011914c9b8b3eac53c8029004a008c0048007000a009c729832b13aa0c444eb914f14be448c6e2914d8b6a13ec29751238012001c0028df513d62a5452c8a5522be017453c9199069a286c669914c9b8b017422e845b01090c467d58009000e00146fa89eb152a296452a915f228a298c01180270f22133c4428a13143a335c4898dc51492099413482dd184243dc05e8311148e448c8c94e5380ba29e4729889b22e229c422f834d2337237c47081a1220d45c60038005001237d4892516b8b6e21628a6c05d0012001c00280e301e645ac4e04ea9836a0402729c009000e00146fa89eb221e001400380091416) (ReplayFast.packedGroup 6 0x226c46388c3082229e27f5c8c71196219c43485f70ece0cca7f1c26f0fa53ef62de86430e5d3eae3d38f8984621e1a266c7f3099905867de87130e2e16b40b089269ecb22546778f651d1a3d6a7bbc45911c13d9644a8f5d9086115c46f4f5b957a0034005800f14193d467a78b6f11de2eda7a7c8e711ea2dc279ec2ff0e860bf454782f905f63d5c25c87850f1a1e9c11d4f3b8b7a1ce2785c021003e1d72767c051140e1fda697c81d1a5d3b362e191091b293b16558800d001e002c4e04ec3814e037275ec17901b13ace2948d789d3b0154029845508be108260dc0950122098c443825e800b001460d4e6d800a43ea729c0052165387600290d8837700140dd4805800a20126e2c0051fc536d60028f889a4f00146934cb9800a32e26d8c00521d9364e0028ecc9aff001481b4d7b800a40126b3c0051fd5355600290089a3b00147b24d0b800a3d7203dc00500f533ee0028f5a8cdb00143364079800a01e201ac005006901f6002807c806f001401b4ce1800a3d3a01cc00500712a3e0028a8e99b300147bb480b800a202a64ec0051d8931c60028d0a98df00147614c3f800a3b3a60bc0051e152fb60028ebc97d300146c94bdf800a35ea53cc00519f529c60028c9c94d700146bf4a5f800a31c250fc005143d295e0028bec94ab001460b4065800a0192523c00517d12026002880891830014436803700721e2452b88c1148e21a44378999118e29542948e350bed295643488c1118e2954523899914bd298e2bf84e694bf21bc4098e3514b3139c2fb4a57800a291c4cc8cfb10de23042f9886902f2231a52ac80d148d23060028a4710d226644608d9287970a9c1e54a4790d2291c4614a4d82de053a523c005133221a46c9800500fa1ad4523886f00f200d401c8a4d0e0a185a526c00510d201f436389991d8a43ec20789d50d12291c4fc8c9d141e21bc01a80391d56185c7a78c89186627ac36b8619138216fc1b78ce30f1e3a72524c87713c1291e4348a438d7e230a4edc8db0c2d2616434832e917705dc0e8458b82e205422c4c58b21bd13263a1878c87f70cbc199839d043107de1c1821880bb0fdc45d405b89a213245ef40598f4a14ba012c1fd03ee2f8200cc39119b1002605e8c42800f193c68e40058032017402d80590012001c002802514be162450588f311ee23a45358a0f14e20e3422a918f232a0fec0e89107093e23f42144589804a297c00c858914aa23c44c28a708b1300140048007004a297c00c805d0b1227ac4768a711aaa1c0c883912a8b130174242c7a318950fee02e8a7908a600a607d834c804b00240028007005227ac8878007001200140128a0f00ba0c763778e6c80530024002800700ba009450780278c7230fa012c05d003245145318009000e00140128a0b11ea29ac857863922ca29646708a5713aa0fdc01389bd06d6388a013cd0500b9009600c802514e223bc6158a6a804b22547828cc11f55008e22a8f048033006430c805d005200940118009000e0014013831d13d61884312861d13ae291c52f80f3024613fc30a87270a590c7601380190c3200240038005063a2244889861900ba188c8198a46863b009c00c805d0012001c00283931382188c52489d686231ef44444027800a001c0048019004e005a042d0831845009e30c9140803301740048007000a021400c8a47072627ac013910e848322943a1883b226d009e0028009000e4514531805d010a0064523838513aa0e3c4de81ff071629541c989eb22be1e4c4428a1312f6374c4d7801b88be3c7200cc08500ba006c5268009000e00141c389eb221e006444a801b149a29e401280270666457c0048007000a021402e838713d645145318383137a1e4c4428a1d12260e044168f5111bd006600d8a4d14f200940138dc5000a001c0048a0b0622457c042805d003629341c389eb228a298c1c189bd0f26221450e8913143226d45098c95070229545218019063a276c242824107f6297445987f30ea6162448d8a5718d3270c529c03d1fd23acc28a45898e860174042801b149a0e0c1c0805b0fce20943d2910d14a509060048007000a282c042805d003629341c08a5522be0e1c4f5914514c60e0c4de8793110a284c64a831d13b60b7441288b30fce090452989d68483002400380051416021402e801b149a0e0452a915f070e27ac8a28a63070626f43c988851426325418e89db090a090450c89b514f2016c02c8025004e1d4c7f485150b1231bc00b8333084e22946344c6fa28a298c3f9831122be00240038005010a017400d8a4d070e27ac1c189bd0f2622145098c951486006445a8e530d4a42942d84c698012001c002808500ba006c526838114aa457c1c389eb228a298c1c189bd0f2622145098c95063a276c3a18a7918c912160048007000a282c042805d003629341c08a5522be0e1c4f5914514c60e0c4de8793110a284c64a831d13b61d0c50c896714f2016c02c8025004e22cc3f38825090a0b745298a57007a092c1108333084e229443887dd078a447a529d15f0012001c002808500ba006c526838713d645145318383137a1e4c4428a1b13d20e0452a87a510ba16a42de8a5f036a394c38e4485a28a298c3c98009000e00147b6824713ae08846a24311a2be00240038005010a017400d8a4d070e27ac8a28a630706))) (q (ReplayFast.packedGroup 6 0x39d456687d9178a2b143a6805300ae451454091430bf217cc2e284e6a28b39d43198acca2873e3c66e80d89503004c2e38a809d0f004c06c4e75902e2b5473a8ae511d23a1c34d88b11452273471888171d4e2b5273acbc5158a01d403980771cea32b48278ab50f46222c8a187951c61450e40b8ad506aa0e94558870f1c6338c45645141959a44de34d88b0a133193484c50e78ad6159438e4fcb902e2b5430e862b0c4e2b345588fcb159140e636f9038978b37e48738bc515c227cc7188ab50f2a2b225e2c78f00b21e4c3c88ab5178a2b22873cdf9066e205c56a88f108ea233403a807300ee21cc57087d91ffe27cc71881b5156a2b241bb86292282439c237914315720e1c8a28acd229a44dc2e489e715a227343458dcaa29b016403a807300ee21c456e9139114e0f245148ae515a237b44e68a3ca28b0e1c6485143902e2b54314803d03fe1c3c56685c11d3218cc4f780b1127e041a8a0ce03102e2b54478807500e6014c03b8301060a0be4560904f01b210d483d8e991599439e40b8ad51bf20cdc7ff8e31159218a44f98ab5007a0ddc0da88f10e9a01548a080e3020a24fc4a08c95133e279c89b8add1582439c8369051068208dc55c83e104320cb28a0c03d102e2b5403a807300ee32dc1a9904f044207fc387824b159a258c2e0863313dd44de40b8ad511e23ffc0da9136a27b0db48b64add80b244e45f58add15c9439e40b8ad511e211d4466807500e62b04237906d15720be4873513991362faa89bc81715aa01d403980770b9217045688acd0db6187c34587169d0f1e8c7434add902e2b5403a807300ee22944538add15a21a3c70b511f83be08627a1c26904ce077c10e490392060b8a705c6a30996175a703c0930122014c09581290142037a700c393111d37ee22a88e09b4f251c0814d9b8ba2053445386809a6708341994817902e447c5704c2f946e28d44e68c950bae22c4605c4bf1a652f0e67a8a3c94b30fa445949fb87f211fa485c5530cf910ce3d08bc280b301644858433159a1cec56c8e011592133c4fd8ae100ae448c02c8e071b362b943ec8a5915aa187460588851426335c3aa87e71bf5302e02c8c0b1b362b944fd8ae1185e2af46d38ac51c160dec0758ab09b4f27ec5708d9b15ca369c6d44e0180b2015c39d84332246025c04885350ee614b202cc05913f62b8440bc873102e2ba202cc73b0e863d0c2198acd15b227ec570886b0126024403a807300ee016455891372272048443a8abd071e0e148058ab5209e2b247008e22a27303b460551379816366c57289fb15c2024c0488355185e04840758abc80b3015c39d8433224627ec04b809101fe195c27f8058a2670cc40508beca2630a6423f443390d61cec3ec91310be6015c2198dbd1816028461e513180ae1cec21986311b7910ce39d87d910d617dc56c85ef0e8610ca895c097012213842975129829a0f7271dc7e90ead38ce08c80e09b3727ec5708da9115638ec02a80570e861cec40d403f938600fa60dc695116127ee4fd873b15b127ee4fd874d185218643ec80970122015c3a187a31e86062c6188e3322522ba43be8acd224614bc56484cf0c722b546cd8c670d362b924fdc74d1852015c60d86491b7a27ea60dc74d00ae448c4fdc74d18521d1c719877f0efa27ec60d8ab4a25321ac3248dbd0bed449e8968480a24712dc2754e79829a1a12727c097012a1f9c3f48e4e9b932fd451588b09b7b12dc2734dad812a024c6de4a5990ca372457287d911861ff46e48ae51b5a2b8452c8eab15d1398625b8a6294b337245728dad15c239e43ec80570e8a30a47a18a591b362b3260dc0551d5e087460d4a5990d6192452c4dad9b5237245728ddd10ca025c04a807500e601dc39d8c31105a2b643ec87a710be231c55a87e707c236b45628da71a1239848274dc9812e025402a80571156448c57487430e76206c6e448178dde205a892c4a3089e10a2891c8e711d22b8456a911f8c72242a700c0550e8e1d0c03a828b0fb221941f08e01118e2b92700c86d10ca0f841fb83ef158a2b041eb844f08923802889c095012208cc1c78266a21f024c048807500e601dc0948123073602c482783f71b7d2f860fc8be0994f03542f94bdd88920e0402f910d02da05cc5ee83d5093622941638ca7065944361c0832ea2130bec17c8b39220f0fa459b510385ea216a6ccc79503fe36647bf4259913a0962846cbcb211943ee00980daa1db229414387e2a1670cc419681792165437e17d832d21b310242058064a19f0bf43a08331065a1dac3b681790afe42ce15a8064a15f0c1c1848a0ca14b0e741cf8042a107170431985eea06f16040be8064a06713fc61e901d0f1635d40768747006d3c5e33e867f114e06440b5814e806716f43d28abd09fe18dc78b8033206e40cc84184eb084a15fc85290af1eb61bc439881930c2942be41786ed0b4d4296418878b05922172841cabd0f4a13fc31b85bd1e2e40cc81b85c1187a398c0d086ed1eb6361c50680a10be540de0198abd0f4a13fc31b85bd1e2e40cc2be8d6f0d8230f4731806503421bb47ad82e71ad900ce55e87a509fe18dc2de8f17206614cc39d905d1a6a1e244188f5b0de2185407880f7008608b40195033802a172c25b8d750c1e1e244188e52a013401444d86c518de29e420788c4a00b) (q (ReplayFast.packedGroup 6 0x221c32a82171819015e0c58ad90f5e015c61b8ac512be349455840579bf2205c56a8997159a1a6c0c58ad900b201d40398077209e384c02b8ab10c3e02f4086876d097e3f6402c8df91c26062c56c8ab500ae2ac44cb8acd00ee01d4039904f021a1db484083ef15820c1c180899904763c6a086c18b1c49015e03b807500e6413c4cb8acd102e2b5434d810d158a0174514897d00ad04361d28dba80bb23dc02e4057932e014c06f8df900ee01d4039904f156a2b3440b8ad50d36015c45586d5012602447018abd06b236ec1d28ac511ee0fdc02e89391fde0c4c18a81f5016e04343208122821b28b44f48abd03162b6440b8ad514e6025c04880871482038c089810d086e10e42178ac1060e2664253890117c62f446e385ab1bfa1c4c30d8ac909aa13dc2964dfd90d221bc40b8ad500ea01cc03b86d70db2183c56884b90cf937e64cb805303162b6469580df1bf23c645624df980ee01d40398d2b209e062c56c87b7132e2b3440b8ad511ee0fdc5ec8a2912fa37e41aa83a722da2ac26fcc09501260244134826703e60c6418980bd06ae2ac455e83470241376669583a3186136ee3208e069a57062c56c87b7012a02446ec49f381aa0e6c1984997932e062c56c87a1191e2b844cb89f31b76062c56c87a100b234aa4f9cae9132e21cc57089f31bf137661098dd89bc70fbc4594dc3874e223a626c8a110e1265e0c58ad9156a265c3c78dc315c21e5c56484ff2255265e6e1818b15b201646f185c1132e313418182f91be3136c6f3c79b1f75265e5708ab500b221c44cb889f1b51265e40b8ad511e601d4039807715a21a3c4588a2919963f2c442837d06e60de44398ab115722b144cb8ae89bc7370c72d4ddd8f361e1a6e1c6331b8537460588cd3020d370e0c58c3b15b136e60588e98978b37c4574418b978a2ba46f8818a9a1312e47ab4cc783c20862512c40d1191265e0798cf8858b03542fb418f850e1f720c5cbc515d23774570818f15622f1457480950126062c5728a25058a0e5c6e184a2858b063c5588d09102e2b544798997158a0b1455a8379110a284c43a8c9511662af48848385198d342640b8ad50c3218743ec8acd01aa42aa62ac5c918a90b160c78ab107360b141b18abd05f2063c558823301e60d3a162c18f15620b1440b8ad511e6342444242c5902e2b5431382c5159134260c78ab10736205c56a88f3132e284c64a8a5915820bec663c18f1562205c56a88b311620f8434d90ff1599289640b8ad515ca23cc4cb8bc515d201d40398077209e331c6848ac507ee36e45128a129b73205c56a88f31b0a2ad40c78ab1110a186443a8e91221d36161fb90ef1a5b28a44594d09978a2ba40c78ab118620e2c6dc4c31812a024c02a8053224a12920c5c18b15c12b76115834a888f004406f42c58736205c56a80930c32187478980d51599062e40b8ad5178a2ba461887a51592189c04a8097105a217c3f387a7156a225446f8de30fb2231c2238a1319ae1d546d98757097e2b340c585ef10de0b12223c81715aa2b742238ac511f20de44424add9d3a36e24cbcbc51c9e2ba24afc81715aa23dc0da82fb05f22b0455e83e906c210bc89388b2857f120424382bf05c5111e44a8d08831f063c56487a5088d1c462e685cb1331111e0c78ac9178a2ba4416805919d9089648489350185063e5e28ae91be22b844168225102e2b54314818f012e025443087a7156a0df401e84471b72025404b8bc515d220b443087a7156a217c3f38df115c208943ab87551b6607fc25f8acd15720be4162c5c10589111e5e28ae9102e2b544fb8bf512d22864125888503fe23e44798e3f15722b1420b8ae4858b1f645e28ae90bde3b9c0c54225978a2ba43c88df115c1063e0c78abd0442016411287870f463962112cbc5105a2ba20c7cbc515d220b40c78ae1044201643d18786831f37f456482210fb22f1457480ff102e2b5402c807500e6014c03b87912286063c112886f05f23134182904f01b21c3c56685f7105a12c43c64225978a2ba41128ac508aa37f4564818f007a450c3c8881715aa18a4110805906a6038c162893f1366284c08288850e22145c4168d2c858b063c03b807500e608945628221178a2ba422a834b0702413c8a187d912f60b1478e8ac0858b07fc5e28ae915160c4c57283e1058908966fe8ac9031e00f45e28ae922861e4440b8ad50c5208843ec81b511f239fc5098a1b143a25ec6698913020a038c1128353085a117c2408ac107c20fa457282c5912a231a112c07500e601dc17c8301209e3dfc560418f84421d3404a809100aa2ad40c782f9060608746e8418f956a08845e28ae9031e2b1422a8d84831f01dc03a8073156a45348278bc515d2450c6fe8ac90f220cdc40b8ad50c5208840da88f91cfe284c50d8a1d19ae32544bd8cd313d2244c8a7835301c604146f38add058a08944ad895f12e6265c734818f088e0f8c6e984871bb60b8a734c791102e2b540438a410e36158c287891d04021d6256ecbc515d2453c40b8ad5036a01d4039805500a641ac2408ac107c222841ec8e6902a2172456e514f902e2b54216845f20d62b028a6c221012a02441c191458f4e099a8a1c35506fa0dec1ba8ab5158a2ae422a82f91da137f602c8bc515d208846a2c82d1a892f165e28dfc9ceb101c4654bc59d4a) (ReplayFast.packedGroup 6 0x3f4e029800f208534ae029834f0f1234ac3c34fcb814203f2787c1a31e1d3eae2f985f70c86139a7d1c0530d7a1b040324f798d661a127b6c7e30fb60b4c1444f6180a60034005800f135d3d7e3ed87e10e963d6616882889eaf3d445d94aa580a6138481787690eda2a942c082b300c9340e1d18d029eab166c25c85549e3f00542a7828a986b1eb461a4f1b81f20d4a756c2071ec13aa642188e49bfb06646fe4e9d82e6073a748c4fb0c1d3a3e3df8f789cd30da458f4e6188ce11948274e5d839a1cda0c4c6670cc206248aa4e5b8f7e218a391c72309413966029885b10b20bcc2dd8c6f14be232a727c0f700f138fe0cf80ae9c6333d44584e2d8b26415a712c2a305ed386643b8b1e9c27014c39381cb182e217a4e5c9cb13c9381e11682649c0b08e43c34e0380be1b526fec0a9029d37e602988e11a5623726f7c361085e2ba26f6c053001638726f4cefd170a1a545c84de181e218426efc61f222d376605e836d1d5107560e981d502e601040934dbb88ca20fa6d6c3e316dd36a63808d7f907a237241fc83f11bd359e029800d001e002c5054d4d8a6214cc2bb84ea9a57067c2d14ce783fe3f52671c04104d1336616b871095cb03ec308471180a61c42387c3710e1d2b863ce8ae4953b18ac57048078fda201a367c30515391b2e36580610d9d1c3e3ca870e804b007c012405b803e016a659c8f1212d30c64789050978b23dc82c4ae991ee414a48fc08b123d2b9682e901895c30dec671493986d624e256cc80f21992b562e08d7e959b23c48364ac98c363f4a562c5a51eb12b063cb8f6c8cdb19bc3364abd90d6336255cc8311f552ad64758e7c95631d1c7af4a7591423ab2539c74b21d929764518f1e830f18bc856409f830e027a520c73f1f451d86167901487971d8473041ed83da0f2a4ccc0a921c1265e029800d0016003c507495f9a9a23fa48cc4fd1ea923fe029800b001e0034547488783420d4a40bc23316311f660298ce68e2300346b345ab928e274a2c4c38108aa0d2a25ac82d20b910e634d89ca886f2264774418b87ee04361ab8312812f3c6c2724095896a170427240938f6643c2048c30710e101560d68dde80a701546f78ae100a62b946d487d900aa37aa029ce8f00a501de2fe888880eb00f41bb824e80e70be40798385069d017600880d880ab062c56c87e7101a015202cc03d1966389a02acae500a7014c02e818b15b2015457080578f5e30da02ac05300ba025404988fe80a701744cb8acd102e2b5434d818b15b2025c0488ac511ee01cc03a8a29139a332c0298ae10c3a22143c785d7097e318455a87971bc22b22029c075145e244c51689e9145225044e68073102e2b5456288f700ba015c4cb8acd0d3622ac0c58ad900ee08340868abd070e34ac55a8ac503162b6440b8ad500b2015402987111c5a3ffc4388ac90c3e06d401e8107020a37b40718427079232da086c18b15b201744558997102e2b54566869b00ae2b1447b807300ea28a44e68a2d13d228bc4898077041a016438888711bd2205c56a88f703162b644508ac1085e414c55880a78f5e021e320888880ef34ac55a8ac5159a205c56a805914e6021c02a8053148201dc1f08427021a21c40538331073e2ac430f81b514ba17642eb871d0e2e120416f82e10176158448d8588814f2b340c58ad9102e2b5402980b1064a029c2ec80db0c3629d4564410d879222845748877157a0e1c65b8e19066101de566881715aa0cb4199839f01622ac430f85d880eb205c56a8ac511ee265c8a0407380ba2b140c58ad900e62b841bc8ab504262462039cac51a562ad41bb835f1ffd017602e807700ea01cc827818b15b20254048810d15c20dcc1ae836f156a2af456287a11b1d043603b807500e6413c4cb810d15620db41ad8ac508722af2086c3551b75017603b807500e6413c4cb8acd102e2b5434d810d15c210dc560805d1f9a2ac43208e0707262af443b8bc480bb01dc03a8073209e265c566881715aa1a6c45589d3139a260c514805d0a5a2b145748dd9156a36b461883e1074a4204558452d91d222c221cc18b1f5e2b6221bc10d15c201dc03a8073209e265c566881715aa1a6c1f788b9145227344be881715aa10dc30d8e30886f0fbc18a80b7184607cc7f8881715aa1a6c0c58ad900b229cc0438a410bae12fc3b687b50f6e2b2455a8e0b098640b2086c07700ea01cc8278997159a205c56a869b03162b6402c88f30c3a04345608de3145227344be8ccb0bae308c44284bf03eb07cc3c7876c821b265c566881715aa1874479807700ea01cc827869b03162b6402c88b1145227346658875110a2af4439878f1f9a175c5748ab1097e117c88980f31d763eea02bc05715c2043403b807500e6015c5708e05209e07d45588997159a205c56a861d11e61a6c455818b15b2016402a8053076a0fbc6f18429145227344be8ccb086e0c4c44281f30f1e406c2eb443780ee01d4039904f012a024c048805306aa0d741b78abd158a0c1424d80df068a04820fac1f51c0a2ae20fac997159a205c56a88f306ea02f4052810d9cba2b02052c3ef1b7d015e4cb8acd102e2b5434d807500e601dc02b80110026029418480ab05fe0c14560904f157a0fbc45c8a2912fa04345588113817a0d6c18a410d83162b6402c8093012201540908123074e))))) (q (q (q (ReplayFast.packedGroup 6 0x18643c2878f01c62c74582901d0f362e04542803d0162433408185931286259c126824b05ba07cc859885e8e5b219c8e18b1d05f201fc07d8c8306a63aec664861716e20884277850509fe1dec3c189e1170247a47a888f9174a47ac394872d0b760694736813b23db29e446551eb90c2216415782f6a3d300f43cb861906fa39fc50c8967136a093428b82dd0b5221828f3c70301f6119c03f8ebb0f0646bc30b85cd00f14796638885c9ef73dec233870323a720b447151c385f20e0c7684f7b9ef6474c23291c30dde47848f191af0c2e21ac2e6882d151d478e2828507001600e28f0c2370e8e00344208f28a3b705d40e74773a22623fc3b9886b0c2d3dee8e191d308ca3dec41691dc9ef7470c17c91d323b60d3c1aa8cf908ca477c22f842d1a521b5c46d88d90e021be47bd911321d2002c7b08997001a3b14568878f23122a74505868b2326005a8efc82d23ba1c047bd90e911f2265a8eec8dd22a2219430b850711fd476e3ec88410e0245448e851d9908247028e9c2f923860d4c8e9823923af1c0438851d58d1e2a728e9c2f923860d4c11c87111082239443391d1847235ec30b51cf8136039a8e6c83319b115062a085a70aee12f2800ccb5077a1a24800518987d22ba48c4899ca397010c29951c381f246b48e191c50f1a141c3068ded08ca238a8e4c06509c617ba8e3cde9116947163a387450069470e8d680f9069208e470e91c18e02238a5f6cbed01b6017c10c51bf992a3bc266ac37d007a221466a8102a37b251c5174d0786fa00f46838884a3771e1c11c895ea3731e9c3c54d2981e634a28dbc6471f4617ca8dac20d066146ce11c8465069546b642088431bd934a68d68d29070a0be41a7834d047208dc23380370fb2140c8d751b1808e04a28d7cf7b0b96185a8d6c38505f203ac1a7834d1a52119c3ec84650b9a35ec38086169a5334a41c282f910e62d7c7db807301e608e41198237220a00dc2e680c7201602bc023819b0242355423781c702a544164398233163a08e40798aab15ce129c3a285050b96322480586130c2e2e3c5c086190c761b5c0d18797174a1f646aa85a51ea62e6c6ba84bf0d16175c4e489cf134e2fd43319067026a1e6c5d584ed0eb215740124d29870a0be443991af1f6e01cc0798239046608dc224845d0fb235546bd91ad163a2dc45cd8c89171e44144f087450b96402c30986171702186431d8f530f2e2e9425f88f90d1634a42eb510580e60e1417c8fb708ba08e46bd8449046603cc2e680c72016184c30b80af008e18ec0a09104a35f0e1417c845f1f6d46b61aa8b1d1f6e0de42248b70a35718bc5a05159904245628d4c38b1985469e22c88dea34b29d446f88331bd9468e068832ea34308cc1a74413882a104c032519f81a601928cec5c31b2a19f40a2854b00c945f60d3917ca33711fc66f8312a33318cc73b5197912a3c128cac391111d0da61b48af306c62bba1b4c37b06d22ce2875c73921d61cba8c9cbe922e64642668c64919a133ae47b8ceaa323231446186c71cd9463e62d8a8aa31b0a9c146518b840e1db28c4cc9518a5461e102832ca30b231c4619173902639b28b6c86722da20d4419800d229311648a45171850600328b7c6bf1bd545b6433915111be068c3798457001945564378209083a0cca2f2c5e5083a107c8aa45e590de219c199916d0bca06ec464516d90de035c1995165880a100c03244118822103c032515f8a72249a8aac86b00ca3d8e0dd8f62a29f40145f4840f19394536224834aa2630a7c8984609853618228a1c15100ca066c207827b07ad45061aa83311f0144de2de86370c2614cc0768042a25721ac5eb503797421a2c5cb405380a640da852c053214942ce02990b2a1bf014c86f500980a64022802c0532009433e02990ce9cdb014c7364e5380a6394a70ec0531c3906ee02981ba900b014c4024dc580a637126dac0531b69349e0298d269973014c65c4d9380a6364a6bdc0531af535560298d549a3b014c68e4d0b80a6342a67dc05319f50036029800c8017014c005400f80a6003a7bdc0531ef532760298c9c98e3014c6384ec980a63b22637c05318dd30fe0298c3e982f014c60b4e3580a638d2519c05314652fa60298be897bf014c5ef4a7980a629e2538c05314e129ae0298a6a94bf014c52f4a1f80a6287a52bc05314ad29560298a548087014c021404580a601122d1c0530b4501960298064948f014c523480980a620222c5c3dd07ae066c2c5512586260c5c3ac81650ad2247288bc7a5105e13f43c5511380a61c44005800f001a00e43c54d45905a35143c284fd0fb1386e1c78e1aa21f225c3fe87e0a213014c35b86b300c943c62e086350be943be43785c50b8e0cc41028034800b035400250ed912a22645cd50e190ea089a86cc2b10439433605080350c1e12f42f584ed00c2036a856c05304be30d402250ab8e8e1d144f5509780a639b4462906d85660cca820c053001e4102707c5a10b4a383a82cc8a30fb5415e02990570e061c04005505780a61c0c380800d1ef627aa829c8df19b20d4a828c57f0b0217da822c053042643c43b6857f2165410e02990d8800b014c87f8331000a0ac40be8426a05b0ad41598334a0332f148968a58a02b1a6c70b4fff827602ba7f8c05311be237467781a308ca41127ecc8e9226d) (q (ReplayFast.packedGroup 6 0x286450d896719a616b45c0803d1a0e09340838105052e026e04d82248b5b1d1461e8529171e3d4c34588ff0a831bec5cd447790e634a47bd8b0500e2068c23b87d90dda2e943158349047235545cd82330086165c19e81db067210b436b8aab15ce29bc17c88790c2615046ba878513c21d0c39d8a85150e2ec45d58f6901622e3c32b868b0a5e176454e84bf139a2dc4633844903e62d7c19683e11f59150643986ed10f21dd43cd87a50cae2a1c54289e10bd63d4a23bc8731ef601c40ed8339034610b436b8d29160a0be4186878d0f16219443587450e761e3c4f08bab013203e46748613069e2c741aa838116e21e9423b8b811cfe00f45098a19143a335c4b389130536089437685410596002a112cb81160a39fc50d89e919a618645738a6f10f22e9432b81b5153a174c083856302ce08922a0c62f0e4a2e3c42f87e71b6511de5b88f5111f22e9438f918486f745cc46343398346169416c82bd8016003c4f041db80e208dc3a381db19d2470c306824f81861e320edc8731ef61d1c11b80711a522c1417c8b1d013e076c5c0862d007a093c27785070c0218343038353069e068c00682d103e207cc106832717560af44fa89b70a2a12fc26790f2857b1d6461084bf21e5093e3a382370f1a030c75d81a12165076e27f87a51b41030e2d281a305b2003204fc78f0f2e368427f8b8080e321cc7bd8d290a82212c28384ff1702076c23b8b1d0f2e3dec439884b09fe2e046948b050a82141c0ed8477163a00f43a3823703b231145b8837b0c5a13bc422842d15ce29bc17c8875110a284c50c8a1d19ae26344b389b51226030c28a85170536038c2b085a90c12060422e8b5f00e207c413583c30776027c0ae833880e318b44428a1912ce00f40ec887315562b9c0f9820d1a0e093c5d582bd21c2133c4b08b8f00e231e42d68ba48c1321cc3a385070b46003416582d103e207cc1068bab0b6339343ab44778e8e08dc1c18ce9040a067c6f682cb2159030e1bd862d110a28744898a1b19a628644da896715562b9c537830d007a335428a8517020a02c425f8561035e06d45d2829b1b8e242449a80c3016a36945c740c397c6130c061429b8c120b8412741db90e634a47bd8b050a82212c2838c4516e20dec27f8b810c5a14142778845085a2aac5738a6f05f221d443c89e1013203e42e68ce90c222c743cb803d110a284c50c8a1b143a26344b389b519a627a448985150a2e12fc2b08cff171e195c26784c30e0e2eac74580e700ea335408280b1015e04b40cd83d323c62d7c15c83bd07ca11dc6e3895b1f65039e0d7902080eb00f4073847f049a01d414d81da81cf0b846e38051126e271c073806f0b6133fe01e85cd15562b9c537862f019e2e942fb81b5212616b43448105020e1c5c24082e105be06340b28926909715044398f7b17ca212c4f085cb23ed212e4398d291ef6348c5b888450a8208dc3a38da10f1a364c30b86150b821e6c4398b0506f61e3c30c88851426317c5c782d910f22eac3d2882f10962e0432b800d099e065467f85d69b2746442a04d2390e63dec2a082f90702114c8f84be581f2173430b495984d62f92422c54110e63dec17c8845163a0e0c1198ce901f247143d38d2a908b21cc7bd854123ea21fc43e887b1a522c1417c88450e76256427785070a0a13fc5c0803d188a2dc447c8ba50f3620343b4876b097e07cc10682150a2a278463789b901f2232c4b483231a46092a4acd1f70b9a172c4f0879b1b4121164398f7b0a8247d4694895923ee21ac43385cd0b96278411b8da10f1a364c42288c29b270be48fa91f70b9a172c4f082371b2646441a7838116e223e45d286c518de036c8aa51f78c2e46460cf917c9b270be42e08e77193a185c2f4841d067e0cba4accf7b10e62eac2a091f510fa21ec6948b050a0e43b45c789590d7e2e9447c8b71188b114c8fb49599ef621cc6948b0510f621f42a091f5175643b45c785c109fe2e0401e850509de10b45558ae71b262e6c62284bf14c6145446589b323220f2444b8b5f12b22ec2622c50505f217bc2fb86050c5e033c5d289e111f208dc6228b7092b3263466b87590eaa1f9c3f588cb07c20ef41dd8131026a1f244ac8024a1db21cc27f8b81007a13bc5558ae7099e14544d98cd718be36cc61085d70bb61f9c34481670ad602d4461802521da225c4ac853d176131e62e08c78a3ef1f6417c838108a237b41a751f585f23d441c0845308a247c428391f3801a478a8f8d17d0c2e0d3c2e685cb23df08dc4f0517d81f20d24859872da38a1e322a0c8731ef60be42a0872d22fa03e48e2887101f2471407d85cb13c208dc8f4d0b30f1945f675d8617219b17342e589e08e5b0be4282872d06a63aec3c089e10b9a21c2396c2f901f2182c8e288708a8321cc6948f7b160a0be4433872d0a8243343c190b306a5433630b90b3905e20c46f6454190e63dec6948b050e5a21948e18b1d06fa0be42a0835306961e343c380e3070213bc30284ff0f1e2dc45c0862d007a42cc7a888f9174a1e6c5d590cd171e061c35f8e9d0e6543362678515136626e462f89470bae45f408250b3807a18b43c7886706fa221466a8a19016226d428a84bf0bea2e3c267879b175515064338b050e5a474411c8ded10ca35ec11b80f913c215041a0822123862c741be82f90c1e) (ReplayFast.packedGroup 6 0x30f473180fb01f21bb46f691c504720a5e3d2878880b321cc02c8b1d04660a5c1938343176e23cc5d2862f0f4e0bd46c78fcf008a30d423dcc3d08f303e48e24343864e0e2411987a714e22194434833b9a5636da193cb711ea223e40c38ba4852f21cc02c8b1d046621fc0388b35171e076c806810113c203e40578f1b234204b4216838f07122c145b88f51017a23e45d2900916be0f8c823410190e640345c782330e8e30d40808bab049f1e840eec2071819040643982330e8e30d45c0887f10fa01c459a84cf03ba038c0798b05017a176c4e989471306040418a81a707c211e45b8838918f50776439874710fe21f40388b3523423aec1c78389160a2dc405e85db13a61e9c4c18da119e60c5476483e316bd076e119874502cb141408fc7a70f11016643f887d10f601c44398b35047a016407180f301f603e48e28b050086047c1108349068208e411b87111af627840b28bab1be22e3c05e81db097a167c7d041db897e13542ed8b8113a600f46d34165894e2aac5738a6f03fe076c66b897b0eb21d5c1898317097e15a4456829f02ca02cc25e8dc7176e153c5f18bb103ba44e41388b5e83b724fc4b1824b048e00f416e8b8103922e3c05e8101034e11ec2518b708393398c31885971aed047e439805901e62c1407c91c501f6038c43f887d10f62aac0388b3514de42cc3c68787203a13bc28385050c0a1e6c5c08ded13c22eac01e82b903b207fc0048b8f206202cc4f789631366092c28a90e1098a379202cc23d00e221cc43c805910da21a41828303201a141430b861303b61e343c4833906a2093c1d9811f0391093e2d2838b049e1bc4418800e849f21e45d288f3052e2eda0edd00d0a0a0c0c434886d06760d0c11c8e53174a23e44798b71176e3e1c52f880b093d016611e887300e221e402c81db049e2dc41d988f9069e2e9411c82371ca6327c4f0424f864e08dc3a38ebb08a611440068507049e185a193c873047a01640ed8b0510fe01c459a89e10e8a141430b8613064e0d4c11082391ca62e942558c3d0f4a2e3c69a800f0df62e6c3458fd503e607fc78a8baa895721cc5d288f3176e14143a28b0510fe21ec43c8b810cae00f45388db5113208947a984bd0bee15cc2ac4225897e136c112432790e614143a28b0510fe21ec0388b3510f2114c2288339001e35d43c68f530dda167411084bf0a52195c5c08a41007a08965d581ff19e2092a0edc8732016011c0e491a907162d7c1a6834f220a47ba0e4cb711ea223e45d2863b0c22184c09186ed0de214140e4872713c229e475d800d018601d6165885e80b308f44398011015e0164805804700ea2dc447c8ba50c76336c3088613024606748f181c90472054c22d8f1a80eb0e2c112834e80b3004411e887300e201d402c8f1b069e066c224848908a2002c8f18be506721bb437b878d174a054c43288f302e2231c5db405990e601c411e801100ea2c14009887f10fa21ec59a8221044a0cf40ed86170c22474427f87830ef61e0409d8b81064e31e45c780bd00b2310c23bc1f3181a2eaa193c879174a195c4798bb714f2216c1798493193a232a0edc239002221e40ce8e531aaa002c6bd8ba51d72165c2d2861311e62edc0ed815314f2226c42c829794e21e9432b41db82e205bc46581db0941089611c834d1986066c3ec8d5523a235ec2d281531ca605c40b7816b174a12944798bb71196076e429878501372194463407590f22dc41d988f9069a0d3c5d2819b0472394c8e8407190e60be46948f7b160a01c436b81db219a026c27785070c02183428284ff19c233a45c08b1d0c5a1e5c01e837d044a10b40d18c450fb2478c5b8834f08b60a5c5d286e500ea3d4419380af030e054c5c7817102de43b4465880d17550c9e43984ff17021e5c31680cf064e032c5c78a7921da3f9c5d5407590e62e6c5af837d007a1e5c316809915562b9c53788751cfe284c50c8a1b143a26344d48967136a334c48985150a2e0a6c2b08477015e02c40678cd5020e2e3c0d784c300e911de2b0812d02a60f0c33481570956161c6e389bb17c609c429f42978c5a23e40da8a9d1cfe1a2450c8a1b136a334c28a8107097e02c42ea85f1171d08963068ce9163a0df427f8b81007a1e5c3168505219a180467082f906a6320c11c8e5316e235ec5d288f9036a067473f80af1ba2286a04dc8731ef6076c86680710dae34a458282f9061a11dc8e18b1d044a278407c8f1b0c26320c11082391ca618645b88ba511f206d404d8c3d171e0a5c005819d0df602bc5cd80b10d1644542ec42978dae1bdc2d28b9b20ba1a2c7b48a9c844b3dec43981db219a11dc8e18b1d00e234a417c8745044a038c0d085ad17020a5c6f686ed0b3a16947a9878d1aea0d043048a85174a1e5c582862d0162335447c88f316e22edc662817303a118265208765226516b6038822503421d14126800f052f08e48f4424d8e8a169480e422590e63dec3a281db219a11dc8e18b1d00e21b5c6948b0505f20c341a986131906088411c861916e2394c5d288f9036a08946ba85a5001e1bec5cd809b187a2e3c3458a9d0e2e3da44f284d5135212f429b866081372c145d281b511f218641be8b810f2e00f473f8d07143628746698913020e04146ed809a844b2c145d281b511f21864110837d0dae1e3c3bc8a9d110a))) (q (ReplayFast.packedGroup 6 0x12ac2a0ccd90f1112ae5378ae7124228146e389490dae2aac0c086fb17361a2c73e90230cc61fe47c6813682d321cc30b8071013621e40b444338e7610ca244c7a10f1105a639d879b0f1236843c282390466394c19c83b30d9e27847dd84d509b6195a04dc05900e221cc59a887902d2026c1108239046608dc58e8373091212ac2a08d351bee1e1438888711b5e03ec2298b050c26185c1a686191ca6067437d8ba50b0e3eec2d6865709b617ac05789e08b5b2e6c59a8c3d09aa2e3c4f0868b015e3f5471981f300be05e47f38ec7101a22a22c3c07110e62cd458e837317563da428b88851702284c61e897b1b2e2e3a2a0c873013608cc58e822100b205a43c787a50f362e045d585170c3218b430980f31609145e0388873166a07fc1b988851a0e284c5828cd701e632246108b8e895701c44398b35013608cc58e8373046e088402c81690e8a1cec3bf877513c22eac7b480f903fe184c30c88851426286466b89670eae091c3f382dd10b51226439809b04662c7411b823900b205a40388b3510da21a4180900d068e2d7c30986170c32394c5d284891a6a12ac2a0871089130dcc439878f0f3622145d58a1319ae25ec24444ab90e62c742558f690f2e3eec26a8b80895721cc59a8b1d06e622145098cd718be25ec2448bab1f7612fc26d8dcf171d12260ff875715160c4c3f38bb706770f84462409b80b205a40388873166a21e404d886d10d20c0c3c4878d0f1e1e943d3879b109a20bc4188825163a2eac15e8bb106e603ec22986130c2e0d4430c86f1032e0e2c44286570942284c53883e1192a241c5db409b82d221cc141843706760af4228883101361cb41a9433b90e605a4141843706760e2c5828389163a0d540388b35105e445c3c5878d17021e3c3cd87451cfe2eac03e8a1303fe3c6c5f28cd7091a165c2d844378e8e1e34417883100190a0e07d845306a505a64398aab15ce01c459a8a6f0a0e141427f900d17020c5c6db8b1d06e61e5c0b4833b06a63c6c1c580e301f638744f08b0521660bb40ec8d870c5a39fc16d879b19aa284c1418bab0166335c4bd8bb103fe2a544038757120a449218bc50708a611448f9416990e613fc5c0879700e22cd41b98505201a13bc11082391af61e043bd8daf160a18b473f803d1a0e28640f981ff136a2eac80d851482cb2eac50984cf21ed03865558ae70bb2176c18b83150d3605a4345805b176e2e6c5d5873b086d0366282878c81370c1411c84511e35016606c805910fa21cc038809b176e3d444798ba501c2037406f900b071607347108179094a0bd402340e18162004400980f9060a0594070805f0956122427f87a5226d12ae1c491a089132e045c78b35163a085c621811717550c9e22483d882cb0c1407c900b071638848d08046813721cc06c8b8f00b202c443f887d00e22cd404d868902f6176406f80e113a6004c07c83052016260c18b81f3022e2eac0ff8b1d071e468208bc73b0f36303204dc87301b22e3c02c80b110fe21f443d8071166a026c58e851711960f840bc831501be03844bf89810022402c5fa8c6b170245842ed8bab097e1cec6f3409b90e6036402c807104661e9c0ed900d020227841938f1b071e0e240708b7102e605e447c88cb174a045c04d8786822f0ce453340d980b202c443f887b00e221cc59a80d916e23d4447c8ba50c5e1afc80485ef16be12fc1f1831512fe2fd40b28b1d0466045c46583438fce20347a241178f4e05e471a842111860ab4158886504c6098461a81170089059659a80b116e22d7c1f1831512fe2fd428b88cb02f210841588fe71c122eaa06cc059016221fc43d807110e62cd40b28ba511e62edc538886510d2061458e84ab07160d0c06c851711963af42448f1a8a2f1f9c4069167175503660bd85e901b2004407c8f1b0c26114c22891e2868729c4432886909560e2c5828185163a287c6da80b1166a088411b8343068230f45c0803d0a2e033453c8587119617a464e861105e63d9c250458794e221941f08a5f062a2b644bf8bab12ce42c228bcb05187a2e0401e8b3501b227840308505044a185c25e8f530ab112ae0c28b1d01622cd419d83431f6e1b3c75e80d902e6127a1a1c23904420d242298c3d0e2235ec5c08d3519121e6c5828bab007a07fc6a4433b869e0d2c07d845122fa141c6f6418584660e243d3833a82cb21cc0b280f3201632241c58e210a0a011c80691a082cb21cc317805900e2061411983890686059480683271b6e0d3c008819f08a20364006817302f61bb43994327a01a0c9a1a1c86d0e8e1d14193c34f01f227820c2c07110e60164193862f016221fc43d8b35163a061443287470e861d1439d89e10b0e2edc35f88c30bde15fc540418590e62c140388059064e2e0458e803d0c5e02c443f887d10f62cd40c2879b175607fc18b903113de25fc071896313662fd43098ac10eae13bc3bb82dd0fce3f0c28b4185963a0c9c5c08b0520be18bc0588b351a6a0d0c3c4878709de06144128bb70956161c2f78fbb0eda082c7d1458797563d248b344ab904a00f405884bf0bda14544d989b919ae25ec4a38f4b062e357c0f981a71fce211c39c4185807a1c1c23a88ab0d7e285c47d85ef16be28ec25f89550a2a26cc4dc897b128e375c6af818502050d0e11c82370e22394c572432789fe) (q (ReplayFast.packedGroup 6 0x162149c5c1110a1d5430c8e38849b22544384101846604043a38168820308cc126809b018611948f191b908ca478c0808841022e236c00786170b82005a126c23310da0c14181811f0f1a210c181830510de21b4119878d17b6210408b878f190231548d786170c26283c4d68079002e1b5c37786351d8a230487491d51acd090e04d80c308ca235c8f1878c844b0ba412f40e180b203843d6823309fe30d46d08bdb0f1621ac061811713b506e63068352835f03bc1a84169905a34c2070c05901c208cc181809b23c21d1c55c4165817a2d348728b6e81c303841828d43023f141401c411781f646b2070c2330ba6016443c809b018611948f1810101c2047a080cbe50e02002a070c74510d608cc04d80c308ca478c8e28ce1069e185c1c786ef0cad030e04d83531e3646b48e280d90069027e312862115e9026e233832a80b301c44398a6f166a2b9c555805910de17042e485cb219a2e3c5cd81d9046e026c1a7835306aa10b4061860709fe0c5c0fa8b8116e22d7c31083e3013e2c74080838f160a02f418a8979130225ec4c589a718d626741dd83bd0bb2176c23f82930cb6197426190a2813f01c44398b3500b2433411b886f01360d4c061831716e2181c0fa8b5f07c613fc5c0834f06aa17045c785cb10ce21ac04f8e23175603847a8880d0f36349c76088c481c32e3c5c08621110a284c4bd81171ba5030e4398059219a08dc437809b069e0d541a981d90b922e6c2e08b8f10d62aac5738071166a29bc3c4878d0f1e030c30a861901c22c1431f838b071e18ec5c08b71163a2e9447c868b110a284c62f897b0bae408c49c8fef0996307a070c87301360164866823710de0d4c435878d0186185430c87890f1e0d3c1aa85c1171e172c0388b35017a03845c08169020210cc0b2888482d321e407f887301360164866823710de0d4c435878d018618542e080e10cae2e040388b35171e02f430c82d9069e0d542e48b9b10ce2c741d98c43050611242478bab001a2d7c2cc91470e6a2edc3628a6a81c321cc02c90cd046e21ac14b409b90e60164866823701f6182c21b405980e221cc59a809b16e20dbc0b480e101e603ec07c8b05238a01641108239046608dc6bd8711163a278430785a50dee1bb46ba8f530dae2e6c5d2878f153a09343458b81171e00f4112405990e601645c084ff03710166070887301f247140798b0501f605a40388b3501362dc402c88790c5a06bc0dc85070a0a37b4806834b15720eca0dcc0e101f2471407d91e8835f03e48e280fb06de0d1419f8d2b0f1e2214509897b035e183c061878c835f141c282824313c103860b4807110e62cd404d8b7106de01645558a6f0c261844283850509fe40345c080e1069e0d4c21681a3018606bc4bf897912f62fd44c5899d14260ce44428e7f0c42189c5828b8f174a336c5cd84ab019227840ec8747001a1e1c22d82d116be07c41f181f3077a12040988183026a1e6c0dc8bab129e2a545f144ab8576061c0d38bb708ef0fdc24043398f1e1e443c3873b175506be43981690c22184c282900d01c20d4c0d1842d069e13fc5c0850700e22cd404d8b7106de016443c824323c6278422d82cb035e2d7c4c7898d07c6374c665899d062a07cc24080b1034e0aec5828045076639fc3c7826285770e3c023812284871d1c006845b05a22d7c7df81f0835f10b4005845b16be0f8c18a8bcf0779038643981690c2613fc5c08505201a18440388b3501362dc41b7805910f208e411982371af6394c58e89e1034606745d2879701320d340578627110a0ecc0588a130192317c4bd80e1171d05a60388873166a026c5b8836f00b221e430c81690a0a13fc3028601201a2e040d78b1d0f2e2214509897b048608e411b8d7b0f021dec4f082bb069a0ecc31a8e11028e2d7c7bf84771ba50aee282900d03ea066c5af8fc5015d090e30c8b3516e20dbc27f8b81163a1e5c4428a1312f6141480686010c0a21e41a78353076607d431a8b5f1efe374c5d5811783e6045a0d7c87302d213fc5c08505201a1804302861900e22cd404d8b7106de01645738a6f047a08cc8d08353071e10b458281f516be0f8c121847f20d612045d281af0c5e2e3c05e831512f226044c58c6b0776176c14982bb0996240a121c3e306de21cc4cf899d12fa332c4c68dd3062a22141de83bb03e602c43c8812d04d62eac057873b03e227820fac5071d92116c22e877282d301c44398b3501362dc402c816901c603cc07c8603160a47140fa8b1d0466047a0fac61906de21cc0fa8b810f2e00f44428cd5143602f46698b8f020a18bc0da8ba483eb18641b788731cc618dc5c78ba5017a376449f8cd318be25ec50d85db1b2e389c44284bf03ea2eaa0b4c61900e221cc59a809b16e20dbc02c861702d22eac19c8b810c7e30f45828b8f09562c747b482428a2f300444244ab8f5a145a19cc87302d22eac30b861909562c743d385168187030c19c4517846636843c58bdb06720d4a255c07110e62cd404d8b7106de01643c88885142625ec66b8879047a07fc7bf851718422d7c1108b8f060232241d9834e82d321cc30b86d70c3201c459a809b16e20dbc02c874d0e7610cc58e81692016322431d8b81171e2e943cb88851426284450d8c5f192a25ec4d489e912723fbc564879b1a6a37dc3c28bb1103a) (ReplayFast.packedGroup 6 0x93643a80590c0e2c7c4398b4b049a2194416872d1692237c4258c770e021c0c0058461166e0f8c21686f9167e1bbc5a086d701321d0c5a2836f02c22d0c0f4877f167a1a3444286270c562cec57787a520651a361f1877f10ea01645418abb149e284c50e8ccb19ae25ec4898fad100e0c5477f906b0d1a3e4a3bfc87500b22a0c55d8a4f0d1618747428fac8e5b0164126874310ea181c58f836f02c22d0c4398b4b03d220b47b783f717b236fc51480b113e225f46658a7d16121e9c3c584ff16761e446d982931679093643a80590c0e2c7c1b78161168621cc5a581e9105a40740b487870f1a2cec584878f0a0a07fc3968b410c4e22145098cd712f630841898f7f167a2cdc2e090af07ee09345a4472d968607a43778c771a3e2d247b78d848c0f21cc43a8059169620b4303877f0d121cb45a086ef18ee23744718b49113e2cfc34a8b3d235631fc8808733033e04247e5477f80b2181c4398875169620b4425878d023e0bf43c3878f06de05845a181e90efe2d043778c7711ba347c4718b4911422d142168b371c2e0fa45148a2313e2262c71d895907751dfe02c887510961e343bf8845167d212e3a387451419211602c8875168621cc5a584ff023e2cec3a382fd0f22189c4428a1318be32546e58b3d0b8209347738b491ede3bc23bfc87310ea01645a5889f0b921dfc08f880b8e8e3cda396c82d0e5a2cfc44f86f918ee2d2434d8b3d0efe047c3a382fd18c91dfe3c691c518a91cb6345868f167a2d2438fc8952325181e1b7887500b221cc5a581e9105a18843c6878b10ca1e3c3d28b3b0c0e1b5c37786f916822cfc3138885142626a432d868b0d1e2cf48c98b488cb70bfc02c85cd10ea2a743318aef025a031c07680ae8c430bfc02c85cd06de21d40b08b4310e62d2c0f484ff16761e4430386d70dde1be4306860116822cfc3138885142626a43108a9d0cc62bbc09680c7015d1886344868b183a2cf2303c05910ea05845a1879106de21cc5a581e918ee2d2421c8aef1cfe284c66b8c950c0e2cf46d98d1f1edd181e17f80590b9a21d45a188731696033c7738b451ede24bc70b44398f2201642e6887501da184430c86350c76221459e8b411426133c21c436f88ea21cc43a8059169620b41aa836f06f20da458f8b090f4e181c3c3878b10ca21ac4368747023e031c07680af06620cbc107816f0c4231dc47283c7084d188637787030c02074c092460780b221d41bc8b0906de2c7c23a836910e62d2c118822d0c0e21ac43687450f02283406380ed015e185c0ce91d68c0f016443a8379161208b411887a706de2c7c23a8369110605845a18873169607a4416901d0f0a2cec8f1811f0e062fec07885cd018e0bfc63b8b370c2202bc5a483e90c6a18ec0a48b3d1bd2471c2678d6a82c321d402c8873169607a4416873b0f361e1c3c2850502c20d541b78379163e2c24822822d05fe28320f4c8f511f22d245a081bd8dde31da0b0c0590e761e6c69a887310ea2d2c416878720ba2cec5418abb149e196c0de86d70dde1c0c37c8b4111fe1f6459f86270572132c4428b491426286c3478c9513d21c5c45888b5035a0a7c0b041bd80b21cec3cd8d3510e621d45a5882d0f0e06f43ec88e2837b01644398875169620b439d879b0f0a14143c3905d08ea21e43038a0d045a07a40ef81bd163e433c606876b0762391c2e088110c6a32e419941bd80b221cc43a8b4b105a417439d879b0f0e1e142828607141a08b402381df17f62cdc63b8b490cb62cec23a8879061a0eac3b58a550fce2f640528a290162332c73f8aef01e206f4090460790ea01644398b4b18ee2d244168bfb166e0fa403f865b0e761e6c3c285050f0e417400885cd01ee08ec30886190c42221458f8a130c0e25ec5a091ab062a18ec59e80bd15dd196e02c887310ea2d2c416873b0f361e142828d350f0e417459d88810f2e2c2455c822d1eb628343818bfb0b9a03dc63b8b370c222d243108b1f0c0e2d048d5863b167a2374577889f228e2cfa310c79b0e76318410982ff181a29542f58ffe8c0f21d402c8873169620b439d879b1a6a2ae47ad8bfb166e1c0c63b8b4907d21e142828787045a2834303897d145222d4675823f0d122cfc59e889f02923652303c87500b221cc5a5882d0e761e6c69a8ab91eb62fec59b870318ee2d241f487850a0a1e1c1168a0d0b9a03dc308905d06260c540f980b10c422394303899d192a1dac3f38bd88c4321a47ff8a548c0f10b47998aef0c6a303214bc30506062302070c73b0f3e2a92038c19d06020f7c78782a705150166070805900e20a5c432886710d2181c304846508ce235c8ee91e10692090a304c8e3022e0d4c8f391d08c0f2194381870111b2235447f80c38e061c0428b8239018621b4181811f0f19030e11c8353018618345584517860a002c11c8f1a852f31cc3808703052e03e4182800b08ca414a14bcc730e021c0c377882d11be3fc422f846508aa398414b83731ec2478470e88ff2226265c8ef873b157a1e3c4df86190a2e3dfa2f8c3ef1bc6175685f83bc8b630c0c03c45ad81e618ec66486151e0a237423385a28b0f18c455244cb912a12ae41a88de891f18c4748433987de1e441ba8e7f1426335c64a897b099a0ff46eb8c2321b62f8214bc46508ce003a080c7ad09f22f6a070c0e10202)))) (q (q (ReplayFast.packedGroup 6 0x286e5dc8bc08cf7240c50d867b1581301617c8d4e958310943418ac115262f9449b4ac1884a2b025f2c5cf0ba201f2560c5c90d0919ee4ac8be503362b04294867b18012a4e007800b152613aa600c8670c1d2f9650d84250cfe240c5f24bf78dee003a5f2c1a310ce1bdc007800b09d214a4670416d814605b25f0c5cf0ba201ea50dc2d90596286c42f4ac189d213b40098a929437149c2bb84ec884f0184031842692b3147c25884e89207240c4ac88a70b862866183890a9207240c4ac8bcf001a0b4416c87d90b862b043a087651da6286c50c8e550cfa003416c860115612f3e0d1819b1b2a19fc4518e549433170c0088a1b14321e0250dc86514352b0616c8ac10a3e2ac2560c01509ce15dc50f4aa5923e2a7601d8a8190ee2d1a4acc903002a256454087410eca2a74006814b034619fc72a854b13592a7618382d5150f0a040f84a81802a29ae3d284e89477172433e4959920625643d88a3a94bb0b6416887dc9477240c4ac8527084a1a0c0068a1f85960b6442f4959802a13a427287410eca01842b889590d07068c0cd867f8cfe219c3414959801a1f644ac82d1143721a40f84959802200343ec814f05a21a1443781f0929f119c232800c9207256448185290a3e253a50cc16d0be5253e37b8e7682db05b40a74903920628644ac894f0eca286a50ed0732331286e2e18081010611cc3a08a1a936724bc5da89b3176d286e18180830102004452e823710e207c4707828d00be053c33f859b0b3e38324a7c081120625642e180150022139c0308571029e253a50cc9590b86227c37e867d0b3e3a4a4b0c5290be5256600a896112b2150c4d640df824e04a40b980de942717243074a118826276e1c0832c92b714a428f860e92b302044818961002a00443d884e500c2053c4ad8081002201840a78958936723cc5d249ad8f62139247dc8fb170d25864818081002200542758061029e10944ac895b8dee1a0a4acc867129f1bdc33f4903914e0c1c48185c3180a1bdc4a7492f92b224bc5d9495991ce23b45d14955872e43fa4a7c903114e170c33e8543002a123c27349398cb63d5a481c903084a172445389378dee19f2497c8e91741247e01d8bb492171d1c43849038e820c1c4538ee891f71a6c5ce48c197b222c45b1869b16cd22b629288858aee1392441c19f03320f7a3f0c8650f46352a3efc7e110ca1f7a440c06100c610a243fc8a51a1521f60ff836b049521ee3d88cfc90eb228c2e7890a835717445fb418d83561c5c0c68104857b003415e484588a2128a3cbc2f522891e4e20e881511891e4617d8fb48f03170c7668e550d091dfe42f8859058e0a8c3d982f68cb73d3c5b688eb1769189e0328413234518861028e068b4f16f46a8458d90e20bf417f8038891321b419844398e7608b4244436f8b9a03dc30b424f8e76093a19cc635194d0a4e31a816101aa17cc2be8c9d1cda0936107833483d3183c308850701e237b20b0c0d521e1042e39d87a10f0d01660988f94807721cc43a8059169620b401d8b390216219467788df234e115c7ad410b90ea01644398b4b00762ce47b28b49105a407459d816123a6356446e8d1f22a211647ad8869168a47742838d350f1a183c3c787a70f3608ec5a18f6f0022077c07e863b021618d45a09141167a23cc2d38a292029058643a805910e62d2c416901d167600ec59c86d70dde1c0c38086f916823d6c59f86270572115c1768ab914ea09645848b370f2e05843cd8fb91ad9058602c8875168a21cc5a58b391eca2d2434788f315062aec5278b431ede385c5148a23145a332c4d38f8d13d2221433090670cc6163438b837d0266247a01dc87310ea01645a5882d03d205841b7824d00760a4c36b86ef0e061c0437c868d16821f6459f8231059e132c5848b490672407421c8b3b0c423bc219cc68f00b221d45a1874310962d147b78e171b0a288c58f89a70cb50a4e126887310ea01645a5882d06720a4c432874711ca1cb616a823a85270ce443a805910e62d2c126882d052608ec16a88e28c43189c64b429390ea01644398b4b105a407459d829318ee2d2401d824d06de05845a181e9046a079c00684390a0e169c5148a59166e228446e45a780b221d44f88ccb1b66221459e86191ced0a4e02c887506722c244398b4b18ee2d2401d824d06de05845a181e9105a01fc5fd823b166e1d1c0f3901d167610e46c28a59163e28a44f88ccb1b6639fc59e8aef01aa0a4a21cc7e71daa3dba19cc87500b221cc5a58c77169200ec126836f02c22d0c0f4882d15062aec52787a7045a169c5fd8b3707d21cb42e680f70c2e184427784ff0f02188430c8b3b163e221421c8a1314362bbc64a8339116613143f38f6f125a2274830472d9096047c3c245a7849a016411682310f4e21d44398b4b18ee2d2401d836f02c22d0c0f4871123c634d46fb886b10da212c5a28f6f0c2e183c0508619110a284c66b8c951c7622cc5ec81f307c20ccc58f403b849a0dbc02c887502c22d0c4398b4b03d220b43c788810f261e445848b3b046213fc67680331bee21ac4258b41168a181c59e868d18ee185c5a480e301da03dc80a8aef0e2228a40da85b5128204142d3803b084a14ba346c70323ad181e7318c3d0e061c046f6424d80b221d40b08b4310e62d2c416824d0f1e1e443c584ff1675) (q (ReplayFast.packedGroup 6 0x2a1c00640ad8f4602b26d2c23906951e062e18da50f02395479bc08102d93cae5e687549e2b0ccc196839f01b502b63cd80ac92c322d44b08b5516423ac45a64e7f92c239fc5904f1181de37b214bc29710e13c3e5a7843516c13bfe3238ca69dd31c446f683509dcf0cc42498332815302a401a4ed5a0222d7a63ec5c918f93b365ae8b550d362d42763c1a11d8d3b2615381f09d8f066433f4ebd8e4e128275ac3ef1c313a4e4518e929d67034c8db4e938aa2460a748c2f907060cb2742c3c1077a0b0413a4e7f87ee2d3273cc16f1e210eae1d581209c8f391c59e4e6191fe2ac45474e4d814200d2723c42f16c538e61d88a849c3b0e541984e118fb60b4c3f1437586ba0dd45774e0f90ee2d0a704c20303e105260a480788b630c142d84df18eaa2f346f14de7841e0cb26f2c59f1ca9374e4348865041207c415383329ba32d3421d8b369b9f128424e8397117536ce0e28f3a9b4f184c0508ce09b2704fc0a48d9300c9369633e8bb90d09364e13e80789aab05b419940ad8b9202b25dcc19d02d9256e438877506a513a64188d50815b256c5dc80751b261e9484784e709d201847bc8f471bfa06740568aa506a608e46aa4d939772256c03a8d929b2b2e84580861f1715364e5528d9310d21bdc37d86030a2e0d4c75d80369b271bdc37d851719c208dc75d860d086d363e43b8b4894272d5c21a8b6892b7256c6bb851f0a52284a6bbd08f09ce15f433e4d5f96ba10d45b7495b977201d4552895b10d2423c27380610afa19fc6fe86170ef60d4a5dcc5c917713546176885e97732ee4294851f1a1527ae01d89ea9773227c84784e70afa2ee23afc75f116a385c75a4d4f88b60c048bc4d4b96860d745964d4997d62a926a1c57d1a631e942764d2990e20c241838ce09a47348c5d18bb311f22dba691cd2316da23dc5d04d2391e623d45b34d0b8df2284a33dc2fb0cf5341e0cf8dec99ff179c7594cfd96b639445984cd5974a2e3c59a8b711bbe2c125fbc6b100c92f96165825e979f05ec0be8332958b0e0c37440758f3601d2508c2f914212a4e1c286e894770be45e749e1833e066c03c8305015d25861f783e916451d7e5ab8cb516d10f1e209832e80eb1d7c0d186f70fb201d41e385e70b8615f44acd0b70c261e948598dbd0f19240e4818ba311e22dba481c8eb11d22d9a3afc0750afa42dc1e383cf8b86179c30743c780ea15f48918d6f12b20f1c0d18bf705aa0b643c643c780ea15f44ac8d6f09da14a42e7860e80eb240c03a88a312c20f3c3af876514ba278426d8a3b078e33f403e8be4878f228c8ce8d9504fe0f1c769884d056d27861e787b113c2068c4b0807511460f3c3af8a5d19b62a4c2d28be493c3258403a83cf19aa278233dd04306650f3e33d8a3b12c22b1467f85c300ea240c1e7852909a633f467043cf8b86228c8478685079e1d0c3f14cff92c2090403a4ac58cf6170c4b080751146240c43a81ab0cfa00d401c908f0a521852549c8a320b21f7c43583cf0d092786451867d0cfe21ac1e787e292c3258454984db120628ec03a88a30ebe29744f08ac517cb1ebc5e049e1914629746ca8be5029e017c7ac8ed3104e278443987af13d52a4e03a88a312c21d7c52e890319fe068c562800f152531562e48c5499ff01d445189610ebe240c43a8a938f622a4a5f2c8a30ba23cac0054a9399b633fc272496197ca240c03a8a931476170c4518d0b1a46004c0058ecd0b4a05b44b08d069a472f944818075152628ec2e18d230a523152691c8a3211e1a140a7806100be36f47b64d07a11a341c2734d0b8b8619f4340908f02da25825f2c90300ea2a4c2e188a305b209e45e5908d00f614a428f85f3014230ca549c8a3084a1a0c13c8a9317ca19f456285a52246341e0318f5e952710944518a93001e1a14275886b19ff018c7b6427985b209e47af48db914e06ac46d867c99fb002c2ce8cf1914e174473c40758f3601d266dc5710966139266ac571096626b2665c413066533161de8b5a992f032c0574c7987c60ef21e6c08308d101d6481867b0b8628ec03a88a70f02053446d867d079a112c224844f0dee2b0615e88771eb50f3633d85c300ea229c4818781029a236c33e83cd14762b0463c847100f612dc640c5c310e131e62e188a717731be433e4ac1914e116c2e18ac110e212dc3198ce095831bdc5dc48db9caa12cc03e451980762d6c5b68ba116020ef428c8c308dd30be4198407580ea19ec51d86e9158211cc37288da979f0e0454246e980ea19ec51d8ac108e6020c16c82cb0dd12b06560867b1476240c2288bcf18f2114437b8633178131e62e18c558dee003c0058ce0979f28ec2e18451179d30763088e771bda03e42808038979f478c8be8616958319ec51d807508de236c16582d901061b943744a3b81022f3a46dc0831caa19fc33d85c300fe05b42f982cb05b2020c31786e98a4e217a03ac67b0b86227c3c0819b02da2b0437e88db0dd2149c03a800f0016053c0308a3a8a4f149c2bb85be958319ec44f8781033605b42e1867d0ae212cc51dc96109cd24de10d82b68cf719ec5608a3b114e109434187bb09d2173c49b800e947710943418a3b0dee2f060058bb98076410251dc8a7084a28ea560c67b114e10944ac890305b20b545f08685029a01ec25b878c9437286c5a3835716d9) (ReplayFast.packedGroup 6 0x1d048724df1914e37c24adc8a512b5286e1868a1a980b0e0460251b585fa46d278fc0831e3d289644d8a2495b31cec56c4053856a014a671c3a119c5121e045808d090d477e04e8e84a3af3c3c5bb8b61164a41ec57a5145a28a2eaa8eac8f11bbd471e4318f210b7d46e65958b2311e22cd2809cb3d163e2d048098aeea36f2e144748b8ea25b32d48968bc4a2f32e3c5b88b3522f22eda748c2131d21433e10690cea35f15f43b451ad8ca6370a700c6531c0146ae4088768a34f46441b08aeca34b0aac43151a3841a30328cec653112543661c3888a9df70bd4133826903be436410e84a505663bea8c8c35706b62bca8c7ca2f122637ba8b3cb631c8e459c59e518396e245cc59a517d856201928bccba522e744f4582516786c22ba28aac5810af2218a8a2cb3517022c743878b04a2832da45ab8b2d17562e1c5ce8afd086a41ea89bc8990f26295c8c2513396ba2e345db8ba316062dbc5998d5f9abe41ea894ce4d150944962678b80a2470aac1568332a22b077c01b51059e56405287bc19f21e7004c07e50ed85560ac425050e986b22cc26bbc45708b235da2eac3e914b210bc2ea50e59032082c3b750e196c62c8c7138af2a163167c2ab50af84262b121e6c081079942b60b78064a1572d0459e8b1f1f9a2bba851c2a9051942362a88a6ca0e706540cf8128878f0e541e34d6788ae11646b3505b85de126a7bcc5d11ef1414e2b98686a08f0fa464a898d14b20eec3f3905a88bf0c0422f4baf86e62a2a22fc45f234a414a46dc8db175d41060408083106611a447150338ebe3b3447d88db0fd229645b1901516cd40c60e58734a0430e8425146f9913e1be446e501b81da00d2808cb67196a2d52315c3e1119518963158625170908a60a6807c844b08a41124fff9c6a230a7fbc64b194d3fc618383dc9fdf0b1c42f4fed8eb2316c0864fd383463fb27e5c2d107b13f1640a841911953f0e8b2844b0941036e00880da9f7f0e54107825e9a7f10b421a844116da34fc5a34fb5811e022c38e4d3f94be0e2469f4add86062b727d9c2f5072a104c24e4bcd900e2f341fe469f8d3e1fcc4584f958812083c17d832c9f2722c46f18ecc9f0f0e847bdc1cd094938fe3a4855314d906ae18481ab1c7e002a7bcc30903553dce22e845b1aed3db60058fd28b0716e42c14f699cda2322709c82b05da112c70984a093f70b844fd4cc7854a331a0c8c4d10fe61d520b5c19102d6073a7b2c5bd0c6e1cba7acc1ff1c7518b627b8038813f027c57b862d16e53116622834c9ea7033c8a540eb81d600d27a6c0d106693d1e1f783ba9e8b0dcc1be8aec864f0c041934d499a922ed278bc55719e13b1e5b9869b16ed1bf637e8c029d2720cc42f4e41881e295a701c45d08b600326f8c309225106ae0a681ab21ea0f64343910917ee05f42b986d48c4f0e5c3134d77801641026a1c301215d2fde3568bf69a6318ec72e4d0b88963fda67fc6b30cf52a060318e02885739041ee82d105150f3e158842a829f173c007814b0d0d01d60a7857d0f3642dc03a83cf0f36350c0a749ad9ec22e1a4accb6d07ee2cc2338cf4d1da90eae02383aa8cdf36bc774466b8e561282275cbb1165e2ad45b54347807200d430a40ada2ca0f6a03ac7a3029e15f403a879b1a6101d60a785e700ea136c25b84b10cde19ac2be8d0b0df62a943098871068e256203ac14f00ea02b42be8671135a13aa338c67119fe19bc3359109150243d41848ce095030c1c13d83de949b2ccc4a9cb7f171a2c6c5d48ba30e1e2c0a481c7a9008d23e65a0869b1679236e7a28b9e8a530f5c163849c8a4f228c6bb44b392062edc5d288f716e1053e3d185290966173c293867d1132227c00a887511b619fc0098f17096201d40a789b3127223e44a98a4c829f14a429384b30b9e19f444c8869002a21d446d867f002612c43c7879b0f4e254c25f814f00be0864540803b16b62ecc5d68ba716621fa46f84d5590d20e0c1974bbf85ea0e2424d4a81949a35524a9cec718f923e625088570e69149e29484b30b9e004c5df852711321a144a98a4d1191149e2948527113e12dc25886f70df6003c4188f530f19149e37c84bf00ea14a45df85cf0966254c25b8d770d0a004c5268f4702d61e6c47c805f09621e9c3728f59010620c42938e9291f3127c1aa878f0f4e247c01d8b5b17662eb45d38b1915021fa41c08755231e2cc2476c8ed176a2db44788ba091db23e447788ed16cd23e65d288f916e13d8659381ff161d2efe37c8bbf0a5135265a3843b16d92efe45384b70b9e35221b3cbbf06c60d9c5864f59801e0bdc7084f5384722a92749c85f05921e32708c5970b4a217a6bbc5cf12a63a4c708800e8a531e8c294495b860e256a543c1b3057d27ae41a8d508a5317243cd80ad114e1e946bb908f12a614a43d38cf113d6139c031821f060e1bdc5434eef860e2a1e3a38a8714d708d4006495b850e0f7a294c0ad114e01d417d8a6b0a5215f42f6910920863bbc33d45298f4602b44538a6b0b860bec03a8f530a5217ac7ac908f19e23d8401a895b1ee53d862e188a705f6242a7afc2fb080225527adcb690fd22daa7acc7651eaf138c33d4f53815a229c53585c30be6033c7a8803b21553d4617d88709e8b1a6c5c44a6b9e8a29aa7a7cf41179a241a7a5c87716793d163b28fe6950f))) (q (ReplayFast.packedGroup 6 0x283e6068fbb042e018c27249f984660e446958ed0938348ec25c923c8dff2fb454246fd829e1bfc0a787a314ea1bf44dec82d2225145e2308ea8829f229c0a78a810e8a1d1c3a185170296068c79745178f4626f46259053137a3904540886d029e1bdc90689c10016116c28b49c18e8e1d148e289f9006e005c03d8a0f14162704616913d209d26f63d18a8110d6053c8298a49195a30dc4458889137a1bdc3018a9e937b1cec3a3874510d6471401b8c25137929268298e410f462a043a187470e8a21b4435814f114e29240a68fc3010620c47e58f171e621e2c3ec8d0c9e63183430080af064a223a78bc95b1e623c5a088c73b10d613fc31e92130c26223c088804294931d1c3a28a491095414e372814e9f8711c450c4d0d859e3432797c07f00f20c2450c4f1b9b0e0032730c7271f8513b62be84ec9be30a8c1454d9b998e0f72540c14f0f4631d45408d870df6003263ec7e71fcd2a060a786fb0f4631d447f8a81151e002c8ad8d0c95031e8c63a8013150131d62d085a50f092a0608f923c943343d41ef46d5859a0b243c3414f9856053a114c27f10021f720a7c8a71c82053c43587470e8628640a68d9b04521a1c54080830a861b5250cc86b248108a6453814d1432366a0a7c7a31a6a053a0d5c78310b9053e114814f1c820c1c3d188ff089a17240d5495b80c23cba114c7a3114e256c63a882f24761e143438503045131d6720814f0f4623fc226819f0296229c0d58687061201e425c8c7c8dab1b54145817d1be12f862cf859b1c19288613d83dc9433414c51041ab914e3d440d5495b8b9e174454748ffa47a1f642d18786829f229c3d18e411e3617249208d351432053c7208f1b0f4623fc54785cf12b62a04915923d001e13e4176883123ed053e7208f1b0f46229c47f8a8f0b9e256c92284b9029e1a1c41881450f0e1b5416485810af22172547c03700721e224adc8a70cfa1a040a5923d097200e247fcf1b114e256c7308825182e23fc547814517c231d2922ce4115021e8c45387890f0a00dc4188cd90b9e0a2c0a58f511e620f6a921c11315f52756007800d13a949063a2874713a948fe5c78b81166a2c7458280091755398678d895b0482003c00680390a831504730523d8f1233643c2523b8b3e166c3c251ad8f7a46b2686c8a71a1948e64f887549a1b0c246864efb8f7a3bec8d68044a46f2e345d48b7f16662c6c0048b02a46b0bdc15182ad07ad48ce159821ca46305cc252522f808a09a28fed1ab0ed215d40324e9786ae37024adce9702963c6c4ad80789d2f01fc04091fc9c6702f418c41d185da11440e84adb8b023a5a54fc8a70612053400580af1f9605e47194a6594ca2a7c56d892693af298454d8ad7124d275601c80350c2d26f66708641002e26f44eb89bf13f2270438789d4a45b0d6c713522b914e020403f814b00f2053c1458573015948360798393241a3eda774c46f1dd148a6175822f04cd489e436835289d71a6c27540918e8202427e5cfcb07b948964318859059a0bda911c8771675390672090050d7629e2910c7e9165d487e07d8dec91b722d445988db0fd223ea275c4eb202a2da44588ab509d61fa4596521da43a2dcc30f8af4a43b186c3148af6a4370e9c690521996aa2e145b38afb16560f8c85c521798622bb290acb6315ee0d8459e51d7a3ae2d3a8a2cb8f228a2e92772c3911dc9484e29884b71a99315637b86fb001a3152908c6bb14ae06ec907c2110ed534e60798d38a41b1f641a7520b806a00dc1a741d1894612740ba81d08dff229c37f52099b1e2eda903ccc704320ac46f84ed9901e3b62902c05f042a29527a5cf4b171d437e3db839d2089410e17d904321be0cbc10a80d100c9480e3b780750ed543d687a828aa2e745cc5db46ff8dfe480623188e0a3ff06c438b4e41914e230c72088c49b871f046e151fd8aa6053a0d5c8a700fe052c34086870ae63cc454086d507ba05ec0d591fd0aae005414551fd8aa60a1c03c437b86f637aa838c73d20e13b8e1d18ee29df70e8c77d8d02a3f72dc485c8b04a3f32da485c8afca3ef21842bdc57b10b547d681e88b0907f115c41f44ab88ca12aa8f9c00b001e00344eb51f1874e3b92001c357021a0c540fc8002a3df2bec4788b04a3d30f8c85c8f7f15d546263dd865511110c2e00980150615450e57d88f715e53de65b188f71709244605f89108357229c0d5415580220552121c8650485315637d8c54818711940614071834601c218dc8eb06353c6e4538f7885270e6c14945278aa6149a6ddc89d1b752f761828f1a906f102c5ee4259906e1be43a1889d04b233bc46e870322851e4e3c98c6f2309360e6238d8314bd450e3ec878d11fe0b443f28a5d0aea3d520d5c14d0355425e47b918882ab450c0aa501991d24062294c44b0a5110ae17d842a983b170460e40c39086030a3b9cded0ee501c603f8070a11b018c84b4f0785f63c1a22fc8a108bd053e453814e8f0317b43c040098c460022127c015049d072627d81c885770aec09242938b820a4a6ecc61f1bb135163d28d449f7f228c846489f85de3efa293c7490a4d1bf644f86fca3c320548624e0d8e8e3832247c5c1091d3f3e31d8fce8b5b1bbc2d64ead8e823ab26d4c89d1b512f7617c8bdc9af708e46bd487f8e9621fa338c3b50ce1469e23a91a6a1cb) (q (ReplayFast.packedGroup 6 0x13d49048aad16e22e3c582861f036a418465a88b116be1f9c7a488a50e8620947a887dd050e4332830cb8f145228b44e689e90bae1c7489285a91c5d2ab63d18c371ce61e8c6928aad208f21dc5774aad8f4634945568c2b09ea03dc89681b510ee2cf47898b3f166e187c38b89e5192a26a445886610fce4184937440ba4f21e8c61b8c2b1a4a1bf4823920908162cdc8b3c87716bd2a7e3d18df70e86228c79c8a9f0071102e259840b16e22d2c92c8b04881739cc2598aad10ee102a823c7a3186e1bf43389279185612cc07b8d251d9a482434d916716c626741f48c9511b61d0c4129046a2cf1a6c8b38af6a4f330ac93a5277970a2f5424d85d6a02340444588e170fce2e7c3a18825114a09043c392550fb941863a18825114a418293acba524e721dc5a05271967221dc5b84d9b85f6226c802840d118a29e45e781711b35441e577887716093b5659c9107169137463ca84cf1e5519c676a86711ba149be7b78b489e933d245db526d97262e643f48b94a49728f42ed921396fe133c5d440f78f4603dc39d8015041a47fe6478ea5181903de07b87a321b237cc51351e58daa35b286fc9cb0e2d424e04182f6992f1894417924a81ef1e8c39d8a8f1a6a424c07b923d0016336427f86d518b247da45bc3e9116d102e5a08b3916962d24577912d166d0dbe20583d481ef17343d1873b1a6a0bfc86f9205186e01fc07b82f706de426464b905d1f724792849c7a30e762a3c2e687870f1220c48f180f72132325c6389092992f0bfc09d8c96a1331bc431c8610a1271cec3d184ff1a6a0bfc86f9205186e3ee4912505b947a32de2d5810686df03dc3c1823b06de068c65b45e18bc217ac4f04ff38dde1cba6eac3e31ba93cb643b8f1396821b6c59f4ce38c66170467180b10be61a244b08e8f9d1e28ba739c8771671338e671899f10ee25f458f8b391ce62cda747c91319c721dc6714dd59fe63752671cb41163e2bbc59c8acd166d2af6344908294430c1c510489f9bce0192316c7bd191d0e9e48f83a7213218521d3c615175625f41d383a507262c745b88b4b03fe3dfc0868b5f07c20fdc5db889b17d1185648f8509224a2e3c5d589cd0c2a227c0ff862c913f27345d58b8f0a12449430a89f1184235a4316cb1d0c43176c05e8ffd160918565c78623160a186c5d2861522a62dc230ac6150a122e3c5d5847513e218848d68b1d03fe35a4610462192fa47ea30ac3f707c62edc8048b5e81bf03cc06f45b998e246ac0324599842a0192298c23318691476406887a89ef1a448ff44f59bd22e645d1868b1719126e90e8b770c462bea1a3cb2d17262e74174c68b1bbd0a9644d88c51186103c63742678e861eac4fc42258a3a13942f59100835748ec2ab40e98e7633cc21984530b4500de02083a105d20bd43cb8ce30e22070401b82b3054a0ac424d863f20e500de020803705ea0e843cb8ce3045a03a40e08065204212940cf8179024103a603080630b72087426f8c71035614ba01bc63f01d20e8402081271e5a031c0e08531006e089430a84f7068d00de07480410742049c06387bf0742010417a85b504ce338c29981df09ea00da298c0411d1e03a479681c100820e8409380c7044a18b402083a101d23cb40e082250a621662112c205044a00322ccc041074203a409380c7157a00dc61a45318b96184a0e3c89f00c903a631f83a100821eb431082e901d237b427e81c70a6614c406a8e4d0b3213549098cec81d31eb41d080410c4218fc074819f038201e478984f901a214cc29885770826416c03242e984620ba413341c78742010478985330a62071c2bb824d88260934032443190d2219476882331a550b7e16f8431212535762e98d5ca4d30bdc16382cb07ad0b36935876901060b349348858a4d71da4790886324d314947dc526783fe319a4eac61101e2275202dc05b0bb549965ad80a51661498e39d8870a24b2e3c8928baaa4c3493c5c5525f86c22c0254cc8011532216a5fbc6b117ee084452a458d8e761632810c1c1204149763d38b189e3b113c78e4f15979e3c5292dc0bd1b8149668c78cb4a4af479c04d4fa190222172312c73b1f4118763128af70c3a2bea0b4c22d02d1275600589d4a4ab079c11d506b970a2d8c593906b15ed494e3a38a84a4a30a94145410b8466042a927cb7d099e2e9a5eacb8517aa2e72926cea905b22372800c3e92001377639d8ddc977b2954108806486c70d8c5de43e587ca246a925c79d0e7648f2924c7430f562922923c49d0946459420982b502ea10a2922c69b12c148ae01d8b6ca31700ec5ad4f898f5a3e22613c82d184d41b63ec88ff216e1e32734c05320d92eee50d8bbb16611ee63dc918a86eb0dd47348aec9e5b0e8479645678e7631322b0c5670ac21c4a6c9c4f9097921d643a867d0d02152c09f8c171b2542ee32390baa41b0bc41078268a3571d04105876aa22706ec03288c905621daa37cc82d0df1126e177849b04a60ada7d4c5af1f51024639d84db012221c41848a8ea1eb2eb45d387e91765414e118810a9f8700ec5d04f8984621e2a798c1b309013c5e17d867b08120a941ee49378606242a147c28f126d3a5e1b58aea9c830fdc74b41d383a605cc0bb85f29a1b179c8d543cba11e1f7c84783cb0fc92fb63268d1a937b1e8c4de4a9f85fe21c2524c83b1f11) (ReplayFast.packedGroup 6 0x184407680f11e36047a762c82d2039386e37788e2921716f43778e1b1fe61cdc03f890a9c3716f445088670c6e1bbc82086110e6e064c0074ded901a024a6e2c1df047535fe06a86471e6900164348867194e05842be80049a870e0c7ca8c9d144916c64d38a2283ab01047e380f31c36065c0ea45a382162f7411984330b46067c1a785050b6134f63818701001d32661d08c989a1f20fc00786f31afd200e39e8803112e3386461876918a315f46934c43a172044c59c4c2d88ce003a612c897118e1b146e24bc1861a0f8c1898bc123d23d825e0d1f9170d2b461e690e28b1715fc2f7442b899e2bd21fdcd0f0bb10aa6206889b118e0fec15486f90d6a053a1fdc40d11362314463858108560bec00883fb1b8a019478380a321190fee02f817b07f50aa6206889b118a231c2c0842b05f6162c1548c9d00ca3c540bd81e107f52b0621688d288570bec206889b118a231c61c81bb103205c45e7820d0855282e0da86290e3926fe20e88c48ac315842eb49978892265a4dec6431a7926be401873d20dd265e6a1835285470a8c13147119012232222fc68b1fa900e63d3882d23ed005e44a8a70801f2f04005c9bd001500363de8c5080172b04242800b001a003c00b863319c1005e006800f0016005c22f8ee9072237b43888c2d1f2e3db48278ec5001a003c0058017017a3cfc01c8ded0e22325c61289bf188647ca22fcded0e2230b482789971f2e3b141b68f3f001e003400586f908be2b444d791471d56282a7a0c6bf1f213ba6007800d0016482c1808ee89e7f18646148bc09e6b1afc2f94ce18b823382789c80d1bd5102e757840a999f18dc66743db8aee15f439a43d587b621a41ea4ee394f2035c0c34ed5971e1a6c5db484ba3ee212c8f54ead81e203b478d80349ce72c945b08c290c822bd470f86f916ea1a2c87c89cd145239f47558b7e8af7479436a88310af538be30681a12479387e5c08b2516c2174c3838af523ae053c5ba868b0db6377a6d8c0bb0bb135c611b86fe9a5b37d41bd8387031933fe3d582f919d211e44fc4cf18e763fd47d24c47808614d260cd007203a03c48594bdd8866141411987a10e7644d40858bdd151e0c0c75d8ead243d2b8620b8c46953f1cbc39b890b82ee073a3afc3911e69193e3278ee28a43171426d85f700a61dba1f3cacf0df22b9a1cfd0a91a59094e7d2850520ba1cec3ce8ae103be094c507439d9bea0e741c3837b185603dc3d18c3707ce0e7c5ce8ba5162640444448a2913e218f46b88259191e1e545cf8bd51e810e7e3af86d7073e37d41ce838718561e8c61b8889105a31cc47188650fc222841e688ff00fe47ac29091f7109716fc03182f6873f0e7c3af86d707ce22ac6fa839d070e0d541bd80f70f4630dc2058b7117562c742e081b5144e18cc7318e7718322e046b484ef01c618a401e8105127e250c64a89b5196a385c28a8b5f176212fc3a18db10be91d7e1f388ab1bea42941ce838706f603dc3d18c37073e1d7c2058b71175617040da884b13ca325465a8e1716be2ba45d8484b8e2e1c6431485a91c5e2e023afc39f06f603dc3d18c370df2212c3af8b9304b2385c5ca475f8f4630dc07b837b1bea0e7c42588890c3220b41ce8ef10fce216c42c85a90e2627944d488b507c219843318537025a242c3af82fb11420f7415192689217227470f484b911218645148a2d139a27a438b81b51d4a323c5b48b611b962d8a1cfcdf5073e0dec07b87a315fa212c4448a291d4a323c30c89cd15ea372c57b484b9bea0e7c1f38b050f46222407b8afd06f6385c57f8d1f0c0237da1f3cdf5073a0e1c45588cd081633446fa8387185649cc3d18c3701ee0dec6fa8387073a22ac466840b07ce242c1cf8c2b19e2212c67f88a5153d33fe3a385c11ea133c62e38a9f15d31d0c4528f50953f411c43b8b391e262cec7b781b50c5247d2425c7a31bea0e741c3884b141b047c80f484b90ee212a485c8770b86229c7a8874505f6242c5068cf1019e481c67f43e79bea0e741c388ab119a102c1cf835518561e8c61b83e70b8649cc54f8ae91e7d2a7e1bd80f70f4630dc458875f0fce37dc3a18825153e12e482c4ae9945e244c82388cd0ce22ba473943e79bea0e1c3d18c37073e0d541bd8c2b24e6411c76a862907ce1b6c5b2912d16a53b565b0912d169d0f9e1f38a2d13d21c5c43b81b516710f9e45588b510ee3b521f2c3e707c9441e5db86db1731437e0da90de9faf3f5c4f35061a22e37b27b5cf6b176d0dee1bd8fa9870e37d237fca8501421bfa1bdceaf06f53d4e47c8b4899e3170c17d88a710e2212c7a9908f19e10dee3d18c8f06f5366e4328780955b1d14258901e86f730ac6cd837b081644dc7a5868b15590dee34486f909ea22541bd4d9b985649e437c8eab09e906362058c290c7a18646fa835501ee366c89b87a31a4a30ac61b927124ea441c7a581b5031a23c45558ae7163a2eac5cd8d691702449401e85d71392273c4e989a717ea26d44a38fe90a2a041c07387090b5e02d433084ad004a30820c6c18d155b2e6c14dc877167d06360da8671031a1b6c38b89e7139a175c43b8e0f099e2cea0c6ca6f15562b9c58e8b5f1ad22e04892803d0bae273c4e98c5f12ce26d44a3891313ca3fa407382df053606347d4440b8f4634940218c2b01ee30dc25992790816)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x219444588c3118a05f4156849300ca15f42bc8e9f04ba489202bc7af00ae22222f3cc511185015e93585250f5e20343b582ab0ed2015c445825d042e0b3400a84931196179c31e8d78a4d714943d7880d0ed60aac3b4864518de232c02b888b04ba124c10b9225002a22b2292c80d0f5e14944448c5924d5149640687af10c6219444488c3118a1ca48aa817d238e019429282b11d3d49a616b82c910b50b3693582cd0ed546e65958b23237238a283cc63d0f5213fc83c85a51a99074603f81d09db31ec476c525985da115c2515241912a1e4a918c12d07a92c5e58b87e9162946c60e68f3b236121161768844885710ac57b520d8d7e232a388c8970e213d361cd8f4c940725c4501520b9e9644e26ddcda91b763a5674a800ea09703448254d17912e345a2c6c5050b19468e00a87412345481e26c876e982b13640324853882e29e440a885324623052166c2cd23eb0aac17b40579bda203402b87af111248148f9926b059a0bda737c73b1cdd472617e82ff00f1206640c841d083e06ec8e44819912a2062503c0d1140d47ce6379225119616ec73651c998de37aa503c385065d1fe650387f890332314463881918dd032e06580789b17362c91248858a362212379c6f3239147be2588cf08b33166419651d58e7a1fec7d349af8afa26ba8e4c6f5001d46664b8899286130c2403c500d8b42068400741db83b6403423c8391123d11e611987a71da2468423c8d2a835f0e3c0d75181802a004488a87790ed520a6414882b001d44de7a59262920306540c98352898f2404263891aa19b0bec1ee50c1972223a45cd50518fba167c3f14f2990723ca27f8c00917093d2e2e685cb00f1335646e88df14ea068c0074a45914a116c5224c1f88221b1c8024bdb8a0e31d48cc47c18102020c237447197b64682154c3dd07ae066c238417782ee1bf436582a911361a2460f834380323aac7a587bd1112186444583551d563ff43e0801924ea49c47f88cd5237247bc47880bd036a2e6c5c090f9139e274c62f8bf5128e260c4f2810702261c54287851307c20d0c4624cd590ee33527f8cb1f15de47545a5434795fa0d1c5b44c7b96522d945c88ddf15f111866778ca108c611840074c1f8dfa1b2c60f8b8517061b6c7558b8e983f1b5c37e86cb1136307c73d88e105b2118c65f800e983f1b5c0bb86fd0d960aa444d8c1f17362e9459a8ffd160a43e4424c9d31306251c5d28b710f822c140228dd901c600645a5922d022607cc1f088c514f205ec0b887c10f7a222c63d8d351092095c11691f7219a4602424c26310921e1a63dc86b10da02bc9204c1f8dfa006479647c18f82321a0bbc6fd0d960e8c2038ef50b021b340bb8c7a819b033403c4c1b9786306a05ac623147a175c70580bb016a307a7aac8a5050e3fc2704c68f21823bc241dced31eaa1f7a3dcc45908ae003a245c48b23b50a8e2e385c500f221ac27087b88407080c1518e088a5713e4269852a846b003c11a917110760b6a79ec7450a0a365630786ed1a9b184c717860e81c3028430c873b15b21e6c90280651a9a038412d8e5e9a9b17040504c619f46472230ec1930e6110e63b58769042a138c032425b81ae1b042f940a18c32318404f80a10b9a172c03c886b04b61e7c106843920ba1dac02188470a65096e2e685cb00f221ac3d28d4d0f1208b402140a1813e318430c86130c1e068405091c50f4a34ea12ac61d1b29028630c8c61013e183c30981a10026028473287a5202234ec6a6878b0086096c12a84889ccb1cec3cf8d3a9c3b0acc10c4d3b98ea48f203ec7a100f9318627f809f813e2c045c5862316f91f563a185751eaa1f5262bc6db17092a3e5d58b9d0db62e4a44fc22d03e1174622683d68b9f1134007457f8ba2173c03c43218c2e184427f8656849b068c732407d8e76411203dc07d049a15fc2c08321072a01ec1168205078f1e9c62b4321819e171c2fb407b80f601f4126857f0aea0e5403c87450b8a364c1e380d5065201143d3912080f701f41ca832f065a033c102832100f301e403d4321872a01f41968205065e033c126857f0aea1d142e2811f097909361ca8f710826227a03ec39510da0bf417f87a7151e387403e8c6109b615fc87e824d01aa0c8469d4c618f4e0bfc17e886d151e21bc1ca82f518c215d42c08d930bee0354190922e98c301f43d38e1d18c20bd487e82ff05fa21b4547886f072a104c126806501aa48340228d931e7a270203ec86914e101ee03e807b001d3cf62528195248d387670e832105fa21bc06b80d5019e1d0c1ca8a8f1a763cf403282ef04d2011427c8d930fab1f543c24d3b8afe134c03280451a753cf63a18a4910de15d479e84bd1b261e0c02282649c3b1d0c3d38e1d1492414489b43c7872a0cbc1e380530afe17da70ec86f0b8e171470e8205151d44de1e388251e7944b62e085f6a14b3d546fb4cfb904a018403187ff10ba15bc67d4875914621d267dccfb214a1f7a869c7ff0b762162859d165089a1282852c7611fa9423611987a71fa941be0ff83591c4e316c8b05059874a222a827c6531851411e5c58695172d40464188ff49ca7394c30b4ff5905e003a7eac74321a533ee3a188a519f53e56380870309fe3e240074f6f90ce37827b6c3851f6d3cfe691889511d93c5606b80649dd3219469a88671cee) (q (ReplayFast.packedGroup 6 0x47e367811e99bf23fc89a8c7519bd33b618b84530f1234ec66fc34923a1047e08f860d1d7532a60d188fe98f71a3c62bc3f71d6233dc53e411189fe04446d08f4b1175314634584cf0f2a367a5f7c0d522312c8e460864506212bb657d835b16812936808878a8b6748cc10e8063238d0e463d583910b65292e6288aef163e0db459c446b88d606924a7c5b50a6524de31688c19ffa053a45dd07919d9053e65686f9029e3abc2e485cd0f56015c62c84b322f244cc74790328b9b1eac1c884311dd624dc02285b3a1ba3634155821c85ff21b417e82fe894b129424e81951175097643b825d168513ae2828d7488c705e4158832908410fe64708c03249a0e4e231800e83bb02c48ba40df810e3d2c437839301be34e402340df8c8217042e6839301bd02d66f48bc31cf9021e61585b30b823b0c7a581d90b92172c437886710d6015c27a8087096602d40ee8b6715f62e145c88ba31cfa02f424d8bc283bb076402b80b5096613d490e81dd16c62bdc5c785251c922e320eec1d900ae02d425984f507f207745b78b03220e377a1fcd17316e107760ec8057016a077436d8b65227a2be20eec0570966315c90e81d9016a13d463d83f9129e10ac87c90230bae24446548e7d0f5e07746068a770986288c5168b0703e624144d389e9010a252c3318717035a04da1fcc05709661b2c27a89c918be27344d389e514521984331871712c2230445a8537025a069c3f383e114e605fc1ee84eb03c21ebc52a40b5896613d455b8a7f14962c8c5768b2916562c9c5928b351666187c36d91b913ce27944e68c95016a0fe445a40878b9a172c4358c290bfa021c3d791ff222a1e222a0cba5171e2e6c22f8b04810f1214043444d962600245ce40f596a22bc45a78b0b00122d5a043c5c1195a16cc91f8e190b9232b42e08c2b0b6630a430c8087247e03d46fa40878b9232b42e080871856015c52685b3247e30a42fe84f50b9a172c7a5886f10ce21ac3d18d351bee15043c4844d03ce3bcc1ef83e1025a2fbc47486db11b616c62d8866297df2bec5bb8b131fe22e72215d21d1f9a175c2158afc961b039c34b8bef127d2c1e5838af31d2e2bb2583cb0706e20db45864b0796460ddc5834cc18d2a0212631cb6315e62d843118164929f2d8c5b38fcd15e505965b18af3164605945b245b390ce16cc65045fb929e141c70645b398c63d2c4338cef129e01dc1d4888d0bf6219c63940779e961eac03b85b298c7219c63187018e061c047ae800e98c7219c8a888e110661ee262bce1f16e507763a081dc98a3469c8c88b22986b08b461a4a0d9136118217fc2f905fe2832575c8a51a512a3e5b78b6316ce12cc9224a578a76457a509cf830cc1272e3618a5e821f043c1a8452598ae2e0a02bc7a300ad0ba65f486bf1ffe3cd212ecb1f16122cf457780091675021e12e8b3e80af222431988890c82021c44a805702ef3abc6964057810e222431c8c870c32222c44d8899112a015c0bb82e901eb03d41c6852484bb2e4c5ba8b1116522be48378b8281eb03d41a3825d17222dd45888b290e1e2be21a3cb2716c62e145878b5115ee0d0e7bf8cdf1599097612e8b1316ee2bec0048b2a84bb0ea419b8aeb13961b6c3458795099e175c6338c5f03fe27948dc8aec82ef222430c888b06aa32ac00c867106862cd45af8b7107c60972043c8890c7a323c4448347010e46140bb864105d127066609197095630b2174c0570c723aac8a24177991e222c1aa8889068e05dc53c8087118e106c1f09185200a1f9c02b88cd05d218e42bc864107520cdc4e58d7315d627045798b230e1e2d8a4e0caeb0f2a284c4e08b26942723c4267875513ee260c48986211e6647a457849cb96e63ec447891d6938336645a842e9919a323c444834702ee29e404388c702de106c8c2900510261ff43f380570ce23e2c31c8a131e1e15e457582e91396172434286810b3a155c37d874513810ba61748af3164600245b142e98db610d44788b2116a20ba457849cb96ca10d45a9484996161e545a7462196562c8490b8b22815f02bc03c4347911218e4444863d02ee29e404388c70836401400c8eab0ce2222430c888b06aa3ff48c283e100ae18b412e834390ee2ce45a08b3711e2404a12ecb35171e44948fd8c630c41021e0bb8815193a295c02b87fd17be1a2444588890c3209740438ffd072232b4755863d06861b5c7968b35171e4494424862083df237c0d18e7a81eb2e745478b8716d223c41a3408782ee1ff440a805314f205c4445808703de3e2c625825d06aa272c444403581ea00d24e5c815193a295c02b87fd17be1a243f38eab139507be18083d908ba0f746a7833d202207bc3c349cb8c7a451430c857918a2272c6b9cb6911e245024e5d14513962bae5868b0716162bac587843511e241ea628cb6116e623c473949cb98a22ca45938aed0db6133c4e591b898a31e540ff875713ea27dc635898321c22f047538b508af318f45958b1316ee35cc5b38d9916a9021e12e888b111205dc40a8c9d00ae1ff45ef8087075218f475585258a4a21dc91f4525963e2d0c5848b411ff62cec3878b3c84bb05dc40a8c9d1d5e3aac6964177918623140be888902ee019415688630e5218f48e34177911605f403191550d861b1c2bc8493244a05dc757842080af1ebc406852500ae) (ReplayFast.packedGroup 6 0x3d246158b7a90932de46d688731eb6254c28487e7115600ec87a8fa90f46366c27587850f16053c0678865109208e491a885a9b5b1e9c119878a90e72de470688ab10e603e45af84ea90e72de47068f4b0fce22ac30b8dad19c611542cb8f4910e643d43d188589b8721b48884dad96f222ac6d6834d071a2d726d6c86d16be1e12642c239244e418a5bdc87321e92de64558b5d202203ec4a985091f2e3ea40438aff1b3642645cf814f01ea0c0422e834d06a60e343c18f5b0c2644f43198b7a92a7254c5bc4b7fa0221f643c54b1791562d724a9c7a509fe36844a980fb20f1254e45587a509fe36847a586130c7a2d72291c233222e04043d28ed12342067c0079011059648a47c4852310b923060228796865721a419543798df61bdc007414f8e0e053c1868378829f22ac1da87bd162e3d24474814f1eb6254c93688c10c664654642414f91562c5c7a488e90f7a1f9c17a8d0320b2218c64786190b522dec0a7869b24da1b6c83e4b17962e32b47ad4b1791561be493689539ffa254c1b68afe92a71ef44a98b791ffa2bfc3149147191e2dea4a9c68f07de18f44a98f5b11ee37046688b7b017a370c57f4953a2c6334457f8b7b0c3e451a1bcc057162e2ccc02b8b1b17520de43d18ea516fe38f45c689531c4634841d28dac962f2c5c6cd83ef173e1e8c6148c8f1d4a19045bd8aff0d3642044c08c6b0855446605e8b0ca22b21dc7a450e185e63e8a814d01122d640a286ec45923a542fe62c8b5ca0f3404427580f8a06721cc7a45029a022003c176885a990f14142838c869ff70e3c7fd40ed9792184c30780f101da34ea5e4c86b17923d2a756c5050a0e3ab2811d01110b93fee079847123423e4e28280ce973f2e7c5ce4ecd8fe21fa44eb4b9f8fd22e7a1bcc37916b90df63288f3a86f30de47ef837c96f72e243f48b8696f32dec3f48b7899c71144229800e988b0be4622437986fa338c58d8b6f06f20dac87a8d191665338e1be8b171d9a338c5b44ecd962e0df43f48b6b19c70de41b590f51a32366a1becce3162e2bfc1be90f51c030d546fa4d9ba4422cb2671c35516362c0c1be8df521e92bfe57f87e915f93156209849f093a072c179806496bf1e8c5aec03b21e92d6607191dc96af1e942da885896a320b43cd8fe71bba49a46e24b4f969e066474f4b4f815206640094b4d8c5e141c30740558e261c5c2b280548307060c09b4b378afa139a590cd2b06952c2e31d8bc695e33f5454c8760943b1e9c88149f9839a32622e6c0bd01690e4667f85cc86070e3444842678f5627e41338e0106060be4022839081eb30a431e86410c722bc45a7861900ae2d743d18e3d16aa31545a68c37164228744748b5f105a32b407a873b1892094c7404a1d98aa2d346718a291c7a2d443d18c37164202f45aa805716ba3e4c3f38a1d139e274c5fa8983166e2d5c80a8b59104a440c8b08b0a966f1e8c61b8b211c7a2d4439d8faf166e1daa50ece3d16a228742ef8ff9097e3e7c5ab4ce39c7a2d443d18c37164202f450e89cd12fa177c7fc84bf16ae3ebc6b28b379ff62cda62acb5500ae2d7471e8b5119c60e7489e8b20943b3b345a88a1d16a719146144a1d943a2cdc5aa805716ba1a3c5a986f922cd28765aa805716ba1a3c5a9837b0f463b345a886890c663a648418f97143a1bec62a9011047238147ea8d9aa027077c10b4ecd8ba6404c38380571d99392e72589f684cf0404133501398562d52802c5db0b56040a643c0f901f63c6a3dac7b5190d3ffe31c8c3a9ff707cc91648938c9a224a7f8c73f00f1338e47b8ff0990b18cc7fe8c85195a1ef45258c5919c53fc602b8b5c909323dc39d8b570e862d643f48b0b10923614590839d23153ef60e6838b09453ec68e483328bcb179410680dc999f1bc40788cce938322544e04f83816202ba6dbc7a101d236da0eac38f0c7e07527b6c7570eaa07e42634e4d8e8a1d1c726489f90d22194103889e9e7b378c797d0bf1e8d3cb60e287349e1f219c43284ff1dd718dc6ca4d2d90ce21940408d2d1c9d3b5e01a8ed5827602ba65bc63b1f8d2c3665b85d8817702ec5864bc188ea2f02729cf4b1ca537561ab8dd4955b0054556418d9d5e063269fc0571a7d3b0e8e49128932f0cdc4cb4d39860634e2755c1471e5d369e7a58da69ce70bf47394a0785f2281a522c5cb1e79171e35f8fbc86df0bec1b745c586022912182c2f91ed905462e290288203040406740dd8b8a0542067c30301b901e606780788283050403c413b827601e20a3c14700f103e607c8078818b031403c40c9819201e2063c0c700f105360a68078815702ac03c41518b8e01e2051c0a300f1037618280788133026403c401380260542008c01101b93a7e008815081fb004407e4e9781a61b0427085f89b5302f460d449ba43a126c5c2483f9a7a4804005483d913a20fc41e8da90e06002a41ec89d107e2374470883d08b2002a747c0d30c9a048a73dc42f212d39ce10681f09c932e345c18b5115ee2d8c84b8b8495432a8476b80789c3f3b545d24e198d363f32367c6cf15ba01e20a1c14300f1367e86780cb065d0c2618383089a6f18dc69b4d7380f6024a549c0d51525353e4528bea924f04cc493482380da01bc41140ed81da4712680cd0106252a0654088a717b634a4696c5051a9933c600a850519e1))) (q (ReplayFast.packedGroup 6 0x99a0ebc2ed039a3dec2518053143d06367a5900a81571be40ed8b4b022a1a243de80ab031a222432086f9166a015c5db86fd022a1ef44448b8f160a02f41ad8f51195a18e425940ab8df204543de81db15d6170c88486b70d5624dc4128b1d17da228c400827d0e8629b47df866d1c7e075c5248871045219d400580ab08d5076e37c81db02292bae37c8bab15d63b9408a4bab8df22eac552873b0df204543db8bf70df22e9437c80f7022a1cec3db9211176e22247fe9183171e34348844bab8df22a9458eccad02292c361088c710ee12bae37c891e957b0be44ed42c58bca396c16241bb91963fac06b81ba950321b45fe4a6f9ed622d45db470b81e60d4c75d82390e16003a45dcda51e220d32385c63b1e962b92338c0c90be918a6158817900c916e6067887083231fcc6e481908a8322ec27f8da11e95102e7278ed4874f07fc1b5870a86f71d0c55441159d4a04520eec2f700c620ea0acc05709650456615815908162e3c0ee8f990229077602b8540822b283c0ac840b171e04547c78b70822b011c0ac840b171e346459a8b4b163a0d646158ba507ee0e9c08a8bab1ad207fc62b8abd1fd9045623a86710b821904646879d0e760dec5ed8d4d1d5a07743448e99022a16e20eec3f71ea207745bc43a791562d2c023815908162e3c68c8b350b8219045c08c2b074e1e7439d837b17b62a046948d4d1ed63ba47568e410e0a02c40cb8122874f0fdc3208bab074e1e8c5148a27120e2ec43a18aea8817015c2e9862916e22c740ac8c2b1f2e2d2c1af840b0a82387c5db879d0e760dec6928c0d166a07cc385c3f71a0118a67ef81588a833f7c259440b963a35a42e98c2b00ae387c8928bab174a2e0430d81591f2e102c9338b3482b3015c71e8b8f163a2e04582803d18562e943148bb71c3e3d245a58f2f061a02f48a28f5b0f5e056407a837907de1cec4c0897d18d628a42ef8c0b117105665c78b05017a2d2c1b28e1f174a2b9c53783b50dfa2e6c2a090f9161a07cc0fd89c913a606c438591d5134e251c33186611762040c0ac8539204d3d6e71e8f2f061a30ac7a48b4b228a2e3c58280bd163a0d9470f8bb7174a3d4437e8b9b0a8243e40f989cd145231f44584f519ea203d2797cf2f166a0e661cc8df49ea30fbc6e04f49890a3cbe71e8c2b00ae2edc5d28b8f02ee460a763c1b506ee0412747c5bb1d1d3a4e0e290b29d1f1af48754cf187ae117422d800e94d7228407a4a0f80ae2eda47dc86d0e8e1d1403c925284a7094c3c344c1898215b247cc86b1e961e143c3850714d51a0e09680ae88ef1d143a38078835310fc0d484768af322847a8442381a617e21bdc79d19e10de61f78112868f1e747cf425d8c7218cc6f485c90d121e8c12e8fd5104a37dc47c86010c0a21d48e8425d8c6618e41bd863d0c823a3c4558e1f068e1cec211825c868f18e43198de90f460dec31e86411d1e1bf407a8ec706f21e1c27588f9068e08dc5c28afb16262cac507837107de388c47d43798c6618e431e864106f223e4211c6330c7237a40a787a306f6190474786fd068e312c2bc43799d1e37a43d1883106f228cc808837b0dfa172434488ab141e303400881df03c621c447c89010656312c0cd86830846336c0bf91fc91f322ac47c8e1e9d1f37a42e488ab1c3e0e4447cc87711f10d1e31c86331bd2172432083911f521a6c5878af71156387c6f486fd01ea2c9c1a383711f5e2d8c5669019133e1f9c4be8cb9a1a23f9a1a3c69b115613d437e88fb090a0d1a1c8cee50721032e06580ae8a430cc410a8cb90bea0cbc26d91c886630cc429083348003030400091de9903229c64086fc9d1b456c712885c8a4321b429091c89cb7327420e8e5a9ccb1d047f84e5b8d9232740dd82151cb60ccc43691c909b61dba72dcc9d042a1b240dd85ed0ede43947f84da7a00e18fc0788e650c1d16e63ce8ad91d1e16e406443938de60e4a02ece8700ba369a2bbc0651f461cbc2bb85ee9a0f0b646834d9b95f202f45c14cdf9e5e3942441c7430602353c452824101ba29cc1438be11c06003c4418eba990f1d1407c43938726238255ec4bf15792fbe1cd8bee891f1bb42474ae58de22b925fdc57d1b792e7e1c290fe96f3449c45a483f94ea2284677883e96bf01842dd857d21d5193e3278efa96bb0bd457fc5bd1cb51dd62db8e92849b3d746778e8d0015053e455824d24de053c4169114829f22ac126926f222a22ac01d90f50f461f9c37c926d10b21dd45cf8b5f01ea053c6cd8df51a4a2d7457f4b5f91420fe42cb8cd496bb0d54455803b21ea1e8c126926f029e366c61b8e7b1eb51dd64558774962f228453a89538de62372424d12b20391bd64168bfa8d1b1bd486e459b8b42166c33e424d849a1414067868d109203ec1a982330ef63aec7a5834d00fe141c5bc89530a122c5c1c6909910952126346824d0a0a033c4558d7b06a62d7c643468d96ba093445585071092003c22e868d217e2e7a5aec8ab16bd2126455845b0d1a2e7c3bacc2b16b91a36455803b21ea3ea407a814f1b3509365bc88ab049a2d7c3c5424d8d1a1f9c5bc8e0d1e9621245bd8617049a1dd43ec859710b11a365bc8e0d1e9621245bd8617049a22ac66f878d20c61e8c346903321e92dee70680f906921d143c648738dda1bc4007484996f222ac4248b9f1c36) (q (ReplayFast.packedGroup 6 0x22e40a7889d104e237c44e800704eb33bc6bb406d800e3f0a005c6f9000e32541f788b500763df2003c00700da32541f7800b117209640a7400b87de25ec00586890c663a64326888c847f2274668882711be10b47a3826b0796420a003c00b000e08fc055400b800e09d400580ab86220452005c0ab00da263464a83ef115630ac27a88b90fce053c44e8d1f104e237c21681a31e8e09ac3ee87df0e92167400585550ade287a13ac0ab00da001c64a8c5f07de22ac13a8c2b09ea22e4728814f04fa20f47bc427d98be001c03680ab04ea32541f788ab185613d445c814f113a39444bd883d0c8236ec621914284eb18645cd8b8f0c721a545d28fcd0bae2c1432a9124815701b400386f9022a1eac49b88891faa02ac116857e81571be408a8937114649243d580ab104a37dc2cd82bd0c0221d211fc0071ab901b603686f918760974003806d0df204540558c3b12f632541f788ab076a22e472887e7047e2e3c7fe8cad23f508fe3db86f90c8a19242e1827d096617dc17a84e3238d059663a8ca880db30ec61588ab00da18cc27a406d92f60fbc64a88b90fce01b43d7888b0ed60d54868406d847e0fbc0038c3b02ca01b418688650c8209341d48c48847f325472883ef187630ac036897b1e3247c48a18c430c663de20b2cc951156045431c8a6f195a12ca036cfaf185630ec4bd830d076a1ebc4458f8b06aa01b4319921880db30ec30c88ab061a0ed4036863302c901b64bd83ef062a30ec64a8ceb0c66366a003c06d16a6001a036c007047e25ec1f7806d16ce09d45ce83f10626110458987bd0032224c576444186e20d6457d8f9916810fc60f981ff0cea2c4a13ac781000d01b664a88e91bc61f9c036880100da0fbc003897b06261ebc1aa8c9280eb3ebc59f406d992a0fbc47488b50d12378c2b587e71e06314c003823f03b626344bd814f0f8601b45b48b9314c23b3c14e83f1063211040588b43229601d4625406d992a23a46f1814f0f860fbc45a856b1e06314c003823f03b60ff40368a5b16ca2484484896d126a09d40f981ff0cea2c4213ac5d3131a25ec1f78313063200041ad8371167e0064588406d992a23a46f1814f07de22d4344800712f601b46dc831880db228c64a88e91bc61f9c1f788b50d12149c00385c307fa1f0c2b58f0318a608fc0ed898d03e6007c0ff81f9124224244b6894d1d0a21dc2359069013204e4036844504ea3d1a235cb390cea2c22003c97b192a0fbc235875f0fee001c44788db8d3623a4728488f973a3ebc6248b41074a490a003cc950ebe1d34235897b07de22ac0038743120623a446d400792f6001c64a87a30e9a1d7c235888f11d2240e6fa8cad06aa2a2c589488f87de22ac1da8de311b61f9c41288a3111d1fde3af8007119a32541f788ab076a46dc6f187e70fee1d3446d8743104a228c3d1888f95e23b4a3fbcc9507de378c3f3897b170e1e7439d876b03e60c4c1aa8c488ebf1d7c3fb8fff170d1fde3af846b12f60c343a687a3233a193c279caf709e60dc4587475f88d625ec3fb83ef06aa0e8c1d2838d18460c5427981f3017a223c57e446b847e233464a88ab061a0ed45478b6312f60fbc6fa904f06aa368c5794007847e233464a88ab061a0ed40038c2b151d001e11f88cd192a317c1f788ab000e13d423588b91ca223a48db87a30ebe1d340a78df709fe3f7c93b475f973a1cec3af400792f60fbc8a987f706aa0e8c1c68c2303e613cc003888f8f3a1cec6b2911b181a00548f744f387de0c54611830d151613cc7b047f78f4618e44484007800e2e1a235c8ab09ea11aa3afc3ef0d2a1d7c5ce8b69000f25ec18687f716860e340038efb162a42047ef8afc8fef044c57e83a522c646b40238b1521ae0d6477b475f992a0fbc45c87e712f6317c3d787690ed612fc0f985d7062618641aa889088d74304728423f931a325460484350fce3d1c135823f0e9a11ac0a74653911e17cc326c3551ded11ae3d18743104a37dc3ef883b0ade216211fcc95156a263421a8d1102be30242b587e711d60fc40ed897b047e3104611892103e628143fb87c31fce053a11fcc95156a11d4186835506d608fc2358b0f160e2c543268c8a88d7325455a823f06da0d5c1aa87bd1a422bbc57b8afd0c661d7a11fc36d06ae0d5423a897b192a0fbc45585d3047e11ac3298aef1dca47e2329d1ad173a168c7a9446b86d611d41868b07162a2c4c3298c3a83b7325401d8adf08d62b0c0ed83e7185633ac56941db88d62b0c0ed8acb00762b7c045897b192a0fbc4758c09156a1f9c344890315663a6405883151baa0db455d8aaf0c9a3412481cf7f06d632e456b480183e63f9a235c1db159600ec56f897b08d6308c0f98675156607fc56b87818f5e323a33acd030f7a0e8c17a864d0c9248ba336cc2b15a511ae7c78cad155e0dc45594303a292343a13ec0b1063207cc901877110ca1cf43c041db83b6099e01d8ade83b732540ed8e5118be30ac5698e1911ee2abc56183a522c62b1c7538c4915ad076e4bd869b0d2a2b4c567803b15be076c05880bd155e194c1338c3b15ad099e329897b235a2acc5458f7f06aa0d645618abb21ae240c18141db80d601a4033804d0092012c1f7831506320d540ed8aaf0ca6322c4eb81ff235a2aca0edc3ef06e20de485c8ab315762b0c78c8b230e86) (ReplayFast.packedGroup 6 0x2cd2005cb8f174a0c343db921b195a460a003cc7110223aca000c0070016247c01d810d000e3254005806d0cb6378c3f3800111562a9480880c11632042c84690f4821b000464a8007001601b432d8de307de22d42b5898d16da10d414e81db003e34440af8909129a25ec0c0810d16020db486d90b902722e2c32c8f7d0c5e17045728aa4821b000464a8007001601b432d8de30fce043443b80c1168e3fec58c406d800207cc005800700761104455800b000e11ac4d9803b00da00040f9823d03fe2e9c55280f31f9e18ec1c5879b0e7646c40bd8a5488d7001c01d800103e632546f187e708d501b601d8c95000e22ac036892f1bc600043f381f308d7002c060844196320c46552838904660f1a060c1f303fe0c42036c00103e6001c4bd83ef00762c0403681ff06e242045d38315171602c48808fe70d8231c2036c0070076110403688ab061a0ed458c846b07120302235c007153901b603684418076001c000810da4ba07fc3cd8ba680db00ec2db800103e6001c4bd83ef11560c341da8b0100da2e2c05e908106f20c5458c8b4706aa0bd4134826110c6011423583491a6d01b60038b010b6e020400081f312f601b45a3835b0dda04345d38a8b16320bd41d4406d83e601b458c81ff174e1bb4086c5b708823c843b882f309c63e8c818806480db0bd41c48269091e0112000c00b000e25ec1f788ab061a0ed4189831906aa000432d89b3007601b40868b0106b602f41b88b4717162c6417a87b301823c8479185b7088320446388fa320610436005800707de25ec18983190162000401d88ab1366196c0868b1906b23f3c5a3410d9156002c00380011366196c0e6806d07de25ec189803b176a0d5417a87b3193204346718a9c80db002c003803b176a2a74003800b07de25ec18983190162000401d8ba7115626cc32d806d16320dc47e78b0087fb04840928651008d04360e6810d1ef501b6005800707de25ec1898001115626cc32d8355061a0ed417a806d0f4e030404085b70753404443040c185ea338c251846b038a2d740078045245101b6003800b0002196c17a823d066e0fbc4bd8313063200ec23a88ab13660d544c68cd701fe01b40e68f7b06fe10b467189871a220434498815b013a1e3c3df80c118422df2086c5b71e422184791805314cd000601d800b000e2ed454e8007192a0fbc6f1897b063200043f3831306aa0ea45b6810d160202f41b88b8b1632205c82688c08753001c1f7897b00020c4c1aa836b0b462c62086c00b000e2ed464a83ef116a25ec18c80010d1202c4189835516da3f3c3cd873b174234d446d8ce315aa2e2a036c2f51f79008e07c80ae800332546f1814f0f8625ec1f78319116a059c2b5801d0626002c00381db131a335c01d8aa5174e42343a18aa907fa2c645be890912420dc43ca893512da3084000400b807632540368de30fce04341f788b50d12002c37c800712f6411c2d6835500462d1c1ad8b01039a42ec92c86f2804711540118869069612444bd83a90c5e2b948e6410d992a01b46f187e70016001c293803b0882053c086859b192a0fbc03688b50df2001c01d90470d12002c4bd85ad862a02c4880459b86da16b4580410d800e25ec1f78b4710020432220c4410015149e003922a88d71274440924680db01b401d846a892345b406e446b800e002c64a83ef0fce22e423586890df2411c37788dd1c3618bc63f88651fe6067c2db885111fd11ae34486f9106a211c379872f007618bc823406d905a01b2233c63b1edd01b6036800b0a4e124470d800b0df2001c4c68c5f085a1154232846711b23d1c007826d0b0a16dc2cd85ad153e18643178637245623d45be846b1c162e2a322caa314d22f4a2cdcb9711ea2d92248c52710d2219c432806d0f86002c37c8c9507de0ed43778e1b0c8a1e6c3d3814f0b3622e434486950c92193442f8a1f0e6a1244234464d8016386c32486ef000e25ec1f7830d0b6e16ec3b9906d1ab2286c6118315016217dc4d646498016001c4bd830d0d1a067c50d8c7f135a308a322c00b0dde21244c68e1b085a344409686f9000e25ec1f788ab061a0ed442c885b1a6a13ac36a800f0d1a067c50d8c7f0c220c54456863b01621da463180af02d22f022cdc00712f62e5c5888baf17250ea61d486f313d61c8439287270be6193492c4527928a002a1d4c8e30f721dd42db82f309223e8c39a42bd857a237a036c00b000e01b41d48441913a209c4a243a9975a23d45b5406d800e0ea403643cb8d1a40a21d4c00b0607227418142bd88ae254a036c03b1759002e0038fc3000e1be400582bd1156348c0368c9507de0c34479868f174e22e43f383a907962eb444e873d104e1f7451f87b322050f2e1d483cb06aa32541f780070df2002c15e868f117223cc4558d23061a0ed43f787f10a4e35dc22088690b36128c24e8175056210a22cdc355061a0bd41798b19042e0d640ef834b168d149e00386f900160af42c2883308d610b48e0446b800e29a455181db131a3d1c688826f0262249a220c8e111be20d482b43f1871611546ac8dfb11c621a4419866e879725ec61181f307530fbc64a80070df2002c15e868f11721f9c03688f306233f9c5d342bd972e23cc5c8406d8df2001c036827d80762e5a036c74d000e32541f788ab0016348c03688f30d1e)))) (q (q (ReplayFast.packedGroup 6 0x2a241c38a7f1f2e29dc3ce8c3b191e18e45488a97227a10ea129ca830c2a03dc624879d0e7620b464782528c2b21dc55545ad913a237c46e8a5d1a7915261c583f108aa34f47db88690955149e3768cb689270e3c69c448f872a1ecc10982f504d2433c2098415101e29543b8873f0912137c063804488fb00ec551443b80ae2a9a0aec04911d21a3c77888b50cc2198c14f855f02ba3b3a20cc7410e7e19c2203c7a523ca35b443282cb19410f9e01d8bb285530be411991c3070633a46958e4d065d0a26143827f028e04f42a4806483d301fc0408cf1055104863fe8897118a07a441287fd0e86225c3ed8a1d008e015c58c87dd16fa10ec1f38b311b6a2e2c2038a5f0832106c2a2856f10be0bb4249849700120a240078b01088e03c4090443b912e1ff41f38057174e230c61c880314be1ecc2b989ae83d320940f443e7882e23120f4c7a50ffa440c247408f80ae2e5a045d1f70b2a2182034cefb0019019e69e81e8809300ec56f804915661eac0338df300d2149c571847d15863c64327406980ce01a44668049156600ec56f87ab19560562033c06900762b7c0248ab300ce2b4c31c8d0510ee2aea033c049156600ec56f8067195a2b0a033c0690a4e2b8c0248ab300762b7c3d5808b07ce341462e8abb156e10ec1ab806707ee267c0478b7912fa2b3c344869b0b92194c56543e795c601a4466803b15be19043198aaf159605dc89e8ab680d30124559803b15be1eac1f38c2b15a63ff46f9888b155e2adc1aa8c8f00d116267a584ff1b4d12e64068a5f241912464358f4b03be1daa243d155238d0f162db800e87271af486542bd9cb617dc27184db1cda3ec2151c8a1162e29d4419839284cf0a8c817424982820192122c2330f2d023e045808f0db61a3c72188b4843f287c00741db9a12033a0afc9f3040a0372046c3012299022617c841713b501ae17c858880d302240458acb0d16187c88c406787ee121a026c4d30bdd012e41682bc8093099c0af804b009a019c034806b009202344eb81db03e6380410f87951d4a2b1a10fc04b00d60134034804900ce2994801896319ae38ec10f408d80762b7c3ce8c5900762b7c0ed81f3078a023407b8ab700ae2b8c2488ac7011630a430c82490c6619044f38acb155e2504657408d81ee2adc02b8ae309221e7439d808d0112022c04788cd185620b46fa888907ce2b4c74083550c321a3c11082450e391246248847d15850f160ed823d09fe0f141334441a1da085a1e2c79f0e76325c3c4807f0a823712122c9650489076e13381db043f015c57141db82be087c55b804b00d60134034804900ce2994044808b078a110456184910972076c56987a320b2323c7528aaf1596126c05e869b020e46f445841db809601ac02680690092019c0af8a65078a12e422081db158512e61ac837115763e5c55744919c021e8c044808b011e076c56988e915ce0f9c4168f1d0d1e2afc4448df5000218641d2893f13ca1c5455786d7020a43746ac8b5883b71e8c044808b233a3a945a98aaf158e2b2c05e8623020e24fc62f81db147a2afc37e8ace88830fdc1b5844108fb23dc3364441a25e121a1e2c06b00d2019c02680490fce3b3439d8fa6843f00ec56f821f00ae1e8c6158c3715c62b4c47b8ac2843f00ec56f8057043d0dce26e85f884931864569825d1f69057e0af8266843f0e74571415f8a4e2b8c10f8441073a2b8c0af8ac311ea23dc3368ade82bf30dc56f88f311ce057a10fc21f04923f9456b4249878a0dcc55b88250a4e2b8c2208743047a3f548ad822103ce08ec124849115860fdc23e44918a4e2b8c2208fd5044209244b181db157e0c04452874308920c9c01d8adf19020e346618e79169d11f64b181db157e259c4d0808d01160dac243847d11d610b447e8ae6878b0dcc10f8ab708821d0c035806900ce0134024804b1fca275c1e2915b03d90f1615384410e8608f47ea915b0ec2079c11d88a5078a12446508ae6892311042938ae307c23f54110824912c63254412874300762b7c6408acf092223a44758ad31586434c8b24491916633943f3888315950dce4128ab70a4e2b8c220874300d601a4033804d0092012c2d989d709720dcc2d68491049116b61f0808d0116258c4b381db13422afc4528c3f148e10b42028ac306d611f225cc04b009a019c034806b009211042d989d70a4e2b8c4348df71faa304c25c82210612092455f800112c50dce025804d00ce01a40358049088216cc4eb8825156e149c57187430b5a0884124896303b62afc45283dd18261f7460b81450fa909260ff808d01120914124836b06e60dc43ca8ac315be2abc8b18ac68b5b11047ea421f88821d0c11e8a3f0b5a086c10f81df00c60acc412883b0f1516ce3fd859b20e116b611e8a3f088241c422087670b371d0c4128ed30fbe15c4852452780ae099a248c2211fa9123e3a18825112e1ff43ee87db10b6216454c82c70ade0bdc52f8f2688d713bc697444180761e8c56f43a3854e31ba0afcae706062b4a09cc7530bb5043617c910c818337fc38b40ab838a1cac414885e80db01947d18ccc8017002c31c80aa801702ac6ae863d0c82011408a800b1e320454006c3a305ea1ef40068eaf04d2077c2d9400b80da05645b8800b1452015c5db8e1f1cf9002e5c081150c2a002c507406d82ee) (q (ReplayFast.packedGroup 6 0x222c03a8b9300ae2e6430f8c2b1722209c68f823f01ea29d466a85970f4647aa11fc36b11ee07fc545808512f21a2477e898b047d222e3da8b2900ae2e64047861f119a044c588807517262274445483d8f6a2ca40898b111fbe2be41b880571732187c04788cd00ea2e4c126883d11173adc5ca88799516316c7ac47b580ae2e646158b910f46222a047cc2b172221e43c7808f17321ed4594888b986e0e7447b8b648f6b01d40898b1117261e545ba918915f237d41aa8cd1185621e404784f51706339c5c8469f90ee002a316c85f0b6e16ec749800e8c3f1ed414d8e3d17050fe6474869e8537002c14d84850e0e174c4c38b991f2e2be430f84f507f23ea4594411390f2023c3168113185613d2089c1130c5a2e0a089c1131ffa2be2089c1131d5e2ca2089c1130c3e1ed66158b90891b02f480743f9817a2d9448a8a2918563ac45c8411390f225b405e85d913a6260c6568b6507ee044c00c8b3e80eb0fe4005887710f225b459f87af1f16436457c8b2900ea31645c840758f5e01d45b2913d191e2e0a1fcc07516ca30ac5c888d500ae1ebc5cc888b11ee0d540538af9036a0fe41f48c8f170613d45bc842f167e44f47388b2887f3233407a8eb707f101d63da807518563c643ce8c491896235463991d316a220b43f0848d101e3e7443048d58f3a30ec39d8165194223543008fa4930f21e4047407580ea002a4b6c08f173101d643b80748a3b0bec89f43578e7614741ab49658f3616ca4a9ca5f1195253680e8e63187a1e944178e2e8eef3b8c90644b99f3a1ddc8f04357901a2b643cd8a5f09720d5a4a3c813119524de0da83771d8e473c083493184de09b4446492981ae29e446449278b824212492c2051589248617c8b9e923f0be41c18de6923b01e42f947e58e8620e43f2491b8a0e2932487c27100b1242626d8308920f03541cd864b00823fdc8778126920b1d146c945838d8e204c26e858282bf21bc0af490394f2232c64e82f3094923f65d086d70db6356c4878b9691eb1414520433181aa0e6c109833091e748948e390930b7d19de271867691cf033c1a080ae91c3017c7d082ab14a9227e2328c2c907734d48088e05001d20163d890348faf0acc00a82188ef713748434521860214840074677901e1dc2290c45d143111b65d68b2f06ba2d12205c14f11610f4e5d98907174d0f46434886708150b4643488671dae35ea146c7f10fde19ba121cf81163243a45a3413b8a0e1414432813b00f2035c41d820d05a235943b7807f0ef6201473983d1214504ee283850510d2219c432828d08da23fc3ce87a1027603e480d86050a4217d41d884e30eca332a09dc505051a11b44348867015e0f4c09d85f702e219dc0a9413b851a141c28284e30276090a236c86910ce393c0cd80ae851b141c434886710ca08348da82d106660af488e807f033e068c23683c9084e33241218635051a227c739823707610a3602f828d0fae3f9a41dc86500f217ac168819f03463322168c00f0fb20b44739424380ca0854282886910ce219419883330cf60af466582a7056a024c21c92030f3a1dec3bb8dd3107622a412188d9076218d4460d01b0c2104ee434886710ca02bc0b7813b06661d9447f48ad87ea3cc2449c7750cdd1916393866e80930124322488f80923b3a02ac0491f0900ae015804900a92236024802b14ad220e024802b1ed90f9602483e4898f012401584c690eb0124015902a909300ac024910a80b70124015805a800700ac00140598056012402c4803805601248ac47f7805601247c640258056012401247d5809242523dec0491fb51ee602490748f6f01240158f9a8d4f012435347ab809200ac7d64797805624123bac02b17c51dce015804917a11d7e015804912511c9e024802b12491c5602489088e1f012449040518092014233ac049123919c6024891a8cdf01246e3466d805601246ce4655903a234a310c9130c41194e71d8ba9171a484c3ac464f8fbe15cc41d464d8f4a3c3a324cfa31e2a3eaa319c6330bdd18e67d191008c672d7c273462390ca3b12238c7450e8e393a0e0c1cd0c7e11c479d4125838203c4092461588960f521c3ccef070d145631f8c1909fe289c3098747203511f60d18f6e88e316f472e81d710e50df60e6837c88773f4c39b43879ab2003a1acd1c91b3d0d5e8e388cb05e63272129c4ff0f5a0e2429884711b42321a08ad1810f1101de6d78031a02246ea015c02b08f900be27f87ad17922f5a016c7ad09fe18fc076402b805600b4018825315363a94546811514ee00bc544807714f61e5471e8a910c46133c28a89b9128e3b1c6158a9680ef00bc08a8a771d4a2a341298a9b005600b475787ab00ee0e4453f8c8f14962a4431184cf010f02f4802402f9d4a04540228253005e3abc034402f822a29dc7528a8d04a62a6c53d802f0c7218cc54b8a910e1e0e6453f402f9d4a2a341298a9b0f2a045453b8cdd14fe021c1b8802f12c6335c1ab8a83071a32448b08a9086af094c7528a8d15361e5408a8a7706e200bc4b181ff20de27bc54841159d4a2a341298a9b1f2e190468c8a8314fe346c53d811506b21e5401781ff1512258c7c78cd718422a4208acd1914fe3e5c54183571d4a2a341298a9b14f61e5401781ff12c625ec43b818b1efe04545538a0d01e9094e6248253071a) (ReplayFast.packedGroup 6 0x9d444a889d17662eb47be845907c211845d390f51172288c516898b134e0ef41dd8131026604d4136826f04e21c9c3b9888d0cde131c330870912dd116613a889d175a22545d988d911ae21a443286f9172e0c2c2278b5b08aa116422b8d77174224645be808b163211845d390f50f2a31445c5846912aa141c8ee878d01fa08ea234cb191662090c43c446184ea21941858d770f3634d213ac2750617348c4768f3f00ea464c2cb8c1f1d8209e44618f131c6a132c2e08cef0be617dc44f863109ce36f41858c6484f3328464e82ad0ebe464c60f8ec104f2227c1e6ce11197d09e63af83cd04f2003c0d18c7684f320d450f885b0f4a16fa03ac8ed1e7e118479f88ed1a4601d44b083cd08d21be43fe882703de16b400787491afa09e2234cd2311da3cfc03a8469171525864768d230997354c2658d3c80eb3cfc03a88ec91c731dc4168ca11b5a168444f4469994210b441681ef18ee1b5c37c9037172e2eb45d08a6916b62b4423487d9059637745d388e916fa47dc471925c91d313fc61348e398a23a9c3f389cd134a0f843d548db901a38543cd821523e5212e8c988671afe3cfa32dc8b31172196c37c9046838f16dc2dd8fb3082634540ca81cb0fb2071a3b6c6370ed916ce39d85b3104a3a323b6c4ff0f4a36845228f4b01f2184a26ac213208a1db48e484d5008a44823d8c7b109c2190c2de82670a6a084402142678f62138432185bd1f46099c62347e18a721a4c330479d87423c920eac1d50c43124c7a5461f870216ec2db8ce318a917ee8f08c6e8b9b0bd47c34541839a1afc32383931f8a467c30f452d8e8e1d140639252889b1f74712885e8253070c07781288857003c2db86ed1a610de6267829b8f2a1d52006cc2b001905764d3866281bf2284230400d801a037c4b6815d049b20b44b5824d08b2115c46c87e123c603f48ee415d801a3a9412b40df801a026e061809b01be238a061c0c31a79026e4208843022e227c0078ebb23ce3d2c04d8f930c2d037e44f80a78bf6141c7a58b7b0c2d01d62558cef1d2900362268379001a1a6c00580a7090a23a42e987a31f2e2c1c08880df0e7601d436b86db14660a6c60686fd03e603d44b08e7f010a188451740df814e3e5c1bc800d0d36002c24288e90ba6037c90e852d145227342ec842b02ba372c596452d92c2102c259c7431a9d01d60538f970f4611341bc800d0d36002c24288e90ba61cec41d8d350a8201fc07d921d185e12cc25f85d7139227344d38a290a5a22d44b087e707c21bf422e8fe700ea28fc918866289671cec3d18fbb10963aec40e8ac0889b006405343799f52029a1a3c7951d4105de51888d282bb2c9405e8af4814f002c43b85d3001a029c14d86fd01ea1a6c0bb8b1f11b628a44e6896d2155029e0ae8a37139a029a0aec00d06f205740534137813a056c09b40a786f20034005869b0ba621dc0bb80a72155057600586db0e9a23a42e9869b139227344d38a290cc2198c29688b5025a1f9c1f08877149e1e7439d876b02ba05dc3e283471d6a234c65680f5085a28fc1ea4379801a002c1bc8ea50d36113451489cd10ee2cec7538b42889b1e8c474852d08161f9c65688251faa21649348e2d0476079c3ef4379801a3a94005869b1c1e488c75389cd1452002c2e9869b10ee05dc1a3cb1f1d622ce2006cea5001902d61b68dc0801b02d47ef80b5001a0e64595400d868e002c05a800d1f5e49ca1a3c0b515f602f42e9849b0df201d451e800d13a63ebc4c18b41049a0de4535400d808a2bec5bb800d089902d62e988ab16ce261459585cd15f6126c5ff8987096602d437e9219130231ac1a38bd50bb502d62e980b500e9261e1b683f70ba61be46f4900e868f0d1c2e6c25700163e5c9394347930a174c24d825715f62cac5b385d3115612cc1a386fd0b9a01d21a3c8ab09662cac5b38afb06da2ffc2e980f5243202944c087e718d63f741a3498584ae174c0bb47bb80ae03de75280f68723051c1ec40f781ee2c6c3dd898501be3e5c1c887ba930b1eec07b8cff163503de07b8e3d047a1eec7cb8fa9246d253e401866e8f5f202c03c478180a2271a31ec5a1069e068c3ec40f78c7a2edc07b8faf1b1d03de07b898516062ccc3d78c59174618f42598781191e2dbc31e8bb7129e2e323c0c63d0f5e31642598b6f130a2c0c07b8b331746441c3c08b8d09ea377a4c2c63d176e3e5c6c7496d8c8230a24a7c6fd1abe03d23ddd2090c7b253c31e87bb11110b3e16792548f771eec4a7c94f04af30ac3d1882d1bea30a44b5825710ca237467787030c022dfa12bcd350f0e15ec8fb8257109525ae4168c291942238c30087e0929f093443287a3185234d43f0882d1ace180447142fd85fa34ca49dc80f235d24de032841302f6261248ac96b0ee523be05b80bf112509f601e82df04fa24da045c2f50f4e022c3c248d588b240822dcc5b91549222e5528505178d14062808ede907b1afc8f647b596c223bc5c0475f8d9229e20aac6c7193a1ad444d841102aa288220cc4e110f621ac20c461fa14229c22cbcd231e7e2fa227ec86b0be50e6e020839b20962fba13ec93b0ebd08fe27e894e82271e94416840723d5023e13e8075811e30ac5c88113162201d45c9805717321ed4594883d16ca23dc11f926d1b0908fe0898b110f6a2ca441e8b6506d6))) (q (ReplayFast.packedGroup 6 0x1dfa080c0410ca204a40804493a022291a080c2330082040216cc0f309263d2c16c43518cfe023a080c1010f5a4684914906085b308cc8d0835110da033c28280d905b2185a343c687011d291e3d38cf310da11e250dc86d0e8e08e43a28a1a94831cfc3a080f89443406c5f34a1b81f20d4a50cc0d707cd095e80d82568cb71d0c3c2400b8016196a425c00b109509d6005827480eb002c03a430b80160c2a4d0c00b1341222e005888a8b2f002c2cb446d801611b2507c00b1775090e00582428b73002c2dc48fd801623f21e9c00b07a528360058e388623002c188432180160c82024c00b0091028600580a0813f002c04f40e18016038212ac00b04a9281e0059264940b002c93049f38016493a4f7c00b21e926ce0058f7292b3002c6bb43ab80160eaa49cc00b1a9124c6005895891db002c476492f80162a7248ac00b154923460058a1a916b002c4d948918016331228cc00b0a3122260058cfc907f002c6914835801624ba40bc00b102d1f3e00589388f77002c84e47a98016397a3d1c00b1ab50ec600583b08767002c1d9477f80162c62384c00b17411bf60058a688df3002c5b6465780162eb21d6c00b07590ebe00583ae8ca7002c5a3464180162eca2c5c00b16f91426005865689e7002c5c544b780162cc2242c00b160111860058ba68813098c1d08044850f002c5d08b8b050e186c1bd8b7c850f002c5d08bb3171609644d98409001609643b386db011e172445186d70d362a94468874315522df423089c9139a262c51490011d6222d44f58b3107c20a1a230c00b1b96175c5d384bf0f3641c2204c00b17161a6c23a8743104a2aa45be8409116a28a451689cd13d2372c3898ba70b521fec3bf89648813002c12c8aa508ea0f844ac83e913d6229414343f781ba01e43848b370be90f9e2f985f70c62298a1d2c00b17422ecc5ad909716010e6652c8ef116a90e4601e90a686d3002c1b48b4724be2db21c6c3f716f244ec722425d86120e42124c7dd04921f6a12bc0c5015d093600583e683eb386c8ec81eb906a003a0f2c00b14d22d6c5d6813502621d2a0ddc00b0b8217d41978333096e0794107901b01f20ec207bc40904ee433207ac23302021cec590406980162e845b680ff10da21ac3a3874501f236b40fa8b5b159a0f8c4cf851912fa04b47c1831480af0c040f58e0306a5009e01d8766803342443ef400d9cb606ea005c019073200343d180191bea312c1d2824d001500367ff8e3d00ae03dc00680190f46467457b825700d22c3c01e8b2706e2009c07a800112c614245c38f6109e61e54125897f04422fd47ea8653171101a612b850900321e8c8ce80451e3201a2005ce3d00ae03dc0068019164e002c1c68c49170e1e8c44891b7004e03d41f782570a12011457b806904ba3d8458783711a010e3600c838d09090e7625288ca84af38f475287bb16e5056602c866880331e8c64787a302b2222437c8057003219042c5401982b2006412b415998560564005805701ee00341ce802701ea21dc2308e3d164e2d8c00084351f2e2674835458b81ee162c0069214873b015c1ce469f8f9e24c43e6458b81ee0034615802701ea391c724439d9d4a03dc615825702b20e72296c86d0a59160644b8bf0877f04cc1df452583c24942139c91504e5009e0138461107e1a7a1e8c0cd07a113d6167872d07a9126e2c0858a890b21dc23040278f46323c01343cf947e0f3c1ea40278036015c07b86fd004e1214615800b01ee003427a8525003200345c28f9709362bdc0da8e4507ee0e74593448580ae03dc006848516c5009e005800d11d646dc0138b628223020403f852080331ea400c81108f7700343dd443f835a10fc24049eb81ea2d6a4edce6509c51d9e0058bb48e9714f429c889282cf158c38b866f02ce0fd418a44e38bee0af427187671ed100fe338803e831f1d2c0c749d786022fac5f887470e8a3aac07c91d106a5046607983011f8e185c28281f51f6e0d4c75d811911ce051c6bd4599870a0be47368a070b31271e11b8a851e96327c06347639cca1d8c7ab49b98c6241fa380d01b19110c7e43691c9063e481a27dc4fb001d05a63a38168848b0e2412243878e023ddc1c349af841a455a0e8c1d11a791b261c082f9069505563648154850f0be43a18ae91e9608dc1438f2919e118863108cb6935b16f431b8a9e934b03ec30b41138b7a044a4d0c0c900f20eca026c0dd009a1c224c3c79310ca37b2335c38b060222ea16cc2d90346169400745459e1a254a24bc54514be1b0c2dd88130e6a125c42f45458512151453c88551df115162dd8e5912a6215c33542898bf6232c8188a7884930a1413f8289001e151478f82488b9f112c2e744578b6e16ec00784131ab2115c1768ebc930b1fcc338496d9c1a2dec729490781ba32c4384439b8c960e6c483496b85ea3dea4b0cd53197e227a48ec6f9011d24268ae83d48b0f1e7c39d85c10b0d23668088ddc91af1144250489d869234aa26ac39509a9209e10387a11c0d1d7e412885c8c3b068430e470981ba24722d6c2f5093a345488181952021132e8e48aa0898f2424540446988c200ec5a3446180ae1e8c5a48c8f001a2cf204ec6630cc2027429e853910e9116617c8bf08833192c20c42c589c60b1213ac6f9172e0c2c5d08a69085a35dc227858516b6) (q (ReplayFast.packedGroup 6 0x5e444f86650bde23443408dfd0c6a185c82f85050f5d23463b3859d0df6404400786350c0618044978c850472418c6d68dc3069e11dc1d9489f8cfa2ee404746659fc2395479b86808b071d9c37c89eb086a226435a88c907c2170c2fb85f30b0619f4047812d033a404448a86350c02121428c8dad06ee1dfa2c1c8991fc215c48478de50d023da47ba816f1d3514865f589d70e8e286c3a286f7029a14820d9c9150b822fac4d987450e8e286c755800e835b06cc0d6864485c70b8c279447f896e0d5446887bb148e1dfa1dfc3bb07860f941df447993521b6c40f88210f8a103e241869108fd0b8e18586f90cae15243b3874d13de1fb43f587090dfa1f9c207886511361e8c44c89eb086a0b8c4658689193a11e44c689a90906234c51c89130cc21f2443b866320ce194c099888d07760f8c25b891f12421dfc16f84848907207c41087c50cca04cc098864488f31d9c37c89eb086a0c2c3f687090dfa279451a892f11a6207440f88210f8a25343308917005627643bf87a912fa24847bf84b685c71d9c37c889b13d610d444c87a310ce0c2c3f687eb0e121bf41f088bf08f239b41718a3511a6207c41087c70f8a0eec4c9897120ce11fe3348671077f04cc3b942e3886a1fb43f586fd131a210433783bf05c6234a1dfc7c7077e200a171ca39122628dc3f686fd0fd610d4420870f12ee27f423f858b1fee160c2428537186206d43e98377090609bc17148419352419a23fc98d0fd61fb433883bb077a1f241378271026601643b984c509e2255a23cc7670df227ac21a830b0fda1fac38486fd096e18f4348870f0cde25dc420897b131a3dfc1dd8c790efe09bc3e3827105c6234c02c8a39094e2454489847906aa11fa420c7670df227ac21a830b0e12267451a8acd125e234c2428fc9100624340c085070e0918f621a8841146a234c3e387c507764664330440f86161be43a689ef0cae15243b387ed0e121bf43f388c511860f8434486b5193a1b1c36d82ad081e27ac21a884113ca28d4469881d103e208431e802a908326344d4866d077518f63b3885f10b61e943d48f9d121a182643b86528a931d344f787e7112a1524279801717d209e46f545498e9a27bc44a87090a92186c677858b105a237c0f787d911d115263a689ef105a22542a486d711b9152644a87090fce237c46e81ef04ea2474345889519de34f43ec8a1f11d216a42c58fd70e2507462a48e6b07020c740e843cd86c60be41e68867014e1822232c8410c4a16848e943cd8fce0d8c31e8ca108aa227c23283cc814f227c42080c3014d0f3643a83cd137e0bda31ec2591942227c4208c030b42189431e48058a06189219fc7470e8a0be41c280eb23420cfa3d8c0c321c623947549257001d18f60a7824c831b13fc6d0818c895722544b084ab1a79099e1338a6118e21062133c7b104ce20444024363807612da1afc3630ca60d7c3bf452d8fb22362291c86910ce03cc5e3863d1f8d0cfe39d852c81eb1e9417c890b069e0d2c88b833f033e1cec3a28e4d001e3b0c197845b0a4603d4409842692171d1c11b8b2081eb0e0c84680f50a4640b4032881b083e0aa247bc231149923ae3d3823312350b5603982d50609188643986208b6718dc48545ad8f3616ca271c7a70b5912e63d284b885a308dc168402da01600b20d4c8eb035109260c78248868b1794271433f867e0d1215ec5e5057922a64368a6e8da31bb453446598cb21b42453c65911511c1632c87048da7196436946cd8cb21b32365c6591d3d004e32c80128d0b1964365455b8cb2156a2acc6590ab1155632c855482a719640a9408f8d0a023a33ec67d011d1a06340808e82930524047414d829a023a0a1c143011d15362a6808e8d671acc04746b78d6e023a35dc6bb011d04fe09f808e828b0514047414b8296023a33cc679011d19ce339808e8d6b1ad404745478a8e023a35cc6b9011d1bee37d808e8dd71bac04746e78dce023a372c6e5011d1ac6358808e8d5f1abc04746ad8d5a023a355c6ab011d15462a8808e8def1bdc04745438a86023a2a9c553011d152e2a5808e8aff15fc04745c98b92023a2e1c5c3011d226644c808e9147229c047438d9146023a04ec8f70719007600e809c8b671fec2d945ad872a16b225cc06309710b4628282d091071e54751457b9e16220a28ac0830af50d861b08e7a805b00b428a40778f4a01da478c0611d1d06a61b681a8800b18d40024479819e11e2112c4b1044923be3f4910491c734f48ee46098186182212bcf4b04ad0926452824880db190c036489d8f662ef221fc8f1087d138e72d84e290eb22544714345868a2272424c01d11dd17460678ed683d317440f4401f803e21d201bc7ad006d0086010884894df1cec929488b80c63c5a335cce30cd514063a485008b97172c445423f8f4a08fa536c73b1ae503663a280d894d70c046784a698b822d32533c381188929964178b5691f71cec47d4a618c963a5a48cc82f123129763a18f2883df22540f74a5b8d163a9a074c7a101d108a6452822880671db401942d9871e0b620c7c8a5031d26e62e089b894af22848a7477b905a3772183c6c70ef5055618381548f6b1ed42c544678de2119a3a0c7411ce5293e3a38c3494971cec04945179142145a524cd4b08c12216258888489170654245467f8076) (ReplayFast.packedGroup 6 0x12747798df082731ae403240f7a19a3f2c292402b80fe14940f440218e9a27bc010821b0ba6195c2a4870901ee00ac12a861b0b1601d63d2818d122900ae384868b0ece1b6c4f585d30fda1bf409c89c918be28c44d389e50cc2198c48a87c50a7604b450b80750df2234c21e802a82731a2c4f5874d14b617642eb858b097e245427f87a50162226c0c68485017a12dc20687910552331c0218edb14d503de3a689ef004227ac10d85d30a921f9c07b8139085a172444d8521044e24e207bc5c91136289417d880b10e21aec35c874500ca053444580f7018e39341dc832082731d3410d85c913de00844f5889b0ba6152438487e7096e04e44cf89e7044e01d437c82e50d1204642428dab1e650e761808ab908b608e41d9834a823324542e481190772116c29042e58e1209ac2428e2b0dae3f342d5812e84d70d1c48a41398b9205dc3f389cd12fa09ac24282e5017a0db409c8e2684d727c4016858b122a0b648b0877e82ef174c38482550c36162c016c7a5005904be2e98709090a0c840718dd880431d3410d86570a921d9c4f787ed0fd61c243f380210dae1e8c36d86e10dbe17240bb84b7073a04bc4f889cd12fa10dc48a412f896e172432b86fd131e27fc09783bb04d60fb44a7412f896e17241da87090cae1bf413782710ee61ef43388157017e0fb4448812d025e1a0434380490d72129c03285572162164c28391e117e611fc807426b87861f4c09685370d0d05de3b387090db61e8c2e9891505f209aa010c7e70cae1fac3f6874d13de152410d83b50ba6245401084b701b605dc15bd1c319d21e9c11987c101f6341c78d80d901f105de37c85d300ea1d9c15b82f9076a1c2437e87e70efe0cec050848506ee05dc44c85c910e2202c3a280f906420ee411c834f07f61a2446483e1064a30c4057899d025a40fa1fdce2b13ce27944f189cd131a28c446987c70bb20f0c058868282ef1a2c71589e513c611e40bb43b98df61bdc00743b78d160fec715433b85f20e1418282d500e603cc75f89c681b7105c0448c05044e138c465817b0d9a018c10c911f00e6036a15bc2f9085a10d48e183050df20e046418d710d91008601089150ece1f9c19d83b70b920adc34483b913da27244bc8437886e111418882d920161dfc7e8858a888b1d342e9848504aa02f42ed8d9713e6094c3bf43b9931618ac1dd42b78e120d1c2428fcd1392262c15b43b78e121bf43458347090a43e44e989cd13061eac21b8d9707c21dfc46587a704a60bd4243433b8fda1c2437e87e7088611141ce868b068e121419d90f9111a284a19dc68b06762764833439d886a0b9611386f885730d541b88fb70909089e44c88c511861ae452f40218ece008421a86f9076e10b4138826f0f92245438487e70622089c1c583471f6e1a24123c8691185089e21a83370ba61fb438486fd0fce121412a80bd1c6625fc4c0839d12ce31ac34587bd0bb60ae44ae89750e9e1dfc11382e506e2091a010c2710f8e1f2448a87ed0fd61c243f3802107c20f8c37c831111961a241ce8347090a365c713877f06aa0bd4252434785b21dfc1a3858b06ff1e940c64021866e0ed437e83b9025a22444c7899313e225f44b884370cd211d418885c9204a0c4c71983190e2a121405b8989201600841bf858b0f2a1d621dcc767077210dc18883131c660c641aa84850162212407984a7019e0d3c11b8f4b015d10de2e9870900ea1be483d8f7f0783121416c877e87731c244bc8a3111a60c2c1ce86890d16232c44c85c914be023c340859d0ade1bec8088d51001d0e764c08c6b12f2269c3308fcd0b92121416c900b0efe0d1c2c5431183e607fc188877e867702fc4e6897d0bba1d4c81242e386e2121215cc8991a7e1ae446142b791320cec1dd428f8d3a36c2135c6d70b9221c440582238e8a0cfc07c832084371d3417184f313de1f9c32b85490772232c64e82f314e221a410d84b712aa0e741c0891484371d344f782e30fce195c2a483b911961a242798a71113627ac44c87a30ece1fb43f586fd07820fb4337821b103e1f1c24188030f6e277409989950785086e538886910ca164437e8a71113627ac1f6866f061a232c64e82f30d1222643d186570ece1d343bf81ff04360a3c4c78991132628044b887d30a76198c09981e50e4e088c491421b9196327417986c714e221a4432826b056e086c0ef8915129a0a0c8e384b9086d0a3e32b828f0a761972147c6fd0cde27ac32b874d0f6e0f0c09a81330e4e0ae414781d90e9619763e98a030cc10f0618687e711963274179868914e2226c4f588990f4621a443287670fda1fac37e85910efe07fc32e831312f2262c4d386610a761f241e0465d86aa090c24e84a519c638447e44591830a2452207c81f0f8e120c8cc83c0877313cc538889b13d622643d1886910ce21943b387ed0fd61c2437e83e1117e105c25b83b9103e1f1c1e0899312e2103a1e0c3c1077604c43db440f8f8a208440f87ed0fd6103a1dcc4f30ece1fb43f586fd122a25340c2858b0efe1e540ff87af131e276483388d1146e19c409983b90f560eec469870d0cba09bc138877302b213c42c843b98266110c1dc48d187821f2433447af93e225f43ac908906310ee609883b90e2a223449a87d313fe25f4189831906e242f22c1c8990d6a23242e1874d0b06))))) (q (q (q (ReplayFast.packedGroup 6 0x118405a82151fcd02d60108657016a13cc0ef84b7030627ac3f38461022a078446682910e761e6c3b48d35226e3d2c72a88a705320a7c15c84ff110a35e416086fb02920d4215cd01f247a03ec533429f8f361cec69a8769244a0b344428d4c8523118439d87e70f361da425f8291119a1c2437e88ab08f234d489b88990bae27244e689a720ce1f84028829f122a20ec07d8a670df210d43d5429188c21c243f386890d361a2c32088991ed2232418f8fe7041a44da0c1c1df096e02d427987090fce060c344869b144a19020c1c02103be118439d87e70f361da425f84b71fce083417d80b5022a13cc2eb89c9226e008423081df096e1f9c7f3820d0e761e6c9028769119a0a441da80b509e6195c384889b1146190436d87f10572060c032411589e61c2412a861b022a162a15cc8cd134e198c48a812d22ba34d44d9836e83071a2c25f86fd09b2137c04c858b0c36175c4e48c5f139a269c4f28ecb0faa198c38b8949030503de17d889b081a289407b893b02e21b320efc7e70042118446681df13d60a4418681e10efe1cec05a84f30e121e6c69a891510760c044d982b901f63aec7a58fe7227221c40f9864111460d6434d89311a010b9634386810ae606aa14ec3091146003c78d915b05c90a665138a330df620ea148c8b51dea0c2a0efc1e10efe0084230873b016a13cc46687e7052222d418581df0f3638543b481f30bce1c24466835912290a460f0802108c202d427988cd0e12195c37e891505220a6434d856b086d0a6601084610f36078405a82990042195c46685c908c22454148877f0e7613cc38486fd107605dc07d86fb1466184430b8321019e18fc2778daf0b161be43dd843507c6403c05f80b7053a01447588d0119be28b400f87c9098624b214ec4610fce157427287688533195c0108461016a07844668915052213cc38486db06321f844ec89a90f3627344f290f9159212140c6858a85230c3439d829105320a743f8829f0c8238543cd883b042e404c07d81e312163aec1418355085a466c37c4319804211843cd86fd0cae1c2436d83190df223340f080b5122a1dfc01084610e7613cc3f3876b03e60d641e1864107de0004728883b081e28d45148a230302234c4be89a708864094446866087871cec67043b1a26e498c6d0860b1d750d66433886919da412415c845f09090c661f1863c83c3008423088cd01d2078218bc2f508120f1a074c7a10e7624540748233107603ec65141e1804211843f3873b016a23340f08461149612dc27988cd105e2454103c30b0df21c2410389eb13662f72103c43520f60b6424241e1922e24520efc227116902d601084610fce02d410381e11fce1e6c39d88cd062e078c0ef8915226a0a0c78d4317919a03743cd821b0e761da448a883b019e0c5c93188a702910c5e06e879b0e7620ec07c80cf00fe02bc93185eb114e0ee430841e1816a008423087e70e76161c56c879b1fce459410d8d350b9e3ee418b8fe70f3646ac0f08f1b00ca04f41ea4317858201fc0a3852507a90b06808885884e70b04139421b8e7e136c3b44207816a00841ab8460835324541c5890d1f920c5c08f41518e761e8490740ff8b823f0205ac0ff090a02d4320802108c21f9c39d815111362b643cd84110ed245dc2f1809082a3161c3f38151193a1b1c70a879b0556471a0a8c1a90fce05444648ec11c2a18a44934151919a22644978635124e24347e480f302a203242838ebb08fa1c120d4c0d51cb6249a07fc0b50c82008423087e701fe06a425b8e5b0e76292c70a8ad90f3608347b48e6d0ed210e426d835907620f4441d41a98df21c2405a86410616008423081a913d6081c18c821b1e650c6605a81a913d6195c01086f90e1206d418586fd09060fca103c1a913d6008423080b50c821be438481b501fe0c2c37e87e7133e268c4be89e9040e0fcc2c387a921cd086e46683ed1271081e44d836d0b82131c93141a98cae008423080b50c821be4384830b0fce2b3421a83e3133a266c4c68a310b820eec39d8ad90f361f1c3b48d3511a6136c2ab88fc816b008423087090cae1bf43f387f10fde02d434488af0d1e1a84337820703520f0c25b41a981fe086c37c87090b860c2c1b68319016217dc270858b0352200418941a9836a26044bd89e9133a40e40d48f33087a1c9a18cc6f906da1c241858877062a194c4bd899d178a3ccc4f5842d11461482103c461090a106456c879b1fce471c155806501a6249a05ac6570fde1fc418586f9004211842e987090dfa1f9c05a83c3096e24c47588a2912fa0fd43bf87b30e762b647f3889d0ed207cc103815709b60c6404c89330ce90fd63dd88011a0102d632b87ef0fe20c2c01084610e121f9c05a83f50787161c52583c287eb1be40da86fd096e24c41b68e4516f2370437086df087a02e432240b581fe0c2c37c87a9137221ec0588e65096e24c405a43c39fce2b643cd83c287e70fcc1fa805089071f9c2ae85650ad6157c3f786411136104446486b50db61c6483b866088f31e8c89b40938426024c3b1877082731aec09c44378d3a01421fdc41122ed0b16162859887db1cec44d85c117d50f0e10a88f2822b1cec3cf858920ba13fc08a42e5829a0f7a154c5c924c5014602887f88437186412a909b0f5105760ae89c883d311241eb808d0a52) (q (ReplayFast.packedGroup 6 0x843f3813713de1abc361827b8ab2062e2798c6f08c21a243b6858b140a13b40a880cf04f632dc0c58485013e003c80885d705ce273c42f885b136a16a43c787a71fd21dfa13dc86b10ce3d2c462823705623b220c5c0fb0eda162c2798689196e2b9430b83cb090a1ca427785d7139e26d40b8877f05e235020b8c79520c9054600a87450a0a3d2c25e4137814601b401087e7026e31bc3cd876d1cde05445198d78826f01b4046806d01f6060405180210fce021c13d813d0c821a2437c86570dfa0a2c0ab81bf02e20a340d28949085a26cc05389eb0ece1f3c1f48cb5100628a45158a23139a2804518898b0786234c1de813703150a2e3cd873b04f604f449d86d284f7018c02f8d89011a03ec57286170e5218dc3cd850510c635e41558770811b1cec04640a380da008435f86c10d7a27bc6c4862f0c222b94520808d8f3620ea043c06d00421f9c04684f3010e1afc4f786c10d7a1afc6c4862f15ca079a043c0210146072c04684f3010e1f9c13d8a431f8a219c317857684f71f9c01089ef04f6028e04684f3010e00843178732811b021c010806d0fce023405188cb0c820a2c39a87330c3e16ec2db8619096e338c250849f05e60bb41aa838b00ca003c242801113d603ec8a3813f03490a2e04687e70042028c46589ef04f707140f340a3811a021c010827b0146071439590110511028e010827b18de0bcc036808d0942028c671427b811a174c043802100da1f9c4f780a30f3640a467181c5177e127c1c081c50f361db407d8a331d7635e42208770827b1ab43588064811b04f401089cb13de1f9c39d808c827b01b42e9808700421f9c09e827b0eda1cec41d8453038a03ec5ee873519063aec51985bb0882435213dc79b027b021c01087e713de15140e281cd0916404424b40a3804216dc3f3882f0bf621643cd89ee811b05f43cd8fe7127645f2043c02100da1f9c04389ef10e61144176808d0e46232a046ca5f0b7613a2043c79b00da1f9c010873b205205940e281a119063aec65284410ed50046010806d0fce0c0422480111146021c1f9832707ae0514046806505e609dc13d862d001e15fc2d2859f0cf9023622483011146021c1eb83f300c616ec09e828b001e3bcc373854306a61cbc2ff867c810f228c224830122ca16ec04383df02961b942e4808d0cfa07a42a1800e80231f9c73a806d13de008400883011b6e45942dd8e75014612dc32084850efe0dc404681e910e61cd439781a70c3218dc317858b09e600f405e905a83d30bb416b885e811b45942dd8449060202341a984952196180c39a41e78f3640a2043d1650b76021c09ec2ed05a6217a043c403051621cc0f38735092a0232008c02100da1f9c73a89ef08920c04008832707ae021c17982ed05163bcc0f48353093206640078873189d021e22484a103960714365813c8023008403687e71cea27bc05184b708920c0424288650022128424e81cb038a0d541c4877f027a1b2c1ea827b0502021c032803d1db2162a09ec449094207140e5813d063e1e6c42d431f81060c0466c82d306a60f54106c013015104f67fa862c80232194010806d0fce39d44f780a305ea0bcc176820d0022085c3b5885707e9004610681cb05da219405184490812003c09e83d502fe1494008876b0ede17ac18f44098b6e0fd64399030841b028c25b848505ea1dfc1b882ed05e62194224830100ca16ec76c858b007a083404383d50d960674796408790ca019476c84850a4a079c68e876f06a613cc04f84bf01c6021a106c2171fcd028e22483010702100441b8d13093e12741978215041a0714176828b0a3a0f54451801301450fce451814b0dd60f64437868087db051c0d243c389e60f0c2ee43cb8c32378404f43c78bba12bc424435b882616ec6984319827e0d42153c35b0909094614f891480db01b43f382a713de2454416873b0f361dec762862510b6405c1288b50854f00840de891483171b8c393406d80421f9c153806d0e761e6c7f3821b240a083403c863881271ecc049406d8cae1f9c0108653054e0c641ac86410df201b42c584b7126224bc3b3891d054627ac21783c71002062a1e3c9eb0fde1fc437e87e712fe25e44c583bd077604cc09887c904e209bc14680590e4e13c425783c3897e39ba1acca43241a4024433862f1e6a118c70a431f85e6215c7d18d1d03961ce218cc021054e1f9c49787670f360f2a153c0210fce27bc133d16f122907c64788e6c80db00843f3864304ce27bc2e38a430d7e48342de886510ce21a465e87390be605e426e84d3032e01b44a98629039e0a9c15680c903e2218c3bc885e84cf099c01042cd8e121be41858e2a826f197c7f18136853f22541c342578cc241dc38b41e182c2136c8e485c10c6a0584653857d0cb22f3c0b8820d04ad060e44a8f1304f2399a05ac7090c361be418589310f763ac48078d01145202fc05b89cd20aa007a010c02108c21cec05a87670fce07843cd8fe70ef620b43b48625053e16540c1429f91c2217412890128523029c3d841e18042118405a87670fce0c341e681df94961cec3cd8fe70ef620b43b4820d0e5a08ec31284650daa21740c1c51b1f7102d601084610fce077c25b8183016a08347f341838042077c25b87e708c2078417c91c90e761e6c5568768816b00840ef84b70fce) (ReplayFast.packedGroup 6 0xde01b80810331046e1c687db045203b62a58064809321cc4ea40398076283c121826f02ba0d5402482f514921f9c32082a7026a1c2408d8915123a00e427982ab1de228a44f880ec80730124137891504b211b409a8709141e090c0ae8641054e0d5417a80410b1612dc52487e70c360b4c13a91d9007103b63aa875b0f1e07cc13080ed045a08c428291e301920492159cd6b1fb1046e1348135054e283c121826f02ba19041aa804905ea292423682b31932491c24e811b00c622041f08f430f1e3d3c78e88b4856701242368619026a1c241538a0f048609bc0ae8641096e29243f382b305a618d427942d38d36405451489f1139a1d6c18785de856709d445a4135941e090c1378355009218ec17a8f7b00a604d40e6815d2196206c156c30312290a9e1aa824304de012450782f5008212fc50282a7039a3dec32381350726014c2118064854f01241aa824304de283c17a8041140a12fc0ae891504b243f431a891d0b820a9a0aec2f502b90aae17a82ab02ba22d2155c01704ea491c24e8f1d110109a612c8914808301043df8f43056609a2153c49b0cb217ba137c46906ea0a9c25b4049809211a41ae8362809324544068a0f00922564121835505ea203c92341579086414a09ac2ef056a3e1a024c4690486283c17a87b3101a31c440787fb02ae11b448a85850fce0d5448e836310660d749238d5710c21bf4320842d089e162c2d485b713d61c2413a868f1de23cf42f88a2b04e209b413781e5026a04cc3b98049098219c20f5c2f522063c840f542478aa21f6a112c73b1a69084631d8a448337152c33e41998f7e0bd42da902282bb204c53c8a5f0f3904fe0a2808e82631a5c098815d0bad043e6d2921f0699028e451867c80db061c0bc862f0c262c2c0f890c680a301444f78247027e082c7a5808700a227bc123813f0e761e6c03187e7004201b414a80a3021e39bc1128ae4821f01444f782470e761e6c3f3802100da021c14a807f10e61f9c010806d010e028c02889ef0f36091c39d8295027e017c9028211041618944168641021e01fc29287cf010239bc72a819b09e61dfc25b87bb03e60664535867d198227aa0ccc7e7004201b404380a300a227bc3cd82470e760a5409f92050422189441686f90c82043c03f8525010239bc72a87670efe12dc3dd81f3033227ac453843518460d444bc812d131631e20cdc0810e76086c067803510e2066c0dc80af06a2268445389b3069906e60a48147114d066e375819d02ca0f3c453413f8fce01444f7802100da021c39d879b048e0a5415582ad014604fc437819b0f06240437885fd0e61066e3f3805113de1cec3cd84910f1104fe3f3802100da021c02889ef0e761e6c12382950102043c03f8525055620b47378e550146066c21987891b42404c7458199114e1bac1a8813f182a05220ccc45d07aa06740cc86168337020472a87830962033c438819b08ba06e41ea419b914e1bac1a8813f1bfa066c1a942ad8fce0084036808700a227bc39d879b048e0a542dd8065037e16f40518e6f012b03ec37880950c2e089439942ab8e761e6c14a807f122e0bdc42d4295a022245c702800f0b6e47d442e424780a231f44f741b983320d4a087c05113de1f9c0878fe6823b1e6c39d90110c4a38144af90c8821f01444f7806d0146021c01087e7023a043c3cd873b0eda34d404686f11cde03ec0dc84e5012a327a0dcc42712b613644d991a31d5504763cd873b10ce21a47378d35011a03ec3788ae50c2e0894213895b13660c8c1a6410f95b23f9c15886290c71042e007901120c5014601087e700a213cc521806d010e028c46580832012219443380978c5e25342f78ae5001e4044046883b0472418c06c8633216e0b54760405181461f9c01088cb07c201b4043833700a20ac420e82ad1c2a12dc23080330efe205c57f87a704c2098c1c7804480671eec71180330b1501462e987e70146008412380871196020c03689c10ece0f8445586f9021616f42dd858b00ca1044736815702de05d40bc89eb096e10d408780510efe1eec71184610e761e6c70a8e6f2026025a028c4b700a23b446838a4680a3162c2e986fd06aa0142087c4b713821d9c37c84350b7601940ab85bd0b16174c45586fd021e04741a78355037201461c78485013e02f485c900f12f226042b5898b18d60eec2ed8295099e01420dcc047076618ec091411d896e205c119833d20260ff470a848500121182087c353069a08e411983b3001e011c09187250349042e3f380a30042091c036810b10be218c808877912021cd40d1888682171f9c01080870146232c041806d02160bac007823310e603ec39a8ce9037e2404180842082171f9c01080870146232c036922505ee213403f8a1f0472042c50d80d920c6033c0dc410b8e6a1cbc8ed811d021d020e04185b7105e217c42c82ad0f4e0bda051c08700da00843f380a30b6e0b4c35f86af18de1b0c362882f0216299442f84610b160bc415682ab0efe13cc04188731e12141c5f0855b1e9603642938617090a43ec1a08009066a12da169c021014616dc043806d0fce27bc085c083105e1cec3cd810b10ba238417b428d870a410a145c79b234a3f9a051c02101461c843f388730de20a2c63782e72022217a145c06d011a27ba09bc06300be1b4a051c0a300da))) (q (ReplayFast.packedGroup 6 0x1be425b846113d61c241b681b507c62b344cf89a312fa27a46eb83130402090a14bc74301b20a5a0d9c6b51132249c07f908f113d015e02b802680e32fac3a382c480af015c259891480af06cc44d806d007601c431a860917d63f245e380f30b4212ec382805713663aaa038c1b300da00ec230800d0b16226c48a8beb060201443a28747058a03e4038870511d6121425b86f907661dfc1a78795007a38dc11089f712d221f2162cbeb13ae1d1422d845d01f208ae8f186168367003444d86b5043a1bec1dc822b0dee00ec0d942ab8a26143c3aa422b8d6a0a1411587fd0a960fea121c7170ac60aaa10ec2430d0219f431a905f211e44b20f5c54b011e061e0f5814b105101b616285c10c5e2b943b6808d0d7e18bc2e085ef058a2b940c390091e82003416f86331d3a011401d801509623a1c39c86f90b16014425b846113d601b402f8d99241a08743bf881710a2215413142df8c5e170417488650d7e061c804852701a629e404b920c82eb1afc3218174859717dc847808e858b245415ec8950527170431786ef0525090e2e190910cf905d62de90eb0e7205cc0ba90c30be507c62e1817902de054e12185f6801b003442581530c5e07c43bb427d870610c2117c5c3045e17ca138cbe10fc9090e0478fe10d0108be44c85c3113e19942f741bb9c063aea0acc6dd0db209f2009c1510a0a15642ce8e76801b00ec121800d112e170422c400d8026090c17c8051001a1a2435f86b5193a107472d84611242247c3bf87090df212140da871f0ece1b6c0ac81bb1299056624287090b161ea401e87950e2e279c4f88941020e02c472b400d82b20c0c00641f7920e0192006c15904860034736862f11e100363c9886705f24834006881514f2204c06b8649066635543eb415984be05640fb83071cd907de0ac81f704860be4117881514f2035c199832f0706086400a85c107cd08be0ac88c910ca25320fbc80d045e219443d41598cae1c7c3b387090df212140da86fd0026162c3d4815907c2103473689eb0aba204c21a8c31133a266c4d1898d146227a456c903908c2160c36d884111a6146441083bb02661c9c136866e82b30af4230871f04860be42e08159102a29e406b8a1906660cbc00a81f682b3090c3d4858b0cae1d9c38486f9090a06d402886fd0026289446489eb11321e8c21a82c501620b2c3bf803d0f2a041c49f8943127a250466b898d135224ac518899f13ce234c16f856320720efc3aa87cb04e213140ac42cb85f208f41c182ca858b21943d4858b0ece121402882f91aaa44b4199877f097e07cc01e87950eba27b44fa89f7146226dc4b488d302e211ac12542bd848620341178865057a035c3cd8438857b08bc432880d057a44b417e876509b610e41e8808c852718446fc860e837718c461e84770375097e2e083388487194c38f88770ecd08be4068e5b0bca3da41a289db1192018403183291a3908ae414910e802700ec00941538e3e23b2015c83d0b2d004e17886f900260b1424283770efe42bc1098e911cca035c7b18e6c80271be4178801300561dfc1bb848515260354490864b056239b464e837280570d541788013061e327417c85c10056035c183806480570cbc2fb84dd1cd9004e38f82f105f20d542e08013113221c447d86b51132170417882f906aa0a4c022802b081a39b40a985f7124a423c26b80f90cfa0d3c11783b882a70be4231889f0456151c03c402b85e20be41aa8929065d004e2e082f10df20be41aa815301ae0354242804506ee1dfc1878c9d04be226c2068d431ac20cb438882431e0e00ac009430f883a247a12fc6f905e2054c06a848506ee1dfc17c835504be0b2e1218ce9102e0d2c3e08d0701b1097e37c82f102a6035424283770efe0d542318ce90efe0be407d825f102e0d2a12fc34917ca11ba115c22b15ba0d3c12f819f059611ba0a9c5c105f20d54374832f05621034736841f193a249c2f985f7090a135c1bb877f124a1b3c07c85e102a602ba181c6bf1dfe219c3c942f186d20a4c177c35f06ce1be2173c1cd0c8e0e4a152c6dd0ee50a2e731860710863e5213dc065193a17cc0bc88c884cb13fc31b88310f4a16f42758f89156223e42998a210085049e27987c308c201443b68a05024e1dfc40b87a705b21214022809f0bae273c5fa875b03e60c5c13286f906aa0e0c25b83e30919049e502858b09e61f0c2308051047a0de4023812683171f0c02886890d7e13cc15289eb125e0a2c230818b0f4e1e943bf80470b1628141bc812793ea31ac2ee85d70162186404f8e2101e61be40938d99070a12da0c5c7c3051624bc35786bf18de2054361827b0f860a2c4978c6f102a1afc36186af10c62164417855905ce21cc0c5427b8e4216dc13d428b8d7e31bc40a86c30e761e6c737828b1a4e2214390872918010a96637881505490b5e29389b30e150b4e269890485571aa438a89de854f226446188c7056a19f43408c07215909be28e840107aa1b2c45142618d2a38c49254243a392461c03c41eb828a091c43f814c8073090c50782f5007209bc48a88d50f4e07aa123c38d0aa61d243ed42318e8e3a0a114c63b031e09047a58048842318ec02441998c7621cc7a58211118105761208743071a063c3ed85510aa6152c2e7800f22ca097209ac7431072091a076c0ed0fb5) (q (ReplayFast.packedGroup 6 0x1242e48d1680931cf43fe8897019e091c2a9882b0fc607b461c402b904a3772013c021001a00ec37c84f308c2245401584b700c2009c4f583e3009203de1bd858a80c31eec846877e80934234711877e8057008448a87fd112e20943a184590fb619e433988971ed20184024886b0055009e3fe8897030e009c35c854b03d629cc2bf40278b8a0c0444b84111eaa0f641ee857f08ba09fc00780650aa21aec09f402180660034010880d0076045401d80330e12003427980270d1623b43b386db0df20084406891501ee12dc6ef84851c2a1e6c73781f3097e175c62f89e50e2616a411282d90efe1eec0b789eb11360c044d983b081ef1d9c27987090d161b6c32b86fd101a38543cd873b1cde03dc25f89eb0bae10d44e48a311316269c46987e10cda208440f83be804f00840138914812f1a642b040278b92009c04680cf0df603ec64f40218066003401d87090ece13cc01082550c36162c1bf892e804300cc01d8709001a13cc010868b0ece1b6c23086f911da245402d84b7012b377c135848480b700cc38487670db623b400682f90046121419f82d900e60cec11b920a80471c24279868b0df206d41db82cd21be095c05889e5097e281429b89a902a21e9427f86631b4204b47a580228043003401d84f3006600842e481768043226401d84610066003401084f30ece1c2437c892f0b92025425b805b127e267404b900b05b204642c5877f1b3227aa04bc4b70b921c2437c8485025e2b3437b83b913d626cc50d839c80b711842798cd718be25ec0938911090a0db405e8d971c4e176c3bf805b140a293c2988745013102562e4889908c213cc04a809705f2202c43886f70df61d1419f87d9202203e42428c6d0efe05cc2c589f30a120de43ca861313ea13bc4db906482e71e9427f878a824f00b416c858b023b0de43bf403f8e3a00fc3f68ddb0ead025e2e4889905f202544388a1b0771025640582f9044621c2024c8970d72066a019c1ad012a00ec3b38657031600342798915066e40244f5876d013e076c16c84b70efe00cc230880d0f361cec73782251976012204ac03b201227ac3b38657031600342798915024e0c340c1876d012e11844068e151cde047446582b1012a06fc21040978eda162c37c83e3066e00cc267877f05b2025a093d009043600ec4f5865700a2003427986f90dfa245438384b702e61e4c23081c90efe1db419d81270b1627cc24286970d261e541bc89f513ee26dc52989c30ce20f9413681fd05c20a8210dc03b0ece195c0c586e50b920a9a019c6f907c600ca0f8c30105ad076e31d8793060a0e1429141c98f4e09f20d6c8970ffa20943a187dd1f220e8c61240498c32027c6ca8049110a47920c1cec1128d05d63d3844c82e7261c46d415582961bac34041098b921b94307402b912e202401580631ed103fe2e48bd681db13fc7c48873005d025e24280bd06da2742041c45b136620e4283896d14b901a6268909e8057225c40480ec804f2264154400d801a096400680271e8223b2006c02700da01a415e8027001a23b480485bd02ea1afc32180ff124e1ce40698109005629e474d8c330a3e218a036c03b061501a60348895004e00ec149830a80d3009c4768069101a0d62034c00d004e23b480486bf0f6a00ec37c84b708c201444f58d990efe1704034920d1486099c0418865012d01a63d385c10c5e29e435f8f350bde05cc53187390962211c6ba402780da009c0c180270b0e00ec0aa89eb0ece003425b86f9004e01b403481ad06aa00e41b585a30efd06b638486db0e7612dc4068ad91c2a1e6c0f98d350b7e05be21a83e30626466c4bc82dd1462195442e406980d2009a0aac0270f36203410d8ad91136104418488c902aa44da034c79b101a39bc70a8ad90e76226435a85c31192444c15881f102de09ec2cd88250d0218043b0878a804f06b44ce8027001a0d8c01d86f900d227ac1f1806d0e1222546508be9085a09e47998deb090a38d449341b39b32162a0d6c00d004e0d8c01d846100d227ac37c897b1efe1dfc0368197912a31dc41687a719de34f47ca816785d647da08bc5c10522030c05380cf11ca141408b861680d3295c0134057835a1c7438d86910ce20a92013c0270b8201a402b806d001a00ec37c84b708c227ac384843502ce1b6c0cb8a37147225f44898f7f159a1dfc24281d51229065e49788d3103a065a0b3c0570c6201a435a822f02ce24ba0cbcc3d1cc613fc805847b01f638346e6870501f2010c0e441678b02033c2a982d280d3170401380570076226c43b865308f62faa02bc5c1004e015c00681b300761be425b846100d200e4099c36b06da0f02034c06d0b16245403486190f522f1c0798fc70b421c140cb81a30576172c75d80c880d300340368709122a27ac25b86f900d228dc51c897d12263dfc56683c080d3003403686f913d61c2448a86db086a12dc469881d02ce01440998d99102e1e3c3bf80d919e608c43c582d9019e03e4283848506a601a40d1870482cf27ac44b821d052e1d0c3bf82390686076c486848482671c2436d86f913d610d41f186fd00a2195c6cc877f05b2121428c81b5159a04cc4cf89a3100627c44be89e9100e059a10ec89704660a5a0edd06903b621c20d9c057001a01b42e988ab11321ad410e86d703661ea401d84850dfa) (ReplayFast.packedGroup 6 0x1e947168fef0899065e3ee8a9910b60b1c17b41918f4e253473184ff187a11c447b83b8831730443ad87d1103e07e4139416f8fce053c3af882519f63e7432d40ed8f4e190c2de852b149e05bc0764027929a30f43188026830f073468582108307384c439417d8f4a03dc2de903b1f4505463d285bd02a105be61e8e4f202104e62de87a51d190486129804081ef1e94321837d1b66010c808823f1dba0bb400740758292069201bc2012151002600680090076190423084b709e61c2434d8037007203dc41f86f90f7601d41b68e7d0efe24742428a29139a296c0ea858a81ef00dc01c803b09e6118400480f7140a048207bc037007200ec25b82530efe0dc41bf8484806f003401d864109e60024384869b096e118401b883f0df239f451489cd227a121403a891d14b603da03ac00d00761be400487090c8212dc279883f0d3639f451489cd00ea162c502861b0bad01d600686f90e121904279913d00ea121201bc00d0076190427980090e121a6c25b8461006e162c30d813911060516045877e8273002401d84f3006e2814230891502430034384858b0c36190434d84b700821dfc0ff879518cd01061c48120806f00ec2798009006e095404a803b001213cc01b807504a900de00686410e121a6c25b84610082247412c8f1d00a227ac1f7914711721214514803712fa2a2c3bf4041827212da01bc041006d04e648a800d116a1904384869b08c20dec2058a29139a25f413584448243091402282330926114c0d7408b8f4e20b404582f510ca45a48fb411f839a38844228621008d04061eb80ad1b223bb207fc31519ee22e2020c2f50742010206dc6a3032102fe1ff86a5017e370205bc21f03e902260a28c17030d0026006800900761bf43208461096e13cc044891d04b20a8c038869500a2195c4f5858b140a0fbc45c8a29145627c44e6875b0eaa17742eb81f90402144428680bf016e1d2c2b683c6811300ec27984b708c200240198915001a18ec32082d901e61dfc023806f1c421a543e783a70df101c641682590f4a19442de840710c2216437982af17be1cba037c6e50b92184202fc38f020100ce66787a5005a404447c4009801a002448e836304b20a8c019803b0c8213cc242805113d61a5405e83ef178622e2019c82d013e19344a24009807613cc2428767006618241bd858b096e11848468008806700ec02889150076121427984b70eda027c019836d06e21be400b877e806700343b6858b096e02f423080330f9e005c004c0090efd00ce006864104c2281c37285c90065017637280fe8067228c038401785ea0e240b98492801b00341288017082e02241c0803315c2203439d879b042a232c49d893680670034128801707020be40cb84532022047c06d8032802f05f400682510076017400b81a900be13cc230800d04a2005c01d805d0e1212dc1a3868b0271005e01d800d090a005c23083570076121400b813908c212dc0b7877f06e2017438484f308be07cc70a4017807600340c584f314e2005c44d89ea802f00ec25b800d024201440b7877f031613cc5388865002e06b471b89f7130625a44fa89b713da269c607894d0b161d9c02e87a3027207fc38486570dfa11d4833818300de207c34f418b807612dc0b7877f03fe0dc402e870908be04e202ec03b096e0034090865704a205bc3bf89c10ece01743b6818b09e6011c2c58fc51c42121400484611b061cec70a879b011a219c8098ced0655047e0068417032e187c2288873051101760068a710d7e18bc02e8a79117a072c6c0873910e6215446b405d8d7e003453888670c5e44047e285411196254c20d83930aee017424a848b023d02ae05584a0835b1e544a6858a833725d48534197801a0e04044841702de1b2424e82f3223d036e006841712aa3dc44814033801a0e0404482f902de036c429803280bf2034006816f011a38543cd873b1cde114c07d85e71d76219c4348217088236bc02f8f670641060e1b8803d07d6429c4b9897513621ee42d784a88273226409c800c82df003417a82510f4e094c0b7417d853e00320b9c1c508a6128a09cc227102a29e409c8d6282df0e2416c80451b1905463218534827f338c087412f825e338c45d412f8e86331c82882711c3904662e0847710e101864cc86868067242c70e40279c9a13f2010c5710aa900360308021004e24740068e671e2605f401986cd01be3b02030c021001a00cc01d84f30e12018412a861b01ef162c04ac02d10d63b12030c021004e0d8c03080390f7621d433f406180422474019803b0e120034279868b0616118437c802706c62254650882d18ee07bc36b8ddf090a01844f287130b52008401d8033001a31dc27984610df2009c1b180df1a7a27ac0cb840707c61dfc711858a80c324743848c5f14b6162c6a2886b005900ce0de8020804f008425580210066008412c803b004e1c24230800d09e6008444a891d00a233bc6508c770346065c3ec877f11d231442c5405b9c961d5a024c2f9070601f2019c819101a077a013d2410043003401988ed0042009c48a804900761be4279805b08c238548468a3f12c9016e25b87670e121b6c345809480930084019800d00761c2427980490c3603da024c91505f200843fe80491a2e1e6c248802a8093009c01d805b1229009e0108027122a)))) (q (q (ReplayFast.packedGroup 6 0x96432b81d502fa02aa013c03b08c212dc37e81d500061c1c00485d3122a1d9c2e0862f0da21db4572858b2022003c11c80d9019e009c37c893103d6015c4f58001086a26748bd848105ba069c020877f03fe3dfc6cc879513f634044bf897900a21fcc344816317ea262c26487330d4e1d6454a8c790c1a12fc02c834f0bf207644d04041801218bc2e08ae520221b4400782390eda1e9c16c8231008a098c919885a804f2454001876d00761d9c23080090082016c01340ad8efe044c0d940ab8efe21e402dc77f01ee1e542c540578602170431786d103e22b944d9810f001e286c55c83b2804f000c01d84b708c2075400485c10c5e1b4405689eb0b9e02ac3bf80f703fe162c059802700a2195c7ac89f713060c4c1f08187090a0ebc01e849d05ba016a013c5c10c5e1b4405985cf104a060c1148027048221cc02b40b38b9e2b94808800f14360bb4831823905b614144cb828101f102ae00486d10b9e18bc2e087a7024203b40e48a450156015c30886bd0d82139c86385f481571e9c17a8873015635b2056c00900061b4431785c1007612dc23081d5015a1dfc0ff8a8b12fe2fd471d86570c121d0c5728ce30216003c2828d7b05da033c1a9823501f102b601d8136815716ec73040579a8e1ccc39781cb038a16ec007916500ca09dc056404f87aa417c880403788922852013cfa305e6100c055400380760024013800300da0514004803b096e009c38481d5123a1a3c23082590cae014448e81d50dfa170406f89eb07de03fc45c80b11452288c4f8897d006e42a44d3875503f212fc87881df090a18c478080b30b161d2c26684c500b2199a001c03b0e120754013891d0d1e12dc23086fd001202e43c7825900a2195c2058a291456288c5168a2f1402269c48981450df224c463d8d011b821dfc10081f90ea20a2c2c5882d02d213ac04c81170ca6000c1da804f0a7a015c3e682c30fa1013e48e81010f2e013c29c894b0311015e4f4853d125a1f342c7850d0a1625bc02b4003813225f4028870903aa1bf42e989eb085e37bc2ea88ad042e0794001870109de255a08bc82d022e219448b41458152118205cc03b03aa009c25b8461001202e437c893104b20754384891d0d1e3ac451489f100a21d5451789131a0207e41008c7b0efe1bf4145858b099a1314080c82d02d21e9c27580990eea25cc543866e817300ec38481d5004e24743478461001209642058a2913e225f425b825900a2075432b8bcd0b8212dc3ab81f90eaa12fc0ea86fd1e3a27ac50383ef0162077c8788631090a162c78080b3099a131444940a9870e21944a681ad0289009e013803b03aa24c437c81ef0ece1c2425b84610dfa002405489150202014432b8bd91b7e28a45158a2f13e225f4500891314fa0c4c21f877f0ea208040fc82d9090a2f1479990db017227ac0c5874b0322059a080c78f0e863f540d688170c1102263f3805106f60222054c0270076075449886f903de1d9c38484b708c202a44ce8915020208f484682d900a2195c2428bd91b7e2f340da80b3145202e415f89f10af625d2080c6f90e1211840ea877f18f6065c6c240a988c2075464a8001042a27ac32b86f903aa0dec04487e71b0a1dfc846860881132294412874304821f6c0d28e2d02e9009e0f7803b0ece12dc23081d5001202243c7810102de27ac113877f03fe1e540d6858b0e8e1d1423d8c3d09fe009c72780a9149a1a2411184f4844f048448a416f807612dc23081d51bc628a44be8a8b0efe04de0908608820311840ea80510e860dec0d681370efd02260f7803b0ece1c2425b846103aa1bf4004808900a2195c5e68101122a0c4471d839f13ee2fd41ff896914560fe470b870f0d1225dc013858b08ea00ec090917f0efe0e44242410183de00ec25b846103aa27ac1f7816e811300ec004846103de1c2425b81d5020202241138ef1145227c41888756844f1c240ea868f104a0dec3a184610fce04dc0c7824104921dfc0ff819b04470f84680419b914a1d0c19384f50f1a297406c91e30b9e0972080c03b08c20dec0f784b703aa27ac1f7810102df0c441cf41018076075425b89eb0002258c2c5800908c211d40f787090fea04dc3bf81ff03521214080819a826f0bd43d3816e801b003409b41b9801a06e20f0c00d03c1087e00688a6843b0034342421b801a0a1a10bc00d0749085600683d2800b003400241fd801a491a0fac00d049907be00688b483db003441a41eb801a1f3a0eac00d0c81023e0068428811317041c6808f0112173c37b81d48203003432084b713d60fbc37e810103b622cc503839f145202cc10089f10af5076e3fa898482030fbc35080b91b8102b608083d513323322047c8a503b602248b280ad07b209fc18480650aa61adc04741df8bde17d434480b101fd076e45186b30ffe07aa0eac5510d0d060e3178c170d82072c20281830e6507262e682e722c9066e01e819a82fb1e9c416804b0d1a0bd4432886115720f1207bc6430f4a16f407b817d1f460ad415788612022071421d41bf8dde398a0dec82d143906be4328d2d11fd069642c8e2d0fb5059e3d38233034a40444758167001d05ae35585c30e6205ac340835110ca0e3491d8e550bdd0696180814b01f61bec22e8901034905564518154832f1f9c0a78743071a20943ee87db032e) (q (ReplayFast.packedGroup 6 0x2d9a037c00105f220b4528838119f239ac43291b30342403469d406b81aa0e144858a84806b00043d282f90702242c3a18df7123200c427c803514cd019e000873b044a0ae2031c00105f20cfc03b405b88f6253202bc689081500863778020801b1bbc82086ef04b224742de8f650b4e00345ef81c3016d001e0008397039a4964003838680ab000422a806b19f2074407d91d919b1013600086430099014e00085c10c5e096c572805319c611443768d47183a15dc35e82091421014e000861f07021704317825b0d923154031849b0aee07a4439404f8002083c1028fa303ed010618680008073066c1428614803f3bc445886951709005e2e486e5196d002634a85b1116100060008039003e002401d84b70df211fc3dd836d10621dfc31084848013007c0008039002e19fc0048f4505c612da004c0010072007c00b8355011e0734004884501ee191c1738047025604a40699011001e01942db82f3218a1ce40298f7a803f000401c801f00761be409984b6803f000401c8355024219fc01d81d5096e1c241b88485003e247412c801b105a11541f8868f0cae01444f58a5107de219443488b9117628a463a89f10f1e1e6c7ac8460803f00ec0008039024219fc25b8371090a0d5400f879b008227ac180866b2352242c417880501d5010601d84b7003e010402886570ece07bc38486fd03aa378c02b8a230d1e1b6c4d3866d19be233c3fb4041800200e40908040803f00ec0008039024219fc25b8371090a06a400440038382047a000c0030f361cec000882d007624747628d35003e015401d801f090a000c39d80011d8a20b4312877b0f36096402881d506c6247438487a900221a3c37c893100da06d47588dbf1a02027451780b103e622844898a5513d637bc1688652803f000c000882d0c4a1e6c756801f0dde18ec8a88610803f000c000882d0c4a1e6c01d873b1d8a07541b1891d0e121a3c008893100da34040f9804f003e405a008cd351d8a004202ac2a31c36016c47f819f18fd013e39d80c31f92405a010c5bd0b6626b403a81951e09007e0018001105a18943cd8ead09d61cec76285c10c6a019c03f81571b0e074c06483aa803b0e1c3778d59000e219c30c809f0c1e021427d40118a2a256469e91d2800f119c21540018006004401d891503aa12dc3b3808d01f6001c0f586f91262000402784f300aa1a5492d848480031e6c39d86fd03aa1d34010806f003a27ac30c862f090a000421a84f3017a267405f80a513a201442b491310f86223a003c0110006245404686f10f361db401d80e9003e001c04781c508a628cc04b805a811f005c0e6838b108a0264040845301de05cc24f83fd05e605e4335808e81331e6c39d9011001e1e1c31285b7046e140c42c80eb18e203141fe402988ba00a202dc4b700b627aa017c5bd0c6e13fc01791ca80ab1bc403f879b006618ec0e180f10332093c0238123088e05ec399404f8f36089439d8ad90b0e17043178a45013201fc3788ae50422184402283ad033e064c72788270082015429281e3041621c47d1863900ca087c0bc804e80ab1e6c39d80550e6502663cd862f148a0894808800f1e3602646388811019a18e204cc73b0f3649a43c3409781f63aec1f640078f36089439d8ad90b82025c808800f011a23fc3c382ed157249a400383af03f9025e31785c10f361cec0e286f10e6618447d18055033e43b2048c6f1038a18bc1c9873321c242ca042c1c50b7a01d637886370e6d016e27981d5090a027c8a340558d822952010c8a30f361cec37285c91a6a008414c80550296055417286b1104a1fec08d40558f361cec296829c80431e6c010873b1a6a1724372805d11462ae4007814b02aa1a1c358813d19b62c32010c5c911461aac31780910bdd00762e4863b0039007e3cd873b1a6a1b9400b808d19c60a640e280fb1d7601d200ecd951d5a01ba008c00303de00ec48a81d5096e1d9c384808d0102016c34786db00221be44988e7d1b82340451180b103e6269c33086630a6e056c00f84f30436081c32b801d0efd007e48a808d01f602043cd873b0b8223d47f28a550b7217440dd821e802300ec384876700b61b6c48a8003011a03ec0c08081096e07540f7847501d2338c3bf8ebb1e96007c10e84f3017e05dc02a802122fe00446d4848480ab075434784b70dfa27ac4448001010a451c8458a2913ca07ec02a89cd012d007e48a8003011a03ec0408ce31d763d2c01d80e90efe1c243b3805b0db61e6c39d84b703aa07bc2c381a900823eec24287a90cae021c26d8ef1237e382406780990b7228a44f285390a7a0a0c08781b912fa13dc00f8bf911cd016e48a8003011a03ec040873b00761c243b384b703aa07bc2e486fb0c2e184427f85050c32162c06780570df2016c279869b040e39f43bf8a29016a2734705405b8b9207547e48871090a0e344518051203227aa02bc9150b92023407d86fb0c2e141406784ff0c2203a46d780570a110166451814b0222005417240218f361cec41289650ff622940ae87db147e48ec3b88bcb0041015e3cd85c10e760234676829901f61bec0678ebb0c223eec0a485eb015d01064b28a3f1fc9009e35b86b300c9000e0048003007612dc230802704b20a8c02889eb00821be4056882d0f4e05a41498c7f0c5e1b440d78e1a8083) (ReplayFast.packedGroup 6 0x3242a685e906a100b60fa803b0e1227ac3b38005090a089c37c80530ca60da41b09019013e0142002c057000a2284079802d035a04cc5fd8c64800b015c00280710c8e1bbc2e081ad0266183c35e90b4800b07d401d805704b2014448e800508c201d451489f102a21dfc01681330b1612fc14d415180ae001441687a702d2060c31a84eb0341015e0fa803b02be05443bf800503d611842e0802d0266015c0cd858b097e28a402887952471057e48a8005036605460a8815f12290546002803b0ece014c497400582a2034c00281a882fb07d48c788b682eb0f8407b40d583ea3cac52c403782a203c4224832701aa00da0b2c03b0df904ee06b817d18e2059208fcf4b02e900a63cd808500921cec079808d0eda117407d80290de2058c1d8835314663d2c0dc88e701fe242203ecc7103cd019e078879b010a2b6403280d7030e047c079807d0e7644dc0338a2722ba04ec0a081608287012439d879b104a16b483888850f09032e2e0862f02ce032a049c0eb0f66024c33b8c7101ae050a0c0c001220105ee07980f1023e042c0c08449198600a466383d5037608320a9c5c3114602b40c581910e8a05340a9404f8f4e17043178a4502ce0684027822d0e8e08c46c3820304c621cc7d1884f0e5d00e63a180f10492063c01c41118216000a013c5c101e6228c08c800103161d140a68026806f03c401b8cc70301035675c811080af035449385c10336015a013c8a302aa009c2e182ca82bf05ec0d2812902be0f245f5411981e6228c2e18870800304640004049809200020ddc26f0001024e049800083670cec00041af851a00020d6c25f000106ae0f08000834b0cfc000404180820f320d0c3f70001066e57480008333071c0004195935e00020c9c3310001064623b8000827704ec000418b901600020c4ca0d000104360868000830f0bf40004183873600020c0cabd0001057e0af800082fb3994000417b924200020bcc8fb000105d62bc800082e70bfc000407980f200020b7d1c9000105ae182800082cf096c0004165887200020b1d1a300010286050800081c30384000416186de00020aec6ff0001056e454800082af373c0004155911600020a8cf5f0001053e7738000829728ec0004145999600020a1c67b000104fe5088000827333a400041378912000209ac413000104ce0b080008253470c00041238c4e000208fc8370001046e7b8800082273a2c000411199360002087cd150001042e1c080008213105400040d781ae000206ac0d500010346068800082030be400040ff864a000207bc333000103d619a800081e70bec00040f188020002077c209000103ae109800081d30e5400040df870a0002069c3970001017e3f3805f029d00160008005070d01ce00082f900e5032e2e0862f18c102ce065800080e73edc16a80730f823afc11b8f4b014b03cc64f80a480a70adc000400380020be400180530242033c040882f0a0e1bb40468e0d1e961bfc05940cf80020be409f40cd800218ec0e689f912d603340d18473082616ec0eb90ca819b00041ad896a8193172437b8ee080fb00041ca807c805f00cc01740c7800220b43cd84eb2392189439d8a4b042605a40ab8c71202e44dc1e891e2814f170c04e407f8002029c3cd80850e762b642e1806501ae1adc2fb84db00fe08dc17e8d87231a1d02062c4ff0b921bec4d2402d8b8200b2061c04100021f9c1e68a4b16a10136000879b234639bc66d879b010a04f47f38e6f0afe1cec05682950dd601341a8806509b206e205fcd8b11e501fe00091c9028602bc0d5835118ea38ba030c001071a172437282a90b1a01fc8e486170aa6018203fc0010b92163431d810880df000405b879b0e761dec037807e8173000405b879b0e763d2c2c682b8815702dc3cd873b0dca289c05580b906a2050c63840bd80020e0417c8d3519da043a05cc79b0e761da404281e70dd6071402683db00c902de000879b0e76292c26a8213091e3d34638407f847601fc28a845723c902d60008ad908261e6c042806501ae0bf406e8a6d0e761adc2fb85f309b647240a180af1a6a181415c40a78f3602144b287610055012e41680a71c35001e02588650d1a0c7441686ef1c36001c6ac88e3001e03f4283872d0f1901ee000807b037902ce000838105f20d3c641861708a635ea056ce89000102ae51381ab0b7615d439a81c52051004e00085c1101618bc2f783f70d7a004a00cc0010b8220943a1862f0da2096c5728c17021614141fb91710c9e0062052c001060a01cc11b87d9018e278204fc0010b9220941c68743013a3ce426580d909d6154c3d382cf18250276000838d08b102663d684ff149e3d2c775409780020e0417c813f071a04d2042c0010e76481202fc5bd0f4a1d0c412875f1bee04e436a81dc809b04f437583188063000403582f90b7a1e94321805f0062010c0a889bd047e021410f804d1f46178c2f691231cd221c43be885c809b000432182f90b7a1e940268747046e3c6c480861d0e62059475d40858c8616f43d286ab02d601343758f1a80d70004119838301e900c600085bd0f4a190c29582f90e863f540188237009a037403c85d11f46305c891875e80bf00042c382f90f4a017c035402f8f4a0214017826510e5023e00080f700f62d7203bc623070d01d603683991de2))) (q (q (ReplayFast.packedGroup 6 0xc03587a502020014000837f0eda13fc24280a100da36840118f4b0dae0c8451980f8802707d401d80030df200040288041211a086c3bf805f0b162814009803b03ea059423087950002014410d87070fe613cc0028695090a02841bb803d0bae02ec4e781db136a31a2009c03b01be05ac0418072800700ec00180550ecd000e001810b0029000e0fa803b0026000427980050d2a22c451480030032162a001c03b139a042c0028461000213cc52d80030e1100660fa803b000213cc03180a1183602c40858121019e056c48c40138076042c02087670026005600181ec802700ec0fa81650002014401a8a050b1642343bf80410ece209423087f30fea1fa43f3810b08ea13cc00286950222033c01c87090b0a27ac52d86db0c3627244e78c5f139a04c43ea8a31134e26d44f281db0f6e26ec50488d30cc21c5c4a888230a7e06dc2568170800b247448a803b03ea0594000801300ba28142c585c9002a02842428707123a00140f586f90ece1184279809d00a2005c3bf8377007a1e541bc80db13ea2fd466989b71456039c529831b0f01005e01d81390252014c07d88eb1365005601d8013123a1d9c00b8608802707d401d891d000a07ac37c8461000213cc384821b0d36195c028840b145228b44f889cd128227a42e4801302ee12140da8e2b0e3a1b5c19080e3002a162c50283791ff20aac477875b0efe02c4082878f03e60d541b48053026e016441d401583ea00ec3848001123a001437c81eb043613cc34d840b145a27a42e48177002612140da871d0b521d9c71586d7145e244c3d284ff002a1dfc0218a33196614bc4f584251ade028a00ac06b1229004e0fa803b000a1be4000821b123a07ac27987090d36102c51489f100a211842e481271229001648e89150216000c01d81f5123a1d9c230800109e61c240f7869b000a162c502861b00260114122877f0f2a23bc32b80970fce0aca009c1f5007600040028a050b1624740f787090216040423084f3034a06143bf879511de195c04b838d182e04bc068810901e9001608581010f4a242c2bf80630002048406780c5222e1bdc0ae91d0800300043cd8085019607d401d80050df2000456c879b010a019409d870900da004c48e882d01861dec3478625002a194c00d85c1035605cc2b38018803707d401d80010f3604ec56c808500ca001437c806d00262474061877b105a189400a86530e121a3c0c98093003312140be89ea802b1cec2e082d10159004e48a81f500761d9c002806d0e121be4000879b010a2b642c3873b020201242e0887111e61f9c3fd80130d1e1b6c10f91bf035e279424280e11c51004e000873b0b82040443888a300fd0016000879b010a032c00085870f3604ec56c8135030e01bc08680b5016e0214032873b044a289c05c8fb907a20b043fd8067043d000601d8005090a004c41680190ca6000400a874702de006c0128c7f1c36067c07e402583ea00ec37c891d0e120d844f585c11899006e009800102d2001c0fa803b0026000412c8051105a247400287090d1e170400d8a291de222e413a83e123a634f438182ed1562055c01686010be5006e01d81f5002600040b4877f000a121412c801900ee162c01e87a90b82118405487090ca60d9402889f11282006c3ab8755099a02c42628103020e03940d8802480030064009882d000a00040df862f18fe386c87b81a0800307d401d8019000a009c1b486f901ba194c009825900a2247424284610e1201b43478361036a3bc44f58a29145a03cc45089f1128227a437a800103120a2c2c587a914161c5c15586d7020a145c071822a804f004c03d8007007607d400284850032194c009807b0efe0d9406e825900a220b448e84610e121a3c1c38077015221a42c5803d004e0364110872d04760b248e9802d003627dc5fa89691456092c45c81f302e900b606b8f67094603fc250402783ea00ec0098005123a09641c3886900ee1c24347807b01ba014403c81a100362fd45158ef1117209d41f091d301ee180c10c90ed1d7202ba00dc03b002609641c3886908c202a4028882d0eae1d540f984bf028a053c56d85f6803300ec0fa801304b2006c4f5800500aa1be41f4833700a22474242804b022e016c384807500da1dfc2c587a90d1e06d45148a2f1c8a250448981588027245401d805b006200dc013802d01e6001400c86d10b8218bc57280131366059c808800f10ca073c11c906301b20d4c30681a10e663bbc0778fa2806300b40188914806f009c047802d000a044436885c10c5e02442e7800f02ce00dc0d08281037500de28290f30c25004e2e08013030221c435e8dbc804f009c48a40318b86228c05381190316054c0c887450d661adc0a6815500c9009e01d81f50e120014242802d00621be40da81ef0ece016c04487a9004e3bc434786db207900c6090803702f6228a016c03b0ece24bc01d8461009e1dfc01680570062162c3ca810103d61be44f580190b8218bc02880d5097e17d42f78001043e1aaa02bc91500ae013e01687a7000a03b43178a45008a05bc027402d807607d44f58767000a1214384802d0efe020437c843506ee406410b8196810324540168057821605e4080811b019e1704040882f0a0e02b4706814b02da01e402b821f182e14042a784d70fbe331c09f40578dee) (ReplayFast.packedGroup 5 0x2cc6384009800e000c3cd873b0b7a00cc31b84ff0132472a003c03b03ea05940038003105a189400084f3123a1dec00286f904360144384869b00da22c451789131446262c51489cd0cae1e6c39d8ec509d6162c0b180c702de186c705811f0efe44dc2eb8a3d13d612fc26180b107d239bc63882d10ca60bbc21785d513f6243c1dd40078076001437c80010436000c3cd80850e76089400381630a2a3d2c8ae800f122a01240898009017e0ee40d1819d18e2058410f400980061e6c00082250e76001c28a800f02c63d2c07d80a50641001e0fa803b00061e6c00080050df2086c02884f30e121a6c03688b1145a27a411287670e7613fc91e8915031a031424286db1c5500160028003016e1e6c042873b000208940888007005e05cc5138163226e0024005821f01e2173c4848141028e01f2005c2ad0009002600080030f36001401781630222021409e80610155001601d80030f361cec008803b03ea07bc3b3800109e61c2434d8003016e1e6c0b98005043a1b6c005800d18363f6400491bf016228a409689e5139a1c5c2eb81a7097e06547379071226e31c410f840502fd003601d8003016e1e6c04287e7010e2594412802b00721d82005c03b00061e6c0428001022a02844078122800b000c3cd873b0b9202f448a400383ea00ec00084f3000a1a5400180130df2005400c801704b20a8c02889eb07d2002c51489cd0bae27cc0068020803307d401d801500261be40018461000218640508017105a0964151807100a227ac50283e9001628a43778e1b128a27c4820886508fa1d543c788fe802f000c48a401583ea059401d8005000213cc00986f90436014434a806d116228a44e68015147a02c42308069145e244c51689e913e2000c329870910ee1d9c00c858b0cae0254762848506d221b43a381b5051e38ac0c480c10db208f44e2803f13561e62009c1f50076118400b800109e6001434a801b005e28142eb89cf17ea004c2c589cd145222e41f0801d05361dfa00ec7a701d20bd44b5810f008a07140cc83a8803707d401d8013000a118400084f30e12006c2c58a5b139e27345fa8a29003e07bc045811c8037000c03b8914802f00ec0fa80130006000427980050d2a186405080d3002a00bc00e81cd140a005c05885dd139a28a445c83e11ef6127c4b582ed008e41cc2154017839a00bc069812b024a011c21589f90896033200ac03b00060004279870902ee186c435858b1d8a2452009c03b000609a4028400383ea00ec0008461000a000c00980150b1600642798695009607ac00b88b11ba21dfa00cc03b03ea13cc384806d003e33d452d40158076)) (q (ReplayFast.packedGroup 1 0x12d43128163202e03ac004872d1c35002604d8005922a0004001879b0012058c7a58007000a040402481430052023407d81130de2087c519804d0292) (ReplayFast.packedGroup 0 0x4001873b0f36001c002882d0ef6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458781 : (runProg 6 (evenMask 217) (s2458781,get4 s2458781 0) p2458781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h107 h115 h120 h122 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2783 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z3806,Z863,Z863⟩,Z1508,(R u107 Z2201 107)⟩,⟨⟨(R u71 Z312 71),(R u59 Z3060 59),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z3948,Z1041,Z1041⟩,Z1610,Z2325⟩,⟨⟨Z550,Z3319,Z550,Z550⟩,⟨(R u121 Z1255 121),Z4029,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u107 Z1783 107),(R u107 Z2425 107)⟩,⟨⟨Z686,Z3569,Z686,Z686⟩,⟨Z1402,Z4112,Z1402,Z1402⟩,(R u70 Z1951 70),(R u115 Z2636 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2821,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3868,Z898,Z898⟩,Z1528,Z2237⟩,⟨⟨(R u65 Z396 65),(R u121 Z3144 121),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1079,Z3970,Z1079,Z1079⟩,(R Z1637 u128 128),Z2345⟩,⟨⟨Z574,Z3378,Z574,Z574⟩,⟨Z1303,Z4049,Z1303,Z1303⟩,Z1830,Z2463⟩,⟨⟨(R u71 Z730 71),Z3617,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1418,Z4144,Z1418,Z1418⟩,(R u71 Z2002 71),(R u115 Z2677 115)⟩⟩,⟨⟨⟨Z187,(R u115 Z2849 115),Z187,Z187⟩,⟨Z963,Z3900,Z963,Z963⟩,Z1547,(R u107 Z2259 107)⟩,⟨⟨Z443,Z3204,Z443,Z443⟩,⟨(R u7 Z1124 7),Z3988,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1694,Z2368⟩,⟨⟨Z612,Z3434,Z612,Z612⟩,⟨Z1356,Z4069,Z1356,Z1356⟩,Z1879,(R u121 Z2523 121)⟩,⟨⟨Z771,Z3683,Z771,Z771⟩,(R (R Z1453 u25 25) u61 61),(R u121 (R u107 Z2093 107) 121),Z2693⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R u120 Z2910 120) u128 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z3925,Z999,Z999⟩,Z1575,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z473,(R (R Z3260 u123 123) u128 128),Z473,Z473⟩,⟨Z1174,Z4010,Z1174,Z1174⟩,Z1733,Z2392⟩,⟨⟨(R u6 Z647 6),Z3505,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1381,Z4090,Z1381,Z1381⟩,(R u6 Z1918 6),Z2573⟩,⟨⟨(R u65 Z824 65),Z3756,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1481,Z2145,Z2750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z3818,Z876,Z876⟩,Z1512,(R u107 Z2209 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z3953,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1614,Z2329⟩,⟨⟨Z554,Z3323,Z554,Z554⟩,⟨(R u121 Z1261 121),Z4033,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1799,Z2443⟩,⟨⟨(R u7 Z701 7),Z3585,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1406,Z4118,Z1406,Z1406⟩,(R u7 Z1965 7),(R (R u115 Z2644 115) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2835 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z3876,Z925,Z925⟩,Z1532,Z2241⟩,⟨⟨(R u65 Z405 65),Z3155,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z3976,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1644 1),Z2354⟩,⟨⟨Z578,Z3385,Z578,Z578⟩,⟨Z1312,Z4054,Z1312,Z1312⟩,Z1839,Z2472⟩,⟨⟨Z745,Z3623,Z745,Z745⟩,⟨Z1422,Z4151,Z1422,Z1422⟩,Z2011,(R u115 Z2681 115)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2889 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z974,Z3906,Z974,Z974⟩,Z1561,Z2263⟩,⟨⟨Z451,(R Z3209 u122 122),Z451,Z451⟩,⟨(R u71 Z1142 71),Z3992,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1701,Z2374⟩,⟨⟨Z619,Z3441,Z619,Z619⟩,⟨Z1365,Z4075,Z1365,Z1365⟩,Z1884,(R u121 Z2531 121)⟩,⟨⟨Z778,Z3707,Z778,Z778⟩,Z1458,(R u121 (R u107 Z2102 107) 121),Z2710⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2941 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z3933,Z1003,Z1003⟩,Z1581,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z501,Z3267,Z501,Z501⟩,⟨Z1194,Z4014,Z1194,Z1194⟩,Z1743,Z2411⟩,⟨⟨(R u6 Z653 6),Z3515,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1385,Z4095,Z1385,Z1385⟩,(R u6 Z1924 6),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z832 65),Z3762,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1485,Z2156,Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2792 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z3858,Z884,Z884⟩,Z1517,(R (R u107 Z2219 107) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3103 u123 123) u128 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z3957,Z1057,Z1057⟩,Z1621,Z2333⟩,⟨⟨Z561,Z3337,Z561,Z561⟩,⟨Z1286,Z4039,Z1286,Z1286⟩,Z1816,Z2455⟩,⟨⟨(R u71 Z714 71),Z3594,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1410,Z4132,Z1410,Z1410⟩,Z1979,Z2661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 (R u115 Z2839 115) 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u115 Z931 115),Z3880,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1536,(R u107 Z2251 107)⟩,⟨⟨Z421,(R (R Z3179 u58 58) u61 61),Z421,Z421⟩,⟨(R u70 Z1100 70),Z3980,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1670 65),Z2359⟩,⟨⟨Z590,Z3413,Z590,Z590⟩,⟨(R Z1319 u122 122),Z4060,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1849,Z2483⟩,⟨⟨Z752,Z3642,Z752,Z752⟩,⟨Z1426,Z4161,Z1426,Z1426⟩,(R Z2034 u56 56),(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2897 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z978,Z3910,Z978,Z978⟩,Z1565,Z2267⟩,⟨⟨Z459,(R u59 Z3230 59),Z459,Z459⟩,⟨(R u71 Z1150 71),Z3998,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1710,Z2379⟩,⟨⟨(R Z628 u69 69),Z3470,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1373 u123 123),Z4079,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1892,Z2557⟩,⟨⟨Z787,Z3713,Z787,Z787⟩,Z1469,(R u121 Z2109 121),(R (R Z2725 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z3938,Z1022,Z1022⟩,Z1585,Z2306⟩,⟨⟨(R u107 Z507 107),Z3274,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u120 Z1202 120),Z4018,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1747,(R u107 Z2415 107)⟩,⟨⟨(R u70 Z668 70),Z3534,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1389,Z4101,Z1389,Z1389⟩,(R u70 Z1938 70),(R Z2593 u122 122)⟩,⟨⟨Z840,Z3778,Z840,Z840⟩,Z1490,Z2165,Z2762⟩⟩⟩,⟨⟨⟨⟨Z35,Z2797,Z35,Z35⟩,⟨Z894,Z3862,Z894,Z894⟩,Z1522,Z2223⟩,⟨⟨Z368,(R u121 Z3137 121),Z368,Z368⟩,⟨(R u6 Z1073 6),Z3964,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1630,Z2340⟩,⟨⟨Z569,Z3372,Z569,Z569⟩,⟨(R (R Z1294 u25 25) u58 58),Z4045,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1825,Z2459⟩,⟨⟨(R u71 Z723 71),Z3613,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1414,Z4138,Z1414,Z1414⟩,(R u71 Z1994 71),(R (R Z2672 u51 51) u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u115 Z2844 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u115 Z942 115),Z3886,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1540,(R u107 Z2255 107)⟩,⟨⟨Z433,(R (R Z3183 u58 58) u61 61),Z433,Z433⟩,⟨Z1110,Z3984,Z1110,Z1110⟩,(R u65 Z1679 65),Z2363⟩,⟨⟨(R Z602 u5 5),Z3424,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1343 u25 25),Z4064,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1860,(R Z2487 u128 128)⟩,⟨⟨Z761,Z3660,Z761,Z761⟩,Z1442,(R u120 Z2049 120),Z2689⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R u120 Z2906 120) u128 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z984,Z3918,Z984,Z984⟩,Z1570,Z2276⟩,⟨⟨Z468,Z3253,Z468,Z468⟩,⟨(R u71 Z1156 71),Z4002,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1725,Z2384⟩,⟨⟨(R u6 Z635 6),Z3481,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1377,Z4085,Z1377,Z1377⟩,(R Z1902 u69 69),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z792,Z3737,Z792,Z792⟩,Z1477,(R (R Z2140 u41 41) u58 58),Z2738⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3052,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z3944,Z1034,Z1034⟩,Z1603,Z2313⟩,⟨⟨(R u107 Z516 107),Z3283,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u121 Z1246 121),Z4023,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u115 Z1775 115),(R u107 Z2420 107)⟩,⟨⟨(R u70 Z676 70),Z3563,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1393,Z4106,Z1393,Z1393⟩,(R u70 Z1946 70),(R u115 Z2627 115)⟩,⟨⟨Z854,Z3795,Z854,Z854⟩,Z1496,(R Z2169 u122 122),(R Z2779 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z3808,Z872,Z872⟩,Z1509,(R u107 Z2203 107)⟩,⟨⟨(R u71 Z313 71),(R u59 Z3062 59),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z3949,Z1043,Z1043⟩,Z1611,Z2326⟩,⟨⟨Z551,Z3320,Z551,Z551⟩,⟨(R u121 Z1257 121),Z4030,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u115 Z1784 115),(R u107 Z2427 107)⟩,⟨⟨(R u7 Z688 7),Z3570,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1403,Z4114,Z1403,Z1403⟩,Z1952,(R u115 Z2639 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2829 u51 51) u56 56),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z899,Z3873,Z899,Z899⟩,Z1529,Z2238⟩,⟨⟨(R u65 Z399 65),(R u121 Z3148 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z3973,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1638 u128 128),Z2346⟩,⟨⟨Z575,Z3380,Z575,Z575⟩,⟨Z1306,Z4050,Z1306,Z1306⟩,Z1832,Z2465⟩,⟨⟨(R u71 Z732 71),Z3618,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1419,Z4145,Z1419,Z1419⟩,(R u71 Z2003 71),(R u120 (R u115 Z2678 115) 120)⟩⟩,⟨⟨⟨Z188,(R u115 Z2850 115),Z188,Z188⟩,⟨Z970,Z3901,Z970,Z970⟩,Z1549,Z2260⟩,⟨⟨Z446,(R (R Z3205 u122 122) u128 128),Z446,Z446⟩,⟨(R u7 Z1126 7),Z3989,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1695,Z2369⟩,⟨⟨Z613,Z3436,Z613,Z613⟩,⟨Z1359,Z4070,Z1359,Z1359⟩,Z1880,(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨Z772,Z3690,Z772,Z772⟩,(R (R Z1454 u25 25) u61 61),(R u121 Z2096 121),Z2700⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R u120 Z2911 120) u128 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z3926,Z1000,Z1000⟩,Z1576,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z474,(R (R Z3262 u123 123) u128 128),Z474,Z474⟩,⟨(R Z1186 u56 56),Z4011,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1736,Z2396⟩,⟨⟨(R u6 Z648 6),Z3509,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1382,Z4091,Z1382,Z1382⟩,(R u6 Z1920 6),Z2577⟩,⟨⟨(R u65 Z826 65),Z3758,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1482,Z2148,Z2751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2788,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z3823,Z878,Z878⟩,Z1513,(R u107 Z2211 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z3954,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1616,Z2330⟩,⟨⟨Z557,Z3331,Z557,Z557⟩,⟨Z1263,Z4034,Z1263,Z1263⟩,Z1805,Z2445⟩,⟨⟨(R u7 Z703 7),Z3589,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1407,Z4120,Z1407,Z1407⟩,(R u7 Z1967 7),(R (R u115 Z2645 115) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2836 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z3877,Z926,Z926⟩,Z1533,Z2242⟩,⟨⟨(R u65 Z408 65),Z3158,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1095 70),Z3977,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1647 1),Z2356⟩,⟨⟨Z579,Z3386,Z579,Z579⟩,⟨Z1316,Z4055,Z1316,Z1316⟩,Z1846,Z2476⟩,⟨⟨Z746,Z3625,Z746,Z746⟩,⟨Z1423,Z4152,Z1423,Z1423⟩,Z2013,(R u115 Z2682 115)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2891 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z975,Z3907,Z975,Z975⟩,Z1562,Z2264⟩,⟨⟨Z453,(R (R Z3210 u122 122) u128 128),Z453,Z453⟩,⟨(R u71 Z1144 71),Z3993,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1704,Z2376⟩,⟨⟨Z622,Z3445,Z622,Z622⟩,⟨(R Z1370 u123 123),Z4076,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1886,(R u121 Z2532 121)⟩,⟨⟨Z781,Z3708,Z781,Z781⟩,Z1459,(R u121 (R u107 Z2104 107) 121),Z2716⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z2942 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z3934,Z1004,Z1004⟩,Z1582,Z2303⟩,⟨⟨Z503,Z3268,Z503,Z503⟩,⟨(R u120 Z1196 120),Z4015,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1744,Z2412⟩,⟨⟨(R u70 Z661 70),Z3519,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1386,Z4097,Z1386,Z1386⟩,(R u6 Z1925 6),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z834 65),Z3763,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1486,Z2158,Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2793 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z886,Z3859,Z886,Z886⟩,Z1518,(R (R u107 Z2220 107) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3104 u122 122) u128 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z3958,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1624,Z2334⟩,⟨⟨Z563,Z3339,Z563,Z563⟩,⟨(R (R Z1291 u25 25) u58 58),Z4040,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1818,Z2456⟩,⟨⟨(R u71 Z717 71),Z3595,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1411,Z4133,Z1411,Z1411⟩,(R u71 Z1988 71),Z2662⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2840 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u115 Z933 115),Z3881,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1537,(R u107 Z2252 107)⟩,⟨⟨Z424,(R (R Z3180 u58 58) u61 61),Z424,Z424⟩,⟨(R u70 Z1102 70),Z3981,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1673 65),Z2360⟩,⟨⟨Z596,Z3415,Z596,Z596⟩,⟨(R Z1320 u122 122),Z4061,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1850,(R Z2484 u128 128)⟩,⟨⟨Z755,Z3653,Z755,Z755⟩,⟨Z1427,Z4165,Z1427,Z1427⟩,(R Z2035 u56 56),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2898 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z979,Z3912,Z979,Z979⟩,Z1566,Z2268⟩,⟨⟨Z460,(R Z3235 u61 61),Z460,Z460⟩,⟨(R u71 Z1152 71),Z3999,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1721,Z2380⟩,⟨⟨(R Z630 u69 69),Z3472,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1374 u123 123),Z4081,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z1895,Z2560⟩,⟨⟨Z789,Z3715,Z789,Z789⟩,Z1470,Z2117,(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u59 (R u57 Z3000 57) 59),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z3940,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1586,Z2307⟩,⟨⟨(R u107 Z510 107),Z3276,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u120 Z1204 120),Z4019,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R (R Z1772 u43 43) u51 51),Z2416⟩,⟨⟨(R u70 Z670 70),Z3545,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1390,Z4102,Z1390,Z1390⟩,(R u70 Z1940 70),(R u115 Z2623 115)⟩,⟨⟨Z845,Z3780,Z845,Z845⟩,Z1492,(R Z2166 u122 122),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2804,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z895,Z3863,Z895,Z895⟩,Z1523,Z2234⟩,⟨⟨(R u1 Z370 1),(R u121 Z3138 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z3965,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1634,Z2341⟩,⟨⟨Z571,Z3373,Z571,Z571⟩,⟨(R Z1295 u58 58),Z4046,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1826,Z2460⟩,⟨⟨(R u71 Z726 71),Z3614,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1415,Z4139,Z1415,Z1415⟩,(R u71 Z1997 71),(R u120 (R u115 Z2674 115) 120)⟩⟩,⟨⟨⟨Z141,(R u115 Z2845 115),Z141,Z141⟩,⟨Z945,Z3891,Z945,Z945⟩,Z1541,(R u107 Z2256 107)⟩,⟨⟨Z434,(R Z3184 u58 58),Z434,Z434⟩,⟨(R u7 Z1113 7),Z3985,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1682 65),Z2365⟩,⟨⟨Z607,Z3425,Z607,Z607⟩,⟨Z1350,Z4065,Z1350,Z1350⟩,Z1866,(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨Z763,Z3661,Z763,Z763⟩,(R (R Z1450 u25 25) u61 61),(R u120 Z2051 120),(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R u120 Z2907 120) u128 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z985,Z3921,Z985,Z985⟩,Z1571,Z2280⟩,⟨⟨Z469,Z3257,Z469,Z469⟩,⟨Z1158,Z4005,Z1158,Z1158⟩,Z1727,Z2385⟩,⟨⟨(R u6 Z638 6),Z3498,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1378,Z4087,Z1378,Z1378⟩,(R Z1903 u69 69),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u1 Z795 1),Z3739,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1478,(R (R Z2141 u41 41) u58 58),Z2747⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u59 Z3057 59),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z3945,Z1035,Z1035⟩,Z1607,Z2318⟩,⟨⟨(R u107 Z519 107),(R Z3288 u56 56),(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u121 Z1249 121),Z4024,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u107 Z1777 107),(R u107 Z2421 107)⟩,⟨⟨(R u70 Z677 70),Z3564,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1394,Z4108,Z1394,Z1394⟩,(R u70 Z1947 70),(R u115 Z2630 115)⟩,⟨⟨Z856,Z3801,Z856,Z856⟩,Z1497,(R u107 Z2197 107),(R u120 Z2780 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2785,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z3816,Z873,Z873⟩,Z1510,(R u107 Z2205 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3078 u58 58),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z3950,Z1045,Z1045⟩,Z1612,Z2327⟩,⟨⟨Z552,Z3321,Z552,Z552⟩,⟨(R u121 Z1258 121),Z4031,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u115 (R u107 Z1786 107) 115),Z2432⟩,⟨⟨(R u7 Z691 7),Z3575,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1404,Z4115,Z1404,Z1404⟩,Z1958,(R (R u115 Z2641 115) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 (R u115 Z2833 115) 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z923 u51 51),Z3874,(R Z923 u51 51),(R Z923 u51 51)⟩,Z1530,Z2239⟩,⟨⟨(R u65 Z402 65),(R u121 Z3149 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1089 70),Z3974,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1639 u128 128),Z2348⟩,⟨⟨Z576,Z3382,Z576,Z576⟩,⟨Z1307,Z4051,Z1307,Z1307⟩,Z1836,Z2466⟩,⟨⟨Z735,Z3619,Z735,Z735⟩,⟨Z1420,Z4146,Z1420,Z1420⟩,(R u71 Z2004 71),(R u120 (R u115 Z2679 115) 120)⟩⟩,⟨⟨⟨Z189,(R u120 Z2886 120),Z189,Z189⟩,⟨Z972,Z3902,Z972,Z972⟩,Z1550,Z2261⟩,⟨⟨Z448,(R (R Z3206 u122 122) u128 128),Z448,Z448⟩,⟨(R u7 Z1127 7),Z3990,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1696,Z2371⟩,⟨⟨Z616,Z3437,Z616,Z616⟩,⟨Z1360,Z4072,Z1360,Z1360⟩,Z1881,(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨Z775,Z3691,Z775,Z775⟩,Z1456,(R u121 Z2098 121),Z2703⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z2939 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z3929,Z1001,Z1001⟩,Z1578,(R Z2300 u61 61)⟩,⟨⟨Z477,(R Z3263 u123 123),Z477,Z477⟩,⟨(R Z1187 u56 56),Z4012,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1741,(R u107 Z2409 107)⟩,⟨⟨(R u6 Z650 6),Z3510,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1383,Z4093,Z1383,Z1383⟩,(R u6 Z1921 6),Z2583⟩,⟨⟨(R u65 Z828 65),Z3759,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1483,Z2150,Z2752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2790 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z3830,Z880,Z880⟩,Z1514,(R u107 Z2214 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z3955,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1618,Z2331⟩,⟨⟨Z559,Z3333,Z559,Z559⟩,⟨Z1269,Z4035,Z1269,Z1269⟩,Z1807,Z2449⟩,⟨⟨(R u7 Z704 7),Z3591,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1408,Z4121,Z1408,Z1408⟩,(R u7 Z1974 7),(R (R u115 Z2646 115) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 (R u115 Z2837 115) 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u115 Z928 115),Z3878,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1534,Z2243⟩,⟨⟨(R u65 Z411 65),Z3173,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1097 70),Z3978,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1653 1),Z2357⟩,⟨⟨Z580,Z3388,Z580,Z580⟩,⟨(R Z1317 u122 122),Z4056,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1847,Z2479⟩,⟨⟨Z749,Z3627,Z749,Z749⟩,⟨Z1424,Z4159,Z1424,Z1424⟩,Z2016,(R u115 Z2683 115)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2892 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z976,Z3908,Z976,Z976⟩,Z1563,Z2265⟩,⟨⟨Z454,Z3211,Z454,Z454⟩,⟨(R u71 Z1146 71),Z3994,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1705,Z2377⟩,⟨⟨Z625,Z3446,Z625,Z625⟩,⟨(R Z1371 u123 123),Z4077,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1889,Z2541⟩,⟨⟨Z784,Z3710,Z784,Z784⟩,Z1466,(R u121 (R u107 Z2106 107) 121),(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 Z2943 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1013,Z3936,Z1013,Z1013⟩,Z1583,Z2304⟩,⟨⟨(R u107 Z504 107),Z3270,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u120 Z1198 120),Z4016,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1745,(R u107 Z2413 107)⟩,⟨⟨(R u70 Z664 70),Z3524,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1387,Z4099,Z1387,Z1387⟩,Z1926,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z835 65),Z3775,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1487,Z2161,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2794 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,Z3860,Z889,Z889⟩,Z1519,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z3132 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z3962,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1625,Z2335⟩,⟨⟨Z565,Z3341,Z565,Z565⟩,⟨(R (R Z1292 u25 25) u58 58),Z4041,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1823,Z2457⟩,⟨⟨(R u71 Z720 71),Z3596,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1412,Z4135,Z1412,Z1412⟩,(R u71 Z1991 71),Z2663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2841 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u115 Z937 115),Z3882,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1538,(R u107 Z2253 107)⟩,⟨⟨Z425,(R (R Z3181 u58 58) u61 61),Z425,Z425⟩,⟨(R u70 Z1103 70),Z3982,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1675 65),Z2361⟩,⟨⟨Z599,Z3417,Z599,Z599⟩,⟨(R Z1321 u122 122),Z4062,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1851,(R Z2485 u128 128)⟩,⟨⟨Z758,Z3656,Z758,Z758⟩,⟨Z1428,Z4166,Z1428,Z1428⟩,(R u120 Z2043 120),Z2687⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2901 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z980,Z3914,Z980,Z980⟩,Z1567,Z2269⟩,⟨⟨Z463,Z3251,Z463,Z463⟩,⟨(R u71 Z1153 71),Z4000,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1722,Z2381⟩,⟨⟨(R Z631 u69 69),Z3473,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1375,Z4082,Z1375,Z1375⟩,(R Z1900 u69 69),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z790,Z3733,Z790,Z790⟩,Z1475,Z2135,Z2729⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u59 (R u57 Z3003 57) 59),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z3942,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1587,Z2311⟩,⟨⟨Z512,Z3277,Z512,Z512⟩,⟨(R u120 Z1207 120),Z4020,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1773,Z2418⟩,⟨⟨(R u70 Z673 70),Z3546,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1391,Z4104,Z1391,Z1391⟩,(R u70 Z1941 70),(R u115 Z2624 115)⟩,⟨⟨Z847,Z3782,Z847,Z847⟩,Z1493,(R Z2167 u122 122),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2806,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3864,Z896,Z896⟩,Z1525,Z2235⟩,⟨⟨(R u1 Z373 1),(R u121 Z3142 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),Z3966,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1635 u128 128),Z2342⟩,⟨⟨Z572,Z3375,Z572,Z572⟩,⟨Z1296,Z4047,Z1296,Z1296⟩,Z1827,Z2461⟩,⟨⟨(R u71 Z727 71),Z3615,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1416,Z4140,Z1416,Z1416⟩,(R u71 Z1999 71),(R u115 Z2675 115)⟩⟩,⟨⟨⟨Z161,Z2846,Z161,Z161⟩,⟨Z951,Z3897,Z951,Z951⟩,Z1543,(R u107 Z2257 107)⟩,⟨⟨Z437,Z3193,Z437,Z437⟩,⟨(R u7 Z1116 7),Z3986,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1687,Z2366⟩,⟨⟨Z609,Z3432,Z609,Z609⟩,⟨Z1353,Z4066,Z1353,Z1353⟩,Z1869,(R u121 Z2519 121)⟩,⟨⟨Z766,Z3675,Z766,Z766⟩,(R (R Z1451 u25 25) u61 61),(R u120 Z2054 120),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2908 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z988,Z3922,Z988,Z988⟩,Z1572,Z2285⟩,⟨⟨Z471,(R (R Z3258 u123 123) u128 128),Z471,Z471⟩,⟨Z1163,Z4006,Z1163,Z1163⟩,Z1730,Z2386⟩,⟨⟨(R u6 Z641 6),Z3500,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1379,Z4088,Z1379,Z1379⟩,Z1905,(R Z2567 u58 58)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3741,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1479,(R (R Z2142 u41 41) u58 58),Z2748⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u59 Z3058 59),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z3946,Z1037,Z1037⟩,Z1608,Z2323⟩,⟨⟨Z521,Z3317,Z521,Z521⟩,⟨(R u121 Z1251 121),Z4025,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u115 Z1778 115),Z2422⟩,⟨⟨(R u70 Z679 70),Z3566,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1395,Z4110,Z1395,Z1395⟩,(R u70 Z1949 70),(R u115 Z2632 115)⟩,⟨⟨Z858,Z3803,Z858,Z858⟩,Z1499,(R u107 Z2198 107),(R u120 Z2781 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z2786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z3817,Z875,Z875⟩,Z1511,(R u107 Z2207 107)⟩,⟨⟨Z315,Z3098,Z315,Z315⟩,⟨Z1048,Z3952,Z1048,Z1048⟩,Z1613,Z2328⟩,⟨⟨Z553,Z3322,Z553,Z553⟩,⟨(R u121 Z1260 121),Z4032,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u115 (R u107 Z1789 107) 115),Z2435⟩,⟨⟨(R u7 Z697 7),Z3582,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1405,Z4116,Z1405,Z1405⟩,(R u7 Z1962 7),(R (R u115 Z2642 115) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2834 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z924 u51 51),Z3875,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1531,Z2240⟩,⟨⟨(R u65 Z403 65),(R u121 Z3150 121),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1091 70),Z3975,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1640,Z2351⟩,⟨⟨Z577,Z3384,Z577,Z577⟩,⟨Z1309,Z4052,Z1309,Z1309⟩,Z1837,Z2470⟩,⟨⟨Z739,Z3620,Z739,Z739⟩,⟨Z1421,Z4150,Z1421,Z1421⟩,Z2005,(R u120 (R u115 Z2680 115) 120)⟩⟩,⟨⟨⟨Z190,(R u120 Z2888 120),Z190,Z190⟩,⟨Z973,Z3904,Z973,Z973⟩,Z1560,Z2262⟩,⟨⟨Z450,(R (R Z3207 u122 122) u128 128),Z450,Z450⟩,⟨(R u71 Z1139 71),Z3991,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1699,Z2372⟩,⟨⟨Z618,Z3439,Z618,Z618⟩,⟨Z1362,Z4074,Z1362,Z1362⟩,Z1883,(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z777,Z3696,Z777,Z777⟩,Z1457,(R u121 Z2100 121),Z2704⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z2940 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z3930,Z1002,Z1002⟩,Z1579,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R Z500 u43 43),Z3265,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u120 Z1193 120),Z4013,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1742,Z2410⟩,⟨⟨(R u6 Z651 6),Z3512,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1384,Z4094,Z1384,Z1384⟩,(R u6 Z1923 6),Z2586⟩,⟨⟨(R u65 Z830 65),Z3760,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1484,Z2154,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2791 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z3854,Z882,Z882⟩,Z1516,(R (R u107 Z2217 107) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1056 u69 69),Z3956,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1619,Z2332⟩,⟨⟨Z560,Z3335,Z560,Z560⟩,⟨Z1283,Z4037,Z1283,Z1283⟩,Z1812,Z2450⟩,⟨⟨(R u7 Z706 7),Z3593,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1409,Z4122,Z1409,Z1409⟩,(R u7 Z1977 7),Z2647⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 (R u115 Z2838 115) 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3879,Z929,Z929⟩,Z1535,(R u107 Z2250 107)⟩,⟨⟨Z417,Z3178,Z417,Z417⟩,⟨(R u70 Z1099 70),Z3979,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1661 u41 41) u49 49),Z2358⟩,⟨⟨Z586,Z3412,Z586,Z586⟩,⟨(R Z1318 u122 122),Z4058,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1848,(R Z2482 u128 128)⟩,⟨⟨Z751,Z3629,Z751,Z751⟩,⟨Z1425,Z4160,Z1425,Z1425⟩,Z2022,(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2895 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z977,Z3909,Z977,Z977⟩,Z1564,Z2266⟩,⟨⟨Z457,(R u59 Z3229 59),Z457,Z457⟩,⟨(R u71 Z1148 71),Z3997,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1707,Z2378⟩,⟨⟨(R Z627 u69 69),Z3469,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1372 u123 123),Z4078,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1890,Z2553⟩,⟨⟨Z786,Z3712,Z786,Z786⟩,Z1468,(R u121 Z2107 121),(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 Z2944 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,Z3937,Z1019,Z1019⟩,Z1584,Z2305⟩,⟨⟨Z506,Z3271,Z506,Z506⟩,⟨Z1200,Z4017,Z1200,Z1200⟩,Z1746,(R u107 Z2414 107)⟩,⟨⟨(R u70 Z667 70),Z3531,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1388,Z4100,Z1388,Z1388⟩,(R u70 Z1935 70),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z837 65),Z3776,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1488,(R Z2164 u122 122),Z2761⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2796,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z3861,Z892,Z892⟩,Z1520,(R (R u107 Z2222 107) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3136 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z3963,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1627,Z2336⟩,⟨⟨Z567,Z3352,Z567,Z567⟩,⟨(R (R Z1293 u25 25) u58 58),Z4043,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1824,Z2458⟩,⟨⟨(R u71 Z721 71),Z3609,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1413,Z4137,Z1413,Z1413⟩,(R u71 Z1993 71),Z2667⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u115 Z2843 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u115 Z939 115),Z3883,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1539,(R u107 Z2254 107)⟩,⟨⟨Z431,(R Z3182 u61 61),Z431,Z431⟩,⟨Z1105,Z3983,Z1105,Z1105⟩,(R u65 Z1676 65),Z2362⟩,⟨⟨(R Z601 u5 5),Z3422,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,Z4063,Z1322,Z1322⟩,Z1852,(R Z2486 u128 128)⟩,⟨⟨Z760,Z3658,Z760,Z760⟩,⟨Z1430,Z4167,Z1430,Z1430⟩,(R u120 Z2045 120),Z2688⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2904 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z982,Z3916,Z982,Z982⟩,Z1569,Z2275⟩,⟨⟨Z466,Z3252,Z466,Z466⟩,⟨(R u71 Z1155 71),Z4001,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1724,Z2382⟩,⟨⟨Z633,Z3479,Z633,Z633⟩,⟨Z1376,Z4083,Z1376,Z1376⟩,(R Z1901 u69 69),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z791,Z3735,Z791,Z791⟩,Z1476,(R (R Z2138 u41 41) u58 58),Z2735⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u59 (R u57 Z3012 57) 59),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z3943,Z1032,Z1032⟩,Z1601,Z2312⟩,⟨⟨(R u107 Z513 107),Z3280,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1210,Z4021,Z1210,Z1210⟩,(R u107 Z1774 107),(R u107 Z2419 107)⟩,⟨⟨(R u70 Z674 70),Z3550,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1392,Z4105,Z1392,Z1392⟩,(R u70 Z1944 70),(R u115 Z2626 115)⟩,⟨⟨Z849,Z3783,Z849,Z849⟩,Z1494,(R Z2168 u122 122),(R Z2776 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2820,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z897,Z3866,Z897,Z897⟩,Z1526,Z2236⟩,⟨⟨(R u1 Z379 1),(R u121 Z3143 121),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z3969,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1636 u128 128),Z2343⟩,⟨⟨Z573,Z3376,Z573,Z573⟩,⟨Z1300,Z4048,Z1300,Z1300⟩,Z1828,Z2462⟩,⟨⟨(R u71 Z729 71),Z3616,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1417,Z4142,Z1417,Z1417⟩,(R u71 Z2000 71),(R u115 Z2676 115)⟩⟩,⟨⟨⟨Z164,Z2847,Z164,Z164⟩,⟨Z952,Z3898,Z952,Z952⟩,Z1544,(R u107 Z2258 107)⟩,⟨⟨Z440,Z3194,Z440,Z440⟩,⟨(R u7 Z1118 7),Z3987,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1693,Z2367⟩,⟨⟨Z610,Z3433,Z610,Z610⟩,⟨Z1354,Z4068,Z1354,Z1354⟩,(R Z1875 u5 5),(R u121 Z2522 121)⟩,⟨⟨Z769,Z3677,Z769,Z769⟩,(R Z1452 u61 61),Z2059,(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R u120 Z2909 120) u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z3924,Z998,Z998⟩,Z1573,Z2291⟩,⟨⟨Z472,(R (R Z3259 u123 123) u128 128),Z472,Z472⟩,⟨Z1168,Z4009,Z1168,Z1168⟩,Z1731,Z2390⟩,⟨⟨(R u6 Z642 6),Z3501,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1380,Z4089,Z1380,Z1380⟩,(R u6 Z1915 6),Z2570⟩,⟨⟨(R u65 Z821 65),Z3746,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1480,(R Z2143 u58 58),Z2749⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u59 Z3059 59),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z3947,Z1039,Z1039⟩,Z1609,Z2324⟩,⟨⟨Z527,Z3318,Z527,Z527⟩,⟨(R u121 Z1252 121),Z4027,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u115 (R u107 Z1780 107) 115),Z2424⟩,⟨⟨Z682,Z3568,Z682,Z682⟩,⟨Z1400,Z4111,Z1400,Z1400⟩,(R u70 Z1950 70),(R u115 Z2633 115)⟩,⟨⟨Z860,Z3805,Z860,Z860⟩,Z1500,(R u107 Z2200 107),(R u120 Z2782 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458781 ok2458781)
