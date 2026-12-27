import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2228221 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473751) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 16643981408) (lf 1400875) (lf 1400875)) (lf 99135754527527676485877768) (lf 136904835915945)) (node (node (lf 1695879) (lf 12214902838) (lf 1695879) (lf 1695879)) (lf 3959873587) (lf 941365585509941392) (lf 140203773452463)) (node (node (lf 84628054252200188107210772) (lf 12080783412) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 33539064422427) (lf 136903762043033) (lf 14020088513050138345532)) (node (node (lf 10625756950164884652048) (lf 131953475846196) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12819308721) (lf 1144036915530023070) (lf 3162395))) (node (node (node (lf 73733) (lf 3539301) (lf 73733) (lf 73733)) (node (lf 4094009381) (lf 139654620758136) (lf 4094009381) (lf 4094009381)) (lf 13893214411) (lf 16040960171)) (node (node (lf 1812111379) (lf 15436128358) (lf 1812111379) (lf 1812111379)) (lf 1499191) (lf 12544200349672429731860) (lf 974931)) (node (node (lf 50031738707987) (lf 15435874321) (lf 50031738707987) (lf 50031738707987)) (lf 33539064504349) (lf 122060556427418) (lf 8523849841)) (node (node (lf 55528894341157) (lf 109963645616186) (lf 55528894341157) (lf 55528894341157)) (lf 13624713411) (lf 13134568226422340206660) (lf 3195179))) (node (node (node (lf 1630343) (lf 3506547) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 15906480331) (lf 16980517101)) (node (node (lf 99516339658901) (lf 12080701492) (lf 99516339658901) (lf 99516339658901)) (lf 104465954168982) (lf 122610110881943) (lf 1876181)) (node (node (lf 1286173) (lf 117657945423896) (lf 1286173) (lf 1286173)) (lf 12685058221) (lf 68725718556749) (lf 3285391)) (node (node (lf 56628003266595) (lf 126457259802696) (lf 56628003266595) (lf 56628003266595)) (lf 7822338331541218279556) (lf 1071984270166769830) (lf 3359035))) (node (node (node (lf 1286277) (lf 3408255) (lf 1286277) (lf 1286277)) (lf 16040583343) (lf 14027448519) (lf 69826438291503)) (node (node (lf 87421443301523) (lf 15301927012) (lf 87421443301523) (lf 87421443301523)) (lf 136901614297269) (lf 66526426882073) (lf 8121147449)) (node (node (lf 2214846487) (lf 11275075624) (lf 2214846487) (lf 2214846487)) (lf 12819325087) (lf 69825498701915) (lf 3326221)) (node (node (lf 8486322024707362447494) (lf 125358687682646) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 118211393167559) (lf 62129454227497) (lf 3408201)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391835) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11745468587) (lf 131956697071716) (lf 11745468587) (lf 11745468587)) (lf 128107668906183) (lf 132506789388457)) (node (node (lf 927837191354318982) (lf 13422862408) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339638579237) (lf 5704933443) (lf 7584211025)) (node (node (lf 119307280507029) (lf 13422362641) (lf 119307280507029) (lf 119307280507029)) (lf 94905178115550791936065562) (lf 977398781112287384) (lf 2089087)) (node (node (lf 1335331) (lf 102266795671606) (lf 1335331) (lf 1335331)) (lf 855787295642878112) (lf 6510321697) (lf 3178785))) (node (node (node (lf 1122437) (lf 3506535) (lf 1122437) (lf 1122437)) (lf 11611234469) (lf 13893198019) (lf 15973843114)) (node (node (lf 10403111059) (lf 16644087928) (lf 10403111059) (lf 10403111059)) (lf 34638307680279) (lf 14832804037) (lf 1007667)) (node (node (lf 102815008792731) (lf 16643981329) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810925) (lf 1810525) (lf 8523751521)) (node (node (lf 99517413531813) (lf 12483035194) (lf 99517413531813) (lf 99517413531813)) (lf 55530236715075) (lf 15638241477) (lf 3260721))) (node (node (node (lf 110512261243017) (lf 3408249) (lf 110512261243017) (lf 110512261243017)) (lf 4228243495) (lf 14832738501) (lf 16980484269)) (node (node (lf 7822230220957885309060) (lf 12483354682) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1515577) (lf 118761685827734) (lf 8121147495)) (node (node (lf 6241624093) (lf 126454038577176) (lf 6241624093) (lf 6241624093)) (lf 16980091037) (lf 121510733455517) (lf 3482023)) (node (node (lf 88859811120685952352403462) (lf 139651399532616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8412670172896167501956) (lf 1908841) (lf 3195197))) (node (node (node (lf 1679533) (lf 1106053) (lf 1679533) (lf 1679533)) (lf 11879702697) (lf 14966972619) (lf 16175194287)) (node (node (lf 118208171548823) (lf 16107233392) (lf 118208171548823) (lf 118208171548823)) (lf 101717107875993) (lf 66526426865737) (lf 16712016057)) (node (node (lf 10805829787) (lf 136350717116456) (lf 10805829787) (lf 10805829787)) (lf 17114325175) (lf 52232909938767) (lf 3260687)) (node (node (lf 89462576903014139050622984) (lf 138552827412566) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 127007486173379) (lf 66528037642313) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 131956831289446) (lf 11745452195) (lf 11745452195)) (lf 7969930299079227113608) (lf 136905372803273)) (node (node (lf 401425) (lf 14362386518) (lf 401425) (lf 401425)) (lf 11363464596172608782372) (lf 5839151123) (lf 1085498367919587536)) (node (node (lf 119307817394313) (lf 14362001425) (lf 119307817394313) (lf 119307817394313)) (lf 105015911211163) (lf 104576584825608357357961290) (lf 115457101795695841518534718)) (node (node (lf 93469629776035) (lf 119858981978166) (lf 93469629776035) (lf 93469629776035)) (lf 104465954111648) (lf 6778806307) (lf 3211559))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 1679437) (lf 1941613)) (node (node (lf 46732801122323) (lf 17046741118) (lf 46732801122323) (lf 46732801122323)) (lf 93696104730989123407855654) (lf 48934106488855) (lf 13651140118577370775602)) (node (node (lf 102815008776339) (lf 17046683665) (lf 102815008776339) (lf 102815008776339)) (lf 12685107381) (lf 51133398294605) (lf 8121098337)) (node (node (lf 8412526037914533249156) (lf 136351925076026) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 97926681079912863791333380) (lf 108203214782563847118798918) (lf 3473717))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (lf 11879702695) (lf 1695823) (lf 139104396091597)) (node (node (lf 30238650343447) (lf 14228185172) (lf 30238650343447) (lf 30238650343447)) (lf 31339772715033) (lf 53332287348821) (lf 8523800663)) (node (node (lf 10805813397) (lf 139648178307096) (lf 10805813397) (lf 10805813397)) (lf 69823216705591) (lf 139103053717661) (lf 3178761)) (node (node (lf 100617059377319) (lf 125358553464916) (lf 100617059377319) (lf 100617059377319)) (lf 56630687883331) (lf 57731273498665) (lf 3350935))) (node (node (node (lf 647185) (lf 1187973) (lf 647185) (lf 647185)) (lf 132503030833321) (lf 16040845519) (lf 140203907735759)) (node (node (lf 6715326495144419672198) (lf 16912539772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16711622837) (lf 53332287234073) (lf 8389615707)) (node (node (lf 10671579287) (lf 102266661453876) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 122610245099727) (lf 3162391)) (node (node (lf 89464347826477860678582280) (lf 126458467762266) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8486430125394151096454) (lf 132506789404901) (lf 3391829)))) (node (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 136355548954736) (lf 1417261) (lf 1417261)) (lf 8560262142083443753096) (lf 9150666052579048063144)) (node (node (lf 1450129) (lf 1089632) (lf 1450129) (lf 1450129)) (lf 11363464596172608667668) (lf 46734814781461) (lf 1085498367650955440)) (node (node (lf 7969822190145161576584) (lf 786449) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366643761306) (lf 122610379350171) (lf 17114579134)) (node (node (lf 55528894275619) (lf 131953610063926) (lf 55528894275619) (lf 55528894275619)) (lf 5570601027) (lf 59930162520133) (lf 3457321))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (lf 15906349229) (lf 7315628109) (lf 68726792429645)) (node (node (lf 83417800140907063963435012) (lf 10201653272) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 105015777091751) (lf 103367511432038939215151126) (lf 2039989)) (node (node (lf 837756402579759250) (lf 100065759117336) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665325) (lf 68725718605853) (lf 3219847)) (node (node (lf 56627600613411) (lf 117661166649416) (lf 56627600613411) (lf 56627600613411)) (lf 125908377182403) (lf 128108608413863) (lf 3408183))) (node (node (node (lf 368645) (lf 3416479) (lf 368645) (lf 368645)) (lf 12819226795) (lf 6375989319) (lf 69826572574823)) (node (node (lf 47832446984211) (lf 14630838362) (lf 47832446984211) (lf 47832446984211)) (lf 66524279119913) (lf 53332287348809) (lf 7986667575)) (node (node (lf 14832345237) (lf 109962437656616) (lf 14832345237) (lf 14832345237)) (lf 11732696719070832476190) (lf 1135028616763637916) (lf 3195149)) (node (node (lf 127005875298467) (lf 138552693194836) (lf 127005875298467) (lf 127005875298467)) (lf 98531217821735768159698950) (lf 66527500754985) (lf 3227975))) (node (node (node (lf 1433745) (lf 11275378728) (lf 1433745) (lf 1433745)) (lf 3691421747) (lf 62128917192777) (lf 16040911023)) (node (node (lf 31338296188951) (lf 10201735192) (lf 31338296188951) (lf 31338296188951)) (lf 16711622809) (lf 136903762043093) (lf 8255135803)) (node (node (lf 14966579351) (lf 119858847760436) (lf 14966579351) (lf 14966579351)) (lf 140200551833775) (lf 140202699612319) (lf 3375385)) (node (node (lf 8560081976655523119240) (lf 139652607492186) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 99135754527527676485877828) (lf 136905372803303) (lf 3539285))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 286725) (lf 286725)) (node (lf 10994520702001000833058) (lf 16912449632) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 99135754527527676485861384) (lf 128108608430249)) (node (node (lf 1433759) (lf 12482723845) (lf 1433759) (lf 1433759)) (lf 3691405347) (lf 1080978823360118928) (lf 9372026984762097385646)) (node (node (lf 84628054252196339615170568) (lf 12214255633) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 32439015923739) (lf 119311307448473) (lf 16980484317)) (node (node (lf 10805829785) (lf 136351522422836) (lf 10805829785) (lf 10805829785)) (lf 12819243169) (lf 1144036915261587614) (lf 3195163))) (node (node (node (lf 172037) (lf 3359079) (lf 172037) (lf 172037)) (node (lf 7315234853) (lf 139654889193596) (lf 7315234853) (lf 7315234853)) (lf 13758980291) (lf 15906463915)) (node (node (lf 3422724115) (lf 16107044869) (lf 3422724115) (lf 3422724115)) (lf 34638441930775) (lf 12544182333624451366932) (lf 974899)) (node (node (lf 10404224882845128286226) (lf 15436226662) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860085) (lf 999920078253801626) (lf 8523849825)) (node (node (lf 88255274378863047984037892) (lf 116560715481146) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13624729795) (lf 13134568226422340206628) (lf 3260715))) (node (node (node (lf 1122313) (lf 3539315) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 14027432133) (lf 16175177933)) (node (node (lf 117108525703317) (lf 12214255623) (lf 117108525703317) (lf 117108525703317)) (lf 101167352037526) (lf 122609976533143) (lf 1876149)) (node (node (lf 2214830107) (lf 119856968712216) (lf 2214830107) (lf 2214830107)) (lf 12685058205) (lf 68725718556701) (lf 3326211)) (node (node (lf 56628540137507) (lf 131954818023496) (lf 56628540137507) (lf 56628540137507)) (lf 8412634141899923931268) (lf 127558852591782) (lf 3391803))) (node (node (node (lf 1679493) (lf 57349) (lf 1679493) (lf 1679493)) (lf 1450033) (lf 14966989007) (lf 16175194343)) (node (node (lf 100615582834835) (lf 15435874311) (lf 100615582834835) (lf 100615582834835)) (lf 12416639145) (lf 53332287332425) (lf 8121032793)) (node (node (lf 2080595991) (lf 125355600674856) (lf 2080595991) (lf 2080595991)) (lf 17114325179) (lf 53332690001999) (lf 3162383)) (node (node (lf 8486322024707295297670) (lf 126458199326806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 127007486189767) (lf 66527500738633) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 136354743648356) (lf 102815948431523) (lf 102815948431523)) (lf 128107132035269) (lf 136904835899593)) (node (node (lf 1187857) (lf 14227767301) (lf 1187857) (lf 1187857)) (lf 33538661834789) (lf 5704933395) (lf 111225344864161882050265136)) (node (node (lf 101715631349911) (lf 13422960712) (lf 101715631349911) (lf 101715631349911)) (lf 105016045559979) (lf 1117012018962530456) (lf 8523735135)) (node (node (lf 11208532131) (lf 109963377180726) (lf 11208532131) (lf 11208532131)) (lf 104466222612656) (lf 106389051217826615441096736) (lf 3211553))) (node (node (node (lf 1220741) (lf 3539303) (lf 1220741) (lf 1220741)) (lf 12684992683) (lf 14698537163) (lf 130857723052202)) (node (node (lf 84672462880915) (lf 16912449541) (lf 84672462880915) (lf 84672462880915)) (lf 30239992635415) (lf 121510330671253) (lf 811091)) (node (node (lf 120407194837147) (lf 16644186232) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810909) (lf 53332555817045) (lf 8389599345)) (node (node (lf 125905692598437) (lf 125356808634426) (lf 125905692598437) (lf 125905692598437)) (lf 55531042021443) (lf 1062977070777794724) (lf 3375413))) (node (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468967) (lf 15906480325) (lf 139104396091621)) (node (node (lf 1237015) (lf 13422362631) (lf 1237015) (lf 1237015)) (lf 31339772813353) (lf 999917878962077846) (lf 8121147479)) (node (node (lf 10805813403) (lf 131951596797976) (lf 10805813403) (lf 10805813403)) (lf 9298010295745849426076) (lf 139103053766861) (lf 3514795)) (node (node (lf 96218610196643) (lf 117661971955796) (lf 96218610196643) (lf 96218610196643)) (lf 1630279) (lf 62129454243941) (lf 3277117))) (node (node (node (lf 918828892453732484) (lf 139269) (lf 918828892453732484) (lf 918828892453732484)) (lf 132503030849705) (lf 16040714443) (lf 140203907735783)) (node (node (lf 118209782161559) (lf 16643981319) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297257) (lf 48933972287513) (lf 16711884985)) (node (node (lf 10805829783) (lf 138549740404776) (lf 10805829783) (lf 10805829783)) (lf 17114325167) (lf 69825364451415) (lf 3178773)) (node (node (lf 89464347826477860678582308) (lf 139652339056726) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 127008023044291) (lf 66528037642281) (lf 3260747)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 12550791339) (lf 136354877866086) (lf 12550791339) (lf 12550791339)) (lf 8560226109437932765320) (lf 136905372803241)) (node (node (lf 663569) (lf 14630469637) (lf 663569) (lf 663569)) (lf 11363464596172608782356) (lf 6107586627) (lf 1085498367919587504)) (node (node (lf 6789122479188201341064) (lf 14362484822) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104466222637226) (lf 104576584825608357357961242) (lf 140203773386943)) (node (node (lf 1351717) (lf 12214599734) (lf 1351717) (lf 1351717)) (lf 103366442483872) (lf 6913024067) (lf 3260711))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (lf 15906250925) (lf 5167996997) (lf 68727060930661)) (node (node (lf 29139004497941) (lf 1187847) (lf 29139004497941) (lf 29139004497941)) (lf 93696104730989123407855638) (lf 47834326425623) (lf 2072825)) (node (node (lf 120407194820755) (lf 17046839422) (lf 120407194820755) (lf 120407194820755)) (lf 12685107373) (lf 68725718605909) (lf 3162371)) (node (node (lf 8412526040113556504708) (lf 138550948364346) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 112713432342723) (lf 108203214782563847118798886) (lf 3506485))) (node (node (node (lf 368657) (lf 3219847) (lf 368657) (lf 368657)) (lf 12819243183) (lf 5436465227) (lf 139104396091565)) (node (node (lf 47830836387863) (lf 14362001415) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136297) (lf 48934106603593) (lf 8523800631)) (node (node (lf 12684894365) (lf 98967321215016) (lf 12684894365) (lf 12684894365)) (lf 69823216705583) (lf 1135028616763703500) (lf 3211529)) (node (node (lf 127005338443943) (lf 126458065109076) (lf 127005338443943) (lf 127005338443943)) (lf 56630687948871) (lf 66528037642343) (lf 3547567))) (node (node (node (lf 647215) (lf 10200743941) (lf 647215) (lf 647215)) (lf 16174686381) (lf 8781650092566125297862) (lf 140203907735727)) (node (node (lf 7895918115861830975622) (lf 17046683655) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101716973658265) (lf 66526963769369) (lf 8389615675)) (node (node (lf 12819095707) (lf 109963242962996) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 140202699612375) (lf 3211543)) (node (node (lf 89464347826477860678565896) (lf 131956025983066) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8486466157489704943750) (lf 136904835916005) (lf 3424597)))) (node (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (node (lf 7315234859) (lf 138554572243056) (lf 7315234859) (lf 7315234859)) (lf 1663051) (lf 9150634525732254580904)) (node (node (lf 1712273) (lf 15301640197) (lf 1712273) (lf 1712273)) (lf 103915996881045) (lf 48933972254741) (lf 1085497268139327664)) (node (node (lf 7969822190145161560200) (lf 1187936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104466155389082) (lf 121510733373595) (lf 140203706269886)) (node (node (lf 29140078370853) (lf 136351656640566) (lf 29140078370853) (lf 29140078370853)) (lf 6644342851) (lf 59930162520101) (lf 3506473))) (node (node (node (lf 1122439) (lf 3391859) (lf 1122439) (lf 1122439)) (lf 8707709976289488486564) (lf 14027432139) (lf 68726792429613)) (node (node (lf 83418980732527781374738436) (lf 11274616839) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 101717107859607) (lf 103367511405016791359471638) (lf 2072805)) (node (node (lf 981871590655615122) (lf 102264782405656) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665309) (lf 53332555767885) (lf 3227907)) (node (node (lf 30239724216359) (lf 119860189937736) (lf 30239724216359) (lf 30239724216359)) (lf 117111747322053) (lf 131407143297191) (lf 3473719))) (node (node (node (lf 630789) (lf 3441021) (lf 630789) (lf 630789)) (lf 16040452267) (lf 7449731143) (lf 62129856897103)) (node (node (lf 47832447049751) (lf 786439) (lf 47832447049751) (lf 47832447049751)) (lf 66524279119897) (lf 66526963769431) (lf 2039929)) (node (node (lf 14832607389) (lf 116559507521576) (lf 14832607389) (lf 14832607389)) (lf 11732696719070564040734) (lf 1135028616360984732) (lf 3244301)) (node (node (lf 127005875364007) (lf 139652204838996) (lf 127005875364007) (lf 127005875364007)) (lf 113812943986883) (lf 57731273269289) (lf 3260743))) (node (node (node (lf 1695889) (lf 12080021509) (lf 1695889) (lf 1695889)) (lf 3959857203) (lf 114912858317001) (lf 17114718415)) (node (node (lf 48930482233367) (lf 11274616849) (lf 48930482233367) (lf 48930482233367)) (lf 136901614182553) (lf 119311441764505) (lf 2072701)) (node (node (lf 14966841503) (lf 12080382004) (lf 14966841503) (lf 14966841503)) (lf 140200551833759) (lf 140202699579599) (lf 3408153)) (node (node (lf 8560118005452542083208) (lf 15301640288) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 99135164195684672269221896) (lf 132506789404873) (lf 3359063))))) (node (node (node (node (node (lf 548869) (lf 3539287) (lf 548869) (lf 548869)) (node (lf 1342097980676988962) (lf 17046683744) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 114912455614661) (lf 136905372803301)) (node (node (lf 1695903) (lf 12483338298) (lf 1695903) (lf 1695903)) (lf 3691405331) (lf 5839167571) (lf 1974385)) (node (node (lf 84628054252200188107194376) (lf 12215001142) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 94905178124558541550665770) (lf 136903762026649) (lf 16980353213)) (node (node (lf 10805813401) (lf 138550545711156) (lf 10805813401) (lf 10805813401)) (lf 12685090993) (lf 6510338141) (lf 3244315))) (node (node (node (lf 303109) (lf 3408231) (lf 303109) (lf 303109)) (lf 7315365933) (lf 14698520779) (lf 16040681643)) (node (node (lf 1812127763) (lf 16107217008) (lf 1812127763) (lf 1812127763)) (lf 31339772698647) (lf 12544200348022960848916) (lf 1007715)) (node (node (lf 10404368998033204142098) (lf 16107044881) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860077) (lf 120960977551514) (lf 8523817073)) (node (node (lf 95119098552483) (lf 117660227125306) (lf 95119098552483) (lf 95119098552483)) (lf 111063963566275) (lf 13134550210374361710628) (lf 3309867))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (lf 3154468903) (lf 14832771277) (lf 16175177901)) (node (node (lf 117110136316053) (lf 12214919222) (lf 117110136316053) (lf 117110136316053)) (lf 855785096552431766) (lf 122060287959238) (lf 1745077)) (node (node (lf 1946378261) (lf 10201333784) (lf 1946378261) (lf 1946378261)) (lf 16980091061) (lf 121510733455565) (lf 3416479)) (node (node (lf 56628540203047) (lf 136352864600136) (lf 56628540203047) (lf 56628540203047)) (lf 8412670170696942895236) (lf 1071984270166769830) (lf 3440955))) (node (node (node (lf 1417373) (lf 1105925) (lf 1417373) (lf 1417373)) (lf 11216124826914795126800) (lf 16040730831) (lf 17114734831)) (node (node (lf 118207768879251) (lf 15436144742) (lf 118207768879251) (lf 118207768879251)) (lf 12416639129) (lf 66526963769429) (lf 8121032761)) (node (node (lf 6375596059) (lf 126455112319016) (lf 6375596059) (lf 6375596059)) (lf 12819292335) (lf 69825498701911) (lf 3211535)) (node (node (lf 1384489) (lf 131955757547606) (lf 1384489) (lf 1384489)) (lf 127008023060679) (lf 66527500738601) (lf 3490121)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 11611234467) (lf 138553766936676) (lf 11611234467) (lf 11611234467)) (lf 128107668906181) (lf 136904835899561)) (node (node (lf 139273) (lf 14228168788) (lf 139273) (lf 139273)) (lf 31339638464533) (lf 6107619411) (lf 132507192074417)) (node (node (lf 119307817394327) (lf 14227767313) (lf 119307817394327) (lf 119307817394327)) (lf 105016045559963) (lf 1117012018828214424) (lf 8523604031)) (node (node (lf 11476967587) (lf 116560447045686) (lf 11476967587) (lf 11476967587)) (lf 104466222612640) (lf 6913040483) (lf 3178789))) (node (node (node (lf 1351813) (lf 3178861) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 14698504387) (lf 15839346858)) (node (node (lf 1220629) (lf 16912523388) (lf 1220629) (lf 1220629)) (lf 34638307581975) (lf 990910679573102740) (lf 811059)) (node (node (lf 102814874558611) (lf 16912449553) (lf 102814874558611) (lf 102814874558611)) (lf 11658900734477227884572) (lf 68725987057755) (lf 8389599329)) (node (node (lf 125906229469349) (lf 126456320278586) (lf 125906229469349) (lf 125906229469349)) (lf 55531042054213) (lf 1892455) (lf 3391797))) (node (node (node (lf 7379382255801213173892) (lf 3473785) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449600047) (lf 15906611405) (lf 132507057823949)) (node (node (lf 30238247673875) (lf 13422878792) (lf 30238247673875) (lf 30238247673875)) (lf 31339772813337) (lf 122060220711062) (lf 8121147447)) (node (node (lf 12684861595) (lf 136349643374616) (lf 12684861595) (lf 12684861595)) (lf 1564735) (lf 139103053766813) (lf 3547567)) (node (node (lf 100616656707747) (lf 119860995244116) (lf 100616656707747) (lf 100616656707747)) (lf 56629748359235) (lf 66527500755045) (lf 3244351))) (node (node (node (lf 253969) (lf 1187845) (lf 253969) (lf 253969)) (lf 16174686383) (lf 14966972615) (lf 132507192058063)) (node (node (lf 118209782145171) (lf 16644104312) (lf 118209782145171) (lf 118209782145171)) (lf 136901614297241) (lf 66526426865689) (lf 136904768684216)) (node (node (lf 12819112095) (lf 139649252048936) (lf 12819112095) (lf 12819112095)) (lf 17114325151) (lf 52232909938719) (lf 3227925)) (node (node (lf 89464347790445215167578120) (lf 14630518874) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 127008023109831) (lf 62129453998121) (lf 3359055)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 12550758563) (lf 138553901154406) (lf 12550758563) (lf 12550758563)) (lf 8560262138234951729288) (lf 132506789159081)) (node (node (lf 1187977) (lf 14630821978) (lf 1187977) (lf 1187977)) (lf 11363446580124630417428) (lf 6107586579) (lf 8892402629997261095088)) (node (node (lf 7969822190145161576596) (lf 14630469649) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104466222637210) (lf 104576584816600607743361050) (lf 17114710238)) (node (node (lf 29139809902627) (lf 125356540198966) (lf 29139809902627) (lf 29139809902627)) (lf 1597507) (lf 6913024035) (lf 3375401))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (lf 12684992677) (lf 7315497035) (lf 62129722662989)) (node (node (lf 46732801155093) (lf 1105937) (lf 46732801155093) (lf 46732801155093)) (lf 93696104703966975552176150) (lf 103367511432038939215151174) (lf 2040037)) (node (node (lf 120409073901723) (lf 92369177608216) (lf 120409073901723) (lf 120409073901723)) (lf 12685107357) (lf 51133398294557) (lf 3187075)) (node (node (lf 8412526040113757855876) (lf 139650460008506) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 117111478853827) (lf 108203214755541699262988326) (lf 3522869))) (node (node (node (lf 630801) (lf 3375485) (lf 630801) (lf 630801)) (lf 16040468655) (lf 5436465223) (lf 9298240007367613317292)) (node (node (lf 47832447000599) (lf 14362402902) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136281) (lf 66526426882133) (lf 7986798679)) (node (node (lf 14832378013) (lf 100066832859176) (lf 14832378013) (lf 14832378013)) (lf 69823216705567) (lf 995415378645057692) (lf 3260681)) (node (node (lf 127005875314855) (lf 131955623329876) (lf 127005875314855) (lf 127005875314855)) (lf 98530627489893313900199942) (lf 62129454243913) (lf 3178821))) (node (node (node (lf 9961593105864873607174) (lf 10201636888) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16174686377) (lf 1712209) (lf 17114718439)) (node (node (lf 7896026205551422750854) (lf 17046757502) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416524441) (lf 66526426767385) (lf 8523833435)) (node (node (lf 14966579355) (lf 116560312827956) (lf 14966579355) (lf 14966579355)) (lf 140200551866543) (lf 122610245099679) (lf 3227927)) (node (node (lf 6789194545579406164104) (lf 136354072559706) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1646665) (lf 128108608659657) (lf 3473749)))) (node (node (node (node (lf 873787397950718084) (lf 3457381) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4094042157) (lf 139654083887216) (lf 4094042157) (lf 4094042157)) (lf 1486230763086635074) (lf 9150666052578913616040)) (node (node (lf 1204243) (lf 15301910628) (lf 1204243) (lf 1204243)) (lf 12148056213) (lf 51132995510293) (lf 1007735)) (node (node (lf 1269787) (lf 15301640209) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 122610245001371) (lf 140203706269886)) (node (node (lf 55528357437477) (lf 138550679928886) (lf 55528357437477) (lf 55528357437477)) (lf 6644392003) (lf 57731139018789) (lf 3522857))) (node (node (node (lf 1237127) (lf 3424627) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 13758980293) (lf 13429788193594314162220)) (node (node (lf 99516071190675) (lf 11275395112) (lf 99516071190675) (lf 99516071190675)) (lf 105015642742935) (lf 103367511432038389123694614) (lf 2072789)) (node (node (lf 981886983952629915) (lf 109961363914776) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100906021037) (lf 68725987057749) (lf 3252619)) (node (node (lf 56628003282983) (lf 13422559304) (lf 56628003282983) (lf 56628003282983)) (lf 125907840344261) (lf 130857454854342) (lf 3506487))) (node (node (node (lf 9887797121271134814212) (lf 3359103) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226791) (lf 100949364644900102929465414) (lf 62129856897071)) (node (node (lf 84022336846697872777953286) (lf 1106016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12416639157) (lf 53332287348761) (lf 8121147497)) (node (node (lf 8117414157133615939732) (lf 117659019165736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819325111) (lf 1826911) (lf 3260685)) (node (node (lf 6715398561535624495238) (lf 119861129461846) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 118210990497987) (lf 66528037642341) (lf 3342663))) (node (node (node (lf 1302663) (lf 12080685108) (lf 1302663) (lf 1302663)) (lf 3557187619) (lf 132505178595529) (lf 17114718383)) (node (node (lf 48932092846103) (lf 11275477032) (lf 48932092846103) (lf 48932092846103)) (lf 1531963) (lf 136903762043081) (lf 8389501021)) (node (node (lf 8191210140627843104918) (lf 125356405981236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9371806279240076607646) (lf 140202699579551) (lf 3490073)) (node (node (lf 8560118009301034123400) (lf 15435874400) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 99135754491495030974873608) (lf 132506789404841) (lf 3408215))))) (node (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 102816082665643) (lf 126459138850916) (lf 102816082665643) (lf 102816082665643)) (lf 119311039013063) (lf 132506789388489)) (node (node (lf 1695919) (lf 13422362629) (lf 1695919) (lf 1695919)) (lf 1482805) (lf 6107603027) (lf 62129856946225)) (node (node (lf 88520954929301) (lf 12482723857) (lf 88520954929301) (lf 88520954929301)) (lf 94905178124558541550665754) (lf 136903761928345) (lf 139104060407996)) (node (node (lf 725166411895472272) (lf 139650057355316) (lf 725166411895472272) (lf 725166411895472272)) (lf 12685025441) (lf 53332555735073) (lf 3277083))) (node (node (node (lf 565253) (lf 3457383) (lf 565253) (lf 565253)) (lf 11879686315) (lf 120410416439491) (lf 15973843146)) (node (node (lf 10134659219) (lf 16643981317) (lf 10134659219) (lf 10134659219)) (lf 65424767508503) (lf 12544200349672429617172) (lf 1007699)) (node (node (lf 87421711769747) (lf 16107315312) (lf 87421711769747) (lf 87421711769747)) (lf 68723570860061) (lf 122060489179290) (lf 8523817057)) (node (node (lf 99517145063587) (lf 119859250413626) (lf 99517145063587) (lf 99517145063587)) (lf 1613893) (lf 13134568226422339960868) (lf 3178801))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228243499) (lf 15906513101) (lf 16980484301)) (node (node (lf 7822230220957683957892) (lf 12482723847) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465886920854) (lf 122060287959190) (lf 8523817079)) (node (node (lf 4093878293) (lf 125354526933016) (lf 4093878293) (lf 4093878293)) (lf 16980091053) (lf 139103053766869) (lf 3449251)) (node (node (lf 88859811120682653817520134) (lf 138551887888456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 8412670172895966150788) (lf 130857387475110) (lf 3178813))) (node (node (node (lf 1679517) (lf 1089543) (lf 1679517) (lf 1679517)) (lf 11879702701) (lf 13893198023) (lf 16175194319)) (node (node (lf 100615985504407) (lf 16107044871) (lf 100615985504407) (lf 100615985504407)) (lf 16711622839) (lf 53332287332377) (lf 13872496543862660726840)) (node (node (lf 4228112407) (lf 131952670539816) (lf 4228112407) (lf 4228112407)) (lf 12819292319) (lf 53332690001951) (lf 3244303)) (node (node (lf 57727649128487) (lf 136353804124246) (lf 57727649128487) (lf 57727649128487)) (lf 118211393151171) (lf 57731139051561) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 12550774955) (lf 139653278580836) (lf 12550774955) (lf 12550774955)) (lf 128107668971721) (lf 128108474212521)) (node (node (lf 270353) (lf 14362001413) (lf 270353) (lf 270353)) (lf 93089501971846011145191444) (lf 5839151171) (lf 132507057856689)) (node (node (lf 119307817394325) (lf 14228267092) (lf 119307817394325) (lf 119307817394325)) (lf 103916399583387) (lf 1794139) (lf 69827243663423)) (node (node (lf 11476983971) (lf 117659958689846) (lf 11476983971) (lf 11476983971)) (lf 104466222547104) (lf 6778806339) (lf 3162407))) (node (node (node (lf 1613957) (lf 3309933) (lf 1613957) (lf 1613957)) (lf 11879686309) (lf 981897982156300482) (lf 15973564586)) (node (node (lf 29138736029715) (lf 17046683653) (lf 29138736029715) (lf 29138736029715)) (lf 65424633159703) (lf 1761367) (lf 679987)) (node (node (lf 120409073885339) (lf 16912621692) (lf 120409073885339) (lf 120409073885339)) (lf 11658900734476825231388) (lf 53332555816989) (lf 8389533793)) (node (node (lf 6641602578041397330052) (lf 131953878499386) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55531042086981) (lf 61029942616135) (lf 3424565))) (node (node (node (lf 7379454313395251101828) (lf 3506553) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702699) (lf 8707854109071898132676) (lf 132507057823917)) (node (node (lf 47830433718291) (lf 14227767303) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136309) (lf 1777753) (lf 8523800679)) (node (node (lf 14832345243) (lf 138548666662936) (lf 14832345243) (lf 14832345243)) (lf 34638576148527) (lf 139103053717709) (lf 3383707)) (node (node (lf 127004935774371) (lf 14227865684) (lf 127004935774371) (lf 127004935774371)) (lf 56630687899719) (lf 57731273498697) (lf 3277119))) (node (node (node (lf 385041) (lf 1089553) (lf 385041) (lf 385041)) (lf 11879686313) (lf 16040714439) (lf 132507192058031)) (node (node (lf 118209782210711) (lf 16912449543) (lf 118209782210711) (lf 118209782210711)) (lf 12416622761) (lf 66526963769417) (lf 8523849851)) (node (node (lf 14966595743) (lf 100067638165556) (lf 14966595743) (lf 14966595743)) (lf 105015911309487) (lf 69825364418591) (lf 3277077)) (node (node (lf 89464347826474012186542088) (lf 125358956118106) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 7896134315035445444742) (lf 66527500509225) (lf 3375445)))) (node (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (node (lf 837765199746654370) (lf 139653412798566) (lf 837765199746654370) (lf 837765199746654370)) (lf 8560262142083443769480) (lf 136904835670185)) (node (node (lf 1319057) (lf 786437) (lf 1319057) (lf 1319057)) (lf 11363464594523139899412) (lf 1744981) (lf 1085498367919390896)) (node (node (lf 7969822186296669536392) (lf 14630920282) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855787295844155546) (lf 122610379350219) (lf 17114710206)) (node (node (lf 55528088969251) (lf 126456051843126) (lf 55528088969251) (lf 55528088969251)) (lf 4765294659) (lf 1876069) (lf 3408169))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (lf 15906218149) (lf 7315497029) (lf 62129722662957)) (node (node (lf 46732801187861) (lf 10200743943) (lf 46732801187861) (lf 46732801187861)) (lf 93696104730989123407757334) (lf 103366625961301253300994070) (lf 2040021)) (node (node (lf 120409073868947) (lf 98966247473176) (lf 120409073868947) (lf 120409073868947)) (lf 16980091067) (lf 68725718605901) (lf 3195139)) (node (node (lf 1368103) (lf 116561655005256) (lf 1368103) (lf 1368103)) (lf 125907571876035) (lf 108203214782563847118569510) (lf 3359031))) (node (node (node (lf 237573) (lf 3391869) (lf 237573) (lf 237573)) (lf 11745452199) (lf 5302214727) (lf 1957999)) (node (node (lf 47830836371475) (lf 14630469639) (lf 47830836371475) (lf 47830836371475)) (lf 31339638497305) (lf 48934106603545) (lf 7986798647)) (node (node (lf 12684861589) (lf 102265856147496) (lf 12684861589) (lf 12684861589)) (lf 69823216672799) (lf 1135028616763703452) (lf 3178765)) (node (node (lf 127005338427555) (lf 136353669906516) (lf 127005338427555) (lf 127005338427555)) (lf 98531217785703672605851654) (lf 66527500755017) (lf 3162439))) (node (node (node (lf 1302673) (lf 11274616837) (lf 1302673) (lf 1302673)) (lf 8855234388183685070992) (lf 62128917192783) (lf 16040911055)) (node (node (lf 1253401) (lf 10200743953) (lf 1253401) (lf 1253401)) (lf 16711622825) (lf 119311441764553) (lf 8523833403)) (node (node (lf 12819095703) (lf 117659824472116) (lf 12819095703) (lf 12819095703)) (lf 140200551866527) (lf 140202699612367) (lf 3277079)) (node (node (lf 8560118009301034123428) (lf 138553095848026) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 48933166964745) (lf 128108608659625) (lf 3490133)))) (node (node (node (node (lf 1089541) (lf 3506533) (lf 1089541) (lf 1089541)) (node (lf 7315267629) (lf 138555109113976) (lf 7315267629) (lf 7315267629)) (lf 1486237360156401730) (lf 16040960203)) (node (node (lf 1543675923) (lf 15435874309) (lf 1543675923) (lf 1543675923)) (lf 846777897163456660) (lf 12544200349672429731908) (lf 974947)) (node (node (lf 50031738724379) (lf 15302008932) (lf 50031738724379) (lf 50031738724379)) (lf 33539064504365) (lf 122060556427466) (lf 8523849849)) (node (node (lf 55528894308389) (lf 139650191573046) (lf 55528894308389) (lf 55528894308389)) (lf 13356277955) (lf 59930162274341) (lf 3162411))) (node (node (node (lf 1368199) (lf 3473779) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 14832738507) (lf 16175177957)) (node (node (lf 117108257235091) (lf 12080021511) (lf 117108257235091) (lf 117108257235091)) (lf 104465954168998) (lf 122610110881991) (lf 2072757)) (node (node (lf 981886983818403986) (lf 116558433779736) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021021) (lf 53332555767837) (lf 3260675)) (node (node (lf 56628540153895) (lf 125357748158536) (lf 56628540153895) (lf 56628540153895)) (lf 125908377215173) (lf 130857454854310) (lf 3522871))) (node (node (node (lf 1286289) (lf 3383707) (lf 1286289) (lf 1286289)) (lf 16040452263) (lf 14027448523) (lf 69826438291535)) (node (node (lf 84023517546408279781031942) (lf 15301640199) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101717107974313) (lf 66526426882121) (lf 8121147481)) (node (node (lf 1302559) (lf 119858042454056) (lf 1302559) (lf 1302559)) (lf 12819325103) (lf 53332690034775) (lf 3293453)) (node (node (lf 8486285992611741450374) (lf 14362083414) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127007083520195) (lf 62129454227529) (lf 3375433))) (node (node (node (lf 1433735) (lf 12214255621) (lf 1433735) (lf 1433735)) (lf 3557187603) (lf 132505178579145) (lf 140203773452495)) (node (node (lf 84628054144109948558278664) (lf 12080021521) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 33539064487963) (lf 119311441666201) (lf 8389500989)) (node (node (lf 1318945) (lf 126455917625396) (lf 1318945) (lf 1318945)) (lf 12819341473) (lf 1004422578034032798) (lf 3522841)) (node (node (lf 8560118009301034107016) (lf 16107044960) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 99135754527523827993837576) (lf 136904835915977) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p2228221 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x223c0db8027004a0084002800310c6227c0e4820300e608fc44383d903e60ffc3d0879a8beb223c0db80fb01f2058c43580270042001443182ab037e06ec44f85f5114e2a244438ab10e8a1f843ec4ab1804a008c551c7ad152b0a5454945f58196058c07c80fb036e06ec15781bf152a227c4478203110e17d44358863153d1e863a587e48beb0abc07d80f9060711543f1828f8e9221343734203804e009401187a107ca212454d874511161fc440c84a30d5616942fa41e7836e09140f38aa3037e080c2e885d911361ad4453420390fe058c1018301060603ec07c80cb004a008c01081f30f2e1e643a287490f5a2134147887b151e229c557c6c90dcd2ab61b488ae9547079c0b1824500b2000c4318aa3113e06dc07d80f901aa0abc4478a95154a229c54488870bce2a9e35a889a954b17242f78a99910e0f942e14a95911e227c4358027004a0084002886303e61e643cd87490e9621343f287a1110e1f6622a83ff00ea0f643d1c767108a1f623d0ca89154d079e0b1824504060c0418181b701f603e4065805900ae21ac001800110c6079c3d18125152a21fc54c888f154a1b54554874f0ff62aac03a87a10ec92aae36a848d0ad20f4c25a4aa9804a008c3d58847051e21ec5478aa78dce229a548c2dd15212a9612280590006218c551c1c90f421e42550c3cb0b852a6612280590006000443184af01be1dcc3d0c7390f42081254ac163048a079c0db80fb01f203540df8a951532229a54fc075152e1d8a54ec48709452a6e27b84c89533091402c8003040a1e7c54bc735151517d644d85f50b8529be0128023051e1b9c53787ac952b223c44f820306020c0c4358027004a008c010800510c62a244438a9700ea1d9c39e87d907b22a541ff4a97804a008c22a8a958fc21d143d6828f15271ae443d4455804e008422a4a91868a0e4a3d1c24500b2000c3c387410f460812547c2e105852a361c9834511552a2e3d3878900b2015c43581810e62099222ac3ff08aa100a544c3e50bfe170a101c05900ae000c000812304061e1c41987a2950f09ec1918290950b09e416581bf052a16d4541c7ab1047217c4114a81875a169253fc58d0b4529e62378a7894fb1a04237808894f7198c3174a7984c2022253bc6710e2929d640c8a6f90b22122529c0db01b2070a413c945016a25ea310c837104d0c361868a6f14090c3653a8a030c420c341098215041e246c46e88990dea294c4f6842d0856109400e808900d604dc2a68a7694df0c3431086250426246c46e8a6f061a1884312871694eb18841868213042a083c48d88dd11321bbc3788a0513da10b42158425003a02240358a75026e0ddc0ad831494df1c541bb8a6e94ef0c540bd852094eb18841868213042a246c46e88990dde1bc450289ed085a299400e8a73826e1482538c361062929be234808894db1d2440e4a6b833e2582530c0d5056529760df82b094b3251428389bc94af29843fd4621861a084c107891b11ba226452c8621140a1bbc37a8a0313da04d409780890c9201ac313854b08e2147a310ca59061a084c107891b11ba22643108a030de227b409a812f14ca2944035851f089a189a310c30d14b20c4438b8a57061a2974310870694af0c3452c8311123623745358a5714a129ae48d8899029e19243134a5994d6296429389ed0dea1c545024a6b91ba246c52e8a590a4e27b437a8a0514a20ddc18a4a59861a084c1078a5913da1bd45028363061a083c1098a5913da297437a8a0514d31c5c533c7130629296648d88dd113214945328a050dde280c52c854d00d529761868213123623741878a5d140a0cdc50186f113da149c532c5790aee0222531c6650e2d29863a787ee948b00240d08a4494bb0c34187820f1236226437786f5140627b419f806b14b3152c2924a558a9601aa186c30d0632237448d8a55140a2974528862f0c520c3444c8a5914061bc44f6842b0112297e1ba831a94bb2954502830d06ee0c6a52cc33f0c912956186891b11321bbc5018a550632294e3778a03067e294a52ac62d0c920cfc18c430d9236237444c8a55029a0c3409a8a4d14a228143778a53140619243164a4d8c5218bc11c844100d50c3652a814d123622644f6830d0de2293252ac91b11ba226452e8135025e0c4c52a86290c5e19242158a0301121bbc52c4a5d93da1bd450283630625296e12e819094b30dd45024a5582e6246c46e889904c2022433d846b140a18b437786f5140627b40978648861b27b43788a030dea2814316891b11320c340a6833d00d6108452a8a5782ea1c6252ac9ed0dea281448d88dd011219f43144a539236226437786f5140627b419e842500d5294633e867b0111293e3b2875980ba1ce43ac4a4d8c92280a525c73300112926216862c948f0024522c05d0e6621443ab4a43908e290642f87b68c931924323806a947f10ac51ec5770a3d28ee198831494730f942624a37875a26f251ac7210e4a280c3598a008387070c0e28a33801201d439b88530ec928c63b280748e8f1d1c42d4a2f9072217c4234a2d8742189a23bc0eb099111761e9856308ee1172515ca2b13be13bc4dc4a2b89b6137c4de4a299452282c50985cb143128a65148a070ba62822514c5cd0bba2842512ca25144e272c26d89ce944f139426a89de944b275c4f384d11401) (q (ReplayFast.packedGroup 6 0x8c54e4775804e00940118a8f0d421a8c35c877510f52a3e5498025004609e414a82b1040729043d541e7911e000c07d80f902c6032c000886303ce21fc06f87710e6a1e24547889f004a008c54b887704061a8436388af06d2217443d8a990d460a5254cc027004a008c01087ad0f661d143a587970fee07bc25185ef156d217616e82c08407080c3a7885d051e17242f585ef1146221c1f285bd099a195c335855d0e2222ba54bc1d500ae21ac0c082e30e4e2ab41624a8f8d922a3c1fd8876951f015c435818105c61c9c546c8af06d20b023dac27507210fee2ec828e83cf079c43b86cd00ae21ac00082030e9e1edc158828102461e0439a8789051e17242f585d90bde228c44f888707ca06042de866b06631c9c457428f804a008414781ee840721b44328027004a008c01087950fde07bc2e485eb0bb217bc451889f110e0f9454d85bd111619bc33684a3090e022444985750999079e0bf805710d600040f38279050221ec44181230f021cd43c4818105de0cc43988a8f0725079e366817f05621edc3a787ab108e079c101889f03a60094011829510f60bbc1fd88af0e3e1c9445588a3068a09d41c943fb90da21941fd857b0afa02221fdc86d10ca13341f685bb01120db438d42038dce05fc2e988a304ea225c0128023052a21ec39682ef1519079e37385c907f61b9c2e480250046174c2e688a3113609d4101407385c60b12001c0cb00e6000c06a81e68f270c741c9478f8cca1c523a0c2eb058517a6216852683cf21fc43b81b705c60b0a0e3c74d0f69000e03981b702c6032c001800110c6079c2f4887f01be1ddc3a08793038e18343c745e983ce1724447807310ee06dc07d80f901ee21b4432801f055617a445382f70dda1ad427e889b009a221c2ef81fd151f09d44514a8985ee09d40fe4a758cd61c523f5c673011117a62e48877036e18341fdc89f03ee226c2f18a9883ef17240138025004600842e185bf07960f9444385e9114609d433581f7115e21ec14a87ad0e8a1f8438f83fb115611d4325869a8c1b173444d88970e5a1aec45542af868e01aa0f3c07310ee06dc07d80f902c6032c02b80030002218c0f3887f01be1dcc3bb87390e821e0c3c98123038e0abc43d827b0f1e0c0601280230d921b9c42482df90b21eb414a42af85be0b0a0f3c88f00e621dc0db80fb01f2058c06582ab055e0ab40f388a70602185c30686130c02221c44d88a3113e16343f5889694df128c3f6c74b0fed1fae0138025004211e420187e10e8a20642d247db89461f6640e88370fe91f3614a87658fee115640a87b2865f1f84181c8590fe10c06180889f1512221c35c887b004e00940118021052a1eb43a287e108a90c06013802500461ad435c889b10f6163414a85a5048b29b43d841e7804a008c0f386a50dce09141814203852a21ec0fbc2ef035a07da0f3c88f10ee06dc02b8025004600040f381230f061ce43b2830104050c0e424889b0e8a1eb414a86c310f50c060db886b10c60c0c1808075038a227a0f3c88f036e009401181e7065e080e101889f0dce21243a287ad052a21ec3e686c311351f362c682448407009c0108203110e1b9c42687490fc6115655083fe865f21dc0db805900ae21ac012802310c60c0c180889f038a01d43b187350f121f1c0c086e7108e21243a787450f821eb418282950e5a0cba180c0270042080c2fe888711461b9c42687490fc6100c23c889683cf0c040f34245804e00942d28a750dcd079e537887b048a015c43581e70e6a1e240c086bf0e5a22aa181c303113e009c01286e7109221343a2874910321f8c22a88870c1e226c2f6c58d0b49079e02c800303cd0c0e1018303110d0d6e3f188371099079e3cf820480e7032c1ad807301aa21fc0f385ed114d1dd614a87b30e961fdc251873d8d6e222a2fac8830de622aa2f6c1b70be9079e2e481b70bd61764451879b113d01ce1ad81e7036e03e40b180cb00ae21ac0008863111e0f6445385ed10fe037c54787730eea1ddc43d87390e7a1d043c187670f26048c092827b0fca1be43d5874f0f8201cc03a8249060a0c8c35988aa80e706dc1ec88a70006218c03981c90ba22a9a2f6c1b707b2229c2e481bf113e2a2444385ed11461e6e33185be87b31764552889e86b706dc065835b01aa21fc1ec878f914e17d617382c288bb048c37c8124883f1d3c3e043d986b603ec07c802500421b2c559823f06b6035407d80f902c621ac4318a9f02c60f64365841f0e9e211c373441f847e058c02d805900ae21ac00280010fda1fec55581250f021e1c39a87410f121e9c3f5818104ca196c20f845c87b308fc001886303922a5c3c7435b83ce06dc07d80f902c6032c02b80250042000c00088630bea21fc06f87710ee61dd43bb87350e721cf43a087830f9a1e4c3ed8123024a1be41ec88a7151e21ec13d87e50f561eb43a787450f821e5c0f9823f0f361f640e483050d9e0d6a3f2c27b004a008c14a47d9836e2a3c43d827b0f362aa43a787d9069a0b9c162479b84c605fc3cd47d984c605fc3e083050f370c74173839287b3223c013802500460084002800310c61f6435086c9113e0724039823f07b207cc3cb879b0e8a1d2c3f887e509460ffc55bc88b156b221c545c3e515351f6601280210fb206f45458ab383e60a3e14787988fb3) (ReplayFast.packedGroup 6 0xb2455c8ac311062a743a787c10d7221ec359827b058222ac1a6845d86460c1a229c05b01aa2ae4065833190fe1ae443d82e71586220c35b827b11161de43b28a6885531acc56185f480b7223c55c80cb00b60aa427e8897110e1ad435c8331113621ec3fa82cd05ae1d2443f8877103a2a7c44f85cf0bd90aa616482a908a621fa02dcab900b6225c012802300421ae435986eb066221ec45587f10fee1d143a5877b0f6604143bc8299150e05fc18e827911060e341ae887e80b7223c55c80cb0d7221ec02d887f04f2009c01180210d6e1de444587ad0f661d143a5877b0fee04142538589112d0b7e09b831a8557193403541e78e9a1e72002c8170b49000e065811d000a000c06a8a6510fd000e4478003114e225c39388af03ce1faa001c2ab02c6001422e87830e721dcc431800101be000c16f8453859a2a4a16fc6a90046008416f42ab85562afa17fc3e50991001600181630196001406a887f0e7a0bfc22988a68bdb009c01285ec88a72ac422947818ca21a6a229c11d00460084082877b0e8a1eb4551887b0fca114c441831d0f022acc5504abb8ca22aea546c36910b90bfe00280d510fe000c39e80cb05fe0b2454680cb0006001406a887f0e7a0bfc16486d11586220c54e874f10721ae443d82d704f621dc35a86b70586226c44581d5090a227c2c686b0958b16342da4a9d8fde2a7217fc0210046041435c887b08a61dec3a287ad004a0b9c561888305fe0a52561c35d05812b060ea85be95670dcc18a473d89c2135c39e88a69023169407ec8190f2d001600181630196015c000886301fa0a8406f87730e721e0c091800510222acc558c2db15612ace0118021020a1dec3a287ad0fca2ac643d8aa390ba0da4457871f152f1afc4554a958af628ee33f871491470f942de481195660012229c025004600840828299054e1dea02dc2e705510016453805702c6000443180fd0542037c3b987390f06049409187e7111e000c06580270046228c51d82c9055213e444b888b0a56121c25387ef0fe21d3c3a2880710222a3402d80050ac214442c5845308390aa6436886505512a3e12e80889477008c01081050ef61d143d687e51525228e45382ab81fa223c065886d10ca133c17382a9898e132416182c108da09741b3808881fb223c001811d0196008c010887f01fa0d3415182ad05520aac4538ab3020a1dec3a287ad114622bc3f5c7eb112d228e1a68351110600940118295147621ea3f5c86d10ca1cc445187190e2e15f42bd87ea8557008c01082ab05bf04143bd874515610aae01280230d7221ec15582df0f2d1e0602c80570002048c3c087350f8f1f1c19642ab899e0aac44384eb0e790aae012802105561bb435a82f70992226c43b83e503de174444f42ab804a00842e48617152d0a9e42c87ac81fb000c0118021054e03f415282ab157204143bd87450f5a1de445388970e5a22ac0128023052a1afc43d43d98bae1b9a0fbc6e707b2175c2f18877113e07dc44d4779804a008c54a42a7804a008c01086a3054e1b344538ab9020a1dec3a28aa281fb000c07e8779059a0b5443d86b9114d206642c88188ef3008401181050ef61d143f880270ef21d3c3db82b10d5e128c44582790d8a21ea07ec0fd151e2afe55988a6957b1af44554abb8ca601aa3caca410f291df640a877c95732ae455986b7114d2ae644584e7112d2ade4288780956713cc44b4aa990a61e0a001c0cb000603545544a6594ca0da41ae88af0dee220a532c86d10ca2acc45586f10de61bbc4498883115e0c6c38c82c704ae2992559c86d10ca05f444186f70df222bc44987170e3219f4532445d80ae000422e4aa990fe225c5548369115e1c9c45386b30e4622aa556c6330b9629fa554c87f155203ec4534aa9912e2a9e3938731115e298c4514aa18e3e22ba54eca690e792a5e0f7887694d3009c011879894a319ec38a4799890a128a07cc7490f31000e001888f02fe0474065886d10ca03e40f388af0dee1bd4441889306c20d7c04483018ae210ac29341e790da21941b5836d011215ec528871481f303e445786f70dde220c455817d866e0c5207cc17d11261be4378888311560cdc53487188007079c1a6888f0196000c07c887f01f70b9c16040f9869a03ec07c8163023a032c02b886b004a008c00082a9060222bc1a88883024628ec3c0887b0e6a0a543c487b303021d2c3fb8331804e008c35b86b3111622ac29e84a6860305fc012802302fa2a5c449400383ce0d34447800301f603e40b1805710d6000443188a70602227c55080df0ee21cd43c48181153a0cc2550c8a70d9a2a8443b828f0b9217ac2f788a3110e0f942de866b115e2a9639388969543229c1a6817f153a22bc1a887250e3e220c45188ab066e09d41c74a9d912e1cc445183fb8cd61c5a180c8a7069a000c07d80f901960fec43b830110fe215e17182c0860303e407d8003114e0fec43b82a906010fee36483fa8603229c42b887b0c1a0c0242bc897069a215a0bec86d10ca15cc0be8a510e39215e177817f07220e3413a834511461cbc455477590b2215a0f3c1e7114e000c07d80f902c6015c00088630eea037c3b987390f06048c54e8124952f1ae454b887a953f0bac54c4a9d804a008c35c887b04f62a5e14a87b30e961fdc54b873c953307541614a97804e))) (q (ReplayFast.packedGroup 6 0x3d21e0c02f0781032601580c8836b00b40da41e3807e078a0efc03f03bd0f1e01783c6878700bc1e143c9805e0f220d9c02d036506c601681b0835f00b40d7478d812e2cea399c02f0fd5068e2c685930b2a00240d1873310a21e325b9c4e10ff52dc6024811896df10ac28f4b6d885618b25b2c3ed0b8d203e407836313b6273c393872316c92dae0c2839296d311c4231869896cf1a4c232869a96cb275c35989d896c710ac33b862696c3012408d47af90961eba5afc14b07192d2e0ba8314901f2d2c4eb8359101d2d7624689ca8ec7190c322806a80eb1d8c03a480f939e276c5a589d70e62298c4ea424d849a092c158475f80ba203c3af4b5b8d5616825acc52d13992d2e35989d916962d5e4ed8b558e46273a5a5c717169619944ea4b5382de0e425a8c58d13a12d3e1098312969b06141c64b4b8d66276439789ce9693185c5a3c5070dd92d160c681b2968701240894b41831e0c4a59fc6770b79196e33a871c86b31c9c4e740598cb6197403a805906b12cf610a8312967705a40a58186965f2cbc2d84b398c2e13f43764b378c2e1bb259ac57b0e312cce21483a4966312344e64b2f8d5612ea526c275066e0e2a327c31b0626053452642ab8c9e0aaa3ebc8510fad2cb62c686cf0cb216ca595c1d5057d2ca61408351060d2c9e36586cd131d2c9650b86d113c52c8e0ec82c6964315442a7806a963f134454e4b1d86ce039c1604b1b888e120241bc58d106d20ee41d86b0951f00fc5474b198ce60dd438b4b178af629da135c26b0ce61a6254fc4e3090e2a7a58ac27b04f22622589c37b162315f438c4777833e1ddc5694b0f91da022255fc0fd03dd1d8e42887628eef091414840578b62015c2d047698d622afc25a40dd80ea03743b488330eed2ad63938731156a24ca586c27b05212c2e24f87d90b492c261b982c695eb1b5457a432f8b960eb41fc832f093d2c1e191885b0e012c1613c8a609607172c2d04b018e5e249a3f9c84b0fe52bfe397892e9037212c40d4afd89ee28e23dfc7d30f7d2bee396892e90ff1634319887e95f30eb42534af785ea0e2257ac4b50b622bce310880095e32a844994abd8b92184c55e85b295df0f3c3fbc47907f111563fb845505250ab615685b695db0acc52982b08ecf1d9c03a4aeb8cca1c6a548c2d505b62414548890095d319d438a4ae78e4e246a409c81510252b9610a831a8c4b149c312831a95c7026404b836905ce0e4256ec09b01322b72570c36914c52b7e31886650d2d2b76332869895b7071c1484ad98d06189a56bc72312352b561a68716952f0f2c54b4ad3833e29fa568c09b013217e434c4acf8be61a0a3d1c7a300e92b3605a8294959706fc2d94ac9833e0a441228a8090d713b405a886b0dcd2a4604c809715212b1e3988926851f0f2c14747bd900620543de4abf8ffa216441d4abd837e23f255cc6d5090a0f3c1d684b514ae127a55acaa1124d05860b08a648ff71b643fd4ab18d6624aa553c6750e2d2a9606f8846954717bc37347fb81aa12e23a7c7ef0db203543a787fb09712a4e54982929543026c04c86650c821a5a54fc3ad093d2a76242849e952f195c2d84a9381be1eaa534c6570e29299624284a0945f17343588a2f155d1d1e380874710350b7616e839294ab195c2d94791837e16d2244c4890916291a39bc0090f22214c39b4a4f949e01d23ccc0b50f311d5e3ab805c94971214447c0b5094121fe1d685a090f709fc39ac735149521de1e784b490d7213c3f684a090c702d41494837875a16843ec849e903b1a7c0cf87f10fff09142d147f18d4602d40cf82d705291fae1d0843d078d1f9614a829705921e4a157c349055d1f8e33781d70b7d1f3e38a871906da29e22e2c3ed0b891f264de87c189fa277a3dbc449078d1eb64e485e7141d1e7616b804502091e262e785d112b11e0e263840709991de60b58177071d1dce2a68a548ee311ac22f86988e9b0dac339871a8e9719c423e86988e930da438c474587c616f227dc4fb09911cf633185bc8e7317ec2df460d8d961b9c229860c8c9b09d41c5460d89aa29a22fac1cb03f517b641b87e28b8b19b42de4589836e171a229c30310910aa618184a6851f1d3c3fd84b483ef212c3ff416194ae12d206fc85f0ff5015e41188168007037c44f40018196000c453800101aa21fc558805681bf17b444d40598ed220cc3e740578002035443f8003114e034c55c8057115e225c1b48aa680af016402b886b004a008c01087270e3e22ac35f887b157a222c53487f10fee1d143a5877b0f66041414c87e503020cb43c588530f91016e1e785b08003223c00188a7055207dc43f8001115e0da43f5400181962ae400188a7111e0aa40fb887f05b6015c43580230042000443186c700b61d143bd810502c21c9c06f405b804e009401187ad0fe21f9414a88830d5e2b0c1ae84a305c60b1c4458877036e016c14741f78006229c16d8ab9004a008c3668279052a1eac3d6874f0e8a1edc42486e71572000c45386cd0b9221b44328aa5115e1fac1a6836b06da0ac404481b703ee221c30683e1113e19fc2e240df81be06043b888510f11016e2ec85ef00b50aa600188a710f60aa454b433185de1ed2154c72d112d016e55a889e80072ae4065805b01aa21fc001833105920aa2001c0cb0006016c06a887f08a6) (q (ReplayFast.packedGroup 6 0x2ff63f6883c97f70c745864bf98eca128a343c68703d52fde019803711be2fd60cf81ee97732ee40cf891c97af00e401a84ba847f1d4402341f383e607bc11f8264864309ec1908bd68a6314c424f4bf3816a128a0dcc595037216ca5f8c3a1087a0f0a5f5cbeb07f12fbe243849e848309040f8486385ae218a5f6c48f09692fae06f87de97d3121425a4be789fa28e25f2c46109052f8e5f1851e8a5f14bc08f851297c705d42924b8b807200cc5c588ca9487290c5ba4ba5974a28c20cac19505292f8631d8878971f0a045c74bdf88761202480c90100220054009884496b3136c4f541638a7a2d62092c2e50fad02960b180a50249091e2c685d10b490816123820497bb004c41d44918026214a04fc09f092212e2010c2730d35000601180210002040a5edc6b7119d1df63d9877d02052f6624880a509712f5e05b829697ab14045cc4bd3891602c42504bd18c421d725e7c58d15792f362fd88a2979715945d84bc98c0e1a4a2c3c7b30efa1fb43d885ed14da02d42738045075a2edc3ce858708052f1e0c78216978b011c0f74bc3890a27aa5e0c761102e168a5dfc0eb05fd2ef65dd81d9099a15c45d442ff89fe0bfa5ddc1d907da2ea25dcc08d012207ca5dbc3ad0bce127c3558a808497090c12581ea976b0e6c4044bb3841a18a25d8c48509712ebe2428814975b09ec19080b705252eae0b7838e97530054008803e974f067c2d34ba58a7e14ec3ac4ba385b2066e13d819a89330a5435584990b491f3605a87cd111d04560758114911f139c4474495892a1cea5d0c63d173f01744184b9d9242238c5274b9b88da2c6c2c04b9981d6131a5cbc49310112e560de81b914651f5e07582c083370c7c0cd82908fab1f5c3ea4b939726273c26989bc9727134426c89b697230f3c57a4b8f86a20aca1aac3b907490d4e1aa8353149d2e360908a46971711e42004b83900e144c5c185109713163433a89ac922f245c00a8011002620ca5c3c58d0cea27c25c2c27b10112e0e25a84b90012058c404812304fa1cec3c247dd8fd21072004c58d0b2200e422b83d700121f725c0c53b075e127a5bfc58d10112df64e789cd0abe272a5bdcb7b05a60b644b74b7b92a60b3c4aa4b798dee1bd44d34b7796ee2de44f6856b13bd2de62b0856513b92dde50289eb0abe27e25bac28105612d26500852d13e92d162bd857d00292cee231846d082d2cbe10a864e95db283c2f2896c957305bc0c34a7983ae171a47ac2150ec618a2478c7630c4d23b604384690c5e08b410b48e98bf616f2472c46d08d20e92470c041007a132246ec17502712366507896d142e267c2c686d70f212356040807d0b05231637986ef136903ce0bc80f288230ed420848b9918a22e22f5c5e10bd6282a027c095009d231646289df09c22512468c0ed0581233637886f3134d23261138628918b136c27989409183216426d886e917b20cc2968858917328044f384dd129922d64bd897709b6260a456c06702712256020803f0b8d12ce40485b509660ad20d7c18d035d22260cf8a86910b10b41d2422d8c4e08b431741af845206ba43cc19d14fd1dde2e8877690e3134c55c401d914a0072437c8911179219e44688b890cb220445a485f915a219242cc89910bd214e454885890a322c4429484b91122142422c87d1095210e43a884490832284421483f913a210241dc879107d20e6442883a9067225441c417d86ba05f2044c87101111f464378832807700a401d403190ce00c200fc01f0fa121a60168a78809f00a4027404b8052012a026c0290099011e0468033008d02264348088802b0054044401380260222008c01101110076474801c917b235400e48b991a2007245ac8c500392196478801c90bf237400e485991da0072429c8f500392146466801c9097230400e484591720072421c8e500392106470801c907f22f400e483b9192007241cc8d9003920ce45a801c80ff01fc00e407d80fa0072020c041003900fe01f801c807700ec00e4031806200723e8c86500390206040801c807b00f400e405d8fa20172004c7d100111d0e41987428e7f20cc39f47a990661ea23aac8330ea91cee422873a8edb21143b647e790a61f9a3cfc8510f3d205642588389013216441d480790b220223e1c8590f851d8642f87608fa7217c403477f8fa61dfa406c8151019200e40a88028d63210c358483d90821ac241cc83d0d611d8641c86b08ebb20fc358405d8ec201723adc75b00b91d0e3ae805c80131d0c004473f8e7e002239dc73b00112a1636b8aec8cb31b5c54240598cb20162564c6d5165d2af62f38ac894a71b5c55e40578b1a015a41bc5cf106d21fe01a8a52838700dc0e145d58baa21fa435c2db10d51f3e02087ce834700940d14b2d85f62d2258ec5cb16592c6e1728b1c95a71744569460d89aa183253ec04114f9099604882648303023c0c040bb804602ea0e4c03703910f5601c83d487af00e41eb43b1804e0ec2023c021008d02e601180b894f308a45a247b781362c6a017c02f0f6d0fce02083f287df01041f743f180820fc21e2c02f0789013e01d804e8903026c24044838136120a063c02b018d09de04c8276946b1ca451a404b8076012a026c03b0099061e04b81868fd7010453c40f1807a03c2079c03d01e5078601f81e083bb00fc0ee40f5807a) (ReplayFast.packedGroup 6 0x4ea645c48709d221e2644c5fd18e3074c2df4c51952a312c6048c4f8afa319a625c68118330dac38b4c09920a004c008801510c92fb613a869a850b16fc2de83df03b20102141c28505061cea2c4c6570b112ef647c8013002a0044421488184f21b6444040f38e3203cc1634bbb8df220221cbc39717d9002e0058c189753002c6044b2f80162eea590c00b17512aee0058bbc91eb002c47a4a4580162cba03fc00b00fd235600588d491e3002c478407d801601f201ec00b007902060058080807f002c01f48e180162382020c00b0081225600588949163002c59042ab80160aaa327c00b0c9d1d8e0058762914b002c55d42af80160aba3b9c00b0ee501ae005806a8c93002c32440598596016244cc43d085d2246114821690f3202442486e688b305540c3419d875e0eac52240298b1a00b401480890339092e25d8459097100a653f8879005106765ca8a3103d6087c3ac4089837a092c2d9402d833a00a60cb8a46801f002c01f803d04f209ec4328b09107100361b4807280170034005800f005222c40168890805300a4007800d00160224016885318e2314c45240898052312c257800f001a002c44c802d10a631c404488a505ca0b8c3a4836901e61c5c163867303bd22a622984a281131c9c044402d8d6600b2044c089116121d605a87da805b002c006800f10be21d444c802906d2002c006800f10be1cb439788a9114a0b9c01682bf189e0b02625c029001e0034005886f1132322c4528c4b10be1cb439188a911620b9c1b48c8918a21c5a625c00b001e00344378c8b114a226401486b310a61c9c45887490afa31446254c8b913200a43988729115222c41738088991300a41b380ef0581321e30986ec98b719e462d4c858d4a168a3edc5e7075a1f6c4504c83891a157c25a432b87e21332059c32b01660a62627c7170e3205e4627408980520da43a4808902f20b02044c02906d21d2415f871704be0222640c48d190122860cf88a10d5a2a02640c56b097131b6246855f0971313e0068c4f18d90226238808898ff0eb429e8a9c97971b445e54c7d890a12ea63dc72b003931e628f8c7788e2189a63ac67b0aee1c72620c1df04be3102639c2e501d62b0a638c731113131be12e81de98db097c0ef4c6b842e18ba634c1df058d318e1b48716850b0a14245880898bf135c3fd4c57890e14cc2504c4f8cfe317a620c2570c5130a6109862e94bf084c52f4c1584260c6a525c55f16e5115605a84d708aa292a57cc4eb15f11d3e24384d7149615ac3a747ff833e1ffc14a4587816a161a5fcc61118912c460df8c28917b184437648a1833e179c5fc402d8c2600b244ec1dd0b7d21f60ee85c68f97028409142b38da60d5c06882b28b3b20f435888090fda071c42484a3052a1674373432d865a1d0c3e54029805222c4007800d001621f4448cc5710a510e621c85a690fb002c006800f10fa2236359885e910316343b4487d805221d64588723113100a60148875001a1c5c1b1836b06da23b4044487580521c52312c4871829138606d84b880532204620802910fa003c006800b111a214c44c86bf0e5a217a014c00f001a002c620836d00522c444374063826a1892014c8811882318c01440618af21c62015c731003900a6257800f001a002c4468853059e09e4366836d00c200ac014806309c221d40c187190af205e4460811305ea20ec627885f0d761af444e8555114217940cf86e71092206415385a3052218c418e870689c3003c006800b111a214c1b6871909c20b3c366800f001a002c2ae8b731132200c42786e70e621cb4452885f0cd61aec42085cd113922361b6800f001a002c38c855d0af215f40bc816f1132224463488430d661ae435b885f108a223445e8c3498d300ac01482f90225305605a8c1498c731046318c6786da1c62631c00f001a002c2bc857d18c5310633e8c4098cb0cdc1894c6390661234448425584aa09da630c4d514c905260a4814714c922862c688a095730bd455c4c5f8d02022262ec1d106ca0b1262dc2130c5131663318bcc8b330c0c4048599093d315e393889898a70da41fd402d805200b46294c5582f605d418b4c5384ea07fa628c6730ce20222627c72d113131362c785910e69161e0cf858705292fe61d68a81052a1aac5fc4c4b8e2e15f42bd836b01113126390801c988f29b45d3477d8efa0a52549c48509ae02d454987fa94c31b645304c458c82189a5f2c41517ca1062621c3ad033e2c2a620c67b011130fe1b18718987b18cc00e4c3b816e30e61d783ab148d30de397801c986b134424287fb14ae223a619c67d0e2d228633a88a090ef1b5443b4c318daa12ec579caf30b6930be1e883d3146530b6243852b111d2fce24284d717e530ae24284d7016a1154251439f873e0fca614c8250b65309e26b8a4a984b0c54115831a80b309e42e5858d15a606fc40b8823148216cc15a82b102ce0162611c6ad0521308618686f91351307e3798c1d861a26a260dc91b0026004442c4c198a42149c0ad843f00d529160cc8a44982f164413e8808982b0c8c2998c1385261d942504c118af619fc38e4c0f82e203c2124c2b304920ad2606c0af04fe0a4a605c0490829302600980150079301e2438512980b09cc34b4c0389aa2ec2600c5dd12c508c61188276822b0b9408a4bff8946)))) (q (q (ReplayFast.packedGroup 6 0x19ec07d8adc8f770de461941c38d661ad450686b713b21ae44c281c313d2248c3dd8ae38cfa30623ddc6b305461acc38c8b350afa2b720e1c1c30d0f2b8c38c42a386da2b720e1c4d1090a09e42e5858d0aba2c044e38b0507a60f440e187b10f76200457387fb17620d34151894f0e2e2cb433e867b12d62b740cf816f05220c7417c838c8387157458089c709a212142e5858d125a22ac53680f90c42070c3fd8bb1129e21fc59685b312d60b2c0cf868715a5070e268892d11561ff440283030f7e2b9c1a687170cae19f433d8c9d15ba057c2bc81c313ee14ac5e94ae784f224b447788ab150a14bc1658ae6960b09e457a8769096a195c40088050e2e18843df834d0f2214bc573cae712d52c0626884850b960f3c1d6847917d621da57dc3e109892b9e596894e95c71c54130836d0cf62b7602f8013002a004442f4a5187e60b8620a841708860f1a079c2e101e6248e2bd8a5081e70b84079892306da0dac4204ad782ee1faa491c9230dae0db41b58c089247017c1bd83791216004c00a801111c22ea437582c285c303cc48d89e30dae0da44c740f381e61c64238871681e70b84079892295a301240ff4ac7809207f240ec25f11f903ce36b86b70d6a1acc35c87170e322b1c4f0898f139627a44bb80f304be2b4447e817905820bac176895d103a250247ec05f11f92b46319866513c903ce02f8ac70dae263c38c8717057e0b1c176817901e619f40084ac78e321c5c36b867d156920762e8881c956b017c2be8b4500260044604803f007a0b1a491c2e113c61c5c38c857d0cfa2102170c7170db21b544cb89230e320b845088673108203ee0bc80fa85c31b541708a938e5e27f2141c6a3050501663198058805b0b5c016455784f22a4a297c2cd0a5d154e2a980670aad22862468b8285071ab414145878bce2282016c5e70b0d0096012802c833b00940ce4ab1807230ba550c0371729189613d862495270b34549489f913e2e72069c6d101a514be36c8b04873b1be42974009873a0022476c47111d92a462e88be0951f19bc6444a7d8da23202529c6cb180528ce37b8b28926719d42e3492f85c63172448c257178d025e2338096831b063444849278152303a491c67b0e2e246e36a86d912360da44cb491f882a118420c484180be004c00880151081246e33a83691236247c0bd8714923f0dac374491b8db20b8448d89990db21cbc4c9491b8e2a17e423685bc85c31b5436c86cb121e0b84359891314291d163a286e885c30b8436586d9121e1b54509805f18960da43a482c1057e1c5c0bc81d90cfe2c82170c6cb0db2243c36a82e11426244e1b48aa68dd3017c008801500262252170c05f05921b2c36c890f0daa1a8435a86b70d660b8417586eb0dd20bb450689d9142a26144b5894f0096135c3f880b50f661f6c3f689c709460e9c20a891306f60ae453e85be9227017c38c871714fa16ec0bc82c6921f2674359899a9217017c54748fd80262c8247cc9d914462f2c4f448b38efe1fe2436c53d0f9902661a88b74811714f458f405f80be2b1c497407b86e60afa03cc65d174901de05a82cd0525017e48d8ab100be247c48d80770c0a2c0203bc91b15ba2c0202fc0991166022c47c8ad71266246c03c807700f62b1c4978a331202249c5688add0c26184449188fd12162b4c40f87ed00be133c2828501121e31fc489405f916628cc04588f910da0be402f492795ce249a519c6b9116502664598099193d24ae165819f174e09145864905842a18a2459c92b12362bec4958ab512350f36181881914650bce0e682be8487005c06340cd85e6140c0628b6081170334491808b0b92172c56e892681172b5c499891b019a248c5508a91125e1cb4495882103ce205c52088230b1a1cbc4938add15c6184c308890511fa242c36b82d1192e294c02285b50cae116c0f881ef079a090c0cb808b1165026656b89330c6602644934a91954229b442680cd1246246c359892b09e617345488aae95432b1c4978aa112361adc5584aff8cca2bc61b18716958f2b9c578892695432b9c4938ad712662a845634af195ae2bc2563c90f15ce249c06689230b1a2b5c499892f158e026456e85c90c222e442d04add95ae2b744994ac792362ac6396892a94672d6c24f48b38e2e0d3415b486d92361adc49586bd15f5034613c82b4819b0334493891b15fe2ac448d8ac7019b2b5c4998ad11256246c5508afa811722cc045886d01a203345194ae792361cc43978c9f12551ce6335873895af2b5c573892a8f2b0ad43ca81ee95af2b5c64fc6b3125d32762c685b2979713445e54ac9831606ca04bc3a307e102561e78ac880bf025c04a805f0236046405380c682071dfc081456f8bf21cf2069c0d30ade12e2595c2e31655326e216851e993304dc18c4b91875a242a56fc4851721026e09b85248133026c04c8ade80b31b5c02c477785961dda568c66b15a1325e04c8095036e06fc47e82f70c2607f264ac3cb0e79065613e81949927105c1cf8418992309d43494c6f869219225e2c84714821b6435482b501b2035415881670d4a213431080f90b660f3c1268c2f00ea065c3a88bc48f231a9434e879094b70b0c63782c086770854316433986720cec035461f8c3e08dc52d864e991f14240258412892b11340ad806a8927124c24a4c8d8296) (q (ReplayFast.packedGroup 6 0x22943498273070a22c4383468f83b61b6c0ba8011165e28143c6846308e21324398872d143a288c34788a50d221af42fd850c8d1f053c0a687070d1e0e3a09ec1db05822b0c0b9890b15762ea45978471027a01940a7814d029628141c9872d19ca288c383868f8d1e16f267fc17b08e2098467ec011002a214267dc5c719f311c40bd8261002533de07684cc99eb2c841614cf383b221422f7c6c70bde1afc678ca230e5a2812677c5c719db19e433b8b2090bb19b43378b208bdf17bc1bd885d02f21d22675c3eb07da004402045ef8bde2a32437c0150022004c4374c1198360044009802a9753076c59784cc8bdf1b242f789fd0e5a1afc50a469d889a01aa2f7c69d072a2ea42e383ed098617ba5d4c69d01da0af40ed8c1117511a7636586c913c60e5463145ef96420de438e439d88c20fba1cac67f0d022c82012c6c70d92285c0ea896d03b61b2c4f580eb11e624c4350869f0d3a0e541f584fb177e132426689db1392133c2ae817b0bde28144858abb08e223944fc85bd074e14ac24f87ef0fea1f4c5368c07073a1cc40908a1d0be2283c1e485a50862009229dcc35159a155c29e853f0a7606841964ce98b9a0b3c3734ce7890a1b443b44ce584a209da671c2e5158514561b68716868714cc28a434186860d040354ce18a42147c097842500d5337e116889099bb1b24366899699b7080431442118422004a19ac335066601aa66cc33f067a01aa66bc35d057d335633386690021258e66a89630bb2281a66ac5cd0bca2592669ca0d0bca25aa637ca010a5627d202fc05f18dd125602f84948017017c0054ba980be2ea2597c05f165d2aee02f8aba91eb017c47a4a4580be2912478c05f11e1004e02f80128023017c008401580be0052458c05f11610aae02f82aa8ec7017c3b148a580be22923e7c05f0f9d0abe02f82ae8ee7017c3b9404b80be012a026c05f00991fae02f87ea80d7017c035464980be1922668ccd1141a1acc5054cd18d761ad450f4ccf80be0d8c38b870706260c5438c825b08e21f1c28c8011027533362e681a114fe089414845c180be23f40088015002601042e0454580be15242a2806a999712342af887683931b2436681c88923017c00a8490961f017c2bb8579161d332638b881d058d331e4c981bf13f90ce602f8338998b017c324862897bb017c00a8bdc95af017c16185c315ae16fa5a5c14f16892afe55f872b0e5a27fa55fca010e5e28623e3c17b1695087655f824681130b2c0df86d70ba216340cf85a5102e20844118a4103ce071c64e85b505620ad404481eb05220a5422d8167043a051c03a87c685071aa414146ef8dde288c37889f88ddf1bbc37a89f69987286c3778a1c998327d437a8a20997f18b4313825b042d32f602f80130022005441c4cbb80be19944784cb984b2085a2edc1bf0bb616d2643c2f7190d32de23383a3085d32d607682c68e3b1a0438e4b4582e22d12659c26104b218a2658c17b195932be2f885be995b05cc2904cab825e0c62563c615158d32a616a896e8f9709d45b4479f8f3e1d5a0b2c5150a2205943e54ca58702260c65289850e5a25ea652c381130632944c0873112f5329665286411951329665289870702260c38b897b0e6219944c04ca9994a261c1b6836b120219c453b8ca788d2189a601c36d180532961c0898318bb1c9c4bd445388a61b9a617c177015511d631884750d210e0635c8381185e26043c789870d6631744c24bdf88be2f7a64fc0e100f90e0635c86b3130a25ec1c08c9e99470b9c65043818d720e04359898512f619943918986994305e40bd82c087031ae435989850702323e4c38c5d8e4625ea1c0c6b919421c5c62e89731946190c652805f0c2205ec35c86b70d6a0d8c1b5890108da118c5b488ed070209d400d86ed078e141c6474ca58d7205ec2bd8c02994705ec35c86270c5211a412c890098bb1ae46508717194625fc0bd897b18ba157435b89750d6a25f4271887112ee15cc2bd89791202096424386290c6220da651c5f91831328635c8c2f1301327e3978980992f13f404b4c89839e07ea640c1db0b7d31fe40488610e21317635c86b3130a1adc4ba853d12f530be35c86b3130a1cbc4bd4c1982f616fc2de8c0f88da242a30fc05f085a1094097813700d6187c03f4c0386d624025e3c3ad09a612142c68877178e1ff25f5c42b17c310b41f7470b875a134c36884850b1a0f3c2e78bc70ffa209443b870b0b612f1e40c83030b421bf424f4057875a0f3c2e78056974b12142698836973b25c4140896e80b326bc4d58957135a241c4c488c700b12e564d5819f12ad2e462628b29098d2e0e032855a96b726bc31989aa968b02a409c4b2980be1c6456b87148fef177c1d684e30fed2c8602f801117512c7e2c685b10ba2172c4b3416382c6273c29989ec960b2b9c293851f029e11142ad4ae788be10ec2414a858e66149c28f814f0892156a531c1d1057d193e02f82130c9d03ee3598a1501e603ec53186b314061ad4506858d0d72261435b89d90db60d341b4890f04f20db41b1836b13662b7422886710e2a15742bd857713d227dc24284d10a561be4358888110e21efc1e88ae7138d070e24284d10ed21ac41e983d10f7e2a1207dc6b3140628540798a1b038626741b486b3142a280c50d80f3038626743dd87170e32) (ReplayFast.packedGroup 6 0x217c65688510e3e214c3028ace995b2dbc28f842b0cca31ee00e872f1835181e2918cb3166631ec0bd88ed002a00441e0860b0c0e007465686bb15b932b60bd80110e56124263dc52319662ccc64d83c10c16181c6568b6f0d7622b25b7cb6f002122b6456885e878333e467f83c0915b31ec42945239666148c35e88ac9a031c7c24848ad9666148c4568a3f8d6e1172456ccb31666148c6588a3f002a004456e86b709221cb460d45238e66148c5c688ad11da147a456c733115a149267fc069197d33f60088469013533ee26684c50a02249a628c02518a22882080c1011446287c3928a1a99f310f41d083c0800300044394cf794461b3c50a4b95972a25c2679c571002a33c600888e099df102c221848090fb180443e4ced80220072672c4e313bd28d651a8a190e4e27fa66eca1d140a1cc451048ad802a004445683c6998f00946638a209913009450986cf144104060808c891441331e36889e6996b20445118a1b0e52280a655c6a30d9e274c4b28a07138225fc4fe802d129132263908a1896b32d644cf86d7142d2cce5998cb11966004a080c71f020131de25f83ee98a30094369899a978b0dd41bb8012977f1aec3644ba9918a1bdc4d94b8d84c2189a5acc6cf0da6265a27bc4f713b5148e0bd81730a452cce215862719f2147a57ec46918ed117656b8afc82a309ec22e40c7822e04640a880c69517009454589e6965f275424289e4964f331c4b04b25934a12144d14a8b804a1b5450947a38f462a2c4f54ad7964a2b5c50f4b258e3e1c9c5014afd99e2288256bc72314012aee50688ef125a28544b5899d130a022613c80889533288c4f4856514051b8637089e095171b3c59248118fb6287439189fe8fb71c843ed47ff940a276c26889ea8fb71cbc50247b193d6281404589da8f471b54592477d93ce15945004737940a2d6451046e18aca27ea36ec6dd0dbe24fc26e89ce8dbf134426b89448dbb277c4e584e712811b3636686d90dae278a366c98f0daa265a365c27905611b2655f8a1b143e1cc450146c7804a266c36c89e68d1f110c1e0464b80d6109447845ef8c52190c3b18339195516e60b880a901e90fe61e7848507f21e8441e434b80ce01a41a544f789ca281222dc1ad05de0a7a1ecc02505b60f62208c01319f90f5613a85fd03f90ede034848108ca117c31342638ee60d1c2a6817d06ba04d41c5838f05ca061a126c1bf109a188464e845b108e29043548bc5056a0ac412683d502ce1e8a012c0250d9a098a1d4c6670cd22c821aaca9d093e121c4ee42bb834e322215cc48d0abe136c25a4263964e1b1c4cf8c5119b9094e0d4829e823f047c5c6423d8e66104a0edc57d03b507be181849e83b715ec47e4025804a244c0ed87490049076e01286c90d96278c2bd857d0f7621020e4c6730e2d05fe0bf8a14831309a40fa417f8e5a27f2081c3eb008103b640e85c2819303bc1b382c6804b1b1c0128a1d0e622812012c6c7004a33c2022c35d06290096363810313b6009405686e10dbe17bc4c386c9142e1b2c4f586a30d42011429481590942031c06487f901da071c14a86bb141e067c4b682e915310116363810313b6009405686e10dbe1b742f789870d92285c36589eb0d4601144b6817f0e0e0c740ab829301921ec45df8a6d1392161c67241038d8e2814396810282ff1a8c34f86310c961ffc507413d83aa0b8c2fe80aa82071af451140af855e1c1a055cad716550096363802512da011636386c9142e1b2c4f581d5015603bc595836516420fb402285c681571b1c3648a1705c62a62022c0ef19d9009637086df0dba17bc36389870d92285c36589eb03ca009406580eb01de03b44a8804b015606dc15e82bb03b6076447e8b2f10a202bc50786c113b602d402283a508d61aec2de8a230be204063958a1c808b1a841d383b7094627243fc8045020502be34f819f015e20642d283a7166502be3bd879703de07ac0228263139202bc4ed80b5020205fc1c840af95fa13dc231841081571b1c36589eb004a03ac4a880ed0d92285c07780cb0dc21b7c36e88f30bde261c45786a10156287442e85c70b7e2f341e583ed07d617c44e48b2110a2283c022823d0312067c43a89db027a02bc12987970fc207bc1ff81c907521cda129c6a30d3e206415385a305221af437f8a22827b1a8c3be40ab8d8e1b2c4f5802501d625443648a1701de1b8436f85ef130e1a843958a230d7a276c05a86bb141e1f6c4e483e519dd009636386c9142e1b2c4f5802503b22c8c1b3836500260fb467d84cc804b1b1c055802512a21b842f789870d92285c36589eb0d461a8442883eb099a132409e82c703b62814398872d143a288c1298a8b0bf6276c2e280150aea27e429587cd033e3392129c6c7140a1cb451186db0d7a143209ec6cb0d8e27ac3648a1707d6254437086dd0bde261c36d869f06ce0d9467f80150b7a171c4728469036e0e9c206850d13920d540228a0f033e20440f740258d8e1b2450b8ce305ca26d416082c3004a33ca093c2530d2d02ae0f286c70d92285c36589eb0156049c172813d0585049e00b86c70d92285c36589eb024e32d40b9836519d633dc67f85c6824f1b1c36589eb0d92285c0f2813d05721a3c26684c717520f942dd85b9024e2aea672c6bb141d2aee36d8a050a1a1cc43968a1d1446))) (q (q (ReplayFast.packedGroup 6 0x4443784df109512a61638864879332cc5a743c799660caa1dcc09709990cae334864e84cf0054590832a84cb10ac3338626827301d43d38264820301a45c1409b84ce139463c402f827200bc1dc865b0272040404d84491a62151c46e4101827200bc1dc865b0201095600a81350a4d040609c809b089204042a385a9079217ec55c410182720954684810084ab04e42f88100827300bc1dc871904aa16a4399809b08920f1c01784a90a4e153400c85490272021456c82550b521ccc04d8449078e00bc2548527003215342a4813902d21dcc1dc8a2d14921a34115838e8a9309542d48733013612a46568772895309542d4802f15090f0e0128a130dae266a12ac02f07721c64017809b07861524254825500320e842938139010a2b62254c09b077234ea1e1c4a90c0a18445f8802f0a4e026c22483c30a8a0ee45168a491a22199c346822b002a05a41c7405b8b1a016a254c4a9077200bc38c4d3b8a8a32b428d8c249a73010401e84ca9a6f09cc524822b1a2934ce19a820f167a06c469944a98952026a699c273066a08ea698c5f30bfe0f22017c09b089234c41dc8d330aee15e438b802f1a6e0f1a017c6b5005d34de33e80149a6700bc04d84491a6234cc69ac6b3196934ce3028611079134c635b802e95fb0cd418b4ab9946a33720b7c2af071e2ae41c5402f805e006c04d85170772292457e8d11002a05bc6988cbf0456089c1c74d318af2083c3b9845c805f026c1dc82550a320c6c2d4820f0a8a00ba697cd25130934b62b88575002934a64fd872f141134964e389d912d62834501802d129d33f6189824f0715081e19a820700d5099e4db84ef139d026e04d83a10a39081e103826698f313a44de48d5890a21da231c46308e21a5a28ecbe318f2344400a409b8772095428e86b3013629cc28f8d290e3209541dc88d506662cf204dc51d0d66026a61bc98113fe27944ea8d21133230d44a5409b87720954696809b19fa1c5c42c885f0cca30da04dc51d013618143088d2491ab10f41e183c490a3238446a409b87720954696885101360f12428c5a90a3a1adc399451d84aa147442887070d9114761dc82550a3a2146187843d0669147659e87070a3a29cc429885f0e3e2bac428451d967a147404d885310be1cb442c451d8a3a0c52696c33b0a3a2b92187c30f0a4933f62bc813714be33f2695ca4101a119ce33987129a53147c290843d025e01aa693c135063534262fd8d0899df11b423885c68417082c0c8488b99de25aa306c60d1115348669089d49a1317f46844ad98c4e3444341430f861e18b2044c8c7120e26ac4ab89ad0112262246ec5f919690f1603f808100fa312212ac8dd0d6e23742d483c50bfe1844399802f04aa0f066888c7915b109561e082549a4b1adc1e243c18d66237212ac8dd0d6e095202cc05912e109561dc88dd07820f1c1e2806700d2184430b86b90e321c5c1a5857904aa0e2c1c782f9030d348e24284d116150f0646e83b90c161c642bc8577078133965c989b919ca272a67cccf913d1348650d853d13fd23762d488dc9a3f0c0c54e4aef942a27a450d8a0315de271a68ec8fd16420b1268dc0a9007934664d989a90a7a268a68bc77d14412f0e5e189da98f310ac63c426784ce08ea039c03d007e01ca5afc9e30ff62522183c9cf13be25ec3cc8944840b0c241028306829b05345af4cf993be14f44e543c199f20f0468880129a2b0e2c1c782f50f19344e140899a99731ba453c889491bb237465c8d1317c61af43994d1391ba1af468940a7814e00f2689ccb9078e1ccc03380690a4a04e400b8cbe9a23189c12d862c9a1f0b3c16d893891bb23743644d0d834a07d2624c01115ba004c62484109a1727a44ec89850f32253a683c2f5022d23766838cb90d7a0f1c39980670a3e14945f1862719aa2372683cd0708b908461088628976708343164133825604cc5d9806a9a132fc430d86630c4d341e33283b90e2d2ece5d9807c9a0b27a450a8877138d2e7658a8b9c9a0728044a684e713ad34061a8899a99ff26cc1a8899c99df067c4c24cb98a8e00ba389c26d0d2d102e00881388787181430883c28773102c1dc83a10c5a32cc51683110a4e05ec3894cb1932a0b3c4be4cad841e18b2254c54708b90ee61dc84a9077216a4017440b8b52102a63dc72d15b92dbe01588588a470064216852296db25b44c3886312a12cce4ec848513d128fe0428a3e88b70d0422d4acf88a62a72205c3b9159e05ec28b8b8d081628b4389c4710029102e1dc8acf0a2e2e340bd8b6f0a8a2db42a384490786102c3898cb50a8e05ec2bb8b3297f330dc56e47138c2211743898c0496df00bc00d88ed00292db61068b6d00252b3e1dc84a9159d2cce56e801118f52b3e399802f0032148a093c261024d28fe043837c8c0f280c26d89e88a47149c0a7817302710ee62d486070d7a28fc3038cb107722b3c6598cfd1666148c1da885110be2fe422e452397e2148a567c60719620ee45998c9b14e6147c03f808117e21af456e8a3f10a21c8400e86111a0128fe1b183b88c0f0ee439985238c5a0c4429243b98a461aec291860707722ccc6588cb3159e23b4008885f147e181c658852319662ccc1dc8acf11da0044389862919de306c10b82270d2e30da567ccb30a42147c5b781390856019465c86bd0c52) (ReplayFast.packedGroup 6 0xb5c55e4d6f8ec2205c5404d6d831600fa6b5cd650f1e184c3088d6b0b1a1c8c4b089bd139e26a438589df0d72359c6478d510a020c8c55e82d71289359e6b384c69ad735943028d698e4627ea6b3c4c5012e2d2a6b2c02f16df2dbc6b1c7150e3219ec6a94b6f8f1e1c5438c867d0cf60db40098011002a2dba429c71b0e9a214c15180130022005442c872d0921114e26a845318c135864d78d5f8e6226a26aec9e90e5a277a6adc99d0e5a264a6acc9b31aaf1cb44d44d558596260a2edcbd10bb52d2e28f8b4b0a4d1c1605b87049aa70dac1b68490975f2a2c5d789e69a9f264c4c6896f111e24e26a1c97d0b1a25fa69bc26106da32f44208015002621bc0088c090de6219c41f8281090a16343b04a978e32098454b411982da05dc08c4c3d8022004c61e883e9a2b0bbc0d3829e94932cbc68a899885470dac15148d984de0e22381ca4907e519ce4ec89e9184e2612205c3770a8a01f2108c6650c7e1c0c46c8629042230143398216829705a40a5840a97e31bcc5f8477785020c8c3bb4d338ec6099268ac281101133561b581c88967211c520884d0c42212401282d3037e0a042594cbb85b2222264cc013002a20fa60dc9bf140e274446a89e0975726b44d289a1164a21da5cfc9d31396016c4db4b8586f21c5a54bc37b15b929962b9817702e6149c15683b8946b0bd41c848dd86ea291403f48d98f1e15dc240470380ce1c0a28ec42d0a3921ee2b9871490a70db42bc871a8f4f0ddc5e280150022219a381c425197500be017870319b91df618e8337052609ec4da440f80920bd427f80c68237103c08d470581620672381c02f1469197e2c68a7f033a1682279c4f309da273a329c42b1641186e3b9826f071516a612b818f03c5118e1678998876f119431542638dee2e120e5c72113fd06260e5818883370cdc1af8d15062900be46e802f141e285c510845d0d7a276c0cd861513920eb413180ae861f1c1c1c981851149098e35f8987139209d435e89db140a139429487730e0a1c0c15483b712a2301417a864d0726049c0c186670821066e0178a2108ba1af44ed8a0509ca1afc4c386fb11ba283c50b858d11e622bc49886851912172430d896d07ea067c16c86e7109220641538ad30b4a18c41d783ab061e098c4da819b0329098e19b835d0e0e0c4c3b9822704c50c3e507896d033e285c2c68849103216941d5884d0c4223cc4578931133e236413c824d093108ee3218d4a805f00bc22e8705015d00be22e802f047602bc3b985170e0609cc231830e867b05ec5d5430f9a221e9c5d5849084771174057845d0ee60864644802f1426237450586bd0e06153429486bf194a08ec4d8827b0dee275c37d8265061e0cf430d89c50efa133404b83f10a4e350c69b433d9402275c2c68929114e1a142e4861512d2067c15689e7144a348c24283af0eba1d8453687ef15a6299431e80b7173d0c3e13987790752353c590423b805e237422e86bf0c8202bc132887b067a152c32f420d84b20c52017c02f0d7a1172017c02f08ba02be3208265015e1c1c2928be3061e34441a4840a815f190421280ae82df194c1a38706805f23743938c890b92083428b851908ba152c3b9854d0ca61afc4fd89fd12f600bc13982af08c616a46a8823b0c2a05bc240817b024e148a11dc58d183a273c4b0819f05b2126441288490dce28942ba8d110476306a2d4c3150f8e0d7c291c0151835083629488dd0e4e32642d4861b08ba152c3b982710d7e026c4fd89fd139e26f44bd82af075a0aa44a282f507160e4c0b6854b055e1dcc138865310a608342918cd510b116a664c88dd0e4e32242e4861508ba152c3b986530d7e25844fd89fd139e30744bd8d51005e09cc157858d033e0b6424c88490b521b9a24cc819054e126440445a9939e133c51284ed098e16a44a280e50ef22a5c01e4c998e4e3262154c3d9016a0aa44244c9991ba34cc30d845d0a961dcc3208cd904e2083c6a4820d19322162699c61508ba152c3b9864119b21afc1078d491a66326442c831902e62a5a3bec77d10e2279a19ec33d10f535361a683511a9a266a429c7730a9619046a9433d84e219046a4833d10a5354e6028265090135464d4827b12f5353e1048cc49a9b0abc171864c9a7f0d74253c3351a7d1226253849f016e1222429c20f193208344294a9784ca004c3348210847710b41d28a9711e108360d2820d0475352e212833a985f151461780109a9310b413283c704a9351e0978526863704dc2a28301063615d410980109a8b0cec59e84250669197e6a08d328b63197c1e985b09a872e340b984909a830d7c1b084908b5310b42d44bdd80222f7269fc315062604bc69e4c1d8dee30720dec1bd0cc2327269ec20f00d534ee01c80370b6921ee3b98ce0905f0ebc31c85a0905b0cdc383419585b218f4416882f0ebe02dc0ca887b052934c61ee80409a13038c01e42ad899a1024263409589be0f3c156809498f325d4167898c984b267467f8a5c97e30c8c13d8304848306f41204b8392ae0b4c4c44b4f938e26dc29e89bc95b315dc53b4a73938e0f3c4f448dd8d7611723d3ccb302f61242346c42d074a189c2378ad88b530f741d24545826e29cc61283150a4e15140ad843f0ab51526612854884170ccc5a0820a8a93002c18a4491802212422a3c013002a)) (q (ReplayFast.packedGroup 6 0x2f4402d404380861a1c02187150cae1d2410183b905920bc417b80591a5211d4397863313fa25ec1fc899288eb28444c0899912ce163436b88890ba22a0c56543f98eee25821dcc2031aee080c6948d7b00ae010c37684750a0e2a141dc881707f227f44ff85d5137911d61018d77040635ec02187490d722e74542838106460ee43d583f9132601dc4a243f98e5e1f3a1dcc6f300ae03cc1c086ed0e320dac1a687150e92107c0a8811d0a4e11ac69b830789fa099c0b981770772149a101c78f0085072e50181cb1409010e0218cb481ff141c0248a85160a1062021c7c90d72010c16482f705ce0be45ac8b0701fe280c4fd89a9140a25ec4b08993164e22241a8820316e903fe5ce80ff060e131c4938520860f13f46ba40ff973e341429e8d2480871f2435c80570dda133c32987a30ce6280c44b88db123227ec4e789a913fa281460f897b13be3544191858d090a098c3b0877b0ffa20943f787ab0e16150c2a0805b169e141c4a28307016a034c431829712c2064c0d0819d04ea07fc3ac80cf00861e2c0c080fe80b712142c6875d14da0eb42e7805b07f2168432b84748e1725ec613870b14b119ce3e486530ce62c1a329c0570dda13f4290851f1ade025c26680ef168a05341b286528ce71e8c02b86ed099e1f2435c86db070214843398d1919f209ec58885070f1a2574477892d19a22764511894f0b1a14fc2428ba9016a098c3b087fd0fde1eac47c8799019e067456687e505ae09d44b54b1199f22d3c1e7895d19a227645118a990b1a2ea4673495d8a7a2e7a339c3810dda1b6c4ae8b9f17aa26cc6688a2313d219cc13d8b1097ab0e044628723136a283c4f58bc312a209ec2c68bfd184d25761c084cf0db6141c5cf8bd512ba33425eac8c50e4626d45078bc3139209ec6bc418d831a18b24aec9e9153221c44e347c987021ae402b87c90d461e8c5ac8bd505ce1bb40ad84fd04ea32ac4ed8a0512ba283a3e4c3810d7214a436d80570f920b2417b82e705f21bac5838d65098a0f2c6be89fb139e25844a28ced132535f65ce8b9f1afa2ea43918cd112d6222c612858d0ba2360624c87b89afb283c4b68951133e33b62c685d119d935965ce8d251406273c6b289a88f931bb40ad8275160e35f425784fd0a0236041c086b904f634bc1918d8313f6273c3e48961128a16346b84d8384f634bc6ba872312da0b5c4a84d7d8a5235f46c0c9b513661c8c4d44d7d870209ec6be8a0313f6273c5028c1f13be2584191858d090a1c2c35889bd038e141c43189449afb1ae41c0827b099e2e7c6be8a23141e2f0c4b688c50646163435885d1038e1d1c2838b6c9afb1ae436d8ba90e4633444f48a990b1a1214438883d138e1fb428386729af316341d687e082b735e40ad8155072535e63b1855b088a1a6a6bacd2f173e35a46b5c723136935a63918ba5191e283c4b68bcf139135964ef894506461152692cb9d173e34146928b2512e22e543e6893a9a0b288c4f48cff1a0934966478723174a267c4b682cb15dd34165ce88ab11de24b45068a23133a25ac54c89850b1a2ea416581c2974b0c8c6474b9f94922762583cd6b14292a4e54c8d0494d32d5c4ec4a498e46276a02bcd650d66015a4aec9c912da00b44a8461b8ee615342a582eb055e09bc30d839306ce061a3f0cbfd093d1d1e4c389c912da2f0c621432f875a2c2a02bc0571a4a28445498a1480af359435a8056855b0b2c16b893884c32c8400880c680af015c35b8d6480f335a450740579aca1f8402b82ad04c1015e6ba8d810fc2349402b86871af2359430b80590d9a2e742e480790c660cbc38a86570c66163430b86cd0b921bcc3a3897712ba1ddc4c74747890a202441285b30e5e2c9a197c9a312ea256c3bb898c80f316344d786f314d2292202bcd250b92015c506807913b1015e3f08d791b021b343f08d751a4a172438a86571afa18cc19789a51346015c4d0432f8b9234946ba87e10e2a195c6be86330e320dac6c086cd173a1bcc197846b0a3e14a45cf8b0712ee26e419187470ba92c1e379858d090a2e9440a8b0712e52e7e3798975173e0c8c41287750e0136063a487e09aff004441f4d7d8b1a26bc4f28b2f1386260437986d500b609ec5e84d6f8a42147c04b8cfa8ce719cc4a74655889a1952676c19f016a1962588c58d175212145fe4aef93b627ac22a89508f9f1f3c38c8715110a0db41b5867b14cb004c67647e19a4a32d2130c7190e2a2994491826104cd0ab627e82ad1652131223cc3ad13910cbe3668c671a6e00540098011102e007442585d510cd088e6b789b480f3280c4f484d1090a1b542c68a1b125a23bc45589c7075a0f3c23c8b0115de0cbc2b185670fc21f7c40c88231502168402d822300f129264b3899914922c426bdc9cf0e5e27526bcc7190e2a0dac1b6867b1933004464c4d77935e1cbc4d44d6f8e4226ba692cd25142a1e3c6b5ca171acf1c8c4fe4d259aca1adc6b286050f1e349450786111392276c1d6858d144626d4309896d0b92281429e8d75130e09ec191819f005a2af46918951059627ac5ea899e9a4b359435b8d650c0a35ac506858d0d9e27646b28605141a18444e389b30f1e2ea430985c91aea26146b7827b090a34944f485011acd35be4c2888b04f635ba6bac6b91ac935ae6b286b71ad535ce401883c9ae3) (ReplayFast.packedGroup 6 0x4c09a831904760ce20b0c48502c12f2633482130bdd102e32a8013178a102a5dfc65518ea102c4374b378a360c5a58cc65518ea102c4204b0991fa2c845848c0895df252c58c8ad90f4e2ef256bc98116322b6448087a78af20ddc38c406196322b643d380610cbd297e01c8035006e30c251ec3110caa2b744cbc3770815237618888dd0816326432ac655026e297a205c13515ca102a46ec375178a0ddc00a8d7e8817020c2bc840b04ab10b412a46558cfa084c46e842d0c5d0c462bb8c75085619ec51e852702021954188862a8f4f0dd43d3487582021952382c705052121862158d471a6516be37986f71445072602b85af1306072442bc6bf08b907262d7805713061afc364887515b22c3c6a981c884a307fc0fd825103c51f3e6b589a88e2315dc2bc8c03186624022d7c057070108461408d730ff501e6318869280bb0de40e4405780f2284c02b805d0b1a282c1088a210d762b5a108ca0b0af22c3c35d86c90cfa09b431f8bc90421017603c8a25140226c413d89d713ce12145098a8b00ae15743e78a210dee098c41e876119ce1ff443087ed102e2f2c56b805d0e52286202ec6fb0196121406b83d30dee1a146688b8100ba16bc2e8871112d20d341a8885713351f3e2bb8b0f1aa630ca29fc6b513550ee617b8b36819f184c1dc407980ae033c35980790a7e2c1a03cc58d0f9e1acc35a807890a70bdc13a8b690b0605ec5a9407980f228323e7c58d0aee15e43e786b315c6004400a852300262fe23e7c5790aee33542a145578d321edc34945438022005400986b5107d033e02b80cf13fa14fc50b86b30e46285229fc5770af22b8c42040cf80ae14fc0678d348a7f03cc2bc85770a7e2b8c65e453f819e15dc2bc853f0a862b8c43745438a862b8c291454381f6121413d83230de614f43b088550e021ad45718aee8a7f2b8c32f40cf819e1e8c36a8ad90af2335443740cf8d66033c4d989a91ad615dc2bc8cd51979033e14386b30aba09ec06785430aae1f2c672885304f61f3c511853f138d1f3e242827b0de61da41e789c90e4626f23e5c2f90a0e22f22abc54305f21acc2ae85770af233540088b21002a148c437801315ba00ec26884850de6031c3b48507079e1e022a1c6b313b22d5c2bb857919aa197a067c6b30aba1f3c534855710a61ad436e827b0aba12143e588db123225145028a0313f602d437b826306461ac43b087fd038e1fbc5d8829717e6309c067854303391f2e24286b50dba09ec143855d132e24b44778a23129e283437b8ce704c61ac43b083cf0ffa071c3f789c711f2342c06b8611019e06745668ca305ae160c3e5896a932f121413d853d0de61d8439187ef12bb309c4a845578dba155c429c9eb13be20c639189e88aaf20c44a28a0313260c8c2ab483184f620c4455892d11de288c4a78cff133a1bdc16681c29063121413d86f310121c8c3fe87e592a21fec4cf47cf8aba15dc2bc8cd50a4621bc5de865f0f9e302417383691a391f3e2ab8c35064614a40578adc8cbf004400a865e8f03004400a80131095197e00988668c7b1acc4d9453f879e1bdc673448f97a6197a0d5c48f07a21da20a8c26f03561f2202cc521023a054202bc0431426015c2c68a0b177e163450586bb0b1a282c132845d0cca214a02bc043144a28044eb89b114262a2c02b80590d0a1ca45b78cdc80b3280413d89e7090a28645ea899712ba1aec3e78875102e1fbc3fe88611416288468b8b8100b2339c5e589c507a6035c02e85af0ba21c444b48d4d04ea0d4e23f878080bb1bec50c88eb1252229c3f2805c81af02dc29f84a080bb0d4c3ac805d0e2220c4330863d1462035c32f4bd5940209ec2428a1f08ba1bcc191853d0e9a1d843f087490fde21543d583a71336309c380894d0c622f5454381930b3e16ac5054bd585920b2c4b4827516ce12446a9818307212f4605b84a092bb098c4ae4bc78c6e068453f424d8ba2093204ac5d701292d3e0248b4e855313a41544ba98b9e2f1a567c025159d2e7e2ba8cf2837b1b3c0de4aa3804a2a8a1a1c48706852a5633a887b154e2a5438a857d1216171c37482590c5e32cc2208cb680531744014453b859a14ea0e1c6d90385093636b824c8b3b00942ce44b38bb212ca108c2650421025636c8094971f1b3c6124b5f826e30ba5a7c5031a0d2d160128c8a833709a40cd421d8ba20872229c02508a504e6048813896230d7c67e4acf89aa2b3a582c0151891188e36b8ce88c3f188c30f4ab58af62ad2577c015187916c636885b095971b5c56541bd8ba206f202dc4eb00b52a8e2748aa287b313d41ec43438de20d0a568c337199d21ae012886a91ab134c46a48dd8cfa23720a8c6f302a10ae601282b8955f17345574a8389b2332a52cc6d3171d1b9e01286e6913311b463b44958e122ea20b4c16919190e861d08898847308e424a499784f61d8437b895d9ac628820e0c7590eae28c40e0873490eb2b646a987188fcb08643b980ae8f9f1bdc3c78a208f930bd45684799816e14fc63041c18cba07042d942658c7e0992385c0a104091a1e2638c97099919ce5af89968ca72bbc4c345418d362d9c24040438d661ad40214475903a07f21fcc7b90a5d0ee617d86ec831b34440c642f18d72261202cc4d3090a1b542c6805884070a0419182cd1855016e16b887480b3))))) (q (q (q (ReplayFast.packedGroup 6 0x99c29343078cf231c2055c1d505d602aa0ebc00b0322075c2bc83770cb50b7e33585c083af064400582df0ae615dc0eb85ff06ea0d5c18343758036004c1f7868114f10c1e0c882df001615dc32a801511fa010449941d783220b7c2bb800b03ae0c1c1abc6550021075e0098bc50d02075a183c19105be15dc0058655002a0d5a16fc00b03220b7c18386750dd10c1e0c88a3b00150b7e1ba871c83c311142414191860e06440058d350bf215d4429817b026a020c651866315ca22720c8c00b060e34d42fc849503221f8c0094191801634d42fc8307092a0c042c184bf0dda0b9c35a83e503c20fac18886b908ea0b7c0c8431b97860c6a16fc44d05bd125623684710b7911d62c18ceb0601113612b825b0b7d102e4be89e1132a14bc4a343e993aa2cbc504894b12ce016c4e143c593b625744f543a98b761a521b9ca0309a227a2183cd35060e002c2fc886100160d84188c30112161fac2df43079a6a1acc2a2800b0bf20c1c33685bd07d20c42183c00b0bf20c1c33181d6860f1acc00585f9060d0d5e01f80410b850c1e2a283070cc61d8c44a812f0bd10cae4be827913290c6e4ed89c9130e25b44a8805b141d0c465228080860f15140218c5b002a004c02080ed81da32e20ebc5bf03ae063c69385c08273152c66c87730a9a192410781388603170c40e85bc84cf11ac23385bc84ab16fc23785c2847716343ec8b0281ff121462f4079846e06ca03bc63f078d018613c80768087010c09a854515ca01f2021c083010a0952005c061001615cc02185730d662e4407f887b0e320dd41b987eb00f20c1a07fc085132d01e6235853a8017018436d800b008615c42ba86b307021ae435a826709fa34d430880ff190e2c1c11d89b512da288c4cf8a0f00f2104211dcb5914d22c1c1808cd112d6174411d43018e4626a44c9896113f6148c03cc6690eee09b403c42678d6a1ae41c086b300c2002c02185750ae21b6c69a80ff16b207845838a6904ce1e244fd840b19a1099e58a8267136a28144b68a23133e0b2c6b44267962a08ec39189a9132625844de89fb174a0b2c5e7423b892a2c54668899d12d6222c2c682cb1b022e3a0f0c2f7190e09d430985010aae013423a40ff85ce0c3407f88fd19e9054e0cf849881ff09b41b2815281e3226c46f891d149d01ce020803d0999002e359807300c2002c27e8d350f9603c42b885750e82078411d88e081e3131c57d8357124e03fc2a4801706c203c207fcd39014e0c6c1af8b5e80171acc07f807300c21ad469a800b0ae215d43a081e10d72064411dc01306be0caa0c8c8510a0206420f0c5750ae20c6c1af80108323219c41d884b107e219442c88430e222112005c0611ade040413383010036085411d8861036a0fc40c88cfb03c2002c106430180c20c0421286430a763524020430180c20ea46b740ff80c20bdc59c806101fe15d42b886b305ee32d464382750c261d04280804d03fa07fc485831b1ad903fe18086b500c21acc17b807309fa185c57d88bd098e03fc493854906c20d7c582430180c21acc17b80731ade0f1435a806106020c4410a833b1a8a18a4215835f0d05109e1668acc878b09d4309815a8603018454280731ade21d434683c504cf0c6c09b836106be0c0413343a98ab604bc2938687085a00f2039c35d00c20b9c56180ef057e01cc2b88d1d103a193a039c35d00e60b9c15f84a700d21094670844d06763102039c06105ce2b0c077835d11a20afc3eb84c107520bcc47e8073084e0f9c293851f025e186c2ad844911090c3607582ed061a1f5a3a3c1d103f9083610683188e8310b4696866918511c4613c802c8d3727644a78d2f130a28344b589c70cbf1abc02d453b99f6149a260c2eb075214ec17583a9098113c627889b709ce24f2278c4e309e224fa30fc417082a110c24145ef85d62ce2260c5710aea130447e87408a7715c42ba8013173d0ea61b78a6286af131426383a3124e149a199c23503690c4643a85210a3e04d4215861f04cd0c3648582c2839300f401f82c282732cdc65640618db60724030813906c61acc5df415387220e2c0a98186827301844ef89eb0d6620c2031cbfd111d018635c83110d661a1435a86db0392018c1b1806119aa2b6438c8ad70f4e210456e855d16123264291853d10e230d43c087cb15dd018e3598a690db6072418886b50d0a1acc3d18063160e0ccc1c0848506ae0c3446d89fb140a280c4c98961164e163413c819f0ba20b2c404875d0f2e1ee44128a6d02710d5e24286db03920c4435a86b300c62c1c199838105fa13441d4853d08161634391853a86671acc13a861305ee214c0ad886119c2148403480650c8a0ccc09a83c70d360e4c47e8481158e061a09cc1bd152207ac15885b106ae04e229dc96d133e067c2e882cb04f21d1c3e687cb12a1102e3918a0e875313442428985141a22ac54c858d08161f2c4e38a93075a173c3fe8abb15be206413a86130cae01e42d040638db607241ae82e7057e0b04253806700d2190c6a5864b18820ea4309885300c50c4635c8310881724b44ce8339129d0c4635a86db03921acc69a83630e320c4432a8a3d0f4e237458c855d0e22102c00a85230cbe2c84584853d002221c461a803b0f022ef417c8507018d0ce613c848518be1ff4153853a847708545e485ef0cce) (q (ReplayFast.packedGroup 6 0x1942ac42358212251a0f1ca230ac227da0d4c9cf0ae6038424f41a7851e1cf20c4c9df090a273a0bbc56b17d104365e1813300e7043403989ca82af271c1d68a0c821b01cc598410591660412084c0d50db213746364107950627e2072c16313ee280c29589d881c313c44de84eb1289030616782790bc62d12055c601015502f628784cf0a0e14144e189d5075a14ac1aa408582f20332041c9d718de01cc250403f80920bd4198827507aa1f2447e8183007e08d41c9403f809200f413a82f507aa1f240e7803f030601ac2bb839302ee055c089403f80ce01a423f81b3077a0aac1d48412807b0bd4024803d0182020c301833105760384035808504ea0f543e480e511fa060c08980bd007e0f7c6b640e588fe0574336844b0d29021602480830c060bd41988085017a1a0c00883e3167d021635f80c101c201ac04182f50092180c15d80850a0e041c07283df1159041e1d988ac81cb1afc04182f50092180c15d80850a0e22b404280490106180c28186c3047a1302070c0830c060422041c6bf0105029e1b6838c81070214283803d0106102420386c904ea1174546826b0189020e04280e1021e030404180a7010e141c382810d018a1f2414d82dc81c3030404180a7010e02142818507007a0bd402486c304a61c14086806908f607f406287c90826338c0c58686818300f417a80c1030a2d0a041c03d00920bd40c18113010602142838705021a1f24062829b06ce0dda062c2f5009209240fe40a7810a141c17a8049014e02f4008825304d21c140fe881d0d9211fc34a844b0825029e04285070e0a012417a80e5010a141c364803f85ea0124253806b05ea012413a847f158e104c1d9803e810b00f417a8049022e029c29780bd03061afc070810701ca06240d38085034e041c01e852f0306012417a8117018a180c23a8331002a0b82042c0851926105430f8443094e01aa0d3c6bf010a00f4297804905ea045c05e80a701c2041c0c180e5031201041ef83a3002a24bc1348c9304a207f40d4881d04ae01ac223862a8313132c1ee8d38821306a413787c8820f2cb435f803d00920bd408b80bd0e0a1b2417a804904ea11f40fe87c9082e062c1ed803e81c31afc02480e1010a2cea070c03d0a5e060c02482f5022e02f406680e51a6200f4297818301c103960d381890025038626480cd8afe04cc2c140a785ea03040c28b60810b185c382402f826600ba01ec03d0c2e185435f86c880e7121c24289dc807b03840848049007a021407481830d860334039801b14a101ce01e810905ea060c5b0804901c2039c14e8250807b038408482f50092029c5b086e90d7201cc59083e116760f6c237803d002e038c35f81e303fa0e0c38d845c80e7042437480e105ea012413487c903fa069c0e8868d01ca0f742618072814f038408482f50092031405e80c1020e0d0405382bd082a0f6c1ee8b2101ea09a43a343418036069c36185f5002600f41f082e0857b029c1d9834100d609bc15e40e182120bd402486030662038459083e30dd2105c05e84651582228c07a40e18c060bd402482bb021203840bb818300fa2d841ef80c1082e1054221834111b201aa198c1d304d207f214fc47f0d9105761f1847b0825043613a86c882130e2417a81090a0613fc0868331053e06a468a813307260e34134836306da0da459085b90d7e154c0ae806b08f623b433d8421165211ca198c38905ea043428383450e0a1b2413a874b158e0cc41b6890a8e0b185436443898a0e215a15ec70503fa0e2415e81e28e0b021c041826903fa242c1c446e985ea01245b08417082a061422182538682094c035468d83c6021c041868c807b00f407a81a7039a07ea343c7330d0d1a361f9801901e91a1e2258cbe8d0703840c18b428147028c0a38a468d03121c4fc467d85ee1bb232ec6b3144519162468a4a8bef05241494479978613844f544758bee0c021cfc9db08f2283a1abc64511921a4a12cc01514c904ce099835700162a9c33a871504b20e7a1abcae306ae1b2423a878e86af2dbc58783570c8202bc33285170c4d15e624282cf0c462124423881906060a9c06f8ccd0f322e042b184e1149d15de0c18a3488eb15dc2bc84748c37186c4f2465b9092188a1abc5790aee0d5c60844bb900612ea279c4f3127e13944a2465586060a9c382849e8c871974321464f831e0772124c7c90316078a03ac75b0eae1cec03a80d90491158e1e985628c87071464e424b807200d463e88d280eb01d439a80d90495158e2b18be88a8b17ac50c8545141117ae2f58c0112d115ce4e78a3713f5159e4d184e5135113862b384e0847b2b9c11e430791fa24ca06ec03501b90976300830684b304cc005867d0af215dc2b9825d04b20c44499862f0bfe2f82241c4831382178c50345e9850217a230dc6d9133117a636c87688b8327ec3968a0c8ab7140c605454991fe2ee447d45458bca259a29dcd0f195224da297c2f516e10fae1f589ac89830f7c1d244bf8596266a099c4bf0f1e1af435b86c88257326c28f8521084a04ac3b18132897f1adc2bb85790d7a2b8c23a41ab8b2606aa253c271035207fa241c5cd0bae26fa23acb0f080731ec291435b86b6100a1f5c97f064628521cfc5770af21ba21bbc18315ed0dd61cf861e86af15dc2bc801485bf17e416f4267892a) (ReplayFast.packedGroup 6 0x1afc48082d90dce211c5208025164223f40a9801f037e1b2a0a9c0c7092200345ee85d904c2004400a80130146217c35f890105b21b9c4248025164223f41a681a302a5007e00f8864834709e42544197818e12440068bdd0bb2098400880150026028c42f86bf12020b643738849001e104401286f704f6054e35e86bb10ce20fc2c681528147003c16e8410806318fc314402b8d5a09f413f873b15421d9c33085b2803f0d74163400f801a2f7406384910bb2098400a8013002204cc48b801f0dce212400784870055007e0068bdd018e12445908015002623f40088220801f00540098011018e12440d1883f0b1a00940998917047e2b743788809001e240440c800d17ba2a443ba83030bb209843e8801f00621b14433853318ae20bc24f83ab0482065c2cf80a30e010906099891704c200540098011034620fc06384910e56096440c800d17ba17642c6882f0606315c54888070fa2007c01885a30c6219943138629083610bc1a18069028a085c3ad8283161108fe40c8015002600440d1883f0b1a031c2488133122e00345ee85d9004a09843e8801f00621af435f886712020b6400786e7033e1264426824715021be431083ab10722c240dcc24d0f2102564238a41004a06fc169884d0c4217642d986ad056a0ac40b385930b6e06e406f80f9012a035406c8ab10e6a08fc120422185920b4c0e488648347031c24886bb0805043e2c68a2e801b031c2488523001a1c9c208403b884a191c2a580af0781003629180c70922004c00a8011007623f40998917001a172416f825904ea07f40fc82c905de0bd40c98901177a003c00e802b8682219a00ec52b090e1f32006cb2111fa003460480c70922098400e86e7059e0dda00ec8fd002600540088041057a00741628781108e037c4248303164223f40068c090266245c29180c70922004c00a8011008200ac1c48bbc80572c8447e800d181204cc48b8523018e124400a8013002200ec01e852f05ea044c48084ff0a0602b4167886f10ce14ac229401d858a1e0442380df109a188442482a7164223f40068c090266245c29181e5018e12440128261002a004c00887d10076007c01883a9177a00f417a8901001e0b3c00e80ad021e0a5414988e10326088443780cd03ea0ae46368aab07060f4406c887f0e36068c52a401d802a004c00882c50f0200f4480800f109a188459088fd001a302429180c70922009413087d1003e00c41a2883f169e00ac20788670c2a21bc2bc864300390ea642380df10920c0c6048133122e148c063849100260054008804116420e26322886f1536219c616837792021afc2014345908e037c4248303164223f40068c090266245c29180c70922004c00a80110082183c0158bbd030e1914033886f08b6240454d8c2d10cd00ae2d68b2111fa003429180c7092200540098011018a09d401542c5908e037c42482a7060604cc48b8523018e12441308013002a00440208b21150621bc1a28bbd09f6219c2958487093e0eb464c873104b209d430482c4868b211c06f8133122e148c541886f07ea031c00a8013002203dc1a2850d11c10d16063849106831af420142e187b202d445442df818e124400980150022010447e85c90ba6170c42042dd818e1c7c24842c5802a004c008803b11fa07f40fc82c905de0b8c17a8193120230245de827915990af64998840818f004c00a8011018e0074291872f111907261b482c4818f072460482610026005400880410076031c09982df122e210436b82bd0d72240413c82dd10de1adc359886715ba121c29986f105c21e046bc854285c31adc27e82e085bb031c35c89010266245c0e48c090026005400882dd0f021adc3e5852310ce2ef4295855f18690b7625780c70266245c00a801300220fd435b85230d6a157c16e883e857b23f400a8013002200ec0768bdd0392302406382df108206fc36b8133122e172430886050f0220fc15e886f079e2b1441488031506148a15ec0c705be210400a80130022181441f858d0c221e040e48c090dae04cc48b82610d660af456e88670de2121c29983ad0fc2003c35c8900818f23f400a8013002200ec07680c7070103b63098a88818f104407686b70322245c1a080c710de15ac2a182dd90de1e0400980150022219c02085230a5621c416e40c786821e04009801500221adc43380ed0322245c2438bdd050e00ec59086b5107e016c5de82f90a02031a1a0c0ed08221adc0c88917002600540088867039230243e585230b022ef4295874f10de13f469c42dd8ade2102076c1c91812104400a8011002620e41a88bdd05961b4c02086b50d6620fc56e819f150e1eac5208b75037e21042fc80ec83930054009801105ce072215ec4f911c1098615e86b7057a133c0098015002200ec43382dd10de135c5de83410d7209821a0c0130022005415e886705ba21bc26b82f917790bfe24d829485c31ad417042dd899e00540098cf0857b124400980150022010459082bd0f02151c27484f510ce13ec5de42bd8922004c00a801100822c8429188c109ca2a6c43342bb80ca083c66242ab93b614f4511429d82ae2fbc4fb429b898605e4180428f89fa0f942ff84c5092a0c040bc84c884d70bfc5e680e910b9094e099899115c227ca128c915026624c2124c5650abe267c0998990847b))) (q (q (ReplayFast.packedGroup 6 0x110e55a84428aa709fc05882948a8f1a9c35586af0931150e4d986b31abe26c225dc58d0975041608284a080eb1b6403a41c19a760702276c4d50af100ae351802a84231b6410844bb8daa12ea01dc1330075020e512808285c313b417041ab8daa06aa28ec6b50d9102f633a80bc82ef1b440bb44f189a2158a270c6d909c10e262e58bc6827f198c478413b8b960e22096c133170d01f6096807c826304c403e40bf817e01f209bc13700f9027604e807c8033006409d4017802e04fa261c017027503d600b80f4896b15b406d8a5288b727dc501855f13d10fb639789f2860f028c4a540e189e203844e742f395c60a14491857d018d0aae6bd89d8850b2b8c38a87190cf60db4063422785562812110c53d111d05a62158306827316bc46289b281530d74632817d066e2c441c5838d029a0894113806b15860bcc054807d02d2191c09c851c817b08b411040a38d6602f435b800b13e6275450d8533050a121c05189c314220fb44cc86d713fe138c35a8381141209e46bc43ed872a32d2142ca1b0de2330c09989f28147028c4f980bd02a71adc00540e3837e0b2c2e88bf481470a144cc815304f20be4071850707ea02f450880f701461ad437682cb141217242c6819f0d661adc50d89d50de2121c18686b10dfe2b6a142c285072b0be41b482bf0e321c5c58d847110390e0e362800a82a71ae44c040bd850a02f40a9430d84f2067c5e040bd92262664186861b026627cc37886fb13ca123417c86b70d6a27544ff8d291a42134405e86b90dda26042e485ff0c0209e44e1838312ce0eb43fa87f90596067c3f08a6d038e308c37f85a6817b1adc4ea830d13ca27fc268813313e6157c37d8d210d6a34a4489861b0de2123405e87ef01be1f4c25a85110796106c33a8ae3126618bc2de818f10f90c4628385ff0dd90c3654a82858d66204450d41538d66286a081c2ed0a022e6423b815311a2040a0a9c50108ee0fb45cc817b0619040e08184c31645039e0bd831081c7038c22d8a1c81c7038c50886d50a862792071c0e3004a28642ff80ab02a6186a071c025143217fc09989f312ce1acc35a86b70702054c50d8a0913aa279430d85331236038c4a587f10eca309a071c5ff05da0b0407180e7072a0a122a1c02514320a3c50886d70812266222dc02514321b3c3688a11051e2792124c2fb0c021bb203cc079036601a42a04191932609244c7415388b6228a0a5c00b0c020bec099819104ea056c429851f0a422a3c3b8814b002205cc0a9445980162a3c055827505ee321c30084fd0b8a056c02680110aae03b42ba85bb19f614820b6c393071605b422c42bd92f627ec4de82bd1325148e4b0805b13f514164d1893b1342255c02d89aa8a071c8c4b044fb84e608ac19e44f9929e27644e3898512d6016c50644f5929e280c44789d8873b0e744ed44f3934e268c49d8c2d12e1132e13d883c89770f3c5798876895324fc243894282df01a4032855502dd129e1c38183078a1a5a247c2730a8111d65368a8088e70044066874c88df26b44d08837134511ae4da827b130d119634089da88b713f42ff83e517ce0a6e238829a88971c641b68010888f109c4b0872d0d7e25aa213c2c912a62dec16d893512c2109c393873101d625b44b381c90e9233540ed44438e922c6c220c4030e2d109e4b087270e6225b44b3874906d2318c3388415810a0b02207c17d1335102649187bb1626004206ac0d505a21fec3de8a58880b1014347440388e203321f0c4bb10790f5616f8a16878b199c3348010878327b439189f8877b18a4235862c876719dc5b243a98c5218bc220842e87470b8c561436f86de30521cec52b13f10e2636b86428707270c54f8a0883c30784649437b90320c0c247437792f6277c4a28c2714ae317a1b5c57d00210d1613c8062868709e42134341842a0c62196c593172d003e1b6836b001d0a6e264829b09890c4e2798d028603125418042218cea08844994307810e19dc635408186c20c4a03fc361002101f603e808100fe0042177c39f0f610b7e22e8cdd05bb198c2fe86411921091605a84eb033e0b2c13c8acd048a161a162c2f90a021bb215ec2cb15790ae628080eb09922e6c2634203892e1bec50282ab04f60c8c37988f3115e27ac08687ff0f621fbc3fc87f301be1f4c0e3885b0e02117465a82030f46002c50b87e113f22ddc2c98aab0b2a14446038bd90e7610d43ee420393d609ec1918287050625445b682030156267a141c5f90c621f2c331873d0c4e1a441d1839c84ef04344f583c514ae1f92130c66f0cda004212cc56b13ed09063368ae915fe11a46778cdf14f508fe4f785e112bd089611382768443224431741a38afa15ec00741978daa320a068c035006e0344461415385ea1ed2051c9c312962cb44b3404191ee23ec4948b2d121100561bd801080272cec30f40118146104400980150022010400783071081028e06384910e4a096400788410026005400880410cc632e200fc2950522051c112832c801f003c208800d17ba031c24885d9004a098400a80130022028c42f86bf12020b64373884d108e1884520801f0d4a1aa40a98c0915961c3c52e41538022004c00a800f0822007c37a88330146217c0cb88390b5a00ec69f401f8026005400880a310be065c41c80c7092200345ee85d904c2) (ReplayFast.packedGroup 6 0x115c48a848712321cbc110859311ee1f2c4848a9f0761115e2878251086f1c8c48c43d78a7a24621d8c6b512390e6e09988d687330e645da4009873614445f484330012115c1d887d507ad10d63a88753156e1d6421a843702ca1292101c1331a6a04cc2dc899f005a13cc29486b30c26288c35b89db0d72075c33e8987136a11642838501073e080a22cc133130e1acc51181d7136a0c8c235802d12a20b3422c86528b731adc099802d0b6702ac00544f38d6a1aec26ec13308b90e760998cb484cb00b44b682d9144101de09a8a708087099403b801106c21f1c021431b97c6033428f427f8cd218a4104864a82731bbc0eb813884fb164c4ff40b386ee273a016c6b50d6e283c18d8a170b1a25b42e886b9130e067c0168a05126222bc47989db001627e41ce84650d66288c65a87cb12a20b5c43684e7185a09fc13e8b0b0fea1fe41d783ab14da071c39d8a9101661d6a18dc02d051e00b418d87cb1a690c6e4f5896d141e1ae44c3819f140a254416b84dd0d661adc51189db021a21b411086a308d609e43f781d7133e037c4fc82e7020f13cc561402d8702041c01682870d6e0c6a083c02d0d6e25b469a89eb1392281435986b51446283c3d6839f05de1fbc3fa80df14da041c35c8283174e261a083ca170016041a016c02d0d6e276a016c6b5092e1acc1138a23140a2724271802d12da283c3d6839f10221ae416289870bf2067c50b800b0b1a1194585402d8d6e276c50289c912a225b435a8a0f0702197c01645af933e2d642d7431b8d6a0c6a261c6310e0105ce0b984c28b5f09e43b0459f97d2347c3fe45958e2e306438a43d58b2e1b6c57685cd07a9001e05d80070e15164e4f98307185a26022c1c2cb070116062c683ad14de132a168c55d05090ab6156893705a225ba2bfc471010915ee05f811686d715ec1b54559804a123426f88788a87335458b8c4f018d119e23684670a3d132605a810488870b9c561430189921314074830086cb1114240434586ca0d9c0084019803205c426140199a3605c400c40898c0600ba02ec1d313620d142a180891342110c35d89ab075a074c4d885e30d7e25c4274813300ba269c16784870dce2124181849f0a5626a22a1c9a303a626c435e8d588a0b199438b87150c4e11a400742238cc61e6c1ab8890837317f46484089844617241fa81d31362220c48388c708861bec35f86bb0d7a25c44d589a30a8626b44d4805d1ac2159c39382a10a0a188c30a89b5011221344ab8559075618840dc454388861bec11185fb0a8626ba2acc6bd1346074c11185ad005e269c24386bb1356163435f8971136200942bf805d134a09e426a88090cb5110e0e98d591361088e0e989b11ab216044d28443136a04cc4d3848d044626b40e989b1004a220c48388c70df61afc35d86bd00ba25c44d589a30a0a09e42c685cd09aa1b9c424881906060a9c4048ccd0ab226a4398852b17022e841bd4581844626b40e989b10afe0d161a289b48aff074c4d88d610a7f2c5c66a81a3801e068c38c429b91460f9414d8a388a0b0a840e989b1059e0b545c18971007a24ea237cc61093e2f4c61d4223844626d4221c1d313620d1639389a88447074c4d88d61189619ac28a874483b70b9c37641d383a626bc2a18d7703a7074c11185f90d6e268c1a286b9190e25c437686b512ae2e5417c82e7135624ec4c48343048a1ecc4d087ed051e309c4d241d38d6e268c1a28883120e074c28384fd135224ec4d28b250d7225c444787ef14821ad44d5805d067209e41668a610aba15941a687191369074e26786b71342074c28089a5164a14fc4d486b30ada26cc11185f90d6e268c1a283ad0d7225c402e82790db21c8c3f089b517120fec60c8a7483a7013435989b304461adc4d189a90a121ae44b88723136a04cc4d3848703a61ad428241d381da074c0ed8a74868b0d1435b89a2868b125c3598d1884471ad435b805d0446002c1a289b516f226b44d3893b136a268c2c082a10d9e121c4d5858d0d6626cc29986b912e22e742218761099e1eac6438b950685110e4b88b9d016a1d843f784a08447002c1a289a3044626b21a2c9a30016269c24389ad1356163422180f301f614cc1a2893b13521cbc3e589ae868b1acc2b6838113520d1402e44438016269c4d184430afe03ec4d1848713562d6c299846e8aff164c4d044439342268c4d585930016269c4d186b3136614cc2b689a1075a121c4d68837093e18c43f780df0fa61e3c332855d0e2e14445d5841b171a110a111c9a7090e26ac2c689b50b0626842e783ad0afe269428086b31366088c2998c870d722e54585859389c626a22c1c7cb0b03088c31e457f8ad621c4299863c8afb06642a38c168adb26cc09c81331199156635480b70bed110e2bd857d197910e621c849e80bb110c2ac89b1135226242b6805d0af31d241b487171946100a02ec369166a017416086eb098e15f4664405d81de32f402e872f135d15b63e784428ac71adc17681030a0203ac3eb800b09922e64236817b0b0115666ab844289e7032c6364443935226244d986bd0d761acc35f89a3135626c44b884e50a8626bc2ac89570bca0b64373884906061c9c4da813300ba0da43a4844309e515664d78559136a003602e8c6305c60da43a48671058205e40064559936626a435987271361)) (q (ReplayFast.packedGroup 6 0x24c1d685e306b61b9a07cc91901f21cc449240f9923200c447d827501f223fc16d82cf11ee240c39389310e920da466a87170aee0dac20140f992321afc396892c812309bc0e68d0c806304144948031011f1c9c48c4031827a24b40828929050604f449689310d7a243412889190a56041449484e500da01bc029807100a20154018889f0bb20244046808f01261b9c426884f01f2204c0f8858b037e15743a48902827b041422b4107811a023c48684870a56139c2644105818e13cc036806f00a601c402880550062227c0f2808d011e1ad41c086b90d6e03c4486800b033e174448a84870a66041c48487cb11ee0b5c05a8549020a1e5c26782a7117a0d0c1738902820f01b4037805300e2014402a8031113e16342e88c4309c62462063c6b31259020635d892c80871794373403184fa00c449686b908ad00c613e892d09e6020413e81070cc600c409e80c7123a18fc2d586c1195e1cf42268627145a063c21e8405196e1a540218273042d062e0a68018827b00c411581070f362244185813d07f624c209ec27d086e24b2018c05300aa01b4037807100a200c407880c791fe09f449680c7036e04f41d88796827b067c048808d03d207b416c82d70bce24a447b87cb1211031e083879a810323fc0f2807100de01b402a805100a606bc18380f1036206d4199818b046e02041778924810309f449681070122024c31985e10e5624a42df82550cae19e434580c7106a04f40408906860f07940d7830700622492183c27d125a1cac35a892885df198c314427d84fa2494359814b12510a0e16c86bf11fd09f608382278cc6190431486270d261a441ab824f08be10ec00882af00d61c1c0a78a710445041e038806f00da015402880530b92041c0788227125209f435f86bd11fe243416c8bb901f22134551814b121217ec492427d925a014c02a806d00de01c4028810701e2115c113c5c90122023404983810bf217fc35986b7033e2494484892d121a18cc1d68ba7103e208440c87a103ce20d41fe81ed0d160f2c2c4414b8e622462083c5f1124a17cc49486bb0e5624b2016c02d143a2814397865c805b041c643802c820f1adc0a586b3044e04e4511850712a213f408689db099e281435a8a0f0d72261c11087ef0fda041c65a8987005a02ac4cf827708b22dda083c0df005a0bdc08689eb142e1e8c005858d099627e42d781071369052e35a827d0a0227ac01682f71392276c5078d350d6609d40a58a230272089c5bb82ef10e21fcc50b885b050601e438081110f2509f6359804d0d6a00b465a807985ee09d430980ed0d7207fc0c580788407117c1d04201800e04f437d845c8063198c018415b859e264a08fc58d13c1001e09e87c30de60c8c13d8abf000e199408f8628800f056c09e800713f618fc55f415b8eea0c8c379813d0266066429687010c621cb40ad8abe800f04cc09e8007033327d439689ec800f09f43ba86f30646001c396852d0e0218c40adc6650e2e1f0c332813d1aa62c5c0ad411f84022b5418240078df604f415388190646280408f800703422c3416786e51ab629fc1b48aa702fd001e44b877506461bcc08f87010a6e14e41d8875b0eda1d7c3d287570a6604f4500802511b61bec13e87c3054e09ec3328c631ab60b3c54382930332001c2498c0d0405047e37d813d04fa0a9c5008cbb12c209d4012889711b60ec43e186f3064609ec318863b0c7219946318c910d2e356c30a85fd17be0b3c4fe862b150e0cb41008199023e0c2213ec13d157d09761f689ec84073134404415b84ba1c5209ec6b7025704ac35a815b0eea1bcc191813d0406283c01689f913b614cc3808633190e2872101c13d02561ad43e182a70eea0c0c37983230df60a1c07287010c62080c13e86650e2e0d3466d8bf084fb34a4319827c840735ec4e88665190e318c4ad898d0596222209ec12b0d6a056c3ba83030de60c8c37d813d01ca1c0431882031af61e3c33282f3055b145465380cc84070c0c0ad86b5025604f4179827b06460ec40ad86b5060604ac09e86fb01ca1dd437987010c62080c26787c3050e0d542b9872f0b261e3c332825d8e2e0d340bd8bf1019a0804234862a8407133c18182870a0e13f408684a1104e02d4397894b116e251c33286110caa318c64881a8827b133c4fc89db08ca14cc502888f093e2544283839e8257056c1538323026600b40a986010d6e19f44ed8811026600b412e8601040604f4331873d133e119c030841112a22f8c0958507085a2262073c49501cd06a614382ad12aa0b3449a415b8d6e16e4384881104f60c8c15381a900162d5439083070df61c8c1eb8961190e0bdc13a86630e7a056c349869908ce101c3db43d78b2e0a9c1818819064609ec444819f10c60b244a286ed0f96133c4de8573176e179c37e85a6860f17e4300830710c6259a102c6b5128d06a61eb87090eea0c0c37983230df603941e087010e462d5c40888db112e121c2fc859b0b2e081436986d10e7a264c4ef83e5057206a21ebc3d70b731c8c2cdc6b513f50f5e1eb8d66840b18e431d83b10f860a9c379832304f6098c60b858f0b36047c10283210f3d0f5e38486f304f61b3c2c688090782121c5ab43b1876224341eb86b7125113ce49284a58e5e24621d8c3b108af24a41ebc72d12310ec61eb8303050e) (ReplayFast.packedGroup 6 0x163407440af8126235c24686d5006e00d401c80af11d6037425e88010c422b14074c6b511bd03762af88da815f024c46b848d015e233c26a8a5f0b1a037446f40e38d7623ba06ec8db0d76031e39688ee815f236c39686bd11dd024e09988f3012602a647580998e4e236a049c5ad02a50206479807191b61acc39188ee805f1b5401b80390b9200bc475809311be2b14414880300e2239c3088081119501c646d8039006e172436a809311be2b14414880300e222fc01788eb0b5a00d404c84bd0abe0e0c46b4099891a235c099872911e5024e01788eb0b921b5401b80390c0a182c47388cb11b6136404987df1046037c2da86ab17ad02060408bda80e300bc47585c90daa00dc01c88df158a209441488190f4201c447380770c2e236c049c8cb09b22e2a040c4af09a6092a03bc07111ce237c45d8ad30c661acc477407191be16342e486110c26232c45d819f15022f6a017c02f09b6236a01dc6c1119d00be03888bf0b5a1b6c01788d7091a172436a8037006600d401c8bd7186200ec400858d05b217b431088df117616dc304860f11ce232c344840080e301c426a86c5119d01c62d686db005e235c24685c9006e00d401c8c310b1a015e36188de80771b9c5528bd68043233437c89f6802f085410781310252108c03540058c821acc35e86bf13ae260c0498071142602042c680050e0e14142948a21191200840338069007610fc224806f1982189c3168d111402121c32b8667078a158400b82151a820c5408e8131180e0e941ee880b0796279c51281f7032d005e4d8821704f6005c63f80a91a01008632086b30d7e260c04980710102001438386bd0132189c31683c5015e1dcc010807709f6015c5a58782815f190435986bf1306024c0388081000a026431383c50cae284c2828c8914421c1c2c686bd13ae01bc660816f090e14a40358a01029e1584054899b04f231fc1a68351062a26c2054c17d163626c44a6827b00c5026603886b31426190435f89830126020400285051912288438385290b1a1af44eb841b013201bc6608487015201ac500814f0ac21444405880d102a132c13c840f136102a635e816e8133190435986bf1306024c0388081000a1c1c35e87730a9a34cc13f80210a2e09cc008877900ee1e0c02b40718c8201c4331862701321c1c21f80a916c61dcc2408c0481531904331862701321c1c21f86b300e206e44b48629138a024c35f89830d7a275c0378cb7090e171c02d818f04ae25340ee8b1b092210a422f8d09180a338c448409980e2198c32086270372013c35989690c52271404986bf13061af44eb8337055e0d1c1a48891015e108c210843b00de1a5c24385c704da0e141c3805b07de085c008894d048603a408940938df63342040c6b3138a19040408707012600bc2a5848f0ee5024e3598a130c822714040850519121c1c35f89830d7a275c0378cc1090e024c13c827b133626c402283c706ba053c59e80a9003231a2010c6b3005e00843b940938a52271450989d7075a16343f084e314010206359833713620abc057806f0df21af44eb84870c821afc4c1827b075a284c2c68a0118de138c2828c890fc1001615786410d6611fc35d8a0b00e2284c00289690c2a2fb2002c5ad0d660abc04c8c8914420cdc4d880af00de1be435e89d7090e09ec040819f0ba2024c3b08004813319042824093833e02041fa86b30d7a275c15780af00de121c19b89b104f610c418e86cf0dee024c4f387610f560a4404c84be815f152c0574099855e11fc3598337136209ec18e86bd13ae19044318297129a02b427f84a70229024e00686b313621bdc36785d1033e16b413d89d7114e1a1437d84af090a2ebc02b876104c61f1403788170f561ff4412856b0126168c1908863052e06f42d88ba1093602c410d8bb1060a059c06e4093801a06fc2b586f50d9e121c2e882790596067c186883d10121d843f68803101a1e5c3dc87ab01fe038c0f5809905220a54023821f028e127421a408d8c2a3242040c6b30b1a284c038c5fb044d01be35989f480a701043598053196901b60c18c9f0a5d014e02982f70c02198c45e873d04ea101c34c40538c02014c331873d04ea155c230869880ab09644f440538d66010465a405199ca03944f4845b133a276436c81570b3d010630080318cea1652006c0811252031c036806f00a601c40288055011a227c0408929006223ec252892512321c8c49882510d721ad42a1852d11fe03c448886b7001a024c4868903175230d4020408d811a020449489190e46031a046c08d1261023e3358594811b0204494803111f618043598595125a19ac2794081806223ec038806f00da0154028805301f20204078808d0b9217342ee8921124a023c498866b14ea0fec13a851516d2242a046c08d02962492046c05300aa01b4037807100a2020407880f9006223ec13a808f1262094409989190e5a041c496890d02de1afc04684870a5623fc484886b0c2a23dc56487c881f303e4484813d121a023448e80818102246209ec919020f1cb409e408d89d2023207cc919011e094407c803111f61cc43968925125a1afc35e81af020e23fa0d7c27505ea2b1a03ec07d00d504f635e892c820f041c47b40818e5a0202082ccd506d61d22054c2e3149a02a2049c55f0aca0942046c0f9011a)))) (q (q (ReplayFast.packedGroup 6 0x289445c81e904de0244036808701121af40da408780920784043812d018901b613780690092180c19887c917ca08a40d28237076a01b400883e3031e105a048c6db117228ac02484cf0c2a02440e6803e812306f426d8a2b0db622e430a815113f601240f582370452064c0d781b7099e28940f388b5004a27f42c685cd0d7a06d40f683a7076a12ac2d28091022e205c4c9815b019634aa0f6c0490ab6247c38141eb8c2a09c40ff41e9818605545b041e78db61b1451241cd87c611f420b41bd8db6289435e8d5c831f117c1db409185d2045c0488d08825b0124174812d00d6247c1da818f039a34242bd418f83f608bc0fe412d877611ec20c406f80de033c12e40bd88d202f2067c6b912f21acc4fb818b0d0a033c4a1812d13ba094c57f866503a61c5c003834d07f104b6179818a819f062c2a186b513de1f2c4dd818b0d6e27341d686b301ca033c4af86b912f2067c0c789ed13ba348c2c6812d13e206ee2fc8594831f1ad4067823f13e6062c4af89ef0b92174404789f08317063c4f6404585ce2b0c1ae818b0089063e0c7802c819f1acc35b80e5019d044635f89f6819f033c35b89cc819f06f435a89ef0376250c59689bb075a27b427186b313ee0bec14381e7005a097430980cf00f209d4162811106aa0e441c987f306c60c741a5885b00421c04318854083cf27b40c7c6b3031d01be03789f6837706ec0dec6b912f106ee0dd84e713d906ee07b86b313ee06f418e832303a60bdc0dd8363071a1e3418a41c186c20f120dec6b313ee0bdc05a86b513de06f4166899103ce070442d87f3184e2be44ee85ef1375079e35986ef00422bc40e1cc3f0812328420141c18d6a07044f741bd8d6627dc17b80b50d6a27bc24b81bd10b6070c609829300e61ecc3f68af9167226ea0e1c6b513de1aa413c81c18e0218cc12983c0837b1fcc3d784a10d5e0a4a037c6db00dd06ee1e089f683732ba455383631aa611a423680bc82d705ac16040c7818e10720dac069047906c64f782351329031e3f380c681331db404c401586f200520d6c07107861d820ceca0113ce345c2af813313e9065e5bd89691aaa266a0cac7230059063e39189f681c7038c3c3416f96a2274a08fc11f13c503460688094805f140c4b5400d801a00bc2374167805e00341bd402b801a00bc015414b805e003461c401f801a007a03ac02f001a01d209ec00d005e1952098c02f001a13b208ac00d0671044e00681c0820f00345d04103805e00340ca40f9801a00bc24440f3805e3132078c00d005e070a074c02f001a0672014c00d005e00a2071c02f0e7d0376017873a81a300bc39a40c7805e003451840a9801a1d0a04cc00d0eb502560068756811700bc4504081801a2a82038cd131361015e02b86bf00e10086010856c80e31b6c3648c590db6117429f817e80672c5c01940578d7e00d201dc1bb038a259201cc24f044900d601d803500721b1401e83f50db61b246ae807100ae1b0c2e085e50c1a02040bf866b0bf61652040c00d005e015c2e085e5109a1884012858d037e02542da865707a209342598af11ab101c601e807080af015c4b540718d8601c203bc6db0dce17ac4b38043141101c636d8a250b821b9c0218cd300af1cb44b0403b8db6215a01ac03505a600e635f8d5a806b00f4223402f805e236a019c74d002100be01988eb018e1af401788f3006602a2017c03511a600bc54a88e2806f180c1f284ff060100d609988d7119e00cc4758025095e135412587fd060600e4461803505aa0b3c16988b7117e22ec01e88cb006e2a74299803a806f0eb402b4035895e00cc475802509aa092c40287bf005e238c01b8035056e0d341fd80708073236c01988eb005e238c3988c5311cd00ce01a80390066234c04080df11b61adc467848509a201da040c7ef005e238c04588cb11b6020409986b911ae22fc35b88cf185a22dc049c2f90621022e35b88db119e1ad446f83ad0066234c2698485006a00e435988ef01161fbc06f8077896e2f2c06e839b11e500ce01788e300a622ec01788e3051e232c35a88df0bce00cc45b86b9117e0b5c5fb879710321adc46784eb016a161a019c02f11c60a3c46586b511be00dc01980350206140435c88c3117e09e412488bb0596179c5fb819f0f2e1e5435b88190d3e2a04467402f8b5a024c01786cf01e623ca017c093005e234c03b809911be173c2e888cb117613f41dc4077812603a403b40af8e2e1c54659836a80ef024c01788d31a762094415881903ce026405780d1117601dc5fb82d7058a22da068c0af1a76026446f882b0f7e20a43d088251032024c01788d3006600e406886b71672233c46583ad07fe1acc26788ef0dda175430988e681a30b2417580d0815f0e0404940998d6a024e475809911e601c4017853f11a501c6473873111b500ee35f88ee805f024c46b848d0daa00d401c802f01ba12f43fe830311b602bc01d88df0b9e174446588bb0d661ae435b8b2d11de22fc4678221116d00ee35a802f815e23ac2e688df0ba6239c31f80e311de02bc2e688df0bb222ec2eb88cb0ba6239c03888f30126235c01786d5007612bc26a824b0a661ff41818a9d074e16ac0d688bf184e080445b88c7192209d41b181af0ce215dc40e40e3815e173435d88de80e302bc03888eb0b9a237c38f80e281d3) (q (ReplayFast.packedGroup 6 0xa644d9831d0089014613c899c809f014405f82ed01a2013c06180550a0203ac3eb847717320b0c08c8c0e80ab02f435a86b713b2055c4e38a0d0122288c4f480550da2134c07288710b3e28541e5856e81a301440558a15017e02f402889c70d6e276435a8a0d0122280c07281e310e2158c4f440bf8d6e276404880bd0316121c02886b502ae271c09c8a0d1446253c02684eb0d72261427c80b509461fbc41180ab19ee28542c089b3017e06dc58e8079143502fe1758cd6817b1adc00580910d6a01442d986b903ae1a6c65a85f90cc61e6c1ab8c81163607640b4801080a31adc02881d7001602fc05e8501012232d433185f904461cf45f5862e80a302fc05e80910a022a6435b89e90d6a28344e389d901ca014443883cb142a15bc65a40bf817e02f417c80c30bf21bb2061c091196902fe4e386b713b202fc2718a02817f26741c086b713b20244005818b090e1ad45068a1514461b4c4e3813904f203946bc40bd8d6a1adc4ec8157133a253c4e384eb017e0bc40488a230da61adc4ec80b504f202f205fc2f1133a253c4e386b713b21ad4506824500a625aa05ec0910d6e04e44ec86b5141a2854005858d0316121c5ff40bb88da0b0c0bd890a813b04cc33a85bf0b7a0f8c1ef83a90127095c327409181f602444ce809d051e0b9c63183690cfe105454b4091813a024450a8093013a0a3c4f4813308b61adc4ec80e51406253c61a82f0813b02ec04e808f01f502ee50189c705e627a426c813300de123422d809d0b92184c30285f912d6283450a858d14e612ec57a81bf0cae318c4ce40a984620e3204eca1b138e280c09986b701ca27642718091142a1ad4506829d0fea17b43fb83cb050a19d45538af1017a0a8a048c5ad01f5016605880b701a100be03d809116ee054c02986fb00f602445bb8cb5005a1c8c35c8c8f13be1c342ae802f013a1adc3e581d716ae25140e98d5105ae2e9422a88630a521eac20f8058813b1bec03d809116ee32d404e81530152064417386ed0d6e142458d8261190216f4008846108ce099c3488101029e1a72054c07b012200b439189bd0df600bc5bb86b9191e277c44b82a104f20b2c05481d716ae2e4c35a81d313f615cc5d288890bce24ac15e87b30dfa18e431d85910fda03e2054c6b700f5027603d80910df632d45bb85f902a50246168807a81131c6438a8671001d01ee37d855d157e1e3c22e406d87c220941528ac4808f0db42bb401980321b6c51286db0d7a1b2200cc6db144a006451583b50d7a117457186650e2a14544728010803301b436d81e7116a06f426d88b91456289c51280190112027430380910ec6307c04e82390c6214a416c814f008e26a4191870110b61ebc444807a808f1b044fd8341008d024636d8a250032022404e81e7116a06f426d88b904f235440488992813b154445240898db6079c45a81bd09b6289404482791aa2264c35e86db012222e2044c6db144a1af400c806d0db6079c45a81bd09b622e45138a251456181c044804700f71b044fd4047813a307c342889701ee0fd403d819f0bca0b6414a8291028e0ca405d876b0ede03cc3d487550152011c31c81f301fa168a044cc1f05b21b044fd819f00f60a44444831d13520d0459e833b029e146c0b9407b83ca009436d87ab00f611744fe81330b1a022200cc6db03ce22d40de84db1172289400c82791aa2264c35e809188ba0b941b48749158615fc38b401980da1b6c0f388b5037a136c5158a2500321b044fd819f0dc602b416c81e5004a0a543d58a4100f602444c986bd15c21172048c2a1033e07944fe8b270b1a196425882b480331b6c03681e5037a136c5128a2b099e12b41df89fb003216344fe807b8bf6198c113845d048204cc39c83a912262b8c327401980da1b6c0f388b5037a136c5128a2b099e12b41dd81e51172024413c8d5113260b9435e833506ba117455983fb026601ec0a680191682296a048c06d0db6079c45a81bd09b6289451584cf095a0efc4fd83a7033e17942d28817004a1af4303845d183e04cc044c761091a27b2043c48d18422022036c6db144a01b435e860680db021c0de84db099e28ac36d8a2512c201b445c804903ce22d437d8089095a030c0358091017e27f4301829f083102fe37d80490db602fc382891e817f16b400d86fb0db60fcc382855a812312b4061806b183e1b044fd8025036602fc21183a509820f2c1ed89fd063617342c689ed091a02440db8ac5104a202413c899303a2045e58d801081230bd402481fb0c2a1cac4ff4089810e06f426d84cf14561b6c512896111720eec03580c3030a0bd45b04087837a136c4b0808914561b6c382809100d21b6c45c8a2b009228942678087196e156c1018416810f022403484cf14561b6c51288b90092021c1da8be5025a08b2043c4cf14561b6c45c8049144a06f426d8089022e054405f808682a3019403481a5176608b43b1823317ca187c1ba85bb03f1021e2678a2b0db6289445c81bd09b601b404481170122019403484ad045a054404386c882a322e402484cf06ea04b6332845c822f08b4333867b0395024636d84dd01131b6c35e8a2480db1b6c45c82f500d9021e3018049039a198c47883a1196e156a036c6db117228ac0248a25099e07a403688b100d60eec2228705083101b62678a2b0db6) (ReplayFast.packedGroup 6 0x1bc4243800b0a7a028c003898f13c225dc08f82790ec21f2c3f78a9f1371001e00080a30d6a01e404e802f00a604cc03786f1001614f41c0802900722a0c3fe800715fe074a01cc6f1090e14f437d8a07153e1fbc3f987d310b614443328aff0836189c1f584c280531b3401487cb138100a63e5813300de121c4df898b110e003c4ac861304ea011c0448b6908e5003e26882cb005100061c0800f092e1b7403c809d0d9a00bc029813300de1bc4243800b0a7a02d461687ef0ff2208c06f87d30efe071c3398513009e06a4312800103a62bc461f86570806057c01c80ff02c213c45ec895507a2020435a89950ba2327201cc98f00c20c7419e8c550cca00e2027c053026601bc007800b185a1fbc06f80790d6a013c0d889e0809f014c099806f001e002c61687ef01be00bc24b80790a7a1bc417b8487013a1b7433986cd0df6163402a8063186e2c5413a808915e20d8c5a98402801f01e404e86cd005e014c099806f0de2002c24b86fb1272252449b827901421ad402786170e5e30dc13a82f70e9602240078b530199028649b8873128202744a480791272125c36e86cd005e014c099806f0de2121c005853d126a06a4102802984f206ac2c68881033e20243ae86b10ec21f841e987970ffa209453681c70fde0ebc270855301ae00a204ec0ab0d720284017809d00f2014c00584970df6023c05240ab8d72027424b80a1005e01e400586fb0bf202963978c3681432a54029409d8142014c00583fb01390286029800b014217e404e40a181ce2ba204ec72f014501e603c857900a5024638c8ca1088101e62048053832a002a026c973016a24f2020c0a1028a048a005c6b50d72125c02680410bfe002c037848713f627f42c6816300a61bec0e5861712c217244ff8633183e25ec03c89930dae0c32020c05313fe27ec319804d183e125c37d8041001627f40e5806f02c616342e584870122264c36b86b912f60c3402a8961165a0ee44a28c270f810246037849702c61ae403cc05313fe18cc0268c1f12f601e404e885b0e020c8c048409d92f6206c56985ef12c101e6243805313fe307c4ef86d500aa309c1ca894480ab163431987ef0fea1fcc3b08a6d10b62ab414587008083014c4ff89fb0c66013460f849700aa01bc0b18487008213f43e08507128a01e44c986b912f6309c3f9885b0e020c8c3ed8091817a074a03cc02f0d720dda020c0530df632d40ed804d0082027202ac05500a7013402984fd0c22307c24b86b507020a6c4fd800b13fa163403784870f96251403c899304f21b5c3b087ab06860ee45354079809a014c30884fd03b5014e4ef805313fa1b5424b800b02c61ae435a838113f6163403c8497031200bc4ef8c1f128a1b740598c2713261fbc06f876117623544065844280f31f2c026405393be013402987cb0dbd014e24b807902c601bc0c4802f13be01343e586b9104e02cc62b89930fde314c06f802d02ee014c53e4079892e062401789df009a04cc0eb802d0d72074c368897b02561ff43e586dd17622fa4029c0cb07961f2c4a287fb13260b9c47482c106ce0982026c497009a0be403c8091005a014c00581d70bf2074c1c086ed0e7a0b1409584cf0796277c01787fd0da22fa2029c091005a01e424b86b50ae627ec02689bd183e01bc0b1848700a6140415c82c5190e0e044c985f912c21b4c2c1827913fa2c9c0cf821d0b1a01441fb85da80a702440168079092e1ad42b989fb137a33944ef802f00a61b442fc8c950b3d024603c86b513f626f417986650376014a03cc4970d6a15cc4fd89bd13fe177c319805502c61c8450282f307023394029835500821fd4623896080a7125c00589fd02c6014a02ac6fb073901361c0804d092e03844a289bd050e01e405f802d0122033c00581d703a63544191812b0ef61ee405289930d6a02ac4fd805512c21aac6b840a5850e125c06781d71aa2074c05a86d3059a01841598a5906a22dd43d581b7083e03b451989610f3a050c052818115521e2a048c09100f102fe03c813300de024624386b500a901e64a280b5050e125c0708c1f00f22044099806f02c6315c3f787f90fe61f4c0e3885b0122074c57880bd06c630fc4c9855d00c20ddc289831d06d6047412d8316817b2bc417381c2812327fc60f86fb06461c04319851d13f501e637d8487073a01ba02ac04d128a26f403c852280a7277c017887080a31b5c6bc404f81c224f449f8947095225142958d78808b1acc015c09101861adc01586b9130a013c30889d90d6a283451188ab0f96253c14780b513d22ccc36884d714062a64028896b11160b5c029899d05ce0154356827b1366075c561804501961ff447c4055852a069c3d5405389ae035408a405180a600ae17886b713b201441b989e90016024450181e301ca062c24386b5141a28542c68cf7009e030c09c8a23050e01544b5888b0ba22c2c1d587cb14062764455894f09ea02d403187ef02c2208c06f83d301a600aa02ac05113d21adc00580e514062764048818b090e1ad45068a150b1a33dc027813914462cb44a784f50e9e018c3f7899d04f6037c4d988f901960e8a028c381009e13f435b800b01ca280c4ec80910316121c35a8a0d142a163467b80c30c2204e416286ed129e0b9c0288062808b1adc4ec80910316121c51182a704c6))) (q (q (ReplayFast.packedGroup 6 0x56e3938992818b04ec0ad403f835e185413a825f018a19b401f416f82de264a0b9c651114a0abc0144171825e00ea0b7cca50e62118a08ac28705b204520b6c171058d05a6166805a829b054c0a5806a828f133c5cc808682171afc19b882d18ca0c540a9814b10d204d40a6806b040e082c1398011026e0e2c1c783e7030e042c2664143828e050c008415f8a561442049c3d10756167a00dc09303ba18a4317801b0c8e11a40af4165828a056a03ac6ab00e904c613c8130811f241404741638a1e15520afc50f085d00ee292803a82b7147c01d41578a4200ea09bc1370075054e2a6803a82a3146c01d414d8a3200ea097c12f007504d609a803a8297152c01d41478aea00ea0a2c42b0075050e2b8803a827b10b401d413b884a00ea03ac6ad00e904c60128130827304f460941338dba09da096c0e108f1013e1b4804e80b31a842a340238046016201fc603007d009e013814a825714ac54f4017842a005a091c3d5005903e600380f88243159c037411f9962011a08ecc7900d90466576802c822b109c06141118a4e00ea084c4cd08c21e0c1f840018002065a080c0010a8903fe000819c81fb00040d640fb800206e2038c00100e103e600082de81ef000418940f18002354a076c0010785039e0008c5081cb000464440e18002331a06ac00108b9034e0008ab881a3000436340cf80022a2a065c0010e6d031e0008abe818700044b440bf8002280205ec001114d02e6000850a815f00044cd40ab80022862054c001143d027600089c4811300044f340878002289203dc0010a1901b600089d680c300044c1405b8002253202bc0011425011e0008a0a806b000430e403380021862010c0011451001e000800700b600843328133007600d450f8a0b18c600cc04489e7142612342c680570c622bc4000899b0d8e2d2403889b1035a2154023870080b7190402bc6650e2a02bc156403595fe00040038021004a1994099803b18c600cc00c808900ae280c4fe899313be27ec4d4858d0b9a0a04246808700da1ff442489bd00f62dcc3118945006a25ea02bcd59011200cc00c866518c6001c0108025026600ec02b80611aba05fc39685c1050212342af858d042217a4404894f14e6212401a86231309015e04480330cca318c003813300761c24086805715d60d346ae855f00b5015e3848033021a022400c866518c6001c01080250aba35740bf8d5b0e5a170402d858d0502084445589d9069e17a44a7813114e6015c4c2405b803200846ae817f1ab61cb42e0858d0502084445589d90bd2253c0788a7300ae016a044c033011101d62c7859100e901b62c6848d0ab2137c1e7880900d90266000899b13ce26c4108894c805f00044238a4110921b1c5ce8b7f0815001e3328715000e199431f82ac8043000401786ef00421994364408f8c52005c313405b859e2612010c02f00421c5c377404580021b22010c02f00420d8c377402f89ba000635c80008057016c4fd400180021adc02240018d6e00bc35985f9005600040478b5680e702a41c8405582da1c1a017c15300aa1adc4ba802f0d660bcc02a86b700562924055402f8132074c13d89d3005e0fd405c8073139633945be88770daa1ff440486b502dd014e0d586d90a5616340518809107a1f8406d8825101a0ebc09d80c70a2100be35b802f00aa26da017c09d005e014c173809186d2024438c80bd057e097c1b5402f8d6e02740178611008b1acc05f802a805f0114017828f0d6603ec01980bf80020aaa022c2f9168d00be384810d0d72011436e809903a6000401789cb127e25d405f87fa813b1adc359809c817f08043fe40b98132074c36d86f90dee02e205ec715170a0daa05cc03b026600b2059c133007502ae359802b00021adc4e740a3891a35cc25c40998d6e026204ec02b00022d5a02dc97b139e25844de805b12890266359802b0002203a037c1d3136100b60168a20807700ec4f889ed00de27d43938731013a27e44f9808995d20fec1b68241019902060ea83b3068a2caa01dc09d00de27d44f6808113ee00ec041872713f1020e19b8363187e1c5c201817514cd00ee04089f700761af44e6403b93da01bc4fa803b09de02644f7808912f21cc404186230e4e094c4fc4083813227bc01d83ad108e037c424830313da01bc4fa84ef013a27741aa858511a900ee03789f513da1cc404089f700de27d40448979134e09ec04c89ef13da020c4e684e5013a028c4fc89dd137616b4012889313e6094c3208665059e04c4311808d069e00ec52140a594822dd2051c9ed00de1c9c4fa40a192462b8c0d1409d80de27d44f687310e4e27cc01989f88133020435d89f6811301bc0cc8110806700cc66a836a8067319c019408380de066435e89f680fb0da40e48179009d005e109820f002e0044210842900f901fe1af807e810301bc0cc40158e3229dc00a4079942e04cc4f8406393de04cc507406180a6266c35e8d5a800f18fc003405580020112029c6b70db62634000890e809f11043a44047969227d44f3848d033a1be450088a7064e0c8c1928809107a260c3fe87ed101a0424288851302421b144eb8a2501060d5405c8433013100e6320800680530bd45b5400b883a0592000c6b900a60bcc00040078cca02ba000c00b0e5e1ad40008079013a1b34029813300de) (ReplayFast.packedGroup 6 0x1b405f80ff1601006e00d803300520392019c01b010a2a5407640298102039a00dc6bf0d761af40258033003600e400280670136120c0148037140a261c50789c913b6285c295812b090e1634197830310921b9c000828918e635e437c89b4806f006c019804b0052019c002807706b100a603382f502d200e413a804900aa050c06282af061e00a41c9864d029a060c01b805f078a03ac084869680ef120c04d86f500d631cc39389fb090e25ec4fe89bd1aa226a42c68581168a1d74146847480d71bd439389fb12f627f44de89930b1a0302025c01b0096019e13a861506a60abc320808d17da0f143bc833d0f05012e019801b0072012c0168987141e27244ed839f12a2285c24183d905c20aa416d80b50b1a2124245852900cd012e03d80330036012c02a8143098e131406680ef012e0f1462240558c8219a46888bdf0e25012e019801b000a190413a804b05c6015419b835918ba121c37a848301ee02440358727135226f4413858080970d6424180f700021b9c42483030dea121c03b88090656012c4bd812b12e501de6a180910b1a01aa033c819054e031c3be8706809b1c9c4fd404b8dea00040ad848704f20304026859c80670b7400d402b866e01fc1c7401b806a034a009c6bf00171aec033801b0066034c005874906d21c5c2388657194a045408080b30e12009420486bd0f760064086811700ee012c05c884d0c4202440358b1f00560f2c00983e880d727ec4e8806b128d00ae08080910172012c0198025163e0f2c0098731005502464fe89d3129201ae295886a8037034c489800b8036034c6528067022a040435e80350106002c5ce806b1411006e069806700232ba462580b30cea145400d8cef0021019e0698067010b0b8c048407d85c61d2454a81d500f9019e652800100ce28244cc827900620084035ca110b1a034c0598709004a1af401a810d0032020c37389af17762122033c6bd0062002e398800a806b248c571836b0895002e00080d3194a02cc4e789fd090e0284005403181a62ba454a8c4b0cea00c404185150c060044236803511d9002e00c89fb1326225c4e78c2113be1774005406586ba3192024c337009201ac1e4808502861f1c20180650576019a042c1650109033626284c7012e249c0884065866e01940978171023a0514066406b809219240cd80e302e20514008404982a6052c324806b041e012206ec3b300fd002e373884701be12d4424830301d201a45208807054e206413c8025101215f42c78075034218dc14882950aa6169c18f849d01ba049c3c287e90ad2002a094c48716b9038e19b83610e0e0c54094864880830c0c0208bd301c504d631a83af047601a2066c7c70199049e1818bd30606121c24f83ab182e038c020411f98b2026a01dc64100a2047c0a5803a823f0dbc66c831506320dc4107801100d605140a98170823b03140ab815300d5046e4c684e5132503ee0a9814b1a7901062438303100e12840208c06818b052c06240f58576019c0a9833f025e055c106814281e31b9c56788490a520a9c5fd870681d3121c29a8bd0818f18c445285a30b42050407440ad90d62542053c02305290216008813502ad01a624383af0a61019e3248172806b24cc33a81cf006a16f201dc13b0076014602881350789017e1e288f1198a10a4104801080a7157c2b089ea80a304bc02888f5026d0006000800702ee000400280d480a304f4313403786fe28fc1be870706ca049a000c04500be00dc15787070d7a00dc00080f100be014416480d3055e02cc0b1802900ca06140ac8269014e0e345b08b4300220d8c27f80f5042e0ef2024c3bd018d00de0bb800101e2014402482c900d214a42a78445089204740298603006e0cc4209815d0112034407f8087079600440b08183015a2d0c0428ae901a5014e034854f023a052c243806702ee02fc055816f00c209e402b80fb00de1be406986bb0142047c04480ff010e22041e9805281f7017c56880d280d31af402f8707066e01a4033800101e2014402482c9023610f407d818d0c5a32fc2d4824303f607d4206838716c103ee00080f100be03ea08dc11d023605dc02f8707066e01bc00080f100a202fc024844f0836054430180370826022406880ff010e0f2c2428be90ffa201c09d86f902bd054602f811b089e04740bb8707066e01bc03080ed00ae106c05f86fb0276334437c84870a561634265880d0a22158407f80a10059046e078805f00a22b9c23d86bd0236060c68880108237014400080f100be2b9c03482c902a21c1c19b806900ce01240c6862d197e16a4121811b03f5054600080f100be01445738707066e03ee02482c90c060634316889103f5031e1078cad00fe054457e40a98d7a01b2028c0d3015205dc02f80f10592031c02b805106c62b4419b8b4c818f05dc07d4051816605dc03786f901521af408e80bf0a56027427184870df605bc030827900a23342054c177018e02a20b9c627027601aa01fc03f0119017e078805f000e0004078805f01aa05a613a817281e305bc29d816900c1017e0bb82c902ea034c05f80b302de018413c80ab023e011435e864900be047407d8185071a121c02b80f106c60284228806f011203fc04386f900a505de0b782cf194905d631f86bb008905be057816f02ea001c4cf4175815e)) (q (ReplayFast.packedGroup 6 0x6c076400380020094002805b000600540048a95189603441728369009e060c03940098006034a002c001004a02a4000802500c200540618047033e00040128061002a030c16b80030d4602fc00e80b301a5000e00080250009000635f86bd0d7600040368061017e00540618013015e02f40238003016614ac2438011006a020c02b808901fe01bc37c800e8007000400280d280031aec35e800b0d0a004c0008015000602cc00480190c82003400b805d194a1c9c50789eb115e267c4b681190086211c06f812d13b6010c42482a71746211c06f8a41060620640cf86fb01e20eac1d78799020601d42d140178c820cdc028882d01f60c62006c00b0c82002400c80030166004c000801513f6225c4b089df132625ec4e78189140a30740cf80430bca09e44248303054e15f4148831d0e0e14a40a682190019002600580030166004c0008015002e13dc07b809b023609ac4b18009173a048437b8351194a1c9c4fd8961139e2c9c4fe819f056216346c040178016000c05986850026000400a86fb002e002402e8ca50e4e283c457802c801303d40e08008802f002c32080030166004c000801513f625844c9897b139e28140cf80430bca09e460e884906060a9c02c84990522163418e89fd0e0e31642948573093d002619b810b062a04bc45240038016001c00b80030252006400580130002005437d80530042283c4f588af133e261c4b6811913b6010c13c819f0a5619044248847159e04e4229800910320c0c15380df075e0e5c1d68149013e0bf400f8c85011500863938017800600640058013000200544fd889712c2277c4c98c2112f6273c2f28043033e09e4424884709320a9c2be80df0b1e308c0038641096a0c7450280090e0e15ac17e85290081000e0058003023e000c00b800b0072004c00080150042283c4b689db008614ac2438c5910920e7c0f74003802e002c01c80030e4e13da001c0130002002c01c801512c61a1437d86e71092206418182a700060084507899f130e25b44ed8a1704f203a40348ad3199a041a010c727002f002c01c8013002a25ec00b89fd0c82008c3318c5b066e241404781dd01ba0c5200bc9cf090e25ec009899304f227ec00a8961033e179400580391842225c00086fb0b1a1d841868023102e1eac17e85a5075e007a009c6bf0d7600a400980150c82008419b835d02fa01944168b3d002e084c0a78c45027e0f140ef80c8804704540118a0f140a25b408c89b508d6276c27b86f90a56121c021884906060a9c60b8599079a03a45e98ba3004d008e08a86f50e4e27ec4b089a91aa2273c0cf84870046026c62c89fd0b1a1d8440b87ab05fe091a010c0130d7a00a408280210d0a005437d805d194a04540158023141e22bc502802d92da04644ed819f0086212440c8303054e01645c080d71746154c083809501e6168a011c27b022a1c9c37b89fb12c2273c2f2819f0086212440c8303054e016460b8809052a2e8c5d685530b1e009c21c80228057133c07b814708ee03ac17280bb024900a60108013002a1af400386410056002419b835d02fa01944168b3d002e053c622813f078a31040b640098252006400a8029141e27ac4578a05130e09944ed896d023226d4235855f033e14ac02180f10df2114c4248847075a02dc05888070932166406f8167001100a639389a9005225ea015c0130c82001c35e802100321a1400a86fb0076017465281150052283c4f588af140a04344ed896d0232067c02180f110920ebc40c8303054e035c5d18553020e009c2c885a2805309ec00a811500321c9c37b89fb12c2277c0c489cf0bca067c02180f110920e641d782a7182e2e8c0534021800a004e35d8013002a030c02380d30d7e01840cf801b8e920da438b847101661c2405f801501861eec35e8035022e0434036808300b614ac03782d704f61f3200ac01b002a0344070807d019d005635d80290042006c00a800713d500560108029002a00ac00d86bd0d7e001c07c864113b6261c5078a05142e14ac029813310e200fc4e4402b802a00a405986bf00c6267c00080b300421af44ed86bf130e2814457801b019600b407c8049024601e44da86e70262211c0e2834f01490056014802104ea006c171801513d600a4010802b091a00ba00ac01506d22d4c027402f84ea001435e86bf000e00c44ed8987141e28141e2852b02460d9c2bb80ac80570084171827500620f141b38ca1071603141574029805200ac01082dd0e4e27f2015c0210d7a0b7432086bf006600a413a801b003200bc0948037101e20b4035861506a62d9c0b18155005500de37a8001173a043c026402f8052006c35e80370092008402e86f700661afc5ce80290036006400086bd05ba190413a803d0c2a0d4c01f82af0e0e14a40258849005e0c0c1a88d4e80972abc026403d8032120c3738849108e202406f858d0dc2306a01bc727031100ce01082e304ea00c41e2836702d60e42018c64104ea1a5c0468bdf188900a600280218d76004c0108033010a00b2010c013015e011c01880570b1a008400d8089017a02ac0148033005a02cc35e8083091a02fc07f808700da01bc03881350a561be42f48093013203f440480a307a600f440b87ef104a036c06c8061071203a408940338e12034a014c01300ae0224055809d0d7a) (ReplayFast.packedGroup 1 0xc00380010089000e06a80018d7e1aec000802500c200540618047033e000c000802501ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2228221 : (runProg 6 (evenMask 217) (s2228221,get4 s2228221 0) p2228221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h64 h96 h112 h117 h122 h123
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2228221 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1004,(R Z4144 u112 112),Z1004,Z1004⟩,Z1824,Z2682⟩,⟨⟨(R u71 Z310 71),Z3910,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1229 57),(R Z2059 u112 112),Z2850⟩,⟨⟨Z550,Z3984,Z550,Z550⟩,Z1436,Z2259,(R Z3183 u58 58)⟩,⟨⟨(R Z763 u32 32),Z4059,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1618 96),(R Z2432 u112 112),Z3441⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3783,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1074 6),Z4166,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u117 Z1881 117),(R u117 Z2730 117)⟩,⟨⟨(R u1 Z373 1),Z3928,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1322,(R Z2140 u58 58),(R u57 Z2921 57)⟩,⟨⟨Z599,Z4003,Z599,Z599⟩,Z1487,(R (R Z2325 u105 105) u125 125),(R u64 Z3266 64)⟩,⟨⟨Z863,Z4078,Z863,Z863⟩,(R u65 Z1673 65),(R Z2562 u58 58),Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3840,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1118 7),(R u70 Z1941 70),(R u117 Z2781 117)⟩,⟨⟨Z459,Z3948,Z459,Z459⟩,(R (R Z1371 u89 89) u123 123),Z2203,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z633,Z4022,Z633,Z633⟩,(R u96 Z1518 96),Z2346,Z3324⟩,⟨⟨Z911,Z4107,Z911,Z911⟩,Z1741,(R Z2643 u113 113),Z3589⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3882,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1156 71),(R u71 Z1991 71),Z2824⟩,⟨⟨Z501,Z3966,Z501,Z501⟩,Z1405,Z2233,(R u64 Z3059 64)⟩,⟨⟨(R u7 Z691 7),(R Z4040 u112 112),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1563 96),Z2385,Z3380⟩,⟨⟨Z949,Z4125,Z949,Z949⟩,Z1777,Z2660,Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3735,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u117 Z1034 117),Z4149,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1833,Z2686⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3916,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1271,(R u57 Z2072 57),(R u64 Z2867 64)⟩,⟨⟨Z557,Z3991,Z557,Z557⟩,Z1453,(R Z2271 u112 112),Z3211⟩,⟨⟨Z792,Z4063,Z792,Z792⟩,(R u96 Z1634 96),(R u64 Z2451 64),Z3469⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3791,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1089 70),(R u117 Z1890 117),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3934,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1334,(R u122 Z2160 122),(R u57 Z2925 57)⟩,⟨⟨Z609,Z4009,Z609,Z609⟩,Z1499,Z2329,(R u64 Z3272 64)⟩,⟨⟨Z882,(R Z4082 u112 112),Z882,Z882⟩,Z1696,(R u122 Z2581 122),Z3548⟩⟩,⟨⟨⟨Z187,Z3859,Z187,Z187⟩,(R u7 Z1127 7),(R u70 Z1949 70),(R u117 Z2788 117)⟩,⟨⟨Z473,Z3952,Z473,Z473⟩,Z1375,(R (R Z2220 u105 105) u123 123),(R u57 Z3001 57)⟩,⟨⟨(R u6 Z653 6),Z4026,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1523 96),Z2362,Z3335⟩,⟨⟨Z924,Z4112,Z924,Z924⟩,Z1745,Z2647,Z3599⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3898,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u96 Z1194 96),(R u71 Z1999 71),(R u117 Z2836 117)⟩,⟨⟨Z507,Z3972,Z507,Z507⟩,Z1409,Z2237,(R u122 Z3093 122)⟩,⟨⟨(R u71 Z714 71),Z4045,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1567 96),Z2393,Z3386⟩,⟨⟨Z972,Z4130,Z972,Z972⟩,Z1784,Z2664,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1043 117),Z4154,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1847,Z2690⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3920,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1291 u58 58),(R u57 Z2080 57),(R Z2906 u128 128)⟩,⟨⟨Z571,Z3995,Z571,Z571⟩,Z1468,Z2297,Z3237⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4068,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R u96 Z1638 96) u128 128),(R u57 Z2497 57),Z3500⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,(R u70 Z1097 70),Z1905,Z2753⟩,⟨⟨Z431,Z3938,Z431,Z431⟩,Z1344,Z2179,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z618,Z4013,Z618,Z618⟩,(R u96 Z1508 96),Z2334,(R u64 Z3281 64)⟩,⟨⟨Z895,Z4087,Z895,Z895⟩,Z1716,Z2615,Z3568⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3866,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1142 71),Z1958,Z2793⟩,⟨⟨Z480,Z3958,Z480,Z480⟩,Z1383,Z2224,(R u57 Z3011 57)⟩,⟨⟨(R u70 Z670 70),Z4031,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1547,Z2374,Z3351⟩,⟨⟨Z929,Z4116,Z929,Z929⟩,Z1760,Z2651,Z3613⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3902,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1202,(R u71 Z2004 71),Z2840⟩,⟨⟨Z521,Z3976,Z521,Z521⟩,(R u96 Z1414 96),Z2241,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z723 71),Z4049,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1572,Z2419,Z3422⟩,⟨⟨Z976,Z4134,Z976,Z976⟩,Z1795,Z2674,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1057,Z4162,Z1057,Z1057⟩,Z1851,Z2695⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3924 u112 112),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1295 u58 58),Z2126,(R Z2910 u128 128)⟩,⟨⟨Z578,(R Z3999 u112 112),Z578,Z578⟩,(R (R Z1479 u89 89) u125 125),Z2306,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z854,Z4073,Z854,Z854⟩,(R u1 Z1649 1),Z2547,Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1103 70),(R u6 Z1925 6),Z2770⟩,⟨⟨Z442,Z3944,Z442,Z442⟩,Z1353,Z2193,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R Z627 u69 69),Z4017,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1512,Z2339,Z3320⟩,⟨⟨Z902,Z4103,Z902,Z902⟩,Z1727,Z2630,Z3574⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3875,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1150 71),(R u7 Z1976 7),Z2811⟩,⟨⟨Z490,Z3962,Z490,Z490⟩,Z1390,Z2228,(R u57 Z3015 57)⟩,⟨⟨(R u70 Z677 70),Z4036,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1558 u32 32),(R Z2379 u112 112),Z3373⟩,⟨⟨Z939,Z4121,Z939,Z939⟩,Z1772,Z2656,Z3645⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3906,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1220 57),Z2028,(R u117 Z2845 117)⟩,⟨⟨Z533,Z3980,Z533,Z533⟩,(R u96 Z1420 96),Z2252,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z730 71),Z4054,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1578,Z2424,Z3432⟩,⟨⟨Z1000,Z4139,Z1000,Z1000⟩,Z1820,Z2678,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1025 u5 5),(R Z4145 u112 112),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1825,Z2683⟩,⟨⟨(R u71 Z311 71),Z3911,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1231 57),(R Z2061 u112 112),Z2857⟩,⟨⟨Z551,Z3985,Z551,Z551⟩,Z1445,Z2264,(R u122 Z3201 122)⟩,⟨⟨(R u96 Z771 96),Z4060,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1621 96),(R Z2433 u112 112),Z3443⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3784,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1076 6),Z4167,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u117 Z1884 117),(R u117 Z2736 117)⟩,⟨⟨(R u1 Z376 1),Z3931,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1328,(R Z2141 u58 58),(R u57 Z2922 57)⟩,⟨⟨(R Z601 u5 5),Z4004,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1488,(R Z2326 u125 125),(R u64 Z3267 64)⟩,⟨⟨Z868,Z4079,Z868,Z868⟩,(R u65 Z1679 65),(R Z2563 u58 58),Z3522⟩⟩,⟨⟨⟨Z141,Z3841,Z141,Z141⟩,(R u7 Z1120 7),(R u70 Z1944 70),(R u117 Z2782 117)⟩,⟨⟨Z460,Z3949,Z460,Z460⟩,(R (R Z1372 u89 89) u123 123),Z2214,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u6 Z635 6),Z4023,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1519 96),Z2348,Z3327⟩,⟨⟨Z913,Z4109,Z913,Z913⟩,Z1742,(R (R Z2644 u113 113) u123 123),Z3591⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3895,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1163,(R u71 Z1993 71),(R u117 Z2833 117)⟩,⟨⟨Z503,Z3967,Z503,Z503⟩,(R u96 Z1406 96),Z2234,(R u64 Z3069 64)⟩,⟨⟨(R u7 Z697 7),Z4041,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1564 96),Z2387,Z3382⟩,⟨⟨Z950,Z4126,Z950,Z950⟩,Z1778,Z2661,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1035,Z4150,Z1035,Z1035⟩,Z1837,Z2687⟩,⟨⟨Z315,Z3917,Z315,Z315⟩,Z1274,(R u57 Z2074 57),Z2882⟩,⟨⟨Z559,Z3992,Z559,Z559⟩,Z1456,(R Z2272 u112 112),(R u64 Z3219 64)⟩,⟨⟨(R u65 Z821 65),Z4065,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u96 Z1635 96) u128 128),Z2457,Z3470⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3792,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1091 70),(R u117 Z1892 117),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3935,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1336,Z2161,(R u57 Z2926 57)⟩,⟨⟨Z610,Z4010,Z610,Z610⟩,Z1500,Z2330,(R u64 Z3275 64)⟩,⟨⟨Z884,Z4083,Z884,Z884⟩,Z1701,(R Z2590 u113 113),Z3563⟩⟩,⟨⟨⟨Z188,Z3861,Z188,Z188⟩,(R u7 Z1129 7),(R u70 Z1950 70),Z2790⟩,⟨⟨Z474,Z3955,Z474,Z474⟩,Z1377,(R Z2221 u123 123),(R u57 Z3002 57)⟩,⟨⟨(R u70 Z661 70),Z4028,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1532,Z2363,Z3337⟩,⟨⟨Z925,Z4113,Z925,Z925⟩,Z1746,Z2648,Z3602⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3899,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1196,(R u71 Z2000 71),Z2837⟩,⟨⟨Z510,Z3973,Z510,Z510⟩,Z1410,Z2238,(R u122 Z3094 122)⟩,⟨⟨(R u71 Z717 71),Z4046,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1569 96),Z2394,Z3412⟩,⟨⟨Z973,Z4131,Z973,Z973⟩,Z1786,Z2665,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1045 117),Z4155,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1848,Z2691⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3921,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1292 u58 58),(R u57 Z2081 57),(R Z2907 u128 128)⟩,⟨⟨Z574,Z3996,Z574,Z574⟩,(R (R Z1476 u89 89) u125 125),Z2299,Z3257⟩,⟨⟨Z845,(R Z4069 u112 112),Z845,Z845⟩,(R (R u96 Z1639 96) u128 128),(R u57 Z2502 57),Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1099 70),(R u6 Z1912 6),Z2764⟩,⟨⟨Z433,Z3940,Z433,Z433⟩,Z1345,Z2185,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z619,Z4014,Z619,Z619⟩,(R u96 Z1509 96),Z2335,Z3317⟩,⟨⟨Z896,Z4088,Z896,Z896⟩,Z1720,Z2616,Z3569⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3868,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1144 71),(R u7 Z1962 7),Z2794⟩,⟨⟨Z481,Z3959,Z481,Z481⟩,Z1384,Z2225,(R u57 Z3012 57)⟩,⟨⟨(R u70 Z673 70),Z4032,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1549,(R Z2376 u112 112),Z3352⟩,⟨⟨Z931,Z4117,Z931,Z931⟩,Z1763,Z2652,Z3620⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3903,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u96 Z1204 96),Z2005,Z2841⟩,⟨⟨Z522,Z3977,Z522,Z522⟩,Z1415,Z2242,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z726 71),Z4051,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1573,Z2420,Z3424⟩,⟨⟨Z977,Z4136,Z977,Z977⟩,Z1798,Z2675,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1067 6),Z4163,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1852,Z2697⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3925,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1312,Z2132,(R Z2911 u128 128)⟩,⟨⟨Z579,(R Z4000 u112 112),Z579,Z579⟩,(R (R Z1480 u89 89) u125 125),Z2311,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z856,Z4074,Z856,Z856⟩,(R u1 Z1650 1),Z2548,Z3514⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1105,(R u70 Z1935 70),Z2771⟩,⟨⟨Z443,Z3945,Z443,Z443⟩,Z1356,Z2194,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z628 u69 69),Z4018,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1513,Z2340,Z3321⟩,⟨⟨Z903,Z4104,Z903,Z903⟩,Z1730,Z2639,Z3577⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3876,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u71 Z1152 71),(R u7 Z1977 7),Z2812⟩,⟨⟨Z493,(R Z3963 u112 112),Z493,Z493⟩,Z1391,Z2229,Z3052⟩,⟨⟨(R u70 Z679 70),Z4037,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1559 u32 32),(R Z2381 u112 112),Z3375⟩,⟨⟨Z942,Z4122,Z942,Z942⟩,Z1773,Z2657,Z3647⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3907,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1223 57),Z2038,(R u117 Z2846 117)⟩,⟨⟨Z534,Z3981,Z534,Z534⟩,Z1421,Z2253,Z3158⟩,⟨⟨(R u71 Z732 71),(R Z4055 u112 112),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1579,Z2425,Z3433⟩,⟨⟨Z1001,(R Z4140 u112 112),Z1001,Z1001⟩,Z1821,Z2679,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3724,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4146 u112 112),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1826,Z2684⟩,⟨⟨(R u71 Z312 71),Z3912,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1232 57),(R u57 Z2067 57),Z2859⟩,⟨⟨Z553,Z3986,Z553,Z553⟩,Z1450,Z2265,(R u122 Z3203 122)⟩,⟨⟨(R u96 Z777 96),Z4061,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1624 96),(R u64 Z2438 64),Z3445⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3786,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1077 6),(R u117 Z1886 117),(R u117 Z2742 117)⟩,⟨⟨(R u1 Z379 1),Z3932,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1330,(R Z2142 u58 58),(R u57 Z2923 57)⟩,⟨⟨(R Z602 u5 5),Z4007,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1490,(R (R Z2327 u105 105) u125 125),(R u64 Z3269 64)⟩,⟨⟨Z872,Z4080,Z872,Z872⟩,(R (R Z1687 u105 105) u113 113),(R Z2565 u58 58),Z3524⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,(R u7 Z1122 7),(R u70 Z1946 70),(R u117 Z2783 117)⟩,⟨⟨Z463,Z3950,Z463,Z463⟩,(R Z1373 u123 123),(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u6 Z638 6),(R Z4024 u112 112),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1520 96),Z2360,Z3331⟩,⟨⟨Z916,Z4110,Z916,Z916⟩,Z1743,(R Z2645 u123 123),Z3593⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3896,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1187 u32 32),(R u71 Z1994 71),(R u117 Z2834 117)⟩,⟨⟨Z504,Z3968,Z504,Z504⟩,(R u96 Z1407 96),Z2235,(R u64 Z3070 64)⟩,⟨⟨(R u7 Z701 7),Z4042,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1565 96),Z2388,Z3384⟩,⟨⟨Z951,Z4128,Z951,Z951⟩,Z1780,Z2662,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1037 117),Z4151,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1839,Z2688⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3918,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1283,(R u57 Z2076 57),Z2892⟩,⟨⟨Z560,Z3993,Z560,Z560⟩,Z1457,(R Z2275 u112 112),(R u64 Z3221 64)⟩,⟨⟨(R u65 Z824 65),Z4066,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u96 Z1636 96) u128 128),(R u57 Z2490 57),Z3488⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3810,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),(R u117 Z1895 117),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z421,Z3936,Z421,Z421⟩,Z1339,(R Z2165 u105 105),(R u57 Z2927 57)⟩,⟨⟨Z612,Z4011,Z612,Z612⟩,(R Z1505 u32 32),Z2332,(R u64 Z3276 64)⟩,⟨⟨Z886,Z4084,Z886,Z886⟩,Z1707,Z2594,Z3564⟩⟩,⟨⟨⟨Z189,Z3862,Z189,Z189⟩,(R u7 Z1130 7),(R u70 Z1951 70),Z2791⟩,⟨⟨Z477,Z3956,Z477,Z477⟩,Z1378,(R (R Z2222 u105 105) u123 123),(R u57 Z3003 57)⟩,⟨⟨(R u70 Z667 70),Z4029,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1534,Z2365,Z3339⟩,⟨⟨Z926,Z4114,Z926,Z926⟩,Z1749,Z2649,Z3609⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3900,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u96 Z1198 96),(R u71 Z2002 71),Z2838⟩,⟨⟨Z516,Z3974,Z516,Z516⟩,Z1411,Z2239,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u71 Z720 71),Z4047,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1570 96),Z2395,Z3415⟩,⟨⟨Z974,(R Z4132 u112 112),Z974,Z974⟩,Z1789,Z2666,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1048 117),Z4156,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1849,Z2692⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3922,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1293 u58 58),(R u57 Z2083 57),Z2908⟩,⟨⟨Z576,Z3997,Z576,Z576⟩,(R (R Z1477 u89 89) u125 125),Z2301,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z847,Z4070,Z847,Z847⟩,Z1640,(R u57 Z2503 57),Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3827,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1100 70),(R u6 Z1915 6),Z2765⟩,⟨⟨Z437,Z3941,Z437,Z437⟩,Z1346,Z2191,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z622,Z4015,Z622,Z622⟩,(R u96 Z1510 96),Z2336,Z3318⟩,⟨⟨Z897,Z4089,Z897,Z897⟩,Z1721,Z2618,Z3570⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3873,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1146 71),(R u7 Z1965 7),Z2805⟩,⟨⟨Z484,Z3960,Z484,Z484⟩,Z1385,Z2226,(R u57 Z3013 57)⟩,⟨⟨(R u70 Z674 70),Z4033,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1550,(R Z2377 u112 112),Z3355⟩,⟨⟨Z933,Z4119,Z933,Z933⟩,Z1768,Z2653,Z3632⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3904,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u96 Z1207 96),Z2011,(R u117 Z2843 117)⟩,⟨⟨Z526,Z3978,Z526,Z526⟩,(R u96 Z1418 96),Z2243,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z727 71),Z4052,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1575,Z2421,Z3425⟩,⟨⟨Z998,Z4137,Z998,Z998⟩,Z1799,Z2676,Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3780,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u6 Z1071 6),Z4164,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1875 u5 5) u53 53),Z2699⟩,⟨⟨Z368,Z3926,Z368,Z368⟩,(R u122 Z1315 122),Z2135,(R u57 Z2919 57)⟩,⟨⟨Z580,Z4001,Z580,Z580⟩,Z1481,Z2317,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z858,Z4075,Z858,Z858⟩,(R u1 Z1659 1),Z2557,Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3837,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1110,(R u70 Z1938 70),(R Z2777 u53 53)⟩,⟨⟨Z450,Z3946,Z450,Z450⟩,Z1365,Z2196,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z630 u69 69),Z4020,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1516,Z2341,Z3322⟩,⟨⟨Z905,(R Z4105 u112 112),Z905,Z905⟩,Z1731,(R (R Z2641 u113 113) u123 123),Z3578⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3880,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1153 71),Z1979,Z2813⟩,⟨⟨Z495,(R Z3964 u112 112),Z495,Z495⟩,(R u96 Z1402 96),Z2230,(R u64 Z3057 64)⟩,⟨⟨Z682,Z4038,Z682,Z682⟩,(R u96 Z1561 96),Z2382,Z3376⟩,⟨⟨Z945,Z4123,Z945,Z945⟩,Z1774,Z2658,Z3651⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3908,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1225 57),Z2043,(R u117 Z2847 117)⟩,⟨⟨Z537,Z3982,Z537,Z537⟩,Z1428,Z2257,(R u64 Z3172 64)⟩,⟨⟨Z735,Z4056,Z735,Z735⟩,Z1586,Z2427,Z3437⟩,⟨⟨Z1002,(R Z4141 u112 112),Z1002,Z1002⟩,Z1822,Z2680,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,Z4147,Z1032,Z1032⟩,Z1830,Z2685⟩,⟨⟨(R u71 Z313 71),Z3915,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1269,(R u57 Z2070 57),Z2863⟩,⟨⟨Z554,Z3987,Z554,Z554⟩,Z1451,Z2269,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z787 u112 112),Z4062,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1627 96),Z2450,Z3446⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3789,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1086 70),Z1889,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3933,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1332,(R Z2143 u58 58),(R u57 Z2924 57)⟩,⟨⟨Z607,Z4008,Z607,Z607⟩,Z1491,(R (R Z2328 u105 105) u125 125),(R u64 Z3270 64)⟩,⟨⟨Z873,Z4081,Z873,Z873⟩,Z1693,(R Z2567 u58 58),Z3545⟩⟩,⟨⟨⟨Z163,Z3858,Z163,Z163⟩,(R u7 Z1124 7),(R u70 Z1947 70),(R u117 Z2787 117)⟩,⟨⟨Z472,Z3951,Z472,Z472⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2219 u105 105) u123 123),(R u57 Z3000 57)⟩,⟨⟨(R u6 Z650 6),Z4025,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1522 96),Z2361,Z3333⟩,⟨⟨Z922,Z4111,Z922,Z922⟩,Z1744,(R (R Z2646 u113 113) u123 123),Z3598⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3897,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u96 Z1191 96),(R u71 Z1997 71),(R u117 Z2835 117)⟩,⟨⟨Z506,Z3971,Z506,Z506⟩,(R u96 Z1408 96),Z2236,(R Z3076 u58 58)⟩,⟨⟨(R u7 Z703 7),Z4044,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1566 96),Z2389,Z3385⟩,⟨⟨Z958,Z4129,Z958,Z958⟩,Z1783,Z2663,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1039 117),Z4152,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1842,Z2689⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3919,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1290,(R u57 Z2078 57),Z2898⟩,⟨⟨Z566,Z3994,Z566,Z566⟩,Z1462,Z2276,Z3226⟩,⟨⟨(R u65 Z830 65),Z4067,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u96 Z1637 96) u128 128),(R u57 Z2496 57),Z3498⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3816,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1095 70),(R Z1900 u69 69),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z424,Z3937,Z424,Z424⟩,Z1342,Z2170,(R u57 Z2928 57)⟩,⟨⟨Z616,Z4012,Z616,Z616⟩,(R Z1507 u32 32),Z2333,(R u64 Z3278 64)⟩,⟨⟨Z892,Z4086,Z892,Z892⟩,Z1710,Z2600,Z3566⟩⟩,⟨⟨⟨Z190,Z3863,Z190,Z190⟩,(R u71 Z1139 71),Z1952,Z2792⟩,⟨⟨Z478,Z3957,Z478,Z478⟩,Z1379,Z2223,(R u57 Z3010 57)⟩,⟨⟨(R u70 Z668 70),Z4030,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1545,Z2372,Z3341⟩,⟨⟨Z928,(R Z4115 u112 112),Z928,Z928⟩,Z1754,Z2650,Z3610⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3901,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u96 Z1200 96),(R u71 Z2003 71),Z2839⟩,⟨⟨Z519,Z3975,Z519,Z519⟩,(R u96 Z1412 96),Z2240,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z721 71),Z4048,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1571,Z2401,Z3417⟩,⟨⟨Z975,Z4133,Z975,Z975⟩,Z1794,Z2667,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1051 u69 69),Z4157,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1850,Z2693⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3923 u112 112),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1294 u58 58),Z2117,(R Z2909 u128 128)⟩,⟨⟨Z577,Z3998,Z577,Z577⟩,(R Z1478 u125 125),Z2304,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z849,Z4071,Z849,Z849⟩,(R u1 Z1644 1),Z2541,Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1102 70),(R u6 Z1924 6),Z2766⟩,⟨⟨Z440,Z3943,Z440,Z440⟩,Z1347,Z2192,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z625,Z4016,Z625,Z625⟩,(R u96 Z1511 96),Z2337,Z3319⟩,⟨⟨Z898,Z4102,Z898,Z898⟩,Z1722,Z2619,Z3572⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3874,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u71 Z1148 71),(R u7 Z1971 7),Z2806⟩,⟨⟨Z487,Z3961,Z487,Z487⟩,Z1389,Z2227,(R u57 Z3014 57)⟩,⟨⟨(R u70 Z676 70),Z4034,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1553,(R Z2378 u112 112),Z3372⟩,⟨⟨Z937,Z4120,Z937,Z937⟩,Z1769,Z2655,Z3642⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3905,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1212,Z2019,(R u117 Z2844 117)⟩,⟨⟨Z527,Z3979,Z527,Z527⟩,(R u96 Z1419 96),Z2251,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z729 71),Z4053,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1576,Z2422,Z3427⟩,⟨⟨Z999,Z4138,Z999,Z999⟩,Z1808,Z2677,Z3713⟩⟩⟩,⟨⟨⟨⟨Z35,Z3782,Z35,Z35⟩,⟨(R u6 Z1073 6),Z4165,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1877 u5 5) u53 53),(R u117 Z2729 117)⟩,⟨⟨(R u1 Z370 1),Z3927,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1316 u89 89),(R Z2138 u58 58),(R u57 Z2920 57)⟩,⟨⟨Z590,Z4002,Z590,Z590⟩,Z1486,(R (R Z2323 u105 105) u125 125),(R u64 Z3265 64)⟩,⟨⟨Z860,Z4076,Z860,Z860⟩,(R u65 Z1670 65),Z2560,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3839,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1116 7),(R u70 Z1940 70),(R u117 Z2780 117)⟩,⟨⟨Z451,Z3947,Z451,Z451⟩,(R (R Z1370 u89 89) u123 123),Z2201,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R Z631 u69 69),Z4021,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1517,Z2342,Z3323⟩,⟨⟨Z907,Z4106,Z907,Z907⟩,Z1733,(R (R Z2642 u113 113) u123 123),Z3579⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3881,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1155 71),(R u71 Z1988 71),Z2823⟩,⟨⟨Z500,Z3965,Z500,Z500⟩,Z1403,Z2231,(R u64 Z3058 64)⟩,⟨⟨Z686,Z4039,Z686,Z686⟩,(R u96 Z1562 96),Z2383,Z3378⟩,⟨⟨Z947,(R Z4124 u112 112),Z947,Z947⟩,Z1775,Z2659,Z3652⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3909,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1226 57),Z2049,Z2849⟩,⟨⟨Z549,Z3983,Z549,Z549⟩,Z1434,Z2258,(R u64 Z3173 64)⟩,⟨⟨Z739,Z4057,Z739,Z739⟩,(R u96 Z1616 96),(R Z2430 u112 112),Z3439⟩,⟨⟨Z1003,(R Z4143 u112 112),Z1003,Z1003⟩,Z1823,Z2681,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2228221 ok2228221)
