import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2476098 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 141303956185273) (lf 548899) (lf 548899)) (node (lf 3288703013) (lf 3441021) (lf 3288703013) (lf 3288703013)) (lf 46734412128323) (lf 8523604047)) (node (node (lf 401425) (lf 141304224555201) (lf 401425) (lf 401425)) (node (lf 7084346957107568115856) (lf 11274616849) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12175328513094859710530) (lf 61029942616135)) (node (node (lf 12684861589) (lf 3195179) (lf 12684861589) (lf 12684861589)) (node (lf 94905178124557991190806554) (lf 15704965226) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 62128917192777) (lf 62129722712109)) (node (node (lf 127004935774371) (lf 3539285) (lf 127004935774371) (lf 127004935774371)) (node (lf 140200686117047) (lf 139653681234026) (lf 140200686117047) (lf 140200686117047)) (lf 51133398278171) (lf 8855513644349823500462))) (node (node (node (lf 565253) (lf 1711436586065690684) (lf 565253) (lf 565253)) (node (lf 15906349229) (lf 1187973) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 53332690051153)) (node (node (lf 954848892909928580) (lf 3293443) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11363464596172608782372) (lf 15033171985) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755211) (lf 7584161895)) (node (node (lf 10625756967207516209168) (lf 3506485) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 33539064504349) (lf 109964048269376) (lf 33539064504349) (lf 33539064504349)) (lf 696403) (lf 132507057873069)) (node (node (lf 89464347826477860678582308) (lf 3375457) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1581121) (lf 122060489179290) (lf 132507192107241))) (node (node (node (lf 237573) (lf 69826438225983) (lf 237573) (lf 237573)) (node (lf 12819243183) (lf 14630821978) (lf 12819243183) (lf 12819243183)) (lf 1035941177416278150) (lf 123709890961569)) (node (node (lf 155037179789339) (lf 3162383) (lf 155037179789339) (lf 155037179789339)) (node (lf 4362543157) (lf 102265856147496) (lf 4362543157) (lf 4362543157)) (lf 15906480325) (lf 128108608430249)) (node (node (lf 3422904355) (lf 3547567) (lf 3422904355) (lf 3422904355)) (node (lf 139101174472891) (lf 16644636744) (lf 139101174472891) (lf 139101174472891)) (lf 14564368581) (lf 62129856897103)) (node (node (lf 8560118009301034123428) (lf 3506535) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691323553) (lf 68725718556749) (lf 9445818464107210014896))) (node (node (node (lf 647185) (lf 140203706269886) (lf 647185) (lf 647185)) (node (lf 62126769446957) (lf 1187975) (lf 62126769446957) (lf 62126769446957)) (lf 114912455614601) (lf 7181459523)) (node (node (lf 1946378261) (lf 3391773) (lf 1946378261) (lf 1946378261)) (node (lf 34638710399027) (lf 116560312827956) (lf 34638710399027) (lf 34638710399027)) (lf 14966989007) (lf 109412288176133265261609034)) (node (node (lf 95119098552483) (lf 3490121) (lf 95119098552483) (lf 95119098552483)) (node (lf 9298010295745849426076) (lf 138553095848026) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 794713) (lf 132507192090831)) (node (node (lf 129204227498147) (lf 3482023) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 139103322218701) (lf 2072825)))) (node (node (node (node (lf 1597573) (lf 8389615723) (lf 1597573) (lf 1597573)) (node (lf 7315234853) (lf 3359103) (lf 7315234853) (lf 7315234853)) (lf 5167980613) (lf 123710025195679)) (node (node (lf 1450129) (lf 141303419248833) (lf 1450129) (lf 1450129)) (node (lf 8855301943827363070096) (lf 1490961) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 120410282221763) (lf 108203214755541699262988326)) (node (node (lf 10805829787) (lf 3326251) (lf 10805829787) (lf 10805829787)) (node (lf 105015911211163) (lf 17047142526) (lf 105015911211163) (lf 105015911211163)) (lf 123709085573321) (lf 68726792478797)) (node (node (lf 100617059360931) (lf 3473751) (lf 100617059360931) (lf 100617059360931)) (node (lf 105015911309471) (lf 16913465468) (lf 105015911309471) (lf 105015911309471)) (lf 104576584825608357357961242) (lf 1974385))) (node (node (node (lf 1613957) (lf 1711436585126035516) (lf 1613957) (lf 1613957)) (node (lf 3288719399) (lf 12080685108) (lf 3288719399) (lf 3288719399)) (lf 56630151028807) (lf 12986944728738600517664)) (node (node (lf 466965) (lf 3449251) (lf 466965) (lf 466965)) (node (lf 11363464596172608667668) (lf 15704342545) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315529805) (lf 62129454243881)) (node (node (lf 123708011454621) (lf 3440955) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738221977645) (lf 126456722931776) (lf 35738221977645) (lf 35738221977645)) (lf 680003) (lf 139104396091565)) (node (node (lf 89464347826477860678565896) (lf 3490145) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356228129) (lf 68725987057755) (lf 132507192074417))) (node (node (node (lf 630829) (lf 14093884496544365527102) (lf 630829) (lf 630829)) (node (lf 16040452267) (lf 15436128358) (lf 16040452267) (lf 16040452267)) (lf 57729259987013) (lf 8302034753247350751392)) (node (node (lf 102814874558611) (lf 3293455) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107974313) (lf 119858042454056) (lf 101717107974313) (lf 101717107974313)) (lf 5436465227) (lf 136904835670185)) (node (node (lf 11476983971) (lf 3457347) (lf 11476983971) (lf 11476983971)) (node (lf 139100906021037) (lf 123159530176596) (lf 139100906021037) (lf 139100906021037)) (lf 990910679573102740) (lf 69826438324327)) (node (node (lf 8560118009301034107016) (lf 3441003) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171361) (lf 123709890978005) (lf 9445818463007429755056))) (node (node (node (lf 1433745) (lf 141304359002305) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491191824) (lf 12483354682) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107668971721) (lf 7315677221)) (node (node (lf 4093911069) (lf 3227941) (lf 4093911069) (lf 4093911069)) (node (lf 33539064487963) (lf 128654940913716) (lf 33539064487963) (lf 33539064487963)) (lf 16040714443) (lf 131407546245323)) (node (node (lf 774711505958748292) (lf 3260747) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823350956091) (lf 131956428636256) (lf 69823350956091) (lf 69823350956091)) (lf 5973385289) (lf 132507192058031)) (node (node (lf 129205167055019) (lf 3391859) (lf 129205167055019) (lf 129205167055019)) (lf 5033746499) (lf 9298154428528259072156) (lf 2072757)))) (node (node (node (node (lf 1335443) (lf 8523833435) (lf 1335443) (lf 1335443)) (node (lf 11611234469) (lf 3473791) (lf 11611234469) (lf 11611234469)) (lf 112713432342723) (lf 140202699612319)) (node (node (lf 1220629) (lf 9482770506746634698944) (lf 1220629) (lf 1220629)) (node (lf 1378133375302656034) (lf 12885426193) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 129206509461699) (lf 128108608413863)) (node (node (lf 14966579355) (lf 3211569) (lf 14966579355) (lf 14966579355)) (node (lf 103366643761306) (lf 119859250413626) (lf 103366643761306) (lf 103366643761306)) (lf 132505178579145) (lf 7584194605)) (node (node (lf 6715398561535624495238) (lf 3440987) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833775) (lf 122610379350219) (lf 62129856913457))) (node (node (node (lf 1122313) (lf 141304224653533) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 12483338298) (lf 4228243499) (lf 4228243499)) (lf 6912860231) (lf 123710025212113)) (node (node (lf 729121) (lf 3383707) (lf 729121) (lf 729121)) (node (lf 105015777091751) (lf 2031633) (lf 105015777091751) (lf 105015777091751)) (lf 14027432139) (lf 7047028777)) (node (node (lf 1008911880453062800) (lf 3277119) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 68723839311901) (lf 138551351017536) (lf 68723839311901) (lf 68723839311901)) (lf 51133264076869) (lf 1135037413930401964)) (node (node (lf 101716705222823) (lf 3424613) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238779502624) (lf 51133398294557) (lf 132507057856721))) (node (node (node (lf 1679505) (lf 141304358887615) (lf 1679505) (lf 1679505)) (node (lf 8781505959783715651750) (lf 16107217008) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754491495030974873608) (lf 9445746396616225063072)) (node (node (lf 120407194820755) (lf 3408153) (lf 120407194820755) (lf 120407194820755)) (node (lf 136901614297257) (lf 131952670539816) (lf 136901614297257) (lf 136901614297257)) (lf 5302214727) (lf 1117020816129196200)) (node (node (lf 2751766563) (lf 3342661) (lf 2751766563) (lf 2751766563)) (node (lf 139101174472885) (lf 16644735060) (lf 139101174472885) (lf 139101174472885)) (lf 778311) (lf 69826438324271)) (node (node (lf 58827831877675) (lf 3342701) (lf 58827831877675) (lf 58827831877675)) (lf 141300197695649) (lf 121510733455565) (lf 974899))) (node (node (node (lf 1695879) (lf 141304358904033) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 14630838362) (lf 132503030849709) (lf 132503030849709)) (lf 8560262138234951729288) (lf 7315431461)) (node (node (lf 6241624093) (lf 3309863) (lf 6241624093) (lf 6241624093)) (node (lf 34638576115739) (lf 139650057355316) (lf 34638576115739) (lf 34638576115739)) (lf 8781650092566125297862) (lf 130857723322570)) (node (node (lf 1368103) (lf 3211601) (lf 1368103) (lf 1368103)) (node (lf 1432213955031851054) (lf 128658296356966) (lf 1432213955031851054) (lf 1432213955031851054)) (lf 136903762026697) (lf 131407411994831)) (node (node (lf 1053944579064430763) (lf 3539315) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97322144410151951708749891) (lf 53332690034767) (lf 1040503)))) (node (node (node (node (lf 1089541) (lf 8255135803) (lf 1089541) (lf 1089541)) (node (lf 12685025453) (lf 1106053) (lf 12685025453) (lf 12685025453)) (lf 918844288368394372) (lf 1144037465621381278)) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661834789) (lf 14227767313) (lf 33538661834789) (lf 33538661834789)) (lf 1053955576194228418) (lf 1071984270166769830)) (node (node (lf 4362346525) (lf 3375413) (lf 4362346525) (lf 4362346525)) (node (lf 35738222026797) (lf 131953878499386) (lf 35738222026797) (lf 35738222026797)) (lf 8855378520966094717072) (lf 8389500973)) (node (node (lf 26940786663461) (lf 3342685) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588751548574) (lf 122060556427466) (lf 111225344864161882050265136))) (node (node (node (lf 900799099506311300) (lf 16980353213) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 13422862408) (lf 7449600047) (lf 7449600047)) (lf 127007486189767) (lf 141302345490649)) (node (node (lf 1269787) (lf 3244301) (lf 1269787) (lf 1269787)) (node (lf 104465954168998) (lf 17046683665) (lf 104465954168998) (lf 104465954168998)) (lf 14027432133) (lf 132506789404873)) (node (node (lf 3422855203) (lf 3408193) (lf 3422855203) (lf 3422855203)) (node (lf 95509714816837451367415836) (lf 123158724870216) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 12544182333624451366932) (lf 69826572574827)) (node (node (lf 128105521160357) (lf 3359079) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421857) (lf 68725987057749) (lf 141303419314385))) (node (node (node (lf 1679517) (lf 140754603065534) (lf 1679517) (lf 1679517)) (node (lf 62125695688745) (lf 16912523388) (lf 62125695688745) (lf 62125695688745)) (lf 128106595147973) (lf 811043)) (node (node (lf 981871590655615122) (lf 3162395) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 864792845495992488) (lf 12215287860) (lf 864792845495992488) (lf 864792845495992488)) (lf 7449731143) (lf 61030211084331)) (node (node (lf 3020234789) (lf 3375433) (lf 3020234789) (lf 3020234789)) (node (lf 139100905971869) (lf 126458467762266) (lf 139100905971869) (lf 139100905971869)) (lf 6510288981) (lf 110621361578709332299202606)) (node (node (lf 10994736874783114616866) (lf 3375473) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 139103053766813) (lf 811091))) (node (node (node (lf 927837191354318982) (lf 141304224751841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 106114751766697) (lf 16107233392) (lf 106114751766697) (lf 106114751766697)) (lf 58829979623499) (lf 1603340847549022244)) (node (node (lf 12684861595) (lf 3457321) (lf 12684861595) (lf 12684861595)) (node (lf 94905178124558541550665770) (lf 14228570196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 62128917192783) (lf 130857655943338)) (node (node (lf 1324083581899038754) (lf 3391829) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 106115691405471) (lf 139653412798566) (lf 106115691405471) (lf 106115691405471)) (lf 136354006204616) (lf 140203773452495)) (node (node (lf 3288703019) (lf 3219847) (lf 3288703019) (lf 3288703019)) (lf 111063963566275) (lf 69825498701903) (lf 17249018041))))) (node (node (node (node (node (lf 141841429446660) (lf 136904835801273) (lf 141841429446660) (lf 141841429446660)) (node (lf 4094042157) (lf 3473789) (lf 4094042157) (lf 4094042157)) (lf 5167947843) (lf 12913288357932669026382)) (node (node (lf 663569) (lf 141303956250849) (lf 663569) (lf 663569)) (node (lf 8855234388183685070992) (lf 11275477032) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12175328519692063703115) (lf 61029808365639)) (node (node (lf 14832345237) (lf 3244331) (lf 14832345237) (lf 14832345237)) (node (lf 105016045559979) (lf 16107618416) (lf 105016045559979) (lf 105016045559979)) (lf 101553310987325458780586000) (lf 8389501035)) (node (node (lf 100617059377319) (lf 3359063) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200686117039) (lf 16644964464) (lf 140200686117039) (lf 140200686117039)) (lf 52232909905995) (lf 9372026984762365821102))) (node (node (node (lf 1122437) (lf 1711436586065559612) (lf 1122437) (lf 1122437)) (node (lf 8707709976289488486564) (lf 11274616837) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 4899528771) (lf 53332689952801)) (node (node (lf 954862087519248516) (lf 3326211) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11363464596172608782356) (lf 15033573472) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315497035) (lf 7047274569)) (node (node (lf 106113677910173) (lf 3522869) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860085) (lf 116561118134336) (lf 68723570860085) (lf 68723570860085)) (lf 6107603027) (lf 139104127639757)) (node (node (lf 89464347790445215167578120) (lf 3408225) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356260913) (lf 1810525) (lf 141303419363565))) (node (node (node (lf 368645) (lf 14093884496544902529118) (lf 368645) (lf 368645)) (node (lf 16040468655) (lf 15033171973) (lf 16040468655) (lf 16040468655)) (lf 1035941177349128326) (lf 123709890896033)) (node (node (lf 87421711769747) (lf 3211535) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825639465) (lf 105564391079976) (lf 3825639465) (lf 3825639465)) (lf 15906611405) (lf 136905372803273)) (node (node (lf 6644129827) (lf 3359043) (lf 6644129827) (lf 6644129827)) (node (lf 103916399665325) (lf 138551887888456) (lf 103916399665325) (lf 103916399665325)) (lf 14832804037) (lf 62129856897071)) (node (node (lf 8560081976655523119240) (lf 3342697) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744817) (lf 68725718556701) (lf 8892402629997261095088))) (node (node (node (lf 647215) (lf 141304359002361) (lf 647215) (lf 647215)) (node (lf 62126769446953) (lf 11275395112) (lf 62126769446953) (lf 62126769446953)) (lf 119310502125705) (lf 7047241797)) (node (node (lf 4093878299) (lf 3522845) (lf 4093878299) (lf 4093878299)) (node (lf 34638710399019) (lf 119858847760436) (lf 34638710399019) (lf 34638710399019)) (lf 16040730831) (lf 109412288176133265261609002)) (node (node (lf 99517145063587) (lf 3162443) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808193998979228) (lf 139652607492186) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 729161) (lf 132507192090799)) (node (node (lf 129205167038635) (lf 3506545) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 139103322218653) (lf 2040021)))) (node (node (node (node (lf 1204359) (lf 8389615707) (lf 1204359) (lf 1204359)) (node (lf 7315365933) (lf 3383707) (lf 7315365933) (lf 7315365933)) (lf 5704851525) (lf 140202833862863)) (node (node (lf 1712273) (lf 9482770506747171700960) (lf 1712273) (lf 1712273)) (node (lf 3959857203) (lf 1491089) (lf 3959857203) (lf 3959857203)) (lf 129206375243971) (lf 108203214782563297027211302)) (node (node (lf 12819112095) (lf 3457325) (lf 12819112095) (lf 12819112095)) (node (lf 104466222637226) (lf 105565599039546) (lf 104466222637226) (lf 104466222637226)) (lf 132505178595529) (lf 68726792478765)) (node (node (lf 127005338427555) (lf 3490135) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551866551) (lf 17047683198) (lf 140200551866551) (lf 140200551866551)) (lf 104576584825608357357895706) (lf 62129856946257))) (node (node (node (lf 1122439) (lf 17249050861) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 1490949) (lf 4228259887) (lf 4228259887)) (lf 6912811079) (lf 12986944728738600452128)) (node (node (lf 729109) (lf 3482023) (lf 729109) (lf 729109)) (node (lf 12685090997) (lf 15704662122) (lf 12685090997) (lf 12685090997)) (lf 6241755205) (lf 57731273269289)) (node (node (lf 864779649745649808) (lf 3522875) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35738221977629) (lf 128655746220096) (lf 35738221977629) (lf 35738221977629)) (lf 6107586627) (lf 1135039063399416012)) (node (node (lf 97318121824421) (lf 3514795) (lf 97318121824421) (lf 97318121824421)) (lf 96716463925156082222497824) (lf 53332555816989) (lf 141303419363505))) (node (node (node (lf 9887797121271134814212) (lf 14093884494345342271550) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12819226791) (lf 15704342533) (lf 12819226791) (lf 12819226791)) (lf 48933703852101) (lf 9445746397716005191840)) (node (node (lf 120407060603027) (lf 3326223) (lf 120407060603027) (lf 120407060603027)) (node (lf 136901614297269) (lf 123156577386536) (lf 136901614297269) (lf 136901614297269)) (lf 5436465223) (lf 1117024664621465800)) (node (node (lf 93469629776035) (lf 3178821) (lf 93469629776035) (lf 93469629776035)) (node (lf 139100906021021) (lf 126458065109076) (lf 139100906021021) (lf 139100906021021)) (lf 6376071239) (lf 61030076833871)) (node (node (lf 1400875) (lf 3457387) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 123709890977997) (lf 1007735))) (node (node (node (lf 1695889) (lf 141304358969585) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645356941328) (lf 12886007872) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 8560262142083443769540) (lf 7315726405)) (node (node (lf 6241394717) (lf 3309861) (lf 6241394717) (lf 6241394717)) (node (lf 33539064422427) (lf 131953475846196) (lf 33539064422427) (lf 33539064422427)) (lf 14966972615) (lf 131407546245291)) (node (node (lf 810740302977712260) (lf 3293515) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 69823350956079) (lf 16644833376) (lf 69823350956079) (lf 69823350956079)) (lf 6510288969) (lf 140203907735759)) (node (node (lf 129205167022243) (lf 3424627) (lf 129205167022243) (lf 129205167022243)) (lf 5570617411) (lf 9298167940976408625308) (lf 1745077)))) (node (node (node (node (lf 1597587) (lf 8523833403) (lf 1597587) (lf 1597587)) (node (lf 12684992683) (lf 3506559) (lf 12684992683) (lf 12684992683)) (lf 117111478853827) (lf 1144037465621479630)) (node (node (lf 3557007381) (lf 9482770504547611443392) (lf 3557007381) (lf 3557007381)) (node (lf 1482805) (lf 12886089792) (lf 1482805) (lf 1482805)) (lf 129207314800843) (lf 131407143297191)) (node (node (lf 14966841503) (lf 3309873) (lf 14966841503) (lf 14966841503)) (node (lf 104466155389082) (lf 123157785346106) (lf 104466155389082) (lf 104466155389082)) (lf 132506252353741) (lf 68727060930637)) (node (node (lf 8486285992611741450374) (lf 3490139) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551833759) (lf 122610379350171) (lf 62129856716849))) (node (node (node (lf 4899282953) (lf 141304224522429) (lf 4899282953) (lf 4899282953)) (node (lf 7449468971) (lf 12885426181) (lf 7449468971) (lf 7449468971)) (lf 12027736546106405347394) (lf 141302345490653)) (node (node (lf 3825475605) (lf 3211529) (lf 3825475605) (lf 3825475605)) (node (lf 104465954168998) (lf 2031761) (lf 104465954168998) (lf 104465954168998)) (lf 13758980293) (lf 62129453998121)) (node (node (lf 1335331) (lf 3309887) (lf 1335331) (lf 1335331)) (node (lf 68723570810925) (lf 139650862661696) (lf 68723570810925) (lf 68723570810925)) (lf 51132995510293) (lf 1135039063399170220)) (node (node (lf 97318121824393) (lf 3457381) (lf 97318121824393) (lf 97318121824393)) (lf 11806208975238511067168) (lf 68725718605901) (lf 132507057856689))) (node (node (node (lf 1286277) (lf 141304358756543) (lf 1286277) (lf 1286277)) (node (lf 1450033) (lf 2031621) (lf 1450033) (lf 1450033)) (lf 99135754527523827993837576) (lf 843875)) (node (node (lf 120409073901723) (lf 3424537) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288703145) (lf 16644374568) (lf 106115288703145) (lf 106115288703145)) (lf 6375989323) (lf 1117024664621220008)) (node (node (lf 29140078338083) (lf 3162439) (lf 29140078338083) (lf 29140078338083)) (node (lf 139101174472877) (lf 138552693194836) (lf 139101174472877) (lf 139101174472877)) (lf 974943) (lf 69826438291535)) (node (node (lf 58827831894059) (lf 3285391) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 139103053766869) (lf 1007715))) (node (node (node (lf 1433759) (lf 141304358904001) (lf 1433759) (lf 1433759)) (node (lf 106114751783081) (lf 15033491552) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769480) (lf 1603340847951921220)) (node (node (lf 85837127663781805736280084) (lf 3375401) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638576050203) (lf 12483739706) (lf 34638576050203) (lf 34638576050203)) (lf 1712209) (lf 130857723322538)) (node (node (lf 56627600613411) (lf 3244369) (lf 56627600613411) (lf 56627600613411)) (node (lf 1432213954964701230) (lf 131956831289446) (lf 1432213954964701230) (lf 1432213954964701230)) (lf 136904298930377) (lf 131407411994799)) (node (node (lf 1053944578930204834) (lf 3252619) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13356277955) (lf 69825498701915) (lf 974951)))) (node (node (node (node (lf 73733) (lf 2072701) (lf 73733) (lf 73733)) (node (lf 15906250925) (lf 139269) (lf 15906250925) (lf 15906250925)) (lf 954873085387358340) (lf 1144036915530023070)) (node (node (lf 10182981059645553156100) (lf 3195139) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 33538661834773) (lf 14228267092) (lf 33538661834773) (lf 33538661834773)) (lf 1679437) (lf 127558852591782)) (node (node (lf 6509830173) (lf 3391797) (lf 6509830173) (lf 6509830173)) (node (lf 35738222026781) (lf 16644522042) (lf 35738222026781) (lf 35738222026781)) (lf 8855446076609906966672) (lf 110016824881924623630434348)) (node (node (lf 57727112241189) (lf 3211615) (lf 57727112241189) (lf 57727112241189)) (lf 9371810785588751483038) (lf 122060556427418) (lf 13577312605488510795824))) (node (node (node (lf 237585) (lf 1153060608667254972) (lf 237585) (lf 237585)) (node (lf 91277957943850287122169894) (lf 14227767301) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127007486173379) (lf 123710025113761)) (node (node (lf 50031738724379) (lf 3260685) (lf 50031738724379) (lf 50031738724379)) (node (lf 12752183462) (lf 17046839422) (lf 12752183462) (lf 12752183462)) (lf 14832771277) (lf 132506789404841)) (node (node (lf 6644080675) (lf 3440961) (lf 6644080675) (lf 6644080675)) (node (lf 106115557187765) (lf 126457259802696) (lf 106115557187765) (lf 106115557187765)) (lf 12544200348022960848916) (lf 62129856929871)) (node (node (lf 101716705222793) (lf 3408231) (lf 101716705222793) (lf 101716705222793)) (lf 106115691389105) (lf 53332555767837) (lf 141303419314353))) (node (node (node (lf 1679533) (lf 140754602934462) (lf 1679533) (lf 1679533)) (node (lf 62126769446959) (lf 17046683653) (lf 62126769446959) (lf 62126769446959)) (lf 110514274869385) (lf 7181492323)) (node (node (lf 981886983818403986) (lf 3195163) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1116994424628740264) (lf 102266661453876) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 7449862223) (lf 59930565173291)) (node (node (lf 3557105701) (lf 3408201) (lf 3557105701) (lf 3557105701)) (node (lf 7084401006900703232156) (lf 128657491050586) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 5973385289) (lf 110621361574202983892762670)) (node (node (lf 102816082665643) (lf 3408241) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933327044768) (lf 123709890928845) (lf 811059))) (node (node (node (lf 1187857) (lf 141304224751809) (lf 1187857) (lf 1187857)) (node (lf 132503030833321) (lf 2031751) (lf 132503030833321) (lf 132503030833321)) (lf 58829979639883) (lf 1603340847951675428)) (node (node (lf 14832345243) (lf 3506473) (lf 14832345243) (lf 14832345243)) (node (lf 94905178124558541550665754) (lf 14631223386) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 53331750395977) (lf 1941613)) (node (node (lf 1324114368627269666) (lf 3424597) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 140200686117051) (lf 131957099724906) (lf 140200686117051) (lf 140200686117051)) (lf 136354476007624) (lf 140203773452463)) (node (node (lf 3020251173) (lf 3375485) (lf 3020251173) (lf 3020251173)) (lf 1613893) (lf 6376087631) (lf 16712016089))))) (node (node (node (node (node (lf 1204357) (lf 1153058409375531192) (lf 1204357) (lf 1204357)) (node (lf 7315267629) (lf 3506557) (lf 7315267629) (lf 7315267629)) (lf 5704818755) (lf 123710025195727)) (node (node (lf 1187977) (lf 141303956250817) (lf 1187977) (lf 1187977)) (node (lf 8855301943827497320592) (lf 12080021521) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410416455883) (lf 108203214782563847118798918)) (node (node (lf 14832607389) (lf 3260715) (lf 14832607389) (lf 14832607389)) (node (lf 105016045559963) (lf 2031798) (lf 105016045559963) (lf 105016045559963)) (lf 101553901283135817486237712) (lf 7315742797)) (node (node (lf 127005338443943) (lf 3408215) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200686117023) (lf 138554572243056) (lf 140200686117023) (lf 140200686117023)) (lf 52232909840411) (lf 9372026984762097385646))) (node (node (node (lf 1220741) (lf 14020088513050138345532) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 11275378728) (lf 1433647) (lf 1433647)) (lf 56629748359235) (lf 53332555735073)) (node (node (lf 270357) (lf 3350935) (lf 270357) (lf 270357)) (node (lf 11363446580124630417428) (lf 15435874321) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436448837) (lf 7047274537)) (node (node (lf 123705863954589) (lf 3359035) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570860077) (lf 119859653066816) (lf 68723570860077) (lf 68723570860077)) (lf 5704933443) (lf 139104127639725)) (node (node (lf 89464347826474012186542088) (lf 3440993) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356260897) (lf 53332555817045) (lf 141303419363561))) (node (node (node (lf 368669) (lf 14093884496544902529086) (lf 368669) (lf 368669)) (node (lf 11745452199) (lf 15033475168) (lf 11745452199) (lf 11745452199)) (lf 1646665) (lf 123709622460577)) (node (node (lf 102815008792731) (lf 3244303) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543145) (lf 109962437656616) (lf 4362543145) (lf 4362543145)) (lf 8707854109071898132676) (lf 136905372803241)) (node (node (lf 11208532131) (lf 3391811) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665309) (lf 139651399532616) (lf 103916399665309) (lf 103916399665309)) (lf 121510330671253) (lf 69826572574799)) (node (node (lf 8560118005452542083208) (lf 3359083) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744801) (lf 105180088500219139439820828) (lf 9445818464107209818288))) (node (node (node (lf 148439304618000) (lf 141304359002353) (lf 148439304618000) (lf 148439304618000)) (node (lf 91880723694654925561987088) (lf 12080701492) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107132035269) (lf 7047241765)) (node (node (lf 6241361947) (lf 3178785) (lf 6241361947) (lf 6241361947)) (node (lf 34638710399003) (lf 123157382692916) (lf 34638710399003) (lf 34638710399003)) (lf 13893198023) (lf 109412288167125515646877738)) (node (node (lf 99517413531813) (lf 3195211) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 126458870415456) (lf 1564735) (lf 1564735)) (lf 53332287332425) (lf 140203907735783)) (node (node (lf 102816082649251) (lf 3539313) (lf 102816082649251) (lf 102816082649251)) (lf 5570601027) (lf 8265136760400524181660) (lf 2039989)))) (node (node (node (node (lf 1335431) (lf 8389615675) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651620) (lf 3408255) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5704884293) (lf 140202833862815)) (node (node (lf 10403094675) (lf 9482770506747171700928) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 12482723857) (lf 3557187619) (lf 3557187619)) (lf 129207314784459) (lf 131407277777095)) (node (node (lf 14966595743) (lf 3457327) (lf 14966595743) (lf 14966595743)) (node (lf 104466222637210) (lf 109963645616186) (lf 104466222637210) (lf 104466222637210)) (lf 132506252353743) (lf 8389533805)) (node (node (lf 127005875298467) (lf 3359067) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200551866543) (lf 139654889193596) (lf 140200551866543) (lf 140200551866543)) (lf 104576584816600607743361050) (lf 62129856946225))) (node (node (node (lf 1368199) (lf 17249050845) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 1491077) (lf 7449485359) (lf 7449485359)) (lf 5302181955) (lf 12986944728738332016672)) (node (node (lf 270345) (lf 3514795) (lf 270345) (lf 270345)) (node (lf 12685058213) (lf 16107044881) (lf 12685058213) (lf 12685058213)) (lf 7315497029) (lf 7584161865)) (node (node (lf 1008894837821505680) (lf 3178813) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 68723839311925) (lf 131954281152576) (lf 68723839311925) (lf 68723839311925)) (lf 1744981) (lf 1135039063399415980)) (node (node (lf 101716168335525) (lf 3375461) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238779568176) (lf 51133398294605) (lf 132507191877809))) (node (node (node (lf 1286289) (lf 115457101795695841518534718) (lf 1286289) (lf 1286289)) (node (lf 16040452263) (lf 15704563818) (lf 16040452263) (lf 16040452263)) (lf 57729796874309) (lf 9445746397716005126304)) (node (node (lf 120409073885339) (lf 3227925) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288719529) (lf 126455112319016) (lf 106115288719529) (lf 106115288719529)) (lf 6376005711) (lf 1117024664621465768)) (node (node (lf 1351717) (lf 3195205) (lf 1351717) (lf 1351717)) (node (lf 106115557138605) (lf 128657088397396) (lf 106115557138605) (lf 106115557138605)) (lf 6376022087) (lf 61030076833839)) (node (node (lf 58827026571307) (lf 3506539) (lf 58827026571307) (lf 58827026571307)) (lf 106115557105825) (lf 139103322218715) (lf 974947))) (node (node (node (lf 1302663) (lf 141304358969569) (lf 1302663) (lf 1302663)) (node (lf 97318524526761) (lf 13422878792) (lf 97318524526761) (lf 97318524526761)) (lf 7969930299079227113608) (lf 7315726373)) (node (node (lf 4093878293) (lf 3211559) (lf 4093878293) (lf 4093878293)) (node (lf 67624059232283) (lf 16644472884) (lf 67624059232283) (lf 67624059232283)) (lf 16040714439) (lf 130307900137643)) (node (node (lf 810742502000967812) (lf 3342667) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 69823216705583) (lf 138553498501216) (lf 69823216705583) (lf 69823216705583)) (lf 123709622493385) (lf 140203907735727)) (node (node (lf 837765199746654370) (lf 3473779) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644359235) (lf 1826911) (lf 138555109834932)))) (node (node (node (node (lf 1597603) (lf 8255266907) (lf 1597603) (lf 1597603)) (node (lf 15906218155) (lf 3539327) (lf 15906218155) (lf 15906218155)) (lf 117111747289283) (lf 1008928926708908190)) (node (node (lf 5704491029) (lf 9482761497348356702400) (lf 5704491029) (lf 5704491029)) (node (lf 33538930286643) (lf 13422362641) (lf 33538930286643) (lf 33538930286643)) (lf 129207314768067) (lf 130857454854342)) (node (node (lf 999903581619609754) (lf 3162419) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1548349) (lf 126456320278586) (lf 1548349) (lf 1548349)) (lf 132506252353737) (lf 68727060930605)) (node (node (lf 8486322024707362447494) (lf 3539291) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 7084410014100092207262) (lf 121510733373595) (lf 13577312605488510992464))) (node (node (node (lf 9740205152083120300036) (lf 16980484317) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 4228243495) (lf 12885991488) (lf 4228243495) (lf 4228243495)) (lf 113812943986883) (lf 123710025212065)) (node (node (lf 5973155861) (lf 3178765) (lf 5973155861) (lf 5973155861)) (node (lf 12752191671) (lf 16912449553) (lf 12752191671) (lf 12752191671)) (lf 14832738507) (lf 13282160193960348811304)) (node (node (lf 2617548835) (lf 3350935) (lf 2617548835) (lf 2617548835)) (node (lf 68723570810909) (lf 116561655005256) (lf 68723570810909) (lf 68723570810909)) (lf 12544200349672429731908) (lf 1957999)) (node (node (lf 128104984289447) (lf 3506533) (lf 128104984289447) (lf 128104984289447)) (lf 11806208974138999439392) (lf 68725718605853) (lf 141303419347153))) (node (node (node (lf 1417349) (lf 140203773386943) (lf 1417349) (lf 1417349)) (node (lf 26941189365801) (lf 2031749) (lf 26941189365801) (lf 26941189365801)) (lf 99135754527527676485877768) (lf 876643)) (node (node (lf 120409073868947) (lf 3490073) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184565) (lf 138549740404776) (lf 136902151184565) (lf 136902151184565)) (lf 7449731147) (lf 1925227)) (node (node (lf 3557072931) (lf 3211591) (lf 3557072931) (lf 3557072931)) (node (lf 139101174472861) (lf 139652204838996) (lf 139101174472861) (lf 139101174472861)) (lf 12618104422856315781190) (lf 69826438291503)) (node (node (lf 58827831861283) (lf 3309935) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 121510733455517) (lf 1007699))) (node (node (node (lf 1695903) (lf 141304358772929) (lf 1695903) (lf 1695903)) (node (lf 132503030849705) (lf 15436144742) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443753096) (lf 1603340847951921188)) (node (node (lf 10805813403) (lf 3408169) (lf 10805813403) (lf 10805813403)) (node (lf 32439015923739) (lf 12886392896) (lf 32439015923739) (lf 32439015923739)) (lf 53331750412361) (lf 1071986469458493610)) (node (node (lf 56628003282983) (lf 3342673) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115691405495) (lf 16644882534) (lf 106115691405495) (lf 106115691405495)) (lf 123159866671304) (lf 140203773485263)) (node (node (lf 1053944579064422562) (lf 3449251) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624713411) (lf 6510338127) (lf 17249018089)))) (node (node (node (node (lf 172037) (lf 68726792364093) (lf 172037) (lf 172037)) (node (lf 12684992677) (lf 1187845) (lf 12684992677) (lf 12684992677)) (lf 954875284410613892) (lf 1843297)) (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (node (lf 29140480991253) (lf 14630469649) (lf 29140480991253) (lf 29140480991253)) (lf 5436448843) (lf 130857387475110)) (node (node (lf 53330676293661) (lf 3424565) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311931) (lf 138550948364346) (lf 68723839311931) (lf 68723839311931)) (lf 8855446076609906933904) (lf 139104396091627)) (node (node (lf 31339370061861) (lf 3318163) (lf 31339370061861) (lf 31339370061861)) (lf 9371810785588483047582) (lf 999920078253801626) (lf 13577312605488242360368))) (node (node (node (lf 368657) (lf 2089087) (lf 368657) (lf 368657)) (node (lf 11879702699) (lf 14228168788) (lf 11879702699) (lf 11879702699)) (lf 927851487757353094) (lf 141302345490593)) (node (node (lf 155035032059931) (lf 3293453) (lf 155035032059931) (lf 155035032059931)) (node (lf 1515577) (lf 98967321215016) (lf 1515577) (lf 1515577)) (lf 15906513101) (lf 136904835915977)) (node (node (lf 2886000675) (lf 3473729) (lf 2886000675) (lf 2886000675)) (node (lf 106115557187757) (lf 128656283091016) (lf 106115557187757) (lf 106115557187757)) (lf 12544200349672429617172) (lf 62129856929839)) (node (node (lf 128105521225897) (lf 3424615) (lf 128105521225897) (lf 128105521225897)) (lf 106115691389089) (lf 68725987057741) (lf 132506789224625))) (node (node (node (lf 918828892453732484) (lf 1153061708313116862) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 35737416605737) (lf 17046741118) (lf 35737416605737) (lf 35737416605737)) (lf 119311039013063) (lf 6913024067)) (node (node (lf 1286173) (lf 3244315) (lf 1286173) (lf 1286173)) (node (lf 1116998273120764072) (lf 105565196386356) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 14027448523) (lf 59930564976683)) (node (node (lf 3557138469) (lf 3424585) (lf 3557138469) (lf 3557138469)) (node (lf 9298023808194401697964) (lf 131956025983066) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 729173) (lf 132507192090855)) (node (node (lf 129204361732267) (lf 3441009) (lf 129204361732267) (lf 129204361732267)) (lf 9445602263833815416992) (lf 139103322218709) (lf 679987))) (node (node (node (lf 139273) (lf 141304224686305) (lf 139273) (lf 139273)) (node (lf 132504104607917) (lf 16912539772) (lf 132504104607917) (lf 132504104607917)) (lf 58829979607107) (lf 1892455)) (node (node (lf 12684894365) (lf 3522857) (lf 12684894365) (lf 12684894365)) (node (lf 94905178124558541550600218) (lf 15033876576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 62127843418185) (lf 7584194667)) (node (node (lf 96218610196643) (lf 3473749) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115691372719) (lf 16644915306) (lf 106115691372719) (lf 106115691372719)) (lf 1794139) (lf 9372026984762366017742)) (node (node (lf 4094009387) (lf 3391869) (lf 4094009387) (lf 4094009387)) (lf 46734143692867) (lf 8523604059) (lf 16712016057))))) (node (node (node (node (node (lf 1335429) (lf 8523849851) (lf 1335429) (lf 1335429)) (node (lf 4094009381) (lf 3539325) (lf 4094009381) (lf 4094009381)) (lf 46734412161093) (lf 140202833862875)) (node (node (lf 1319057) (lf 141303956119745) (lf 1319057) (lf 1319057)) (node (lf 8855301943827497287824) (lf 12080783412) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129206509478091) (lf 108203214782563847118798886)) (node (node (lf 8117414157133615939732) (lf 3309867) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399583387) (lf 16912924796) (lf 103916399583387) (lf 103916399583387)) (lf 101553901350691461298487312) (lf 7315742765)) (node (node (lf 127005875314855) (lf 3424599) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911309487) (lf 139654083887216) (lf 105015911309487) (lf 105015911309487)) (lf 104576584825608357357961290) (lf 9372022478413690945710))) (node (node (node (lf 1351813) (lf 14020088513050138345532) (lf 1351813) (lf 1351813)) (node (lf 3288719403) (lf 12080021509) (lf 3288719403) (lf 3288719403)) (lf 5302198343) (lf 12986944728738600517712)) (node (node (lf 172041) (lf 3416479) (lf 172041) (lf 172041)) (node (lf 11363464594523139899412) (lf 15436226662) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241787981) (lf 62129454243913)) (node (node (lf 123708011454623) (lf 3391803) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570860061) (lf 123158187999296) (lf 68723570860061) (lf 68723570860061)) (lf 745555) (lf 139104396091597)) (node (node (lf 89464347826477860678582280) (lf 3473761) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356228145) (lf 53332555817037) (lf 132507192074449))) (node (node (node (lf 630813) (lf 14093884496544902398014) (lf 630813) (lf 630813)) (node (lf 12819226795) (lf 15435874309) (lf 12819226795) (lf 12819226795)) (lf 44535120453701) (lf 9445746397716005191888)) (node (node (lf 120407194837147) (lf 3260687) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115288719541) (lf 116559507521576) (lf 106115288719541) (lf 106115288719541)) (lf 1695823) (lf 132506789159081)) (node (node (lf 11476967587) (lf 3424579) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021045) (lf 119860995244116) (lf 139100906021045) (lf 139100906021045)) (lf 14295802005) (lf 69826572574767)) (node (node (lf 8560118009301034123400) (lf 3391851) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557171377) (lf 105181121531399715726917660) (lf 9445818464106941382832))) (node (node (node (lf 1302673) (lf 141304359002337) (lf 1302673) (lf 1302673)) (node (lf 91882494582086001678942224) (lf 1491079) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107668906181) (lf 7315677253)) (node (node (lf 2214830101) (lf 3178789) (lf 2214830101) (lf 2214830101)) (node (lf 33539064487979) (lf 126455917625396) (lf 33539064487979) (lf 33539064487979)) (lf 14966972619) (lf 109412288176132714901618730)) (node (node (lf 6641602578041397330052) (lf 3244363) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356244527) (lf 128657893703776) (lf 35738356244527) (lf 35738356244527)) (lf 6510288981) (lf 132507192058063)) (node (node (lf 129204361715875) (lf 3359091) (lf 129204361715875) (lf 129204361715875)) (lf 6644342851) (lf 9298167940976811278492) (lf 2072789)))) (node (node (node (node (lf 1597575) (lf 8523833451) (lf 1597575) (lf 1597575)) (node (lf 11879686315) (lf 3441023) (lf 11879686315) (lf 11879686315)) (lf 97926090784102505085681668) (lf 140202699612367)) (node (node (lf 10335977619) (lf 9482770506747171569856) (lf 10335977619) (lf 10335977619)) (node (lf 3959840803) (lf 12483436602) (lf 3959840803) (lf 3959840803)) (lf 120410416439491) (lf 131407277777063)) (node (node (lf 12819095707) (lf 3178801) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844155546) (lf 116560715481146) (lf 855787295844155546) (lf 855787295844155546)) (lf 123709085556937) (lf 7584194637)) (node (node (lf 127005875364007) (lf 3391835) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866527) (lf 104576584825607806998102042) (lf 62129856913489))) (node (node (node (lf 1630343) (lf 17249050813) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 12482723845) (lf 3154468903) (lf 3154468903)) (lf 6912794691) (lf 12986944727638820388896)) (node (node (lf 466977) (lf 3547567) (lf 466977) (lf 466977)) (node (lf 846777897163456660) (lf 16107315312) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315628109) (lf 7584161833)) (node (node (lf 1008911880453079184) (lf 3277117) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 68723839311917) (lf 16644571200) (lf 68723839311917) (lf 68723839311917)) (lf 51132995624981) (lf 1080994218401956012)) (node (node (lf 128104447402149) (lf 3391845) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238779568160) (lf 68725718605909) (lf 141303419347177))) (node (node (node (lf 1417361) (lf 141304358887647) (lf 1417361) (lf 1417361)) (node (lf 16040583343) (lf 16107044869) (lf 16040583343) (lf 16040583343)) (lf 99135754527527676485877828) (lf 9445746397715736690848)) (node (node (lf 102815008776339) (lf 3375385) (lf 102815008776339) (lf 102815008776339)) (node (lf 136902151184567) (lf 128654135607336) (lf 136902151184567) (lf 136902151184567)) (lf 7449747535) (lf 1080992019110232232)) (node (node (lf 29139809902627) (lf 3227973) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557138589) (lf 131955623329876) (lf 106115557138589) (lf 106115557138589)) (lf 778323) (lf 69826438324303)) (node (node (lf 32438613270563) (lf 3539307) (lf 32438613270563) (lf 32438613270563)) (lf 106115288670369) (lf 123709890977949) (lf 974931))) (node (node (node (lf 1433735) (lf 141304358969537) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 14228185172) (lf 106114751783085) (lf 106114751783085)) (lf 8560226109437932765320) (lf 7046996005)) (node (node (lf 6241361941) (lf 3227943) (lf 6241361941) (lf 6241361941)) (node (lf 34638576115755) (lf 138550545711156) (lf 34638576115755) (lf 34638576115755)) (lf 16040845519) (lf 131407411765419)) (node (node (lf 810742502202318980) (lf 3178833) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1432179870104240174) (lf 139653010145376) (lf 1432179870104240174) (lf 1432179870104240174)) (lf 136904298930389) (lf 140203773485287)) (node (node (lf 1053937981860438178) (lf 3506547) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644392003) (lf 6510338139) (lf 8523800679)))) (node (node (node (node (lf 873787397950718084) (lf 8255266875) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879686309) (lf 1105925) (lf 11879686309) (lf 11879686309)) (lf 117111747322053) (lf 1144037465621479582)) (node (node (lf 5704687637) (lf 3162371) (lf 5704687637) (lf 5704687637)) (node (lf 31339638579237) (lf 13422960712) (lf 31339638579237) (lf 31339638579237)) (lf 981897982156300482) (lf 130857454854310)) (node (node (lf 1318945) (lf 3195187) (lf 1318945) (lf 1318945)) (node (lf 35738222026805) (lf 128655343566906) (lf 35738222026805) (lf 35738222026805)) (lf 8265082710607389065360) (lf 8389501005)) (node (node (lf 1384489) (lf 3277149) (lf 1384489) (lf 1384489)) (lf 9371810785588751548590) (lf 122610245001371) (lf 13577312605488510992432))) (node (node (node (lf 756683911430455428) (lf 16980484285) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449468967) (lf 13422362629) (lf 7449468967) (lf 7449468967)) (lf 127007083520195) (lf 123710025179345)) (node (node (lf 10330573028833030733832) (lf 3195149) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 12349530278) (lf 16912621692) (lf 12349530278) (lf 12349530278)) (lf 15906480331) (lf 136905372803303)) (node (node (lf 2885984291) (lf 3375425) (lf 2885984291) (lf 2885984291)) (node (lf 95507501207548606221221916) (lf 119860189937736) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 12544200349672429731860) (lf 62129856929895)) (node (node (lf 128105521160359) (lf 3539301) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421873) (lf 53332555767885) (lf 132507057660081))) (node (node (node (lf 1417373) (lf 140754603065566) (lf 1417373) (lf 1417373)) (node (lf 35737416622121) (lf 16912449541) (lf 35737416622121) (lf 35737416622121)) (lf 99135754527527676485861384) (lf 811075)) (node (node (lf 837756402579759250) (lf 3522841) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136902151184553) (lf 139649252048936) (lf 136902151184553) (lf 136902151184553)) (lf 6375989319) (lf 61030211084363)) (node (node (lf 29140078370853) (lf 3342663) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100905971885) (lf 123159932829786) (lf 139100905971885) (lf 139100905971885)) (lf 1777753) (lf 110620845065368920025317422)) (node (node (lf 10994520702001000833058) (lf 3342703) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 139103053766861) (lf 1007667))) (node (node (node (lf 1695919) (lf 141304224751857) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 15704580202) (lf 132504104607919) (lf 132504104607919)) (lf 1663051) (lf 1603338648525766692)) (node (node (lf 10537361557) (lf 3424553) (lf 10537361557) (lf 10537361557)) (node (lf 94902964506261946789871642) (lf 13423263816) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 62127843434569) (lf 129758144315562)) (node (node (lf 56628003266595) (lf 3375445) (lf 56628003266595) (lf 56628003266595)) (node (lf 106115691405487) (lf 138553901154406) (lf 106115691405487) (lf 106115691405487)) (lf 136354476007636) (lf 140203773485231)) (node (node (lf 1417261) (lf 3187075) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 8523620447) (lf 17249018073)))) (node (node (node (node (lf 303109) (lf 1711436586065690716) (lf 303109) (lf 303109)) (node (lf 15906218149) (lf 1089553) (lf 15906218149) (lf 15906218149)) (lf 954875284611965060) (lf 53332690051161)) (node (node (lf 810733704834072708) (lf 3227907) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33538930286629) (lf 14630920282) (lf 33538930286629) (lf 33538930286629)) (lf 5167996997) (lf 1908841)) (node (node (lf 6510092321) (lf 3473717) (lf 6510092321) (lf 6510092321)) (node (lf 33539064504365) (lf 139650460008506) (lf 33539064504365) (lf 33539064504365)) (lf 8855446076609772716176) (lf 132507057873101)) (node (node (lf 89462576903014139050622984) (lf 3342687) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371806279240076607646) (lf 120960977551514) (lf 13577312604388730732592))) (node (node (node (lf 630801) (lf 69827243532351) (lf 630801) (lf 630801)) (node (lf 11879702695) (lf 14630469637) (lf 11879702695) (lf 11879702695)) (lf 1035937878814244998) (lf 141302345474265)) (node (node (lf 155037179543579) (lf 3326221) (lf 155037179543579) (lf 155037179543579)) (node (lf 35737953542185) (lf 12215189544) (lf 35737953542185) (lf 35737953542185)) (lf 14832738501) (lf 136904835915945)) (node (node (lf 3422871587) (lf 3522881) (lf 3422871587) (lf 3422871587)) (node (lf 106115557187741) (lf 131954818023496) (lf 106115557187741) (lf 106115557187741)) (lf 14832836821) (lf 69826572574823)) (node (node (lf 6789194545579406164104) (lf 3457383) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744825) (lf 68725987057693) (lf 9445818464107210014928))) (node (node (node (lf 385041) (lf 1153061708313116862) (lf 385041) (lf 385041)) (node (lf 62125695672361) (lf 1105937) (lf 62125695672361) (lf 62125695672361)) (lf 128107132035271) (lf 6913024035)) (node (node (lf 2214830107) (lf 3277083) (lf 2214830107) (lf 2214830107)) (node (lf 1531963) (lf 109963242962996) (lf 1531963) (lf 1531963)) (lf 14027448519) (lf 61030076801099)) (node (node (lf 88253503491431971867082756) (lf 3457353) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298023808194401697948) (lf 16644784218) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 6510288969) (lf 140203907735787)) (node (node (lf 102815948431523) (lf 3457393) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 123709890928797) (lf 13651140118577370775602))) (node (node (node (lf 270353) (lf 141304224686273) (lf 270353) (lf 270353)) (node (lf 132504104607913) (lf 17046757502) (lf 132504104607913) (lf 132504104607913)) (lf 12175256455500821782594) (lf 57731273482311)) (node (node (lf 14832378013) (lf 3162411) (lf 14832378013) (lf 14832378013)) (node (lf 94905178115550791936065562) (lf 15436529766) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 62128917192781) (lf 68727060930667)) (node (node (lf 100616656707747) (lf 3490133) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115691372703) (lf 138554169589866) (lf 106115691372703) (lf 106115691372703)) (lf 52233044189259) (lf 9372026984762366017710)) (node (node (lf 7315234859) (lf 3416479) (lf 7315234859) (lf 7315234859)) (lf 4899512387) (lf 69825364451407) (lf 16711884985))))))
set_option maxRecDepth 524288 in
private def p2476098 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32443f28c27144d326e00f801d0fd2289c1458c9a9943155426c8842993f1d144214c9d916228244234c9b99220a9264cc6050926167264bc3470619325616882b4992702c4057801f003a294c3f08a570fca289c648832d0551324649088ad12fe323e6458c30991b1f945134c8b804200746434c89861a28ba643c5210a71321616582b491f30c7441148ab915623e2641c7df1232282c4f34c81849a0aea63fc021003a1f8c3f08a3b14ae31f62dc853c98f71d9442c4c7993fe27f263bcc47123130ae010801d185531d61bd8bac98e7229c4dd4c71858e0ad2637c27f07b931b616882b698d712542d04c698b92166a633c84518cb230c3aa8064924722bc4914c6385ae09fc0e34c6186a6017262fc2c9056d317629c8c5b915a25fa62cc53918af26cc4f0897c98ab0a94629c97f18a326ac4904c4f92b631364ff8978989719dc624cbf3123d311e5058a08988b16a44114c4388521a12620c6530ced30fe4068a56987b0d9415d48ef93e623ba61dc0bd103202fa61cc2f9186f22c44924c35858e0ada4b0c8ad12c130ce218855509b61a12618c7e3147530be4c389f5141d30b63f985270bf610c42aa4c2b8a4614e2614c2cb056d24164e98904984f0a2c19182a0984b282c4dc4c23881619da610c6530ce9307e40a85230fbd307611381d69837258c4fb894a980f13b46034c198ef613b403c4c1783d61be260ac6550dfa1b8a609c1810d7e1a6a608c75d0df1303e32a87030dc1303632a870317521b84605c9fb1813282c4e24c07849e01e2602c86b10ad300e32a86e6980312dc10a805c97fb05c40a54bf98e6e2d925fbc4b70b3d0c0e1818b6710122e9e5d38b6c97af076c1874bd58ed62ede4328856976b025c57249bf93c226fa5cdcb9b00050c0e5da830316dd2ed65fc8b6d17aa2edc0f481eb03c62a8c5398a4510222f5c5ab84950926123400b807900ba03542ec8c0286072a8c5db8bd503c629145fc8b6d176a0d2c02e84b50606218c5b54bb597ee2ed45db8bd503c62a8c52284b500ba03ec1864bf997aa2edc0f481eb03c62a8c5398a45100e202c5b78b57092a124c246801700f2017460080d5071e04141864bf798022db45db8bd503d207ac5518a73148a0c0c5fb8bfd164e2fe45b4886516de20445ab84950926005c03c80d518070c34089859a98032f545db81e903d62a8c5398a45100e202c5b78b57092a2fb400b8bff81aa166a5fec303176e2f5437781e9154629cc5fe8b6d100e202c5b78b5706f62fb44304bfd976e2f540f481eb154629cc522886916de20445ab84950926005c03c80d517f70de41864303976e2f5437786ed03d22fec5b6883b06062f5c42c8b6e97f72a8c539880710162dbc5ab8bed10ad2fe65fb83a10f122edc5fc830917f62db4448880b10a6166c5ab4bfb8f120e845fb8bf90fc22ed44494bf9976e2f5437781e9154629cc1868bf90fc2224c430811109ce01e25fccb6d1122202c430859716ad2fde5db8bd50dde07a45518a7306062f5c5b7882f10c22db45f6880b16ad2fd6202867297e722ac4d94bf18816156c29a4bdd97ce260a5e1c15517852f565db81e903c62a8c5398a4517ba2f545b7880710222db45ab80d3019a01e45d9805d0de2175c277859897ab2f745db81e903c62a8c5398a45174e2db44058b5701a603345f68bd500ba16645f1c4c30de12f765398aa317c62f742d08b5710222dbc4058b6d061a0e3c5ea885710561bc25eecbb703d2078c5ee8b5710222dbc5da8be306192fbe42a830c97bb2a8c5398a450b3e2fb45b7880716da2f742ec805c97c72edc0f48aa314e60c1c5f18b6f174e2db44058b570b422fb6308860f00f12fae3af88589137226c0014be9914e25e429b4be7916225da5f2c09705452f0e001815d17852f8e5db830703c62a8c522880710222db45ab834b00ba2f762eb859e979b175c02e4bb7976e0c445398aa3179a2dbc5ee8bd50df21bcc5db8a4517b62db44058b57092601e45f0c38d06252f765e68b6f176e0e3c1894bdb86962eca5e6cbb7154629144038b6d179a0c445ebc80716da0d2c5eb4bcd8dee2ecc1a58310976f2a8c5398a45176e03e45e680d317b22f545b7880717ae2db45d986f697b31bcc37c8221096e01725e6cbb701f22a8c5228b5717b2202c5e64bb7954629cc5228bb701a603341858bdb0de61be45d9849316da01e44038bdc976f2d5c4088bb716dd2f7e125814a97bb0e345b74bdb821e2a8c5398a45049e01e43ba84e916de1bdc403881116da2d5c0668bb297b32d5c4058b6d10222dbc37b8aa3148a0c1407c834900ba121c5ec811116d6218c42d4bd996ae20445b78aa314e601e43bb86f297af2a8c522880710222db45ab8349091a01725eac7770eea01e25e9c8c317a3012c5e7c89d116d2f365d98b6c97971cdc34348979132225c0014bc9892a1bda5e3c099178b000c5e1c04b112e27dc45a4bbd977a23025e0c21506152efe4318858977b27dc4b74bbb916210ac5dcc9b90d092ede1858bb587162bf25d9c7250e4601725d8c493175f183c2cc4bad86760c325d5c70d17530cb44104ba78fc22daa5d2c40b16712e8e3f98684974310d45cfc48f07f12e76416885a9737019444d89f911852e664618064972f22a45004b9587ea1bc25c9c1810d352e465ba86a117052e3e5a8855916d5) (ReplayFast.packedGroup 6 0x215a6cdc2cf1515226644c88c100c936660c6869c9b2f063434d4d958932168249fc5210a6d22be457893e9b2712642cf4d918e921a126c7c7390fe235726c6c5210b7214dc66c88269b1706643cb4d89904e2e5e5cb89b09b0f14043ca4d858a021e7a6c1c089010a0b440e44d818e921a1a6bfc2c707b935f620486729af714a444b4d798e06209a6bbc8090e0620826bac5bb1ae714945e24d718caa1c142068672913b1cec5e9489b913a101444d4d6f823a2f4e5e980649adb081c10083b49ad7337c2274bb9885614043ca89d914161fcc5dc46e78dce1b8c251847e9ad3024c1514d67812e321a6b2c17911da358e44e889a915322a46b0c7e11565357e1c582ba9abb17dc4214d5b812e0aa26acc187057522d645a804a9aaf0af45f248a99152355654d8d538fc62aca6a8c37b07b1353e1c08d47830e347a454cd4715462adc2dc8aab10121c0c55987e5150e207c50088a912f6155c6a6c5211a97025c29b4d49881619ca6a3cd470fee2aca6a3cab70aae2aac0448ab30fc61f943fd857315362a1c6898a97155e1954381840b0a421ab404b8d4598b219ca6a1c42b0aa93506381881e9a7f281462d85369a7b0cb44114d3b881619cc62b85349a7301943ab88c9133a275269bc1d103aa16242c380bb08fa11e45e24d358f9a056c6978d33989219d2698c369109134be3e88d2d812e056c16182a492c727dc4b1435f87ea12cc20e435d86be015c1ae4d2b8ca619545ba875d16f934a615282a7057a0c541ee4d27859a34960c381c698c30d546304d238ed234860c586969a3f0b341594d1d8252178c3254d1b90ae216c1c28c069a33130c02e85e30e61345e25f841c9a1b343435686af158934563b487c69a27013c028808b0e621f22688c6b11689343e1618033016d343659f86b115a1342e6848b3b0d622b32684c6a30d4a2b125e6c5d91799341e27484dd0f8d271641389fb116227144f386e10b061f7a682c38310bf1db442f4d038702216a680c4390d2933fe35c869699fb05c40d24cfb84fe0f5267cc7c904861efa4afc9e112bd33de0b8869c99eb1c0c5254cf3935a1cfc4588a09109933c640f8cef988e27ea676cc7d0d1124c634f86bd126133ae3af8c0498ef31dc4214ce9916228246654ce58bee332c65ccc2f0aa9261e4fa898699672f742aa49839416260a647cbe71085323613181a898fb30944d64c6f8d3e1adc498cc41148d01060208a5286df01941b788c713a624c261fc42b0d0930c606a808e924b133465948fd85a631ba465c021003a31f2452c065114a232a020cc31145601043f28a2711fa0af41608a3319a228bc3f08c3e808301045158cb9057a30c46468a3319a228bc64788b1124a3392673c365199533963f28a270fc20a2c15a8a5706ca338e19182fa99c30bb44214cdf9372282c4ac4cb9986223f2657c36502e20ae261dc5270bde162247eca2b0fca289c47e8a33059e334451787e3051628ec6578c53191523f63f28a27003e00743f187e11476295c47e8c8a97db0d9415a4a5b86ca3212496c97913fe268a48dccb912b923f64bf832d115a248415448f78fde1d4c42148d981aa0c4a467c8af11f90ce64fa88f685db311c4d640af9982208a020c0af119e28ac6188a5301722fb45198c3b11b222644968c8d01722fb451987d70086010400f801d003602dc46888d3114e22a448d893b054a289c6428365075e0c541768a2f0672286c4038a5a919f233c5294c418042007c6204cdd8e4e1f2266bc3750619329e3938ca699130e0463848cf815e30c451588cf06ca32145138c89194a28ca660cb97123932261b280b90582330418a82e51911233e51580af1862233c15e8cd714b632345198cdb87020ad266ccb9712f5335e0578a2b1862233c15e87f1191a28cc6688a2f191e22c44f387e5144e0b0c1458a230fc60adc51d81870a42291c32987de99ab1cfc669c6530d0933363298688991f25dc6474c8d85823232467c0b9003a006c05b88d1114e246c3f28a2719820c544678ccd14b5233e00d801d016e1f945138cc111a2229c48d801f119e28cc1678cd1145e0ba41524cd186ea0ad2667c1870d2d333650d8a2f05d232ba50dc38b0619233e00d801d016e233c4588a0911a622a449d8a1b0765332e2fb8cc98fe2211a50dc04114361fc442388450c0217f41168c7e986315746188a52998f1de442b4c5f830e317a662c8431987311c4d04cc1803e007400d80b7055232fe65888d0997b06d41ea4cbb849601e265cc8a9134932de4bf8823115a28125f3cbe7141132d665889389967133c4214cb193fe246a657c01f003a1f941528a26995b311c4224cab92b626be4ff89ae994f1ca402e48d593562352651c73f1089324e4fb88d89923211c26d884498ff019405f88c311b727e446d40af817202bc0588a2b192628cc63f8bed97da0e041ba8a5b102628ba5f6ca1d142e324452b880b101a201c51f8a2f14b60c4c651885b057609145f64c91943a285c64d8a2f1026205c40c8a5b149628fc434885910b61ddc5f64c3b808230ea63fca33145632445218ca706ca0e0452d87f10bee294c4238a09116225dc63f4ca98e1a1a846104c9d993a2462653ca331456294c652c2cf0569328e15a83cb0619326e1a0830c9923010450d861d0242239444c88d9017a294c64d8a57003e)) (q (ReplayFast.packedGroup 6 0x3a565658b6916de2c4c131836907593a4e21e84df09da1f0a748c24903dd3a3e2f085e300b93a362fa862d099615521adc05900b60d6a745c5010e6e1a9c37f87949d1315646d54e87962e0c745954e85897a145a69dc6531a7527a64f487de995732ac2294cbb805a32ea741c76d1d030e3442c4e7f84ea1db43e34e7d961e2c345898b111cf715942918db09cf30e4c42d4e7785162bca60fc40b183e19cc5f989ec9ce3056c7388dda9ceb29ec03c4e738ca619545b84c7388561a8c3ef8c730d0923064fb88c09ce331241504e6f87ea126263ec68518fa19ca6e1c7df1b861552736c86110ae0dec44a4e6b85160a82734c53518ae19da4bcc9ff12f2352a71ec7f31c79399e350840b089e313c29a4e658d4219d2731c5371cc302943144e5f8c523966052893e9cab218c42b4e238646382650088269413388c5044d41901235026ddc8071ab936e6403881e9b6f27f44ff89a31b7536ce131879e97771a8433949b39c122aea31fc03308a9179e04b8a0518b624fa026c5e7154e1fcc458808b010a013402885a30fc21f8c55b85eb13662aec5dd863f0fea220c55786a11c9210842158db6977726cc55d86530fca2a1c3f18a9b0fe6022c04480870c9e155c3fd8573152e025c21586a3127e25dc50589b90d0a335439a8db89367194c3f18a9b0a421fcc045808710da193c42b88a90ae636cc39a875f152e25dc55786ad1775179e02680510bce1f8472a495d831a0aea2f3c9b30bce022c0428a2100a217244ae8a970ae611cc23a8437083929862ae853492bb22c44ae85e713be2aec2e68ab7100e172454d85211366022c044804f14c201ac02885a3088a156c72c875d155e3976386840b1cb7207c66c853492f727d44bd4e598d2a10f424a86f10e66220c3e349df90da395a4d9c5e70b461a7c35b86bd155e2a5c4ef8ab70e1a396455185c9153614842ad840b0a6a25ec4be89f513c228044d986730fa6207a72cc9df00a2013430e8e5493bf1af454b86b712ba179c45885a30b9a174c5518a9b0abe1484205853512f227fc4d189df10c6395e3b7885693bf2abc55d85f71b9925762f385a31556277c34f86bf0d6e1af45418aaf152e195437e895d0b9a174c5518a9b0abe148469d49b198ae19ca4aec6fd0caa2adc404869f0bce168c40f8a0113fa27d44ff89b112ba268c339840b15361724551855f0a02372c019855108a9277e454804d00a21f8472b89df1106395272bc8b10116021c02680510c9e39563f185ea93bf277c729c7e31535277e55587e1156e2abc37f8051101201342d1852d0bd6207c436888714062aec54989e10e72277c5458da71506394613186af0f2d393e356881f172e19d2726c9f51361234e4fa88d29c8b39145084e4b87ee16826ecc6530d4a3762724c8070e1a33546fc881e9c8f27d44ae4e45937e1a12721c80f10893906329870d1a9138b639a86f29c5327fc7164e17823e18ba2f3c8b10116021c02680511c2e179c2f285e91c522aca71fc8650eca215a71ec5550d0a26264df89889c77022c04487350e921f1438e8aaa8bcf1f9c2f34e39823e0eba71bc11f0765372e2af8dca9b8b372442145e79c2e2a7c458808b010e013402885a30bce193c6e28ab29c5f022c04486fb0e061f0c3ae8aaa9b8b38bc2938ab71016013c028888310da2abc3998abb0e1a17f440f89fb1416263450485871086369423b8dc49c6b00cc0d24e338e6a1bc2718c365056538be3f88ab310da2aea716c9fd103d38ae4f089de9c5321e43274e2788563896280844e9c47282c628c9a11b7525fe4bf8c51054538861b488449c2f385c0268051156615bc3f085e89c3f1bf470c4e1d8e7e10ac70dccb91085386632a8674918b23140324e17809a014429f85e49c2b21a468149a9935626a2709c8090dfe207a708c01301aa3652707cc0b0dc53836386867291632acc3f188b09c1715846dd4dfd9bfa18a2704ca8b1c0f21bc04480870702381616783da9c070c544114e01901a0c8c41148f9901a23e26ffc38b10b137f64c189a09bf72aac3af87c49bf330944fd4df7940e37d649182a09be71e546f8ca091bdf282c4ec4ded8f0a1bc26f5ccef104537a667788429bcf0dd45474de58c52208c6f1cc791345378639b8ddf8cb61a12456c8ad135137763cb873510b10e961d286289bb7056c6104dd982b619da6ebc08b011221dc6eac6b70f8d36964078da49ba730944bb4dd18ace36ea6e7c097054937362b28dcb8a02189a639cc7313d1372650789bd93ea26f26e3c15b054231246114dc58e6a1bc455548ad9b0a22b44f14dc3930a27fc4f448a792f2229c4d1862897bb1fcc290842b081615545ee85349b43022c042806b14c201445108443083a11ba458cab31536370c2ae85ed0b46014402687e50fc22a1c55b85eb0bd2025c303893f157625dc3f88807116228246d08a8a9b872a6c2d18dc2996732cc49f4dc38fca2a1c15e855d012e24fc4bf88ad12422a2c16782d115262a0c6e0c7e1156e0cb46dfc15b055136f63f28a869b77047c3144db98f8e2aba6dbc473152d36d613187969b67155c045808710da15cc3268a970b4636c620585349b5f1cd43e14dad8c0e19326d5c5210a6936a62f786269b4f022404282d11a49369639c88429b470bb433a4d8f901e363a6d0c2b51b3f0d944234d9d8e6a) (ReplayFast.packedGroup 6 0x13e008824503da013c0054a2197ba288464d881e94cf22c42e88a66993720841918ae50b522b8a5eec80b101a2c4253fc283043629f610786f294f726342d489ea94f30fd420a8a6a94ef203453ac70d103d29ce2b08b6a804b0094014854894e30c8c406870d14d233044104a6f80b2035a536c02f005a1a72535c6f1149a1cca0b3c14702cd29a60ad8c2694cf16442ea8a4d00b928865108b111016207a532c28b14c70afc0ad82a094bf12541fc4a4d8de2085437c4a41823e0b141da41678422059a510cb130b522c4250cc1591841285e3528e70941715646c649ff8ab62f724fcc6a119a9005e528801693e728f44f949f1946a27c24f7ca2d13dd27b652c89ec93d729144f549e994aa27a24f3ca5d13cd278652689e093a728e44e949ab945226aa4ceca491339264e5128992931f28c44c7498d948226324fbc375193501e651080789317287c4c5402b804600aa49ac019126927d60138e84806f008c01b4039804600e201ac07d006901e650c8078801f003c03c400d801a01e2005c00b00f1005e53c801693e729bc00b49f194d6005a4f7ca67002d27b653e801693d729cc00b49e994f6005a4f3ca7f002d278653b801693a729b400b49ab94ca005a4ceca75002d264e5318016931f29a400b498d94e2005a4c5ca5f002d01be037801680db01b400b402f805e005a016c02d002d00ae0158016926b285c00b407180e2005a025c9350095000e49a8002921324d44844065933a0192450c99d114125ae4ce896a9177274c45d48a393a6228a4b4c9d312d1227e4f9889e91d327cc47448cd93e62332148c9f9052125964fc8964920327e448048c793ee231a47fc9f711fd24564fa891491c327d4470494993fe27a2471c9ff11c503ce4ff80f2928f27fc4c7492793fe249a486ca0b1219232650588c89283282c4c648bf928222fa495c9411255235e4a088d6928b26ac4c949439356262a1f8c9e107e108ee4f0823a841b278410647df93e21f7a48bc9ef0fbd24564f587de921b279c3ef490b93da1f7a1f8c94907e1238e4a283f091c3251c1f848c992860fc2148c9170521231e48a82908477243411d420d92160832079c8e101e522fe47180f280cb232403248bb918e0192025c8bf009522e645c804a914722ec02540039146000a450c8a10005227e44f8002938b20244e24d37902e34da724c6a11c91307e32a8c1e9dc31fc47704dc78d62371a727c70d1c9d31f63298c7c9a771a8c69d4c338fe630ca749c02f1d253a663e88e989c831a9c7204dc1857e370268dc02f1a3530364048c0c9b771fc46dd4cd58fde3352698c8131a61344e0448d129d4f1a847534ddb8d4a376a68ec8811a3930660178c1884d3020413442678102099a135c08104d5048603f81208137007404d4265810209920afc01f02bd103e010840e8a07020c28145078106141a282c0830a0900d600d80349da3201c5d44c0f9012303a742c2111da1369e0458e849a2f1afc6d34c1d8052345a28ec08b0a39110e0178442887b00bc21e443f805e10fa220c02f0881106e014841a8a3f022c28f45178116145a28dc08b0a3514660458518813f009404f40a1804a0282141c08905050a060448280850f0224143428981120a22095c087025504be043812e806f00ac01b4131810e04c201cc02b007107e60fc8c1c825b021c0964c07805e301a0cac02d03290646016819081470094051428581120a120b7c02702dd064e0168192883b00a420e44198052106220fc029083d05b6013816c82d3009c0b4416b804e05aa0b3c02702cd3aee0438eba9cdf12cc737435f80520d7a793c11f05820eba792c1050bd63c8e02d83629e43124c2cc4f1f89261bda78ec5790c8d3c6e6f888449e33124c3784f1789de13843e34f158f82138c3e44f1389261dc43784f11892613c24e5c9e113953c3e6238da49e1b258c23f4f0b8dda167a784c2a1123b27d448e4ef58bfa2d1a4e3c9ff138d230e07a83d6916f201c77c874f00ca230c4fc88b71dea1c2c384804a9e0f076c1284f0582220c32781c71f0e420172780c1e306153bfe24386f09dfb08540f74efb8c1621726efc42b1bbd3be62df8ef7866a208a77ac821103e0cd419985bd00953bce049833505453bc607782a2917b012c4ce88bc9ddf17f4776c5270aa93bae3ec86729dd32024773c6ff10413b962d48b468c8b19143e44ee38f8212f43e34ee18a0237cc6dd4edf821a0f6a76ecc7913093abe75787949db704a41ec4ed9900e208276bc265179f012c5e789109dab012c20788b9129f27cc4a7494d93f22532769ceb715f13b460a3816c9d9f05241854ecd9be21e5a765c80b1d9316a440f49fd93fe27f44104ec78ede2182762c73510c13b0e3a48842977b14145de80649d8307ac1854ebf862a0f5275ec25302e206fa75dc10901ea04b275cc1170c5937be1fd84f308d926e66f789b89d6f0b346684eb58a4e2d1a759c8890a2a1f1a758c7971d5f2084756cc7913b51cb6189830b01f22f62395c72b00b61cb2755c8091829230613280651182243a4a9c9f712a53aa633a867b0cae103a753c6530fde1cfc3434ea5830e0aca751c8451d430da457a4e9f8fe22c2274ec7f116f11cbe02c80570e5d0e662f78ae2872f0e6403983969d3728044d285bf104603a43144e998fae1f6c74bce451089))) (q (q (ReplayFast.packedGroup 6 0x10f27cfc25917a53e5e18b8f269f2b09643ce42558c260b7c12a87e31f271f9c5c44f8186da2f4a7bdc159063209740e88fa49eeb227c48181d899ab0da418b8ccb12f328544578f26919b233445c4957810601fc31642559eea0d944ab825515822b6c58e8b1b16222c4c2f78b0f0ab2148c2d28e550e6a0ba466a8815162e33ac3b78b19162a1abc4bc8e3d085e10c45468a2f13761a1c7b9c17502e62e6a66acb13161e156458885230b4a25e472a82e916222c4c2f78b0f0ab216944d18f731cee385466a4f73961e2c442918b130b4a3e52174c6530caa2c543b78b1684ab09547bf82e916be17bc5b542e985d2206440b8b611ef62d6a174cf81051614847b985ef15920ba45b04f7385162db45658f731ca9095612a8819102e2d845ad8b5f1ef739541278775153e0e4c57d4a9f953e003c005800d1319095612a8b8f16a22dac5768b5f1ef62b4a12ac2551efb15742b08b4898a3000c4a8425584aa2b1c5a38ae116a6149c1458e5518a2243448c8a6516460e0457c4c518ca619545a5876f16990956290825515922b8c5b0828b05d33954174890d12322994592838115f50ba6329865516b21dbc5ad42558a423df42d28f93157a289c5428aef1caa3e7c12a8c4d128e14d42c485870816103420280bb15b23e8c70a855515ba260c6284255950a289c2d28521130a268c2aa86270c52132c7cb897712fa316c4a085890b0e02ec1f4849d122e0a3c17482f51ac6227c5cc89671172120412a81591f493e7e329865515ce1dbc5744f97814a14da7c9c5a50a420a2c7bd8ad51caa3e543298655159a1dbc5674f7d8a422db45658ae51caa0a2c7b9cf730fbe248c5328b2707022bf27b9c6530caa3df24abcf6f12ae3e7c7c98b8f1716211c5078a0d142625ec4c389a916d62d7c293855516a2251c61585a50a6e161c29a86270c52039c1f4849f0816020c7d18fa1157a39f6145894892af3dbc5898b0f163e28bc56d8b110b4a15647b9884712ae148c5078c4d128e261c73e8e89127e16242c38445080a02647d54f939f3a3dbc7cf85211f262d8c5ab8a3f153a2b2457188470ab2056c50682c31f153e4e2ae85211f262bc455e8ae5144e2a1442385a5141e2834509897b130e251c4d48535127e15542c386290816103420280e71f453e4e7c9884716de3dec56b4f93851614845078a0d12f6261c48a8947185615547c985a50b0e13447c74f759eea216c7cb4fb19282302469b86e29f2f3dbc7cb8b13161e2c7c5178a8d15b62c442d28f730a461fc42ac8957189a251c73e8535127e16242c38445080a02647d589431426211c42184d504723de67bc80bc9f5715547d08949017a0a347d4c89f11b9255e5878b130ab21fc458885231ee616945468985134628342aa86270c52211c42184cb0472229445d895712ea237c7d58589132225ec73e85351f521114206873f0a093eae06f80bc9f532c3c58885231626169473e8535088a10142194f979f2e3eac7d68fa91f5f1fc45784fad8fe22d527d4cfa90fe215645b74fab8fe22d8a7d4c7f116de2b5c2d28d4d13023e9e4918d2e9f4b1c1c1064f979f3e3e5c3f08aee9f4726bc2688fa112920a3c44f8f9112ce22e435284810e0e28627d0c6530cb23e427cfc81310322d8a7cbcf971f3b1f845a94f979f1a3e5c7cdc7e115a93e5e2ae8f969f3325245064f979ede3dec7c9c7e116d93dee29185a51f2626144d185550c4e010416180830996056c2918f970cae19647c789771302250449185890b0e39ac05d849d1ef53e3e32c86570ca614d42058f8e9f2f148c1458f95922e316c6a64f938b4a31346a64f9189a23e3e219800312ad3e363f08b609f170a2c6268cb112920a9473586570cb2026418f8f89912e22d47c3c5b71f0b103429a4f83913e259a7bac85b1ee93e061cc8ae49eff2d242f78b469efb2d943b78b669eeb2e3c7b78b8b1ee62d445b58ad316be2e2457685a51eea283c4bd8d4c9eeb2c6c3f88c9d165e0a2c2d2815b15622acc52a8f75057a025c1528c53127d3dde32b8f769ef70c7c5e24f758fe2148c2d2815b0586211c7bd89a5134624744a38f751cd53dee423836d0516189c3148925022e2e641eb8965062a3184735849b1232250448685870cae19542404c9d86d232745324f7991b62e627bbc65917353dd6172858894cb0c5c5324f73902620445884f7190263d0a7b7cf6f0bee17f45ab4f6f96de17bc5b14f439e862bca7b6cb6b0b522d7a7b5c4e109d611ca7b4cac30d5e2cb27b3c1eb0e593d965298b6b15622e0c314862702363d8e27f84f917a53d863818b009ebf2dbc2d48b629ebb0924126814a9eb7062c34e4f5983d63c0c3794f579e061bc27aac07709ce1be452681ec9ea71ae434a4f51901a202458b4f4f89d6139c1fc451d89c214727a6c11f0c553d2e27584429e93202c4048b5a9b03196c3f78d809e8f2d9c2d48b5a9e8b1fbc57f4f439d42211a79ccf391e831c0c5c04f3f960636945804f3d8e6e1b8279dc11101ad3ce67988b809e6f39cc79ac7030ce53cce4f08f318caa19ca797c70d0e062dea31fc5010c7d3cb627787850c2f01cc30c46138c2e01d43094f2b80e201b430c4f298f4a1ebc3784e85901a201c58f4e7196d615ac5a04e0b882e11b25fccbf916cd36361628abe99ab2c4c7058b0a99372b4c58d8a7115d9) (ReplayFast.packedGroup 6 0xa2c12a832305be3a1483790871502288c2fb8847141a31e44938e011df2208417d82f90b7a07fc82c508b801a264a843c2df1d0a0b0c8435089801a27a2843d08720061f8c841500385160c8c801508399d215f414583231c0216f455885f7108e283c506891d124e3f1484150878586421a801cef9140227ec48e8c372005421e54c8a3b0afa0a2c1918ef318fe211c5078a0d123a31e44939081a1023802779cef919823bca63fc5f905160c8c84289fb186e311c17d82f918fe2112842c5f905160c8c70088210b7a30e45e88b9920d221145078a0d123a249c841d06105f530e61458c38a1030bec2de9060a0df414c837907f958e1f8c569507d940a41ee4d4862889f716f427d506fa0a60b7c12a8e85058641ba83ccb97104141de13e87c8a0eb1d245ba507389ea18b2837d06b20de41c63f18a98a0df419c83746db8db60762837c9291402283c02085f710860c8c41086fb06d20db42be88b720de1f8c57c8b23169a0b3c838506f86da22ec5cc88df20dd41c639a84c711ee1d145a58b4f0d6e1a543df86f1100a12c422e8516a0df38042de832310423be41458bd103fe4002835d06b20db419c500506b9562419c0208a0f0646208470085bd1df20db42fb8dbb116e2df438c8a0f10861cd449486fb0afa0a2c45188df0de6072c8005065829e2f120bdc17b034141867e990599146415646f80bea0a7095482a8b6f20a62b5a82ac25505be3a1482a9061159615f483282c31542290c145832320d24164422506985160c8c11982f91252419e48e8a68a0cb2b2c5508a430afa0b0c145832320c6324482cca0f141a247463c8927201e3f4c70082fb0b82416464988b4a0c70a2c19188bb1132237c8318e01104217042e188b518733f4c0ff8c391231418e1458a0113f6247461b905905f541862dc8e0119d333a44fd505b81320a9a82cd00f017d415616f82551d0a0da482a905915962bf4161905aa0bf26fc485505b964e0b3c565828b0646416c2ab880514e22da436186b716722d9482ec6531b8d416e1458323012e0a8c48c89211246316c50388210a4224343338538994318046504cb98c0232e447b50598b723804500897b20af15646a6505595a62dac829c2c320a316e47008a01123a0a2c1918be4a04717e4811425584aa2bbc3f08aeca09f22d42028896a09b2ba439c8aeaa097025405b50498bee2b92200c095116a10046b1504792ca2e6244dcba7121a19dc147889a974f196432b8d6284ab09545d34ff18a42243275ccb690e722d9a12ac28b1fe2095456a8b8d05863ae45988369202d41167f289d1208714946b14eb9812e0a2c1618b891d720a8c48c8c471026332c1b28ca5160d189649088d518b6247c4af8bf3012e159c019840b205e343c31284569d73056c18f8321062a025c161856710260a2c15289191242311c62d89a91996204c52b8ab506ca0db45839027059e17e44928eb907ad410634b903f829207b2482c89f11ba02fa12acff104aa2414409903e920b241481f5017862e405a81fc7e1171540f64bf893ea0772fcc33a5035817e0bea482c7e115a60b0c482500b8e722df27c5c40b0a7124163f089051f162b4a7fac07d010206a27c5c52d206a0db45c78ab314aa14b47c585f710861cd480588f70e8a1d3c5ba8b8316fa1c74378848d18c220ec2ec80a31fe9402e0ad8ab114a60a2c4629037123214844868659201540e629c890d0caa1964329866302f61d5c12f81a0a06f0a2c6e750358a5a2e3c7c58ccaa0670bec818c0b90b3540be20586b10a6a1f64611502d845a08dc0d04f8b9562294c50685211f1540ae41d859b20530c5405c82faa04f22645cc88b51fca103429e49058fc22b4c2fb8904880314942008534920b15f44828847204b0da45975023924a189a482cb2f141e24747e9900f05163f1450a88af141a249c1b48317075a0bec17c8e6b04ae04dc05f88dd11be227c48286618cc20762810c2fb18fe0be280fc40b0cf5407639f8b28a0372cac39c8b2ca033102c29e46618a4a198448a5017812e3c9c65a82a2a02b078437950138a422452808c2c11585403e1458321201b0264151500b8cae227a7f8cff120133fec5c45007821a0f62802c00f001600b2801c2a301c20bea800c0bf05fd3ffe4808b989ffb00cc22b4ffb8fce2d427fcc70f09fe1e527fbc17105753fd641a8bcd0de21bcc2ca849503c2023c5364ff382b619ea7f8c7e10fc62d4a7f7c2cf160d31fe1198c7e92f30c5c4bc88469fdb139c7374fe999963fa417d4feb8eba1a527f4c92b14293f9e5b2873f16d13e2e0ad8f8a9fcb16ec2db8bd09fa70a2c7e942e58b4a148c14582c3012e27444bb89811282248c2c482e505453f8e1618c55812e31544e84fe18a4a225a6a5c5b709f527462b38d4a85d71b94175858a8e371c6c02589d09fbf140439c87949fbb2a945e94fdb8a5625227ecc4f30c4d3f5e2d384fb89f6189a7d9cad31f662e0a7eac26307593f4e18f8fd182ae0a827e7c1a9034e04d40bd4fcd84c629027e5c2630f393f265bd850116793f1e4b188b49f8b007400f82a49f871cd434a4fc19252264469b82f89cc725ec4d48e629f7f3eec5a48fbd8ab62ce27ddc5590abe2cd27dcc8af14293ede27a8bd29f6b10ac71e4fb384c60afc1d64fab8cb61d247d2c9491f4728344214fa189da)) (q (ReplayFast.packedGroup 6 0xa2c8538923140e380441085c10b861c543008f809d2b25e45a48157016631fc5b6832315962a84521828b214e0c8c40989191246311c50388431c0220843a285c10b861c547c04c7f95962a84409828b05be21ec43b8b2716d20da418b82bf1d2a24de49d8939126e24744938c471fa639ac17c8c91108a053c1198b990e723f8a4bcc157102602cc4bc8c7f21062b1c2dc8e01140227ec5028987188e26a4665881306d22b0c4428ad10bee210c6e687350e7e2b1456686bd21421a52801c501158931fe4bc81570166420c8018813212a0c8c1459081108e42a463f4ef39982380263fc2c32082204c1458ef3212a28ec63f5081858641041458ef30646283c506891d18f2249c8519080a0070c8c145836920062c8c854c5b91c02280448e90a785862f92801c8850bee400a852ccc10545410654c85b9012e159c8205003858641b4409828b05863bcc1b683231c0220842de85b90b5228ec54c8b4f0dfe1c547c088bd0e8a241c4218a0f141a24744938c2720c2400a722c7530852391447b50a3803a007c1534f6381063d8a80bc98312b1400e17f814f03b134b6160901692f317dc69680b302ae2b5443d8ac306d2204c4bc4d2d82ae02cc84187e116a634b45988369057e405a696cd2d200542862108559213f14842aa4d2d941e24741458d2ca00717dc409884706ca2c1c80182b4a13b25ec4e843ed87da10ca84dc369108d42667eb8bd2a12f3cec2cf50838fc6055a835c4e509313bc67788598a0070b3c43d8b0682af055c56982c31562294c5b58ad310260a2c8018b5f1eda4254700836d140227ec502891d1282311c4d48c271fa6053c84b5003902641ac801881320d6420a0abcad30586055c7c98ad316a20a2c507891d012e056c15250218b564082847c65516f940e62af85011b9603ac316502181761622800c5890942163a0abcf9302ad3d9601984529de304442cf49d5831e1a7218fc0f7011a027a172c28b1de1055e0ab8b6a839f0a2c810415782ae073c5698b511026211c1728b5e839f17cc5af415781663d942fb8ad316a20b0c409884706d20db4421857d0516159c2dd80971712294c5588b2f10fe2e0c3a28b99118a019446d8fe511de275418f81571fa6247c48c8921115630dc62d900114a6073c82190389de30c8477850859fca2e62828c4af17a13f8e48081d89ecb15f405985f715a62d441618813108e0da41b688430516159c04b90411712294c597887f17061d1412a88db1eca0c7c0ab8fd31fc624648218c37039e0bfc02280be9ecb294c1618567012e41047b289a512f62474822814f054935a614583211ad1405e1459016a083020c03f807d0c5e02dc46989a4a05f072c3795027864a20840ff82f894431f8c570425586da2e62106c4f5084e115209dc2cf15b102ce09d825505be3a1457880b315c21f8c10649978e322862200c3691c71083609d8aec82f7211c1b68823103e189c811832509522f4a059cae50b722af4576856715b202cc5078a0d142639344bd8c791352208c40f9049062a0c94193899681672af40bd8ae5144228045018a051352332c2dc8567204625ec72682c515ba0af45428a2706ca0db45cc85f7080218a419281170166056438c83db0a6e094c82181cf041928865728aed144241244234ce98962145a0bdcae515da05ec67490269c730c7471c502795ca2af4576817b0b72208c40f8315064a0c9c2b39049108e283c5098e4d12f626a456c8997944e2a142dc862709522f444b88629022e23e456e82cf07ae0df41bf8ee5098e29dc4cb85049dcb2a1c005800f001a26aa0bdc5b9150a2af41b2836d06d22b6456e82cf1442280450189fb140a39344bd8339188e26a42b39023118a2264477896f0bee18a44218627022e0f5c1ed831504a6100402481590e3240bc1068505039e1abc39f817a880316e42b3862902362a148118b99144e2f4438b8b9917a222642b39027081a10045d381510cf128861b48add15b20b3c1b683650b722a1451382df1046207c18a8325064e1bec1eb83d5022e159c38b8bd1173217e431489a1188e210c47b87350e9e1d145738ae915d61adc379827d04ee41024cbd02f08161c5c0a88d730a6904ee12a899702762b5c1618ad71ebe423a09dc99704aa04ec5658ac90b523804500897b20fe148c4e8413b858604ea1f7c5b91dc904ee4cb828b04aa0c8c16f8e8514422b2c5408a23159216a42f990951c020db450089fb123a25046238e6b10862b4c09d87e3158d04ee29189150b0e04ec1f74a21932e09545108b5716d64144829c7e3169141461458fc5864616bc8294a21932e0b7c12a8e851f8a400c84a8a3f153a288448c8923188e281c84288469443425454e8a3f20060a2c19182df18fe211c5068c79124e288470082fb095e41827e2d0510fc60db4145832316be16a47008a0113f6281448e8941188e26a47e28e6b1fa6053c55890979de629cc2f990230c4e2e645e88d63093a14ac2c350958b5217cc700909399de211a828d051168e16a4847d06d1c01414e7008a01123a2f921f7c4d507de2e6a4cbd053132e423a848c7e316a9423e5aa87e3171542362fa8b98a0df194c3528676932f414c8378996a10f0a2c1918e01104212bc61c85c501ca03bc17d82a3123a24a24cbcb490fc62daa2e2c5c51146265a837d0530afa) (q (ReplayFast.packedGroup 6 0x2894541881b100a1f8c34f82b3158e05c43868821140239344de8ea7159a1af40c7868f158a102c339865521d22b3a090c8910166048464d454f81ca1712090c2c314e20482224c54f121904862248121155a293c47282c30646204c1458bcf140227ec48e8c37188e309c7e982f9108a32440a78233118a019444f89070cc12f3e19188130516380441085c10b8630e45e88a69123230dc62382f9108a32441198b9891cb0b0c30e906d155a293c40985fd210d04865568a4f08920c8c409828b0c3a0db41b48bcf0aae15bc2b98b4f167e429c04b860120ca248444c8a0111aa23947008d0f0b860482224d0f90aae15bc2b990fb0646204c1458a4f155a2d3c59f82c3214e025c29090650066247c48c8921121a280450788ab1306316c42388430aaa14e41b683690d0613642248fcea1fb1c3441050f9a1f243ee1618a70a1f3204c5e78847141e419e1619066979f2ab4527881306ca0db41b48b03165a0b3c44388050fc61a7c1598b4f02e20b0c0ad832314d2247c49188ab140e06847008821040a09a42e185c1179d43de48c90a6a1eb1c343ca4c9b91222e0c16182df193543ce4098e01218243c62e185c11f013e6e4fd89410b0d24de4958a069123224449b8f9aa1df14e4876cc5b122d43ae12d83ac97cb0b045f24a598a422b1a49bc89114b21f8449b8b84a06f11641f98418926f18043f18b530586148452b8ab510260a2c81b8919188e24dc486503782b640da859c6af1c3d29664488a590fc22e148598b30a0cb148404b82c3051625ec48e89150a720a946b48fd3080e0f9c83250d787ee139421e50b3857e42ca52cc89101661f8481286af14ae2ad4409828b0fc62d4c52c8a0f141a393448e90d121d6195c32c82c321ad43ae3f18b530a42252252ccab714b2221c40982df108e210c6d28365160e1cd439f8b7f059e2ddc159818f21d329fc1ed83d502520d841098bd89c3f056c70f50e798a614e2872c8431b4a1cfc5b850258fc22e12448c89115a524de86f8f7691370bb46d24891913622445c18b8910260a2c059893716821acc81250e397e6242a812c5ed0bfa2d7c2e687e716a2148478e84f3204a2df439c86550dfa242c7158794a04b40942cc50e1810602043ce50df90260db4867c74710893fd60ad8ff49a3b393433a49379682056c3598ab114a6204c14587e716a214842058937141e393448e891521a23fcc82d86570cb21c445e249379682156c2908ab114a6204c145884710860db439a873f0e8a2e645ba90cf08422e9c6e148b1a1be021c04588b10ca1226e49b889110260a2c059889b17122acc52a85ed0bfa2d7c2e687e716a2056c2908d1d0586025c1528919121a19543298b7d16ea166c2cc8493091a1254630883b17661ba407a80cb018e19344f4845d1eb6003268ec15b1566295468e86470a1e3184161809710760a945d9891916fa195448650df810e022c32750dd8cb6252244dcb8311362e2286dc50321b3012c4ba505b85160c8482d50d79fa6403c5e250d1881a1c3c7f9489b90260a2c161889b21a2211a44dc2c310260a2c44d884321a3283c506897b123a3f4c6b490d0a1ab1954869c6fd0ce543465588a5305861f9c5a880970aba353429082a50a7225240a783e709562f1244dcab114a60b0c409828b0e8a1f9c12a8b51012e1abc0ad82a5123e24645f985211135433e3698694a167204c1b48fd51f72211a812c493091a1462448c0b3112224da7d9c2bf165d24de5c1881305160b0c8128ab1165e3ecc18b89369fab0c5c7ea50af827a0762830c0970a713ece59783171f6522464408b88816702cc8308af115ca42cc85788910bee221456e836910262b9455e8847219b28544578400a197157c21590c98d0a1f642aa4401858a10020cec3af033a0ec2448d06115e22b942fb8890a18f430485b88b50b7a1c4c40f50b78b7e0c9c4114891a0c22bc457290b3215e02cc40d8891216e2baa862c25f0f3d430e4d28e9b09f622d2860c32521771c5441050b7a176204c85b8846a17f18a472cc97b1cb1362e753870d1b16308285ec3fb1d1142ee1b290b9994a2b6285bca0d18f229dc2dc8a209cbf25ec4d48e5ea16b378c40f4fcf9132231448788ef1f9e09a61348205064a2082859d06115e22b940598aef215e21ec43b8aeb0bee2af456e826306d2204c5728847216328544578e37858a38da857d06115d942b63888796a157197c0b98686a1530fd42598418a12325345e881591d5141860ab8ad720c20b0c84850a39bc618aa848cad717162dbc5348923140e38042dc9090a14341f4700506182ae2e343f09060a12b15645aa508394ca42066588939148141a64578a40a0c7155480bd017089d41860ab8b8aa08313fc25687949d2b148c29a4c7f823a03bc31449798ca62de20abc0b31026055c4bc8a4315422b2c63f8b6d1d2a22145938369057e1f8c5a49041192221148349062a0830afc191828b141e283448e8c79124e403c70082fb0b5e17048304e9592f202cc0ab8c7f16da2b2c5508a4310262da474a87e31692410464888450e8e418e191828b0586429c4918a071c0216bc831504196920c8c5508a430516283463c89271c020bec81386db8b5e17042e190588287050c36d4fe3923a0a8a74ac0b302ae25e463f8b6916da2b2c8418b491d2a0c8c5508a431026) (ReplayFast.packedGroup 6 0x45fe2918536a2fb0ecc07483aca2f7219c42b44a7894a129c6d55179a2ee0ebc07580e7127d45de07880ed127d45d60aa904291cb18044725173830a45c61398250a2df181c42d516d8bde372a8b5c18306fa0ae28b4c1e90de538864098e20a2cf31e440f8c4d1292199c29a5165900e34f28b1c38118f54576011802722b945863058bd4a2bf183403c515d84fe07228adcfe111ce057a8acc6570cb2225a312c15b0c4a0a9202ac0550046009c0e281c9047e0a12873c40b18460a943ec90e6a2af002400380050d6e1b144ce8dd913254556455915384c606828a8c69f0012001c002888710da220c51a8a5d002e201c310870d1752292450086bf229f443c4c95149a292005a8a6c6570cb22f128a5c5c117894526310899ca28f10ac5d1c65b174545160ad86af04c6440c49d83aca287156408f88a71a994506205815b1cd144fe35e843ca27b0dec437885aa27742d46e551399b9626944d1898718f215543ea881ea26f3dcc3445135821e1682899c5ed10b544c63868016a13b4274500505d8012001c00286b70d8a1b0c4ce899320ba28e2897c40d209d44b648689faa257139c2cf5129821e0e527b8c5f71ee1350e3f98d4297471cdc5d151278e320cbc4144e1982ba3862892c05900ae1cc24c4c9890d11448e3618474a24310bc2188b9a86b30d5c1ac805ca23f14842ae9060a23b03342cf497f8a42157404b897f0a71446e28a8472a2330fcc22151178a2a194288ac30d04260c4a889c1090c914446117813d03ad443e19682bf02b6440a886c6af0caa1ce4339910b9ca244264d789daa20f19548718e1ea123140c8488970a20b0cc408c83b4a1b7208440f8331065e129c86d51039c9a2474880c67521ff1f6c15050fd821a04aa87dc38b061543e624f840ea1ef438c33950f3901a0c0c58950f19546003400589eaa1d3166c2d08105096a0172857c659051a245283fc32d05822f0c1544e498fde3a9c65788449b170ccc38c88209373196414689488c43201c38686530d421fbc39f8d8b108a26e4310868518fa39244dd89bd004212ac4d78c7913ba308441090e10f2a03c410388b5124a2262310c73f0fde201c6c5884513720d9442186a10ca61c3431089dd13b639344de8c79184219cc6208ea7103e20840b884ab01e2081c7e9854d20fd421e09a8d62a0ff2454558829915122a14833c2cb05651886403873f0fde362c42184d7085621144dc86a10ca61c348708795113225bc833867317e6280c40f84a70c42140a833c4d7094a17dc2814d8b8e7e1a8432988070e1a283c5068a111c9a26f463c8e2b184219cc6208ea71b16207c41090e10f2e081c09a84ab045203c45e888bd122223ac1328ed102bd3f4e5e88fd293731cfc350870d046a08ac75389b90f2d419619185af0546314c29b4fd389ae2e625e5c18705a2071236dc32d0582247472682a90542024c3ed828d0cea19dc38b871907fe2f12134c65b1795027e2ff88f6804b1b6c191836906da11343c48813051602cc04f8025214e2cbc49182691112281c28a88210df63f4a04fc6db089a1e24059802506d20db41618b510ada027a65fc75d0d2d00961b48b2f0db6206c22680b30fda2224458836906da1e241618037004a027e1348a68804b22244588323102614548338a01141e380441085a30df6191c32880250bda04a409388430e6a1f1413b827d00ba105c705854909d6002c04f426985860c8c409828b123e246449188ab186e281c7008821095e294c5588b410066056c6bb86b10e3206940d48269121e244447f8bd101ca42bc17f46db86d2113414580b30db61f845838b310fc62d4c65f831520ca155c2b98b43012e429c290906d9242316c7c5506591061f8c5a982cf100a1adc3618b77168640263298ff18586371a65fc7e111062c1c1b48b310fc62d4c167836505160f5c08b8097197e155c2b98b430a42343c4688c4d1f1532fe04b82c3059e20143618b4302b615a46878cbf054931de624906e8db7113405986db18ee2e2418a836910260a2c43e8a5515662cbc63085130e4e1f9c5a88fd38aae429c04b89191242316c290890d0a72194c695840b16ea1efc35c8b409f9f243487b4e1b810601f422b8a9498ef31dc5c44c9b8c0223da63bc36906ca204c145887d14aa2acc59782c30fce2d4404b815b054a246463b887d10761c745be86551fe131de32083d904fa3a3a36dc36906ca1134409828b0166402452a8ab317122cbc43e86db062a31842f085130e4e191c32885ed079a1f1439a8c77214d1b6e43e8ab314aa0b0c04b86db0b9a20d4747815b16be09f4152852307b22464321890d1a561f1236dc87d116220ec65381290db530e62918588979f17f45b0489184fa1f1236dc3d90f6e1942226c0b311220484568844d15020c8c409828b20fe1b6c42390df108a324439c8c39140227ec48e8c3705f20bec45d806511be241c5e7905b0bfa02fa61cc323102643f236dca2315020c8c1458a0d18f2249c70090c10db60bea5e7c13703f60762330c0a9054d11365688a2315020c8c409828b05be0d941b48abf15862b4c33085570ade15cc5638ac5012e14845e788410c0243cc5008a0312f624747158d4d0a720a9c878871504023ac4226879a979f148404b881311ca43cc500897b1f1523963a284271c35198644382cf15a2))))) (q (q (q (ReplayFast.packedGroup 6 0x457429086a50ca626ec4c28c3302b61fcc50f8019228639a42a88405226d47260048007000a27cc3f180050012001c4f991492392009a52ad149004e0024003800514aa27cc3f191c894ab002400380051326452451a802700a628b452a82cb1356025c9084f658d4a10ac2058f64a423056c35286530052008c0048007000a1f843ff89ed065a0aa448f8bf31bb6308c38689d314a2483e28a9122a3931fac16e515d82b626bc6588ddb20de0aa4152820b065645728d7c119012a22fa8ccc31722bf0a2c50b515d943e0064256914f880a453c45a51498012001c0028027145a439e16789e8a0ff44842aa4055866a024c154402780aa28b40138cdb14b9009e8af80550012001c002802713d200240038005242245748a4487b8c42005a013d15f00aa014c5168009000e00144c98027002e29543f2887b135528f68738192804f01545168009000e001483f915f004e01540298009000e001452a87e5235a26ac2b8857305160c8c51e8a450b7246ca8afc009000e00144f687e113d1455e0f686f2a1cf09348e44a3987ae0f4c3dd888a804f0024003800513d2009c0298a38990f1f8c4f94a39800e001400487e5135628e43f18a3d0816025c87389b518b6321a873c009000a001c3f289ab0fc628f404b840b0d3e455c00b8ddd144a48444ce8e41243937760ad90e70fb6308a013ca3900aa014c0048007000a29543f289ab004e264c3588ddd0fc628f420580970a4214e462688f512b625f45f9915e9bbb0014003800900aa1f844f687e51356009c4c98053145a005c43dca7120fd009e51680230012001c0028027242245740e4899d002e094c351887b0fc21f8c4f68a3d0e1a18847208a5d135e0e044ed8ddca2bf056c0048007000a3fcc33b906f0df6195452489e10eba3fac34b842102e2113c0d084f304a61f0a8a8c3ff0cae19da8a7c019051a225a83fccd1131d01560038005001201544f4505d82e20712518c3651e4d19b6492850680ab00240038005243a486c5228007000a00243f289ab242a28f451a805314622974336888322a2005c02a914f0d5e264a336c053146a485451e921b148a28c452e8009000e001433689d30ae646bc402466d80a628d490a8a3d243629145188a5d100e001c00280090fca26ac1968a1f0032102c82e91990fba1f4404b853912ee25f44c0897b1306257c4918a01237a0aa48b28ed11756362c33685c10b86012c83f897508464186283844ea0bb102c003800500121f944d5832d100a1a7c8a78a5122ae41744da87dd18b641828a7c8070012001c00286210e1a2eac5248a012422453a518c007000a00243f289ab065a21b48af8a31051620348cc880520ba005c5388bab144a28049088e4d133a3904907515f945a0e2c42c82b310b609348af521ba4362974003800500121f944d58a2d242a28f451a921f056948662dc9218a43f28b41b2838b1a5a28c290dc007000a002490d921d8fc227b290dc007000a00243f289ab242a28f451a85b90bce459290cd1b50fba274290ac7e32429485e40885fd108d48560048005000e27a2724c86510b532664058d3c80a70024003800500a627cc3f189e890f70024003800510f621bc4f6862114b9014e003800500120af40298a0114aa1f944d58a2d13f6311c4de82c3058228944f8921122ba32644ce801714ba3a9c39f81711c920acc4098375131d483e36489d2993328b415e8cda80f316e46d54053800e00140048a550fca26ac02982c11469014e9078007000a002452a87e5135628b4029837506fa0dfc51880d700f21f844f683231c0235dc2d185b90b5e27845228c991319484e3b086f0a42328b4011802717971afc5e5520f945a0af415a520d8b32482e27786f0925f1ddc122892ea4131dd43078860a40f21843d2885aa40b16e44e8520387162182900c87322c547fe095864ea3fb1fbc05951fb8496064a8fcc263065a3ac28fbc3ad104247d663c8938a3e7063c15d51f1901a20828f7c193057547b64048822a3d321cc8f451eb9fee1a1a8f4c38110b1479611a91e4a3cf04fc09a82a0a3cb08a41d651e3845e35928f0c4cb0a0d477e1fe8bc4a3bb202486e515f8c16457a8edc5af1016208a8ecc5230b5e14da7e8c3291fa1475e1c6830aa3ab08041d651d3862a0c328e8c5b91c01473e2dc9164a39b07a418951cb89ae1a128e4c2450de5471e127839c97c307a45f051c5900e16bc2fe909322c9470e19683aca38307bc188500d865640328dfc87110ad46f630084270aa946ee39c8e42a373101444f51b786c60c328dac32d012e16e42b382a31242247462d8a010a6e1f5469e50738bea41ca8d9c0970aba40f280cc5692031189604b8624a363056c72751af8012001c00286c30d7a45228d6c8850d862012873c15b0d62439a8d5d0a510414576362915ca3531ce475551a7848a1a5a8d2c1910d2d468e0c8869ca3431d3c44c519f89ca1a728cec30b048a07ba85dc3332175466e2f98811108e16241b280b9061933ee43f8cfaa33315cc51c9197881625fa704c9151c11465626a919387c611fa8c8ce030619461e2919186a31f0ef4325492f86161bcc18a86fb10510cde451892f066d462606991890b4146363088598a317034c2cd51898dde0c4a883c6af220d461e04b9064a30b0d04185518386760c2a8c0c2430505) (ReplayFast.packedGroup 6 0x2a9c68b8a8325d63b9404b8dc11ac22adc441870d155d37067688a01123a3702975c7e515654ba66b08ab7156621b455d88830c422aba973c8a5133e180a650c983188e3282646c6b300660b1464652e5941e210a971ccd923b14b864038842a5bf203418e8820a5bb0cbc1d652db899a136c3ca52d9892a166296bcd1715154b56161897ea5a71a7434a81b70da5421e8438b98a5a3056c77252cf857606dc15a52cd81aa0c42965c7030ce94b262058a96a58f0b3415a52c5a1b21412961c9710a094b06034806700d616e42d78aa30c0e2a7a95fc70d253f4a7c3394e5b8dfe396a957d2af0f294af635392af1d154aee4de8684a57326fc5088dbaa56f14847da52b5a3ea0eba959c5b91c2535263568d48a54f4a9c4fd52b181aa167a957c9dd137a451a956ce8b0b72276c63c8e12a55714042058795221219ca954cdc910894a9e6238dbaa54b10ac63e52a38b7215949504dfb8116022437d87031bf54a862058d3b0ce61f5494fcbf31406207a6a8c089010e354294ec5ed2537148493052998ce64a5e4d78984a52b158455152938a4e3e6490b52919d9e0642947c4211fd546f64c18c47237a1d14946c7d510854a2e09c9120a5131c5c943c75517a54a1633b87db05494a0e239911908e94a0603288f102f149fe13f87c0a4fb0d545d94d338d62056c6998a64a4f71bf437051fb856e47ec15a52798fde390a93bc013014149d60f586f6a4e70d0c1a2805ca4e322944eb4bdf8dd2087c5ef872ca4df07a4185824f0de5433e11590cea4db207c4118713064e22d289bcc25130643242aa87530fb214a489b50c9984a260c864526b8aea49a601b846ea4cf0b5456c92658aba3532931c24f073e01d43c152618ac63ed26a4c6fd1a91497e261810500b94976295889ea4b7251c40885871872211c26a80e1047222ec4628b9911be227c5d380bd051e25227bcc58f0b0e03947bc52599c9a247487f8676a4af14542b68646a4ab1aec929c1850d2d35f638b8d7c8247221492983d702460172929c88504fa0f52074c4fb0c4e18a427a80e917a51b7e4fd8941140216242c382f10dbe2452928c385151228ac3e587cd0f9e216442d87350bda1844088860d15f62bf43f985a915fe1dbc3b28b0116061bfc40f8a0313f6272c7d886e315e6072c189524f870a216a926c86924971dec924c38310b13ec640a8fb0a48f2a2c006800b001e27ba922c87f04fe1f22921c845192208b45cc52418a2a2224328523f8042007c33d523b8d2e48ec34a523d886e00ba91dc437031a00ba67bc73519ed44ae895859aa473156404c9235125a24fa4b4c48112d2237a91bc4ff0b6e472291ac11d0b7618a2919cadf15d61a9c2158e3d24631cdc574522f88163512874c26117a540163b78694800b00148744359800a0d627b3c00520093d660028f589eaf00147b3406f800a01ba781c0051ead299e0028a6680db00140364071800a01c2016c005005900be002802e94db00145364e8f800a3a3a396c0050e5934660028f02994f001468c4c61800a329a600c00518c12f360028bcc97b70014600405d800a01725ecc00517b12ece0028bb2916700145ed4035916600d26d6c08b010e36b2916c7350dc13b5608280fb061d0f9663c8949103e3be41f285bd0b723b52915c4c1083148a640885fd1085489e25984969e570014795522581f2035a06fc0df17a5488e0fa8222a4431c346105211800a484290fc0ff0259486e2668b98a42b098c71b52118e6a1cfc536899ca39317dc3135177865a20a28b4c40d080a2f0a8aec12b0c99453e0ac815117894526290853902b6316420282a505521f6c8bb8675113e082c45c50e7859a0dd47524ef3800a00b414589ef1abe263a62cc155051a0a92524c3811a3d29162908053812e294200cc5732359002616880078d8a2012002c0050aba0062002c005000e00240294a359de6309a516c77322d128a63b78858944b219442c402792e200cc7fe91e108a500660048007000a009c516801914520b2c4f44a1f90421f4c33a4019800a001c004801900a748544f940298bfa3692011c6bb199d00660138a2d0012001c002801921ce27c200cc097052628d4524802700a600a40118009000e00141d080190652297448f8cb11c5622ac49c914913260b7412e85211482294452289d30ae61af423a84f30a2a287c00b40198742025c149802700a600240038005144a065c0ad82dd0032260449182a9065a487200cc0970a42006429c4a518d62102c62c8ddc803328941d080270526065c16e87ff012e014c512815b146a29241d080270526065c16e8009000a001c20589d30d7a00644ed88f50052008c23a84f3143e294428a8a452432487250fc15b146a292402982630d5e1e740d0873502e21a5a00cca1f0032313465882a505521f741958539081a453a512ca25229300240038005145a45240134a35800e00140048a2d004e28d48a4c2d113d1343e1158b9894bb0ca40ae82a894ab149c2f78554946b0024003800513d247242908a55148a1fcc0048007000a264c8a48a35004e014c51682cb1356025c08f915d11a226144d18d0f13a6484490d85b90bee27b452e921f10c644ca90dc0270052008c2aa862d084213cc236880308dd48460048005000e28b401391c9059626ac04b805314aa29148a48a351326)) (q (ReplayFast.packedGroup 6 0x32ea55bc00d1ecd235e46b8980956719742178684955f0b1c555c38105652a9e2dc8e88954717cc2d48626815b02b43164a9b8a021a9c39b92ae952f0e2c1594a938e864212547c01301ad2a2e5008e5f14092a0e3598fde943b203419191aa936717e447b48fb887a2e4a458c323104108ae32992a2810f051c0b4406b83d61bca034cc4d135e01ea033c17f056501464d78cb1220101360338d61156e01a40268aa300a22fcc5598a030456021c035881e810f0c540338d61156e021c55d8ab3101a2a3c6a892e9152508ae0338d61156e01a40268aa300a22fcc5598a03105201ae2dc8e5280d3021c55d870d1bf62aba033c0871576019c4318ab280cf01445f98a03010e2aec0268aa300d2019c0358ab7156621ac4378aaf15261f947728bab05821f5c8da8e528117165c1864089875e0ed41158266810b0dec42c40519aa6358454d8085155e01445538653010e2aec55b8ab310d637ec044869f0d864b243394089810e2aec04580890f8e1d7c68940859aa6358455b8051154e1a84910814d0e1a0134551865301120214034806700d62a6c9518a9711f626cc3f287ff11623b940e48ddb150526ce54d88fb009a15da47dc04d1546358455b8051154e1a84386865325462a5c33983fb2442022c0428475156622c6034806700d61b243f292d1150522a63a0889880a30144559407b9dd614d2028cdbd156623ec0438abb00a21dbc03d8a9715661af434a842111622abc61e8d5315362aac161815b0d5e34d445487db0cea2a2c4db8e07119e454c54948a98a42025c0268aa30ace0a9462a89190b72260c55b85550bda3952028cd5300f62a5c559808b010a014435e88a91b0611d203dcaab1b3638bc5578ab313662a4c03d88fba5ae2a0a46ac40b034f16e495f407b809a2a8c08f85010ad601ec50e82c50066098c0d481a711f622ac19c88d512c224f44ee80b71ffa11545208e370f3e1e740768409041608e47e949b39566021c4d94a1f865e35b450f4e2f810e2aec4588ab29b37021c55d86ad15662abc458c86b11612aae5558a8a9a2f196409a86748eb749c43ad4c3d9c5e4bfa555c04d154630f454b808715762acc7038d1715262a0c3588d9b0e6a1d943b78aaf1556140413186550f3a27747268d491ca5366e61e8a971566345c54180330d62021c55d8e0715260134551856b02e21a7434b84210d6e2abc28081a908aa17b47238e5513ba2adc3868db2987b05c45458ab3010e2aec67f8aaf009a2a8c7038d170d7a2a4c541869704c61abc39a876f15561bf43cb89e5115e30f471b4cff8eca33fa043c087156533b639a8dba810f021c72948779b92212a043c04d1546021c55387e1156e38bc2dc8db9140228144d485f70ab242fa043d2ff10ee1fbc6768a93009a2a8c31085b9155e22146cd88070112021c1ed83dd06ca0c546ebcdeb108921de3298ced15260134551808b01121cd439f8877155e2adc44287c50f8e1bec34f86c325462a5a6d0c5b91b71360e23983f3083933b69768ab3252a1cd40268aa3011602242fb8da1152e33b45418d5303522a6c5578d83154e1adc6eb86950f862adc21086fb25f5360e35887f1009a2a8c2fb807b143a4bba676cda1152e1fc455992ed0e6a2a2c0458089010a345c1688aa70e7e194c351842b155e1b146c187c3038e053437d817119da19d20d4c6b100660b1408f82630a0218b44d289a70672391c71581a91ffa19c46c24da195661f8c0268aa3023e17dc54592ed15664a54034806700d62a6c97e8da105963b948a185b925ff1f8455b52fd8e6a0134551808b0112345c3648aa70e7e21dc5578ab70f8616e437d8629239f378c6dc4da195362a2c9768ab3252a1cd48e78aa70e7e2abc3618da1002a47ea8e7c5210fe2013455185f70d7a1a542108555130a31e48e752fb8fe217dc29085b90aaa3b746dc52f9a24644642395295809a4a5297bc32f17a14bb69768ab2a5eb194c34352f3831a4bc60b7814aa5db013455187e1239e4a9c55b521985824862975c31302920aea8e7c04d154601a4033806b0fc21f8c3f28ab71536473c7724e2f8e1a2abc35b8e2e9c771c4445a48778e7e2abc43b8e3a9e371ce478d8e509aab33bc6dc404d809a3552960c237173143a629385fd1a8538a600880d6829f053c6b14dd59c5226126e0c3311b5b170c41144078b82101c29a4d4d84b643a2543c71504c21e5a458c08b01121d946ea404d956622c455d8dc10aba358455b808b010e01a4033806b009a19346d692c1153e202c5458a87140225ec6a64a879c0e2a4c69e88f9150e2a3c6f3c38b190935366a68dbc916337044588d61156e022c04480870fe2201c6f38aaf25d619342f692ed10861cd43e38ab30d3e1fc42ae807b143a15cc36286b7152e2a0c55392ef9eca10ac89b8958a5db022c0438dc125d619342f68de7155e1fc445885210aba283c4c3855508422acc2b98a971a862a9c35b8feb11514bae0268ab29bcf2acc3c48d61156e201c3f88dc1116214842ae808b010e01342b9864d152e17b470e8aa725d62a4c3f287f1151601ac03480671dca20f404480871a2e0b3c2268de707b54bae2ae85210fe2201c54b85ed1c3a2a9c035806700d21f9477282c1012e2a2c68b8a5115054ba61968dbc9b832a2c5598887152621b455d806700d201ac6b08ab725d2) (q (ReplayFast.packedGroup 6 0x37c158516b90da215a8b4c24d156d458e81f8af4956f013455b515587de207a6b6c0b906250ac63f98aff0562454c42c42b18fe62bfc3f18b4b0fca2b9c6b682b10fa2454c42d915516e61db46b0860d16ca0ad4167903f165145563f982b11ada2bfc8a9885b0e6a1f8c5a587e515ce1f2c386915516ca18346b0824d05660b441678acd16521abc8fc51558e1a1f3c3e585b9213a207a8a9c7f905693e3e2908f8e804b0a4c012510d8d46454a863c80d218d04860cb812084571a8c115462585861892832c6fd22193eae29190649ee30e847b8444d907a11320abc29302ad3cde3f78faa9c331b5479b4d918e0e38623bfc7ef1b211df63be80770efd42460419090804b065c01251538ca64a828a7c6ad2555451615f9144824320f40904c9d90263272880c70d1d61396e4048e5a91ab1ab446a4ddd8d623772312c6b10c4943e600f914ea1a3007c8b450cb8fe6432a832c28b20c93dc63f88f709cb3157472c444d85261132813c80d204d055e41e81569f57203c7d550c98fe64322650c7f119413d962ae8f64a1830a2c8c350b78fe247127eeca471fb93a8e4098ea2a137195493d50859026426a839c2bf233140fe16091b4a043157c8394fd1857e3f427efc80d216d3f1635790d09f4f20348604f91903240826a5c5651a9508362af820c94331a9450c4f6787d23e427aac4ef1ea9364632d8d909163203445849978d4a265a775c6a7228d352632a8d489cbf1d2493c4e538ed24952717c7f1242d387e041921a813f204404f4e078ede1a726fdc2cd22d507fe1f190f8828707fc0a14dc7848a40fa6b6c7f30fc62d2c06f82b10f9e1f2c6b6877509da13bc271876b16e2216c5b9886d0fea1fdc5b285b90ab2397472d8b3b07f611aa6b6c7f30fca2b9c3f18b4b01be0ac43e787cb10b22184436886f0fea21ac3fb84eb09c22d945948b730b7215645d58e5d14022cec4bd90bd08d5037e3f287e305621fcc1b280df15fe2d2c573839307020e441c58b29162a35846b68dfb16e630143058dc69bf71fcc15880df15fe35b41c983911ac21f94573838116520cb41c58b150fc62d2c5528a4706ca1f443e787cb175627ec61b894105f2072c6fd88570bda182c30784e716ca2d6437c85b91a6e2dc26fdc7f301be1f945738aff07022ca41c58b150fc62d2c1b2886d1b8f34b45b24d6d87260e446b087e515ce0e04594832d07162c543f18b4b06ca1f443e687cb10a221543ba84e90ed62dc45b98bab140227ec726891d186e352453282fb16762b3405c82d10d9216844028b590aae0b048c34d61809a0034005800f1339037e3f287e305621f443e580df15f22b646b087350ef21dec3b7876510a221549238b01160649441c7810f15ea2bcc5d58a031396303c23b85a115f60b047e24d618fca037c56c87e315f20d941588d611ada0e141c7811315ea2bcc42b886d1a5a2bf26b6c7d10f9a344c55d83830d2e2bd435f86bd065a2afc57b82bf1b8d35863f18af905621f3c3e58d831606358442b886d0fea2bf434a85b90ab210e46974d6195f21f3c3e5860b09d6183c57e869507de156435e8d2f9cba2bda06fc3650fca0ac41c9838107220e2c6978d5101be358456e40df9a26360c26387e50fc61f443e687cb1ada2b845758abd144e2a1456d870d0d5e098c18e92df1d6228044fd8a071c9a30dc45786730cea0bec17c83b1081a056411980de9aa30e4c3bc8d5115761ff415b4d6d9a26360c6b68dbd8fc62b1c5878b4f1b370afc5384d83980a1adc27586949adb1f343e58d6d1b361a54275843910ae30145628d0d10da360c5684d9b8f9a1f2c34f86b70fea1af45688857158a182c6c1c8d5159535b619687d10f9a1f2c0ad82bf1b8e0a8448e8a01175635b434a86b70d7a2cfa6b6c4eb0872301459f4d618fc60ac43e687cb16462b0c0ad8cdb0ef2358434a84eb0872215c6028d0d164221b459688d5164d35863bc87e316460ac43e787cd0d3e1fd435e88571642182c307840b0ab62c9c1f78e6899b70134006800b001e27c2158c7f319760ac466d87e30fc21f945a98b7715de0ad41c08b310fa21f341c9839107162c7418b8d2f15aa0afc6e38b430d7a3544680cd011a253546026877918322aec34d4d2f809a061c35f8d8299b701341588cbb0fe62dd45c487e915da34bc5a08cdb165e35441b2839307162c6c6b08cff170635b456986c11b07333c60c869a9adb0c5c3e887cd0f96056c53286af123e24645f98c371c3e19d417c8b7d0df6072c3b786f29ac30e2c58d8393165e1fcc5ba817115762e4c3bc843902b63ecc53286951ea6247c34f91551705354665d82b1056934be5c487e915da1f9c5a887cd1a5e056c3588c231f4e26da697c7f3056232ec5c982b6856332ec3f982b116ea2e243f387e916a22bb46b08b411aa234bc5698b93059a2cbc18b8d5f163535863f98b751ac234be0cb87e915da1f9c5a882dd070221a46978a2922c6247c5be8b8317e642ca6b0c04d0fe62dd45698b930d821a6c34b8c191aa70e4c15d4d51857a1f448cb4d13809a002c007800d14d90ac602682bd19761fcc3e787e30fc20b2c3fc82d10ffe1ff45a98b7715de2b5401b855d1a5e025c4908a5118b62d0c29c83fb08e2344c1c982b118321a5a689c8590d260aea65dcb07187b1f845824b9395a6061c5ba4abb809a) (ReplayFast.packedGroup 6 0x1fc439a9325266a4cc427987ad26662b9c329842b0d4635aa999c7e50fc62b849978adf08161f84577875d0ed22ba47728703024e0f6c3ff82d70c962af42d186b11ffa01a44ad5331809a1fc43f287e115de201c99287e315c24cbc56f840b0ab64cc43fd87ff00724ccc093864d07ae0f6c2d1831504fe36ac55e897d12f6257c5008f65104e2b9c381875d15d14cce56f93350e6a3b948b487690ec6090c0e38ae715d2342c2159332a66b1cd43b3876115ce2ba421586a326671c0c63e53318816156c3278647024e168c6d58977184a4ccc77287670ec24cc2999c7690ec64cc65738ae908561a8c3bf532f809a1b0c28a8573235a191c16b8037224611cc1f98c1ca64b1f943f08aef0fc62b8412793251dca4cb61bf8ad8a64b1cd43b384e30ec22b9c5748703264a4cae56f9329881610ac993c6a318f94c962b991ad077a193a69dc5210ab634ea991c6c30ae611aa98cc5ed0fca1f843f1861d0bee17bc5788ae325da40163f187e515c215643f08aef0b7214847308aeb263e1c3498c87f50fee11ac56f840b0456396c573900515d14c663f28e6110b6215c98c8d519aa22b6298cc24f0e6a037c3f287e115de2bac38687e315c216e42908a85144e2b9c32986a126323b9427487750e562ba44048e13261e28045018e4d137a38ac65492f51bc21e5c09c931784524482730c7e510d6301442d876d0ed64c647724e4b809a1f943f18ae10fc22bbc2dc8c5b0ab2148429b8e610bda17dc2f7931715e22b8c575886b180a216c3b2876b180e110c0878e4aa62f01343f287e315c2156421087e115de1c3497d8af118b617b498b87f910b6215c98c8c06a64312d424c53178f124c7c3f287e315c2156421087e115de1c3497d8af10b723a2456c804d0fca1f8c570840b15be0fec15a838107220e4c56e8ee5180e10e442b87f7262d4c7e3f287e115de2bac3f18ae10b72187438684f325fe2b8c7658de31c6715646d44de18fca2b9c15886530d4237843428e3315d14c7639a886108d64c5c98dc7e50d2e10e41258ab726330e4c56c53178fc61f9457087e115de2bac3868ae705624c542ac908725be2b6c1c58ad8a10f1f943f08aef0c422bc4350870d0ca62a1451387e315c228045018e4d130e26f47158ca90ce630cc202931708d6108434286890e86421a98bc7e50fc22bbc38687f50d92215c55e87351ca14c563f187e50a422b82989cb29164e2cb459186530b721c34988c521261f44b440f530d82b62b02985c2bf157d36f63f18dbca61316842cc80fb01ad4c0e1af92fd260611aa983c0570bd54bbe3868b18993348c43868aeb165a32645ae4e258d5a102c2b28e24a5d31a8c3508b3ea5932bac5708ae71c822b7a918c81f10162b8c8bb8b24a36b194c5dd4dbd9b7a2c8a82bcaeb24622b9a1f7c3ef169216bc5ab446188b611842624fd58fc61f843f28b7716a62bbc52b8ab5236a2db47ea886f10d62cc45c292c925d22d8482b92ef16854c162928155178d415e3f087e3236a3f5443582b125922db43fa87f710de2cc45c292e916c24bfc97687e508d6415c272930387ee110a82bcb6d15de2d4c2d085990b4603ec2f584c320ad4c060f2830aa0af10845bb86a10ca6415c4bb8c2517461a147198b7ea5ff4bf42d0859901f612ec2f552fd89ba12c428d52ef8ab2148435086530856102c280844f1cce256c4ac85a30b7616dc4d785990cee11dc0aa815d11922f12976c35f0b42166407d84bf0bd54ba63f087e515de1f8c5a985a50bde450a964c7f910a64b2296bd05f1bc1229e2b3811f114e2742968c18305654b2615a8cbaa55f01340f4872ca557078c94ac10106c5485e27584e109ce11ac53584c10de13f563f091b516da2ddc32987e515de1f8c5a982b11faa485c42c885b09de1d7c3b68b7f230e18442908b610b4a205494a92a3922e316c4e852958fc2461c08887e515de0a2c5838b1d24f70aec15a82d1062605240c95267859e499a90bc7e116da194c65d83650fc22ad452b87e515de1f8c5a9839307020e441c5918716622c743b583170516215c2f6860f09ce14845b085a510321f7c48a892b1f820be45bf919783961be27eac7e1236a2db43f28aef160e485c7ea919707020e2c94a51978fc246d45b69197160e485c7ea831525421f9457782bb03263b3c15a8b1d059e49ea90bc2d1056a1f843f28aef0fc6485c5a94fd58fc22e1458387e515de2b54951836507020e2c5988b1d057e299465a8fd4a5471f843f28aef15aa056c8cb82b116ee2e1458392a10d42216442d87350eea0aec8c381710326044497a8149056a26ec18982bd196239ac58e52a18722495294acb31062e2c7293dc317166149e63ba8856a4ab1ddc42c4d6b9ad61a12928c5590a421a84215840b0a02405e80b8d42a32f494442c885b09de1e041269196a4a31f848da8b6d0fca2bbc3f18b53242e32ea910c24f0f01485e1b2838107162cc46968b1ca36b01343f08b770ca61f9457787e316a60ac44368521233246d442b824f242e301c8c387750ed6138c5bf8b850dfa1a84583838107162cc458e828b102e41cc87b8ad507f6102c5a1857324371b242355217872632ea6e9c6851ba636aa8e2cc8314c946d63f0860b0226461c1c88cbaa33321b442c885b0c1618348b49197857632ea8c3c04d001a003c00589ec8563)))) (q (q (ReplayFast.packedGroup 6 0x1f845778ae90e06405c42b8af126621f8c5708bdb0d3e1b0c35b8adf15ce102c99bc42b234f1d2463e4bdb809a11dc3f287e115de2ba43818655044a405c42b8af10dbe18045428b990bfa2b8c40393310fc62b842908a27234e1a5c57387491cbe303c4e489cb1c9a24545018db91aee168c2e085c3062a0b842cd8bd115b62864197830b019a2af456e8bdb24fd469e3f287e115de2ba4381901710ae2bc436f85fd15c601dc3f18ae1048a08fc3e38ee30f8214543988499224a2b7c110801307ee0c2c34a80d715ce166c2d18d3a8dbf01dc3f287e115de405c42b8af1100e4cc43f18ae10a421b7c57191a70b46166423b902f15d24cdc99e88431b4a1d245758ae70d6e1a5434b83f7047e3b8c24c533d8fca1f8457787030caa283c506891518f2271c6bb86e5062a072c99e53378fca1f84577880706ca2aec4238a0d138e303c39c874915d62b9c35b8696a05f1f943f08aef202e215c5788807266240bc4238365268940be3f287e315c21484998901710ae2bc436f8ae3234e168c2cd85990fc22bbc5068c79205e091c37986fb26662b6c96f8add06fa2b62999c04d092a123406680d500ba2f7c037502f941a249c63c87e50fc62b842909331202e215c57886df15c6469c2d1859b0b32123499980b90fc22bbc40392af15b64cdc56e92df06d20c7437d902f05f94cde026813b07ae0f54094826f00b94cce02680f917b2077402e51a78fca1f84577880726624ccc8d38ae9255e2b6c9a28a0d18f236e44118a7711f21bec18a8aeb15ba09dc99b87c0a68b01343f292af15b6421456c8add059e0acc122823f07aa0f6c07e8bd8a34f1f943f08aef100e35044fd8c47108636943a48aeb15ce1adc34b818f15b11b7e11287e50fc22bbc4038a850fc62b842d79333268a27ec6238941108e210c2c3858909aa11dc05c8b99268e2ba439c87490dbe2bac5738adb0d6e469c18953478fc61f9457087e115de16bc51392af0de22b6c37d82f1174e4c3a9a2c7e30fca2b843f08aef0b5e36e46a091db0df61c34574831515d64abc3798adb047a23e43e08add266f1ff41ea53338fca1f84577880706ca091c4238a0d18f236e46a086fb0de62ba280bc7e5266e405c578886d0c16183442c92999dca0e4456c506388ee1be280bd3370bda1f943f08aef0fc62b843f8906315ce18845758883202e46a494c93330ff61b0c56f89ff0b4616bc3288ae3021a181477253338bda4cdc3f887e520c62b9c3f08aef0c422bac44187e315c2405c8d492990f7e1bec9a28ee502264cca9a2c5ed0c422bac80b88830ca613ac3028ae30b5e27fc6dc8adf140215cc99184731c9a20141fd81bb0ce61a9455e5333809a1f943f18ae10bda4cdc8318ae70fc22bbc3108aeb1106405c8d4821b0df6194c40387f10a420434304811115c616bc4ff8db9261e2b7c4fd8573188e250432888470b12497c178830d15b54a663f287e115de18845758277048208f41388add25321efc37d9333255e2b6c9a1d2df267333bc84253338df61f9456e87e115de201c57491250e920d8c421830b141a2b6c63c92dea5331f9411f82410ffa4cca8d4c6530a421f1c3e2869f0d861bec56f855b08164a646a150178a4213cc28a8adf0ab6102c21586a3202d418e3f893370bda1f8c3f28ae10a4219f48d488830d6e1a5c34a842109d64ce43048ee51ca608fc55e87c709e6145456f855b08161ac483153398fca1f8457787f1107a17b43f18ae10a422a14571861b0b5e044c088933915d235045008987268315742aa53398b5e1e2440386d51a7227ec6dc91db0df60c543e086f3061a083c6e34d39988e250442388430b0e08e426a8d38a3531f943f08aef100e1fc499b85ed0fc62b842908a8515d61c348d48ae926722b8c2d78db9140227ec4bd8c471282211c421858704721d1423b8a6b1732126c4b2848114c3101453053398fca1f8457788070bda18143048ee5267227ec623884706ca4abc56d908515ba2b640c7933f859e0aca99cc7e50c0a182477287e115de2bac3868821062a4ce437c86f30b2e123424a873300ae087c99d89ab0fc61f94051808ea677062c0a553398fca1f84577824503d2091c11e869715b61fd43fe92df07aa2b728d4c7e50fc22bbc38688070bda1f8c57086551b4a283c5068e4d122a31e44e38d49104236e48d48adf062a16bc0e582e70d7a2b8c56d86970c0a182455d830aa66f17b43f187e515c214843f08aef0e6a13bc99b933915e21fc44038843141e283463c89c7267616bc57186091dca092412787690ee62bac7978ae92352208432a8315122a4cf618582e715b54cee6dc8d410e1a2ba43ae8aeaa67313bc306877b1dc94cde27787350bda1f8c3f28ae10a421f845778a85144e2b9c329933926762bc4306860710aa4cdc7728ae315d609243bb880b0b5e1c345748e1313f625047d885891adb35b456d533b8fca2b9c3f986530e6a1f8457787e30c42201c57588431106283c72689bd0d0a10842158adf0ae61b0c28a880508d611cc09d83fb06be19cc70c86fb15d21f243b186f7041e06ec14053398d3e1a8c35086a515be2bac55e8573110620141688ad8a66f13bc306876d1dc94cce1598ad8a6631f943f88af101be216279ac6551e694c966678ad89ad7125421e47ad8fca1f8c570932f15be102c2ad87e115de) (ReplayFast.packedGroup 6 0x924127876915ce1fbc995804d0fca298457588831aa22bc436a87e115de1f8c36185150ae64cbc32387c915ba168c65382211a820c2c4fd8adb188e388297bc7e514c22bac44181fca437102c9934d518fca2bc43f28d510e922b9c90d8a6115d61adc34a8de10fc22bbc381901715ca4c946dc52a7831e1a5a90dc7351aa1421e4a48a0d109935b63f187e515c2148c6f085ed0fc22bbc381865510122a1451389411f6235b461c5005901237a46a04de18fca1f8457787e315c216e49a34d518fca1f8457787e315c2405c57285b9254e3502530c6d50f12421c53084ef1aa21e0c03990170c3135468438a6109de17b439a87e50fc22bbc5428a270fc62b8442a901715ca16e46f08d410ef6280c4fd8ee51396250430881111d562b8c0e585211a6e0c4c56d4a61a10e1cd43c487e50fc22bbc381865510121b543f18ae1200a2984436885b01be4ab46a08a01140639344de8e2b1a922b7c2b98d5109da138c3bc8ae70d4232a497a92bf0f2e06641fd921b157935463f28d5124414ab612787e50fc22bbc3f18ae10b4616bc8b88ae309d242f62cd810f1dc9298684387350fca19543f08aef10121f8c5708a6115be102c6a486ad135a4afc604917108ee303a530c7e50fc22bbc57886d5210e1e243be90050e6a20245428a270fc62b842b985210fe242f427684370f060894124824f14c2168c2e085c322e211dc24c8c0f267a12c44e588430c8e280c30088871aee2e6497b8adc94c301343f887e30fca2b8429087e115de401484387350e0619544048a851a824c3c50189fb1396311c6078eab108a210c23b814105de17f43008adb15c62e6418583130b32240407c85cb14c2075a85ec7e30fca2b8436a90870f121df480285730a421af43f08aef0d3609343c184e909c645c423583fb0aba396a802c7e50fc22bbc3f18ae115ca16e46a089fb188e40146c78af0a00b1f943f08aef15ca1f8c57085b91a8228144d48a0112f6392c85e9004a1b716e46a08a0313963aac7158a011c9a1c0c32a8809257e19d43ca8797080a04dc27c8227173537863f287e115de421c39a87e315c216e46a08a031396303c23b8e2b140226f472686551012235456f86d50f121cac3818ae71bc20ac43508ca908424bd495f87950f2e05340b883fb09e6094c0cc8abd0d9207043ff846aa10f1e243f286550fc22bbc40487e315c2436c57386210d422bc4158934910ae21b443787f715ca2b742dc92ad1a824afc56f85210ab24c7c1fd9086a693436c3f287e115de2b9c3108af105621a8436a878920ae1c0c32a8809144e1f8c570901715ca4c542dc8d41257e4c3c5008a03080a39344de8e2b139632a497a87971d5604e40fd81992663057c44b88e6a1b71f9486d933115e1436e86d87e50fc22bbc38187e315c24d2434a8421202e2b949a5c55925f54d263f286550fc22bbc40487e315c21af456f88d5268f405c5725331a1b61f9432a87e115de20243f18ae1266221649a2869f0d7a2b7c20588d5257e2b942d7860715c54d1608986970d2a13ac55d53318fca1f8457787e315c221b43fa8ae50d2a16e46a09325940a26a472550db8fca1f84577865510121f8c57090db15e2215c430886d0fea2b9434a88d526362b7a86dc7e50fc22bbc3f18ae10e72436c607847722e235045018a051c5626a45f98d4915be1af434a93251c9607f457253258fea1a544d487e50fc22bbc39c8703264a392c56e888715c94c967289325157945c63f287e115de1f8c57085a30b5e166457150db8fca1f8457787390e0620245428a270fc62b844e489cb138e39345018a1113b635247098d770b722b943f881fd108a3694443860115ba436c1d1879a97b71f945748bdb15ce1a543fa86b710ae2bac39c8af097b72ba433e874920ae301457846df828a45c40b74291809a035406680d30926123424a8ee500ba26ac0f393330de6093c7ae821d061508ce72687e30fca2b8429084050ce6238434f8421085e1a5457341fd8fca1f84577901710ae2bc440393310fc62b842908a85144e19543818291141e283448a8c79138e36e46bb85a30b8216bc2e18ae30b3211dc3728c0f0466050417381fd116a23fc0eb4291809a1f943f08aef0e06195480b885715e2201c99887e315c2148454286df1a824c3c50189cb0522210c4228c0f0dc618042fe847704622b8c5cc85991202173c2e58bdb14c307dc02e429185221b7e36a8a61009a168c80b87e50fc62b843f08aef0b5e2b8c2cc84770b36195436a885715e2201c30e93310a42211460783651392272c48a8a031aee0c541708adb01a6033406a830b0dbe3b94247848500e2077c02e4a618fca405c42b8af115d21f8457787e315c21ce43a48aeb15ce1adc34a82910b4616bc571859909ca0fdc24c843d0a2215cc32342918fca405c42b8af10e9e1d445428b99009a1f943f18ae1202e215c578873915d61d2457386b70fc22bbc32a933110121c0c290930f1a8228044bd8a611c9a2b646678abd052204e433a86790d620fec56f85730a2a00dc8914a618a42289c1478a611ac52f6e371884502820bbc0eb46df8fca1f845778ae90e062b9480b885715e21b7c3008a85044a22644b78b99144e1f8c570847717b62bac39c8c0f1392272c4e38e4d1406276c6a48db91aee17042e1850317a2080c3cd4bdb8fca)) (q (ReplayFast.packedGroup 6 0x35544ef886115e2201c85e8db91402261c3f8852122a62b7c35e869508424d028a9c5210ab6397285ec7e50fc22bbc3d684bd13be21845788d550e1a1e240fe8ae90fc62b842d185b90b5e45c45728ae3092612342cd849505222b6c85c85730fe24d0c56e88870c9640bc0938ee4a1731464530843d0d2929863fd87f50c8d277e6aa87ad0f1212f43f281fd15d21f8457787e315c229844ef85a30b7216bc8b88ae515c6124c246859b021e2aec34b87fb0d7a146432349df8fca1f8457789df15e2201c1b2870d217129863f287e115de277c578880706ca35543d6870d0fea1a5c34a824b14c242e66dc89fb188e3322530c4bd0fca1f8457787e315c2168c2d7917115c6139485e49df9aaa1eb43f287e115de1c3425e81fd15d21f8c570885713be1fd457286950b724c6c5304d558f5a1f943f08aef0e1a1e2425e87e315c22b9c32986210d422bc442b886d10de1fd43fb8ae515ba08ac56f85210ab24c7c6aa931d08d6108471e4d558fc61f9457087e115de2b942dc84bd21711eb63f287e115de07f45748d6d0f5a2bc43ba8ee51aaa2b6285cc3fb25da4afc4058ae29aab12f41c9915310b51eb63f287e115de1eb456e81fd15d235b439a870d097a201c3108ae70ee23b9456c90b906ca4ab46aa8848a1731f943f08aef0c422b9c38690171b72280c7158e51157a41ee1688ea4a02f12f43f281fd15d21f8457787e315c2168c2d7917115c6166c24a8faf81a2257403647ad8fca1f8457781fd15d235b43d68af10c422b9c3b88ee521721f9499647ad8fca1f8457781fd15d235b425e877510de493c77244bd8fca07f457487e115de12f42778d6d1dca1eb456c8de1859e35423d6c7e50f5a2b626b6c7730eee1d8c5738af11933188457547ad8fca2b7425e84ef0e6a37840fe8ae90fc22bbc3d68aeb0e1a32645018e2b1ca22af41688d5122d23b9412782b29aa3044c15a4c9995d61c3453b8c991b7220a456d8af1062a43ec0f486111dc91eb625e87351bc217b43f281fd15d21f8457787e315c21d7c3ae901715e22b9c57288070fde210c5098567023e41ea25ec7e503fa2ba43f08aef1aa21bec38686f31ada2bac25e87ad15b20ad43fe82cf05a21f04730c20f05011eb63f28d510df635b43fc82b515b112f63f281fd15d2354437d86f313ea1f84577870d15d612f43d68245047a07a456d901701661b143e087f90381360e026863b025234643e24d518fca1f8457784bd15e237842f687e315c2405c5728db90ab22a2a25ec7e503fa2ba425e886b10b2044c6a88adf1ada1bec38f8d8325321f9480b8ae50fc22bbc3f18ae10ab237842f6860f151648c26c1c04d0d86044c43590170fca07f457487e306f60e0c77284eb09c23c5c7aa83bb04fe0054402841d24d535b608987e503fa2ba437886f309ce091c7724d518fca12f4435885917b62b9c6f085ed0fc627fc5704bdb8d6e4d1225ec7e5202e2b946f085ed0fc22bbc3f18ae115d61c3425e8a6195be102c2b286ad1b9a01a44d144bd8fca405c57287e315c21f845778aeb0e1a12f42ac81131bc217b4530860f15c62a2c7654a618fca4a62497c7ff038d12f63f2901710b221bc3fa87f715ba24bc98a87e515d62b9c35086530fc207f4574921715ca1eb46f085ed15de289c3f18ae1260615643788a6b097a130423584211c7a15543a18985130e31e44d291270c4e48d47b1492f8fc21f940fe8ae910b21fd43fb921710de2bac80b8ae50f5a37842f68aef0fc62b8434b8695084214842ac8555130a31e453b8c9915b618444978ee48f5b37843f287e115de1f2c3d687f115e2405c158885915ca21ac3fa8aeb0d2a1c34992881e8f5b1f947d787cd0f961f943f08aef0fc62b8480b82b115ca4d1435b86bd15d6235456f41fd8fca07f43d6901715ca298457587e115de1c0c5ed84ef0eda3b943088ae31d961f943d681fd09de2984575876d1dca184457188550e6a1f8457787030caa202450189fb139635b40e586e297b71f940fe87ad14c22bac435885902264a6402687e503fa1eb480b8ae50fc62b842ac8de10bda2984575886b0daa1f8457784eb09c2360c57389ff23522b7c36187bf0436449402e84c108de00dc13f8add023e41f46a047ad8fca29845758e6103fb1f943f08aef0e061b543f18ae115e235443f881fd15ca16e42fb8559200a4bec39a842117b507f63f28af114c22bac3d68d510fc22bbc3f18ae1110614542b9932f03fa191c327873501fe4d24571934d021204aa3d6c7e515be4d1c57287e514c22bac44187e315c2102c97b8d5115e21f8457787030fe207f43d693350e6a2b74772934915c64d340698adb269f388467792dea69b16842cd84770b46303c6058d40a6931fc42d785fd20094d1e3f287e315c22b7c2058af10fc22bbc38185b91b724cae500897b1d114c9e068808ea5ef1f945788a6115d61f8457787030caa1f8c57092f715ca16e46dc8a011c9a4c9c56f840b045619cc57386b11ca62af2993d3270fca1f84577870315e21f8c57092f715ca16e46dc8a0514c22bac99e932b15cd4cf64d48e4b1ea54cae3f28af10fc22bbc38187e315c24bdc57285b91b7227ec62387491b754c9e3f287e115de1c0c57887e315c24bdc57285b91b7227ec6238ceca5ef1f945788a6115d61f8457787030fc62b8497b87350486) (q (ReplayFast.packedGroup 6 0x4c6e98d8b8d10162d8a98dc80710222d8298ccb85100e2e1a98bcb5f10222e2a98ac6f70de209240f650ad84c242b2981c04d001a002c007898ea51b26fc50889c112861cfc3f8855f0bee4a346a1400785ae221400352f989ca0fdc24b4491802a12440f752f7809a123402e85cf018e166a962c6bf0d2d4ab63bd8860a53316bc6dc526b9142241a91dc6551aee1c0c6a087510cea35f4078820717a548c60668310a42f1d2457451cf822646a6087859aa313222493f517184fe3c5a85ec1d51f0541261c983911dc940be47f88b49c9702f42c647ad82762bb2331c76b10ad12f636387c8852309c43e241fd809a1f043df827d0a263a3c600883a82771f9409d8aeb03fa2ba425e8ceb15e2392c148888320910a463f2813b15d61eb435b81fd15d21d7434b8feb097a33ac57887e115de1f8c57082910f7e1f1c37d823f205e3b9421c866315be36e4205855b21732804830c97b1b5540be02687e502762bac0fe8ae90f5a1d7435b82910f7e346472584bd19d62bc42fe8ae3018e166c2e790488523013472587e502762bac3d686b703fa2ba43ae86971fd612f46758af109be0a443908d19205e30441228dc71dca03142d085fd15c540be02687e503fa2ba409d8aeb0e3e34643d686b71fd6137c25e83f7092e40bc2cd80c701963b9469189aaa05f01343f2813b15d607f45748d190df61eb435b8feb09be1d7425e8ceb15e21f8457785a30b9e36e45728da7267a2812148c04d0fca04ec57587ad0d6e07f45748feb09be1d7434b84bd0de21bcc3e083f7096209140a4820f1b8e125c772806d00ba0a442cd90178206023a74bc6fb09e61efa725c7e50fc62b842ae87e503fa2ba425e813b15d633ac57887f10fc62b8429087ad0d6e3fac210875d0fc22bbc4038555130e283c42383651c96168c2dc85af22e2198c5728ae307ee220c817859b087a3b94148932f202e3d0a725c7e503fa2ba425e813b15d633ac57887e115de201c3f887ad0d6e3fac21087e315c214842aa8987141e211c1b28843130a31e4626875d150a289c72591668f5b1f943f08aef03fa2ba425e813b15d633ac5788807150a289c3f18ae115ce1eb42dc85f70ab227fc6e98dbb19361d5474b89a3239222944ba85050e2e129c66c8db89d2f1f940fe8ae9097a04ec5758ceb15e21eb43f08aef0fc62b845138a8515ce374c6dd8735100e332c1b285590bee16e429087ef0ca6313463c89491c9736ac49f8db91046101492d86fb062a0b8457186f115b60a441864dd38b7217dc4ff85590a421fbc4038a0f141a284c4bd898718f226a46d5893f0aaa36e441191c9081a03b42188719258935b63e387c109e61bec8e786268f5b01343f2813b15d612f40fe8ae915ca220c3d68adf0d8615cc28a88050c8e193c07f8d190f7e1f243b089dfa5f2232602681bb006d1eb63f287e315c214840fe8ae9097a04ec5758ceb15e22b9c3f786530fc22bbc4038a8508161a8c2ad842b19721eb490d8d3b0ce61d542e089b5114a25844ba90608f5b1f9457387e115de07f457484bd02762bac6758af1100e1f8c570855b0a421fbc2158cb90d46102c5428a270df6277c23b88c90f5a16bc57149df8fca2b9c21587e315c2156c351840b03fa2ba425e813b15d633ac57887ef0ca61bc48b887351ba523263f287e115de1c6438b8ae703fa2ba425e813b15d633ac57888070fc62b8429087ef1972194c5428a2708ee1eb42d185c30b3622d4148889915b60db43aa8e968f5b14843298dab1cd225dc612890d11921a243428139046e2e6a331c4bd0fca07f457487e115de1f8c57085af22e2124c571423389ba33a209dc7e50fc22bbc3c484bd03fa2ba43f18ae10cc6168c2dc85af22e22b945718493091a12547258af10c422b9c85c86bd0ae608cc09d8adc84671f943f08aef0e1a198c7258af10c422b9c3f18ae1097a1e242d185af15c607f457491710b360a446b687ad0c021fc456d80b908ee277c5428a2725be0da418e8a0113f6311c61b90df05f623143ed828f0466227a6b6c7e5097a45c43f18ae10fc22bbc2d78ae303fa2ba42498d6d255a3b9480b8ad8a173166c21e851914c21a6c85c9169021219343fb86489c971f943f18ae10fc22bbc2dc8ae5097a21b442b92ad10b5198e3c489df0fca1f8457787e315c2454c3318ade93bf1f940fe8ae90fc22bbc406880710162b6c5788ae313be0e3c1c68ee50eea2ec424986f11aab130c53549df8fca1f84577880b15c6201c578880d15b612f40fe8ae910c246249048d6d1dc9198e02687e30fca2b8429087ad0fc22bbc386881f140227ec502897b188e277c29a85370122392c57285731aaa2bc431087f10bfa18045738ae30d7a198c21c90bd0d2e2b6491d818f264e002a09dc8870276201285ec7e50e6a1a4c422836505762b62331c7e50fc22bbc3108ae70d7a1f8c570840507f61c3440f89fb188e280c71584bd03fa2ba45428a270d361a54235824d0e6a1dc42798ee5108a1e543cd83650cc6433c8c4930f17322b6c1478d629aab1f943d687e115de1c3440f8a051c962b9425e8d5522d5392e4d48e4b263135563f287e115de1c3440f8a031c5628044de8e4d03fa2ba45428a270e6a1dbc57382b10ca61a8497a86850f2e345c98b49df8fca1f8c2ae8ae08f5b1f943f08aef0e1a12f43f18ae10f5a) (ReplayFast.packedGroup 6 0x17dc5b453ff971a2dfc5b68b77251a3baa98ccb7308562cfa0cad00b27fe00541fd869f083a0d7c20d805b0972116435e86c9032a4c62a13c7ef1d3950465c28b8d16fe2db437e8673212b0bb46c741958c0a49d42cf8309032a1f940b7419580ee06526aad09516dd06562f6877d06ca052c0b8819506ea1f8409d9411171a2dfc5bb8d55282f1fbc6e25411a83e5014a0b93fb141a5044a10d0e52835507e40388091701505ea0b8b4ea8372dbc5538b54a7f71fcc74e5319a4ea1df4278500ba7fe00548959319090a165c26e841908ce402c3238649078a4fea805d3ff283644ac18483052632139400a84850832033402e84e909261f9c1fd94270d821fac8058b88a82717dc5b5500b9e5e2e0c1b2869f20161a747978b8306ca1a7c0c68e9f283e1eb479c85f70cf6056c5655319a83644ac18287e7019a0c249ff83fb24ea166427584ef2842105c02e8b8906ca17b434f8f2f2632504ca13c6cd02c2088c0da814aa8273cbc2f683650d3e402ea09814b044606341298e9f283e3ce44038847142238ac8058796a6332e1c5bd93190fe21954a12c84728470bb433954218d961b4c0c0869c9dc31ce4770541f935a311c5be91bb1715506e9ff83fb06be506aa0ec5b915f9506e93a85990b3e1814182940f1076224ca0cc3751609503e5c4940f16a1505e5c38aad16e6293c98c8b690fe250566e98846a827051434e541192ee25f46238bf31e72201c423540f971e2e0c5b585b90a42396c5be5409a1662b1a9ffc0150c1e50249ff87e30c1e50361af8598a8171fcc57f54098b3212149fc540795ee2c0c5808aff1d162bf29ffd3ff0c1e16642748856a80b3cbc4d78c7928061f4c33954039752207c59194018b722c9a9ffc60f06f601d400a88950b32121426e835f083244ac2b680cd27fb04ac32453fb890a00549fc87f511194fe63f3841c89fb0d2c02e4203900e1e5c3ca88211b7213f407882030b894fde02e848d1e054fd6125839ca7e72ddc2d78b58a7e310ac290844f12c2245a9f7c05900b60d829f6c9c713754fae0ba93e98e9a1a1a9d8c00d27614f9e25c84bf0ca14b5e32d92d6a7cb09fc35d81c6a60b308c29e93050a694f8e5e683530bb217344fb837501a64f8609683d8a7bf44ac737859ea7bb16a457d493382ca0aba1b8c06512660dc21b9c93306e54f6e05d8bc49b631f3c6d853d990e621629ebc7cd02b619d29eac3930c1a21829e9c6ff23f14f4685986fd22154f3e08883131e0a084c0f7463f95aa2e1431f8b6ca79b280c5d453cb864622c449b82faa79302e450d53c78b4a2742512c76d14494f160c182baa7870e441c9800ea7831b049b053bf8c1645ea9b0c77926c14ef624a86f09f57025c5858fab16614eee19683aea77345a434d53b7830e0b3415b53b5980220ea9d9c2410f894ec6005800f13cd4ebe2778113049e0032825c119209530d61bf8abb18694eb63e387bf04360a029d5c8e911714ea63b2887310b94e9e24a9314a74b0b2475253a384c63ac28f0c0fd02553bee0c78ab70ef23bea22bc45323c2115a142c1c7038a085c14253a18eea21829cfc2c925a14e7634b818f1a014e6e26f843ca733063c1c882b2a72f225442b52f78c124bda9cac76304ea1f0a662ccc50c554e4e29087f11b854e4616b83d507ae09e407f805ca3431d448d0538f830e0ada9c6c7bb0f5e088a9c5c34f069a0172921c59b0b320334246805ca0a30cb4403893b1402283c8e183af1da234f4102924301d6414265ac3ad196a0a829c4c2d1006d3c061a48f00a1fb194487e8646a70f205c40a8b10a70b42cc9c1cc4914d14e061c892ac9b8b1d246e28d808bbf177c68c537f94ca194c6414fa18d2e3e8434d537d941e28344e3891505ce1b8a9bdc1e700194de63bd8858a6ef1ee43255375867e0cf402e537386960d2402e537188f22f4a9b7c6551aee1c0c707536d86ea0aca8eac20723a94dae0ef830aa6d3216442d824909de002a9b3c7610ec6002a622c57d17ba311293ecb6b0b4a2d7a026c04d24f92f7e0268bde82470134091525f809a497a002c04d00090d6602683589eb301347ac4f57809a3d5a781c04d1e050036026800c80170134005400f809a003a747c04d1d1d1cb6026872c9a33013468c4ca7809a329a630c04d18c1346e0268d1a980301346004bcd809a2f3260cc04d183100de02680368073013401c4c07809a301a02ec04d00b92f660268bd8976701345d948b3809a22ca105c20b066d4d96026830b061a078c066805ca6c71ae43b3936188721a629afc04d156e002c007800d005e1a629aec76519fe1a5421c8abaa6b701342ea85d100b94d6629385ef1a854b2e32a92caa6af08740b64a638fa2298a844c04d001e422273ac04d0c1e184473a4fd19ac62f441468fd0a6ab1c0c886535390b24d468b482baa69b192c32784bb0a3149ce0269272a693088410f82aea68f16e46a05269809a1af4934534186ca218299ec04d17661bca845c04d001e422a99acead0f294cb61c6830b04922182782c1131e094c9e1268190a16301342ed85df00b935560898365170a2e344098b1d101e2dfc98d87cb15aa17b41ba83871662461c13184e709d618145b68d550d3a2ddc39f90b11095355660b838703263c4c37c83091aaa167a992c55f1a854c7e3f7884b1b924bd298ec5d10b3d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c03b824f04960ddc1c68241070e167c2cc83050bda520c41d87e10d3a39cc7a294bb1612434c4078b00a907528489583fb0bda1a7ca5c94cd0d3a1f94a4154cf97022e1ca538b79168a26b46128eeaa99b3a7ca0f908f21a552e62f6869f0f8a1fd474f9436a8bf36345975437a83e517c79a439786be4bcca5083fb072e533ca66839b286e528c5378467297216642f684ef29a21fa43f094d7a98a0d9434f94c329aa1b0473990d2a9ab530ca69c0b31635534643f9499076e20eaa66c35f25e65332a67c35f25e60d941fd869f297e533ca1b94a314de166430294c10d861af436494c927f61f94a3754cf86be53365d794cb8b3e29be007800b14de1072a64cb7f0caa5042a63cb5517022d145c68b8716de195446a54c18bda1814a618b8b108e283463c8b5116fa2e249a38b6aa973220441d83b90ca1526643f87c4872f0e5c3f0807306be167c1cb8599293253142f682410496093c03b94a106ca0fec34f94c1297239cca5b90d39716211c5078e4d16fa434c5c154c5a98a204c4078b16a98b2c7c40b8b80a9871fc45c554c18f8a52ee43e8618a96f2dd43f78b8aa93301cc1c18853151f20ec3f4835b01f22a3c20e439780e60d7c2cf94a30b3217b41b283fb0d3e52dca5d839706fa5264a47c6bd291d52661b283fb0d3e5104125824f297151ae046946a872f0d7c2cf8599297601cca5185ed049601dc1b283fb0d3e0e5ca6086bd0d9239cca3993fb297e211c5078e4d296a30a4a4c54c186be167ca5184670b32528444686190ca252f607a812aa97752fc1b283910c0e52f4a5d54bf9ea22c7440b8b7ea97b2c1c05c8f2f02762bcc73b93caa9770feca0754b9a2561a72a5bc0732946090412794a107f61f1435c86c30d3e0d944299440a91739cca4594aaa96b2dfc8698b84a9673cbc41054b180e652be03b8618a95b2e5c96f54ab96aa2d145c68b791e8208ac5b754a98c422e0aa53cf391719529658e8aef1662299456a54a38836107c0098a6ea943119425c841ea93712e43e2512b88b20fcc20d4195a2561f8c0ca54839e8a39cca0f869f29061b14a4c8b8d16fe2e1442386fd284552667979425292f2bc45c38b331e722e5c5d554839e8a507ca26d44d160d0656a4b8195239e520aa4bc195239e0034a3a912b0fc6525aa39d49b28e5525e8959499292e0d941fd869f0fce5102a4fc12900b9527637f88b0a9370df45845499849e526422c8f5aa93301cc00a80110832016406b93dea92f06540f8912b292b1f8c5825493849652160f2814aa75f0e341c7800ca25744ac0ca801506ca0fec34f841d06be106c02d927508b2166408993af001a2aec0f2838d070e3d6ca4286c90d8652443f492f0a92317b4a47ce9f291b507c7398b092917211ca44ca0f1c9a19cca43cf2f16fe1bf45c254858226520e0069481870e2c12a3fc3050b3d51f65c18ad316fa4194597547196e62dc48328b28a83f507ca38547b9d0a204c58e5479908e2114a14873f285551de151809715f151d612782470de544ae00a841d06be01648955473a8e62b5c5c68b79163e2e045998b8704c61cdc18e9100a8e73a14a38d44717193d167a28b08a8cb22243e2545f935a311c4238b8aa8a322bc90a544f8ce626dc4578af515fa485455f512ba2564bce089810f0b3944ae008944e83e30e4c1c8800c832b0fec0ca945128be51940f884930de24ebc2cc41f180ea01dc1cf801106ca1a7c89580d700ae1f9c0f887eb0fc64bcca20d44117154bce36092f2a8d351a4a37c0b3163e2c54a36c621163151ae07b80d6a8d302cc58e546580ea065400a80110832016406b912aa8bf51440ca807500220fec3078bb10b3244ac24284e509d2137406b80f50fce517c23386490fd61f8c3d6885728c25194a33d457160951961b2869f0d8e21cc5c4946512722b4c58d8b6b165e3ecc71c5465935e5112a31c28b19c551866cc8b04a8bf005420c545d95ce2ba47758ade878b191c1e28648a8b7148457c54598a422d3aa2bc381272d51562908b0ea8a71fcc5ba5451832a01d41af8011002a107402c944f81ae167aa25c60f0b3950de1af859e832b50dc3f18194a873512c7399438a89b2c24a24944b941e211aa24ce4d288b39cca21c6771c3250f6574815b159d0656a1b87e7032a0d941fd869f287a511427392751716510c35d9440a88750dc3f3944509ce49d40ca943d0c0a2e2ca2384e109de17b41b2944306ea3a7c4238a0f1c9a1f9c34f83fb24ea3cd65be8f351711511e403880f16fd510e3f38077002a0fec34f900b00b6106435c9442a88b0654a1b943d002a1a7c2cc84850926106435c87e707f6510e5c5836528832df45ba8b891cbe0bb470c5075a0ea2df2a1fc8710c8d50f61c58b04a86f065400a94370d86106aa1bc195002a0fec34f841d06be106c02d84b90d721b1ca1b543b941e50e67268676a86f49d403b83650b3e166418485ed0c0a183c2779439029605bc3f4900b06ea2e2c5c48e9f283e50daa1cc36502e22e2c5ba931f0e922df2a1bc847141e50d672694339c322df2805c281111e1f120cad00b0fc606529ffcb4327fe2e12872ce731e5e507c8d38e8b284e508c87254319c9a19ca745cb6f168a2e045bc8f3922123a2a8d3cf2f170e2dcc5bd9319284e469aa17cb8d0bee2db2a16c621285717dc5b25429970e) (ReplayFast.packedGroup 6 0x535aa8bc27d2931544608985cd295d51ce08985cd179a168c42a860f001e2aec12382410d3a39cc41c8223029a1f845c78b510a4239a2a27c9b518b636ac5a84cf3832a12fc20f8c1d294244ac1af85a306ca0fec34f94bf289e54440898cf3001e530430286c30d7a5324a43929e99e717b4a5f85a306ca1a7ca8986c30d921af4a398e732a2e54645c294b519e62ddaa8cd487297e4a7aa8bce9f0fde0df4a38d4711599544e5c48241049e01dc08985ed0b460d9430c94c30c661f14a43881f21262e2aa88c1952a1f0d7c60e80132a130e5c2d0529f9ce64a7aa77d4311401513ea5f8013072e168c1b2869f0b42044c42988550c1e181c55d800f27861a7412083831ce61f14a43940f0d9253bca278b84a9df3df440f813b140241846de52f3935e31e440f94b4872f03ec08780d6832b54443f394ef2a22473c97995132a12540c1cb81952a1e104c03889e713da545c36186bd002e18846b0551780e24222a87d0a92a1d545650789bd187d53be8e792f32a2654241c594eeaa27473c9798397032a4b645ff92430b32078c85495130de601bc038950b2111544e0ca839725e62ffc96c806f00e2473c1c59246aa234bcc1cb835f2a1f1bdc184859eaa171b0c35e87849e433c8400552f3aa1206541cb92f3239e543c3f587e30a821eb4a88950b1eaa002aa88c39f0736166424994c315764c0c9d882b7059a463c0ab550baa1206541cb92f3239e544420980712a155446854859f01ae015c98a550faa1206541cb92f3239e54365d8800b2a171f8c8445509a8ea0e5aa54cb8b171252a45ba52f386be4bcca8395091eaa1662a84c35f2995541e12786f0aa0b372472f4a4597fe29142cc55038016139c958549d96362df45c48b83293a2bb2a80d4fd161153fe41185b9169a3b9c5a754fd95b2113457954fb85164f2aa7ccaf1297222c2a7bc7831a2553a6a748b1ca9eb539c5aa504da09a2bc28c7c3bf231d53ce58d8b7d17062bb414586ff279553c658d8b8b089a2bb2a77c60f248d53b658d8aed05160beaa75cb1d171a53a62268aeea9cf156c5a254e197022d145c38b790856148432d87371c7953366e4877e8c7f18fc5a154b997021bfc5c35483924e24e4793543996422ca47758b2ca86f0a2c18b82fa9f332d4458d8b7d16ea2bb414585210cb63e6472f542581662c7a79acb8d0fde2dda1e2c07707290e5e0ca83650d3e0e5c1e293df01aa1f9c5228599284a0dec3f1941f0bda3cd2a12c397078a06549ef80d5148a16642f683050fce033418491cf06ca0fec34f9425286e0e748e393f5048201bc1f9841500ba088c34e8e9f029a507c34f9439161150de1c69482a84b0e2c3f1941f0bda0d9479ac3fb1e69291673783f500e10f161cb87e7072e473c0ca8365148a5334a1283c5073e52e43f18e9f0bda0fec34f94369d172e347458b86878b0f142f6836507f61f8ca4454dfa61a2b6aa44d4bf0d3e3cd21e2d489078a119ca7043c58b3239bc26e83c4a91352fc1b283fb0d3e537ca4482cf0b3242a436491faa9134fec7398b8b291251e2a6fd4df0d7a5382a6fd4c31636166485486c10fd602caa12c3970fc6509290bd21715cd50968e78a45284a0e7ca5c85ed0d3e537aa72cb7d17122d045ba93378e064cdaa6fce9f06ca0feca1b5425a9be533452294bf072e473c0ca836507f61a7c1be87e329ca17b430293b1001e002c8c394c313c219543819424a9cb0e5ca6694df1112495ca7054e3971a2d147a092a516f1537e522839706ca0feca6f94bf29c61f8c34f9440a9c717b434f86b71e6b2e2ca618847141e393479a54dfa9be1b0ca70d0a90b31537e1b283fb0d3e5104a6186bb0fd6534aa6ec459291d53361cb87e32999536e3a48b28a99b473c522839b297217b41fd869f06ca530ca1b50cda19a4212a5cc0771cde1662a47c3f30879523650192df165d434e5bf874916ed2916a5f8397032a0d941fd869f27be02e40878a450c1e215442986071992434c007800b2606461c4f087030caa19cc4d68c370fd61eb47798ce2a1a70d9412083910f8a1f8c869544d865a4512869c0b90fd652fc56c8e7716362e2479793ca9993119425c8516948b0e5c9ef81950b3239bc25984e907ea137403b841900e207d423380cb00ba1fac3f18857148a2c14087838127fa515a522c7bb0d8e21cc0b5835d04450e5e1af8397199250343fa839706be33248698a4528321664a06885325e6224c30294ba948b0e5c1af8cc90b32503442985ed0fd2065443f87bb10fa51342cf8309060a03343d68a4508221b1c02e947f82d6088a522cb8f0d3e29147398b8b16ea2d445be8b410e924ada522c6bb16a22d045698fb3148951361af859f01aa3caaa06d47f10753326869839706be4bcc895819506ca0fec34f94b9299a5134a0685ed1992523c00784ef1d3e52348d1c6bf2345523e2f683fb0d3e523c20d54d98016005a664d4b9299a50342f6941f06be4bcc1b283fb0d3e0dd4a6c800f0c0a1f9409d94c9280a525c5068cc8a9b3106c35e86c929a31ff48fd544d872e434ca6694b9283e0d7c97994a106ca0fec34f86c30d8a1adc20d841f001e016c2cc84ef0bda4fec3fa87c505020dd43f2944ca99b52e4a0f835f25e60d942cc94c12977002c84454b986be4bcc1c59483975e491a869c39706be4bcc895836507f6)) (q (ReplayFast.packedGroup 6 0x560eab994d2ab033bc424680732afa166c304808f2b02402aabec0c701a2560402e4107820e1d8c3b091690576491a083c6f10de6124c246835f26f61fac2a3835d297601bc11e81dd0f8a017444780cb0b3618f4083557796662c9ca3d8d5caa8f1664abe859ea7b342a4368875d0de104beaab83c90ebe06549ec8195079255dc23384652a8e1d7c378920706be18442cb87eb0a8e0d74097810727ee023c80a89e8ab034054036557f825e041aabbc3c90ebe42a4378518d96ee350c5a14ce19cee2b62547cb672996332a1e4c19519c247ecab5957708ce11943f3835f0b3e04448c6887d0ca220ec54783c9056a2c128c6cce123f655acabb86b9231a1b1c0ca8b0523f61f9c1af859f083a016479d80110222186403b91eeaafb0444a35557799c255d63f3841aaad716643f3835e99c3463434f956b2aea1ae41fd8b8b298617b4a628b7d17122dd470c874919c155d6ab59575253e065420c80592aee2c12abdcdc9109955e63b4827728c955de3028e6f0c1255dc368859f278a557aabbc59f23e6557aabad56b231a0654abb84650d721b1c5829575183a10741af859f00b2016c79d81110022186403b84ef0326402c15c82c729a955de1fd869f08362e2caba86bb296e5392ab5d18d2ad6559c363957711124a7cab954a797022e34a538b971a8155de97695758fd65352ab9c46708ca191aab8cb011ec23cc2ab7cb1b16fa2d045698b89165e2bb432a87031a6555b6068800aaad7559c35c918d2ad30fec34f94411715559e8548419097e1662ab2cb1d06d22cc2ab1c7491c41510658d8b2f06d25102a65cb1706d22caaa2fc15b15dd46360ca918d23f61f9c9038a2506be184430794caa3f7174c60e518da31a1194a2f819523f621cc9038e750eda558613b87c4aabf002c06b555b9d760f62aa3c60710e2191c94fc5c9183947ee94f869f160e0fec8fd545f832a481c308860f28be4d448f4545f832a481c308860f28be2894a48cab70575517e0ca929f0d3e0fec5c491fb96fa1c0c70c8bf3291a2c6a8c6c195253e0fec34f90a90832106c368805900b612e425f931d175e463406b8011001607cc3b6827504a21f140c188650fd62e24a1a91faa53f1ae435d87652152106420d885910c2016402d931d10ca1eec43986110c1e035c008800b03e609440c787eb1712517c8fd891d16362b4c5348aeca3f7280456c8b1b1ec222c278fc8231a823a1a1cbc3970e7e1ce45b8439796e61d245bd4195832a150c1cb95471e3e51cc1f983f5002a47ec0ca84bf0b460fec34f841f29421b0c36486bd2ab61df4a4880570fc217acaaf8387253d557e007955d8c0a13c294fd41f290e4a7aa48c365179a017406681050b424704a48555b802a0e341bd9513050e168407d8309060a017411187e502d5556600689eeaaaf12fc2a1841ca53f4a7c58355518d861062a60c2470482088a8e0c387238147ee1cb95471e3e51cc1f983f5032a12fc2d183fb0d3e47eca6085c90ba6104c28f86cb2aa2554a78fc3f50dee51d45ca83090b42044c78f54c1832a47ec2d183fb0d3e53042e69555971e4356a278b7d21aa2e0aaa8c38d001e183c3bc84f0a9830e5caa39473032a12fca5091fb07e60fd42d183fb0d3e530497685cf00ba5544aa9d41f19e72df432a8cf2aaa3168418283090d3e0e3400784f10e6a1de43668e730fda05941118253290e553e3398bf3135e280c4ed8797170a35045bd554ba90e513c33954c1a982544e1c6860f001d47ee8fd8543032947eeaa383f5072e0654a898bcd23f652060f186f6a3f7544c1cb8195179a0d2425f841f0d8e1ae4a50954707e60fd400a947323f60ddca8b800f0fd213bc0b585a10612553a8fdd54b29020e7400a87e905ba47eaa89c195097e107c35c83972a8e0fd41f994a12a960d941fd869f2a2616841848bc92881553e9c6822327661ea4aa6c4f1001d544e1cb954707ea0fcca50954b032a044ca609475172a1d8400754c182260d94a0f94c12a26003aaa5c38d071e003c307876b09e138365c38e0d171955263638418a8e7044ca395547832a150caa34f118c1e1dd47885547983a0652aa2d47503c6550e37986f709261e12aa0c3090b4154fe7098b00aa7b164437884ef0f09546640695112a323802a9dcb1b1c022bb2a84c013092a5422a9ccb6f16aa2bc44538b32aa6f173c02e5535989a36aaa99c52116a554c65a98e8916d9548e5a6952316a954be700952d95d6384c574552b8ab636aaa94cb5116362df45ba8aed0a4236ac32d828b21d95496a92952790462e22a92c9fb188e21145c555239cbe2d2a1cfc075073d54867098b16aa3f5174575551d96fe2d0c5bb8eeb1709546e1278856877b0ef41df864eaa1f052c0375507961e2d542268ae08a8b2b4c5c18aed27a62cba1cbc195072e543c08985912a0e15145ca8f1f89de003a2a2c397032a543c2c895070226546c9ad8f1f0a8a17242c9951d10aa299aa8ec08f1e55546e60e80151eaa003aa87c1950a86543a78fc1e11e3e0032a8cc93705f15446191831d15b9535e4068653257d0e5e0ca8543072d4ece12793b2873f01dc1cf52f3a90e4bcaa39c075021e39bc2d04cf397124afc5c14397832a12fc1fd835f2256528460e841f00260e5c67985a10fc21a7ca3981130bda17345e69511001e0e6c27795170fd2) (ReplayFast.packedGroup 6 0x5444ac08adaabe7208c40f8e870dfe2c6447c8b2c9d473a8c579501d9026421480e8842aac72d945899563164d57c67388b7516fa2d045a887490cb64adaaf7cb7f16ce01e45a655ed804a2bb2af4c8472bd2532aaf5cab7057157a63a495daabcf1bfc3cb4d5d9aba2bf2af2cb19089a2baaaf1cb17089a2ba2a7cd4f9163d57865848ea115e5577e3a48b00abbb2c7458985b9161d576e58a836916515766a098b8aabaf14845aa5577aaee388458e8dbb16255756304859b2afa04243d287a70c99574e2268ad8a41b124c90655d183ba09be1378222a6f74dec0a5520b8926482a80ed01d1659573e66d9303210a4ec2adad5cd0c1256d42cd55cd8926572e3028598aa1f1bcc8b4950f0f0957262cd859f0c1e39baae3cb65187e2ce24bfc28b12fd08163ce82050f2957165a48d6715c956fe2ae8b50ab5b0bfc17d823103b1313e280842b00f2313c2275585901a5612ad1c611032a481a706c00b01963832ac0c32d16153f467e88b98918703e4461556b909e0f62aa4caf71a862bfa9d5c64910ea52f28fdcb4b16924c9459a4c3d961e0c8c57043d1a756057a144cd131eb629b2083c3d123f6041c03a8ef11cde12349fc4107820e0f443f391fb083a0d7c02c805b0b3e560406b410787a247ec08381952ad60a243028e6f0b3e1f9c61e91eb8d9a444ea488b04987b56b4537428987a247ecab585ed020e065434f82890d9a30f4a5b94c51ce62e2c1cb8843141e26f458291eb16e930f6307949118790a261e887e705120f4420d86c129861fa4a69428987a247ecab58107032a183c737859f0fce537420e841b14de016c360924d0ef60a247ad81f3197b568c12849fd8b722d921e8c9fd253e0f4430495670b36119c232911287a3041c1e889fd2a9232f4a54558fab1e2d4a98ec6f104921bda65ec3d113fa5524adf94c30c0a53740838cbd263a5714005800d26064ec422687eb135557163b986f32b87091434e55bf820e0f444fe9549253e559c2cc859b08ce1194249848d0c9203d402e955f03ba1bcc3b994a8aa934a7c3038bb12ace16642cd846708ca1234324810901ea557c706d5ab00b927f61e881072a924c744fe94a890f7002c43d497992f2383243dd1871ac2003443d93b0ab7b0774ade806e93fb27f408383d12a924c74365846508b23c4430895572b7e151c73a86110eee560c378806f2b83165c04755bf883a0d7c02c859f0de21ddcaaf55bd82fa052aaddd58300dd56e65a98d6715dd27f608383d12a924c744fe94a8ab6f05840a555b580e61e14abe48ef91de05e2ad9c0730f0927f6976854313f956c64148823101a4bbaad7cb191c022baaad5c7772b530774379559581a201b2ac8cb1b17122dd4a6b8b8293fb0f44aa4931d020e1b2c22c945308ca3c449768417032a1a7c2cc859b10c2216c39a87770dde2254ac880c701a20174036827902c2088c0a5831502e22c6c5c48b751706203497a870d13fa26eaac9c70d11615646a489246a63b1b047898cbd21521064ab386f1263a01643b981112abd5636ac68ec6aa930f4408386d30d9a116465e81952a9256343f5939eab1b3c4c5148611109e381c37982451a2555261e881070d9a32f40ca87eb1d8e4e7ea6194f0997b3c4c60e841d06be016c37b8ef126f64c521e8c107297e06541fd869f2aae0f44ac695a90bda2e2465e86090c0a39bca61859f273e1504ac886c1292255245845491a78a5242ac8c41900b212e4ac8539fa9860fec5c494bf0d3e106c3f68a6f0d822e2c9cf9549872e565265ec3fb2b1a56a42f695570d3e56ac3f593df197a1b04aa45489972e22c265ec11111160fec2f684190d962e2c9f794890c322c6c27584ef06d21a749699593197a2bd2ad5c3fb0d3e56ac3f655a9aaae0fec34f95670b321b041af87eb2a915636aab83fb0d3e5634ad087eb0c1e39d4a6e94d52a932e24a4e9435140153563bd81850d390f4608386d308b21b340ca869f2b5256bc3f593df07a20444a6a8605160a47cca7b43d18da6119422c84670d9a1664a6a8e6f293e55cc324807500ee1a74446812907a2552406b55af87f610741af87ed00b216642cf8ef10bda56ac302955f2b5b47cc58255aba9862d445c58b89290e2e3c58d90d5268616e45938c7115f956a6ad08e752b4f1decad2c69d2b47063c58255a190c2527c2cc557587f655d2ac8c6cb215252fc1fd869f0b3217b43048605171253dca6e94c3030a1a7439a959117165656aca8842ab3f3934ab855919a8e5642acecaff2b372c1caccc6211605565e3108b2cab2b0bb4ab855939a8e2cbaac8c88d21f9563e5a78621169556361fd8c1d2aeb0d7c2cc8607281d552600882b50321527e2748e6e8c2f185c3c143c98d8e55d217bc92705ed041e08391fb07921f9c20e835f00b216642cf8ef10de24d9c79d412f8bee2bf2083d557020e04bc1e4949f1de212341af90a92a92119c35c958b0fd65622ac5c12724815626a5b94d2a93f0f240ca949f0ec64d9c3b09169001a561e15d89eea93f041c09783c90de212341af90a92a9215043f584650d7252dc58d949f0165561619182fea93f22249208891293d560e9bd86f2820f555c1e481072a921b1c02c805b0966559c2cf8f3b2b03004498a4107825e0f240ca93d908ca1ae4a5b81071de20d7c3f585472b021e94ac1860929a5))) (q (q (ReplayFast.packedGroup 6 0x444c0839631032a559c2cc859b28fa119c232949f01a603340ef830b0692086419e87c527fa223ab1ad45f0ced06e689586cb0d9a444c083963102c6065434f96351fda167c77880cd2c7e06e441d830b1d9e27d4a4286051126347c58256418a423cda0dcc107032a44acb1891132c6a3fb42cf83070d9a2c140bf82b30372052ab1fc5ed296e0feca0f8b892c7652cc18a830b03be079402e800d082e58f6302940eac7728044fd8e4d188e3ce4b1cc397108558d6a3e81df06160d24a545113ac62041c0ca95c901a6444cb1a86c721522ebc006876d03ca05f413a8250ac6b444c08395c901a658c48958163032a1a7c36884652c6a183cb1c8a25001958e6ae480cd07f639d43b681e506160c54b1b836304e209440c48b072c3e2c02b1bc76d10e65582b1ac1952b41444e08395c901a644ac0ca86cd2b42183c889563396fa587c5c45631820e29147f6958cabe317b430295f1171551f62cc859b0966033402e512b820e06548958f13145a51f40f5800d2c5b034c18953d98d721aec9ec558da56227a2a3ec10713d20354958835f0a8e023aa30cf13032a563422c843ca257041c89586b92ace42a477881630d764ac44f4841900b605bcb15876709d65182895c107032a44ac9ef80d301aa58b44f4947d0d8258c4ab34ecd9b4a1ce47665631830258bcb1581b91d4a2c12b17c4eb09de1a72a3ed3df019a0fec369841700ba077c185833d28fa2e2ab16d5a10c1e53744f4800d0ef60a22895c10702c6107420d835f2256016c36092b11de216640b789e92c5613bca30562ba90a062c006562983be052ab13cb0321662afa707c8090dfe383c7734cdf9c4e337ca8e562590b621643078f5d0f01588e35e841aac432e2ca298ad315da2dd45be95d925cb056c7d98749101e496497241af835e0942a2fd45f15a95876037807100da53dab0acb850e722e32ae5c8891e39568eb008b4eab0f271c371543f865a3b9a832c1eb0625058e3f5816293e31c0c5954163983a058c233841a82c71f940b143039ce6521c3398bf3135e280c4ed830315aa2ddc5c28b7f16621cdc7284303a96635dc4148303136316e45a642ad93e6267400b89ed13d6194c3868559136201e20b1c41b020e0d7c95887e907f6058c35c943f0836058c35c841d00b6041c3f4819506be4ac4b0c95872aea0ab419d830b13e201bc0f749f186760c2cb0c8ecf028e572ca4242ad8d821ae41fd888d171655cc30282ad1326278400b906513e10ab6006818b03ca5214156830aab0f041c0ca835f256249d4016958682c7041c1af869f02c65854ad1961cac3f38645cb8d76ac3b1fa41fd92b113d249d473987891716586c00f8b7515622d445c48b7d16d6585e3a48dd31b75568e0ca810706be1a7c1fd87e92562058cb0a89e924ea39cc5d795a3001a0794185961b029a585ab0dcb8f0cee513c5a88b890b722daab0bc315001a52140c48b7d160e50d45008d76ac2b058c08387e906be4ac41fd943f93d249d4a074163883a016c08387e92942106c0ca835f25620fec34f81630d8e50fcb0a9617283e39cca29814d02d2051c1858315171619dc4d68bf3188e280c2cc85ed10862df43a48d7716ed585e083835f2c324ac42cc860513d20034a4281891609585693a89e882c7041c1af9619083a01643f4912b29424ac436696152c1249d40b1877d2aba585ab0cc0d30c121672b0bd48502fa21eab0ac6070b3a192432380d310ea04aab09cb7316962dc44fe8e5aac171ce45815485a90a0032a1fc607287d50b63af93f6a7ff49d403890e58de24c743c241a781a604aa083c1070fc2069a745ce8b27fe469ca1690e4a8d34feca34560980de01c4036887a834f041c3f181a6aba758249e9c18f0565312e56b8af12c162cca0d3cc4b020e0fec34f841b0d861b2435e95d327a6069ca3d94690f9a3cd43f78b73169627f495f53d3aba6041c20d86bd0d921b0c625819527a63294a8053d3aba6041c20d86bd0d921b0c233841d00b20d7ca508c1d189606546f694bf0d3e4f4cb0482b4aba71f94083559fab3e28020d3cb8d16f22e1c5aa8b6f0ca63a140d354e1a9c22d529e9cb071e8a2c24ae98ac1162a2c7c58c8adb16162c5c39f93d29bdb4c749068decac13200487e5501a7f65402625c1072c12312cb08c6bd2c1f1f8c20d56098fc2041a625c1070fc6312a9f0cacd165229945734c7782b631dc5324c4b832a041c8b783fb0d3e107420d805900b61b0c3648c4b10de1f9442d885927de18448c093e0989745bc62587e529af535ca6f8b13162a2c3c329960ea9af58245a98b4b29ae2d3ab04d6092c222ddc56a8aef0ca6056cb07c5212c1d5846406932b2bed5826b048b68ac1f15647344c4ba2de57743f28c4b16a62d2c5a7960d958e2c8c570960b8e1a41ca625c9fd2c0258242dc8ad516622bbc329815b18962992b04cb6d15962b946cd8b26ac0f39cca4389fd2c02581c2dc8ad516622dfca5a82630e6e26bc4ed8796ac0f2db45658b2717f20c741319100989f3efc5868b1d16262c545878c4f163158164fe8b4aac072c1ca0ed41d15f158065c285b916d127f64fe8b76a2df21b48b75339a67223e2affce85104557f647c8cef1c4157ee39f8e20abf33a144119511163e2b6c8b28b0aabef208ca888adb1a7a2c2a713cb77170a2db47138b42abeb) (ReplayFast.packedGroup 6 0x1e948ce869ca79b022c1fa83c90fce0ab42f683fb0d3e107ca6193cd27f32e2c44dcb7d17061bf444d53cd8d720bb604583f5055a3bc40ca869f05da104420a86d12be24c0600790c3a78a2c12176d4b701160fd41e487e9055a17b41fd87e7083e1b1c5c58b7d16ea2b4c576880f0e92056c42182ed20dd0f2604583f5055a3bc41f983c90c1e003c861957508261b2c970d4d50da5430e04583f50b3e033415683c90c0e3bc4307800f07e606543b695a507f61a7c73990c32c360534980841117122df45ba8b4116a24b845b5530180ba076c138822324e61fb2861c76d07f61a7c20984150da2017413693fd17d53c3611f822289f70c5411143c981160fd4156859f019a3bc40ca83c909f63c3486184110da61fb49d28b04a1870fecb1e800f032a01740ed87ed24e60c2a786c3fb1712521ca0f81950d3e104c3698b0516fa439c9d28f310f5a2cbc5f993cc91372df45c1889b1e6132f60ed830a990f0cf4137c1db04dd13eea5483c981160fd41568ef10b3e06541e487a50f764fe427d8307190e0cec65e4c878f761e9464383f50b3e0c1c7789375197b223c3028cbd001d13ee9fc86bb0d721eec3d280cd07e600540ca869f09f60c2c980805b2b8607ba27dcc87002a05aca0f85ed07be0fec2be805d03ee088c0e581db001e131c3028e7114a62ac45768b8916fa2d045698b6b0e0619547f989ad136a393460489a921861b9427d8f0ca7f30fec34f93fd27f150460c18250a7f306545c5830b039639cca0f83fb0d3e2e245be8b751c321c0c3a489ad18121b8a9b5cb53166a4cdc5a553018fd6107a972c5211a854b86381822a97d7076c0d782228967056c56943c981160fd4156859f019a3bc41f9819509661aec5f583c924e60d0c19d84b91e6729143b487c5047e1a72522c00f05022a0a1e4c30b148a08f41e44a45802a29140f74beb89661aec04583f50b3e3bc4066819517d63ccc007876925c2016c25c956106c54b86259808b07ea3bc42cf80cd0d7606545f58f33001e1da4183805d043232f2799ca8304323cca5f5c01502d62fac799c05d190f10543f64beb948a09c41e48222948b321c00744b381160fd42cf8ef1055a03340ca8a450966104402e92730616076c1078a83001d12ce0ca83fb0d3e1b445f584b3001d291604583f50b3e3bc415680cd032a0fec34f8a4508221b1c02e93fd002a05ac643800f03b609c41114c879506083c1854a45948a022c1fa859f1de20ab4066869f0da218645f5d5f11506105413d805c9507138427787c4948b022c1fa859f1de20ab4066801507f61a7c302800f148a1044363805d02d6076c13893fd0445291604583f5055a167c066819507f61a7c36884b384ea0f249fe830a8793076c124949b00b90ab6778920d263a003a101c273222506e6a7a94e0811706e404584b30b31022e0dc87e10115058e5b88b81167a2d9c5bd8397251a30fa045c107055a022c7f68ef1062a06e40b1819504060f24307800d13ce58443fa96250fc6087420d86c902dd279e4358e82879306e4156808b062a58442f683fb0d3e0f244ced41f1ce658fc1cb899d10863cd43f789abac3e2dc24ceca0f141a393463c94b32969080e7f692b107f61a7c4f089ed1012080c4ce801729661bfc5cb8f3284073fb44d58202855b022c0dc810702c606543f082ad148a4daca3e42ad87f63fb49588ef1055a45bc30789e7260200324f3c69f13c227b44f58809133a005c32a92bf0b72321a4cec69f0d861adc43589d3133a2164381842b0fe61cd463e42ad9fda167c0668ef10bda0fec34f941f055a080c767830b03be079402e800d09d613bc302869d27f6521c7458e730d92105ca08963b103e568ca2189ad136a311c62d942084073fb495883fb0d3e15f44f08935131627b400b89e70e721bfcb048f330d7a1afcb118bf3135e274c4c9852d1406276c541820293571adc36292b129a227ba045c08b020e44ac0dc84b38fc60d7a1e4c1b9055b1b0cb07408b8372041c0ca87e101161664259936481170f240ca81071d8206e41fd869f011645bca3084650fc60ab2045c3c9032a041c76081b901164ac4b089608879306540838ec103721b0c20d87e7079221ac5f543c98372041c36190a925621b144c986b7133a0fec0b189ab02b641bc4d68c4713da01c403795670bda3bc4aa8805b00b2279c3f792e0837306e4083819507924b9489584b327f150b693a859720c94b960dc8107032a3b0497252e1a85a4fdc9d8873525c14b961e48107032a4b929fcd12b0b2e419418981e300ba040404789e8a5cb022cac6512b8b3e0c1c37b44658c2203545f09502879306e4083924303c6166c0698599092606541858bff043a27a47ab8f5d001906e60dc943507921192889c17d04a11196a1a810708ca3fb477885ed037244ac88994b72c62058c0ca83fb0d3e4b949fc883b06163b3c24d8b8b10fe21f40b39485098e294c5588aed16fa2b4c5978b752c42203c6e2817506560ca45e952e58bda52dc1fd831506822e2c5768b7d15a64b945ba5435837244ac88994b707f61a7ca1a86c729ca2e2ab1fcb812c3e2e32a1ac163020e11947f6859f019a3bc489596311ce606541fd869f0da258fc1858ecf02ce077ca42805d0c0a105cb0d945f286a28045be8b6b268e2d42b1fc3fb27fb0c54b1944658372)) (q (ReplayFast.packedGroup 6 0x439420f86c1234f530c3f494f0a3031d7420f86c703263b8615d8b049d131844a6185ed0b46078c5e68b8b1712201c4218a0f12f62dac7448b509d17150c0454a4597123a14afc89fb188e210c5c542ed8116065408384bf083a058e2c9911526b5022e04583f505da1f840b18598837350d45774163948a022c1fa82ad05da004c0ca83fb0d3e06e40b1916f2b92184479d922500ae03d474584130d921af475587e51ce6521c33989b7124652fca6b95dd2c0e4f845638ae120e62c8a755c86f07b2460442c4e8bab923cec02c86518fc6107a0b1c1b9148a022c1fa82ad05da06540b1807700e6194430c499da90e4c045c246518fc6058c1fa801329422674233859f1e7603d43fa8650933b01cc9b544119ce650c20b1d4bf0bda0fec34f830308221f8ca6484150d921afca638e73072e4feca4d91a7133a313c0b1948b141a0b8c4e38eaa882b1a7c1fd94c9002a525c20a86bd03264fec833946e882b0feca6487e50829337e3f880b2882b521c20a94250166578caf28b0d1dc22c4a20ac7cd0ce62fcc50187f129f11046277878286071814304800e837306e404583f50b3e03347788a45055a0bb40ca83fb0d3e1054745860f001e1f8c18186c90d7e04eca488fbf19be5014a03430387f61a7ca5584110d7a017418181db295f0c5418554ab8d9e50e63fa9378a86b2d0c5a98ad50c4a2db2a03c9db280d4fe6a1c8b2a9d1706e404583f51de2291415682ed032a52bc2f683f51de2003c27794970ffa0ad220ac1b901160fd42cf80cd1de229142f682ad05da06541fd869f1d16183c4378859001e09bc9bc8735048639cc20a93770d923b4caad8fbf062a337c29096131c7a10acb0f8b3ca6ef00540b586cf08224dda20ac86f10b2092420984150d9e4dd475d94349d1706e404583f51de2291415682ed032a4fe4a578e8aa94716e457c530196fe2d0c5a9930116d926c64d88b669d1717b41fd869f001e13bca5186c90d7e3a2aa51d41f002a0fec34f9497059e0acc3f28193290e532435e841f00b607bc185831529665186a308a00a92f0fcc00a91a31612507c1fd869f2936283c72694871ce619ca137c33b05aa510a0dcc08b07ea3bc4302800f055a0654176916f283e167c0668a450bda0fec34f826f0fc6525c36486bf290e39cc9fd81b9284658e2a4bc3f51de21814007916f283e167c06685ed07f61a7ca5087fb0fca51f4a4b949b2ba63a7c79f549ba7f658e2a4bd497171951f6a438a0f28c3393475fd4611e622ba2137c5ed07f61a7c443826f0d7e0b5c1398ebf133909be443941f07f61a7c1378b8d1e722fcc50194b3062a1ff4a21426fa90e221ca0f85ed002a0fec34f87fd0fca04ec0b5826f23e63a7ca21831528c226b45f98c47140652cc5bf8da5170951867988ff3159d510e185823d07a9509e59e8acf15d22d34290855d00a509be1fd869f0d9e2674208831504dd4dde9ba826f84de01728f5c1db00b9425e13b83d8948b022c1fa8a4505da1b0c00993f9083e29be02c9096948b0bb43f082ed0d864fe420f805b01160fd4778937714de47ac362861900ee1fd452251eb94de0bb435b86c301160fd415693f91de24ddc3628015032a0fec34f87e52956507c2f694270c3201dc0c991eb28434cfc58351eb9f7e39cca248a01141e210c8f59443136a316caf78749268e2d929fcc7e305d94dde30789e7001d29be17687e101160bb453783f50c121b0c3f1936ba946167a8f5d36b169929be04586090c0a003c17683f50b3e03340ca916f263a1adc36286c30bda0fec34f8a6f0c761f8c095941f1ce64fec44182770fca47ac3e294f50e6a210c5078e4d289258d28f5d41f27f6220c13b87e50f8a1cd4a718843141e25eca2495b894df220c3f194a10ff61942176c08b07ea0bb42cc4a39a9862c6c5c48b7d28262cbc3819342909f4ddc32442ed81160fcc1fa8013032a0bb451c859f1de20ab4912883b0fce1fa4a51942127f2183c4278a6f2b4a47aa9fcc3fb1de2167ca5194210bda4fe2a10c86510fa1ae436395889f3352dc58d8f992bda2b4a51cc2ed01160fd40ca8ef1055a28e43078607001e5084a30889526f21b2c2099574a8c30fd4778860f001e0054009859f1e76015c0f980f5244a50d4aba84130da550d60db82732ad5508651c86070c1e332404583f51de2003c15682ed2c6e0fec34f8b1b17122df4381948d17e63cc251cc08b07ea0ab451c85ed07f64fe634f94c327f128e61fd819501160bb41fa8ef1055a167c00992251e7603d451c805707e655a435d9421111e52bc52254218c0a003c3b495a4a7072c7c5c6963f063a2cca51cd3cd1472467435c86c72b120b1c582519d94720af434f919d0d762c6c5c48b7d15a62c1438182c71e624e0c57653cd911218141ec8277001d4676368827f07a60b3458241b784e60f4c0db8250879357a442142ed81160fd42cf80cd07923bc41f9819505da183c00795a7144a1b2c366841100ba0d24136883b109e2faa176c08b07ea0f243f382ad279a10441768b51233a2df45c58b4117062dac37e93018caa1ce48a7519d832a022c1fa93cd08220bb43698ef10c0a4c02799c24504921a72176c08b279a016c1fa83c90fce52841568ef107e600540ca82ed0d7646741a08f33295e0d044178a44a7fb2b840ad8ac69e6721f4799519d9076) (q (ReplayFast.packedGroup 6 0xfe403754d3966a16e459c54d1aa062ffaa64c38d296b0e3c9235089a1122ebaa55c60f0cc5528600789eea9370e241c3800ca92f51d408994baa1cb12541fc86f109da4392a45d27503d6052c24986f3049a1e12a38ccf1108951bea2086e0a89f166c2cc80cd09120172a20c5a308ee1662a1ec2bd056550d606a8bff222a0c342d0935b25e6041425a85eaa7b3034c002d11500094f369798468a73f31e47735377867a3b3cb144005800a0c32234c64d08d2192a5d0cba100e14c560698379024e0452983d24325e7172ca9b5213a8ea47fe3b192aea34f124c909509786ee425a7dac55b1f6922de3a888b6a33b1d5444c51818e9238f2844c48f00e13c36247800e9d17016c9834b9591220172522caa9149641445bf4291843a0d8a0cac0d51759041e5ba877f16f9022e1378107011612fc2a18f0c820f0a440458195020e216c416819504de0a440838ec710c2527c3bc9207255a022c2d18a450d3e0feca5f8cf2948b12fc70885a11473034c8444467801e034c2d0410784de022c08385d3097e107c36086b9234e022c08385d30b9a2f3413784bf0b460fec34f835f083e520435c9554820f09bc148808b097e168c0ca8e8b020e004c1fa85a101f6035c02e8109298628e45ca8bc927b21cd4109820f08ce1724209888b0da60f6452293a5161255dc50989a916822e0c5b595d91b95119ea50841f25da119c360864f273e22346388b04947312fc1fa85a101f6004c06b94c30212168c1fd869f230217242098b8b2aa61aeca698a39271646728c0c3fb0d3e107c35c93149d17022c2a18e8a9dab39344d24e8b811612fc13782910b460fec34f835f083e1ae49768b890b9e0174a408b7d294e521c6dc8bd794023934798426f97ae1f841374bd781160a441378195173a3a2c1af808b097e1074148826f0b4217342ec80130b460fec34f8bd701ae2e3c03a8ed521ca435276ace8b06be022c25f841d052209bc2d080130bb22f5c06b80730b9a00542d181951daa46045ca4ed587f61fa4a628b8f296e54a25ebce8b06be022c25f841d052209bc2d08bcd294240dc0ca83492902034c5eb86cd0efa13c4007826d17d52f5e745808b097e09bc2e6841f0b460fec36387e9171e513c42fcb7515a63764576426f9d160a440ca885f04de45bc976426f84de3a2c04584bf083e217c3648ed5083a0054009846729420d7c14885a3032a0fec34f92ed0b42173c06b807500e6042487281930c9e5314400888705722c1cacf8f1e84df3a2c04584bf083e217c3648ed5083a52841af90370522168c0ca83fb0d3e4bb42d085cf01a601749fd94810efa13c400781db17ae221c137937697af1df4a43941f1ce6529c979839728e226ec343817104a2094caa7485f9d16022c25f841d0026107c23394a106be0a442d183fb0d3e4bb42d085cf17ae217c06b81090c9e21c4ac8485f832a022c25f8e8b083a0a44976903717ae173c02e835f0b42168c1fd869f01a6520442f91fea62b56fc86a51ff9ce64f3242fd31510e2217c0074bd7811612fc745841d05224bb42e7835f0b42004c20f84672942168c1fd8bd701ae01d4084864f23fe3ca487251ff8d3e39cc8ff93cdab7e552a8ffc69f294e2224a204bd7a952022c25f8e8b06be0a4497685cf00ba520420f85a3032a0fec34f86c717ae4dd413e88892b7e0f548ff82c71712513cab851ff9712513ca224bd79d16022c25f841f0d8e0d7c20e829125da173c02e94810b42034c00a8467294240dc0ca83fb0d3e50d4939830b04222f5c9e687a523fd50d65c4963328672cbc1968aec97af2f5c0c9543197162c6cafe8b2ea84b2d242808b34a80f190c1ec540597022ba48b28b2aa79b168406993cd280a3c1c00754058a1a55729e6c7bd04e255329b5c653187d4c563b5885d0f7213c2522d5d914893cb69ba81e31d8205ac13e937504453c3635e841e9dab1b0c20f4eab95a22e1458c8aeb02b60b0c51a4415a6ea0c3a148c2910fc21052328cac7169a2c8c9e88ae0882b1054308860f032a0a448b786510116164c2c884bf0b460fec34f8f0d0bd6015c07f8105083e107436486bd001e3aac98e8e73290e19cc4da8bf318b6280c18694bf2be654c220ac2910fc21052664d43d1cd110563288291011617b425f8195199252c4786841d083e17ac00a86c90d7a015c796953d03de3b5420a4f0d8fc60a420d4c55f03513a261ec880107a533263288291011616442f684bf0b460fec34f929f0b920c0c20f931d0d7a529c739941f29364bcc506465181160a4425f86c30ca10a4604593150b9a3a2c5c782911d12168c1fd869f21a92f5e1228f0c85db0d245eb42918522022c98a85cd179a3a2c7448593097e168c0ca936a8523022c98a85cd179a0bb4307861110ca3324007876d05214dae5c783fb2986107c35c9115298a1fa4a9453159d163a241fd9315281e022c25f8e8b262a3a242d18b8f07f61a7c5c4841f289e1ae4a1953159d12022c2d183fb0d3e181ca0f8cf3011612fc2e7805d0c6a18c431982ed06063a242d1819507f61a7c13887c50e6a4c54303941f298618242f68b89294e210c5068c791e3e57fc18a93cca62b022c25f85cf00ba164c0ca9114a603443c5004e8985da00540458591097e06541fd8b951792482c98e87350606003c3088e8b1d124c5402b85eb2302) (ReplayFast.packedGroup 6 0x1fa441d91a715da2f342e681571e593276a5b86d108d24b745698b2f2a4a2c6c64e95a78fd22bb2a92c6d108d2022cb2395252a832c1427e8113070e469ca5d552588d21b440459647160a550427e52dd8bda4b74aec4f2d9e5a2c6aa16d6070692078c96689e91d824054aa0831101a6471a234d4b70d3e15f45c484692017402ca0ccb7516fa1d244038ab114a6578c4218dc9020d402e5c48ad3296e1a7c805504f95da52246ed500b8bda294c5588b7516fa1d24329958d1376569c0834fd19392303a470cb971da111a65c4880701162b4c36894b711c22bb40ad84691fa2402c8278b1b01660c8c145856d0b9254942a48a0f01222474153504fa0161b44234964f26ea50649b2500ba96e1b444708ad315da11a47e88b2f193a2c1458d904f2cc652c48058619022650b48f7500b911e124c3b0850b15061bd4107900aacc75504a1a93bd0ec21d8ca5d964b81a64454a7a53bd9eae4ef44f4554187120e1ca5d84930ec2550437a504f8b925624ae68609242652ea7e8c5ed2b125762234c8e115da2e244038b750ca62b4c5588a530da252dc34f8b5108d23f445b596612c7a413c4c389bd02ea2e3c29095278aaa42bc890504f900e28045078ef911ee4a1c4214fd191c252dc3688b7508d23f445a88aed1712201c3298ad30d3e1484a928a0f1c9a265caf6904eaa4b211ca9280251635413e5768ab114a6283c5068e4d215e31e442f8211209d549628a963126ea592c4234fd195a62bb40ad8b8916ea52dc34f8bc7965e50cc7d9965b16a22e2440386531562294c2909527100e2f1c50788f72cbd2f1e48e9259215e0aa42028bc688d357642f68aed1712201c56985152c623f444449613279a1cd43b087631e5a52ec58d81270646009423485a32a493cb6ab08f2c9fa32d445768b89100e194c5588a530d3e2cbca198fb30c023f44a93c5c12bda2e5ca934fd1acb6056cb2f891d137a49641548175080a02647e8565f900e2804828965d86d657c2a0ac91d20a123863f588e0a3231d4c218868491c32e245ba8ad30da252dc34f8b5111c24644a0a8b1b2cba2dacb1e88071562294c22287891ba623dc3298b6b2cc216e44038ab114a6210c42387552c86280450285671c9a26a4b22565d96ea52dc36888e123225762b1ec9970e32597aa0ac33b2bb25054b108bad06161234b3180d303d2469c007541596d62d445c488071562294c3c48365282955861bb83792975464628a88892322182430294bb0ec655828c8c5152c624e2c44493cd2c2609f43b087632976049c51ccd7f160923865a886d51712201c3298ad31562294c34f857d165e596cb2e8a3916364d0c84293390e2e283c50685c3137a012c45c896d11c2120c26887530d092386329852112920a3c44f8405085e238251ccad317122cbcb2d88070ca61a7c51c8b6b0b725984b33962100b61234288963d0e6a1d843b18843297628340698c79232158f6447963caccf201c5588a5306ca211c5078a0d137a31e40ba8dc117a22e642638b052ccb0e24a4bc387297528e628a96312c4228e43029496acbb597428896312bb1598e93a80d513d159765c48b512cba5762b30c7172bda597e5cb8da0acbb17b4b2d8ab114a61a7c51c8b1b2cae170c2e08bd118ce283c50689bd02ea1804b2c4c6786d2201c5588c9118cd596e4cb8b972c4959664d7899717a5595e58d831d0daa201c3298ab114a61a7c2be95ff2bfa28044fd84db0eaa3934af68521173224344b2828f0906358c890840511c128e6939965717fe4b642cc89e9092607ac9098a390621595e97981e317924b3418889e90b2a49d2b2ad35b248554de0669536aca74dd49b256519b162f4ab27c71f091a144420b85d10989593603f80810765592e1b29364ab13172492b88892b11422e005908aac93132c34256478e3a123428885d709895916313889912de141420684a90ce513f69b28f0109f9590e7ef8f80ac7f25bc282563da0161f1411e86f4ac7703745e956379a322e52b1acf01179958c638f808b2c21589638c832f1db1588e40385f917322f442df8331104505d60ba875525e958869399364ac3712bc33956138a2a22249e6872111214f3602e81292799584638f848d2c1f172c2625607979a490a96ec71d0b9a21f441d846901fa166c2cc8109091a30040954dad891a131212ec25d25b9084619a8dac810f084404355f19b822f4aaf6c40d0e2e19caaf4c4d32325578e4078843141a271c63c8a0f1c9a40149658e191aee303c255820701e213447e3cfc72325574e1a0883aab930cac1d755a7a7d642ac89055a58b92495aacfc375061556460ad92caab1b271c63c8d412882303aac4cc690ada17244279575821252f27fbcff71b014e7e61a8c70a6fb28349be939eaad730d415a556995ba22c45985563858a0eb27e4cb7b16ce3f243ca5551939628421e4c3c90bee558aaa1c5c30b8222d29d1c31d2745135e96d84d713ba26f43bf4a3d857628f4aa881892a85555607d85a0aaa7032c2cd4507914a25d42834e2d9252283c17c8845039638b2aa8c1491479553e191828b05f1141e2298455094a141aaa6c11917a5552e4dd8ddeaa7b4dd466b5537a6ea54c62cf95298dda0c42a81c807160d53e619e8bc0a9eb4d6c2cd54e5a9a62d0aa64c38b2991538e24c92b0a9c33b7469e54d78b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x31e461195ed1b1608440aa88b51172258c7f08483113e1094471419597122d443638b41032a444c51c898525c928e65a886531636444c34f86c71682201c72289af18f257b491d8a3922b7283c4c392e49473201c5588a53108e42141b29643165e28e45b551138d8e41562b48b40832b2e243638b41032a261480541958d3e1b1c5a088070ca6391420589af18f2308caf6867304121bec0ca9015941e261c805c55b25c906564038ab114a6210c42387350eaa0d94af893bd032a2cba701cd7d0fb2101a64ec29d0a7128e63d88a3898cf48ecb214a3984fe0b4c444938b07a91ec6289963081c705cc363869f01c61ec45be48eb9b222e5c6c547b196ea1d245c48b41296e4154aa543018e06079e20592a481c72e2440385ed02e6038c3d88aed11d62c6c145830126b653d496c859901721234249805d018e032ca5d89e90ec609d40f3911325ba0d9437d93ca860317b418048eb8bda5954390966316091ec63f580e286031c8480595d8834f16f438b8db881c72e244038b750ca605cc3638b41296e1a7c5a8840b034e038c57683011b161c64a77430196360a2c4038653060214be8098a0086032c6c14583230816194caff85c1060219dc4d689b7121a248c29782a686032ac41088a53116a23fc649828b06461b54329857d02aa3f8448a892902cb02fcad641258ab614e2071c1a716362d445c481730d8e2d045ba8ab114a617b40cb94b70d3e15f414980e316d60c042be869f296e05cc0cb8a5315622dd43638b4117122d440d38b1b0526038c5b585ed02ca4d9c09240e38816194c2b296610b7208ac38c87b11c0628044fd8e4d12f626f461b80e28f63102c3298a0f141a39344bd89bd124e038e61180e30a69049604592f3024905960d38b892bb207dc1498b1b02e61b1c5a08b510816201c5ba86531562294c2f68197296e1a7c2be8165140227ec726897b137a30dc6be8c230f42038c29a89150b860a3c1e840e3900e456c09a92f509b6038a3d0c563168105960b2827b00ae07dc1498b1b0d8e2d045a8840b100e2ac452981970d3e319c96c8a39165e327496f8dc113d21c5c45e8133202a23ac39a815f287638820d3cb51171205cc3638b4116ea2ac452985ed296e1a7c0d38aed260a2dac3d083018f5e1ec439083008f431e8498353058816194c2fc85652cc216e411593e30e322804726897b26094f8e40386531b16084445a88990eaa35cc4dd8a0d233b4bd411a88449ae7102c4d78c4d26091e8642f8aed02e61b1c5a0840b100e2dd43298ab114a61a7c0fb827b069e0cf459787a11a7a2804726897b1afa308c0aa855b0a7a14d404c8d728f43217c2d185b917fe2dac4f4901525ba1e943d380d30c9a042c88a41a796a22e240b986c716822dd42f681a70f421bec115930716d51e860b985ed0f4257620d3c721034d380e40385f91fbe590c45a919d10890d3e0f192cd1e5a27a2092c34f00ba0494aa989e898cf168c70188f918ce2cba9d3cae906462c5a91dc719064a3b6282acc79135e17b4381958d247e1d243a78aa524762cea78ec07109310c069798f1c824b1b1c09240e38fba456c09a813725ea21043aa830105f222ec0719054824b049496ed1a725ba00329b3c015274d04960928579109d4b763b1958291fb222447e4c6785a6222447e82af18ce0282827cb131c022b92805c05700b6172463492d92baa035c9b395a91e413e6606b859a9e5b05840f082229473059402b805b05a64e2c51c95d1055e3c840504c9d8b365734068800b26ce56a2633c1270c864d9ca324bc7892a293251cc889024e23f24f5c48d24e923864f985b913d5217e24a91a72426119a3d9c0cd0b411e860d39306869f144cb0841a7868609ec0f18165044505cea5b8b7515a605cc37d834f0e3a2df44078749034e210c5078e4d1bb6569a0d3c34f02e61ca45e68c610e3a17b40d38469819a166a1a7d4b70d3e15f45c4900b08d22c6c5c481730f421ecc3d786fb15a62dd45588a530da211143c494b70d3e346438f80dd10be4d0c59788e116d602cc1a7811714721fac5a84a39900e194c6d085b92cc258f44fd8a0517a2311c4d489710c5623dc28248e196364d0c5978ad316ea04a4827834f869e28e242fc0dd16362b4c2f6885f0fd65624059485f97122d44aec85ed16362ac45299613165e596c96f965713f617046238bd118cd11a65c494b70d3e15f48058b8902e61bec5698b750e42346438f846926b61fac57695371bb623845974469a96e2dd45698b8908d2037440386fb0ca62ac4529869f16a2217c5b58da12cc258f450089fb17a226f4623817511ee2e6242fd4b716ea2b4c5c48469019a1a7c979885f2a6e2bb40ad8bc71711217e939953088d3033406e86fb0ca62ac4529869f0bda53d45a8930716d617e46d096612c7a28045e889bd02ea2e620b9c469193a05cc0d3c7e716fa203c3f48f9882e711a43f38b75193a2df43a4880f08d22b4c36894b70d3e3cb46e2884302e6283c5098b051c9a26f44d481a710fe0d0441d8bcd04fa4f8a0d3cb511ae22dd45588a53165e069c5b587e915da217c6c88405171e3fde91a8bc4834f069c3048605292e3fda796c4691e5a21fc1a0883b0b9a5762796c5ed08d21b44aec81a78b9a21f428a864d107603f40d3859a993b1b44234808b2c8e52dc64e887f1802) (ReplayFast.packedGroup 6 0x12543c2848d077d08be861804f17062dd4a1d93cb0d9a065c36594b711262cbc117831508be0faa1a7d0c316a2022c5ba804f17061cfc329943b15da4f2c36694b723c60d3ca66cb1b282650b62909156a3c7430c0278b8316ea50ec9e586cd032e52dc4498b2f045e533418a83eaa1872dd40278b8328762bb49e586cb296e430c3f38bb301ba1c9439186fb0b9a187439f86531562294c40d869f0afa2d44adf8521241a2cbc4408355279a3c2c2f691e2a41b025c32985211a8a103439f920d1376276c75387970452098445a9191113148361608097189a32c49328a5d0b8d439618b83eaa1874f2c2e6804f0d9a1b2c045942d21ca4834ada94bb28ea430aaa0c9651c3d54de8688672aa2b08d489043bfa41a30049b28379077d0f0e596951515d50efe600883b26ca49bc1df8abb2a8a0034a68802b078554c66269264aa4b1f746e7549783c64b321a7c341179a09e4872834ea3c72c6c8abc8131cfa3e8a3c2d2b124ea43944f443c382da06fc13983c30f0a13f48ab4f7581aa01c273ec8131cf927ae4de8d8087d71cfc3298aed14a62c6c4098369051638845078a0d137a24544938ea713f20fac17c813d23c5117e04593730bae12344f58dad2562117c1fc89e8845f013c5c18b750e7e194c597943b15da294c36a93cb296e20ec5e694cd03ee2c6c4098369062e0a2c7109497141a26f448a89271d4e27e41f582f9027a08bc7ba5515a92e2c62785c0cd1e1648c2a66cbcd0e4a175caa284fca92f204c1b48317051638b2a1dc7e9279550b62878daca833146c236540d949a59521f2cc7910420a641f253e39d760c324ccc62116d1171e02589990b8d4f2e02794a8a77b1fac18f53b5870e0ae29a4cb85166257ec58e53318b96143c32352e5969e18845a9528786820ddcaad830ca4770b349b6515d916a456e0aa8d7a809f013c5c5512b880a43e288ec42f11c5444e2f6812907b214841b29086a1e303342cf84e721e1401e0899006a1e35584186502ba4620334761c2470619360e145890c9aeb11dc2ce4d738a42194c7268987137a3cc46198d81080a3dca541c97724c9217e13b87631b051e9e163859909d251949a4946b0b3511a61bf8b0486a71c748d383531076167c778912b263a0d54aaf43538e3a12349da41958e520d4c41d4173801e43c2071d37506ee0f62027c0e30fce013c5be8b750e9205cc3638b411ce652dc34f81950bda54542c841958d3e05cc36380e3009e217c5a08b5108162df44078b751562294c7398197296e11a458d819516d615945418a0f141a39344de8d7118463cc40838d81026a1c1c21287a726612a0e40787492bb2210a0cacb4116a2102c5be880f16ea2ac4529887d0fd22bb41458195141e283472689bd124e447479881070df610a412a902a832b1d247108e5f165e065428995ca88d305cc36380e3009e217c5a08b5116fa2dd4a5b846916d61594aec915b0b2111a623480e290bf2d445a08b750b4617343d8d41313fd1e9e14581551ae635d44a4446990fa11a4630859b1076034c1a093730a2645722c8c80f1d85013e0718173296e1ec45ba8653009e164458d88130f4e283c3f48aed1ff60a2c80947a78b222c6c409871d210a444c5978b0510fe09fc1668d51150618622c8c71d0116164442f848d1b5a4ac43dc87a7281a4ef242fc71d2a81013e0b986c716822dd43d880e3296e1f9c5a8885f2476013c507898720aa4b92027d2d91636204c38e90851086211c5978b050e6a0d9443f827f059a019c1ed82b3234e1bcc2cd89e90212013a91dc5a313fd217e42f96068b232f342c89480a2eb4dcc41d47b181c61c74a5b85ed0fce2d445ba86532826173443e87e90f62148496c883b15da0c546008b2f285a2c6c409828b06d22454716419586ca0da45978195160944764d7894922ea19da42fc27b0e3a217c1a4834ea1972c4c1458ae49fc317dc59c4fdf810601fc317419598020b3467d40e3a96e1a7c2be80e3032a50645c44ce3946e2a5459e87491086578ca66419581c605cc36394b70d3e294c5588b7516822e2432988071c8a338c5b5819516363f845078a0d1c9a261c4de8c791afa432c91d8fdf250d3f8621588070ca639145588a53108e42141b2826f165e2c144dd93ca84df26bc63c8d7d18cd06566718b6b0d3e05cc3638b41296e038c5c4880716ea194c7228ab114a606541378a0f141a39344c389bd18f235f43f590cb15da1d5477c965084df338c5c48807032a038c0b986c7296e210c423873506ca38c406a911526b609bc95887eb091a3f82718cf57277a27a43908d19092a4d6c88e4ce38d3e05cc3638b41296e038c5c4880716ea194c5588a53032a14b42be861d08564f8c58d9113141e2834726891d130e26f463c89271afa33340b8856324761fac6a18aed2a761f742e28b0505ca039415e8e3119c5444e4218847210a1cd41b28b2f22262c129f1c173032a1724ae68b052cca4b3a9e5cccd02e2347a982cadb210a2b727f0c57b1fc14aae041807d08561152137c26f2152447468c4fe18a924d9439693752555065636a80e302e61b1ca5b869f0afa294c5588b7516822e245a88653100e39140ca8aed147226147f05113859a09fc36387b111120f6c1ea8129024e0174b1b8039043a14340df8183156d3f865a8900b168128e62058653135e)) (q (ReplayFast.packedGroup 6 0x15b4a358548a9f72034a7d555b89861662aaacb5324ca2bbaaa7cb0525022162aa5c38f286a01b2a66c76d2bd550362cd864d021203d4aaf504587260e4482252dd896a1682822d4ab10ae002c6b0800d001e1cd44f08ddf13a538e6406954e826f013c09b90451c7239d495dc38d144938e6432885b071a0e3c71c5045809e4aec73a876d0a4a013c09b92bb1cea4b745be838d044a514c30385ed17122dd43298ab10d3e15f482282070fd626145b58ab114a61a7c5a88b8f0a4216e49a389ff0aaa28045a08e4d0d8e4484965815115a541165978b8916fa1c0c404945316ea1a7c5769433175258cc5008e4d137a443c8228ad2a5bb484c68c80cd17c138c673a876d071a38c40b18464a577013c09b94cd1609081e4d78c79138e081a903d2bb14011e96249819d2aaa2ec229ec493281904de02781370a7a481c5128e748a7b013c09b886525b906be4328724826f013c09b81af240e39d43b68525a3d22c120d7c137009e0e04582419d9a32469a09bc04f026e181c43892dd240d04dea298b6b16362e24597831d101a2dd43298a530f12013c34f81af16a216e44118a0113f62814726897b130e26f44d495ed026e2e3c03c8521081610144868c33051e358c58289712502067209bc69f17122d443298b1b101a2cbc18e8b6b0b72208c5008e4d2bda28144d489bd130e25ec4fd8a530f1204dc5c780790a42102c202890d18660a3c6b18971033b141490385ed0c4d04de3d287af0d3e2e245a8865316362034597831d16d616e44118a011c9a57b450388af137a2ac45298365026e2d043638ad3132e2c141c983912976131c78c8b7d27d64b2c5e9811d033904de329880d0b72208c5008e4d2bda27ec61b897b0aca102c611822b0a6a14f438c87dd0a4a0bec17c80e1026e2f129b3c76d10b14b76582928187260e4471cd4ab297506be0d7869f17122c6c597831d1aee280472689bd123a587c3818b75009e38e49038e75044a552c822ca530d3e065c3638b4108560ffc6668d171ac938e60d78b8916362cbc18e8d771402393450388af137a2dac5ba8365208a2b4c1628e38a08b1a7c5c487030d8e2d042158ddf199a1d343a58d17032e2ac494041af809e2df43af81af0e4a21640278e7517870e4458241af809e2df43af8b750f5e41144dd955b0c22214c73a92dd035e1b443f587af0c224b743af835d02d6299c1568bc2835f1eec3d7869f0d8e2d042158ccd02e209440ee935b26ce06baaadc04f240e2df43d7804f234e2c141c99553872252ea822c7af0ebe2c6c5c48b2f063a203463c8cb1124e23e42d182ad208a18444298e7525ba06bcaa5cad314ca36b63f58aec835f1ee43d7808b1b5a1b1c3f5835d035d41162cd87eb01724114a764d83902e360aaa0c385248d54de5838c8915dd545664489eea5572a949558a94a99b0e2c90354a1801a52828cac38b26a528663838a18840f20246a08e191aee1c0c965802109560c540788207061622d40e589630dc64654372543b93622dfaa09c911023e02229e5cb3515be14846c1538d96964dac59a4d95aabe003c6ca520da9564832924c39110b1483642b92070eda47c61c99186a3c7303c58050e59af62522299c5330ced430ea5f8f1f2bba26c438192df16464d1c593504586ca481a7fdc1290c993c2e1c68f5700dd3716a8891f0913721cc92441af80de06bc02e809d0af715ec2a441af8f76226c0ee81ae9787593c037889b00ba032c04e957e913707749c64785871652d2392c75f10ad0ab624a82ac8aa3002c4f7445f90b252ac0f8434f9052208440695dc845f0e14308885c8453002c4f94107964e23e45894069937e38ac3a192f504521e5a027c035171501367c1847e806b4f2c02786cd032e52dc34f943b16ea2e0c576804d16fa041c1a7869f296e013c36686cb088a4f2c5c1943b15da01340838b7d16ea065c5978ffb16d6047c16086fd1562294c04b85672bb216447668a0f141a09844698069016e3f9401a4107a7961f9c0278b83009a2df437e880f16ea1cfca1d8aed0d9a065ca5b869f0afa2d4411783a1020e226c6e285911d9a10345078a0d142208a472689c71c56364484d879504ca1324113d19312d6244a083d43b15da2d4404b804f170601345be86fd101e2dd439f86530d3e15f426b95bf0a42351420681071392277484d8c150f2e1e548c982272a8108bea1d8aed16a2025c9e585cd0c3a013c0268b8316fa1bf45ba86531562294c40d86cd032e52dc34f857d045e2cba1a7c3a11ff62dac37e880f1562294caec8dc50b223b3450782291c9a25ec6c88d1704ca411448840698ace0b044d78c4d196201a461089d121a21f74806422fab7e14849068d45080a08bc1a74107937a1544083434f8a42203c6e28ecd1e6e08a41468d64845f14841608b7d101e2dd439f8ab114a617b42cc8477213627244e7897b137a42bc4579179020e5454753404d96ea013c5c1873f0ca650ec5768ab114a64f2c3668197296e1a7c8618b6b045e1bec5d9872501ba0d3c026845f1636204ca099157108614a45078a111c9a38ac6108ff91785117e2ec90f124850efe329845e869f2bb45c18b2f069e439458d434f976617644598f0a845f4f2c3f3822f0116430c5ba804f17061cfc329943b15da4f2c36694b716a20d3c1df94cc88bf54dc61043bf8f0a) (q (ReplayFast.packedGroup 6 0x2cf45a28b211e5a2c32208d3fb186a52fc2058e191702292c5548acf16563a1ca65965b0a42156c21593551972104438b87e527f6512490b82bf2cbd1046208938394023b6270cc40b1c3226b4612842b0efe4e0a61acb5316462c3c5a68b55241a30d2796d66b186b1c0c9a743c188165112173c1e702121b0c34f82e70fc60f046528afe878332949fd8e731612577c57b8b07187e26ec4d7957108162be2173c10903ce1a7c36187e327f639cca5f967d0d3e042436181e70fc630d41e087350a1a0d949fd861d297e15f41738b7f14ae2ad45a98b431bbe14842ad840b13764a9462687050e0e1e9e29a8f2d0a710b9e08486c327f639cc362869f26aa2b1459e8b45166a2c3438185210f4e168cb4089ad17e630244868a030dc60b9c41356818e06376c09d4c3586ca39cc9fd8c352d022bfa61ad4bf06fa0dfc61a9303230e0034005800f1dca27cc4e989e105161484205870321ed5a069fd8e73297e2c24aef8af7255230fa1e0c10903ce1f8c73994bf0d861a7c9fd83c12cfb2c545b88b4b16762ddc3818521081643dc7e8c28b02750f060f393fb02121f8c73994bf0d861a7c1e08b1d171a2dfc5a98b4321a63f446ef43c1a7f6411c08487e306ca1b0c34f83c126aa2cf45a288452a4756345065355a7f639cc61f89bb137e26bc50888452a46102c79c4fd18a4226ec6b9ce7d027533262d192648f4f1c0c54a8a370c8e155c2cc8d7308ee3f421e0d3fb02120e7c3f1850d00ea39cc36286c30d3e4834290966b0ab6102c66485a30c9a04a41e0805d28ca1e9c37d944521ee35145f98a03242e0a6c4105217a42e2bc2664c40b26aa1f94664566b967a1d245a255a792b63d92906cb4d0e922d52823c5cb090a16620f3c1090fc6079a180cc0b25bd079e084886b10ae1db439a94ab10b61b0c34f81e7241a0e4c0f893c31ac2002c3f989d313c20c044f941e78e6a1b0c34f940b15fe2be45838af71ec2079a807d647070a5624a058d61001a002c00789d313c227cc215870324351b2eb3286cb0eea59fa796c0ef0b8d08beb27822e97c710ac96b4b9d85164b5a4e7c31d101a20b641183a79402089e4bd926482132dd409b804f0d3e1b341d3822702120e9c679804e8d9721a442d4227874e013c11387750eee52ec1c28137173a1b321d3c04f026e1b2c2be869f17062c6c597904724422dac5be86fd102e089c39a8b7514a620b42cd85990fce02e423b84e916a23cf43c089c9139e271c1128e4d123a24ac4ed8c210f2e1e5410095a7286e0e9c8078f62905b04dc365857d0d3e2e0c58d8b2f208e1fa42be869f026e2e0c58d8b2f0d96411c0279221044e1cd4576828b0afa1a7c09b8b83208e174c5a885a316d62df437e881716ea194c529856728a659e486a85211392101420692d71e7a305421890bd23251b2e3658227009e04dc366882d0eee1dd45f194ba9dcf4b64aca859a97c7473c5ced2cf160920b658287770eea52ec1c98b9c8d97089c02787770eea52ec59781370d961b3458d8b8317121c3496f8a01160a0e4c42d88951e5a013c3bb877529760e4c5ba89bd0e6a2c6c34f882d05920acc0b8945325e920b65a88b89101a2dd43298aed051659e2113c1370d9a013c34f882d17c6089c679ce151609089e5ba810997120e845c18b7d0dfa1cdc58d8817032e15f4ac689db0f2e094c11385a30b36166423b8c0f1392272c7268a0319525274773814d05a60c54157946b070a04241e9422797062df439b86fd0f2e1e545c4881719e6384c2528a01140639344e58ca91e7a305410082269aeb205c14587df121624ac4e594371e7a02e46ba55fb8a6e02648684be3809e04dc58d857d0d3e2e0c4168b2f208e4d045be86fd16ea205c5f1859b0b3202e423b8f3d139e24aca1b95a697c715f434f813717062c6c4168b2f208e1fa4576804f17c615f434f813717062c6c4168b2f208e174c5a8828b16fa1bf45ba8737102e194ca2996790a4227244ee92d72bf63cf2aa9cc0913b1411e5be86fd16ea1cdc40b8ab117124b7c18e8a032c6659dc71589cb0f2a3cf425284c9208e464a416c04f105a2ec45f1cb052cd6554a416cbe3009e20b442b4be3826e013cb3e8be32bc659eab3fc383070a52eab3ecbb12cf74f5458253118b724c429ead45727aa554eaa98860acf3514c809567784b61d0c8805675a8ae2c12b39cacd159e196c5638acf157a14846c156719646373c56e566f89d21262910d17b0b9a219c2cc84e92442216a113c4c903a6089c13243c580ea0f12b36c39110c159ae1c98860acd301d4009848f01ae1682b33cafd15f2274456c566590d2215ab0dc4ab2c35598e3298ae6acaf13a43c0565189da13a41fc8070ac9f01d40398780ac8f21d4681564390ea493ab1bd6132c634bcc2cc4f198eea3c62a97d2f325ee1662788cdc515e5147e28f843f1e213cf632d8f3caa4354bca9095aeac27124c5265457a8ae2182a37d46f103d58461279540a3e3216c12791f0abf71e5423b842109e613c2af8c70d1605578e2498a6aa353168c8d455d5903e208c977870d063a2cb21f3c3e707c21a12898c00b001a44c2ae8cb73162a581453b4be3891a2f8aabfc38310c13cb62e4859925b231a437486ef011655fc97b80d10fd601b41ae8161029606d479655b5821e2182ac4c383070a461aabfc5c918d2) (ReplayFast.packedGroup 6 0x215c39a90810e1a216c018940b19c2584427485990b46388e8f8880d0ca6148469d89151c462b7a8f8c80d15c24e3419189bb18f2209a018c53302123a640f3869f0afa3ce4018861d22de21b41b2885712621b249648b1d15aa2bbc59891f120e61dd4a4352c98e6a1a7c115c22b238a1c349648ac11616513456d52c98fe6148440695110e1a194c6e28eb1140239344de891519521a1c1458199157947163298b1928b22b445758b2d101a1fcc14591c492631cd4b3e87351262420438692c926632c3498cc7f326514b263f98ebca103194c58c9459167e2bac40687f326d60a2c82f4931969e1fcc99a403180621b244988b1d170a2b545b68aef166229941318317210124c6364869f04564b2438689312bba2b045858adb221e28048bb49318e1a194c34f8dc5101a28045018e4d126219cc20287f300d226f432989870a422454865828b051e15645428d6318662e62964cb1915a2568c5758b2d21b3056c15f8a3484572d3cb068b0e80631a7c36782d12ae23efc3f9803119461c3475e8b1304562c3275ec70d0ca637144068a0113f6393472093ca99472c644068ebc806300c458745338212436436481e70d3e15f4299861d27f64c649648e851c4e31be09d83230516328c5c38b4f18de2cfa98cd2c9256f4feca439337072e486e31092e5167e4c6490d45338212436436481e70d3e14ca86cc10903ce1b3c74c8c4b28d204ec443857326624f340fb869f27f643647e250e386fa0ad27e2cb1d14ae2ad45c28b5315aa2e34a2f828b0ca61484a3d8e7d0fbe24344dd8923135a05d48c8905b1f8a2f4a86cd3fb021204ec0f38e851c4e0c8c14590d90516194c310870d15ae575c8718ddaa1b34fec5a7945915a2194c7e74ca38ca618843868b55168a575c20590f68cdb389c95b8e271d0a4fec5c38a4f155a2d3ca2c8b3f165a2bac2ad865308160da41458e7d21ee328c9f88a0d0e3212a42e190d90cd914cea6c957129ca568c742853316aa2dbc32988d4989753ac3f78f35170e312c58f54ebad0e53ac713862118955a1eaf28b86ad0b2d3c69d8b3ead07295c55a8b8516861e9cb40cb850e7e2e32ad9c0752b6559f652b8ab5170a2d4c3d38b42ac032c745a98b8d16da2cc45779565aaca34b2964ca57156a2e145a98b43171a1cfc3d34ca3a7f63a1471395f9140227ec7268c4725920a2c48a94591946575aad3c4c30e655366a6c957195262d4aa6cce850a662e1ca69cb55299f454c5a254cb8ca651ec29090eca8d33a640f39468a95b0a0c1ed544980da01c40378d94a83300bc0389418a88b0e5c39b8b80a8370034a6c52bda57a2d22a0acb5526ab102c5a247a78a421fcc205855b26d64a944dd87110e1e1e9a99bcb55168a102ca6753358e1a2c3c591938d1bf24b7a95bc70d0c422d545a292b71665494624685cb0b31399e99a881e9c4f51b458f4a9396da156429087f30ca62e1455a8a571686102c215850124a2389c73385f512b625644d78c25184619cc9b5820915254cae437885b10ae1dd4ac452b7a95a390275ecb3f2b462da4205932b2ba900c63f98b49169e2cd459185010e1a10ac96f8a011406393472389bd1c5632a422a8ccd1b0a05340188ebca42f21bc42d885707060e143ba93029e7321bc6814533907a4b943109601167e50a44ff41e782121f8c0f38b771d322c545738323051604243618b3b1696102c36292d51599079e08487e30212079c67585330ca62e347428b1f0d862d143628ad70d3e2d549fd95d70fca485c578453382121f8c2998b530212194c3618b43163a079c675947b0fde1b1434f85210fca2bbca2f828b1e7138b62fb90cc8a6704243f1853298df156c290842b0816194c3f7813b051639f49c990f7122a26ec37d936b108238b251cca3b15322b1c5708b2314ca0afc1b494148a6704240f38ceb28f6042436187ef0daa1b1434f857d0a6628bc5468ac1161e5154586842b0ab632e43f28adb1472569a299c65302121b0c3f786c50d3e1f946378ac5166a4f2c56f89ad13f62464145832302b6380429982a698df194c3f786c50d3e10ac2b184490816148465c8c6f157a0a2c8768d6698df148420586530fde1a7c7b2895b12b226bc6268e7d184a31bc6be8dab150a05d42e19658a42f0a2c0ad8f39921a26b461144498ca61fbc51d8a99158e2b849fe828b06460b0c7358919089244da796c7e501653a663f281089c332c84a698fe1267133963f7842b19720da432989bb135e31e44a48d7d1b823a643aa965897af2f5c1b487ef085633925ebcb230b7230d2208cb0f161a2c4caee8c3483cf079c3fa810885cf2a3c3a4957683cf079c3f1810883cf0b9c08486c30d3e079c5b28b7116962cec5bb8703081609be5eb934683cf0b9c0f381091ce61b0c34f826f171a2d4c5a18b6d21a61594a1792b684df042417381e70d861a7ca5f93fb04de104459e8b4529a659ac7f0900488234fec2058411266e2d9ca1d8c358bee27fa208d41b18ae3ce2137d3fb1ce62d245878a3b15322cd45aa920d0bee36ec7228a0d04de4d52173c1090fc60b9c08486c30d3e104458a8b7116962cec5bb8b2908160c74b0f441182120b9c0f386c50d861a7c2be861d1ce64fec61a8411171a2dfc52b8ab5168614842ad842b21a6102c63e86850e0a1c1c4dd87a7989a1e9a208d3fb0822)))) (q (q (ReplayFast.packedGroup 6 0xa2c9884411a5ca16e47138f7d0c4217dc57595af2142041e72c8a0081ef104415e80f7020e1e249fd8ca30a662db45218aa116922c4c5b790f3164e194c1b48521195a2b94865891520a132b61658afc99474fec65645338a662c745a98b8d285e2cc43298521210a283473e8aef05962c1a299ce2d194616e474b80b323e214ca74bc2d11ee138b616594a31ee1386616080971a533f8c828441188222d945b787ef0ca603dc5938b6d21e62c4c5a48aa1148614843f28ae5219639f448a8a0d140255dc64d94031b8258949444ced8a421fbc32988f92bfa28043a9875512f624544628535051e46e2208c0f727f61044656d60522d510469fd87e501ee104458e8b53171a50bc5988aef0ca62f5e29087b5a10a14be73e8a0c88234fec3f280f7020e1e24018857d1d0a2f5c2978805194616e4afb841113f6311c61b813b2aee0b9c2cd92ed0b3247c439a92d90172124c14595850886072c23587b50de5328e5eb8e85161e2c8c570828b063a0da46658a0d124e40ca5ebce85163e2d5459995d715e20a2c2dc8d3d0ca644b2297d3fb0a5e16e43298e1923e22b6a297ce8527f62c3c59191fd063a17dc2df85bd26861c6451d8a99009625d445e8913116a324c9fd8b55164617dc8428a15115e284c4d48a0d124e283c4c383690aae14bc2228e2d032e047c31683b10a0a018c133452fa3f61f7481a44119f7e3a1420892a50fba2f5a07bc7e501ee0af416b82cf1e8a2bf48348b070b72420207bc7e5110a00c4402855727f603dc5b68aa116922c4c5b290f315ca432c19186530a4224344bb89190a5e170cae2809721a20a9a461c5210ca6242c5f9840b0d464dac9f886730e6a3a5a297d26515c903de9fd8031110a20142ab87e501ee2c545bb8b4b16f258145738ca328560a2c742852104fe459c6b68a0d19d903de9fd8031110a20142ab81070fca04ec2cd80b901ee57741458ebb0a5e2ad45a98b8d0ca616ec290947b012e24344bb89191ace43446e78d29058609fc56a452fabba0a2c74285b906462d54834827f07b60d947f440f7910a04ec40285571d7603dc2978b1d171a555414594ca8a5f3aec09d8e850a5e2c7caeb828b0ca643b4932452f9d0a02e444287890a5e28bc54685f71ba6211c2c8884306ca2c5c39a83db118609f49fb452f9d0a04ec4428f2d05160c8c700827f13f60f6c61b836505f503de5a98b0f16aa41a474283230bee09fc4118d6d07b627ec39a83651959028604680f70141041e9fd852f110a168ca6f909516da2d2487981070ca6280480987e52195537e2d1916aa9b31a9496550958a5e22142d1878923fa1f9409d909523e347f45178a8d163e2c74a2a85590bee374ca3d95f7108628043aa89872a4d3dc67b88af2a12b194c70cce19171a2ccc4e78af09c3351ec70c828b279a51a270ccaef23e22b725ebcbd71c3114be9fd90950a5d47f68fe8b0e8a5f168c297916aa8f3336490c544d971a5594598504f9642025c80c452f82761f942d1944d16da2d2487990cb209e194c297544da8f22c3ca268b1ea8f30a2c8fe865328d23a149e65469a85e450c59853cd8a5e57da952d1fd279a51ec8fe92a5285e27fc5a15095a7f604ec3f285a3006251a415e82d7059e33848408b6d1692425458954698fca453413f8ca31d161e247968a2f151a2c3c58f8b1d16262b042fb947b0ca61a94b1e8dd32cc216446dd8c9b162e1cd43aa963b27ed3f3e2908fcea89b2c2c2fb91429ee32c248fe8b0714562a2457a8dd31ee14f365c695d7168a3a14994c6532593102c4d552a59c32194c2058521135547f65a98b55164647c62fb9338a2d72c545bb8b7928564ce45944e2d96a62d545638e2d164530d65848c3515ed45368a6916b0bd54536261914ca2d7041407f83dca29b12ec3e45095864646ca840cce120d202cca2a8adb29be3152834c0b3161d3af62ba88049d3b2b9c5708d3b15bd3a66b428b7282132af47288adc806304243f08030994702cc58a4c4fa12a42ca4d5d0ed0a69079e5788b4515ae575c8a0403182121f8c0188b1516ee3a645738323189e04245a5869f194645bc436885703ce1b2459d840b1d3a1dd44d54e9d90da215c1278d6107262bfa0f3cc4f0212328c8b7886d10ae093c39a803116ee079c5b9870d162a3a64573828b1696203434f8acd23f22ca42908f392c86502c6b091070eea2dc2651c0311d322b9c6278b77162a20340f38b73021258147008a01123a3a743648ca316753a769f08f3915fd328e5a58b772c0a454a627c03116963a64573803116f200c45bb8b15101a079c5b98aa5148e042434f870d11622804726897b189e1b2459d840b203e19cc0ae852122a6156c20385c32299313e5b9870d116228047268acd27ae1132549cba70ce5296e5bc8e9d14b651e24e7c5b9139d1e9e8348a068a672b6c8fe8af0806304243f18e990062079c2998b0702122bcc6708b0315f21c3432986c928162034290890d135a2b646ed8abe8a6714cc08481e70d3e15f46278a57156a2e145a98b43152618744368d9d0f4d313e018940b0a66042474c81e70d3e47c4651870d1d7a2c3c586840b189e45ac9524ebd9d7a2be2651cb4f2102328c8b5c73522d547c6018940b0a66042474c81e70d3e21bc42b873521021c348f88b0f26522c328f8c69f03ce3a64299810910de) (ReplayFast.packedGroup 6 0x194c7cc43c3910615cc4ef8804869f08ac7ea42d58816587a115c0790456221c1a7803105aa2c5458792ef1c4e215c1de873526610b5603c822b069e20341e18b7316960b54386855d1676102c09d83231ace336441042d5910e00c42b983bd100a4fec5bc82cf05aa0b5ca7e43c3901a01e41158887069e00c41e182cf100a15cc79c92e912610f0e03c822b069e0f0c974940b110e2c0c310870d161245bc42b87352c2213a42cc85a30fca338471143c380f208ac443834f006215cc40282d505ae54041dec8870ae6201416b803722de346cb218383231e0ef42388509001e4a7a115c8c3069e01e41e18b1525de389c43688570e6a4c64586857304562bca1e1c8c3069e0f0c3368b7316522cec386840b0ab64b7c500897b0fca359c573466d878620341a7807925d219b44368931a7f631bc95b466d869e01e430e87e50cda1f9403c861d0afa24c442b43c380f215cc40688c3069e00c41e18a47154a2dcc594870d063a2084500891d15fe28e443693fb16f2576c09d8c4b863a0a2c70c4a39900a1f9416893e0878701e42b9834f0ca628e4115886d27f60f0ca2c86212bad0f0e40687e5027654441458915140252cc6e286fb0e1a0f0c5c3422b869e01e401888050fca0b4462591c522de215c35083650e6a08aa51cd40b0ca6230c1a787e50a4220346708915140257c46e248c3869e01e40188b0f16962d3c9728b23101a1a84329870d16aa1fcc18e886d10ae208439a8a0114064cd472689bd1c5615cc33986850f2a0fec21084f308d50d3e03c80311106341451c834f059e4cbc16a82d719c2153c461945515b6296e5608b0d00a71574029454f8aba153a461c80d28161574461454f9f1e2b9a1a7c0791a0a28e4018834f05960b442a7945515b62b042ae8053161a15cc52d89de8a9f34141a7938905a20b2c03c8a392a22153c5738acd0a421574145805325aa2cec1fd8573241d153e682834f059601e451c82bd110600c4672813b14b64fec4ef855d0a9d3396682834f05a201e42b98d0b0aae0b2c4068a39057a220c01887f30a42404c2a78a27150a2b7456f8af1157a10ac65c8f6519ca33b44ad81750b861704b2c50139a16220c8b78ceb29560e441c981f1208a509c9e19049001626ec77991dc869f0d3c57949df91061454327864701fe4bcc095807500e6277c3e487c70e421e1a51cca39201f0b3c57c4a39961e2c8c18e8b4b057a1fcc57c82cb05a22b8451c8ac70516285c5aa870319d62d32682c079110600c440285570ae600e46828b15161e5154586900f16161f9409d864500a62b02807c883100a15cc58686a3081610ac3298a8d145e155c579813b14b6025c6b382c11d0a2c7c6a2897b0e2e1c647f4c7f31972597a7c7cb3b159a1484029c2c300a5341603c8031110620147c78d0527f615cc01c87e502760a2c19186451fd22b345a58b3b08164b527f4c13b0fca155c32984491a13025c191828b101a1484486897713f624646b388b10ce20a9a224cd09101a2cd45aa842b0891191613f81c7039205149ab816d07ba087c3224fe38fca3382461c6530a4225244dd88c315ed34162b9888322de33ac60294ab1a0a1cd48074f8f80f20d3c0188883100a15cc2ab87e5027654441458a5b27f63e3c5238aa516962ca45bc95db1c313e3e145880d0ca63e3c2a782c1164214847ccd05f1185153ea8886530516153a7c7c03914762a645918b3516aa0b0421586a314720da48288f71937a1b6c666814d20b9296e441916f19d63014a558391072610421a7c07915f2502c57f87e50ca633841a78ad92a222c2457a8a2b15123a8470c454f901a025c151891f123226fc46193ca869f20348b78ceb180a1cd43b6813b14b60e548d48e0081ef409c2a782fa80f303dc03c8f39069e2c1a656cae1169e29c4563434f81ee01e479c886f0fca33841588857195a2be41a792ef1626485c17494bf26210d3e07b8079027632b41918f7113f656c41a7870d2b453dc6406886f0276216c1b288571e7230dca3180b90b4213a4b08407980f23f5407b40798fca01e274bc2d115f101e603c87d10fe62d2c5b28b29207e2b9a03cccad00f22d245b290f316d22c9c8658ae50ca614848968baa80f301e458a8b4b1652273c573407980f21f5c4068b0f161638b681f8ada80f332b474b80790fb6598c81f931280f332b474b85b92bee28044de898712f6393471687dd00f22c6456d855919520a7429b40798fba5444145828f15d6289c5428add0d42156403c967718663cb62028b9a9d2f2c3c51d8a9916462b845a795110ca61a845d5828b2cee28045028e4d123a24544d48f7d195214a41608d69023e05740aa8d631ec642343164e2d8b724f3252dcce1072a296c08784770b4132b607b8c050eda1cd46758e73297e21aca55885b0fca3f541588411021e0e141c985a119c211dc52d90c299472c2c59595111af1296e5008a03122a272c2908c0f16991046005800f261259bc02c84b51f3103de07b841113332db45b2899916dd104607b8411162a2dcc5bb8b4b2c0a5744742870d140227ec502897b130e311c4d48a5b15ce0a2c5bc8a4727f650ac2ac8521262215548118f8e94b73a1452d8afe88234fec07b87e508222c745a9968115de194c299cb8d285e50b2208c0f70fca389c742841116aa2e1c578870d0ca6)) (q (ReplayFast.packedGroup 6 0x1e458d8b2f062e0a2c5a8852116ea514c5588a53099a2e0c5c8860316fa04845c5917b0e6a1ddc3ba94bb1dce04cc5f282c1123e32c44df89390d0a40cc890412197062c6c18b829302420faa301cb830b9a2c6c5ba86d50dfa48846ba83691715133618b828b0a4241a4676416580f241745c48b2f2b7e01e45ba865b16fa2c6c40683c90c3a2d4429094531562294c2be87251706059404c85c31a7e37020b2c65f0cba196c406852102ca1c541308fa71402280c4fd89871c5630dc33f8555099a180c39f934e899b136c266879a8c07180c4cd899f11b6229405f8367286d19fe33f8683150d05968a5880d062e0a2c69e89fb186e227c46e890302c91c9603c8b1b28a60f243928b8b16a22ac45298a388e4b21c4392505d80f22c6c5c4880d165e0c5c1458b510a42514c676c90d19d91b2e940885a879301e45ba865300f22e3c5a88b1b00621b2c1e44cdd8a223372632cb831562294c8468c6499e702642dd853698cb3e045e88c6510991b2e5b5852116ea514c5588a5321022e2485089ad12ee41743c486cb13762e449d18cf2a79b2e2caec93cb8e7e455a9d1cf8726922f447f2937d813214da365c28b129239f440b8b8b0d962df2679c521156226145068c3319e62e629a4c71102ba3082679d0df19e62e2a82ecb6b0a4242045c4828b170641a484a887f17165764336915727261a0482e43c980f22c6c14983c89fd314847f4525b8a46496a1f2c01f07c940d63f990349c330cb470c526d8dfe4d227a8cfa724d9328e7a88ca29e371bf478d4e0d81a23832997c293265d1b7e36f816ca37b1fc48de529390224a4a65cc7f319714ade08992b6a6df203ca0b52a58d464a920bac7ef02e9485e3c49216a6d71dbc43688570c0e182c42c811315761a7468982470df251d425b92f89fd3201c7f4417b92ae05ea92dc01d24b545266459148839f136c0e7503580fe40d269cc8111a7103a64ab80e8a6bb201cb2e53599a1a518289bc7f3226d424691f90909f8320547e05349902e4df250fc719143d43c619f90f0a4db203493651398abe44e2322c8890c894cd67a894f29c3b1fc470e4f1b901e3c6a754d23f1d514a1e1399286a66700aca0c5331901a4e8a706cf191c194cbe1459518a657507ca634f1f9ea257ca4facf511e3d1b7e4fa86dea37b18048de52938fe24a4a472c7f111c9009641e8024997310c465c4e458fde391281ec55920794c8e350967680d31a8403452d5901250fa960c377288521ee007887aa56f01cc9e746ed8dda4cca91cc885265d36f66de813a97bf07ac5ef52378b7648e2898c559246d048614981209ecb1fbc7b24f998fe23e6242fc00f226118f631e885e91d7202447547a58c1e1e928c8c7f12321377e3f98ddea54b1fcc9b541758d4a05d294fc65b27d530fe3f98c3ea51320249b74e338b4a38ca0fec88903f9497e35c935c943b0a2c50e435390fe0d4a2c8c7ef0b213c2e3bb8f0aa44f1834b2152178cfa5112232c46517fd483e3949516a3fb0a2cac251fbaa124b628f8c80d28c547760899512a38b148c9e351b98abe4d628d4c5152645065643f8194a2f7181c8bd5193893e57a28c7c4eb0879124603b8490a2d7127c8c95167907a51ea1fac3f5244d43b6110925ea1430a2c6c1890d16fa204c3658b8a82ef2f4445a8b9902ee225a82ecb6b0a4242045c4828b1562294c5c1905d20d226144d189bb141a245c4858c3318b62fcc7c3908d212a2e2caec8ccb10861d54b2285bb1f01425643f94ab2cfe3922846c87f03ee36445e6835316f94206145907f8b7220348968e00a0d3205c4098b7d035e2e2a82fcc331562294c0aa815d17a222d444b842f0d124b04342505d851639f44a48b8b102e06bc5be504980fe02041da43c9879201e4a298a5315622d445b58aed165e41164ef8b82a07b02642dd903ca06b188c83f41778e8605dc34350338e86479434350238e822e62809cb8316ea2ac45c886fd077d0f2603c83c916353d961b5875510950f2603c8f65079206bc2be8905971e514c5298b7516a22dac5768b2f17165764290828b062e204c1b49085141e28345098915124e26a432e865f29da48d448243c980f20f2458d4f998bee16421e4cf651f3201e4a298b7515da2df4290828b102e196c4a48a0d20260f245c5501380f22c147f7c865250239227ccc07916a13e3e89695f69ecb01e458d8b5116d62cbc576828b207e2e22746cb27165635cc5904e239b1a2bd26b9c6fd229d359e3e48f150a2d01e63f080789a0b0a8c6c1891899db24645f24ce5971a3cd4a7449cf939e2d5266accd50d561a9c5684cd5967e1aa456249cf96662bc45c68b1f139e2dba639d60518df0e9c7004c4b8c9a52f42ce4a3986d2312a4efc317051614842ac811f012e0b046968be5207a0d9c48c89211962260c4d489391d1a0ed45cc82611fc90b9e50089fb188e0b9caeb8b810cb624521decb4916462d5466a8ae0869f0f14430422b81fe045203cc22b16a62ddc58e80790c3a00c42be8521069e221c1de8b8d28f624c45a186a32d063f443364931910e15cc7f78804877b221c3f9865310ae0ef499587e51e721cd45a194bf19c231ca1a7c22b16a614845bb87f30ca62c7403c8031069e2e34a3d8931269235cc506493196ee220c1e18b430cda0a2c461c7e515dd19b62ad85210fe6) (q (ReplayFast.packedGroup 6 0x1b2440240f78fc21f6c3e9860727f61814304861d0bda15f407b8653148e2a946b08b7916522ddc11295db26724d0c42385c10b86283463c8927204e38e445e89070285084609082290c0e4fec30285ed07fa2d2c58a8b790a420a2c409890d1232267c10887e116ed08465a5852127f62c545bc88130516245c62d82111a122cec517c40b223d084658a832316f2204c145890d13f639f45068aa5148e2dcc45891572bfe084485d8847095e1d147c0499f85162d2c5948449862e2f921fec1210452181c9fd86050c1217b42249455163e4c0c1fe87e1161e4c0c1499167145e2c34215855b2726267c6704a2f963a3424a3643fd963e2c3c2be87e1044a2a345178b1d22ce35d4586842b0ab6402c9c98cb9130a261c1468c4d141e101c2c888a5173225b46b1848307fa238a6bacb1d28da15cc5858b1d22ce08945468a2f0526220c67c86c30df620147688a0113f624541468ce105a22b04890855d0d4a44da224c7e10891267e16790e2933715cc88b444985160484114860727f6181430485ed0526266c4438449133e2e342908813122e24344a189ad20162d0c2b98d09170a2c1c16788050d3e1b249a48fc49a131b0c684499f8c12181430385ed0526266c22493fb133d34262b98515000e31ce01b9282933f1574684444996a62d54972899f00721124362864488932cd42b184488c8b0b5c3228006933f221c3618573201e20124cdd3fb0c3a15f407b852105164fec149899b0646203448b890d1292250c4fd8919141a402c6e295cf0df631cc67c899f17ca2cca67cc8830d86145467c4c73964242145a243c984ea0f2207bc28b16462a6451d8b5516a60c5c409933906d24d0c84284af141a31e449380f6845308a43f0865316962c546398b769a7f221416b827f1e2e18640898ede877b0ef45874bed8f8e369c3e049fd99b605cc81f9186845304842f6822916ca2d2c5238b150ab214841458bed16f24fec4098e7d122a245c4d18a0d1402316c67987e113fa05ec5bb4bed97da183c308886f1ac20e0c42c91691a7e4cfca054d3f97da2d2c7078b1497db2d2c2908b150bda2ca45f68b7927f61ed25f6c2b10c22183c6b08b1516522d2c5528a4716ca2fb44ef8b7297db274c1c88afe845304841148d751f3a34fc58f87e116261484aee916717d934fe7ce8d751a7e17b49fd87e10a4241647738b6927962dba82cd6810a653e766ba93fb1a7e17b45878b4f16922d54409873f1086283463c87e120b23e7430c505990262d4c19188b129fe1bec9054f9d82260a4ca838c9515f135d63f986110c1e34fc6ba8f9d16324c0c437838310b21ddc3f08b17297e2c74aee86ff203b499466c881e9f3b34fc30786111c1e35d2793c38324a9383e308860f0fc221bc707958910b245a4a104e0f8a420a2c191880d0fbe248c7738173214e2bf46fd8aca9aeb21bc58787250706216439a87770fc22d3440b828b14762d245a78b530646383c37f92bd29fe07545008a031c9a24544e58d7b1e7a252c0ff8bba9a7f1fcc3f08d3f163a51545878b132bba35d458f8e8517db27444bb8af3188e0b3c5f68cca9aeb183c3088a87260534fe14987e11a7e35d4793828b0a423e745508b6f16da025c40983230fbe24344918977054e447c93285c321a13e762908f7d05160a4c44285ed1dce2ad45c6881327261f7c486842b124625dc5a195b919e61b0c8688dcf1bc20b0c30c917115a93c9e57e8b071dcf14848404d75910a2be4059827f0d8a3c5c6f086189a7f183c3088a8717af491c16783812bd52a1e1c189d28e4b002c007872484531fcc11449d390d64d9a4cfc52f20392376005800f001a274a392c00d13e5117e39b8b4c84530484114845f0fc22c7222fc12108be08a439288dc93372cc45eb8b8c91bb1f84a268b6c8e4b04841148fd48d9732c45f2468385162f9233fc2190f89117e7ce82298bda206c1148b0f16260fae58595dd228508a61f58229169e2c8c14995110bda0b044068bab0e1a1a849918a01140a440c48e89a902ba28ec5a48f7d0582047c6b482e79ec618b2114c81b04522c3c58595dd162617b48a142298bda0a2c406822905ce148448a9081141e2c9c8428b6e85cf0a2c2f6857d16462d5454c8b4914764ce4842934306d212bc2df8a0d18f2249c8f8902720b108a6173880d0516183c30882290a4224344bb8919052654441458be5280249921e4c6c50f8108a6435875f10b22be43af92a108be4f0c11442e7901a0a2c40d83c905ce430a1e4c60f0c220f221f5c2932a2220341458521121a420448c83ea8c0714a42178dc287d72f9459343c9901a0a2c40d90c3140227ec503891d122a22bc29082932a222c8c5a48a652ce62c8c4358af905a23c9c1b294cd10b1048603c8b750ca604820b2c6cb1609048609083c90c3a01e458d828b16a214845ba94531562294c018857d02ca206c44085cd214226b44bb83eb17062e449a4859908ee180c9288c0110762ecc88f926501ba10342e3460397062dd49108b7d298a485c84d84cd9396242a1f5c5cd11021484834909506a624543368b8b16fa16644e48b410e9211dc28a86e10c9a1bec41d83cd0f9105961458b7528a62e24406832316a214844a48985121626fc486891912ee56fc04b911f24ca0a9c20685c30cde417a090c07916ea194c1e481650b9a) (ReplayFast.packedGroup 6 0x8a48078b2715222cb42ac870d0d42500c5008e4d12f633cc1df500f9f8a0e2c4d88b690e1a1a845d58a01221e32545654fc595fa194c29085b90ab234f45008e4d12f6245449f829d19522c0a70bc95704522d2c5a78e1710122d347968fc51e332ec478c8ff79d16569a7e2ca310e493cb61c68777255d385e350870d16462eac500910f158e2be46cfc38b192928c63088ee694333c1488a9295011d232e29088070ab2232c65c8a331522374c6658dbb04720dba4fec84710860d9439a8f56919717dc2ac85b90a42201c69e8a0113f628144bd8987215e311c4d488cb1eca189c81a8628936316e4a3c8d3c92af1f8409d89fd1362286451884e70bda131c9fd8789045215f44ab819d234e033437d859f0b463c9418683651b3e2db4a348b529b3f201c849940292af4fec739941f12ae2db45bb8b531662295c55a90d316fe156491b852110863cdc5078a0d051a25ec4c389c71f0e1554217889f12ce22e423f87070dc1255ea0f8e7327f6367c5a58b65165258145b8852112ad367e70b8f2d065a3f145b38d9f0b213f162dc916513f641646238f649c2f2d24591920d169a0cb46dd8d9f99de35da518c5ed16aa2dbcaeb8b8d0b7254e24d8c7e1027627f450c822925da1ecc70b8d9f27f61e244d88b6d16ee2d4c5988a57156a50bc5bf85590a42164479b9237141e2854146897b130e22bc7c3918d0aaa1b0c2858421085e11bc44f938911720ad41948a3093631f84a0f84c727f604ec8228521136250ac5b28b292c0a2dc44abd00522ca1d444ab8a00936341144d88f2d9e5a2c9a4d8c13b1f8a168c4d885990e9211dc6064fc5827641147cec3a722c9385e70b8b328f67124c3d9819c9c2f2e341968b5516de507c7a08a0b812e282a6cfca1900ee01d43f089fd0f1208a41ce8005019a06748078b08943327f43f0822914321864a588f050222044c7928313222a167c1b180590202023c70b4a198fc227f49fd813b0f1208a47738f9d204e367c11283871f8a39cca0f949120ba2db45bb8b531662295c55a90d3285e2dfc56a85590a42210c79b86a5141e284c1468e3d1c9a26a42178d7114323fda82ed41f27f64114290905d28562d94594960516e245948028a010e9e255e8578956a0bb507c73993fb20b22c9c5b38acb065a1c0c35293011041416629085b90ab217dc65c9059051a255c796ca331522585c59549578bee15642dc9165140228144bd89a9154e322c4ab8f2ca0b3243479b89fb280941165a58b49241a2d34a918dba9b3f461c0058d610e4a2adc007800d02e6201c15d89351316374c2fb8d9ea04f3b9c9fd8b7916aa2dbc9d895d716662e342dc83871f8a0cb4329941f17023d044118a0b29224c3c500829d15ae3934a6c4f9d84521f8477387891f3a491c7e2900f960e2be457f8afd14562a24b0b8b009f8b484c3908d1924863c948154f9d93fa2c22773c07301a6166c2d084b51e4a3a2c2f58311020630c470bce17093200540f74e17892a07ac03649fd82761f8411489e710d60ac47ea94ab1c2e18440058725001e003477989fc9c2f21ac4f3885b19d64ebc1c78e7300161c940078ef313c22384290870310124c3a707d2e516a9369e9ae8846986b20344098b8c8f631e743878502845330d45ba8653186a08a45c58b1b006a2bb4aec8b51171e2dd4a2987b11aeb1fa45c447b18a42204c65c8b6b1562294c2dc86210f62374c42188470eaa22644b78d75130a268c2aa91c90d0259842824d75989a31e47c38c66845308a461a803515da32245824c6590e63194a558e752cfe4d9a632c87310b652acb3f4229986a2dd43298c35171e00d458d8b51165e14845b58aed16ea2ac452987e91712203418e82290b7223e42fa8a01140a25ecb3c89a9154e3e1c147840b080a358c4b88b992646141470b4c35806a04ea482cc85160d1ed62dc8c348c7b321457f42298ab208462dc8db711f1066e1c889d282430e4457c4035824203dc5a88b751636084411486530c0e2e2c4098035051614845ba94530bda39f4b3c8985137628344e48a0120162d040cd863d17061cfc753884d02e20d94770468ba13635c423f463d9102181c5c586090c0a52ec13b85151d661f2439a8c61106e444a0cdc6071716182430294bb0a4217b45c4819b27962e0a0cdc3230a4239f44c2900b16820a2c409890d123228344dd82251562294c44482770a2a3acc3e487350ec61bec4268b7d104e1b8c2e085c303a2075445e8f8111e210c48c880970d160a9c0cd8178845303dc09082110c0e2c6c5a8852116ea514c2f6865317161ed4597421181ee2dd432980f7171e2dac58d828b16a214845ba9453024217b410882291716204c73e8917121a4e4c5068c5b135a18f448293cd170524162908cf30862204c3c48f8718ca1a04352884d15a60d949638b048c7b2dac8408b8884530a2ca2985ed0c1e39d4b3f822910d2289431e881724aa2df231ecb91170608942908b751562294c48b890d1b86316c4d6843127462e62114c28b0a42514c83f8b88842303dc5a88b6b15622c6c5298b2f28a604842be8293120a14848408b89208a39d43b688652a9d03de0908229042203dc3298b1481ef181c9fd86050c1203dc3298d6116f218f42268dfb15fd18f66b0888704ee2bfc167837d1ce618f41ed499fa14e2b421fec2d70287))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fec2f686050c120c0c00591872116336c00688dd0e4a35849d888072cb61a9449a898b0ca627fc8058e450b8226144c38c79141e369aa6fcb5316862bbca5e8ad4a99b2c8c59493191641532e5a98b7726322d0aa63d08b11ba1c9477294bd8a42014a6ebc8071bad52e6140820f04320c2a5e0c50d1e2a191c97990ed1781528e10f816ca8f732f402e5479a5e6513aa36cbe7197951a60398077049245a4189830b03860334148546384821f1aa30c64d2aea166aa26cbff03ca076ca27806ea87f261ca1f54459a922bda94bcb792bae539c5a28b871a864a5c720544385a231b455d82b4a87f2d345b8900b16794f86b1c8a0f141a26f463c93e0a7db4fb4370540186ca383c9fd95452bc61bec39a9401100e51c2a16d2f3292e3b04a0b542b86ee491aa10cbff0b3257349219417001a2f7c937821d29154f869f093f8a833125496c92f321da5202a0bd609092a4b642e5841f14d6297cb288440a8032de498c8b44a7e3565c59453eb872e21145078a0d137a31e49fc951d27c33b44a8f53cfaa8a078c8768310a66f2de49749336a7972ddc97493caa79b567458453cbad062dda9e1c97901a650d4832806c92f301cc03a8978a0d3034c039838924f520a65838af516062afca0e906910514e8e1bd885aa74301d47734c9995ce2bc464c8aeea727016402b8732a6cf48345a552d1a5a2210a99fca4b15522f4a990c20713754c4e03a807301a601b423381ef096a1052972c2750306071a905cb770ca6482a968ccef24a9469e2dc91a69d873b0c18852c7870e47fa95ec7c90f7e090c14041b996a606e45778ad516864a063ee8052a4cf1c0c574525590463b64381943aa4171a8c61151a7a68e501225cc47308e212e428d444996262d24593844915c9352e18b8565127626941d68d4b246a35328c6cc291576321266accd516e62b343598b3aa2e32c9c5b48b6d16ce4b5457251678b424c842cd46518ca22d3a8a5cb7115d22dec5188acea2630e1c9685113aa0a1dfa885cad71702485c9e850db95b22c0457a8b0327a22afa746ce8d1659429658086fd1605040608080a2a12b2bfc2c88b00a06b2c0457a8b03206a2afa849c387071221ea732c21d02dd33c610f816e97cf08841b14a8784422fda419c83326e6123495847b5805a0ada1dfd0a5104508be3f283bf045e22141148a87077e1f8411487b517ce2d2c5bc8b7116ee58143818db9140225ec57f926719a12f9e3da87e121b62be457e8b07161216e429095df19e11ed686d8af921b62bf411483bf045e1f849fd90db15fe2c1c58485b90ab2148409d88850bee1ed43618cf10e6a35b413e93f700b20cfc9b28365012e2f9a678cdbb141e1a2e4bd9666845f1f941df82290d1633c4437837b10b608bc42c860f22d21e0487182430fc22be457e8e65160e16e4580926719b24d1a732c86f06f60f541ed833f025933c63458e7327f61f84a438cf11332383c889941f2622442c2dc881f140227ec7268c47212a2bc45c3829d1cc91a2e1df82290fc244c4437868b1196424a898c3bf0fc2444c11490a1222f2c24acc8afea2270efc1148b77171a4284acd510b8ab216e449f897712f6311c500881f297242562fb963897cf201c2dc85f7108e2f9c49f4a87950e4252871c2cf152d33c6a0f8b6516e62de45b88b772c0a363c37f8cf0a1b70efc8508228a15b482492350a1859e33421dfc7e5077d4256a5590939e16409a846c1ff0cf141fe1c58066a0d33ab4728505f96462d3c5aa8b4d1e362b1a82ec6a10d5a2cea82cd503108541162ac8afc9967148465949b1919600349d789b09c1f383c5a54bf78e66569c5fb503584c63b32813cab71abe491a807c5f70b72450a7e2d11503dd3e265c6832d0b7240fc3eb88229e5b0cb47e64ab38fe62aca1f3c7f307cd3c6606683129e1718441c7885a9c2f2d2454c8a3b166a2f866a68d84946716fc2de8d4c823716ec08d86289463442c6ed43bf8fc20efa4abc25b0f2d0efe4ab8229077e2b9c5708ae515de2bac3108af11462232c3458a0b1dc928c65738aeb0d42289c5428ae920ae436a505c38f1361232e46580d517c126c6069906500e61844aa58979892a119a465c77703d23c2c24a86f88d17183c90484930eea2ebc2d08e8b2b4e0c2437a43bf92ae0efc5b68b7716a62cc452b8ab51faa5a045c285210ab21fcc3298b8d285e1a8491b8e3d085e1a2c3eb87f7123a26f4753817119760adc15e82d128be373a3fbc6530ab214843508e3d086226944ee8a0f22623d9444c90ad11691a2e3508843141e39344bd90af26923e221dfc95704520b7c1df93fb13321a2cac785b90fee50ac8a18b288fef1884465468b93322de45aa8ab92bae35545998b870b720cb438686a110522804726897b12f257ec65443bf92ae385c1df8f191ce63cbc34587d521e620242dc8b7b16e22cac55491770ab22804726897b195257ec5dd468b8452183c97692ff056215f43fb84c716522c9c5199313165a194c2dc828d0e1a1a8495f8af5280610141c592031402280c00193a10e6a39344e5896d0d162caa3fbc2b113622d945b486531f8a1a845d5838b2406280442d873509da26f43fb87f508d6571a1dfce1704520efc3eb90f3101228c481f8b2b1e5a336a1dfce1712ae0efc5b28b2916e60cb43868a0a877f385c29082b112ae) (ReplayFast.packedGroup 6 0x40aa16ac2ad045e062430486050bda059c44187e10d8a00e4923827505aa0d7ca3193f5238e144c0e183c9043e1cc21afc2750d8a1f943f0946906be44941e442d5a7f647fc90981e906ca1bec68c8b07161248c418a9500855b08bc0c4860502ce220c15685730d861454402938925050ab611781890c0a1824a2185ed02ce1f842be8da71a164b1c1c38e732a0a0ab45bc8b5515722d145c0900b040e2612156c7e11a1639cca82941f27f61f941568b4b15322d34906932127190ab668593fb055a53cc5078843056a0af484a9426855b338c59d418982ce4fec3f2813b0fc208bc15683a703120f0c6858b0716122bdc57c8af529e6102ca81832d26160b54b0f884114890f0e0c4822f02ce0e9c3f082ad11064fec3f2813b0d8a00e465d83c306ca2c2421a85a30b9e4bcc13d843f0e6a1f0410f8be7042a070c18880d327e910d636288830b36034caba839d27ea192c13a892e87871b1444187e50fc2001406980cd2aea0d7c923850d28c2193c97987ff04f6072410f8f1486bf09d4a3487c11dc651b43984189845e059c1d382ad1ce61f9409d835f1a1606241e18365086a1bb42d194fd27f611049b3843e8ddb143403b88830b32298427493ac8883342c9fd843f088253cc500916529b65012220d66b167510fea748dd70e060cb459544358fca1f84a6f43c3845e059c1d3818906be01dca5c82b511061ff43ff8bc0874f1b0c1e141898fc204ec9fd82ad045e41a41af83a7070e50d400281671106110415a95750ffe193c32582bb0a2616540c4841f07f200b21d3c00f230e336c00693b1156e002c6b0908b065a278449a898b05761a940ad82bf0e060d94881905086bf08bc834816711061b141e194430a1a0d7c06a95750c9a31b42e592f302fe107c13d96510f8d0d7e2cd85a125e609ec68342ad82ce1f8411787b3147a0ab4983872124261ecc92393fb01a64f0ca97859b06ca078c39085a3160e0c443798b09062a1cd46eb42ad8fca08bc9639069001e110c20e94432352531a0b3d3fb0fca04ec3f0822f02ce17b4302860910f60ab41d3835f27990e9ea43941f19aa3b64b1c8a0d18f22ea49f8435f85a244c2156c6090fc2181443d87e5087e07a415693ff28ea471c37642ad86160c4c06685930b2e2f9c15641678fc24f34518877d02ce1f849fd87e5027608bc83483a706ca0e1c849843506be542476c435f845e1f8484985090ae61b245dd80d506120d7cb0484e502fe1664adb92f29777166c2d0955709ca11aa1d3c22f0fc241a4518877d02ce383ca1a8bbb074d0d7e28485732aba0d7c2ca8a6108d50e9e09d87e11db21f941d38cd49db32de45c3910b16650e9e3f094870fca04ec76c85a3074d3b661cb94870b3211dc9f88c0d22953356a438b8d21a652125ddc2d129224f1403384352c1128c63f287e1045e28c451e8bbb231651d412786ed8e66088453586ed1d852eee51e8005286a03349b2941917ce0a44a459608947b016c2e59242946308bc0b385730fc2383c9fd87e5027641a451e8bbb06ca424c28495cd0926168c2e592f314d6551439a8c070df6335476c8b79170e28c45994cd58d9211ac1fd83a716f22e1c59986a10ca64afc19682c10fae46ca5ddc22f0fc241a43f28005019a32545dd95cd0926172c979936517ce52025ddc87b03d24abc18591691e3128f611787e120d2059c2b987e516ee5a0451e90930a12573424985a30b964bcc5359545180e1beca4286c908d60fec5dd4a3d8fc22ddcb4087e5192a521437d8a3c82cf1f8470793fb0fca08bc30e857d2796059c2f686050c124a5c43d8807279a10fca4393e0887f0e1c9a892ae82cf15f4117861d0fc2383c9e593fb0fca04ec0b39337283e521c1cb93eb299a0d945d493cd140232541cb948719aa53cc90d8b3a82cf15f4117861d0fc2383c9e587e5285a059c21f844128024b620b3d50f02ce4ffc8c59475083e07a4399821f0442297ca4992cd13dd059ea1a943f282e50847608f57280245a40b3550faa1e4ffc8c59475083e07a4399821f0442297c96695bcaa1f50d4a1f9417284207ac7ab92f3280245a4adb542d8afa08bc30e87e11c1e4f2c3f290692842173c97981e32802424ca16943517ce0a44a0c950ea8034bcc0f185cf0b96168ca008493285a2f9c37b4c73910e15cc1fe8c72874f0e9c6dc41bb8d8606ec92387c70f920924aa7d1252a972f9c1855463a38e518c1ce552b8d8606ec92387630f8d549e10a92cca7ff172c2469619238e0e7412386f8855b4ac415693feaa4700dc23a55198cb61b8aa8bc6a91b694f3e5c68b8516622b5478d8b7ea3170e7430480d323164f3ca975475a8ea55141ce92f30c12490aa89d11f16995426a4383971db25212518ca3115ad3b664038845141a284463c8e2b1db24fc4196810915d552165bb8b8516622bbc5188ad4886b142421a8f0d2ab92eee5bb8b852aaa194c62b8bbaa87f18249e14f19a86a01dca0c806f02cf52140b3854f9e320a421e0ce7315ee153c1e089ad184a30fa84ac7490a9d191636280390c890b5684a8b55168a0b545c0509595ee2be420590952c3e50fc507550596a62ddc5c68b4321a64a6aa81caff1ec24c62a80c807108e33bc76c54ff95ee2be484a94f3141d53f65aa94e703cd53ce72683c0a9d726d462d952aa9d3375c19694cc9b4f)) (q (ReplayFast.packedGroup 6 0x354184843f25b23fdc5e44e8980f21af43f085a10b3612d424a85eb020630c4036843e9a231f8420d80791a121f949d04d09855a2aec60386969897093c3c145e7901e179a36fd60b21b5179e37095511c8512ee125869c8837106c3f0943500f21adc25d807500ee1d9c0b381bb1a021a5421d84df00e23d5c0c0818d1d9e179c44293752ab61efa2f3c4210d6e52e474986fb0bce2d545b78b4515ae2e342dc840b1a22529a2f3cfbf160e2be497d8afc897701e435b84bb0bce348c9ec800c8bcf22143f0943500f21adc36f802d173e3a2c98982ad001e10dc13b876917d912ee03c86b70976348c00680d3061a04c4082859a826304c408a44bb8fc250d403c86b70dbe00b45cf85e707ee119c2d08769019a1a5c2f5823f098612ec3e1402d805a00bc34d4b9f8b32166c06982ad07ee00ba36fd43514621d7468c8a6d019a31aa2f3c7e11d1601e435b869b0d2a1da48b481ef01a61f94792830e883701e420d87e1286a1b7c74585e700ea01dc6848a451896059c35f86bd05062e7c90f8e889d1b1fd41ea4c4b802a30743f08ecf03024dd425d8b9f182710e49344b9fa83e369c9954a4580f2587497687ff88762e7a2f3c6df00f2106c3f094350ffe507c52280150bce1afc35e932b087a369c1d3830b04921e0a2f3c0790fc23a2ca43941f0b460f043c18f5d04922574185833b02de04ec7698f7d160e179c40f4a458ffe01e420d87e1286a1b7c74594870b465874989800f0fca291435f86bd1f7e4cac4ce8db913f628149ac8c471352304c2058b49169e50948e44a45a90e1ecc21084371f7e4cac398899d1a8227ec5228c47182529165008e4d02da24bc68693592596102c9fe492f85ae061413981c08fff1b7c03c87e1286a4f0c7fb8a31145a1af43ff46df883601e45ff86df125e312cb0e8a450b31369e4ce9487062a0cec92a89fb26b2311c609840b16922d3c6c78b4c98272ce459f8d8f1679291603b84e9037612142728d990d7e4dd4948869c90535074b334731948a2d3236fc41b0fc22ffc03c85990b3611dc0698731283e53dca2688292c3a12643f2830b2c56062c02d831502de1b7c7698d1f18261cd42108f7d1606369c746909b17013a36a43909b1489369e4e58a031b1b52cc5834a4596ce4bec5bf4829a89a513c19e830a8e63166c069841b0fc22ffc03c92d924860cf4760802d005e29b4037869b2a1610fa148c2912c55106e398807700ea01e420d86bd0872340427188290fc250d45228015182630749344a45a5da2e82414c73100f201dc03a841b0d7a34043b8873502ce10e45ff8c4b00e225747678c13062a436c3f494871051106e398807700f21f8409d87e50836168c6848e8b1e4a521c995830b133a36e40f781491402059c72686bf0ffa0acc522441b8fca1f8420d4d099e2658d47fb4bc18bee0f0a20dc0790e6224bc995872b1896106c5ff807117824e6c27284c50b3a033402e81df06160a44b148181031a335674f8cd497834caca438079182625746868e9f1781338e80f8b3c99ab521c6868bc0989701dc03a8f0d0b312f0657e85f720692eee5aa8b4515e2014c56b492f97fe1dc496c8f5700e11cc603c87e10fca50d4773892f0d7a1cc47fb8f2514620c2ca7b87b303ca48f2398c079125e1af400280cd0fc21f9477394350e6253dc3d9944d086e00bc1858291267524be3f087e51dce04ec03c8bc10b463fdc792892f0616521c99594f7048a09244ce8db9258a1a5c50087fd1c9a2eea5e0c7e10fca3b9c00280cd286a04ec03c87310b32507ca43932b29ee2674a269403061628041488e4d2c5658741fb87b30efa1ff45ddd3d3148b589c1af4a31a86a4f0c516800f001a00bc220492fa86a01e49e18a2d0fff003c21f47b38d361a5412687828efb1afc0c2869a8e6350d403c93c325b210fc35e8441005e1bb67ab8773001911069dc8288887f3efc21e82890ee6003439288dd02e64ec48c380170b7214844038e5c886b1e0c8d143c98e722d321e1ceb916dd079e32a81e685ab0b5458143c18d2e062c0a4962d26bd0e9e34e8289029258b21afcb2b1b1a509a182cb2b0caa3a3216acaf915fa2bdc5808655229d0ab634d91690d2903de35f843d182603da0ddc4e909ca1a520b3c69709da1a6a07bc43d005a1a6a03cc22f01ee21b4303916f00f20e341c781672956409a0b3c0f7045e181c03c916f10da215c89e81670ae6532428484e90c9e55d42d0416781ee1f943f0822f0c0e21b403c916f227a059a0c4c9dd140236d47098ace82cf0e2c30388570e6a0e3ca64877509d2138ca43872b18965334a6585a325e63a7419691771402281c48e88af05822be42d0836506120c141d68253044605346ad40f7827603dc3f0822f02ce42840c486050c1206ec68493cc837750ac3f2813b0fc24f343228b07298e47fc16a418982ce428411787e1031248e49e6418982ce42843f2813b0fc208bc0c48b0703760b543d993070e420ab49098379248d0b5657c8d0b16120f0484a8acf0586509a156ca3d2ca506ee0b390a10fc24f320c4c16721421f943f0822f0c8a4f320b3c7e50fc208bc0b388830312181430482ad05aa15cc3618515100a4a0c16c86c328c654ac0dd42d5855a08bc0c485ed02ce4fec3f287e105aa369c6858b07161253fc8ff921306ca1bec68c9501062a) (ReplayFast.packedGroup 6 0xe742d195571d9e1fec18a8a3d9a1a521ca0f8a3c8427084c74447fb8a12304a184c079077600140b780770fc20c243fd872b01161ffcb0e80d5286a16841ba84e91c211fee03c81bb0b3216842e580d500e210ec1fc869509c6107c36fc8870ae611cc1fe8036861301e400287e5077605bc3f083090e56022c3ff961d00f21af435f869f0fc204eca0f943517fe0d942d184359d1210d45c394cf171910d674487f1290e507c9e7881f1402393475f84350816056c562430987761f8403c80050fca05bc263807705be15f40b381bb0b3216842d185cb25e603540fb807107be10ec1fc869509c61fec36f828703221cac20f816b044615cc239830927120ad236fc6950e6a07dc2d186de92d715746d546df830e0fec09d86df160e0cb457a47fb8d2a1cd41fd82df062a04ec20f857308e61b7c01b429d9c9a19e414e89148dbf521ca0f81871d3e2c1c4118a01140639344bd89cb2a26303c32a92890cf205542318dd70462075c483890112d611fc01f8b9888c749945aa416f89261dc4b1b4005877601e40b786b708c6001400a8d23001a034c8b3400580f20eec0b784630d6e106c0168b9f28f2172c00293750ff64c540074005877601e40b786b708c6106c0169479000a1fec2338e6f07ee46a436f47fb8d6e01cc0ed8d0906151b7e002807902de1adc1dd846308362e7c2d187e10d2a0ab439a80d3283e0c3409d836507123a7c5838b091bae211457c832d141e25ec827400580f205bc35b83bb08c6106c5cf85a3005a51e43f08883062a086487687c10e6a1da400780d3000a0d941c48e9f160e375c58444638eba4c1c1d3c1e30e421bca10fc015002201cc1bc8783074d051e0a28147043e1a72109c21326aa3afa148c145028e1a5c10fcc4b0615084e36f8b0082df084c00a83bb0fc2087ca0f80790fca521c8b380d3001a58ac0f2814d05221a7c35f86bd0fea1fec3fe816f269a016c10e8cd50a320c2c9608a6106ca168c65d881f1402393421a87cd0ce910d682f830fa596338a148c01522ce034c006818b03ca58ac3f287e10f6634241e0824306160a4410e888702de0b5c0e3880508c600e2148c0151d7212642cc85a10b9e034c148421387761f8410f807917921cac35f87e5083605acb0e821328f2016c643833d29ee034ca9e830e8427084c5e4430f8836587435f87e502d61f8439585a10b360fdc979843503b653041874213842601e435e821f07761fd43fd934d2aea0014761810b29ed335666a8ebd0009084e03c86bd07761f843f28eb90a320c5410f94870d7e1a7ca0f87f50ff61ff4530934d0b464bcc1098ee7147b3a7c51e4ee799aa0c4c75ec2b327a6034c55b4cd598960e1c0858d129793087c1dd87e100f21ecc3f2841b005e2e7c1fb84370b46172c979846700e634245e4872b19aa221c6439375272205aa66ac7e100f21a5c39a87e519aa0aec86d4cd5848600e4a344bc983b61f94a0f823f031e061474f94870e5605ac6868223190e0c5451ed0db1976208c50089fb1c9a311c75f8a3120be102c5a28b3f0e722cf2518ce9f1606534c21fc8411e7d087e03c83bb147a10fc35e87e114624c1c3fa87fb269a042c006962b043e28b2518d3c30dd910fe51e81eb07761f8403c930700ae04ec51883651a120e241bc80d30b360c442d1831517b2087439a814b030232ec74f843e94634f0c518821f2c5528f603c8bc90d7a1afc1dd87e1147a4c1c3f28cd51d7a3a4c3b994c69d7b2ffca4b800b21da28b2749ca6d092a29aa66ad30700ae1f9466a4bc987761f8403c8a3d260e1f9402b8bc919ab25e403680a318612f266849435005a1254007877314d510fe6eb8b8716662b5c3869144883703545e48bfe877701e421f86b708363a4c00a8d2319aa01d43b381671a021a540c6939b073a22143e383bb1d793b66792859a9d7301647914e9d8ab22db2749c079087e1adc66a876703761a542d0843b1ee9335621f87e1083601e435b8cd499e33a2c2f581ef020a4b325e0d32b178250744ce4a4589263a7221fc41b1d720dd43f08a45087e0d9403c92ff19e2521c76c86bd26563a4c23b8e9f1782568ca1d86550e72179a749c0790d7e3a4c348868f09e13b6697692ff00f2059c0dd81810b32168c6098bc19d3e521ca0f932b133a207c4fd8c47108a2f044234eb98fc2291421f807700ea106c03c839d031a34440b386bf1d253a763b88c169d271f942cc85a11d160c249784e899f5a417a688c4e909ca3662522c43f00ee106c03c8d1106ea291427481bb1c2313948d14a45887e1f8467885a101aa2912678ccf100f1344603c841b087e1f843f2807700ea0e746788a4501aa2ffc7458f25238133c678984931fee16625e4d2dd1c2110fe20d843f17920de41bb800c97931f8403c8d110d7a1afc20d843f2936005400883651792507c62594872656267474f8fbf087a417c144869d01a60524188831524aa540450094291fc239344bd840b1a9257ba5e4c0791a221afc21f87e100f21f945e4800d2c5633c45164d1188361f8403c8cd59a120de45e4c7e51dcd10fe20d807917920de41bb8d09087e53da5e4c7e100f2344435e843f2656106c35f8bc901a653dc1c38cd4979301e43f2841b1a2210fc62587e10b42166c25a8e8b1e4a12648e083f7097610d221fc0790d7a1f8420d8e8901a6))) (q (q (ReplayFast.packedGroup 6 0x51c6f08e9f0226034c10f906500f21f8403985ed0d2a1a6c39a81911da6107c03688d9011e3c143778091062a3bc42d1868d09f62dbc5c3843f16891a365c28b4316da10fe49f892d1b95107e24a83f9083e3bc2080c00502d6051c08980d3043e41945d6843f00da023c0808f0489f7201c6f5884282df3efc27d816f29bd18de7df8ed321ce3a7c27d816f170a2d0c5b68e251236372a0b7c8071086283c506898718f20c1c0b744fb96de2e1c5c68b450e1a44e220fc4bf083d10fe10f8495000a05ac3048079028e044c3f08ef11d16569c37887350b46034c03985ed086e1a6c1fc83fb097e4dd4a9e92911d3e3b4c5848f7d20b2418450743078e1a36e210fc00502d6044c0698073028e01e4328807300ea1e0c00a821f227e0f020c5c20f03dd05ae0b587e1000a01e4543818b148a00320c5c079000a051c0b587e1031610fc54386bd0d3e0c1c0b98d130e4a4ec48c3800f0016237439a85b910be201c00b84618a02399a183c7e1150e1afcb1784e709de3c4cb0981910df229fc5fb8375059e0c1c746443f842618620c5c0790fca1f84302818b0d7e1af454394c68317181468482ad0dda181427d84c082d71f8403c818b0d7a1afca0f8147000a1f940b587f50ffa10fc03b962f0c0a06349958da725220d945e0443fa9ee58ac73292c082d701e40c5872b01161af435f8147000a05ac21f961d01aa4caca0f86192962369cb178cd7032110fe3ff861882d701e40c586bf0fca05ac39586bd028e001430294f706ee321c21f961d087a3ccc46c443fa5e6051c03c80050c0a53dc0c5872b011610fc34883f70b3e033402e84c50c7611822a7d5d7177511860a38079000a1814a7b8377110e062ca4386bd0d7e1a7c2f682bb02761ff474f8a3d07b6094c5848ecd160110fe1bb8f3307f20a462cb84890829062e03c800504263424a7b81e711b210d415681470fca0a4400a962b03160c4c18585930b2e4dd43958e6505ae071c23080f6852301e400282131a1253dc0f388d9055a00bc30c83f3086e0fdc1858079000a051c44387e5283e17b418a9375067a47cc0b6872b1d3e2c24581892f2c1e537c31b880529660af44fd8f0f284d051e0028079028e1adc3f0821305220054691800d0c12034c0898f0520ca1f947928eb91b250a4603c8005028e1adc10987e10fca0a443ae8feb074e4fdc066843f0c12298225dc98528b6155221fcd0909f64d7a148c079000a051c95b86b70fca084c3f08d09052200b400583bb83ce2362148c6b70426342400786190ed2079c21a88832a9e1f02109c4eb09de1a520a3c7e1028d05bea2c8554828f05bc00285ed00f21f941dd82910d3e1afc35e87fd028e034c0898d5120ca084a0a3c079000a05bc3f283bb05221af435f8015001a58ac5438e65087a051a148c29100e6034c08990650f060f02148cd09001a58ac0f28a870a9e0a421ddc0790fca05bc002843f0d3e1afc1dd87fb150e12ec0698a1900da12547788ff70de2022c3468a5e8977002c00784ba8ff71fec1ddc079087e1afc34f87e502de00141dd8a31150f28b43b981e90df2165c5438ec294631824181800b0977336c7728d132762461c84580170e6a201c42f91f8877700143048079087e1af435f869f0fca05bc2f694f709761a4410987fd2769084e74f8ad9160e507c1dd948717522c8c59982131e7d12ee21f80790e56022c0b780051e6612ec46c94d7062512ee62584ba887f10fc0b780050c3228c421f80790fca00140698a618226286401684951de23c941864a1982262862518c43f0ff70014a58807902de0014a7b80d3022619467e28312887f01e40b780050c120ab468484c1087e13ee3b981e90df2236424a802e89831824181800b005910fe03c816f000a182468482ad29ee079c46c802f086e47cca0f80050bda3a7c1dd8b07295e52ca21ac243047e1a5a1ddca0113f639346238f3f16aa2e1c5c08d491689079e12282490d2d05be3f08079000a13bc27586950d7a1afcb1784c700ee01d43f2816f148a06341ce81e682df01e43f2800509d613bc34a84e70c0a01dc03a816f1e2629ac7fb84c129a21ffc795416f8c0a01dc03a872b01161ffc79594d11d163c940f792cc800b0eec03c800502de1adc44187670a1a06ec3e387bf043658c2184ca3d15d5084ea438a0d28fa31e42058ed11641079e2be81491d9e0c4c0668d0d062a521ca0f8e9f160e20844fd8c47140239341b181f703ce2c0c1098309087e505475f43099042280c4e58e2b1402393432891e321c2170c2e0923f1f8e3afa109c82113f6311c51890da83cf3434109416f800a0eec3fd84fb00f21fec35f86bd0d3e10d41dd800502de1f84184948702761f94a0f85a30b964bcc9ba81df06160d941ba8e9f29be2984a3881e694c329840f3cb551702539c0f34a3d969e51645688053167d1fee1dd843500f200143f0816f0612521c09d87e5002a507c0b381bb030206340a285990b464bccaab93770ff60d94a6f8b09147a298680e83c987922d3a51ece9f28e110d600283bb173e10d427dc59909ba298221ac00500ee01e45cf86bf050e1af434f83bb0fc20c2409d87e502de507c2d192f303be13ec0a58e6506160d9421a44fb8e5606340a284fb14792e7e03c83bb000a0c243f2801502de01dc03a87e102ce06ec0c0818d0b32) (ReplayFast.packedGroup 6 0x6de3f185ed0c0e06dc2d185d3083e1eeea5f948716822dac5c1913b171106de0db87e31ce906de20f87e70fc61dec303860f0c220d7c36994d5087a0fdc3f580130b3e02e406b922500ae03d40f981b706ca14f699a8b88836f21640db8894883f107c3b788cb0f7214f4763838f1a251ee630786111a25107e20f87e31d122c12233c7ff001d107e3078611083e409c0b1c38d02c5107e308860f06be119c3b2841f1a261f9c741806f10e603549588ec309321fac75c441f88ce107c3b291dd182631ec3dd87af0f722fac2cb83f72b860c4a5f5c08b07f2167c2628691019a3c1c02e4467883e1f8c36984670d1a2fac2e48c690b322ffc0698dd79bae0d7c0c08779233d375e84494ba97d71f8c2338beb0b46174c7368d938e6a11825f5c7e308ce1a342cd80d30fce39b43bc94ba89830e3c9ec44678c1e107c3f186d308ce5374045922b29aa304a233c6110c1e409c20f87e30da6183c3bd818508ce10f434e44678fc6181c1c6937908ce107c369877b0a3a53541fb859f019a1f9c3958895098a4dd41398beb00b9119e9ad85d10ba6164c0ed84151129107e2608d930d1a559c854841f08cd364e260860f0c22523c15644c18fc613043468e891b261d9471f8861071e4d7c20f8dd7037616626ebd35f0b464d6c74086970fd606045a08b7d17122b4c2a886551a821ac46eb8a009d0301c406a85a109ba139434c819104f61f0c11095269b2713047448e811b253a26346920307161de4b2590269d031a342e48c690b32034c78681bb1001364e3f384c11b260dec26087e31cda1de434693d929751186a438b4116fa2dac5c18b8910121ab42304d938fc639b43bc868d112a3c2c92344c18c1e184430384c10eca364c9af887310ca214c3f581e7086a0c4c18580cd17ce3ae46f5c5170f8515465be870317111306308860f1bd613042a84deb8fce37ac1bd86070a3a18443958da7182610fc0f384c51c234dd41854deb86f6058a2a8c7e70fc6183c30883c10c0e22546c9877b182615426ebce4d0cea056c5764c4994ca31248594da78c1e18444004d939d024d7a6b9c861021e459c2d08d2387ee1a52678c07310c2043c8b385a1002a0fdc8d1434f8ef20d3a0c4c7651809042668681891c9a04244ed8c7922ee54b2671c39123e533561c89378994707d4a3f41099a1a3f243ca81092166400c5654285830e0a12643d1190971304e3078611001d2fde7268ca89793183c3ba853c946714044d189db204218bc5198d849783202439b8eae973f1abc95f4a8794022b64651832d104d29fe3078cc694c30e04652421f8d6e087a52fc86f0c22493a522c2130376168251ec77324a528c63b895e2900310f415647fb830e31b2376d153167910fe0dd83f705590eee35f818705a24b1434d8c0705710d163b986f8826316842cc80fb2cd1038e00280e30c220e3c0698f0b227a45bc431830d1db20d14098430f871e05ba071c00500f2038c35b886b13ce52ac10fc76526bd038e00280790776087c187838b0ff610fc00980d50dda2364186860f26d2409c431939911960b2c07147fb8716257221fc00507760c3c1c58079087e1fec3079027273220049bc443f87760c3c0028079087e183c260d0270ef64a9a1ddc00500f221bc1bd913d26f2183c813430f800a01e4260860f07761af41af830f00160e34a1c492f96622b545a181a916d90d7e00a800d087a1dec7ad430f800a130403c83bb0d7a1afc34f860f0bda087c497838d11964de443187e51606537c1af830f16922c8c56381a916690c3ea43830f17e6280c9a39170861f35241878ac502b62b7a497c00f02e62adc3928cdb11ba422c00b802f0a02381c4f0892d8dfa35248848db287770014260860f00f20f04496800b071a0eea1e0c00d275e1dec1e0492d800a13043078079125a218c4978a19871a4de2496c21f000a1304496860f00f224bc3bd88cb0d2e1f940c28af9290e2c0ca6f835f02762024a018a011c9a089c6a494e4925f003c016492d800a13043078079204e246e3bd806f086e1a52260c21f000a01e434686ed09821fec00687f5198d1fee03c86bd043e1bb403c80050d1a1fec00781731a261c9446e80170e6a1dbc4f087fd8caa35ca3fdc00500f21de403887ff1caa4bb2376c079000a1a3400880d517fe002c2d087790926121472a8cf08d1b0e3495644c18fca130231dcead1b6518de404881f1cba281c59c8b2128a22b12260c43f001a01e4002877902ce06046808e55148a06eca43813b0b32168ca6f830906be202440f8a011c9a089ca04443f800a01e4016841f1a124ab4007441f8ef210ec34a421f800a45bc03c860710da051e66394c88203063c34c40e39d723c94a714005800a038c304807902021adc0a38d3f0226034c0398de1043e1d7483291a4843f01e40a3810101c6001430480d302261adc6f08e9f04261f842f6941f02de0f047828735062a2c249688b0682df01cc32840e380f2001408086b70426051c44280e30c3105ae691800c81c7084c071800d0981038e3b482771a2a3b8c31d80e2820300140b5811301a601e40a3810d00e6040435f91150fea1ff4a564101800a05ac0a38de11d3e087c03c81130fc2034c5d6860900ea17b4080841f084210f41fb8ef10b463a2cad386f10e6a18dc0b7441f800a05ac30481011f7e)) (q (ReplayFast.packedGroup 6 0x9c63f18a9b015a04c43af8e9301ea00c428c85d526b6174468c87a504e252ea28cc7e3153602b409881af17121d7c7498b1b01ea00c45d8859b297602e43f58ce910c22bb437d836529f504c6056813115363a4c92885c9176214647ae8073281a21d43f180f50fce2e245a08b7517062c6c5dc870d0e6a52344df92a49ebb04c454d80ad0b922ec43f187e729761ddcb3d4bb98fc62a6c09885c9176202b43f3967a82631f8c5a08b8316d6140407a8b750d4e3a4c58d80ad0262168c2e98b89101a1c3473387352ce904c607a87e316ea194c0988b4117062dac3538f5d0e6a2ee43868f929ebb02b4ada859a82633a4c09887e3015a2a6ca5d8f2b8eee55fc4544e9395361f8c4658bc90fce38c650594ba9b5b4b642cc859b091a031c68c957c8a3f1d7c1d39654826302b454d80f51762124c09885d10a3d22a63f39396815b38c4303860f01ea1f8c73a80ad170604dc74940ad8fc62d043038b6b01ea2dd43538a9b1cea232c58d842b044a1f9c5c48ab114a639c42f688a9015a36b2454c95b12b231e486488a9218d02b628086a708561154ac98a05135202b2301c65d0c0538c63f18a9b0c1e181c795875f01ea39d471887e7171217b43f5813716ea2c6ca298aed051620345a0842b1562294c73886530d46370c67486fb1eba52345f98d7c9ebb1bec68c948d01ba2fcc33a815d22b93d6e0b88ccc9e67232c8134ce9a63a1bcc674823d0f853cae3f18607153639d43f38d93912a4a845824a9b9b262a6c2e4859908ee1f9c07a87e316822df45ba8b891e562e0c43881649e57196c40487370dfe4fb47754f25ac9e56d2740d32d2cad37ae576948329d92a6e3f387e301ea2a6c63287eb0fc637ac58d80f50fce514c5be8b8910122dd432d8b411562294c576828b1d02168ca9d8f8f140214a472689bd0d464b2c95281550e9a1d2c5cd4e818fc637ac58d87e701ea514c5a08d930b3602e45768b2f17121544a7d83671d0137ae3f180f50fce2a6c6c98deb1e474d6c7838b049bd71f8c07a87e71536364c2cd80d31bd652ec3b58f19a4062c12783c38b1e0d3c3e01c81c29e0f480c88a876d0ed63b9e06990269dc721cc42d4ebf90e64e8a6f5c76d071a2182138c2711bd5364e6c987e70c0e184430780f50fc604dca5d82251d262d04a2987eb1d013a4e3b6887304ee2fb2746c1711dc13a065978b750d4615442158b7d0cb62e244048a5315da50cc5d4963314020ffc72689bd221e4b2c34481351ac9375e00681e5275e0c2a6d3cae706462dda537cb7d17061bf45374d938fc603d430387e71537521c537cb4116fa2dac5c18a9b16e911869ba830c883f03448b340f581ea107c2e4860718d22ec496c8ec7021e10f455d8e06883f03d43b7841f08c23b1c42b91fb0ffe1e9421e8e070d2a2aec12586bb0f5e043c1c986f329ea07840c847ff8ffe23ee3b788571d8e1f8c9ad85d32c2627d444a83851a251ffe763876f1762166c3ff810f1a25118607a876f083e1f8c30786110f72299c2308da70f771dbc3dd8495087a381c55d824514521ebc37947bb868a3ca41238a2888c3183c308835f01ea1dbc53387b9083e1f8c180843d0fce004c24a8a6f1d250c0697082ac81eb0c0407a841f0fc611842e48c690fce166423b8e8110b64ab4430887110ea1cd43bc94871d1a10444ed80d10f7634345c18ad31b6a2cba3ddc8fb07ee1a6c0c38b0488c31f8c6c985d30b461eec39a876508c11eee6c985d30fc60c0407a841f10ae375c4398ebf0f753b66430834f1a113afe07a83011db2107c75e8ebe9db301d46b94ebd90c23af41c8818726be139434c4ebf81ea2184180841f0b42043c6678ebd836e0e526ebc86106ca215c3f189f5112a0e149af81bb0b4202e43f5853c9b271f8c18080f5083e1fac3f38e8110c21cd43b28dd71b263432740c59903763a026c9c41f01ea0c043f187eb0fce27d46c987351bae3a265a086ad170523ee47d806c9d03166c0878d089b2716644308e89070a06ec6894301883e0c0435d87e30fce1eea180c7e30602168c2e985c91b261f8c07a83010ba61724b3a49f58ef64ab42bdc85707062252180c7e30da603d420f85990b3611dc2bd87e7297e521c74089f510ea3a2439a8b7d17062e2458d8b2f0602426a746d4bf18f2271c74694b3181e3a1a746cb8521362dfa744c59b0b3221840878395030e467c6894e818fc62f0e5e192ac8af703d42cc90a90b361f8c34f841f0fd61ffc3f389f5112a375c39a8861070a51ac2bd4dd7a90e52fc5a08b6b17062e2458d8aed0a020c8c75749f58da629fc42d810f0016375a3ffc7e30ef64ab442b83830fce225207ac0f50fce1d943f186070c22183c2f6841f0ffe4d7c0db8e810b464d6c0fb89f516821ac45694e8181ea18443b287ff0fc6181c20f8da79b4e10fc34a954707e615ea4face71044a30645298ab116822df45b58b89165e19544fa8a01140a39344d48d7d0c52189c08e8fb6983321cc9254beb996231e44fa94a48fff1f8c07a87e70d76107c3ddc7eb18ca55ba0f9c01307ee1a442cf825101ae015c0f940f58fc6181c2f6841f01ea168c2e987ba836f1dec92940f5836e1f8c30386110c1e107c6d382ad1a12004c609843f1832216421a859f0fd61a5c3f380d7244a061444a80f517060f4c15e8b7d17122b4c58d938515d9) (q (ReplayFast.packedGroup 6 0x3d613a9410811b03d40a586070b92166424687e3015a1f9c6348bb10ada05840658465011a03442a4955f0fd60fec3bb845910c21bec14883e682c31fac07a814b0c0e31a43f385c9176205843f1817d07f652ec50591cf1d8e0a220bec14b0c0e31a405685c90ada0c7c2a4416180e61ddc5d0816082971fac0a580f50fc605f422185431e562ec4ab6859a88b33834ad594f4888705f4056814b082e03d4307861100161ddc3f385472b8229aa148cabb1a1240dc34e42518e1a2baa0bec14b07f603d43f1817d04a20a443f38f2b2976282c1444291979215ea144cb8317121c341f34251815a105c20980f511f63b1c3b78bb1239e342481b828882fb02b40a5841301ea1f8c307861104a21f9c2a18541052239d43bb8ba102fa1b3401b8c8687cf2e0c5768b1b17122dd4a4491b48523232c73a42518c22183c3b782890f7229b422c8d2082971fac07a8251029623ec2e985d126b602b4148853f07ce004c4d8803108861dd428d89e8888703d43f188a910c2584c1c2800a87cf052c29f80f504a223ec2e885d305220f9c01880ad0af6146c23584210fc64d6c2d1945308862f1c39a87fe93632f24505800a8fff2e445c48b752a76194c903457b80ea124c98443e781ea02b45e489b114160f9a148c0f50ba61f8c3bb857b10c1052e3f5814a82c301cc46580d6829709442cd80f50fc63cac0a580d11e41052e05682510b361f8c07a8f2b0fce166497e848d25b22ec44fa87ff0062514c5c8844308de0a44015800d018e043c02e886102c2078439a814b02e22e0c5768b1b17122dd438692f51bf222c24fac2510b361f8c07a8f2b17623b9a4f4c44308d509463f1825101ea39d43bb8a6684a31fac3f18e750fc602b407a825113d21f9c308860f0eee27d45e080f50eee1f8c04780b90b2e4c7437c86fb03962bb458d8b89116224dc8fe4bc197423cec0be859f0d9a00dc97e8f7508dd2e8602c805714d61ccc24a95ba82fb3cec2cf8495091a01bc02e816102fa4dea4fac7e3015a09444f4954725fa3dd41488ce9160927a607a876f0f721f8c136cce316090946308860f1e6603d605680f50b92181c2b68c690b32094473780750a124eac323425181ea181c2e480ad18d215b49de854881eb1fac12880ad088a1f8c296857d13d2168c2e99487297e2df45c18aed17122c6ca4e83231406272c07a8b9116ea1cdc79e8bc1099209b207ac7e315da2df45c189e90ba60944a4e8a011c9a42cc56980f50cfa27d4a4a945717261de4a5d839310b6347c44a44e589ca0fdc8b349e984a203d43f185990b3611dc05c87e7290e2df45768b8916364cd432a832306ca3b1410349099742236402e8f1d018e003a46cc059091201b406b453d871a32f222dd44d23ad0f9e007933284a303d405684450fc614b42be8b7d17062dac32a86fd0fce2e241288b9116ea1cdcac689db0f2a13e413685a30b3211dc10383151d0239b2136c8090caa384c95f8a0313963edc60742518fc62e245c1868d1cda1cd43bc94bb01a6166c2d085a308ee384c6058c0e840f20243708c0b2965058e6d38b1481eb1fac3f18b7d17061bf432a8e75015a03d41fd81630b464d6c2e98b890e56202495f881f01162e7c5c88a0115a61dec726826d030a19e434c814d08b6070a0b1c0f51fda02b420b841307f61f8c5768b7d17061bf432a8b6b14a615f49ef816316360a2c40b820728a62e445ba867321ee1cdc63e89ad135e14a42188c0913b63cf4a8c8ff9217a11fa103c7e316fa03d41fd80ad0826105c7f693df02c62c6c05c8aed170639d43bd87e71712527429e8a0113f60d947268c3726f242cc8fe889515a6072c8b941638c22183c95880cd13d201746eb831526e608745c4962b1722587a07ac7e315da2df45b58b831cea02b4222852d01ea168c2e98b891a82280450189fb1c9a26f471590b315a6058c58d820704071dec74941638fc6058c73a40f58fc62bb45be8b8316d639d405684450a5a03d458d87e7171252745008a0313f639344de8e2b21662b4c103877b0405081e1918b830dfa1954529945317222dd4b0f86750e6e41041f3840f1f26252a101c7e31cea3a4c05641e587220aea07ac7e315da2df45c1865516d639d455880ad088a14b42be82df071a1f9c5c480f50e6a1dec124945317222dd44758207061626ec4ed831515664bd47fc961f2512103c888890912a103d63f18b830dfa39d41c68b8911b203d45c88fc50fc62dd439b94530dfa39d41c688d90caa2ac4308860f0afa09444f4820703ca375c10189bb1cca2ff497a4fc58fc604c2128cb750e6e514c37e8655156215f487882071376276c97a86850f2e05c4210825307f2094424491ea81eb1f8c73a838d0c22183c05688591f8a03d444a48d99012195446c92b101aa072c23b830d0dca0c544e58a031aed3f164f48e931bae3994b154fb783fe306c8b54f938caa456c6c14f7587ee3d2a7aec4ab094a189a749c6c124a533a61c893c4977319545bf4a9b886e0fe228cc391056a4f1416e42918d9a09c601b846e835f40aca3d4131912a216207ac413086e1a741fc8245052102b607a8a9b02621d7c05691be81eb1f8c54d80ad026206bc5c4875f1d262c6c07a803104e201d46d687eb0b4617549ad85d115da54ec68c851714021efc3e1891d10e609ec5978a6515a5) (ReplayFast.packedGroup 6 0x420a0f7c08b031e1ddc34e84210722232c58d808d16a22dac9d281ef15da256c18b828b0d9507be51e86c11c4a2d02074c08d15f1022e046808b01d201e4437924a81d3022c1c1808d01d2514c5ba822903de0d86632820396fa2e245a88b6b17064acc63c86a101ad03f61ea83db26ea4e2c11080fd06c107be434838306820c2c124885881d30234045924d18322e3c2f680e9297e07bc5588b7d17062daca078b890dfe16e440f8a01140a39344bd89a9127e372c7ae86291682039c1018ad304db101435790f9259503a6046808b249a30645c786110c1e17b40f78b7d17062daca078b890dfe20242dc881f14022814726897b135224fc7ae86291b9602440738b4101d20f04618891a81d32ac434f86c115a644ac965408b811a022c3b680e900f22f6c4e940e984da023407482288823226419788b4836f0a3c0db43e78b7257da1afcb0b1b062b72074c0e9088a09b4a29808b011a2e3c3c482250bda4aec5588b7d16d62dd45a88b890b7214849a38a01140a25ec4c389a91f0e427c3138431177906de217889681d302340db87e904da2e3c11285ed03de294c5be8b6b165e2dd45a08b890b72402c4048985130e31e44d28823065e03a20f7c08d16a106de136808d045209b404585ed011a2d4495d8b7d16d62dd45a08b892866402c2dc8edd23d904de0c18d5e81170234045807901c604dc1f38b19165a2bac0db8ad114ca2c0c48e8cd51402218c8618b84826f023404580e3026e01e43f281ef08221a7c0db877b06bd10460db86af158104de045808d01c601e409b8b2d16320f9c5bd865515d606dc568815b14ca2c0c48f8cd517e6218ca43867487cf07cc5814137811604dc1f38b2a83df2c5c5958ae903de06dc56743e7811a038c58b8079036e2b3c0f78ae903e62c020f7c26305160c5c0ad82bf14e232d45bf836510c64de209bc08b011a01e407181ef026e1f940454289a212361209bcf7d0ef604dc35e8289036e0d7e9538af515b2312455f430190c62c1a144cb1315b6195437e81b7261a19d45f98a03268e2c744318cd515e504de0db828910c6335409b428985122b7c5908b0d158a539486c8b428513521c1448d4917e60c04501956886032fcc4d78a0313b637148b88d8505db098c56a428985122c2a09bcaf715ea19546708289102e148437e8d49081626d44d78d4521ee316c4b089db003a36c470d8afd0b6e16ec09b8e2485132c4c5608501125907be046808b01c601e45a68b0f03de2be40f9c2cb273107be5708b230ef6195437e81ef166a1af49538af883df34cc56381b78d7e06da045c26d172209b40458b75011a2d445c18b7d28a608a41c680d718f22dac9a38d74826f109c5f0408b811a022c5be8b8316d62bb45978b7504521a841c68b8316ea02345a885ed246e514c05680d793763a3413440ad935e404a045c77b011602345c785ed16fa2e0c5768b2f16a2035c35780ac81af1dec7498ad2815b1bf4859815b057e098c4d689b71306233c0d081711a6a14842aa84210d39022e046808b045202342f680ad0b46035a098d425169d035e5a08b7d17062dac5a88dcb1daa3522056c0ad112a335458240ad811602b409888530c1e1844180843d07ee004c2cf80d7244a1cbc41d40ad836e02342f680ad061104c6307861106be1dec04586d3030a1a7421e81f30da606f49cc8b0481171844307838d011645a4770408b871a216444a8131011629ba098cbcd0b260bb2045c08b071a216444a81e7105e0c2a056cb4116d62cbc0d48ad281170e34098838d10b21474056808b026e13142cb882f1d8506be5a78b35228e2d2a0b0c93f169104de9b981ae815b0e344158858811b02b404681370c0e21c4ad24137811a07bc3af80ad0fc604dc1f385d526b634640b08873051105863f583e7011a07bc3af85a302c21f8c3f3841108850f9e0f78161011a1d7c6d683e72a19104628f808c851309f43e041ef8fd605843f1808d03de21cc6818b0483df02b40f784170826058404687e70fc6104420d8765293e1db43b585990b421754aaf82890a7e51cca24949502fe0aea20dc4110fc61f9c0b0841b0b46110e28d8860883707bc20887e7297e1f8c0b0859b01721164ad04411815a07bc2098161011a110ca4f876d0ed616642d0841b26b6034c783955883df058404683e703de119443985410ed610442ea85d1249e3652208c08d0ed6166c771810f08211506046887310ad14fe20f8d9488cb11949ad81f70b4607bc0b0808d0fce1e243f1853f10c21cd43b28289032e514c5298b7d16d62bb458d8b89165e50cca9d958d0582047c4fd8939146a02247c9890e8a7f07bc23285a30fc61f9c28dc36516d62bb458d8b89165e54ec8fa8f968a33061c9b044e589ca1682232c1ef011a1f9c1ae83e702c21f8c05685990b365254232876b08220344087885b05760ad43d187ab05ba05fc0d69223121111960b0859b0fc607bc05c87e7297e218422cc36516d62e2459794331bd507be0b0808d1d7e1f8c04681611e460f9c0b087e70b32166c5ff80d31e1a110cb3784e900b63ae400694a103de43ea221c7e302c23c621f3c7e3011a0584148c76d2cda2c12144c551051104de35c813685132bb458d8b2f16ea41cc569417d831e33fa0b0c7eb0fc639d4046876d11361f8c58287e30a31052e5428ff51501))))) (q (q (q (ReplayFast.packedGroup 6 0x297c03a80e300f2035c08481b922ce16842cd8489045617aa0dcc72b01a2031c642895d06ba01b41fc88d900ba1fec1434109815a048452f8735011a08a407194bf290e0c2418280790d26419c15c82d11d5604240dc42d5811a02b44358229290e0a4439a82d486132d4c5a781310a3a2cd2148c0ad0242022c430839300ea023403c8cf11ae5048609080ad011a038c03c80d70116331c0f8c00f001a1392090c121015a023403c80d710a207c435e8d0083e3023405680e301ae0484437839510a221ac114807901164bb423383090b4616641488d1103e10c2611480ad10d6521c437808d01c652fc1848b53169e04c459a851b0a3b1ab47334309811a02b403c80d70452022c976846710d64bfc071812110de0e5442883091b320a4427284f100e212142ca90170bd51396005916709ca4c22148c72b011a038c2cd859909ca01c424280cb00ba0a443f2835d050d0a4604680e300f21afc1484287850e328a272c00b11b21262184c08d015a038c11494bf10d63efc28e80d70116521c090886f072a0d9427287e5061202e411480ad011a01e49c7813b29f606e2184cfbf290e0af41689427061206e429086368a3b515458c8b1d1cba2c3228dcfbf290e52fc51d8a9916922d4c5a68b23169e2cd478f86550e761ab45018c79257e38ac5198409023a385a090c0ad011a01e406b808b10b6218443587350ef20484005800f001a0bde35e802c84531f8405641cf9602205c84d8b02815b022c04680ad039e2dac1148ec70ede215c28e84931e26584c28d86f91706371c34e842108722d04a3384930df2072c1b28b1b011a2d44b3287e910622cbc7128aed2896256c145831701720bda28ec0ad039e022c046822901ae0d84582451b89263044b098f291b8e1a5a27ecfa72a863d4222dc1490321109e5a48b231f2e2b821b0cec70ede0e4c68941cf815a035c04581cf06c20e2c90493c3204d0d860e780ad01160d843ba87a51cd90d861b0838f01ae491a1b0c1cf011602b49e180d72159073e05680d70116073c1c592091e0213f48138bcd091a034c2ce41cf815a073c3ba80d7296a022c06b885b248e25e4069906500da581c4199496839f022c22d80ad01ae215c9238493175e581c41881e30de902b604680ad039e2dac5a88b890b720d8458d8b05191231bc5764361839e02b4046837b084e514c1b08b74839f02b4045808d039e08a458292030716216c44a876b01ae022c26094ba839f022c06b808d171e02b45b58b2f17122d442dc851b039e2c6c47c8a0112f636ac582839329761de4a2b839324be080a28dc86110b61d9444a41cf8116073c3b28f18894f002c3da429190c20e4c75e8bae839f02b444a808b10ae035c7858290815b023458281cf0452022c7f787e915da2d445c7838b16fa02b45b544438862110a232d0e119161e5c3ca84a71a99116e1c78860839f035c04581cf10d2385442d8cc72a81073e0458e3f17062c14213808d171e2df40468b5116362cbc5b58ab114a6022c06b81cf15da317c1808ad308ca52ec26387792682146c162845a8a371bf440b873d03a636d4aa98c1488b7098c290845b1732146c49d893d12f63dec5e88fe5012a24fa28dd17d0421119613186fd102e0e4c43087351b6a276c4f289c7115e305490a82e31481116e7c38c571ae1073e58d8b2f011a2d4406b808b0afa312456982c1165e0c5c5b5828b207a205c5588a53039e52ec1c988610e6a277c08f8d2d17ca0d9c48f8921139626a460a81d10aa60b9a0e7cb2f062e205c5b58ab114a6131c3bc844926822d043fe8d49135a393461b81cf1a95116639e8f948893061c9e044438bea427a213c08b01ae2c14901838b0ef2409c069895d0ca104860058120883706040b34347a88a2c0218ccb8306031abc56942918ef2409a125c6ad1681080e2058b4082fb2e945a441218e4a05cc007800d11ba27843fe801681af023406b80790116038c039877b255a215c1c883830fea3b6206bc08b011a035c0be945316ea08a4465838d0522080a06bc08b060202340be8229024205f40468b8f0116232c1c68b6b16fa092c57680ad97222dd45c1852128a602b406b424b868e092a056cc4d19e602b2180c76d176d04860468121011a022c039807715f24d44b36424b88b614f45e64211ac9a35345e88319075907ce18c8bd082fb022c5e140e9902e19546e1408b811a17b4307861101161c946098ab7001605cc006802b0a4200bc2ac817d00f2038c10f8e072606005c4f0881703e6461c4708e1322a6396c50288dd07f626a435e80e883e71f840bec08b1ce903a67ec846e8117022c0be80e9042241140f94211811a01e41258a290eee063c3fa869683e707cc04685ed0116232c0be8079049628a443780e915e62bd41088afc83e7022c0be808d00f2092c1808a2881d3022c0be808d00f20f041258a2910c621bc4e988cb161e2d3c5918b53158e03a40f98d9b15c10f0635f8a3c8497023403c87770c22183c12582471a12381c37c86bd1ad505f6046808b119608a4046808b02fa0f045c788cb0bda30645b58b5117062e242dc8a8b14ee2c6a1e0c8691e4d05f6046808b119605f411441efa19611220bec08b0eee184430781ef160a05f40c787bb0d2d07be0458d931706022c4658b1b165e2dac58281ef15a6098c3f48aed062e) (ReplayFast.packedGroup 6 0x491a3dac6c518c51106007800d0016110416787b488831f8c006800f001627cc5d28cdb156e30a4772802f175e1adc2204bafa7620034007800b13e6358403c8a9f0bfa2ebc2d7921c975f1fc4290809714ee0034007800b005e00ac659842b11ba29fc453817294ff15cc53f4ba5956e30a47728cdb058229dc007800d0016022c10f886b232a2a7c4c790c11fa9129e007800d094d2e861679246950f46349234a77a9761f8c006800f001629da53fc6c3223529f62878e0a94ef15744f94a6f80ae078c99e4a6d820a17a2533cb550b722e32380c7012189297e408925b108528ce993869a94634a0c03a8f6b0257191c32780ff0255282e23d874b0dc127d6443857307f927a60458afb164a2d745ad875f23d1278654e808b1571277e2fb85ef13a72c240458afa93631f6470e4979a57230fa499cdb9172e3fca496d1032705246e5448a2b15ea2b6457c855d1472025c57991d901c62bea484c31509f507ce18d81f291f7063434b48e1971a17cc5b048d9a5f21bc246bcf5f171917d65a4817d0bea14d2465c521169122a62fb8ccb185e427a44dc5fd213d20ceaeb808b0f5520c67b08b06905f3d045c648298bfa21323ffcb610e062d6a3ddc40b16851ee628992bc8f57148475a47a58a4e2bea3d1cb310b5e2c8a3c0c4351a291cbe18e88248e4b235c05b46cd83062922365ca1d2b0246aa349d115252a0c3231bc70f1c75049604b81248c2b056c357870d2205184635e8b7902b632a2307c91d12f62d545f2828b163e00145b187e1171a16bc23143d1884a10a45cd419998421e5c68b820103320f42303c3ef16c22db42d28b528beb3eec7de45eb8a4617562d288a68ba732c44dc85b78552225c19588b48b2f0cb469444998376126212bc3ad075e095caa64593838e071413c816c8af7185404586188a872e0c5ba826916f9013e045804e8a834e2c499805c8a7f26bc96581551b2231e432a8d411aee586c14c8335129222e492e85c48a7b138c277864e8a3f0a4c09d451d850208f4120830a89cb148c5b1436180f20c163fd8b0885d30b4458441f1a1a214e20f2cf4319de57e20dcc2c1065a16bc8d9412181162c22084c20316a1023632a86fd28463692045c2e90242022c303886d011a01e453f81e501c64dac0dc810903e10ba6090808b0c0e21b4046807914fe07949b580e314be07c20dcc08b011a0484071860700f24dac8b7886d03ca44a418282e910ae1cd40c485a10b3611dc2d181b91e3d0ba6046812101c6022c303886d10ae0ba403c81890e6a4dac58b8b190dfe2c2c2d08477040e1f9419681ce860b04840b2c7e1160d04860458607024205943ba917b208e0c1442b416582ca022c303812110ae216c3bb94bb07262c120b2c08b10ce0d8458d8b89011a21d44388b510242181c58293d502ca1cd4a298b75165e0c744068b831562294c5c886530e1a4c8ca46882117e626fc5008ca90d0a4a2cb3c43618242232c71843098e4229f43e0430590e2578a114c00f28350596763839106c10486090808b0c0e08a40b28b8284532df411481210f120c245c486ff1012023453f8b750e6e131c5a88a530116181c2be9453160a591c16a8b2f16360c1496f828f1402280c72689bd1396139479e430994fe022c303922082432df40458867171220244388b830dfe21d4597830916ea1cdc582812115a61aa4131951726623ac44ed8b1b062a271c87d851b83965462090cb0514a602345a88b7d0452022c4388b8310ce2e241848b7528a60c1439b88090dfe131c2be81211402280c72689bd13963cf4a8c814109c90486045886717122df44388b830dfe21d4597822900ea048496a8e1325be2bb42d18b1b0592534483f908889cb1a848da8ab309833e0c8b543058e6e196c29088090dfe24544e48a0106090c265be808b10ce2e244388b830dfe023443a8b2f04522d44303877910c20d94582838b16360c7496f8a01140e393445784c108920c22260cad304c6558a136c6ff1ae209b4798434f89e636ca114c121297608a40848b048453022c43388710242181c11487812cf508a60458875165e219c5c48b7d10e22e0c37f808d04522c6c96f8a031c56280448e831d16a20484a5d8607160a4f5439a834f1ca22b4a1a7c393274a1a0c57643099a922d020f8c08b0c0e07c2182c8090116181ca3742d58716216a15cc00f001600344f042878a061e52114c121204e022c30384c083cb1dec42b41cfaa222b6a090c08b0c0e2c14b36824d03c904263088e7881af1db492440ad9c5a2c4a045c08d015a038c06b808b00f20424763876f10ae21bc1148189039e44a409086bd0d2e0a1c2cd4291995a2c3a143ce8b1fee371c37941cf86c2124c789955b1461048604680ad011601e4084876f10ae038c76391fb024210f43fa869482430234071807914fe21bc1a74109815a023407182290242297c045810910b60e4c3f28af915fa2c1c6709163027504261488851021208a4056886b0242023403c808b25da4bfc1439603039d0a1e03a82871f5e459a143c4370ff649a20e7c0ad10d6023411494870242297c07187e5297e2c1c543897b28b620a20dcca031396073a084c29110a202b4435812114be01d4114808d01c601e406b808b25da0b5408485a30b363bc40dc822b87ee10f2084c08d0452022c97680ad0242)) (q (ReplayFast.packedGroup 6 0x194c4d78cb11bb619dc52e82a5095a10143eb87dd0fa2174a686c10b057533c67cd881e99c71a843a096490f29100e6b1840317a1336e4228cef1b8920a648a8a0f105132f64fd8c47109a2c22656c6f309d21bda25bc6f30df212dc24b4ca3865a356a643c3872399320e13186af034127e63298405081a00844de852310221fbc753873f13f22454421813f141a28444a389c71c56161c87084d1113e240c4b384810dfa3b3460a8d3703f1066635093490e2206625ddcbbb16911f563ea87d90a462d5c5ae8b6111aa2cda63ecb3f1686188459d4c6d9cf62cfa634c227141d0e76188830b021e0e72632c73f245125a631380bd099225a2631c523114d30fe5718b25114e2d5a17bc50105ed30c65d88a0e98530c34a7c80fb00b9027604e806c98334b8c94c4c138a4615a48ec8535080e02548ef4c0b83d60c425ffc5a91f363b2a5fec8891ff52f8632e8fda97b70e141c1800c87730ee48f04bd7886e104c2354bc9a8622e225e3c7eb2b7d1ba625b92f90dd12f0e40f8b8c978317cc5a44bbda0aa2d425ddc1310c4d2ebe1bc830a97431dc43b9800c873f0de400641ab97420e7c1ea827303561a5c0b38782873f042c1cf8d0897430f741eb81ab24c61a5a038c739170501be35d827f038101b6036807100de0032374c6e90d292ade3ae871f0f8612c43784aab8b5e36aa54fc71f0a261efa543d37506f20f6253dc1870d7632fa53bcb5515ae2bc45dd82c32a4929565a885af16bd1da63b48767001927ce326864b0a2a15e24f6c4391ea5264e2b1855d1669218e5c484fb1715092e34f8ccf13263434680824b07260ad464282cf10b23da4045886d10c611244d889ef13e616a42b089ec93e71abc56549ef8d5e2b224f6c5ef1b6e0d3a4d8c6af15a911265ae8aeb16d22e142b085ef023e16a4405907d1a79092e5c1824b0602061c2248d530019264e34f92a6931f21d4925498d841e0a0a4c5c523261d2566599808b16490f866b1904307c214e228cc391072614640064935928227ea46ec7f314a922764218239108d21ee006860b24f1217e29185fd1f69212e2fe91809093221c40248038f1a0ed23e9cbe515e91c8e1c9800c89730a4c591815b0a42320cb38445f88be2d3a1e2c3c510b213bc42d44a7930e552222cc5270b11110642587cb10910d3e3868eca85ef047c2b5862e857317043848db8841b1f6c146889f1ee623143aa8686840b0dd415d41a9902a43720b9c119011100ae24687230bae0d4c6f640178b4a148c62a400f84fe1b1c759400da976002e0d4817327621fc40158cdb001a002c0078441002e2adc102908b13de484410682bb06ca2114403921c841b27bc15f801704c6285445782bb06ca470c90e4205a48e0b4425341a9950e3b920b9c02b0276003c006800b1de6022c54f8cdb001e003400587e10fc6461c0dc89f2805b0a2c9bf402b801e003455b800b00562ebc4f7402b805a00ac0b9888703522e84402402f8a4e00ba0d4c4410fca1f843f1887b0d7a1afca63402d805605cc2b78573005a08149d881a90d7e2a1ca634205805a200c55b8aab248d00b655b802d175e491a016c00f001a002c9d8802d03530034007800b005605cc2b789f30a4215cc46e8441002e29dc6b08079153e00be40885fd1c3900ae220800d001e002c017802b0c3a15ec0d488dd041a0ae46b086bd0972081466d8f39248d0ae610681a911ba1874220800d001e002c017802b057212e41028cdb14c227ba15cc20d057208145eb8cda840b08340458a9f001a003c00581a911ba15c44f985a50bde149c55b8204857306a446e86530d3e0ae433e820d011618742208fd5001e00340058a9f002e00bc0158a7b1016217c7338def257d0ae6106808b153e06a446e861d0af60034005800f0882005c017802b0e6a39548c38a7b1016215c4378cdb057212e434f86c910be422c3298ecb257e280c1fd8e2b069e11b215cc20d0116003c006800b0c3a29ec54f85ef0a4e06a446e8ab70ae227cc102c8a7040908360d488dd001a002c0078441002e4ec417b8d610e7e002c006800f088206a446e82f71ac2005c35093b10fe217dc33e82b91086283c22c89bd04191166220800d001e002c29089f30fce21ea15cc00f001a002c403881113da26343f38078841b2acc3f885f7001a002c0078441002e262c49a8ab71086283c5068a111c9a38ac32989ef18523b947fc89b9269239f44c78c6d05760adc44b908b06ea0af445a815b19b6024c2e9420593de30a477241a9801a002c0078441002e29dc0d48d610d4e08149d885f70e7e4a3461f87d313610816006800b001e110400b81a91ac2140430e8a7701162a7c2f791b9130e26943138a7b243906a6006800b001e11140d480f7132506a6006800b001e110400b802f0d5a140430e857b14ee262c49a8ab7040a4ec40458e07153e0ae429385ef0dfa06a466d886f2746263c1068991134a27747c88fd70f2a1c0422c889c841b0034005800f0882005c72690b32a2a3b92102c033001a002c0078441002e1ab42808a77131624d42fb9211041a25647fe8409177a28445098e2b135208143ce90391f3d2ef66dd921c92b31fc42fb86ad0a0225644af8e47188e269c4ee884b207208147fc879d17a2343a106d1bd12b208325d8c97b23892ebe1678aaa974b16bc4d544418882) (q (ReplayFast.packedGroup 6 0x2e1a10bc5a90f960cb469e8cc114c5084e3648b871932184456b41f5838e1b3a0e7c7e300f1071e3f18004838741e433d41ad9a52164a0d5c7690d3105b6a51816d00b6359a0c2cad9025f0b0457a401393be2bf2002c0790d7e1f8404587e50026001416b888504fe394c07b89f51a7e45342cd85991d76341c1ed810f001903de00386450ae900163f280790d7e022c00287e11cea03dc01c812f05a2061c5e58d251a52085c0b6412f95b22c1c57c8ce115ea0b0404b8f610d9503de3f087e50932004c03c86bf0116001473a80f70ae6220c28a88050ff63a7c09787350ed23a8c3048b07141a191c63c85a32bf104be34b81b10f8d03deb0090c3140227ec6238a8f0caa0ef4623897b0a421fc448a835f219648642fb930480271f9403c808b000a1f8473a80130ff60d84a438b07025e338407b83d3012e406c16086ca825f2c8c5aa8b0f1f5a0f241b48cda81ef2b748268af115b603463f8934e815b1fec5804013815a00443f280790116001400980d105ae1afc44389f500721fec0c281c881a31f9403c808b000a1f8473a93b701a1004e00988870fca01e404580050fc239d43fd80d1825e2c1c07b93a6802709cc16b80ad00f21afc04587e11cea20143fd80d10aea04bc18a81ab25da4bfc009800d0872059c0d9846e8027004c03a841e8357084c30c8113021a0f5a068c6bf0026022c4fa80d10426463c3d940d184f24bcc4fa80130d7e073c2cd81bb01a220020c2d357035502b61dd87e1160e022c00280ad002a01e40e192c5030a07d412183031cea0eec35f869516120fcc233843f0fc21caca4387e5035a071c1e98887024e073c89a83da87a73a7caf08cdb15e5071e3f287e1290e1cac03c86bf015a10fc0458243002a0eec0e192c51cea001434a84371612061418181f5035a00e482681c70392094c0e795e120362ea416091f52385073e13c9630838f413467086bf1cea05349ab81c72036221c0d541c797520cb41608df6835b022c74f80050fc239d416b81ad03620d74af0822325e6167405c8af319b653ec82641c3811601e4056824307763a7c00287e519c21f84a4386bf1cea1cd41e9877d030a10d421b80391612071c0e182bd05ae05347518a0f141a247463c9671160e52cc5d481ce87a701e435f843f01160014181878300ea4c221ddc0790d7e022c1dd8ccf00ea01cc3c142438fc2022c0568079290e1f9435f80051cea3df41218421086e4cac4ce87310ff603de6708e9f01ee04ba121c69b0d2a061c39a8ce11d3e04bc58080f717722d4c58e853315dd03dea438655187a03dc191931115c903de5898adb2bba515495140ad80f21f84a4387e50d7e022c0028e7500da106c0c086970f06090c625848901ee25740978315015a0b5c1e98ebb22cd02b66708af515f25804a8880ac81ef01e435f806d03021a5c39a841b0116001407b89f512ba0d84af08e9f108a283463c8616891301e435f806d0836022c0c0869718961cd43f094870fca001473a85ed091203dc4fa895d2bc23a7c65e86179e222c1a244c0790d7e106c04581810c2e1a5a21fc08b091210fa097cb091d3e04bc79f8a0d18f2363224cc08b06c110fe21f8d23093110fe27487832cde01cc21f4e759cea022c3f0941e9ceb1f8473a4ed987162bea0a3c14710b50a2635982630dfa0a248594e759e9239d45bf4ed587160b5442c84ef2c9e4d4a499c6b3081624ca762c2bf17560cb430a8a0092671c344994ebf87de3af69718d3c9d6b2ccc84e8f889d63014c5654a5b94b62c3a740cb531d022d0a755d3f116613a4e085934c97d3412c2d88be911a13a3674682c320213a3656e82c515793a06577805315a939e65b689d116a539d640a8b609cdf2c8c4e88b269cdb2e145988b6d05ee2d0a71dce3b16cd39965918add1f562c9271dcb4d16b647145744e3196b22d949e38ae687cf2cc47428b2307ce2c9a6ccc47b26e10f16514876f1cae044c2bd83c51eaa13ac6cc4e2d8516245a4c4c42b1312350a712cac90bfa2b5a092c40b024938762f08c0097832f045a345e596b2148c5a5419580b6015c2f281949c37149c5b14e179ce62c5c4a44e0d95b22afc57c805315ed382e13e8d669bf32b3c5658ac50caa169496444b995ba2b0c585828b0971289603a80730f0d035e8b08a2501ae1c8a6f7cac105162af26f6cb2506d22c42047c08f00d928965128d4b1c9137ae42c811310ad375e006857b0eda30126e2cac300a62c826dacb1f05162bc2312cad9157e2bf457b862515f12c5e9c38b1710322d6a272c4e516a936c64a195489b5b093411f87c09b4f21bc0424d1da7a22bb456d8d1d1b5a2b8a68ed3d11b4e0dac54286af0dfa36d440789db138e305484d847b1732240468e815902a2075a6d6c83d0fc600126d3c7f11e35366e2698fff03ad347632a86fd1b6a34744ee4d9581ae35826c9c703159d30a626190ed185136466a988589ac3340c9138d608b6f316452e85b6946728cc34a48ad915a0bda4e6c945139935d64fb8b049ae70d446b5c88110753586305800c87330e642fb808b15e1357e089857a9ab7356c2f78b5c9ab7022ca144d4b8c16352a6a9c4ef0af5352e306800c9a5300547d04d218d463dc268bcde322d9026e04d80b69a271d843b1800c9a234bdc7784d0f94ba3164154832b225d174e15f815b0d4a) (ReplayFast.packedGroup 6 0x1f8c071421f8d76061c34c4101843e1f9493381010fc63c2429087fb197b3c240298d9282033cbc7838101055b1d9c4f641019e0e3c8479786b91036040421b8695055a1cd43b2882f0fe2087c3f28f231e163c340598dbb02862834509838918f226a415a82cf13e232f42b0811f1e1218b42b884f317ad3c8e01b8a7e843f206c2a841019e5e3c1c35c8f23043e1da4080800c843f3c8401b881b1e4a499c79585511e5e29fc0a1821f1e153cae79786b91b2e0e240b74f2590361f942a84f2388423c1c40d8f230aa23c2c3f292670fc63c92794c5270b5253842aa4f25843e050c73a85611e5e206c78480e30a4216e490287ff12ee25ec4c18a01113634f4417808513e13c8e79080371e5e1bec40d85151e46154467c857311061f8c0069123021a4f9c20e4f239e5e3c8401b881b0aa214542b988830fc6448c60e86469e43206c9c782d10aa13c7e1b28d589e330b340c3803927c93bc640d821f0aa131163e08f150f0d087e40d821f1de20a4c30e8c4501163c643ff4f1d8e062dc2622c81b105e087c149861d19bd087e40d8c45043e20ba622c81b06460a2c16f8c4510621fec1584c459036022c3ff8c4514023cbc58b8527122a39cc3b280231061087e30e8f0d0fe23c742dc821e9e3b3cbc36283230df613ec99c873513e2221493f4f199e1616a49338323051646cc10fc7e31e11062635b886b19aa1d940c48c7b0f7e0e4c270821e9e23022c3f280e3000a02cc0a14f0d8bee3c2e3818b669e131c0c5a64f078e062cf2779c37d06fe0032778cef31de2364a779cad51de30b0c09d85509dcf22249c583d707aa04a413e805c90bb352c42e4ee58d72142c3df408590e61d940424ee3858e3342770c27b097935be3138629095235ba33dc8b50c6e057433d4edd91ee1d4c8e54ead8ea6310a751c8730ebe216442b86f109ce2f6a746c75d1ca732fc1848dc69ac31aec13f927f0f86222411946cd90ea1b346b04e278ca626bc63c894919520a644104dfd865a476a3c0c51511121e043b48d009bef28a41c083c490930b3c4244d5f89ce357a6f0c6b31b65374e0ac8bd2993f180464f4507a53e141a6c6c0971d7d361630885329ab716a469fc34f05ef378c17b4d29823e17bc6fe91b88a0f158c215895b130a30b428349f98be6169429186a1187a283c4bd89f90a69329e4bb8536951717bc2d78a8b069d32969808ba898d31b1c73f4c059a522c3a58bcd5b162d2c3e58e843501162f7226dc4db161d2c462808d870f3e4b6c587c22d11312c368ac867296171ab43888159203d2bce05e8588958309fc28a86c7001e1f2438e872918c2329c5fe812909de401c1ec824f00190fae0a18b1a86bf1d1c1b5884482870fac57987e10fc604ec58e8b0f06be022c4368b1117ba16bc52d81430336352c42d8c0507261dac981414396162c7458c8ec522a62b0458682d10ae6050a52dc86d059e35841c09249049a0aca1afc7e328aa2c3c3f08b1d02760fac5798c690b5e2c4403c87fb1a7e329458582cf110e296c2b9835e9a7f2bcc3f18b0f0fc22c742d78b1100f21fec2d183eb0d6e220c09d87e3006e296c53f85730a2a266c21c86470f0204349814c69963e1f8ca2a8b0f0fc22c7409d87e507d62bcc932897b140245946348b0b059e006407b8a5a994b1f8458e8e8502762c647138ec5162a1fec5604c699d0a4bbc40f43eb9a7e206c58d87e302762c3caee8c691a7e2c6c3f1813b15e6329404583eb1acf21bc589cf39070221646f08d5287d72c4c58885ef161e206c1f54ca59a7e2c6c5898af3163e3a1466583650fc62c3c09d900f194a2c2a6adc08b298934fe58e8d298fc22c6a692c8671a4718449508d119a96216a201cba70cea19cc0aa8402926f22c449b8e388187030c04748d596762ddc5a588d516c9341e4bb89fb0a6e209c5a94ce38ca62622392c7250a6d336e5b68501170905ee403817a86c300741b04257858a095a0ccc049033108363e8820c89733a3425c41e59d0a0792103c6d5040d32f641e91a697d302545f44817902e2e72651d44724a932663108dd29153156445449898fe62622632c65319c500ae045802a9097196c4254c4b82223c92301c7f30c0530f63f78c6483eb07d40274c358582328a505c65b141500a63f880288e5f2034397489b8fe2226a221c55908852f2e3b78d0082df033c0b7411b8ace046a56dc6a126912a5e3ae8f0281b71fc491440c98ede1bc2036c0c900d9030e061806c819f033c03640d581aa01b2008c01101b5036600880d8951f2b242d78ac694cf1e8c59249df90ea4a846b0499d96c217bc5b6487b9efa2a2a400d03f16491f2e2f7850122da18b42d486168f67202c57d402f8ac600ba3c1cae3089a2c423bed0a116451cc63078a00801721bc793885710b61dd41c2800a8c333ab46c2461796da047c598444988922cb2308d2a1072621ea2c9c86d0a660e3c1c6887a8a6721b442d88590eee352a261d3f3169512265338b6e88df2c7c5aa8ad715e20b0c04b8a1c88cf28f420f443fa5e63442065c0cb00d910d661a8e851639107e00687711a01106e26183d707aa03fc10d805c87a718746ad43bd8bfa405471743bb952e0e2c436885b10b21834305916886c316242c380e107c62f121afc6bd100902be05782a0860741441968f0884e7044c68442438fe2)))) (q (q (ReplayFast.packedGroup 6 0xe4c0068d4b10da36141c081630ade15cc2ab861d098e39d40a1883d1066022c7398663290e0d344ad8985137606a4a8e93f9035e2dcc6a18b3e835f06bc96f8a0113f639344bd8c8b20ba4aac339840b166e2cec59e85af0e6e3ec21a6c14318f20d343f98fd11c2d0d365bb84a716e506a6045895b13764fe4a8e831d03522cec5a584c3128506a618e883d03522cfc51b8a95167a1a849918ba30e6e4a24462842f03aa227a0d4c7f31ce610ac95286a308be4aac6228a5b25cd029e2b785730aae022c05387e115fe06a46268af715f22bec583840b155506a63f0883d1066022c4c295490bda33ac5808af70d462bec57c834d160d029e57f808b0ae615bc41e883302c6050c581940b0aae4ba43298af915ee2bec205842b103206a44ad89bb089e114c95280a70f1648ba0d4c653135e25247208ce10fd22c1a0b1c16301ee0e2c0b2416381ee0e3c1c6800d10da352c42b876b0e6a164c73a838b06f6051c41e856f106615cc0458163035226ec63c8b03094e271c58086ff1e7a2c0c57d857f1c25129e40d8b710986384a0d4c0f7071e0e34006886d1a96215c3b5838b03522c0a0d7cb4b169a2cd435381ae8353051c07b8593071606a45808eeb15fd06a62b980f707162bda0b1ce750aae2be40b18b3d167e2cdc37f95490b5e37520b1c55703524fe40b1832d0fca547a0b1c163035336c44e0416395f239d458181631036130c2d786a71bbe2d6a0b1c823094e280207bc56f0ae6155c436853301ee051c42c8dd710b6593c6a5860b049a4d4c3f2885b0bda3f5441e88332a9226146268af90116058c31e84b924c9058e40d808b16e62b9c5b88b4b098649944bb897b13062804aa492d521c62ca207bc5331cea20f42b788330ae6155c045814301ee466440d87e5059606a459d8b4b0986058c4a141a99cea1fcc5f18b9d15d251745138a8515c206a456f4b9d8fe62f8c40d8e7505160c8c5ce8b3d166a196c37f85af012e24346834b9d8fe62f8c73a86ad0856296c5ce4be39cea2b8c59b828b0d5a2f8a5cecb4d173a2b820d4c1a913752f8e5ac8be316b5304e1618ad895072d6c5a68ae9159e0b0c86044b98b5e2bea1a6c5af09710a0e09383d707b60d34141463d95d2196c91942cb90da286207bc86d01ee0b2c50c8b728973102c3818dab18ae3cc2165c573167e022c5ae856f169e14cc5bd886d0cfa196c35182cb170a521c2d78e9885972efc42d8735253906a62d78c4d18f206a41478c13064a1c2c41340f78a6615cc2b7808b0fc212e407b8b7f16e22d6c59e8a5b169903de25c81430ae615bc2ab808b05962d6407b863d15cd250e78e840b2172209a07bcb4b0fc22ddc149828b218206e41618b2901ee2b3225cc86d18f506e65bb81b916950b2e3f9865b10da15bc2b985331cea250c25c82ca94b704042d78d3a8973065c0a1883d0ade20cc3f2813b14b600b425c42cb8fc2050c2b98039107a15bc419855710da022c1658a830d8a4b946884a838fc22b545638a8f190a360c5414c85990a2af2165c2bd05960b3c1688e65157a2b546f78ac903722b1a4a1c65b107a20cc2ab8fe30fe619f448b8943226655226ebc86d13ce344250cd3791a21051e43681471432352a6c9c1431a4204ea586ce4d161934863f8844c99f31afc6674cf5907a090caf24cc59be2036a551c76b0f0b1e1442d4507806626ec2834a31958a2c846528ade8203206c2a881010fc61574784410182023d2478449f18d8614542b987c9100a2324518410190361544080852d00f21ffc2d78e75154627c466280971d79331640d8f2b0aa132f61da82530f89311634482370d0930c695a882290630164289882f897e43f21ddc81b106204ec65e8f1d08561fcc73a8aa313e2206c1dd8f0b186220bc78681c71e421ffa618cf1d08561fcc73a8aa313e2206c04587ff0bde3c821ddc70315521c6465e82d11e5e1b142b18f1d08561fcc2228aa313e233d438b881b038e00e43ff87e3058234847848fe92182050c1dd882e9547206c2a887e3103615443f28f091036154408080790ffe148c2d78e751ce63cbc9338aa3105e30c47858c450286380414589fb05622432622c88513ce352c9d14c3190361544551882f24ce040479788850c3a3bc40a18da713ce0dec9d1876b1bae04447994aa3a4ce3c2440d8551020201e43ff85230b5e3d0478e8e731e5e1bec41e87ef19f23c2c6228d9315461a7c3618f070aca4502551cf1d0fde206c2a8810100f21ffc7848f411e5e221473a86fb18621cd43df84f30ace2a8c5d889a4986330c44214c45907a221473a86c505ae09fc622927f0f92045c39a84f3198933e6933881b0aa23cbc67c8f5193ea191267ccd9310361544784810100f21ffc2918f2f110a1bec01b80531e0e1b0c28a8cf90ae648e43df8f6b0f0d3d0640d855102023d044178f4900f217f43ff4f419e823d2640d87e30aa13d06797881b0aa217b444293a30286022c3ff8f090b5e148c7a08f0b24723c1c2b4840b0a6a25ec5008e0102753d0640d808b0bde1ffa622c27f24fe311412783da9e77222413f84bc9e7342c492b44bd8a2a12f277bc5b51ded3c760808f1c9e6749ec4184f2b8fca499a794c6710a75040640d810110613c964388e831a96215a777c7f11ddd32f63f18f090a4232f2791c5af19653c862af8f288d33) (ReplayFast.packedGroup 6 0x36e4b1285b50b662f4a208c1f50136029c34f80df0d7e0a2439c89588513029ca438b7b16fe2b3c5ad8b2b17021d143a382891b7258942da82f78b664cfa144cb7b1402280c72689871c5636cc14486731552292c7bb4289814e2e0459e844b088e3bba04dc1f5290e1afc06f869f01362dec5bf8b3d159e2d6c5958b67069e140431d409b83ea521c35f80df0d3e39d4208809b05122db45658b271d8a2b92144c28915aa2b2456282f715850a262d5861f0c3228c42d4828915c5187e59285a9166116ae2d58b3116422b7432a91b08b57098c2d5861996860a2457745ab9462169e30c8e1288232e1459f8b5d165a2da408f856b1d9616a450289a907a618a204dc1f501be1afc34f8e750e761cf404d8b6d16722c9c35f8acb16ae290c550869f0b4e16d42d985ab082235da2d5ca011c9a374c96545a7858a098c32a8b9f1a8210245008a071c9a22bc96591051ba5026e04d8ad515922b146ad8ac28137521c04d8a57156a2d845a18b310a0237844ee89e30672391c4d4892f191a39b430f81590b56169c7e9863e81370a4c36785a90b7e16f42dc8a9d147e2c9459b85011bc20b1408f80330ad627744ed89e51c9a234c63c88af143e233404d46cf8d9e2c945908d17069d1b3e13182c5115a2cdc51b834f1402280c5038e4d1c5622bc9658db3220a05647b145fba42e2de225cc5a91a2e384a0fac0df0dda270425c83970d3e39d4a438e730d9e07d40cb88d5074229dc39b921714962aa45ad80a717f23d1c2fd4a77874239cc4e08e7516f2291c5528b59014e2fe452dc5a90bf70d3c95f8e4f081217ea46ad487138212e41cb88d516f22d6459480a717f20bde76585a905ed235639b9217014e23545fc49c196761cdc59e48d59e8e2d6c69f8b2a8ddb0e5c5818b870e6a1fd406f8b3f09720e5c5c380a716d215ac0458b5d0b522dcc6948b2c81bf1bb458186bd072e037a3fac38110de2162376d4870d7a12e41cb86c90dda2e045b88acf0116029c5ad8bf9069e28047268ddb0a3e2ba2376c6bd09720e5c364869f0e6e2de4566808b014e2d645fc834f14023934ac8813a89732ddc5c2873716fd037e4ac80a701161cd473a87e30fca04ec3fa860710b2215c1c0838b0bda050c419828b01be1af47398fd505623e3a06fc7e50116029c22487e30c0e39d406f8b7f0dda2d3206fc7e3014e3efc09d814305161f9404584490c0e39d439b865511aa1afc5f584b913462eec06f91071bf125665c38b81242e2de435f86bd15ae1f8c3f2813b2166056c4db892314ed250e5cb8db890db5a045bb485589ce1be23e9cc1b09011e1677993d300191a9e3ae86f28c97101433b463d901e1ce484d460d8ac643a218fc31f0d25182e2f785f712b117ee2808a03140a38ac4d487950f3e08041168ed704ca40e4588890e8b2717ec46244e3987a372475343fd8b7231521c2c6c1199d0d1e0f38e610f850b2e6a58784849f2d748e28aea845317f427d41638c423b145664147971a2ccc5c38ec515ad03de3a19022814f1f941148147014e21b407b87650ef61de41658d4b07fa003207bc1470fc604ec7ea82b102c6352c42a87770eda092473a8e7302020e1407b8a01104103de73a883d106608a472689150516050c07b8b03068e2be20b1c83d0fc620cc1588fd5027608a40a38735014e21b442d824f02c60ff400687750a7a138c73a8e730202045c32385a31d3214cca6693a31a06050c67083231c1114ce1b28bab1402281c9878e4d115e0a2c9dd8143052e0e2c6548afe87fb01d47494163828e093c053886d0ed633ac0b1800d1cea39cc080810b07260e3c3258ce12bea168c70443959232373a114c1470452352c3bb877b1ce639d4124876d10aa17b4045883d0fc61f8409d8fd5056220cca438385104228044fd891512820a2c0a180f706262bec57c80b90b5e30e21c2c31506460c2c0a14229828e08a443680a707fa022c3f187e110b6489c68d824f001a142429e8647025200dc2f484bf08d908a60a380a710da0e141278229071e129c0064229828e0e1412780a710da0e5411487650ef21af4006880502160e4c15e864b0b461f84a43813b02861f8c3f281652bea39d44138533140108a61ca8e750276050c145883d0fc620cc3f087e5028e0e1412780a710da022c7ea82b11ce60404afa890d13f6209c2d18a670c96191c5d5810b0a12145411443958276050c3f187e5028e0e1412780a710da022c6c2936b072a3f540858bdd2bea192c2d181850a662804411453385162474a3b44a78a1204aa1c2c86d10b5051e3f2814683731c3496f414790da114c0458147094e0e143f187e102763f54158885910ae352c1c185330ca62d640dc8b288a670e0c0458bdd028620f4419890d12320c8c3e98af889732cdc59287ff1a662b22253c86d08a60e14670445390b2215c1c68d4a870b21b40d7c8572492352a0a3c14702863f440d7434da77e37ac924800c835f4dac436808b0fc6216442b8d4b268a335434f86b70d7a2be457b8afb1602429406f8c1e82c70e0c1c2800d1a9621b433140f790da0e2c16a860d0c164d4a053c7e5014e03dc436816307220e4c6a58cc70019058e053936b02c603dc2b9856f0aae338473a883d1066022c57c8af715f62c0465d80df081619545d241a98ca6102c62e8e2c814f1f8407b80a70722)) (q (ReplayFast.packedGroup 6 0xfce3f082eb0a120e4c05383c906160e2468443c9886a364c14442eb8ae60f2401b847508e60fcc17543c98ae6548c02c8573105d0e4e28a88830d8615cc01b8a7f08ea0fcc41882eb8fc610720fac0e3263504863f28af08137048405381f5015a026c58482eb059e1f8c44387e5100a15cc9db854e85d7048405380ad02ca2e04175813b014e2ccc96a832d14021f8c3074165815a0484053855e824307d40568121060a0e4c0908165097207d4175809b0e6a022c22f826d15ea2bec2d485a687871a2c5004393824212e40fa809b07862bf4136c51920f504860b281f501361cd41c98f2f02420f0c22f8b26824302b4175816507260f2439a8e75024209b45c087f5165509b640d87350fc620cc30f848917862d546aa8a0113f62814726897b128226a449f826d01c61f94237426d95721cd427a8f6f1c6616243c780e104d9187e40d808b0fea187c8aa860b10f62c8a090c0ad024205941c980ad0e6a13d42d48b0915ea369c3f281430fc62b646378af889eb2d8c5928da70fca050c3f18ae307de31bc5a343c98e6a2b5c1e48ac287270e4c27a808b02ca18fc9ee863a8c7f0e4c57e463b85d6059457e85a78ac2169a30cc07700e615ec34645a79602004c6db8e1287270e840b2881b015a0e4c04587e30fca038c4e7439382ca0e8405683931c363dbc7af87e30fca54e21c9c4b903ea026c39a8455254e34043fc83931aa221820b2c4b903ea0bac04d873502ca169c3fa87e116fe2cc409d87fb0d2a1a5c9538d0115aa312421b818d072605bc0a145fb8a324e922d3c0ad0abf1f845c644d9a13e54d44c242739caa09cc5df44b98b4e1f8458384d90b4e022c57d82eb097213642d387e115ee157c2fd85a92a7d17ee2d38afc8abf022c50289a915f62bf42af87ca8b4f1f840fa84b90fc61fec7df80ad1066136404582eb0c0e169c5b68b67169205f472d45a78c0e169c5958b211662182c6e58de31c25169e3038fbf1cea17ec2d38b4d1cba2dfa2d3c6070b4e2b1c5648ad51a2e4aca2d3c50104c61acc2d38b61133a45b44d189a7128e38ac2c386d71bc1169e37f85a68bf72cf454a8b35158a2cdc5a185ef256628045028e4d135238cc91a878f04d916ae37f8ec889b31f8c26c44f5815a2c2226cc0ad0fc24caa25cc7e303ea02b404d87350fc24cac22fc86f08ab21649a28856882313ac72a43c98fea2afa144c147027507d605682eb0bf63f5417580ad0bf61cd40fa845f0fea2bfa0fac1f505d61cdc05685fb014e2fe404584550e6a39d46d387e5079107d625c82eb0e6e1364743814305121d0c3a084110fc607d226cc0ad05d617ec39a87f5160112e63f2905688bf0a2417580ad0bf6029c5fc808b08aa39d45b88b590dfe047c2b085ef0a4e18a457f89a318f2251c39788250b122c5418a93c888ab2fe47a385a90e6e2d62225cd3d25aa3d1a1e4cae9165634f41608a05140e26a44578735065a047c9dd83b506ca1e4c43085ed0c550bae0568b870fca1cd43f0808b014e11243fa8b02815b02b481280ad160602b441e87e504860e5c17587fb2bc90bae85087e3079202b441e87e5209a090c5568a4f072e406c5818a39065a2c6407182eb23b6280448e8c3502b61fec56840ad8fca02b2208c28b012e0b045f28a1d196224e422540ad907a413439c87e116fe39d405684111d8a406a208c73908222d9c04d888708aa20141678b0088ab1ce42088b67107a413405682c3032e1f8c2b99426815b1ce41cb80ad159d112e3c687130e2a441499f44118e721f8430e87e5082226944d1897b18f21f8c5bf943b1c76038ca9044118e721f845bf861d0fc60f24a1d85670bee4724314878b1cb228046d042f788423bba175cb5d0e722d6a144cb2d16561cdc59441f588be2d2a06fc5a518d9026e3f0809b0116256406f8739013607d434c8b1883eb037c39c81f50d7e026c0458243089a04ea06fc1f50136022ca4380df0d7e1a7c5bd8b7f17021d1c3a287e30792038c0a18b3d159e2aa45258e750816454c2e085c3051228047268b0d161622d2144c89909f9026e0fa94870d7e037c34f809b05122dfc5678b7b16b62cf439a87e515d2056c1618a710286369c5c087470e8a24b419a833305ee24cc3f18b4c8513026c0fa86bf01be1a7c1448b61170a2d0cb0a873b0e7a029c66d82eb134a27740538b6d15aa2ad452b87010ad617bc81c909885d72b5472690b32a6d0a2604d83a103ea521c35f80df0d3e39d414480a705d6288c5408ad115922b14565865514b50bae32a809b0512029c06f82eb167e2cdc59c834f140239348598adf19122bda175c09b051207d4a438e750e6a369c0a1869f05d6112c2088ae319122bea225cda70286029c25c841115ca029c6448afc88230b0c9c242eb80661cd46d38143014e19f45ae8b690ad60bac20881d30472112c57595911c7230dc4d6444b99122c0a175c5a909ea17c423d84d908aa256c63c8947138e0bac4134411955a20f49388758851307d435f80df0d3e256439c8ad116ba0a245f9897d082216bc3f18b4e88232cfc3f183c90a462fc2144d5910fca2baa04dc1f50d7e037c34f809b014e0a24b0a841120362cca208c1f50136029c34f80df0d7e0a24a438411149e2ab459f8ad116ba2e1c3a8874f0896280472692cb1e6205441ff8b9a8897029c5c38aad149e) (q (ReplayFast.packedGroup 6 0xfec2a4406f8ada490200fc66118f21a9c03788b1101a0c8c41184af124e2cbc1b482090d9e007c8f880e50cd2228c46f828b252602fa037c78d0d4e2e0c63c86a701fa22c44068323104612bc3308209003e053439b86cf124e0a2c5b58ef9117a241c0ad8ad30cd201bc4a481551aee1604ad6406f960a52dc166818700dd03f6330815b0d4e12cc3a0881b05260b7c5698b0511120b3407e44b38d3e198400f87370d4e1b3c4938c79135e2034191828b09662d7c32c8ad30d8e1aec5a094b716ea05740aa8be10ca625246be925d27b6240c45c95ad0b6a35e232cc15b0cc112ce32c84b28e83222428687930d4e131c03a8661003e1b3c63c880d064622c441186fb095e08243d18b5f0b6a3e043a08b7d1a26056c3e2827f15a51e8e37d804f1e2604023c9c50d111231e445886fb0f7e1d8408040fd84fe3bcc1ed80fd024e3cec006803925c91986658828b064619823c7cd130de5160645188df0b0202fa330c6611cd51e3663c95928e6f31e439b86a711621c345c1478190ea3c9c3c0478b90ea1dbc1c1478190ea0e0c913877500191d0e4388d948e6f31e445881010e6e21c43af874281fb0f549f780fc8eb3294c5cd438390b2215c1c18d4a8e8706bc3538b048e831a9c52986cf124e38e48f881d301762f4a39bc08b0d4e31e440683231eda208a359c0a710d61aca353c7e30bcb1a9c1f38c79064617945b191db16a917963538c791036029c2f246b399d61d7c42c8365022638e42bd81cb09ce1bd2353c3e70d651a0e3f98b2887cf1f8c1f344c38526304c55f43e78d060f9c63c95930d4e221463c86832b26130c353c81b2b463802261c28b064632c426180790e6e31e4ac986a70d060c8c40d82df1162328c37d872f8eba1cba39bc68307ce130c03c8c790646206c16f88b10df6564c6518b4f0eba221435b872f9ca61bca341c68307ce32c463c82932b262d3c7a887018e020b0c563468387ce130c03c8c792b2632c4341888705160c8c35388050ae6155c6268293012e429c38a87fb0c8a2c0a38aca591f162b12353c6b70d7e267a341c3230516355a1f3c4c300f21a0c41e8cb118f23134191881b05160a4c16f83e71646564c59686b711061a9c6ab88048d4f15cc5178b2089871a0c63c881b0986299c70044c398f21a9c65884c3057a0b5c380c32305160a8c6138293012e4ff2261cc7909861c54443880d05160a4c16f95930f561c0400c86b70c8a20142ab87f112921954541875d1fd63a3437c8a9f25f11c0641e8c79101a0c8c5a787ab149e090c2d78701104d1c566588b4706460a2c8538afb0ff62b22353c81b0bcb181c70044c3907a31e4406832310361a9c5238b4b16b2130c2f2882727f61c0638187170e321b3c4938cb1101a0c8c1458e7d1372195c33493db2b5a416c81746a7901a0a2c3f786530f562522341c92718f220341458ed106d2459437d8e3923e2072c38a81010d061a9c3f18b4b00f21fbc3298701168d1a0e65883230d051c5663c828b1962203419187e317562f945a746cf95621b3c83847018b022522376c6bb24fd1b3ea988cb10b5e2a74558809706460a2c151852d00f20b0c54086cb8ff62a22255c4ad0956209a2f4c05b00ae17a20b4c169055d1ace3f1808b0932051a355c1870d1b3bcc68f468b81a62fea32cc6bb009d13e627c85f10c4d18fe0aa86768c770c84ad6461f8cb20a3c4864215a636235c4118b8c802b005410a41dd8ec61bcc0ee93f6815b02b48028b008c1f57546778f428a9f05d43aa836b255113d638b89432bd912e63868db913f6311c421889d0e8a2e644b284b9093e101424044b9974e2e7a0b0c6070f56283463c8a0f12f614dc0b08b53069e2d1a21ad31b01c610d21feccef25310fce74f80b28793337c0a142ed85da0d3a0a3cad70fca2bc40ad814716de0f2459982bf0fc22e3419687e316aa12240fa80af0fba3ad21e4cad70fca2bc40ad814716de0b0c3f087e3171a2d5441983fd1b6a4284584434795162d8a176cbf714010bae1a386f285131a640a141f583ea3a120a3c7e3028d084e3558cab20dd051e0a387e50a9d058e0938a86828f0a245bc816310f2221c44181470275058e090828916f2058c36182130fc2051e56b8b33057e2e1c5c681470e1a0cb43eb8a1684270a4c0b186c3170e0a243f08b8d04262c243868bf30fc60b3c501807916aa4c6c5b185af104e0c8c668814282c715cc0b1884916110a2611485730d7a1f845c68121161221240a38e850d324c6a114c6bd0ae60e4c28a86df006e1e0421b84752aae562a10ac6f30dee13a424b4163842a0bac28784f30726029c3f0816307921a6498d828907e61fc43f0813b0fc60bb45c28b2d169e2d7419685af04510bb63f0931b02761f8c17689ef13623da41968ec5151e08a2176d31b097213d42d382ed1661169e3868eaf1cce0cb43d144f596c22c94564870d23f112e698d879d13b2311c42185fd1c4a2d847628b2487e71cd405688d90d290b66662879c82c71f8409d87e300f2383c98d8097028e3aac0b18b8514ae2ad456a886d16ee26c4131879d0ba6276a0b1c32d02c62b445ae815b23b6330461a42158df60bac284850f0ae6201415e8393014e1f8c3f287e102760b64399821504420fcc03c8e0f2636025c237814319ca0a2c365446f861610761c483870019) (ReplayFast.packedGroup 6 0x24ac75686850d0e19dc212813502ba4f6c6b1825505f501fe600871d0fc2144403e8b7500fe2b4c363924480fb1d7403e407f8fc2060403f8b8a83031c74751407f80fe1f9c1a08315030106b62eb835283031f8458d88130fde0a2c7e78b5080fb21fc03e407f90fe1f8469586530caa2dd45be807d8d721c7493f830480c31f845af405f807e04841e086bf0fc204ec3f287e30ff6017c74f8061083e06b439a86950d2e108421b818100fe028c104807c82db4be4535407f80be018435f803f0fc204ec3f287e30ff605b40d687350d2a016402b873300fd06b64fa8e9f086a04841a389f51d3e10d40908f6f033f210c507897b0c0e1eacb33407f8d7e1a5c21087e30fc200fc3fd8e9f02760484379807f1b8d05b6030805f05ae1afc3ae91ad110a3fac13f845d0f8d018602f87e50d7e01843ae88851fd609fc3228bed09be1f1a030c6bf00be0b5c0308887100a155c01c803f0ff61f843f184350fca0f040d6816d033d06b65838af90f562c0c57d85af0101067e0d6818124a2067c3b8800d024e10fc13c83dd26ae07220cfc6952bc608ac53540618ff61f8c09d87e1007e048435f819f0e6a1a5403085ed285e21047b794290e1a038c0a194fb017231ac522843c80c31afc01f81210ff6067c39a869508421f8c7df8e9f09761f843f187fb00be04ec626806104e6050a030c69900c23b4a0cfc7e10fc63a7c21a813b033e0d1e07181431aba2834139c6a7160d067e7df84351ede181c4218a0f142625ec4d48061177502de4b68480810719140a240819a5e2c1a030c6070faa27442fa405f8d7e01843fd803f0fc21f943f18feb00be04ea030c7e1007e1f8c3fd813b0242108474f806100ff1a6403ecb0715f22bec04b855d0bfa3c8a02fce9f086a048458180610d32017c500897b12362c1a030ce9f2bc239dc583803b15f22bd45158e1880bf2c1c1838bab14cd00fe35f876f007e33e4583876f19f2022c57d80a70d7e1dbc22f8cf9007e022c02f87a500262bd457e85a9023e158431489a318f2251c2c384771d961bec064405f8f662c1a01fc695082209ca01ec5c11f09006e01d801b17a500ee55883ab0076073c54e403b868e2ad4558807f010600ec550819f0b5218ac4d2897b0fc62a648e2813a80770d1c55a805f007a018401d803f07563f7455880a7157217f403e856f0ae62a6454a85af13fd01f655880a7157202dc558807d15021a7c3628080816f2ac40538ab9068e2ad402f803d00c200ec01f83ab1fba01f45408a8905a22014441845081032ab402f803d00c200ec01f83ab1fba020404180b688a3188455643ab80fa2a043658ab0861321ac174c76508a90b662868f170c8d0b2e4388f251d061dac16541e79e762b043938c00834701b402e419f8bde17dc4f0414b901e211a03ecab1033e01f409d40b78e7e0b6203ec07d155a017c01e8061007600fc05b8fdd0d520204041815b0e1a32a4884879e80fb02dc03e807f02962a4409d87e3153201e454e85230b5e014c54a82c3012e1c942ab91ad059e2a220a5c14b0fca2a120a5c05f007a018401d803f016e3f740cb8293057e0cb4824893b06721a940a540b7956202dc0cfc7e1156902de0d18a85016e2a840cf8e75007a018401f805f00764cfc38181e720e102de01e8061007e017c01d819f267e1c0c16181970102020c05b8aad01361e6c4ee8e4d2165079e2ac85b9216a3f7a05bc07d00fe08a43f18a951532025c2b480b711a2313436791d9151a038c54e419f833e068e3f28ab0833f0d1c55a80810106067c556870d0d5e1e7c1a38ab5150a067c556815b0d5e1c34174808100fa277419c910f1fea068c54882bd02e22a240b38ef30565067e1848a85068e2ad41748197197e079c0b881490322067c2288a91065a0eaa228c347156a0ba465f8171033e23d43678a8d21422ac21d5c8ab127a0afc82443098eba2a141a38ab505d211441d58309033d0eae18a808100fe23d445586cf127a2a343968bd906ca0cfc54882bf07551146174875d150a0d1c55a845102e2067c47a86cf151a0c4460886f31a320334374419f82b6020403e82c3033d11461748cbe868f1f84558430982e232fa182c75d0e3a1bcc37887c10f7e0c2411e84dd09620a040068c0100ba20ec07d8bfb1d190ba6558869f010201f4041813b0d6e1af43f087e302b62ab454a8ab515321c342058ff3136a26dc4d78961119e276c22881a30f32108467b4265a19e099210aceef16c10826aca808e838b049c3218d1328c905b630486050019051e5c58121838a051c3f1816d13ea2ccc3f08b8d02420cb45aa849916c61cc48ed41c5828e0c143f1807909ca2d8c5bc8653168a1a8ca0a8b55028e156c21587f3042a1f8436287e5171a00e457885af0412447c7348977029a30947ad81c4842b2de45a287e316aa01e45b18b870abe16bc3868d3a84130ba40a3416d8fc605b2100c201118105b60a3830516aa2dbc2b3816d170e1f841048b8c82db05b45b781470fc2001c3f18b5509321224272821482db1f8c0b642159d6a04ea104cb5500f20d1a0b6c7e1171a0824090414585ae221413f86c50f6a1f940e4814502d908262ba8b6f103615c45aa81f5091220cc6378eb508c62c7c4bb897b01c625045008b631ede162410a8b0901720c5466b401f8e6e1a9c00f8b8a81fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14840278607014e04845b0862116ba15743f28ae3012e1fbc32981f50b8228fc222840b0d4648bc322911f19721c64592897b05821712400c80116b1013e02788a38fc62d1a416c2d115f520063fd8afa809f013c09d42279bce050a027c55d052614b43f08b611002013c18a83230286089c500882d014e27d40fa864514ea2d72416c2d7105a21bc1bd93e307ad20b616b8b610a5a04840fa8db90f1a1bec3868b5d0d8a09fc442927f07aa0de4689404f8fc22d8440082d715f620b43f0931b009e029c6d3913d1aa2354a400c097164a0b0419688a31402459409080a716ae34f43eb8800914725ec48e85370fba0a8a44cc7ef16b1224608f8de490f7050c4f38aa310ad066e1c5885909de066c8ca811124f5212e16a8ceb109521e642c8d5f0de121765308afa90974a8442b839b10b520c603b80730af508ee09f8141047520be477845e904b30046b547f98856212a3fbc72710751fd60e981d10dd11dd6025895087370e6c3ba8722873756cc1cd47d583fe0f8c62847cb8af60034a8d885a8f6b3d3424e84c90eb11ece3fd8b068e470e4439147a587d21cc226bc65b101e1cfc3f784d71086283c50689bd138e1a142688f3c8f471cd43798071813601c23c9d2731d8503c607884688f1b040440f407180e22df23a0cd7717111c2e3f782b7056a05c43a047098e161c24208476196d657642f7808b16bd02de02580b68eb7194c5a5474186ca1d023acc45d08211d06abd92f484034dd41ea403b8076080239bc03b0eb1164e01d85928e6300ec5cd467b807619ea38dc03b1add141e01d850681ef00ec07b46e980763662201c03b0805136e01d84da86df00ec1b7436180760d82181c03b06051b6e01d8d9a833300ec0cc41f3807607ca31bc03b0c6d16de01d85b68ba700ec2e943d180760f42367c03b1a1d1b2e01d8a5e841b00ec10646a780761d6a345c03b225d07c601d81f08b2f00ec2cb42578076095a29fc03b0a7d13f601d84fc8cd300ec5e24177807605da330c03b0e35196601d87f68c2300ec6a6460b807628e22fac03b18cd171e01d85c6866f00ec19b43e580760f922e2c03b2cbd160601d935c8aeb00ecb11437180760dc22b8c03b27b515be01d90508abf00ec8d0451780763262105c03b0415139601d8d3889bf00ec7bc44dd80763ec225fc03b226d12ee01d90f8897300ec86844b580761b6a259c03b2241126601d8fe484ab00ec12a448980763e02234c03b0b89119e01d8fc088c700ec5cc445f8076231222ec03b1131115601d88a488a300ec45d40658076019221fc03b114510f601d88bc809700ec0254425807622e220fc03b17a1104601d88b487f300ec7b943c1807622da1d5c03b1a6d0e663058b2686a715644fc409d813a023a1a3c03b100e32e42fe85af01b6211c2c8889d114a25b41a38cb3213e13644c2840514bd0d1e01d86530bfa16bc4038681085e13d42408cf10b0e1c644a28a0526b90c169658b5317721eec33b42db8f8a4ecc140427995a62e245be855116ea3624a6c42738ebe4a84308885c84831b1c235423d8d82119a027c04f161d082611e898c83db00ec2d78523100e1c34678881f13f6311c6d284b883bb401c32741c99346189a0d6c569012e37720cec3e312ca1c0c24041958d7234541208c7a830300ec2aa8cb3130a16b44d78c4d1962452203fcc3f168d01f63a4911307d2179a027cbdd10322d8201ac39915c900ae0f581e3019e0314245805c80231c743f0887f0fce1fa45a88aed00fa2dd4027865300fe20ec75185a3171652dc01a805900b600ac25a85e1097e018498b86f10dee4c745b585230ec2344c2f9801103d6558418680b9019e30e41fc899108422e3c4c388dc802307b4008819c806b1c743f087e915da01f4027807f0fce06043788d13006a21fc38e87e10fd22bb403e804f00fe06043788d1316ea3a8ca5b883b0ca61f9c5a88061262e06b413e8195038a0f741ec8f3b06fe0b6a0d6c5230b463a3c02e8b6b01f6067658289f716360a2c951418180fa1f845ba871d10fe1fa4576804f00fe3a8ca5b8b8b1076168c32987e716a211dc0c08061262e148c0ce8e8f00ba2dac07d85f30b0e25147168d751635067643f871d0fc21fa4576807d009e01fc41d87e704fa06540e2851528ca0f642348d12830321fc38e87e10fd22bb403e804f00fe20ec3f385d9033a077400680358d1600d203ec87f0e3a01f43ae86f1035a20ec25a81811e262f342e685171121060638e875d0de21f8403e8d6115a62d043f48aed0fce06045a841ad80fa1d7438e86f11ac21f845698b410fd22bb43f38b51180206b40c0c0610a46014a027c7e1168221fc38e81811076072402785d7179a173470541c98fc21c7443f8b4103023a8ca5b883b0fd22bb43f38b5100c24c5c29181c905162c1458d921306ea3b0475b91ee8393168c5a08b7516a2102c3298bbd135506063f087e716a2102c5ba86530fd22bb41a08c01163606b414580610a4620641048181039252dc13f890d15a626b46ec42098fc20d0458d8c01035a018440c87e716a2148c38e87e915da0a2c2058b750ca6144c5b5927d0aca3a8ca5b89aa839300ec3f08341163630040d6806110321f9c5a885230e3a1fa4576828b09360c545ba86a30816194c529818129322e2ca5b87351cfa24343ef89bb135a) (ReplayFast.packedGroup 6 0xc47b7886b044e0e6476280350bda09b439a886106ca084c0688f6f00260e62136c0d10032055c28e880b00623dbc435822707323b1401a86af04c6004c880422787a62da2009c2270025055e0ab85c5032e034400c880b00623dbc43583991036194c3f28449006a1c343508bab065a280450193231c9a38ac6548c4125b605544de87f3105e12cc3444227863a089a0abc5ed006203447b781570025081e04c866882af1afc43582d1270209b401c828481a3004c068808b02421a640a187e5006a1fc40ab40d18fc61fec11740318bda00c4068847319d63dbc14480d108e600c400985ed19d604847b787e519be29ec0e740d180261f8c3f280d1101217b41038f6f07de0b54afb8a01123a09640f742078116038c1e4812081a31b540e385ed00623dbc00986630e46216a018c399103617b4214847f0286203418e80310daa026c068808b0a0e00642e2865b0fca112410387e302760ac442d83c70d4215fc2c185a70c4614ca2e2c25916c9147612c8aca81a300c436a809b073211fc0a1842901a20482283c5ed10b6331c3918012806311cc12c847f0bda00c4090885b10ae395c3bb839b002500c623f842907321fc40a1881b269e1cd47f380310d2e1f8c96f89fb186e0da428e883d1ede17b481885068a3b3fdc7458dc70f45141e8f8813a88ff1a642f68f6f05aa004a239c25916cd10a612c870d16d109662fb85ef0242022c00c4031806209642fb812084b300c404585ef003100c61cc85ed00620964214844b90b6215c1c7876b0f9510a634c8f6e84b3206c5b48259133217b416a8afc84b343cc35f8259159500c687983990bda050c18e84291ede048401883690d6e1afca148213159510a61cc8143063a43cc40d85ed01160064293847f16ca11cc3f987e508522b948658449121a27ec225884b15f911ce5b285ed0cb611ca23fd0f30d3e17b435b86bf16d22b2c1318d9d220111ce5b3884b002510a60458019063a1a7c2f6878919d61b0c3628b6716722b2c6bb8c790a0d0f1e5b3808b16ae17b43f187e510ae0fbc86581010e6a27121ddc85b10ae1dac5ed43b78b46024407e42398d8e144423a41958872142c239404f8d721d940ca93ac80333e3400a885d002a01840538b5d16ae013c5648b2500323cb409d4019964a01845ae870d0032013c564893b221e04ea0d6c2c51ba206b48828e37065e107c11c8e1e84b33b1409d41ad8f4e2082030c019009e2b243f08b610fca2b8c0308b25035a39d43ff8ca4835b013c56487e515c6018459287e116c2005443580190ebe21640d68ed9028506b615f880d14d2329448c86fb186e1aca030c0150f120e844f487e515c6013c56482c302b61f845b0801510d60064ac889b71246309c0a1887b010a066c57d4019809e27bc5ae8015159221ac34f86a505d22d6200ac04f0b8a2d5c00a89ef08fe2d7200ac015028617145ab88010242013c5648a3f04b22d74030888316c200645928ded07260c7459b87e515c6056c1458ca5057e32d437d83bb0606094c4558898803304ec12c87e3168e2d742e28b57009e2b2400c8b59105a08a448f8b3717e60b0c0d64019802a050c12c806116c20c8c145804f15921f8c5a38b5d0b8a2d5c57d82cf0032402459b425984b20d8e3f8812084b31e243f280150242013c3c14213858a228a00ac5c516ae20040278ac900c22d8412c87e515c614741db8b2515f63b145ae888308fe329437d801507120e1c689800d0a1a19fc16d4015876e2c942e28b57100201845b087e515c6013c5648ec516ba11fc65286fb11062bec28e8eb904b20d8c455821300ba078c5ec80150ec647ba109c06116c204841db8b2504b2013c56485c516ae20043f28ae31d8a2d74441847f194a1bec28e8afb06c622ac5ac87ef0a9e1c5c38c8393166e056c51f80dd083e00cc25a8a0122ca118c2348429081615a41094363843252e41b180f9190d0ede28e8315009e2b243f28ae302b601845b08121076e2d744f7870d058624b21dbc51d26ea17145ab88870fca2b8c12c83b7114a0f1c0278019166e2b243f194bd168d229638f8513110e519468981271c0a2bea1dbd3750e3e0de41bb83b71a26058a28ec51d15f5058ea32850d0a26058c006451d8b8a2d5c452847f1106013c56487e515c6056c12c806116c2200451f90a1164a0e4c15f832d166e329437d851d06ca0e241c38d13001a14343e28253075a12d449d451d91063b0418581e303d214748f788ab8d6e1d743e048a58fca2b8c0308b611002013c5648b5d1d8a2c948508afa91471c3413191f684b304ec03087ff16b62d842e28b570242013c564825916ba11fcac88bf31406228c7688b24914701845b0804f159217145ab825916ba11fcac889b7124626b46128121105a2d646c08afb02e20b3c9b6482d809e2b240ad82290fc62cdc5a382c32502373a23fc04f15921ac43528b3704522d6212cc06116c20b7c4008121009e2b2451f89ef0e7242cc47589ad17e626bc6048a0313b6305431e8e131dd2579c87a84a1066a0964264841111fe258c0eb800108fd20063f0931a8b8b01fc45141f58e8a118a03fcafb02421fc430e8f6f0a5a1eac02787e50fc2181c0598143214214b430e807e809f1f8440087e3009e181c053812116c218845ae88830d8a07d459b8573105a20120fac7e3168e)) (q (ReplayFast.packedGroup 6 0x747b341579d3e19f4090881b0a5a10d42dc87e503ca156429080e3003205b444d842100823fac080878d17fe2b6450090af1ecd001e09d8157033e3a7c01781210a5a066c07180190be6001c02f80ad805e16e4056419f903606a49e680079d3e00bc090852d0336038c00c85f302760a4c364881b086a16e4003827f110a155c6b68735033d06a60ab813a8337050c017813b23a228044bd852d052616e4a2d96668303283463c817d869e2c0a0abc121005e403c57a40618ca61c344bb897d12f624345f98a0119520a64413402f805e2da438690f30a5a01841f78afd0fca2b94932897b14022eac4138b27064605168508142807f00fc0ab4061805e022c090852d03022bf2017d0f30a5a00bc03c83ef00c22dbc09d8b650ca621ac3f9852d1196499457e8c5b002638b40a14061805e2d943f9852d00f20fbc3f2813b0ca614b446590f324ca2bf44bb897b121a2804865916521422c9a017c55d005e2c9c0a280190a5a43cc3f2819a805f051400c802f0fca2ed48ec8afd12ee48044c1812100c2226a0a2c52d001600bc04580e302421f940a187f115ca17944c28a0d028a3df484f8061884201820a2d085164d018657e82cf1ea60ad41bf8768805f00bc3f28ae4805f14b40be8b39052600bc0d4806100f2038c0a190cb06462bf43fd814515961f647f841a982fa00bc2918144805f2da40d48b690a5a0484109802f0032038c0a18afd0ff634820a2c03916720514758417da1e6290c2968b270fca2b947df8bb50452048414e80e3028607bc30589210f9e316c0be8538853b14b475f8018845314b40458d8d0031084e2d78523167243cc2968fbf1cb900be59c852d00f200bc00c41a981162d5c291852d1f7e43cc1f78e5d1671066e6c68ae4805f00bc5b24125824a2b120b0d0ab0e6102a623e847903a219a201ac7e1002b06a40548161002a1ecc1144015833600d45b68b310fc61f945778b530426005430388e118c5066e01a80a90fc605843f28aef03521b0c21a8b53171a025ca9987f10aba0594a17819b15aa517c1618b07059e0a741458cd116390a761528919130624342aa928f1771066e3d9816082cb27d41144161835202a436181610ae605940b080a90352220c2b986c3100a066c1c941618fc62d4c01a8079086a2e345b6860711c23a7414e8aef02c2332c1b28904853b1f8c5a98e9d00f200d45b688e10c0e00542918b770ca63cd421a8b8d05260a7456a945f0d4a39a42028b6d16a6295c73c8097254625dc6598c250862083214ec7e316a63a7403c803516da23843038435171a05846658b0706ca3252054c7e3015200d45c68b070303038c1448d9282c3284c4d48a0f0fc642fc5a940a9806a2e343f18b8503522d4c00a80a902c227d416b8b6d1d3a27e45bb938f160d05b63f88985130e31345078dab0a6e10143654161815200d45c68bcf170a1f8c21a89b102c22ddc4368b07059e1c2a0b0c7e3035200d43f28aef16a6025c56a80152a662e144d8855d171a2f3c3f882c30302108405486bd1f861f8c5a9855d006a2e345e787f1035210d4421893102c105964248b06815300d45c68bcf0fc62d4c0b2855d015105965988035002a2e343f881a90fc610d484280db108e2c1c58e873510da05941b289fd0d7a1f947e192a7086e05b46808eb9042b033c18640a996622e1401a8b8d141e28444c38e2b042a02a43a2843109962ddc3d98ad513623f2a054c7e316a600d400a8a0f12f60dc421a9533171a2f3c11d8987042a108450989a9142238ac7268b31170a06a42228a570152107c388826107322ddc35e829d0866254c4b78fc30f36140c30e85a50c2e18a214ec035171a261c10a897b0fe21f8ca99843516a6295c00084050cae0a741f040a98fc62d4c01a8015141e25ec1b884352a662e345e7823b130e08545088e2b1c9a1fc45c281a9088a25540548711073210cc20286570a720a7614e88c287332e145c68a572d0206642714371881a16b46d5423b941a251c507897b0b6214dc0708588815300d45c68a0f142a22bc5088b310fc654cc5c2843516a6295c208897b0fe2184423191590e8e0dac48a823b0d1614e405480a507650a1644e846283531f8c5a9803506e200542918b070f762d0c21a8b8d14ae00e42b487e515de3a0404b853912ee25f44c08c2517e622bc3fd8f3516ee0a1490586530d4606a4146814d05320a5c58e839902e23334343875507a10e6616882b3037e4db41b28253075a2cc21b8c7e3160e0a243f294de85131fec03c4285806a1f8c21a8b5316ee01e432980150a4643ba136c55f082108be492845d2c7d089e281804b12e9084e5988035171a2d4c07195650285066e1688b0682af022c3b786970d2a10e421b84b701a3091422d4035814e2db404587e30c0e2d4c4ce8b070fca2bbc8a18a611661004e053819b0895002e3f280130bda055c068812110de4e8c0a1800b08e6089c37f8e750136022c32a87e307de384c50189cb0dc6074c00c86e10b0a11ec4fd8c37074200d41b891f082af1f8c0058157107a3dbc3f88f1082af048400985ed110a0eea068c0d100171f8c2f6801300163dbc090822f01c6050c3f2805f19bd0346113870d107a3dbc2f68473038e14743f28035216626b45f98c09140618f4a208db880632404231401382ae147406880191016) (ReplayFast.packedGroup 6 0x484086864516422ca42b487ef020d04361218b3f16e615a4083c6a30ca639a414c932881ff025c09d403f8276018429681070032148c2d7803f140203fc7064055854a2464490890d18b6199c29d403f92f6247401f812502b6025c161853b18b20aa402a83330d15041e0868a01123a04ec29680e302860c8c1458061020e429c2b48ac4821b14b4071814300f204ec00380a70242564c4588cf50df6040444186b70e5d041e09d80970a5a038c0a18323051601844bd891d214e1c5207fc0190b5e148c0308007014e04847009165028642846e2408188161ac47984061800e15cc05381210a5a02040a180ff11061b0c402813b00c20e4c1688ea1000a006485b8af4800b01e402f800481ff04ec00380a70fca020408395f5028603fc086828b012e048c160870d1439048e00380a70242206c29684351d561fec38681852355043600380a70242090c527860b1659041e00380a7010227d407fcd9302410206003852d10360b7c071808101fe0e848508007014e3a7c00c881b0a5a10d40908b030bfa16bc3868db913f6148c0c040ff800e206c29680810fca038c00c85af020e2bac07f8b2c820f001c05381210a5a038c00c85af0a46206c21a830713f6311c4a085fd0fe238bc06d81230b0e16241b2873508ee02e4378830d27262f9a07fc007014e3e74090408181c615cc28a88830fca018404086470c9e04ac2f4957501fe042c8db40818ae6220c361880501021f9407180a70c363c140868eb914da266a040c51500ea04ac78b88c91ed50186361851502ca48e436f84eb18e500fe010801d0a7500be26484d51ccd001e3f2810715b214b47be8107007e502c005800701160064405802f0b72025c8e2897712f630944c18a0115fe34f457a80610986430402081431b4e1cd46598443157e10bc1fc86a525e90186003808b003200bc8e281070b72202c4bd8a011a7a2bd416b886f0a4600fc57f940b0ca601849518b031cee09fc1dd8da706f63b7c6a9403f831202040838007007e04043f281a883130204083800701160064017830903122c0a040c52d1efa041c003808b0032202c291802f0b72206c35b86bd01022c0a0d4c08b0032202c291802f0b7214b41e19154833f21ac63d41899016148c2dc852d1f7e34ba083c51f005e16e4003819f1ace041c0c4808b0032206c1a784488313022c00c880b103e1bec0c44107805e16e450289a90a5a3df400581070c51067e0d6881b000e359c005808b0032202c291802f0b721f9409d82b10892067c0f281a923b627ec61b89410b0e11dc15a8365071621440a190811c72465c73941a990160cb459481a90e1a194c14c930e83cb067c00381e5038d067e3f280071ace06b4168819e83cb001c158813b035a359c04580190a4600bc2dc836507161c8c1c8814321024cbc73981cb10960e6c42a41c790b635446c841ad800e298400380130fca04ec00395f5011600644058523005e16e465b89d083532cb41768b28833f001c0458019005e067c5968b2915ba2b0c0ad82ec833f001c04580191016148c01785b9033e28045018a05140e25ec71589a9115e093c71892190b722af45138567023e1aa4131870d007a18bc0d68796833f202c7658d3d04a105162dc8890802721ac009407f8b722822003c007005e048440d852d086a16e43f2813b00fe050c07180190a4617cc1b181450352067c0c0cc471282211c0c08842835317cc29185b91036459419689fb09f6311c4a08847113a161c2c4919b06ca135405c8eb908c6445446d805d01ba02f20cfc9771cdd066e2f98c47108e22744d9836e830322742c384d506dd01fe09d8007005e16e48e88a0112f601fc4e8417d82760a2c3f28435024202cc48687fb051239cc00c86d50be6194c272407f8fca14b43e7852301660a2403f41158172335a06fc0e10179001e003802f0242206c29684350b72045400c85f301be3d145158af715fe06042b28653221a1a8c4bb897b1d36391438b8719188e107c14240df805e048408a80190352001c40d852d086a16e406f817d140225ec0c0ce7b15ed05f644286b71b721e3437d805f0eba32fc3df8dad046606440a486f481bf05f409085f30b722804502897b1352037c6e68af68247026c6f4878c822b1f940918115038d048e29680e307e6050a08ac52d000e038c670807900be1892056c8db08c5001e0d4852d015a01e4309802f000e445c3618121003217cc7a2881b086a16e41d087e5110a02cc7be81430302210c423873506ca35b413e8277033636e48ed86fb062a1efc08a85110a160f3c091800c833714b429183c2822b36e437d87bf0a22142c02e800d018a04520c0c5f30a4616e45078a0d047625ec63c8c2b0a6e36e48ed81a7012e082a0abcc471282466a056c1570d7a001c0178121103614b421a85b900163a7c0cd80ad1b26038c0cf8439086e060442189fd0e6a1a5c25b81e903210606296802f0242001c0cd8d9301c6060400c419f94661a5434d81490e6a1dc48b48909175d066e74f86bd000e00bc090881b0a5a10d42dc87e50166050c07187ab03363fac1e1878c8337108421c843726961bec0808a2d197e1d740c88149096d055e35e867d088a00bc090881b0a5a10d42dc800b1d3e055c30787e501c6112400c87ab0ab20d3c3868a0117fe2b649a58c19215e))) (q (q (ReplayFast.packedGroup 6 0x27ea121c7e504b24fec004814305d2090c05942e984b21b0c3f081ac84b31f9405287e1002a001c35e824316923eb409081230012050c57080b3003e061c5068ce71a3d090e0528573109106b600a80071c1d06a605280090286221c43780b2814b029409241238012050c40c88130032022c0a340a58012050c3f182e900f2006440c87ab02760a2c0d680a503522ca459181230d06194c95141a98012050c09d83170fc602947be82e900f2006440c87ab051606a40d68259079e2d3c51d8b4b0eb61fcc08f82c10fbe242c48a86a1124622bc5f989bf134a0a8c8198adb04850f3e3f1813b05d201e400c87ab0baa06b2174c1a900121fec3f08015000e36f20d4c1a9079e21ac35b82e8879f029409087e1002a001c00481430fca1f8c5708b23003e0da449c842683531f8c0d443c9811600620d4c0790fc2029400a8607014a001c0048143164623e450289a9035a047c7be81a8875f0c7444843a98dc61fd437041f383e6118a1c9c08b0a4e00620d6c0a50fc200540039052814b04ec05281ad0ff60492052c035000e1f8c004814316462b1c3f28ae1014e04841f3893906d20c7415f83af051628ec7d680a50b2d00260048124806300c40eb432d8be6038c7d1419f82aa0f0a0a7c6fb08ee33c2091cb230b4a2c9a004c7e30011038e63c8eca802717f43f884fa80131f8400a80070efa00243f281230fc2005400393fd158e038c00c880b02763b145a7819f002a048400380e30032202c5638ec5169e0afc19683a10cfa28ec3d58fad1dea004c4418393166a1ac425a892d0ade1bec0808365145a52e445540139476006440586071a7a053c27289fa80131f8400a800721422c8c3f08015000e048c56380e30032202c09d82df1d8a2d3c0048013028d002600a800716960e8477a8a3b003200243038b491efa054a0cfc38b033e004a0a7c80b22ca0cb415f89fb09f6311c4a0874f0b0e0384142847d029d041e0838e2e85a33bfc02e41238fc20b449c78122813f1fbc04f828482a71fbc405832d1a7a13ec6f289fb0ea6047462381530752211a091c015000e3b4c1e483cf00260484591812302750f3e3f28ae10ff606b21e4c015000e367c3fd8e0e878f11dc1fd84c4878711f423c8668877749bc37b86f3073a13a423743b38e7a255a1d6c41f25850e7e313855509961c6a1cdca7b145a0e9c3788281007e1f0435c8232800305e409e80010dcd0e667ae840e8723061c1c1c3651a3d0d8e43f834106f60d8c7244373868221a41bd93a306c721646a9811117dd03e607c80d8866f219463d430982024b7a183c28d105d013e28a8871009d006600c8b5e85cf056c64142d780561bc20fec88903fa30042f085130e4e19341e687c483fb22240d181fd18c21edc76d41fd8a2622240fe88250f7a501a0d1c88902ca20ec5fe8c60805707a40f1802b001a121c24881a2859f0ddc1cf42b184fe0b4c1ea42af8e2e107a152c875131e489c1c1877900190a7686f845d09f90a266a5889481db03b419b42518ca61a1c34281350965093e4338d2508a63b5442d877b1a95090e63f82e6845f243c133422b9c922f5439141bb8716354c08881ba84530f341e782ae842707a4006420d80ca0dca105c653199a311441741ef9ac62e9c1ff8672824b1f8c0928cba8257001c01a40e1902234f4660832d015e28d415487dd0fa20a342c4858709f6038426a812a82f7201c4d28a01141e3a6c313881f104605ec254820a83db364468141e5902a245423341bba5d64ada0d6c009006906a6005862883131f8c5a541859e7615e20c0c4790b5a161a0b9c2c70a2614347798ee682cb483c7474153900e0a1446d9165140a26a44fd89411402247444e832d02560a3405e82a10b16054c3da412ba2ca27ec4a08807113a0a1422f88db24ba2bca091c197100e0cb400387e3000a2d245a5862107de2f043f7811f0582459427d8de513f6281450387550ea615ac62389a9115e01947a683b5122608bc0248266820f30bc77740098fc6029c0908007169601e4403881b1c1e041c57c81971106194c05381210fde00242ab8573166a1eac77a86a3197210ac67192611b8608dc09f882e820f001c40d80a71c1e01e45a381070b6616d40908b4b0fde2c8c51d880705262b1c9fe83931a16153cb2d8b350822043425a8a0e821b027c22e4107814e04840038b4b00f22d1c591832d1476201c149881b22ca28044fd8e4d130e26f4623809f020e1bec707888302462cd4351810d024a002456393fd057e02bc8a8820c824b001c57c4123910627c2086c0a7021a0482083c0a70242041c8b2410d8aae43a2083ca011c9a029c0908007169628ec40d86211bb6383c56388830d8a041c59a85731d2e2012083c32d14020b047268ddb0ca6281c45786a30ce612d46be83ff02ba055444b890f02e6104207fc1bb045501862fe81ec800f1f94003405b80b61ee201fc6f31cc21f12003c52d007e001400c80611036001c053812101fe041c60c8569021a31f43fd8af6821b14b40028019000e029c0908c190ad2155c03088830d8a20141688af6820f14b400280190b5e148c09d8061000e1c340838a0112f6247480c853b167e19c43228c351641041e080805f0e1a14b400280190b5e148c09d80611036001c0538435104637f4083840b1642191459f4107814e) (ReplayFast.packedGroup 6 0x148474443800a2f2221ac00513e510ce0028862885300147444427800a1e821fac005178d0fce0028542821300140844203800a080a180c00506010fbe002855087cf0014b3c43e1800a515a1e9c00528650f4600295ca879f001486a43af800a52a21d6c00529850e4e00295be868f0014a9d4345800a53c2182c00528a50ba60028b9285bb001496942d7800a3eca012c00500490aae0028e708523001416e4289800a223213cc00515a509ce0028b2e84b300144494247800a15da121c00516f908e60028b82841b001444541cf800a223a0e3c0050fd906ee0028894836700145a041b1800a2d420d2c00516e9062600286d281eb0014368408b800a2e4203fc00516d62e245a885b9010a051c529805f0f12530c5c787610a42053c99c83eb00fe00640a2832f0116016424d848d08222a5c5ba8cb90a2e02de44e845c811700142dc8a53074250cc197962106ca211c4548a0f142625ec4d48aa71eba189c22384cb075901fe29085b9010a051c36a878900fe211c04584e513f626841d2882281170014042814700fe14845298346810b1b5407a8189034a02140d88005171e20f4419808b0c0e017c00c878914a62dac5c48b750ec22d44064814f13fe06cc6d584051ba226944d1898718f2251c6169127016e03e20d9c977189a25ec4c189a3140230b43139127075906c63f5808b01ea06240d2800514e60e8402f8b6b17121d84a198f6d1121053e198811d1bc9032638b80e317fe268c24e8626810b00140a7875f036201ac0528a2d019211dc0c480f500be022c04280ff21ae1aec703819114360c545c48f6d01f224d44114085800a053c0d88a2d0ebe01ac06481a50742062407a808b13da33fc35c8f53179610dca6483f525f2085455b8eb9096202140d987eb0aee08e207fc0ff0d2906c60a780c908ee062407a81a5000a022c5c48b1b1eda03e449a88f8829f053c0c480f5034a022c0be800514e6017c5c48b1b1eda1d841d7417d800a2daa0a7c393000a06245c4808b00321bec07a81a516d63b2c4fd8941140224747b6871f00be053c582945302fa29ec18a927315a6298c576417d800a022c00c8761160a4f242c4414f800a06245c486fb01ea069402f808b1eda00645b58ecb140a26a44fd89411402261c16f8d1901ba1c8438f875f0daa1d8407c814f0b1202e40908dff14361ebc939817d16ea06a43138555093a10bc4b441a9800a29ca0bec00515da1d845c48b6b0742017c04580190d2a1084790817d16810696002875f0a4a2cba0c4c71d10ca03d43af8879176d05f64f686b91ea61864a64935f086e033c10a9295011d053e60b814f00d5050e32b85708277022c72b81131a962aec1238e07068a0fdc25b40f5800a03d4582413181761042095c0050af104960028b411a762d42090c005160903e6002808b0032149c3b0805f17123db42c340f590e209ca053c00507160aec053818715a615445c4818f12ba194405c808b00be03e418c8b83024a480c16a8735024221d459780f51ca21fac4ed8a5518f21e32090c00517060c64045801902423b8c44a4125800a017c053838b0576063c4ae865101722e242a880f91706061c18c808b00324adc6a581211aa63b8c04d40f9800a022c00c82cb0eca2dac7b692031d9617b44fd894108b1029e002838b056a0aec045805f01f20524767817f0626029c18a82ab18960b2c0058f6d15a62bb40ad827881f30014092838b056a0aec0b8805f03263adc07c82c91722002ca29812b140250cca59412b800a26f42a14125800a0e2c15a82bb024a33a4122830b07960aac16e412580e601dc8ca4123800a2e249448b7c81f30e2c15a82c91d6e0aec0bf812503624b3c1658123256e06ec07c857a824b449477e954a8247001475b82cb07160ad416482bb030e0af416f92030e6a002ca1980050116006441e805f17122df42a88b75165e2dac7b688212512047c5018c31139608c4505820c8243001402f8b8916fa2b4c5b58aed0b562e5cac84085810a52e43e140f989c21f0a07ac0050a8a2df2053c30b01f20c4a052c2d70de5026e002885905122182041c00514520a24763405f80be0064405800a80f311544eb405f8116002c4038146806b07a41c380f4802b20442c7400b800a2e22004c765035d001e0028a5316362df405d83c2800b1f943f18015014e00d40038fad0012050c00a80350fc6001c570801f141a029c0908083014a002ca83800500be4edc77a8f3e802b020c3f1800b00f21114052800902861f8409d8015003e001c4ed8b4f02621c3435688b10f2a280404d8e4d00be2b1c0be93d7057a541c0d481ad0249020e3f187e1002a001c00586b700f2020c563803315c20b0c0048143003e23d422293fd0e021ac40d2891f02e22fcc65f83051699020e03c8445014a00e4041400b839e04ac005861d0fc62b84004814305162d2c03c844502461eac7df8f7f1a861fcc4c2875b1291002e095800b144204ac0c48019014e04840048143006a007c4c2860d00f1002e095801900f200240a18b4915ca2d943f38527002a002c00f8563130a350a03cc7e300f204ac59a4079814a01e4053886f162604920d6c381038d05f60048015000e0a4203cc7e3014a00240a1812504b201e49fd87ab048627d43f08607027600540d68323000e1e245a495ff02fa)) (q (ReplayFast.packedGroup 6 0x5902018c2310061062e2b185c48267166c1f540f387d6029c09040c18be605ea056c4770ae5006e0be82430df60fbc2c28133028e203c2c582e307d616ac3ee801b10fe1fa41a084d10f5a168c09089f706ea02e407d830b1d7627441ec8977041e250402e854f0be630e204cc37506164db496083d51d9e062a00dc5ab0fa21f74171858b048604cc0a3858507de1c1c382817d003617241468099141e25ec04b852d02fa02b42dd83631efa14e2056c9d102f902661498273101e010472f8e431922211c2cf80ad034a1d4408e85f30822236c24c85a101320cac06080f3127117262cc83ee815b203c7218751015917162a7805c815b3244231401b828e090c139836b0a5a1f443ee880f02fa01047be87e90f5a025c146801b093216ec23183630e9e17e4647853880370dac453801b0be617e405680c08037025c160811f06d6229c4e887250bf2260400d832b117d16ae17183eb0b1614b41218133028e203c2c283ef0e0e1c1432a817d00821bec2298f7d075a148448a890d134a283c4bb85ab04e648d413688428b571fa42688cc90f59169e14882b28b4309cc3d6880f00822114648859f0e6a1d4408e8411025e57222cfc80f0abe21122cec0d30619134643f95d285c7114c171442d83aa1122171c24307de04cc2c5859b0caa167409082e30f5a051c1d68521085a0d941b48c7104e510b64078915141e1162171c52d028e203c38387050caa05f402082e30e9e1d447be83ad0a4238b462d8cf30eb10b8e17187070e0a14b40a3880f0caa05f40208f7d075a148407489151c5a421c4e48c5b180633cc268848885c704842968147101e1c1c382865502fa01040ea859f06ca0da41718273075a351c7be82790a4203a40ad8e2d0fbe316c4918cf3054e1224216801c8b3f1b640a3880f0caa0eb429090868b3b0fbc12181330b16166c0d29641028d166e14585998fd21eb22cbc2ff05f202ec2444595901e0bfc36e80148b170c3c1f7455982fa047c0d48628823b04743ac412f8f5a04bc16b802304f11386407874f0ea21b5c2c5839f81761d62099c3ef02660c3e3f381b0826714b47be824307de161409984530792148c32a86fb061e0c14090859502750c3e0be83c90b4a148c43287070e0a195402086fb10b2215c6f58831001a13843df869f0fd21eb42ca81a513fe06cc3638279073e04842c7838b07d504ce0be83c90b4a156412185850e0e1c1432a845300821cd43b687650ed60694182800d026626144dd85991dda30b413c842f0d4a165a099c3c90a4e090c40a8041189a251c2c7893f0a6a30e41f58361017204cc18745998b0a1db43b5800d0eca0c140be83c90b4a15642938243102a0fbc383865508a601044d185990cd636ac4d589771282161c61c80b90b360b2c1878273026648d41e1459b87d60a3c00345998eca06941e4817d08a60c1429389bb0ed61cd42d286550fd21a1c3d6817102421c8c68f88a704e50e7e1e48453130a3bb42178c2d0caa05f42d289bb0e0e010494f8121073e1cd42cbc3f90d0d0e7e4d189850792149c229817d008247a41cf82728b2b05f41e485a510ca38fc19b87651062044c00684b109c206cc3df84fd0d7609e22c7c815128e163c23e858689b310bc20284d88b1f251c4a48c39051e15c22c2c2430dfa08e22c1c867143104ee3d687e907de1eb437d876f010a04ec2c28dff0716029464b85828b0b02146fb87e90b0732240dd413b810a04ec005870d047115fe51e808282771dbc43393bf027628a217ac9c7128e1f743ed87d70dca0bd42c6457d8cb647949f445798cb61d2c62144a98a4644b48ed426b85163412132c79709521e7201dc03b0f3d06662fb819882db17f40b6404584ca09aa021c0450085142e3ee850a829f16fc0a740a580d602920c0c8150301093e1c5824e8aef15f430d40d98afa036224bc57d092d00662cf80188ae7166400c456b8b3600622b4d5950031035606a80188197032c00c448f891e00622b3c5d10031158e2ec80188aa3165400c40c7818e0062066c0cd0031034e06980188a9f175c00c45458c1200622a1c605003115062e780188a7f173400c45338b960062292c5c90031124e2498018890b121400c4495892a0062246c48d0031147e40d805f1755147640d805f1df1146640d805f10450f2e40d805f1a790dee6688cd707960dec75b82bb06260524122819313ee28a405341998e7e1962064c5bd019105b6293816c8087010c0cc4511901214fa1d4c8150751142e3eb8e4a850b2044142428380e60a0a283c7ef1db913f6358914089f7148c5f44403a47e100a275c80b19e1008601086ce89c71ce468e44d5834e17d2196c80b0659027e408809e8477148c11d41ed870207b2264c5270ff1130e3f7854e896f1fc4454426f8e0609ba256c6ff1d9906062918180840f1fc464f401d803a081a0cec4ad03390d8e010868a85970b2c1b1424f8596093a0cac6b9032912d636085fa89631d9c772441ba1da106a0f3c88103cd127636085188923205450542d385a6150223fc56d14f900ae0f5802a869b219c1a640d790ca035a1dcc10b077111e63b4802288e7167400c44678b42006222dc397047206941218591101e554460a44599026211a002c00520e9061600281848633001418c4453800a1d82225c0050e8111260028736888f) (q (ReplayFast.packedGroup 6 0x32b40f19481059e154420a4359842a28b43b882cf0b3a00321abc493059d0d460e5893685fb15142b94215945a01ac3788493092a1234167800d26ea08520fac74703e90b5628e85bf214508fe3b8823e85671aec78a428185021bc214fc6f1074e0a06246805c84eb220429f883a84d713dc3a28df3040d072600581b3047205f422982ab0a0216a407181c8849b194c39f8fa484834c444d78c791292362c41081a70a3a14a4025829f12a2103c33c423f89261bc210ec1fd0433124c102c5430ae507ce246857283bf033400c401d803a16120dec5fd030106be29f8572830b0b1416182731ae61eb20b7c5a322fe14fa07ac5af002501de06a856a80e7216c0d7876b0e4500761218073034a196c00e80550242006c37d83ef01ae21f441d8147000a03d403b87e7036205bc2a184ef0b9206d434f885f036505be286807510fa05ba07ac3ef0fd201cc37d801b00aa0fbc43e801d1076061409080d70f0e06d43f380f4836b14543e287bf04321b1c14040f580e6048400d83ef01ae06143c3800d0df6007443e93fb048620ec0d2805504e6042407a81f303be144c1ad87bf071206f40da82b283bf0c5432d81de83e71bec00d805500e60fbc00e887d1076069409080d7030a1e1c121831527f6196c13987c50a26077e9b981f2830b01cc090801b07de035c37d801d10fa4fec41d81a500aa090c0c281db021203d43f482750df6076c43e81b101ae051c407883b062a09cc3d681df040a107496742058cb607ce3d681b1012e0b042d041df836621f43e4851326e60fac145866c81eb21f40d2827304f203d402d937306b20fac63b87ac83b721f428a93b303b632043e241db90fa14549d9823f057501ce1f78073061d044e006876913a901ce290801d0df6006c43e883b0242035c33e8055048601cc1a4821d06ae08641f587ad088e042c13c82e9097a1aec787410b84e6299448c83ad1b0501ce37d801d003621f402a883b062a01cc289937306b20fac3d6828b04e614540d9852d1326025c8368be480e71bec00e801b10fa048403987c50f921da43478d0d0c9a044c15d40738df6006c02a887d003a20ec098812100e609d4006810b02263562085c64d02163562039c6fb0036015443e801d107604c409080d7048609e495e82810d721ea4039844703661c14383816f10361874020855b0aee1fa43d6812f09fa29440d1c0ef0b8d05be8f0864c826301dc28687670f8a1efc10c86bb0501007600d86fb0b4604c428683ef10fa177429f8e8f0362148c00e876709621f1422381b304f609e42ad84fd0b31007600d83ef0a7e17740d885e11d1e090c0b781470262168c02a8273034a4fec00285fd0cb6148c0fb887d101e143426380410df6068c0c083eb26e61fa43d68705051a0074426836506d60c342248031017211f460189cd1871007632d852303ee01045078a0d12f6251c0ed8587041e11f41e187c5003a08ec276853b0ba6155c1fd8203048209e20c0c523101e0da44268a0d128e06042c741db8a4601044a3858f18720fac05c8310832717f4805416f8242006c06b83ee8263064c0d885210b46015413981210036090c02083ef088e035c29f8e8f0e0a1c1c0a383ad102a17f40d1816f07d60da42c78a0d109a1b643a8874f09c2265449581f305fa157c098416f84862054383870500aa09cc0908041083a0d243f4911506161eb405c81df03b60a3461c800d132205bc4bd891d07be0ad400e82bd1e5216da0d1c815122a26442c4858701721b5c843836506d244541f5419385aa006a02ac0550b1506163f383ee80ab061437d801b1112015441d83ee80ab0614126801b1112048412185a307de035c29f8e8f0bc62054291827d04d6049c32181a30ed24fec1a883d5057a0b3416382790f5a025c0ad805505160fac4fb918501b2076c0c9820486a3049c3b481a50cb6035c9fd8735028e0d941ba83eb0b32148c40a828b105109ae00d83ef1d1e09f429f85230242035c2d18185049a222412183d91afe0dd477987ad07d61434135864f034a4fec04b85570cb6360c65341fd8a66150402e41858a5a093400d88890df60614286835107a219341f783b9079a300466e81fd2ae613a42624351803638741f7426b803614343b3816507dd0616223826b0a420612135c1b10fd606c400d826b05ab17741f7426b836209ac37d801b05aa20941f742d58fce4fba135c01b26ea176c2e2418582423bcc126801b111209ac16a8c8927520fac3d68305030909ae13587ad06a20fba135c3ad030a0fac1a083ee830b093400d82430df60a2c6c1891907de14b418a88891802144c2f08647030a429c13c424d8036048412180410df60fbc22380d70e0a1c1c0a3880f0fce1fa40d887ad075a14841be831506820fac1458e2d0fbe24544a2892b049a16540068d51057a025c1354595901e17b426385430b2e166c179859486fb222441d8e8f0c6a18c40b2827d09de3bcc1ec424d8fd21eb43f381b106fa025c44480d7062a0d0460083eb0a2655e412693fb287a09aa2e4c50d09de1efa2e2c6fb09a20fba126c277049a1f122ddc8890a8a049c21a45ab8a1a150c32643f787ee41aa2cdc929141e166a2d0c7ad07d606c4290826a8b370bec17c80bb0db2074c208884d0bfe117224cd0290ad50cae9db812085c7107415d423188a6) (ReplayFast.packedGroup 6 0xeb4000806d0c3a1cd439f87450e8e06940d78107141e1fa43d682b3142238ac5068947141e25ec2fe8811047206c429082730082111409f8393047504fe40887470e8a07d422e88db01de10342d6900101be14ea083c5fd102206943f381b10a4208e41398e2f050a0d9409087e9070a1eb418c827902b60afc08388f5190605c42d34107808226bc4dc8ba70c96112203ec13f02f101962a1800c800300043f38065028e0eb413981b100e2111c3d683eb1c4214842974065828e0eb40008b170fce0194739808b072e0104139801d048608e40d881a507d60da47108f1b00fa283c50889bd07ce01a41f980ff851e3592032c3ad000209cc121823907d60da407f40018fd21f9c30e806d003a0eb416f8445020e39cc045804104e6090c0a38239036201c40d287ad101e138c26b85210002283c5068a111c9a0ad47158d7112e60a1a000c2430a4208e4038880f034a135c02080db06be118c032845f12ca23c415a89bb07e620bc00090af13910ad64d789491e62101427641a38746479a083c3ad05be09cc1218147047206c403884470f5a138c13c81070566283c0d142b384e625ec48e80970582447c3378020834709e40a3823923760d946ac8120820f06c4290880f047201040908393012e35142028107141e28345088915215e271c71584ed182a1e5c48181f8820f3c7c8dd40ff9e3609e462f812081df25bc159406d8fce06c410184290472051c0d98273008203bc1d685210ab6041c1b2812106d20dac1f587e90f5a01b40d2873f0ca64a9494d89bb107e26bc6268949193a308a036c55b0a4210a40d788110bfa239422e806d056a036c39a86f121ae068c07f42b5941e08ec726897b06e219ea036cbb311663b04186830b018a01b437581e9001a10ec15a41a385ba3a940c441078fce06c40d9855b0a42080c11c81470082187440d8107034a1cfc1de92a5263226ec388870f189a36ac0d18538820f1f9c0778239036210a410187e90fce06cc0a381b1075a041c3d684230a7b0b04139442387d609cc3d6831712fd041e2ad852100821fa43d681af102238bc2fe8107141e08ec2118e4d12f642bc1b888970cf506be29f853d14de06bc14085450a860d2c0668ec3001914f63b987710aa214f22bbcc870019119631b84648aa3151400642b585ba0ad2113c2270f3906be29f853d14de06ba29ec7730ee2146e00680d30ad50f3e4098c04856718dc28186110f3d0846108840d15250a065d98280835f14fc0d7848d092a4dcc02e8077019a302a03cc0790ead03be3f380ee84d736948dd873925b60aca077c42904e6007412181b3028e111c11c81b10212203c6a4807104d614842ad83cf136a26bc91780ef18b6276c232432181ae048210fc7350842087a073c28b0642039c15144ed851a227a155c4530ede19f41e4827905d2333c70386c108420aac776436786ce43aa24ec49d1ab112d6145925d0ae2240c31d842489630e2c6ac448f85d20aea23dc4950aa111b623e847a87df203c26f874f0dc10a46210821f05220ad21f4c0cd06190bd6246801905c70fbc0698d12856700c460a4245863212d4045420f80323fb42b54205891e08120ebc2451df906f600292a5034902a640a86d5003a010437080a90dc506160d88523102a1b5400e8041121624544e589910dc60ea42d883aa83030da4407884d030228340e889c72a31059636a85a30bba05940d281850d761ae42708278830b1b54223818507d614fc2ee81b10a463a3c39485a310fa007402081bd0a2a075c0d9810904f209ec3e085fd0ab61cd426e89770a6906f636a8447030a0fac747872903ee17740d8853f0b4621f43e487bf04fa1cd4139883d00820eb40de41d78bba168c28a84e0830b059436a81211d1e1ca443e85e126e606942ee85a3030a138413c82e904f60acc17141858d72145425887c9041e11ba0b2ce8f0e5207dc2ee81b10a7e168c43e867d0cb61fbc3a48161030a1454770827905ea075c13981f702c9075e35287490cb6203c36a801d00820b7c3f487ad051a376c4d68c25181205d43bf86e12a32075c1f4926a85eb0614747872910fa145477082790fde196c29f85dd0362148c40786d5003a24344d687e91bb61eb2124c6a3183d06162ee85a30daa00740924165808206f41f54161834a05840d987490daa00743f39319036105860d286d5003a14540b0816518c204a45fe806f0bda06c42908f370daa00740b28c6106aa079c13c880f0e9204cc3f487ad1bb613dc4d6830b1812146a0b2c1e704f221f46b9883b09a206143d6831522be0faa0b0c1a503ce00dc13c851510fa203c3a487ef107a1b5400e865b0082168c29f85dd1d1e38740b281f704fa1ca451287c90d3e0bd432081610f0e08941248223029a30844d68c2518121dfc85586e109221e920b0c7490fde1b5400e8041098e13b423683fb183a3cc41ef89ad184a05d40b042f58362148c28a880f0daa007402083d906ca4ecc006853d0aae13dc2fe83eb109a421c1478a0d04760f0c17a455188262a6a27ec4930ae513de1ba812089d30dd44ae44e1803a090c0d981b1021253ac04044bd87d6090c00e86e303a61b8423dc47b0891070629981fd271609f439081c507b906fe0df81c10d8e00e220ac5af13150d6619d835887df03341dc8f5901a90ee624a86f086fb))))) (q (q (q (ReplayFast.packedGroup 6 0x77ca94883a80471a7c66783188043008400081470fce09cc0458243034a4fec00e823902fa114c7cc936f08b63b340468a13027a09844d48022804319f400081470486203c038801d0fce06c411c817d088e1ff40108a0f141a261c4e386e10dc6203c0d88041075a3df422985210aaa25240a08f66804706c40be8f7d08a648d41b140218472090c000817d1b1e051a000c7e7000209cc0a381b10042008c9fd80510fd21eb41f5831705160da41e781a50ca61c7443e83e70a4224a45078e7d005a0be44c282790396064c09f85450f1d014600081470042008c9fd87e700b60e4c028405b8002008438e81da80a31c749098135004606943f487ad0daa1f9c0d8827310fa1e2440d883b062a4dcc24d8051036a1cd40d885231022194c67681b1012e0b042fe85231022010414680ef109a0dac2598eef196626142d88c4d196207c415440518bfa148c4088653008206cc10190e913fe1a8c4c285b1135e08ec33b815d0cc1008e3f487ad04e61d74083812f07d60da414581ae804300843f383928043051c00087e7036209cc01083eb00464fec0d2800500a217f429182430cb60da4407801d00820604843884d0b620a3c50689c701510146121800502ca00743f487ad0516069432d8369101e0f9c29089291392421ca1b86e10bda02e423b8472804700841f58243004616643f381b10a46051c0008121075a17f4145814704e60da4407865500a203a4843821f04f1008e1f581470002090c0b2887d0fd205e40008243088e1fa43d687e7036204840118521021609e2028c655021500860a38001003a1f9c090802127f6069400280510362148c3f487ad088e090c4078165003a21f498c81b30a2a016c41d937300da283406d406d938e08ec1e386e080b717f43f487ad088e090c4078c61106e037402d8a0d109a0d9415d830b0292075a02dc01d0362148c121880f0082271c4dc823b2a3212442028363039a1cc2028c1a50fce06c403693190365008600087e90f5a111c0a38243101e059400e87e70362048443e8131075a0844010827910760b5c0ad831526e6016c34f8051130a089c777423b935e31344a48c9d0cf1008641b872902621fa43d684470486203c00e87e7036209cc108827905ae00844c28eef0842089c34f8d970d2a3a443b3846e844f10840ad85230cfa010433a89ad18122434146805303663d9c9168f528043056c4d78cb10cf2025c01041db9d1e20e40f183ba830f10141b1889f0ae216c42c98c3881ff148c2d8937c80db14fc43e806510764dcc289806d01fe150c0ed800c804714fc35d818700461a6c3b483f705f908460118d5907121da2098c87d0a7e01b43b4802300ca20ec1a493730262144c02d811305b61a4415d406580da14fc6308837019a3b0c032856a832720442fe8193109a06cc39a85150d8e1efa0d7c7e90f5a1c743f381b104e621f43ae81070de60fac1e781cb1d1a0c5c17c869f0d721aec494820304f2056c92c417986b61fda09fc71d10fa14fc41d849907d504d638e887d0a7e0bd48ba41078eba1c7443e8a2d074e3a3c41d93730a262a7c01fc6bb007d03fe32695750ad501b629f804981a615142b5404788fa1122000c147075a01b430e87e700020f3c13981b107d6148409a8047057a048409f82391c4228447158a0f137a39345068041088a065c9c7808b034a194c7538ab3008646444a48e7d051e225c45088e712de23c40af81791842096c3d84047875a08e4139800107d604d47108a15115e284471587e700820f3c03684450c3a0484083804700c60d9c02483170116317c3d64047847209cc7108a15115e283c4de8a0d036214840208197008e022c0d286531d4e2acc07f8948808f261c4bd8e4d04e60da40d8823900821b040c3869b0726108484f860108c6117462f804705661eb209ac001075a04d209fc2c504f104d611c873f0e6a04840d2806d070a041e3f48344808f45e431b821080030eb4000806d0fce09cc0d88521020e1fa43d68047141e28345088a151c5622bc09a808b034604fc40889b901dd068e29e87ac827f01044de81a504e61eb432991910472393456d891d0fce06c436a84450c3a012409f87d7201a0a1a09fc041137a06943299191009204fa09ac3ad020e1fa40238a0d0f5a1f9c0d8852104e600040d78811137214f4077c5fd1022283c48e897b03620e4c11d8097223e29741b1404986d6096c8be87970e22089a023c7ad0fce06c411c8273000201b406d81af01160b0406d81af034a194c29080470c0210c42ae8e3c808f1b5402080db035e069414287d7088a187413289391376276c6698ea7008e0dac12d91e522fa0ca411340478fae036c222861d08ba012422083651e02011c4db8923201a18dca8b8797034620ba023c45d12de194c29f84450c3a2b6c143804701ba140c5d9805d0f3a143c24684c504c60fec41781350ced012622e87d7107e152c15a80ef08ca01244be8bf3050d0ad68068c5322f1099632989af19622b6c806828704b6089c4ee89bd156605dc206870f0ce5089e1328226850f118c22e841f0c6e10348da42858ca6036c290884306be081c22e845f027e26ec4ed8cd31566152c276890d12ee24648068464827f118c4b2845f0ca614844d789b9129212cc276840511c619cc2518482820f1f9c0d8823905be) (ReplayFast.packedGroup 6 0xb6016801b00020044121880f02fa035c1f589f70fce02e40d885a518762ec44c840d7805a05f400d80010022090c407828b0fce06640d8402d8036035c01683ea81af000443f834106ea27dc06680d318c204b426883d904fa062a016c00100361f9c0d885211efa114c001827902b6004412180550516360c07489ad0842020433c867503660fec34f8037048e11c200dc00304f2006c3f487ad02b600b2032c3c90a4e07b46c1811106f60faa016c001079220f40be800304f21f9c41981b106e616941f582c30516315200dc7e90f5a051c0be800304f208e400d8c4f0485006e0018345005a051c408800113ee02e41a087ad02fa08e400d81a50fce3df40d885a5011a30ec4d0894709f22834097401b805a0d4c1874003800604841d681790609000e3f480d70006000403281e70036046c0998b0905961f9c1528ce100aa090c0d981b104920692099c0110001046e08d80d78006019400d80d7028d019603281208237006c4e940658036000c000827f059a051c000887f04560e0476f81ec808700041a0806504e9006e09087e70362000c0008011088e0b3400d938f0349006e00082cd0a42000c0088243101e015413f887f0cfa1d2498c81610366114c3638cdd180233ec1b283750266421a001c0010242000c0c0814680071f9c0d882390292069439f801b003a090c40785210002048416686530116065c66883eb0fd21eb41458e7d102e000c4dd843103aa074c41783f2803706c429082390292069439f8653011601040e6817d08a63df41a98e3d003610bc1f58813108609345078a1114260a3c726897b137a38ac4d4889f1f0e4bd4021811b0849073629082390292069439f800102420b34329808b0fd233443d683eb079e39f44dd8a0d25ea05c468f83651de621342fe81308293052409041618002058412141b5824e0dfc1ed41af859e0f620ccc5230b4a4a8a0c9c56d08e90606366800110d20b340d641799a9e00020bbc7810001055e280840e82934edc00040ef80020dd48c2402d80020dd44fb8f01230a07a401580d3019a00345d9805d0de213bc016401b80020d0400d408d8a4616940ab401b829203bc93780571e0a354c00d8a6f0501015e27e851a803700041a08057019a077c0468493003503be0a4800110562ecc94380ef03be124c00641498002158c2a78bb300ba078c1be413f800222041678f01230a3a3c09f410b800222041a0837519a2461441d82cd0412042a09fc0ef042504d68ac867a826314fc10c412f90220e842fe8e2f113a0d941b78d470899042e76d8bb2820f369431e85ed0159037e06f800081df00041a0837910760c340628bb281bf1514016856b104a031c5d94003899a1b8a000c00100061f9c3f487ad079205f40d885a504e6114c8a140bf82aa0a82001c0010fd21eb41e487e7008206c42918121049e035c1a68d2500060fac58b823901161cd400e8243088e0694145830507ce037c96b90f71322272405f40df8516148c020830507ce24344e4897701fe0ea205fcc150a62152c1d5406d8be2118a00dcf050af5000e1a685830ef21c8a000c7e70002006c0014021818615ea001c003004200043f3827302fa051c0d88121017e0fac1b487e900d902fe38e82e3017e153c17a40bf990e4dcc18683110712078c006805d0926158c0ef408d805a15ac2b1805c80db34b43d6405b8a463134046400380061f9c000801b82fa06c42d28523028e17cc13987e9114e1eb2001c0010fce3df43f381b10a42051c0018005034a4fec223824300021f9c00d81b1009b203c0be804108a608c47cc8cb9141e28344bd8987138e3e1c84f95190dc210bc0a0804c80071f9c0008f7d0fce06c429083ad00da111c1218001003619f40a3880f0fce06c400080210f121fa43d6812100062614506884302961cd41b2805a800709cc0be9237101e01044d78c4d196226e411d8f87080a102c25c80030cea270c35a82d7012e16da054c42f0966227c0e9874d12ce1b9a028c6550e0e0142046c9470a6e037c61c405b8522427a028c1590ce900b62a781f2804300840d2865301164fec02887e7036208e4000817d04e601040a38f7d08a6148471e87e9085e10c43d69237033214844bd8f871c9a2b6c4de865302ed0086000814700b6008412c802d1022204c1f5808d0241016e0778a0f12f61fa43d687e7036200040be91c500da03bc50989a9141e28343f487ad0fce06c4000817d04e600840a383ad1efa48d429090af00b602a40908369011a0faa054c521124e1eb40208121011a0faca1b8e7d017e195c7d4408d97421dc4069841d0151016e0108273028e02341b2836900b60faa046c0010fce06c43f4867d034603bc50787ad047205f4046814681df00840288273000209640a3806d088234c41b283eb075a210c408802d0ee61dc400680d301530c3418993730dde153c00c406d8002114a028c7e7047200041398021028e1cd439f87e90f5a068c2298051141e01b4000814704b2008401687ad0fce06c411c817d011b0ce40d28273096e1084090869d02e20b9c17440518002051c12c80210e6a00b43d6845300a100b6408881307d629bc0164051804200040a387350fce09cc028806d86ca0da41f5805b02fa17ac0d8405b94de0a041a583e880a3051c1d68846805b0a042b1834b019a)) (q (ReplayFast.packedGroup 6 0x4091409b8002026a041c001010500be001802e840f000c103431f80020c7a1cac00127250dfe000844a86fb000c451437b800637921bcc0030f190dce001861e86e3000c2554045800601121b1c00318610d8600189b286bf000c713435d8006130a0e1c003038502be00180ae86b7000c1af435780060d821aac0031d890d4e0018ca4869b0004221434b800210ca1a4c00311390d0600086928673000c1df43378006180a199c0032a310cb600189aa8653000c4fe432180064c8a18bc00307cd0c4e00183e4861f00041f042ff80020eba17ec00329650bee001915285f3000c98742f58006137a175c0031b810b9e001909a85c7000c88042dd80064afa16dc00319410b5e00190ce8597000c85d42bf8006326a15ac003215d0ace0018d8a855f000c61c42ad80062ea214fc00321ed0a6e0018cb88523000c722428980063242143c00114f10a160008a6a8503000c48542758006245a132c0031229098600187de84bf000c486425b8006252212cc0031b85093e0018cca849b000c47b42498006210a11ec003108908ee0008288846b000c2c4423180061b92115c0030b0d089e001858c8443000c17d421f8006213210dc003108d0836000820c839f00040e7400b8002002a0ddc0010375085600182fe8427000c17c421180020d72107c0010e65082e000872a8407000c40f41f580061b8a0f9c0030dc107c6001882083db000c41341e78fde0cb44758653034e350428e85a3087a107c48381e70bda17e42b9846308ee179c607823513d627220f3c0030b224dbc50691112b0d077e001843f11be10943f7865303be26ec5068507012e118a0efc003129e194c4d781df17c22524207863f24b9077e4a38cb1135e142c14d829903fe4a120eec00100061fbc32987ad00160fac00f89bb141a141c04b81d788c60004001800b0f5a0fac191804103ae076c410892d14020574726840283b71c6415741d780060c8c14585bf01260efa0c9cf3b0bbe064a0d7c889035d074e02f81cd06ae00620e6c1c500be11820e3c1c500be54f20e2c5670e3e0bd20cdc003033506bea3281630a2607a470841999a3e086477941938ada003cac58d1283170e841b741358bda495a093c56d0d72145409a81492162088410d87c70ed2049c0ee418580021b0411e838f0afd060600b8525009208f204ec7bf04661bc2035c47b0eba0a7c052806b013905e6292804908f105de28a8bd7028a05e42928177028905e63ae8cbf254e04fc2a3818d1a02030c68c4177841e034c06a876911f5051601b814482df125437c40ff8df603fc080416b80060554332829921c901e60018c470a4e17f406d8ca1113a01e20b2c6bb0df604043ae918882c307dc0ae8a5d216243fc04880fd0cf1052644486b9026a145483b90b0828b1ae428a819280371434094801a827f1d7428a86b905d504d635c856d2b1600dc3b481951d6609dc006410b9efa042a099c003088e037c486413187d604be8738120825b000c1af811082370ccc0ae91028223000c23181f5124a43d206bc7ad276e035a085c001000605f40058453028903fe3ae821481e70004001800b20f219e2077c0030546330441340e991120dd479d800f04fe0b3468f841b036a0b648b440df80020a2c07940d7858609e2066c5c109e9028e199815d1259025e0018755233901de259820a80bf033468c82e280a705ac06a4015802a09e2021c573092a01da00dc33f035d005e00081c6802b222413f82cd036a11e2008c27f0d76349a001c05f00031fa418780110f5a000c13c815b00020c6469a801d002a00443d6800304f20b0c3e8817d002e0f241d64015802205dc1d640018022005400083ac802b0c140084001800204841c0833680231fa43f3800304f21eb416180430f5a004409081b10a42000400d81311de604fc1f5828b02ee051c1e7853f01be0034001827902b606c46e78919121a194c8f981a48023006c0218011002a0fac09f80531d1e20d40f18cac80a7042c090401583621eb400a839300360a2c001827902b6025c6e78c5302dd00561c9801b008600545d980030022037437d87ad02ee051c13c831904720a2c40881b10a46056c0208dcf00a6247c48c8bf31c56260c30f890d1bb63fcc7778ba706c625540fa825f07da132c3cc401580221eb4145801b008605dc0a388110362148c000800304f2056c18c8239110220ec412831506aa0a8448f891912422fcc4a0890d18b60e4c32981a5093606c429187ad008203fc09a83fb0212143c05184c508ee121c24581211de617f400a80b912ba023a021c01103621eb400182790472000400d88810486111c85989ad0086051c15288330242360c76a83ea808708e40018279048642cc4d68c09101e01c460a81cb0a42000c13c90b3135a360c09080ef07d500460008011008501960e283d88087000c13c87ad0362111c06b82c30036010c1f5800304f2090c290806481af06c43d6800304f203a40a382c301ad03a6190801a81af090c291800304f2000400d816102ca01941f584d1024200041a0888118c204a484b80ef09d23bf2032c15b0516360c1ca401b80360482016c02d0485006e3f4801a80ab0b1c156956a805b0694002865b0309006e000801b10fe000c13c80110f5a01541218447005a051c1c08e1518f601940d289ad1bb5) (q (ReplayFast.packedGroup 6 0x214045876f0046048201dc0350fa21f3c0be800b00420f242d487ad007609cc1e983cb042e02bc4fd827902ba05544a0803f08a6048407c8235014e001a01fc3c90016021411c81bb0e1a01ac182403b806a1f3c3e6817d001600841e485a90f5a00ec00e824306f223ac50089fb1c9a25049eb867504f205542298305024203e411a90e7000d00ee00583c90f5a021411c870d069e280472693d704f20cac182403580420f240be87ad001600d411c834f140227ec4c3803b0d5e022c293803f026500ee0be80210792002c01a8239069e28144d48a031c56280472689fb0e1a16a43d68041002e14b401d827307a60d4c881827902aa015c12181331e620ecc29588971ac6252c036811f0c5613fc0ab40578376002c11c870d0792015c0d2806b878a061400040578daa05f41e4800b069e28144d489fb1282280c7158a01137a393438685a9236a319422980f91b96012e24f83e30fa607fa01dc00b0f5a00d411c817d00420f241a789fb0076149c099403b802e1eb40108035047200ec0d2800b0e1a05f41e4834f1402046c50289a913f625044c38e4d0b520104296876f08a603e46e58477050a126c01f815b0c2a3aa419a8774807f0aac090403b801605f41e4834f140239346548155137a280c715870d18ca376c8da8069074227ec4a080410a5a00ec3ea80f88077140401d403582fa002c01083c90b521eb4042801d088e037c29382f880430eb4025802104e6051c00587ad0472147c4fd8c4706aa1884229821b02420d942474021875a01ac02581cf00160f4c139814702fa1eb400b8035007e005c0a3804b039e01ac01a869f00160f4c139817d0f5a14b4229908504360d24124812107d60d9439a809d055a280450189fb140e393448e89cb115e008412184470e9e157c231894b1202356413c815b0d6219e415081ff051a08c40fc8a408043092439a821b06ca19f43c486d506524a9c0ef8020806b1e2400583d304e605f43d68041034a1a9401a8a0d142a31e445782b301fe504a01ac1a50d4a09e4005827302fa1eb40208453210a086c124812107d60d9439a80051eae00d401085a90ac2054a010c1c500be0d0488a830d00ba041402b8019092a124c010406b8096073c00583d304e6051c0be87ad0082005c22983ad00ee069405b803f941a31e400f837f03e20f2c1f582430df616a4035803e816f06941d68453039e09cc0a3817d001636ec12790850e6a0d9409083eb013a0d4c247409d8df60e6c00e40778ca601dc5078a0d142a26f463c88af232203fc231836b0eaa479498f407786c20d2405b8353055a24b45008155137a01da01fc75d145a1bc404e8233007d047636d8590816f1c5c38c86fb06c23d9412480b7023a118c39a841101fe0b5450384f3115e32f2025c1470f5a002c22983ad03ae012c11c82ff06321c34059813081ff0acc0d3851d083d02ce00583232a020e44090404b83ae0eb4229814702fa1eb40058041002e073433e80b307d603fc0f38243088e052c5078a0d1c9a31e44e3837f0566069c28e8315009610444a8816b0cf2048400b852d276e0dd413c830b0d62072c0ff82308297005c005817d028e114c1d687ad03ae073433e80b307d603fc0f3824302960d24124874f031507361d68453028e05f400580410a5a069432986a3039a007412180051f3240145078a0d0b7a16fc7268c79138e0dfc1598c0f0822012c0b58951211907360ee83eb075a114c0a3817d001601041df87190e2e07345068c79128e147409080410822324c1f5817d0016071c2d480bd039107361d0821b06ca0ef40e6851d033627ea0eec3ad08a6051c0be800b00820a2c00f8a0d06c2086c1a484d50352280419b891d0892055461341d7875a051c0be87ad0016005c0ee823905fe075c1048243088e01c41898d8e841308341d68453028e05f41438a0113f6311c10d824906ca1cd409082390016439c13c872d0c2a082418a83d91d76335a143c00b04721c340f88db91d960c542d1812106ea335c760830b01a600ac06a81e9174215cc00682871e9d075e11c83ad028e05f43d6800b07d6007c50690df040e075a0eec3ad08a6051c0be87ad0016005c0ee867d01660fac07f81e704860a645008e4d2b220f06195827885331eb400580170cfa03fc0f3824311d6111c020837f034e147420883c1141e283472692cb02aa0a646bd825a8783002c3d680170cfa03fc0f3824300820f0412441e78f121b541e389fb188e086c1b281cd03bf16a429384e481ff002c37d801d01fe1d742d48527014a1bc423b822b128e25145068a05043614641b291d281670cac05941dd8f5a002c02081a503ba0b7c0ef83bf048600147cc8a0d18f2079a1dfc2df07420efc1e3cdb91d96168c0e941df85be0e8400e81df077f27ec623821b06ca066c0e641df8016007402081210a3a076c38b871905be14b41de8a0f130e071c2d491b903be14621dec7170e3210441b080b6862723ac3868a0f141a28446d18e4d1c563cc46c3831280b71fbc50783610692118a001c00300b502a600180a8830f000c0c343bb800610521d7c0030969090600182408757000c25e426b800609aa0e4c0031875000600081c88747000c77b4397800612a203fc00100fd02de00180b6829f000c0a740c98006032207cc00101f1029e00080a68247) (ReplayFast.packedGroup 6 0x9cc11c870d01460f4c49681550a3e27ec6238a031c5604b4480804707d6272c135824306aa09e45008e4d0082358c5d38a9307fe01bc0d985fd0301011e1ad8369126e46ec0ec4035824200d433e804100161eb40a3801504e60f4c3c4802907d6008400b804704f2056c1a986fb003a1c0c3ae802b0de20e9c052813f21ae42a485881b30d3a05c403285490aae01e44798e3480cb02441a08dbf06ca24742b74047802e008400a804100161eb40a3827307a61e2401483eb006a18742968a7b003a090c22382ad125a144450189fb02aa28344e58941007617f429380db06921d3c02383ee807705e400b40358242051c00a804100161eb413983d30f1200a401a81a50ca60fac0108017005617f42938077007609e40ad835306ba596c38b80650b6a076c04f8a0f137a01168c884628077005c010804100161eb4139878900520fac01a802b0a4e17f40d28653032e011401d407787d6051c00585a3216214641a5872103c627ec39a87530eaa1bd44a0847705e900ee0cb80170042010400587ad04e60f4c3c4802907d600d401585270bfa0694329806f00da06cc213842b052200ea037c2ad2a0228041b28e4d063e03f4339406d80561bec036807507120c7c2a48413082e125c93a80cf011d01b636385150df64e5438c81970f12344c006806d0de2037427381db0c92244404f81171f720222036c3a705a1019628c80af140227ec146891d24b225041ab82a8808b155c2b6829b036610ac01dd261131209643aa8306805714940154035834a002c1e98273004218743d68041002e14b400e8243000a028c4968511181a048c0aa8939137628342be811c8057012402f82190aed00a6145801f06d224e45068459238608f418184db045a056c0ae822e804b005c2928375247601240c1817f001a194410280d48037151408940158742051c010861d0f5a002c02080170a5a006c00e8243014614444ed8a0d002a08e40388029040e1e5c29282d708ba243c02290b3135a30240834015802e14b43d680410042187400582430a22283400e80a3088e00942fe852701b60d24002874f002a0cac13c815b2b2224b402b89ad066a0a344a083c305e900960108889002e14b43d680410c3a002c1218511141a26ec00e80a3088e1494012802b07d60cac13c815b2b2224b44d68bf3062a30245018d4101e2128411881cb2b3e0482015c8890f5a002c1918015125a17b40ad925704f23c640904025848606940de8591026a06ca00dc14700421eb400b801b05fe009401a8121001608e4386812f04f2056c496831500820dd466b830b03c600ac01d849b050a01740628ba080771c3449683350a4e028c20f84110076456402bd03b050100ee2fe870d0fb619d44d689af188e276c1a48110806b149402482191742003416792ae804b002c3d68147003608e417f80210082005c1f583450516564c00f8a01141a081c09080250a4e38bc1328ba704a9009629282190d55006e36a80210f5a005c444803500ae17f401d801507d6006c13c812702b604840d9867d0f120dd4213803300f20aec4798cfc80371d74444827f0d761bb43e3801b1a3100563d6800b064654040908025002900ee3ae88890016010437d8165029209e40ad803b07d628b4378816321ae094c3ae867d0f121b5434e8171084e068403c88f280af00843d6800b002e01941f5832300ae24b40ad83c080af1d7400586fb02ca1bcc13c81cb14d2009448c8c371c7100d600b80210f5a069401a805707d601941d0806d04f2376c4d68c47184a38bc15f809706dd01b600b80210f5a22240d2803500ae0fac03285fd04fe01bc68c8129067e0f74035c2cd0241019629281d280af002c32980410516007c19188b1137628344968a012322025c0aa82650a521cc201ac1a50ca61b5401087ad0016005c37d87190e2e015c2fe8527006a01ac037827902b6019413a80af128a048418a81150469019613c815b0a4e17f40058041051a04841ba806500da13b42128335074628044fd891d24b225041ab8dbe80cb2224858827d067a0192037c5270ca6008413f8f3b0366498439a812106ea06ba035c5270bfa002c38b87190df6069432980410b4620742da81db084a23b4035827902b601b42768df504c101b613c81a500820f7c217806d036645444d68427097d01b6444856d24ae1454037958b1e9604a4689803708fe2e52035c5270bfa194c0cb8f3b084e06cc4c4842b24c208dc03e8258806b149c2fe86530f5a002c02083eb006a0a2c8ab85b525261d4c244405780161c5c38c8653004218743d680170a5a14940e983eb0516007c4dd8a0d2322025c035827902b629a40128a351232116402b825f0a9a1a22035c00b0f5a005c010852503a60fac00f89bb141a025c329919112b60c8c14587170e321bec30e852d04fe3cec0d992a508561cd434483b928ca13cc289841900ae28d419c86710122113c2ab854880af002c3d683eb0516010423482e501ca246461b825f23fa14a409e84488077056c00f8a35004a23d450685b5047a0a240ed902d08c500d63d6800b00820fac1a3828b146a28044fd815504ca30dc29583ae804305f40058021079216a43d68035007600fc1bc8a0113f624744a082430f9e05f400583c90b520104229812101f208d405383eb184e02ec0ae819e807f)))) (q (q (ReplayFast.packedGroup 6 0x88c0e58231000e47f2044c02904e6002411c87ad0016147c50189cb08da0b9a025c00b00520f4c139800904721eb428f8a07115e0d9c5018e2b14022474386804105c60ed43cf873b01ce12943ac402f9a463b1c31c86330a91008e0148273001208e43d6800b0a3e27ec61b8a01003e19f41aa82e904f21c340098147079201042938133056a1dbc7038023070a435c08d82850df2126c0e584b107d60a2c8fe814304c9004e41e83ad001208e4010801308521abc01783eb024200a4139800904721eb4005851f13f6311c00b856d107a08ec00f867d05d20aec1b2841d071238bc2a184a6805f00a4139800904721eb4005851f140e22bc386883d075a004c1b4934f0f22470a00fc1210f5a00a413982c10012022c04983c90a4e0c140d280090472002c01483d304e601043d6801f07161c341aa851f06420d7c13c8a01137604dc881809b0e6a094200fc0930792149c18281a5001208e4005802907a609cc3d683eb0516007c49c898513760d9c0178a01123a0994151865d0cbe11240558c2c805f0c140d280090472002c01483d304e6010404987ad07920b2c15683cb07461c4c017841f08222acc23188970862197c342402f900603dc075841e805300a404b80d7024100a604b812100120bfc014827900161eb4017808907d6007c4dd89df048608e40d2808b060a09a40b88a48805f02740be8009024208e4005809f079216a41a78a0113f628147268941135203e48b68d4f0016002411c870d002e14b43d68279063242cc7f9802f0095027e005800904721c3404b8121013a1eb40a383ad08a600a413c90e701660faa04ec17d0016024c1e481a50012025c11c87ad0ca60d3c17689fb052e0c14293825e812f025c04e82a50041027618281a5012e002411c87ad002e0084045809d07d60224090409d80161c3432983c900820a2c00f83231376149c02b8265053e09840ae8a0107f60dc449181ed0546168c1728091083e15242b681b301ee4a9204bc3ad001208e400983010656024e00482fe8113277c053405ba55e1cb4015804983c607f201acab307f100ae0248219001900962d7820313f6250411a40098012068c004812101ae0092014c2c30f59009600487ad0a7a00ac0148024805700243d6853d004a002409082bd10e606b2012c05b0f5a00241608273058609e40d2814700164fec0908653005606cc21386a3006a090c0de84c91376009400f83ea806b002415e8889024209fc0da87ad0016344c01a801f07d60dd4044871f035d00d621586a3002e04844c289bb21d233342928171033100ae00b87ad00120b041398889058609e413f80410016048415e8193001e3cec2b686c7006a090c1f5828b064600ac16c85a30a4a106c29385fd06ca0792015c009057a2224090827f036a00aa044c3750401016e9fd814702fa114c0d487ad00120b0413982c304f20694020800b0242005c329805b0d4610ac4bc82910eaa022463c80ff08c502264dd8a0d199a086c0b8838280b7194c29682c104e60104005808907d6016c121801d1f32283463c8241052a0dfa044c6530516007c19183371346283410d824d04aa13544a68a010732393448e8d6302aa19e4153809303b5016e1d08653038e16a4293819b13f603fc28c805b052a099203ec769273901961fe8248808f31e44e3820303e6168c056403b821606c2018c0d323a5005638484110b66080a004c021002a00c4004830480630eb400ac021002a00c4004c87100120482018c00b00760f4c00a8085003a111c12187ad01be008443883c90082005c0d2804704f2019434f86a3036614542b68c691a96191c79c85a303ee09ec3e387350061019600a808500ca01de1f5806d814e0482032c00b0f5a007c4dd801500420214223801d034a011c13c803b07a6090c06f83c9002e01940d985790a4e10ac14f8057188a0ffc0aa844880cb021400e88710792002c36385150ada39fc6a586470a4e168c09989fb03d9011e04280df0792056c352852700ad00ee00a802100531d0c0904015802a1e24009869f028e00843d6800b0082005c023827307a600a41f58121007609e40ad86b1036615b40bb85fd00ca007422382ad140227ec726891d188e250433c8dbf076e0382032c5150ada2f5c3ae8cbf254e04fc0c68d011a3205142a380c28077010400587ad008e09cc3c483d300520fac0108a7b007600742fe8f1f2a01011e01080170656222413c81270d6206ca018c1ed01de28045018093123a272c150819f181d00ae8b4868c802b048401080170026069435181b30ada1a9413c869f028e1eb4005801507d600d413983d300560074121800502460ab46068a0113f6393448e8c4702c2092472f84d300620a3405f402b80160f4c13987ad028e09e42b6801507d606943c480410056149c2fe807700da0ab4a808a0113f6281c1b58e4d123a261c15a8c47115e04340b0890f096602240588eee806b15b407440158a2a1e240058041003e283401482731112003c79d82cd0e6a092411e85ed06ca106c3234013828e005401a82ff002e1eb4010827300160f4c11c870d125a055428f8a011c9a27ec6238a031c5604b403780a313962404023826b04860fac009806480df01042b681ef0365004e2d185252162004c2fe852709d6078c39a906280cb005c010800b0f5a) (ReplayFast.packedGroup 6 0x12ec241911c803f048400581a527f6003c0cb8017005a06c400f827307d6008c1c980350bda017c0848039025601742d188f919b225aa02ec0bf043215cc2b584952aea213c02e92e50019017e28a86c700be168c0fe834d0e4209ec6d7405f817e08642b9856b092a01740068183056d017605f810f00ce15a201ac00b00820694329814727f642149a19339141e1c6438b85c3130e0c5c20881b7213d00b600580410362051c13983eb06d20c7432983970b5e148c8ed828f069a280450387530eaa25ec457807508be118c22488e903b6101407985350a76031405a91d4805304641b1401f8082002c007827307d6051c1b4831d034a194c9fd817d003e09e4352965b06ba1004866811f058a24ec49c83631c9a31e4b0d85748047002c0a393fb003a00149a7401f8082002c0cb83eb04e6051c0be81cf06d20c743298789023e114c0d4824f26864ce40a78a13142a1bec2578719083e26a4457891112e218b41d884f304a6099c3e48063045a1a7c4bc8504801f007c444800f0046005c09080c101960dd4acf8cd707aa0f5c04380a101d9008e060888909ee03aa007c03507d6005c00782790016051c2fe81a50d4a06c429185af0ca64fec1c984d9004638f4218802901560a044df90ab089100a61b6887702e9008e0058041034a051c2fe93fb0b5e136429186530ea61d54055831704be0cb44c889ad081a0abc4cb839e801f01040058035002e06c429185af07d6007c44481a50ca6051c9fd806b04fe17f44ff81210366008c0da800f07261cd468984d9048600b426e828f12ee27ec44f803d03da01bc1928424803f002c02080350742051c9fd817d003e0b7c0608017036202344bb89fb1b42069c38c8f7d0051007e01a81a527f60fac00b800b028e0e840be81b10a4617cc3c48f7d0192007a02bc00b028e4fec12180052009007e0058041028e05f42f985a90ca606a4293801f0536261c1328eed264a0a3c21788971ac625bc12a8505049e330c6d4403580be00d4090803f8032030444480cb013100d6090804107d6005c0d8805f034a194c0a393fb0196020c121801d000a00fc13c86a507261484057860100ba26ec01a8d80807f010406583eb036209fc1c985212632015c0d9869f018637ec44480cb04fe06d4056803f0019030e79d800f1112032c13f81b501ce00bc299841b21da037c60380d724ee555c320846a8107032c073802f111203bc2dd80a904fe012a02fc0410016051c0d2817d0106005c0d885b90a2e0304061805f01f6031a061c00b034a090c00e800506f2397c501836513960c2c0e583328107005c1f58041001605f40d885b907420694329814727f63df422985210a2e03a413284591cb20b841bd4049a55e020a00cc01901860122058c0e501e200ac61481fd01620b3a07dc365049d03e60658cd081ef45ac0f940d381a61ae49b181ab2c5610dc06a40e586ee07a40724007848a001a078c359000d03be0e080068027004c09d40ed8452001a075c2b1000d03a6009817a81cf05cc00340e5a306001a070cc75000d037e169800681af23f400340cf8026231a065c2c7000d031e5d68006818b004c0af40c38686001a060c33b000d02fe1648006803307f400c404980be012400cc019000d02de37d813f0201006602f8018809301241884019803200ac246879281670874058c77109262932054cd131a321f1202bc653015e180402e89bb19a64bd40b881bf029a015c610828f135a3024054405d935e2fd402e40af8ca638f4218842f00ba26ec50692f5195e087a02ec9af138e096c33981f3051e1302025c007005e222413b827d015a07f402e84350b760f34006848508e6012c0508168815b150c2a840ab851e112201fc02f007e12142b9403f800e00fc16940a5a73e001a051c4670ae603ec781409b9a9e026a04fc4110912167a04dc00710ea026a04ec3f5000d026e1638381155e0a0c77d406f8b6a01ba04bcc71000d024e00382c702e60f442a285430f0902461dc809100ba56a40f08569001902461dc80c72b06032a047c007047e4e7a03ec6b9197e063403e8feb086e02242a28569027e15ac04781031a3100de0038247011200dc0ca939e8113317c003405580aa001a03ac0bb0b620c6c8d7401588ba0052037c32703d901666448006809701d42a18e2908e500fe050856a805f001c44482c700b204a42a08ee70b563bca00fc013003d00a600991db01da4762011c00702e6222416381b50df6040468987c48043124c278401f8b52030200bc7eb000d004e149800780521eb413982c1000e0482004c73b0891001e00981470792002411c800b005209cc3d68041003e1c3428f8a01140624744e580230f9a001c01f8243014e0fac6b483a90e6a092a003c00b00520f4c3d68273001208e428f8a01123a008c3e882a301221f34726870d0042005c0098147003e19cc1fd8007071600bc053400780461f340148273001208e43d6800b0a3e2804726870d0ce60fec009814700420f4c48e87d105460244150815d02aa053400f867d06aa0ba413c801707d6001c3b78e07005e0e1486b836506a21be2003c00b00520f4c139800904721eb428f8a07115e0fac1b389fb186e004c0a383c904222804726870d0ce60fec0488a031396008400b82430416012c12980890e76118c03785492162)) (q (ReplayFast.packedGroup 6 0xc6402d8735174200c417140238016001400b802704e606c40a3870d02fa008c6d0401f800a010400580170362051c00c8279003e00a4017c3ad00c1007e002800b07d6051c00c801f04f100a600b8027828e0eb4090800d0742009c05980a4804f0014005804103621484386817d1efa114c2dc8da101d2398c502401f84e60da418e82c506f9006e059800c80330484009c0890019004633e800d8006002c00282ff07920694329870d01160c14293801703620e4c2d783bb04060b745008a03080a39344c389bd00d2308461981390891001611c80038242002c00b81b1000a16bc0088003036604242ad8e9512f62804101400380220034002809d0016000c04486b904e6005c0d885af04062804502897b130e26a46d583fb003e1454027827105ee051a008c00b001a09cc00b8003003a29ec03f8279016e06cc084800b00821ac400b801d00fe187438b81b1000a16bc3c48393058a00cc74a84fb12fa076c4af8026801b002c0068017036200142d78203140225ec0058017036200142d7800300aa04241c98e94801b002c00b800300aa04240d98013028e1c0c0d880050b5e19f43c483ad0ab636ac03c8976800b04840058017072600bc30e801104e60f240a381b10f12001413c80190486007400681b30212138401986b1010217044da8bf312c2280c22b962500ba25c2006c00b00820064121801104e6001413c82c50792051c00b839303620eb4014840d001a006c50089fb140e25ec62388af22f208f412e826c8037002c00b83c9028e0044139800307260eb4017800504f20b1400c801b07d6145435c802907f609c421c841d086e00740f88315061a1674029400d802200bc002851500061ae401483fb04e2108400b81b1080a0064223801d048614841e483ad072609cc0a3836b001a280450189fb130e09944e582db0aaa2104224814103e900a60058041002e0f240a3801104e60e4c1d681b10a42001413c82c50032006c223801d048600a401a80371402281c4bd88af22f200f412e8410806f002c020962505d60ae420840358abe08f45078e4d04ca19e40a880ce80530064223801d0022001413c82730792051c00b8393036214841b5800d140227ec726897b05b619e46d5846302b20172006c00b00820d9400b83c9028e0044139800307260eb40d8800504f20b1400c801b07d60074121962503e20ae42c08315098e11bc186859d010e034c0c7800c8037002c020801d048606c4290830906d24d3c5008a0313f6281c3a7897b1ef6311c4579179007a027a00cc00b002209cc017800504f2005c00183930362006403e83eb0366042418e86b100361bec68c92df005a070c06e8a010cae39344bd8e030975006e0d980030eba1bc411f90d70036002c020861d0792051c00b81b1000629ec00c827907d61ac418e836900524b7c01681c3140227ec50387cd0fb205644bd8c47115e101c14482568053002c02086b1058a000c3ae80a3091a124c3c486fb0e2e1bcc048856b0b4614640148a0103b6391c013402f80160f240088273002e06c40be807f0b720de4011c9fb140a311c4d4800b036205f42dc814708a600ec7be83a5049d004609080170006032c0088889007e00bc07393b7009609e40da80a900aa13842d180928023002c1e48147002e06c4001817d0b72008c0d981090aca00e400882790d6209bc121808f0df636845008e4d12f601ea011c017006e000a002c089000704840058003004621c400b8085003a06941e481b10b5e04940028305006a1b1c28a8e7f1a9601ca01ac3c9036209cc0d28243003a09e403b800b00821a942d78527063a07b45008a0313f639344de8f7b12820dcc7988d71253e061a011c00b000a09cc0018085003a0f240be85a901c6268c00fc4530ab1003e020800f003e11f437480bb085a085200fc22705e608c2007c28f05e2112423e8226800b000c02c81208007002c020800f04e6005c0a380050bfa06c42d7801f05be4fec00180f501b601941978331141a1c5c21f894711be02f415740038016003c0a380050bfa005c0d885af00ae1b54293801f05be09cc0d2865327f61d4c3aa839302da136422884551dde237c4b686810006033450684811c5e13ac38c8034800b06949fd8147001e005c139801f008a090c00e8005008e06c4290865307260a6c026802308c5013600581b10a420a6c00e82430ca62594026805d06f22804501897b139603dc6d5405d801601042e085c3083d0136005801d048609cc3299625065e280c4fd81231396311c0fd81f30b22464c0794023801608941b580ad0045011e0d885210ca63df40264045803201fa01ac041001616bc291858108c628044fd81db12f6250404a853b033a08aa014c00b066200a2011ce5f008e283200fc00b0082003c13981a50ca6051c9fd83eb06d2007c13c86a52cb60d7401185fd1c5e4d0c99c8a0f0e2e16d44de841f0089008e00f8279001e008c00b81b0805b002ca7792de8047002c0208521034a1a943298147019a09cc1ae83eb00461b549fd802d069a23e43a98a0313f611541b9896d09661124241840507e100b60058041034a1a943298147019a0d74b2d85c3083e00b43008462805b010400581a50d4a194c0a380cd2cb6170c20889630a42008c36a93fb210a00d45078a0d0a6239344de906f2322) (q (ReplayFast.packedGroup 5 0x2600880050036000c009800b002e003c0d885af06f228047268d4903660024003c0070241002600280110026003400d80190016005c020800f036216bc1bc8a011c9a35240d98523088e35c416e92cb080a002409080a7093a0fac13c805102a215c42a98024801f000c009800d001e0c6400f8428801f004400980050016006400d800d003a09cc22380090f9e1f4400a81b30242029c1f581b9063a00b450189fb0812272c61b8941001e3dec0e882791e3e084a007c0050082002c00b801900361cec39e8463063a107c2da80bb001e088200ac0110026003400d80050016006400e82730a5a1cec22384450242029c24e83eb04f206e418e802d04c628045018a071c9a38ac4578db3094a3f3416291052121002600580190036004400b8447002a06cc29380211402393413292cb1e6204e41ff800500361cf40044021800a002c0088013003a09cc0dc8076802b004c006801b003200140058041002a28047268f31140e22bc5018e2b003a09cc39e873b0242127413c82c500a2098c6d98463220a129420f4015800a000c00880410016005c00d801d04e61cf439d8d4105fa16d41978014803f1274090401d8242016400940178792004e09080110006006c002800b008200741398447028e01c400b81b1075a004c13c831904c63c6c06682e3095a0dac19783310c021d6200ec0f900220fac22380170362000c00880050016010400d8019028e01c41d6852124da081c8dd829d1402280c13289cb05de07d200dc0110485006600e8011801a000c00c801b00220084a64801f1c0e059c21c8188803f002c002800d0006006c00f878b04e6006413c802106ca00441c58e2306fa0c541c7838d0ede0f2406881910de60c441ca80d88043000c006801b003e1e2c008876f0091007e006800500161c3400d83c90022005c0d885af040627ec4a0876f0242000c0be83c91bfe06ec0e480b901c10046001800d0016001400883eb003620f43868019063209e436a801f0f1609cc0dc831d2662280c5038e2b115e36cc26782c506ce1a9a00fc01b0242000c006876f061e37dc42980970375006e002800b003600840d98017036216bc17d401b801a001400580210366007c00c8279004602c4139802906ca005c0d882fb0b46006c20e8e2300560df418a803080430014020800b002e06c40108147003200bc13c4021800a002c00f801904f2005c0138273004600a41b280211c460df418a8031015a0e740f181eb03fa010a018c00d0ee600340018a2d03d23b0c0b786f901aa12345ef820e804300341c3841d015a10e43b88509004100a6001800d000a002c00c827904c6) (ReplayFast.packedGroup 2 0x13002201b40908003002600140058019001a006c00b801107d6001c2238429000206cc004809b04e60c740dc802d0246280c1ff81d513960eaa003c0030026001c009801100da0064002800b0026003400483eb003a09cc998801f04f1))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476098 : (runProg 6 (evenMask 217) (s2476098,get4 s2476098 0) p2476098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h11 h12 h43 h50 h58 h60 h64 h122 h125 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2476098 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3096,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1069 6),Z3876,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1698,(R u43 Z2399 43)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3306,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1210,Z3981,Z1210,Z1210⟩,(R Z1875 u5 5),Z2600⟩,⟨⟨(R u70 Z676 70),Z3519,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1454,(R Z4072 u27 27),Z1454,Z1454⟩,Z2028,Z2757⟩,⟨⟨Z928,Z3715,Z928,Z928⟩,⟨Z1567,Z4161,Z1567,Z1567⟩,Z2283,Z2855⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3180 u58 58) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1103 70),Z3902,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,Z2437⟩,⟨⟨(R Z469 u76 76),Z3325,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R Z1291 u58 58),Z3999,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1914 6),(R u50 Z2648 50)⟩,⟨⟨(R Z763 u15 15),Z3569,(R Z763 u15 15),(R Z763 u15 15)⟩,⟨Z1487,Z4090,Z1487,Z1487⟩,(R u57 (R u43 Z2067 43) 57),Z2783⟩,⟨⟨Z973,Z3758,Z973,Z973⟩,Z1587,(R (R Z2328 u105 105) u125 125),Z2886⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3231,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u71 Z1144 71),Z3922,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1797 u107 107),Z2474⟩,⟨⟨(R (R (R Z606 u5 5) u9 9) u15 15),Z3382,(R (R (R Z606 u5 5) u9 9) u15 15),(R (R (R Z606 u5 5) u9 9) u15 15)⟩,⟨(R u12 Z1387 12),Z4034,(R u12 Z1387 12),(R u12 Z1387 12)⟩,(R u70 Z1950 70),Z2683⟩,⟨⟨(R u1 Z809 1),Z3620,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1511,(R Z4110 u60 60),Z1511,Z1511⟩,(R u122 Z2157 122),Z2812⟩,⟨⟨Z999,Z3791,Z999,Z999⟩,Z1621,Z2346,Z2907⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3263 u123 123) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1178,Z3942,Z1178,Z1178⟩,Z1832,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z638 6),Z3452,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1429,Z4052,Z1429,Z1429⟩,(R u71 Z1993 71),Z2721⟩,⟨⟨Z872,Z3658,Z872,Z872⟩,⟨Z1532,Z4138,Z1532,Z1532⟩,(R u43 (R u12 Z2230 12) 43),Z2835⟩,⟨⟨Z1037,Z3830,Z1037,Z1037⟩,(R u1 Z1644 1),Z2369,(R u122 (R u121 Z2973 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3110 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u6 Z1076 6),Z3880,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u50 Z1705 50),Z2412⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3310,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1215,(R Z3985 u27 27),Z1215,Z1215⟩,Z1883,Z2618⟩,⟨⟨(R u71 Z714 71),Z3525,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1468,(R Z4076 u27 27),Z1468,Z1468⟩,Z2042,Z2761⟩,⟨⟨Z935,Z3721,Z935,Z935⟩,⟨Z1572,(R Z4165 u60 60),Z1572,Z1572⟩,Z2299,Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u7 Z1116 7),Z3908,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1752,(R Z2458 u64 64)⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3333,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,⟨(R Z1295 u58 58),Z4005,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1921 6),Z2654⟩,⟨⟨Z781,Z3593,Z781,Z781⟩,⟨Z1492,Z4096,Z1492,Z1492⟩,(R u57 (R u43 Z2078 43) 57),Z2794⟩,⟨⟨Z977,Z3762,Z977,Z977⟩,Z1593,Z2332,Z2892⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3235 u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u71 Z1152 71),Z3928,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1802,Z2483⟩,⟨⟨Z612,Z3388,Z612,Z612⟩,⟨Z1403,Z4039,Z1403,Z1403⟩,(R u7 Z1962 7),Z2693⟩,⟨⟨(R u65 Z830 65),Z3627,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1516,Z4115,Z1516,Z1516⟩,(R Z2165 u105 105),Z2817⟩,⟨⟨Z1003,Z3805,Z1003,Z1003⟩,Z1625,Z2356,Z2911⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3294,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1187,Z3952,Z1187,Z1187⟩,Z1842,(R u50 Z2548 50)⟩,⟨⟨(R u6 Z647 6),Z3491,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1434,Z4058,Z1434,Z1434⟩,(R u71 Z2000 71),Z2729⟩,⟨⟨(R Z894 u114 114),Z3666,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1538,Z4143,Z1538,Z1538⟩,(R u12 Z2238 12),Z2839⟩,⟨⟨Z1045,Z3835,Z1045,Z1045⟩,(R u1 Z1653 1),Z2380,(R u122 (R u121 Z2979 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3117 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1089 70),Z3884,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1720,Z2424⟩,⟨⟨Z421,Z3314,Z421,Z421⟩,⟨(R (R Z1237 u9 9) u27 27),Z3989,(R (R Z1237 u9 9) u27 27),(R (R Z1237 u9 9) u27 27)⟩,Z1890,Z2630⟩,⟨⟨(R u71 Z727 71),Z3546,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4081,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2049,(R u50 Z2766 50)⟩,⟨⟨Z945,Z3737,Z945,Z945⟩,Z1578,Z2304,Z2866⟩⟩,⟨⟨⟨Z141,Z3198,Z141,Z141⟩,⟨(R u7 Z1124 7),Z3912,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u43 Z1763 43),Z2463⟩,⟨⟨(R u12 (R u11 Z534 11) 12),Z3341,(R u12 (R u11 Z534 11) 12),(R u12 (R u11 Z534 11) 12)⟩,⟨Z1353,(R Z4009 u60 60),Z1353,Z1353⟩,(R u70 Z1935 70),(R u50 Z2663 50)⟩,⟨⟨(R Z791 u76 76),Z3610,(R Z791 u76 76),(R Z791 u76 76)⟩,⟨Z1497,Z4100,Z1497,Z1497⟩,Z2128,(R Z2804 u114 114)⟩,⟨⟨Z982,Z3778,Z982,Z982⟩,(R Z1611 u64 64),Z2336,Z2897⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3246,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1158,Z3932,Z1158,Z1158⟩,Z1822,Z2487⟩,⟨⟨Z619,Z3433,Z619,Z619⟩,⟨Z1410,Z4044,Z1410,Z1410⟩,(R u7 Z1971 7),(R Z2697 u114 114)⟩,⟨⟨(R u50 Z849 50),Z3641,(R u50 Z849 50),(R u50 Z849 50)⟩,⟨Z1520,(R Z4120 u60 60),Z1520,Z1520⟩,(R u43 (R u11 Z2188 11) 43),Z2821⟩,⟨⟨Z1013,Z3817,Z1013,Z1013⟩,Z1632,Z2360,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3298,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1193,Z3962,Z1193,Z1193⟩,Z1849,(R u50 Z2560 50)⟩,⟨⟨(R u6 Z653 6),Z3505,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1440,Z4062,Z1440,Z1440⟩,Z2005,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z898,Z3690,Z898,Z898⟩,⟨(R (R Z1559 u15 15) u27 27),Z4153,(R (R Z1559 u15 15) u27 27),(R (R Z1559 u15 15) u27 27)⟩,Z2263,Z2844⟩,⟨⟨(R Z1054 u69 69),Z3841,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1661,Z2384,(R u57 (R u43 Z3011 43) 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3124 57),Z35,Z35⟩,⟨(R u70 Z1097 70),Z3898,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1742 u114 114),(R Z2433 u107 107)⟩,⟨⟨Z440,Z3318,Z440,Z440⟩,⟨Z1274,Z3993,Z1274,Z1274⟩,(R Z1901 u69 69),(R Z2643 u113 113)⟩,⟨⟨(R u12 Z751 12),Z3563,(R u12 Z751 12),(R u12 Z751 12)⟩,⟨Z1483,Z4086,Z1483,Z1483⟩,Z2060,(R u50 Z2771 50)⟩,⟨⟨Z952,Z3749,Z952,Z952⟩,Z1583,(R (R Z2323 u105 105) u125 125),Z2882⟩⟩,⟨⟨⟨(R Z189 u76 76),(R u122 Z3203 122),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1130 7),Z3916,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1778,Z2467⟩,⟨⟨Z580,Z3375,Z580,Z580⟩,⟨(R (R Z1373 u75 75) u123 123),Z4013,(R (R Z1373 u75 75) u123 123),(R (R Z1373 u75 75) u123 123)⟩,(R u70 Z1944 70),Z2679⟩,⟨⟨(R u1 Z800 1),Z3615,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1506,Z4105,Z1506,Z1506⟩,(R Z2141 u58 58),Z2808⟩,⟨⟨Z992,Z3784,Z992,Z992⟩,Z1616,Z2341,Z2902⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3259 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1170,Z3936,Z1170,Z1170⟩,Z1828,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R Z628 u69 69),Z3441,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1422 u76 76),(R Z4048 u27 27),(R Z1422 u76 76),(R Z1422 u76 76)⟩,(R u7 Z1977 7),Z2704⟩,⟨⟨(R u50 Z858 50),Z3652,(R u50 Z858 50),(R u50 Z858 50)⟩,⟨Z1526,Z4134,Z1526,Z1526⟩,(R u43 Z2224 43),Z2831⟩,⟨⟨(R Z1027 u5 5),Z3826,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,Z2365,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3302,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1200,Z3972,Z1200,Z1200⟩,Z1860,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u70 Z667 70),Z3512,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1450,(R Z4066 u27 27),Z1450,Z1450⟩,Z2019,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3708,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,⟨Z1563,Z4157,Z1563,Z1563⟩,(R (R Z2273 u76 76) u107 107),Z2849⟩,⟨⟨(R u6 Z1060 6),Z3868,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1687 u105 105) u113 113),Z2390,(R u122 Z3091 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3098,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u6 Z1071 6),Z3877,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u50 Z1699 50),(R Z2406 u15 15)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3307,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1212,Z3982,Z1212,Z1212⟩,(R Z1876 u5 5),Z2606⟩,⟨⟨(R u70 Z677 70),Z3521,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1456,(R Z4073 u27 27),Z1456,Z1456⟩,Z2033,(R u50 Z2758 50)⟩,⟨⟨Z929,Z3716,Z929,Z929⟩,⟨Z1569,(R Z4162 u60 60),Z1569,Z1569⟩,Z2287,Z2856⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3181 u58 58) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1105,Z3905,Z1105,Z1105⟩,(R u43 Z1748 43),Z2444⟩,⟨⟨(R Z473 u76 76),Z3327,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R Z1292 u58 58),Z4000,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1915 6),(R u50 Z2650 50)⟩,⟨⟨Z768,Z3570,Z768,Z768⟩,⟨Z1488,Z4091,Z1488,Z1488⟩,(R u57 Z2070 57),Z2787⟩,⟨⟨Z974,Z3759,Z974,Z974⟩,Z1589,Z2329,Z2887⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3232 u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u71 Z1146 71),Z3923,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1798 u107 107),Z2476⟩,⟨⟨Z607,Z3384,Z607,Z607⟩,⟨(R u12 Z1389 12),Z4035,(R u12 Z1389 12),(R u12 Z1389 12)⟩,(R u70 Z1951 70),Z2690⟩,⟨⟨(R u1 Z811 1),Z3621,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1512,Z4111,Z1512,Z1512⟩,(R u122 Z2160 122),Z2813⟩,⟨⟨Z1000,Z3800,Z1000,Z1000⟩,Z1622,Z2348,Z2908⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3291,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1181,Z3946,Z1181,Z1181⟩,Z1834,(R u50 Z2544 50)⟩,⟨⟨(R u6 Z641 6),Z3458,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1430,Z4054,Z1430,Z1430⟩,(R u71 Z1994 71),Z2722⟩,⟨⟨Z873,Z3661,Z873,Z873⟩,⟨Z1533,Z4139,Z1533,Z1533⟩,(R u43 (R u12 Z2232 12) 43),Z2836⟩,⟨⟨Z1039,Z3831,Z1039,Z1039⟩,(R u1 Z1647 1),Z2371,(R u122 (R u121 Z2975 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3111 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u6 Z1077 6),Z3881,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u50 Z1707 50),Z2416⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3311,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u57 Z1223 57),(R Z3986 u27 27),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1884,Z2620⟩,⟨⟨(R u71 Z720 71),Z3531,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4077,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2043,Z2762⟩,⟨⟨Z937,Z3722,Z937,Z937⟩,⟨Z1573,(R Z4166 u60 60),Z1573,Z1573⟩,Z2300,Z2862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u122 Z3195 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1118 7),(R Z3909 u27 27),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u43 Z1754 43),(R Z2459 u64 64)⟩,⟨⟨(R u12 (R u11 Z531 11) 12),Z3335,(R u12 (R u11 Z531 11) 12),(R u12 (R u11 Z531 11) 12)⟩,⟨(R u122 Z1308 122),Z4006,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R u6 Z1923 6),Z2657⟩,⟨⟨(R Z786 u76 76),Z3596,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1493,Z4097,Z1493,Z1493⟩,(R u57 Z2081 57),(R Z2800 u114 114)⟩,⟨⟨Z978,Z3763,Z978,Z978⟩,Z1608,Z2333,Z2894⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3236 u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1153 71),Z3929,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1810,Z2484⟩,⟨⟨Z613,Z3390,Z613,Z613⟩,⟨Z1405,Z4040,Z1405,Z1405⟩,(R u7 Z1965 7),(R Z2694 u114 114)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3632,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1517,Z4117,Z1517,Z1517⟩,(R u43 Z2175 43),Z2818⟩,⟨⟨Z1004,Z3806,Z1004,Z1004⟩,Z1626,Z2357,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3295,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1189,Z3954,Z1189,Z1189⟩,Z1846,(R u50 Z2553 50)⟩,⟨⟨(R u6 Z648 6),Z3495,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1436,Z4059,Z1436,Z1436⟩,(R u71 Z2002 71),Z2730⟩,⟨⟨(R Z895 u114 114),Z3668,(R Z895 u114 114),(R Z895 u114 114)⟩,⟨Z1543,(R Z4144 u60 60),Z1543,Z1543⟩,(R u12 Z2241 12),Z2840⟩,⟨⟨Z1048,Z3837,Z1048,Z1048⟩,(R u1 Z1655 1),Z2381,(R u122 (R u121 Z2982 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z3118 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1091 70),Z3885,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1721,(R Z2429 u107 107)⟩,⟨⟨(R u12 Z433 12),Z3315,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨Z1269,Z3990,Z1269,Z1269⟩,Z1892,Z2639⟩,⟨⟨(R u71 Z732 71),Z3550,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4082,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2051,Z2767⟩,⟨⟨Z947,Z3739,Z947,Z947⟩,Z1579,Z2306,Z2869⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3200,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1126 7),Z3913,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1769 u3 3),Z2464⟩,⟨⟨(R u12 Z539 12),Z3352,(R u12 Z539 12),(R u12 Z539 12)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4010 u60 60),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1938 70),Z2666⟩,⟨⟨Z792,Z3611,Z792,Z792⟩,⟨Z1499,Z4101,Z1499,Z1499⟩,Z2135,(R Z2805 u114 114)⟩,⟨⟨Z983,Z3780,Z983,Z983⟩,(R Z1612 u64 64),Z2337,Z2898⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3247,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1163,(R Z3933 u60 60),Z1163,Z1163⟩,Z1823,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z622,Z3434,Z622,Z622⟩,⟨Z1412,(R Z4045 u60 60),Z1412,Z1412⟩,(R u7 Z1973 7),(R Z2699 u114 114)⟩,⟨⟨Z850,Z3642,Z850,Z850⟩,⟨Z1522,Z4121,Z1522,Z1522⟩,(R u43 (R u11 Z2189 11) 43),Z2823⟩,⟨⟨Z1019,Z3823,Z1019,Z1019⟩,Z1634,Z2361,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3299,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1194,Z3964,Z1194,Z1194⟩,Z1850,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨Z656,Z3508,Z656,Z656⟩,⟨Z1442,(R Z4063 u27 27),Z1442,Z1442⟩,Z2011,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z902,Z3691,Z902,Z902⟩,⟨(R (R Z1560 u15 15) u27 27),Z4154,(R (R Z1560 u15 15) u27 27),(R (R Z1560 u15 15) u27 27)⟩,Z2266,Z2845⟩,⟨⟨(R Z1055 u69 69),Z3854,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1670 65),Z2385,(R u57 (R u43 Z3013 43) 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3158,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1099 70),Z3899,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1743 u114 114),(R Z2434 u107 107)⟩,⟨⟨(R Z446 u9 9),Z3319,(R Z446 u9 9),(R Z446 u9 9)⟩,⟨Z1275,Z3994,Z1275,Z1275⟩,Z1905,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u12 Z752 12),Z3564,(R u12 Z752 12),(R u12 Z752 12)⟩,⟨Z1484,(R Z4087 u60 60),Z1484,Z1484⟩,Z2061,Z2777⟩,⟨⟨Z955,Z3752,Z955,Z955⟩,Z1584,(R (R Z2325 u105 105) u125 125),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3208 u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1132,Z3917,Z1132,Z1132⟩,Z1784,Z2470⟩,⟨⟨Z590,Z3376,Z590,Z590⟩,⟨(R (R (R Z1374 u75 75) u89 89) u123 123),Z4014,(R (R (R Z1374 u75 75) u89 89) u123 123),(R (R (R Z1374 u75 75) u89 89) u123 123)⟩,(R u70 Z1946 70),Z2680⟩,⟨⟨(R u1 Z802 1),Z3616,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1508,Z4107,Z1508,Z1508⟩,(R Z2142 u58 58),Z2809⟩,⟨⟨Z994,Z3786,Z994,Z994⟩,Z1618,Z2342,Z2903⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3260 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1172,Z3937,Z1172,Z1172⟩,Z1829,(R u57 Z2499 57)⟩,⟨⟨(R Z631 u69 69),Z3443,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1425 u76 76),Z4049,(R Z1425 u76 76),(R Z1425 u76 76)⟩,(R u7 Z1978 7),Z2707⟩,⟨⟨(R u50 Z860 50),Z3653,(R u50 Z860 50),(R u50 Z860 50)⟩,⟨Z1528,Z4135,Z1528,Z1528⟩,(R u43 Z2225 43),Z2832⟩,⟨⟨Z1032,Z3827,Z1032,Z1032⟩,Z1638,Z2366,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z315,Z3303,Z315,Z315⟩,⟨Z1202,(R Z3974 u60 60),Z1202,Z1202⟩,Z1866,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u70 Z668 70),Z3514,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1451,(R Z4068 u27 27),Z1451,Z1451⟩,Z2022,Z2753⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3710,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,⟨Z1564,Z4158,Z1564,Z1564⟩,(R (R Z2274 u76 76) u107 107),Z2850⟩,⟨⟨(R u6 Z1063 6),Z3873,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1693,(R u43 Z2393 43),(R u122 Z3092 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3103 u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u6 Z1073 6),Z3878,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u50 Z1701 50),Z2410⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3308,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1213,Z3983,Z1213,Z1213⟩,Z1880,Z2615⟩,⟨⟨(R u70 Z679 70),Z3522,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1457,(R (R Z4074 u27 27) u60 60),Z1457,Z1457⟩,Z2034,(R u50 Z2759 50)⟩,⟨⟨Z931,Z3718,Z931,Z931⟩,⟨Z1570,Z4163,Z1570,Z1570⟩,Z2291,Z2857⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3182 u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1110,Z3906,Z1110,Z1110⟩,Z1749,Z2450⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3328,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,⟨(R Z1293 u58 58),Z4003,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1918 6),(R u50 Z2651 50)⟩,⟨⟨Z769,Z3589,Z769,Z769⟩,⟨Z1490,Z4093,Z1490,Z1490⟩,(R u57 Z2072 57),Z2788⟩,⟨⟨Z975,Z3760,Z975,Z975⟩,Z1590,Z2330,Z2890⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3233 u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u71 Z1148 71),Z3924,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1799,Z2479⟩,⟨⟨Z609,Z3385,Z609,Z609⟩,⟨(R u12 Z1392 12),Z4036,(R u12 Z1392 12),(R u12 Z1392 12)⟩,Z1952,Z2691⟩,⟨⟨(R u65 Z821 65),Z3623,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1513,Z4112,Z1513,Z1513⟩,Z2161,Z2814⟩,⟨⟨Z1001,Z3801,Z1001,Z1001⟩,Z1623,Z2351,Z2909⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3292,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨Z1184,Z3948,Z1184,Z1184⟩,Z1837,(R u50 Z2545 50)⟩,⟨⟨(R u6 Z642 6),Z3469,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1431,Z4055,Z1431,Z1431⟩,(R u71 Z1997 71),Z2725⟩,⟨⟨Z882,Z3663,Z882,Z882⟩,⟨Z1534,Z4141,Z1534,Z1534⟩,Z2234,Z2837⟩,⟨⟨Z1041,Z3832,Z1041,Z1041⟩,(R u1 Z1649 1),Z2377,(R u122 (R u121 Z2976 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3112 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,Z3882,Z1079,Z1079⟩,(R u50 Z1710 50),Z2418⟩,⟨⟨(R u65 Z399 65),Z3312,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1225 57),Z3987,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1886,Z2626⟩,⟨⟨(R u71 Z721 71),Z3540,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4078,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2045,(R u50 Z2764 50)⟩,⟨⟨Z939,Z3733,Z939,Z939⟩,⟨Z1575,Z4167,Z1575,Z1575⟩,Z2301,Z2863⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u122 Z3196 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1120 7),(R Z3910 u27 27),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u43 Z1757 43),(R Z2460 u64 64)⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3337,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,⟨(R u122 Z1313 122),Z4007,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u6 Z1924 6),(R u50 Z2659 50)⟩,⟨⟨(R Z787 u76 76),Z3598,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1494,Z4098,Z1494,Z1494⟩,Z2117,(R Z2801 u114 114)⟩,⟨⟨Z979,Z3775,Z979,Z979⟩,(R Z1609 u64 64),Z2334,Z2895⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3237,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1155 71),Z3930,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1811,Z2485⟩,⟨⟨Z616,Z3415,Z616,Z616⟩,⟨Z1406,Z4042,Z1406,Z1406⟩,(R u7 Z1967 7),(R Z2695 u114 114)⟩,⟨⟨Z845,Z3633,Z845,Z845⟩,⟨Z1518,Z4118,Z1518,Z1518⟩,(R u43 Z2181 43),Z2819⟩,⟨⟨Z1008,Z3808,Z1008,Z1008⟩,Z1627,Z2358,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3296,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1190,Z3956,Z1190,Z1190⟩,Z1847,(R u50 Z2554 50)⟩,⟨⟨(R u6 Z650 6),Z3500,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1438,(R Z4060 u60 60),Z1438,Z1438⟩,(R u71 Z2003 71),Z2736⟩,⟨⟨(R Z896 u114 114),Z3670,(R Z896 u114 114),(R Z896 u114 114)⟩,⟨Z1549,Z4145,Z1549,Z1549⟩,Z2260,Z2841⟩,⟨⟨(R Z1051 u69 69),Z3839,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1656 1),Z2382,(R u122 (R Z2998 u114 114) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z3122 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1093 70),Z3886,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1724,(R Z2430 u107 107)⟩,⟨⟨(R u12 Z434 12),Z3316,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨Z1270,Z3991,Z1270,Z1270⟩,Z1895,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z735 u75 75),Z3553,(R Z735 u75 75),(R Z735 u75 75)⟩,⟨Z1481,Z4084,Z1481,Z1481⟩,Z2054,Z2768⟩,⟨⟨Z949,Z3741,Z949,Z949⟩,Z1581,Z2311,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R u122 Z3201 122),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u7 Z1127 7),Z3914,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1773,Z2465⟩,⟨⟨(R u12 Z543 12),Z3372,(R u12 Z543 12),(R u12 Z543 12)⟩,⟨(R (R (R Z1371 u75 75) u89 89) u123 123),Z4011,(R (R (R Z1371 u75 75) u89 89) u123 123),(R (R (R Z1371 u75 75) u89 89) u123 123)⟩,(R u70 Z1940 70),(R Z2672 u60 60)⟩,⟨⟨(R u1 Z795 1),Z3613,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1500,Z4102,Z1500,Z1500⟩,(R Z2138 u58 58),Z2806⟩,⟨⟨Z984,Z3782,Z984,Z984⟩,(R Z1613 u64 64),Z2339,Z2899⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3257,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1164,(R Z3934 u60 60),Z1164,Z1164⟩,Z1824,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z625,Z3437,Z625,Z625⟩,⟨Z1414,Z4046,Z1414,Z1414⟩,(R u7 Z1974 7),Z2700⟩,⟨⟨(R u50 Z854 50),Z3644,(R u50 Z854 50),(R u50 Z854 50)⟩,⟨Z1523,Z4122,Z1523,Z1523⟩,(R u43 Z2191 43),Z2824⟩,⟨⟨Z1022,Z3824,Z1022,Z1022⟩,Z1635,Z2362,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3300,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1196,Z3968,Z1196,Z1196⟩,Z1851,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u70 Z661 70),Z3509,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1445,(R Z4064 u27 27),Z1445,Z1445⟩,Z2016,(R Z2750 u125 125)⟩,⟨⟨Z905,Z3696,Z905,Z905⟩,⟨Z1561,(R Z4155 u60 60),Z1561,Z1561⟩,(R (R Z2271 u76 76) u107 107),Z2846⟩,⟨⟨(R Z1056 u69 69),Z3861,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1673 65),(R u43 Z2387 43),(R u122 Z3089 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3178,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1100 70),Z3900,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1744 u114 114),Z2435⟩,⟨⟨Z454,Z3320,Z454,Z454⟩,⟨Z1277,Z3997,Z1277,Z1277⟩,(R u6 Z1909 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z755,Z3566,Z755,Z755⟩,⟨Z1485,Z4088,Z1485,Z1485⟩,Z2062,Z2781⟩,⟨⟨Z962,Z3756,Z962,Z962⟩,Z1585,(R Z2326 u125 125),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3211,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1139 71),Z3918,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1794 u107 107),Z2471⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3378,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨Z1375,Z4032,Z1375,Z1375⟩,(R u70 Z1947 70),Z2681⟩,⟨⟨(R u1 Z804 1),Z3617,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1509,Z4108,Z1509,Z1509⟩,(R Z2143 u58 58),Z2810⟩,⟨⟨Z995,Z3787,Z995,Z995⟩,Z1619,Z2343,Z2904⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3261 u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1174,Z3938,Z1174,Z1174⟩,Z1830,(R u57 Z2502 57)⟩,⟨⟨Z633,Z3445,Z633,Z633⟩,⟨(R Z1427 u76 76),Z4050,(R Z1427 u76 76),(R Z1427 u76 76)⟩,(R u71 Z1988 71),Z2710⟩,⟨⟨(R u50 Z863 50),Z3654,(R u50 Z863 50),(R u50 Z863 50)⟩,⟨Z1529,Z4136,Z1529,Z1529⟩,(R u43 (R u12 Z2227 12) 43),Z2833⟩,⟨⟨Z1034,Z3828,Z1034,Z1034⟩,Z1639,Z2367,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3304,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1204,Z3976,Z1204,Z1204⟩,Z1869,Z2594⟩,⟨⟨(R u70 Z673 70),Z3515,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1452,(R Z4069 u27 27),Z1452,Z1452⟩,Z2023,(R u50 Z2754 50)⟩,⟨⟨Z925,Z3712,Z925,Z925⟩,⟨Z1565,(R Z4159 u60 60),Z1565,Z1565⟩,Z2276,Z2853⟩,⟨⟨(R u6 Z1065 6),Z3874,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1695,(R u43 Z2394 43),(R u122 Z3093 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3106 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u6 Z1074 6),Z3879,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1704,Z2411⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3309,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1214,Z3984,Z1214,Z1214⟩,Z1881,Z2616⟩,⟨⟨Z682,Z3524,Z682,Z682⟩,⟨Z1462,(R Z4075 u27 27),Z1462,Z1462⟩,Z2035,(R u50 Z2760 50)⟩,⟨⟨Z933,Z3719,Z933,Z933⟩,⟨Z1571,Z4164,Z1571,Z1571⟩,Z2297,Z2858⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3183 u58 58),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u7 Z1113 7),Z3907,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u43 Z1751 43),(R Z2456 u64 64)⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3331,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,⟨(R Z1294 u58 58),Z4004,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1920 6),Z2653⟩,⟨⟨Z775,Z3591,Z775,Z775⟩,⟨Z1491,Z4094,Z1491,Z1491⟩,(R u57 (R u43 Z2076 43) 57),Z2793⟩,⟨⟨Z976,Z3761,Z976,Z976⟩,Z1592,Z2331,Z2891⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3234 u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u71 Z1150 71),Z3927,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1800,Z2482⟩,⟨⟨Z610,Z3386,Z610,Z610⟩,⟨Z1402,Z4037,Z1402,Z1402⟩,Z1958,Z2692⟩,⟨⟨(R u65 Z824 65),Z3625,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1514,Z4114,Z1514,Z1514⟩,(R u122 Z2163 122),Z2815⟩,⟨⟨Z1002,Z3803,Z1002,Z1002⟩,Z1624,Z2353,Z2910⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3293,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1186,(R Z3950 u27 27),Z1186,Z1186⟩,Z1839,(R u50 Z2547 50)⟩,⟨⟨(R u6 Z644 6),Z3488,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1433,Z4057,Z1433,Z1433⟩,(R u71 Z1999 71),Z2726⟩,⟨⟨Z892,Z3665,Z892,Z892⟩,⟨Z1536,Z4142,Z1536,Z1536⟩,(R u12 Z2236 12),Z2838⟩,⟨⟨Z1043,Z3833,Z1043,Z1043⟩,(R u1 Z1650 1),Z2379,(R u122 (R u121 Z2978 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z3116 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1086 70),Z3883,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1715,Z2422⟩,⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z3313,(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,⟨(R u57 Z1234 57),Z3988,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1889,Z2627⟩,⟨⟨(R u71 Z726 71),Z3545,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1478 u125 125),Z4079,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2048,(R u50 Z2765 50)⟩,⟨⟨Z942,Z3735,Z942,Z942⟩,Z1576,Z2302,Z2865⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u122 Z3197 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1122 7),Z3911,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u43 Z1760 43),(R Z2461 u64 64)⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3339,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,⟨(R Z1316 u89 89),Z4008,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1925 6),(R u50 Z2660 50)⟩,⟨⟨(R Z790 u76 76),Z3602,(R Z790 u76 76),(R Z790 u76 76)⟩,⟨Z1496,(R Z4099 u60 60),Z1496,Z1496⟩,Z2124,(R Z2802 u114 114)⟩,⟨⟨Z981,Z3776,Z981,Z981⟩,(R Z1610 u64 64),Z2335,Z2896⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3245,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1156 71),Z3931,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1820,Z2486⟩,⟨⟨Z618,Z3432,Z618,Z618⟩,⟨Z1408,Z4043,Z1408,Z1408⟩,(R u7 Z1968 7),(R Z2696 u114 114)⟩,⟨⟨Z847,Z3635,Z847,Z847⟩,⟨Z1519,Z4119,Z1519,Z1519⟩,(R u43 (R u11 Z2183 11) 43),Z2820⟩,⟨⟨Z1009,Z3809,Z1009,Z1009⟩,Z1630,Z2359,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3297,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1191,Z3958,Z1191,Z1191⟩,Z1848,(R u50 Z2557 50)⟩,⟨⟨(R u6 Z651 6),Z3501,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1439,Z4061,Z1439,Z1439⟩,(R u71 Z2004 71),Z2742⟩,⟨⟨(R Z897 u114 114),Z3689,(R Z897 u114 114),(R Z897 u114 114)⟩,⟨(R (R Z1555 u15 15) u27 27),Z4146,(R (R Z1555 u15 15) u27 27),(R (R Z1555 u15 15) u27 27)⟩,Z2261,Z2843⟩,⟨⟨(R Z1053 u69 69),Z3840,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1659 1),(R u43 Z2383 43),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z3123 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1095 70),Z3896,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1730,(R Z2431 u107 107)⟩,⟨⟨(R u12 Z437 12),Z3317,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨Z1271,Z3992,Z1271,Z1271⟩,(R Z1900 u69 69),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z739,Z3555,Z739,Z739⟩,⟨Z1482,Z4085,Z1482,Z1482⟩,Z2059,(R u50 Z2770 50)⟩,⟨⟨Z951,Z3746,Z951,Z951⟩,Z1582,Z2317,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R u122 Z3202 122),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u7 Z1129 7),Z3915,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1775,Z2466⟩,⟨⟨(R u12 Z553 12),Z3373,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R Z1372 u75 75) u89 89) u123 123),Z4012,(R (R (R Z1372 u75 75) u89 89) u123 123),(R (R (R Z1372 u75 75) u89 89) u123 123)⟩,(R u70 Z1941 70),Z2678⟩,⟨⟨(R u1 Z798 1),Z3614,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1502,Z4104,Z1502,Z1502⟩,(R Z2140 u58 58),Z2807⟩,⟨⟨Z986,Z3783,Z986,Z986⟩,Z1615,Z2340,Z2901⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3258 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1168,Z3935,Z1168,Z1168⟩,Z1825,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R Z627 u69 69),Z3439,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1419,Z4047,Z1419,Z1419⟩,(R u7 Z1976 7),Z2703⟩,⟨⟨Z856,Z3651,Z856,Z856⟩,⟨Z1525,Z4132,Z1525,Z1525⟩,Z2223,Z2829⟩,⟨⟨(R Z1025 u5 5),Z3825,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,Z2363,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3301,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1198,Z3970,Z1198,Z1198⟩,Z1852,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u70 Z664 70),Z3510,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1449,(R Z4065 u27 27),Z1449,Z1449⟩,Z2017,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z911,Z3707,Z911,Z911⟩,⟨Z1562,Z4156,Z1562,Z1562⟩,(R (R Z2272 u76 76) u107 107),Z2847⟩,⟨⟨Z1057,Z3866,Z1057,Z1057⟩,(R u65 Z1679 65),(R u43 Z2388 43),(R u122 Z3090 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3179 u58 58) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1102 70),Z3901,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1745 u114 114),Z2436⟩,⟨⟨(R Z468 u76 76),Z3321,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1280,Z3998,Z1280,Z1280⟩,(R u6 Z1912 6),Z2647⟩,⟨⟨(R u12 Z758 12),Z3568,(R u12 Z758 12),(R u12 Z758 12)⟩,⟨Z1486,Z4089,Z1486,Z1486⟩,Z2063,Z2782⟩,⟨⟨Z972,Z3757,Z972,Z972⟩,Z1586,(R (R Z2327 u105 105) u125 125),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3227,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1142 71),Z3921,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1796 u107 107),Z2473⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3380,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨Z1386,(R Z4033 u27 27),Z1386,Z1386⟩,(R u70 Z1949 70),Z2682⟩,⟨⟨(R u1 Z806 1),Z3619,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1510,Z4109,Z1510,Z1510⟩,(R u122 Z2155 122),Z2811⟩,⟨⟨Z998,Z3789,Z998,Z998⟩,Z1620,Z2345,Z2906⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3262 u123 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1176,Z3941,Z1176,Z1176⟩,Z1831,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z635 6),Z3446,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1428,Z4051,Z1428,Z1428⟩,(R u71 Z1991 71),Z2712⟩,⟨⟨Z866,Z3656,Z866,Z866⟩,⟨Z1530,(R Z4137 u60 60),Z1530,Z1530⟩,(R u43 Z2228 43),Z2834⟩,⟨⟨Z1035,Z3829,Z1035,Z1035⟩,Z1640,Z2368,(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3305,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1207,Z3978,Z1207,Z1207⟩,(R Z1874 u5 5),Z2597⟩,⟨⟨(R u70 Z674 70),Z3517,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1453,(R Z4071 u27 27),Z1453,Z1453⟩,Z2025,Z2755⟩,⟨⟨Z926,Z3713,Z926,Z926⟩,⟨Z1566,Z4160,Z1566,Z1566⟩,Z2278,Z2854⟩,⟨⟨(R u6 Z1067 6),Z3875,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u50 Z1696 50),Z2396,(R u122 Z3094 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476098 ok2476098)
