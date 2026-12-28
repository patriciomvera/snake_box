import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1543332 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (lf 483375) (lf 99135754527527676485877828) (lf 1144045712428351662)) (node (node (lf 1187977) (lf 12214255623) (lf 1187977) (lf 1187977)) (lf 12685090965) (lf 1605780) (lf 2089087)) (node (node (lf 50029859676187) (lf 10201366552) (lf 50029859676187) (lf 50029859676187)) (lf 1126004373065261234) (lf 69825498701915) (lf 3195139)) (node (node (lf 319523) (lf 126458199326806) (lf 319523) (lf 319523)) (lf 9371806279240076607646) (lf 131407277777095) (lf 3350935))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (lf 4228259887) (lf 1044949476249747592) (lf 141303419347153)) (node (node (lf 1220755) (lf 15435874311) (lf 1220755) (lf 1220755)) (lf 101717107957911) (lf 122060220711062) (lf 1153061709118423230)) (node (node (lf 981886983818403986) (lf 136350717116456) (lf 981886983818403986) (lf 981886983818403986)) (lf 12685107373) (lf 140202833862871) (lf 3260685)) (node (node (lf 30239321546787) (lf 138553498501216) (lf 30239321546787) (lf 30239321546787)) (lf 141300197744801) (lf 62129454243881) (lf 3457353))) (node (node (node (lf 7379382255801213173892) (lf 12214902838) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62126769446957) (lf 1062970472298815684) (lf 8121032793)) (node (node (lf 118207768879251) (lf 12482723857) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136281) (lf 138003676373211) (lf 70926889590849)) (node (node (lf 14832345237) (lf 109963645616186) (lf 14832345237) (lf 14832345237)) (lf 35738356244511) (lf 9371950412022486253726) (lf 3244315)) (node (node (lf 127005875298467) (lf 139654889193596) (lf 127005875298467) (lf 127005875298467)) (lf 124258103099587) (lf 132506789404841) (lf 3440987))) (node (node (node (lf 9961593105864873607174) (lf 15436128358) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1499315) (lf 62127843418185) (lf 2072701)) (node (node (lf 84628054252200188107210772) (lf 16107044881) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416524441) (lf 139103322218715) (lf 141304224751857)) (node (node (lf 14966841503) (lf 131954281152576) (lf 14966841503) (lf 14966841503)) (lf 106115691372703) (lf 1153045214564941984) (lf 3178801)) (node (lf 128104447402149) (lf 98531217785703672605851654) (lf 138554573168812) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 401453) (lf 99135754527527676485877768) (lf 1657395039200673840)) (node (node (lf 1543675923) (lf 12885426183) (lf 1543675923) (lf 1543675923)) (lf 103366442500244) (lf 52232775720983) (lf 1720445434923302974)) (node (node (lf 50031738707987) (lf 138548666662936) (lf 50031738707987) (lf 50031738707987)) (lf 1126004372998078618) (lf 69825498701903) (lf 3326211)) (node (node (lf 12013854883) (lf 139652339056726) (lf 12013854883) (lf 12013854883)) (lf 70922862469153) (lf 1071984270166999238) (lf 3473729))) (node (node (node (lf 73735) (lf 57349) (lf 73735) (lf 73735)) (lf 12819243183) (lf 745539) (lf 8892402629997261095088)) (node (node (lf 1237015) (lf 16643981319) (lf 1237015) (lf 1237015)) (lf 105015642841239) (lf 66526426882121) (lf 70927023841401)) (node (node (lf 6241361947) (lf 105565330604086) (lf 6241361947) (lf 6241361947)) (lf 139100906021021) (lf 122610245099727) (lf 3211535)) (node (node (lf 56628540153895) (lf 16643981412) (lf 56628540153895) (lf 56628540153895)) (lf 7121298999747529801888) (lf 66528037642341) (lf 3342667))) (node (node (node (lf 630801) (lf 12885991488) (lf 630801) (lf 630801)) (lf 132503030849709) (lf 778319) (lf 140754200363192)) (node (node (lf 118209782145171) (lf 13422362641) (lf 118209782145171) (lf 118209782145171)) (lf 66524279021593) (lf 1126021967399051418) (lf 70926621089889)) (node (node (lf 2080595991) (lf 12483067962) (lf 2080595991) (lf 2080595991)) (lf 69823350956087) (lf 106390194929471084095537232) (lf 3522847)) (node (lf 8486322024707295297670) (lf 13490495683) (lf 136905372803273) (lf 3375457))) (node (node (node (lf 1302663) (lf 16644087928) (lf 1302663) (lf 1302663)) (lf 12550856883) (lf 101553901283135817486237712) (lf 141304224768189)) (node (node (lf 88520954929301) (lf 16912449553) (lf 88520954929301) (lf 88520954929301)) (lf 136902151184553) (lf 139103053766861) (lf 141304224686273)) (node (node (lf 53330676293663) (lf 117661166649416) (lf 53330676293663) (lf 53330676293663)) (lf 105015911309487) (lf 15504007363) (lf 3408183)) (node (lf 128104984289445) (lf 118211393167559) (lf 140203907735783) (lf 3539303)))) (node (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (lf 15906250925) (lf 110514274869385) (lf 13577380161131920359472)) (node (node (lf 10403094675) (lf 14362001415) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 1540279456911376406) (lf 141304358985951)) (node (node (lf 120409073885339) (lf 105564391079976) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311931) (lf 69825364451359) (lf 3514795)) (node (node (lf 55528357437477) (lf 131956025983066) (lf 55528357437477) (lf 55528357437477)) (lf 96718788228421268019740704) (lf 1071983720075411622) (lf 3178821))) (node (node (node (lf 1122439) (lf 1187845) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 630853) (lf 2056419)) (node (node (lf 30238650343447) (lf 17046683655) (lf 30238650343447) (lf 30238650343447)) (lf 855785096552431766) (lf 53332287234073) (lf 70927023808625)) (node (node (lf 10805813403) (lf 123157516910646) (lf 10805813403) (lf 10805813403)) (lf 139101174472877) (lf 140202699612319) (lf 3490067)) (node (node (lf 88858040197222780681601030) (lf 136354877866086) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9445602263833815416992) (lf 66527500738601) (lf 3359063))) (node (node (node (lf 1679505) (lf 14362386518) (lf 1679505) (lf 1679505)) (lf 132503030833321) (lf 14966972615) (lf 140754200363192)) (node (node (lf 7896026205551489900678) (lf 14630469649) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 16711622839) (lf 53332555817037) (lf 141304359002361)) (node (node (lf 10805829783) (lf 138550948364346) (lf 10805829783) (lf 10805829783)) (lf 69823216705583) (lf 106390194929471083827036192) (lf 3227943)) (node (lf 26940786663433) (lf 1630279) (lf 1117024664621465800) (lf 3490145))) (node (node (node (lf 1695903) (lf 17046741118) (lf 1695903) (lf 1695903)) (lf 12550824083) (lf 132506252353741) (lf 141304224653501)) (node (node (lf 6789122479188201341064) (lf 92369177608216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 15101304989) (lf 141303956119745)) (node (node (lf 87045020344130017658339344) (lf 126457259802696) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200551866527) (lf 1892455) (lf 3522871)) (node (lf 128105521225897) (lf 127007486173379) (lf 140203907735727) (lf 3457393)))) (node (node (node (node (lf 172037) (lf 3539325) (lf 172037) (lf 172037)) (lf 1062952877965025444) (lf 128106595131529) (lf 132507192074449)) (node (node (lf 801725406134829203) (lf 15033171975) (lf 801725406134829203) (lf 801725406134829203)) (lf 1396146674501730326) (lf 14899929286) (lf 140204578824415)) (node (node (lf 120409073868947) (lf 123156577386536) (lf 120409073868947) (lf 120409073868947)) (lf 12953559227) (lf 123710025195727) (lf 3227913)) (node (node (lf 11611185315) (lf 15033204832) (lf 11611185315) (lf 11611185315)) (lf 106115691389105) (lf 57731273498697) (lf 3227975))) (node (node (node (lf 40134926082057) (lf 10201636888) (lf 40134926082057) (lf 40134926082057)) (lf 62125695688745) (lf 15906513101) (lf 1024121)) (node (node (lf 47832446984211) (lf 11274616849) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558553) (lf 6376104027) (lf 70927023743041)) (node (node (lf 10805813397) (lf 136351656640566) (lf 10805813397) (lf 10805813397)) (lf 9298023808194401632412) (lf 8265145767599913156766) (lf 3424537)) (node (node (lf 127005338443943) (lf 138554572243056) (lf 127005338443943) (lf 127005338443943)) (lf 581699) (lf 62129453998121) (lf 3490135))) (node (node (node (lf 918828892453732484) (lf 15033475168) (lf 918828892453732484) (lf 918828892453732484)) (lf 8855234388183685070992) (lf 1712209) (lf 17114816731)) (node (node (lf 48930482233367) (lf 819217) (lf 48930482233367) (lf 48930482233367)) (lf 136901614297241) (lf 68725987057693) (lf 141304358969585)) (node (node (lf 12819095707) (lf 119859653066816) (lf 12819095707) (lf 12819095707)) (lf 106115691405487) (lf 141302345490641) (lf 3506473)) (node (lf 89464347826474012186542088) (lf 56630687899719) (lf 1117024664621220008) (lf 3391845))) (node (node (node (lf 139273) (lf 10200743943) (lf 139273) (lf 139273)) (lf 12685041829) (lf 8855446076609906966672) (lf 1153060609606910140)) (node (node (lf 828750302635278472) (lf 109961363914776) (lf 828750302635278472) (lf 828750302635278472)) (lf 105016045559963) (lf 16980353181) (lf 9482770504547611443392)) (node (node (lf 7084274890716363292816) (lf 139651399532616) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9371810785588751548590) (lf 1612345848116068390) (lf 3506491)) (node (lf 8560118009301034123400) (lf 8486430125394151096454) (lf 1144046262788341934) (lf 3252619))))) (node (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (lf 483363) (lf 99135164195684672269221896) (lf 1974385)) (node (node (lf 1319057) (lf 12214919222) (lf 1319057) (lf 1319057)) (lf 12416491669) (lf 14765555860) (lf 210015311880286)) (node (node (lf 50031738724379) (lf 126454038577176) (lf 50031738724379) (lf 50031738724379)) (lf 9224227824150620029082) (lf 53332690034719) (lf 3219847)) (node (node (lf 11208532131) (lf 131955757547606) (lf 11208532131) (lf 11208532131)) (lf 1581121) (lf 131407277777063) (lf 3375425))) (node (node (node (lf 1351813) (lf 3473791) (lf 1351813) (lf 1351813)) (lf 385063) (lf 1044949476249731208) (lf 141303419314385)) (node (node (lf 10537345173) (lf 15436144742) (lf 10537345173) (lf 10537345173)) (lf 105015777091751) (lf 53332287348809) (lf 1153061708313116862)) (node (node (lf 981886983952621714) (lf 138549740404776) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685107357) (lf 123710025162911) (lf 3293453)) (node (node (lf 56627600613411) (lf 139653010145376) (lf 56627600613411) (lf 56627600613411)) (lf 106115557171361) (lf 66527500755017) (lf 3490121))) (node (node (node (lf 7379454313395251101828) (lf 12482723845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62126769446953) (lf 663631) (lf 13872528070709319761976)) (node (node (lf 100615985504407) (lf 12483436602) (lf 100615985504407) (lf 100615985504407)) (lf 35737953443865) (lf 122610379350171) (lf 70926889525345)) (node (node (lf 14832607389) (lf 117660227125306) (lf 14832607389) (lf 14832607389)) (lf 69823350956091) (lf 1843297) (lf 3277083)) (node (lf 127005875364007) (lf 1613893) (lf 136904835915977) (lf 3490139))) (node (node (node (lf 1302673) (lf 16107044869) (lf 1302673) (lf 1302673)) (lf 1532083) (lf 62128917192781) (lf 1711438235534327868)) (node (node (lf 84628054252196339615170568) (lf 16107315312) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 16711622825) (lf 14832853197) (lf 141304224751841)) (node (node (lf 1318945) (lf 136352327729216) (lf 1318945) (lf 1318945)) (lf 140200686117047) (lf 9445746397716005126304) (lf 3211569)) (node (lf 101716168335497) (lf 98531217821735768159698950) (lf 131957301805228) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 99135754527527676485861384) (lf 1657386792259289136)) (node (node (lf 1812127763) (lf 12886007872) (lf 1812127763) (lf 1812127763)) (lf 101167016476820) (lf 1540282755513507910) (lf 1720445434923302974)) (node (node (lf 10404368998033204142098) (lf 139648178307096) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1548349) (lf 69825364451415) (lf 3350935)) (node (node (lf 15235080355) (lf 123159932829786) (lf 15235080355) (lf 15235080355)) (lf 96718788228421268288241712) (lf 1071984270166999206) (lf 3506497))) (node (node (node (lf 188423) (lf 1105925) (lf 188423) (lf 188423)) (lf 16040468655) (lf 1486237360290627650) (lf 9445818464107209818288)) (node (node (lf 17044108140563) (lf 16644104312) (lf 17044108140563) (lf 17044108140563)) (lf 855785096552530086) (lf 48934106505241) (lf 70927023841393)) (node (node (lf 6241394717) (lf 109963377180726) (lf 6241394717) (lf 6241394717)) (lf 12953559213) (lf 140202699612375) (lf 3244303)) (node (node (lf 30239724199971) (lf 16912449636) (lf 30239724199971) (lf 30239724199971)) (lf 9445602264933595545776) (lf 62129454227529) (lf 3178833))) (node (node (node (lf 9887797121271134814212) (lf 13422362629) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 106114751783081) (lf 14027448519) (lf 17181909176)) (node (node (lf 118209782210711) (lf 13422960712) (lf 118209782210711) (lf 118209782210711)) (lf 12953526455) (lf 137453719216282) (lf 70926621089857)) (node (node (lf 4228112407) (lf 126456320278586) (lf 4228112407) (lf 4228112407)) (lf 69823350956063) (lf 106389051217826615441096736) (lf 3277089)) (node (lf 1384489) (lf 13758931139) (lf 136905372803241) (lf 3408225))) (node (node (node (lf 1433735) (lf 16912449541) (lf 1433735) (lf 1433735)) (lf 12282388643) (lf 123709085573321) (lf 139105067180253)) (node (node (lf 101715094462613) (lf 16912621692) (lf 101715094462613) (lf 101715094462613)) (lf 136902151184537) (lf 139103053766813) (lf 141304224555201)) (node (node (lf 53328528777241) (lf 119860189937736) (lf 53328528777241) (lf 53328528777241)) (lf 105015911309471) (lf 15504007331) (lf 3424567)) (node (lf 128105521160357) (lf 127007486189767) (lf 132507192058063) (lf 3285391)))) (node (node (node (node (lf 873787397950718084) (lf 3441021) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 128107132035271) (lf 132507192107241)) (node (node (lf 10403111059) (lf 14362402902) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 12617996333166656798742) (lf 141304358985919)) (node (node (lf 102815008776339) (lf 109962437656616) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311917) (lf 69825364418639) (lf 3547567)) (node (node (lf 10773096719422698307588) (lf 136354072559706) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 96718788228420168508112928) (lf 1908841) (lf 3342661))) (node (node (node (lf 1237127) (lf 1089553) (lf 1237127) (lf 1237127)) (lf 1071961176731410598) (lf 6241787981) (lf 2056371)) (node (node (lf 47830836387863) (lf 17046757502) (lf 47830836387863) (lf 47830836387863)) (lf 855784546461073558) (lf 66526963769369) (lf 70927023808609)) (node (node (lf 10537361557) (lf 12214632502) (lf 10537361557) (lf 10537361557)) (lf 139101174472861) (lf 140202699579599) (lf 3227925)) (node (node (lf 100616656707747) (lf 138553901154406) (lf 100616656707747) (lf 100616656707747)) (lf 1597507) (lf 57731139051561) (lf 3408215))) (node (node (node (lf 1417373) (lf 14630469637) (lf 1417373) (lf 1417373)) (lf 132504104607917) (lf 16040714439) (lf 17114833147)) (node (node (lf 7896026205551422750854) (lf 14630920282) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719529) (lf 68725987057755) (lf 141304359002353)) (node (node (lf 12819112095) (lf 139650460008506) (lf 12819112095) (lf 12819112095)) (lf 69823216705567) (lf 106390194929469984315408416) (lf 3375401)) (node (lf 57727112241161) (lf 47833655337027) (lf 1117024664621465768) (lf 3514795))) (node (node (node (lf 1695919) (lf 1187847) (lf 1695919) (lf 1695919)) (lf 12685090995) (lf 132506252353737) (lf 141304224522429)) (node (node (lf 720660063086346376) (lf 100065759117336) (lf 720660063086346376) (lf 720660063086346376)) (lf 4228358203) (lf 139103322218701) (lf 141303419248833)) (node (node (lf 106113677910173) (lf 131954818023496) (lf 106113677910173) (lf 106113677910173)) (lf 140200551833775) (lf 196819561537606) (lf 3359035)) (node (lf 6789194545579406164104) (lf 127008023044291) (lf 140203773452495) (lf 3482023)))) (node (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (lf 1433647) (lf 1044949476249747652) (lf 141303419363537)) (node (node (lf 1220629) (lf 15033491552) (lf 1220629) (lf 1220629)) (lf 11437260579666835849238) (lf 14899929238) (lf 140203773386943)) (node (node (lf 837756402579759250) (lf 11275108392) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187757) (lf 140202833862875) (lf 3178765)) (node (node (lf 11611218085) (lf 126458870415456) (lf 11611218085) (lf 11611218085)) (lf 106115691389089) (lf 57731273498665) (lf 3342663))) (node (node (node (lf 79791760605864921497911300) (lf 11274616837) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62126769446959) (lf 14832738501) (lf 991333)) (node (node (lf 47832447049751) (lf 11275477032) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023607) (lf 6241869851) (lf 70927023611969)) (node (node (lf 12684894365) (lf 138550679928886) (lf 12684894365) (lf 12684894365)) (lf 1564735) (lf 9371954918371161194654) (lf 3473689)) (node (node (lf 127005875314855) (lf 139654083887216) (lf 127005875314855) (lf 127005875314855)) (lf 13356277955) (lf 66527500509225) (lf 3539287))) (node (node (node (lf 253969) (lf 819205) (lf 253969) (lf 253969)) (lf 8855301943827497320592) (lf 53331750412361) (lf 17114816699)) (node (node (lf 48932092846103) (lf 1187940) (lf 48932092846103) (lf 48932092846103)) (lf 12953526441) (lf 12839492374438441746460) (lf 141304358969569)) (node (node (lf 14966579355) (lf 123158187999296) (lf 14966579355) (lf 14966579355)) (lf 106115691405471) (lf 141302345474209) (lf 3522857)) (node (lf 89464347826477860678582280) (lf 56630687883331) (lf 139104396091597) (lf 3424613))) (node (node (node (lf 270353) (lf 10201653272) (lf 270353) (lf 270353)) (lf 12685041813) (lf 14832672917) (lf 1153060609606779068)) (node (node (lf 828750302635262088) (lf 117657945423896) (lf 828750302635262088) (lf 828750302635262088)) (lf 103916399648923) (lf 9298167940976811278492) (lf 9482761497348356702400)) (node (node (lf 8264866511433774596240) (lf 119861129461846) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9371810785588751548574) (lf 196819494158374) (lf 3522875)) (node (lf 8560118009301034107016) (lf 8486466157489772093574) (lf 1080995317645164718) (lf 3375481))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1342104577880981538) (lf 99135754491495030974873608) (lf 62129454063665)) (node (node (lf 1450129) (lf 12482723847) (lf 1450129) (lf 1450129)) (lf 12684927125) (lf 14765555860) (lf 210015311880254)) (node (node (lf 50029859659795) (lf 131951596797976) (lf 50029859659795) (lf 50029859659795)) (lf 1126004373065261210) (lf 69825498701911) (lf 3227907)) (node (node (lf 12013838499) (lf 136353804124246) (lf 12013838499) (lf 12013838499)) (lf 35738356162593) (lf 128108608413863) (lf 3408193))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (lf 4228243495) (lf 745549) (lf 141303419314353)) (node (node (lf 1253525) (lf 16107044871) (lf 1253525) (lf 1253525)) (lf 105015777091735) (lf 66526963769431) (lf 1148555359906676926)) (node (node (lf 1286173) (lf 139649252048936) (lf 1286173) (lf 1286173)) (lf 16980091067) (lf 140202833862863) (lf 3326221)) (node (node (lf 30239724216359) (lf 15435874404) (lf 30239724216359) (lf 30239724216359)) (lf 141300197728441) (lf 66527500754985) (lf 3539273))) (node (node (node (lf 237585) (lf 12483338298) (lf 237585) (lf 237585)) (lf 91880723694654925561987088) (lf 5436465223) (lf 141303956185273)) (node (node (lf 118208171548823) (lf 12885426193) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023593) (lf 137453853442267) (lf 70926889525313)) (node (node (lf 1302559) (lf 119859250413626) (lf 1302559) (lf 1302559)) (lf 35738356211759) (lf 53332690051105) (lf 3490077)) (node (lf 6715398561535624495238) (lf 55530505183301) (lf 136904835915945) (lf 3342685))) (node (node (node (lf 1433745) (lf 16107217008) (lf 1433745) (lf 1433745)) (lf 1466531) (lf 62128917192777) (lf 141304224768237)) (node (node (lf 84628054252200188107210760) (lf 16643981329) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16711622809) (lf 16980353243) (lf 141304224751809)) (node (node (lf 35736342749209) (lf 138551351017536) (lf 35736342749209) (lf 35736342749209)) (lf 140200686117039) (lf 1153045214564843680) (lf 3244337)) (node (lf 128105521160359) (lf 118210990497987) (lf 138554371571884) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 114912455614661) (lf 1657395039200477232)) (node (node (lf 1234000593027235859) (lf 13422362631) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 103366039732372) (lf 12617996333166656798742) (lf 210015244501054)) (node (node (lf 120407194837147) (lf 100066832859176) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026797) (lf 52232909938719) (lf 3449251)) (node (node (lf 1017911383462019235) (lf 14630551642) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 96718788228421268288241696) (lf 1044962122311188646) (lf 3522881))) (node (node (node (lf 319495) (lf 1089543) (lf 319495) (lf 319495)) (lf 12819226791) (lf 1679437) (lf 9445818464106941382832)) (node (node (lf 30238247673875) (lf 16912449543) (lf 30238247673875) (lf 30238247673875)) (lf 855785096552530070) (lf 66526426882073) (lf 70927023841377)) (node (node (lf 6241624093) (lf 117659958689846) (lf 6241624093) (lf 6241624093)) (lf 12953559197) (lf 122610245099679) (lf 3326223)) (node (node (lf 56628540137507) (lf 17046683748) (lf 56628540137507) (lf 56628540137507)) (lf 9445602264933595545760) (lf 62129454227497) (lf 3211601))) (node (node (node (lf 1286289) (lf 13422862408) (lf 1286289) (lf 1286289)) (lf 132503030849705) (lf 14966989007) (lf 16712007864)) (node (node (lf 6715326495144419672198) (lf 14362001425) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12416639145) (lf 137453853434010) (lf 70926620958785)) (node (node (lf 86441664369572614550798358) (lf 131953878499386) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638576148511) (lf 106390194929471084095537184) (lf 3227941)) (node (lf 26940786663461) (lf 13758963909) (lf 132506789159081) (lf 3440993))) (node (node (node (lf 1695879) (lf 16912523388) (lf 1695879) (lf 1695879)) (lf 12282388627) (lf 123709085556937) (lf 139105067180221)) (node (node (lf 101715631349911) (lf 17046683665) (lf 101715631349911) (lf 101715631349911)) (lf 136901614182553) (lf 15101305037) (lf 141303956250849)) (node (node (lf 53330676293661) (lf 123158724870216) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866551) (lf 126459072495778) (lf 3473719)) (node (lf 128104447385737) (lf 127008023060679) (lf 132507192058031) (lf 3375473)))) (node (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 128106595147913) (lf 141303419363565)) (node (node (lf 12013723795) (lf 14630469639) (lf 12013723795) (lf 12013723795)) (lf 1396149973103861798) (lf 1540282755446259734) (lf 141304358887647)) (node (node (lf 120407194820755) (lf 117659019165736) (lf 120407194820755) (lf 120407194820755)) (lf 11658900734477227884572) (lf 69825364418591) (lf 3383707)) (node (node (lf 95119098552483) (lf 138553095848026) (lf 95119098552483) (lf 95119098552483)) (lf 106115691421881) (lf 62129454243941) (lf 3162439))) (node (node (node (lf 1368199) (lf 1187973) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 14027432133) (lf 1859763)) (node (node (lf 47832447000599) (lf 10200743953) (lf 47832447000599) (lf 47832447000599)) (lf 1515577) (lf 66526426767385) (lf 70927023808577)) (node (node (lf 12684861595) (lf 126456051843126) (lf 12684861595) (lf 12684861595)) (lf 16980091053) (lf 140202699579551) (lf 3162391)) (node (node (lf 127004935774371) (lf 139653412798566) (lf 127004935774371) (lf 127004935774371)) (lf 4765294659) (lf 66528037642313) (lf 3424599))) (node (node (node (lf 1679517) (lf 14630821978) (lf 1679517) (lf 1679517)) (lf 132504104607913) (lf 16040845519) (lf 16980599003)) (node (node (lf 1253401) (lf 15033171985) (lf 1253401) (lf 1253401)) (lf 136902151184567) (lf 53332555816989) (lf 141304359002337)) (node (node (lf 14966595743) (lf 109964048269376) (lf 14966595743) (lf 14966595743)) (lf 69823216672799) (lf 123710025212113) (lf 3424553)) (node (lf 89464347826477860678582308) (lf 47834058006599) (lf 1080992019110232232) (lf 3539297))) (node (node (node (lf 927837191354318982) (lf 1105937) (lf 927837191354318982) (lf 927837191354318982)) (lf 12416606373) (lf 8265082710607389065360) (lf 139104127525053)) (node (node (lf 828750302635278484) (lf 102264782405656) (lf 828750302635278484) (lf 828750302635278484)) (lf 34638710399003) (lf 139103322218653) (lf 9482770506747171569856)) (node (node (lf 106113677910169) (lf 136352864600136) (lf 106113677910169) (lf 106113677910169)) (lf 140200551833759) (lf 196819561537574) (lf 3391803)) (node (lf 8560081976655523119240) (lf 127008023109831) (lf 140203773452463) (lf 3506545)))) (node (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (lf 401455) (lf 936859236700815496) (lf 141303419347177)) (node (node (lf 1243008891726479364) (lf 819207) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1396149973036613654) (lf 14430027926) (lf 1153061709118554334)) (node (node (lf 981871590655615122) (lf 126455112319016) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187741) (lf 123710025195679) (lf 3195149)) (node (node (lf 774711505958748292) (lf 131956428636256) (lf 774711505958748292) (lf 774711505958748292)) (lf 141300197744825) (lf 66528037642343) (lf 3375433))) (node (node (node (lf 110512261243017) (lf 11275378728) (lf 110512261243017) (lf 110512261243017)) (lf 35737416605737) (lf 15906480325) (lf 1024101)) (node (node (lf 84022336846697872777953286) (lf 12214255633) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339772715033) (lf 6376087579) (lf 70926889590897)) (node (node (lf 14832378013) (lf 139650191573046) (lf 14832378013) (lf 14832378013)) (lf 35738356244535) (lf 9371954918371161129118) (lf 3490073)) (node (node (lf 100617059360931) (lf 138555109113976) (lf 100617059360931) (lf 100617059360931)) (lf 15235326147) (lf 136905372803303) (lf 3359067))) (node (node (node (lf 385041) (lf 1089636) (lf 385041) (lf 385041)) (lf 8855301943827497287824) (lf 62128917192783) (lf 16846119099)) (node (node (lf 84626873552489231146975240) (lf 15435874321) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12953526425) (lf 15101305051) (lf 141304358969537)) (node (node (lf 12819095703) (lf 12885721152) (lf 12819095703) (lf 12819095703)) (lf 140200686117051) (lf 1153045214564942032) (lf 3162411)) (node (lf 89464347826477860678565896) (lf 56630687948871) (lf 139104396091565) (lf 3539301))) (node (node (node (lf 401425) (lf 11274616839) (lf 401425) (lf 401425)) (lf 12013838485) (lf 1802436) (lf 1139548160517701820)) (node (node (lf 1269787) (lf 119856968712216) (lf 1269787) (lf 1269787)) (lf 105015911276699) (lf 1826911) (lf 3162371)) (node (node (lf 8265006124671624773776) (lf 123159664394326) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9371810785588751483038) (lf 128108608643271) (lf 3277117)) (node (lf 3959791651) (lf 8486466157489704943750) (lf 1144046262788145326) (lf 3408249))))) (node (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 99135754527523827993837576) (lf 1657395039200673872)) (node (node (lf 1712273) (lf 12483354682) (lf 1712273) (lf 1712273)) (lf 103366442500260) (lf 1761367) (lf 1720445434923302974)) (node (node (lf 50031738740763) (lf 136349643374616) (lf 50031738740763) (lf 50031738740763)) (lf 1126003273486450842) (lf 53332690001951) (lf 3252619)) (node (node (lf 15235063971) (lf 138552827412566) (lf 15235063971) (lf 15235063971)) (lf 35738222010417) (lf 127008828350631) (lf 3440961))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 745551) (lf 9445818464107210014896)) (node (node (lf 1286293) (lf 16107233392) (lf 1286293) (lf 1286293)) (lf 101717107859607) (lf 53332287348761) (lf 2105473)) (node (node (lf 4093878299) (lf 102266795671606) (lf 4093878299) (lf 4093878299)) (lf 139100906021037) (lf 140202833862815) (lf 3162383)) (node (node (lf 56628003282983) (lf 16107044964) (lf 56628003282983) (lf 56628003282983)) (lf 141300197728417) (lf 57731273269289) (lf 3162443))) (node (node (node (lf 368657) (lf 12885426181) (lf 368657) (lf 368657)) (lf 91882494582086001678942224) (lf 647239) (lf 17181909224)) (node (node (lf 118209782161559) (lf 12886089792) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023577) (lf 122060556427418) (lf 70926889394241)) (node (node (lf 2214846487) (lf 123157785346106) (lf 2214846487) (lf 2214846487)) (lf 35738356211743) (lf 53332555800657) (lf 3490079)) (node (lf 8486285992611741450374) (lf 11953832472922519257092) (lf 128108608430249) (lf 3318163))) (node (node (node (lf 1695889) (lf 16643981317) (lf 1695889) (lf 1695889)) (lf 1466515) (lf 101553310987325458780586000) (lf 141304224768221)) (node (node (lf 84628054252200188107194376) (lf 16644186232) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115288604825) (lf 14832853149) (lf 141304224686305)) (node (node (lf 53328528793625) (lf 139650862661696) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117023) (lf 1153045214430625952) (lf 3359031)) (node (lf 128104447402121) (lf 127007083520195) (lf 1135039063399170220) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 128106595147973) (lf 13577380161131920359472)) (node (node (lf 10134659219) (lf 13422878792) (lf 10134659219) (lf 10134659219)) (lf 103366442385556) (lf 1540282755513507862) (lf 141304358985967)) (node (node (lf 102814874558611) (lf 102265856147496) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026781) (lf 69825364451407) (lf 3482023)) (node (node (lf 1351717) (lf 126458467762266) (lf 1351717) (lf 1351717)) (lf 96718788228421268288176160) (lf 1071984270166769830) (lf 3547567))) (node (node (node (lf 581639) (lf 139269) (lf 581639) (lf 581639)) (lf 16040452263) (lf 663629) (lf 9445818463007429755056)) (node (node (lf 47830433718291) (lf 16912539772) (lf 47830433718291) (lf 47830433718291)) (lf 828762948696850582) (lf 66526963769417) (lf 70927023841345)) (node (node (lf 85837127663781805736280084) (lf 119858981978166) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16980123837) (lf 140202699612367) (lf 3424531)) (node (node (lf 56628540203047) (lf 131956831289446) (lf 56628540203047) (lf 56628540203047)) (lf 9445602264933595480224) (lf 66527500738633) (lf 3342673))) (node (node (node (lf 1417361) (lf 14362001413) (lf 1417361) (lf 1417361)) (lf 106114751766697) (lf 16040730831) (lf 140754200363192)) (node (node (lf 7895918115861830975622) (lf 14362484822) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416639129) (lf 1810525) (lf 70926084087873)) (node (node (lf 10805829787) (lf 136351925076026) (lf 10805829787) (lf 10805829787)) (lf 69823216705591) (lf 106390194929471084095471648) (lf 3162407)) (node (lf 22542605918217) (lf 918844288368394372) (lf 136904835670185) (lf 3473761))) (node (node (node (lf 1433759) (lf 17046683653) (lf 1433759) (lf 1433759)) (lf 12550824099) (lf 132505178579145) (lf 141304224653533)) (node (node (lf 101715631349909) (lf 17046839422) (lf 101715631349909) (lf 101715631349909)) (lf 9150449853405433495704) (lf 16980386013) (lf 141303956250817)) (node (node (lf 53330676293657) (lf 13422592072) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866543) (lf 1603338648727093284) (lf 3506487)) (node (lf 101716705222793) (lf 118211393151171) (lf 140203907735759) (lf 3441009)))) (node (node (node (node (lf 73733) (lf 3506557) (lf 73733) (lf 73733)) (lf 15906349229) (lf 128107132035269) (lf 141303419363561)) (node (node (lf 12013756563) (lf 14630838362) (lf 12013756563) (lf 12013756563)) (lf 1396149973103861782) (lf 122609976533143) (lf 141304358756543)) (node (node (lf 120409073901723) (lf 119858042454056) (lf 120409073901723) (lf 120409073901723)) (lf 11658900736126696652828) (lf 123710025195735) (lf 3178761)) (node (node (lf 11342749859) (lf 139652607492186) (lf 11342749859) (lf 11342749859)) (lf 141300197744829) (lf 66527500755045) (lf 3211591))) (node (node (node (lf 1630343) (lf 10200743941) (lf 1630343) (lf 1630343)) (lf 35737416622121) (lf 14832771277) (lf 16779067570)) (node (node (lf 47830836371475) (lf 10201735192) (lf 47830836371475) (lf 47830836371475)) (lf 35737953558569) (lf 1794139) (lf 70927023743073)) (node (node (lf 14832345243) (lf 131953610063926) (lf 14832345243) (lf 14832345243)) (lf 16980091037) (lf 9371954918371161194702) (lf 3375385)) (node (node (lf 100617059377319) (lf 136355548954736) (lf 100617059377319) (lf 100617059377319)) (lf 565315) (lf 66528037642281) (lf 3473751))) (node (node (node (lf 1679533) (lf 15033171973) (lf 1679533) (lf 1679533)) (lf 7084346957107568115856) (lf 1071978771065200838) (lf 16980598971)) (node (node (lf 31338296188951) (lf 15033573472) (lf 31338296188951) (lf 31338296188951)) (lf 136901614297257) (lf 68725987057741) (lf 141304359002305)) (node (node (lf 10671579287) (lf 117660629778496) (lf 10671579287) (lf 10671579287)) (lf 106115691405495) (lf 141302345490653) (lf 3457321)) (node (lf 89464347790445215167578120) (lf 56630151028807) (lf 1117020816129196200) (lf 3375461))) (node (node (node (lf 1187857) (lf 1187975) (lf 1187857) (lf 1187857)) (lf 12416606357) (lf 8855378520966094717072) (lf 1153060609606910172)) (node (node (lf 828746454143238280) (lf 105563317338136) (lf 828746454143238280) (lf 828746454143238280)) (lf 1414164371881811994) (lf 16980353229) (lf 9482770506746634698944)) (node (node (lf 123708011454621) (lf 138551887888456) (lf 123708011454621) (lf 123708011454621)) (lf 7084410014100092207262) (lf 1612345848116068390) (lf 3440955)) (node (lf 8560118005452542083208) (lf 7896134315035445444742) (lf 1144046262788341966) (lf 3539313)))) (node (node (node (node (lf 1122437) (lf 3408255) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 1044945627757707400) (lf 132507057856721)) (node (node (lf 1243008891927830532) (lf 1106020) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 105015777091763) (lf 122060220711062) (lf 1153061709118554302)) (node (node (lf 981886983952629915) (lf 131952670539816) (lf 981886983952629915) (lf 981886983952629915)) (lf 139101174472891) (lf 123710025162959) (lf 3244301)) (node (node (lf 1368103) (lf 136354475212896) (lf 1368103) (lf 1368103)) (lf 141300197744817) (lf 62129454243913) (lf 3424585))) (node (node (node (lf 6198790635083801870468) (lf 12214255621) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695672361) (lf 15906611405) (lf 2039929)) (node (node (lf 100615582834835) (lf 12215001142) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136297) (lf 1558297154291458074) (lf 70926889590881)) (node (node (lf 12684861589) (lf 105565599039546) (lf 12684861589) (lf 12684861589)) (lf 35738356244527) (lf 9371954918370892693662) (lf 3522841)) (node (node (lf 127005338427555) (lf 139654620758136) (lf 127005338427555) (lf 127005338427555)) (lf 15235342531) (lf 132506789404873) (lf 3391835))) (node (node (node (lf 647185) (lf 15435874309) (lf 647185) (lf 647185)) (lf 8855301943827363070096) (lf 53331750395977) (lf 1144052860663316666)) (node (node (lf 84628054144109948558278664) (lf 15436226662) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 16711688377) (lf 123709890977997) (lf 141304358904033)) (node (node (lf 14966579351) (lf 126456722931776) (lf 14966579351) (lf 14966579351)) (lf 106115691372719) (lf 1013431976714698912) (lf 3326251)) (node (lf 101716168335525) (lf 98530627489893313900199942) (lf 138554573168844) (lf 3359079))) (node (node (node (lf 663569) (lf 11275395112) (lf 663569) (lf 663569)) (lf 12685090981) (lf 1802388) (lf 1153060608667254972)) (node (node (lf 32437673631771) (lf 123155503644696) (lf 32437673631771) (lf 32437673631771)) (lf 855787295844221082) (lf 53332690034775) (lf 3187075)) (node (node (lf 1335331) (lf 14362116182) (lf 1335331) (lf 1335331)) (lf 9371810785588483047582) (lf 128108608643239) (lf 3309885)) (node (lf 483373) (lf 1646665) (lf 9372026984762097385646) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p1543332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x164c417c84b08ca102a244c2d10c99036642780010152126c27e86a70032005c343881b0e2a1cdc073816f10ae1b8c540400181b21224000475b865e19ea000c0011431036e389875a8003213c06d80a90002211c53286a70de21b743778a9310ae21bc431884b142e12741f4849b10be0f4427e88298d06206c41087150e1a1d4c3f18799107e28ec2bc8a730b421934174883a8f330b54514864d033e29ca2bdca3b05290006000883f0af629ba3aac8010ea915ee000883f109e036c0548acd0af62a84437470782c208b41be457b94220b443268593033e1a9c00d801715c620ec0ec8a150ea5000642780a9106220ac000857b06760a4c19e8349108621bc32d8aa50d421a7c42f85210a6a14cc42b8075096217c44258863093a0f4432389ef0b9e20ea2bdc0db01b202a42bd886f15122ada2bdc0db0152191c2bd86b910c62a6c558457b81b602a45428ab2800302c442780db01b202a44178001105229541498349068a21bc2bd8aa50db61b64030885f10ae218c39584b10e0e212c3cc83df153227be00d801714a6090c0eb89ef0aed29563538a5510de2a9436d86d910be215c43184b110962a6400d801714a606a45384a558d4e2b8c41d8aad10be285c52a8856955b2b8c41d86a703522ab252aca550dda206c431871504861e0c1c84ae3952e212c42d84b110ae1b8c31e886a95c3176c55c4add86c62932510cadd07b228843f34adf87b215ca56ec593033e06ec2e7885f10960f642bb4adb8b9628e256cc5950ae92b5e1ec848a95ab06ec2c54a8f84d20db45474ad38a0a1a1a244c0b5107e02a425684a70956122406d886710ae212c5378acd0d4e1bc437686db108e218c437868710361c543c1839104862a62568c5f30d392b3e1f68588959b0cec5364acb8d062b2651887c8958f08b403a4ac58e1a1f32561c5bd0c8d2a865508a6c9583058424d4abf94ca211a539c01b002e164c2e78a72957b19742654abb8a2e126a552ca47093a215c1f68aa48fb320443ec4ab98bba016254ec9d70ea528ee24e83ed10be06a441d8a9d14751cf63e9873c952b1a1c4258a2110492a4e25884b510ae1bc4433457b952a219c3538a930db21b6c435886310ae12c422e884b093a126c1e883ed09fa14ac42f885309a6153c2bd8a050f912ade54a88670036005c523864710ae164c258884b0b92173c431883b0d9e29c60ec82430eae29c41c84ab58b92191a559caab0d092ac6415849b0c8e13f424e845115561a1c557c6af0d721aec435886310ae17242de84ef07f20eec23e4a178962285a556c49b09fa1a1c555c8210e1a1dac14a4aa98ece20743c14a858936192c32384fd14f22a12553ca9d0c8d2a96258884a9513191c54e884b09622a2254eca0915392a8e38687fe95431a5c24d4a9f8ffe20043c34a9b8b7a172c54d885e950b1d4c5424a9d90be173c54dc1a91075285638a881b14292a6641d8a978b9e28e254ac4b315112a4e36a86d110ae12cc4334a9184c60c22547c65b06052a361a4829495170d243424a89948e215a543c6bb0d092a1654282e310752a162c9801b002e06a40ee885f048616f44314a8389761532540c86b0c7a216a53fc3cb078129f6519868694f70b54378864a94f31c5440d868694ef0cbc16583ac94eb0c941814a6f85a2192a52bc6db10de2844168864d14de295a539c1d9107529c6387878894df164c36d886f0376173c42f884b14aa0f6441189e10aed29b613082d1055929ae387875694d31b745324a6789ee0f2c23e4a6585be192a531c5c514c30ba43244a5f8d4e1a0a52ec4f70ced203e408880e94b7171451c4a5794ae20ea52cc2d5105609845088a4d045a071c0c18287072e192a52bc01b002e0b44326864b0b2629540ec89ed93da206a52ac6a70d09294e2c985a110c6294636c8646949f14043434a4d84c20b2c1564a4b8fbe15d2524c2550761285650a8686948f148424d4a4585d209540fc4a4386620162520c261059a0aba51fc6e50c9528f6371864a94770ba43264a3985c6193251bc71510361a1251ac6b10c861a14519c7fb1463207440d49d58e2a2752517c7ff10021fba516c57307a212723a8c7f90ea128ae37282d50c911dce38a8772945320c441582d505620d841af8074944f0b2c1574a258dca288e16a864a9443101c3d1c7110f45287e3708646943328644334a1d8f6a20044104a1b85be1bbc3244a198c76216a50bca091095285627e849a94270cbc1d84a1184c20b441574a0f8b7a2836376864694170cbc33c4a0987da1272503c3dd0ae5281640e87de940710ec02c4a018db6192a4ffc0a108fd27f6195805893f7087410249f98f4e20243c849f788a608c403a49f58db21a724f9c56b002527c60ea89ef8fbe27b640e875293d70bec26449e9817602e40d649e7852a27962ba89e38eda27863f987e4835b06b40d787018e0200124efc7ef0c0d277605a82968e5306a414a44e989d2016238ec7290e07012c381871c8dfb1bf400249db800a012c37e88090e35276614a87fb13af20743b349d58fbe15ca4e9c34f0d09202e1f684988e030184380880b0e5127463948060939f031c24e49cd814a12024e5c2c5121927264e4897d095e25a24e4c4a5095225b24e3c9c5135226c42ca89b6938b27144d2859d134d27162cb85a9135d270e4bf84a51331) (ReplayFast.packedGroup 6 0x214369829f163618bc3878b6196b6239a387c5c90e1e192a14fc8db053e2c0a5afc0a505dd2d660b788b6853f013402885210a5613ec36986530c8e184c5ac829e8e1f014441a8273050218dc24083bd079d0a7e32385bd11be172c45d85c90b26192c15a806500c621dc34f833b053e22fc1bb81a90e1e12745148263019a2d7656286368e1f237c1e885770fca1c3c3b68294853f019c43b82a5053e127431b83bf07f12d66028852b009a148427d86d3010e02140418b590c5619d41d88b5b05be239a5adc63b11b52d66295804d00a2148427d86d3010a020c34d832f075d2d5e46188bf04d20c0a5aac087010a18b4337862896a716f43164b51810e02045a7c3ed0b8610825a6c16f0a992d2e45d8b49835215d25a3c4650a912aae35c8349155629525a2c8210ed720043b54b4390422d0640087e2967f0d3c346471196121c443fa4b3d8f721f4c3b74ac5801a003c2b649f390ee20d42b489f28fff2b143ff4b3b8486076a59cc2e501f52cde3d887fa966b02d42474b338c960e540328063064a29bc1bb4b3184861822597c1870c6d2cb6042808105ae2b92595c6bb14ad2ca627284c4964f18043154b2585c61922591c1670aa12c8631881c10b212c7e32a84e10cf52c760b78798949f0d0c5274b1b8ca61b4c33c4b198ca61b4c33b4b178ca619da3c6c56d0c6d1c4e389878c962b178c33b4b1382de00e416180e69623196c34f4b0f8c7a23aa586c2d104c20a1a585c4650c0d2c263678b0788ca1842582c2c90c852c0e31d88e6960313f42624aff816a2bf619e829681e3020c040806310ee029414580f104ce09840694afb899e0f0c2414af9835215da3b3c767103a1cda57bc32506f92bd632a84c48e3b1c740304af3816a1242578c3d915df119430389d593aa1fb2576c7e5016a1c3c3b682988e371c6c02546ff89fa140426288d28dfb1bfc37e4aeb83fe080c25f8103021210a421289da95d31ae4344c3430d111e9e40487a694bb1ba45738a430bb62972573c67b0cf213e45704095812a0332572c1bb03f1290e1998a4295c706fc2c64acd8bda06fc2c54abf85a60aaa55cc9a90c0616ac4e383ed12e90d9e34e86a106ce27da540c3f515012ade21f805909ea1792558c01107e616242c685ed03892a9e5538ab1122616b44b74ab18b7216ac48d4aa7954e269a557c8e30d6e23ba556caad0bba176c2748059066619ea556c6770cf20cc42744aa792e616cc48f4aa5954a25c42d9891c954b16642cd891289d7194c32a89bf0a02264a274c4eb09d12a8636186b7137a194c4df436386c6194c3504a9b865e0a2254cc3eb0b1103d605280f4952b04f421f8ab8952709541d54a8988f6108a542c24f03f51e863f987a0950317ac2c44a73833e0aba538c2b50c992966518880c94af141452ac3490d0d294e2828ad3149328742454a3b90021ed2514c2e50c952886172864c8f6320743d84a1984260a2a50bc24303b915ee38a857a942b177419a86788e5b0cdc19a872c9097029c23f482f88f60a323abc2db14911cb62ed80588e1b098c19283008e17098c18c82868003000450c429385260e4206cc0610e161cb2000c0a901b202d441f870d056a00043ab864a8f3311942a84757856a19342c986a71056007400b8a6d1422098419d822d0eae20ec16188470de21b74377839710ae21bc431828715a6060c40d81c70e2a170c3ce882e8eaf164c00e8017152e17144258a2110bd1c3600080a901b202d43868a6f107d1c3641f870d10ae29b4508833b033e295a386c83f0e1a05bc42386dd05aa21bc282864d0b261b7443782d50d4e006c00b8a4d1422098419d8397033e1a1c143881b03c21c5441d875303b11c3600b801901ce1cdc38a881b0d4e1c3442386dd14291c3600b801901ce1cec38787570e721c343c386a70f3220fa50ac86f13df141434147998036005c5368a1104c20b4419d819f0c9a0e342c9830b03b20a1c0f0883a8807046426640d9909e000405480d901ae100c15a864a88071a9c20188470de21bbc42b88630806211c15a801d002e126c24e84fd0c9a0f442c9879910961194203855110a72b143cf47998b86173c41d82bd14b220fa201c83110560ae4161883f107629b450881b7093a126c228816100e9036606c8abf01b2213c00080a90032005c24d849d09fa192c22888530e1e1cec073816f10ae291c437840306921e62429c6470b2612741e8801d002e1d5c3d08407109629bc5398aa7107d100e1e8864710562abc201482987760fe2201c6470b26007400b840315291e66168883e8807191c2e185cf14de217c41d883f03522aca06cc84f000202a406c88470dde218c36e886f0de2215c353801d002e126c24e84fd07a21e64425846508061e7438a881b14bd1e6624d849d08a20f4427e83ed1052217a06cc6a7109e00040548019002e036443786db0da2215c435816f01ce1ce438687cd093613f4295854d09a6214a06cc0d9067602a41a48a6d107d15ee40d868281b31a9c42780010152036442386f10dba1bbc42b886f10c615ec4258465003a005c24d849d09fa0f442018a790f3915ee24d849d09fa1144343881b10421c5438687530ed61e642bd883e81b31a9c000801d0032005c06c886f0db61b6442b886302de039c39c873b0e1a1c3c3c387a10722090c41d8a39152e)) (q (ReplayFast.packedGroup 6 0xdc1fc40438062010a23ac08708e911e6043847888ef021c23b4259810a096212bc08504ad0976042825c84bf021412f4179810605e201fc031007d01060188040879f08244fd417b810605ea12dc03713ed033601980cc819f00cc06740d1806603420e2c0350389034e01980d28393021412d417d810605f20e3c0350391067601a81c6804b00941e74023804606725f9c08317e5300e32b831f0e4e0ec2600c627089e18ba51bca370fd92a562f48b108f8f00f407d47a78f4e10aa393c679152a19ea030c72700c11c8e02587c70e452ffe285848a8fe71aac5ff47f18fe21fcc3e74bff88ca2dc44f74bfd8fe61fc430342218442087c14a4bfb96de18225fcca1d1669193e2e7864e97ef0f9424c4bf58a561a925f9c14f026205ea5f8c5cb0c911ed640087b5091d2fbe2ba8b6d8c0e1f7e5b687de97db2ecc2ba45e18de611cc31645df8bbe015c2f0479590121e525f5c1bb05552fa62d68b3097cf0d3c17b4be593a61a145f1c34312512f860e082b2972f015402985e2958302d45cb8bdc86f70574560437986f601bc1bc4bdf96e2274a5eec0b5095612425edcb550d091f8e3f1880110421a125ecc0e301c205bc48c803912d913d627c84f700b113ce27984f500b10e961d2839705552f5e0b0837c97ab11942cf860697a710e423a4077865e01da5e8c2b7179f0cf414a4bcd8b962c924f3c1a913cd2f2e36c8ac2958f00d45634bc98be22f1e1b7869e978b2b9c010c021004a12025e1c15909992f064558074977f05742504bbd826a132a5ddc2010e391c9e40487268e5b21743964bb9804200942414bb78c26191a5d8c36d05652e462fd8b8494271b945094b858da22ea2314c6010c512da6121861096b309a431b41df83be16323edc8010fb5013602684e516d12d5e410873990021ce25aac7e510452d4614b89e30ae52d2e36e864a96671bbc53244038cba100a3cfc8010f3d2c9e05082888ee31e3c3b84aaf812e046a544c2610c6d28ce4f98b90809b236c0268b0290e71b4c2f48ba8906327843db481b94661a0a03bc32506ed01365b484ef11ae0a7c026807711de194c35086471752206c3098b330cf1206e03280671752194c350864b0c8e17ec47185930676194c02780510b86232c2f184650cf20c2c1ca88c70d9e2a2430380f1974e1e2203bc04d16d213bc46b88d3099e1a0428080f10cae19ac461881b155e21cc03b88310d062e1440f481b810e0214032806715862c9a078cb6909de235c46985010d02013426780f111c62b0c46f8b51118e1aec34188211036200440e87e30f922d545a588bf16ae192a5aac06500ce18045aa4b4b8b26172c5a54b5785b2191c45b85c902de232c258854c96a301345098b6881e303c450988c681e31adc469850101e20c2c53788bf0692295440d881d0f06192c544c2b5071a0e2c0b78243116e0bb445d40f18c06013c02885e30cf103ae45d85cf084101365b484ef11ae236c469829f106a014435386730cce1b4437086e511de238c463850101e2233c24d804d176212641e887d111be2d441f983cf09020b4407547d18b2a15cc5a1868681e303c45b484ef11ae234c36888ef0a021b9446386e111c6199c33986a7010e020c04084cf0fa22edc410881f10362004408881d0f6a1efc3c184bf01fa2d5c5a388cb16b20f4424a848b0152129c45b80f901e619145444b598d4e021c0418081083a108423d85cf1176090c1c8864501f62d625a3c4a3168d2ede5c688d28fa314043e840f196d213bc46b88d30da223bc28086e5118e1b8447186670ce61a9c14f84cf056a2ec446780f1176e232c25184650a921f463e587d110221f4c3df8825097e2b4c07e8b56976f0ad4043808301021074210847b0b9e03ec45d82c3116d03c646d83d101e2237c2ca8bb58ae62ece5a1868281e30ad4027883510ee019c32685c30b8a0fdc45d80110586067407888b69763013424c864d0b260f4446985010d0e208441188010fe61f8c3f8857311be2d442e288cb1176090c5844baf9546190a5d6c4b50c852d5e19d834906862d5a59bcb370c85013619d8063009a0d241a188bf118609a4181811d0126126a5d5c3d109152ea6329869c974f1fcc3f84ba58b3e2b7a5d1c6d714152e861338636973f0f4424c4b9d86861a125cdca490d052e6605a82b9166a0d245cbcb3d052d284e042808305be284a395c72b00c12e561ec8b9389161edc3f2c7f30fca15ca5c8c57311bd2e3e2dd8642971b14043414b8b8f721f4c412868297132b242a64b8782de1b342a687ff8ffe190a1b1c6d706c52e1640887bf15d52e0e192830697031f4c3e84b7580c621dc0528b7496ff098c31b4b7d84d20db432d830096f7020c04082e516c52de60b78b350a9a2dde3d887c8853f2da414f806700c61394277853881d7018c43b80eb16eb023c0664b7388ca1a0c5b8c60716df206c5b6c81d0fd92dae31c88ea96c7029407d429f853e2d8c5b4c8eb16cf18f446d4b65818e0b6407c4b6380ce018c27284ef0a79292e3648465095e152214fc29f11c6013402885210a5613ec46b84cf16b6239c368864b0c8e164c1718a2905a2299445d88b7117e231c0b786cf04861c5446f8b511196119425885530e231c443e84715848606a452587150fda1822387c0a105190a7e02680510a4214ac27d8653010e) (ReplayFast.packedGroup 6 0x32362d4891a99171bc43a54c8981ca1cfc3dd4c878dc613bc24285670ac2113421a8647082e11da642c40f19070eec0124c8189ba11fa622cc45188d31fe5a08ade98f701fc03e860e86a30d44342429f98f6020c043829f0acd31f6277847e98f7020c043856498f316f43264c5b8586316a1f1c4b107c51e16135878498ef0b0c0b7839098eb068c2ba47198e321c7a1e9c3d3091531ce272847e976b119448943d787ae2ed2638c07f182531be24987b10f3931b62a8845f02ce1c72631cc63098931ae136863698cf1354633412b894611945a3812b0aa131a6230860698cf040c25f4c658072101a631c15b099510ce2a884330a9931860e1859098bf02a40714785837a0aaa205c2f70e921e121f1c03908120f8c2054c25805e00a4612888c98bb0d4c1a889d098b70d0c62cc31102de0e3262bc0090f71116e00487f881130224247401988b61542000c019002e0004071408b8116123a62ac513173515e62d385788667195427286770cf60ccc57a4c538b7e2b3a628c769103e0a5c620868683bb259c19e893c80f301e403e81dc989f2a8c3bb4c4d8c12181c11c8c12989705541d74c498016001c01a4c478072102a231c4630c0d0cce1998a43087a132c623848297731954272867b0cee2ca45dc813f0996311e0488aac9773085c2728bb90caa120c21e8bbd00b11d163a28826988b1e8439d4c4388ca12c42a44c4189fa02a424d43e3876a0f8a46ec8dd11421c7261fc0c7093530f638d845f89a2117c2a44c3b82be14f261cc0c7055930de121884c986b2e042a44c338f822baa618c713104d30be1a78296985b114c1fb4c2b889611d2614c35306a21c72613c5bd0c91276e16c864a821304244ed4c2588ca1022611c5c30c8d308603f807b0aa1307e5218678983b26644bf84ff1319234e469800b000e00243c0479b848621223a5c2eb0c951d1e3a38aea82e305c4384874a800b00143cd4c1b983630744c5850b12f93076280850512f5306e4d1898909fe265a275c4eb133d306624083bb0939305e22684510841305648885ad12c1304e231845d0e39304631c87f8981f029c1968288981b303448682c911e5303616082bf11e1302e0aa817a981308bc0c64c07837e1642601c06900da14e25f1c037006612725aec15f01a12ac60b7854e94eb2ac453a4af986860d3c4944ab18d0e28d45f14aad82b6046a53ac93f14aa249a51ac34f0d0d22ce2328039081122be49289b515f224f22ffc53708aa14f4037815f0bfe160424e453b80de14fa29bc53b00e214da455c06d00d214fa453c15f019d228e45188a7095e12d447f48a792da12cc47c48a3933e241c2588974913f0f3420e487187921072434c87110d1226e0af80d2912f15a42c448938b5a16dc4d4488f84ca18dc0c3828691170a2414782650045010e0408042910f220c48682b911e1220e16182b711e521fe4cc84b3120121ee4cc84d3131921c6438897d095a23fa43bc481028211f243ac0c9055921c625284b311f521b640084a510552176006826710b921a64cf8985094e241a432c037006a1642430c59512392176050885985160a24109802290ab170c3264851867a0adc1c5484d82de0b0c1c94849867a0adc0d4829515520e2a422c54f0fe21842420c6e9180520f62b48ab09073167451a48358caa2ab2419c6ad13dd20b62ca857280272194009482b90a221da40ec84910e92046420882a901321b440e480190b220423fcc86910111fae43888008fa721343fc47c390721faa3dfc8610fa51ef642e87c28f7320f43df478f908a1ef23c0c8550f711dee32b8a7480eb20d43c7403190661e0200fc01f0061009e4168026802b00543bd4043803e010a01fc01f007d010600f8040807701e4014803a8017002c03a4009801201d2003c00700e9004e453801290ef224c00948759116004a415c8830025207645780129023226c00948099156004a400c8b300251fe644780128fd721ec00947d39146004a3e1c89f00251efe43f80128f7b221c00947b9912e004a3c7c87700251e0643a801280d701ac009406980d2004a01bc037002500d601a8012806300c40094027804e004a3bdc82b002501b60368012806700cc009404b8f02012a002c78100091d7e3c0875e8e131fac38447058ff21c123a6c7f90e991cce3fc87328e331fe438c475d90121d723a7c8090e9d1cd64048734811b2004046477590221efa3a4c8110ee91d1e40e87bc829b1e3c0a647458f1e1dea39fc78f0e7d1c963e98724825f1f4c09747218fa61c82398c7d30f851cbe3e987b8829b1d240a647258e8e0532097c745025d0236397808c8e431cc4046404b8e4a012a38fc71f00951c26390804a800b1c2400247058e0a0012558c00b156127a601589e8835b00b40d6472781061c9a04bc09716b90d9e01b8366955b1ba45564c058d862f525f0c6570cf52f4e1358be094eb098c53a4acd8ad62b32571c56b15c5091e03e824682e301ec0b8409d80320272122c07d0489064e00d8192817b00ac05e41b1805a06c21efc02f07bd0f8e01783e287c300bc1f043c7803a0f1a233c07f08cd027e00c809e88d301fc234403b802e00ea4f5c63313d52cb616f870a9543021c5e94829806e20a24fdc5c5165927de3648aa0812b00cc04a43fd806e0ff21fbc03707ed0fee01b83fa87f3))) (q (q (ReplayFast.packedGroup 6 0x8401b48658042219227ac02109e913ce01084f2906b008455b480180422b8233ac02114b913a60108a4286c7008441a4147804213a202cc02100b101d621e8024804f00843de8147004e18cc01b801f00ea11f421e802511162b8400983630cf619d42108cd700422f8c41586e50da21b8c2e7881d0fd620043dc850515d23302445c147109519d601087bd004e01b431084790dc6335a1b1c2170bc609ce1e6847c828f1ef466b802109de2004013866f0c6601d433a8ae7002613940198037028e1f4c24e8c0304e61e0441584ff0f7a01ac03686471846173c2fd87b9170a1fac34187271046344c40e41478042009c03a87bd0cde18cc33a8ae7002613bc40084e50f02133c2d58d23105613fc0a382738d9e1c9c40e4147894611946624027804200cc01b8027093a20aa013c021183e1fe413980131116334427788010d92298458d880517021fec3d88a3100da13dc23c84e50f0201d427a8207099e00cc01b801f004e00c400a848709fe300c6858a4b0a9a15243e98163028e289c07987c302de05ac59a881d1826204413483630f1e0d443f54c1f99a213bc40084f704e6004c03a8c1f103a348c3678cd51055348e0108be299ab008466884f900d213bc03a84f7183e05f440e880100da09cc23c84e50f02133c0098633006600dc00f84ff1a461f4c51384210b9e1ee412180f30f8605bc25382c30a9a1f54389839318ee0c2c66a86790da21faa60fc0210c661b9460f4d2380423344272878109de200427f84cf04e6004c31a8035006e128c2328b470f9a1f3c51d8ba715ae1efc2c685930c0d3346319867d04f611fa4f5c20f0391222e0108635006a00dc2c9859d111509e611a81f484e700843198069006600dc0368d231a5a19dc33e8b190d4e1b843fc827304f2127429f42798c6613244f58135826a046a139c02100ea18cc52e881d0fd633545308801006a00dc00f87810a021a1c4108aa31636164c130827904e607dc66887bd0b2e1efa66ac34919a934b63de802100ea13d4319833515ce1b8466b4d238c6613bc37386769637190c31c88090e4e098440e82bb102129860108d22944f11ec20e488b8b1a1efa393c7270dca222a393c0210e4e004c197806b00da289c53082b505be0b6c16e82cb0ff209643e18811042219fc33c86310ca6195c3f585fd0f1e0d3c43284ef0f7e2004259883894c3289c393832f14c22c6c3198679042232f621f85e29637008403a8287041a13d2530c021144e1c9c197806b0cf632f43198259050e07a4530888a944f00841978069006a00cc0358d31163619ec3198a271a592c6e010803500662c6c6978261055d34be010832f16360ec469b8d310e4e01a40358d2d0cf210fc2f18215051e02946974d37804234c4197806900d601d40298d3507620b2c69684f50eb534b63298d2c9a6b0cbc1cd813d027219ec699c633051134c61978b1b075534be277817a9a5b195c1c04d2b827a05ea393c72716370b7c445cd290ff1210609b811c8e4f008403a86e9065e01a401a803300d61c9c12a8253108213d433f484180422b84011888b050e0504319867a8e4f0084374832f10820eac1d88b1b0e4e2b84319813905112c6e58d86790c660abc1c04d298c761ef2693c289051a0b8c0114d2588ca2f7a691cbe310d9348628a8d1f86961a2a58bc6d5162d347623684409a3702d40704d1982ae033a68bc50b0d051436059850c9a2b041c1a0814c8a1b14342474d13974e2fa2688c0cb056529ce0548a729a1f142c2474d0d8a161a1a685c4ff091d342637286489937171464d4d0784520722682c6a50c2e1a82248c3d90ae620c42484d03845a06723b2c33b0d091d463a887649a030c941464cff8dc22b0a67ec243160d33ee1b7830099f315f431b4513953e0e321eac51307aa122a67bc15101a533d62e2864c99e707142c8435586aa02c414b4cf189ca120a677c5010d0e12fc19d80fd060533b6384877c95271ba4549439585160e541464ceb876e10aa674c7710531339e05d848e99cb0d7418f830099c70cbc14643678dae0d9a670c6d51751337e11d86089737144c5cd4cdd8a361a8266dc4ff19753366375867a99af18ec3fc4cd590220d0c134878e99a71bc45324cd18c6a333e2c4858d0bda0712666c0c502f9332e176864a9993090c0ea485184862142663c0fb01ee05440be4cc58a922ff65fe87ce998710243cf89de9983098c3c7415582aa05f265fc6bb0a0a29d265ec3350cf619fc3198215050d32ee3678b4699730b9465bc0a505112f7602a80530bc90e160d480b507b2169c01c8bdd0f6e1eec535873f0ee2076c0728385053532d619a833700b1280e33c8677066a0cdc5014cb3864e0ca427a8059087a19da658cbb909ca19ec33b8327065210f402c4caf8222132a656c473084132ae1dd83fc990f0c443cd4205844606041024347852e08941a3806095d31ae45748b6f17d10e8e27786770cf6085c6438059087215742b383a3195305540bc4c87827604fc6434ca785a20b3c43443c788620f1a652c8d70012001c4004ca386ea033a650c2d10555327e3ef8608993b055c0664225852e089414c4c9b83760b5c0fb49fd981e27f264cc009001600ca64bc49d08a220a264ac4b509562612287c50f0d05324e285897e9923094c3154c8f8dce19ea5cdc3d51735) (ReplayFast.packedGroup 6 0x359606482b29ac7003c0674d618bea1a926a9c1571aa5357e09c817888c30fa424c43c588c20f142004d5d8bde1a726adc5cd0c5d07be02681ef007d0a761a7829c9ab311dc2ae4abf836e2afa6abc45114e5354e049811a9a3301343508c990d3933b615c833d1791289e0268007144d33a62b9859b0b2a247a672c1b7055532fe11885fa993b0134004800b000e202264cc15d04b5316e11788aa98b3032c24d48ab809a22aa1c2c4ab0709301e1c18cbe94670ae45194b8789662e1a43ac6b713dd17e613688748bef013409980588b4717dc03985f8870b0adc1c240eb8b4603aa5f0c6bb18b52f263638c5891bb217c46e4b87858e2e1a428c6c510a12dee2f68c9896d7196c6724b158ad6301a1e3c65b17910ede1db83c6961f024c64e4b03809a0024003800b0f7d2b1e0268009000e002c40e4a9995322a1a55bc0931a312a1e0268007001600244324a73809a2b1a455c009115527564ea8608863f0c7c5f04a2f869e0a52509c6530c6d27ee1218ba70c1123be32a863691d71ce43aa80e514e60762473c6690ded238e137863691bf1b9432348db945e190a46bc26906da0aaa465c0a50905231e13080c7059e0aba461c5b9161521461888850917f0294170828a91770b6c14348b7831207123e3ca3b104220ca3c4cce90fd1013602688da862b311c1e1847c853f0c9433e408799da0c52031c1b30555013e17080a50f8d013602688b70c762dec473404d961e013c471806311de013432986d30cf618ec473847f0502192a027cb0f00c623bc026863b11ce0144463829f11ae1b3c0b7806311de194c02686d10cee19ec043830b009e237c2ca8325118629bc45f833d071a1e245d38be90c0e22ec23282e30c9e232a043c6d1056a192419788c705862adc45d40518ca61b5c3ad404f961e18ec4738087009a018c477804f00a21b443298b14810f018c4778b030db2021a031cb0300c6231c31e8a1311d51bfe511874b019902162d9816f0486119438885508103033c69d40198a120062033c2d110a9018e37f80630b260214040806511ce16c42cb88bb11be0b3457240658b261222031c0630686230c03286fe80c718ec47389fb11be1bfc5438821168215d40cf806300cb019c5b58b0e80c70e0c340806500c60df46a4c26119412dae32b8b5893f71bfc5b588bb13f62c0a5b5cb6b161d320e0c1802296d71bfc0e5863b11ce1a04130838300ca018c0278b6b0cae0df416882ab0382008c14386690c952dae37f826100ce18da543c29f150e235a37fc8bf0dfe22ec63f88df16d62c0a63fc2b70b3606a42ba8b758fd21dc45464b6b961e22fc37f88bb056e0d2414f88d70d762dec34288b7104e05bc3898391048633fc47147b58f6a208251bca3717d1233e35d850114a91bfe58186ff11c6354c5e646ff960622fc14f88d7152e232c23286ff119e128c5b588b705da35225b5c50506921aec5b3c16f14f22d863e485508dff013437f4b5b98fe208214fcb5b053e239a37fc47f08fa01445ba8c8309390a7e37f829e96b72d6c5b54b5385b21932501c23b1405021e04380850bd22d4a28ac0b30a2a123a37fc6ff11b5285e2dc80390586285a189c31307152d6e14f86e316c128ce1a489dc8e1b195c38649f3814a31f2314c3bf07f10ff61df83fc8bcb1b5433d406780ce2d820f2c2b303ca0ab2075c4a91729020e4f088231065019e026847f0bca236c46f8b67158a019c47786d1161d019e03388e311b61654028804d08fa0ef40128b6716b6021c04080830c7a1a0c475882110461b945a08ba7118e28cc5f483d101d5019e026847f00ce179605089f280cf0144026847d077a00942e48b670db21b84043808500ca013c03385e50c51355629e849a9aa71b8458746ff8dc62c3a041c087010613f42af88d70c621bfa6a8c11909952d9e0268631009e01446a88b67162a23aa6a8c647009a01442e4847d1a9f0ef40124b5b8d4e2d9c4758631009a19dc027805116b6178a5dbc59f19a12d6e3538b6711d618c45ad88e7009a19dc5db8b6711d62d6c47386a70c62013433b8087010a18b42e4847d1a9b0ef403a4d49810602040318d489a971ec41ea4d4981f603e404780d29a8f029423f4d4585960a226a1c5cb05ae19226a0c6b10d0534fe5a489269a7b209c389838a9a770abc68182ac9a630a2c143813f1a6134e613182871a6f0c8419180589a63085c02c4d2f84de09c44084d2d85c60b9401f4d138e62209266bc231070201c42fe4cd5945e1822668c4ab1729331621f814300b133061318cb6996b0fb45048c530b1e225c060856b006904c626284c70cba053c098811a9967195c33d867706522002658c4730ab932662e081b90b1505ce3778c49075a05cc02c4c498dde094c1d54c1f8dae194c2fa83650d3d304e36e8a62980722fc0048007001620425f1c80b1412057c066401d84ca099c691401b803a006c2b74b858142029c08e47c3916e002400580070f852c6e35088a705652b9e5708295052e06a405a89029093090c367884895c31ca44c04ab78b96013c02885e29407090438e40218042280a530c021196129760108cb293fb00844fe4a43804232d2513c02119310e8e01083a291570084624433380420cca035c02100d5222e01088aa80d300840344033804200ca036c02100d900d60108034806f)) (q (ReplayFast.packedGroup 6 0x25244d38933133234944b74a7d94f21f5a0c2c655030a29f40cb85d894fb08a4118833b0b26170431586a70dea0e5c606835f114629f46f24e4b8cb201bc0068e3c9c930dbc1b880089c8f1aac7054e45923626944998e438d0a39065a18b489c2f385c71fc16102b2131a70bca731c2e38ee319818c9c2f003408d84ca87330dd41b98008832b065471d8399079a01c403983811c2e0df271ec4cb1c472c8423f4e1788fe38161358e37014e066402c4b218266046a4e4c9c912ea2614251899e873301c40ca80731c760e04135837d0022003419d802500aa10d408d84cb098e18c432a84fd0a52146422a8b211c2e0e642ea81b31c090e661cc86ef0c95385e2c98e231c2e1a1c7148821168218ec7174e3b8cb238e629784c49c6f0cb4597c2cb050d095e2078498832b19740ca826f002238b42e4802500ae10d459782569c6b2d0431e8e2e9c6738844e042578cba131422a84cb05f209bc59685cb00e6095c3158645050d38c64bb898715be26ca717c97f134a2b7c4b74e2d8cba132c17c867d1c5738a46fdc6391bf50e661ce83990c55385e7158e17137938ae35486b3134129f653e8e28981b0b7465b4a7d981a29f43214e299352389e31e89bc9c4726fc31c89c09bcb37944df4e178d5a267a0cac65d04de065470484cb05f2044471185cf079a01645978e169c4b06a45f64e238baa36ce1718db29c2b25dc70a89b89c4318f44d64e1f8c7a269a70ec9c1130e14144d04e039c0625fa70dc99b0a0a260270cc9bb130614144ce4e1780e60864596825c9c2b27044c389a11366384e6b38ba49c1f260c4d78e0f172538464dd8bed135d383e4d783d912e5383670689bb0d5a2672706c6ab0d86268a705c9bb0d5e2582703c9850a0a267a0cac65d09960be4088826f1c0e0f3402c826f1c12174c0ca821903e234e2704c56b0c6d381e2e885d90ad606d4702c1970319380e28289989c03269c31d89b691c715ac4714dff930a18ec4bf4dfd8d8a1b0c4ad4dfb8c7626aa6fcc1ad052937de31e87bc9beb09c41844ddd80123772680c2631a0137ce21d832c91b716d4162824311b537c613382651b8d37be4e680a508fe10ec27a8a431bdb066c14748db8d9612bc46d8b088213040c0844deb9016282429a8533144d32d62df8cb49acb194c3698dbe916724244dc88b31341344629a85331aca070c688863504d6371c2c84d1183860acc6888497162935961368007038635926f4caa31759379e1b983750015378e2ab847c9b4717cc6d14dc787e600da688cd11056635946e38dcd1bc600ca688c3751a21379631d89ac9bc70fcc2c8430386ae0c0a6f0c0c91b991af635e89ba9bbf08a43154daf87860f02647c6771b5e323a6eec00700161faa6edc36114e60984165835f144e0aba6ecc16301c9375e4b386cb13751d363a6871e9bab09841668bea9057002c00380091055374e13082cd1b8537461878c7097eb1c5c01d4a9f8cb22fd2259c4b30b6e2a7c6da4dcf944e03240de8bf7006507260fc81f7041a0722672c261059a33926e6c56b0ad200ca12cc20d04b1372e0e183731ac218c42c54dc99ae611fa6e3c5f30bea289a54fca9f0c8537161b6865b0d49370e0dd82ae865b0cb41958058827f11fc23e813f087a01622f2c4ef0ca617926e0c5cf05ae1932698c2cd04c234c2654c567195215726dfcbc51b5e36ea6dec5c914a136ee33c867709ee290a6dcc6570c6d36de16f8a009b570b7c4bf863d1b5536d6367824318ed36ce0cb82869b6319ec33b8daf8bb6290a6d6c63d12fd30b62c58c2d0b1936ae51f89869b5313bc58b4da78bea1a7a311c6230ac13696183815902390c760bc855e86370c7418d805886530ca4193c32700b132ce212871c96bf1b4c65945b1850e2d7c14645a5856e06845464597823a01640ac8327060105ce0b9891b0b4a26920b9c5970b622472026c04d02e533160268cc49a5b01346964d31809a34c269cc04d1a7132ce0268cb286cf01341b34021809a0082530c04d14c129760268a5c93fb01344fe4a43809a290a1d1c04d07452ee60268bb8866701341994009809a0022003c04d000d002e026800a89eb013427a44f3809a13ca396c04d0e592f160268bc4906b013441a4801809a200233ac04d0ce913a602684e886c701341b14147809a051a01fc04d007d0106026804084b7013412d4059809a0162420c307060205644204da387d6163a6d0c04d1156001c0058009006e163a6cfc04d09ce138c02c4d9d89fe2b5a6cdc0a51b3304f423f4d97858e12b43214d87814a361a6cac04d148619e46c9c2150519116e026800b08b52c86228845516412f06026852f0a622f026c8c43d087e120a6c7c9bb06922582502ca050af1363612181db0eaa1e1c4284d8b8b3e2f6a6c4c5610aca10dc23b4d37809a34da6c3c04d196e0a2c4fe82131b0b050c19c4d83842e08541474d818ad215ac3dc4c57809a002c62b4c99809a0abc2c68c990b1535fe09b8d529afb1af436089609af7126c6bcc08f019935de31a858d112e35d611781c49ae7013427684f100b1279e2d689e69ae3128c56b468b8d162d0c2ba4d6f89c6132a6b6c6b914a935ae12086088f1f0134004800700161e3a6b4c93f0d6a253a6b3c7e70e5e128c2828ad68af306a42bc4bf185d21bbc5f8483187b212ac5d288310925) (ReplayFast.packedGroup 6 0x1aec4b24c918d5e1ab44ad4395830a08b62728e2a8103061421d8c8509ce0d9424c84e51b3e11ec26e807300de08c411682291cca3a44007801107920ef409b84cd0c6616447158081073617540cd839487371bbc648408186f205f404085d50dee39fa040c5cb0c56010c322839b01013a460c284dd08760d946cf84e5004a38ac2e485cf1d220de4532837904520e5c1ce8219033221740354e9186be385e37b8a6e86cb06142728d9f08f6139c26e843b099e196474881610d2e1a6c295852f1cfa29cc7328e2b06ca37de0058419800e32740048df686cb192c19d822906e60d94315817d08320f241de859105c6175220cc2b5004a10642e785c31d3215b4562818701a60864079830b109237f433188130c7a1dac70b484992a2268449d8965136626e442489229d3318dc5d0826500d53a4632c81851d32003c7484e998cb22f0c0c284e509ce10ec0128e2b0b86133404b811a9d2f09ac136806c9d2304dc2664e898dca1d2a72bc2531cad04de09b81590235390e69b828c8f7f204440487eb00261ee43df86ab1c85327e3628c9e9d0319742624d518cba3542387c2670e1d38de1308e369cf324ec4d98b49124539c6143828f0c662c842654d3f929634fc4874a878bfa2a1a354c6a9138226f435889b89cdf354c2634ae1925a2b8448a4e47933638fe4988b49123138e6196828c9c17382c72386c512cd000600088369a53255c4aa895f174a25821cdc0f3054a03ea1acc07306ed06160c28e3f07361974265811905f20bf433e84c51c720d641ae8d289c730e6c32e81850996046426282f90cfa0bf471f8e711c720dfc03583bd0c6d38e632e836f1c7239ba738c65d06d20db4694cd290a3239be0058e709a5318dc1de8e60873738fc1cd865509962f665908c72873738fc0c28e6f17b23a04694838119ae01cc1168e791d12145c73e8e2b0de211fc59084cb0c62164432582e90736105c2ea4e899c7e34a41c080730a7e38ac23f8b21099618cc744838100e614fc23f8e8f0baa20a4174849d0c9635e41cb8cb89d1f351c23f8d790142371c24e4d299c7e0d7c7478e9114f634a2749c26105153a467478e3f1d2613f41e18e2b05aa11fc5118b21072e132c3198e971d320f242e78e9111153a662ea8e8303c20a1a74bce0d0676164c2e185c51c661a1c41088230fb62e9c74b818f050d3a5e2b78e9592de246c4cc88c3134d3a4e1af8e869d23023c69d4e8f9c7e39da740cbd91d02334c7154e8d968a1a32745c2cb10b13a065ec8e6f1c7e3a041c08073046208a4732862b0dde38aa744c40f07921274047806a9d033a045ec4b5b96b61a32743c52900163a160038d229d0338ac3778a229cdb126c24c8a2701920fbc01b4bd99cde38fc0c2837d06f208c41168e7917b239b428b8e811d0711fc5088d470142033a740c0731cfa3a042e883c908fe02840354e818b2218c42658b21190139f62078e729cdb01cc37b853f1cda39f42e885d51cff0b5c3254e7d881e0f2424e80c900d539b673e8e6d099539f6318859108fe0eec050803697b338fc737837d1cf208a4118807306f20cec37a8e2b16af1bb453746f589fa399429f862b0d4e1bd423f85c90b9616f404d8829093a02a40638e7d12ca270449189a1121225dc34282c309622d5c5ec4e7d8c7a39ee4a4895d135a246c4cc890117c32f843444e7980de39de73684c69ceb385471086851c6b38d44104e7387760fda737c6591cde132a738cdf7193939be0ac8e6d964211fa35ece6b0d7937f66fe89610d8e2672735ce1f1cd318f44b78933134a25fc0f589009ccf0b841444e65882e10d423a4e638cb21312694c5191a513986691888a99e717146794e5f800e004a694c00b000e34a422d4e5d8d66267272dc261153539664dd89a30d9226fa72bc6e90c55395609a867c8d531aa44df86ab136d0e6e1ce839a964302445904e2d9372259436789a09c2f24cc4bf89dd12010e6e1cd85669c1b38344e089b90d6e268219cc1310abd065602a8057067106160c281951c7e002432e84cb05f204441378229046238b470b4e4b938226e435c89649c5b38240088e231c5a36cc2ea83cd00b238ee0cc82189c5b172431584350049388e322888e9c2f38b40c2c1951c7e061400446bd92ee26cc4c389b9121207ac49d46a98d521af20f5c0b510610616725822d00de00341e18593030a07ac70b8e23031e38ec2e785c908fe2c8426586551caa1a9c141864a9cab38cc27e833b0d0e208441187db174e15bc4d3891b1c8a18241af8e5384862572728c35f054a38f637b864a9c7701bc0068e3d1c6319547154e23801a38f43188e3a9c2f388c26341eb830a06547258229046201bc008800d004a0fe402a84350236132c26386311c2e394471886a70c5617540f5864a9c63394427e8655045208c4037833b0b26394c72a868710422d0471a8e309cab003428b847f093a065c0c786550c66164c2ea862b014a0a0c37780cd1caa18f44a4895d1332246c480868517c330c45f04e5592ee248c4b289a112121a1425882c302de00e447588209ca719547194e51832e175a0c2c231030a103c58a41858ad60654725822d046201bc008800d06760f0c2c9802500aa10d470b811b031e132c263865509fa2c541fb8517092e11fc0c285bd14220a0c32586a71c66393e53e856f1c9b)))) (q (q (q (ReplayFast.packedGroup 6 0x26644d3896f0fe625fa734ce91019d27be70686f714de27bc4d589b91246259475c8a3693df383431e899912fe141473d41e586723b1c4f3808113de079229dc0730a7527be2e48ea50b962ccc21d805700aa065471d8cb908fe02844f78e6f0a5a14a41fc849d019a0b4475d49ef8b2627bc5378e33081f324420749ef8b261a9c3228e33050e320c650840f9e2227ba0f2c3391d8e279c040840f03c936ae07483a883cb009402a843b0baa0b8c71e85d508fe351c76681e51e0a38cc70a8e1f1b5639a42828ebd8c7a266271dc6331d79103e20783cd1d8e173c16f832d10ba38ec23d8d9f051e066420cc06b00da01a420c4e3b881e0f341968ec705be0ce4040847f1a8e029c76680590c660a1c10683a91c7605ea207c9e706721bdc76385cf1c1a164c537840f190e3c4431e8edc990f26cc4d5892312ca31fc49d440f990e270219ccec713ce02041e1859309ba103c2e185bd0b8a009421a8eb31e12146473e83388f1b3bfc2d1c1c305550ce66408ecd0c623acc28c851d150e13f43198f0d0142334c19c806b1c1630240c78e3314ea208441187db174e15bc77189a6881f3b1c64084dd081e3a943768055086a159c32580ef05be32a2207cec71902137420780250baa3b3421a86331d66146428e84190142334c03581951b65103e7638cd31d8e320405080a709ba351c2e78417081e279c04085931c1632a43228e330b463b343c686331d6613f428e86831d923c464108e79168234fc31e8f0f92660d3c7224f0d80ae09841688ca119a6320c0ca82869e1713944324f098a2e3aca783ce7913813c16737852d0a5235e41fc849c9e0711dc038844d1ced321e4a989b5137624944b38c8712793bfe32282d9195139be737849a93cf3b1c32c8eff13ce170c012843b10c93bfe76386d11771279e7638a6901023b1c4f386591d4a1b6468280551ade1a7c298852f0be23aaa4f3c65913ce00942ea8055087606541718ebd1d9a0a224f3ccdd1c5a19642e78eff12a226ac4d989b912462594432847b1df624ec19e82b713cd3bfe2e786591dca3b5423d8efb1dfe3c0631e89a49dff387c31e8efd9236257464389329df709841688e931df318dc0c388589dcb18f44a441eb9282252c4a6894311ea07ac4934e2d9bfa38b275ec4cb18c62aba66ec6590db633724f2c1a913ca2f4274ccbd11dca1db25e8c1a917a12a7e74c8a9f08a60fe275ac517098939e673c8b431d69325675e8c95095a25a277bc9410686255245dc32d11752ebe5d788209deb024c0194ef38f461fd20eec1dd12a53a460af8e909de30d2449f4e079c0e26fa748c157098d27be4f78b9d12a23a444a34eef814611fa776c261059a0a1a775c65909953ba64cd8adf12d93b9e31c8c9c9dcb27842bc4ae1928624b44ab833d15c11d3661088d483271d340c94ee38ade1824729ce5312353b8604780329dbf24cc31d89389dbb25244e989329db717d40dc85909db3066c1434ed78c7a24ca0f2c1e50c660b3415581e1036600d40478e749d8309947044865898a132c760847e867318c44328b150672147428c80089dab196426284cb08fe14c45904ed3927e0d244934e3b814e028419680591c7601a2768c49d011e348a767cc7f180527be4b3895713de256a766c4c51d82132a765c33d12753b2615682ab006606f45134ec79c563b162728af51d8719542658c731d83056c5904ebf96861a3275ec8fb095223e275dc5290a5a12742fc8a270f0a348a0f2c63303c93ae64a8834f127533de07d885d19ee03da75bc4170ab93ad64a889d312753ace263855f029e39da758c94906862572757c02508761312756c95106862592755c00702353aa62b68009031617c434f862504653a9e31d8948830b0cf44ae4081810219740c28e9d877a2dfa3c6c51908ad0e5624c8e9d093906160c2843b072a020432e802508f6367c2e182631c8606643c64ea58b920092751c22904313a861b7852f00153a7e4058a091d3b14a45134e9b8c6e09c41378d228d8301ac1bf46bf8d7e26844de86cd12c91afe35f89630d8e267a35fc6bf0d82256a74cc52b0931390e1318e429d2f05745134e919066250a73fce7f1d16267435c895a9d171adc35d89609cff268c4dd86cf12cd392e35a86b112c1382e7058e4a9ceb0b347494ddf928602d447a4d7d84621a72259c9e116910e064cf89b70d9e258a1bcc2c709650d961b28d7d136e1b144b1436592ca26f436589b885530b3c7494081830a10ec26e847b06ca02042608161072a0aa429f807306fa0e0416a8a23072e0de41e48e9705110de66a78a8885530e540408161030a0d946cf84e508f6137421d8c850a5229cc24e8a2704620aa472883791bbe0f2400e82df1c2f0cb41444ddf990a353c2c885d505d2335e0cd832d051d0aa6040852902c2061421d8c85072a1274513823109ba399426083651b3e17241cd8d4f0c6e0aa41bc47bf8462377a040c365030a367c272847b09ba10ec19d8593072a02041e485c90b9e170c66b82df065a21741478289033209843df4cd79c2e0de2040c3950102061421d8c8506ca1264272847b09ba0cec2c98d4f004a003c0088137099a18cc73f8e0d1d2239d42e28e8b19ae33ca748c37d06f21bdc038864b0bfa0a8c16b85910ba939fe2e585bd1a062ccc1be837902ba2842648cc911342) (ReplayFast.packedGroup 6 0x24dc0d48e1081eb03d42958517009a130c260808105420f240f28309021a09c473042a1809a13946cf847b026203d4296852b0a2e188c26184c109fa10ec04083c30b2632140128d4f093a003c31b86250b8a0a8432286f7060a3bec196828f031e226c31e856f13823ae453e489b935a2524499834f1c9d0c6e70f89b8860b0c6c18242a18c960a8417280cc8c4b17546d5864519ae1bda07ac04d09ca18942978e7d0a6202040988cdd0c46013426084fd0876164c273847b01ea170c2e280251a9e010c007800b080a18dc2fa86dd0b2231840aa819f113603cc1318a910c7a26844bb8923130e26e44b28e5d12112a464a4891b135625bc4d3895d1266240444180391b1903d63118625009a367c23d84e70262020466e84c3098213f454889e7001e0f242ea82e3033639d45a5889b02aa03d435e4625809a1394312488b92ce24944a989e512791896312853b009a10ec64286230262130423d888b00220ef471a85c51dde3bec6794e5d894602121d4c3af0c8a0ea271ac62511160f2431185931673385431e8d671349222e02684c3098202040f2810d061209c4445462589ba0132311c131009a130421d80810b92172c7528043001e139c23d84dd0c4a188c2968c191df62ccc06681551671189636c8efe8c470134098843b09ba139423d8ea5001e172c2de84c3098202042c98a911df6226c59986f4898f2504489897112562f444aa44058a5e14c46d3800a85f71ac472e424b8d922582098c22d009904465c08b46821b09bc184404d8102101400783bd02220bec125804d098a196431980111d02131c0078131077a0eec1e483cb0c4638d41718625021a01640cd88bb1c7938d62ea8e7700e201bc7488b5b8bfa29b467946239e06157a026c5bd0b96131432c863300223a0400781310776164c24c83cb0c4601347198b5b00de3a440ce82b3081d2d6e31984c70c4b046c590813500a6349a17dc6550cfa132c631863705f604d2125ce9d1daa3a74312840502220204125478d85be0a1a125ce3500de01cc1dd8011001e0f241e5878d0a7e219423f8633093a2d6c6d586f7065a092a6d5c64b19960b5c066424b80de0ba455f824b1b5603325adc06f0baa3a3c0e18ca08f1b38d403983c9079611dc03784fd0b26145c23f88651cd21a9c3788e330f1a17145ad8d4719ca39aa3c6ce330c6613f42ea80a70d061e3441387131ce2248c7568965135628dc4dc4e718c7a252448d89a712ba21444994e699cf2159a71ace711c1a13f41de83bb0022003c2c983c9079621943198f051cd238cc77185c51c2a38d43414ee38dee3bbc2ea8cf313b6229c5364e699e0a3b8c02c8e69033622ea734cf051dde175467982d5055a351c7344ee39dde3b8c67985d505b6303a777c4550bf93b8e16a82ad1dde39a2738c5190a3a002a717c9990d86269a624c63d12dd189608886250caa3b8a312ce9d1c5e044420280810c4a1a9c77f8c9100220f2c026c5cb065a0b7c624804d004639c2782c52d07293bfe32c852f0a621a7c2f8800a8deb38cc536840e8c4b04440408405002238bc74e8b330b7a172c27e85931daa219471986331dfe29bc6508a6d0c2e18940ce8e9100e61bd4758863d1d593bfe7198f1114e93b8e3708676992332444e089a30d8e259a692c2631a4938be08886ed1c5e195433b4e2f8102044428b84fd1d3a38bc66e85bd0dda17242c98a651c662d6c3578ec78c7a25725adc9771366261c7568b5a9cf311fc325813914ca03bc0bc4e2f8a2e13f466e86ed1c6616f42e585c90b261a0c4108b411c5e18f45378e789d3b101432e8e9c9cab18cc16682888c47188c2af4111880a003c0888e2b0caa132c6318e54957f18cc55f4185830a2522725cdd7137e26dc35c89629baf392c6eb4327864e26fc4b186bb133d0c9e19386b50d66256a193c9a30d9a259a088c4050796197426581111c560c9c33e4ebb92720d244b14eb592ba2954499462b889a11543154ea98d86004a6b3c97f12de26b47178d6713313a566b38ade9cf71b641e34e3b8da638aa6c7cbfb0d052cb6137856b031a06fc0044a8784de01ac0368069150d1c2e6c78936880b079432e808104c638ec0f2865d053e098c23f80a11d7611fc0508d471d6a079432e8e9504c6020473d80251d5e35bc75484050e16222a202c52907f21014587849c8e173a540f2865d053e3ad46a3808108fe39ec75784fd1d521c2c2e580a10b2639a45368e3316fe061c5968c911c8a18f449189b31c4a24ea722c93312ba0d24722470b8baa0b8c0cb870b1c793aa627e865d18c611fc0508d4704c62a7c2978637080a0a7c75486bc9d6b079432e829f04c632040508eb51d77382420c4eb59d2a320405080a70102351c0f2865d1cf600947578eb5086a13f47348a6d053e098c180831919521bb435e4e7b84c639ea74ac1e50cba0a7c7154e7b879a349271dc43b1a4b34dc18047f3822e0c22202ca6d05a23a4476441e59d8a079219cceb11c8907964f38ec701020ce40f285c3004a015421d85bd0b8a0f0c2c98e3b1c1a11fc6a380a11d9a18c43f98e6f0a5a14a469184fd150e06fc65080cd093a0f447198683104234943cf89771372248c48489a108ca00e42024d2590462e9c31e8e948fe711fc0508d471c1a38cc7348a6d0fe625444bb89b9127634944d047f38c7a)) (q (ReplayFast.packedGroup 6 0x274e48f89371c82274a3f1ca1114da067c19d87e30ae9341632c8f0c99ef3b8442c420f841a083c1464b55800e3412529c0a505ca33da30fc3d914a5132678b8ee30c3e1bbc35384c90b92164c5aa8951138225dc4b28b9d10422d042b98adf07a212644c34b558c3e3b8c37786a7099217242c98e211e3218f44b78b5507b225fa78cc49907a218f45aacb551e31187e78b861f09923b8c2e485931e3625444bb89a11e3a38744c38f1f87b2128c5c94f1d9382126c24c864b01520f4415a85730fd21dc46178a6f12753c6e2c98ee30b96132430f863d135a25244cc86ad14de3c3a78cceb10d09187e26e855d08fa187c0264f17934a2c8631e89b28c270fe40ae84e7801e033226fc4df0989132677186d90cb21a8437a869d0be2184c02684c909ce2c82789c76b16823c4a74ec95112ee248c4b28e9d12753c5636389549e272b7c2634f118d961b344ce424b8496256a4fec9fd1db13c3624d8d7f898a35fc2664f0993c62d223b9c77305ed3c164a6890f166224fa77fc9af1ddf258449b8bd1123d3b8e71580811d9319645944ebb972e19f21acc07106b13ae6038800f02361332756c19b1dd93aae4a4831112b93a960a9815d01f1385e16d8e1695af15dc3f3872f15ad39ae73589b09d3b0f6474c4b2197861e9a264c4c9090605645904e6b97a224e2698c51b01e93416004800b0f792c7e29586590666126c37a8d050be23a5a580c07100e617bc1bb86a28f4f3aac266456382ee158a207c053081d1d4617080fb03da0a3a199c6590a561a7210ec0c1006502060408de4828f27845d38575043e1822040c147010208744d386b11351087604086a71c5619540a3863b136e1ae435b8963133e13843ad41e5863e0cca040ce2b028e174c0e5859309ca02044d389a51352351c45d890103ca21fc37c8383160220844118b4115462e9c2ba86430c120b0410e8181041209143a881b083cb02040a385d11c5613944d48d47120222ec4d289a70caa1bac432895d1cd60b1c4bf870d095a0cec41c40819c56051c2e981cb0b2612dc31d89b703ca267c45d86f907062c04410882316822e9c04084630c12181c22183b9043a08243d34b0189ca195458086829177139432a867b0cee0c94521843d14f9079631d81470ba238ac2728d47120e19542e9813103ca10f452185e310ca2c7c0cd88bb1cd6258c6988685130a24e4747c8210ed628ca73cc213041e07ca58fc6eb163d39c623c841c9cd7145c12b81309cd3360c6cf4e659aa6367a6f9c9cd1be60f2400e4df3939a351c6f98c0c827704e409d828897ef2fdc00e4e5d8c7a261a727c67b0c3a19f271ac26f0319312e0b08c4a977b19542728bc50cee2ef440043318bba0cc433f4ca5801632926edc2db033607ca6d5c04d08f92bd62728af480c709ac03148bb84c6015c190819b11763bb44454d538642066c1318286828f354c30e8e2b0caa17742ed81471b1b290c33d4d53809a38ac591c4e508f9153e3d6854e8f5f012c38187af13a211a45914d2f86d60da4158454f93a211a40b4854e99bb01ec03e839098af001c62b4445888a15ca237c46f0881335e521867c991f02a40704c61859609841f483e51bb617e47644c19805e00b42bb4313847a0c4a5bac65509c21b9c6474b5b8dce19fa59cc91b169224ca57cc0c907ca00da548c0a109051e9e12287618f4e1d824e9c94d13a624da05fc0bf0065103e053840e93df27bc4834a7d9d9a120a4f7c4dd1a8d279e5d38c049137098c183430384d20c0a445cebb137d1bfe26183088deb14bc6ae462b92ee0f644c3458396ea2d2222dc4e50cf9103e6cf84828563001c22d414f84d234ba098c4dd08f903d626e84c4810315cc4d8404d809a10ec07a81e50262170c2de85c5190a009423d84e509ba126400880810c66053c16f8858829f196432e8e330dee28a44f74081809a10ec0f281310b8600940078c8501ea126426e84e508f6139c2e280430b7a02041e18593099a103c6a9811b029e03cc31586a10d4a1a9c32286dd0b060ac418d86f51342248c4d58977130e24244b284a308ca2fa47798c468deb18f448d896f129226644ae893308ca21440788b688c57079409885c3009a10ec27380f5099a103c6a98025001e046c03780711a9e004464280810b7a2d6a312c00b022e133219cc3391359188e0a88d888a772be40ee439b922a26045a4892c83cb03d4026808109ce079432c8d050d4a0e6c4f3800f099a046c202c07100de17ea1cdc04d0876079432c840483cb04c40268d9f08f60e6c29d86330cba07941e485d505c618060cd828a8a7703d4026843b190a126426e839b09ca164c20781e507922ce2207c04d087610160408d24873704c402684dd09ca11ec07a843b0b26172c7528c85002212641cd86330cba2ccc719885905a2103a1cdc13101ea013421d8c8509323a9400785cb09ba13946cf84e70102164c2668d251aa6046c038806f1cca18041cd86f481eb03d43538131009a130421d808108f6139426e84050a7614ac2968c911c1a3a9400786ff1831101635385c30b7a00942028e0c8a77013426e84e5026203d435384c3098210ec040853b0c96188c71682e90baa0f2418281e48c473bfc752453b809a13742728d9f01ea1a9c0988c911c1a14ec129862b1cca18041cd42a1911626d2086c91f135e) (ReplayFast.packedGroup 6 0x3e264b283491275114622884550b113e1e2ac86469f0b270449d896506923dc27c1c035006e16327c0c96912da21d44b94f7f8b1a162411785fc94af0f9c6bb47f38cba162c0df87f31b4129262828a4914ad3df62c68c5b0b113dee2c584530b193cb61b8836f1c923cb40a7800b16aa001c5818c9d18ae004c362864e9ef30b945004f779ece24227bac3250cf53dce19083069ee3382c4e089ab1372259451b892289671db42d084b2954b11b465445e7954a25bc2f389a486132adc1844f6f92ba1abc7224f6d8c7a25427b5cccb0baa191a7b4c04103f53d9e31e8900870b261c4d989771212248c1c2893a9ecb3d3c6e088d7007e19142114f0f9e1e252238ec85b113a236438e4f4f818e0b647a78c38849b09340db81f89ce3251c738895a9d67254475989649ec7172c5f94f618842107c21a84789dff3bfc4a64f5f92ba24cc5e8891a9de30a5c6178ef09eb73d6c5084f5d928233f44874f5b94e629b27acc8ab03913ae675c89af123a16e44b84f5786922aca674c6831042208c5a08ba719d23d4c4af4f558ce20c027a9c9af17d22472712c95f1c4a24427a8c49b161e13327a7ca73055d00ce0198035055d3d3673d86d90dea3cd44154f4b8c7a2d5279ac65d1e693d2636c8bcc9e8f18f44dc4f4592ca24ec32789229e8726644ce8a3712313d064d289a7135a246c2d08e44990f321c4e04f3f93722db44bb4bb196da25522d3c5a717292c1e2d08714868b167c583414f9156002c5138c03029e2ec211dc34504760e4279ec68313813ce62328f389e7709a41554f399406183a1edc3db0ae52fd65fa80e49e6f19744828e7b0db21bd43e18f358a623cce1b886a09e6316845984f2f8c1203c41c9416b82d615325b6c465174a167c5b6413786de39241b8800b026d3cb61b78371158d3cae2e78bf29e5317243264e5d9cba25fa793ced712753c9615b8a8c9a373b944a8476782de0ae457f87671a353c8e4888e5f12513c8648089331e3b2cd459e8afe9e373c5478cca271156284278ac3731e253a7674e89869543067c6a4464f8b2a2fa43ef8b488c5b0ba432746278c5a2a843134f138db217c434f4f11800e002c00487d29e0f10e423c4f039e2a25b277ec8ff0d8e23da761c97d0d8e255a424c383109139461b98e509b9f032c6e74597801a165a042c4b101090e8e37183a2950f09c45434ea189ca3b0a743c52d1d0d0de636483789a230dcc6884e5b8b322b7a6e5c5f51b9537be1708dee827f331409f4a158dce28542798db09bf30a5c05d80b91bf11ebe61087ae989b31ec626461f8946187a19cc01f06712f863568be08b2f165c09040858d9e021262ac3dd18a9051e2ca8146950f18d45434d118bea3442461c6b71185365602b8d948dff130437f46258cba1892692c0571a49395e23d8ecc878b16ac1e24d77802235da530c65514c1301e1788c069bb7093c6ed46f58cb21bd26d9c5dd1cad36760b08ea09a6b09946d9413f842e04fa55fc4a31b390e861d08d3486cf194c1b34a5d8cae297229dc2f10a750cc6374833084973c44125435f86be2afa675c2cb1cb5325631f8c94853f195c14f4431886233aa662c217198901ee03d807d07253b8e28381690a993b760d78574854326d415085a112493b165fc887495f3126c57c849893a726ec4e989ae980318bc60084749b5f1fbc3cf8daf188d3ae675c85a70b3e247a75cc9730b42244a759c93b17a2248a738c93117a2246272fc5a11691388e1ac86a49c2b23dc19e88f297932f246b3caa915ff0ae457f4d0582a205e2650cebd13412fce176864c95232494617890c909320845f24601887e10dc31745e78b4e246a086cec5021913263718a6e87f73c0c759410d821a3c5a1cdc5df009904de00387bc82372d04789839a821b3b8c264810d0b9e0b8c30086590bce11f42648ca1021a180477185cf05c619642f38137081e34146cf89cd008221243d38eb907f6046c4fec6350781071e15c8b508237212476c8e79099a071c037811a8f4f01a4036806b0f4d2126132888f0c6e062c73c46019dc6043417185cf0992164c2ef804d02621804786847d0c9618cc2718d9f13fa1bda300cd670c7a38522f3ceaf009a13141e585e708f6360a09bca9104ce02843008d9e821b328477184c90b26175408686591a0a177c026840f0262273423e8481007e133c27180a114d2212418581370672388c350869d06b232fa09bc6591d7211e420e83fd0c6e133409b8aaf080a1a92424ce2d1092198c40988150ed62e9c7828eef0c7a3bf44a44339806e01b4738410d9dc6132465085930bbe0134098847d09023834050833905be04347068f0709c60ce41968d9f0c6218cc143819908320f041e8857313c2208c31e89d59dba26b219cce33067218f4643410d9dc613242ea85df009a1204050847d09c6273401f81311c1a103c65085930c961bdc196888f08323ae423c841d07a20f942668bf3026e0ea411a89d51c320432650c2611dc60b442648e5f0cb2341431b85df158a01342078de70ada062c0c38a1119423a4c1ba80a5019d379e32c8eb91bce35fc5364e5f84c20b442ef804d0262397c6e089cd08fa1204537885d09c61bdc7028d3b1e32033c63084989e3309840378361033a328272fc5df009a04c42ea847d14de138c6cf86f7033638da710c0091cbd))) (q (q (ReplayFast.packedGroup 6 0x225c0e286351d0201b479581e30232034420f847b01310be6201827184e20f2400f80371ec109c623e84e3067211e41f3841a8223196408d88e3006a170c323852f0a621a5c34a8da11f2209c408c86ff099500d632c80350a56126c6bf811b0a5612641f9865911c6100c691403582362f2c08882f90612046c32c87df006a0ff475785690c6e0b8c6bb4035822200d408d86590a5e14c473987a710c900d608d8bcb02220be408d86590fbe00d41f8cf8d1d5e15a41f88624806b0be408887df0cb2046c471852f0a6239cc3d38d5100691f7e322804d14c2177a01ac6471efa1a542b480350b1d1e9e27184e51a9e177c0268f7c8223046c5e582fd090221dc3ef82f9023619640888277014218dc70485690f4d044623e84cf16461f7c09882f9061229a427e82e3022106e60dc858e822308bc7168aa702211f7e2408b23023619644718b7f014215a420c47d384e21bfa37acbc71b410efe1318f7285f30be408d86f50c961934368839a85f3046c67a811b0dea0be432c84c5077e046c37a8a6906120bf450084cf09ca1af411787d3134224ec4c3892312a2242419e8d671b691f4e1178e2d154e316c75e8815174e181c5988bb48f1f17cc71146f58db2309a17cca6902360bf467a84fd077e28041848aa70c962c8c23e86a7099e0444117c9b905f22582088c62718b608bc40b895b12ae04444aa422f98b63af440a881710322e9c5c08713045e090c584892b10a2250235ecec712c9189e58a89aa877f046c32c8cf516462dfc42e85690ad61062184c2d10cb2046c17e8309077e395c63c864d18e60e6a1dfc65905fa0c2408d86590c9a120431383bf0a5e14c44538f5a8c9309ac70441c983760722313c11b0cb2193443b8481077e09846f38e0900650efe1368c6b011e15fc157430986da09a418482ac845f246448a8cbb1225046e08d822f0a56126c1df846115f20e642d3cdcf1a910efe117852b0932046c32c8f0d06da2d641df8a9e881f32ac7b04333956e0aca117c2fd0236196413082d10c6e2b14199818b006a08bc0db83bd081e11d46f38e65098911d62978531001508be0ce822f1a0634ec45386a486670b441308a1119460aaa08dc11b0db21b4436d86a714d2196419989a108ea14ac24c83d10b4e3d44795825c8b4f26e44d989770b3e2bba23ac11b0da20ccc36c86a714d211d454b825c88eb046c36886db0666268436c89b3130e1a9c79f4333866614ac32c82fd1ea10ff61dd8eae866729a4763833302361b643688a9706363c043538ed70c7a2c1c48d439582fa04e46cc43339e02046c36d86d91c3e3af462486a716da36b217ecd47014a0b9473482e5139a013432642f9920a24dc4ce8983129a359c676425d88ea26ca08dca690cb2046c03880730a5e1bd4350869d04b6113c1ca84c5099a367c26e833306da0bf417c863704ba0f1e1718d5284bb2bd42ef825d0432061c2b68a29007e21c478b8e2d07fa0f1c23ac9b91e8a26aa1e3ceb9078e36b21fecbb112c10f1e1fe8ebd15e20f1c48243fd92e624ac4b7864f12250f1e5b6893715da247a199c11b0a5e3e820a7c7df19f9046e32c811b078e17ec34e869f066613f4298882b07fa28a40a78b030016001c004801314d21f0c45d80b510621f4c32385cf1e590ff65348a2714e628441bb43c787fa28a41e343fd963e191a1e3cdbd02360f1c6a1865907fa1a8427e853116061f0c788882b18ae12ac2d343fd86ea3c6a1e3cdbd0c06046c1e38f35029e3d3479b8b031e222bb47a48c56878f2ef408d86bd14d219641e383fd0b96192415a84750d4214c456387c3194a32744158c030f1e0cf45e444758cb20ddc34d8bc287fb046c6de865907fa14c45e186a087fb2c0c3e18f111056300c5768c56878f19644fa869f0a620dda08dca2914d21af41fe8bbd1b7a0f1c32c8f150be20ccc78982290c4e172c2c9806f08ea18dc3df88870236204c5ee8aaf1dd529f64cc8901126625243b3897e9027189c0268a7c82372ef45dc833b099e046a3dfc95f11ee255c4aa891115da24a223acbbd0b962ee42c9833b0c6a2c6c53e84cf1b3e138c23a87bf198a085414382b50237046c7818ec31dfa204c1ec863d158224ca409c99b0d8e257a08dcc5b10261dac08d8ae098b7198c31e8eaa8237204c40c8b4102361c4c774890312be252c676893497733a744d94b1b9a9a013235ec6591a610ff632c83fd0d3e0dbc5dc86590bbe192c35e886505020a0c7518d9e87fb28a41fe46bd8c8e31cc1cd848087fb196445d83fd0c6e191c32585df009a09dc24043fd8cb201bc1188c5b1f4a22ec350852b0c6a2c6c1fe8fa30cb201bc1188c5b1f4a22ec350852b0c6a2c6c29586bc87fb0ff401f85df0d7a3d84026841d1b0211f235ec4fd0d793e9632c8ac517413e8e2e786469763257c4ad8bb112ad3e86086864695db0f645764f978b7a3e5a576c57903520af45764f9f83760b5c64c8bea9f3b1b8c3234f9b928225342dc890e9f3300dc01a806b0bfa163a7cbc5e91b412c564b2892312ee2684042890887ef004400483f70bea2c527cac2e510a91fce2b5826f001239242fa87f29f270dbc6d34f918bea01ac1f388969f1f04ec0be4f8d86de35826c0c43708f10fc62f983f10b111fae2b585691b02004c3f5881d04861ae46c74df59bea01a27c5cacd0011) (ReplayFast.packedGroup 6 0x267a069cdf301a505d62ba89b081a7034c13080a50902385c21d8d4681a7013c05281750902351c069843b0d81020601a80808d83099c70b46a9865a37b402c46158c6618c45f581bb193116a611b833f18ed159e33b84390acd14a622784550ac9147605382e51b3603ea22ec2b7035227c45a4435d84c60a2469c80a7042a016217dcbc50c2a19f2138c035128909163738cb0840b195472b41e589ca13bc4a28501128d03fe7158af5011f00d404786a901fe26fc4db86b70d72267c0f2896281ff00d404786a91bae079406cc2fb1cb1023e06c80ff137a079401a89bf09fa24e41c184b7133e023c4db89a90d06208c5d388211682271c4d88d8f08c6181c0a3882d1cbe0824122845d07721d82047c9a9006a26fc4db84fd0d0619542728c63104228ec49c84b7040a023c4c2842b1a8e2cd4483408f936e0c242c985291572282474f8ae318e6023c1384205933e1a0c4118ba7104228ec3ed89390c0e1174232897506ba15bc0c7832f1a8e1c3c4838be3130a10ac59a40ff9c56147410284e5138e13f407f863b12661a0c4108aa31a8e21fc48082c10c8514760f280d889c31bac3ad41e58dd613840f242058d82139427e8035040a164c18485a9135a24cc34188211476147429683ed1d3e11f45718c7307923b4228ec9c312fe2cd425442059dbe13f407f84e50a3a139431d8d4710fe081228ec2c10c7612a66a389008857351c4344205975e350207fc0351bc9036625484fd006a12dc4e3851d10ce22a447289bf127226dc445896313621a0c5ed868b1b1e207c41181af0482111c1dc8749174e181c217842b0f521d7c06c804b040a03fc1878be68a3b12a471580350a3a145c27089c709fa3794341863b1a8e20844ae897f12022a8c6cb451d806a1be432a84e50a3a3a82254c4a91d4238aa254c4a91c011b0631d89a689531bd471584dd0cba12a428ec3eb164512a628e85190a2e137432e84fd006a378c2658c811aa2379476f86c106121a0c410876b154637fc37d89a912ba25bc15d84a90c851bee31d8963146627ba360c3c9079a2a1c19485f70cfa08541808b2d0d811bd671580350df222ea352c951129a1b1449f46958016388232cc5f50d391896003800b001232947cb8ea9193917a6003800b00121c9a2d7c5c516490be64a88ecb05f1053e0a78b4884f3067c13c8390818b031424d45319ce2266a297c56b10b114ae0c289328a37224c646892086730c244db89a70b5e25ca184c339061225d2283c94712620cf44ad43398b520ce223ac50719cd10c615d89ca882331a479c440399ba280c381830d07150ff61868702849330544ae40978376368a01ac0350492025a0dec373037a09ac15943f7934e2664480891b1ca621344ae43f1998a364a0e2c5731365045653e895c812f00d47158ec9006a07144d483f707e2025c1e683c9006a071429886590996045472b8e2b19ae2e5c2f18aaf03c50fc601a81c513520fc41fbc4e51c4d0fc60e2865909063b3401a89a91c4e00d45e0836f0e1904564d4852f0cb235443fc81150652389a1aec3b713f210c20e2c35d0389078e66b8a431b2507160e281e31d410e061f383c083c714c429781e3022108b62b4856b00d5078e01a8e2b053e177c29780970cb2078c11683291aa20454035422d879a2c8a0f1c3c9164504de4a089491cb6250a09ac251033607ea04bc035045a398c04b81e3038904561378e490601025e01a822d026e14c408a80350cb2132c7158097026a3aec5564137806a38ac01a81370e19092e125838087d7297433d41378a5e0dbc09b863b17810d7627281c4822b00d411681150cb214ac26243398b6a25ba184c5ab13510c164dc892316622592124ce2b03c71b4c5de418992622f3c4ad4115806a08b408a8ed482373b346784115822a046c01a81888237046c08a852f0a620fdc0f18d9f09ca09246fb836f0fa601aa124c5e90ad2367423a8a9504921874119804d0b0a0f020f1c11516be071208ac035045a1964262852f023600d42ec81151cfa013458d80751db611d208ac0350a6214bc08a80350a3619641b78da708fa138c27284c3060a1bea08dc65902360c24297853103c63e2c73985e91efa368444b8d4f00d604646b743098cb20fc20f1c11b006a196429785310fe639cc7be85691a9a1e9c6a8806b1b421a5433b8e2a831321cc715411b82362bd40e2411b806a19642978531023617a471d86f48237046c0c481c50dae0c7a0e2c0351c5506261ae865909c6130c182411b964600d429785310fe6146c32c86fb0dea17d423a80071822327208acbc1022318ec5aa4035823600d4088852b10150446088811b006a21542e18a690cb2062408a85f30f1e368c15186a4822b062401a811b0b86191c3688dbd02221b6c353885514d219640e28e57099a35fc23f80fd099e078c08a8007072a17d46e58d61067629cc2c7841101e608bc54b86bd05f2316c772880d06221dca17cc9a11276261c49189511212090c57f8aa918ed078e2e18ec104e1062601a811b0b86191c6de81110db6215432c852f0a621a546d081c50792078c035856b1c1206242c541e38b8621540e28e5708fe130c2448ba10c6a02647ca8b5c838b11f427184791a5a108a088c0350236170c32386db1b7a215432c88e302223e3417c80710be60fac6d18a991b8a)) (q (ReplayFast.packedGroup 6 0x85e2f284ef042e2c5a424c46d113d204e00480070016348c1588009000e002c415886d095a1f0c6a384ef1dcd189e2c9800b000e002401b86470f7a007c0098f990b561b6c7b08f1087a726841e9893b150e321c31385bd18f2204c424847e8c4f15c4491848712ca242415c89c106922684456886b13721bdc6da864718461e1c2c989770c4e12c4232850900092a1e1718a7d95b638f253cc48114c310ec23f481393420f4c3268909099e32444e0896512760b8c530803f107a120421d802510162d3c27e845910262ac2530c5bd05c621260508a6114a22122530c5690ad62022424c93b1382248c15a89090136283c50d8277134232444b283d302de2f8c31b8977096200e407387370e7228c442488cf12a219744ca43d38a86261c64883d294bb057c503c9ff019d27e640080a718f91e0e3c18a310d0e37924fac49702be3df2422c33b154103ee172851d014a211407b80fb0dca33324f8c2e504c22d9461c81531f1d27be2e282611ba637847cf49cb9aea1632471c55d0aca229e09e8178912f141427f893d006a24ba439cc35104921c635b8b8c909b090c232816f0aa61f3c5d383448107167c0418ade908b147417e89cd1a8e20c621d84fa903b014c27d48198d8224021fec30f07f9205e4e0850113290f4e1e98908902b18f42478901016a24ca409cac914a920365c58b348ff3256c49888ff15fe251a1e9c96507a624ea000c5bd0912000226bc15d1a9100062de8a3900010f8e31e893a87a7270470e8114876b250c14dce8f165504567478a54800316f45288000803b242449189a112ca24ec4ca8977130e05bc3608039016a3222000c4cf19fe283c2de8a1b192231e415a82e5076a0004484892312ca24ec4e0816f022a20f400e847f013602840538d2317c615ac5668e0912ee2a0464e84b100720f4c07389950e6e28c44674115938205bc1a48e1d130e29e425380b515a61e0c39b8821072203943b581d1053500061da8c7905ca16f450d8a0f19fe324426983e30002306c4cb892f12f623f44ac87d11d1e1a1a000c4cf076a136426b84d307c6000463c82e50b7a286c507847f08fa026c050827707921e9c704865d0c7a24044bf84a702291e9e73080691d0239da000c3b518f20b9415a85bd1436283c67f8c91000211fc23e87a701421fe47c18e611d0218c472b47f98ad21fe23d3c47f013631e41728a0f0b7a286c132856b0c6e197431e890112de25fc25581148003265c497897b11fa2564253800087c7133c1da84d30b7a20f400e847f0142029c691856b1c122a047c583d30c7a26321e9c65d0a5a39ba1dac5bd0f4d0c4e131865d0c6e38242b4881c800b00e40b787390ed61e7c07285a50812311c1f180ad076a0012000c349165614144108825104e1ce43b58a3b17021c4c0008c21146623c443c88f90b4a0c4c1e9871f0e661c1404f80b9011602323fcc3bb199d1fce3708db10c6619fc2ee88010bb6029c2418d270fbf0044012453b9712233a0eec1dd0a763b4a3e9c93f0d5e25423e8c92f069225623d4c3110cc51e9e32386ed19fe32823b9c75f105201c46bc43eb8cae13bc1f5470f9a6e0f344e646ff926214044974033806628e237dc78314621e1c3b58a7518823bc2337c49d0932057c37f41e597ca3b4c34240339bde00ca0e3c26f060d00ce2e287610b9e164c37186e50da21a9c37d803308fa133c27a86730cde0f1c0cd8eed038e126c24e84fd07a2086411a81e50e1e26ec4b389a312f205bc232884483cb242c4818901120a23d429d87d0838f00cc23e84f50b8a173c3b086450ce63b640cd8eed078e2c8c2c986e30dca1b4435386fb015202540af849907a2071c485890311ea14ec5ed41c7899e071c38781e517ca20845a08573131e14044cd470f94ea20844128b41170215cc4d7899b188625c20e3c967136a07740e3893c806717143b086450b9e1d7c3878261006613d43398ed880671d8436886e50b9e19142e2875f0192032c3b9849904c21b8c23f80a70066290c3c7ced900b100ce130843d0796013414f80330a7a018c0398bd68ee732141dd8829006e13dc21e807300c60a7c1be476185c6192a3afcc9709351c3e37f807102be20a424c46ff9af2033423f800f09ee009237dc5cb143d1b0605a84a71a15105678e893c830718c4008818318590b9e3778ab482d713540b541e1882a010a0d3c26105b232e44ed80a5117e19340f081ed05560e9417380fa832332e4052867314860f34242410585b213fc243864d0b26041448f8f2b19ea25cc2518e0e820b1b04514826105b21f6432685930c7a26e4082856f078632e40528673090904163608a290d4e098416c864d0b2618f44dc86d10dca1dd40d3818f03220a1c082842d14851b0636089bb1e8e1b444ed46c1903e13fc2a186810d821bd670686828d830984360832f18191b0674586c0834f135427f81a68d8313fc40f8682834f319c25f894d01fa195c5c1410593762584168826109fe218c47081cb0e361c7c0828f9517161b02082c9bb09fe218c45288e10d0638444d78821104e067c0d181a716820aac1578a0707b60cec05480610e0a05a4082814c8d830b441308543008625cc2518d0b015229b407c82e79d4a3e3a069cb3116de2f9201ec0d305ce00f429fc0a501ed14e629c80350a7d036606c89b713ee) (q (ReplayFast.packedGroup 6 0x19e433d843f04c600340a08059113602446ca414180a605046934139864a195c09c41e1864a0782158c263064a195c1734077864a01dc0f0c2e5198101de37286e100ee25640f084cf0562092418982d1125227fc37286d112ce1b8c4ad85010dc21a9c13186571c4a1fac31b431384c60c9432b828910ba029c173cda50e190ac613183250cae0b8c14480a1014e226c08e81590e1901de19284e5053e01dc171835d03cf10f423e40778dca1b8c4ad86d112ce1b8412481e712ae1414272829f0dca1b444b386a7064a31cc59180a1087a0c4c1ae8e2500ed079e01f84e5053e1b9436889670dc21b8c3538263064a195c477847d1a9a10f407c835d05a224a47a884fd1c49078632b83250dca1b8c4ad86d112ce098c28081e10dca1b4452f896683c3207c088c775097e03f418340f987da170c40580f3982e3d8203bc2d1125100de0b784b10aa5007e51089f1118e031c0f381e1093d002e0098111056100263648798800f004c158800b0012001c31c87271011005612a85cd0bc1004e0048007001603cc0098015006e007c6ee4037806a00dc00a86a70012001c00580f30026289c7ad80f9158e1b1440486530bf61a7c1bb80770273098c420867a81f300540048007001603cc0098727193a1b0c6db8ca4806f00540058009000e00dc6ee80f9158e1c9c6db862481f303e401b8ddd0012002c003801501e6004c36288090ca61b3c6528f79074503e6004800b000e005407980130d9e329401b8a011bb900de004800b000e00540798013003f1ae43558ac70bd2202200ac009000e002c0798013144e00546528037158e007c6ee8f5b18060d247a588090dc61ef407c85af146e315a07cc00b0012001c3de8015194a3d2c40486e3144e3d6c601801f1bba00dc5638b0318fe1d843dc401f802a329436d800b0012001c00f87b901f2332c3e140f9883220ac07c864b0c8e0b5c2c985cf0b8a300c7888b03016a124200fc009000e002c51388ab027210644158015194a1b6c00f80b514521f0a00fc2e7160606a401b8ac7056e0024003800b01e6004c2d0801e85cf00dc5638009000e002c0798013048610644158015194a1b6c07c862705ce0adc7bc8c230f863c4405a803907b61fd430443db8e7a1cbc072848f02c613f46c44395816a2bfc78e876f09fa1cf46ec8d8885cf002c00480071156289c09c4037802a334c65240319a1e142c5c5401f8f1215d200ac0f30012002c0038037003e150c1738f11002a2c0c2e18f60802b002c00480070ae2005420c85430a7203cc7a58b91101100560038009001603cc1738f1100622c0c00980150b2a2d52018c5c31f31005620c882b1bba141434188211682106441583db0a0a0024003800b01f200c400a8a2711561a0c62a88211476123c2ba89e902710b9e20c882b0012001c00580f300260b9c581859f072a3a546ee43958012001c00580f300260b9c5818419105600d44698abf0f6e27845d242e78012001c00580f30026119420c882b003e1ef42d582e70f7217147cc80351826234c3038f590fde0b5c1768a3b18061b043e142e78012001c00580f300261ef42d58465083220ac1ca82e71bba00d446984ff010a2b1c4ef803511a610644158009000e002c5138a3b0d822b7440843958f86072c2a042e78012002c0038419105603cc00988750012001c00580f300261ef42d5846516e103ce0058009000e348c004800b000e00dc00f853f1e2221ac65285c905ce2b1c78c8c03105636f420f8ddd0d2a1e041ca87a700160024003801f144e11ec079829b0f851a560058009000e14fc788801f006e21ac65282e7158e36f46ee882b0d2a3c6460188cf104228ec3608a530f851a56004800b000e00dc00f853f1e2221ac65285c905ce2b1c78c8c0301f236f469184211bba20ac22c83490d7614147958b670f8514fe5aa8f191806001c004800b1a4620ac34a87c30a7e315c5768b030b7a00dc455858d0c6218f440486e11b7d14fe2e5853f1bba0b9c5638f1918060a6c65286ed16491a567b18541800e00240058d231e32007c529453f8016002400386d91e9620243298dbe8833002c0048e8485cf22ac0058009000e007c17385cb14890b9e62b8f1918061bbc0058009000e348c3a5882b0f860b9c7888ac315da2c0a07cc81301f21f0c172853f01f303e434a80070012002c4098d23105600dc00f84ab094e3c444358ca481f3001c004800b1a4620ac07c8f11083212ac29fc7c300160024003801f144e14fa20cc0f91e22002c00480071a4620ac25587c305ca204a07cc603102600240058007006e007c07c84190c8a3d847ce8df68833002c0048007083200240058007006e007c2a0886d1092290c2f2486d9026002c004800701f2289c01b849d1056329425382e50f85150640988bb18462c0c7d18c570016002400387bd0c8e289c01b849d105637742a0886d194a129c3e1874b13b63b3c563486d89de3adc23e40f98016002400380f9158e1c9c6fb40f9801600240038813144e22ac07c81399422204207cc00b0012001c40987bd10aa2c0c32685cf18ae0adc12181a901f21f0c09c8c7f1bb904e640980090016001c01b8a271402127465284a7105503e61c1881300160024003801f144e03e407b8163027205f45008ddd151a1ae41a4876b0f0e0e42435c5c91959) (ReplayFast.packedGroup 6 0x1b846df86530b1607742638929125614fc479893d12621bfc35d8cd117b62bd41e88b02898f162c50f85bd00a617242e585930af2131c78489128af31b846df865300a6162c0ee8a1f0b7a17242e585930af21efc57a888707b22b044788e9911e9162e3708a648af3287c2de86e11b7e194c0298af10b92172c2c98b330c962c0c0ee82b5093e0f442bc858b1ce21ca44574b098dc228a222fc45f0032237224fca1f0b9213bc24f8c7c915f244435d8bda8af31db43b589e1104215e44578e3f122e233c4884b0389321274337815f1af2120257ac957125a24544c089e512852bc63708bbc882b254c485841512cd27761a789dc95df25641a18944813302640344ae38d3e05845d44adf9302142c4c74a3799262632158c5c307da202c22a880882671ae451b409184c60c9432b8d01060e024409982b095bb1764553896f148e24044ae82c3007226b44ae89a7048618243f787ed0eaa28c40ed819f1422126c27e8eb4959b362402a813d1ab129de13082ad14ee054409d4acb8ca628521becbd706fa2b1e2af807108ed2b162778b5a867f0cfc1a0830d1ba10bce121816f1e623cbc3fb871305e636d2557c261165d272e4e58588955b0d0c5278c3118ed1c463888036952b13fc54a482b99b61fc45424743865e1bac33f4741983a04e20fec3371055042e17b808b02161d043a1870503fa1c22439c8730d112aa605a82bd166a2cf46174aa1816a00c254fcacb18852a66079849893c7344c25f48ef8b7223ba298c53113c6391a54ac6cf16f12a1e35c8b9c8eff099413380688e471c0c62e87230efe0c5c17b8107177511760c7845c8a4f335432145258a4a149a542c5b919f929ce1008700948b194c36886a10d3e101422a8538944f14046c74a01806e05bc25c855093ff3a3c34249df89fe3c72477ccfd16de2e72469c5c517e5149e293800a918f2b7c5a18d1691571bb437889bb142e259a383c64d0c96172437b401f84c20b6461c88c70e0e007a222c6e313b5050e2ca84450c0d028e051814308fd075612185ad03a9229e1fa8451093121b6301854312ce39fc67e486b80e201cc1be485d989225da424c821119d21064b986cf12a920ae5cb8678806f1b3c23280368b1726d44b3893d124a2f444a9419d84c20b4469d806f02ba06746a4413b827605ea2b1c6f30ac5106e1e4841a837f15ac0df8c090b15204e2b483f31023126428f880885ff015c69b82fe901312744fa84988fe732544c28907095625d23f5c00b0f87148c24d81510abd1ee623f83f1197913c605384f108fd13ce279855d0cee10e42f14799842a008a3c7c4511ef917f63f8860c887f26b44cc85011319006e00d885a86b70d6c180406b9b8e16440358a72870326fc4c28031132501b62c58f7b0bf901ae0b08bbe80d301a40354027804e04d421e806c826b0b6c607832d0f1d009e16d863504ca099c0138f830f7204d421e8bdd0d52029413e8798826b1ee4013826704ca18d47c182db0bbe095409a843f0702120c052827d1ed104d63dc80270bbe2f7413382650c6a3e0c16d86a900b202943de81348f73009c13382650c6a3e0c31982db0cea1ee45cb806d0bc61aa410a80a50bc6093c0fd87bd870201023dcc2db087a2e5c2f186a9042a02943cc402784c2098c31982db0b2617042e385c5004e10f464287b9172e1aa472b80a508f601443ad866f0d4e1bac21587a70c7639346f247b98b82177a013c02700db10fc23e406b80da01ac00540278b8e1704133826505b6177c5cb85e3004e1aa405280411bb616144fe47a7937e241c4c98939129e26142858bf914691e6621e83c900b2010454245ed8bda17ac00547898a1626523c0c5d31b02108a3bdc9010b5a23c2393c9990b5a2462377c9ab0b5a248a35fc6bf0ca60c9a36fc47d08fe0f3434ac0a700b1189e36f85210d4518960a8849a8bf7229c2ae45e99a1a287468745e18c66351c4e6843b1b0d0dd64b3803512b1025e1b98375012e002a29ac5350a66002a2a9cb4503c91506277867a894b12942a6453f8dc6191c2e484ef18fa192c24fc2810fe512462858b94883f142c5c944198db6191a1bfc9371266165449a437786ea002a09cc97f12ba3c844a4409386b21a7c22a86a080ef0b7c51f405380ee0ddc02983db02721b4437286e304c60c9432b80a100660dec77d837f060e01cc0498d5480ef014c09c86e10da21b943538263064a01dc4c1895713120ddc4bf833b01420a241718a371229103e1688288862713d423f407782721b8c36883db1836014c37081e104c60c9432b807706ee0cec18989a31216129c35380a105120b4449e847f099e2de21edc05309ca35421bbc053001a098c19286570ef602446928d268627306c00686a704c602841448d2705c60b441df847f01fa133c7a18313120a050449b431390ea207c41387750e260c4c25f8916862728dc116cdb5120105062538b7880a7014c0a0829f064a195c11642e7920626bc4cd8b1d12e108b61318307022f11f423f843d0bed014e0a0829f02721b8436886e50dc61a9c0f08263064a195c02b8053078e0d743868307056201dc01f82d10c8a045c5878b2306fe36e46a78073045a103c7b08f4109360f4427e8ce9127a26ec492864f1369050613183250cae13944204139864a195c33d814109ca04e20a0c3250cae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bb44a18521148e126458080a907a220a450284810ea61cdc04d81db0712037209bc835129100564a488351dca254454c89531dca254400a894719a61b8c323864b127e1f4c4a6894b17260bb401985cf05ae250c28581ea802b254c4a58ee512a225344a485950a021adc341882110462d045d380150dca2c2c4a08a230c5a34fa00ac9530a02252c4a686b70d0620845a0876b1dca25444a4893f0b9a23d400a8033128604dc5198dc1124d17364a4894d12963b944a889530a021adc3418823174e16542e68f04972724fc4a4890f0c9e2e2e1688926969f2e2c4a84a998236251241ac45f1ed9173649f89530fa617344a382fd128a252c5c68821147600cc4a18abf1e5625022e6cee512a21b8c66543dd87ba2e4a2b1c5591d4e253a2acc6d50ca63de41d1427184e2254a22ac77f05190ebe3688f6c82ef2a5c01f8c23169e170c1f68a990ab2126200ac94d0fa6243c2d683830d06208c5d38f04800f095423985cd002a18bc2ee8801106a158c0bb845518960ebc1188006972b13f42828c3f12852e4629286a08fa70e0c3e98d690d722e2e22f894c971315a42b58ee0957715f431445179576145c26e8e911ced1c8e3918b83937e2de63298e2a902318c41f688108e470ce43408b83130a1c8c2858b789707164c4db8631138e2ae440584511efd1c8e39189390b2626dc4e3851b059a1852391cb5f0e462de671889928e471a0c40f87750e92209c34082f1096e197c330834f10ce22a447281ff04022bac21284270976133c17b812d1a8e14fc39189070166059468a4b678a022dca225c4770896147c24c4b5f929e2d6e32b8e2a959f28c45674b5592e21a0a578c4fd09311a7e36886530d3d15fe2bf86369383268423289b888231b3c208426984d23d9237dc2910df5034e35c80d2803b2bd400e435186a22702524c6bb14912ab63678f5c8bf7129c2fd4a858d723d5a527c6bb155921ce35d8872948b117c522482b8d9e20aa426c6cf10991d9e3bf8cf681032bc404042ff8d76293a004c4af0011044e0898df484df1b3c5424245894e1d9a090c26f05fd0286277824480d30284034410f821e01a2089c11300d10326064806882330464034400f801e048208ec00f0239048e0078122801b00340904b43801a0472596c00d0245033600680cc819f00340674b2b85863322294c6d50a523382593c995134213fc4c34b23902e3cf258fc991131e262c5ea896a803f007c4824b1d9f122702009c5351e66004a58bc9a112ca05bc4844b158dba288a587cb0b16622552584c38512c92a562538a9495eb221c47b8911057a24a2529c50b125a0d244ab4a1f935e252c4c7891d1206257c4cd82431559273e2558f1c915724642808916914f22ac485470b9382254449d898712462aa448443ad87621c2c1d644c7898e25021a8c9a1130e384c4bb423986a208e45fd40c1890e150c27f80c11c31202619780270cf11c3e31a82af031634ea385c22904b107b632980a500a20b746dd8d8309e9030601a8990803f0294240801f0182156c05282e50c96351c51c843b03da0a3c339831a83db066c0f6851d00b1156e0218a5301f703ec51442a9814a0aa2060c0c1003e0b6432689db0baa0c6c37181a683c3031c3af401f803e0bac51f831a803f387c00f410584c61c3c65b401f92c203044dc810513063cac48f8a291442078435386d10dc6007c4dd899d126e0adc2ad84fd0a0204344c8455b937626bc49b870b0d062d1439441059372121c4b081e11452253435386d10dc626ec70c868910421dac0c880c1135e09847958eee8183030451486e3063503064ce8f950182260c46982fd008626444d3810514a50306060855a8bf31b4432340c18b86282415880c11b99156e5148a5b008603ee1728d4701f609b62ad8b62840b08142be80c10939096e32e88a71d360fcc404406b85b230fc4e783f504b6058403586351e9d096e2fc8a1e80d7273c1fa8c3f02c23d3c12d826b04da01aa50fcdc7092e2f4a3aec033143d0f3e3c887930eba018402583cf0a06319a578c6510ba92b7e56886ed0ba917de6cf847d08fe132c1e685f695af02946634ad18ca2172c506465194b6046c01a85df0ca228e42c985cf009a04c4650831b05c638cc42e8b0b0fda28c434184fd08fa39940864acf8d0625c42b94651806a1a9c7068e0b02620ba40268650943f191c32682e90ded25c627e8b9e915f18d45938204873f2b941cf8dd4912f17b42c747bf9262225c49642b185622b3a133c26504cd1bfe1d883ab02a634aa1edc947129a24fc48789410d0a2dbc54242058ad215ac034411b87b6046c1028c7282370f6c2728655023519663508ad10cb20dc400545fb8aa22ddc59a414f8d9e053a294c529089e17ea370c6e102a63622370cd89159a05e22c5c5331ab915e64dc89651212268401b897684cf09841338dc7139514fe2138cb28747117c1d1864a88bf117c3708a6e898f23d42588946893f0f6456b445f96122bc450f85c90b7a1b842638971126a240c6df858b0ca6257c4da845f13022b7c2558b9888bf131c50f85bd0dc236fc32989b50b16257c49a805312962bc44c785cb123a240c15e85c912e2192c24f899b0a0212c446786bb02de208440f88250df61dac3ba81ff170216a41aa8c6708bd131e0298af1143e17242de85cb0b26) (ReplayFast.packedGroup 6 0x334c537864b12ba24cc171891b0ab226ac28489a70d8a0c4432c8b0713490c462ac89ab19a6257428489a70d8a1b7436d864b05c6246c53789331ef224040028359062221443cd8787134a1dac6118aff0dc214844bf45098db6192c171891b14de24cc7bc890119a6283c55a89a512de2bb4284897e8dbb15644d586db0c960b8c48d84190b2629bc4998cd30dba1a8432d800501e2269c50789a51e123d7a078c91b12ba394c362885101e2182236ec55913561b6c32582e3123629bc4998f791202334c4ae841909fa14844bf86dd0cb6001409c8aff09561dac4b787870b9221444d346dd8db629bc29285591356192c17184190b26334c4ae86dd1e2626944d38b391ca6327a36ec6db0db91bc636d865b1cf62e4236ecda7172105e636d864b083217547b58acd1b120ba40bc46598db6196c32c8f930a49173e2e784188d4b171456a4649966218b65b78d168c4f283451c84891e81162e4ae86af000a3ac41888b9d103e203c3a487a90a8b12ec17b450994a236f450786ed0026291c2908b0109320fe4273837b02a2189c30c8564818b14d423080c50015106e1f2841a898f147c23043ef8a4631621cfc43b1a9d0e6e1678cb680271b6473d865b0b16004a1afc05508e210ec65442d5809a04c2169c6f304aa11cc6ad429384c204d41af863105a6293403180cb0192002c1f78a7e84e30b4463c415784e2055c5a142719dea055c08e421387ea12620f5c199051905f61288d5a81ef144468f40158dc6308a002c01501ee001446981379f2a156a002cd1b002a04dc507894d000a0b7c49f82e3121e03dc2b1895303ba0e6a09bc00505be24fc1718d2d056a03dc493817d026e25320bec8f5128e05bc0f5890f05aa0054301824302fa250c07c89411f36131c01c80370f9a1f5439c87550e2603941498b3a82fb0a6c54a8270800b192c00a800514b6243a002c01510aa05f42638947128231e44a688f505aa16e400286dd127e06561218710800b03dc00a8855128231e44a680050dca346a002c953124e0af42dc894708ca00542b88843110a24fc0ee829b1b6a1424002878682fb0e7c32540f7802a03dc2698a6f129205f458686691ed905f600a82d10a8a03dc4a48a6f0d4e215463c8a5b1f36243c26986310912030c1e1894d04c20b540ca8215009a25141cf817d12a6284c7b641958a8a03dc53786a7002a0b4442a8c7914b63e6c487848909a6029c06183c3129a098416a8059190610f4155804d0d2625144a9817d0dc6197a0bec8f51282251c26384650a02311c4298c4281ef00542a282d11d260984144821310aa296c011801114c20092061c2d110aa098446989db014a0aa465c804301ee084c28e8b63018601641d3817d0dc606522bdc2d104c20aac508815d1ac510061688261038210022a2c01514de252423e848109a6199c7b645178262197a269c2610c9218dc2b4806888030aac508831582ba033a16ac2d5062a0e7c53743db8a2e197a1cfc6e31a350c5600a82d514b6243c18a86db12a61bc449f81dd141e25341cdc13312910c56493801505aa283c2678c230c8e192c4a085930b8a0ad4487855b19a623d417589431bbe12ac23e83c3007213c423f8ca90136116462280e285d7334c23e84f1195210d422542d585aa2534000801485ab0bac16a895285d7251c01a894509a6254436884cf0ca619dc16cc13f0cf50b5600a82d9127e0b544a886e518460b6449f82d512a21b943a588f5128e046c267839f121e180c4a08f9b098e119418a89450a021adc2bd879c85ab0b6449f8603128e133c33084d3128a0f6c16a82eb07350f6e00a83b585be215216ac8f5128e0e7c48782d9127e180c4a08f9b098e0b5449382bd0072119435b84cf08fe11f404d83c3188e1e743d28a310e7e039c2a2868285ab251c26989450cc2180c26782d5073711f41cd864c873f0b6449f801505d2171453188d310aa01041cf80150b8a0ba442a88d31a12254434086030eba250c2638947124e377c28287b510650b663408603128e005416c89410b860f6c47a8401121e37043ae83b5124d10064a388f50c06005442a81cb007e03e44a1829b17150f6e7ca801485b3251c301801507fe0b6420088d307b5100616c894708ca0ffc35b86810c06005447a84c702de10042e2875d128614142a887c9146221d2200c3ff0c060f6e7cd8aac85b3251c23283ff0d6e180c26780150fde1fd43cf8b810c5a0b6447a816f0aa213f4282894308fa12641e18a5b07a23e6c20042d987fe251c00a88d300860f6c16c8b950aa2058c5b143db802a234c1c1868103ba0f6a316c3ff128e005426384a311a6250c07dc04301f514264a3862d1292243c28483ff002a16ac55680850fda23d45188d6d124e01ac4a184a31a9518b64a3850908ca0ffc35b86810c0600542e288d30eba23d4263894302de352c5b043af96ee2afa0edc6d91a85005600a8949075e1d840ed45cd9a3212622b1c6db0ca60e8a0edc13703b50e2607280e70152026c3af848083b7252400a83af071225340ed894b1726192a1c4ca690029076e35381db14de249a0f5c6c70d9e2d3a0edc94903b6251c41a8015129a1b3c534893e83b700540ed856314d21a920edc291002a36f42ad80151b7a252c48786a70c960ad44a4859b11ea334c4a08039129606a414886a7127e)) (q (ReplayFast.packedGroup 6 0x13c423e8015195210d423b8c85004a01cc227801119e503e671989a31376046c07c89b50392053c4928a97006625e44c48c1b0b3e3c7a0a7c9b50236268c4dd85a1029e262460d81551e3e25e20aace891376259c73f8154829f26d44dd8e8912ce39fc0a78155935a193c49e8a2904c206420a7c967136a16840e589a312f2010c0a7893d03c230fc5b2887702a9072607c89b51376046c48581c9136a26ec49285a11346014c03b800512ce39fc16182f283932a5c01989791312306c5db40f980ee03e2057c0b3015e1c020bdc6e505be0cbc1d583b102a60e840bd40f9934626ec0e485c312f211942e28043124a164c08d899711da21bc4588e7f10da1fd45c0805306ca001448581ff0402109c07c836f1311072608d88df1cfe259c4d189bb082a2a5c3ae88d312f201044c48c1b121611940b785fb127a0b5c2028ae50456072220ac489082903e64b389a3137603e44bc85b910da103c3fa4415924a259c4d189bb082a19340298a211a5a077448580f91b6a25e4207878a882b268c4c48c1b00a604dc20a4419861630da04bc0971ba9105648584a7082906ce4d0897712762c9c4848b170365103e16180390b7205bc25884650e7a1e8c5c080e7188e00dc04d8afa880b326c35281bb05ae2b9431a82ab041a341a1fcc6350ad615a4034852e873f11fc1cf848087d71cc43b7414189fe05021f1c0a901fa02621e3cd21143a14521d6ca9d16750e562558aa881ef1f3441080f681df1b8c32584ef0cae0fac2a080ef074503de28084b10d7608f407b816b18790dee27a8cc504221bfa1bac0b31a290d861308a7705d60d8409d43718956343a1b7c4b109fe04ac636436585ca147456b435989622132194c4d31df50c8e24c849d0a46139a175c32f075a0a1a12fc25f06c903de07b850f00c10a9e4f387ce84df13fc282837484bf198470580ed1bf908ce50483ed08420a9c30d858e8453197431b421389ba3a020f9c261081d06fe04d8c5e836f2434495826f125106ce23285fa80e30c4407680710c8e192c1758a6f05c613b427785d5036632142be83f30b0a12043bf8069050618dc71a85168367126424e852302af35e42738121804a1202038c4f1062201040388499093a147c29185571bc6002c23f8d7905a2098424481210baa070c2d18b8902f21642090c1b719ca08a40f9819b032e01641e580c880e301c409080ed09121b8c51c86a719a6189c31e8f84824301c4326881307ea1dfc090847d08fe00941418069086a06fc3f5412190261dfc24486e309e20c4407684dd0aae13b46b9849b004a055c24080691af638241bd812080e31b8c2788311008203b432282331bc61204098847d093635cc0ab807107de06cc2ea82130afa134c005825f06d2145a0d9c2611db239e40db81b31cd901c609884f10936055c0548d730dc603b43538cd31af601c41bd8abb04be17547bb83c7000a3c9c71986bd0572154c617425f9ae61b8c07683f30efe01a431b81218242145a119c5930dc61a9c669831101da0f0c64283bb00ae13b421a843d0efe11fc16a8069064613f428f8523092e2aec1fc800b0c6e17142c0858504be197c71a8233031e0cec194856f0fae1f7451880db0d0e03b44bc88a712490ca656e891a864713c4669849b1a0a157a188ca291442351c4e6855709da321424c423183522a12076c3110c7a1b6c1b783230bea14947bc823119a617cc50786e10d42194c32c80050c960b8c15a8a6f01da25dc4918965130e24ec484803909560e52191c6db0c960b8c20c8a6f19a608c4076836f0622175422f85f10bde1864292800b0aca054c378856684630c8c00286db0832164c2e78cd306de0ca429285f506223de4537863d0ac608c2191ccd306de0ca434c869b0db610647bc826306020c841918d730aaa32a2194ccd306de0f8c36d8ab518460dc419486db197e10141ac89db0a510ca619483718b9e1b6c6118ab507c6114c796837108d628a447144538db6308c55a836f07c632fc209ca6f06b10f8e18886db0d42196c32984191846173c002859314de18f4118c965127626cc4f2892282f308c474b40ed948e05e420c85c30db60dbc1f1864b0a42101424c84130aca03b466988e282f31b6c1b7841907c614840bc85f50be6291c311800a82f31b6c1b7841907c6148424c8453080a05e21f1c5210be217bc30c800b0c4a15921b7c6db06de334c7bc8a6f09660f8c29086a309321424580849b141e184a1f1c6db14de0c4434e855907c51a767bc8cd306221a7431e856312c91a767bc86c50d3a158c4c3469d9ef21b1436d836f000a29bc2598cd30622106432582e30d3a1a7c507850909fa158c4bb89cf12111b1631e83108d3f175422f8b208d3b15c42ea845f0acf18f45dc44b38db6192c17182b5083229bc7bc8cd306de00141888ab50b86159c31e869d0d3e25944d98923137224ec19e84b28d3b1b6c5378f79062218f434e856312751a7620c85c31ef20c4431e869d0ac626ca34ec6db1ef22ad431e869d0ac626e234ec6db19a6106432582e30b863de42b382b50c7a0cec34e45558aaa105e20b847c8d3b12cc2b18922896712cc57345678db6148435184990936104c0ae88e28a131a8c1ac86e086df196c588869d06de1492194c4ef0ca61b6c2a085630c960fac077c329090a03bc2b343118db6) (ReplayFast.packedGroup 6 0x21e464584b311a6222443e824302621d4c59d81d7056e063c1548880826301ac44880ef095621e424688b10262142c17e8894826328c4169848d116201ac44880ef095621e425188991916222435c868281df01ac448848d11620b4c1ff807f114200ac017813110f2234c43e85b901de22642828c6f184903be1d782d3091a22c409888791916222435c806b112200ac22286e301de22ec0ee85e9112904c624688b100d62244014802f0926142c2828895113204c41e184b3080e1e9406d84d289670b4c2dc84b310f9124e035889105a60ffc015802f09261edc53587a109a6132444c44d385a601fc450802d0052334c4448a5b10fa0b0c2dc8b3a891b0b4c1ff806b112200ac017803501da225444c82ed094612343db87a1099330942d5889c85a701fc45088a505a62f2c45842d380d6224403f88a1114a283c44c84a308be22b4015802f0a0a1f1c249406b89922224169887909a621f4161807f114201ac611888d113a16cc0168029158622940388b3b1132103c3ac44d380fe228403585ae899301ac53242d3945201ae1d7806b02362252035c3af08be01fc450806b111a05dc035888d00fe3e54450406b875e1b9444486d11162117c45284c91132227403f88a1005a00a42d582d310f201ac469888110fa0adc46789ed16750b4e1d786d11162132444c85010dca222422f88a5113a021416944c98dc60ebe1d788ac896701fc52d88a0875f18f444e407f80f201fc016802b0c8e192c2c982b518321fa43b8829905a2220203fc07f00f301e445442d3806621f203fc89d05a601fc458889d005a18f456c88ad13c21b94029882311122a1c442407f913a1b4403f42ed8a1613fc00a80ed11310ba6282802b005e1252169c8a508be01fe31e88ac80fb1adc34140798c76227202fc261037637541668dd319322e24144405d92fe2404579893280b7264422f899280931e244c34047952e217200bc045002e1c6401d40458a4a147c47284c909662334174805b00ba011c02f804500920b4c46e851f11ca01e445c807f116a01f447680ed0da223547d184a711920ebc294407d8a3e239422f88e100b60174023805f008a012416988dd00fa165446c407f8a3e239422f88e100f222e4176807f11da01f40a7c5930c9901fe28f88e500f222e43688cca80fb12cc46682e900fa01fc0a744b38a3e239403c88b900be017402d8049008a011c019851685d3147c4728079117212cc474845f11c2155446282e9147d12ce28f88e500f222e425984d3118a2fc447042d385a6147c472807905c622e2169c51f11ca01e467a88b8800f0b4c00385db09d114a646a84ff0e99148e05288bf0336372228ec261065e2cba191c0a901b901e603c83228993046c468413780860d94512855a80f31474474845f11c204dc46a84c911da01e43678a69118901e628e88e9099223b4368805b00ba011c02f8045009201e446e845f11c2168463d87ef16822d2453788bc899304dc46a851d11d2117c47086b711b2016c02e804700be0114024807911ba1474474845f11c2168463d87ed14621fbc5a08ad91692067c45e87651a9104de28e88e908be238402f805d00b60124022804701da23b438e805300ee132446281dd026501ee3418971081101e603c81cb04c201ec28f813711c901ee03c8263118222d403d851d11d20c8c03e811b0dca1b4437188d1118a23b452788d480f701ec191c51f11c901ee2948079039601f403f8a65118a01ec30585930b720dbc464407b80f2098c4608261117a0cf445a877f0fde1fdc3b5871315fe36d446688d507e60c8a03cc0470092016c02e805f008a1c7403c863b11c901e6023804900b6017402f80450e3a01ec0c7852300f216b4470845f0c7a23a203cc07d00fe01e43aa87ef0c7a23a422f860b11c1148e023805f00920174022805b0e3a0ad453885930b7a238431e88e902362344325807d0d4e1b4437188ed144e2352259c6c70d5e12ca03dc51f11ca148c14582e500f5148e052807b916a149428f88e50a5e117c029855311c22304462852305861fdc3898cdd00f60cf458688bc8a5f14bc47084d311d2154c46285558d721b3c2594553865e1e32297c45f0b7a283c50d88e911aa1b1c462452991c2117c292c51d11d1145e28b88e88a4701f403f860c80f70c2c197807b1189147e31d88d88a3b017c02e805b0092011402385178c7a1c7228ac3c90901143e05f80988a1309846a244ed8efe04d2051c2ed014a32dc6a382fd0902028c41844e79152219c38044d38d861aac259c8ed01da235223bc119060d11ae1e480c881ff19841978aaf01fd03364058a0902be0332180c9cd08fa120443b803f00d201641f2830088b7087404c4453950e27b450b444f8caa116a1d5c68307561a1221ace5d146e142c31e899485d7328421f863d102d096619782eb050e04ec0378258882b2644280899c876324144b0893715fe260a1d5ca530fa10e8648f8905126e2aa44c142b18b860ac21b7c26114ae1dfa180c43708390a8621b889e8457033c3b341e19922117c73f41c982de0b0c072415782be35e453c4155893212740af8156802b00544dd845f1c6500563018014829f18b430740f986020dac1b4800a80e71bb455a40159c6603e43718a2901f21b8c5378cd300a613bc4dd8f9d0c960e8c17186310542))) (q (q (ReplayFast.packedGroup 6 0x5bc0278900813f03ac340863b129225fc004885b01fe18fc2148427084a027c4008675142a0494193895d1d62045c4e1830d016e17a204fc0ff084a109c21480eb0c7625244bf885b134e1ac43418821103e1dd40ff835f0402080c25d831701aa136c1cc83b5016e124c399809f0119136e26a812d133213842b2431792fe216c48084ad005200c2075c63b129225fc004885b01fe10a42138d47120212b407580a71002269c35880310402077e101802881d718ec00486330cda351c48086311292120c26d828d087a08542f180eb026226640068ceb1c2e24cc554891a81d725bc03a80eb00220eec4d287990b82077a004c0091a8e0c5a26dc63b0ca626b43198d3315360c2c08b40b7873208041018061016e124a1f0c63b135a1acc4d386830143208c5d3802c801303fc25b863b0012194c4d680a1146e25fc212842708520a7c4a4885b0e8627cc4ae8117120212b435a868906160ff44108ac50f2e28ec55189a717fe365c2da859d07c1028631d80090ca626b414f8d4712020c5c3a1895d1d6211f435a82c709b613f424c83d10776144c37380a101dd144e31f84070d0a2f6c41089a51546202c5d6896e89b718ec4ae82c70ca626b435a854301fe1094213894910b618e431f86891042207c4118aa30eea2e9c08b830b061a0c3c1fe8ac500961eb44d387c5080e136c5d684bf08ce041c292860e880f164c19c8811138d045e31d894912ba1ad4344881f0eea216c07f81170ac90c5e31d890101fe002421284270ca626b414f894910b612dc31c8999087e21fc359800d07061a0c40f87490eea319c0ff840709a61df418b846985ee045e25d835e801b1acc07f8425084e18ec4a4885b12ba3ac4163816f05fe2084412882715462e0438986430aa20e341c8830d07fa18143b187ad0402091c2dd846880130a7c07f84b70c7618fc33b867d19ae1a9c185832f12ba002425c84bd1a8e09cc480896f096a0b1c0068999087e2c644d383390ffe00da006c63b129218fc6d48a15135a0ce47588116801318ec33e832f12ba19dc3538cd7053e18fc0068eb11bca1b5458c80088a1f18fc51d8aa31a16190c05484cb938e374c28d4009934e266431f8d47120221fc0b782c704e625bc19c87ff0011003607f863b0cfa0cbc4ae830b0cee1a9c14f894910b600344d686890aca207c25d800f8eea0d7a006c0ff096e003431d867d065e257418586770d4e335c14f89490daa2c644cc863b134e18fc23e83cb079a1dfc4b78339095e003c48080a50996190c15a82c505760a2c48d8933032e143a265c0ff0ffa20143a48b8105ee12ec525400f82de0b1c2898bac801b19f419b829f001a003c034847e822f0bdc627864281ff18ec6fd80ff022e00d432a84e5089e131433b84cb061613f435380fd135a0a7c19785659292257475882f70e8a1a2208bc63b131903fe6fd863b131a139432a84cb01fe177408b40ff917600d42728655099618fc2b286f901fe085408b40ff8c7e03fa2b2c8bb0ce2139432a84c50c7218fc28c886504c603e404744dd89c611f21fdc4dd07f512b648084ad12fd130e32e8d9f09860efa0e2c2af055a067c0e2411982322af22b1c99f130a381c27f8035132510461cc820100c1082620880ae8287180c4cf89f70e461a0c4108b410ae60f444118ba7103e1dd4340899307fe26a471484630286363c21482090ac6126434086031c52195c4a7899f13ee1c8c5f68683103e26a40c08993085220845a08823174e050c0a3877510ce15941af8567899e351a2b2c98510ce241c43480290701158e27e899f10ce195432b89930a6e253c24383df0f2e319c1d7455992ba0a6c4cc4445892a11122aac285050207ea0e2c33b0389153e4d3845f1355139e48d863d1245071675f857482e326cc024862b17660712022c04509cd02be0228170805300a402280ae81ef011401480f6879f00a402283ce8a7f00a40228a728a5f0114014853e87fb01141fe433f80520cfa085c029008a042a0c9c0450325100e0148402882300a402284108a5301146fc452580520114501451f805201142a7451780521eba084c029008a0422043c045010d145601480450e8d0d1e0228029068d13a60148c4c89a701140148c28899300a463844b3808a00a4619449580521c12249c0290df91236014804513a1111601480450e550186022802900c1101e02287088097011402543b5808a1c7a1d7c0450e050e66022871a86bf00a40228aea86b701144f441ad808a06b2137c95b04de255a18ac3c900d10bb618c835a85d3056459642d3855e0c5415541d79ae61a5423f40ef81de11f2098cd730dbd03be1af802480ff007c4c189df133901e6420896c80d70e641554067938e26c449089bf127206a41a7868a805f1dfc0528514805b16d45854029805201e2015c6d70ca62022014c0290f6201ac448802b005e00b44588035112a0bb424a402d805a226401487b100d60ba4448402d80fe2284077888d0b863e741d740298052222403f88a101de0ed444640298e6e03bc446806b112201fc4508067110200b444c80291f2a21e2014c029005605bc15c84a701c900b6033875300fe2284077888d005a00a47ca8a0f152e221c452887d167616b444e406780fe22840778067111903be035889100fe2284016802905a603bc25184ab1132) (ReplayFast.packedGroup 6 0x269c4cc84b70c7e06140dc8de5018a24045c3817382e6146a062c6530c7618fc05284811bde246c28d82c5037a25bc062802f079201bc67d8637051a047c0c3845a837b1b2452584af0ffd06e631d8999134e1b2434141858c762664364881f104a1dd45c084bf1496045c07e896f014a120401783c9051a066422d40a18c76002427784f5099e03fc25b8d65135a10fc00680e70141045e08b8998814318ec4cc86b301fe0284341881f02731dd425f80fd077d045e480887f1699028607f863b12ba216c05040e78c7600344ae800909de26646b289ad0d6603fc25b843f099e216c32b80a192920236344802d801e207a006c63b001213bc4cc8d65135a1acc07f84b7087e180c27a820709ee290c42d82530cea1ba43198657026a30344a48427084a246c480887f0dfe0b241658933146a208440f88250ed62a8c3ba8b81145e2e3c63381a50a2d002607f84b7001200b400680f30c7601444d6832f1a8e24044d386b101420234320887f096a11fc23e86eb19b225bc21e831f0c6604c41e48135042a01a428e80cd1e1d028627e843f0dd611f42ae843d0896103424c408d8c7601444d689a70d620cbc6a389010c7e023466c847d0c66101c21e8683026a208448d8aa31609023631d8051135a269c358832f133202344998ceb155e029c10a805904e61a0c050896e811b18ec02889ad134e1ac46a389010c7e0b040468687107220844d28aa3022d023631d8051135a0cec1a7870d1291003631d802d1a8e240400480ff12ba02340738933001a079c52181390bca266443f81b906761c340c241b982de18ec4d386cb058e216c31f8379123605cc5c3864309aa200c3fd8805100e2e9c4eb8b810e260a5c66f8551071a0e44058820b099105ce2c98339138e37ac1f685f5037104e631d895d001a269c36580e7126602346a38901058e216c07f89ad0692295455588210ed60a5c1aa80ad0852109c11181810889003631d80e7126602346a3890112ba0b1c004885b01fe18e431f880113f23594092899910fe0c9c4d6842502de00341a482f10f060e341c880878416021a073c08d005a002407380f390962002073c63b12ba039c4d686b50c7e079c52189a7135a178c341821510463bb45d3833e81cf09846a3863b0c7e194c31b8d65134e079c0738d8d0a4214d42998697133233946888f07123600fc2e988db12de106c23f80f300d2125c0de40e78c76351c48082c703ce290c2f2899910fe04e2046c63b12ba00b46a3800901fe12dc27e808d04c2039c329863702e6071e0f38a4282e7194c31d8d4712020b1c2f2867b133221fc369813982de18ec6a3890108fe126424d809b07a202a45c480e1134a27143f2873a81cf13f421f847f08fa0fbc24c8d5f0776157c2068074811b03fc25e84fd0c7625740168d47001212dc073808d0ca6199421f847f093615840a88d7a811b03fc25b863b0cf602343698a15087d023633d86a70c7624cc07f84bd0972112427e802d1a8e2404163800910b612dc4d381e7027211f440583c908fe2fdc4d289c500d2026c0538597038e10a40b9864310fe17944d689d50a222a1441081ad015a02320b9c80313c22e7c2b941398c76269c6a38901058e18fc4b78339175a1fec4028a31170200dc4cc85e5151626b2073c63b1a8e24044ae82c70c7e0c2c39683251486269c4a4852b04e61b2c17b896f067237a43bb402d81fe12dc31d863f005a13f451b8c1d1bca085c5658653013f1b54279402d8c7625fc07f802d0cae098c192867b0d4e027c3758051181a270c4d6890101ce2a8449941178c8603ae013851a81cf0d5c386409f805a195c192867b0d4e18ec4bf800901fe18fc4ae809f134e039c6f285e51332270c0758d471202045c5be8932822f05bc15d80b50d8217ec3dd872f08ca1cfc3b8880501ca0d1c14c8d970e2e074c01d40e7813e18ec4ae8657064a19ec35380e7014a34042428215087a178a073c63b134e25fc31f8901095a2e644998683006220840548aa30996365a04fc657064a19ec131863b12fe12dc2ee85db10021b4c17d8a150c3a18841ae80a7135a270c29b8e431a8e24042ac8933059a1e64641818701f2115c7bd83d1134a05cc20f402d8c7618fc04f8de50ca601444ae802d0d4e1b2c6df89a6805b18fc04f8de500a2194c00480ff005a19ec6df8d8d03fa0c2c216843d0872109c465863b134e25744a4885b120212b41638ca9133204e43e0878702de319c1c6839306821492016c63b0c7e027c6f2805112ba25244bf800910b603fc33886d50da626644e189a701d604e43c387c10f9a1fbc0168c67022e026c052842f08ca2404163816f062e1eec397873f100a039c6cb81ff0b6e005a09cc63b134e25744bf8d47120204e4163850e805b18ec4bf89a701d625744a4885b01fe18fc3c387c10f9a1fbc6338117085e00b43fd87b1062e12a219fc91b0a362cc218bc50d058e05bc2928391067e0e4a08bc9a710b615242a884d102c605bc0b489010a4a184419c804f0a3500b631d894901fe1f0463387ef0f9a1ddc4bf89a701d6257442d863f005a25bc08b842f062e18242c989c70a36017c09c8387805e399a18bc6050a4a190c1a08107070e0bda08bc5490aa2183426881690a4903ae31d895d088e110c24587b714762e9c3e6802d0c1a15444b78e5302c6)) (q (ReplayFast.packedGroup 6 0xff4246401980ca37bc0208009120e25d46b288670cc2164c35386e70dd2267c0c288a312c605bc0be893911160ae452a8821104a209c3b58b810e260d5414a854d003210cc1c8838d043e04b424683fd010d05f66ea8dd300be032c166824d15ed05b603280d5001200844db8d651bca26a42c9816d1242166c4d8880b07da28240af85ed0f1e32d431883f9007e36fc33a823305dd05b60328009136e164c0b689b1035e13bc23989f90dce05f436f41af801237bc48389b7133e061409381af04e61b7c52185dd0cfd06be6df8657129e18cc45d8993133e359443384cf09ee13d43358515026a05f43e48963064e11645584185933e13f428084eb1652264a093c009136e05cc0538801024e09cc521805904a2066c10c4127801237bc48389b70dd2258c0b786a71aca219c26784e509ea19cc4c9820703363bb449c888b0572314452a80e70eea209441381af097e2e0438980ff024e0e320b9c47f090213d433983c9033611520b6c80b07da28240af878f171218c431a847f090236fc27a8673033620ba010c0d50b26180c28d8ab902e60c244e3880b1412057c3c78b890c6218d463e847f09021ee401084f7026a1be206ac6610b26117c0298f9d11be001406a86470066193451086a70da22a9c1248489056a00540bb834306fe1bec0b6854f133208b448d416d82da16b4430416d923e166c4d740d581aa014c002859311be3e7422f85f90c9a28e4244801505ca09240c2816d0ef6007a0c2c9150b5a260a0b6c16d133a030425383a082db16b4393829b121903562c988df1f3a19842a7897f0bf2193451c8489135a0b943bd8559126501962c980d51c5628e4032414f8d4e05b437b803510f5019631e8065126638ac2c9891b029e0b7c1728901030a269c553825f0b42269432381771cba06ac01a80ed10f605b20d5ce5d04be18f44d3895d126638ac4d686f714661dac3c3882110a23ad400284fd042628da0c2c63d1c56053c16f895d056a246c03289330b2600044d285e7035201cc6de89ad03c23d5a000c63d05ca240416f895d1a5a246c4998001141e2664363816d12fe191c41e86d9135a061440583ed1412033427e815f182e3b445f0853d08fe130c00241858c7a0b7c17289010002283c4ae89990d8e05b44bf86470db226b415a834918a2203c0b7896f096206140d5898d087e14ea0d5c00112ba096c3d48948830b15ac034839e82db26644ae85590282005401a898c80cb019471541638f9a1f2c51d8775091e0f8c25f4149852a0a5c0d081a5017202ec022411787b22b0207fc16f15621534217844309620ebc28f40e7919e2d1454640d5801226f406a80e71365031632386ed0189039e4d585950b360c6c56d892281ab00244de859314b6122432686ef05ca0b7c18d8a0f018b29441e940bd890e06ca004c6390c7600244d540b786e60dda050c81f0e921dd4234408b8ca62e8a027c425001b07fc05b400981fe12dc31d863f10b6002426784f709ea13bc5218207133203144bf8c1d138600344ae86cd01ce02844d3808b0f821f3441084bf197612947718549037203f44b7816302da13246f2802f009e194c1cd891b0a3610c41df8933034a190c29589d8811718ec05089a701ce00242778999001a257436680c5138603fc25b8c1d12fe13dc52184cf0c7e2a8c04587750f9632ec252896f02c600bc027839b0a3610c4321408b822e194c31d80c512fe002427789c301fe12dc60e8a3b091e122c1dc84470ed6039c06a8999001a257427a8207099e12fc07e808b077e252463384250292216c084871d07321cd405e82bb03562f3a08bc63b018a25fc07f84b7001213bc60e89c31476122c1dc876b0142269c0738999001a257436684f5040e13dc52184cf10b626b40dc881f104a1dd45c08425097e32ec252808b12de058c0b6802f009e0e641cd891b0926169449940e78c7600242778999001a257436680c5138603fc25b8c1d12fe13dc52184cf1202045c16381410f9a1f2c3e489330eea28c413081851aca039c4d68cef05fe25220c2c50f134d003600484ef0c7603144e180ff096e30744bf899909ea13dc521863f001a269c3648185120206f44d6881b037e07f449941bf8d922a820dec90113321b2431f86530dae282c10882150dfe147415a82db1266146c59b86c0830b003400484ef0c76031407f84b7183a266427b8a4309ea029460682dd0c6600bc6c1896f0cf21b5c1f040c58c760024277899909ee133c07f84b70c7e02844d380c5030a06fc4d681d3014a37cc6f78ceb12de0ce448d8933057e06f20e9c63b1332269c364863f120221fc40d81d303fb098409a891b0a362c120e9c901134e18fc49982c10c860ce44e3851b1016282409a815f012906fe31d84b7030a13bc4cc89a70d9213dc52184f5099e216c31f86530dae05cc50581ed0422085443f86ff01220ad44a486430a2a1fea0c2c4ef09fa10fc1b38498818b18ec05089a7001213bc4cc84f509ee290c27c84cf01fe12dc31f895d018a13f4224843f0a0605cc0c281bf014a120424c849b077608743bf81ea837f18ec4ae891b058a269c729863f02e62664364887f0a4d061631d89990d92072c6f7819b120221fc77682c702de190c4998805100e1cf45c08713006e08ec4b7806117ee1c5c24d828d007606fa062c63b12ba) (ReplayFast.packedGroup 6 0x158c4348b34815f009c2b5856900d218d47158c7d005a11fc2b5856900d231f431a84f709ca13e427a8a431b2a22bc146819b015e0bbc064809902b6047c38680f916fa0a8c1fa88970df1056e2b58569019218d40ac815b0566161c25040af8ad215ac240821d1412353a016c009133e219c1978ce315360b6c011879900ae078c6ca844f0116133c353839d132626fc3868b8d030a00b44a740279c56002431b877f032e05f413a827d004e2614133819b09ea05b2013ce2b0c6e065c0be8265036602bc66b80270f3102be71581b30c6e09840cb8a43035e121c0be827d04ea1dfc27c86a906de35dc1e883bb015d06ce24380091c5618dc1308197148606bc2b1817d04fa09d449c877f0766098c4a78963067a05b427284f51326066c490836f1aee0adc4e483d1084e122c59e814882db290c2418cd70776360c0b68588835f00240d9419794ce1dfa0bec63704c21dfc7158009148605f42c683d107760f9c1f98985036602be004898512ea098449c8263129e26a44338007133e158c23e89c90916133c27284f50f661edc51d8993040e1dd43d087cd18ce12fc083819712c619d44db8465168e0f14204854b0d4e02bc07780391241065e2458a3b0f9a292465d89bf1aca26da0bece2b1486002431b82610efe065c147817d130a0fcc13389fd05c206ba0bec63704c238ac004817d036713bc50a8d470bca13840b1890682fb067c0d9896305ba0b6c0be41b3890e158c4cf82b504c224e4131894f0efe2f3c3b7876b0e5e208460389bf006a264c3608907005e0b844e48bab1aed065e004863704c224e4131894f0efe38ac04d80a5014e241c02c81b3130a06e44cf8197048a258a0dcc26109de285410b84e102c506ce1f989fd035f0f245814197814e016431b8277014a1dfc715800902fa009c1278cd703f611ec3de417d920e098449c8263129e24841b78267116e1fcc4c28563183e2aa44df416d99ae0bec2f14163801224e44df8963111628cc3b588211c96295468684fd098a264a0a0c4f50ce607aa094c3f109e903fe52c87a881d708040ff852e81ab02ac483409782c62d32032c539001635f4350405f8bfa154200cc99912ba1564367816f002a17ec01a8c1c800f01942c9800901aa26a400c8985000e26fc01a8d65132626dc19c89c71126146c2d5802b00be025c49c8d47011a179436a8a43066e2a92046c009130a241c05a89630572267c2b1824b10d205bc36085fb0f76110c39f8771068e2fd202fc963099e13dc2778a43133e092c02f802112720504483400780ca03540048019130a219c340800712c603ac490851b0252133c27284f509de264c103899f064e158c046816d129e1a2440f8825104e1dd45c0871318ce03fc4e6890681ff16a407f416d8012264c32b83bf01fa12fc3ba881f15a60cec692408d8032002403280d5025213bc2b180070d020c9c4cf84f501d6146c4db84f9100213944c984cf135224842d989750216290c2c9859b13620dbc4b1898510ce11ec4178289041e06640b6808d129e1c341df833b01fa278c569416d8ac6267c26786310cae199c4a7862f08b210344398ca7139504a6032800901aa03ac28d89b7135224842d989750216290c00389630d0200644c288670252113c562829f1326267c1938563129e0bfc6a3842b103e209c48383c70eea07fc3898c670b5214ba094c5dd0dbd042e27b85db079a11ba075c00900ca03540038963003226a4075830b064a290c19b8335129e10b427b816d021604a419c83cd08da32a4338844082530024483806509ee26142c985db16ea28540988471132618c44ba87f30882142c2cc83cb173226c449c81bb1859042e004890712c60d0c340898510ce267c193856310d205bc56983c71042207c4128a3b0e922e0424582f70a9a0ee425d8129021505b60528963068613dc340898513e610ac241899f064e158c1e58ad30efe208440f88bf14761d240cb848f07c60bda075c00900ca03540038963003226144d4859301d605b405282e10042399c699828f12ea18d43bf819b0b3213d44d8847d05f60eec2c4416d801226140328593120e04b44ba87f30b3226c402f893905362e644cf850b16ea264a096c009025a2b144cf829b127209841668ed909ea1b7a096c5dd100213d442540eb81aa258c34085930672271c725805f1272222c01089ff120d00860528386800f019406a800900320084003899280430cbc06a844f06c626dc07589c6800f0354010832f130a26a42c984b70a16001c490851b0b3626dc4d8836f181a00f42778331026100f648386750cae253c374832f130a21a4554893919d60b2c05388010cfe13d412986fe800f0354010832f0d0226142c9803d120e001c35386e90dd6271c434805f070202d449c400785b600f419780d501de271c33a87571526001c3198153027503be1978027101219fc31984f70269008619789a9067225d433a86e90b6616643198921136204d401384f70cfd0066004806501aa26a42c98021136e35946f2816d12ea16cc2cc89211362006445d8dbf132618cc213842501de0cbc0138255026a180433f40ef9b7e18c45408b7b0016051432b894f1176264c6f78041120e35946f2886712c605f449c8087133e13bc40980ee810f0ae41a1816f0d760bfc41088270ed61c4c1c8838d0442)))) (q (q (q (ReplayFast.packedGroup 6 0x13bc2b1899f0d821ecc3ba84bf020e319c3dd877109ea081c43382bd015d0156004805f00f23c2c4c9894f0126121c483802704c215fc04b84cf09ee13d42778a43133e158c6858a3b0f9a2084756805505560b2c4b1816f05fe15344df8d650495025e04b8dd51ba60574503409784c2009c2bf8055056618dc5c4847e80ab002402f80791e160984013857f00aa025c15283f90c6d025e130809680ab098455b8dd305660abc02a80998596258a049c4870012017c4838079004e02a405a893904c215fc6e982b3055e0b2c4b18093012e05645ec8054812f18dc2b5856900d2026202ac15905d2047c0918055012d024e19d800900be248413080791352009c192889b06da0dac4df8085012604cc4db4093970a36fc72784f709f2050408e8096810b13945ac856b0ad2046203cce2b00bf009c00385c30b8a16f403c864b0d4e017c18d8085014a156c0f980c304c215fc1d28f3b11ae0cec00a8f710d0a18f4411891b13f62572042c3f9010a0ca431b877f07e627f41e58154810b192c35383f91cba0ca404280ed19a600540be8b1d15ea242449d896512ee18dc5bf8ac1016a12ac3bf83d10bd22e644fe899509fa0f2c1fd408586520c6c32586a707f2021408a8b7f05f22592042c32907f229a4042826304520c64144889b05da2e12042c0151cba0014042863d121225dc70e84ab0e150216480891b126625bc701839480bf01e432586a7004e17141fc85c3008616f403b86e306ca0214194811b008601dc1b28053000a2bd402f4085865218dc6f88b0280f3009c2de85c50b860ad432282df05a20b940688053117601e4581812100ff37c431b4079800a0e8c00480f900be01e40f0809300ca051404280c1133a2584258807e818301e400380c11232256c4c5810f10ae25f43fc8507084a109c0d284ab1e3a1da424684bd0e920ff417b40c18d9e2564423826f12ae1b0405a87b30f761dd43b88c6703fe02be112852e810b23fc47b86cf003d017e07c8007010a23fc41b88f71c2a007c47e88f111f223ec2518465161613fc4158243084a109c10087f700be1354389816908061232042c085133a260c060896112e6128c78e4085810a25a44b5896f122625544b686c1015e2fa2042c007003206ac4be897b12ae245404284b9032903e607c8930835712ac05a81ab12b6256458580af1a1506ae57f876d174e2c2c5988918803324cc00c897e81a30b9416882df004e16f42e285c3000e0c6c0bb80d10c7a2404499895d12de062472e84ab003203b400a8b9909fa28dc10984df07f500664cc84650031062631e896f12ba246c48080710311034601382df0b7a03440bbce0b01da38b2068c2e51212009c2e1897705a2171449182df12ca16f418d80070355009e003802701a2191c326848914b61a9c15a82df1a5a0b940008197121206cc0bb8049809200d47c241b39246259418d89770357053c0768f84829f26844e0840f029d065e18d86a70c7a240448d895d022a05dc038896f031326642078465029f1fd45b441158c7a24cc4808e5d02fa03b40a740499cba26ac484893b12ca248c0c480ed002a012408a4189921224ec05a8965132a001c4d08b27162e129c36085fb0f661eec22c87d90e7e1dc421181c905320f0c0e7856e80030b9416f8a5b09120004062417d8c7a24040d5891a82db18f43a0415b8dea00520a4c67d043213d2068c0271442009c029800511be05247ce845f000e056c0b6817718460dbc2fc811b0d4e18dc704801503ba306c2b4868300d22084240847f0fb61dac51d83c30ce60ec4146818f02f21fe42b780d082f325fc4ab8133122905b601381210c6e05b413b864c82db056c09086370efe052413289cb0776120203fc45f00fd03060608982824315ac2b4806908fe13dc090415b9472009a0a4c02708be2d4c515805306522a5c5928dd51ba60104368886b02f21012089c6b717bd01fe367807f00b5043e57a899d12da062447f895b123200e41d640f9926624a449b88f3121a1efc042892a81a3263440c8932815f2e9c3db4027801238ac01386350ad615a403480af130a03441978ceb035e00b2068c0af0012009c2b5856900d218d47158963019202fc06880f9012f241c4c2806914860a3401187991b2a078c22786a7099e13bc4c9899f0ac621a404b40f989ee11fa068ce2b004e15ac2b480691cea066c18940bf8ad215ac31a82cf017e370c1fc40c98012258c4c2856b0ad201a431a8939019227cc2b180d1129e0c946608d011cce0ad449080230f32349418384770cfa0cec07e810e81a300244f98563127226142b5856900d218d419e80d101fa03e4457828d1cce0ad449087990cfa113c087c4cf132610a421384bf07d6052207cca4309ee351a068c33d001227cc2b189850ad615a4034863510ce026405480d10616290c27b8d6f0856264c24787b314761d242a284b281a302a4004856b0ad201a431a8867115e0a3473382b500462bf423f8c730406081c3b484cf13261dd42148425021212fa064c0091272258c4c2856b0ad201a431a8867120e03e404c80d116ba057426681131326253c57f80c90ed612f425d84b281f300244b1856b0ad201a407e80c9129e0c940878d01115e0bbc0cd84f500b2364433e40c98012241c49c8985067a2bfc3b4876f0e921cbc17b830b035e) (ReplayFast.packedGroup 6 0x25d413984ed012e04d204fc009099e13dc54f84ed026a25d404bc3c913f901563018e2b001201544df8e4b0d6e023c4cf40559c561a9c6dd8045001201544b182db011e1d6c042c1ed06f5015671586a70c0636ec1c1824b09de0b62022c009124238ac0168993004e26c443380450c6a021433a832f181a26dc483808f00aa133c27a8207012e26fc36b808b06f610a421382b505962dac49c894f0352397c3f487710e520a64101834d015a14fa04bc009133e38ac33a89b7135200b44c980271362219c00381850d6e1a0c410881f10462d043ba8ba7169220b463a84bf08c624e41dc80fd02120c0c4a74055801238ac0428675136e0cbc022892100a219f44df8055127214740c38798811f13bc2704085801224844d48e2b005a264c01389b1000e258c0478085137e025c33d86a7013e26dc79886490fde1fb44c28b4114622d54416409f9c56025c079867c812f00244df89631c5600b44c9886706160c944a78343012e267c0c280a105fd025e4b189bf064a253c1a1830b142a27cc4db8e4b120e090c54382c31a7902160478e2b010a024e2f281c71b5102160048e2b1aca26dc0478963008a18d449089a9004e26c4003899f0496021479887ef0fee1f6c3898093014a241c1618c3705e60c2c5be894e8127001c0048483078615bc0c782a9051a10644834085811e00244b180851241023e0048963008a18d44908e2b004e26c400384f709de290c0478d65136e092c1218093127211742d84093801238ac6b289b709de267c27b8a43099e011431a8921005a264c01389b10736241c0b7835912ea025c04985630a9a1f2c3ea87750e2612fc61b8db501fa0bd4547894e812738ac27b8a430c6a0e6c01f8d6509de024a04bce2b09ee290c31a839b007e359427788690127024c23d8781012b14cc230409389ee290c27a8635051a12040cc83c90ad9023e0048e2b09de267c27a820709ee290c2678963008a18d4490802d1326009c4d88867000e26fc1938185011e024c4838ab1085e10a45c68bed103e068c3ba84bf01fa04241df894e81270e6c65b8939056a06a4073404595120112047c7cb0f921dd45188cef0d12253a022c009124238ac0168993004e26c449c81a9008a13d404789b71aca285433a89bf133e351c4b18af501cd023e715804509ea0024490893900aa26fc0288963010b002449c8e2b004e26c40038b490fd22d043b887ef1e6239ac3538f75129d01560048027136206a44d48ad90fd227843b8882300aa3c944b140559c560024270875b030a297a022c009127224844d48e2b005a264c01389b1010a267c02a809312c619d44db808f0fd227843b88823008a21c44df40458352002402886d7011604a40f68d8304c610a42138907056a253c10087290532080c0a580ad0089024e0048027136238ac4d48939010a267c0d4802d13260adc07389bf1aca26dc04787e901b61dc40ea8e6b031e34044a7408f8012009c4d88007169101560048027136238ac4d48921127202144cf8057000e029448382bd011e26fc6b289b700aa258c17780930fd22d22049c9b1127206a406d8771165639ac0c78d39129d015671580a500a21b5c045805506f5023e0048027136206a40168993000e14045a480e713c2258c411867500fa26da042c4ef09c2085c4b18c7f137d01e602b881c80bf30143f8803680ab09dc31b402d9c56002401a866109ca131445d8f0b04c60a7c6578801011e3d541ab8d2f0a321be2015c17b0eb6084427a4027804e002402f8079005602946398993005a24e463e8d470902267c27b84f51486321402a8635005e01fc49085d91aca36fc33a8617137e258c2c882b7033e039a03fc2e11bd9015603c802b1a8e13dc521802700be00b46068637040a0322016c0bf151100ae02f8027001200ac4c28055093a00b41308de10c6d00b6013805f001200ac4c2805500f200b458140558afa01fa016c079004e017c004802b130a015427780cd101628242e3815f1af2025442c802d05dd015602a847f08fa19f421e8c851d820c543374055948613dc139847f160609ec67c402b8012017c4838079004e121c01588690fe613bc50a84e10b8e26dc4b189210586090c02a8939010a253c785833d15fe264c3b587871042024c1858a43066e0e2c23686a71951024e004805f00f215042f286a71a2e26fa042c325035d0156004805f004e121c01587f30b8e248403c886909de13844b18a15136e001c04b8085064a264c2a085e50d4e19244df402b8126121c03c805f004e00240158263064a01542bf80851326027c33d86a707020db41998a8e813f0c941318487099e13bc4cf85631a1604443d9405580f200ac243800900be241c49c8055099e139427a84ef1326267c2b186c102721eca02ac00900be24e403c802b064a024c24389071352009c72789b700aa014427089bf133e158c76240558cf61a9c0048939120e058c004890712c60ae44db8487000e00d42f28993133e158c360816f0f661eec2fd87d90e7e1dc4221846501ca0d1c14c808d039e1e441db856e8057024c243800900be241c03c894f1e16264c02a8939005602bc4b18f1d09fa158c2858a15137e085c04f40af8eb60144060402b801224e44c9894f090e241c27785631e3a258c057892101de00ac060c6a70f4d02be26784870012)) (q (ReplayFast.packedGroup 6 0x19ec26784f5040e003c00b86cf0005005e4d78937123e3c24777400f92b2211c494895f12222d2400787e08007001c0328003134a217c7a985150fd9000e0038429084e1094044883b11e2243428a816f067a1cdc0308017076a14bc01d87330162000c04e80dc81132cc417987ed106e1452032c98f122e0bcc47e40558042021402a80330112019409b40898042117c042805500ee39fc02980050066005408d8027000e002450f8087133a007c4b0805b13a6105448f816f149e0b0c5f68b9d05a2098477d81d11042071404d87390645021e73f8005002a021c4f088230d061a145438aef0a02256a043c0151cfe287c00285730aea0f440cf8499093a13f40af80a90d0614f4410886b0ed635240ee8af51c8a3c8c0998a90810b1b8c51483a280ab008400a811b08be009c00380091836015403b8e7f0d0620843ed876b1682014c54b800500ca287c2b98575088e0ee4042899d003e260c4b0805b1dfe247c0b78a4f094e0b4413082c3039a07444754085833e001400a80851c8a077457a8f230266006c5488ae106b62432042c2d10fc601fe6a4857b02ba08aa032ca29005e064202ac02100aa1b94505802b8dca1d2c01540558042046c60d801508be009c0038e7f0d0620845a08d29008201140298005000e306c3418821168201044118ba708c6207c3ba8a3b0fb6209458f801b0c122c2c3038429084e319c6b583990a4a0d7c4b482030926041c2a3804f01121c82022c01f12e612c470740419dd225f201bc0ed148a1b4422f8065197e2b8a016c1b7126d00a62e6849a804300240168993004e26c47158045005226dc6b28a151b7e19d44df899f12c6140401b810b14860084483812d024e261201bc009005a264c7158029136e35944df8a15133e140433a89631b7e1a9c022803706160c944a783430d1237bc40f8825120e228c3a48b8102de2a0c17b40379c5601146f78007001200b44c98e2b005226dc6b289bf142a267c2808dbf0d4e009c4d8897507ae19d44b18045120e228c01b8055127201044244055859a3ab414484f5014e200433e404196821dac004896302de26fc2808867000e24e444588cf05723b74412882706aa2e04389848d086605ac1c6839104160eba01bc96302de264c280886704c609844a78a751272208441282b90ed62e041aa8433010d00a60228e2b001200b44c980270c0601540478093133e00a46dd808b12c601fc483816f010a133c27a867303363ab449c82b9152a261404689750ba2010445180370f9a1f5439c876b0e260244131894f067a09e45e74091851a18dc04d80e1160602a431485330935023627a819b1b7619cc27b809502e611e423d808d1db205240f881ef084502363bf83e513f902160048e2b0052335c042827312e902160148e2b0cfa002403f8907011e022c4b18093133e01543018045005a264c01389b1000e0ffc25885d10082025c3e687cf16822e9c2ba8345033e08d40fa827f03f101fe71580291b7601146a38051814a13d4339807e8053024c04780451c5600a416d80510dae0212014c0451c5600a405282e11b0613d46a340298012258c049899f00aa0114715802d1326009c4d88867000e241c0b780a107fe00a426784f5198a081c0cd8ead127202442148427084a0ae454a894f067a0184101803a80c30c3c081840b071900a6004896301420ffc049899f120e05bc02a8045135238ac0168993004e26c4433800708fa0f241e6877f148600a4243863708fe026c053806900b205fc0c3888f040e3ab404882b50852109c2128939129e0cf4084803b09aa0c3c097877905ed00ee1d783b50f2e12541ef80ad16a100a6004890712c6267c30181cb130a158c434808d12720b3414480091362001c1ee81cb013600a401d8717015e05ac3e687cf1476051c2868060815f00ec38b8009084a001c00b80af1ad61edc3f7850d168201841118174805300244d88425085224e400383dd02de072c433802902d602bc39d87b701be14340548525148218240cf87ef168205d2057c0091362219c0038ba713c2051c6b58175073206043a781b0805300244d88867000e1f343e787391682051c06f8175030200a2050c009120e024c4cf8055005a264c0038975114611945fe809788ca2802049c08f1c5613bc049408f8c0601147158009004e26fc04b84ef011e258c05083ff0ba231f46f7847d09e2241c02080af0cfa0a04142855503ee089c4f540af887a290c02c819b1d5a084449c81f50572067c54240a1801238ac04b808f12c613bc2a18027136226fc02a8045135200b44c98867000e25d46a38907014202bc521847d079202cc63e81d700d2081c0cd8ead02fe24e444580910d0a2f6c2148427084a253c40f83df02121d243cb83fd17cd02ce2858d171042208c4128b41013e20b2057c4ef03cd02862778cd7079a347204fc3b9088e2e9c30481470c0e090421784670f561eb43ca8061075e0f7c0808165069602cc39240978012009c4d889bf00aa01140e589a91c5600b44c98867000e267c28086831042207c41187db16821dd45d38ad9105a118c223809712c6363c6b58b0b028e06041e783b70ade063c0c9809118ce253a04bc0451c5637bc7158009004e26c44df89a900aa00b44c9899f0a021a0c4108b41105a0f444118ba7008a001c483809f1616) (ReplayFast.packedGroup 6 0x122453780190196004c18d8071005625dc01b8f170baa00ec348869300c63394736403b94de1a9c00186330c62005437b813505260cec1cb8d8b1caa34d41e88a7f00d100de00c80c712122684258831b14de1a9c00389ef09ce053c4b28b15002a2c2c3f787ed0f3e28c45aa88b28057004c038831b0032031c53786a70912001c31e890112de2664258802713de139c0c48039162a00542328b0b0fde1fb43cf8a3100f5009e31e896f0636266423286a70006001c78b80210d2635240cf8bee804318f44cc8007006e0052009c019015229bc3538489000e16f45ab8b3315b61b6478b84e7008600544f880130c7a24044b7899912ba00e4258806b0391006624d8a1114da12740b08d56802724244bb89a112ca2c5c01c84b105860e24003806a8007001c0138021000600ac00980191e2e3c9c168826100a624244bb805f134212c402a803b0c962ccc56d86370d4e1b644b284e71df61c3c00a80390586026c054806b01c500ee4bb8909134212c41688f171cba00ec00a8e1d093e067c6a48a110af6013419d87670c3e1a9c5e6403b83b600ea02ac00300a6001c01380210032004c79382d104c200ac484805f00aa00d44ca831b12ee2684258864b14d21a9c4b280970f9e2e9c585831a80ab25dc4e0831b13423834326864b0c6e175437b813500aa2c6c26e405f8006014c00c80131e4e009c010800701da334c5ab8015091205dc03885d50ca205c2029c00300263c9c01082d1004e3c5c00c802b000e18f4480896f00a6017c4cc80ed00e2334c00a8e5d02ee231c668898d09fa03d202fc31b1e2e01942a1863d006a21ec4b78a6900be2572032c31b0d8618f400a80370c99014e31e890104c20b4478b8053002a2d5c4cc84b10d5a019472e8b3315b618dc77d895d09ce1c3c04d816f007202a406f806b8e761cdc4f08ace80cb1ab4282861f108a127a029c2d10db2192a026c26b05a5006e48489b312ee261c5938cd0803300840098003003624ec6e0802b004e0b441308a6f009a18dc69d88590ece00ec1de8af91bc60062026c0210026000c00d893b09121724537826105a23704015804d1a92284419d815d019e223c1d28f71012a01aa026c0030026006c49d8261031618da00dc021002600ac00180270c7a24cc54b801b0077098416886371df61c3c01d8069033a358a01dc0cf0316135a00dc4890b9229bc13082d1152e18f431b8efb0bbe1c3c053801b07920f3412b804d0ada01644c6888f1c0a062c1908d490b161a5c00a401b819612242e485df0c7a2a5c77d8a6f05a211f400c80ed14f60b542ab84c7002a263457c800b0b160da43c2401988fa032c05382610c6e2a5c01f8a6f05a204ec00c84fb00f210dc180841d111e062c63083e91b0a09a438340198912172453780350bee138c37b832b1c0a38dc57c8e87041a39441d440138042006c001803b02ee004c015802706363c5c27382e3152e014c31e895d120225bc00c807114fa266401a84b1131a0a9c04b401992ba0ae414880191cba03b408b83490029014e01080030026139c54b82e3004e3c5c01d801b052200ac484896512ee0ae402980ed00e22c7408b8e5c80a7000c4b2802b12120ae44bb801309ce009c78b801b063600840bb8291000e268458b84b114fa00d44ca80bd012e19344c387cd0e722d04029805d0902026c07080a91459017621d8c8502a9014e23f847d0136323c3af403b8036004c148802b00060084013800719a60b7c18d8f1709ce2a5c01d8909134225dc02980151c1a0d4402e8f510a5a13f454f84cf08fe11f46bc875e80bb006c0018e0d06362684232800700ab2dc459140539696008201dcf170636334c31e8e2f120226644b784b1007639741ec808300ba005451d80350f9a307443d8c42807718f44b78cd3133224047178a69002a00ec7a884fd16e500ee31e8999087e21ec54f403792de02045b3898c8037004c001802115b6139a009c0030042004c00d802f0c7a2ccc4ae402f9666259200dc0030042006c0bb86a714c9006e001831b000e00840178b4916821fbc4f088230fd21dc43f0880f0fb206a4009802b0006006c3048235047e00dc31e890112ba0af466982df0e520a644cc833b0152052c05a84e909b23974092866309361934605830b075100de4848965057a334c14c80a9016a261c24d8a6909fa056a017c003004e3c5a009c0030042009c0038383002605dc18d87151e2d004e01582911106000c0108027000e00bc6de8f1703520a444418383039600dc3f4877117a20a6400280131cba2c2405a8f66806f2d2478b402f9e2e06a42c180148057000c0108027000e0b94052864d005611fc240843b006e0cb401786a8806f02940158f2b08fe120421d8d4f0c6e098c00284cf05ca19342e58a290d4e0bf401b80ed00e2005421a81710d0603fc35e403780f213ec6c2802f827a1d42015c2e5145200ac18d86ed16663ca4021836480570b9432680a50c0617540178ef9051500a603f8a10802f240c4cd845f104a209c5c087131b6a24740198a971302386c25382e68007005c013802100aa000c01b8085148a1b440298412802f008402a80850056022a007c77518cd000e02a80210da200a429a821b004e00cc22f86470baa0ffc27e864b056a121c042811b000e014c03b8dbb145229bc002813f0a62))) (q (q (ReplayFast.packedGroup 6 0x2c4a019c017005a000c0068013008609c416880010c6618c442e803314f6192c01b840110b201a42bd8585078211ec1e5803900820ab46b18a5d158d0106001800d05a2000400b8013008600b442e803314f6192c01b86330802216401c80690c6215ec2c283c1079611ec0e1827102ee139c18d8e5d0d02001c19d837d0cba3dc431e898d0c92257201cc6331abe054c0a882ac806f09b46a340339cba0b4434080030c663284282803313b60e6c1b283a716c500ce72e8ca1094609c40238e0d0006004c27382d10c6618c400384011eee216401c80690af6067c2c283c107860f2c623864b0f3a1e943d086f70f62036c3e78e37091e15440c780d703b100b6244800c802f0034244800d05a200040038017005a39746508f170a0a21746b884a31476127c410819f1a920cec34386a70c9500b600b800d05a2000453d8b570c9605dc56f80030c66001c72e85d51e2e21740b884350a4633447b34017801a0b4451e800d002e069c09b401780021a0400186551836195c002845f001a0b44003802d03c21a0c4108b41008234a40228343002e15d40cf8a110af6013477081f30cd229ba016c45f05a21474372817b03d20d82009c2d70b8a1852006c00d0026156c6a380511451004e009800d0006008631980a30ab5004e00680030c66148c2ad400d8002000c009800d0caa3972006c00d0002004c4be800312f600b4010845f0cae260c0028a8719a6255a010c001002625ec016800d12fa008466983aa805b0034000801312fa24b447d88210ed63974427800308be195c3718f9d13060014325842708520d3c15a8295052e0d5405681ad130217146698178802700340018013006e014c0168657006600144b6896b069e1b8c285864b0d1a0ad4410876b13b900b6029803700260004010802d19a6015441083aa80ab02d43b58a3b146625541b88958805b00340164053806e004c00680010006195432e802100a600b601689a080a7001466981e510421dac4ee8ad115e900de009800d11f23ddc019c0030caa195c002834f006620dc47f88fd0dc63e7421384290a16192c34682b510421dac61782950a5202ec05c89030b8a23c40d081a5088900ce0018657000a195400484ab00662e6401b850b00b500ce0018657000a117c32a8633000e00cc66986e502f60b7c2a988df03d20962019c4ab12b200cc2858cd112bd00de5198b45150d00ce4ac850b14b62aa44884013801a000c00388f3125624c4793845f0caa195c7ce8937125e00142858cd1126a1714669890d01a624a2006c013006623cc49584a71e4e20fc282800308be195432b8937125e001435b8b9b084a10a443a8031103e1dd4633800c8067004c2828543000200cc47c84a7166a28ec410803708be3e0201bc0330a8600b44bb4033802614142a18001094600cc010802d101a2422019c4a30a0a000c003845f0caa195c002834f0d1a2084411882514762e9c5c08b3507aa11d441b801f11fa109423286b703fe04ac1048550802700044b4892d0006001c019898708be195c4c18013000900ce0008dac805f15647bb402d800218f47bb8e5d1942380c4b784ab0f8e2052010c0210c7a1ab4357899919a62572010c6a70042334c323896502ee16f42e5838480431a0470689a10d7600ba009c4650225000601080530002004c01b807107a200b432586a7006601dc2738f7710ba328418d8007008e00e42588cc2808f0c6c4e084651d7900ce0198015005a192c35380030026014c01b83d1000201c40108633000e1bdc47386550cae199c14381e508fa063c41083c30f3e00ac00f891f133a25cc2588c64806700b432586a700660004038802100a6004c00180070ca629a4273831b032e011a016c00100e200840298003000e0b7c016865309ce0c6c0bb8189008f25dc484814f12c900b616f800100e200840298013000e39fc016831b03120f4a016c01505be000403880210026000c32b81dd005a26644ad899d02662462016c00700260004029802100e20ad416f80151cfe000c32b800503ba07944118ba7008e067c410876b0caa00dc01983f507e618cc318802d185e02a424d853d00de01b402a8283031a01a2023cab3005a043a019c0030026014c01b83d1000201c401080070baa193432382b505be1a9c01d86550cae194c04389d28043014c00080130006001c0198a5b05c628e401b80711e2e192c1e886a700aa1dcc23e84cf0042196c53480050ae61f843f3880f170215e431e87a912b9008600180530026296c3198037147201543b9847d099e0b8c32586a700660004038831b002a011c53e8f771942008409a8a9f09c6205a02ac47f00ba1202029c0030c660c4407d80330145000600980011ec6156a000cadb08be2ccc0098af5006e0f4401d8c790b7a000201dc4e71e4e000c0038f17035215dc3f48771052a00ec32d8015163a18f47b7403b9d6618f42954037893a05540ab84988027000c31980070012004c22f86550cae194c0198a2500e2001400a80431cfe27c41688a6f0cce19a423e82870786063c0158863003e016c48f8961133a25cc5278039096205bc161823711d603da015c0050056244c4b789551dee04ca015c02b11fe256c2298918805700ac47888ab122e244425886831592025a015c46511de23dc2588c471de6230a009c00305a2) (ReplayFast.packedGroup 6 0x42c1978df3002e253c4df8135001619fc49084eb09ea004c129893905961bfa00ccc53101628242df85eb13e9005e2ee866b0dbd00560048001000a258c4db800f065e002c0048001000a258c0018633001e0cbc60689b70dd2003400a80ef002e13dc27a866b04a6300437f82cb160630ac2c08db2802f0cbc3748633066219fc2ed8801014e38e424187df0045005600480030002003c275800512c60cbc32989bf0cae253c4db86e90c66001c4d880150cfe176c4008135014e2484675801312710056374863309ee13d4335813504a6175c60040139c822cfa007c0011c5500360048001000a258c006894f001e00040048985136e000c3198e2b0caa194c374805b065e26fc606850b0fe6004c09a84f70bb619fa009c0090002000c3198e2b065e30344838653137e2614490803d155213bc56289390662176c2848e0500461472007c001001226140028963136e000c3198e2b0caa194c02d810b065e26fc09a8c0d0a16248401e81310bba2b12006c00116b6000a002c0090002000c5af80090002000c0028343170500160048001000a26fc0008b790005001600080031c62001434082f10706002400089b70006264c32f86e7001a003c3a4881f0d1a13bc27e850b130a31f424d856101d205446af400f8012000443382f70206041c075400d8616002e4fc8ac4800b00240008867133e002c4c980050852109428082ff103e209c3a487750e26319c007830d076a0804101852f092a05a468a800d01a900160048001000a267c4338993084a140417f881f0e921dd4007830d07fa1d8c1008246801f0024000886708d100160008009000a264c005c0011c62000a002c0010012267c4338427084a140417f881f104e1dd43898c67000a241c005800d03fe1042006c0010706000c35f8009133e18cc0b48391071e0ad41858cb68017140417f881f0eea319c004800110ce08dc11e852f020e159c25f4005800200244cf850105fe207c3ba8c67104e1c4c21284290706000c35f8867149e05bc2d4823d0a5e0e6468a80ab0406124a000c00300120004005845f0caa195c3298005002a01dc54b801303c2003402d899d003e218c48f8961082a05bc17f82c3149e0d0c0308821104e08dc11e852f0ed60dd468a8355130602a400c8936801b0034001800b0ca6005432b80050686005a006c00d0006002c32980010cae001400a80770026078422f86550036001c47b8959108e256c21484250a02007411c86831b1e0d4c40f823f001e14ba009c65300ee117c00d84ef1f3a105c009401d908e00540f0895b0d0a08e4280881f1046209c6c78775174e08fc6338607076a1324101849502ce041c055814c802f0034001800b0cae0014329801500ee117c32a801b000e1ae4543824310462e9c3078459002604cc480898d149e2662009c6e309de13c4654400d8006000400586550cae194c00a8a97000a01dc1ff80071236245c488883b0852109454383431042207c3ed874903fe080c08482f7061e064c025856f0f260eda005c0030002001c54b84e70026170c2e48f17001629a4669800d05d6005c0ad8e411e4d003632e800c802f000c00080130b92170c78b800b14d20b7c3198c0f19a6299454b800705d6056c4108b410aea15cc0cf83d1074a3034557803f002e0a8427d4017942235240ae86df08fa3a0c0cc846a801b197c2ef810d098236aa005c001002617242e18003152e18cc0038177002e00d4076865b000a0034168800b1a8e32e403c8d84801b007418d400b8006005c32d800b0002004c2e481770b862a5c319864b0d26008436f8d85050e320c6a4800d04b9008600180010026172400b80ed006a05dc2e18f17152e18cc318800700f211f423f83c900d20664143830b031a067c2ba87e916821c4c3f783f70c7a0c1200bc00b0002004c2e4817700060c6c2e18f17152e139c00380150d7a006c7bb82c304623c9c16887070262015c00b819f0051006e3198cb91452029417288e714323722005c0030002006c0058f7705ca04142f0401b8002004c2e4817700060c6c2e18a97000e196c04a800500360076793825d0c7a03c200dca6f003202dc34885a68017000400985c902ee000c18d85c31e2e2a5c2738007002a1af416182311e4e0b4400c8707019604c4263800b00ae005c0cf8d4906d20f6a00bc5750fd2278406d882316562e740c78d390009004e0018001152e18c432384890c9a0ad41728d2d05be004c158803b07a2127424c8421182e1a440af8f870a7a35e4260847e8027000432682df1a5a0b9415a86470d4e122454b800d018a0122006ce5d1e4e18f408a80731b7a00bc00a40018006003400a865b0ca603b401a800114d2004c01080171942397442e84a302da007200bc02115b6296c0bb822f1e2e328472e8b6d10b9004e001800d002a194c0768035000218c4003848914de1b6434780130d4a069c013801a8027000c31982d1001a00545378693055a352436c86a7091229a432980ed0002010c1b280030c62001c2ea8ca11cba0c6c42e84e71eee07042c2846509462c3c6d78766801b000400186330c62001c340800d05a2005c1388013005a00cc32a86570186100442c809b00d215ec2c283c107860f2c3258a2514861a9c3718b0d1836063c341802b1042267400f89731306247c4b087390946)) (q (ReplayFast.packedGroup 5 0x19544c9850b0cae253c00684ef120e00445548939002625d423e847f13520f241e6806915d238144b1401380120004001800f0ca626fc48380110016261432b894f0caa264c2858aa91272072c009800500120004001800f0caa264c32989bf0016261400880310852109c32b894f120e219c003823903bd004e0048001000e002c4c280030caa264c32989bf002212444d883ff001a13bc00286031c961d0c28e85d9042a060c0114011801a0004004800b130a00140018633001e195432b865309de31f44c9894f137e11f428589a913e6241c3f9813107920cd40348199050e0ad400889391d5a14744908ae912c500461a78e8d13b900360008e2b000a00040018009133e27dc0058563130a219c00386550cae194c4c9894f137e109c21484251a2e207c4118775174e319c0ff835f09a6013c30385470bd1002e0048001001625d400280030c66001c71586570ca6253c4df800d09de27cc23e8013150e258c3a18075087a00441dd81350f32147458140138012001c0018001000a002c4ba8e2b13520034277847d078627cc329860310421f6c2b7818f0026392c3a1851d00ea0eec5814013800a002400089a9000638ac003800b12ea0034277847d078620843ed856f031e208c5d384f113e631f4303860908b208d43e18015087a004c3a184fd06390056277847d09e227cc5218059004a08641dd8665160614746544013800a000400480030ca626fc00383c310421f6c2b7818f168213bc32b894f0c6618c421e83cb0e8601a44b1818d15d2067c49081b502e9003632989bf0c06267c27580d916e5002e00680050002000c3188007001238ac4d4800b0caa195c32989b1129e26fc4058a0907da171c27e815f0152248457489631be600fc009813109de11fc3a18d79042a1472009c4fd129e26fc2e3892115d2258c301899f0bfe14f403e8591089a20840cf841d0fb61dac1e1856f053a063c28e8938801b00040018631001238ac32a8653001626c44058a091022114461d400b800200240018e2b0ca626fc32a8005001613bc2758142801715c40058005000200240018e2b0ca626fc32b894f0caa264c4d483ff0c06219c00382731a8e11f436f847f1486241c1e4867f00d21a9c0cc800d12c61be41a18a870a862f6c411882507a22bc404f400d948619fc3538657129e194c31981350a3a1d0c2758066801700140008009000638ac32989bf0cae253c30186330c62001c335866d0f7211f436f83c9042a01a4143818d056a067c0ba87e913c21dc44118a2f150e026449c4005801200040018631136e003400a8019136200144b18633000e38ac32b86530dd2) (q (ReplayFast.packedGroup 2 0x19544c98653137e004400a8975092226c40098921000a195c30180170d4e03bc7254017937e264c4c287a7006202a46e94015801200040098921001a003c27780030ca6195c32a801100160014301847d08fe0f241e680690262290c27681991dda392c3d34013800a00040048003001e194c4df800b130a) (ReplayFast.packedGroup 0 0x2003400189f31c55000e0048001000e002c4c28003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1543332 : (runProg 6 (evenMask 217) (s1543332,get4 s1543332 0) p1543332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h53 h54 h55 h58 h90 h105 h106 h108 h114 h123 h181
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u37 := (R (R (R (R (R u53 (R Z2721 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u21 := (R (R (R (R (R u53 (R Z2722 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u85 := (R u21 Z1004 21)
  have u101 := (R u37 Z1852 37)
  have good : Claims4 f s1543332 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u53 (R u21 Z1019 21) 53),Z1820,(R Z2858 u117 117)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3949,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u90 Z1307 90),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3211⟩,⟨⟨Z584,(R Z4025 u114 114),Z584,Z584⟩,(R Z1476 u85 85),Z2385,Z3319⟩,⟨⟨(R u21 (R u1 Z804 1) 21),Z4126,(R u21 (R u1 Z804 1) 21),(R u21 (R u1 Z804 1) 21)⟩,Z1586,Z2626,Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3883,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1118 7),(R Z1850 u108 108),Z2899⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z3967,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,Z1351,(R (R Z2222 u105 105) u123 123),(R Z3260 u123 123)⟩,⟨⟨(R Z631 u69 69),Z4045,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u90 Z1512 90),Z2414,Z3376⟩,⟨⟨Z900,Z4145,Z900,Z900⟩,Z1623,Z2654,Z3656⟩⟩,⟨⟨⟨Z189,Z3910,Z189,Z189⟩,Z1178,(R Z1952 u101 101),(R u58 Z3066 58)⟩,⟨⟨Z504,Z3987,Z504,Z504⟩,Z1385,Z2305,Z3277⟩,⟨⟨(R u70 Z677 70),Z4078,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1537,Z2434,Z3445⟩,⟨⟨Z939,Z4167,Z939,Z939⟩,(R (R Z1687 u101 101) u105 105),Z2680,Z3737⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3928,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 (R u90 Z1246 90) 121),Z2023,Z3158⟩,⟨⟨Z550,Z4007,Z550,Z550⟩,(R u90 Z1415 90),Z2358,Z3301⟩,⟨⟨(R u71 Z732 71),Z4098,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1566,(R Z2484 u108 108),Z3545⟩,⟨Z981,Z1769,(R (R Z2801 u114 114) u117 117),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R u6 Z1060 6) 21),Z1824,(R (R Z2881 u54 54) u55 55)⟩,⟨⟨(R u1 Z370 1),Z3953,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u90 Z1318 90) u122 122),Z2177,(R (R Z3235 u55 55) u61 61)⟩,⟨⟨Z599,Z4030,Z599,Z599⟩,(R Z1480 u85 85),Z2390,Z3327⟩,⟨⟨(R u65 Z832 65),Z4131,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1607,(R Z2641 u123 123),Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3895,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1144 71),(R u53 (R u37 Z1869 37) 53),Z2908⟩,⟨⟨Z474,Z3973,Z474,Z474⟩,Z1360,Z2231,Z3265⟩,⟨⟨(R u6 Z642 6),Z4064,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1517,Z2419,Z3384⟩,⟨⟨Z907,(R Z4150 u114 114),Z907,Z907⟩,Z1634,Z2658,Z3670⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3914,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1193,(R u37 (R u7 Z1973 7) 37),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z516,Z3991,Z516,Z516⟩,Z1395,(R Z2325 u105 105),Z3281⟩,⟨⟨(R u7 Z697 7),(R Z4083 u114 114),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1541,Z2456,Z3467⟩,⟨Z950,(R u106 Z1721 106),Z2690,Z3758⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3934,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1255 121),Z2034,Z3188⟩,⟨⟨Z554,Z4011,Z554,Z554⟩,Z1419,Z2363,Z3305⟩,⟨⟨Z749,Z4103,Z749,Z749⟩,Z1571,(R u121 Z2528 121),Z3574⟩,⟨Z990,Z1777,Z2837,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1099 70),Z1829,(R Z2885 u54 54)⟩,⟨⟨(R u65 Z399 65),Z3959,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1322,(R (R Z2194 u41 41) u59 59),Z3240⟩,⟨⟨Z616,Z4035,Z616,Z616⟩,Z1485,Z2398,Z3337⟩,⟨⟨Z858,Z4136,Z858,Z858⟩,Z1612,(R Z2646 u123 123),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3900,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1156 71),(R u37 (R u6 Z1912 6) 37),(R u121 Z2939 121)⟩,⟨⟨Z480,Z3977,Z480,Z480⟩,(R Z1373 u123 123),Z2241,Z3269⟩,⟨⟨(R u70 Z661 70),Z4069,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1522,Z2424,Z3408⟩,⟨⟨Z919,Z4155,Z919,Z919⟩,Z1639,Z2662,Z3716⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3920,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1202,(R u71 Z2002 71),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z525,Z3997,Z525,Z525⟩,(R u90 Z1405 90),Z2331,Z3291⟩,⟨⟨(R u71 Z717 71),Z4088,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1549,Z2460,Z3501⟩,⟨Z957,Z1746,(R Z2694 u114 114),Z3762⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3938,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1261 121),Z2051,Z3199⟩,⟨⟨Z574,Z4015,Z574,Z574⟩,Z1428,(R u106 Z2368 106),Z3309⟩,⟨⟨Z760,Z4107,Z760,Z760⟩,Z1576,Z2594,Z3579⟩,⟨Z995,Z1784,Z2841,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3879,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1105 u85 85),Z1841,Z2891⟩,⟨⟨(R Z417 u105 105),Z3963,(R Z417 u105 105),(R Z417 u105 105)⟩,(R (R Z1346 u25 25) u59 59),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3251⟩,⟨⟨Z625,Z4040,Z625,Z625⟩,(R u90 Z1508 90),Z2410,Z3353⟩,⟨⟨(R u90 Z876 90),(R Z4140 u114 114),(R u90 Z876 90),(R u90 Z876 90)⟩,Z1618,Z2650,Z3645⟩⟩,⟨⟨⟨Z161,Z3904,Z161,Z161⟩,Z1170,(R u70 Z1947 70),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z490,Z3981,Z490,Z490⟩,Z1381,(R u37 Z2278 37),Z3273⟩,⟨⟨(R u70 Z670 70),Z4074,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1531,Z2430,Z3434⟩,⟨⟨Z931,Z4163,Z931,Z931⟩,(R u37 (R u1 Z1653 1) 37),Z2666,Z3722⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3924,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1212,Z2011,(R u121 Z3143 121)⟩,⟨⟨Z534,(R Z4001 u114 114),Z534,Z534⟩,Z1411,Z2345,Z3295⟩,⟨⟨(R u71 Z726 71),Z4093,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1562,Z2469,Z3514⟩,⟨Z975,Z1754,(R Z2699 u114 114),Z3776⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3943,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u90 Z1300 90),Z2061,(R Z3206 u122 122)⟩,⟨⟨(R Z578 u108 108),Z4020,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1457,(R u106 Z2374 106),Z3315⟩,⟨⟨Z786,Z4112,Z786,Z786⟩,Z1582,(R (R Z2619 u55 55) u59 59),Z3595⟩,⟨Z1002,Z1795,(R Z2854 u117 117),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u53 (R u21 Z1022 21) 53),Z1821,Z2859⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3950,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u90 Z1309 90),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R (R (R Z3232 u55 55) u59 59) u61 61)⟩,⟨⟨Z590,Z4026,Z590,Z590⟩,Z1477,Z2386,Z3320⟩,⟨⟨(R u65 Z821 65),Z4128,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1587,Z2627,Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3884,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u21 (R u7 Z1122 7) 21),(R Z1851 u108 108),Z2902⟩,⟨⟨(R u106 Z460 106),Z3968,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1353,Z2228,(R Z3262 u123 123)⟩,⟨⟨(R Z632 u69 69),Z4046,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u90 Z1513 90),Z2415,Z3378⟩,⟨⟨Z902,Z4146,Z902,Z902⟩,Z1625,Z2655,Z3658⟩⟩,⟨⟨⟨Z190,Z3911,Z190,Z190⟩,Z1181,(R u37 (R u7 Z1962 7) 37),(R Z3077 u59 59)⟩,⟨⟨Z506,Z3988,Z506,Z506⟩,Z1392,Z2306,Z3278⟩,⟨⟨(R u70 Z679 70),Z4080,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1538,Z2435,Z3446⟩,⟨Z942,Z1693,Z2681,Z3739⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3931,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 (R u90 Z1249 90) 121),Z2025,(R (R Z3182 u54 54) u61 61)⟩,⟨⟨Z551,Z4008,Z551,Z551⟩,(R u90 Z1416 90),(R u106 Z2360 106),Z3302⟩,⟨⟨Z739,Z4099,Z739,Z739⟩,Z1567,Z2485,Z3546⟩,⟨Z985,Z1772,(R (R Z2802 u114 114) u117 117),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1071 6),Z1825,(R (R Z2882 u54 54) u55 55)⟩,⟨⟨(R u1 Z379 1),Z3954,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R u90 Z1319 90) u122 122),(R (R Z2191 u41 41) u59 59),(R (R Z3236 u55 55) u59 59)⟩,⟨⟨(R Z602 u5 5),Z4031,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1481,Z2394,Z3328⟩,⟨⟨(R u65 Z834 65),Z4132,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1609,(R Z2642 u123 123),Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3896,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1146 71),(R u37 (R Z1874 u5 5) 37),Z2909⟩,⟨⟨Z475,Z3974,Z475,Z475⟩,(R Z1370 u123 123),Z2232,Z3266⟩,⟨⟨(R u6 Z648 6),Z4065,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u90 Z1518 90),Z2420,Z3385⟩,⟨⟨Z909,(R Z4151 u114 114),Z909,Z909⟩,Z1635,Z2659,Z3689⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3915,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1194,(R u71 Z1991 71),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z519,Z3992,Z519,Z519⟩,(R u90 Z1402 90),(R (R Z2327 u101 101) u105 105),Z3282⟩,⟨⟨(R u7 Z703 7),Z4084,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1544,Z2457,Z3472⟩,⟨Z951,(R u106 Z1724 106),Z2691,Z3759⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3935,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1257 121),Z2042,Z3192⟩,⟨⟨Z556,Z4012,Z556,Z556⟩,Z1420,Z2365,Z3306⟩,⟨⟨Z752,Z4104,Z752,Z752⟩,Z1572,(R u121 Z2529 121),Z3575⟩,⟨Z992,Z1778,Z2838,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3876,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1100 70),Z1831,Z2886⟩,⟨⟨(R u65 Z405 65),Z3960,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1339,(R Z2195 u59 59),Z3241⟩,⟨⟨Z618,Z4036,Z618,Z618⟩,Z1496,Z2399,Z3339⟩,⟨⟨(R Z866 u26 26),Z4137,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1613,Z2647,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3901,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1158 u85 85),(R u6 Z1920 6),(R u121 Z2941 121)⟩,⟨⟨Z481,Z3978,Z481,Z481⟩,(R Z1374 u123 123),Z2242,Z3270⟩,⟨⟨(R u70 Z664 70),(R Z4070 u114 114),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1523,Z2425,Z3415⟩,⟨⟨Z926,Z4156,Z926,Z926⟩,Z1640,Z2663,Z3718⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3921,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1204,(R u71 Z2003 71),(R u121 Z3132 121)⟩,⟨⟨Z526,Z3998,Z526,Z526⟩,Z1406,Z2332,Z3292⟩,⟨⟨(R u71 Z720 71),Z4089,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1550,Z2461,Z3508⟩,⟨Z961,Z1748,(R Z2695 u114 114),Z3763⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3940,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u90 Z1296 90),Z2054,Z3200⟩,⟨⟨(R Z575 u108 108),Z4017,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u21 Z1430 21),Z2369,Z3310⟩,⟨⟨Z768,Z4109,Z768,Z768⟩,Z1578,(R (R (R Z2615 u49 49) u55 55) u59 59),Z3589⟩,⟨Z998,Z1786,Z2849,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3880,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1110,(R Z1846 u108 108),Z2893⟩,⟨⟨Z421,Z3964,Z421,Z421⟩,(R Z1347 u59 59),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3257⟩,⟨⟨(R Z627 u69 69),(R Z4041 u114 114),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1509,Z2411,Z3372⟩,⟨⟨(R u90 Z882 90),Z4141,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1619,Z2651,Z3651⟩⟩,⟨⟨⟨Z164,Z3905,Z164,Z164⟩,Z1172,(R u70 Z1949 70),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z493,Z3982,Z493,Z493⟩,Z1382,(R u37 Z2285 37),Z3274⟩,⟨⟨(R u70 Z673 70),Z4075,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1534,Z2431,Z3436⟩,⟨⟨Z933,Z4164,Z933,Z933⟩,(R u65 Z1670 65),Z2667,Z3724⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3925 u114 114),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1213,Z2016,(R u121 Z3144 121)⟩,⟨⟨Z537,(R Z4002 u114 114),Z537,Z537⟩,(R u90 Z1412 90),(R Z2355 u42 42),Z3296⟩,⟨⟨(R u71 Z727 71),Z4094,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1563,Z2477,Z3515⟩,⟨Z976,Z1760,Z2793,Z3778⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3944,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u90 Z1301 90),(R u106 Z2161 106),(R Z3207 u122 122)⟩,⟨⟨(R Z579 u108 108),Z4022,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1460,Z2379,Z3316⟩,⟨⟨Z787,Z4123,Z787,Z787⟩,Z1583,(R (R (R Z2620 u49 49) u55 55) u59 59),Z3596⟩,⟨Z1003,Z1797,(R Z2855 u117 117),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3863,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R Z1025 u5 5) 21),Z1822,Z2878⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3951,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u90 Z1312 90),(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R (R Z3233 u55 55) u59 59) u61 61)⟩,⟨⟨Z593,Z4028,Z593,Z593⟩,(R Z1478 u85 85),Z2388,Z3321⟩,⟨⟨(R u65 Z826 65),Z4129,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1595,Z2630,Z3615⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3885,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1127 7),(R u53 (R u37 Z1860 37) 53),Z2903⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3971,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,Z1354,Z2229,(R Z3263 u123 123)⟩,⟨⟨Z633,Z4047,Z633,Z633⟩,(R u90 Z1514 90),Z2416,Z3380⟩,⟨⟨Z903,(R Z4147 u114 114),Z903,Z903⟩,Z1626,Z2656,Z3660⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3912,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1184,(R u7 Z1965 7),Z3096⟩,⟨⟨Z507,Z3989,Z507,Z507⟩,Z1393,(R (R Z2323 u101 101) u105 105),Z3279⟩,⟨⟨Z686,Z4081,Z686,Z686⟩,Z1539,Z2439,Z3456⟩,⟨Z945,Z1705,Z2682,Z3749⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3932,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 (R u90 Z1251 90) 121),Z2028,Z3186⟩,⟨⟨Z552,Z4009,Z552,Z552⟩,(R u90 Z1417 90),(R u106 Z2361 106),Z3303⟩,⟨⟨Z745,Z4100,Z745,Z745⟩,Z1569,(R Z2486 u108 108),Z3547⟩,⟨Z986,Z1774,(R (R Z2804 u114 114) u117 117),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1095 70),Z1826,(R (R Z2883 u54 54) u55 55)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3955,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R u90 Z1320 90) u122 122),(R Z2192 u41 41),(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨⟨Z610,Z4033,Z610,Z610⟩,Z1483,Z2395,Z3333⟩,⟨⟨(R Z840 u85 85),(R Z4133 u114 114),(R Z840 u85 85),(R Z840 u85 85)⟩,Z1610,(R Z2644 u123 123),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3897,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1153 71),Z1905,Z2910⟩,⟨⟨Z477,Z3975,Z477,Z477⟩,(R Z1371 u123 123),Z2233,Z3267⟩,⟨⟨(R u6 Z653 6),Z4067,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u90 Z1519 90),Z2421,Z3390⟩,⟨⟨Z913,(R Z4152 u114 114),Z913,Z913⟩,Z1636,Z2660,Z3690⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3916,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1196,(R u71 Z1993 71),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z521,Z3995,Z521,Z521⟩,(R u90 Z1403 90),(R (R Z2328 u101 101) u105 105),Z3283⟩,⟨⟨Z709,Z4086,Z709,Z709⟩,Z1546,Z2458,Z3491⟩,⟨Z952,(R u106 Z1730 106),Z2692,Z3760⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3936,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1258 121),Z2048,Z3193⟩,⟨⟨Z559,Z4013,Z559,Z559⟩,Z1421,(R u106 Z2366 106),Z3307⟩,⟨⟨Z755,Z4105,Z755,Z755⟩,Z1573,(R (R Z2537 u114 114) u117 117),Z3577⟩,⟨Z993,Z1780,Z2839,Z3826⟩⟩⟩,⟨⟨⟨⟨Z35,Z3877,Z35,Z35⟩,(R u70 Z1102 70),Z1835,Z2887⟩,⟨⟨(R u65 Z408 65),Z3961,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2196 u41 41) u59 59),Z3245⟩,⟨⟨Z619,Z4038,Z619,Z619⟩,(R Z1506 u26 26),Z2401,Z3341⟩,⟨⟨Z872,Z4138,Z872,Z872⟩,Z1614,Z2648,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3902,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1163,(R u70 Z1944 70),(R u121 Z2943 121)⟩,⟨⟨Z484,Z3979,Z484,Z484⟩,Z1375,Z2243,Z3271⟩,⟨⟨(R u70 Z667 70),Z4071,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u90 Z1525 90),Z2427,Z3422⟩,⟨⟨Z928,Z4157,Z928,Z928⟩,(R u1 Z1644 1),Z2664,Z3719⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3922,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1207,(R u71 Z2004 71),(R u121 Z3137 121)⟩,⟨⟨Z527,Z3999,Z527,Z527⟩,Z1408,Z2333,Z3293⟩,⟨⟨(R u71 Z721 71),Z4090,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1553,Z2463,Z3510⟩,⟨Z973,Z1751,(R Z2696 u114 114),Z3764⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3941,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u90 Z1297 90),Z2059,Z3204⟩,⟨⟨(R Z576 u108 108),Z4018,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1431,Z2371,Z3313⟩,⟨⟨Z771,Z4110,Z771,Z771⟩,Z1579,(R (R (R Z2616 u49 49) u55 55) u59 59),Z3591⟩,⟨Z1000,Z1789,Z2850,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3881,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u21 (R u7 Z1113 7) 21),(R Z1847 u108 108),Z2896⟩,⟨⟨(R (R Z446 u26 26) u42 42),(R Z3965 u114 114),(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,(R (R Z1348 u25 25) u59 59),(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z3258 u123 123)⟩,⟨⟨(R Z628 u69 69),Z4042,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1510,Z2412,Z3373⟩,⟨⟨(R Z894 u114 114),Z4143,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1620,Z2652,Z3652⟩⟩,⟨⟨⟨Z187,Z3906,Z187,Z187⟩,Z1174,(R u70 Z1950 70),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z495,Z3985,Z495,Z495⟩,Z1383,(R u37 Z2291 37),Z3275⟩,⟨⟨(R u70 Z674 70),Z4076,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1535,Z2432,Z3437⟩,⟨⟨Z935,Z4165,Z935,Z935⟩,(R u65 Z1676 65),Z2678,Z3733⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3926 u114 114),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1214,Z2019,(R u121 Z3150 121)⟩,⟨⟨Z548,Z4003,Z548,Z548⟩,(R u90 Z1413 90),(R u106 Z2356 106),Z3297⟩,⟨⟨(R u71 Z729 71),(R Z4095 u114 114),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1564,(R Z2482 u108 108),Z3517⟩,⟨Z977,Z1763,Z2794,Z3783⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3945,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u90 Z1303 90),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),(R Z3209 u122 122)⟩,⟨⟨Z580,Z4023,Z580,Z580⟩,Z1466,Z2382,Z3317⟩,⟨⟨Z789,Z4124,Z789,Z789⟩,Z1584,Z2623,Z3602⟩,⟨(R u21 Z1009 21),Z1798,(R Z2856 u117 117),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,Z1823,(R (R Z2880 u54 54) u55 55)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3952,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u90 Z1317 90) u122 122),Z2170,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z596,Z4029,Z596,Z596⟩,(R Z1479 u85 85),Z2389,Z3322⟩,⟨⟨(R u65 Z828 65),Z4130,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1598,Z2636,Z3616⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,(R u71 Z1142 71),(R u53 (R u37 Z1866 37) 53),Z2907⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3972,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,Z1356,Z2230,Z3264⟩,⟨⟨(R u6 Z641 6),Z4063,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1516,Z2418,Z3382⟩,⟨⟨Z905,(R Z4149 u114 114),Z905,Z905⟩,Z1629,Z2657,Z3661⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3913,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1186,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z510,Z3990,Z510,Z510⟩,Z1394,(R (R Z2324 u101 101) u105 105),Z3280⟩,⟨⟨(R u7 Z691 7),Z4082,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1540,Z2446,Z3465⟩,⟨Z947,(R Z1715 u42 42),Z2683,Z3756⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3933,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 (R u90 Z1252 90) 121),Z2033,Z3187⟩,⟨⟨Z553,Z4010,Z553,Z553⟩,Z1418,(R u106 Z2362 106),Z3304⟩,⟨⟨Z746,Z4101,Z746,Z746⟩,Z1570,(R Z2487 u108 108),Z3572⟩,⟨Z987,Z1775,(R Z2805 u114 114),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1097 70),Z1828,(R Z2884 u55 55)⟩,⟨⟨(R u65 Z396 65),Z3956,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u90 Z1321 90) u122 122),(R (R Z2193 u41 41) u59 59),Z3239⟩,⟨⟨Z612,Z4034,Z612,Z612⟩,Z1484,Z2396,Z3335⟩,⟨⟨Z845,Z4134,Z845,Z845⟩,Z1611,(R Z2645 u123 123),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3899,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1155 71),(R u37 (R u6 Z1909 6) 37),Z2911⟩,⟨⟨Z478,Z3976,Z478,Z478⟩,(R Z1372 u123 123),Z2240,Z3268⟩,⟨⟨Z656,Z4068,Z656,Z656⟩,(R u90 Z1520 90),Z2422,Z3405⟩,⟨⟨Z916,Z4154,Z916,Z916⟩,Z1637,Z2661,Z3696⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3919,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1200,(R u71 Z1994 71),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z522,Z3996,Z522,Z522⟩,(R u90 Z1404 90),Z2329,Z3284⟩,⟨⟨(R u71 Z714 71),Z4087,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1547,Z2459,Z3498⟩,⟨Z954,(R Z1742 u114 114),Z2693,Z3761⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3937,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1260 121),Z2049,Z3198⟩,⟨⟨Z565,Z4014,Z565,Z565⟩,Z1426,(R u106 Z2367 106),Z3308⟩,⟨⟨Z758,(R Z4106 u114 114),Z758,Z758⟩,Z1575,(R (R Z2564 u49 49) u54 54),Z3578⟩,⟨Z994,Z1783,Z2840,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3878,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1103 70),Z1837,Z2890⟩,⟨⟨(R u65 Z411 65),Z3962,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1345 u25 25) u59 59),Z2214,Z3247⟩,⟨⟨Z622,Z4039,Z622,Z622⟩,(R Z1507 u26 26),Z2409,Z3351⟩,⟨⟨(R u90 Z873 90),Z4139,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1617,Z2649,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3903,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1168,(R u70 Z1946 70),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩,⟨⟨Z487,Z3980,Z487,Z487⟩,Z1380,Z2276,Z3272⟩,⟨⟨(R u70 Z668 70),Z4073,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u90 Z1526 90),Z2429,Z3432⟩,⟨⟨Z929,Z4162,Z929,Z929⟩,(R u37 (R u1 Z1647 1) 37),Z2665,Z3721⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3923,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1210,(R Z2005 u101 101),(R u121 Z3138 121)⟩,⟨⟨Z533,Z4000,Z533,Z533⟩,Z1410,Z2343,Z3294⟩,⟨⟨(R u71 Z723 71),Z4092,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1561,Z2464,Z3512⟩,⟨Z974,Z1752,(R Z2697 u114 114),Z3775⟩⟩,⟨⟨⟨Z315,Z3942,Z315,Z315⟩,(R u90 Z1298 90),Z2060,(R Z3205 u122 122)⟩,⟨⟨(R Z577 u108 108),Z4019,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R Z1451 u25 25) u61 61),(R u106 Z2372 106),Z3314⟩,⟨⟨Z781,Z4111,Z781,Z781⟩,Z1581,(R (R Z2618 u49 49) u59 59),Z3593⟩,⟨Z1001,Z1794,(R Z2853 u117 117),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3882,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1116 7),(R Z1849 u108 108),Z2897⟩,⟨⟨(R (R Z447 u26 26) u42 42),(R Z3966 u114 114),(R (R Z447 u26 26) u42 42),(R (R Z447 u26 26) u42 42)⟩,Z1349,(R (R Z2221 u108 108) u123 123),(R Z3259 u123 123)⟩,⟨⟨(R Z630 u69 69),Z4044,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1511,Z2413,Z3375⟩,⟨⟨Z898,Z4144,Z898,Z898⟩,Z1622,Z2653,Z3654⟩⟩,⟨⟨⟨Z188,Z3909,Z188,Z188⟩,Z1176,(R u70 Z1951 70),Z3052⟩,⟨⟨Z503,Z3986,Z503,Z503⟩,Z1384,(R (R Z2299 u41 41) u61 61),Z3276⟩,⟨⟨(R u70 Z676 70),Z4077,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1536,Z2433,Z3439⟩,⟨⟨Z937,Z4166,Z937,Z937⟩,(R u65 Z1682 65),Z2679,Z3735⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3927,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1215,Z2022,(R Z3155 u117 117)⟩,⟨⟨Z549,Z4004,Z549,Z549⟩,(R u90 Z1414 90),Z2357,Z3298⟩,⟨⟨(R u71 Z730 71),Z4096,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1565,(R Z2483 u108 108),Z3525⟩,⟨Z979,Z1768,(R (R Z2800 u114 114) u117 117),Z3784⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3946,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u90 Z1306 90),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R Z3210 u122 122)⟩,⟨⟨Z583,Z4024,Z583,Z583⟩,(R Z1475 u85 85),Z2383,Z3318⟩,⟨⟨Z792,(R Z4125 u114 114),Z792,Z792⟩,Z1585,Z2624,Z3603⟩,⟨(R u53 (R u21 Z1013 21) 53),Z1799,Z2857,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1543332 ok1543332)
