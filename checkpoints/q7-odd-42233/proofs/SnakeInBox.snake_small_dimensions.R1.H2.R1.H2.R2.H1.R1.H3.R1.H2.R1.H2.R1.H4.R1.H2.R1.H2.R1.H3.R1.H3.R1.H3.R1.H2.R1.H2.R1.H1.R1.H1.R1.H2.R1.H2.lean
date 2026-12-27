import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1866941 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (lf 11879702699) (lf 14698569875) (lf 62129856929871)) (node (node (lf 1319057) (lf 819207) (lf 1319057) (lf 1319057)) (lf 105016045559963) (lf 121510733439131) (lf 70926889492541)) (node (node (lf 120409073885339) (lf 131952670539816) (lf 120409073885339) (lf 120409073885339)) (lf 581699) (lf 105784551419033653416149022) (lf 3178765)) (node (node (lf 55528088969251) (lf 119861129461846) (lf 55528088969251) (lf 55528088969251)) (lf 113263389532354) (lf 7449927751) (lf 3547567))) (node (node (node (lf 1122437) (lf 1089553) (lf 1122437) (lf 1122437)) (lf 132503030849709) (lf 1761367) (lf 140203773452495)) (node (node (lf 29138736029715) (lf 12080783412) (lf 29138736029715) (lf 29138736029715)) (lf 68723570810909) (lf 51133398294605) (lf 1720445434923434046)) (node (node (lf 14832345243) (lf 138550545711156) (lf 14832345243) (lf 14832345243)) (lf 117111478853827) (lf 140202699579551) (lf 3211543)) (node (node (lf 127004935774371) (lf 139652607492186) (lf 127004935774371) (lf 127004935774371)) (lf 15906513101) (lf 62129454227529) (lf 3375445))) (node (node (node (lf 368657) (lf 15033171973) (lf 368657) (lf 368657)) (lf 12148056213) (lf 53332287348821) (lf 111225898279995991999184944)) (node (node (lf 47832446984211) (lf 16107044881) (lf 47832446984211) (lf 47832446984211)) (lf 1564735) (lf 123709890977997) (lf 141304359002361)) (node (node (lf 10805829783) (lf 116560715481146) (lf 10805829783) (lf 10805829783)) (lf 127008023060679) (lf 106390194929469984315408416) (lf 3227943)) (node (node (lf 58827831877675) (lf 16644882534) (lf 58827831877675) (lf 58827831877675)) (lf 13893198023) (lf 1117024664621465768) (lf 3277149))) (node (node (node (lf 647199) (lf 10201653272) (lf 647199) (lf 647199)) (lf 16711606425) (lf 136903762043033) (lf 1728691)) (node (node (lf 18143619751945) (lf 10201415704) (lf 18143619751945) (lf 18143619751945)) (lf 140200551866543) (lf 9298154428528259072156) (lf 17249018081)) (node (node (lf 15100813471) (lf 126457259802696) (lf 15100813471) (lf 15100813471)) (lf 128107132035269) (lf 9445746396616225063072) (lf 3391797)) (node (lf 11879686315) (lf 101553901283135817486237712) (lf 68726792478765) (lf 3539301)))) (node (node (node (node (lf 9518817198302440767492) (lf 3441021) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745452199) (lf 1531274456747122756) (lf 69826572574767)) (node (node (lf 1812111379) (lf 1106026) (lf 1812111379) (lf 1812111379)) (lf 9224227824150620029098) (lf 120410684874907) (lf 1711436585126035516)) (node (node (lf 837756402579759250) (lf 100067638165556) (lf 837756402579759250) (lf 837756402579759250)) (lf 13624729795) (lf 123710025195679) (lf 3293453)) (node (node (lf 55528894308389) (lf 14362165334) (lf 55528894308389) (lf 55528894308389)) (lf 5167996997) (lf 131407277777063) (lf 3227975))) (node (node (node (lf 73735) (lf 11275378728) (lf 73735) (lf 73735)) (lf 12282405043) (lf 12617996333166656798742) (lf 1080995317645164718)) (node (node (lf 46731190542357) (lf 13422362641) (lf 46731190542357) (lf 46731190542357)) (lf 12685107357) (lf 68725718605853) (lf 140204578824415)) (node (node (lf 14832345237) (lf 116560447045686) (lf 14832345237) (lf 14832345237)) (lf 918844288368394372) (lf 9371954918371161129118) (lf 3424537)) (node (node (lf 6715398561535624495238) (lf 131956428636256) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8707854109071898132676) (lf 13282160193960349040712) (lf 3490133))) (node (node (node (lf 1679505) (lf 15435874309) (lf 1679505) (lf 1679505)) (lf 170428463505446) (lf 53332287348761) (lf 111225898279994892218925104)) (node (node (lf 84023517546408279781031942) (lf 17046839422) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 69823216705567) (lf 139103053766869) (lf 141304358969569)) (node (node (lf 12819095707) (lf 12483067962) (lf 12819095707) (lf 12819095707)) (lf 7896134315035445444742) (lf 123710025179345) (lf 3424553)) (node (node (lf 102816082665643) (lf 2031722) (lf 102816082665643) (lf 102816082665643)) (lf 16040714439) (lf 7315742795) (lf 3342687))) (node (node (node (lf 1695889) (lf 12080701492) (lf 1695889) (lf 1695889)) (lf 16711590057) (lf 136903762026649) (lf 17249018073)) (node (node (lf 10330573011789929414664) (lf 139648178307096) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 17248542909) (lf 69825498701915) (lf 3187075)) (node (node (lf 2617548835) (lf 138551887888456) (lf 2617548835) (lf 2617548835)) (lf 8560262138234951729288) (lf 827427) (lf 3522869)) (node (lf 15906250925) (lf 132506252353737) (lf 68727060930605) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 1531274456545656852) (lf 69826438291535)) (node (node (lf 10403094675) (lf 2031751) (lf 10403094675) (lf 10403094675)) (lf 9224227823600260169882) (lf 9224371956933029609626) (lf 1153060609606910140)) (node (node (lf 6241361947) (lf 117659824472116) (lf 6241361947) (lf 6241361947)) (lf 46734143692867) (lf 140202833862863) (lf 3244303)) (node (node (lf 810742502000967812) (lf 139652339056726) (lf 810742502000967812) (lf 810742502000967812)) (lf 7315529805) (lf 127558852591782) (lf 3424585))) (node (node (node (lf 1122439) (lf 12214902838) (lf 1122439) (lf 1122439)) (lf 12550824083) (lf 122609976631495) (lf 1974385)) (node (node (lf 117110136283283) (lf 14362484822) (lf 117110136283283) (lf 117110136283283)) (lf 139100906021045) (lf 68725987057741) (lf 1153061709118554302)) (node (node (lf 4228128799) (lf 12214632502) (lf 4228128799) (lf 4228128799)) (lf 1630279) (lf 53332690051153) (lf 3162395)) (node (node (lf 10920688686960707141640) (lf 15435874404) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7449747535) (lf 136904835915977) (lf 3424599))) (node (node (node (lf 918828892453732484) (lf 16107044869) (lf 918828892453732484) (lf 918828892453732484)) (lf 12282290327) (lf 48933972287513) (lf 9445818464107210014928)) (node (node (lf 118209782145171) (lf 102264782405656) (lf 118209782145171) (lf 118209782145171)) (lf 12819325103) (lf 123709890928845) (lf 17249067233)) (node (node (lf 14966841503) (lf 16644522042) (lf 14966841503) (lf 14966841503)) (lf 57729259987013) (lf 123709890961617) (lf 3244331)) (node (node (lf 102266259734699) (lf 138554572243056) (lf 102266259734699) (lf 102266259734699)) (lf 53331750412361) (lf 13355938164705535279146) (lf 3490145))) (node (node (node (lf 1433759) (lf 13422878792) (lf 1433759) (lf 1433759)) (lf 2039961) (lf 8265118743802991411352) (lf 16980599003)) (node (node (lf 14563877015) (lf 109962437656616) (lf 14563877015) (lf 14563877015)) (lf 12819243169) (lf 53332690001951) (lf 3326211)) (node (node (lf 352291) (lf 123159530176596) (lf 352291) (lf 352291)) (lf 58829979623499) (lf 876611) (lf 3506487)) (node (lf 8707709976289488486564) (lf 8855446076609906933904) (lf 139104396091597) (lf 3375473)))) (node (node (node (node (lf 73733) (lf 3473791) (lf 73733) (lf 73733)) (lf 62125695672361) (lf 990910679573217428) (lf 132507192058063)) (node (node (lf 14161207443) (lf 10200743953) (lf 14161207443) (lf 14161207443)) (lf 68723570860085) (lf 53332555817045) (lf 2089087)) (node (node (lf 6241624093) (lf 126455917625396) (lf 6241624093) (lf 6241624093)) (lf 55531042054213) (lf 122610245099679) (lf 3391763)) (node (node (lf 30239724216359) (lf 14630600794) (lf 30239724216359) (lf 30239724216359)) (lf 14832738507) (lf 57731273498697) (lf 3342667))) (node (node (node (lf 40134926082057) (lf 14228168788) (lf 40134926082057) (lf 40134926082057)) (lf 169328817643556) (lf 972895731106496662) (lf 62129856716849)) (node (node (lf 1237015) (lf 819217) (lf 1237015) (lf 1237015)) (lf 16980091053) (lf 105180088500219139439820828) (lf 70927023841393)) (node (node (lf 4228112407) (lf 16644489270) (lf 4228112407) (lf 4228112407)) (lf 98531217785703672605851654) (lf 106390194929471084095537232) (lf 3211553)) (node (node (lf 10920940892388331913224) (lf 16912449636) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 100949364644900102929465414) (lf 136905372803241) (lf 3359067))) (node (node (node (lf 253959) (lf 16912449541) (lf 253959) (lf 253959)) (lf 16711606453) (lf 136903762043093) (lf 9445818464106941382832)) (node (node (lf 7896026202252887867526) (lf 119856968712216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 17114325175) (lf 139103322218653) (lf 17249050865)) (node (node (lf 53328528777241) (lf 117661166649416) (lf 53328528777241) (lf 53328528777241)) (lf 99135754527527676485877768) (lf 8302034753247350751392) (lf 3178801)) (node (node (lf 4094042157) (lf 139654889193596) (lf 4094042157) (lf 4094042157)) (lf 62127843418185) (lf 62129722712141) (lf 3391845))) (node (node (node (lf 139273) (lf 14362402902) (lf 139273) (lf 139273)) (lf 1414164371881812010) (lf 1558297154291458074) (lf 16846119099)) (node (node (lf 50031738724379) (lf 123156577386536) (lf 50031738724379) (lf 50031738724379)) (lf 1450145) (lf 69825364451407) (lf 3482023)) (node (node (lf 12013854883) (lf 131955623329876) (lf 12013854883) (lf 12013854883)) (lf 12175328513094859710530) (lf 59930162274341) (lf 3440955)) (node (lf 4228243499) (lf 14698602707) (lf 131957301805228) (lf 3482023))))) (node (node (node (node (node (lf 286727) (lf 3375485) (lf 286727) (lf 286727)) (lf 11879702695) (lf 8043744303020015894674) (lf 62129856929839)) (node (node (lf 1450129) (lf 1106020) (lf 1450129) (lf 1450129)) (lf 103916399648923) (lf 122610245066907) (lf 1711438235534458972)) (node (node (lf 120407194820755) (lf 16644374568) (lf 120407194820755) (lf 120407194820755)) (lf 614467) (lf 123710025195735) (lf 3195149)) (node (node (lf 55528894275619) (lf 123159664394326) (lf 55528894275619) (lf 55528894275619)) (lf 119860459299010) (lf 7449927719) (lf 3178821))) (node (node (node (lf 1220741) (lf 10200743941) (lf 1220741) (lf 1220741)) (lf 16174686383) (lf 1540282755513507910) (lf 140203773452463)) (node (node (lf 46730922074131) (lf 12214255633) (lf 46730922074131) (lf 46730922074131)) (lf 11658617006051033448476) (lf 68725718605909) (lf 1720445434923302974)) (node (node (lf 12684894365) (lf 139650057355316) (lf 12684894365) (lf 12684894365)) (lf 117111747289283) (lf 9371954918371161194702) (lf 3277079)) (node (node (lf 127005338443943) (lf 15033204832) (lf 127005338443943) (lf 127005338443943)) (lf 14832738501) (lf 62129454227497) (lf 3391829))) (node (node (node (lf 630801) (lf 15033475168) (lf 630801) (lf 630801)) (lf 846776247694688404) (lf 48934106603593) (lf 111225344864161882050265136)) (node (node (lf 47832447049751) (lf 2031633) (lf 47832447049751) (lf 47832447049751)) (lf 34638576148527) (lf 139103322218715) (lf 141304359002353)) (node (node (lf 12819112095) (lf 117660227125306) (lf 12819112095) (lf 12819112095)) (lf 127007486173379) (lf 123710025212121) (lf 3309863)) (node (node (lf 58827831861283) (lf 138553901154406) (lf 58827831861283) (lf 58827831861283)) (lf 14966972619) (lf 1080992019110232232) (lf 3342685))) (node (node (node (lf 647215) (lf 11274616839) (lf 647215) (lf 647215)) (lf 1482921) (lf 123709622493385) (lf 16778936498)) (node (node (lf 48929945329673) (lf 131951596797976) (lf 48929945329673) (lf 48929945329673)) (lf 140200551866527) (lf 9298167940976408625308) (lf 17248952545)) (node (node (lf 15100813469) (lf 13422641224) (lf 15100813469) (lf 15100813469)) (lf 128107668906181) (lf 843877) (lf 3424565)) (node (lf 11611234469) (lf 123709085573325) (lf 68727060930661) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (lf 12819226795) (lf 12544200349672429617172) (lf 69826438324327)) (node (node (lf 1812127763) (lf 16107044871) (lf 1812127763) (lf 1812127763)) (lf 9224227824150620029082) (lf 9224371956933029675210) (lf 139105067180253)) (node (node (lf 981871590655615122) (lf 102266661453876) (lf 981871590655615122) (lf 981871590655615122)) (lf 14161600707) (lf 123710025162959) (lf 3326221)) (node (node (lf 88255274378863047984037892) (lf 131955757547606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7315497035) (lf 130857454854342) (lf 3342663))) (node (node (node (lf 188423) (lf 12080021509) (lf 188423) (lf 188423)) (lf 12550840499) (lf 119311441748167) (lf 1144046262788145326)) (node (node (lf 46732801155093) (lf 13422960712) (lf 46732801155093) (lf 46732801155093)) (lf 16980091067) (lf 53332555767885) (lf 140204578693311)) (node (node (lf 14832607389) (lf 117659958689846) (lf 14832607389) (lf 14832607389)) (lf 954873085387358340) (lf 9371954918370892693662) (lf 3473689)) (node (node (lf 1384489) (lf 16644833376) (lf 1384489) (lf 1384489)) (lf 5436465227) (lf 136905372803303) (lf 3539285))) (node (node (node (lf 1417373) (lf 15436128358) (lf 1417373) (lf 1417373)) (lf 170428463505430) (lf 48934106505241) (lf 132507192107185)) (node (node (lf 118207768879251) (lf 92369177608216) (lf 118207768879251) (lf 118207768879251)) (lf 69823216672815) (lf 121510733455517) (lf 17249067257)) (node (node (lf 14966579355) (lf 126456320278586) (lf 14966579355) (lf 14966579355)) (lf 8486430125394151096454) (lf 123710025179297) (lf 3457321)) (node (node (lf 102815948431523) (lf 16912449642) (lf 102815948431523) (lf 102815948431523)) (lf 16040845519) (lf 7315742763) (lf 3375457))) (node (node (node (lf 1302663) (lf 12214255623) (lf 1302663) (lf 1302663)) (lf 16711590041) (lf 136904298930377) (lf 16712016089)) (node (node (lf 10330573015638421454856) (lf 98967321215016) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1564849) (lf 53332690034719) (lf 3195139)) (node (node (lf 2885984291) (lf 139651399532616) (lf 2885984291) (lf 2885984291)) (lf 8560262142083443769480) (lf 876647) (lf 3359031)) (node (lf 12684992677) (lf 8265082710607389065360) (lf 68726792429645) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 121510599237829) (lf 69826438291503)) (node (node (lf 12013707411) (lf 16912449543) (lf 12013707411) (lf 12013707411)) (lf 1548349) (lf 9224362949183415074970) (lf 1153060609606779068)) (node (node (lf 4093911069) (lf 119858847760436) (lf 4093911069) (lf 4093911069)) (lf 46734412128323) (lf 140202833862815) (lf 3260687)) (node (node (lf 810742502202318980) (lf 123159932829786) (lf 810742502202318980) (lf 810742502202318980)) (lf 6241755205) (lf 1071984270166769830) (lf 3457353))) (node (node (node (lf 1237127) (lf 13422362629) (lf 1237127) (lf 1237127)) (lf 6863008549520194945170) (lf 122609976533143) (lf 62129856946281)) (node (node (lf 117110136316053) (lf 14630469649) (lf 117110136316053) (lf 117110136316053)) (lf 139100906021037) (lf 68725987057693) (lf 1153061709118423230)) (node (node (lf 2080595991) (lf 126456051843126) (lf 2080595991) (lf 2080595991)) (lf 47833655337027) (lf 53332690051105) (lf 3195163)) (node (node (lf 10920940892388331929636) (lf 868452) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 7449731147) (lf 136904835915945) (lf 3473751))) (node (node (node (lf 253969) (lf 16107217008) (lf 253969) (lf 253969)) (lf 105015642841239) (lf 53332287234073) (lf 9445818464107210014896)) (node (node (lf 118209782210711) (lf 109961363914776) (lf 118209782210711) (lf 118209782210711)) (lf 12819325087) (lf 139103322218709) (lf 141304224751857)) (node (node (lf 8191210140627843104918) (lf 138550948364346) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 99135754527527676485877828) (lf 141302345474265) (lf 3260715)) (node (node (lf 3020251173) (lf 139654083887216) (lf 3020251173) (lf 3020251173)) (lf 62127843434569) (lf 1941613) (lf 3514795))) (node (node (node (lf 1695903) (lf 14227767303) (lf 1695903) (lf 1695903)) (lf 1116992775226982552) (lf 1794139) (lf 16980598971)) (node (node (lf 14563877013) (lf 116559507521576) (lf 14563877013) (lf 14563877013)) (lf 17248542881) (lf 69825498701903) (lf 3350935)) (node (node (lf 11208532131) (lf 14227898452) (lf 11208532131) (lf 11208532131)) (lf 50033081278531) (lf 876579) (lf 3522871)) (node (lf 3288719399) (lf 14430150867) (lf 139104396091565) (lf 3408241)))) (node (node (node (node (lf 172037) (lf 3506559) (lf 172037) (lf 172037)) (lf 11215841098488869093392) (lf 972894631594852500) (lf 132507192058031)) (node (node (lf 12013756563) (lf 10201735192) (lf 12013756563) (lf 12013756563)) (lf 68723570860077) (lf 53332555817037) (lf 70927023595583)) (node (node (lf 10805813403) (lf 12080463924) (lf 10805813403) (lf 10805813403)) (lf 55531042086981) (lf 140202699612367) (lf 3490067)) (node (node (lf 56628540153895) (lf 131956025983066) (lf 56628540153895) (lf 56628540153895)) (lf 15906480331) (lf 57731273498665) (lf 3457359))) (node (node (node (lf 6198790635083801870468) (lf 14362001413) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 169328817643540) (lf 999917878962077846) (lf 62129722695761)) (node (node (lf 30238247673875) (lf 1187940) (lf 30238247673875) (lf 30238247673875)) (lf 16980091037) (lf 105181121531399715726917660) (lf 70927023841377)) (node (node (lf 6375596055) (lf 138550679928886) (lf 6375596055) (lf 6375596055)) (lf 98531217821735768159698950) (lf 106390194929471084095537184) (lf 3277089)) (node (node (lf 11342766217) (lf 17046683748) (lf 11342766217) (lf 11342766217)) (lf 14027448519) (lf 132506789159081) (lf 3391835))) (node (node (node (lf 385031) (lf 16912523388) (lf 385031) (lf 385031)) (lf 1499305) (lf 119311441764505) (lf 9445818463007429755056)) (node (node (lf 1253401) (lf 123155503644696) (lf 1253401) (lf 1253401)) (lf 17114325167) (lf 139103053717709) (lf 17249050849)) (node (node (lf 10625473221738958618640) (lf 119860189937736) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 99135754527527676485861384) (lf 9445746397716005191840) (lf 3244337)) (node (lf 7315267629) (lf 62128917192781) (lf 62129722712109) (lf 3424613))) (node (node (node (lf 270353) (lf 14630469639) (lf 270353) (lf 270353)) (lf 1414164371881811994) (lf 122610379350227) (lf 1144052860663316666)) (node (node (lf 50031738740763) (lf 11275108392) (lf 50031738740763) (lf 50031738740763)) (lf 1153025970829394080) (lf 69825364451359) (lf 3514795)) (node (node (lf 801734203301724323) (lf 16644735060) (lf 801734203301724323) (lf 801734203301724323)) (lf 120410416455883) (lf 13134568226422339960868) (lf 3522875)) (node (lf 7449468971) (lf 14430134467) (lf 138554371571884) (lf 3252619))))) (node (node (node (node (node (lf 286739) (lf 3391869) (lf 286739) (lf 286739)) (lf 12819243183) (lf 1744981) (lf 69826572574823)) (node (node (lf 1712273) (lf 15436144742) (lf 1712273) (lf 1712273)) (lf 105015911276699) (lf 122610245001371) (lf 1711438235534458940)) (node (node (lf 120409073901723) (lf 138549740404776) (lf 120409073901723) (lf 120409073901723)) (lf 13356277955) (lf 123710025195727) (lf 3244301)) (node (node (lf 29140078370853) (lf 14362116182) (lf 29140078370853) (lf 29140078370853)) (lf 1679437) (lf 13208364209916567142438) (lf 3227973))) (node (node (node (lf 1351813) (lf 10201636888) (lf 1351813) (lf 1351813)) (lf 16174686381) (lf 1540282755513507862) (lf 1144046262788341966)) (node (node (lf 46732801122323) (lf 12215001142) (lf 46732801122323) (lf 46732801122323)) (lf 12685107381) (lf 51133398294557) (lf 14093889002892771967038)) (node (node (lf 14832378013) (lf 102266795671606) (lf 14832378013) (lf 14832378013)) (lf 117111747322053) (lf 8265145767599913156766) (lf 3375385)) (node (node (lf 127005338427555) (lf 126458870415456) (lf 127005338427555) (lf 127005338427555)) (lf 15906480325) (lf 57731139051561) (lf 3424597))) (node (node (node (lf 368669) (lf 819205) (lf 368669) (lf 368669)) (lf 1499191) (lf 48934106603545) (lf 111225898279995991998988336)) (node (node (lf 84022336846697872777953286) (lf 16912449553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 69823216705591) (lf 123709890977949) (lf 17249067261)) (node (node (lf 14966595743) (lf 119859250413626) (lf 14966595743) (lf 14966595743)) (lf 127008023044291) (lf 141302345490653) (lf 3375401)) (node (node (lf 10994736874783114616866) (lf 139653412798566) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 16040714443) (lf 1117024664621220008) (lf 3277151))) (node (node (node (lf 9961593105864873607174) (lf 11275395112) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1482905) (lf 136904298930389) (lf 141303956185305)) (node (node (lf 10330320810210796666888) (lf 16644243480) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9371806279240076607646) (lf 1826911) (lf 9482770506747171700960)) (node (node (lf 15100813465) (lf 131954818023496) (lf 15100813465) (lf 15100813465)) (lf 8560262142083443769540) (lf 876645) (lf 3473717)) (node (lf 12684992683) (lf 132506252353743) (lf 62129722662957) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (lf 16040452267) (lf 1531274456747122708) (lf 69826438324303)) (node (node (lf 1234000593027235859) (lf 16107233392) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 9224227824150619963546) (lf 8191345281055680184474) (lf 139104127525053)) (node (node (lf 1946378261) (lf 109963242962996) (lf 1946378261) (lf 1946378261)) (lf 945866985711370435) (lf 140202833862871) (lf 3162383)) (node (node (lf 774711505958748292) (lf 16644751446) (lf 774711505958748292) (lf 774711505958748292)) (lf 5436448837) (lf 130857454854310) (lf 3375433))) (node (node (node (lf 319495) (lf 12080685108) (lf 319495) (lf 319495)) (lf 12550856883) (lf 122610110881991) (lf 9372026984762097385646)) (node (node (lf 46732801187861) (lf 14227767313) (lf 46732801187861) (lf 46732801187861)) (lf 103916399665325) (lf 68725987057749) (lf 140203773386943)) (node (node (lf 1302559) (lf 119858981978166) (lf 1302559) (lf 1302559)) (lf 954875284410613892) (lf 1843297) (lf 3490073)) (node (node (lf 26940786663461) (lf 138553498501216) (lf 26940786663461) (lf 26940786663461)) (lf 5436465223) (lf 132506789404873) (lf 3359063))) (node (node (node (lf 1679517) (lf 868357) (lf 1679517) (lf 1679517)) (lf 170427993604118) (lf 53332287332425) (lf 141303419363561)) (node (node (lf 118208171548823) (lf 98966247473176) (lf 118208171548823) (lf 118208171548823)) (lf 69823216672799) (lf 139103053766861) (lf 141304358904033)) (node (node (lf 12819095703) (lf 12483117114) (lf 12819095703) (lf 12819095703)) (lf 1646665) (lf 141302345490641) (lf 3162411)) (node (node (lf 102816082649251) (lf 17046683754) (lf 102816082649251) (lf 102816082649251)) (lf 8781650092566125297862) (lf 7449960523) (lf 3408225))) (node (node (node (lf 1433735) (lf 12214919222) (lf 1433735) (lf 1433735)) (lf 1384601) (lf 136904298930329) (lf 140754200363224)) (node (node (lf 10330573015638421438472) (lf 100066832859176) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1564833) (lf 53332690001999) (lf 3219847)) (node (node (lf 2886000675) (lf 117661971955796) (lf 2886000675) (lf 2886000675)) (lf 8560262142083443753096) (lf 843843) (lf 3408183)) (node (lf 15906218149) (lf 8855378520966094717072) (lf 68726792429613) (lf 3309935)))) (node (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 121510330671253) (lf 110620845065368920025317422)) (node (node (lf 10403111059) (lf 16912539772) (lf 10403111059) (lf 10403111059)) (lf 33539064504365) (lf 9224371956382669815962) (lf 1139548160517701820)) (node (node (lf 6241394717) (lf 123157382692916) (lf 6241394717) (lf 6241394717)) (lf 55531042021443) (lf 122610245099727) (lf 3293455)) (node (node (lf 1368103) (lf 14630551642) (lf 1368103) (lf 1368103)) (lf 7315628109) (lf 130857387475110) (lf 3195211))) (node (node (node (lf 1368199) (lf 13422862408) (lf 1368199) (lf 1368199)) (lf 1482805) (lf 999917878962176198) (lf 70926084202605)) (node (node (lf 6641530511650192507012) (lf 15033171985) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 139100906021021) (lf 68725718556749) (lf 1153061708313116862)) (node (node (lf 4228112411) (lf 12214681654) (lf 4228112411) (lf 4228112411)) (lf 47834058006599) (lf 53332555800609) (lf 3277083)) (node (node (lf 10920940888539839889416) (lf 16107044964) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 7449731143) (lf 128108608430249) (lf 3490135))) (node (node (node (lf 385041) (lf 2031621) (lf 385041) (lf 385041)) (lf 855784546461073558) (lf 123709622509781) (lf 8892402629997261095088)) (node (node (lf 6715326495144419672198) (lf 116558433779736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 17114325179) (lf 123709890928797) (lf 141304224751841)) (node (node (lf 1318945) (lf 139650460008506) (lf 1318945) (lf 1318945)) (lf 99135164195684672269221896) (lf 123709890961569) (lf 3309867)) (node (node (lf 7315234859) (lf 16913465468) (lf 7315234859) (lf 7315234859)) (lf 62128917192783) (lf 62129722712165) (lf 3195235))) (node (node (node (lf 1695919) (lf 14228185172) (lf 1695919) (lf 1695919)) (lf 1531963) (lf 52233044189211) (lf 17114816731)) (node (node (lf 7969714099905612644488) (lf 117659019165736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1548465) (lf 69825498701855) (lf 3416479)) (node (node (lf 11476967587) (lf 126458065109076) (lf 11476967587) (lf 11476967587)) (lf 58829979639883) (lf 13060772241828668260386) (lf 3359035)) (node (lf 7449485359) (lf 14698586323) (lf 138554573168844) (lf 3441009)))) (node (node (node (node (lf 303109) (lf 3539327) (lf 303109) (lf 303109)) (lf 11216124826914795126800) (lf 990909030104334484) (lf 140203907735759)) (node (node (lf 14161240211) (lf 11274616849) (lf 14161240211) (lf 14161240211)) (lf 68723570860061) (lf 68725987057755) (lf 69826438225983)) (node (node (lf 10537361557) (lf 131953475846196) (lf 10537361557) (lf 10537361557)) (lf 97926681079912863791333380) (lf 140202699612319) (lf 3227925)) (node (node (lf 88859811084653856798556166) (lf 16644784218) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14027432133) (lf 62129454243881) (lf 3178833))) (node (node (node (lf 7379382255801213173892) (lf 14362386518) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 169328347742228) (lf 999917328870719638) (lf 62129722499121)) (node (node (lf 47830433718291) (lf 868369) (lf 47830433718291) (lf 47830433718291)) (lf 139100905971885) (lf 105181121517887267174711324) (lf 70927023743073)) (node (node (lf 6375858207) (lf 139650191573046) (lf 6375858207) (lf 6375858207)) (lf 127007083520195) (lf 106390194929471084095471648) (lf 3178789)) (node (node (lf 15637749927) (lf 15435907174) (lf 15637749927) (lf 15637749927)) (lf 14966989007) (lf 136904835670185) (lf 3440987))) (node (node (node (lf 647175) (lf 17046683653) (lf 647175) (lf 647175)) (lf 1499289) (lf 136904298930391) (lf 2056403)) (node (node (lf 18143619768341) (lf 10201366552) (lf 18143619768341) (lf 18143619768341)) (lf 17114325151) (lf 139103053717661) (lf 141303956250849)) (node (node (lf 10625756950164884652048) (lf 123158724870216) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 128106595147973) (lf 9445746397716005126304) (lf 3309873)) (node (lf 7315365933) (lf 62128917192777) (lf 68726792478821) (lf 3457381))) (node (node (node (lf 401425) (lf 15033171975) (lf 401425) (lf 401425)) (lf 1414163272302936090) (lf 138003676373211) (lf 2072701)) (node (node (lf 50031738707987) (lf 126455112319016) (lf 50031738707987) (lf 50031738707987)) (lf 4765294659) (lf 69825364418639) (lf 3547567)) (node (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (lf 120410282221763) (lf 1892455) (lf 3277117)) (node (lf 7449468967) (lf 14430134419) (lf 1957999) (lf 3449251))))) (node (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (lf 16040468655) (lf 48933972254741) (lf 69826572574799)) (node (node (lf 1204243) (lf 868359) (lf 1204243) (lf 1204243)) (lf 105015911211163) (lf 138003676356763) (lf 1711438235534327868)) (node (node (lf 120409073868947) (lf 139649252048936) (lf 120409073868947) (lf 120409073868947)) (lf 13624713411) (lf 140202833862875) (lf 3260685)) (node (node (lf 55528357437477) (lf 126458199326806) (lf 55528357437477) (lf 55528357437477)) (lf 5436448843) (lf 131407277777095) (lf 3162439))) (node (node (node (lf 1613957) (lf 11274616837) (lf 1613957) (lf 1613957)) (lf 16174686377) (lf 1540279456911376406) (lf 1144046262788341934)) (node (node (lf 29139004497941) (lf 12483436602) (lf 29139004497941) (lf 29139004497941)) (lf 12685107373) (lf 68725718605901) (lf 1720444884026638398)) (node (node (lf 12684861589) (lf 109963377180726) (lf 12684861589) (lf 12684861589)) (lf 7822338331541218279556) (lf 9371954918371161194654) (lf 3408153)) (node (node (lf 127005875298467) (lf 15033253984) (lf 127005875298467) (lf 127005875298467)) (lf 15906611405) (lf 62129453998121) (lf 3473749))) (node (node (node (lf 9887797121271134814212) (lf 1089636) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 34638307581975) (lf 53332287348809) (lf 111225898279995991730552880)) (node (node (lf 84023517438318590189256710) (lf 17046683665) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 69823216705583) (lf 121510733455565) (lf 141304358969585)) (node (node (lf 10671579287) (lf 123157785346106) (lf 10671579287) (lf 10671579287)) (lf 127008023109831) (lf 123710025212065) (lf 3408169)) (node (node (lf 96218878664867) (lf 16107044970) (lf 96218878664867) (lf 96218878664867)) (lf 14966972615) (lf 61030211084331) (lf 3318163))) (node (node (node (lf 1302673) (lf 12080021511) (lf 1302673) (lf 1302673)) (lf 2039989) (lf 136903762026697) (lf 17249018089)) (node (node (lf 10330573015638421454868) (lf 138548666662936) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1564861) (lf 53332690034775) (lf 3162371)) (node (node (lf 8264866511433774596240) (lf 16644636744) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 8560226109437932765320) (lf 827459) (lf 3506485)) (node (lf 15906218155) (lf 132505178579145) (lf 68727060930637) (lf 3457387)))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 1531272257522401300) (lf 69826438324271)) (node (node (lf 10134659219) (lf 2031623) (lf 10134659219) (lf 10134659219)) (lf 9224218816401005428890) (lf 9224371956933029675162) (lf 1153060609606910172)) (node (node (lf 4093878299) (lf 116560312827956) (lf 4093878299) (lf 4093878299)) (lf 1613893) (lf 123710025162911) (lf 3211535)) (node (node (lf 810740302977712260) (lf 138552827412566) (lf 810740302977712260) (lf 810740302977712260)) (lf 6241787981) (lf 1071984270166769830) (lf 3408201))) (node (node (node (lf 581639) (lf 12214255621) (lf 581639) (lf 581639)) (lf 12550824099) (lf 119311441649815) (lf 1144045712428351662)) (node (node (lf 83418980732527781374738436) (lf 14362001425) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103916399665309) (lf 53332555767837) (lf 1153061709118554334)) (node (node (lf 2214846491) (lf 123157516910646) (lf 2214846491) (lf 2214846491)) (lf 954875284611965060) (lf 53332690051161) (lf 3522841)) (node (node (lf 57727112241189) (lf 139653010145376) (lf 57727112241189) (lf 57727112241189)) (lf 6376005711) (lf 132506789404841) (lf 3408215))) (node (node (node (lf 1679533) (lf 1089642) (lf 1679533) (lf 1679533)) (lf 1396149973036613654) (lf 53332287332377) (lf 132507057660081)) (node (node (lf 118209782161559) (lf 100065759117336) (lf 118209782161559) (lf 118209782161559)) (lf 12819325111) (lf 139103053766813) (lf 17249067249)) (node (node (lf 14966579351) (lf 131953878499386) (lf 14966579351) (lf 14966579351)) (lf 44535120453701) (lf 123710025113761) (lf 3195179)) (node (node (lf 95669055742114) (lf 16644964464) (lf 95669055742114) (lf 95669055742114)) (lf 1712209) (lf 7449960491) (lf 3440993))) (node (node (node (lf 1695879) (lf 13422362631) (lf 1695879) (lf 1695879)) (lf 2039977) (lf 136903761928345) (lf 17114833147)) (node (node (lf 10268893333) (lf 102265856147496) (lf 10268893333) (lf 10268893333)) (lf 2105535) (lf 69825498701911) (lf 3227907)) (node (node (lf 319523) (lf 119860995244116) (lf 319523) (lf 319523)) (lf 50032947060803) (lf 843811) (lf 3424567)) (node (lf 15906349229) (lf 8855446076609906966672) (lf 110016382146554406048989228) (lf 3342703)))) (node (node (node (node (lf 873787397950718084) (lf 3441023) (lf 873787397950718084) (lf 873787397950718084)) (lf 62125695688745) (lf 990910679573217476) (lf 140203907735783)) (node (node (lf 12013723795) (lf 17046683655) (lf 12013723795) (lf 12013723795)) (lf 33539064504349) (lf 1810525) (lf 1153060608667254972)) (node (node (lf 6241361941) (lf 12080414772) (lf 6241361941) (lf 6241361941)) (lf 46734412161093) (lf 140202699612375) (lf 3326223)) (node (node (lf 30239321546787) (lf 126458467762266) (lf 30239321546787) (lf 30239321546787)) (lf 13758980293) (lf 1908841) (lf 3244363))) (node (node (node (lf 1630343) (lf 14227767301) (lf 1630343) (lf 1630343)) (lf 1387141674136010772) (lf 999917878962176150) (lf 62129856946225)) (node (node (lf 7822122132367603810436) (lf 15033573472) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16980091061) (lf 68725718556701) (lf 2105473)) (node (node (lf 6375596059) (lf 131953610063926) (lf 6375596059) (lf 6375596059)) (lf 56630687899719) (lf 53332555735073) (lf 3178785)) (node (node (lf 10920940892388331929608) (lf 2031716) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 7449862223) (lf 136905372803273) (lf 3539287))) (node (node (node (lf 647185) (lf 2031749) (lf 647185) (lf 647185)) (lf 1499317) (lf 119311441764553) (lf 9445818464107209818288)) (node (node (lf 7895918115861830975622) (lf 117657945423896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819292319) (lf 139103322218701) (lf 17249050873)) (node (node (lf 53328528793625) (lf 116561655005256) (lf 53328528793625) (lf 53328528793625)) (lf 99135754527523827993837576) (lf 9445746397716005191888) (lf 3522861)) (node (node (lf 3288703013) (lf 17047683198) (lf 3288703013) (lf 3288703013)) (lf 53331750395977) (lf 68727060930667) (lf 3375461))) (node (node (node (lf 927837191354318982) (lf 14362001415) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638710399003) (lf 1558297154291458122) (lf 17114816699)) (node (node (lf 1269787) (lf 119858042454056) (lf 1269787) (lf 1269787)) (lf 1548449) (lf 69825364451415) (lf 3449251)) (node (node (lf 11476983971) (lf 14227947604) (lf 11476983971) (lf 11476983971)) (lf 58829979607107) (lf 7315693605) (lf 3391803)) (node (lf 3154468903) (lf 14295916739) (lf 138554573168812) (lf 3457393)))) (node (node (node (node (lf 565253) (lf 1089543) (lf 565253) (lf 565253)) (lf 11879702701) (lf 990910679573102740) (lf 140203907735727)) (node (node (lf 1220629) (lf 12080021521) (lf 1220629) (lf 1220629)) (lf 68723570810925) (lf 53332555816989) (lf 1720445434923434078)) (node (node (lf 12684861595) (lf 16644472884) (lf 12684861595) (lf 12684861595)) (lf 97926681115943859833552900) (lf 140202699579599) (lf 3277077)) (node (node (lf 88859811120685952352403462) (lf 138553095848026) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14832771277) (lf 57731273269289) (lf 3211601))) (node (node (node (lf 237585) (lf 14630469637) (lf 237585) (lf 237585)) (lf 1387141674136010772) (lf 1777753) (lf 111225898279995991999184976)) (node (node (lf 47832447000599) (lf 1187946) (lf 47832447000599) (lf 47832447000599)) (lf 139100905971869) (lf 123709890978005) (lf 70926889525345)) (node (node (lf 10805829787) (lf 109963645616186) (lf 10805829787) (lf 10805829787)) (lf 127007486189767) (lf 106390194929471083827036192) (lf 3227941)) (node (node (lf 8560081976655523119240) (lf 131956831289446) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 16040730831) (lf 1117024664621465800) (lf 3195229))) (node (node (node (lf 385055) (lf 10200743943) (lf 385055) (lf 385055)) (lf 2039991) (lf 136903762043081) (lf 2056371)) (node (node (lf 13745439023113) (lf 126454038577176) (lf 13745439023113) (lf 13745439023113)) (lf 140200551866551) (lf 8265136760400524181660) (lf 17249018097)) (node (node (lf 10805829785) (lf 13422592072) (lf 10805829785) (lf 10805829785)) (lf 119311039013063) (lf 9445746397715736690848) (lf 3375413)) (node (lf 90673421238059478307651620) (lf 101553310987325458780586000) (lf 68726792478797) (lf 3506533))) (node (node (node (lf 663569) (lf 15033491552) (lf 663569) (lf 663569)) (lf 1414164371814563866) (lf 122610379350171) (lf 70926889492573)) (node (node (lf 10404368998033204142098) (lf 11275157544) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 565315) (lf 69825364418591) (lf 3383707)) (node (node (lf 29139809902627) (lf 139652204838996) (lf 29139809902627) (lf 29139809902627)) (lf 120410416439491) (lf 7449944167) (lf 3350935)) (node (lf 7449600047) (lf 14698569923) (lf 69826572574827) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p1866941 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc3d68424956b2ad411d4ab98632102255bc6bf0d052ad63a2875e956717fc34f4ab188020422557c25f1149069e0d38594955b19c4261869295570e0424a4aa989de1a7a553c6770d61277e4ef87da954b0f7431f48a785820b1417d82ab114d1dae2ee86848e4b1dac40987248dd7200437549f393e60192551c0a704752a86055840e953f139424747018e02011a374c0ab08191b9e37486e6917f02ac11d47ed917e159445d437780ca185438a87c70fd9070e0e081c308f211dc07c80fd06ee0dc44f84a9d81562a6e0c4823c95330c1c1cb832c952f0fd42474a958aca2722522c09701a90aee15d8a449527186c0d2858c9523058c26c855a90930d1c4244a8f874e014426c85fa864f0e8c19340d387f60d14546858b087a186c30c80d300ed2a3600a83450b16164430d81a89517268c22e8984950f2a1c4ae845d12b12a1e22f846b130529fe1d1832c9483290453f88f10b46257a53fc5a70b4223ea538c61b0cb1290652089b4915729c453688ab0b4a22ea538c8350b4a211a536ca690be617c44fa805114d70aec3494a698d1e1a4415c89f494c300e40764a43932211644bf4a4192ca169448045998b3225842d288fc8b3316642cd88f0945b05040a682fa93eb133c4fa4a25867e162a510c6170b151e4e3fc8792909318642c54833858a2a02417c1950b191f8e34187c9945e200a3d4c8450aca21323d1ca1d08451e363fe87b08e8b204c3d64247848e21521f1c3e307510ec61d783b08e2f1f24379c0650de61c5a37dc3f50df319e43314247848e02fc516463587f218d22c2c7a3100e1f32123c83b048e161422c883714a21ea437d8767144116162c2883b048e02e4133882b003e007400d86f9147a20da37cc7450df21d9451047458cda165c1f984390662007c00c879306ae29022dcc3050695161641d82470172007c00d80190d6e161422e845908be210441b88330dae1b2c36f885910ba1f8c42845858d6e20ec12380b9003e006c37086d70dbe210442c88510e8a1b7c42886cb10ba1b8442086b7003e00641f98a0f08721394198858510660f741aa878d0dfe204435b85b90d3d161650783f308720cc427283410b0a2122308c6110d3d1f8e25683dd08161e8c37a878f0f9a0d5429c833109ca13a4543843c8e8b20dc256840b0f4a1bdc4048a610d0516e62ff884c848f29fc123459d820e0a42123c24710a90ade15b8692848f20ec05c859d04be20bc2dc8247148516e621f80b90b3a16e43a2459d8d6e1b8436586df14d629a4420885d10a220cc41b8a251432283c424833109ca1616302869f102e1bdc3f1825f105e29c42c2859d14d91d263fe874895131a8c51787d69483290441946a589e61a92543c3f9107d29ce2f88a72950b277c3b14a8393be1e9219bc33708452a0627786a294ff10fc224844b10aa210441986e1148319b42d88a4094fb0f2432c4a7b8a3e29e631086ae94ef0d042c54a75803a006c00c80ed046e29be3ee872694bb083c03b49f793ee2042523c5ab0cd90ec61d8869e9487007400d82671056291c5218746948f10fc00e8019148e20cc229884114b2165c1378a5c948f19b400e80190b2e16f452e47dd900e1d8231ac503086d16e62dc885d148e21522dcc855087e06542dc883708a220cc5098a6e8b73007c00e801b141e139433682670b2e16e44158851108a08f43af87650dfe1be440887dd0d461a9c31a857a8fb3201c3ec4a738be601423a2c01d003219b413785970e8a209a538ca19068229be424819b14db09bc413472d8fa61cb2534c44f14d129ae2298a6990821b8442a4a678b6e19b2512c453089e2892532c8170dee1dbc1244a47887e19b4532883308a611445234a65832a284c53347318ffe1cc22dcc5ab0b7229944244a67909216f4532c19b104d291e41b8a4710810ede35183b70d41298e03280ff0e1e1cce400873294c3175c4264a5f88460ed434f4a5d836a209a3a5c6f90e951c8639988010e41296e1e08380900b201c4024a5988ba295e370866c94ab28bc3af4a538b2e19b2528c01f0036103a527c4590cd91d160da87450dfe1dac1244a4d88be19b2525c671091d29262728436948f0fcc22a850d086d1da628c843c8dfb1bf43b44a1588ba2852522c2b900a1290e4038761047929064228563109128fe37d87a8947b103c51dc23d14731ea43e98766946f1e3c51ac8070f4528ce517878c946327fc3b24a2f902620423a0c7fb0e8128b612f882e945709e43bac6ff0ee928a6362868e944f007400d823c944b20dc4198a2386822862510c01d0036099c11e882a943f108c3538a1d8f621ff440b4a1b8e221e263fd878894330fcc22b8438942f16ac50ac6dd0cd9284e1a085b10b211d4e3f5875294230a6411c4a0987322822507c3f308b210da506c0dd0495282e1e4821300ed28261cd868e940f1984141848e940b187436186ae93c7278c0044a03813e08f2500c107091d27fe37c87dc93fb02fc12549fb93ee1eb24fcc6f50ec208ea4fbc6ff0f4127d6266805093e71c3c376c0470dda1c0a373c6e7001127c600480470dce1ffc38049ef90261daa4f6c22b054a0a2a4f5c2c50d4127a61a0843493cf0c644ae49e586fe0c324f1c0650dd6200438749e18e1e01924efc6f7101127764bd898d088226aa4edc02301220474084806700a1) (ReplayFast.packedGroup 6 0x12744cc4891939a17744dd488d910624dc55989349113052c0844069939a15944dd406780d2019c29548858f36159403b486990d2271c2ee89b491070b14351487f9376158c4e2462d8a460f2c2948071029e18b42c3843890f30f2c316852780e214aa291c52700e6148a43ac06f00d614aa438cabf049921b62d189b690d3175c2f189b290cb240c4a8891f105a26da429c83910a6178c430c9a3093a265242dc93110022422421c8d9017e24b23fdc7fb10861a0a42bc41b0252105a429c83910871a1414c8915093a244a41ccacd0d0620d62f18916905b0a642f1880110532a143424813809a0422403c037006a1652400c18914211fee3fd86828fff062411c47fb928e12744a246d98ce21b623fcc67914fd1fae3388a6c8fab1aec554401790a6005a3e9c83d0ff11f1e41c87ea8f7f20c43ea47bb90b61f4a3dcc8430f8d1ed642b87be8f37213c3dd4795906a1ee23c0c82d0f691dfe412879a8323212c3ca4077908e1e02018c8290efd00860108030804b00940c8403b804200ea01ec0210079003e0078076801b003403b400b801601da00bc88d002d1fe643c80168fd721d400b47d590da005a3e9c895002d1f1e43f80168f7f224400b47bb9112005a3dcc871002d1ed643480168f37218400b4795910a005a3c0c883002d1dfe432801680db01b400b406b80d6005a01bc037002d00d601a8016806300c400b406f80de005a019c033002d011e3bf804680131dfc00440658f8e0192383c7eb0e0d1bc63f586f08ddf1fec377473f8ff61cfa38ec7fb0e3915d640085748ef720043df477790021e523a7c8010e9d1d363ff874c811b201c0464757900e1eea397c8070eed1c6e40987b883bf1e040ef47198f021dea38ac7810e5d1c2e3e9870a8e271f4c3da43b98ff20ee22bac7d50ae90ee63cd83b883bf1d5c0ef408d8e320232385c71b0119019638a80648e0f1c4c03240478e16011a382c705008d1bc6383804680131bc400446ef8dde0022069c00f01a51b6636c88aa951b003c5464a9181362c4253fc401155529b636c8a6c948b19cc3494a078db62a42063c02b018d087603e821c82b701ec0ad415d80f60572057c01b015d086e03e821a831700740c540c9805603220cec02d0339067e016819e867700bc19d4339805e0ce218ec01f06390f7e03f83de87c301fc1f04a058cbe281a0c8c1e3032116e636b8b22810b02145024327806e16e2013c027064d0fc60138a7e87df00cc52243ed810a0fc21a4c03706910d2e01b834a8657009c19543eb810a0faa0b3c08507dd02d604283ec8047008c05a40b7804602da01dc031007500f6018803c810302040b34a0b806e282a06ac03301a9035e01980d681b300cc06c41a9806a06a20c9c02503250cb6013832c8653009c194432f804e0cba0c6c0250319063e012818e962b020458a4af7872e2bda54cc02715312d0e1dd858a968325fc3058976964719cc59147e78ff21f9a59ac7ad11a91ff611c87638ffa1d8a387c4ef16511c0e59b860d00ca1c3c4008703166a17842ef8046967f052c1454b3d8142039a59dc34707991c3638680649673079c0e7431f86b20d6c17e831e966f12cc1508686966b1a1434182a1053e12c40234b33859a13d43514b31814e0a8411d4b2f822e08ea384c0470f8e1c22596c49d12dd2cae32983a10cb1204635c83dd10222aa2594c0bf049a2afc2144b27900a1eba592c7c915a52c6658c89788dd71bac00447858ff61e12591c2ab0d2106460ba8190964305e40bb82888fe31fc43204b1f893a1a0a58ec973163715944bb4b198bfe25da58bc5d712ed2c5609f811b02cd2c4e0b0810502a51ec63fe87b108491fce4ba856312e517de40287f28beb17d402785f69623027433147878ffe1e1a587c2c504f52c36026804b0bf12c2e1fa84c90d262a5c51bc48b03de047c5048050829b05340a88a0e89bb20444f544d989ba136c02844d789ae13640284a0587420faa361ca3706ad164e57f8a050fda19bc36386170d86291c2d586b10a4210b42c98a5d806a2972584c61f05c21ac2502c66f0a3e2812583c44d15712c1622f8a66960729bc11d4b018b562bfe57d8af495fb0fcc22c841895f7158c2b289bc95f3047c249470d8ffe1c32518ca3104712bde183838095eb26c42b589b295e7008c013841c818b019406287130fd61c8a16fc2df04a92bc63608ade95df20243444aed8bba1a0a575c5e306322ba63418a8308111e963fe87a495cf08b43314ae58fc62aca3edc7fd0fb52b8e18483808e531ff43944ad58dbe291a568c8090ffa2b423c8c7fd0f212abe22b8ad48ee71e043b948a781360422361c6c30c2e2b7a041caaf010602044534ac3888e2b0a570c03903692b7e33786ae95bb206432387f78ff21fda56dc3dd06a52b661f984348f471e8c34f44038022005420147118e22019256bcac104951f463e987d095ab0fcc4f44ad38bae1a0a555c013020e2aaa568c76304752b3e1fa8662959b0a6434348118c7e1fc640888130fe12b2e115828a95931f2434347618d061bde3e4869e845308a433146f58f9a1f3c37a86f70ec21e4411e835b013e0c3c20d4a1b94360192563c0ab04792b162268ac387ba14e2560c8170edf1ff43b74abf8f6a1f4c3b84abd888a02ac55dc40d147328e411d47ad817e109237fc7a1017e)) (q (ReplayFast.packedGroup 6 0x15ea024c00908e601244be890513b212f427284f509e613bc4c78a4f141e02e43e189b910b22314449818904e2097c473893b058a27ac125876d0fba08f42b385690ac6028437589c313c216ac30489d08f87205c3b7825f171a24ea25ec9b9172a24144be88b1131e23240c4881710361d8c3b787d1047208f414b8295097a2de43e148c9887e111c12f896912762db45c789c28f87232413888e6897b2164462853b0a7e0e3c02387c30979232606e824b16ed22c60c48459149e09c42b188e704be270c49d85ab16da220c16289d112d2205c40d845307ba1d8c3b787d10a7e283411e404984ea012446484ab12fd01260248b1c84a307ec53140678ce21a4c3478a37091d0126338827507ea1324349868f03de12ac024806715fa09444ed8a9e8f2f0f0c57b40678ce2132434982931162019c54b808301ee2a040e1827a895719c426486930d1e07bc1fa8af3161612ac09380511412124c0488888895707bc1fa84c915e619c420c841d08ce0e941948051060e2be2128c1ef05262bcc22c8afd082e027c09383a500a208ec0418a54801309440048923123e24544878797121e245448984ab122d1e5e227872b84e22332255c4e910ce20ac2b78499102e205440d87a50eae1f4420485670ad2159423c84770a720c6c07e83ab0f2d00260048788870f17fc4f541c38e322072004c251001226844eb897f0932241c4dd8189138209c4474400984a22a5400481c284ef12bc25586ec8013002413b84e912de26741c389948e4f1e4c395438789d206241c389c10e4d0e1e274852f0a660e1c393c27111b10e1e0c488b310f620fc0558b510e4e29844ad856308be2db44cb427784ee2e144ce42778d4609d41c3897b162209dc12ec25d11c90e1e3518275070e126451d8277140529b62e6847684ef126405583750f421eac38d86fd08f209dc11d4a3b8312270412f827114d927060558a3b06e90e1e441825f1251002640d87d1102a1d5c40b87a5138225ec42a888f133a1264274837508f211dc07c80fd01f626dc18185650ad21bac00487390f32056c29e838707560de24e0c9c109d22d4a4e0cb53102e1e944e0897309320dd4501c27111b927062b28189102e1d8c11e8a2710361f4440a89c1087e11841d689770156217c5a849c18ac6205c3b1823d144e20544bb80ab04e2226446f885f16a22db422688d290db0f7422985388387240c47b84e911e612640e188fe86eb113c37443718156232a0e1c863104e22745ae88150e5e1d5c2b88573038611e423b80f901fa03ec1b883750dde1c143888295058e09e2128c2510f132d5c4d1425184a21bd65b4891684a301a454a886d173e26cc37a82510b2e166c2d185a512c6293c4e046f589d22662128c18907e6158c12889d5138611645b68a4704e2097c4b489d111ce24ec1ee84530072220c37a8539102e125c3b18a0315f909464e489bd031211645278b6d148e094440a8b710d4518b622980390e220d641ad87890a530bf419d425188b20fcc3ee823d013e2bf420d84db065200541828b4d15b2053c31685290b2a01d412881a8973f23fc436c86d16c7159447d486d80d221b454a4a238aca26e2436c86d09d215944ca496787ba17fc31f486d96c6165c52789b710da166c2d289671383273c51189c096c715944db845916c619b440b881910361d8c3b787f70fa22e7c4af85b113622e3c5b04b9f8ad626c452389b507ba17fc323825f04e224c446e82c50492114c12581ad0a7e037411e4a238b5a288a5cec5651399116e1f9845b019f033c21b449b89362e6e1eb853894472abc5118a770796053c2944b99837206dc0b4819e972f271c1ee8962863b110440b881b0f4a1e3418e4b9591062dda5c9cb9312e2110c4ae4b938882111c4ab4b91943a1a7a5c7c883058a066c5324b8d858a092a5c5c3c906912e263738b738ae2071254ac981152a268c4dd8985136e2d8c40b878d04e2237422487ad16c12a565b98a94970f0b2416389f296e726045b98b6a970b220c5c0c25f12592dce5c08b729707158c48c4b8196ae11245bf4b7396e62d5a5bfc56516fb09c44704b7b81fa27c25b9cb730aca273454088170f1a159412f827111c21eb449a4b79858a2dde12f893a96e715945b989cc96eb0f741ac4b738aca2dc612f82c512692dbe2338b6d8b6219b21d6c07f00f614fa1c6c9490aca25321a7c9a3130a139c4ca431d8fa2108c29c8301075a103420480a5069e0e3418e4b6b8aca26225b4c56512352d9e2b288fe96a72d4c4ca4b658cde1e1e4dc87838aca272a2b7c8830673097c484431d863a1e0c3c386e70ade0ce2062c2c701892d8e4418b6184be24c25afc195036d2d764418b5b84be23b25acc56313492d5e2b289a696ab056c378873a9257097c4954b538aca26625a8ca350fba08f411c85670ad202b405282950dce1c04255831b08111e5e1bc86ef0f2d2d3e2b38b4e94ab29543514b4f8ad2278a4c0cb4f1302264c27b8982930313a42778980969f26bc4c884e713412d3620d830508710f6e1de83c706d50f561ed83d513e52d2e05f842894db29b44744b49926a17744984b47935e12744d04081828a02025a2c20d042205ea591c1a50b292c4649c89511106275a555cafb136d2aa62d6858a94ff00dc019843894db234444188ce9157112c3d64895934e) (q (ReplayFast.packedGroup 6 0x2dc616382c909e627845ae86ed0bc22df25aec27110452d6e49488d5019e25b25aac809159a12c424b82990d0a2cdc40b8779058e0b2451382390db208ec5aa8b0b02fe1c0404f887304fa1d3457e81c510ee171c3ea47398e722d665ab88088c1b18340e245a98c1608742d4819f036d1ce6461873916af1d8c40089b68e732154447881705321a1456684b1166e0b1c1648739058e0b2427989e10dda17844e44b55902e1de456684b1166e0b1c164829904721b64585817f0dda1c2413e89e10eaa13cc0e287030d3d2d4611c86d9162305fc4f84b0b8db208ec37880890e6a03fa39cc69f0e0627221d8c8170f9e1ce41d889e08e6f205c3e787350e621c1c39b84f307630ec40ad853e82e300240b889af120e12b4534cacd0e6720243b1825d900226ea0b8c00904ba1ccc47c817116161a8c534881696170a6409b827b0ef229a63b18a5f9002268a0b8c29902e229243508815100a1cbc34282790b96269a524c60f134d05c647c88b5108211cc14c8a49102a20143978acd0d0a09e425a84b70b9605c40ea87090eaa0712524c87d108222d414c86a1076e1c1c032870d0e6a1d540228acd0d0a12d425b87010bda268a022c80910061d8c3ba827b04f205c42e781c5008a061407f80a5047d184e14c88bb076e205c40a8763100a1cbc52a86d9159a09ec25a86130e621c0245dc2990e0e1c3439a88bb159a1a1425a84b70e0228ae36c81d514561d7a45dc80910061d8c3ba861304f51cce2398299095a2b3440488030ec61dd4517827b04f21a8435181fb09ea13cc45d889d10c61cca45dc80908e60a640fd876304721b64309817f107b1cd43a985cf0389033e1fc8461019d1cce4f087330c27295411d80a501fd097600482c504ba184c12f892e904b2d644d1481f89fa297a309c613058a2d6a3f5c0a500b1184e2568acd10121d8c14c8801062708ec0558a0284bb26ac2568acd10121d8c1628299047602ac12e8938819713cc06541b18e1a06c44f0400980121bd213bc5ff123507f648d85ff123906c638083130dd501662b485670dd500260048788809326a42ff89a6801300240248059120a27643f588e7103e02ac4ea81b104761d9c396875f145e113c5bc8a810d46263c27283f903fa298407389690172117c21b41fd8a662702064c08b019107d63b3872d147e1d943c980ab089e00e418c8ab914c214dc1ad41b1903e0a5414b80ab089e21644628893047a1d943af87670e9628bc51f89b916f22a0435186a1131e13d427985fd04ee184c30481f503fa270c4e881b10b5600e453b8968818b0b24062481f831226e23f5c27113a9166e3b6881504961a8c05c8a4880b30124004805900d1102e18c840e80b3016445841b980f201f40dc4407849624e213bc70d13c21c0413b831b08150c4e189840881970ec429c40838ce229a202cca3b00b2207c04184e509de1a743f6867104ea032c349829304721d7c3ba827b01ee123c24883f9141220f415d40cb892e032c13889c11049032e24b8af90fd6270426688bb0bfe262426680cb11c1020e04187ed14762c2c20388830b36208612f888c8b3720843f544078ba6205c40a881b0fb61d8c3e88a27047a02ac2cd857b0aca101c1d6888716a12c2e33886910d1e0a4c15c87ed047227d43af8a2f11062082571c3190af52a7e22f8b6c9177238c065898a903f0624041c84711761fac033c9b50bfe26ca02cca3b00b2139427a84ef15c6207c35089eb01062d844108a9f00ce0fe45b54a9f892e2704425c27104be233a410c25f1061207e338881710321d8c3fb8a2714aa1b6411c82930d261a443f684cf103e211c54f481f8ce2205c3b1823905261a442e987ed0fb608f405586d914aa289c40c87f7102a166c2b28b0b103e20844254b0b8ba61fac4e38887117a1e9a571ca3b03122b8c4f58b6095c728ec0c28189003a016427784f5102e20643b187f714aa2b8c4238af90fda2a7a57cc671099e29aa54fc7eb153e2614520859714992b8e33886910d1e0a4c15c87ed047627d4055827110490c764ed81af8ae21bba02cca3b0ce21a7c40b88150fb61d8c51386d9035e014c02c831d047208f414980ab0d221fb42e98a03109702ac2cd857b080e2d4218ec2c90d3e016440b88150e5e1dbc3388189063a1a4c149827b0266092c5b0431d83121a7c40b8763144e206c3e884970fda0c7442389850fd626d44d98ac512be117c2b58b6d13611b6614a8185047106be51d869f102e1d8c52a8a270ce206bc16280830db208e411e829301561a4c3488497099e2b8c2cd8b608db306245b041af94761a7c40b8763035e0a4c11c823b0156062450141af94761a7c40b876314aa289c33886930d22125c3f684cf035e08f40558ae31406166e2d1859b15f21b643f58825109611bc5234af99482238c4df8af388de2db2571c0ab0ba6206c3e888170fb62b8c2bd840706360eb45aa853a835f205c3b18a55144e1dbc0c48ae3035e097c124893095c720643fb8847153f174c5398881117226d43d3c6410c7e085c1ea40cd8fee1e9a065c3f90ce2118421b8435019a032c084849507822b8a54ac5ff11fd295614b80ad047528ee5b388fa809301244584a37801e002c01a4a0d8476043413d49db8e661d3c0e2827d11cb022407f48c980720d6a458c9c90f8715944db44bd8312) (ReplayFast.packedGroup 6 0x660028009003223e447b813101cb0b140724019800a002414c801913260f8452f875f0dfa1dd4517880f04f61a8c23a8acc82671cbc3064019800a002400c85a9026220fc43d88b302661d7c37e8a2f101e091c3514133826220044ca4019858a04cc00c86fd101e2b3424e8b80803300640994139858a2e02099c99d093a2d645664131893a13a456687c90d4500160b8800512fe0fd448388c710ba26bc2398009053204c42d489d704ba1d943af87670dfa1e4c4f787750e5a203c13d8279159a1a140ea84b10de21cd4045824b127a09844748355087e119c4b5803901d603a40ab88e4811704cc04580fe826305c40028907135e0024399897f120e0fd44eb847305322b3459b8685096207e43b2875f0ece1e4c3a2872d026217844e6413192fe231c44b885d0dda09c44748355087e290c233896b007204c409c82c304be24f209cc4ed13c20cd42114131827204c407544ed827a13b44f04355892e106420b8355013e0c3c4b584530072298429b8a5306b50d565b6887e83f3125c463889710ba08e436c823b02fe1c2404f875515fa106420e8991087e11a4233830f11d225ac050803916a20ccc0fc861104fa1de43c8878d06aa14c42114611826a2c2a306c08904fa07e60fc80c8800b05c42398009000a23e41f088b5108221f414c81171012200c3b18775145e08ec13d86a10d460edc0868089149204dc531411785322b34342839514560944088811704f612e611d87630ef10f86162892f04be26aa128c4b90de21f02002c17108e6002400283e111e60fd4128445b801a00c2128c827113a0a642d482510d46205c40a8763100a1cbc11c823b159a09ec13c81d302d6022425887050e121bc439f87550e6a062c07f876b0853017c0e242518b52218c44e829909ea13cc214880910061d8c3ba8a2f047609ec13c86a101120942214c4ef11ea139414c8acd092e14bc298890308b22bf4527841715b2027c2cb830f06620d7411d88f10eca1e4c1a94407801a1ed21f0c42907ea11cc14c85a9080e1c8c097c5a905322b343428497096228ac00086a3102e205440d87290ec61cbc3e88a27047208ec13d827902fe027c0448419087e0eb437687050e122c2c3cf871d0eaa017c0308133025e02bc0e285d707c100065668497053213bc22d87a90002228c457845915fa166c04f89f8800313d414c868514562b3425885a9048e1bc4000802b10d61cd412580ff0eda1cbc13d445b959a14cc29784ef09ca125c14c86110c1a01e4457845b15fa283c44c809f01722c0c075460d959a14cc29784ef09ea139414c8685145612c42d482470de20004015802910ee1cd422d80ff10be09ec07587290ef116a614c85a8880f11cc14c87030e4611cc14c8acd0962230c30686a3102e20543b1876f0e5e289c13d8b0b0266101a306c8550c191c0e23982990e061c8e40488030ec61dd451782390db208ec13d82790d421a8c0bf808903f613d441e80fe8e0711cc46187030d462d5c40b43e18a7e03ac01c83e08e072b3414c84e509de14bc299860d0c2329d441d845b104518364478246885310a44bd45a9966e202440187630eea28322c1c8ad106e11cc14c85830d46205c40a87630ede2014397824b159a09ec09984b11615160e43988ad106e11cc2778247076225b440288d50a6b0fe4230859a885321cc456883708e610a43518b7707ae0ec2214c8170ec620044b943d7966e2a1459843b189e613d414c82471012200c3b18775145e08ec13d82790d420284128424789e613d414c8acd0d0a12c451586ed0e1227843f482470d42205c40a87630e5e2c2c13d42478532183c0fd860904f217bc3bc876310010016162800501cb23b412f890281c312c45cd400582e200140044007830a08fa002c2c50e72038439c8007000a1d8c00cc2c504be216a002c43f08e61de4404881716aa2b343b28767092e14bc29a874b0e5a0ec42248019000a00ac014887310ee039404f8afc8033006c00c824701c9001634f82c500090ec65ae82c507621a7c002c473000a1844303825f126e291c4994007858a001c070c25f1145001e1628473000e10a4070825f10d5038614c876304760284598823902fe200436c8a270e920b1c1648583100620343ba8a2f0fa20c7434f80e116161c0413e874d0c1a1c32070c69f058e0b1416482990962032c29d853900ca278407083d507ae1d0c3ae87e50b52276a18ec2c705920a642798711063a27822c1c2990ec62cc440086d90472289c16382c9159a1a142588b0b0e021c2438687e909e6160c13e8719103a1a7c38186070bdd160e3b18a27166212c4380874d02fe0322214c7631002280a064c5cb0389001e23987791012205c566849716aa1d7c3b387450e5a001c064802f005600a443980e901d6027c2998afd085221da064c723159a12c414c8685166e11cc06485828e47006c00c824701d1160e34f82c7058a0b24381857f84be24d2002c2c705921c1c4f087350009032616382c5059213cc27785330e0e278453a87350e461bb40ea827d01fe032459e4007800e0ec6138885e800f11cc5aa87650e96202456684b105321a1459b88170ef20b1c164873716e20ec434f8b5d000b2b3425882990d0a2cdc16382c90dda1c0c0c281d50bda076c13e80ff000a001c2ba857f0b0606ca5bbc27111a9)))) (q (q (ReplayFast.packedGroup 6 0x1b5c00089d681930ccc2114001800a22c436f8000808b125c23a8afd04f6027c25c4001800a22c400086d7135226b402288f881171c243aa82990115011e14c875f0dfa28bc407869f159a1a1430384b5096e17a45c34045905a268a000c0010b9222c40028047008a1b7c4804045808a2a5435040c7900a1db2022c2990089011e00080e4808b205440286850bae23fa000c5c91162001400080c70dbe04c414c80470192139427a84f309de03442568acd1012200c402876f145e1a8406780451166226445785350c89033e015802d10f6217c43b824f019e21aa022c8030eea09e40fd80650e0e1d5439a804481a3011c06484ef09ca04c44b786110b52160a064c2990d46205440280c8808f04c414c80d10d4604e402383d7026220dc43983b081a3011c1eb8299102e20543b188050e5e03fc45f8a110db22b34342827b04f225e40bf84b10bae1c2458587550851031e16286df018e139427484ef01a214c43088645063a21ec42f886b019e21da322c8b31132228c06788ae863b2b34404876310061dd414c80ff09d2284411d86d914aa05fc052831c8c232d6c4b74531895a2d6c0b840d18532011c0688873027312b40558ad11599011e45684ad0156113c02340d187ae13a414c80d1159a202440187630eea03fc508823b0db21caa068c3d70d3a13cc25884ad0a6220dc3228978818f0b14063884a81932b3434284ad162e25e2063c299018e20243b18801047602ac4b940c787ae0b1c14c8acd0d0a12c4256849d106e22b443989790bae17a45c387090c0e1d5434f8817102a1d8c397808b9422184438e40019162172400280c900021c8c27488b310f620fc1eb81390761000627784f509d20a641fa80d10e62212c00085a91012200c3b1876f0eea08ec125827b0112031c390808a8e630b14425460f930e158c4c2453391be158c46e452f843217a432040ff8036007411f40d187ea13d427486df05320f5c30780d10002202440187630eea08ec50886d904f609e4050817f01fe1cd43a98a2f0d4218242ff81c481a320b41eb829901a22b3440488030ec61dd4513823b14221b64050817f110213a445c831c81a31a7416283d701b613bc27984e50532125c258852f0a6614c453a87310c8a21ac06888768c8b0d4c5c3853d043217a43b287f70c891cc645180d1115d1cae050817f0639183e1eb84e911162144460812f0761032645885c90192183c0024723909609c4162813111b1183e36f860f0dbe097c4468815100a214a307c99b026204be162860e819322c42e4847307ea03243918815100a04ba1eac07f07a904be202884b058a04ba391c88310951c7613e817f03891c0e4df860b138d03261fa8473116210142e4829907ae1c0c40b881510361d8c402872f0fa22844513823b0db22b34097868502fe027c24b84b105920b1c20c843f075a2c2c380827d0e9a0322381c8b1000a1b7c410460f84be24da306c763100226d22ecc5631369172645880050dae1e1a2b7c45f13d114f603c86d90dd9126e29f849b0a6f055c4f945298776059a1f0c9c30ac626e2003c295000d034622c8a0f15b203441f044ed860a0d7419443e188b20fd457e841704c2008c182848d009a296a13fc27f09150eae04f8a9a8723111c1ee8ac3022a14fa181c2c513f90a5e1ec85d90c7d09fe0a5849284c30474048802282b700e41ac852906b500be017802916ea21ba076c307072e01cc1c040e7852e2cba03cc2971545011e03f807b00f2150407687290f9d00263d28374800b0024002892311d62454023890f01ce244c24e891f04c2205c40a876f0605039e00280091246011c487889f10ce20ac48a88eb08e6056c0738817102a1dbc402872f060612c4259825f12120b140ea87010e621d34395824b049202ec045819703322e2413f41d585361a140ea827886a70b2416389e086730f4419a835886072014395830312220d5412f89fd12110c0e22c825f12120b14124819b1232291c41c891c83f324640d8c563122d039e00280091246011c487815b07ea24540d8856f092e139427785330a6214bc4888459141e293c57e8ad9082e02e42cb809f066203bc187835d119a2434073872706a506c6023890f122a06c4404876f0ade13942778911141e02e412f8b8d121106c62b781f913d60ce20adc005123d03ee35182c705921a1c341853901960a6c1c889f2808f227c415891504ea12b40d8891309d2247c1308815103620143ab87d10ff61a1c23c847703ba0e2c14e80fb008e1bc43cc873b060617241bc83ab0a7214f4227815a84c3244c48a84e90add07e6343868305360a740fc41b1922a247c1aa81b11012200c40287a5145e2a04351891109ca0f844668915089e24441fc84e504c10f861fc80cf08c2166c48441b1922a247c1aa84ad0e56113c0d886a3102e206c3d2876f0fa214ec12f890904960374206436f9142002c007800d0f0106c648a88eb123e1cac22784ad0d0e0a7414d868306aa227c433882b09ea13cc12f890903f21a8440b87a50ede092c12480bb032e06640d841f9922a13cc27a889f10ce20ac1b789e103f21bb21b7c60f12350d56162833884c312b448b8ab9121a117c21a8341170507e62f589168033092448440058012001400c81f884bb037429d424786de11da0fcc907168e29a20b8c4ad1659) (ReplayFast.packedGroup 6 0x220416380e7170e1bc438287090c0e1c7c3a087550d3e205c40a88190e921d8c3c6872f142208ec045817f013e04cc25186ef015e0dcc180856d0772067c31d863d036e038c06f842712e62bf4495404785322b34342829b0bae039c2f382c7048e011c303808b03861a7a073c2c7058a0b2407381110eca1d7c3a58775145e09f434f86050c0e18dc319816d038a1d543a8824f00c905b60bf816d0365075614c8851118204bc3518817102a20143978acd0d0a075413c827b02220e5438487e90ec620042e585ee85ff02ac45f8a6f14c10a5e27d84f905322b3414d8475094e12a413d86ed0e32278440e81fc847f0a643ba8a2f04f607f41db81371175031613c85c70d41001e02382c50d3e2acc3028607000e08fc0528809018a1ec2127c74100522e620dac005036a273a11fcacd0536091a003c3530532001c11f817f0312091c56688090f4a104417f8574848f12dc25a8b8683bf200c38d847683731c6440741b584ea2192066c0fd01f202ba016c4a7048d00160028a3a80331b54269841f0ac2156c1de839d0cda0d8405a40059162000400c800513a200b44dc8189019a263c4dc8859118a224c272825f14b209c449d88e7058a06d411e875f13de28bc12581fd076e04ec05d8b4e836b027c055897d07e62b64098cafd0836134427640cd89ee267c27e84ff0dc200b44dc8859118a224c272825f12760b14066875f13de28bc12581fd085103362d1818910b22314449823d013e04544be80ab019a239c4f08165036a093a08ac3f5097e1062016c859118a224c296843f08da119422e846b11ce25f44c7896904ee02ac27f84fd102e07f44f087070e7600b43b38a3f0e5a1ba4530811502b900b62d380ab14aa14f40ae83d9062e298439388c8800b14b410c800508ba11ac520802d16d62a2a016c00508d61194236843f0dc213fc27e84f70059034646e80c18aca2382016c52d018217fc06887650ebe1d9c3fb874b145e28fc396856500fa00b40fe88dd12e6257c4f080ab0dd20a5c3bd8a61022a12ea068ca2701a2205c3a48565005a077c46e897304ee257a068ca270bfe07f42b28881117223744b9895f13c214f413b87f5052d03064d983d70ece28fc470897712c602ac20540058dc2097c1aa82c501821ea40dc88170ec61dbc098824b049202e4015813b0332066c2b281310bfe1b84272852d04ea22e44d8898514062db40688a0f12be26544b984f9000906e6370825f06aa0b143d480c103fa27ac1db85ff136606242d184b309f604c43b2875f0e9627bc0dc802d049627845be80bb00b112ce4d981890a5a0f5c3b2875f0e9627bc0dc802d049604ec38b850086ab24c40cbc5651269030627284ff09fa13dc1aa82c50f5212cc40b87630ede092c124802b018206640cb83d70aca15c445c89e287af26cc1eb8189052608e2259c2c509ee13f427f81fd13d617fc4d981890b460f5c14982390eca1d7c3a589ef037200b4125842993c2030402c43d7955a26621aac7ed106224b4261867101061a4c2ab83a1057509de01c80ab0f4a1ca43b1840f01d208f403c86d9062e0bfc05e8b10803322c40008219003226e40c48277087e11b4232846b11ce25f414a896884ef26e40c486e104be24ec1628883171e205c4e187630ede2db411e824b013e02e413888e7015602fc4be898f07e62bf420d8b4d09a20ca200cc2771482208440b8819103a1d8c3b787f706aa10fc236846508ba0f5c2ff80190aca01f4422895f1102237414b80790e0a26142b8878d084a02f42b986ee87af26cc4708a9d12ed0d5613b825f06aa04c42ff80190aca01f4422895f1102280c498829700f20b1412582490e0202ec0cb85710dcd04c64d9898916fa062411e809f015604c44bb435584be0d542b28931058a092c05f8a0286ab097c49a82c5049602fc5be429581560c6451e42778dc211ac5b6825f15f626c45c789308433271c2b289b4836b0f3c2af40cd83121fac11e400588a227842d386d914aa14f400280cd052d00b6014802d110206240da407d80fe01f432341fd858e182435041df837207060c488b88263134c1f9841881a3281c26183f901a2292c0b08109012a18d2068c4c30a06156a00cc295030a08640e085db03bd001638389e10f8a1404376831709421022000c00501a21b7c06885c90002248c44f886710562454475891d0032139427484f509e613bc489891107f204c448685a707ba0d54127870d03fa200c51782770d41056e229815a849f182410b824e86ab0f742d384f309ea227c433882b058e1a7438681fd10161fdc1eb41fd853607f438084b10bce1a0a0fec4b3053a1a1a00cc5c9000224740688923122a23ac00c85a707ba0d5435188190fee07f41ebc8350c7d0ec61ee845310da038429f84b30a6d0d56000892306aa0342199c2190c910a6e14d80e58bd21a1200cc90d01ca1a8c40b876f04be24240fc82710032092c4668195017e284c488401984be0062072c89f10ce20ac16480e504ee1a7c40a8819100a1fdc2978839096620d43d3425d8f4a1e343e8840d04ba109210ec70d0e221d643a08b99043a076c18ec29b0d09093e56e86a08273247413b89228263117c21a834103f103962d1891681a3000448f40cf860e0e5c1944001800a0004067890713ae26ec41686df13a5033e000800513b2)) (q (ReplayFast.packedGroup 6 0x2972297c00d0a5d1c8e1558a448e4313a424e85388e3f13bc559471d8022008a38cc01302111c5e3378a2884bb202412e880c8e2b169c4b347098d761a0a383c29906351bfe14c86848de305e40d446eb905208e236dc2d50d611a9600a83488c9309c413380228c8b004c011463d84be09c406a463b895a1a0a31bc4ef095a108c59386828c6712dc3434613896a0c5c204461187fe198a306c745145e207a2fdc401020e19e424745ef816e090a2f4c1570a75179e2eb8ae88bb7128c34145cb820e124a157c7af0f59026659081a8812f026404b8662816702cc20c40278252009c00980b6855b0ab415780508b9308bc11887be8b8f1a0c34385e7053a1c022d4c21305ca01cc315458387e6116420b4581874e04ac02844638d7e20b208dc48b091a19e409f811b02110f4633986930d1e0ad4279411387d2118c2ab40e181c214e429d83d1022627ca2bac5210a7f0b74359453d8d8a19bc29bc62305b61ac229ac8a5001a002c00787be8a63007c00e857a82bb0fd40ae8a96827b226c006800f00161dfa093c127004504be09e812e826704f40994065827a019200cc13d0031020e09e80828a5f04f451b406d827a01b2294c13d10e901ae09e806a806704f4019406f827a01ba01ac13d0069141e09e8a7e806f04f401b4501827a201a26cc13d09b1135e09e84d689fb04f454744f3827a29ca15dc13d0575137609e89f480a304f402844bb8256048414644b98ac601da259c3a5065112a627b869e88eb047c08443af8242042a057c3af015d09a61218269031910a61ee84dc881713bc29c4181830e06044f84183830608f21ecc5b708d619b21ebc46b16d9035e0a380d6814f0a84053823687a713dc21243c38ce6198a1dcc3f90ce2198a1dbc4f70d450ed62738424872b1d043ad4393888a1eb21b9c4a30d0d0db6251840c830b06145884351841a0a4219ac4450dd213dc37f41f5815607d218fc4ad08110c6e5688684860306a42ca413b859a092c09d86a285ff17ac25e83930d05039614f80e485930fd420e42c785da156a15fc65d0d5d030e061842485471bc43be82a2819302ac06442bd8c0e1a9214bc4e71585001627e8004852b141c359427d8db61a4a13bc15102960a32127c5670ad21b9a0fac18903ea08f2123c189146212f211fc55d0cca156210ec44501562ad43d641d586d214a41b641b38b6206ca0e2c5b10691070e16a81b78d961aca0dac31b062a27c20d9c5630321067e22087ad13f60dd20b6c5650f3505761e18492827b211c2b2884e826f013402585fa82670af415f8050825f12ac26486930d1e0acc15a83a500a1048e2228aa0822f11140558a39081d044622286e881ff27e43b640e78516079414840e395960a3c1058b3881bf06243fe401989a61a3c34981ef003201441d082f70ac1006609181270031033645b800d00161ee2064c29909462aea062c14701a902be09e89e08117028411d4065801a003c01940638b5a2aaa030c439078e0c9a02fc319137101762b288dc80b7062414a404784be0d52022c4f7130900b611282fa8053089432b4003800628ea003c16b03a60712002c607066a1e8a001c005000206d40038029005a20b445c8045105a1ea414c804700b601143d480030ebe0172001cacd096e0a6c25a87090eaa0a6434285d709461dd4517823f04f207f400181c480bb011441682990625011e030805d00c613e430940458f52011441688b8808b20b414c852d008e011402dc80910061d8c3ba8a2f14221b6413c827b03fa1a840bf81370bfe07143aa888100c9011614c8acd022e13dc14b8873008a21da023c4f9076e1f2408b402d805220b41628b608053001c09788c110a2222c0148299005a202440187630eea28bc508823b0db209e413d86a1076e05fc052813703f61c4403286ef0eaa2dca016c299159a1a1425a84b714561c2437687e9005a17bc400875f0eea28bc13c827b0d420edc09b81fb13c100b601587630ae208ec0528b5080571de440b80c4805314b4014860d101100a64bc88c110a20a64566811709ee01144c54007853200b421f846d08ca1174235808b0056001c3518817102a1d8c3c688050e5e2b34342829b04f209ec2f385d7053203fc08887090eaa1c14508823b02fe02240e2805f00b62c2c37784a312da03244ab4007853200ac296882d0f5200a440488030ec628bc4b988bf10be001c46b402b80f6226445682ff115100a614c86850bae179c14d8acd105a039c0578acd09460a6434285d70536039c2f382c90de2011c39d802b0052217c43b815d084a03ac38a87b6815f2354439883712ae1c145c385a700721e1430383d30d3e28cc18f408b8532222c42888c111c625e44c58965117e02ac13b80390eca1d7c3b38809102e1d2c3a28a3f0d46220c34f8423081e0b241638581076a0d4410e402d8532075401686a3102e205440c88050e5e1fdc5668685053609e413d85e70bc6175c45c8763053208ec508817f022203fc3a4852d0de21c24376871f0eaa1e7c0e2805f00c6182410b81f71616128c0668a570b2e191c0db803907bd00b60ea82c705920a644168881108a22e4045880910061d8c3ba871b145e284411d86d90d3e2acc0bf860713c21d3c0e2827d021a022437689db005a1baa045c2990d0a175c2f38acd092e0a6c162882d108a) (q (ReplayFast.packedGroup 6 0x1ae44e7456185de158208ec091023922b61ff840100d922a61078213022622962ca8afe8ac30bb42b048a3907627644e886bd135922864348684913719d4034487786560cbc0098812906f0d841ce832e82270d74182832a80c7018c41b887680c7018c1208113001922662168348848305440a48af704b5044e57f821302260d74591411380c62bdc109807110ee0fd400a80110652013402781130212096c5918349085a106445885b30482064a3cfc8690f3e26e2214ca890af625244da89311366268c4af85ff0851224e0e6817a91070b84171800c90ef005419586e38dc62bfa3cfc9cb0baa2742371c5b11161123637186568227044c140c1510292096e246865d0921044e00687270226082c32f817a8227004400687270212082c249866102f5018e140806310ee220c1b1835d00e601d417283f50022044c0ae811d0831044e1fa80730022106408e879f04ae044c282825b04be223a089c25704b6097c08947558002254a2e0c0010ea9044e2e085bb111e1b8c089488f8ce2223a3cfc1a70f3e0f14246411d823a0422447c88b111b217c4eb488b80022542441c073050201d443b82e500c60fd400a8011065201341cb8109091a1e7c57f487f922a1aec491487780c60fd41408073002219d428d848b02ba0dec084811d10ee21f61b1841890f7271c4a789b513a224042ee82478532091a43bc015065105e62ca81790cc5018e00a832b10a6018a42ac85512e5018e140807500e62a640088015065a0134084887505ca0c3c03188770922145428285e705d31a54174868e90ef1974555879f091921d633a851b0921018e031832a85030a04439cb01116116be2d78aaa90df0bbc175865690bf217c4ea486b9366182c4d848658b5a2bfa42fc6bb13550a0633c822f159e0a0242dc9d9131e13bc4d6485190a22612140c281002a216619588538b622bfa41dc83b13a61aec4d4483b8d7220ea427c9af12fe11044c8483b8d7e26ba140c281106f0fd43efc6790f0b08bc33142f3931a13bc4d542878bfe2042140c2d50cf20c3c54c828107f20a1c272850505e61626155869485e727543c289dd12f60b044274287861e0b5454c801506560cb41b1828107f20e7411786790b2e20ec2488837050e17f40fa858902f605f43ef855705e615623efc78513aa2774160883f10a61f5c3ef8a2f12fe1f544b8485390d2214c034857b10a313bc4d147df8fbe28fc42842818cf2122c24985150a0a0a0434a85e793aa1e142f34855895a268a2f3c5e712f5214e4ee897b109f213c428c409095a26aa427c7a1145e1a8c03445e793ba273c4d584ad0bce2722423c847109e23542248970909f110422288da908f260c4b6844f11ad21064de8565136120fe4c1896d1316262441ec4ad0bcd20ee33c883b06f60ad434a483b8cf2124414086948f0b1e144ea483789160fd4196832b073a0d741e648359386128c4cb48318b562882414c4011401209e1ce83a30ac1208e1fa815d15ee124a410c4a30bcd03e607c8b7a903f148428f852e83cb052c11682910ef607940e741b985321bfc0dc827a903b12641ba40238836215c011481b868a00da407c7350b21201e167828a8ffb185c36786b48ff70d141a3800b006d1f4e007800b001a1f4a3fac2bf087a0d1c39547ed87760d22345c6210c460192100c56b136107a61d3868b0dae07a417d812504e201440f3828d05122c5409f82310986042a0f4c3a70d1607a4028812109760a2c100822f039d06461ff840103211fae36f8b048fd3116456c47e5931215944c247c98b1a2e2c2c847c58c461ac2154c2a9054e014215ac2b5056601423e0c1cb051116063f6858087a31fb41e8412f8fda04ba099c7ed026500663f6801889571fb425540838fda020a006c7ed0019002e3f6800a801f1fb400744d98fda136226bc7ed09ad034e3f680d289fb1fb427e44f38fda13ca15dc7ed057513763f684dc80771fb401d403d8fda00f2151c7ed141501463f6805083bb077415143af851e0a240a483ae8f7f1fb4297800b001e003401b858e8f771fb426584c700a11ec6337867113411e9e08f810a8f471fb4099869103da090a203c7ed001e101a3cfc3c70796069a12ac6b10e6a09522adc55b0abe0e7c05a479987fa0352156c7ed05590d9e2568aec86cb1fb42d8836706ca11bc01d463b8d7618ea22dc7ed001e116a2fbc5f70c7d1e164d586bf139d1df604780d48ef7054459f47758b22162c10881a889ab1fb426884d500a11dae06c81528c3b1874357476588862baa3aec0b50aad1d6e000890a8d8700e436143b388ba10d21bbca2f0e361a8c34f847703fe0ecc1bb47598bba246a1c0c39907011d564a4856312951d4e4a4818911dd1d3e42d88ec8e9b012c271462980e218a23a5c94f0bc625223a1c5a10632113456d473f928202ac46840658fda002c032417182e225c425189928e772a6424a848b02420e8c27140ff81fe27f239cc7ed001a003c00587ba8e6f06244e04735842214be3f6852e8e3f05c455b40038d32000a313c6bd0e3d18963f6811d00a107d631280750c4d06062d281f4803b00740c04003846a000a1fbc3f716990af635e82bc8673111c19c40af80fe02ba062c6771611025604a80c48e672bac4934731944a1caa06bc09501ad1cae3f6800b001e003428047278fda) (ReplayFast.packedGroup 6 0x1ae44e2483f8b620caa409c06d00de01ac0fa41af835e1c423dac83f131d090e12189788d5b12b44bb464d89060a422f7c8930019099611582a504ca17ba0bcc8b10d5a19c40bc864c8ed319ac3b447038e06091a3b4c3f50832052c451889b0cbf000444785ca8a4f01d429346478cbe191a356c8b10d5a0c3c2cb8aff0b5616cc13382470e061cae39587538d721e1a395c87b12391c0e2e5838d0aca1b8e0018916848f26ec4aa89d913a6241c12389228c0b000c48e891911d624240cd8605058a29944f540b5816a01cc1de84068d5b22c433a8aff0b62033c194832b009a0e8c1fa86498c8e198a123c5e3048d12e65c98959097225b2121c9d1095a26a205bc24304d602da323c661092609fc45342958cea1b2414a434b878e0d2a2f3c94f000624722e5c94d0006246a2e2c3f90ed1051e0a7814685e70bcc4eb4147828e096a09fc50904b604fc2ae45bf843e07c22dbc11f114d16d633a848f0926146c57b45a9930e1eb446f456193121eb447041db8c8e076c31f455f92e2245455088da8a0f249c19b89328a0319845a288ac88531cac59185008067023c01943ef929227ac498436792fa248455088e6823b253c566891c81db19d407688230832147408e414b8916052c24942e9858a24a20a5c14b023905e626483f081db122c07682e882931c0c30285ff1379018e031867902f20ffc0a48305060e005445885cb001e2bfc33c8ae70b5a198c1e58366879b214c1974367850a1252180c22b06010d8e2db8328840b082c10281f086c3188457f435d8cc608c41178506829305440a44301845e063a177c22b06c10b96000895485af13140284257928225fc001890e84a704a4095824283730bb4177855e822713bc3b040639162214c45881b900c60e8c2768113065200545808aff04be16a42d641b980c60e8c27685ca80531b7c014417980c60e8c37183288227044c0a886ad0a2e146c12b8560822719d408983f500c605e4009830704a505e608983f50cea018c1d1832906ba06e416b867505b22bfc31085b502f20c0216bc14915ee002c129c42909290526039814915ee12520dcc063022619d426583f500ea01c457b849515220422089c06307462a6408983f1065e004c1ff8363085206e433884c3092a05442df82d704a614ac03a825f05c9094e21c866304a609c41f742d78b7e0544261867107fe172c17282290bcd06e603183a3065e0fc40898a99058217140dc81510b96003c42983668373018c1d18a99022620dc1f8832f1152214c2e2849713aa005416088650f3e06e43418aff100616d451780690d4217f41e68595001e0b5c0d445cb8426083c45245c5802610a41ff8675092a16fe0a886ad0a36158639388a4885304840a4810886c30ab412142e987ea122c24780cf023a21f2163c6791052026c24542638cf210042e54095887a10d4230809483eb18ac39541b9915e27520c8c2ef058d02ce4a18003122102c6324841880c70644031867910460a1437d409b95ee0c1c037406380c619c41744063832207d4031809b10e6171417285a900ea083c0dc80b10a06095c45884650b2a09bc2b083610b8502c60fa85c505ca01d41fa852b11622bf413182e500ea14ac160830f016209bc2e140b188b2228c272879f0b2e16cc05880690b7e10a2058c0b308321df4058881b08711c562d98afe8b8b097c45845bf80021d4c485458992be26cc47d89a30e2a26d2246c66b080f0fd412d811d0831098e1ae83211432023c036425786ba095a120c94f0e0e24720fac073048106e604d819107ea0b0403a80710426083c57b825b023a10641b181f50372119422a85bf04ae16520dcc3f515ee096c08e84190cd6228c1b180f70b8a275443482630372254212bc305069106e64db85650372246a0fac19107ea01c408e841906c60814107821300ea07d4246839d080e0ca20fac28110dd026e0c883f500c619d4411814903ea146c356872704ae026c203c3051149026e036809b0cc50a061b0839d07d507d60c886751046052408e83f509160e5c183887d065106460fa81910cf216220d9c5070a51064645481f515320a040898063080e06cc0c888590c23003c1e585bb95fe16b62d983008323101c33c822d0c22064225cc44d1305064619585b10b5a100425c81908b5b08b437c41b38cf22a64414848b07fe0cac0d98076880f16b454c82810582101c33c85ba880f0d9c00584068b7720a424583ff0f6916b633c8a99050216ec12bc00f001622120fac063115207d42d682568c9b1b5c34745e78bce16d457f45e791161adc04145ad85de0b9c34b425795320a0408982c104ae0b942f385ad090e122c12f83668bcf20dc54c849304b60ffc1fc8401065614a41b1856083eb19c40fa4257953216ec2d682568b77146c245848787fe1004037425790ea096c007800b0e4e1ab403b859515f507d6454883702262a64187867510be0524243887706c616b41e682570b6e16c40fa42578cba121c21a814904ae15842f345ad801e002c409832c84af19d417285ad116e0f34326855704ae16ea45bc62f10dd217e45486751532096c0a882e500c6097c42f48b580020e32447c5651291217e33a815105820d9c007800b0f6916ee33a85bb111d0d9e272850513ae217c3518815100a25ec4db89c913aa0d9c4d548af93ae))))) (q (q (q (ReplayFast.packedGroup 6 0xe922dec9b51366268c42a8985164a189a2ddc6bb000116d600980d485d30ba44a0458992c6182c4b5455590d626ea2a9c98913fa23822a0c92f125224241ba88ce8a5301341d3848c8257100409544c5873212521d2c00d001e01da0a5c6ad139504ce26483f50ce21a4c34782b102660e941cd814b0591002600488168923041c037420b84160a2a246c48b15621242066c00f019911f615482d105f501fe1fa841680f701fc03d8540863b17b418e412b846204aa22dc00b08b511ee15086328827271c4d38b970c7d0fde25b84b50e0109e614c827886ff0aa416bc22d100d0ace3dd8a96850b146c30e4259850a0dfc24a4229856613720dbc7e30d4105e61ff848f091604041be80508257041c41480e7051612543dd80b302560e642714165854e2c8443741178cc20a42084c22d0b9102ce26082d681630dfc0074063809e1d32014c59701620e8c0148aff116216c42d585b3022e13b426484bf0fd2018c33a867904ce02cc03489cb13a217fc1144063916200a403181b715fe22c42d880b10746045c26583f5019e00a424a81650652004c084807100e6005427687e9097e13240bc4229914600041728953127e12344a341798b56228c2d985b10c5616b412c82290ea9059657f88b101620e8c08b83f50b62033c01484950652005425f84c90f76105427685b30b56125c031830f0b2e2b9c0b281790f3e16b41b18621114601a41e686830f0d0f36404880b0fb61fdc0c6858886c70ffc007810509290bbe277896c805b13142aa8553005a0142156c6790cc21204073428792e20f744ab428191e6066c49441e380e618a20bcc2ef0456078c156402981620e8c45880290799045e2d8832e816b260c48a811711b500a605a88b1016211f41d180630826105426484bf02f200a428b851911460d8c009863d07ed05e635b85b10b560ca408d88a2805302c425f87bb099622c405a86b708fe11f41d1806300520a04138826f0102170c1908179072e0aa40f082fa850322941b14029816212fc26487bb016a1adc45888a30a4e089432b82810c5e00a205ac8b110a602d405883a3065d02d614385170a0602c423f847d08f6018c20987bb0a520c840bc80e7016a08c40d945298162104c45882870a3211ec1d184ed065210e4009863c872f0aa4146432d8aca25ca143c28700c622c4058847d07462bfc2d883290d96046a143c8b101620e8c14384c907990c8e36b8082850f21cc45880b108fa0e8c03183970a4e0a1c196832f09c600542de85b1009621e40e784bb0b750a1e1cb852701620e8c2768873116211f423d85970f760c8c00a832115fe16cc45385ad0c2208a4143448d92861d2c40844758cce0bea191c0b108fe11f40318322872f22c405883a3097e0f32191c179016a039c1188528860f083410485948237146c28e87c5001d03b634f89d6816b08bc0e5829081630e5c009801507fe0c1c18288b101da02c4245825b058e2c0405a811b10a619d443b807300e2051c3c3862b0b8a1c5412cc5970b8602cc12c85ac8237046c41b823e816b2c0418383ff091619d400a82c70026046c1828321064602d438a85c3091a01cc038862b0b5a09643b440b588ca02d42ac424791522482076c6710d2a124c13f8663050611d2058c39711620ffc00980630162091c28d851d001e214c2da8889009a19d419780ed0cca1d4a123c0b110e622c418787150b2e1704133872b048d17062cb82670e0516ee2cb88a30b76179c2d882590b81179e3c3825901650a1e3aa80b38f3e228c17280010166172c2f3893f050e251a453c3cb0c5509962828509001d02c64398397060e0ffc031867904fe02c413286b71146146c45348ad93461afc4da48a992d225f448289b9135a06044734265872e0c1c1ff867904fe22c403182650a361b2c453c00f0ea71f1457f426581620e5c1ff867910e6139445882650e2a1e7c18785970cc608ac03482190ea61e1a3ebc92f095a24a23a9c753031a1f5c4ff8a2f10162acc34186ad8d5a269a3a9c9b310aa2b92308cae70b770c1400a85ba84cb0e5c18383ff0cf2124c080827f10e622c4182801504ca2b9c30840b190e622c40318295016201a43a9821881630e5c1ff83070cf2018c45882950a06124c0808873016106360c68b6884cb0c14190832300a21c540b2c1c90b86198c141830103e2081c101859481631c5403480b102c906362b284bd11fd059600a801302ca08ac15282650512078c0c6416589ca2bfc2d8866b065e1b84187882702ca229c2b2844392c623fc4c4891b12ee2384221805a914f26cc4b989b5122e237444d8ab313ee2a82058c01308ca02c2452c6750a361474358861f001d110e221844511a5226e4af897308a22372447c90f031223ca156c2ad051116fe15381c90b7d195e1de83cb0cad090e48e89a9131625e41218937033e238a42cc56b13490e5e42c81790cf20e5c4478a050cc5224e36380c4911f05e433c8859072e1e5c445c4930506198a3e0c93513120874470439790b205e433c806311160b1c1cb822f0f81222e33c879704fe222c1178b210512073400683c707962292445c79704c622121cbc6790916123c1cb810100a121f6082829090f72acc2ff87f090eb0f1c1e585948bdf08bc2f781a5001921be0e5817a90cb08bc409485991620fd442c485f937e) (ReplayFast.packedGroup 6 0x16f43418803079a28bc1f686a10d460c641778048878b1a0c40488030f4a28bc204831907d90f0e036822f078612ec2408351845e19e426684dd056a09660e5828e80db0e7c03a806315fe0b3c03683c50eaa0f042d6406d80c60e7c243806d0cf21254083835080db121c33c806d0786096403743d1898a1fe21cfc06315fe0b4c16881f487330ffc200881285470ffc2008034841f1cd439382a30b1904ae109862a822f083c2ca406d880208c41e140638cf22bfc03685ab022e0fe4424878500c5045e036822902562bfc2d58679022e18641e4858b06860eec0378b210dbe0bd432c4117845204ac57f85ab0cf2018c1178a93001a0414145825f04e20bdc3b540638dbe08a40958aff0b5600d41ff809500c60f4439a800f067a088c30d8084806b00d401b8590812b19e4245848f020a1cd4184803680db19e403683f90f0a0252089c9a7138e1d0c4d9409595fe07a4036867902560fe439d8399012901b633c8aff03d204ac036811306a208bc1cf83c90b6616c4280811705150e7e00a83f103d22c840d082a9073e140419f83648a03228c152806886a32bfc24388130e760a1e1a189e4822701b457f81e90256228c33c8113002a08bc14385b30b6201a41a482a50efe0a24106862a850f08bc57f867906a1045e240866282272bfc0f48679025601b43cf84971146204c1ff80b1022616cc2d884b900d21e1c2de8683100620341e68a2f0fa20fb418c896d12e225e4143840a82271e7c451862f06620cf425c80690c6e05e2058c22b0cc501b633c8aff0bf612ec451806d00e601d405888130bea045c12d81010a0216c439881a70bfa0c3c089897f135e213c40341138f3e044c31bca230c4f15942de4113934e26244e5814b0225140625d85f5075a228c034832b034e16cc1528b210512072c02883a9077e0eec2ca42a58f0e16f43cf8293054a1cdc40183cd145e0fb418c896d12e225e4313897687db25644ae89650c4e258a0d3c3c916420aa41d483bf1685045e03a8679078a1d541bd83c1034e16cc15480990b2901b62fd867915fe01b433083ff1026045c2d887810c5614041068289054a0a9c1378192822f12ec2fa806d07fe17ec1f68349022d138e3eb85408603216c4c7893b11ce0874490417982f225da036c67915fe122c247810503ea01b40d1c3ad0cc505e64d389890c6e272a036c06d097619e40bc8309054e068c14483010bea16fa25dc6d70e450e66031881310360c341cc84e309760c1c0e74095891e198c573822f10360252407c97f135e201e4e989cd107a27623f1cae312c502c603a807307fe02c424547c792fe25ac491890711d21c0c4dd43518cc61e0424083510c5518be2c8858b042218aa0d1c5b30346164208bc67915fe0eb4409832b0cc61dfc315811700da1404080848905120ea43174429901e10a23dcc62b0b59012602489ae8f4715944e347818cf216340d2817710fa1efa3bfc6790b2a10a40bb887c8ed315944d147438e86258a39ac5910e6a162a3aac3c50782162a1e4c58d079216422c4c58912c1167633c859c8bb3176442f459f8eda27f22cec2310b390bc61f285050cb2089417880b30ab916662cc859f12bd110e22189b28d1b1b7411280b305f215721b7c5050a120dba2cfc59f1361035e06b829088b725f44dc89691242241438188e686df04f422d83a50d1a1234381836e8ea702cc0bc41178cf201b408b848e8e9b25fc4c8893d12460874474406d8bf607340e4817900d9087e10f847c836f1ae40db44cf8daa130c391411d907204720d9c84d110e22f44f94077908a220445c89f2806306cc23087c700621e5403b87b90efe06043c043d18cf201cc038810500d60d8c0e78399072d07a636b81e88417082c14742298da608a41e884cf09e51cde34386850296177442a436986d2255c22788d286d3113422988d482cf0dac1b4839d02cd18464bf8611135d0e0624a8381091d07ae0f581928a6b2b44343452f85aa1b2c0f4c1e90e450b7e483873711d10426138847080cb14bc00780650a6a042416f40e781ce073a257c4af02b3056429d42298cf21a3c11486908bef0b8444182e3001e17da3a5c0bf10e1021632c80850ca51cae08888e88e4323a43d6893c8c3f0b6c30f448d8016003c246461f8d8e187c358468d8016003c0068794891b00343e34233802600541194083891a020a07dc6bb01f5171e14d85c680331b5400c43ad846221920f2c15103c907a60f485b882f319e40bc412b8cf204aa07dc3ad01f503861d680e0879b29041e643b18d7e0ec22afc8470abd18de35d86368033119400c4165845e0592016c4c10059079603881e483d31a340f44715809e1e8a071c22b01c50d8e33c8362823719d408d470388a2016a2dbc6bb0e4104be338812e850b19d4142407f899201fa20ac3c71131009e20a802685070a0c2db458183de16022d4c5a91265184630889ba8d2b25c435d897e8ccb25b432bc847166918f65668a83022103fe05580fe863f211c18f855e8c6725cc4878979105a23ca317c1eb00a118a61d3839f0cb5167e2cf88fa83db07b4348448d955a130c3388af9057628241d0813f09191846491896b120e060447445f7801601da2f3c31912c9176635c85d887df0fbc4dd45c987ea12fc23284168b8b17dc34145c192e21afc4bc43a58016)) (q (ReplayFast.packedGroup 6 0x1474007407f825e01fa036c3f5099204cc349812f024e1072032c6cb0cea147429f40218daa19b200bc6790062005c28e81c2802f00c457f80170b561b1c44982850c2e1efa00bc0310cf22bfc36582d50a5e070c55387c5052a046c27285170a361a2c3e98065019a1234006800b002e00843cd8739088212b435f8ad3101220343d2878d0fa210341c98ac30a76027c09e879502aa11bc07a406b85c21f12031c16d074900de1708883001e002c3cd85650bed00d650482628063018c272867915fe00dc2d582290dbe05cc13380310a1214640828151006a19841518a4704be1dec1488781087e09c417a8293055205dc2fe84710e9a02cc2c883e70662196c2e9817900d602c443f406b80da159442a403595fe19e401b803100e2018c2848519020a05441378ae7006a1e1403540b3860225f2058c6950d76260c497821d11b501ae038806b0462039a01ac6df0b5600540d48591067a0424523403195fe018c01b85ab02e61b7c01a852b01620fe401840b195260032018caff006e16ac36f806302e61cd401a852b068209bc1a2820f04ce04640be8030806b05cc058800d006902c630d822314e22cac2a7847c80db2b2434f403780c600dc0a881050a3201c433c8aff0162039c330806c816301c4039862b002a08bc1b181c50f0101b657f8063006e05440f481450a321424038867900da16cc2d8850104ee11d40f081ce80db018c01b85190cf22bfc0388151020a039c1d681e900e61424451862f067a0c2425c827f163a125c3cf80690f0e0f142de403780c62bfc01b81e909760b3c168847f03ea229c1a883c70b5a05ca01bc0630cf22bfc01b85b30b6201b433083ff08020fe4241881302ca21d428281770a020a3a036c6790f0a2bfc33c80b1006e17d4014879f0b6216cc03184e50166228c034878700da0eb4409810702c614540fa810104160cc414987371012200c1e68791145e044c34f8ab30342179c58c4101822e04020b1c069114614ac29382a510ea0b5c0d4406d80260a1c007806d103614aa059caff006e16cc33c80b1031e17d42d880630a0614140fa82d10b7e02cc409834902030c1c2ce40b381662bfc031850503ea0b4437085030cf202c401b85f500521e7c2d885b30b2e139403683090926040402883a90a9e1be4141827105f6072422d821508861f1c35c887a80db0b4433c8307061a12141be8396806f018c33c8aff02e607d4107806d006e1984326403795fe018c0b9820f03ea01b433c80b1006e08bc2f7828904de07aa01bcaff00c605cc10781f500da167403e8735006e058c18486e1034e0bec2a5866c834f19e415484c1111505f6036859c82e70f1c1e5858a8227044c4bb4165801a0734148820f042616c4095c3491645045e095811682c714ac40d8734823314ac3fd873481cf039c14840358a120994005803480fb081c101858c80df15242a6866c80db0824106858c80c7018c57f806d00de16ac36e861907ca1a3432c406f95fe018c03684cf08e601bc00a822107f209bc0b285b1107e17d40b982c1059e09c40d3828d04ce17d43cf845b03921f1c35c807d0bfe110a03ec2a90b2e14b40db86a1102e205440c87db0ede20143fb88a10c7e190403e8119079e0e3c10a81d9047e058c02881cb03e205f412c8531040a094212cc985126227f446e41c9839224720d3c22f0cf213040598481055209620b9c173051a0aa41454173855a02ca0b2c6e1045e005433c8aff079219b40b9817708d60cac2fa816505ce0bac0f8828f01660404146805082cb0f240b987550cf2059405981a6851b0dec1f1428b845e19e4144828b0396040424483e300a108863ef806e839325e40ddc9b511c62404381896483470d1c1d9406f95fe19e4036848700c6133c03785f500520a1c0d1406f80c62bfc33c806d090e01d41e4875509161254260810700de0d0c186858b077e06ec57381a883770cbc23581bb06d502564bf872b132101b6031867915fe07242d586dd00da00541178a93001a04141c083f90cda11ac1a4859102ee0a3c173829080db2bfc03181c90dba16ac151806d006a02543a984c105520894110800f05a628b458942218dba16ac1108a710aa219b20e4c0630cf22bfc0e48015051a0fe4370826f067e16c41a483630bde099c0f5831e86c708bc00a801100e20b4c315877e867f18bc336846b06910c7e117817302ea16540958288851b1f7c0e442058aca1f8a0e4caff0732018c2678aff063e17d42d98679016201b40c788130ea6013c2df82a703ea04141bf806d102616cc33c80b1031e133c2fa8495091e0c2405987b903920814146431f80c6133c33c8aff054618bc058806d006e025418480b306c617d42df826f031d0bbe4b285ff12c5068603389ba829715944b1406d8cf2041c1e885fa80c72bfc03685ab00c6068400a8a93029601cc30c88490e62162c3f686df05d619620d0caff00da16ac33c82a3029618643aa858b092a0d0c248414b80da018c57f85ab05a6083a036c39f00c60b0457f806d07860b3c1f683f9034216cc2d882670295068657f83f9114601d403983c90342099c0a5833f0e6217f41df8365061e09c418f414b914601a417787870c4e052a18fc847101e211c3da86a1102e1e943c6836709c6157c18f84ef0cc90fb63ef806c85df1e7c45180690f0e) (q (ReplayFast.packedGroup 6 0x34c21f86730ce219bc137809504be060458e812501a2016c16281591346245c4d981c305c220743d08a2f0e3629b4353415996ce1bd405ec703031202f44ae4125932a256c47b891311b21c0c4b7411b81a600243378267023609bc3e3411b84de099c069844300ba034c004867104ce04bc36984430cda10fc339805b04be046c0ac81251261056618180bf0ee21c4c2b283d3132904be1518910824b242447687031251016e4858941129223bc02d893e81a7099c00486d307b219b422f843f0ce619c4337826f024a1ec449189bb135e23a448380d312fd04964c0825f0fca1bd40908565134625cc49888dd0386067a090c935129a0dec47040d3831202f204ac45d0b261842004c15909e61b4c53581590da60024325809505d61ac204ac009044e2bfc0ac85f309fa137406984d90012192c24b86d304ce030c4c0825f05d609c40f487e5008e04844dd89af012a25fa090c0d10f5a1ebc3db8a350ee61bd408882e9025d034e0ac80090c9e192c2798125024217cc26e85f10da62c14336825f04de088c1758aff151a034c20a858a81a7034c1c18b3b0016054c217858a801309bc57f825f0011025616f89228013099c369866d02b213cc09281210be6136426e84fd0b02125c10882fb05820254210845f0b2608c42fe8009134e08ce2b28a8a8013184458e8233122e0b8450180090d4d08ce5b48b67031227040604181921224c4476892f1096249c0c08928846321240424095887e11c404a865906be2aa204ac2c10bfa185c4c080950d4e205c3d2876f0a8209642b28552842319b421f846115e603c4119866104221e141188775110a0cc41a180850bfa185c15289810a46054c16080690617287c3f2423384660054331830b0ee908ce1b3866308061dd2108c23306ce1f242c582110de1011602289948747242449887ff11d90566369868f0d220aec36982f50c51037624c853b02b220ac433889f0eda205435182c103d2248407d87a5081a0374126422f88be16c41a0856f079608ba1cfc6770d961b6a1ccc90111e223ec46588f311ee241447f831908a220821cac55b009a04943ae438b8a6e29ec1c5832e871f1acc1c5c2dd00150e0647f85dd11f50dfe479888f15c1024604888d4822f14ec08b853882c71a4c0b1869086f702fc3d68abf17190a0e22e812882cf0a0c0b38435087601cc3cc436b8a220daa19ec66f0d821acc19e86b086e72afc0ec436b8a26002a1b3c3490fda29f204ac0951245077e0ef868286c71c0c4b8435187fa0fec442434b8d5e1ac406281510015043e211842709ce210a02fc44d0f9e1f343d288050eae017c5838a510c261c241b984791172043a19fc56313290cf61e581e302c900de53d832f05c600da197ca7b0d661f14290800a86571f4443643278d7613a43b0431f8bb62a0c1b6430d893a077c58f4301834a2d142c6422f887208bc21a42ed91d217fc47042e78d062762170c9bb134613a44ca42d78a622112167c58d079218aa164c40107fe2212158c2a905a60bea156c46d142d02564c8809513f61c82152c61b0c32002a151c8d711ea25644b6870313090a56368853681c313a459981ff01c10a3e55f83d2851b0edc50e83d285171c6c40142878a42147c00541ff8d3e07fc351426987ba1afc24e85c482eb143432e86c908ba068c1d9866d0ab6161c17686b482531b24336402188ba0082048c31911a5019636b82b10ce61a4c048806500c6038e264803081230ac433986910d260e9c11580110252014407180910e2904a6025812904d1019615886730d221a4c1d3822b075e079c26c805100ca04a40ba8268850b11641a085b1155e0a0e1ed816684cb12644368585160d03f635f85e3163d02f624c89c0811703f405e80a101161c2c3b340eb8e5a1c4c075842502aa13942ad426387a613dc5c841c588ce0712129c41b07462bf2128c97f095a276202fc05f081108fe0a5895e845f10cc0a78734845322cc03188c684431a0c4ef84bc83bb076446e40fb8f7a202440b847708f203ec0ee421b802a1f22109c5dd134d082e0d4858e84132d2449d420791222762102c995133e17744cc405f80be25a20fac07d14e10186030832700e61df20eec6830d0e0e2c087c10f03b907ce33c8a9683e30fcc21c8435029e07c2030c45907e6018450741f18efa035420c801309b60ca2047c3f30836008c0478013141e0d2c21c41d9817e11241da41d78156114420741cb88ca0082080c2310201071636f8a6682b3127c0ac41c392e6265424c89a2834f05c44cf89ad093225f20bec36912ba114446d417983420fba0b6c955128624944a3870f11a105a640b86a282cb1494031852a82c70e9c26f415782d207cc0eb819d072a086a09ec9250dfe2422058c0b1132104ce00b838c825f20bc12441278c461aba061c43f16da12e205bc6331281019612980b680c722c403288b10d962bfc09380630cea29e4005400d85360fdc2e3400b80160032007c97113ce268a006c00f001902c627880c280c7049c058851d0a36002c006c00d00c5049e33a88b115fe1b2c29b411b8aca257a08cc49507820c241c0411782ae0f52089c3f5091e0984164410382060e02084c4130aca26d44af8aa513450406117888481eb27244db85dd13a903363338029025e17d2059c9a312be21b446e40b18a36) (ReplayFast.packedGroup 6 0x26cc2f08845110202ac1ba87a10f5628d451786fd0f9a08ec3408299071a083c00b820701c20812140c02b10aa09744348267045e084c36f867d04e22a7c11082650502067a015c86915fe16ac01542b789a22bf215ac06304ce005c13788b4850313bc1a78063040d00ae140827103da088412e886904ce08bc132867d00560e341078017040e081425183350547097c104402b8cfa099422289b30bbe178445c88451102032414c8205117e2af4031875f0ec619fc25b82070dda18341a9802a85170b743fe42818cfa296407a427d854a002c11186528427084c4d1407780ee26cc2f681b280ef17842ee807684f71084277821310a109964c485dd130909764bb85dd12e509464b185dd12bd08c603189d8845f1d6448b422191c2177446e421f86d61ad210bcb430ca1083e367861705aa2a9a105c6d507ad07f622f8a9f06821b840b3826f007507be2328a1683db119452b41eb88161a7410840fd89ce128c35f825d01f9061e2d085e5030e2b8a0e8c4f50bd10736052823c828f115431a8503097e051c20341af8ba2180c30081ae8393134426a85450a8e087a0e3c6c10cde1ac20bdc42102f50696004833c8187030c4ee410b85920b1a083c1071109024e0498884813b02744424087810e2212009c01302150046008810a81ab004406a417d86d205f44b8419b8b8225f206cc9130e0e251204bc09701b105ee2d48507084a0cdc05f88d282ef1564334855c82db20d44ba413f84a226ba095c6ff0c76243a08dc1fd042e1fc2081c49d064d00de33b803681ef16c405a40e382a2083a04dc3f50f76105c20c8823064a1892036c2a50b1d008e1fa806d092a026c01140b5845e29da036c401002601cc081403180ea082a007c267001e130c004806d04de018c018821900d2020c32f400f84e2003a041c6bd0f1101fe0318068801f003c200800900da018c018867106461b5c586869305762824324400f801201b457f8063006219c403f83230dae09bc5868693056e191c14981eb0772198c1ff888501c616c43e38083001e0e32041c6710cc60ffc1dc808306de14145a2812a801f00240e480010d7a25c400780b481c700240368aff0ce201fc031803106462c34323866307fe221436b869305760e841dc82b904de0adc0f5829304be19b4180843f03a205ec0ca80e30c5e002c198813f02da0004034811b0fca05dc07b825b09ca0c2c09081938aca068208dc2c50d36046c498417784f61de43b1876f04920e8a071c07302e614a203fc323001219c41cd85f903de1b5c349406d80da1b5c255406d899212ea01ac06301c6005c03f869308d20ad401a806c824f262447083730aa503ee3598a79024e0b8c00540dd889a2baa02fc5a70632017a059c27100b5017e2f1822080b70fcc0bc805b11b625c44ae891504de017a02dc23100d20fcc58e83f916a60fe41f9823100b603740bc849909d209bc0cd8a350f9a06ec35e8ac5029602ca06ec91d119a244c487890d124613a435e8265122d016e12f805a80bf23e438189a280b70fcc0bc800904de091c11887c701ba10fc1fc81a7024a016c44f88671056233448a890f121a21fc48b84e900022c1c02f87a5095e03ea02dc3f904de0fcc0928179001208c40d3805b07f209bc1f9812502f2002412382310f8e037421581a707fa0fec1a886610cba064c0f685ab109210a42c882d302ee2c84148829301ee069435d84e90e6e0a2c23c41a591b6257447c83631345064e1fc826f07e604940bc8009048e069c118857d104a15f42cc81930f8d037613786df02f20fe41f98009034e08c412f866d148e165c3e38247024a07b406e81cd03271aec2748193102e1e943a4819b11aa255c140837f12e5066e1b483750812024446e419383da1f1c0e3869e81bb049412381a7119a2454487890d121221fc47589170326113c2748b070002066c51a805f01b9016e12387c7034a0a644a088d102fa016a0f6c18112e9073636f8a471049071e3e385890aaa182c5a088ff0e0623820d2c193034a000439f8534834b1aec34a88db128e05f4064419390fe1d6a0bcca5916021174370826f04be29641fe81790b86064c0d2850b0545069617483510cc2197400581a502f60c1c0e3843109ae156c17b827c832719740c981eb03d905e622e86e105d209bc52c825f04620fcc1fc83fd06a2198432e85c30f8e116c0e6850b02f107361f9845b0f8e0ff41fc83510cc219741518179801607340bc82e10d7225e20bcc79f08b60e6409280b70bb60b7c4018a2f071a05e42b2882d12350ba603981610a1e156a170c6b905bf266c4b288e3123a253c22880c8839b073416882910f4e0a22151c0730545050e0a1855a857b147c30e4227844e269a151c34701aa10ea118c65d0d960e2c57f422792ee23844cc881d123508462d388150f1e0f7415e862c8033002400c41f1938e1af44d341d791ee13dc48341c391960c640eb41819362258448c88fd0e06237a0acc435087207c40a7877d0835034e2b188de812b24244768929119e1c0c493400996020024338866f0da619b404a845908ca2604234843f0ce6097c069815912922614498837b11b9056600486730da619b421f809508b211a4338866f08ca260412f80d302371f942b28120812b09c404a40d38cde01a204ac2670da60024336811b08ba)))) (q (q (ReplayFast.packedGroup 6 0xfcc1388011011e172420b8857068e0d14269871d0066024c1748a0f0cc6002c0e4867a80d7037c577405187e611741d984390a1e00ae3be85b50652106a009c05109aa155c1ce841680232bfc364801100d6004c354802b0c2e188c31080c680d700ac00980110d922bfc30b86230c4203ec1b5800b00e6050a009c267002500ae00888530251004e57f825f0056065c009402b802600ac00881290b662d9a015c01300562dac36483d70022285c28681750d5d00ae37a802b0d9201ac3378adf052a0daa035c2c1084201ac1c680130f0e1594400875f13de09c42a9402b80260044364821f0d6a071c03a850d142e0f5c37a8b6b002601ac1c680110d922dfc05f87870aca20044b187670072112c075401380221b240318995117222044228267122e02344d9809d00262a9c35a81c7071a14344dc8299130a00ac138825f04de237449888fb017e022c57f8a1707ae257c01c844b01d615c42b9880d0ece1bbc34486d900f2129c3824013811a004c3648011013a1aa457f8a1707ae188c063c55b02c2002a04ec08d13661b2403a821f0c420802046c2db05ba002c1b0808d05b60dac16e800b05aa0e3416c82c104ce245c00886c915e20afc4dc879f053209c40dc81910776125c21a8689018e0962046c2db05ba002c1b5801107ca06e2009c0fb15fd0046133801105b2004c57f801108ba1194235846d0d9202743f2843f0cd606ac5b2808c813b11b4068408d86aa0b0405f89fd0ee21c4c3d6842709ca0cc453c82dd0e69004e0358afe80231174232846b08da10fc3648063011a04b433b806b154e036435981e306d614442a1820d01ae048c11582910512047c0098011013a198a091c6770d6613940bd87af146a1fcc0b681f907c214cc522812315ea0a4c18c821d124d05b60bd87af146a1fcc031816d036214cc08884a3067d035e33b822d01ae09520b6c67d00c624644ba88df02da04443d0874504be05ea096c267025a1194235846d03570e3421f8063035609bc102c8eb11ee23cc06488ca8357018c09e81ab024a0cb40bcc565122e032446e414792b624344ab80c911a504f64cc897711c2032448d412d95fe2d9407dc6c901f504ae2b5898681b31b2433b889301b103ee3e280d986d61aca046c45d131214b4119406b8d9219dc07d806b06d5007634c81f9122e247447585a30bc6227c433882b04ea081418e868510720a74095891f04be04f416280010dc209c45b688cd121a05e42cd8a35003a243c0068451063204b200ec7d9092e09d42c18afd061e033c04f85690ace15ec0a380d9094e03e400e80bb011904ae48b85e3123e116422e812b1229081634c8205123e11740004205923e201434c81f904be242416280010dc22db4059859a84071a6400041a78f4a04b620780a3049d03fe2e6830c81eb00a42e440e180ee2bfa062c61f057a15d4005407790d219f407a85ab018a185c10380770cfe1a0435d821303de099c138825d045e088455e830680ef19f407a82810cfa0b8c07a8267045e01dc40b876304de0e0407f825d153a038207fc8690cfa03d40f7821305c6031430b8207054a16ac13386df038a0ae45278a47071a099421f827b043501de03b867d05c6082443480c50c2e081c2fe80f50b5627ac34f838d002e1b7c0f78a4f04f6099203bc67d05c6082443480c50c2e081c152812d0bfa03d42d582e1040a099c36f822f04a2088407f8809102e1a7c35084a909f20b2c1328077149e11ec12e40ff8cfa03d443486df0b560b8c104878d01fe07bc527821303b2099207fc7630f4a19f407a8267045e0b8c12e80e10156128c56385790821031633e80f510d21b7c33e80c510d203d42d585d30ca20f3c07f838d0406069c128c67d04e203d210bc469148d069e33e820701ea0a0c110867d01ea069c1378216834f084c35d867d05c6082407a8a9f16de099412e82b5034e09ec0cf4217842621a433e80f50b560b8c12884530546081400b8a4f04ca09ec10b42a390d219f407a85ab05c608242db87cf0f4a1e3440e81d905460972101c67d01ea03fc1c688690b56174c32881ef04ce0fa412e8017045e0944102820304421144055836d0f561bf456385770055080e33e80f5055a21a207fc67d01ea0b8c10480c5040e0b141018213050219f407a886904ce08bc14c81ef04ba16ac171820901fe0c1e50a8264818b21a433e80f50b56174c3638651018a084c183820307190c1e363867701f60ef41a542038cfa03d4101828384ce08ba062c8690cfa03d42d58063040a07bc1338283018a09741178265071a128c14c82ad157a0882062c6cd0cee03141b586ae860319e408289ec85c719f412f80f485c317ac2ef89b2858f0f1c1e0848a8517146428a800a840714b413882210516080c57f42a3949e0992145c67d04de08d429682b8840721a436382130cfa018c10285d30b56185c32886530b161634101833107760654005828b04ca11242738b2905450a2e40f828a8573084c2dd820684fb2b04419421790d21b7c2d585d304360a9410b827c843719f4434820f040e082413280bf0b5601cc15c801504360d240ca858b049a17f43b788170fa90ae6038867d041221a42d581a90eea163419885fd169628743ea40e181c20a06138822081c300ac109825d0cfa08241408251089a21a41338855045e) (q (ReplayFast.packedGroup 6 0x1443f2826f00ee00bc0288aff0bfa21a4019804900c60e7c365826713260e345b780c315e624544b880c911b500ce12f821900ee1afc33e802f00a22bfc03380330bfa023403189cd127a027413385f501260b9204ec06310ba225c2398229027e005c173897f109e0b94404880b04d61e943c687e711d2103405885730b9a173c05181ae811b086403b86bf005e014457f80670bfa023404e89cd073e1b2c133838d16de030c579813c811b26841cf86cb04ce0e345b78af3122605c44b7863d11b101de2fe803315fe01443c3808d15e2071c0a8817302c900be137827101a208fc028821900ce00bc47f890711f223ec47a85d500c6097c03b88f7120a027627386bf01fd00be017805f84ce1bd2017ca4115fe15f410c806700be26ec4d189b300c6097c03b84530c0618044ca802f1371017e12f80670f12017c034807780a202743f2405f8f3e0864033807708e61e1c2b2805e80ef01dc118899e80ef17f4231838d073e2e72028c067006601dc52786cb00a101de0548aff04e200cc12f81fd04de2904133857d0432019c2fe807f02fa01a40928077073e091c1c68205028e04f43018601005e236c46e8463119900be017876881532bfc138803304be07f4137826700ce00440f681a112d623a44bf89230e06241a046c06700d101de33786c115e2071c53d80e280cf0864138826700ee2c642ff869905da019c4e5808b027202ac04684a31332005c1c6879f0e0d023634c8139011a01dc58c85ff05da019c4e5808b0f3e0684341818910121d8c563408d8bfe09bc47f40778bfe01dc4d3803303d901de34c85ff00ce272c04586070c12099c09c808d0f9a1f2c4028a2f166e039403b8683096206cc599857e80ef17fc03389cb00ee0522046c1490bfe019c4e5808b0d320bb40468b19089e099c09c80ab00ee0c7c38381331331023634c826702720bb429685ff00ce272c045884d110e18240a4857d006617f413788ff007617d43cf81a1031220b4375838d05420a7c0468963050a097c4c484ef0892045c44a809388ce0fd433c8785031e026c2df81a90b1902362d185ff117a213444386070c120ec427a869d09de08440d987d9100a0bfa033c00f015217fc0a4869900661b5c133825f0cda09bc1388139087e23fc176808d1632024c4c48a5903fa02f40334093926a13dc19a8121092e12ea046c0330dae097c49a86990cda10fc138800f0152072c52780491302262409382c103d20482019c08d0d3209c401982ed043100ce04681490066018400780a90b620bbc06d85ff01ae262427b844b04be2624138800f024207a406c87890582024a06bc061011a00cc0a485b100260fcc0f880d681b7023434c87a303410366339801881af11642d885b304e2097c13381590b960d14339835c8153266c2ff89988067023458c8699029206842d885b300c2003c06b80d9138e221c42688bd133223fc4b188e10632114401987d9146a061c20785670ad2028c3778409015212843824033811a05242d988ff0b62258c06b88e10072114434c81a10632271c2cb87470f1e0d6c1ab83310065036604686990325035e04682190bfe036c5be408d95fe01842fe805115e20234063c53d050d0236138806100a2023400887e50f1202762fe81c70582003c0498565132a2374498837304b1024e4cc81271269023e0ec8abf13f9023602880610bfa0b640e3406180c2018c0d0856515fe018403181a10f3e17d442985b30b2e271c4e589cd0c12181c04689a701ea2c645be8017071a258c18c808b00c6273447f88bd109a221c01c8451001a26241fc850307660cc41ab878f0fb2099c0c6400d88a20c643b284b5096e003440487db034e061c380400d801a0a6c38681a7170e13fc0b4408d80c2018c57f81a1139616cc42989630bea00a43cf857d0a5a2e5c04684970d5a0fd43358416811b271c03189cd0c12022c47f88bd110e1a0c40688050fa20234176845310da07440f5408d938e022c06e897707ea1a0c404876311fe09ac234891b0756106a030caff0f3e16cc4298061139623fc5be805f938e022c4d9899912c617f4133891b031220b41c6839f139a1824303808d0dd6269c150829f011e1a0c02f880912ee1e3412f8013126a262405f844b07a5023e4e3808b12c6129c25181b312ee097c009893513120b3405f844b0519023624e870909d20cac406408b8d7e1ae44d3801113990186030878680f7114c27383910935018657f85b316c6064c0088aff0f3e15f442985970aca17344ca895f136a22e444088ad13460c343008603163e0f7427584e710121bcc3c8878b02b6280a017c0390d7e0f7424e8ad3101220343c887d106b22324017829710da01ec17e8061067501e618c8451081101862758a1a80a32e740d0404d88ba0fec1d984390a1e16d2019c5fd0c722d7c2ca40138dc20fcc138845d00260ecc21c850f04be01443be82b68027293c013825f0025009e1f9845d0261004e22e8a4f0b2e099c1f982710022027c019830f060a009c2768061096601340278385104e16cc38e8013010e139417b86970f3e01a403c8a3b011626e435c89b4811706343f086fd0f061ae454d891c80f31e7c51d8787002201e445c8881108a245c4d981a106360a8434f88170ec615c40c2823c80f306343f086fd15361bd2019c45d04ce) (ReplayFast.packedGroup 6 0x9c406286cb006e00ec073826700a9031636586170192031416e82db0d5620c43fd80d50fe90156070838d0f1210141b480bb00c62d4c33e802f00aa2904134814681cf16c454f845f06821b1c0b340c189d203f205dc25f018203d45a980e70f1201a435d84ad01761e2403486bb095a03fc3d28809020103fe03487890d7613a434f84ad0b122c1c43540e78f1201a407a8b5309d2030435d84ad0afa03fc31880e71012200c3d28a2f0e3611dc07081071666040c2e680e4820f249c583893081ff01a427486bb095a03f601786f7020103d60348405002e0e343c486bb04ce03a6137800081cf1aec08040c195fe03043f58056818303e4137878900d21aec20284ad04ce09c4000838d002e2d4c07081011012200c3d28a2f044e03fc34f40bb902a2014080406581fa245a02dc1c311e100d622e88d680431e1c08d80bb04be0d5403286f501b22c74010814b04e20302010c0110ce61b5401a8b5304e201a402d898504de0082060c56511c209bc38188fe80b72374391849706690086004802f0ce6019413886d50042117402d85c30f0a07a417482c105a21fec07340bb8f0e046c138801100d200241c6800f005e2d4c00c82670182008422e825f00b6165c137891711ba257c4228931002623ec1628973113600e407380ab01d20cc405c80bb020e10dc188831709ca1a9c40b810d0ec603d456340e984961c9407440e788ba004403483b30872139405c8ad70d4d03063c3811b071a0064008800f16a609c4034825f11ba257c4c28931060602fc225828e8033099c0088069071a09c400480c10032004c269846504be197420c809f047e003c5b58565126a039c47040c1963609c4060814b04de1bd43818b6682371e1c08cc20b15fd043640a8757102e1e94252840d021a11e2024c0490025045e13e8b8c822b168c3d9878d0fee1f3c03d85e50665041e22886c3081d03263638617148e1ad42168830804f238c4d4898b126e24740ec80270f5d02b6101838c814b029405680c881f31e2407c87e4820b216407c812a81f7269c4c480f989de139c034806316a503ce0ae816481e31a44586816281df182408d40ed86062b041c340e7889602fc34c826f06061dc4396871301d21eb401c81d680eb01d433186f10791038e46e874b015326540ee8930813b01a40318994812f1c5c34884db057501ce08380a8807b10d41a3855a804b0fd414581190fd1008e07d8015013a041403883f50cf2018c169830101ce03b411681f30232125c264802502be0504011843d087e055401e826f0cd61dd457f403d911a2754080880d0fa226ac071853a804b0b4c1808679020a03b40f984c7072e009415981e100c6132403983f5092a2bdc24b80fb002a01c4073822d013a054c15880b90d6e03bc011809708ae19a401e86e504e616bc0df819513aa0404404876f049a24e2077c0f101de106a076c2d3060203ec00a810507ea03b4054841d082e03e402580f30c8903b6031867901f600540f2814509ca0b4c082807101ce0c0404e807307ea125c26487bb0996131c153839703ce078415886b7022e045437881bd04de09b437280b107d619542fe89d50202200c51780ec822f19a44584115828a018c0388aff116211d436f82ce8203038434140fb82021bea07cc01500e20fd433c87bb039e09fc13b837d0551038e4d5898d05e6139c031899c8193038c06440b5817e112c131403f80a601a2006c03f016a003203dc0b5007e01ea07ac03f016a0612075c0b5007e06d2072c0b5007e0dda057c0b5015d016605a805881c702d437340df816a00fc38840db807e02d438640d7816a00fc37940c9807e1c0203bc03f016a128c2f181df0d06200c517871b156601da05ac8810aca221a02bc5b104e2097c0fe405585be2742029c6b90431013649d87331261010e055845114c101061a2804c807f010402b804300aa00fc02981b30aca22e203ec6510ca616342c583e507d201f435281a8814302d405087c2816b02844e4402780c602844ce8805053202d424e8026816b26ac050c8050532009c0508011000e01fe44a856510c1001e003807e8143001c034408993161afc4c1402781c21a22003c007100a0a6410c86b91141001e06480bd03de119405a872f0fba0a6411a825f04de09c4508823b013e04540508801132a009c440874f161e0b140038278804f15b44d840078fba08ec044810d02fe027c5138805030a1bbc1c284a70ea21a242ef800703ee07ec124876f102e1a9c232811504be09c40228a590fd6009c01540a18fba0a6411d8a11144e02d4397880511da232c43188fd11ee2c3c16280a10ada09e40e9816b01f21b9c253873d0d1217ac0c540c98fba0a6406b89a30472062406440d7900a1aec07086fe819309bc47c40bd8fba0a64138826f017a0a6411d8a11046a20041b8888e817b25cc3ee8312816b230c3ee8a1104de070444e40b18642191420d40a9859219e408587970925028e13f81650915027633c84bf020a142454b4093808a23744988393130901de03b8478811b019c57f40778bc61a0c4018a2f10121e9434f86a303fe181c09a89e10eee01dc1c4831506f101de208808900b1019e37083d680a3238c49b837b131501262d883f3016900ae1f984590fd210e40a7802a80671b741ec402f80ce00bc0088068805f))) (q (ReplayFast.packedGroup 6 0x2bfa014c841000215ac0f84025804a01a4005860f00ce2dbc35b826f04ce02b2012c6cb16de2bfa011c00b071a008c012895d0022008412f827104ce01a41aa88d3121a0b14050859e804b002c012806716de1adc365826f04ce22d2012c02500222092012c1c504be002c133826f071a01a441280210bb21812011c25f04e20d54296842100160e34137823f004a003c36b8b6f00520b04162802280532d4c1aa8421024e023c02e4025838a0d54005838d0a5a10843c380250052018c5a98267093a009c35f811d10121e340ec80d3015100a6296800b071a01a44518533017e045a012c00b071a2dbc35b86cb04ce0002011c1a500d1005e05087ae801b003400b88d6801b111c006401b801622d200bc45312b1003622488d280172bfc00580e10f0e174c2dc400b803600340048787041e01a400586bb0f11002e0128b53001a006c00b8023054a19e41fa87850b5609bc12f81c50dbe002c32c8085077600c2005c01700460fd433c85ab04de097c111822505d60bd404c800b0f760b1c0364025801a083c034801b0f1209c400680090f0e0094341880d0fa2200c51788090f1a11cc2d58631002e15f412f835509d2040c59981ff0dbe2b54527843f009a032c06b87ef0aca1852012c47300360034004807f0f0d0036014852f0052003c0128053005e006c137801700d2260434f88190fee0034520810880530094029801b04ce09bc00b878701f200a423385b1005a018c33c83f5013601a41388785009e012c07e803b03aa02c424b8072805b005c0148b6f004a006c3c380f900a61b2c034807f01f900a63c3802f003609bc520802900c62d4c024823e8053009400d878701f217d4029806901fa125c014802d16a500a6133826f002e097c33c83f5004609c4014841d0226098407940298cf2033c0148075014500960208b5300ae099c137801707e619e43c2818f001e17d4011845904be09c401582610efa009421c85bf068a1eec03984168083010400d8055005a1e1a02ac01707e603dc00b83f30ce61e1422c825f03d209c40a682d10ff60562029c01b00a6018c00788a280a709bc00b86b716de2904017801b16a608fc00f80690a5e1e1c024c219008b09a43c4401f8106086200dc049002e07bc017801100d20084232826704de097c1aa801f00aa165c2d8823f00a609c45a9801b119a02d4488401b96a6006c40b88150fb61d8c3c688050d06125c022818d0aca0c3c47f83ab083d011602289851156237202ac1ed002d012600b81ef01b2004433c83f5097e17243c2810b00e617d42828305005218ba021c8cb03b223d201bc0f91156260a015c45907e600dc20d8329060a00aa00bcb1d00061e1c33980090042005c36b82ab01e1010633b82d50d960cba01eca9f0b621b7c13881fc806f11641294035900a2c7a016c789107601a424e80c0803f07bc0244005800a1e1a00ec78700062c7200dc4a90fc9005633786c50a7a29e41c7400d8dae2dba002c7f3000709bc02f8037000611b400d801100d2007c2028235025e00142518b53002e0e3412f80bd001a1db446e83031261001620280370022038400f801b000611b411a800510121a2414c838d002e2d4c034825f080a08d4097800d00c900163d28405025e001408888dc800700dc008806900061ae400a401b806e004403480030d72117400acaff15aa0862006c56511c223fc38189628007099c00140058fb61e943b1801b00b6062400280ab0822060c11b81cd014e0a7c07540058036101446980910b4a12f420885670bda17ac2b480a48007097c138826f002a00dc370801f0cfa101400880690a5a29040028003071a005c5a98055094611740598a5905d206ec2e1857d008203841aa810101fa01842e2880909ca13ec27c81b7079e1f6c394876f034610dc01e83950596155c16b80b901aa055405780db01be138412680870f3a1d041c2805907be23740b7804303390016466801f121a114448e89170bc623ac4158a41080a00dc008806915d6128c5a98017071a0074077812f000a003200ac01516a6128c00f8405006e09bc016880910061e943b1876f00de00d446e889b0dd100d65178405002201a43188565012a158c02d813b030206240728a17158e13dc01a406f8946245c4868079119900b600a8b530946040200ac01f080a00dc008806904de19f457f8017071a01bc01685fd002901be07086ff0de900b640488030ec628bc4f5874e802b1b842d58a1708ba162c2c6807d026e00b400a8309035201c40fa871900de154412d402d88ba1b8420a83490fda0d9c17882f505f200b40bb4077871a000c0344055806e00445a984a300d2086402a88090d06178c4c2806592620cd446e405589461e943b1878d0036024c03b84f711ae2a7447a401f811a00da00dc01f0036104201bc03715fd01360548984806f099c1388405006e211c07c825f0176018c5a9867d0d96013402a8243041e0e340bc813c80ab097c05d80e104ce09bc1388405006e211c07c806316a61e2425686bf0e3e202440687a50f1a1f442048539061e0f3c1b28331021e235c40e8910809b013401b8271080a11c4336404d84ce09bc1388405006e211c07c825f0176018c5a98789095a19f42d585b1048604bc35f804d00aa067c03240558d7e12b446980dd11b900de13780bb04be) (q (ReplayFast.packedGroup 5 0x1e1c35d800d03de097c43f898311b60d54003876d06050036002800f0f0e018c000883b03da03342e4400595fe09bc1388013001a00240f7825f0f0e038437a8355000a002c1c680a10f5e005c01b88da802f002c1c680a10f5e0a641aa8b53093a010c035804c801b00040068011007e0082006c25f0002003400f8068801b2d4c00b8aff00021adc1378271002615f400a801909ca174c586821901021e2437a8005069a00bc520800507ba0d545a986b7001a1f743f280d103b202fc3d987b70fee1dcc32189fd049a085416082fb052608e40d68156801b00141a6800d06aa1ebc2b085650099005e1aa800104e2004c002800b071a1e1c451808901f2009c35f891511b6028422582ae800309bc57f800b071a005c0f7802316a6018c00040238dea11cc00b80090f0e2bfc12f80e106aa1b7c10b81ef0026002c1c680a10dfe1ebc40487630f12284402681890085005e00b8218803319bc04b4017947600141a68a410026002c1c68023002e003c138801904be2d4c3c4835507ba15943d48989024e238416181d900721ecc08a87930671005e0118013000a002c1c68787105a178c488802d015a2454034806316a600d424e8016805b004c488800b071a004412f827100d20d5446680ed1235008e4d98917000a0d34520800b071a00bc01186e30bae01dc04e80110089008e4228013130a00143c38021001e09c412f89a316a623741aa83dd009a00e43d9878d01c61fdc3c987cf0332076c19c807a80272bfc002834d00160e3422c8ad50026008c3c3826f0056000422c80230f0e2bfc0158069000a0d3456a8013003d00ae0638014804700141a68aff08b22b54009802300c62d4c138826f04be00ac070802f1482027c01688ad0f461594045402d800a002c1c68707048209a448a4023800a0d3457f845915aa004c005838d107603a200bc7cd052d001611f8047004600144298016804b002c0128786802f1b2c1388a4d002d0096001819b016d005e1338011002e00b40128786805b017c13386cb0022018c00b8787001219bc0788293163a00a612287c10fca087402e40258022139407d80150209005e423800b071a000c07c896d11aa243c00b87ac800b097c011800500d2002c1aa8aff004a1e1c001802904de00cc13389790d72095a014c023000625b4034800b071a03e434a89711066205c3c682710cad00962d8835500d2008c005838d0012003c10586d704e209bc13380c30cda260402880010d7a2a1c1bd88da800b002c1c68005001209bc13380330f0e00040018694800b097c01e806900160e34002826f04ce04640144023804608fc01281c500ae) (ReplayFast.packedGroup 2 0x45882670016001c010800100060044034800512f21ae41378256800f001c0348005003e001c137801a800f0014000826f004a097c1aa8aff0d96018c00280010056005433784e504e203c458e829300521bd2002c00100120072000caff00160e34009800104e20014031800f00d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866941 : (runProg 6 (evenMask 217) (s1866941,get4 s1866941 0) p1866941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h49 h60 h92 h96 h114 h117 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := posOk (f:=f) (i:=49) ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mpr h49)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
  have u113 := (R u49 Z2488 49)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u49 Z2916 49) 57)
  have u59 := (R u57 (R u49 Z2920 49) 57)
  have u61 := (R u57 (R u49 Z2923 49) 57)
  have u41 := (R u57 (R u49 Z2926 49) 57)
  have u25 := (R u57 (R u49 Z2927 49) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866941 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u71 Z1139 71),(R u121 Z2109 121),Z2809⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3965 u114 114),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1457,Z2309,Z3173⟩,⟨⟨Z616,Z4044,Z616,Z616⟩,(R u49 (R u1 Z1656 1) 49),Z2404,Z3372⟩,⟨⟨Z849,Z4123,Z849,Z849⟩,(R (R Z1901 u69 69) u117 117),(R u49 Z2606 49),Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3901,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1193,Z2170,Z2849⟩,⟨⟨Z424,Z3984,Z424,Z424⟩,Z1500,Z2334,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R u70 Z668 70),Z4061,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1721,Z2427,Z3424⟩,⟨⟨Z928,Z4139,Z928,Z928⟩,(R u70 Z1947 70),Z2659,Z3707⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3923,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u92 Z1309 92),Z2224,Z2881⟩,⟨⟨Z490,Z4007,Z490,Z490⟩,Z1534,Z2357,Z3291⟩,⟨⟨(R u71 Z717 71),Z4079,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1780,Z2461,Z3501⟩,⟨⟨Z1013,(R Z4155 u60 60),Z1013,Z1013⟩,(R u71 Z1997 71),(R Z2695 u114 114),Z3746⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3944,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u92 Z1411 92),Z2259,(R u121 Z2944 121)⟩,⟨⟨Z538,(R Z4027 u117 117),Z538,Z538⟩,Z1575,Z2380,(R u96 Z3309 96)⟩,⟨⟨(R u96 Z775 96),Z4107,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1837,Z2487,Z3564⟩,⟨(R u70 Z1086 70),Z2034,Z2762,Z3783⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3876,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1148 71),(R (R Z2138 u41 41) u58 58),Z2815⟩,⟨⟨(R u1 Z373 1),(R Z3970 u117 117),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1476,Z2320,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z627 u69 69),Z4048,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u65 Z1679 65),Z2412,Z3378⟩,⟨⟨Z860,(R Z4127 u117 117),Z860,Z860⟩,(R u6 Z1912 6),Z2627,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 Z1246 121),(R Z2195 u59 59),(R Z2855 u117 117)⟩,⟨⟨Z434,Z3991,Z434,Z434⟩,(R u96 Z1510 96),Z2339,Z3251⟩,⟨⟨(R u70 Z677 70),Z4066,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1742 u114 114),Z2432,Z3434⟩,⟨⟨Z945,Z4143,Z945,Z945⟩,Z1952,(R Z2668 u60 60),Z3713⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3927,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),Z2230,Z2885⟩,⟨⟨Z500,Z4014,Z500,Z500⟩,Z1550,Z2361,Z3296⟩,⟨⟨(R u71 Z726 71),(R Z4083 u114 114),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1794,Z2466,Z3510⟩,⟨⟨Z1032,(R (R Z4159 u60 60) u117 117),Z1032,Z1032⟩,(R u71 Z2003 71),(R u49 Z2706 49),Z3757⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3948,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u92 Z1416 92),Z2265,(R u92 Z3097 92)⟩,⟨⟨(R Z551 u28 28),Z4031,(R Z551 u28 28),(R Z551 u28 28)⟩,(R u96 Z1617 96),Z2385,Z3318⟩,⟨⟨(R u1 Z795 1),Z4111,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1849,(R u57 (R u49 Z2497 49) 57),Z3570⟩,⟨(R u70 Z1099 70),Z2054,Z2768,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1155 71),(R (R Z2142 u41 41) u58 58),Z2823⟩,⟨⟨(R u65 Z399 65),(R Z3974 u60 60),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1480,Z2326,(R Z3206 u122 122)⟩,⟨⟨(R u6 Z642 6),Z4053,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1695,Z2416,Z3385⟩,⟨⟨(R Z896 u114 114),Z4131,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u6 Z1921 6),(R (R Z2644 u113 113) u123 123),Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3910,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1261 121),Z2207,Z2859⟩,⟨⟨Z457,Z3996,Z457,Z457⟩,Z1514,Z2343,(R Z3259 u123 123)⟩,⟨⟨(R u7 Z694 7),(R Z4070 u114 114),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1746,Z2437,Z3441⟩,⟨⟨(R Z972 u28 28),(R Z4147 u114 114),(R Z972 u28 28),(R Z972 u28 28)⟩,(R u7 Z1968 7),Z2681,Z3719⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3931,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u92 Z1356 92),Z2238,Z2906⟩,⟨⟨Z516,Z4018,Z516,Z516⟩,(R u96 Z1562 96),Z2366,(R u96 Z3300 96)⟩,⟨⟨(R u71 Z732 71),(R Z4087 u60 60),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1802,Z2472,Z3521⟩,⟨⟨(R (R Z1054 u69 69) u117 117),Z4163,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z2016,(R Z2724 u61 61),Z3762⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3956,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u96 (R u92 Z1420 92) 96),Z2271,(R u121 Z3137 121)⟩,⟨⟨(R u92 Z563 92),Z4036,(R u92 Z563 92),(R u92 Z563 92)⟩,(R u96 Z1621 96),Z2389,Z3327⟩,⟨⟨(R u49 (R u1 Z811 1) 49),Z4115,(R u49 (R u1 Z811 1) 49),(R u49 (R u1 Z811 1) 49)⟩,Z1860,(R u57 (R u49 Z2505 49) 57),Z3578⟩,⟨Z1105,Z2062,Z2793,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3884,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1176,(R Z2166 u122 122),Z2838⟩,⟨⟨(R u65 Z409 65),Z3979,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1488,Z2330,Z3211⟩,⟨⟨(R u6 Z653 6),Z4057,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1707,Z2421,Z3403⟩,⟨⟨Z903,(R Z4135 u117 117),Z903,Z903⟩,(R u70 Z1940 70),Z2650,Z3670⟩⟩,⟨⟨⟨Z161,Z3918,Z161,Z161⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),(R Z2220 u123 123),Z2869⟩,⟨⟨Z474,(R Z4001 u114 114),Z474,Z474⟩,(R u96 Z1522 96),Z2351,Z3266⟩,⟨⟨(R u7 Z703 7),(R Z4074 u60 60),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1769,Z2456,Z3470⟩,⟨⟨(R Z977 u28 28),(R Z4151 u114 114),(R Z977 u28 28),(R Z977 u28 28)⟩,Z1979,Z2691,Z3733⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3935,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u92 Z1405 92),Z2252,Z2910⟩,⟨⟨Z524,Z4023,Z524,Z524⟩,(R u96 Z1567 96),Z2371,(R u96 Z3305 96)⟩,⟨⟨Z752,Z4103,Z752,Z752⟩,Z1824,Z2483,Z3545⟩,⟨⟨(R u6 Z1071 6),Z4167,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z2023,Z2756,Z3776⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3960,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2299 u41 41) u61 61),(R u121 Z3150 121)⟩,⟨⟨Z590,Z4040,Z590,Z590⟩,(R u96 (R u92 Z1630 92) 96),Z2396,Z3335⟩,⟨⟨(R u65 Z832 65),Z4119,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1875 u5 5),Z2560,Z3593⟩,⟨(R u7 Z1124 7),(R u121 Z2102 121),(R (R Z2802 u114 114) u117 117),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3873,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u71 Z1142 71),Z2112,Z2810⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3966 u114 114),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1460,Z2315,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z619,(R Z4045 u60 60),Z619,Z619⟩,(R u49 (R u1 Z1659 1) 49),Z2409,Z3373⟩,⟨⟨Z854,Z4124,Z854,Z854⟩,(R (R Z1903 u69 69) u117 117),(R u49 Z2607 49),Z3632⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3903,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u96 Z1198 96),(R (R Z2191 u41 41) u59 59),Z2850⟩,⟨⟨Z425,Z3985,Z425,Z425⟩,(R Z1502 u32 32),Z2335,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R u70 Z673 70),Z4062,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1724,Z2429,Z3427⟩,⟨⟨Z931,(R Z4140 u114 114),Z931,Z931⟩,(R u70 Z1949 70),Z2660,Z3708⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3924,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1320 u122 122),Z2225,Z2882⟩,⟨⟨Z493,(R Z4009 u60 60),Z493,Z493⟩,Z1545,Z2358,Z3292⟩,⟨⟨(R u71 Z720 71),Z4080,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1784,Z2462,Z3505⟩,⟨⟨Z1022,Z4156,Z1022,Z1022⟩,(R u71 Z1999 71),(R Z2696 u114 114),Z3749⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3945,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u96 (R u92 Z1412 92) 96),Z2260,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨Z542,Z4028,Z542,Z542⟩,Z1576,Z2381,(R u96 Z3310 96)⟩,⟨⟨(R u96 Z781 96),(R Z4108 u117 117),(R u96 Z781 96),(R u96 Z781 96)⟩,Z1839,(R u57 (R u49 Z2490 49) 57),Z3566⟩,⟨(R u70 Z1089 70),Z2039,Z2764,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1150 71),(R Z2139 u41 41),Z2817⟩,⟨⟨(R u1 Z379 1),Z3971,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1477,Z2323,Z3192⟩,⟨⟨(R Z628 u69 69),Z4049,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u65 Z1681 65),Z2413,Z3380⟩,⟨⟨Z868,Z4128,Z868,Z868⟩,(R u6 Z1915 6),(R (R Z2641 u113 113) u123 123),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3907,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 Z1249 121),Z2198,(R Z2856 u117 117)⟩,⟨⟨Z437,Z3992,Z437,Z437⟩,(R u96 Z1511 96),Z2340,Z3253⟩,⟨⟨(R u70 Z679 70),Z4067,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1743 u114 114),Z2433,Z3436⟩,⟨⟨Z951,(R Z4144 u60 60),Z951,Z951⟩,(R u7 Z1962 7),Z2678,Z3715⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3928,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),Z2232,Z2889⟩,⟨⟨Z504,Z4015,Z504,Z504⟩,Z1552,Z2362,(R u96 Z3297 96)⟩,⟨⟨(R u71 Z727 71),Z4084,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1795,Z2468,Z3512⟩,⟨⟨Z1035,(R Z4160 u117 117),Z1035,Z1035⟩,(R u71 Z2004 71),(R u49 Z2707 49),Z3758⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3949,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u92 Z1417 92),Z2266,(R u92 Z3098 92)⟩,⟨⟨(R Z552 u28 28),Z4032,(R Z552 u28 28),(R Z552 u28 28)⟩,(R u96 (R u92 Z1618 92) 96),Z2386,Z3319⟩,⟨⟨(R u1 Z798 1),Z4112,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1850,(R u57 (R u49 Z2499 49) 57),Z3572⟩,⟨(R u70 Z1100 70),Z2059,Z2770,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1156 71),Z2154,Z2824⟩,⟨⟨(R u65 Z402 65),Z3975,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1481,Z2327,(R Z3207 u122 122)⟩,⟨⟨(R u6 Z647 6),Z4054,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1698,Z2418,Z3386⟩,⟨⟨(R Z897 u114 114),Z4132,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u6 Z1923 6),(R Z2645 u123 123),Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3915,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1263,Z2214,Z2860⟩,⟨⟨Z463,Z3997,Z463,Z463⟩,Z1516,Z2345,(R Z3260 u123 123)⟩,⟨⟨(R u7 Z697 7),Z4071,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1748,Z2439,Z3443⟩,⟨⟨(R Z973 u28 28),(R (R Z4148 u114 114) u117 117),(R Z973 u28 28),(R Z973 u28 28)⟩,(R u7 Z1974 7),Z2682,Z3721⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3932,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1360,Z2241,Z2907⟩,⟨⟨Z519,Z4020,Z519,Z519⟩,(R u96 Z1563 96),Z2367,Z3301⟩,⟨⟨Z735,Z4088,Z735,Z735⟩,Z1820,Z2473,Z3522⟩,⟨⟨(R u6 Z1063 6),Z4164,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z2017,Z2753,Z3763⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3957,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u92 Z1425 92),Z2276,(R u121 Z3138 121)⟩,⟨⟨(R u92 Z569 92),Z4037,(R u92 Z569 92),(R u92 Z569 92)⟩,(R u96 Z1623 96),Z2390,Z3328⟩,⟨⟨(R u65 Z821 65),(R Z4116 u114 114),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1863,(R u57 (R u49 Z2506 49) 57),Z3579⟩,⟨(R u7 Z1116 7),(R u121 Z2093 121),Z2794,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3885,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1184 u32 32),(R Z2167 u122 122),Z2839⟩,⟨⟨(R u65 Z411 65),Z3980,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1490,Z2331,Z3221⟩,⟨⟨(R u70 Z661 70),(R Z4058 u117 117),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1710,Z2422,Z3408⟩,⟨⟨Z907,Z4136,Z907,Z907⟩,(R u70 Z1941 70),Z2651,Z3684⟩⟩,⟨⟨⟨Z188,Z3919,Z188,Z188⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R Z2221 u123 123),Z2871⟩,⟨⟨Z477,(R Z4002 u114 114),Z477,Z477⟩,(R u96 Z1523 96),Z2353,Z3267⟩,⟨⟨(R u7 Z704 7),Z4075,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1772,Z2458,Z3472⟩,⟨⟨(R u92 Z985 92),(R Z4152 u114 114),(R u92 Z985 92),(R u92 Z985 92)⟩,(R u71 Z1991 71),Z2692,Z3735⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3936,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u96 (R u92 Z1406 92) 96),Z2253,Z2911⟩,⟨⟨Z527,Z4024,Z527,Z527⟩,(R u96 Z1569 96),Z2372,(R u96 Z3306 96)⟩,⟨⟨(R Z760 u32 32),Z4104,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1825,Z2484,Z3547⟩,⟨(R u6 Z1073 6),Z2025,Z2757,Z3778⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3961,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1451 u25 25) u61 61),Z2303,(R Z3155 u117 117)⟩,⟨⟨Z596,(R Z4041 u114 114),Z596,Z596⟩,(R u96 Z1637 96),Z2398,Z3337⟩,⟨⟨(R Z840 u113 113),(R Z4120 u60 60),(R Z840 u113 113),(R Z840 u113 113)⟩,Z1880,(R Z2567 u58 58),Z3596⟩,⟨(R u7 Z1126 7),(R u121 Z2104 121),(R (R Z2804 u114 114) u117 117),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1144 71),Z2117,Z2811⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3968,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1466,Z2317,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z622,Z4046,Z622,Z622⟩,(R u65 Z1670 65),Z2410,Z3375⟩,⟨⟨Z856,(R Z4125 u114 114),Z856,Z856⟩,Z1905,(R Z2619 u59 59),Z3635⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3904,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u96 Z1204 96),(R (R Z2193 u41 41) u59 59),(R Z2853 u117 117)⟩,⟨⟨Z431,Z3986,Z431,Z431⟩,(R u96 Z1508 96),Z2336,(R Z3236 u59 59)⟩,⟨⟨(R u70 Z674 70),Z4063,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1730,Z2430,Z3432⟩,⟨⟨Z937,Z4141,Z937,Z937⟩,(R u70 Z1950 70),Z2663,Z3710⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3925 u114 114),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1322,Z2227,Z2883⟩,⟨⟨Z495,Z4011,Z495,Z495⟩,Z1547,Z2359,(R u96 Z3294 96)⟩,⟨⟨(R u71 Z721 71),Z4081,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1786,Z2464,Z3508⟩,⟨⟨(R Z1027 u5 5),Z4157,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u71 Z2000 71),(R Z2699 u114 114),Z3754⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3946,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u96 (R u92 Z1413 92) 96),Z2261,Z3095⟩,⟨⟨(R Z548 u28 28),(R Z4029 u60 60),(R Z548 u28 28),(R Z548 u28 28)⟩,Z1586,Z2382,Z3311⟩,⟨⟨(R u96 Z784 96),Z4109,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1846,(R u57 (R u49 Z2493 49) 57),Z3568⟩,⟨(R u70 Z1091 70),Z2045,Z2766,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1152 71),(R (R Z2140 u41 41) u58 58),Z2820⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3972,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1478,Z2324,Z3204⟩,⟨⟨(R u6 Z638 6),Z4051,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1687 u113 113),Z2414,Z3382⟩,⟨⟨(R Z894 u114 114),(R Z4129 u60 60),(R Z894 u114 114),(R Z894 u114 114)⟩,(R u6 Z1918 6),(R (R Z2642 u113 113) u123 123),Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3908,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 Z1255 121),Z2201,Z2857⟩,⟨⟨Z440,Z3993,Z440,Z440⟩,Z1512,Z2341,Z3257⟩,⟨⟨Z686,Z4068,Z686,Z686⟩,(R Z1744 u114 114),Z2435,Z3437⟩,⟨⟨Z952,Z4145,Z952,Z952⟩,(R u7 Z1965 7),Z2679,Z3716⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3929 u117 117),(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),Z2234,Z2890⟩,⟨⟨Z507,Z4016,Z507,Z507⟩,Z1553,Z2363,Z3298⟩,⟨⟨(R u71 Z729 71),(R Z4085 u117 117),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1799,Z2469,Z3517⟩,⟨⟨Z1041,(R Z4161 u117 117),Z1041,Z1041⟩,Z2005,(R u49 Z2712 49),Z3759⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3950,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u96 (R u92 Z1418 92) 96),Z2268,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z553 u28 28),Z4033,(R Z553 u28 28),(R Z553 u28 28)⟩,(R u96 (R u92 Z1619 92) 96),Z2387,Z3320⟩,⟨⟨(R u1 Z804 1),Z4113,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1851,(R u57 (R u49 Z2502 49) 57),Z3574⟩,⟨(R u70 Z1102 70),Z2060,Z2771,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1163,Z2161,Z2829⟩,⟨⟨(R u65 Z405 65),Z3976,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1486,Z2328,(R Z3209 u122 122)⟩,⟨⟨(R u6 Z648 6),Z4055,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1701,Z2419,Z3388⟩,⟨⟨Z898,(R Z4133 u114 114),Z898,Z898⟩,(R u6 Z1925 6),(R (R Z2646 u113 113) u123 123),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3916,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1269,(R Z2217 u123 123),Z2861⟩,⟨⟨Z468,Z3999,Z468,Z468⟩,Z1517,Z2346,(R Z3262 u123 123)⟩,⟨⟨(R u7 Z700 7),(R Z4072 u117 117),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1751,Z2448,Z3446⟩,⟨⟨(R Z975 u28 28),(R Z4149 u114 114),(R Z975 u28 28),(R Z975 u28 28)⟩,(R u7 Z1977 7),Z2683,Z3722⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3933 u60 60),(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1374 u123 123),Z2250,Z2908⟩,⟨⟨Z521,Z4021,Z521,Z521⟩,(R u96 Z1564 96),Z2368,Z3302⟩,⟨⟨Z739,Z4089,Z739,Z739⟩,Z1821,Z2474,Z3524⟩,⟨⟨(R u6 Z1067 6),(R Z4165 u60 60),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z2019,Z2754,Z3767⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3958,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1428,Z2280,(R u121 Z3143 121)⟩,⟨⟨Z575,Z4038,Z575,Z575⟩,(R u96 (R u92 Z1624 92) 96),Z2392,Z3331⟩,⟨⟨(R u65 Z824 65),Z4117,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1866,(R u49 Z2511 49),Z3589⟩,⟨(R u7 Z1120 7),(R u121 Z2096 121),(R (R Z2800 u114 114) u117 117),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3886,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1187 u32 32),(R Z2168 u122 122),Z2840⟩,⟨⟨(R u65 Z412 65),Z3981,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1491,Z2332,Z3231⟩,⟨⟨(R u70 Z664 70),Z4059,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1716,Z2424,Z3415⟩,⟨⟨Z921,(R Z4137 u60 60),Z921,Z921⟩,(R u70 Z1944 70),Z2654,Z3689⟩⟩,⟨⟨⟨Z189,Z3920,Z189,Z189⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),(R Z2222 u123 123),Z2875⟩,⟨⟨Z478,(R Z4005 u117 117),Z478,Z478⟩,Z1525,Z2354,Z3272⟩,⟨⟨(R u7 Z706 7),Z4076,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1775,Z2459,Z3488⟩,⟨⟨(R u92 Z986 92),(R Z4153 u117 117),(R u92 Z986 92),(R u92 Z986 92)⟩,(R u71 Z1993 71),Z2693,Z3737⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3937,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u96 (R u92 Z1407 92) 96),Z2255,(R u121 Z2940 121)⟩,⟨⟨Z528,(R Z4025 u114 114),Z528,Z528⟩,(R u96 Z1570 96),Z2374,Z3307⟩,⟨⟨(R Z763 u32 32),Z4105,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1828,Z2485,Z3550⟩,⟨(R u6 Z1077 6),Z2028,Z2758,Z3780⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3963,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1453 u25 25) u61 61),Z2305,Z3158⟩,⟨⟨Z599,Z4042,Z599,Z599⟩,(R u1 Z1644 1),Z2399,Z3339⟩,⟨⟨Z845,Z4121,Z845,Z845⟩,Z1883,Z2594,Z3602⟩,⟨(R u7 Z1129 7),(R u121 Z2106 121),Z2806,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1146 71),Z2132,Z2814⟩,⟨⟨Z368,(R Z3969 u117 117),Z368,Z368⟩,Z1468,Z2318,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z625,Z4047,Z625,Z625⟩,(R u65 Z1673 65),Z2411,Z3376⟩,⟨⟨Z858,Z4126,Z858,Z858⟩,(R u6 Z1909 6),Z2626,Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3905,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u96 Z1207 96),(R (R Z2194 u41 41) u59 59),(R Z2854 u117 117)⟩,⟨⟨Z433,Z3988,Z433,Z433⟩,(R u96 Z1509 96),Z2337,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u70 Z676 70),Z4065,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1741,Z2431,Z3433⟩,⟨⟨Z939,(R Z4142 u117 117),Z939,Z939⟩,(R u70 Z1951 70),Z2666,Z3712⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3926 u114 114),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1339,Z2228,Z2884⟩,⟨⟨Z496,Z4013,Z496,Z496⟩,Z1549,Z2360,Z3295⟩,⟨⟨(R u71 Z723 71),Z4082,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1789,Z2465,Z3509⟩,⟨⟨Z1031,(R Z4158 u117 117),Z1031,Z1031⟩,(R u71 Z2002 71),Z2704,Z3756⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3947,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u96 (R u92 Z1414 92) 96),Z2263,(R u92 Z3096 92)⟩,⟨⟨(R Z550 u28 28),Z4030,(R Z550 u28 28),(R Z550 u28 28)⟩,(R u96 (R u92 Z1614 92) 96),Z2383,Z3317⟩,⟨⟨Z787,(R Z4110 u60 60),Z787,Z787⟩,Z1848,(R u57 (R u49 Z2496 49) 57),Z3569⟩,⟨(R u70 Z1093 70),Z2049,Z2767,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1153 71),(R (R Z2141 u41 41) u58 58),Z2821⟩,⟨⟨(R u65 Z396 65),(R Z3973 u60 60),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1479,Z2325,(R Z3205 u122 122)⟩,⟨⟨(R u6 Z641 6),Z4052,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1693,Z2415,Z3384⟩,⟨⟨(R Z895 u114 114),Z4130,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u6 Z1920 6),(R Z2643 u113 113),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3909,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 Z1260 121),Z2205,(R Z2858 u117 117)⟩,⟨⟨Z443,Z3995,Z443,Z443⟩,Z1513,Z2342,(R Z3258 u123 123)⟩,⟨⟨(R u7 Z688 7),Z4069,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1745 u114 114),Z2436,Z3439⟩,⟨⟨Z955,Z4146,Z955,Z955⟩,(R u7 Z1967 7),Z2680,Z3718⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3930 u117 117),(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1348 u25 25) u59 59),Z2236,Z2901⟩,⟨⟨Z510,Z4017,Z510,Z510⟩,(R u96 Z1561 96),Z2365,(R u96 Z3299 96)⟩,⟨⟨(R u71 Z730 71),Z4086,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1800,Z2470,Z3519⟩,⟨⟨(R (R Z1053 u69 69) u117 117),(R Z4162 u60 60),(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z2011,(R u49 Z2713 49),Z3760⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3955,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u96 (R u92 Z1419 92) 96),Z2269,(R u121 Z3132 121)⟩,⟨⟨(R u92 Z556 92),Z4034,(R u92 Z556 92),(R u92 Z556 92)⟩,(R u96 (R u92 Z1620 92) 96),Z2388,Z3321⟩,⟨⟨(R u49 (R u1 Z808 1) 49),Z4114,(R u49 (R u1 Z808 1) 49),(R u49 (R u1 Z808 1) 49)⟩,Z1857,(R u57 (R u49 Z2503 49) 57),Z3575⟩,⟨(R u70 Z1103 70),Z2061,Z2776,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3883,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1170,(R Z2164 u122 122),Z2837⟩,⟨⟨(R u65 Z408 65),Z3977,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1487,Z2329,(R Z3210 u122 122)⟩,⟨⟨(R u6 Z651 6),(R Z4056 u114 114),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1704,Z2420,Z3390⟩,⟨⟨Z900,Z4134,Z900,Z900⟩,(R u70 Z1938 70),Z2647,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3917,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1290 u25 25) u28 28),(R Z2219 u123 123),Z2863⟩,⟨⟨Z469,Z4000,Z469,Z469⟩,(R u96 Z1520 96),Z2348,Z3264⟩,⟨⟨(R u7 Z701 7),Z4073,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1754,Z2450,Z3469⟩,⟨⟨(R Z976 u28 28),(R (R Z4150 u60 60) u114 114),(R Z976 u28 28),(R Z976 u28 28)⟩,(R u7 Z1978 7),Z2690,Z3724⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3934 u60 60),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u96 (R u92 Z1402 92) 96),Z2251,Z2909⟩,⟨⟨Z522,Z4022,Z522,Z522⟩,(R u96 Z1566 96),Z2369,(R u96 Z3303 96)⟩,⟨⟨Z746,Z4102,Z746,Z746⟩,Z1823,Z2482,Z3534⟩,⟨⟨(R u6 Z1069 6),(R Z4166 u60 60),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z2022,Z2755,Z3775⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3959,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1431,(R (R Z2297 u41 41) u61 61),(R u121 Z3144 121)⟩,⟨⟨Z580,Z4039,Z580,Z580⟩,(R u96 (R u92 Z1625 92) 96),Z2394,Z3333⟩,⟨⟨(R u65 Z830 65),(R Z4118 u117 117),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1869,(R u49 Z2548 49),Z3591⟩,⟨(R u7 Z1122 7),(R u121 Z2098 121),(R (R Z2801 u114 114) u117 117),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3897,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u96 Z1191 96),(R Z2169 u122 122),Z2841⟩,⟨⟨Z421,Z3983,Z421,Z421⟩,Z1499,Z2333,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R u70 Z667 70),(R Z4060 u60 60),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1718,Z2425,Z3417⟩,⟨⟨Z924,Z4138,Z924,Z924⟩,(R u70 Z1946 70),Z2657,Z3690⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3921,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1294 u25 25) u58 58),Z2223,Z2880⟩,⟨⟨Z484,(R Z4006 u117 117),Z484,Z484⟩,Z1526,Z2356,Z3278⟩,⟨⟨(R u71 Z714 71),Z4078,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1778,Z2460,Z3491⟩,⟨⟨Z1000,Z4154,Z1000,Z1000⟩,(R u71 Z1994 71),(R Z2694 u114 114),Z3743⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3943,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u96 (R u92 Z1408 92) 96),Z2257,(R u121 Z2941 121)⟩,⟨⟨Z529,Z4026,Z529,Z529⟩,Z1573,Z2377,(R u96 Z3308 96)⟩,⟨⟨(R u96 Z771 96),(R Z4106 u114 114),(R u96 Z771 96),(R u96 Z771 96)⟩,Z1830,Z2486,Z3563⟩,⟨Z1079,Z2033,Z2761,Z3782⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3964,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1454 u25 25) u61 61),Z2306,Z3172⟩,⟨⟨(R Z602 u5 5),(R Z4043 u117 117),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u49 (R u1 Z1650 1) 49),Z2401,Z3341⟩,⟨⟨Z847,Z4122,Z847,Z847⟩,Z1889,(R u49 Z2595 49),Z3613⟩,⟨(R u7 Z1130 7),(R u121 Z2107 121),Z2808,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866941 ok1866941)
