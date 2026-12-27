import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304358969569) (lf 155653) (lf 155653)) (node (lf 8412526037914533249156) (lf 14228267092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 96114251522628260181950494) (lf 53332555816989)) (node (node (lf 1695879) (lf 3260711) (lf 1695879) (lf 1695879)) (node (lf 12684992677) (lf 102266795671606) (lf 12684992677) (lf 12684992677)) (lf 117111747289283) (lf 12986944727638820388896)) (node (node (lf 18143619768341) (lf 3408225) (lf 18143619768341) (lf 18143619768341)) (node (lf 846776247694688404) (lf 125358956118106) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906480325) (lf 1117024664285675688)) (node (node (lf 4228128799) (lf 14227767301) (lf 4228128799) (lf 4228128799)) (lf 1414163272302936090) (lf 990910679573102740) (lf 1657386792662171728))) (node (node (node (lf 172037) (lf 3195139) (lf 172037) (lf 172037)) (node (lf 11745419427) (lf 16912621692) (lf 11745419427) (lf 11745419427)) (lf 140200551833759) (lf 139103322218715)) (node (node (lf 1812111379) (lf 3424565) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 12482953274) (lf 12819243183) (lf 12819243183)) (lf 13893181639) (lf 9445746396616225063072)) (node (node (lf 119307817394325) (lf 3408241) (lf 119307817394325) (lf 119307817394325)) (node (lf 1515577) (lf 139653278580836) (lf 1515577) (lf 1515577)) (lf 14966972619) (lf 62129722662989)) (node (node (lf 35736342749209) (lf 16912449541) (lf 35736342749209) (lf 35736342749209)) (lf 1548349) (lf 66526963769429) (lf 15168323762))) (node (node (node (lf 40134926082057) (lf 3244301) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 136349643374616) (lf 1400875) (lf 1400875)) (lf 141300197744825) (lf 9298167940976811344028)) (node (node (lf 46731190542357) (lf 3506497) (lf 46731190542357) (lf 46731190542357)) (node (lf 91880723694654925561987088) (lf 131954281152576) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1663051) (lf 15369789637)) (node (node (lf 102814874558611) (lf 3375485) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119897) (lf 8265082710607389065360) (lf 139104396091621)) (node (node (lf 8265006124671624773776) (lf 704519) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 95509714816837451367415836) (lf 123709622395033) (lf 68726792364093))) (node (node (node (lf 1417349) (lf 3408153) (lf 1417349) (lf 1417349)) (node (lf 1417261) (lf 138549740404776) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 123710025195679)) (node (node (lf 7822230220957885309060) (lf 3375445) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550824083) (lf 123159530176596) (lf 12550824083) (lf 12550824083)) (lf 5436448843) (lf 2040037)) (node (node (lf 6241361941) (lf 1187845) (lf 6241361941) (lf 6241361941)) (lf 136902151184565) (lf 1531272257522401300) (lf 132507192090831)) (node (node (lf 55528894275619) (lf 17046757502) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 121510733439179) (lf 69826438225983)))) (node (node (node (node (lf 1204357) (lf 141304358772929) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 14630920282) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117051) (lf 68725718605901)) (node (node (lf 927837191354318982) (lf 3424553) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1433647) (lf 12214517814) (lf 1433647) (lf 1433647)) (lf 125907840344261) (lf 123710025179297)) (node (node (lf 84628054252200188107210772) (lf 3514795) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 34638307581975) (lf 138553095848026) (lf 34638307581975) (lf 34638307581975)) (lf 5436465227) (lf 130307900334251)) (node (node (lf 10805829787) (lf 14630469637) (lf 10805829787) (lf 10805829787)) (lf 103916399648939) (lf 1777753) (lf 1657386792661942320))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 98966247473176) (lf 1384489) (lf 1384489)) (lf 9371806279240076607646) (lf 121510733455517)) (node (node (lf 14161191059) (lf 3359031) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 15704997946) (lf 16040452267) (lf 16040452267)) (lf 44535120437257) (lf 15369789603)) (node (node (lf 7969822186296669536392) (lf 3506545) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524279136309) (lf 17047568510) (lf 66524279136309) (lf 66524279136309)) (lf 16040845519) (lf 68726792429645)) (node (node (lf 53328528777241) (lf 1187847) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311931) (lf 66526426865689) (lf 1040471))) (node (node (node (lf 6198790635083801870468) (lf 3162383) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102815948431523) (lf 100066832859176) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728417) (lf 1826911)) (node (node (lf 99516071190675) (lf 3211591) (lf 99516071190675) (lf 99516071190675)) (node (lf 7084346957107568115856) (lf 116561655005256) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410416455883) (lf 15906676901)) (node (node (lf 120407194820755) (lf 3473789) (lf 120407194820755) (lf 120407194820755)) (lf 66524279021593) (lf 8855446076609772716176) (lf 139104127590573)) (node (node (lf 1306066984232058915) (lf 15033171975) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 139101174472891) (lf 1008925627771322520) (lf 1711436585126035516))) (node (node (node (lf 1679533) (lf 3522841) (lf 1679533) (lf 1679533)) (node (lf 7315267629) (lf 105565196386356) (lf 7315267629) (lf 7315267629)) (lf 8338874188302428700867) (lf 140202699612319)) (node (node (lf 47830836387863) (lf 3490133) (lf 47830836387863) (lf 47830836387863)) (node (lf 1387141674337476628) (lf 136353669906516) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 6241755205) (lf 1974473)) (node (node (lf 12684861595) (lf 11274616837) (lf 12684861595) (lf 12684861595)) (lf 106115288604825) (lf 119311307530389) (lf 140203907735727)) (node (node (lf 55528894341157) (lf 11275477032) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401632412) (lf 122610245066907) (lf 141304358756543)))) (node (node (node (node (lf 1335431) (lf 141304224555201) (lf 1335431) (lf 1335431)) (node (lf 10846928735012479320070) (lf 15302008932) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 140200686117039) (lf 53332555767837)) (node (node (lf 401425) (lf 3195179) (lf 401425) (lf 401425)) (node (lf 3154468903) (lf 15704965174) (lf 3154468903) (lf 3154468903)) (lf 8412634141899923931268) (lf 141302345441489)) (node (node (lf 88520954929301) (lf 3457381) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107859607) (lf 131956428636256) (lf 101717107859607) (lf 101717107859607)) (lf 7449731147) (lf 129207851638955)) (node (node (lf 10671579287) (lf 15301640197) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 48934106603545) (lf 16175194289))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 10920724719606218145828) (lf 109961363914776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 96716463925156082222497824) (lf 139103322218709)) (node (node (lf 12013756563) (lf 3522875) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 139650460008506) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101460473106039095304) (lf 15772442819)) (node (node (lf 50029859676187) (lf 3408249) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339772715033) (lf 138555109113976) (lf 31339772715033) (lf 31339772715033)) (lf 62128917192783) (lf 139104396091627)) (node (node (lf 87046200935750735069642768) (lf 12080701492) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860077) (lf 66526426767385) (lf 8120901689))) (node (node (node (lf 630801) (lf 3293455) (lf 630801) (lf 630801)) (node (lf 129204361715875) (lf 116559507521576) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595480224) (lf 53332690034719)) (node (node (lf 117110136283283) (lf 3457353) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 125357748158536) (lf 12282405043) (lf 12282405043)) (lf 129207314784459) (lf 1958115)) (node (node (lf 981871590655615122) (lf 3383707) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297269) (lf 14698569923) (lf 9298240007368015970476)) (node (node (lf 11476983971) (lf 1916935) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 1558297154291458122) (lf 141304224522429))) (node (node (node (lf 647185) (lf 3178785) (lf 647185) (lf 647185)) (node (lf 90673421238059478307651620) (lf 119858847760436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55531042021443) (lf 1144037465621381278)) (node (node (lf 100615582834835) (lf 3473751) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916265447603) (lf 15033172054) (lf 103916265447603) (lf 103916265447603)) (lf 14027432139) (lf 1646761)) (node (node (lf 14832378013) (lf 12214255621) (lf 14832378013) (lf 14832378013)) (lf 7084382990303170461848) (lf 121510599237829) (lf 140203773485263)) (node (node (lf 99517413499043) (lf 12215001142) (lf 99517413499043) (lf 99517413499043)) (lf 35738356244535) (lf 999920078253867162) (lf 140754602934462)))) (node (node (node (node (lf 1597603) (lf 9482770506746634698944) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 16107315312) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866551) (lf 68725718556701)) (node (node (lf 1450129) (lf 3178801) (lf 1450129) (lf 1450129)) (node (lf 7449468967) (lf 139650191573046) (lf 7449468967) (lf 7449468967)) (lf 1630279) (lf 8302034753247350751392)) (node (node (lf 88520954929289) (lf 3342701) (lf 88520954929289) (lf 88520954929289)) (node (lf 855785096552530070) (lf 15705342052) (lf 855785096552530070) (lf 855785096552530070)) (lf 14027448519) (lf 1062978719843958954)) (node (node (lf 14966579351) (lf 16107044869) (lf 14966579351) (lf 14966579351)) (lf 855787295844221082) (lf 66526426882121) (lf 9445818464107209818288))) (node (node (node (lf 1237127) (lf 3211529) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218129416) (lf 123155503644696) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11806208975238511067168) (lf 139103053717709)) (node (node (lf 29138736029715) (lf 3375425) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446959) (lf 119859653066816) (lf 62126769446959) (lf 62126769446959)) (lf 14027399365) (lf 195720318328900)) (node (node (lf 10404224882845128286226) (lf 3506553) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953542169) (lf 62128917192777) (lf 130307900350669)) (node (node (lf 123708011454621) (lf 12886007872) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311917) (lf 136903762026697) (lf 141303956054201))) (node (node (node (lf 1286289) (lf 3277077) (lf 1286289) (lf 1286289)) (node (lf 1053937981860438178) (lf 125355600674856) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4765294659) (lf 69825364451415)) (node (node (lf 117110136348821) (lf 3260747) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 138551887888456) (lf 12550856883) (lf 12550856883)) (lf 129207314768067) (lf 1630375)) (node (node (lf 2214830101) (lf 57349) (lf 2214830101) (lf 2214830101)) (lf 101717107875993) (lf 51133264076869) (lf 69826572574767)) (node (node (lf 8338730055520019054755) (lf 16643981319) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472885) (lf 1558297154224209946) (lf 140754468700348))) (node (node (node (lf 1433745) (lf 3309861) (lf 1433745) (lf 1433745)) (node (lf 15906218155) (lf 131953475846196) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 53332555735073)) (node (node (lf 819738705199775878) (lf 3490139) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103915996881045) (lf 16643981398) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 16712081609)) (node (node (lf 8117414157133615939732) (lf 12885426181) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399003) (lf 990910679573217476) (lf 9372026984762365821102)) (node (node (lf 125906229469349) (lf 12886089792) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211759) (lf 1810525) (lf 141304359002353))))) (node (node (node (node (node (lf 286725) (lf 141304358969537) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 704529) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405495) (lf 51133398294605)) (node (node (lf 1433759) (lf 3309863) (lf 1433759) (lf 1433759)) (node (lf 15906218149) (lf 105565330604086) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 123710025212121)) (node (node (lf 31338296188951) (lf 3440993) (lf 31338296188951) (lf 31338296188951)) (node (lf 846777897163456660) (lf 15705260122) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906611405) (lf 131407546245323)) (node (node (lf 6375612447) (lf 14228168788) (lf 6375612447) (lf 6375612447)) (lf 105016045559987) (lf 48934106488855) (lf 1657386792662171696))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 12282290339) (lf 17046683665) (lf 12282290339) (lf 12282290339)) (lf 7084410014100092207262) (lf 123709890977949)) (node (node (lf 10134659219) (lf 3473717) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 119859250413626) (lf 16040468655) (lf 16040468655)) (lf 13893165251) (lf 1876195)) (node (node (lf 6789122479188201341064) (lf 3441009) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953558581) (lf 16108044400) (lf 35737953558581) (lf 35737953558581)) (lf 16040714443) (lf 62129722662957)) (node (node (lf 53328528793625) (lf 16912523388) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026805) (lf 53332287332377) (lf 1040505))) (node (node (node (lf 79790579942186610048679940) (lf 3260685) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1342097980676988962) (lf 138548666662936) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 141300197744817) (lf 9298167940976811278492)) (node (node (lf 46732801155093) (lf 3522881) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494582086001678942224) (lf 136352327729216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 50033081294923) (lf 130307497681093)) (node (node (lf 120407060603027) (lf 3391869) (lf 120407060603027) (lf 120407060603027)) (lf 35737953443865) (lf 8855378520966094717072) (lf 139104396091597)) (node (node (lf 8265006124671490523280) (lf 1106006) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557187765) (lf 136904298930329) (lf 208915598770268))) (node (node (node (lf 1679493) (lf 3424537) (lf 1679493) (lf 1679493)) (node (lf 3020251173) (lf 139649252048936) (lf 3020251173) (lf 3020251173)) (lf 14161600707) (lf 140202833862863)) (node (node (lf 1237015) (lf 3391829) (lf 1237015) (lf 1237015)) (node (lf 6863008549520194945170) (lf 125358553464916) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5436448837) (lf 1876169)) (node (node (lf 6241624093) (lf 1187973) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 1531274456545656852) (lf 132507192090799)) (node (node (lf 29140078370853) (lf 10200743953) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 121510733439131) (lf 1720444884026638398)))) (node (node (node (node (lf 1335429) (lf 141304224751857) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 15033171985) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691372719) (lf 68725718605853)) (node (node (lf 1187857) (lf 3457321) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 119858981978166) (lf 3288719403) (lf 3288719403)) (lf 125908377215173) (lf 141302345474265)) (node (node (lf 84628054252196339615170568) (lf 3539297) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3691307031) (lf 139652607492186) (lf 3691307031) (lf 3691307031)) (lf 5436465223) (lf 130307900137643)) (node (node (lf 10805829783) (lf 14630821978) (lf 10805829783) (lf 10805829783)) (lf 103916399648923) (lf 53332287348821) (lf 1657386792527724592))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 100065759117336) (lf 26940786663461) (lf 26940786663461)) (lf 1581121) (lf 139103053766861)) (node (node (lf 10403111059) (lf 3359035) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 131953878499386) (lf 12819226791) (lf 12819226791)) (lf 12101460473106039095364) (lf 1925347)) (node (node (lf 7969822190145161576584) (lf 3539313) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737953558569) (lf 136355548954736) (lf 35737953558569) (lf 35737953558569)) (lf 8781650092566125297862) (lf 68726792429613)) (node (node (lf 53330676293661) (lf 1187975) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504365) (lf 66526963769417) (lf 1040439))) (node (node (node (lf 7379454313395251101828) (lf 3211535) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204227498147) (lf 102265856147496) (lf 129204227498147) (lf 129204227498147)) (lf 7121298999747529801888) (lf 53332690034775)) (node (node (lf 117108257235091) (lf 3375433) (lf 117108257235091) (lf 117108257235091)) (node (lf 8855234388183685070992) (lf 13422477384) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206509478091) (lf 15369543845)) (node (node (lf 120409073901723) (lf 3506557) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719541) (lf 14698586323) (lf 9298240007368016167116)) (node (node (lf 11208532131) (lf 15033491552) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 1117015867454455960) (lf 1711436585126035516))) (node (node (node (lf 918828892453732484) (lf 3162395) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009381) (lf 109963242962996) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 1144037465621479630)) (node (node (lf 47832447000599) (lf 3539285) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387139475112755220) (lf 138552693194836) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 7315497029) (lf 1974441)) (node (node (lf 14832345243) (lf 11275378728) (lf 14832345243) (lf 14832345243)) (lf 136902151184553) (lf 121510330785989) (lf 17114718443)) (node (node (lf 88255274378863047984037892) (lf 12080021521) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298010295745849426076) (lf 122610245001371) (lf 140203773386943)))) (node (node (node (node (lf 1597575) (lf 141303956250849) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 1916945) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117023) (lf 68725987057741)) (node (node (lf 663569) (lf 3260715) (lf 663569) (lf 663569)) (node (lf 4228243499) (lf 131953610063926) (lf 4228243499) (lf 4228243499)) (lf 8412670170696942895236) (lf 141302345441441)) (node (node (lf 84122774184073) (lf 3506533) (lf 84122774184073) (lf 84122774184073)) (node (lf 100617327796375) (lf 136354475212896) (lf 100617327796375) (lf 100617327796375)) (lf 6375989319) (lf 1071986469458690250)) (node (node (lf 12819095707) (lf 15301910628) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 53332287348809) (lf 17248952557))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (node (lf 10920688686960707141640) (lf 116558433779736) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 11806208975238779568176) (lf 123709890928797)) (node (node (lf 14161240211) (lf 3277117) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 109964048269376) (lf 1450033) (lf 1450033)) (lf 12101460473106039078920) (lf 15772442787)) (node (node (lf 50031738724379) (lf 3424633) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279136297) (lf 139654620758136) (lf 66524279136297) (lf 66524279136297)) (lf 53331750395977) (lf 132507057873101)) (node (node (lf 106113677910169) (lf 12214919222) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860061) (lf 123709622493385) (lf 206716306915384))) (node (node (node (lf 237573) (lf 3326223) (lf 237573) (lf 237573)) (node (lf 129205167055019) (lf 11274993704) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933327044768) (lf 69825498701911)) (node (node (lf 99516339658901) (lf 3490121) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550840499) (lf 15705112648) (lf 12550840499) (lf 12550840499)) (lf 120410416439491) (lf 1859751)) (node (node (lf 1286173) (lf 3408255) (lf 1286173) (lf 1286173)) (lf 106115288719529) (lf 14698569875) (lf 9298240007367613317292)) (node (node (lf 12013854883) (lf 1917063) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 1558297154291458074) (lf 139104127525053))) (node (node (node (lf 385055) (lf 3211553) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 123157382692916) (lf 11879686315) (lf 11879686315)) (lf 46734412161093) (lf 1144036915530023070)) (node (node (lf 100615985504407) (lf 3359067) (lf 100615985504407) (lf 100615985504407)) (node (lf 103915996995733) (lf 15301640278) (lf 103915996995733) (lf 103915996995733)) (lf 13758980293) (lf 16712081637)) (node (node (lf 12684861589) (lf 12214902838) (lf 12684861589) (lf 12684861589)) (lf 9150418326558640242840) (lf 121510599237781) (lf 140203773485231)) (node (node (lf 125905692565667) (lf 12482723857) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244527) (lf 999920078253801626) (lf 1153061708313116862)))) (node (node (node (node (lf 873787397950718084) (lf 9482770504547611443392) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745435815) (lf 16643981329) (lf 11745435815) (lf 11745435815)) (lf 140200551866543) (lf 105180088500219139439820828)) (node (node (lf 1712273) (lf 3211569) (lf 1712273) (lf 1712273)) (node (lf 7449600047) (lf 105565599039546) (lf 7449600047) (lf 7449600047)) (lf 47834058006599) (lf 9445746397716005191840)) (node (node (lf 119307817394327) (lf 3211631) (lf 119307817394327) (lf 119307817394327)) (node (lf 828762948696850582) (lf 131956697071716) (lf 828762948696850582) (lf 828762948696850582)) (lf 14966989007) (lf 1071985919098699946)) (node (node (lf 14966841503) (lf 16107217008) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 48934106505241) (lf 1859795))) (node (node (node (lf 1368199) (lf 3227913) (lf 1368199) (lf 1368199)) (node (lf 11342766245) (lf 125354526933016) (lf 11342766245) (lf 11342766245)) (lf 11806208974138999439392) (lf 139103053717661)) (node (node (lf 46730922074131) (lf 3408193) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737416605737) (lf 123158187999296) (lf 35737416605737) (lf 35737416605737)) (lf 14564270277) (lf 195720318328868)) (node (node (lf 10404368998033204142098) (lf 3539321) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023605) (lf 101553310987325458780586000) (lf 130307900350637)) (node (node (lf 123708011454617) (lf 13422362631) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311901) (lf 119311307448473) (lf 16711884985))) (node (node (node (lf 1417361) (lf 3211543) (lf 1417361) (lf 1417361)) (node (lf 1053944579064430763) (lf 15704850472) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 52232909938719)) (node (node (lf 6641530511650192507012) (lf 3440973) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388643) (lf 139651399532616) (lf 12282388643) (lf 12282388643)) (lf 981897982156300482) (lf 15235342503)) (node (node (lf 4093911069) (lf 1105925) (lf 4093911069) (lf 4093911069)) (lf 136901614297257) (lf 1531274456747122756) (lf 1648386740299874350)) (node (node (lf 1351717) (lf 16644104312) (lf 1351717) (lf 1351717)) (lf 139101174472877) (lf 122610379350227) (lf 139104060407996))) (node (node (node (lf 1695889) (lf 3162407) (lf 1695889) (lf 1695889)) (node (lf 11879686309) (lf 136351522422836) (lf 11879686309) (lf 11879686309)) (lf 97926681115943859833552900) (lf 12986944728738600517712)) (node (node (lf 819742003801809030) (lf 3277149) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 846777897163571364) (lf 16912449622) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832771277) (lf 16712081577)) (node (node (lf 1302559) (lf 12885991488) (lf 1302559) (lf 1302559)) (lf 11584834534455803985946) (lf 990910679573217428) (lf 1974385)) (node (node (lf 125906229502117) (lf 13422362641) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956087) (lf 53332555817045) (lf 141304359002337))))) (node (node (node (node (node (lf 286739) (lf 141304358904033) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 1187926) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405487) (lf 68725718605909)) (node (node (lf 1695903) (lf 3375401) (lf 1695903) (lf 1695903)) (node (lf 15906349229) (lf 109963377180726) (lf 15906349229) (lf 15906349229)) (lf 125908377182403) (lf 141302345490653)) (node (node (lf 48930482233367) (lf 3473761) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499191) (lf 131956025983066) (lf 1499191) (lf 1499191)) (lf 8707854109071898132676) (lf 131407546245291)) (node (node (lf 2080595991) (lf 704517) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 5973401623) (lf 13577312605488510795824))) (node (node (node (lf 565253) (lf 3260675) (lf 565253) (lf 565253)) (node (lf 12282355879) (lf 17046839422) (lf 12282355879) (lf 12282355879)) (lf 9371810785588751483038) (lf 121510733455565)) (node (node (lf 10403094675) (lf 3506485) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 123157785346106) (lf 11745452199) (lf 11745452199)) (lf 927851487757353094) (lf 15772459235)) (node (node (lf 7969714099905612644488) (lf 3457393) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772813353) (lf 16644915320) (lf 31339772813353) (lf 31339772813353)) (lf 14966972615) (lf 68727060930637)) (node (node (lf 53330676293663) (lf 17046683653) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026797) (lf 66526426865737) (lf 991319))) (node (node (node (lf 79791760533807327459983364) (lf 3293453) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 139648178307096) (lf 102816082665643) (lf 102816082665643)) (lf 106115557171361) (lf 9298154428528259072156)) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526761) (lf 138551351017536) (lf 97318524526761) (lf 97318524526761)) (lf 1486230763086635074) (lf 125909316706469)) (node (node (lf 120409073885339) (lf 3416479) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023593) (lf 8855446076609906966672) (lf 139104396091565)) (node (node (lf 2617548835) (lf 14630469639) (lf 2617548835) (lf 2617548835)) (lf 106115557187757) (lf 136903761928345) (lf 208915598770236))) (node (node (node (lf 1417373) (lf 3473689) (lf 1417373) (lf 1417373)) (node (lf 7315234859) (lf 100067638165556) (lf 7315234859) (lf 7315234859)) (lf 14161633475) (lf 140202833862815)) (node (node (lf 30238247673875) (lf 3424597) (lf 30238247673875) (lf 30238247673875)) (node (lf 1482805) (lf 15705210964) (lf 1482805) (lf 1482805)) (lf 6241787981) (lf 1876137)) (node (node (lf 10805813403) (lf 10200743941) (lf 10805813403) (lf 10805813403)) (lf 136901614280873) (lf 12544200349672429617172) (lf 17114734831)) (node (node (lf 55528357437477) (lf 10201735192) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697964) (lf 121510733373595) (lf 141304358887647)))) (node (node (node (node (lf 1597573) (lf 141304224751841) (lf 1597573) (lf 1597573)) (node (lf 10846928731713944436742) (lf 15033573472) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 106115691372703) (lf 53332555767885)) (node (node (lf 139273) (lf 3506473) (lf 139273) (lf 139273)) (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (lf 125908377247941) (lf 123709890961569)) (node (node (lf 84628054252200188107210760) (lf 3391845) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11437260579666835849238) (lf 125359358771296) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6376005711) (lf 131407411962027)) (node (node (lf 12819112095) (lf 15033171973) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 48934106603593) (lf 16175194349))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 26940786647049) (lf 102264782405656) (lf 26940786647049) (lf 26940786647049)) (lf 35738356162593) (lf 139103053766813)) (node (node (lf 12013723795) (lf 3391803) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 136351925076026) (lf 16040452263) (lf 16040452263)) (lf 12101424440460528091144) (lf 1859779)) (node (node (lf 7969822190145161560200) (lf 3252619) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953558553) (lf 138554572243056) (lf 35737953558553) (lf 35737953558553)) (lf 1712209) (lf 13429734148748914294828)) (node (node (lf 53330676293657) (lf 10201653272) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504349) (lf 53332287234073) (lf 712759))) (node (node (node (lf 237585) (lf 3244303) (lf 237585) (lf 237585)) (node (lf 129205167038635) (lf 105564391079976) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545776) (lf 53332690034767)) (node (node (lf 99516339626131) (lf 3408201) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320592) (lf 119860189937736) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410282221763) (lf 130307497435301)) (node (node (lf 120409073868947) (lf 3539325) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974313) (lf 14295916739) (lf 9298240007368016167084)) (node (node (lf 11476967587) (lf 15301640199) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 1794139) (lf 141304224653533))) (node (node (node (lf 253969) (lf 3195163) (lf 253969) (lf 253969)) (node (lf 7315234853) (lf 116560312827956) (lf 7315234853) (lf 7315234853)) (lf 46734143692867) (lf 1008928926708908190)) (node (node (lf 84022336846697872777953286) (lf 3359063) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387141674136010772) (lf 139652204838996) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 7315628109) (lf 2040009)) (node (node (lf 10805813397) (lf 12080021509) (lf 10805813397) (lf 10805813397)) (lf 136902151184537) (lf 121510330785941) (lf 16040943823)) (node (node (lf 99517145063587) (lf 12080783412) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808193998979228) (lf 120410684874907) (lf 140754603065566)))) (node (node (node (node (lf 1335443) (lf 141303956250817) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 1917073) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309487) (lf 68725987057693)) (node (node (lf 1187977) (lf 3309867) (lf 1187977) (lf 1187977)) (node (lf 7449468971) (lf 136351656640566) (lf 7449468971) (lf 7449468971)) (lf 8412670172895966150788) (lf 141302345375905)) (node (node (lf 101715094462613) (lf 3539301) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642742935) (lf 138553498501216) (lf 105015642742935) (lf 105015642742935)) (lf 7449862223) (lf 1071986469458690218)) (node (node (lf 14966579355) (lf 1916933) (lf 14966579355) (lf 14966579355)) (lf 102816351084699) (lf 66526963769431) (lf 17248952497))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 10920724715757726105608) (lf 10201251864) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11806208975238779568160) (lf 139103322218701)) (node (node (lf 7748434236364146507923) (lf 3244351) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622121) (lf 116561118134336) (lf 35737416622121) (lf 35737416622121)) (lf 13490512069) (lf 1876069)) (node (node (lf 50031738740763) (lf 3449251) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279136281) (lf 139654889193596) (lf 66524279136281) (lf 66524279136281)) (lf 62127843418185) (lf 132507057873069)) (node (node (lf 123705863954585) (lf 12482723847) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977645) (lf 136904298930389) (lf 17249018073))) (node (node (node (lf 368645) (lf 3178773) (lf 368645) (lf 368645)) (node (lf 129205167022243) (lf 119858042454056) (lf 129205167022243) (lf 129205167022243)) (lf 9445602263833815416992) (lf 69825498701855)) (node (node (lf 117108525703317) (lf 3539273) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170915) (lf 131954818023496) (lf 12148170915) (lf 12148170915)) (lf 129206509461699) (lf 1958087)) (node (node (lf 2214830107) (lf 3441023) (lf 2214830107) (lf 2214830107)) (lf 106115288719513) (lf 981901281160872082) (lf 1957999)) (node (node (lf 12013887651) (lf 16107044871) (lf 12013887651) (lf 12013887651)) (lf 106115557138605) (lf 12765570287955624935450) (lf 140754468831452))) (node (node (node (lf 9961593105864873607174) (lf 3277089) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11611234469) (lf 125356405981236) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 1843297)) (node (node (lf 100615985488019) (lf 3391835) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916265447589) (lf 1917014) (lf 103916265447589) (lf 103916265447589)) (lf 14832738507) (lf 16711983305)) (node (node (lf 14832345237) (lf 12482723845) (lf 14832345237) (lf 14832345237)) (lf 9150449853405299277976) (lf 119311307415701) (lf 17114718415)) (node (node (lf 125906229436579) (lf 12483436602) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244511) (lf 990912328639266970) (lf 140203706269886)))) (node (node (node (node (lf 1089541) (lf 9482761497348356702400) (lf 1089541) (lf 1089541)) (node (lf 12282306727) (lf 16644186232) (lf 12282306727) (lf 12282306727)) (lf 140200551866527) (lf 123709890978005)) (node (node (lf 1204243) (lf 3375413) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 109963645616186) (lf 11879702699) (lf 11879702699)) (lf 12027628456416746422278) (lf 9445746397716005126304)) (node (node (lf 119307280507017) (lf 3285391) (lf 119307280507017) (lf 119307280507017)) (node (lf 855785096552431766) (lf 136354743648356) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040730831) (lf 1941613)) (node (node (lf 8191210140627843104918) (lf 16643981317) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 846779546229620890) (lf 66526426882073) (lf 1859763))) (node (node (node (lf 1630343) (lf 3178765) (lf 1630343) (lf 1630343)) (node (lf 11879653543) (lf 15704719384) (lf 11879653543) (lf 11879653543)) (lf 141300197744829) (lf 9298167940976811344076)) (node (node (lf 46732801122323) (lf 3440961) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446957) (lf 125357211287616) (lf 62126769446957) (lf 62126769446957)) (lf 13490495625) (lf 195719848296484)) (node (node (lf 102815008792731) (lf 3187075) (lf 102815008792731) (lf 102815008792731)) (lf 31339638497305) (lf 123709085573325) (lf 139104127639757)) (node (node (lf 7084274890716363292816) (lf 13422878792) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810925) (lf 136903762026649) (lf 140754200232120))) (node (node (node (lf 1679505) (lf 3277079) (lf 1679505) (lf 1679505)) (node (lf 1053944578930204834) (lf 131952670539816) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624713411) (lf 123710025195727)) (node (node (lf 7822122132367603810436) (lf 3178833) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 14227783764) (lf 12282388627) (lf 12282388627)) (lf 1053955576194228418) (lf 130857051930790)) (node (node (lf 6241394717) (lf 1106053) (lf 6241394717) (lf 6241394717)) (lf 136901614297241) (lf 12544200349672429617172) (lf 16175194347)) (node (node (lf 55528088969251) (lf 16912539772) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472861) (lf 122610379350219) (lf 1153060608667254972))) (node (node (node (lf 1302663) (lf 3211559) (lf 1302663) (lf 1302663)) (node (lf 12685025453) (lf 138550545711156) (lf 12685025453) (lf 12685025453)) (lf 112713432342723) (lf 12986944728738600517664)) (node (node (lf 819742003734659206) (lf 3318163) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 846777897163571348) (lf 17046683734) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906513101) (lf 16174882985)) (node (node (lf 2214846491) (lf 13422362629) (lf 2214846491) (lf 2214846491)) (lf 1414164371881812010) (lf 972894631594852500) (lf 62129856716849)) (node (node (lf 6641602578041397330052) (lf 13422960712) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705591) (lf 53332555817037) (lf 141304359002305))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304358904001) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 14630469649) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 51133398294557)) (node (node (lf 1695919) (lf 3408169) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 116560447045686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111747322053) (lf 141302345490649)) (node (node (lf 48930482233365) (lf 3490145) (lf 48930482233365) (lf 48930482233365)) (node (lf 3825655831) (lf 136354072559706) (lf 3825655831) (lf 3825655831)) (lf 1695823) (lf 130307900334283)) (node (node (lf 6375858207) (lf 1089622) (lf 6375858207) (lf 6375858207)) (lf 105016045559963) (lf 12617996333166656798742) (lf 13577312605488510795824))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 92369177608216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588483047582) (lf 139103053766869)) (node (node (lf 12013707411) (lf 3522869) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (lf 1646665) (lf 15369789635)) (node (node (lf 7969822190145161576596) (lf 3482023) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339772813337) (lf 16913350780) (lf 31339772813337) (lf 31339772813337)) (lf 16040714439) (lf 68727060930605)) (node (node (lf 35736342732825) (lf 17046741118) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026781) (lf 48933972287513) (lf 991287))) (node (node (node (lf 110512261243017) (lf 3326221) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204361732267) (lf 98967321215016) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728441) (lf 9298167940976408625308)) (node (node (lf 83418980732527781374738436) (lf 3342661) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783085) (lf 139650862661696) (lf 106114751783085) (lf 106114751783085)) (lf 113813212455107) (lf 15906676933)) (node (node (lf 102815008776339) (lf 3441021) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023577) (lf 8855446076609906933904) (lf 139104127590605)) (node (node (lf 2885984291) (lf 14630838362) (lf 2885984291) (lf 2885984291)) (lf 106115557187741) (lf 1117015867454554312) (lf 208915598639164))) (node (node (node (lf 1679517) (lf 3490073) (lf 1679517) (lf 1679517)) (node (lf 3288703013) (lf 102266661453876) (lf 3288703013) (lf 3288703013)) (lf 15235375299) (lf 140202699612367)) (node (node (lf 47830433718291) (lf 3473749) (lf 47830433718291) (lf 47830433718291)) (node (lf 1387141674337476644) (lf 131955623329876) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 7315529805) (lf 2040049)) (node (node (lf 10537361557) (lf 10201636888) (lf 10537361557) (lf 10537361557)) (lf 136901614280857) (lf 121510599237843) (lf 140203907735759)) (node (node (lf 55528894308389) (lf 11274616849) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697948) (lf 122610245066955) (lf 141304358887615)))) (node (node (node (node (lf 1204359) (lf 141304224751809) (lf 1204359) (lf 1204359)) (node (lf 10846928735012546469894) (lf 15301640209) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 140200686117047) (lf 68725987057749)) (node (node (lf 270353) (lf 3522857) (lf 270353) (lf 270353)) (node (lf 7449485359) (lf 125356540198966) (lf 7449485359) (lf 7449485359)) (lf 7822338331541218279556) (lf 141302345474209)) (node (node (lf 84628054252200188107194376) (lf 3424613) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015777091751) (lf 15705309280) (lf 105015777091751) (lf 105015777091751)) (lf 7449747535) (lf 131407411765419)) (node (node (lf 14966595743) (lf 15033475168) (lf 14966595743) (lf 14966595743)) (lf 105015911276715) (lf 66526426882133) (lf 17248952559))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 89462576903014139050622984) (lf 105563317338136) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738221944865) (lf 123709890928845)) (node (node (lf 14161207443) (lf 3440955) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 138550948364346) (lf 16040583343) (lf 16040583343)) (lf 12101460469257547055112) (lf 1859747)) (node (node (lf 1269787) (lf 3375481) (lf 1269787) (lf 1269787)) (node (lf 66524816023607) (lf 139654083887216) (lf 66524816023607) (lf 66524816023607)) (lf 53331750412361) (lf 13429788191944442740780)) (node (node (lf 87045020344130017658339344) (lf 11275395112) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860085) (lf 66526963769369) (lf 2039929))) (node (node (node (lf 368657) (lf 3260687) (lf 368657) (lf 368657)) (node (lf 102816082649251) (lf 109962437656616) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545760) (lf 69825498701915)) (node (node (lf 117108525670547) (lf 3424585) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497287824) (lf 123158724870216) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129206375243971) (lf 1062975421309026468)) (node (node (lf 837756402579759250) (lf 3359103) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974297) (lf 14295916691) (lf 8855504637150434525356)) (node (node (lf 15235063971) (lf 15301927012) (lf 15235063971) (lf 15235063971)) (lf 139100906021045) (lf 52233044189211) (lf 141304224653501))) (node (node (node (lf 385041) (lf 3277083) (lf 385041) (lf 385041)) (node (lf 7315365933) (lf 12080300084) (lf 7315365933) (lf 7315365933)) (lf 55530236715075) (lf 1144037465621479582)) (node (node (lf 84023517546408279781031942) (lf 3424599) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363464596172608667668) (lf 14630469718) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 100344827939109294114947140) (lf 2039977)) (node (node (lf 12684894365) (lf 12080685108) (lf 12684894365) (lf 12684894365)) (lf 136901614182553) (lf 117112149942421) (lf 16040943791)) (node (node (lf 125905424130211) (lf 12214255633) (lf 125905424130211) (lf 125905424130211)) (lf 1564735) (lf 999920078253867210) (lf 140754603065534)))) (node (node (node (node (lf 1597587) (lf 141303956119745) (lf 1597587) (lf 1597587)) (node (lf 11342766243) (lf 16107044881) (lf 11342766243) (lf 11342766243)) (lf 105015911309471) (lf 68725718556749)) (node (node (lf 1319057) (lf 3457325) (lf 1319057) (lf 1319057)) (node (lf 4228243495) (lf 138550679928886) (lf 4228243495) (lf 4228243495)) (lf 8412670172896167501956) (lf 9445746397716005191888)) (node (node (lf 119307280507029) (lf 3309933) (lf 119307280507029) (lf 119307280507029)) (node (lf 855785096552530086) (lf 139653010145376) (lf 855785096552530086) (lf 855785096552530086)) (lf 14027448523) (lf 1071986469458493610)) (node (node (lf 12819095703) (lf 1917061) (lf 12819095703) (lf 12819095703)) (lf 855787295844221098) (lf 53332287348761) (lf 16174948529))) (node (node (node (lf 1122439) (lf 3178761) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218145800) (lf 119856968712216) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 11806208975238779502624) (lf 139103322218653)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 12885606464) (lf 62125695688745) (lf 62125695688745)) (lf 14564270279) (lf 59930162274341)) (node (node (lf 50031738707987) (lf 3473785) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542185) (lf 62128917192781) (lf 139104127639781)) (node (node (lf 123708011454623) (lf 12483354682) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311925) (lf 123709622493337) (lf 17249018041))) (node (node (node (lf 9887797121271134814212) (lf 3227925) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 837765199746654370) (lf 123156577386536) (lf 837765199746654370) (lf 837765199746654370)) (lf 1597507) (lf 52232909938767)) (node (node (lf 117110136316053) (lf 3162443) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 136352864600136) (lf 12148170899) (lf 12148170899)) (lf 129207314800843) (lf 1958055)) (node (node (lf 6241361947) (lf 3506559) (lf 6241361947) (lf 6241361947)) (lf 136902151184567) (lf 1744981) (lf 69826572574799)) (node (node (lf 15235113123) (lf 16107233392) (lf 15235113123) (lf 15235113123)) (lf 106115557138589) (lf 1558296054712582170) (lf 140754468831420))) (node (node (node (lf 1302673) (lf 3391779) (lf 1302673) (lf 1302673)) (node (lf 12684992683) (lf 15704948788) (lf 12684992683) (lf 12684992683)) (lf 55531042054213) (lf 53332689952801)) (node (node (lf 711652314142883974) (lf 3440987) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916265447573) (lf 16107044950) (lf 103916265447573) (lf 103916265447573)) (lf 15906480331) (lf 16711983273)) (node (node (lf 14832607389) (lf 12483338298) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 121510330671253) (lf 17114718383)) (node (node (lf 99517413531813) (lf 12885426193) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956091) (lf 999919527894007962) (lf 141304359002361)))) (node (node (node (node (lf 73733) (lf 3162371) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 16912449553) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833775) (lf 123709890977997)) (node (node (lf 1543675923) (lf 3391797) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 116560715481146) (lf 11879702695) (lf 11879702695)) (lf 13490512067) (lf 9445746397715736690848)) (node (node (lf 101715631349909) (lf 3342703) (lf 101715631349909) (lf 101715631349909)) (node (lf 855784546461073558) (lf 138553766936676) (lf 855784546461073558) (lf 855784546461073558)) (lf 13893198023) (lf 68727060930661)) (node (node (lf 1318945) (lf 16644087928) (lf 1318945) (lf 1318945)) (lf 855786745484361882) (lf 53332287332425) (lf 1728691))) (node (node (node (lf 1122313) (lf 3195149) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 131951596797976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389089) (lf 8265136760400524181660)) (node (node (lf 29139004497941) (lf 3473729) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446953) (lf 15705047104) (lf 62126769446953) (lf 62126769446953)) (lf 7969930299079227113608) (lf 1603340847750348836)) (node (node (lf 120407194837147) (lf 3219847) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119913) (lf 123709085573321) (lf 139104127639725)) (node (node (lf 8264866511433774596240) (lf 14228185172) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570810909) (lf 136904298930377) (lf 2072701))) (node (node (node (lf 1286277) (lf 3375385) (lf 1286277) (lf 1286277)) (node (lf 1053944579064422562) (lf 136350717116456) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15235326147) (lf 140202833862875)) (node (node (lf 7822230220957683957892) (lf 3211601) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 119860995244116) (lf 12550824099) (lf 12550824099)) (lf 1053962173263995074) (lf 1974501)) (node (node (lf 4093878293) (lf 139269) (lf 4093878293) (lf 4093878293)) (lf 106115288703129) (lf 1531274456747122708) (lf 140203907735787)) (node (node (lf 29140078338083) (lf 17046683655) (lf 29140078338083) (lf 29140078338083)) (lf 139100905971885) (lf 122610379350171) (lf 2089087))) (node (node (node (lf 1433735) (lf 3227943) (lf 1433735) (lf 1433735)) (node (lf 15906250925) (lf 139650057355316) (lf 15906250925) (lf 15906250925)) (lf 117111478853827) (lf 12986944728738332016672)) (node (node (lf 1253401) (lf 3375457) (lf 1253401) (lf 1253401)) (node (lf 828761849185206420) (lf 123159932829786) (lf 828761849185206420) (lf 828761849185206420)) (lf 14832738501) (lf 16711753897)) (node (node (lf 2214846487) (lf 13422862408) (lf 2214846487) (lf 2214846487)) (lf 1414164371881811994) (lf 990909030104334484) (lf 62129722499121)) (node (node (lf 8412490009117514285188) (lf 14227767313) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705567) (lf 68725987057755) (lf 141304358969585))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6b44c6819f17da25b401280230042007c3de8bff06b625f44b482b50472221c446882b1062227c47188d305de12cc1db852d13421a842fc86310ab90ad60118021085e0afc177899911461bcc41789911222304a09cc971027208d65d089788273007c010810f10ca20bc468888b12e2008c3de8bff06b625f44b484af046a08e415a8138847708ec5e84c2f876e2fca11dc23b035a300a616c79d0e2908ee601801f0042043c432882f1116218c41688bd12e208ec4b68bf3076e30ae4d0842d8fee10b211dc023003e2f1c28582d106a20fbc1038435074208d417d823b12d12f8e471882b119a2f8a614c3210f79309e4718945120130964c68c23930225f45dc88e310562f964668be498431bb44be4c1f85a22dba60ec2bf047116162c2898498370f3c3ed4c19829a0e7a60bc3d90fb1223e419888e911324d44444c1585de301c3e3405397622e62000c9850002014a609c02500461af25eac74317a9304620788a6980f2d344504001930a03ac4b880010b0a038c6038c0b134a303c4bc840f178e2fd65fa896c981f0ce41a1896d12d208742854c0d969a2392605c7a9130930265dc8980980f007c010810f10ca20bc4458bcd12da2184415889f00460baa5e5c40317952f36011801f0a16081c5e64c0585b210641cc4bcf8a16081c5e74c0392f23006401842c97ff0094011801f0f7a0d6c1ab86f90dea25a44bc899913220afc11c8bfd8d7a2f744434bfb8eea1fb25fcc3af10992fde10e8bb697eb0cf45ef4bf38046008400f810f05de2f9c4304bf1855602225f7c82d12052fb61a887bc97d72f9c45d4be986c21ef25f3c945113d2f96012801f17c71b9c259853913312f764a2890c97ab1d140354bd39272219e484886696cb222c5e9843890d720b44994105927a21aa081c2d3073100060718103020a00044c280eb16ca25e44b8819f17aa2f645ee4be18046007c11a8bdf8dde25a25eec98d12f225c4097802300421e944ce8357178e0c6418e896d0f3e0b64411897517ba26841d782eb114220b44a387c70bf217fc4c4899509b217d25eec961101e113c22983db053e08f437382ca97b70b6418c844707312f564bc8971033e2f545ecc40f08592f564bc8971004600843d2899d06ae205c5e3844f12da0e845ea82ee97af0f3c1cc4bcb85b20c625b2cb65035a26344c280eb12e20004082810301c6008c0108ba7133a2f2c4d08bd1179e25b45ea83b705dd2f56011801f113e22944158831110e23a45dc89810b6a1ef41ad823512d12f465e8898c97a720bc45f4bd1900210b25e5cbcb08592f3e01280230042007c28583510f7a16d44c0856111c620ac4438bcd846a08744b44bcb901a25844ad841f0842022433187ed0ee226525e4c48d00d52d964c281ad131a2d942164bc785a20d4418c4bc587521f1a5e1c82f11152d963d2899d100225844ad87f10fde19945b2899497831d240354bbf8eca1fba5dec931177725144a14bb9804a00842b0495988122d62440c881113d229e168834b0631220641588870469209e1a9830b881e0c720c2c54b0309014e3d2899c8003014c00089690f4a1bbc4ce420d89b217da0c2c61d0be103be41988a680070f6c035400180a60614001800112b20c2c077885d104e22041064bb785a20d3418d4bb5906223a25d9c80f0f792ec62b08baf9222249c4734bad85d623a45d5c9091149257e4a288e2929f2dcc451489392a2253a43fc935124521b6449813a909b17fc3e3482392b60074108c2dd05b6006a09cc95f0006256403a8211109a0156496887e80a701541038103030a038c011801f130a03ac4b88ba7133a014c11c88871056227c09c442d8f52269209cc50b174625b2029c20712e210b4146850b12da014c0118021000600044ac82eb0422227443e8835104622ac436813905660df25d4c83511552e9e3d28984974b1ff43ea4ba3804600841754ba186ae1ef2216c3ef085a0c741ab897885670acc0cf83a1085e0ebc4bc89a106ae203c22a4b9f85d625b2448c83111a50a4639b87d680ab0c2c148805500062564108887d10462244121455d8aba2602257c025003e12ba5cec3d908a9224e43788271126090a285c2d106a20c6a257c4af0a1612ca5cdc3af05cd2e6623b86bc972f05dc32184f50a061c625cac8010b861ef25c9c0d10af52e1e27a8b8697231ddc2938088971f095438d4b8d8ffe1fb25c5c24f073d2e2627b85f4970f13dc3ea4b858f3e0e2c2f84b838d521e825c0c7670ff21fb25bfc0b70abd2df60ed86ce96f702b43d04b79816e0baa5bbc17707312dd60a685f096e720bc4884b718e1a1fba5b7c6ab0f41207e00381e9103d2db6315806a96d70f4c5ae4b6985be0b8400d4b678e2a1c6c14284f700d52d963b987710111212e4258b6380ae20fe411883e96c31ac426c871896bf001c40fc057103e24f441e48a992a222a25aec73f0e7a01aa5adc4d70cce17ba5acc2d307860e625abc71f16ab0edc3e24b5388ee2b3a5a8c4d308d12d3e4258074969b20b44a34b4b88be11743894b4983da0bfa5a3c0d70af92d1619d8a8296872a0c5a0c34514912cfe59f8af10b562b2a59fc5950b322b3a59ecb3b15060cec5324b3b86520cbc5344b399672168456e859515c116862d0858f15e12ce65748af90b162c4a59bc029014a059c0a7807700d5) (ReplayFast.packedGroup 6 0x168c6074c3d81860baa61dc59f187314e433d4c3783ce0b9c4a78b98986b1aac3894683940a1a0c43fc7a914491a0e02e80590d06191c32f86448d0701dc03d86830cda1774502887f1812281461a82db180130d63fb8a150ed61e7403c805b0fde1c6c1c7825690632e9c418892890ff21fc5b78a1497ff030c1a889ec885b10b44714bef97fe2852341ca050d062fba619c2d118631a8c3d04c25981628725f7cc25181124ce5f78932984b01ec03b805d00b2309434286710fee191a612c7bd140a28042fc8c2513ca0d746004c25984a27b42c880c30abe23a441888a50f5a27c41ad89e911de30be3708a1098571bb437086e713fa284450c8c158082079c60e4c13857e08da607c1ad0cf9302e3d28a0490ff28142fc807b00ee26ac02e80590bb61914339863f0ff61a0c43f80af01fa304c6058097012a300c607812c90ff280404b809510fe163c2c88a1d13ca04944458c0290ff305404b809510fe27940928c25180521fe5008c1510fe30bc2af487f94021e7c60a887f185630be0618c2513d921fe3f787ad10fe27c2615c8e91062229419087a50f5a309450e89f113da0d5c20c82e913f20e8c4fa4c258f4a1eb450e835113e1308e03b8059184302cc0a84c158f7a3022609c077135602bc07b4c0f86ba3022605c88b18131e9450e4c0380b2258c05480de98031eb44f8495b80f601e402d87ef0fda1f5c3ea8c01070a095c0ea81d712b61c4a600c07b00ba1c5c38a85dd08ce136a5ffc09b01321d7c398879897eb0afc3c14bf388ee156a5f2c3a105cd2f8e32f869c97c3154c0a74bdf87421f6a5ecc2230db92f5631087d881d306b40744bd189ba17da5e7c7f90fad230e3fc87d4906720cc4614b4d969a243a5e6c35105a20bea5dcc5390f012e9e29c878a927f11d435c487f8dae0c7a431c5f908d615fa0d3c87f10c502fe0d380bf02112086003887d127e2082425c84b00e909ae135826708752e7e05f82e896db030c2b049a586760e8c173483d907a015a4d0c40908a12666061855e930311dc35c497d97621ae24bcc939176a157a4b8c3b70f8d25b606182e892d311dc35c8baf0ab5256e3d0846510ca17843ea4911929e1aea486c3f70fc523be06181e7067a0baa46bc93d11ad0f9e22e84f309290f961f3806507c90c460e5831105fd234e2a585f091a31f643eb863b17a9000e1ee8002913f0d4c18b4865970e136a42fc4ff091d20be27f84949047160c3a38749095e01ac2c2c3dd0fb1160e3ea87d707b612ba2b2c33d0082043a257c62d16d912b620787f0885f0f6417e442d9056240433e4307924e2342119c4af0f6508be318848b0b0100764af893080032674117801d000225946148025003e10b200ec22f133a007419080e3004a008c010801f046625e440b880f102a26344d08999060e25c45e58975075e0bb444f88a3105620bc46689110aca25f429c84ad0966160c4c24233866e2f7a00ec96d045e26744c28c0306421ed4000896501c625844ad8023003e0074215830712e22f1c2858207085e26643778969057e08cc443882b11c624342b2897d009604a406b89810b1a2ee2217c6fb085d159637a885e885f1ed4000896501c625844ad801d10261be4025812b025205b40c681c0845f2674117800112ca26142b28025003e1ef4216c5890b8a170c216897d17c62632216c5890b7a3022177c75f171908be4ce898517a2300c2c2896d0002259411785bd130223bc615422f973e16144b68023004208bc2178980845f08bc4b8858512da10b433a80230042268443283b70ffe0bbc4698999114217e42ff882d1312251c2a58b570af2264424286c110461e82117c58512da008c01082eb113e2284415882d110e22ec4a387ab134a1fdc3ff822f134226644b48b570dee26425cfc593184115961ae87ad12e108be011801f0ffe266415f822f06121fdc2b2843291df0edc30788d290cb10ac0118021134220641db8865129e0bba469c02300423052455c93511dd161600089650b0a25e446988ab17d200044b285bd0b8a170c61248ed92a223b2469c58512f230044c24585930a00044b283670b0a234c3d489a5172a26343de85bd0b8a308a469c585000225941b387b5181626945ca87ff131a2664000896506ce038c4b0895b0046007c00e88d312d20afc11c88871056238c5dc898101ae04a4376804a91a71bdc37f899112fa304c5ee8be491571624445c3670f792196379885f9826264229ec53d0a0900060008ba71339214e35287a0906b227c415882992621eca2b2c3b7134115763b287ec895f24c415ac82b11c61582159c2d307860bea11dc0751052214a000c00117ea038c4c280eb12e20004607897917b22f1a09cc3af06fd03a629c867e8003007c010858501c626140758971000203a411d8139056a25e4257810f0aba25b41ab8bcb12ea008c010801f05d6227444f8835105622ac4438be10dde081c4b4831d04720fbc159837e8abb2614075897101c600042c280e9047604e415a897917b2229a257c02300422184432882b105e227c4458bcd173d0ad60118021056a06b44c685b513022f3c4b6842f975a2ee215ac0250042007c087885f10c2219441a882b105e23cc471888b179a25b45f98c2f074226843ec85f90aca26042da8627131a262411ac64b0ba504e64b88139046a)) (q (ReplayFast.packedGroup 6 0x8120e0c097038112560168494892300b42484497805a125a101c02b040507fe01581fe840300ac10041fd805607f2673c09719cd33e60148cf8994313cc65043e7805a0f9a692c2730599348e0d68339086934860bb86471a3f01a41f64d1d89ae17ba68dc4d70e31346626b87129a2f1ea456e4d1589ae1aac3b687129a271aac36e4d1189ae14aa687c0470259343662b87c4926b1c2c2fa48a1926a2282685c165089d34260b583989a0f06541cc4d058e661cd40354d0396ba1f5a680c24d072d2126424807488f709e412c4459896212cc22c847a99ff18541df87c6908b015c47e884499fb17fc56f4925924a249c482489b8f5a2b7241fc2c100ae20fc44d4c2d985a0e5a67dc3c90fad33e6052816701bd33de0e6820299eb074c0e8839699e71e7435286a904b20e5a678c5ff0f8533be3d68a8699db09d41cb4ceb8ed61fd2674c255072d31ee1708c7a99cf06240b281be99cb1c7c3e24ce386a63362670c71f19b9337e16c8cd899bb1e0c3e28cdb977624823a6c39f072e05a45b3474b8e9601a43a64cd9843a0c5a66bc3fd06fd335666987ab0f5a2bf2669ca8919a31ea454c4ccf95021eb45504ccd8f4a332e3d38a889993088c18f4cc780ce01943a74cc58a96189c3ec88d3198717bc1428169170e01aa610c2d90f420e5c1ce8417184133061548258997f18ec31c806a997b18d431b806a9977111c21e83169973019c03483e2996f162c2ad4cb585fe0bec0b980dc99671034079831899632aa41d48abe98570f6461548e3928a238c2ad4bf180762fc2657c76908361fba656c47715a532ae014802d0af932a62cf8bf297df1ffc5f74ca793b60222652c5f10be6119426e4ca382d217d2424c93d1091253e0f386b9129e0b9a650c45d09b9327e58385b915993276014802d0afd326e50289691811217603a80ed109e247442e4baf8ab62ebc35e4c9988320c7a64bc7f70fd9325615f878a99231c7c23b87c3181a156a472c93511c92da61ca87a092d31a2c50285f90dc21b9c3768a11143227f46488a210e3e2da4506861d140216344b44b698dc228443738a191922288438f805b00ba1d4c37689fd142a1aac345807900b2258c4d585f90cea14e4323854b16d21d54649c78118bb31744904c918dda27f43708a110dce2854502868b0ace17e43108627141a28042c984770ab6238c4a2890119221fdc6404c91943228943298c3a991f1f0c646cb4d0d75243e49a890e905b251c49a882c919f24d44674b698f421c4c38a84d903aa2da2645c40f0e193226388839e990f1aac50a4c858162053a108c96313560842641c07700b20b6416e814e92f325e43d94c818ed61fb263fc2d10f4131f616c87a098f702ac1cc4c4198822892345c68b184915763fc855c85c70b8c3d04c2b879e108a345c5670d16308c6154c7998d622fa638c6e714311a2e502868b0fee21fa61cc59318711a2e2b3809b0d16025c02c805d18e131de43587b2977b2f145de87b298eb0b4c4294c738b621eca638c6430d3e31be50287a50f5228744008a2498d7249c4924c698a7212aa633c2d30f412da65b4825698c71fec34f4c5985ae1e82345c68b14092eae2af88e991d22eac1744c2b98562892345cc590d16159c615887e973b026404b83611739316e00a80190aa9316602c805d0c86159c6058a1d140a21fc3fb8c2b8d061fb2611c7a9140924ce0d6867d12661eca5b8c7fd0959241e48489069287005c0a68bd0905b2284174482b8f3e13645b083950bed1c363d389f08d071dac50a46738f4e28722b3c5f900ee26ac3248683140a19cc62d8a191816287463489f918c627c4416835105a231b44f285670d0a1fa45068bc70b2e31ac07b890101a220ac17e894318cd159e63189f1105a0b446058a1d06a231a4339868318b201ec03c807700b601645f685b50ae6159c33682fd05fe177c1f487a108321fbc0e7839f0e1a0962416cc6313e231a43398c5900ee017402d805913da0fb441689f5180a0b6420c85df02a2308c32180150d0a01e402d87a1072e2dc412c482d98b2288463489f9076e318c4f88c0b143a1a0c62d8a19140a19242fc8bc51286251c415882d110e24044508c6f141a16d434287bd06420d741ad89e5185627a2637c097012a31c433d867d0a7206b44fe89e50b7231ba638c097012a16242cb859313ca27f4637c35d025a1bfc05b89e9066e0ba2636c097012a0d9c2de8c5298d7025c04a867b0cfa14e40d689fd13ca16e41b38c5298d328143398c0b143a31946004c678742316451085f90f8d31964018099012e103c1ab845298c30ebc3e34c5b8ce6281462d87ff1811316e62c8a210ce628142fc809b0132016c02c8c5b13f2318c4f887a5143a1bcc37d8a1113d231946308947105a243c50a875f0fde1e6420c871d07d2310c35d89ed03b62f32632c68318b228841d083b713da0d445f682d10ae60bf2631c7ad1409316e62d8c0098c3026c04c8c5f0f95316e2078c5b0fdd317e38e8c5b0f31317641589430f85316e3af8a1498b31a0c03d80770c4e18c433646738d0601ec03b86710c3a19ca62bc94d01de0b9a62ac6ed13f9314e06b812c98a30edc33e87c7189f2eec4804c4d8dde27a2625c5390b5619ea418c831120d31261f78783188f1d543f74c458ff22fba621c1e70d7531063d18a1c987f) (ReplayFast.packedGroup 6 0x2b1c1f88a989bbf023404882389bbb0a3c14c82309bb7162c2af4dd988ee1afa2c2c62d0b09375e4c98737132d37563c18781056e35ba6e9c97b16ba2afa6e8c0c31a462fac1744dcf8d66092c38a4dcd8746069421a4dcb8026003c01d4dc98d4a1cec3674dc7808212ca662c1e70d7d330e3ec87d5198617c2651c6270fb21f54142854b193a331465187370e8e01ac0b481730bea15fc6e2c5211941328e31387d90faa0a142a58c9d198a328c0b9806b170e17d40528d5299470a142a58627193a15ec2bf85b90a021244035845d1945370e3708abc9b8314e42d6867a9b7f168c4cc45338bfa14cc33d4dbd857e10ca6ddc3ab1b73078c1734db7857e268a6d9c7371b6632fc3ea4db5964614e45694db38e921a943eb828104ee1b3c38a8719090a148c4324db1984e156a6d7c1770c7d36b66d68ae10b1a2b3a6d6c58b0b262b226d5c2bf066e10ca6d1ca05130e368a6d4c7ad1525369e15f8ba69b4b153424284689b47364c57a4da18b7a367e1ae87bc826f04dc5af4d9d8b7a36326cdc9a7144a2ca46c98ac69b3314e42584d97952225cc4f88d929b2b024c047867e9b27361431d863916ba364600187d69b1f2c34579864b160128265048013001e004445b4d8d86da1ef26c5cd1715d936265908d878f522bca6c2c7d50fb20f745ae4d83840e08da6c0c1af104a21d2456c1af098a22b443a4d7f94e2192c5374d7d8ed62bd26bdc5fb0abd35e66bc8333067e29926bcca47065229226bbc3a3136d35d66ba8d7715fe19645784d778c9e194c5774d75962e2bf43258b0a848f091c38b4d73962617fc5834d7184aa1d326b7c5370a62212a6b6caa9157e0fc41bf4d6b8f4e2a626b4c19502a1359e58b85ff161506fe0c781be9acb12343674d6385520ab40ec4d6184421b726afc0870a42357638d89ab04ad356e292852108d1356628d85469aaf2c3c2ff8b0287fb0fdc1fe8a829aab1eac5484d53832a053a6a8c7ab150134de69b8b22966f003435289bf166d353e29c80410961353604186709a9700ac01482fe8cdf1acc16a87a08cd719bc042866a9a93020403e86708f1f1e3c3c987129a8f153435887a09a8b066407b4d43890e12fa6a0c47f097d27762ca89dc9a7f066407e4d3d85fa0c0c16a81fe809702540254d3b9a7229241968a269a730d0c1958a2a9a6f1c7c58c4b378a961a9424284d90afe1c4c4d585f50e722cda69aca8f138e29922cac59515e2167451c4d338032075426d871a9a631ac4359801a9a5f34b432185789a5b15f40ba85789a570b5c2a787a0937f159c31289be8b2b16542d78a349a53249c2ca89629a4b22dc2ff892699ef117424089ca937b005416b89bc999331843e1871f14e9278636e84b70e0127765898af90b2e29024edc3af0e3e271c4ebcc070f89274e033814e939f00f401d86dc93971c4c4d5875283fb07340fe49c783ce2e6a4e1c71313561d4c28085030b0126fe2ee8629135601aa4dec0d113730bfc17e828103fd26de19b89b383ce0b9a4d8c3f1065610ca4d7c4d908d126ae38982790e35268e0d68343087507f613a81fc9317079435d401b9336006a4b1c987135525464c18950928b25ec4a2493d92e624f2496c9a31259249e4c78926923b267c48e4909934e242247ec99711f923e64bf88f891eb25bc47a48f392ce23ca46dc99311b523664b588d8918b25dc46248b7931622da044c963011122c64b188b0806f009c01b49ad805633da4aec29d1a49012e013804a8093009c0244045811a0112021c08d008501160178044808700bc021408992ba0222009c013011100460088088801f003c044401b93ae006a4d5c9c3003525464df801a928b26e400d493d9366006a496c9dd0035249e4e5801a923b276c00d490993c2006a47ec9d3003523e64de801a91eb26c400d48f3935a006a46dc9cf003523664d7801a918b26dc00d48b7938e006a458c9ab003501fe03f801a80fb01f400d403d807a006a01dc03b003500de01b801a8103020400d40398072006a02bc8b700ad01d647e8074908724744214825923a2092003c91d000d22b648e88d890af24b442b483b925a20ea43dc93d10f507264a281c8912f251447a4877928a22b2434c95111e5214646288b0909f23144344847921223e2138c92704e113be46d84ee84e3225c13841c990ee072203ac85100e9210e427807480af211c02b48419082015a412c84300ad001e4128006971f1acc5c74c8f8e3e323a4a1c553128502fe19c80be86230b6c188495b8fee256a5edc41917b532ce16d8cc897af0d546594b9185a62f5a161c03d17210b0604882c2835f023c0d741b1811e06c2063c021018d082e04882c083d7008c0f540ed806203b2019c0330415083e019820e893b00d424e453b812614ea022c01f0089010e00f804299ef09d467b4cfb901e33ea693c3610565349604c8d24973b203c5ce485f805a217a417c02d105d151e04d8546894b00f42524493805a124a025c0370095152604d85488a83026c2a04545813615122a1c09b0a85036e01480da81bb00a406e40df8052037a165c09905950b2604c82c8859f026416741bd812e06f2024c0370091070e04b81c2837f025c0df40f7807203da07dc03901f503e601c80f8844f00ec11340fd807203f2247c02d091d038601480e0859b026416642058056))) (q (q (ReplayFast.packedGroup 6 0x26c615f89b099571e7c2da8caa9baf261c6eb896f1d6f0b444b94dd7864206fc01480271bae259c2e1812d037638864bd83370ded375e19e86f78dde25aa178c1bf130e1e7c006800b001220347108c9d0faa1f644c1871d07420bc43de85890b8616fc479897f0f5a24f416888f50186375c19e896b0dee264c4bec47712f9375e74184771bad0bc60df880d1c421f644c382f112e53ac60f382bf1ca622f421942f185e2018402f82d906ae0f8a710c00d001600247108e318dda23e2710ce210bf2261c0df8631130616344068009001a002c718899308ee1bbc46c855b11ce2dcc35c8baf0e3a079c3eb82f112dd38c63ce8e309c43261c0df863113060024006800b0bf220343ce806300561ef42e185bf11e625fc7588e2113253ac63de858908ee156c473830717862dcc006800b00121eb449e86ef0dce0b4446c801b11ea01046e3833d03ce33143bf82389d5704b4094818b038106fe4c381bf1d2910b62c581ad085a2662718c00d00c600ac710c6b51bae38820dfc9871d4206fc004800b001a38c44968eab0fee1e7c02f80631d621fbc2948777011219a40cc863f19563a3c3dd86d706393ad60448eb38ee6265a758c9870012002c0068e31125a3aac0cd8eb10112107c4b94eb18fd61e740058d5f132d3abe36e8ead8dda1292755c7f7192e1fc41578775011210847474ea981121dc44cb4ea7989e1f2a752c40910061fc2718c987131e06fc2fc805f00c61efc321879f0c8e32ac2dc8e309d430b644b94e3192fe1b844c9800d001600243da86e700361c7c7508e3118713a863cf800d00c6192432989a70fda1fc43b587750eee137404481930bed06fe4c789870f3e00340058009193a260c0df892d1d1e3a8437089929d43002c004800d05a223d4307858b1d4223640f386ed12fe11dc5d74ea38e3e006a750c60f001a002c00486fb0dfe006c648897e9d3f003400580090df61be446c8c3712fd3a7623c847116bd3a6e38e871f0d9e264a74cc7a9130d3a5e3cf81c103123a442f841bf930e06fc74ac7a9134d3a4e29085f4836700a401381b301e6048a0dfc79f193a018402f87f70faa1f6474782d105b20f8c5b88357081e2e843f7878d0a5206fc74980f30236022415184529d2700a4013831d02460ab40d98088837f0d5c030805f001235140df85c9063a114c37f82ad059525ce3d689729d1f3a3c4b94e91831e0702747c7ad130d1cee39d873900d53a361b38e8b81ae0bf2744c3df07c201aa743c3d107a632fc03585010fa93a1665186270fb21f541e883d30a0201aa6dfc5fb1b7d3a0e2c880c311d21582740c591133139fe1cc8277073d39f6081839d054e11ea73dc2bf0f1139e60f38e52931714ec4c588de9ca7243c35d44458c621f543ec82851ca601ac27e86970d42111473bc18f0379394e0b781731ca539d61a8834f13b939ce20c83969ce32834008800f124d39be05c881f83c2207a395c3bd0e561f12736c351062d399e01a8b631ccd0ace1af82b29cd71dd43fa4e698d5a1abc47e4e678a26061c5a740b981720ba25e4c57b0afa05dc5e44e658d921b2c2824d5d8f3a3572731c011002600e2730c1bb025916c6014802d0b01166e2d8859b15f1397e2da8ba09cbb024c04684b313f537ae31886350c421a2c4c180031569259640b8d9c8003008400f8001174637ac4b24e5b8e3e1e2a72cc81717411cb6422872c9caf250443485d090a321444a64e55857210ca4b6c33912d9394e40686310b021a8434d851b09f212e42a14e51850a0f8a727c4b508b61242726c54b0c3a15ea725c4611c93147c2524e3d9b0a18dc71e4e47816e1582722c09301221e225e0c7471781390e6ef81e7141d38fe3528737005600b43674e3b9c7e38ea720c029005a260c31885809c7f025c04d85670d4138f66c28d0307b632f271dc09701361a7a411c987140a208c5774e3988f21c846624e378c06156a71ac33f066e2b0a6f4cd77160108be2d9822e8c2b16cc30e854b1bd10ece30a83b30f8d37ee16d8dfa87630ec4719c7270f8938c662787c285330a3c14c82369c5f0d0c0d684389c5b1174715c4f30921262e4c58b629c5336642bf4e278e4620ee41d88409c4b14dc27587809c47152c313857a9087210c0d84e218d9e1bd42474e1f980e318270ec33d12d9386e2a58d749c3317fc70bcc611adf313c33d4917812635ba396c9170e59374619c8dd09c2b04a4095816d0381384e3e685ee91ff21a447f4dab87ee14ce1d18daa834719fc29981a3109538466a985f49c0338042f74e0f8aa60b743d04e038c02380a706c3f71c170e8c6914e098b2614e461c815d0cfd381e16d8e058d661e825c1c2db1705380e09985d29c0306542fa4843908621d26ffc67f09ca19f26fec2250db937ee10f83169b33059c05280da805f00d40178d9913752e7e39b86ce875b0eb45cf452f84821c52132c3b10f8a09941be449b8a5e126c2584df989e215026fbc3a9035a10d26fac9ed001e004c00888f499fb183c67e42938526090a6f9c01111b137c605080c69bdf004448e4263838e098c1214ded969a1f126f5c8a510ce042a6f4c48b0af1379e24285789bcb02f42af46798fb21f5c3a484ae8acb22944338bb511460c1c06185a3008211dc5f985650cf212ca6f1c1d104ad160e2c28b5d0b0537461d18dd09bc3) (ReplayFast.packedGroup 6 0x346a588f5076e00b44c98e830f79017e0058009001a352c47a8e8f005a264c3c6898312f606cc01480270cea3a644d38f2712ce3c742e2811b130e25fc091847701e6017c49683b70c1e32dc47289471dde31844cd88c50ffe3afc795405f9306002c004800d1a9623d44bd802d037e018402f80630fee3ad44bb83e307461f5c3ec8b950e9e18fc5b78ea90bb61fb275ac7f71d1e106475a4f279d32269c0058009001a352c47a8e8f0f1a260c4bd81b3037e03fc7938319175624b43fb8d450fe13c9e74783ef083237444bb4f1d80be00a40138eaa9e33002c004800d1a9623d42ab802d1326390464ecdd712591e36710800d0012002c793868f11e6261c6a588f512f606cc794898f035a327449687f71dda1ef445b85b90c9625fc78e88bd120619f433f85f90a721f543ec899b1e321e343f74f1d805a264c006800b0012222474dc6ef0dce236460a801a993b263c747800d001600243df83b7193a3b9c2dc897f1e3a3a6c630899b118a23f43ff875f1e5710643f74f1d835a252c4a689071066348c33e868107de14e478e87ff13353ca62da88010f793c9e006800900163b2a63bcc7711793c963fc87f09e4706cc3d9411b9d1e06fc02f811b0382063418c4f1f9d1e2e844078ee68d1f3a3c02f8029004e36842de812d025216c40c5868f1dce203c0e04e95881e3a520d9c1b31c433a644d3423d8f52258a0d9c00b001200341908ec1133e352c47a8e2106423b044cf8e8f081e200c11e81b31e3d08f67478321037e103c18b83191006002c004800d1a9623d4479833d12d608f4229818b01ed022629480889e43183c2ad4f1f9d521fba78ec6490fe1352e0df8d4a859b087466c82cd047d3c6e17f896e9e2f17bc787c5290e253b963b886670fe90b3615082cc9d8b10643fa402d805a1b844cf4ea7857e0edc66e45ab86a20bfa016ce8f005a0034005800900561b9446c8ee50d461b7c367801b0e3a3c742d583ef1e1e24b43d189a7081e25ec71fc2bf086637ae3e28751977622ea2d5cea7005a00ac35186cf0e3a1b8c4bf800d0016002436f801b1d1e1b9446c81bf00c2018c71f87550dae3b8c18b831f0b561d443d1876b134d16ae0718ee51d1e003400580090b561ecc49b893918d6219c3c18781057e14b429c8945131e3c5c1aa881111ea23cc020810d0216067c06184511bd6351434e4ea78d4606fc3d04e3f805a00ac35186cf0dc61b7c030800d0016018c71f8ea71e1e095c3a887a30e36269c3fa8d5f0bce136a753ce8f001a021c1128ea69c7f3c6c35186e3037e0184006800b073e38fc12c8087054a3a9e25286dc9c7f3c6c0df839f1e3a00b401586a30d9e1c74371897f001a002c00486df003638fc129892d0f46269c3fa86491d8a263c64e8ea718953c6e35181bf1e361e8278ec02b005a003400580090d461b3c74781bf00520e8418088f511fa38fc49683b7075e2514462840310a60e5c1cc87051e373c6c3fa8ecc9e37017c00485e91ad13c661d0897b1d1e018402f83ef0832107c210843507d202240d68ec7131d3c4e4038f129e2f3a3c0df802900560d2c17f4ee5837e0c8419f8ee49e2b32743e14f13881e1fba1b4c589001a002c00489871a5216741b489669e2323cc2ce8962851b0a5c14641c5838a0b9a146c28d08653c3e71f8996973f1a945cf4f0d837e017c03186430bbe19a43338efb01113a6e006800b00121f2c7778e9a9e170f3c1804e9b9d3623f435289929d8b198c7624f098c0a1f1a783c6050abd3c1615f85390f113ad63f787f10a523ad40df806100be002c03180830cd2065431f839f0faa1c1412c4db9876a36e2781c60f18c13c0641d80429dff22ec5dd89709dfb0abc2134efb84a6106c1cf4ef984b20e7277bc6490fd93bd60c580fc97570edc4ccc0c30c1e168c5d548e98186164447489989de711dc2b04ef1928e25c2777c71f0f95159606185649dcf017c016802900c615f42d8854b0c8538ce2e18ee69a4b089c36e43bd877a38ca272c47509ca12aa1b4c3691cc13276006800b0012263c64e8d249ddb00b40148eeb8c4e3ba62a5857e916720944594ee786da3982741c00d001600242e185bf130e23cc4bf84771d053906006800b001225442da8e409cc300a40138e60993b003400580090c1e32742a589509d6719943f84ea99d663aa22d5c5890b4a16ac720898e9dcb352c4b74ee385460b2a770c71911f937361fa8dcc803b00742fc855e82b710e40ad84329dbf1fec3f64edd8ffa1f5a76dc65f0fe13b663258c389d3700b40158e9a9daf24f41fb82d911893b5626b80889da7094c38a4c9d801a002c00485f90c1e32744a84ed1923a3b3e3d289629d9b1e8c4d341bf8012003400581bf1d973b0448e4ec9833606541cd4ec78cc62e02762c66501113b0e3d2891c9d831e944c34ebf8ed21d9c0444ebd902e2fa275dc891118115960f3856505d53ade1b787bc9d3f079c5cc4dd7801a002c0048817102625ec00d871f16aa251c655c6ef12e739e446c41bf8dc2264c0df82f18dce266a0dfc00b0012003475b88f5037e32ac4c1897311e6030c178892d1bae1c7c74f89d793ae0ba275cc9470f893a865b98cc49d3f261c004800d00160bc44968eb711ea0ebc75088c4972b1bcc74f899292e7261c5ca835d12e52e560df8987172a3a5275bceb7130d)) (q (ReplayFast.packedGroup 6 0x192c2fc836900361e7401d803d116214e461c890518d61b7437787550f12236415f88fd128a203c6c949778faa3b443fb823d847a24224b9c4f309b5259e0048d4886d3259c3ea88c306d125be0b4814e92d70fec76b4967801222c44b38009010218e431384db116232fc3ce82771dc1259e4688bcf06d3202c1b4481f8eaa1b723c6c71f0d7515ce0ba863f0aee15cc25f46fd84ea095a37bcd0311f91a3e0b581508baf002401d803d0b631aac3b586dc86d324743d18908859b1dac6ae42b585fa0c041b281fe804f002401341dd8e6e23f20dfcb5d11f906ce3fd87d482370edc3e5402d88f211c440f4027902238f2006c1e503ba2d7a005c0c305690026747800d00160024013802d12de046c1a8834f1e22247208dc11b005b009c2c4800d0016002401683210366267c2d889670d1e260c16681bf11f2263c730897b066e0da22d8c9870366267c747800d0016002419c85910b2e25144a8898f0b1f205c72f43698dfe25aa0d9c00d0016002419d833f128a0da44b5402d804e00340058009036600b448e858f12c500b60d98027037e00b44c741bf801a002c004858b12c500b60138589037e00b2166c00d001600242c68962805b00b44c9800d001600243de880d193906fe0d980271d1e0034005800906ba23cc2d38e30836700b44c980270b123a3c006800b001225442d885f9036624b40df82cd0f86251c760899f0bae0d6c4b945d79e321ef2166c027001200340058951036624b401689930e3e266c16681e712d61bf44bf86fb123a16644b142cd8012002c006802712a206cc49688fd0b1216c41668e20837f06cc2c48ee6836716242d8800d001600243188d29130e06fc0d9899e859b17e401689930f7e1c7c4cd82cd12ee0bc670f8b9a859b1d7c74784190fde1fd44028f0c837f1624006800b001234a478f899e83671624747898f0b2e259c1ae8f1c80571aac3b78ed2804f0024006800b1d1e009c015896706ba3b2a031c76b0fdd01863fc87ee805700340058009004e3a3c015896f06a23b2a015c009001a002c0d980610056222443586f700120034005802d13261bbc46c86e700363054718402b80c2265c45e8009001a002c01580ff059a24b474781bf130e1e3403182f1063e0fbc691898f1c823b0a178c0090016003407f802b059a24b421582e5004e3a3c10e83750bae0bc2031c009001a002c015895101fe0b3449686ab130e3bb403180f7010a136c3d2899f0bae266c398875d0e251e36004800d001600ac07f82cd125a261c48183a10f1a3b0a477c19101ed1e36004800d001625444c38eed116e009c720898f0c9606b433e85f90b621ee43ec45d7801a002c00486ef1c8223646db898e859b10ac1728027059a175c4a38b548baf009c172842b059a175a37bc7b31239175e43581b3005a264c006800b00121ecc655899e859b00b44c9871f13361bac373837480c30024006800b005a264c7478027036625141ab8353123a23640f387b312622f9c17383a1036600340058009004e3a3c4a28357123a0d4c46c87b312622f74030892d059a3b3438e8edc859b00b4621899280c306cc006800b0012009c7478357123a00b44c9835311b21ecc498889717ce2f740f389c7118a100c35d8009001a002c0168993138e23141d081bf0e3a1f0438f899b11fa0e641cb875d0d5604bc12987130982175c45b814b1da900ae0168993004e06cc747800d00160024015894506ae0d4c48e88d90f6624c45f388ee8057030c0168993036600ac0f38bad018601842b042b588ee2ec474f40898e3a1aea030c02d132600ac215802705ca03fc1148375001a002400584771c6100ae4b58061005624c2030c00d00160024747802706b63c8c48e402b92d6030c0168993001a002c00482b508ee1bc447c4027804e3a3c0df800d0016002401580610112269c20783190dda2474791893117760b343f787f103323aa2166c02d132600340058009100e202400d871f1e29022601587a30111046e6a5896e80c300340058009125a00ac03080898dda267a030c0271d9a3a3c0df840f16e201840cc831880c33a3c0df840f16e21ff418b87ef055a0222015c00d001600240158eca80bf1b5c3fa402b92fe009c0d98e8f037e003400580090056017c4a8868f1e3e261c3da86ef0236018474a831880c33a3c030800901ee0c54041818b08a61b9c165411b9d1e06fc00483170636103407b405f931e00b44c9800b001200346a588f508ee1bbc46c81e70236244c48a8bb501de156c2fc860f125a203c5f287d8805700b44c9800b001200346a588f512fe3a3c719881711e6397c4c1847701862ec400680090016352c47a8e8f102e397c4c1802d13263a7c37b4029835a0422013c1bf005200ac78d81b3001a002c004805f123a1ecc4988bdd0f1a260c013899b059a1bac4b542cd801a002c004811b0dd223e208dc02d1d3e264a013c1b3001a002c004805f123a1ecc49b8bc312622f9c016899312f63a3c0df802711b2079c15f8d7704622314103831708323b32013c77b1d1e06fc030802700560b3202fc02d13261e344c1897b0366003400580091a9623d402f898f023624b440687bd0b8616fc479897f018611dc2b088e717863a6a08dc05f131e002c004800d1a9623d401689931bae06cc4bd878d1306017c4c7800b0012) (q (ReplayFast.packedGroup 6 0x1ad44d088070e0102e60f38c23144a271c1738a2107421ff43ec407596d627f401980411846289476e809b141a16b41038c9b035a31cc498893912762f9c4338833021a038c02a831f07de106421a843913ea0e841d482bf144228643fc87d880ab01e403b807b05a20b646fa8d7713e900ce6118a251dba0c1410386b5013628344d48099012a01e403b805b12c201ec4f4805505a2084416c82db1bea115c4fa8203047e0d4c4fc83a31dae24c449d8be7106602e40e2828d104200ca02ac9e9040e308c512805513f2103c44f405580f601e403b89e9176e37d46118a251dba2dac4fe8305013628342d682071352022c4b081ad18e624c449b893912762f745f38c6b060e219c48388331dc20c7c071810d017e31ec14b820f10fa220c43d8055113222d42548187080201d41d189a50a2a144c286843b04d612ac1608e2516c512a604d8a0d0116258433f8dff095221040f486bc98f7308c5128ee1013628340d680ff00ee382c21a89f5074231ec07b4ee1813628341f784191c1627d25dbcc23144a3b7404d8a0d16d627f42d68207176e0d34071831707de103c4fc8ed7035a24e449d88671066042421a80b707420bf276ec32106920d1c1a089e913f227b420782d119b13b5e2d787b29dab0cc419a8ed393d21bbc50e4ecf802e036a766c60f0f853a560208343035a0afc29c867f1206241444488cf18d608e46e386b7174d09a6134826f0875058e0b18b629cdb17ec5f94e3b840a07625d5c339175533de1688e6c98e31c7c6384c6f839607fa605c7231079302639887d496fb27f45b5cc0b0dda2872504c71d16f9026e637809a940b121467b409b8136280471d85b5184911ce30b84730ab51a2e04b809500b204b409580a301bd026e637809a8b7f0ae45b5409b813638ec50285c31811159e2e887c309821c74389409b940a27943458a210136025c03c807700f631bc71d8c23144a1e943d68a1d13e225a42df8c650d3a159c4fe89f90c923a545048ecd11c2239443489470ba63c245e2812f074230144fa4ecd8b22156c23b8c2e9d97109c0e8839e9d87142c2134ec18aa21e825bac55316e93076020834318393afe6068f0698930ea43e24c4181ba0c02615c3b908652ffe28685150f011a2e345880d0ff631025f7c4d90bdd2eb612b871a94230afc43fcc4908651a2e6128ebf0d1638ec2c485b50b7e170c4f2887f175a1f644fe8a11185e2fbc5008a050e3a321c03c807700b6017435a84770e9e1ae4031891317fe30ac5da86ef05a215843d080b718b626e2508ca0113fa1c7403c807700f637d406186e112fa284243fc87f14092ffe4898bb50f5a15845ff89f09d7f1f54345c6210d153ad63fd87d89d53068421a4e9f829a0e7274dc71f14313a661db82e89d2b01e403b807b0c1e1814506865f14113a1e38f8e870d713a4e30287c29d1f117c24a4e89829a17d262fc09b0132317a743cb7312921f0a742c45f0921268604c809713413a0e22f88b087d7114c20483ea9cc733d41134b7b815e2dea730c54b0f41397e1db89d69c830e343ed4e3d825a04ac05180fc9c67035c2bd4e31880638c40b38b589c630d2c17e4e2b85a60b4454183a9150124460f389111aed38861e782d3072d387e5a58e2a9baf005c06e4dcb84aa1c626c8c2ff05f605cc6c84db385a60bec6c9c3cb079a01aa6c8c28500d508ee11d891e9b0b0b7c170893c9ad30e7c0b48d689ae3140c0bb806a9a970b4c7454d4987a21f5a694c6f707c21f62394c729127d341620987f09a071ff4661c77708221fba1d8c3b30c260ec441f4cbf93e200440078013127932f601280230d7d32d606880d902a132ae2a58e9311a530562c580c5182a309c2af4c9d815e3512641c9e50022004c00788f2982b06ac308867c98031e7c18b831b032e03da5f2c17301b52f8e57b8aa10a662ada5efc7f11a8a0c7a5e4c05b00b2103c20c83e297830bfc0548926975b1fec2b34b9597be10d25b5c2bd109500260048e8496cf00247434b5f80123a225aec0091cc5273e0048bc08e77002439d49bf8012340a4d3c0091b25267e0048bc8888b0024222499b8012330a33cc0090cf1160e0048582932f00246e54993801236124c7c0091b65261e0048d7080ff002403f4983801226fa03ec00900f900e6004803881030024040403b801200ea01ec009007925fe00489ce92f7002465f4977801232f23a6c0090e9925ae0048d04924f002465a48d180122342001c009000512be00484ae80d7002403548b780122d9a37bc00916b915ce0048b6a8acf026c04b8be286d3118433a856700ee01ec3cf866d140a17d46418c0083bb05dc0b5839a837f06fc0ee857306d21e7c76885b90b7a1ed445887d90afe05cc37b48b18a0212420dfc00906d222c40df83690f3e15cc2bc850103ba1244235857b11b61c7406a817311e61f643c9801b0d7224544198ecf123a203c3fb880d0dfe2514484892711b20afc4b58e2e83bb07741b446f785e6036a2b9c00906d222c43e687d30c761bda1b4c9631d86258c00489770c7601f431888b10c7225fc0e08945124e02041b485450c4e22dc2fc801b007200f401b864b12f623e42b985b90dfe236415f812511e606b42cb83430cfa242c419843b1c5e0e844b587d70fee24224bfc009101e36424bdc00912ee189c45b8631124e) (ReplayFast.packedGroup 6 0x2864612805d00f601e403b80551bea016401989e501362834500868b0c1e0db41b789f913d2046c03ac1e719190176612803313ca026c50685890b7a171450089fd00b7183c64840558086288402c8c250066279404d8a0d18da222c50085890b8a183c4fe847711c6156c37386ef119a24844738a1913d22dcc5d385391bb208b42594043984628946228c25184628944b487d90742015464387a100b200cc4f2809b00f201dc03d8a19008637d402d8c030536152c6ce87bd0cda27e4190836f0fe227a41f78eb080b701ec03c80771432010c6fa8c25184628944b487d90742016401989e5013227a40f3805b06420db472989f9117a248c508405b9432010c02d8c23144a30944b487d500ba1ad43a78055190e1e843ec803313ca025c04a8077024602bc07e8bc900c5010e02a8c23144a309402c89690066279404d8a0d011625841b38c6d111602b450085890b8a27e44fe84770a7201d417f81db1bb2244c5ee8bb5112224842ad84b3192a2e9c306861100860af441d407581362834612803313ca308c512888b0b8a27f429c8c6d140211dc4b480ad13f2162402c80b70ac21bbc47389e918d6325202ccc2512d21c7402c80bf00e901666128c23144a1fdc3ff8e9b1441015661289691846289402c820305e6015438e87db14421c7c05f87ff1431015602a8059013227a416989f513e2308c5128c2500662794160888b0fee1ffc4018a21143227e41b4c3a918920c4e3a889b08583016410180b7006627946128c6d140216242e2897d13f9083e2308d5c840700cc4f28c2500b20d9c16b8055012e025403b80fd0245016602a89f11846289461289690066279403c807700f637d410187f70faa1f6438e83a100b227e46ce836d14021a2c2e289fd08ee3134192894e80b3080c6128969184628943fb87d90faa1ad402d805900ba10ac1f183830dce018c3a74203984a308c5128a21041e1ffc4018a1913f21c7c101420f9442309401989e51846289405f820313f20db4107420380f601e403b8df500aa27c419183b7013227a40f38d0c81331bbc6124055984a25a401989e51846289435a809b141a026404a807900ee016c02c807b18ca0d7416882d905b60b744fc8df513ea0f8c10182c1062608fc4f480551142251c1b48da10fb228047818a2086d330946118a25061b1fdc3ff8a2116ae2862160cc250066279404b809500b204ac09185bd01bd0a6e2b48c02852f07340ff426f91660f020c3c097012a01dc2bd8187024908ee06b857e8457095438a4211876e39e475c420f8132025c02d805907d611520c3c54f01f9039610e831a817f308c512871f18be286205cc4090fdd02b63fe8c1680672df401980bf143202b450e80b913f20394626416388ee183c74340e5813628340d685390b5a022c4b0834300820afc74a8237111a2f0c4448867112222fc491810f1b8e12c44d18e2f0f161e240af847504de0a6c73340b9815a28746118a2501ca102405c89f518e2058c51040e5984628944018063142902e60568a1d0dde27a46118a2518ca27c476a8803085602fc50c80331936026404b83ef081227d40b18a2101ca02e44f6836108aa0e843e28947119e1a0c4fa81630d6a016c05f805d0ea6026c5068a190a7216b46438079008212c424c86dd142a378c38a40e58136283429c89a901162584451889d11422dcc63588a9128e2e9c3c0830d0f860ecc14780e50c260ec435d86b908de00320b1cc23144a02b450e8c6513e23b540198c9b00f201dc03d8b9d0dde37d44f4804103ce220405c40ad815a058c4fc8c23144a1ff40c38a1482c7308c51280ad0136283405f8a190a7216b464d81ad068e31cc49c893b120e20cc33f864902c61c7450a876b0fea0fbc5ca41638e1a026c50680bf143214e40d685ad068e31cc49c8907184624dc63587810eaa1e2c15c8c9513d21a0449d8833060e321c10e86dd093213940b140ad8136283405f8a190f5e14e42d68c23144a288438f80ad13f220740d6834718e624dc49c8c6b120e1e0433f87551ded02b635a87af094e02fc38080ff184628943868077043a103c4138ce3015a03da05fc6e7184900ce01989f1017e1b9c33940bf806627c405f8672838b08ec3ad41638f16289404d8a0d011625840d682bd0cfe1a043248bff0fea1d6c1f7891b02c610d20c3cc8b00c502fe50c81871246026c5068b6b13fa14e41038c87017e1b7424c85ad0dde27a402084b1119a2f7450a81c51846289438e8c7112b628820e2cc23144a081c64386ef13d2026c50689fd0a721b7403d878b192a08ac4fc8dd9100628043f684a506d2351a0c3c09b141a2dac4fe8539040e321c05f86dd093200cc4f88ed50b5a233c43584b11dae010476940bf98461a0c51240758faa2882019cc23144a1a0c5b589fd0066287437789e90082308c5128c6513f2026c50685ad040e321c36e84990dce286429c8e95096219244678c971246288438f8c9480672dac4fe82071936308c51280ff01362834643807900ee016403d8edd006601d43cf82d104220b746fa80db0aca28042bf868308b61b7203acc23144a2dac4fe8edd013628342d68829006601ec03c807700ea27e41038c23144a103c18b834b1bea079c1148edd16d61ebc64d8bdd17ce02e44fa80bf088e0f245df8a211d361aea05fcc23144a))))) (q (q (q (ReplayFast.packedGroup 6 0x25ec1ed828305ea1f5a056c0890a9e15344b181cb07ba1e7c05687d905eb1ff46d240ad85021e9c1028a89113e103c6d240898a9e15344b181f112f6022455b80ad1b4902262a7854d12c607b452981f112f6072c1ee8af30ad62bdc6b48aa10f5e0d143d18afd01121ecc6668589045a2d7c17c8581090e1c02116c79f0fb21fec4ee8e751d1502260ed893112762f74419822d01121f6a116c2bf07420bd417c89b1045a2a222b5c56b0e622bd22b5c54f0a9a258c3cf879b0ad625ec3d18afd179e09dc1408e829d731e7c0f883df060137ce190834705fe035c51a48c383b607b44d28a6e8ad7230c6d243dd8a9e15344b183dd03ea29bc0f78a53067e076c0f9897b1be61f6c1d082e717ce24c43d187b315fa1b8c0d98b3e87bb0f746f9879b0fb615ac3674eb18dba3a6e37184a487bb37cc1ee4dd38eee1fba1eec79b1ad239a45378dd302ee1b7c57b83dd156e0cec032854f0a9a258c3cf86cf08d6122c5658e7303b21e8c57e81b315e22cfc29c87b3126e0c1c25584990b621b743bb825a9ba7153c2a689630f3e1e6c6e982771d070764739c223199939a673483df07c2374a734c79f060238942b689cf0fb5399e33280109cbf0e740c981509c4b1e7c06c8300878f0f1c1e2806a9bff0f4c6fcc3d100d537ce39b8af49bdf1f643ea83d3139d378e6d38aca9ba71e6c0358d65939e35926e5c46b0b0136963d18afc9ad3153c2a689630a961e7c3d18ccd15fa106465982231ad236e44be80f31b4936e63cd87750fea149436e4d698832093c50e8d690df936ce3318e6a9b4b10646c9cd451afa1fd26c8c35513ba20245ef4d7188060c5a6b0c249072d31a623b8c689abf0e4c5db4033806635c269ac0331b2134ce0198db29a5300cc69440278066009a004c03300112d9e0198b6696bf00cc5af4b5d80662d724e7c033139d1cee019873a937f00cc4df49a78066269a4cfc033133d11160198444933700cc4cd4679806619e2686c0331ba5328e0198ca28b0700cc2c149938066264a4c7c033131d261e0198986802300cc008400f8066003a009c033002525ee019897a92ef00cc4bb474d80661d324b5c03312d5234601988d0800700cc00144af806612ba161c03305850126019804880d700cc03548b7806622da37bc0330ded15ce01985729a0f0e741cb868f83261a3a275c2e705d61af40af84eb108133f6398871699c700cc314862500d5329e3cf854d0a9e0bfc0f680389937035c0b781711d161e7c2bd4c8d80662d7c3eb82830601322e01980131bdd321e01986670cd2329a63dc83b16c531c63cd85010a0615fa34fc2bf046e222445e807a89f71a6c34f84fb0a8531b60198d9298cb0a0462fc17707d13176142828306050d7e069835f1a79315e01986f70e29315601983d307a20e1c03584af09a217ca626c033002637ca622ccdb0f0130be0b58996984b066c6834633806618bc319806a98470b7400a850b06a2028c4dc4c178c4a17d2601c7190e260aa412b4bf1911628b25e4c7130e2e1acc5dbc2a704ad2e76019862b0c5a2d7c4df4b95806634a43ea4b7d8066203c2c14b6b8a3e118426d4a258032135412c4a21802e03da50ec7770fe9265e0c88996943305141ce44758a6a11d42554a15832e02d2508c5171bf128362c68c90940b13642524a0189ea13724fec58b0c9619ea4fccaa703ce292a4facd35149127c61918337149127b60cb842293d317dc2f7816b029d2796032864693532aac38f8aa69343030c04a49978156053a196ca6914ca28a4533832d07e237da4c5c4770b3e31a24bec033001e2d722a2ccfd15c2181457f44f189e217dc2f7816b09f6191a278c51709e215124b4c3e70bee17bc0b584ff0c8d086610c83168053030c19c802892c305cc1f6495b83320ab24a7c41f123524ce3b887ec92371dcc3f748ef80660044009800f125922d638e87131a6d22ce3b88af4855b0ab41d9c033076522a667e87c28acb0cf42b2487b8b5e21ea320c03302ce01aa31ec63d00ce1902441c09313150036011800c805b008c016488188be281243ec79d1a6521ee1a3893290770cdc6dc449b8b26126a414c5291abd20863578d608e1b1acc6e546fd85b239ca345c6a71b491a0e1528de28ce71b0c7414613839a1bf22b4c6ab1cd1144e6488a8489cb00cc008800f00262512254c0ab11dd111e019800f002600444bf4401843a297a1f5c35d06b2294c3d28a5e878300cc5f843b38022265a1d8cb350f522bea186c2bf17ce22ec4d142c1909e23aa14dc3c90fb108b616882fd062e0e841f7843284070edc0c3c32305cd02fe16f87a0813701041a1823881330b6420c8316812f316c3d04095875e275a045c7bb024901ee1d489b080f3035c1b182fe80ef0edc62b405d875e1f12019c033184901660e9822680ab074c3d04033806630ba021c8031b3900ce03c807700f600cc4f28c2500b201746368df50086251c04c8054808701ec03c807700662794612805d18da37d46118a250086200c18689f880bb30946268c251846289402187f71442026c5068a010c1e016462e8c2518462894021880313f21ffc50c82bf00b2026c5068ba718a9015673c89e880873094373807b00f201dc02a8df50086288402c8c2512d200cc4f28a1900ba022c6d08d9d0f7a061c4fc8321016e397a045c0431442) (ReplayFast.packedGroup 6 0x294c1a286ad097e162409082330b8212ec57884690f66134c4988aef12be35ea119c5890f4a2b7452983450f5e171c119851709a61174263806b1ce61c045c088050c8a1a72119c46908d608ca25fcdb105a20d3c072831b06321084712822300760f042518c1101ae392406986ad0eea1ebc09581c1097e399c29586950fd9399e28b84d308ba131c0358e670e0239ce0fd8d350d9d399e5c088050c8a1a5a25fc6e30a7e14ac1f384be9c931e9435684a3009612f423484d515e938961a782d101e20c6c18c8db108420f0406480150f4a1ebc10e87751c4a02244dc86e300961a4c09481230fda1a242e34693809604a409186930b8d389606480f105a20d3c18d821d002a0b4461989b89be704a4091816503821a4c3f64db18f461e9457e4da58f461e943d78afd069e0b4420c8099063203cc078822519b2088c1d980390eea1ab476287ef0cce198c2908da507960f0c1e683cf02a220741cf878f04b136961a786fd180a054403280d304b20c0c38986c903fd339e14f82ca853b140c407829d08a211340b8836d00d609e41cd839719ce0624170862102a10a76281827f00d605ac0ee8399053a0b7c165873104b1368e20987ee9b271e543c982869b230f5c1ea806a9a1f343c2f84d698a96234c687c5ef028a13440354d018f361c6c4d58682999710cc5f582e697bf0f44680495d8c623ad2468c6a11cee1a5a116c8d1045a24be3eb87d50c722d7a11fc5fb08ee36c44fe411984ee096a089c3210e86230c18d897d0dba128c4b180f709422b2c28c851f062e103c55b809915421fb408c8af102262be43ff86ef0dc2325c57b8a5315f60afc45a811d974e336c6244113956e0c8419d834514de294c37581ed03b2257417f8113047d046655b8321100220143fd8af906760d145378a5303da07644ae823f023a04640898699060609dc62f48c38f3a0b7416d84470dba128c4b14743883e28722b5c1b5084203cc0ce4335901e269a188c2bf1c5d0ae60f682fa845b1d0c5af41158b6a205c3de40899b4a153c2a689630f3e0454044894710d60ae4190822d1512103c18b8319042a294c19f834914de28d406b831085731ebc3d98ccd081e088c6c88316845b0c842a7854d12c61e7c1948335066629bc51a8a5301ae2d22044c11501122bec2a58aef0a9e15344b1879b05722bdc403822d15e2213467883a10e3a15ac208841300221d9c3f685210e262bd22b5c8070fe21fbc29487690022063c3c88450845b201c11687690ece00442098eb28573045415c840f19990ae6666811501122bec2a58aef1ad22a842a7854d12c61e7c15c8cf10f8a017457883a114de2024608834b0fe23a2c6a242b995421e7c38f8af315ea0ae457885ff109a31841d08a6f069607d417d42b9901208b43f8894f0a52399a08acccd0572251c450886b02290ae62a7854d12c6088c2b58bdf100a2bdc0448afb156e35a455083a90f361f1438e871f15ea35f457987131a261b8c724411581122bec55b892f0f6616242a7854d12c63334111856b17be201457b86751ad22a841d4854b15de280c4e0879b128225345d488331afa1b7408a8acb094a31cc2838db307de10d4219837f02fa0ae40998842822b153c2a68963044615ac5ef880515ee022457d8ab71ad22a841d4879f0f36230c659879f062e153c3cd86dd0fea12d43428d45022a1602461c2230fce108436e84a111852f7e2b58ab7125e022457d8d6915420ea43d7854b15de2bc440e884d128e21ac44fc7b30dd22cfa2b5cd690a9e15344b1854b0f3615ac44f8d7d0fd9227e44f866d010e1dd429287ef0dba088c211489f833635f43f7456b956e022457d8d6915420ea42a7854d12c61e7c3cd856b0e3a1f144a3894d114220cc5ef8af7113e2bd433180630cca230a5efc54f0a9a258c5ef8ccc925f153c2a6896306760d145378a5303da24ba5efc79b0eca088c36e87ed0dd2198c252456b8a9e15344b1856b15e9230e00883c1083e0a9c54481d91362230c529489f8fe21fb4157889f0eea00422b5c56b0ee61dc400886650fe2227e2108cca8ad71e6c3f687150cc619941eec251002108b63f687ef0336198c20880108113022455b87a315fa1ff46d140ad84f21f5a044cda501120f74579856b15ee35a455087af0a9e15344b180ad14de24bc6668223113e1ecc5ef80d70ada300417b822c97bf16243cf8eb906020bfc4bd8b5f1cea160428081b2913f24c449d88771066227a497c79f1be5227e550854f0a9a258c2a5879f0f36076444f83a11c4a0c042b687db0fb209e437b87fb04b6021c0418d63054e19b43fa489f8a9e15344b1879b0f3e0764120837d07de0fc45448317069a0d3c5298a3517be0afc3fd89a315e102b64b1879f0f3639cc05681d885eb1bc425240ad84820cec1d18e730f5e1e7c3cd8ccd015a079c529889f05d202dc6c988b9125e1ecc2c482f507de0a9c21084350022067c0838775146a1b741f58d0f0a4a14646318b3e9b272ea41be83ef062e32cc1f58d92913f33343d7889d17ce2ea4498837d0f660fbc17ac31707d62f7c3fd89dc815b333412083a30f36269444e8ba906fa0fbc57a8d7d1b7232cc12887f50332111a044c3dd15e635a4550854f0a9a258c3cd81db039a022453780ad156e26944518b730f462bf435d871d15ea35f438a40ad815a)) (q (ReplayFast.packedGroup 6 0x209c29f84bf0de2102c56543eb8de208746d887a5159616942068ab709be0fac210831f032203cc51a80c30b510fae3d28acb09be103455b85a5043a08a46d884ab063e0c5c1f58a3501ee030c05585a98f6624c45f382e907420e8c6028aa089571e942068ab7043a36c41f78419083e2a845b283a30eea04842d287a50dd61b7457b84990dca1ecc5798931126e24ec23b8bdd060e20cc35c84ab0efe10ca26fc7a5081a2adc2d2821d1b621e7416e82db05b2258c55083a309be1ecc57d8931126e2f9c18382e9018628d41ac853f0b52107c4618775002516a610e86eb15ee0c7425f86dd0fde126437287fb15e631a4578453f884203cc18e44df8b4a1e943d9893117763c245aa8aef15ea35f438e84d90e2510362d28db10f4a103c6be840b8fde1bac37287fd10122bdc5798afb00b62bc213dc01311f909ae1db843484d30d6402581248343100c1cc417b85421e6200ec7a30f4a007457e40f5801e004c48440c18a52066c157801080bf10341e082d10696102c4be831a807f1dbc3b6897c803b00fc210817b003a0b443d287af146a26144e0804914a6068457d827b156e030418f820700be19240ca86650cd22e444ee8af115de2a8407a8af702131d9403040f5835a0d2415f88ad10f61ecc1f9826a818309ec55b8a35084201245298349138226140bd82d10f5e038c0cc819101ea15743f887f517221a5457b87fb0eaa2a843d082bf13ba2bc404487b3035a22b456e8937127224ec1f98c6b10ce20cc73d8783021209a4060891684f71084453819916e1068601f84210f4a012400e82d103422adc453834b033203d40c583170d2a088c01c827b07420f541e184df0eca201c3f944df8f4a28d452983490f5e339c229880913ba2bc43d9893117761f14426871d15ea2bbc1a3c4d9180509ee227844b100e339c13d82fa83431e9401f8421003a28d43d7826f034219240ca86650cd227745788aef035a17fc33e890117762f143e38aa10742040a137c7a51af9068601f84210fe90126168834d19b100fe00e82d10f4a00fc608826f07de106420f8979146a261450189c1156e2a845b28bf7068e141c3ba86630092294c76f8afb07520684631843311762eec43b8bc5189209941bf84ed02ae209447d84df09422f4a26fc6630eea19d43d98c730b1216a45658add0c3614fc6a08d43011217342958b6f09bd318e1a382bf15ee1ba45e9cc73159506861d4893112762eec43b8833178a3124132837d086610d40ae84ed051606844254bbd8ed623f25aec2bf19b925e6137841f08320fbc01f8c11003a1e943d78a35156e2774578834717ee294c4568af716ba1d943f6864912f22bec1168add16ca199c57785fb10f52d96009800f0022258a4bcc34712f22a825aec3470f4a2a841f787e90aba2bec4bccc771bed09be168803f063e09bc1128db3076509be168803f06320d34190831f1822007417287a504de25e2135c937127224ec3008bc3120e20cc118867f04d6245a137c649040e1ebc11283b30a0e1dd43338a35130a280c4e08ab714a627745788aef035a1fbc5ae87bf0ff22bdc45682bf0f6621ec49b893b0c0217f45e18833046210ec135826f16c60fd41f98b4e96bb2bc455b8afb0bfe21ea4bcc2d1007e0c7c1128e6b07650e9e1d38916915b16bc63b83108d331dc43fa46958d5e1ab401c469380ca07fa348cbbb19e119161a480410f662f4c085423384f60b2a090c6ab15e9044e28c84a4807f00743d280f7015e0b445b78af4803b0b443d2834f1b4a36c4712803f01e612fc31e8b5d0242020411186af062e1b7420784a10a32149428f8ab71596044c00e811115e608cc270c64515b908ce2d287b312622f745cc81db05fd04460fa82fe803b1e9455080b701a6035c08b8111029e2b742d2801d18c61a6457d85f9177900763d28add04662bbc3d9801d0be5048601f80f31c4a0b441a78db10c7a2d7425f87a51b4a2a8407f84570d5a128c09086dd016e035c18a821d14a6138455b83450fea198c333823315dd138621587f50f4a2b7428387af0c92198c3338af116722bbc2fd855f11c2257c43489010ba6380c2e8867b0cfa04d427088ac8c7b089420f831682431ab46d8803f01e612fc36e821d024112fe3ba877712f90486356803f1b621b7418a87f505a20d3c6d28db1007e03cc35686dd062a08947128b5d0242006429084bf0d1626e225fc6670cc6148428d82d1085e006431e82ff05fa26e47328d9082431e9452986ad156e19143fa87a515ba0d143d786630a42199c5788b3915de17ec3d9893112be156c2358d5b1a022bd201fce251b620d3c16887a50f5e304418d831901ca081c11183ef084200ec1e086ad0eea0484322803f0cc612fa322c0890f4100fe3d7803f097f12fc37189b8898f20743f644bf8096171c094403f94a62adc3d7803f0d261fb201fc3450dd2170457b8129024e0afc01f819f16ca08da090cdb118221e941a782d106363894111803b063210841e084a3156e039452983450eea02dc06b812108ca154457782330cc61fb429586950a7e1a44025812a84671e9456e87af15e22ce42fd897882431e946d8834f05a20c6c712822300760c6421083c10d5a3694090882915e904863d280d71b620d3c168831b1c4a088c01d831908420f042518add01a602dc6088ab701ca) (q (ReplayFast.packedGroup 6 0x2fa2ecc6ed092516be2d785d91466165c57045d98b16164451c45af95e22b742d18a348b431ae458c459596aa1f0c55a860f1575157600e8a950f5a2be22acc54b081913ae1e9806a89c3007464544c398da286224fc19703220e7a205c191015603f21acc55117dd03d600880f486ab0f7c3a287d684df0b4c785422d8a9632ac65085f482f30074599415f8c4e152c33c87d50e6e273c0b48173195617d4650857e82bb07dc1814159835606b478041378d561c52099c133026d007600e8ccc820f0aac11340898ff208b200ec7a50112007436f8af2803b1e9400e8a6f1b6202243b28f13156e09bc529810702b21fbc3fc8afb076e201419f89b717ce24c444f4159867e106420f842115422d9433186e90dbe2cfc1ac8af2820f1e946d880890eca1fd420f842116ca1fb44028af1100e2adc7628aa10aba2bec1378a53003a29bc19f810715e6079c10882f10e3a2bd42ff8d1515dd041e36f80898f4a36c41378a53003a29bc19f8af70816041c04487f51d8a0fbc2078aa117c62adc1d188bd057e332c43581e70f662bcc3718b3e8113041c20587a515ee09bc6d8801d0f5e022438e815915e61c7c57d8af50d561c54389852102ba19b45b284d9044a107c681825100fe0b7418f831701e20dd20aec7a501122bdc0ac8af315ea1aac205871d0e261c7c57d801d14de09bc52981e7067e36c4210866903321fbc5778cb30ffa2adc15f815d0462081c36e831f08c20b744bf415d8f4a022457b815915e62bd4355840b0e3a1c4c2608723003a29bc1378a5303ce19240838af1067e280c4c2888717862f745f38897126e1af417582e709d617442ec87b31dae15640af88571be10566044871d0c921e940838af108162bdc6d8801d14de1ebc351815915f62bd438984c10a42186c11283b3084219a40cc81950fde2bbc40e85ff17b617445508847129631820acc6b50dc61efc044871d0c921e940838af104de294c57b8db1003a29bc19f8a03130a2b2c59f85390f6624c449c8be7120e312c33f85f902ba13b45d28ab71076015c48c872e811319243d2810715e209bc5298af71b620074537833f093e248c0ac8afb09861ecc4988bdd18862bcc0448d03156e1b8c6f140898f4a0074537826f14a62bdc19f8db10c92056457d84c30f6624c45ee8c4315e6127c4918903020e2bc40bc808906a905e63d2801d14de09bc5298af7067e36c4324815915f6130c3d9893117ba310c579849f1246240c0838af102f20d5656e86e3159614e461d8c950bf62adc3fe882282f31e941378a53003a29bc19f8db10c92056457d84c30f6624c45f38bdd020e102c3d7835502f21aec57986a30f420b7416d82d9037e2a8424289a51ab62adc5b287fd1b4505e65298a6f03b6079c57986a30f420b7416d81bf090a356c3678b6505861b8c3a489cf032a063c3f785cb12f603543e7817886ab1e941378a53003a29bc19f8af709861ecc4988be717ba127c481810715e20d540f38af30d461b8c3d08acb05ba0b6c62581bf0bf2379a1aac6bb05d62bcc05b86a30afa1e8424282dd05b606fa0acc49f128e1e940838af11b620074537815906a9130e3d2801d14de09bc5298589020e1ebc59c8b3f01121b8c57981e7067e2bdc35d891501de0b9c1d082eb02be02dc4478af10b5e168424f892311ee36c44e08a03130a388c2bd8aef0bf225ec2e885d304c204bc0508c05018e2a8442a8859026a20946ea84c31bba212224fc1070f4a09bc529801d14de0cfc487886b0f662cfc3718c4315e50d5602e87c519e22a841d08aef05b230943338b6482b31efc083840b0f4a09bc5298db1003a29bc19f87af010e020c112841f0cda1fbc40e81590f6624c45dd805d0f8a2a841d082d90132301418f8355029a03da0acc41f044a1ebc2ca8b3906aa022431e8dfb0f3a0b7424f897e820f102c3d2826f14a62bdc6d8801d14de0cfc4e08a030cea12ac270866316ca0a24112841f0fde1fec4048afb156e0edc15f861b16aa3a9c4eb8947129225344358c6b10661ecc64a84330876143c0ac81070302210a30dc71d0e3e2bd457986ab0b621c4c2308e9a89c31fb43fa8ec51dbe20241f78aa115f62adc29989db075e22ec5798bbb10ee1a8c5aa837d0e3a14bc57a44ab884219943fa440b8f4a35f46d843eb832a0b641cf8c2504ee09621d6ca43165a353c58a4359906a35da1a0c12f18090cee1aa831c80c31da403042c3883e108400940db8afa34b406d426f867636c43d2821d07d62b7404484ab0f3a0b7416d82d90dd6258c5508af708ae1bc4565840b0932128c22d826f16ca0b0c20f8a1d093e1fbc32486e515e60d0451a8359063a0eb4578866d0a7211d42fc86271c2e2bea23ac57f022e15e21d6c68709c10d064e08a03130a03fc1a08c7301ee24c449b882717ce0c1c55b83ad08ea0e8c73789a484df12ac16d8db106760fac3d282dd12c6102c22d821d0dd62bdc3788acb15ba02243d784210b4a28d41a08c731272241c13787f50c92199457885cb1b8216a62fc8578881736c43d2821d081516961ac853e893f162420f8777143a1b743f7849f08b62cfc270c6850af112ae3d281210955137e3318ede89570cec3d284e0881b1abc3d0440b8b622bd21f5c01d0f4a29ba19dc01d0f4a29bc6d887a507d60c843d8833b0682087455b8a35081e) (ReplayFast.packedGroup 6 0x175c36089371bc63a242948e8293a709ec2eb87a313a61b8c6f14e6f98da0c022ebce9b1cde27743d185d71cee399413d80c11d6611fc11e4eb38a9638b42fa83930d561c6274dce6f13ba175c13d86671afa34722ebc7a304f603041ac8b7512c6175c3d489088baf030413d87a316ea0d642eb4e6f8f4609ec06083e711f638944e98e6f1d1214a4009849301021bb42704e898e261c5c3cd83930be939be1578b4b00fd274e2f785f30f360e4c38c47a393a639bc24280c113ba09ec36089370f4620a4741c6e11bcd34761e085b08f4724dc68e8e8312121e8c370891c9d0734742eb4e6f84f6274c3608937018239bc0cd88290026387c37a819b1bcd39be13d89d30d8224dc06083591c3e1bd47378ed11a3b154c68e800e9cdf064c03e85530be1387e6f18e6f091d274e73b80c104f6274c4ee854b1cf63a0c00b800f195614a447b887b1c3d3a0e73b80c104f6274c4ee8e830a963a2423f808112122d963d48b649d1338b42fa814f00ce01947428c029d07030413d89d313ba39dc2a58b5b0026003c1e08e73807a16c270fce1f1ce6124273dc54b0bde17c471688f710f539de13d86ab126d274e1f388fb1cd6274c6a785ef105214a47478e7380d22f224e9c3e713a6004c2fa84950f3639be0348c029cd70abc1238bc89ccf2dd46b585ee9ccb003c2908e249c9323f4712c5531d1137ee3078ae49bef15242954df18ef2111a6f3c00f09c1378e279845d091d377600e8b309bab0dfc55640cf81a2033c1f2828700d509ee13d86e10f4936c633387eb078235f436e4da58aa2154c47e44f987460dfa21fc087084509ee060843f0a96277427c822d029a35ac2f7827b080a100c2048c771b62356e33889670a52149422f8c7284f710fc2a584f9018208b40a68d6b0bde0e444ee8da504f6109c03f845f1cc109ee20d8d5b04f5369620a84191b4a36c632e827a9b4b152c3d0845f12cd35ae650845d010113e621f89dd0a9613e43ed822d0faa23dc21e8e23097638b42f787e90d0e35ac21244f989f21a526d1c2d105fd27e64fc8a6686530ca45484d7d896a21526b5c0870ce1215622d84a489f310fc060822d0326215433387eb0fd2197c27c8ce708d60a8420887991a4b2c9c58c8d370d722dcc4a48c6999622f8a5d5ca7914ea29ac5238a7314d23a54514454186c60bf227cc4b909f2150242ac43f045a064c47b854b0bde13cc22e8854968b0804143443f968a10fc0608bab18d23352639c6ef1a4931a663482d90bb215446394d438b3e2bc2634cc7717570f9c47d8d5b19cd2d1621f83e701820abc1558bef0bea05345d5807e96772cec54a832315852cee59d8b449757117c2ac86dc887f0304634843e885f0b44217443f87ce23ec6a18429084a10fc5d58b838dda31da21fcb8307ce17d42f9879f0aa2154c249803912ce00ec25d843f0635350e1f38d5b13a6350a6adc6670bde353e2a885530101350e4238ce693a7004c00789d3092935063d48af499cf004c666c00f11f931de00e8c77166531a60608c68887f110421f48f7814a23da634c3e717de17d4634808317561bb4594801d18ef1ea457c4c7388be1e82634c0831756107c631c6ed0ab9312e05580f711ee04b25f7c5510aa601fa21fc43f0d412f8e69b87c497a72abc53e8ac51aee29825d5c493092e005c4e94b83897213e424b4b7180ce01a41f44559896a116c24940c18ab203042a580be92772af41db8a748ab3156406089dd00220abc00c893b09162cfe252882094332a4c3d68af693bb066c0c988d2934b0afc55e49859aaa2ca24bcc9791ad62cca4bcc01d0f562a5249dc93b0d6624da49dc0830182152c00c8015045a053c47b806710ab21ec24840c18ab2006442a80c10d521b2c49d80110296066c2f98ca109a221aa49dc2df055624e612781d89233106c20e8010818321542ac801907ce124c25a8919033603044108010926334dc59349198be6052c48c48558ab221543718930926f0abc15387149263156442a84b507ce23ec48cc011055e208242ac0190926123c35486cb00ce13cc42a88fb8336064c2f94855802a00441e0814f054e17d43cf81d88eff108420f80108ab3156442a877f097602142a58015195615ec47bc167029d1dfe2ac877f10aa23ec47b4917967e2b5c57c8593162523ee2a58085010e2e0c21448f7810a156442a8019002a1244033814f19551dfe42a854b0ab2021400a866716b617bc65584c90a46053c0b3877f10f712ec2bd477f8a96006424886a90af61dfc3da87ec8eff1e8416d877e80ab015436e48558032215443d84c910d5230e094812b02da037a44fc55d098f103c263487b8ab22154042808710f6227c21448ad86960bea44fc2db0d961aa404380191a2a1b8c111848f03b201a412d487b90aa15640428019002a211c0a7806710d71b8c24748558ab2021c04283e7002a006424a8067029e211c2148493096a17cc2fa85290f362f62423c6670be5210e53b81e714b5208e37484928ab30b7c2ac882285730d9415c483b86ca0bea33cc67915e520d65978af70ca62c42411c8230dc2208c00c85d88b43243c2d0482795f61eb454b48238f62135c3d247b395f2194c58947b18e1a1e9600e8b248eff33345924745975628ea397c22319a91a5657a87a9165119e63298b0c8c371ea457b40bf8d5e)))) (q (q (ReplayFast.packedGroup 6 0x373c7918a668b3703cc4be414982921e922ccc5990b3616745654f2d876625f418e40ab815600e26f0cde115613c665578aa50c1e2a7a772c1991dc91ece3d98b329dcb06442f949798cc217cc0c4869c82933b940a489789e2f05946424e1f89ae3c5a163c2c7050d0526797825d0d8203047968d151bc6387c78c871905b632cc0a481990be53c3e26b8f0e9e630b441a682fa9e5f1b8c12e4f2d8a961e8416d82dd1da13c8655a8ac51e422aea793c5f10bea199c6504b6d8f5a2bd210fc79f063e0ecc10f803a87032b845398b6d14710a4e1c0829306fd3c8e1db8a9a9a1705a46854ee581821e947728d7d1df13c7e5938b0f1e422b9210fc79f043e0c7a78ec79f1ac62fba6cacd9514153c6e578860f15b93c666f18e1f1e1600426f3c6671bcd3bde77b8a869e2b1afc3c189a5934a2962788c447104225fa786c0a300713bde1f88ab484bb1e9412e879b0a960f9c77b87129e171c4c15487189e0f1eac54742478ee6091a77ace8f00fd09763d28ef504b93c0e5558c6114f13c0638f805c9deb1bc468a86ab1dea38b4248832d0e26305c033876f032a0ac212ec7a504ba030438084b518ee3be667586ab1a2a018c33487e50b621c5415284469def1dac63b4ef58d563454417849507ce01a438c8e0107ba300a10dc77704361b724e9c1f705f509ee13d822d13a615ea777c27b045a15ec33488f686f721dc1bd4ed595360fec5404e8f8d660f7438a4e6b8d66092c38c41498322052418f81d100f9097612e86e91cd539ee2f789d30be939ae716875d1869364e47b830097071e7c18f8317069e32724e9c19511ed208e3d086d3063d166651a859914611e56112831e84bb097463b45a1825a26f477a8128865b38b424884ff0bdd097612e854b10450b8e0f38a7c8563003c0a7427b8bde39ec0428ca084bb030437487651c5a124424987ef0fea019c0348c170f2a19a4333814f190a0054007825d05621b4c3d0417b865a29ca060ce6b0dc209ec76a8b83018217e42358eef0c4e168413d8e6b1daa154422f80c11dde31f467185771706274c22d845d00321bec6c982e3084e0f140bd8e6f0402356e1b082fc82f703047778ce304f639ac76a855108be31f45c189d308ba116c6c9861d05c6006400b8d5b02f50b8e37d82a10f4239bc1714d9388363a3c6c98b8d0a3a004a777ce6b018213fc776c6ed092d3b5673586e11da93b8600888fc9dbb0b7c47e4ed5818213fc76a8e6a9cdf0b4c7374797854e0a84143417b8aa217dc1c98387050e1e5c0bd4ed7882a0b6477c4b8388be11742a88719126e2d2c1c985f703362e0a6c9c41b0cce004a3c8c24d0e3105ee6c9828702f61e4429580129d370e443d04e8f8836107400986670ece14aa735ce6b18ed274e0cd89d29d071b043d04e6f85be0802735c27b083215723f5c2d31cdd0e0e12488fc85c70e3c1c1828684f709ec37082e289c300642eb88290336004a171cc7705c609ec36080c10fd61b842704be990062fa23f5c5dd0fd61c4a631caad18c229ea270c0c105c6175c13d86c118c6152c2ae893708421e8475982dd09c1175e2a8801709b2175a6d8c62300d50b8e13d86e118ee09ec171819b0d8236c26f3c07f1bcd0b8e06082e3002e154474d4d1b82ea05dc18042e384f60b8c688c6e118ed10f61a68da285c70304631827b0a961b041718d110879110e53b8c61155110f62a589d30182338c313861d04f61b2c36086e10f42346c2088e8317f6110c21e828703aa097a68dc81d08460abc3f64d118dbe09ea171c41f05c5318e13d80c10dc6217a25cc34f1b450b8e7418eb30f4109ee06082e304f6066c2ee8e6b09722d2c5c1c529002512e617180c104f61774735819b0972338c631861d09fe11ac24886e9170634543384b838c4e066c2fc86671dc112e627f882f1d1e0064414801284f7030413d84b91705318e12580110d66346a25cc0c105c609ec76e847f097213fc727846b1dae338c3138d1118c53b9e337807c9b9f0ebc1d48a689a2317e4210841f1a221dc43bf8ee09a2334446e78ee191de003c00d8e8711b53b761f3882f002e15442eb4ed781821ba413d4429954e2f1455e427b89fe125c71684910a9618a42fb801704f505ee157817a85c710a406082e30c4e17e423586e70b4110a62148c769da7194c57a4429818213fc214819b0fd6199c6be83c11da63b5422f86dc9dab1bb42484ed38cce066c75a8eb9802633360088ccc9d6b107c2ae442985c6152c0608429002e3a6e22e85d688530b8c2a589d30182189c30e84ff092210a474186ed1d353ace16d82dd01013a6e74d840f0ab93a6e21186e90eea131a741c9d31942003c2ebc5d70bed274e0428193194217da214c0c105c6189c30e82af08221fb437686e910390b8e06084ff07ce20bc7478497002e154425d85d713a618842fb819b05c63a0c3388087084a10a4744c80f17413a0e63b82e38aa2006400b87e90cce0b0c3eb8b5f05c539de15582af0db9274e23580c109fe0f9c2ac882f1d1e125c2fc8e7713a631da658ccb10f8d39de37c85a1964e24c43e185a1128d274e00b85d70aa217dc0cd87eb0cce0f0436e47a38f862c9a2ebc16b04f7064c0a740c1818209ec3d185d70d8224dc4e9848513ba39dc73280811d0539de2a588d30722214a4e9c5d70dc6274c0cd87a304f6) (ReplayFast.packedGroup 6 0xb1c7488f470cce004c10186e1058a1bfc23e8c6714ed11f66a18b271262399c2ca42c58dc224c422f845b002e11ac16284bb097a11f40358b191e7a091435c83a1072e244c37e82d3176a102c06f81250b5e3c7a162c9311a86012c3bb8dd30dba1ed43db87a1044a38f41698bab058a0e0656c8aeb14c22c7c58a856514850b162ca8947121e23943658f2107021d14571420388be116c2358485090224c463e87a100d60b4c1c583950d820b1414381db164e2c6435c891501de29dc5488203157d3d1e109845d08be0e0c22f85511b493cfe63e8d549dbb117c22d80191c9331f4639493d9ba6004a163ce11042611742a885f5028a380413d845f070633a4060893d1c921bbc163893108be11ac3d082d3164e2c643658b7312921f0c6fdcdfb161d39262a880130a5200642358e4905b23a0c59386ed092e350c0348259072e0e845f18e67928e239478f4e4988be116c00c8c72927b084c22e85510bea0514700845f19d2116c00c893d18fa004c2948c729c23084c22e845f07060304674855104ba117c6d24df9921e2c64365c6cb14ed24f622f845b090a120403586ef0d8309143d0838b1cde0a1c151c2a30d811b2e6628a5a8b232c64241cad314b62bd453b8ae5147a164400542c78d96120c1e382c700d509ee109845d127a33a437c86f30aa2005c13d84971bcf019c708427b8182084c22e8ce908be0e0c13d87b50d2a199c33487ef0ed2004a13dcce90426154422e845f070624f4379827a9b67342c6a94da598fa261249ec21308ba154422f8ce918fa380449e8383130924f6333893d0025364e2c88acb0b4e28d22c8c58d0b2228c26b5cad115c6169c51d4d6192de364a674c21308ba117c6744ced8fb612046fc402994ee2b9455f8b0f005228f2674c3830f49086e10d8700995f31b41cb4c89878a0b1e12282c696d30a9436e4329865229da5a1cb43065e0ccc52646c1853e1b722acc22707cd146e28d85290f310e0e2a88e011c3e3c2c00942138706052410986c10ab2399c5c2840c8ab305243608383042637142fa838b081a156249ec7ff195d24e65b68a908d83084c1c18149018224e473386c105be358249ccdc51c920b7c1cb81d783ae1e82109c14904260e0c49c893d0bea1aac4b1cb690e3124f63768e2c92731b84109491d8f3a17ac644482385be33a23d8c38d0e310ace16f82b28d8317bc2f884f3028a01aa2accdc51c91084e0a480c104263454015855905be0954008859982960e7a2acc21302921aac1c18ed1045b0b843d0421387060524109822d029a02fc47e43e78a4a14a436e42138d820e0c0a48213092a124c1f3855900d21bc47128e010bde08142cc8c7684430b7c3578939044200422ccc6670f621e742cc47b191fa1abc49c86d71e211b061c181490d821ec4411822c90bf09240ec4823829a3b743d047b18dc605241c186c10dbe378c7128e010bde1664322c7a10bb30b7c24445998f420b7c6f343838a960e0c2bac6e10bb10b8e1718a6087070e0c63b448980fe020403e8df087070e0c2a58db28707154c768854b0dc6378c3d88148856709541cf42138292030416982b3042613fc2bb8ce318da33b43f542138566152c0a482d3042612241c184bb0aea1eec24882ff0f4201a40e786ef03fd0e0e0a482b30a960b4c2bd80d10f42103435588fc84270524159854b05a6084c25d8575070638b47128b6f11fa152c2cc43838d9612343f542138566152c2bd80d9042603040a4848901a20e0c1968e2d1c02166401e807f010219c477c8eb88b330b4c206448985a63a0a109c2b30a9615ec06880b71c66052416980c10912084c37486eb1c5a0cb47008f45104635ac48e88f911e623644b1893d0b3203ac322421381820524159854b0af61224068885f1c5a1c041968e010cba3b4416986af03da084a42fc54b0af6034406c838385a6121c1c1448981a20364169848d070731b40358383072d0ace0a480c1056613fc417885f18da040c0a684889ad719746d242138022084c49c42b38566124c3768d6a9e7b24c458c86b916e625245f18b269dc3074436e4db38ab2030477c87a49b4b0b4c3578011049e0e7c2f487a09ad705240608d6b1c4a1ec47684c41829619842f942b38dc20aca247cbef04b10ace36586c1029203046b58e2518360b4c36f86e3091e019c1598c4118ed24e649c801098831e84620881d00c61fbc3f88dd31b4a1dd433480109883389432f8db30be633ac50e814b1dc10ace16983c305663102244c6cb05a6122463687eb072e040c3208383849a0e0a6b5c2d309e60f9c63686cb072e040c3f5814d0c8209341248d6a82933cf479c81491e7e1bb4716849109fe3d0c3dd8cd51c5a019c27f8c8500d2030418b86d30dae1a0c38a86949e8b3b9407b4d4d810e35327a1c54b1cf615ea7a0c225062d3cfe79e85d9029132862a58e7b045a328404288f69e7b1b840a448d18f6e0d744684f3b8b863af279cc14901821b843768e2d0922124c03384ff0a96321473d87a10af61b4479bc7b50fdd3cd63db87ee9e672d3435c43698e3e0da2797c2d106a2368c3d081cf1371350e6d68acb1a862b7278dcf1b15f53b6e18082fb06ce0372642c79f0bea3804642425d90023b6a0a4cc7704ba0524371885f0d8203043d28ceb0ed6260a791c7c71b9e299c4b88a9a8b3b)) (q (ReplayFast.packedGroup 6 0x160e3fe85829eff3b7474fc4d10e2513a62748e9e83ef07dc7984f7d95820e8c53c45278a4e148c23480809ef720246824d198ee234627bcc62919c61cec6e482750e293dde26b89aa898f131c3fa4f638fe20abc7b14f7589ae272a7b9c8b704ee0fa27b8c18d032e04aa7b7c4290f861f1c4d4871f07522b02751c00f00223a8c46d4f6d8822104c4774f6b80ce140c5f04f69883a01f4776c5531dd93d7e27a85f691a7234c774819311ed3d267af88d290d71a9449b87150c261b3a3a2c4d710d61d145ad496b89ae3d22435c96b10d514be1d48bbb10ee31241be871d0a5d3d9e008801311b51e8e2ef87a29bf737ec5934bd18562004c5e84f65883e1fba7b1c42111dd3d8620d898700fd373e6e787c49ebf23dc77443838d6213641c14ce980ca33a24d7c551135d3c6e57d8f1b156e2f145504d5f8fd2357c2fb4f5d817a00b27adc6270a961f643ea83cf16be140427b8f599cf63ba27abc6f70c5a3d562b987d89ea709346924f51829a02027a7c5bb0af13d3626c807e9e971bdc3ed4935828a24d426145418fb6150406986f6973b2e745ca4f49935635a262ecc5d19c53d1e12a81d89e8b05b40b782fc9e7b16ec719485f85be217a79cc2df07393c9e153839897c317bc5f085f29e4309141cb4e71802639c278fc01501b93c564ff84771cb93c3e5658653159d3a461e38e909df3152c2bc4eef810213721a3c0190d620d1a645c6b109b226aa50ac2e11916285400744c385a6130c03549878d660b7c4c34eed85c2322a6b4cce31ad131360078c4c89d73a445ef84ea9dbb2d7c3ed4e9187320e5c0a28e90935f1ac44d74e9f89da1ae2748c24d00d53a0e2578d0e9857134428242bb857630aa14bc275052d017e02f83189ccf03447744e2998d636d65918b0f1b6a1e025aec3a916b9384607880388d931b2439c8d34968f152c5a34a0997ce2eec02e8a09173537e66d88ce31c5133a62a580d919d136ce1d7837c83430b640d04db199c6234a6becd7d15b1361626e8e249afb2b243078ace9adb178c3d04d538722134c2fb4d3f87a212ba69cc417082a0042692c2e11d3d33a6671857e995f15442f885ef028a13340354c8b829a2dd473f83990bee338c4b1817709ea191a634c00f19152ed62a8855300f92eae3cf839e93cb0b646c249638c3e36c2435c4d70ec21c4a19dc40306751e8e73f8ce288fb134c009427b80d22792101c103073a0a9c12c414985020fb2060c20309fe2eac37086ed0922006400b814904f6189c67186290a961bbc71686e70bf2030423585f7025e11f44cb814f01061e8c67587f10fea097c3db88030eaa1b5c18e82cf164e24c46588947129225044878c6b17522a4443581db050e0e846b6486b9e2a2c8a3d1cbab0dda1bbc10184ff04f618a42a586e11c5a05242fb847d0aee15c42488017029e062430e862719c61b9c2fc80c108d61a545b0827704e6112c40c87bd06423354797886a88fb2eac10184ff04f6152c37086ed1d0a38b40a485f70c4e338c2bb86ef0dce17e4060846b12c611f449887a3175f37e44a34bab8182052463b8ceb0f492da62a88013029617da4b7cac3076e29ea417cae10ca62b723a2c16b0bed0ff61fe8de08d3f1e7c2f18e7e8bb72b8429c8ac888fb1fac1698275195d09ee3708eec842729745968b1b155629e451f81e7067a0bc20a4c213040603040a4827b095e1fdc3eb83d10d823ce20c7c18f163109ee109820309fe09ec0a486671afa19a4060821304ba1d1410185df0bb6192427f85f908d615c43148577105e1bb43778ef909223a14025801700261b043d0877710061b746fe8e91040e0a9469f812508fa1a7c4b78cb11522253452d8b2315522afc419807a92df2c5456c8a6115f62cb4562896f14851a7e5538a59163e2b4458d8abd151e28ec69c80410d3d11f649882d307360e8423e86cb127b2bcc421c7ad151d11f64898b73120e25243e5893c8293084c10184ff0292189c13dc82f1dd9063e4218bae8293084c10184ff105e3bb413d8d4d040613fc4178e4f0e8a084c2ed846b0aee338c0a4801908be1bbc0c782c718e63b74797847c831f09ec1018ce30292084c377845f0ae220bc3a285f9018211ac5b08f0f049a09dc1398671031e112c40c87bd064221ac5f68cd492df164c74a493d962a2b6457d8c39165921ae4358b2f166a2c8453f8a6313b62ac2435cd890f522bdc7438afa889711443db844a8293080c2ef80c1029109ee4178213040613fc30e8eec8293052413d8e7f05c2259a417c6e104251d16373821285530aa45b446c18cce19a449e45958eee37f2109c7a50426080c2ee845f1e163c3c009866918ed12564838c388427080c0608149042613fc2ca886b092916562ef8ce304f639fc17088fc84f70b7c124839e8427080c060814904260b642ae42138bbe176c1cf8e83049a338c41742038426005c2a8845d08be09ec10185ee87170d747a24381870229f213dc7db0bea38043d0838b12dd080e13d821308ba117c1c18ce90aa2005c06082030b2a1b843768f271aa6019c23584971dde1ed43dd8db31a491656109845d08be0e0c34a44bb977631a4593447d876224c46c486b916e6252459487a91542017453742c78a521de2162c65d0cc2004a101ce11042611742a885f5028a380413d864908be0e0c67480c108d6) (q (ReplayFast.packedGroup 6 0x3d9c02d801a8f631ec4741c6ab19be18ac4a1856899bf2dd42b441258f6a04942c8499b8ef231ca3d8cff50dda1ec45ba8cdf0dc2151c4cd879f0aa2129424984890b321de45d585dd1e3a17b47e98e211f99166636e8f1103a216624cdc04b16ea31f43d0899b0be20b4c3da814508161edc06f81290b2115962b28aba993318ac6ff84af0c5a1bdc1268c9899bf337c66a47b19d061e7c275873d09a21f6c3d885f29d071e847418b850e7e1f6a66fc35b19bd3fd6257869f1fe731f466a4ff193162b4a7f7c6f710553fb62ec87a099cf2464673421986b60862687c0690c3e343a7f5cf271a4a0b7c03f448f92c613742474c1985c23062247c24f071a123c2fa4fe985a6040c1cb8145029a0a5c76d4fe784a61d327f2c4a9073d3f8e6418c4d1ece23e44a8800b1be92eae2ee8bab0be117765ba824f048a32bc03f41bb86da06ec2ee429f902e396420183570d12114c7e4829f1e5934fe4068f5699930db40dd85c3024d31064b18d0e843f15446a78039043d2f56191882c8d3b1a5c0a58eed056601f234bc083010a3f0a0dec80d0c422f5469f829b07a637fc27e8b870d3a1a5c62085c30379284e20487f0941f332478149d180ce01943a9499595a611dc572484b932a2744509884a939b26444e68a0f10950a76407829d05353c9e793839c8acb2acc5178a4d157a15945344fe19bf61f1a702c2df1c093f767ee850a9fbf2a747828a4a9fbb0f045e34fa595da3e9458b48a5920e22927edc259073528062fb8a010be115262f7852b0c5615227eccabf16323f5e5878b2315a628f44c78a5a84330b6420a82189fab0c8c1958a469fa71f6c2828dfe9fa330ec5694fcf850208127e6c28304093f1614283ec97130a145c44f579eae34fa7c9c03900760c6a64ccc990f2120b641687c6907707e441d47518ea2268a761cefb002224647e24bdf852e07fc1408d24926b0b4c1e789351ea62f7c01d807f00fa00e47614935895e306c39e893497131d4c7cd8b889ed3383c71e803b1f253d1e3348f68997f1a9416981f51e8d32662f2839a93cb0ecc009897d197e279464c4d5f8e36353c6af4fcb9cfe096241bc539106d3f2616c8316906f16fc3c441e3906e20f402281e304713f1e334841d0fe131e63c18c79087506a60d4867c9ec3069433f4d3f8faa34fc3eb4efb9ec20b840a68efa9f8b052c15980830cd23da47e1c4d916d13d863b982531ec21ac47e0c4d90e353b0613d8f9a984b0b846128e7f12c202d271ec6b11d8117762e18e3c848f177425787cd048d3efe3d68a909f7b313c61d4fbb883e3eda48dc41112353ee63d68a9892a3003c00989509f6f1ffc3b487ee91f3003c009801111f1254600889509ef72fac6bb479984fa1e62286c5150a1a1e1a27cc3f509f13a56062855e847f162c11f48d18f7623424c7c5ad1d29111640684448bb30b842ec4159811e05621f5c19b07d50a7614e8cfa86bf0f5c1af43fd879a0ff20afc15f131d37ce3b588010fda197c35586630fde066c1e086dd088e0a9c38d893709ee2daa441ccbd1105312e47b8df2926b24d40354a15829a2852468c35711a111162da84448bb31e742ec420385a6080a3e9c1911895056600f815880ab1abc02a43eb81060faa14ec7d3053932360348c8c86bf01941af4c158c22305273ec2d31cf93a8e0098ea29ef31a947bc47458cce1d12156c2af055932862bb8ca089c31ac4270400b8b4e002a134c269024d27f62fd89fc9ec31dcc7b04e658cca3dea718ce6516e9175e2eb835885730b5415c456b8cca15aa5ecc6af17b1305e2a58c1687fb0b44718437786ee0ff20f9c6a903e53b7e32f8ede9df3189c77c4b3b85ca2cea78ec79b1e3910be1a5842e9e2f1494252411185aa0442512c087144906260c48f1692e711744b94033850a00ca7dac1a50cf93e862108bd09ba30284149458587ee374228bc6211f422f543ea82850b0a32e428b83e29f4b3e945904dd19ba229ba798c1f91e6131866308c0d1d013ece3d68a829f633c2c30987189f5f10fc3fa4cef99de2b727d6c2ef15e93eae5718a6d15ce276c5284fa9850201aa600c2d10aa615446008f89124d3e66052816701b92dfe5bf82fc9ba32a8456e8af1156e374451a4f7d94ba2aac53c8ac11efa0cdc7cc4fa78f7a048c2e4486d802e154c43685f692f30a0c3eb451782d205bc65285f30a2e1a722c2cbd50c4216140018b8709fa25e45f04fa594fe2b6c531856514893e8e2e28d9e9f4320343108bd50faa2d7c27b84fd12f23daa615cc2b1db93e7e47d8be09d770c9419e8a2a875b2cb415f8b1514860eb475d89a29f3b205c2e181bb06da13ec0428e3c9f37140c3a94f9995ee2b9c4748a3e9f2f0b443d0843508ce0b0c6178bc69f2b152c30e85b50af103ee07d80b49f2700e42854f0d9e1a26e27c8c47715b50ab621082ad12fa142a7b3c00f1ecd3e3e40184ac9f1b076c05b8da28b43035c1b385bd0b4130de19b8c369f17170c6cf4e4792be391a029c47705fa0bec05b81db00a53e260e5803a9f0f1ea45294f858a96189c4cd4f83864a29ea617c5ef185e17da2f0c4af0bc21cfc7354f5d818a3d727c0c411082631a20f9c74903e61b3a436c52309b910f60fc843c83ef0f7c0fb443f810a10fa269c41f0fe910d6042801709a6053c2fb428b886610d4145817d10d9) (ReplayFast.packedGroup 6 0xb7c00c80df0dda129414382450442020c0a587791dc20e72122c2df0396073412286dc850f016c00c86ed094a037c143822101061de45ec8cd4850f0e843768039037a037c370893103b62c9c11e87c4848b15241cb423d928e243c0a4cae517162c6202dc0df029200e40de80df00b6122437786e118ce08043a589310dda14743d082d9164e09140a583951be20a1c2fc823d0f850a1e65785ef050e1184151424580b6122437786e118ce08040de874b0bee17c42308963133609143cb839a8a3b00e40de8c6701be1b8449886ed0dde0e843d08b850bf22c9c3e3823d928e243c58c89950d9508b65068ad281bf00e406f81bd0a3a1a747e640df81be15442a9823c843f15442a9807d11b2236c5f7879f0096087c11689451d2206ec0348fe303fe349a116c71f1d4e0afc6fa8ce107423fa206fc6ed0dc21bbc01c81bd1a1e31046338065045a1ec406f85d90c8a1dbc01f8cc91fc51ec65ba8f53001e00cc01546458bb21d543b78df511de13940098c4d1d463a9c00d45d992fe13644e5422d8d2e08b403e405b829a016c5ba40398dce00e2045cd21194a00ee0338d1e807300e4043803b0f361ab435786ab010205345ba85f709ea022c23dc27b0c8e09640bb8d24811700e401d879b0d5e1ab4040814d0bee1a8c5ba84f50bf21aac0438085011637fc692847b19f6109c37786ed031f1b4c6118d4315ca2b4c58c8477031d00ee045803b08063352029c4d700a500ee01d85d90072021c042808b084e18b437086ed1a86014c4988ae5164e2c646fd87c3128e2394656855a80a71db45c7403b8bb20b7c3d0803b0226178c315403b8116176416f87a1007600e40438085084e088c37786e10dda18b43228393070e178c0ec87d90fb61edc14182051652350c6c587a91b12014c56546458c5617ca316c5230a3e2f62315c2df0c5612bc6ff85dd84920e722ecc08b0072353c24b87a11aa6020201cc0390f361aac293c56919be053402dcf5f128500e6045851d011600e4203840500b637c201cc05b007205262a88553091100e60458e9b18ce022c02d8549007217dc2f884f504f6348426e8ed708c2149c4cd405b8072016c2a8855300fa052202dc6ed0dc200e404585d9029605341c9805b06b23b045b045d98dda1b8401c808b0bee17c427a84d91d82191c49b8175142a01f402d40399d0600e22a4c2af0ef100e604580390a3b34e466a403b85be31542f082550fb60e740a286f68073125c28e879f0aa22fbc01c8489007601f45be8f57084e1edc18d451d892e1e8463e83910be217dc316851d0912118473b899a8a4f0aac36e451d871e2df47f78c5700fa3bf224bc5530459022e373808a881711dc565438d9a862c642af856108ee35f214dc0f903860672092cb0f16463fc458c408b81160a74776856905360e34370812508160b7c37786ed07a635b41cc440b8ad2353c2448969078b128c5a8438d8d2a0a6c045829d1dda1a743708ec100561bb4205429d8dde0a7214dc08b16ea337c14d87b1071a12242ec86e1078a17cc0a28497094233e224bc1130e96176424986ef07a633d41cb824900d6141428e85190db90f4e5938b1912620e841e18fe1132a2eba1e2c0870a46132428f8bd90dde0f1c73186dc85371bb40458113078a1b843a5829b0aa22dd42a384a517550f1614d808b02262dd434e81498aa2052214dc08b16ea17c40a5829b1be219142ee8113195e0f1437783970dc239bc3a58c88853717c40a5808b02262dd41ac81498dda1b8402d4113901e0a6a045c08b02261e7435686af010205347768b751cfe12ba089c6ed01161b84089812502923bb459483d3094600f42ec840d0bc60e641cf8d2103a233dc6aa43d38dc205240928b27126217e43e1894918d63bb4043808507a6154423e896908d10f4e2ec80810f42178c1cf81d10dba1d546da4149824a021c042862b095e125c34f87a105be0b842ec8527094611f42a441259a2a3264760411381161b845ba87b1071a17640408493024a1d2c0a48cf90226147c2828c6d07a533e6594838b1aa90526370808b0f622ca43a5838d09262dd404085d919f2044c28f85050be605140358249072e052442f82231aa933e61c58cd497173764569438d810e02142a8847d0bdd049604587b116ea1b842ec808109260494089851f1fa617cc1c683cf07a70ae47f4438d810a331c0e08cf90dde1b64025838d0fb21ed43db812d0b21049637086ef024a0f3c7f44125811602145ba87b10bb202041c580fd0dde012c37083d30dae148c2f9814519f207041c681250fb10e361e8838d1c750f4e045808516ea1ec42ec8081071603f4377804b0dc21b7467a8dff07a613240e080df0a5613f409287d48717088c5ec8cb3062e148c1c547b196ea1db41ac89870101022e3d88eed0ad21bb437087b101163b047768e9716522e2c78e84a497172ca45c58f1d8aa23cfa5c5c5d909121e842cc85e317161de274bceed0dc21a74015840b8026016a045c6ed0116129423085510bdd022e2a387b10dc23fd43a58eed10322eac2a88caf18fa1e842f8806505a63a5c2058cf90dde012c2c8808b1f4d2eae2ec848909261e842cc87791756177478e81450bda0e5c2828fa89feb3bb4370869d06b21bb402d4fcd930e1dbc008405b9a861294788876f0022254447c8e7111de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c0c38f838a853f251c4a688a110660a7c0bd43ad875a2a6c04a8a68875b0e2c4a3894d114220cc74c817a871b38b41c387168717373c08d8a66870f38b4339871a867716f475b42c78ce60302162c0091df10a7e1db82e6853b152c3138f5b0fb200245f2857e84bb200c1228cc30536004c00783b3002239cc12e429b8cce2fea12ec8031986091475c424f8e960302122c8030cd23412116c76d1ee9063e1168af48293203428b41458ede1c6a045c5f70bde05ac21a4039806e00e40428669083a052c7e38ea50fea33ac12e87f70ffe1d54776814505be0e641cf808b039a07441e68cf705361bb41b382ff016e1b845728931071a38a44734145829610743348083010a3d1c070855105a617c4045827b1fb500e63738037028a00e40a484191966088c25f8f350131052601b81450072106416c8305048a199c4f2863d0f6e374a0a2c037100610247528dd30d82018c3338ccc807300dc01c81450c92199c37786e10dda06ec0a4801705c205340078bdf1e4e106c77d8dd30fee1edc0c782ff01923f6211ecac514c22b6458a898f148506ee00c8011094a1ddc4104149806e051407e86ed0dde012c37086670376106c77d8bef00fe374c35687b50f6e319c0a44221956a29445648ae3131e28ca0ddc013007b0ecc01e85b111f9051601c8037044208f437786e10dda012c122801905be00442ba877517f6014c64b87f50f6a1edc498874b01fa350c0a28249049e04ac58c805303762b92143c9211929093e7a281c08377014c01b877505be1abc49381db039607340f886dd073a130c24c85190a3e0e8428281bb0bf22e2c5a687ca8493012c0a44145809605141c381c102563e6417e8590848b1b8401c823d0ad200e411e8037044209140098bbd088d091601b87751a9e02041e28c9712d108f601b8221002a154c0a68b75001e17dc3ba84d70992325c23d4221883628720ddcac514c20eb456c41499186164201cc0371be6200432f825d17f6106c6734037807200dc35686af0d5605240a5819b00b5063e01d8d211b09052601b86ab0d5e1ab43ce814919aa100c1ab8f411f2605340704149806e05242b481bb0072353471880370d561bb435185690bf21bbc0c741bd9fae2afa0a4c0370da61bbc35186ab0d5a1e7401c865d037615a40a6800f1e4e05340078c230292105401d8c191cfe123a0ddc0370d5626120a4c80d0c4237fc07dcb871c4900de373803680b7020c03e82e101c100de01c80370296066c34a82b3176a3fca01bc05b007203ec0a485510aa600dc4b380530ce100de2f485530aa21e7c32e829f037a1bbc37086ed17de00dc0dd8fe31a4e0f0c10fc2970739052602d80fb16fa00e437082210292014c00841498072016c07d8b7d02921b8411086ed043e39c4223895111de004c00788f90eaa183c751801b0a72324a10fcb7d0dc20884377824507cd05266338b7d0cba1bbc37086ed0442012c1d9897d1fc60cec0dd40fb80b600e407d829d0226100c20285df1be20b1c315852518e503ee02d80390dde1b8437680fb0f3e15442a985e9091206f41f3865d03a20f4c1ce40fb817e1b843a580c10dda1bbc02d803901f60524244814d0ce235341e983e70342089a0a4c3c50ce103ee02d8c670dc21bb4377804b0f420b640dd859080b71b9c01c805b092e03ec00c82df081a17a40de808303360acc3bc8ead0b3103ee07d849700723fcc2a884891a7e259a07dc05b007203ec3cf85510bd205240de808303360e7c15981d10ef23aba0dec011049e0e7c15786ed167d052607d85530aa21e7c02d803917de259c244897f125a01f400d86ef0dc21bb43aa81bd043e3da421340fb817e319c02d80390dde1b8411e8da5044205240a580fb00fa13647008ec10e26030436a89ae8293003c0098148847b1b843778c6700b600e46d281bd044300ac3b782530e3617ac26c8b891fd506f633082c5001e05262728df5088e23bc626801b0eaa3a8c75340fb8332066c61240e19f960e7a02dc03907ce016c04380850f3e353c2f482231d95016e01c83e70e5e00e42928529010e392201cc6e70072016c35586a30d5e1ab43ce879b02921bbc29381bd010a02040a68eed16ea2f7c20186231a4e1bb40258f9d01c203ea0a4c05b0d561e6c2938039037a016c35586a30d5e1ab4042808701023bb45ba84270bf21bbc37686d31846052453b405b8dce00e402d8221010a06f414380190a3a08f437786e10dda15d43a5804b0492100c0dd853d0716164469381cd03e2130a29ec2df0c3e258c2f183c70bb9092629e838b078e092229ec69f12c508f628e828705be006401c805b0442021c04281bd0dde1b842ba874b0a9208f41c58c6d1fd2109c31683510be60bec17e81f10c810e2e264853c847b00e402d8085010e0a1c28e85490dda1b8416f8221037a3354111862d0be605141c5839303b2076c5938a7712622afc11e8b548717088c16f80151f920e2c28c88d084930b7c1cb8399049205142f6853d00d5152616f89630bc6092434f839d084e0a04111885e8a3b02fc14342a3963628fc52e800b15a90a1e02d8d4f007208840de86e10e9603041e28fec82932c645728931164e1f0c4a3890f0d96052423b81e7149d091663e82268443014c26b876d1eee353c4b185ee80b71b9c02d40df849a1cd438a405b80b6) (ReplayFast.packedGroup 6 0x297a12fc5db15cd086e3ec832d0fa906fe2af8ae08037006c374821a830b253c2ae414f8a7a17da053c9eb1c86279a00dc0a70cbe086c0c285b300360294726401b84d6029c32f8185043618541c5854b0c3a2d6c1ac814f003606fc4ee8cea837f0044768414f81061dcc0a7807f0d660aa2053c1bf014e086c243848b04d6152c1d68ceb0d561dac5ad89dd0782393c36e40a784d6097c0df86670cd2003c3b9821b0a961aac5b78983014e21ea24bcb1b161a28ec52c89a513462af212fc1bf04be086c243847f091609ac2a583ad19d61aac3b58b5b13ba393c788425f843609ac0df847f0cd2199c355876b096a3c420dfc26b037e0eb40df826b0a962d6c1ac85f104be33a4733814f092e3b9c7a444978036052c28e8c68829f020c77d814e84bf06fc24b821a837f006c0df826b04be1dcc355898287672cec59e8a7a8553019c03289cb0ea6136477a41bf84d61aac3b582a9037e09ac3b586ab0436006c2a585791dd22dbc3718e7b014e136403f86f103a627820dfc1bf0cd2199c1358efb1d86123c1d9800f1ce506fe334866704d6086c2a586271df23bac0df8e7b09b22dbc355876b014e12dc78841bf837e3d5a29ec51f08c22802266c067099a01f40a744978a963d3c24b452788363c8228ec7a713c913ae35686af00fd13960fd8dc8892f152c2f88d991dd112463fe89a688f70d3c18c41bf8fca1fa431386690a963bec7188e05091e06fc3d084eb123a1cf438b8e410be9110e0258122865b331c728424f96ce1f6210dc54b04d6086c30e865f030a2d6c1ac8ceb0326129468e421b84d61dac10d824f078a3de2127c26b049e0cb467583c511a50cb6135854b16de1dac355824f0cce19a44c18b37094a3c441e280a71dd1086e135876b0d56093c2a5821b19d61fb42eb832d08861d1425285b107820aac37587930326108438a8db10496089a221cceb11a60eb63b587ed19d61aac00d8ce30c4e3ddc1d6881d0826111a10dc26b0ed61aac33386690552086c156c76b0d560ab426c84a50b620f0415280630f261c52156c6ab028a1e3c15380628437199c33481bb04d61aac3b589830552093c00d854b04361294156801709b2379c2ec43c58d8e03021d6c777143a1fb4208881c87171fec7c24387900e330a161cbe7177632c45e98b1e85632acc54289b1149d0ab62a58f1708b6118473d8eea849f093c13542a98cce19a4223429f8d5a0f14009426b80361e9212fc01d190d006e376801a82f70eb4202838b1282253414f8ba9106605ec1db8d2304d628b2067cc2f09ba28040338996803709742a5801b019e1aac3b5824f0516199c334825f088e215415486e1070e1c52145c76b0d5633ac05185d7094a16c402a82ab18e5097e067824f0a962dbc3b586ab0cce19a44c181bb088e15fc73d80a71e99093e2a58b6f0ed61aac7028efb05c20a2c4bf848f1f850806068856881b7020c3fa8193140217dc00c86ad08c231ca067c01b1271032e714894881471dd47d740958eca2e32045c9bd0ad1006e2a5850500361aac3b58b6f1c1e31f44bf84d91aba26ac4a78fbb19c61fdc4408f5880371b8404a854b003638b4051808b0cce19a442a80cb00ce189460b8f4305621ee423d40cb89223a142ca848e811738b4196808b05861edc3f840a39c5a152c282830518fa1ab4742832d0c4a199c3348e2500fe279200dc35106b60d742a5850504ba3e5406580a30f720a6c23d80cf0c9219a4247800f190613947388c4d11f23d9c373801a819f11ec14d854b092e1fc403480651f41028e2a5850504023be42bc857d01b618946cc82dd0146033c3338669001e107c3ca40cf802e09742a58a0110da021c5c6825f059e1d2c06740cb86a20d74182841905b2032c3dc829b1f8e11ec4f240cb8a963be42bc80db0f463bb204ac6e10a9602540658f290a0a09741568e2d1942093c2b8851d0bdd093e3738e23049d0ab62a5809501963ca4282825d08860ab428ec6690cce192437786e70f6a11ec2478c8309ca39c462688f91ece003c00dc98f003511ee20f8dd2855b1d0c15644438a9615f423d84430cce19a46a28fdd01b5025637080948a0b0b6c206447d84be2d12156c25d0dde1b9c3da829b0fe2328c3f682c30efe10841568f63001e141223dc54b1a5a15f422180db05a23e5c2068f9288870b7470780a30da60c6a065c41918fa0b6435783190c7a12a407040959e5209742a585bd1b4210a437386ef0fee24c43a580c10af234b42be85f90c4a02dc065851d08fa192433386690fca2c9c221894712962284483809515822aac58d8a791aee297204ac09515762adc23d8a68812b149c04a8a7314de30e45354095866e0252293ca5714a630e4527447d8e86149c3fa842113d22f4423e862d1ddd149e3a187750dae14fc5e8451d8a96106463e82d90f461b443fa451983ce145e1d18cca823712a418f4095812a046c55380751495141600d88d911b623cc47a88c5128a0d0c4ed44c3866e289a24bc54b1bf1123e3338669002512261db8bd48517152c333877109ae25ac2fb86b11ea109ae1db826b1b6604e40d581c701420a2a23dca9b0a962acc29c85931c2e17e42bc857b1e86117406580d5194238b44a2873b1d1d10d6065857c885316f42a58e3301ae0d9c62e85bd01822d1a202caf107a71eb4546438b8852)) (q (ReplayFast.packedGroup 6 0x2cac1f786ab00b21b947bb8a5f12c614cc0298a7a848b003c3d2865f014615720c6c1731ee505ee6248bc50e3a17e468c879b16b5059626b8771001e197c5c78d4f188217dc6458f50829f1dcc26940a399d6107c154409f88321fc2029c085001e197c35180a318fe0b447078d4f03ea18b415540498eee1fb2014c7691ec9003e02986e10036014c01c809f0092003c158809500b21bb401441439f562a7a02cc6ab19d60aa421084d71a2a3dac11640298562006c0298049001e1dac3f68803007233ac2eb83ef0d56025404f85cd005227b421184a5031a16c437787b50f6e31cc02c804b051604ac00a81d1039634046778715124e134438e83810ea609842b284050c1e34ec0bd400f80a61b8400740db8f5a294a014c01b00720a6c40180a2801f014c376801b00a6012401487ed0eca0ac400787550072091406d402980a61bb415880530ffe003c122801b00521d5401c80da824b346c76d410188c21292078cae704be324a06dc931097624846da402980a6003c042801b00921fd40cb80290f361e7c2a885530dde129402586dd1f121ed43db8f71124e0922014c7f50842021406d400f801e027c0248bfb1d71003e02986ed0036014c01c809f0202200c21187e70ffe0ac4024800f0f361e7c2a88553088e0204111862d17b21bbc24c87b50f6e012c18d802904f6096c62f81d9040a34f405b85f91a862b942af88e7060e0492014c5f31f3e05943e9400f8036014c01c809f0202200c21187ff056201244b4829f001e17e42f781430c5a1dfa007c01b15ca006c029809f056201244b4829f0ffe13c46a180390202200c21187e7029e2f640a1827b18be003c759852b010213242f2864702ea0ad405a80e301e21bbc16188610051003e0078a01062627a20a1c74b003600e42f885ef11ee0c4c04084c9028601ac3778f2f07ca0b3c23e4313801e133426e414f8036014c01c82b10ffe350c189809f009225a414f81011006108c252814f0a3e3acc47b89e90bde30bc00a827b18be0ad41a3835d06b60cbc51d838115e6318453a434786361b6c707432f86ba0d6c241431395562a9c5578c911539040604f804902021fd2158c0530092325c3b587f70fe20ac421089388563014c0248c970ed61fdc5fd809f1d710a260a58a0084d309ec7cd834680a7027c02487a500a600745898ceb0ed61aac3f6831309ae34547bb82b10e362cac34186dd0932128456b889f09ae1c6c12083ef155a006c5748583051209a43e68ac3131629ec42388cd074604bc1bd43138f4a012404f82a90ab90a261448b1c8563135c355878e855b074411342698ee2160c26b87f5087e1fb42eb8eb3010a0ab43cd826916b617dc38b87d111ee184c18042ad89ae1dc40428f770e36383c25786130557358442342a999d61dac3558421088d0a2639b83c510d5014e02487a5013e33ac3b586ab083a1fb422384d700a63ddc6af426b8d5e26e20ddc2d101e611ea0c2c1ad146104063ba8eb8819f2b5c23b8b1c81632b845a98b0c813f0124041801b030a1ddc01c8a1d0556040404380b1013e3ab42d840b18106021c5f786ed0375027e043801b030a1ddc0248a1d0556020c01c8101019e2804376808311ee021c3bb8a1d0556027c3f6841103761bbc03f804b0f6e02c462589b90b2109a63838e12848f0cbc5a0418580923ad450e4101802e1ab436e855108c227a204fc6a31d61012633386690092123c01ec00f002200f2024c38b0092027c080417f8dda350a04fc09f00c61fdc7db86ab0ee63bec33486671bfa1b8437687b7094a383c31e84d919160aa47858f9b190904061c5804900361bbc04f80630fee200c7db8efb030a333c0808ab71e362a2457b8a5307520c4a080c1850c920e2c77d8049013e3edc031880302fe333c7d98da907521bbc35587730202183c5e2894b129a241c4198c390dda0ac2080ca8d14ae0fc4080807a830b0e2c024809f00c61fdc413417f8716012400d86ef013e018c3fb88031f6e3bec54f8ae7156a2bac528817f065a29b4370833713b62b8a0bfc01b00920e2c04f806310062ad47db8ae70dde294477d8a9f0fee2bac1d486ab0ee62a1c77b89b1020314bc45d409f8d561dcc33382ab054e16c438d86ed1409012600d838b0092160c2088b390ee63bec1448649070e1aac00e89d914362c4c57c8ae916562cc4307855d060a08946fe8499030a251c4a588e51156241c2af85870cf619f404f817f020214c442e418598c60b445c18b6e80930e2c334866700921ba415640498716012440e81848093006c00e8ae915f22cac1c58efb155a2b0c5898a1b133a1aac3b986670c9215744a78225083e344c12383ad163a012452f8701057e129c2458a7b182a0e8c71a8d7703ce228c5f38b73178622ec71c823913460114713826a80930e2c11287731a26126420f8efb155a006c5748af916262ce433486670c92012425a86f114f6233446583070b8e06ec56b84a507462f9c476890517de14e426c896d0b0e19fc73d8a4101c6067c13444b58dca1bc458e898b15ad122e5c18c7e875b1cdc371838309490e2e1c587a51006330a1c5c38b0dce1e921c5c7a50dc22c8c3d28abf16322bd400d803915521bbc52d838b14ee0cb47df438b857e0e8c0f3833713b6332c59383ef0fee374a196c35105a218f2135cc430de2) (q (ReplayFast.packedGroup 6 0x49440582d3079e073410c821f00d61d3c06c82550569087e09285011df20ae43db859484331ed409241cd824a037460d82d3079e38841ce81930f6e0bf412d8cb50a021ed477c41bb81ba306c09287f7101e0b4c1e7806900ca09e412d8e21073a06ec1a8814b0a96109c27587a081bb04943fb810305a60f3c1018d0701ba25ec13a87b705f5037606e81750ac9037606e8564824b0f3c3ec81cd024a003c101c627006d07361e787d70fb2140c10182d3002a07344df806b1cfa029464641cd80ca05d415a4125879e1f5c3ec850304060b4c683827912f601ac0928175039a0ad2081c2d3079e0d9c6a582fb05fa00e406980c9037609d403581030fae140c3ec41038fee040c66a41bf8dde06fa0ddc2d3079e1642081c80b0fee203416983cf06ce0bf406480d31a9600e417d821f02062bf45768b1716162cbc0dd81bf8dc20a5a0ddc83b0dfe2c8456d8539047d040e16983cf06ce0bf406982fb1a9600e4064821f04ea01ac0e68f93101a1fdc6ba81bf0dc20a5c10c82590d621bdc2a084cf0e261d540dd810307de1f8a0ddc68f0376054210fc2d3079e38841ce841702a106fe370880d06ce0f3c6a580390fee0b4c17d82fd1aea034c05b82eb037e17e460d86f7161d06fe578803915fe254c44b895511ca06fc2e98dad025e1bfc10f42eb879e0d9c4058d4b00720bac5828af7012e2c6a175c95511ca0d9c1e78d4b0072203416982fd0fee35d405b856905d62b7c6ed8aee8ad30b4c1e7836705fa034c6a580390bf2306c37b8b0306ce0f3c6a582d3079e0d9c17e80d30ad217e42fd8c1b0dee2b922b4c2d3079e0d9c17e80b7101a1ea43278add0dda350c565855f184e30ea148c29118750bae4ab890712a6225c4aa88e505a60f3c1b382fd016e0bec405880d0ba604bc1ce829705d619ec37f855f04bd0bae37f8d428013202c3fb880f101a0f3c55d8ac7158200241b38d4b00722ad455c85fb0c9e15c461d85828013203c3fb8ac7101a2aec1e78a2f0ad2002455c858b0bf2306c15c859506a20baa2cac2d3079e0bec17e89bd052e03642c8ce5f1c410ae616983cf06ca0ae44e982fd04b6034406c873d1cfa0544041819304b23882004c3cf101e203455d87f7158e28bc2b4862718360b4c2c880091a1916463138c1b101e388c06c8d0c8b170f3c407880d15761fdc563880b158228bc32785711b82160e3768ab28ae3193c1698901112e15c22b4c2d300722ad455c85fb0b46193c2b488e110d215c62e987ab025e2a0c1ce83510dde0a5c17d45698abe02dc2b2c7b705f90a466138ca884070b4c1e787d70fb20a444e7874902d6346c0fa82028aab1c7c6784447835a16b4340438b87be1f5a01ec03d071503d639e8e9e807b15cc223401380262d9407a4013802600f22a4c95d0c620a140d9453d833203dc64e8b928a5f2bb43078b348917122c2ad451d89fe0c0468d85770c7d13f62a684850afe00cc36744f1940e003c51144dd8ca6192c54c800f1515135e3e18b4d1989134e0328642899b1f7c66a44c99ace2cd225dcaf115f617fc57744b78a420cba25ac7ab156112be3d58a88891f0e741cb81931df90dde6f083771da9122e56c8477163d120e1688cd4888328d45788c0f156d0dce1d487c886e31ea457843279cfe25841cc424f8c62093a175c7ab15050aa65228327060a0b94450890f14c60dc41b981e7085630f417382eb15da0e8405b86e7165e2ca4241880f08822cd44e3871f15623314411846b055215f2241c1e71b361e3459a447b989e30e221ac5bd0a9e10d20bcc47b02f111f63908c0a88f72c844878aed1732079c3778a62888f1f6439f897681370afc4518bc30135108e0fd806a87cb079c38f8e52835318040d443ad8a8a2c2458a85fb15d50e2e3eb87d507a225da1c3c033125d025e377838b165a17fc35a8b2305a20d743258675070e005400c86b3012e3a346d080d70b7a0e8417f87c71f12250418b8cbb10d220642e887e70982270a04bc6b305a2173404b43878d6a0e2c59685ff16460b441ae864b137202dc06b80c915ce34c42c5855f11c2257c43489010ba213043d48b2f0ed622d41c3438b875a222c3fb838a878b121c2c043ad8dde2c8c168835d0b9a1ad42de86ab0f42316c4dc80c901a6155437b84650e261dac1c5c7a9165d0e1e376835d00961bb456a85930bfe192c678867d128e067c4728bf306f6314c573438181c603921bdc5890b8a16f456a8e6d15cd0d6e23b8bdd12be37641a3cf8d0ac10cbe0cc82ce86271e743cf8468859f19b400786708587140c31f42b1801e19b43f942ab8faa13f435042a98a9a153c484400999d20364033800916be1ee417e429f86a23ee214dc0d906ce16f464d812c85170f6440787d684f720343eb87d504bb18d45af425b85a60bf469980d9050601aa124c1d50f3a21f438a84f70e3505ee00e8aac82930edc15f8eff0865025621582e51e4501663d48aa080a72bb47c88b208037033c574400f801e0974029400f801e014c32f8df3012a2c8c02c817b0036003c0298df30072197c0a4809510021fb43aa86ef0dc224c455f824596ba296a0bdc053001e006c01c81659be62aa202cc00f00a6197c00d80391be6052459340538f4a00741228165155a003c3b88edf1662197c04387ed10122b0c0bd894d10661fd40428423100a) (ReplayFast.packedGroup 6 0x1f22f2cab115da29145318a7f067a2682008c5e5002118a60078d108bcb0f740a2444d801e31da170c85305bf0b7c17042a18a06113c226817104fe01aa0c5c6750c96062c41a429f8d5626ac14f4233854208ca2a1c69b0d42198c2a145a181aa18a42bd4435901e269c59142d78a9a18e44bd873f1cd6092c2f684da8317003c58240fd81ae0d9c2de804b0536314c2f2818b086a03f42d082d7091a3a2c7d482fe886b17941b385bd18a6062c21a80fc8fc7035c25c47dd9c5a2204458871280ef0cac03b47d38f1a0f442b9897b0fa91e363ec863b137d0dee18c812b02523dc406a81c0812f1f2c3e987dd165a025c1b68d031432103c3f786d70eea14fc79640978fa61bbc1bd871d0fc61f4c3ee8b2d0fae1b8458d800f160a2bdc182835d1b4218743c68669012e32e404c84190dae1fba1bdc7d30fba2cb437686ef0dc22c6c56a8a5d001e2c1457b87e5060a36846cf878d15ce0dec04b847711ce3a8453c47e58fa61bbc3f1cb230ab31aac3b580631be6320409086cb083615641678521171d1f763ee8df316451f763e987dd15822864207806316451f765888a19001e2c142ff87d315ee368457387dd0b8a1b8458d85dd012e23947788a788fbb1f4c6d08ae7001e2c142ff888b0dc229e43768971181a17723e9c00f160a2bdc40187f710022b045968b110bfe1f4c50c835d01320b6420c86e10da61b5c10e831916361fd452e8097065e29e42908971116a01d23e9c7d30dc22c6a3e9c00f160a1fdc59688031582200458885ff15561f4c4b88947114235dc3778a5c8fa72bdc53c86e11636025c50c407783ce01dc4b847cb8c362cba3e4c5ff076e25c460389b68f63035c75547a7835619fa3cbcded0d7d137654684dd15111e565638b1714c6369c56d45478a8e35640428be086cb003c66a42f986ca2d22162c7a90dfd0a760b9828105f20f8a101c00f0d2903ee007820300720b143ec85bd1bfe03ec14e47499bde25ec3a48d488f1f2cbc59a8adb1642167c648478d8dce2c4430e8a928f0f0f943bfc6e1151d135e23b84d68ef31b9c588476987f6332a1f2cb5707ca251a26bc71f09ad1d963708b0c8ec71b845904761953e28b454e8a4b00162a9a102c2051f9e25e2261c761145e130c51447618ec20cf419c8a4c8ec329a41a18a468e97382c2998a268e8b1dc43b980128bbf177c57641018d560a9c6fe81010289048635580630ed632040cd82cf024220a42928bd8888b1b9c2da84450f791d0e2e1888a8e5f09d456347079aee2fac70646ff887e29ba030cec700c200a410c46db914226ca05ac0b500f9018603086371e491b2e3f7819b0fd91b1e00982cf0ed22e32221c4430b9102e640180b88d8b1fc4360c41300251a3e32f87ee874f12b4732868e806f00dc51943a587e60fd41d283a68d3f3b644928f048d3b0f6440887dc85871f6416187d68d1f198c0094673972a0734019827a8ce329bc6bf8653001e29fa0e9c1d3081919b64838fd0830b061455946698faa36bc3eb466585aa0b5c03e43e18cca0f7c1f089cf0cd119963fd86648ccf034c333466992ee06ca333c34f05f9147628e87da8c7f003c3fd863e8ccb1f5c3ec874912ed0336066807c8c6f198c31b465f8a520b3a211c42305f5191e0b68645889e115415082ca8c8300642328c028c6f199400942e185c201f231ac5250332004a315c6c50afd132659a8b1716161324311ccf1189e3b62310c813102e2cbc60e8ac68c3f1d843b180128c3b20347c54615901a1f52300ce570f85037604280dc8be30b4c1ce45ed8f361c54291871889ef1c5438d84f709b517ae28f871a85ef1e6c63682f70af613fc2be45e9857e08c22f2c5bd06ce035c09445e3810a021c21245df8bf62c2a12ecb9504ba07322eecad519522c6a2edc7a914dd176616f840d98b610322e3c41d0836004a2d9c9250cf5168e3f687f1055e10742ccc7750025111e29c84468b2b241c6e045519d7e3a4a106c5510419164612a8f388b1717fc72b8cf08ab315640094283850607fa2b8ca450ad31ea451a45658f3e2f0214fc6ab0ed60a7c2d845538d56021c3b68bac8a8324943c340818aa6154403e407f951617ec546407d80fa020403f8012827f04fc2fa44eb878e101c22844418c0a2c2a21fca3514a62b2c56e800b15e5109e5828af714f228fc5888b2d0b2e192c0d685ff18a10bae4048cc284e709cc165422d9c5a17bc70082cf1c3e140411642b9958e003c55c429f8d061c6a13cc869128109d63d48ab684df18c43ec425b8a7217fc649421f8026198c49942198842004a0e6c7d90c6e26fa092cab91bd22952090c43f0fde14a43f8410386c22eca06ec087084d00de23b8a30801300dc06e81250fee203c406810305a60f3c00481cd024234aa0e6caef15e235d42d78add0bf6110448188e50abe02dc66a81bb86a20bf2004c3cf05a604943fb80dd00121ea43518c59015206ea004c125101a1fdc01b8d7501ba040c16983cf00121ea458b8b0b148a06b42cb81cd15da17ec3d6867d1532240c1a888e516fd073606881bb853e0bf201bc0dd002e005409287f7101e00dc2a5820316ea389473389351b89037608182d3079e03740dd82fb05fa3e640df839c83771edc09240dd81ba306c09283cf0376273c3a380d904b609bc3dc86cd0b0106ee0dd80dd1836)))) (q (q (ReplayFast.packedGroup 6 0x15be40084b59ba6218223dc61b001a1f7c1d88d870bb61c7c02e87a9128e39e452942c199ee2f3413b868284f71aac16c8c7d0056054438682550c5a34e4009849f196508465688a4f1566084453541f1869e3a2a005c00b14b5064631b87ec82f71e943738d3680bf0b4402f41658c6e1fca073c0e703220052073c0ab0322005a03bc64906b1003637688d102ca2a743738aab00ee2a7c552800d155e058c073400d801a2a043fb8aa901d7018c207812080b3203412e400d8dda2a743738aab001a2a9429c86e1154e01dc54f80591562003c551823f154100363738aab0dde292c0758a9b057e0cac03b8a9f0dda2a743708aa708ee0c140b2837715520034557880d039a0e8421988bd121e1af435c89f90e3a09ea006c6e7155601dc54f86ed153a1b845538477001a3a1a075c6ed153a01dc54f80eb0b1a2a82075c077153e1bb454e86e1154e11dc3738aab001a156c55480eb154a324416040eb8dce2aac3768077153e2aa44af8901153a003461d86490d8221f455840778dc21bbc03b40958d56198a03bc1f113f2292c03b847b129a242c04a88d90dce2aac0bd8a9b00ee28b40068aa5088e03aa04ac17b153607c4533800d012a2aba23dc88f00ee28b40bd8a9b0dce2aac60e80ea82f72314370817b0dde2a9c52581f114ce2abc38f800d00ea1f0a03bc1f1001a1bbc2de807706ba368437386ed0dc22a845558a9d096a010c2c78bb315622a94557887d08f6227a25aca67154e2aac5508a4b153612d43fb88f2896b0f945574077950201dc02184b480ef1bbc52581f114ce2a040068a9b0ade01dc557456f8dde354455887f70ab22aa203bc07701cd15b637785618dda03f2271c4e31d0d07c666781f10ac215bc23e4561838211261a88da305a20bf414086ef0dc2042c0ff41c186a21bb416886ef0b7a368406b87e31d1a012c09482810536314c079806b089207044068b7083e30d442b085bd1b42035c2c081f10af91586168810b02a22dbc554450586a20b4418b850b032e2882085c35105a2088c085447d85a214143d086ad00f907c616881510ada1b4c17e8da319761f440f88c5e88af0d44168857902a21b4c085c3170a1602ee0cb80f6801b2a84085800d153e16d4667845701762fb222bc6ef149611f45338457001a2a7c46c810a88fb003454f810b199e163c55786e714ce2a6c55583e501cd115e0068a9f0216333c2c78a9b0dce2aac377861d14961b8455783e5154d0c8e337807c8583009c557410b821605ee3738aaa82c3152c642845d1dd215e42de8ece82172344552800d153e17e40078aa30bfe2abc3fb87d50e3a2a8432586ed153a042c2de8a2d11c2164c29c81ad0cfe24146358c950dde292a085c00d153e2a940078aa30bfe2abc3fb86ed153a17e4550864b0ef61b8455386ef1496236c54d8121131e2fc410d40eb8dda2a72073c6e1154d00364ba89f3136a155c00686750bf61834308860f1e322a8c373800f05ba2aac5588a9b0dda2a742cf85390dc22a9c0bd891317ba241c49080eb01ce1d5c3778fde81d719547b040e78a7216fc41b878b0eb2212423e400d8dda2a9400680e711a62aba073c8f5154100363778a9d0dc22a8454d8aa5001a02ee40088f2801b2a9c23b8aa506461b9c5558a4b057e2a842c68743145a01041a1800d01c603ac540835105a2142c1038223046e26e47238886801b0c8c0738aa10b1a11dc5528743145a01041a180bb0dce2aac08580b702c200345fe8c1c801b27cc4da81db001a115c33285ab199d039e2fc86170c062abc5518b95040502ee07380bb02171584160810a86472a942ab8a670dce1b8437786ed15562a9c4fc8a4b0ec223dc54d83e5057e2abc406861d15022aa42ac81cd15620e8419148f78b86205c6c648f58c0a2a8c00788f38f522ac2477c6a700f90e1e3c683871729238654d88db89222aa246cc80d0889231640788c491a7009c55448d180b22ac2391c0d10f410af62cf84770e460af44718921174d05ee0bd801d11a22ab20bdc5f915462aa455785570ef62e74469871d0706124c2a3880d02f5234e54e8981154d234654e8aa708ee1af437789f88a8f3b74615806709a2151a465c665060123164d38aa8918739a40fa8150913f26a43e1487d8ca62a8243dc47711c521b63fd886b843e253c430c6370fe1214602e88511b65217e79482ce90bb1fdc3f746d38da6088c42ac1510f411da658a853916590c8e191876882930cdc0a448538cca3c3214fc76b053d05fe0bf8b3880b7051c02d45a18a96168216bc54f05ad0be616a82f88ccf0b4433348478a963002415c82b05bd17863b58c348a9f178404042dd96fa080a0a8c54d05b9034616d815080fb034403e4141828201f20a3c14700f90326064807c829b053403e40b3816601f2054c0a900f90b762a7807c814b029403e415185ba01f2057c0af00f9027604e807c802f005c0a84015802a054207bc01501ed20ee2fd8fb4829f021c04182cf029d20d640483a7929e0e9a414cb09162a192c57d4427812e109a410c097147d1b06401891b0fda1fc43b886c090230afc66d8ba69017200c5d0480797722fd45594427884e2b023f2ca571d4e2aea07ccb7b01f1087e4a78421043d1a866958d4700f918863108a4484671154119844e8d3705d4091452f8a5e2c5a331ce0f1c0e) (ReplayFast.packedGroup 6 0x1b9c597853916520d7457e859314c60a1c59a86e11642014c2fc85df007205e438e8383092603ba0bccb2115da3254491892102f20d6c53f40ef95da2b6c53187db0a8e0e8461b8a7e80a7058456386e71652298c0c68b1715b62bf42c9835d050e2cd43558b2f0a722bb45908053047e32dc58588e711d600e4635830701de00343ca8f05131635dc38e8755093229fc38a8bd91bfa3dfc1688297058226e427080c8850f2c5c56d8b2f0a722b1c576860f0dc22c84029871f11c60a1a0b0c6e7031a36840b0881916522cbc025829b158e16f41ae8adb08521e7c0a8854d0da60dec18b80f3007e2f64252862d171e178a214ca6314fe1d8c0f386ab066e063458b8c7d001a35dc451891116e631ac5e1871d0d7a3c142f4846b0eaa081c2bc8ef90e261b7431c8b6a82c336842de8afd15b6063453188151d122cbc5948b350d561b84590871f0992152c21485a1012a31f453f8d4702c2079c2fc8c8e83f7035c0fd444186ee145a206c6e70f1d101e0c686e11f490fa6370878e86d30ebc416418d831a1b9c59742e1890a0b82139cc7d05b2351c0a882550a4617b43a5418d8ec62ca43768adb14c6063459a880d007a009c339800d158e29fc0f38d7711462f0c60e8a45036f187466a418d8e3e1ad459481b704e61aac0c685e519aa0aa61a882d1021610320c6c77b0d6a1efc3768a630e3e06dc1398b290d56014c00688f7158e198c1b483a916ba29fc3cb875503b62f340c684b884e706dc00686ed0ef6298c38f87bf0d6a2ca4154846b1c5a09cc563866306d20ea45ae8a7f06a20b443cb875503b6070422482fb01b22dc41f482771a6a1c5a154cf950b6a06dc00686ed0ef62b6c531871f0f7e1ad45948273158e198c1b48c4916ba29fc1a882d117da251c4a48755111231ac35581c10c423254522845703b60d0c02086330c5e0bec69a863b16d609dc38b42738b6a06dc0068a631d7a39644b28a7f1d76276a0dbc6ed0ef62b6c38f8b2904e61aac57e840705521dbc0db42a996521efc35a8f9505520b4c3d886a11a8e019c03282550ea6148a154c5b50f7e1ad45948a7f0cc6205c72c89650f7a2a6415489470f8a1f0c1d085f90b0215e46cc859102a106de3768adb16521aac3b6801315fa06dc203caed0072110450641b78eaa09cc3bd8b2914c61c7c2da81b714fe0b4c75e86a1158e095415f8ce107421bd424741b78b6a1efc35a8b290dda198c40b8e5912ca101c0db87bd153213ec1548195128e0acc3e181510b5109ce37687bf0d6a09cc57680390d2509ce3bd8b290dda1efc35a87f309d62ca412a815104e61bb435587dd18ce1e843b68a7f071e0e240098663036e112a275c6ed16521ad43f98e2d071a1aac3b68719002622c4280875304fe15346338a7f0cc6205c0db84ea8fe71ad4129876f07191ec616986a1130e1df43d2c19300290bde16986b305ee01f4180477d85a61a8412a88b70b21148e38a87190a46136a3a5c03b0deb0e5c20b841500251a5622389288c9f2b2c57d8add19222bca074cacb146a03a455b45dd8f5a2a2a223c343008206b42d6853910ce2244483810f1b8e111c05b88628b2b0b7c354426f9aae25c2127cae70bf63df20c7cd41031d047e2da880d0f7a18c4127826f023e11121a3cbdd12be0d1c35e44958bf617720c7c9391652063c3fb8203092a3e8c04b8da116062bd42b78b0f15a61b8429c8b19047e2b9224ac6ef031e1d5442e8419192e1fdc20783ef0c9215bc2ca864f0d2a00343708dc316362c345798ad114ea086c3a585f9092a230234acc970fee1b2c7b280130a4a15bc5f685c90d2a11f45ec81508d2b1a8c4618c7e8c9f1bd458c4595831e1d543768c9710ba103c324856f0379063e10186e112621bbc376877d164e296c0c78a3d16462c0c56987a516462c6452d8ad312ca3cec5728a770c0a135a0c7cb2316321d540c78a77067a276c00680b90d29063e5918b0315a61ec45948595161e3af42da8ae50c0a063a2cac5ff0f86193c2ca894a8f632c0c2b787a59aae2c3c3e1894b120e3b6457a41a38b5a192c70481a28efb1df43c0c56f0d291df637089310dde1bb45918b2716322b4c52d8b03157e2c3c408855485370d9c2de829b0f6111f623e8f2e8ec3148438d403d901a00f23aec3a103751d5e3ae87148e931e7c2bc4747801e1f2a27ecd99064d07ee27e81fb133e15f417e84850cc913f617f84fd06051d0e3c0878b04ce0a3c41f42b98c96194c15c4005818e00146e846a99cc200e20ddc2d1037518ee3aa877d1b061b7227ec79d09fa19920f9c97b07be07ca315c6a911dd07ce31d897b139e07ec0f983010f3a19942bbc4850d9d07ce4bd81fb0c76273c2bb81f28a3b1d24169862b12f6189c3e681fb0a3a0c040f9c6cf03e623ba315c2d31186306c4e7874701b21fac31587a08cc72cd45638b210cc62cba1b4c369165d1a4e59a8b2100a62c2c3028e8686d32cd45638b2115320da4531416782ce039a331c3e514c519560b9839a8c2f1c7c62446118fde1fb420d86368c1b1fb47b286368557137c3658f650025047e6ff8581023e0aaa206c7a11372159405486931bad0b5616a840c8adf15bc400860d083e108431b8bfb002518366f989388c0728c45598a6b07460ce447445ab868636f22c6cebb14520cc45324453836e113c22983d50595)) (q (ReplayFast.packedGroup 6 0x241449181a7143e071c50581cd0fee36542248406839b0e1c3ec89ff0bf221ea0e3c80d0399069e04880931cb5045e4fd808d012612c424c85b1021f1eac203410d8dda27ec0ed80e313de1b9c50b86ab011a024c1d0810d0f3e0b4c33282f313e6043c72e84b108d611dc24c89af13fe1b74234857f0afa16d4381870f0f6a24bc5cb410f8742233446a8bbb1066043c4fb83d919ca287a087c091011e0fc4218410d8dda27ec0ed80e313de1b9c50b8091011a023c08782ff06c20d9c3db89f713c6045c46a884f106604341848430822f27ec3558091011a024c72e84b108ee12644ff86dd070e1d546708a1e821f27ec0ed80e30d560244046808f012602dc08b8e5d096211dc35b849913fe1b7407e875513c61e140d3810e822f02dc046808f119a23544af884f021e278c06b8ef313fd038e048808d011e024c1688bcd19ee0d4428583a107de065c17f80e30272126425888d5109e20cc086843113c627dc08b8cbb1741064623f857c8277207c72241398d561b7401f831a82631aac36b8223044a032400984d50e25041637080c1803a286a050c7a108c6129428f89ab0aa5017613387430416226446b8849098a04c432885d480a7001463b801d020a2eec1d780c1000a02843e3805d09da26740078b070c16112c59583bd16c62b0c02983f513b20fcc5a785070e3e2c7459286a50e3a28244b985e0820b00140508bbb01820174595871f163a38d43728a5e80a72eec06080050142003c02e8b2b0e3e2c7459286a515861c7402988771b6604e4120812f0e2a1c643b8877312e6004c5048339167615ac52040a1803a014c4048005164a0e9c05040c790121dac04e40c1800a00745928053100a1d7c30680a1800a157204ec7ef08220642039c01d160d014e007800517760ebc3e3801d1ae5001600286e1177601740bd809d0ade21dc38e805300e61c7c5868bf91601014e2b787ff05de1d7c3f783ef033636cc12087170a421b1a002c6e1000a2eec590805300ba1c7c37d8b2e813b0014223407396222fe4582402188a20b2c771808701060ac2002c6e1004200140508817018e163c2da8be705ca1ef41b587ab13e9008600280a1102e031c2da8c28800b031c0108be7075e04140028abb102a01cc58680c105ce027419e83251472368454640c183ce027637d8a5680e71bcc0824005820a1bcc5dd83af0f8e17e402e84ed0e3a33fc42681050ef6031c2258be7000a2c044c8872d04da0bb405b80c11dd100165dd805d075e1f1c2768cff109a0414063844b0e5601cc4c48845104a225442c800503ce0272002c55710ee2f9c1d782e705da001419e809d8df62952039cbbb00ba05ec1d787c70bf21c7408280c717ce152c03982ed016e03042bf40739776017438e83af0f8e17e41c180c70a961cac2768cff109a112c43b802303ce07844228825112a21bc14987ab038e381c04e813b00e60ffc1218db2838f1bec524410597760ebc0828f01162221343a38b04820b2eec1d787c70bf2017438e80c70eca21343708b0117c6152c1c180951e0d031e063810502af1b845714105818e2eec78086e715cd031e5dd84931e022f9c1d786e70dde208470e8a5c814300845dd8dc31e021b9c560402190ee2eec5aa83f70e3a36cc120802101421ad40bd86ab0ead0286010877b177625c443b83f70272055c5aa84ed04ca112c5f380a117461cb2050c021066e028437d802081431bcc52c4021977625c443b83f70272055c5aa84ed1b6609942258be7075e0d6c01080a1108a20f443c8895020a031c2478b57038e0b9c19b87a903d71bbc52941c7838e098c0f5448f95ce25b4410426392e2055c1fb861b0a66098c45c80730eb2224c09d85cf1219031e5dd8b5512e213b443b83f70272055c132844b075e2f9c6d9835b0042210442b884510f202843ef8557018e0ce45cd81c7091e35dc249c6e11b0d123e0f584578e3e1f2a1adc2e905da0cdc19c8023038e20844228b5706b5112e5dd801d1436112c51184f10ade2fe4505444b8f52280a224c6531405111e0078406885305341ce440d9666101e377805287d314c4326867a8477230c0f9823a86f7194441d435b90f207aa143cf550fa904fe040817702e604fc26c80b4845b3d042cd8318831b0064359852282f302043d040ef85be1e82029c6ed02f229fc0c680530dc21b9c07786e716521aac58b8adb165e14e45908afd066a2cd438f84c90a961e84633866509b20a1c1168ce919090a1e2fc862519261d544e540538dc206341ad8b35158e014c5228adb162e298c590837b0dce2cbc4c7871f1c360a1a1bdcb1715da14bc206435b958e05e453f8053148a063458b8adb14c61b9c0048b2f16521b84590898f1aea0d6c66a86ab05510d6e56d8a63162e2cbc5638b21131e192470d8627050e17bc38e8e2d0a8d05e602982e5080e2ca43708adb14c6014c5228afd031a2c840f381790dce2cd419e8041162e164c59785390e3e276c264800d0582224425984b108d6126435589af0b290b0638f81e712261aea143cadb162e298c56386950f2905e658b86e7066a2cbc5638c1d131e223470d844680a7014c66a41618a9a15ec2bc80d50dee33b2029c18d02c2014c37380ef95da2bf456d8b17165e14e4077852f07d103be37082dd164208fc5854053831a2c5c56d8161158e) (q (ReplayFast.packedGroup 6 0x1f14717800d07420fbc1698987072e351c350807d049a094c150435f857e2d745fa8cdd001a24ac1d082d31066351c71783ef07320e5c41180a5049a0ad2086c8030ade2564509810d017101d638f80751e0100f61ab8bcb080600f40d0435b8e3e38fa1a9c6ab01dd0d2616c80090d5609ec42a873f0446095471d43458dce203c1b083d901822e540b882c2867f1d543f643338dda2b32198c98702a10ca63518c7c861b2bbc167c7a9080d049655c83a314aa0c3409242a199e60ad2043c08701060b3a010c40f05420d4c0104309964a1ff4179cc8100c610247c082db8a42149414f41a99c0623fc0d442cb946e192c51c42b9901e3672158c057118d02ee16d80ba855f3f945e3429d85a6095442a429384321f9c3f4852a851716f41b3811082bb035c4bd87d102b90a26141830080d301a4269427f85a207c20aec36302b9046e20c811b1809099e03e857a83f71aac121411181ae07ec088815084cb11f4085815084c7089454642438eda1c6a0c5c18b15ed08de29c85b3177108965478a83152628ac52484dd131e2a12024c2cf0092004a094c5410cfd011e06b83630b76011c79e8ca7025101463cf80508433107c10c41cd853a1b3a0d2cba50fae18e4001414b834a073209fc13f003208940a5800f089a0fac6aa84068297052c007813f0a9617dc2338ff2844b04fc2a5869709b21ac47008ce3049a1e441428ec883af0ca4592413f829604fc6d8800f05be39fc20b8cd4827f075c16f854b033606643d1813f1c01075e2a582df010a0a240cd814b073e075c02d413f82960e6473f84d1056604fc035421f810205342fa405d96262be43d9864b001e2c1a017cd7914be3e0c54a4005805e001402e420f800a36020d1c02f000a068a105c02f07490716002802f038907b601780051d39078e00281e2839b00bc00285be838f00140178f5c826700bc0028132837f001463d402d805e00140164007805e001a0d3c005005e212202bc00500ad06460028b6282cb001441e414795760ae455b413b8e1a13d40c640bb863602ec18b41318ebe253c10f8164821b065432f41058a1633dc21080f682031c6c29084f681830f6432280c10715038e56f864b15c1030622a827f0c8900d6332879f01ae0642018ca511af62952017c0e3020227040868105094e27040188035001e15bc4e289c90182164c2c388f1060e00ba08bc9010cf504363d489de820b1b9c4ea41018dda26ea071c01d13b1030632c864b080e15bc4e440a795ba17ec57840938bc610941578100812319c4539408f84aa09340a3813d099e01aa046cb6b139501de03b8a9680f31eb454380778a262a3a038c0690d05001600289e7003a1bbc50d406f83e615fc246848516be232a036c14100d5016610780d080a301e40f68150809f0b646b8404d85a20f64456400580e201bc0368051009a013c002884a807b342c0734005845200f4002808d143601dc013880d00b227dc2618f8b13e227aa046c005007a0c8408286ab04520d141a48333067e27dc4f189ef13d60f64217835f05a20bec37b8bd7052e04c409c86d518ad01de002803d0642013c028806d00de01c40268105139a1aac11486e70dda27ec025807713d6002404689ef05a21e840478e3d108e152c2a78b9d0aea151c37b87cf0ccd023e5058093140e023c4fb834313c60a6c4ff823f1405023e1ec83350516203c21782c302ea34a2046c22906620cac4f189f706be1bdc14540778dda27ec5058005007a013c028806d00de01c40268105139a024c19b89f7066a0b7450189ff047e281a002c03d009e0144036806f00e2013408289cd0d56024450f808f1416007450d86e70dda285c4fd871f174e24844948bbb120e15545038ecd0f8627fc2fc854b0f4201dc4f58325000a27bc16c89f280ef023433280771b29023e50f80c1009e0144036806f00e2013408289cd007a0c8404880930dce1bb450b871f0f16248c49088cf1776029c3de808f102e27ac19b89f6814f27ec2c485b51e29023e3e283a10d563af44fb8343065631244f189ef1c5627cc5e686670d5206fc610403d809e0144036806f00e2013408289cd045202440478093003a286c37386ed142e27ec025803d0b12029c0718a1f0e3e023475e856f13ee101c3c58923124224ac4448bbb1066377c3e2843903b60e841fd8bcd13dd038e2c4810300b2282c2cf85ad13fe0a6c4f140a7807a08a400e8a1b0dda27ec3738a17009e0144036806f00e2013408289cd0d56029c4448923034e287c04681c70122024c722878b0eaa1c7438a861504ee25da046ca0b0b26280a01ec01d14361bb44fd86e7142e013c028806d00de01c40268105139a08a4048808f011a27ac0538887111a2f0c4448be71122241c45f89231cba11dc4ff81a7143e0cd44fb8d7713e61f4c01e87f70219023600e8a1b0dda27ec3738a17009e0144036806f00e2013408289cd0122023404980e3040e08dc4468bc31112224448388bf1246397423b89ff022e396c50f41178122023c19a838713ee1fdc406810d887239146ca87e1080d038e00e8a1b0dda27ec3738a170d56023404980e3111a222444889230962126409d40e3803a286c37689fb009e0144036806f00e2013408289cd0452024404682371bbe076c07189ef021a1bb44fd86e7142e045c4668307119e) (ReplayFast.packedGroup 6 0x55656c856f162a2bac2cf800f075a2cb401081551db22bea0aac90311ca1b842454147828e291c5ae8a68828f014c49081250fc9038e04387f4810b020c20e80e080bf05d404586490d8235d4203805f0c52055202fc6e70dc2022c32486c1080e35d401c815b0316192404586c11aea00e4006840706c218a433c871f028e0e841eb8d910f8a13444a08ba901c62f842f980851dca04bc02f8cd709b9038e324808b0d8235d43df80e30cca18a40c584070cf21c7c0a38d9109a21aac0bc87a106c200e47608d151f621c642b283dd0f562f5c26e40e380721b8407141558fbe35d42a586ab0f42120c0aa86e702b71efc377847a82ab1f7c6ba8649007235a42a5824d0d5603bc26c8243028a2da20a3c00f080e19e404583610f7e192401c817501c619943768d5b05f63c3c6a180b703b620bc23b8bb11bb1038e1348358812319942eb820d0312113a045c7bf028e022c17b8d750ffe1bbc16d818b01c6251c0aa84bb02b6363c1f2871f03ca02420adc15b05ee00840aa85ff131a1efc25d86570cb61514305860901c6251c45e81470dde0b6c0458d750ffe062c15f8091076e0cdc13783bd16aa10cc35281650e3a069c1fc83f309ba09cc006415b85ee05543df84bb01c6251c0a38d7502b6079610087c482b71bbc16d814705ee1efc0aa84bb0a8a0a2c1658343004217fc4c686570cb6182c30480e3117a022c6ba87ff03160afc39387c102ea059421986a5034e0fbc1fc83f309ba0034168829d055d0556071894701160bdc6ba87ff031600840aa8555058d055617b8d7501c6251c0a3897101222bc410087c681c71b8417b8d75028e1bbc16d808b0ffe062c15f86491b1e0f9438f809106661f0c4a4894d18d620cc5fa8c950eaa1fd41f780e315e219dc21b8439061a0cac26e40e385ee35d432486ef05b6022c3ff818b1b1e1c7c0a383330f8625246358bf50eaa1fd41f782bf129a20cc4a08ba903ca038c1dd815b086e0cac0aa84dd1d8a0dfc00641e58dde0b6c04582f71aea1ffc0c58d8f0e3e051c19987c3129231ac2718c9481c70bdc010865b0c96051c0458d750ffe062c6c7871f0dde0b6c19987c3129231ac64a82bf0a1a2fd44878cbd067e038c506853b11ba237c0d38191052a0ee40f28270867f0bdc010864b1aea192437782db01161ffc0c58d8f0e3e051c19987c3129231ac5fa87550fea0fbc64a82bf0a1a0f94048890f067e220c1ad84a70686012c14d82ca86671bbc16d82f7011635d43ff818b028e363c1f280910f7e19242a284bb06661d543fa83ef067e0d6c195834309ba0b2c76281c086bf12f42c0433f85ee35d4100814686670bdc3df84bb0dde0b6c0458d750ffe062c0a383e501220afc6708201861a08020c5c18b1621059e0b381ba861b0e841d481bb001a059e20c8c0502ce2f1a17fc3ef06f90bde007808b0f7e1b9c40c42db94ae047452942018f5a13720bacb0f15ea0476329864b080e003c010408b811605d420386e70316047438f86e10cf104760c584070ca6051c100800d0dde1bb45298acb057e0472100c4070ca635d410080390a961aac63e84ae84033b4c20341758116192400780210c963eb40a3808b02ea003400780210bfe192c324818b0dda2b2c29c833f04021c7c163c6e11b1d0806622837282eb003c010864b0c921fc43f6841d11660122045c1470c9205d404586f904021fc43f6841d0ece0122100c6491aea00e4587813f0a9635a4702861f0e6a0934645882b0e2e10a4508879881172c4432486ef0dc2295c58683e514e6022c2d18d7481170b4c37086ed0dde00e4354854b058e080404587bb0af905d657882cf028e00341d4800f0c921b9c37786e11622295c6c782bf067e3382092c8071772293a039c0b71b9500d6039802196061b9c58286ef14aa008455c82bf061a15bc57f803516121fdc3708b0102ea0e1c3e9878d14e200341d081e7066e04946658a3707e236845454175861a15bc01a8b090fee0b6c3ec82c302ea0bdc53881bb15161eb457742f7806a2c2418687f705b61f642b782c302d6008455c86e116021b9c58286ef14aa0afc3eb871d03ce0cdc17b83a3001a30142ac42db8dce2c143778a5500422ae415f830d006a2c243fb86e116020e8416d871d0e7a2d7c53881e7066e0bde72988bd124621fa16dc30d0ade00d458480338fee0b6c3344021861a00d458487f71606264c010803300060b6e5c385e080430c345818aef006a2c243fb899309221b9c2b787d705861cfc0b880210bb90a863eb8cc7058500d63738b05061a15bc3708b010f7e2bbc01a8adf075a2834199403596060c3401a88030dce2c143778a550dc22c046ce8a37021a29c419e89db001a1dac05c410d8d82200c1b0810d00c6104c16d885e839f148414f4035861a15bc57f86e7160a1b84580803515be058c19940358dde29543708b0115721b9c58283e514e20c3458187bf0ade0a8414d80d706ce16f40258035097a3a3417f89b90b020a5c0e78b9685431bbc52a86e116021b9c58283e514e20afc1868b030e3e15bc57f87af146e0d7c3aa82a1174e327c1b183a9001a0bdc577891516e620cc4a48e2f0f860fbc2fc87f50f5a14f45e38a8a86c71d443e242f785a6351c1d086bb03b60bec18082f701b201f43be87a510450a8615f871f124224ac5dd88330c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x299419d8a491b3a2a0c026818d8dce1e1c04b412d825a1b84547818d0f7a17145428a8700221b9c549804d151a14e4544823f06ca00820c6ca8700222a5c3fb8cd4825b1dfc5438011025a2a2c02686e715262a343768a850a7208fc54441818dda2a120bcca8314ca1104540412d86da2a0c3738a9306de292415f836714ca0c8400780390dc22a041bb8519151d04ae246823a824b1a3c25641238a362e02060c41d0836004c3b387311702148438b83850fad024e52a800f14c5024621981810875007e00f80230471020e27e857b0afa13fc321816b16ed00ee12a88230076063203bc6af0d5a0324135401180221aac09240118dc2004403b80c115e5004603b812301261bb479d8d930dce15bc20380110042181404184571d25020e4a388e50ab61ea4205401181261b9c09180770aae049440b86ef00723af479d8361002204ac11981b90d1202446ad8f1f02f100461ea8d9107ae258c2688c850f4200445f0808311f6114a095c30305f6079433241258f0201da049c6e10dce048c376812d06a2049457b8ab715e62b2c049871f08ee00847498605128e243c4728dd91f1a158a049c12d0dc21b9c09186ed00ee155c01c86ef001a024c0bd818f0489024e02583510ade024c15485c30255024e168809302f2088c67b412b836a03cc09541238dce1b8403b856f080e155c3df86ef024600e423d41238dc21bb43778123025a01dc01081d315aa092c568871f0422154440b85891741074e01086050dde048c37086ed0aae074c6b585a71452289c26b882083a7008430286ef02461b8437680770ade074c1518c911b11074e3028a75192229e2091c6ef00ee04b47c58813012e170c72c86e10245059e2b781d0829315bc3e5413788f6101a096c02700ed04960608076824701dc2b7840701631ea4043ca6f15e6294c1f28ab680f314242888c9280ef048c37086ef00ee155c2d780870162183c37386ed143201e437f412380ee09a42ab8123053a2fa2091c6e10dde01dc2ab85af010e02c430787bf0dce1bb411281231431041e0e9810680ef1b9c05880970dda021c30785570f7e1b840bf807702471eb4327408784d202c409b8123010e106420787e9001a1b8437680eb02f61b9c3778097031e0492043c6ef026e155c3768d4304d2096c3ff81230292017c1ae800f0162183c025808705b2026411683190446148470886e10d5a22d43da88a9128e252c47289070abe19f405b819f0259021e09b86ed024609a412d88030ffe017c1ae800f004202c4307827102ce012c2ab8d43010e251c4a0894b11ca21a4483855f0ba219f405b84c1033e04b414f8635088509c609b82690ffe025c401805f0162183c658866d1295096e1348137001e008405880630dc21bb4373818f02f6025c12d8ad282930d7432f86d70a7d048e09b805f06ba09a4091876b0eea086411682d105b21bb47c787f10b3a0a0c569412384d20a5410c812317f504961228270824709a414a840f1d8a04dc02f800f004202c430787ff0dde025c0b38947129225044a588e518d621a448385d10982048c35586a30dda063c0bd8124824704dc13487ff012e02c402f860f1876086420783ef06ba003c2ab86ed1a86012c5598a4f0abe19f433d8149016e067c2968a6b02460a4c16887a105aa128c05742958fea09a20b3c6e11edd04de134800f004202c43078557055a0a5478487c307421c74157832d179a059c3098cb10ed604da157c0b104d2155c15682950dce003c0108f090f7e109c2aa86e112750a562ab8269052a0ab6405829d8dda172214ac0b10c1e017c4a58907052a1b9c13942958162183c4a589070aae16bc02f867b0cfa14e414a81ad0b050a563768a30850709a400780210162183c3ff8f091f7a025a139c821187e2b02138cac1157a058c559426f8d5631f2134c6e70aae1bb46a180b10f96101c3df85570c1e1ea4370864e849729ac0618a3084871b9c54940b18dda02c211ec00f059d083605c880306ae027c0278bcb0a52256a058c201001e0084058877884030dc420340b18c0a155c3708b0d01623a1a0f2cdd700ca191a0e1c0eb043506de0b681c2809b0234026856f080e06dc2ed401181021aac32e86610bce00420e8c5db080d06de406856f0ce603ee6a08406818315bc167404d8dc2023437681b7101a11142b78407036e1bbc3d4843e807b03ec1e4803c804f15bc66a400b804e002c49c8ebd06c21ad40db880d0dce013437780c102161a34141869c8017009c005858f1271002e0138ae5004e06dc51e802715a61bbc013800b14ed06de2b781b6839f11e471b418b8a0a214a0c4c0dd09ed023604683b082eb0a94156415b82a22dba046c6ed0119055620c8986811b1b9c04640d58ffe2efa046c0d5011a1b8458f8b2d0ade003c3778829047903564018b270ed61fbc2078826811b2cb456c856f162a003c0468ac51006010c1d68aeb0b3e1b8458f848b11ce0c1c4c58b2709321b043b580630172073c7b6408d8ade2cb42158ad90ed2003c0aa86ef0dc216f4530804b163e0a6c53e82e3164e1aac3b587dd02b6325438e85e10e2a03543b586ab0ade003c27a8643011a34b436e81d102a1035635585790b0205442a680d503a2092c03586dd099612920adcb15066e1da449189291142241c4148afb0b2619ec2fc8b790b01) (ReplayFast.packedGroup 6 0x93409f8d6919c6004c2908cab043e0e5471e406780b6261c03380850f3a3f0416f40859a8e05341cf406780b6261c03380851a8e02941cf4085810a019c02d898702a21e7416982df0e3611742bc85bd1d9e366432a408580ce02dc02d8009004217e40ee808b00d6021414286f7072e0e6c04686430f3a0b4c6cc856f0e3625940558406810b261c616871518da37fc1e3879d0d6202941934067810a019c045c50309ea1c5a033c05b010a0774033408580b6261c0a8857b0afe16e4170838c80cf016c4c3815100d61aac0778c5701be22042bf857d0b6a190a02dc05b0722056c004806708123352033c05b072638142a583911a8e1acc3d280670a46064c004808309ee040406e82ef013e025202dc009010a381412a805b0bda246466a406994d229ac7828a4680b70024010808b010a16442b982550d660064034805b1f8a00fc48c877102020bbc04ac6e113a102160548d47071e1ac404a80090162021438d40b1815213542e3803e815700d42ed84c109121b9c3708abd15822adc38f86590c0102a60a88352813f1fdc3e9409580120084045c409021d01a61698d4700d20f0c6ad859101520c8a034c00900d21e6c0a88591079a1df4042c083083a3352034c2d31a8e00247028c6718ea0c8c05a819700d2020c042824d070a0ad2042c5f10e2e31c463640838e8a3bf2034c7110be231b427a84f30afd016e007803f880e002401dc7ab0041002616c80090076152c01f8d47012900fe101803b807e106400482d9007602c402d87f710ba04e44bd87d30a5202141e885270025016e00480b102a200ec01f8419041a15bc16c8069010605dc02d8cf7178e039c1cf82a516de0382041c41905b21bf4602816b01ce0c7c1528b6f04b1016e0bb83ec807700fc20c820d05b2022c02d808302aa208c15982550e8a05a424f8bc71f8a00ea041c00905b2056c02dc03f083215bc00482d90162215402d8151010602ac254845f08e9020e1cf8e7f01c23304071405b807e002416c885502a2022c20c820d0ade2f1c18c835d09fa020c2bf87b908be027c3f7805b0cbd02c601f856f083232cc11180bf013236e419787b7013d022e20c856f00121fdc42e81390fa61dd432f832f19660faa027ca5315963c1457b403f8dc2002401f808d047603ea01fc6e1007e00d4004817b01160d5c02786e70dda088c0a8826f031e2c3c0658cf081171b9c04587bf007e1bbc20380b1084d022e01f87bf080e002437386ed036a20646d086ef011615c43d48af1156e2bcc5298acb131e2bda01fc407092600fc37387ca82f7002438e827b02f500fe37784070e3e1ad4004858f0b6a0b64058826503e21f8c06b83a10796076c3cb86331b950026004808d0022362c01c8009011a15bc1d68011041a2ad401f801112e21f1c1868a6c807f0024046856f00222b7401c803f15ce2b841d6803501ab252c4838ed90dda2b2201fc41901a9002600487bf009a0b6401f80fb0fee10643f78139010a197a09cc7f7013d00fe01c85d8807b2bdc5788af315ba029c1488aca80131b8401c87bf009a002437386ef05b22dbc35586ed18b6012c01e828702720d741228417082a106400984070cd61db401f8243058605c434d4245850e1aac16c8317048a1b5c12141398dc20b645b7803d0dda002437786ff0272018c16742459a120b0a121cdff0ae62e1c389422d88c61b64057831e82731064167403d8dde1bb4025803918b61efc026803d00121b9c16c87f70f6e1ed4203866b007e0c6420b8e15058900fe35582d9015e118c23282c501e604e401f83150e2608b439e8df682831ac43848141073900f6407803c84771bbc1a442338bf62b92115c00d15590896315806e82cb19ec3d384e902c901be2bf806f091a1b3476e42178d6608aa108c34f05a22d7c333842283cb0b4c1a784190cce3014073831883ab1a9c2bb41d38fa61f34616824d12f503063af87f901821fba0ccc40919d506563fe8d0317f61b1202ac76b0d662dbc02a81d50bd60922042c1950109049620787fd0616066409241118b6e0d3c08841b984a61a943a6408f8f3605442a682170dba0f9c17a406d84a6093404780130996289403641b5880606d204ec809013a0bac7328598836b229c1fe80e716b1063631b881c83031fec30887f10eee18da0bcc7890f0609b42738190800f001c43a415d801e00d2096c15104cd01fe18883791b6d00860108a870022013454b8179025a01fc53286ed02071724081407f951200845438011009a13740968a2b151a05e454b82dd00fe1b9c5498e8112be240461d818080431bb40108027151900863738179150a06340ae86ef149204b42c68a6515261b8454789db001a28ac02086750b5a14e41608891120e371c258846b093213746e08a910bfe1aac010854b135e03ba0aec15d152d06360bc8a89152204346684179804e1b8437386ef025a1bb4131415d901e365a096c15d14ca0634541812d0086334a0aec12d0ac204b41458a8f01ae05e42de86fb05f22a4c0a88e330afa17e40ae846b1d0e2a5a0c6c6ef0dc22924547818d152e0f94121418d82f21fdc6694179836a04b46ce85bd1116299419d8a490f7a0c84541818d152e1b9c54982bf0dc22a3c0f38a910fa604840bc418d825a16f44458a65067629246ce818d150506d609685bd1116)) (q (ReplayFast.packedGroup 6 0x2400780350fee048437786e1031e2bd40588abe810f1bb401b86ef009a004404686e70062012c004800d010e003c01a87f7024217ec12786e1031e2bd430180ab157d021e018804d0012003420382750f521612042c037006201340048a6d0022023404287f7024229da042c03103a100de377803680ff0024006800f006a1fdc02ace19011900de3708009001a00dc20386e70062015404b87a900d329bc55b8a5315e63dec6d54055801200c4203804b001a0b3c5378a35156e294c3838af2806f1bb4004800d001e00d4373803100961b8401b8da1012e1fdc04685ff141e021c4a589071db202145598a6b07ca293a01bc6e10dce00c40268009006e1e6c3cf81510da602ec3db812100d2070c102897b03b209dc05640378dc2003c0268009006e1aac0a7876b16de015407582cd0fee1ed47168094806f012c02d86e70062013400480690fee070c2fc8af5023a00da02dc05b00fe28d2034c6e7031e0024006800f0062013404684271262051a02dc59300b500de55f86e7031e00c4025804d001200340348037013e29747bd8b1a813f002400683a30dce063c025804d092e00dc4108a5d035a35dc452867c80d3291c5358a2914f21a54034407f8b5a2b2a02dc5971461013e0d5814a806f00dc492805a806f2b4c29c8789037a2692018c0370f5e013c206804d0fee0024090803115e9013e01886ef14a62adc02586e715ee0134004800d0fbe0fdc266835105a2013c51a810b014a0c4401a8d75117223044498907121a063c355885515ba029c61f404f8dc2012c0188037156e1bbc266804f12421bb402680090136350c56e8acb06a22bcc23b8346809f1b9c52986ed1596002404d8af7057e013c5d38755031e1c7435586e10e2a307c14b80a9179a0b5407a8b5e806f00c4025804d0012003404680110dda2b2c56e8ab700be026c37383a9146a2bdc2d680e9121620cc6db81ea8063012c0268009001a027c11e8035006202341d680110dce2ad457380d5178900c6370809f0dce08f401a804b023a00c457385fb04e6240c47286ed092900c6376809f009a00c42d786e70012003411e80350096047437782210bf6016c48189011216239444b88330abe156c2e980b7016a00dc23b8a4f00fe2aca05ac04d10861d7424b40318dce027c11e80350096013400487af06ce1bb404b87a90f5a103401087f705a21bbc370812105aa26e40c780b7157e02c45288ac91e0a00c449040b195a602ae2fd85390d3e08fc52c40778f3a01da018c95f1a8600d401882330abe1a7c56440a98dde1e6c168836700121b844dc80d301921bdc23286411f620f7c5e640a5908e307c101409f8012026c3d680210216054461980090136042c0a886ef08f9026e0e0856c8097026c0258351009a1012025c04d15e20b3c0268abb0dde012c3738b1114ae0d0c3708009001a29cc1d182bf161a079c1f28ccb161e02341f787f700c5026e0268201014a012c0268abb0dde295c1a180ff15e21b9c3768b11159e010404d82071826221c5f383d30dc2295c004800d161a35dc1328a72813701343768acf0dce2c4457886ef14ae012c07f8abb001200343d680210dc22c3404f8a731aee079c04d40a5809a012c07f8ae1002202343fb829d0f79027e28581050315012e02580a50fee0134004809e814b0134100409f82422c3a025c04d14722aec004800d011a004457086ef14ae012c53983370dce1b84410808b93b62c32025c6ed01fa16f402680090536035c3f1804b037631941af404d80721b9c37786e10ade1cbc0a4808b00120034026856f080e0fdc1d487a914a60d6c579408b8ade1cbc2b784071f0e0024026856f080e1efc1958343004211ec0e08568810724c41d6801101e1016e33d867d0a720612013c7ad004100260138009007f2db401040398ade101c02680338022345a013c02700660234008805b0012226c01040338106016c01c8033007d020e04582870dde15cc37b800902d6020c1ce8705007e02e42ac408381061bdc045828702d615cc382839b007e1dc42e340838dee022c0418573013e002403387ef192e0e3c3b085c6813f1e740a0408380b600e400480190d66095404f85730dee208c2c8816b027a0a1c08987f70106062204fc05b0072095409d87d501171fdc01f405b80b61dac01f40278012009a042caf31db22b42033c03b080d016e033808b072a0b7c3ce805b130e0214129824d02a2002404f87131696133c26a806b002634b42da85bd01f23cdc335819d02e205b42bf409f80ce022c1ca838905be1e7402d8987010a094c0a880090152004c052845b013e047c42e81d30dee19ac2bf80ab02da03e40ce409f81160b7c052845b00ce094c0548013013e0e543ce805b130e02140a88009016a15fc2bc85b50b7a03e40db80b0816b022c16f80a508b6019c12980a900260e543ce805b130e02141268151001218cc281809500d616f40b880f90163067479b866a814b019c385808b05be1e74345831308fe029437387dc814b016c00480a4815716f40b040a980b6002401080a90a4a1fd408740a980ce1c2c04582df0f3a016c4c3808500121a2c189847f090202a43df87dd19aa1ffc3f740a9811a0134373885d0cd637da052c85d19a9027e00480b919a902562bc8d2f0a0613d4389408b80b6261c0ad408584a6) (q (ReplayFast.packedGroup 6 0x196355876b0e2a178416885210d32132c3168bb71dba1a84032863e81c3015404f84b71821018e38e86ab0ed61c542f0800305a2027401d84ab0c6e00340098ec50a3e18b45db86130dba09dc18782fa80771dac3fd84df0076018a06fc6051776225c2b340dd803a00fa06dc24700ce0cac04140778d4601da002c0050f15009e10b802680df230c03740d58832060200ac5cd0029005e2e680168103173462d40358b9a136a011c081006900160118004803f007c0f140d3804605e2067c7f90245032e16c811a80df07cc037400f801e0792060c3cf0a39009601281ec817f17ec65440b98ff60aaa05ac2d702a102c600e807480c31fe403040ad803a020a000c00103ad02ae00083b2805f0004017405d80020172054c0010611029e00082f28037000400d40a58002033a04fc001098d026e000896e812f000463b409580023752049c001122d023600084008117000471a408780022782042c00106e9020e0008a5e80ff0004589407580022672036c001158501a6000881a80cf000454a405f80022caa02dc00116610156000881c809b000456b404b8002172a024c00115f1010e0008ae8807f000453d403d80022902019c001163900ae00087008007000401f875f007a085c35580270056178426080030066003c3748e4b0dd616c41138c05074200745988d73006e09e43e3403d807e17842608003006600f400e8001001e2cc45568d73006e09e45e2403f807a10ac019803f0f26048201fc01d0002000c598800f006a1b7c38e8033007a2c4c678894110d2251c4508d73163a1ccc01f86eb074231b452f89b714f500fe000800f006a01742ae83410ba500f6000875f003a2b0c789855c80071d7c06087f90e6230245e7803f07b600f4001403f8ff2302401f873101821d7c007817707c609f413b812318ae1ac44328cfc807f1cc43fc80c10ebe0d543eb8b9516be00f63f784f5179100ce00080328077003c3558c81033618dc1e082a70b62051423084f6807300042ae40338066157201bc001001e00d402e8b311ae61742019c805026100c600e8008804f1c54036871280433b147958835096e2f6a008c0010fde06343fa400d8002018c0c68cea801700046ee4009964a00063d780310002002c0068009021a1032004c03b0016003435580010012026c168810b10a90036370803f0dde0004005800901360992005c6e70dde00c4000800b07b2203c16e86e100720132005c6e10016025c01c80270f5e02340088ae115c61c7c56e800d081a003c01a83ad0c450036019808c801700e401384a700620004005801102060232005c0390002009c25380310f5e345c20685c917d100060008039006200340008027094e1b8416e800b1aea00d437382cf0079003637786e7000202340088ae714da00240068a5100ea055a005c6e700021bbc0058021006e02340088a6d14a20c94370804a806f002c0108b6d0062065400586ef1006003c00086ab0ed6018c365810707ce0122005c0311006003c1ab840f0dc2018c623800b006e0232005c6e70002009c25387bf0105000637786e70dc200c400084350f5e002430d840d0ade2c440078035012e02342ff8212800300c40008321022a0004018800b14e62bc452b833d059e010c51c400b80020c8401380310a72002c15c8bb300aa163401b803105720cd42038a77067a15a201bc0670061002e3708027094e00c4004800d0f5e023423d805f081a003c01a80430bfe016c03440018dc2009c004800d0f5e002c2c485b500aa0004046847b00be10340078035006e14e42ff80699ade283a01bc08b14e500060188335031e002c02a85bd0b6a162401b800114ed00de01b803080cf103c0ca885d0dae0492000c009001a1ebc000803105ba00d440786e10aae009c0338af314760b3c02081a50e3a2ee449188a11b76363c0138bb91246233c29c8009001a06a411b85fd05621162033c03105ba00d44078335004e002400681e715ea28f416781a50e3a2ee4491806707561b6a033c0410a72248c4948889119e241c11c849b056e068a02ac5b50b12009c0188a4714ae0b6c29c80690dc20024006808d026e385c00785ff0069002e3708027094e00c4004806714b201542b7800b026d01563708a53148e009c018800914ae0b6c29c8055006a024c16e847a80ab009c2c98009001a01540188069866a296a033c03100ce0cd4744803e80cf01a43708027001200343d7808d13b61c7c537816708f629cc206800f006a1a442ff806680d31b84018800916320cd409b880b1279019e4808ed8809b0d14150404b801202340088142804f1bb40138aca806f0cd458740278dda009c16780311006103c0318ad280631bbc02686e1001200343738031006e2864010804b14d2293455e832513b6023455f87f70ab1012e3738031006e28640108fd5009629d45238067011a1fdc2ac8a7680971b9c004800d006e286401083a3009626c406d404b801200343738031006e286402588bb1182014c483808d0fee15643768af5043604742fc8c3915a5019e01b8021001200341f880310b3a0d6a026c067006f012c01b806915ba047437686e7009a097c6a180850012021c03f80eb15c9021e01b8d8b00d31bb43738087012e025437784070062002400687a90dc201a204ac6e7012e0044046804b009a) (ReplayFast.packedGroup 6 0x1343788e790105006e014801d0036007c016c8090059006e007801d0066016c012805f0e3e00fc036805916ae006c799402d814e0022014c00f003a00cc02d802500be1c7c021801f02ba18143e18947121e00fc74386bb038e275c04e809a803f003c00e8033007e010c012805f003e251c487805b0e3e00cc62186b901061bc400d401f801e016c38f8e9319aa003c02d871f1e021f1411583a1001209bc011882304aa012c69c4019877e1864062882c801f025c00e80a90062007c351800f012e00643b586e30dca01c200fc019007605fc04b8019003a010c01d807f00da003c06e801f00de022c05686f10052002200fc0970076007400c800f01ba007c012c097003a03ea00fc15d00fe010c019806d004a221c45d89010092017460a807f00be17ec1f4806d06f601d4024805d1db210b44fe867d009a14dc02786f10106079c11c801f046201140d3828d10720ed40c8402580be057403f85fb006601b403a895f17ce01a40e78dbf017e37942ad804d005a11c401283050de2020c15f81bf1072216c46480450092017411c8885111a23b4483837b07d203b424e8586804b00cc0168be717ba019c04380250d761c74004876b0d561c5412081c90412011a01dc097007600c2043c1e9076a061a014c00300be05742fd8033009a029405f8539057a239c4af88e5060e24044c584b30d0212640ac829f0e421304277400f801e00e4014809705ca00e4031801d0032010c024808702ba01fc2fd800f0dca020c036805f057e1b8c047804c801f007401c8087001e0022047c8311db1021e00e809700121fec12e40298e8200a201ac6a50ed61784372871502ea16c43718e4a801f003c04b8121012e053c00782d102ba00643b586ab183e00d404087cf0e7e1bdc12b871b08ca02bc0668bf7051100a604b87f9005204240518218801f0b4404b8019079e106400780e080e31cdc38a871303fa378c5cf40698c0e3a52020c0410531016604580478de2020a00cc0590dc6016400c804700621cdc03b4019803200c402c815f00e201a203bc6a50ed61c542f08e4b0dca16c40fe817503aa034436940718dbe0162035c13509f10166023809701ba0074036806b04560e8c00c80770642000419b8083011a012402e86f1012600243b586ab029e01c42d888af0932016445585870f3e0e0203bc097003a03ec00c801d008e025c06e806d00d608ac03b88bb1202221c1d1803300be00e4043889d175200243b586ab029e023c03880830a6617a41f7820719d616c41f3832f00b21e7c18f40718d561dac10e80710b621bc44d68e4b0e35023e11581db03ce020c0468070810f01b411583a300be022402e807f1b9a00cc03a8d7705ce020c04681db03d2021c004876b0d5601c40a785b1115e0164378890f08c6024c25281650a0e069a044c3f31ca9021e02f853900fb1bc40264077808e025c06e801d00da01ac11583a3006600645f388771aee0b9c04181db0072023400480718ed61aac0a785b100b21e7c0a8808f03b233ac12082fe80d7025c035815100621dac0aa803880d70074035406f81ba0c840008337011a0262035c06f00710186390893e80b3381c02c87a08033011c3188039012e01844ae80d50a9206cc05c87fb10da32e4035874f02e605bc03e822f02a200643cf879b1972150c2db80711ac6088c03b407d8afe1214361872280df09bc004404b8c5a07ea023c01d00ca00241c38047079e1f3c04b886d0069011e0048065008e21b4055404780ca0024168806d008e01f402580b500660b44044805f04fe00f403f81ad00ea1f6c7a5871d0e7e036418082fd03b60d3473a805d010631bc0ff82bf01961acc337822b00de0c4445e88bf121e31ac35f8bf508d61d54043858080fb0194004838700fa01a205ac0b516dd01f639887db016a307a037c3ef17061fd43aa8c79041604a2032c0e700cd012e0f988c307c201bc11280c101b2273c76e87db091a0732023c01d007201b402380e3007a0d0c041843d03f23cc431580d91aca2d7a023c06d0072012c0238083068600f43f180d704fe16ec1408b5f12f60f12023c3210072012c16881f712f601440328047017601f2032c2fd0afe121c5af404b80720b4419080ab01b6020c02887a100ca02ac01c80db01060234190803901760b4402887a103ee25ec18d8317032e2884368812d0172012a028c15100a202ee10a80ba81b70224114802a815702ac024407d80fa351c00440ab8f521032017c0db168601b2000c0e5005e1bc466a80f1003a0004055803281df016c01f822b075e0574004884d01dd02ae372802e8003007466a80ab0002016c02f871f01f2057207ec24110a103960728cd481f7000c00440f9818e03d602d804d00be01fc02e80930a7217fc348811681e302ac00e80a881df031c03f40e99db20122073c7ad009103960018000810b1b8c0264071839607bc042807081c704ac10840e1879e38845c88f9905fa0c041a68296819f007402f40a38dd61fe4067838b059101de08c81d880e302ec057831a80cb1abc35682d1069e3844072807680c700c438e80dd05a21aac3b5871500c6107c6fe8251045a2dba031c71d0bc21dac355800300c600d47958419004e2e4407040358d561dac38a85e100060b440ae80eb01c21e8423280650432028c01a80711705)))) (q (q (ReplayFast.packedGroup 5 0x2016c2d30001009e1e18000804307d4000401f869e000200dc1b1030605f42e9401980020d340288c7e80130fd4754400798fe0002002c2e50003001c00e806d000a0004037809680030074003803f000a022c041800100da0ce401e808d004a0164026832100be00ec04d80750456025c0ae85a50dca006c019871f16ae003c4a389410b6e243c4508ba9009e1aec35c872903c211ac2378133012a0fbc66c831d0e9212fc00f84b4800b00e400e8027081a00140108005003a009c206815d004a017c01d8007013601b401f80750456014c45d8921011200240218f090c0a00644a3894106d20bc44508ba9018601ac3728083057e36ec21d805b0cea06c44388873034e034c0c885110a2a1c943004009803a08ac00480050dc6007401d8007013601b4012805f007e014c45d80891242009c20680770dca1c7404182bf1d4e3254048850f0389001600e803b000e026c01f803300da009402f8b57128e228417480b7121e1c7c002801b004e103435c846b0096106401680308097001c00e806d004a017c01f803b00662d5c4a3890f0e3e1ae42358027081a001404d88a105d202dc1f2808d0106006c11580310d561dac2d8802d0de2392c1f780fd0e3500b64358ceb0d0e1a142c040278fbe025a010c2d9083200c43b58007004a00460dc8010800f001c04e8096800f001c000801d007e009400286a3012e00b402e807f007605742ff805f009a024c00785390e3a002470b85e10ed608ac0138020805b1b8c0024007803a025c016801d00120014351809702ba007401d807f0bfe009402f876b00aa010c00381990c92037c4808c3b0109001e00e803b004a00fc02a80430032025c002815d00fe17fc02f8075085608ac0258053075e0bc41b489471202266405e88e5010a17fc29c859f187611cc340855b0ca2083c0d7846d03be001a02ac0970ed6001402d80550071016e00e807f004a017c00286e3009a025c0ae803b0bfe00fc1158053120203a202ac40306620ca2027c26103d218cc17680730d7d001600e807f0076025c0ae803f0066001403687c9010600240ae803b0006017c38f86f1001d001600e807f012e00cc004842b0076057401f800300be1c7c2aa89471292243c6358c430106013c03e871f0aaa251c48786bb128221a44a48c6b0bfe3a1c5dc8ba7051e0012027c5ff17fe01e42c540058a7201842378004801f003c07a404b801e03ba01bc00f006d00460078010801b003c0064047801e2742022c00f013d002e007800a8077003c02d4029801e015200fc6850fe9006e007801d003601fc021803300b6009402f871f0c1e1f0c4a3803f02c6) (ReplayFast.packedGroup 4 0x5d4113871500ba011c00a401f804a025c00980c7001200b43b586ab00e1004e012801d0022002c019871f012e05740048069008618143e1894110d21dac01c801d004a01fc0ae8f2b009200a411a812f00c1002601280190056002c00e80110456025c3ef80330e3e00640418037018e01b430b83a916ba25244a68c6b1066325403d852d0a1e019c009803d0686002404481c48027004400e80250ed612ac01d80190106031c03682bf0b82007c31e800d0c6e004c1f784a10a56135421b85b117b2067c18a805f024d00de008801d0016025c0ae803300fe15544a0886900720074012876b008a03ac0a780370fd200a4260804f0c6a0a7a00cc6e50016004400e8033012e057400c80430c0a014200cc01d0d56006403240518de201345068048807f007400885ab00d9004601280ce80071dac001802d002100860168c3102a200840318739007e1cea011c0510046088c02d403f807e0152038cfe7001901a60ae802d0d56018c3b58001008e261c034841d0029018e01686ab0ed6085c0004005800a018a000c6a1000101be088800080d7139400040698efa0002030c9590001017e064800080bb17c4000405b997e000202cc6c9000101563f5800080a70ff4000405198660002027c8a70001012e1a58000807f0364000403b85a2)) (q (ReplayFast.packedGroup 3 0x100c0d08bcb104602cc00b80f30951000601c80250026005400480970dc61dac0ae86ab0076001c0008081014216c46fe800d061e0162000c025003a002c04b800502ba0024371800f0ed612ac01d822b002a01b41d4801901061aac0378001007a03dc65983ef1bd600fa009c009012e1b8c3b586ab0bc21c540098e4b0076344c36986831bc601aa00ac01d004a001400480970dc60574063800e800b002404b871d000a00d2009c009006a025a004c0250032025c004801f0b8e004c2d884a10055004e0058011003a009401980970026031c03680190106007c1f78009083200bc1ad83a1083a106c3b5815d0d56) (q (ReplayFast.packedGroup 2 0x2c00e80110162006404180090002025c3ef815d0042010c3028005006a1c7439d87c302a6251c4a48941129a22246358869106600540368003005e0afc1f785c708720aec28386e3009a32545d38bf50a6a015c0c8891f10e61d6c020801a800b025c00080090832000c00080270012008c194804b00a6) (ReplayFast.packedGroup 0 0x62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h53 h58 h59 h64 h107 h115 h116 h122 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3296,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,Z3994,Z895,Z895⟩,Z1560,Z2333⟩,⟨⟨(R u71 Z310 71),Z3503,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1100 70),Z4063,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1724,(R Z2461 u64 64)⟩,⟨⟨Z528,Z3759,Z528,Z528⟩,⟨(R Z1320 u122 122),Z4133,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1950 70),(R u116 Z2699 116)⟩,⟨⟨(R u7 Z694 7),Z3917,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1453 u25 25) u61 61),(R Z2169 u122 122),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3319,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u115 Z937 115),Z4012,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1579,Z2358⟩,⟨⟨(R u1 Z373 1),Z3566,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1144 71),(R Z4080 u107 107),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u115 Z1778 115),Z2487⟩,⟨⟨Z566,Z3827,Z566,Z566⟩,⟨Z1375,Z4152,Z1375,Z1375⟩,(R u71 Z1999 71),Z2765⟩,⟨⟨Z745,Z3935,Z745,Z745⟩,Z1481,Z2235,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z161,Z3375,Z161,Z161⟩,⟨Z1004,Z4029,Z1004,Z1004⟩,Z1620,Z2378⟩,⟨⟨Z434,Z3618,Z434,Z434⟩,⟨Z1184,Z4098,Z1184,Z1184⟩,Z1852,(R u116 Z2570 116)⟩,⟨⟨Z612,Z3873,Z612,Z612⟩,Z1391,Z2059,Z2790⟩,⟨⟨Z789,(R Z3959 u107 107),Z789,Z789⟩,Z1506,Z2267,Z3178⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3433,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1057,Z4046,Z1057,Z1057⟩,(R u65 Z1679 65),Z2412⟩,⟨⟨Z473,Z3707,Z473,Z473⟩,⟨(R u121 Z1261 121),Z4115,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1909 6),(R u116 (R u115 Z2675 115) 116)⟩,⟨⟨(R u6 Z651 6),Z3900,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1414,(R (R Z2141 u41 41) u58 58),Z2835⟩,⟨⟨Z854,Z3978,Z854,Z854⟩,Z1526,Z2307,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3300,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,Z3998,Z900,Z900⟩,Z1564,Z2337⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3510,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1110,(R Z4067 u107 107),Z1110,Z1110⟩,Z1731,Z2468⟩,⟨⟨Z550,Z3763,Z550,Z550⟩,⟨Z1339,Z4138,Z1339,Z1339⟩,(R u7 Z1962 7),Z2733⟩,⟨⟨(R u71 Z714 71),Z3921,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1459,Z2223,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3328,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z4016,Z951,Z951⟩,Z1586,Z2362⟩,⟨⟨(R u65 Z403 65),Z3572,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1152 71),(R Z4085 u53 53),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1812,(R u121 Z2523 121)⟩,⟨⟨Z577,Z3831,Z577,Z577⟩,⟨Z1379,(R Z4161 u53 53),Z1379,Z1379⟩,(R u71 Z2004 71),Z2770⟩,⟨⟨Z752,Z3940,Z752,Z752⟩,Z1485,Z2239,(R u59 (R u57 Z3011 57) 59)⟩⟩,⟨⟨⟨Z188,Z3382,Z188,Z188⟩,⟨Z1035,Z4033,Z1035,Z1035⟩,Z1629,Z2382⟩,⟨⟨Z450,Z3644,Z450,Z450⟩,⟨Z1210,Z4102,Z1210,Z1210⟩,Z1880,(R u116 Z2580 116)⟩,⟨⟨Z619,Z3877,Z619,Z619⟩,Z1395,Z2063,Z2797⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3963,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1511,(R Z2271 u107 107),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3439,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1073 6),Z4050,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1687,Z2424⟩,⟨⟨Z481,Z3713,Z481,Z481⟩,⟨(R (R Z1292 u25 25) u58 58),Z4120,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u6 Z1923 6),(R u116 (R u115 Z2679 115) 116)⟩,⟨⟨(R u70 Z667 70),Z3905,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1418,Z2147,Z2841⟩,⟨⟨Z863,Z3982,Z863,Z863⟩,Z1531,Z2315,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3306,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z924 u51 51),Z4002,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1569,Z2342⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3519,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1122 7),(R Z4072 u53 53),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1742,Z2478⟩,⟨⟨Z554,Z3780,Z554,Z554⟩,⟨Z1356,Z4143,Z1356,Z1356⟩,(R u7 Z1974 7),Z2745⟩,⟨⟨(R u71 Z723 71),Z3925,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1466,Z2227,(R u116 Z2892 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3337,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z973 u52 52),Z4020,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1608,Z2367⟩,⟨⟨(R u65 Z411 65),Z3596,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1158,Z4089,Z1158,Z1158⟩,(R Z1824 u52 52),(R u121 Z2531 121)⟩,⟨⟨Z584,Z3859,Z584,Z584⟩,⟨Z1383,Z4165,Z1383,Z1383⟩,Z2019,Z2781⟩,⟨⟨Z761,Z3948,Z761,Z761⟩,Z1490,Z2243,(R u59 Z3062 59)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3388,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1043,Z4037,Z1043,Z1043⟩,Z1637,Z2386⟩,⟨⟨Z457,Z3656,Z457,Z457⟩,⟨(R u121 Z1246 121),Z4106,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1886,(R u116 (R u115 Z2621 115) 116)⟩,⟨⟨(R Z628 u69 69),Z3881,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1405,(R u121 Z2107 121),Z2803⟩,⟨⟨(R u65 Z830 65),(R Z3969 u53 53),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R (R Z2297 u41 41) u61 61),Z3200⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3469,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1079,Z4054,Z1079,Z1079⟩,Z1701,(R Z2433 u107 107)⟩,⟨⟨Z503,Z3721,Z503,Z503⟩,⟨Z1296,(R Z4124 u107 107),Z1296,Z1296⟩,(R u70 Z1935 70),(R u116 (R u115 Z2683 115) 116)⟩,⟨⟨(R u70 Z674 70),Z3909,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1422,Z2154,Z2846⟩,⟨⟨Z876,Z3986,Z876,Z876⟩,Z1535,(R Z2325 u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3314,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z4008,Z929,Z929⟩,Z1573,Z2348⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3545,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1129 7),Z4076,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1746,Z2483⟩,⟨⟨Z558,Z3817,Z558,Z558⟩,⟨(R Z1371 u123 123),(R Z4148 u53 53),(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z1991 71),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3931,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1477 u125 125),Z2231,Z2909⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3352,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z977 u52 52),Z4024,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1612 u64 64),Z2372⟩,⟨⟨Z424,Z3614,Z424,Z424⟩,⟨Z1172,Z4093,Z1172,Z1172⟩,(R u116 Z1837 116),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3863,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1387,Z2028,Z2785⟩,⟨⟨Z781,Z3954,Z781,Z781⟩,Z1496,Z2263,Z3097⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3417,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1053 u69 69),Z4041,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1644 1),Z2394⟩,⟨⟨Z466,Z3666,Z466,Z466⟩,⟨(R u121 Z1255 121),Z4111,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1895,(R u116 (R u115 Z2630 115) 116)⟩,⟨⟨(R u6 Z644 6),Z3895,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1409,Z2128,Z2815⟩,⟨⟨Z840,Z3973,Z840,Z840⟩,Z1520,(R (R Z2302 u41 41) u61 61),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3495,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1093 70),Z4059,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,Z2450⟩,⟨⟨(R Z524 u107 107),Z3739,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1312,(R Z4129 u107 107),Z1312,Z1312⟩,(R u70 Z1944 70),(R u116 Z2690 116)⟩,⟨⟨Z682,Z3913,Z682,Z682⟩,Z1431,(R Z2164 u122 122),Z2856⟩,⟨⟨Z886,Z3990,Z886,Z886⟩,Z1539,Z2329,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3297,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z896,(R Z3995 u107 107),Z896,Z896⟩,Z1561,Z2334⟩,⟨⟨(R u71 Z311 71),Z3505,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1102 70),Z4064,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,Z2462⟩,⟨⟨Z533,Z3760,Z533,Z533⟩,⟨(R Z1321 u122 122),(R Z4135 u53 53),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1951 70),Z2729⟩,⟨⟨(R u7 Z695 7),Z3918,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1455,Z2179,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3320,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u115 Z939 115),Z4013,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1581,Z2359⟩,⟨⟨(R u65 Z396 65),Z3568,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1146 71),Z4081,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u115 Z1784 115),(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨Z574,Z3828,Z574,Z574⟩,⟨Z1376,(R Z4158 u53 53),Z1376,Z1376⟩,(R u71 Z2000 71),Z2766⟩,⟨⟨Z746,Z3936,Z746,Z746⟩,Z1482,Z2236,(R u59 (R u57 Z3000 57) 59)⟩⟩,⟨⟨⟨Z162,Z3376,Z162,Z162⟩,⟨(R (R Z1027 u5 5) u53 53),Z4030,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1622,Z2379⟩,⟨⟨Z437,Z3619,Z437,Z437⟩,⟨Z1186,Z4099,Z1186,Z1186⟩,Z1854,Z2573⟩,⟨⟨Z613,Z3874,Z613,Z613⟩,Z1392,Z2060,Z2793⟩,⟨⟨Z791,(R Z3960 u107 107),Z791,Z791⟩,Z1508,Z2268,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3434,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1063 6),Z4047,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1681 65),Z2416⟩,⟨⟨Z474,Z3708,Z474,Z474⟩,⟨Z1263,Z4116,Z1263,Z1263⟩,(R u6 Z1918 6),(R u116 (R u115 Z2676 115) 116)⟩,⟨⟨(R u6 Z653 6),Z3902,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,(R (R Z2142 u41 41) u58 58),Z2836⟩,⟨⟨Z856,Z3979,Z856,Z856⟩,Z1528,Z2309,(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3301,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,Z3999,Z919,Z919⟩,Z1565,Z2339⟩,⟨⟨Z315,Z3512,Z315,Z315⟩,⟨(R u7 Z1113 7),Z4068,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1733,Z2473⟩,⟨⟨Z551,Z3764,Z551,Z551⟩,⟨(R u59 Z1342 59),Z4139,(R u59 Z1342 59),(R u59 Z1342 59)⟩,(R u7 Z1965 7),Z2736⟩,⟨⟨(R u71 Z717 71),Z3922,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1460,Z2224,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3331,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z952,Z4017,Z952,Z952⟩,Z1587,Z2363⟩,⟨⟨(R u65 Z405 65),Z3589,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),Z4086,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1820 u52 52),(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨Z578,Z3832,Z578,Z578⟩,⟨Z1380,Z4162,Z1380,Z1380⟩,Z2005,Z2771⟩,⟨⟨Z755,Z3942,Z755,Z755⟩,Z1486,Z2240,(R u59 (R u57 Z3012 57) 59)⟩⟩,⟨⟨⟨Z190,Z3384,Z190,Z190⟩,⟨Z1037,Z4034,Z1037,Z1037⟩,Z1634,Z2383⟩,⟨⟨Z451,Z3652,Z451,Z451⟩,⟨Z1212,(R Z4103 u107 107),Z1212,Z1212⟩,Z1881,(R u116 Z2583 116)⟩,⟨⟨Z622,Z3878,Z622,Z622⟩,Z1402,(R u121 Z2096 121),Z2800⟩,⟨⟨(R u65 Z821 65),Z3964,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,(R Z2274 u107 107),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3441,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1074 6),Z4051,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,(R Z2429 u107 107)⟩,⟨⟨Z484,Z3715,Z484,Z484⟩,⟨(R (R Z1293 u25 25) u58 58),Z4121,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u6 Z1924 6),(R u116 (R u115 Z2680 115) 116)⟩,⟨⟨(R u70 Z668 70),Z3906,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1419,Z2148,(R u115 Z2843 115)⟩,⟨⟨Z868,Z3983,Z868,Z868⟩,Z1532,Z2317,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3307,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,(R Z4005 u53 53),Z925,Z925⟩,Z1570,Z2343⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3522,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1124 7),Z4073,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1743,Z2480⟩,⟨⟨Z555,Z3782,Z555,Z555⟩,⟨Z1362,Z4144,Z1362,Z1362⟩,(R u7 Z1976 7),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3926,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,Z2228,(R u116 Z2896 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3339,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z974 u52 52),Z4021,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1609 u64 64),Z2368⟩,⟨⟨(R u65 Z412 65),Z3602,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1163,Z4090,Z1163,Z1163⟩,(R Z1825 u52 52),(R u121 Z2532 121)⟩,⟨⟨Z590,Z3860,Z590,Z590⟩,⟨Z1384,Z4166,Z1384,Z1384⟩,Z2022,Z2782⟩,⟨⟨Z771,Z3950,Z771,Z771⟩,Z1491,Z2260,(R (R (R Z3078 u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3390,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1045,(R Z4038 u107 107),Z1045,Z1045⟩,Z1638,Z2388⟩,⟨⟨Z459,Z3658,Z459,Z459⟩,⟨(R u121 Z1249 121),(R Z4108 u53 53),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1889,(R u116 (R u115 Z2624 115) 116)⟩,⟨⟨Z633,Z3882,Z633,Z633⟩,Z1406,(R u121 Z2109 121),Z2805⟩,⟨⟨(R u65 Z832 65),(R Z3970 u53 53),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,(R (R Z2299 u41 41) u61 61),Z3204⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3470,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1086 70),Z4055,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1704,(R Z2434 u107 107)⟩,⟨⟨Z506,Z3733,Z506,Z506⟩,⟨Z1301,(R Z4125 u107 107),Z1301,Z1301⟩,(R u70 Z1938 70),(R u116 Z2684 116)⟩,⟨⟨(R u70 Z676 70),Z3910,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1425,Z2156,Z2847⟩,⟨⟨Z878,Z3987,Z878,Z878⟩,Z1536,(R Z2326 u125 125),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3315,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u115 Z931 115),Z4009,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1575,Z2351⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3546,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1130 7),Z4077,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1751,Z2484⟩,⟨⟨Z560,Z3820,Z560,Z560⟩,⟨(R Z1372 u123 123),Z4149,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z1993 71),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3932,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),Z2232,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3353,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 Z981 116),Z4025,(R u116 Z981 116),(R u116 Z981 116)⟩,(R Z1613 u64 64),Z2374⟩,⟨⟨Z425,Z3615,Z425,Z425⟩,⟨Z1174,Z4094,Z1174,Z1174⟩,(R u116 Z1839 116),(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R Z602 u5 5),Z3864,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1388,Z2033,Z2786⟩,⟨⟨Z784,Z3955,Z784,Z784⟩,Z1497,Z2264,(R u116 Z3098 116)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3424,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1054 u69 69),(R Z4043 u53 53),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),Z2395⟩,⟨⟨Z468,Z3674,Z468,Z468⟩,⟨(R u121 Z1257 121),Z4112,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1900 u69 69),(R u115 Z2636 115)⟩,⟨⟨(R u6 Z647 6),Z3896,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1410,(R (R Z2138 u41 41) u58 58),(R (R Z2832 u51 51) u53 53)⟩,⟨⟨Z845,Z3974,Z845,Z845⟩,Z1522,Z2303,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3498,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1095 70),Z4060,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1718,(R Z2456 u64 64)⟩,⟨⟨(R Z525 u107 107),Z3746,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R Z1317 u122 122),(R Z4130 u107 107),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1946 70),(R u116 Z2691 116)⟩,⟨⟨Z686,Z3914,Z686,Z686⟩,(R Z1449 u25 25),(R Z2166 u122 122),Z2859⟩,⟨⟨Z889,Z3991,Z889,Z889⟩,Z1541,Z2330,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3298,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R Z3996 u107 107),Z897,Z897⟩,Z1562,Z2335⟩,⟨⟨(R u71 Z312 71),Z3508,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1103 70),Z4065,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1727,Z2464⟩,⟨⟨Z534,Z3761,Z534,Z534⟩,⟨Z1322,Z4136,Z1322,Z1322⟩,Z1952,Z2730⟩,⟨⟨(R u7 Z697 7),(R Z3919 u107 107),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,(R u59 Z2180 59),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3323,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u115 Z942 115),Z4014,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1584,Z2360⟩,⟨⟨(R u65 Z399 65),Z3569,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1148 71),Z4082,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1794 u107 107),(R u121 Z2519 121)⟩,⟨⟨Z575,Z3829,Z575,Z575⟩,⟨Z1377,(R Z4159 u53 53),Z1377,Z1377⟩,(R u71 Z2002 71),Z2767⟩,⟨⟨Z749,Z3937,Z749,Z749⟩,Z1483,Z2237,(R u59 (R u57 Z3002 57) 59)⟩⟩,⟨⟨⟨Z163,Z3378,Z163,Z163⟩,⟨Z1032,Z4031,Z1032,Z1032⟩,Z1625,Z2380⟩,⟨⟨Z440,Z3620,Z440,Z440⟩,⟨Z1190,Z4100,Z1190,Z1190⟩,(R (R Z1875 u5 5) u53 53),Z2577⟩,⟨⟨Z616,Z3875,Z616,Z616⟩,Z1393,Z2061,Z2794⟩,⟨⟨(R u1 Z795 1),Z3961,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1509,Z2269,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3436,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1067 6),Z4048,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1684 65),Z2418⟩,⟨⟨Z477,Z3710,Z477,Z477⟩,⟨Z1269,(R Z4118 u53 53),Z1269,Z1269⟩,(R u6 Z1920 6),(R u116 (R u115 Z2677 115) 116)⟩,⟨⟨(R u70 Z661 70),Z3903,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1416,(R Z2143 u58 58),(R u115 Z2837 115)⟩,⟨⟨Z858,Z3980,Z858,Z858⟩,Z1529,Z2311,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3302,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z922 u51 51),Z4000,(R Z922 u51 51),(R Z922 u51 51)⟩,Z1566,Z2340⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3514,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1116 7),Z4069,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1736,Z2474⟩,⟨⟨Z552,Z3776,Z552,Z552⟩,⟨(R Z1343 u25 25),Z4140,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u7 Z1967 7),Z2739⟩,⟨⟨(R u71 Z720 71),Z3923,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,Z2225,(R u116 Z2886 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3333,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z963,Z4018,Z963,Z963⟩,Z1595,Z2365⟩,⟨⟨(R u65 Z408 65),Z3591,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1155 71),Z4087,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1822 u52 52),(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨Z579,Z3854,Z579,Z579⟩,⟨Z1381,Z4163,Z1381,Z1381⟩,Z2011,(R Z2776 u53 53)⟩,⟨⟨Z758,Z3944,Z758,Z758⟩,Z1487,Z2241,(R u59 (R u57 Z3015 57) 59)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3385,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1039,Z4035,Z1039,Z1039⟩,Z1635,Z2384⟩,⟨⟨Z453,Z3653,Z453,Z453⟩,⟨Z1213,Z4104,Z1213,Z1213⟩,Z1883,Z2586⟩,⟨⟨Z625,Z3879,Z625,Z625⟩,Z1403,(R u121 Z2098 121),Z2801⟩,⟨⟨(R u65 Z824 65),Z3965,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,Z2276,Z3198⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3443,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1076 6),Z4052,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1695,(R Z2430 u107 107)⟩,⟨⟨Z495,Z3716,Z495,Z495⟩,⟨(R (R Z1294 u25 25) u58 58),Z4122,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u6 Z1925 6),(R u116 (R u115 Z2681 115) 116)⟩,⟨⟨(R u70 Z670 70),Z3907,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1420,Z2150,(R u115 Z2844 115)⟩,⟨⟨Z873,Z3984,Z873,Z873⟩,Z1533,Z2320,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R Z4006 u53 53),Z926,Z926⟩,Z1571,Z2345⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3524,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1126 7),Z4074,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1744,Z2481⟩,⟨⟨Z556,Z3783,Z556,Z556⟩,⟨Z1365,Z4145,Z1365,Z1365⟩,(R u7 Z1978 7),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z727 71),(R Z3929 u53 53),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1471,Z2229,(R u116 Z2903 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3341,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z975 u52 52),(R Z4022 u107 107),(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1610 u64 64),Z2369⟩,⟨⟨Z417,Z3609,Z417,Z417⟩,⟨Z1168,Z4091,Z1168,Z1168⟩,(R u116 Z1828 116),Z2541⟩,⟨⟨Z596,Z3861,Z596,Z596⟩,⟨Z1385,Z4167,Z1385,Z1385⟩,Z2023,Z2783⟩,⟨⟨Z772,Z3951,Z772,Z772⟩,Z1492,Z2261,(R u116 Z3095 116)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3412,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1048,Z4039,Z1048,Z1048⟩,Z1639,Z2392⟩,⟨⟨Z460,Z3660,Z460,Z460⟩,⟨(R u121 Z1251 121),Z4109,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1890,(R u116 (R u115 Z2626 115) 116)⟩,⟨⟨(R u6 Z635 6),Z3883,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1407,(R Z2112 u107 107),Z2806⟩,⟨⟨(R u65 Z835 65),Z3971,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1518,(R Z2300 u61 61),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3472,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1089 70),Z4056,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,Z2435⟩,⟨⟨Z512,Z3735,Z512,Z512⟩,⟨Z1306,(R (R Z4127 u53 53) u107 107),Z1306,Z1306⟩,(R u70 Z1940 70),(R u116 Z2687 116)⟩,⟨⟨(R u70 Z677 70),Z3911,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1427,Z2158,(R u115 Z2849 115)⟩,⟨⟨Z880,Z3988,Z880,Z880⟩,Z1537,(R Z2327 u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3316,Z35,Z35⟩,⟨(R u115 Z933 115),Z4010,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1576,Z2356⟩,⟨⟨Z368,Z3563,Z368,Z368⟩,⟨(R u71 Z1139 71),Z4078,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1769 u51 51),Z2485⟩,⟨⟨Z562,Z3823,Z562,Z562⟩,⟨(R Z1373 u123 123),Z4150,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1994 71),Z2753⟩,⟨⟨Z735,Z3933,Z735,Z735⟩,(R Z1479 u125 125),Z2233,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3372,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 Z984 116),(R Z4027 u53 53),(R u116 Z984 116),(R u116 Z984 116)⟩,Z1617,Z2376⟩,⟨⟨Z431,Z3616,Z431,Z431⟩,⟨Z1178,Z4095,Z1178,Z1178⟩,(R u116 Z1841 116),(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z609,Z3866,Z609,Z609⟩,Z1389,Z2039,Z2787⟩,⟨⟨Z786,Z3956,Z786,Z786⟩,Z1499,Z2265,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3427,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1055 u69 69),Z4044,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1673 65),Z2410⟩,⟨⟨Z469,Z3689,Z469,Z469⟩,⟨(R u121 Z1258 121),(R Z4113 u107 107),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1901 u69 69),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨(R u6 Z648 6),Z3898,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1411,(R Z2139 u41 41),(R u115 Z2833 115)⟩,⟨⟨Z849,Z3976,Z849,Z849⟩,Z1523,Z2304,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3500,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1097 70),Z4061,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1720,(R Z2458 u64 64)⟩,⟨⟨(R Z526 u107 107),Z3756,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R Z1318 u122 122),(R Z4131 u107 107),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1947 70),(R u116 Z2692 116)⟩,⟨⟨(R u7 Z688 7),Z3915,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1450 u25 25) u61 61),(R Z2167 u122 122),Z2869⟩,⟨⟨Z892,Z3992,Z892,Z892⟩,Z1547,Z2331,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3299,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3997,Z898,Z898⟩,Z1563,Z2336⟩,⟨⟨(R u71 Z313 71),Z3509,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1105,Z4066,Z1105,Z1105⟩,Z1730,Z2467⟩,⟨⟨Z540,Z3762,Z540,Z540⟩,⟨(R u59 Z1332 59),Z4137,(R u59 Z1332 59),(R u59 Z1332 59)⟩,Z1958,Z2732⟩,⟨⟨(R u7 Z706 7),(R Z3920 u107 107),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1457,(R Z2192 u41 41),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3324,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z945,Z4015,Z945,Z945⟩,Z1585,Z2361⟩,⟨⟨(R u65 Z402 65),Z3570,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1150 71),Z4083,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1799,(R u121 Z2522 121)⟩,⟨⟨Z576,Z3830,Z576,Z576⟩,⟨Z1378,(R Z4160 u53 53),Z1378,Z1378⟩,(R u71 Z2003 71),Z2768⟩,⟨⟨Z751,Z3938,Z751,Z751⟩,Z1484,Z2238,(R u59 (R u57 Z3003 57) 59)⟩⟩,⟨⟨⟨Z187,Z3380,Z187,Z187⟩,⟨Z1034,Z4032,Z1034,Z1034⟩,Z1626,Z2381⟩,⟨⟨Z443,Z3641,Z443,Z443⟩,⟨Z1191,Z4101,Z1191,Z1191⟩,Z1879,(R u116 Z2579 116)⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,Z1394,Z2062,Z2796⟩,⟨⟨(R u1 Z798 1),Z3962,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1510,(R Z2270 u107 107),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3437,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1069 6),Z4049,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1685 65),Z2422⟩,⟨⟨Z478,Z3712,Z478,Z478⟩,⟨(R (R Z1291 u25 25) u58 58),Z4119,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u6 Z1921 6),(R u116 (R u115 Z2678 115) 116)⟩,⟨⟨(R u70 Z664 70),Z3904,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1417,Z2144,Z2840⟩,⟨⟨Z860,Z3981,Z860,Z860⟩,Z1530,Z2313,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3303,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z923 u51 51),Z4001,(R Z923 u51 51),(R Z923 u51 51)⟩,Z1567,Z2341⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3515,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1120 7),Z4070,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1741,Z2477⟩,⟨⟨Z553,Z3778,Z553,Z553⟩,⟨Z1353,(R Z4142 u53 53),Z1353,Z1353⟩,(R u7 Z1968 7),Z2742⟩,⟨⟨(R u71 Z721 71),Z3924,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1465,Z2226,(R u116 Z2890 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3335,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z972,Z4019,Z972,Z972⟩,Z1601,Z2366⟩,⟨⟨(R u65 Z409 65),Z3593,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1156 71),Z4088,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1823 u52 52),(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z580,Z3858,Z580,Z580⟩,⟨Z1382,Z4164,Z1382,Z1382⟩,Z2016,(R Z2778 u53 53)⟩,⟨⟨Z760,Z3946,Z760,Z760⟩,Z1488,Z2242,Z3052⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3386,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1041,Z4036,Z1041,Z1041⟩,Z1636,Z2385⟩,⟨⟨Z454,Z3654,Z454,Z454⟩,⟨Z1214,Z4105,Z1214,Z1214⟩,Z1884,(R Z2592 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3880,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1404,(R u121 Z2100 121),Z2802⟩,⟨⟨(R u65 Z828 65),Z3966,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1514,Z2280,Z3199⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3446,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1077 6),(R Z4053 u107 107),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1696,(R Z2431 u107 107)⟩,⟨⟨Z500,Z3719,Z500,Z500⟩,⟨(R Z1295 u58 58),(R Z4123 u107 107),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1926,(R u116 (R u115 Z2682 115) 116)⟩,⟨⟨(R u70 Z673 70),Z3908,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1421,Z2152,(R u115 Z2845 115)⟩,⟨⟨Z875,Z3985,Z875,Z875⟩,Z1534,(R Z2323 u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3309,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u115 Z928 115),Z4007,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1572,Z2346⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3531,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1127 7),Z4075,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1745,Z2482⟩,⟨⟨Z557,Z3816,Z557,Z557⟩,⟨(R Z1370 u123 123),Z4146,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z1988 71),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z729 71),(R Z3930 u53 53),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1476 u125 125),Z2230,(R u116 Z2904 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3351,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z976 u52 52),Z4023,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1611 u64 64),Z2371⟩,⟨⟨Z421,Z3613,Z421,Z421⟩,⟨Z1170,(R Z4092 u107 107),Z1170,Z1170⟩,(R u116 Z1833 116),Z2560⟩,⟨⟨Z599,Z3862,Z599,Z599⟩,Z1386,Z2025,Z2784⟩,⟨⟨Z775,Z3952,Z775,Z775⟩,Z1494,Z2262,(R u116 Z3096 116)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3415,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1051 u69 69),Z4040,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1640,Z2393⟩,⟨⟨Z463,Z3661,Z463,Z463⟩,⟨(R u121 Z1252 121),Z4110,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1892,(R u116 (R u115 Z2627 115) 116)⟩,⟨⟨(R u6 Z642 6),Z3885,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1408,Z2117,Z2814⟩,⟨⟨(R u65 Z837 65),Z3972,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1519,(R (R Z2301 u41 41) u61 61),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3479,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1091 70),(R Z4058 u53 53),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1707,Z2444⟩,⟨⟨(R Z522 u107 107),Z3737,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1307,(R Z4128 u107 107),Z1307,Z1307⟩,(R u70 Z1941 70),(R u116 Z2688 116)⟩,⟨⟨(R u70 Z679 70),Z3912,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1428,Z2161,(R u115 Z2850 115)⟩,⟨⟨Z882,Z3989,Z882,Z882⟩,Z1538,(R Z2328 u125 125),Z3291⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3317,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z4011,Z935,Z935⟩,Z1578,Z2357⟩,⟨⟨(R u1 Z370 1),Z3564,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1142 71),Z4079,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u115 Z1775 115),Z2486⟩,⟨⟨Z565,Z3825,Z565,Z565⟩,⟨(R Z1374 u123 123),Z4151,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z1997 71),Z2764⟩,⟨⟨Z739,Z3934,Z739,Z739⟩,(R Z1480 u125 125),Z2234,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z141,Z3373,Z141,Z141⟩,⟨Z998,Z4028,Z998,Z998⟩,Z1619,Z2377⟩,⟨⟨Z433,Z3617,Z433,Z433⟩,⟨Z1181,(R Z4097 u53 53),Z1181,Z1181⟩,Z1847,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z610,Z3868,Z610,Z610⟩,Z1390,Z2042,Z2788⟩,⟨⟨Z787,Z3958,Z787,Z787⟩,Z1500,Z2266,Z3158⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3432,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1056 u69 69),Z4045,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1676 65),Z2411⟩,⟨⟨Z472,Z3690,Z472,Z472⟩,⟨(R u121 Z1260 121),Z4114,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1903 u69 69),(R u116 (R u115 Z2674 115) 116)⟩,⟨⟨(R u6 Z650 6),Z3899,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1413,(R (R Z2140 u41 41) u58 58),Z2834⟩,⟨⟨Z850,Z3977,Z850,Z850⟩,Z1525,Z2306,Z3211⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3501,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1099 70),Z4062,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1721,(R Z2460 u64 64)⟩,⟨⟨Z527,Z3758,Z527,Z527⟩,⟨(R Z1319 u122 122),Z4132,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1949 70),(R u116 Z2693 116)⟩,⟨⟨(R u7 Z691 7),Z3916,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1451 u25 25) u61 61),(R Z2168 u122 122),Z2875⟩,⟨⟨Z894,Z3993,Z894,Z894⟩,Z1550,Z2332,Z3295⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
