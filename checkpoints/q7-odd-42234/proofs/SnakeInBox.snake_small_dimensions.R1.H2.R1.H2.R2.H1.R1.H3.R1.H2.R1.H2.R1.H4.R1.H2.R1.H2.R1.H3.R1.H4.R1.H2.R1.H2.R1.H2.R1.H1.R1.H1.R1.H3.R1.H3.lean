import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2462924 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 140203907735783) (lf 286725) (lf 286725)) (node (lf 1053937981860438178) (lf 3408215) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033746499) (lf 68725718556749)) (node (node (lf 270353) (lf 974951) (lf 270353) (lf 270353)) (node (lf 1466419) (lf 3408255) (lf 1466419) (lf 1466419)) (lf 99135754527527676485877768) (lf 15772459235)) (node (node (lf 12684861595) (lf 1729451534465237056) (lf 12684861595) (lf 12684861595)) (node (lf 16711622837) (lf 14228267092) (lf 16711622837) (lf 16711622837)) (lf 5436465223) (lf 57731273498665)) (node (node (lf 8412526037914533249156) (lf 3162411) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557138605) (lf 119860189937736) (lf 106115557138605) (lf 106115557138605)) (lf 121510599237781) (lf 1071986469458690250))) (node (node (node (lf 303109) (lf 9372026984762097385646) (lf 303109) (lf 303109)) (node (lf 12685025453) (lf 3342691) (lf 12685025453) (lf 12685025453)) (lf 55530505150531) (lf 14832803997)) (node (node (lf 5704687637) (lf 136904768684216) (lf 5704687637) (lf 5704687637)) (node (lf 31339638579237) (lf 12885426181) (lf 31339638579237) (lf 31339638579237)) (lf 8560262138234951729288) (lf 13134568226422340206628)) (node (node (lf 1318945) (lf 3514795) (lf 1318945) (lf 1318945)) (node (lf 32439015923739) (lf 17046839422) (lf 32439015923739) (lf 32439015923739)) (lf 16040845519) (lf 66527500509225)) (node (node (lf 127005338427555) (lf 3506485) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216705583) (lf 125358956118106) (lf 69823216705583) (lf 69823216705583)) (lf 729173) (lf 62129722662989))) (node (node (node (lf 630801) (lf 132507057856689) (lf 630801) (lf 630801)) (node (lf 91277957943850287122169894) (lf 3457387) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125908377215173) (lf 17114587295)) (node (node (lf 729145) (lf 139104127525053) (lf 729145) (lf 729145)) (node (lf 103916265447573) (lf 16643981317) (lf 103916265447573) (lf 103916265447573)) (lf 120410416439491) (lf 1062977070777794724)) (node (node (lf 11208532131) (lf 3293455) (lf 11208532131) (lf 11208532131)) (node (lf 102816351084699) (lf 109963242962996) (lf 102816351084699) (lf 102816351084699)) (lf 16174948553) (lf 128108474212521)) (node (node (lf 89464347826477860678565896) (lf 3547567) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 140200551866527) (lf 138553901154406) (lf 140200551866527) (lf 140200551866527)) (lf 51133398278171) (lf 139104396091621))) (node (node (node (lf 385041) (lf 811059) (lf 385041) (lf 385041)) (node (lf 62126769446953) (lf 3375481) (lf 62126769446953) (lf 62126769446953)) (lf 113812943986883) (lf 122060556402848)) (node (node (lf 837756402579759250) (lf 140204243271902) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 135252279705766) (lf 15704580202) (lf 135252279705766) (lf 135252279705766)) (lf 6241755205) (lf 131407277777063)) (node (node (lf 55528894308389) (lf 3293473) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221977645) (lf 128655343566906) (lf 35738221977645) (lf 35738221977645)) (lf 48933972369477) (lf 59930564976683)) (node (node (lf 1400875) (lf 3342667) (lf 1400875) (lf 1400875)) (lf 106115691323553) (lf 121510733373595) (lf 62129856929871)))) (node (node (node (node (lf 1335429) (lf 140203907735727) (lf 1335429) (lf 1335429)) (node (lf 3288703019) (lf 3359067) (lf 3288703019) (lf 3288703019)) (lf 14161584323) (lf 12839492372788570325020)) (node (node (lf 1319057) (lf 17114783975) (lf 1319057) (lf 1319057)) (node (lf 1378133375302656034) (lf 1105925) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 128106595147973) (lf 15504007363)) (node (node (lf 14832378013) (lf 3219847) (lf 14832378013) (lf 14832378013)) (node (lf 106115288703145) (lf 15302008932) (lf 106115288703145) (lf 106115288703145)) (lf 7449731143) (lf 66527500755017)) (node (node (lf 56627600613411) (lf 3309867) (lf 56627600613411) (lf 56627600613411)) (node (lf 139101174472861) (lf 131954818023496) (lf 139101174472861) (lf 139101174472861)) (lf 990910679573217428) (lf 1071985919098699946))) (node (node (node (lf 1351813) (lf 62129856946257) (lf 1351813) (lf 1351813)) (node (lf 15906349229) (lf 3457381) (lf 15906349229) (lf 15906349229)) (lf 55531042054213) (lf 139103053717661)) (node (node (lf 117110136283283) (lf 8389615675) (lf 117110136283283) (lf 117110136283283)) (node (lf 29140480991253) (lf 14227767301) (lf 29140480991253) (lf 29140480991253)) (lf 58829979623499) (lf 130307766132963)) (node (node (lf 12953329823) (lf 3211529) (lf 12953329823) (lf 12953329823)) (node (lf 94905178124558541550600218) (lf 109962437656616) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 62127843418185) (lf 128108608659625)) (node (node (lf 1384489) (lf 3440955) (lf 1384489) (lf 1384489)) (node (lf 106115691405487) (lf 136354072559706) (lf 106115691405487) (lf 106115691405487)) (lf 66526426865737) (lf 110016382146554406048989228))) (node (node (node (lf 368669) (lf 1085498367919587504) (lf 368669) (lf 368669)) (node (lf 16040468655) (lf 3309935) (lf 16040468655) (lf 16040468655)) (lf 8412670170696942895236) (lf 14967087321)) (node (node (lf 155035032059931) (lf 139104060407996) (lf 155035032059931) (lf 155035032059931)) (node (lf 828761849185206420) (lf 17046683653) (lf 828761849185206420) (lf 828761849185206420)) (lf 981897982156300482) (lf 61029942616103)) (node (node (lf 11476983971) (lf 3473689) (lf 11476983971) (lf 11476983971)) (node (lf 846779546229620890) (lf 126455917625396) (lf 846779546229620890) (lf 846779546229620890)) (lf 6107603027) (lf 136904835670185)) (node (node (lf 128104984289447) (lf 3342661) (lf 128104984289447) (lf 128104984289447)) (node (lf 1581121) (lf 138554169589866) (lf 1581121) (lf 1581121)) (lf 67626341195803) (lf 139104396091565))) (node (node (node (lf 1302673) (lf 2023635) (lf 1302673) (lf 1302673)) (node (lf 132503030849709) (lf 3506553) (lf 132503030849709) (lf 132503030849709)) (lf 927851487757353094) (lf 1859683)) (node (node (lf 2214830107) (lf 1148553160883421374) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542185) (lf 17046757502) (lf 35737953542185) (lf 35737953542185)) (lf 13758980293) (lf 131407143526567)) (node (node (lf 95119098552483) (lf 3195173) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570810909) (lf 139650460008506) (lf 68723570810909) (lf 68723570810909)) (lf 46734814781461) (lf 109412288176133265261609002)) (node (node (lf 10994520702001000833058) (lf 3440975) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115288670369) (lf 120410684874907) (lf 69826438324327)))) (node (node (node (node (lf 1597575) (lf 140203773485263) (lf 1597575) (lf 1597575)) (node (lf 7315234853) (lf 3490139) (lf 7315234853) (lf 7315234853)) (lf 15235342531) (lf 14832853149)) (node (node (lf 12013707411) (lf 13872496543862660726840) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 1089553) (lf 12148170899) (lf 12148170899)) (lf 119311039013061) (lf 8634112179769926238370)) (node (node (lf 8117414157133615939732) (lf 3285391) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1116998273120764072) (lf 15704662122) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 14027448519) (lf 62129454227529)) (node (node (lf 1324114368627269666) (lf 3244337) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 9298023808194401697964) (lf 119860995244116) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 6376071239) (lf 62129722712141))) (node (node (node (lf 1630343) (lf 111225344864161882050265136) (lf 1630343) (lf 1630343)) (node (lf 3288719399) (lf 3408231) (lf 3288719399) (lf 3288719399)) (lf 112713432342723) (lf 8523604059)) (node (node (lf 954862087049461892) (lf 8255266907) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11363464596172608782356) (lf 15301640197) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12175328513094859710530) (lf 130307766132933)) (node (node (lf 2617548835) (lf 3244301) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559979) (lf 126455112319016) (lf 105016045559979) (lf 105016045559979)) (lf 14027448525) (lf 136904835915977)) (node (node (lf 31338833174537) (lf 3178813) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575583) (lf 128658162139236) (lf 12953575583) (lf 12953575583)) (lf 14564368585) (lf 139104396091627))) (node (node (node (lf 1679505) (lf 1085497268139327664) (lf 1679505) (lf 1679505)) (node (lf 12819226791) (lf 3482023) (lf 12819226791) (lf 12819226791)) (lf 4899528771) (lf 14967054497)) (node (node (lf 120407194837147) (lf 8523735135) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416606375) (lf 12080701492) (lf 12416606375) (lf 12416606375)) (lf 1679437) (lf 108203214782563847118798886)) (node (node (lf 15235113123) (lf 3195163) (lf 15235113123) (lf 15235113123)) (node (lf 35738222026797) (lf 138550545711156) (lf 35738222026797) (lf 35738222026797)) (lf 6107586627) (lf 9150634525732254580904)) (node (node (lf 128105521160357) (lf 3408201) (lf 128105521160357) (lf 128105521160357)) (node (lf 4362575905) (lf 139654083887216) (lf 4362575905) (lf 4362575905)) (lf 104576584825608357357895706) (lf 9298240007368016167084))) (node (node (node (lf 1433735) (lf 1728691) (lf 1433735) (lf 1433735)) (node (lf 106114751766697) (lf 3375485) (lf 106114751766697) (lf 106114751766697)) (lf 1646665) (lf 6778806307)) (node (node (lf 4093911069) (lf 8523849793) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119913) (lf 12080783412) (lf 66524279119913) (lf 66524279119913)) (lf 14832771277) (lf 8781695141208057757862)) (node (node (lf 125905692565667) (lf 3227943) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557187757) (lf 125357211287616) (lf 106115557187757) (lf 106115557187757)) (lf 12544200349672429731860) (lf 109412288176132714901618730)) (node (node (lf 102815948431523) (lf 3342673) (lf 102815948431523) (lf 102815948431523)) (lf 869299194305052832) (lf 990912328639266970) (lf 69826438324271)))) (node (node (node (node (lf 873787397950718084) (lf 9372026984762366017742) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11611234469) (lf 3342685) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 139103053766861)) (node (node (lf 945853788618653843) (lf 136905708339416) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12550824099) (lf 12080021509) (lf 12550824099) (lf 12550824099)) (lf 128107668971721) (lf 59930430971973)) (node (node (lf 12819095707) (lf 3350935) (lf 12819095707) (lf 12819095707)) (node (lf 33539064487963) (lf 16644186232) (lf 33539064487963) (lf 33539064487963)) (lf 14966972619) (lf 57731139051561)) (node (node (lf 11745435815) (lf 3375413) (lf 11745435815) (lf 11745435815)) (node (lf 9298023808193998979228) (lf 131955623329876) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 12618104422856315781190) (lf 59930565189677))) (node (node (node (lf 756683911430455428) (lf 132507192074449) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228243499) (lf 3539303) (lf 4228243499) (lf 4228243499)) (lf 125907840311491) (lf 14967070927)) (node (node (lf 270345) (lf 8389501021) (lf 270345) (lf 270345)) (node (lf 103916265447603) (lf 15704342533) (lf 103916265447603) (lf 103916265447603)) (lf 129206509478091) (lf 1062977070778040516)) (node (node (lf 3422871587) (lf 3162383) (lf 3422871587) (lf 3422871587)) (node (lf 103916399583387) (lf 138549740404776) (lf 103916399583387) (lf 103916399583387)) (lf 16174948559) (lf 132506789388489)) (node (node (lf 89464347826477860678582308) (lf 3277119) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12819325103) (lf 139653278580836) (lf 12819325103) (lf 12819325103)) (lf 136354006204616) (lf 130307900350669))) (node (node (node (lf 1417373) (lf 1007715) (lf 1417373) (lf 1417373)) (node (lf 1450033) (lf 3473779) (lf 1450033) (lf 1450033)) (lf 6912811079) (lf 14832771233)) (node (node (lf 102815008776339) (lf 140204310388959) (lf 102815008776339) (lf 102815008776339)) (node (lf 16577454247) (lf 14228185172) (lf 16577454247) (lf 16577454247)) (lf 7315497035) (lf 108203214782563297027211302)) (node (node (lf 55528088969251) (lf 3178785) (lf 55528088969251) (lf 55528088969251)) (node (lf 33539064504349) (lf 116560715481146) (lf 33539064504349) (lf 33539064504349)) (lf 14698569923) (lf 61030211084363)) (node (node (lf 8560081976655523119240) (lf 3162443) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421873) (lf 122610379350219) (lf 9298240007367613317292))) (node (node (node (lf 1695919) (lf 8121147495) (lf 1695919) (lf 1695919)) (node (lf 7084346957107568115856) (lf 3473789) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 40136939708425) (lf 7181459523)) (node (node (lf 6241624093) (lf 8389599345) (lf 6241624093) (lf 6241624093)) (node (lf 8120705081) (lf 12886089792) (lf 8120705081) (lf 8120705081)) (lf 15906611405) (lf 1908841)) (node (node (lf 125906229469349) (lf 3424553) (lf 125906229469349) (lf 125906229469349)) (node (lf 103916399665309) (lf 136352327729216) (lf 103916399665309) (lf 103916399665309)) (lf 119311307530437) (lf 130307900137643)) (node (node (lf 129204361715875) (lf 3473749) (lf 129204361715875) (lf 129204361715875)) (lf 4765294659) (lf 68725718605909) (lf 132507192090855))))) (node (node (node (node (node (lf 548869) (lf 132507192058063) (lf 548869) (lf 548869)) (node (lf 1053944579064430763) (lf 3424599) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97322144410151951708749891) (lf 68725718556701)) (node (node (lf 401425) (lf 17114800375) (lf 401425) (lf 401425)) (node (lf 3959857203) (lf 3441023) (lf 3959857203) (lf 3959857203)) (lf 99135754527527676485861384) (lf 15369789635)) (node (node (lf 14832345243) (lf 3162371) (lf 14832345243) (lf 14832345243)) (node (lf 12953526441) (lf 14630469649) (lf 12953526441) (lf 12953526441)) (lf 6376005711) (lf 66528037642343)) (node (node (lf 8412526040113556504708) (lf 3195179) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557138589) (lf 125357748158536) (lf 106115557138589) (lf 106115557138589)) (lf 119311307415701) (lf 1071986469458690218))) (node (node (node (lf 565253) (lf 9372022478413690945710) (lf 565253) (lf 565253)) (node (lf 15906250925) (lf 3375461) (lf 15906250925) (lf 15906250925)) (lf 55531042021443) (lf 16980353229)) (node (node (lf 46732801187861) (lf 8523849851) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638579221) (lf 12885991488) (lf 31339638579221) (lf 31339638579221)) (lf 8560262142083443769480) (lf 13134550210374361710628)) (node (node (lf 4362346525) (lf 3547567) (lf 4362346525) (lf 4362346525)) (node (lf 67623924883483) (lf 98967321215016) (lf 67623924883483) (lf 67623924883483)) (lf 8781650092566125297862) (lf 132506789404901)) (node (node (lf 15503515811) (lf 3522869) (lf 15503515811) (lf 15503515811)) (node (lf 1432179870104240174) (lf 126458467762266) (lf 1432179870104240174) (lf 1432179870104240174)) (lf 8120901705) (lf 62129722662957))) (node (node (node (lf 237573) (lf 132507057660081) (lf 237573) (lf 237573)) (node (lf 11879702699) (lf 3244397) (lf 11879702699) (lf 11879702699)) (lf 125908377247941) (lf 140202699612367)) (node (node (lf 10330573028833030733832) (lf 16980476124) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 103915996881045) (lf 16644087928) (lf 103915996881045) (lf 103915996881045)) (lf 129206509461699) (lf 1892455)) (node (node (lf 11476967587) (lf 3326223) (lf 11476967587) (lf 11476967587)) (node (lf 855787295844221098) (lf 116560312827956) (lf 855787295844221098) (lf 855787295844221098)) (lf 8855378520966094717072) (lf 136905372803273)) (node (node (lf 97318121824421) (lf 3490115) (lf 97318121824421) (lf 97318121824421)) (node (lf 17114325167) (lf 139653412798566) (lf 17114325167) (lf 17114325167)) (lf 51133398212635) (lf 132507057823949))) (node (node (node (lf 647185) (lf 679987) (lf 647185) (lf 647185)) (node (lf 91880723694654925561987088) (lf 3408249) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127007083520195) (lf 122060556337312)) (node (node (lf 981871590655615122) (lf 140204243271870) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 135252682408102) (lf 16107233392) (lf 135252682408102) (lf 135252682408102)) (lf 7315497029) (lf 135805324288199)) (node (node (lf 55528894341157) (lf 3359011) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738221977629) (lf 131953878499386) (lf 35738221977629) (lf 35738221977629)) (lf 48933972369429) (lf 61030076801067)) (node (node (lf 58827831877675) (lf 3375437) (lf 58827831877675) (lf 58827831877675)) (lf 106115557171377) (lf 122610245066955) (lf 69826572574823)))) (node (node (node (node (lf 1597573) (lf 140203773485287) (lf 1597573) (lf 1597573)) (node (lf 3020251173) (lf 3391835) (lf 3020251173) (lf 3020251173)) (lf 15235326147) (lf 14832853205)) (node (node (lf 1450129) (lf 2089207) (lf 1450129) (lf 1450129)) (node (lf 1482931) (lf 1106053) (lf 1482931) (lf 1482931)) (lf 110514274869385) (lf 15504007331)) (node (node (lf 12684861589) (lf 3227907) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184565) (lf 15435874321) (lf 136902151184565) (lf 136902151184565)) (lf 7449862223) (lf 66527500754985)) (node (node (lf 56628003282983) (lf 3457325) (lf 56628003282983) (lf 56628003282983)) (node (lf 139100905971885) (lf 136352864600136) (lf 139100905971885) (lf 139100905971885)) (lf 972894631594852500) (lf 1941613))) (node (node (node (lf 1613957) (lf 7584210993) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486564) (lf 3506533) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042086981) (lf 9298154428528259072156)) (node (node (lf 117110136348821) (lf 8523833451) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638464533) (lf 14228168788) (lf 31339638464533) (lf 31339638464533)) (lf 58829979639883) (lf 128108474425541)) (node (node (lf 12953329821) (lf 3227913) (lf 12953329821) (lf 12953329821)) (node (lf 94905178115550791936065562) (lf 116559507521576) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 12396576851988690042896) (lf 136905372803303)) (node (node (lf 22542605918217) (lf 3473723) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691405471) (lf 138553095848026) (lf 106115691405471) (lf 106115691405471)) (lf 5973385289) (lf 110016824881924623630434348))) (node (node (node (lf 9887797121271134814212) (lf 8892402629997261095088) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11745452199) (lf 3408241) (lf 11745452199) (lf 11745452199)) (lf 8412670172895966150788) (lf 14967087313)) (node (node (lf 155037179543579) (lf 139104060407996) (lf 155037179543579) (lf 155037179543579)) (node (lf 846776247694688404) (lf 17046741118) (lf 846776247694688404) (lf 846776247694688404)) (lf 1053955576194228418) (lf 65427989127207)) (node (node (lf 12013854883) (lf 3490073) (lf 12013854883) (lf 12013854883)) (node (lf 855786745484361882) (lf 128654940913716) (lf 855786745484361882) (lf 855786745484361882)) (lf 5704933443) (lf 9150666052579048063176)) (node (node (lf 128105521160359) (lf 3162439) (lf 128105521160359) (lf 128105521160359)) (node (lf 35738356162593) (lf 139653681234026) (lf 35738356162593) (lf 35738356162593)) (lf 50033349713947) (lf 139104127590605))) (node (node (node (lf 1433745) (lf 2023603) (lf 1433745) (lf 1433745)) (node (lf 106114751783081) (lf 3539321) (lf 106114751783081) (lf 106114751783081)) (lf 1035937878814244998) (lf 6913040483)) (node (node (lf 1946378261) (lf 1148553160883421374) (lf 1946378261) (lf 1946378261)) (node (lf 4362543157) (lf 11274616849) (lf 4362543157) (lf 4362543157)) (lf 14832738507) (lf 131407143297191)) (node (node (lf 99517145063587) (lf 3227941) (lf 99517145063587) (lf 99517145063587)) (node (lf 95507501207548606221221916) (lf 109964048269376) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 51133264076869) (lf 109411845445267746617638954)) (node (node (lf 10994736874783114616866) (lf 3539279) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 999920078253867210) (lf 61030076833871)))) (node (node (node (node (lf 1335443) (lf 140203773485231) (lf 1335443) (lf 1335443)) (node (lf 7315365933) (lf 3539291) (lf 7315365933) (lf 7315365933)) (lf 14161633475) (lf 121510733455565)) (node (node (lf 14161191059) (lf 136905775456473) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 1187973) (lf 1532083) (lf 1532083)) (lf 128107132035269) (lf 1876069)) (node (node (lf 10805829787) (lf 3293443) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 16107044881) (lf 1531963) (lf 1531963)) (lf 14966989007) (lf 62129454227497)) (node (node (lf 96218610196643) (lf 3309873) (lf 96218610196643) (lf 96218610196643)) (node (lf 9298023808194401697948) (lf 125358553464916) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 6376022087) (lf 62129722712109))) (node (node (node (lf 1122313) (lf 132507192107241) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 3424615) (lf 4228259887) (lf 4228259887)) (lf 117111478853827) (lf 69825364451407)) (node (node (lf 954862087519248516) (lf 8255266875) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11363446580124630417428) (lf 15301910628) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12175328519692063703115) (lf 130307766132901)) (node (node (lf 2885984291) (lf 3260685) (lf 2885984291) (lf 2885984291)) (node (lf 105016045559963) (lf 128654135607336) (lf 105016045559963) (lf 105016045559963)) (lf 132505178595533) (lf 136904835915945)) (node (node (lf 57727112241161) (lf 3195197) (lf 57727112241161) (lf 57727112241161)) (node (lf 17114341567) (lf 131956697071716) (lf 17114341567) (lf 17114341567)) (lf 16711885013) (lf 132507057873101))) (node (node (node (lf 1286277) (lf 1007735) (lf 1286277) (lf 1286277)) (node (lf 16040452263) (lf 3359091) (lf 16040452263) (lf 16040452263)) (lf 56629748359235) (lf 14966988961)) (node (node (lf 102814874558611) (lf 8523735103) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819308711) (lf 12483354682) (lf 12819308711) (lf 12819308711)) (lf 5436448843) (lf 108202919607636519910162470)) (node (node (lf 8338730055520019054755) (lf 3244315) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738222026781) (lf 139650057355316) (lf 35738222026781) (lf 35738222026781)) (lf 14698586323) (lf 9150666052579047833768)) (node (node (lf 101716705222793) (lf 3457353) (lf 101716705222793) (lf 101716705222793)) (node (lf 4362477601) (lf 138555109113976) (lf 4362477601) (lf 4362477601)) (lf 104576584816600607743361050) (lf 8855504637150434525356))) (node (node (node (lf 1695879) (lf 135255098540210) (lf 1695879) (lf 1695879)) (node (lf 132503030833321) (lf 3391869) (lf 132503030833321) (lf 132503030833321)) (lf 44535120453701) (lf 7181492323)) (node (node (lf 6241394717) (lf 8523817073) (lf 6241394717) (lf 6241394717)) (node (lf 8120639541) (lf 12482723857) (lf 8120639541) (lf 8120639541)) (lf 15906513101) (lf 9076843046387410583718)) (node (node (lf 125906229436579) (lf 3309863) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557187741) (lf 126456722931776) (lf 106115557187741) (lf 106115557187741)) (lf 12544182333624451366932) (lf 131407546245347)) (node (node (lf 129204227498147) (lf 3375445) (lf 129204227498147) (lf 129204227498147)) (lf 869299194036617376) (lf 999919527894007962) (lf 69826438291535)))) (node (node (node (node (lf 1089541) (lf 9372026984762366017710) (lf 1089541) (lf 1089541)) (node (lf 12684992683) (lf 3318163) (lf 12684992683) (lf 12684992683)) (lf 46734143692867) (lf 139103053766813)) (node (node (lf 1220629) (lf 136905708339384) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 12080685108) (lf 12550824083) (lf 12550824083)) (lf 8560262142083443769540) (lf 57731139018789)) (node (node (lf 14966579355) (lf 3416479) (lf 14966579355) (lf 14966579355)) (node (lf 33539064422427) (lf 16912449553) (lf 33539064422427) (lf 33539064422427)) (lf 16040714443) (lf 66528037642313)) (node (node (lf 127005338443943) (lf 3391797) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (lf 1777753) (lf 68726792478797))) (node (node (node (lf 900799099506311300) (lf 132507192074417) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 3359083) (lf 7449468971) (lf 7449468971)) (lf 125908377182403) (lf 17114587355)) (node (node (lf 466977) (lf 8389500989) (lf 466977) (lf 466977)) (node (lf 101716973740197) (lf 15704563818) (lf 101716973740197) (lf 101716973740197)) (lf 120410282221763) (lf 1062977070778040484)) (node (node (lf 3422904355) (lf 3211535) (lf 3422904355) (lf 3422904355)) (node (lf 105015911276715) (lf 139649252048936) (lf 105015911276715) (lf 105015911276715)) (lf 14027432137) (lf 132506789388457)) (node (node (lf 89464347790445215167578120) (lf 3350935) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 12819325087) (lf 128658296356966) (lf 12819325087) (lf 12819325087)) (lf 1794139) (lf 130307900350637))) (node (node (node (lf 1679517) (lf 1007699) (lf 1679517) (lf 1679517)) (node (lf 26941189365801) (lf 3506547) (lf 26941189365801) (lf 26941189365801)) (lf 6912794691) (lf 14564335777)) (node (node (lf 120407194820755) (lf 140204310388927) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465954128038) (lf 14630838362) (lf 104465954128038) (lf 104465954128038)) (lf 5436448837) (lf 131407277777123)) (node (node (lf 55528894275619) (lf 3211553) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570860085) (lf 119859250413626) (lf 68723570860085) (lf 68723570860085)) (lf 14698569875) (lf 61030211084331)) (node (node (lf 8560118005452542083208) (lf 3195211) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421857) (lf 122610379350171) (lf 1957999))) (node (node (node (lf 927837191354318982) (lf 991351) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8855234388183685070992) (lf 3539325) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 99135754527527676485877828) (lf 7181459491)) (node (node (lf 85837127663781805736280084) (lf 8389599297) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8120639529) (lf 13422362641) (lf 8120639529) (lf 8120639529)) (lf 8707854109071898132676) (lf 62129454243941)) (node (node (lf 125906229502117) (lf 3457321) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100906021045) (lf 138551351017536) (lf 139100906021045) (lf 139100906021045)) (lf 119311307530389) (lf 131407411962059)) (node (node (lf 129205167055019) (lf 3490133) (lf 129205167055019) (lf 129205167055019)) (lf 5033730115) (lf 51133398294557) (lf 140203907735787))))) (node (node (node (node (node (lf 141841429446660) (lf 132507192058031) (lf 141841429446660) (lf 141841429446660)) (node (lf 1053944579064422562) (lf 3473751) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13356277955) (lf 12839352759550854397980)) (node (node (lf 663569) (lf 16712130791) (lf 663569) (lf 663569)) (node (lf 3557187619) (lf 3473791) (lf 3557187619) (lf 3557187619)) (lf 114912455614661) (lf 15369789603)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (node (lf 16711688377) (lf 14630920282) (lf 16711688377) (lf 16711688377)) (lf 7449747535) (lf 62129454243913)) (node (node (lf 8412526040113757855876) (lf 3244331) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139101174472885) (lf 126457259802696) (lf 139101174472885) (lf 139101174472885)) (lf 121510330671253) (lf 1071986469458493610))) (node (node (node (lf 1122437) (lf 1974385) (lf 1122437) (lf 1122437)) (node (lf 12684992677) (lf 3391845) (lf 12684992677) (lf 12684992677)) (lf 46734412161093) (lf 16980353181)) (node (node (lf 99516339626131) (lf 8389615723) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538661834789) (lf 13422362629) (lf 33538661834789) (lf 33538661834789)) (lf 8560262142083443753096) (lf 13134568224772871192612)) (node (node (lf 1297071879269613584) (lf 3383707) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 94905178124558541550665770) (lf 102265856147496) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1712209) (lf 136904835916005)) (node (node (lf 15503581351) (lf 3359035) (lf 15503581351) (lf 15503581351)) (node (lf 1432213955031851054) (lf 128657491050586) (lf 1432213955031851054) (lf 1432213955031851054)) (lf 729161) (lf 68726792429645))) (node (node (node (lf 368645) (lf 132506789224625) (lf 368645) (lf 368645)) (node (lf 11879702695) (lf 3342701) (lf 11879702695) (lf 11879702695)) (lf 7822338331541218279556) (lf 140202699612319)) (node (node (lf 1269787) (lf 16980476092) (lf 1269787) (lf 1269787)) (node (lf 846777897163571364) (lf 16912449541) (lf 846777897163571364) (lf 846777897163571364)) (lf 129207314800843) (lf 57731273482311)) (node (node (lf 12013838499) (lf 3408153) (lf 12013838499) (lf 12013838499)) (node (lf 855787295844221082) (lf 119858847760436) (lf 855787295844221082) (lf 855787295844221082)) (lf 1728595) (lf 136905372803241)) (node (node (lf 101716168335525) (lf 3195205) (lf 101716168335525) (lf 101716168335525)) (node (lf 17114325151) (lf 131957099724906) (lf 17114325151) (lf 17114325151)) (lf 52232909905995) (lf 132507057823917))) (node (node (node (lf 647215) (lf 13651140118577370775602) (lf 647215) (lf 647215)) (node (lf 91882494649641645491191824) (lf 3449251) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 127007486189767) (lf 122060287901856)) (node (node (lf 981886983952629915) (lf 140204243140798) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 135252682358950) (lf 16644104312) (lf 135252682358950) (lf 135252682358950)) (lf 100344827939109294114947140) (lf 128108608413863)) (node (node (lf 88253503491431971867082756) (lf 3391779) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723839311925) (lf 136351925076026) (lf 68723839311925) (lf 68723839311925)) (lf 51132995625029) (lf 58830516477995)) (node (node (lf 58827831894059) (lf 3359055) (lf 58827831894059) (lf 58827831894059)) (lf 106115557171361) (lf 122610245066907) (lf 62129856897103)))) (node (node (node (node (lf 1204359) (lf 131407411994831) (lf 1204359) (lf 1204359)) (node (lf 4094009387) (lf 3440987) (lf 4094009387) (lf 4094009387)) (lf 13624729795) (lf 14832853197)) (node (node (lf 1712273) (lf 2023655) (lf 1712273) (lf 1712273)) (node (lf 12550840499) (lf 139269) (lf 12550840499) (lf 12550840499)) (lf 128107668906183) (lf 15772442819)) (node (node (lf 14832345237) (lf 3252619) (lf 14832345237) (lf 14832345237)) (node (lf 136901614280873) (lf 15436226662) (lf 136901614280873) (lf 136901614280873)) (lf 100949364644900102929465414) (lf 57731273269289)) (node (node (lf 1324083581899038754) (lf 3522863) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 139100905971869) (lf 138551887888456) (lf 139100905971869) (lf 139100905971869)) (lf 990909030104334484) (lf 62129722712165))) (node (node (node (lf 1122439) (lf 62129856716849) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 3539301) (lf 1433647) (lf 1433647)) (lf 97926090784102505085681668) (lf 1826911)) (node (node (lf 810733704834072708) (lf 8523833435) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93089501971846011145191444) (lf 14630469637) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 58829979607107) (lf 128108474425509)) (node (node (lf 864779649745649808) (lf 3178765) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 94905178124557991190806554) (lf 119858042454056) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 12396716465226540220432) (lf 132506789404873)) (node (node (lf 57727112241189) (lf 3506491) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200686117051) (lf 139652607492186) (lf 140200686117051) (lf 140200686117051)) (lf 8120901717) (lf 110016824881924623227781164))) (node (node (node (lf 1286289) (lf 1085498367919390896) (lf 1286289) (lf 1286289)) (node (lf 12819226795) (lf 3441009) (lf 12819226795) (lf 12819226795)) (lf 8412670172896167501956) (lf 14967087265)) (node (node (lf 87421711769747) (lf 139104060407996) (lf 87421711769747) (lf 87421711769747)) (node (lf 846777897163456660) (lf 1187975) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053962173398221003) (lf 57731273252903)) (node (node (lf 15235080355) (lf 3522841) (lf 15235080355) (lf 15235080355)) (node (lf 1548349) (lf 131953475846196) (lf 1548349) (lf 1548349)) (lf 745555) (lf 9150666052579048063144)) (node (node (lf 101716705222821) (lf 3342663) (lf 101716705222821) (lf 101716705222821)) (node (lf 4362592289) (lf 136355548954736) (lf 4362592289) (lf 4362592289)) (lf 104576584825608357357961290) (lf 139104127590573))) (node (node (node (lf 1695889) (lf 1859795) (lf 1695889) (lf 1695889)) (node (lf 132503030849705) (lf 3187075) (lf 132503030849705) (lf 132503030849705)) (lf 1035941177416278150) (lf 7181475939)) (node (node (lf 4093878299) (lf 8523849849) (lf 4093878299) (lf 4093878299)) (node (lf 66524816023605) (lf 11275477032) (lf 66524816023605) (lf 66524816023605)) (lf 15906480331) (lf 9076870068535266394310)) (node (node (lf 125905424130211) (lf 3162407) (lf 125905424130211) (lf 125905424130211)) (node (lf 95509714830349899919622172) (lf 116561118134336) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 51132995510293) (lf 109412288176133265261412394)) (node (node (lf 102816082665643) (lf 3178833) (lf 102816082665643) (lf 102816082665643)) (lf 869299194305118384) (lf 999920078253867162) (lf 61030076833839)))) (node (node (node (node (lf 1597587) (lf 140203773452495) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 3195229) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15235375299) (lf 139103053766869)) (node (node (lf 12013756563) (lf 136905775456441) (lf 12013756563) (lf 12013756563)) (node (lf 1466531) (lf 11274616837) (lf 1466531) (lf 1466531)) (lf 114912455598217) (lf 59930162520133)) (node (node (lf 12819112095) (lf 3318163) (lf 12819112095) (lf 12819112095)) (node (lf 34638710399003) (lf 16107315312) (lf 34638710399003) (lf 34638710399003)) (lf 16040730831) (lf 66527500738633)) (node (node (lf 11342766243) (lf 3326257) (lf 11342766243) (lf 11342766243)) (node (lf 9298023808194401632412) (lf 126458065109076) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 778323) (lf 68726792478821))) (node (node (node (lf 4899282953) (lf 132507192107217) (lf 4899282953) (lf 4899282953)) (node (lf 7449485359) (lf 3457383) (lf 7449485359) (lf 7449485359)) (lf 125907571876035) (lf 8523604047)) (node (node (lf 172041) (lf 8255135803) (lf 172041) (lf 172041)) (node (lf 11363464594523139899412) (lf 15435874309) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 113813212455107) (lf 128108474179749)) (node (node (lf 6644080675) (lf 3293453) (lf 6644080675) (lf 6644080675)) (node (lf 103916399648939) (lf 131952670539816) (lf 103916399648939) (lf 103916399648939)) (lf 14027448521) (lf 128108608430249)) (node (node (lf 26940786647049) (lf 3277117) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200686117039) (lf 136354743648356) (lf 140200686117039) (lf 140200686117039)) (lf 136903762026697) (lf 132507057873069))) (node (node (node (lf 1417349) (lf 974947) (lf 1417349) (lf 1417349)) (node (lf 16040583343) (lf 3391859) (lf 16040583343) (lf 16040583343)) (lf 5302198343) (lf 14832836817)) (node (node (lf 120407060603027) (lf 8523604031) (lf 120407060603027) (lf 120407060603027)) (node (lf 16577454265) (lf 12886007872) (lf 16577454265) (lf 16577454265)) (lf 5167996997) (lf 108203214755541699262988326)) (node (node (lf 1351717) (lf 3277083) (lf 1351717) (lf 1351717)) (node (lf 68723839311931) (lf 105565599039546) (lf 68723839311931) (lf 68723839311931)) (lf 14295916739) (lf 9150666052578913616040)) (node (node (lf 6789194545579406164104) (lf 3490121) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 96716463925156082222497824) (lf 139654620758136) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 104576584825607806998102042) (lf 9298240007368015970476))) (node (node (node (lf 1433759) (lf 2023543) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 3416479) (lf 132504104607917) (lf 132504104607917)) (lf 48933166964805) (lf 6913024067)) (node (node (lf 4093878293) (lf 8523817025) (lf 4093878293) (lf 4093878293)) (node (lf 4362543145) (lf 12483436602) (lf 4362543145) (lf 4362543145)) (lf 14832738501) (lf 9076870068535266164902)) (node (node (lf 99517413531813) (lf 3375401) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472891) (lf 128655746220096) (lf 139101174472891) (lf 139101174472891)) (lf 12544200348022960848916) (lf 131407546245323)) (node (node (lf 129205167038635) (lf 3391829) (lf 129205167038635) (lf 129205167038635)) (lf 869298094524989600) (lf 1810525) (lf 69826438291503)))) (node (node (node (node (lf 73733) (lf 8855513644349823500462) (lf 73733) (lf 73733)) (node (lf 15906218155) (lf 3342687) (lf 15906218155) (lf 15906218155)) (lf 55530236715075) (lf 14832804045)) (node (node (lf 3557007381) (lf 136905708208312) (lf 3557007381) (lf 3557007381)) (node (lf 1482805) (lf 12482723845) (lf 1482805) (lf 1482805)) (lf 7969930299079227113608) (lf 59930162274341)) (node (node (lf 14966841503) (lf 3449251) (lf 14966841503) (lf 14966841503)) (node (lf 34638576115755) (lf 16912621692) (lf 34638576115755) (lf 34638576115755)) (lf 14966972615) (lf 66528037642281)) (node (node (lf 15503532199) (lf 3424565) (lf 15503532199) (lf 15503532199)) (node (lf 35738356244527) (lf 138552693194836) (lf 35738356244527) (lf 35738356244527)) (lf 5973385289) (lf 68726792478765))) (node (node (node (lf 237585) (lf 132507191877809) (lf 237585) (lf 237585)) (node (lf 4228243495) (lf 3391851) (lf 4228243495) (lf 4228243495)) (lf 117111747322053) (lf 14967070879)) (node (node (lf 729121) (lf 8389369917) (lf 729121) (lf 729121)) (node (lf 103915996995733) (lf 16107044869) (lf 103915996995733) (lf 103915996995733)) (lf 129206375243971) (lf 1044961022799544484)) (node (node (lf 6644129827) (lf 3244303) (lf 6644129827) (lf 6644129827)) (node (lf 105015911276699) (lf 102266661453876) (lf 105015911276699) (lf 105015911276699)) (lf 132505178579145) (lf 136904835899593)) (node (node (lf 89464347826474012186542088) (lf 3408193) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 17114325179) (lf 131956831289446) (lf 17114325179) (lf 17114325179)) (lf 52233044189259) (lf 139104127639757))) (node (node (node (lf 1679533) (lf 1007667) (lf 1679533) (lf 1679533)) (node (lf 35737416622121) (lf 3539315) (lf 35737416622121) (lf 35737416622121)) (lf 6912860231) (lf 122060556402896)) (node (node (lf 120409073901723) (lf 140204310257855) (lf 120409073901723) (lf 120409073901723)) (node (lf 1107989974287270054) (lf 15301927012) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 6241787981) (lf 128108608643239)) (node (node (lf 29140078370853) (lf 3244321) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570860077) (lf 125356808634426) (lf 68723570860077) (lf 68723570860077)) (lf 981901281160872082) (lf 59930565173323)) (node (node (lf 8560118009301034123400) (lf 3244363) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389105) (lf 121510733439179) (lf 62129856929895))) (node (node (node (lf 1187857) (lf 8523800679) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497320592) (lf 3359103) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 99135754491495030974873608) (lf 106993846205060452603936802)) (node (node (lf 10805813403) (lf 8389533761) (lf 10805813403) (lf 10805813403)) (node (lf 12953526453) (lf 13422960712) (lf 12953526453) (lf 12953526453)) (lf 1695823) (lf 66527500755045)) (node (node (lf 6641602578041397330052) (lf 3506473) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100906021037) (lf 139650862661696) (lf 139100906021037) (lf 139100906021037)) (lf 121510330785941) (lf 131407411765419)) (node (node (lf 129205167022243) (lf 3539285) (lf 129205167022243) (lf 129205167022243)) (lf 5570601027) (lf 68725718605901) (lf 132507192090831))))) (node (node (node (node (node (lf 1204357) (lf 140203907735759) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 3490135) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 12839492372788972978204)) (node (node (lf 1187977) (lf 2040055) (lf 1187977) (lf 1187977)) (node (lf 3959840803) (lf 3309953) (lf 3959840803) (lf 3959840803)) (lf 119310502125765) (lf 15772475619)) (node (node (lf 12684894365) (lf 3195139) (lf 12684894365) (lf 12684894365)) (node (lf 16711622825) (lf 15301640209) (lf 16711622825) (lf 16711622825)) (lf 5302214727) (lf 62129454243881)) (node (node (lf 1368103) (lf 3260715) (lf 1368103) (lf 1368103)) (node (lf 139101174472877) (lf 128656283091016) (lf 139101174472877) (lf 139101174472877)) (lf 990910679573217476) (lf 1062978719843958954))) (node (node (node (lf 1220741) (lf 7584211053) (lf 1220741) (lf 1220741)) (node (lf 15906218149) (lf 3424613) (lf 15906218149) (lf 15906218149)) (lf 55530505183301) (lf 139103053717709)) (node (node (lf 117108525670547) (lf 8389615707) (lf 117108525670547) (lf 117108525670547)) (node (lf 33538661834773) (lf 13422862408) (lf 33538661834773) (lf 33538661834773)) (lf 1663051) (lf 13134568226422339960868)) (node (node (lf 10805829789) (lf 3178761) (lf 10805829789) (lf 10805829789)) (node (lf 94905178124558541550665754) (lf 105564391079976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 62127843434569) (lf 128108608659657)) (node (node (lf 8486285992611741450374) (lf 3391803) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575611) (lf 131956025983066) (lf 12953575611) (lf 12953575611)) (lf 991321) (lf 68726792429613))) (node (node (node (lf 630789) (lf 1085498367919587536) (lf 630789) (lf 630789)) (node (lf 12819243183) (lf 3285391) (lf 12819243183) (lf 12819243183)) (lf 8412634141899923931268) (lf 1144036915530023070)) (node (node (lf 50031738724379) (lf 16980345020) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163571348) (lf 16912523388) (lf 846777897163571348) (lf 846777897163571348)) (lf 129207314768067) (lf 57731273482279)) (node (node (lf 15235063971) (lf 3424537) (lf 15235063971) (lf 15235063971)) (node (lf 855787295844155546) (lf 125356405981236) (lf 855787295844155546) (lf 855787295844155546)) (lf 696403) (lf 132506789159081)) (node (node (lf 128104447402149) (lf 3227973) (lf 128104447402149) (lf 128104447402149)) (node (lf 9371810785588751483038) (lf 136355146301546) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 52232909905947) (lf 139104396091597))) (node (node (node (lf 148439304618000) (lf 2023651) (lf 148439304618000) (lf 148439304618000)) (node (lf 106114751783085) (lf 3473785) (lf 106114751783085) (lf 106114751783085)) (lf 127007486173379) (lf 120960776274080)) (node (node (lf 1286173) (lf 140203706269886) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 16912539772) (lf 1515577) (lf 1515577)) (lf 14027432139) (lf 131407143526599)) (node (node (lf 88255274378863047984037892) (lf 3178789) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570810925) (lf 138550948364346) (lf 68723570810925) (lf 68723570810925)) (lf 51132995624981) (lf 109412288176133265261609034)) (node (node (lf 58827831861283) (lf 3408207) (lf 58827831861283) (lf 58827831861283)) (lf 106115557105825) (lf 122610245001371) (lf 62129856897071)))) (node (node (node (node (lf 1335431) (lf 131407411994799) (lf 1335431) (lf 1335431)) (node (lf 7315267629) (lf 3473755) (lf 7315267629) (lf 7315267629)) (lf 14161600707) (lf 16980353243)) (node (node (lf 10403094675) (lf 2039929) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 1187845) (lf 12148170915) (lf 12148170915)) (lf 119310502125705) (lf 15772442787)) (node (node (lf 14832607389) (lf 3260675) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184553) (lf 15704342545) (lf 136902151184553) (lf 136902151184553)) (lf 14027448523) (lf 66528037642341)) (node (node (lf 1324114368224616482) (lf 3178801) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 7084401006900703232156) (lf 139651399532616) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 990910679573102740) (lf 68727060930667))) (node (node (node (lf 1368199) (lf 62129722499121) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 3359079) (lf 3288719403) (lf 3288719403)) (lf 97926681079912863791333380) (lf 6376087631)) (node (node (lf 954848892909928580) (lf 8523833403) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11363464596172608782372) (lf 14630821978) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12175256455500821782594) (lf 130307497681093)) (node (node (lf 1335331) (lf 3195149) (lf 1335331) (lf 1335331)) (node (lf 105016045559987) (lf 125355600674856) (lf 105016045559987) (lf 105016045559987)) (lf 114912858317001) (lf 132506789404841)) (node (node (lf 57727649128487) (lf 3522875) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953575599) (lf 126459138850916) (lf 12953575599) (lf 12953575599)) (lf 8120901705) (lf 132507057873125))) (node (node (node (lf 1417361) (lf 1085498367650955440) (lf 1417361) (lf 1417361)) (node (lf 16040452267) (lf 3457393) (lf 16040452267) (lf 16040452267)) (lf 1630279) (lf 14967054545)) (node (node (lf 102815008792731) (lf 2089087) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819308723) (lf 11275395112) (lf 12819308723) (lf 12819308723)) (lf 1053962173263995074) (lf 108203214782563847118798918)) (node (node (lf 12013887651) (lf 3162395) (lf 12013887651) (lf 12013887651)) (node (lf 35738222026805) (lf 136351522422836) (lf 35738222026805) (lf 35738222026805)) (lf 680003) (lf 8855486620552901755048)) (node (node (lf 128104984289445) (lf 3375433) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738221944865) (lf 138554572243056) (lf 35738221944865) (lf 35738221944865)) (lf 104576584825608357357961242) (lf 9298240007368016167116))) (node (node (node (lf 1302663) (lf 1859763) (lf 1302663) (lf 1302663)) (node (lf 132504104607919) (lf 3219847) (lf 132504104607919) (lf 132504104607919)) (lf 1035941177349128326) (lf 6778806339)) (node (node (lf 6241361947) (lf 8523849841) (lf 6241361947) (lf 6241361947)) (node (lf 3825639465) (lf 12080021521) (lf 3825639465) (lf 3825639465)) (lf 14027432133) (lf 9076870068535266394278)) (node (node (lf 99517413499043) (lf 3211559) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557187765) (lf 119859653066816) (lf 106115557187765) (lf 106115557187765)) (lf 12544200349672429731908) (lf 109412288167125515646877738)) (node (node (lf 129204361732267) (lf 3211601) (lf 129204361732267) (lf 129204361732267)) (lf 869299194305118368) (lf 999920078253801626) (lf 69826438324303)))) (node (node (node (node (lf 1597603) (lf 140203773452463) (lf 1597603) (lf 1597603)) (node (lf 11879686315) (lf 3277149) (lf 11879686315) (lf 11879686315)) (lf 8338874188302428700867) (lf 121510733455517)) (node (node (lf 14161240211) (lf 136904835801273) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 11275378728) (lf 1466515) (lf 1466515)) (lf 128107668906181) (lf 59930162520101)) (node (node (lf 14966595743) (lf 3326211) (lf 14966595743) (lf 14966595743)) (node (lf 33539064487979) (lf 16643981329) (lf 33539064487979) (lf 33539064487979)) (lf 13893198023) (lf 66527500738601)) (node (node (lf 127004935774371) (lf 3195187) (lf 127004935774371) (lf 127004935774371)) (node (lf 9298010295745849426076) (lf 128657088397396) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 974919) (lf 59930565189709))) (node (node (node (lf 9740205152083120300036) (lf 132507192107185) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3154468903) (lf 3506535) (lf 3154468903) (lf 3154468903)) (lf 117111747289283) (lf 1576329145188302926)) (node (node (lf 466965) (lf 2072701) (lf 466965) (lf 466965)) (node (lf 11363464596172608667668) (lf 15436128358) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416455883) (lf 130307497435301)) (node (node (lf 2886000675) (lf 3326221) (lf 2886000675) (lf 2886000675)) (node (lf 103916399648923) (lf 136350717116456) (lf 103916399648923) (lf 103916399648923)) (lf 132505178595529) (lf 136905372803301)) (node (node (lf 89462576903014139050622984) (lf 3162431) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 140200686117023) (lf 138553766936676) (lf 140200686117023) (lf 140200686117023)) (lf 16711885001) (lf 139104127639781))) (node (node (node (lf 1679493) (lf 974899) (lf 1679493) (lf 1679493)) (node (lf 8781505959783715651750) (lf 3424627) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630151028807) (lf 14832836769)) (node (node (lf 120409073885339) (lf 115457101795695841518534718) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819259559) (lf 13422878792) (lf 12819259559) (lf 12819259559)) (lf 6241755211) (lf 108203214782563847118569510)) (node (node (lf 29139809902627) (lf 3522845) (lf 29139809902627) (lf 29139809902627)) (node (lf 33539064504365) (lf 109963645616186) (lf 33539064504365) (lf 33539064504365)) (lf 14295916691) (lf 1925227)) (node (node (lf 8560118009301034123428) (lf 3539273) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691421881) (lf 139654889193596) (lf 106115691421881) (lf 106115691421881)) (lf 122610379350227) (lf 9298226494919463764140))) (node (node (node (lf 1695903) (lf 8523817079) (lf 1695903) (lf 1695903)) (node (lf 132504104607913) (lf 3441021) (lf 132504104607913) (lf 132504104607913)) (lf 57729259987013) (lf 6913024035)) (node (node (lf 6241361941) (lf 8523751489) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023593) (lf 12885426193) (lf 66524816023593) (lf 66524816023593)) (lf 15906480325) (lf 9076870067985174806694)) (node (node (lf 125905692598437) (lf 3408169) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399665325) (lf 131954281152576) (lf 103916399665325) (lf 103916399665325)) (lf 12544200349672429617172) (lf 131407546245291)) (node (node (lf 102816082649251) (lf 3424597) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 51133398294605) (lf 110621361578709332299202606)))) (node (node (node (node (lf 172037) (lf 9372026984762365821102) (lf 172037) (lf 172037)) (node (lf 11879686309) (lf 3514795) (lf 11879686309) (lf 11879686309)) (lf 46734412128323) (lf 16980353237)) (node (node (lf 5704491029) (lf 1121531562716496056) (lf 5704491029) (lf 5704491029)) (node (lf 33538930286643) (lf 12483338298) (lf 33538930286643) (lf 33538930286643)) (lf 8560226109437932765320) (lf 13134568226422340206660)) (node (node (lf 999903581619609754) (lf 3482023) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 34638576050203) (lf 17046683665) (lf 34638576050203) (lf 34638576050203)) (lf 16040714439) (lf 62129453998121)) (node (node (lf 11745419427) (lf 3473717) (lf 11745419427) (lf 11745419427)) (node (lf 69823350956091) (lf 139652204838996) (lf 69823350956091) (lf 69823350956091)) (lf 8120901717) (lf 68727060930661))) (node (node (node (lf 368657) (lf 132507057856721) (lf 368657) (lf 368657)) (node (lf 7449468967) (lf 3441003) (lf 7449468967) (lf 7449468967)) (lf 125907840344261) (lf 17114587343)) (node (node (lf 466953) (lf 14020088513050138345532) (lf 466953) (lf 466953)) (node (lf 103916265447589) (lf 16107217008) (lf 103916265447589) (lf 103916265447589)) (lf 129207314784459) (lf 1062975421309026468)) (node (node (lf 87650737709102135901454371) (lf 3260687) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105015911211163) (lf 105565196386356) (lf 105015911211163) (lf 105015911211163)) (lf 16174948557) (lf 136904835899561)) (node (node (lf 89464347826477860678582280) (lf 3473729) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200551866543) (lf 136354877866086) (lf 140200551866543) (lf 140200551866543)) (lf 52233044189211) (lf 139104127639725))) (node (node (node (lf 918828892453732484) (lf 811091) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 35737416605737) (lf 3252619) (lf 35737416605737) (lf 35737416605737)) (lf 12027736546106405347394) (lf 999920078052524192)) (node (node (lf 120409073868947) (lf 140203773386943) (lf 120409073868947) (lf 120409073868947)) (node (lf 135252682408114) (lf 15436144742) (lf 135252682408114) (lf 135252682408114)) (lf 7315529805) (lf 135805726957799)) (node (node (lf 55528357437477) (lf 3277089) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570860061) (lf 126456320278586) (lf 68723570860061) (lf 68723570860061)) (lf 1744981) (lf 59930565173291)) (node (node (lf 8560118009301034107016) (lf 3260747) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389089) (lf 121510733439131) (lf 69826572574827))) (node (node (node (lf 139273) (lf 1040503) (lf 139273) (lf 139273)) (node (lf 8855301943827497287824) (lf 3383707) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 99135754527523827993837576) (lf 15504023779)) (node (node (lf 10537361557) (lf 8121098305) (lf 10537361557) (lf 10537361557)) (node (lf 12416622761) (lf 14227767313) (lf 12416622761) (lf 12416622761)) (lf 5436465227) (lf 57731273498697)) (node (node (lf 8412490009117514285188) (lf 3522857) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100906021021) (lf 116561655005256) (lf 139100906021021) (lf 139100906021021)) (lf 121510599237829) (lf 129207851638955)) (node (node (lf 837765199746654370) (lf 3359063) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644342851) (lf 68725718605853) (lf 132507192090799))))))
set_option maxRecDepth 524288 in
private def p2462924 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x321e4e983cb94a2299a0d7c187017a02ec0118021003e06bc1e586f919762b044438c7d15323264643885b10ba326c1594c8789fa061c63e8a99110e04840628a8f00862a34010801f0036321c54e80c90526254417082e512120c141cd83bd12762a845648067047e32f453e892513320adc1a68365158a311e4638349118a189427c8c46997b21fc46b862d0c6223dc4788aad157a2b1430785390cc5321e63e8a99194a0a0c4cc89a1124a24844d289fb195a2a841a78c87064932b64438c76993331f454c88870046007c6568ca115422a741a78ca5050626644d08925124226944fd8c87064a216c64c4c87910e008c00f839b073e2b2447288990c7616cc5568c87155132ee37c8187151e2a2438e870b0e2e1c8455e8ab515622a94446867f0de61bbc23184651002201403d8ac919720b941d888f5154132e6544801b196f0a5c14a8018996b2a340008067032224f4659ca5f12e131de182889a879706bc0c380bd0176008400f801d18ee2b044438c7d15320f2c0e089771236266c6528a9d05260b841828cb195420f461e882b6994b31f454c8ca38042007c647c28305650f2e0c38043151a00041188c8f10a632940c883cb00ce24ec4848951019222d40654c8f830e328c1188c7d1532010c010801f0002323c42b8881056606444cc896f124a24244d28951019232741924c8f830e328c1188c7d1532010c5468001194a06441e58067127624244a880c9050632746478325195f24944d24ca3910e328a1e5cc7d1532221c27e8cad15420f3c6508a9d05060f2c647885910b624944ff8a2f191932861498c8b05c90f2e27e8cad15420f3c1e58c7d15320a0c6478a7f19413296443804312de24244a880c9019622d46524cad910e2a3c544830505c60ec41d7807a98ef02f405d8021003a21ec63b81c1195325ec48f86ca99172a3c54483bb077201ea63bc231017a02ec5468c8b00ce31dc49c4c8b99160f4c43d8ca9124a29844484cab85160bf41704ca980862a344ff8c910196253c48289590249322e1188c8a994f0c1444e4ca5830e31f454c8283193a323c4928ca119470e6c1e582e3060a2a8264ec25902423272650c259024226941928c9d869a0f3c550830507e9261e39288988d97299c448432394d20c7e23f831b92422752156c7b7118906be0c380bd0176008400f8237130e0c8418d8323035e0c7c64e86f90d8e1c3438586cd0d962a94560888718fa2a641568999124a27fc5298ca10b2a2192650c5990a8e2aa464fc5b5113132764c3831b064202f405d8021003e00740e0897712f6246c48f899b14ce0ab454c8c7d1582325643c8890991b11742cc850b0d9d0c7e0d78237130e0c8c18d8321063e061c05e80bb00862a340118021003e000455a8191111a25bc4b88909121a254449e80cb00ce18bc2a68c8d0df232545608c7d15320ab464dc9a1124227ec64cc5731552325e2d98898992b1be443d871d0e2e2af4558867f0dde1bcc3ed8801089e2b242cc88d7140629945414c8d8042007c00e81c112ee25ec48d891f1336299c1568a9918fa2b0463fc87b1121260e185889a835f08dc4c3832306360c840c380bd017601140218a8d000206bc63f80cb0a9a32344408c8f124a27fc5298c9100ce24ec484898303d619cc4324c93954a116423f4c9191021534317845d0b31323e010801f133229841568a9918fa22445604c8d846e322e000819118ee25b2644c599089e1bcc3348864990f15242b94c859002213a641c021003e0ab44488c37986e266a63ac023003a31d2640c38507e931fe4a78c77920a31da63ec28b110e0c041704c7b870a2b1263cc385118931de4ac8043151a0f4c0924c7588fe14042414987808a010c00080c903d22554523898698e70a0c1ad82ae98e32664637ca7f145d31b621486a298d719ac3504c698702017a633c8b10a92219261fc4eb187d319611781e898c71af435d84f70f8a017a630c6bd0d7613dc2224c4f8a3e313a62fc1fd0f113176336878d0ed1316e12a880300f531663fc878898af27d451285730d46026c0aa82ca98ab22144394c538cda1e543b34c5194fe28ea627c25500f5313644188e0989719b43b84c4989da311e10e805e988b07dc1a54c4389da17c2620ca2f14fe25d261fc4ed118530f634288729877201c4704c39944a30de53a8a62986b294451a4be397c60012619c09b0ae130c61a2811d0bd930be06f85ec985b108c34f4c2b923e28a2614c429184f16742b74c19983227fa60ac15b1829309627c878098470d1443588e298431914321807a983f22243438872983b241c0024c1b923627d42b84c19924a27ca60bc0a105613056002816317f1304e2ad85590031304630c805e981f0dfc5f64c0d8f061e2411484ed00bd302e44188e49813204c408807a980f24ec497c04b121224ba602c7dd0da1300e48289030009300634684c70f0d2ffe346868f00312ff60518bfb800a2fe6025890314da24b25fbc70f0d412fc65f8893897eb220c4714bf393b22fc653689ec97df249422c8a2f0d9d2fb63df87bd00bd2fae26286430bd52fa6146836f06892f9e437886b17b52f9644086ce97c7019c4838a6f12752f8649d806697bf247453b4bdd8816101c3c04bdb833a1bca5eccbd9176a2efc37d8bcc97b32f645d7870317652f6637e870f1779) (ReplayFast.packedGroup 6 0xa2c17e83f5058a0b8410f8141038605fc13d81a70f8214e43918c5b108d000e5508021003e000c560830519720fbc54c834d19f60ada001c003158a21ec654804791da2b22001c87b0a9a2a840238043151a008400f88b719c22a641418c8b05660c544cc89a11906249449089ff141227ec67b8609000618c41d085cd0b32141c0334003916e21ec0018ac9074a240444588e500ca1c0c38d862d08be1662670c38505fa0fba645c87b0a9a32a456486311916223455a823d152a23cc1818abd04ee0fca645c87b0042007c1e586c595320a0c15989991336249448d89ff14a629f4531859910ca235c448844f0cd21b143ed86f90dda2ad21e9c001017a02ec09080c507a6322c5608ced19c1322e6828d0119de322c5644d0590ba008400f8cb91532340e67d82b299db33b4680cac51152228c54e83bd159133b65478a8919da322e45788ad11562a745568ab91916183c31c84c50bdd33865478a8911fe23d455e8ac91116238c67088e51012190403d4cff836e2a5267ec37b0689302614982de87a7000405e80bb018a008400f8c0915820f4c5628cf5153233ec1b282b699f7221c010801d1336268448d892112ee27ec67b8aa90b66227444c83070df233e60de8a9499ef008c00f8cc487a7008400f83d319ea2a6415982b705020a0c1a68a9d188f2a3c00d8c4699eb221c0118021003e007463e8301113a226c2d985b70df22aa455285470ae627d448d897713a206f4679c47f152a11640ce8ab499df221c5478a890046007c1e183c500f618fc61d88e1157a20544088515156a2ae43328663110219cc2d985b70bea2aa4552857708b21c144fd86d5124228da604cc09151e2a2447a8ced9592222c1e18ceb878a338403d4ce9900e338e29c884c99c318fc61d88ff1579332e221805e9813031405d80bd0002302456488f5158232e454c8021003e0f4c15b82b3069a0d3c140834515390f4e4438023003e268449089fb07a62a54183889d0b662aa4662c5470ae50f4e4cd891b12ee008400e83d3036d32e6443828b06020b7a652c99f037a328648f897a981332e4560888b151e2a2447288e30c7618fc3208aad00f630242a6881704a62ae455a82e5194222043398281153a329465fc865133229fc5294cb990f632a64458a8f15122394471863f0c8201ec40b825310122ad41728abd047a1c0c1408ce11529322621b858693bf1f3402f49518e662436187889a90a72a946628ab08d9b2004471423d90f21c2c11e45c98c4e230a2caca7514e50f2e14582fd05bd08f6010801d195206f20d7c3cb12f5063e13b83f4800302f405d81af152a32e437c823d0b2a243437c8a95151e006c0008867111a222c55a8ac90e061bf43848ce88003217442d88530df22a540c380430046008400f800119be2a6415989991342249449089ff13f615cc55485c90b32113c366818f156a25bc37989090d0e254455c88b301911726062862d0b922ab4488c55319c508f654a81870086000411e818d12de24244a880c912220e6c435888b05b62b24181839f154124461cd82e306060f345504595817602f40d78cb90df22a542ca890d95821b2618386c7910e226a2cac0bb017a06bc65c86f9152a061c2ca82810d8e22344458ab515921c0c37e8abd19d62ac2363c281030e337c17282e115320c0c1418aa1153a0ef447a8ac88b2b02ec05e81af19721be454a818702421654435888d11162ad456487030dfa2af455888f515420c0c13b82db19960e9c54c8a9d121a0d341fa459590f61be454a818700862a34010801f0002337c54c82b3133224944d289ff1476294c53e8595031e2ad44b6896f120a24244ac89510192032c2a68c890c5e32d40928237069e0c922cac87b151e2a2402380430006000436386c90e06219455e854d0b2a2ab406588d712a225545648909122225bc4ef818d00ca08b411b84af18421dc447087fb157132e654a8187024203145478a890042007c65f8ac1060e221c63e82e105c62a641408871052632e41cd8a9d19da0adc4cd891b13a233bc55a890d115e22cc45a8ac915722ab41e18c2119e3131c2f94cef9972008c00e873317ce113c231847f154933b6547801b069a0d6c1a78ac51542231446383f509f209c44b8c62500bd24360218a8d0042007c00082b7133224944d289ff064a08dc0c6896f12e224244868951127a032c6488066997f2a540c38cb190f633844488a631236266c4308cbf15620a04658888b159223cc55e873b19d723d4550830304ee0b6c66583a715320a0c54e4ce38c1617b2658c2810042007c66f82e115320c0c6584ce18042007c6718ab5111a337c6708a989347248c4d14ce3951e006c6718cc715322ac414582ff19be05e4164886711160b14564810b11e62af439d8c6299d322bc45188ad157a2ac45528a9d158a2ab43e086bb0d7205dc21f805f0c360dfc4654ce78f822142672c38700bd338e010801f10f233864488a6314ea266c1594cdf85160bfc1704cdd8ae6336e49089fa99b31a8c66bc57319ab28a452889f899a727ec668ca1f1341333e53a89f4999b30ac4cf4ccb861205e40eb4cc994fe29f2663c66b197d3316544801b02f20b144378291051e1af421a801899871b3c660cc6f14c132fe01180210d4632f661c8890997729945264c9b88ae1b3a64cc66b0d45)) (q (ReplayFast.packedGroup 6 0x247c4908a2913420adc159834d06ca0d3c1408861158a311e54e8a8f0046008400d8c47118a231c081878b09f2017c35287cd156131d62d98aa8879f221c63a83cf194d27564d182b6879f04844438ce71532008c010801f003a227444c8d03060e1be45528a95079e07044bb897d123624844cd89f513aa0adc24183650a4a2b1433385f50c3e15dc55443cf8df2008400f83cf04c20adc55e899f0e561cdc48f8ab5156228a45ef4c75910e31d4653cca7154131d600e801f0186252448f89d312f6221c0118021113a226468183070df22a9454a8c7508fe06f40e0825d08b232d2683c86f0f0533e648f8a290d49331e180889e98b7037c1a54a6b8f86017a4bfc385118d25e653581bd1247248c4bf41c994ca25e2023ccd718d9000600080c10392011c5604bdf8046008464c406588821ae2023ca8f00362f7c550804705ce0bec1798a9515320a2c032888b159223cc4768abd158a09dc1c288c5058e0fd43e387c9020a017a032c28b151e2a2400d83cb19be0ebc1d983b1159201ec47988ed157a2b1413b838500ca14e4162812b038e05d402f894f8f8e2142429c7c310a1011e5ef8aa1018a007c00e80c3128a252448d891f133625ec4298a9518b62a646518cf9153a0d344a78d07008d316e43d8c5b111a222c55a8ac90e1623cc66388ed157a2ac456283850f82231262dc2fd05162a3c5448021003a0f2c17083af0762061c03d81bd036e1be4385871d04b22ad455e853918b6213a429c01d003e030c4a5892114d2251448d899b0042214c54c8ca319f20acc54e834d050234861d3834490a70c0c547801b10a6222c56488f311da2af45628277070a0fd4462812b18f71f1c50a4853860621ec1e58cdf11220ecc0ce8ac9156a23b463d88529a27222c1d983ca97bf21ec0628021003e007417c80c3128a25244a5891b123e24844cd897b14d223d456488911a262a545ef8a9911f6328c67c82b3158a2a741a68281188d344e37c888b0042007438587210e3a1c5c55a8aa5157a2ac4400867f0dde061c0db825919d715044274bdf8516222c5478a8919be0bfc0cc8ceb05bd0c665ef899c8393221c00080c103920b9c18c8ac91a3e2a841d98d0919720b8c4928a99145e0bbc44d8a950e66344c4408ab49a3f0b9c4438023003a0bac17a8a99152a31f40ce889b156a1be43a48881154a344c22c831f863e28da68acbdf13ed0c6600080c103920b9c4438319154234244928a2f1a2a2a641778a951a3b21fc44d89510df21d243a2873f156a2a9455e8ab108b2346e3f18d198cd61b3a68ac87f110e006c1458c7d1972339c1d7889b1a26345455a87250e56068c55e88ef158a0e941c28657058a233468bc22702fd3456544801b0d86069c0098141058a0b241c185b3015d344e37c8187033a1d2439f8ab5154a2ac4688c4591a1f19ac36a4d0985ce221c4e78d0915320bbc54a8d0d9a0a226a684ca23139e25d44438023004200741458c7d1972339c0c383af11361be46828a950376324c55a87310e4a1cac5528ab1157a120c41786a699272a24011801d00361b0c0d3801302820b141648383015e16d46494d058df2008c00e89510e92324c55a431985ce221c17a8a9511361d1447b8abc8393221c010801f003a030c4a4891f12f6274c6548a9919f20d3418c8ac91a122a8418283b307da0b8c12c81870392226a18cc01d003e030c4a4891f12f6274c6548a9919f2251448d899b110e00846828aa1060a342c54e83190565342e1d38c0899e706743774ca9910e008c010801d18fa0c040c3889b0df232a40de8cf315493426062834d1a0e2a741a78cf51531341e14983bd0689341606288f1158a341454e8cf515320d3c67c4cf598fa061c67a4d058526311c1a6837b19f22a62060c59b0b4e16940608ac1154a340e44380230042007444e8899060e0c1437c87430e621cf454a8aa1157a2ad455882610cd607043518d01950e25da67fc51f109d33ee40a88e090a71be438486fd10a533e6010801f003a030c15b8c83128933be128807a99db1cac44c4ce786022272658c18718f9253e02280430192253c48289b106d932a6010801d0df21d2467c4c8b86162272641ca75133530864e88a8794ea289250ac7c900bd272e06189b794d2258650f894a92031fa436c43d38c3a02f621e8586817729b44a74003851a0d12000c0c5017602f400083d31542000c48083b3074e245656488af153924065478a8912022b1445388a911462ab454e8ac905260d2c44588e505ca092c6104901951e2a2411e8a9d115e22cc45a8ac915722ab444588e311ca204c610423d852608f2362c0230042007467b889b113a2aa437c85b5037a2a9454a847f08b2254455a46098f3e1bec63543a5910e0c1444d8a8f00360e141458c7d058a0fd40a081c7043e09ec39b817e8393072467f43158e56069a11ec3750689000e550812100862a34092895912b625844828909122a24e44a789b71396285454380c90196153400183b3159218c411e8ac1062a2b140108cfb19ea31cc54c4315910e008400f806515320a0c681423d87662b2411e88ed158908f61d98ac9151e2a241d783b100f6048418a888d05b22ad411e8a9511e632c455e86f90dfa09dc29c8ce715610c561d98ac910fe0e6c010801f0d8a01965478a89075e0ec403d801b070a) (ReplayFast.packedGroup 6 0x22c04482ed1ada2be26d6cb1910f22bf44fa8d7b0cda166c1738bef97de32526d4c09d056135ee0aa859b0116021c37c86fd0dfe1a6c0ef8b1915fa0c342da8af1160233160508cc48da728940aa8b110cda1a7c6d48b190da635ec1798af09af70b9c045808905160b1417c8af907e60e141d98d7b163936ae17c8af88da7166c588866d02aa10643698afd1b522c6464a8a61124a28bc43c841d1b5636b46d7c4590da936b63f6813103522a3c0c6896f183b242460e4dab90f224626d4c08b010e1d146d3c30703bd1b4e2cd808d0116021c3a3884f03b2127c0ef87db030e113c17386d3145e24945308c95060e2c626d2c3bd05c9368e1768283069e0aba6d0c28315e9367e0aa878b18d5367647a8af89b371be43878b151b363216046808b1909366e47a8b209b33028415b4d97900223fc58a4d95900221326c9c92d009536461d988e29b1f023404586f90e1e35da6c6c2e7182d362e31686629b132bb46ab8b0c9b0f151c05085709b0b1c546c1c4290d3d360638880a11aff335c34f4d7d8b3215cc2278419093d35ee4768b209af311642cc4d719ae229a26bbc851162935d637c808b161234ec6b9c70f162935c666d85709adf2c846b6c3b307e535ae045808911f62be445f88ed069a0d6c59083f1075a2bd25f7cbef14c135a624f8afc9acf10a434f8cd50add177643984131a8e17744614d6583c6079c2e785cd018e12b42548bfa9ac721540b08d5f1ac333343504d5f90ae02840b082ef0565276653689d88727101c274844a87230e4c02c83909abb154c2f645c99ab633943e385c89ab7231c462862918f53566335866d177e1fe45e348538a7e214a6abc3031aab06740ee4ce5871233926a9c4f309de1ae26a8c80503421bba6a7c30305b9352e6a58d4d8c461f2c4614d4b93be352646188c50c4a33926a3cc3f0991351627c805f0c4a1f5a6a1c4f50889350627a844a9a5734ac6a08b290e262e0a6a0c71f0e222cba69fc805109d347668e8acf166a2ca403d8705102a2cc268ecd3f0e3e1c345718d1d177934fe56b8b8900f61c1c40a8b849a7b20045864d3b809e014404687d710a134ae6958bb29a6b34c43e587cd1a6934e633f86bc9a6f34c43e487c71a6b304402f8d338712231a698c8c3118a0e1c6084d2f85de34b601a80c29a572e2438c8b349a53349c5c287191661349e37f87011651304630d8c109477146c287884e8b8b22fc53889251476294c3b385c510c934961d988e49a470e141634d1f88ca1bb268ec81500f5345e14582de942b042427c8a149a1b09dc1f64d098b3e33da682c26d109d33e64288249108d33d652889d2996b2ae43ca8ab09953333c5314ca7844a017a18fc31f0d9d328e6678576993b288c3f1892514fa235a649c3b305bd311e37c873d0e62010a5efc925145e1b52544c7fb189926e65328a0293671b5462081bc933730642cc493f94fe27fa466c261038114c66378a22808714c455a400180022b0402182f305f22a645508d13119a2b22298cbdf1561030647f88fb0a61010e0008ac10182008400f804310d6222c564899b153223cc4768abd158a324c5548cf713f227ec48f89211452268415982b7194621841a68c468747019c1d1893f148e26e24cdc0010086222c5648ac1119b23cc4768531957a233456243d18a4a198a021c001158221ec0608a8f15120f44550804315920ecc298889111ca238c320863f00f6202440b8abd0e062ad2298c3b307962a64010801f003a298c5338a691236247c490899b12f6252c15982b701860a041a6812105be0b941818187152a06dc12c83f0808b14c427d4043808a010c5468021003e007447988ed157a2b144668a9919262aa467b89f513f6246c49089451342030c15b8ca3024a0db44ad8a6f1365324e6498ac487a3000456080c10042007c00e88fb11fe2b1455e88cd1532324c5548cf713ea27ec48d8921128a26841e880c29927233454c80230042007c30f88c711860d343c587c10f620adc5588ab9133e19b467c48cd951e006c46686230c4a017c647c7c918eb0e2c46248cd951e006c46388c3071a0e2c466494390f619cc381891988b21b3a48ac68110e5063e184818e919b1f1c02f43cf851a0dbc16243a580ce24644a140018182221c00083a515320f3c17382eb05de233455043cf874a2a6442e8021003e0acc1e789a1124227ec67b8c74874b221c65c830119ea347c5508d0b07662452000c887018200041738d1f15420e9454c82ef119b2a540118021113634144a886f90e7e274455a8ab1123619ac51286a2874b000417380c1110e347c5508d09124a2694517801b197231f4145889b075e0ecc5648d1d191e2b141c283a5058a195c0a088cd0d66345a647c00105ce03044438d1f1542342449289a50b662aa45178cb907662b2468e889b0df20ebc1458c7d19ee27d448d89d1191d2696443889c92930d6c19346c5945e29fc4e74001803a007c0608001079e329c5508305110e342c54e89490186324c54c8305110e342c54e828311361be4010801f003a0acc4cc899b1342249448d8921134a25dc4e889fb0d8a34340c38a9505c607041cd8c9d064d324e0608cf4991f324c55a872b11de2af24a4c021003e25144a4891b123e266c4bd89d31952323c54c4ca78042007c2d98aa919ea2a6467b89f913f6))) (q (q (ReplayFast.packedGroup 6 0x21c37c871703be2bb26c7cd850852335a483c69316220234045804d1526241c6c7878b0f1a2c5442888c311261cac2c080b3015e0af4009801501261a444394d8f813606d4588866d0da5345622c8cbb8fd21b3a483c09b036a2c443368b1d0f2a1b4e2cd85b70b662bf458085470852165e66b86a4836b2c44369891b128a25dc4de8a31120e2c642cb8d8f1baa06d218acd15117d06d6336815519762bb40b08af101732be45768ddb013605542cd806b159a013454982f505160b141a6888718fa0b7c0c3839b11361be40da80b9037e16cc13080af162a004c18a41b585ea030c0da83d49bb705546e34dd5920e2c646ea8dd786022bc26eac1611b370c1c5764d8f920e2c646c7830f06162bb40b08af09b1f241c58c86c71622055433686d3123628c44838b190b2e32ec576816115e21a4c045808900a2013c1fa83f3070a2c743eb8d8f0e562c541d988ef1641363e4838b19011a022c036806b1b1e2c5442683b31045363e34988250b6e1d3a65dc08b010e07540ef81870df21d143998b15180a2c322cbccbb120e2c64369891b13a205546cd8d8f15da165c6e04da7860224ea6cdcda715fa165c57687331b35369e3988d9b91022c322cbc59b0b662c0421480350b2e11fa6c7c08b010e369a65dc9071632055465d8db7162932ee37c808b010e1c4c6d38aec920f166c369891b1462298c4838af902aa21ec65d8b0d0dfa0be44484cbb9b36224417382f715da022c043819d03a9241e0aa8b11011602244838cbb15da363c43b8b21060635b26c7c66d0606022c044808703aa077c0c386f911220fd41c28af11b622c840ce8b0d1adf1fa43684cbb82c2315e5788385011602244a5c2fd07e9241e0aa8b110cda1a4c028804f163a1f5c43d890715da363c046808b010e224417388f903aa077c58a81870e5e213458687db0da1241e04580890e2e224417388ed1add1b4e3698aed02c22bc4483894b05fa2be24a5cb110da62bb465d8b1910f6315c483894b02c22bc416082b90b361c5c173889114c224944ff8a2502aa19b4046808900d62b340278a9311f62c741bd820311ea2c8430f85b10cc6230c57e862d0c761e2c582869f0a9a10642cc858d08b221b42ab8555161a00640d1815292971b4c576816115e205544a589d385160b2a4a5ccbb1632166c43d86d315da1c5c48382e7112229a4490894b14ce247c4e98c5702c22bc40ac815f144a2c443368a8f00fa026c17e8af91baa030c09185b115fa375c0028903120a24b402587971bb3109c34f4dd7883a114423f4dd58da62bb462b80351ba316c457e4bf98a9e300a483c6d315da05845788155120e24ee14582c4920f315c65d8b190da62bb45398b11069a37444838b1d114a24263ca88be920f166c43d871702aa058457882fb112229a4490894b14ce247c4e9897b02b22a3c03e838515f216c457e803505160b2404d8bf908b2114422a8b0d000a223448382e11212061c49d81bf04ba019a5fcc0350e2e166c23f848109b62fe26e8c6d315da05845788c5719762c6443d8717144a2c44336859b0bea373c1c28af905ee22445348921129637542fa816115e2055420c84e11ba2026c5fc4dd1859221c42c64dcf8d260234045808900a2013c58e87d711f623b447c8af916422c5433183f311be21325fcc2fb02c22bc40ac815f0b362a3c03e838515f216c457e8035083a030c002812317f1315e58889f50da62bb40af815902c22bc465d8a2516321c5c5808dc90cda151c14581550b362a3c03e806d00a201345498db50bea373c1658c57015e108c00a8093011e00142658903120a24b402585fb0be22c126dacdc91b6a15c42118dbe9b9f2c444fa8a250da62bb40af815902c22bc465d8b190e2e19b45808dc91b9e2c741c28af90bea37446eac69f1ba71e2c4614dd18bea05640af8a8f011a022403e8423000a240c482892d009617ec58288f50cc618ec5904dcf8b362c046e485470cda2a3c03e87950d3e108c6df85710c062fea6e6c6e105c9372e2a58bfa9b9319b43cb842b0d3d37160268a93058a0b3414880ae9b6b19b434f85770ade1e5c6e24cbb8da62bb40b08af114aa28944fa81551b6a0c0465d4dc58a9636fa65dc59b1b8a2c042da8afd0e3232ea6e3c28b059132ee588866d0d3e1e2c3ca878d163a2c544618db70c2a160458282c90a9a32ea6e2c547051615cc04d82c89aef0234045878b0f1a35da6e1c8fd162936d66da8dc18b6e2bf26dfca8f00fa36f604f8bfa9b6f21fc4408b21161a36b63958c8499770a04146886511662bd24a3ccbb128d1b4e0aa808b010e1b4c5868dad16321ccc6db4dbb811a022c3c588509b7319b43c6870f0d3d36b63698b0d02aa36b2603cc0700cd36b604580871b5a2c543978db7833a07626d6c69300a2013c41288f911fe23cc3e98b1d15f22c8444488c30c923492369ca55144a0554588866d0d26014402786d3162a1f4c3c686fb0d3e36b458c887911f223fc58e8af9118a230c1c283750c3e183c5788af516022c141418c669b5b36b457e8db5885236ce2d98b009b5b022c04387491b4d35ee3b8876909b212ba369c6c313ea0554588866d0b360234045808700da01ac6bd86d30f161e544268851163a1f6c41187450e8e2c6446288791b5a07540c386d1145e24945308c951b622bc41c28daa9b63) (ReplayFast.packedGroup 6 0x2c2458a803502c2233264cc6f9089e0234043845915fa1cf424e8b090832058464c4ce784c206fa34cc44f0939175e4438ce688ef17d4036806900a201342eb862b0c8e37ec3248e030d3211da4bdc93f14c111de58085a1160221a44388dfd05ce23142a3862d011a021c6e6856f1bbe106404d80a115e2382416581551c02238c7038a6114ce249448f89ff12f6166405a844f093a0b9417f8afd030e2bb423b81bc9c0f38247034e019c122314434862d11be382c4ff892514c20b9c0278a9319ce0bfc58c8aed02fe224438e87c116293736580886910e237f431689f3124a27fc6e688df1c1a382c0508e0915e137364fa891b14c627cc49289ff0116022447183f1068a2be457a8dcd1c0e2bc41a78e009b9b21ec4408b19161a373444c4e0d93f624844d089f3124a27fc173862d11be382c42b887b1c122c645788305077a0ac457c834f15e9382e43688691602151c046808700a22a4c2cc844f05a61bdc586845915fa127425186b10812112a6fec08d0116022444e83f516322be443d859f05f2365c6ef89f51236298c16f889111be1be447f884f1629365e04d80a1058e2bc234cc5d71c06014402686490c5601a403686471bf62c14438886d10d22c0431685f5118237f416f85a111c61f6c03685dd1b2e27fc49289f30d32361c57846999402246c50585a10a8e2a3c03e806b009e0dec15f8e0915ea07fc45a87871622359445a8a011236295451e89ff124a288c4f9856f08321afc584866d18ce1da414386990f3236d26cbc8e3069a01ac5668e0115e20e1457c8ce705ca0bfc58c8d97034d382643d83011631381e173806b159a339c17282ff16322bb40d388911002381638e8b149c0316842a380a11bbe334c7004e0380d2013404b80e29c030234043806b159a013c17382b110ae0a0c2cc8af5089e0b941a5820110162c340d384590396128c57e4dfd90d2023404588df109a2c54027804d1bfa2c6444e8ce707ae37fe1de838e9bfb23fc1d98af89bf7005c00985d70ab936de046808b0ff61ec44264d77962219b40da8d151aee1a845118925145e362c4418df30d260234045808700a22a4c6db8c85109e2c343ed86cf089e116457e85b5093e2c0422584090142102c5788df9851621ca6ddc59b011a02242db866315fa17d4214856e9b1734546f981b5162219b42cd808d01122c8445585b70b662bf458080a10a8e10a46368af1144628a4492891f14fa27e42b785f51b762c543ef8d8b1b6721fc6d94dbb90fe02340458089109e198c3ed862d1b67235c1cd8cb89a2b36ec6d98b2110fe06d4588866d0d26166c028804f0b6e16cc57e8b010a8e10a46368a231452249448f8a2f13f234542b787d31be317d44614dbb9b662c8458881b50cda2c743ca86a1144624945178dbb1b8323bc58a4db39b822c4433681b51b662c743ca86a11452247c4fc859b011a02242d98b010a8e10a42b785f50bf22c146f7c63b0cc536ee3a18def15f936ce0da8b110cda36ec350878d162a1d0c57e8c6d1b6536ee2cd8a23124a37e46db87430e562bf45868dbb0a8a151c2a68b011be22c126fcca29123e27e4349859b00a2013c3e988c30bea16dc2d98afd160210a46fbc5470add37ce2db8df29afb1f6c3674a038116021c1838d54923b151c046808714fa2a0c492891d13e6280c6be4df5889e127a6f9c90715f937c64418afd0da606d4349859b162201a4028804f009a2a4c6f887d70c2a16344638447080e102c00a85f110e60cdc0704df18cda02340458851109a1d1439587db15da2c3401a84590d9e28bc49289cf144611fc35084190f2a163430a8b1c920f2c442cd81b5120e36ca6e7c885113536ee22c88831b6e2c4433689ff145e1664367862d0fb623826c7c30515f135d618382e0920f19b42a384290ae627e448f8a290d4a36ec63646d3813606d4588866d0b36241c6e78d8f1aea1b4c58c4939861a226a482c9051272019a6f7c051009e1a4c3eb8b110cda02340458d3b109a36dc39587db1bdb24645864d75963a014402786930fae2c44336808d0116022447d88ed11f235d457c8b21162a1a841fa884d144a0b9c400891b161a298c64a492d809612bc4ec892c9bd330e43504d8f8d26241c6c78051009e013454988c5118e1f4c2c080b3015e004c00a8093052237a46f5c88b10e537a643386911002379e32488e09a2b1be43958d15161937960d18c7c9b1f2c440da8dcf0cda241c6c74de383461bda6f0c1a30de535a604680870df21c646b44d8f9b1e2c146eec60f118d363e046808900da01a42dd8d8f0b02191c3314d8f8b762c8404d86d3163221dc349859b011a0224043806d00d201440268a93160202bc2a480151b1e112c57e86470c62198c2fa857113e627e4492891f13fe28a42cc86a1089e375637c849e9ba3132c2f94dcf920e1e2c5888795118a2c72483c09b1622166c4838b191b9e1e2c3ca8b1d1ba20b0c1608dd51bba298c48d89f5118617d42c08b011bbf151c2b84dd19622373c3ca8b1d0f16013454980b30b02230a6ddc78d162a1be46dd4dcf920e2c641a6809b036a2c44336859b009a2a4c6e78af101660bcc15b899f123e28a435087151ba1373e1a68b110cda0b0c1608dd50d422894513891b123a298c53b8ddd1b9e2c742fa88a5117d37761c28af91bb70be463f4dd58116)) (q (ReplayFast.packedGroup 6 0x2be26cbc88311c21f6c6af8b0d1102116448d8d189abf20044058b15162206d43888a358f1a362205cc8e91632014402685b30c5616dc57e8b01160a15342cd85f501722c844568631146a2bc44de8b2110fe01ac03485f5110e0c04145889b1abe365c640c37b078e32e251ac87f0142377c6af89f313ea29fc53a89ff14fa25142cc844f08b2221c586889b0cfe280c18286ed15da2be43ed8d2f079a235a05cc8e9163235f405c49bd811602241858c808173014402688e9163216cc3158477110623942db8afd160202e41de8af48bbb004c00b855c81732be4441859b0bea0c4c2ee8ddf13ea27ec53a8a1f128a25dc4de89a101722bc4175834f144b0a0c15840b995f20c0444d86f90e6e1cfc58a8aed05ea098401a80b90381177623b888311c201ac027806d01360284578830105160b1c164889b118205cc39b87250d5a17740ff8787103923a65828477009a01442fa88e90c6218bc5908a25146a18aa6f6c73910a1362633686a0946b28d448e4c579b421c0c58a493d927a019a51ac7db160221ec447854d0b360234043807d151e16e46d58c5715f223fc7018b1514c6299c6db8da1100238cc53a8a5116222c344fa8a55146a15bc63386cf0da210641fc844f0272001424f890b0e8e297c576893d0316019a62bc08b010e37b458a8c570df21c0c38e8d8898af36ac43d808b0112315a6f6cdab10f6022c0448da118af35c4578838507660fc2512cb0511d218c4590859b08ee023404585b10c3e2bf458e8a2511f223ec58a8af918ae34f637c8d3c98af21ec4488a6714a228d41d988e70fb620047198dec923b222c47048e9960a23a459088ad1bfa21ec2cd85f511e623d44768b1515f22c7430f8b011c82247437c8e0111212476046808b0112214470b88c10fb60fc41cd88d7123a028462b4e41911e16e271fc7230d7137f64748b211bfa36ae17c82f318ae2be2474c08d011601340288dab11d21be471f8b1d0c5623e42d88b1515fa34f642787091a7938fe37c808b010e368458a88ff1c7b1c0c38e8db59b122be26d5c2e71ada36aa512cb1d11f637ec57c48e990f62c142a6859b08ee0134028889114c229fc4ff8599144a2c7431588f911f616c458a8af915fa1164586888910020ecc4744a258a9a166c43d889114c229fc4ff8599089e298c53a8a55147a282c4fa8a2508ee0234043807d151e17d430f8b010ade106471e8afd093e380457c888b11fe23844728b150fb61fec71983bd0e722c446338af5161222c46b282871b6a1e643b44e3d911e11c42dc4e3b9112238271cc725183330645844d25911634926d0c08d01161be46d04e378fb6213271ac7c1109938c600a80df1ba135f60458089076635ae18283f2924b0ef4471491f96221fec42644779afa2c7471884770c5a17d40458089009e013448f8b1911f623e457c8b150c161924582854d114e35b46b589251412173c06283b307e238bc17e83969c5f222c035804f0526238c1a587fb05ca05241004d6b85ce21ec046808b14c229c47178af11ad61e2c428884d0df21fec4488b110b461e5457e8739161138be173887b06122bb42d388910e4238bc57e4e3390021fec5868673162138ae3968739161a19ac584491f9c6211dc441891f1b8716cc44e491f9c62220c6be8b1d08ee16cc48f4d7d8c3e11da48fc899123e220458683050e56370c57c491f88ee226437c862d0c162c142a685d7060a0c1c5788af915da23f458a872b0e861cdc5868afd161211642d2866b0b3227fc5028925123e288c51a8d7d1c5538c623b806d00d2182c3234e2f811a021c37c8717094a11045844e2d874e2bd2715c08d0116226437c872b109a1cdc586878b1c362c22714c9230381389e3ee8e258ce61b3a711c293068538861a6878b1189387e2278d7c9c3b37cc4394e1b82c231aa70cc1610d45385e046808b109d3856046808b0e56213a709c725104138463c5869e9c1f02841594e0d950628ce5328a329c1705841578ccd18d935c62d680a11ae2224264cc6870f0111de036806908ee2c8432386490c1e326458e8e0991da2c62703c04f152605140be4d6d811602246b64df3802600543484d15940229d452a4c198df23452490c8810a8e11642148599183215ba48dc6f90df61c0444d8b1515da36dc1868df301422bc223bc4771602151c31685f5011a021c3248c9912422c6457c887b0b3e0be47018a6114c6249448d89ff13ea16646ef856f089e106424e8afd014211642148af1161a2c244458e05851619fc4394e0391ea23ec5908b1d10f6023404588910df223fc58a8da1909e214440087c1161a1bf458449219602326458c859f10f617d4045808900a201347008e030c7637ec31588911c0a2bc40508ddf13f624841d989a107e20d341ba8da10561381637c808d011602241c283f507e20c2446f8aed109e3812701c06d00d22c84323860f1bf938062cf808b0112298c48d89f51bbe028457882fd1a260fd459083851bfb23b458e4dfb811602241738d6c99332694580862d0bea32626afc5470e7a1c9457e8b0d0b3a11644cdc99b1bbd32662eb8af105ce151c2d080a11bbe27cc4fa89f913f6249448d891f124227fc4bb8a291342221c182830715f22bb444c8c990b3222046af8b0d0e4a2c226e6c161056d326637c8c99161a1cc4392872b15fa) (ReplayFast.packedGroup 6 0x22347024e1b8e02386a6a8c68b1aa136c61738db09d0f22144a842658106099262cc68718b10496040812484c7020c1314165804205920b3c02102cd10be011842e885b008c216452b810a14aa296c0850a5900de00e803698a722946294e0986160f3a6a1c3091d0d35060158d4294071ccc5014c6580563502237c03108dd11a6018846888d700c4235446d806211b2224c02b0891150e0468542815b009c05640b1804e02c2057c027015d09ee045827a84f3022c13c427f811609fa096c089025900e60168038807700b401d420984123192627c031189d111601584448167009c059427d811609f20c2c0290309069e01781a6889700ac22544478056111a226c02b0899060e014818282ff00a40bf4181805206020bec02902f9259e2748e08872700ac1c949038cd619d433b800502ce240c53689669d9b0a4c73b4ecb898a17aa764c4c50f0d3b1e1ba8ddc9cff0e9c73f4ec58b721972761c7b111893b062908513109d3afe424851510a13af62628687101a1e0275dc4c50a4529065288a409d7305dc0ef4eb78ef217c24ceca65133928f653a8a3c9d6b03f41f74eb39112238a758c11b06893abe29f8662942b231450a88c69d5b1ecc3da805e9d5708741004e2588b23892754c09d06d20ac2753c0f7056124d60258a1b12693a963188ea38a9a1662750c8710689196e32d88509d3f2124279884e9d3b04ac1f84e9b8cd62e4a683cd070685271e52f89c69d33026c15849c594de271274bc37511893a560a5814906853a4e43786810d0a08041a14e9182aa061c0eb4e8f84320d0a746c80b11d52fc65f880669d1707f41a14e89886a1ae2743c179079d39fe1818e83110e222c5cd8e7f173d3a1639f889a9d070c0c6854e818a9a2e4273fc8f311da2e645ce827706ea0fb273ec43f0d7139ee0c382da94d70d2c1a1810118191f463e28a6a8f9f1f3c02e87d09c3b025c70e4e798cd621f43f186d09cef067416e4e7590fe2f0a739c05b00b21f4a738c5530c2a231c6ae8e6f8bd608a40808c3f00bd0b8e33f84650de50b6e171886b05b533ce4468cf29bc31a2c4468de09cdb11a4288851f109539ae1dd8c4e9cd318a4313805e92e3188c4b84e6780b601741c74e6591062262731c2c9058a042c0574c6198c2398601586bc9acf19ac6b34e5f850221ca72ec7451271295652a88649cb705b435d4c21984211fa677c02f19dd396640483bf11c5395e1368809109d3956013802b0b15394e39b86c09ca30f144724e4f84420e3a633c42918ce1a7c6158a589c9b058471a8e1a9c9717b42f7841309953926335866d177538e608085f09c6b33341574e09880e132a6fec6cf0a621a7a6e0c027021631ea68ac8651a2a16626ddc027005616326cdce47163a0aec58c8477161a366c590888911f223844008b149b37391c58e82bb1c11357e14182ae94e715bc517ccd50d4528a64408e34857702e430780b90c160aea4fac6fb0d3d0aee58e82bb08ee023404485f5160219942cd85b715fa27d458a88ef164235f447e8af893eb2c34440854708b228a4584808d011601ac036873710a2213c3c587af0fb62c4441186731106226c4fa8a7514621b3c3868d9a93eb22944fa8a73147a29542b78571117e1da44328425083604ec1068dbe94530234045866b08521bfc2b789f313ea27e453f8a7514a228bc4e88a290d9e11fc72187db006a2c545768745109d306644388e985260b921a0c1a305c90aee23b808d01120aec57e85b70cc90aee23b82bb0172304c590860f163a23a4035804f159a01b423883410ff237024fbca6513ed0d0634388850dda11a400b8559098e1e242f981ff068221ca609c885182523a605c888508ee023404485f50e4a1cac3988b09162a2bf47238b1d0c162c042a3859d085215bc4fc8a51145223bc33288e91641304e40588e0857737f405c860f183211dc15d867f161222142d98b010a8e16dc6098afd162a1c446c58d5f11c1306615d867f18310aee71c8e47110a11dc02780511136304c3ea8e4911c202e44428477009e2a4c56680510b662c042a385b71abe2c2435c86bb088a0aec00b840502fa07143794d5f8b6e2bf46af8cd51b75289e5328a269c9301440278e470faa2c54442806b00da207c3768acd00da16dc57e8469080a1ae458487111b15304e442889b163a0234045884f1002304c5904d8f8142375a609c8f11b1d0aee15d8173182621ca723c60f0171386633587011c312ffe035804f15262b345ff477f8efe0d2a5ffc15117fe0802722c09501c132de5498acd196d390e335879f1b0539064008e3a9c6b16643678e17986a2812676c88519d93806046808b0fb6213470a87b1161a1fa458840b9817237f623b8dc5811a02243324db38e4a1bba6cbc08d011638d2527ca51149d261e442898699a301ac03686810cfe207253ec7c1011a022c39b885093ff19fc0bc87290d7927ee4fd8cd1056123a66af88e08173166c5828477009e013454980510bea15344748b190b6616dc580862b15fa02e458484290ade27cc4fc8a7f14a227fc5048a2f14fa28a46cb8b21115a21fc31885990b9a248422784a7161a221c4838e15162a1c446c586870dda1bdc44b873303462bb40bf87810f16230435381611b8a2bc2483c87f011602243ed88d71b660e6c57880a1120e1fe458a88f71ad6)))) (q (q (q (ReplayFast.packedGroup 6 0x8d411f81b8883f152c20f856e9f2f15bc3348f9588321afa7c9c4290d4d3e465d987df17613e3e5ba87df16ed3e3630d8d329f17152c33c898a9f131a3c0f987829f0f151c4c54f8585d62c9a7c1c28306b23e0605182b09eff045c1f84f7d802200340174f7b81960caa7b8c67f0f5e3dc27bcc6810f761afa7bbc03509053dd614b80989ee719fc7b8c7230d753dbe0c382e49edb05843534f698712339461f84f70be23da42c64e6f918e230c73785ec9a933c4c30c861b1a9139c65f688c49c73185446388c30452154c6dd8e711c721edc3e5805f0202042c2f8858d1ed714644b34e398c2a231c46182290aa636ec7388e390216017c61f85f11ed3023c76d4e398452154c30a8dbb0b1216342da84f7088e017c2038e389ecf1fe43764f6585e23d2e1418f4a8ad30acc42f85690d453d8e66682b29ec31c9469c4f5f8a96300a7aecb710e4a2dca7adcf5312151eae3d5804b148904fe0f3813e9eb32c2c6034f578e422e0a7aac09b0b153d4e33c8f518aa227927a7c52510993d3635e86b9044e05f27a5c35702ba0aba7a2c7b71e8a39a44614f498aa22f8a7a3c30516d53d163e68681118a089410d86bf0f061e1c21d851b1a8d3d0e4d48a0d1aca0c927a0c6731e7f11645144f3d8a3e11a279dc67f0e4a22143764f398aaa10ec20b4f378cfe1ae279ac3a1180d3cce43782de9e632b0c58c8f23178d3cbe33689e49e5b2214792421582be0d4412f81e304293cae14082de9e532b2c5908bcb1e462df2793c2ef1abd3c9639888989e473c4c31486271a932fb46a44f218e2e35c278fc18b03122f8a582cb050022003400789e6885f10bc4e4c00513913c7614189e49e3727046288d650ed13c6643f8b9e9e2f21fc5dc42158f32085278ac8af116a2eb2789c8c3118e0e245f64f11830e06fa4e6c98d19b6361a22fc50708be00144e64f0f885615ba786c4b11e17242c4ee4f098cd62792783cf0705ee0bb45914f07964e0bc459f4a6f869e29ba782c8af115a2d6a781c1ef0f093c06289851d09453bfe0fe8a6a9dfb02ac1c182c69df70bec01a81c09df32ee438b8b3a9def1f4402f8ef588861afa779c24f04a6054a778c1a10ded3bbe0fe8ead0f053bb675687809dd701e428c878914ba07fa774c72d0dd93b9e45488a516c13b9628e846e9dc7229c4528ba49adf19cc43e8d6e9db33b64770cbcb0f2a2ee276fcbcb17a22f0c76ec7dd0ecd3b6e08d80e09db32f2c7688bb88da71b4c5844ed79c923b563ca869e9da7286c5038ed18cda1a7a56ccad9178a1e545d94e6180523982726c029004e0b2268dc68f15d30a3c4394ae79152228c5b44ae58aaa1a344394ae3887a1272570c43309392b7e34486ec95bb1c4c38e8bb495b70b1c166828f02fd2b663c7879f17612b5e5618b1900bd2b562c5810d0b0d2b4e45388a916b52b4610b8782959f016c0704acd8052009c1664ac7806200bc37b4aaf8f0229743ec4a5b8286296a545c16118e529fe16482c7044a05fa53ac553098e12fc2ec84470b0d29be1418a6d85d205841574a65898e105a52fc73d113d29763c0821d0f11296e10c817c94b3057c635491b9106246a52bc7011c9924862ce892094ab1bec68d490190fa240200ccabf0031294e5558a5294a32a8c5284a47958e291a510cac31441287e5658a1e94372aec50d4a11954e2842505ca9b1415282655b8a08940f2acc50349eb952e27aa4f4ca9f13d1279e55789e6868322341a0423d874e08f203dca9300f526ee54989ba805b00940164039804a00e201dc025007500de03f803680f72a2c03d4011802201ea007c00f00f50036006807a80332b8c00c4a5395b20062528cad50031291e573801894432b9400c4a1f95d2006250dcae10031284656b801894172b4400c4a0995be0062503cadd003127ae567801893d32b4c00c49e795b600624ddcacd003101c6038801880df01bc00c403180620062017c02f003100b6016801880e701cc00c404b9376012a002c9bb000926564dd899480cf286c03349139436244a48bca47122d243e523890e9217297c485496b94be25aa495ca5f12550a26537828893b729bc4ed496994de25a24c0ca6d130125b6536896c931729944c549e594ea295209fca75027d278e53a8a0a934f29d44d3496594fe25924abca7f12ad24ce53f8932938329fc50442419382090207dc9c101f526be4e089ae929b27044a64403943e100a4e1ca1f1421265e50f8a06842b294410a486594ba21924c6ca5b10c9262e52b886492cb294c432496394b2219233eca210cf914364f5850c92af2794286494193ce143249bc9e90a1913964f184e48807270c2014289932e0a22120c98d048108564c58214827f259409f493392c604fa07dc95701f5019e4a08066809724dc02549319262012a48bc9330095001648b80049227244c002490f921e0012485c90b0009317e3478c5e8b8b22942e24d6591663592633c66d18cd382e38c8e0a9bfb19ac6fe4d678dfe359a646c881191928560448a149cdb00c47364e1d812a3872717c3bd1c5d390e3828e429ae30bcc6b84e318ab638c2481c0211205346e43e8d1a9a77022c69d49438fba250a480c673120139e637d8e789d9f22243664e6b806239aa171c72705c5243639f890c86830a541a04ecd911a3b3273bc88d1ced33f61468cfc9c0b) (ReplayFast.packedGroup 6 0x19b450d8c13159618c4417511b8ade27e4615869f14e61e2c0b088c505722a6a881c5470b3a10a42b789f318de2204335845912421b3c3189102a2332aac2a3886b10de00ac005800900ae001c014901d0d7a1cf439287370f6e1be45538a0900322aec2ce84590ce61f74514862d222f18c4566cacb059e23924e6c61f1556151c003800b0012183c4f385f510d60a0443780570052226c44e859b0b6e192455391171566407439288c10f6e28245668abb1102282c45886731399445e435889d0b36226c140800b0012001c214882f0c622b2c472829307662a7c551828b14160bac1a790e0905f151c214856f13f233d46508c2b0df2002c004800712422adc399872b051627ac00c8a0b006a3ddc17781611eda20bc0e0510d8b3635e42cc8ab7089e443288ac16113d5444e2a38281131a336c6c3911185162a6a887c42902c229ca886c86b10de0b4444b86f2a2171cc42345109875a2392883c29313d1441678f86d4a2071f6c4708acaa2031d2444f4fc580160024003872b0e8a1d0c50489eb1f8a2a9a87fc0a31f8710ac7e150fd8ce628a287dc5190be143e654d828d13d143de0968651022a23926bcc8811af12f963ee8be4a1eb058c6c450f38f761ee402f50f180b601643eb4e179c2e1b52877c88108b21c3401a86d50d8b1b1424050ed8e861292875c45b08ba2f8a874c38b071a017a653c8c511861aec0878ca6a1cf0df41bf8e6900be13dc46150e59c72185446388c306fa0dfc27b805ea1c7151c2d09040a1c3151c2d089fb814227ec2b950df8a82128a86ec40508dd436e2a08666a1b321ac1a2834b04360e620f4c34504360d2a09bc237026e07a286bc0030692093475550d582f21aea869c36505d2058486750d1950e292a51ac66d20ce28d2867ca27133a433635090cb90c20aba53ac55320fa182c7f985ed14ea17c2842c61f1186231c114908500be13cc32e866707ca432608b812ca10b041c0859084a18f0ef41a150c588521524861d0670d3d3d9e3438f66a18319c414289e4a17f0c0416e50bd86b617e485dc2b119a615c285cc19d060e076a85bc36505d6267451382b7055e027443082850d421a8c3d287a7083a2fea665c5890b16043c6654c699dfa31a2602c673180942d63fc86eea167009c015858ea16316cc7ea50af860a0b7a856c2b3199a285a855c965212142a62218e3ea14f021403f848315f542963e088c29b2f01b403588231b2d428e29f8666a14318c45d0509f84ea0fc284ec5490b9d426e3188baaa13309d44264c37986e0ac284bc133041607aa84ac0b70569424e3878b2ea123266480d508f8c06180479a508d93821732845cc83203542262b9908799b6263260bc2eb182d421630f858f0b12199c33088690a2613bc44c84930a85420e2a38b2aa10308a41c7507f89121014223507d8aa6182c2c4507b81e6049283cc713146941de1a68d5ea0eb103428b8468a0e7189446350718cc2199c2898542a07f28cc4dc85a5207d41be2a389e4946b058451a506d99a615ca835c5b71b8a1cf444c88671cc2352c3128d32a0af3c4c3129056a0d3026c2b950679856258a4efc7cb13bd41967cd8161160d418e8258ba5157634d2830c1050ccd417e51386a0a0bb109423d504ba096416634087b7005200ac35f4dc5a0b2371282dc02700562aac30f858ea0b3022404684770ccd415e7898e71070e25c282ac61f118d414e0e081bd04620992828c67313c9413e02589f0a09b17542e680c70bee2fea7e4c28306b23f22825c2ad0712352a824c78d0d3d411e67288c6a08b0bc41748b78a08729bc5d05041814215ca81fc459207b1b3c42f85989feb0a547fa4235846a08fc0df503b8e4a1aea81cc67703121b4281bc407206b13a422350339fe616327f1c7271fc524ae4958930a06315242b7502f8cf2242a816c451203140ae04d858ca05308cc0df50278aa618542c449c7938e10b2812c67b1215408e141902186b6406a80fc4e90be1407635d86bf0e7a111280dc2ef182d40662a78598a02f24fc4e750158a9a2792809c5470b31404676d85f0a01f16d47e7500d8a2e132a7fccff90bd5402e3d786b8a01330747f450078d7e401652d8786a007156c14b8872a0031c8c33f87c10d753ffe5e3866d17693ff614a868f10e53fee01a847e9ff3046c2f84ff7834a1bda7fac19f05b93fce07f808f01593a9e1418ea69fe31edc4654ea786b23a9a7f7c44f09013fb60ab82b29fd71edc35f4da985060d646d44fe987422f827f3c7a714b13f96578800d0022003c5054fe38cfe01927f0c4411a71285e33587010d4518163028917142d3f7e00789ea9fbb003c5104fdb8e6e32b27ecc27510a13f5e3f48bbe9fab0c144d24fd388821b027e8cb9b0aa616227e7c4410b0d3f360ab8bfa9f9710ec2c34fc981460ad27e3cc3512c53f163358e0a883f241420f8be09ed3185446188c70aa63da47374fc39b26108c6014fc1910a1bda7dfc66d16953ef65a687e316913eee5a587df16993ee604f80c29f6f0d344634fb5918e23143e68c10883f364c20f8c1c9f6712bc7d8c9db17c1142628485989f5f19c43378c1c8a97152c60e4fad88321af27d5c14903fd3ea64428bc29f4f27ec6ef4fa598561a827d1c0cb064d3e8614a8297143d3e7e21485729f3b298c6418e0e9f3701fc04181c09f33)) (q (ReplayFast.packedGroup 6 0x19cc4a18a3105262a7c459847513c9250e0058009000e20bc510832f12860062898c86b1b21445688a8f5a9cab00ac0138e54a25f002c00480070bea183c4f385490ae144ae26d84dd1bed44a607c80f51bbd44960058009000e19b43358a1b10162ada890c33503fd3d6e0058009000e3d6c523511b824a030a889c26b04ad441e43583ad21f318ec4724f5b80160024003882f14420cbc790c8f900313b4e0cc83af05b539860058009000e0cbc00c882f144221bc37c870f220d379e0fd87829b77002c0048007105e21ec510447590e200ac013800b0012001c2a6854713ce294c1fec6150b190cbe6f3832f10d60ff47908aca87fb36ec8898aa2865f36ec551800b0012001c4178a21065e23d4565432f9bce0b9c1fe8dbb1546379c0058009000e20bc510805500a623ec52388c522420ae4197838e87fb1fec55d800b000e00244008a090ce620bc51088790fb621bc01280290f1620cc41a88371cc22acc37e911b1122298c5338a87186a3b4c63586d1030e07644f583fd02c222cc87c43fd80160024003882f144221e44378e6115661bf4339911b1122299c61a86d114c62a1c63581310d9e28f41408a91003611d43b4876707fa08dc28384d517c224f44ed8f5b095d446e0058009000e20bc51088710056009c012859b0b16129455585a9154d11d60058009000e20bc510886f1cc22acc37e8879050200ac012896312ca430c61a8a610d9e22442278475093e28426ddcdbb22493c8616788e29b77002c0048007105e288488d88711e4236ec555912f00160024003882f144221dc6f3828112fe230c505878b0f821ec45598abb060627ac38b91289e4344bc0058009000e20bc51088772256379c17382810056009401485f511da291c30f860f1556279c2a4913115763c843c587c1156619b44b28a2314c236144488a110df21bf438b8541093e2adc54b827703b21bac6754f2180160024003882f144221bc01580290d7e3c82898cde700160024003882f14422a4c3d8904b1e43231455982b914160c0c79089eaa25f002c00480071156228c4578a1b148e27a43d88e96a257002c0048007105e2884438802b004e166c2c585ad1555441e7308ab29bcf002c0048007105e28846f38acb220e446e4768a46a20f00240058007220e294c88ac02b004e21c472ac61f0b19379e89083c5222a00ac0138871000e002c004910714a6163472a886b100e379a883d11b220e44968928aca8d9b0ecc366512587664482883d11b220e002c0048007105e28841458a0b10ee23b4523912513d644ac46185f50c1e279c896c5491ae144ae0058009000e20bc510887705021e2c3d88abb115644a43e08ab2a2530bc40b0866d0d42288c5168c2b12ca268c53382b30ac62242892c00b0012001c4178a2111da291c43b911b220e0a2c505886f00aa00940148277224e1d1c39781d50e762a9c5048187156616a4214866b224a22445318a67150e30d434f8d6f0da21e2c50d87db0f063a5c12581fea24f00940149102a20f002c0048007105e2884437802500521be47308ab30e2e441a892c00b0012001c41782f31441446e55191131596446c89051238c7e30ea890c86b223f238c4728809100e4476320807aa23721ac88bd11711c230ec4049119878a01ea88bc63f0c8244561e1807aa227002c0048007105e23d45105107952e440e13b81de9c6f09642928e36a0db19bc3388c029947328c5184c13885231b4159885f20d927364778018905f21ac140800b0012001c4178a47139a304c55585470516282c2d080a1220e2acc8818abf2226226444d85b7154e10a4870857306ca27f452889a3061e445415951138142002c00480070e561d0c3a28a09154e27ac0b0910d0565441e004800700160a2c5058c13155620bc523828110de00ac01486bd0e7a1c9439f8aa7141227ac88691072035443622c80350df202842d08547133e26644d08cf5127e336c4b084811af215c469785250c5a17d40908662a2070024003800b0516282c6098aab139a21ac1409103221a43842148a11222316dc44c5103800e0024005882f148e1e7c1458a0b18262aac4e68281220e440a886c007001600244178a470516282c883c35b220d440e0058009000e43842148a110e921cc44f58a5714113f1639b8fc51565304e43885b31ca9273688880070012002c4178a4705ce21ac14082eb05de294454b8293216232b47428e870e921d1454f8aab1566282455380191152151c440866b20ce390a417c86b050221c402a805300160024003882f1b76230c4638aab0f160d342a389cd1136227437c859b0b6e2a9c145829314160e3c0508c1305de2a5c7428e8715662824214866b1afd304e05086f90016002400390e1056210a44cf8ab3186a1c9439b87b71412006455d8acd88b219cc5f249cd905e231c15c805500a60a4c182838e905f002c00480070bea187c3078aab13ce273488c8ab3105e28442db8f2d14121684335888105262a7c45a9112905f187c55580070016002430789e7139a446455985470bea21ac2ce84290ade27cc49f882f1132192488b886b221a21fc566482f8c3e2aac2ce80070016002430789e7139a446455985f5182618b44174c13939a1be42fa861f1556151c2ce80070016002430789e722322acc214886b22062adc39989eb2236) (ReplayFast.packedGroup 6 0x9c00d8fc5154e1c6485b8a77228a294c859907d0bea279c45388bf0f2a286c3fd916b11c545160058009000e291c8578aa311f62b0c726830713d60c0450582e723520cbc5598547226b028466b4fc5800e00240058a47215e2a8c47d8ac311fa2afc0158025232d39360038009001642bc5518e4d14160bac00480070016291c8578aa311f62b0c7268a0b110e23c45659177153e0a0c1b28dc3155623f455f832f15663f1489a88a0a15f001c004800b148e46a41978ab3215e2b2c47688ef15862afc8588305228a2aac72689eb0a8e282c17780a119ae28448b6c5b7228d42be0058009000e42bc00c8f6115860c148bf50af8766222c00380090016291c8d4832f156645b450590af144221ec8bf82e7060627ac38b81611122298c6418c7313d2396488e88e4a2ff0ecc445917ea3571d1445051a9a352168455551a98b36002c00480072352291c2d38ac3110e42c444c8aa30b4a23f45088743157d46a62cd861f2165469e343880f1bcd469640588e2a34727bc01a8f770a0211fa8d0c8350cc5467e3978cf299af1c642148cd718250d861b0919d82c60ada12fc25f02be06e2250c32f00560094250519b8e0211642148ffaa333014c0158025001612742378ee500ee46228cbc54121d9128624e84a10a821d328cac34f23270a0c52b519186d2027415b51278e8e449a8a2c00b0012001c8a289cca2b7456c0d3518f848a0fca8adc25322b5304e0b08c1310c231b28c6c0f517f5462e20e866f0d45461600d82851805460e29c8846a2ef01541de88e305ba2394129911ca2e70e6c16f516b91160f141e1807b223a45a640888e0a297222c16f4c9380aa324a89fc7fd0f01393602a8e4c8053009401490b98e6642e2897c5eb223314843c051179022190c4754ab7848e09f223ac3b3223d0f461de88ea865f00ac0058009000e00a41e88a21065e291c47c8abf22d2002c004800707a228841978a4711f22afc47d8a5122d623b456583b3111600ac01491770d7e1af441988e2865f002c004800707a22884548802b003600a47b08abf227e1f044f586bf0d823dcc55b832f0cd21ce45048aa710f211d488b8a5122e622445338c350da21b3c22984571e3d445e4338f61157e23d488b5059878644627b0c0550016002400388ff11e62944565888b1a4a0ecc88e88e304a60b921e8c05300160024003888722f63d845058a09230600648c29059157619cc3ee912f060e0c144f58aa30e0e23dc565914b20b62a9c2d580a1006a462c87b84590a8e0f428c5c00b000e002482d85ab0032282455d87dd0ce6151c8c5862d1e7d462e4438053189a239412a881d078a14548c4c12d0cc944be0058009000e460c7b0918520b245ec505888711363a1444e86f90e7a27ac8c48aa687a32f945148a31146e18b4667831b225e0f4424051899576002c0048007003228242cd87dd0ce6416c05082ef006a11642a38be5145228c451b862d199e258418d912f230f030c240812107a146160058009000e460c00c888700aa291c47e88ef14a22b2c1828c92a3073d84443802b0016002400380291fb6394c39b8aa30f821af444d8a47060e23c488bcacb222e45da8c0c251034d3d8601580291ec145fe02a82dea15f0154857517d84a6069a8bdc055004e00a418082c8a2f306941724f6f9ede06f28bbc86700aa0024471880922eb069c17251738fb6219c3408abb0fd2364456551719ede1b428b7c34d06ea357c54f516d80aa009c01482fd05910cbe02a82e705e20cba8b5c3030e76449a89fc7c1227d3fae3408feaa2d31c8c69c45018a0214b28b3c41b17f545964529050a23b18fc88e51638c1e18ec33088e5022a04b28b0c5490bf215c28afc1fb06954576498896b02cd456e1258782a2b307ec1df834a9f9b05747e64f8186c63e028abc63508aa16628aaca61127e299c67a84591af211ec31685250cb9454e31688e0a2a31ccc44f514f986e22428a6c0a10b423e9a8a5c02b00521cf42db86bd2293219c44c51478e862282609c1610e32304a8a2c745224d450e3f78904956f00ac01486f90e162ada8a0c5170ded44fe01580290e761b0289ec98d10ca279466d89a314c615cc159869b112144ee01580270c2a44e62a9858ca26f03141a249b586da245c4da512d801600240038ddd118e279c2fa861f225a2aaa89ac5b7154e44ce21490e0a0b7002c004800714a616cc82d512585920f5c165511587f612ba54dc54915353d6e43488e086d7245c4da836a956f34e455b4e618c8a17aa6ddc64111c928d63898a349537028485e4a97875a2a4e1ba8342928701540138029105f0e1416544758b3616a482d432f9c9a2a6a02bc36f068501564a18ab300160024003882f14420cbc00c9115155623cc56588ff14a23d6c730828100aa015c14582931b7634945059131153e18fc31d8641224a01ec4f384750b3e204c40b88b5131a259455d87d31412336c5118a610f1a230c8978c6b055632524a1c00b0012001c4178a21065e00644798acb11fe29447ad886f152600ac01486bd20962aec6dd8d25226218fc320807b102e28243398943226628443a08a96a267002c0048007105e288488a8aab1eb60a041498a9f116611d42cf89e514c600240058007105e2884730828b1b76282c17888909287002c0048007105e28847ad828110f2))) (q (q (ReplayFast.packedGroup 6 0x4062003c00721c93df600390e698d3001c6344f69800e43a24efc00713bd3d8600390f29ce3001c7384f23800e3c8a653c007194d332e0038cca9e8b001c8424e6f800e39ba789c0071f6935260038d489a63001c6984eff800e3df277bc0071ed13bbe0038ef69ddb001c7894ead800e3d12734c0071ddd398e0038efe80e3001c0384df5800e3bb2037c00700dd01ce0038072805f001c0174031800e00c2563c007158d28560038a149bdf001c73447d1800e1f424b8c00712e129ae0038a6a9bab001c7564db1800e398a6adc0071ab535160038d4498f7001c63d45c9800e172269ac0071a69352e0038d4a99cb001c6724d37800e34da608c007182131260038c4898c7001c631405f800e017a606c00718192fb60038bec981f001c6074d6d94c224fc5318ccf0a8e167c43d808d0112021c035806900da02846c385730bea106456b8663160a18b42cc8f611be92b5e04680891bdd11de2af8051009e013456b8e3d00da01a40358b050a9a11dc3168db10b3621ec04680870b7202846ea85991ec2127c20c8573199e298c4488e030e3a2be457683031ad93d8605084710a9a36c443d86f9112235c453185f70bf6333c641857307f23edc03e8a8f05620adc1428a0b085d375604680871402265c6678a690ae6224420c8dd49c7b01b4034806b160a15343168db10b3621ec0458087089e16644cb8a691122380c37c8e3c9e5f043c081834680533cbc2d8861f118e00a4649887120ae3d842c6505789ee111a823c4470b193cbe00380290c3e324c43889bb0b0e13dc223904718f62fb479788c68053415c01485b31441415e0038c931376277c823c61f10e2162408588c68053187c64987cb0f8200a400c4f2f845221c43e98e73087a3cbc2c64fc589d213227ccc21b22413d860858f2f857a02b272ac10101c1324e30f88c2958708640ff494385fa001c6498ac3070a01c44dd897f118a250c11184f904f6017c3e9810d02f20b32649c385118e324c1c282fd05160b1c30f80ae9c9b2794531889099270e144a583850212231a60ac10507e12b0e17e8ac29597040c0714ac393760e14561827704ea2b2c4624adb821a02ba565c00718f61f0456d810d118d2b0e0038385142a0fd255fc2e705b52a9e4798a1e92872a9c51087b10032250c00389bb0f7e25c255dc38d118d2ace343888d0ded2aae34388890ded2a9e003802f18f92a8e16382cb061a05fa548c00720ad282e2158423182912ce646845b0966100a4a1c8f911fe291c4bf8a5089431504396849e80ab31ac52c805488eb062c7cc86d0865f057c02ac15917f5014e2a3857302c2006c21182b3056e218489486a11216084c4984029800e26ec47c88ff148e411c528402786060e9c7664025800e00bc140828313d2222c6d2401b82b60a14159400b8766002618182da800f001c004800b0052014c565805514423d8447a8abf14a2006c181912680370024003800b004e014c5658055144223d45288943141600a47b08abf0a820cbc559802514121bf4335887f235227ac1788c9514ce298461a893f003612842278ee50d9e1974468861f0c1e1664555854913cd006e00480070016009c0298acb00aa288447a8a511286282c1978ab3004a282437e91a905e232545318a871c36058450b84e31906333c0148a91003616c455580a108460acc15b91852252084c6c940558052002c004800700aa294403dc5b71fa901564438053159600a447b8abf00571d0c888402580522a8c4468053159600a402a802b004a002c00480071ec223d455f8a510a821cb424f846508ea2014375807b07620b9223ac009000e002c0138053159623d45288943141600a47b08abf0a820bcc1978ab310fe46a4675884704ee1e2c3d889eb15761c5c0b0866d1bd22242029c053005211d4551cac3153f16dc7964053804e222c014832f00aa014c0058009000e11d4561905b0b6e157c7ea91632332157429a887320b21a4447188e51026447223ac88b001600240038f61154e2afc23a8a508053009c0148a9f15462a9c82d8ac2954f23d46498fc4953f001c0058009004e2a9c8d4832f1566250c5058a9f05ce0c141818a2113d621ec38a889102c2298c641916f2259324e4458aca953f0024003800b004e250c505802914a642c451082f30016001c004832f1566009c4a18a0b0052294c89d89e70a9a2a9c8d48f6110f61c544488abf14c639344348c931596187c89688ad11860dd43d88a9f15760a0c7974e4d804e001c0058009005239545294029954e009c8d4832f1566002c00480070abe151c2148029144221ec38a8e4d111622345658a0911ea29444a18a0b0b720bcc6b888910bea45527e2cf611f8a2afa726c00b0012001c0148a211ec22afc7268aa31f8b23d4565912320b2447a726c00b0012001c0148a21065e2acc38a887b0852151c01391a91286282c17980a11122209e654857280530024003800b22f6282c1978ab30852151c8d480a10ae600a44f582ef19ad00a64fc8c2b13e631bc443832f156610a40058009000e00a41838a09113619ac22c88810dfe1d1434f86cf104e0062013c00b0012001c52390af154623ec56180270b6616dc5559145154d009e1978ab30012001c0058a47215e2a8c47d8ac31c9a0c04505830713d605841b2888711e22b2c47e8abf1522) (ReplayFast.packedGroup 6 0x26f62a3806b00d228ac66d857301422bc44de8c809c5b0d34035806900da21847168fe51f6f0bbc8704e2d937a23dc57c4d8f85ce362c34f886121c2375a6c5c5471456336c6c78572920f2c242148b210f160234045804f00a22c443e981b51b1622ac33686a50df21bfc511884f161a332448341c596422bf42b1806b00da29f43db8b15103e2c443ef8e2d1c2a2c3479d88850dde11a444d8559080a21cc35e82b9038a381a70ac7051c2938b637c8725161a3856339917683970b940e582de9c03037c1a44da18f2a1a826cdc06b00d201b42fc863b1609365e2d18f3e9b2b151c79f4d778816112a6b4c71122dd26ee06f85f0923f11646fe491b8c5a24fc6bc4773811a022c3c58795123d1b4e20584468ac737143698681161226ec58e856316320aec46187b1162a1a1c58686fb0ee61e2c4338669123623843168d3b8b3616cc2db8b0115fa22042a384591a75246e58a82bb011a022459087e30b6616dc3318b0115fa1ba631686e78a8e45da369c9bb163a158c58c82bb1186219c334808d0112013c0288b110da62c543e9867f0d522c3444c87dd0dce2c042db866315fa18b42a3870522ed1b9e2b18b1910ce26ec58e82bb1186013c02886d30fa61aa464b46d393762c742b18b190576230c436886714fa1b9c59086e910662264369891b160216d4642858c923736b45868a7d1612246c6bb46e98dd2371269dc4290b321a7c5438a00990b102c82b46e98ac62c644dd8b1d0116023442786f914fa35dc58446e793762c742b18b1914fa2c2415d886700a2233c64286890d1633b470a86d30dd21b9c69d844b1b2a2bb46b48d8a9b2b013c72e81831f6d34ee43685b5208d32164dd8b1d0ac62c6470088cf14fa2c24046808b00d601b4586882310fa213c37c8743190a2bf2668c6311609321622c89bb163a158c58c82bb11861e2c4368d8b1bfa1064214858716012ffe14182ef14ad158e4dd8b1d0ac62c844798b1517fe19fc3408d9697ff158c59088f515f223cc58a8dc513762c74035806900da2c2472388c7118625fc1a683750f161ec47f28af5036a2ffc334808d0116021c35086a50df21bf438a8419109e2c3457e86e709412ffe51689a305e6357a2b1c9bb163a219c334806b00d2013c03680510ac62c5447f8af91bf637142cd887b17fe2c247238d73118e230c4bf8ad711220dd43e987731fca2c145308af511c638b42a688b512c92ffe2b18b1511fe2be44338cd11b21158e4dd8b1d0ac61f0443cce471185158e6428b0d13762c746d08db71612391c461878b0ac62be46e2859b036a31ac6158a6705f232522b1c9bb163a391c461878b118e0d346db8c851be62ffc5848b0d16223684437886d0cd20234043806b00d201b46fd897f152e3f9457a88b30506295c57685630d3e1a8420c81b50b0e2c046c28afd0e8e12922b1c87910da19a45118a2d185625944d18a6705620abc64a809b036a158c2c48b00990b0144344867f13762c746db8c850e5a111c3618d9b1b8a223c43686d30b1a16e24ddc08d0116013c02888b7202e2c844dd86870cfe1f5c69d8b1911f2365458a4d3b93761b0c33f8d9b16121a1c80b8b21116e19a4035806900da34ec58a88fd15f23a1c6e285b30b6e2b5c2cd81b516022bf46958b050a8e10a42fc8a7293772c3480b8b2113762c6447d8af91b8a166c43c886701160224035806900da472c57e85b11602151c1d983f311ca0bf4181863b1fca2bb4582870b0bf235c28e5cdfb10f2219c334870908b222445338c350d9e1f6c6c849bb961a405c590886f10da0234044806b00d201b415d8dc515ae198c2d985b70b362c143168b0115fa229c2fc854d1af224845008b09199e278c34186851bbe42744dd809b018a026280bc8b70cd20234045808900d601a403688a311da23bc4788b19162a2be415d8dc50cc616cc2cd85b70c5a2c0457e854710fe405c7f28d3b161a116468a8e2d1ad534ee343867f1a7538b61418e2ca02f151c433830b1cba226c57687370e562c245868d79202e466a69dc72b1a754726439855713753fb61428fec8deb219c37a51c7911a21ca8e2c6a310c20aca8e1c4a321ba12928e0c7b908721e0428f8416a37f0bf416351bd84ee21226b0c71902c2358453751bb910e1d148dcc307113546de1bd828d0685469644491a4a36b1e343b3503597ba40d28c0c2e123020b7a8d9c015015d46c60fe8786a3530b24162810b235146be14682c506f30ddc1bc805ea35b0a3c34282c9058a1aec35e810b09ee46a6114805ea33323ac4338782a30b21ac1a2834b021e086c02f517f98de24fc81e85990fe6217c2a79104a07b31bc49f903ca2f716846c351778b4a3cfa8b7c78d1b0545ae34286bea2c713e4087805ea2ab15444855145a25a18944b88c7b22770df4462512d918e230c1bf8c7a95772aec5f6477183ca1dc2893c5410b621972890c72f03361bba6ecc7a51bb1447e40b83b511c53c6e4588f1aa23b09dc42850fba1e62dec47a8bd6a1e723b447d8b7ca1d3012c52287a8a1cf154c87d8d5ca1cb21c443482e0a16f024c05850b3821602b2857cb41169a1c1422c8a290fba2d2a6ffc4971a810136027804d076637fa842c4291afd416e3c488730826024c2bd85e30ab941661649019812636c27dbc08b010e076444b81d49ae736846b94fb587f2)) (q (ReplayFast.packedGroup 6 0x294268fcd1f1b0701340068011001e2b1a375c6eb05c935f659b819d177d33be0268cee9ae7003c77f4d6d929a27f269ec375118d34ee39e8cac996f055420c86c0994b298c6418d5e98af19d422d86ce985f004c0b98db097cb0a644394bdb806a0bd40e04b2194b60d0a58ec6751e3d2c660a09180962b004c0564b11806a32947074b0d851636c40099180961300540704b018e6e260a57ec88910e52be60a1817e95eb0dec4654af181360b32576c1fd0f052b5e5438c8321992a3e3fd83ad11c529f60098a7c939327242164a7d828236c250ec3011135280e1d98d4e937b0054056496f92de0642483d0ed21ba128a466c66b0da121de14590be817305fc046c14118f9022e0ef81dd0282060a044c7b1118501f611f8be080db15343188d7880d720843c1406980260382026c0b900fa2c040268b1d011a0224035806900da37142cd85b30b622c6457e88ed11f621ec47c8b2115f22c546fd808b1122298449f8ad70cc62c14316854d10ed02e603e8b010c1602e243bcd79161a1dce44586cc811702340458d3c85771804212856e80fb157c0268b1d0116371415d8b190b7223e44768b15164201f4586872d100233aa03ec04d163a0aec58c88ed164223ec57c8dfb11f22c5443d855f1b8a16e42d0806b00d201b403e86f90e7238ac3a3889116122bb45318773150e333c635869f14b20564211842b1b7e45846ef8b050bea2b5a03ec04d163a0aec58c88ed164223ec57c8d25009a2c7415d8b1911f22c544768b210116157c6e285b911f62be467587fb1622229404688510f1638cc3ed8547011201f40358069151e01b4316863b1b36237c58283f1069a22fc53889c11e36427457a80c51c5d0aee6e285470b42013458e808d01160224035806d057616dc3318afd0c5a233459088ef11e22c5457c887710a2213c3c58907161a208c6bc87af14022c24543866b0dfe360a483c08b011a213c42887f91fb6241a466c62d1b36220c2a385a11afa2be447e8b151b5a2c344908d791612280439b8ccf1136361c6eb48798e4a226a43bc6f910fe168403e8a8f0b6e1cdc3a2872b15fa2c245768b0d233611648bf89ce8c6f15644394563874a287431b450b860639da284c50b0a1113362ad8c2e88ef1c0c8b842b98e3e071601a82f5119906d606483fb0ba503ce20c86b8810f02bc165404f898e17aa026c1c5163236ac04381c51632013459088790f82013a043ce47009a231c0e28b191642021c57883851b39021e0e28b191612391c02688c7069a2c8443c8dc5010e2c042d880f306ea3672079c59b161221dc57e87151122298c6418af5036a357a043c1c51632013459088771b8a166c045808701e6224470186f90dfa1c5c6da40f3838a2c640268b211c8e3714463834d10f21e2c5318a8701e610a438a86a7036b23cc0da87b1162903ce534896114c6320c66785470b3601f454780a11b0e15cc15b801b0846282c0b08051983a03cc49480370185013e4798b14809b391c463806900d601b47238ad7160a153404680890cc6071458c88790f16371415c80511b562c246b9887b0c5a166c4488a6314c22a1c49f8599089e013458881b51b110136444856300d6013c8d2880b155601341de81a305a60b5c0ce8fab02fe416c16440518572222443c806900d601b47238ad7038a2c6404680890cc637142b180510f821edc58a84cd08ee23fc57c83851fca38f479c83b3196e0d048e448558e522f6a23bc8790f822c540e28e4715ae023404486631b8a11dc58c42b990f201a4035806d1c8e2b5c582854d038a2c6404680890cc618b46e28b0d18ae0ae458487c10f6e2c5458886730fba365c57e85b108ef2c0423b8af1070a23fc57c42b9838a2c645868c5700d201ac0368e4715ae2c142a6808d0112198c3168dc50b360ae42d88afd1b5635e44bd8c9485732c04586866b038a2c643498c5700d201ac0368e4715ae2c142a6887b011a022433188790f1618b46e2859b0ac6021c2dc8dab192a298c5308d6d150e24fc578869f18d6166420c8155036a113c6db888b0516127c3a6887305fe41620e2c8790f1602340448e470cc618b46e2859b0b6616dc5808afd0a8e071456b88c710aa0ae45868d79140a30d44de8b090dfe34ea4dec45914fa1edc58a8b110e0a2f9215cc34d11062bf42b18dad162a26f45018b090e4a0ae444d4a039b5a2c544418b010a8e1e2c2b1869308521c4434f8a2b1b16336c501828b0ae621cc04d85dd14fd26f6580854715fa1e2c035806900da3f9405089bd1612320621487111afd26f6580806d00d601a47f285630e4a226c17389bd0d7a318420c84091cbe43824dec7250d6e26f242ac34d11062bf4580878b0ac601ac034806d10c2215458487b7162219cc586872511360b9c15c8fe521c2106469c89bd9406158c7a68e070bba30f215cc2bf05721af4630840910e5215642a88831602151c2cd8693085219b43358b11161a36dc8d2880b162a1c444de8a231456362c49f8cdb113616642b98733089e026c555804d0516068c53f49bd8ac61a9c0aa8a0315da3db457883010516371c80c8872838b37142d98b010a8e16dc57e88790f1602340448e470cc618b42cd808b010e01a40368b210c8e37741a681c5161210a448387b1162a1c446c789bd0d3e1a9c3358e2d02aa2c34576873303bd) (q (ReplayFast.packedGroup 6 0x4a6e8728195005d4a5e4ef86b10216163a942cd5b250a4a5a94cc5b50e86399294bc8c511864a563138f68a52741e4948cccd15154a3e10d8202a51b05b435e528b8c423752944c16b05894a1e46388c3250b1f1c7b4528394de19ac65f4f3d8dde3cf4379528182e61afa93dc86924f62024403800f24ff0edc6dd527d807212720fcc1f9001d49ee4348f5b11c6047431f83b5001d49e637b86ef0e4e11a293ac1a3032a1d4a77ad27507160e3477a527590e20b2c93a857d24ef277c465527590e202ac165527386e60dc402f5271919649be1bf837d00bd49b646388c306fe277a935c4a9180d3bd6436805f13be3bd2934c86910da2054475851d0ded499e1d382dca4cb18c48bb526388b23452930c61f0b1e162433385550a82111a92fc1f1068549763fe87ff0019496e92d8b2f0e162eba92dc6fd0e2e2cc28b1cbb70e2e2ce2026c04d22c546160269184a35301348d451af809a46ba8a2c04d228944b6026912ca35b01348d64a91809a2a42003c04d000d3df60268f7c98d301346344f69809a3da24efc04d13bd418e02690629ec301347b04e71809a39c2791c04d1e45412e026904a994f01346534ccb809a332a7a2c04d1e8939be0268e6e9e2701347894e39809a38e26a4c04d1a9134c60268d309def013477b4eef809a3bba776c04d1dd93ab60268eac9cd301347344e63809a398a6fac04d1be9003e026800e801b01340064011809a00426f7c04d1bdd1f4602687d09cd701347354971809a25c2535c04d14d537560268dd49b8301346e04d5b809a356a6a2c04d1a8931ee0268c7a9a3b013468e45c9809a172269ac04d1a69352e0268d4a99cb01346724d37809a34da608c04d182131260268c4898c701346314039809a00e201dc04d0075313e0268c4e80bf013402f4c0d809a30325f6c04d17d9303e0268c0e95970d241a181191595496637e816318d6084c15752578e5a200c92ac4650de1494e0268d73001a004400780310de1494633586fd0d3d493e02686170c26017a6d0c66d1b414936112818294db215c536524b8d061a145105249809a3da44629247844e0b2a7eec04d00223f72922c8e324873d4c17250d5809a05e486a86bd09ee46a2920c6610cca13c42a14379809a0de291fc229044e0b3291ec04d17da1e0a7efc04d00223f7a91dc88d05c148e647c88fb16ed3ac608e8eb0a46f16242c685b1088d48d6026861d0c42017a919c8f716f548c630985f0a45f48b45eb88a7175948b645188ad175548ae3c38781049e07fa914c04d001e003400889e8a447013455d9223071625c2913c7810f0a1a3c912c24d03fd488e0268abb0c4a39c2910cb63116a2e9a90fc04d0c32186c7b48e709577013455d88c2a43b2dd447a8bc6a43743ec5e9521996aa23d45b25217809a23b45488b50a42b01343e08e7d194d484e3a488a0a42301342208fcf0d721af456a84f9044e017a8a8c88522a146ae18791aaa41f145c20684c88987005c2618200a41b013425f805f0c2203442f6520b910a1ccc3775209902e23aa903c1050259481639186ee9227244c4c452038e4e1bba900c0d7069147fe3f48b4aa3fb0be459f51fb85ce0b828fcc3c507863f928fbc54913c947d64c08d92a3e71d1c42851f184d221328f7c66d1c9947b613a83f4a3d7047433151e985f622428f3cca9112147960268849108e09d429f897119ca23228f1ca7713ee37da8f0c78b0a4a211a483c90703a701340e98038a3bf044c33151dd88d21bb28edc5430cb947662278a28a3af23bc5a651d591e22d4a8e9c04d0ca604ac6ea884ca3a307843b451cf822604b28e6c19703b543be21490eea397069437751c993ca470654088d6a36b08941a151b188b2466e3f48dfca32b02cc04c5171885216742a3866b1af244845004ed58cda3b528b7cb4d11de2d4a8abc4290b3a21fc2a3866b08b21bfc8908a01146235e446886cea2432a1c667869f117215ba876c04d0e8615042db91470cba0c3c01c90ed0946101463250f588521164877c6ff1bf943361ef8664a18f151c2ce8d66a17f13ac26550bd96ba058459250a98be617ac08180e0a0b72d8c3cf8b5ca0af1bfc37d8b889c872d345a18b491c862d02826c66b209927d633589f4a09b1b3c38086fb1669411e458903f9f8e389a81ec19905b94066183834b0292069a80bc3c31fcf204c4714fab84aa20727ccccbf14dd3db6026800f002200345234f59848e07727a9c2531ae701346b94f39805e0b9277fc8b51dfd3bee2a48efa9dd71a347754ed78eae3b5a65dc79921e9206e43e8cba8deb013407f805e8de31bd43784819903201e440d4eff8a924132609c71918250cbe010832e941700845054efb850642f26cbc7091b2d38563ee8e149de3220481e4eeb896a4702769c5a123352a6e1418a9a9cbf220481f4e478b4a43ba71ecab51eb138ce33691b49c5f0ba48ca4e2d90fe455a715c7c3215129663808a5888bf100422f4e0791623d4a701c5211dd537ee3908efa997719cc65d4dd78e023f9a6e2c705159935a63368d689b8720148904dbf8b3e377a6dbc68b1de136d634791b09b5b220c6e14aab90162aaa6d5c3031da5367614990c69b37092c7d54c858d5e32120a7c14f1f312b0e0a18ac29b1f23f45b94d8b809a003c00680111411362608e88e09b0f0134007800d0022) (ReplayFast.packedGroup 6 0x4dbc02d9387a6d6111a808c27f002e40449c386850d6a4e2c9c7800f01ba04742f78967097e07f422287830e4e1ce4410538f853209449c6c1f702a54e2e1df83c1001d4e1e808827f002e112c224805b09de125c9c3865ca46748cc5e7534791de4d1a9c4cbc90f1a2f3a9c3c11d001e0ea4864537b90da232c19985f0a6ef2ef49adc8f716e54d565eb8bb9173e3b846bf532d914a4d52808c01700264cb443686ab08960e4c02d90110bd54cb613f93770926125c9bd86b526b6259c9bf932d001d4e1657388af16cd4dfe12a824d0f054d6e9ad937f023a003c677824d02a621c42f880fd0ccd4dfe2f780d1001e33bc126815310e217aa9bdc27f26ee125c00b844b07264dd402d935b00ba003c9bd937f0e92175c0c2538397ae4e065be88fd17a14dfe46183af24354d569aa8bd6a6fb167c5cf537b802603849bcc63b0bdd4dde00b8449088a1a1435a805b09d24d6e9ad9375823a04642f7535b8026003c67780e1049a17c4438815285b30f141e1800e84ff09fc9ad82d9092e01dc2a9801321ce4dbc2c45373852a4d84055816f00bd4dbe07f80e085b309fc9ad936f0d6a18e42a98ecb0aa601dc03c8685052a004c87380e100b2080c16c53718a3621329b7c07704fe4d6c00b8013088e016c07090e6a6db4d145e18daf171d4dae24b858892930a0c4a4536996922d2c6e28b40a6b7005c9ad84b70a1e1464998d33108894d9e33986d0a6cb151c5cc5363972e19cc5ca535b84fe18e49ad5361a5564d7e17e82c4a6bb151c5ac535b80ee005c00985ef01c2016c07e8445092e124c32f535390f622045df46e58c8617ba13fc2990dca439c2a9833f04fe1a1435a82d884ff1b942a9827f002e4d4c3a1844709d24cfa9abce4926ad4d665d88baf1706116440d53578d463b5c5a5816116654d4e31c9352a6ab228c4558bc8a6a709fc37290e706660ef406b85530bd612dc28d850f00be232c84c921aa67b30e476c4fd79fae2f1a99ccbb10fd22eba372c27f002e1b943a1873708911b9631c827f267a1b9499c9343874e486e982921a8dcb1ce432188070dc94cbe3218807265d4d065e38ed7176909fe14c93412686154c13f868526a3221c439427f8c7209fa8cdc30d058939d656c8bd1177a2f145d9934b1cea466a13fd3412686154c873833301ae0cfc00b80130bd612dc223805f092e1d242c4827f02de02b213fc079045609fc70480aca69f1a2c62a534d97a22ef45e2934b21fb1fa487e534b977a11645c45349971e2f445e58e15178539d643e8e749c9339245d88673175d0b660a982d910e54d1e5e888f116ed229645188a517954d0614c93410d0a1ad49a190e708820cfc93a8152a68718e49a0933326854d164408e74a6871ad434283bd0532005c22286e509d236d42f78819067e1b840a95341802e4cf48739341096e179c2879331088d4d0699e8553267f18e42f5533d8c72005c224844b092e13bc32e533b979e2f5c4798bd2a6734ce425b9270a67317bc99bc33311954cd65e78b7b11fe2f4a372c6b50d0a0a6400b844509d213bc2f78523067e11ac3728152a667124c998c4970cb933ee4448cfaa65f17ac2a9844b089213bc2448522a65b18f408a865ea6571244994c4ef08894c9e4e68f6ca4030de49005325978217e45d1532388b2151c23d831b13194c8602d805d072d4c7e0b082e903794c7639c8064a6370a6c1a5531990f616b4448404f8ab2013a839ca3d1461352e8398d4aa62f21ec179870911214c560c587ed0da14b6e00792daa62713bc27a8666a07f19cc81f531184d60ebc1f9530f84ee1cbc0ee52d591864b54463530d8aa6439c4b385f0a61718542a98f1311861edc4ef81010216439c2f889670b194c2647f88f916fa34d45eb52d592fe3da45be87c725a94c1e42688470486085c39d8278a60b43cc5bc88f117a947360b591cca60716c4908530182ea0b3297fc67f0e521bba97ec0c717f5484633f872724214bee40488e2a5f3066417252f787860f1400852f58b162b540564be78e6a118c5f352f38c7e2382978cfad0ae5495640a9254a5df02845aa8efb16f54bb62129166a5bb4b6496e52eb9ea61bca42ac67f10a94ba60ce830324754b9e2a18666a5cb339446452e391f22f42970c78d1ac54b7e123884ca5bb0474290825525b700340088a1ea5b3148408e8255001d3ee60918fb899570ec46778caaa5af2df496ac8ff17a14b4e4278847044609e24b5c96b12614b4640088e69cef0a2c17f8e76a59f041c09652cd85160bfc95652cb91f62f02280c47f0a02120a964c039094509f60ee81db043e09f281ec28b05fe40f2963c05f0886161a962cdb1015e06e602c817e835f06bc0dc52c38dde069468f52c1843e09ea95fc51108d14af60d292bb87860b7295cc17b23521afa906c63d24194ade148828f143d4ad62a3887f1a293cbe27c8f2f07e2042402f821d068e0d0c089829b0c1e038a797c4f90446017c0818f2f068a090c14c827b0f620802959c30f07da0fbc138810900bd05463c2878102a207fa8a1c721112144ae3f89142a0bb44ac82e52b18e5e4472957c7e90ce6365a956c19d24754aae1c1838100bd4a9e95385eca553154c6ae92a78bd6035c25f805ea54b21b43c492a394ba366a950c5590ab6282294fc3070071432633390c90cb94a7645988b116b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131402c810101fa48944658783148e505c50f88ed1442384e39b8e12a82f17ac26287fb0a86198a9fbc095159e1aac9bf827f27ee04747018011001a3c0c39e87390032505c4618f6ca82f0474a0ac00d11f23f729fbc095159e1aac9bf827f009e3c0c39e8739277a3b2c46190349d97156c765800ca77b0464037855b0bd940d65238f2114413c0ea018f0308892b3e461827f012a2b3c9cc936b206a09fc04a8acf27324ef49f7c3c721624c9a9dec27f012a2b3c9cc863b26d7154c2f585ed206e4dbc9b5503584fe025456793990aa60954126824707be2f7481a84bf00e2125c249858926de02a40538d5d00be18ec9de8749030208ac9d690c8a77b230c9ce4c37850630da9cec24704aa2134971522797aa4e745e94acf87264dd41ef8acf275e17ac70185211aee01749134acf87262b3c00885f1089621b4781c05d24550f7e12a8f03244d0256461827f07be1ad404a93f727de1aac9de8553261a500419e887311ba221c99353bd84fe0f7c04a86ab277a1cdc39e940313760a4c1d3888710e615645288a47282723f400c53bd84fe0f7c35a809527ee4fbc1de9327099a4ef4a00c4cd27aa17aa9fbc079049a091c9d08967137617c4038833301ae10e49fb53d3801a14644ddc55b13754e1e47d8f6c812b230c9f780950aa64f4ca00938725c5504622c8e2686472e3c2d18322a70f50049c393ef04fe0ebc993941098d30a2c17e8c690589504613f938707be025422185530bd64c344b3851b0a1e4f5406a940fa132017a661c45919864c5a18fcbc717162efc59b86730fd2116401a831e86472f545c78b3b16a62f0c22c9317006a0c8aa06c8ed281a2f22998d405266150365ce8bc1171a502e2a392aea6632da45e58b9f171e2d4c5e182830ce64c8a04ad401270e4fbc13f83af012a21a4443932726614ee639c92e2a64f18e496d8011001a4a869dc8f6c812b4e1c1d7940127de0f7c13f92a10e6e025431c92db0022003499340958e4a1cfc0d383050d560b844388094a543500495092e2a813207c6c152a187be4e1ca00940904fe18b435587390e46502c2a285590ab64a8450f8a2114364abc508540ba8060ebc9f78873052e17c4070805b279a1112a04d40104fe50242ac855b277550261ef86ab04fe0252a03c5a30b3e2dfaa02d3f9173d3eee7dd8b52a80713a42038444a8030ecc9c353318bd6259c27484070a1e4cc29ffd2ab05954e1e4619386a7fb2d945a78283064d4fde115805ea70f4e1c1ef93f727f71cdc9cf53f98b3a2e3a9fbd38724354fd60528098a7e70a2c170538787be1aac13f93870aa618ec4458094a70f18ec9c353f196d62dcc6e28b76a7df01dc4b39374a7db0a0c1a78326a7d72f5c43e8bc0a7cf2df447d8bd4a70f0f7c35a86ab04fe0f14445809510e215642ad802f27aa0b842f7936f01c2016c0808445203a0b2c3a08310812b21cc2f685eb012a4f521efd387074e0f7c2a9938704fe4c3406f93d50bd60ccc465939927cd4fa63f488d6a7cf0ee41de863927cb4b6c7b693e391e2361a9eac967080e01ca9c3c8c307be4e642a9938727aa4f4c97150bda17a2cf28ffd1ff16914f5e5da8bc717a62e2c5df91b18f2a46c29ead3d5270e0f7c9cc83af21624f5c31c92db001a3db49f0c8ed1fb94f5e1ef8553224e4f5a9efccc1262d4f765dc8bd7171e3b8448f8bc2a7b70bf453f4e5f8fd2235c72f8a82a7b30bbc54553d7a06e17aa9ead38707be4e642a9921b27a716cc2c4936f26194f46327884ca79f259c2f553cb880a11a29a0c8ed26814f065e487e917814e1e31d9386a76f2d349d9c8fd167d4e1e1ef930d02324dbc2a985eb09d2101c9c343df91864ecc1ef827f27824eda9e2c00d00314ede1de93b7278a0e4c9ba93cb279b18e400853cb88921cc434893c72793156c9e153c7910e0a4c43953c5872613342f585592787291c4e68a1ea7830f7c9d993b707264dd43a184490ab24cfc00853bf872613342f593bd8ab24eee5238a1f277323b451053b7877a4d0a9dac8f300314ece1dc83dea6772f2c5e8939b17862e3c5118c6f1b890f7e13f933b07bd4de61458d2287bf0e4c9ba9379078e0f7c56793af267d0f7e9c783930be221a443885590ab61124017849707be0b829bcc39327622b3c9bc53b18c8617ac9d7c5590ab601ca567c011001a2b3c22553ad87b6199a9d5d3ab115e22ac5b053ab96d222cc5e553a990f621fc5ea53a790f62efc43e8bd4a67709fc1d793a6a5c74cec971939d17a94dbe047936ea74f4e8403a83930be24e4424b938f0cce4e9607e812ca74723f45b64ee79dce2d9c4598bc8a74315642ad807087bf0f7c3335049976e2f248248bcea73b23bc5e6539b9db22f5a9c8c449089a0054567538f892613bc226538b89de2132808c05b00ba0e52244c489080a112213fc27f20224e64007938b271e4e449cd538f8d0a1ad49c7539ba71609fc8089399001e0efc986833311960ea41238255002e4e6c9ce939fa70248cc5eb5381a68e4e029cec743109a13bc223539ba71640449868333119609fc9cc800f077e0ea490d538b84fe40449cc800f27161ad4677800f049a1a1414a8152a5c723b49715399823a04646ae5397875e4e0a9cac12b00bd4e4e2348db6a7132b649c48bb6a7174e2c9c8c68f26fd4e2e03a90110aa6005c009930d01c2) (ReplayFast.packedGroup 6 0x25420c86f90662402443488710aa6156c632844b08924e3c1c984970e5a1d1c461805b28be18b49cd863d0c72516c51094431fb9517e2f780e10226197aa2ec11b26dd4026a1f9008a8a745e43a882ff279a071c16d5179911a21cc36e82e4a0130cc437c945322f21cb43a39008a8b74ea4a2d5009a75218b49d584192736516c5608b1716ca2ed45e38b3717a62efc9a087950fd2288c6fe8cc918de116c22e88d720724022a2dc8ed176e2b1458d8bc117922ce43f482fb0b4e22445338a61186a45fc466845b08ba3c7a9cdcbd527362f0c59d8c2b14ce0bec2d38c94a2f30cc4a299343012a111c02d9178a8b3383446b5457801e4c9aa2ac805286145e631c89670c7a45e43a885f1265e36ac90d5179911a17c47229179265d514ea26934326653b564768bb51daa2f1aa28c4930cb9513e5ae839f16e1513681b844709ea17aaa25cb67073e2deaa24cb61073e2dd2198c0950662511e43490f8a88b21c44349443833e0b92a20c16116a150fe461943d8c2a3192198c3312877125c2498e60a8732024a18c26f10994cbe00680e09cc318ec9a1865c867717ac9b5807712cd0cc604a8ecf206e111c224875100b613bc27a9231265e3984070800d101209b4426409586620cec04a94298ab2102c9e35423a8461f8c3ef8bbaa8472ef43f48bc4a8330c2c163539d8c72148a04ac33b012a13d49ce86ab0d6a50629cec095268713d4305844a91b70a34a14433b866202549a1942706620ceca1c433f849a091c115433ba6861ad4198939d0ab20cec46d8405080e025427a861100be508c2ac85f3067e0ccc115884528610cee20584070ab21e1c9bf8bdd067e17cc08e833aa6870254198942f06624d0ca1cc3bd25c550de5e788ff16f54d0e04a860b2685471e14991c6a86b07d43c35343a6860cc404a942fa27630429a1c331273a101c202938f285e4d0aa19cb9f0b5a4cd2a18c22b1fe220ec2918010a85f0efc1e080110c86201c291542d8e761d1c223539d812a182c9ce48db823a236aa14c29903014dee146937aa73b02546328d410e7250a49ce542b8f061e1c2628820a8530ef41985427982250761be8f12a833182c80e43df822a199213fc55904fd0e464458df884ff0054263827e86630cc435a809509ea0f7c08e9419283a18e4308860f0c92004402f824d048e08ac2eb83af0721509659d901b16a55076a0e941907be025430792e3023a508e31c864b1fe20042a10c8f511e62ddaa0fc61100bd507631d83dea837333c6fb5419812a182c1ef809506621ad435584f51a82407439c863b27392b3e2a38b9c87bf02541ef80150ab22b3aa0bc30116194fde2ce8df6a7df2e6c5c5859d17362d945e38bbf169e151c6fb86730506421a9f0c8ed16a62cec5cf82f1266930de4768b6917862d4c5c78b9f01420bcc61b9316a7b74d8490d53d3821a043c16553cd85fe371a9dcd369169937fe5e48b8d178237145e743df812a182c19886b50d56025427a8d411bfe4074249873907be4e7630792e2a6c30a2c9b05335a3ce37da8c4d3351c0748e45e688fd16f10f7e30883c50766462219dc52100210cc61988095067617641ef811d0c1613d46328d77002e380c008433b812a182c19d4ec983e6003c3478ec8a72f0a2c9ed4f7582323dd403752df8bc20262830c35b06aa2cfa709c4f51c261132198c0950c160cc280fd2ab058d3fc612a92de9c27154c81b8447002a09fa64ec6690dee3922567c40704fd23766f9827f84fe17ca46dc0770232259c2f94331812a183c198433d8a8e29ca198c09509ea1134632938f07261064198833d023a4f343168ee707361be49ce87430e624e5c72488db11ba2f3c8248c9d178123761d7938091b721f41d79376867b025419dc39318ca005413f85590be50cc600a827f0ab218ec2f9427f82060464070409584fe0254567901f0d561ad49bf83311c2610ec2a993990882110c46d833d27a601cc99387370e4a150c410878303ea0cec02f8915112641842c4433d91b6154c9bf84cd2552357403981f506660cf43c1822b122a20ec36f882091b7154c46d88df11ba1e0c19d887291b7154c9548d5d03ea0cf43c188db12290cc67f8837d06fe0cc402f84e90f0d384e04a901f0d564dfc13f941927720474709873d264d384e9dc811d159e025480f86ab26fe506413f9403282e14847099326a773506404a901f0d561ad4567804f27de12fca01901d27714dee1bc82caa03f2b3c9bd855327c2232c1be837f0666407c02f53e1a8324dec9cc8acf27c24fdc9e9809504fe1be4a0d8433143e291c99387431399506e9cc93d30c5a154c1cd9037282e17c43ed852125ba0cfc0088f6d11461e1c50886690d0e362c43e88d7150628cc48c53f7a6f6154c567809504fe09541d493f7282e40dc24b84930b12029c86453e1a6f64e642a98acf012a09fc02784cd1aba17ac0388073066640dc4658f6d2832287c47780190e864f82a0cc3bd159d4dee567809504fe0e4c9ba89bb27de4fdca0b88df0a420044a0c937b0f0e0cc44655419889201cc99387430e622082a0bc7810f0a21b419f85f0a7ef09545ee8070a7df17ac2f7886d067e1e1a567c8c3159e4fdc21d827f08824e6404a86ab26fe110ca0b93ef27ee4e6404a8acf0d5609fc21d8441088618eca0bc55326fe35742f58ecb01c2)) (q (ReplayFast.packedGroup 6 0x4eec3a1873128e5520606e8645290151ce4dd8af5051a0cc4a4e93c31b6a20649ce89cd03ee0d0c1b7939ea777350c9dd844b00ba016c0f78af5271e02549ea89bb051a529ca1f921b06de0d0ca398071040151ce146836f068626ec0a1947294a323dc52854a783de02549ea89bb051a1a1c6da8781005e1b7c17254a5801e4e3477982451099528e007819f2719527e2f2834aa777350c225805d03de2bd49c78449012a527c3a3943f27760a340bf814306860dbc90d53bb83de02549ea8af51376350c225949f08924e3ca1f93bb00b60a34a5190db06de4ccc1a180af0c720b341f4884d049e208aa51d43f24355286875881aa77736d49dd549f83de350c57a938f287e4b8aa4ec0dd293318f42f74d4383de025435a8d430e6e5262a4dc33903ee5204372949aa933382457a8331273d350e35a81ef012a2bd46a18f7329324b8a9c6d38d001d526e322800ea933222487c4d4383de02549ea8af51a8626ec35a8739088a016ca39921b0e721114277943ea8e70a341b78086a87f18ec32e4d4383de2bd404a93d5137650fc3a98d4328e6486aa4bc78128ea2082a39c1ef012a4f544dd943f088a016c277809527aa1d4c6a1863b0bde197c06e812ca87f1ad421f837926f6000c06b80aea7ab0a34274839306f21ad41a1800326f6037c37a81f503e24f520f7d3fb287e07baa22c553287616229a1c1a505b907be0f794450b6641f49fd93430aa651cc3a19495a06e50eaa39c1ef288a42c4a39544583de4fec225805b0726319404a9495110e0c14a22549583de4fec224874328e5511672282dea7f74fec9859444a7f751140f790b127f551cea4a939ea7f707bca4a93faa88b07bc39e87250e6e1ad43559495012a40746a09473288940868869020a88b13bc02d873d280635043558e4526a21cdc39288190e7a156c235939d23be51129a6cb890b3a4d32a4ac095066207baa42cbaf16622dcc5378b48a8ff0a2c1808dc710e6051c53f547b96562db45a1879f1c5d50de66794709c8b21c42f88ff91c890cc644190f883df07bc30781ef066251fc971860b0e7235029edc29700e148e6830947b167940466928e02864748e4a1b41ef918607ba05ac0b508fd07bea3f8331290a07bc80884430e464e9c39d87390d6a106437c93db06462e2c5ea85a5063d0c8e9d3832311da2fbe5e08b39171a2d445e487e90ce6168c1788beea92718e432e52a196ae0e7c5b552638bde524c07050118662521439c844509de500ca3f8723274e1cec95081ef1dce1ad404a901129063b14316940d16ca2f1c5c58bbf17362d3c14186730a8e167493154938ab617aaa41d3a716d22f545e58bd717862cec5c794051dde2d4c14182f122ca298c8a15011a0224dbc2f7863924360bf4a3b826f29062132a3bcd7305b5404614585b92021510e2ad9444a5430cc4a4281ef00ee259c39c92a100ee259c22284ef23bd4a862a98ff89e07299c67a8f769ddf151c5cf41ef86621aac781844328fe521435a80952926154c897921b1dde1e0ca3181ef1aba4a8484c821b04ea194c1f852a183fe510c13793d10b113bbe3ff925d254107bea3b8eef03de4cbaa49c3311e06110ca489484a60f4c1c3c154918c7a35747c481131072198a781c331290a1ce43559403088a3c0c3c0878709de1ff40fc91df8c7a477c2f7512f898a44baa47c1ef291b099c1155119898a4462a45cb5305da2df28e7c66301fa473a903c589240e199aa44c28b05fe0b12a39d403088a3c0c3c0878728ea016c009947300ee2082a43c1011c894cfe262933ea90b51fc97154839ea60b6aa22c87110d20b946b99445005d520647594310bdd08e62d385a1173507ae1958327047207aa9cac8a9272951fe04a863b28fb222c472546d801a0354a36805e92d718ec4b585eaa8f70d945aa54799de2298275ac1011d6930560858c14a8ef016406a807103fd25ae4b394310c86239a0b2c96b02c9517e6c18db7158d0cc6a1f833086770284029433186760cc443685530ab631942258449271e0e4c02d805d092e1e043c3922b28e618f4a2f547381c207e429085ee86630cc4a3992e2a8eb1e041278786a8e74d0c31d944d0bd617b424b84930726197c089936a939b00347b6800f139a4b6aa38cb9d198a2d42a37c16902a532ce659818ca8db204c0f787829d1b2224746433b86620cec2a98c65089611249c7839300b6125c2ad945f28d718ec971546991d650c42f5433b86620cec971546782ea0b128e7d1cf0cc532662a390c286774d0c64c863b0675519640b8eb2a8b70cec986945d0b1150c628d8966a0230b24165901107ca199a64ccc65072618ec2f5433186623264a1e808899330cc464c886d0aa631942258449072601743c0878724561ff40fc863d266532669a1945b19323fe481b8497285b04a486d539b91da2da264cd45b06623264a16874704ee016c2748449289a17c4a1d8edb0b1249749e8539586b60caa64cd39b066232643ff925d0ffa4a8600792a125b532661988c990926125ca2d9431087a436c84c9394a8c71a3c0fc8782a863112c1c9805d0f021e14347943103fd518634781f30f0d3e2606880db1f12017aa2dd39b2435510e02f81ff014e01c2a1dc5eb28ba17c264cd0370ea21fe464c539ba8764e6a7c4cf8900dd4e6e31d944ca0132f046bc8b8c8663) (ReplayFast.packedGroup 6 0x1ac2f59333233240da035c1cf012a0cc40f78489039e230c0358f6b1ff226ec04a841909d20a649a78895273e206431c800f03ee0d0c939919903261d3c24b931307ce067c12b419384d6064a44ac1ef0912073c44a88c300d63dac4dd85f101ae1cdc3a18ccb089113a637c8a1b148e287c47780190e6e1d0c3958a0714224d148d88a0880d702540e78331012a07bc74581cf112a471c035896b09d1471e39b8743089216cc53a51998d564f1a86cc8831cb1332e05685b30b1101ae04a81ef1d1601ac274c9bb278501ae665809503de3a2c0e78489112a13a428c85e70efe0e4c81b9273092e1cc42c4806b021643644394ccb812a07bc74581cf0912225435587250e7a44bc8cc940300d613a42f3834b122a49cc0fa889321b2042c665496b8bce0d1414d93c2839f12240f78095039e25ac9c693bf254e471c1b89188a71b2324971938d21f2239c2f5886b0efa0d0a4b5c1cf091207bc04a93d5286217b495391c706720dc44b5921aa86302540f78489039e4f547459431288226ec2f88ff900e20ce43c288c30ff64c9aa20c4e907263df4939863b243550c604a81ef0912073c9ea86ab118618ec8cc921b09d249ca9eac33511924e3426692a71442291c0fa88ed12d6287a9c6c335271a26ec7fc807127a94e3619a85e7068a0d1c14d81fb0efa01bc61193269d1736d42f38d428eff21bc2f3877e866b0a64745406b85360cd4038806aa33317c419c87869a870a646a1496b8ff646620e7c8c303de1224a188f6b0be2035c7fc938d039e25ac9d39441053251a444a809508321be490d8639001e07dc137834306e2017c277884d0fb63d4ca28874727ba4f5c4768bc1171a2d445e485a327bf4f7c712545394ce4c5aa28d21b0ea2061424b90db02a60f9443382de8327064c12b5431a71a07bca20829928d2122404a944d0bd65144249943103e2514aa34c6ab0d6a51049c681ef09120a6404a94691ed617c47fc947303e20d0c11094a32903144c290884ca8e7035c14c805f09de51caa34c2990bd651444b3943103e2143ca29c343044221329c6c96b271951462f585ed09d2511e06b805e92d7122404a896aa88312240f794011ed626ec7fc80710c76230c9934abf805e2afa934c0dd0695497e14d8872a38f12240f7925f254d073e24481cf03de2a9e34391c68ea71c8c97141cf89121d4c0f781cf0e5a513481b8ff9112a1cbc22489bb012a3b3c553844700ba061414c863924d12a9e03893271efa23220e7c753091207bc04a9441261a037406f9447154e514439a81cf28991b7e28e85210ded073e0cb868b053218e4007926903ee073c12b86df10e5514614c930d01ae1d5421e805f03e20d0c1be92e2a88f222431d9468a8831d4c24483930bd64efe31d938ca7770a64934538d91864b8a934c68b271a0684007525f86fa232a8d7c1f102a51d4e0f784890d56471a244c1ef012a21a443885530ab6497c1c991af118649a42ad925f0aa61d4c73084490e864f0c40c848907264e3c43881ef012a52749ce89cd03ee0d2c2f29332a4d31d4c04a8330a4bf154c3a9855b10e221a40f780950e7a500c8d7886d0ea6154c35a901d09de398439e846b28061cdc43881ef012a497c934881923be4e74a515271977a23bc5e152698e6e1ad4438886910da23945fa86431de6207292fc55b10e221a479c4e618e4a1cc42244753918607bc3a9925f1cc2154c225805d112a11243a38185092e0e4c9c79269293a49c29bdd441167149c6438886d29265292934c5530ab601c40379327277d39862a98449092e4e3c730525f812a511c97151af9b6a3ce28bcc07100e601bca044c45979e1f7c5eb47538ea6125c2a985b88ea7156c3a98723118640d43a988c30aa61c9ca0187230d6a07bc04a8db525c621c4434886d2902311474a926927193116438886910da526c1a581530bca1b8447547538d6a156c4388869012a311479c81ef0aa6500ca4e844509de21c4436875328e63b123a9c553280607bca4e844509de1d4ca49887110da4eea622c1ef087e49c439c855b206a21c40f7809528a218e431e85e5188a003a747c1f100bd350e0fe834a912b07bc04a828d1a86225427a8585249e0de457ace8f26f5294600c8a51143d22566a191790b6641f405480ab012a0cc42a981ef112a2bd48d79037088e51347fc805d09de18e492f93c30e8a05fc70490c8a4bf0a3400781f706860dbc86451af851a10f43a1837900be497c9e14895851a1aac35a844310e622548d751799a86154c8bc849703de160ca53828d012a514aa54cb710f2a2dd2a53c6b508864dea8bcc09503de350c57a9178954f28845538018a2f350fc2a9828d22f150fe2a98589294e02a4a54943f206e1d4401d944d1ff218e4a55807105fe51daa55c28d02d6003c0fb819304da0d0c16081d4a87f154c2c480ab051a124c21e943f06f2017c1a1800303ea07b40f880dd264e5002a54d4a7015202ac2a9828d0e9610f41bc805f068607d40f893c30c765002a53c0ab0aa60a34221837900be0d0c00181f503da07c406e940127ab18ec9934d4383de0a3404a8d4309ea31941bc86b500060b2c9e980df015d350e6a1849708921ad40f7809527aa26ec14694a7112e36c2a53cd43092e16e2a39c63929494eee00781932719350e0f7809527aa350c224938f0912))) (q (q (ReplayFast.packedGroup 6 0x461c58f8bc317962cec5c7867308b20bec01a889114ce33d461a848108fe1b3c98a850509b62fc4296518781361ce439d93a70df223b45e08bc916722e343f4845905f600d47128a3712c20c6c8c351f1a4961afc0bd81730dea12ec510507f8fd228a2499c157050a06244994d77898201ca590c4c10021000e0018349049a08023a9c7390e7602546bb921b1d8a14fc29c87531c96035c590805e8ea749cc4348753288e17b276dc8f1179135de39d80950c1a184402f921b24e61d4c590d21b074e49cc149834303e208649fd475390ce21ac35f83a702f62c82355c225068d10c65df881b178d073e1858a7e812b0cf404a806b09ea182c8f84095867a073c04a84311112239224bc559002203742f9443180d6183c76d843100d613d419e844d0e5a4b8a218c753067b01ac3078095067a0cc42188edb00d613d4355844d0896156400a8497271e0e4c0e785f30c224cd2218cedb00d613d4355844d067a1d2476a844b0ab24e3c6bb839320fe073c04a85f30c22037402f94351032148c008939f288a10c219ecedb0d5601ac27a844b0ab200542268497271e0e4c0e785f30c224cd404a806b09ea3b6c355844b0ab2073c19e83930be60374a34940b00224f8640488e6867b01ac27a8edb0d56112c2ac81cf0c220e4c2f98015089a125c9c7833d266b03840898664867b4b8c03584f51db61aac6bb83930c22017ca1a844d0bea025420c86f90e8e486c939827504720fb417382fd1c924e9c99a8b9b166e2ed45a7816106794cd69f0933497bb2de41b28b4e8d5701ac3078bdd012a0cc435553fb85ca176e2ed81a68d5701ac27a81cf1db61aac9fd8559080e10d45ee8ed5002a02542f9810301c2017c03b8113273e490444b83ef04420fca9f7c21b11892f76035860f17b94cc63088657213f427c02f4bdd839e2f7404a947c97bb4b8c35593fb080e15640e785f3002a01ac08180e102263b6c27a805f086a005c35a80950df24cc45ee8c011076086c1f8921aa6634e9c2f9810301c2044c03a807709ea017c2fa841927560814411921b04ea21341f9822b0a4a0b9c955933127de08e44488a63199e23b4a3846ab839e02543558c0b283a509c035541d8d5650740e794699a4a4622355c6b50d563b6c03584f528d240742ac93c6a8d301ac307941d25c5516e32c83f0a83b073c04a873728fa3b6c0e7806b09ea1ce4a0184450ab217cc081805f283a3b6c03584f50e72500c0e784450ab217cc08186ab00be50d439d93a70bea025420c86f9243609d493983ed05ce08e40f7831f11da4cd699a8b9ca8a32f2ca1ec8f116e94e7629c939ca86719ac48c540b900e239a9eec181272309d4939822aa3e31c94398844c839f073c04a8331039e01ac27a8edb1daa183c32491b19faa4e7a76ac7370e861132745c21b0f0d332e93983468bb7092c66541cf80d6183c0e745d9901247c20e7d46b0c764ea403584f50c22017c32681cf27e218f476d85d90bea025420c86f904d23a2c22687470bb6486c8d883f325560d3417382391daa07ba2edc06b09ea184402f85db012a4e2e14981e89d17073c2ec863b0c5a4e2c03584f50c22017c0e786b50c7618f400b8e8a9db7182c03545d9839e102c03585d928ea4fc20f7d3a928662f520e7c06b03de073ca13943c839f13d4305844b088a1ce4a35406b80d6156420388c3039e17aa21cc5b30cc1073e0e7809506624f749c8806b080e102c0c981cf012a502c2038559002a10e49c78eda88734fc403c84070ab2005421a84390a863b6e9cf8edb0be1508618582c49db73b6c75a80fd112e199aa05c43b0ab2502a43bc88710ed4fc631c863d002122569f88b748863508400b81810e9e10c444a5445851a0dbc18594418686090c1f654318ca20fbaa14cb8716662d2c5cb85470b4244d2a10c6b508722256939889500bd503613783f09d6b3ad476d539180d6073c9ee9390a81716cca2d4e5f97922e345e0944b1cbd4e4620385590c7a1d0c39b940b272217c2a05c5b328894f760359429039d4f564788b7116da2dcc8b88b6aa77f2e0c2d58b92a71b23c45b88b6d16e64a468ab8b6a839f01ac2038559039e17aa76ad31316ca2f4c5da8b37169e4a4476a531391da22445b38b51176e4dec65243eb84ee0c0c1f541cf80d6101c2ac8015039e4c4c2f88ff91caa23229c5d21b0df21ad421a843b08721c8c39d932726c2520a993d40d178e2efc5c58b9b0ce61fa43735313a8d6073c03584070ab2005404a85f11ff23b6c72a863b01fa46c490d52d782aa4d828e3c2fd05993fde4468ff6a36318e41f8826f0021073e46181cea33328245ea912f979a23dc5bc4a09a8424b5a21bd21d11ea2dac5b6940b16e507465a181611655073e03584070816064c2ac85f101ae3fe400b809528d618ec90d932704de073ca2a84ef0ca649cc1f841cfa25e18ec9d48017264e51ac90d826f0c5a106437c81d1271e21343ed81cf08624f74a0693d6839f51ac993921b04de073c04a805f089a49cc74587471411074689780170c764c9ca35921b04de025421984370ea2017c9398e8b03a20fb2897c63b002e1ad421c805f1d17486c99392731129332e122822a9413236c1a1496b86e222560f6948c89d3151c6bc448982c22cda0e7c1ed049e4e2c02f41938ab23fe48979475002101ae0f78489039e) (ReplayFast.packedGroup 6 0x52caa5ec7b3012a52ba532c68d14c952ee95594b710761ff43ff8f6d0252252aa5cc18b0fea2332a5bc541296a1ed484c54b580be04ac8c254b383ea017aa58c78b0d4152be3d984bf0c1a13eaa56c4bf09f5461e2a985b1230d384637c84191c220cf2a1fc5530b62182c2c38433287d2be610c8af8a95710ac3d2869ea94f183c94354a589ee0cf2a51c3751191520e81c90eaa8af182c893543182c23682a15c1132749507e2b682b6a7fb32ac1e553f5977a35bc5e2530982e6460295cccab05bd4ade02e92b8a3e3166c8da86610cba04ac29f805ea25f2d7c3f48b6080d701ac8978bd52612422c5e851e9815244e28adc41b1e3d44be0358d352116282489750338aa640ca882c0770c7a392a845c7c128ad01ae03592e2a053240c4f24e7b85161afc43386852301288635987b92351234e8ad8e7b033e50aa0d8c1030be501ae0d88bef00d61a043d788d314421afc0bd8173245612fc263805f256e441450f4a2197ae2da439c8b8f0e761ebc3408bef274e2d4c141835b0d7e2f5459d8b5305e21be40aa82af1906422a469c06b0f5e1a040d88bef11a61afc0bd8173245612fc263805f23d228842ad8291205147a65f788d300d61ebc34086bf036205cc340817b0f5e48ac25f84c700be0a2c90d88ed05fa4aac52380a5058d44162ad902981aa4fd258ec5530156507a469c1b1270a01ac3d786810e721cec5f793a70df22c745df8bd3166e2e2c5a78b6506b6486c4699105169e2d94141850513522a0c9fe8325018a07843c187db0ffe235c7ee862d07624db2469cb4f16ca2f4c59b87af0d02235446991e905de40a28f4c59b0b3a2e6c2a99186a0531164778899920512a161d289f115094416177899d205331cc0aa86be963b01ac39c873b274e1be490d921711da2b1458d8bc116722e3417885af1122299c5308c35127e116458e88d10fe644148044b1d88b23bc448c86d70c6a2c7273dc14922b51dc61ad828306490c7e0c5902880d71ce439d882503624e9c37c806b24360c7c5e18bd517962cec5c787710fd61fb45c785a31786116458f83a513e20bec01a889114ce33d4542c47f0902136c29647718b46389461a8a6705f6325218fc7390e761be418f8b39171a2f045e487e91c4a30d45338bd30b4647a218fc7390e7620945f786f911da0c7c5c585a5177e2f1c3f48e25186a2a1451b899705fa0a2c77386351c5a235c993854507363bf430582df0fa216342c3943b10ce02a48f886bf0bda0b0ca18431f91da2e2c2d28b651dce16ec5c58bbf178e1fa47128a37063628c451e84590ce62cdc58b831f006a120426d852d13da276448291150ee131c61cd8e7a97df1ac419e406b8e721cec0d886f929462fbc358806a97df1be40d8873b0e72528c9d38bef17aa2cec5c78b5305e231c4845ca63211531c65ea8b5316760bc45eb8b6906b60a0c5e58bc3274e320c8b282b10a8a026c2c6948297df31c45f78bd2a11716bc4484c7191da422c5df8bc7166e2e2c5a78b650aa61fa4141835b0b1a026c1778e2518e20ac2a51d3a70c16520c773908b17822f4c5b38bc916722e345a88b9d050619cc17885a9228641be8378a62a11723b45df8bc7166e2e2c5a78b6517361fa41ad8283211628c471241b183624b8aa4dd2a70bde21c43bc8348a92f0dc410e8342836306c43e187d101ae486ca49d2731a430a4c690548da36a3b129d8d24f1ab935de6bb93b0a8f3190c61d547388b22e320d8c1b128af183c461544787760ee40074e0185363802a13c559098e105c3c0851f292d06c60d892e2a83f493c2c6541d8ab217b42f580d70976017a9fdc0df099a46be0f491b4a30b46d424c46ab86e23a548d744998cc6126433041b1812a1cec0d886810a0a379c9fd92db0c7a1a042828de725b6461434085051bce4b6c06e83bb1a861afc52d86ab02f94fee9fd81b10d0214146f3863d28ad4fee0d886811bce141439d809527f63f74a0e9185851a1afc0bd81732309507634085051bce3f7435f80dd14b63004a0e817d0776350aa0ec22502e20d2414d8a209fbb00347ee540b809e291a8c2d1850ab2156c037518581ba245495385f3097e0eec8c253fb83621a046f38505243623b49e8cf6d01ba0eac9b6c129023d492e8da92a69bcf1ffc6f351b58c1a507a89fd1b502f91416262913e83631ce439d80950df21414316924b17862f2c5ea8b3b0ce6486c31c863d25b60ee4137829303621514777860b0b0e163432893d107e2093c1b78d979fe60d2a0d8cbc3171e11642d18d791b2e28144cb87db19ea30d4534884d26da325429281b10901492e282862d265a1ce49d380950df2492c9fd8bbf17162f1c3f48e25186a2a1446b921b264e0e6c30586390c7a0dbc2a98be90b0e037c328940d1fb94fee316921b264e23b430586390c7a0dbc2a985871eda194499ac3a92819492e282862d265a1ce439d93a7012a1be4993855324962efc59b8b8b17a62f1c5a787e90ce611647128a31190628f430585870b1a166c04d8a291fe6218c2f882ef0562129c45d8766a4971be49d3862d264e025492588ed17822f2459c8b8d16a21fa4178845928f22242925c5530b36461e30585869e7f167479f5105a05a217c8824753920a263c13245058ea6154c39c873b104a4e9c04a86f90c16244426685eb0b0e16342cd8ff323e2)) (q (ReplayFast.packedGroup 6 0x22442b086a280a70a2469b8052840b194493e4053840a0a24a53862d194601ac47a93a70df22dc45b68b7315ee2a8459f866b0b3e151c044921d086e22ac3f4874714523c1c593845b1122298c5438ccf190643046e4805285130814316806b11da4e9c37c921b17822edc5ce86390c7a19ac7b6859f0a8e09bc144932d17924f049938a290e8e1504227845b16720ebc19f834d0a621a645a882f126251a6617e92ab07e6194401c94a5093914c62a3859f16362b14939836f09a22d44178889114c62a1c6678c832182014e65d8bfd00a50cfe37c83f107da194417380391122532424e4289a436081431c88ed0c7a3db41378b9d0a8e167c0358bb7178219ac31688f5274e52f4a6087ff23a64f445b382890ea22e3422c8d150506485c955818e851309bc9e888ed0df21d1c59c82fb075e0fc41a692ab262508161028d37040a529c651806b11ea2dc45b68b730512022490e833f118620fca46433f967e2a8457b86f90e8e15047838b270cba166c64a8a6301422a1c6678c831b92014a144c7c911850816651806b11da4e9c90d8bc1176e2e74144938516ce08142988bc90d321d1c5c691f11d96544458d8ac50df24aac19f8b509d971d1c765812b2a22017a19fc33f262e30e465d525d8a7e025427d884d1fe212dc4114ecb84ee372e18183f48a630814476921b194652f49ee805f025653ca102c8ed05122d9c9c2806b176e2f045ce8b1b158a486c65193a70df2081c02e8ecb17921a643a38b8d0b5e0814955833f16a108165c68bc904ea081c5b39385173a2f0458d8ac500760cfc5a894c3040a061c3c58d6f0a62538219fc66b0506028498b82f3227a298c5438c831b923e0c00d8dca840b09d402e950302ea530c19f822b032a081234cc8ed05122d9c9c2806b176e2f043358b9d16362b149d386f90ea22ce434c859b05f6151c64a8a6314ce279461a828729725282765c05d16ce01ac5db8bc10cd62e749d386f90f6a013c9ee8751171a53ac2d7842916a20a0c765821b24ba04a433188390f063e2443685eca4bb2e3402787b5178253c4523925d213214949914ecb8f6a09d4335833b0ab64c5c17985ed14c6036c2b48ecb02aa523a9eec499296e04a43fe87ff1ed90a26476921b19460a243a393dd2816544402f80d7291a392c28785eea8171334a5e804f254e017c9398a4710e2035c0fe8348a7bb23b41448747171a16bc651806b176e2f045ce842929ee2d4498b943714c50cee02c8dd529da502a144c31311da01ac5db8bc10cd62e7458d921b19464e9c37c87511672150424c865d025604a42cd82fb192a298c5338c352972533c5f08289297a4f74a5a4289978219ac6418ccf150e151c58d8ac5265a2f249e089e51b9240e419d8288a7bb01746ea81f529e252ec9ee4ca38c1e328c31685f500d623b49d386f924362f045db8b9d0c7218f430691b50c9a09d47b6859f12422e343a393d1075e0fc41f9834d25560b9c98953d1a4e60ea41f84ca38c1e328a998c42929d1328e03593310ea24f442fa88ed0df2486c5e08bb7171a2e7430691b504ee16bc21495151792328c955951699472e3401d94e916a20c240ba94c3059a061c04d8ca31add54565c685af178217d4a8a9517a9d22d42a8ac6111baa09dc8da860d2a064aac0c7827f29da539c52353318c1e4cc22b4ca87190615a44f253318bea01ac47693a70df2486c5e08bb7173a18348da82750cd64cc45e486990cae151c6b88b512556252a998c60d0a8217d447686f9296e1ff43ff8f6d025219941d88547266235c49559216a7a323b49e8860f00d61d442fa921b17822edc5c68b9d0c1a16bc21494e916a20e9ca815513802602baa74d4e9262d530e184817503a94f46307806b11da4f44724921b176e2e745e4860d24e61a641d393308d3315045e0874716721be401c82fb0b5a32545318a67150e30d4708869910354f4603593d10ea2183c90d94bd0c2246d413b92731baa07d4a7694d71c02291a9e8c60f24361504a5e861129861ff43ff93d0aa2314fc762550f8aa6161aa86c0a11695542e042807f08b21202a59d273296554262ce84e8aa0f298449f84e885530aa42b95505a97a540aa80c2732a01540e13b830925560fb2a5ec53f29795406184838107d953fe3ca94fd8852247a065c0cb03d553ee2ce8572a95f16945c545778aee15bc0518dcaa923182ca57913926de02ac6ea9490815b035c05654f986ee05d414682c4a9ef133402c828d06ee05d404354f580e6132aa78c68f0a0a53c40074af182aa2bc2a79c5b90cc153c63ff9462a9df154c02e860b1222013ca48936f246d53b60b481f3045553ae0ba805900ba0c2495594e3291e0b3476580aea9d3298c66780a10aed539e094865924ba2132a72c68d098e2972a71c129031d53865e08b8d173a10a4928549b81ae46d4a4d94df820e198aa6ec4bf1b69536e14d8098a9b3480425f8786a9af1a3426385051bce125a900c28d2402017aa57c53f295d53567b488c6a9a72d3c1ad8bfea9a328fc62953b181ba07a49d84e638d1e0a6473153fb85364feaa67c7f308ba1b3aa66c3a907563f72a65c3bb07723f72954d24f2551532661c8e10a98f0a341bc94b29fbf00347ef54c59ed2232aa61cdd5281d53069c288a316f63db493994bf8ffe09bc1d491d307e152ce1a2834301ae) (ReplayFast.packedGroup 6 0x14c5eb806b19aa18348da88db1dc222943058b9f040e17d4189836b074e54021b5ccd500d6014c5dc8bd5274e2cec2d682fb053a0f245e1866b15922c7c37c889114c62a1c6678595295622fc894836a866b133419a804f24e6287c3d994dc91b70dc43da81f529ae38049c8892d143e05a446d834899ab486c66a8f7ea11f108c2b289e5050e300a7bfcddd243524b62f080df28c2287a19ac4cd009e287c0fe8299066a0d2408c80d71baa53c219dc2990691014e03593a700a62efc5da833b125a34dc31686f916f2183ca538b4f15ea2d94457839f011248743f488d7150626745198a6f1c4a2cdc3a38b8a925b24b419d8cd58c1e230c5ffc83f29be31ea57ac60f225924b66ee833a886f04747bf4393849a0d1219dc06b00a62ed49d3921b17a60cec1c986390c7a3f7457a863d0c723f74316834d11462efc37c87470a822cdc21b8bc70f2a24b45b28cd5211e2ffc5a7508fa55610f48c34cd58fd21e54451866b162e2b045cd82390a8e41cc5148a3f14ee2a0c22e8769117e235c0f1908e93ab0a0c4b2492d8fd209bc33586f906e249cc1b794cd236a2d3c70d8a2318de31446b787670ed2061c25381e104ae20cc04a84fa886f1d1c59b85410c7a18e47ee826f069a52f43ff9273255621345b28b4f0f162ffa1c9c33b069a014c5e988a3243601ac5da8bbf162e2b049d386f90b7627545c58437178e1e543f4892d177e2f1c3f48bb50f2a228c1b89273072646d4a88492d96ca24b41c98b9a9947129c2f7492d8fd21e54451866b085243bc9a0845708a6288c6158c5114f21d9c3b488bf03c6180c300892c886f486c03593a700a62ed419d89d517162f4c5df843722ae2e6a4eac34d17a6228c5df866b162e2b0437c874728ae2cdc5cd8ca3178e1e543f489d516ca33540958129047241cc51f8a7718a622fc25385f524c541ce2a3866b144e26e45198ed1191a35bc2118f1e99ab515c5cd8747166e0d3424c91850bea0e045a782ef19870a0c8a649d5869a0dbc5a781611c3628b405082ef13a9328ea2b8b9b297a49cc95594b716ca2d3c3fe87ff05063f74094854709322594246c5f5067b27cc8bd433ba43601ac0298bb506760cf431c863d1fba123457acdab0ea1123631e86391fba09bc3058bd3177e1d1c2a085b1166e199c2b08bc70f2a12345df87e917a61e5459b88a30cd60e9ca1f8b4f1c360a4c511834318a247422b0c26f0ffe474a19ec33b00a62f4c451921b00d62ed45df93a70df2515c3a8833d178e1e543f483939716182c2a98bb5177e19ac2f584a70ece41cc712433da8ae00ec3058553267e013c2b085ed289a40ca19dc05317a6228c90d806b176a2efc9d386f906762f1c3ca87e9072618b431c863d264e3f743a3854104de2cdc19e848d96ca0ebc1f682e705fa328a19ecb9b0a8e18e43168bbf0cd61be4a6683f1025608e4514844f040a106419e90c309ee0a04a4b805e8727014c19d806b176a2e6c9d386f907262e2c21493d6872701ac0298bb517a60cec5e3879524362efc9d38747166e2bd45b294d300a6486c2a0806b17a60cec9d38bb515ea2d941c98499025604a432e848d19aa0bf466183ec99ab20ec13782751fba017c25b852299871504035805324362f4c19d93a7176a2bd45b283930cba123424c812902560f841d78fdd1986017c92e84b719a9330e17e828b19853b2e9b0816f2301330e02e92630a362134218c22723510e4e3a38b37176a2f1c3ca8bbf0bea46d413a8cc30cae04a401c823929a609d42a08b9b0df20bf41f683af1fba10c424e833d072633564198522886309d4227851f08622134518923f199e026c6ef4cc387ea252c1738ca3969e0d6c8c94af58e8e2cdc5df8bc70fd22f4c3ca8b1715821be457a8499099a04ac05783a719462d3c70d8a2318de10c4a5c948299471fa43ca88a30cd60a341a181e10ed228fc5138da117fb05548e34af58e8e2cdc5e98bc70f2a2e6c5df85f50c2218348da83a727f602bc57a8b4f22f6335470d4af5851a2bd234cc1ed06850cee029921b067618e431e8fdd04de1ffc8e983af07e10cee0298b9b17a6486c0358bb5177e0cec8ab8b8a8ac309dca5e9505031e538c677812b2986017a298d1b504ee18446ea94ed2a0a063ca61827f29ce00ba19dd4bd296e20ec3fe87ff1fba04a41d883f080a7014c19d833f8c2a356c04488c318f63704080930d22710cee02988ed00d64e9c90d8bb7067e1d4419d86390c7a36ac7b6433b8676486c47693a700a601ac5db833f171a16bc5e086f9086e2f249e085610a622e345e0866b0c161be4955853f0cc604a47128a31150e38448f48e55122115865c68bc106de14c69ef8b50886f52f44889273255604041cb8dd529dd0cee90d88ed274e014c0358bb7067e1d4413b833b0c7218f47b68303075e0fb219dc8ed243601ac9d38053176e0cfc3a88b8d0b5e2f0433586f906764f0421b8cc316a110de9e08bc904ee2e345e0866b0c161be4184818f29c60fb40958e2529120ebc518815502ea3db45438c6b00be14e4708878b096e13ea19dc8ed176e0cfc3058553009e2444a26833b292240ca19dc277099a0ceca05433f978219ac3058b1b158a1be43a394570a8216c459c862d0cce0bec2d3889114c62984543917f1c22113c102428982c20bc41578569133e26645318c2b12ca)))) (q (q (q (ReplayFast.packedGroup 6 0xf141e19330a68313ac2f95331a8f223840068d8b001e00443ed8a1b1c4a2842993cfe506b648a23b8c8a90ee14c4e6ae913902324dba986c68126fe1e0c56186be8363131498681b117d5229626288a494331fec3d88a1911c1384e709936aa61b375428252f9a8fa222c1e283c328f23f724eac8b313a94b561788a8aa5372c2ca858afaa48b222c922525d801e00445035259877a48f644582932489487e3cc8a5889d313a45c143d191160f428e8c60f23a113a65d784e9172548765bf8b410a8e275290bcb5f16ae4d746bc51f1972a50cc5bf4dd1a65e00446e851d1a3a221a473751d191c220cc4615185911651e48c251c78786238a8c2c88b11c22394404914f878a3db25fccbf913c944a609586629f670efc73180709f63222c80b4b1d8aa617b49b7858c882310442354a199432304446141938d1a131c0c94a658f0621bc1a54a1980b21fec43393ef2479236e02c8b1c912321ac163406b8ab22992029c09b1b7d014637c85bb274e01ac029874d0e9606a423888db116e3b1c58f8ac917862f545dc866b1412183c96a8b5305e6169c4488a6314d22a1c6678c8312c238448c38b9f014233148bd801b0856108c50c8bcb197601443034a19916e1be42dd8a190f162fb435080e702c6181a4c7cc03131d3b1e029806b1d8e2ecc4798bb49d8f236c03580530e964e9c7d98bbf179a23dc5bc860f1dee19ac3f1860f12fe2d3c5488bc70f1a22ac58b86f90b762e6c05082390a8e35fc2158ec716ca0a0c61b898b207e28c451f845d1cf238cc62e9115046e3ec27d9c6f911e628245de860f0cd625fc5a69129229e1e2c7d98ef79a7a3bda7d9cbc51156508c1798bbd0cd62c4c2dd8b990b5a22445318a67150e28f461a92511b921da43b393f51036108c11b85071f65453e307897f169a0bcc37c80951192461c1a6837517322d8c05085ad0506453a894c60f12fe2d341798a191e46409c5cc8b63014216b4457828326ca44f2847c6150aa6231c461837b1ed213dc276943b22712866307809514324b927bfc66b1efd409e5f6861b181e231a7bfcc6b14161a7a78ecff326193ade667917a9b7b0bcc59e4cd583ea380265ec0df00e530de4578f1c97fb089411081d495eb035c75b9200943314eca56492da43e2aea46dc05325c5229652e92a88d970ebc97c46078096286430345318ab2156c94d436b85e62d320f7c105020e0b1a02acb9911de2e72029c0551a6e015419f805306d61d1c5c7805503de2f0c5ea93a70df24df45cf862d294e522ca83889086d7014c9d3806b17aa015459d8bb90df2529c5a982f10a622244531836b1a6e2df2298c60f0b364df48138d5b09673704461436ba94e2d4c6418a6f15ea2da219ac303074e0b6a02ac05300aa07bc90d86390c7a36ac96d428985e62d4a02ac05317ae07bc0358bd5274e1d4459d828915ce2da490d8bb9178619ac37c86390c7a150496d833505f601542d3889114c62a1c708918680ab2f0c5648b1f0b762e7c9be8eef112219ac5318a6714c229a45438595186a24fc6eb94ab24a20dac21188bf06be0152144d21b00a62cec035875117ae07bc5dc8bd517864e9c37c86390c7a150496d83a9066a0a24a1f8b5305e2386c61585a70d950a2659d8bb917861be49be828916a60bc465e8e1a866b09bc3c58ee10ffe2132144c6390c7a4b6c1d4828d06de0bf4a2041ef99aa34dc0f78053066a2da45eb8ae719aa01ac5dc8bd5274e515c3a88b8f05122d4c1418bc30cd62b2458f86f905e616bc4488a63150e320c4f28dd924b236a46398d9302b62fe2144d4570c16154c14492ab070614fc331812909660054a2691e8896703844884289861209dc30594e3031e0fb4095828b075e519c16392db00be4dbc25b85ee83df014c19a8b6917ae2b9c0358bd50b7607bc3a3828916d22d4c1ad8b9f171e16a461b428980a601ac2dd8cd517ae0cd45738b69051207bc3a384b32a224aaa259ccd5061209dc3a3805329c60fb41d792db0a723b120f7cb9f17722f0c3358bd515922c7c9d386f9167616b417d8eef1122298c5338a6114d22a1c66789e5186a24fca558dd7050e0dac0f78dbf084636f21b5c66b13ca0a1c54394ab0c06364c4ec908f18063b5c259428980a62e7c19a8b6917ae2b9c0358bb9178619ac5ea93a70df217d41b58b5306b60a0c1448b3b0e8e2e3c2d4933086d7014c5cf833519aa01ac5dc8bc30cd62f5437c860d236a4aac1b58747061205d45c782cd0076501c214809b0a623bbc9aa436b99aa46d413a860d255617d40298b9f00d62ee45e1866b17aa4e9c37c8751167615042d6894b0cae00e417d889114c6299c5438ccf186a384424e844f0d9e0bf43ed884d1b7e026c91f433580a63354035836b066a154c6ae94570bd61d4481b8277206603741b7830907da44e4a7c83a90dea12dc96d433580a62f5c0358cd506d60cd47708bb9178619ac5ea8b9f11b62d4c4528747171e16a46c28c2b28a5236e0298bd700d633541b583351dc213341b788db04ee0c241d383ec91b7014c5cf8cd500d62ee45e1866b17aa4e9c37c87511676126409585ad015e0bec4488a63150e2ff4350436b80a62f5c66a806b17722f545e185f50c1a46d430588db173e3b841b58b53114a1d1c5c79407266122965dc8bd517864e9c37c8b3b1c360bc42d68cbc86d7) (ReplayFast.packedGroup 6 0x2d8a18bc74b0872408c5e0831716be2d241ad82830e961cdc5d78743170a2e5421487451f6e2cc218bc74b062e1d149be50238e9610e43a58737062e2a248118bb90cd62f5c5738b690e862e3c3a28b3b0df22e7c9a28eef26fa53a45a950238e9610e48118b9d0e961cdc5db866b0e862e345b3831715124e1443e87450df2151c9be8b5126f60a0ca6850238e9610e48114c69910e31a2811c74b062e2a249c287370e8623c48118b7125222db2811c74b0e8652f43a2873720462e0c5c98b5d165e4fcca7c50238e961d0c8118b5922ae2d5a811c66b297a21f43a287430df24fcca7f8b2916fe48745a08999204553fe43e845922ae16945548aff16562d0c1778a8b133e266461a917f11a250caa7ccb4720430a0c81054f7a21a406aa79c8f116d941a66679068a6fb221c1808c690ab615649be8b0ca9e30a0c8438cc4a9d30a0c0b094d192ca288c6364af18852011c1408965144627cc6368af10ae5011e21482c7058a026c0aa8046a7e70c2c4438c6926c2156c2ac937da1ca4b5e0a0802ea5730a2c95c4c698602346c41fc28b230120ce63486130bde038408c8cb8862f1d2c18b85530c1616cc32e8587107e025218bc31710664b5c9abcbc3178223c45b952d78e961cdc18b88330e8a1d0c37c85bb1c924d1480f92d717ae2f245628b1b171a2edc2a3859d08b24f042148dfd0d9e1e5c3cc8a3120e7333c83952d7a5ae2e3c9aac8f116d54b5e96b8e1317714b5e80f8e4926f9407e5ce8b6d1e5723c45cf4e1391e22dc2246c42926ad0c5e419874b0e8a1cdc3a186f9062e10e49a28e491dce12345d78bbb172a2e145e084290f2a151c44383051e56430a21cc5530c1624442d9843926aa1622246d3451c923b9c2468b6717ae2f245ce8b8d278238942a38a31186e247665c8b50891b0c144438e49091a2ca45c38b8f16fe2e0c2a38f2b0f2a0c14443896522ca288c5188e1b1ade2d040c393f2891b0c144438e49091a24645188a87123a151c79589e4923b0c144438b97172636840aa8b0d03a112364438e49230a47442a3842919720b7c9ab828120cd0c5e3a588330df21d0c39b8e1325ae0c1448e93451c923b9c80f86f90e961d0c39b88331c264b5c24687db123a14e403b93451dce16ec18b8bc9158a2c6c5ce8b8d176e38942a3859d085228c448f8ccf0f2e1e64839c56f29d215ca18bc74b0e864d1439b8e490e8a1be4a6894f116522e1c5c78b7f16ae1e542a390730bea53cc5118c2b18a2259453c8769062e22faa79c7951b42386c0aa9361168153c672494f2a5af39249a28ee7110e0ebc1d88cab24523db4007800d00223f945298a11140e286c141854708521e548614e138e6e1d0c305891126260464709448d923a1d2c39b883321620c147248ee70e861be49a2848d203f2d7c5d78bbb172a2e145e087950a8e167421490c31afe0a04141809b203e2d22246c833268a24743a587372162392477387430df212345b38bd717922e745c68bb7278238942a38a31186e2a1c5a892d718d912369a2891d0e9642c429c80770e6e39243a287430df253c424694d1a68a0c144438e4917722e4c5d88b5d26b2151c5189165186e0a045a3936116332c6463e448d860a42c444394f316522e1c5c78b7f16ae41cc8da8275213208a41fa865719162d0490e848ca0e71e5457d8aa50cba198c2cd812b24c641cc25394d0a9e742c448c937d14622e5c5438da102aa4d840e854f18e9642c439b8e490e8a1d0c37c918523a24df4a4751ffa3fe2d4aa47cb870fd22e3a9bec5470b3a10a48ab912116764ce64e88ed2a3a34ce45dc5185972e1fa45cf491d80ee016c30684b724c520ce3a5888311c220cc04a937d0e96220c47088090fb651e460587370e861be48c283c505b24bdc6c5800d110228445038a1b29fe294a3a5c05123a2247450c860f291e1d2ca77c7b7118553b610f822507e12476028891d28d153ae2cf8b98a6d70ed41db936b001e00340088f20923b474402887fb1239479e2cf91e71b7d539e47d8b6ca987154c30a8e6ea3a3530c02891d1294153763e586191185474602891d129854df6a31883926f9530e02894c329ba461447d94e6a8c7518c47354e981ee181aa73c88b1a4a4f744729479078a361aa70c53f25555376a348050a9af2d8c47c8b66a9a72f1447c8bc8a99b2ef447c8bc0a993116481f54c3a9864be402854c397a6404402854c1850640faa5dc9f722f5328e459828310ca258c4d78a4127da3b740628ca2984b309455754b7876a0edc7ee4f87a6a63e1a0b8c7cd02e21afaa5acb6d1c1e2cfaa56c51b099550465af8b6316ae50445b053cd82f24f32a50c60f1eb651b4a5288690ab637744728e5529423eaaa52c60f1cdd528628d85eea92301dc00a84c101c217caa47c60f09323d6c408881301fa17bc3ba88c29eb7183c7ad8e6ea91b2d1c3358b48a91305d4a44548396ee0d3c5a6546d80ee01d440e54638c164c4aa30d1b5241a17aaa29c67313a950fea31946d00e13b763398edc94bb131452e514f9116239412a914ea86f0c2480f4c25897e30929b5c3b5076e3db258ed36b1639502e02d84f924c54fbe5ce917b16a14f7e40483b511cd4f7644583c311c94f5e1e093fb00dd14163408504a72317b433180fd822603f4997537d8c16244489c866326ab044c9b753319116)) (q (ReplayFast.packedGroup 6 0x23c45e151b191e22ee27e3cfc701fd45be830866b050622a405082b1133e266461a80ff24394396112805e9b630a2c2ad855921ca4b5c6d840ff8a8e19ac4b18c2b08521bfca1993230d3e1f6c8f040af811e03fc05750f58e023682843c28110c630cc16350838a8e42aa810c66b0852234a7fac4f909e2214275dc70d165d390e5a48b43168e431c5a04bffa3622ef246dcb3516c62d345bb948305d20a0c46d4499968e1e345a540db81b612643078ddd29ba230c3db89df0a1f04040838e4b0bde143c33145319e2653747b4449981b614c43078ddd11862ffc1148bef1cce0e3c3e98101020e17bc33184c50932150a5f7cddd0c1e3e346728c3f09e6477c93148d3a10e15ba3a5cb53171e2cec777910e8a63036c18bc60f1bba230c7b484ed09e6477ca054091844e48fc04882c481b7036c5e08531062e2ef46928d8e812302440574531862e036c0a6d2711781036e3a580db17de534418b874b01b61cf4469873f17de0534692853116ce2e745c68b3916a22dec1418b1d869e53da298cd25110623843ed8531163a3b9c9d988811d761be49d1835b05063fd4a7b8e429feb420c5948ff516652c7644188e106620f14627825510222c7403591f905b24c9c006828314a62844a7b89eaa02f2384408914e963b220c60588e1202e0f1494848d38e96036c5f794d1268a1d2c06d873d029a0c5c37c8b1d16ce2f3c5ce8b8d17ae2d441418459270a151c9cf903f1792124e5a8873f16721cf45c68bef110e0c1424994f70f763d841a688d2963b0c5c0a68b1d01b53fd633981128a6314c45a64b1d8e961cfc39e916f0a6223bc5b48b9f171e408459d48d3825620861f783f5075e09ea298cb6317322cd48108b8889271a0435f942711a6296c3c38783098a20841d78ff527b60b72089cfc71231036e06d85310c16461c24986631222044c58e45318e9614c406d4dd1a1624e7a298c5530c16534458e90371ff1036e06d874b1106053418b86f90b76349419888e10d521d242988b67176e2ce45a88b7b229e38bc40893888a6314c4365cbb311fa2dc2298c5311ba21b2c75dc8fd16a91b2e3cf866b115222042a388fd276e2c9c14186ca9ba319ac5b19365166a2d345bb88a911020a0c7cc46a98fb61aa41e283c31ba22ecc5c98b5d17062d1c4548459050622042a3903f1762204497b82d9001a281a6e8c7db10663aec6e850ef910243d275dc7db110253e4721c8fd16d537463358b6326ca2e245a688a9110250cc1418fc690674e8c5cc4531973251ec5ac40db8e9620cc3a483170df216ec06d8dd11d75036e41983170a62036c72191b49ba34d149c48dd1284643bc8f4c8ef176543be477805517124d2c87740db8e9620cc3a4853128c2113406d4e7b875e0b7a5fec2832a0219ac477879f16763bbc365d0671c3514c6027874b0e920c5c73d939f060e221c2989461267e150c365939081b7036c5fe51b197322ecc8638b889ba34cec5dc4bfd862e1d2c8d88749273e0c1c44386110c1a46d41388fd5007614c432b931107ea0fcc5fe83b105ae06546e8887329221a428d8c74f1d9316dc8d84c69979e1f8c5eb46a9958a2c6c5e78bb7173a1e845c640db8e9620cc3a4814d062e221c1838c69236a184472186a91cf621cc34793c301664b7c06d4ebb958a2c6c5e78bb7173a2e345eb87e30f41036e2f982df05c2036c0cc83c69cf70a5414b93c29c8721b4438855b0ab24f0c0ca81f328dd31a63a58833060e221c3a485f5029a0c5c37c91b50c2209c49a2889d0caa195c01d853101664c441f983f50d520e6c1d8822917fa11ac4e68ec9030e0b5c75d93c310e602643ed8669018a1b445188a87199e269c9f78ae727e625247218b4691bb13e43ec48dba29a2e62419c74b10660c5c182939e90670c5c3a7874b110e16dc44e46ada6262392354c06b292211b21cad4230fba2f2a0a6c8dd0e96221c180828b029a2fbc39f88db0d524adc356839526120b12356c28b06024adc92791e911b6017c35681730d7e13b441946ad85160c0444391808d531ab43548e7a829b0a2c3a5888711ba154c18b8c6910e653f43e7809511b65444348814d18f95446a4892f7197153f644394fd181531a663487cf2a0b0254a68c5530c16346e2d9858698d30a2c18088870aa6346c6348ae50e9251349e191e90152493c0ba8dc6a4fb003c9e246c58d8a1b3a46ec74b11ba1cfc93e4c2f851630ba93ec28b0602221c617cc2f230141ce1478c2e9ceb10a45c748dd862e1d2c37c85bb11ba2b1458d8bcf176e2e74839888311c21f6c73a5073976e0c5c5e78b1b158a1d2c37c85bb17ae1f8c73ac7a12a0e2e323d0c547110210a42ce9433123e28c43d187a120e5237618b94d10f9e025446e8e752a0923763a5888306622384a368fab189e145428d927d061a0a2c298887311ba17aa93ec74f0b6e49f273ad4d1062e1d2c37c95110e924cec4778055171210a473a533b973e2e3c214933aaa231d2c18b874f2a0f16dc2eb5505976654064778bb8a9a31d2ca688883066253f6470881129d153e63cf94fca9d30f147a98c7ca9a30c5c9cf83170e9653441868887051614c468d88730d1a4f0ca309361286e05d4052805ea8c3016c02e84bf0c1a518493154d1a6fa1d2a9f9c43916d14976006925ca5232044914502382aa026c6e3443991de) (ReplayFast.packedGroup 6 0x3942651cbcd0c1e2d945df87570f1a5284651839f17a928661a782830a8e2864662530d8a0a2efc06d940b0cd219ac3398bb5178e486c8c487af0ff6239c4238781261a1504a01540b8a0a2d945e988a916f20d3c1418b9b0a8e4d4c662c9651989253e29e894ea77b028c2b853478f46058c6354bfd91522ff248fc6ff123d4c1e443947ea2e31ebc9834e978dfe45c2460c8c11d2d485639c9214a6871bfc9a3514390fa4d0a756c87b22850e5641283949bc722346f14d4da6163ab2647cc8f12e24a1a6a5cd4b1a9a3392907c80b1106238431d86870c7e238c08e8cef1f82360c126878926fe13b490747a18e221e828bfc88122fd3d0e4588f42a27b21ec89e41139102044a57acaf500bd4ece06f94daa08f19cc82353a591160b9248fc881123d4e5602c949aa60f1a04983505d8b3a41729b5cd7323f52c461778b109e8b16cc7a242058ca60812819c6152065479e43d91e68ea7020c3a952e187525102001c28d00051aae14c86aaa1f343e497149cd80222732797c71325c123064608f2ea493017492450d7851a435a0d8c64303610c8e9b58322a70b21fca67537987525112712c8811c494d1e4409432a6871c04a5c533b823a4ef2998c5592885450e2d49142a52f230494b53158ce64c5248cc88112314c5e2d793169ae321ec6b84fb390263eca1cac6c307294cae4469342926719dc49953138f924262988c283272909fe13f804e929322a44a44de38d16378a95ec88b2579480e33f9202a6130c0c9884c958dfa3252501c88b140548c62a99230a41322249044fed85e23fb2734c68f1cd105c634281709eb718ec7ad52df8c2a543a96ec2fd26f14b264679346a3f314742344855911a2152261c0790985445626a9114a23f222488f4e2b8cfe38aa8f0c337290d46b646793849f8b237c96e4fad880e3f12026c2290099286645988af178e28645ea407d991a2c5c560815b02c624bc6c98c0308b61b5403e86ce8fcb1f945f04e6f878a48a2725d2f90a0b036c2828e4b1f5a352430783171bba230c7378e6717da21a40808107113217bc33185b7098a150a86ec6810f6e1ae496f86baa0c321b42ac8c60a02f13b43e94fad8a0a143e30783171bba230c1148bef1cce143c1c74e4b8a0a392c30780889c97141469b94a70c1e37744618e6718f6041c08086630a72392a795cf130f82330c4618683182208941108e5326562142773c2b113aa266268ec34f13aa33164cc8c16998753743e08ca690672ec45c38e0b16651c1e383870d0e0a2cd2383cb890e0e2ca2363c17323591aa627a86b88a0b1b1c35444918d021ebc48385050d7216dc2a090dd259246ac13b849110a11aa606d8a1d10662dec5ce8b6701b62d44141834f0d52305c4cf8c35273e221c80b88990b6e37fa354c83316f62d9c5a8834f05062e742a38bc111021aa406d88872376226459c85b7203647544cc8ee7179219cc4b24907a6124752419c83301b62872419c90710664e7a46dc0a10b4227dc4ce8cc51f5a0ada419c90701b6220c19888e11136226412a85b7078a0c1c68e883316e62d545bb8b6d16d62cfc6c388a90a8e1164141881116ea220481f48338d52036c441889b120e0c1c19882e7106623f45b14833878a238441986811022400c97b82d9282520ce8308fab0a2a146c4198edb0bea236c66193b29db7198c9d285ee920f1aa406d91f9120e46ec8ea91e1268a2b9c76d8b5516da2dac59f8b7d16ea2c9c2a3870d050619cc3f481129db74d149898edb1e55475634087af0d721aeca0190049db7151c8308ae723aa0a0c60b899912ca19cc76d8bcaa64f087c42851f991060cc45448c4d28f220241e282d923f24bdc99392291b0e003452980251436305c2a389991b162204a2953098d021ebc35c86bb280605dc0b6922aa5bf500c8b7d47515861e1a7d6c1551f591aa606d8cad0d513f1e18288a08d531aa45ce8b6701b645bc5eb9385273e2edc5e08907171a3f1c1418a1d16a13f1e2ce8547110219ac7e349078b6e241c450516f8d522f045db8b9d16362b1406d85bb110623843ed88990b6e2e3437f87a1179e51e48a746a98d521b1e06d8cac8d531b1c36586c71b1e45bc36390570d8e4e7c06d8a1d110e16ec19886a911c128764438a1c9b1f363c5de516f8b6e1b1c06d8e65273d1b1e363830522dd46c62d092dea32f16849848b48a2df1b1c99d80db110e0c04183916f16ba4d7459e8b250b424b7c8888b56a2df1b1c94f830706024cec830916f175e2d2459885470b420a0c96f8fb7170a10642db9196a2df1b1c180906111520c1c99d916f16e22d1c59788810a8e0a0c80d899912ca392454491b0a2df221c06d88990d8e0c1c2db859b06024cec17380db1102151c998916f23aa2cfa998cd29110e0cc4544947907860f1416c933128524bdc8fc800d146200948b249078a82199432e8109236a04b403b8075120e214442787b510454f6e2fa914ca6770c145ac8b6d06aa2e4c5ca82e706020c1c5a194f316560a0c52b8b9f0f2a2a245cb5323995a2d52989c8f116d14c265c28b310a8e4b7e177913481ff0d6c14188a90b36349c335854712ca27944cc8a31203603fc5944d279a4e2dfca7f8b9ea56f1a7415a465b84ee07740ef8141249a060c1fa82270cb54a46441889aa43b0bac8a646c781b61b1a8f0cb7323bf))) (q (q (ReplayFast.packedGroup 6 0x3f6c1d78e490ac20fca249d14910c20a7433586731a4e331403d8e7b1cf23ad45e4849319593ad61ad88ef171254245008c831d6a3d3e80d8b349d6b221c4864e798cd639e273dcfdb00760a745db8b8306b654245008c832036510c5974e79a3d22eda67cc30f2425331614e91491a4e19cc335886117ae4b6c5dc8bcb06b628645c795091402320c6628f6102564c24a124cc594322184334829d28ea500c35c873f284928662db873d228d241e31d89070c1e230c50c8cc5177a4d6c5e14cc58cd619cc6628cf90f6e2f146e9c8f716e933e63358cf8943328640448e4899f32dc447b8bb2998b2ee43db8bca920f18ec9ab863b053a19ac3398cc5273e33e46e98737120e39ea67ccbb917961cdc4834cc58c7618e431e939f0ce619ac334829d198a39e467c87af1cf750f45e44cf98b6e1d0c450854119f2214435d800f043e07340be4e798cd6374e7098bb6998b4b6c5dc8bcb0f5e33e207fc07d0c764d1431c80ff172a2d7c5e18547050622bc4b28a23133233146e98bc10c1e34d46a48d311a6e37745d78bbb177a08a46728d69202e13dc2798eb51709374e5ca8547268a2d7c5e188af050625944cc898d19b60d6c9388bfd170a0284871901b0562221c2148b3105ce3a145d74cc585062e545b9834f182d03fe03e863b0c7218f431680ff16b22da46628dd30c1e34d46a48d311a6e37745ae912f0f1608a467290ef202e13dc2798eb516ad374e5ac9229235a374c5ab84590b3a4ad41408e7a9ba72d9c5fe8438998b2da45ac829d16aa311c30788c3118e08a41c781071ba62d5ca848a05186a39e45b187e3198939e63c58b5914321ec45ae912f21dd374e5b48cc311ee2d8a623cb55103323c45b340ff80fa18ec9a286390c7a18b414180ff0c1e230c4638229188e34d46a48d371f1a33949d58819202e13dc2798e451e9e3ad42a38dd3131a258c4f28395132e30d45208a812a122e1c5c78a11170628d462e88d71cf22ca40f0839b030e444a75ac6390b6e199c9d683e5114222743a48869040a17c423780151d693d3e82b8e7b910e0c1473d4c478c1e230c4638229069a0a0c9a2829d1cce0e3c0838c47212251142a186670b3651ec4578b8f1e9e509aa3dc283268a151c68a845926962dac47b8b8ea88b42443c585b728f6151ca22547b8f1622bc9d58b7d0f6e2ee47178b3b28a71d248a354458b6e42441418965144626647f38283228e1cf4a098e1b1e562c9a848cb6d173e3e8e47b8b98998b1c1448c4c478c1e231c14e88c304520e3c083878b05064d1450c87b12756311c6618547131a27944cb8a812a122dac5c7948f073e235a661c5b721b5311e5b68b931c5e330a07fc28300fa18ec9a2862d053a331469380ff17ae151c457898d132e542403d8b8c97fb1d0ca2240ff853a18e431d862d198a349c14193450b7622a407f8547131a265ca848bfd21222e225fec8a90506151c4b18c3510ca26bc4b2899914460d6c2db8fc70df21cf43a48c4717fa2c4c5e88b3517664e140b08dd729563f246c98f3501763e8a848c8ef171d03fe454829d198a349c141934501fe1d143a1945311520d6c14185471d2e25948488b2881ff22a41419345288a03fca29c5470b4226344cb8fdb09d103fe01d9345053a1a4c32d80ff1f8d51162db8541235600e48e14d27973e2e744778b99288a2e7c4778b9928821a4c5cf88ef173200eca218d26a88b3f6c5c954438e8a196e187865b235551063a191718b6e3f1a662d01f268a151c9cf8cc528822dec5eb8bb7115e0e7c61b8a011502542446b8b8d0fb64f042a09170a883151c141835b115226344b2899713325424a0994270e6e23c45b594338b6e451e4438898998b4e7c2a38283228e2dec5eb834f115e33128a3c54705060d6c4548e9712ca2664a1388f116d616dc05082b105ce451a9f1d3e325b5509e60b8b7c99f31d0c2a08cf8a827305c5b8540b95861e0a8a4cd351a9239227f3c887229139561da8fe69c3b17c470e8e54a61b0c1416d5057801a00449864dd39766415c6e94a11801a00440078a109ba72ecc5c484292a1224846e98a00a61b003c529515d8fba2e5a8a4c7492371374e543869f0bea374a7a7c999127e5422795c34f0506305a725c2591e9d330e8dd8b2a94331cdc7959149198512562a7845b1a2901f62dd80db0a0a2efc50c807d0cd619cc5da906322ba19ac5da8673178e19a45cd87af092a268466d80f321c512565e38bb50f5e2d942dd906317a60d6c1418b9b0142406c15882b5166e0b9c0aa82770d82077c4288495007501f650c850500fa2ed46a5850514322f4c725915d9a4a4b8a725c50517364d4c5b282830a8e22a44b2899913e60d6c03e8bb501b6392c3d78cb78142438c65b82b49c9714145cd935316ca0a0c2a388a9131628fc4b2899913e601f45df8b1715822f1c7258bd50fd20d6c4548283014245ec80d82b51172180430187690416079c8ae407d943214145b28bef00f9328e520896297df2fbc698407d85062efc9a98bd311520d6c5cd854713ca28044b18c3512ca26644f982390142438c8bd82b50856180c34d807c943314145df930d0c1e28643358673176a53bc5e34a19a61a183c2828b7926a62e6c50c8bb52116230c5e687b711ee52845ea4a1996ca151c50c8bcd194623dc5e38bd51eb6204c4088fdd1116) (ReplayFast.packedGroup 6 0x14e4624884d04f2088402c82170821312629c914519860a4c9ca90f118920e64208c12d0692198c2f085df273a10449e353f79456336c9fb4c499d56312400b800f08d64e729cad3951ba94f9631c863d27c943f650e8251228a102c79c941d198651dc29c92d30fb61ff49c690fd173d50765ce8bb7171a2d44a0e8b38a8ef3f7c92e8a1120ae3f94a0ec547236147561138182a2b346d4a0e50fd9dc251ea79cd1bb04a13a8600b8f4c9b2b198ca15812d0bda041c750440b84a21cdc4438e85143a22648ea859b081618b431c863d10320ee499891591e71206682b89db25b5102e12888871d0a1cdc661881900f214e4969851b1db6183430891b50fa2214410f8e5318c6102c222481984a245146618737110e22642cd8e85143a47544128d9507724b6c9a293e31031365644393fb26623ce24edc011001a003c5088d8b1fbe286c2a384590e1a43f240ccb9d17822c6c5c68bc927823db459c854708b219cc116870d006a206c3628a29146e140c18d8a8484a3223c6ca80ff81fe141412886390c7a276c40c4d95a8fe18e431e8d9526933f541d383050ca20fcc763824528ed36566ca860f273d39e634081f51ec21e1a6cad39f290e51fc3169349284639e4724863d0c72231c461837f06f649bc27990c90b36526c383949d1b2a3e8c5b64d959b2a465e8cb8baea93b2e2447b8b6a906721744558b9710662d2aa4dc293110e0c1c6ba8cef05bd521e813939e9cf339e49cf53499dde4d2273cce79118d51fe443947ea907511435c84ed00bd51fe6219442a8f72f0c5c790ef17713ce65f28293278e1a0c79c54458d7a089c35c54439cbe4e7aa1ecd2701ba4fec6a1806e9a4f01d403b8d269987037403a83bb1985397e3078ddd1cbe34f41bf926f09e630fc331949d02594b160b085689be729fc4398df32589475e5a991d716a1456614d80df001a02648ac8392a85f2ae45878c06a82f2ac45838c06a7af0c3c3a2889a9183230469e53b9878e51da9d6c26d033207728efcbc1176e19ac8ef4be58d0a2f921c9c39306914d5e4288847049209e2909c7951695477e37f8c6c9eb331f46778cb884fb09f40cc8f5905b509f66b9827ca2030c1c88047078e0e2ef4598871f17093a161838e84a17f17cc85f85eca31f0554a0b449989322d328acc10b016545260bb86baa25f08940c2439984520e623ecc2290fb1409e8138e5ea22700bc170509190d2226a023c66b0dfe011a831c88718870c14685499b8a8e266a46ecaf902fe089470047d98fb223746214e7d8f8639f280fc30d1d091f5602d80590fa9406602c817b18c5402e39f830d21a93ef63dc92009f671afc04a86ba9b4b35cc1498da49f1b07a41004ec7910e0a4c16e4c579102315a75ac73709213a5e3228e7b8782239273cd4dd24dd35d644382931ae9397ea1788c29c3b0f0470e4d179a2e0a6c06f91589c3b03746a180750c8a349c9eb4ddf8c06377a693c4c7092d345e40981fb1f661a3426387889987221c14982df20320b9231bc68d0c6d2ff62db873d1141015602a8b9e93b70c2c4438fd5051632ac16e8651231e51da4b9cdd51099206612885050c762d4c40c8d3516a2475c7ed82509033141431d8b5316862d245778a9904a218e431685bb168e20645a68fbd11de1e8403d8b4090332d1c5a18b491a6e2ff45a88e9716810946282863b04a22cf45aa8b6912e614c440c49738a0a18ec4ed881916d109464b982510a62141431d939f0e6e287252fc5b714bd09464b9825116e6330c4ed8bc09987141431d91de84a325cc12889db8c1e231c7b48c3f1576141431e8887060236c470e42518a0a18ec12889cd915222bc5eb42518a0a18ec31c863d13b60c0444389cd1a2e094463e49db93b6141431d93450c5a28748dd86f90e864df466193d51cbd330e5eb8bb91d2e2e3a4edc5050c762db45cf89db294e3e8a4edc5050c76407a4b9cb3f0a0a18ec5a9839f115e2d249a2862d12e6330c307908b120e230c6ee89db169a2d2c3c589df11ae04045418a81146628f49dc8edd0b6e1cf4253889910d217c2661cb3f11e22d424b9cb3f0a0a18ec5a98b4316922d1c4b98b510c1e230c6ee878b1cce08a402f810713b643bc5a08cc314ab23dc5a649db96a647fc0448fbc92e723c459f44938d8e4602248c6812015063644183c325f501f62dd807d01fe2e6c5df8b650c7a18e431d8fdd17aa3b1c248818d0cd619cc5da8bc720c651ac0d6c26f0f5e1ffc424418d8c762f544578ec70506151c5df9353162e18b42dd8c371f0e25945188a81147e29dc511818d1a962ed469b8bcd17b21f8c52a938511ae116c7f489db035a2a445e341ad9c663724257418d8c762f5431e86391fba18b45e9946b06b6151c61b8a012a122e2c14188af12ca26645408a31045a2c5c560826f0a8233ac42887db0ffe1e2c46b8bc7117e1da4300860303c6079c49a8f3512e611749c280a10db20ad40d6818c892303fc03e863b17aa2d945cd8547177e4d4c3168b79092219ac5da921b211623dc5e6449197aa2de41cf88af186e2a0446b921b11ee1fa43078bcd01122f1a07fc07d053a18ec07f849316be2da4335867316ba2d844838b671a4e10e439b84909a4f2d745b08907198b2d9c5b488f116a9241e30794ee892718ec31c863d0c5a241c8a48493178249c46c5826f060a)) (q (ReplayFast.packedGroup 6 0x114059863d110a1cac2f3931b0d5600bc00683d708d91aae442872b0bce0044402824507d2213a2f3c51d0a421bb2059c0450a0a2214059925f0bce005c14c934f0bca07dc03a811d1a86207c75d910b1c25179e2828885273e497c96b939f008a18f42f3465b97a22ee43888b8e8bcf409c282888524be21cc8bc860f1bba49bc8f084bb0be107de442800f03ee0d2c98d82550e624e4a2efd1a7101e07ec3c485e7098e1f6432d44979f1a0d2a226c80f03f61e2423684c70061112631e93f1001a00ba122c249048a1bba1f4c64f11310f5e125824f0ddd02ce0228505110a1b7c9e381a3275d01162828885008a21b4344868b0d0e19fc059872b113216dc1eb93d713060fa4718807100de51da1f4c073100611349fd43d7910a1cac44d8e5f0d0e1a2c344886d07ae38c4038806f27c6291a1ebc72b00f201cc401853927f64b4c1698d748167397c28280450d0e19fc345868910de21b4a218e87016638c49e140b380e6037c26688dd0c2238248ca40458a0a221405980450e56200c29c8d95109e211c11191b50cc617bc1f4942a808b141405984971cbe349c00b8ac70a8a510c74383d70e4a1cc473087cf089201142ef8e09028605bc90045dfa83a144447790fc8a233d9c5a64449853218348da85df24e64d021ebc299002e14144428cc3113622640a081490b6e418422487cf0a220f5c1ee822b069246d406b804500bd144666181411b2a1aac8da8510808b12dc0224ac7958e349a7b3cb9926ca3ce65d98b3523622e22766cecd1731349e05993af278d33568bd8b9e892f4df4262880d14ba4ebc8da85ea8167141444280b30e56125c00b88990b6e11a46f044978a0a2214059872b19aa4d54718802f22b24a9c6938497081a3ce2693c72b110a09a46938d3e9e733ce4282888501661cac6f980dd05260eec1a24f398a0a2214059872b26aa335471892a7005e4564110804d10a2349e32a889899ab1cac44287f91ece25ac8ac8d2692d707d43da878281671414059896b002e510c7438f390e4a1cc42348f91001e4eec9bc912f19a93e4614c8017002601d41d5881f1c253ce64428f391a4f22642db846899ab0a640a081431f824bac1a14ac785324d3c282496b8166141444293591cbe02cc2828ac70e4a1f3c399888524d238c40c091792886456402e896b28120374a494ac78166397c282888526aa3ce49348e3100624a9c202840d0c1a46d424b8075263651143e7944312d649cc9598180955f2e243ef8b8681ff3e445dc40b38a0a22140598013002e2abc398846901fe003c407945e81ff14140598e5f01fe2b1a557c5051cbe02cc5638885155d197e242865e958f50f476d4aafa63603fe1d5939e8167397c0598559279102ce2828d270e621c943998e5f110a03fc925926901662b1c557880f28ed2b1e2668cd5001a01348d34aaf958e131c55740b3a496016428292690165349e72f8505110a4d5407f924b24d2016484880b39a4e01bc05993b2a1234c6c9fd9091005e1eec2638011101e2aba718c0df1c6213329bec4c5101a317a9a0c1f1069138c69a08e30a6b315642ad9178a6ab15642ad802ea63737cc6778c4f0ddd4bae12a881ea5af15648139178a4bf156c92f402f805e00c437952a78bd617b406e8df3081a00c2934c28d18a9461674388c08a23330c74a927309f6145428886eca1fb2e7c5c78b53167646c45dc483390b220ca848d3fb287a469c008800f00623b5279cc6f30dda094c40f4edb9cc6203c0074ed5a5d6517a766c7df172d3aee37781a1029249a49294e13910a3f04a2f814924d138061838ecc9be71bcc7a986ec98b719fc2348c5b18c1365628d85170dd9330e377851f0de5316e96b86f28a0b01ac31d8505077a0cc2624c3c1077e3692246d48f170903fe02e860d254d01ae44780ff091a01ec035448d80d616dc2468743228d306601c84a494cb19cc3b4465b8726380414c8070891b01ac9cf85b70c1e231c1bf926f0a764322236c29b18b501ae447806b01fd113629c8639109e09d41f091b50cc5067e694819f17051046a148bb088173a743e843e984ea46d433185eb07d24242035d06300d50e6631c863d28ed09463a2803b0cb501ae2058f39198601aa0cfcebb175d01ae208806b04aa094c60c406b88220ee40cf841100f211b4128840b0732149432791470df201ac2058e490c5a3ce41289145110e0a4ca0e82e5030e4f545e18b8f1c8e2cea1ccc41104a24514443829305ca092c122834306960e64426406b83f652f42268ed514ca037c035444d8f66375422680d7263601aa0cfc411077237cc37c841100f211b4128840b27f636549c7806b04a24514996840b1c92104403a80791e72221c149941d26620b949e3824b033e1a4420a83430bd60d342fa848d173e4fe4624448da68a4d547098a77146612349ac8b95230a47c2709d451117e1e54709448d944e28cc24693589b2b01d46ca91b503da09a4426804d1c4537ce2088df304a101ae731806b00e137ce8a2888705260ee4172824b048a0d0c1a588490733035c1cc44119e72102c2088cc3851a221c9be83011b622c349e381471be51046128914508163ce49f290fd082220e437c8cc3283a51dc28d87fd1db639242fa8611025a19942cd938d173e31263a58bb888233ce42058251228a4f941498cc328ee) (q (ReplayFast.packedGroup 6 0x3df638b8b349e4301349234edb976e34645e04eb980ee131485449678e824a3206dc0ad005e154c06d946b0c1616c42f5865d0a6a259c8c340dba616036a70ec7270cfe511268bc517081a42fa475d46d023223aa070c05b097601bc0704c4982e645aa34cc3bf0d311db643388e48ed71dac5af429985321db206dc615211e230c46380db04521f4a5f5c40d1dc92c865e4866d176d0c8e231841684ff2d343878b46836300e424f40fd8d121a2c03840db8aa610f427690330be102b659080fd0ff6036c056863b005e154c305891128c22fac0278edb11c2518c7ee8867289a1ebca1f40fd81b618ec590802f0aa6518430594c317d6150c8c49391076a204c47340db815a2c840178d17189238747ee40ad8c762c84056855301fa1fec47388e110ce06c479080db28c2518c13f860b122251349cc8eb881fb18eca618b21005e154c8c4860b12222fac2f58323097e43e4473854310d6204c33194b301f93ae63d7943f1d713c864b592a89db7013c2f585ed097e03446ea8f889d73502c35d4e9782f63de2624c811098a317c62444958cea125271dc1871a1d36964458da4964318ec6928b209b0730d453393169643154c31d860b0bd62444a61802f2312360c71d853f0a72132c4b3946310122c8408c947c9d1b4b2c5b94e3b922203742a9860b0bd6360c29f853909962c841df93e09b07244430591ce9aef09c475c4be58dfa1c245c14afd93be017c46582250d751f564458c3c8ed72d241ad8bc08d5b39cc84046439efa231a14cc8590ed502b6056880b11120a6447045b5901638ea14cc0ad10161a1c3218645053216d42638469155633bc8d245b58d0e354412691a4815b22242a9863b0b6a02b4720860b298617ac33f8d9512ce1ae43ea9482815b18ec05688890aa6182c2f590370d59237638d8b82914b1c445da4755979e1c3c5db46db8d121a2c03745b58c1616d42ef88890c7602b435645df8d6202522dac63b11124244305802f0c76154c2f585ed29860a6c3aa88891cc2238447286db0232003446e429b91123b6a056c889015a1a1c4058d170532229474683c11b050a6644486430c8a360a056c889015a200431d88e0815b222401785532216177c14c867f17ca21cc14d80ad0c2a238440a90351d2e0042056c8890aa621cc146829b280217b40569138853316d401787552216177c44485530c1624442f584cd01ba2c8414c88dd0db6238246ecb2111122bf446e8197102a450257ecd771e410a66444829915fa1a2c36d94f511d613b499b4299853200a2885c8890c8a190c3558da4a1232004470444991121a2422445b58b6a177c44483d1077a0a4c40a93b11b49418647c8f6c9e433f747908f6c9e4b2f1c5da879517a53aee38a8717165129460cd92fe8b6b191432188891b4a205c0d28ebb0ddd00be441802f0b6a3c94528502794de333483c4fc183361bc27c6c40d15bd3b6e40b88e09d771bc434491f89a4f200462649bb8e66226a017c55314a23e344418dad060e0c044dd867f0e4a400c75d802e937729442a994d1206e26ec69386430c8a4f2c76d805b24623e449974edb888e1b4c76d88171fed349e81b8883289a349c97b88e4937740dc2a98a511f1a220c9e386890da6513430986430c8a26ec0388da49f230f0ca324f8d852a4d3a604c883181130f614a8c3c98130ef46044edb8c8619140084c498aa6190c40884c5114a17cc3468cbc94a3220c76d8f8d1a2e3a5c52891171b49294668b8e97189229444704c49902231227c6c8830b6618ec06d8898990b40dc3c29037190a1e2276dcedb0c86220c2a988e10a36182c2f54edb8aa6182ca68863b279d001e00392de9d7710ec7a6889725e93a7e2a98615211e231c00390b30b1939863218cfa993f1cf464f4ac78e562b1a72fc4691be511166308f4d02fa01742224e31833a0c1c91d4e1396aa38265b188fd16cd36de5ab8b630e3e2c926bacd95081a37ca6a8c80f0f11349e2f985eb02065242563c80124a529463218da491bb005c0078469102e36da355c3bf28c9177e1df92088893205423386ec8167011419885050c7633ec4428c48808b141402280b30d121a2c343844901ba04740fb44498a0a177c39580b30cfe1a24022863929362874224839908d220140d286f08bbf177c02286392691177e02286390a0a02cc43785df01be00341c9939f0c1e49bc2f2cc3f1375177e345868914a111262828885222102ce022863d016507de03a806f0536125a059c505110a01140fb872b089202ca226cd51001d11262f3844d001e1122226c80504de34fc74f865327a10cde10b820083ef011431e80b3008a0cdc2ef85e50ab221c428288850c7211340fb8e870e4a1cc49d094771c120dbc57c83488bbf011405983370a0a49a46a488850c72113439987250e62177ca3b444d8c724c6c6f98edb0c72113422443378166141419b83a723090cde0228505110a0cdc43885590ab617948bc863903ed0cde2829269066e1c9439887330a225074477846d9dde43f219bc0450a0a22142f3940926360f5c19b8871293d0cde282833705324d3a19bc505110a01142f3931b28120f5c23682451be602cc018840d066e0fc43288898866f141444280b324e618342f8833710e502ce0228505110a02cc39585e70d56354431e800e8fb31e2c7b946ab8a0a) (ReplayFast.packedGroup 6 0x4f8e9f193f9104a3d144d254298a9a28d24d2d3f90b3626929f1c00f002200349f150df8e86437aa05d0550c3e08a44614ae38a762b8a9fdc61f0b114fe62d38fdca7cb150424e53e38b42294a9f0c8fb214a291a9eac5b10c3e3f3a55fc00d0022003c47a88ed1b0e291c5488a1b157e1fa44468d8a957f23cc728800f002200344768a47191e23d46c393d51a6e2c14529854910ea3f948a289e905063c145488a1b1a96281c33689e514c6262c541888d1b16167c3188c9511ae0e6c55f53d58022003c00688f311da39442e48a46a79f153c33c89e4a79323c47b65101911644029e2cb5111f22d329e1c10f0c5513be27784f50cc54eee14590d4859f0b4c16789a719060e6c6d1834f0506055419282b103c2026c7ba868b02a54ece8e180771e024ec632e8665274704240964cc7910e331a745c4ab0fd61d9a67cc5b719f1101e026810f0d1a1afc27a84071d16017a9d0c71718fe30e46d0539d960600bc58f539989ee33922efc5df29a14e562d9907c86a30d4c1a85391834648ea929c72b1b9d47767c686db1b2a477236dc68b0db603f40399252a71f18c48094eef9dde4e360178e80a68311a495f807926813b867708bd6a6fb18c446b537997422eac3ca8ba4a6d745842b99359971a10a45db53499456336c6fb534190064b4a740c5471d014cde5bd85f916d94cbe3958a1c848b091469f530b910a3ae44018df29adb35b40614a038332280a980c61f0c854bfe45588ad17494be6a33805ea0830bcc63f4e7593ee2e7c238829b1cea3bbc82047bf918e1efc4b852f7814253ea975c71f04c2267c96fcca117b54b5e0bd805ea597050479e52b38f824c72954c155056d1826398873d17862ee40b08608a54f26741758b9f01420adc44385b71fce2cec0b08bb90e7a2262946c5f919a949f6229845717c549e646288c306fa25c21b1c2b718060d8c6c949bb910a26ea934c09b14fd497e2148a87199e3e4c811d0230ae549562438468a49736542655247973e3bbc2b9523183ba076c1388182989f19fc67988550762313a914c463086a127a8fccbcd177e30145e3517988c21272028c02f00a109ae0cd826b03b914be232852f093d441e955930100bd44162d99146a1f719fc39386b8a1f32ee47778b9f05364fe46bf509182aa45bc33486a2a023230c27986669ff314542908664941343ec6478a088d6b221c14585b30d69287e2aa8557143d1ad60558301198e371c16386b5021e163a7adc54917593bde46288c30c463da273ac5ab173d3986442867f0e4a330c8834cbd85d60d9452ec5f92299052e0a5886b10e221bc66186ef101e1dd47fc800e8c774154461810b13bd0cc63078ef685b3167c5b6429b973e39d45dc40e1a2f22e6a017c02f0c76038428280b31106483c198850f1a4e0a6c73088e1229e3d6c47e82d88c8b47e45cc40e18c76038452e888b0c8a18ec07088e111ca204c1e28fdc8c8b038431d864514bb01e44088cbd14ba2382322c0e1202218ec4458fb10c8a23843fd8e5095a31ed45688848a023038447f9010a117088c11483f0a0233ec47ad4cbd898a204431d8c5f275e492c2f994e519793946008927c866735cc87c40e18c76038419992f917990cce0708e51104a0ccc5e9863b20210cce730863b06665282785cf0b2229415e3c78dc921223b42728c0e1245219147ee4e0391f62dd2070c63b1a4a3944070888b28f2380a728d2291ca23d6e31d8d250c8a361a728c8fb01c1390644583bd11c9286e008800d001e286a608c2f3167d1b9617d8b2681c3038460886e50c7651a2608c0e1245219147b646e5911651e2070d1051ca221ec914863b005e1b9460894a12246422ca538d8b20ae0044007925d1f82167c07086fd14c221c49b58c7e9823183c7ad8333225a2072372d1050c763984720800d0022003c00c88ff1b0e30445f743338c763944472860f1eb6146c37283331bb9441631d8e5111ca183c08c9375187e4412914c63b27b948265308c7e9ca321a431d94a48c8b222c3228e50a40b202484752018e6624e28fcd3a31739021e9e98086a153103423440e1801a42fc854800d01c2132a8f0c7c510953ae633f87230dd92976262886710d229743c48eb9002607fa7bdc19d0015254e601890b1b26254c0f183571ef5473e2a289e4a38f1a2c53f519582e64d52608c3ad06ea2394462886b292e304469e518791162e644728c3b078a415a10cc21904010b661e282d925ee4f128c2c19d25fd3f060068011001e48a492e8fe50a8e3f0450d5093a2822d827bed15916e92b7646e8bcd1efa2eca46ecadd21262cda452c8a5179a2ecc38a8b88914b23744528b8aa2f32e2c2148bb4a2d719fc90248dd8e1e23728accb6b1ad22dc28a0cb571ad22d7288bcc6302ee017a1a8c351125d442e459866d1a29441e33f92789e5f3cbc51a4df38e4a19fc6f950f99fca337c7ef439787da0fcc93992ab0452041c1cb509188461c4c1978da0a11f222c8e3508196aa275459f503597ca2e14819c715175d3f0633689d4959b1cd47e046ad918e1ab446140ad97322dfc5668b94805f02b4017863b28ad09a613488489f13067492a4d179a2e17ca488cd8b10021cb437840db95de4194575402f815a00bc2a980db0c1618ec2d88911298617ac25f91890cc204a47c4936f20f93e261d691072965))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac7ee802525b635cc55f88e8805301ac7ee83331fbe1c2c4d2800d0022003c4f38a4712863f941788c7f14c233245338c3514c6009496d887b1ae622bc1418df3143619cc40d8c370b260e6c55f88f305ca39440148d3714a615245824593804a4b6c3f4806b1fba21ec2c988d69be73c8c8258a53140e19ac96249e7804a279c96d4d4790c20a144858f1f127a1fd436848e9874e23a2012c3331fbe01ac7ee870b134a00bc582891118fe298c2a6802492230ccc7ef806b1fba35cc17b8df31b0d0096008800f001a01ac7ee8911140e19ac43d802f160a351c7b688a713ca00947f2806b1fba344c47d8d869a8f0044007800d1222281c335806b1fba00bc582887b1f2e3f9401289e5116a351a7cbc011001e00347bcc9431aad3886458905099a31edc340900692230ccc7ef806b1fba1c2c4888d8719a201ac7ee83331fbe1c2c4d2800d1ae6003c0088df318fe298c0178b0510f6344c44583b31fca0b94012802911c63db447c8e510a9a1fec8b28a1a9be70b9c40c4cd180d63f746688f6d06663f7c38589111b0e37cc6898fe49be7003c008800d14a600bc58285f90a920ccc7ef806b1fba36963858d7099a30ccc7ef806b1fba1c2c4888d4b1b0d24460178b0506663f7c0358fdd10f62694008800f001a0f2417b88fb11fe291c72893e10f8245146ab85f512e2187c46289e91fca294c11288b5004a31fc2a48a63199e3e5c4f2433380d63f740078011001a002c6c3833314a6244492e88fb11fe291c30f93e11ca124460058d8700d63f749c3806b1fba003c008800d0016361c48888ff003124460078011001a0ccc529861f0022003c006833314a64a147f2800b1b0e01ac7ee82ed1ab644b404488c313d2399c50d8c7b1b82041c336806b1fba1a4c43d89a50022498491b85b10a8a28444ea871524110cce66892db005e2c140058d8700d63f74008800f001a0ccc2fa85f9148e23fc6ab8e511fca0bb49f08da50022003c0068a0700d63f7443d89a5006235cc04488c314363f043c5866d144629846c28c9512222842199c00b1b0e0044006800f19a24b6c6d289e90352222c199834f004a01ac7ee82ed2299355e6c3806b1fba0044007800d11f623fc5238c8f1ca1351e6d289e88f7f1efc93c4cd18016361c03588f51fb9085e10b81d8904f4c5c0508826829f298c63f400b9ae6053c00592da93b701ac7ee800f002200340188d730df21c3c381925d1b1619fc44486f2829f233c0358fdd0022003c006814f13ce291c54889db10464ed44f5c2770e8e33aa4f3c06b11da3f720a7c14f13b701ac7ee800f0022003401688f31ca2157639782771aad053e508806b1fba362c0a78b050a9a18c49578a1b152223b47b6414f80d63f74008800f001a23cc4768e511a6e291a035c9a50022003c006806b003209f46c5814f25b623dc47787e31b0e291c5488a1b0ce6157467c8a110e0a246451b899700da279c19885048abb003c008800d00d600640a792db11de291c47b8d87152209f44d290b11faa294c28285b719a2276a0a7c00f001a004403580191ae600bc4418b0513d63d647f2802521be361c47e8a47113216dc2d98d4711361574183814e93d735cc86f89ea9a8318b451449eb8022003c0068f591fca00940178b0504fa362c03580191b0e23f45238d471b4a0bac4f58a111c4235043a793b90b6637ca6a0c7b70d023534461916f245635047bc4e21805e2c142a6888304fa362c007800d002201ac00c8a1b103a454c70a49eb805e2c14008800d001e36944f488b51b0e3d647f2854d04fa362c440874914323f7c9418a068f7f303c3df427d9c424b6c0358011001e00340168d7321be361c81389eb0e660c1c13e4e21801e0044006888500d6006446788f711de361c5238a91281221bc18291129be7003c008800d14a60284508854d00d600644d288810e0a11648238a1b1be6281c214866b21c238846bf4df38e7e1edc93c90dc829f28442a6800f001a0044035801900623f7ca3b871f1be6362c4408459208e286c34082ad0f6e21cc0a78786a773220c985c30711394a0e1419282a04f0044007800d0062220c6f98a071ae62aac50d806b0032369463e89e9204e3f9286fc30510330ecc16d406b8022003c6b9800d18fa221c7f28819060a3f6c685911305b6281c4f48281076632b49eb92db0df21d0c3958fdf115e28446c581610cd621f48588a5318da01ac5118b050a92259240ccd7318fa3f94443800f002200346c388190b6646ec8a38ced1fbe1cdc6c58a07110219ac7cc92db21be45149e450dfa5b6361c008800f001a35cc1e382e500524f227ccc011001e00340179259004a2c144f4854d116a3e6240cc00f0022003452993f927720c1c6b98c7d1fca00c401688192616437ca3b4819a5b6003c008800d14a6362c2828b050c62206443f80a1134a003c008800d006200b44cd845921be284240cc505160a003c008800d14a62694018802d0bea17e452380891032437e2db90dea7f335cc63e8fe51b0e0bac4d28011001e00340178ac724b200945828d8b13d2152445a8a9b069e291c60b8999110245344b285f50ce6022450d53e38c3e02224d2c9a51ca2003400780110b364fe4018802d0b4a437c50853b98022003c006888722260a4c9dc49a5934a4f8c18293f8a7c74f8c7b688fd1b0d) (ReplayFast.packedGroup 6 0x2da485f8283069e2eb415889990a9a27521e3c86d07fa3e8496692ad06062df41838bd505ce2ee45a98f97171e16bc38a8c7f14c60f1c1dd8b6927560b3a1e3d2cd07fa3e84956830717aa0c0c8798bd700761a2c0ce872f1ef21bc420781d904da45141e3440f8e5e47540e68e6c87fb0674547872f111a067434486f308c62e3c3778405081e005c7cb8bb916a645a45be91bb17aa168c5ea93a90e2a0ff28b4c19d0e5e0c0c01d923087fb2f2c33683c905da43cc63f8bd714c62984641916916d20a0c4ea834f1dde15341588bad01360ff28b4c2931cd60b9279ec0170d163cf2750ccc30de63cf49e58ea08fff1ff43ff800ca2cf16c4777515f910a1cd48dc4421983a1084497515d851a0d228a9c98b15064df2889c7830a361e1a7cfc7830f1213b42644d9986ca3662449c3b922bd071e399873f0b66444c9a2828b0a0a3a0444987450df2000c186859b116e32e4170839b038e466c1648f690136188c55d8e49275643e4a11915d11ae2a0c4fb89b9146613a48f88f9f22a543e65e88bb917961e3487c515d8c62508c5568b0317222e9c5c08ba30f422e828a9c745171e5274145830d070a0b140e38c7ca2271d14186826b0c7e19047ac426b9dee224c69288e111ca53a440885151ce643dc331804d0c4609aa742c8871d09440e2ee934ea1bf39cc462507f8c2e1412081c345292e040c02f4fcb8b6641fc2c48fcb21bb029c03744cd809e133403750d58a9216ac8b0856f0576027c8b34cf18ab233c219dc1fd06753d4633a8f50a16b21a4891496787b64b3a10bc5570aaa01bc436844112cd05a60b4821728dd42b62d394ae9fc308e42d390ad0aae155403785a502e62e2c3938fe0a15b169c11c859b242252ba83fd235258d416605590518c421622821c22702fd0c8e39483229a4721c482c4adb979e2e9c5cc9221062b45842fc831493ff0eac1a146e3a44a0934148c3ab001901ce1c283090dc60a4469182c5014a089c039805e8dc70c24371923f12e225fa371c07115b625fa20bc55b0ab201ba191c67f21a909ae73980910fa501c6184828b204e13dc27684f309f241443718385058a05ac03786890aaa0c8c20b803b08ce01c413589ff0019401e442898293ff04a48f583ee8eef1f7c5e646e38516409c27b84f920a227fc18486e3200e065c0b5868b02a641843e787772416410c43486ef0e6a00ec0ea83d9234a4b8a821d20b20854186397827703ad414605485570b19401e371828b204e13dc4ff84ed061201bc34485550646401c161803b20c241443979102a0c3221439989828dc70a2c81384f709da0c2416382c5015205ac03786890aaa105c83080718dc621ca037c06f00e1418614586890aaa31541458555204e13dc4ff830909da1a241918417007609ac233800d29c641463e79043983e4b8a813c3091dfa4aac97c407389f225fa038c07300e20032803c309058e50dc0268fe589ee16327efc7f90d0e1ecc42584e70f013f762fc8df69f831ecc29f88469f3349cc1d583f09f2f22340ce872f12f13e265cd85f917513de6402880300193db633186610a8216e2547c88d19bd1b7e3438803111216d454785190dbe4a8c62c4f3f88ca3ba24bcc687216921664bc8c7e81df21642708327064a03bc09e842f000a242c6bc893103c619f276ac87f0b3239462d285a116fd37ce5d087131659362e5db87131671361e2d88fce9ae74e8c32e42c1858223222a5cc1d0a960fe42b94d5787860f147c4800c981b21ac44e4b058a9a044a565c00d0c7e45a255fc1610c3e4fec2c3809b083242b2551c5490c623cfa1bfd27913be18941bf88c694ab18c483f4a538d021edc523c8c30d72286e27a8ca694230c1c5994a07878a00324f4c8c70c4a39c24edceef12ca266448889db164d244614e834f055e244479581d093cf2dbc8218b2c93b70a745b88b6d02c2151c4d2ccbf2969250e52a8b3e9223504c5c944158f0a303442684150a72132230ad15d17310cce27b85868053161c2c484f70de9000e1bd88c7000600a401780878c2a0112001c37b118a231c27c8003051a004c0438e7100be435c0479248810f01640868aa280530dec46288c709f2000c1468acb043a37bc02f8087021a050c5514003851a0dec46288c7055a277c3e6810327a605cc00140199e7a103c379401197061e345c3400d801a003c008806b1fba250c00c802911fe361a014c02924ba003c008800d0062352c5234031802200340078943003201aca0a4029801e00340088943003201ac7ee906106663f7c0078011001a00c40148d8b1ae600b496d8aab1436250c00c89db00d63f7448889a518fe298c54390791ef23f924a1c0291b1600b496d880111120044007800d00623ae45038d73155632741998fdf00d63f7443d89431b0e355c7cc8fe4928700a46c5802d0ee64b6a016c0291b160ccc7ef806b1fba26940078011001a00c401688cf157e23cc47688f51ca2291c6c389431fca0bc45298a1b13d2281c38b81610cda31fc5318a870d4610642508a1118da279a529c06b1fba23cc7288abf0052362c0078011001a00c434387f928bd27a60148d8b0cfe003c008800d00623b543919408936b1c5ca18421385660abc07a82131369279e2e48a52805301ac7ee80291b0e009447a92da8b2700d4542402980220034007802913d2)) (q (ReplayFast.packedGroup 6 0xcfc077872b0e8a1be40e6896f17262e445ca866b116a22046ad8551135a49945cf496f9b462afc19f80ef0e561d140e6928512de2e845968ba316de2d144f388810b4a2664941893f1e2a394c6bc862d151125be44380ef0e5625bc1f493449f5f22045a4496f916a368c9428abf01de1cac3a286f9039a461c55a8baf16622dcca428b49006a05844cf89a305063284432931f17b619c47d7825d12dd461e44383e9230d2636141898ca30f073407787450e562afc45a8da3250a1164443833f0df2382c318861f0b66022444e8e490b4a45dc52a91d123fe28449418b749c2f116470b8d78a2d310a497b4911975e24445c24fa18cae3e820d5c1ab10830c140778841118a44d64618f2b8c463392420c7c71082339450aca1507e906ae0d58883240a3cac4728c3b140d3cae0d59205059d368e077872b0e862e14440833f17022afc3a281cd16ae22d46d141ab81de1d143a181ab067e2e045c788ad0e562e1443e81cd157e45146d1cc8f1b4506ae64781aa92232d248d88b308357157c55f833f01de1d0c3a281cd122206ac87e491197422cb48d88b4483574514077872b268a2afc19f87430e8a1be40e68631232e16742af8d791402320c0d58b4716ba2dc414182eb122106ae2ce8d79140a30d467a8a01150e1164214866b1e56343c23f8c6d0356484255fc33f157e3a0209fc189027d44b65d1854917292afe94285b3110e218c2a2833f01de1cac3a281cd113a0b9c2a68ba1165a2d1455f8ba2a24715345d64f479c92394c4f24f2b8b3a19ac22c89211a2a17d40448e529c172d4c5dc8b6916fa2cec5e18f152505368e5c18b4116ae2ca45b592831709356e5c98b5916562e545a1928316d90cfe077872b067e1412259cd5b0c3e12cc9fd49db8a9a2e82419cb3d16b22d74592913516ad03be443802b01dd195603b8075104510464ed8bae81df441444391bb23aa4a1c07781cd1dde43f41f4d123071347ac9028a0681df45a4443889b05ce4754463834d250e46ec32a87b1039a441441988cf1132166c63d8389225a1e2c20883e91d02368c5588b07168e2e4c5ae90a117062dc478b8283122243848a68999083632bc49f80ef13a9368e74082e70cda368c5a08b7f16ae3d1c43f8f2b050632fa6d1ce811b46382c90543e9a20a221c8dd91d5250e195489687b1039a143c28291ed07320fa41238d3e9c1719b438c91f1230e382c6b08b58a30f2d145a1887f18cd368e336885724221c648c38aef15322d0c59e8da308520a1c34f8a23199224fc46b8e2d205a1fc45f15169a20a221c44d82e72376195463d91d5118e0e241a69287225a1ec40e6839b25425124a27866d23da3a04904921123e20e7c8b48b3ca4232c941418b22a4134824905cb2b22662c8a904d1f1073e2cf47058b58a3e32cfc8d88b6ca3db221c88291bb0caa31ec8ea88c702024a1c89687c70f620734287863d0a0a0e641f48639266209142f886890995026604c806e9a0b3de4682800ca3d74bec8edc2cf11c9475632a87c90f6207346a24fbf9f7e2d1a6c4cd8911c5276e5a38b5d11020a0c4ed51cf876e0fc28cdcb5f16ae359c5ac5187850645a68d88b589eb72da41418b529ca74a745b088b51749291e7ad8b9e8cab221c46188c5021e2264311805f0442195442841cd8e6e1f048b48a4710ce226c46188c5021e08841f1805f09ea13c472981cd26ad291e3e08737148d286e50d88c2a2d31f0439b885122d21f0439b885110ce226432a88c2a2d3354c653515b968235a45a1505fa0be2932879d24100b604248ed4e7d8e7239f286fd2051b8542fe1118970a03b2ccc3ca8b2e820713e402681029f8b0bcc5914fa192e20e1c8f642ab92ca288c4f98c6d055615ca6e1c88b1a4a49fc6e143638cee279409c86d48037006c1b083629eeb187c4644e6d887e00ea101c32d0406174a735c385119138fe1c690de9b8718fc0064ce788fe456c6734da38c5a18c42878b4487fb0ff42074d17910a480267fc6f90e4a1cf49a64cd1843e09e2120c18b04ba0902547c67f1c7d287e5338c35123125063de838b071a277c4a049ad973e1f8c6478b98928325c446147bd918a231c3e68970814b02940374485890a4ca2167c63f059d172e70a8b7e8b8f221c1808a1d1dee541c58686b30e9d15464129123240a00343209186891f219c435900a89170414410440f8d021edc15688c3021e017c112840720390ff63de88c3078f30fc27a8cd0859f19040064203938626b20b4c469257e33fa08cc88d033a0ff47d082e507fa3e8496692ad06062df41838bd505ce2ee45a98f97179619b40ce888d0e5e0e6c1e386f30dde330c6e1931b0fb639ac7e2811916d24eac141834f059e103c50f85511b460ac4a13815501362e7c7ba809902a6080c0b4803b091e122c97a4551889e2f2c3368b1f1592267c4cc8a41195e0c9c19281e703c607942a88d17175915467a485510b8e172c4a092fd09be1d9a50fc34f05060e6c43d898b12ca26a44cc83251b460ac40f081550136054c7ba440f96fa0d3c141887b0a8a262c4b289a913320c946d1942703c205545cf8153143d0b3e141887b05ce473c16743c787fa3e8496692ad060e2f5443d830316fa0b9c5dc8b531f2e2f2c336819d0e5e21b434583c724ae103c006826d0a8234fa207cbcb1eea0eec08c811d0136) (ReplayFast.packedGroup 6 0x1ba06cc0d900dd037e06f806e812f025c0374093812601ba14bc55700dd023e047806e81c70a5c0374015802a038a009c01301c507165988b85177a07145b947bb965a17e459547b9a66e2dba3bccd7311c11bd6971865f9f62370a2f4c5f70ae1052e742814a829b2e9c5d588ef1759052e3d787b70f723d841eb888702964e7c64f85e88297197c1eb814b009e1eec7b087b90f6e1ebc3c5939f029a32b47ea812b060a1cf42cd8821069a49cc37a88ef169a2e640508ada8deb2d4459c8b9d171a2d9c05082ef221a2892359cc4316d9197e3db804f07ae052c7b087bb0f721ebc32f86b3173e2cec5d68b5317ae4e04182812b10420bbc9398f848d671edc3d78dd08cbf1edc3d78d3b273d17a631085b3025641c22adcb6f0a922db2249c44508123d32247c8831caa23844728811076e01aa245c5dd0fa90f5e441827d077f3ec41e28aca82970a2c0a542d5910609f41e083bf159509f64418c0b11c6204c167414b8d02052c441900b06022884249414b8f6e1ebc9cf87b925560c2c0a587bb1ec21ebc4c1873f0d66122c16641efa64a2e520a5c86b1ec21ee43db87af029646a443581ef091e4e7c95581a187ea345c1f7414b8f6e1ebc185939e809f1edc01787af009e4b8a06ac0d500dd041636380a5058d02c64e68ae716cd003e0d0800e809f1eec8da8f610d02013c00980150ab603542f6933f1f9618f428288850e4a2a7c72f404f8f7646d434080b100de156402784c727e23f2c28288850e4a0f5c6a840b18f720414058828f02e60c048d441058f7646d40538f610f721a0437a80d1272a14144428725029621cc2f4827d101a4a9466140b18f7646d47b08681016221a42a985050e4a0b542f784c50eea47746d98f3b020a16dc0a0800f1a72049c32f42d58c7a18e42f1827d84fa06860fc8d5081631eec8da85f1267e48343ba800d020a14140589394820b005c0d08e6081633d8408287bb236a4cfc3dc87af0162403c2d992e6814f1eec7b080d705aa1de40598553249e4e547e580a721660cea57acd4325b2317a3bcc7b70f5e00bc97142d59ec2035c3dd87b906f22bd419d877905aa17cc678855b00dd0b563dd8f6101ae1ee41bc833b051a0e4c75882d500192bd63408fbd29b10b56340828d275e446448a87b91ec20de4a638af5021a0b544484d75801a203468f4bed9aea2fb45a64d7585062d8c69ac3a706ea34f427c88c497db34d414092dd070a0b141c2897f118a04344ef822717da351269ad2e305020ecc8a5497b92f631fa27cc4f907de0fb4084822300bd34c643d871723dd01ce1c280731189345e12392c099a7488c1fe45438cc2199c31f854298b715245cc4c0f9b3e054a1becbef06fa303c6f788c297df231c3148e7090f3221443c4afd823a4c6a40fc87f17a11b7636e888117791f4e669917a8dbb21ec5e685b710f63cb45e646db82aa42e2304c74917a2475c3048b3a812b02543a283170b66228418b830d0db5025618b80450f9e00bc9cf85b329a20c3c04a88a08a1f1ccc183850e830707740ed8f3d04e6060a36dd39529a2182c78e450fa1721b6c6aa4317862e141439988850a1e00ec183819d2172355479e86db843e060a287ca9f0a090e661839150862f345c28240fd910a0a2c43986dd18f9011630780fd23aa141444280450cfe400a022c0ef23aa1414442802f01fa0c5c02286ad2402156c46188c70452405ca1d9306862f03f42ad80ef23aa1414442802f008a34d46988e73118e339461f8e4510e632b444286dd060a0b8207ec0ef23aa1414442802f008a03f436d83171a6a34c47438e73118e25fc722912f10e61564037850f0e6221cc2ac8bef073218e477993928a1f32b418bd1d50a0a1b6c07e8885005e011418b87250a1e277c7228afd11961aec43991951ccd143e8ea8505062e1c9436d8885005e01143e985e70a1d1f4e8ea80fd062e14143e980170a0a1c944428a9f18b51f4e39286db110a4d542f881011e250c5e07791d5005e011418b86ac8db71a24345806e862f47540178045062e18e431e8f5881fb230c07791d50a0a221401784ed01fa1c943e98229118d03f607e8f8d0db6492a07ec51b103e52b403a80fd1ae947560438e389d3f042c11282c3071d17968ea802f265a4eac043c02f010e02cc463926f0bca3a7a8eace53230e26b48ea8ee323d647b6a3282ce942328444dd51eb9ca60ef48c34ee3877a302a4d6cee3135a2f228ead1871106394c0779196a27749b46f787cd2275465e14983bd1c82238c290946d2489461e97f8bcb11622eb28adce8721f943ce5ac8b57164a46c45ae4fb992222e5255fcb9d157e2e327c2cfb9171e2d4c7c28b689f7323bc5d38b89169a2d8c7c2c5ab153535ce7fc85151ae5279e4f38f45822a490260dcfb90bf6306c4a24e4b8b562d5a6d1cda305de3e126d1cb3f05ea2c8a55fcb51167246c45db49e7a48243cc09649ad91622eaa4b7cb6d167e4bbc5b748419022204c0064753969a456c5a34551895649aa19fc87f16f9073607785b31e8a22720d5c2310ea503be4209145110e2afc19f80ef0e561d1437c81cd1b4615445aa8b5d164a2d6c5af866b110206ac85e896f07d2382a4b7c0350b4a116454e8af30c6229548bb917f16c21f6c4ba89cf0f622f6c7258480835706ac9428b588aa3368c44381ab157e))) (q (q (ReplayFast.packedGroup 6 0xff45aa4439988e2da436d8438988f313403d451580f6311c5b4851516ba19b49078b608a2b01ec3928c4716d232b450e8b3d16aa00bc5ad8861198e2d6465e920f0a2a2d9a623c07b1c262d743928c472645384e03d88851c261cc48884e13919e01ec349866d16c21f6442f86db15964fcc9118b669597331c8798b3c8fb338c48af8295051600ec28746db8db633b403d46db8b6e03bc5b38cc716b220cc03d803b265e2cf49ae917b13fa268c3ec90f304a22d5436d8aca8fb301ec9978b3d1066331c5ac917b13ee29dc4fe89a301de3c4c5b38e1316aa48e456588bf02aa1f62709cd9f00f536de2d98cec998f01ec44281cd198d367e3958cac9067367c03d883316b236b644281cc9b3f20cc5ac8cc7a16201ec2d98ced1c2528860a0817c912738a4516483380f620cc44987310b6e331a449c8330bea2884449897f16cd224e510807b10660c2c44289830bf22d6c44980fc944301ec419888524022d5c03d8833265e36dc510807b10661c9450e4a2196aa2d74214807b10664cbc5b18b2504c216742af935d006a0bd4180828b18fa061c0d181bf14fe41a44bb48338abe01ec59e88330e4a1ccc398935d21e520ce9918dad16ae16742a3855f00f622145108b6711360c1c1fecb3d05d60f2441983fd1b3e39c26d6ca9f00f528862fc8b5b005e39c203dcdad16aa01ec51085b70e7a39947384dad9ce601ec510873d0b6e41ac7328dac9ce72d8c5108cc5910e00aa510ccc50a0a2d6c5ac807b16be2bcc5ab8a2116aa311c7428b69164a0f5c3868b611b3e2d9c70980350bf223f439b8a1d167a22048bd89f3199e31bc725d3151a8d0ae60aa82b8944301ec5108fdb16c528865af8b5708b233145ac859d0a0a2d6c7258a212a122da43168d249c972d7c4408b570e0a209403d8a05186a504482583d71b5b2d9c4778b68998b42c403d88870b662fbc6628b691576384a662c07b110e16cc5f78b6311ee2d525f7c73711311b1e9dd93cd0d8e29b6341806e80f701ec6628a6d060e36b255dc88303992a765f79295157529b603d85b3164a33147ea85d7217a29b47b08e1294db175c59e807b198a3f545aa8883113a0b9c5af8b5d0e0200bc5ad8a9d15e62094077929916ce2d5c91c803514da062c0c48d471a231c043358a871bb2462c6884d478b4a11644e88a0119222a12688ca871906375c8c88bfa94db2d5c01a8b5d167a2d7c380931f12ee25d46418c6f14da3442662c07b2162351c0778cc49a8f4fcc5b38887039a01ea544c61f0b6621a42c388c72732230a03dca890a0a2d6c5af8e4b00f62da45ac8d4716b9392e5448e4a9a8f351c5ab4e4b9dea2da2704c9f30ae12a26544807b16aa3d84544888300563822544c50516b62d645448e4b1ce62d9c7b0c3bf0df539ce5ac854916ba416c2fc919a95132d5c5ac8b5d0b3a14145ad8b5901de2d9c2fc8b57085215245af8d670ade1e544f98b61127e2a2431692169a8f18c433586ff12421b9c2fc87e31a8e2d9a6ded16f1f6520660ad885b21811bee0178b5b16c2367c1f48b631ce6447c1da8b5f0a9a1bec5b28c0b0c5a385403d8b568df7367c1f48b631a962d74739911f16be1bec1da807500f22d843c68f61211e3d4c2d38dbd0c9a231c1f288189b7b4c246708b25167a36f470d8c3918fd3d866928d9e9ce7370c6cf4e6f8e8e395a6cfc51516ca0fa46cf8b54989b22247c882cf19f639bc472451596aa00bc5ad8b6101de2d8c7398b5d128228642a68b571ec2230c46389df0f960d3408385430b663e145af8e150c5a313460586630a2a3eaa7c2cb3d05d62d645ab872510f23e148708c170832267c69c8ca102aa0ae41838b249f0b1c9433f8883005e0a044398e310916124a7b0ce7316ba250459e8a1916ae03bc5b18b610bea1894311861f13be2d648bd89f318de37145af867f0e4a329a739ce731eb32fd462683c3059d3c763498b57228210a49fb4e7381de2d8c5b0878d0d26220c3ed8f591ce63c7435688c71ed213cc0e690c916b216dc87b8b570cc643bc16788df28ca2d7a78ecf590d26351402682271e3a369c59e4f1d8c3e2d642fa869301de2d8c78e8b609eb31a4c0778b6316c2230c77b85f50c3e2cf45ac8f1da2f627e4615907921262c94745c5b72201394e7898e8b1b3336647294f1396ce02c40178ad29deb311c5aa4e8b95222d541df8e71988e2da21dfc88b077d1e8e38887a302be3e4a730c3b31cab0c0c1f6400b84ee15043a389eb10a21ec43e087c918f63514894812b0a4210dc1f882550015385e42987c119ca3dcc464817712e136c677a817301c50fa644583e89b3f23fc5b14c4f8e52313c2854d99805e4eaa6b6c42921c535266de8b6490b7216c42f88630ad10efe1df8fb123b5311e1e48c47243223dc6a3c0ef16c534ee06680989a2f27cc5388571117e2e724a9cd6d0ae122ce45989528823368c2084c9f90ae351a3a5d4050e95306e04f8c1a97cf22cca6041c58e0e0712249c0e309252b9e4408e1695b7007c8c648278b5a209a52ac67314a923ae08d88ea892b220424a4acb85d63662512c6731d15288643f938e83ef03640fb49cd8df64d1a483c417280118ee30f863a9127154c6d847d58526224a2abc907008915565f380a8852f352402240e38aaa0a5a054c29501c501be054806e81a7034c03740cd819a) (ReplayFast.packedGroup 6 0x192412988c711860d343c588771692028472586e919022eba374cb49050616cc5ca8b0b156a16dc5c28d4b13be3a145b98da301ce2cc460b90e1133e106c3744e4b96920a0c2d98b9516162ad42db8b851776392433c8d4b13be3a145b98da301ce2cc460b90e1196b267c374c42519423f340e2433d80f60cf43748ad917791ba62db8b890b662e6413e8bc50ce632d45d986ff17ea302c3ed86e8996b09f45e28673110216dc5c48b13157a00bc5d385b3173217944678eef0b3632d47108cab05062f3c4a08b4c996b2e243618a01146235e431688e71d0a1f6c3838918995717e466785951c420a1c86a835d0f3a22fa19ec07b04fa16dc2d9859b110600bc0778ecf067a2f245dd8ba5170e2e5c2fc87bb0e6e226c1738a9b143a2d2a3ddcbb10172431a19ececf00f616dc2d9859b110600bc19e8ba30f7632e45a44ac7975e2b1c21491e3117d1eee5ca80ef17820a741418a9b0f760bbc5b98b3117e7243412847bb978232f45ca433d81de01ec13e85e5119e16cc77785b70b3600bc4408673067a1eec1738301060a25bc5f9828313aa0d3c4cc89cf05623b2c655870d196a2e32655c6c3253632ac7258b8c9d9702845c84e4b995632d665e8b7e995719cc44089e50a052fce4408a9915de2d145a88b43168217e491c870d0a06333c2ca8e21117e0a1c3ce90d48f77220433985b30b6e09f42f2833d035203bc03d88cf1dde166c01792910df21cdc3dd8cb9157e2d145a18b41168e26ce05c85f9218d1eee33981a911021b0c14e828313aa2afc4f28a23139e50c494d8ba10a062e0a19ec0ef00f616dc01d88cf0b663bbc2cd802f17e60cf43a293ad13650cf60778b3916561eec65589d5067932ae65c8b2297e70b9c1808305060e25bc5918b3924222cb465e8b2a95cf43644d94ad9a8ca26ce1678c0a8d573b8c35582ce8db71ccc6794183a65e221c183819d0305144e5f9852c8a0700d45188e4a83a716cc45040b9817232ac56c88b70a063c943a186db0a261e2c2a085b710a222840e993b28b03147c411423f8daa08fc36740b9916e02e479285038db6402a12ec05b0a7e13d486440b984ba160418085a5110e2b1c22c888108e21b6ca5485131c9241a456c88b72376175c80e80b9033e16cc01a8ecb0a0a3a04586937902aa306c281862f1e3a062c4d945038bf2144c7248ac7196a2484a848ae717622c1c50081890f3a3e1212ec25d23762b6212ec5a5158e22042f284710db652a42898e4915b2209445b901d0172067c12e818b031200d42818b0711e23b8401793790a9a351c4f2828300f6436471bc2cf1c81140e01a8ac708b2144c7248cb515b21e2c3ca8161161e34444bb89d1146207042408e37123109762d2900f0a2611c40cf88b70172407456384591102392436a8a3912460a7406d8a3706361b6ca548ad9104a00d472381bf0a0609742c9500f8b4a144c238819f116e2b1c72486db29522b9c2a69379005e403a85eccf904a142ce13b9070a12748d489350718a8247ca563c513158d1b6e45b86db1e4a23b477090df15b141ae43d854d0b46393236dd0b11d9622dc289850526f215247248ad920d61be43a18745195640742d586db0f2a10a45dd9121267141ae8358a1d0b0141ae28986db1d9622dc28293790a922b6414e830522da32ac12891b120393f2e72c82cf11c13ef6094883d0a7e3e627b0c6411ec1144e45b8fbd0a263c927decfbd1b3e2b62289c8b70a263f2a834c7a50f362ec2752c87f1d4940ce2fc899a9f7b40cc289cad90f1622dc83483b32952144c7de50699d9e2b6282dc72f033a1bc2819d4a9116e403e4788ee09ce3200c738500b91f652a2801cf7919de1bc27e5c8ed1dc13ef647d8f249f2715549564f918606067401d930e9a4f2f948194c0990923afc4114ac7975e1e545dd45138e563e444008d271d9e211c1e28513158d1b6e56c8c090e561b6a604cf9321622b641828c0922da09440cf4f93a162302437c8a1c9f0b333c86a4c099d9622dc2829379175e392456c830522da32ac6048ee123a22a8a604c887060a3b2c56c8d1318124f5c2c08f8500f53e3601a89529e673de48c18f328db7221464b86db153e32aa36dcecb15b24cbc2c0888508e209447c28c430db53e1645b80b906b60a0c45c914c9ec30edc9684f339ef200c413788489e3b3c745d887a7285d3c763ce8795282d3b2e5cb8795172532ae5c38795170514ce1d783b1001902e6299901d05ea52a4299901d05de160417d8f2505ce4e243c580b9197116069098b4681730ebc1d8800d24a63f54443828b017114ce17393890f162ce417782f505f62d445bd8f250516494c44385d71e3a32ac05ccecb0172369c8929361161a0f6429985810b064dc427d4ecb910e494c145805d1d953c7659c82fb1e4a0bbc48e4f13a5560fbc1f6812b1deb09d402f4e73859e239a738c72d0a6e211a714c801075a3aca709c2fd1a15346e4348d1a9b7f219c7994d498252473a663c7c5263931363f98c9a988f23ec5aa4acb8e5e46f2419c07b1a9114565018dc2887309d4845885087fb36fc87f856e80f701ec54f8cc716b22d5c2ce8c4716d221fc9ae85150db62d8c419807b110a394c1fe8b5d08521c4478e88d314e62d8414081550d0e1f644398acb0602348a1fec43916ce331c5ac8b570b3a4d747428d4b1282)) (q (ReplayFast.packedGroup 6 0x191216ac7e70fc906360c68f5904d60b544008817102a2b64167800d00ee3d1216acf5904d6399416a8c0b04aa1044403883907be0032208c88304d62274732818d1eb21d3c18789e700ee35ca16ac18d1eb20b3c404888304d6227473283070e9d06367ac87db031a09ac441802f091e18b416788131012205c2f28e4905aa399444e8e8b0df20b9c54a86ab00f6171c54c8aef168a2d245a584991f5e10442a686ad0bea192c30f8f1b1ab6288c34f8419253e16848ec849c952b1aac0178a951d020a74441826b113a0b9c73286f91d160b547ac848f059e204c2f288171012063403d8411158f187c3564a95831a2a5416a8f59091e0b3c40988170bca00bc5638ba316de22049418bf58d5601ea563ca95158e283414e888304d622741738e650df23a2c16a8f59091e0b3c40988170bca2024116862d031a00bc355807b0506104435685f512e2187c2e785cd040e031c6818bf511022c2c2a88bba97eb058414e8e4912ca356c573c9991c1d2a565638a3f141a063414e8e8b05aa3d6424782cf10261794404862d0fb600bc5938a9515d62cb45998b350a9a23f462e8b390d5601ec35685f51ac92b1e0c6829d110609ac44e82e71cca1be47458f59091e0b3c40988171c921794404802f158e05845988b2d110215344c586ab24212b1e4ce8a270d421e2c9c49279118a41dc03d477991fa2e9a247cf5904d6220c3bc848f113a00ac79688e5219a14d47d547799eb2302c135888300563cb41eb86cb84d6220c7d5946d0ef1104620882830d95276e4f7852c912f00bc7408abb0a9a2eaa44ac86d02a6038a208d3891c921b2c44a854d08222cb244ac6dd112a2eec5e0929316612256440896514461a8470d937b11fa2c9a36ecb77166a1b749418bbc8c8b19145e246e9a5e63624847800c8d974edc5a8464591fa2dd2208cbab174e4a4c5d2418d831a0b561358fd4831b220c0c683c3059e23840c683c3078a0034167826b1ae506361eb8bb104d619146058ad90c5a0b3c5d7818d176638545c1945307ae3924355802f17420b542e388cf0d96104455d8bb68d570ef472086410b950b562f288b505aa394a322c02f13b5171e13585d68373315453f8d23012606e48d9427d851e440a135c26b04fa122e1e183c5059e33ec006433d8cd610a466e898c84d71aac03d827d119e16cc77785b70b36220c01783b307ae0f0c2f282cf091603bc47087db0b8e3a14183889b04d61be435686150bea191419e84991c850cf6724828302262eec5de8baf0f1a0cf2322cb6b16820a0c1a7921c8b8f09f41e182cf1106122c47087db01de0f1400684fd07ae17941d986ab00f6233c2d98eef0b6e166c01785c70e0e185437488810c8a2dac5c38b410ce60a0c68e46459b46191443086730cea2c3c55c8ba516662d2c5ba8035069e3edc60d914d1e3e13847e68b108dd300bc2d985b70d5601ec1eb85e504fa0f0c1678883091623843ed80ef0b8e1c1c30a83b31b46233c7778b731f722d24141834f229a1ba46f846459b46116448c8113146e28e414192110636248c5a68b3f15322bbc01a8ce68c2b2e545bf8b9126c62d0c1418b04891709f41e183c5001a0b3c1eb83b30d5616cc2db859b1106185461d807b119e3bbc441802f0e0e19142458bc116f62e345e48bcf1bfe2ce4440845917ce28e41308b511246463c5ed448b8bca22546678cf7112e2204563848b11fa2e9c5898cab17892b1e5b58b6f16ea2bdc65548958e0e2744518929b112a23f43ddc707177a2e9c5c48bc5166a2204281461589fa179403d88cf1dde220c0178e85060e1eec5638a01146218546ff889511fa2ef46bc8b88958f4e24724807b150e225c4408f470506226c37c8ae7158e2e749ac904895cf2e645c48bb324be2d32563ca8711fa3df45b648979b1e2f0230ac02f13a228c444a8dff06aa18545c28b9503de2b1a30ac8cf091622047248459112e4d0c37f8615253608fc4d98562912f2ec46e28bb28f77220c61d476ba03e2cfa355c3bd04f90cf62148d80815b2e545cb8b7f0e0a02b213ec88304fa0cf435588e315ce302ca3685cb8c7e48f2245c8fd17110cf613e85e5119e16cc77785b70b3600bc03d833d091622dc65c8ad9112e172c5a48b85172a07bc3b582ef158e3a1459845cb8bca220448e85cb16964da454c8aef168635ac5a045cb9102247445b85e505060d6c2e58b8716fe19cc3c785f90142259468b45cb910224742f28c8108b2411c77185cb0bf23a143dd491d8bca2d145c082831902247244bc5e5112e32045fa888108b23b8c7258b4505062472771cb9729822d0a725ca9b16964da454c8aef1ad732ac5184c81904a1c1c38887051d0a2eba5facb4917462a6c5ca491d974653245d2489797022d0454d8b7e90ef472c73945cb974a2e5c5a58b3305de2a6a13dc12907de0fcc1c0827a89170cf4412807b04fa233c2d98eef0b6e00bc56c8c811102122c6ff8bc9175628c471082831239122e6408ad9067a09f42d985b717ea302c167863f0c9219441248253118e230c114834d181618b44128bf528da233c777859b005e21dc6b586ad09163a140be8da305b6225c725924510de0a0435e84190b953b863398b048b9743842e58b969c972d2c33990ae99032b6419e882500f609f446785b31dde16dc2cd8bc1170a2e545fa8c0b059e) (ReplayFast.packedGroup 6 0x17945c78d69144631443b481e303ce364c7af90fd03232f4459d8bb90e262f2c336828b1bca073c87c40ff963a221407f8c7703220b7645b8778832306440c68b1d110a03fc3ed87cf17ae448c64b8a9f0076224c50e82dd21fa19fc79d8ea10f46068c2028444912722144c18d4b22b520a66ab8e768f9f00bc0228bd68db7404ca0d8a0085bb221485c86db033a0c1c6aa886f05ba087c55b47a38d7a05047a6468b90de1a2c344806f238d0f7e0509084832306441ef8bcf2846221446780ff0fb62874656889b1f763e3c1738307153e325c7b38ecd06fe19fc6d9807b03460d3c1418f4d083243821efc0ff195a4b2212fc983259106ee344868b00dd06463d18cad01ff224ca11819101fe36b43e741918f9e0114449854d174e1f7c5d240ff91263b341ef81bb1052224c76683df03761f3c4678abb1f76000c03d828710c2508c39280ff0e622abc21487330d86011437c85e50fbe1fc455e8b13174e2cd42d5803506022bc47b4838509a23e3c17a8c1b105a25dc4e8850113da27c4025896d0322097a416ca87199e408c35148299126233ca11872501fe1cc45c3873316662f1443083df0f9e1be42f285ab23623eec1808af1070a1e8e47b8f8e87bf21fc44941bb91263b3446794230e4a03fc39887330f9e01142f28abb1f762b645e28ab9161e2e945998b87085216ac0dd8a87199e27943d185730cde19c4485856f013e17dc49841bb9126508c3998b330e622e1c01a85ab119e1c9407f84290f9e01145d28bc5110a1be43ed85e512ee2744241847f105a20a422790c50cd232741ef818705ea06ec7c78155070a369a56cc8931d9a233ca11872501fe1cc439987cf008a1be42f287df0cda2af45898ba7166a2e244f290c50b5600d421489d10f321e5c46985010bf6413a55dc89328461ccc39287311d9a3ce43ef8b33119e03fc8d88b86912706343e780450df22f445e58395110a1ccc392873101fe2e3c3c6866d039a2e7c523829b21fa16ac180882b85162aec6bf47cf905600bc56c8b1d0e66224c3ef8b3517ea2e2401a8b130fde1fc4415802f188a1c9407f93890f9e221437c85a5259230eca828a2b1d9a4d9466d831b08520aec5f88500905720ac449cbc9178a23bc605482b87fe2c74392873317ea1be46148bb7179e2ce45c68c45006a20ac6898b3916a24dec83c82ef112530a60c68c2898d3458404f9056839f026c0e74c2987fe2c7439293890e6622145fa86f901fe2b643ef8b89166a2e9c61d8c2b13f230a42fc90b1173130a65c490b11d9a15246144c3ba8623b445a68429191616cc5cc4c318b66322a1cac39517852c766189423163a06341ca4bf597ea1cc4618d423031a2f425fac73128462fd4605c18d17952fd639894230fba2c760c68bc295b32f441ca8bc30e4a1cc439986f9179603fc3368bd1072a2f0c54a846d21f20a2c1808abb9bca49a254ad0b12705133644382930c6e1332536d0b125c51dfe6348bc0899b154c44393c71ffa133406f87d50be2439c006933b0efd279e3928f3693a714cc995800c91fb1fe43c148cb860e26ea44bc6931df21bf47cb8bc28a33225c1c985ed0be21464006489781ba30c2441c8ab0fbe38ca42cc8710b0d1f9e43d870b1c42053a3f2c7210fc30bec63f47bb9112447c8ed47798c2a4622365c887039919162d2806c8c530bec2d7803510b1185645b83ff831a4e7a05ac45107fe02d22e3c62f12791046467833e87bf1f6c4168f110ded0e2e1ef81719bde0e2c0b843df9b620f7c4ef80ab071a163435b89d287bf10441ef850d0d7e0b0c465450d8d0a29b2208cdb10b1a0f7e22194c482e337bc0bd89d31bde05ec31489df0b0a1afc0b88a6c87af169c63f426b859e39ec00641c58a4e1f8422a84ab0c5e14320c6c26b1faa0f5c1ef818d04d6399439f898716622dcc4418bef177a1cf45c2802f1746227417383010d562d2403d841112ee07140ae81570b8e2aec47e8bc08b8f0d3c14185a5006a15345858ab5172a3edc60d92ec88231aac03d826b031a261c441889d06022d241a782831cca1cfc5988bef177a320c47e901b17822aec5ca43df87be06341358e650e7e1cf437c898711062fbc017841116ee2dac5b78b75164e1f7422c854d110200d42d28a290d8a18b429293b100ea51b4247c3c51ce510461ef85e5031a09ac732873f0e7a220c44e802f091e2ca459683010d564844208448f87be17940c6826b1cca1cf437c898711062fbc0178881091e171c5c08b890a9a1f7447e8b8d06fe250455d807b16821854141834f2155171e5fa83df091e17940c6826b1cca1cfc39e86f9130e220c5f7802f0b8e225c322826b031a261c4418bef1c2a1ba431686cb181519161358883031a2fbc0178ba7179e250420882831699171e22c85c711fa175c5a645c785061de4440854d208e459458987ba891f17940c6826b1cca1cf4441889d005e2e945c383010d562d2c03d8283082309ac73286f911061ba43ed8b0487bf06341358e650e7e1cf4441889d130e21841ef84110ce62e1c5998b7517920c043558abb169601ec58e936288230f7c430885f110609ac0c6889d05ce399439f873d130e2fbc0178ab516162e8c5c28bbb17822dcc59880350b4a19e41bf8941157601ec5a48b95069e406c7db8c1b19690f7e441826b031a261c5f78d8f0ce6)))) (q (q (q (ReplayFast.packedGroup 6 0x142449c28b26bd1f3e338828712c906d648b893112aa06d4485474b8c16037431e8d5c81e303c407a80c28e7f02a49a846dda45e02cc058465b8b422e721dcc505082e3152160c7a31d41083616085b30bae08345c78b3b07720b045a98bd11b6e2f0c22c9345220a1cdc5dc866b02c203bc5eb870d163e2b2401a85a505de42c45be83650c861064a688bad0d6a0abc1428d111462196a35ac459133e320c61a865b847e351a321c70d1842285a160c3b917a20b043218987041a4cbc236464385822e7c1dc8bd101de2f5c1068bc30a0a2eb42fc86430cb62ee439b91468cb72e3c59d870d173e19ac3a546438bae0b065cf83b917a203bc5eb820d171e2cec2cd8eef0c862f0c28293450e1a2eb444385f905822d4c50e83010e6e2c345dc829b02aa19ac53942c197a203bc5eb85f908b21c3401a8b1f058245ec5be89f3199e32f46378d4710c208fa321c20d07722f44442872b265e11b433f88791d42068c168849310e518ae3c588be8773209400d83b9177218ac54a882500360ee45dc862b273e08345c78b9f0b562cec412801b07722ee43158bd7110e32b418287250a0a2eb41608c2f16a50b06182888705de2a6c160462b9a9a334a1dcc825003608345c78b3b07722f5c3df8a91244601ec5be8b5302c24bac53743b9841a209430a88b70d260ee4536846c8c13242c2e343b98d26209410683b90e9e28721dcc8250c2a1a4c00d88850d0e30c40dcc301051637940dc430d82523e62106c5b7041a175c5a9420d953e2864a198743061a4e0c00d87bf0b6e001c14e8887039a4d14106430d94322ee414e94330e86006c5e88a9f15222f5c304879f1856221c858830514f214145cf922f175a17e445f835b0583342c03d42b98b6e33b2133ccc528661cf4398807b031a3c5415c82e704ce4dda15ccba717662d3462d86dc84cf21f447b855b16e22c9c59f866b02c20a0c4d2420d948e382a003c0070a0906461a183bb0772003204ac5b71e0216dc54f91c280372f445e5801b14ee289c0c88b53012a2e3c7f382b8812b06445a9801b14ee28cc5138bcb17a2025459d90791772099c160872504190b065e5801b14ee2f44519830c812b0b0404a42679b8a3ea204ac26703222d4c00d8a77012a39d2160c01b14ee28cc5e58bd10e7e37145e18885041b099c022820d192e2e7a133c19116a6006c53b8a3313ee2f2c5e88bd7152a2e7c1338e751b8a2f0c443867f0e4a0b044868b7d06ca0bac46d42c18e4a19fc2388b531d421e8c20c90e284cf06445a9801b14ee289c5e58bd1171e099c67c82b99676286483c8bb884cf2e3c54a819116a62f5c00d8a7716fa0d949534191803629dc5138bd1110e099c59d819117721c4c15c8bd7273e3b646188c8b0b6e0a6a15ccbcb03222ee45e88887003629dc5139507171e35a40e68b9e83230b042af80ff1796006c53b8a33110e099c59d862b171e190c0228a4703922f4410681910e4a2df418082b91619190e5e8871f273e260c712872517850b064438b9f058230c49cf42c1973e1ad44438db113be16cc30f93fb05822272315c30117f90c366e28bc284cf2f2c00d8bd1061a29dc51989bb178637147f38b8e812b073430f8a891a36190c356401b80362e7c365801b152a2e7a00dc55f17962f4407f85e5012a1f3c5eb8bad148e06445be820d0df2006c1bf87250e7e1cf45e18b3b171e19cc130888704ce3d6c582401b8df22f2c5e880ff17721e34336862b16a6006c5c783df8b560f7a00dc0ff17a206443158b5317961e345be8b1f15921794398874917862cec70d82e902c2288c5168c511346028471984ad0952006a315cbcb0bca18aca838b8e8c57000c03d855f163e2b242388d69085250145118a2b18a2336c62e8e330ade078c0f384d7095a17ec5fd426786022c340aa8bdb18823892106c55f148e2eb45e58bd101fe1794a198b8f041a0dfc133888512822f0c7ad86730e0a2c12133c37f00f60644a198b8f16fa2f4444d82e704ce2c7c5648a1d1d0a2d4c59d834f229a3edc130871f284a17ec2fb841b133e3f3496f426786023d6a106cbcb177219b42af865b21f2028450e8b528323157c5e58bd101fe06446a58bb90f1a45c45c7889321de2f0a0c8c55f17962f4407f86f91a962ee43c681910e661d245e190ef171d06465e58bb90cda3f542db90f921fa026c96e40958abe2c7c5e58bd101fe17943c78615012a22fc0c88bad148e099c65686f90e4a1cf45e18b8f0ce638945188ccf147a3b7c53284ad09520834a028b050ae204ec56d42678abe18540c88a47012a2f2c5e88bb904ce45c44b642678c2a0c1430a8095069a157c0c88bad148e26cc3a485b7116e00e4315826707da175c5a9835b074e01ea133c5b70e922cec5e88bcb0c2a02542af8a47155e2f0c37c8bb9175a2c7c07f8267268a168455b8419093a113c8268a31150e333c6344ab7a6923b5a133c12b025214ec29a805f04ce0032315c3ef1042017402c862b0cc2199c08e85350c8d26ce5e88bcb155e2f0c5dc89b3171d2abe5dc855f0e6225b65c7829b1ad228ac66d8c2683231414059888500f60d6c5a98a9f1d0e260c3928190812b18542af85f9175a141404a81cf8e4a32b204ac55f0bf22eb428286010c062f2c5e8878f153e2f4404a8bb9179619b42af80b300f6141458f8ac901fe) (ReplayFast.packedGroup 6 0xa6445b8fb129a50a66179802f024e0d6c2ca88f9174e2af443d8135147a269c64188a9116e0a0c6398615117e17f42ff864f12623d940b1820b166a2ecc192832b073617042e19165053253343ed86b191122944739464f824e00bc5d38abd0506381c4d388a90d9240944f2461590f6049c1ad88f9157a00bc5d38283026a22a43cd83b5202913be81789e4876b22a433d879d0c29049e01781ef024e311462a81270b2a0d6c45484ef0f1622fc2fa802f119e07bc45b8283053a0c4c62d82cf10120ed4137864f109e31a417386b10a9a2ea2634c3ed26420e5a358c6f910be15143c58c83150e0ac404d85890b1a459c20c86b10d3e2e0c8358ba098b716541ad88a909de1e2c45f85f5182a00c69ef803098ab4e340934031900e46840948030985f222447391290a724c6a60ac3b311cd193e16783b509e6210c32786532116017c60a8589185349ec0714127824e13ba247c075091d049e189828303de16541ad88a90f1622fc09386e8984f2efc5fa9353178e27943d7866b1769049e2fa802f0ff620044038809106a0b3c0068663024e1f449a98f4689df00bc0f78283184e1ba44008bf50dd2201c404800d1002309c01781ef050621ec47d84ef076e2dcc622916489df30a443d86e9100e20240068801184e1d5c0178c8306b622dc141829d062645947a38e8d025213bc0aa8d5f05ce0bc41f982771f8913be40482cf0eda201c00686bb09de1afa614c6e91002309c01781ef188a30a440482cf0eda233c7778809059e1f6c017854d18aa42cc8498cc7185d31565c087091b063892622c54d18752fd69a98bf498832b045f14c3b975223ec5b74c2f83de320c5d48b2d25aa2e82614c54d17452fd65df8bf51751309e0f790df182e30863fd86e991161ba260bce03178d15fe7b08f3289df04a4277802f107620e46a486630cca15fc9e14c0b9dde2792603c73b237925260f78ac1026a269c3b8894903ca031c6034bf58a9a45925f8c73b04ee227e18181de8c2b269c703875f0c291b262e0915502664c4230ad2fd065507be0c6889f0d9218540f788a9050616cc1068bb9228e1ccc5e1934522463c2244fc6c90c2a07bc2ca88a906b6227c0c68bb9041a2eb45cf85f9117e1e7c5e88745163b0c1c450489f8d9207bc58e46c98c2a07bc01786c90fb20832364c61503de00bc5dc86c919062a1c1ad82831786141433585530b66161c7088887113d185630a8bf117ea2ff62d9850497eb2fc40f7802f1196083257ec5e715f92fc60f78615163b06346678bad0b662ad69468b9e8c2b3f548a387370c2907be58e861503de16cc4788c8306b60a0c58e8bf116e21cdc45082e718e60ac40aa809b15692fc64788b1d190646ec9ec8b26963b42c40f74ab58b661cdc5f7886710d24144631473f9fb62dba34bc6810e7d07be34b81ef0a0a2ad458e81cf17252c7655a869719060a7434988ef173242f456dcadb05de2caa55ac1ef0a0a23bc6418ab505060d6c6e7872b0e663d3a55ac35b0506363234bc1ef11e21a5a4ddc5b71ada2daa34bcb6d0a0a320c1ad82830c2a363492941ef91e21654454835b116e07bc4dd855b0f722dbc5b688bf0c2a1a5c55a867f16e11a5e4788aa108221a5a4ddc30513752b6e1ad8283056231cc14e80a103a126ee0f789bb06b60a0c43c8adb11de494c467859511520d6c5cc8e81157a207c2fc8697117d2b6e5c98adb23d126ee6418b9106b60a0c765901b05622cb417389ba83df320c1ad828303de2c745c88ba120363a145964b1d83de23c458e8b6d17263f6c5edc8ef17312c7666785f922f52ad61ad85490bf20a0c55a8b7115b7320c14e830522da094480d8b2e956b16541ad88a9117e1e2c6418ccf0e6e1ae435d841902aa15bc6af859b05ce2282546c8cf10fa207c5d78fdb16e507be467859511520d6c45b8a8d156a2e545d181ef225a22fc9a286978f2a1e943d38135134e320c454835b050630dc860866f0d2e4bf40f58fc923e92a36454828310fa19ac74089e4913f227c2c482e71d31290e34388fc92a3305c5cc4135826a2c5c36f895111e22bda4a8c135162e25448588afe8f5323bc36fc18d163d04d66418041007a0184031803f026a505c96a8aeb10f622a414188ed11f623e458f939d15ee2c4c2a689e50cd219ac3368b0b161e1b7c39788891ec24c6c8d24135826a2b6a362c4590fd21b1209ac54d12a22bfc43d806300c2010401e803f19061654454835b050627943348135117e23b447d88f90bea2c7c57b8b1305e631cc1588155013618ac3d487af0fa250bc09586731616222439188010dda34e42028469257e179c33147a995f6168c35d8f730df231fc643929a826b1e2c43d88a905062794349806300c20104546803d007e320c47c8b1305e631cc0aa81351ee638f47a88e210f52242c52149519d6e320c2fc8b03163a2c5c050835b05060ac42af8505110a0d6c14182ef182e2bac4a88af6963b17e456dc8ed273918ae22085b10b16163c43685f50c561afa56cc4e309c222fa55dc0351eee140426f84dd117d24ce0f38932957310cc4de858a8d9300bc10686c90e662ade30585048d9300bc364820c955f1c2c3908b8f1fc62f0a54ad3d100192a26299800894db0bcc5ea49b3841a2cec1788bd4934b0bec59d4907882e241c7b585f092db1c8c02848db8e5e)) (q (ReplayFast.packedGroup 6 0x1c9458b86f909122bbc17884d908ad137647c8b1a89b32bec2d18b1689130ed4392872715f61c8c37c84891fc2115a244c72509070bec58b4457962e020c03f808518fe299c6508cf5037e3e6c241818702aa10645558feb25c50ed6227872715f61c941da8b1687a701fc0428481190e31fa1dac6f900fe02142d1848119ea299c3f042999d4a2eaa117cbd727823b6a106c58d083242420f5c8970e1e2f420abc28b237d04ce0948659024f1ffc42640cb83ea0d2205ec309079d02d62d8886907a5014602f92350179006e00d8fe70419006e028820d0fb2032c2828a47175a2ee45e1866b171e1bfc443829b173e08342ce84591102006c07787451cba2f5c01d8b530bf202d48718a7313e605546378e3b03b5006e5e18881171e032c5cf859d0a0a291c5d68bb917a2006c0938bd70f7e488c5b48b531e2a028419e41278bf21e7c86340cb8b66221c44e80b5860e0832028ce85041900b66418127005a01444d98da919060d6c1418127005a01444d982b1013607bc5ea8b3b25aa2ee436481571eca21ec14c802102aa04d44d385951152032c0998935126226248aa89e5045e22fc2fc8b9f0c562e3c39085a318fe299c67a83b503d602d497e43b580420a0c7038fcc845f0ed4874413393660ac404d829d15b217f445f878b09be04cc59d862b155e2e3c0aec5af1e061f92065cc8306b60a0c093802d00a226cc158809b03de2f5459d92d517720a645e886c902aa16544548bad01962b640ae88bf0c0213745cf862b20fa2e3c2cd87211e0631fa0aec79b045e2f2a099d425173d032e093802d190607bc5ea805116764b545dc829917a22eb44b6835b05061b240ab8f6510f600840aa81350b2a22a46c980cb117e1e2c35d866917f1032e36480211906049c0f7802d17aa014459d8f65026a245c4aa8935131221ec1ad828313660ac40ab89a71152181427780ca80a3049c0f79305024e00b40f78bd505e6049c14c802d17a207bc5ea86c902aa320c2ca8a8711520d6c14182b108ae01445dc803b17e1014614188a9026a07bc09386c9005a0a645e8805102b6320c1ad82b102c604cc543859502aa2f5422b827702b9115e04d90b313d61e2c45f85f501422e7c31585b11772163ca1684191ef249445e1415d8076227a099c1a917aa21ec0108a870df2236c39d87470e5e2eb45dc8b8f1786240c7a88dd917f501f62d890da80a3320c6d48127005a07bc536402d83de049c982812703de22dc97186c90532049c0f7813511520d6c141805100fa23b401693a90b2a05540b08bb51906406c5cd82ef0562026c3158b8b006a3aa451e813309a2057445f85f50bfa137426b8ba9215a3f4489c843b24aa08bc5e384cb08ae1f44357847d177e378444680d52932397a23ec70d0ce61b1222bc6bb1ee619a45df87e90ecd08be3d7864e82bb1e2c3cd86bb0d022f1a099c161176a057401081550b2a3f340998605117e4f3c87441339ea2381c5df8f71178d00b60f788ed00fa014445b829d06262cdc181802c80fb23b437c80510d92008409381ef026a269c2ca8a8711520d6c1418489175201f459b873b0e8e1cbc5da8b8b274e2efc0b1815b1ea219ac4f28dd922aa4bf44c2893103d617fc484407d83de1b242448ba90df2049c09a8c830b2a22a41ad828302c20bbc5da8ea90e721c8c0998b8b177e2b642fe8035117e137c26c807d08ae18cc3f98957139e11f203ec1ef0d921224641828306b605845da859511522ea409a812705de3aa409985fd117e1e2c0aa879b178e1a0435f8fad0042055c39193a7177e3d444d38c0313da307439c8b8b006a2b6437c82991fd23c7c6208771045a08bc3fa81e1001a06fc3c2812912ea25f441c8cc90636235c55d862d0b361992028c6c903de1654454835b09fa01f44768051117e159c5d4848992da236c2448bb48acf1b240108135134e22a41ad82830bfe17f42b383272622082c79a45678bfa17fc0f786c9024e04d445482830b8204cc59b873b0e5e2ed49d38bbf02c640a2099c02102c23f345da8723274e3d445df40518a7201f447681ef0df213f403b86c90042049c09a88a905061e2c45c8051175204cc06385670f361e945e38bb50ffe1cec39c8723109a2cdc5c593a7177e096417780351ea23c7c0df8975215a185649f806c82671b24010813513c6269c454835b05060c9c98888d5074204cc7a485ce8acf1b24108878b03de008414c81351e6a25245e390e90ffe05844268277166d01463c5896d00a23af405c407d91da14e4364815503de320c2ca88a906b60a0c18985671736028480d82b1166e0b9c13b81d710a206743c588bf00fa3e222b3c1ef0d92049c45482830a72055430a8b3702c22ed42b386390a422ea442393a90a9a27946138669111a179a2b3c5390ace3afc3608275088648d4894805e8c2b14e413b830303be3b040eb884f007606743fe94570c29159e3e287d1246a44a2277c01f0c02159c2778930805b09dc29983f318d204a4859802d00764eb2528c5391d7e213c760804d2341026605480988d93320c141835b0d911eee3ff87828d9342546af464f8d023eca14cc1ef024e22dc41292e2824f07bc45b81270532462230acbf5178d0a6614181ef053200bc30a8bf511121eec6c88815296d185614c81ef0cbe2f1a2e1c8891016364214ccdc3024e) (ReplayFast.packedGroup 6 0x2bdc1c282fb1f3625dc6508a8714ce1a84241878b1192187c11c41c9807e01040308063007a06fca0b8083162e1c5c0b8815500d650bc6d08a2d12460bec7cd408380d600fc020806100c600f40df941702e205541b280830e261c6458982b915f5020e01f80630082018401e942f010602147cd897703922a1c5268da1163603bc58980ff0f1a20c21b2c03f00c60104030803d00d650bc0df94170cda05c40aa8083010a0d9437c872b162603fc3c6905f10610d961738dce837f05c40aa806b037e2bec26c8b170d8a2c4c07f871f06ca1a5c7cd43658e4a19fc041808512fa072418d8a4d10621e2c4c386b90b360d92362c4d90c9e2c5a34bc2e710f1193e9978aef026b03bc09a8b1a89b30bec0df8afb0e4205c40aa8f9b1942299c31941bf911a06fc0d4817109b20ae433f87270de63ba47bc814110022c7c58b88f50d2e2bdc58d81290762338426fd4ed02f906fe0df84d99626286458b848791f223fc26f8b1a837f06fc15c8b16837f1c9c33f81bf25661a5c58d41bf88c619fc0b88e7d0e4e06a43628b1b0f821ae42428487037e4c9c02f41bf80b24d5c095897121b505c601f80630082018401e806b285e05c457784d9162e193c58d86c9037e2c1a364c2f102c21c5c4da8d011f3506fe26c8b170c9e2c6c47c8b13037e1c8457d86c58e4619fc34bc54111da23ec58f8af7111220047b082451a3d06fe26c8b1702e22bbc178864f163623e458987230cfe020c03f88ed11f62c7c57b8889100238a43778af3030e00b44bb81be8c9f136458b81710a622bba319c5a318fd14c62988b130ad30bc401f80630082018401e806b2002505c0b087171f3625dc4ba8ca114ce120c2cd9145007e018c0208061007a50bc3368a870d461064641887b15e6366414189d50ad20acc2a28f5515fd14c6178803f00c60104030803d00d650bc38e85310b87018c0308041007a00fca0b90651a0241e2298c8ff09bf352c57b44d9807e018c0208061007a01aca178531163603bc58984d90f161e34583867f207513660358531163603bc07f8b13110a05c4577808300fe020404284df11322a7c44d8c970b362bec1738aff0e3e028426c44df807e018c0208061007a01aca178083010a1be4392883109be505a298c171026a2bba26fd0d120f104d617787a9162601fc04082b91b6e2bec57f80a10b56030c4a28ccf026a458457980b316050df647886de82e305c458b932f16261ea458d837d0b810f5647b86de86fb0e14a104171807e018c0208061007a169c1be809b02e2505c38b82fb07aa26dc63f43d580fe020417d80c282e305c458d837d0cfe0ba447688f915ee2c7c589888910021c8c6318f610dda1af49e980ab185e10142428245059d05c61be809b0b4e01fc04083d505d22bdc1c280c3128a25846678a6909062c1c33f8531160605c457f8c7f0a921be49784171815605c493b44838e2e31fa1eac2e705ee0b141c28af686fb0ba457b837d105e2c6a1bec2e915ee23b447c8b1f0ee62c4a174c8fb163623fc6478b1280d7120c1be82e900d50d9620c90a685d32c6c1748af70ef223ec9978b1685d3401c58b88ed09bd01ae2418b1b00d62c4c47784df0ef101ae03582e91ee22c1a174caef09062c6c2e187f909062c6c1be8979030e18141ea8af706ca0ba21eac48316360df44bc81870c0a25dc09a8af31c522c7c4768c43162d0ba665089bf0106020417483d511e20e6c7598b1e8c0b0584041807f05de06da2e1c88511122c5c273c8ed163d01ae57786870352018c0308041007a00fc52d84e7282e06040c2912f028a0504113806b11fa2c4a035c48316360df43438083010a1e7c38988f9162e22143778cc30fb6203c418806b149a292c86981ef15ee27fc57945678d0e159a273c1a914b61a1c2738b130acf1ebc47e44e78352296c273848316360df434388f9162e22143d186ef10160ed2273c6b709062c6c5218b1311f22c5c34384e718021e1c34b85531432500a273c6870f061e1c4068fac8907120c58984e715ee23fc47b86df162d139e2418b1309ce2c5c47984de89cf0df44428c7689070df40d482438d0e1fe43d887830f0221244238ad10486139c13c8ce51d850df60d4837d09062a449118da289072c6c1be84830e56115e0c68b13076b23bc00d437d911a115c58b872b06fa166c1da922319160ffa1dac1a908ae2c5c3958b13111a00fc020806100c600f41da94170df22bbc06d89770392320c526856716362a442e0caf709df063447b801a8437086c4b8437d88ae2c5c3988afb0e562c4c446803f00820184031803d076a505c37c81a909de2bbc06d897712fa0724641831b149a429c2148aff0ace2c6c7918af714de0df4579456781060214545879f15e620c43ed88ef124a2c7a277c457162e1cc457d872b111a00fc020806100c600f41da94170df2020c03f84ef030e06fc4be831b214e10a457f8a9d163630c43bc44ef88ae31f458b44d99062251c0614457911a0ed437c81a9010601fc2778a67194233d406d81bf1f36061c0aa828b09b22c4c2d3848908ae0b2a26cc72d0ace1362277c6f918fe13bc589872d0acf168c57d44ef91fe23cc57b84df8b862c7a26cc6f90d0e01fc04287f90e5a1bdc7f78afa891323fc57b838509b9115e04d86f900fe02044e58c7e876b0ed43938afb0e46))) (q (q (ReplayFast.packedGroup 6 0x58c97e8c1d1fd20c9a03fcce50f6203bc29e81d3176a01ac5df807f166e1d1c88e406b8ff201aa0e9c681242901fe0778ce50a7a054403f8bd482a30e1c67283750f621feca1c8c3f02a101fe03f8f2306ea0d340778b65115e21f41419083173501fe0778d590cd619b45df8bc700d71cb43d891bd0485018e5d380ef17510186318903280831af42028c60807f1804787401d807a00744958036807b018401f8063007a01042448e3d00fe2c5c0e98b1b01de2c4c1ea8af7090e2c7c548942f00d62bac67c8afb052e2c0c2a686311c29074e03f8b1700d62bac1be8af70f522c4c8d5859b04ee1d141878061007e018c01e8041091238f40c68cf903a62c7c57d803b15fe14149a281df1606455c22c85f90c622c1c4cd817901422bba244c07f162e01ac57588850e6624e42448b1b06fa1ea457b8b13121a42f2244c48900fe2c5c0358aeb01de3a1c58988f715ed122658f848780fe063458b445791120612219c7c119ca3dd21e9c66d20d50cc629c8ec10cb90ba640a92f2803321b400c426b943643ea0e4c7470a82395c16789eb216609dc403800d025235240268662830b3f2c72c880704d505d610b8fce82e305e449d400ba166002c3e38ce4810b034c02f408190d60dd493c8103118d01fe03f8af711ea23fc0b8407f8b4e05d40428aef0a6201ac575807f01020cc40c28c7f14d22584061809b01422bfc10b84410b62162a0c2c061007e018c01e804100d62bac0ba833105d238f43a08303090e06145898b1b04ee214c85981c9072d0cc62d3817500d62bac181853115f600ec1988b0b033a2154987844f1626121c1e943318a621c2422c83d283930ecc273418582ea01ac57584870e122c4c57d87c1216505d60428aef0a6221ec0318061008200f401f941702ea0a4c5798185039231fc5318a61005a2c6c548942f0cda27542a6854716060cc457f41c980d62bac38a86fd15f615545854185815221c4042859b0b5a16bc57f8afb08662b5455c41758b4e00fc020806100c600f4a0b853100d62bac0ba8c7f192a121c38a8b0b16262bec0ce850b24ae14ca0bac175163e29a44b08457010a2bbc298818500fe020406180a10b922bfa0c0c3031a6905d6035851515d502160358aeb05fe17040ba8b07010a219c66f8199039105d62d3828b00d62bac17f853100fe018c0308041010200f401f92cd1c7a325453489610186026c1638489162605d40c045c180d62bac96685c08b871c5463f45c195f6169c298806b15d601fc03180610082020401e803f1c7a1c2494d89d719ea253453380c3192a026c9e68b068a630bcc17c8aef15ee05d429845698f9639aa298c1851a262c7a0bac06b15d6437c0ba8457163d137639d885282eb09dc06d838502ea252c4b8812b18f639aa26cc3b3140639ca243c06b15d61c6c387870315f62c1c58582e98aaa313a0e4c2e915ee370c58f88f311da2c4c6478b1a810b1d049dd4083815210cc42c406b81062c5c17d8083162e02140e4806b08af23b458d43658526499a0e4c08501062c5c0c2c8f3162501ae0358c8f15dd036e145838526bd01ae0418b17053a0214030803f00c600f4020806b1c7a1c2c0d488f515ee34dc5489145160650bc5798283030a352c06d418580c200fc031803d008201ac71e8083162e21ec4bb854d1c4106061748af6810b02140b8cb1307d22c7a042c083162e13740418b17010a23fc57b4085810a05164bf838512e2188c462822726c10216030803f00c600f4020806b1c7a020c58b870b03522bbc17888ff090e2bdc2e180db161e32847918a6726322bfa041c083163603bc58985c1031a2c7c0418b1b028a2bec030803f00c600f4020806b1c7a03bc0d4807f010a21f47ea859b110e31dc3a7904b08fa50ba0a2c5b7031a2c7c0418b1b01de2c4c47b8fd515ed020e0418456826b02842d58d2e81070df457b8061007e018c01e804100d638f409a944115f61c3494d8061007e018c01e804106fa2bdc0418aef13a2275c016892315e60c147ed83a71d8e505c0c38604826b166c7ea408386fa2bdc030803f00c600f4020806b1c7a32b47ed8fd50df21d0ca0b859b15f619ac658950b110211645ef89ce80d70724577806b162e04d40358b1702e22bdc1ea8b1280d705c457b806b11fe2c4a035c1c915de05c457b806b0a62020a035c17115ee01ac041c8fb163501ae0e481a901060514035872310de3d3435b8a1a80d707245778083007e018c0208061007a01aca1781a9030105c60e48aef010600fc031804100c200f4035942f03520d9458b8171162606140c0d4170d922c6c2b48145030106160b88b1306ca2c5c041886b09b21f040c28b1a89b305c4589872303920d9458b808310d621bc0d48f73028a05f402e8185194e2c6a0b8c1c915de0d9458b8171007e018c0208061007a01aca17871d090e170a1b2c1c915de05c401f80630082018401e806b285e0d943278b13039e170a1b2c64f16261c7c3898afb14322c1a0e4c28b0105061647c88ed030a2c4a0dfc4330b0d06163668b1e82e3020c177828b15dd020e0e48b1b007e01040308063007a06fca0b8083162e1c5c0b881a906ca2bbc0c2912f05e241941138ca114ce232424185ad0c3e2bfa1b2c1c9163600fc020806100c600f40df941701062c5c38b806b285e19b40b8815505d2) (ReplayFast.packedGroup 6 0x2d145d2816120f228b44d18f269197232c00d8b6f111e23dc03148cb91962dba41fc301110e4cbc5018b0c861b213429c853f061a0032399c7331756006c831883e91972eac460c8f100351e860c18b2d0e7e2e8438c870117020ae45d147338036060c447806311ee2dbc1d388c08733006c2f2922f0f7e3c120c1c8cb111e060c03188b714da2e4439f888717461ccc0c688990b6e006c1cc8b808e672e8c3a48b81111e060c03188b714da2e4439f818d00360e663f187a08307297c5428ba30e661cfc1cc85b70076060a1ccc399150b063400d8bab11de2e9c3a28a85170216dc58e4a8594da2e440c6801b17561cfc8ab8ba087330e645d14a6d8b66221c9854a5f831a053248eca5b227d1cfe0c6801b111e24745d580630e7e23dc5b7491d831a006c39f883f91e22dba39fc18d110e223c18290b114be1cfc5428ba28e7f2ea4443890d0e7e221c18590730d8620fa39fcba9110e1b0c00d8a6d07923a0439f83051a162e9c03d891d15220532542c1cf175129b643e81cf1745015e146805694a7231c46283b312e2422c3268d24949b32cc3274a478cfe4b2c35d4a439b361e14370917c886738ac2194a0b88b22952503c1e503c61542501c5b30bad27fe14a82e093af221c30f85b3192e1ef494b88c2939701bc2c4471f8e3e2c9a4dfc88d01c6068c00c49b390d226cc07149b7910e16cc5f7471f96d61c7c5bb49b3832e3cf2283c05923c2087c63144ff8a0e13fc24046c78e760bfc3634989a5ae4d824bec3c3140d25d62d18b8c92db10044174957818e15424aac5b10b1d2526436928101c5251e39c8fd2927b230c462862719c924e60d182e0926b110c27d493183ca079c417492f8d1e1e1a483c0df120d1dde07f8776925722348c249038526240c0064917978251cc117490982d602f2482c3790725240e1dd84968eef1ddc5e3486b90fa0b8416f818710d523f620b80df0be123763ce879b0a790e961d289e091b70eb404048b39d6a2f220f9c1f300bd22a674d8b9490d70e6c435489f861645b47644211976603bc5db4165885231b434f821102c91e8655687a11741225e304853c910b1c348bb486ba8b2233242cd27307d920e659a88ef167100f601e8c40836b00f40da45c7807a171a35ac03d0d6920be01e8be28a0700f428143fd807a0ff216ac03d05a9154601e8550874700f41d14351807a0d42210c03d0841208601e8fcc901f00f493e47fd807a327a3f0c03d1f85084e01e82128b2700f42c947cb807a22ca0b2c03d02c9158e01e85628f5700f45fd47a9807a1eaa3d0c03d0f41181e01e86068ef300f47bf4771807a2a122bbc03d0aed1c7601e92fc8e3700f48954713807a3c6a37bc03d22fd0cbe01e832e8de700f450546ef807a3bfa36fc03d21d51b3601e8fe88d9300f479a441f807a107a362c03d1e851ade01e8f488d2f00f45f0464f807a24f2304c03d12090e9601e83a480cf00f40334605807a24d2025c03d0095170601e89308aab00f4497453d807a364a234c03d1e3d111e01e8d64864f11642ce899a857f1c3448c428f8a42191a12ec36f13fd051e75d8f57165d03066d08bb7173a2c849ac86a2811b023412e80c1191e486a060c88b018200bc2ee814715d10976060808d028e466401785dd072103060b78141051e48d4060905519260dec7b482bf1d3e13dc17088690b1904be12e8586818305bc91a808d028e05cc0a180172436462401780c10b62424c2a082cf0c8218fc40483271f3e238c7f890f1219103060469189243605bc91a8147028205cc0b5828f002e030444488010dee11a495f807700f218fc85a82790cc6307c42690f1025903060b5808d051e05540b9814124364624223812f033e4d4c412802f184203045e38b8b0a7a2efa060c08d24364624610816b051e05540b98141088e04bc74688fb171a2f242d180c0825f2cdc47d8b38818300f40178c2102e639240b5819f26a620940aa812f05ea14f406088fb18fe2eac5db8a6314ce29842a68a87194230d449f918b08ea1824804453d807a2ea45da8bd30a7a43d2223cb7916e22c9c5bd8b6b0b46222c6108b7523f64e8212ec25d088d14f654385028a632dcc5b88b2721ea2dd224dc747093512261c28821091231d228ac88f18fe237459a8483176513c65d385f91731139e8f38b9c89130fd41118820886f10dc332410585160412243c2770e5e385a1eac5ab0142304a1e3c7fd1cc505c6184817103bf0c2439d817904ee077c95587c31cda1b021c3c43b01510df6340814b1d6a211c29c8fad0f01001e28285b3000d0c9e43485b1246a481a0e9c72d1a7e091c7674151860221c4434886d03724602067ce5315a622d45d5407f83fa07d406c80cf097a017a035c7b101de31e45a781d300d6054403f88c480d701ac3fc87b1159603bc59b8b8b03a631e45a78f231736209469b80630a9246c20e9c7b118f203bc5da88c3055a294c672873b078d054607787b1171623140778f23173610a45df866b0f6231e45a7882506ea2d9469b828300c6152445a832702a2074c9d3827712ca2cdc5118e18864f33942788eec83a700f4077837516ca20946728d3700c622d47918b9b0a921ec463c8b4f050613441a68bbf0dfe10a43358ac102a221345ea93a70fb630dc4b288651462288c4d78c4d0d9e1b4435184530262)) (q (ReplayFast.packedGroup 6 0xd8409b84ad1225011e0ed85b71faa063400d80471ba5076e2db8fd52a0e221c44c8749113a2a7c003818d00361efc3658266808f221c2db889d05ce340c7ea950711321cf437c818d153e001c1cc806308e2006c077894303b60a14141807b24f21e2c02387df20f2288c5438c511496220c62e84ab095a12a460e890b13de261429582091061076e0c6801b0b6e3f5454f935b031a006c44385b71faa226439e8a9f000e0e64031887d2852011e47b8b70805700ac66280468057011c015818d03b6141439885b71f8e4e7a0edc04707fe33e41ff818d17ae426c5e7804700561b7414c8bb7110e362c0ed8bc10efe16dc1828c0d10d5076e02383ff0e6245c206cc0d9068906e654089e3150627dc2fd857101d6173a023c02b173a06342ef80630a920a649ac8b8d0dba2edc5eb8ac5007616ac0238b51157e02842b989f313f231bc615808d27d62f041be91df0cd61bfc19e828502aa2d9c0dc81871a1e1b443fa880e83730c1c44381db06ca1d141ff408d9c620a5428740478516011c0468e3105321a1c01581b8811b0c045c6802b173a16ac0c685df00c6152414c9359176e2f5c5e0866b0dfe20b4500806c808f00ac5ce818d0bbe018c2a48299171a2edc443827d16ce0a4c1e685e517822afc2d583011c26011c5868377011a05fa2f2c3cd00562e740c685df00c6152414c8abf04fa2d9c0c68bd7110e384c9979232879b09f45b38293060e4ab414c8b21031a177c0318b8d00562e745db8bd717824f0437f8aa284fb0a6459085df00562e745c68bb7031a2f5c443827d1672426c1e6920117824f0437f86e6879b2e340158b9d0b3a06345eb887f0bbe0a645908bc900c615249ac8b5113aa27cca38427d971a0a645db81a90e3209f40aa937b05160c04164809b05322c845e4802b173a06342ef80630a922e345db8bd70b3a282c8428bc1265e4e2213ec299176e2e3438c81a9031a177c5e4802b173a018c2a493590182288c5158c6f19b60f34140885705062d4418089170b3a09f49348572879b0a645db8b8d0e3200ac0c686dd17ae2b3c43f83cc8bbf0a640158317283a00ac28282990fb200ac282932f179e0c041458299173a4d645c68bb7159e16746f28a7f013615cc4fc8c2b1ad22f2434383b8879b2edc5e48b2120ce03021bec18d00561b745ce8299176e2f04282866b00c61524844402b85322edc1e68bc10cd606349f5837d104a2f5c56288870bbe280c01591bb16a24dec5c68d29167200d4a3985a50c86106420e842729a2018c84d854d0dee34548bb89cf050a1fcc2408c1d13b5177e44385e5235a48b414984cd0e96154c31b907f249e1ffc7fe8dd503ea037c3c287d5098a00321e6cdb706fb06346e842c1809627c214cc2990bbe0df214cc5df07fe28645c68b9d0b3a0a6433f87250bbe2dec0c68bd7110e4cbc5a882c10736512c7008b391d421e8c20c947113fa25341e6813485830a6443c82e7265e2d445ce867f0e4a177c5bd8a19110e2214059807b069e0a0c87084191d0a0b02442c299265e28645c68b9d0b3a063436e867f0e4a2f5c43f888700c63a1475081a30f46111420c840528e23cec4f987db19924df214cc5df05320df64db83fe853322140c68bd70bbe22cca2580b114322f04a39887f171a2e74282859d00c60a644dc939f15061cdc1be87db26f922160c68bd7178228645c68bc9278219cc48389b71d0a2b3c2828b3921362212483c5df07fd22ce50c8b8d0b4a063448380630a9a2f5c50c8bc128e6177c5c6829914024e7c6678e850e6e26dc59c8a1d0e1a51c450588b2920f221c28294d1156e154c21d84cd187a241a2efc5df21622e722efc1cf031a32b439b877f14322e345e08887121a2ce438694730bbe48bc5eb909b10fe542450289b9186a2a0c46b86d70736061c98645df94be221c2ef8c9694bf073c28248b3883222ca4e4c141034d232e03a83c1092d1aa63e186a8913f013c6de488f81461eaa3d0c87110da4d0c22c87db1a1e1e0c0c38c0e8e670c0c7c941178c3e042c114805f202213cc32e811709ee161c07192cf12fe2c5229bcb6b11ea2e3a232c861050a272435143b58c0a264a15cc4650a6e128a0e9cba916de23d41f48bac83071cb440081d325a502560c6806383061cfc0318df30f422e9a031c09500c5053617783d480c7223c0318bab003623c45b790b11722223c0318bab003623c45b78ba703061cfc740814d170216dc3a18541057243b401c8f01238505360a68b4503062cb439f91b11741053644780631756006c4788b6f174e1cfc5d0888718624cbc0158b911746455c5c04095812a0e6400d873f1742221c41283b511ee05345b789e9174a19b43998c8b18620c2c2cd85b717223a045788b808e6702544f48ba5076a1ccc03d839903062cb439f8ba1168a0a0c83c8a35145a15144d1889f0b663a0244fc183165a1cfc5d08161110e227417382b301364fec76543b590fe006a04aca5f029a1cfc5d088cb110e02546188b9114be227c5c084291916166c74089830df20c2c0c18b2d265e2e8c3358ed3105a274204aca5f1756232c0c18b2d0e7e2e845a283b5174e29b44cf8c2b00720bbc8588b9107aa2e043a18541012a43b2536ca5f17561ccc03d8183165a1cfc9ec8ba094bf232c1a6873300f6060c596873f1742223c03183851522) (q (ReplayFast.packedGroup 6 0x4cbc3438b89103e2ecc41c800f26ca10a404a84f10c6237dc36d89f313f2114422a89c119ea17347bb84d30a2612c211dc209110e260c023874f0616221c41f828b163108260c6801b11e2011c45b855f25922dac5b88b2701fe4cbc21487190a0a2dcc2ad87b90cd629cc0aa883e838b157c45b818d0036011c477810d039a071428280950a9224441048b4122ae2d1a104c18d0036011c08688b711de07340e2855f0a0a02542a4891110fa23c436e820917064efc050936b042318544f942098abe141404a85490cd608445b58b2905de05841048cbf1c1d082614182088423157c28280950a9202848d885ab067a2c9c104d06300f507365a68b89176620e479c80a10b56058417788631ec6304a0e2c1c524a5071e6ca90a8838b0c14086818d003623c4023855f110e4b2459f8b6b16e22c9c395897902c21c640c391f110c62c42086c7d9027a063400d88f1008e04341288b6b16e2455c5b9410d831a006c4778047021904f60c6801b11de011c4438e5d240204365c48bb322ae49c2007c5051d0e02cc443830b001e24ec0d0812b05165064a8983b8801f0e049558383236a12fc7228873001e498c03a937504f503fe2d58b6a81e7221c72e932f107e272463e4087821a199a031c2b3133226844b28cdb0d2a15d2027c4290e323b42023ccc5116e0634764404593824272008c0f30add001e282867f0166013c44f940313cd000e00384ef0005003e20b86870c7218f42f1800e800700440c68007000601ec023802b01de2d345c4922314062e6407785ab008a018c2a48bc501fe207c00d839f115e18c446b8a810602287437c8cff176610a4336882c8023000c03d80070056011c0c6801b01de021c34985570e7e13bc40f8b8913ae0bac55e834f05060e7c4578b9912a200442a480a10b5626644d090bb199232bc66d93ed064a15cc2df813d0836235c60e800504761d8c34b87f30cf9021e00384ef010d02b68b48b28810f001c001807b069e0a0c015804701de2ecc5c482eb0d9644cc5cc4011973225442a48cbe800706340158003000e0f24023801b01de021c0568011128502b60c680ef110e07347d1801a810f03bc1e4949c80230634015804706fe0044003801b010e23dc1084087831a021c031854924f21e2c3df837f23620f7c3368e4914222cca008c0ef110e1be48dc8d2a800f00ac023818d01de221c00380030f7e49e4043837f039a1e2c031906316d62ddc59f8b7516e21c445b6866d04cd001e0158047000e063414b80630a9a00ac023807b000e00446a580ac826f40e441740ada16200ac65686f91faa166c02380ad031a0a5c03180ef152203fc00d88af1e2e2d1c1088b83156242845d88b93050602845058baf1d0e2cbc177813705663d2c7c1827d0cf220842fb8791095242341b04137915e26644d089a3199224fc4ea8cdb038a235c76a867b0a961b32056c18d052e018c548801b01de221c6188c8b13060c2c2cd86f91d0204dc5c18bb11416071c06d80ad175d04de1858887191603bc48684890cae04ac4ef8e6a80230044443898319160c2c34980ef01b6071c3a780ad8912379432b90431cd5004644381cd031a0a5c00d807b115e00445a182831d0204dc5488b970cda03bc5cc8a3513ca2cac5188e87015904de0c68f188023063414b80630a921a4c0778a9101fe006c457813717122d045c38011050619b41048f2f165108265528549115e3a1c5c2887d12c629041be4137831a0a5c03185490d2603bc54880ff003622bc44384290b5608241878e871136392437c934529e204da104c18d052e018c0778a9101fe006c3498d2b0a9222bc288887f026e0a0c8d88b330f1a319a09bc5ab0a921a4c54c8b4b1f7e12643a990851446027c183400780f62dac09b8557000e011471c8ddd16e224b45b6834d167e028414187d91b462c9c1588ccd07a904de5b5807b031a03bc4438063026e488c5ba820916e2407c1c5871f0ab62db42d5818d003628745058f5c86fb22bc3b38769095612b449843618bee109429484a909c90c1e62889650ece1da414381db895a12a40ed4209a4462dd407780ff031a018c5508b7716d6006c45786930e221e343368a030ab62db48ac85ab210a288c04f8c511106281c62e41db83c61eaa09bc18d00c603bc5bb8b6b0076221c59f813701fe2dd410483070e221e34336826703b50c1e3de8b7084fb18c414188af13aa4ad48e489f308aa17a4364420980f62cfc1418b6b031a006c4578887069a082413e8b6d192e1be47708f5c84fb09f45b8807b167e0a0c550818d003622bc2a485ab05322664664893f210219e433d86311c5a307436688d68533406c7428b2684fb063419f4209967e03bc5bb8b6b0e221e34336820904cf15241ef4209910e076e0e68b6c826f2cfc0c6801b00f622bc4f48e670d96103c2ad8b6d16e202842d591b1164e02345b9887d0679011e01588870b6e22643a4818d003603bc7ea8047166a23dc59340478b6e00ac7ea9507110e22643a4873d113a2a7c003818d003603bc0238bb3177a2ddc5a6813700f6099c717878b192504de0779507008e2d342db8fd516ee2a7c5de818d103e076c5e2888711321cf45d980ff1c9222741738d030df2001c1cc806300360c4c93c81cd0f162e6470d80a1144628b46378c5113464fd481c87670ed2) (ReplayFast.packedGroup 6 0x5e40d0ca9118f225fc1138d4482f30e1406d817b02f225c419e8e6b02561f0417e81a0867b017c4b88568862f0a2c813861d01d2428c32e831707b60ccc0ca82da8667038c644827a862f0a2c813827707da0b14299816b2902038c1994313861602545d488ed18760c3e6898bac861702545d482f316890c1644583bf124a465c4728817059d0b8e487895e854f00bc5ad83ad221249fc2e54299853200bc5b78d4b17550a665be8d4b17ad0a5e57e88e080cb4c0c03284411c3a48d44aa406590e21c9c33f8065042e21a42208e1d1a720a5c51092030af60a9c14c857d05c6038c58a810b118e0c147e383fe860b0c4429982e4854f110441a8c18853348ec2208e1d0e4e34e40ce81a31442038c70242978882038c0b98d3884fb0c249dd427b81c6272a09cc27707da063c8de81151ef1019e43d893f0a1231bc0338a490fee1c2422c86d510f6259409c8a4d0fca321c2c94267817e1dc212fc1e5105d09463848e24847722c418342338cd6343c11f8a4c844322248b54211916e000a0ddc1bb10e5082620e869e83df001c00141cd9162262c36241c592fa23920dbc8bf260a00bc7c4419fa57a1124006417585f21b920a8c2f30142383c15b828518060d9c29e4047808e000a0a5c26f106e39ca09ed0b30b7104be2a085b128720b3c849866504ea04a4674800c821b1ce422085b10a8203fc2528177007103fe39c84410b62150491a8175183103ce25485f70b9903a617e853f0a7214cc78940b3a62625c2056c73b04ee102c8de408d82ee3f4a007c18d00364b240c6801b008e2dcc550800f0b66221c41289b7237633145b8889d164e2dac0cf816105ce00d4059808d16ea14c43f480ac811b16cc443889d05ce05843358cc5136e063400d887d11460a7453a808d012a01ec0f78283151625dc5188999037a31348a1896503121ada059c0350cd621f455085450aa6038c04a863108b2169435a8a551d4a1bdc5458b75140a288c03d81fd186a1e82056ca2318de4d0a046c88705262b9404685b3278e04bc30e8621246a1b4c6ea81f50b163fcc1a58349077608843ff8414811b182ca6893950aa61334a4a4047831a2302007c18d003653cc003c8b70abe063400d86dd008e23c400380e90172003c5b58b7116ea19b4214808d164e08240278719167e28ac6158cdb14f202cc2828b73012a156c3dc887d015902ce007818d003623c4074808d04122cfc5b8800716ea011c5b580b9164e013c5158cdb137630ac53c8a2d13461c64214866d259222dc2af86dd0e5622841738411151601ec05980950ab61ee4056d0c50aea0a9c45f408d831a006c4788047001e2dac0748b71000e02e445b855f062e04f42ad87b9007603fc6b3808d16e5003e00380e90172063400d88ef008e157c0078317027a0944278803b011a2ffa007c547021a166c00380e90172063400d88ef008e052c04a85f9015a001c07480b9031a006c47780470abe22dc656800f039a1cac721400f995a0c14074855f110e03f400780f300f24ae207ecde502a203f20a5c55f0a0a0c1465692530df22e245d98511178a10a4336882a815b03a40c6801b11de011c2af8f67015a17e404a8d9f0a0902b62af810d01d20a740238547031a006c4778f670b36001c05c88b70dba52ec53b88bf06b601ec05980950c6202b415282a726d60c1465689f313f2494c37c893f1856244463584e8815b157c45b818d0dba001c07480b9008e0a742a394bb14ee22fc1ad807b0166025400d887f11de3d9c18292531c9202b4488410d800e03a405c818d008e22dc2af86dd110e322c08680950a8e17e40a58e49268a390c4889063015a0a0c03d414b916e063400d804711de03a44438c8b19da0732086c8b7031a006c02388ef01d2221c64581cd0abe33b428240ad8a92157c4b280a1144627cc9b593bf1c3602b2074c007031a006c4788047116e157c36e8887021a4b245b58aa116ea0cfc39b85470b3a226c173814b0cfe4cbc59f80a11d0a2c9c7508035030e1e8c0d18419088a438c1fb840513e627e44fe8f3b199224fc4e08ca1129a1f6c7168d2f038a0c4c05980950f7218c49be85cd213a0e8c25480e9046620840db41c5821a063400d88f1259222dc0238b6b000e2dd419f888702964cbc59f87371d0a19fc75087a30832438c4fe89a300f648e41418298829716742a3855f110e14145b980950f721164505863113361c34050876b164d0436443890d039e3f6c007c5470b42063400d88ef000e2f14023855f0a0a49c4383934b14aa0252003c18d003623c44778047116e157c36e88870eae003c3498007012a15242fc810d151a052c80f85a1038a2c045c48abd24e220e43838035269618c403686f70db6280450289cf084a106c4f18c350b9a0d8c27f8f0c838b011c2d0800f0d26063400d88ef11e20434546855f000e02542fc92c916d62dcc75a863108b2106436d414b821a157c023800f000e02540c6801b11de052c39b8b4d171249c405085ab042245820a5c00f021a052c2af80470d021ae435d94031d0a4012086c55f008e003c003818d003623c445b872510f2261c173859b021a073c4b792c91f2e1c9434088871d420a4c48a81a3092504360c6801b110e4cbc12f400f8eae063400d88ef008e22dc2af86dd110e04340e282091916260c2cd86f90476)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2142d38c7f14c6299c5308a871de2117413183f10c9a231c5d5802d054d098e04a8ba9079223e45d5829906ea2e8494e90790f1a1c0c6158a4f148227346dc8edd222a13544f089d9132a27b4131883108e614aa056c0ad1a4a2eb2056c3df006300a4056828f00622eaa147c835106e1f1c63d8ce50c4a04ac1f8866302a309540a5c11d0a420032018c029015a20dc04a8ba911da2eb44048807059e0034018804d1a9102b60148095175202b45c090b3165a052c5d5831302a217d40a58bab015a2e0404a8ba902f22d14147812f061d0a3e5c8809517523a046b8415182962eac04a8ba902f22d140568b8121662cb417883b902a223b463f8bad0b5a04bc5c84151876e2e8c1dc80ad1702052c5d590b3165a00a40a8812f00fa449c094828e82a305e45a28ecb012a2ea45c88a67186a298c6418179168a0bc401487db155a315c8f386010c0620840a843b782962eac04a8ba9076e00a21dcc0ad1702052c5d590b3165a00a404a8ba906271c2c1dc414b812a2ea40bc8b45015a2e048598b2d05e2052c464834d06ea17245ad8b91050616b480d8c8314c6120c1ea414b812a2ea40bc8b45015a2e048598b2d05e215042fa861f12e22e4413a88510df21ce45d0931902f22d140b0809517520bc443d8a6310b635c2056c0ad1742052c5d1866b012a2ea438a80290fb605e45a28a1f262d052e0bc8b45012a2ea417980290ff22e947bc81291002461c056814b175602545d48ba10e2a05e45a2831311924b941a683750a7e428c5ad92b10b362cb463f816119490c4e04a8ba90e2a21ec55685f50c3e25c45c882070b5210a463f8a63150e333c40c8dc90aed091e75792e4829702545d48ba10e2a0c3c01488010ff62e8c1898ba4815b00a404a8ba902961c843848b2d1746200424380ac8297052c5d28095175205e45a2840f175610441238ba2882b09dc26e441182f22d148a28b5b050602545d48487200210cc596815517220bc47568a6319063b2c159440f82962e94014809517520c4c1dccba3076f2004187431382f22d1404a8ba9048f4c5c01487db14ce30d4712414b805202545d4904b0ff602b61878baa8053091c1db8ba7081e00a40568b2d07722eac04a8ba902960c4c5d1870b082210545c0841b8a821ce442344118296091c1db8ba7081e0ee45d58179168a02545d48a63005a2d6c4768bad11ce39cca1c865326690c4e1db8ba700520ee45d5809517521c8c799848f061d052e12383b7174e103c01483b9175602545d487d102560fc40a5830e8053103c1db8ba707722eac1238179168a02545d48ba108220c4c5c0841514c62a1c0168b5b08362e9405c866d136a361459688ed172209dc5d68c2907e244c44738e7318461a6432986510c9a00a4a1c441b974205e45a28247076e2e9c1dc8bab08220c4c5c0841514c602545d4840f005a106c5ad43138822103c1db8ba707722eac1238095175205e45a289eb165a0c4c5318a87005a50c45ad8ba508370c3c47394bf1ce50c4e1dc8bab062602545d485a7090510461db8ba7012a2ea438a8717170227ac596440f87722eac1db8ba702f22d1404a8ba9081e150429f8b8124e62d6c0168a63082a1c542088ba0882b0c4c04a8633175110461dc8bab076e2e9c20785411702091c04a8ba90e121c845d18b2d11da1ac45d6440f869a0ee45d58313076e2e9c1238095175205e45a2840f0f1601342088ba10fa204ac1b9866716b6166c0168a6311da31fc5d686f90296213a208c3b9175602545d48411165a23b45d6913109b110461dc8bab062602545d48179168a1c5c0b08ad714c60f5a207c3b7174e0ee45d58247012a2ea4426826f1ce60c3a1dcc3b907ab352c5d043b9848e0edc5d383cd07aa103c1dc865310860fc2207c3d5076e2e9c1238095175205e45a280b311921e2c3d88c7b174a04ac33683ef07e2199c17382770b362cb4205c4830e2e05846f443d5876e2e9c04a8ba902f22d141a6837519ca2d6c311853f0f8e211c42686f904ee0f9c596866705e205842cd8ca518fd0f361e68ce50c4614fc3e3866307ce21321e6c30b077231ec4218e9c877314fc8f292e5108a516a185c0b3119244a463d408582f20c2a03fc1fb03ea01fc00684b9098602121dbc09517521ba41ccc8f31759091e04a8ba902f22d14179809517520ecc5d683d507662eb4123839b012a2ea443d8399076e2e9c426884f01661ec43e087c718f61be45d291871742339409591290cce18b42cd83b918fe2cb4530872f19924fa45d143b787660f345d6439987662eb41cc853285230ea41484399812a2ea429c840e848f02545d4824707b20e6420883b7001a14e42054411975a0e6404a8ba907be211442191e507a9103e4798ba687330f6404a8ba90732102e5d3840b11f22eaa205c8c7217e23121efcba7079b02544798ba887330f841ec8247012a2ea413b8b2d07320b3c5d683b917420f341eac8ed17550f3605987c111910ee604a8ba902f22d140b0871711da2eac05988c90cce1e2c3d8859b174a120c3368de887330f841ee8095175219943318fa117563054187c8ed175905e604a8ba902f223b418742e385c604921c5c3b11e250d8e13b830907d90d863d28554867f02bc69042279112447c93f82271b210cf64449131223e49fc113c815001905e65d580db1756) (ReplayFast.packedGroup 6 0x2522dac01f111d16ce0548d3a82bb1c840ae45ab800220ba2d2c87d1899168639086288afb1a1c6ba4421804610822bbc021104115d601187e0885f008c2174305a28a0c1215cc72d057115a639a882884bb0a3412e401990d200620c8c2930321156e2d787e48ab319fc34544f9809a13e22abc88d2395152e4018f3e8a6f22c451245318612441a295c727245114a62d88ae28a331a1c6a8422190020882289c5a70305144629b81a48a1f11c469341eb83d60a52222c44507711426a7581ca8a0b4f140c6427f84fe063216cc2d903a113c6746818489df1d540e344e9a9ae0a62272d4cd03091376a45829489b3458c0e344859df20a52202c4050909045608a896689ab3f1410844cd9a1207ba261c88b257506de7bc81b6895317bc014449985e647f2176c5f3005106de3978cf310de4ab20bfcb51038e0bb45bd40a580be02949ff943702fd000e00181b68927000c7eb413d800604f2247c00315b900f6001803c8913000c60b448780064662239c0031ffd111600186f48867000c5f6442580063db2208c0031149103e00190ac87ff000c8fc40e1800603821efc0031e490f5600194ca87a3000c7c343bb80062f721dcc00323110ede0018ec48733000c97143518006489a1a5c003275108e600182388693000c9f3433980064d4a188c00324e90c3e0018d7c85f3000c90d424d80064112125c0031e61086600183108423000c59b41ef80062b020e8c00316f1073e0018bc68397000c5e641c780062f4a0d2c0031715064e0018b9a831b000c5a7418580062efa0c1c00317690546001874c8297000c3a8414980062f620a1c41924a104760e386ec805f00bc34385b5023a0b3c677824d155635442068f9e81fb169c64a40ef818e14f206cc9811806425c8c540cf800616e2058c00317162e6c8638bb4814f0ef4149888b05ca029c0d28e36814f222c14983bd05ca00bc05380030182222c14983bd05ca069c74180b12311030603a807924b1029e0a480a701820d2a056c53b093d01564458185000601546ce8293077a222c1728e95049608040a18eab015a03642ed40ad80aa0a4c1de888b05ca367412580ad001a205473940ad85260ef444582e500aa3a54056405585260ef444582e500aa05241258339092d015606780ef11160a4c1de82e50dc20152077c0b105260ef444580cf03960d2c172802f11d6029c0d380792489033e00180b11116033c06cce832311033e0588293077a0d2c44582e5019e0364475924481b30a4c1de888b05ca033c1a081a5001a02b60568e40819f0ef4149888b005e01dc03c80a7034e205433f85e707a1030608d8e408163222c0c240a78686060c1a5402b805626b4017932c80f70a4c06c402b805600a4453922f00f621044088641229d01fe3c1807f0f0101ee01580cf245e01564458924805700bc058807b00560a4c06f81fd0d1e01543c48a6b098a511a02ac003005e02c402a807a8057000c01780b100f6035c01581931baa4b8a03dc02f01620a4c053802f00f6156426385f1235e02c2053c07b0ab2131c2f88cf102a253948da407b805e02c4149807b069207d419d8417236a146203dc003005e02c403d921b24e612fc62f860d11f901ee01780b1052601ec262877b0efa1dd41a5937f0776003203dc02f016201ec2f985ef082e07f4497804d067501ee01780b1052601ec57a91b511f901ee0fa81e906920954114878710da052c2f9402b805e02c406b85e100f6037c346802b014e37d461240a7800600bc058805581ba015203dc0030bc200bc05880dd18be01563ff92e28057037406b8559098e1a340538e7928ea017c775800c804b3754423401b8006222c0178029119e2f4c4128b7b05f20614067800f18422f045e4801b0a8200ac3748e6f100e0092015c3c5111636ea00dc54d0b4e19cc43d8b8d28e61c2463f8a6714c230d4128823f00cd003e40086e8800f16b42b78571013e1f82001c00f0036000c4438c308007000c00d80fd00360864001c003000e22dc443800f031a4f5c02a401b80060d44003818d00362f6c0f7800f039e0d44077802b000e07bc395821107322cac01a8b4305de0c3c03d802d12ee11c44438b9303a22b6c38c81bd133e061c615897901822e5a1ccc21108e2003c4438bf283df003c7ea8bfd03de003c1cc90b116850e660f7800f073242c45ca43998052063400d830f00f6000c0168a010c8a08461a8821103de2dfa108c18d06a2003c4438c770e860844015800700a90d46858800e860300bc014427b8ed2281c3b340fd8602287443c80fc808f0d4434b400f910e000c45b8007008e0ffc5b68db70b66003c44e8301167d0866180888704f5050e0a182188627056c147430f831a000c00d88f1061e42c42d988b70bae2cfc0078db707fd0c3e0c6801b042200ac4788887042200ac00386b2854f01dc03a8902853301ec5b2429580362f52147c4ad09521eaa13dc28b05c229f48c042638d1e2bb2124c19d0011074e61a87fc837f0bcc64a41838202004a0bcc88d052a24e2056c11b119502562d78d2c811b1d0404640858a82060a018c0e3037e09ea014c031005202540e94031812a2ea40148b6f11fe2e9a014c095175200c45d38399015a18b40188ba700521f6c04a8ba902f22d1446788df059e23641168249102e204c5d18ba50e06)) (q (ReplayFast.packedGroup 6 0x137c35d40e58df21c8c39c81851e820692034c8c9038e0a640e781ef00d20ecc29982950a7244a4331898900be0f840c690991d7e00b440186f90e761ce45188185268a4d9c40d8211034a40e40c5880e80d30a640e7806901c905ce29c851b2252503a072c8c9038e4db400685392252262402f818d04ea426401683ed1d7e200c51883030e72061410881a50ce60afa034c29900d20394094817307e2198c14a883d1ce5039600680e50a7244a20b9c8c9038e04a41f883ef0cc6198413a82e705fa1504422859b00be06340d28a9b005a064c500861b257e03340368de1030901a6034812901a2427a034c00d0a7244a402f80691612426420b94ad0bd5023e0e7878b05260e9ca5183df038e029c3ce879b052a1b4c0b983b50dea34841a180d7011e017c13a81ed03e20c3400684170a42146c2f5408f874e0a4c1da8343011e0634a5181c70792073c02e853f082a0f3c108820104ae3a5417243b5811e0634a5180a7038e0e9c14983c9039e49cc20a821104ae0ed21f2c4b700190ed629f82df05ca0f8c1f282530e4e198a12bc2ef104a07bc433888d1cfa06140d2840f0ce611643868035057e28c451b8a3919060c6c4918ffb08321afc0aa9191076a414a0b9c78b2946071c05382950da60f7c0e7817324e6095c433888d1cfa06140d2840f0bae1be4386885304ee0842129c26f04a6213212bd2730a7e528c0538295039e1534318872b04de515442981850df21ce433982568e5749cc29f94a3014e1cac33183e51a151cae939872707c6342a394c7231e651c9e29f8853109a52043918822879f09bc127884c82e71e2ca5183df011e071c05382950da60e9c14981cf1a420d0c0b9827704ea09bc52d8e9304023a541e782e482e70e9c1f883ed025604a4181801314b605cc43383cf911a1aec0c286f90e7219cc2a6863104af45dc0d24173874e0fb4181821107e204a40958173079e213429f805f03da095c0c388490a4a1c8c39c8185034a19cc72343cf80f20a4c9214173874e0a4c186800d100645d2047c3a705fa0dbc1e783ed02f605cc137820100ad005600a808e8e4b18343088ef51d7e2144148945a8e3f18dc388c12908491c1e29c86290cc51bd606e8637068a21c42f646eda66a0032372c5411bd91b860c981a51ca23e32369c6470172073c0f7878b0fb6124c3918849108e09d429f871b00be039c46e46b98e7609dc09488531f311a168bd818c881b103480643658a920d942fd80c7040626a4506832d0ec2174a101c5491f16262c33d875f0eba1c7410141d98e7609dc603803b1812094c0ec457f8e4615fa202ca9b03190d1e17685ed09d6492a0cdc7290cfe20140cd826d0de2212c20286b884ab1cec4288c091092095412783470686035c4378d530b6d1a0e3428e5a8c371a0c21d86b88c33182436942e18cfe1ca48a442198bea15ba0b6c61b0c3105060a0816d04320b8236ec0a705311b4e3c987910a790d960258a450f59011602289f2866f0e9c1a1836525c20fb474a83368c33186402f46cb86f646dc67e80af058e0b2c17f8af88d6f44dc84e46b5918a230c30c8ce486570cac19280c70d911ace2f5945d00511ac68aa85c08ba322ac3f787f10eb2174434cc0c7112d1a2e45889e30d1612b42e6469588b6108c36d468b93c6279484e82870e3919f60e781cb0f1a060a0a9d28f02a5122e24583ac8c8f073c3c781ca88ef17ec2ba43ad911247b4472426b8e4e19fc135402f90162224979802f23490c86105889684ff28f44f1886310c221743b783210ba503061f480c084bf19cc3f58c9a821b043407f87c5128d04ee11d8a60818306340608b3f11fe2d32060d0df0a0a437c5a680c11a9609fc0c683b3027631fc17386e91b86094c16d413b8b4e0632060cd4b0276191c59e83ad11b6238c4728521047a030408d800c827721841408a67186a063443d83b31116238c3ed813b1696469423b8b4882770ecc44588e30fb62184140885d168e298c51e8a9906021e343b48e3303c204ec25584ad152e097c59e4647860222d4531818d10f60ecc323818d10f60c0479191a5168652348fb46479f7e4052322c8071829190e1418ee68c7b0c0450445039102140a09cc72f0271045e08b8c928c73222c8cb409180b2024203fc26300fd03ce45880f2860b0ef418245f180b239e22ddc5bb0c8d004e2dd8012802b16ec00a45dd8b761772267c5bb099d13262dd84c881cb16ec07240298be200a22f5c5eb005117b62f6802881bf037c01440d581aa00a2260c4c10051184e30980288c2f185c014461b8c3600a22f0c5e100510346068802881af035c01440dd81ba00a225dc4bb0051186630c80288c6f18f401446298c7200a2308c6110051183e30780288c1b1834014460b8c1600a2262c4c5005112de25b8028898f131c01444bf897e00a220bc4170051154e2a98028836b007c0da461585061f2a2f9c8810d69140e386850284f722c413d45ef8cfe3a8209cc3090271045e08b90548bd3005c523422fa68a08ba23ec87f08f9179e44688768bcb1c6488745e38a92306a2efd34108d5029614580a4837315240dc431786120c5a2edc0011261175e2a68a0a864f220419344e789ce071a2e5c0a9255916fe2a68a54812308a404845b992fa4912028c5b100a116de39d911681e71524079409585f6) (ReplayFast.packedGroup 6 0x89407f866918c50206031819300d248d413a861f07be04340d2860b03e2073c3c5864504a63afc14a81850df20802034c063032607c43c5808f010202ec1d7853307b60f8429c8f75109a0f7c3ed851b126a01a205dc06303261e2c64980bb039e1e2c1ef80810252071c39481850ce6018c0c9808f0532043c00690df04de0a541f681dd05fa0632087c0bb039e1e2c1ef80810252071c39481850ce6018c0c981f1011e0a6403c8645052a07740c682fd11260d8c4e482da8177073c3c583df010204a40e38729030a19cc031819303e2449c0d283e701761974428884d0b361be407f86450a360a542eb85530bd502ee0e7878b07be020409481c70e520614339853901fd0206031819303e2023c89381cf0f16198c12380e90a720f7c0e3853321be0a54369808101fe19cc0c2888d0e462a3c7b985e92796215426f40818cc614e4299853f07e209bc034406383e2157c0318425021e1e2c03188c907be071c2af81f10252023c14c872901020ecc1d7853307c2302429c8739076d0206095855f0102063417e80e913120edc6df8e7c8103073c0c286731192071c2af802d06b62514040865d0b3604f410882ef15360c049a285470229020609581210a8214fc0d2805f026a09d472a821080c7043c2af81f1039e1e2c2fa80bb07d2183c4b886251162152413a80c904920484094865906163de49a283b507da0b9c18182fd0422063405086e10e72060c0b0806305020a0c14c823d1526020400981ed034e23a21dac1291ef2061433983e9268a1f6c14a839b074e0a641da83eb991e06321dac54911620a0c8a94249817625c413a860f0a920fa42fa810f03e2073c1f8894b074e14cc0c682990a72094c3328185268a02842cd867313aa3822064c8511d7e196412440bb8bea043c2af878b00560f7c0e380bb04a61c8c2bf8f330a660a5409483f107de09d417382fd079a063411c863122f62a6c4f9829913820a4c35b40bb838e0f7c015810f03e21e2c05d81a5039e061433985f50b3a0ed406486f90e7608441f587db10760afc5188ccf080a0ecc1d382950532175c016860d0c2226240c6440587da0bf434243eb982a426414a85d7079b1834308805e876b14fc29c86590a660fac1f8821104ea20f4386805f182a18442eb8294819306142ce8547039e19cc2fa8851108e09dc13787db04221c3415f811314620a046678df708321b044e480c90c8a0a5423e85d70c21032629993a5104502ee0c281c707be043c2af81f1039e1e2c2a087392166106c428803904de0ce411c83b50cae02ec299882307de0c047208d1305ce101414c40bb8fb61e2c85985410ce6071c3cd879d005617d40f784fd0c8a147c14a81b108fa106407386111bee23742aa863113e602ec66489c111ae427436680c8876b128c28f91c283bf00ec6bb805e82fb42cc01d93ad1811045605082ef0c85043e2af81f10f1605f429c810f0ca60edc33183df022a0f9c672894f079a4ccc28d84fa821f1e2c0f8855f02fa14e40ef864506960a540878253030a124c23e83b51e560f7a23ec5391d7e211c13b82750a3e084402f860d09ea18c40d881a50e1a1b9a1dac5470df21cec39c8211034a0afc5518a310c1a49cc9558299186e0632129c5390f16200c05988470e460f7a0efc1cf0cd211cc339865303be06120bec55f03e2073c3c580ff0cd211cc339818502fa077e08787231ee61aa4872417d8e46194c29f92e5038e1c4479940ff81fe151c12940ff83e2073c3c5819321be0a541da817d070a03a4955838107be03fc207861d03be38ac22181a50cc608440c2894902521c342c685d726de17b20bec193076a0a643c590df052a06340be861f246a0f7c0ee82251ee505f60c68193076a0a643c581f121be0a54893847d25ca0f7c0ee8723111a2a3c7b985e92796089442a817c88fb324c99043b5a4e6187404741dd892606140e783df038e043401681a51462116448c82bf12021be41088187060609dc01d81dc84a714cc0f883b51c82344c9688299031a0ce412943b58abe07c43c58295076a06341c280e925560f7c0e386d30ca608e423e46538cc60edc1f38dec88fb0a540e7860d09ea18c454780e510a6211c1378822876b0d2c14a855f069a073c3c58253053249cc1ba83df038e105436982110472023c05082ef0bea183427a917b0c6227f407289a325521b02129c34d03e2073c3c5828313aa27cc4cc825307be32dc80d83438e760842129c55f069a339429f86230cba04f480d821083e31e2c0f883df226a094a12bc0a10c85094e46489710c9a192c05982750a42092629983f083e3352c41281cf038e07c4391873b0e72061410881a504920c040538d130532063401685028493071c0f886f90e721c8c0c2873b0492084414a86d3034a0ebc01a807500f2073c339862d0f1616ec20782bf0dce11f451881930a4a182c129808f05b60a6417e802d031909260e781a5059e0a54124800d040218a2124c2010c6d07c60e381cf0f1607c40c282570a6609243ed87e910920a541378e7284931e2c12b81cf038e07c40c286730492003413788510a8203a43258653034a06340479309053208440168a31057d095e29c8521108d09260e781850c8218dc32a8295180e106c10881a50e1a080620785d683e319fc799888d15fa04a41e583410492))) (q (q (ReplayFast.packedGroup 6 0x22c43ab804703de258c4c58a41141a1da413d85fb088d03961cf88ab11ae039454081e3147a2992064c7570bea187c09b8185019205ec397872d06ca08420bdc757019211cc0dc82990c1e187c0c9854912e21f242fa804703de087c2a0817b034a03841088273109218c42ce87db0e2627cc2b7421f8eae032423981b9053225c43e482070c3e064c30785f510a2211c13a87db03a2233c0f7834b048d05ee30f85f50a820d92064c1b9053204dc0c2860f0c3e064c2a489710f9217d40f790010e460b840aa817b043e0894108818d01920a0c0e8824d073e0d3c31882af133a1b120dcc9710f9249e209bc6c3016607448a287e910fa19cc307861f032625c410385f503de091c14c40b3830a02cc6a581a503061fa43ab80470b9243bc0c9412d834a060c37f88ab0fd219cc08940b3830a02cc3ab8047025a34cc63d412d8016084473588c92946352c096818d069a0a648c981828167061400580390422150445587e910fa233c3ab80470ce607bc2fa860f0c3e25c479580b3040e09d43e4865510a2352c37c81830372195c09b8823045a093c115815518d6288c6378c51103640e43b3853712d904de0c187e910fa1d5c02381ef09fa147c24e841918ca3b441fb8a2318de450c09b41b9832615242a088ab0eae011c0f783f107363fc40068ff90b360e9c318829911ae47241438a8103720a3c13f4389898a17aa1b2c047039e06940c1819301c24fdc027431f89d6133a043c05f058e033c04341d78c1a0f3495582750f6a04cc1fa41d583aa075c3a3803a86170a2c944806e85e312fc3c3407f80fe2fa2135c0d703f239a406f41f9898e1a343c0411b84d612fc91580290bd6046c0fc41f583ea50d414885e119950ba6262829084a713142f88db504a5098e8d3868704c61e0426284c7097e0a4400682dba4e601ea135c687101a09aa13cc78112d612fc02f41f9801a07e428c427181a217b2135c4c50f01094e1e6841704931314120c6290bd508f606b8028842f0a7417884d4811b023410b93d4821f029c5b3408d842e0e641dc8d87246a09c404682291cc103fe1ca8bd0808f1e2c0238647038e043c07f42038b36175a087c78b008e19f432381c7039e072c3c98547021e080c19c82410479091e31880e48483073c0c2867303de0c04445927911861ba437d894112fa22c42fa881d031a239411682830c5a262c506909d12ae1732101c10f048225f41d642018c6212ac22a85271c5a26e449b410f808e080408784fd039e011c0e587910f2619f432381c703de1e2c180888b1a9649e4461863f0df62504472826b116207442fa818d07360ce4141834f040626a49f68325018e079430c410f808e19f432381c703961e2c087888d05d2090602382018cfa191c0e382950396352c100423d9a96121a022c5fb018e01142b7420191ee0742087c1a50b3a151c0e781850672371422c8705146e265c100829500da183c6a5810e8403073c93c86fb12822f9c0c6412d85ea0bbc0e88e6b031901e603b80790a72201c331884d108e04b439d805904f1011e3c58063008e230c1f482f883bb0bd401a870d08b2153433981dc83e3037c2f641dd857e28a451b8a390c5e0c6c491877103ca0c7c12041c591162394374880712f9069e0d28115881e01b2087c8c305f101d643490b5071101a633f8723021e01d403b919f04f2212c2a08068821f3de48cf8557001a14e4668884a81ff324c0c940bb801a3de47fb408f83a229bc4cc834b13a9011e031878b0bea011c29c808f0c3e183c4b881930a9203fc40180bb1ce221340c18473034a09cc108859d0bca0faa07fc08f0c1e187c0c98971039e0fa414a85f500c607440c29345092618c4339820703de03948a2829881cb1524455839f11ae2a044f180f30d1502ee03c88030cfe1c8c495884b0a0e09e2047c3e900c60be2040c6312a11011e031878b008e192c040861f246a0be42ec82ce81030fa40e7806303a2011c31680e5116202040c985470c9617d40f7878b052a0d2c07f89710176081c0c184730f2e023c8a28299073e0a1c3458a011502235c11c87db0fe21fbc423803d0e5a40b40d24081808e192c2fa806303a20204072c3010c1e039414a4081839e061433983390326151c316806303a207bc3c588b107d20a542dd84930caa211c37c8aa3034a1ce41ef81830f2e1e648a28299073e1a2c8e04047808e0a5444581c4808f020402380bb01ff071c03180ef91e20742072c8f1038d02ee34981930a8e17d403181d1104a073c0f788b707d2183c4b8837f052a0d2c4588207053218c41cf8c8f031a0d3c1418365011e03cc3af8a13135e0c92023c0810326151c2fa806303a2073c0f783df030611cc1f4860f0f2e1e6414a834b116218c48a28299073e1a2c54088d70eb61fc43f785d1142626bc02383290e3603ba047c8b1131628342e785cd018a1d648e4839b073e4e2c14c408180c61e2c305861f0c42187491a83df021a073c04081a5038e103c17c88251c8225f414c88e70eda20042db8185042219cc22c80350a060afc386802d146e063418d817b1f2a11fa040c7db00d2124c14a897d11cd01a64468a8f27963ae2031c063032601a430f81c70102437c369829481030204031819300d248d413a861f07be0434310860b039e1e2c207854d21be0a5431880e50192) (ReplayFast.packedGroup 6 0x86c0c18089268a13d4647818d05320a0c1cf81f1030a19ac3d883d10a8e2a0c61b92831402084415684c080d301a4047c101047101a60a68295090e04040c981d109ea0a640349345030a124c04786310191041e2a486730dfe10a46b3869f0bf603961838a22819315240e78673073e22ac02381ef01ca472446b85fb050e2a0451e817a811f073c24980c9008e323c0c68283030a19cc1cf88ab07a2151c4d48a3f23924fb43b3862d018a129c2544069829a13d414c81cf011e041c0a681d1069e0a0c08081930a920a541cf88ab090e03241a5863103d6060c3e09001151e2324112841900d21f6c09b88d70cf619e45418a8113ee269c4f18573064a03cc0f185b483d70a0c14a81d1073e22ac33681eb2216472424e8210820f05341f58486811f053414c814d090e0a540e780c9214a060c2398c8f031a04040c981070a8e023c10841eb8cda023a0b4ca87199e279415486a4829b04040a68b9f0b3e05a40a6848704362ee40f58c8f16a613740808b9f16fa31fc5318c8309ea2da47ad834f284d053626785ad090e05a4267821b191e21ec0a6914511ea2dc45b98b55167e12643358c9514c6151c61b414d890e05a4267821b191e3e5c1218f070df21cb463f8a63150e23d45b88b3f164e05345b5421b8f62086c28c4169820205a45cf859f020205a45cf848705c21f0428c8549228a2da46cc8bcb16fa21ec1c68f5b16a60d3c2018bc30ce625944cc9426880705a424382e1228a2da45be838d16a60d3c7ad84dd02022e7c3e085190a922a3c20c89fa85c305a40808b9f0b3e04040b48b9f090e2f2c5dc82e1178613d46cc8c8f096503de90f86fd1b921524336851b0d4615cc2b780f70cda0cbc147845b0805146e211857512161c742fd85c7213912ce5b486fd0cda2b2443d84dd1eb62d4c64a8a63150e320c4f288191b9232ec7c18f5f0a790b860b48bb902022e7c5be8487023212141708b3b0b3e31fc5318c8309ea2da45378c8f16a509b60b088b10a9219b463f8d3114c60a145438ccf19761a8c287857482d3040447a82d911ea21ec2438169228a1f0428c810116da15242598b7316ea19cc647908114c22d5459f8283093231fc3f38709164e2dac838827304da150420d89711046232429094df1c9d146630788c28a231bf43f488ad10f618c418e8c9505ce21aa18ec8ad14c6298451e89e519921f3c46b83a10639143e2a485fb277913f6a038b9717262e545bf86fd0bad05a62438c8f02d2392443d810109ea366447a8b6d16e22dcc59f8b5509320b6437e828320de31fa27ad145090d13ae04f82c082d3121c0b491451b3204041c688f516da2dd45b88b3f16aa126416c85490cda0a0c0cec0a1227905a68a28c8f1b3204040838f0711ea2c9c5b68b7516e22cfc5aa82d90506151c6984107833a1cbc30788c3020e150441a8843233e1bc43448168899f040447a8b6c880f18dc3dd42ad915a18c404088d7034a1f6c2a08747108d02263d887f90d0e02243c1421b991e1ec48a28681055a230c0448e67080e25c2044c089043627a2264c5a90b85101e11291130f0e101c26444c18c1e0222259c7c10e4619fc50d8a8e89472e5c3368b92820f183c46388c318f6041c38386630c6e341223fc0dd0c6e17b223ec38f031911063368bf6825b0dec1468971025a3c821edca87199e27941548c6c871f0bac0e842f78b6a181c7d3421f8c6e00320f8c8af1ca505060fe807a825b544c05790d6822f105c0f8410182020efc08093e3090d040608082f70c3e4154a0585b1022e163c2209301158e0e3c2a081070ccd04060809055025a44ec17b940b071e041c30f90a50c76230c374814107b504b608083e90202187c17b83050d590406243861f214a121c8a28d990a2211f4724821f039e0a540c2849319260bdc0c6914505320a0c096854503061bfc63d8b050201087e649821f08fa0bdc24384990a22143c724847f18f5087e288847d0a1e392417b8487228a366447a84dd17723d6c10f8c9318f641ac080447d85ee121c8a28d990a2211f40e8818d0306011c14c84731ac20a0c1088c930e5e26cc14a914505320e7c63d81010966166c1a586310a9a472468a849d8fb6113c82d447d99260bdc243851118f611f46088b7116ea1c54336847f85ee2cfc8a28b550506366430f905520d60eba23ec4870f160bdc8a2851111ea2d4c5dc8bcb16d219b46b081191675040630f810120a90f6e3e68def07b51156142890a880b07bc02381cf0fba09ea188c0c51a850826287820884d712fc014815384d603743ff414181c621c44368e671116150c2bc81410d7a3bcc188815287b7163421d86af015237aa085cb4b16822d242a68631255d040608581010b1a40dc01443b5916a394a1d7c553021604041d7858c85ef0e3417b9054871b323c24342f791160a2c7b48627071a3bdc27990c921ee198c31f82f6863b0c7462584ad095620ba15ec4550c5e3a8a0ddc2bd03750ebe0148f6b0bd90e5627684ce8483130412042f78c8216e2170cb7d05ee2cea127c86901c606544ff4247897601ba116c49326860612115c29514c20f5a10fc2950aa6151443d848705f2324c8a290550c3e1e2c6e08f5b218641ac20c8955171d076e1f48bca837354341798573195231fa0bdc8b10eae011c0f7876703b61da209bc1930a92)) (q (ReplayFast.packedGroup 6 0x4a10ecc8313ca0ac42a2902a8437009c113801283eb1a040fa84c50be107ae7918012837f103411e418180260e9c549412d85e62d0a013c5a70026352c01341078c6245cc46b40ff9a96004a044c2830c6221ec6678c83134e278c61b93cf0a1e3d94079867b0dde155438e84ab0eca1b3419640698026022469e402780262a44013814900d221ec72481071dde2ee45e180ff179604b45a981bf17a2004c5318a61150e275483c8b6903022cea096c069173e2f443c6801310f60e140d088b125ba036c17e809b02aa34d46bf8c6b16d2288c51587cf18a2259466d8c5d210e078c23b410780d2041c4798bb326ca2d34179812c8343004c307897e804f01a408381a11dde059c5e88bb90e1e2d4c009887b179641043368a6314c22a1c4ea907916d2009c59d41a1820e08740b3821b03d601a42a6810711e604b60098b99169a2f140d085f5025a10cc181848f1ae1089617d84d483d707ac083821d91e60daa0f5c1eb043723cc5d941eb820e01a4479860f17324d945a681a102ce2f120d0c0130cda04b4219828306062d8c2478515166a0dd4531816111922a1ca5841679522004a096c8ab0cda0672083c0130203068406d40898c4a004c548812d011101a60098d4b00d1020e171809480d300540098f230c3e34f46cc887b0792039408081491c9201a408385b1010623cc7948f5b17722f0c07f854d0f1a258c861817b185630d420c81e1088230142c38155030e2252083ce49029236644798f5b178603fc5828b8e80d3004c79181011c92052400a861f1a7a2f4455e8bb3178a2d8c5de80690a9a16c40418511016a339482a410181ca00540098f230c3e34f46cc887b07920404083873311e62cec7948f5b177250a45a9410781ca059c083828882cf1044072801500263c8c30f8d3d1b320f240838f291eb62ee41e98b8e820f23cc080c0e5002a004c791861f1a7a366443d8bb3178a2d8c5a6866d050615344b28a61020216c404192e9042e1452080c0130c3e34f45b1828310f63c8c6cc8bc5176619b44b28a6108224102072c0130c3e25fa034cbd1178a2e242eb8bbc802b004c30f8d3d1e46154c35a8d4b20aa08a480b8ce50d663f92009c1eb00d20c040808015032615240e581d101ca1a4c00980c109160c1437483bf076a1bec0c287db008e073c19c82830ce605ec4ea83d103c6079c0f28999147e14dc20286971f023f244b4824d02cd00560838101002905ee6518768820f01a4180810102f6064c072801301820dfc24586e9077e0a641da81850fb6011c0e78673020d05ee0bd81eb87d201a20bdc21d002601a4060849910f60394180810102f62db45b98b770a920dfc3de8703076a2d541a68c7f0506298c4f28e21199e320c8658b7502aa07aa0bdc069043a004c060849910f60394180837f0f7a0efc1a686fb02f6152447f8bbd178a0866339825682f704040bd41eb8f6e3fac4618419043105360ad82ae81cb01a400980c10602040407281ef0326060c2a4830507d21ba41df848b053236640e581490fb6011c0e78473030a0a0c19c83d1020e40fc8618a0d147e086a083c2830a9207bc19c83d112ca28fc4f9850f04f503960348013020212641f4848b0292039400a8c7e81cb01a400980c1077e0c1437d8283091639246cc887b119e04046058a62802b0b642cf814c802725040098183020e08740c2866b00d20c0400a8299116a04040c9854903a207bc6478ef724461ba40e581490f16073c3ed833921de06940f5821102a2098412182251356283c156896301ca0aa2156c66b13ea37f451185910e250aa614388b50856146c1ce82a881cb19ac45a804901ca2962154c2870846300c21588b50a3614f438e81e506a60ca2112cc2b149e30d476888311c4e106429282248487041c10e8069191e004c77b878b0306061408081930dd21f6c87781a503d6054419c81490bea15aca6a8dfd0a7613dc112c44f036108762458068843731742b58591088d041e14580690202323c4a09223091638fc08389712492544c8d9869101260e42083c0690916323c4a08013020207bc0c981832446073c77b878b030a0ce418282991b320c0437487db020e06940f58151029211cc71f888b0a92535427b853b0362086c2278d4083d701a44a09223191e38fc24586e91dee222c04793dd103a14d410d8971009a5222047c88b0c7e0b3c4be903c8027023c009414d91fe2e6209dc28b05fe0c8a009c94100250056145806902020ef4365401390f601a41808101191e3bdc3c592231c7e004c6cc86fb02f607ac44586e90516122c3ed946d1c92052409d88ff15422dd45b9810716d6005463f82e7029a28c4602818709860b3c0068535043625c431184308437197487b8662829b152443d8a87199e28f44f284410ece1da4143815503c60a3c0a68dc6802b2a8400a413b80d2323c91181eb0916052472486e90fb604040bd8e3f00261bec6cc8ef70f160c045bb8bc51bb62af400ac54910f6298c530813b199e1f3c00a41eb96e223fc5d9417b973223fc5b6414d8bf630ca00ac0490bf6001a009cef706020dec14688c712e2087479091b722ba0f040098014819317d4003402388b61b7c48581e50fda27746bd40218cda1e640af86a0803f008c00f8021238a2a62044c37b118901a60808487029a074414a819300d2) (q (ReplayFast.packedGroup 6 0x3e5c06d8f97044a00e43fc8687111a1cb42a0854b1dd225e47e08557109e211c2998463030e068c2be82591baa02a422580cd0252129408f82df0c9218dc1f18111013642dc553801f028a05445c980ff1655054677d939a828b002c5db8b3901ff1c5c0b081af090503964768b52804f002c013803b0aba036ea0e88ed08d9009e00582390e66089400f802b004e2e4c5958b9709462e743ca840a8057002c5eb8bb916762f2c0b093a0804f002c3998225004e23b45e4402780161ccc013802b00d323b45db402b801608e4336840b11da2ce2013c00b0a821cb411c878b017239c4a2a8851176e136459c800d04ea09b431b8129079a109200fcb53002b002c4768b50802700ac005c015001607c41a5400b81fe005443d8027032606340c1800b04220bbc1a5800b002a21ec1088161003e072c42b801314a6092c1a68e3520f1009e00a887b031a002c1088183003e123c6b18167008d007e00a8027003e0d2a013c3390029007e3b98012802b004c6a5801501ca00540d08027003e07c403482990026488c14a87770016123c23981cf008e060c0f780db02aa1a845118c5106f9009e0a2801f991e0056009800b003e187c7918d3d1b32009c108818d0306092c14c828302a2072ca148014804f007c00985c9004d007e0098a91003d04ce3e98e0e803f007c0a281830326063400582110396004c0e7847320f2288c0998295044e3bbc4ea8639053104ce0a281cb001608440e7907914463144455877718ba07842a3800b042241e45118a3513aa0a040c08298803f004c548801e816704cc1f8401f8016007c108818d0326060c23982ef228a0a640058211039e151c044c16105062754573401f8166002c009801f0112085c0f3819d16762ccc5959145044e22c42a4921103b5079e00f83e91771076e2cf81b8833b007c0058089042e079c0ce81da83cf004c86f8b9e833b1c5c0f5808981822d4a035c5ad0339007e456800b044a007c5978b3316462cac33685490b5a028489e91452421007e0058225228a007c5d88b9716962d8438b85ad02c20a0c7ce8c7e803f45140058225007222b400f8ab1168e2e4c5ae85490b5a028414181b903ce051c318808914023a9422784a1083215cc02289f313fa27044ea89a301e619e403541e7850602842d685491ae231fc2fd85f714c6320c703806b8aee0aca00fc00b044a2094035823908e21c5c456848314c629845438ccf1906008400f81e716862cf42a48dc90f9e001c100c5fb0a7a19b4318871b0639079e38b848314c62a1c0108c830cda058413686a30d422d643cb82831b52381c4e385c080d71c5c00582251ca2120c5318a67150e333c6418cf50042007c0358b43168215246e48429006a1404275857280d71c5c2418a63150e00845338ca1190619b400983c902c209b40f386a316fe36a4213806a83d716b413641e78e2e120c5318a870042299c6508c830cda004c1e488b704da05843518b7f0d4216846fd8427083a08c4132821308aa2642080c101039d06e692d8e491c9904de17e854b2571042e38685d6820306142498673026d01ce2a487e680d7181401a899320a5002e005834b04860ce2005c0131a960404009800b00d607ac1f481671786392414a8bb9171e1bf40598c8f052a168c08080731b32153414a8f5b16a62794531904080d701ac00981010606079c03981671b3207ac724800b206a501c059854d09fa06e45d78b5f170a042c12680128373079c0358167020207ac009800b016613f42a69407206a39240398d990606233c10091d10fd212340dc824d870a2bc2100c1e700d6059c08081eb0026002c05984fd206a3924039830315462d5c647810b89fa09dc085828304f507ae009830304ee1cbc00981eb19ca1f1c7fa88c283d72854009416d94760bb2059c16d002501ce009830306ea0e9c686406b8202004c13b81a9060601ac0c2830f20c201cc2e581b7002e0ec492683ec80d7004c080806b0d8602ca0f3c0130b9204020a8c5c90025040607f8145002604041268294820305140f5810100260c0c0c18151030a19ac0a481a9002a153469a829903ce03940c641e7839e22ac02381cb030a1f8c0f341eb83d604060a281930306072c0a881850fc6059c02381cf1156151c00983030cd605240d48d35053204040d0818d03cf0a0c61b8be702f628c422e81e703ca29341ff4101802618c409b8283020206320f8c013070a294a0a8c0130e6605140d2841102a2063400983031a6a0a641418227052a07c40c181cb081e059c02381cf08e61ddc14480150a9a430c100817b083a176a144c1830326038464c41b9969606e45c3427b8a9222b481a8e491ca227944b28a3114c6288c63f827b05122ebc5a3931717050a261798b41169231b46b78155030e075213dc2f3169502ce00980b3039d095e671800c843b04a41d883f282db1ad43e48c7b02da34ca10dc29107e106e621481b882a301cc009414580260514013c0131a96009c06088cf10f6095c10b821b04f6392431c8d990df60a0c0a88eef04722794531851482a3009c060827b0026086c31c86fb0506095c01c8d991c920544692888b0766238c290821710f624f482a861f069a339427b84f3043a298c28a859b2386103a13dc0130cbe009a130c5b10949095e0098027049b36ac6e142439ef6) (ReplayFast.packedGroup 6 0x1ae09680c105e600740998149025a03040a9801300162f0433583010a92029c5b3828300d504ce113812d801600741cc41118ff2098a034c01305620c6445f401d84720072013c3a7216627ac13b83031a9e13e410e83311ea500760348183004e06143358193031a00740d280e10dfe04440999345025a151c00982aa8267002c0e38301184215242fc80471acd04b60c29345001620940f781c7052a151c00986ff0cd6054481080a312ca430c4e88a310c02288c3d385a518da056c02541118dfe19ac0c9812d022203fc14a412d90c60a841518cd88223002c37f866b0326218c0e3816719ae421466c82110f16011c0aa88f10266074200ec00b00d2064c0c681c7003a0c046108047014e0a641ad80a102d103fe00582830db900760138069030a064c0c68183268a0a5400e80ff0a8e0b9c0c9818d025a002c009866b12ca26640e3870104220284088869b11e20ad40e8834d06b609dc1f683a7053104b60058013038e064c3358965133229c451189e5146206340508111025a0eec95b8002825b0b9c33582ef04221d1c85989eb04ee1e2c3ed86a11d22233207fc00b268a06140c981c710c60a0c14282a105460a7c07f8701025a1e9c0b4838f0016081c1e6821105320b9c1d390b313d609dc38f839709da05320b4c01306290536741833510d23d4c29085ea825b002c0c28701042219ac0e3812d0f1642cc1c7412d802604b453b88bf0c0615d42cb412d944e27dc35280610ae103fe0058013053e0a8c150828510c60a543358193038e07bc66c8423085611544ee80ff0aea1e9c3bc8a23145630ac6378c5119b629e42b89161000617d438f938505de04b425782110fea314c4f587ff039d03fe005886305420a8c0e386030ae227e46158c6b0f160be4859808b85de084200ec00b0026009c9a28069030606143358193031a071c045801d0f4e0d9c0b182af133e26644ce8c2b12ca29dc3528565117d0076005808b00d2009c0c28183032603fc3808295268a11c4335818d038e23c40058013032602840e381ef0a8e27944b280a3128a27cc01f8555003a256c88d408b801601a401381850306064c07f870104221be49a2866b031a071c431828305320be48598277074e0c0c1cb83ed07e601741a681210142022c01989530186180c4a2814d190646720b3c0a1032505360058013050a15d4141829910c6084423890b304ee0e9c181878b072e0fcc0b484d102422514050801d018503fe0c681830016004c9a281850cd6071c2a382f901fe259451180a30ef21e9c0a640a386d2180c05190ba829b004c33589651332288c3bc8167117605320b3c0130cd6259451187790aea22e446940ff8016004c33581c703de0a1407f842308aa059c02487a706ce058c3bc90cf145a29dc4d1941f117d059e009842b084617042da816706d2180c4fe89f7134629dc15b869d117d059e2e085b51bbd04b633581ef050a1b7c01e82330846058451790e281ff151c05090e31afe27e43c58c2b21661a8c0b0821080d3009c0348b43172622a45ca86fd02ce03e45cf8c21025a39440058b9d01722e4c63f840b14c623ec595802d01fd012e025853d13e2300c296841d08a611ea0b3c0691686009c454812d01f22e7c11c800b173a308405c8b93081623ec59581c916d903e600588ed173901a6005801310f6009c0348301018230842a48e4901f22edc2fc80b9033a262c53b88bf06b6059a0cec00b01820a0c0b3c0a716b903e6013806901f203041808549206a059c0bfc5f91ae1059e00583010a922e349ac8827178103e6013806901f2059c92d86fd039223ec5b9416780d203e40a9c3010bf215246b880c081f3002c0138bc10dfa002c034815318422f242a080271c920c042a480c110f6196c63f80f914c239bc4ea82cf1c822d9a0a9c00b018205fc0e48216828b035c6ea815280d305145dc800b00d1051600f8027028a40d443d940702ce06044768eef171e0a6c413418191da2f0a0b3c00b17ae2b3c5c69359178219ac0a88a01146235e4468934282a3004c1ed414588e2007c013800b047205145eb8bc31dde1bf433582f3014235c464a860314c622f48908c830de60ada0a2c8ed0016004c11c8ac5159e2f0417980a10dfa19ac64a806b23ce298c5338a69050a333c61a896128e24e1421187fd08aa30744ae892911ea00dc83d80c2826709dc181821d03aa1ffc0cc825681f3002c0098bb7158a136459c937b18fe09b42058d3114c61e5c3cc8285150e333c64183fd0d46181c2b680f91b99009e00780268223004c84440ff96b239fc5b640db86e6086a066c7f90d0e1cb42a08ceb1f822b44137805f079a04ac8948707043d009e005802705f101863018574804f002c446834b0472009c0e38183031a064c14a80a10a8e0224108806105de335c34387f9034a152c774872d0a8214cc227846312f2155c42381a30afa37540668129023e18b48198636811309dc181821d036d01860058473039e064c2a380a10306071c0f78239007208441778cd7034a1cb42a080ff109e211c13a826f0fae022427b80ad053214bc2278293074e003403080da81ff08e436187db1ef20ec409480ff0c6e109421c83cc81ff0284177854719ae058431891610bf227cc099899b18a20a1422f8c5281b7037438f81e90799009e0058239004e))))) (q (q (q (ReplayFast.packedGroup 6 0xcc01580c101d6044407e800b0182029c07a802d188d03f60158033018203ac610866b060221ec2a681f101f9044601580330182044409781c901d6059c531840f1929059e009812f0392308405c80eb0cd61bf4180887b150e1654016804318d6494480a80130016056c0b18c2101720c0415288bf15b217fc29e8c030412029c5ab412f984202e407580f500162a1c0168e1b014e2c92088c00b005600cc06080eb0cd604440e48b8d262e3084180887b042d0446005802b003a00cc06080eb26f603d40058b3918422f241e480eb0cd61bf45438c831c3632ec3c58797025e2e3498b800b17922b14180887b14c207c443182af04260d6449986b081d7002c272800b09e2044453180eb03922e1481a863281d7002c6108bbb17822cc44da8a2d13464b54075411180162f0401680eb814e2d7a015c00b0732002c17c80eb0056007413b8111030206dc5a981a90aa6182c0728b8f0b4632545318a67005a30d45b4934308fe05143ed8166835306dc5a98181022200ac07a85a7192a004c530893f14ce30d433586fd04ee06a443d854d0b4e430464682330606116410e8b8f0ffe27aa0dbc8ed01d506d6426830d0a7e07ec9398d068357168c036418181d600cc0c041678bda00a48e98629097e2a5209fc54113d6387c24d4111806603ac4768bc30dfa2f2c5a980b91c9200ac00e822b18de044407a801d0c162f0c37e8bcb16a602e4724887b150e4944635841902b604fc5c782510412097c3f685aa827f002c00e85b10a8227ac859849b0b1e147c87889bd08dd044600986fd0456314463781a910f6153429b8965050a169c64a823314c6113c22c8a87171e16c408840eb801600ac5eb839905f204fc005803317821bf443d801d01d6169c64a8a6714c230d449f8d0f1d4a050e0c385530c1600241248532827f002c0198bc1027e002c01982f907322f0437e802b01d608ba088c5412166126c3c5814281d7002c2278033178219ac37e801d28e616c42a090b309361e2c20c85a70d3e30e464a40e58b6227aca1687fe805700cc00e80eb005603944768bc301ea002c00988ed167605845e182f907322a1c64189e3005a386c6eb8a1716d21e2c45c88bb0f4a04441578dcd10c60a148c881b48223154c305811108fe052c0a8c7ff108e212429c81528223154c305847f224e01f431485610019039607280ea81e318b4893402b81d6039447685a7005503ae005803324b600745a8937b17ae0e64078800b178203d40058bc111e6054447a8b39158a157c5438c831c36285c271821310c6169c64a8a6714c230d449f811101d62344804415180161d5c59c80f500162b145438c831c36285c7b28d5f09c60d643d440f180162f5c47a937b00662d4400e80f100162f245eb93c116722f0492d80f500162b142af8a871906386c3cb8213022204fe61a8a6701f9044633582bf18ae1192078c00b1672002c5e48bc1158a21ec07880f594c603f2078c013050619ac5438c83279e386c90f8d5f0f2e0d642e0813f121503ae0058419158a157c23885b108ca00e41fb83f927ca169c752846f1dca154c30583888067002c0198bb711da23ec5dc822716e100ce00580f1005e0e647cb800b01e200bc1cc82f9003a04640a3803311da2d4c59d8b8f0222002c017839911da058456482f9079220942d1848314c6299c5438c831942462c075867121960d9c07a40eb8016004c2d1848314c6278c6418a8711da2da40b083990ff20be4343840b0d4637643c588b911761e9c0f38781055e0adc2a684a7050a174c07581b4822300b4531855a8067002c078802f003a2d449bd800b09b22ce41cc82f917ae046401940f5806a263c829403380162e341e485a30906298c5338a61150e320c650893f231605445b3803310c2432c159800b01ea168c42f8e2d0ce22b1483689b106da37ec12d85aa8067168c2418a61127e299c6508a63150e102c35180330f16083c08881c108f23a920a8c00b171a168c2418a61127e299c6508a6319060f244128f650066217c2d18e2d0b4206ac6fd40338906298c543840b0d46138c01940f181e2059c007815082cf002c07880c110f6003c277821b07ad04662d8816681e3002c00e839905f203c44768b5302322f2c59d8485005650c42cd8c2b02ce299c2ad8b8e81e3002c17c839916422f24044800b16a20be41cc801d16724dec26c80f10816166c4ba81678e5a15040b381b7246a08a4111884f1ef204a421b40f180162ce43c587970f3206dc5c6855b0067002c56283c9104a298c5338a69190632844b080330b5e03c210dc00b06022c8410bc54d03e3002c5e48a6113aa043a0f5c7f900d5079e3c58111017103c604e8dcd006a03c20edc72f0f1602e43fc91bc80f701ec00641b78e5a059c2a08fd9246900ce0058bcf150e1ea4302866d13261a8c8298419006606dc01a8b8c836f1cb42a08260835f18dc13841a18256036a0b3c72d0b6250b401c8f79057233ac0a9c26f001901ae2a0872d108d00760058013003a01ac0e38183031a064c0e5879f02a60d440c283010cd615242fc80ff014e0a641ad88bf14ee0ce44c5408b811606320a9c00b00d6071c00e839902a3089c16e414d802611cc07f896480d701ac00e8b99001623e45ce413380160ee2035c00b003a0ee4005801d00d62edc096c8f91765) (ReplayFast.packedGroup 6 0x614053821101661be437f81a50a8216c473782cf0cba424c2fa820704e6213c3ed8068816700ac02280b3016b1aac14c40b38056071c0c6802d1462060c0228c2108e60ae40c280a7042202741dd81cf01fe0c0400e80b3034a097c2a6845904ca0d4411f841d02b600f2059cc2105720c040e387470a8216c472b82cf0cba15342fa814d14e204b2053c0ff06020584380854d06a1027686f8045808a00ac0c1801d013a09b4044821102321c640d2409d808a1be401582950306061437f8701034a0844053826c80d304b40348a7714f202744ce8a41055e0c4c62940a7a1661e2c4f587db04ee00ac0c1866b031a071c00e8303004e087414c87ff050600b41ad81cf1502029c2fa860b09f217141cd821a814f00744f5830304ee08742d8833100973d4c5444027852616c4859827706060e9c01380b505c50116136802b052a0a84053804500960a642a68631031a007404483a70422046405987f91cc6038c55340b3881e06940c18161038e011c0e7847328620d445118a2d050a24fc491902d0379012e2a6802b038e06340168a0112ee060c00e8089042204640b080d90ce219bc0de404580560a5415080a7079206340c181c7030a011402381cf0926012c10881612862288c5168cc918de31444d193150a6e31cc31883a30435012e0158295008a124c0c181850cd60a84053801d04ee18c42a6804b05320e9c149830322ee0fb40d292730b621d1c05a8026809700ac2a686310926073c0238183030a19ac0c681ef050602ec18c817b0bea270c22340458056060c0c2866b052a0a8405381c711de063400e80450422153406c8299074e0a4c025807d020602ca025c211034a11642a6863102c219ac0e381ef081e00d48bb86f7049617cc3f98a23139e0a148c88dd71bb2012a03ec5b10a8201f4a169127025600e42dd851d1baa2b840dc40d985062a2c4d18258808b00ac0c282950542029c13b8631008a0d3c6ea812b06e6372a022c0a7005615343188757030619ac0c681c703de007414c8283005a0d6c18c825704b628c44e18a2314e226644d4938518e6058c0ad80e50bea48d4096823304561ed43d280c70e3a100485980450a7a08fc06c81a481cb00ac0e3818d053200b450080a7003a03940d340a7805606340c181c7003a029c0e781c10112084408c8161286206945168923134631cc14c888d074e0a4c01a8f6e838300ac05381cf008e0074305818d0306071c0c28493038208440b08e1b144628b46378c51134608b440d82d918e6069422781e1053201f48938205087a49cc1a941c1814e00ac00e860b01760a64066c01d0c16154c1d38335052611fc0cc8195001a125c12080de817709dc0158185039e06340c181c7003a00b4518822d1ade06940c385b10e8e0cc454440a7803a182c2a9802b031a060c0e380a704920a64016897714020d840c280cd034a02ec044821102c22a2c4cf8c2b0d42462c42f8671037b069420780351c5a06f40e08231007902ee06687f90d0e09240c181c70f16076c3c187810422078483a8a8b133232bc98880c50bda18dc05d43618056071c0c6829906b60a0c0c1836b14ae0d84108436b8056060c33581c7031a0a640168a31270a25dc14181ef003a157c3d28361042205845458475133e26646158257142e153c34b89c5183a10b40c48dae86c300ac0c1866b038e06340168a31003a03940d284590daa061c5444353874e388a1a8cfa504c1029e30580a6816748d413a837101650d3e015854d030619ac13b90b3034a45dc3ed83a7036906e62d891270a8201f4a168ee502561ffc01c8529281d004e00981b8820f004c083417b802605ea011c013004503de00980f68657004c28d404580260caa00dc0130089002e005801a80ab002c02a40038026000a033c01300cd0d1600987ce865b004c56c4329801651ca192c0130c550c8e00584e6863b004c83543198026263218ac0131a610c3e0058444860f004c8e443058016141217fc00b266d0be6005935885db002c56742e980264f3a171c00b072d0b86009849485bf002c27842d98026299215cc00b07bd0ade00988d28227004c08942b58016196a159c00b09d10ab600584e48557004c1e842a980164fba152c0131af50a8e00593c08543002c1cc429f80164022144c00b28e109ee00992b484e3002c26c426d80160be2135c0132139099600990c284c7002c87842618026258a12dc01313150966009886484af004c4b2424d80262792125c0131a29090e0058ac48467004c2e7422f80261dba115c0130b9908a600985d48447002c5e4421b8026235a0e3c00b038d085e0058b7a8427002c5a8420f80162e720f3c00b179d07260058bc0836f002c5eb41a980162e320cec013064906060058bb682cf004c3b4412f80261d9a096c013117d04460058b3881fb002c5b340338f4e0d82015c00b00562edc096800b00562edc01980f591f62dc2019c02b01ea30840198e49033a2ebc07e925b03922f9207ec013060221ec2a689e514c6144c63f40f5801600ac5db88ed177103ae859928b01c9029e2a98145014e0ba401440a7814e051493982930689029e30987b304d500ae0158033018203ac07a8111005603f400580c1005a029c2744111805600cc06080eb021e004c335830110f615344f280f4821f002c141810e81fb)) (q (ReplayFast.packedGroup 6 0xf3406a40d1810606340e3829905060d6c06885f50c1645340c940d181ae18dc0418295038e036c0318083031a035c02280f904da223400c86370e4619fc06980d102520ec42f7866103463d3426f843b0b0616cc63140f9838e0a641ad828300ca064c9ed80650c6e0a540e380db91e21c440e840d78106071c14a804500c61c8c06b80db0c221f4479980ee81b7018c7bc80450e4619fc2ab8019001a0114391867f0c52223408e85ea81af3de4391867f013322349614083808a018c041809904d9035606e86370e4619fc23f84a910d2104c73e924b0f5e07aa051c7231ef2028c00c80d50c1618441e687d101f209a400640198e46006206ac0a31ef2040c391867f0a7218a406a85ed1c56035c283805e81473de4391867f0a82045c06d80a2822f21a42a58134814715047bc87230cfe045c01c852b1cfa0274283805f01ae08f405185ec822f01947bc8117001a066c56687af0fa21f0c0df4117a4ae18a41208197022d04d6434844d082d040e7bc867f0e46155c00640f98e4619fc29c86290032035406dc5070799006620b81a30031035633f85ed0bd6035ca019482814718a42654099813204a431b83ab01ba047a04cc7231ef2026409580a281331c8c7bc809901471f4442388490a7e3bd204cc61106e61c1c376408384da020c0db8b5316d200b45318f5b008a018c0698bcb0b4e02645c7855b1f222cea04cc1b706b62b240328b9f1dde0284870914d01460ac432184e1133219e433d8caf0c29020e00a806304da01141e480d311da090c07e82230132083c17680db0352035405082830ab61c845318a691ae2320c17489611d4e3fb404140db8e4619fc2a0888d0a96091400681290c6e198c30883cd0fa23f6206acf91022103463058e2b0cfe16dc095870704ee154c39183af0bda17ac1f880d1081a400a04cc04500ca06a42a987230cfe223404485ef0222061c0d185a11e9a055421d8c6321ba035404c40d38e46159c3d781ad15863dca031c06304d901ee14986810f5e05141298de707aa00340f48d43079a105c23f406381a603e40c98185052a063409a804500f6073c031849301b619cc10885470206069422c859d057e1c345148a310c5a28f416c81e106a60dc493980cf079a14fc32e4103832608442a3807b039e19cc03181c70d2611c42a08739047200e40508151128a28045188173093e113c2cc862d0206206a0b9c43f086a49cca49835301ae3a3c06f4103874e0a4c11c87390db2061c0d982e50186219c0908e7d084a49cc081872482a3151c3398ccf147a4594871917b025e0a1427083fb085d03e609a80d3008a03e45a9826d036e2e7c5e1869300f62f2c06d867316761c2c777859f18fe298c5338a61199e459461a893f050a4c546468151171e158ca844151836e2e7c2388cd521c6180421785631f6903e600a826d01f223b40e440f9808a04d403d80d301f2054447681a901b233040a7415181a604d4022807b01b603e43498471047223b408882a301421c2c1918c7f14c6299c6678c83186a0a247f68c5709c210ba03dc6810f5e0514129829100f6350c3ff841708fe18340fa83cc81b7105439d80db24e618443e88724826b034c0228135178606dc5a98b6906922e7c14a81b7005a298c0a78b8f06b6039477782191795053e38485a918fd04d60698045029e071c0f7818d030a064c14c8283005a2804518815b02a206942a3859d08b238b40518135039e018c2498673120205ec12b823703c627cc34b82bb0aa904d60c981c7031a00b4500804502a206940c295090c5a25141ad8283019e45342fa8661024204a409a83430165058639d8277043a02ca0adc0ef038d05460e3835b030a03940e785470431053e069814f280e23b412182130392083c0d482ed01fa0ca43848c7f14c6299c5308ccf1906269c61b8cf5127e41747c186750cee542446a815106ae181c2da832282a33e0c14182431abe0bdc105819c829f034c136804511da090c10981c9041e0bb407e82b50506039415182230ce6275413089f3133229845208f8318fe1c2c08890b30f16059c09781e30552135c30340e58e7215043d780b30dca04a431b8275079a198a069c0d304d903660e481a90546094411140d3808a043407280d90532071c0c68295030a0694016845913a228c406982110e1a206c0e787af0d02084408681a50c16154c2078ffb0832163435f8ff314b6101c2f640d9808a03940868825029e090c0db8213039206a407e83290e12168c63f8a6314ce29846418cf5186a206c11180d902223d9401a86f71b523fec240863509b60b04296414f808a039408688ed17862d4c0a6cb8f16d21c242d1802d029d0396072860b0aa611fc006826f03420e9c14987d1029a14fc22183cf1b2e16320a6d27300be07b40c840e58c16154c29c8629225217ac3e884b702e5036e13b841524e609543e8812b0e0e036a06cc73b082a182c2a98681016606bc2db40d384ee1cec20a860b021a0c0c05d812b03bd02ee383853307e502ce3d78150814f223406e82a7002e0d1a04ec56714b63dc203dc1451a861e0c3c0827903f207ec262837300f501a639d86810f5e1244341861b088616dc0699492808b0114034800f067101a61a58045808a003c01581c7013a0eec0228c21057211cc0e7818d01fe0c040c181ef003a) (ReplayFast.packedGroup 6 0x56005830511f20bcc01582a10602006400a80458d560aca00ac2f3005a2a6c5318b99262e0052013cc5708d1007e23f82490019006628485af002b02345c4400b8016005424c847c802b002c00a808909aa0064177818c8033002c00a80890449005600580150182006486f8014803312641c7401580160b9c00a818d05de0bac10881d104ee00640b084150e7605f43e882e3025614cc52883f4803300540c6800b05d607441778211030a0a540e39345030619ac00f81a5081e1bfc00c81cf045a175c51880cd005a20ca00cc18300160b9c13b821d031a071c3ff8027005a0a641d380190f6606d2013c4590dfe00745008a3100da050c687401f803a063400582eb03a20bbc108827703de071c17380eb13d642cc2d88747004e073c419828306b6007c19885f50c1613e42a686310736073200fc00b05ce09dc10e804a802b005400f4019874e216200ac2f30017011400a800b10ea0064400867f0e46088475c892b0bce0ecc1e282d305ae02140cf85de80330ce4005c015008a018c00581c700320eec00a8c21008e073c06080ff03de0c0402281850ce6153412b825b14e2266451f8003025a0abc15885370bea17f42ff809b021a069422c806b0b36092c2de812f045e1fb4190406b80ea1622005c015008a002c031c67f0e4620044448297075901562ef844912f9002e00a801901823084180804500aa088c08781c90a9a19cc03181a9021a0ad43f3800b0221015600c801501823084180804500f608e402a806a80f7006400a80c11842011408683010d5623ec16f848916aa2dac339828300c501ae47d8b6d15362d52034c301044607242a6867303e1018e384831c808311640534019a1be00561a5826d0032018c022801500ca0ec40948089111a1c8c33f85ef0346137c7a68f7318c201042048adf10e620dc168821c8033011400a806300ca0ec404480390a8214ac00c809d068207da00cc541008a005404480390a5602a40318065076204a411c888d0032034c03580e700d206dc0418b5280d3150402280390a561c8c33f823910e6177404b8f4d023e1064316807b11da01a414c407b84721534121821301fa083c111811105120a0c7db89f304ae0d5c4e086790cf60a3c377406b808a005403180650a82022401c852b01520ec444687d100d61b9413a805f087e1bac2504069831a2a6c0c94065911a1c8c33f8f790132155c75c80cf001a119c28e92bf0cba199442381090fa1018e1368045002a1c8c04480650cfe22344df8c3d10e60e1c7a6401584da00540c28295031a071c0318019008a18c403481930bf201ec0d280a1064d01ee0e381930bf20a54318818d0e7208e4050917b00f627cc3d780b3138242cc094826b018a0eac39c87af1a86137c360843f086a0b6a034c019002a153414a8631030a018c0228825021a069422c840f00da280450289e3194233d461a80690d720eac108870d006a175c7fd80a7039e106427f82930d021ebc35f822906222472034c10d034a0a540c2840f00da281467a845900d2084438685d71ff6073c20c8293074e1a043d780a30d7e0f1c48e407b838e45844f98c510a9206140f781cf008e124c339816904ae04bc1b38369050a0a3a00ac26d00c600640228825002a2f0c5a9807b0d722cec38580d5171e11642d18c7f01af299c5308ca119ea30d449f8c91014d03562a681b7021a05fc5cf407b836e2f0c03d8b8f0e12168c63f8a6314ce29846678ca119ea30d449f8c91156a2f0c5c78459104a01a459d80a78b2600d40c582350dad01ee2a681b7021a2e7c2fc8d710e162cec20a827724e60e9c72a4015802a006403d80d480d31054034827701ae188409593d1014d035e20a87d100be05dc0ec40a784ee1cec20a800d01ae14e4760912881471ffc006829104de06843e881b480f7018c00c80450a821ce408688ed03920ad4318807b0f5e42cc20d81110fb61c2c63f8a6314c2333c778844f03621064144407b808a043415a820f0a920724121822300f6044438587e718fe16fc533845d08b6074a03dc415216609dc93987d10256372a031c0630532071c0c6802d1402061414a8019034e0a640e3818d06b60a0c022810d14ba064a031c26d003201140318bc3036e2d4c5b48f5b005a0d6c531807b262e2e3a03dc1b7021a29745cf4063802a028c00c804500c623b40e480a701b623b41078549039218c406e85f500f61ebc8598da50221037614180dd06ae0d6409481c9056a0b84107824321b601ec3ab87af014204f4088870b23ce31fc2fb8a6314c214f464189e3127e27647f686ef192212c206ec20f27b604a42a08739041e436c331807b0d021ebc870813d083200e424f86c117d645ba06dc10d01a9035e3e8873b0b6e1a0460440a381460a640228019031a035c0d281c7005a28040c281150529035e0e3835b0506061414a8739021a064c2fc815b0166073c0238493020219cc2e240a38032028c00f80d5178605340db40d591da03460e480a783521c242d1897b00d9028e1368045021a1ce400c80b3003e01ee11c807b036e020e5b48a9b173d01ee11c854d00c60a0c47682430392083c15182230c620284339827b0c86096c183845d06b20d5c50680f30d91018e47680fc80330114031867f0e46020c06880a300ee18dc06e829300f60f5405381e90032))) (q (q (ReplayFast.packedGroup 6 0x160028013005701f40994013800a00ac0e480fd010602340888013008206a401a85af03921c2c10b8c2104462094180832903ba1f6c3f687eb0086273c3b8404380160c042a681c90652222c14581a90b5e1c2c61082230ce621ec637893f0daa0a7c0c381890c5a16ac17283f712fa11ac29c8523063e0e5403c404182221c2c61082230ce6090c180887b0a821ce40868239008231fc140828714ce222c61a93150dbe1b5436781870fb60b941e192d2802700ac0e4808d02221c2c04180051842088c07e882510f6004c0d485af0ab6299c6508cf5186a097c19480a6802706040e481110e1630841118243060221ec2a0854d0b4e004c64a8281050e298c5338a6114d2222c5438ccf13c630d449f931500a21b7c1078d0f1d4616c40c3862d05ca0f149d8404180e6083a015c02b01060234020870b05bd010647d8b2680570014045802b000a3084041882506020b7c2078c7f14c224fc5338c3519ea21ec47d840f16ea2c9c5b5931508b232442c9402b800a3084041802b021a022c0028301188e0b7c11c8c7f14c6333c0368a61127e299c61a85950a9a21eca7385f90ae223ec5ba8b2722ca4c54648809f050e182420f88dd009100ae041802b01ea1bf416f402b81060b7c0028c21010602e40208005060208e463f8a6314c22a1c66785950086311c47d8b7116da0bfc024802a80a321ec98a80f680830f5c5318a870086299c61a8cf5194228f404680051842020c72480b9104a0c0443d8051081e122447d8b2716d614dc0204051801601d42ca8c21060221ec2a085b120b2014486482070bea04b424488fb16aa2c9c1af93150a9a154413f824c811b0014045c00b011e0712044c35f0259020e002807d9a26002a002c26d0542020c03e8005036e01ac068407d8542002c0028083005a083c0e480e900d601140d48989280e0bb403e408381060a82029c34d001617e402981568107002c04188ed01122e7c5e1800502e22cec385882510f601ac5c79405029e116406b408980d20012041c2a1001623b40028bc3005a2e7c01b80e9008a3bbc5c79405131201f60a7860d14c2246c1db407b815e17b202dd36f09510166005805b00b204ac1c1808680db1334554406b801603a417e81710e7200e4035805b0706041478984350a66118424f406b801605c401c873901d21f444c4841b0dca10fc137849f09221602034c00b05160bf40748efd0fa22624221861d129231242c684fb0a1a01bc25a86bf0a660b0c1f783ed0252054a01bc037008b002c17e805b0256184478987070a6500de00581710072039439c80e90fa22624372841b0c1a10fc13780ad09f6145c411402d801603a417e828b0aa63bf430587d11312110c62484fb048e1632002c26d001600dc0c081c90dfa19ac0db80fd048621ec17e802d041e0bb415a8c7f14c6299c5308a3d186a332449f8345270a0a8407480451216307436680050c62086c3fa864e800b002c0e4866b270a090c60e86cd000a278448582b505da01ac0eb806900c60a7a035c2a304461a5c0f282a480d319ac9c282430c9e1fd48a1823f04360444011862d2166088c8948dd4808b116c62b88d1202500b600580370302072437e866b036e03f443d82a10b4e31fc5318a6714c22a1c61a893f270a00b4068854d1d4a16c41a2845b0b560c5c8a18110805b002c14582fd1dfa072437e85530c1600b406c85b100a200c42c4805d26e500de4768bb917861bf43358b69008a3bbc5cf859f18fe298c01b912080930d74096403790f61bf42cf8c7f14c219ac1a28ac90846300c4ac892714c610a454394ab14d225842ca8ccf0792019c0248dd70f4e0d740928037025a15b406140678a7a180c003404580160a844768bb917861bf43358b69159223e443d85a718fe298c5338a61150e16546508cf5186a24fc034854d008a32441a280b917963b64635815511264d841a6861d025a17fc11d87ed00ce16ac5c780f11f6901a64768bb917861bf415085a718fe299c61a8a63150e19ac43d85530c1600b405c8bcb1db231ac20c85870b622e3c22c820904be343c11f81310b55018e31683b68063002c2d88030809716c418b404580160bf41458efd10f603a46ea85a71922011410e8126808b209413b8275167648d403e8041171d00b600585530c16092429982fd05163bf46ea8f130016154c30984bf0d660834164402b90f615242fc8345000d007600580e905fa08743c5812701710066005828b1ffa2b940379396802b0a74005c015001604ca00ac015003a00b400c833d0056022a016c00b002a072c0c681c7030a0064180865f0d56191c0e780ff053219cc1ad83390a9a275412d8a71147e04b42ff8404803b0064113801c80570ecc285401d867200643558019060200540c2801d0a9a002c0e5818d038e0a64016835b146200ac32381cf0ce6190c4ea8dc5013629c44cc81a5025a31cc2fc8155064a064a015c65f0031007600a81850032002c0e5818d003a060c0a480b5038e1e7c335830103de0a0c016835b146215341a8825b04ca09640b18a7708320cb44d1812d056217d4753809b0aaa163c2d881a505aa4d0a00ac019044e005200cc00b0541005600a800b0542079c0e48703042621ec18780690031005600582a111f20c141568015166a1c2c00c8a63005a011200cc2f307ad) (ReplayFast.packedGroup 6 0x6dc07e824305ce21ec10e90b313d61e2c3ed87ff044600c410785ad05da008c3188055147a0df2011c66b00b618d40258a311a3223340c381d502aa0d44635828714463144011404b950e30b4025405b8cd628a422e845b009601565188a81119a31c410d404b950e28f4126869f025e0a1c78540318096002a00bc00b01d216c400b92350c3a0e04789936102ae14cc0b7858522f201ba00bc00b224e00c400b8ee50a524aac9b981568023004400288ed1349014e0058045051609bc13a804d079a017c212871f07ce003425b84a9015e0b1a028c00b0c16154c2d880310b0e162421e9372809b18a410f4011801605c413b800505ce21ec00e821d002223b45e18ac916d22ee4335854d0dfa169c0268b9f0bf2359c5c789eb21661f6c3ff8bcb04c6014c29884d100a228c436786d1030e07540aa83510d420a1c51186df18a207940b34053813645840b489f306be08ea026c00b0b4e2f0c0b88bb90dfa15343358ac901d20a2c41282e7062e3bf481385b109a22e3c22c804d2686247c8bb8113146e10743178287063630744f780bf0a5a1202026c00b178611642d3817117721bf42a68277104a1f6c4268dd517961fac3f6804d13a2099a026c66b10f62a1c126820900570a1c2d54011801605c413b801d000a23b45e18bb90cd61bf42d380111dde2e7c0158b8f016e4212015c00b000a0b9c0b88277003a23b45e18bb9002201cc0228747216600ac306804d09f214c40c78533015e19340b6402b801623b413b800505ce08744f587ff17961f6c8598171003a2f0c5dc8011173e3bbc03985a70dfa19ac5b48ac910f602ec01584d109ee13b40288a31027e19442f5405190f6333c51e9121049a059c211828703c6300c033401180161bf4335800505ce09dc10e80e9051621ec305824f062e004481380bb0ca22e3c22c8051144631bc36787db109a13dc276805b0b19014600282e7049e1bf49288c6b083205542c681d526de06641f284a88057002c0229503005618a42994043808a00ac01dc4b70bd500ae005807b0a6100860058dd5097e45bc3598dc68023002c14590270c26093c13b843d0b1a008416181d5032a004403740218016093c14590270c2610f42c6830b002312ec35940078e723a22002c0070056001c0078004800f002c00280070542004407e826d036e008433f888d051603a417e8069272201643e88df9151e023c204809302ad008600581a90b46060438a8c7f14c224fc6648a67194221ec446828b05fa01740888021020e153431882bd068a40b401a82350b550086005805d02220bf4145888d0352168c0c0871518fe29a44b08a63199e0084305817900750086107807105f217d46fb400784da0a84002804900220a841368005036e03f40c0806105da0ad4107824310f61ccc009811104e2088c241831514c60a1c5438ccf004237240038201001617d4399888d00c21cb438f8f7919d601e4021403b94fe026c04a81210e0e4ff2017c17900750046005800500a200bc33f801104da0b74444872310023ae409d80550bcd0046002801109160a8201dc0e300750046002802f011a0144391867f011201f44768b3b171e2e7c75685a914c6333c2ca806d0bf215240088053025901b6391806d079a01c2008c78b1172004204bc00b05fa023c1d883ee811f002c44687230cfe4aac6a9884710064ff2046c00b0e4619fc13e408980160014017872300da38ac955808d00bd00be04482dd000a003c0174089805e089c00240838bfe0222017c02f054100ee005888d1bf100be136802f00a200ec4768bb9173e2e3c14d8715267a1322038c00b05160bf407483b70c6e18a44e9403b801600bc0288005007623b45dc8b8f17962cec2d793a102aa223417e889326c2371c0bc861d066615ec0dd403b80160014397827700e22144a708138805f0014017803b184209b201dc005007600be01782a0807700ec02880051842020ca038f97011d020e00580830f664aac6ea808d8156055a041c005184200ec0288083280e0234047c14718fe298c66788ed173e0a6c7ee4083800a020c00582fd05163bf43fc80e902f2515484c939703fe017c03784bd0f0901e61ec83ca80770c0401d82a080bb002c14592e88077002c31e830100a2001402e803b011e375406788ed025618443338b8f16760a6c03c408f80160144002805d280e00ec0a38c7f14c6333c3fc83010d0e1e043c184bf15f20a2c95582cb013623b414d92468077002c028800506121cbc13b8fdf011a1ed401d930f239a366c62c84c7014902363fc8aca80bb002c3fc8553010601743d98dd50f6a4aac05586170492163491b812b190a005c0ff86e328190176005868700ba1e0c0fc8af905164ffc05581f300dd020e00587f900e22b2a03cc52502b9014602882dd00fa014415040738016105c0b58d2280bb154c343805d0c26046a028c00b000a01440398569010901ce028826c80db002c33f901880a30014113805080cb1cb47bc8f3319d6098c137827500be003427b852e80c3002c08c80712165014600287330026046411c804911da2b245e58b3b1dde2e7c5dc84852742120c336815f02b2298c667912100c2001a024c00b0e66046417e867f00ca39f41c5404380160a2c17e9391111a0b149fe90431ce10106966800a8027002c4468687026d)) (q (ReplayFast.packedGroup 6 0x4e00480050016064c00685f9000e004c070823920610046004800500ce001c446800b032600342fc85490f160ae424587f91f2e004c14a81a501c2029c1a58847213218c42ce8df70db627cc22789c11bc62acc11584a71a16290a006c30104da0024002800b000e019c02280a700ba014c1088039043a018400d83650bea01c2005c3e904da002c003806700f600ba005c041000f00140c28007060230840e7804700160ce40068239016a00240008005032617e42a681d10ce60d54001816914ee29e4538809f13ee26e412d8a410476324414387ed083e00f40f184ad045d00360028007001a02541088c21039e20941808185021a069400581d10d560a6420781dd0fb61ba2006c0050012001c0068c21008e061418081930bf202c40058339030600443a385411cae0b3c0e24011800a0c040c981d1030a073c0238211016a002400087010bf215341aa812d14ee29e45388a27146608544e083451da2372498a832a801b00240028183000e0c042a68339001607440c28c21039e011c41286ab00ea0a641aa8011025a29dc53c8a7114f616545138a3314820d1429b800d04221c0410a85031da24c540d284190d2e16c42c584210136031c09180fa802300140048007184201d40c18301008e073c0c288250bea17fc2fe800d04221c0400881a50a062a1c6d080b31da1004600585410b6201e4864400d8116001a005c07d000f09b40028017032600440068295030a024c1088007039e006400f4007803a008c00b8055001a1a043d7800b0ffe02340948fbd1d62001c06786648017015c3d78681004601543c0896b00fe0c3420d829107c20f7429c84b9001500760028009052a03bc0028017032600440068295030a024c108801d039e01ac00fc1a50b3a042a00ec009000a004414a8631001a005c0c985f90a924d140c286810f5e00640d2859d0102116450086db13c6106411580a1015a129c915401980d6003200bc26d00d20032008c26d000a0a540c28017039e124c3398011000a064c2a3800d012608440c28045006e029c04e81a50c1a1c340319176802f0084008c02d001b09b400680170022008c02f40178046021a006c005001a0a6400880170422002400282950c6206140c18701032615242fc866b268a08e434a80191452117400e802b04c230d481c85aa803b0e848a18e0d0435006600280090002061414a8631268a060c2fc86950a9219ac3f987f500560aac12b82b7141a288c215826b1bae1a6200bc005000200240068011032615242fc8299030a060c3358295268a007c13b86311242069400e821d13d608e43ed87ff0d2a073c0808713050e27cc538890b007e04b4041835d0b810046002800d052a15343188011000a06140c182110e0200e4335806500ce029c0368017034a052c8bb87db004a124a008c005001a0a540c28183000a09dc00f8065014e029410e803100da069403086ff0406073a006c019001a0044011805500ce348419b80af00dd00360008005053200640c98185030619ac14a934500ce00840e780470926003410887010472151c02d8635009628c40138d6e801b00140c9818321de06940148dab00ce09dc10e8073009a010c0064029a166019c03b83cc8043019c053804501561c7c029806080330064051808e8033001414a800500120a640c1818500ce00ec028840f0422069469480350032073c0238493045a247c5188a37147a0c6c16c8c5303ca13fc1d291148033019c01d80450c16154c00c824910ce14cc04485530c260082004c1c7000b0244004826d054201a40028023067e0262008c011005201540a280cb0021028e01185530c1602dc05180a901be090414840b780aa0e4c02685ec80bf34841a98067015e2be402f40b3883a0cba004c0050d5609b40028009011d0236011808d07560502047c02306a62be404740918d56001202bc3a903f6015a004c0050d5600241364087874e02a2004c005003e024401183a70012070c1f6400b810e002a056cc49001502ae0eb800a80ff01fc00540a986c6002a053c0e90015029618b800a8147242400540a19d2e002a04ec9890015015e02b800a8133055c00540958d8e002a049c1710015024605e800a811f224c005408d84ba002a044cf13001501ee2ac800a80f3416400540778122002a037c891001501b677e800a80cf0bf400540658516002a02fc2cd00150156146800a80530ddc005402386de002a00fc309001500461e6800b051a004200ac78b03d602e2008c1450022105c014801f097e2412008c00b028a07f419d868f06f21ecc1784005802a04cc0088005002a022c0ba40158016344c008c2a10022001400a804102e9006e005888d0026019403b93fc802b0044002805d134a23b417d8110802309b40058015000a0b9c0088243039203f40db82fb022205c40c086fd0cd601540d485af00be083c17c82ed0652008c0d586311402248413d801b150e17dc14381648047002c176820f04ee087407481a90b5e07240b881810cd61bf4121887b008a018411182a301b2008c957811314621e643168287199e03241db40618ffe25ca02fc00b04ee0874074828b204e00ec2eb82230ffe1ecc426403b80160a2c813861d062e093c13b821d017619446d5803b0019015600580110392001417d811102e2060433586fd04ee) (q (ReplayFast.packedGroup 3 0x1ca4094809680030024002800b032600342fc8007002207440008013034a03842ce903113ee29dc001835504da115c14c40138022001c020808504d90006004800500220744005800705723e5c1088015034a038400280090002060c38c800b0f4a064c00685f9104a08e417a80352062178c4fc803319ea468a008c005002e0024002800b0022064c00685f9003206940098a77025a283407085490306001c467834b00ba18c42ce82110db608cc11590310e32114407689f9185633d4353832f09a63dda00cc009000e006c3998038802f01f414a4013800a27dc00981cf144e00440c1800b0326001c027805d0421) (ReplayFast.packedGroup 1 0x1026601f41508001800e003c1368009000e000400580650092019c05380590fa2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462924 : (runProg 6 (evenMask 217) (s2462924,get4 s2462924 0) p2462924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h11 h12 h43 h58 h64 h91 h112 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2462924 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2837,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1053 u69 69),Z3718,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1653 1),Z2346⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 (R u43 Z3013 43) 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1216,Z3882,Z1216,Z1216⟩,Z1824,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z667 70),(R u64 (R Z3288 u48 48) 64),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1405 91),Z3994,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u7 Z1965 7),Z2651⟩,⟨⟨Z895,Z3517,Z895,Z895⟩,⟨Z1518,Z4104,Z1518,Z1518⟩,Z2156,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2857,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1097 70),Z3774,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1699,(R u112 Z2368 112)⟩,⟨⟨(R u12 Z437 12),(R (R Z3104 u122 122) u128 128),(R u12 Z437 12),(R u12 Z437 12)⟩,⟨Z1271,Z3913,Z1271,Z1271⟩,Z1849,(R Z2563 u58 58)⟩,⟨⟨Z739,Z3337,Z739,Z739⟩,⟨Z1445,Z4014,Z1445,Z1445⟩,(R u71 Z2004 71),Z2667⟩,⟨⟨Z937,Z3569,Z937,Z937⟩,⟨Z1549,Z4133,Z1549,Z1549⟩,(R u43 (R u12 Z2227 12) 43),Z2765⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2898,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1132,Z3806,Z1132,Z1132⟩,Z1733,(R u112 Z2418 112)⟩,⟨⟨(R u12 (R u11 Z537 11) 12),Z3204,(R u12 (R u11 Z537 11) 12),(R u12 (R u11 Z537 11) 12)⟩,⟨Z1307,Z3933,Z1307,Z1307⟩,Z1889,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z821 65),Z3388,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1471,Z4051,Z1471,Z1471⟩,(R u112 Z2054 112),Z2689⟩,⟨⟨Z977,Z3620,Z977,Z977⟩,⟨Z1576,Z4156,Z1576,Z1576⟩,Z2283,Z2790⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2927 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1181,Z3858,Z1181,Z1181⟩,Z1773,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R Z627 u69 69),(R (R Z3258 u125 125) u128 128),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 (R Z1372 u75 75) 91),Z3970,(R u91 (R Z1372 u75 75) 91),(R u91 (R Z1372 u75 75) 91)⟩,(R u6 Z1923 6),Z2627⟩,⟨⟨Z860,Z3473,Z860,Z860⟩,⟨Z1492,Z4085,Z1492,Z1492⟩,Z2119,Z2710⟩,⟨⟨Z1004,Z3670,Z1004,Z1004⟩,Z1621,Z2311,Z2809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2841,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u6 Z1060 6),Z3733,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1675 65),(R Z2355 u48 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z3036 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1237 u9 9) u27 27),Z3896,(R (R Z1237 u9 9) u27 27),(R (R Z1237 u9 9) u27 27)⟩,Z1828,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z674 70),Z3320,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1412,Z4002,Z1412,Z1412⟩,(R u7 Z1977 7),Z2655⟩,⟨⟨Z902,Z3524,Z902,Z902⟩,⟨Z1523,Z4109,Z1523,Z1523⟩,(R Z2166 u122 122),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2862,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1103 70),Z3780,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1707,Z2374⟩,⟨⟨Z457,(R u57 Z3112 57),Z457,Z457⟩,⟨Z1277,Z3917,Z1277,Z1277⟩,Z1860,Z2568⟩,⟨⟨(R u112 Z775 112),Z3352,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1452,Z4036,Z1452,Z1452⟩,Z2023,Z2677⟩,⟨⟨Z951,Z3593,Z951,Z951⟩,⟨Z1562,Z4137,Z1562,Z1562⟩,Z2237,Z2776⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2907 u128 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u71 Z1146 71),Z3824,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1743,(R u112 Z2462 112)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),(R (R Z3208 u125 125) u128 128),(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨(R Z1319 u122 122),Z3937,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1900 u69 69),Z2601⟩,⟨⟨(R u65 Z830 65),Z3436,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1479 u125 125),Z4057,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u57 Z2070 57),Z2693⟩,⟨⟨Z984,Z3641,Z984,Z984⟩,⟨Z1587,Z4160,Z1587,Z1587⟩,Z2292,Z2794⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u121 Z2937 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1193,Z3863,Z1193,Z1193⟩,(R Z1794 u107 107),Z2488⟩,⟨⟨(R u6 Z635 6),(R Z3262 u128 128),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1386,Z3978,Z1386,Z1386⟩,(R u70 Z1938 70),Z2633⟩,⟨⟨Z872,Z3489,Z872,Z872⟩,⟨Z1500,Z4089,Z1500,Z1500⟩,Z2126,Z2722⟩,⟨⟨(R Z1025 u5 5),Z3683,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1630,Z2320,Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2846,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1076 6),Z3739,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1682 65),(R u112 Z2359 112)⟩,⟨⟨(R u65 Z402 65),(R Z3076 u58 58),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u121 Z1252 121),Z3901,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1836,Z2537⟩,⟨⟨Z682,Z3324,Z682,Z682⟩,⟨(R Z1427 u76 76),Z4006,(R Z1427 u76 76),(R Z1427 u76 76)⟩,(R u71 Z1991 71),Z2659⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3547,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,⟨Z1529,Z4114,Z1529,Z1529⟩,(R u43 Z2175 43),Z2756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1116 7),Z3786,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1720,(R u43 Z2394 43)⟩,⟨⟨(R Z471 u76 76),(R u57 Z3122 57),(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R Z1292 u58 58),Z3925,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1875 u5 5),Z2579⟩,⟨⟨(R u1 Z795 1),Z3375,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1456,Z4042,Z1456,Z1456⟩,(R u112 Z2039 112),Z2681⟩,⟨⟨Z959,Z3598,Z959,Z959⟩,⟨(R u91 Z1566 91),Z4148,(R u91 Z1566 91),(R u91 Z1566 91)⟩,(R u112 Z2260 112),Z2781⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z2911 u128 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1153 71),Z3830,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u43 Z1748 43),(R u112 Z2468 112)⟩,⟨⟨Z610,(R u64 Z3219 64),Z610,Z610⟩,⟨(R u91 Z1350 91),Z3948,(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z1905,Z2616⟩,⟨⟨(R u65 Z837 65),Z3443,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1483,Z4061,Z1483,Z1483⟩,(R u57 Z2081 57),Z2697⟩,⟨⟨Z992,Z3653,Z992,Z992⟩,⟨(R u64 Z1603 64),Z4164,(R u64 Z1603 64),(R u64 Z1603 64)⟩,Z2300,Z2801⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u121 Z2944 121),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1200,Z3873,Z1200,Z1200⟩,Z1799,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z647 6),(R u64 Z3268 64),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1390,Z3984,Z1390,Z1390⟩,(R u70 Z1946 70),Z2643⟩,⟨⟨Z878,Z3501,Z878,Z878⟩,⟨Z1509,Z4095,Z1509,Z1509⟩,(R Z2140 u58 58),Z2726⟩,⟨⟨Z1035,Z3696,Z1035,Z1035⟩,(R Z1637 u128 128),(R Z2327 u125 125),Z2821⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2853,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1089 70),Z3749,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,Z2363⟩,⟨⟨(R Z417 u75 75),(R (R Z3099 u122 122) u128 128),(R Z417 u75 75),(R Z417 u75 75)⟩,⟨(R u121 Z1260 121),Z3907,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1842,Z2553⟩,⟨⟨(R u71 Z726 71),Z3328,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1434,Z4010,Z1434,Z1434⟩,(R u71 Z1999 71),Z2663⟩,⟨⟨(R u91 Z929 91),Z3563,(R u91 Z929 91),(R u91 Z929 91)⟩,⟨Z1533,Z4119,Z1533,Z1533⟩,(R u43 Z2191 43),Z2760⟩⟩,⟨⟨⟨(R Z188 u76 76),Z2891,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u7 Z1124 7),Z3792,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1725,(R u112 Z2410 112)⟩,⟨⟨(R u12 (R u11 Z532 11) 12),(R u64 Z3172 64),(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,⟨Z1296,Z3929,Z1296,Z1296⟩,Z1881,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z806 1),Z3382,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1462,Z4046,Z1462,Z1462⟩,(R u112 Z2045 112),Z2685⟩,⟨⟨Z973,Z3610,Z973,Z973⟩,⟨(R u91 Z1571 91),Z4152,(R u91 Z1571 91),(R u91 Z1571 91)⟩,(R (R Z2273 u76 76) u107 107),Z2785⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2923 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1163,Z3839,Z1163,Z1163⟩,(R u43 Z1754 43),(R u112 Z2476 112)⟩,⟨⟨Z618,Z3254,Z618,Z618⟩,⟨(R u91 Z1366 91),Z3958,(R u91 Z1366 91),(R u91 Z1366 91)⟩,(R u6 Z1915 6),Z2620⟩,⟨⟨Z849,Z3469,Z849,Z849⟩,⟨Z1487,Z4079,Z1487,Z1487⟩,(R u121 Z2107 121),Z2703⟩,⟨⟨Z1000,Z3661,Z1000,Z1000⟩,Z1615,Z2304,Z2805⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z3001 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1210,Z3877,Z1210,Z1210⟩,Z1803,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z653 6),(R u64 Z3275 64),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u12 Z1394 12),Z3990,(R u12 Z1394 12),(R u12 Z1394 12)⟩,(R u70 Z1951 70),Z2647⟩,⟨⟨Z886,Z3510,Z886,Z886⟩,⟨Z1513,Z4099,Z1513,Z1513⟩,Z2145,Z2736⟩,⟨⟨Z1043,Z3712,Z1043,Z1043⟩,(R u1 Z1644 1),Z2335,Z2833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2838,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1054 u69 69),Z3719,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1661,Z2348⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z3026 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u57 Z1223 57),Z3883,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1825,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z668 70),Z3317,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u91 Z1406 91),Z3997,(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u7 Z1967 7),Z2652⟩,⟨⟨Z896,Z3519,Z896,Z896⟩,⟨Z1519,Z4106,Z1519,Z1519⟩,Z2158,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2858,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1099 70),Z3775,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1701,(R u112 Z2369 112)⟩,⟨⟨Z440,(R u57 Z3106 57),Z440,Z440⟩,⟨Z1272,Z3914,Z1272,Z1272⟩,Z1850,(R Z2565 u58 58)⟩,⟨⟨(R u12 Z751 12),Z3339,(R u12 Z751 12),(R u12 Z751 12)⟩,⟨Z1448,Z4032,Z1448,Z1448⟩,Z2005,Z2674⟩,⟨⟨(R u91 Z939 91),Z3570,(R u91 Z939 91),(R u91 Z939 91)⟩,⟨(R (R Z1555 u15 15) u27 27),Z4134,(R (R Z1555 u15 15) u27 27),(R (R Z1555 u15 15) u27 27)⟩,(R u43 Z2231 43),Z2766⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2901,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u71 Z1139 71),Z3813,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1736,Z2422⟩,⟨⟨(R u12 Z553 12),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1312,Z3934,Z1312,Z1312⟩,Z1890,Z2594⟩,⟨⟨(R u65 Z824 65),Z3390,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1476 u125 125),Z4052,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2060,Z2690⟩,⟨⟨Z978,Z3629,Z978,Z978⟩,⟨(R u91 Z1578 91),Z4157,(R u91 Z1578 91),(R u91 Z1578 91)⟩,Z2285,Z2791⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2928 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1184,Z3859,Z1184,Z1184⟩,Z1775,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R Z628 u69 69),(R (R Z3259 u125 125) u128 128),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 (R Z1373 u75 75) 91),Z3972,(R u91 (R Z1373 u75 75) 91),(R u91 (R Z1373 u75 75) 91)⟩,(R u6 Z1924 6),Z2628⟩,⟨⟨Z863,Z3477,Z863,Z863⟩,⟨Z1493,Z4086,Z1493,Z1493⟩,Z2121,Z2713⟩,⟨⟨Z1013,Z3671,Z1013,Z1013⟩,Z1624,Z2313,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2843,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u6 Z1063 6),Z3735,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1676 65),(R u112 Z2356 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 (R u91 Z3038 91) 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z3898,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1829,(R u121 Z2529 121)⟩,⟨⟨(R u70 Z676 70),Z3321,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1414,Z4003,Z1414,Z1414⟩,(R u7 Z1978 7),Z2656⟩,⟨⟨Z905,Z3531,Z905,Z905⟩,⟨Z1525,Z4110,Z1525,Z1525⟩,(R Z2167 u122 122),Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u64 Z2868 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1105,Z3782,Z1105,Z1105⟩,Z1710,Z2380⟩,⟨⟨Z466,(R u57 Z3116 57),Z466,Z466⟩,⟨Z1283,Z3918,Z1283,Z1283⟩,Z1866,Z2570⟩,⟨⟨(R u112 Z781 112),Z3353,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1453,Z4037,Z1453,Z1453⟩,(R Z2033 u48 48),Z2678⟩,⟨⟨Z954,Z3594,Z954,Z954⟩,⟨Z1563,Z4138,Z1563,Z1563⟩,(R u12 Z2238 12),Z2777⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2908,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1148 71),Z3827,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1744,(R u112 Z2463 112)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),(R (R Z3209 u122 122) u125 125),(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨(R Z1320 u122 122),Z3938,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1901 u69 69),Z2603⟩,⟨⟨(R u65 Z832 65),Z3437,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1480 u125 125),Z4058,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u57 Z2072 57),Z2694⟩,⟨⟨Z986,Z3642,Z986,Z986⟩,⟨Z1595,Z4161,Z1595,Z1595⟩,Z2294,Z2796⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u121 Z2938 121),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1194,Z3864,Z1194,Z1194⟩,(R Z1796 u107 107),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z638 6),(R Z3263 u125 125),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u12 Z1387 12),Z3981,(R u12 Z1387 12),(R u12 Z1387 12)⟩,(R u70 Z1940 70),Z2639⟩,⟨⟨Z873,Z3491,Z873,Z873⟩,⟨Z1502,Z4090,Z1502,Z1502⟩,Z2128,Z2723⟩,⟨⟨(R Z1027 u5 5),Z3688,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,(R Z2323 u125 125),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2847,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1077 6),Z3741,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1684 65),Z2360⟩,⟨⟨(R u65 Z403 65),Z3086,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z3902,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1837,Z2541⟩,⟨⟨(R u71 Z714 71),Z3325,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1428,Z4007,Z1428,Z1428⟩,(R u71 Z1993 71),Z2660⟩,⟨⟨Z925,Z3550,Z925,Z925⟩,⟨Z1530,Z4116,Z1530,Z1530⟩,(R u43 Z2181 43),Z2757⟩⟩,⟨⟨⟨Z141,Z2886,Z141,Z141⟩,⟨(R u7 Z1118 7),Z3787,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1721,Z2396⟩,⟨⟨(R Z473 u76 76),(R u57 Z3123 57),(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R Z1293 u58 58),Z3926,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1876 u5 5),Z2580⟩,⟨⟨(R u1 Z798 1),Z3376,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1457,Z4043,Z1457,Z1457⟩,Z2040,Z2682⟩,⟨⟨Z961,Z3599,Z961,Z961⟩,⟨(R u91 Z1567 91),Z4149,(R u91 Z1567 91),(R u91 Z1567 91)⟩,(R u112 Z2261 112),Z2782⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2919 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1155 71),Z3833,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1749,(R u112 Z2470 112)⟩,⟨⟨Z612,(R u64 Z3220 64),Z612,Z612⟩,⟨(R u91 Z1353 91),Z3952,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u6 Z1909 6),Z2617⟩,⟨⟨Z840,Z3445,Z840,Z840⟩,⟨Z1484,Z4062,Z1484,Z1484⟩,(R u121 Z2096 121),Z2698⟩,⟨⟨Z994,Z3656,Z994,Z994⟩,⟨(R u64 Z1607 64),Z4165,(R u64 Z1607 64),(R u64 Z1607 64)⟩,Z2301,Z2802⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1202,Z3874,Z1202,Z1202⟩,Z1800,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z648 6),(R u64 Z3269 64),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u12 Z1391 12),Z3987,(R u12 Z1391 12),(R u12 Z1391 12)⟩,(R u70 Z1947 70),Z2644⟩,⟨⟨Z880,Z3505,Z880,Z880⟩,⟨Z1510,Z4096,Z1510,Z1510⟩,(R Z2141 u58 58),Z2727⟩,⟨⟨Z1037,Z3707,Z1037,Z1037⟩,(R Z1638 u128 128),(R Z2328 u125 125),Z2823⟩⟩⟩,⟨⟨⟨⟨Z35,Z2854,Z35,Z35⟩,⟨(R u70 Z1091 70),Z3756,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1695,Z2365⟩,⟨⟨Z421,(R (R Z3100 u122 122) u128 128),Z421,Z421⟩,⟨(R u121 Z1261 121),Z3908,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1846,Z2557⟩,⟨⟨(R u71 Z727 71),Z3331,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1436,Z4011,Z1436,Z1436⟩,(R u71 Z2000 71),Z2664⟩,⟨⟨Z931,Z3564,Z931,Z931⟩,⟨Z1534,Z4120,Z1534,Z1534⟩,Z2223,Z2761⟩⟩,⟨⟨⟨(R Z189 u76 76),Z2892,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1126 7),Z3801,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1727,(R u112 Z2411 112)⟩,⟨⟨(R u12 (R u11 Z533 11) 12),(R u64 Z3173 64),(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,⟨Z1297,Z3930,Z1297,Z1297⟩,Z1883,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z809 1),Z3384,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1465,Z4047,Z1465,Z1465⟩,(R u112 Z2048 112),Z2686⟩,⟨⟨Z974,Z3613,Z974,Z974⟩,⟨(R u91 Z1572 91),Z4153,(R u91 Z1572 91),(R u91 Z1572 91)⟩,Z2276,Z2786⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2924 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1164,Z3840,Z1164,Z1164⟩,(R u43 Z1760 43),(R u112 Z2479 112)⟩,⟨⟨Z619,Z3255,Z619,Z619⟩,⟨(R u91 (R Z1369 u75 75) 91),Z3962,(R u91 (R Z1369 u75 75) 91),(R u91 (R Z1369 u75 75) 91)⟩,(R u6 Z1918 6),Z2621⟩,⟨⟨Z854,Z3470,Z854,Z854⟩,⟨Z1488,Z4081,Z1488,Z1488⟩,(R u121 Z2109 121),Z2704⟩,⟨⟨Z1001,Z3663,Z1001,Z1001⟩,Z1616,Z2306,Z2806⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 (R u43 Z3002 43) 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1212,Z3879,Z1212,Z1212⟩,Z1820,(R u57 Z2506 57)⟩,⟨⟨Z656,(R u64 Z3277 64),Z656,Z656⟩,⟨(R u12 Z1395 12),Z3991,(R u12 Z1395 12),(R u12 Z1395 12)⟩,Z1952,Z2648⟩,⟨⟨Z889,Z3512,Z889,Z889⟩,⟨Z1514,Z4100,Z1514,Z1514⟩,Z2147,Z2738⟩,⟨⟨Z1045,Z3713,Z1045,Z1045⟩,(R u1 Z1647 1),Z2336,Z2834⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z2839,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R Z1056 u69 69),Z3721,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1670 65),(R Z2351 u48 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z3027 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u57 Z1225 57),Z3884,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1826,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z670 70),Z3318,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u91 Z1408 91),Z3998,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u7 Z1968 7),Z2653⟩,⟨⟨Z897,Z3521,Z897,Z897⟩,⟨Z1520,Z4107,Z1520,Z1520⟩,Z2161,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2859,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1100 70),Z3776,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1704,(R u112 Z2371 112)⟩,⟨⟨Z453,(R u57 Z3110 57),Z453,Z453⟩,⟨Z1274,Z3915,Z1274,Z1274⟩,Z1851,(R Z2566 u58 58)⟩,⟨⟨(R (R Z763 u15 15) u48 48),Z3341,(R (R Z763 u15 15) u48 48),(R (R Z763 u15 15) u48 48)⟩,⟨Z1450,Z4034,Z1450,Z1450⟩,Z2011,Z2675⟩,⟨⟨(R u91 Z942 91),Z3589,(R u91 Z942 91),(R u91 Z942 91)⟩,⟨(R (R Z1559 u15 15) u27 27),Z4135,(R (R Z1559 u15 15) u27 27),(R (R Z1559 u15 15) u27 27)⟩,(R u43 (R u12 Z2232 12) 43),Z2770⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2904,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u71 Z1142 71),Z3817,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1741,Z2424⟩,⟨⟨Z580,(R (R (R Z3206 u122 122) u125 125) u128 128),Z580,Z580⟩,⟨(R Z1317 u122 122),Z3935,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1892,Z2597⟩,⟨⟨(R u65 Z826 65),Z3433,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1477 u125 125),Z4054,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2064,Z2691⟩,⟨⟨Z979,Z3633,Z979,Z979⟩,⟨(R u91 Z1579 91),Z4158,(R u91 Z1579 91),(R u91 Z1579 91)⟩,Z2287,Z2792⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R u57 Z2929 57) u58 58),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1187,Z3861,Z1187,Z1187⟩,Z1778,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R Z630 u69 69),(R (R Z3260 u125 125) u128 128),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u91 (R Z1374 u75 75) 91),Z3974,(R u91 (R Z1374 u75 75) 91),(R u91 (R Z1374 u75 75) 91)⟩,Z1926,Z2630⟩,⟨⟨Z866,Z3479,Z866,Z866⟩,⟨Z1494,Z4087,Z1494,Z1494⟩,Z2122,Z2719⟩,⟨⟨Z1019,Z3680,Z1019,Z1019⟩,Z1625,Z2315,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2844,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u6 Z1065 6),Z3737,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1679 65),(R u112 Z2357 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 (R u91 Z3040 91) 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u121 Z1249 121),Z3899,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1833,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z677 70),Z3322,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1416,Z4004,Z1416,Z1416⟩,Z1979,Z2657⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3543,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,⟨Z1526,Z4111,Z1526,Z1526⟩,(R Z2168 u122 122),Z2754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2869,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1110,Z3783,Z1110,Z1110⟩,Z1715,Z2382⟩,⟨⟨(R Z468 u76 76),(R u57 Z3117 57),(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1290,Z3921,Z1290,Z1290⟩,Z1869,Z2571⟩,⟨⟨(R Z786 u76 76),Z3372,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1454,Z4039,Z1454,Z1454⟩,(R Z2035 u48 48),Z2679⟩,⟨⟨Z955,Z3595,Z955,Z955⟩,⟨Z1564,Z4139,Z1564,Z1564⟩,(R u12 Z2239 12),Z2779⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z2909 u128 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1150 71),Z3828,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1745,(R u112 Z2465 112)⟩,⟨⟨Z607,(R (R Z3210 u122 122) u128 128),Z607,Z607⟩,⟨(R Z1321 u122 122),Z3942,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1902 u69 69),Z2604⟩,⟨⟨(R u65 Z834 65),Z3439,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1481,Z4059,Z1481,Z1481⟩,(R u57 (R u43 Z2076 43) 57),Z2695⟩,⟨⟨Z988,Z3651,Z988,Z988⟩,⟨(R u64 Z1597 64),Z4162,(R u64 Z1597 64),(R u64 Z1597 64)⟩,Z2297,Z2797⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u121 Z2942 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1196,Z3866,Z1196,Z1196⟩,(R Z1797 u107 107),(R u57 Z2493 57)⟩,⟨⟨(R u6 Z641 6),(R u64 Z3265 64),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1388,Z3982,Z1388,Z1388⟩,(R u70 Z1941 70),Z2641⟩,⟨⟨Z875,Z3498,Z875,Z875⟩,⟨Z1505,Z4091,Z1505,Z1505⟩,Z2135,Z2724⟩,⟨⟨Z1032,Z3689,Z1032,Z1032⟩,(R Z1635 u128 128),(R Z2325 u125 125),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2849,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z3743,Z1079,Z1079⟩,(R u65 Z1685 65),Z2361⟩,⟨⟨(R u65 Z411 65),Z3087,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z3905,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1838,Z2547⟩,⟨⟨(R u71 Z720 71),Z3326,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1431,Z4008,Z1431,Z1431⟩,(R u71 Z1994 71),Z2661⟩,⟨⟨(R u91 Z926 91),Z3551,(R u91 Z926 91),(R u91 Z926 91)⟩,⟨Z1531,Z4117,Z1531,Z1531⟩,(R u43 (R u11 Z2183 11) 43),Z2758⟩⟩,⟨⟨⟨(R u12 Z161 12),Z2888,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1120 7),Z3789,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1722,(R u43 Z2399 43)⟩,⟨⟨(R u12 (R u11 Z529 11) 12),(R u57 Z3124 57),(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,⟨(R Z1294 u58 58),Z3927,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1879,Z2583⟩,⟨⟨(R u1 Z802 1),Z3378,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1459,Z4044,Z1459,Z1459⟩,(R u112 Z2042 112),Z2683⟩,⟨⟨Z963,Z3602,Z963,Z963⟩,⟨Z1569,Z4150,Z1569,Z1569⟩,Z2263,Z2783⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z2920 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1156 71),Z3835,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u43 Z1751 43),(R u112 Z2472 112)⟩,⟨⟨Z613,(R u64 Z3221 64),Z613,Z613⟩,⟨(R u91 Z1355 91),Z3954,(R u91 Z1355 91),(R u91 Z1355 91)⟩,(R u6 Z1912 6),Z2618⟩,⟨⟨Z845,Z3446,Z845,Z845⟩,⟨Z1485,Z4077,Z1485,Z1485⟩,(R u121 Z2098 121),Z2699⟩,⟨⟨Z998,Z3658,Z998,Z998⟩,⟨Z1608,Z4166,Z1608,Z1608⟩,Z2302,Z2803⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2999,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1204,Z3875,Z1204,Z1204⟩,Z1801,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z650 6),(R u64 Z3271 64),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u12 Z1392 12),Z3988,(R u12 Z1392 12),(R u12 Z1392 12)⟩,(R u70 Z1949 70),Z2645⟩,⟨⟨Z882,Z3508,Z882,Z882⟩,⟨Z1511,Z4097,Z1511,Z1511⟩,(R Z2142 u58 58),Z2729⟩,⟨⟨Z1039,Z3708,Z1039,Z1039⟩,(R Z1639 u128 128),Z2329,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2855,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1093 70),Z3757,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1696,(R u112 Z2366 112)⟩,⟨⟨(R u12 Z433 12),(R (R Z3101 u122 122) u128 128),(R u12 Z433 12),(R u12 Z433 12)⟩,⟨Z1269,Z3911,Z1269,Z1269⟩,Z1847,Z2560⟩,⟨⟨(R u71 Z732 71),Z3333,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1439,Z4012,Z1439,Z1439⟩,(R u71 Z2002 71),Z2665⟩,⟨⟨(R u91 Z933 91),Z3566,(R u91 Z933 91),(R u91 Z933 91)⟩,⟨Z1536,Z4121,Z1536,Z1536⟩,(R u43 Z2225 43),Z2762⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2895,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1127 7),Z3803,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1730,(R u112 Z2412 112)⟩,⟨⟨(R u12 (R u11 Z534 11) 12),(R u64 Z3174 64),(R u12 (R u11 Z534 11) 12),(R u12 (R u11 Z534 11) 12)⟩,⟨Z1301,Z3931,Z1301,Z1301⟩,Z1884,(R Z2591 u122 122)⟩,⟨⟨(R u1 Z811 1),Z3385,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1466,Z4049,Z1466,Z1466⟩,Z2049,Z2687⟩,⟨⟨Z975,Z3615,Z975,Z975⟩,⟨(R u91 Z1573 91),Z4154,(R u91 Z1573 91),(R u91 Z1573 91)⟩,Z2278,Z2787⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2925 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1168,Z3841,Z1168,Z1168⟩,(R u43 Z1763 43),(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z622,Z3256,Z622,Z622⟩,⟨(R u91 Z1370 91),Z3966,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u6 Z1920 6),Z2624⟩,⟨⟨Z856,Z3471,Z856,Z856⟩,⟨Z1490,Z4083,Z1490,Z1490⟩,(R Z2112 u107 107),Z2706⟩,⟨⟨Z1002,Z3665,Z1002,Z1002⟩,Z1618,Z2307,Z2807⟩⟩,⟨⟨⟨Z315,(R u57 Z3010 57),Z315,Z315⟩,⟨Z1213,Z3880,Z1213,Z1213⟩,Z1822,Z2511⟩,⟨⟨(R u70 Z661 70),(R u64 Z3279 64),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1402 91),Z3992,(R u91 Z1402 91),(R u91 Z1402 91)⟩,Z1958,Z2649⟩,⟨⟨Z892,Z3514,Z892,Z892⟩,⟨Z1516,Z4101,Z1516,Z1516⟩,Z2150,Z2742⟩,⟨⟨Z1048,Z3715,Z1048,Z1048⟩,(R u1 Z1649 1),Z2337,Z2835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2840,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1057,Z3722,Z1057,Z1057⟩,(R u65 Z1673 65),(R Z2353 u48 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 (R u91 Z3029 91) 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u57 Z1234 57),Z3891,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1827,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z673 70),Z3319,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u91 Z1410 91),Z4001,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u7 Z1971 7),Z2654⟩,⟨⟨Z898,Z3522,Z898,Z898⟩,⟨Z1522,Z4108,Z1522,Z1522⟩,(R Z2164 u122 122),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u64 Z2861 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1102 70),Z3778,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1705,Z2372⟩,⟨⟨Z454,(R u57 Z3111 57),Z454,Z454⟩,⟨Z1275,Z3916,Z1275,Z1275⟩,Z1852,(R Z2567 u58 58)⟩,⟨⟨(R u112 Z769 112),Z3351,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1451,Z4035,Z1451,Z1451⟩,Z2017,Z2676⟩,⟨⟨Z947,Z3591,Z947,Z947⟩,⟨(R u91 Z1561 91),Z4136,(R u91 Z1561 91),(R u91 Z1561 91)⟩,(R u43 (R u12 Z2233 12) 43),Z2771⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z2906 u128 128),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u71 Z1144 71),Z3823,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1742,(R Z2434 u107 107)⟩,⟨⟨Z590,(R (R (R Z3207 u122 122) u125 125) u128 128),Z590,Z590⟩,⟨(R Z1318 u122 122),Z3936,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1895,Z2598⟩,⟨⟨(R u65 Z828 65),Z3434,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1478 u125 125),Z4056,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 (R u43 Z2067 43) 57),Z2692⟩,⟨⟨Z981,Z3635,Z981,Z981⟩,⟨Z1584,Z4159,Z1584,Z1584⟩,Z2289,Z2793⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R u121 Z2936 121),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨Z1191,Z3862,Z1191,Z1191⟩,Z1784,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z633,(R (R Z3261 u125 125) u128 128),Z633,Z633⟩,⟨Z1375,Z3976,Z1375,Z1375⟩,(R u70 Z1935 70),Z2632⟩,⟨⟨Z868,Z3488,Z868,Z868⟩,⟨Z1499,Z4088,Z1499,Z1499⟩,Z2124,Z2721⟩,⟨⟨Z1022,Z3682,Z1022,Z1022⟩,Z1627,Z2317,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2845,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1073 6),Z3738,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1681 65),(R u112 Z2358 112)⟩,⟨⟨(R u65 Z399 65),Z3052,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u121 Z1251 121),Z3900,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1834,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z679 70),Z3323,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1419,Z4005,Z1419,Z1419⟩,(R u71 Z1988 71),Z2658⟩,⟨⟨(R (R Z922 u3 3) u27 27),Z3545,(R (R Z922 u3 3) u27 27),(R (R Z922 u3 3) u27 27)⟩,⟨Z1528,Z4112,Z1528,Z1528⟩,(R Z2169 u122 122),Z2755⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1113 7),Z3784,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1716,(R u43 Z2393 43)⟩,⟨⟨(R Z469 u76 76),(R u57 Z3118 57),(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R Z1291 u58 58),Z3922,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1874 u5 5),Z2573⟩,⟨⟨Z792,Z3373,Z792,Z792⟩,⟨Z1455,Z4041,Z1455,Z1455⟩,Z2038,Z2680⟩,⟨⟨Z958,Z3596,Z958,Z958⟩,⟨(R u91 Z1565 91),Z4147,(R u91 Z1565 91),(R u91 Z1565 91)⟩,(R u12 Z2243 12),Z2780⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2910 u128 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1152 71),Z3829,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1746,(R u112 Z2466 112)⟩,⟨⟨Z609,Z3211,Z609,Z609⟩,⟨(R u91 Z1349 91),Z3946,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R Z1903 u69 69),Z2615⟩,⟨⟨(R u65 Z835 65),Z3441,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1482,Z4060,Z1482,Z1482⟩,(R u57 (R u43 Z2078 43) 57),Z2696⟩,⟨⟨Z990,Z3652,Z990,Z990⟩,⟨Z1601,Z4163,Z1601,Z1601⟩,Z2299,Z2800⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u121 Z2943 121),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1198,Z3868,Z1198,Z1198⟩,(R Z1798 u107 107),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z642 6),(R u64 Z3266 64),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u12 Z1389 12),Z3983,(R u12 Z1389 12),(R u12 Z1389 12)⟩,(R u70 Z1944 70),Z2642⟩,⟨⟨Z876,Z3500,Z876,Z876⟩,⟨Z1508,Z4093,Z1508,Z1508⟩,(R Z2138 u58 58),Z2725⟩,⟨⟨Z1034,Z3690,Z1034,Z1034⟩,(R Z1636 u128 128),(R Z2326 u125 125),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2850,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1086 70),Z3746,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1687,Z2362⟩,⟨⟨(R u65 Z412 65),Z3098,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z3906,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1839,Z2548⟩,⟨⟨(R u71 Z721 71),Z3327,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1433,Z4009,Z1433,Z1433⟩,(R u71 Z1997 71),Z2662⟩,⟨⟨Z928,Z3555,Z928,Z928⟩,⟨Z1532,Z4118,Z1532,Z1532⟩,(R u43 (R u11 Z2190 11) 43),Z2759⟩⟩,⟨⟨⟨(R Z164 u3 3),Z2889,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u7 Z1122 7),Z3791,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1724,(R (R Z2406 u15 15) u48 48)⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3158,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,⟨(R Z1295 u58 58),Z3928,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1880,Z2586⟩,⟨⟨(R u1 Z804 1),Z3380,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1460,Z4045,Z1460,Z1460⟩,Z2043,Z2684⟩,⟨⟨Z972,Z3606,Z972,Z972⟩,⟨Z1570,Z4151,Z1570,Z1570⟩,(R u112 Z2266 112),Z2784⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z2922 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1158,Z3837,Z1158,Z1158⟩,Z1752,(R u112 Z2474 112)⟩,⟨⟨Z616,Z3237,Z616,Z616⟩,⟨(R u91 Z1359 91),Z3956,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u6 Z1914 6),Z2619⟩,⟨⟨Z847,Z3458,Z847,Z847⟩,⟨Z1486,Z4078,Z1486,Z1486⟩,(R u121 Z2100 121),Z2700⟩,⟨⟨Z999,Z3660,Z999,Z999⟩,⟨Z1614,Z4167,Z1614,Z1614⟩,Z2303,Z2804⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z3000 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1207,Z3876,Z1207,Z1207⟩,Z1802,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z651 6),(R u64 Z3273 64),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1393,Z3989,Z1393,Z1393⟩,(R u70 Z1950 70),Z2646⟩,⟨⟨Z884,Z3509,Z884,Z884⟩,⟨Z1512,Z4098,Z1512,Z1512⟩,(R Z2143 u58 58),Z2730⟩,⟨⟨Z1041,Z3710,Z1041,Z1041⟩,Z1640,Z2334,Z2831⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2856,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1095 70),Z3763,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1698,(R u112 Z2367 112)⟩,⟨⟨(R u12 Z434 12),(R Z3102 u122 122),(R u12 Z434 12),(R u12 Z434 12)⟩,⟨Z1270,Z3912,Z1270,Z1270⟩,Z1848,(R Z2562 u58 58)⟩,⟨⟨(R Z735 u75 75),Z3335,(R Z735 u75 75),(R Z735 u75 75)⟩,⟨Z1442,Z4013,Z1442,Z1442⟩,(R u71 Z2003 71),Z2666⟩,⟨⟨(R u91 Z935 91),Z3568,(R u91 Z935 91),(R u91 Z935 91)⟩,⟨Z1538,Z4122,Z1538,Z1538⟩,(R u43 Z2226 43),Z2764⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2897,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1129 7),Z3805,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1731,(R u112 Z2416 112)⟩,⟨⟨(R u12 (R u11 Z535 11) 12),(R Z3183 u58 58),(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,⟨Z1306,Z3932,Z1306,Z1306⟩,Z1886,(R Z2592 u122 122)⟩,⟨⟨Z814,Z3386,Z814,Z814⟩,⟨Z1468,Z4050,Z1468,Z1468⟩,(R u112 Z2051 112),Z2688⟩,⟨⟨Z976,Z3617,Z976,Z976⟩,⟨Z1575,Z4155,Z1575,Z1575⟩,Z2280,Z2788⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2926 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1174,Z3854,Z1174,Z1174⟩,(R Z1769 u3 3),(R u112 Z2483 112)⟩,⟨⟨Z625,Z3257,Z625,Z625⟩,⟨(R u91 (R Z1371 u75 75) 91),Z3968,(R u91 (R Z1371 u75 75) 91),(R u91 (R Z1371 u75 75) 91)⟩,(R u6 Z1921 6),Z2625⟩,⟨⟨Z858,Z3472,Z858,Z858⟩,⟨Z1491,Z4084,Z1491,Z1491⟩,Z2117,Z2707⟩,⟨⟨Z1003,Z3666,Z1003,Z1003⟩,Z1619,Z2309,Z2808⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 (R u43 Z3011 43) 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1214,Z3881,Z1214,Z1214⟩,Z1823,(R u121 Z2516 121)⟩,⟨⟨(R u70 Z664 70),(R u64 Z3282 64),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1403 91),Z3993,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u7 Z1962 7),Z2650⟩,⟨⟨Z894,Z3515,Z894,Z894⟩,⟨Z1517,Z4102,Z1517,Z1517⟩,Z2154,Z2745⟩,⟨⟨(R Z1051 u69 69),Z3716,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1650 1),Z2339,Z2836⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462924 ok2462924)
