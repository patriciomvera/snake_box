import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2477945 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144052860462170304) (lf 155653) (lf 155653)) (node (lf 6715398561535624495238) (lf 14362001425) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11806208974138999439392) (lf 122610245099679)) (node (node (lf 1433759) (lf 3375401) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 119859653066816) (lf 4228259887) (lf 4228259887)) (lf 128107668971721) (lf 136904835915945)) (node (node (lf 48929945346057) (lf 3318163) (lf 48929945346057) (lf 48929945346057)) (lf 101717107859607) (lf 14966972615) (lf 69826438291535)) (node (node (lf 12819095707) (lf 12885426181) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 1777817) (lf 16712016057))) (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (node (lf 8560081976655523119240) (lf 92369177608216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 111063963566275) (lf 999920078052524192)) (node (node (lf 1234000593027235859) (lf 3408183) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 1450033) (lf 126458199326806) (lf 1450033) (lf 1450033)) (lf 129206509478091) (lf 1630363545428901930)) (node (node (lf 50031738724379) (lf 3342703) (lf 50031738724379) (lf 50031738724379)) (lf 31339772715033) (lf 14832836805) (lf 8855513644349823500462)) (node (node (lf 7084274890716363292816) (lf 16912449541) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 16980123837) (lf 138003676373211) (lf 8389369917))) (node (node (node (lf 40134926082057) (lf 3391763) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082649251) (lf 109962437656616) (lf 102816082649251) (lf 102816082649251)) (lf 47834058006599) (lf 1612349146650951718)) (node (node (lf 10537345173) (lf 3408193) (lf 10537345173) (lf 10537345173)) (node (lf 132504104607913) (lf 139653412798566) (lf 132504104607913) (lf 132504104607913)) (lf 5436448837) (lf 68726792478797)) (node (node (lf 981871590655615122) (lf 3506553) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953526441) (lf 12617996333166656798742) (lf 16175177961)) (node (node (lf 95119098552483) (lf 12885426183) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705591) (lf 16980353243) (lf 17114816751))) (node (node (node (lf 1679505) (lf 3195163) (lf 1679505) (lf 1679505)) (node (lf 7315365933) (lf 131953610063926) (lf 7315365933) (lf 7315365933)) (lf 7896134315035445444742) (lf 62129454243913)) (node (node (lf 118207768879251) (lf 3195211) (lf 118207768879251) (lf 118207768879251)) (lf 12685090965) (lf 6376005711) (lf 16980484269)) (node (node (lf 12684861589) (lf 3539327) (lf 12684861589) (lf 12684861589)) (lf 1414164371814563866) (lf 48934106505241) (lf 17114783959)) (node (node (lf 56628540153895) (lf 16912449543) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866543) (lf 69825364451407) (lf 2089213)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 15435874321) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12953559217) (lf 140202699579551)) (node (node (lf 1187857) (lf 3506473) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 136352327729216) (lf 4228243495) (lf 4228243495)) (lf 8560262138234951729288) (lf 16712016073)) (node (node (lf 84628054252196339615170568) (lf 3408231) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105015642742935) (lf 1712209) (lf 132507192090831)) (node (node (lf 14966841503) (lf 14362001413) (lf 14966841503) (lf 14966841503)) (lf 68723839311901) (lf 14564270233) (lf 17114833147))) (node (node (node (lf 1220741) (lf 3195149) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 109961363914776) (lf 1400875) (lf 1400875)) (lf 13490495683) (lf 15906414757)) (node (node (lf 10403111059) (lf 3522871) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 138552827412566) (lf 35737416605737) (lf 35737416605737)) (lf 120410416439491) (lf 138004616011979)) (node (node (lf 10404368998033204142098) (lf 3457393) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023593) (lf 14765719748) (lf 1974385)) (node (node (lf 2886000675) (lf 139271) (lf 2886000675) (lf 2886000675)) (lf 16980091037) (lf 138003676356811) (lf 139105067180221))) (node (node (node (lf 7379454313395251101828) (lf 3277077) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 837765199746654370) (lf 128654135607336) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687948871) (lf 135805324288199)) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (node (lf 1499315) (lf 139653681234026) (lf 1499315) (lf 1499315)) (lf 13758980293) (lf 13429734148749316948012)) (node (node (lf 4093878299) (lf 3375485) (lf 4093878299) (lf 4093878299)) (lf 16711622825) (lf 122610110881943) (lf 8892402629997261095088)) (node (node (lf 11611185315) (lf 14362001415) (lf 11611185315) (lf 11611185315)) (lf 69823216672799) (lf 14832853149) (lf 17114783935))) (node (node (node (lf 918828892453732484) (lf 3211553) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234469) (lf 105565599039546) (lf 11611234469) (lf 11611234469)) (lf 1646665) (lf 57731273269289)) (node (node (lf 100615985488019) (lf 3211601) (lf 100615985488019) (lf 100615985488019)) (lf 103366442500244) (lf 7449731147) (lf 69826572574827)) (node (node (lf 1302559) (lf 139269) (lf 1302559) (lf 1302559)) (lf 105015911276715) (lf 1777879) (lf 16577650871)) (node (node (lf 88859811084653856798556166) (lf 10200743953) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7084410014100092207262) (lf 12913148743045081579550) (lf 17114800321)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 89464347790445215167578120) (lf 16107044881) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7121298999747529801888) (lf 14967087265)) (node (node (lf 663569) (lf 3260715) (lf 663569) (lf 663569)) (node (lf 11879702699) (lf 119860189937736) (lf 11879702699) (lf 11879702699)) (lf 50032947060803) (lf 9150666052579047833768)) (node (node (lf 88520954912905) (lf 3539303) (lf 88520954912905) (lf 88520954912905)) (lf 9076653869361651925142) (lf 12396716465226540220432) (lf 132507192058031)) (node (node (lf 35736342732825) (lf 15435874309) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187741) (lf 52233044189259) (lf 17114816747))) (node (node (node (lf 73735) (lf 3326221) (lf 73735) (lf 73735)) (node (lf 10994520702001000833058) (lf 128653061865496) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1614019) (lf 15839297700)) (node (node (lf 1220629) (lf 3473723) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 131956025983066) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 981897982156300482) (lf 1126030764565946538)) (node (node (lf 102814874558611) (lf 3195253) (lf 102814874558611) (lf 102814874558611)) (lf 12416639145) (lf 120960776175764) (lf 62129454063665)) (node (node (lf 12013838499) (lf 10200743943) (lf 12013838499) (lf 12013838499)) (lf 35738356244527) (lf 1126021967399051418) (lf 1139548160517701820))) (node (node (node (lf 237573) (lf 3277079) (lf 237573) (lf 237573)) (node (lf 3288703019) (lf 139649252048936) (lf 3288703019) (lf 3288703019)) (lf 127007083520195) (lf 1108016365787996358)) (node (node (lf 47830836387863) (lf 3342663) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550856883) (lf 138555109113976) (lf 12550856883) (lf 12550856883)) (lf 15906513101) (lf 16980484331)) (node (node (lf 85837127663781805736280084) (lf 3473789) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1531963) (lf 1108007568621101254) (lf 16779231410)) (node (node (lf 1384613) (lf 15435874311) (lf 1384613) (lf 1384613)) (lf 106115691405471) (lf 2072797) (lf 140204578824383))) (node (node (node (lf 647215) (lf 3195173) (lf 647215) (lf 647215)) (node (lf 12685025453) (lf 126456320278586) (lf 12685025453) (lf 12685025453)) (lf 99135164195684672269221896) (lf 66527500509225)) (node (node (lf 6715326495144419672198) (lf 3473751) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 100949364644900102929465414) (lf 62129856897071)) (node (node (lf 6375612447) (lf 10200743941) (lf 6375612447) (lf 6375612447)) (lf 138001528610971) (lf 14564384969) (lf 8121032761)) (node (node (lf 127004935774371) (lf 12214255633) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588483047582) (lf 14967070879) (lf 2072825)))) (node (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 128105521160359) (lf 16912449553) (lf 128105521160359) (lf 128105521160359)) (lf 5033746499) (lf 1827025)) (node (node (lf 1712273) (lf 3178801) (lf 1712273) (lf 1712273)) (node (lf 16040452267) (lf 136352864600136) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 61030076604459)) (node (node (lf 7969822190145161576584) (lf 3457387) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 132505178579145) (lf 131407411994799)) (node (node (lf 12953329823) (lf 16107044869) (lf 12953329823) (lf 12953329823)) (lf 139100906021037) (lf 1558297154291458074) (lf 16846250171))) (node (node (node (lf 1122439) (lf 3260687) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 139648178307096) (lf 129204361732267) (lf 129204361732267)) (lf 1679557) (lf 1612349146718330950)) (node (node (lf 10268876947) (lf 3277119) (lf 10268876947) (lf 10268876947)) (node (lf 106114751783085) (lf 128658296356966) (lf 106114751783085) (lf 106114751783085)) (lf 5436448843) (lf 1941613)) (node (node (lf 120407194820755) (lf 3408249) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719513) (lf 52232641372183) (lf 13577312605488242360368)) (node (node (lf 801734203301724323) (lf 12214255623) (lf 801734203301724323) (lf 801734203301724323)) (lf 69823350956079) (lf 68725718605901) (lf 210015244632126))) (node (node (node (lf 630813) (lf 3473689) (lf 630813) (lf 630813)) (node (lf 3288703013) (lf 117659958689846) (lf 3288703013) (lf 3288703013)) (lf 118211393151171) (lf 9076870068535266164902)) (node (node (lf 47832447049751) (lf 3457353) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 8707854109071898132676) (lf 16980517101)) (node (node (lf 14832345243) (lf 3408255) (lf 14832345243) (lf 14832345243)) (lf 1414164371881812010) (lf 9076798002144061472918) (lf 16712130791)) (node (node (lf 30239321546787) (lf 16107044871) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117047) (lf 1826911) (lf 140203773386943))) (node (node (node (lf 1695889) (lf 3211559) (lf 1695889) (lf 1695889)) (node (lf 15906349229) (lf 138550948364346) (lf 15906349229) (lf 15906349229)) (lf 99135754527527676485861384) (lf 15638257833)) (node (node (lf 1253401) (lf 3359067) (lf 1253401) (lf 1253401)) (lf 1396149973103861782) (lf 16040730831) (lf 61030076833871)) (node (node (lf 6375858207) (lf 12214255621) (lf 6375858207) (lf 6375858207)) (lf 9224227824150620029082) (lf 119311441666201) (lf 16712130745)) (node (node (lf 100617059360931) (lf 12885426193) (lf 100617059360931) (lf 100617059360931)) (lf 35738221944865) (lf 17114587343) (lf 2040049))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 14362484822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12953575613) (lf 140202699612367)) (node (node (lf 1695903) (lf 3408169) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 126456722931776) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443769540) (lf 16712081641)) (node (node (lf 48932092846103) (lf 3342687) (lf 48932092846103) (lf 48932092846103)) (lf 135802102669479) (lf 16040714439) (lf 69826438291503)) (node (node (lf 14966579355) (lf 12885991488) (lf 14966579355) (lf 14966579355)) (lf 35738222026797) (lf 16711885001) (lf 16711884985))) (node (node (node (lf 303109) (lf 3383707) (lf 303109) (lf 303109)) (node (lf 8560118005452542083208) (lf 100065759117336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 15906709701)) (node (node (lf 10134659219) (lf 3424567) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 128657222615126) (lf 35737416622121) (lf 35737416622121)) (lf 120410282221763) (lf 138004750246123)) (node (node (lf 50031738740763) (lf 3375473) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136297) (lf 14832836757) (lf 9372026984762365821102)) (node (node (lf 1335331) (lf 16912523388) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 122610379350171) (lf 1711436585126035516))) (node (node (node (lf 79790579942186610048679940) (lf 3178773) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129204361715875) (lf 117659019165736) (lf 129204361715875) (lf 129204361715875)) (lf 56630151028807) (lf 135805726957799)) (node (node (lf 10537345173) (lf 3440961) (lf 10537345173) (lf 10537345173)) (node (lf 7084346957107568115856) (lf 131957099724906) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6241787981) (lf 68726792478765)) (node (node (lf 981886983952629915) (lf 3539321) (lf 981886983952629915) (lf 981886983952629915)) (lf 12953526425) (lf 1540282755446259734) (lf 16175177937)) (node (node (lf 11342749859) (lf 12886007872) (lf 11342749859) (lf 11342749859)) (lf 69823216705583) (lf 14832853149) (lf 17114816703))) (node (node (node (lf 1417373) (lf 3277083) (lf 1417373) (lf 1417373)) (node (lf 90673421238059478307651620) (lf 136351656640566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8486430125394151096454) (lf 62129454243881)) (node (node (lf 100615985504407) (lf 3342667) (lf 100615985504407) (lf 100615985504407)) (lf 12416491669) (lf 7449747535) (lf 9298240007368015970476)) (node (node (lf 14832345237) (lf 57349) (lf 14832345237) (lf 14832345237)) (lf 105016045559979) (lf 66526426882073) (lf 17114783927)) (node (node (lf 56628003266595) (lf 16912539772) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 69825364451359) (lf 17114833089)))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 15436226662) (lf 1384489) (lf 1384489)) (lf 12953559201) (lf 9371950412022486253726)) (node (node (lf 139273) (lf 3522857) (lf 139273) (lf 139273)) (node (lf 7449468967) (lf 138551351017536) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443769480) (lf 16712016041)) (node (node (lf 84628054252200188107210760) (lf 3424615) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 135802505322663) (lf 62127843434569) (lf 132507192090799)) (node (node (lf 8191210140627843104918) (lf 14362386518) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11658630518499585654812) (lf 16711884953) (lf 16980599019))) (node (node (node (lf 1351813) (lf 3244301) (lf 1351813) (lf 1351813)) (node (lf 58827831877675) (lf 117657945423896) (lf 58827831877675) (lf 58827831877675)) (lf 13490495683) (lf 15839592644)) (node (node (lf 12013723795) (lf 3359035) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672361) (lf 139652339056726) (lf 62125695672361) (lf 62125695672361)) (lf 129206509461699) (lf 138004616011947)) (node (node (lf 87421711769747) (lf 3482023) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023577) (lf 14765719700) (lf 62129856913457)) (node (node (lf 1306066984232058915) (lf 1187847) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 9298023808194401632412) (lf 122610245001371) (lf 16980484317))) (node (node (node (lf 237585) (lf 3162391) (lf 237585) (lf 237585)) (node (lf 1053937981860438178) (lf 131952670539816) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 98531217821735768159698950) (lf 135805324288167)) (node (node (lf 30238247673875) (lf 3178821) (lf 30238247673875) (lf 30238247673875)) (node (lf 1532083) (lf 136355548954736) (lf 1532083) (lf 1532083)) (lf 14832738507) (lf 16175177963)) (node (node (lf 2214830101) (lf 3391869) (lf 2214830101) (lf 2214830101)) (lf 16711622809) (lf 119311441649815) (lf 2056439)) (node (node (lf 1351843) (lf 14362402902) (lf 1351843) (lf 1351843)) (lf 96111964126363120197550110) (lf 139103053766861) (lf 17114718431))) (node (node (node (lf 253969) (lf 3277089) (lf 253969) (lf 253969)) (node (lf 12684992683) (lf 109963645616186) (lf 12684992683) (lf 12684992683)) (lf 48933703852103) (lf 66528037642313)) (node (node (lf 118208171532435) (lf 3342673) (lf 118208171532435) (lf 118208171532435)) (lf 101167016476820) (lf 6375989319) (lf 62129856929871)) (node (node (lf 2214846491) (lf 1187845) (lf 2214846491) (lf 2214846491)) (lf 105015911276699) (lf 14564384969) (lf 9372063017957162926262)) (node (node (lf 88859811120685952352403462) (lf 10201735192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371810785588751548590) (lf 14967070935) (lf 2089201)))) (node (node (node (node (lf 1597575) (lf 3293443) (lf 1597575) (lf 1597575)) (node (lf 89464347826474012186542088) (lf 16107315312) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1597507) (lf 14967054545)) (node (node (lf 1187977) (lf 3309867) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 126457259802696) (lf 11879702695) (lf 11879702695)) (lf 58829979623499) (lf 1925227)) (node (node (lf 6789122479188201341064) (lf 3359083) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076626847213796245654) (lf 14027448525) (lf 140203907735759)) (node (node (lf 10625473221738958618640) (lf 15436128358) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12685107373) (lf 51133398212635) (lf 17114816731))) (node (node (node (lf 188423) (lf 3162383) (lf 188423) (lf 188423)) (node (lf 10994736874783114616866) (lf 131951596797976) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13758963909) (lf 129757942939812)) (node (node (lf 15944596496403) (lf 3506491) (lf 15944596496403) (lf 15944596496403)) (node (lf 91882494582086001678942224) (lf 136354072559706) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1053955576194228418) (lf 1071986469458493610)) (node (node (lf 120407060603027) (lf 3277173) (lf 120407060603027) (lf 120407060603027)) (lf 12416639129) (lf 1761367) (lf 13577312605488510992464)) (node (node (lf 11476983971) (lf 10201653272) (lf 11476983971) (lf 11476983971)) (lf 35738356244511) (lf 1126020867820175514) (lf 2089087))) (node (node (node (lf 368645) (lf 3375385) (lf 368645) (lf 368645)) (node (lf 3020251173) (lf 102266795671606) (lf 3020251173) (lf 3020251173)) (lf 118211393167559) (lf 1108016365787996326)) (node (node (lf 47832447000599) (lf 3375433) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 139654620758136) (lf 12282388643) (lf 12282388643)) (lf 14832738501) (lf 15906726093)) (node (node (lf 10805813403) (lf 3539325) (lf 10805813403) (lf 10805813403)) (lf 34638710399003) (lf 999917878962077846) (lf 1024121)) (node (node (lf 1417381) (lf 15436144742) (lf 1417381) (lf 1417381)) (lf 140200686117051) (lf 1810589) (lf 140204578693311))) (node (node (node (lf 9961593105864873607174) (lf 3227941) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906250925) (lf 128655343566906) (lf 15906250925) (lf 15906250925)) (lf 99135754491495030974873608) (lf 16175145191)) (node (node (lf 7895918115861830975622) (lf 3490135) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638441930791) (lf 14027448523) (lf 69826572574799)) (node (node (lf 2080595991) (lf 10201636888) (lf 2080595991) (lf 2080595991)) (lf 138001260044443) (lf 16711885015) (lf 8120901689)) (node (node (lf 100617059377319) (lf 12215001142) (lf 100617059377319) (lf 100617059377319)) (lf 9371806279240076607646) (lf 14967038159) (lf 2072817)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128105521225897) (lf 16912621692) (lf 128105521225897) (lf 128105521225897)) (lf 13356277955) (lf 1810649)) (node (node (lf 1204243) (lf 3260721) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 138551887888456) (lf 12819226791) (lf 12819226791)) (lf 12175328513094859710530) (lf 1630363545496281162)) (node (node (lf 7969822190145161560200) (lf 3539307) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558569) (lf 16174948557) (lf 140203773485231)) (node (node (lf 106113677893785) (lf 16107217008) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021021) (lf 1558296054712582170) (lf 16846119099))) (node (node (node (lf 1237127) (lf 3293455) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 100066832859176) (lf 102815948431523) (lf 102815948431523)) (lf 1630279) (lf 1612349146718330918)) (node (node (lf 10537312403) (lf 3309887) (lf 10537312403) (lf 10537312403)) (node (lf 106114751783081) (lf 131956831289446) (lf 106114751783081) (lf 106114751783081)) (lf 5167996997) (lf 68727060930667)) (node (node (lf 120409073901723) (lf 3424633) (lf 120409073901723) (lf 120409073901723)) (lf 101717107875993) (lf 1540282755513507910) (lf 13577312604388730732592)) (node (node (lf 1351717) (lf 12214919222) (lf 1351717) (lf 1351717)) (lf 69823350956063) (lf 68725718605853) (lf 210015244501054))) (node (node (node (lf 9887797121271134814212) (lf 3490073) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094042157) (lf 119858981978166) (lf 4094042157) (lf 4094042157)) (lf 127007486173379) (lf 1108016365720617126)) (node (node (lf 84022336846697872777953286) (lf 3490121) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12416606357) (lf 1695823) (lf 16175177933)) (node (node (lf 10805813397) (lf 3441023) (lf 10805813397) (lf 10805813397)) (lf 1414164371881811994) (lf 1108007568553853078) (lf 16712130775)) (node (node (lf 56627600613411) (lf 16107233392) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309487) (lf 52232909938767) (lf 9408965512754617893054))) (node (node (node (lf 1302663) (lf 3227943) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486564) (lf 139650460008506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455614661) (lf 132506789404873)) (node (node (lf 18143619768329) (lf 3391835) (lf 18143619768329) (lf 18143619768329)) (lf 1396146674501730326) (lf 13893198023) (lf 61030076833839)) (node (node (lf 10805829787) (lf 12214902838) (lf 10805829787) (lf 10805829787)) (lf 9224227824150619963546) (lf 136903762043033) (lf 136905775456473)) (node (node (lf 127005338427555) (lf 12886089792) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238779568176) (lf 17114587295) (lf 16712081601))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 8486322021408760414342) (lf 14630469649) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12953575609) (lf 140202699612319)) (node (node (lf 1695919) (lf 3424553) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 128655746220096) (lf 3154468903) (lf 3154468903)) (lf 7969930299079227113608) (lf 16175145161)) (node (node (lf 84626873552489231146975240) (lf 3514795) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 135802102669463) (lf 16040845519) (lf 110621361574202983892762670)) (node (node (lf 12819095703) (lf 13422362629) (lf 12819095703) (lf 12819095703)) (lf 35738222026781) (lf 14564270233) (lf 136904835801273))) (node (node (node (lf 565253) (lf 3178761) (lf 565253) (lf 565253)) (node (lf 8560118009301034123400) (lf 102264782405656) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1459208065340948484) (lf 15906709669)) (node (node (lf 10403094675) (lf 3473719) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688745) (lf 131955757547606) (lf 62125695688745) (lf 62125695688745)) (lf 129206375243971) (lf 131407546245323)) (node (node (lf 50031738707987) (lf 3408241) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136281) (lf 14564237461) (lf 9372026984762097385646)) (node (node (lf 2617548835) (lf 17046683653) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 121510733373595) (lf 16980599021))) (node (node (node (lf 6198790635083801870468) (lf 3195157) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167055019) (lf 119858042454056) (lf 129205167055019) (lf 129205167055019)) (lf 56630687899719) (lf 131407277777095)) (node (node (lf 1253525) (lf 3473729) (lf 1253525) (lf 1253525)) (node (lf 8855234388183685070992) (lf 136355146301546) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315529805) (lf 68727060930637)) (node (node (lf 1286173) (lf 3187075) (lf 1286173) (lf 1286173)) (lf 16711688377) (lf 122610110881991) (lf 16175145169)) (node (node (lf 11342749859) (lf 13422362631) (lf 11342749859) (lf 11342749859)) (lf 69823216705567) (lf 14832853197) (lf 17114783983))) (node (node (node (lf 1679517) (lf 3522845) (lf 1679517) (lf 1679517)) (node (lf 97318390292645) (lf 138550679928886) (lf 97318390292645) (lf 97318390292645)) (lf 8486466157489772093574) (lf 66527500755017)) (node (node (lf 118208171548823) (lf 3457359) (lf 118208171548823) (lf 118208171548823)) (lf 12684927125) (lf 5302214727) (lf 1957999)) (node (node (lf 14832607389) (lf 1105925) (lf 14832607389) (lf 14832607389)) (lf 105016045559963) (lf 66526426767385) (lf 16577781975)) (node (node (lf 56628540137507) (lf 17046683655) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 69825364418639) (lf 17114800369)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 15704342545) (lf 57727649128487) (lf 57727649128487)) (lf 12953526449) (lf 14967087321)) (node (node (lf 270353) (lf 3162411) (lf 270353) (lf 270353)) (node (lf 7449600047) (lf 139650862661696) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443753096) (lf 15638012073)) (node (node (lf 84628054252200188107194376) (lf 3457383) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 7010591510958326464662) (lf 62127843418185) (lf 140203907735783)) (node (node (lf 1318945) (lf 14630469637) (lf 1318945) (lf 1318945)) (lf 12953559227) (lf 136903761928345) (lf 16980599003))) (node (node (node (lf 1613957) (lf 3260685) (lf 1613957) (lf 1613957)) (node (lf 58827831894059) (lf 119856968712216) (lf 58827831894059) (lf 58827831894059)) (lf 13758931139) (lf 15839592612)) (node (node (lf 12013756563) (lf 3391803) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 126458467762266) (lf 62126769446957) (lf 62126769446957)) (lf 129207314800843) (lf 130307900137643)) (node (node (lf 102815008792731) (lf 3506545) (lf 102815008792731) (lf 102815008792731)) (lf 66524279021593) (lf 14497120404) (lf 62129856716849)) (node (node (lf 11208532131) (lf 1105937) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 1126021967399051466) (lf 16980484285))) (node (node (node (lf 368657) (lf 3211543) (lf 368657) (lf 368657)) (node (lf 1053944579064430763) (lf 136350717116456) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 113812943986883) (lf 128108608413863)) (node (node (lf 47830433718291) (lf 3195205) (lf 47830433718291) (lf 47830433718291)) (node (lf 1466531) (lf 138554572243056) (lf 1466531) (lf 1466531)) (lf 15906480331) (lf 132507057873101)) (node (node (lf 4093911069) (lf 3416479) (lf 4093911069) (lf 4093911069)) (lf 136901614182553) (lf 135804653068487) (lf 2023603)) (node (node (lf 11611218085) (lf 14630469639) (lf 11611218085) (lf 11611218085)) (lf 106115691405495) (lf 139103053766813) (lf 17114718399))) (node (node (node (lf 385041) (lf 3391779) (lf 385041) (lf 385041)) (node (lf 15906218155) (lf 117660227125306) (lf 15906218155) (lf 15906218155)) (lf 44535120453641) (lf 66528037642281)) (node (node (lf 118209782145171) (lf 3359063) (lf 118209782145171) (lf 118209782145171)) (lf 103366039732372) (lf 7449731143) (lf 62129856929839)) (node (node (lf 2214846487) (lf 1089553) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 16711885015) (lf 2039929)) (node (node (lf 96218610196643) (lf 11274616849) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751548574) (lf 14967070927) (lf 17114734785)))) (node (node (node (node (lf 1335443) (lf 3326211) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582280) (lf 16643981329) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 4765294659) (lf 1827033)) (node (node (lf 1319057) (lf 3522861) (lf 1319057) (lf 1319057)) (node (lf 11745452199) (lf 128656283091016) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 61030211084363)) (node (node (lf 7969714099905612644488) (lf 3391851) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076653869361651826838) (lf 16174948559) (lf 140203773485287)) (node (node (lf 10625612834976808796176) (lf 15704342533) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 12685107357) (lf 52232909840411) (lf 17114816699))) (node (node (node (lf 319495) (lf 3211535) (lf 319495) (lf 319495)) (node (lf 96218878664867) (lf 136349643374616) (lf 96218878664867) (lf 96218878664867)) (lf 13758963909) (lf 1892455)) (node (node (lf 1243008891726479364) (lf 3522875) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 91882494649641645491191824) (lf 138553095848026) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1053962173398221003) (lf 1126029664986939562)) (node (node (lf 120409073885339) (lf 3252619) (lf 120409073885339) (lf 120409073885339)) (lf 16711622839) (lf 52232775721031) (lf 13577312605488510992432)) (node (node (lf 12013854883) (lf 11274616839) (lf 12013854883) (lf 12013854883)) (lf 69823350956091) (lf 1126021967331803290) (lf 69826438225983))) (node (node (node (lf 630789) (lf 3408153) (lf 630789) (lf 630789)) (node (lf 4094009387) (lf 105565330604086) (lf 4094009387) (lf 4094009387)) (lf 127007486189767) (lf 1071984270166769830)) (node (node (lf 47830836371475) (lf 3408201) (lf 47830836371475) (lf 47830836371475)) (node (lf 12282388627) (lf 139654889193596) (lf 12282388627) (lf 12282388627)) (lf 15906480325) (lf 15906726061)) (node (node (lf 10537361557) (lf 3359103) (lf 10537361557) (lf 10537361557)) (lf 33539064422427) (lf 1108007568621101206) (lf 24965513336)) (node (node (lf 1368103) (lf 15704342535) (lf 1368103) (lf 1368103)) (lf 106115691372719) (lf 16980353229) (lf 140204310388927))) (node (node (node (lf 1302673) (lf 3309861) (lf 1302673) (lf 1302673)) (node (lf 12684992677) (lf 131953878499386) (lf 12684992677) (lf 12684992677)) (lf 99135754527523827993837576) (lf 16712016103)) (node (node (lf 7896026205551489900678) (lf 3539287) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 34638307581975) (lf 14027448519) (lf 69826572574767)) (node (node (lf 4228112407) (lf 11274616837) (lf 4228112407) (lf 4228112407)) (lf 7010609527555859234970) (lf 14564384921) (lf 1693419987324829752)) (node (node (lf 127005338443943) (lf 12482723857) (lf 127005338443943) (lf 127005338443943)) (lf 1581121) (lf 17114587351) (lf 16980517057)))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 6789194545579406164104) (lf 17046683665) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 1810593)) (node (node (lf 1543675923) (lf 3309873) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 139651399532616) (lf 16040452263) (lf 16040452263)) (lf 113813212455107) (lf 1630363545496281130)) (node (node (lf 1269787) (lf 3342701) (lf 1269787) (lf 1269787)) (lf 35737953558553) (lf 16174948553) (lf 140203773452495)) (node (node (lf 12953329821) (lf 16643981317) (lf 12953329821) (lf 12953329821)) (lf 12953559213) (lf 1558297154224209946) (lf 9372081034554964132026))) (node (node (node (lf 1368199) (lf 3326223) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 102265856147496) (lf 129204227498147) (lf 129204227498147)) (lf 47833655337027) (lf 1612345848116068390)) (node (node (lf 10537312403) (lf 3350935) (lf 10537312403) (lf 10537312403)) (node (lf 106114751766697) (lf 136354877866086) (lf 106114751766697) (lf 106114751766697)) (lf 6241755211) (lf 62129722712141)) (node (node (lf 120409073868947) (lf 3449251) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297257) (lf 1540282755513507862) (lf 16175194345)) (node (node (lf 24741763391523) (lf 12482723847) (lf 24741763391523) (lf 24741763391523)) (lf 34638576148527) (lf 1810651) (lf 1720444884026638398))) (node (node (node (lf 1286289) (lf 3522841) (lf 1286289) (lf 1286289)) (node (lf 7315267629) (lf 126456051843126) (lf 7315267629) (lf 7315267629)) (lf 127008023044291) (lf 1908841)) (node (node (lf 84023517546408279781031942) (lf 3539273) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12013838485) (lf 5436465227) (lf 16175177901)) (node (node (lf 12684894365) (lf 3473791) (lf 12684894365) (lf 12684894365)) (lf 11584834534455803985946) (lf 1777753) (lf 16712130743)) (node (node (lf 30239724216359) (lf 16643981319) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309471) (lf 69825364451415) (lf 17114833145))) (node (node (node (lf 1433735) (lf 3260711) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 109964048269376) (lf 3288719403) (lf 3288719403)) (lf 128106595147973) (lf 132506789404841)) (node (node (lf 31338296188951) (lf 3490139) (lf 31338296188951) (lf 31338296188951)) (lf 11437260579666835849238) (lf 14966972619) (lf 69826438324303)) (node (node (lf 10805829783) (lf 12482723845) (lf 10805829783) (lf 10805829783)) (lf 9224218816401005428890) (lf 1777865) (lf 136905775456441)) (node (node (lf 127005875298467) (lf 13422362641) (lf 127005875298467) (lf 127005875298467)) (lf 11806208975238779568160) (lf 122610245099727) (lf 2040001))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195139) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707362447494) (lf 14630920282) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12953575601) (lf 140202699579599)) (node (node (lf 927837191354318982) (lf 3457321) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 131954281152576) (lf 4228243499) (lf 4228243499)) (lf 8560226109437932765320) (lf 16175145129)) (node (node (lf 84628054144109948558278664) (lf 3359079) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 105015642841255) (lf 8781650092566125297862) (lf 132507192090855)) (node (node (lf 14966579351) (lf 13422862408) (lf 14966579351) (lf 14966579351)) (lf 68723839311931) (lf 16711884953) (lf 1121531562716496056))) (node (node (node (lf 1122437) (lf 3178765) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034107016) (lf 105563317338136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 112713432342723) (lf 15637979301)) (node (node (lf 12013707411) (lf 3506487) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446959) (lf 136353804124246) (lf 62126769446959) (lf 62126769446959)) (lf 129207314784459) (lf 131407546245291)) (node (node (lf 10404224882845128286226) (lf 3441009) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953443865) (lf 14832672917) (lf 9372022478413690945710)) (node (node (lf 2885984291) (lf 17046741118) (lf 2885984291) (lf 2885984291)) (lf 16980091053) (lf 138003542139035) (lf 16980598973))) (node (node (node (lf 7379382255801213173892) (lf 3227925) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167022243) (lf 126455112319016) (lf 129205167022243) (lf 129205167022243)) (lf 56630687883331) (lf 131407277777063)) (node (node (lf 1286293) (lf 3522881) (lf 1286293) (lf 1286293)) (node (lf 8855301943827497320592) (lf 138554169589866) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14027432139) (lf 68727060930605)) (node (node (lf 2214830107) (lf 3219847) (lf 2214830107) (lf 2214830107)) (lf 12416524441) (lf 135804653084887) (lf 16175145137)) (node (node (lf 11611185315) (lf 13422878792) (lf 11611185315) (lf 11611185315)) (lf 69823216672815) (lf 16980353243) (lf 17114783967))) (node (node (node (lf 1679533) (lf 3178785) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 139650191573046) (lf 11879686315) (lf 11879686315)) (lf 8486466157489704943750) (lf 66527500754985)) (node (node (lf 118209782161559) (lf 3178833) (lf 118209782161559) (lf 118209782161559)) (lf 103366442500260) (lf 6375989323) (lf 62129856929895)) (node (node (lf 8117414157133615939732) (lf 1089543) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399583387) (lf 1549304248486510664) (lf 16577781943)) (node (node (lf 56628540203047) (lf 17046757502) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 69825364418591) (lf 2089209)))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 1204359) (lf 1204359)) (node (lf 89462576903014139050622984) (lf 15704662122) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12953526433) (lf 1827037)) (node (node (lf 401425) (lf 3195179) (lf 401425) (lf 401425)) (node (lf 91277957943850287122169894) (lf 117661166649416) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1663051) (lf 136904835670185)) (node (node (lf 88520954929301) (lf 3506535) (lf 88520954929301) (lf 88520954929301)) (lf 9076653869361651925158) (lf 12396576851988690042896) (lf 132507192058063)) (node (node (lf 35736342749209) (lf 14630821978) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187757) (lf 1794139) (lf 16980598971))) (node (node (node (lf 1105927) (lf 3293453) (lf 1105927) (lf 1105927)) (node (lf 58827831861283) (lf 126454038577176) (lf 58827831861283) (lf 58827831861283)) (lf 13758931139) (lf 15570862244)) (node (node (lf 801725406134829203) (lf 3440955) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 62126769446953) (lf 128657491050586) (lf 62126769446953) (lf 62126769446953)) (lf 129207314768067) (lf 1126030764565946570)) (node (node (lf 120407194837147) (lf 3539313) (lf 120407194837147) (lf 120407194837147)) (lf 12953526455) (lf 14765555860) (lf 62129722499121)) (node (node (lf 11476967587) (lf 1187975) (lf 11476967587) (lf 11476967587)) (lf 35738356244535) (lf 999920078253801626) (lf 16980353213))) (node (node (node (lf 630801) (lf 3227927) (lf 630801) (lf 630801)) (node (lf 1417261) (lf 138549740404776) (lf 1417261) (lf 1417261)) (lf 118210990497987) (lf 131407143297191)) (node (node (lf 30238650343447) (lf 3227975) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466515) (lf 139654083887216) (lf 1466515) (lf 1466515)) (lf 14027432133) (lf 132507057873069)) (node (node (lf 4093878293) (lf 3441021) (lf 4093878293) (lf 4093878293)) (lf 9150449853405433495704) (lf 122609976533143) (lf 2056371)) (node (node (lf 11611218085) (lf 14630838362) (lf 11611218085) (lf 11611218085)) (lf 106115691405487) (lf 1810637) (lf 17114587327))) (node (node (node (lf 647185) (lf 3178789) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 119859250413626) (lf 11879686309) (lf 11879686309)) (lf 99135754527527676485877828) (lf 62129453998121)) (node (node (lf 118209782210711) (lf 3424599) (lf 118209782210711) (lf 118209782210711)) (lf 103366442385556) (lf 7449862223) (lf 69826572574823)) (node (node (lf 4228128799) (lf 1187973) (lf 4228128799) (lf 4228128799)) (lf 138001528610987) (lf 14564384921) (lf 8121032793)) (node (node (lf 100616656707747) (lf 11275477032) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588751483038) (lf 17114587355) (lf 2089153)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678565896) (lf 16644186232) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 5033730115) (lf 14967054497)) (node (node (lf 1450129) (lf 3440943) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 131954818023496) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 59930564976683)) (node (node (lf 7969822186296669536392) (lf 3441003) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076653868811560468630) (lf 14027432137) (lf 131407411994831)) (node (node (lf 10805829789) (lf 15704563818) (lf 10805829789) (lf 10805829789)) (lf 16980091067) (lf 1558297154291458122) (lf 16846250203))) (node (node (node (lf 581639) (lf 3244303) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 138548666662936) (lf 102816082665643) (lf 102816082665643)) (lf 1646789) (lf 61029808136231)) (node (node (lf 10268876947) (lf 3277117) (lf 10268876947) (lf 10268876947)) (node (lf 97318524526761) (lf 139652607492186) (lf 97318524526761) (lf 97318524526761)) (lf 1679437) (lf 1126030764498567338)) (node (node (lf 102815008776339) (lf 3375481) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719529) (lf 52232775720983) (lf 13577312605488510795824)) (node (node (lf 12013887651) (lf 11275395112) (lf 12013887651) (lf 12013887651)) (lf 69823350956087) (lf 1810525) (lf 210015244632158))) (node (node (node (lf 368669) (lf 3424537) (lf 368669) (lf 368669)) (node (lf 7315234859) (lf 109963377180726) (lf 7315234859) (lf 7315234859)) (lf 127008023060679) (lf 1108013067185733798)) (node (node (lf 47832446984211) (lf 3424585) (lf 47832446984211) (lf 47832446984211)) (lf 12550824099) (lf 15906611405) (lf 139104127639757)) (node (node (lf 12684861595) (lf 3383707) (lf 12684861595) (lf 12684861595)) (lf 34638576050203) (lf 1108004270018969750) (lf 17114800375)) (node (node (lf 25841275035683) (lf 15704580202) (lf 25841275035683) (lf 25841275035683)) (lf 106115691372703) (lf 16980353181) (lf 140204310257855))) (node (node (node (lf 1433745) (lf 3162407) (lf 1433745) (lf 1433745)) (node (lf 15906218149) (lf 136351925076026) (lf 15906218149) (lf 15906218149)) (lf 99135754527527676485877768) (lf 15638257865)) (node (node (lf 7896026205551422750854) (lf 3178841) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396149973103861798) (lf 14966989007) (lf 69826438324327)) (node (node (lf 6375596055) (lf 11275378728) (lf 6375596055) (lf 6375596055)) (lf 9224227824150620029098) (lf 136903762043081) (lf 16712130793)) (node (node (lf 127005875314855) (lf 12483436602) (lf 127005875314855) (lf 127005875314855)) (lf 35738356162593) (lf 14967038111) (lf 2072769)))) (node (node (node (node (lf 73733) (lf 3514795) (lf 73733) (lf 73733)) (node (lf 8560118009301034123428) (lf 17046839422) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624729795) (lf 1777873)) (node (node (lf 1812127763) (lf 3359031) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 119861129461846) (lf 16040583343) (lf 16040583343)) (lf 120410416455883) (lf 1630362445917274154)) (node (node (lf 17044376608787) (lf 3285391) (lf 17044376608787) (lf 17044376608787)) (lf 66524816023607) (lf 8855378520966094717072) (lf 140203773452463)) (node (node (lf 12953329817) (lf 16644087928) (lf 12953329817) (lf 12953329817)) (lf 12953559197) (lf 122610379350219) (lf 2072701))) (node (node (node (lf 1630343) (lf 3358995) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 105564391079976) (lf 129205167038635) (lf 129205167038635)) (lf 56629748359235) (lf 13208364209916567142438)) (node (node (lf 1220755) (lf 3375425) (lf 1220755) (lf 1220755)) (node (lf 132504104607917) (lf 138553901154406) (lf 132504104607917) (lf 132504104607917)) (lf 7315497035) (lf 62129722712109)) (node (node (lf 837756402579759250) (lf 3473785) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297241) (lf 1540279456911376406) (lf 132507192074417)) (node (node (lf 1315075282931302404) (lf 12483354682) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 34638576148511) (lf 14832853197) (lf 1720444884026638398))) (node (node (node (lf 1417361) (lf 3162395) (lf 1417361) (lf 1417361)) (node (lf 4094009381) (lf 128655075131446) (lf 4094009381) (lf 4094009381)) (lf 127008023109831) (lf 66528037642343)) (node (node (lf 100615582834835) (lf 3162443) (lf 100615582834835) (lf 100615582834835)) (lf 12685090981) (lf 5436465223) (lf 16980484301)) (node (node (lf 14832378013) (lf 3506559) (lf 14832378013) (lf 14832378013)) (lf 1414163272302936090) (lf 66526426882121) (lf 17114783975)) (node (node (lf 56628003282983) (lf 16644104312) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866551) (lf 52232909938719) (lf 17114833137))) (node (node (node (lf 1695879) (lf 3309863) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 117660629778496) (lf 3288719399) (lf 3288719399)) (lf 128107668906183) (lf 136904835915977)) (node (node (lf 48930482233367) (lf 3277151) (lf 48930482233367) (lf 48930482233367)) (lf 135802505339063) (lf 16040714443) (lf 69826438324271)) (node (node (lf 10671579287) (lf 12483338298) (lf 10671579287) (lf 10671579287)) (lf 9224227823600260169882) (lf 2040025) (lf 16712016089)) (node (node (lf 127005875364007) (lf 13422960712) (lf 127005875364007) (lf 127005875364007)) (lf 11806208975238511067168) (lf 140202699612375) (lf 1974465))))))
set_option maxRecDepth 524288 in
private def p2477945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25941ee83db010d014e13f800501a6014c07f80fd02e625a44b1865900e620cc402884e8cb305cc32c88cf0cf6208c49b8774919f0fdc1fc8775126e208c45583588cf705cc0288969000223b45a1812916ae217a32cc27f12f2075402880030002258c4c881eb0ece21dc43c88051012219c4308775025224dc49f85db10462074476895511b214ec5a3843b09da26143db89a516920abc4cc867b0e1a1962002c05303aa03fc07e8173019201440008963000a25e406e884b109a20144048861024e2d84011801f109e21f610b88119022221a427c8670eea24dc41188ab16920fdc1fc8358901b10dc24640059312014c07f80fd02e6032417a81e103ba2644427887d133a2d144c2898913221d940288969004a007c002800112c62d540398835106e20244068861119e049c225847511a6208c455895506b20fe45a54b55968e234c4118955169e26043f487fb134a266437987b890fb03240b980fd01fe07740f0899113121be44c2887d12d2009400f800512c601cc41b880d119e1dd4225894116a711d446dc81f11b521f607f80fd168e214646c8811903a24fc3ba405383aa0324029881103c225e4428866716c121464bc80ff01fa03245a9481180a605cc1428b3f06ae075407f80fd019201444b480030002258c4c88b5512f207ac3b3887910f621f4404880d1022218441b8851025201cc06e85db16a62d843dfc65d0cda266432986570dca1c3421d89a50a761efc5adc8ef127a256a5a9c023003e085c443881d127e2d4a5aac99103aa03fc07e80c901a626244278891133a226e5a289850cde2d32448c65d0eca19c44c284570cad213e4c4899112d20094011801f000a258c10b8889103e236c37c8985168e11d4039844b106e24d446746f98eca2d6a029c173050a2cfc1ab81d501fe03f4064805300a225a4001800112c608344488129113625e437c8989109e2d5441188ed168601cc41a8809111e08cc5b08b5510462554164875313422d941898763134a2d9e37b87b896cb0cbc4c08b63855e2d7e3f989989687176c224853a909f25e414281d512d2000c4b1899103d61d9c43d880d106e01cc26d85db16c225ac4b28775059224dc18b882312aa1eec5a146f992f20a140ea80c900a625a4001800112c614cc3b480dd109a213c4288809101a2044447883710fa08cc03981eb09b61be45af8b6196a226725afc96b12ca1dd41648937062e208c4aa87b9168726941f383e5010d226e0b98285167e08341ab80ff01fa03244b48025003e00144b180d303c226244c88765113626745a18073106e20344678775089624fc40e88d908ea2d764c28b5b88ae15ac2ab4b4381a626240f089910eca08340ea80ff01fa03245a189950eea24dc49f8823103a255446c8b47130a115c5ad865b0f761c544d24b4381a6078410681d501fe03f4064898913221d943ba8937127e208c40e895511b22d1c4c2845716861b9437586590cf626625adc5d90ae2156244dc98913221d9459f835712d2009400f800512c62d144c2889b00e620dc40688cf089611d4469882312aa2d3c5a5c98116962d662ec8b329137014c02889690006226c5a78233111a2d5e402886703292d1e012801f168d226e0288969169e2d5c44d881110d606525a5c7bb16952d5e0298969004a007c15a850b08f2234c411895500a625a44c082b50dd62be45a5c7e913492246106828503aa03fc07e80c900a625a4001896310be218443188051012204441a884d10f222440398233169625e45a0890710462d5649b8b5396a21dd44ce4b5185921d7419a83129697219c10681d501fe03f40648025003e034c0f0898913222d2c4c28b51133a1dd449f881d11b22d1a5a8cb49169f0abc5a6c7f913312d2e3b2886708ae2d144ce8775126e208c4aa8b49055e2d0c4cc86e50cf619625a4c05112d206525a3c47509be11e25a2c76508ae15dc2ab4b4395f215c44d285f50ab12d06001800112c603740f584490df218e259fc05300a2000c00081270462218c48f8890967b255c4834b3b8e9a14ac29682e9167305942698068966f10e429282ed073e2cd61ce8068966715b42aa4b3184fa08c2597c8df128a232a596c62f0c5a135436e8068964f140c5934b2b8e3e140c0434b298eb21d42489c95712252c9e14f8086964b133413680689647241c590c95711012c7e1f183e1010d2c7606c80d715e92c6e17b863b16332294486c92b12192c5e3b083e30c121f6a58ac13d0b612c4e06982f89623078417b4b0f8ebe1d422e5c5cb00d12c3635886b704f213340344b0b906a20a602d880910512c26373863a9007200c0034b07895e1ad2582c00700b6200c4a2882696071eb41bb4b0192ae227a57fc9070c712bf625686030b592bee165838d06f12be61e087b895ef115c2a8444d889a12a42104af583ca079c579c00700e6201c4a3883495e320d40394aef883a1aba576c1f70cad2bae31887ab0a5d2ba6218852c95cf070c1754ae5818a14b2571cae7150e29545718323064a0c6451f8ae5144d2b9e5738a6115760c7c3ba865d0cca18ac21b8a9695cf2b8c18c831f06520cac51d8a2315cb074406282ea95c71dd432e865f0cd618ac21b8a9295c310dc56fc1d10c5d2b7652a8adb865228ea56cc0c7018a01a44f589f3063a27ea56bc029014a055409f807500d1) (ReplayFast.packedGroup 6 0x21825d3c3ff174b1cac5d289a48e571ee43f887f3133a26643958774974b1f743ef899d13321dd41578ba38cba19ac4ba8ae11309000e0018b5e974310c424e842097372d043dd4b5f930209943fe899c84cb09943a989a090231bcc3db42658fee260207ec97d07be2692001c26501a625e400180ff01fa03245cd83ad10222d7a5cfc39706f12e761688310973709940698979000603fc07e80c9102226745c3c75d0fce26942bf8b51066a1e1c5c7867512ea2e1c4c84b9988722e5e2978b9585ca18c25c9cb7712e92e4644383fb103a23125c7c65d0fce26940fb868f132226145c2844512ba243431e4b5f971a2672408c75313422ddc4ba8b5f041f008c00f82af0cda20441074b8d8eba0b2419a831096e72074443484b8ea6212a5a6c5fd095a16d2425c7e1134109964c4818d023a032442583ad16e626743ad8b4d13021fa44d2826512fa0f045bd8978971710b42944b7390960eb44c4811d01921d4c4d08b7313021f8c4d28b8b12fa0f044bc876916f52e2e3c78afa97071b840344b73931203245b0c94b134a01c63b0807084cb0d14165838d15f610441ba82e70f3209941488b4f835e092a5a6c7bf129705cc028800112c60ed41db812701ba21844a3884c912325344a5484b9312000c07e8173019201440008963112226744258991169a0bdc4bc80dd109a20244308127169e26043ad896b12ca2d445bd81ff07ae021c22f855b0a0a19d43284b4f86a20fd43f38b8a969b2d344ba8023003e227c4518823103622044ad820f04262d3c4c08b6116e626925b0cb4d16c225d25a6c68116c9212e448899d1312000c07e8173019201440008963169a25e406e87e7109621344d288051012219c4308127170625d43ad8573170d2e0e1a889890fce01444b4819507ea2e0a5a6c023003e0bdc44f882311022db44ba8b4d04252e2e2b9875b05922d4419a831103fe2e025c4c40305cd2e1e011801f066a1e1c32e8b8504262c865908954970b1fe43dc86ef13312e0e2b9833d0eb60b245a8831103e62e061f785f70aa92dfe2ec87ba96e71ee439587fb13312d86011801f041e2d3c3f48980969b198c5a648919312000c07f80fd019222444bc87690ea62ddc4d0897505922dcc3a888230f1225545b04b7d8bb215525bdc2c9065e0c425bcc81104252dde4b5801d0ea62684164833103a20b9c1d383a900d22dd621c86df0c612dce011801f1102084c5aec6670ce22d744c84b718c02156a448cb710eca264417b889f104624dc448877496e30bdc451881b12b601c45b0c9a511371eec002c5d900091be6372865280e317d4002c5690aa9000e064800301a625e40ea8b61019203f407f80050006034c03889790df21d9c4c8887d8cbe26643a9887c8df325e44ba81d501922dba038c97903aa2d84038897912ea07540f4c3ad05920cc4186407192f225d40ea8070831716f42d8407180e226443b38b6e80e325ac00e82c906622dbc0e882eb0ec60b9c4d28161168a26643438b2c800700144ba81d5019226245b886f9131200144ba80ff02e6032417882f50006267432e8b648007000c3b288911321000e32e897503aa03e4448889b031a0fd44c8865d03aa04744b5896500aa01444b48025003e000c00089630cae194c21d845708be1b944c2866b13321c443868087134a17dc0c587b907d625541a88823024e234c42f886108e2201440488e710f2144403881e891231994448489b913626021d1c3a300d11be64c4800512ea075406486f916e325e43b48b6f85920cc418946f9931200144ba80ff01fa032417a86f9133a2db63458b6496d71d6c5b4c5730f0d2d962b9875b16af0d243c346f99312009400f86f90eca1d844c889a50eea24dc49f8823103a255446c87b90c6e11d4448cb4913091be64ba89891122075437c8b4b12ca1d4c4d085690ba215542ab85f308c62d562188528969726245a4c571168f1d4c4d08851886e174429446f98df22614012801f0cae10ec428847491232d1c3b28761132226945a28890968f009400f867913221a34343898513322d143ba89a5127e17d440e88d908ea10ec2ad4b458dde1dd43dc8b41926e233e4ab8954913725ac4b2801d11362b84023489b83a20d0411148918d0e266243dc639167a24da43bc68d15c1196621b862e80a72364495893e800b075407f80fd02e60324002805301a625e432c8b608f7f1f9c4d2465992f2083432e81d512d6259433686670ce226644c889850ece195c329845108aa1b9438687110cb2021c4d2897d0f7e21dc144887b062e0f5c4c087b912aa208c45f83fb070e21f63f989a090f7259400e82d505a6006a43bc9690006258c03981eb106e213e49a887a8f7f199c4c8866d133225e43b3865d03aa194c38689a50ce2261432b84550cb225f402889690006258c03885e503d621dc40288670f7e0ed40ca4053800a0754064898900a6267442781d500a6267406481e111362642029c66711222642002c1d501920014069897900a62d82427cb5112f119ee41188aa8cb30b4432c831680a703fc07e8023003e21f400280d312f203fc07e818d02e60474064896b12ca01444b480030002258c13f805312fa049c1688861101220d442688790eea01cc0f5893709b6208c476890716862d044c689950f3619641bf8245010e17c40c5465992d6)) (q (ReplayFast.packedGroup 6 0xb1a430c75d06321e1c5a8886112ea0c9c10748618cba1d74012801f0fca1a044c28861132125a609380d3019225e45c68b51075a07545c347bf8836118a093c20f0f7e049c1d680c9076e2e344bc49638e021eda445c7970ea1049e4c4856d024e1efa442c3350f0d049e4c4875b00a2032459985570bb210ec09389850ff22664012801f0f76255441188d308ea19743378b6512e9049e3078ba680a303fc093805082071b6c034405180a2040a2acc8211115040e5a3899c80a3014410740dd927a2212028c0dd12f2262408180c916be01445b089a480a32d4419a875b0aba1e1c32e81d50046007c028897504262204411895516fa1eea06ec989020603fc06480dd076e1efa06ec7bf0eb61574011801f00a225d43fc8999055e0ffc45f88c31046206c4aa88850ab2085c337898480a31574001c68b16ad00060018173019203740698979024e01444ce80011726007c010810d10b6207c4a08859103a221c1d682c916ee25d44b181d5062e1d9c4c886670ee9258e011801f04261974338866d130a26643a989a10db2099621b862a8003000413243d98ec60f645bd40018042007c195810d10a6215c42d88231036207c4aa88c312821dd43a98001134226943ef899916ee19b44ba405181ba034c4bc80c916be0142430c861088a252e5a9890e80a303240b9800301ba034c4bc812700a1218632e81d503ee1a3c4c88985088a18f2028c051041d217e2c188098d121e1a028c051064e25d45a881d50eba2e3c2b3c57f16ad14de222853a80a3008400f810d10a6215c411881b12aa230c02843df879a2e7217ac1f70ca5000600083fe80a30144107c7fd1301014608e83fd07fe00044d287dd13422e8c1c383df12f9000602889690002258c3dd87b90bca17741418ba8824f034c4bc80c90aba158c2b08537020626744c2875d16be1ff43fc87e7130226644d287bb12aa208c45f856707fd03765a5885f00a205cc000896305ea0bc406e884d1012218409389890ed2000c0648b85075a083c18c82c90621083e1d689890ed2000c0648021003e043442d881f05922dec4a08311062e26043ba833103aa252c32e8975134a199c338820f132226144cc870d1757115c3284b85970a2e4e1968b92970b008400f810d10a6215c42d88231036207c4aa88c312822e141324ba58fee26825c2c3fd07fe0e1c5d289a09697217c2b28b4b1309217e17a80c9133a217c5afc3ad1719217e4ce805102e600044b182f505e20374426880910c2049c4c4800301922d7c42f4b818536021a42fcb810ffa1da44c0832712ea2e3442f89a50f9e2cca5c0c021003e043442b881b11862d445c6829b0ed21ff41a8898107fa0e1c4d087dd07de06245994b5f933a01440b9800112c60bd417880dd109a2024430812701921ff44ce898916c22d7c4d24b61976a2e325afc7b30aba0d443b48b51171a0a6c5c042f585ea2d7a271c4e30f6d2d662f58554967f2c044404b1f8ea626724afc9411277241442d485f8eb6009400f856d16662d5c2ab85d90cba1a3c21d87bb130a2d4c4af472b8eb62cca17ac9890006032439582f516c225e44c4885f175626843a98979063a26245da8989133a1d6c4d2893b12f1217e08e885e8ab31d6c5c287bb1322176422b855890bf217c4d2831d168e26743ad893a8c831bdc320485f863a2d1c4ce8b1f13422e8c42f4b1f8eb61f844d2893b966617643dd88f792b6206c45182f691cb10cc294485f85ee0ff4278c89f12ae22fa17ac9890e5625e4001817301920bd42788b3e906b206c49d44f193122ed44d28b47133a1d6c5ac8989168e2ed408e8bab134225e418e83f500a225a4000896307fa0ffc5d88381070e09fc4ae897d024e2074165885f10c22394402880911ee20d427880728acf0abc58f44f1931226743ad89a50aba2ccc2ec81890aae0fc421d829706fa1e6c3cc898d132a1fe424a86fd0ace266428584f0976b15743b087cf0aa92eae5d587f113392eae2ae856510a2261259fc55d063a01c44d28b47133a1d6c3f889a1167e2d6645f882312aa2d643dd4b3f823a01444b4800112c60ff41ff8381070e09fc4be8127167e0b2c430837910121e6c3cc88350aaa26344ca80730bb21bf424a87bb12b2206640c89150d412d1e2ae8565168e26125d3c4370a512c7e4ba87e58d1e2d5a395c979063a000c0b98021003e0434429885710b6208c40d881f12aa230c4a08bab174e1cac4d083ad00a225a4000896307fa0ffc1c3897d024e218440488350ea626743f289a50f761ee414184ef00e51f964b5896512d2258c58f87e509b6266415380728e571cac4bc4bb383120fc25d3c3ad10ae206c4618853104625540b98ba713422ec61d6896b12ca01444b4800112c60ff41ff838704fe25f40938861101220d403984db163e26945d6c7bb09de1ee25d5c85b103e250442b881b1186214c4118955113e2eac39589a1175a26945d7c3b705ed2eb63a987e713392e8e1c0838712fa0b2c3ca83788e572e8c4d283b70e560ffa5d1c7dd0fbe26744cc8775041e2e8a5d5c17305ea2e9c4d088571036230c429882312aa047402889690002258c1fe83ff07020e1c13f897d024e0b2c430837910121e543cc8835134a265403986fd0f712e9e42d881f1282215c40d88c310a6208c4aa8ba6975301cc0948835128e) (ReplayFast.packedGroup 6 0x30c606985610a7d24f661887b8921718fc485893d12b61ee262bc2af076a0fea62ac46109ea140c3a44c538bae17540344c5183120fba627c3d701c60c42626c31b18970ebc17b4c49838a18b25c0c03d1701311e014802d0a5931162b6852a98871d5c3b08aa6906725144194c41883a12ca61fc2af0e7530f61648c0c9877282c32e8661184a27fa5f0c099012610ec2228be09827160c6094c3985a21d4242bc93d10ad30c6618895c986f1bbc3dc4c358b7a3042619c2af07fd235e49e88d695ef15ac57b48a9919222a2618c90d0c7130be056813e985b0eb41ff4c2b8a4e045257bc76515ed30a629d8639184f24344784c258132024c4d78079091612342148466984724a44624113822627aa60fc8350ee930466058a1b182a186c6058a1b1822183c5e1807700ea26bc3fc87fd0eb62ccc50989fb0aa203245ea8c13183e19d43c38b5706320cd44f980f1076e0be400a88a904022324329896118431b943dc4c1f93fe10ec03b8075135e01e450584630dde198400b80190c7203c44858335059224f43c3895b0d161ee410183ad061d30761658c1b8f321d4260cc6750ca5305e2b287749823302c50d8c11182b2f6450f4c11940e280c30d8c0b143617743a98a170ff21ff45ea8a1313f627ac60889ff18271a244064c118ac22fbc4f9875d066a1e1c33a8bf31415303e32e866b101a27fa606c75d0ea1302e3f88b7d142d30265b08774901b0264049880c980f2574602c739125324ac4944c038eee1d42600c67704c92ffe3b0855097fb0b3c3a84bfb8d0a09925fcc43713fd2fde0e886790c5d2fd61da87b897e71bbc2228bf1903a1eda5f7c0d3063a2d7c1db8bed970a0be258ec2f9163a0bda41bc83700e52fae222853e97d319cc3154be7868627ea5f2c6710ee92f8e5ce82f8900b0cb440289ee97a301d44d780c517a12f8624289fe97bf1dfc3174bdd81920be25edc62b0c8a10825ecc7e717852f5e4f58bd5812a024c1a5858717892df62e88bc696c70c7c1958b7d13e627ac06f80c516c52f4e5c9863e97a3028c0784bcf8e6625564aa8bcd92ae248a5e5c7250d5d2f261658378978f1d4c50d4bc5818a046a5e1c753142d2f0604a809301ce0cfc08c4bbf8dce18e25dec0bf05d92eee1648750977302540498319063e0cac4f989eb01ce2ede2b7811891db039c4764bb5818a0d3a5d8c4230a59206e485881b12b61eda5d4c4570cfe15dc2454ba58aee1e1a5d1c1e10c752e861db88f7103d2e764ad88a3927a228a5c9c95b171f24f44854b8781ce0ce408c4b8591e624144534b7d812a024c18c832b16ef04644f54b65855e08525b1c095012601d44d780f301ee0ccc08d4b61885e24da5afc0d30a792d76157873496a71ba43db4b4d875a1eea402c09701260c641928804969707f432d48c783fa195a410c821118d2d262228b478dee18e259dc33505920b9a58fc097012607dc10e4b0b8dee18ea57fc0d3134b0ebc17c4113812a024c03a89af018a0bac08982cf059203da44fc89f12ae214a4ccc0b105d5201e4a38806930b2c2c039497d92ae2bfa4b4c6f710f9209e413805a92cb287c3748a12900b08940fb89f290072014401494b8f2e2d3246fc94511bd0e9605580f087470e941d144d189a2133c31548ab8e2207ec32945cd88be22aa2e5c5cd0b9523be22a865091db15bc2ab48d9885618ba45cc92b11b122ae387865091371ae4315488783aa196a43ec3b70f7121864a5863890b707541894823904623b429d401d803a267240fc3b70f7520765ad853a81f324f4477401d800225c42c3800112e200740008971069603e200ec34b003a1e1a217c95711d900763a6896b003a031459d82e904ea0baa07ec2af042d03e6064896b12ca0074062868b0d12012408b400181f2267407e80d312f22e4c000405180e60f2c41c891f11710006000805101f203f4069842f103a26044bc874d0e9626744b5801d065e1d4c4d083a105d20b9c06381d300d21b7c2ea87b0903b25e43b389910ec626943a6899d0ea6268443e881d0eea25d449b833103a2208c17388ab07020e5c4be83b506b5144e0e886870c5910be07e80d312f203e44ce80c9103e26044b58965003a1d4c4d082c916f60cbc1d083d507ae0c4c17482e7010e031c05f81ad03a6006c034842f0dbe175424e851309b1207e07e80d312f203e44ce80510ea62ddc4d08975103b1fcc430866d1331205e222863881fb262407c899d019225ac4b2801d102e25e43b482c901fa26045bd832f07aa0f5c043875313420e8417482e7018e02fc0e981cb003601a422c8ba087f3074434386cb0c5903f640b8979059226243b480f9133a014400080c90046008400f832b16ee25d45ae8775126e24fc4a08823103a207c4558955110e216c10b8213021a0fdc1fc81d511360d6c07e831690c30cac011801f0eea24fc40e888716c6085a271c4e109c5205e40b898110c22e92481c2cb0ea1218607c8b1e90970b2c1c682e6907b0d041608410902f03e44ce8325131201440648b1f1342212c3f98b49134a26644c283b70cd61dd45a289371322208c3b289551135083e481812780e6205c41e40f9824e034c4bc8051019225a44308b8d16a2083c14d82c90efe0c6407c83f5064e25d44b58965003a160c0e8804705d60b9c1138525018e09c431980690db6))) (q (q (ReplayFast.packedGroup 6 0x33ae56587f5151133a61e283c315e1339e2c28ba69353039c3b4831082e7126c471805b1352001a094c173013e04a2672c17502de042a671c011119100860088900803f1bdc55e40018042007c000810889db13b429d4ce18bca20744b14cdf91ee1ee266ec1b30491336e54683af14cd15e63b380e70af2115c2ab4cd983fa117c6674cd78116023c10b4cb38ed232ca5e0c9f313d62f045014cd58dde2a0a669ca850dd22a1a668c23d18c5333e009800f00793336020821499971b2c6624cc98daa18c2663c04108f13316339862c998713f46204cc18e0e194265fc6e915f132f63778af8997719d45414cb98bb203243954cb7882a109265aca0913a22612659c0e70aa932c63b48550995f0abc1fd4cad842e08540d281ea995707845854ca9904624da653c423037618ba652cb5b0f6d328e4108960994311146144c6787820be2630c50308c12fb633a87590ca12d16218842096570f141e18984960b04945824a07940e004c00780111169279e157894493c7075410a49df8c0e182400949db875e0e1c1fd49d7848e31524e9c0c7073e0ba24e7c9cf14760cb451149cf864a0c8c51049cb865a010410b49c7820601a44e1c4390c6126fe14c829d037126ee0fd865a936f091c36686b093671b3435749af8a0213f421049ad807e00ec2ab49a7830e03d24d1c50108cd263e4cd898e933f0ed41e08a5493371eec4c58bec932f262c5308b5314bd264e373869a931f29a440f8a5293170f043dd49878e7a1d043574983830e03ca4bfc433090925ee16687508093024c024497792e628ec18e8a2092e70c9c18d8a22836f00640db84b10d6d25be29681630a5125b6076831092cf00fc01e865a8cff19fc3c34957875e0c6c1fd494d886212bc21049478d5e09b435b4945875e0c6c0f082f709e20fea49ac65f1689006e4cd801a9267262c49a4931930624ca48fc97b126124164d1891e9203267c48248fd934e240247dc99711f923e64c388fa91e725cc47c48e1932623ca464c97711c122f64bf88c8916b263c45e43ed8ece0fb2456c78f1655099e4b788b4807325b44564027804e00e2017c967005d021e14882668093009c0244045804e0112023c027008d010e04580310085004e009808680230044043400f801e021a00dc9db003524d64e5801a9267270c00d49319376006a48fc9e3003524164ef801a9203279c00d48fd93ae006a47dc9c7003523e64d9801a91e7274c00d48e1936e006a464c9bf003522f64e7801a916b26bc00d48ad935a006a03ec07d003501ee03d801a807f00fc00d403d807a006a01cc039003500be017801a80ff01fc00d403b8076006a02dc8bd00b5001e45e800680e7240403948139202204a416c91f1059205648f8814901f247c407480b926a202a439c93510e5211e49a88469073251c41c4897928e2382447c947111d21c64a38870908b251c422488d928a22320d5c94d035502864a680a0912b253447d486d929a22b2418c957106121964ab88f884c7232413141519192054242ec8c911692106464885c907f241447e483b920a23ca3aac9330ea920e64988754851f225c1474263912a098a0d5c86d035505464328150814321040504831907e0282039c83b00e520b641c807280b720c402d482b9056016a40ac82d00b5001e40a80069027204c003480f901e001a405c80b000d2cde0168b3698ab1e646334af5806a2bd25dcc03f18a92b660148ad896c72ee45b143ed85a60fb2627c76718c12e7e19c8c4e96570b2c5cf444b8ece2eea15ac03f16550ace04782b48563023c1594195811a06520c9c08d032502d601080b4837f023c1584023804606fa06dc03301b507ae01a81ea884b00dc2254025804a1092287c0910a1d2bf63cb8afc8087007c021451181221442587c791161d099e04b8266978315ec5e047bf807e1efa1d2c03b0749119e01f846688c300fc2304465807e1192231c03f08c5012601c8048962f1e5458b451f8132147a162c09705890b0e04b82c2834302540d0404580720112023c039008d2cc61288b30964f00fc59340f1807603c2079c03b01e503d601d80f4840f00f41034201807a080207bc03b01ed0b1e04b82c6840b00f41024209807a0822101c03d04052c1e3cb8b06988313246204c9f8d161e1a64ec56316bd099e13382c699371b4c3164c99895a16b2495c4ad0e2e1aba48cc92b1231325e0ea843b0cad17363b285cc97571d945d54c958d5a16ca649c7650ea124564a68914992310d43194c8f8da61abc264862a991b060c1bc46cd8d9a1b3c0344c8b847e0dda419c83300e5322623b8479082a1092146c28d05160bda643c1af06ed20be02d8901105d32162ee853a99070a841134807900e001a636c34118d923364a388cc990306d40d9837698ff255439a4c7d96b62d7a63dc26906ed31e60f2863a98ef1d2c2aa4c758dee1eda639c75b0f0d31c62278550979b17fc3ed468f8eb61a3a5d2c43b0a121212483cbcd120d1a3e3478ba498df1a3c3c34c6d83a2212a635c891124931a621a862a98cf0dfc1bb81571619319635c873a82071b740814c638f2e1ac2630c1f7061d317e1e0835a98bb2be43dc8bed876a29521f6c1fd062d0fae0698bed18610c561f6808107d50c3618a874d06190bd63b382f498b7179c3dd4c59979e2be2463c767118d) (ReplayFast.packedGroup 6 0x2f8429e8b6313fe026404b80f91076256c4a088050cd6284c3db86e50e921b645e3480588ce282c04a80930eea0c644028bc513d5044e0898b7d0a51044e3138467141619e44f7865d0a662df45f0853d107625043ba8319065a044a5fcc7670ea12dde18c832d16ed2f8604c80950bb218825b1c4671416203633b880c92fb0c6408c880513d5119e2998467169e2d8c49b8bf917c225f44ff4be1885e14da4bec6350a663094342843714262f84377897c97f31ecc2998099012a01d403c8bf896c71ecc2998099012a01d403c8b6317f3157c4ff8d2f0c1630443104b63969e14cc23387750ea6286c5b189fb0fea284c3778c29088a2fe45f044678c6a026404980790cba199423389fe969f02542ec809916fa1882246c78d00be01843d885b1072e2b5a245c0c50a55119e245846709192bee1e6832f00c638ac0aa815b15f60dd4208879905222d3c1734e2b865e0ba2714c2cb05922954713c38714a538961cb8e2385960dda710c96110420fea6e2c3131b8a0c4267bc3af12ae33dc1ac4e1985d60b9c0b08e189c3f0b2c1738e1d87260e540344e1b859a0bac173862d0c5e058426a8e1984f201a2490c1271241385e16b82d9123d34f61408d3c9c2b1a045ab4e138ac23282708c56d0a51383e26b816500d138362d685af0f3605ec0a9813e9c1714bc31482ec9c1319f4703c1f50ca538164f98011001e004c48f4e03830e03c2700c5bd1b0d24765458a7918962992364c05b123a1b22443c3c115f20bdc37288869bff02fc06381409b1336242d848f393d60044009800f11e537f66fe82f705f207840698a2e9bfb2c445504b35855a2612004c009166935f60048d7c9a8700246a14d5d801235725c1c009170536160048d849a73002469c4d6f801235ba59cc009167133660048cd8999f002466749c78012271a4dbc009136d275e00489d680fb002403e49b3801226ca03dc00900f500ee004803a80ff002403f403d801200f24d6c009135900fe004803e92cf00244b34c538012314a081c009020531560048c548d9b002436643a380120e8a2e5c0090b952c960048b24965b00245964069801201a2586c009161937ee063852e9bf317743db4df7899212c26fac157027d37ce13482489be31d3c1744def82b205026b2c4e11ac937b63b3865a9bd71d7c32d4de98eca196a6f3c53f09d614f26f2c3370619364e3cc87191b25378e0bf80f29bc317745a94ddf8cfa0bd26eec0c9062d376e06885df0a7937460208dd09bb303bc18b4dd78bca258a6d6c203053a36b242dc0c910b537562ee853c9ba7138c2884dd1887e11d26e7c5dd0f7537362d68dcb8a0a1aba6e4c16f02e21eea6e3cc270a7d371614d82029b8722444604dc1833218826dfc6e70e6936f6144827f07f536ee339862e9b730e5c1764db7888a0784377890a822b032408a425984b20fea6dac56f0a5936ce33e86529b6309141bf4daf89d618e26d6c2950d6136ae14f83f09b531794220853a822b063408a4da78dd21ee26d2c6810f0d368e3dd8bad041d3686084889f05f51bf637e88329b3f0f2417c81770f7536761e48d9b819e0be25b0cb610a7d366620b84989b2f22a417d48b796020bea1c5c815116e0e2a5f8c6050b592f7e2228c3095d70e84176402d871a0dda015c3ff029a0fea014cd97120100362f28bf0801707cc1ea830c80130034005800917be2404016802900561d4c57589049b2f1d4c4824d95878e0a343dc4d93848a1ac26c8c18903060dea6c7c08308c536363bf86209b170abc4ab4c47888a2efa5efcc47005a00ac5ef4d8989fa16ca6c3c5690a55361636a86d300d1360e06282e89b0314fc6bfcc270c7935f61d383a900d135ee09a85b29af3147424544678836119a6bbc37904d60dfa6bac38713cd35ce0e8862c9ae30abc336873887130e240c884009adf074436a86d305ce0bac0b080689adb0cd41874d6b8ada15426b4c9070e69359e0bf80f09acb05e45784d6385f20a2417d4d61887a14fa59cc52b167214b259ac9d31669357e312862709b1357600880130075356e2ab85010f7d35662b28561154d355e21c8be89aab0244045847913f9354e2f087b69aa317442de8ab497e31bcc2208bf09a9f042c42088f49a9b020c0794d4b8b7a14aa107c20f0bd1352620f84fb08c1351e5c788169a8b1edc5a986ef1571350e2fb85f3199d3506048808f0e7134fe1e18d3d8dea1ee25c1c6df170534ee2e8852a970f067c2ba8b869a73174421b82650a621b7c37080c300d134de65187ba9a6b13ac23b4d338ae22142698c57d1a5f16f45d34cfb85a633ea696c8710ce2008c4e5428385060a2c10a4d2b8cea18b2694c1db0c75349e21e853a9a4b10dc691c56b0a5134862b7852a9a03171c2954cef8f1633ba404cd01032516362c688089a3f13242d94d1d9122228268dc4370a591b1e15586c70e69346621788d29a2f1d643ae8a5c98e715b433a8c728cff163433f4d15876a1eea689c4fb0965340e68185ac9a231b2c3154d0f900e33a2476c76911d9343633986d90c59342e28686bd0e65342616987509a0f010423a4d05830602ba681c1830b653406416886a99ff07fc32d4cfd8192042267dc1f9061d33e61ad8cf790da230265bc477196e11e267ac1e1157533ce33b8baa99e321b41af4cef8da21ec2676c6d10c61)) (q (ReplayFast.packedGroup 6 0x1cc6062852e8e0b091c358460b83de0c3a133c0a90b6106de067810a81f72484382409985f62cfc109409581da02ba049c2c91ad901d63cd8e2280c3107c231405f8b061f9202ec05d13fe2d3c6098a1680bb017450d8bc312ca017450d89fb036e27dc1c38c35013202542bf87e70ff2188450f8a130bb20ed403a8a031c223114211809313e6262c4ad89611146235c410805f13b62f5c17c83fd019203fc07d8557087611d4398847080bf0fd402f806115b1024e03a81b713ee27ec3f38a1f076a025461a80990afe18842ec87f91426259402e8a1b070e0bc43058bc113de024c1578d3707f501d60db89f713f61f9c50f83b5012a30d404c857f0c4217643fc8a1312ca017450d83870f76258441080750c1627bc157826707f5182e2bf8079867a327a03ac1b713ee27ec3f38a1f076a025461a80990afe18842ec87bb12b6228c03c80750a66182c6a589f307ea017c0308bd515b212344f54965836e27dc61a8099012a259450f8b4f142e15fc3fc875b0eb21d743108a131406282c4f985d918761bbc4c58d4712b5259602e8bd9143506de02e8a1b036e3052270c581178906de4fd8b4f142e06dc133c09317ad06de04a8c3501322d3c50b857f0c4217643fc8a130f6606dc4fd807500f22f5c1338a030c161e6c3db895b114613843a88759141630ec6a34267812a30d404c8b4f142e15fc31085d9036e27ec23487b712ba24a44b28c35188a1d6c70887f90afe017402f807900c20b2c05f8bd10ea2155c3cc87bf08361b8c13381cb1a5525963ad87f9142615fc02e8a1b169a1e6450786bb066a1e1c32e8735055e1a2c4f741b780ba286c0db87950f32287c50786e914261fe45e141b7836e283c5a78a170fce1fe44b241b7836e1fe450b8b4f80ba2f1a5a6c769187116262ee853689c30b442c441b793f60fd402e8a1b182a284c3728c3500ba026404a807500f21ecc3778801141615fc3ac8621036e182c6a585290ea2029c21884e0836f025461a80990c4217ac0db875093f7017450d89fb0ffa2f0a0dbc799186a01e403081b705b214a42188266966b0cfc3c34b1f8f322f22581c31f05f92bb61538b34812f17d43104093812e024c18c832713de0744345822695af1bd44d5c3c70f7113be06885e70a7913b627784ec92d704f4456c79b0b6121360e582ec901b19bc07ec041064e03f2270c2d704cd01de27084ef0e65017604c809518161fc43f987e1142e01742ec862100ee15a450140898dd22fd203bc7f1142e1f843f9805d143e01dc03a80790bba02245034805895e16b22e0c67915d902263c680951816026402e85d90c4215743fb89fb143e284c2c085b10ad227ac08e85ad100a24e449b886d119e2c0404486d119de12bc1c085c10dca1ed4358822906ce0d744fb45c193d60cac5018a1f00ee01d403c8bf513ee0d9409e836701e6099c358872507da16264f9848d876e2c4a044c78d0b5a16c403b805f00f201845078c4109661ba429780190f72123456b824b075a0b2c581405d8fee27ec50f8c0b142602241d683b7076a27cc4fb805d16a61624507405d981601742c4c39719dd01764ae892905a21e3c50f8a1300ee01d402f805d141e1ba41cb8e25115a092c00a81cb02820b9c2e083310f6227bc35c866d16b9022650f87f713f6284c04b809300ee017c03c880d13d61eec4ad8b8f106a022418c831f065227cc4f781d1044e2c7c16482e7043a197450587250f4e1eb41cb81d519ba2c2c3588a0e8113213450180890aba16243ba866b13fd21362ba80c51a7520363fb89fb0656203450185690f76256c41a8c0f1a66305c4ff480d8fee27ec04485631736201619587750cd615f44ff425d84ba0fea233c31704320c42144c18f07f9046609e837c8227157c65040db827a16ca06bc6611c25035664082008113119c50580890abe20344ff408988ce282c5b189ff02260324402865d0cf227bc1448775128220ec0448b4f1a4d0226402865d022603242338a0b0cf227bc1448775126e2d3c402865d022603242338a0b0cf227bc1448775127e2dcc06b867314262d8c4ff88cf0112213c50589f30ece03244d5896b023227ac06680411016213465682af13f62d345bd408996c627fc2338a0b100a19cc509897d119e197408980c90cf227bc1448775127e2dcc06b89f31356022406a80db023227ac0688041106e213615281d70429046604a80930666046206ac0c9135602540498089019a03544f5883702321bd419c87bd077227ea06dc1130192119c50588050cf227bc14489ab12d6201c42680da851302540498b7681b72d8c4ff8467141620143398a1312fa233c06b867913de197408989ab01121dd449f894316e6208406d80d1008220dc37a82a50f7a0a2410a40db93e6032404a809313d6036c08c817502da0ce461989fa81af119c50588050ce6284c33c89ef0cba044c0648b6313fe26ac04a8093011225ac06980d901ae0c8c4f58775023224dc4678b01085e2f845a78d2712fa2df45794be1864607645d78be696fb0f1c37a87bc92fb10bc6d4480596c627fc2338a0b02260324402897d126e233c3a98a1b16fa18ac31684310396099c05f852b1a0230425bec75314361b4436c8a0f14262df45f08b5292fb1d4c3ba8a1b0cd619c450989ef0db235ca402c095012625f2089cb7d0226) (q (ReplayFast.packedGroup 6 0x1a43258e651dae09ec15e86909dcf0af413d4ee58ed61d42771c2d70f361f263e487509dc30e6c0344edf8ea6008276ec7650aad3b6e6ab86209db31d4c61249b380d2129c4d94d2f9c3a34ba76bc29b07e13b5628f862109663832769c11b193e01224dbc799136d20163cb88049da307441a082ee9d9f24544844ecd8bee17cc752c0111d4936e61658db89d97362462085b29cfb39f417644c78e121c2c61a4427884e121c26384209cf701a473b8e7a9d9315f43044eb98e2a3ae2763c751059a0b3c01f4eab83e23aaa762c6510cb619e41004ec3859e0b347544ec18ade122a75fc56f1b6a031429584d318a635f475ec1cd05dd3aee5ff855508be039461a4eb98f221f6a6dac0c51b693ade33c8652960b04845824eb5865232ba304c6771c25181e30486070f9e1f2c5bb86090c0e3ad40ff8eb705a63aa432d4eb783fe0c5c740854f13753ad616a800f03fe365a184c3090cb53ace169807a9a5715ac6954eb1808e0872757c1f3062d3ab630a860f0a511f466ec8e8107ca1f4474c865a9b671c346d94ea988ba00fa740cdd9062e365c7408ea9007537661f38dd89d5719e432b4ea188be0f5c1ea8ea09d53117432d4ea7879a0de2752c00f002623f2154c50503120a7c008425984b20aa410b4ea387ae2d3c164832f07aa30d41894ea180223a6274fc7190e2e30d274ec87310553a6e1648331189d3a6622e845f001e00fa499c013001e00444994cdd85920cc473c45078d76337224ec49d0a0e133c2104e978cda291a5e6c79317990896112822304de0b1a74ac2c9066230ca749ce2f1d1a3a4603484390a513a36032815b1d193a3e1d5806502ba0594746c51f0c41257e19680410eea257c0844b79865a01045bc42c584de0b12745c78908953a261618bb89d0f1604742ce2f0a553a0e0e582ea9d031c7438f8c349cff074c70c86309bc717c46f14e7d859e0b3447e46fd8dfe1bf219cc33907bd044e37b81129cf703041744e7983ee1d9c18947478e8e1d0413d4e77873e0e740344e758b6216b409a84a700d135ae3ad8d6a99171e641cc8c8a9ce70cc41648e189ce339c4513831f144539c6195832514a939be135824c9cdb1bdc40d8b0a9cd70d6411486b098c3194c63086569cd3072c318424384860042733c32f13a539960fe81ef0d210e461c8838f00d1398e33b88ee9cc30e6c1cc80689cbf124c4c249c39706270a130c2e7176a0bb212fc4450bba2a4212ec26104b9096612f82589cbb0c6c0ec8bae9cb708ec1bb4e5986320baa707c7090e16003a02ec05d1c1d386602e8e189c3f017470f4e1b80ba386a6bec05d1af9350e02e8d42970701745c14d8580ba361269cc05d1a7135be02e8d6e9673017459c4cd980ba33624e3c05d138d26de02e89b693af01744eb49b380ba26ca008c05d0021003e02e800e802701740094c5380ba314a081c05d0205315602e8c548d9b017436643a380ba0e8a2e5c05d0b952cde02e8b36856b017415a4b2580ba2c92596c05d1659011602e8044808f01740234b2780ba2c9a034c05d00d12c3602e8b0c9bdf0df41bb81811bdd395e55a8dcf15a9395602e85c90b8a01a20afc0c502be14aa729c32b0ac61dd25f5c55f17d5002619980c5001139463c4878d156d393e13b82ec8043017400980209c9b1e5c35749df80ba277c3048607001d277e02e86090c0e00444ef89009c97017462986e29c9301740e88d730c5e135470c4e47959e0edc5434e45876e0be249ec6ef0cc224f2721cbbf16320be270ec05d1c39002602e8d8305d60024720c2751c7f05941d54e3d84f209dc1774ce380ba004c6714c1580ba1d9c1898657182a194a71dc159187138e62aa8e37814603c2646c189191938d63a68e338cae1944718c29d040138be02e85cf0ba601a23dec3b70f7938b635a86af05320922712c05d0022003c00988bc963b0ebc18f8b1c9c470a5c1244e1380ba10dc5d3862b0c5e25bc26b827700d136963ac8da49c130784334863c984f11142b08be7184e15026f9c4fb083e12c26f5c0190956092a6f1c05d094e01a42e1812f0b61365e07683169adb07144df4d67810202142308d65802e03ca6aec71f0fb530e60bf8c388e871d0c3104d5782b606826a3c6730ca534de33b86529a5f04d41be4d2b88a61542693c0eb00f533764948734999f07fc3294cb583f606e261dc4cb096530e6054813e986b01740078d5c986707cc1874c2580ba0044009800f120930560c28b2698270a7456c4c1181de155256cc05d15b1123618e848c92db0b544b64c0f80ba055403441138cca044a06bc6e701ad26464c88cb498171b6c6ab49cb8ce2272a5f3c661188d2f863888e0897b302446b2467f8eb219fa4b6c76912d92f5e3c78e2492571e5c4954bd58e2a37aa005c33700152f462b48d3a978f0a5466e406189f601825e1c1af1be52f060548d6697370174008800f002623825c0c05d0022003c009893091df23bc5bb4b7d8152378a5bbc05d001e004c008896696c729340fb8abc969f01745c04ad98022333a50fc3c105ed286e21b8630942f1e243a84a1385ae1d42507c6791ae5039e164876901ce0ccc1894a0b8f221d42501c7610ea127fe1c38d8a93f710c429749f7818a27ce1a382ea93df1d7c3ca87508df3075437c49eb9b2e24424b2c6750eb21e1a490c3970f61) (ReplayFast.packedGroup 6 0x1a411c82b704f53d86164833105cd3d5e3028eb1887239da617c157185d0aee743834e80170cdc00781f300160aec06f8eb097e31f2c3cb85f11ec216c23e5c797095a17b42d647c78be23702302c8010c071e4c30287b10f963d943018157185e1d443e38f568c071e4c2d885b30c0631023e5c7930c0a1ec47ba87cb17e239327bac7930c0a1ec47abc5ad17e313246be46059eae18147b2879317e216c42648f470f8a3d5c3c9873e9ecb18140418793188216b27abc7930c4e036c21c84370bde16c43e48d4b1c0216047ab8afd1eca3d7600781331eba01a27abc7930bde1f247ab874d0ebe1d8c3f782eb06323dd453c8abf15522a6c5458a651ee628da7bac75314ee2a6455e8aa71512298c51a8f73888a0ebc1f54f659eca309243dc44510f53dc6222893f1edf243470443bf86b60d7c1d783bd077e08bc4c089c115e53db6031813300fa09224ddca77149a2af45658a891aea298a4b3cb771376259a051c0a300753d2e3cb8f6b094e3d3463182391e953dae35782990d693da67b486ef14c2262c53a4f6994e2262c52e4f6783da06e27b2c71b1e9a01f27b1c1c103713d8604087251e8d3d7e04087249ebb1c6c11c8c629d670b547594eb98ebe3ae27abc7db1eae16b27adc1cd05cd3d662f585509eaf13fc6204f558e9e071c0dc826b05d93d4e3a58967137638342f885ed00213d4653483b714a53d3e2ab80a313593d361218c629e8f04bc09c8f4700d13d2e0348249017a01f27a4c5ad1e7a16ca7a3ccd100f53d163e482ec9e872aa455f853715353d061d78a649e7f0c44187803b03f230d2680c78d1d96340479ec1830f913cee515855f14513ce63b485569e6f0f045314f3594f20f045324f3394f22afc5638a650dee2be2798c5af0c4205ec76f4f2f8ad22d62796c5af1872119a781ca79076a2a2a77cca73076a2a1209fc00f027d2b0e56186ef0dd22ae2561cabb0dee2b0a77bc7650aa1388e1688bf89a3f08fc35a4c998eca1d4416c82d71359300e5e085528f9b0b2c3e647d998c61ad425687248faf3b6448047d594be1aec530473f8ea225ec167807a87e71d8c5dd436b8e9a0b3416789ac86d3058c0b282ec81b716f406d436586623c621b1cac715362aa455f8be715990c5673b8ed0857b0ccc78c40db857a0c543cb83f30c4e3be41b184311e060e641b280db00fe1f3c34186750e4a318c1b48c0286cb0e643cb8ef9162a39d42d8807f047e0d941b58c6304f6306c39f86430e490e663cb83990fb21f5c63183690ea10e663cb8e750b6208fc1b58c630faa306a1b1ccef07320e6c1b1806909921ad23e6ce1d05d90fce78183150f2e3be431384390f9a0fca3e7c00f00511f367818315057a189c21c87cf0f2e3be42d88c99027e018c7118c630f9a0fce1f78eef07e532663cb8c99001d0c5618a879b1dee1ec41b283990736347c0344ef7857a0c543cd83ad0cba10c47658ef7027a0dac3a887d700521a0c33a868b0eba23f648f88fd11f6006c46488e11e163cae5c98b669e4f1e6c606c2d1181935a615786e70d7635a206dc00f09fa1e6c06d4ef78f362c5478d85ac9de739dc5dec2cf17793bbe1648eee90c32b1454c8abd149a2a9c51a86f7088a01044304b89952a292455c8aa31de628c2201cac714ca2afc6558a4e862b3c9c77b8b8907e6021462083150c4e100c20282e705de1d3c3e485b297130c5431382c9065e2e22794cc390b5d3c9e3c984391d963bdc3e483150c4e39dc20282ee9e4339dc1764315862a3bdc79083ef057a10c403e80bf0c2a14aa789c44512793bce2228d06862b3bdc79083ef010a310415e829b053e0c541d6865d0b5a16bc3a7874b0f1a1f242958431086e1574789807d01520c4c18c8e0108fa196c4b887750ea624dc5638ef315a925c65698ac515322a9c55e8b67088a2e4c5a34001800225c2792cac90d762b3a790c7cf1e413bde0418c411ded3c8e5428b6715053c863c98f210b6216b40c08c4107d302141f44f218f260af43b18f1f8ea216c42d680ad1e353c762b689ac9e37310420e807e9e330b241754f178ad23c5a76fc5af0f9214aa612cedf18493c5e3b485550aa230d40768459007d11f623e8f149e07020c7814f1588361182789cc450b0e1e1418980a901e53c4656386f7157d3c3e1a382e89e1b003c00d4f0b83c22c223e4c0a50f91383670686209e13019403383aa9e0b071c13d42bd857a3c0c3138f049e0f2a6c5638abf15522b3451b8c2714c93c165a78011052e0b340dc4c2781a6309a2a2c54508c13c0e0c481810b6216bc3cb8c409e03005477a852b0f923b2a77fc2d705363bf612081b89df70f841f180109de73bcc55f4ef9853e0a5c3584ef7831206042d74ef58e9e06e23e4c155027d0af604182bd010a1f241f982d307de189c21c8eee9de7233c5b347c9857a021404187930f920b4c3f783e89de335f43d84eef9cee362619782e686db2b545638e6d157d0c2e3a98ad2857b02143cd82d7057a36241b686270d0e19cc1854eed8686360a771cad30ea62b5200fc01f1589044e54d8aa902262b1a15ec2d70f36021415e8d8906da2ca4313868b1dc61d42614c6f718513bae5678abb1cda2b0a774cabb088a2a5a771c75d040e06e2185c1b9040e0c2c3a842bd9dc60b5c3cd80830c4e362421b843906da0d9409a87510372))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c34286870e5219747728753157e293c54d8a3705c20cb460b42e1928224ec49b88cf127e243445c80b105c228344ea8a95154629245c48a311bae1114020882308ee13046e988e7065a04240bb88330e0618e2170c937119e24fc4868939122a0b2c37b8b0b16ce1a840ea83ad04520c3417083769f1712a40094f89957a2d1c5624f87933e336a4b4ca7314f629c4534896914a53d067a08a789f0b00fc01d85529f0709ac35a4f8187220dea7bfc76917753df62bf84f70c413dee1a282e681271d740494f798a0a1c8a7bbc7971ed53d163a7833105d137d66fa8f448e8b1d143104cff8ece33fa302c6050f6d3ca63dd8efd16a61df2005c43100153c1e53183b715112b7656e8f01863e0c8c51f4efd950a207c52f4ed59a060adc7b58012980f301c3db402985ae00a272dcac30f6d391e5a986e918fd383616b892b03f600426a6c23b037131ee56686e915a91df67238a6081b72a0c1db8a5c8053091c1bf400b80161e6c06d82cb0052134c2938e551c3a31ec3e6402980161e6c01482cb0c4e10e43a8877d1c3d00a600580290a4a35326bac2cb071a3bb26a6c62708721f32617ce5b00d100a606d800b0f36248429580bf018e0b2c3cd84391c3a01a41bb823b00511f1e3e385ac984f00440fc892a9263256c5c7836292573bf400848f79c9a23867b587248fbb1cfc079478592562b5209fc1ff061d002e005878d0b8e04fa005c5bd00151dee1e088f715f116a67a48ecb1882020c3e4400b80161ff400586890cea1a0c31387dd01b616a44708bcb0ef61d3c6ba877b0e961a2433a852b0916031c3c289310c0217f471b84630aad1e16341868908721e1427bc51f010613dc76f4785887214ac0638069017e122c3bd874f0cea1a0c344868b0c4e197470685d90be21e047838c2705ce24ac4cf899b070209ac56188fd12ba3c0449481d51dd61e1473686bb148e2d745414785950a297c55c89e714911dee3138ecb1a063d243bd8c2f0a561e141774bcb8f2e3dac15b8bca91c3036c00586270d0619d434485a90d162384620808309fa13cc76a8d4d1aeb14943c282ea9a9b14ac2458eda925729ec5608acf14a22a346ba8a668ef73b2c3a887c90ef614aa470c7970eee2ff44bd88e08b532e343ae82c9066a3c643a88525018a02fc3cb85a90e7e24ac07945a98f2e16a40308c410aa23532498cf290aa91f7600587dd0cea24c23eec7dd001524c600587e91261309e5358a71184e29d2498c00b0f261d5c3a8868b0d0624c2613ca6d144a294c6138a7292630fcc5fe82cd11c3232445e801b123e24c44708d7512093dd67798f21059a24027b7c36b1e413db63778bf49ed331347b788a4989b07846264f65859e2402005c5bd0015328e6518bf49eaf32b402081928f8f151c3a846038bd616b209fc7b1087235f2005c00b08721e34778400b8c061974005813f0ce61a1c3e38ee31e763b8c7a9c7531e97100c5c98f329e7729dc5628a4d157a298c37b8cab17262be23e3c00b0f8e24ac301813f0016197431386850ce610e47778ee312e238043a98a8b157e2aa454d8ac7146e394c37b887a9e3f3cec6ac8563151d3c6e53583b514f938062c0848a8c0b1eec3028ef8984b2b6461a830c8c0b1bdc612413f8f8e002c3018605125604fa4cbc50108c524ae70085eb0ad21f2476f8ecb188213ec3a5855088fb1aec39a413f886e197409f86791dc637343eb413f886e1a4421c88010c4e197409f8a77158a2b445698acb14c61ba435d8c591de6265c28489010bda0b340088c4108fa3c8459b89bf1ea63d2209fcee30ea6265c5548a9b0bb2157c09f8b411255265e21c8ef3132e2cdc76ac74d0e9e0b3478f49979cee3b7c76a84f31e361884166840f05cd04fe4cb813f14e53c4e05882ec9b9b1d4c5668abf15522a6c79a8f12983f307c4ad46058c4e10e4777860496e302a401d492d91b624b2430c1f915b11f1e3e387ff0f8e1a1c33986030016020c620873f0d0a118c7078b710c4e2184681874f1b9a17c42d74dcd8102081c09c807b037239bc1304cdb99b629ea430c0810ce61a1c0418c411c1e1cfc06d8d030e9e0c5c101801506220c640ea842310c125c653b8dcd12e1218633986870d0a1d142f8865d1c1a15742c08ee310c21dd449f88b9121a2e245858f378ea62afa707c74b1a0537361da8a88984b29c41da8a828e7f061c39f47c78016181431380831882340c3a784370872147c59b87c697e30edc534492b8ea61dd4527832314c91f5e53b8f3712e11cfe0bf85ae8e7b3da43db413f96a629d2053c0110fad002e0058627014e0adc3cb873d18c63d3409f85b10c2a14ac7a587ce827f3db44e38239027d1cf63858e0f1849029e21c800b0f2e17c42d8873d1e8d002e3018627001610e4053873f10021e5c3a68ef31ec91cfe49588010f2e1d443218f4d1de600a2053c00b08721e5c2f885b11e8e190c39f400b8c06002c7ab8627086e1a4421c82b710022fc43cb8dcd0b6217ac3b58751014e17ac3b587971ecb25ec0144dcd8f920c5215bc7971b99029e053800f0a56185c15b4de581863a1a6e6c4ad1b990ae611c82b904f5002e301862701b610dc7b2860508721a443e58bf1001637941698e65048606e26f2c03b007a37927b2c7970895372e3cb84ad1b95335666a8a86856f1e5c7b585ab02ce) (ReplayFast.packedGroup 6 0x2fd415784678a0e2572003c0bb0f1a180c5688797158a1f3c56586bb0f361d2c3a781190cba163c3488f9b03a218c400383311ec20d945cb8e7318ae0e7c02e84cd0b5e30e43e483d708cd001e54c8abd158a1bdc53b89dd133a1d2c3eb8a6315f231644ad89590a1614345c789151f1218ec63c869d0d3610ec21f81d50452123c24c855b1dea1084471803b0136001a3e7c0bb0f36180c3c687970e961d3c08c865d0d0e1a143e78971065e315c4e98e5510f614bc03489c7018a072c6e289011872128c5a285af0a9e1f724b8cabd0f2e2b1437b879b14ee2a244b88bf512b62e3c7c4843b0bd623f62b48cb08f9f1f3c568460381761e343cd87970e9e046430188fd1cfe1a341a081d118ae18c417582e70dc601740b084cd1b9a14a4784895b171e1d4c2b483629e131e6c3cb874b0e9e3e9c72d83ad0bb23cb26e6c5290ad2373273fcf9f11fb180c05d878d0f361e5c3a781190cba1a1c3a98f531e220cbc47e8c571caa14a4297855d018a3e426d6cea30621315e0338e7e91fb1e5c3cd878d1ea60cbc3a5874f126e233c3db87b90bb20eb45bd830f13a6040c61c863103a6072c72a8069040621ec2d784a300f9180e05d878d0f361e5c08c865d11fa2b0c7cf868d03a218c435c8b970c06256c4ae8b8f106a24a43a98abf158e2a2c5668a9b14ca2efc399831f08d61dd25cbce731e123d824b4c3290656288247ec0bb0232197434388fd0c621b747c0810291fb1e343cd879703a61d4c72a8abf158e3c0c5458a4f0a522d9c19488f78aba307a43dc0bf0a5d099e0638b8281bf0b9429740bb8176046406f826703a218c206fc0df1f3d1f6653a8af914c1180e62e896884cf2e0c3708f80822724644ae40df81761b6408c85c7172e1ec205dcee30232180c6d680bb05920cc47d240bb8c06044c43d8a7715a223f45658a4d04ce258441080bb06320cbc544838718ad02ee13389611042180c43d88fd022629dc1648a4d1b5a2b2c08c84eb11ee18c40e981cb1c5a24042538069017604cc17480af07020e7c06f8a89146a0abc1da832707f5099e3018dad10f623f40898a7705922af456586ef02321ee45fa87b7075a2a242ec832f09d623dc31887d903a6072c1868e5504ce24026d6c60310f62af447e8acb0dde2b440898ac50d763eac3468a9903a20b24198836505ce0e046d68909112224543d1869b0b6e123c7a44dad97ce3dfc553460390f623f45658113023219746d6868d03a2180c66486311f023612301ca77157a1bbc5318af912b224545688ac50fae1aec34d848f0b7a180a6d6c87b14c62af447e8acb0dde19740898a7715f2256c5c78ba3149921ee08988fd023219746d687531f561a340e883651536031451b887b182e0cac5458eef0b8a3d247d6c4cd0c6121ee7bf887a9f5723f47cf4fa98b0a2b927d2c1d11ade18c27cec0df007536b647e8113023219743a98abf14f22b3453286ef15f2256c5c788350c760784527868d1b9a2a6c6da8a37064a305a275c6250da6386203bc07709d6249c5c78b468fb336b47d281f90fb121ee55f8a9b159a2aa4377887a91fb046447e86cb0c62074c08981cb1c5a129c0348f81818e3e727a5c12711d63d2a0bbc1771f013e960d98dac9f0305c40854f4b88ea11dc260851091fb23f47714f3b8abe03444af4e758322261247ec1130d0a1a1c32e88fd157e2b445638a9b1e961bdc7bf8aa9102e157c486893f1f2236462de8e0097132d0460b48fd82261a1434381190cba1f3c1648753157a2b1454c86f71efe25c4553832f102e24344ae87b70bb216f44e9818b0a5e16b408180bf17111f3e3a98f3a8233188c0054113822604646c286d50da63e9409a88010722395473a85b30d5a12b42578f8106fa36441e782d70f9d11363dd87b70efa1bbc06d41199f4a044c312811910020cbc42541199f4a044c31286230cba3ea434688010596046437184cd09ae3eaa08cc38d059609b41c78119075a0f441e782071a9a23f422680129f533e947d486909f5714a43a887c70ed53ea663688009f4f2b0c3dc438f871e09b41bb4f9b8bb22b2c5698ac516a6256c5c78f9a9f4b1d040894ea785a23a9a783cf0715a53e8e72a85b09f432a6c2228aa88b970f741ed80108227044c00585cb0c61046616c81188b9724840e985ca9c9b38741bc48f7895e1084726850311ed044e089800b0c6207447cfcd310d213e7672a852e9f372af454c8acb158a2f9c2f58aa69f3316c42d68135094601a279bcac7177e2b32226c44d00fd102e1c78c811a990b8620586208227044c79b82e10d0e002c7cd8f99004204ec0c481870c0200a410182cb17923e743184f999f36044c79b868700160b2c31881cb04063e640c481870c0232347cec2df061a3b9273dc3431cf5008600780209f37044c005863103a63e5a7cccf3705c23b627cbce551ce93e4e0088013001e24cc2af88f89c2f0b4470b4f378e16091463142e1895a1c2472641139dc60b842ec86850cba3e4c7cb85d91e6e1d4c0894f97957a2a645628aa70dee206e40d88169f2b16f42944f938bd60b827c8c7750ea6293c1968a369f1f074c3e64f8d83a618c26e9cd771ca90ace419889905652c5613a8e5485c3002c2de818b162a16b4294852f0276123c2ae85810ad203cc5c482e11dc52e2631881d30396303c251890085c3)) (q (ReplayFast.packedGroup 6 0x34c513496b92d6090411b8f7d00f9408670e8f52a03f406c31584cd00d13b3e767869aa03b1984802501b8c5e09dc3155019958621f24cac1d305d926164ca89d5141a261280bc4d70dc5405601f803b0ab530961f78c24a027078451f4c4d94f231345454f539ea60df2795c3b71e5540463cd8902a01f03bc61a500d83aa337a5f8c2f918ce2fc27f3c34d1fcd402e02390098d160d241045007869a327a5a8cb51169e2e32112cad9044931be19e8c6e9fcb3f9455d8a470cde2a4a61dc5b5187616c2619c2d107b630ca802cf2b168d400e25685b29e4b3c9456050018db631a2483c6e7120d3ffe03280630dc53db616581cb1ed9146603181d31659121e28c84869c8f0abc7234f25951a2b545678ac914ce29447928f3b120f198c785890716b93ff634583491c913fee1658e1d1c3e0ba40e980c100d13fe63698d2e9fef18c4005862c9feb35dc1254447888e18e27f9c2a70e693d9601b8033006a3602149c68b1ae5088e0e8868d0c5e386c724842b1ec908260e88e1b044e088c14982089fdf04a462f4fc1859a01f27cccb5f170a2bfa301c6031551024e0ea809291f3003c009801111f133863f58aca992b1e5c64a45078dd2141a20ec41d19c134062e38d0092bf15944af4b798ce22de25bbc76516ed34e633b8d389efb1e6c7cc4f0b8cc63c2a75fc3471d7d3cee3948fc096971d9c5a54d9785aa365a57dc39515f53ca62de8f7c992b32540344ed38f663ca2670c41b16891f463a587d08893112467042b3811e0aca75dc6711e75102e16b840a9a0334047f7495f8ce2257a5bcc56516f13a363b28eba9d031d8c7404dd382c63a322c6c58d1da537463348dd09a73161469c45a18b42374a2d4c5270b51309e1698c2692570b5c49549b38f2e26ca7f8c767199d378e3cb8de29c6b006471a4f9b8b023e6a7e0c6351f81347e3cc8d1e827f1d9c09f4d2f8f3634ba3eec7990fb93d662b48f589b671d7c6d94dd98ec23762725c4d71c9535763af8d5c9b2f1da46cb4afb85922bea66cc1ff19b13e1e1a88f869fdf171c29440298f3200a278fc76d1e3d151628085448b831d9c2e04ecd8bea3b32741c2cd1d0537ae0428dea92431e3c4904d99897636626fbc41d1bed017613c805c9fdb023404784009fd71b4431641e383c618ea648c1e70c751eb63d68c911af93fa60e9862c9fcf1d6c2bd87869fcb3f94334866114953f9654b8663148131365328c4d149d3f8e0e88f609c37072c70d4b358eba162c59a4fe18ab224ba7efcf6b17861ad27eec2c91c910fa61f487da95ff0c7457f4fdb82fa06827ecc27500d13f5e1cf81631f6d3cc661189fe89ef13dc798492d925a11da7eac29b04113f4e56686ef15a93d7e0418f5e82a7054c7e2c1191f7d3f0656186e715913efe2de857f0a513c360088f0c84e309bc13882ec9f3f12e42884721802e03c2301ca791536293c5458fc114c9054e00387930cba3efc3908153159604645628fc51f3e1a3454c860315a21aec55e86e7154e205c48489150d36123c7e7c5bd0b5938ee2d68e3b0b6931ae1c38b5d18d61e8a7cfcfbf1f3d3d1e069832105f5054e3908119000e1e4c7e9880515fa16c42d684a702a61c6c0108139025e3f3a0a9cfbf1e8e1a4400387930232054a7e9c1191caa3f460e98cc89e8f001c08c87931e8d3f3e480806903923322489c91312453f3627f84b29f932a1c5308c4d14953f163f080068e43001c3f08720988f29c453a8a6b14e6311c536436583a20d921f4c08307d13d3625386ae8e433efc7cf8f4d02323efc00387931f8a1c847e44fcb8a0613fc210807e8e43020c04087209f8b1a347a681191f7e001c3a98abf15363f143b1876114ca0d8c554890f088a20ec6188d91146d3f163c98fc50fb53f262de8fba9f8f09b41264fc58b7a3ef27a6cfbf1e993f0e72a8de30b593d3608c80070f2634c47a64f5d865e0c3a7a6c6911e8f253472a8fa30a5e16b42538c0e929b073c6644153929a054c7dd4b0d9e9a3d7403e448186823e920a9c94d174e16c4240847f02a525362e48e551b0a33241348c6282a704bc6c2894d02a63d1a1d5cb0d04d60eaa7dccfb915793f062228f689f7f1fac0034009859200227dec5b10a5e06043e44fbb8b621f242974f95895a3e523a3c3930e8d3ee66268a62979b1d845e64f2d94123cb44fe4dd38b46374a76ac4af1da93e060318f809f6f1d341744fb581c200ea7d9c16d03253ec67a4852e9f5f201c5ec4fab84ea09c410e4f9b8186352a64ac135192a34ba7cbc6ad03713e564a38ea29c7b38f472a4f6d848e06e2638cacd15163db453c415d82b60574174436b8e9a31c41b547478476071c3a34d4d85ae35327c4c2d706f93d4e14b83789e7f123c11486a08c170b4c30546038b7a180a796c0910116280422284769e130d1c51a4f058aba3e52770c393039a0b2c17341c1838208f413d4ea38f2e3e5a73fc7971a5e129c35a4d2f859634bc03449d785ae275a6e6c3cf07a20082671c23d1e0925b61658e1d12d931e6046808f07fd31660078ce292e325b46458ee092db1e5c1bc8377026a1f5a229c32f05921da4229844f1d4625b479f487b8ffe27e23eece7705920f3457d83770faf08fc0344153894e136205dc17b02a60682003c0bb0f1a001c77147cf81922dea301c5690a51001e69880068a0f) (ReplayFast.packedGroup 6 0x1d341a08e489c171d340638e0aa13b149c1764e4d8e961d34726509b8eba221203cc75d00f13e0e7c18068a13310c4297805d0c6141965fe897b120626b4218906516a93e1e2bf8d4a9ea31e443574efd931e307477e4eaf870a3aba68ccd1908e9389e52a8e2714c936ae1be8377030236aa66dccdb1f0e3d4284bca5b076e2a0284acf8705ed424e36586b2a1230e1c3d1508f872a0dd2599c5f7166534160758d050aa9423637286e70fb61e44563508b830e154265cc8bf119e230c451898f19722fc2844d0831c6d421e0c38e3698bb31747a887b8a0770b5c81d50859eb601a26adc56d0eb6356c39550838106061c3df8d6a932f1cac4cb85568173161c05c508181f22f7a83fc1d300d141f63a5801920f706b463050798efe18aa83bc6d917f5110e21f844315e541d63a587b0a0e72d744aa8c5ca05f40bc2594e7587f60ff41518e7498d301a45c18c68822f031408b507195962af45848ac4989f029c003442788a2109a60ac74f189e07dc60a506f8cee18aa742c0c700c615fc742506d80c62ce2835c0c7066a221478c82e90c4e0594298415f9c5e14ba08dc0c70696161c0af811a9f8315540728fc0a0d30b2c1748e1f018e09dc0345067836a1d3c3a6902d0ca61c643528d03002141966c2863103a6072c71684cb00d134062ee856914d90fa61f48d010fee2b42786c1d50ca9340668083e90fee2b32680c3e90bb217ac05387f715aa2b1c5a9895b01f234020b7c16f02da0be2767cc1f0f6d0fa62ec80a707d22b545688ed312b603e42f58d019b220e621f4c78d0b8e18547568d0108723b2c08c813507d1202618e8a348e37004c786416b8e363b3a0a3c16b028e2022360c6c10d8620aa47dc013001e004447d5063947e0cb45135061855e077440483fe9b870e1c4ff8dc30f45417622e8ec6a0b31b743a450158ce619426d9c1f11b653f0e1a3821e9f83003c80a4fbd836608027ddcacd0cbe18ea7cac26904950ab615686bf0e69038e16480e29d7307dc75b40e381c63ae2798c6bf05561cd2784c66b1df719b45204b1d83e240b256dc31f15b5111e18f8775127e24dc4868b01088e2c72757c3831051393e33a8c129c771b447f581190c6137d616589ee96ef38ec549866b15752c9653b8b2515112c363b183e503f20b4c18b4afd80ba393a402c3e51d5d029e69880a68f270a8413d45ef8a7a2aa22d0c47f16890e663a98aa9146e327453241538596168209cc451084102a63f78a88814f2ddc2f785bd100a1e4c0c580a90732054c09c85bd07321e4c5bb85ef0b5a129c4028afd03163eec053871b1619029e5bb85bd15fa17bc40287e10fce003c0534b0d961a361431481331f8237d21cccb770f2617bc2d684a71d4625b436a839882733f0c09c86d50bfe01ea767c76320b13ae6199831096ef17bc05487930b7a16b40308b770ec23d625bbc7ef16ed38ee32f8665152d2dde3c985ef0b7a16b424787e101521f9c5bb8a99158a2af45688aa719c230ee37386bb1d9e2f9a5e6c665102d2dde3f080a90fd636443a98abf15362a2c5548363146e1994486893f1ca52c965318fb915fe3c245264b178862406a2ffc1c90c590fa65c180690f6209d4316436786ce2c943d840ad868e3922054c0ad01520fa42ff85bd1d721d7c3c98afd0b623ef40c08119206d0fa638a85ff0f260f847ca8b1716ed02a605480ac860f3a6432840a98bfe1d7c3c98f2f03163d64054817f08be117415a803f18763bec5e640ad8f2602b42de85ef03162bf44028eb9030211845a78bd4815b38ec3af87930bde02b43a883070b7a1f847e685ac860f1d7c3c9870d0fb63cc432987ed060e0fa27e6d02f188218ac7ff901e87d31d7c3ed83e9206d3cc63af808320b902b62de80ac836329dc6358a88815b04643c9875f0ea219e4339865d0bde38ec3f385ad0b6202b47de8fbb0a521f6c097855d0dca06c403d84a300d21f843f785810896074c31886b91f9a2b2c5688a4d14ee2a245318f3116b93f367c8893f12521d4c7d6cacd149e2d7454541b1803206c47d68fcc9847308c6c54e3b8f261d7c48141f583ea3ada61dce3b096630ec0328c38a0bf0b2c3e6839304d20df282ec7930fb6060461d85b5083e19421f4c71d07d1416e72a84311f6141661f287da988f2e3c62345838b061a2470950078b0e401a05cc0b90a5938f62c3848b018a0d2c71e858706962b940058786a0af3d2429543eb888a0faa82ac5831c25414e5418a2714fe29f451f905114a9180e3018abea0a311140f0832101a627ac7044e078e32381a827c461182541365358a750cde28f2825c7190d6d3fd6040879b05963fd26aec34b0cfd0f861f08d5ca093020403d82d91fe9411e4558010a08b2a2c1db8a64a087140428286509feb3fd41bf4299852a0a64329504183fa353281fc45f1ad51b3e11f86cf0d6140f654b86e9152940ee11d837ca0732a346578a50a06f304c5a78b270ca50a7e14f872282271a6c08987b8807b00f401f8656a02b004c0089014a06b02140418f8b0b5940ce32b8651053a1c8a71ac4511c6940c61db8cde9827195c6098650a05f13fc27d8650a05b194c2818656898f131c36686b2a057198c5ae5019957e2b545668a8b149e2994563901917263c2a814c2cb1ff931be3ae8c6ea04f07843778cdea04b1d341228c54a047))) (q (q (ReplayFast.packedGroup 6 0x3c1658397017e2ef417481d30f06314c295400f801e24841cb8b830dbe031c8348db90f0618a4298401b89aa14a2009c5290a561354607400f85960e5c3c787ab0b8e37bc629826905ce42743c08632800f003c0088013058e24040108ed9000e31bc5c040078f66001c5cd81e918b2240401080110026003c01f8c3515b20fd4194802f126e233c00d80390f161b4401386e51bda37a44b386b107e224cc3a68dcf116a38ec36b89711785009e0038b9b120200840f48c59065200bc49b88cf186a004c0088ad9001e009a01cc00f15b200440098c35000e2e6c480802103d23164194802f126e233c47d80270dd2309200dc3b5003500be0f48c591202008424480130022003c5f2848511f1009e5fa87b9003722f41d683b7123e385c3b38316800f07a462c8901004212240098011001e00e40178c3515b2199c6048ea518de2e041948775127e24a44868c8b123e001c1d683b507760ee445e8e17062e1da449980270e36179409388eb16a224143f9801b1ae240ac26288170a1d1c6e0138901004207a462c8c6f17020ca4333848918123b3c75240278026003c0088c8b123e2b6400383ad186a31bc5c08c091d4a0ed445e8e17062e1da44998901004207a462c83290cce12243ba8937119e1bdc3da88fb1bee2b64009800f0022322c48f8007075a30d46378b8118123a941da88bd1c2e0c5c37b88fb0dca1d2c377871b0d9e26cc032896c800f004c0078011120200840f48c5918de2e041948667091230247528775126e233c31a803f004e24d43dd871b19ce24cc6e788b5000e23cc2228c2091e718d46048901001e0044009802103d231646378b810652199c2448ea50eea24dc46789350f76339c4998dcf116a001c38d803f004e23cc610cc2111f123ce6048ea5120200840f48c5918de2e04194866709121dd449b88cf0f721c0c5d680130022003c01780390f7624d467389330bce373c45a893f117232946c888f299cf1764009800f0022322c78b891e994b01047a54c8b920200840f48c5918de2e041948667091230247528775126e2c040f08bae986f0c8c0f08a1e984315f46bc4c09920200843f08ed8940f078449f890d0cce18ea393c66518122faa0f4c0110026003c0f482c79d4a2d443f08904844b09cc16341e99202008476c8c350026004456c800f0e4e247c0f48011001e004c3f9801b0e4e247c1128937119e00fc56c8a071bda30dc5cd4a07844a24dc4678c208e4f31bc3938b9b140e30963f9871a940f2e041db890100420c7c24489348e4f31bc3d982f107e22e041db8225126e233c3938679140d1b5e3c586d71e99281e5c087b30022004c007803f15b2195401e86e50e461d343b28bf50f6e24cc45e85d90bba322c75188b48e4f089449b88cf0022004c007803f15b219f46108654844b24040108c6f17021ecc24480130022003c3a98905044a0c7c3ba8ca50cba07447f587271a1a1c8a112c0110026003c480802118de12243a989050f66009c61a8ad9123e0cc46128e17062639e43b48b9b0fe624cc00d8225189e1a3450389ad11f132960088013001e240401084890ea6241401f8ad90eea197432a84851736199447c4c6f920200840098011001e1d4c3fb890496a34294480c7e71d4a1ff45c08c3516a238141db8011001e004c3fc801b007e329462c831b120238c46374901986a2d4470287fd1702329462c87e71d4a0edc48089330022003c00987f90036197433a8689173636dc47c4ca58ffa1fe40098011001e009c1a4868b044931be8138b9a9857078466f4ba19baa177465249ad8bba2fca480c0110026003c3ad8f1c8913003c00880130aba12244808933174223e44d6856111e615740098011001e009c61a8116935b2e8447c84890aba004c008800f0ef226b4499856111e60d2c2444ba18b0612224bfc5dd174124063ad89ac9193145c4bf44898042004400780130912006c480855d007e30d46158f851dba26b479c85d917361d847028ea50dde1d4c3db890512b612145c788f9174615944648ebf11e530ae01089331f26158c4798c6f19cd12262448021185623cc2b2868511f130ae6158c6f8ba23b62615c55d09151226010855d0022004c0078027186a122447c8f930aca3e144798ead091618463088c2a891315740088013001e00fc24449018aba0044009800f007e009c32e8901173631bc0108665214d31be4808b9b0aba0044009800f004e1fe400d86610cc623e44648c6f20111226013848892030044009800f215224043ac8013001e004401f8e4ea153003c56c8011002600fc2ae865d2152009c2448f92a1531d9432b50a791f2122621b8488890b10dc01f807b00fe01f40138d310afa34cc5038489090a24cc32e86770d0a1a3428487e10fee2e6c00d8c591d4a2e041578c078bba1bbc60348518afa21426fbc0131c2e003c008891f140e1e6401f8c3515b2373c3db83ad0dca0c346f68b9b0dde1c6c36586af1bee12c4318806502820b7c1bc50a58ea600822cfc5290b3e1082823c52d09a631127a1c5d90bea3d0a1bdc37b0e9e0dd2072c0c717a1038607280e1208e00ea2a7c7650a9e061c60950a3a086304c0c38edca1170b2416683a51d52422a718c75917da38c432b50a1919e2be26cbc5c108ba07dc33c8765205a3ae46cb803d05a60fb46b6900ea13f) (ReplayFast.packedGroup 6 0x3e1622e865085370a6c1034f798dde40c27a6cc71157d1a3e3458fe720120d243474ea985920b3c7548e3299331e6464c4e5f892a397a7a5ca450bba29424c1c311061e260c00a82029e3f0f045894f1d95020ed45374b49949229045a48a429e1b02bc03d40e988763c3201dc0e900753c6e55085dd15593c162ee8f989e031a14800440988121d221c7c4d700ba0e3a77ec74b06ed3a765258a3d0112292254aca97152a3c6c6d34c5198a20fbc31080830a3d00060008d55159e28e454e8a510082331c07e850d021a008c0c88e9c9b130b246c44ef3816e27ca3e3c7c7154d3b660e88a4c970b034c1908b5f170a319a767c3c12009371e2228dc69d6709bc1614ea585861d22751c2cd1d230b3c03d4e798d7e08ac34e4e4f81820ccc1744e3b88363b1a718c2151c2f069401146e1983e373a2fdc6e11fd117e62fc85fa9c0b0d2c2c589649c0719d484d433d867a37de3458fdc9bdf1d347fe4ded91221e8a6e0c79107e536e683f82e6972319bc19382af070e0ed45c880fc916725545fa45fb8bf6001a41fc817172637e22cec35b0b3a20fc45942d985b201ea6dbc501030e001a6d8c01918c11c2e3fc87fd159e2034546409d8216043404e80b48e131c2438580068043020c0104d7985960df258ccb191745350e3cc83db1b613436061906c822f161c1a581169a0b1d6c22f90431ad5339e041808507dd1a3e3478046992f0df41bb818107e1322e3778df8871f0de41c7815900d131f62bf8c250a562d5462cc0bd00f530de3148e18986b18bc31684d51c3130a63cc82471f1130266318df30d65021e16681c300fe06e40438220963b1d2c3a781f11ec62c745de8653047a1c8a5ffc5f71b812ef60fd89bf0ca52e0622e8ef70be62d421bac067047638741ba4b519dba153c77b49a99e3e2a9c51a8561153102562ae8095181619cc28c8199926601a204acb51146a15743048a9912663564612890100ce074c3a78095033214b431786311e0a02fc5de419996a228d42ae86091532356404a89010e9e24cc61281d300ce10c45c08ad9164e09b470c80bf033201ec0dc81fd03e226a25c0c43116a228d42ae86091532356404a89010e9e24cc61281d300ce19e408c8c08812b1574480874f126630940e980670eca1e5c3cc8d851992283c04a862c96a315745a886770cf23c7c3b2890112661d3c612806703a62ffc3cb8799199202562188b81017e3bcc68282eb069e050c04a4b8180f608f45c04c259c5e3a425ffcbff0aba2d4433b8f1f12021d3c33c806703a618c40058431181330245e88f6f0f9a0bac176879d069e09ac03883011dea1f42604c0670e9e157405f852700f62e040d982351812117c28f8007184317dc63b817d0c4130263b28ef70cb617d47bc4bff8aba2d4433b8f1f12021d3c3118625164e14a478280bf1c96135c5dec26d170201ec75484211dee2e6e27e84b4970306e40fe864d1dba380c77b4b518aba182478f89010e9e24cc56c8d85164e02fc0cc85f500e22ffc754845f03963a4c31780670a4e147c310817d0fde0682593c52b15fa392a56cc62d0c56074c21c80689267031c2e9852a83331574480874f0eca1824499807b0396386c317843915b21944329845f03fa07c40fd80070a3e0d3c2fb8f6f0332149c3104ad9937e3de439185031ded24ce00c8431126524063b28c9317fa24024d9ca390dd228c24d4c7ef069d267e33c8e489203422c480498b8e9a0b9a4b8c1f103711c6638b8719000d259e1e8800692671d9475486511f9640ca48fcad3154e2e8455949058ca640b439149018eca0b34754855680fb1ba4565403d807a01fc26a8bf680f701ec03e407f8682274c73b9084807b19e43a682cf059a00f42188bf680fb01fc03e800691f32b4c51a8ab314c629dc55385dd18fa262a45ac797025e16ca278ca8d14ce1e2c3cc8ad514f6276c27890948e231c443878006910f350c2ad467d866626a2244c5290a5610cc0638068890b15f45d340058ea62a2c00280eb90a229f2002c00509122a32002c005150e22d433e80eb14d21e3c242467d8cd61d4c60b8905151503ae4cf8005150e24dc4678da7150a1e2c24240058ea62a2c002907714f9001652a875315161e3c5348789151a1e2c5428005150619941f380ea800b29543a98a8b0f1e29a43c48a8d116a00143728af912b620d448f80eb91f228fa002c75315161e24546878f14d2240453f88b514aa1d2c443891f147e2f8433e85cd0ca6194400381d503e2425475488a301d6256c002898e923f19c460b89058f6a289a443ca550ea62a2c3c78a690f122a3466d878b150a240453f8729116a1d2c4fc89c1127e24dc45c88cf160231746cf898f110e2eb484a8c670dfe176421d81d5019215542ba86530aba289c32e867d194a28fa480c90115021e342424901916a1d4c545878f0f1223e483b8cdb151a28fc53e8dcf0abe23ee5a08be482bb1d3c0ae81a091f31b6428948f3835a080245ec0c900e122d652a8f011ce21d3c40ec1d113ed1ed606287ab8b0234ea38dcdcf16b6375236bc5dd103a373a244c789090b1d4c54543e799562c6461b42c78eca3ae46cb81f70b822c9c0c2831308ba3aca134ce551f6107a63468264807f177461440398cde2dcc45c8b65192e11d2017c5dd1bc23bf2013c3e7000d008604283f0801f)) (q (ReplayFast.packedGroup 6 0x1ea229c51f09ea17cc2a8443f823e2b2c53b878f15a21e6456286bb0f2a2b4c374874b0c12384c55e868d18de293439a82af15120f340df85d90aaa15440778452837f1d2c3a78e6d03aa3d7208fca770f322b143ca8ad31596298c08f856b037e2d4c4ad8b8f0c12384c55e868d1e1629320e4c56b039106fe08f856b14ee1e6c559879515a62b2c2ec85e115ee2af40df81c98cba384a08fcacb1532047c0e48abc823f29dc3ca8ad314c61e3c5688799158a1aec374879b156626744ee8a150e9619842b48c6f0e6a1ccc685850b037e2d4c736895b12b2079c0f28b8f112a24545df869d087e2cc41288893111a209c03988130b76047c2cc41bf94ee1e64562879515a61ba43c78ad10d761d2c63787330e6a298c3cd8ab313ba28543a785d90bc615542a880c908762d1c802890912223c1c1db83c717b2224448a88a900e6223c4c9869d113a16445988251037e1e8c0ed838105f63bb41908a3498df249c4918b8f119e2c765df8b53087617642a841c994ee1e643ca879b0e961d3c2b48b9b039224cc61280670726074c13087cd0cf22c7403d41c98e961e643cd8b9b0ad231bc77b845f1b9a072463f4c6f8e961e643cd8b9b0be617dc6e68c6f18fe0904659c1fb06e92e6e2b4845d16aa2d142a885cf173531fe2b48bcb0be617dc637860f0a5214ac21c8c59014a0e44034823706f52f2e2b4874b1dee155422f8b710146349c2958c6f0b9e38bc11b839106f507262b48ef708be1d2c2aa8bcb0a5214ac21c8dd300d2147c0e48c211c192f2e2e78e2f0722072411d837b02fe38325e2c57519652d0e18d9060961b0c9c73a496d85e232e2402c0a71795088e32f82228e4f157c39343e78cce0f9a378c13720910dd61668c7e85af0b5c1ba467d8592393a2fcc2cb211d14e61688d4285ab0b2433e41418e2a3d4205fc2d3028101ee05f807a826304c403d412b825601ea09bc13700f503b6076807a816f02dc03d413d827a01ea055c0ab00f50296052807a82830b5403d409b813601ea00bc0170281005600a814081e3005407840f3802a03ca07ecacd01fa293a261ca4f16f22a6a241cacd149e2a2c07ec0fd15350cfe51b8a4f12be2a6a18ac3151b0a15a4499419b83362f1218ac6d115520c145688f4d146e158c3658acd157e36143698315126e10bc19f8a65064a034c3938482867f1b443658acd157e02bc55a830515a22aa43698d851e9a0c5449b88cf19162b543b1833f17d6120e54d85d309090cfe3688aa91e9a0c140578abf0da636143658acd062a24dc467833f075a395c3c88bba862b2aa45688a370ac6197c7298f91062a2a2a19fc0c90da22aa41828ad11e9a28dc3658acd157e197c19f8e5316f62a2a19fc6d115523d3451b80d101920c145688563015e2ad455f8b430d962b3432f8a1913c21ae449c893f126e2254494890d119e322c56a833f0e661cd426188170c7214e424144c3854e1fbc5454483824e23ac261433f957e2d0c50c89e10de2423409385d90bf23d0c3f786150c3223ac29b853b161a2a2c21d84c312da293c346880509060b5419f44c38a1e12e42618596862b031c18a4f4d8daa37946c24ef385b2306a748cacd15aa2afc55a8a9b146e2aa473fc5611359378e07b8a329b9729148138aac97a737e42228bd2992b411456a4c8d8ba631f24bbc977144e28fc1908a5498ff072c0dc4c0f8bba29641db8a7e97fb1e0c310496d8cc630fa445c0c70f991c2e31486a78ba614ba182ce851b090c0e3778816859f1c2c51c418b957e31345ce8f4c82672ff44b640bd8f2e1d94445897b1d2102be36a80210d4e062c17f80bd189e39543cb80a71b0a1b4c7c080c70c5202bc03d82cd1c3625ec176876b02ae0c0c7cb85b2815f031c0538133059e2ff470c80af060a1daa4b6c97b00f5252e69f82a518fd088e3318661149a088c54c47dd826601ea356ce1b18b20ba20c5c6d51caa1e5c36985eb0b62303c6c34163838a3d9a05ec0bd0daa39543cb8d850f96062c45a801182c600420c5c6d51caa1f2c6c280bd1bc61ab400881fb1f0204643149067037102f636a8e5500421e5c6c28d311f361f2c353807b026602f42d9818b1a9614bc6c38de30d4a151408c800719fe413c4d3874d015d1a9e3cb84af20b50bfe6c280c71f0d058e121904a8043361409a87970daa058c35685b50daa058c3538d85026a1b4c70e879705963d4c0538c8d000e252c01090030a02306c63687dd1fae0da447983450c4a19543b541639ff239fa010c2cb014e372c60d86d31b0a38744b68c9502c63edc17f80209d57149c4ca8e5485b30b5c16c4d0d8b0a384a573c0070e2e23ba215ceab1d890cfe215807a823700f450740f78b0e03142968583067e02e407b834b0b0e046c3a68c9e823703141a5858713ee360c57381cd00f610b4686806881ef0b3c0e88ef2817303141a585870092046c5e2811702fa02e42bd80f7059e10e46c18fd905d502e608b834b0b0e2f140be80b91b6a03da19fc58715ca161c3ae833f0f0e189c15ec0c5057930363cc8c0c9f9725643dd4fb1973a2c422bdc34b0af6122c30e8bc496a311745a84f0f9f8a1e1a58ac3491c7a161c062848b0e9a3c3c58a82ea9f2731d45a385d9087635aa6d2c7110ca90d362c3834d1b493e2623090329d530b347544e158eb23852573c34915cd) (q (ReplayFast.packedGroup 6 0x3f14537811714da15ec8328c2500ce074c62b845316763c642188d5b04d6149c03d80ef1dea05740fc86210be6389208bc4450bba322c73f895b144a03e408b80c90a85227653884f10eba15fc3fc8a750fce29ec37787f114f229a43558a3d055e198c539847d0b06249c6378c4689e31fe453a86ab147a1ff453482af14a60c6c538866303c215fc2c18a6b01722894020905116ca29b4440875b119e2cf44998f0b14e641943c884f10dde3172355c3490ff21a2c5b58a6d0b0629ac538833d14a629d43f387fd0d5629ec51286ef18ba42044ad488d9ab614b23f2c1bb13311ea67ef8ff68d572c545378a710ff229d43f38a7b0dde401c2c1875b14d629b430cc661107d15de75182ec88af15dc3ad87e5008a2ea422b86191ad50c1e1dd8c5a85eb1bd41dc87b8853f361456c42818ad22d642f585bd0e7e3b7a111c62d15b2074c063852b0bae39543ce41398cf21d2c7038585060d047e3a781c512e1021e1118ad30f22197408f81391596109c54c866f149a1ea45fb84310e9e35cc0568bf7164e011c21c807b03e2021a09cc65d15962af433084271531047e565822315a61e245688791158a1aec32e811f0e960a7c55e8fcd05020bd48488a8902720ce601e8d7285eb1974565874b0b6e121454c866f149a2fdc3d484310a5631840f8807a8503253c08f829f157a0a04531822315a61974565874f1d922a643378a4d015a228c5538a3515fe02a214fcacb0cba19843318a9915c22932140cacb04462b4c3c487910cba1d2c7e68281027329343378a99086e099480d862f0272405c29781cb00f50a0632e833884471ecc32e8acb0e961d3c1118a990cc219bc55e8a4d0d56223417a8b63050230542818c6106763c5420f8bdb0d46241414f8d67062d2236553811f15961d3c53183c1111a10ec44e8ac50dd21ee44ad88a31c9202b418c8f1f14692b9e69d85d101862d545c18c250bfe02da44ecaa70e9e1e5c55985dd1b9e256c07c853b015a26a2446c11f07821d2c3a786570ca207543728ae719bd1aae5658223153219bc5268661157a1ecc32e874b0d56223453187a9113a428c2a8489d95962b14374811f15f2256c45183c10f661d2c3a7845f08ba227475b81d505ee2b9e18c8e48913b1d3c3918d6d1ae601ec593488d95962a643378a4d0cc22af432e82f50502365c281829e8f531d3c0e88bf71ae6149421c82ed0f5209e437146ab8ad219743308abd0cde29342c2874b1c0e1d3c183855718ee117474c81830d5301ec78643078e961aa474f83068d53020c5a88d268b0b1d3c0e281f10c5a1aac0dc42238cba088c2138aa68447088c56287970f66197408f8351159614cc70984370aba161431788f90d522af43318ed88d5309943518d850d5210dc3a5874f027234dc66781fd15ce031c409c03b087f04ac78644278ad6384a111cacb0d261974709843704ca161480d862f1c9614bc0e881cb018e0b8c022807b00d2088c2138abc86730cc460a411f8672197408f8a99037f15f4709411f867219740df8a6314ee1e645628acb0f362acc3ca8ad3023e2a9c6f0895b01f21774234866f149a10fc51a89a916bd10fe3a780ac871716042958b55016d0ce60df8a6314ee1e645628acb0f362acc3ca8ad3023e2a9c6f0895b01f2177419c855d16be160451a4339867229dc3cc8ac515961e6c559879515a6047c5538de112ba24a4374878f15a21aec39985dd037e298c4ad80f90c122a641c58a4d16ba2a24409846b16be10fa409cc31087f35d451a438b94ee1e645628acb0f362acc3ca8ad3023e2a9c6f0895d12521ba419c878f0bba182454c8ad10d761ccc0df8a6312b603e43a78679087e30c41c5443f8cf2182454c874f08d62d7c1c5c0ad14690ce60df8a6314ee1e645628acb0f362acc3ca8ad3023e2a9c6f0895b171e2af45df84451e162a6443b8a4c83931a3470941bf94ee1e645628acb0f362acc3ca8ad3023e2a9c6f0895d1252256448a8895112217743c78ad10d761ba44ce8a15039206fc54c8609174e384c55e85b70d1a264c34e85990f4629342498255029240ac1c541bf8f322b143cd8ab30f2a2b4c5538de112ba24a44ad8b8f01f217743c78ad10d761ba43a5846917ce2af40df89a9067219743378a4d0676305219cc73308d6150c064833915122d7466e8a4c837f2a9c3cc8ac50f362acc3ca8ad31bc2256c5c78be7157a257449480f90bba1ba429d891f087603240df8281957a1d2c32e866f0501072653b8799158a1e6c559879515a62a9c6f0895b171e03e42ee86e90e96157429d891f0876072432e857d15322f9c3378abd05032d8c32b41c994ee1e6c559879515a617743cc8ac51bc2256c07c855d0a7607242be8a9883931e64562879b15661e545698de112ba24a4064843b12b62e3c5f38abd037f06fc2e08a4c837f1e3c5688799158a1aec3ca8ad30dd21d2c5ae8a89079a2dea08fca77023e07242b481be83932b2c0e48a990cc219bc4468abc837f047c1788acb14ee1e3c5688799158a1aec3ca8ad30dd21e6c55989dd142a1d2c21f8a9910262af463787350e66142c44e8a89079a06fc2ec85e30aa210ec802828100a1227653b87950f1e0fd4400481394ee047c3cc879b0e962e6c409488d8c6a1e643ca874b149a2d8c33c8d9707b62412409c933184a019c0e987cd2082) (ReplayFast.packedGroup 6 0x2dcc020893b029a016402b83c30f721eec0bb8b0d050624fc5b980410ce2015c159814f15e10f0e3388775127e2dcc02083c5076a0f0c67482b3029f21c471889ca829b05340a7810c96432fd4590880c9b5f006427f4cd584ea05840344c2b876e373a607c7b70f72303c84b4b8d947e29545418cd51855238647086ae887f349c21f4889859238d4751478582062b6230ec0c5087906d60da87f9159d06d62bf8daf00321ff45468729036a1fc42c18a9d14a219bc62381cb059a18b431886750eee1e0474182e701620e040b08439018a149c7798c2514721e1411e8041064e0dd40ea81f916ca22245b9893b118a40e41d68b8d019204242b08aab08a63b3430e4daf988e3a145388c250f02074c21e8dad8c6235a6218807a988f1ca460cc30503692d6e03d82ec89ff1ac435a84ff09611c964df872487b7311c39c42cf86ee0f741ed8006836b1fc45648acf15aa1aec2bf80e91d0a160c54e81b50ffa2a340018a51059e19bc5ae867512ca3814493892f15b2426c18c8a3901ba20845708a67008227fc3178b65022e10c421c81d50dc61f346a6807a859f15fc2c18a9d159e2b043308ad5036a1ff45468e8515921aec0748a511e4a40ac63f909b0592249c5558fc501ba16341678751184a06ec3ce8393167506d6742857f0e9a1d643ae8def184a3c941ce81d31ef5034606880cd15e503a607487e70dca36346b481b518321d642bf8787069628e45ab8a5115560bc43288653087607545ad88a7107630c42c18a9c99a7021478a4c198fce03a45338d8d17db15fc84d4bab8a0219525adcaab1e8e299a0dacd8d1ad21d645b4834b1ad21d646c686e51f0a03a42b98bab0ca6341428f8b5b0e562fb46c38e2f036a02ac5938a70836b06d459385fe97db0c040518e37035a05f4317852717f92d6e3078ecd1b0e07ec03d4b3f85961e5450140e9967e03a43f88acc81d303a43fe8cd281d32cfc07b8ac30eb23634372857f0f0e03a45528f8508ae3a8c4998bed192629c4612845f15c22c9c80d851f1337149c03d8c21177a001a074cb3f0f660fd46c6857f21361df45308ac30eb21e1c18c8de30dca034c4cd8d970bba373c4ad88a301f20bf4074854293372b0c3ac8d8d0afe1e1c7c382db13021ecc3cf83f515861d646c6857f1f7e2cfc84d877d14c21e1c18c8117070e319c45188c312b60ff44cd8fcd0b0610e40c685d91e512cfe59f8e0515850c1e1838b5b09dd2cfe6c68ac30eb21ba42bf878706321ff466987b313661b942c183350692306481e8a5f149207543378041175e2cfc5b24d4f9a9e37526cbcab10dd22aba6c6c6751ad1360e2b08dd49ad32b0c6b487e71adb3cec5604d6995861f9c5674d5d957e2b343738ac69aa73f4c55f47218ae61d6c6b585570bee1c82597cb2f0935343e62c8f0c99fb17cc0034cb9933220cc37e8d52887b0bbc0e98b390a5a1aac17442ef85d610f41774b298ea629a60028a8a93c7176c2ef883693031e6c594485b866a1d7478743558b360d5434f46059b0e01c40588cfc8baf1b9439689e30cb510f684c8ea2800b00140edcc53074e175a002c00501d72e0c06383a90a5e18a42188576800b076c05880c5144e10f429486310376074417182e505ba28fc83c87b120ea2a2400280eb12be216c5bc443d83b6031451380c70162248453489c1130227e42118439086e10c42928ef11afa01a453e8ea300f61e343c481d30bf60b9c0d18a81151a197418c8781151200142b28c17066224fc49b8a3f1172233c0208cc712be11d427180c908763ce453f843d1b9e033468741db924227044c0852b0a5e15742118439086e10c47788d7d14fa3a8c3a587891be21e2c1768a8d06321e0c0dd81d10396189c5448a3f013600145f2867117b624fc49b8a2716e622e44678041198e2de44e5847503aa09fc21d8657150618147918dd103b63eba2ebc5d718a62e0c0e98cb905da350e7518d2b886218c265ccc5303a6175c5c185270c610dfe3cd837e995f10dc34848b796ca22dc4404ca7839e0882167c7e7153a0b3c528461d8ae624cc3fe872b1fb636322c6c5730eb60d2c24580c50c3a1632226c26d06f5036e226895b11460bec17c83b72026036a63fcd6917cd147e268851e98df0c9c6574c5b96ba311e4aa8df8982b17cc6954c118ed217dc608428b8c7a0a2c31c4bdb8666360a5d4c00b1f7d29ae3b28a6a8f9f0eb43e78dd496c71e6c7114b59906a2f92184c76706112d460208cac81c3117422f876501c10f5e1ea83d7000d2d1e1648dac83670e341658afb065e0f341ef830f14e60dec14a81b31f2a212a539ca7302fe0052539cb7102fe005a535c56908be15424b1c6dd17f51c064b187011b5d28f633c8c4e9333178c1dd87ba8333357405c4117822e1fe453a8a6b068a29a41a48a3d133219d42c187e7209a29ec66d8a710d72066436a8a730dd2369c598c95516b9066653581170cea29c4570862f087215fc0cc4ae18afe0b8c0e986291c5e14c2538c62d15b2074c0e58c8c94d7045c2bf896494a715fc70149998afe2662512c18501e52666701811692e325ec03d489d8cde30fa408c7510d5710c47514689864e01045b98039194e20322f2c5e51021045e3fe811689e31a241324117913a1f9c53d84f10eba15fc3fc8a750d5629c419a82c90b06426c8358a6b0092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ce08289f1076e10220f9c5811d0e030c612410588e6014c4f684d10a6a27a4046808b020a014c4f683650162043449d8941066201bc036806b009e012c02689fd03e60b1c4c88665182d134619884d083e727a402989ed03e63a6c66e81851aca03cc051836483e727f4082853500a627b4045806f00da01ac027808d009601344c886651e5a2374420810d01620d92082c2c900a627b41988535011602342ae847313d215942b189fd140230443b48c15000e30cc74a81f3075a0f5c5b789f9019231e44618857020a02c42958d3b05d63904174458b80a627b432e81031ae514d629a89f1063e102229ac47313d20cac20444d18d1a3f72239c05313da0306164881c80a7030450a8053065210264fc87f71919014e0608a1500a61fcc6464053881201ac036804d00de012c02780531322030450a8667011e022c50886ef1a82249c49180dd171e20d446782150eea07842ae89f10f6e18e42ec8535087632c45004409818228541edcc8d0fc22872060c583018228043fc8a1100d601b4026806f0096013c02989910cc627f4035806d009a01bc025804f13221114047808b01221f9c50e86ef1a820f6c4938a0511ae3efc211847281831fe4508806b00da0134037804b009e014c4c88663011e022c06080dd0fce1ff450e89f90dde350449188cf0b1a1ee44f483ad076e0c9c4f88093042903063fc8a1100d601b4026806f0096013c02989910cc6023c04889270e721bbc1d440538182082c16480530812066450a440980a60304751875314320926218816480a7030416489f1059627d4026806f009e01b4025806b00a626142048a190fe22854268824913f21f8c3fa8a1d14221ba41e08da712aa3502124c0c1059627d416489f1081228643f88a1509a20924047808d075e0ffc4618835012a1dd2204c0c1059227c416589f5009a01bc027806d009601ac0298985011e02442c587f9142203a435d87371246102446789f915f21fa450e4429885214a2268c0c104161974338888913f9102606082cb13ea0b244f889e91d46249c4518aff14020e8622e87208493030416489f104920c844f4424981820b241248a150632082c33f80b884930c8c16489f0818303040dd8053011e022c0488ec913fa0e8450a87590cea102450880e90cde092466b8211063207543c386570aba10ec4968d4088130e843fc8a1487430e8450e875f0ea6285c50c43a19d9227f433880c103760134037804f00da012c0358053130a023c04587b3074228443748d41124e248c06e88cf19ae08446d38319064607541d689f10ece0c3a1d0cec913fa19c406081bb00a619cc1d0874b0812335c5b98753127e28643ba86d90f1e157411144098ce6030418c832306520cb44f889f913d2074c0e58b9f1cf61c4426886db0ca2102431582e9083602da1d0c7531816286436c81db1de109267f08d408183030450a824913d21ff402987f914220e84497882113f20c9c7f68c7907022cec4f883b707531f9c50e43a78ff228421d0c72901d2023c04887371a821ae432e862c8493030450a834b0cea30d2060cc8d07420e9c12480c087430c6419482e7074227e2060c0b1011602341d4893f128222e449d810d13d203045c186310c5a108c32e86771aa90ea63ba8be50cda27f483b8a10874f09242fd89e9065a1d4c50c8aeb05da27e41c083a707523fb446188350eea2f9432e8c6913f917ee12485fb13f20ca43a98a1905da0e047f688c3106a1dd45f2865d0f5a27f22fdc34305d509263b686f9049227f43a98a19012a19dc06085fb18d109262b282488df315743a98a1905da0e9c59c40538df2286402987fd0b15191e069810a80a71be450c80530b171d4c50a40538eb227e402987f91422162c323866f0f57160c4fe458b86320c9c3c3858b13d1191e3fc8a110fce28743ac89f90df228643238fed18f20e1c1db89f51c52306a264c6cb1a221c1c3588c630d661d2c2648df319811be602986d10df2076c49046f99fd617ec368862b0f163f7c2648c531de1191e029808f0116230c46280dd1252085437c8d40849303144f440538cba19d43398677142a27f402987670eca27c450083230abe0922029c675142a19dc4fe86730cba014c1248095095703143d58c8c80a719d450a832d00a627a2124ca11142a023c045809117ca24fc4948b731172335c23c81bb08463194318405380a619d450a831906520c8c4fc89f1059213ac5cf8dd10c8e07f40ff84ab000e0bac17481d3071a39dc12484a10d65374632d8e9f062512ae32381fd03fe02dc00384ab0d5e1acc3cc8bc71786019c77740538c9219dc4fe8675142a19740298dd10ea1014e21d808b01223a8c164845d13e22804191855f08ee014c5f24dd1942a1e2c646c753143130664e68df913912d5e1648e2a91cb3a8c03f430b836a0c2a1bec23f06f9212e1a0884a8eef01a471788e4836b06d460c8b570eee18ac3168439038a073c646806896af06d42bf8b570d1606d260cc7f91831373608186dd1bc936f635c862c961b00ec0034af38b6e361a45ac9dd133a2bca398c67108e914866c980068787149c290843c856719cc627428f8c56406c37141778cee313a0b2c1db0e61053e4a18821106a0a9c6de83b10dda08b4147414d82ca058445a84af1e19016633887751286208449b88cf127e) (ReplayFast.packedGroup 6 0xd4018866d16c9022e58183b70fc22792036c08b13c226d407389b100de277401b89b9063e01b44e88035006200cc17d88a7012a074449d8109016215da073c06f13ba1ed4046408b80de022a035c0c5068e160421e4037806e279403789dd00da27443a98e8b13c100de03789dd006200cc01b8107136a0ca403589c90ad2039c4d88111138a19c44af8565182e02c449f88b917621cc2088c5690221039e2b48c1100da27444768cd901cd0846168839717b501ae08389b500d608444d8821f138a15f4088421f80da274403789dd065200d401880370ce22f945bc893f03762dcc45c8b650e6227642118dba842301bc4ee8329006600dc10889c516c22f92108c06f13ba01b44e88d3901190446036860913a101ae037806b13b9041e03689d10cf2041c4d8833b1fb9041e03789dd0656041c03789dd10a60a4a083c1070a6601b44e887671d721b944678bf518322d8c4de410780da27444e48331058d01e619b82c680df01bc2c189c480df01e44e4806d13a200d40188111043e15844d887fd020e0d344e089b5055e01bc4408b6504220c6c0dd82bd137101be03c89c9043e15844d8806d13a21d643f389e500de177471e89cc80df10bc03c806f1391087e088806d13a2087c4d8834d136a19bc2c38035006200cc3fe89c10cea259459a8319116e26e210fc7e713ca01e44e48031006e089c2ee89cd1f7e108c083847511ba156410f41078afe044433781071369089e03c89c9006600dc2a088f116e6087e088806d13a200d401887fd0afe270470a89b5064e19bc5b241118ff22762083c06d1c2a274203cc079066a26e40838079069226d403689d10ff227641a289c106960c6401a803100660edc17e88a516e62d943378457138901e60368c7313a101b603c89dd00da1fdc046409183a20d0416086871c36089c10f80911da23d841ed8fd5008e044441e40918d0e07441cf8b2c80db01e44ee833d13c202444e0807913ba01b44dc831f006a00cc01b89eb0c7901b61d489b500da272403c833d13c20d4c4e087e10fe6279412389d8875301b44e4833d13c207447b087a71efd0d4e4e089dd06560ca44d88ebf13690cf603c808a85270b24018803303a213441b289f7138a02c44d885650211091e01a8031006e1bbc331863f025b2c8c5b2407980f2041e3f389e480f301e44da806d139200d401880370ff21ff44ec89c10dde198c31f8911121a15644ae8b650f720c9c18d83ad13620b544dc407980da272431a833d0d1d01b603c89e50fce2774046806d0cbe276403c87df13c901e60368079139a00d401980370bba150c478890d0c82275408389dd0cbe19944ec89c50d962fea083c079139a00cc01b85dd0a8623c448680350c822754036830509e227141498669136901b603c89cd006a00cc01b806d13ba041c6bf8542820f1774056c7e7036902363a989e080f301e44ee808d13c2024469889c50abe3d92048c65f011f1fcc4ec408d80f2022e3a989dc80f3029c4f28035006200dc2bf8fbf0b7a108c3fc89d90dde38044d880790c7e243c46d8ba7138a158423a40798cc22e9c4e2406f806600dc2a1406d806a00cc01b8d8100d7158c4d8855f138a157421b8ae480a716641a987ba809f1f74786404d848e08fc09b812d094a01a2025c08f140a012c69889fc8097023c50280ad142a0f847df84231f0e02c42bf83a908122804035806d009a01bc025804f1322014c4f6808b011a0244222856108e22374420810701a601e21d3c2d11835023e0568a15074e02b450a87e7011e287203cc07913e10ea64f480ad142a0ea425580ad142a0e9c047c06b00da0134037804b009e0f844c880ad011e2852255c0ad142a014c4f68b151409023e04786610f55023e2048a0100d601b4026806f0096013c1f08991011e0244603440980a627b40568a15069202b450a875b00a627b43458b6887c302b450a805313da07263ac86810acd041609a88ac815b014c4f684090cf2102402989ed067217ec50081c913fa14d44fc80ad13d215942b48105182e19ac499858b1421041629a808b011a25044a1893b1042042c33f80c900e22872056c4090bf602b45008575020a27c425583b7075e28744fa85f50f2a0f8474644ab8aea04144f88535011e02341ff88c3117e228c4678bdd00e215545bf8a1c881307244fe84090aca12ac4f4440980d601b4026806f0096013c4c886571422102432b8a11039227f433285350eea250c410887b0cff04144f88535011e02341db83fe8caf07244fe86650a6a1dd44a18821127e24a42fd8a01015a023c0468d410cfe1b943738a1d141a17d43f787910fb630b44fc45fb839217ec4fe46478b022b9a2fdc10513e214d402989ed0ea628643da81d113d215dc06980c70e4e2e0c5078a088aef076c2978439086235f42bb44098fd628721edc68d03a20b9c46c8ea28393014c43b89ec815b0f6c05686570c8d02b6323805313da02b4500856b039102b629a808f011a02b446183ff081102b642b88350bf602b44f4467f8a6a023c04886650eea24fc3778c048c8f27f432384090a6a31e446188350ea61dd450c866b0fe62842323c74d00a627b42b286468caf157402981c913d9191e40e89e888e704c403440ad8e9a14d402989ed0eea197405643db88e60f6a2fdc10513e214d4045808d0c8d)) (q (ReplayFast.packedGroup 6 0x396c4ad88a3171e0bdc31d8a5c838f3efc627901a8387364413b826d04f2019c69880af014e10c475182ed05ce01ec292837503aa06242ec85f10bda396c003895b03f207b45c78cdb1fca1d4c1a29070831316f40a684b309e6020c310840f1aad05362de84f6805303a401440d5818e15da03ec7671d71004e36d863280173ab400584391c39002e3cd807d1d5a0534765813d0042002c03a82410bda001a005c07d1d5a1e6c0a68ecb027a002c2f685ca801701f4756879b029a3b2c09e8135059600840c482370ea2070c0e38e0d05da0b9c04285050a0214940058655080a0352005c00b0c96353400941c7835a071c0d7806900ea135415483cf00162eac00341c38386212a11bc79b0bd60b2c0538ee4831301f4756879b029a3b2c09e85eb014e04d41658237048201d46d58a13010a00845a780a70ed63bfc0e38069086613542308188846f0b2c010879b014e001c1f88c970a0a1404640823b00d21d4426a876b0313002c32a414d8f3639542e285a30726417c81d807a80fb029c16580210f3601f42ec875108623e044d78007029a0b3c11b8d3115a62b145448a9907d210841bf818908ca01a43158bf718161ae45268acb0cde391a1f4c2cb0f3616ac2519020859f151c2a6859e846f008421889af1b221e6c1658751000e05347c08d31046e388c6278465203e108211bc4311f02029c3b58bf7069e315c0348c0b0ea60fa20a6c38d05961e6c1e78f5302a601d409a823700d210b430a852880fb0b2c010879b00fa05341678e550b4a0dfa167c2cb0f363df481a8393000e25ac167414d8f360b2c0a685ad1caa0dfe218901b168a1d440c4c649189d053603e8135059600847c584a90b4a128c620896b1efa38742978075079e315c80f8a3d176901f616580210f363e8c2da83931ea63e2a014c07d1589008609d80830f360c2c0c4802105b235dc1bf8e551f46340c0c3802909661bc426681af1fed00a63cd813b06f235dc2538029029a01a2010c79b087e00845838ed5047e395221fc0190616062409d8ff486170c2c808418982760f741e88189115a1e6c7d185c50f36417c0e98e1f176a149c51e862e86e324344ae890f11b62b2c3778aa70c6a0dc45598c4f0f72375c57c854114c623341978e1b1b2216f46988fdd146a26a47f28a99149a11140208d0708ee108c260852f004a104c03d437199162b2a1b7c74f087d0a5e3468d0c830b10dc7d4414383d6213c1f0412b88be1174095807b018e1d640e582970c5e18c4040864d1b0a0dd41b78fc68257117c22e874b0e9e06143ae90370cea19e409580ed1f6a152c21e852d069e10e43138f20825711740c2875d0e9e3c341b8812b0a5e05642d381428257061422f845d087204ac322475d8e9e349c0c08f0c830b117c14b818503121d6e2b48c768eb301ec2928297030a062463b4297800e2d3c14b83748c8b01a40e9845d0e961d3c17782ed0f9a15dc790826b04f2283c56c8ff70cea19343228f5518121e743e887d3069e15bc7da855482571d2c3a78f0d02ae04ac1768627206d1d5e24483e08e6317747a58a9120a228b2390c471066d0bf618d8b1084bf1bbc0f0831b1216097c7d887bc848f1fe43a68ffd0ef21ff43ab830b0b0615fc12381b50eba1d2c3a68933017210f4612897700ce315c0e9843105fa387c173807b15b2336c135837509fe07546c68cde8dfb290c5228a471496288473f8a408d932a4c5508aad145e034c2b08ba08097012c45a405980961b22018c0310096016237cc0310096278a068c0310096034236cc0310096368a360c031009632e2340c04b0062397a028c0310096014233fc04b1d5d110e018804b088503ee025803101f5195e018804b1949051e018804b028d190602580311685111e018804b088d17ee02586c08b1700c40258aec841f012c018820e877f012c1df45878062012c58245678062012c37e454380622f622a0c031009633a229ac04b00622caa265c031101d12ae0188806891300c440544718062200a204c03100962bc21f0c031009620da1edc04b006220ca093c0310096049a1d4c031009620b2039c031009601ca1a9c04b10290d36025882e80b7012c02d433d809620aa19dc04b10510cde02588268627012c57a430b8eae1d743a5874d0b7a3e1c7df857f06163b2c2d4813b0626004c13c827704da0ddc5aa87fd014a3b5c0dc43138e963efc2de830b1d9615fc7c38ba902aa2d5461285ff01490c2e3fc87590b7a1f2c2bf8fbf1f0e1d5c3a5874d12660c2c76a880500f6129c03481c70e4a3342185c4d500d209e413b877913150bf63a68439186d0b1e21887dd15b10b060e98ff6848f1d7412382938ff22982123c75d0eb6296468b8757036a1d2c3a6858314ae15fc7fe89330172309451181d31cfe296c2de8f871f7e3f147fb8b55053e1ff413c826d00f616a43ab875d0e961d3464b8eff00e9089e3fe8a54843f19a440b41498d66132c60441298626289418741119c5e15f424441079c5e361a073cde314962ac42b0808f8bba2e12046c38d163d022e3338aba80df0c2c56a406d86b20d840a48128806f17cc2fb8006806301bc4ee8031011900d60e983c30c6100ce62c812b02cd00c601887f7138100c603789dd011a01bc4ee8037137200d4019808b114a2dcc047806d00de277401b89b9063e) (ReplayFast.packedGroup 6 0x2322154c7530afa384c3468a4f0c4a10dc5728a37065a1a1433b83151ffe2b1c6ae8abf159a197435c8469155214b4612824100ce09b4751807b1c320dd40ea8fbb121224445c789151152249c34e8fad0e6a1ccc13e832f0a1e29944738b1105f605d41ed4277818e3e340344265891e09dc03280671436072c154807b04ca2d1423f8c24855310dc2e7852e84ef10dc318843703a601a42be896e84d30ecc0918cf91d6900062478001086e041603a810480031fdc2478075020a10e46be81db02a61e243c5874b0e9e10c4211825b000a09a45648a9d0f6a1fcc51c8acf065619ac3ba893f12822dcc45c890d127600040e88a0f1ae603541738e7d158235b4034821b00f6149440b8bbf04f62aac21d82351d9a1542000ca9d159e19ac51c832b1afa2944020880d16ca06ec0d280d51cfa01a4058824f000109a6247825b00421fcc0028075020a10e46be81db02a61d3c3da826912b620d4154896904ee1dd477d8a96855307445078f6115c509de4b4877517ca19ac525426983b601d40a987890eda041421c8d7d0f6a00143c5874b0e9e10c42118921152a09a43728ac3141e3a744b4867117ca24fc49b88b9085e09dc03481d30aee098403d8b4b0876341c4d98a3284ef1ed4218893301aa15a40dd862718c219440ea843b16f2321451542698f6e17646fc800517ea076c490810502a629b462e8d0108721d2c6c3845318223b6a12dc55d0eda076c2458b550a5214ac4d480951d4610e4063807b1afa2e0c0348ad9039641d43d887f30d220b9c2298f610436308413d8e39046a33f2120c44f168908de2ca835a81d717343888ccf000d01de21d8b448043123c010807701d6171c3c681539de210e408240eb80ee008424780eb020b076c294852f018e18c40e980690c3e1362075c02100ee076c4908a6f086e10e42188a911afa3bc47518cef1ca22abc075806915b2074c32e857705ce031418c8a2d182e24dc46787f3156232fc6d38a5b065e3c72075c02103b610e46be8cef00ee3bc47288437152224845378145018e03542958df103a2157418c8a4517ca19c449f89371252233c3f98aaf131a2ac46cb8b531e62369c68584e70a6901de010807583b603aa010c75300422ad2028cea3166d00863a9876d1b2228dc247802100a216f42428a9b0aca011c0578ac70d72029c77180750f72256c4ac895d12c203e441a89151252208434e8077159a19ac7c88c170e6a074451e8319190501de11487530eda364451b85bd090a2a6c2b280af158e029c771872902061b7436d80c71f0224cc69784310c52071c53c8ea305d636a4277822d04560bb4790831907b60e045458be511320ac41fd4075815e2b1c053848f18f61a6408186db018e3e0421886291d461f341768a790702055c1ac85af10da17647e54051820a0144010876d014e3b8c3a985ad0b5e1e5c7fb8ac703a2072c03a862b0a5214bc32e82b30aba031463d87b916823e4203ac119058d014601087530bb204140288ff703a2293c03a8077018e054a03bc76d014e3b8c3a9852b0a5e157421b843908622a6c0348ea313a62a2c3dd832911f501d60e582e305be14ac2978439086201a43ee861702cd0146082806302a500863b680a71dc61d4c1d6807500a201dc0108f031e6a0cbc4e981530b8a39540e98eee82a73fdc56c81d3023201a4294861309b10086005802102a63ddc15b800680ef01dc3cd85ad020b0b0472a407780ea0eb47818f35065e274c03b874b1fee2dec0e98c391caa16ba03bc5ad006a3952028c7530eda029c771807500ee014203ac2cb05923cd2028c0a70ea602bc563876d1dc604140818c7b0d720eb43db8959122a1a74114805100ea002c3cd805d0b5901463b680a71dc61d4c0578ac7020a040c63d87b712b603e41d68f031e6a07b411b80670b8a09a4294874b00a215745bd80c90a9217ba11bc6e304ee3bba0f6c4d50c523bba082c065018e3e0421886291d461f340f640778eda029c77187530bb201dc03285c9018e3e04082862903db3c8478140778bb21db40538ee30ea63f3c028c3ad0e961e6c7818f3516f630e42de85ae80871d4c5a984e71b4e0eb40bc8043050e049c20488e3093237840e381ed1706051411b833a80871ae43a98b5309ce1ba434e8915124a010c69e82f50e6a1cdc594866b0a1e239c46f84991bc21fdc0e340438dd21ae434e8915124a1d4c5a984e70aba369c0bc83db024e102402888cb11ce23444718025093237842ca81c703da10945c181450676010c335850f0e6e162c3fb8b28808701cc45d83db11ce209434e8915124a246c42e8917106a235c3ba87350e663cc4156825b0a1e0d7c23a83cb064a010a028c55d1b4e0eb45a981790d721d4c32f80770dde049c20488e3093237842ca81c7170605140f6833b046e1a7448b891b122a2e3c41a885d124a2c2c3ba8735055a0bcc12d835f00a108de114822b17ae34020f6c5691311071e2b48aa8804b12ec01240778dde01dc3db895b12b22e3c48a863909ca264a0e1c27704da09e40338d31014e02bc6c881c708623a8c17682e70a4a16a403d81891dea17642f885ed03aa001c0f68fe503863bac6238ee2838734c41368277038e10c413c8ea305da01ec05785a91dea019c6c882e70a4a06242f885ed000e07b47f281f903aa176418c8ac30386))) (q (q (ReplayFast.packedGroup 6 0x3cca018c04301a21db4000875308623a8c21c84230e5209940248a4f153626840108115146e3e44020832d127e24dc4a0894316e622e4217893b1042331c68384b909ba144447388e911d621140a387cd1e4229e4545814f049e1b7419d8cc50062064455f8ee3021622f47d0414f9342041c0348aa9028a376c02d83db076209620a3c753086210e45278a9b0376074c0e584c31396041c034809b04fe2aa40a280b51d760f6a08ac581022a074c74341158ea6293c15e87cd05da3c845328e5914f20e045458be5075e24dc4a18b011042269408a83fc81a300043a984311d4610e45278265153615743b98565146e122c30e80c51b9a0ccc1a18e2f14ca2a2c0e98cc50f9a0bb455f8a79070231347b483af128a228445184e5054621b4461835b028e0ff2021c7530002293c1328a9b091e2b3402186e5029e085421c84311d4603442ae8565146e122c30e80c5057a0d0c71787cd05da2994545827914f20e0413582af0d6633dc34c8ac681a31db40008753042a10c475184390846123c1328a9b149e2b34021814f09d22684010826901620314063852500f60cfc51b8f9103460324020832d127e0aac5b988b915b20a0c68386910876106476e80d1155109a63a982ef0f9a3c84176831914f22a2c1c08be504d20abc49f894316e622e44108d8b1d6a29941d882bd07c228dc42780411a0e32b431b8b64842b123c000875304ca2a6c5278acd0086053c160821517ca3e4418c82c7818a0bba10ac753000209942478a9b149e2b34021814f0c620b04010893f126e25045b988b9160210bc49d82ab05de0854158c5810a59085600082b706321d4c1328a9b058213a45668a4f004228dc02082830562272c10a81a51bb610244388023049e057a15bc753038e14b2158c0010ea6099454d8041063213a439682af08f211dc5948415004a0cbc4658a6507b633946cd42ab928224ec49f88b916e613a45668a4f1536268405880c5018e0cfc51b8d85019201041968ac7050604342498c7b0dce05b4038840907c22aa4466884f01a632243968cac829f1d4c0dd81d3039638bc7008a370aca01041968c17127e2dcc45c89cb0e5a0aaa021c0010ea62b3452782651536123c021814f0376074c0e58e2f1c0228dc2b28041065a305c49f8b731172272c39782ab88f211dc211843b0a5e0aa65a2807a829f1ae431884390eda00043a982650d7218c42188ea30846293c54d814f1cee3bbc59b8f211dda29944e780b1018e28dc19f8ad90aca305c06480d30d2224fc55488b91dba09f621d8d06829f00043a98acd149e2a2c15783290eda099435c863108622a6c247862d0d22053c5f28095018a0af43e682ed14ca29e41c08cf712ae1a5c45f8ac7119e050462e8ee2829f1ae400080210ea61db42478937119e053c56381411dc637e45fa81c71552326453c414f928224ec49f8b73065212fc000875304ca2a6c4d0876d0d7e1a5c0a780b1018a01ec51b809503460104406810d004606440b9c8730679053e49c886d06521d4c00089a100421f341768a79070209a40a7835f02421a02021c753000209942478043158e05cc13e8631199236147178dfa84fb1d4c54d876d087210c4751827d0daa3fa468f869114f2050477182a91dde2cdc53282c716822be2154ca8b11663eb213ec75308623a8c21c8a4f00d2031c17781071e420c645548fad0abe2d64493417380021d4c0218ac7159a293c1328a9b1342123c0dd81d3039638bc7008a370aca130c7c8893f125222e47d687350e660aac28484b909ba09f421184390862341c73b806900f6026c20c814516ae05cc0ec8a6484fb14bc0638d8509b201a2021c0010ea62b345278265153626840108497092a124c02181bb03a6072c7178e01146e15942618f91127224fc48a89290d3a1cd4798827d03520aa4294852f038e02c4068833e855310e4218806901360514390404380021d4c5668a4f04ca008402182a90aba16040e38f91127224fc48a89290d3a3eb439a8f3104fa0ac43188a6505922cda154c04300021d4c1328a9b055225bc15b42a98ea610e42188ea305520b1c53282bd146e15947c842a9927e0aa449480691f5a031c79042c78ea6293c19184311d4610e45668be5182e157c51b8aa9018a0bb47b787cd07022a2c7d68c2314f10aa65668939127e2454494869d1f5a1cd41148e770f25010e01084970d2609943a9800113423ffc0218439086201a4751824f04f209b417680b1018a149403d833f146e0aa40d1837514ca075406584c308e221bc01140438d2600047ff80210926125c3a98acd04ca2a6c3b682c1056e16047c8893f126e24a44678fad00861fbc77142b78ea600041328a9b05822b3415482b714c90b062af8565155236d451b42b78ea6000452783230042125424b869304ca2a6c4d0858f17ca24e449f89151252243434e87351e623c2c13e8abf15ca28dc1588aa90a5a1d940588b9b067e01ec06780cb03461d5a158ca4f153628dc020832317ca250449d8937085e26846ed80d30d020cfc0a5810a85531d4c5278a9b057a28dc2b2832d17ca24fc4948fad1dde019c61242658ea60004010848f086e099435c857d1c26197431286850cee1a345728acd157e0c546ae8a4f146e0114563849509260aa42b18f91127e281c494890d14ca3eb45df8eef0876) (ReplayFast.packedGroup 6 0x302c14f8029123e3ab42d640df9cee10e406f862e844303147768eb10a5d07160008a6315a6123c5448f07091a228c4ad81bf903e373c2ec81538b5a2aca082c48f00eb076c03a815280bf017c12380010e9a072c70d862f0c5a10dc21c8a99020a031417682791d0d041618c81cb048e293400c876714c61d945538a35012a0d3c06980411eea02c40638da100d20754043c26d06e9017e00c87670eca091c0f8805f17ee283c84f81cb00d60dd421b843904da011c1758221041a1b2c14887cd0499017e0e280750c5900860aa89fb0261003e000800f0042123c0ed807502a61fcc043400f8042197424781db00ea04140078153087210c43a7878b0f1235f456c82230f061ab2010c65d004209a402f8021059219740008a4d037e2a64337866915962af460587670a3201a406381071c5e14bc2188c6103fa07fc4098711202a1ffc1618bb90c520bbc176815704c90a8622e8b4480431974010806b1a1a000402f8021153229343378acb0cba08de28c81f28043000402f865d004229340df8a990cde19a45658abd1816146403480c7009e18bc17784311eea0d3a027cc0b0a3201a406380950002123c0e58237086218a475182a10a5615a4167875f1dc6013c70781970066387447c404f94c628d455380d30ffe03d4783804f0e362aca150cc0b0a32174c03442379816146403480c70d4d06fe32e81be804319740e8865900be07440008a3514c61974247804700422fdc04a8339087210c45448ea305422a9c191820d0a322cb43e682ed1c7e055c53b8381075e3e6457f85d9114216bc436823715650c8e02f865d0002021c175c001154e298c51a8a89063a3a8c04a848f0ea21d7c7718f0717de0bac2ec8fcf11f10a865fb84311d461974649808717ee10c47518c930eca10e450781d1041a2f8428c8b2d0d9617343e6824d000e047c1b740218002017c54c80210cba2af433082098002298c54c8abd04120c641a08a8903a22b2c009820d0f9a29dc1d783eb154e2bcc000820906822a240e88acb002608343e68a7714c60ebc18c834513b60a8411081d505ee0c8c450434594ee0d0454488c11122424435c8512864722446de9090841b031c59640138872004a02fc247041a401c0e4834900be37dc805420d8afe083216fca8f0cde2a92167c62b0c5a10c40e58c611c66334c479420d8cba384c3f381b5048e1fe432e87fd0f0e0c640108001059e10e4218909b06963a8c5388ae105be083451f8a3b076e0bcc01486e319be09e413681d505da0dd403d420d8cba091c3c38a7115c2426c3f381b50ff21ff418c80010cde1df45438a6105d6045c106802905e724cc14f420d94c21f6466f8961041a20844ed42df9452290454b8a5714fa0abc1db82df05d71f34063807b053e01a4014900d1a990b7e53e811713b6230c4b688a315fe2a3a167c65d048e1e1c32e82c78c5e0b8c29640218cba00045688021157e0b1c1678a4f0cd2384c54d42cf848e000a163c0010afe2b42010c00100422b4215bc273194d09be0f88db084cb02fc1808f0c8063018c82c826f1659008632e87f9159a0724527866f20aa2a6a000c753004200041328a9b006219743b8876f0ce219ac3328a4f159a2afc0e882711816331436e86cb17ee2994081803d158e10c40638a8b092e12542498ea313e61f341768a37008e29e41c083af056e0fec1508221020e07540f88aa9123a026c7cc88a10b2a21b41df42b794ca2a2c53c83af1342230c46088a310da24741ac835b045606a42c342ab851a3242151c4e509ba11da13fc0c5066615bc21e42718d0e09a61988fdc842b41fc777414f887210c473b80691d462652050c1150a5d009e1f28026806300043a9826515361db4010803103a2053c21c843111ca3a8c545881d146e011c2b2832b0eea24e449f893710da24344678b01085e02840e38aa91266309410a836505da1f341388a65070229e448e83af134a07541ad80c90442165403886790d0e1cf47714215849e00043a988e515163a8c0e889a1004201ec0d1825914ca085413483751a9a08a411e8a79158e0ebc24b84930b0e0d82134c1d503e2086455f8519053e357431d42159c3e3d6c48e81d51f550286000875311ca2a2c51b832b04ca011c0e882150162031c03d80690346028412ccf61066207bc7d540a18a6600043a98265153628dc2b289a1004229941cc80d30b2a358c6b080a109121be210ac1d106ca1f345328aff14f1053e01881d10c6200043a9848f0062051c5668bf7157e099454d82c103a200842c78315158e12540a7821517ce243c486883b127e1dd418c82c70ea62a6c55f8beb019211142998a371d2230c47298a6507b22ca210ac753038e14a20a7c753028e2fdc18a8d5d158e2b3455f82c103a2135c717805d1ce609b4532814f018a28dc1928c17127e24345848f3703aa10ec1ba82a8829f1d4c5fb8abf03a2268476882b70f9a2a2c2238a78828f0744343862e808701742974031891e010c01881150a5e186c29640d18db6173c0684115818e040c31881d31c5e01a4068c51b09b100c602187530002293c1328a9b0eda123c21184390862034401880b1018a149c063852500f60cfc51b8f91020601a456c81cb01920104196893f126e250466288b9119e24ec55f8d071f4210ec3028f390aae3b8c3a589870e8e)) (q (ReplayFast.packedGroup 6 0x2b4c0218075122222a45888a1f075a102c53b4075974632ac37289471589010e03b800100422af406b8a631c0228d42428a99001629348288aa71b0e031c2b48c2503a6093c294843916aa3a8c190834f04c2386470f838104d6079453b400b8002008403b80d714c6121454c8abd03a2002c29782ef1b0e10e418c8341154e1f34544804314ed002e0e8802100ee000406b8a63090a38040238a351532123c03a8ad100162acc55e80c703562a9c2b48b550a523094751807b08721d44501807f15a62a2418e814d03aa3de45658687041105360008a89049e2b446a6837514ee08f41c38ac5092e124c0a641ab818e07440008e01146a298c2428a99157a003c22280d30ac230c46c088f111ea075448688a9035610e4034843100f623947518375047609ac59282e68357031c000848f014218c46c281ab1595035e03b800100162acc0108abd001e123c06b81d1090a380410e8529050e15a41328aa6843b07445268a351532010410e4287890a0284348862a84cb000403b80d71c0228d42428a99091e002c5598021157a18a405083f3159639fc56940d780ee121415e82c9091e01d4000826506ca0cc47b08271018e0e047bf80d7158a3e946b784391f05035e0008acb15a21aec0008acb153228d4568800b1566008455e8aa701ae2f9c2c88ded121109960008021149a0994318862f0e821a42132c00115320af451a804100162acc0108abd001e08762118a9917760fcc3b48ad3154e26a42c484451a3101de010826500ee0b241cc83690b9e0874139c6310c5e040c7398690843b000403b82c907320da4010800b04ca173c10a8a891c5e33245598abd001e04542be8a4d1c261a143188bbb07e62b2c35c876915a63cec62d8aa6819f02143898ea480ef0994000800b0042298c03b8a99073201760008abd022a29340f08ab3001e123c02e80c5018e28d431883210d7236140818ac520e22b2c24b84950dce2424488891511521a7417d8b11050e033c06980cb00962a9c0d18147848201ea02ec48f0c6218bc02e82ed1d46168429641158d1a2b7a03bc00114c609940108abd00ee111408a8a4d00d628d461888f1121a00040a38e2f159625340d5cbe7158904568288a35018a0ac203bc00104ca00845538077043a123c010826508d2045204cc04103c20c8400780990426033c065888311022cf45808e0917460aac34c81ab088508760008a63157a003c24781d118da0d0453b82ef018e18c46c284d7158a23945a287ef08763b3c569407780022a9c2e7800104ca01dc5628fd11c5d01de13284690042123c03b81158ad238bc29681150d22406a03bc1d10002298c1328db5146a2a2418e80470b6e123c03a8ad1028e15a47178acb0a5a1aec80d863100ba09b4139807720d2087453b81d5075e424468e82f680ef00040108abd001e123c16d821914063d8c5698f0700f601dc8024265800210dc21c84310a4e0f0c54c8ea306320e641b487cd1eea0bb40348a7707020174135824f03cb3a8c000800b1566008455e800f0ea213fc56284970926053453183f30ed22b4c55381798dee20fa0a6ca89133a0ebc0218c4315a62d9c37b895919be21b40f28264808711141d783eb1ed228d40358a4c8017008462781050016172472a85c503a6010c56c810300ba0a3c3558eaa808702bc7fb400b8002029c5698021189e2af4007848f0b5a176400590571e921574297843708622a647518043158a1bdc65087c6808702bc3d4400b8b5a35ec14f800a804300840a6877f091e010c1918179038b2d1475141799926010a0a9c3af14ed010e0008aa706fe28d40a680210cee19e454c8a4d0896298c021832101a601042ae800f0002123c05885230212368442c885303b222e421782a316be35842ec817902a5010e225837f029a008433c8001154e15740af82ef00860d3c1658ea30fde23e421885bd0a5d010e010815f089619e41bf814d0ea21d7c0e28b370c62010c176415f83a6189c0af41c5800228d41a781c505de0e660e98e2e86ff16040a6434b85922f6a0a6c48f00ea05321a4c3471d790c8e3b2905c85d701ec295417980020c8406981091b42214c0ee842f16be376c2ca88310095053600082eb004219dc54c8679149a0c8c51a8041012a19cc007848f089624045318aa70642034c1a280b1018e04246d0885910a607540ee81d911722c0421782a316262d7c6b08c3102f2176421d804b184a2d1404d883100ce074c6a68595029a2aca1a2c43d0a5614b41a784d30862189c7ba432380020bac0108673159619e45268ad1001e123c062861d06862a2416e848b0a5a190c3af84d30c4e188c56987cd0d5e29dc2838ac485d719d401042dd8ea23a8c16d8ae8859f15ec2b6890085230214040904e84cb161c1ad402180421d447518431203618bc16e815e837f20443154021804206fc71785d32036149c0a741bf8002091c3b38a630eca2a9c3af8ad31e0e06fc51a809501a61c6c2de8ab2837f1d3406fc0c51d0e017e2e98afd15b1008612380010ece298c3b28aa70ebe2b4c247802115123c1c0df895b114612347008a348043091c000805f0ece1d943af874d0442025406f8265052210c403d814f033a059c01087dd11f10a46315901b1c1601a2132c24700021d94553876714c628d406980950ebe2b4c24780650872) (q (ReplayFast.packedGroup 6 0x400e81ab15950416000801d149a298c51a800b0e9e2a648288abd181619cc027820d1e410286000801d1596002c007810514ee1e543cd8ad3156606fc55381ab15320284339817915790286000801d154e06ac54c800b0f362acc3ca8ad30bba1d3c24785191c5e38040508a35135210e42188bef00d238743568a63018e3d141768319149a072c02081311e1a059c064818d1a9d06fe2b489330206309456c806703a61f3431884310e8e01ea082c001003a2b2c08283b50fd62b4a0d5c963022105ce3428426820b000400e810519c22b4a08cc6851c2504161a88001003a2b2c4ce800b0e96123c082878d050216f45688aa7070e380405082b31a62146421c8a3508462a644d48069060e051408c8bf512b6256407c889110da36a41ac822d0d2e08ac2049091097a0cea08cc001003a2b2c005874b001e1b9427486f70d32159c55e835911ce4054457843b11ae3e7c23741058f660d44000801d15961a4c00587f30f3903fe000801d133a0d6c1ac8121024608b406dc22b0d0100762c1801c81af371c40b401d815a007433a8bed01b5009620b84bb165e009200ec00b0e9e03dc7fe800b0afe24cc06d87f90ffa1fc419a87b3003a1d2c3a7848f10b610f461280670042074c62b879d1676386421883c304d601ec35989bf1ebe1c9427c80d713063b6a06dc0db00161d3c40e80b881b70074005874f001e036c07f87970f363efc0d5811702323ff43fc87fd14e2290c5528a7f0d7241ca07fc01d01b603fc2bf87f912661ff45528c0f03561bbc14f8675154103fe00e80db0afe2a3c52c8a2b00161d3c007895b12c2037445188d710423ff43fc89330ffa290c4bb8aa5184a29fc02082af1b3a093c1db880d07fe391472e8baf004603fc0ee886f05460f6a06dc7f1037e05cc082801d00161ff40f1895b181e06ac3cc80da83c7034c45180f9091a29f46c18a8081b7034c3d9879d0afe1ff449987b30e9e3ff43fc829f12ee19d406d87311e3506fe0b9810500161d2c3cb879b022e15fc3fe81ab18ba256c4518f1f0632327c4bb41ab8ff203a20b9c10500161d3c00787f10afe28dc49987fd1ffa1fe46128a27144225dc6f181730f2e1e6c5188507022d05ce1db801d00161d2c0078a2d04be25fc51781d50cea2c5c630414d891a2e745fa4105803a295c3f8857f14461584005874b0e9e29947fe87f912661ff451d8a61184a29544bb824f020a297433a8689053e25740748c0f0f363172082ca5512f2002c00786ef020a31fc607879714bd0416157895b12ba258406e8b8f125220844068d2916ba0e2401184bf02e500763fc856d00161d2c3a7848f1266309403381d308a6007415086751a0a29c414f901b13362c9a00ec7f900160074082814d0f0215b44998c250e9e29c414f901b025a2c9a0a6c56d0e9e31cc21e80c7184a315c096d0891ab504165b680b9003b15b4005874b0ff216343fe8c11003a31147088b551aae10e422986210be604140034125890628da082c74b066a01ec3ac8cfa803b002c3f887e70e9e38bc2de85cf003a1e74010c33503a63874173401d8daa0cd401a400b80161fe400e814d00420494096800b14ae2974511848f14c21f9c0da810514b215845f989ad0bb23f3c52d4105803a00840a68a5d14c2002c092810514ca04b4023900914761f9c0da86ef001e123c2b681bf02eb297c3ea817516ba089a0bac92712462e3c4678f9282530b4c094414d987a002a076c0bf01da3712096c583001501de8418d5a803b002c2c1800b02ea007417881250042011c8048a21148e25dc51f8a4100ee290c1f583b7015901de00e812d00420bc40058125008e40240ba8a3f12ee291c123800f091e15b43f381b5037e0edc5248fa7200a256c21d88a30aae0324722401d85e2049400582470042082c03b801d0ff61a0c82a814d20a5007600e807704160bc4092800b048e00842478175060a13c482981ab0ada41947ef82dd018e0bba0dfc247060a1abc3a888e11ebe0e94281855682eb1ff4005401d801601dc00e87fd150d0076007800b01d206fc5d189111152078403b8125020a008400e8a3715160c8417d80c901a62aa439585d90fd20db200ec00b037e01dc092801d0ffa289a00ec00f01d22e8c5c789270d8e244445481e106422c4417d81750ffa2a1435d847d0e660a9426e83db10de239c26e84b903c2003c5d1891111520c8417d8001003a242448a869d034e026428741a7834e008a0dfc00b00ee00843fe8a8280ef04140058021001e01dc09680e9037e2afc55c8abb0d762d7449188cf0fce21f40da41bf801e01dc096800b01d20494178897303c22e8c48888a9175e02b20a6c56d05ba2da2096c7f9001501de005824700ee0c1434181be80ef002c082812505e225cc010800f091e0c1435784f10d6a1b9403b8a37157e2b3454d81e117460104096407784520fd410582f10356045c03b82af029906ae1238902829b0e1c67b412581ee002a02ac00f12b625645c7886d0c7618e41ac835b09ca106414281a9024a048c20488970956015424d40d79ebe0fba03bcabb14c2292c58c8fc880eb124c24b800f0246161c09086810df6078a021c6ef18b5002e0008021157a003c247807701ae298c2428a991c0228d40058a4d03c241441908aa71b0e15a40638b55184a3a8c03d81d31406) (ReplayFast.packedGroup 6 0x24453b400d80020074005800d0f122b4c51a809900ea2a9c3c78a770f1a2acc03286e90926125c24a879f133a37845d08959019a21b448a8e790eaa20e426583530a8208bc0908360801b000400e8a3515a2017454c80a114ee0034000801d014e2acc07280a90002007455e849500ca1aec04c8075154e003c1c380db2122253c4a480dd114603e433d8aff1bb603fc53183ad07623a6c1f08a4d109e010415783271959036e1c38493092a019435d8099003a000403a8aa7133a002c3a5800f0b2216ec2c98f9914c6036c45788b101ba03e44948ddb0a76162c21d847d0e7617042368a4d064e175a06dc001003a267407f835f07660ec406d40e5800200740538ab300ca1aec04c8075154e003c3738ca117ce035c2c889090192034c4488a6321220f64544400d8002007451a80a114ee017454c8075154e01943948ad3001a2af45f3844506e20392006c6930016000400e8a3501421e742de858f00ca017454c809900ea2a9c569800d0dd229dc56886bb0e96003c24781111512046c526894b029a298c08a8e77096e053c4ad8da716a60eb42ec8b7b16fa16ba0a7c8d701f213bc20488971b32126420c8d06829b0c8478f8b9d197d0456005874b091e36241978b57039601ec5a2845b168e1cfc6b2411180ca1ba4000801d014229dc5688075154e003c283814d149a298c068c67904d10286000801d00ba2a640328ad10d76026403a8aa70d26002c3a5800f0f2a1e6c5698ab30dd206fc5d08abd0192034c5318cdd0366293462d8a8880bb0194000801d15a21aec03a8aa70016003c2be8ec91a62044421b8e13090a24cc55e8ab300ce074c34685b70dce01745268a63042a2a2462d8c6b15a61e5453b4099803a000403a8aa700ca002c007848f0aba026455e86e7014229dc3ca879b01a22b4c55989331bf226a42ee8c2512b610dc73681d3171e14b40ea8bbf1a9a10ec15440a181a20282072ca89076a24f2068c0990aba0194394801d00161d3c24580c500d6037c657852c81430194000801d01322af4373855d00ea002c00789a91a622acc050878915a21aec4998111090a10dc03381d30b6e045402e8a4d14c631ac10a8a888143007403a89a906a21a4c005858f10a21e7204cc01d013201d476487b51351026604c855d00ca0074007800115a21aec4998095184a01ac0628e0100ce074c526852d029e16dc3e681b08133157403287290d260074005800100521a5456987890f2a2b4453b8933012a01ac0628e010c3a2934296814f0b6e0ccc048ca891b86298a03ac075012201943948693003a002c3a5874f0ad202644998c2515b2019c0e9901b04da2c9c13c845305ce149c0628c21012e07b42028e371e5e01c43ce8dff06f5025e0d08097100102662b48075000200740488a9900ca002c3c787890c8e174453b8ad3146a14a4374843901ca01a45c1862d0fee06ec0e78a891642293203ac001003a024454c899d00161d3c2478075157a0a8433c8a4d0132029c3c4879515662b4453b8497092615a449980710bea30940648ef7049e074c095864d0fde2a241c380a1146a0254020832701a202c403d8109034606e442a8587045233c2068c01d001619e43a78001068a3d5474040a1818a3d547da40998ad20074000800b0e96123c04c8ab30f360a0204cc01d0002123c03a8abd0542024403287290d26002c2c780990f3a24cc612806703a61f34062807b1a9a19347328edd210e3bda04cc01d00022b4c000801d00161e3c53b879f09260194374899d01ca309412787f715120ed45fa895910da054a03ac001003a024403287290c6a1a446278ab3013215a42e885290872188c31380e5184a093c00e800100161e24569878f14ee1e7c249899d01a201d411480a115120ed40a9c75501fe0e141a940a187463b9a03ac49500ea0282068c06500161d2c00788af10da2e3c4ac8b1c80eb18d403286930b2a164c03a8d44814300041b088390a810266000801d00d628d40e8806515a21aec31a809115321ca4005874b0e9e003c2b48933184a019c03f8a890132298c18e80a10192034471b85f70aa210ec4008e430f2a054a068c01d00021f345798a77212234744d240a18ad20074005874b000201c42ab8ad31e0e10ec49e409980ce01ac02381d1003a0d9413982591ad1024603287290d260074005874b0e9e0004247856b084e10dc1208609174e05dc296885100f6072c02e863114c6405c13681b9182a30444304065803a000456580d102e6078c0324075800200744ce895b12b22e3c44a80750b310196000801d153203440508a8915961a4c4ce800b0e96013c55e8091149a079403280670db610e44e38ad91b6a06ec6278a350132298c0d987ed0f39079600e800101422a24005874f03ca000400e80a11512002c3a78e771dda28d4565804f0122293455e8a9901a21a4c4ce874b14c602640dd8f21018e08340818069189e18c415f8b37086209ec03d823b046a1e744ef81798aa2363c71c404f803a002c3a78c0b0ce601fc73b85191dda01a40638f2116ae013a068c001003a02845448acb00161d3c553817903c6034455e8c0b0ce601fc73b85191dda01a4733810481a300740008aa700161d3c31a809101a239dc776810503cb0cbc4e9821481a3123c21c80d083c7000400e80a119d506fe222803e82f3))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc33a8965000e3aa44998a71053e2b845938bbd00f500be2c18a5714c219d407b8a2314b215843f38a67004a28ec52a82470072296c017868912b900e607b8025048e02ac2bf87871476288c020879f0fce295415789771f7e3e1c21182db130200e47138cdb118a0fea0bbc0010b2d05ce21c816482a725a4831414f865a333209cca2d14de0c9478f83c11b3a1b62096c0010d3504560a58194822338bc5d341059782349c74c903705320dea07fc5f3207d0396102820705360a744eb40ab8fe202aa06fc2f9113e0422056c0ad032502be37a81dd19bd02b61d4886a80b7143c02d88ea815702b470280ad0afe19d41238885015a091c3fc8acd01562aa42c18a9b146e15843fe8a8b0cea037c527868912ba1f9c56a8c951cae369c0578a7081bf072405640af815e2b1a056c7e70ffa02b464a858301562afc7d08a9b01be2b52056c58301562afc7d087fd0fce2b5454d80ad1e06037e3fc893d159902b655f80ab1552160c3f38ad51e4e00b43fc8acd1916303449840ab8ff21ff42b685830fce2b54123858d015619d434580ad00aa062c80c85d30f324192056c0ab0d1619d40568c3d0e9e036e2b6824712660cd461280ed0862315a056ca8b0b1a28dc055868b149e0c9c56682af0cea2afc2b687e715aa0b4c49981cb184a2cec033802107023c0c7108c708157091c5b483350156160c2c6824716d20c642b687e714ca3254066872b019203c4041817d015a147c5fe8e2f203617fc2938e151d522bf2066c2470c1e17cc2fb8055000e0a6465940ab8ada02ac3078c4501972d5403d40ab848e2da419a872b0192091c5b483190ada1f9c5328c95015a2e0405180ab1b0e041c57e8a70815b1f9c56a8d5317c61ee2054c2951f7902860d682028133249448a80011325024e166884c81230004089405d8baa314c2e3878b047a36ba02cc5b90b760cea02ace11025a3112029c247183900b601687fd150100b601680ac809f07543728d46805b03dc0128a450fe22ad44c68a2d064e1fe455882af005a2ab433186ef00a60bd43dc87b7009e2dcc06e88c5124e0e2481587390d8e1b1419d8542809f28b40128a4507ea00b42c18a9100821fe45588aad0dde014c3dc83ad064e013c331809316c9014e1fa87f1004a291451683270ff22ac4016804f155a1bbc33182af156a26344ad895d12c203745c78929104234a481586c707121b141a688750ff22ac41238023066a203442f8a90809f296c84b8dca805b15fc33a8025148a1fe455882af0fe22ad41fa8a53212e160c548866f05e62ac455780e908ce369a012c68b04d2160c1239007008e0724804401d859600b2007d07b0c590036377861880173a8c64940098ce61322000c001001e002c00e899d001a2b143c587910f321e5c5688ad314ee2acc0048a35009e2a241da838700a6235c02a8095004a34544ac889110da0d6c1ac81210b26424435c84bf04ae3004507833d00b22a645268873034e2e42012cac50f2e2acc3c88ad30e96176427385dd004a2a9c0488af70ad204e454c855104fa293202ac001003a002c0068ac50f3229dc3c88ad3009e2a241da879715661d2c3a7848f157a0174531805517ea34546e786ef0bb22a9c2b48acb182202444998c250aa21b2c5fd84c703a63f44135823d0f7e11645ad405580020074005800d158a1e6453b878b15a2013c54483870f222b4c1da87971566123c4ac805510da1b943778359159608a4849405d80ba000400e800b001a2b143cc8a770f162b440278a89070e1e4456983b5001228d43cb8ab3133a0c7457f8c4b17e2367455381e70192032c0488d1512b2258402a886d104213a41ad835907f60c4c204812104a2124419d40918bb21d6a029c001003a002c0068ac50f3229dc3c58ad1009e2a241c3879115a60ed43cb8ab3115e014a02ec001003a002c0068ac50f3229dc3c58ad1009e2a241c3879115a60ed43cb8ab31142228c436805392b60d6c2ca8d14809f000400e8009146a002c0068ac50f2e2acc3cc8a770f222b4c3c58ad10e961d3c007848f00ca29340278abd0122298c1e081e100ba228445288a310da2254486895b174618f437286ef08762b2c3658bfb020a1acc55382290ad215441ac85d90f42014a048c04f00161d3c000801d001a2b14032848f065e274c6c282150872173c143404f80161d3c000801d001a2b14247804f065e274c14f8d85042a019c21c85cf184a18c403fc61f1abd013e0058001003a003456287910f163b240278009012a1d3c03287970f321d2c47c85691266309414f8d8500ce074c7e8839d068a114c15c852717fe01d667e8e3880cb120421c807e80bb0c84588400980161d3c0328001003a0174005800d158a1e2c03a8673157a1b2c0358a4d018a1e6453b879115a61d3c2478a89076a16047008e8702be173c30e800905da0c64531826b03c21acc3728cde80eb08dc02ec001003a003456280c500ba0a7c0318e8680bb002c000801d0e9e017454480659dda08842e78e7680bb000400e8acb00d629341578001003a002c0068ac50f3229dc3c58ad1070e1e4456983b5018a1d3c24785811c023a1c0af861d15fa0bb415e831904d6298c1fd86b3117e1b94850400d803a002c3a7800100ca00342c087b50916031440e8ad10b6e037c2e7815f149a1aec3e680091e42) (ReplayFast.packedGroup 6 0xb46e7896110420fec1938a29001a28ba010c0f70a66000c08b80ab070e1f9c0da83b5005e25dc6c588c3117e228c4678dfd15fe32fc6e78675017200b417f8a70802b160c2bf8015005a3f1402a909b1486033455240158b1e000c08b80ab017a0e1c3f381b5076a160c2bf824701ee008400a888514862a945158675055e0c9c55083fb0dde328a010c0f70b1e000c08b87e7036a02f41da8583009202ac3cf802f12ee036c5258aa5004203a43ce8cdf059e33d206dc57f0006045c3f381b5005e24cc612824f01ee25dc05580bd070e0ed42c180cd148625d4510896d00420ff41fd80e91492063c0c882a70d761a0408940cd8afe000c08b87e7036a00bc49980f712ee02ac05e83870eda362c4f388bf12da2a84467867517ea0a7c01440bd8b0615fc00180ab0f3e1f9c0da8a7d150e28fc05e802d01ee289c0668a7f002a336c4bb8b8d00421e7448040cd8006045c2ee800d0ac232ec5c2909b005d02f651f8a870b0615fc3f381b50006045c7e2805514fe03dc499909b144e0a7c017814d15090156123857f1f8a1e1c7df84390b7a2d546a580030b1a17ac7ac8281031202f403040158b1a15fc055879f0fce000c123893305923094033875108a600543ce40359bc60c9c52540218ff215cc123858d126630940338453002a0a7c7e8867500aa1e041e140158ae624cc61281d3048e304419a82c921362eec4b284eb02ba036c01a823d037218840fc8036800740a407b80030ffa289c0668a83002a29fc010802f147e41442c18a7c80a706bc7ca40038eda000c3f382048007160c010802f076e03fc4ad805301ee033402390090ff203a47f2830b0afe2e3c4518021005e0edc00a80cd00a6091c07b80030b061b2417e8b4881ff033402987f91f4d02e607b8a30802b0054218856d01fe2d541658e2f0f02315a00ac0cd004200542c1868f017205640788083030e118c6b541598ada091c4cb40158ada0054051852b0ba60054051815902ab3e3c0344015802a0b6435440158ada033400a80a516e2062c446401582aa091c509879b14e600540c1872a820b0a4410040cd8596041406689810059041635c867514e10336010802f0fce06d40e48199048e1ff44bb87f900a615fc0828ed312b6256445188950b0605dc2db80cd041a19d45aa820918c1033612387f90afe1f9c01081c90332014c5aa867505d6410c0668f88820b163c3f381b50bb21774082895d1252160c3fe87f900a603a40e4820d14fe290c55282df16b908362bf80210392066412383a10e5635ac4998bc11d8e19d4612812b14e20e4c226410580421f9c0da82470ffa1fe402980e90afe07240cc8c0f0f720e843958a6b1ad60eb44998bc1184a19d41c982d70209082e62c836e841307545d782fb204629fa00dc4d7003505662b6904682ab05540ac8c44804315fc19a80211c5e31f474180c71849008616880670041081e08b8a76840b06d456941e38dda3fca0e7c52f0aee10e43148ef08273275c1658c550d9604e4357804d1791065619982c91afa19f46dc418b8ad6346a0b8c32f05920c3a02ec6d100ba072c778843919d903067618550805b030401681ce82732e6470e40c1832a0304540402d83c6062c104893f16e604e452d82070ece18d40ca8a810316081415781e3152200b4559866b0e5224dc4a188cf10420bd40b88f1d05a2082c60d8d96841706540168ab31502078c5488139031619ac10282af040e18d45b98937119e250c41082f502e20eec4948a5b1ae2142c1f0884f195a01040f68a2c82e300ac3dd8bad07fe05c41ed83e110ce213c7ab42078316078c55686ef041224fc49b88cf0f6e243410387b884132a440168ab30cd61d4c3ba825b1569081e0c58aad0dde08140168ab303c62a440ca8a8107760ee44948d710a16087c107420583c62a440168ab3031619ac09c8a5b032a291413481ed06ca0cc433c8a2d018e2ab42b28c17126a24fc78e890d06063b8454f82038ad230920f6c5810666187209cc02d15661d4c0f18a91005a2acc0c5866b032a2a041db831f156a35443da8a2d182e24dc4678da7155e1b44490813883cf0bb417481d10575078e0168ab30ea6078a0f2c42905d5073e55b802d15661f840e741e39aa212120eec0011031062e55887f303162ad20e7c75315690136122823f009a001c2508deb08e5070e1e78966832b062c0e1416f82de06520e1c7f7156904e658088cf005a2acc6ca813883670314743839d069106c65c582ea818300b45598329063e0cac5228a5b018228b20d6c049170d062e0168753156505d614c824a80ef0ce40358e7080bf15dc292863080731d7c6a3402f852603dc01780390fce160c52b8a2300be29642b08a6714ca297439489ad005a15fc7e2830b126629c40e18c2480bf00bc3f38a67007229740128a3b01ee091c02f868314c21bbc03b8c1d0ffa29544bb8c5d1c4e336c1578e2080ef1f9c533802f14ba017c3418a610dde00e453280251476160c52b866902e9017e01780f70b0603fc03b8d5b074a0154293805f1c5d03fe1238b690ada0b1a01cc79f015500be33a87f901fe00bc01c808301ee091c0c5856d074217dc59989331d4629c428f817d053e30945938bfd0a4e406a0c5cb6b005d03fe07b8457005f1fe43fe802e80731ff43fc802501ee091c2bf802f0742)) (q (ReplayFast.packedGroup 6 0xc58d42bd8fd6081215ac29d022603dc07f86b9059a03a407387e10ba208140d78da712b6228c15a8b550a5210e47788d7d1242122c49982eb1d461d2c1038223017a029c03481cb05ce0be457f818f043203240668f630aaa08d401b42b58ba215a42c080cd017a2bfc4908206853b1ffc16687f701cd09260d582cd10a2039a01dc2e905da07440ae40278ebe19e4624807d03ee1704315871d08360ad401380bf00760c5a0cac7651c66304c077823682e71d9c0fb8904826f05643d980f7035e078407b8113057e337a007cec9181619cc0b2800f0722331409b83d1079e23cc6d28407177104de339816505b218ac6628ec9026e3c540b9907d190d05ce0b282d91c661d2c1bc813115b104de042870f11e6014c77e8652801f0e446628673079a1d9c148800f00a60dec09b81310e22413c034901509ea00c20b2c4310c550416764806b018a05cc124816503b6073c2bb8d21032a1d2c0e58627020a3182140c27102b108be0b9819484031afc35e833683271974339819283af35e47a98052832732ac055416d845e012a0afc29d0502001a067c2a91e7a00b2011cdc107e61e243ca80230f821fac67982d304021d8c16482b9019e05c474083171bb2196c1ba81cb0a96001c11a8e8f1d260bb2067c2d305aa3a6c10086b90ec607540ff800701de156c326862d0376075c166825a80470fcc3ca87891b821ae43b182c9002a064c74d82db02be020c04284db0e3a398c06782dd05be2d2c32d865102da1d4c56389a114f22b3435f86bd05e60ccc1888f9d057a074c31389af093a01a473d81451516008c19d83b107661022179c7891536293c0ea82e3146e3e4412d832d008224fc0dd8b7305e62d941ec802e85e70c046b280a31e3105b60b68aa485bf020c042871d0ec6398c35c80cf0ea60b7a171c1ed03710b7e74d82dd15522b3454d855f05be07b47c842df8abe3a6c527843b0ec60b2449f8937085e14fc06487ef062e0c44545864d06661a2451b40cf8e3a033c80a415f82be1f041f942dd9e12292c3388a9682bf1ae41f981931d360b746e0878905b61d8c0af8b4b19fe196c328800703aa197433b80e3012a3e4449f8b7305be0f643a98a8b159a293c54d8a37055e053a16fc763000e038c0ea87890d7200ec20e86310376075e3a9825a82bf1d8c164815f000e3fc40ff813f0cee0c5c1998d6682bf1ae43b182c903ae3c5444d86310c9a0c3c171815e83af19dc8378d3708a210d431681fd03a6075a16ec7630e1a00e480a86731fe207f43158519000e106c78a803b08f60f6475242db8d721d8c07382cd0e1a00e480a86731fe207f431585190836033c23080071e02075e0348c59048d033e27a87ed019d064e3e183f282db2a8c35d8aa880471d4c7848ac7134229e45458a4f15361afc35e8329055e157c3ba893f126e250c5b9842f10423ad401583ff0cfe0d344348875004614f429f85df0876064c32d81d5029d008e4348a9b149e05b47d9840901fa053c0eb802285a7009c38e87630402117c184855a819f283c3398519019d0b3e3a982cc84b7096c51b42cd81fe1aec07442c789fa0aaa160c3b302460d6a15fcadb01ee0c6c0ac42bb8e6a131439c40438cc6010a03bc67900ed013610e804c848307d412042b98be629aa159c58f0f39005e2c780168563163c25a42ab8b1e12c2016c5b300590aa62d6802c854f16c4016413d827a00b2152c7dd005904be097802c826b04d4016413b827600b2151c4a300590a76300802c853717c401642998bda00b214ac5eb00590a4e2e1802c851f16fc01642878b7a00b2142c4ad00590a062fe802c84fb127c016427b895e00b2139c4a7005909b63c6802c84cb1e6c01642618f2e00b200cc7650032117471941398f3204e2057c3c7015d003e00c800e80ef09a403b425f8cd231fa12dc4c301cd096619f80e684af1834308425386e60d9a026c799009909462be8776839f076c0e7414f8ce2053a127c2c101cd03b63b480ec81d71d9c0754247817e204a120c07d085508fe000859c847700dc78b4237865e2d1a116c6790b09089e2be88c884431e64367421d8f321c1201cc70d0071069e12981a6841b1b547f442098eca3e120b5c79102d508063af860683cf16bc016401f8b6a00b2001c003003d072600181e6812f000c04b404b8006012a0dcc003135102560018094836b000c7dc41af80063c1a0ccc0031375063e00182608313000c6ac417780062ed20aec003069d05660018a4c822f000c4ce411380062a2207fc003158903de0018a6281d3000c56540e780062b4206dc003153103360018aa6817b000c51a40b980061daa056c0030d2102ae0018abc814f000c7388a6310122a2202ac79507e50136358804d0d5d00d674c8ec4805f000c5948a88804b000c400402180062a9c6ac8b5e80071ff40014015814e00b2006c8c312b600ac1ff8bad133202b2001c7f9004a005400181170fce06d405e83b50b0615fc1238021001a378c54b80350082158402a802f110a19d47e28ee90dae00b202acde30ac21f9c0da857f0006045c07380d31a9602c406f402181ee1f9c0da85330006045c2bf8247144200843c3909b063200bc78f88a312b60bcc74e40218fce06d433a8fc50df9003607b87e7036a000c08b80ab070e0ed42bf8247055e008444286751f8a) (q (ReplayFast.packedGroup 6 0x3784543407580ea2a8c552808914d901d62ee8dcf1a2a3be46f08a74805f0174002802f00ea06043a7878f1c02011c0dc81b114ce28e454e8aab14f6034c57f872711522b044a18be514a2043401d41b180ea060470081b904da1d3c017805d000a00ec3f987a5018e2b6432e8775126e233c0e681b0830306043d841cd8bba3b4a0d8caa314b22a941db8da68303099c0e740759d8215a42948bd1018e1fcc5aa8c2517062b6421c8ea303a61ec483a818f05ce114c10c8c2102fe01d202ec05d01ab1ebc0c0405d80ba1744677405d83b6017406a8211040e1fcc0d840d58226017405e87f301aa0e5c10381b18fc2009c07f8113040a00a40fc41819afa1b7c5cc40d58fc2081401480e9004e03fc7f1885102b2036c3378b5d124e248c06e88cf101a06ec06a8b8315b21ec4056826d03023784066405d83b607bc10281cd0f1633bc36881cf00ba35f4172805f036107be0ed8789039e031c5c18ef10f6210e45ca41cd8fe603dc08983b701fe009c014809082a70ed438d40058f6a07bc0a981d116ea07bc00282c9063235f41a582e905ce031c03481cd02a507be00281ef022507fe03480c705d107e61da809083df08bc05e832702b20d940e88fe3018e270c6be412983de04a20fbc003012107d615f8add02250016053800500d60afa0d1c1fd0251065e14282a8821b031c507867917ee10e4218806900f607c415b408d9e260432032c1d11a860192026c04d0119060e132838d020a364c0e1800702762f2209ec13502e626dc09e417384c209ec3574011820a09cc716802d0552060c00841658aea0592082c7170209059601b8fc082c7142c3798bcf0bc904be38f81f4820b0a1435740f3850a0a6415440c3984a030c08340cb84e60aa204dc6630cbe0562042c2870909020e4ac8031922a04b2013c6b9013600c416680e70ba21f8410280270f62112c04180cb0ed234cc2b48bd1182234245aa823b1e9e021423140cb81561fdc089802901fe174407480cd10a2036c3308817088a243480e895d076a396c6fc82070bb20b44730839b05520a9c13e82a30276094c09e8163000d020e35c809b00620b3407380ff004e112c2e887b107021f843fb8113040a00a404180cd01d2056415780ab0cc61f84102811710a2036c0568817088a191c488890d203a02f4410895d07720eec09784010bca0f6c0c88200810717443b4856917a2342406540278fc2081401485d101d21e3c1038173030205940418085004e065c69d8b550fee339c082807b01e60fb20cbc15910a2068c06d41658fc2060442880db040a00a4074816502b2065c0d1c581017a1f8410287f700be044c0dd8b20832f060442887e10ba214a469d8b551e2a01ec0fe8b4b02fe1c8a0c0c5d1057215a45e88c11000e2d540ff817f80f624cc1ba8235184905ce42880db0f1e09b43f0820501fe03a4055866102e61e9c1118fe3015905ce2ae8569056905962e086791e2a18aa013c0270cf205ca097c327025d00fe3b4813f007d04be3fb8112807f403c18840338ed237a41848b4b19fe221a018c09b0ffe00c4019803f017f01f405bcbc50ed206ac2b48d8718222d542a88d5708c61454310407d8fe60a542f980370bee17d43b481ab0ad2361c2948b550f7e3d3c68481f90566072c495403f813600cc01f82bd019a02ac0d580db0bb203fc0018c7512b62e3c10f8280807f00cc07f86b901361ffc01887f301ce1b0c05581130fd60814001827102b202fc10382d1040e03340d580db088a19a410f900500fa00fc48683ad0aba06e44ae85290a562d546fc8439018602dc1328c2e817f03340558bf512b62e3c10f81ab01b500fe31c9005007e24241d68265122a0ddc79f82a880fb081c31c9005121224341dc83bb122a25746eb8df90812099415482a7111e123c0ab86a10462068c09e82a31fb234aa029c0cd1bf22e4c10f40338ce614640fb86b901361ffc3f9867304ea0204029807d00620a443868be9181601a405f8197118e00ca05fc08318821d9c327841b017e1d4409783dd02fe0dea097c2b30536079c0978c3903020c5a019c16500650a4633982750102020c6ef82c30e92147430f8c1105b109d63888ddf1fe2001c28a8eb30e9107de35c8cc482ff05fc18b407d8d72026c3ff807c81d719cc3b387111bbe40547f888ef1e2a116c744407d8ce61d9c0d58c0b02ca331405f827519aa1d44034810720fa3184148824703ee0b0c00387110a2a1d22018c7f301d614543ff809b0d720b6c042870f0ce601f43a4803105850b6e3f5820501d60214041809b0d7202ac00181ab050e38bc16d8769047617fc684874705650b7e1998ffa85b7036c0668df90bba256c07c82e30a6d03ae307809b0d720a1c71781ab05b615a447e8c1105be19cc07542df88c6074c69542db83560b6c0f680cd01b606e43f582050bba1edc4ad80f90b1202ac0e98cc485b71b9416c800305790b663b38be91e2a405215ac1bf01990a761478249852601a206fc41f1a2502d62ec82a6813703dc07f81170d72092406d829d02260ad43f980e705b2302c3398cc5141e059456c85190396056415f8ea300f6051404d810703923a1c2fd80cd0372387405e884701a6081c02080b5075e037a16cc6b9053a0ad412480ab0226036c07b851302b20afc33481e10fd602ac07b8205035e) (ReplayFast.packedGroup 6 0x106c7518fb5103a2bf405685fe816f1d843c89064812f07441b280b705a236b202ec7630ad201c407785291266017404b40b7866204a202dc7eb000f05e43a982690446099c15a800705fe09b416d865f126a256c4ae8961171e20d449488210c720cf4136865f14d20a6411782f31ae23ad4157825d09be11ac1c2805a800f1d4c1338179056a29a41118269000e06ac1298665016e0a3406f822f05ca0ba40f083e71ed2228c454853319be0a440e3843b12b6250c3728315126630944c78c1703a617641408d2b0aa20314751874b05b20bb206fc1790ea609a400382670356094c05b866507f201ac15f82811712317205bc72904e208bc3338267016e305c0f68280816f199c15a8a69044624fc49b8b73117224344678701021e0c2c68a8dcf0ed209fc2ec81c70aa20a0421d8565016d001e3a98269000e19940d58252800f1d4c06f828d04ce05e415a822304d2001c15f829118ba0f9c048895b045e1ae441a806b03d20622003c0df0ea6099c0bc82b504d20c541fc8bfb05ca0ba4451895b000d037e3a9826702f20ad4534822304d209c4117866702e60afc1488bf5200a256c41a87750aba046406f830482e709a4138822f0cce1ca418a833517f608c4129830505c62f94224893f126e07b445c890d119e0a04145815b0cad05a61d98288800f098414a853318ba263c5d686e50e0605cc35886af041e09cc1428169000e090c11c829d030201a20bcc75304d21ffc136865f05fe099c1118179051a0adc65e8cdf12b6078441a822f067b21dc035818984a6305c14041798ea6099c0bc87ff04d209b432f831d03da0acc1408f7f0462322c2b18c1e82f31d4c13487ff04da197c1338085050e094c700828102f2305c0c4893f126a243415b831d017503b605680ec866b09847bf431d85920cbc4e9831704290c6e0cf8343176d0c5e21c80670da60944155cad90c62074405641ef82661e1408181ef040310e42188627062d07be14386310a5e09dc03d851b0546357a099c287033a0e7c06381670a5e024c10040f3850e0984079813308ca0aaa045c08b149505e62b4829501be0a1c5aa852b03de1d2c0bc40ed85921da419789d31c3608540768dc5051e2d54151854b168901961a081d105de031c6c28064862f3a8c03d8f2086270d0c2b7861c83cb15f40f240df8ad20a1c2958529052a1da460881a10f920a9c0f38261188209f406f40cb84c20a3c0af80ca8623219c0b7430b878a0c2a0dbcdc9036d06b602e862080f301e42bc81ac82fb099471140f182fa03c2155c27b1689077e3b483a68363138c69a418d836203cc003415b8bce0f143dd410f856a373c11840b78cae01040ef82830c7d01f62b4852908722d546c380b70be601f43df82ab000e1b2c3848f6b0d661d2c1218f4e817709a41298231057e2f32030c061050e06c40c686cb0e1202e40b98ef280c3099414381ab017615a46c3829506260c44154815b018601842ff810f0aa50c4e1328287017615a414a81ee82b7040c0ad874286230a1c2b48b55052a361c1c580a318ee07ba187c2651699063614381b1027a03cc0c640bb8ed215a41438265052a06845e282a901760182184c799050e06c40798719000e070c8128245061103ce13080f28617178c3dd4309a09609ec779425b8ace26ac1ed4005800a096a159c00505650c1e0028f40849f00141274125800a04920e3c005038d025e0028096860b00147d04303800a31ea17fc0051aa50bf60028d5c81fb001407e4259800a096217cc00519290bde0028f3685eb00141b642f3800a3eb2174c0050c050b960028c4c85bb00147ff42db800a31c216cc00507550b460028b96858700147c842bf800a3c4215ec00508050aee0028362856f001479a42b5800a3c0a037c00500dd0a6e002891c853300144d04025800a0092148c005158d0a360028a6481cf00140734281800a28da136c005159909a60028abe84cf001456a4253800a2a6a118c005155108be0028a4e8447001453c4219978231da082c265020908462ee8c9c820b041429041b184ca06c2087c10f0e8904f609a86cd027902ee14a85710a3a188415387ff017500163fb800483370d0c0cd420188620a9201fc3d7007d07c60af8197832e0a9c09d8006803f2f0400f41ef85520a9c0308c0283b7009c6df80fe81f70a3407d4141920e02aa005c75f0e2a050450786b101522f5469b841f001635220e7c7070eca351a0e6c1af0f71013e4678b0118ba013c17b41b182760a6c15341a1852a154202dc2bb00b503063b280c0831b14e40034181854a0a9a02dc05b0e7104de0da813711421b944368e6a816b047405a417f89f60aaa09ec13d02761c220b0c1f10ca9035607f8027012102c60b0815700be14ba046c0f7040a02f41038f050199001606a8004811311042ed853a80eb0aac35b405f805a330c153400590a2076c002402f87c6005a002ccef03de00140c0878f0e9600bc1a587f317a215a40638c110a5206843d2805d0c4200dc7f18b55044605fc03d81fd015901762678452800b00bc1a581b9030209b43c7874b0592017400287f301121dd449f893712822dcc467893b00ea28e454e8a8d159e3f8c52887a5008220345b281bb03aa15dc695863100be02340bf80b1087206344af8c511bb9022632e826905b901d603a8a8514fe)))) (q (q (ReplayFast.packedGroup 6 0x21dc18e843900360aac2b486b900de2b0c3a980bb052200c60188908803710e400d82aa80db0a341928280807f0b2401f4057845e0cb41404039800e1ffc01c8753009f29a418f828c80731ffc003827100571d4c5348329045d00361a0899e800f1d4c1118007001a005401c82310316094c2af804f04da19ac3ba893712862c04217882100ae0a34044806d14d20a6c1838aff134a075414080d900e608bc157802b0c8101ce3af8679141e074409782251f8501b61fa8057051a094c2af826d0cd61dd44a0893b126e10bc5808015023608bc06782811626034c6ed8041077a379c12c810b07b6052c188405784a6157c136866b0eea24dc217893f16e624a400a863505e2034401187ef05e607b4129855f09da08bc1368a69055e19ac14081251bb601040a781a50506050a027c7eb001900e63a9818b04a600e4136866b000e003402b8775126e2c04111804f051a1fbc53488bd134900f6507803d0301015e3af855d012a093c03882b90bea059406184311f6a03040e98235196900e60038753044600340c5804f04a600e40ea805700da08bc5f2893716021fb414d406d8e1a19cc1048ea30ebe40545078db3025e040c649820b1d31015e3af870d202a19cc04a80e100e1013e129875f053218d417882c901a2008c1698b0f045e0b5408782910ce20a0404a8a690eea010449f894312522dcc41087eb04da04941798b6503c630fc0d286eb03d6143443c887f0cfe05a4039401f8462158c1a58280801b1d4c111800704ce013c136818b04a619ac03c828d056e007c00682310abe1b82006c2530cd6099c3b2800d12b6228c41a8c67182e1dd406482810aba093c0358ec10aaa012412b400d8eca094c33587bb1b4e1ee42ec82910dca003460b87750502157415c824f018a0594743855108721b5411c8c08801b2eb469f830b024e23441d4886b10921ee437284090eca094c49f89371282250c41a8b7311722c0449d8821143e319c0ea8eb7045e01240ec805714d20abc0068eb5070634b202bc0c90a6619ac31a83f506360a0404a8041196e1cb4696805702dd007e146866b04ce007c118855f0eea24e449b886d119e2c044be8d3f02b6369c50f8c67075201cc431889300d9007e146866b04ce1d9400f895b114620d4633877501920a542ae8554803f099c6d3801f052101e63a9804f04da062c129866b04ce088c003863505e2034411780df006629a415a807917ca047c1714079855e19ac49b88cf1a7e2eb4185807310fe01e208fcbe504fe025203cc93f106a2dcc5a8800c80671d9c133803304620b8c2ee8775126e233c21787cf0f7500ce068822f0ece094c133810f1d4200cc4ad883517ca01e404a4033875a1ee4372803281bf013c0128753009e09b40c582530cd6099c003811f04620b8c3ba893f126e24a4467897d02a60eb46d380df0521054e111826702b60cbc068822f05921d9c136829916f605c409f81fd01be0a441818f311a162d4c0c385d9028a085461c828f03ce0a8c13e8b0c823f03443b382530cd60cd4148810f075a0f547508da702be23dc77b410f865e0b245bd817105aa03240ea82590fca0012036c06d035208cc12a80571fdd013e3a98267000e062c12980ef009e0acc08f828d0ffe1d4c5348223000e05e4118810f0abe054c069895b050220d40358be5045d05e660586730b9a324c19182b10389047e2258006809f1d4c0c582670336001c3a980ef051a0adc08382530ce614646058069018e0a4c29781790862017c04980b10e96013c4558937049a2f9408f822e8337001c0c581958ece03bc3398519181601a406382930a5e10c402f81fd012622ac737837483173b2400341898dfe1ee20c3c3370a6a159c3dc418181a2283c5fb806b05ba1354218804700d23a8c0868279007505e62ae848b0129017e75182a51e1a017c3a5902f03ce410c2a78187209d007e1308765052a324c19181791d46156c13d801e82f31d9419185750341002e3c8800a82ef15a4480416f82de02720b9c4391cee10c475180c700f601a40e58ce3081a0b9a03fce690c5618c47e88e2f0a5e14a403d8277094a01fa067c3430b021872028c52f0a56189c218805080232b641308011019e05ac034827b040208f44b8864b06e905ae7e88277049214ba094c673067104662ae819b0129041e6058e770ce6146403480c7012607ba077c6730a321c1c0048ccb1a222f1c5e181cf19a6195203ac75f002a19dc38a8791041a323c69b8651178e1154228807481bf0984225401184c2019c1478010810f1d9c0d1405b8b9a0652003c0870ea609a4077825301be0a04118800700b609b432f8c170e4e24fc069890d051a370415d40ef8ea6037c0438231000e016c11182810fde29a413682690cbe158c3ba893716022bfc146893f121a24a42be8877086e08bc0228dc105fa0bdc5d28d70810f1d4c06f828100b609b4134865f0446001c04382530fde29a460b893f126e243458085f50ec209a42b480710aa2032421d89a505ee0a343c8816b182225ec11d4087800e1fbc2fa857106d61d8403885511266113c128806710ee062c21b807b18ae09dc0bb8301010d037e02d875304da09a432f80070fde037c118818504a6157c3ba8937160201ac0f682e481bf016c00381850aea17d43b080c500e236d47608551020e) (ReplayFast.packedGroup 6 0xb2c4f78753000e00143ca82cb0012280c11840098ea6006400b82fd0012001c0028055051a006c1408a69065609a472980d3140e1c9c117887704a5005e3a98017003a08c200bc0070012006400980171c3a10e43a98269000a0154146822f03c2006c02282810ac6034c8288d8104a610ec3428486803b001459f80068033006c3a98281001229a41348007000a1e541658315140608c47298937085e37041468bdf04a610dc7348fd1018500263a98269000e00143ca83d318da002400e822f04520064148805505fa0a345d181dd1211005e003800500aa006c0ae81030f2a0054165803b031e031c0e5801703ae00bc05240178f2a0054165837706f2092c0528081002d007e70e8395062d00661e9879505961d4400787c50099003e165838d0ea236141c78e0a80131fb4002c75304ce006c1408005012a007c146806d001229a405482f90eea09b449b88cf1602369c1488153091a08c2004c7530036007c036828d000a3b24129809504ce0a0414c800718da08bc020800904da1dd449f8937128224a445c88cf085e24ec56b81b7001e0a441818b531e62342c0d883db07520cdc47f801901a608c401b85e88033094c140822f0082042c0a58258801f001c00d828102a608c410883088013001c636838d059619cc60580090a3201a400c80c7001e1c2c176401f8ea600147648253003602541338281000e03440be808b045e015c1488041003e29a43ba893f126e24a45b988cf01b21b04437803304da0c0c07e82ad1c2e2d92019c01f0ea6001404582910036034402b80950eea24dc467800702fa099c53480d90d82210c4a0893b127e2dcc7648253050208bc02082cb0ce6302c28c8e1d00d20514063809d05da06ec092821704620fdc6e7401f8ea6006c00280d100ae001c0be8ec90065001600f80050049016e16581250726074c17685691822019c3b48c150562309c0a34005803e1d4c534826904ce006c003801300b60a340ae80a104d2001c009822f051a078400d831501ca2fec7b68005037636b4177405b80b6006c3a98281003e29a4195826904ce01dc14882bf0356094c60b8565037e24fc49b8231121a233c31c87b70876176447e407780b61d4c00f8a6904d2099c00d8281062a049c5fd8231060a0b8c72985dd1951016e00380130ea6007c534826904ce016c146807701430a4479582bc80ef00ac003405b800e007c3a98a6904ce006c140802b061e08c4729893f121a06ac05d401f8ea6006c0038c6d00ae08bc134826705021ffc17f805b003e0a340f0807705220af417a8909122224342f185e1122a1564454893f12ba096c00082c310de0bec35081a70202084a03bc00718da0c5405080e500fe04947b682010419007e3a982670ffe006c0038c6d00b601141c6826915f60c740978215052208c400f8077037e094a02dc7530036001c636805704ce0a0402d80a3057a243449f8c17010a094a051c00704ca0c5401c80a103e2032c03dc0e10a4e05aa02dc007065e2bec0a181030c2a309201bc007071a006c165876512060ae409285690386019c0e982b105da0a8403d8d4d03f60b5c01b8218801b0b2c006838d0ece0cbc1e68afb16ae362408183df027e072c16280a3049610441bd817b002d00661c686730a32302c03480c701262bec165800d19261d9402d801902ea04ac09885f88153006c00382cb0ce6004c605851902ba38740ff4009859600343cc80090ce61b2c38380a91a22060c3578655191e2bbc0bf4153800e053e3cc82cb192504f670e8799059604f20a1c265071a2bec5ab8d89042a3a9c0e580a504ca0a3c15182a8827b2f241bb81350fad04be003832f15f6040c101412783be001a092c5691266080a081c06703a6387a009c1d10d0e144c009888b0205047e0ef815d01ca3db4087c569126610f46d681d30405038e070852e8143001c63680e3000e00e43cc838d0036362419783cd1d4e02845be830c81c702e460e40d987720622015c02b07261e64165813d06fa00aa061ce2f03c9022e003807385961e645fc404f8f32065c0168bb304e6393201cc799079e091400e401b800e0b2c01c875304da006c039866d01c608ba00dc753000e07b400d8089018608c4534828d009e24dc4678c2b04ce022c6fa82688117030c027875301b1013e3a98231003607b4027808a81b308c4035822f03da0a347b880d881171dd40c2855f04a501ce01c8b77052e01cc04540e3868e267a070c28f0526055206fc2cb04ca1d4201cc7eb007103660c282528073006c003803901121d4c133801b04d2061412980c304620c142af86d703da0be2061c0c1000d00e601c86730a320b2c0628c0b1c3a072201cc67305960ccc16f8767186a1b6c01c8274818315d40628db5018610e47c7402b853a00aa044c2871c0100ae13282cb027a00aa01cc3dd01c500ae016818d04e6408200dcd75000f1d4c015801b000e29a419582808057006c003806b0055006e3f7801b00720092039c65f1d2d006e00d800700e61d4c02b4079810e0b244e98215087214bc03d876705462d1422d83d7046e04fc5be8db703cd01de2e7857d1d92349428b822703ca2d544d181cb05c2362201fc2b9007d01ce00d800706320614024806f833e138200dc01b00ee001a00dc01b000e06cc3a9806c80373f8c73b839f0072)) (q (ReplayFast.packedGroup 6 0x1d7c3c8871517ee38ec1204027803a19e450781d1193636144458005003a009c507811b022636145fb80d10cf201ac21880951d4602343b28c931c0e08b410586a30069009e00e8261141e361408d8bf701a219e4764806b0862031c1498ea3007614ac6498157054e00b44d385450d4a0584687401f8c6a00760028009004e03dc055801f01fe1b9c00e815910ee01ac06d80bd0cc200ac06681b901a6035a015c0050012000c003802b0156007c07f801d02b221dc06d86610dce0b343b085690bea154421d8031177d00760038003000a002407f82cd004e03dc00e81410225007e0038003000a009c00e801f03320b2c01780ad053e083406383950391007e0028003004e00740e8806b017a029c43b80db0056010c0668045040e0b2c00f803b05ce031c14f83171b0a01a410d81c11b59011600280ab003a044c0138f7301ed010e092856900c602da013c02b00aa000c0038009000a081c0158763004e036c00e81130156010c16680ff0dce07b402280cd012e097c0ac4045800e0024001800503da00ac3b180ab004e036c330801d0226017409285b70b9e074c7bf8c6b02b21f0c1988e730c16043a021cdc1005700740154033800a002463781128057000c01240278012001401387630592007408980ab09a2056404d82af0056282c07f809903b500ae0028003000e282c16640278012001c00280ab040a1bbc00e811310ee021421b8159004e010c81580cd124a348c09288910b6e3f44848805b040d009e0028003000e10dc2be82cd1fa2044200ec7ef00060014004800701560814377802b01b6198401380f7003a0b3407f804518da00cc0ac4045800a002407b86ef00730114103401d8012001401380f7003a02ac01580db0cc20814377806502b2078401c8bd3019900e6001802b00ca02b41068124804f0014004801d0056036c05582050dde009c30c80cc804f0cbc00e80271efe0acc0818124806f0cbc16489d3053d00760028003000e0024055802b01b6198410286ef003a0b3407f803702b200e401980f68073001400e802b01b602ac02380390199011e001802b01da00de00180050012001c055802b01b6007407f8205059a1bbc63682070072033401b80f7008b0f040484039800a001c00480ff000230ea01bcfe3073a049200ec02b004e007405c80f2803b00240028003015601940ac802701ee078401580ad040a1bbc00280f704c20c4c14f80bd05260c8400e803903e100ae00180050012001c05582050dde00ac07b802f059a03fc43b8159013600ce0188caa805f10dc2be807f1fa2361471780c70a6100ae19782c913a608540338250804f000c18e401d800a03dc3bd82068013000c00280e880071fac00280030ce6146409280cd004e00740898ec901b6002410285dd005603dc615895b01f2008474380bc8057009c00186730a3238bc092801d181601a40048ec90ece2eec297843118c207f412380eb0d9618a43e682b2804f000c33985191c5e049400e8c0b00d200247648089004e00ac29784311d46017c0e48e1b016205743a5826e8057000c764802b01dd009e00187671d920b243a88265032900760028003181619cc28c806900123b2409481071cee0564024809316ae04643f680f7040a033c0928e2f033a02f4066852f02ce023c2188131040d006e00383870581000e3f580028033005c0028013092e1a04090815106be02cc0b640138b360d5c34f4003800a006c00c82050156004c0ac801d000606ac06d8053003a1ffc00d80130596049403383930dba074c3e6818f04ee149c05f401d800a006c00981590032081405586cb17f6036c334801d019a177422280270dca206a013c005019a1b2c5fd8221043a38bc1c5813903720eb436b401d8036004c36587ff0182047a00dc005040e0814055801b0ffe044c5fa895b11462e3c017801d004e0332017c005040a0ed406a4027800a044c1fc8159036a15a40138c110e11006e00282070032081405580030d960fe45fd815901b61ffc08983b5003603342228dcf0dae256c0dc88a303da06d200dc005040a000c3ff83f90d961b9400c8569024a24cc03381d31a563a8c013818f04d60b643598c090e96006a013c6cb024a074c6958ea31992019c2b48bfb00321da4608807d0a4e0bb413581490d66006e16385508033001400d8019019a02ac0098159005e00cc07f8027006e036c018821e806f1a1421b800901c500ce015801a805f001400d820500c2000a00dc005040a081c3ff8113076a006406680ab00362fd44ad8b8f01aa007600286cb07f22fec0ac821f01b5006e0038005040a081c3ff8113076a0e1c00c80cd01561b9400186cb07f2098435886af17f60564114827301b605ac33484450846022414380bd0372341c46a88d310da208c05a835c8033001410287ff003600ac00180ff0156004c0ac830f039a03dc4ad8b8f003232aa00dc0050ffe044c1028207076a006c07f802703ed006e0038005040a1ffc0898207076a0e1c05586cb07f20cd4130813702b100660c98669084e036a00bc005022d001e0738005800a1d4c003826d0cda006411740078ea6005c00280071d92004c1298671045d006600381d1002e283c5fb84d50f9a006c76480470219005e00280070ea609a432f866704da004c1174009818e1e12002c005000e) (q (ReplayFast.packedGroup 5 0x240038005002a0044007801b00462304015803d02b2044c1c38dc3212203dc4a8894904fe246443280bd002600ca011c007002a00440078891112a24541aa87a28037003400d8003005616dc76085690fde17d4038805d16aa14a417580f1035900660048017000e005400780110dd61bb42048387067616ec090819100320d6a010c7ef0019006e006875f0039005600a800d801600740018005001e0024006820500523b2406d803d02b219bc00d81131662073200dc003001600140078011040a00a40418003001600240088005003a003410280290036033c0108de10f722d4c06683ad0bb21d94092856902ee3bdc2aa845d17820b5c5e540218006002c0088009003a001405e8ec9007a05640068205003603dc10382b3029a05dc066401b80060094001800b000a007400780110012006c165826519260334636815907ea003407b820500523b246ba80db017a025433781630082034c1908091025a02bc1e489170752215c435810b022a042200dc003001600140078011001a03dc10280290071003600180250016000c00e8021001a006a010c01d02fa006e005801b0566112c00e401b800a081c001800b000a004400782050052006c0fc811280370074164832f13a60854033828f087214bc062812500f10046005800501fd003e005800700060b3a005c01d001637d400e8005001208140078113003606bc01381f502b20abc00880cd004603dc615896110420fec1c0895b01f2177400582cb1d92063c06d81d3004207cc05e40238016037c01186d31b0a38741498e0a8047001400e800b01be01cc102800f020a364c09d804f051e01ea007c005003a008c00d80f70022033400587991aea02f404a80d30e362e841d686e5001e0132011c01d00360044005838d0596060c3698d850daa04f409a8e7b07a2070c61480f5050a343c22d8b4480370074039800a802300740a7800b803a0014003801f0012009c0ac8693040e00443d9801500ea036c337800b0046044c01680f703ea27fc46188c1118a228c4368929003622745ae850b01f500b66e0801080471fbc008400b803a004435c8023001500460048007000a081c0138159040a00b407b83c10022044c0fa8387055e27fc0578cf71186230445f8229114621b44678e5d134a2ebc62f8bad1b3e03240ea811d013e0dd402584131d461aa2008c005040a081c01680f70022001400e802702b2033c05e8095011e0334092817700ce074c7e886d50e9e05cc7904011803a0a1c0998d85053e0044028402d80060094013802b0092007419782c900de00dc01f808709d6080403f402b9d920072013c01d004e) (ReplayFast.packedGroup 3 0x3400e80031bea0002001c00b0006002400e80050056036c337803d02b10006005801d000600140078011000e0024103802b00260334000803d02b2008408982af00360054096891308f90056001801d00160044003800f001200141c3802b007a056406d86eb0dda0f84204884f003e005401187a31b8624944a8894912a603dc44e89190cf621940f6850d003202f200ac015000e005c02c401f800e000c00e800b0022003c002801f001200ac01e8159055e0e1c06d822b19ee1a7c07b8917123607b406e8263017a06f4193804103d62d9200dc007002a0e1c09185df076608fa009c00d00021fbc001801d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477945 : (runProg 6 (evenMask 217) (s2477945,get4 s2477945 0) p2477945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h58 h90 h105 h106 h112 h113 h114 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477945 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3312 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z945,Z3995,Z945,Z945⟩,(R Z1613 u64 64),Z2421⟩,⟨⟨(R u71 Z311 71),Z3508,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1118 7),Z4093,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1842,Z2682⟩,⟨⟨Z536,Z3756,Z536,Z536⟩,Z1356,(R u71 Z2002 71),Z2823⟩,⟨⟨(R u71 Z726 71),Z3913,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,(R u112 (R u106 Z2262 106) 112),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3339,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1000,Z4015,Z1000,Z1000⟩,(R (R Z1687 u105 105) u113 113),(R u112 Z2483 112)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3574,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1163,Z4126,Z1163,Z1163⟩,Z1881,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z590,Z3825,Z590,Z590⟩,Z1383,(R u106 Z2154 106),Z2855⟩,⟨⟨Z786,Z3935,Z786,Z786⟩,(R u90 Z1520 90),Z2305,(R u58 Z3177 58)⟩⟩,⟨⟨⟨Z161,Z3403,Z161,Z161⟩,⟨Z1041,Z4036,Z1041,Z1041⟩,Z1751,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u90 Z459 90),Z3615,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨Z1207,Z4157,Z1207,Z1207⟩,(R u6 Z1918 6),Z2761⟩,⟨⟨(R Z628 u69 69),Z3863,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u90 Z1412 90),(R Z2195 u59 59),(R u128 Z2896 128)⟩,⟨⟨Z872,Z3953,Z872,Z872⟩,Z1547,(R u112 Z2358 112),(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3443,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1077 6),Z4073,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1794,Z2653⟩,⟨⟨Z504,Z3663,Z504,Z504⟩,(R u90 Z1307 90),(R u7 Z1967 7),(R u114 Z2797 114)⟩,⟨⟨(R u70 Z676 70),Z3886,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1454 u25 25) u61 61),Z2232,(R u121 Z3037 121)⟩,⟨⟨Z907,Z3975,Z907,Z907⟩,Z1575,Z2396,(R u128 (R u112 Z3293 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,Z4003,Z950,Z950⟩,(R u128 Z1628 128),Z2427⟩,⟨⟨Z315,Z3514,Z315,Z315⟩,⟨(R u7 Z1127 7),Z4099,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1849,(R u114 Z2687 114)⟩,⟨⟨Z551,Z3786,Z551,Z551⟩,Z1365,Z2011,Z2835⟩,⟨⟨(R u71 Z732 71),Z3919,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1497,(R u112 Z2267 112),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3373,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1004,Z4020,Z1004,Z1004⟩,(R u106 Z1721 106),(R u114 Z2586 114)⟩,⟨⟨(R u65 Z405 65),Z3579,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1174,Z4130,Z1174,Z1174⟩,Z1889,Z2734⟩,⟨⟨(R Z602 u5 5),Z3829,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1393,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2859⟩,⟨⟨(R u1 Z804 1),Z3939,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u90 Z1526 90),Z2316,Z3193⟩⟩,⟨⟨⟨Z190,Z3417,Z190,Z190⟩,⟨(R Z1051 u69 69),Z4043,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1763,Z2628⟩,⟨⟨Z474,Z3620,Z474,Z474⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4161,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,(R u70 Z1938 70),(R Z2776 u50 50)⟩,⟨⟨(R u6 Z641 6),Z3873,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u90 Z1416 90),Z2203,Z2908⟩,⟨⟨(R u114 Z878 114),Z3959,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1553,(R u106 Z2362 106),(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3470,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1089 70),Z4077,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1799,Z2657⟩,⟨⟨Z512,Z3690,Z512,Z512⟩,(R (R u90 Z1318 90) u122 122),(R u7 Z1974 7),Z2808⟩,⟨⟨Z686,Z3899,Z686,Z686⟩,Z1465,(R u112 (R u106 Z2250 106) 112),(R u121 Z3041 121)⟩,⟨⟨Z921,Z3979,Z921,Z921⟩,Z1581,(R Z2404 u48 48),(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3324,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,Z4007,Z974,Z974⟩,Z1634,(R u112 Z2465 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3522,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1139 71),Z4104,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1857,Z2698⟩,⟨⟨Z564,Z3792,Z564,Z564⟩,Z1371,(R Z2035 u48 48),Z2839⟩,⟨⟨Z751,Z3927,Z751,Z751⟩,Z1510,Z2278,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3380,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1025 u5 5),Z4027,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u114 (R u106 Z1727 106) 114),(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z421,Z3594,Z421,Z421⟩,⟨Z1184,Z4136,Z1184,Z1184⟩,(R Z1900 u69 69),(R Z2748 u113 113)⟩,⟨⟨Z612,Z3843,Z612,Z612⟩,(R u90 Z1403 90),(R (R u106 Z2169 106) u122 122),Z2878⟩,⟨⟨(R u65 Z826 65),Z3943,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1536,(R Z2325 u105 105),(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3427,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1060 6),Z4047,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1775,(R Z2641 u113 113)⟩,⟨⟨Z481,Z3651,Z481,Z481⟩,⟨(R u121 Z1255 121),Z4165,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1947 70),(R u114 Z2784 114)⟩,⟨⟨Z656,Z3877,Z656,Z656⟩,Z1428,(R Z2217 u105 105),(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122)⟩,⟨⟨(R u114 (R u90 Z886 90) 114),Z3967,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,Z1563,(R u112 (R u106 Z2367 106) 112),Z3252⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3489,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1097 70),Z4084,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1821,Z2667⟩,⟨⟨Z521,Z3721,Z521,Z521⟩,Z1322,Z1979,Z2813⟩,⟨⟨(R u7 Z695 7),Z3903,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1470,(R u112 Z2254 112),(R u58 Z3067 58)⟩,⟨⟨Z928,Z3985,Z928,Z928⟩,Z1585,(R u112 Z2412 112),(R u128 (R u112 Z3302 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3331,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,Z4011,Z986,Z986⟩,(R u1 Z1653 1),(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3545,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1152 71),Z4110,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),Z2716⟩,⟨⟨Z578,Z3806,Z578,Z578⟩,Z1375,Z2049,Z2845⟩,⟨⟨(R u112 Z775 112),Z3931,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1516,(R (R Z2299 u41 41) u61 61),(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3386,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1034,Z4031,Z1034,Z1034⟩,(R u114 (R u106 Z1736 106) 114),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u106 Z451 106),Z3610,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨Z1191,Z4153,Z1191,Z1191⟩,(R u6 Z1909 6),Z2753⟩,⟨⟨Z619,Z3859,Z619,Z619⟩,Z1407,Z2188,(R Z2884 u64 64)⟩,⟨⟨(R Z840 u113 113),Z3949,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1543,Z2337,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3436,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1069 6),Z4067,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1783,Z2645⟩,⟨⟨Z493,Z3656,Z493,Z493⟩,(R u121 Z1261 121),Z1952,(R u114 Z2790 114)⟩,⟨⟨(R u70 Z668 70),Z3882,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1450 u25 25) u61 61),Z2221,(R u121 Z3027 121)⟩,⟨⟨Z900,Z3971,Z900,Z900⟩,Z1567,Z2382,Z3257⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3500,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1103 70),Z4088,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1825,(R u114 Z2677 114)⟩,⟨⟨Z527,Z3733,Z527,Z527⟩,(R (R Z1345 u25 25) u59 59),(R u71 Z1994 71),Z2818⟩,⟨⟨(R u7 Z706 7),Z3909,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1477,Z2258,(R u128 Z3085 128)⟩,⟨⟨Z935,Z3989,Z935,Z935⟩,Z1601,(R u112 Z2416 112),(R u128 (R u112 Z3307 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z947,Z3996,Z947,Z947⟩,(R u128 Z1617 128),Z2422⟩,⟨⟨(R u71 Z312 71),Z3509,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),Z4096,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1846,(R u114 Z2684 114)⟩,⟨⟨Z537,Z3757,Z537,Z537⟩,Z1357,(R u71 Z2003 71),Z2824⟩,⟨⟨(R u71 Z727 71),Z3914,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1483,(R u106 Z2263 106),(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3341,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1001,Z4017,Z1001,Z1001⟩,Z1693,(R u114 Z2579 114)⟩,⟨⟨(R u65 Z396 65),Z3575,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1168,Z4127,Z1168,Z1168⟩,Z1883,Z2728⟩,⟨⟨Z596,Z3826,Z596,Z596⟩,Z1384,(R u106 Z2156 106),Z2856⟩,⟨⟨Z792,Z3936,Z792,Z792⟩,Z1522,Z2306,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z162,Z3412,Z162,Z162⟩,⟨Z1043,Z4038,Z1043,Z1043⟩,Z1752,Z2625⟩,⟨⟨(R u106 Z460 106),Z3616,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1210,Z4158,Z1210,Z1210⟩,(R u6 Z1920 6),Z2762⟩,⟨⟨(R Z630 u69 69),Z3864,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u90 Z1413 90),(R (R Z2196 u41 41) u59 59),(R u128 Z2899 128)⟩,⟨⟨(R u90 Z873 90),Z3954,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1549,(R u112 Z2359 112),(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3446,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1079,Z4074,Z1079,Z1079⟩,Z1795,Z2654⟩,⟨⟨Z506,Z3670,Z506,Z506⟩,(R u90 Z1309 90),(R u7 Z1968 7),Z2803⟩,⟨⟨(R u70 Z677 70),Z3895,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1456,Z2233,(R u121 Z3038 121)⟩,⟨⟨Z911,Z3976,Z911,Z911⟩,Z1576,Z2398,(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z951,Z4004,Z951,Z951⟩,(R u128 Z1629 128),Z2434⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3515,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1129 7),Z4100,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1850,(R u114 Z2688 114)⟩,⟨⟨Z552,Z3787,Z552,Z552⟩,Z1366,Z2017,Z2836⟩,⟨⟨Z735,Z3920,Z735,Z735⟩,(R Z1502 u26 26),(R u112 Z2268 112),(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3375,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1013,Z4022,Z1013,Z1013⟩,(R u114 Z1722 114),(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨(R u65 Z408 65),Z3589,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1176,Z4131,Z1176,Z1176⟩,Z1890,Z2735⟩,⟨⟨Z607,Z3830,Z607,Z607⟩,Z1394,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2866⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3940,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1531,Z2317,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3422,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1053 u69 69),Z4044,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1772,Z2629⟩,⟨⟨Z477,Z3632,Z477,Z477⟩,⟨(R u121 (R u90 Z1249 90) 121),Z4162,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,(R u70 Z1940 70),(R u114 Z2780 114)⟩,⟨⟨(R u6 Z644 6),Z3874,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u90 Z1417 90),Z2205,(R u121 Z2935 121)⟩,⟨⟨(R u114 (R u90 Z880 90) 114),Z3960,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,Z1555,Z2363,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3472,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1091 70),Z4078,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1804,Z2664⟩,⟨⟨Z513,Z3696,Z513,Z513⟩,(R (R u90 Z1319 90) u122 122),(R u7 Z1976 7),Z2809⟩,⟨⟨(R u7 Z688 7),Z3900,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1466,(R u106 Z2251 106),Z3050⟩,⟨⟨Z924,Z3980,Z924,Z924⟩,Z1582,(R u112 Z2409 112),(R u128 (R u112 Z3298 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3325,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z975,Z4008,Z975,Z975⟩,Z1640,(R u112 Z2466 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3524,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1142 71),Z4107,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1860,Z2700⟩,⟨⟨Z574,Z3801,Z574,Z574⟩,Z1372,(R u112 Z2039 112),Z2840⟩,⟨⟨(R Z761 u48 48),Z3928,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u90 Z1512 90),Z2285,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3382,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1027 u5 5),Z4028,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u106 Z1730 106),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z422,Z3595,Z422,Z422⟩,⟨Z1186,Z4137,Z1186,Z1186⟩,(R Z1901 u69 69),(R Z2749 u113 113)⟩,⟨⟨Z613,Z3847,Z613,Z613⟩,(R u90 Z1404 90),Z2170,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z830 65),Z3944,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1537,(R Z2327 u105 105),Z3211⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3432,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1063 6),Z4063,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1777,(R Z2642 u113 113)⟩,⟨⟨Z484,Z3652,Z484,Z484⟩,⟨(R u121 Z1257 121),Z4166,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1949 70),(R u114 Z2785 114)⟩,⟨⟨(R u70 Z661 70),Z3879,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1431,(R Z2218 u105 105),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u114 (R u90 Z889 90) 114),Z3968,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,Z1564,(R u112 (R u106 Z2368 106) 112),Z3253⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3491,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1099 70),Z4085,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1822,(R u114 Z2674 114)⟩,⟨⟨Z522,Z3722,Z522,Z522⟩,Z1327,(R u71 Z1988 71),Z2814⟩,⟨⟨(R u7 Z697 7),Z3904,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1474,(R u112 Z2255 112),(R u58 Z3068 58)⟩,⟨⟨Z929,Z3986,Z929,Z929⟩,Z1586,(R u112 Z2413 112),(R u128 (R u112 Z3304 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3333,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z995,Z4012,Z995,Z995⟩,(R u65 Z1670 65),(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨Z368,Z3548,Z368,Z368⟩,⟨(R u71 Z1153 71),Z4111,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1875 u5 5),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z579,Z3809,Z579,Z579⟩,Z1380,(R u112 Z2051 112),Z2847⟩,⟨⟨Z777,Z3932,Z777,Z777⟩,Z1517,(R (R Z2301 u41 41) u61 61),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3388,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1035,Z4033,Z1035,Z1035⟩,Z1746,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u90 Z453 90),Z3611,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨Z1194,Z4154,Z1194,Z1194⟩,(R u6 Z1912 6),Z2755⟩,⟨⟨Z622,Z3860,Z622,Z622⟩,Z1409,(R (R Z2191 u41 41) u59 59),(R Z2885 u64 64)⟩,⟨⟨Z845,Z3950,Z845,Z845⟩,Z1544,Z2339,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3437,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1071 6),Z4068,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1784,(R Z2646 u113 113)⟩,⟨⟨Z495,Z3658,Z495,Z495⟩,(R u90 Z1298 90),Z1958,(R u114 Z2791 114)⟩,⟨⟨(R u70 Z670 70),Z3883,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1451 u25 25) u61 61),(R Z2222 u105 105),(R u121 Z3028 121)⟩,⟨⟨Z902,Z3972,Z902,Z902⟩,Z1571,Z2393,Z3263⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3501,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1105,Z4089,Z1105,Z1105⟩,Z1826,Z2679⟩,⟨⟨Z532,Z3735,Z532,Z532⟩,(R (R Z1346 u25 25) u59 59),(R u71 Z1997 71),Z2819⟩,⟨⟨(R u71 Z714 71),Z3910,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1478,Z2259,Z3086⟩,⟨⟨Z937,Z3990,Z937,Z937⟩,(R Z1609 u64 64),(R u112 Z2418 112),(R u128 Z3308 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3318,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z948,Z3997,Z948,Z948⟩,(R u128 Z1620 128),Z2424⟩,⟨⟨(R u71 Z313 71),Z3510,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),Z4097,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1847,(R u114 Z2685 114)⟩,⟨⟨Z548,Z3763,Z548,Z548⟩,Z1358,(R u71 Z2004 71),Z2832⟩,⟨⟨(R u71 Z729 71),Z3915,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1484,(R u106 Z2264 106),Z3098⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3351,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1002,Z4018,Z1002,Z1002⟩,(R (R Z1718 u42 42) u50 50),(R u114 Z2580 114)⟩,⟨⟨(R u65 Z399 65),Z3577,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1170,Z4128,Z1170,Z1170⟩,Z1884,Z2729⟩,⟨⟨Z599,Z3827,Z599,Z599⟩,Z1385,(R u106 Z2158 106),Z2857⟩,⟨⟨(R u1 Z795 1),Z3937,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1523,Z2311,(R u128 Z3186 128)⟩⟩,⟨⟨⟨Z188,Z3413,Z188,Z188⟩,⟨Z1045,Z4039,Z1045,Z1045⟩,Z1754,Z2626⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3617,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨Z1212,Z4159,Z1212,Z1212⟩,(R u6 Z1921 6),Z2767⟩,⟨⟨Z633,Z3866,Z633,Z633⟩,(R u90 Z1414 90),Z2201,(R u128 Z2902 128)⟩,⟨⟨(R u114 Z875 114),Z3955,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1550,(R u106 Z2360 106),(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3458,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1084,Z4075,Z1084,Z1084⟩,Z1797,Z2655⟩,⟨⟨Z507,Z3684,Z507,Z507⟩,(R u90 Z1312 90),(R u7 Z1971 7),Z2806⟩,⟨⟨(R u70 Z679 70),Z3896,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1457,Z2243,(R u121 Z3039 121)⟩,⟨⟨Z913,Z3977,Z913,Z913⟩,Z1578,Z2399,(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3322,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,Z4005,Z958,Z958⟩,(R u128 Z1631 128),(R u112 Z2462 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3517,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1130 7),Z4101,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1851,(R u114 Z2689 114)⟩,⟨⟨Z553,Z3789,Z553,Z553⟩,Z1369,Z2023,Z2837⟩,⟨⟨Z739,Z3921,Z739,Z739⟩,(R u90 Z1508 90),Z2269,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3376,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1019,Z4023,Z1019,Z1019⟩,(R u106 Z1724 106),(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨(R u65 Z411 65),Z3591,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1178,Z4134,Z1178,Z1178⟩,Z1892,Z2736⟩,⟨⟨Z609,Z3831,Z609,Z609⟩,Z1395,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2869⟩,⟨⟨(R u65 Z821 65),Z3941,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,(R Z2323 u105 105),(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3424,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1054 u69 69),Z4045,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1773,Z2630⟩,⟨⟨Z478,Z3633,Z478,Z478⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4163,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,(R u70 Z1941 70),Z2782⟩,⟨⟨(R u6 Z647 6),Z3875,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1421,Z2213,(R u121 Z2938 121)⟩,⟨⟨(R u90 Z882 90),Z3961,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1561,Z2365,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3479,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1093 70),Z4080,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1806,Z2665⟩,⟨⟨Z516,Z3716,Z516,Z516⟩,(R (R u90 Z1320 90) u122 122),(R u7 Z1977 7),Z2810⟩,⟨⟨(R u7 Z691 7),Z3901,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,(R u106 Z2252 106),Z3052⟩,⟨⟨Z925,Z3981,Z925,Z925⟩,Z1583,(R u112 Z2410 112),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3327,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,Z4009,Z976,Z976⟩,(R u1 Z1644 1),(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3534,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1148 71),Z4108,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,Z2703⟩,⟨⟨Z575,Z3803,Z575,Z575⟩,Z1373,(R u112 Z2045 112),Z2843⟩,⟨⟨(R Z763 u48 48),Z3929,(R Z763 u48 48),(R Z763 u48 48)⟩,(R u90 Z1513 90),Z2291,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3384,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1031,Z4029,Z1031,Z1031⟩,(R u114 Z1731 114),Z2594⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3596,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨Z1187,Z4138,Z1187,Z1187⟩,(R Z1902 u69 69),(R Z2751 u113 113)⟩,⟨⟨Z616,Z3854,Z616,Z616⟩,(R u90 Z1405 90),Z2175,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z832 65),Z3945,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1538,(R Z2328 u105 105),Z3231⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3433,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u6 Z1065 6),Z4064,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1778,(R Z2643 u113 113)⟩,⟨⟨Z487,Z3653,Z487,Z487⟩,⟨(R u121 Z1258 121),Z4167,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1950 70),(R u114 Z2786 114)⟩,⟨⟨(R u70 Z664 70),Z3880,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1436,(R Z2219 u105 105),(R u58 (R (R (R Z2972 u26 26) u42 42) u50 50) 58)⟩,⟨⟨Z898,Z3969,Z898,Z898⟩,Z1565,(R u106 Z2372 106),Z3255⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3495,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1100 70),Z4086,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1823,(R u114 Z2675 114)⟩,⟨⟨Z525,Z3724,Z525,Z525⟩,Z1339,(R u71 Z1991 71),Z2815⟩,⟨⟨(R u7 Z703 7),Z3905,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1475,(R u112 Z2256 112),(R (R Z3077 u59 59) u64 64)⟩,⟨⟨Z931,Z3987,Z931,Z931⟩,Z1587,(R u112 Z2414 112),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3335,Z35,Z35⟩,⟨Z998,Z4013,Z998,Z998⟩,(R u65 Z1673 65),(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R u1 Z370 1),Z3550,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1155 71),Z4112,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1879,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z580,Z3817,Z580,Z580⟩,Z1381,(R u112 Z2054 112),Z2849⟩,⟨⟨(R u112 Z781 112),Z3933,(R u112 Z781 112),(R u112 Z781 112)⟩,(R u90 Z1518 90),(R (R Z2302 u41 41) u61 61),Z3155⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3390,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1037,Z4034,Z1037,Z1037⟩,Z1748,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u106 Z454 106),Z3613,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨Z1200,Z4155,Z1200,Z1200⟩,(R u6 Z1914 6),Z2756⟩,⟨⟨Z625,Z3861,Z625,Z625⟩,Z1410,(R (R Z2193 u41 41) u59 59),(R u128 Z2890 128)⟩,⟨⟨Z846,Z3951,Z846,Z846⟩,Z1545,(R u112 (R u106 Z2356 106) 112),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3439,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1073 6),Z4071,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1786,Z2647⟩,⟨⟨Z500,Z3660,Z500,Z500⟩,(R u90 Z1303 90),(R u7 Z1962 7),(R u114 Z2792 114)⟩,⟨⟨(R u70 Z673 70),Z3884,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1452 u61 61),Z2223,(R u121 Z3029 121)⟩,⟨⟨Z903,Z3973,Z903,Z903⟩,Z1572,Z2394,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3503,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1113 7),Z4090,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1828,Z2680⟩,⟨⟨Z533,Z3739,Z533,Z533⟩,(R Z1347 u59 59),(R u71 Z1999 71),Z2820⟩,⟨⟨(R u71 Z717 71),Z3911,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1479,(R u112 (R u106 Z2260 106) 112),Z3087⟩,⟨⟨Z939,Z3991,Z939,Z939⟩,(R Z1610 u64 64),Z2419,(R u128 (R u112 Z3309 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3319,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z949,Z3998,Z949,Z949⟩,(R u128 Z1622 128),Z2425⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3512,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1124 7),Z4098,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1848,(R u114 Z2686 114)⟩,⟨⟨Z549,Z3784,Z549,Z549⟩,Z1359,Z2005,Z2833⟩,⟨⟨(R u71 Z730 71),Z3916,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1485,(R u106 Z2265 106),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3372,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1003,Z4019,Z1003,Z1003⟩,Z1720,(R u114 Z2583 114)⟩,⟨⟨(R u65 Z402 65),Z3578,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1172,Z4129,Z1172,Z1172⟩,Z1886,Z2730⟩,⟨⟨(R Z601 u5 5),Z3828,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1392,(R u106 Z2161 106),Z2858⟩,⟨⟨(R u1 Z798 1),Z3938,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u90 Z1525 90),Z2312,(R u128 Z3188 128)⟩⟩,⟨⟨⟨Z189,Z3415,Z189,Z189⟩,⟨Z1048,Z4042,Z1048,Z1048⟩,Z1760,Z2627⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3619,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨Z1213,Z4160,Z1213,Z1213⟩,(R u70 Z1935 70),Z2768⟩,⟨⟨(R u6 Z635 6),Z3868,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u90 Z1415 90),Z2202,(R u128 Z2903 128)⟩,⟨⟨(R u90 Z876 90),Z3956,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1552,(R u106 Z2361 106),(R u128 Z3243 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3469,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),Z4076,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1798,Z2656⟩,⟨⟨Z510,Z3689,Z510,Z510⟩,(R (R u90 Z1317 90) u122 122),(R u7 Z1973 7),Z2807⟩,⟨⟨Z682,Z3897,Z682,Z682⟩,Z1462,(R (R Z2244 u42 42) u48 48),(R u121 Z3040 121)⟩,⟨⟨Z916,Z3978,Z916,Z916⟩,Z1579,Z2401,(R u128 (R u112 Z3296 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,Z4006,Z972,Z972⟩,(R u128 Z1632 128),(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3519,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1132,Z4103,Z1132,Z1132⟩,Z1852,Z2693⟩,⟨⟨Z554,Z3791,Z554,Z554⟩,Z1370,(R Z2033 u48 48),Z2838⟩,⟨⟨Z745,Z3922,Z745,Z745⟩,Z1509,Z2276,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z88,Z3378,Z88,Z88⟩,⟨Z1022,Z4026,Z1022,Z1022⟩,(R u114 Z1725 114),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨(R Z417 u105 105),Z3593,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1181,Z4135,Z1181,Z1181⟩,Z1895,(R Z2747 u113 113)⟩,⟨⟨Z610,Z3832,Z610,Z610⟩,(R u90 Z1402 90),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2875⟩,⟨⟨(R u65 Z824 65),Z3942,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1535,(R Z2324 u105 105),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3425,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1057,Z4046,Z1057,Z1057⟩,Z1774,Z2639⟩,⟨⟨Z480,Z3645,Z480,Z480⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4164,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,(R u70 Z1944 70),Z2783⟩,⟨⟨(R u6 Z650 6),Z3876,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1426,Z2214,(R u121 Z2941 121)⟩,⟨⟨(R u114 Z884 114),Z3962,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1562,(R u112 (R u106 Z2366 106) 112),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3488,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1095 70),Z4081,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1820,Z2666⟩,⟨⟨Z519,Z3719,Z519,Z519⟩,(R (R u90 Z1321 90) u122 122),(R u7 Z1978 7),Z2811⟩,⟨⟨(R u7 Z694 7),Z3902,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1469,(R u106 Z2253 106),(R u58 Z3066 58)⟩,⟨⟨Z926,Z3982,Z926,Z926⟩,Z1584,(R u112 Z2411 112),(R u128 (R u112 Z3300 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3328,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,Z4010,Z977,Z977⟩,(R u1 Z1647 1),(R u112 Z2468 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3539,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1150 71),Z4109,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,Z2710⟩,⟨⟨Z577,Z3805,Z577,Z577⟩,Z1374,(R u112 Z2048 112),Z2844⟩,⟨⟨(R u112 Z769 112),Z3930,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u90 Z1514 90),(R (R Z2297 u41 41) u61 61),(R u121 Z3148 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3385,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z4030,Z1032,Z1032⟩,(R u114 (R u106 Z1733 106) 114),Z2613⟩,⟨⟨(R u90 Z450 90),Z3602,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨Z1190,Z4139,Z1190,Z1190⟩,Z1905,(R Z2752 u113 113)⟩,⟨⟨Z618,Z3858,Z618,Z618⟩,Z1406,Z2177,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z835 65),Z3946,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1541,Z2329,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3434,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1067 6),Z4065,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1780,(R Z2644 u113 113)⟩,⟨⟨Z490,Z3654,Z490,Z490⟩,(R u121 Z1260 121),(R u70 Z1951 70),Z2787⟩,⟨⟨(R u70 Z667 70),Z3881,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1442,(R Z2220 u105 105),(R u121 Z3026 121)⟩,⟨⟨Z899,Z3970,Z899,Z899⟩,Z1566,(R u106 Z2374 106),Z3256⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3498,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1102 70),Z4087,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1824,(R u114 Z2676 114)⟩,⟨⟨Z526,Z3725,Z526,Z526⟩,(R (R Z1344 u25 25) u59 59),(R u71 Z1993 71),Z2817⟩,⟨⟨(R u7 Z704 7),Z3906,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1476,Z2257,(R u128 Z3083 128)⟩,⟨⟨Z933,Z3988,Z933,Z933⟩,Z1595,(R u112 Z2415 112),(R u128 (R u112 Z3306 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3337,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z999,Z4014,Z999,Z999⟩,(R u65 Z1679 65),(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨(R u1 Z379 1),Z3572,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1156 71),Z4123,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1880,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z581,Z3823,Z581,Z581⟩,Z1382,Z2060,Z2850⟩,⟨⟨(R u112 Z784 112),Z3934,(R u112 Z784 112),(R u112 Z784 112)⟩,(R u90 Z1519 90),Z2304,Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3401,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1039,Z4035,Z1039,Z1039⟩,Z1749,(R Z2619 u59 59)⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z3614,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨Z1204,Z4156,Z1204,Z1204⟩,(R u6 Z1915 6),Z2757⟩,⟨⟨(R Z627 u69 69),Z3862,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1411,(R (R Z2194 u41 41) u59 59),Z2892⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z3952,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,Z1546,(R u112 Z2357 112),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3441,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1074 6),Z4072,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1789,Z2652⟩,⟨⟨Z503,Z3661,Z503,Z503⟩,(R u90 Z1306 90),(R u7 Z1965 7),(R u114 Z2796 114)⟩,⟨⟨(R u70 Z674 70),Z3885,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1453 u25 25) u61 61),Z2231,(R u121 Z3036 121)⟩,⟨⟨Z905,Z3974,Z905,Z905⟩,Z1573,Z2395,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3505,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1116 7),Z4092,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1833,Z2681⟩,⟨⟨Z534,Z3754,Z534,Z534⟩,Z1355,(R u71 Z2000 71),Z2821⟩,⟨⟨(R u71 Z723 71),Z3912,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1480,(R u112 (R u106 Z2261 106) 112),(R u128 Z3095 128)⟩,⟨⟨Z942,Z3992,Z942,Z942⟩,(R Z1612 u64 64),Z2420,(R u128 (R u112 Z3310 112) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477945 ok2477945)
