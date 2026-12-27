import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3424615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10994736874783114616866) (lf 139654620758136) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 129206375243971) (lf 131407411765419)) (node (node (lf 1187977) (lf 16912449541) (lf 1187977) (lf 1187977)) (lf 132503030833321) (lf 8855446076609772716176) (lf 62129454063665)) (node (node (lf 102815008792731) (lf 109961363914776) (lf 102815008792731) (lf 102815008792731)) (lf 11658900734477227884572) (lf 120960977551514) (lf 17114833089)) (node (node (lf 8265006124671624741008) (lf 138551351017536) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 5033746499) (lf 15101321433) (lf 3260715))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (lf 4094009387) (lf 7315529805) (lf 62129722662957)) (node (node (lf 10537312403) (lf 14362402902) (lf 10537312403) (lf 10537312403)) (lf 1396146674501730326) (lf 122610110881991) (lf 991333)) (node (node (lf 6241361947) (lf 116559507521576) (lf 6241361947) (lf 6241361947)) (lf 16980091053) (lf 121510733455517) (lf 1144050660901912768)) (node (node (lf 1368103) (lf 126458065109076) (lf 1368103) (lf 1368103)) (lf 918844288368394372) (lf 15503777959) (lf 3522875))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719399) (lf 6375989323) (lf 69826572574827)) (node (node (lf 84022336846697872777953286) (lf 10201735192) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12953526455) (lf 53332287332377) (lf 2039929)) (node (node (lf 2214846487) (lf 119858981978166) (lf 2214846487) (lf 2214846487)) (lf 106115691405495) (lf 53332690001951) (lf 3178765)) (node (node (lf 127005338427555) (lf 14630551642) (lf 127005338427555) (lf 127005338427555)) (lf 127007083520195) (lf 66527500738633) (lf 3375433))) (node (node (node (lf 385041) (lf 12885426181) (lf 385041) (lf 385041)) (lf 16040583343) (lf 62128917192783) (lf 132507192090831)) (node (node (lf 84628054252200188107194376) (lf 819217) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1414164371881812010) (lf 123709622395033) (lf 16980353213)) (node (node (lf 1318945) (lf 126456320278586) (lf 1318945) (lf 1318945)) (lf 35738222010401) (lf 122610245099679) (lf 3424537)) (node (node (lf 128104447402149) (lf 16643981412) (lf 128104447402149) (lf 128104447402149)) (lf 128106595131529) (lf 136904835670185) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3391851) (lf 1204359) (lf 1204359)) (lf 129204227498147) (lf 129207314800843) (lf 129758144315562)) (node (node (lf 1204243) (lf 1105937) (lf 1204243) (lf 1204243)) (lf 12416491669) (lf 121510330671253) (lf 13577312605488242360368)) (node (node (lf 120409073885339) (lf 123155503644696) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 53332555817037) (lf 16980582641)) (node (node (lf 11208532131) (lf 123158724870216) (lf 11208532131) (lf 11208532131)) (lf 13624729795) (lf 7315726437) (lf 3211569))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (lf 11879686315) (lf 15906480331) (lf 132507057873101)) (node (node (lf 14295441557) (lf 1106020) (lf 14295441557) (lf 14295441557)) (lf 1515577) (lf 53332287348821) (lf 827477)) (node (node (lf 10537361557) (lf 11275108392) (lf 10537361557) (lf 10537361557)) (lf 35738356244535) (lf 139103322218709) (lf 3195139)) (node (node (lf 56628003282983) (lf 138552693194836) (lf 56628003282983) (lf 56628003282983)) (lf 43435608825923) (lf 66527500755045) (lf 3375425))) (node (node (node (lf 7379454313395251101828) (lf 3506559) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228243495) (lf 14027448523) (lf 62129856897103)) (node (node (lf 100615985504407) (lf 12215001142) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719529) (lf 66526963769369) (lf 2040041)) (node (node (lf 4228112411) (lf 128655075131446) (lf 4228112411) (lf 4228112411)) (lf 105015911309487) (lf 52232909938719) (lf 3293453)) (node (node (lf 8486322024707295297670) (lf 138553095848026) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7896134315035445444742) (lf 66528037642281) (lf 3162443))) (node (node (node (lf 1695889) (lf 14228168788) (lf 1695889) (lf 1695889)) (lf 35737416622121) (lf 62128917192777) (lf 140203773485287)) (node (node (lf 7969714099905612644488) (lf 16107044881) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105016045559979) (lf 52233044189259) (lf 210015244632158)) (node (node (lf 35736342732825) (lf 138550948364346) (lf 35736342732825) (lf 35736342732825)) (lf 11806208975238779568160) (lf 9371954918371161194654) (lf 3195163)) (node (node (lf 6789194545579406164104) (lf 131956831289446) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8560262138234951729288) (lf 1117020816129196200) (lf 3342685)))) (node (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 1053962173398221003) (lf 68727060930667)) (node (node (lf 10134659219) (lf 12214919222) (lf 10134659219) (lf 10134659219)) (lf 12349374612) (lf 120960574849172) (lf 16175177961)) (node (node (lf 120409073868947) (lf 131951596797976) (lf 120409073868947) (lf 120409073868947)) (lf 16980091067) (lf 53332555767837) (lf 16980517057)) (node (node (lf 1351717) (lf 131954818023496) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 13134568226422339960868) (lf 3424567))) (node (node (node (lf 1122439) (lf 3506553) (lf 1122439) (lf 1122439)) (lf 11879686309) (lf 14832738501) (lf 139104396091597)) (node (node (lf 30238247673875) (lf 16107233392) (lf 30238247673875) (lf 30238247673875)) (lf 31339772715033) (lf 53332287348809) (lf 2039991)) (node (node (lf 12684894365) (lf 136350717116456) (lf 12684894365) (lf 12684894365)) (lf 35738356211743) (lf 8265136760400524181660) (lf 3449251)) (node (node (lf 56628540137507) (lf 14362116182) (lf 56628540137507) (lf 56628540137507)) (lf 56630687899719) (lf 62129454243913) (lf 3506497))) (node (node (node (lf 9887797121271134814212) (lf 1187973) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702695) (lf 14966972619) (lf 69826438324327)) (node (node (lf 7896026205551489900678) (lf 14227767313) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12416524441) (lf 119311441764505) (lf 16711884985)) (node (node (lf 14966595743) (lf 139650191573046) (lf 14966595743) (lf 14966595743)) (lf 140200551866527) (lf 123710025195735) (lf 3244303)) (node (node (lf 57727649128457) (lf 128657893703776) (lf 57727649128457) (lf 57727649128457)) (lf 48933703852103) (lf 132506789404873) (lf 3178833))) (node (node (node (lf 1433759) (lf 15033475168) (lf 1433759) (lf 1433759)) (lf 62126769446953) (lf 132505178595529) (lf 9372026984762366017710)) (node (node (lf 1269787) (lf 16912449553) (lf 1269787) (lf 1269787)) (lf 104466222637226) (lf 1558297154291458074) (lf 2089199)) (node (node (lf 87045020344130017658339344) (lf 117660629778496) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12953575613) (lf 53332555800657) (lf 3522847)) (node (node (lf 8560118009301034123400) (lf 131957099724906) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 58829979623499) (lf 59930564976683) (lf 3440993)))) (node (node (node (node (lf 73733) (lf 3375473) (lf 73733) (lf 73733)) (lf 1053944579064430763) (lf 5436448843) (lf 59930565189709)) (node (node (lf 1220629) (lf 12886007872) (lf 1220629) (lf 1220629)) (lf 34638441930775) (lf 1540282755513507862) (lf 16175145137)) (node (node (lf 981886983818403986) (lf 100066832859176) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953559197) (lf 139103322218715) (lf 16711950529)) (node (node (lf 11342749859) (lf 117661971955796) (lf 11342749859) (lf 11342749859)) (lf 117111478853827) (lf 1612349146718330918) (lf 3178809))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 1695823) (lf 1080994218401956012)) (node (node (lf 47832447000599) (lf 16912539772) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023593) (lf 48934106505241) (lf 1892567)) (node (node (lf 14832607389) (lf 105565330604086) (lf 14832607389) (lf 14832607389)) (lf 69823216705591) (lf 53332690034775) (lf 3383707)) (node (node (lf 100616656707747) (lf 136353804124246) (lf 100616656707747) (lf 100616656707747)) (lf 98530627489893313900199942) (lf 57731273269289) (lf 3178821))) (node (node (node (lf 1679517) (lf 12214255621) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 16040845519) (lf 69826438291503)) (node (node (lf 48932092846103) (lf 14630469649) (lf 48932092846103) (lf 48932092846103)) (lf 136901614182553) (lf 123709622493337) (lf 2072701)) (node (node (lf 12819095703) (lf 117660227125306) (lf 12819095703) (lf 12819095703)) (lf 9371810785588483047582) (lf 123710025162959) (lf 3424531)) (node (node (lf 89464347826477860678565896) (lf 139653010145376) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 119310502125765) (lf 128108608430249) (lf 3424599))) (node (node (node (lf 139273) (lf 15436128358) (lf 139273) (lf 139273)) (lf 106114751783085) (lf 8265082710607389065360) (lf 1974385)) (node (node (lf 50031738740763) (lf 92369177608216) (lf 50031738740763) (lf 50031738740763)) (lf 1548349) (lf 122060556427466) (lf 140203773386943)) (node (node (lf 123708011454617) (lf 126456722931776) (lf 123708011454617) (lf 123708011454617)) (lf 12953559201) (lf 12986944728738600452128) (lf 3375401)) (node (node (lf 58827831877675) (lf 136355548954736) (lf 58827831877675) (lf 58827831877675)) (lf 12175328513094859710530) (lf 1630363545428901930) (lf 3391845))))) (node (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 102816082665643) (lf 139654889193596) (lf 102816082665643) (lf 102816082665643)) (lf 129207314784459) (lf 130857723322570)) (node (node (lf 1319057) (lf 16912523388) (lf 1319057) (lf 1319057)) (lf 8855301943827497320592) (lf 1744981) (lf 13577312605488510992464)) (node (node (lf 120407194837147) (lf 116558433779736) (lf 120407194837147) (lf 120407194837147)) (lf 11658900736126696652828) (lf 122060489179290) (lf 17114800369)) (node (node (lf 8265006124671490523280) (lf 139650862661696) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1450199766641705027) (lf 15101321377) (lf 3326251))) (node (node (node (lf 1220741) (lf 3506545) (lf 1220741) (lf 1220741)) (lf 4094042157) (lf 14027432139) (lf 110016824868412175078228012)) (node (node (lf 14295408787) (lf 14630838362) (lf 14295408787) (lf 14295408787)) (lf 12819308727) (lf 14967054551) (lf 991317)) (node (node (lf 6241394717) (lf 117659019165736) (lf 6241394717) (lf 6241394717)) (lf 16980091037) (lf 139103053766861) (lf 1135043461647171776)) (node (node (lf 30239321546787) (lf 128657088397396) (lf 30239321546787) (lf 30239321546787)) (lf 954873085387358340) (lf 1071984270166769830) (lf 3277117))) (node (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (lf 4228259887) (lf 7449731147) (lf 62129856929871)) (node (node (lf 87421443301523) (lf 11274616849) (lf 87421443301523) (lf 87421443301523)) (lf 12416639145) (lf 66526426865689) (lf 8121032793)) (node (node (lf 4228128799) (lf 123157516910646) (lf 4228128799) (lf 4228128799)) (lf 106115691405487) (lf 69825498701903) (lf 3195149)) (node (node (lf 8486285992611741450374) (lf 126458467762266) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 118211393167559) (lf 66527500738601) (lf 3424585))) (node (node (node (lf 647185) (lf 12885991488) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 53331750395977) (lf 132507192090799)) (node (node (lf 88520954929301) (lf 1187940) (lf 88520954929301) (lf 88520954929301)) (lf 1414164371881811994) (lf 136903761928345) (lf 139104060407996)) (node (node (lf 35736342749209) (lf 128655343566906) (lf 35736342749209) (lf 35736342749209)) (lf 35738221944865) (lf 140202699612367) (lf 3490073)) (node (node (lf 101716705222823) (lf 16912449636) (lf 101716705222823) (lf 101716705222823)) (lf 8560262142083443769540) (lf 1117024664621465800) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3441003) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 129207314768067) (lf 130857655943338)) (node (node (lf 1543675923) (lf 1187975) (lf 1543675923) (lf 1543675923)) (lf 12684927125) (lf 120960776315076) (lf 13577312604388730732592)) (node (node (lf 102815008776339) (lf 10201366552) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472891) (lf 68725987057755) (lf 16980582625)) (node (node (lf 11476967587) (lf 13422592072) (lf 11476967587) (lf 11476967587)) (lf 111063963566275) (lf 7047258149) (lf 3244337))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (lf 11611234469) (lf 14027432133) (lf 132507057873069)) (node (node (lf 14295474325) (lf 15435874311) (lf 14295474325) (lf 14295474325)) (lf 35737953558569) (lf 48934106603593) (lf 2089209)) (node (node (lf 12684861595) (lf 126455112319016) (lf 12684861595) (lf 12684861595)) (lf 35738356244527) (lf 123709890928797) (lf 3219847)) (node (node (lf 56628540153895) (lf 139652204838996) (lf 56628540153895) (lf 56628540153895)) (lf 47833655337027) (lf 57731273498697) (lf 3408193))) (node (node (node (lf 237585) (lf 3539327) (lf 237585) (lf 237585)) (lf 7449468967) (lf 14966989007) (lf 62129856897071)) (node (node (lf 118208171548823) (lf 12885426193) (lf 118208171548823) (lf 118208171548823)) (lf 12953526441) (lf 66526426767385) (lf 2040025)) (node (node (lf 86441664369572614550798358) (lf 131953610063926) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911309471) (lf 69825364451359) (lf 3326221)) (node (node (lf 1384489) (lf 139652607492186) (lf 1384489) (lf 1384489)) (lf 8486466157489772093574) (lf 62129453998121) (lf 3195211))) (node (node (node (lf 1302663) (lf 14362001413) (lf 1302663) (lf 1302663)) (lf 62126769446959) (lf 101553310987325458780586000) (lf 131407411994831)) (node (node (lf 7969822186296669536392) (lf 16107315312) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105016045559963) (lf 51133398212635) (lf 210015244632126)) (node (node (lf 53328528777241) (lf 139650460008506) (lf 53328528777241) (lf 53328528777241)) (lf 11806208975238779502624) (lf 9371954918371161129118) (lf 3244315)) (node (node (lf 8560118009301034123428) (lf 136354877866086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8560262142083443769480) (lf 1117024664621220008) (lf 3318163)))) (node (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (lf 129205167022243) (lf 1053962173263995074) (lf 62129722712141)) (node (node (lf 10403094675) (lf 12482723847) (lf 10403094675) (lf 10403094675)) (lf 12617810068) (lf 990910679573102740) (lf 16175177937)) (node (node (lf 837756402579759250) (lf 136349643374616) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021037) (lf 105181121517887267174711324) (lf 16980385985)) (node (node (lf 55528357437477) (lf 136352864600136) (lf 55528357437477) (lf 55528357437477)) (lf 55531042054213) (lf 1892455) (lf 3473719))) (node (node (node (lf 1237127) (lf 3539321) (lf 1237127) (lf 1237127)) (lf 12685025453) (lf 15906480325) (lf 139104396091565)) (node (node (lf 47830433718291) (lf 16643981319) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136297) (lf 66526963769431) (lf 2089191)) (node (node (lf 14832378013) (lf 138549740404776) (lf 14832378013) (lf 14832378013)) (lf 69823350956087) (lf 9298167940976811278492) (lf 3482023)) (node (node (lf 56628540203047) (lf 126458199326806) (lf 56628540203047) (lf 56628540203047)) (lf 47834057990211) (lf 62129454243881) (lf 3522881))) (node (node (node (lf 1286289) (lf 10200743941) (lf 1286289) (lf 1286289)) (lf 12819243183) (lf 16040714443) (lf 69826438324303)) (node (node (lf 7896026205551422750854) (lf 14228267092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16711622825) (lf 123709622509769) (lf 16712016089)) (node (node (lf 10671579287) (lf 105565599039546) (lf 10671579287) (lf 10671579287)) (lf 9371810785588751548590) (lf 123710025195727) (lf 3260687)) (node (node (lf 89464347826477860678582308) (lf 131956428636256) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 99135754527527676485877828) (lf 132506789404841) (lf 3211601))) (node (node (node (lf 1695903) (lf 819205) (lf 1695903) (lf 1695903)) (lf 91880723694654925561987088) (lf 123709085556937) (lf 8855513644349823500462)) (node (node (lf 32437673631771) (lf 16912621692) (lf 32437673631771) (lf 32437673631771)) (lf 104466222637210) (lf 12765570287955624935450) (lf 2089183)) (node (node (lf 106113677910169) (lf 119859653066816) (lf 106113677910169) (lf 106113677910169)) (lf 12953575609) (lf 53332555735073) (lf 3277089)) (node (node (lf 8560118009301034107016) (lf 136355146301546) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 58829979639883) (lf 61030076604459) (lf 3473761)))) (node (node (node (node (lf 172037) (lf 3408241) (lf 172037) (lf 172037)) (lf 1053944578930204834) (lf 5167996997) (lf 59930565189677)) (node (node (lf 10182981046451145187332) (lf 13422878792) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 34638307581975) (lf 1540279456911376406) (lf 16174948529)) (node (node (lf 981886983952621714) (lf 102265856147496) (lf 981886983952621714) (lf 981886983952621714)) (lf 16980123837) (lf 123709890977949) (lf 1144052860462170336)) (node (node (lf 11611185315) (lf 119860995244116) (lf 11611185315) (lf 11611185315)) (lf 117111747289283) (lf 1612345848116068390) (lf 3391803))) (node (node (node (lf 40134926082057) (lf 3391869) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 5436465227) (lf 1135039063399170220)) (node (node (lf 47830836371475) (lf 17046683655) (lf 47830836371475) (lf 47830836371475)) (lf 66524816023577) (lf 66526426882073) (lf 1892535)) (node (node (lf 8117414157133615939732) (lf 109963377180726) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216705583) (lf 69825498701915) (lf 3178761)) (node (node (lf 127004935774371) (lf 138552827412566) (lf 127004935774371) (lf 127004935774371)) (lf 98531217785703672605851654) (lf 66528037642341) (lf 3162439))) (node (node (node (lf 1679533) (lf 12214902838) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 8781650092566125297862) (lf 110620845065368920025317422)) (node (node (lf 84628054252200188107210772) (lf 14630920282) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9150449853405433495704) (lf 136903762026697) (lf 1711436585126035516)) (node (node (lf 14966579351) (lf 119859250413626) (lf 14966579351) (lf 14966579351)) (lf 9371806279240076607646) (lf 140202833862871) (lf 3227925)) (node (node (lf 97318121824421) (lf 15435874404) (lf 97318121824421) (lf 97318121824421)) (lf 128106595147973) (lf 136905372803273) (lf 3473751))) (node (node (node (lf 270353) (lf 16107217008) (lf 270353) (lf 270353)) (lf 132503030849709) (lf 8855378520966094717072) (lf 62129856946225)) (node (node (lf 50031738707987) (lf 100065759117336) (lf 50031738707987) (lf 50031738707987)) (lf 35738222026797) (lf 999920078253801626) (lf 17114833145)) (node (node (lf 7084274890716363292816) (lf 128655746220096) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7121298999747529801888) (lf 12986944728738332016672) (lf 3424553)) (node (node (lf 58827831894059) (lf 138554572243056) (lf 58827831894059) (lf 58827831894059)) (lf 120410416455883) (lf 131407546245323) (lf 3424613))))) (node (node (node (node (node (lf 1335429) (lf 3506535) (lf 1335429) (lf 1335429)) (lf 129204361732267) (lf 120410416439491) (lf 130857723322538)) (node (node (lf 1450129) (lf 17046683653) (lf 1450129) (lf 1450129)) (lf 8855301943827497287824) (lf 121510599237781) (lf 13577312605488510992432)) (node (node (lf 102814874558611) (lf 117657945423896) (lf 102814874558611) (lf 102814874558611)) (lf 12953559227) (lf 1810525) (lf 17114800353)) (node (node (lf 1335331) (lf 116561655005256) (lf 1335331) (lf 1335331)) (lf 13356277955) (lf 15101272225) (lf 3457325))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (lf 7315267629) (lf 13758980293) (lf 110016824881924623227781164)) (node (node (lf 10537345173) (lf 15033491552) (lf 10537345173) (lf 10537345173)) (lf 105015642742935) (lf 999917878962077846) (lf 1024101)) (node (node (lf 6241624093) (lf 119858042454056) (lf 6241624093) (lf 6241624093)) (lf 9298023808194401632412) (lf 139103053766813) (lf 3162371)) (node (node (lf 56627600613411) (lf 131955623329876) (lf 56627600613411) (lf 56627600613411)) (lf 954875284410613892) (lf 1908841) (lf 3309885))) (node (node (node (lf 6198790635083801870468) (lf 3441023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449485359) (lf 7449731143) (lf 62129856929839)) (node (node (lf 100615582834835) (lf 11275477032) (lf 100615582834835) (lf 100615582834835)) (lf 12416639129) (lf 66526963769417) (lf 8120901689)) (node (node (lf 6375612447) (lf 12214632502) (lf 6375612447) (lf 6375612447)) (lf 106115691405471) (lf 69825498701855) (lf 3244301)) (node (node (lf 8486322021408760414342) (lf 131956025983066) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 127007486189767) (lf 57731139051561) (lf 3457353))) (node (node (node (lf 9961593105864873607174) (lf 13422862408) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 62127843418185) (lf 132507192058063)) (node (node (lf 119309428007061) (lf 15435874321) (lf 119309428007061) (lf 119309428007061)) (lf 11584834534455803985946) (lf 9150593986187843141784) (lf 2089087)) (node (node (lf 53328528793625) (lf 131953878499386) (lf 53328528793625) (lf 53328528793625)) (lf 35737953509409) (lf 9371954918371161194702) (lf 3522841)) (node (node (lf 128105521160357) (lf 17046683748) (lf 128105521160357) (lf 128105521160357)) (lf 7969930299079227113608) (lf 1117024664621465768) (lf 3440987)))) (node (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (lf 102816082649251) (lf 981897982156300482) (lf 1941613)) (node (node (lf 1812127763) (lf 10201653272) (lf 1812127763) (lf 1812127763)) (lf 12617973924) (lf 120960776315028) (lf 16175194349)) (node (node (lf 120407194820755) (lf 126454038577176) (lf 120407194820755) (lf 120407194820755)) (lf 12685107373) (lf 53332555816989) (lf 16980582593)) (node (node (lf 11476983971) (lf 126457259802696) (lf 11476983971) (lf 11476983971)) (lf 1613893) (lf 7315693605) (lf 3309873))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (lf 12684992683) (lf 14832771277) (lf 139104127639757)) (node (node (lf 7822122132367603810436) (lf 15436144742) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737953558553) (lf 66526426882133) (lf 2040039)) (node (node (lf 14832345243) (lf 128654135607336) (lf 14832345243) (lf 14832345243)) (lf 35738356244511) (lf 139103053717709) (lf 3227907)) (node (node (lf 30239724199971) (lf 119861129461846) (lf 30239724199971) (lf 30239724199971)) (lf 47834058006599) (lf 57731273498665) (lf 3440961))) (node (node (node (lf 368657) (lf 1105925) (lf 368657) (lf 368657)) (lf 7449600047) (lf 16040730831) (lf 69826572574799)) (node (node (lf 6715326495144419672198) (lf 12886089792) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953526425) (lf 123709622509781) (lf 2039993)) (node (node (lf 10805829787) (lf 136351656640566) (lf 10805829787) (lf 10805829787)) (lf 140200551866551) (lf 69825364418639) (lf 3162383)) (node (node (lf 22542605918217) (lf 15033204832) (lf 22542605918217) (lf 22542605918217)) (lf 8486466157489704943750) (lf 66527500509225) (lf 3293515))) (node (node (node (lf 1433735) (lf 14362386518) (lf 1433735) (lf 1433735)) (lf 35737416605737) (lf 101553901283135817486237712) (lf 140203773485231)) (node (node (lf 7969822190145161576584) (lf 16643981329) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399583387) (lf 52232909840411) (lf 210015244501054)) (node (node (lf 53330676293661) (lf 109964048269376) (lf 53330676293661) (lf 53330676293661)) (lf 11806208975238511067168) (lf 9371954918370892693662) (lf 3277083)) (node (node (lf 8560081976655523119240) (lf 138553901154406) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8560262142083443753096) (lf 1925227) (lf 3375457)))) (node (node (node (node (lf 873787397950718084) (lf 3309935) (lf 873787397950718084) (lf 873787397950718084)) (lf 837765199746654370) (lf 1053962173398212802) (lf 62129722712109)) (node (node (lf 10403111059) (lf 12483354682) (lf 10403111059) (lf 10403111059)) (lf 103366442385556) (lf 1761367) (lf 16175177905)) (node (node (lf 981871590655615122) (lf 138548666662936) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021021) (lf 123709890978005) (lf 16712081633)) (node (node (lf 10773096719422698307588) (lf 138551887888456) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 97926090784102505085681668) (lf 61029942616103) (lf 3506487))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (lf 15906250925) (lf 15906611405) (lf 1135039063399416012)) (node (node (lf 30238650343447) (lf 16644104312) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136281) (lf 53332287348761) (lf 2089175)) (node (node (lf 12684861589) (lf 139649252048936) (lf 12684861589) (lf 12684861589)) (lf 69823350956079) (lf 9298167940976408625308) (lf 3514795)) (node (node (lf 88858040197222780681601030) (lf 128657222615126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 56630687883331) (lf 66527500755017) (lf 3547567))) (node (node (node (lf 1679505) (lf 10201636888) (lf 1679505) (lf 1679505)) (lf 16040468655) (lf 14966972615) (lf 69826438324271)) (node (node (lf 1253401) (lf 14362001425) (lf 1253401) (lf 1253401)) (lf 16711622809) (lf 123709622493385) (lf 16712016057)) (node (node (lf 12819095707) (lf 109963645616186) (lf 12819095707) (lf 12819095707)) (lf 9371810785588751548574) (lf 140202833862875) (lf 3293455)) (node (node (lf 89464347826474012186542088) (lf 136354475212896) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 99135754527527676485877768) (lf 136904835915977) (lf 3359063))) (node (node (node (lf 1695919) (lf 1089636) (lf 1695919) (lf 1695919)) (lf 91882494582086001678942224) (lf 132505178579145) (lf 9372026984762097385646)) (node (node (lf 50029859676187) (lf 17046683665) (lf 50029859676187) (lf 50029859676187)) (lf 103366643761306) (lf 1558297154224209946) (lf 17114718399)) (node (node (lf 106113677893785) (lf 123158187999296) (lf 106113677893785) (lf 106113677893785)) (lf 12953559225) (lf 12986944728738600517712) (lf 3227941)) (node (node (lf 1400875) (lf 138554169589866) (lf 1400875) (lf 1400875)) (lf 58829979607107) (lf 1630363545496281162) (lf 3490145)))) (node (node (node (node (lf 303109) (lf 3441009) (lf 303109) (lf 303109)) (lf 1417261) (lf 6241755211) (lf 68727060930661)) (node (node (lf 10268876947) (lf 14227767303) (lf 10268876947) (lf 10268876947)) (lf 1396149973103861798) (lf 12617996333166656798742) (lf 8892402629997261095088)) (node (node (lf 1286173) (lf 105564391079976) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 121510733455565) (lf 1144052860462039232)) (node (node (lf 11611218085) (lf 123159530176596) (lf 11611218085) (lf 11611218085)) (lf 117111747322053) (lf 15638257831) (lf 3440955))) (node (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8707709976289488486564) (lf 5436465223) (lf 1957999)) (node (node (lf 47832446984211) (lf 17046757502) (lf 47832446984211) (lf 47832446984211)) (lf 66524279021593) (lf 53332287332425) (lf 1761463)) (node (node (lf 1302559) (lf 116560447045686) (lf 1302559) (lf 1302559)) (lf 69823216705567) (lf 53332690001999) (lf 3211529)) (node (node (lf 100617059377319) (lf 139652339056726) (lf 100617059377319) (lf 100617059377319)) (lf 113812943986883) (lf 62129454227529) (lf 3211591))) (node (node (node (lf 918828892453732484) (lf 12482723845) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226791) (lf 1712209) (lf 110621361574202983892762670)) (node (node (lf 84628054252196339615170568) (lf 15033171985) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1531963) (lf 119311307448473) (lf 16980484317)) (node (node (lf 14966841503) (lf 123157785346106) (lf 14966841503) (lf 14966841503)) (lf 1581121) (lf 122610245099727) (lf 3162391)) (node (node (lf 101716168335525) (lf 15704342628) (lf 101716168335525) (lf 101716168335525)) (lf 110514274869385) (lf 136905372803241) (lf 3490135))) (node (node (node (lf 401425) (lf 16643981317) (lf 401425) (lf 401425)) (lf 106114751783081) (lf 8855446076609906966672) (lf 62129856913489)) (node (node (lf 10404224882845128286226) (lf 102264782405656) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738222026781) (lf 122060556427418) (lf 17114833137)) (node (node (lf 8264866511433774596240) (lf 131954281152576) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1597507) (lf 12986944727638820388896) (lf 3457321)) (node (node (lf 58827831861283) (lf 139654083887216) (lf 58827831861283) (lf 58827831861283)) (lf 129206509478091) (lf 131407546245291) (lf 3539301))))) (node (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (lf 102815948431523) (lf 129206509461699) (lf 1071986469458493610)) (node (node (lf 1712273) (lf 17046741118) (lf 1712273) (lf 1712273)) (lf 12685090965) (lf 119311307415701) (lf 13577312605488510795824)) (node (node (lf 120407060603027) (lf 119856968712216) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187757) (lf 53332555817045) (lf 17114800321)) (node (node (lf 2886000675) (lf 117661166649416) (lf 2886000675) (lf 2886000675)) (lf 13624713411) (lf 8302034753247350751392) (lf 3178801))) (node (node (node (lf 1613957) (lf 3375481) (lf 1613957) (lf 1613957)) (lf 90673421238059478307651620) (lf 14832738507) (lf 139104396091627)) (node (node (lf 117108525703317) (lf 819207) (lf 117108525703317) (lf 117108525703317)) (lf 855785096552431766) (lf 1777753) (lf 1024085)) (node (node (lf 10805813403) (lf 123156577386536) (lf 10805813403) (lf 10805813403)) (lf 1564735) (lf 123709890928845) (lf 3187075)) (node (node (lf 30239724216359) (lf 136353669906516) (lf 30239724216359) (lf 30239724216359)) (lf 1630279) (lf 62129454243941) (lf 3350935))) (node (node (node (lf 7379382255801213173892) (lf 3473791) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3154468903) (lf 7449862223) (lf 69826572574823)) (node (node (lf 118207768879251) (lf 12214255633) (lf 118207768879251) (lf 118207768879251)) (lf 16711622839) (lf 53332287234073) (lf 1693419987324829752)) (node (node (lf 2080595991) (lf 126456051843126) (lf 2080595991) (lf 2080595991)) (lf 140200686117051) (lf 69825364451415) (lf 3260685)) (node (node (lf 8486322024707362447494) (lf 136354072559706) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 127008023044291) (lf 66528037642313) (lf 3490121))) (node (node (node (lf 1302673) (lf 14227767301) (lf 1302673) (lf 1302673)) (lf 62125695688749) (lf 62128917192781) (lf 132507192058031)) (node (node (lf 6789122479188201341064) (lf 15436226662) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1414164371814563866) (lf 1794139) (lf 69826438225983)) (node (node (lf 53330676293663) (lf 136351925076026) (lf 53330676293663) (lf 53330676293663)) (lf 11806208975238779568176) (lf 8265145767599913156766) (lf 3162395)) (node (node (lf 128105521225897) (lf 128658296356966) (lf 128105521225897) (lf 128105521225897)) (lf 8560226109437932765320) (lf 1080992019110232232) (lf 3490139)))) (node (node (node (node (lf 1335443) (lf 3539307) (lf 1335443) (lf 1335443)) (lf 129204361715875) (lf 1053955576194228418) (lf 62129722712165)) (node (node (lf 1234000593027235859) (lf 11275395112) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12617973908) (lf 118761551593620) (lf 16175194345)) (node (node (lf 120409073901723) (lf 128653061865496) (lf 120409073901723) (lf 120409073901723)) (lf 12685107357) (lf 53332555767885) (lf 16980517089)) (node (node (lf 93469629776035) (lf 128656283091016) (lf 93469629776035) (lf 93469629776035)) (lf 55530236715075) (lf 59930162274341) (lf 3359031))) (node (node (node (lf 581639) (lf 3473785) (lf 581639) (lf 581639)) (lf 15906218155) (lf 15906513101) (lf 139104127639725)) (node (node (lf 1237015) (lf 16107044871) (lf 1237015) (lf 1237015)) (lf 66524816023607) (lf 48934106603545) (lf 2040023)) (node (node (lf 10805813397) (lf 131952670539816) (lf 10805813397) (lf 10805813397)) (lf 69823350956091) (lf 139103053717661) (lf 3350935)) (node (node (lf 56628003266595) (lf 123159664394326) (lf 56628003266595) (lf 56628003266595)) (lf 56630151028807) (lf 66528037642343) (lf 3473729))) (node (node (node (lf 630801) (lf 1089553) (lf 630801) (lf 630801)) (lf 11879702699) (lf 13893198023) (lf 69826572574767)) (node (node (lf 7896026202252887867526) (lf 13422960712) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16711688377) (lf 119311441764553) (lf 16712016057)) (node (node (lf 10805829783) (lf 138550679928886) (lf 10805829783) (lf 10805829783)) (lf 140200551866543) (lf 69825364418591) (lf 3211535)) (node (node (lf 57727112241161) (lf 126458870415456) (lf 57727112241161) (lf 57727112241161)) (lf 1646665) (lf 136905372803303) (lf 3342667))) (node (node (node (lf 1695879) (lf 14630821978) (lf 1695879) (lf 1695879)) (lf 62126769446957) (lf 123709085573321) (lf 9372026984762366017742)) (node (node (lf 7969822190145161560200) (lf 16644186232) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911211163) (lf 1558297154291458122) (lf 1720444884026638398)) (node (node (lf 53330676293657) (lf 116561118134336) (lf 53330676293657) (lf 53330676293657)) (lf 11806208974138999439392) (lf 1843297) (lf 3490079)) (node (node (lf 8560118005452542083208) (lf 139653412798566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1663051) (lf 61030211084363) (lf 3408225)))) (node (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (lf 1053937981860438178) (lf 1679437) (lf 68726792478821)) (node (node (lf 84672462880915) (lf 12885426183) (lf 84672462880915) (lf 84672462880915)) (lf 1499191) (lf 1540282755513507910) (lf 16175145169)) (node (node (lf 981886983952629915) (lf 139648178307096) (lf 981886983952629915) (lf 981886983952629915)) (lf 12953559213) (lf 123709890977997) (lf 16712081601)) (node (node (lf 95119098552483) (lf 139651399532616) (lf 95119098552483) (lf 95119098552483)) (lf 112713432342723) (lf 1612349146718330950) (lf 3522871))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (lf 12684992677) (lf 8707854109071898132676) (lf 1135039063399415980)) (node (node (lf 47830836387863) (lf 16912449543) (lf 47830836387863) (lf 47830836387863)) (lf 35737953443865) (lf 66526426882121) (lf 2089143)) (node (node (lf 14832345237) (lf 102266795671606) (lf 14832345237) (lf 14832345237)) (lf 69823350956063) (lf 1826911) (lf 3547567)) (node (node (lf 96218610196643) (lf 131955757547606) (lf 96218610196643) (lf 96218610196643)) (lf 56630687948871) (lf 66527500754985) (lf 3424579))) (node (node (node (lf 1417373) (lf 11275378728) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 16040714439) (lf 69826438291535)) (node (node (lf 31338296188951) (lf 14362484822) (lf 31338296188951) (lf 31338296188951)) (lf 106115288604825) (lf 136904298930389) (lf 16711884985)) (node (node (lf 14966579355) (lf 116560715481146) (lf 14966579355) (lf 14966579355)) (lf 9371810785588751483038) (lf 123710025195679) (lf 3326223)) (node (node (lf 89464347826477860678582280) (lf 138553498501216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 99135754527527676485861384) (lf 136904835915945) (lf 3408215))) (node (node (node (lf 927837191354318982) (lf 15435874309) (lf 927837191354318982) (lf 927837191354318982)) (lf 91882494649641645356941328) (lf 132506252353737) (lf 9372022478413690945710)) (node (node (lf 50031738724379) (lf 17046839422) (lf 50031738724379) (lf 50031738724379)) (lf 104466155389082) (lf 122610379350219) (lf 17114587327)) (node (node (lf 123705863938201) (lf 12885721152) (lf 123705863938201) (lf 123705863938201)) (lf 12953559217) (lf 12986944728738600517664) (lf 3227943)) (node (node (lf 32438613270563) (lf 139653681234026) (lf 32438613270563) (lf 32438613270563)) (lf 12175256455500821782594) (lf 1630363545496281130) (lf 3514795)))) (node (node (node (node (lf 565253) (lf 3457393) (lf 565253) (lf 565253)) (lf 3288703019) (lf 6241787981) (lf 62129722662989)) (node (node (lf 117108257235091) (lf 14228185172) (lf 117108257235091) (lf 117108257235091)) (lf 1396149973103861782) (lf 1540282755446259734) (lf 1024121)) (node (node (lf 4093878299) (lf 109962437656616) (lf 4093878299) (lf 4093878299)) (lf 139101174472861) (lf 139103053766869) (lf 1144052859925168320)) (node (node (lf 774711505958748292) (lf 14227898452) (lf 774711505958748292) (lf 774711505958748292)) (lf 7822338331541218279556) (lf 16040911015) (lf 3506491))) (node (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719403) (lf 5302214727) (lf 62129856929895)) (node (node (lf 47832447049751) (lf 10200743953) (lf 47832447049751) (lf 47832447049751)) (lf 11511308765289750265880) (lf 66526963769429) (lf 1144050660230742198)) (node (node (lf 2214846491) (lf 117659958689846) (lf 2214846491) (lf 2214846491)) (lf 69823216672799) (lf 69825498701911) (lf 3227913)) (node (node (lf 127005338443943) (lf 123159932829786) (lf 127005338443943) (lf 127005338443943)) (lf 118210990497987) (lf 62129454227497) (lf 3227975))) (node (node (node (lf 253969) (lf 12483338298) (lf 253969) (lf 253969)) (lf 16040452263) (lf 53331750412361) (lf 132507192090855)) (node (node (lf 84628054252200188107210760) (lf 15033573472) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 33539064422427) (lf 136903762026649) (lf 16980484285)) (node (node (lf 8191210140627843104918) (lf 12483067962) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222010417) (lf 140202699612375) (lf 3375385)) (node (node (lf 92919941079177) (lf 16107044964) (lf 92919941079177) (lf 92919941079177)) (lf 128107668906181) (lf 132506789159081) (lf 3539287))) (node (node (node (lf 663569) (lf 16644087928) (lf 663569) (lf 663569)) (lf 106114751766697) (lf 8855446076609906933904) (lf 62129856716849)) (node (node (lf 10404368998033204142098) (lf 105563317338136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723839311931) (lf 999920078253801626) (lf 17114833121)) (node (node (lf 8265006124671624773776) (lf 136352327729216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 5033730115) (lf 15101321437) (lf 3522857)) (node (node (lf 10994520702001000833058) (lf 138555109113976) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 120410282221763) (lf 130307900137643) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p2223197 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a1259fc04309c603b259ec0b912052cee52d8ada967308ac17841b18362166259bc6510dd120660a6812702f91ffe34188190ffd200642286470b4e200231bc2f705e204ac3a746358c6a016c31b47bb906a1eea400c82d1002166259ac5bf15b12cce19c82e295db28843758a75865e24e224dc05900ae18e21aac0b915da126a1a9c35500e20d4a3eac2ad02de2b6c1b48a750fa92cc62a786ec965f2be4510449b817212e424d4b2d900220b4595c8450dd52ca6297852d00b914f629e857b087a125a593c15d06ad2c961558b2386520a72541c03515052c860118027091d2c7e35586b513711d3641a874c963b0e1c2074b1b804604d453f4a5d90ea297258cc2710d151fee41687fa8ec320b43b04b17962e211a3e1c82d0f851e5e3da8796962f200c2cb4b15892e165c589c8030fb52c4653086e8961f169c5478adf0dd92b962588ae4961b29cc3634b0b89961b1a584c64115f22b5a583c8470d12207e410881e960b16c4581c4b1076211a41e94b01865e1baa57fc64707622bf653286e895e702e41568adb06662bb6540829e90570a7c522829c8ea31d4403247f595e623ba39cca850aed15ae0b785770abf20ac36340678fee1fd2029c06711de014c35888c880a7157c576806711de15ac475805311ae14dc282857f11be1ce425a8ad111811ce64668afd0fda1ce43ea8ad115b62302568c08301020b5426f8ad095fb020c04085750aee11a40b788cf1182136c16a8ad08e0f05bc56d80690aed157e2af80670e0e23ba033c06715e915ae03388f30abe1c0c2b5406995361fb2033c05315da01a4033851f0a52159a57dc6470dd12be6341883f907e2066420881895ef19d43014af58d3e23ca568c0a901dd15ae34f88ee80a7014c2afc55f11e61a94471455f95da01a4033851f0a5215aa2adc63f0b2d015623484c50ae9014e02980550ab6157c2998ad115e71a844714af181460a4a577c0a905b52bb657688d28e63200439888450dd12bb635488e295d705bc2bb4ae983561662573c4bd15cb11a42ba4ae3866629f454f4ae1908a1e46416879095bf211456ec82d10012a063ee87f70f2920ae540882a95b702e424c4ad984e21a1256bc6410dd12b5628f84f895a70c9c3764ad18df623ba567c8eb0e122aea566c32f0f8d1ece42583690e6f1cdc3d94acb87622b263288596958f14fc3744ac58d4a23ca561c4690d052b06234868a957f19442cc4abd857a1b1a55dc6a111dd2ae605c8ab786520a7a55ac505071a1242517ca2f053d1e3e3c788410ebd2ace38488ea945705b43a1c74300c920564208a2a8e83059c198836c8e4f1d0402847258e4e1c9232dc0650cb61d543f58814956307e40fe84f109de03dc07d83f507e228ca3e4c8350f910c7e1c3842507490c7618f831c873f10c41cf4aaf88620e92556caad155e247c2df898a955f172c2de8928955b277c4c885c5125d28e651c898d0b8a24aa51cc5ab0b5a247a292c52514712aae18d828e836f06dc0f747c590421f12554c33915112a9e19986ea954b1ce43ea84969103220443e4aa38c1a1a1a550c53f153f0ccc3764a9d876214fc5448a6594b6125a3ecc82d0fb122063ab88531102137c532488194ca1d5c42980a910e612343528a5711012a6e42087d4953308dc1484a5d86460c8452e4a978762165a52ec63100b921ae182828c8eaf21ac52e472f80ca1cbc3ab4a9188d215ea435c86b01722a4254ac53909e12a4e32b86e88eff1cdc3bf477b905a1dea548c6b110b121ae357886a94ff18c453f4a8f8c8e165a546c6470b4e1662545c3b1092d2a2629f86ec950f1ba4542ca5f0fd92a0e12e807695031cc43f847f9907a1fe253fc63300b91d8e3fb876294fb21143988791053929ee2938a79873a122a53bc78f14eb21043d44a738e6220aa3b3c8350ecd29c6415882d0f59111e37684470dd529be199829c8ed320dc3b44a5d94ba21f2536c30b05e529ae24b84450dd11df618882f28e671ccc3be4a698736122a533c739107e1ba241dc83d1075299643386a910e51f1e29d86ec83ab1f1c0ea431d863a0172531c6470d8e1bac530c82714bf210441f4a5d8d4221ca3bbc8250eed1f1e52e877c8e6b1cd43e34a5d8e6620bc3634a5b8fb220b442247bf904a1efa52cc6510dd51e063b688130f01295e05482d50dc20a3a52ac0a30919294e18b805c94a31f2441a87b8949f084c3054a4d8c1e17da525c65f0c152926214822f00b9291e21485008ef3074c3ff88410ef1291605f80bd1439200e410880294870bcc0ae84fc9483044427e4a3f874e116a51ec0b9053d28ee0d5829c9473148c02e474f8c0a182c11d842900b91d0e3a7872b80a21cac3a14a378c7e1662392c725000128d62058608946700040288725106a1d02518c29d145f209c516c8410f1d28ae3ff8596945318bc316805c944f1024512c56309f1288e18282f294430ce43754a1f880a0e2a50ec1b103661ca600080650e5220dc3a74a1b8e9e019250cc3870c05285e051848e942b06641484a138152123a508c939141f0ae448c4a0d941a26bc2628986941b12cc25b898894170aa41464a09940e27844f585a713f1281e50389db0b5e277a503c5a90b7627a225fc9b109662732256ca07095a2664259899c895b12fc25689ae940f269c4dc84a913a9281635086a3133d) (q (ReplayFast.packedGroup 6 0x184c3414ba381ee13c23b9c4f1083a13d23a3c1570a0105c60b887470ee5107e2bd841f0aed2e8601e83d4973f1c444bf433d867a0cec50d4479884611e217fc2ff173b05bc1b44b9b826603ba5ccc00b0f4d2e5e00587e08117022c24c4b958ca227aa22fc45f0af5006e00d80190eae03725c9c08d093129ae2a68a6a972315345328a92971f14fc24c4b8d8ca227425c5c9d30c82274253eca7d0dd52e264c1832912a12e1e539879c8f03191c4bc420181fe1e041004b8593be19044ee4b8392f619044be4b81841218125bfc00d001200d23f4c03b07ad187e30f84670d05144e02887e90a252df62288b1c96f72ddc1714b798c8228825bbc76510952dd64e7864713a52dce23484c70ae92c26307846916112dc647288ab0e852dbe2e6898a96db06a40d2872888c71424231857496d709c41b34b6983562afa5b3c9f108d2263a5b2c0670ae92d8e5b1899d095626225b1c4a9096226125b0ca5b0dd12d7e39b884a96b70ce414f426d84e22b02113c33d06761d0a0c9c19305f609b40fc8226946703ec5194b3f80fe01ec2bd48db939a26c429c89c0849f236c00680090016093a416c27110591da63b480fc844f186c1134a8f82e21cb43b947698ed2286a4d6ca8f135a26fc2a389ae935b14ec29f89ac951f27644de8539139529d6225845507d529b648e85bf12f9298e1098636948b119c2308742943b02ac18c828e917b02e424e48b99172246415e88fa91730ad415988f8916b252430b894484bf096c12f818e91632d4430148ad80ea11443058835042922a62e1856a914b1154228838a88ff112c23f48a382de15e2447c89f111d228619783391271227e376888d14e9226e4fb861713c92266446894b15ae252244ac63f0be922460ab8112911f254c54f89368c2318444f8861713bd223619c86ec9117116433a80710ad915a60128023052115962b480730ac92226037806b0ad921be4378889098a132c484488993121324480486f93aa244c263899290bf21bc42f48878b7e17244f040478102011a30ec61d12320ab447c461d856e0aac47d46118c2218744ee4883939a1324485486f90de26bc25d890890a3123c09b848a80a7014c28e885090df12cc264890490db093c28587e290cb0e1c1cd8854909f003c427485f93aa26e425a891290af016408948558c0620d431d485189ee148441a805c909f028c426c291051e08dc0cf48418816100c27b83a1091520f619482ab06cd20de205838a906b180c117860a905b0ca415581ab053a29dc1b345af8b5e298a412c5a7151d005643d8014904321b441e481390d220da3fbc86310691fae42d882c8fcf220c41247e390e220823f0c87f10251f7644387f68f9b21943f547cb90aa1f9a3dbc8790fc51ed643a87e08f4f215c3ee439f90be1f32127c86f0f9501e61a08a6c80ef21443db4031909e1ed2010c0210061005e00b87a68093093c1cf404780420122022c021008901060108046805301e4014403d80f200f201fc079008100a6014803e807b00a401e404180520102006c00d00ed002e00580768013002403b40159162005241ec8a1002920de44f8014906b226400a482d91220052412c8b9002920864528014902722d400a47f7917a00523f5c89b00291f9e44680148fc722b400a47e1915200523eec88f00291f3644a80148f97228c00a47b7911600523dac889002901b6036801480d701ac00a4037806e005201ac035002900c601880148f4f213400a406f80de0052019c033002901463d380508f071e9c3c140658fd601923d0c7eb0f991d1e40987468e5b204c3964001904a00023bac8250ee91d6e412875a8e7f209439f479b906e1f2a3aec8350eb90e0e4168382811f20b40474785907a1f8a3b8c83d0f351dbe42087e082971ed40a547658f6a1e823acc7b50ec91d2e3fb874a8eab1fdc3f347538fee1f72113c821044d0e0e3db8382844f1e14113414b8ee2052a3a5c76f0295023e3ac808e80cb1d5403247478ea60192028c74b00a11d163a280508e5b1d1c02840018e5a0002015c02b14890eee0168a1c84ef0b6459f427580fa09d2139c07d04ed05c603d8170832b01f4139401d803a0652060c02b018106d601681b4877300bc1dc4395805e0eea00fc01f072911ae03f846a807f006401f403d803200f204dc01b013511b603f846c808300640204aaf859e21aa1cfc08516b5009e013839e8903009c557447f810e11fa1e6c03707990f2601b83c8879700dc1e543a3804e0e8a024c031009111f6043848088f3021c23c447b810e11f2142c08708f502b601180ac82f702141424083810605ea0c0c0830301011601880448307020c0c140478062011a0bec08302f9033601980cc81a300cc06840cf8066033a0e3c035038d034e01980d285070214141417f810605fa0e2c0350389072601a81c8838700d40e143a5804e0e921d0c0270741067e012819e9033020c40c4b1d884a2c7218fc027063d2d760cc819d042d2d6e1148282965719045954b59907e1baa335c4090cd6180a406c82110192d5e02180ee96ab17fc2804809907a20225a9c15705e52d46314862b00b92d3e10582f08e9b1d340324b4d845e085a125c24d04960a723a4c0510fd61d225a5c547092d2d262348af9158d2d1e30789a2968b11741d383ea968706341784b41907e) (ReplayFast.packedGroup 6 0xc02464c4dd0919205e05482928f870b4426e80a916ad197640b865c8103020447b86a1185223ba040cabb0102233435287c28fe72b7c37747c38e1a23ca2c7c5c500760adc0b7827108d215ec3f887f30ef61f0c40f81d90fd2163c560445f8a86117a39ec73d0051231629d86e88103020435086b111dd23062548b8e8feb06240cf408181022aea368c2ab0b5a06ac2cc88070f2e29ba040cac50da2232404088c505560ccc3fa88df119e1bac460884b02de1cdc1b6827115651b4656288c90102231419987f511be1b4442587370d4223bc38488eb04e22efc46088cf8d522b4446946d18da2239c46487f511be2a8435c88d68da32b143238ace810f19045ac8b34810b14ec54f40819576309c46483330fea237c04380850102309461e88ef0d5e1ab446b88e70a7e169c377884515ba2a5c4128a8d119e0e9c0d085e107d61b440f84c3d8cf21fd41ae8c3b8dca30e63608720984b191c47386ad15752bd65168a3c8feb1fd461288ee8feb1fd457a4c378a8e2a2a552c00f0225294e1358a528f830ec455287c0986b1ac41ac454f816e153c24c4a6b9536297c5354c25984a238a619c64116011fd638587f49863102c27c4c2f866628f21b2c365158119ee306867b0dc60be41b34c2d82220bd2615c7d308d930a637d8ac4984f23ac3848ac48e7305bc39c4c258e162b12611c1110a01308607780ed0122034a60fc0a9091930761f58bd307d9306e1a08c1b0252288a60dc2c1051d306618882f0982f183c2fa4bb994322ee2013c137004e00440564c15842618225e1c291051a04d45e14c13851a3046186830f00b92f0e11d805c902f1cbc40b424384862f0a606c2d305aa01123aac75510911da621a813900b9052627a84ef029204843b442459192002c004800d0fd505163758447028a091450d4bf9814602ac08a4be397c613f23e5c8c10016003400487ca97db119c287856897af05b42888576947728ec4d94a5384de1d0a001c00314a52f360018bd6973b000c5e64b7f80062dfa531c00314c501b6001806c9113000c44448b1800622c2029c00300a501ae001806a8067000c019406f800601ba01bc003006d2ca60018b288c6f000c31b4b5180062d4253fc00314fd0c76001831c8a4b000c2924a498006292202ec00300b91d3e001874e9453000c514487f88660e823f1c0ab09191f8605584908f5f151c374423384660a0a095c12b0225175e115821487cb04b408a4035806a0e7e43d87e0806b1bec01a4077851e0a4c169819e806b000c01a86b10fd601dc51483230c4e0054316862f0c1a01ac03680210fba21fc1ac87f705060ccc1f2828f051a04a40cf877d03e21c2c1cf85a50bae17843f187b70f9a191c3d3c469165d0f960018323002a1ed401b802100de0b5416987cb0f4e067c13885bf052602ac1d2870b0dae1f8c23d83e5177e1f345f687ae964314fc2548af290ff21ec38687e090f71a843da48758586067a2b4c53f0ae91526239843682970b2415340db8172036a011c54715ad001605b8004800f03e4196814a800b152424c40038006001c002856910ea008c1638bf890f306840f748718a8e1262434c5470dd9218e29c84988f171a943f3477789f20dd622c8602828b050c0a286ec804721d400380050006008c5fc40258eee1e2a011c3750046009436b829090b70c44149437586ea218c42d8023000e0014001802510e20ca41cf829306221f9c590886890e321c4154856890e30dd44318023000e0014001802510f21e443d6887b10e121e60038005000621e43f0887b800e001400186a3181921e642d829d053e008c00380050006009414882d305aa1e9c3e581ab017221e435c882090e321fc43d8291052621c416a82f9173a1f2a43dc37510c6008c003800500060094148829305a60be43d3836704e221ea607c34f05e13036590881298171344247403d976a00f2604c26106b10bde108834f05ed29c653883688a9b15341d68496980f1904375414f829e034a602c70b0fcd0cfe329874c816b0cfc05a829e9807147c2484c018a761bb45ffc4f1064e03c417947a38e5a1e8a5fec37f07ed2fee05f849886eb008c012829106ea0a4a5fcc6a10fc12fde18d82928c9b15343264bf58a722b925f9c8450dd92fc635187e097df09c40e94bed903e2b0243dc71510f521a63538868907b09c441e4beb8762156a5f4c0ef01d6053c0bf4ae7951601a45734be78c4e180a5f2c6fb0fcd2f8e228850097c305440bf4bdf8a7e223a5eec4cd09192f6e16a8bd981520a3a5ebc321064601725eac1090a0111de23b83ea97a70e141e64b4d85e608b417b41ff848e061c0ff433185e60bd412c8b4c84930a7c12483310e99007e20d801e97a3237c00580090fc503360a980cc84930a7c12482a094a728745294bcf873a2ec25e6c00b001a00ca5e5c4cb097226e257ec5471361193632683ad15f92f262dd8928978f14542464bc580fe01f43444bc38c9e1baa5e0c52909192efe15b816f06d918863108684977b06942cc4bbb870e2ee621283a0976f0cbc5ce4bb58e7e1d125d9cbad07a50eae1d584969763133c2454baf89a2123258bc51f09192a4e2128500875f195c1d78b171525291603f8a44975b2a6c3e04bab8d5a1ac44a34ba98ede1fb25d3c32f0dd91d1e3a384f8974714345d14ba588ca))) (q (ReplayFast.packedGroup 6 0x79c03a8073063e003c00983a500b2044c1aa8357196a13fe1b886e286ab158c27f41e78e3a2f8c17586e303ce004c19385a519ba176c2ee85cf0742109460a8a2509f214dc2ae8bdb0d62333c5f98995137624cc4a7891513da0ec4158835497e72fcc56e86a51595333e6678a02959727744d889db1596262a66ecbe319b70bac3718ca9995232ae34f8caa99b30b345ec4b95972a27ca66bc9dd0ca2276a38ec1e700261c742ed83a28e3b079c009831f0746174428084f905d615742a985630e39330e6458a008e3b1b8c38e83410d7d179e4f586a31341079e0f38c4d0d5a2f8c175810905de179c2f0839d00ba066c6614cd583561cc22f3c5e719a70b4c6394a83932a2a0c4fd4cd185a60a32667c6a513c9333635289de999706ac6254cc9940626ec29f89d6997332e44d84cc7939e14fc4d94cc593fa26dc29f89d2998701d411e8aaf02f52a0e50189bb13ea275c4f68c41150533063288b14997f27a41d88990989b0c7c6264c6b93ba1cc44ed4c4d8a020bac391c6e30b3b31ac62689e2889326e429f89d483cf11245f182eb02120bbc391839d00ba16742f28197047a079c6094cbd897e27822cec19b0b391c8e2f185eb037606640c7444988921c8c2a98cb519771b8c18587208e471c8c65a4cb98a7e273265acc6b196932de4ef86a113f116762ce818e996b32ac4ff4cb3933e1a844d34cb1939a1a844ea4caf937232b635089b08893158c39186ab089131ae35286a7133d30a66148c6b120612d44ce4c6b895212bc4844c29935e266426089048e471c8c1fd8c6a8e4713fc17586e28893158c27c83470e46158c039801307f6112418f83a109aa2f1c2c380a9185132ae35089e299532784653c6a513fd329618a805c99471a7c5cb4ca18fce327e35287b4993b10d43014c9b80ba100c4584b518c0a18a45a88c27864a309a0a9c153012a034a3eec00b0fb9108e5f18b1d0a010f9e1cb83e708460e2a5d9c199176532662188316992f14e42598496992b134460f4c9389a2302c054848d08622ca45e68c91833a0a5201ec16d02de00f2605c0a9181528ce07b8a3296d70ae45b54c8f94e62c2a646c1bd054d15fe2c0857f09150f1e1e38036990b05bc4ec4c8399063212645c6a113c93226033857a990f0d041794c8582ba116413087dd801200343ee4c8388b20574130800a8eeb1dd43a24bdf97be0bc2410c00d0012002c4104c8185fa2912141c73b007d08c60f881ef04620a0a0eac2bd0076075263fc87f092131f626c8c4f091931ee1e184a4867f2a1c2bc43198caa0cfa18bc319062e017263cc4fd09f20424201805c969f0c4c5a74c7785862f0a55fcabf11fe0abc47d4abf85760ad449c47d59372244c4e3897f12ce25344ea83290a721f5210cc22d04311cc63288731157d31d61388bbe98e70664146420f841e002a638c2f502aa0452637c50b180131b6041858686130c24183805c98d71b8c634c31518cf0c4c02e4c6587e21d0a577c28d15de0a4a631c8430ee22cca495c11500ba0554189820705e12326330866300111da604f88c88b6f1da449485b713b51da62d485c3125502060408768981b02046064bc381022f0a609c08118252f360408bcc94c7020453148b1810222c2005c081001500260408008801b02040064b2981022ca231bc0810c6d2d460408b5094bb020452e4b1b81022c6a53fc08114fd0c76040831c8a4b02042924a4981022922022c08100890106040804080bb020402e474f81021d3a514c08114510f9617a82f102aa0f92630c6270c0d148604085210a3a017262fc5391515317605481338266123262dc2bb09761b1a001c0a90005316611c8292972f02040068b9698af27f4199897c98230ccc14f432581023042001c08117b20a44001823702720c9262ac23b04720a52629c081145218125ccc081001a2e625a9c15d16a53146246849109aa0e82627c0810a4e14ac02e4c4d8d5226a2625c6ef15be16623f9c6470fe62a32624c51d0a01311e19986ee988b0204004800d0069310e304860304b60852620c8050ea612c429f8a8a987f06ac2dc859a96272c4c24e4c3d8026101c10b4b8f82a62e3a614c12f0105309e08482f488cb177c56243d3950a2a221c8c46507220f4a612c2d916ad11e6224847897d70e9c58a4bdf83ea17da5d9c1bb03dd1dbe32886d08cb7297c3b786ed0dd213bc12684430cb52e7625485390ae92e3e04a811285ff0ab419482fe96ff16ac2d3899096e302040048b9c96db068413281ea96b31124211847a825b0c7c28184f9025a10c429a43938952169c1d8839308d22ecc54547e78102002c00680090fcd2b461e68acf87d20fac21583a4958b010c0f848e38102238a55dc35d17bd22a615c88a88ad70ab461744c9899215aa338c08102520172337c66f00ea19c23eac4b50fa922a626488a882e300b45b6407b80f605c2559c87716e115ae15d856a915b11644564a838b622faa1bfc4cd1781007e1bf801e8baf062c2eb40cd812a03323dbc0810016002400687b68fef02040058009001a1fda515c0811505238e0058b7e8103020447148f782ce28aa3ffc4690b6218fc3ff8bea91e714fc56b48ef89622a2a475c53f093a296c54448e78022044a46fc0a911af0b4414848d385960a32467c4b310c523360c5819e8f470c4437143018f46) (q (ReplayFast.packedGroup 6 0xdde33780f10a6e157435e8d130dc61c8417c837704c6330c0d08d071a5a1ba4422884315ba1dc42cc8b3312c1318e6548d151a3e14dc04a86b30dc6108c17c80f10d76330c6968cfb18c62262696c9451a231a844a6425b8c06096c3044c9f92be28844a24bb99772191c4a5888d12c92ee64b0888d128d23260058c9e912312041d2831f00b2016c28088910d33003c6214197832e063a347c0710ce90436086806a841f19ac24083a5063e016c3048747041e310a172c19d051907863528944838734442118d27091902560f381c31952345437e868f1772177c02c84251a36140442787470dc61c4429b80f11122025417c88c903c2181c0fa8cc319f6228444f8b7705c91a3e0e1869919523454371868f1a5a34c61ce8bcc9a5f254c19989369a5b0c7c3014be1841218220e2c103021a071402e484f89f2349c2804699977617a432f8602838b2e0403541c399521c3c6548d151a3e213c1ef8d29074a016c18f850100b22244007821b0ba2343c2ef83e103ce070c0e286bf02ae1574689868f0d31070e68a8d29063e14041d280591122024c0078157171e14dc66186bd0ada01d40e182a705521c443718be105f22814074896713aa25fc4898ba71a572d7c5db4d2988462c5c693c15706a934963508d1c909f32a468a8d1f0a6e343c0f385a517760e841d1850100b21b8c38880f111222e3c17c8093162e129c0f0884f0ba6128c35f484f909e0aa4661888f108a210c53987710d8e259c2eacb331299078635d85e9058617540f082a69a47241425b89009a4325a419c894e829f03bc427814f01d5347e27c8d11063d34764af832f12ed346e5dd83a1086213e268cc6511601345e4b1832f12f5345628f84809a2700240894d1189f22a4c0398b1c9a1f1bf465446998d32098a686c32912ed341e68386470c82279a683c9e90ca227c2681c2cf051d079e36481e719470bac6594be3841618225dcc5df0741295603683589433339410586050c12102433a478b80de19d227bc4f70c06116433a451b8a36017238dc13702720a4a2eac2c305210dc6162829086b705640aa809700d50c560058d0c85df0c5c14742eb8a3e32a2130c51f0d5632a2129c3250525079e1ad831504c205741ad82eb06e2340c12981e705de0e641fdc78b0f690bbe5dd850105de18221b8cce504a50bae0ae835b04a6079c6188a4109fa01b43da806f05d61b8c35287e684c30d6c12981e7063e0fec61184f904c20dc437c8459001a0e8c037871b0bb6175433a43718c0e0bbc280426184c22864036435b84a6079c683815d14aa0d6c3718a9306e21bdc1ab435b94aa079c1298d0702ba2a4c1ad800917c611641aa8ce117710d6e52a81e704a6341c0ae8d0f06b60d5c68883990d7a01bc4448719194534465dd85010226015c6214d0f94aa079c129815d144e0034686c00919412ee65dc8602952713e427e8bbb06aa338252ac1e704a6341c1308a9314322ee403683df14a9342e4a282b51215341e18f83fb1526341c45684f89a0f0c7c42b85009527098430143158dc60bac189831515260172682cadf14b1340e004845118450976520825d09f134064fa894f13da2da44994cff92c2191c4b24a3b927e28ec4914cf7862e0a4a5f8c2e312cd214e50089f3132626e44f58a5907622b7c564401b8036214a38dcbf1102513fe4bd8a5912f1094e129842305d61b8c3648ca884bb2c741c3806e84a713fc0ae82530dc6108c1aa8371162e0f7c5dd84f90dee16041ab835300ea3402129c4ff02ba079c67b8d031a0e342c1ad825d04a633fc38d87191a0a17ac1658581183e123402080a3015607a4036819d0736017238dc15d1a160d6c03a856d0d5e1c6a685c6b11951341e6838d029a130024651cca30fcd341e38b8ca89a0733dc27f815d03ce0d5c1a98d030d621aec2f18d0587be0e6424680a300d9340e0ae8cf706ae33fc03a83531a021c546544d018d7a15b267fc075163a13e267ec9f50ca227b267bc6f719ed33ee4af86a112cd33e6168828e99ef13fc211815506aa13e4212838719c20e82674c0090029338e25e89ae989b06ac51b44ff989a13fa66dc70d1965215e006800910ae0e9227fc59d09fe0c7c27c86f706a61ac4659412b82561b8a659ccb309431aa435189e086ab024c67141e783ce05740058ce50d920d5466d842286ab079c0ae835500150f2625083c882bb0574674435599ca0d522b1c27112ed0d560388563001e0d541ef848d19c6108a1aac1e7163a004c1aa83a099df184467789e299eb1a945014cf384ba33c6106818e8ac731342b14cef93ea183c4fd4ced9252276c4ee894514b22b7c5b44ceb934624f44b7899f134a268449086410da133a60aa84fc99cf1bb43758cc50c8e331a672c26104b218122b1c013074a0c7c1aac3fb00b20d5227dc70b0b390fee0ae815509f50d5600781130a01079e0f3835507f6158c1ef839d00e601d41ad8357091a289651280ab03360172671c129022528365068993137212c44ea4cdf94be29622b1c07303ce004c00783a100b2044c5f143fb86aa079c039800f0ac613e45f183fb022604a466f8ce187be123266fc013074133760c786b7038d32d65e686e297e70c743714a25862e173e160828c86ab079c03a80730026003c1d2831f00b2044c1aa83570b9e1c76386859c8b9f) (ReplayFast.packedGroup 6 0x137460f4c158c5230525e8c19f0316309a0a5c14b19852e7e34886e295970964179485384060bc234bc00d17a11756165819d03d1052e2d2814b0bbe32a434b8acb13d6264c4f986511966147c2ea8537166e211456e8a9713723604251848a8bab32a465987110a3e1a5c56589f313d6052c2ef85a509fa03c434886e305f2364c4b38853173e210c3b886bd0ba92e7e4b38b9f14b12b2e34b8ca90296177c2d28d690a6e1a844ed898b13ba2cdc4228add14e62b2c50285510a3e1c444e68977098a1b1c15d8d9b992a242a6b4c697195235a43508cd71b36257c38884fd12ee34740788b010d22210c371877105f20b8a6cdc6910f45366638789d48d2f32a431380951ad21a5c6c3cd8519692e7e1978b9e86130c246c34d9780b60c340ce88990bce315a23ac62b08e9365618682e4982b100c60a4d8b826e0172613c5e9080618222f4cc2700b911d618682810416067411e414b8d2211d449889eb0bd202546548d8b13e619446ca896702961ba442587371966147c38886e3091625fc6b982f909ba275448982b7176d052e0a5851f1ae62ec42244d95995232cc6c9c51f0f4515e63e985789b1732a404a85e91b16364c65946578cae0edc2cb4d8386960d2428d4579943611b40b3857888eb360c23a8627195111d62f48d83196611d46548d938a3e32d26c8c52118f133862908b4d015633826c7c3251b0d11d6314840308ea0e7428e8436973300245cc4d8d887a165a6c5c627080611d429184369b1311d421b4ca59b0e2d3c6524d8785e60bc40848d86835306a432c85989b0f082c02e402f805e00b42cd4d85880610da6b9c4d51ae5233611588cc9b0717a46558cb30d421c44387851f19ae24a44bb89cd0d220ae404a86e30f46284c17c895f121634ac5804127829a049c0414d818d22025247cc2b9057623e26bfc9610ca2258a6bec0a309212dae414882f1012207c2fa89f193e227445b386829233252c48c8b6b127135ee40688469af3154426984a49427137450940c5818a00ca6bbc4a7095a284c42f4ba18e7e2e825a6c0ab169935d628a8b8889031bb437484810c8e079a6accd070dd50c1e183822f05e1315e6ac8a00972f26541d889ba88af102c1c5860308ae35025a6c521092114d627e84f902120ffc02e4517822229045a682f30a06148428b8139084e14d25a1c3071686315a28dc009172d145e28b851a9ae714542454d718916124405484e49adf08dc2904d6d85e60bd412c82169ad727ac56489f29ad3147c65948a1914222426b3c99d08d226126b2c921035624f26b1c61712ed358601b80330949357e66689fa96272a5c1d88b12812b1b2404a4d5d8d4a354c4ed4d4592aa247c4c6893b164a25b204accb305d60252095c4df183d02563648095070e00446a28ca90a021d1c0954d0d9a1a257a586cb0d0dd1319e371839b18cd356e3768d5515ae12026acc94d066625fa6abc977153e2512508ca11055e0acc48e4d5592f62a7c4a446998e8e1a6412d800c960f2c1c3744d539362262c4f28acb188227326a8cc41152d353e68386e89a9b13e427e8425021201726a3c949066625ea5a0cad70c822d02678ccf10382002a189c3130dc5315e103818e8903315c4a541e792f20ccc4a34095812a079c2408d47086212242908b39864a2ce41294d478d92351a676c94512ee0ccc6764d4b860a33626a4c9770c2e25ea6a3c0951a8b1e8c654448189023512072c29301ca0a326a2c0950f4616726a1c9b3124625c44da876f127d33c6678800a9a83180c12d86749a7f279469ec6a9135534ee427848c9a731a944e64d378c8e1b4204ac6c9012934d64b589ef13fa24d44c1882d12a134ce4278423163a3496039835495ef096c34c8af69a471a944ed4d198d4a257a671c95f0d52255a5b1cb63130e338c4cc4d1585260a3416a80ac87a7275450689b907a615a2689c9d51326280450689b908922a2452d8a8a964b06ac5924c8d974e19ac3744c63939e257468c89749773348c5e584bb130d2e2626c8c1e961b1bb468b865110ad226618b88d28eeb22643ba896294772c344224891971225aa429c96710a60cbc4bf485792c20cbc4bc484d8666254a224c44914011e06563895c8eef2ee4374477595ae259234cc4090eed09e6102827904790dd620483748cdf0cbc4ae853f12b119ae3c0897c8bcf0b0c1464583911613e22b1c4090aa613e22aac9b315b62432112c689044a1a0a250c959127e25c41948a3a87c324ec5458946803b1dd400e43a592fa0ca44a5437786ee24f2107c5631251052e25089a6812b32a468a80950e8e01cc58e8403196902566548d150296025410786e3152616045e3884f08062f321d1cd251915083e0a58ca91a2a0e9418f805900b6140434c8112812b052c6548d15012a083c2f183a31a621b8a048c09100650e8e68a831f112213e21bbc32912dd083e0a58ca91a2a19ac1078a930d721acc2b6414b9952345404a81e71a3e052c2aa85530aa22c74280884f07460e9442b837700b217945c786bf058632321d1c5811a510dde1d283a300b20f7c1f085d902262e3c00786bb0e26160c074821b85b621320a5cca91a2a347c29b809503ce169463185e30bca0f7c69483a5063e016402d850102262e3c007821b0de60ddc39086bf1986052c68386e90342211456e85990bcd)))) (q (q (ReplayFast.packedGroup 6 0x191c576884900ce21143ec8791089e23fc6d98938889f1e4422787d915ba1e44323853f11822cfc24b8881076e23ec1c488778d52251242bcdbb1a7d080635786b104010ece4e98965136e25f46db8990840336ec100859d0e161c346df8d3f1a0e21e44b08877115623944d089cf12f226cc4f48857198e279c4a38aed0952211442188490fb21dc403388c1092e2fb45eb80bf017a13f407882e305ce0bec0fd81fd0e8a2acc1d9800090f300942ce8dbf1b761c2c4b18da3040221e418fc4e309f22d6418f4db3871202e4460897492c71abc358859d0e1636ec3868dbf1a7e341c4b18aed108a1e446d286a912ee251448583891361258e614895d12b2259447e893712c614fc59d88f29b5f15544a34da5933225bc4818389127935ae214863884031674385870d1b7e36ec01285250dc235ac35886af19c60b5469f8da31a0e2bb44228add040236bc16a8d3f1b46341c576884515ba0804146819d19d71aa46d248798ab6169c6d942019342267c1008ceb151a067402188789ad716746df8dbb0d5e35aa6dec6a9121535ae282870b0e1a1b0469f86b11b7a341c6148dc31b8a35ac6e3c6a9136135ae576884900ce211456e87d90f2235ac4ba844f889e250a6b5c53f118215a459f8577092e220423088fb02de2b6c49c48fb921a23ec48585a71ad616626e2cc29133a26644b78903134614fc39c88f29b87274c4be8911198a1ce458045e58d522792100c9a1135608044cf8b7f0bc936964bb8da51251370667589aa9b7f1c242ce4dbd92ae25744ac895312d623f459089369b771bec2ce47678ece03fa59ecb3d133136e64a18b25124d1a6632385b10d3130962718c249b6f0cbc54e403d963209bc01e45d784b6175c3044ab996be2a22227c38912110f3653b8389855a2ae218fc31f07c60e2422783cc9b6b1a944cf4db38b62262a69ccd3913ad364e6c9899e9883024c09480ac8edf27344ec892712ea27443b789428b7316e449445e5930a26644ce8c410bc936c64d08daf8d52276a2adcdaf0e1a1c2c5b1855b1316279465c8aff1361156e69e86471b5625642ad89549b57191c6d58aec9b5f1c246d14dad8a7e0e4a6d5c84515ba1aa42f240878c1e021a6d4c9771b4f1aa44b74da593ca32e44a281ab05562b8a6d1c9a51b431aa44ef4ce993f6191c5014ca393be191c4f2468f80e61a3a64fc4350c75009636480249057327c4f2480f9a0e18fc4fb47818a2a135c2454765801633a2068c0d1012d1a6656e8a97133119ce0048698829f02a416a84df029d166e4ed86a513d9156e54b8803108e1e0212cccd713c908064d1865113550716015859a804b0964100867300490436618810d09f9009601281c5047f1c0465441c5804a096411f89670b4a27e40e2897f19521bfc6d089d513c227cc30789eb0c7e23b4459887d194613f427c80f107de2254405880f10121e4456e876510361a0c34284610d6a1adc4dc894d0ab60ed4171835f105536864bf83291b2f1adc4a641c599520714659423f9952009437f823e952727a44be894b164a24ba517c9490de326d451e890e8ce719cc6518a93196508fe12c85e3195200942d28cb30d42147c6b4895f12161c0435a86b711062afc4bb89b1128a1b1c05c8329145d0806654802519661bc40e2413f86ce0da411f813f040135e60ce85e6838b147c27e8a93186213e4081840314520712339c07300e219ca42ac40910a935ae1da802a85df0b2c1774c9d8806327268fc27f06f52a4e5498c76900b166c402875315152d365a689ea98ef13f41aa8490969b2c944a64699801600343da44e192ee27344d8894509c2242a2f2c9a113322a5c4c244e182de036a1edc34f14c601b21cfc40b0d31096668780248387015c5a641b5814a33e2063c0c70065052e401881f0c9616641208684804b330c654814b0bca072c2f185a51966147c27089df13b627843238d691216070c4418c770e4227741ae831b0dc6183424d8259108a210c4238add14e6202440f8a370d8e17dc34282b5047e061c10f8195004a06d212cc9dd0a3e2cdc52c85371a3e32e20e1c4e11966052c2f18ca90a3e27846b4890b13b6277c2f284d5178e35cc12c87130386028c04a84330732108c4bb839f0c720f6c15d82071362306425d83270b5d13866548cb30a3e052c2f281cb0bc6169427386a113d627e432384e113aa31dc4f9860f0e420d7418d86e3093635e44228843108e2b74404881f1ad6305c526861f0d0a1a0c21d8381047e087c0ca87a18f420fda6bcc9f30a3e2cdc52c85370892347e19384f91762292460c8d1e99c3213c2484c778a3e1c8418d86e3145218bc67044e18d4232cc0a585e31952147c6b4891313d6179426a8bc71ae602ac04a84331af218e44f9842303861c4c0ce8d9707b625fc63b8a5913722534261c8450f2215aa12ccd790e26015c270825912ee33844858d1d0576130c4cf47a18f421e323d9c7b314b1367e1058c2c831b095c0c681c8994b07d45264c458a7e311a5aac4530ce917a60848b550bd1096628c8059196a015c65285e918f2096410985530aae31126c2c6df086d35e628c8a29012a35e437144e189c20b44052817716ad35e628c8bcd0dbe11cc6c243db9aea35cc1ed8d790d7a03326cecc0b1ad2326466c44c3898616ba6c9c6a51351360635289ba9ad3) (q (ReplayFast.packedGroup 6 0x13f408482ed069a30622dac38d1ae10a06140819d03e50bae35582eb199516a62d485b51315332e35a86ab0de6332a176c2ed14921b8a671c16714a50a56054829499ab171c4c54cd18b7a2782665c4f9177635c264fc943164625d2339c0a30619146e33986a10a3532763558c938dfe32a2641c9f313c2185c4ff491f8b82170c48f4c218d4225da186c253061a08ac17a4bd382de242a097c12f184104ce5e98b50825f05fc0978132879b1a944c5409f813e123a1d9c3b313010bfe1e682fe8c172eec3054c5f85a636525d0c97d174225ea626c9cd121625144af815113612e864bc8975174225c206ec09901b9311e105862b0c0931165c289e4984f25dc61389cc988319043f34c3f840e0bd261ac6410c1e1f9e2fa8d7b0dd51a9e35387e697172e2c4ec4a7d866629f2613c9b113ca251429f8c26985b1ab40124c2794ca3112562c5e105b22b1251ccc15122913de51c86a509ed2a9e2d98ad8947327b450189fb130224cc4a789f5154e2b7c5bf45b9947216e44c54a759362262c4ed894514ea24a22dcc5b913b514d645a8d470666358a106ca41041a080c29a806c98371a944b44c158d4a242a012c4fb00492a9e6838aa697bf27b45018933129e33a46908cca8e8721cc45388e10e852f460de81f096bb25746dc897495972b2c17a47398e721bb20f3cb5d03ce1bb25aecb371aa92d4e2bd868106d92d461f583e9085611ea549ca9312c9246e4bb8945164a24a2368c9531236257c3688936909b0a7c5ad884c9593238c1184a478c1a1b7c5ef4a199a0a2b22493c60f166922964a289490c1e252a444c35905e118ee2bd8a85166d0fee1fd81e707f62cdc6a345e992f2247466a897a804b1abc012450396ba2332012c71d0049096e4f28ca3158d02866e38998804b36fc6dd871f04b61b04012831119a61ac4050850284b7096c38f4525939a274c4e88087124d096e36080250622028412d8111185a35b428bc22b1879096e050825b0d62140e6e086a909ef276c4ef89e5125216cc67643fb9a0e1bba12dc6c1004a0c44668819d0a4a2a8c6b687a3086610a408784f904b622221bac21306ea2d44330800b021e0bd460a8324814336fc05043758cc608445a842e9930605bc48b40a19b7602820aec2d30bc208c2096c3110bd2367c5a7806d00d630d2050c6c1004a028438f8213001e0c4460c8cd305ea04245148d1514322f42050c6c1004a1ac460d82e906ea0a3414982d518820bd4179820b04220d64096807300d6057433a80a1193a01721bac325061a100c09683fb022213dc28183751a810ba6360802505d2067c4668239046e286417842e98d820094169819d025a0fec08884f7184e0ba41ba856d1a822d4c201832489ef18ec64f8a4685d3044463c85170a060ba42018d8b051d04b6205812d0c76327c2198c310e8e096e452856c825b102c57b845704b613dc0964c1b8622306c61ec6cd0519306e60d819f047228645a74c1b833a17a629287a30c5a17a25d0c7ff12d92a8e192805d021235b253ac3b1187d15ce282836706da0be42b98aa30dc526a63e28ba10ea119b62348a530d110ed61da859685070a0c06f416b82d615da1edc26b0d090bde1ed811105ed0f6e336821107b6102c30548c98dda1ba4193863d14c5227e004800d11911e3e1558a6e8ab71c2c2aacd1912d1113e6c089b087671a944bb427783e607bc12881c8804b0094659415182de0ab41c4878f01b5009638e8db119c61ac401282771b7633aa012c02504ee15546dd889f1b4205442ad85b10766265a0a8c151089e179244fc5551b761c7a3f9c90b128a1a6656d8a810711155601287030e121ac429b85550d3205443538a031302253c499889f15c22c9234cc8a10d4e26ec4eb8a03153a26522aacc290d4e26ec5018981129e2bcc48a4277804a09dc6c98709133e1ac44b789ab065e269429b87f3174e211434c89850aaa05446b242779b6a26a20adc1070275054627180430bc229d42b6815b02a209da3e6c009001a002c3e649a98df626a25fec63f13452fb637f8a0097731c444fc4b9d8dca339a495c00f1255163e263858e9673147c59c41d58b9a07525c8c5ab152d2dfe2d98c4c96b30b44649480f8cf2203a187c30f183500f600c803c8bd317a402e4ae78dca356a0a2c07d02892a762588a9c925724ac08c44bd897a2b9a59fc3b71721052e2d3814a967334a44604315801a0c520eac4cb03a906a62d681a89577016c59c4a35891234ca1c8c5bd0721258e2838b9c91f70b7455d43db8cda0f6a2eac27f0ba9203e2c9880e91cb12c462f48a185ba2282460c51f091522061608aaa90f31b045dc43c988aa0f2242bc0751879106e20d8bfc804f122401346f98df2320a040c23b010106be3958727143606bc392478b8a82059c2bb41af8c9606bc2cc431f83661662100c53f166d00962ce870b0d5e36c46df859d1b76215c01286b10e1a080418f83b30b62156a1d9c98b16fe36aa18fc95712ba25644aa8dad12bd08065b183b313d100961008dbf1b761674012887905aa0c7c29286e10dba0a3c146809d0456066c51a860500da1e2a43cc59d10ae36ec3868dbf0d8230a46d186b10aaa25844ae895912a623f449b86470a7e2cec6234555985222842278ce7198e251c42287d90aa9113e3238c2915da21143c88da51b8e) (ReplayFast.packedGroup 6 0x147c27c84fd03fe129c4608b17084a28d46a68bf304720c1c1b98c128247048c35089dc8247050c079851f09fa13e40ff87130d42048c504834d0d7232e456b88450fb229b2091c51f09f21a8438984fd02460d1c65c8a55099e2ec435c8b17084a0e6451a89db0252024c5f9805d1ac216bc11c832716850d1e32087130a3e13e41f78bbb11821a8465c898b09a2242c18d82b516161b8c3068b6a8247190424184e715ae2114423884914e6207c03386a10d8e2f1443989cd14aa048c4c541ff806a1c8425b8bbb118213642668abf03fe264448889fd12fa252c4ef89b70b822c2c4138a2d0ad507fe5dd88c109b22afc25383ef006a0d343638829101207fc4a88949114a19042fa41ff9776230425384d9157e1b1c4138a2d099a0fbc01a81ff13ee351c1a344b78a3e00d426a8d73162e2c742128a35025201cc03a8c6905da22221a3cbbb1182136437841ff83fe209c52f88291012050c32086eb182e0ccc4bb41ff8d420d1c3634143806a322a0a0c14302820a7a091c4c508d20154341857b0246184c30a851281e703cc0ff89ff0e2627cc01a8a010a6e25341ae84e713aa16ec25b8cb28b7727e432089e115ae210c4048a4d182e211c40f884515ba183c50489eb1682187c341814b104a2dfc10f819508c20e043d044b793c227cc01a8a0113f214dc56b851f108a1f644a685bb096e0d322ddc9d50c822b5c423881f108a1f64307894d0d0611a44c984b79ad2244c35c89b9144e2b6a0ffcca90b7612dc65985570a3e282429b803503fe1a844ee894515ae21143ec8a7316723254441890b056a1b1a59cc9db128a29b46a945bb8e2603ca25bccb30aae147c29b8035096e0d342dd89e513ba251456b88450fb21ae4536c4bf13622b6c51d4a55928a0ad451dcd69121512de696853701e607fc25b851f14760ad43508d9a947712dc28f80350d423254622888307ed12de25b87a78d42251225bc51f006a12dc15a86a1188a2734485831b1a9635a4371895f131618343d34a27894e1e0e60f885e896f00d43508c45097e0fde51d86e883ff00d466140f3896e14dc01a84e71412289c43e88b311da27cc500894d13f2315c4bf89e113d618fc30783fb1432312c5a08c411086211c0d9826f087e0e043b88809103e2934341841907ee1f3c3c1872f00a207fc07982fd1665289e25b8ca9196600d451385510a32282429b8cc30b020fec3508c1f108a25dc4d8890b14e6316a1ebc03907ad12de65984b7195200d459c85810e4112de25b8cb68aaf1a844ef44b7944e32a42ab85530aa2145429b80350afe16045be8423178e308c6618d2d14aa0d3457388450f2229cc6578a6d13c225dc4c582af096e1b1a536c6a112fe15ac6ba891294ab0e641ce8c690ce21b8c117823905e233c452a4a27806a1c82507c2ad12251d9600687649417247415e88fe931b1c6c68a492f96ba273a44cc597134121ee0c481c88ed302ec047475f9a1a2512379c16f120105462e189f902a2277a2e1c887179224c22d4c34d13f2277c2e08990869b0d3466889928a8325744a1832912e90d362dd8cd4868f0abc4bb43138a822fea17bc2af141d0bae5d2866c84c30bec395425d8b5226342e089da82f729b44bb403582f600d46dd417b806a32ca0adc469075a2b04671857a8227327c4ae410d9ace269201ac6ab1a1e32740bd82eb0d56044c1ce86f3006a32a4007851f021a056a01ac6ab05d6044c1ce839902f632a417586ab0a3e1c0465a8bcd1ad228a401a80ab0d6e0a4c147819905b5056e05182eb0a3e1c0465a8bcd0ed206040ad8a2883c7246c4ed41518b8624ba040c08118b1044e13086f302f60bac3558a27186213e427e84031ad2070c6be848b1762124402e84a70132044c0f18c7700d61acc0cd82090d6e337444c81970d4205420f1c17b0d56043c1898d08822701c417b811282a327544b3897f129a26e40a8891282f7327417586ab02f6078c1a3839d13c2097465343478d6e1aac0f1817b12ce253465486ab05d6284c48989d50a3e1c045d88c0312fe26e46bb809902a1078e35582eb03c605ec1ce8ca904bb28d428f8d5483c71aac0f18ca8841b27d44fd889513d9078e1758a130d56147c3808bb1180635dc04c86b30d6e2afc6074197989a25da0bdc6f30d5605ec0cb8ca905d60e7419286ab13aa147c38087a31ad235344bf822f04722f0c489834d1a7e0bc415486b5129a026419389b910be036c57a875e832f1aac0bd86f319521aac1758a131226275428f870106221e8c5d88c03069a13e44bf8d6b045e26e46bb8099129a0ab406d82f10ebe0c9c57a417b8de60bac0f18399073a282c31a817b0a42122418682530222066c43d417b85d60e74192825d1a9a0834103819b05e208f46098347032e05ea505c2eb03c60e7419286f30d56147c38087a31ad2353411c834d1a7e282c35a86b30132217c607ca091a41214e1a7885283c734a4655419783c6065a106c20d181d34a635586f30d6628241758a130a3e1c045d88c03069a2afc6bb8d2881b705bc15680da9aab32d4528cd3f0c7105960b28a448837007c528841a9a7f32d45e68c589a670f041c54d298132348636388310ec61a8427042eb8d56324c1754d05988e3642675c95512be2e444ac4ce7935e2e444e643138a3e18bc1894ccb833a07b21a6c51f09f2))) (q (q (ReplayFast.packedGroup 6 0x85c12b81f0849f05e405687a30622306417a8155049e0a3c1a68bf908660c5636588c0849f0bd436b824589161234219867082f302b43d1831100b61b341a640ad813a0c440bd83e5015a145c59440ad931a062c1158179015a01da0bdc51f185905e602b813700ed027618882d5051e02945ec8c2d013a0524146818b04561c3437d86b102f201c410b8a290012017403987090802180c356867482f30454565835905e50026037806d00d600220a4c31102f103b6386831112ee03b416a8bd91b4d03b638680ed029225ca0bccc71183103b6188870d0e161c246d4851f0f46183407682d30d5e0d3431684330d5a122c26d8ba081db1c3438589750df6260c3848da90a3e1e8c306817b0d5e25c429f80ed097a136c51486ad174103b628f87a30e1a1bec4c18311162e230405584330d5a28a41a685e901d90526386870b12ea1bec4c188ff0a7605e40a486af12e105e638686fb13061c2437486ad0cd5052642287d9037e1ac449c40ed858e24e2075c16f098e15f201bcb47133d00c630686e2805718fc55340158a8e052424b838107f10036004851a801728a437140098016002400680150d2e227c602402190e2151c5b040178a8e2bfa00ac0150016002400686fb194100560058009001a03b400a87dd0d5a1edc32386af0ade1f74004800b001a03b40bc87cd0d5a1edc410853f01d600dc01080170dd216944228b510fb2138c35887cb15b6091200bc6af10421f7429f86e9108a2b743578821076a14fc0058009001a03ac01880170dd22cfc42287d90932166401584ae82f31abc410800b0012003407680150d5a1edc2d881790fba191c6a841798016002400680ed002a1ab43db84690d5e15bc41080eb006a093c29c88e50fb21fc42ba886d17c904be2ed86ad08c903b6357882101da1f2c38187dd0e2e1fdc3588245098621ea076c0ed0e2e1ac4006800b0012008426f86af0e2a05e416c812e82f30024005800d01da1abc3588021029d057629c870681db002c006800910261c2435340eb8a3603b43e582d501d603b607687650012002c00684a70a361abc4108037004212e425a87cd08ee1a5a076c51b0d5e20840ae87cd02f212e4075c7cb01da129c006800b001200845b880a901d505e6366851a82bb19e428d84a70016003400480370042057436a8b510e160c520aec51b02ba1fdc386831482bb003400580090a361ed435687b70cf20d740bc815d173112be35887ea82bb1ac4355815d048905e6006800b001200842f08ac882bb34dc3ee40ed8a36129c005800d001200dc0108b7111c6204c4dd8821095212ac25786970f9a1f2c23b801513fe03b40b081790d62057435687f7048a00943828b9904e2093c3ee82ab0a8e0ccc54f8b5f06d927fe0058009001a146c40989bb104212bc16a87ca88ef176c23b49bb8d5e146a0bbc0a702ee03a243dc7150d2d1a6e2a38647160d119626f804305b204bc0398071183a1a6c232887b03e5144e28989ba932329fc055837e918b1ea452f86ed198522d664c848e914b1a944e4471b88620a4c38d84890a6122861658d949137236401a88f4912314fc29c8951006a2502444c16d023e0dba3d0c2f7098a1b1a3bccb6510911da632388c48e47191c2d88d508de310c429945bb89ae2f1a130c2fd04c1144e28989148ae31a9424c890b017225122b6c975128624241c4895c8a2726044a78a031992144a2b3c9590987130c550455995422b841c4451389862a7a285c6a5138110b656d87d9108a21a21f5c2f505e2055460443c5864e0bc41e1c891114234ba1cbc8b5129d0de644d8a0285df24144d78aeb12e10b5e450829c826304c40a6817e854b25944af882512c109fe5768d2f0dd509f6172805c84ef1cc468b8c4a837f02e425a8862813f137c04f41758d3225420b5c50d02d5022e234843d0ae21f642868509149a22540c3821f070213ac3958745148a1ef400083b901161da20b9c9d3139e2bec4ec4159933e270428389cc81c7156463d40d397b602a43708bcd01970e7424940c3988a20aa019c50b0066010c16b80eb0152030c2ce40c98ace00d42b640c380860b5c01980eb0152336a048c9f913d628dc4f940338a1600cc054848f1ad210c417740338066178465940338186142c021803300e6032c0b987c30122004c56840918a160b5c019817316ae02943e180cb018603240218073183a09dc0ce828b00ba10b4217872280670de4061850b05ae010c054809d014a038c019809102b20fa41de83bf16e2034c13e8bd08067004c0cc81b7001600cc1e18ace82b302441cb831700ba09fc15240c38a160b5c02185d9037e030c5b883c502ea027435d86b901a5030e2ec82d700862ecc28580c302b205cc0358b57078202941f583e908560c5c68f805c837f06fc13e81f08a17138c26e8cb2854b142c0f8837b054a0722285c07500e209f40f88a2b06f505d616b804316ae0fac1f4817508560c5c648805c806700cc0698199037207ba1bcc50b05ae0de4147450b984a1f0c659426984d20cac5df44bd815601645e686d7051d03be05582d509be317407744b7855606ac3bc8ae8883715bc4de89ad09790d361478c13015608e402e43478ade12544e589ad0a161c1a106c5070e0d07fe34686e28247048c654414388360832091c55701e6050c09187a68287) (ReplayFast.packedGroup 6 0x1cb227dc0ad0d52167403b871d1a3a09dc35780a109ce21a4424806709f627340ac8bf48ab31de45d3453181720ac456d8a8116b502960528b9a87cf1d5427843778de625b213bc0ad04ee36821acc8450ec2038213bc0ad0d521a8c6df89e083af25dc68e8738836b18540fc85f6821b0c9c3be40fb814a0b1414740ad940a001e4d386ad000e269a045c4590191001e2ce8709000d00de075816f09d215ea003c9a1133e26942d38007006e02b42ce807712ae00944cd89a310ce234444e86fb0e1a1c2c36a89ab12de32344ce827716820cbc1ac8845108609ac50c8785101229340458ab0800f167437d87091356269400386470d5a2682003c10d0e162674386896f0e12269437d89ab10ce234444e80fb0c1a28a408e899f00ee255c5808845108e212c56e881f0d5a2cd401289a11242266c54685a70e0a1b540d086850c3e1abc1328a5313322b140b38007016e240a07dc0fb0e122694356899f0b4e268207dc70b133a1c344b78709134a1bec4d581d710ce234444e81b508c2119c03b8cb512ae141458088451086211c56e8785103e267c3568025134222644cd86d5174613c41bb80fb01f20e045298621035d0dde36a84ee836b1c344b78709134a1bec4d5870b03ae267403b8bcd196a255c2828b01108e212440f80670d1209c449086af133215a461486ad036a0094298410d83ae1ab4086435995f22c02086c7090e1604344c289a50df626ac01289a11336191c2d886d50dd2211c40f86830c1a0d6465a41d78d5a00944d0899b0b3a075c4c286ab0d5e26ac4cc87090e1626945b1801683af167435689a1004a267c03b870d0e16255c4b7899d03ae1aac35786b1135602844d6893d06ee223c2ac884512061e442718b2512421c2402189a5161e0e9c1f38ace83af1c2c4ce807712ae1c341e789a1082e16942f085db134a1ac44b7892104e2219c468893d1aca0ddc59282ab105a1e4c3c882fb05fa1ccc3d6872b03ae31d439e4765952e2b7c3d74347896a0d1a383c6610cc60032382c5a70c92363434140ed80e603b22dfc431091d029e05381390919141e13885bf03a50d5e039807506ad106e012841b0a0e272a2f2c6af0e161c242f289ab0d5a1ac426d89ef00121b5e3708a7917990d660128505113a2344433899b134a26144cf89a11b2601dc385870d0df61b544ab899d021a25bc4d58647075e3234423833f103e059c0b683588dab1c2c37d899d0a7626aa1e6c3cd13290d6630f866c82ab0bd4178815506b11b3e32387ae8d4f2114042434f86a20d3c00640eb88d203aa34bc30b05e119ce4f7898312a224d4592896a87830f041f1c39907c519ae1d08a1700d5199e43c89b9122612e44c9452b815614ac24646658472067a303c9e5139a14ec4e045e98376063a2ccc34505e115f61a2800c8a4b01c4281451b940226e401089c6878f336c13ec2cb00de10cc21484351afa09f418d828d033201ac699838b078e1c4c3868d70862f19044fc406d8d422702035c06b00d909f63568ca880df0b2c50e831704f901b6037806d0019145e5008913138e25344b389b90a8e2cec44644bd80b22f340da44af8cce1994006447b92c225e44a38389121911de2df8932887b122c246839d085b02ac02e43e5815213645e043bd90d2296c43842c78a8e2994434424f8a4235a210bc2c31b2a2ca43d1420d830e29320c5c983006a25ca0bdc52119c105e6374824d0dd903f6259857681a3151c66040ad97fa269204ec9b112ee1fcc4af40098012164c04e80ab01a2016c5ed847b015a0b9402286c9183902b62c9809d0156034402d847b181a1b3c60e40098b26027405580d1014602b4004819b18790346594805d04ae1b8a056cbdb07320ef42458b29015a0b9402286c907d102b61cc8c0d0daa0fa204ecbdb00ee0a3c1498b17091a123c6068b290a5e0e640cd86d5001204cc039811701a101de188870b0e1a1bec38480ad001e004407e85930316027405186af051e01dc1638c0d0daa1b5c02d848f0ce60e84085813301db01d41ac409d81da03f42c9812d0e121bec385809d0d6205e207ec6af01fa1ab44d940fd8e161bec09689ad015a1c24386809d062203b40c5832701fa276448b89e51a7a12d4051828f058e1b5c4a8848d0a0a1c1a096c0ad0022003c37d870d185a05ec5208c231afa04b45be418b815a003c188877d01262aec03b40fd935a022416e818b0d6230a407e89bf121210b44a140fd81fa241c4cd8b211281062e008800f01462bc4147807705a60b1c36b805b047208ac186848d07d603c4085850506b201d420686070a4a083410b89110316252a10bc8f31086212c3c28737042e13c44924217810e31d4485420d921e25240c5c4b50e0d03f64348845108621243ec878500ce125c24c80fd167a268435d893c81fb2f5c28389630f1613c42778577087a03f41c0816f0ed624443df8bf5072902b638486fb0e16027405680ed0d6230b435681798d5e02840bc89ad1852093c0c589511356272c10689168317062c10b424f9212250c59d8172842f266c4d2893d167a191c010418b90ee2c846de4179921a27bc4d989a1128e2c844e740ad82f202b43d1824f03161e8c38482170c72095e219848a842f1f8c51441f1815628a20c5c7090e1a012404e83110dae1b4c26d828d069a01040c588cd0c5a)) (q (ReplayFast.packedGroup 6 0x33d21a5c6050c12114c206425f84be19d21a4c2f106960d240064739999e1c2c39c473d88662f3239ccccf13b227f42ae812d0d5a27bc2f286af132e26f44d685b1076212c458a40d389be034a396c0b701661ca2368c6d1104505d648b84b502e91b4615b803b0b9605bc26384690ec61cd403380e10fd203ac04c8ab48c531c34667455d8d5a1ce439686d10aba1bec314455d8aba1ce639689fd0df6357a2a7c0af01e2025a0d7c1af14b6153a396c6ad1a0d1c7e64487b08e07276c4ee863f13bd187e352892881df0b5426f80ef0c3d1b4640789ee8abb348c31f855c8c5327b44fd863f13e9185e67489ec8c23250c4ec8b8b1441043e0878acb09fa1404228800c821f043c52145678c82305a0dbcaad036d062e29c853f0315156e40086ce89730ec425c88bc8a6b0ec44b643759b1e0dd420186290a3a14041cf811086f32b6441f87ae825f1b6434f8c8306f204bc2ad43798db21a7c64186af0db21a7c64186110e061c5430b85351a920de436884c30acd1876168861e87c70efc1f145e1858a2f62097c6a5025d157635289dc8a6b1b6430887170d3e320a1cbc5610aba003212ccae1155107de31e8020825f028430887150d5e1b4430886ad0d56096436c83790d62276c30b8ac7108a1e440fb8717025e14d454e861c83ef1b641cb89db0c2217840fb81ab0e2e29bc4bb4617939a185c4e846d1936a185c4d8461d931e185c4c545e18bc233bc38b8cab1905178630e89330bc2260230ec1f70d4a25dc2f0c2b90556320c2b3c6b1072d156e4878617121510860cd8292854b15d42bb842111ed08c62a583370dd904ce356895f0e3e257c0998709183504ce4b5896112ca346432389690266256c358870b12ba1c344a98961126e1b4439186af0ace23f2099cd1912d21c344b58d1912d21c2c4ae89610c3a21143ec89650c8e1ac435789370da2256409981bf11f904ce2aa86fb12c225ac391895b0ab62574384861d108a2b744b2864712be0a9454683a703421abc2ad82d912c233ac02184e30bc20fa4099807504611c8e18a80248c3b14ec30e447f996a361c201847e8e3f1bec60d471d89060282382c6850d0e171c23541af866e2cc2017c02f035d1bce25887c088cb1c5c23246d58dca12021f0c49507c1143e25a850e825f1c540974457806a115a334c03515ed0d1e261834685af0a5c16b4119898a2a4206dc4b501b5028e334860280d7028c0354105820a01aa085c10b00d50446088806a8127024c0354089811201aa008c0110231045600881148237004408d40cf8022033a007c00f023119ae00781148c6b0adc5f740178972005a30ec6e9191a33fa04fc09f1221057625a815c87c336bc1f08499151602e448044d38c3a23fc48e82b11271052629d89c2820f041c03540e389a6038a09bc1371652147c051822b0291144624a856f0a721444662409f813e0282288c0351389027e26f80a9091e18d435886a9013e02a416a84df11be2f64288819d00d60e6c053805c813f137c0078011013e307c218866a8d53011c357814e86e302a41b846a39776219443f86028c6b333431a464d90861bb231ac9fb09c6034c6d146218a42122c2468423073a19c230fc0a917d1164e01a861e84b7164c01a8259025a096c67a461f825a333a2cec59d139d176e38a80948b3b2e344ec457382da15ea12dc0350d5a04b412d431585a6137c0548c1f19f235bc148425b99fa1a9412c41b799de06dc68383cd1aa22d244f4409585a602520dbc9f7062a27f204ac095006a04b405081b70e3e334c365828f00de028c28e8a6900d506de04a80a10b761e0428a8a350846024c1728cd315460e6c0354095825a18d4050825b0f0202542dd8515146a108c08780931aea0b4c1458d95064a35341ce839b0aa6010403581b70019096e2b9812d006a1ab469c82f919de0284357844f0d4a277c4f289dd04b2276c12d87231086262c41d880909b61b6c2fa850507de1c7c1828d3a8ae704b401a86ad19de280c4fa89e313f627b42d3857303220b4c3578a83199217843988b6d168115ce09686ad006a028424184e70d5e050e4fd89e313da169c4fa8a031a7233bc541844f079e23cc42288430ff62b7440485910cae050a257c4af0b4515a64a18891127d09b64c189d9126a09b44cb449b80b2126c65a447f88fe13e2288c2d3142904b609680a0862b265c3ff89ee825b0c540968a350d962c5a287c57b00d22b6a27dc64714f9130629d8b3689570fcc63244a9876220120bac96b122e05d44c14361867228f204bc09700d50d6657e89c084ef0c4442d82f5012604a40a441f7925a185c49441d18a8e2e9a0b2c16f02ca2b340e8835883af0cac19682fb190105961978acd16be2efa0acc06701d502b62bb81650ae90286659859d0e1602b4354871d12ee07dc4c5859d00ee257c4e686ad13b600944e081590df627943038acd108a21243c887d900ce075c48584e30d62246c2f086af008602842548b4b168a258a0ebc6a90982075a0fbc0ad0b3a1aa40fb86fb13c907de2ce870b0b3a02b435484fb00ee1c7468e897704ee1abc05084ab0c9a257c47088a710e6273465c8469151215644228843108e2124425850f0a221f643b8881f00ce1cdc1d5857b02ce294c07f82fb06c21d0c327857281ff0b8c1708b9301fe1dac3b6800103ee) (ReplayFast.packedGroup 6 0x93c38b8512812b04b435786ad004a120c27386ab00d21ac42278d39012a14fc6a7884515ba06dc4f181430b1634020dbc12d00a634e435580690d5a1abc096844f0a7e353c42287d90d62093c51c84b50ae1053e4f889e70b62263a029c6af0d5a009435881b70536014c33083cb038618ac0e3862917c618245f085d7031a08b41148345008e053c1498027106e01aa1a2c5dd0d9a07aa140cadf1721071e14d80530c022eec20581b70386198c35680250d96123c35680250d6201ac0cd818f038e0b4c14041c3836e0a6c02987070d5a0094290874708062eec0e1805c80a70a6c0db86af0d5a009402983450a420e1c31484f90c0605ec21888ac870f0a6c0db834519361ab40128bbb0d9621421a2c62b106a181423c82290d921a72029c6ad004a3414623805319360424280810f026a119214dc387068a0a6c69c43458d5e0e1c227429b870e078435580690d5e1ab429f834513da278c4ca8cfd13ea2e5c25885ab16261cc414d8a18868b1aac034853f0d5a06dc0f086b1068a16e438b81e7108a1f64391851509620f3422a451592da130c48044b995ba1f6425c8b911215115648685ab12150f3629f84c3117a14d44bc43458d561ab43578d5c836f0e1c35586af0d5a113c69c8345012a06da1a2c3870d5a1aac69c86af089e01a41e684b1004a07842d3851509be28e426180b907660c242aa833911d60ec42cd43098d5e1ab401286ab0612016c2018c4918f219a4314888b08aa10cc5278491143e024a184c6ab0d5e1ab41848343068a003442a84090b05169e35580690a7e1ab401281e10d62141428e85a7155204cc2408ad30611169e42288490fb2019c57289e90972027a28ac3870d5e1ab401286ab09161a8c5dd8582870f1ab40128709025a147c36588c1177619a4280862f0489078635886ad03c2253c28a869b004a04b4385851f0d96230469d83870b4e210468d469b8d6207844a7869b0e16250a34dc6b103c2253c38486af127e1aac03489410a8e1ab428a8777108a1f645d5856f11ca24ec05085a78d6207844a7870917561abc004c00909b61b5a004c4db0011145635881e100ee253a0f0c6b103c11196248848d09b62eea218c01310fd10b635586b102aa33cc17843758a2a009218ac4a70f0612b2085c91f16de24a2080cc4f085a314203fca0913f227ac4988a01129a191c0d58339189501f62e38ac280c70c442f0402d80c600b435688aa805b00b4031c063116500b6453807f00fa22ec453802d0d4a191c54688b710061c3403b8847112e2c04449407d914e1bec03e407f915e1c2403ec6a5116d018e35088a680c30d4417982f1020228a410586e31652028202fc2130416042c080840100b9013e038807306920552026c7cf07f100660258019176a00fa025c46506ea10c447683151186012c46c804d0e4622fa026c6f911aa10c4476804b0e16237438688cb1136130c378404b886223b438488e900be018402680630096013c1ba8ab300fe23d403e85a711c101fe21886fb11d901f637c88d500be018402680630096013c1ba8ab300fa01fc34d46f988621abc476464b820a01722f2c0a911be067463e45b38636173a18ac8e1062a1794478864b00be018402680630096013c1ba8ab30bca23c438488e90c8e16cc5e2881d15ba2ba4378c6b1118d1b461cc848a8ceb14ec5a0464b8df623d22f2c06300c2017c027804b009a1a943a145938cbe1812232c04d009e017c030806300961d0c35288f088630134027805f00c2018c02586a10e850dd6026804f00be0184031804b0e861ab418ac6a111d90656121819485ff031404b42d9859621aa0bac4d514f503be02e8c4f14f101a64f286750d5a279435789ef014205d439c89fd0d9603bc0e585a719ea1794386899700d211944608bbb09f2140469d888b0212293c3b6811080d326f41d889fd13b211a42588983117623d44e589ad00d2239458a816702de1f6c3258649135105d605080ef0d961c240ba80a785b202a45ec8c1f062a123c05386f082eb0bfc2c9817485ff0bfc0ba82ff06ea1c2407786cb05b2123424784310a66029c1474375815205d638b86af0d6205d217fc0ef0d96119424683751a76100c055805d0d5a0b4c35882ff05010dd623286cb091a03bc0558c5f06ea364437c8c9a80d327644e589ad11ca01a43b54659916621f43944465806a196405042ff806a1c2407787171306276450185dd12a21abc4de8465122e0bfc62f896a8503177418a8041050119664f2851f19e900be0b580b3005d115e2058d3308ad048e36c831b0b9e002c09146298e8e032427c434b80260d2a2e5c51f0dc5163e0d48659066a2cb223fc44f06b2151c452441b938a14ec4e943e9922225f44a58389136d0f761ee80e8868f0e9c1f440ef8d5a1abc66780ef014109b60548bd9091e0e74192424f85aa009412780a915322f62077c0ef09b61ac431489ef0eaa1c2403b800905f234d20bac917137a25444c189d9135a0d1c0ba8077140503be3148ccf130603bc48b875513b2265c35789350e1227f439c89e50b1e26b413686ad083509b64cb893513b227f44c189e50b1e14dc2e5851f04da13e43068bbb08fd09b64cb89d9126a260c368826c8edb28a4633441b9356106c4f740ef8142011c3aa862901dd1dae4ec8a9113f91d564f286758e16))))) (q (q (q (ReplayFast.packedGroup 6 0x242c05482630d8e0aa415c82af052224a44a2819905fd098e036882910621dc403382e309d60152101c16f057629c458541b78d4202842458491086e129c054845d121605bc15d871f06d1003e35080a10dc60c6c4bb832305f232d43d1895f0d8203c4007801100d6123424884a7073a05ec66186fd0b521adc4a2875f055e048e1718b870d8d01b635083ef014232ac091806d006a147c2e584f90a020be429b80f113ca1e8c18d817b92be25dc68e82e316ee2e9a0a1c32f16f5048e65586a1138202841f7851f0a0203c427c85370e8e00d4350887313ca1b7c09186330c621c4453f870f0c4e07fc34a82450ce225dc08489cd13ba129c4af8d1d174e211442187910fb229cc3b882e703ea17cc0fd81fd028625141a982af14de30440d08263072e00344d88c2708720c4c05e83810001050e253828f05520b0c36386bb0b6d048e05086a1006a27941f7851f09f214dc34f86c113be048c02d862d086603cc4ee8c4502f615fc56b872110860d044048a4682471a844ef80a1006a279443983ef0a3e140407884f90a6e1a7c3608143139a1c841ae8123047201741228671023a0424253888112be251419c888d108621243b8806705ce0b8c11083030f4a06dc233841d0ae9048e28f86c1024602ac5fb414381421b7c28f87470a0213e434f86c10aa616040068d3b048a050c101834901e504ae2ae812a84db066416c41e1921612ec4d841738b4a332c0854139800632a2095c31713e5029e4ea89b9089214e401a89c6813f2e8c1c34025937221f4489885f005a146a004c16d02ce1d9c08840038142000c26f800904da00943588c1f17b602a40538139091e1aa41ce853280071ac413686ab00061abc0048513013e1ac413686ab00061abc0048c150a25027e04f86ab03c209b400180690d4a034e4bb84c31399000e001809f8d5e002422740778c8e2a1c5b9400380060024012850b1391000e004826d03c21aac03486ad0e2e000c30b80a100ee2dd40df809f01a6191c26f890c80ef09b435580250d5e26b403486b10d5a1f5c3ec8785108a1ddc0b9830518dd000e13680090d560b3c01286af135a078403486ad0dd221143ec807713da275c47781bf132a24542718003014101de3558025001201a413686af135a1ba442287d903c201dc25380a101a606fc69c40d380120b3c60a8003983e352c05485bf000501de355802500d209b435789ad0dd221143ec807701422f6c05484df116a04aa026c051009901de0f086ab0d5e009413689ad15b63052000c00103e1002605086b10e121c3435586af004a09b44d680690d5a1b54422879100ee0eec0698009079b15b44d740d388f626ca004c8450fb2034c384879100ee04cc35886af07760fa44258737108e207c56e86ab04da00944d681e100d2002432383cd0b622b0c2168a970c1a241437182ad05f22eda0f9c28b050e07ca216c84900ce211428284b9084703ac48243cd8a2a261a1ddca5702550026384826d0d5e1ac400440d3804a078435786ad12e225cc4bc88e5037e25b406988fe84db09b405043b38476044216ac1c7022109b638a87190d561c2c35680690d621abc012847f090221143c881e10766113c136812b077509b638c86ab0e161ab403486b10d5e009423f8481108a1e441d9844f03c20eec29384d70d62179416a86a904da000a1ddc56b1471012e0258658805f012c017439f80962a3a016c02d00961cb2152c02d00960a921c3c04b005a12aa130c04b04c1075e01681d6815b00b405640ff805a012c07f4375809600b432e4015809600b400a41c58096071200ec04b0039056e025802d02b50bae016804b05d500f6025803c868b00b4025866c867b00b40258a52863300b40258578861300b40258a32860300b4025831885a700b4025865a8537012c1804145805a0512124c04b005a092212dc02d00960cf2113c04b005a089a03dc02d00f5093e0168a44800300b4000423b805a1c92116c02d0096286a0f8c02d00961d420e3c04b005a1d320e1c02d00961cba032c02d009601920dbc04b0e910146025805082e3012c3a2412d80961caa088c04b0e4d02560258170812700b40258ab080a7012c1dd402580a61c6438a80250d5a014c38586ab0d62176c27b402580a61c5435683750ac6009426b87810b761aac2958093073e19a4035840300ba066c12f8b80812710cc02e823b047230f2029c1e10d5a1abc3558069004a014c04a824f09b6024c08881431a720ecc096844e8287147c65a812f83e22c5a096c4c314710256356802500a6136c088806f0129044628e8a78812b1aac034870d0d5a1abc0298717089e34e429f824f1472024c3588111026602545ef89e308ee27ea04ac1e10d5601a404a88450f220d84158861e82231ab401287170e1a0c1455783091a062334290848905ea08e40cd84570221025635580690a7e1abc35886ad173a1ddc5638327155e18f446686368127025438b80530d5a093c3578025028604bc26d8621025a078435580690d62024c28281b705a6317c17282f90db620e452f81e704fe096c66341b789a606dc42287910d4a113c4bb8c2f121506de0f38cc71972062c3b78aa11a85024e356802509b6188402d848b091a108c1cc8a3501260c94103819b0859062e4ba818b12e1050e0298095025a1abc35686ab0d62) (q (ReplayFast.packedGroup 6 0xad44e6870113ca277c30686c1064e0ce44af877d060e0914267898b0b521b1c417881f00fa328c35c89da8003006435a8000807f1ae450440018d4225dc09189df011e251401f80a10032325448582bb001e1834439806d13ca0ccc54f8ae3108a210c424884b0f2229cc40480670e6e0a7c05a80b102b213342958a2913ba31141fa83f30bee091c0c3800082b3242c15d89cd110605bc5a986c682471a840478945007e028400c8c95121625dc15d800f10e601b434f86c114fe189c4c886fd023a27744e6888313ca0fc40b7812306660b74462836906da026e111829a811f1af400c403f80321af403684ed0d4225dc00c800f007e01b427386a1011e1bf43878606811f1a844a2806d09da13a422080a10032325448582bb001e21cc27389df013605645d884cf0d720e6424689db140e01ac04c80ab125628a402e89dd0e0630fc1fa817b0d8e220c37f89e50186152c27d884500a602c4047417b904e297c35a882a82b31a844ef80a1192a242c15d86c1131616a458588271062297c03380eb139a2f7437f80ab13ca28a41998b850dd5026e35089df0142325448582bb0d8210cc5e7848b131616a42668b0b139a0564418403f8d42028464a890b12ee0aec36082f914ba0c445e6895f0ebe2f3c171898b0b52323c3ce401980da139c35086c105fe1a844d8800f00da139c36080a100320c4401f87130e221c0466c89cd097e277c4f2890b0136251415a80b9037e00843a98ca31062276c0bbc6c701770f1c2e1409b86220c3c4408c870682173c5148bf90a4a306201fc0190d4226c4007860d00da1b044bb809b13be05dc66186ff139a12fc05d817b121600fc35b8944807f05bc15780b9037e143c3ef875308d21d643cb883101be09241508c5b0e76073c01f417b8622089a0bbc09b0d4225dc18882270d4226c4360890b03c22bcc4a281770dd2211453981b718b505de3728ca30d76276a04dc3110d4226c4050863114fe1bf4387834d0156279412982271216034c4a282c3119a0a8c60c40198d421b0404d8cc30e0225dc4af89b1001e1834439806d01421b7c37f86fd139a12fc4ef80bb04421eb43f287f1101620740bb8ba30386026405480ab083211a44858a29057605bc0eb89dd0fbe1d4c3ac883101c205ec62d81b50b920062110c6a112ee26c405087d914e608846b4890b013a0aec13142218d82262c2d48a8b0d8e276c15786bb128905de35089b113be02ec4bb895f10e601b436080a10f5a1f943f8881d1746070c20c8469131608840bb8827153628ec0ebc005057605bc19e81d684431a84234898b12ee21cc33f822112160aec0b781d786da075c1b742219ad202820e1c9df10e615d42bd850902c205bc0b3890b067a1a2c2d487c30b8505ee234867d1316316c51d41778d42257c03687e5174620743f8879d1362277c05d897710e61b040bb841902f61a1450485c30d7633e404e417b8d020cf4363832d01f20d7c17141778aea15ec343850902e3059c19e40bb8d4225dc0508443087e10ec24b87db0fb2207c3f8807d0d0e15ec4c5820f02c205bc3e1890a81371a844af89b1001e18344398313013627743138a290dbe277c07d8845108e1dec3ec881f02e205dc05d8443087e10ec24b86c30d0505de35089b101420e0424b849f05260a3c25386c50d8612fc0f080af03220b440bb87131252083c01c81d882e31a84007895f0626026c4ee80fb1092019c42187850dbe28a44d8806d014210743b980f10276058407e89cd0b0a14aa07dc95f0dda223468e8881128902ee08e806d07f21f3c3e4879b00a21f4412d88691086211c4248771103e019c05d82e704420b8a05dc0f101f213ac09d81c302c2193c13380fd0e09026e37286a112be26c4007887300da0fd41f983f10136297453f87110e1e04744bb8d1d0606273425f8acd05f6048c1de88451086044448587910ee203ec05d894501f20c2415782d7035a071a04dc06d07e20fcc1fa85ed0dca1a844af89b1001e183443980a10906277c6228ad7108a210c3b88785101206d42fb809303f607f4275831701aa05ec0888171017608ec3ad809b011d05ee2868125139a1c4c0bd4317936221cc48581e1005a0082189c6e50d4226c4306887300da028405480ab121607845148a7f13ba277c62283f507e62b5c0108843101217dc0fd81fd0059089e05080a91ad212441498cf910fe08e4009819e8177044411382e703f607f40e380bb04750c0e350895f12ee2e9c42187850ee23474439806d02f60b842758092824701b41f883f30d42257c43989771a3a0aec0b78acd108a210c424884b14e61dc403387370d8e15dc2bd836906da13ac17d82610d020b9c3c487d303f609d42e6846c801f1e8c03684e70d421b0405086e3196a0be418d8977001e13a427682ff192a2f3c485898b09960aec09189cd0c0e1bf44ef85a90abe03aa091c6a112be1b0437f870f13ca16a468e812285ff0d6446d86ff1985003e35086e306361e8c360800f0ebe347435b8cc2859f137424942638d8229cc36381b78d762822007c06d0d421b8c18d897705f21e8c4af887307de003c4f28ba702f6210c27587710f0a0b840fa80930c122772007c06d09ce003c35086e3063625dc17c8cb50f46257c37f86fd139a1a844ef86c107de02840db839b073a262c2d484c50406) (ReplayFast.packedGroup 6 0x2754594821d01fe170c4fc852f14fe147c4e3850507de278449885c5132604845e685ad13d625fc4dc858910fa122438d88cd0b2627cc1f8800f12ce3064186832701e20f9c544400f974e210c3c28809174613c4049800f0221048e09c80a107de000400180ff0b8627e44f089310b8a264c0908bcd0b5a27ac05d897f007e169409186e3014218cc53f80ab05261fd40ff80a10b460f6424641238006278449885c51326170c4fc80a102461f8453f41238142172c38787a3138e27544b38d6909220c544898099056e0592090c52d0c620e746c440ff800204e400180bb007e0fbc050812305f20c445e68967082e14b40b880ff024216a41ce84731b090486387813881ff0004489897f065e26e443e89d5014e217c0b78a89035e211442188490fb21dc4033849705c615dc1c084eb024203fa0b8c0a1015225fc197852d13720f9418a849113aa029c1cd8a89108a210c46f87d90ee2066424c854f05c5048e0008139000602ec4bf803f13722784050812301fa00044dc8139122604bc4c985ab13d61aec4a6815989863662097c00107de028409784d513aa130c4a682c305ca0a3c59480ab090e29fc6c4805c825f028438789d50986253416182e5165210f2092c0a10c6629fc59487e28247000c4bf86e5014227e42d48a090d76253462b811f1226130c2b589d50f2214a426a88450dc6301c43489f3025e271a08fc0a101fb02a467c40bb8272000c000803f13720fbc04d80bb138e03f4388871313f228242e186bb00660f1c4a6891310be180c05c81f681770c6c00180a10b961c444fc80bb141103f600184e701fa170c5dc40fd8006026c37289b90066244c3888713141204ac42f86bb0a3602e44a6409b8e2216a201fc0010272000c4f0803f13f21bf466180fd132617142d5893113d604e40508b590002244c4c986fd10fa1b641f7870f0e22275407d886f12fe05bc35d894d18ae0ab454f88451092212c3c880670e6e02d414e857708be107c1b68369048204941168261013503f609c8003000200fc4fc86fd1986278407e89310b5a1ae44f540fd8142133c09c800113f21bf41f781cb16b2244c35c89eb0e1e275407d86bd0e22253462b80bf12fe0ab454f80ab02de21144258a7f0f221cdc05a829d06da0da42ca81b304460be413a86e30f0e14140e3843b067d03ee4ea85370a762b544e340d3811e047c1b440bf8142123459486e1033a0a4a01fc0030cf200fa056c0d31289012e14e829f0346069c05e80bf0095023e0b788a30aee106421d84c7025a0c62036c08515c229ba000c69f0d4200044f1405584960c7a028c4690b8e211c424881f00ce1a0c112805508c6188c286805110210136221843f1629006640e87f10b8e04640b88ac0800301b427386a10d82028443980010a0a14b45948529179a08744e681591362236c25f80ad12ee023c054801913be01343f287f109e22b9407e878b0aea03c44c5816102da093c3e185e11252170c17b830d128a069c363875f14610136350801913be023c05080010a522734056897702b212fc03684e711b626c42968bcd0a0a1b04539804d0f0a1fbc57280fd131605843e185e10b860bdc363404d809a1a840ac89b10142000429484bf00da139c46d87d90932125c1c0843f0f22023c05480d5139a02b44bb8b29043a14b45e6852f0a0a0fbc27880f117260c344af8ba301f60fc44ee8a29014633e42f081e281f7051c43983090e8604443ae80c1055e06b4591404d814200042948019015a30e200cc0a1011e02a435080010a522734056897702b212fc03684e711b626c4594821d0a5a2f3428288730cf21bf44f2801913ba048c4af80fb0ab22114421841908761f643c2849717460e04026408f8d4202840008529139a02b44bb8159097e01b427388db136214b45e685051216023c15d815d0fe21fbc3f689450f0a297c13186fd13ca3004566895e815b028400085290d42056425f806d09ce236c4e68b29043a14b428288730d821c444ef817b12161c0405689e482f70284000852d179a33620acc6a10142000429489cd16520874296850500da139c360815913be05ec0da870113ca06dc0548d9d16b222044c585a9125225141598176836f1a844e689df10e61b04050890b110602b6056806f1252170c55e40ad904e20c452f806702f205ac05641b58a521c04303417b82b2028400085290d8230ec35a8cc282ef0154262855e82b31a8405080010a5214b45e68b290a0a01b427383ef0cf21bf44f286070e2225dc00c89dd0246257c5d3884510921e44033808f014202a44af86bd19f20a4c48d822b1496276a047c08f1399048e0918ad3169d00663508977139a087403680a107e60fc400c81231aae05e460082310bc21e143a1890b11061fbc0b541238d422734050884310921e1403384f101e20c34054808f9216220c575401980da0fc4350897710e61a7c4af8303174e0bf4421811100a21e14404881109e2024c312800f81f20c042fb400180da139c007801900021c44350870101423254091808f0e26220a091c7130c0d023e38986a10e0227944ef831b0c1a02844e6808f128a22042e780ab047228a402e89dd188a2f3c56b898b108e207c03e408f8d421c044f289df0142325448586c1056a023c37685af108a276c5398176811f1a840508c951216))) (q (q (ReplayFast.packedGroup 6 0x23e57480910c7a20d2040c9eb129a06ac3bf87970c6a2d340c88c1312cd0126000801f13d606ac00e89c7001e0fbc29d804900da200c4bf88470e222bec4fc404b8e1e1c4c37f89f912fe34dc500404995d22da431e883513e500fe0078001014235a460f8993094e13444dc80a7095100766548001006a2804050801f07de1b6428f84f90a6e00743d18bd5145229fc4f98d0701e6353c4218809148e0d046c185530e410076050800107de147c27c85370a0203c401a8a0112ce007437182f9063625fc0a18ba6803b028428f83ef109e12441c6800109f2051c2c0896713c214dc28080f1006a280400f89eb10fa003c30686df007e189c00589f90e42047432388810dd2253403f88451086211c19c8b2f03961fec56e8771103e0b8c20c859103621a14111801c807f028400086df0c1a147c1f7884f09220e3427c89e10a6e00d4500801f13d6003c4f98b37108a1fec2c881910525007e01f801f0da61ae4050801f011e121465480011372012c48986b30d760204500894d009227e40b2831b0e261b8c07f83c71261023e35d8ca9000226e4025801f007e03742ec808f09c90376654804b003e00fc06e84e50e1e17aa06ec0011372012c489894d1952007c253803f01420f7c26a8491180627542828b2902f61b844e3815d15760a3c1b9897e8097007c05084df1952007c05084d90002137c26880a709ba129c01f804b01ba0444091c31b078e1b8a088c03f0002007c25380a109be134426e84d9014e012c06e85d30d661c8206ec993137224c42f586fd0d221aec06e404b814202a400085050a5a2ca45e680df126217ac37e8711140225fc02585e11299012e199804a81bf0b44648401f8272028400f8c1f0152048c040401f8006000400f86b91371007e0018495003e217c35d8003011e04e200fc6bb027205c418884950002000c48980a1129a007c282851f165214a44e389d5014e06fc3eb878509e203c461f8080803f0004001894d027205c41888111092a244c4f0803f0f462e7c30689f9003e1c0438983c714022754053893115b60ac43ef87d90f2e211451e88f3064e27cc60c8a23060e18b4466867119ed007e000894d12260594000891312fe0ab44fc8495001e028424180350dfe271c4ea80a7037e05bc3eb87df0a1e1fe43ac8797087611a406f82490542024c0e687b9003e16420b8c4950002000c48983ef0272259c0a389c70d7625340b8897f0d32029c2a38bec82f700044a68967092a244c0508529014e1a644bf81718e02145a0acc06b0919051e050851f1a7504460008003122602e408840bb8dc608f4594409f8a2226da047c001014214a45c486ff0e26023a01fc003007e32a2025c2ab0002264c4dc89d5014e0f4c550843b108a1e443ec804a807f00fc040408f82ca244a040c00100061aec4a686b913721acc500887d07de028404785050a5a147c5948529179a271c10e89d501f602ec4bf84c3010a244c422884301522f643c8878519f2020414982a914de13c449888cd1822069c07881470c120c344f9809f12cd02ee4e3894d13722804050871119b2244c42f80b90a2e0ef428d8327169e04aa047c00100061aec4a686b913721acc50083ef0142023c0ac8913009205944fc83c70e2619944ea80fb062a2fdc56d80ab0fb228a442280ba82cb00044a68a0107de25fc62b856b0f22211454f88690a6e13e44e34159814202a4113873d0921023e000894d137228041f78cb50dc61e8c02d82f90636259c621897f18ae27cc047893102e2244c024838913f21e44595408f80020284371831b18ae25fc65a89e1137228041f7808713f21c3c09080fb02b100fe00080030d76253435c89b90d662804050803f126204e40478165122602e402482b113f203fc29487130dc61e8c4bf82f912ce213453b883c82cb028400089b914020fbc05483e501f6048c6b48159862a03744c9412381422ca4370842081bb253450086e30f460c6c447897f18ae211415587910fb21534025c3ab0095023e00980a1011e02a40408d6918fd020605080811651023e0008003002625344dc8a010142244c05c8049056227e407f85290e2625fc047856b1326199c43f8795007612443b180dc81ff000448989b907de02844ea80fb10be2b6c29887d912ce211446480bb91e627ca01fc003000232a40dd801300061aec4a686b913721acc50080a10332237c489803f0082023c18d88d2811f000c0508a01129a01244fc897f18ae15ac261879113aa21142948175180e32d4080862f13e50126387871113aa130c4bf403f8142066446f8913031e07bc0f682cb12fe0564024400f82720004050800313c200fc4dc800f140200d437e89c713f216a450488870b8616f4380808f0d7625346b486ff012700044dc8913017225fc15689d5014e217c0b781bf0a1e1f7c21d87590f2e0924141408f92fe0284282852d0a522f344ea86bb023e25340ae8912801f04e40018001007e26e44f0887d07de028405d897f01fe24c42e185ad0b8a27e44f589930242048c282851f165214a44e3821d13aa029c007809312ce2e9c421884910961e1403387371746023c5098912811f09a404740938002271c5e683ef012603c4278878510862a84088c6bb1299024e0508c3f061a34cc035400f807e000409c80030142048c29480a70176) (ReplayFast.packedGroup 6 0x2dd404a841a81a328044cb89ef122e24d44a881ab03a901de6618051996221bc282805113f2264c4f58913138e14ec03b40518db21a844ef81b5138221cc4c58051105502fe30286090d1e114c0be800d04f20954144837a816f1c0438886050c1233945aa40a586361c04389870d0e22029405b8cbb1652082c5a7827706e604dc55540b7945218b450e80ab00de0dcc42d88cd1831029628f800b0212043a04dc70d01350256323814881271a840f040918a5e29fa040c52d1652147c634892b187d01b62968b290a3e08241a54055995a12cc025c6a11399010e02182d1014a187201fc73f03e100f603a8071019100be158836115c22de2012c3b101a1007600e83e10962240200fc7bf03e100060018000803b12d41f04005800a00ba007c16d02ce0baa000c001003a271c00f89eb10fa0fbc0508ca9007e00944fc86fd0e1e1c4450089d512fe14ec0078121179a047c489812f02de26e426786bd017e04944a68c5701561b8c04282ad00ba1414421884b00da087404087850e6e06cc06984f0801f000400e89c7014232a401289f90dfa280438789d50a761c444bf803f001e0be418886e10dbe259c025832f174e2d644218849122621bc3b8806702de0b8c2758576801f028401f80fd001e000400e89c7195200944fc86fd14021c3c4ea853b003e27ac4c983af0e2225fc01f891310de01544a6803d0d4d015605082c31af20a3c59480ab009329fc371403d95ba1e44000897f02de280429d887d001e253462b8085055a0154424884b016a019c39b822d083e05ac1b4836d044604b2012c03f1952000400e89c70142009402489d50e0225fc0488913007a141459486e11af22534026c15d163d00f60008ca9004a00f438080490122007405086e3196a1e8c17c804d13262f3c35b87d4809b0004012801d138e01244ea801f13d632a4380897f0122244c263804c8123028465480010092275401f801d138e007c4f5800f16b226e40478d69132623943ed87c50b6a2c0a047c0a916521b8406f403d804a32a4380860d000201244ea803f13c232a400e89c7003e27ac00780a112fe023c05482d116b231544dc80a7165235a44c98a0d08d20ec447287db0fb21bcc40f87f107aa0e44560803d0af5023e000897f011e0f3c0248025007e00744e386b50002072c0498d96811f0004489804913aa009400e89c7003e27ac4c9886f009b00dc3f887d911ca2c7a01bc469006d012664980258cf200fc6548001003a271c00f89eb001e02845008647004a14a4389897f00920f3c3b285e313720dfc2668b59091614ac4898041009a1b8c143828b03e607bc1288232809b10cc5e6805d033a35e411a894d03da0ab40d084fa8093000465480250e2625fc05085290ade007c4f58a010c8e00fc4f0801d138e21f400783ef132613546b48913009a18340478bcd01220e6402489b906fe0404035821d033a35e4317822f030a253462b89f304ee1bac50c83f507e60fc44b3884307720c243b887bd04c22cca024c6470a8e1ebc422884710922b7402488248123122c050408f814214a426a8256809b14a465a839d0a9101261c0843f103e191c342814b0d0609bc20c846b0fa21f4c3dd81c7025a0ee407a8163066e02dc3a540258cf21c8401f8ca90636047c654831b0002007c4f58a0113c2191c00e89c713aa14ec374884515ba20941c0843f151a211c40f8843101200fc00780a100921b8c3068ac30296264c037862d179e27cc106802480930284296806e807f00044988ca9003a271c050803f0d6e280435e89b90a8e0124282852d0a522f344ea85e11226217c026897f02de15dc040c7ef0fda1e1452f8c01174e259a026c6bd014232a4294852d179a178442f80010d6e280400e89c71372151c00f89eb001e0fbc3888881144a27e4244806b0c8e2fac1c540498002280400e89c71372151c4f08ca9003e27ac43e800f01420124388831b0e2633644fc83151226191c026851b162a156c05b80b307020252024c00113722804654801d138e007c4f5800f014225fc02489f90c8e1d941bc89930c1a32d40ba8720809300044bf8a01003a271c4dc854713c232a400f89eb001e1c3c18a804d0b1e01240d2804b0dbe189c11389f307ea1944012404b99521c3c0008a01003e27ac1f780a1196a1e8c0908967065e344a024c001003a271c2a38ca9003e27ac00783ef014212a4398899313e604843138cb4807f00044988ca9003a271c00f89eb014225340d580491652012c4fc86fd0e1e1c4450089d5007e25fc269806c8097028465480491652000400f89eb126225340d583ef00962804380897f010218f431f89f30c061bfc36f8a29007e02ac16d828e810309c4000894d13c2007c4f5800f15d212dc56e858d103a2a9a025c001003e27ac0d589e10c8e2a3440388030f2e211c025878f12fd012e654800107de028438980fb0dd10126000894d12622784654801d138e007c4f5804b13aa0124047897f0e2227e40408803108e1c043b48a00811f000400f89eb195227844a6804b13aa06ac00e89c7055601b450086fd13f20204403877f0f2e141c5a6819110b6259a040c001003e27ac0d5800f07de023a024c001003e27ac65489e11262253402589d500b606ac00783ef014202a448982b10092280437e89f9047e25fc16d8081100e)) (q (ReplayFast.packedGroup 6 0x1cdc11d81f7007a043433b820d09ba07c40b78bb706d618ec15b826508ba08f42ef869c849b04cc17c80f105c5071e034823102660cbc17f86e305f208ec0fd820103fa122c126830301e21ae40fb81c71511093609982f9046201a411d853708a2093406484d103e21aec44781bb1a550936034823102660cbc11d82f103ee2a24425873701520be411881f1176e1aec0dd4201860a349c08041fd96fa2c74692830283f701a411882ff0dc60be424881b305fe040407880fb02660cbc37681c790861dc413341b3884a32d2096c2ff0f45043611181e300060a0410040f789ba29e207ac283000e069411d860d01ee043407a80690a7608c419a86ef10861e1406e81b3026503d60868283000e03dc099823b034a01a430680f50366088c29d86e910861e141f984ee81eb043400380f7026608ec0d280690a7608c414182230c36186430782330c1a04b40f18b37108a210c4248add0f0a019c0d982a503fa0cfc0fd814b08da1f440e380f509e107f60b6816705a907ee2d583d10b2d04b614180f70266069430681b3025a08ec034853b034e1bba0d9c5050f45043611d81a500d214ec11180030bde043409684f5047614ec3c2864c825b1aec13b410d844617bc0d28283000e03dc09980f1021a08ec034853b0c1a1bb442187850f46141427740f784760694034823101ee093207cc2e105ce098417b40f7800206940348231065e08ec29d82330446186430d80f70dde211440487850ee20a0c0bb860d0bf213bc0fd81fd0a0a14340d984f50dc604b41be80f905be08b41558439179a0834187812081ef1e1429d86530caa17bc07b850d025a08b407c84f481ef194c32a85ef09e603e407b82d485ef03e411642ab8c32186c09682e105c617c40fd81fd01f20c24116838f07520e0a126c843159906960bb86fd050500160bb8c97119e14e40e7870313ba276c48583b50c2a184c1db8004831f133c24641778446084430781d481ff08640c74019898a11a42b9801880fb06943f740198032190c03e400f8c2a184c0b6800f025a03fa0adc4c50b8e1b1c41880670232059c0bb850508d215cc01a846310661cdc4138a9b105e207c3728c97075a056c1a28375049a19ea139c2f704420aac11e4195832a09ca0f0c1bb03c10bbe12382ee864b016c69f431f8bca010a008c4e700210c66273866a822b139c08a411b89ce046a18bc4e708250c5627384108627139c206430f89ce105208bc4e7022d0c36273856482031404080430589f20402181c4fd0201041e083810086031014080410382060402084c10902010bfe28f810085fb0ffc08042fb8a460402178c56102010bae2a9810085bb154408042db8a32040216bc40902010b36205810084d3100c080414f8cf2053a0f0c26909c100de2638036813b078404e419784d2065a159c919044103be26a80ee82ef171c0bb404f8b32013a016c7570059084e02d830c83e7133c1f141cd839a07ca02fc21300bd07860f081d480ef01dc10842ad8a5a2f3a151c88303a90a860e786a118d50a7e05581c48007000c5ca415180060542053c003014d03ee00180fa8437000c10d407f800601fa14dc00306290a5600185a88513000c333428780062312141c003190509e60018b4c84ef000c62b4275800635c2134c0031979099e0018bf084c7000c661425b800633ea12cc00315dd095e0018cae84ab000c5064251800632ea127c00317950926001886e848f000c42f423f80060b6a11ec003126108ee00189d48467000c43e4231800625fa113c0030e41088e00189f28443000c4a64211800627e2106c0031325082600184e483ef000c4dc41f3800612b20f8c003122507be00186be83c7000c4f541d78006178a0eac00313c1073e0018a08839b000c42f8043141907162468491099e21fa0e1c3ef09e506ee0018abf129a283c4bf41b7800630844bf41b58b5612a20d9c30909e900d601a810083632f4c4bb41ad950a1bb20d5c3b1058d069e42181a58f0a03720bec5750aee11a41bb417b8bfa0faa0bac459089a161a0b8c43504ad05ae1f784ee82cb0c941a641338266259a034c069140105761fa83f10765056632283da829704b461541458bc20282046c32f028a0d8c096821f05c100261948829104e20cc3b88a2d0e6e2adc17082e306d20d9c10f808d001105262e481d8828f0bc41058b28828711e434e412f860a0a4c14782cb033d04963238b10803f007c1ca40818a5e0202080c1011381047e368815881632a6c1d583b1102a127432481c480a72d6c05a80b100a5017e108820b00be00341fe88570c9504461a1857c821f29a40ac4043806613740218d688203000c35089c681ff191411640f3928a000c68840dd800213ba069c8f91415034600085f480cb01943c640bf84b22d6a04fc423130d026e04f89d2812b00043f3407792fa0abc4a5405180a21b74514862d015601dc24883a1002601bc3324077815633da028c0a50636026c38087130e1a1c442f685cb0dc601b45948077045608142d981c9017e21bc02085d5198601443bb884514e601fc45c86c680a3025402840bf859a0a5205bc98919ce273a03bc31b0dc614b4594852f0e0202942e5809b0e261c3438885ed19b201bc43780b7017e33dc4408aab03220aa403b80d1012a1ddc4228a730d8e01fe03f8966812b) (ReplayFast.packedGroup 6 0x35a4064c0a9183e124443f8013097a067c07240c5844608c4110823b000607dc55088430ee221143ec8791098607c405480a706661b940ea8233004a1e8c65a86e30266105c06b82f914de083412a8b3305c204341d5818703f20c240e340038462088419980f504461ae4001409582560252060c70718c1018e53f8226804b009403180d280ef08242464063818214b4065805900ee0aa41b880a900c6178464a812103321244212839b018a025c09880e703be0a9c35b835b06ae045c0648304824300940db82b90d4224a206bc39d059d032e1f2802501960aec61040cb81960092069cc210576032e350890a8183009403b82a9179a1784147828d015601740ce80d2814702ac53f402580ee0aa406580af004a0dc405485e1046e2f345948baf03ee028c3fa82a70d761adc1938b8901ee078c034823b153a0832051c025015201dc2f08371046e2ca45d781f706462f3403180d5019602bc14b81cb1ad2066415f84910f320e6c3ae8089012e030409e8117006a028a012c23100ee0aa40f882b7047a07ec0128bcd00ba02ac1474025855201dc11881f1056e08f40fd8b29004a0a3c148848d062204cc09086ff0d7a0822012c059055201dc11881f1056e08f40fd8b2901ae0a340cc810f004a03bc371805914fe00de35b8226804b01dc11881f1056e08f40fd8b290016088c35d81e303aa0aa410685ab025229fc0d5803700d2089c01281cc835701dc0f886bb03c6075410685ab0266048401bc0350dfe00da094c07704620adc11e81fb16521b8a06bc07703e20c44099812901ae0e7435b812082530c44099805900ee08c435d81e30c1a2c6c5148211044618fc35b806901b30cbc04a40d7862204cc14582f900b20aa403b823103e20adc11e80cb0d7607ec59480d701b21adc0348121065e0ab40fb80ef0476029c54488491096019c39b857b06d611741328437044e177c0f4869d037a06e4229806b080219da090c23100d20cbc090827503ed0486034820d00ee032c35d81e301b206ac05140cb846201dc0dd8121047a0adc0f883710152178426e8237179a2ca40654121837607541188077055207ec5948d690d6e01a435d86bd052207dc05580ef00ba091c09482270c620484371821704d20932148c28f1a6212420ddc0770d6e01dc0dd827b8d7a07da13ac6bd00ed09ce0d2811483f70c846bc4003800602520ddc069046201dc1548495014604a412a83e5051104a601083bd064e0cbc099831105e60a3c1468129026e1aec0058002814701a424a81d504620aa417f80a3015602a40f882b7047a06ec3878211039a04cc100832f07de30d4111800b04d22f320e6c0ab05fe0c446ca827b05ce0174214839b0afe0c120ddc0a905fe082413a8bbb040204046ca82450f45028e17f82a9051e12342488311179a2eec21983050b0207ea03bc2a9037602a41398b59063e0f941a181cd01be2ca42488bbb067a08c411081f702660a44194807700d20d2c1de8153020101de19e8291037609cc5ac831f041a07dc1f2823b046202a406f8b2909220e340e682af0dfa126403b82950fb61f6440f87c50fe22c1405181e2852306ec13980a901be2ca42488359179a0e6c05782a90522066404b80f105f22d641f281cd055e0d0c18f8221047607dc106813305320d2c03480350dfa01dc14a82e3069a1e7a1acc1bb05522f6206fc32101bd028e1068469006a2fd42bd850506ca124430680f51776028a1a6c4690e6a019c5fa857b0a0a058424880e7071a0f5a19ec33d036d0abe053818b055e15a21a5c2a903760d0c13983e516b202a40db833d0442029c54f88430ee204cc5ec834585f22f34599852d01e212441cd82910332025a1a1c31117b10cfe18f80a90cbe2f9c04782ea867b0abc3d3427384e62844118432d87ca089a13ec31b04fa1b8a0b4c16906790c3e24684910b02109418242f78d42262a01bc23b0462084411180f503c607c4106863f1586206c411880900ce00dc44a41358c720174594848d026a1b8a178c2110b7a084458481038e0201a204dc7c705fe0bc4081831d0dda1bac5448537060a09a468386b90135040e08186ec83830e6469941038f8e0bfc29b853f060a0c0c08181c101361ae46ac409b8136301c4da41c185fe002c09482ea82070bfc3718303060a0bdc005862f05ae0b342fd81030252041c122800d092207141ec83df173a07042d142f787de356435c8cb9013630d44da42f18dca089a175cbbb092106b628282ff0a7606b45b941eb884e0c5a0f4c1e903d6177c02042e798e601aa13ec2a904fa2f6411e82b103e10a1629b8304848710bc142419585d60c12032c5450a861b9c3448225048601940ca42df84d20c1216dc10902010346421880901a1009625384cd004a07da141c2eb0b0d09ee16d87a282ef08a413d815481eb03d4141870f02ed03d607a81d485ab13bc5d4857685570ce409942a5841a08ec11981f704aa0eac231830885030fbc182426785ea2b2c28141a580e2140c02740f58e3a05dc141871101e904b60ab811681eb0a0c0038223034a01a40bb860d046203d417f86e305f204b4099832f038e078c52c88430ee2093424881b3020203c4133424d80d208c4099832f0446078c52c88430ee20be410081fd091609341818451094614dc2538069065e088c0f18a591096)))) (q (q (ReplayFast.packedGroup 6 0x392086c3e912c9039606d83c501ca301c51740e5922215ac4a540e18a8e2b9a06dc9b5127e26dc1998c0681b31b1c4138a5f0193322c05ac7c710d226ba043c6a119d9018e00b86e3044e29fc05580770c66032200bc003002e018c645407d8d8e1a8448584cb1315018e0018c95099a122c1bf80ab0e1e0104371817110fe04d40098239046a1ae412c81d703da06840e482a100ea01c429b824318d90136124804b07861f1c29d88451086212414387610f221e14033801b0d420374485898b128a06c44af850908be2c8c05a836906da0984120822c803f0924014882714be098c1e187c70b3a09fa00bc003192a092401286e3044e005c53f86310c662eec1d080130d72012c645801f078600a44138a5f161a1f1c142402984ba1b1a00fcd6d05b603c429d81e710861e1400084f4802f124424580ab099a018a001c0250462000c00f802906222f3437080170d6e2f3437080f703e20ab40fb831102660c8c19082f900d200dc077823a806f0cbc6958a88802f1adc03480370e1e1af45c481f7042208340f886bb03c6005c1348201061d00de0998069065e08ec35e81f7041a1aec54e81e28053007c01480370a521354295800a806f000c35b80030bc207c4118823b02de007c03482270c4e1b8c28282ff0a761af4123804c8053000c00f8231004a00a401b85290dc6002c317862d01560a4c14782c3033e00ee0098c50805308342f081f10e1e1bf4313823b049201a4371816f0a0a0bfc594853b1af215dc11e87f10fda00ec3b08a5f01c22b34376809902660c9c55d401f80061adc11880f5005214a411d800316520c8400f82111af2054411e827105fe088c33a8068803f00a4294823b0462000c59483210bc207c40b7822305fe141437e80690a7601f41e7808703ee091c0d7857705aa1fc43f683f507e61f6452f8b4b098205e400f40878d7a000a03ec23b0492013603e8576805308c40018029009a021c18881330dfe03d4111823100d204ac06c40d38332179a043c6ff00d204ac07a822301a6075437f80690256088c108849b01ae08f4493808710360c9c4048ca51831035e37f82c303f6179c0cc828f05ce35b40d281150399034e06c8132809b1c3c014c223000608ec01480a90bc22ebc5e681d503ee029c06b820d009a084414a86b7161201a2026c04d03a900a600186b7044e07c411d8231004a1bf4034802901a60be41888bcd02660ab41978bb7157207da069c02903aa0f3c37e80690cf208ec11881f102de088c00182330dc618cc53f8631023a02ac149828f058608f40cf88cd002607140fb80a7048e036c09981ff0d26034a06dcba7108a211c42487d90326019c20f857b0a7a052a069c34905ea30640848327062e0c3451f82c68053088c37e8069047608c40f8816f004a00a417c8311179a04cc318832f176e1ecc3d481e314be2b340e34029841a075401481f7009b1bf4034823b021a1aec001402980061b8c3198a7f01560a7c149828f002621d2001c04d07ca000c02685290052135408f80bd01970c8419180ee817b002c0558293051e066411f402983e2000c02686ff04ee01a429480290442083405e80ab001628a41888bcd0516020c0fb824f01720ef4062c2690401020e266848b021e2eec30186b904be1a3c0418174817b083437f80690a520dfc0fb824f01720ef45e084910b022eec182404d8052084400182210462089c02680bd165214bc370808f047a054413888170d66064411581e3096e18f462940bd815208ec1088baf03ee02f45e680d7041a00d424886b3071a078c4728bad160902f66b486e30016015c05480fd102e067c0098c7e809b00a411380350476088411881f1017a141402640bd8052000c11382210462021409986b503e207dc12380a70d31025600580ab091a1ad4104408586221e8c030800b0c5e18b40b28181015608fc09d82530332041412284910d6a0e641044029800617b41108231004a1c3c37e8627047601a413b80290152025428282ff165214bc370808f010a14ec11e884510861e443c280bd026609e432f8c530456096205ec20b04260fac07881c318c10256054823b04421e8c65a86e3175e04cc06b82f903ee029c47d80bf108a210c424884b017a1e443ec877100ce1cdc14e8b3305c20da41b3818702da087c152813e80531bf413b806900061c3c11d8627044208c401281f1018a00a201fc62700da1b84594847504b204dc10d402984421e8c65a86e302660be45db87ab0f521dc452f82e3010a03c413481008007000c03486ff000601a437e821101ea088c0ea82210462009411d80950a0a2ca419080cb01aa02a406f823d02a209c406983cf09ba205c2478191071a16443fe87f90efe1cdc40d81d90e822c640ac802908c200fa069c211047a09c40a88035041a2b04411806717ea2c7a065c0950a0a08ec0018069006a0884118804d03e1025600180690dfa03d4111849b012a02a406580d7064a0172065cc9503ee08ec37e8211041a1ffc35981e2812b000c03486fd093608ec1088035044208c40f8816f012a07dc05381bf0a1e1f7c2348759041a036c04c832500ba0e74248409580061ad4034400381ea088c1108231066602543878221046208ec00180c58a0a0bfc042853b034d000e11882210476000c0fb84c303e203143198a7f0dbe) (q (ReplayFast.packedGroup 6 0x30fc18280cd01c62c72009c00d00060094009824700e601dc28282ff165212242428d79008a089c04a802301261b1c2d286a1036e0fb44e68cb912be11742ac4093848e209c4188a5f1536019c03a80910ba20d1c5a540238006004c00680770a0a0bfc0398b291af20254123852d090a089c012808100d6024c36385a5004616da049c829104e20c43c28a5f00ce024c048409593b2260c4f28917126a02dc4544093816a151c5ff4091935e02dc17740778156004c024c049044d01d658680b50cde062a039c01300db000c020c6a104c6242c05689b080470f040e084710629004e0068003004a14a426a811f0026007404980410e1e034c0a8802280b7209c52f86a101850106006852909aa000c009801d1916095c2a386a10139007610081fd0915004e006852909aa047c055801301de005e1038c3f009e0d24093831908de0a0a009c025000614a4387800d09aa047c05580ef0026016c0cd8207187e013c0aa831900ea103c6788305039e14dc0498c8b0d8e29841fd400d802e2ca400e800d0d66000c01286fd052a14a435a82550d8e20bc40180a901be1784051401d801a1adc00e8027002d007600686b70d6a0102006c01716520074317852d0a5e0bfc2948003004a089c00680a90bc2037c085801100da302c5dd85d7102d01b61e1825501b1014e4138a5f016a098a008cb4f0416084c02780ed022a0c4c060400d803a005c00680110d7a005c0068027803e2ca2008cb290c5e14a4104848f17762f8c2eb8292801b007400b800d0d7a005c00e800d165218bc036806b06fa14a4124822705fe14140018025007e1ae41e18029104e20c452f8a2d0ec6019c00d8011017a1f1c174857680230f0c4ec89091286257408989cf088e014a006cb290a5e14a4113862f00da01ac0068073004e092433c85ed05fe1414001802500ee02dc00886bb00520f2c414838b0f0a05aa008c52905fe0c34594852f044e00340c1803f019e0d4c008815e801b1c1c4588c53080e08140064077849227644c48975135e24244e685c118b6151c0d78827153630dc169401d803a1ad400b801d0dfa01dc0548b2901be1784296852908fa0a5429782ff0a0a000c01282550d8e209c4188a2d1536019c02580910d662a4c2508bf51a8902461098abb069e0d4437a86f7022a07ac22d83a7192e32b203bc017003a1bf414a85290a0a000c01282490d8e20c403386a1121625dc4c589cd01d6277a020c003004a005c37e82950a520924363883100ce209c516804105fe141403b810d079a05f429c809f031501de37e852f16520bfc0408853026e01ac359825903ae07240f6822905ea30641a88114803b005c296852f16520bfc29485050006009400e80a90bc2037c085807718160e84048804b012a06dc3d082f6812b0f0c4138a5f0f8e098a048c25304e6084a03bc10b04aa1b1c41488270f0a297c03b83c3019101de1098abb01e20c9c05a89d9016e13c202bc6ed13b1007600b8529165200746bc82ff00ae1af400e4057804a0924001810b0d8e209c54d882f10061aec03b809480771a840d8401d802e2ca400e8489003d007600b8b29003a007e149819b00ad00760128003002e14a417f801d00761ae400f403b802e0094001852905fe0924113809100822ca42828177026e00ec05d8029031a209c0b98a5f009602f40f389830992245a05ec53b1915007600b852d1652007424483a10026015e149819d043500760128003002e141429482ff003a089c1048041091e026401d8056803b0924014882f104e20c44018a9b00ce025405b801d05dd02de29c853b137902562ce80b680af1a840cb403b81222ca4294808102ee04dc03582590ba607b42d0859f02860e2a00bc0170076015c00b86e30c4e0a54001802500761bfc64a82550d8e209c54d80350d66012c03bc6a100b3262c4d888e513b5015e37f80948077005c3718627001602ac02c822700ae0a4c14782c30076199202bc0170dc6189c11383e5001602ac1bf805700b2000c01280bd091a124462885850b022eec1c2813b060a035c03b81ee81af0a5414486c7104e297c08d8071042a182c31e86a1105501de0b28253043607740f2817b0b45005e00b86b7002e1ad400b86fd052a1bfc001802504aa1b1c417880300ee03f435980a38d4229d203bc29504aa1b1c418876300ee026435081e080fb14ec586406384b6018c4228a7300f9018e5d38b830dd100ae14a80238d8e209c52f826301ae008a00bc0170d7a1b8c00b85e1005601dc05182268057098c0018025002e1784144870f052a1b1c4138a5f00c600ac011c97b12e2008c4be402b802e018c00180250bc20a2438782950d8e209c52f882f103e00ac06bc0d7136a26dc619895881af151c4348ba71a2e008c4b2402b8dc61c3c24d860d01ae1aec68387af136a26dc4d9802b1245018e00180250bc20a24371870f052a1b1c4138a5f1052202424d860d00c6036c43f84910afe0804035830308522a94039840e81b7036c182810102ae239a06dc3ef0d76341c6ac85f51a2d018e371870f0936018c43f857f060a292460c86bb064e3562031c6e30e1e126c009833100c60d24176822f060a160412240638602065200bc063002e06dc00180250dc61c3c24d83e504c60a5414486c7104e297c51680db15ce14dc07083051492) (ReplayFast.packedGroup 6 0x954054841706220be4012832d002e124431881b300460e6c215830502ae14dc1e4808b001200a436385a502161a7425781db11ad00261e1882714be015c447888512a200244b5401387ca004600886b7002600345e68015055a0c4417c8003004a06dc3508263121627344d8803712bd005600886bd00260924008800d179a14b420b831105f2000c0128209021e061400b8039104e297c54d803b0bda00544b6898311fe25d44a98971031602d419d88cf14d60eac0164015904e2a6c52f88290f0a092400f801b007e01dc1978015088a2d2c4ac403b904e297c020803b130501064138a9b14be0614124801f003600ec01fc96b132e26f44ec832b0a72325c46783ab075a00b201dc6bb00e900e635d8028803f209c4198a5f0e6e006c05a8c8506d1005e296801d018a1232009c00d06460c84077870f001a0c4400180170746004a00dc90511fa074448b4015866e0cd4197822d12b21e6c43880b30029005e35e8010802700345e682950022105c17c8003004a0a243638827106220cc52f87630e6e006c0098017007200ec00f898310d225c200fc367003e0da201dc6c7104e297c2238262807324144348916803f058c0b4401793fa21a44db4013802e1aec6ac82628023004c00886fd001a2f341888003004a007c156803500961a844d885390139007e17c8027003d00ae1d28964803f06dc12482950d8e20cc39b801f0095009e350875e803f00ec1b440138dfe00460068bcd0006004c0158013001a0c4400180250022009c131401180260044113800d179a14b41918269060a04040ab87071161004e0068323064203bc0068011002e1c3c5e6862d0a5a105c19183110006009414a801306fe0a2c041401387860a243638829104e20c43b88a5f145a1d8c086801b003e260c48b801312a1007e375844710d218f4327897112b21d3c0fa80f8802f2f34296831104d2080400b4011801a2f340018011003e00ae1568040804f01340db401f804a000c0068311179a0044020841705f21ae412e8249005220c43b1801b10661cdc4138a5f10521dc41e1804b003e265c4c18203122d007e37584ff1afe0d9c1b4816d0119007600e848c80230034065870f0021004e4b5838913790046006831107862f3429682f90006009414a801100261334245842b04c6018c6ac85371096161c39b816106d206da009c2950512016c36340118d7200345e6852d052a0c441e182f90006009414486c7104e20cc51687370022005c00e82010516004c2c082fd05660c0c035829d06aa068403880fe802f14b41874013979a14b4188828b003a08042c082fd060601ac1aa85e900e20862008c289005500360018025001a004c00b80a90bc2137414980fd0322233400886fd0dfe007c2828b290a5e066c24786b307321ad40a8803500aa1b1c41488270f0a28b454d8027125e128446780af012e03c454a402782a20154363882f0e66018417a817f02a603a4350803913be24a410781488023005c00680fd002602a414988cd09ba1784001802500da007c29482ff165214bc29686dd044e066c24780110732164c2db8027018e025c0968117094a05341ee402780aa1b1c4138a5f145a02d4339401f801a35a400bc0170d6e009400180270a52004c00b86bb165235e4027883100ce209c52f88290f0a0bfc28282270d7a024404a854700ee13bc31e83ef17cd005e0138b29003e009c2948003004a026401f86fd0d661ad400b403f8026009c17f85290a0a000c113803f07861a844e689e501021f1a013c0270d6e009c37f80130dc6189c0018025010a1ad414d80f30d66073c35086c7121626c43af8af5104d009e009800b01561b8c31380730019004e0068003004a004c01a86fd0dfe009c05485e109ba010c40b819100921414594821d0336123c1cc80890d6a012c0a880550d8e1a84414882f106621cc4bb89dd136225144ef8929041e1e143998737152a14e40e9888909de068c0ae4049815203dc52886e2804f004c35b804900261bf400680270dc612441ce801f0c71012600986b500261adc00986ff00061bf401286b30132005e12381cf1a41004e0068003002602a42f0801701fa205c46680490a0a0bfc03680930d72098c2db80868127322c04080b480db0c9c60c83c28093004c6b4800c8027004c0248b2900da1af400f406d80922ca417f8505001a004c00b800300da35e404a824700021a844e68cb903620b52024c013001a063c02440778f5e1ba429d89ae809300340098017009201cc001802503fe2e7c03b828f05861aec027804b19161a8441380b719ae299a03bc48d09220f64149828f047e07742d181ee80e7005c1134049801a004c00b8003004a1b8c024848d0922089c348868d07320f6414980230212041c0cc81890b46013c64586a1104e277468e8cdf13b5008e0808b7d0605005e29484d50919004e00986bd001a005c00980730a0a0bfc113800300ee098c35c80230103210c3c286a101ba14ec4e6407789120bfc1568081026e096403585df077e07cc2388315071501ce00b80ab0091013e2db86c7008b1a84151402380fa318c4e840178156003400982ad00ba133c294811f002e008c35e870f000614a464586b90786341c00086a113ba00c43f34023840e30fc0278318802f14a45d882ad00ba133c16e801d002e))) (q (q (ReplayFast.packedGroup 6 0x9ea003c00500d20004001888103aa054410886bb03c6191c13d8003063608ec000823d092a14fc37488450fb22b740d48bbd076a195c0508cd9004e091c0f8802d10e100060018711000a000c0818011000a00540f181d5003607dc10880030c8e028400382230002159c18d85b31af201bc405880d03322ca456e8847021e2e44479820d09aa08ea003c0a1000a005437281d50036000c0038009001a18b4037400d85fe000c371831d04d200341ce843708963502004c01b000a000c0508713014e005410881e300220b240fb86cf10861e1406e831b143a0022008c0050022002c0344011800a084400f822303aa006c0fb8011003208ea00fc0050006040c00d800503aa005400381e30422000c32380a10066006c00187130dca08840fb824703e202e401082ff003d001e00281e303ee0844001820d00a2001c008823b014e0e4a00ac6bb000a000c081800503aa004400a82230476006c0fb8211003323cc00bc843101200042b34015802e001411080110006002c03480a1006608ec00d81f70006091c0f880b900320bfc00a827d017e04ca00cc01b03ee00841de863d064e0ce400c8132802f001400d8011014e08ec0ea8003041a005c1788222802f00a400b80a080530044005800500d20834110823b03e2028400282110006048c05282ab0359006e00187110035009638880028037000c0028701002201a401280f5044604ac0508029039e006c015c00503aa08ec108820d00562b0c07d881b07de20242b34029814200140128223002208ec001870100d200a400d802b83aa08441068295161100a611d80030a760bfc09140258006028435c801b00a1001600187010009002e3808002800b001413140098a0a002a002c55700060c6c004814500520024008800502a21a84151890b13ba24a415e86c7104e297c56b86bd19710016014800900060b04440831b002235e43508873139a0a8c62289dd0d76073c35e8cb913622b5c4228843108e212405080010fb22b74404881f00ce01bc1738b290bea001401282fd040100a6004801100521a84151890b0056054449486bb0d7a0af44ed8cb9024a1b1a015c0090006220418d8d79014202ac594800a8053000c18d80090bc22812013c003063602ac17f800a804b000c164830b068201e440c810906f6347c02e826505f600c4342400980120284011c0030636336200bc00300a2023c09140098aae005c00488b902a2004435089450546257c3638339104e16bc52f89db0046223200bc5570f4e005c00488b902a2004435089dd054624a4363882f104e200c52f8b7f15ae276c011c6b91971005e05080a50005005617f801480130024502401580060c2c371800b05b60b5c2ff81110d2d0026008804500120bfc00f80148013002400a8011002e007c2828080803f000c00d812303dd005e001801b002201dc05a86e7002e1dda00dc003055a01ba004c01100060c2c16580a511420b641368aab1652002413381a500d628740918115039e341c18286a10a6e251448582b507ed0066001830b14c6051c005869705e6017c0e08104802b000c00a8051002f0c6c165812305ca2ca200ac2950aae00543508d0b0d8d005614a81cb0022000c1ae8829105e209c404881f14be005c3ba80c30032026c29d806516ce0bfc00a40198c22257200bc82714be20bc40f800305960c6c45082d904da2ca413381a5025e01ac50e8251024604543068d070026053a00acad70ace14dc140401395ae301c29b8327060a0c1c6b540118e26000e00180a0801f14dc006c2fb05bd00266b582508007002435b8003004a00345e6852d002203dc00486fd052a325437f82550d8e20c40338827153628b4417881f10521e1401a80d5082e0c44007886112a625c44b6897d12ea062c49c8c9708d22e8c08c8141075a01ec1cf824b0449003e0018025001a2f34296801101ee002437e8295192a1bfc12a86c7105e200c413831105f2003c2f680150a8200ac009893f06522562009ca9b006a14e4009832910b224ec472815a802b000c0068bcd0a5a004464a8cad004a003417c8003179a14b400880f700121bf414a8c950dfe095436388330e6e0da41b38827153600d420b804b02da059c64b801504d609bc3508743075a262a00ac6b3197d004e01a853910ba259449b89550162056a007c027192a32b407b8295192a095436388330e6e0da44188067104e2a6c417881f14e600d420b804b0a72325c0b386a110e6262c4ef89dd075a003c00c4009836e00345e6852d002203dc054831100120dc4009862d05d6175a009c025000600345e6852d002203dc64a801304aa002401c88271536297c1628311002a014c1938017016e006c4de8ba712b1006e05b8863015e0a9c35d81a100fa01644f781b5132d005e4ec832f12b900560088009058a0dc4009800d179a14b464a80f701520c8c188832d092218c40d98023060a04c45c7803d164e039c15381df008d00260068bcd0a5a004407b8003192a004c12a8311004a0f0c0048227002a014c01486c7067e042a00ac62d0a5a09a4182810102ae1c1c3014009801a0c441e18bcd0a5a004407b8003192a004c12a80a9004a002413180b5108a210c3ec8a730ee21b1c08586a105a227344d8894512be218c0578344801300345e6852d002203dc0018c950026) (ReplayFast.packedGroup 2 0x26050800b00060c6c00380010012009417f800504220544371822101ea088c034864119b200ac0f8800d01a2004a006c223000208f417f8133003a00bc26781f68013002411181d5047601a429d80250422005c56b400980061c44002400780061c440018701000a075411d821100d2001c111801711e6)) (q (ReplayFast.packedGroup 1 0x29c29d800f01f6009c17f8cb5059a0712000c0a10016000c0048711000a01a40528133000e088444688450f22000403f8339047a0ac451e86b903ed) (ReplayFast.packedGroup 0 0x13900061c4c00180a1001600243888005047601a401181f10002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223197 : (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) p2223197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  intro h58 h90 h105 h114 h123 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3787,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1027 u5 5),Z4166,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1884,Z2742⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3935,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1202,Z2063,Z2878⟩,⟨⟨Z609,Z4020,Z609,Z609⟩,(R Z1506 u26 26),(R (R Z2327 u105 105) u125 125),(R u128 Z3294 128)⟩,⟨⟨Z790,Z4100,Z790,Z790⟩,(R u1 Z1653 1),(R u128 Z2467 128),Z3522⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3830,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1065 6),(R u6 Z1921 6),Z2766⟩,⟨⟨(R u90 Z453 90),Z3960,(R u90 Z453 90),(R u90 Z453 90)⟩,(R (R Z1346 u25 25) u59 59),Z2201,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u6 Z642 6),Z4037,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u90 Z1525 90),Z2362,(R u128 Z3315 128)⟩,⟨⟨Z898,Z4117,Z898,Z898⟩,(R Z1742 u114 114),(R u123 Z2640 123),Z3596⟩⟩,⟨⟨⟨Z164,Z3881,Z164,Z164⟩,(R u7 Z1116 7),(R u7 Z1973 7),Z2808⟩,⟨⟨Z495,Z3980,Z495,Z495⟩,(R u90 Z1402 90),Z2236,Z3052⟩,⟨⟨(R u7 Z691 7),Z4068,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1561,Z2389,Z3372⟩,⟨⟨Z937,(R Z4133 u114 114),Z937,Z937⟩,Z1775,Z2661,Z3652⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3913,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1156 71),Z2019,Z2835⟩,⟨⟨Z553,(R Z4001 u114 114),Z553,Z553⟩,(R (R Z1450 u25 25) u61 61),Z2267,(R u128 Z3200 128)⟩,⟨⟨Z739,Z4084,Z739,Z739⟩,Z1599,Z2421,Z3434⟩,⟨⟨Z981,(R Z4150 u114 114),Z981,Z981⟩,Z1841,Z2693,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3803,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,Z1892,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z368,Z3941,Z368,Z368⟩,(R u90 Z1309 90),Z2161,(R Z2884 u64 64)⟩,⟨⟨Z616,Z4024,Z616,Z616⟩,Z1510,Z2331,(R u128 Z3301 128)⟩,⟨⟨(R u65 Z821 65),Z4105,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1679 65),(R u58 Z2552 58),Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1086 70),(R u70 Z1941 70),Z2782⟩,⟨⟨(R u90 Z463 90),(R Z3966 u114 114),(R u90 Z463 90),(R u90 Z463 90)⟩,Z1375,Z2224,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u70 Z664 70),(R Z4041 u114 114),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1535,Z2367,Z3319⟩,⟨⟨Z905,Z4121,Z905,Z905⟩,Z1747,Z2649,Z3614⟩⟩,⟨⟨⟨Z190,Z3885,Z190,Z190⟩,(R u7 Z1127 7),(R u71 Z1988 71),Z2812⟩,⟨⟨Z506,Z3986,Z506,Z506⟩,Z1406,Z2242,(R u128 (R u123 Z3083 123) 128)⟩,⟨⟨(R u7 Z700 7),Z4072,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1571,Z2395,Z3378⟩,⟨⟨Z950,Z4138,Z950,Z950⟩,Z1794,Z2665,Z3661⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3918,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1168,Z2028,Z2843⟩,⟨⟨Z575,Z4007,Z575,Z575⟩,Z1456,Z2278,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z751,Z4088,Z751,Z751⟩,(R Z1610 u64 64),Z2431,Z3443⟩,⟨⟨Z998,Z4154,Z998,Z998⟩,Z1849,(R Z2697 u114 114),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1045,(R Z1902 u69 69),Z2755⟩,⟨⟨(R u65 Z396 65),Z3950,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R Z2168 u105 105) u122 122),(R u128 Z2896 128)⟩,⟨⟨Z625,Z4028,Z625,Z625⟩,(R u90 Z1514 90),Z2342,(R u128 Z3305 128)⟩,⟨⟨Z845,Z4109,Z845,Z845⟩,Z1705,(R Z2564 u49 49),Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1095 70),(R u70 Z1949 70),Z2793⟩,⟨⟨Z477,Z3972,Z477,Z477⟩,Z1383,Z2228,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u70 Z673 70),Z4045,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1540,Z2377,Z3333⟩,⟨⟨Z913,(R Z4125 u114 114),Z913,Z913⟩,Z1754,Z2653,Z3618⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3902,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1142 71),(R u71 Z1999 71),Z2817⟩,⟨⟨Z525,Z3993,Z525,Z525⟩,(R u90 Z1415 90),Z2253,(R u123 Z3088 123)⟩,⟨⟨(R u71 Z721 71),Z4076,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1576,Z2409,Z3385⟩,⟨⟨Z970,Z4142,Z970,Z970⟩,Z1804,Z2679,Z3689⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3924,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1181,Z2043,Z2854⟩,⟨⟨Z580,Z4011,Z580,Z580⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2299 u41 41) u61 61),(R u128 (R u123 Z3242 123) 128)⟩,⟨⟨Z760,Z4092,Z760,Z760⟩,(R u128 Z1617 128),Z2446,Z3467⟩,⟨⟨Z1002,Z4158,Z1002,Z1002⟩,Z1860,Z2710,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3826,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1054 u69 69),(R u6 Z1909 6),Z2759⟩,⟨⟨Z421,Z3954,Z421,Z421⟩,Z1328,(R (R Z2193 u41 41) u59 59),(R u128 Z2903 128)⟩,⟨⟨(R Z631 u69 69),Z4033,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u90 Z1519 90),Z2358,(R u128 Z3309 128)⟩,⟨⟨(R u90 Z873 90),Z4113,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1721,(R (R Z2616 u49 49) u59 59),Z3581⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,(R u70 Z1102 70),Z1958,(R Z2802 u114 114)⟩,⟨⟨Z484,Z3976,Z484,Z484⟩,Z1393,Z2232,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u70 Z679 70),Z4064,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1547,Z2383,Z3341⟩,⟨⟨Z926,Z4129,Z926,Z926⟩,Z1768,Z2657,Z3632⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3909,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),(R u71 Z2004 71),Z2824⟩,⟨⟨Z537,Z3997,Z537,Z537⟩,Z1421,Z2262,Z3158⟩,⟨⟨(R u71 Z729 71),Z4080,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1585,Z2413,Z3405⟩,⟨⟨Z977,Z4146,Z977,Z977⟩,Z1827,Z2683,Z3719⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3928,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1191,Z2059,Z2859⟩,⟨⟨Z596,Z4015,Z596,Z596⟩,Z1481,(R (R Z2323 u105 105) u125 125),Z3257⟩,⟨⟨Z784,Z4096,Z784,Z784⟩,(R u128 Z1629 128),(R Z2459 u64 64),Z3508⟩,⟨⟨Z1013,Z4162,Z1013,Z1013⟩,(R Z1875 u5 5),(R (R Z2726 u49 49) u61 61),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,Z4167,Z1032,Z1032⟩,Z1886,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3936,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1213,Z2117,(R Z2880 u64 64)⟩,⟨⟨Z610,Z4021,Z610,Z610⟩,(R Z1507 u26 26),(R (R Z2328 u105 105) u125 125),(R u128 Z3295 128)⟩,⟨⟨Z791,Z4101,Z791,Z791⟩,(R (R Z1661 u41 41) u49 49),(R u128 Z2471 128),Z3525⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3831,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1071 6),(R u70 Z1935 70),Z2778⟩,⟨⟨(R u90 Z457 90),Z3962,(R u90 Z457 90),(R u90 Z457 90)⟩,(R u123 Z1355 123),(R u123 Z2202 123),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u6 Z648 6),Z4038,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u90 Z1526 90),Z2363,(R u128 Z3316 128)⟩,⟨⟨Z900,Z4118,Z900,Z900⟩,(R Z1743 u114 114),(R Z2643 u113 113),Z3602⟩⟩,⟨⟨⟨Z187,Z3882,Z187,Z187⟩,(R u7 Z1118 7),(R u7 Z1974 7),Z2809⟩,⟨⟨Z501,Z3981,Z501,Z501⟩,(R u90 Z1403 90),Z2239,(R u58 Z3066 58)⟩,⟨⟨(R u7 Z694 7),Z4069,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1562,Z2390,Z3373⟩,⟨⟨Z947,Z4134,Z947,Z947⟩,Z1777,Z2662,Z3654⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3914,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1158,Z2022,Z2836⟩,⟨⟨Z554,(R Z4002 u114 114),Z554,Z554⟩,(R (R Z1451 u25 25) u61 61),Z2269,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z745,Z4085,Z745,Z745⟩,Z1601,Z2422,Z3437⟩,⟨⟨Z982,(R Z4151 u114 114),Z982,Z982⟩,Z1846,(R Z2694 u114 114),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3805,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,Z1895,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3942,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u90 Z1312 90),(R (R Z2164 u105 105) u122 122),(R Z2885 u64 64)⟩,⟨⟨Z618,(R Z4025 u114 114),Z618,Z618⟩,Z1511,Z2332,(R u128 Z3302 128)⟩,⟨⟨(R u65 Z824 65),(R Z4106 u114 114),(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1687 u105 105) u113 113),(R u58 Z2556 58),Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1089 70),(R u70 Z1944 70),Z2783⟩,⟨⟨(R u90 Z466 90),Z3967,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1380,Z2225,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u70 Z667 70),Z4042,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1536,Z2368,Z3320⟩,⟨⟨Z907,Z4122,Z907,Z907⟩,Z1748,Z2650,Z3615⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3886,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1129 7),(R u71 Z1993 71),Z2813⟩,⟨⟨Z507,Z3989,Z507,Z507⟩,(R u90 Z1412 90),Z2243,(R u128 (R u123 Z3084 123) 128)⟩,⟨⟨Z709,Z4073,Z709,Z709⟩,Z1572,Z2398,Z3380⟩,⟨⟨Z951,Z4139,Z951,Z951⟩,Z1797,Z2666,Z3663⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3919,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1172,Z2033,Z2844⟩,⟨⟨Z577,Z4008,Z577,Z577⟩,Z1457,Z2285,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z752,Z4089,Z752,Z752⟩,(R Z1611 u64 64),Z2432,Z3445⟩,⟨⟨Z999,Z4155,Z999,Z999⟩,Z1850,(R Z2699 u114 114),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1048,(R Z1903 u69 69),Z2756⟩,⟨⟨(R u65 Z399 65),Z3951,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R Z2169 u122 122),(R u128 Z2899 128)⟩,⟨⟨(R Z627 u69 69),Z4029,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1516,Z2354,(R u128 Z3306 128)⟩,⟨⟨Z858,Z4110,Z858,Z858⟩,Z1707,Z2594,Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1097 70),(R u70 Z1950 70),Z2794⟩,⟨⟨Z478,Z3973,Z478,Z478⟩,Z1384,Z2229,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u70 Z674 70),Z4046,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1541,Z2379,Z3335⟩,⟨⟨Z916,Z4126,Z916,Z916⟩,Z1757,Z2654,Z3619⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3903,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1144 71),(R u71 Z2000 71),Z2820⟩,⟨⟨Z526,Z3994,Z526,Z526⟩,(R u90 Z1416 90),Z2254,(R u128 Z3095 128)⟩,⟨⟨(R u71 Z723 71),Z4077,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1582,Z2410,Z3386⟩,⟨⟨Z973,Z4143,Z973,Z973⟩,Z1820,Z2680,Z3690⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3925 u114 114),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1184,Z2048,Z2855⟩,⟨⟨Z583,Z4012,Z583,Z583⟩,(R (R Z1477 u89 89) u125 125),(R Z2300 u61 61),(R u128 (R u123 Z3243 123) 128)⟩,⟨⟨Z771,Z4093,Z771,Z771⟩,(R u128 Z1620 128),Z2450,Z3472⟩,⟨⟨Z1003,Z4159,Z1003,Z1003⟩,Z1866,Z2716,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3827,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1055 u69 69),(R u6 Z1912 6),Z2760⟩,⟨⟨(R Z447 u26 26),Z3956,(R Z447 u26 26),(R Z447 u26 26)⟩,Z1339,(R (R Z2194 u41 41) u59 59),(R u128 Z2905 128)⟩,⟨⟨(R Z632 u69 69),Z4034,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u90 Z1520 90),Z2359,(R u128 Z3311 128)⟩,⟨⟨(R u90 Z876 90),Z4114,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1724,(R (R Z2618 u49 49) u59 59),Z3591⟩⟩,⟨⟨⟨Z161,Z3874,Z161,Z161⟩,(R u70 Z1103 70),(R u7 Z1962 7),(R Z2805 u114 114)⟩,⟨⟨Z487,Z3977,Z487,Z487⟩,Z1394,Z2233,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z682,Z4065,Z682,Z682⟩,Z1549,Z2385,Z3351⟩,⟨⟨Z928,Z4130,Z928,Z928⟩,Z1769,Z2658,Z3642⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3910,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),Z2005,Z2829⟩,⟨⟨Z550,Z3998,Z550,Z550⟩,Z1426,Z2263,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4081,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1586,Z2414,Z3415⟩,⟨⟨Z978,(R Z4147 u114 114),Z978,Z978⟩,Z1828,Z2690,Z3721⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3932,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1193,Z2060,Z2863⟩,⟨⟨Z599,Z4017,Z599,Z599⟩,Z1483,(R Z2324 u105 105),(R u128 Z3291 128)⟩,⟨⟨Z786,Z4097,Z786,Z786⟩,Z1634,(R Z2460 u64 64),Z3510⟩,⟨⟨Z1019,Z4163,Z1019,Z1019⟩,Z1880,Z2729,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3791,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1034,Z1889,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3937,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1214,Z2156,(R Z2881 u64 64)⟩,⟨⟨Z612,Z4022,Z612,Z612⟩,(R u90 Z1508 90),Z2329,(R u128 Z3296 128)⟩,⟨⟨Z792,Z4102,Z792,Z792⟩,(R u65 Z1670 65),(R u128 Z2480 128),Z3531⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3854,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1073 6),(R u70 Z1938 70),Z2779⟩,⟨⟨(R u90 Z459 90),Z3964,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1365,(R Z2218 u105 105),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u6 Z653 6),Z4039,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1531,Z2365,Z3317⟩,⟨⟨Z902,Z4119,Z902,Z902⟩,(R Z1744 u114 114),Z2647,Z3603⟩⟩,⟨⟨⟨Z188,Z3883,Z188,Z188⟩,(R u7 Z1120 7),(R u7 Z1977 7),Z2810⟩,⟨⟨Z503,Z3982,Z503,Z503⟩,(R u90 Z1404 90),Z2240,(R u58 Z3068 58)⟩,⟨⟨(R u7 Z695 7),(R Z4070 u114 114),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1563,Z2392,Z3375⟩,⟨⟨Z948,Z4136,Z948,Z948⟩,Z1778,Z2663,Z3656⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3916,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1163,Z2023,Z2838⟩,⟨⟨Z569,Z4003,Z569,Z569⟩,(R Z1452 u61 61),Z2274,Z3211⟩,⟨⟨Z746,Z4086,Z746,Z746⟩,Z1604,Z2429,Z3439⟩,⟨⟨Z992,(R Z4152 u114 114),Z992,Z992⟩,Z1847,(R Z2695 u114 114),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1041,(R Z1900 u69 69),Z2753⟩,⟨⟨(R u1 Z379 1),Z3944,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R Z2166 u105 105) u122 122),(R u128 Z2887 128)⟩,⟨⟨Z619,Z4026,Z619,Z619⟩,(R u90 Z1512 90),Z2333,(R u128 Z3303 128)⟩,⟨⟨(R u65 Z830 65),Z4107,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1693,(R u58 Z2559 58),Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1091 70),(R u70 Z1946 70),Z2787⟩,⟨⟨Z469,Z3968,Z469,Z469⟩,Z1381,Z2226,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u70 Z668 70),Z4043,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1537,Z2372,Z3321⟩,⟨⟨Z909,Z4123,Z909,Z909⟩,Z1751,Z2651,Z3616⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3896,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1130 7),(R u71 Z1994 71),Z2814⟩,⟨⟨Z521,Z3990,Z521,Z521⟩,(R u90 Z1413 90),Z2250,(R u128 (R u123 Z3085 123) 128)⟩,⟨⟨(R u71 Z714 71),Z4074,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1573,Z2399,Z3382⟩,⟨⟨Z954,(R Z4140 u114 114),Z954,Z954⟩,Z1798,Z2667,Z3668⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3920,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1174,Z2034,Z2847⟩,⟨⟨Z578,Z4009,Z578,Z578⟩,Z1462,Z2291,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z755,Z4090,Z755,Z755⟩,(R Z1612 u64 64),Z2433,Z3446⟩,⟨⟨Z1000,Z4156,Z1000,Z1000⟩,Z1851,Z2700,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3824,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1051 u69 69),(R Z1904 u69 69),Z2757⟩,⟨⟨(R u65 Z405 65),Z3952,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u90 Z1321 90) u122 122),Z2170,(R u128 Z2900 128)⟩,⟨⟨(R Z628 u69 69),Z4030,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1517,Z2356,(R u128 Z3307 128)⟩,⟨⟨(R Z866 u26 26),Z4111,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1715,Z2601,Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1099 70),(R u70 Z1951 70),(R Z2800 u114 114)⟩,⟨⟨Z480,Z3974,Z480,Z480⟩,Z1385,Z2230,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u70 Z676 70),Z4047,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1543,Z2381,Z3337⟩,⟨⟨Z919,Z4127,Z919,Z919⟩,Z1760,Z2655,Z3620⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3904,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1146 71),(R u71 Z2002 71),Z2821⟩,⟨⟨Z527,Z3995,Z527,Z527⟩,(R u90 Z1417 90),Z2260,(R u128 Z3096 128)⟩,⟨⟨(R u71 Z726 71),Z4078,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1583,Z2411,Z3388⟩,⟨⟨Z975,Z4144,Z975,Z975⟩,Z1824,Z2681,Z3716⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3926 u114 114),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1186,Z2049,Z2857⟩,⟨⟨Z584,Z4013,Z584,Z584⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2302 u41 41) u61 61),(R u128 Z3246 128)⟩,⟨⟨Z777,Z4094,Z777,Z777⟩,(R u128 Z1626 128),(R Z2456 u64 64),Z3491⟩,⟨⟨Z1004,Z4160,Z1004,Z1004⟩,Z1869,(R (R Z2721 u49 49) u61 61),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3828,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1057,(R u6 Z1914 6),Z2764⟩,⟨⟨(R u90 Z450 90),Z3957,(R u90 Z450 90),(R u90 Z450 90)⟩,(R (R Z1344 u25 25) u59 59),(R Z2195 u59 59),Z2908⟩,⟨⟨Z633,Z4035,Z633,Z633⟩,Z1522,Z2360,(R u128 Z3313 128)⟩,⟨⟨(R u90 Z882 90),Z4115,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1730,(R u123 Z2629 123),Z3593⟩⟩,⟨⟨⟨Z162,Z3875,Z162,Z162⟩,Z1105,(R u7 Z1965 7),Z2806⟩,⟨⟨Z490,Z3978,Z490,Z490⟩,Z1395,Z2234,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z686,Z4066,Z686,Z686⟩,Z1550,Z2387,Z3352⟩,⟨⟨Z929,Z4131,Z929,Z929⟩,Z1773,Z2659,Z3644⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3911,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1153 71),Z2011,Z2832⟩,⟨⟨Z551,Z3999,Z551,Z551⟩,Z1428,Z2264,(R u128 Z3198 128)⟩,⟨⟨(R u71 Z732 71),Z4082,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1587,Z2419,Z3422⟩,⟨⟨Z979,(R Z4148 u114 114),Z979,Z979⟩,Z1829,Z2691,Z3722⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3933,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1194,Z2061,Z2865⟩,⟨⟨(R Z601 u5 5),Z4018,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1484,(R (R Z2325 u105 105) u125 125),(R u128 Z3292 128)⟩,⟨⟨Z787,Z4098,Z787,Z787⟩,Z1640,(R Z2461 u64 64),Z3512⟩,⟨⟨Z1022,Z4164,Z1022,Z1022⟩,Z1881,Z2730,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1035,Z1890,(R Z2750 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3938,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u90 Z1307 90),Z2158,(R Z2883 u64 64)⟩,⟨⟨Z613,Z4023,Z613,Z613⟩,Z1509,Z2330,(R u128 Z3297 128)⟩,⟨⟨(R u1 Z804 1),Z4103,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1673 65),Z2483,Z3545⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3858,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1079,(R u70 Z1940 70),Z2781⟩,⟨⟨Z460,(R Z3965 u114 114),Z460,Z460⟩,(R Z1369 u89 89),Z2223,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u70 Z661 70),Z4040,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1534,Z2366,Z3318⟩,⟨⟨Z903,Z4120,Z903,Z903⟩,Z1746,Z2648,Z3613⟩⟩,⟨⟨⟨Z189,Z3884,Z189,Z189⟩,(R u7 Z1122 7),(R u7 Z1978 7),Z2811⟩,⟨⟨Z504,Z3985,Z504,Z504⟩,(R u90 Z1405 90),Z2241,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4071,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1564,Z2394,Z3376⟩,⟨⟨Z949,Z4137,Z949,Z949⟩,Z1786,Z2664,Z3658⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3917,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1167,Z2025,Z2839⟩,⟨⟨Z574,Z4004,Z574,Z574⟩,(R (R Z1454 u25 25) u61 61),Z2276,Z3231⟩,⟨⟨Z749,Z4087,Z749,Z749⟩,(R Z1609 u64 64),Z2430,Z3441⟩,⟨⟨Z995,Z4153,Z995,Z995⟩,Z1848,(R Z2696 u114 114),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3809,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1043,(R Z1901 u69 69),Z2754⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3946,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R Z2167 u105 105) u122 122),(R u128 Z2890 128)⟩,⟨⟨Z622,Z4027,Z622,Z622⟩,(R u90 Z1513 90),Z2340,(R u128 Z3304 128)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4108,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1696,Z2560,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1093 70),(R u70 Z1947 70),Z2788⟩,⟨⟨Z474,Z3971,Z474,Z474⟩,Z1382,Z2227,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u70 Z670 70),Z4044,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1538,Z2374,Z3328⟩,⟨⟨Z911,Z4124,Z911,Z911⟩,Z1752,Z2652,Z3617⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3901,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1139 71),(R u71 Z1997 71),Z2815⟩,⟨⟨Z524,Z3992,Z524,Z524⟩,(R u90 Z1414 90),Z2251,(R u123 Z3087 123)⟩,⟨⟨(R u71 Z717 71),Z4075,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1575,Z2401,Z3384⟩,⟨⟨Z961,Z4141,Z961,Z961⟩,Z1799,Z2678,Z3670⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3922,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1178,Z2042,Z2853⟩,⟨⟨Z579,Z4010,Z579,Z579⟩,Z1468,(R (R Z2297 u41 41) u61 61),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z758,Z4091,Z758,Z758⟩,(R Z1613 u64 64),Z2435,Z3465⟩,⟨⟨Z1001,Z4157,Z1001,Z1001⟩,Z1852,Z2703,Z3759⟩⟩⟩,⟨⟨⟨⟨Z35,Z3825,Z35,Z35⟩,(R Z1053 u69 69),Z1905,Z2758⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3953,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1322,(R (R Z2191 u41 41) u59 59),(R u128 Z2902 128)⟩,⟨⟨(R Z630 u69 69),Z4031,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u90 Z1518 90),Z2357,(R u128 Z3308 128)⟩,⟨⟨Z872,Z4112,Z872,Z872⟩,Z1720,(R (R Z2615 u49 49) u59 59),Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1100 70),Z1952,(R Z2801 u114 114)⟩,⟨⟨Z481,Z3975,Z481,Z481⟩,Z1392,Z2231,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u70 Z677 70),Z4063,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1544,Z2382,Z3339⟩,⟨⟨Z925,Z4128,Z925,Z925⟩,Z1763,Z2656,Z3625⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3906,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),(R u71 Z2003 71),Z2823⟩,⟨⟨Z533,Z3996,Z533,Z533⟩,Z1418,Z2261,(R u128 Z3097 128)⟩,⟨⟨(R u71 Z727 71),Z4079,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1584,Z2412,Z3390⟩,⟨⟨Z976,Z4145,Z976,Z976⟩,Z1825,Z2682,Z3718⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3927,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1189,Z2054,Z2858⟩,⟨⟨Z590,Z4014,Z590,Z590⟩,(R (R Z1480 u89 89) u125 125),Z2304,(R u128 Z3247 128)⟩,⟨⟨Z778,(R Z4095 u114 114),Z778,Z778⟩,(R u128 Z1628 128),(R Z2458 u64 64),Z3501⟩,⟨⟨Z1009,Z4161,Z1009,Z1009⟩,(R Z1874 u5 5),(R (R Z2722 u49 49) u61 61),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3829,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1060 6),(R u6 Z1920 6),Z2765⟩,⟨⟨Z451,Z3958,Z451,Z451⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2196 u41 41) u59 59),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u6 Z641 6),Z4036,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1523,Z2361,(R u128 Z3314 128)⟩,⟨⟨(R Z894 u114 114),(R Z4116 u114 114),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1741,(R u123 Z2638 123),Z3595⟩⟩,⟨⟨⟨Z163,Z3880,Z163,Z163⟩,(R u7 Z1113 7),(R u7 Z1971 7),Z2807⟩,⟨⟨Z493,Z3979,Z493,Z493⟩,(R Z1399 u26 26),Z2235,(R u123 Z3050 123)⟩,⟨⟨(R u7 Z688 7),Z4067,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1553,Z2388,Z3353⟩,⟨⟨Z931,Z4132,Z931,Z931⟩,Z1774,Z2660,Z3645⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3912,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1155 71),Z2016,Z2833⟩,⟨⟨Z552,Z4000,Z552,Z552⟩,Z1436,Z2265,(R u128 Z3199 128)⟩,⟨⟨Z735,(R Z4083 u114 114),Z735,Z735⟩,Z1598,Z2420,Z3432⟩,⟨⟨Z980,(R Z4149 u114 114),Z980,Z980⟩,Z1839,Z2692,Z3724⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3934,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1200,Z2062,Z2869⟩,⟨⟨(R Z602 u5 5),Z4019,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1485,(R Z2326 u125 125),(R u128 Z3293 128)⟩,⟨⟨Z789,Z4099,Z789,Z789⟩,(R u1 Z1647 1),(R u128 Z2464 128),Z3515⟩,⟨⟨(R Z1025 u5 5),Z4165,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1883,Z2736,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223197 ok2223197)
