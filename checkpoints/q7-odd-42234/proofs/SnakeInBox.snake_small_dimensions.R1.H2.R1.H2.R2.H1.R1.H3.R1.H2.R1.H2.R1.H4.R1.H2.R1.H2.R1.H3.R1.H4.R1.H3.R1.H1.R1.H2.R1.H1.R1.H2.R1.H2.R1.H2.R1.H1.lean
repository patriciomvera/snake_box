import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3326211) (lf 286725) (lf 286725)) (node (lf 3691372583) (lf 2031761) (lf 3691372583) (lf 3691372583)) (lf 106115691372703) (lf 14698496154)) (node (node (lf 139273) (lf 3522861) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 119859653066816) (lf 11611234469) (lf 11611234469)) (lf 117111747322053) (lf 130307766132933)) (node (node (lf 119307280507029) (lf 3391835) (lf 119307280507029) (lf 119307280507029)) (lf 31339638579221) (lf 6241755211) (lf 13429720636300764741676)) (node (node (lf 14966841503) (lf 12080685108) (lf 14966841503) (lf 14966841503)) (lf 34638710399019) (lf 46734814781461) (lf 9445818464106941382832))) (node (node (node (lf 172037) (lf 3326221) (lf 172037) (lf 172037)) (node (lf 57728185999397) (lf 100066832859176) (lf 57728185999397) (lf 57728185999397)) (lf 96718788228421268019740704) (lf 6376087583)) (node (node (lf 10134659219) (lf 3211577) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 16913170516) (lf 4228243499) (lf 4228243499)) (lf 118210990497987) (lf 7584161893)) (node (node (lf 32437673615379) (lf 3539301) (lf 32437673615379) (lf 32437673615379)) (lf 101167217803412) (lf 5436465227) (lf 139104127590605)) (node (node (lf 123708011454617) (lf 2031749) (lf 123708011454617) (lf 123708011454617)) (lf 103366643761306) (lf 14967054551) (lf 17249018089))) (node (node (node (lf 79790579942186610048679940) (lf 3408153) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 109963242962996) (lf 1400875) (lf 1400875)) (lf 9445602264933595480224) (lf 106390194929471084095471648)) (node (node (lf 99516339626131) (lf 3547567) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 16913268832) (lf 1450033) (lf 1450033)) (lf 119311039013061) (lf 136905372803273)) (node (node (lf 1286173) (lf 3342701) (lf 1286173) (lf 1286173)) (lf 31339772813337) (lf 16040714443) (lf 7449960527)) (node (node (lf 93469629776035) (lf 1753223) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472891) (lf 136903762043081) (lf 140754468831420))) (node (node (node (lf 1679533) (lf 3178789) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 131953610063926) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530236715075) (lf 7181475939)) (node (node (lf 87421443301523) (lf 3375437) (lf 87421443301523) (lf 87421443301523)) (lf 7084346957107568115856) (lf 12175256455500821782594) (lf 13355938164155175485482)) (node (node (lf 2214846491) (lf 3187075) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 123709085556937) (lf 111225344864161882050265136)) (node (node (lf 99517413531813) (lf 12215001142) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244535) (lf 51133398278219) (lf 141304224686305)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 100065759117336) (lf 100617059377319) (lf 100617059377319)) (lf 864796144299327646) (lf 53332555816989)) (node (node (lf 1187977) (lf 3375413) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 131954281152576) (lf 12685025453) (lf 12685025453)) (lf 7822338331541218279556) (lf 129757943210180)) (node (node (lf 119309428007061) (lf 3342685) (lf 119309428007061) (lf 119309428007061)) (lf 31339638464533) (lf 7315529805) (lf 132507057873101)) (node (node (lf 53330676293663) (lf 12885426181) (lf 53330676293663) (lf 53330676293663)) (lf 11584834534455804051498) (lf 102762974726248130400632900) (lf 958515))) (node (node (node (lf 1220741) (lf 3260687) (lf 1220741) (lf 1220741)) (node (lf 97318121824421) (lf 116559507521576) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744829) (lf 123710025162959)) (node (node (lf 1220629) (lf 3440955) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 15705227370) (lf 7449600047) (lf 7449600047)) (lf 1646665) (lf 7584161833)) (node (node (lf 10404368998033204142098) (lf 3457383) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579666835947558) (lf 6375989323) (lf 8855504637150434525356)) (node (node (lf 8265006124671624741008) (lf 1187975) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738222026797) (lf 53332287332425) (lf 16712016057))) (node (node (node (lf 6198790635083801870468) (lf 3195163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827831894059) (lf 128654940913716) (lf 58827831894059) (lf 58827831894059)) (lf 4765294659) (lf 123710025179297)) (node (node (lf 117108525703317) (lf 3227973) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446959) (lf 16913301604) (lf 62126769446959) (lf 62126769446959)) (lf 128107668971721) (lf 1117024664621449416)) (node (node (lf 6241394717) (lf 3441009) (lf 6241394717) (lf 6241394717)) (lf 35737953542185) (lf 8781650092566125297862) (lf 909391)) (node (node (lf 55528894275619) (lf 15301640199) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021037) (lf 136904298930389) (lf 210015311609918))) (node (node (node (lf 385055) (lf 3326245) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 109963645616186) (lf 3288703019) (lf 3288703019)) (lf 55530505183301) (lf 811075)) (node (node (lf 118208171548823) (lf 3211601) (lf 118208171548823) (lf 118208171548823)) (lf 8855301943827363070096) (lf 120410282221763) (lf 1071986469458493610)) (node (node (lf 6375596055) (lf 3383707) (lf 6375596055) (lf 6375596055)) (lf 136902151184565) (lf 8855378520966094717072) (lf 141303419363561)) (node (node (lf 6641602578041397330052) (lf 14228267092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592311) (lf 52232909840411) (lf 141303956250817)))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1335431) (lf 1335431)) (node (lf 819747502366670982) (lf 14362542104) (lf 819747502366670982) (lf 819747502366670982)) (lf 1581121) (lf 53332555767837)) (node (node (lf 1204243) (lf 3506485) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 125357748158536) (lf 15906349229) (lf 15906349229)) (lf 8412670172896167501956) (lf 1062977070777794724)) (node (node (lf 7969822190145161576596) (lf 3440993) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 93091568007182266614972436) (lf 14027432139) (lf 130307900350637)) (node (node (lf 53330676293657) (lf 1753093) (lf 53330676293657) (lf 53330676293657)) (lf 11584834533905444192282) (lf 102762974726246480931749908) (lf 1666395640378834994))) (node (node (node (lf 188423) (lf 3424531) (lf 188423) (lf 188423)) (node (lf 128104447385737) (lf 125355600674856) (lf 128104447385737) (lf 128104447385737)) (lf 106115557171361) (lf 1008928926708908190)) (node (node (lf 46731190542357) (lf 3309885) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040468655) (lf 128657491050586) (lf 16040468655) (lf 16040468655)) (lf 57729796874249) (lf 57731139051561)) (node (node (lf 102814874558611) (lf 3441003) (lf 102814874558611) (lf 102814874558611)) (lf 12819308727) (lf 7449862223) (lf 7584211051)) (node (node (lf 2886000675) (lf 12080701492) (lf 2886000675) (lf 2886000675)) (lf 35738221977645) (lf 1549287205720621080) (lf 141303956054201))) (node (node (node (lf 368669) (lf 3522845) (lf 368669) (lf 368669)) (node (lf 129204361732267) (lf 102266795671606) (lf 129204361732267) (lf 129204361732267)) (lf 6644392003) (lf 141302345375905)) (node (node (lf 7822122132367603810436) (lf 3342663) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446953) (lf 16644964464) (lf 62126769446953) (lf 62126769446953)) (lf 8560262138234951729288) (lf 1117024664621220008)) (node (node (lf 10805813403) (lf 3359091) (lf 10805813403) (lf 10805813403)) (lf 11511025036863824265240) (lf 62128917192783) (lf 131957436268750)) (node (node (lf 88253503491431971867082756) (lf 16107233392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472885) (lf 136903762026649) (lf 2105473))) (node (node (node (lf 1302673) (lf 3457321) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 125356808634426) (lf 3288703013) (lf 3288703013)) (lf 97926681079912863791333380) (lf 1876069)) (node (node (lf 7896026205551422750854) (lf 3375445) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3557187603) (lf 129207314768067) (lf 62129722712165)) (node (node (lf 10805829783) (lf 3506559) (lf 10805829783) (lf 10805829783)) (lf 106115288604825) (lf 5704933443) (lf 141303419347153)) (node (node (lf 1368103) (lf 15033171985) (lf 1368103) (lf 1368103)) (lf 4228341807) (lf 12765570287955624935450) (lf 1157561459784024256)))) (node (node (node (node (lf 1597603) (lf 3195149) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 131951596797976) (lf 26940786663461) (lf 26940786663461)) (lf 96716463925156082222497824) (lf 53332690034719)) (node (node (lf 1812127763) (lf 3424567) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 125358553464916) (lf 3288719399) (lf 3288719399)) (lf 5302198343) (lf 1612349146718289958)) (node (node (lf 1269787) (lf 3375461) (lf 1269787) (lf 1269787)) (lf 103916265447573) (lf 15906513101) (lf 132507057823949)) (node (node (lf 123708011454623) (lf 15704563818) (lf 123708011454623) (lf 123708011454623)) (lf 105015911211163) (lf 14497259668) (lf 2040023))) (node (node (node (lf 1237127) (lf 3277077) (lf 1237127) (lf 1237127)) (node (lf 8560081976655523119240) (lf 16912810024) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197630113) (lf 53332690018385)) (node (node (lf 83418980732527781374738436) (lf 3440961) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226791) (lf 125359358771296) (lf 12819226791) (lf 12819226791)) (lf 128106595147973) (lf 132506789388457)) (node (node (lf 120409073901723) (lf 3178861) (lf 120409073901723) (lf 120409073901723)) (lf 855785096552431766) (lf 14966989007) (lf 7584210991)) (node (node (lf 87650737709102135901454371) (lf 12885426183) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11658630518499183001628) (lf 119311441764505) (lf 140754468831420))) (node (node (node (lf 1286289) (lf 3277089) (lf 1286289) (lf 1286289)) (node (lf 102816082649251) (lf 14362787894) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 1153045214564843680)) (node (node (lf 30238247673875) (lf 3195211) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849705) (lf 58829979623499) (lf 59930565173323)) (node (node (lf 12684894365) (lf 3506547) (lf 12684894365) (lf 12684894365)) (lf 101717107974297) (lf 62128917192777) (lf 1974385)) (node (node (lf 125905424130211) (lf 2064519) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 136903761928345) (lf 70926084087873))) (node (node (node (lf 1433759) (lf 3244331) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 16912957498) (lf 7315234853) (lf 7315234853)) (lf 125907571876035) (lf 107598382910851810972958756)) (node (node (lf 84628054252200188107194376) (lf 3490133) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3959840803) (lf 1053962173398212802) (lf 59930565189677)) (node (node (lf 12819095707) (lf 1187973) (lf 12819095707) (lf 12819095707)) (lf 7084382990303170461848) (lf 1744981) (lf 9445818464107210014928)) (node (node (lf 3154452519) (lf 15704662122) (lf 3154452519) (lf 3154452519)) (lf 106115691405495) (lf 14899962058) (lf 3219847))))) (node (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 2064401) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309487) (lf 122060489179290)) (node (node (lf 270353) (lf 3178801) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 123158187999296) (lf 12684992683) (lf 12684992683)) (lf 125907840344261) (lf 130307766132901)) (node (node (lf 101715631349909) (lf 3440987) (lf 101715631349909) (lf 101715631349909)) (lf 33538661834789) (lf 7315497035) (lf 13429734148748914294828)) (node (node (lf 1318945) (lf 12214255621) (lf 1318945) (lf 1318945)) (lf 33539064422427) (lf 48933972254741) (lf 9445818463007429755056))) (node (node (node (lf 303109) (lf 3162383) (lf 303109) (lf 303109)) (node (lf 89464347826477860678582308) (lf 102265856147496) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 96718788228420168508112928) (lf 123710025195735)) (node (node (lf 10403094675) (lf 3326265) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 14631485530) (lf 7449468971) (lf 7449468971)) (lf 118211393167559) (lf 7047258185)) (node (node (lf 50031738740763) (lf 3359079) (lf 50031738740763) (lf 50031738740763)) (lf 103366241058964) (lf 5436465223) (lf 139104127590573)) (node (node (lf 7084274890716363292816) (lf 2064517) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 104466155389082) (lf 122609976533143) (lf 17249018073))) (node (node (node (lf 79791760533807327459983364) (lf 3424537) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827026571307) (lf 116560312827956) (lf 58827026571307) (lf 58827026571307)) (lf 9445602264933327044768) (lf 106390194929471083827036192)) (node (node (lf 117108525670547) (lf 3391811) (lf 117108525670547) (lf 117108525670547)) (node (lf 26941189365801) (lf 128658162139236) (lf 26941189365801) (lf 26941189365801)) (lf 128107132035269) (lf 136905372803241)) (node (node (lf 2214830107) (lf 3285391) (lf 2214830107) (lf 2214830107)) (lf 35737953558569) (lf 14966972615) (lf 7449960495)) (node (node (lf 1351717) (lf 14630469639) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 119311441666201) (lf 7449862207))) (node (node (node (lf 918828892453732484) (lf 3195173) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 16644489270) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734412128323) (lf 6778806339)) (node (node (lf 100615582834835) (lf 3457357) (lf 100615582834835) (lf 100615582834835)) (lf 8855234388183685070992) (lf 12175328513094859710530) (lf 130307900137643)) (node (node (lf 2080595991) (lf 3219847) (lf 2080595991) (lf 2080595991)) (lf 136901614297241) (lf 132505178579145) (lf 111225898279995991998988336)) (node (node (lf 125905692598437) (lf 12483436602) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244511) (lf 51133398278171) (lf 141304224686273)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 102264782405656) (lf 100617059360931) (lf 100617059360931)) (lf 864796144299262110) (lf 51133398294605)) (node (node (lf 1319057) (lf 3391797) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 16644571200) (lf 15906250925) (lf 15906250925)) (lf 8412634141899923931268) (lf 129757943210148)) (node (node (lf 101715631349897) (lf 3318163) (lf 101715631349897) (lf 101715631349897)) (lf 93089501971846011145191444) (lf 7315497029) (lf 132507057873069)) (node (node (lf 35736342732825) (lf 12885991488) (lf 35736342732825) (lf 35736342732825)) (lf 11584834534455804051482) (lf 102762089264516544363790356) (lf 811091))) (node (node (node (lf 1351813) (lf 3293455) (lf 1351813) (lf 1351813)) (node (lf 128104447402149) (lf 14362673192) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389105) (lf 123710025162911)) (node (node (lf 29138736029715) (lf 3522875) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702699) (lf 16107880560) (lf 11879702699) (lf 11879702699)) (lf 40136939708425) (lf 7047028777)) (node (node (lf 10404369013426501148690) (lf 3539303) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11437260579666835947542) (lf 7449731147) (lf 9298226494919463764140)) (node (node (lf 1335331) (lf 10201653272) (lf 1335331) (lf 1335331)) (lf 35738222026781) (lf 53332287332377) (lf 16711884985))) (node (node (node (lf 7379382255801213173892) (lf 3244315) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831861283) (lf 131953475846196) (lf 58827831861283) (lf 58827831861283)) (lf 5033730115) (lf 141302345490641)) (node (node (lf 117110136316053) (lf 3342661) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416605737) (lf 131957099724906) (lf 35737416605737) (lf 35737416605737)) (lf 8560262142083443769540) (lf 1117024664621449384)) (node (node (lf 4093878293) (lf 3457393) (lf 4093878293) (lf 4093878293)) (lf 35737953542169) (lf 1712209) (lf 909359)) (node (node (lf 29140078370853) (lf 15301927012) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021021) (lf 123709622493337) (lf 1720445433782452286))) (node (node (node (lf 647199) (lf 3227943) (lf 647199) (lf 647199)) (node (lf 3020251173) (lf 116560715481146) (lf 3020251173) (lf 3020251173)) (lf 55531042054213) (lf 811043)) (node (node (lf 118209782161559) (lf 3244369) (lf 118209782161559) (lf 118209782161559)) (lf 3691421747) (lf 129206375243971) (lf 129758144315562)) (node (node (lf 6375858207) (lf 3408255) (lf 6375858207) (lf 6375858207)) (lf 101716973658265) (lf 8855446076609906966672) (lf 132507192074417)) (node (node (lf 8412490009117514285188) (lf 1753105) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4362592303) (lf 50033349713947) (lf 141303956119745)))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 1597575) (lf 1597575)) (node (lf 819750800968704134) (lf 119856968712216) (lf 819750800968704134) (lf 819750800968704134)) (lf 35738356260913) (lf 12839352759550854397980)) (node (node (lf 1543675923) (lf 3522869) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 131954818023496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 7047241767)) (node (node (lf 7969822186296669536392) (lf 3473761) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 93091568025196665124454420) (lf 13758980293) (lf 139104127639757)) (node (node (lf 87045020344130017658339344) (lf 1753221) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105016045559979) (lf 102762974726248130400518164) (lf 7852564565))) (node (node (node (lf 319495) (lf 3178773) (lf 319495) (lf 319495)) (node (lf 101716705222793) (lf 128654135607336) (lf 101716705222793) (lf 101716705222793)) (lf 141300197728441) (lf 1008928926440472734)) (node (node (lf 46732801155093) (lf 3350935) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 131956025983066) (lf 11745452199) (lf 11745452199)) (lf 99135754527527676485877828) (lf 62129453998121)) (node (node (lf 120407060603027) (lf 3457387) (lf 120407060603027) (lf 120407060603027)) (lf 105015642742935) (lf 100949364644900102929465414) (lf 7584211051)) (node (node (lf 3422871587) (lf 12214255623) (lf 3422871587) (lf 3422871587)) (lf 35738221977629) (lf 123709622509781) (lf 1153058409375531192))) (node (node (node (lf 630813) (lf 3522847) (lf 630813) (lf 630813)) (node (lf 102815948431523) (lf 105565330604086) (lf 102815948431523) (lf 102815948431523)) (lf 97322144410151951708749891) (lf 1153045214564909264)) (node (node (lf 7822230220957683957892) (lf 3408201) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91880723694654925561987088) (lf 16913399920) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262142083443769480) (lf 1925227)) (node (node (lf 10537361557) (lf 3391859) (lf 10537361557) (lf 10537361557)) (lf 11511056563710617518104) (lf 53331750395977) (lf 131957436268718)) (node (node (lf 88255274378863047984037892) (lf 2031623) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472877) (lf 136904298930377) (lf 8657969249))) (node (node (node (lf 1302663) (lf 3522857) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 128655343566906) (lf 4094042157) (lf 4094042157)) (lf 97926681115943859833552900) (lf 59930430971941)) (node (node (lf 1253401) (lf 3391829) (lf 1253401) (lf 1253401)) (lf 3959873587) (lf 981897982156300482) (lf 62129722712141)) (node (node (lf 12819112095) (lf 3539327) (lf 12819112095) (lf 12819112095)) (lf 136902151184553) (lf 5704933395) (lf 132507057660081)) (node (node (lf 25841275035683) (lf 15033573472) (lf 25841275035683) (lf 25841275035683)) (lf 4228341791) (lf 12765561280206010400794) (lf 3162371)))) (node (node (node (node (lf 873787397950718084) (lf 3244301) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727112241189) (lf 16644243480) (lf 57727112241189) (lf 57727112241189)) (lf 96718788228421268288241712) (lf 6510338127)) (node (node (lf 3422773267) (lf 3473719) (lf 3422773267) (lf 3422773267)) (node (lf 4228259887) (lf 128657088397396) (lf 4228259887) (lf 4228259887)) (lf 5302181955) (lf 1612345847780524070)) (node (node (lf 32437673631771) (lf 3391845) (lf 32437673631771) (lf 32437673631771)) (lf 103915996881045) (lf 15906480325) (lf 132507057823917)) (node (node (lf 106113677893785) (lf 16107044869) (lf 106113677893785) (lf 106113677893785)) (lf 104466222637226) (lf 118761551593620) (lf 2039991))) (node (node (node (lf 1368199) (lf 3211543) (lf 1368199) (lf 1368199)) (node (lf 8560118005452542083208) (lf 100067638165556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7121298999747529801888) (lf 53332689952801)) (node (node (lf 86321931657363) (lf 3473729) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 128657893703776) (lf 16040452263) (lf 16040452263)) (lf 110514274869385) (lf 136904835899593)) (node (node (lf 120409073868947) (lf 3195245) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 16040730831) (lf 7584211023)) (node (node (lf 11208532131) (lf 12886007872) (lf 11208532131) (lf 11208532131)) (lf 106115557187765) (lf 123709622509769) (lf 17181941948))) (node (node (node (lf 1417361) (lf 3391779) (lf 1417361) (lf 1417361)) (node (lf 129204361715875) (lf 119858981978166) (lf 129204361715875) (lf 129204361715875)) (lf 111063963566275) (lf 9445746397715736690848)) (node (node (lf 30238650343447) (lf 3244363) (lf 30238650343447) (lf 30238650343447)) (lf 106114751766697) (lf 58829174300739) (lf 59930564976683)) (node (node (lf 12684861589) (lf 3539315) (lf 12684861589) (lf 12684861589)) (lf 106115288719529) (lf 101553310987325458780586000) (lf 62129722499121)) (node (node (lf 99517413499043) (lf 10201735192) (lf 99517413499043) (lf 99517413499043)) (lf 7084401006900703232156) (lf 9150593986187843141784) (lf 141304224751857))) (node (node (node (lf 1695903) (lf 3260715) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 109964048269376) (lf 7315365933) (lf 7315365933)) (lf 117111747289283) (lf 107598678058756990325784612)) (node (node (lf 88520954929301) (lf 3539285) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 1679437) (lf 62129722662989)) (node (node (lf 14966579355) (lf 10201636888) (lf 14966579355) (lf 14966579355)) (lf 9150449853405433594008) (lf 48933972369477) (lf 9445818464107210014896)) (node (node (lf 3691323431) (lf 16107044881) (lf 3691323431) (lf 3691323431)) (lf 106115691405487) (lf 122060489179290) (lf 3227907))))) (node (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 92369177608216) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309471) (lf 53332555817045)) (node (node (lf 401425) (lf 3211569) (lf 401425) (lf 401425)) (node (lf 15906218155) (lf 125357211287616) (lf 15906218155) (lf 15906218155)) (lf 125908377215173) (lf 128108474179749)) (node (node (lf 119307817394325) (lf 3490139) (lf 119307817394325) (lf 119307817394325)) (lf 29140480991253) (lf 5436448837) (lf 132507057873125)) (node (node (lf 35736342749209) (lf 12214902838) (lf 35736342749209) (lf 35736342749209)) (lf 34638576050203) (lf 51132995510293) (lf 958563))) (node (node (node (lf 565253) (lf 3211535) (lf 565253) (lf 565253)) (node (lf 89464347826474012186542088) (lf 105564391079976) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691421873) (lf 123710025195727)) (node (node (lf 10403111059) (lf 3359035) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 15034138720) (lf 4228243495) (lf 4228243495)) (lf 927851487757353094) (lf 7047258153)) (node (node (lf 50031738707987) (lf 3408231) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 6376005711) (lf 9298240007368016167116)) (node (node (lf 8264866511433774596240) (lf 139271) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1548349) (lf 999917878962077846) (lf 17249018041))) (node (node (node (lf 79791760605864921497911300) (lf 3522841) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 14362771508) (lf 58827831877675) (lf 58827831877675)) (lf 9445602263833815416992) (lf 106390194929469984315408416)) (node (node (lf 117110136283283) (lf 3424579) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416622121) (lf 131956697071716) (lf 35737416622121) (lf 35737416622121)) (lf 128107668906181) (lf 132506789159081)) (node (node (lf 1946378261) (lf 3375473) (lf 1946378261) (lf 1946378261)) (lf 35737953558553) (lf 16040714439) (lf 7449960527)) (node (node (lf 29139809902627) (lf 15033171975) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665309) (lf 136903762043033) (lf 210015311741022))) (node (node (node (lf 253969) (lf 3227941) (lf 253969) (lf 253969)) (node (lf 1053944578930204834) (lf 16912924726) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042021443) (lf 6778806307)) (node (node (lf 118207768879251) (lf 3490127) (lf 118207768879251) (lf 118207768879251)) (lf 8855301943827497320592) (lf 113813212455107) (lf 130857723322570)) (node (node (lf 6375596059) (lf 3416479) (lf 6375596059) (lf 6375596059)) (lf 106115288703145) (lf 132506252353737) (lf 111225898279995991730552880)) (node (node (lf 125906229469349) (lf 12885426193) (lf 125906229469349) (lf 125906229469349)) (lf 4362592315) (lf 51133398212635) (lf 141304224555201)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 105563317338136) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 864796144030826654) (lf 51133398294557)) (node (node (lf 1450129) (lf 3424565) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 16913006656) (lf 12684992677) (lf 12684992677)) (lf 8412670170696942895236) (lf 127558718357668)) (node (node (lf 6789122479188201341064) (lf 3375457) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93091568025198314593337380) (lf 7315628109) (lf 139104127639781)) (node (node (lf 53328528777241) (lf 13422862408) (lf 53328528777241) (lf 53328528777241)) (lf 11584834534455803985946) (lf 102762974726248130400632852) (lf 811059))) (node (node (node (lf 1613957) (lf 3326223) (lf 1613957) (lf 1613957)) (node (lf 101716705222821) (lf 119858042454056) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744825) (lf 122610245099727)) (node (node (lf 46732801122323) (lf 3178813) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 2031830) (lf 11879702695) (lf 11879702695)) (lf 48933703852103) (lf 62129454227529)) (node (node (lf 87421711769747) (lf 3359083) (lf 87421711769747) (lf 87421711769747)) (lf 11437233557518980268054) (lf 6375989319) (lf 9298240007367613317292)) (node (node (lf 2617548835) (lf 11274616839) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 48933972287513) (lf 141303956185305))) (node (node (node (lf 7379454313395251101828) (lf 3277083) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994520702001000833058) (lf 16644472884) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033746499) (lf 123710025113761)) (node (node (lf 117110136348821) (lf 3211591) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695672361) (lf 16644915306) (lf 62125695672361) (lf 62125695672361)) (lf 7969930299079227113608) (lf 1080992018976014504)) (node (node (lf 6241361941) (lf 3482023) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 53331750412361) (lf 132507192090831)) (node (node (lf 55528894308389) (lf 15704580202) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138605) (lf 136903762026697) (lf 1720445433782452286))) (node (node (node (lf 647215) (lf 3309863) (lf 647215) (lf 647215)) (node (lf 4094009387) (lf 14362820666) (lf 4094009387) (lf 4094009387)) (lf 55531042086981) (lf 7181459523)) (node (node (lf 100615985488019) (lf 3293521) (lf 100615985488019) (lf 100615985488019)) (lf 3959857203) (lf 129207314784459) (lf 130857655943338)) (node (node (lf 86441664369572614550798358) (lf 3441023) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614280873) (lf 8855446076609906933904) (lf 141303419347177)) (node (node (lf 8412526040113556504708) (lf 1753233) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4362592287) (lf 12765570287955625001034) (lf 141303419248833)))) (node (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 125354526933016) (lf 819750800901554310) (lf 819750800901554310)) (lf 35738356162593) (lf 1826911)) (node (node (lf 1812111379) (lf 3359031) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 16644636744) (lf 1433647) (lf 1433647)) (lf 43435608825923) (lf 7449944103)) (node (node (lf 7969822190145161576584) (lf 3490145) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 93091568025198314593222676) (lf 15906480331) (lf 139104127639725)) (node (node (lf 87046200935750735069642768) (lf 15033475168) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105016045559963) (lf 119311307415701) (lf 7852564533))) (node (node (node (lf 581639) (lf 3195157) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 131952670539816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728433) (lf 1843297)) (node (node (lf 46732801187861) (lf 3375425) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226795) (lf 16644784218) (lf 12819226795) (lf 12819226795)) (lf 99135754527527676485877768) (lf 136905372803301)) (node (node (lf 120409073885339) (lf 3506539) (lf 120409073885339) (lf 120409073885339)) (lf 12819292327) (lf 14027448523) (lf 925807)) (node (node (lf 6644097059) (lf 12214919222) (lf 6644097059) (lf 6644097059)) (lf 11658630518499585654812) (lf 119311441764553) (lf 141304224653501))) (node (node (node (lf 630829) (lf 3211553) (lf 630829) (lf 630829)) (node (lf 129204227498147) (lf 109963377180726) (lf 129204227498147) (lf 129204227498147)) (lf 13356277955) (lf 1013431976446263456)) (node (node (lf 1237015) (lf 3424585) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 2064632) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560262142083443753096) (lf 61030211084363)) (node (node (lf 12684861595) (lf 3424627) (lf 12684861595) (lf 12684861595)) (lf 106115288719541) (lf 62127843418185) (lf 131957436039342)) (node (node (lf 95119098552483) (lf 2031751) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472861) (lf 123709622395033) (lf 8657969217))) (node (node (node (lf 1433735) (lf 3162411) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 131953878499386) (lf 7315267629) (lf 7315267629)) (lf 112713432342723) (lf 107598678076773038304280644)) (node (node (lf 18143619768341) (lf 3424597) (lf 18143619768341) (lf 18143619768341)) (lf 3691405347) (lf 1053955576194228418) (lf 62129722712109)) (node (node (lf 14966595743) (lf 1089543) (lf 14966595743) (lf 14966595743)) (lf 136902151184537) (lf 6107586627) (lf 141303419314385)) (node (node (lf 2751782947) (lf 15301640209) (lf 2751782947) (lf 2751782947)) (lf 4228309039) (lf 12765570287405265141786) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 3260685) (lf 1089541) (lf 1089541)) (node (lf 31339370061861) (lf 16912678936) (lf 31339370061861) (lf 31339370061861)) (lf 96718788228421268288241696) (lf 6510338079)) (node (node (lf 5570256915) (lf 3506487) (lf 5570256915) (lf 5570256915)) (node (lf 7449485359) (lf 131955623329876) (lf 7449485359) (lf 7449485359)) (lf 12027628456416746422278) (lf 1612349146315407398)) (node (node (lf 50029859676187) (lf 3424613) (lf 50029859676187) (lf 50029859676187)) (lf 103366442524836) (lf 1062963875027697860) (lf 139104396091597)) (node (node (lf 123705863938201) (lf 16107217008) (lf 123705863938201) (lf 123705863938201)) (lf 104466222637210) (lf 14295793812) (lf 1761463))) (node (node (node (lf 1630343) (lf 3227927) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123400) (lf 102266661453876) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595545776) (lf 106390194929471084095537232)) (node (node (lf 99516071190675) (lf 3506497) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040583343) (lf 131956428636256) (lf 16040583343) (lf 16040583343)) (lf 128107132035271) (lf 136904835899561)) (node (node (lf 837756402579759250) (lf 3244397) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558581) (lf 13893198023) (lf 7584210991)) (node (node (lf 11476967587) (lf 13422878792) (lf 11476967587) (lf 11476967587)) (lf 106115557187757) (lf 136904298930391) (lf 140754468831420))) (node (node (node (lf 1417373) (lf 3457315) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 125356540198966) (lf 129205167055019) (lf 129205167055019)) (lf 1613893) (lf 1153045214162190496)) (node (node (lf 30238650327059) (lf 3293515) (lf 30238650327059) (lf 30238650327059)) (lf 132503030833321) (lf 58829979639883) (lf 13355938164705535475786)) (node (node (lf 846764701413228692) (lf 3252619) (lf 846764701413228692) (lf 846764701413228692)) (lf 106115288719513) (lf 101553901283135817486237712) (lf 111225898279995991999184976)) (node (node (lf 125905692565667) (lf 12080783412) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808193998979228) (lf 1794139) (lf 141304224751841))) (node (node (node (lf 1695919) (lf 3309867) (lf 1695919) (lf 1695919)) (node (lf 90673421238059478307651620) (lf 116561118134336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125907840311491) (lf 107598678076771388835266596)) (node (node (lf 84122774184073) (lf 3227993) (lf 84122774184073) (lf 84122774184073)) (lf 1482805) (lf 5436448843) (lf 62129722662957)) (node (node (lf 12819095703) (lf 11275378728) (lf 12819095703) (lf 12819095703)) (lf 9150449853405433495704) (lf 48933972369429) (lf 8892402629997261095088)) (node (node (lf 3154436131) (lf 16107315312) (lf 3154436131) (lf 3154436131)) (lf 106115691405471) (lf 14899962010) (lf 3260675))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707747) (lf 98966247473176) (lf 100616656707747) (lf 100616656707747)) (lf 864796144299327662) (lf 53332555817037)) (node (node (lf 663569) (lf 3309873) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 128655746220096) (lf 11879686309) (lf 11879686309)) (lf 125908377247941) (lf 130307497435301)) (node (node (lf 119307280490633) (lf 3277149) (lf 119307280490633) (lf 119307280490633)) (lf 33538930286613) (lf 6241787981) (lf 139104396091627)) (node (node (lf 53328528793625) (lf 12483338298) (lf 53328528793625) (lf 53328528793625)) (lf 32439015923739) (lf 64327672045589) (lf 958547))) (node (node (node (lf 1122437) (lf 3244303) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678565896) (lf 109962437656616) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691421857) (lf 123710025195679)) (node (node (lf 84672462880915) (lf 3391803) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449468967) (lf 15302574180) (lf 7449468967) (lf 7449468967)) (lf 963883583311200390) (lf 7584161865)) (node (node (lf 10404224882845128286226) (lf 3424615) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 5302214727) (lf 9298240007368016167084)) (node (node (lf 8265006124671624773776) (lf 1187847) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738222026805) (lf 1777753) (lf 16712016089))) (node (node (node (lf 110512261243017) (lf 3162395) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827026554915) (lf 125356405981236) (lf 58827026554915) (lf 58827026554915)) (lf 1597507) (lf 141302345490649)) (node (node (lf 99516339658901) (lf 3178821) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695688745) (lf 16644866148) (lf 62125695688745) (lf 62125695688745)) (lf 128106595131529) (lf 136904835670185)) (node (node (lf 4093878299) (lf 3408241) (lf 4093878299) (lf 4093878299)) (lf 31339772715033) (lf 16040845519) (lf 7449960495)) (node (node (lf 55528088969251) (lf 15033491552) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021045) (lf 123709622493385) (lf 210015311740990))) (node (node (node (lf 253959) (lf 3309861) (lf 253959) (lf 253959)) (node (lf 1417261) (lf 105565599039546) (lf 1417261) (lf 1417261)) (lf 46734412161093) (lf 876643)) (node (node (lf 100615985504407) (lf 3178833) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827497287824) (lf 120410416455883) (lf 130857723322538)) (node (node (lf 4228112407) (lf 3359103) (lf 4228112407) (lf 4228112407)) (lf 106115288703129) (lf 8265082710607389065360) (lf 111225898279994892218925104)) (node (node (lf 125906229502117) (lf 12886089792) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211759) (lf 52232909905995) (lf 141303956250849)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 783718705347707014) (lf 109961363914776) (lf 783718705347707014) (lf 783718705347707014)) (lf 860289795624386718) (lf 53332555767885)) (node (node (lf 1712273) (lf 3473717) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 14362935368) (lf 15906218149) (lf 15906218149)) (lf 8412670172895966150788) (lf 129757741613220)) (node (node (lf 7969714099905612644488) (lf 3408225) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93091568025198314593337364) (lf 100344827939109294114947140) (lf 130307900350669)) (node (node (lf 53330676293661) (lf 14228168788) (lf 53330676293661) (lf 53330676293661)) (lf 11584825526706189451290) (lf 102762974708232082422267924) (lf 679987))) (node (node (node (lf 73735) (lf 3391763) (lf 73735) (lf 73735)) (node (lf 128104984289445) (lf 123156577386536) (lf 128104984289445) (lf 128104984289445)) (lf 106115691323553) (lf 122610245099679)) (node (node (lf 29139004497941) (lf 3277117) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 2064598) (lf 12819243183) (lf 12819243183)) (lf 44535120437257) (lf 62129454227497)) (node (node (lf 120407194837147) (lf 3391851) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579116744491030) (lf 7449731143) (lf 1957999)) (node (node (lf 2885984291) (lf 11275395112) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 53332287234073) (lf 141303956185273))) (node (node (node (lf 368645) (lf 3490077) (lf 368645) (lf 368645)) (node (lf 10994736874783114616866) (lf 16912908340) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5570617411) (lf 141302345441489)) (node (node (lf 6641530511650192507012) (lf 3227975) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446957) (lf 16913350762) (lf 62126769446957) (lf 62126769446957)) (lf 8560226109437932765320) (lf 1117020815994978472)) (node (node (lf 85837127663781805736280084) (lf 3506545) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953443865) (lf 62127843434569) (lf 132507192090799)) (node (node (lf 55528894341157) (lf 16107044871) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138589) (lf 119311307448473) (lf 210014103650366))) (node (node (node (lf 9961593105864873607174) (lf 3424553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234859) (lf 123157785346106) (lf 7315234859) (lf 7315234859)) (lf 97926090784102505085681668) (lf 7181459491)) (node (node (lf 6715326495144419672198) (lf 3342673) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3557187619) (lf 129207314800843) (lf 1941613)) (node (node (lf 10805829787) (lf 3473791) (lf 10805829787) (lf 10805829787)) (lf 136901614280857) (lf 6107603027) (lf 132507057856721)) (node (node (lf 8412526040113757855876) (lf 14630469649) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228341815) (lf 12765570287955625000986) (lf 1157563659344150720)))) (node (node (node (node (lf 1597587) (lf 3178765) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 128653061865496) (lf 1384489) (lf 1384489)) (lf 35737953509409) (lf 6510338139)) (node (node (lf 3422724115) (lf 3408183) (lf 3422724115) (lf 3422724115)) (node (lf 3288719403) (lf 14363033684) (lf 3288719403) (lf 3288719403)) (lf 4899528771) (lf 1612349146718289990)) (node (node (lf 7969822190145161560200) (lf 3514795) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447589) (lf 14027432133) (lf 139104396091621)) (node (node (lf 106113677910169) (lf 15301910628) (lf 106113677910169) (lf 106113677910169)) (lf 103916399583387) (lf 14497259716) (lf 7852433461))) (node (node (node (lf 1122439) (lf 3227925) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 16644374568) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728417) (lf 53332690051153)) (node (node (lf 83417800140907063963435012) (lf 3408193) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452267) (lf 16913219674) (lf 16040452267) (lf 16040452267)) (lf 99135754527527676485861384) (lf 132506789388489)) (node (node (lf 120407194820755) (lf 3539307) (lf 120407194820755) (lf 120407194820755)) (lf 12819292311) (lf 14027448519) (lf 7584211023)) (node (node (lf 3422904355) (lf 12483354682) (lf 3422904355) (lf 3422904355)) (lf 11658617006051033448476) (lf 136903762043093) (lf 17181941996))) (node (node (node (lf 9887797121271134814212) (lf 3244321) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167038635) (lf 116560447045686) (lf 129205167038635) (lf 129205167038635)) (lf 13624713411) (lf 1153045214564909216)) (node (node (lf 17044108140563) (lf 3162443) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783081) (lf 1663051) (lf 61030211084331)) (node (node (lf 10805813397) (lf 3473779) (lf 10805813397) (lf 10805813397)) (lf 101717107974313) (lf 62128917192781) (lf 131407344681134)) (node (node (lf 99517145063587) (lf 2064391) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 136904298930329) (lf 8657838145))) (node (node (node (lf 1695879) (lf 3195179) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 16644522042) (lf 4094009381) (lf 4094009381)) (lf 117111478853827) (lf 107598678076773038304280612)) (node (node (lf 84628054252200188107210772) (lf 3473749) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3691405331) (lf 1053962173398221003) (lf 59930565189709)) (node (node (lf 10671579287) (lf 1089553) (lf 10671579287) (lf 10671579287)) (lf 136901614182553) (lf 6107586579) (lf 141303419314353)) (node (node (lf 30239724216359) (lf 15302008932) (lf 30239724216359) (lf 30239724216359)) (lf 4228309023) (lf 122610245001371) (lf 3195139)))) (node (node (node (node (lf 73733) (lf 3293453) (lf 73733) (lf 73733)) (node (lf 26940786647049) (lf 98967321215016) (lf 26940786647049) (lf 26940786647049)) (lf 96718788228421268288176160) (lf 6376087631)) (node (node (lf 82814444134824463330082835) (lf 3522871) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3154468903) (lf 16644735060) (lf 3154468903) (lf 3154468903)) (lf 113812943986883) (lf 1908841)) (node (node (lf 50031738724379) (lf 3457381) (lf 50031738724379) (lf 50031738724379)) (lf 103366442524820) (lf 1695823) (lf 139104396091565)) (node (node (lf 123708011454621) (lf 2031621) (lf 123708011454621) (lf 123708011454621)) (lf 855787295844155546) (lf 118761551593620) (lf 16644751542))) (node (node (node (lf 40134926082057) (lf 3277079) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 105565196386356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545760) (lf 106390194929471084095537184)) (node (node (lf 117108257235091) (lf 3522881) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959783715651750) (lf 16644833376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906183) (lf 128108474212521)) (node (node (lf 981871590655615122) (lf 3309933) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813353) (lf 14966972619) (lf 909419)) (node (node (lf 11476983971) (lf 1753095) (lf 11476983971) (lf 11476983971)) (lf 106115557187741) (lf 123709622509721) (lf 16980476092))) (node (node (node (lf 1679517) (lf 3522851) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 128655075131446) (lf 129205167022243) (lf 129205167022243)) (lf 46734143692867) (lf 827491)) (node (node (lf 10256524826167014998022) (lf 3342667) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 132504104607913) (lf 58829979607107) (lf 13355938164705535475754)) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (lf 136902151184567) (lf 114912858317001) (lf 111225898279995991999184944)) (node (node (lf 125906229436579) (lf 12214255633) (lf 125906229436579) (lf 125906229436579)) (lf 1564735) (lf 52233044189211) (lf 141304224751809))) (node (node (node (lf 927837191354318982) (lf 3326251) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 14362869824) (lf 11879686315) (lf 11879686315)) (lf 125908377182403) (lf 107598678076773038304034852)) (node (node (lf 101715094462613) (lf 3359067) (lf 101715094462613) (lf 101715094462613)) (lf 31339638579237) (lf 5167996997) (lf 13429734148749316948012)) (node (node (lf 14966579351) (lf 12080021509) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 51132995625029) (lf 9445818464107209818288)) (node (node (lf 3691307043) (lf 2031633) (lf 3691307043) (lf 3691307043)) (lf 106115691372719) (lf 122060489179290) (lf 3293443))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a62621c73f0f89310612f839a987f18543e24c3d8cee1d7c34c81c3058207c411a41a582de05440d24b6389061a22393c3a30736055440c471b8e362d8a392c72500c21c9a61dc65f0e6a1a62493c95f124e1a6261cc6af17a130de17983ef071530d657087c718670f945294c3180be01743944c2f8f7610262fe85f9052205545888062880f102403c840697e72fcc5704c2d98161f1a615c92712be25b43e34a6f945e2af453782d107ca106a614c05f00c20f6a613c321063a056c0684c25805a1a32611c5190acd23de32f88f698430d0c17983e10651254e4a98790983f07643454b5180762d425e7c5a90ade2f3a60ec28907b5306e17682eb14a130663cb879515312c862358b210cea2c044ab4c1782aa1802411c9611045305622b84f496df1a5c5b78674982700a40ad8b48982300a4016859c981f0bb41864c0d8d4219d247ac95f11e924764af891c9087257c4214c0b981625ba46ac95f11a9227e460889e981724a434b4c0986e210ea603c73113f1278e0e6831086bf023404583df13c60d7c2214c05811e0234397877f0e0e1cfc4fc49e3811a022c4f14c0397ae1f12600c73317e62f225ffc94d129512ce2ac84b297fb1c5c047808d0fb61ad43c14bfb87ca1f1a5fcc6f117ef198433b4827904e01ba48ac91712292fd639a87c497e71d744b3c96712d225125f8c7550dc90d8e045808901d60d8c08a4bef8e62199c34b4bed85d60c325e5c4931795166e054845d0b352fae3ca81cd16452fa6377867497cf16ac5f2c1910c7d2f8e059831097c307ec34c4bdf8b52156431e480583f61e4434c880512a52f763ea83e916e62f6e1948bd992da22664af889897af25b45eac95f124d2cc63c981cd061a2cc45924bd381d60d7408a4bd185a21d7a5e7c46b0b112f36397877c97971cbc34b4bc98e661f125b3c6610de21ccc3e98b670ced2f1e5ae867686bf0d7c4f04bc5874a1efa48fc3e5123d2f0e3cc89ec917f25cc20e880d901a22fa5e0c73f0d2d2efe179832a977b15643ae47678fb215643b349e387be0fbc22083c113c52eee39f869897730f841954bb78dde1efa5dac611176715c42b98aea9763198437b846d0ce92ebe3ed87b68fef258c3fb4bad831e2bd657a806e97570bac1954ba98dc21b7c28184e0974f02bc1874ba58c2a17f240bc81700ad2e8e0e68b24974302cc2c647f588d619d23f9c7f50fe52e7e059830e91ef11ac33a88f70b112e76122824b0bde17b408f812509be136457547cb8faa0f943e548d792c2235a5cdc4570a26123a5c5c7e3171523e61ea88f89733146428b8688972b2e545cbc7210f6d2e5659c87b69727067c32b4b91957216f45534b85970a2e4451386af15212e4635986ad146127ce045808f13da27cc2de865a971f1a845534b85970a2b125c4c7b70e421c8c5c44b8d8d3e00ac016898d0d621a344cb4b8b8f6e1c7c38e8b8980c62e1e1ea87ba970b2a4c3588a3497071a8c3528a269703185c55a4b7f86e2068408a477987a20c7a158c78305621de25bec20504752dee1f487c696f30f043dd4b7795ca1efa5bac3c70f752dce1f487c896e3032c2cc4b6f924624625b6c1e516d71ae43454b6983ca1ae4382868a905b0eec18e480380de200c4164b6796ba1f12403c8070b1523ce4798965121d2d963a487c496bf2d7c4cf4b638e32018a5b0c3d10f7521ce406887296bf1e644c8486f92be21ba5aecb2f123121ae012802310d52d6e242868896931c745a44b598e6a2d5e32f86968cff197c34d46798cf21e1433f4b558f8a2d4e597890c96a30ae403f480791ea1914403891095f72bec4b34b4f89261a5a5a6c88b116d22b645683b4911725944454b4b965e1f1a48dc96512352d2638f8062968f1cfc34e4b458902165a44ac89512d222d2423c961108d2d0e0c0840c8b271f2429887c68b17162c3c38592904b01bc09488251093258c42444e589ca116a5a0c3d106aa10fa438c3c7073920264048870967f1e44444896912a12cf631684ef0c052cee23d859696731c8c0314b37965e222259acae7111120164028924923f185c3e44893901a224a47cc3d300c5202e40588f891ef247c4a688f6966725944794b319602223a597c96912cd2cb60f2831c914b126434b486b8cbe19ea18ac95d10d50c2e18587890629203e40788a496571c343dc48cf92ba233a594c3d10f712c9e426887b928621ea491c96912452c963c9846b0cf52c8e32f8676964315bc3c840f585d6259c4b6880f100e222445a8899061e107407a832a963f0a5c1264b1d8d1a1a2c28d871b00c52c6e33086f10dbd24b64b4892c963319843704b178a2a0a140314b158a2a1802589c5f9162314543db4b0f913624a64a68928961b07fc1008adf95be001a585c3990c052c26054858c960f0e74582c1810bf92c0e09d85fc9603202448f4aff83f60ca257ec6e50a8e17e257dc80f11e12be634786890d7a07a2574c007039e2ba257bc3cb15c9206637386ed05221454031419580ae065440c896310a92bd64128af380ae1fe63fc881895e31cc434c4aef8fea02b43f9c7f3000d2bb605a8aeb800e2ba602b87f312c2205a573c96911292b9638a871300c52b8e1dd839c95c30fbc3e34adf80de1fdc4b1882495bb20940374adb88ae1b9256ccac70d422b4256bc0290146054c09e807100c5) (ReplayFast.packedGroup 6 0x1f141f28a7f18fe326639f8aa8992f11fc22d4c958cce2b0a649c3f307e22bd2648cc8f17922e2c5684c8f9342280463f8acc991b1e6c52c4c8b8f36101a644c12515d5321e4b587c8990b20dc40d489585a22252238c471000e232a641c2ed118532063fd884a98ff1edc3dd83d515c931f641e882698f7260463cc8c312d5315637787b69867001c4684c2585da2ccc44588c30622303c3318665016a02b41d687f3102e2eee307846d0b112e5632f88c296b30f944af8b370f912cc64248adc940b2314271495f874e257a4eccaa50c2e2a8a4eac2f30651150e29c854309a51c9e12f872693a3155c2a88af489831304262877c939b03341e7831e93971c6c03184870d1d271e15b82bb03812706531898114ed1c2612f87090dcd26f638486e492b701f429f86ed12b609824ddc1910c8126de3338bba934726c44d149b587ca0fbc52949b18f92260461949af930229845e48a5e93571cc436e49a982f604f24d1ca6716e629424cac6610ce9261e0158c2493030fbc3e4497d8a8e1d544bcc0790c6525a63b4876d0dc9259655f8a1b0b5e2a52044c6af158d0136044804c92c7258c51083451409258e1a7834314110b8e064859884ff0b8c145827f0dcd258602f813c92b306f44ac495f85da0d240e6830c92bb0f841a1841a92b71b9414286ec92b30a040f4489585e60f841a181fb0652225420d49578fc62de24aac793166123de3c988f692a71f945ca49518d422d6200dc99d003525364c989529287262c4a8493b930a253248bc9a31285242e4ca893a920b268448b49019332242a47fc98d120923f64c0890091db25ec47f48e5932e23f2459c97d11d902364c388e4810325e44594037804e00da03fc2ab01190136013804c8093009c024404b804e012a021c081008501060408040808b02040224043805e010a020c02f0081011601780448027004c03f4011802201fa007c00f00fd006e4e8801a92a7270400d49519376006a4a6c9b50035250e4ec801a9277271c00d491793aa006a485c9cd003524164de801a920326c400d48ff9356006a47ec9cb003523b64d7801a91cb26dc00d48b39352006a03ac075003501ce039801a807b00f400d403b8076006a01bc037003501de03b801a807300e400d40579166015a003c8b3000d228e45988a290ff22cc43f4869916621a2037c90b00dd1ffe48587fe91c7242c47648dd9216237240ec943103920064a188008ffb250c3fe47fb92ba1fea470c95d11f921964ae8864907b257441e483792ba20da40ac95d102923664b1893a918b258c46c487792c621da431c96310c520d64b1883490eb258443a485b92be216a418c95f106120864af8820918725944a9445392ca114a417c965105d027e4b2809e9183259448048a792ca229a429c96910a522ae4b488fe84fb230413e482b918220aa0b6c8c102d9053e460814e91032304455484591822112299c9170a6520a648b882890bf245c482484f929a213a0dcc94d03711e464ad879090bb25643c8485b92aa1e42429c9510f2121464ab87908a672394299450f91c2143a427c8e30a1d114e461845290632314229427d910209f20dcc85d037120be42d81b89057217c0dc416d90a605b20a7c851029d20a6427814e813f20bc04f48219062027a037c82b00dd2076414806e80af208402b481b9036015a400c81d00ad001e40080068fff1ffc00347fd8ffa001a3fdc7fb000d2cc63308b2081eb0d0407a46b18d622cc25b7c65f16dd23de35188f6961b00cc5864b478cce2d1a624c37718a930ee3508c3a97d70ddc6244bb18d4a2faa5c9c7e51725037e3c98bb0806300c406f42d5810a0b520c9c083032502e601080b885a7021416941d1804607420e9c02303a5080e0198202893b00d424e4471804a11c2237c02508dd156e043855a8087007c0214041803e01022aec0870ab9011600f8044816f008405b4c2386d220b2046c08d18f117160478c2286c717141b1456d811e15b2253c03d094d129601e84a4891b00b4246404d806e01322b3c08f0acd15ae047856a8ad3023c2b440cf8052033a068c02901a1034e01480d285c7023417142e1811a0b82173c08d05cd0ba604682e88347022c0d141a9811606a2024c0370091012e01b804a963f09a458f40ef807203ba109c03b0425083601d820c81e300e40784489805a1222172c08d05c907be01581ee834f022c0d342118076084210ac03b0429083e01d820e891f00b4247448b805a122a248c02d092107b601581ec83d700ac0f541e9805607a20d2c08b034931460148c50982b144c60a4b9b805a2e6a63cc27f05c931de0c8834b083931d6023811498e713bc2fc4c718abe1332637c9670f8d31b60cd844498d71dec29d8782926725344994c69808e045a633c6e30c013196186888d92be2232497c965125d05460a8843e98c71c3c37285130d1131860bd839c8e131c24385806298bf095c1cd4823904601ba25ac28504c511ce25a84b7089211ca154c2a9054e0ca262ec3f718b718743e4481f80ae242c40f494b8f1619d2489c94b129a244a3fbc7f7000d1fe616980570ff22212464c95d1191316614d82990651315e1e087b898ab1b1c629c5d90f653146051815301a5313e023810c989b152c24984d29897259c3af4c49808e176408a4c4783e208da622c1ff0cd6)) (q (ReplayFast.packedGroup 6 0x34443db4059869a0cfc02c86150442347c2044059867e0d343db86ef0f8a25b44b7891d17fe087402c822193c2276c1b189ec843b0cfc0e68221043a1d7c4fa89f717fa27f202cc9f50dde2e1c35286770cc2269c5728cb6804f009c02c87b71786347c5c38b8b1a232b946038733135f1e64554499d934e31fa3e1c79b135d0166689802700b20bb44ce86150f86344445487bb19cf0e941c589c9823217f24cecd1300b234444b68c04931711ac33c406593162d245728ce680b307344e48065039a0dfc602861500b226743db405980b2016c1ed87ba933b26742044b2782522c9c1274c078f322aaa602c37f05971e6c4d14065839a272416583f30c3a01924e4c7b7133a27244fb8c050e1a301c4fe499d932e1c3438b89990e6626724e4cb8717122e2c5728ac50e662b0a165c5dd0596185430d89c8859725cc406896b114e25b41658b3099cf2a1c3998a8896631e6c6734027804e18545988d230f8e2b84690835f134e1022691c96d1a2322346884b319a26073459887c715c234841af89f49a431e6c61a4b319a260734013861b0c3a1854176896b114e272468f8b310f760e942fe811906be0e2a598cb8918a527264e483e5166127264b6888d1a1a07342ee87b713922cc64c589e7081127264b9880d074e107420d808305a22cc44e48717139d019e3cd8a52804f344c3e2896d111a27e401380671a21347e3cc899298a71e64553406787e61f144b682ed12d6229c44c81cd00ca1eec1d2838b02c60cac3cd89e10b8101960e281cd12e6203468b806700ca25b444689f91a1a0bb46628971122a25ac4538a8518a61c3438b87bb150e2a241d2866d061e0e2c05681610ff6206c30785570c81314e4b9880d1a2e25ac453896d11320bb43dc879b074a294c1c58163065527e61d681cb181d009e68987c512da223401383ef04360d7c68881cd13eb1e6c2e049a78f36261210dc79b1369009e2ee8d130f8a25b44b588a712e62034165888d1a1a0bb466287bb074a303c187838b039a071405680b30252212c426837507aa009c4d389f70ff61edc336870d13f1009e0e6896d111a34341768cc512de2ffc01389f504361eda013c1cd038625b44468d0d05da33140168977132e200430780270d1d27d64fa87b686eb1e6453f421b8d3e2d245c48b85142a0dd4629402792da223468682ed198a22640e6802704361e6c4ea85c194ba26145c440278dde25c448a896f17fe27d4013802d132e1c5c4c9899d17be1d744c6854b0d76170426a49f58dde2d245c489c913ea2b14163c75f0eba0b1c4e842cb911a34341768cc511320f941d3841b181e0c3c1c58389058a0b2c10c81c5015a04a44ea884b109a21ec127866d0ff61e6c4d9466d8ae219b442d4d1d816631dc5a6830e9a372b9468cc2550dcd345e1d38189083934563508a349a271e645154d11981e343e1d287ba9a1b0bb41d78cfb816a0c3a598c973101a25ac453896d111a0bb41f283a707160e24187841b012a04a414b8b3096cf326c67d8b6715a9342e009800f0075342636f85030dc1340e4248877049e0e3c04a8128992300fc25b4b6796ce2a7a617c6fb0aae1d725b3cc11146e30bc1a48a011516323c2048b89171618545638ad1039a02245b34c2f946e1edc6088d03192218545008c2e9a0f1c3460a4c918f920f945458c1114023242682c1cd0cf1340e3dd83a5182217744b68ca5111a2a2c6078a01171207345634cfb993633ec680c799155d32964b9880d12d6229c4b6888d05da0f941d38ca49213015c484861299f733ec67f48258546209267fc799152d10263dd84090f6d33f657287b899f70dfc67ccbc3182f1eec3db8291182230bc60b870d0e42018c0aa815b0c02167467bc53f182933d6440838a982f1eec3db8291182230bc60b815b00c62c4430080a31351305e1488c110b3216742e6851b0916018c22b8c1699e707ec5ee4a4188d62902678c73315c122064408972984b07346124cef8c22183c5794ced86221e2c2c0867a8db31cd457042c388a225ac4608973173a19bc26c84dd0db21fdc3f9881715ba0eb40e582c304f933ae2288b590cc219943fb800710aa237c0c9864109fa14842714ce98ae215cc3f94cd58c1e3352673ccaf14a533962ac85af0c792e862d58ba099c7337c4618ce18aee1fea600c6f10ab23002665c79915a9166e48d888b0cf6166c18841f383e6208a64dcccb157e326c6658b8099bf19b43a1c575118506e649482ed0cce230c2bb857519ba1a643a188270ff6092c0e281b899bb07e40fa8ade99b316e42cb4c9b9996326c66c8a4c99b7181c66a4cd9946e32bc66bc79d14c533562a9863c99a7070c3484cd1946e329c5684ccf85a2106a666c5970f82121c47c4ccb8f32326a664c1fb136d331e2bb857502462b7a662c02100460c42661c79b15a933063cd8a64997f32845664cbd973a0e2265dc73516aa2f7a65cccaf196f1e6c52f4cb58e1a1eda64dc9d9155a326c5278a3919671e6c6578a64996320344b94caf93020fbc19f81fb1959326e64d8a44995b2f644ea4cab87de2bfa654c4850b2d329e16883490835326e4ec8a2b193625b444c82ed0f3629641f7833f15fd3296187838b18ee10740a1809502c204a405c8837906e212a651c3ef06553286333873f193f230c64ec96b0f89326e4f689930f92) (ReplayFast.packedGroup 6 0x29f4540898913ca26e430b856f0c0a01c44b6896b12e223d442d88c1122a2e8423985ed0bde2f7c26b8125024629ec1618ceb150e2a1438686bb13c61baa038c6171809016e1768a9d1566273c4cd89fb151201c430b856f0c0a0f941d3896b16b2229c4608ac507122e742f682411596135c38686ea80b3177402d896d12d625cc453880d00b220cc1ba421b919a127202cc88d05da2a744e7899b15120f941d383491a2e106c1878c0f07160e244fc82c5012a071402c8d2680b717741768c0717ea18741ba83e5074e0d2416887c708361cf439988b9116e223445389f9061e303c1c58389012a05140e28b26807f160402d803f156e185c659403f8af2160401387df0fb600fc10d896d12d625cc446880d059616dc419c3e5103b0e9c65345b78fbe2a0430b8b308597229c1768ab3139e266c54483e5074e0d2420e841b061e303c1c5838913f2063c1628095038a02e441988750fe6337c127421b8b02086c1f287c90f32276210dc0270b021f7c1bf8a810c2e0b2a038cab3123e2a22032c3e50f9100fe01385810fb61f7c079806512e620346a789e71512012439a8973101a353c5408617151227941a6896d111a27e45d382ed198a01c453d85af0d6600fa038c973101a353c4b5834d05da1734038869f0d762072038c973101a353c544896f17fe25b448e821b00e21bbc2db481d950a073432f859a80e31d742a584d508ba121403845b792e620346a7834d12da22345ad8a85039a2f14607421b95121abc542848509aa1a2426885190a6e15aa032c34d0fb61f7c10d82ed0f921f1c2c986170c3a270c4f78a8115660e9c6a78d4b0e7a22e440e888d109a2e9c18780ab0251016e2c08d01198217742c0857905da009c3ef87db00b61f1c4b6896f194a223444c8bff1512336c0328a0d0ba21664054879b14a60cfc1948311061e08641d28bb70ebd01c66828a8480cb0bb41bf80650b6e29fa032c34d01e616642cb80710152269c188830f0c0207341d2853f150a341c3df405b804e16043ef85dd0af20bb41bf872f174a1e6c02d896d194a22344f38a0d14a6174419f85990152032418780651789016e60887c90c2a34b42fc85fd0b32165c2898457134e032405f8ad7027a016c03d80731a3630525d2c0270b021f6c3ef8ba51a7f1cd45444ba58bba15e46528d4b0f9204645d24cc1804e16041f78cc10fbe086a66dc6b30d5e29ec5428b818b9a32a2412cb810bf1160651b8581104932ae3478c9192b21baa4f1c9590d152096412896d146e226417683631956298a464c5570c7911ce3048d3e807f0d342bc8971122a25b446a888d007e156466d8c9110361174464859d08e602a44f14d4f87ca35361d38c76994b0d246524825904a2afa6a0c5550de61d7269fc11f0bdd209601388251a812e060bd860090b3064c40e88588a0f190c283863e934f054c05180ce904b2094176802706fe185430b8a3715aa2ad42fe8119134e1f1c5c08d3f1a970bb41d38c770716352645388b69703185c55a8aad0c2a21ec50d833f0b7201c44448ae715fd2dde3ae876504ea0b4a038cc110b2e16642fe85f90152054c051813d08ae144c187807b00e20e945bb84f4904b2afc0138825170235026a3c6051569351638687be972b21dc1274825804e0dfc1b189c1146e209454f834d15aa298c1f78ae117fa34fa412ca9f0c3618742ee8ad514c60fbc19f8ae1104a0e9c5ca8a8a9a871c343474ba785da0ebc5d34bfd85da2ff269ecd3d071135063e287c907ca2b5469fca8b0fc627f269ec2410dcd34ee1f983f115b9328e1798ca29a7314442b349dd8322107247ec9dd001e004c00888fc934b138c46f8057134a001a69bc65f0d4a19ea69ac011116534ce00889049a631e6c3cc8a58990b321405c4d2f8a9a190a696c5b70ba22842695c47f0b2d34a605a83129a4f0bb4686830f015a04a2692c573015a1632013c0271a47339c5264d2185f61fca524c6611491347639a8a4a9a231c5c3db4ce78f322912013c027196f2afc3cc8aa4804f009c5b34cad99de2e8464dc5710ae61fda63ec73503f632b43e34b679a022b52013cb67004e326a612c04304492ff61d38d1c80cf214c48c8676804f009c51b8067004e160619f887a80cf009c0338a370b02269e1f7887a8b0327d44fb82ed0b02269c3e38b95940226845c589fd8e6a2b424d3c96d12d62234188857d172916064fb89fd0f921f1c30d861d13ea16044478b010f6e1bbc5d84581955a27fc4e982ed062202b40598581112e269c66b42a7853a0a9c111458193ea27fc4e9899f1236160461249fd93ea27fc4e9899f05da25b44b5891d111a309418885818f16160462a867c93ef07344fac9a114022e2456347bd99ce1ef2231c3a502320e2a033c02700ce2a2a110c57108c61622033c5dd004e28dc110861d0c360f9403387c710f60bb41d38d1d104b0bb44e989ff104a2224573880f0656269c04c838a904b0bb4686830f015a274c4ff89a7104a225a4d3c32b055231f4018487b86c6298a412c8a7071620941c443638f3a2ab2110c5dd00ce1f2410ec3e51515019e545896d111a27e468682ed198a25cc406896b114e0f941d38d1708360e2c1c48c0f061e0b140d780ad0252274c02cc84b109a1fec43d866d049d009e6898027067e0d241a68067170e01641108d1f1716))) (q (q (ReplayFast.packedGroup 6 0x277e44f879093b7305c3dd89b38f6e0f241e5851b00c526be09a860088ab115425349a18aca19724cec2850741265e1ce83a305060f724c9c39d05060e8a0b7c16f0ca9263e14f81b1049912d61ce83a1056a12d24c6c1e50d15261e35786610e6619d44c2cc391307246c4a340298f2a19844fc802892f71e3418649778faa1f2c4b38c3892eb05d40d1495382b61662237c4ff08dd223e3c98b2090bb27e433a48298cca0bbc42d47c383922ba2358c367105903be0bb80ee8cc705ac56e40ab81560bc418745c18d7e011c26845bd8cce2bc22cfc6830d0a147229cc011002600e21f9c56f0bdd0d7e3118408869b1f843dd42cb835e09ac127427d84d6074a016c11f10510076016801d1a250596405885c809b068432b402b86962e7a00ec02d05da279400e802b02ca275c5018ad3151a0f941d3834900990596176827d02ca175c2e485bd14fe2a5c50883a706920d345a682ca869b0f94559427d82ca16f455541658fba18541bf86570f6e1eec0ac808b85220f6a015c02b15a61e6c53283ef067e31f2015c7eb0c2a0bb431a8c070056175c2e485bd0ba6022c5c289f31722284454b8993039a0d340598c7f06222aa44478b010051022e01585bd0fd627b2015c02b02ca25b448e808b18a606e6357802882cb1fac3cd816515c21ccc045c7eb011626bc68f8c7e82cb185404589850f6e1eec329851911f100ae3f5879b011619c4015833f0b8100ae015896d113234c41f789e280571fac3cd808b0ce200ac3998ae10b810076016801d0372059210ec6570cba14e42b441b996620d244fe416595120f941d383490f9225b44b9888d11322034607841b043227540b2401d805a27946038cb3043a06e45c2801d0f8625b448e801d0f3632e42cf8029839a2fe200ec21d0fd60bb41af896d111a007413e8c7e803b2234176898d132e073400e85d70b9225ec4c7834d17c500760e6897712ea0074446891d0f3600a44c28b95164a0cfc331435f8fd61f244c0835f133906e63f582ed0d621f0c4b6888d037209f604585d70b92276c4f48d0f059506e64b78bff12da223410e87eb05da0dfc0dc8b89182e00ac3dd87b7171a263c39983a50dde0b2c3ae897b0a9606842eb865c837325b45ea897312de25ac358821d17fe229c176879b12a61ccc13e8caf0d52328433389b703ea26cc52a898313be296c1618ce303f235040dc881b198e0fcc1d7838a8d631fac65a421d8fd6174c045821d0f36167c0e686af0d6231fc5fa865f12da247433b86f112a732bc52f46b1995e26122cfccaf14b908763f585d301161aec4c38b8712a505963cd8a60805b00b451b408f96ba2f22016c02d13e20bb455b404d82ca2aca016c21d13de2b4456a804d05da279401686151342280454a86b3155a023c2cf8a9f13ea2b1c0e68a81159a1ccc3308b250d6224644968b2f16360e043e34a819402268463f49f9960221422cfc5b30b3e2e4c32b86530b32165c0d080cf0a2e005c24549f7810e02143b243f187e2266639e87c68b3f16cc6668b9304ff1c8459c402b805626645c4408f869a0cfc50d827f14c500b654a86b313ea2b1c0e68c8f179219843788bc680572cac386802b005a1a3a014c029005a167c4c7408b8116023c32e46638cc619944fc427f834216fc5e9421d843a27bc17689e504fe185456889a114022b5455689f7158e02240e68409156a2a0454f856f18fe2b3433086f100cd2a062dd8c8f1502194c39986f11236152c5d2c9470eb927de55685bb172628044d0895293db264c4f68b889383199c461427f93de2b4456a82ed13ca0dfc4fb89a11402286c0d085d504fe25b448e8aad15022a7c1558ab50ade216c5d28b2b197d0aae311865684ff28044d087c90f8a2f244e083df0e5e2b341ae843f08860f5440c82ab04fd27d633889f4980b156c5fec05711dd0eb62fa85ed024a047c3058aea84fb0eb40e582cd048a1bd413e4ba58cbe2b1a577c2ed075e34a24fcc2ed13f234341888aef102d2e5623686fb1a092cae59583d512a527de4f2834d05da1cd43e2896d123a22345568a81153e02cc4fb831095032a042c08c8f158e022422e866115af1bc433a49ef85da27944f789f1156f2b5c55b8ad095af27c45688a8b13fb0f945598cb10f9127c61a48a8a843b08744fe87c712e620344f84ab7843a274c4ff8a8b13e20e9c0b2c8b9116e22d444688a7165e27e4607838b02ca0e22559c3a7199d2a062dd8ca894df02cc2c749fb8b8e32a24f8ca8b074e33424f7c7e515a927960138ce713c9279e1a78191084127960138a4c93c707ec4ea41f58cd607d434c49dd8b2e274622b89cf8a26122a4e2c9a70b39270e1f289dc9373205440d499b8aae142c3ae4833831e053431f45818b6a165a01fc5b90b31009e0138581007e20cc5604989911a0c3a419ca2f13e22714176837f0fbe1f6c5418abd07ca0e9c1a48a6f117222dc45a888d114e2cbc4fc8c0f07160e243e481658b261f1c0e2816505462b743998b948b6f144c30042cb869a2e7a161c7490932302c5b24071810e274202dc34b17f90166089811502ae069a01fc5811a261604013803f1a020bb43ef87db00b2016c03883e5074e0d24168841b117222dc45a888d114e2cbc1878c0f13f20e2c3e487c70b2605140e281650c2e1cf439989c313de340c56e407185da) (ReplayFast.packedGroup 6 0x20d441d4d179402345c3db4dc994021f7c6134dc783f61aac34d4dab82ee36aa6e2c1811b8705e42fe4dc1826a0e826dfc6c518fd36f64c78875102d36ee0c086589b730ddc6344d398a6a34e26dbc2410dbd36be2358dae9b6b0fbc6d9c8c312d61f3a6d8c73f185536be3518b6e9b5b28f41798a3a97730cf45dc4dab814a04f2259c6ad08d616a42594da98d461a8454945399402003c29c4da78cbe369a606c65f1819369e34b86a51a29369607280d3022d2bb62b881c915d9368e29a85110ad523ce2d5819111e62e8207bc0b3069603da0d4c1a70352055c02381129b43056c1ee4d9f94020044009800f122d36762538d5989a2134c28b848e9aa3011c11f4c7f808e08f215dc2bb140231fa6a7c7931a9d2ce63548b38803b085c00e4b598f2a2d624c3c6f1130d009e17e802693e71be44f941b98f2a06e23a9ca0102a6018a3a8c75100fa1d4a1d6c56f0759166e3ca859a9a9f1ab46ac47c380461f0a4c3c7d5130d349617e801c99bb00cc66e494b8f26252a4e1c7d71385016e3cb805a90b3020c42c4be38cc235425cac79717c5072e1a481ca90531e5441446af8d5e2e524f9c79513e534363eb8d4e97431e5c5d04cd58b5233524adc54712b52f063338bc08feb19843fa4d038e7e1f1a043c7951a0500de043803695e31e5c692495f8f2e3432237c79512bd0d6e1ad8af08897112c2374081837a0202077c0a501dd250e5008011001e004c4a14d9b817e029a5a8ca0116a131fe0088c7e9b3307a43474845908a23ea6cbc4850b392e7e00a81df173d2fb619e8bec975b06245d64d958fbe1eda6c9c015019d36460598341061d363e23f859c9b1b07941b2831c9b170fa46854d89837a07aa1dbc3c70f7d002e00583b6969f2d3c266494b9666246c4a54d87802a034a5dfc3e1177d36161b585cf019631a24a5c94b0b11360e175832c8ccb19940d686769b03005c0674d7f97ae1f326bec27504f6108a6bdc50d0a1219126bcc27305a934be30d8d2e9aef197c34c4d7583de07026b9c79513c935c637e881698570fa432f86a503f630ac34c4d6f8e6631bc61c4d6d847e08f40dd81ec9ad71f5c30b8b7297871f6c6634a01978628024edc2c913b535a64b687c48a4b1494298875c9acf070c5914d6589e217e26b1c2750835358609d83a097fb2ff42ae4d5f91d215723fac7930d5a1fd26aec6a71779356e09d86009ab31564235875d130619d26abc117022a0284078445589a6115426a4d5587aa2b926a9c3c70735354637886dc939f2b6c4e7495d87c20bcc4ae8d499a920e226a5c25f0dd534a6190831d02b634a21e2c31d07870f0c1e280629a5b0c8418e868b0d1a056c28d8d298522018a14dc29b1331349e1b6836f0091347e42f89708feb1bc43fa4ce18aea338268dc7bb0f6e0f2c5a44d1795ca0f643dd4d0f8f0a1bcc26c86dc93c31674343832292f72474446897b0cf524ee4f08011001e004c49d49fd93fa17f2685c2eb067a0ca267ec18f0c2218fa675c15b019d25ee3c2897a93b70b3c57a40098012276a4d9c0091365278e00489e28a73002429c427f801209fa65ec00919f90d7e004835e881300242044c7f8012342a4e5c0091395309e0048c7e8e130024384472780121c9a03ac00900e926f600489bc80e700240394039801200e203bc00900ed00ee004803a807b002401e471b80121c6a5cfc009184d2d260048b48971300245c448f9801223e25c5c00917152c5e0048b16963b002458e4af980122be2031c00900c52066004881895cb00245724af780122bda485c0b30322340c67580f9195a23fe409804491db146c24548bb8a2613ca459c28905c91ec60aa813c8ecf229c4608cbc8cc71f843db408d96c21f7c48240818502098201bc5250cc5006e482800900761e6c49d808115ca0f64383801b0e261c5438686ef00e601d401b8b9f081a250c17287d507d21d9c18f831d02a607ac3dd8871047a1f74046869f0d8e242c47f87350ab22fca3b3c00907b2006c472803d006e01dc1b7836d11da22cc0f582d10d5e0c8c066848f0f761f743d8890b0ad613344f388ff11762ffc3b34b9f87b22e7c4824d07885a21c2682c0091a091f0e23684650f850a9e2b0851c83f307e415386989a0b1f9463f4d0383920bbc1884cfb86b60ce2675c3b1039e0c2a671cadd0c1a2bca07bc19101ed336e1528cda99bf06cc0d6830c99b70a6420d4cd185ee15cc4614ccf8c8a14942ae475b8eb6108a666c3c70645331e38387b6998315643b241cb8762072c1864cbf87620c3465cc271083532ce12e83a2995f168c26649b993720102653c86503a53296296869698fb25343cc890498a70af42064c178f2e0ecc67d4c118e661f1a605c7dd0f752fe61e08b9e97ef1d144114bf587ee036c1954bd38c2e1f242f783df001b04641ce400b900222ba004c00d0016002468f8904973f1f7c3dd4b918f3225325c6c44b09c100a63578028970f0f041cd4b8587760e6a59cc7310cce20121f1c3e31a2d2cc63778bc49657072464d4b218fca1eea578c20907fe0ce21cfc6e3073d2bae12e86e695d30fa41944ab799d221840e84ab385a22572540c7070dc923ce479863e94b711b42328aea93fb14fc30049f982ea069a4fac5b30b3127ce0e78bf693df0dbc4f4c0cb063d1cae02f805d0e55278e1eb83d900c5)) (q (ReplayFast.packedGroup 6 0x38e64b6891d1cce2b224c3c48d0922005c4b042e78986145c24840cf819e37140088e55130e397417349878d0a396a173ce55019e261c6e280111c420e543df8c150bf2185409a837f08060fec15782b5057a00641ef845d1c7239b417387d11cd639be56987d515190b9e64a869f05ce1b0c5648acf15a6293c3e486f10f2a38f2736c0190f4239ac2a486cd0902018c0ed82929cd71b043bf8517091538e672a8e391c4139560678dc500220ad45a88e550d0a070272ace5d00f2261c00c80151c4204f4729805f1c9e122a4c3c0cf003239544c386851cb6004409c81810bf63054276825f09121b9c35b87549cb70ae46bac2590381261e72a80cf003211742478b9b091a01846a585f9030200445a8825907f6396c36386c1130e0edc6ba498795422b245678a3915a6261c5464e69992a295c3e4896d123a399e33a8acf0de22b4a72dc18100220fec12c8b5115aa0edc0e081ef0d8a2ab431186010fe20e543e04ac38f7e0e543004a5794622b0c52e8d0317ae3322514ca9b14ae29f454c8a9d14521ccc6154e55819e396c3428e55182a397400881811cba370c0084e6593ca29da731c7b715a9397e3e387351555397615e82b50dcd395672a8e5f03023972730c01d1499397e2fd812f1cbb00445a882b50381396e00c848f1736017c72a4e598d8e2b52550cac90f262a8272ace551caf06040bc85fa9cab005409e86009ae72b246b98a4e9ca7054c09e4e5198062b3a727c4c50b313936089811502ae034a725c6670d31286653a8a8914962af402d8a189c93199c54d4e3f91f21efa1ccc3550639033e067807d00f6103c3cd80cf00fa01ec2058ad5066b1efc21487b6819f01f406789fd073238fc34286b9066938fe06780191c7e1b0424585130bf218b44fe83951c8f1efc5574e4587f2308e61182e69bdf32546f78e438e7e2b32717cc03159937be3e3896d123a19ec56340cf80fa38bc4fe8399019e35fe3428a038d7a084a067c9fd072a1efc06789d78c5a2aba2a4c36d1bdd10be1b6831c819f38bc2a489fd072a1efc09a839906fe006400a845d0bf2139c24580630f32131426386c70b32033c0ed842b8f360b9e56489d7140628e45328a4f02cf0bac0b340cf80fa01ec14982e7085610bc1fc8c231aae033a2a4ce2f00fa00642a486bb0d0a1af424485131afd39066018aca9aff18041cc82138f36084c0e045499c5e00642478b9b091a018428b84b90d8e35fc2a44c958cbe32526bfc3df0c020e6472081ef076e1e6c5698ac9147229940fd8d7e9c8301f419ac1c1066a084a2a4cd4b0ea2152271fce3913f938f65ae86749c5f38bc3128ad51c771efc3db83c10fe138be7178ad49c730e5471bc7bf15a938d618e832306d60342719c3b715a938c65528a970b562842717ce2f09ce3782717c5ff072a1efa716c3cb00c530b60078c2c9c57018c27689bc9b830f0c6e04e2982ee02940784225839a0d241124e278d6e2d6a712c5170cb9388e16b83ff08852bb65928af10b162bb42c44e2193fa30543004e1f8f761edc386827f02aa056c70ec9fd0c0230542ce4e1b8b1238662b78aa29c2f11d4267851108b5385603183cd1bf5384e2dc8b70864b078419249b9831e06444dc4c89823e32224c2c1b90de22612708c6051741383e10483389bd70b5c11a43ad88be0eb21a6c7b71bd60d32706c8651035382e6db839a9c13004c007801112990116411881100890b9611e823b050e0b92703c0631c0b121c2cb4e0389461692700c74f05b21df26ffcb550c8137f6142839a97ef1d1c5fb4dfb818e0c7a6fcc3c7076e0c7c0638b48879b0f3c1e680629bef17f42fc813509da018a6fac41b169a0c3262fc3c918bd25d632e89750ca5279e3ec89e69be707643464c038e7e300c4db4df18de22aa24f3c2d113cd37be0eb831c9bdb1eec3db8deb8e3a278a6f4c6ef1779379e02484cc84b7096c0084de584fe1efa6f1c3a102f204fa1dfc3bf077a018a6f0c7bf1bbf0f2c6eec3c900c5376e3dd87b7079609fa6ecc4d915e9375e3f08d1a9ac709ec6b14cb984ee32e26eac96b1ba7229c61b4d5584a60e6a6a3c74d0e9e003a69acd47157d28065008d549a4f280469343c594020f1268dca011a3534b65008d2c9a0b28046824009940200224d9ca011365278e50089e284ff280413f4cbd940232f21afca0106bd10265008408939728044e54c279402309a384ca010e111c9e5008726937b28044de401194020042007ca01001d004e50080128e37280438d4c139402304a5a4ca0116912e265008b8891f3280447c4b8b94022e2a58bca01162d2c765008b1c80932804024404b9402012a031ca0100c52066500881895cb28045724af794022bda699c5710ae62c32694c7070dd1318640d811b104d02ae1a580aa985b28040098d3297fb28040f2898d0d1a146c6944ae787d22a22456c7850e6a1a9c61643c394020f0a297c0c706ce0c7a209c63d10662ff2196ca0115ca1b9a111ca01002634d20fcc18118c1059e19f81fb0d4a197c3ca81cd0cf62464490892315ce21cc4498d770d360ca419681f904460c34188852f02ce09cc209814b104622b26e8c5990b3a171c2454d7f8c2a189456087d31afd373e3e68dcd97ae35da6bfc7351afe30ea6e5c7d507d21f3200dca01001e004c00d42618dd61b9415b8260906b) (ReplayFast.packedGroup 6 0x1b1402f85131d0218044fc88250f7e2e2c30a81191352029466383a51852351c11587d10dd2090453b89b5136222041c64dad821e1b3c2628ad5198e2e2c3df87691b5a12042cc89e302b60f6c141832c9d1f2b1c3ca8a4c9cc3299c1f48a509b5b2e6c3724c1b91020e22107c25b0dcd04de0978137041e018a4fcc5f91d221802107cd1900e505ee60d8dac821f2b543318ad51cf23a3c2628e93091e01845cd860100be26a400a82650d8a131c067810f04221e7c0bd862d1cf61edc3b48e60821f3a4c5cd8601091e017c4d480a3002a05ec6d586150f3a18cc03e820f06720cec3db8b8b0f7e1f444fc83a5021e29dc55f8a8b1436019465889c29d2738842cc8e9182f6394a747cad51cf2185406789d10916180402f87bf171604644d48dab0f6e0e9461480a30fa208ac4d1896b114e29dc746cc3714c508ae3678357081608ac19c4e798bf239e45cd4e8b97ae1f3a744cabf143616ac54f4e8787de298a742ca7907de2992741c4c50986194a740c9d10bf139fe53c83e5151939f653983e5150d39ee007813c9cf317e4734807b182939863bb82be9cb7396c72bc7351cad396e3e3896f17fe1d945554e578e7e2b2a6e1c6b50d82122a639c6b90d8a122a56dce5d04ae1b9c37584ef0ea92af60be853895072b3451b8ad11cb6298a4e7c7df17111dae3b58abd0faa2a0a3b5c7d30fae2a222dbcad10fa62afa1acc323063a0d64068440b86ae0c821c9ca9f0726322a03ac1c100e90e4e3cb8a4c86630d6419042e195821f5c54640cf819e0b84198840b0d0a39741c985b708fe37143b58ccb122d1dae72e8b031bee17f403b8257072a1b9c149876b0ea90e4e6a283c907960e4c031895b8a261baa2dbc2e10816397419880cf0b6e0604665895b08f2245a4adc5b703020b8472e848d12b516de19882e1019e35942b3cb03122d102e19885670816371419885b71cc2332c17080cf1cf637144e8895b8dca151c6cf45b79b8a0cc417080cf1aca2c0c2fe807500ee0e543df8d9e88170cc417080cf1736395c6ad85f908161b942a38013122e1bac1c987be88170af456d807486630b841988e5d139e3714243840b0662273c23f80cf1b8a0b8472e85b712b6003c48b45b79cba17f42db813d02aa1efc48b49cf85c20cc472e80cf139e06044ad80130852120c6cf840b9c7e102a4e7c2e1066239740678d6508521aec6e189050b6f31cc0074429891a16dc24443319b8a398419887bf0f6e10a420543319cc2033c17083311b8a39a473c800f13fa151c7298e4f139d39e606782e10662371473c8e7b88ee245a73cc9d10c0204f402e8260939f273c3724e698bf217f44e88e531c9d398672e82e0884f1fac2134a1d86762b1c53b8a8b149a01943ca82ed131326244b643319736395c1988a1d12b617e250ecb9b12c218022dbc06104c10cc615e86e485c30cc417085678f7e0e541e483cb0b6e018a170c0cf05c20cc42b3847f1c4204ec48b4567819e0b843428331143a159c56a86bb091a356c48b801313ae308a72dce551c8b2f5c6814c239606308c2fc4a1d80fa0ad41578c151ab6180403a8395026a11f450e4ccb801e14fc6ad43359ab62412198c331066a2d9a645ca771cc228da246c51308ae1222203c3cd06450cc62b382e10d0a0f7c203840b00fa3054246861519161edc3df86010fa20e9408c8e530f420cc419087c912d6229c661ca77149a0bb41c54a1d8526018a4c3c05b143912362b3848d0815159e03d8c151cad0ffe17683a707150b860678dc50ace388409d83950f7e308c2fc82e107f6261c55742e185c2159c0678e210276308c2fc83950f7e3714661840d18a601f4157807508ee0ffc55747ef8e7e1f3a1ffc62307fe1e643f7877f0d91308e60a845700ed159e1708dc518461efc71087b71ca610a42cc84c513a217e4323840b0ace101a611c2e11b8a330c207848d19962b542e48c2299973714661840f00fa332c3194c239c42394c2cc4ac395921e5452749878c5a367a2b3c07d130d123603e8c150bf110961b5831e87ff130c28b856685c30ffc5cd8ac3084a0ffc5cd8e57019e0f7c22e869f15aa0b8473486151986103424680130c4a399c72d448d86fe1174247848d00c21b1c0f58c22892316a455242e1819e0ffc2128ad506fe2e6c72b82e708ba1b04361848d0922004c03085f90a8e07ac3d0877f1c8a0b82734cb9b0bf139560fd85bc884b0ffc5cd83df057a0fec15786010bf20e543df842495af298c19e8a8a884b0b9c22e8aa10c2a1094737869f192a3952212c77f0f422b521ffcb9b1cae0b9c22e83ff1cf2102c73489610bf218542a384251b2a0f7c34f8a9f192a2b5c73bc7d10f6d10963f18e77084a1f0273ccb9b1cae39a44b089d70bf139a65cd860092c3004c0078961091d0ffe1ff83351cd1109e213865c9cef1f8c3bf4e69880e1e6c73447b18f621efa734c07917360ffc3db87d10bf2101c30a82af057a01f417383df08ba1a7c7348a9f192a2b5e73687c912da24745638acd15ae2b4273ac1551b5539b63c98ac69cd31dfc3f089878f3a18ca1ffc079173618044c385f90c2a0f7c22e869f154239b464583ff15aa1b1c7348e739cce39c63118aae9ca7028c7294c8b99162b52736c079130e1b0456a4e6b814a03bc72981169ccf2b4c3e98ac09cb732545508e558f92)))) (q (q (q (ReplayFast.packedGroup 6 0x111c34f8c95041613ec23a847b0d9e085c71b83c11d4a004c14a8dd7133e274c4ff8acd158e2a5454f8a4d15162afc39f87930b52300c3e2896d12d625c448e8915164a27cc67e81c910360c543fd8cd10405082e03a84570c0204d41058ad4842711f4105cddd0f7d023e5668ac715a2023c4ca40cf8f92033c5e48ae683df35d453140cf950e2dcc52f40a5904a096c74d801280eb029410580750fa21edc0f78b030bf23aa42898dc31cce033c7418c23182a2744129807d1afd033e05285131b86033c7378917077a31020f7c0750fa21edc73980a50416117471980750fa21edc35a86c306fe10aa03ac20b014a01d42b381ef0bf217f46118ea9182a0e5c146807d14063a04363821283df082c73d80a50ace01d467b86011c660cd41cb861508ba1a7c0f787271586325472b8e390f891c9e30a869f0d0a07040f88e5083df01d40528e330416159c19a8cf70c020e5c09a88250d6a1b0c6e180610a2e0f740f7872700fa084a393c7e90efd159e03a80a5019e1efc2b38c231aaa3aa22b3ccf7104a0cd41cd825913ae004219accf7066901d610580a50ace1c9c58185f90bfa37dc7508139051a144c6e184ef00e91c9e1058e7b0ace033c0528ccb066a1ddc06780a51c66144c2fb8b9b13a20efc26287268eef033c052820b1c661aec4bd848d0a2617dc1df87a70e4f254c4cb4567814a033c62087bf0ace033c0528c411c5e0cd66ad89168417082c05280cf0e4e1ddc19a4ccb9a9617dc74e4335841602940678c410e4e029406783348eef25ec289897b0bee3a741d1825704ba018c0ad89050eee332a19ac3351c5f17dc1ce497b8c020e5c375477782fe029a393c20b014a37dc12b85fd027217e427780cf07362c0c14689050e4e271c008420b9cc6082c75180a5019e3a7c67b8601104a2b544bd87bf13660e5c3b487771c5e0044752c62d155938be10282be92f72b540528e9f19ee180409a8e2f1c661a7c36787bf0c2a11741d283c90782018c2408a4d159a28dc5638c19039a27c439f897a9d3f029475180cf1d49398e3e88e6284172b543df80cf014a38bc7518ea519ee20943008ad50ea21b2c1cb8e3b0c4a188c008879f040a3a7c1054eab9cae1f12752cea51d5138be052869f0d0a3a8c75586b715aa1edc3df87d107920f2c4e58ea9091a18041cb81c103e218547174eab814a3a8c3428ad51c761efc1e48ea90c4a188c313820b0f3d3aa62fc85fd0a263a9e09a80629d4b094c1cd83c915a93a8e0528c2319ee0cd2750c0a51bee35a61e487be98972f243998c4a92f725ec6b44e9f845e0afa573cae714c13a7612f83a29c6738cc05283b71a01295e52e8a8507d2295a6bac3e915150426191810906391dfe0088d75138e0ab43bf420b8022082c6ba4db1945629fc5548db114b13a6609c86270bf53a5e3998a609aeb35d400840779a9601dc743c6e51d361d52719ce33014925e603e89789d0b27e42cc4e7d95922b4c51c8a8d14ca34fe39a8c2a814b34fc0528e7b8f421eda73ac17b14f22b4c51c8a4f14ca3a140fd873515c20cfc5ed4e6993f2388460a8e0f80f6394a03ac075122d383674d825b17e134fe68080a499f727e41904491951e124454b4c2186460c741b780d095fb203440e439383f6308215dccb117f5029615d80a515aa1edc3df8393074a1f4453b8acd0e7e33ec2438e2113c623e408c8a4d15160bb457e4cfb959a1cfc53b869f091a33ec35c8b8b146e2a2c5568bfb12da2f546648cd699f729dc1d28ad1155a18042fc81190c2a1e745e48dd514c52bf61f28cf517f510a631185f88577029456a87b70f7e0e4c57e86b90852121c12d88f9094a1fc415d8aac998b019469f87c495fb1edc3df8393074a1f4434286d117161da44b486e70a261234120828313c6272c0aa85fd0c2a29dc5268a8b07ca0bb460d806487271f4424286bf09061adc4f18392950733245eb8ae0943b172c5b8497f8f921cfc73e496194ee3a1c541425b89de2bf203ac25b00e912261ab831c8577188c2d982ba8853123424484290dca1bac74d805f002a3a7403d8754924f188c15dc5fd1cea169203ac6e7057601d43aa44c38eca09d43ae448f825e018a132ccc512fd05460aa8150834b10f42208371034905be70681d0827b0bcc53140a595aa029409e807b104a305427689d10f7e23e426284c30f6e1fc4313816f0bf904f656a80a504ca249c09e87bf0f6e39a468283a50fa2191c30a86250b3202a44fc815b09da274403189e3098e0a2414682830d960cb415d8a1d046904f6132848f1736017c03086011d2e04f2493c26515aa0294364892709021edc71f87f08143028401c492797363a642fc426595aa02940678e7904ca18943118c150c02249c247896100be01843658dab0f6e1efc3f2879f07b60d5c70749279d26191c3db426595aa39e430a80a5019e1a7c36486cb098a3a4c2478b9b00be0184300813d1b5600541328e7b192a1edc3e887f10f3e249c67d4e7b8ea2325430a862d1cf61edc3df87d10fe210d415f892783e2395c3e2892712d93a7609e825b0a8e17fa74dc6e5056e1baa53ac73514c2260453a4e99891e2e6c02f80610c0226a474bc01504c13a5610281c09b5b01e43aa425184a21b9a6a3c1e1063931ce56b8a4c8457150460a410f8c4e189400840a5819e043c56a8dad18e6) (ReplayFast.packedGroup 6 0x1efc5458c290f6e16741f283ff0ed21f840ad8119157e018c4de8d0d1a32241450d80a11b351bfe3ca891d08d62c9437f86749bfb1c1c03a869b1a2e1dd472046ff84f2274c4cf82ed0392216c6748939155a1bfc3118cd5157d09461288b2b8e0e01d44eb8e410eea1eda4ebc7071bc107560b3813715aa1c1c0ea8a7704a225ac45385fd0bf20464276869b198e29343f18a8b07ca0ffa128ca7700ca16120eac1d51bed04de56a86150e0e35942fe85f909da13bc6638769026e275c61689050266094403146419236230c595867a83ab0b743838641079207526e0ca6d05da29126bac8d11bf92f2e6ba84e095db11ac48d8b3315d92d662c58589016a2eca0eac2571ac2075448249d793ae00443a7820e937b13c422d8bcb137907560ea82550525280e02084b6913b0dc40d084448dd3056432c46cf89da352a33fc1cb09da1baa320c4f113ae280c30141cb9b82018a0b3cad502ce1c1c03b8a37158e072c2c2cb8b1515072e566873f0395160e3f18c56882723a4320416795aa2e2c03b8167159a1cfc5638a371516072e615887a82cf2b5403a8a3700ee2b1c3678e650cfe059c5c587bf0d362a2c2ce8a4d02b62d6403183c914ed059e56a8b8b00ee1b3c56a867f00ea399451b8ac71516059c53b8b590d3629320b3c0770d9e2b5433f80751cca12a43ac837f0d3629340e58dd7157e059c71681810806275c61641cb95aa01dc36780751cca1a6c526837f0cfe12a43ac8e51157e059c3748e2c82cf28dc4f88ac7039a2a2c1058a9f13fe267c53181ef02ce07ec1758c2b1a1611b43a48897113a222c48a8311039616142c184128cff01d45568581158e2a7c1058b8b0c2a394455680751c9e2afc30e861b146e27fc4e984a90d3e2a2c73d8a7719ae197c0fd839318560bcc44b889b0e96230c49488270ae219fc467849c9cf737dc1e482571ac224146208d190dd20e8409c8c529617124c4cb46e9880a100c61684ef0e9a2c2c3744e7387f60ff46164e71880a100c616464195ba15740c486409c9f13c45754d7f9afe03347274035878600d2042c083010a1082111c00f0445399e29186969ccb1c1c2768e638ac61472716c03518be38b234dc9e30f7d00d61ce839b026a095c0314033806a00cc34d4e518fc2331a720c4ed0a3938e62e3859697d31a7c22e8be900e936261408d889c6733bc0c78644869b1f841a64e2f8a522e326fec52d089e127257ec0b507660c2a4b0c5650b76194a01ec4a10079192e4b08d4480ef2b5403b81218fa22e241098dfd085501de56a8d550c9601dc090870d0d1e2b4439a8afd03b2078c13084ed1a8a1edc71f80630fe2055456185fc95fb1c3451b8afd1c5e256437584ed1c7d2bf653b8ad10e1a2a2c3df8bfb07ca25844b98afd149938be1e88d4492c30a3438681df13c613b4130412186c6192c72b807715aa355434f8ad114ee25845668a6307de085c35f866715c22a54556896d12d625bc44c8bd5114e24bc5ff89970d3231146a084970932048471786ef17e61b742ac84d708522afa717c1e50d1d04861008a7713fe274c4cf8a4d17722a2c5c487e5157e15643b284c305a6220c44288230fe62bcc09083af19852ee617983ff1772058c04c8b0c80ef2b5403b827f079604d4325870d1cae1bbc566866707420e7412083df0dbe340c70ac93312dd192e56a8d550e2e01dc3258e150d1e079c0ef82611a8a13b44f14e1595aa1c5c03b8b8b0d7229dc51b8a8b159a2ab41f28d0312da22641c98cd68c972b546fe871700ee2e2c35c8d550c96399453b8a8b149a2b3455f8aad07ca1e5c39f87c7153e25cc2cb85b9101a343450d464b8e2e1a3c32587b69bfb1c5c3314ddd8c4616ec2d24dc38a4a14b44a48bd5178135fe066859c9aeb231469d4d558d0201d2665c7c90f8a1cd457343bd877a37f22cfc92f0db901de03a8ad50b3e1a3c1db87b70c96332c6aa8d450796018c2768d5b00ed35561468d448c971ae43b489590dcd167e6ba8ad500ea1a3c32581d903c61edc71d87bf0796018c2cf890516062b0e3118aac8c972b3456a80750d1e35d43a8869f0da238ec51b83b712b229343db87bf0fca0f2c1e482e9151627c403181e9161e15840dd8a630a3a139c6aa8405080600422cfcac309d2192c2cf4d7595aa0edc5c586b90d3e2b3451b8a8b149a27c443d8b0f83f633241758b0f15d135561d182bf02720042665c4f108b61b942a28e8695d7128422d4ac38bfa17e409a84e900c5132632c84c90cad29a61b38e1494071d3c57549d789de1d3437249a9873a0e8415a8262932f2f045664603802604e4301416793a627fc51b8167158d25fe5158aa914b207ec7254953878630823f4c03d007216923d8ca3514c207ec72047a79832290c3c98a468eef29a45138a55072629ea0b3c16714c5082e7368a9e80eb01d422b820b1cf61ddc2fc477f8ba22dc2393cc950e4d1dde738807508ae2094105877700fa1e64319477793ae004a393c91d0cea2a9a0a8c1511351082e03a84570bf201d422b801704162b5430088250f61159e597897f0f89082e56a8e77041510ae56887d51515084e54587d7157d082e56a807508ae029430081350426082c22e8615066a2a7c736869f011f2b345638ad10de2023a19ac7bf08f63772105c07508ae180409a8ad504260edc05288250c2a)) (q (ReplayFast.packedGroup 6 0xdc41558ad10e6a141456689270c2a2ab42e185f909ae368c5f18931123a2f5406049278de23aac6018c4b12da07c4160891d1ace08d2436c2b3037e0852282c5051559219e0bf86328fff320c64e450580ee04dc36586c915aa0b2c1558371008e170c2828077026e1b242e186cb15aa0b2c1b880470ffe1efa282c71315ca066c08b81150192054c59e85048fff0f0447c83d509da18044fc8dab022514162b586010bfa2e6c65742ab86e2011c3f281a10baa2dfc26482ab0c4a189c6ab8e230a710b2e03b81370d920b2c2e18aac859704dc56882cb159a1bc472b80770d921b2c02382311a060d86556879d03dd08c634f82308597006c56a8077026e1b2c10b86c90da62b445458505074a0d843f8809d15ee1eda04ec7350cbe29344e9899f14ee0f941768bfb12da25ac4468bd510b6229c61d8951089e330c1c4809d03620a7c3ff886d10fa080c1658bec86c31cd4023869f0baa219c37787b515ca2bdc0ce815b14ee197408b854b06c22fcc53148678e6a01d46ee8ddf14ee2fec4b68bd512a2124c4938aac8a0b04dc5458ad50a0a1fc43dd4505826e2b4439a80770d921b2c0238ad50d3e175471b86ef15ca1c542828a7717f608c64b6896f123a2f545ff82308a0b04d46fb86250c4e30b412e83a084631d742a580c18d3e197c39a8be9169d006e56a8077026e1b2c34f801b07a20d943df8e6506ca0f4418e836503ae03043bc401b987a286c09b8ad115aa0bf403b86cb042e1a7c2ee801b0a0a0d5c11887f10f761edc1e389e307b214547278cfa846301dc09b86cb0bba1a7c10b82fd15a230f450d801b0a0a0d5c56a8acd0de22a2c39a865f04620f1c53b8bfb12da25ac48e892f0cee1b740e184d719f508c603b81370d9608c42444505959a1bc454587350cbe298c0f783451a0625b44b5896f12e624745ea892f17fe203433a8677132e311436e875d0a0a32e429181d1171a23744334231826e01dc56a87bf18621eec5688acd0de21b24365869f03c208c458580630c8e37be28a85f880372a2c09b8ad10e6a197c56a80770d921b2c68b87f11bfa006c53b8bfb12da24745f48def155930f609b8ad500ee1b2c34f836b187a0f4471687bf1ccb30c418e8e4f8dde197c0e181e10cee018c48c8515165e3aac30a85f8987b01dc09b86c90d96011c1b58ad10e6a197c56a869f1516393c56686f11cca0f1c53b8bfb12da25bc48e8bd517fe30f2732cad1159a1bc4023836b0f761efc3f88c310baa0c74585c65f0386078433b80631232158428d892316161332727cd170fe239046fe40c187a21efc3898ae50e2a319c06089f909e20232633c13518ce072a716c3d10971006e02f869b00ba38b40e58df7056a097c3128627003537f657280751bfa1efa720c5d506d6031c0ce8c689bfb345c4f187b51bbb158472044b98f7e10940638ae481df287471c84b91bba1e740774def8b76188c2fe84291c9e13b44f1869b0e2a2b943a981330646075c3f44deb83c2018a6f3c54b0eb908161028dea8383097c0e04dbd8ac2194a0d2c3c107f606941ce4d9b98261eda690c7e30f8211140cd8b488edf173c5b8467f83d606f433f476d8f761db43df4137826e2b543b78b8b1a410946128867a9a432b0c109476f95aa2e2c6908ad5026e1f4410987b70dd31dbc3748b489a432b5467681369a330bac32f81cd067e3324320892499db1f443dd4bb5856a0e72595c2ed10a52bb626b85fa937b1eec66387b71692304c0aa8e1c8c9319240d08de68f7b24b448c46419236222c67688c28b0b0054068416786ca078411a413795aa04dc3208167155a1ef42c285a11d251ef668d876d00ea16162d0859682cf2b543208137159a059c36280770bfa17e4204811913a21db43df83a50f7a29dc556858512d6229c3ce8e8c8f7b17f42ce8597076e269c37fc5b91559190609b8acd0e7e059c3628a9500ee2b1c4ff89d3133e325456a82170d3e17741058a9f08d6190430a8c4318060b0c4b6896b123a23d45ea892f01be2c944ca8997035a1bbc37c8497155a188c55f85a90dfe1ef453b46ff93fe274c4cf837f076e29345ac8611102e21d446b81d48c831a7c03b81670d8a2b5409b8a95158e2a7c235820b159a27fc4e9899f192a085c37f8a770c822afc2d4858512da25ac48e8bd501be2c944ca8997136e06b437c84970f7b09440e88ab710c2348446145858b0a29da320ca95153e11ac56689ff13a6267c3f0834d149a0bb42c2896d12d624745ea88a70c8226544cb86ef093234ec3de45858e7e2fec2c246ff8d3e01dc0b386c515aa04dc54a8ac7153e11ac1058acd0e7e27fc4e9899f192a0dfc4de8abf0b521bfc6218c0312da25ac48e88f5125e037c5928995035a1bbc37c83b7149a17e45ac84d70c2236f437046ff953e2a5455f85a9158e11ac1058acd0e7e27fc4e9899f192a085c556861b0c3a17f42fc813509ae2d241db8a4d15da340c6f7896d12d6073c5ea892f0dfe26dc3708cef053e2b72576c3df0f3a07bc3f183c105be06924decdd715a91bfe2358c951a0637bc4b6896b123a23d45ea80df0b1226dc57681ad156d094617681c915da2ed446141d5931e2ea209bcad502ce1b143ac80770d3e1b4c3838075026e2b1c54a865f03aa2cac53b825112da25ac4b8897317aa229c48a880d1bfa293437f8a9f1716) (ReplayFast.packedGroup 6 0x16e5368a97154a29fc02d8a109433291c50f8c39147d1ba650c8a9c80b71f6402d44c9803626ac26486e90fba1eec3db827f02aa17f2374c9ab003613243cc86b5939e1ad43b586bd0dd229b44f28a450f2e2a5a374c7a10bfd1b3672b876b167a25b461a8a6c8bff1eec5cb89e28993006c4d58b0b0d9a1f743dd87b70dd20a445898c2907b61ca40aa81590bfe196427784c90ad12c4e3dd8b1311f11b3600d87990d992b9e1d380f495731dac54e8ae714311b3658589ab00361a7c36686c70d862aac5538dad0ed60942366cb0b0d9a32bc55c4d6599623432521c7d30eb236543ef8c270dde325472b8d4e84a3197c52184910e6a29fc54b8aa5148a359454786fd0df611ac536899113d626fc5fd896d12d624741284dad8eb236543ef8c270dde395c6b2ca971aca1f4c5524d658cbe2a3c6a78aa495731d645388a47157230643e98d24995f290c55287d313ca29b2366c01b0d9a1b0455546cd803626ac3668b278fb61022521c7950f26290a585c9ab00361a7c6d68b271aca32bc3638b0b1aff085c65682fd19f635fa6b2c01b13562c2c6b24dad8fba1eec3db8def13c535fe553876b1afd36ae6b282fd1a2e37243e88aa71aff29b46b3c7350cbe30d44b6891d17aa00cc54b86990f2621ac5478793123a11ac5928a590cea09e40d682f3156e216a6b2ccad155535863ee8408995f006c4d58cad0d9a2c9c6038cfb1ac21dac3cc8cae9ac31f742e987bb1b7a278a67dc7df16c132e64b6891d164532be53f8a2b154e34fc52c4cad8fb637b264ec2d11be901363f585d700992ee61f08bb8987f07241f84b358232374a237cb3508dd30f615c821498671cd45694be98e6a2b125a7c07b1b592cf65ea897e964f1e6c00d4b178b92165a585c7990035029600780a4807706ec01d49ab9a02006a4cbc33f149924163df827f0d0624124c4ca8914c20e4c51a494b950e297c1c98a32920b054c191440b83ca102a47fcaa715562f8c3988aaa91cb35142fe828d0d97055403143f18836107414b8161164d0e7e0f0848886bf135c152c667135504560b9817d022904de16d843a81df0e4c53140a58022004c472408f89e2029203bc0e5007100de4948bff0e7235dc14c875e8037006c3e88ad5026e2b443e98abf06be2ab200dc077158e2b5403b801b041604dc36582170d921a7c2ee879515a2293439a8037157e023c56686f101821fc420883d10f7e30c4077896d12d625bc5ea892f17fe265c5f18b1b185e1d7c3ae8521089a0a5c13482d30463241427040ef959a310c6818615155a0f7c2fc8581162e354c73c40c18f761edc1e389e30a36145404ec9f90b39023e68b87f107a21efc6bf8ae4806f006c03b820b026e1b2456a8795149a171c2cc8e39019a37f471080ef1559006e03b8ac700ee04dc36486cb042e1a7c00d80c115a2293450d809d159a1bc404782a50d3e01dc09b86cb0d9212a4568801b149a030450d809d011e2b343788217151608c455f819106961bc44ff89d3133e02cc2d580371886312c4b6896b059e210c28280f919de23fa165cc330939023e04e80c1003601dc09b86c9059604dc568809d159a1bc439a801b149a01dc36582170d3e177454f839f08220fc40478c031886312c236896d12d625bc14c891d125e2ffc4f98be30eba0b4c2908b8d120b237444343f195aa0e7c3f2861508110e7e060813700ee02741f88c3115a22b3439a86c90d3e0e7c55648bf917e340a1cfca8b08520e7c26b8a7717c638545fd43f1826e2b4404e8acd0de2030450d801b149a2b5403b86c90d96085c34f807507e22414152c41104622afc37889ff13a6267c01b8c031886312c4b68299123a23d44f9866505a632b44424037957e1bc439a89ff13a6267c30a85f909ae2f8c4988933125e247447a8bd512de251c59189f318761f1c3ae81c9054a32b401b49058d3e01dc09b86c915aa0304568801b149a027403a83f1161514162d5834b12362ccc445894b16462e8457887c30f1e305a1f8cacd0de21cd432f89d3133e38e454f85050fca1f0447c83c10ac2147453b84d705da2f8c4988933125e247442d866d12de251c591857307e21f143e3875d03921fdc01b4505943638e454f80b30e6a2a2c1a5850514ee0bb41d3898917f514165668735155a188c1cf84c7826a17f21cfc6f10852188c2dd84d70bfa2f8c09c892f0346251c6f38654813b04dc56880c11436006c5268ad500ee1b2c10b86c90d3e141455f8b4f0dde2b9404e8a01073e08c654f8aad0e6a16d42c08599098e269c1188c3f0bf90e7e0a086ef0e6a197c4ff89d3073e29dc59e85710ae62fa448c8b2f0f8a18546b2890497d3197c5f4490593fe274c4cf86150c3618742fc85fd09de04bc0998c2d120a0a540d58ade967b0bb43ff8c8310a6251c478875d0c6e2e821cfc135155a2cf43008e73073d02763698a4d15a21fc45458af7013a29da57bcaf70f752fa659187c30ce92d3e5a78ad5026e38dc47c8b9389da38325a7c505026e2b54585c7f10f6d141609b8ad100362b5403b86cb042e1b242828ae50e2a2ab43698a4d0c4616ec6fb8b9314ee2a2c04ec3a70139141656a813715a2006c03b86cb042e1b2403a8ddd0da61efc68283a51bbe027454542cb8b8e166471c89a71c410aae12b8d6081832b5403b81370d921b2c34f80470596))) (q (q (ReplayFast.packedGroup 6 0x1f7416582b10e1a2aa2158cbe9150a2b143e587d512da34944468c4902fd0a1e724870d153108b62e987e70d821ecc2b282b10f061a2c0088287045a07a20a8ca6d0992020431286150bba0bb455787dd0f6e1eec3778291082e273c6e48b8b11f230646f784fb0a36146454b815113d626fc5478aab154e2e3c64c8aa90fea11ac657891910ba113c24c8b2f125a1f3c5e588fe82a318942e9865d084e10c43d986c70c921804253801702a1105e3ee87b70f760a441d282fd18520f6c0ac815b082e2a5c24885678ad219742eb82ed14fe2aac508873500562cdc3e54491952e1e5c1768aab14fe1cd43ea87cb1a4a25b4382888d005628421bcc7b30f360de220bc7dd0f760bf43db829107b605643778dfd0e0e306454b82cb14fe2a3c5538c9907ca11ac35187cf0e4e25b2165c5d313410ac63f386c10aca0ac20bfca8500562852040c4c902fe0204130c251155d020653689790cce197c3c282fd04c21dac4be89e5154e2aa455786bd0e1a29ec04086e684c3199c32f878504c237f45e18c9484c30bf454b82e113ca1b0c16581751592098456742cb85c2261a128c9cf1b9232520bfc4c90c2a05fc1288a6d132226fc54b8aa515561cd43e987970f8a1ffc4b6896f0ae615c448e8bd517fe2abc4e78d95154e2e3c3778a43187625443ae86650a460b2a128cb8b155d05fe53685670ed613242b38a970f2e0bb430a82fd155e2794374817509222a3c55589eb132226fc5528a7f0d4e156439a8ddd198a252c12883a707ca1ad44b6896f12e215c455c888d17aa2ffc48a8aa91cb61a646a084c319fa190c20b8cdf10c905d62ec80470d8e150c319817f02ea2faa4a5ca9d19891ba617e894b0dd117161a58a088acf29b46de84c9152e1e5c30a82fd12f227943618ac1155e1f6c3cd8c49136a2f0c2b38a7f116a1edc3dd83a716920554300853f0eae17143c082c108360cf452c4ac1930e1f6c3cd87bb13460e944b9880d1c51261e4c38ac09bfb1f6c6884daf8a3215aa6d5c2db03c62c226c8c7971b2135be49988509acf120c03148658f2e205c40d87f310ca02b418783130692074a6b0c797016a18442c64d518dfa073c591490b8f2e242a68cc7971a31319e3788d6e9373020c4dc452f879e14ba5cbc6a91ca92d663f28b21172e23e2485c34b12150b1e4fb82c6961f1e5c5ac46418f2a19024d5cc6700c519363c489aa834b0b5c0d246498c9a192201bc6a1006d2ade1a48b0e8047008c55b417782ee39aa66dce930b2d26e600f89b8995f1e4c6d7401d85fa00720fec66b03f900ae3cb802a97771e4c5dd40f78b5603da577c79715dd059e16d8166990715bc7084a078822281a27fc4ff1c5d2ece1aa8778971b13fc5c648bb88ae22ea593caf3102e2b740fe87f296130dc46a84a7b8e1a1a2a52ac1890c7d07f639c81fd0d31272639c8cdb0d311326556805b9a0235843cc8b271a02016c6e489c909922ae4584879b1b921dac5558a6d0e6a0bf461a896d17aa29543538dab154e197c5f08a5894ab1cd452a8a7b152230ac6d48d6696131dac6ee8aaa84a336a41284ab98e1a1a24657868a9393016c5938d010992272444084590992340402d89c9110237245938aab0f3629b4544c76b0e6a30d44b6896f12e62f545ff880d152e26444f589bf14fe2a9452c8b8f154e38a41798c45185e1e4c32f83a907562ecc42d49c99a02016c59384c90d9a340402d8dc91571252e5448a7e91031c34325868a8d9b116438686890d16120c472405b8f321e6c02d440987ca2fec44083fe80b72c9c2648d0108121f443ef805b1392395c5558b090d9a29b461a896d12d62264497894a8d9b2c242648d01164e10243ef87dd1392320c0f28a270d99320e2fc848d0d19252e1b785f917fa135c4a582a50dde2d8c34d4b098992340459384090fbe1f7402d89c915562c2422cc5d90bf2368c22c49c994da10243e88b271a021f7c72b8c3512d6229c4da8a7f148a27241ff405b8f32016a623c7971905016e3cd8a6d188e340420487dd0fbe1f4459389b51cbe25cc4068aab14fe2a94508805b1c52279c1d28a2b03ca10ba623c7990f3634042048dfd0fbe1f4459384c91cae29b471180610d360a3c1458aab154e30d44b68bd51b6230ec1b68c469c472c9c68084090fbe395c3ee87d1186a25cc4068e23074a38a653f8aa514b228441a289c29c472c9c68087bf1bde17e26fec7991a0210243ee87df15732c9c3cd8ab914da26d402d4def8a2a1ca2584cdef0d422c226f7cd7f0d99379e0f3868a9bbb2e3c1288aa695130f9402d46e995120f943744409881234026e9c6f11a9d2c9e5938d009b7b29fc3eb8aa480b7016c5224a93908e04a2513ca270d561a9c51a4a2795261aa45134db99a5a079411f823b05ae08526d6c24b175134b60ef8d2c8e0b17646dc426184c21c12585c5d7161532460f2836d1a591c1638286890d1612346484b0b86ee1eca503cb0b068a281a130c7050d121a2c24681e303b20982657c48d167b3a6c04086ea8a7b174c58944d58bf217f45cd8e290ba6011c5f5865109a911665cd84cb08b214f42534b138fce15943294b0b867a0d045064b098d4e2a4254ecc8312d50346051815301a126ae3c78b09063d261e5468e7f130d1eb63558a308993006c4d584c919f21eb42cc85fd0b2e054c03a8ae51cd1) (ReplayFast.packedGroup 6 0xafc1088019094e132c34f8085021e088c53e893b1509088e3ea86ae821f294c3ea8a60810b0214514400f8086020400780a5930a2aba007c79b13560204021800f1cde39f402186c7008e2c2c1bb82e509aa043c10a400f8fba175c31c8c490c4a189c47e8011001e029411186a5082d26162e987dd0f760f2c6ef856112e901ce31380728103010c040805a8f5b2e0c3d68a9092a70e5c3004943873a0e6c09a813b1b12308249dca25147e2a1c68c8a5292030a3c4a944178446250c009893b156e24020f6c28f03d90f761ee839a855f0abc3c040818102010c6eb8aae8103010c4c2805b8102105c02d4985808626143f58b79155d26164c28615139e1e6c4d58aa7143225b44dc80ce94332a5c48e8aa915561fd454749cf808626b455749b995561f5453f49ad8fba18e24d5c043155e26863ee8dda8ca7194c344851500c5261e1758d90930b010c2eb8aae92f3395c3e346538d1a0a3c34446039cae2dea039c60302722c0c74e80728c0701e403d86028baf1f743dd87b716f20f2c6ef8519162219643298e990bae068a4bbc0470926145a4a6cbd517c1252e3528d1892170d045ca486f842a08f2104c209047921ae5da83a0908307b413047ff8d4227dc3c9886b185e197c2ac81f517be16a42358b25098612dc32182990c2208644dc87f88a2f134c26885170ad51f2e5428a5d072628c23e1ca67144629c46158a508f6329d44d88e610f99010e3cc80428eb7395c067896d17aa369a38cc6ef0f6a382a33fce451781021672b863b0d9e19fc374863b1cae1b3c0428c2b1a291c3e3788c38810b18ec72b86cf0f263254067896b0e1e33444b9880d07d202144b78bff12da223448e87b10de2286461c8677132a0bac60b89ad0f851c3e6158a328dd30cf41a18a1e8d9f28ec52f8a5314c2261451046cd867a2eaa357ca4b146a2adc565467f944a2a1c0fd8c0287bb0a441ee463995ee1eda021c04302a218de5fc8aae885f11f4344418d97b61f1a0b2c1651741010e55786371552199c6de8a7f152e05440218cad078e06345558aa7171e1bc43c9879b14b236c41f4842f1a06070c5e34637808605445578cad02ea18dc0ba8cad0c710bde17b87fa8c772b1451886a914ad18e612f8015078e354c2a483a1026a2b946108adb0cfd18de1e38d170c6e1e9418e46378c6e07ac1478adb18bd18de0f083b70e2626aa282c71916c507060ef81c0896701740f38b1c88b30f0c0318135135110563878b9285931af4648422787860f1418f81e7018e018a0c6c1750f360f1c1db827f0e421c8c09a81cb10e212d412c8b05081905d638683b6808b1a3c03a868a80872abc0218175152e29143cb8a7f137e27ac4c8815106fe063464683e905d60cf40228aa90cce340c4b6896b12e6223444c866d125e33444068c171a1632fc10081ff0ff621e440d824d1a1101163868d45011e01146ef41f58d4e33020c6c72f1bfa395c386818d0dca1b9c246825704be2be20c6c70d0d761a242418de082eb0b846fe876a808729140218aa682d3207c40b893f0fe61c041788ca08087010c53f40f78c2202ae0c6863e80872a5c374876b155e1e9c4c889eb137e2a94555865f0d421cd402185590b52353c37786fb0dfa03dc48e8ba3015503de48889490eca0b2407b861d0c362b7471989da81ef25b44a4891102d2190a055c5a908d61564350865f123a23d444688d5164a12cc25b81c9092e2c3c3088cef0f7e205c40983a50fe602ac02040438dd22aac39a8a970ed62abc0218a2b18563232022c4ed0d9e05d2021c7a7008625b44a48a8f15561cd43508aa503ea0114718863901ee37c43ae4045954a1e9c547804312da07d430d8615042e252448888b915561cd44df89eb044e063c30883b30c8a1054508834b0eb6011220ac6c708b1089e552861b0c3a2aac3508735185e26fc4f5899113b61d943af863b0de21bf4554807101ee0fac508834b084107d655587351b9632320bacd5b1299010e55587350d4226fc4f58991123a21bc4468bd51aa205d45158349039a0b4435781f51a6e089c2328afd15e6205c40987f300860bc45ca4175951e085c363841502ea116220acaa5137e27ac4c88a111c621f2a0b4c7cd082a1d92022c34b0d421d743af86370592011207bc6c702ea1b32022c1910166141431f884101ee03e40b480448f9723d4421888d1215180e27886028dd3054455786b58fb6346a02dc05b14d9192e1a18ae880b7291402d8aaf0c931f742ff45678fce174c2b287b31a4e115202dca4500b6185454b8aaf195a1f743db8d170dde395c3cd89b50f9e26fc53f8aa715562aa452c896d0faa1e4c350897705e624745ea8ca118962c8c62282cf004505460a88aac89930bcc63d44918d7e2ff2227c1e51a5a0982218c70d0c962204213cd550d1d098611f823b055a08520a8c26102a2105e522837399f62aba130ca6d0f360544130876b00b618545578a4514fe2aac52c8ccb12da22641c98a2b06e62e3c54481751afd0dce1b6805b12f21ad40f28d2d042a08dc459831c84c32abc6568a4482a32ab4040c4c901020544130865f0cce29c45398a79050f1f7465a426184c20a1a158c3730d8e1eca143c6250c2a0bf455787dd0f761edc1d2829118520f6c0ac84170fba1e343c2865f0cce0a1c1588566882f37f46638c948563)) (q (ReplayFast.packedGroup 6 0xdc4050819718d2031c07480e7008e01ec22a826103c20c6c03185191c8d02861e2810106e2011c06580bd018e03ec10380a10666134424f84a10a7203c416b8208840f00640eb8d2d16fa004410384a31ab10cce0508475079a018c16d8332826f0f3409b80628e0b157c267469d86e21de2080c1010bb20dc4220433388e208f421d8333042911c603e807905ae08f45a8843a864b0f341928062840f00e407881d7040e08ea220c77915a90f162208371063e10dc3bc83c488830dc43bc870515a90f166248ad484ef0f443ef87b884631f743db422d863e0f14066828f00c505260ad827e819f033c56887d315862afa067c615019e08b45668a6315aa2b443998bc916b225b455f8bd502922a7c118869f04ee2ab42d585a90c5e18b450d8a95185a199c5cb8a3705ae11c213bc2310d3e2a7c5688615159a2f244b68bd514c620dc2208ad10c2a2b345e48971122a25bc5ff896d17aa22644468b59157e1ccc4ff89d3133e10441758667172e2ab451b862f0c5a30b414a82d708e2286c1a0898717ea2e541d2827701ee2edc038863d0ec6183c3fc44718b86011c1b88517047a124c0f8869c84632a7c5688615159a2f244b68bd516b22afc53182310b4e2ab42d585a90c5a286c54a801b172e2f044bb8a3684632b4430a8acd179225b45ea8a630462110652683d1172e363451b42318c2a2b44566873316b22f244b6888d12d6229c4b78bff12e224541188bd511ea2afc4ff89d3133e19c43cb82eb0cda199c6508bc1188a3344220805100a618442388b0e84632afc56889ff133e10442ac8bdf0c861d7426186110dde33bc3df8e3b10aa0e941e88a77149a30dc4c38161032505265688615159a2b545ac8abf0f660524118883795a21f9e3538a948293169c0a447b38b2e166466d8e211c76054c13f41498af22f244b8891512de2ffc39989ff133e17740a48559152a0b3e65482318b6a2ab20a4c63d0eba190c0a486f30dea2422116c0cf15862b3430a8a630822177455f8ad10e662b1c5e4896b125e2c6c5f1896f17fe25b45ea86f115b2312c617875d006e25445cb826905a615442268230819f18541168acd15aa033c4b6896b12e6229c4068ac3111a2a2c0f78a6313a6267c2ee87f1157e387c6ed87bb0bfe2a7c53b83a502f6293461b83890f2e2b5c4af830f061a0f8c04a8129035e19b4640422d8c2a177456c899f13a627fc5668a6315a207bc5458ac70e621bc4067867f1b9e312c116896b12de08041678527089a229c4978bff16361d7427e84e111be21fc4018057131e046c1d58c3689230dac248455b8ab6074443488ee8f0719843788e3d17911e061a28a1a8e73282c4c38a3c83ab21e446d81d4816f20dc05b47118e721c42106c1bf041906ee58481bb04291d4614082628e5b07941b5831c8e570b3c37a875e8e3704d413f4711840235da385c7650ec61a7c35986ef0d122a54241869a8ddb1bd4166875e81132b440448a368d9f2a7c357ca9508d62b1a227c047089d1ab658e81e300c5196e1d48af2884f1c342138a7a888315cc2b88ce919361fec4668441093a154431e84c30c1e206a220c55919aa130c40b408b8f76022c3db41038882040c21e46518f9629c2247c48f0bf918de35f8df28c070dc463a4187830e01c22ebc433086e355a2e2c7151ad1159e3c7838a8a7b012c11c44d584fe018c3df828d0d15022e618808a882f26cc3dd4415952a2b443568ac687bb065c60443c3831e10720abc1570b310026004859686f303043dd800919d616721b6c91b0ab22e92052c0a5148d0ade3308dd2855f226436642ab9622356a0bfcd890741029654c80a502fd08ce12b870b0dcd08b633087330215088e12983a082e73a5c367410f8e661bc4330810b8dba38543e340a5948e0bac52e408187d20632039ca070b89016e363837718fd010e3f386c3161500d63cc800f8086016c31b80430102174c00787e70d8215943cd8073006a159c3128b1280e701cc31381730cb500d601a80430102174c00786c10fce1ecc6eb8565021614f4312862708aa029436082331b3e1e043c182b70e560f72085c7e70a7a1894313822d0e3604d41658159073900d60218081001e1b043f3879b0aca00d429e862700e7314c157840c806b010c04085d3001e1b043f387b31bae1594039853d0c4a115401a80a586f2042c16540358d8208cc6cf874f0f01003e021800f014a1e6c01a810f04461f745ba410f808626b41b6810f082a0f0c396805d0556240220ac4ed1d32314c20682b50dd90db620a810f0e22072c12e86e31d32103201ac79b014a003c01a8943078e39bc73e40358f3602940078043134200d411142e98cce1b7a15fc6a917a1088e7378ad3151a28e45328acf0c0608465eb8b96806b105401a410f9cba2b6c20686271bed029600780430102174c363836d0f661f74557400f8102010c00783df0f36029408782110fba1eec3db8ddf072a2c52052c081014a010a108ce6f151a29945278a3918661ba4175811583f60632087c5d3008e0ddc08a840d00fa043a007c0430102003c052408585d631e2007c00f00f201f43cd89ab0102010c0428e6f1cfa043e2e986c7008e2c2c1bb84550ca2355a042c00f00fa1e6c4d580430102174c3ee85d70f761edc31c8c490c2a0f246ef87511bde0ba42b0851b12a6) (ReplayFast.packedGroup 6 0x11c3638e4d17d6005c0d4807b094e145a181c65f08ca11b40128bd50ade30ec39a895110b600cc3e281b312d625bc460892f17fe0fcc2f689f70136149c3fd887911b6138c3788c4b16362e7458f42ff83661a8432f87930c161834050881b14b60c5433d816f06060bfa050c6a11aa21bf405042ff836605bc17582ff1392080a382caa30e861c14547417987420e6c0bc840c8e0b2d4c38247439ad629fa3a0c96d1ad51c165558a7f0fb22f7a37dcc310f711b16489863c8187030c63e469d85d6242a337c25f0741199633487428cb7121431b465188ee132a0b8c1710ca918c6345868903ce121c03145d7851e07aa2e9ca1b153e16b454a43fd87fa0e6a21fc3fd066d0f3606785f883331f940cc8dbb087d04161b289cd079a04122b5c51b0b39157e0d085d50c0515263f288f9087d14e653682f314b113de066806289cb07243ca8003010e0c340a58c8488ab1afc5ad43698056261c52941db9132216c32f8650809308b42cc804900f6394c0ed40498b320334272806113de15ac1b4831d1a8e0a3c02487b90f4211521b4c599019a1394030856b1a4e1ea422a41db8b32033427280c513de08b42248b910a9201240ed831d06d21dac3dd87bf13fa1ebc377871513b218ec3ad8c4d0f62395c4b6896f0f8622645ff89890d421d72272c06309a21efa224c4770b2d0a0603e840c84c70f1c1d089a9050a0eda116cb750fb61f741e383b70dde08b4131844905020c743cd803503861e645528aab1546296455382150d4232e46b542818f4a2dd2131c281076e1c8c38683c7045a2dd413180d113521e945cf4281878e0a045ba44d18a36165a262c49915c908b65ba83b7078e1e94116851b097f1e8c2cb44b99b521a6224fc5970b32146c3a942818f4a0c7a131c3c70f760f1c1b7831f018e27a401a80bd08b60c740de82810fbe1e6c24f807904c62b945c8806300f61f6c2758bf0893f04fc435840d0739116e1e3845a893303342cc445b9bc6354a224c7df06e9111659788ab17a511063868caa88732b943df440f83f61f1c0c6840192da1e344a643dd839a166a1e2c61513010d662b78589045223c219cc7d51a7d0cde704879918590cce2e58d2a816302c42c64325819a278215cc3d10e2e1f8c3dc42b585e628ac6798aaa856313743a086dc855f1fac2e982b084e3165c3db87bb0a3623e2117c3ab0cb508a65978d6a842b2a9c3c98a968413386454b4207936a3982102ca11154a2f9453f41bb936a27520cbc84501f1059e4c98da1073904de5b983e9055e25b2089cddf0739042661a8e610f8d04166a3806282071e5418741019962353207dc6fb1ae1039e38b8e2681cb125c24c8ade8157182405540e188921272050cb230ebe1994138821902dd023669a8a9e807b19bc461403b9b56359a009c06304fe2d8a008c0e50022170c2e785d50bb20dc4023803d07a2040401d86bf098a12fc009832500c602f408281e102ce039c09b84891879004e1b8877900361a7c1e88371020a004c16b843b088a0af415a87d113b20cb40704013817a039c046810500360f441b8801301420c7400d89d900f61d5434f822f088a1f440708ae509d61b92070c20b159a2b444938ac6814302f4073810500c20f441b8813f021208bc21d83d1081e12e44d4401386b208bc21d840109ca004a01dc03d07a2039400885c30b9e17640508371008e00ec16d82d700c61a7405e80e7011a03ec08482290f3e100419c403b807a0dc43bc80e51612078403181d706e2011c11e803d07a2004405e8105007611c407080fa82030f441b882df1a4103ee23a8013093e1c12070c22901c20852072c0a106e2031c0cd8c4e81c310041ee405b86e2011c0dd823c807b00442ec8ad480230284301804706e2044c05e805b007a03840cb8011155e169425087e881c300f40508e0300fa0284301819706e2011c07086c70f3631242eb84390a9221ba070c05b15a900f602d8047007a39642a1403d8142180c0cb804706e2044c05e8b7f0c66004401e804706e20284301819700222dfc19980e101c900460eb82050021039602d804706e2028408980bd122d0386319801900260d6c3cc86310036098470b8dea80b70384050804706e2044c05e80cb0666039c0468603032e127c009835b05ae12840728b5100b61e7a072c0a10c06011c1b88113017a032c19980e7011a065c24f801306b60b5c25083d102061f7c3cf40e1808e0dc40508113017a032c19980e7011a0f445bf80e100c6078471a40e188ea134426686c50abe36bc3df40a186e2011c08080a10d7e1b1c00d80e10ede0394199820707a2039c01c84a10ef20c7407d81e1045e018c21d84750572082426642b981c203a407280a10d8e006c0808333027e03ac1b88047066e0b5c15c823502ce075c031803908ea13ac57543378a72103c25183bb0742095c12f8063007211d4638433386e2031c173c19b18d10826173845b0a2214d427b40f195a216f456640e186e2028407080e30ede03c406380fb040e0f441ac822f066e10ea103ce59014103c607080a10d8e2ecc56a40e18ede0284363810106e2011c0708d5701f61102070c0a10d8e04041b880e1032e31a4063817d15aa0f4421d822f1c69039e0eb83d11c6902860808371008e028403d80e901ce065c6dc8d8501e200646ce40f18202))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c53b8b750e461c8437787e515161f441e3815101c62b34399899f13fe1e1438c86df07be090460881cb074225cc55a89050ea62034687868d063e079419d8a3705a2106c136800a813f03740a8875b040a1e5c5268ad50416038c56687330c6a027c344868f0d3e0cc40f28a3706aa25ac4b78973114e24bc5ff880d0f42044454587d517a21bcc5e2815105a208144cf89ff0f120e2c20d841f069e050c0b0819482230f44063c7e50f81027e102875b0f2e293456a820b04fe027c06383df07ca0fbc5458a630fca067c5a040c78eb608143cb8a4d0416079451b8ad504fe050439089e30dde33b40a8820501c62b343998635133e27fc3c28c11021625ac4b7892f17fe1e840638bd105a21acc18b8762818f081456a80c70415027e102820b01ba1a343ad820504162b543cb8a4d06621c844f1801b156a33b41028ad5041609fc377815101c62b3439987851a06042c04f896a81bb08141058ad501ba0f9406340dd81ba08140888ab515aa117410580c702a21d6c10280e3159a1ccc4e9899f13fe1e1c3c287d504c6042c4b586f50de6230449786e1049205d42fa85f30c42187c6714175840a038c566878502a21ccc49786e10492092c4e9899f13fe1e1c091811f1912205c229849b10450376102875b02222ad40a88797149a2b5410580e3159a1ccc4e9899f13fe1e243c284df09ba136406e81c303ca28dc5ac8a8b07ca098c4b588a7125e1e840c183890722051c09181748307054410280e3159a1ccc131896b125e1e844b78bff114e0b441f287d509b2137426f863513a6267c4ff878904961b6c644875f0ec60e2c35983ab18090376102875b02222ad406e80e3159a136426f8ad502a21e5c526820b0e66274c4cf89ff0f121a2c198835512d6229c49787a10306092c6448bc507150d56399826318222a2c3e88b2886630f941f78a8b14c60f441aa4183840a2b543c48bc50711037610280e3159a054456a820b0e661bbc13f8687013e25ac13180c796b22a2a04fc141040a1d6c0718acd09b2137426f81510f2e293439989d3133e27fc3c487870f0a230449787a10dbe205c12582490fe6322441186210bde161c04f80d701ba286c53180c7066104461028ad502a21d6c3cb8a4d0416038c56687330c6a267c4ff87850bfe2d643e88a8b04c625ac4b7892f17fe1e8408886ef04fe1ed434386dd0282135c0c18a3705a22f4438586b3062f13f42908c0483071d6c10280e30f2e29340a8875909120f32088c75b040a1e5c5268ad50d36144c2148aac81c7081456a820b1a8a08143ad8ad51a0a2a2c3cb8a4d1a2e1f440a88789074a0f1c1ec8a7707ca038c50d8111146e0b441a7841b116e22d44538b2f07122fec120872f103104463ad82050f2e293456a83c714ee0f941d2820b0e1a05443c481e5131a350c35f831681c708143ad8ad51a0a2a2c3cb8a4d04160f1c53b83e51a2e0f641d287d10e1a05443c480e30222298c0c18a3703ca350c18bc48d0e6a1bac13182411835060e1d282d11566257445a8241165e20643978bfa822308141b140e3878e29dc1f289e3074a1c342ea84830ac212446a1851d146e077c18b831b09d60b4444a873518fa298c13180e312e604444068183083d08561ec86fa840b08543cc875b0f2e081452243a98fba2c2a1b7cbd717c108166808799040909de68f85ee840b1e6c1028277075229fa13bc36f07a20c7c063827f04ed004e35d8012875308b4103864902a21d643b5875b006a397c4ec896d12e2226448a83a90d761af452c8aa514da1ddc5ef8605072628b21d4c64902a21d643b5822d040e397c4b68bd5040a004c55c8e57059205443ac8a2712fd004e3b7801307b21d0a102ca59040a1f7c4f642b992d6229c460892f08e617b43d08d0f09ba0ee2102c22d14da0fbc0a88649154a1f4c71887590eb600d472f89d9154625c43028915040906060c08632856b258c15a42638faa2fea0a8c15103e7301c568415182a21d6c3c98aa10f4e32b4563415196ce05443ad87971bfa29320bacc89102e07cc41741518e2e2ebc34181df03ca28dc0a8817505720d340e187170d12006c545821304c505d615c834d157e345c3e8836302e9054638b82b90d061edc3e881e5146e2a2c1a68abf03be070c0ba843104c61e741db815084c71d6c566873f157e274c4cf89ff0f261e243c38785156a023430b8c4312d6229c46085ed07e6136426f84dd0232098c53b83e5173a0494091838919ba0ea4417879e88631a1438b84310e9a0edc44088bb167910c638b8c630d3505d6545878914c607bc0fd834315d2063444c873f12da2b346b58ab502ea10c2341c6830e2e1adc34546838e2e1a0c246868b0e2e2ebc3db87d105722a2c1a68abf13a6267c4ff87890f0e006c4b48ab5011a1efc5668617074a0f1c6218a7712d60f943b346838e2e1a3a1dccaf31a76207c458878907720e2c09186828f431e1437a82450dbd1a0e3c48817103e324c41188b104920ee41c443558fca0d5418e86830f811e7e08f8c8900ae137c4a087030df91dbe3918de68eb733fc54f474f92ce2f223a1c36f1bf51cde6ef8d44842b1e6410a46fd8f0a042a363c74d0e9e0cda009c6bb0025176635087371cce1d72140c07b0501150617989df13a9145e37385410dd5138e0428b72894f100c65941a98bb2) (ReplayFast.packedGroup 6 0x1a6a192c3b7064a09fa2e8c0610e423662165ca3f143e292c3ea86a9147e28ec37482ca875b0af455e402b955226fc4c889eb148a370405983a700562224448880f1156202c1ff83890b1a163c2ef85e5048a092c1d64587955615060398aae8a7b09041d0453190ee2212294c8c7089514161f68c5a89ff128432844eb85d62cfc4c344bf8ef631ac3ab403d85ea00f225cc63d0c7e14245d644ab96ca1d246524483851229da22dc7491149110e31083ed0f910d263548aff0f1a2f8208ac7350faa0452184c7dd0b9209c2144c79914d901d62e882e306ee03f418485970b323a14572817307b601d41448a7b047e011c4e8411586920bac1f4811486bb06841ae8442853b056c57241978a620a74411412d8b6a32a201cc039025a029a050c1970b1900ce0198b2680ab015405040678f2a019a22cc7d3197505963cb816481031f5404044538cbe1762218c65f097106ee19381ba8563199c15844298f262f3a20cc7d7123d03de2d580f6881f1a846a8413f8d421c4209dcdc901f903160628c7c826304c463e412d825a31f205dc0bb18f902fe05f8c7c817b02f463e40d3827631f2051c0a318f902460488c7c802f005c0694015802a04fa1e6c60514a90ee64b38bbc843b067c10e43998d5228aa1bcc963141a28941a38a5286d30fa453f43618e6a2f821acc70d16cd04ce0998c7c86ab076474a433f8b9e32a2198c2eb0cbe0cfc35283dc8613174407e8599019210e2033c2eb039a019a155c8c7119621d441187f300ae2c7c30c857708e5069e68080fd81fa00d20b9c15b051a0c6c1ed40fd81fa33e40b98e690f4616620b9c0fd097e33e207ecbf906ea1e64554879901fa01cc55540ff8b2e1664064830881fb0aac3d182ab0fba1f445fc822d00e6165c2cc845d1c4204d409c89a7034e0c2467380fd0f3603fc3cc8beb13a217e430a8eab12da247455387950de2303207fc63b0f2a1bc40b983e9181a2d744bc40fd8b3208b42cb8e21134e03f407f82ab0fba04e45fc8135034e1e6c3cc8d568613121c13f8de0855700d400487bb0ba2377c155837881031cd404042cb947e287c68e83e9081d0ae64c1867684cb284c507888f1429089630b8c42841713746ec41cb943e288c5128a2f0f2a1f5c4f2415991f21eea039c79b17161ad403986c10d861a7c6fe87db0f3229fc5538a8f14b228ac536839302b237b452240838b52020a0acc795113624a440488971236197c0fd8dc7039a08942558d3682031eec6cd859881db081c5368aa5142236f45228a7f14b204045b940838c0a0d62039c073175e2d243ed87bb18260f546f68d1b0e0e1bbc6fe879b0f32081c04189bd0b3217342e4859d0f5a1174105896d062e1c9a041c79b0f320ae2039cbaf16921f6c3dd815918260f546f68d1b0e3e1c1c6fe879b02f61e641038c9501da002c007820910b625b403982cb041501ce5d787070fb6346c6f6879b02f637f438f87bb182603b40058c950f32003c104885b12da2d241ea820700e60ea41054073975e1c1c3ed8d1b1bda1e6c0bd8dfd0e3e1eec60980ed001632543cc800f04121e44449885b12da2d241ea820702b20e940a08a97041608240bd8083148a01cc1b48a0c81db16642e6859d0f56174402588ed00322102053c0a718f9020e103800b14fe05ec3778265014a0c24076885b10a222a45808389152e26fc19881c3035e09ac0418a3b06d22822041c85b11520e2c3c8889f11721bbc2a0832b03e202640e582c10ee6106432c80830c2a296c6d9869510b903b607680a50cc22a1c50b802b15350cc633e8c0f14810c5e553879514890c26528873914d50ae65228a9714562a9c52c894b155103b65248a46807303b401c420b8f3227643cd87cf0e7e297c5438abb1ad62ac2102c3ef0fdd076e0bd81da8397010c29e41958faa319a0c3c3c7199a0e84051815308b501be294824d10fa2374037862109fd05d635b850482a30c242c7408d8342175432e400b8eb61e5c1028ad5149a02340ba83d1073208141058ad500161c843ad8797149a05d406ec3d10f7d002e1028ad50eb61e5c526817507a202341058407063a0d9c0688d4501ba05d43ad8797040a2934046840715aa0f4418e836701a20544377800a82a305d41028e3f15a903766838b74801705441028acd02ea1ccc0058abf0fa6298c20887590f0a29dc06e83ef156a042c0678aec83071ccc5f9408d82a21cd404681758eb608140058797149a2b5410581510eb21fc42ff408d82a208143ad800b157e1f4c0468a770f2e293410581e5146e079c56a878907a21efc3908a6914362ab43ce8a6307de0d1c08a40e38c7e061c31e40dd82a208143ad800b157e1f4c53b89d3133e27fc3cb87870c0a185c15c87c4811b0814105875b0f2e29340ef81e700162afc56a81510eb21e1c3c28b75078e03743868721096a2b3422c875302322ad4046831f0fe210b430b87330e3217bc42f893481bb1d6c1028ad50f2e0edc526409f8dca2b32005c2050eb62b543cb8a4d013e29dc1db820515aa1d6c3cb8a4d0416027c53b8b750fa20f1c0a880e3159a1ccc3c286ef0e421c8c005868706461d4c43883a107be09046088e150dbd002e1028ad50eb61e5c526809f14ee2dd43f287d101c62b340a8800b126625bc1b08c108017081456a820b04fe05043ad8797149a)) (q (ReplayFast.packedGroup 6 0xfa46c586cd067a1cd40ff8cbf04b6123c41f808b01da155c3038dff13760624018408b87660f0a026c0730f32002401589d91a621f7c04581a7009a38646e48b891cae1f3c4b6896b12de2f544978bff180e26445528aa3154e2e3c55487d30cca15dc62287830de223fc12d8bbd0a51069e3ef8799171233ec18b404d81161f7c039804d184e395a045c7df1a620fbc5bc8288809b1e64004802b13b209446d9402b80121e643cd808b001608240158d0100e634145ac8e57192a013415781a710a224a41848c06834f340401583730f361d0c0bd404d805634045ac8d05192a01cc72b87eb0f3200240458209001634c43cd8b2104622fe45b083a50dde0a240bd83ef0f2236cc4498615152e2a9c522804d1b52261c132402b9a621e641b4879914fe00ac68040a584b603b2015c7990012022c104800b0f3601cc3ee81a715561cd43ea802b0f8e26844b58cb502f62704554402b834e1f7401587990012022c104800b1a621e6c39a87d50f8e25b444682870c72302c0bd81db074a216c624865f01490a1e39a87d50f8e25b4104800b192a216c1758a44834f1f7403987990012022c104800b1a6219241168d1705123254179885b12da2aac4dc8cf1155100ae3cc802b1a262a3c3cc8d3100561aac53f83e9034e161a021c3a51a8900ae10b80430f3200240458209001634c45518a97142229fc54785ad07d20a7455382c9155e2684143802b05110a7654b846b0a82197c53f83e915462a5c4c8820900162aac4dc87350f8e25b44b5896f12e6247447a8bd510b633445ff880d1c360bfc61d40438f3200240458209001634c43cd829d0086301c39a89b9152e29fc54783e90f8e25b448e83a9155e2a9c3ee87f50cbe2aa442d86390a710ea63cc829d0d7a0ea4557429d9a621e642a0829c85eb072c076429d980e289c53f83e9034f1cd43ea8a2b03f60d0c04084010f8d022e04587990a81022e3cc808b155d05262688062811705242e485990fba19443db87bb053a022a0a4c5c91a0216643ee87bb02921eda007ce8b1aed002600487d10f32003c0d386e9155d00d601a82f48d771ce435d44b9806a1ce425c42ab806a1ce4155420b8e7200d410541978e7200d40cb406f806a1ce403740558e720152117c739045d0bfe01a873905fd03ee39c80fa89cb1ce427240e3806a038a072c0350e7203923cfc0350e72296a0b7c73902dd1dee01a873910c900ce39c80328eef1ce43fc41698e7200d40b44773806a1ce44ed476f8e722ee2011c0350045104e01a873908251dae01a873919111d9e01a873917ed1a5639c803518c11a0e39c8d328bef00d467045cd806a326a2e2c03519d114fe39c8cee858f00d416344c58e7200d4649449f806a2162038c03500e1001e01a8006891f00d43fe42cb806a1fda146c0350ff5096e01a87f2846700d439c8adc83c700d439c882683971ce401a8822830300d439c880282f31ce440041678e72207a02bc73900ad04ee39c881a81fb1ce457940ed8e72205a047c0350e722e7203ac7391619002603a80091a0101d63cc800f011e173403a81a7168a2abc262869a80eb03f43cc800f011e17345a281a70f3604ec680859902ce01d44d385fd0c2a03b209dc0fd0f32003c04785cd168a069c5c0879b027639f40b382071cbe0b2c1448d310f3625b44b588990f960cc40e541678d06171209dc799001e023c2e6859901fa069c5c080731ae60a2411986c7027237140b340fd82763402047c1a701fa1e640078359008a0a34047825b0d2a13b40318181019a077c0bc813310ce17f20c0c799001e03f41ac828d04b61a54276808f008a078c031879b12b207a43738181093e123c47286c71ce9127e2a0897c830337dc09a81811d390a3607e879906b201141468e4684671e6400782331c5604d4300853f02b617da07ecd010f32003c03980fd0dd21e8c2cb89d11c1a180438a849e809301242e68b4513c501262e680488d070f2c37d45c58b8a018a2fbc59d0b3217344e841e38d06078c0ec88670bee018c06180a689ef13dc6e8413d827a29da315ca77158e298c314c65f099114be53b84cf95b22b445638a3714c61cd40fd83ef1b9d132e1e8852f08710f3e314862b066d0e662658107099d00d601a89d285ef0d9459686b903ca0f3c58e40358f3226fa004c0350b921f7400442f585ea0bda0bcc133014d01ee39f867f089a042a03cc07900f60e640bc47578fc61eda017c7e3184d007e39c801f005e2bd23aac59d090e278c191474985be0dc46df47438fca2de233dc1d10cf51ce64ff879913d51c9e53d870d0d122cf4289869a8e3f333c31f471185b6018a385cb4500c51bee09a853e8dd318e467c46c38b7e2ab2360c65f154d1aee4e9899f15bd1ade6118cf70c011ad63c785ee8d071a0c0224695904a18cc2fc4619819616721e6c619079914b6293852d0bd91a36276871312f51a16146815b00c51a0e0ec81e300c604cc2fe46598266030c70e43738f320dca19ac5990b2e0324572833485c30b84039876a882f0cc44924403938e1d52004c00900690e661cd840508060cda184c39912fd022e3ee8309162e105c04546518fba2c5c3dd82310a36278a31dc0bd014d187e6b284188a7f187c43585fd0c0214fc19b461f82722c1a2ffc73317c517ce13f85df819a0f644f045d9890e) (ReplayFast.packedGroup 6 0x776383869a82a728dc56a80c1156a1e2453181fb03ba2b441a68b8b157e054c54583790539077651b8a6303f6033c56387890e6a30ec4958929113e25bc0ee864b1515077656a84d701ae2d8416487d10f89054e00586ff16e1033e26b81dd15a9030656a800b09ae1e142fc861502a63a3c06087d103ce0edc4d78ae516922b3472b80cf1d5625ac497871907f239c431287f083cf002c0a98e8f01821f4426b85f90c2a180408c878914ee08fc3df83a507a22a2c0f38064847f002c26b89f90b3a11740a98e8f018217e411f8647157e29dc3e88ac70f2a18543008119133e02743c486ef0f6a0aec383843915a21fc40a0873517661f1453184cf12da25ac4b783ef02b2085c48e8bd5114e2ffc1c584fd0cf231143af827302dd0aee00581531d1e03043da86ef09ae27e42ce845d0bf21f445638615013a2b34621896d123a19e40e1832282a7135c00585f90c2a180400d809d1c3e1f440a985990b3a191c2428487157e2a5415d86ef0e1a1c5c7558e5707722b4215dce3702aa13520a9c60113f2054c0228de4855f23e46ef8a8b14ee0f9415d881c84cb03142cc423f9d0a002a104c2e315c9069e2ac86c5177905663e98bf281af0f44590409d96ce0abc00481a70e2e2b4404e800b0d4e1aa454a865b146d027604e8009055e2d9c0d3871715a2002c0ac87f113f61f9a04ec2af16ce069c38687171cae05643da87d100122b44566827f0dde135c3c287e5157e0b245e4896d12d625c449789150dbe090404e8a770742002c0a98d8f0261027600482af16ce069c3868acd0dde1e1436f800b04fe035c0ac87d10e2e2b4426b837f0f42027428084d909fa2ad431e85a71d09035e566844709be196455a409d855e2d9c0d3827f028200244cf813b0e1a2b34125824906fe002c39184d70f121e1c132828d013a167455a80a90192082c3b5882101ae286a0acc2af034e2d9c00580090e2e2b443868acd0e461c84377823f133e1e1470f8ddb156a29dc26f84d904120cc41328e570dbe24cc4b7826302b22a2a198cddb14ee002c70f8ab5149a06ac3dd88f906432a2c5688acd133e10ac72b8bfb081225ac3b5892f0f4108261578b67034e09fc104815b0f7508262ce800a834f0abc5b3869f0016069c1578b670d3e135c1048b3d14f508260058b6700122b343df83a5055e1a7c3458689090e135447c868502aa388455a8209157e27d45564209801208245454265848a092c1324209801229dc11f899f0f121e1c1f284190c2e25ac45388c10412330a11fc2af16ce135c0eec23f03b90abe157831780123a3a184c71d0902398a179c34d16cd0abe00482af15590b863df800b09322d2215ac00915b1032e0658424855f002456382af0d462a52157c009055e002c2da8b6715a2135c7098a1b069a2afc164879d1bda2e2c53181ef0fa20ad4545834516e603340c88973169220345e2841c85932afc30a86170bf22ad215ac59900150abe004875915b10aa6065836b03ca0c8214ecd6b17b22ba2144c7890f0a0aa41008698850f1ae41ab8bfc84cb121c23f806301220504052425182e61a3a11fc27f0bbe002a118c4870e421472116c1890ee508261c485e5011d07a6240858083cf0f9467a41dd80161a6c243800b0b2e167406686310d1e079c0ef831b00c603143e0851d192e1dd425e864f0a6e15b20ecc6670e6a370c3e2896d12d62f5449786970a4e0a92022c37f008a006c6ed87b51bbe1a3434486b708fa034a022ca77078e29340f481d9146e0d8c53b8ddb008a002c0ee8ddf0f6a121c00d868883bb38dc6a28208808b29dc0ee8045084e082613f8717045907a66ed87b50089077653182eb05fa085c0b48a771bb61f440e181dd03d20e946ef83c104120c3454581ef15a222246fa801b165e0b045cc8bcd0f8d07a617e8a77042e1efc0eec9591bb61c8439187b503ba07a2116c0cf098d07760ee8ea70741082653182eb05fa085c0b483a507822a2c0f78c9c835317d42f885f70c1204ea0b4ca37132e298a026c1df0d6101260c78189152603b2004c0091a0100ae39a8b5519c9004e198889680131e64698800905d60bcc144822d148900260398799001200ac4ec8d310f3601341708ccb12da23d444c80490016082442d801313b22a945518a9714fe2aac5228c830c0a0fa4366811514221c1406a8a2b06ee06a2009c0730f32002401589d91a6208b40b48aa515462a5c360860500261c120b4c2890f3200243cd802b13b234c453f82b50cbe0b2455340498f3601cc0268799001200ac4ec82e1199605a4552837500e608b414487990efe2aac4b9880d12de2ffc01582e11a62012439a8a8f0d4e2ef43778a110f7e0d141d289c283b70c6c18c823e809301cc01587990f362e040244169809a05a43c2879b00e61e64004802b13b20b84665896f17fe25ac453896d17aa22646988991154a0c5c53f8aab148a1cd45c083e91b1604545478a2b0d4e22b435e845b177a125c3b786ef0512069e34484871bc105a63cd8073009a1e64004802b13b20b846658973101a25bc5ff896b118225b444c888d1a62069c42d8991154a2a8c53f8aab0d822914332866b0cbe1cd41f48d8b067a2e043498cbf01162a3c5de81690a06181c2f641a7999625cc4068971122a25b444c888d12d629144c88aa5154629fc55586650aee))) (q (q (ReplayFast.packedGroup 6 0x49a11ec849046508ee00587d505da098c204896d12d6216c497856f0bd617fc54d42378c16119c2aa84d90a1d08c626f84d9048a0292117c65f1009086e4b588c112da23d4306858d028a17ba0fbc73d03ee0632106c65f082e2f82009c2eb00262bfa105c6a1124a251c5ab8c4508a6080e165821a83c30acc10641db88ae1a220dfc877046502b605680b50149050601986fc8037006c0a0870d15ca1c4c06681bf0b3a122c00c81050bad06fe06684068283037400d402b9a0a37245c58e3b184e1c345728713139a0334082842d199a36246a9401b984e1f446e481bf1a0a2e2c00d83c100562afc5688a95156a1cd430b87c512de2ffc6f48e3a80571bec21c401b83b6309c6e481bf1a0a2e2c369801b00961f444cf8abf15a22a545268a1b156a185c2ac873500561f14304860712de2ffc5de84c30eca1bbc0b382c10f7e24fc1e984330e0219c43ca86c91ada322a00dc1db0096309c3e88dc9037e34145c5801b1a8a10e43df8e8f02821bbc4cf8abf15a22a545268ac714ee1cd432f8bbd1292251448e8bd5165e103c606845b0f8e11a4262401b984e1f446e48b8b0036061c0f08e8f191507861e98435086635b20edcb8b0356372455641bf9b922e2c34f8187082906ae2dc81bf0b7208246828dc91c7616e40d58dc914ed06fe61382090fa234146e487bf0b2e38ec47c81bf090e120c74789e4837f0dc46138dc90f7e165c2cc843511f211ec2438513017e1bac59e81bf0d9208da0d5c1ab02de10e40f488f88357372461387d11a0a27940968e8e82df03240b741878e1a1a2424388f91a8905be1b882e6813b027424e41618e620a941748c2f0ebe0aac22541538e6a0d22090c73b0465041e6e687c6819f0fd44cc40cb8d661bc41b681b8818b002455a40c183c60c54101409f84920914105409d919e078a019c0090065020646b80ec80cb059c49f8700806701947478ad5024201945268e8f15aa135c0058033146e020454a80c1013e2ab4062809d125225bc3e282c90cc616cc5688597090e0aba04eca37013a1e145f08cd6818b020454a8033146e38dc060c065149a3a3c56a80c1156a0274377870d0e2e2b345688e5701562afc5568b5915162adc66b408180ca3a3c167800a806701945268e8f15aa030455a809d0016020406282cf006503164cf86ef04fe1c3438b814107960f545668e5715a229dc54584dd09b2102409187730bd2312a019ca95010201945268e8f15aa030455a899f013a135c0058785013e2ab40628b590cc627d42d98a8b15a2056c7038267079229dc1f282630812048c092811f115a25b44b78527089a2f545ff80330a0613f43ae40c589ae0194747809f013a1e140608ab5157e185c3e2896d17aa1a644b78bff152a020410b8ad5133e1edc06586b915a21fc4062855903ea1044280860909860a643bb40cb813a1e140608ab50c2e1f144b68bd50d3207c400580651d1e2b540658a8b11f210cc21a8487047a165c2ce81070095027e397873f013d032e0608ab50c2e01945268e8f15aa135c00587c5155a25c448a80cb019e121c11885970a96169c2dc86430322286a067c00b1bbe018c53b815b0c3e16642dc8a1a8197018402e84d4818b02743c28abf0c2e0b0c3c38ad10fe21cd42ac802b08221f146ff896d12d625bc5ea88c117fe1a642f781f502c2050c14c849e8103020454a8065149a3a3c56a80c1156a027400587bf1a8a1bbc13f8717159a395c56884df09b22ab40558abf16b227d42d980c9134e34ac2cb804b01861a040d5832114ee1e741d0825906f606fc17240ab87720892040c21700ca3a3c56a80c1156a267c04e84d7001627ec16487bf1a8a1eec377827f0e2e2b3472b8eab0fe2050456884d91806312c4b58411053224bc3bb826905d1019626b800b15aa020456880650612278c55685b505c101960608ab500162b540408ad1069a2afc30b8b8b151637b43e8878901560e941e38a77155a0f940328e1312d625c450d8965114e24540c8838b0bca18fa055c00b02a6032c04e80c1156a2b540408ad1069a2afc30b87851bda1f4454a82c317162a2c0a98a1b12ca031453180ab0e8103160058357063e03345a487be81572f5444c8a8b0322185c4cf809d0f12298c0f78d6b068a0a244b8897317ea245440682330a0e02ac20e842104e603f2040c75902a6033c56a800b02de035c54580c509521b2455689f50b66384c2cb84991436012c04087bf06320c6c0ed823b055a22ca040c7890a36278c03181e1073e0a2c5318239068a07c404040c5819e2b540b780d71516002c39a823f02a6030455a899f013a135c54a85c7054e0aec4f182e308ee2ab44fa84f7018a099c0f0839f0e2a0a140d58a6303de2b340c387c70cfe137c26e84d914ee25ac24e876b114e23341178c3685c7165c00542bb8016171c26842a78d361204153416f8e6a08fc3ac8153042e033c5638ad505fa030455a899f013a002c2bc8787157e185c3e2896d12d625bc48e8bd5118224bc5ff8c3b12a230bc293844d05762a2c3f88d170f6e2b343778c4b16361cac5de8037048206c4155844b0cf2070c0b7818708e629da15dcad507a21cd411f80c1156a2afc30b87c512de2ffc0a9809d00161efc3778bbd152a04140f48aac847f1d6456a842b0fa6035c55f41e783f60a720a9c36302a5) (ReplayFast.packedGroup 6 0x348c18b884d0c12198403485e110520da442d406980d21b8412385f7035209cc42d4003801219c45b3875b023e120c65b861704260fec1e986f90dee19845af86ef02da13743e2896d12d6223449786e100d618243df83b702f2059c1d28d23062e20e443e824d00060bbc0d7830d06260d2c05c406b87a6185c3e2896b11821374035848316be17b42f883090aee063c093430987a6137430b87c51bfe25ac2a688c1125e0f0c2f886e10232090419e81e91bbe0e820b6c0090eb6047c2418cb70c2e084c1fd8b6707a61be437b86f116be1bbc621896d12e225cc5ea8915101a0c2425c82f51bfe0e0c11f855d11ce23ac0e588e1023a16c41c383ed02da036c15742f5831e062417a43878f3a0cf21c1c6a3095a2d5a184c3fb16be18243df83b702ce03f41d28d23110e08cc1f681890512107c21382d4823f32dc1fd852f07f60f941bf8cb70c2e2d9c1e986f90dee19845af86ef114e230408f830900661b6c29c83830bde148c6d943838bca1efc1d2838c86130fec1f28cb70c2e084c5af83d30dee1be408f87cd12da24bc46088a706fe19c45b384750cc21bbc37085370492092c304835703521efc07e844702460e1c1c1823307fe118428f89e3078613e4184411f9182229c30b87450e8e1b5c36a811f0c1203f411981230bea1e3c1c845398f1e17ac1c845378dc217b4125857506ad047e3a287470daa17c4091811f05e914a620f824905a9125646088a708e6047c2b344618dee1be409d80fd0cc20e241c586db0492092c091876b0bee08cc230849510610ffe1fd848307ca1be437b86610ce232dc5af8d23062e0bb42948537114e0e241ff86d70bc636ca29bc3fb090614bc65b452987ca14a4297c96b083114a617688a711820e241ff808f049615d43b5452389060be4092451d9182147426f85ec8a3b230446183f305f21daa23ac3d303e61bc41bb41fd893a233446882cb03fa0602225c18f0e3d01565f78b6f124a2f5448d88c1125e252433b86dd16360ac4617875f09be112c0d7805486870abc1a18400873311d42b183988557172c0804055852e0aaa028c79300a9013e028804e81571f4c055400185de000200ac5dd002913ce2ee84f289f3177427c40c58c02031228dc5f90189143e2fe80c481a7034c062413382660312097c12f018904d609a80c4827304e406244e989d20312282c62f0189140631380c489ff189406244f18c460312277c4ef018913b631680c489cf139c06244e589e20312181c4ed01890aae13482aa80ab1a84181404f809e0152106c6a5041902ae39880aa8003000427241f787ea07da275c79709d5086e2b7821a83cf0d0c0f3421d80be0872080c7e102010ff62e3870a86571ae435642898fae0caa11bc56f051102b6379823680430084056407987fa01e227ec7d70a090c961e3832480771afc01d4025804a1e7a0b7c5cf02dd13de2da84fe89ab1afc6d544298c0a10a2207c795081d134623c85c0899f17ec06244c79cae07cc1e983771886385458d446f83e6100435480f087e30ddc39a8b5f00161d6c23787ff0ae2173444288cd093a148c5bb417b82f6127c24181f3196e348c1fd82af13620e9c09b8bdd12d625cc453880d08920e24045841b013209a40d883f0898b03341ba40a780ee029a25ec3a7183500260048e42854f0024153429980120a6224fc00918e505a600481688113002404442c980120b2224cc0090a5d04f6004813c892f002435d447b80121b0a237c0090c5510ae004842a882b002420a446b8012174a22dc0091d1103c600480f088af0024367445380121aba077c00901dd07be00481ee84270024109444f80122b5a224c009198510fe00485b6887b002473644358012322a219c0091c75109e00489f0884b002443d441780122592203c009191d0df6004837c8803002451b43fb80122a2a1f3c0090fe10f4e0048acc86f700241bd43c380122a521dcc0090bb50ea60048a1a873f0024368437980121b221bbc009158d0cf60048aac824f0cf409343758b3216742da88ec86e70024531878115150db66828b6686d30bc405240a78176029a092c009133e29dc5668125023e029215cc2b917790d8e3e98bde86af1dac0d4422d831e08b20d4c1a90c0e17c204fc6df013e1b720dec1bd0ea106fe0df824c82c331140b04349906a00c21a2c5470a76195219ec84701d90cc63c380330bd90cae0c483ed0839011630b80c50012185402287bf0e3617f2052c4df09b2029216ec1c31a850a4e16e8292861f30bc076414d8a0e18fc076814d07660c3a190c59d0eaa121c343869a847f03f46af4097812e08fa18cc25909c10c56178828c83d70eec191831f06ca07aa132c70d03be1a6c2438d428083010416588128187112406140d98892099203acca317ea036403a419f8fca23e42a4843d033e1c42173c5190f810b961fd843e829301840a4895b0b2d0b8e2b0808c85c32cec13242cf86d61afc22742bb91060b52086c37101760432061c5970b321204061806285671d542ca868e855f00245314161854a0ac426f8160855b121c30c42a788de03ba14cc00b153e15bc4e0428b84020f9c19441ad827606b4653428989b2182c2f6428586e231b2039ce5700e6390a139c2f1024d099e0c283ed117d096614688da847f024c1954017802e01da04ac095028a)) (q (ReplayFast.packedGroup 6 0xbac69180a7864a2d9a01ac6ef00060ddc01a85a7067a32dc2d483c300120304109878d07a61e74157813d03de0bac6818d2312da12445ea8401047a2f840fd869f08de1a2c259817503be018c09880a6847b11e425084d10d121e74200869f17c20aba040c49f059e0d0a01ac0c104261e340018cb707a62d7c377833d16ce00d428686050c221efc3db83e700121d6402b800504de0e941fd8d0312d625cc453892f101a1b846b184d7018a04641c68483078e1e7424f403580062d9c19e80c104260fec1e98081006a001411e88f1165e340a11ec7890f1e16346818973101a358c19d83011a4619341e3814b8f3a04f2040c0c104260fec3c7878d0f120f4c27d85030a1616244788b2f125a00246818bfb0dc20f7c24182411bbe0e6a01acb6701e6084c1fd8cb70dde001413b823d0f1e1e245af870300ae24e449f8941127a23640c7808111c6228c4b6897112e623d448a880d0b1a162467e871f0296187430d845f083a107c1198035058a0d4213bcb6704261e3c65b8b5f0dde0bb412387591a06015c4b688f51ac1091e2198482847b1d641f387b683ab00243e241bd8dea1bcc076405780ae250438141b181422d9a0d4c7bf16cd069634f8cc882ab1bbc0a7c3b716cd03060608b668257169c22d8ca9082d03764d3859d0b3212143ce83b881831bbc050848305da037469140a187821efa00fc78f0c2e09dc3e240038006007c010c2eb0849007e3778b670042007c2414059874221ac0de401f876e348a007c3ed07d623cc00786170c3608f4095400f81660d2c0c883ed07d623cc5d080a10c3623ec00f83b3029d000e3388b6708ea1bbc19e8155000500163ce81ee8007109400180050012008424183d30ce211d45b386f90dee32dc377832700b2186c3e7896d12d622645ea892f034a003c194869f0d4a100406083b7093d069665b861b0ae215cc004848307a62d7c0fd81ff0802171414680ed10f218444c78b190a4e14845e0869f0182084c1fd818f1bfd03063f182df034a12fa02cc33d0ae215cc37786610ce210f4241800d0df232dc5af80c10c3a1f3c4b5892f00b207fc14681d480b332dc30e87cf12da22640af800f065e0ca435186a501aa036c19d83c308020ea42e180470eae0162060c6ef0cc219c421e800d16be1a0c060892912de39dc68140c18ae21bdc3308b47136e1a8c339849d119a234446285cd030213841238b19105624da002c67116ce00842418003087a0f4c23a86f90cc21bbc42d896d000a340c4ab8212800b32dc1e98483001206a430d861d0cc219c421e88c3124a216c498800d12ae0fec1f483eb0466078c43b88cf018209340d88005168e26dc351849c818308cc462866116322ea4002844d17822d1c35280c0835319c421e8ca10b06084a006ccb70c2e15bc3028db31942216c1ef821312060f0400683f282ab1e743ab81ee810313f43b387c6804319c400183d308ea2d9c37c86f70dde055401080811a4632dc30d861d0ce210f41e9866100121d5c0d4422b96be08cc24b80fd03922bba0d4c21307f62fec1f283a712da25ac42d866d114e15cc1848388810332dc30d861d0c2e0554338843d07a619845af822b03520fec1f280091a0625b44b5885b0cda229c497857301020c26124824b092d02061c48ba90756020217ac50509da0cda161c3af01d9046e15783ef06fe084c1fd84bd1345008637783d30de21bdc37c867116ce11d40018155087a198465b8b5f00120e1c157820507de25b44b589731b662f54453880d00420bf411581a907f630ac08d82c30b9a171444280ed0756063c29483888587092c161411b8ce631140114021855e19c421e8661040a25ac66888a712da19b45ea888d07de36cc4b986f90dee2d7c691894b08020bd42e2802101da0ebc5778c37130e0e24339811b075209240078b5703e203941e1874902050bd6330824b03920b0e0ff882a84e72d7c2e685c5114203b407b835312bd08ae3e88b29042506a63f18b2882ab0dfc1c3813c8163184405840eb81d60cf2001c67108ea2d9c5c5800280d3230449780690bd6178c29b40699182229c1c786db049606a2001c67116ce1d6c1e984750df21bdc37783fb0426000c3df83a500d2120c1f2822b0b3a16640aa8127084908ae1fd848307ca084c1e98d0312d6229c0b681670b2e08ac28785a1067908ae24183a5023230dc212416d8a363a44062416799ee3054707850e82ab33dc28989d10456143c34d84c102aa3072093c0c5059204646ea87c880d31efc1d283d3076e377c03483a900da0cf2081cd23055e127c1758102823f173c5a2406d84260fec3308671196e2d7c2dc81e90b2e0f0c4e8851b059213b42828337052a310c351879d12e60b0c0f7849f101a0bd420e406984260fec034806b870e07ba034cd23196e03cc63b88b5165e1f2430a82c90a1e144c4e2400384260fec5b3875b07a61be437b86f1196e2d7c3778617023e0024001806d07d61f344b6896b12e225cc44c88c1122a2034034806b0c2e0fec1f587cd12d62304034833112e620344b6888d09060f4c3308387076e0006157861707f62d7c691849f09c6000404585f7027501ae0798191137618fc2d7833d047e1e741578373083a10840a386b518b101a630b83eb0f9a25ac49788c112da120c1e9867116be18241db81790276) (ReplayFast.packedGroup 6 0xf4c0f981ef085630444b6888d055e0fec44c80eb0b2e121c4b9880d12d6229c37986f50ce2348c24f8d8b0b3202a43df8d2316be0e946ef841d0836112418582d1028606b2075c5b306790376029800301632d645b3405380061bbc5b3866308e9012665b83fb04262f9a010c6a90801003e18f832303ca0df2006c19b0219000e010800f00060ddc1e986ef001202c4006804900a6084c19e8b6700af199c6ed83e70d72307c02b861505ea310c16c896b125e02f43df80c51bbe135c28886e10efa090415e83a2817b034c3df842f1bbd015e35c8c1f0a1e034c0ed851a80a71bbc0d880498dde000c1bb800f004202c400680090eb6002c1e98483070e0abc0248b670cce1bbc05e8ae112d63344453896d10b619b41f78cb716be1edc3f181f30dea1bcc5988c370712092412585c5051a06f434a861102860372024c483055e0fbc10b8667196e2d7c37783fb04262d9c61a896d12d625cc336885b114e33444068057178a0fbc61b838900a60924137824b0de60a34024869501bb186c2a88dfe80a715cc1c4838b049209bc12585c5051a220c49c884b05aa1c0c20f8053031204a202bc6ef0a1a18443db87bf07ce0e943ac838904de015a060c181092e237c6d6400d87a6199c004875b001632dc2b786170c0a32846d987d1087e2d9c10982f705be1ae40068d23097e120c0b283ef07520abc075835a8163002400780b1067a1e74057c401055e07bc0fd80ae81631bbc05880bd8fa2053a058c3870162120c20083d30cce0024010875b0016003c0018377196e0abc0fd804d07be0fdc1fa80bd100a300c4db856f0ae615c430d8925125608cc0f18497111624bc44f88c5107a2ea412081af170a348c0b48d830d3a00c205ec4010d5207cc377875716cd013620082af03f600241e98d03031a25b419d834702d22f541d483bb199211bc5a3804d044e0c7c34f86ab092602f41cc83c2816310041e98009001e1bbc1c382af07de07ec0578b670f6e1f443f18a830d5207ca057c2af07f6084c1a1818c804300845b340a784822e12038c2a1037d00d623f86888043008437780a1006901ae0f983d308022e5c034c79d055d00d6241802100060ddc377803500d21edc3e887bf07a223e44f284870b3a165c03580a7075101ae07989a700d6143a034ccb70c2e00d41e9873f0cce120c010800f16be1bbc5c587bf03e610fc75583a50dea1bcc650806912d500d6010800306ee1bbc01a87bf015e23e201ac3d3090600840018377196e2d7c3778e77006a1efc1e888f907aa121c2ce8597134e364c28785d100d711542d083b8806b00d44b58224806b185c01987870e7e199c460892f066217d423986e10a1a048c124826f04960e1402b80fd00e20d5c3e7823312e2126c299402180060f4c007802100120fec109803512e620344b8896b114e25b444c83a9070e01aa057c487014f336419e406b96ce084c1fd8377196e2d7c37782af03de01ac241839308020aa4691849f0812342c366808b074e0a2c6b183e3013207fc20d83890db61edc1f387591c4e015c16a83c30a12220c07281cb0c3614ca035c1ef16ce084c1fd8377196e2d7c37783251bb6348c24f83e70116358c3ac805709f63782010cb670426000c1bb800f196e0f4c37780f300d6348c19287b7090604ac1f3837700420fec1f28191117e340c1d58971014e24546bd406b87f632dc10980af016201ac63b40b18dde02ca057c3d3042622d4597806b1a05029e3ac8b5f014e09ec02b40a787f60f941bb8b5f0eb2008402b89c304de352201acd0307d21092010c0f307f60dcc1a782870801003e001837707a6030401a83a90042100400780af02560fec1bb80b107ca029a058c3fb04260ddc05880a7814e120a058ccb703222d7c681897112e624544068d7b069e06446be89e7083a0eac02b40af80060ddc0078021080203041fd8cb7006a0ea40c882130f1a1e241e98b5f0dde348c4f282eb05de0bc424182af016204ac05980af0c2a185c06e850e81670e940d440af869e1cfc62188bf04ce25b44b5897307d6210c446892f101a35f421180b3015e04ec076828d10ea072c12684db0dc102ce07c821f061502c637784fb1bc22d9a007c035075203041fd802108020d3c65b819104261e2400183d30eb6116c0588d2313ca02cc0ef800f0a121434285880683bf09e413d8d7d169a0c2a007c1df0eb232dc1fd82f104261e3c3c48b5f00ae184400741df96ce120c3778432801f003c13b40b181821bbc05883e7029f1edc5b340b18eb200d422d875b075203041fd802108020d3c65b819104261e3c3c4800307a62d7c0a788bf1a0609ec4b6897111ea24546bd80b100ad053e06083fb0dde0f940a784828043000c1bb86ef16ce077c0108483027a0bb469181e509120acc70289e280430c940108d2283bf000c5b380c107f632dc01a83a90322084c3c7837716be1bbc3ad845b03be348c176834b0166120c11e81c308661efc3ac83a51bbe0c2c27d88911116202c45b8d611afa015a11ecb6b0865077e01a845b0eb6000c5b380c107f632dc1d4819104261e3c3c4837716be1bbc0f28009076e120c09e83e517f6102c244896d12e602a41d289e311ea203420f84fb0b1a09d430887b700ae1d641f34131878e0c7c18e80d100b100d61c380350eb6000c1bb82af027a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f14058846708be14ac5024117966a0312072cb6703e600dc24f81550fa21f9465b8121048d010639a86a70ab2045c26181f502b216a447a88d517aa03945788c45016a05744cd8221008212da08bc5a90ab21cd43538949129e23d45ea80e5122a2bc405a8bdf0c8a187408b41598b52156439a86a7177a069c4a4894f0c3a23d45ea80e5122a2bc405a8645022f045c42b8192828f184430783b502f222ba072cbd511ea16a439a86a715e216343c584590c3a0392090c3c30ab21cd435382af1a460bac5af8169042e127c20883ef0db205644b6896b12de014c47a8bd5114e2ffc369801b188a07d426181210eb60e441c485a9028e0c1c0ae860f1336162a0aec777027e01920aacb6702a300dc3db41238b9638942cb412197e61d942618053052e0b4c3698531049d045e62280e50cd20a32072cc450d321a5c10080e4819f3a6c19b85010a3502c60678c5d02421f1201bc49f02d201f401b8b6705be2d243f181de80fb0abc0918d22806f01f41bb83170dde0abc0b4849f1a4607cc01b83c3082a045c2d380b102a20f4c3928e57192a02ec0aa8cb70ab20582058c0b1087d054608b833d00fa00dc1e18169093e05440ae8cb682a316a43ad81ab16cd045e19e807d006e0f0c0f983770dde05a424f81510f162d9c08b843f196e06fc0d5875b0e6a353a0dfc037078607cc24f816900fa0cf45b38117196e15641578377082a10fc0aa81510f16348c18b86ef07a6395c0b0c183177a0ae44a48947128a07240e7891d125e2cbc33a86df0bfe01bc5e44117834216fc08b80ba82a32d9c01b83c303e6127c0b482af00fa0ddc19e815d196e156421f841501e61bbc10b815502a2234c4a3896b177a317439d8e57039606ac40884571405054624f833d00fa00dc20a83c3055e348c1758377062e1bbc4618c9503561d6c22b815082bb06842df80bb16ce045e38a8116816306843e88b670162045a0a8c91b166605444c541558dde1cf4067896b12de24bc5ff8bbd0ebe32dc16082970fca2c6c44e8a0107a500de0b4807d093e00dc2ea836d017706840aa8724806f12a40f98d2316be01f41bb83170dde0abc0b4849f067610fc65b815d01760f4c72b8c31192a05bc0d2856f0c2e1e0c5e48c4b12da25ac4b784c717aa23044978bff006e09a40b041a5808e1bbc0cf875b0b9e047c2cb806308ba0b6c1478995046a24640f889231875067e2548b5f0ae615c40ec820b123624bc60686770bfe072412c8b8c82df0bac461885310a221744a3896b123224cc3af8bc915c219dc4f986df0bfe0a6c0e4806e8177127c0b482af00fa0ddc5b3843f03e6348c18b833b15ca28040b7875b017632dc17581998ade185c0bbc65f0e6a327a05dc16f0336011c05d833d0b86087c0d281770b46143a0aec07d056905563f280b10e5214640c040bb826a19bc0ae80bb09ca031208bc7e50302087428c806281d31e140aa40178b86011c10f80e9022e0cdc00b815b08e101f60ed8b67055e348c1a083a900fa05a424f833b04fe1c841ea819f037e1f9444e82d7066e06640be855f0ad106fe386807d033e0f7c24f82af1a460d041d4827f0336395c1ea81f30dde10fc65b87c712de2ffc0df82339aba0f0a0dfc2af1a460d041d48169093e0cec02386bf08e208cc19b419f8e1a0f4c24f82af1a460d041d4827f0336395c1ea872103e601f40b4833b033e10ec21f8cb705820b5c19b81bf0ab20f0c119c33d01d303a410f404599e21f140228482837f1bbc3b181bf18dd087e2e1860281630b6c148889c80fb076c37782af02d2127c19d80b10c6a10fc0f98d2305d60d041d4821f07861afc19f8b670e1a09fc1e98e5703360cf402dc04700fa128c2e1805b18d2134c2a182c118a2152c29a8763099e0a644a3421f86b202c40ed82af1a460d0424f833b07a6395c5b381f30ab20ea431a843f0dde09fc0cd81bf0f8e25bc5ff8d5c837f1c8437783ef037e120c1608763008a1d3a058ccb70162127a0efc3d50509076e38b8b66837f0f7c1f7843b077e120a0dec1350a1d06c627784ff0a3506b6181851a81f7096c07d41a98e5e0cb200bcd87002d06962e1811718a203145cd8da3099906063f2865c807704d4062400d808e11e4006803a82e30f9c3dd41558066167a0a7c12d0679050e1e784a50ad20cdc0b885a480a7014c19e413b81a6143a095c56f07ca1f3c4b588c1046e147206ec56f16be230428e83f3090604641d040538f3a000c02980b101b904a635c812a81bb014c06e86ef16ce160c23a405381ba000c0298b671bae11d2029c2af0276348c175849f03de0fec1e980dd00a61d6c005800316be1bbc3388b671bb6375c05987d103e6395c60886f50de606344b6888d0cda305c094413b82aa037606e8b6682570694200412386820ea206ec0dd0006048c3f68c548247037400180b108e9037609e848300a61d6c00582af07a62d7c1fd83e101ba348c24f83a7024611d40f986710dea1bcc2158e57182206344b6888d0cda257c094ccdf0ef5048e5b380030dde198a075c4f101d504365b5837681bb000c17980dc81d7046428740dd855e120c1fd83e1027a014c00183d30dde07cc5b3842b182225ac4538299067a13c43df84630a1d014e00186ef00a6198c5b3405380a6000c3778b6701d6165c243869b00a61bbc06e8b670006) (ReplayFast.packedGroup 6 0x2d24331401581d6004c2e5805f067a00fc0f48581025a032422e8477062e02fc07f8d23002a081c09382af056a062a07fc03f0b0211dc05f80c903d2018c2e580ff15ca095437586e70a2e13cc278850f169e394a00ac0631bbe094c00a839b09e20a0427a851a81ff047c1048de081d7004c15580130b96017c01b83fb055e07bc691812501fe120c19e803f19b2032421c8ae507b630a4141814906661b9c28b86eb0e5e13cc075840881ff172c19a833d007e336407f80c9017e044c245412585d607cc1e980531cae30440a0818d12da25ac4b9888d125e203465f8157024e120c1d3840919be0494152415783e60f4c608896d123a395c0298141067a336407f845d082a26541bb414993a21baa0a1c9dd0a35044e12f81488027004c2e381130fc215944ba81570cb9044e00985c700be0fec15781ef075207cc691833d13ea04b44d383170226030c24183a701ea1b62089c05f025a0c5c0f4810112f22b9c24141019bbe05a44ce87be8187269c080815b0792364c0614101887219bc02e80c2809716644d381708027004c00cc33d0b660402009c05f03de0cf44fa85b3030a269c2cb80131a56121c00c804b1a8a1c340a181608097348c1d482af07f60f4c02989791cae050407a401980be348c1fd83a5074e044c24140138b2e02a402f8d2303e60ea415783fb16be0dec01b831706ee004c3df83a502b603d40818d810886164c445848b116e05fc614401386ee348c157804b006e23b400c81ed06f2004c130840083170ddc0f983d300a6395c64a810f0f06179c0b7414385061bac28b84f2822716cc2cb84871a56044c140886b028505664d38158830b27d427889a70a1d05e60388b1a80bf068402f4173830a05e2093c1270b3105c60628cf70a1d01e63dd81a70f7d0056129822300f200520b3c171076d049e0b681670b2d03661f387070f7d017e1c3805e813f09442ce4061882a048202fc127143a0184093805f0b8e036404f83d707b20ff204fc439019a0c8c18f81d706f9017e0308127013e017c0c580cd08722b941e389e302e60cf42d9859705c227443728403169e068c1a2418b93ea0cf2093c09f00c20f9c68b409f831607bc0308e51196e1c1c1fd819307520abc1db869b0f7e04f424183a5138622dc45a88a7165e0e2c6b5811906060312030c05307a6017c15783fb07d201840f98e57182205044b6891d013e0cf40f9805306ee16cc2cb845d1819027e0308e5700be0ddc0f983d3055e0fec1f48c1112d624bc4b9880d021e135c0298c9503260f9c3dd8cb707d22d7c1d283c7083a0a24241818f013e049a030c34d067a0fec02f8193196e0abc1f483d31a0637b44b9880d12da247402983d306ee384c1d48191083a0e943df876d16921dc426280cd09ee16741e1800908ba1a8c0a0899480bf017c6a2870d064209941e389e302e60acc170405f87a6017c0f982af07f60fa46088973101a018419e89f50b6603342cb827f0bb101861fd8193196e0c941f384830f760e944f189c3055a0ea202fc7170d360c843df805f00c20c6c4e541bf8d8e34a20d3cb4907cd0686109834d085505c65a4817083270e1c1b9818b9c260cf20c0c34307f505fe1d28ddf0836107427d817983161dca05cc097017105a6394816080ab32545af8cb706ee0f4c029873100a90586031859902b61efa095c6d300a62d7c36e82310dbd048e1578483027a36d2023c7e1008e081430a896082230f943e7812b12d6091449782e8811f1a8c4aa40738296216a023c3c306ee1a8c36980530cce217419e845d08ae16cc2cb401d8da601cc09181f3003a0684023847b0301011e3f282e307861a9c0b4854b0a320b9c08883c11a46120c176833d03421d6c36980530cce16fc32b861509e20a642b7894712d636cc3b0820507be0b041ae82ae803b32dc02386170039011e21f8cb70da601cc091875b00a62d7c3e2896b118224bc1748241003a15bc302808f0bde120c08c83c1074100760f986d300a605a40b0896b125e0a9426b896d17aa247421f81230cce146c30a801d1a460f443df872106ee0ad460686771876312c22b82190022100200ec1f30da6014c0b4816112d624bc15284d7018a046428d861500e60ba44b8891512da2f54446891d087e32dc091875b0cce13ec208801d090610cc3908377056a30345d886771876312c22b8401038607c4160804706e208d200ec8a716be09141258c47003a09cc2e282c3186d058621f81f317920cf430a851b0a2a10cc2418cf100d1048e369805302462e2c0f9873102c210fc4a38945125e2cbc1528bc909ae0b22055c6a7015505a63698053001600cc0918b8b03e61cc4152892f128e05860f98cb7087e047c119415d886610d2091c7e50342048a0acc9d10b3905563098179120d05463db87bb0522146c2878b110d95041e277851a81cb0eec191831f06ca05fa04ec05307a6002462186671c962f0425586dd05d2187414f844d013901f609a807d0e12034a03ec4e50dc9016e1fa874b0402041a01bc037093e2d9c3f18150806f00dc5b3401780b6005a01bc49f006e38fc24f815100fa05a4072803706760cf402f81e9018e10dc3df40c78b86011c6d2821e811b1f94063808d0ac223e2090c7d3180102c62d487d30c2e15bc30283631222243c48688f511822cbc2c485ed1792)) (q (ReplayFast.packedGroup 6 0x4215801907f601cc19e81f30e6a1c341db8d2300d225b4036c0050f8d01a644688f50eb601b42b7870d001635140598ddf00d21174049846b14de0ea2034cd4303862fb40344073867a001419e837700021d6c229841503e60f0c1fd8b5f003210ac005873500e6348c05284f10a1e04642048483013e028a052c65f0e6a15bc3e3896d12de25cc48e88f517aa216c5ff880d164a10c41788305039a0bfc2c840a380be01e4278850f020e13941e4825702720cdc069839b057a083a039c3770cbe07cc39a833d00021d6c22980190856002c05187c712da247460686ef012215bc03940a38002002c1db809f8e6a1bbc6068b4b1231024e2df848d08fa1b9474d8e871a9601dc1e785450b49024602f808b86061a6a03cc4f100be143c181813500c501b638681b10f7e033c1818dde80330f4c19e801903e61ccc215800107f6120c5fd896b0f3a014c09e8057925e0a64152803589ae017a00cc42b00020cf402983d303e6395c00c803500ae0f4c0f9842b0f3a348c0f782af18220bac14c896a80af0f0c35383c700021e743ad856f07860fec5af800b03de30444b6896f165e23d44218bff015a1d743af8bd10a9e1004396846b06e60ea40078173015203e4257858e8033395c000875b03e60f4c02983fb067a0dfc215800b082a114c1bb8c95132a246448d892d128e17fc39584d700ae348c02f856f132a246c4a38919125a2cbc42e82ef0031017e278851a80af0f4c0f983771cae014c20a800100161d6c2298995123224b458d8241165e10ac6a983df182100d627880350a1e0e5401fc1351bc900d66ed80350f7e146c2878ddf07960e5c246813909ce13a419b813b06aa0e7c329403584fe1ed4049401997923044399852502d605e2009c58501a212d2000c0010426006421540018002004c01a803f0e1a32d471383e6807f000401a805f1a460fec02983d30012199c01f848305da0f942048bfb0282042c4b6885b09ae365c2f5816c807f000401a80131bb6039c1f34035802632dc02f8d2307f6000402b870d196a0f9c01f848305da0e9c1f2806d083225ac453838904821bac37385170ed200d4344848709e501b602f8d2307f600fc24183a705da004c0008057196a0f9c3868d451852027c23f833d00da1e7420083fb07ca03bc05788970e5e229c69e406d8e1a1ae41958a7b183e04cc59e850f1a72380417a403f8026000402b8cb507ce1c3465b805f1a460fec01f833d0f3a0abc17581e708021ae434484870e6d015e02f8d2307f6014c1e9805709060bb41f2800917f6199c0a08409021625b442d811909ae17ac062405787a60f0c02f833d00da02e402b406d80be348c03683fa80af004c0008ddb07ce002402983d30cce32dc1e1871700ae08944b5892f0dba0cf402f8d230d7200d460f80910f3a00cc1128973101a25b444c888d07f62d7c0f782af1a16022c17581ff197e029202bc0130002002419e83d300be348c1fd805700db10043558ab700d1012e17783148003012c009805f0af20ddc65b833d00021e7401b806c8003000419e85b500be348c1fd804b09060e9c1f283770b3202a403c86150f9225b4446879d020501e62c084770b6a166409381e90a1e046472980a30ea604bc20482550351012e0008013067a07a46ef804b01b218e2025c001067a004c65b805f07f60c5c64a804b0c2e01e44b68973111a2264406879d0c2e0f4c0298d2307f62d7c01b81ef055e022c1758d8b09c632fc2bb800903fe0294085407996e601a2025c5b500be01e402540c38cbe138a025c04b0b0101e62e7811f0b32377c0648078812704d41ce403f8c720f9c38387bf017e377a000c001067a017c01f8377012602e63ce8036812715e402f8013196e1e74036c61707f6120c1f28d23074e268c15780c30c3e25b44b58973026e226424a880d012602e41f18348807f000419e805f062e004c2bc80ff0c2a00fc20b83a916be0fec6918377090632dc1a58191074e343445c88bd111a24545d38c0f039e040201fc03f19b227440b64001867a1e7419e805f062e01b407a837701b616e40798013196e348c1e183fb0c720f9c3838037055e07bc6b582eb12d6000427d8ddf02c2095c32f86a307ba166c20081c30525000601b83fb1a460abc6b58973101a0bac4b6888d197e15e432f800081b7004c65b805f1a46036c1e140f580da0cf402f8317002615e41e1837700a60f4c64a8cb701ea03cc3ce8d2307f600dc15781ef1ad60bac4b6896f12e622344068cbf000211a426c85530c0e213a07ac06d002632dc02f8d2307860cf418b80db882e0ea43ce83fb03220d2c30b8b5f055e07bc6b582eb026e036c07a896d12e225cc1d8888d113224544068d2f029a108462c81ca80db004c19e805f01fe141417a81130c2a0c5c5af83fb0786348c1bb805307a6325465b81d512da25c448e8843122a01b420b8125075101b602f8d23007e3364064845d00f219f41d28ddf039e13ec03641258af20d2c0c88643024a03e405488330b3a040422e81cf0cf9049625884af1329044e31c825d07ce06fc38383031bc1040631f850702a903fe0a1850f0a3616e40ac40eb93ca120a061c3fb02060abc1148888817f0c0c062807d80fa04e43634013870e004a00ac5970902030c4d381008027004c2e580eb002a1f842b2865d033a) (ReplayFast.packedGroup 6 0x1a2012c023005a0f4c157804b12da2f540948899111a00041fd800b009e348c6c5802503f61002012c717183e02f401287be809f008c0168717076d012e0028213001201fa023c8c10ade17b401a84df0096212a01ac56f166600d2012c3a517da05c46694023800a000465b875b00060f4c64a8023004a0cf42d4803d8f3a001465b80010eb618142b7861707f62d7c01687590426002c0f782af0f921324271896b12e2120c69188c1125e334401e8915078e08dc1f985ed0232137c26e83a10596090420987470dbd00960028cb700021d6c0118377005a000c1fd87590426002c302856f0c2e0f4c5af8009044a328447b801f12da25ac4b8821b013623d449789151776162415882e9079a18f4232823f036e090c24b402387a60ddc64a80050002000c3ad8cb707f62d7c109800b001200942d5838703de0abc03f8047185625b44b589730ae215cc2bd891d113224bc406867d05d206bc13585cd051a008c41d8879089e1b34685803107c6263a023c00504260004005804700da348a012c3d3000a000c64a800900a20cf41bb879d00021d6c2b9878f000a32dc1fd8b5f005a1d64109800b03de0abc03f80af185625b44b5897112e6247444c892f122a2034174807b01e6009469180370d9a342c14581ff0b9a20ec4428031031201ca012c57316be1d6417e804f0906091412580230b9a2c8c33e88e90d4611b42bf844b004901ee157878f07f62d7c1d4837303220634145807303fe173444240518012325400280010426002c19e80511a461e74036c2af010a01fa028c00500060f4c64a8009067a1e74023c00504260004005807f12da25ac42d892f027a0ba41e38241074204d4023404f86d637e201ac8c10b1a02541f9402d800a0f9c0168cb5006a00043ad81f3000a32dc5af802d0da6084c0058377056a01ec03686050ade1f140bb896d12d625bc00f809b123a23d45ea805111822ffc61d89510b2217b4617804f036614b40a2844d134901b603d833d000a0fec01686d307ce084c68b806d005a00141f3863880f70ad41bb803500021d6c0f98005196e0fec01683e70426002c30a86170c36187468b8d2300f6120c0d681bd1bbe00b400283e7197901ee32f83e504c60bb41d3896d12d625bc42d891d111a2f544538bff0ae215cc2078c3b071230bc14f822a80db120c1f2879d02f500b619e879d00a607cc002821307f6395c1f383d3005a01b44b78bff057e10044b5892f05d225c448a896d17aa2234000800b0eb619c43338cb716be07bc1578cd100f61a9c1e180911bb6120c09e8123049609142e2886103a6024c2be845b092202041888d22812733f4076860f1191024630b861b0c3a376c241813d049219b4060407b8cce2ef40ec8bef00f63114101406d97f6376c241402d87a6199c0028e5700a600043ad81f3196e0fec5af821300160ddc15a82b703b201b44b6896b12de25c448e8bd5125e2ffc4ca80df0cee2fbc2de82e9054a1c3c3af872b035e038411688cd10c621dc46280fd0a7e07444c78b8d016a0ecc016406d800a084c19e8e5700d901fe0f787c680f30f1c3dc4047800a0f1c0b34005870e0012007c56f07a6199c1f2805316be04446d987cf0c1a0be417d896b125e04aa002c0051ca200143f08d1107a60abc000875b000a002c0078483027a0cf403c856f053225ac02340798fc200662788150801f375c002c33d0f3a07cc1fd833d000a00642158001001607bc1578735001e348c01b82eb022a100435f80790e1a1f1c53d87bf12da070c1d28c6480f3014c1e98c1100ae25aa007c1f30e6a07bc1fd8005003210ac007870d0f8e0edc4b684830e4e226407786bf0801003e15781ef03e6006419e85bb000a10ac000805307a630444b6896b17aa015c5cb813d08020f1c00086bf0922079400780d110e20e844358281168601fc4368337047205f42d284bb0c6e12d4348406981de1002002c33d0f3a01e41bb80010eb607cc1fd833d000a0064215800b006e01a45728091076e1cd432f856f027a31e40844079867a1e741bb80010eb607cc1fd8019067a16ec215800b055e01e4241813d0cbe1b644b6889917aa216c5df89510ade035424984f10b4901e615781ef06ee00043ad81f307f62d7c00c8005067a0ad4254842b001601e42b787350f8e25b44b5896f12e624745ea88c117fe203432f833900b6254461d8c4510b6334417f804f05d614b404986210bda0fcc028844d023a03ec33a40938cbe072c0fe886108ca19ea03cc0790e2a028a039c4211af21072034c3731c820d0a01ac73503e500162158001000a0cf41fd83d303e6395c1bb8c95090601a469183e5021e08ec01a40698002006400283fb090632541bb8e570eb607cc1e98053095210ac31a800b05fa0ad41f28bfb021e06544b6896b12de24744978bff01be19dc58d875d0e5614840d7855a800b014c00c833d1cae0ad464a81f306fe12a421583fb07a607640028c110cfe01ec4b6896b12de12745ea892f17fe233407886df0e5621dc4c740198002002c00c83fb03e601cc3868735067a01a424183e504c625b44b5888d114e024c69182ed074e0e24120879d0dd60abc24682dd17d9024e0f9873507f601a4241826312d6229c1f280730002006455c839f067a07946a1848d1a8a1c34375824109060e940a5838880d3))) (q (q (ReplayFast.packedGroup 6 0x15c44b8925027e30ec622801d078616ec01383a917ea00642b7800310b62174275893108ca09b415882a500ea01bc0388db2803300043f28018803b1fd4047891900be24b41af4017802a16cc01240158f3a00540068e5707a6014c21f8cb71a4607cc0008037055e0bac025804307861afc01a8371003a1354031819b002d00d6333875b00160abc1758671042e10fc0f98b5f075200d424183ef19e206344b6896b03fe223442d892f0b8a1a74174886104f900d665b86670eb60abc17583a90082116c21f81f316be0004208837f007e185417a8bc9052a25b44b58971111a24bc48a869d130e0ba407b826b0069010e72b83d300a6010c0f9404b855e00540068e5707a6014c21f8cb703e6053c1e180438d4e2ef44a28b2f008900563ce81f306ee003472b843f07a632dc00a875b056e0f0c18b8c9500a6348c15782eb056a06640cf816e808315bc3028164802b1e742bc8377062e003464a83d31cae014c21f8d2303e6000415782b502de010425485b503d223e40218169002a1efc02e83710349010e02983d303b232dc5af80550c2e15dc2ba849d180623340ff82ca808332dc0f983c301560ddc65b81f30786105407f8615024100363ce80410e1a003421f804300160572021c2af006e01040068401087e32dc0f980690c2e010c24183ef130225b444c8bd502a5010e020870d086501063ce8d23001a10041bb81cd011207cc01b82af05d601043ad81fb0cbe30ec320892480830abc1bb84011a4607cc03985b50e6a0832006c79d00961d6c00582170da610fc65b8d2303e6000401b82af0e6a01f4338870d001a00c424186d912da25bc4468bff12be010c079807b07861a9c0f9873516be0004208855900822ef4261860f00c9010e3ad80430751003630b80b10f8a0f0c4b686bf11ea1a2460f8c8308f20ea403b800c80fb07cc39a82eb087e32dc5af8377056a197c0cc803109060fbc36c818d12da25bc0ff891d111a216c5ff840f12be1714187404b887e000402581ab0f3a0abc00d8015800207a447c85b506ee0c5c0f985810b321efc22e80150dde30342418919165e1b6203dc00106e21edc3df83d5086e031a039c01b000101b60008367044e1c8421940698002012c6a288f9090e0c0c22040438086261a028c00107a22dd4098842d073a04d413f8432809f00041e885f30f7d012e386800108aa006a01fc001078200fc287404980020f440668438808f00041fc8b86807b15bc30284448077304439983df014e2c6a01cc001078231040008ae318be03440f54035828e038a018c00107821efc21c803b09de1b8c1728b86805b00040f48104804f00040468d050175009600087e504e1007e00083d11b19003e5e48c110c2a0f7c28d83bd1bdd002606b8000800b00043f28b791a0a1edc5ac87bb052237bc47c816d0ad5000e6b786de80030e1c0048005042600040058003006e2d7c1fd8cb70eb60abc69186170c0a35ac2b782eb11e604dc271896b053a06d446085ed07e6114404c8163091e20fc018400380060094004802d0e0e0014000800b05fa2da468b818107f632dc3ad81ef055e100430b86051ad615bc4b6896b12e2226446089150bde17b4024811909ae0ea43758a8112d20784363874d0e4e1a240e080ef02be0f1c438845d001e07e41d68083003e0f0a012c009000a084c000800b004e009465b875b06ee0abc30b856f0c51009e109800b07f632dc3ad8377055e348c30b856f018500960048003000a000400582fd07f632dc3ad837703de0abc24186170c0a15bc6b583c712da25ac4b888f51182245421485ef00920f0c08c83a910e219bc4358b43081a057c0be801f0b1a003c054833b063d007e2d3833d0b4a128431d400f92da226447a896b0ade086c2c68035012e02da004c003005a0014109800100160024012800f003e03ac3ce800f0e0e1ae460f8ab914f61a240ba8b3d08f20cac27781330f7e143c34280390c6500960018009005a1c1c00282130002002c012801f1a4600dc1fd82af09060e9c01386b9183e2ae453d868902ea070c23c832b181e04cc444850f165e0f1200fc7071a2e1c9c045896880130e1c1bb80010eb60fec00186d3000a084c00581ef055e0024691803705d6007c0128483074e1f2408d896d12d625cc44688a7101a197c5f68c17197e30dc6688c3e804b00b40018707017e000c4eb802c803f0abc0048d2305d600dc0f7837700021d6c0028cb707f62d7c001802d0eb2084c00586150c36187432f802509060a9c1d3801f115222e44b6838908362fec1518269032e0aea012c70700fa143a004c2af03de00b40018707000a084c004848303ba0c0c3df83a500461f2408b896a804718540d6401f9132216c34181ba801f1c1c03e80bf094e377c1ce83a1080a095c19b806309de00ea004c707076d000e0028001196e1d6c00183d300120cf42d48667007a008a004c3d3000a0004001875b196e0fec5af82130016008c30b86050ade007c6918009044a003c650896b12e2011c48a83cc803f1d6c2b78cb70c0a185c1e9800b0012199c112800f1942007c4b58483023224bc1e3853d0dbd008e1c383fb005a008c38b8671000a084c000800b009625b44468025090604f40278d23006e27941d3830d03860432027c04b12da00942418023005a22641fd871716da) (ReplayFast.packedGroup 5 0x46400b806d00a1005e302861707e6347c5e4401380020f444388059085a20b2005c00308020e1c157800b00020ddc009802f03e6022421f8017027a120c00f8735045d007e000802f000602240f98401055e1e2c39a836f0db1005e0098031001a0004009802f07a210fc3ad8cb7001618142b7803d11e2005c054858d0996116a00bc0010c2e1d6c30280e50ef204641b383f3007223041ef8c86802732541e9805306ee1d6c65b800308020e1c1578b5f0016003400381f3011210fc72b8017002604f424183ef030633c408785510aae25b44b580150cda33440e383188027000c044800b00020f4400e81c30d620c7419180d110e210b410a801300f1007600a86770f7a00ea00bc00703e61d6c65b80030802002c000800d07a2181430b8bc918961e0c4b582cd08da24bc6db80dc801b007465b800308020e1c1578001001a007c017870d030e01a40f9843f0d3e185c00b8483086a26043c2896d17aa0d8200fc00d196e000c2008387055e0f4c00381f3087e395c1088044801b00040068d23000610041bb81cd196e014c1e98c95000e07cc044843f1cae06e406580151232248c496809c803b0004006800b0006007424189e5000e10fa00ec33d070e0abc65b8d23001600741e9801903e610fc1758003080200dc59c875b0ae215cc15782eb000610041e9801903e607dc029800100d6013401081fb03b2010c492892b07ee125c0f1888b10e6071440a869d1849006600087e30e2e006200ec001003a0036017800d067900763ad8d23070e0abc0018037000e0f4c64a805308020ddc0e682eb196e2d7c0f98089087e395c0fb8029037200543208c5d0f8a15cc2b88921128e186c24b88930dda021c05a82c6803703a44b5401998ae000200bc0a1000100564b6896b123a24bc33b80330bfd000e19e8003000f2e2c00040038006007c0018015087e005c02983d31cae001c15a802d00230ddc65b81f3078600445de82c9128e135c49785fe80230ddc0f980610785001e00b8c950002000c72b805306ee005421f8cb706ca07cc10b84110eb6353c1e1801102620ad400340178006000400b802d0035005e1bb800100060f4400a843f196e0d940f982170822002c3ad82b5002e12a4008845b003200c4003c79d09060ddc32f87350eb6002c5af82af027a2b8402d896d12d625bc4b8891d11aa2f5442d8cd117fe24544a88c3b188a15c40038d7507e1006639a8617033218143e28afb0c99005e1bb865f03e600041e8873507862edc6a740158012000e000801516b200540008d050f3a005c3ad82b5002a0f4c64a8e5700a60ddc18b8d2303e62d7c01b82af05d6)) (q (ReplayFast.packedGroup 3 0xcf2006c003080206e448c806716560abc023848280170034005800f009e32dc008833d0c2e008c16480490d3613941ba4011801a002c000800f171610fc0158387009e000c24c400f801a002c027800d001600041e880030026001c67681f301122d843df805307a60ddc64a87330022005c00a801b001d005e09385b506790056399801d001e070c4b5882d125e10b405386de80270f4c64a837700a632dc00184010c2e001c0f98089087e2f24625896d002a2f5410c846e8017000400683d1001635140018401070e0abc1e980130906001c0f9843f042233c2009c3d300161d6c65b800d16ea00643e881f30026) (q (ReplayFast.packedGroup 2 0x400587e500060c5c0068d0516f210046918377080e120c0e682ed000e07cc00281b9005224644908b2f125a224c19e89f51cae17fc0548b1b0bce0c4c1c087ce801b00040058d05000e0ddc3ad8d230006022418b8c9503e6000c20083d30372246449680530016395c2ff8b1b09ae0904006856f00be) (ReplayFast.packedGroup 0 0xb670002002c5ac800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h43 h51 h60 h61 h62 h63 h110 h122 h123
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u51 Z916 51),(R Z4010 u60 60),(R u51 Z916 51),(R u51 Z916 51)⟩,Z1566,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3534,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4093,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1730,Z2579⟩,⟨⟨Z557,Z3735,Z557,Z557⟩,Z1272,(R u6 Z1914 6),(R Z2778 u62 62)⟩,⟨⟨(R u71 Z732 71),Z3908,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1430,Z2126,Z2910⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3380,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z966,Z4033,Z966,Z966⟩,Z1612,(R u63 Z2398 63)⟩,⟨⟨(R u65 Z396 65),Z3582,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1124 7),(R Z4121 u62 62),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1774,(R u51 Z2648 51)⟩,⟨⟨Z592,Z3783,Z592,Z592⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1962 7),Z2796⟩,⟨⟨Z784,(R Z3934 u60 60),Z784,Z784⟩,(R (R Z1479 u89 89) u125 125),(R u123 Z2202 123),(R u123 Z3083 123)⟩⟩,⟨⟨⟨Z162,Z3433,Z162,Z162⟩,⟨Z1004,Z4051,Z1004,Z1004⟩,Z1637,Z2459⟩,⟨⟨Z453,Z3620,Z453,Z453⟩,⟨Z1163,(R Z4145 u62 62),Z1163,Z1163⟩,Z1836,Z2690⟩,⟨⟨Z633,Z3817,Z633,Z633⟩,Z1378,(R u71 Z2000 71),(R u51 Z2818 51)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3960 u43 43),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1511,Z2257,(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3488,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z4073,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1696,(R u57 Z2493 57)⟩,⟨⟨Z501,Z3671,Z501,Z501⟩,Z1210,(R Z1874 u5 5),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z688 7),Z3866,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,Z2048,Z2882⟩,⟨⟨Z882,Z3986,Z882,Z882⟩,Z1535,Z2281,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,Z4017,Z929,Z929⟩,(R Z1583 u127 127),Z2333⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3563,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),Z4098,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1741,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z569,Z3749,Z569,Z569⟩,Z1283,(R u6 Z1921 6),Z2782⟩,⟨⟨Z749,Z3913,Z749,Z749⟩,(R Z1450 u61 61),Z2138,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3386,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z978,Z4037,Z978,Z978⟩,Z1617,Z2413⟩,⟨⟨Z421,Z3593,Z421,Z421⟩,⟨(R u7 Z1130 7),(R Z4127 u43 43),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1799,(R u51 Z2654 51)⟩,⟨⟨(R Z602 u5 5),Z3789,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1344 u59 59),(R u7 Z1973 7),Z2802⟩,⟨⟨Z790,Z3942,Z790,Z790⟩,Z1483,Z2234,(R u123 Z3087 123)⟩⟩,⟨⟨⟨Z188,Z3443,Z188,Z188⟩,⟨Z1019,Z4058,Z1019,Z1019⟩,(R u1 Z1644 1),Z2468⟩,⟨⟨Z460,Z3635,Z460,Z460⟩,⟨Z1172,(R Z4151 u62 62),Z1172,Z1172⟩,Z1842,(R Z2694 u115 115)⟩,⟨⟨(R u6 Z648 6),Z3828,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1386,Z2005,(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨Z854,Z3965,Z854,Z854⟩,Z1516,Z2261,(R u63 (R (R Z3234 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3496,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1060 6),Z4078,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1705,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z507,Z3690,Z507,Z507⟩,Z1215,Z1883,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3881,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1414,Z2060,Z2890⟩,⟨⟨Z892,Z3994,Z892,Z892⟩,(R u63 Z1541 63),Z2291,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z948 u115 115),(R Z4022 u43 43),(R Z948 u115 115),(R Z948 u115 115)⟩,Z1587,Z2342⟩,⟨⟨Z368,Z3569,Z368,Z368⟩,⟨(R u70 Z1103 70),Z4106,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1745,(R Z2593 u122 122)⟩,⟨⟨Z576,Z3760,Z576,Z576⟩,Z1293,(R u70 Z1935 70),Z2786⟩,⟨⟨Z758,(R Z3919 u43 43),Z758,Z758⟩,(R Z1454 u61 61),Z2142,(R (R (R u57 Z2929 57) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3405,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z993,Z4041,Z993,Z993⟩,Z1625,(R Z2432 u127 127)⟩,⟨⟨Z434,Z3603,Z434,Z434⟩,⟨(R u71 Z1146 71),Z4135,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1818,Z2663⟩,⟨⟨Z612,Z3805,Z612,Z612⟩,(R u123 Z1355 123),(R u7 Z1978 7),(R u51 Z2807 51)⟩,⟨⟨(R u1 Z804 1),Z3948,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1492,(R (R Z2247 u43 43) u60 60),Z3097⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3458,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1034,Z4063,Z1034,Z1034⟩,(R u1 Z1659 1),Z2481⟩,⟨⟨Z469,Z3651,Z469,Z469⟩,⟨Z1181,(R Z4162 u60 60),Z1181,Z1181⟩,Z1849,(R Z2698 u115 115)⟩,⟨⟨(R u70 Z661 70),Z3833,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1399 u60 60),Z2019,(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z866,Z3972,Z866,Z866⟩,Z1520,Z2265,Z3264⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3512,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z4083,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1716,Z2541⟩,⟨⟨Z526,Z3707,Z526,Z526⟩,(R u57 Z1226 57),Z1895,Z2754⟩,⟨⟨(R u71 Z717 71),Z3885,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1418,(R u57 Z2072 57),Z2899⟩,⟨⟨Z898,Z3999,Z898,Z898⟩,(R u63 Z1549 63),(R Z2300 u61 61),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3373,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,Z4028,Z952,Z952⟩,Z1608,Z2386⟩,⟨⟨(R u1 Z379 1),Z3575,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z4116,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u51 Z1752 51),(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z580,Z3775,Z580,Z580⟩,Z1307,(R u70 Z1947 70),Z2791⟩,⟨⟨Z775,Z3930,Z775,Z775⟩,Z1468,(R (R (R Z2166 u105 105) u110 110) u122 122),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3417,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1000,(R Z4046 u62 62),Z1000,Z1000⟩,Z1633,Z2440⟩,⟨⟨Z443,Z3616,Z443,Z443⟩,⟨(R u71 Z1153 71),Z4140,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1828,Z2686⟩,⟨⟨Z622,Z3810,Z622,Z622⟩,(R Z1369 u89 89),(R u71 Z1993 71),(R u51 Z2813 51)⟩,⟨⟨Z814,Z3953,Z814,Z814⟩,(R Z1507 u62 62),Z2253,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3472,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1041,(R Z4067 u43 43),Z1041,Z1041⟩,(R u65 Z1679 65),(R Z2485 u110 110)⟩,⟨⟨Z477,Z3663,Z477,Z477⟩,Z1196,Z1860,Z2706⟩,⟨⟨(R u70 Z673 70),Z3840,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1404,Z2028,Z2859⟩,⟨⟨Z875,(R Z3976 u62 62),Z875,Z875⟩,Z1526,Z2269,Z3284⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3521,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),(R Z4088 u62 62),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1722,Z2564⟩,⟨⟨Z553,Z3713,Z553,Z553⟩,(R u57 Z1234 57),(R Z1904 u69 69),Z2760⟩,⟨⟨(R u71 Z726 71),Z3902,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1422,Z2117,Z2906⟩,⟨⟨(R u51 Z905 51),Z4006,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1561,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3328,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z919,(R Z4011 u62 62),Z919,Z919⟩,Z1571,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3545,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z4094,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1731,Z2580⟩,⟨⟨Z565,Z3737,Z565,Z565⟩,Z1274,(R u6 Z1915 6),(R Z2779 u62 62)⟩,⟨⟨Z739,Z3909,Z739,Z739⟩,Z1436,Z2132,Z2911⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3382,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z973,Z4034,Z973,Z973⟩,Z1613,Z2409⟩,⟨⟨(R u65 Z399 65),Z3587,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1126 7),(R Z4123 u43 43),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1777,(R u51 Z2650 51)⟩,⟨⟨Z596,Z3784,Z596,Z596⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1965 7),Z2797⟩,⟨⟨Z786,(R Z3936 u62 62),Z786,Z786⟩,(R (R Z1480 u89 89) u125 125),Z2214,(R u123 Z3084 123)⟩⟩,⟨⟨⟨Z163,Z3434,Z163,Z163⟩,⟨Z1008,Z4052,Z1008,Z1008⟩,Z1638,Z2460⟩,⟨⟨Z454,Z3623,Z454,Z454⟩,⟨Z1164,Z4148,Z1164,Z1164⟩,Z1837,Z2691⟩,⟨⟨(R u6 Z635 6),Z3823,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1380,(R u71 Z2002 71),(R u51 Z2819 51)⟩,⟨⟨Z845,Z3961,Z845,Z845⟩,Z1512,Z2258,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3489,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),(R Z4074 u60 60),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1698,(R u57 Z2496 57)⟩,⟨⟨Z503,Z3675,Z503,Z503⟩,Z1212,(R Z1875 u5 5),Z2736⟩,⟨⟨(R u7 Z697 7),Z3868,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1411,Z2049,Z2883⟩,⟨⟨Z884,Z3988,Z884,Z884⟩,Z1537,Z2283,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z4018,Z935,Z935⟩,(R Z1584 u127 127),Z2334⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3564,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1099 70),(R Z4099 u60 60),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1742,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z570,Z3756,Z570,Z570⟩,Z1290,(R u6 Z1924 6),Z2783⟩,⟨⟨Z751,Z3914,Z751,Z751⟩,(R Z1451 u61 61),Z2139,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3388,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z981,(R Z4038 u43 43),Z981,Z981⟩,Z1618,Z2415⟩,⟨⟨Z424,Z3596,Z424,Z424⟩,⟨(R u71 Z1139 71),(R Z4128 u43 43),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1803,(R u51 Z2657 51)⟩,⟨⟨(R Z606 u5 5),Z3792,(R Z606 u5 5),(R Z606 u5 5)⟩,(R Z1345 u59 59),(R u7 Z1974 7),Z2804⟩,⟨⟨Z792,Z3944,Z792,Z792⟩,Z1484,Z2236,(R u123 Z3088 123)⟩⟩,⟨⟨⟨Z189,Z3445,Z189,Z189⟩,⟨Z1022,Z4059,Z1022,Z1022⟩,(R u1 Z1647 1),Z2469⟩,⟨⟨Z463,Z3641,Z463,Z463⟩,⟨Z1174,Z4158,Z1174,Z1174⟩,Z1846,(R Z2695 u115 115)⟩,⟨⟨(R u6 Z650 6),Z3829,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1387,Z2011,(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨Z856,Z3966,Z856,Z856⟩,Z1517,Z2262,(R u63 (R Z3235 u61 61) 63)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3501,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1063 6),Z4079,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1707,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z510,Z3691,Z510,Z510⟩,(R u57 Z1220 57),Z1884,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z706 7),Z3882,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1415,Z2061,Z2892⟩,⟨⟨Z894,(R Z3995 u43 43),Z894,Z894⟩,(R u63 Z1543 63),Z2294,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z949 u115 115),Z4023,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1589,(R Z2354 u62 62)⟩,⟨⟨(R u1 Z370 1),Z3570,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1105,Z4109,Z1105,Z1105⟩,Z1746,(R u51 Z2598 51)⟩,⟨⟨Z577,Z3761,Z577,Z577⟩,Z1294,(R u70 Z1938 70),Z2787⟩,⟨⟨Z760,(R Z3920 u43 43),Z760,Z760⟩,Z1456,Z2143,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3412,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z994,Z4043,Z994,Z994⟩,Z1626,(R Z2433 u127 127)⟩,⟨⟨Z437,Z3613,Z437,Z437⟩,⟨(R u71 Z1148 71),Z4136,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1820,Z2666⟩,⟨⟨Z613,Z3806,Z613,Z613⟩,Z1365,Z1979,(R u63 Z2808 63)⟩,⟨⟨(R u1 Z806 1),Z3949,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1493,Z2250,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3467,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1035,Z4064,Z1035,Z1035⟩,Z1661,(R Z2482 u110 110)⟩,⟨⟨Z472,Z3653,Z472,Z472⟩,⟨Z1184,(R Z4163 u62 62),Z1184,Z1184⟩,Z1850,Z2700⟩,⟨⟨(R u70 Z664 70),Z3835,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1400 u60 60),Z2022,(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z868,(R Z3973 u60 60),Z868,Z868⟩,Z1522,Z2266,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3515,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),Z4085,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1718,Z2554⟩,⟨⟨Z527,Z3708,Z527,Z527⟩,(R u57 Z1229 57),(R Z1900 u69 69),Z2756⟩,⟨⟨(R u71 Z720 71),Z3886,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1419,(R u57 Z2074 57),Z2901⟩,⟨⟨Z899,Z4000,Z899,Z899⟩,(R u63 Z1550 63),(R Z2301 u61 61),Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3375,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z955,(R Z4029 u60 60),Z955,Z955⟩,Z1609,(R u63 Z2390 63)⟩,⟨⟨(R u1 Z385 1),Z3577,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1118 7),Z4118,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u51 Z1758 51),(R (R u51 Z2618 51) u59 59)⟩,⟨⟨Z583,Z3776,Z583,Z583⟩,Z1312,(R u70 Z1950 70),Z2792⟩,⟨⟨Z777,Z3931,Z777,Z777⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2167 u105 105) u122 122),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3424,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1001,Z4048,Z1001,Z1001⟩,Z1634,Z2444⟩,⟨⟨Z448,Z3617,Z448,Z448⟩,⟨(R u71 Z1155 71),Z4142,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1829,Z2687⟩,⟨⟨Z625,Z3811,Z625,Z625⟩,Z1375,(R u71 Z1994 71),(R u63 Z2814 63)⟩,⟨⟨(R u65 Z821 65),Z3954,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1508,Z2254,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3479,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1043,Z4068,Z1043,Z1043⟩,(R (R Z1687 u105 105) u113 113),Z2486⟩,⟨⟨Z480,Z3665,Z480,Z480⟩,Z1200,Z1864,Z2710⟩,⟨⟨(R u70 Z676 70),Z3841,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1406,Z2033,Z2875⟩,⟨⟨Z876,Z3980,Z876,Z876⟩,Z1528,Z2274,Z3301⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3522,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),Z4090,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1724,Z2565⟩,⟨⟨Z554,Z3715,Z554,Z554⟩,(R u57 Z1235 57),Z1905,Z2765⟩,⟨⟨(R u71 Z727 71),Z3904,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1424,Z2119,Z2907⟩,⟨⟨(R u51 Z907 51),Z4007,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1562,(R (R Z2324 u105 105) u110 110),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3331,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z4015,Z925,Z925⟩,Z1572,Z2330⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3546,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1093 70),Z4095,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1733,Z2583⟩,⟨⟨Z566,Z3739,Z566,Z566⟩,Z1277,(R u6 Z1918 6),Z2780⟩,⟨⟨Z745,Z3910,Z745,Z745⟩,Z1442,Z2135,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3384,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z975,Z4035,Z975,Z975⟩,Z1615,Z2410⟩,⟨⟨(R u65 Z405 65),Z3589,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1127 7),(R Z4124 u43 43),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1795 u115 115),(R u51 Z2651 51)⟩,⟨⟨Z599,Z3786,Z599,Z599⟩,(R Z1321 u122 122),(R u7 Z1967 7),Z2800⟩,⟨⟨Z787,Z3939,Z787,Z787⟩,Z1481,(R Z2218 u105 105),(R u123 Z3085 123)⟩⟩,⟨⟨⟨Z164,Z3439,Z164,Z164⟩,⟨Z1013,(R Z4053 u43 43),Z1013,Z1013⟩,Z1639,Z2461⟩,⟨⟨Z457,Z3625,Z457,Z457⟩,⟨Z1168,Z4149,Z1168,Z1168⟩,Z1839,Z2692⟩,⟨⟨(R u6 Z638 6),Z3826,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1381,(R u71 Z2003 71),(R u63 Z2820 63)⟩,⟨⟨Z847,Z3963,Z847,Z847⟩,Z1513,Z2259,(R u63 (R (R Z3232 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3491,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1055 u69 69),(R Z4075 u62 62),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1701,(R u57 Z2497 57)⟩,⟨⟨Z504,Z3686,Z504,Z504⟩,Z1213,Z1879,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3875,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1412,Z2054,Z2884⟩,⟨⟨Z886,Z3989,Z886,Z886⟩,(R u63 Z1538 63),Z2285,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z945,Z4019,Z945,Z945⟩,(R Z1585 u127 127),Z2336⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3566,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),(R Z4100 u62 62),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1743,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z574,Z3758,Z574,Z574⟩,Z1291,(R u6 Z1925 6),Z2784⟩,⟨⟨Z752,Z3916,Z752,Z752⟩,(R Z1452 u61 61),Z2140,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3390,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z988,Z4039,Z988,Z988⟩,Z1620,Z2419⟩,⟨⟨Z431,Z3598,Z431,Z431⟩,⟨(R u71 Z1142 71),(R (R Z4129 u43 43) u60 60),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1804,Z2659⟩,⟨⟨Z607,Z3801,Z607,Z607⟩,(R Z1346 u59 59),(R u7 Z1976 7),Z2805⟩,⟨⟨(R u1 Z795 1),Z3945,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,Z2238,Z3095⟩⟩,⟨⟨⟨Z190,Z3446,Z190,Z190⟩,⟨(R Z1025 u5 5),(R Z4060 u60 60),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1653 1),Z2470⟩,⟨⟨Z466,Z3644,Z466,Z466⟩,⟨Z1176,(R Z4159 u60 60),Z1176,Z1176⟩,Z1847,(R Z2696 u115 115)⟩,⟨⟨(R u6 Z651 6),Z3830,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,Z2016,Z2835⟩,⟨⟨Z860,Z3970,Z860,Z860⟩,Z1518,Z2263,(R u63 (R Z3236 u59 59) 63)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3505,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1065 6),(R Z4080 u43 43),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1710,(R u57 Z2505 57)⟩,⟨⟨Z512,Z3694,Z512,Z512⟩,(R u57 Z1223 57),Z1886,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z709,Z3883,Z709,Z709⟩,Z1416,Z2062,Z2896⟩,⟨⟨Z896,(R Z3996 u43 43),Z896,Z896⟩,(R u63 Z1544 63),(R Z2297 u61 61),Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z950 u115 115),Z4025,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1595,Z2382⟩,⟨⟨(R u1 Z373 1),Z3572,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1110,(R Z4110 u60 60),Z1110,Z1110⟩,Z1747,(R u51 Z2601 51)⟩,⟨⟨Z578,Z3762,Z578,Z578⟩,Z1295,(R u70 Z1941 70),Z2788⟩,⟨⟨Z761,Z3924,Z761,Z761⟩,Z1457,Z2158,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3413,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z4044,Z998,Z998⟩,Z1628,Z2435⟩,⟨⟨Z440,Z3614,Z440,Z440⟩,⟨(R u71 Z1150 71),(R Z4137 u60 60),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1824,Z2684⟩,⟨⟨Z616,Z3808,Z616,Z616⟩,(R u123 Z1366 123),(R u71 Z1988 71),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨(R u1 Z808 1),Z3950,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1505 u62 62),Z2251,Z3199⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3470,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1037,Z4065,Z1037,Z1037⟩,(R u65 Z1670 65),(R Z2483 u110 110)⟩,⟨⟨Z474,Z3654,Z474,Z474⟩,⟨Z1186,(R (R Z4165 u60 60) u62 62),Z1186,Z1186⟩,Z1851,Z2703⟩,⟨⟨(R u70 Z667 70),Z3837,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1402,Z2023,(R (R Z2857 u115 115) u127 127)⟩,⟨⟨Z872,(R Z3974 u60 60),Z872,Z872⟩,Z1523,Z2267,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3517,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z4086,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1720,Z2562⟩,⟨⟨Z528,Z3710,Z528,Z528⟩,(R u57 Z1231 57),(R Z1901 u69 69),Z2757⟩,⟨⟨(R u71 Z721 71),Z3897,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1420,(R u57 Z2081 57),Z2902⟩,⟨⟨(R u51 Z902 51),Z4001,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u63 Z1552 63),(R Z2302 u61 61),Z3318⟩⟩⟩,⟨⟨⟨⟨Z35,Z3376,Z35,Z35⟩,⟨Z962,(R Z4030 u62 62),Z962,Z962⟩,Z1610,(R u63 Z2392 63)⟩,⟨⟨(R u1 Z386 1),Z3578,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1120 7),Z4119,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1768 u43 43),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z584,Z3778,Z584,Z584⟩,(R (R Z1317 u89 89) u122 122),(R Z1952 u110 110),Z2793⟩,⟨⟨Z778,Z3932,Z778,Z778⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3425,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,Z4049,Z1002,Z1002⟩,Z1635,Z2456⟩,⟨⟨Z450,Z3618,Z450,Z450⟩,⟨(R u71 Z1156 71),Z4143,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1831,Z2688⟩,⟨⟨(R Z627 u69 69),Z3813,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1376,(R u71 Z1997 71),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z824 65),Z3956,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1509,Z2255,(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3483,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z4070,Z1045,Z1045⟩,Z1693,(R Z2487 u110 110)⟩,⟨⟨Z486,Z3668,Z486,Z486⟩,Z1202,Z1866,(R Z2721 u61 61)⟩,⟨⟨(R Z682 u110 110),Z3854,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1407,Z2034,Z2880⟩,⟨⟨Z878,Z3984,Z878,Z878⟩,Z1533,Z2276,Z3302⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3524,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1079,Z4091,Z1079,Z1079⟩,Z1725,Z2566⟩,⟨⟨Z555,Z3727,Z555,Z555⟩,Z1269,(R u6 Z1909 6),Z2766⟩,⟨⟨(R u71 Z729 71),Z3906,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1426,Z2121,Z2908⟩,⟨⟨(R u51 Z911 51),Z4008,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1563,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3333,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,Z4016,Z926,Z926⟩,(R Z1582 u127 127),Z2331⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3550,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),Z4097,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1736,Z2586⟩,⟨⟨Z568,Z3746,Z568,Z568⟩,Z1281,(R u6 Z1920 6),Z2781⟩,⟨⟨Z746,Z3912,Z746,Z746⟩,Z1445,Z2136,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3385,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z977,Z4036,Z977,Z977⟩,Z1616,Z2412⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3591,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1129 7),(R Z4125 u43 43),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1798 u115 115),(R u51 Z2653 51)⟩,⟨⟨(R Z601 u5 5),Z3787,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,(R u7 Z1971 7),Z2801⟩,⟨⟨Z789,Z3940,Z789,Z789⟩,Z1482,Z2223,(R u123 Z3086 123)⟩⟩,⟨⟨⟨Z187,Z3441,Z187,Z187⟩,⟨Z1017,Z4056,Z1017,Z1017⟩,Z1640,Z2467⟩,⟨⟨Z459,Z3632,Z459,Z459⟩,⟨Z1170,(R Z4150 u60 60),Z1170,Z1170⟩,Z1841,Z2693⟩,⟨⟨(R u6 Z641 6),Z3827,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1383,(R u71 Z2004 71),(R u63 Z2821 63)⟩,⟨⟨Z849,Z3964,Z849,Z849⟩,Z1514,Z2260,(R u63 (R (R Z3233 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3495,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1057,Z4077,Z1057,Z1057⟩,Z1704,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z506,Z3689,Z506,Z506⟩,Z1214,Z1880,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3880,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1413,Z2059,Z2885⟩,⟨⟨Z889,Z3990,Z889,Z889⟩,Z1539,Z2287,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z947 u115 115),Z4020,(R Z947 u115 115),(R Z947 u115 115)⟩,(R Z1586 u127 127),Z2340⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3568,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),(R Z4103 u43 43),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1744,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z575,Z3759,Z575,Z575⟩,Z1292,Z1926,Z2785⟩,⟨⟨Z755,Z3918,Z755,Z755⟩,(R Z1453 u61 61),Z2141,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3403,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z990,Z4040,Z990,Z990⟩,Z1621,Z2421⟩,⟨⟨Z433,Z3602,Z433,Z433⟩,⟨(R u71 Z1144 71),(R (R Z4130 u43 43) u62 62),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1812,Z2660⟩,⟨⟨Z610,Z3803,Z610,Z610⟩,(R Z1348 u59 59),(R u7 Z1977 7),Z2806⟩,⟨⟨(R u1 Z798 1),Z3946,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,Z2241,Z3096⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3456,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1027 u5 5),(R Z4061 u62 62),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1655 1),Z2478⟩,⟨⟨Z468,Z3645,Z468,Z468⟩,⟨Z1178,(R Z4160 u62 62),Z1178,Z1178⟩,Z1848,(R Z2697 u115 115)⟩,⟨⟨Z656,Z3831,Z656,Z656⟩,Z1392,Z2017,Z2836⟩,⟨⟨Z863,Z3971,Z863,Z863⟩,Z1519,Z2264,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3510,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1067 6),Z4082,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1715,(R u57 Z2506 57)⟩,⟨⟨Z521,Z3696,Z521,Z521⟩,(R u57 Z1225 57),Z1892,Z2753⟩,⟨⟨(R u71 Z714 71),Z3884,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1417,(R u57 Z2070 57),Z2897⟩,⟨⟨Z897,Z3997,Z897,Z897⟩,(R u63 Z1547 63),(R Z2299 u61 61),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3372,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z4027,Z951,Z951⟩,Z1604,(R u63 Z2385 63)⟩,⟨⟨(R u1 Z376 1),Z3574,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1113 7),(R Z4113 u43 43),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u51 Z1749 51),(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z579,Z3763,Z579,Z579⟩,Z1306,(R u70 Z1944 70),Z2790⟩,⟨⟨Z771,Z3926,Z771,Z771⟩,Z1462,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3415,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,(R Z4045 u60 60),Z999,Z999⟩,Z1629,Z2437⟩,⟨⟨Z442,Z3615,Z442,Z442⟩,⟨(R u71 Z1152 71),(R Z4138 u62 62),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1825,Z2685⟩,⟨⟨Z619,Z3809,Z619,Z619⟩,(R u123 Z1367 123),(R u71 Z1991 71),(R u51 Z2812 51)⟩,⟨⟨(R u1 Z809 1),Z3952,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1506 u62 62),Z2252,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3471,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1039,Z4066,Z1039,Z1039⟩,(R u65 Z1673 65),(R Z2484 u110 110)⟩,⟨⟨Z475,Z3661,Z475,Z475⟩,Z1194,Z1852,Z2704⟩,⟨⟨(R u70 Z670 70),Z3839,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1403,Z2025,(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z873,(R Z3975 u62 62),Z873,Z873⟩,Z1525,Z2268,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3519,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),(R Z4087 u60 60),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1721,Z2563⟩,⟨⟨Z550,Z3712,Z550,Z550⟩,(R u57 Z1232 57),(R Z1902 u69 69),Z2759⟩,⟨⟨(R u71 Z723 71),Z3901,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1421,(R u57 Z2083 57),Z2903⟩,⟨⟨Z903,Z4002,Z903,Z903⟩,(R u63 Z1553 63),Z2317,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3378,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z963,Z4032,Z963,Z963⟩,Z1611,(R u63 Z2396 63)⟩,⟨⟨Z391,Z3579,Z391,Z391⟩,⟨(R u7 Z1122 7),(R Z4120 u60 60),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1773,Z2647⟩,⟨⟨Z590,Z3780,Z590,Z590⟩,(R (R Z1318 u89 89) u122 122),Z1958,Z2794⟩,⟨⟨Z781,(R Z3933 u60 60),Z781,Z781⟩,(R Z1478 u125 125),(R (R Z2169 u110 110) u122 122),(R (R u123 (R Z3050 u115 115) 123) u127 127)⟩⟩,⟨⟨⟨Z161,Z3427,Z161,Z161⟩,⟨Z1003,Z4050,Z1003,Z1003⟩,Z1636,Z2458⟩,⟨⟨Z451,Z3619,Z451,Z451⟩,⟨Z1158,(R Z4144 u60 60),Z1158,Z1158⟩,Z1833,Z2689⟩,⟨⟨(R Z628 u69 69),Z3816,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1377,(R u71 Z1999 71),(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨(R u65 Z830 65),(R Z3959 u43 43),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1510,Z2256,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3486,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,Z4072,Z1048,Z1048⟩,Z1695,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z496 u43 43),Z3670,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1207,Z1869,(R Z2722 u61 61)⟩,⟨⟨Z686,Z3861,Z686,Z686⟩,Z1408,Z2038,Z2881⟩,⟨⟨Z880,Z3985,Z880,Z880⟩,Z1534,Z2280,Z3303⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3525,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),(R Z4092 u43 43),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1727,Z2567⟩,⟨⟨Z556,Z3733,Z556,Z556⟩,Z1271,(R u6 Z1912 6),(R Z2777 u62 62)⟩,⟨⟨(R u71 Z730 71),Z3907,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,Z2122,Z2909⟩,⟨⟨(R u51 Z913 51),(R Z4009 u60 60),(R u51 Z913 51),(R u51 Z913 51)⟩,Z1565,(R (R Z2326 u110 110) u125 125),Z3325⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
