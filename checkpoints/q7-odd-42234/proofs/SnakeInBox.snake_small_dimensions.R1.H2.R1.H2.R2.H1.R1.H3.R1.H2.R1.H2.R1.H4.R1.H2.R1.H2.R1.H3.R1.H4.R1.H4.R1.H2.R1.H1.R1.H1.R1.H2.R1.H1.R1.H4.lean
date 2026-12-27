import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16712081641) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 3522869) (lf 15235113123) (lf 15235113123)) (node (lf 95509714830349899919622172) (lf 138550948364346) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 48933972369429)) (node (node (lf 1302673) (lf 16040911023) (lf 1302673) (lf 1302673)) (node (lf 11745452195) (lf 3359079) (lf 11745452195) (lf 11745452195)) (lf 106115691421881) (lf 16711885001)) (node (node (lf 84022336846697872777953286) (lf 16712007864) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550840499) (lf 14362001413) (lf 12550840499) (lf 12550840499)) (lf 118211393167559) (lf 69825364418591)) (node (node (lf 2214830107) (lf 3285391) (lf 2214830107) (lf 2214830107)) (node (lf 66524816023607) (lf 14362001425) (lf 66524816023607) (lf 66524816023607)) (lf 15906480331) (lf 128108474425541))) (node (node (node (lf 1089541) (lf 1071986468854513834) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 3350935) (lf 15369412773) (lf 15369412773)) (node (lf 139100905971869) (lf 126457259802696) (lf 139100905971869) (lf 139100905971869)) (lf 990910679573217476)) (node (node (lf 1319057) (lf 132507192074417) (lf 1319057) (lf 1319057)) (node (lf 12685025453) (lf 3391859) (lf 12685025453) (lf 12685025453)) (lf 5033746499) (lf 138003676373211)) (node (node (lf 7896026205551422750854) (lf 2089211) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339638464533) (lf 139271) (lf 31339638464533) (lf 31339638464533)) (lf 99135754527527676485877828) (lf 140202699579599)) (node (node (lf 14832345237) (lf 3244301) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297241) (lf 98966247473176) (lf 136901614297241) (lf 136901614297241)) (lf 7449862223) (lf 61029808365607))) (node (node (node (lf 1368199) (lf 16175177901) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 3178833) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216705567) (lf 131955757547606) (lf 69823216705567) (lf 69823216705567)) (lf 999917878962176198)) (node (node (lf 1220629) (lf 1007699) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 3391869) (lf 11879702695) (lf 11879702695)) (lf 55531042021443) (lf 68725718605909)) (node (node (lf 88520954912905) (lf 1139548160517701820) (lf 88520954912905) (lf 88520954912905)) (node (lf 846777897163456660) (lf 14227767303) (lf 846777897163456660) (lf 846777897163456660)) (lf 128107668906181) (lf 122060287901856)) (node (node (lf 14966579355) (lf 3277079) (lf 14966579355) (lf 14966579355)) (node (lf 94905178124558541550665770) (lf 105565196386356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 132505178595533) (lf 8781695141208057757862))) (node (node (node (lf 1286289) (lf 62129856897103) (lf 1286289) (lf 1286289)) (node (lf 15637815433) (lf 3391835) (lf 15637815433) (lf 15637815433)) (node (lf 140200551866543) (lf 136354877866086) (lf 140200551866543) (lf 140200551866543)) (lf 14564384981)) (node (node (lf 117108525703317) (lf 8121147447) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460909) (lf 1089553) (lf 12953460909) (lf 12953460909)) (lf 8412634141899923931268) (lf 139103053766861)) (node (node (lf 50031738707987) (lf 8523849841) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107957927) (lf 17046683655) (lf 101717107957927) (lf 101717107957927)) (lf 14698520779) (lf 1859779)) (node (node (lf 12953329821) (lf 3309861) (lf 12953329821) (lf 12953329821)) (node (lf 9224227824150620029082) (lf 119858981978166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 5839151123) (lf 136904835916005)))) (node (node (node (node (lf 548899) (lf 16040960227) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 3473719) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472891) (lf 117660629778496) (lf 139101174472891) (lf 139101174472891)) (lf 51133264076869)) (node (node (lf 1433735) (lf 140203773452463) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 3506535) (lf 1417261) (lf 1417261)) (lf 106115691323553) (lf 9150562459341049888920)) (node (node (lf 100615582834835) (lf 136904768684216) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388643) (lf 15301640197) (lf 12282388643) (lf 12282388643)) (lf 127007486173379) (lf 17114587355)) (node (node (lf 6241394717) (lf 3350935) (lf 6241394717) (lf 6241394717)) (node (lf 66524279119897) (lf 15301640209) (lf 66524279119897) (lf 66524279119897)) (lf 14832738501) (lf 128108474179749))) (node (node (node (lf 565253) (lf 1941613) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 3522881) (lf 56628540137507) (lf 56628540137507)) (node (lf 9298023808193998979228) (lf 139651399532616) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 990909030104334484)) (node (node (lf 1812127763) (lf 132506789224625) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 3539315) (lf 15906349229) (lf 15906349229)) (lf 14161584323) (lf 121510733373595)) (node (node (lf 31338296188951) (lf 2056379) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363446580124630417428) (lf 10200743943) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 99135754527527676485877768) (lf 14967087265)) (node (node (lf 2214846487) (lf 3162383) (lf 2214846487) (lf 2214846487)) (node (lf 12416622745) (lf 109961363914776) (lf 12416622745) (lf 12416622745)) (lf 16040730831) (lf 108203214782563847118798886))) (node (node (node (lf 9740205138888510980100) (lf 16980484301) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 3391829) (lf 11879637157) (lf 11879637157)) (node (lf 106115691405495) (lf 125358956118106) (lf 106115691405495) (lf 106115691405495)) (lf 999917328870719638)) (node (node (lf 29139004497941) (lf 679987) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 3539325) (lf 12819226795) (lf 12819226795)) (lf 55531042086981) (lf 68725718556749)) (node (node (lf 101715631349897) (lf 8523735135) (lf 101715631349897) (lf 101715631349897)) (node (lf 65424767508503) (lf 14630469639) (lf 65424767508503) (lf 65424767508503)) (lf 7969930299079227113608) (lf 6778806339)) (node (node (lf 8191210140627843104918) (lf 3490073) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559979) (lf 119858847760436) (lf 105016045559979) (lf 105016045559979)) (lf 14027432137) (lf 1908841))) (node (node (node (lf 1417349) (lf 13503584177088541343790) (lf 1417349) (lf 1417349)) (node (lf 1044936279761125512) (lf 3277149) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7084410014100092207262) (lf 138554572243056) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 14564384969)) (node (node (lf 7822122132367603810436) (lf 7986798679) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855301943827497320592) (lf 12080021509) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1630279) (lf 14832803997)) (node (node (lf 120407194837147) (lf 8523751489) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841239) (lf 12080021521) (lf 105015642841239) (lf 105015642841239)) (lf 14698504387) (lf 59930162520133)) (node (node (lf 2885984291) (lf 3260711) (lf 2885984291) (lf 2885984291)) (node (lf 1548349) (lf 136351656640566) (lf 1548349) (lf 1548349)) (lf 14698586323) (lf 132506789404873)))) (node (node (node (node (lf 1597573) (lf 15906660523) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 3211577) (lf 11611185315) (lf 11611185315)) (node (lf 139100906021037) (lf 131954281152576) (lf 139100906021037) (lf 139100906021037)) (lf 12544200349672429731908)) (node (node (lf 1695919) (lf 62129856946257) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 3309933) (lf 4094009381) (lf 4094009381)) (lf 869299194305118384) (lf 52232909905947)) (node (node (lf 118209782161559) (lf 8389615675) (lf 118209782161559) (lf 118209782161559)) (node (lf 6863008549520194945170) (lf 16107044869) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8486430125394151096454) (lf 14967038111)) (node (node (lf 10805813403) (lf 3514795) (lf 10805813403) (lf 10805813403)) (node (lf 12416639157) (lf 16107044881) (lf 12416639157) (lf 12416639157)) (lf 1695823) (lf 1044961022799544484))) (node (node (node (lf 1613957) (lf 68727060930605) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 3162439) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356211759) (lf 126458065109076) (lf 35738356211759) (lf 35738356211759)) (lf 103367511432038939215151174)) (node (node (lf 12013707411) (lf 1085498367919390896) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 3424633) (lf 3288719399) (lf 3288719399)) (lf 15235342531) (lf 120410684874907)) (node (node (lf 84628054144109948558278664) (lf 8389500989) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103915996995749) (lf 12214255623) (lf 103915996995749) (lf 103915996995749)) (lf 119311039013063) (lf 14832836817)) (node (node (lf 4228112407) (lf 3293455) (lf 4228112407) (lf 4228112407)) (node (lf 16711688377) (lf 125354526933016) (lf 16711688377) (lf 16711688377)) (lf 14966972615) (lf 131407277777123))) (node (node (node (lf 368657) (lf 132507057823917) (lf 368657) (lf 368657)) (node (lf 15637815463) (lf 3539285) (lf 15637815463) (lf 15637815463)) (node (lf 106115691372719) (lf 138553095848026) (lf 106115691372719) (lf 106115691372719)) (lf 48934106603545)) (node (node (lf 83417800140907063963435012) (lf 2056371) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040583343) (lf 3441023) (lf 16040583343) (lf 16040583343)) (lf 125907571876035) (lf 12839492372788570325020)) (node (node (lf 7969822186296669536392) (lf 140204578693311) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 65425170161687) (lf 15435874311) (lf 65425170161687) (lf 65425170161687)) (lf 8560262142083443753096) (lf 13060754226330580041762)) (node (node (lf 10625612834976808796176) (lf 3244315) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 103916399648923) (lf 136351522422836) (lf 103916399648923) (lf 103916399648923)) (lf 8855378520966094717072) (lf 66528037642343))) (node (node (node (lf 1679533) (lf 16175194287) (lf 1679533) (lf 1679533)) (node (lf 32438747504683) (lf 3514795) (lf 32438747504683) (lf 32438747504683)) (node (lf 9371810785588483047582) (lf 139654889193596) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 119311441666201)) (node (node (lf 1237015) (lf 8121147497) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 12482723845) (lf 3557187619) (lf 3557187619)) (lf 56630151028807) (lf 139103053717661)) (node (node (lf 102815008776339) (lf 8121098305) (lf 102815008776339) (lf 102815008776339)) (node (lf 828762948696850582) (lf 12482723857) (lf 828762948696850582) (lf 828762948696850582)) (lf 5436448837) (lf 57731139018789)) (node (node (lf 6644129827) (lf 3260715) (lf 6644129827) (lf 6644129827)) (node (lf 33539064504349) (lf 109963645616186) (lf 33539064504349) (lf 33539064504349)) (lf 14430134467) (lf 15638257865)))) (node (node (node (node (lf 1335443) (lf 16040681643) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 3506491) (lf 125905692565667) (lf 125905692565667)) (node (lf 139101174472885) (lf 116561655005256) (lf 139101174472885) (lf 139101174472885)) (lf 12544200349672429617172)) (node (node (lf 270353) (lf 132507192107241) (lf 270353) (lf 270353)) (node (lf 11611234469) (lf 3342703) (lf 11611234469) (lf 11611234469)) (lf 869298094524989600) (lf 104576584825608357357895706)) (node (node (lf 6715326495144419672198) (lf 17114833147) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339638579221) (lf 16912449541) (lf 31339638579221) (lf 31339638579221)) (lf 1646665) (lf 140202699612375)) (node (node (lf 10805813397) (lf 3211529) (lf 10805813397) (lf 10805813397)) (node (lf 106115288719513) (lf 16912449553) (lf 106115288719513) (lf 106115288719513)) (lf 5302214727) (lf 57731273482311))) (node (node (node (lf 319495) (lf 13429788193594314162220) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 3490121) (lf 12282355879) (lf 12282355879)) (node (lf 34638576148527) (lf 139652204838996) (lf 34638576148527) (lf 34638576148527)) (lf 103367511432038389123694614)) (node (node (lf 14161207443) (lf 974947) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 3539321) (lf 7449468971) (lf 7449468971)) (lf 1613893) (lf 9224362949183415074970)) (node (node (lf 84628054252200188107194376) (lf 139104127525053) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 846777897163571364) (lf 12885426183) (lf 846777897163571364) (lf 846777897163571364)) (lf 119310502125705) (lf 122060556402896)) (node (node (lf 12819112095) (lf 3227925) (lf 12819112095) (lf 12819112095)) (node (lf 1531963) (lf 138548666662936) (lf 1531963) (lf 1531963)) (lf 1712209) (lf 131407143526599))) (node (node (node (lf 630789) (lf 139104127590573) (lf 630789) (lf 630789)) (node (lf 11879620745) (lf 3473751) (lf 11879620745) (lf 11879620745)) (node (lf 140200686117023) (lf 136354743648356) (lf 140200686117023) (lf 140200686117023)) (lf 66526426865737)) (node (node (lf 99516339626131) (lf 137454121795762) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783085) (lf 1089543) (lf 106114751783085) (lf 106114751783085)) (lf 125907840344261) (lf 14832853149)) (node (node (lf 32437539397651) (lf 140204511576254) (lf 32437539397651) (lf 32437539397651)) (node (lf 93696104703966975552176150) (lf 16643981319) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 120410416455883) (lf 15369789603)) (node (node (lf 10805829785) (lf 3244321) (lf 10805829785) (lf 10805829785)) (node (lf 105015911211163) (lf 105565330604086) (lf 105015911211163) (lf 105015911211163)) (lf 5704933443) (lf 62129454227529))) (node (node (node (lf 647185) (lf 140203907735759) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 3424613) (lf 102815948431523) (lf 102815948431523)) (lf 4362592317) (lf 14564368537)) (node (node (lf 47830836387863) (lf 8120901689) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405331) (lf 13422362629) (lf 3691405331) (lf 3691405331)) (lf 98531217785703672605851654) (lf 69825364451415)) (node (node (lf 837756402579759250) (lf 3195139) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953558581) (lf 13422362641) (lf 35737953558581) (lf 35737953558581)) (lf 7315628109) (lf 13134550210374361710628)) (node (node (lf 15235063971) (lf 3391797) (lf 15235063971) (lf 15235063971)) (node (lf 35738221977629) (lf 125356808634426) (lf 35738221977629) (lf 35738221977629)) (lf 8043744303020015894674) (lf 136904835899593))))) (node (node (node (node (node (lf 286725) (lf 16175145161) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 3359031) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115557187765) (lf 139650460008506) (lf 106115557187765) (lf 106115557187765)) (lf 51132995625029)) (node (node (lf 1433745) (lf 17114718415) (lf 1433745) (lf 1433745)) (node (lf 12550791339) (lf 3408231) (lf 12550791339) (lf 12550791339)) (lf 106115691421873) (lf 14564270233)) (node (node (lf 84023517438318590189256710) (lf 16711876792) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 14362386518) (lf 12148170915) (lf 12148170915)) (lf 127007486189767) (lf 12913288357382577569822)) (node (node (lf 1946378261) (lf 3293443) (lf 1946378261) (lf 1946378261)) (node (lf 66524279136281) (lf 14362484822) (lf 66524279136281) (lf 66524279136281)) (lf 14027432133) (lf 128108474425509))) (node (node (node (lf 73733) (lf 1126030764565676202) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 3375425) (lf 125906229502117) (lf 125906229502117)) (node (lf 7084401006900703232156) (lf 131954818023496) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8117540287063797563540)) (node (node (lf 1450129) (lf 132507191877809) (lf 1450129) (lf 1450129)) (node (lf 15906250925) (lf 3424627) (lf 15906250925) (lf 15906250925)) (lf 97322144410151951708749891) (lf 122610379350171)) (node (node (lf 1253401) (lf 17114816731) (lf 1253401) (lf 1253401)) (node (lf 93089501971846011145191444) (lf 1187847) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 99135164195684672269221896) (lf 140202699579551)) (node (node (lf 14832607389) (lf 3260685) (lf 14832607389) (lf 14832607389)) (node (lf 12953526453) (lf 100065759117336) (lf 12953526453) (lf 12953526453)) (lf 14027448523) (lf 56631493189671))) (node (node (node (lf 1630343) (lf 16980484325) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 3211601) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823216672815) (lf 136353804124246) (lf 69823216672815) (lf 69823216672815)) (lf 999917878962176150)) (node (node (lf 29138736029715) (lf 1007667) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819243183) (lf 3416479) (lf 12819243183) (lf 12819243183)) (lf 46734412161093) (lf 51133398294557)) (node (node (lf 101715631349909) (lf 1139548160517701820) (lf 101715631349909) (lf 101715631349909)) (node (lf 1499191) (lf 14228185172) (lf 1499191) (lf 1499191)) (lf 119310502109321) (lf 120960776274080)) (node (node (lf 12819095703) (lf 3375385) (lf 12819095703) (lf 12819095703)) (node (lf 94905178124558541550665754) (lf 109963242962996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14027448521) (lf 1044962122311188646))) (node (node (node (lf 1417361) (lf 62129856897071) (lf 1417361) (lf 1417361)) (node (lf 828759099600830600) (lf 3440987) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 140200551866527) (lf 138553901154406) (lf 140200551866527) (lf 140200551866527)) (lf 119311441764553)) (node (node (lf 117110136316053) (lf 8523800679) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686381) (lf 1187973) (lf 16174686381) (lf 16174686381)) (lf 8412670170696942895236) (lf 139103053766813)) (node (node (lf 10404224882845128286226) (lf 8523849793) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015777091751) (lf 17046757502) (lf 105015777091751) (lf 105015777091751)) (lf 120410416439491) (lf 1859747)) (node (node (lf 12953329817) (lf 3162407) (lf 12953329817) (lf 12953329817)) (node (lf 9224227824150619963546) (lf 125356540198966) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 6107586627) (lf 128108608659657)))) (node (node (node (node (lf 9518817198302440767492) (lf 16846282989) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 3506487) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399665325) (lf 119859653066816) (lf 103916399665325) (lf 103916399665325)) (lf 51133264076821)) (node (node (lf 1695879) (lf 9372026984762097385646) (lf 1695879) (lf 1695879)) (node (lf 3288703019) (lf 3539303) (lf 3288703019) (lf 3288703019)) (lf 106115557171361) (lf 1794139)) (node (node (lf 118207768879251) (lf 2056315) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388627) (lf 15301910628) (lf 12282388627) (lf 12282388627)) (lf 127008023044291) (lf 14967070879)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023577) (lf 15302008932) (lf 66524816023577) (lf 66524816023577)) (lf 15906480325) (lf 130307497435301))) (node (node (node (lf 1122437) (lf 68727060930661) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 3547567) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564735) (lf 117661971955796) (lf 1564735) (lf 1564735)) (lf 990910679573102740)) (node (node (lf 5570256915) (lf 1085498367919587536) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488486564) (lf 3252619) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15235326147) (lf 122610245066955)) (node (node (lf 48930482233367) (lf 16846119099) (lf 48930482233367) (lf 48930482233367)) (node (lf 11363464594523139899412) (lf 10201653272) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 99135754527527676485861384) (lf 14967054545)) (node (node (lf 4228128799) (lf 3211535) (lf 4228128799) (lf 4228128799)) (node (lf 16711622837) (lf 116558433779736) (lf 16711622837) (lf 16711622837)) (lf 13893198023) (lf 108203214755541699262988326))) (node (node (node (lf 13490135177) (lf 16980484269) (lf 13490135177) (lf 13490135177)) (node (lf 11208532105) (lf 3424597) (lf 11208532105) (lf 11208532105)) (node (lf 106115691405487) (lf 126458467762266) (lf 106115691405487) (lf 106115691405487)) (lf 1777753)) (node (node (lf 46731190542357) (lf 13651140118577370775602) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452267) (lf 3359103) (lf 16040452267) (lf 16040452267)) (lf 97926681079912863791333380) (lf 68725718556701)) (node (node (lf 6789122479188201341064) (lf 8523735103) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638307680279) (lf 14630838362) (lf 34638307680279) (lf 34638307680279)) (lf 8560226109437932765320) (lf 6778806307)) (node (node (lf 1318945) (lf 3522841) (lf 1318945) (lf 1318945)) (node (lf 105016045559963) (lf 125356405981236) (lf 105016045559963) (lf 105016045559963)) (lf 132505178579145) (lf 62129454243941))) (node (node (node (lf 1679493) (lf 16175194343) (lf 1679493) (lf 1679493)) (node (lf 1044936280432230536) (lf 3342685) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 9371810785588751548590) (lf 139654083887216) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 16711885015)) (node (node (lf 7822230218758660702340) (lf 7986798647) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 12080685108) (lf 1466419) (lf 1466419)) (lf 47833655337027) (lf 16980353229)) (node (node (lf 102814874558611) (lf 8389599345) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642742935) (lf 12080783412) (lf 105015642742935) (lf 105015642742935)) (lf 981897982156300482) (lf 59930162520101)) (node (node (lf 6644080675) (lf 3162411) (lf 6644080675) (lf 6644080675)) (node (lf 35738222026805) (lf 138550679928886) (lf 35738222026805) (lf 35738222026805)) (lf 14295916739) (lf 16175145191)))) (node (node (node (node (lf 1204359) (lf 15906463915) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 3359035) (lf 12148056227) (lf 12148056227)) (node (lf 139100906021021) (lf 136352327729216) (lf 139100906021021) (lf 139100906021021)) (lf 12544200349672429731860)) (node (node (lf 927837191354318982) (lf 7584211025) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 3342701) (lf 7315234853) (lf 7315234853)) (lf 869299194305118368) (lf 67626341195803)) (node (node (lf 118208171532435) (lf 8523833435) (lf 118208171532435) (lf 118208171532435)) (node (lf 1482805) (lf 16107217008) (lf 1482805) (lf 1482805)) (lf 8486466154191170060422) (lf 17114587343)) (node (node (lf 10537361557) (lf 3547567) (lf 10537361557) (lf 10537361557)) (node (lf 101717107974297) (lf 16107315312) (lf 101717107974297) (lf 101717107974297)) (lf 5436465223) (lf 1062975421309026468))) (node (node (node (lf 1105927) (lf 68726792429645) (lf 1105927) (lf 1105927)) (node (lf 11745419427) (lf 3375433) (lf 11745419427) (lf 11745419427)) (node (lf 35738356211743) (lf 131955623329876) (lf 35738356211743) (lf 35738356211743)) (lf 103367511432038939215151126)) (node (node (lf 14161191059) (lf 1085498367650955440) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 3449251) (lf 4228259887) (lf 4228259887)) (lf 14161633475) (lf 9224371956933029675210)) (node (node (lf 84628054252200188107210772) (lf 8389369917) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 99517816152213) (lf 12214919222) (lf 99517816152213) (lf 99517816152213)) (lf 128107132035271) (lf 14832836769)) (node (node (lf 6375596055) (lf 3326223) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184537) (lf 126454038577176) (lf 136902151184537) (lf 136902151184537)) (lf 16040714439) (lf 131407277777095))) (node (node (node (lf 630801) (lf 139104396091597) (lf 630801) (lf 630801)) (node (lf 15637880999) (lf 3359063) (lf 15637880999) (lf 15637880999)) (node (lf 106115691372703) (lf 139652607492186) (lf 106115691372703) (lf 106115691372703)) (lf 66526426882121)) (node (node (lf 83418980732527781374738436) (lf 1859795) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715651750) (lf 3309953) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 117111747289283) (lf 14832853205)) (node (node (lf 7969822190145161576584) (lf 140203773386943) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 65424633159703) (lf 15436144742) (lf 65424633159703) (lf 65424633159703)) (lf 1663051) (lf 15504023779)) (node (node (lf 106113677910173) (lf 3277083) (lf 106113677910173) (lf 106113677910173)) (node (lf 103916399583387) (lf 138550545711156) (lf 103916399583387) (lf 103916399583387)) (lf 1728595) (lf 62129454243913))) (node (node (node (lf 918828892453732484) (lf 140203907735783) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1342097980676988962) (lf 3342691) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9371806279240076607646) (lf 136903762043033)) (node (node (lf 30238247673875) (lf 8121147481) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187603) (lf 12483338298) (lf 3557187603) (lf 3557187603)) (lf 56630687899719) (lf 9298154428528259072156)) (node (node (lf 120407194820755) (lf 1729451534465237056) (lf 120407194820755) (lf 120407194820755)) (node (lf 855785096552431766) (lf 12483436602) (lf 855785096552431766) (lf 855785096552431766)) (lf 6241787981) (lf 59930162274341)) (node (node (lf 11208532131) (lf 3309867) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860085) (lf 116560715481146) (lf 68723570860085) (lf 68723570860085)) (lf 14430134419) (lf 136905372803301)))) (node (node (node (node (lf 1597587) (lf 15235375275) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 3522875) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472877) (lf 117661166649416) (lf 139101174472877) (lf 139101174472877)) (lf 121510599237829)) (node (node (lf 401425) (lf 132507192107217) (lf 401425) (lf 401425)) (node (lf 12684992683) (lf 3375473) (lf 12684992683) (lf 12684992683)) (lf 1597507) (lf 104576584825607806998102042)) (node (node (lf 7895918115861830975622) (lf 2072827) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661834789) (lf 16912523388) (lf 33538661834789) (lf 33538661834789)) (lf 40136939708425) (lf 122610245099679)) (node (node (lf 12684894365) (lf 3227913) (lf 12684894365) (lf 12684894365)) (node (lf 136902151184567) (lf 16912621692) (lf 136902151184567) (lf 136902151184567)) (lf 7449731147) (lf 57731273482279))) (node (node (node (lf 581639) (lf 16175177957) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 3539273) (lf 15503581351) (lf 15503581351)) (node (lf 34638576148511) (lf 119861129461846) (lf 34638576148511) (lf 34638576148511)) (lf 119311441748167)) (node (node (lf 12013756563) (lf 974931) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 3187075) (lf 4228243495) (lf 4228243495)) (lf 46734143692867) (lf 9224371956382669815962)) (node (node (lf 88520954929301) (lf 139105000063196) (lf 88520954929301) (lf 88520954929301)) (node (lf 846777897163571348) (lf 12886007872) (lf 846777897163571348) (lf 846777897163571348)) (lf 119311039013061) (lf 999920078052524192)) (node (node (lf 14966595743) (lf 3162391) (lf 14966595743) (lf 14966595743)) (node (lf 34638710399003) (lf 139648178307096) (lf 34638710399003) (lf 34638710399003)) (lf 12396716465226540220432) (lf 131407143297191))) (node (node (node (lf 368669) (lf 9298240007367613317292) (lf 368669) (lf 368669)) (node (lf 15637815461) (lf 3490135) (lf 15637815461) (lf 15637815461)) (node (lf 105015911309487) (lf 138553766936676) (lf 105015911309487) (lf 105015911309487)) (lf 48933972287513)) (node (node (lf 117108525670547) (lf 8523817079) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460911) (lf 1106053) (lf 12953460911) (lf 12953460911)) (lf 125908377215173) (lf 121510733455565)) (node (node (lf 50031738724379) (lf 140203706269886) (lf 50031738724379) (lf 50031738724379)) (node (lf 93696104730989123407757334) (lf 16644104312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 13893214411) (lf 1892579)) (node (node (lf 12953329823) (lf 3293473) (lf 12953329823) (lf 12953329823)) (node (lf 102816351084699) (lf 109963377180726) (lf 102816351084699) (lf 102816351084699)) (lf 5704933395) (lf 66527500738633))) (node (node (node (lf 385055) (lf 140203907735727) (lf 385055) (lf 385055)) (node (lf 11611234467) (lf 3457381) (lf 11611234467) (lf 11611234467)) (lf 4362592289) (lf 136903762026697)) (node (node (lf 47832447000599) (lf 13872496543862660726840) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840803) (lf 13422862408) (lf 3959840803) (lf 3959840803)) (lf 113812943986883) (lf 52232909938719)) (node (node (lf 981871590655615122) (lf 3219847) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772813337) (lf 13422960712) (lf 31339772813337) (lf 31339772813337)) (lf 14027432139) (lf 13134568224772871192612)) (node (node (lf 11476983971) (lf 3424565) (lf 11476983971) (lf 11476983971)) (node (lf 68723839311925) (lf 126456320278586) (lf 68723839311925) (lf 68723839311925)) (lf 1744981) (lf 16712016101))))) (node (node (node (node (node (lf 548869) (lf 16712016073) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 3408183) (lf 1351717) (lf 1351717)) (node (lf 106115557187757) (lf 109964048269376) (lf 106115557187757) (lf 106115557187757)) (lf 51132995624981)) (node (node (lf 1695889) (lf 17114718383) (lf 1695889) (lf 1695889)) (node (lf 12550758563) (lf 3424615) (lf 12550758563) (lf 12550758563)) (lf 106115691421857) (lf 16711884953)) (node (node (lf 84023517546408279781031942) (lf 136904768684216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 14630469637) (lf 12148170899) (lf 12148170899)) (lf 127008023060679) (lf 14967070935)) (node (node (lf 6241361947) (lf 3318163) (lf 6241361947) (lf 6241361947)) (node (lf 35737953542169) (lf 14630469649) (lf 35737953542169) (lf 35737953542169)) (lf 14832771277) (lf 130307497681093))) (node (node (node (lf 172037) (lf 1126029664382959786) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 3408193) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808194401632412) (lf 136352864600136) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 990910679573217428)) (node (node (lf 1712273) (lf 132507057856721) (lf 1712273) (lf 1712273)) (node (lf 12684992677) (lf 3473779) (lf 12684992677) (lf 12684992677)) (lf 13356277955) (lf 121510733439179)) (node (node (lf 13745439023113) (lf 17114816699) (lf 13745439023113) (lf 13745439023113)) (node (lf 11363464596172608782372) (lf 1105937) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 99135754491495030974873608) (lf 9371950412022486253726)) (node (node (lf 8117414157133615939732) (lf 3293453) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288703129) (lf 102264782405656) (lf 106115288703129) (lf 106115288703129)) (lf 14027448519) (lf 61029808136231))) (node (node (node (lf 1122313) (lf 15906676941) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 3342673) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216672799) (lf 138552827412566) (lf 69823216672799) (lf 69823216672799)) (lf 972895731106496662)) (node (node (lf 46730922074131) (lf 811091) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040468655) (lf 3441021) (lf 16040468655) (lf 16040468655)) (lf 55530505183301) (lf 68725718605901)) (node (node (lf 101715094446217) (lf 139104060407996) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638441930775) (lf 14362001415) (lf 34638441930775) (lf 34638441930775)) (lf 128107668971721) (lf 1859683)) (node (node (lf 14966579351) (lf 3408153) (lf 14966579351) (lf 14966579351)) (node (lf 94905178115550791936065562) (lf 116560312827956) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 132505178595529) (lf 1071984270166769830))) (node (node (node (lf 1679505) (lf 69826438291535) (lf 1679505) (lf 1679505)) (node (lf 1044936280432230564) (lf 3490139) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 140200551833775) (lf 139653412798566) (lf 140200551833775) (lf 140200551833775)) (lf 136903762043093)) (node (node (lf 117110136348821) (lf 8523800663) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607917) (lf 10200743941) (lf 132504104607917) (lf 132504104607917)) (lf 8412670172895966150788) (lf 14832804045)) (node (node (lf 10404368998033204142098) (lf 8523817073) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015777091735) (lf 10200743953) (lf 105015777091735) (lf 105015777091735)) (lf 13893198019) (lf 1876069)) (node (node (lf 7084274890716363292816) (lf 3211559) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9224218816401005428890) (lf 126456051843126) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 6107586579) (lf 15638257893)))) (node (node (node (node (lf 1204357) (lf 16040960203) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 3522871) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 103916399665309) (lf 125357211287616) (lf 103916399665309) (lf 103916399665309)) (lf 48933972254741)) (node (node (lf 1433759) (lf 1974385) (lf 1433759) (lf 1433759)) (node (lf 3020251173) (lf 3178861) (lf 3020251173) (lf 3020251173)) (lf 106115557105825) (lf 52233044189211)) (node (node (lf 100615985504407) (lf 8523849851) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824099) (lf 15435874309) (lf 12550824099) (lf 12550824099)) (lf 127008023109831) (lf 14967038159)) (node (node (lf 6241361941) (lf 3449251) (lf 6241361941) (lf 6241361941)) (node (lf 11511308769138242404376) (lf 15435874321) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 15906611405) (lf 1062977070778040516))) (node (node (node (lf 1220741) (lf 62129722662989) (lf 1220741) (lf 1220741)) (node (lf 10846928735012479320070) (lf 3359043) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 35738356244535) (lf 119860995244116) (lf 35738356244535) (lf 35738356244535)) (lf 1761367)) (node (node (lf 10134659219) (lf 1085498367919587504) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 3375481) (lf 1433647) (lf 1433647)) (lf 13624729795) (lf 122610245066907)) (node (node (lf 31337759301641) (lf 2072701) (lf 31337759301641) (lf 31337759301641)) (node (lf 11363464596172608667668) (lf 12080021511) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 114912455614661) (lf 14967054497)) (node (node (lf 6375612447) (lf 3244303) (lf 6375612447) (lf 6375612447)) (node (lf 136901614280857) (lf 117657945423896) (lf 136901614280857) (lf 136901614280857)) (lf 14966972619) (lf 108203214782563847118569510))) (node (node (node (lf 7379382255801213173892) (lf 139104396091621) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637733541) (lf 3473749) (lf 15637733541) (lf 15637733541)) (node (lf 106115691405471) (lf 131956025983066) (lf 106115691405471) (lf 106115691405471)) (lf 48934106603593)) (node (node (lf 46732801155093) (lf 2056419) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 3383707) (lf 12819226791) (lf 12819226791)) (lf 112713432342723) (lf 12839352759550854397980)) (node (node (lf 7969714099905612644488) (lf 8523604031) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 30239992635415) (lf 15301640199) (lf 30239992635415) (lf 30239992635415)) (lf 8560262138234951729288) (lf 6913024067)) (node (node (lf 35736342749209) (lf 3162395) (lf 35736342749209) (lf 35736342749209)) (node (lf 138001528627387) (lf 126455917625396) (lf 138001528627387) (lf 138001528627387)) (lf 16174948557) (lf 66527500755045))) (node (node (node (lf 1417373) (lf 17114734831) (lf 1417373) (lf 1417373)) (node (lf 1044936280432214152) (lf 3318163) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 9371810785588751548574) (lf 138555109113976) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 14564384921)) (node (node (lf 7822230220957683957892) (lf 7986667575) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691421747) (lf 12214255621) (lf 3691421747) (lf 3691421747)) (lf 56629748359235) (lf 16980353181)) (node (node (lf 120407060603027) (lf 8389599297) (lf 120407060603027) (lf 120407060603027)) (node (lf 855785096552530086) (lf 12214255633) (lf 855785096552530086) (lf 855785096552530086)) (lf 1679437) (lf 55531981545509)) (node (node (lf 2886000675) (lf 3195179) (lf 2886000675) (lf 2886000675)) (node (lf 68723839311931) (lf 139650191573046) (lf 68723839311931) (lf 68723839311931)) (lf 14295916691) (lf 136904835915977)))) (node (node (node (node (lf 1335431) (lf 16040878251) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 3391803) (lf 15369281699) (lf 15369281699)) (node (lf 106115557138605) (lf 138551351017536) (lf 106115557138605) (lf 106115557138605)) (lf 12544182333624451366932)) (node (node (lf 1187857) (lf 7584194665) (lf 1187857) (lf 1187857)) (node (lf 7315365933) (lf 3285391) (lf 7315365933) (lf 7315365933)) (lf 869299194305052832) (lf 104576584825608357357961290)) (node (node (lf 118209782145171) (lf 8523833403) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538930286643) (lf 16643981317) (lf 33538930286643) (lf 33538930286643)) (lf 8486466157489772093574) (lf 17114587295)) (node (node (lf 12684861595) (lf 3383707) (lf 12684861595) (lf 12684861595)) (node (lf 136901614297269) (lf 16643981329) (lf 136901614297269) (lf 136901614297269)) (lf 6376005711) (lf 1062977070777794724))) (node (node (node (lf 73735) (lf 68726792429613) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 3408201) (lf 12282290339) (lf 12282290339)) (node (lf 69823350956087) (lf 136353669906516) (lf 69823350956087) (lf 69823350956087)) (lf 103367511405016791359471638)) (node (node (lf 10403111059) (lf 1085497268139327664) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 3473785) (lf 3154468903) (lf 3154468903)) (lf 15235375299) (lf 9224371956933029675162)) (node (node (lf 84628054252196339615170568) (lf 14020088513050138345532) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103916265447573) (lf 12482723847) (lf 103916265447573) (lf 103916265447573)) (lf 114912455614601) (lf 14832771233)) (node (node (lf 10805829787) (lf 3178773) (lf 10805829787) (lf 10805829787)) (node (lf 16711622809) (lf 131951596797976) (lf 16711622809) (lf 16711622809)) (lf 16040845519) (lf 131407277777063))) (node (node (node (lf 237573) (lf 139104396091565) (lf 237573) (lf 237573)) (node (lf 15637733513) (lf 3408215) (lf 15637733513) (lf 15637733513)) (node (lf 140200686117047) (lf 126459138850916) (lf 140200686117047) (lf 140200686117047)) (lf 48934106505241)) (node (node (lf 99516071190675) (lf 1859763) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 57349) (lf 1450033) (lf 1450033)) (lf 125908377182403) (lf 14832853197)) (node (node (lf 7969822190145161560200) (lf 140204511707358) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 93696104730989123407855654) (lf 16107044871) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 50033081278531) (lf 1876195)) (node (node (lf 10805829789) (lf 3178785) (lf 10805829789) (lf 10805829789)) (node (lf 105015911276715) (lf 139650057355316) (lf 105015911276715) (lf 105015911276715)) (lf 5839167571) (lf 66527500755017))) (node (node (node (lf 253969) (lf 132507192058063) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 3375461) (lf 102816082665643) (lf 102816082665643)) (lf 1581121) (lf 14564368585)) (node (node (lf 47830433718291) (lf 8121147449) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959873587) (lf 12885426181) (lf 3959873587) (lf 3959873587)) (lf 56630687883331) (lf 1826911)) (node (node (lf 120409073901723) (lf 3162371) (lf 120409073901723) (lf 120409073901723)) (node (lf 855784546461073558) (lf 12885426193) (lf 855784546461073558) (lf 855784546461073558)) (lf 6241755205) (lf 13134568226422340206660)) (node (node (lf 11476967587) (lf 3211569) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860077) (lf 117660227125306) (lf 68723570860077) (lf 68723570860077)) (lf 14698569923) (lf 132506789388489)))) (node (node (node (node (lf 1597603) (lf 1126030764565872842) (lf 1597603) (lf 1597603)) (node (lf 12148121765) (lf 3195197) (lf 12148121765) (lf 12148121765)) (node (lf 139101174472861) (lf 119860189937736) (lf 139101174472861) (lf 139101174472861)) (lf 119311307415701)) (node (node (lf 663569) (lf 132507192107185) (lf 663569) (lf 663569)) (node (lf 15906218155) (lf 3482023) (lf 15906218155) (lf 15906218155)) (lf 4765294659) (lf 122610379350227)) (node (node (lf 7896026202252887867526) (lf 16980599003) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33538661834773) (lf 17046683653) (lf 33538661834773) (lf 33538661834773)) (lf 48933703852101) (lf 140202699612367)) (node (node (lf 14832378013) (lf 3178765) (lf 14832378013) (lf 14832378013)) (node (lf 12416639129) (lf 17046683665) (lf 12416639129) (lf 12416639129)) (lf 6375989319) (lf 61029942616103))) (node (node (node (lf 1122439) (lf 16980517101) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 3244363) (lf 15503646887) (lf 15503646887)) (node (lf 69823216705591) (lf 125358687682646) (lf 69823216705591) (lf 69823216705591)) (lf 118211661586583)) (node (node (lf 14161240211) (lf 974899) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 3219847) (lf 7449468967) (lf 7449468967)) (lf 55530236715075) (lf 1810525)) (node (node (lf 101715094462613) (lf 139105000063164) (lf 101715094462613) (lf 101715094462613)) (node (lf 828761849185206420) (lf 13422362631) (lf 828761849185206420) (lf 828761849185206420)) (lf 128107132035269) (lf 122060556402848)) (node (node (lf 10671579287) (lf 3211543) (lf 10671579287) (lf 10671579287)) (node (lf 33539064487963) (lf 100067638165556) (lf 33539064487963) (lf 33539064487963)) (lf 114912858317001) (lf 1071984270166999238))) (node (node (node (lf 630829) (lf 1957999) (lf 630829) (lf 630829)) (node (lf 15637880997) (lf 3539287) (lf 15637880997) (lf 15637880997)) (node (lf 105015911309471) (lf 139653278580836) (lf 105015911309471) (lf 105015911309471)) (lf 66526426865689)) (node (node (lf 117110136283283) (lf 8121147495) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686383) (lf 139269) (lf 16174686383) (lf 16174686383)) (lf 125908377247941) (lf 139103053766869)) (node (node (lf 32437673615379) (lf 1148555359906676926) (lf 32437673615379) (lf 32437673615379)) (node (lf 93696104730988573316399126) (lf 16912449543) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 120410282221763) (lf 15504007363)) (node (node (lf 106113677893785) (lf 3178789) (lf 106113677893785) (lf 106113677893785)) (node (lf 7010609527555859234970) (lf 116560447045686) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 6107619411) (lf 66528037642313))) (node (node (node (lf 647215) (lf 17114718439) (lf 647215) (lf 647215)) (node (lf 12550774955) (lf 3506533) (lf 12550774955) (lf 12550774955)) (lf 4362575905) (lf 119311307448473)) (node (node (lf 47832446984211) (lf 136904835801273) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959840787) (lf 14227767301) (lf 3959840787) (lf 3959840787)) (lf 118210990497987) (lf 69825364451359)) (node (node (lf 981886983952629915) (lf 3227907) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279136309) (lf 14227767313) (lf 66524279136309) (lf 66524279136309)) (lf 13758980293) (lf 13134568226422339960868)) (node (node (lf 12013854883) (lf 3473717) (lf 12013854883) (lf 12013854883)) (node (lf 68723570810925) (lf 131953878499386) (lf 68723570810925) (lf 68723570810925)) (lf 51133264076883) (lf 15638241481))))) (node (node (node (node (node (lf 286739) (lf 9150666052579048063176) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 3424567) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115557187741) (lf 116561118134336) (lf 106115557187741) (lf 106115557187741)) (lf 46734814781461)) (node (node (lf 1302663) (lf 140203773452495) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 3457383) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691389089) (lf 136903761928345)) (node (node (lf 87421443301523) (lf 136904768684216) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550856883) (lf 14630821978) (lf 12550856883) (lf 12550856883)) (lf 118211393151171) (lf 14967070927)) (node (node (lf 4093911069) (lf 3326211) (lf 4093911069) (lf 4093911069)) (node (lf 66524816023605) (lf 14630920282) (lf 66524816023605) (lf 66524816023605)) (lf 15906513101) (lf 130307766132933))) (node (node (node (lf 303109) (lf 1126030763894587562) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 3440961) (lf 1368103) (lf 1368103)) (node (lf 9298010295745849426076) (lf 138551887888456) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 972894631594852500)) (node (node (lf 1812111379) (lf 132507057660081) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 3506547) (lf 15906218149) (lf 15906218149)) (lf 13624713411) (lf 121510733439131)) (node (node (lf 31337759301653) (lf 2056411) (lf 31337759301653) (lf 31337759301653)) (node (lf 11363464596172608782356) (lf 1187975) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 99135754527523827993837576) (lf 14967087321)) (node (node (lf 1302559) (lf 3326221) (lf 1302559) (lf 1302559)) (node (lf 136902151184565) (lf 105563317338136) (lf 136902151184565) (lf 136902151184565)) (lf 14966989007) (lf 108203214782563847118798918))) (node (node (node (lf 9739988966106397196292) (lf 15906676909) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 3375445) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 96114251527134608588390430) (lf 139652339056726) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 999917878962077846)) (node (node (lf 46732801122323) (lf 811059) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 3473789) (lf 11745452199) (lf 11745452199)) (lf 55531042054213) (lf 68725718605853)) (node (node (lf 119307280490633) (lf 2089087) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772698647) (lf 14362402902) (lf 31339772698647) (lf 31339772698647)) (lf 8560262142083443769540) (lf 6913040483)) (node (node (lf 14966841503) (lf 3473689) (lf 14966841503) (lf 14966841503)) (node (lf 105016045559987) (lf 117659824472116) (lf 105016045559987) (lf 105016045559987)) (lf 16174948559) (lf 1071983720075411622))) (node (node (node (lf 1286277) (lf 69826438291503) (lf 1286277) (lf 1286277)) (node (lf 1044931881714614408) (lf 3195229) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 140200551833759) (lf 136355548954736) (lf 140200551833759) (lf 140200551833759)) (lf 119311441764505)) (node (node (lf 6641530511650192507012) (lf 8523800631) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174817457) (lf 10201636888) (lf 16174817457) (lf 16174817457)) (lf 8412670172896167501956) (lf 16980353237)) (node (node (lf 102815008792731) (lf 8523817025) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642841255) (lf 10201735192) (lf 105015642841255) (lf 105015642841255)) (lf 14698537163) (lf 57731139264549)) (node (node (lf 2617548835) (lf 3227943) (lf 2617548835) (lf 2617548835)) (node (lf 9224227823600260169882) (lf 131953610063926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 14430150867) (lf 136905372803303)))) (node (node (node (node (lf 1335429) (lf 16040960171) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 3178809) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 139100906021045) (lf 126456722931776) (lf 139100906021045) (lf 139100906021045)) (lf 51132995510293)) (node (node (lf 1695903) (lf 7584211053) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 3244397) (lf 7315234859) (lf 7315234859)) (lf 7121298999747529801888) (lf 51133398278171)) (node (node (lf 118208171548823) (lf 8389615707) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824083) (lf 15436128358) (lf 12550824083) (lf 12550824083)) (lf 7896134315035445444742) (lf 17114587351)) (node (node (lf 6241624093) (lf 3482023) (lf 6241624093) (lf 6241624093)) (node (lf 106115288719541) (lf 15436226662) (lf 106115288719541) (lf 106115288719541)) (lf 8707854109071898132676) (lf 1062977070778040484))) (node (node (node (lf 1351813) (lf 62129722662957) (lf 1351813) (lf 1351813)) (node (lf 10847144912192639614982) (lf 3342661) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 69823350956091) (lf 125358553464916) (lf 69823350956091) (lf 69823350956091)) (lf 52232641470487)) (node (node (lf 10403094675) (lf 8892402629997261095088) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 3408249) (lf 3288719403) (lf 3288719403)) (lf 14161600707) (lf 122610245001371)) (node (node (lf 48932092846103) (lf 8389501021) (lf 48932092846103) (lf 48932092846103)) (node (lf 103916265447603) (lf 12080701492) (lf 103916265447603) (lf 103916265447603)) (lf 128106595147973) (lf 14966988961)) (node (node (lf 2080595991) (lf 3260687) (lf 2080595991) (lf 2080595991)) (node (lf 12953526425) (lf 119856968712216) (lf 12953526425) (lf 12953526425)) (lf 16040714443) (lf 108203214782563297027211302))) (node (node (node (lf 237585) (lf 132507057823949) (lf 237585) (lf 237585)) (node (lf 12416589991) (lf 3490133) (lf 12416589991) (lf 12416589991)) (node (lf 140200686117051) (lf 136354072559706) (lf 140200686117051) (lf 140200686117051)) (lf 66526426882133)) (node (node (lf 46732801187861) (lf 2056403) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 3408255) (lf 16040452263) (lf 16040452263)) (lf 117111478853827) (lf 12839492372788972978204)) (node (node (lf 7969822190145161576596) (lf 115457101795695841518534718) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638307581975) (lf 15301927012) (lf 34638307581975) (lf 34638307581975)) (lf 8560262142083443769480) (lf 6913024035)) (node (node (lf 10625473221738958618640) (lf 3195163) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 103916399648939) (lf 131953475846196) (lf 103916399648939) (lf 103916399648939)) (lf 16174948553) (lf 57731273498697))) (node (node (node (lf 1679517) (lf 16175194319) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 3342687) (lf 1400875) (lf 1400875)) (node (lf 9371810785588751483038) (lf 139654620758136) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 136903762043081)) (node (node (lf 7822230220957885309060) (lf 2039929) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959857203) (lf 12214902838) (lf 3959857203) (lf 3959857203)) (lf 47834058006599) (lf 139103053717709)) (node (node (lf 120409073885339) (lf 8389533761) (lf 120409073885339) (lf 120409073885339)) (node (lf 855785096552530070) (lf 12215001142) (lf 855785096552530070) (lf 855785096552530070)) (lf 5167996997) (lf 59930430971973)) (node (node (lf 3422871587) (lf 3244331) (lf 3422871587) (lf 3422871587)) (node (lf 33539064504365) (lf 105565599039546) (lf 33539064504365) (lf 33539064504365)) (lf 14698602707) (lf 16712016103)))) (node (node (node (node (lf 1597575) (lf 16846282923) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 3440955) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557138589) (lf 139650862661696) (lf 106115557138589) (lf 106115557138589)) (lf 12544200348022960848916)) (node (node (lf 139273) (lf 111225344864161882050265136) (lf 139273) (lf 139273)) (node (lf 11879686315) (lf 3309935) (lf 11879686315) (lf 11879686315)) (lf 869299194036617376) (lf 104576584825608357357961242)) (node (node (lf 118209782210711) (lf 8255135803) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339638579237) (lf 16644087928) (lf 31339638579237) (lf 31339638579237)) (lf 8486466157489704943750) (lf 122610245099727)) (node (node (lf 14832345243) (lf 3178761) (lf 14832345243) (lf 14832345243)) (node (lf 12953526455) (lf 16644186232) (lf 12953526455) (lf 12953526455)) (lf 7449747535) (lf 1892455))) (node (node (node (lf 188423) (lf 13429734148748914294828) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 3457353) (lf 15503515811) (lf 15503515811)) (node (lf 69823350956063) (lf 138552693194836) (lf 69823350956063) (lf 69823350956063)) (lf 103367511432038939215052822)) (node (node (lf 12013723795) (lf 1007735) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 3506553) (lf 4228243499) (lf 4228243499)) (lf 8338874188302428700867) (lf 9224371956933029609626)) (node (node (lf 84628054252200188107210760) (lf 139105067049149) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103915996881045) (lf 12483354682) (lf 103915996881045) (lf 103915996881045)) (lf 128107668906183) (lf 14564335777)) (node (node (lf 10805829783) (lf 3195157) (lf 10805829783) (lf 10805829783)) (node (lf 9150449853405433594008) (lf 136349643374616) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 8781650092566125297862) (lf 128108608413863))) (node (node (node (lf 368645) (lf 139104127590605) (lf 368645) (lf 368645)) (node (lf 12416589989) (lf 3424599) (lf 12416589989) (lf 12416589989)) (node (lf 140200686117039) (lf 131956697071716) (lf 140200686117039) (lf 140200686117039)) (lf 66526426882073)) (node (node (lf 117108257235091) (lf 1728691) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124826914795126800) (lf 1105925) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 117111747322053) (lf 16980353243)) (node (node (lf 1269787) (lf 140204511707326) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 16107233392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1486230763086635074) (lf 15369789635)) (node (node (lf 106113677910169) (lf 3211553) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911276699) (lf 102266795671606) (lf 105015911276699) (lf 105015911276699)) (lf 6107603027) (lf 66528037642341))) (node (node (node (lf 385041) (lf 132507192058031) (lf 385041) (lf 385041)) (node (lf 11745468587) (lf 3391845) (lf 11745468587) (lf 11745468587)) (lf 35738356260897) (lf 16711885013)) (node (node (lf 30238650343447) (lf 8121032793) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405347) (lf 12885991488) (lf 3691405347) (lf 3691405347)) (lf 56630687948871) (lf 52232909938767)) (node (node (lf 120409073868947) (lf 3187075) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 12886089792) (lf 1515577) (lf 1515577)) (lf 7315497029) (lf 13134568226422340206628)) (node (node (lf 12013838499) (lf 3375413) (lf 12013838499) (lf 12013838499)) (node (lf 35738221977645) (lf 119859250413626) (lf 35738221977645) (lf 35738221977645)) (lf 14698569875) (lf 16175145189)))) (node (node (node (node (lf 873787397950718084) (lf 1126030764565872810) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369347237) (lf 3162431) (lf 15369347237) (lf 15369347237)) (node (lf 139100905971885) (lf 125357748158536) (lf 139100905971885) (lf 139100905971885)) (lf 121510330671253)) (node (node (lf 1187977) (lf 132507192074449) (lf 1187977) (lf 1187977)) (node (lf 11879686309) (lf 3359091) (lf 11879686309) (lf 11879686309)) (lf 5033730115) (lf 122610379350219)) (node (node (lf 7896026205551489900678) (lf 16980598971) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 29140480991253) (lf 17046741118) (lf 29140480991253) (lf 29140480991253)) (lf 57729259970569) (lf 140202699612319)) (node (node (lf 12684861589) (lf 3195149) (lf 12684861589) (lf 12684861589)) (node (lf 16711622839) (lf 17046839422) (lf 16711622839) (lf 16711622839)) (lf 7449731143) (lf 57731273252903))) (node (node (node (lf 1237127) (lf 16175177933) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 3342667) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216705583) (lf 126458199326806) (lf 69823216705583) (lf 69823216705583)) (lf 122609976533143)) (node (node (lf 7748434236364146507923) (lf 1007715) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 3375485) (lf 11879702699) (lf 11879702699)) (lf 55530505150531) (lf 51133398294605)) (node (node (lf 101715631349911) (lf 139104999932092) (lf 101715631349911) (lf 101715631349911)) (node (lf 846776247694688404) (lf 13422878792) (lf 846776247694688404) (lf 846776247694688404)) (lf 114912455598217) (lf 122060556337312)) (node (node (lf 12819095707) (lf 3227927) (lf 12819095707) (lf 12819095707)) (node (lf 67624193450011) (lf 102266661453876) (lf 67624193450011) (lf 67624193450011)) (lf 14027448525) (lf 1071984270166999206))) (node (node (node (lf 9887797121271134814212) (lf 69826572574823) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12416589961) (lf 3359067) (lf 12416589961) (lf 12416589961)) (node (lf 140200551866551) (lf 131956831289446) (lf 140200551866551) (lf 140200551866551)) (lf 66526426767385)) (node (node (lf 99516339658901) (lf 8121147479) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607919) (lf 1187845) (lf 132504104607919) (lf 132504104607919)) (lf 7822338331541218279556) (lf 121510733455517)) (node (node (lf 50031738740763) (lf 8523849849) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091763) (lf 16912539772) (lf 105015777091763) (lf 105015777091763)) (lf 13758980291) (lf 15504007331)) (node (node (lf 10805813401) (lf 3227941) (lf 10805813401) (lf 10805813401)) (node (lf 9224227824150620029098) (lf 117659958689846) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 5839151171) (lf 132506789404901))) (node (node (node (lf 9961593105864873607174) (lf 16040911055) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 3539301) (lf 102816082649251) (lf 102816082649251)) (lf 96716463925156082222497824) (lf 136903762026649)) (node (node (lf 47832447049751) (lf 16712007896) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282405043) (lf 14228168788) (lf 12282405043) (lf 12282405043)) (lf 127007083520195) (lf 69825364418639)) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (node (lf 35737953558553) (lf 14228267092) (lf 35737953558553) (lf 35737953558553)) (lf 14832738507) (lf 130307766132963)) (node (node (lf 12013887651) (lf 3506485) (lf 12013887651) (lf 12013887651)) (node (lf 68723570810909) (lf 136351925076026) (lf 68723570810909) (lf 68723570810909)) (lf 48933972369477) (lf 136905372803273))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28d44af8523163216e46d5c84d1169369e5868da711a61d4c58487db15f214146d4c6690c89369e58687c9044e1f0c3df850515f21f7458888731b0536963e481cb0fa21f343ea8b1116122be46ca8af51b370b9c6cd4da3883601ca6cdcadf15ae008433485cf11661d043a188b50e1a1c444278851012601cc16881a3092936560e58d7b8cd235ea1a9c227025206bc078805515ba000c0008ad506a62bb408289bb137a27044bb897b130227544e789e902c60594116891705760ad42c98ae905de35144fb899514260f041f581d0991b23ec5578ac313f20ca22c9c2ff07220dc21a9cb01025604a40d780f10052009c012834d06a60d3c2c98b151a5e20143fd87ef15f22c2458687471b3623046468d949b4318546cfc991149d367653b87789b3719ac6ccc029004e008c3bc8a7514ee26544c58a9f146a232c29385d31b2f13a43224d9595fa364e3bc8d918c2a363e53d8a9d149936365278d8b94e227fa6c4c3b11201361e5618a489b0b0eac4824d81999e27f22c9cb01005200942c988c111f635f65578d739316292430a8d6f991a2bf2685c915163932362f386610c861c3c3828b1d12262c122c9cb010246342c6b7822715ba2b546b98b0d045635f457c88fb156a263c51b8d810b2632326c0c22b00ae01540018001139e27b40b1827311f62ab44ca8a131b01360e4b38b1c9b0311f41e04d7f923224f26becd7d160135e66bc86429afb19a40e58971162235ee2e789670e8235e63878b1c9ae735cc3df896712e22c744398b109adf089c6b78b0d1aee2c243fb8971162135c61948ae91ac70e8c11082649a6f2b345654d0b95ea2c04113805515ba009c012800115aa358c5788163139e25ec4d58d371a162c3447d822b1aee2abc55a807f1612262c4c789f9146e0ca42c98ae915f20e8c2018d749a6f089c56e8ad51a6e35bc03f822b1619358e57a8b01044e2b7c56b8027004a00846b18d711a162c3447d8aad155e26544c58a1313f20f0419483e915d20e8c6bb8b09044235d402682689aef1d1c6b44d7595ae0084110833911aa0c14181879109a2007a685c0290046342c57c88fb156a263c51b852709d21f0c6b9c7450ea635a45844d71844e015456e8ad51a6e35bc586822b00fe345c4d44d6f8052009401187e51a162c2457c8d6911f623145578ab51316263c5248a370c2a149c57e84e90bce19843224d6d9a0e2ab26b4c029004e1de466f88fa9ac70ad402a8add1a2e358a69bcd371ad22c326b5c4f10f4d35a6014802711f62abc55a898b131e29dc51b859315f21ff45848d678e8e1de26b1c0570006358a69bcd0b1a6e2be26b2ca37153a2ad26b1c9eb04e533ae49f83e5127a1bb42c68cea9ac319dc47f4d5f95ae00841858309003d08c656e800315aa01fc11889ad1abb2aac4f34d5b87820fac57a8d59873624026abc86b0f7d355669f89009aa72bd46a8c47d0659353e17783289a9b058c48b81649a9726545094d49955a23ea6a3cd17139935161778027004a0ca26a1c39b120535062828d1e9a7f0e9c69ec32915d134ee3f088fe9a73149c51cc991147134de2c98a37131e2ad447d4d1d9086246c49e4d0b8052009c0128d0b0a0a2abc68f898b15fa292453b8615118a1de468e4d3591ba23ea699c4f70c6216843d34d31874e2402697c66b11fd34a628287c29a17342c6944d2d95f213cc2934d2b91d2177437b84f70c6134a647d8b149a4f0e3c68a4d258c6213a43e187451195348e2c98af89a43175c30a4d1f8bce198c3224d1d96121d4c3f187c29a3721cc4594d198cd21c3c3a04323804e009419188fb19bb33744fc4d1792ee27540e845938052008c2c94d1588321262689c2ff072a0dc2688c7e711fd343e20c8b189a1b106449e45938a4e164c2954d0b8a0a1fb433787c311a619124f8ca9513e1342617783f30649341e5668a809a0b131c3bc4d038e8e1dda680c685120533a62bf8ce899ff179c332864299fb1e443c7858b10a201ca67dc7910f1e162c26f4cef8b6633ba67cc8890b66024a67bc285104d33d611b87ef0f8533ce43a809299e321ac4134cef85a2024a676c569050a007a675c29d00e533a62c0893a99cf235c1e886b499cb09d41f14ce388c611840494ce190f2255266fca7719bb2b0c5574cdb81fe03f46484cd99412335e54e8a8699ab0f840e386b499a705dc35a4cd18d7a24fa667c98f14f5333607d8356999718cc3098cbd997a294a664c957101e24f2663c3d511b1331638f871d0125330e4c589f9064d33063ad88d8997f21b44ab4cbd932a291a650c00b0416328265dc6e100e532e62098c9a996f0c34187801e996b207c41382a90b0201ca659cc9b127932c61668202995f22144418092995b2af44eb4cab9356267e02f897b133d32a64ba800a994f1d842b48824994b033c651c00b1943017c4ba8abb1339327e5568c9d959a280a64dc84b109201ca64cc5670e3a1aca64bc30108060f8264ac8d518fd324e2828640992308a41158c8f801601fc4bc8abd135532364bd8c8b935601fa644c98d1589321e25584a7103932162f885f3003d320e11b87c2990304443224c7f847a1f0a63ec38717b131ee61887d1186531e65ed865317bd31de63a8bd9070e2ef263ac37d07022f02639cc7318b231843e58c6698e731cc62a87d118ad31ce3e687d718bd) (q (ReplayFast.packedGroup 6 0x10ac580812b025206bc07880550052009c012802300022b546928dc315ea351c5768105073635e44de836f15d225ec17588d71abe0ca44e789f913fe05944c58991146a293c6908afd0cca241432287c909d213f46d34d4795ea06bc0788d471bbf2c346e5c7ef1b11351e02a8add0002372c58e843d1a8e058a6eec929192d35d657c8d751611372e3cb8dca9b872c040e580f115be2b5c6ed8b1d1b8627926edc1af00aa000456a842f086a058c08289cf157a26f2692c331160204ac09481af00aa2b740008ad508f6349468bc1051a2e26ea692c1af01e20d2c58a8af50856072c0ab8027004a3494574832913fe26445278ddb163a10f44b2895f15e22c4458c840905ce12526edcdd3160a34846df4dd990e6255a6ebc95f1631366e5848d9b15f13756377893a9a4b2bd41d18d249ba72b7c56b871912460724657895c9ba32b0c5604d2595ea10ac0e5815715be2b5c02a8add00022b540e889d512ee26a44e68163087a10e458e807f0e1e16440e4849705b6024a198cb0106622c54117812b025203c46928dc915d9373e33289029b9b0e544814dcb83962b5c4f24d21805200946904dc9873e371e33589029a4b072c56f8d2511ce23ac58e8dc31619371633288fe9b8719ac38787410c8e1cf42d285050b0a23fc3f385d09b830ca44ff8991149e18546dfcd6915f936f63f089049b77179c32284e90a0a2be447f87c90a4d36de2f386449a4b36c45748d25161a36ce3f78d989b63009c01282ed06520d546d7cc9d13ed36661d589009b2f24946cac44f192d35ee48e86b49a4b1e5c0e58ad70052009c33589e5163a349446382ed15d236146d987fb10022c24588877910be29dc3d4898b15053496013802506aa280c4ca89f706522ba46c28db3100a1fec57c8b090e8e36624f2c66b0e1e1d0432186470b4a17c447f88050a210cc6580822f025604a40d780f100aa000456a833115da04144dd89bd12ee25ec4ea89cf02c6059469289e5161935e617f838f06dd35c65888af90cd2173c3a04d698bce1984387864293cb015456e89e49a4b2c0456b805515ba008469288c905de2ba42c98235190a074446e8967163a0ad438788fb0c861f543348af89a4b015456e8d2503a1356e17384969a4b072c69287d10faa2c446bd8af89a4b237456b802113d223ec11a8aad056a32144ca88c50bae2a0457e87ab0cc2365a198c8e102ae015456e800106620bac46388c905da0bd45748af102c627344bb89d50d262c344f2c9e503a11a4e3498af50746100c6928b0904420ce2692c7cd1ad11a4e15a88fb0fa21f344b3896d16222c2458e8b19109a2464207893c856b00a40128aaf1316292430a8afd0bce198415a433191c2072c1aa8a03132a27dc55683310d262c344f28af500422b5c11b8c850476009c012832915d20e8c4f38b1d12be259458c8b1108323236173849893cf2b7c56b89e70e421c8c04949e795be2b5c324850d0f76024c22c895a8d27369447d433191f61f240e58ad7004e00940108693161a279457a83291b5a2ba458483a30fae1f6c5888af905ce141424c82650f860cc4109833711a61d7405f801e93cb360c4f1c70f0f3f25b44b88b1916221e6e48c8db08d2723ec3e48027004a1f443e68b1116120d4c57a82e71ae10d4e3ea8af90fa2365458842b592ce35e2117c12b025206bc078835301f6279c15a822f1186230445b87c915da089c0148027004a164c574832913ee27fc4ca899114a6293c30a8afd0d2618c4274879f1b5e2c32349c90b02ae1bd43498b050c5f17a464642b595da089c2158373072e11ec57a422f81e206bc094812b06a603ec4f387c915da08bc58a8231873e2402117c0f106a603ec576822f05d6089c2c9837506e22ba41cb82ef15ea2bc422f8d82845f03c40d7812902560d4c07d89e711be1f245768227035e03c402a8add004e0094001800115aa164c574832913ee26545098a53153e2b2c317822f161a278c4f2897712f627544e7816302ca177469286f70462074415a83eb078118be46f81af15be2b5c02a800300022b543cd879d0fa2232c58885dd0c5e2c140b2894f139e2c744bd892313ca08b41568cc5140321b44aa49e795da089c0e5815715be2b5c013802514022c541cf8d1306e20dcc57482eb11a2235c1838d5f08562bc46ad832d13f2262c51a8db7161a279c48a8917163a2c142328cc51b7315a435d4db79abe00a401187ef192a13a427f8da78a4e2be26adcadf00420fa41f983eb16322bd449e893f093216341708d538dda01ca4f3c05515ba009c012800300022b5419689f7132a284c52983c1056a08b44f289e712f625fc4e789ad02ca34ac03f4a0195da089c46f89e911f62abc4c589f91401323636986b494030bac01380250b260dc457483971aa527a601380250b2632345744981932628021a9c227025206bc07880550006000456a8b0106a61f246d38aed020a26f44e0859312f6260457489cf13d2058c0b2822d045e0bbc48b82bb056a369458a8d4513ee26545098d5a9b4f0d4c580812b025203c41a68da71b662c526dac3b105ce09aa6d9c7c91a5d36c643989549b4f1f241138da5161a369c57a8dad16121f6c57c85051b5f1d6c3e14dad8f9200a4013802500461d4c3e187bf09d2141457c87dd16220b9c4398d63163a2ba419489f91316) (ReplayFast.packedGroup 6 0x20146f4c3b1120d0d260788029004e009401188bb117a23ac1a488e111ce2c3458a8b1d1bd204e44e2898b13f22924194861515d22bf41d38dce9bd3192c6b48de89b6300140ab8db11c120ddc1c18dc7162929de5618a769c1300a401280230272270c4e289951316280c524835511920bb417a861515d22bc457e84031c0e2c547048d971639382601180250272270c4ca8a0306aa0bd457882eb12be33ac58c4e078cca380a6d8c0f10c9604bc7018b150cba197c57e8af91b6211ec58e4db18bce192c7018b1515be00844af896516322c446d886e70b9e2ba43a186210832078426b89451c0b21540394e038762240a700c1391bff2adc50fca71139104ae58080f10256287c5804de995fa196c57c870f1b75287e3258adf15ae287c6f48b1d08f635a458a8afd0cb623fc57c87ed0e1e279432186470372233c6778954943f192c6f48b1d0e1e287a6f4cde91bfb259c58a4de98c96377e6ef8afd0cb62be44b48b111bc71ffc47f4ddf95ae33fc2f388ff0c8a16c46dfc96312d22c6458887ff0fce1b9c28884a50c4136ee28286469447280c5668a229b07192c6714d4d900a23fa671c8ff100a2be432d8dbe956311ec6c14a31931a2ac24e6cabb139925ce4b48b1088f719746df412b95da0dfc00280f1004a008c09c89c3138a271c4ca898b131e280c5248a37025611ec6718b1912da2c546a6842b00520094011897306aa22ec475861514622c324b9cadf15ae00a401288c905ea25ca671c42b08ea2bb40ab8029004a261458e88e712ce0d5458a82eb11920bb417a861515d22bc457e891f081e0f9467f82c9038e11c2518cafd0cca36ea4b9c61515e22bf4671872119fd11ee078834d12e62c644b6847a92e7055c51889729baf2c1448e893e946327144c58a49130b246401480250e1e35a457e8d210c2a186458285d30d7a1ad2095c9c3132a280c0788985025628c26a6c963163934f649283e08257055c0958b1d11ce10d41aa82eb05da0bd45748af115a7103c6f4498581e20d344c28a31963225b44b18b15163a1c3c3358a1f92b2276e4678642930b04ac4b9cb1d12ce11ee58a866b045f27144c589f9004e009448183ab1a7904ae56f8ad7123204a64ab89590e4632ba002c1af02ae03c4094812b045e03ec576847b15ea00143ccc79908aa112458e891515e11e664858adf15ae1e6458c890f122224345828af1163a0c1c1f3895906ea0b1c662479992162b7c56b879915e2245448b8b1d160a255c4ac888519891e66183840907c1166602a80011a9913e601480231bee24044818afd0f9219ec57c852709e6377a223c82b0f96340a198c919197d001657a8aed0396015456e800103a227544eb89db12ee25ec4c289a9139a287c5188a6715a6058c0b285dd000a115458e86f906622c542238b19004e378c6f98d0915d1111e013802506462ba41778dfc8663115458e8dd70396115458e88e50856009c01287990647106417f838f09320ce41248370800b2bd45768027004a001458a839b1992124c57483e91bc60cb2002caed000a2c6446f807d12be2c7203ec9210661001646f85dd15ea2bb402c805515ba009c0128ad5125a380457482ef1bfe0ca41dd89f713fe0c8c4ca899114a6297c5278df70da2001437c843f0d2a18c42cc807e800b24b446f800515aa2c7422389731232256403e87d10fba1bd427c86309c0310641c784929bff237c2ee8dff163a1be446f8027004a35e43cccae905de0ca44fb89f9132a262c5298a9f15962abc31888cb129e23ec27487450f3221743e487bd161937fe48c83309bfb378c1944df5860e0dba23dc22f01f62bb4095812902ae03c4013802508f62c546fa8b191be62ba46f183fb065937ee33b8df9873e240a6fbc029004a33b26fac0f1004e00946f18df315d20ca419682eb05de0fa45788ceb923e2b7c0108cea9be700a401280231a260e5448189010cee1a043e48afd15f2175430a8a49131628d46f8c52709e608f45864def8e2637aa23dc47b045e03ec5768adf15ae259c58e84651bdb119c04983bf0e2624646f5c88312a911ee11780f102ae04a409580fb15da11ec58e8967162a37ac4b18b189bd703c46648ae9004e00946f1832d06520fa41f582eb15e237a648f83e09bc700a401289ff1322293c1cf89030cee2bf4676c5d50c29332617f839506dd11ee23d8b15199223441cf836e99932b7c56b895912ae1c5465749e9919627dc5668a9e88f7237c1988919077f25b458c433195be2b5c4ac89570e261c540498889059e21ec586837516221f4417589e8845f072c0d7815701e22b7c56b805515ba00840008ad516020cc4485822f08560efc5788163139e25ec4d589bd020a11ec57a8cc9163a2434489844316322c1403f84090bde16441f083e3061e0a0c67680930e361aea23dc47b045f0cc4117812b0252378a6f3c7170ace1aea6e9c90b15be2b5c22b845901261c8465789549993242c6e98b05122e243c5788b19081233241f14de39186230445b8b01035e055c0788055005200940008ad51bca2c746b48de315fa1854523899514060d54576810508be26f4578897b122e273c0b24de5921624344898b19160a17bc36b87050d69378e4858de18e1e25626e1c4d30c41369e48f8c969a8f2b7c0108919127e24f437786f11a4b216403943318662))) (q (q (ReplayFast.packedGroup 6 0x27e41948ae912ce25fc58e434f82ae1e6457a8d391186009c0128023027227144e3898b131e27e451b832906a22ba2117c12b025f06bc0018599139e25ec4de88c1000a03c401480250046000456a8b01020a04bc1178b15070604e46b989c4845f04bc0d780030b32273c4bd89bd15aa00040828b01000a08bc46088bf0052009c012837706f60dfc5748af51aaa2404332866f0f921fec57e8af916123644682422f918200a40128023027227144c58a490c2a2bf433288c3045d04be580800302ae03c40978b1508f6379458e412f800603c4580812f15f2201432588fe825f196c6b74003800a03c400180fb15da04ac097834f1629359e01480271acd35d626d878c869f0d3c57a8d7506ee0e245748ddb85fe2b7c56b80211af2164c228845508a62c74049896512be2c4458c82e708320c8c2e3833903c2093410e807310a622d26d3c84f116935d61a78d0f15e9357e426893c9a1f008c01281391392264455b89c5131627e41cb8d0f15d2351447b8af09a9f214c7024d0f872e237c6bc859311f6115411e8b1d161a257c68782ac9a7b11546bc434f82ae009c0128023071604e44e2898b13f2259c58e897f15d225b46a2834f06522c6457883e905d633aa520c5cf116525fe17f8adf15ae164c1c882391bda0dba0b1cc8913f504be00180fb15da001409580f1025e0ddc0b18b1d1a722bd422a897f06e6265454089010fde29044748b0c9a730ddc0148023070a2ba4689823d12022c343e4880511d22be452084f31a722a22696cc891495058e0788005000603ec576812b025e0ddc0b18af512fe265468fca8111ca24046e587c9100a20043fd8b0d15f22c4458484f310be32de3a387a694831f24113823d100a1fec5868af9161213cc4c2c7470f5525fe1bb8973946624041dec7c90052008c6e588051a5a2c320b1c377120220044b9412f804a008c09c89c7131e28dc1a88ae9069e0fa40978b1d02c62bd41cd845509220dcc1288900825f008c0128139138e263c51b835115d20d3c4e2898b13f2009c0978af5073623dc57883bd065123de2248df4888708f43df43518052008c689839512021f244028df115f1058e0ab83e902c62bc41f58df315d1058e183845f1a7904be0ab8963163204bc5788df315d20fac1a7412f860e33ac1f4840f069e2ba2095c0fb15da192c32b8df91629000e00281af01e201540008ad5160204ac1a18105137626f44bb897b1482273c0b18003025e2b7c56b802106a20ddc1c4838b15d22bd42c9823504720bfc6bc8c8508aa114c58e809312be259458c8b1108321c342e382e70672192412683bf8b6622ca1a8c025004604e44e289c71316263c4fc8a49146e351457483bf15ea35e422a8b1d12be25941a88b18877f259c58e83bf02ae26121ddc721110e25521a8cadf15ae016456e80290046008417f8d79071e10641b8845108a60ce404981f30b221c3464285bb0c9213a4280852315f10d1628287bc855b1f243ea87cd1ae904be001800100aa06bc56a812b068604144de897b139e058c4df897f135a2c040788adf15ae2b74325812f0cba197c23d8afd15f22c742f38d1f0a0a190c2d884fd161a1c446af8093055a01fc43283450856376c1b7839715e90d1656f8ad70c96197457e85e70c86197c57c8d1f0b621c4404986f508f62c7446d8027004a253c565899513ee0d142288d791a9e2ba21a2c47b163a259c57a400380aa06bc0008ad502560d0c08289bd12f6273c0b18b01000a03c458a800308560eec6648ae9068a0d2c1a7c027004a008c09c832d1a7e27121a2c12b162a192c6fc4003962a01540d7800115aa04ac1a18105137a25ec4e7816316020014001834506970ddc6e34349859a024a1a2c025004604e44e2898b13f2351457482af8cd63732001cb1500aa06bc0008ad502560d0c08289bd12f6273c0b189ed000a192c0978d430c962c5402b800315ea37345748d4505de0fac4fb89f9132a262c5098a25078211fc157827282572c0400281af02ae03c4012802315da04ac57a834908560d141a783510696382c58a8443027227144c589f9149223dc58e89ab8e1e35a44ac8afd1246348458248f7885610f45788027004a0ca44af8ae91b4e2c62221c42b02ae015456e800115aa197432f847b15fa2be458e8443087a2bc40b189cf12f626ac03f85910bce192c56f8ad7004e009468f864309d2141427e8711161a024c4328cb715d20ca44fb8995150223dc3d64cb795ae008465b840307ba09fc00f80dd017d382e57a8db18762371a6c1ce0b15e935561d389029a7f2b0c4fc4349800a03c4014802500460d246d88227068e0d346c18139138a271c4e4898b131e26444fc8a49146e2adc69f8b1d1aaa2c543878d6915fa18546d685d315f2385e33486429aab00a40118e1115f235543e4852709d21c3c33586469aab009c0128d549a7f34fc70b8b149c331f5447d4e17844e385c57c8dad91f61f543ed8b0d1b5a2c2270bc669005200947068afd1c2b185469085d3160a384e38286429a7f19ac01380251a7e240a708c66f1a99360e7088b1d08f6360c58a4e118c96382c58a865d0cbe2bf47068af89c1f173c40182e7116538362f38adf15ae008468f86430b621c4404982db12be259458c8b110dce173c40187430c4222d40f084d71c09382e3258e029c13) (ReplayFast.packedGroup 6 0x15c58e890b00aa34f457a405592e225b402a405792ce06a457a405596220ab458c4003800203ec5768005162a03e4095800301e20ad402a8aed15ea2c7422a88df00f9015657a805700aa2b740138025004625944af8b1116320c8c57486d115fa37dc5248a4f131626444e289ff02720cb46a281d10802275c55e8a1c8da32c6402c805515ba009401185fb0f8a247448f8b0515e2177437c8d4513ee27e44ca898b14be271434b81390da207446568a6686470c8c0e58d0e856b00040028b150256009c0128023056a2c744b6897116322c4448c82ad15d21f1457e8df71492293c4c58991138a27fc6a881388f8b1b9c349c83d12750ab656f8021055a1bac376807309f3215420f893c855b2b7c010893f12760936210841f1a7104be27987a68003001458a80f116020004097837707120e0c1c58ae915da2bd447b8d7915e2374c685412f800203c40958005162a2c040978af5121606a458e8dd31bc106a64858915121a244c4b28af116322c145888409107a1b5c4a0412f916e0094011812f12ce2c74675870f13c604e458681cb131d04be4608029004a35f2000c0f10256001458a8b01049a0ab4576812f15ea0e2402a8add004a008c0008ad509f2262c4e281390352345a27cc9f91a8a2bc41a9c39711ed04be1c480250046259c58e835319d604ba1a9c029004e009445d88bd1b810ab60028b15071204ac013802500462384176832913ee27e44ff89951316264450189c5146a2abc527813911f604ac0028b1511c21f2407b80f115be2b5c1568af506a62c744d5842b08ae11641aa8093044e36b457c8da50a022c3444387c486a72bd40e5805900aa2b74014802512ca257c5888b1903a2275c4bd8a6706a62c3434984f915f91a4e01480230bce19843738d410c8a1d0c4f28af886a71f243e687d51b350ab64b383531a3e2c72126c005162a0ab4576869315ea03c45748b011af2115458e8adf15ae114c228809305fe0e3c1b88021046a32144b2895f16222c642e382e708321c3419c8649049a33bc459479f90761e3a349c005162a0e2c580812b01e2009401182b5163a1a4c097c13903961c3c097898f0f3e2c324c7c8dd11f625c43ea8d708d2733ac46e8d1e856b00146fe42ad81e204ac0028b1515d203dc15a8af507062c040018adf15ae348458e86931632106448c893f0d7a0ab4586870f12aa2564168888708b2024a156c41911c200a401282ad11f635dc5578b091316351c5248ab08d270ad457a838311c22c0402a8add004a008c6b981390396074438789d512ee26a409788fb12d61f24588898f161a1a4c21589e78746356a4c7c87312b6255422b88cd119e279c3df412f9ad22bf43878029004a008c5578ab51316263c5248a3719c604ba349c1cb070623843498d2311f625ac3ea8b1115f2173c68c4d238706238456e8ad5155a2abc55a89951316263c5018a49146e0d540978da5045619a4691807e9ae700a401289c3138a26544c58a13149226ac215844f1ad22bc457e82f5078624cc30c4d2181e204ac0028b1515d20ad457a8383160200940118d210272072c4b2895f16222c6420c8d6f87463232690c029004a27144c58a4912ca257c5888b19083235bc57e86191a421af46eb4d6f95be00842f386610dce18944a280e51a9d34e64298072855b0e8c15642b592da2c641c188e1160200940118967163a246467581390e1e255442e82b51a3f278c58642b58706238415a835311f50ad64708aad056a26542e988c5150219242748da50f4d33ae4e289c9131626445248ab711f604bc4f18669161a1f5457c4ce38cd2185430c8af90ba61af4324873f13cb13a42dc852293670c0420183388d270e0c47082eb118e232417a869315e126261d182e7091d13e630c8d210d9d0ef603f8989136504be6b4812f15f9001600280fb15da04ac07884f906ee34e457a8029004e24041de8dcb0f921fec51a8b0d1612262c3a38d9c92e70fcc1e144f9825603c400280fb15da27946718af512e62ba41cd88f715e20bbc0138025065227e44ff898b132228d452784f892e7001407d8aed01e204ac4f28ce315ea0e6c6bc897308aa265468f8b1c99c7009c012867715fa37cc5748df7149a293c4c7899114f627fc196832907d20fec1f582eb118e2c64578891f15be00a4013802119d624f449f819710521634039877b10b22c22558c61915f927966fc8aec939f235440f400581e22c04002866b139e2c744898b05069717bc709400596020d2c580866b000a380c57a400581e2000c0958b01000a2c744e7cadf15ae1c3c3218647119e23fc4ac895519de1ecc0dc89e4800b273c57e8969162223fc3e487ff15f204bc01480250046291c52489951316297c4e28a350272149c29581cb09d216e432386450e861bd438285d30d7a00124e7c5e719fe19142d88d69163a23fc56b8dbe92ff12942884599924e23621a8c395120904be01480251c2904ae095812e845f05dc1f3412f960204bc58a822f06a22bd223dc84f00e50d46078847b163a197c57c865d15fa192c706434f883224fa117c12f162a03c45588b00825f360c0978b0082532494094412f8c9603c40978ce3163904be32580f11bbd001634b8b04800703c401380250046055c0028003118604bc07d8aed0f322bd4117834f162a0e2c09c89c51316)) (q (ReplayFast.packedGroup 6 0x53402b8e7c86c72dfc46b8e750142027c1b18b67029a0ea473e436396fe235c73a88cf127a175437a80a3014238fc72b80c1019a2dac19f8363092a0f845bb8b731d0e0ddc1c88e8516de296c07d842d05ea2644505835686c73a1c1bb88cf127a1bd4215895306c6294c52d8995132229d4505839116de03ec1ab88c7040a20a4735884317262e2c3bb83ab0fae2e5a71fcb7f11ae39d446786f5148e26545298e3f12a63a0c1b180cd1d0e2daa71fca47132a294c2ea80a30142255c24a83e116ee2dcc71f8e8516d60fac73f4e3f91be23b44748b9716de2e3c71f88fe9d07293c4c889ff148e265452983770dea254c1b188bd11be23b47438b9716de2dac1cd845f064e2ddc1f58b7286c7234c5bf85d5014a027c0328ae30c6618c407d84e916de0d8c3e38b8f09e62dec2a4854f0f0e12a42724e758baa1bd405280a30142027c481849902a62e5c5bb8b6711be193c1c58e6d1cae291c52489951316294c5578e8311f6254c3e4897111662e4a736c0c1019a0cec5b54e1d8d3a019403087270de6020404287251ce2235c46988cf16fe2e0c2ea86f50d7a028c05089391cda39d45b386511cf63a2c48184971d062e5c5bb8a5311be0e2c4ca8a47155a184447d84b90f9238743c68b8a9d17194404284b31d1a294c4ca8a471d1638ac5b54e8b8106018c7454e8d92ae021425983e90106018c73f8b6b1d17103c744c28710493a1e46f88ed172e0e545b74e858c6603ec1c88b6e9cff19442ea80cd1cae363473f40bd8102018405e817a9d07240c1b78b9716de237c740c0fb0c6539fe052809f06ee0c9c45e82ed0c622dbc274837510fa2e3c27982530a9e2dea73dc081164e02e408d4e7596fe028404f8081164e39d473e814d02aa02e41ce81209ceb2e0c050809f01022c9c02b8b9711be193c73a814d02aa02e41c981209ceb1754050809f018239d2736cb7f1706175437a80a50146028404f895311622e4c73d8b671cda2e5c46f864f1cfe030473e8e759cae0cd45238153132a03c473a4e7f8142027c0408b27029a05541b28e7e9cdb028404f8081164e240c73683a11cfa053473fc0b9024139f60308ae3016603b273dc06300c219447398b97120639b42408b6b0846033422f8e5716de39e65238e7791da03ec4ca8e7594a618ca739c65107d2237c4b88b7708aa10645b78b6b070603ec17680cd0c66397e72f83269ce3007400c869d0e1e17e2737c4b50ad539b64818481010602042078dcd08d139ae05280a310da39a641e88b09ccf1c2439f4e658baa1842731c85d0f4d3986051809f073e37b272fc07d13ed388e2fb8178931b1754052809f15962b444ca898d148e295c7114e5d89d2152a72dc85d12a939661cd8b6e9caf17543094e5584861f1a729c2430f85394648e86d7127d28a648c893a9327264c5144d919b221dea696cd2d1269393e49289569c9b03ec725c2f506ad322649a8c8914f1392627987aa9c8f0e3c24c4e45898a1dd2721c5df12ed390621683569c7f1ed41ba4e3d8fce240271dca03159a270a71ccb2315be025406280cb194538de48e893a8a3718d428d813492f32af44bc4cab995601fa71ac2ed06ad38ce05180a1070e0df470f8b769c6303241934ced819a33b2717c2ef16e5346e05280a31a3526764ce805e9c3b029405187c90fae3872716c6f50e7d38ae2ea80cd0c2538a63ed8e27898e1dd2712cd910ee9388e3188615195313a425c854a92ef25dc6544e2189e618c270fce1316dd385670a8ab69c3b22d45c94e1b8fae2e4a70acd9f0c25384e22a84969c1b028c050896d16ee24d44af83e907e62e7c24a844f16e5382e06683269c0b131c3ba8d8f0c21379e49385ef1bcd12ce46c84b31b7e1a9449d4dfd894e15f42724df98bd21ad26eacdf51b46214c6ea4df5927e24f43788d4e9be71d1c4358c609b4f17346d340b7816e04626f8c3971bdb08f41354da3883a368a6f2c5ef0bce1bca6efc87704821efa6edc39706d9375e6eb86eb10ae24ea6ebcd251b81374e0f086ed0e79370649d893d0dda368a6dfcce90ad536de4aa895908b233ba4c7c50d131d36b62c484de9b4b19ac61e4d9d8d0219ac60d4d9b8b1213926c1c877116535f605080a5170619ac3a04d77987a1f2c61f4d7390e62e3a6a2cd2310ae21646a24d71961e2c2c6a8c7530f21351e691885510a6351665d80731a73107449f4d23927624f420d8cba8a63190c298864899771b8c65d4d2188ae21ec4ad4d1f88aa346648c89589a2f0ebc0f181529a1f1a0c3a04d0b88320cea675c5030f79338e3338db6995f1c3439c4cad90d61ef2642c1e319192bc60ce858d1c092bb6173849095d313443c84ad5916a0b144554ab185c209b2533c23304d1287611a837093cb235c1b749e3953a28da4d5c70d0a02191a4c7c8750f7925ee12183708f33361c55746d1854a01ca200c3ad12010c8e6c38618856b0ddc48042ad932a2a043d541a99566295a095ccbd0c6101f65668a5280af0eb448140558ce6240a002cd0714e9000e02a8b0c800303c40028b15000203ec576800307120e2c5748af506ee376a02acd671611000e00080fb15da001458a812b01e22b7c56b8027004a000c461890b00ae2c7402a8ae9065227fc4c88a4f1bee2bf403e8af50f3211544ac8957038232ba03ec97112da2c443e28b1880ab) (ReplayFast.packedGroup 6 0x1b9c48c8b7f1d8e2dec3418b671cfe3b065bb89711d813b1e48c84f3171e3b1643e89549d8724645004e75814a028c3e48e749a371f243ea87dd171e346c5c94ec192aa3ade4368b929c1b179c6494d97850a0f9a6a4c0a301421154509c39b092d265605280a31d8d262e22f895680af3adc5cd8ec31d822e0c02b86f50d7a028c050806300c23b145cb88df12da25ac5bb8b930da62e1c2ee890f1426365c4ca898b16de115424a8d49071e109a6a4c86d1c9d262e48785dd11be262c6a44d97814a028c55f83a316d63834414886d1161352652f8a9f0d2e232c0ab82ed05ea2dac6cb8b7293170ddc46f80a5014621b4459898b0f923b2c5298b7b132a194c6a4498b86ee237c05280a3116622c43e488291d962dec32988fb0f622abc5b3898b074a2b047068b6a9d971fa43fa8b8f0e8e2e2a509c90f0dea029405180a1092e1264215895312a2113c22a83e911622dcc5b7882905ea24d455f89951426297c54f83c10d2a232c13785530e8a209a762c0571d8a3b2633b89029d8b3adc5cd80570cee3b12763c86d11653b1647f83b116ee25bc4008b929d873b0402b808501021b4c3924ec180ae1c3c5cf8eb71736257c4b08b9717263afe33b8ebd900223fa75dc30107c13ae62248b729d6f1b9c02b4eb5814602847094eb385da0c92758c3e9105224f2757c42b12ad398e2748e629d5b03043b34eab885621744ab4ea9908624f23b3c4b90c4d015e02b870f0ecd3a9e40a83e69d4b029405188b29d3f029405187e711653a763f0888a9d3320a43ba4e8f819a0ca23b3cb9f0e4e1d9c5cb890311fe20041d88e8f1725281e5598a06950b2acc5424e918fde23fa747c96916ed1d9e5cf80570e0a2e1c4898b7f0bae1c9c74786f50d7a236c74c8b6b12ce2ddc7488b6f05da1d9c556899514be2a7c56586951196154c3a28e9d171e3a3c48d8e9f1d4720f4750c96517253a7e40e896510d62e4a74ec7450e8e2e2c48d8843127a2074204885d16e610f44a747678d7a2dfc7478b9f00ae1c145c385d712263a645b586f50e4e259c5bb8e9116de0df4176876716ce264432c8b7b12ca2e4c40180a5014636ae41e88b49323236c05280a3014223ec3e48965172622d449c83af09311d9e46d80a5014619740668e150c261f245238a4f132a264454f89ff11960ca44b28767172636ac5c54e9191b61af405280a301423a4474e8b670cba033470a86130f92291c4ca8acb12ca2e4c45a88b31272217424a842b129d3a76050809f1d3704441cc81529c2b19740668e1511f53a46050809f06ee0e247484e99973e3a3c74c8937123e3a4c05180a101060204693847309293a665cf896712ca2ddc5c984191d2f20f449e4e95814602841bb83811a2a2dda749c96716ed3a465b3811102a5349e05180a11a4d3a3e02b806500c21c143794e8d86ee38ca745cb8b197a2e3a743ca5b14e2282a742ca5515862a82741c0cd1d030e545b54cbd91d2175427984c70c6232f43084e2f8f96332e7358b9286c703345b540579d0a015c5bf8b830baa1bd435e80a50142027c3938363199638bc5cb8b7711be193c7418e81155a2abc4ca898b14a629243188e570c2213a406084b9029a15245b38b7b0f62033427984c716de2dac5c78b8b05fe1d4c46c4e85810a020403280610d421bcc48c87249d03259c4b68b9f1d022e6a741c0a1013e0ddc1c5815316cd3a0646f80a5014623ec3e48971172639d645988b510e621345c787cd171538be5bf8b8319962e5c32783630dea1af405180a100ca018473a8b671d021c2470f86f31d062dac06680bd1cae03ec5278b6f132211544ff849507d2102471783269d07028c050841907461262740c08501022e7c39286d71cf939fe32785d5014602845568aaf132a262c5298a490f62395c5b780cd16d60e3c69e8499173e106473ec95f1735387e05180a106ee0e0c70f4e758142027c1d781529997240c5c18b7f0dea1af466583b516cd39c62ea87f90fc22dec5c7864d09e638760958e5699970eac5b585d50ca2033472b8a47132a294c3d8839f16dd1ec64768e8086c703c45bf8b830baa1bd435e80a50146028404f836316d61ec45cb88df0c9e18cc05e8a53018203344ca8b67148e2ab40aa861106ee12e447d87c90aa22dec3ee87d517262e3c1d788b316ee21cc4b38b9e8f632dfc35e86f506c62dac0788057170617540408b2700ca01846658b67023e046c32880cd0616395c523899514a618cc47288e9173e2e3c38486f3123223fc46c89030f620d944ab4ccb8142027c0308ae3199604241d080ed02a9332e050809f01022c9c09080ad076a05521b1c0a1013e0204593836319962e5c6e6811f075a0552665c0f117061754050809f01022c9c46f864f0c66294c4ca8a470c22332c08f83a902a9332e25c8ccb060a006c1c88e1d16f6131c5c5822106793876052809f010a2c9c2a885490fe2145a665c0a1013e0204593811b02420e4c0aa436381e22e0c0408b27018202b40908dcd172e193c05ec5d511be332a02bcb7f1706175437a86bd014a028404f808501022c9c032806115c61a7437987251ce21c9c05e8e1d06c603c405c81211cf6007c25784a90a922dec3268e7500ae0e4c5cb815511be03046654e758142027c73e839d02a938fe03e8aac86c72dfc050809f06c6193c3288b9716ce)))) (q (q (q (ReplayFast.packedGroup 6 0x264476587a7117e1d343a788311586295431a89611d9a2e7a418c0a30142292456086110c2625bc26180cd1c722ddc5b58831074e12641f489349d9b03ec5b78d4912de2dda765c85d10be2e7c763c92712a926462ea8b8f11d22a0c5438ac3153a292452c86130c6a033407d8b6b13222dba760cb8f11d217542798a7b1716029405187f3107622d253dc0a501461d1c26387cf0c22291c5268acd153a2a0453d87a71d2621745c9880111653ade35288d89d4b015c05280a11d4a2dec34087409d4b35f402b8065124e3b145cf86d717363a94316808300c62c9c04285191d6e21ac4b08b9294972acc5254eb78eb6249c3de850f003a17d42b488270d760a1c1ed88d89d4b019449380570fce2e4c73f8b9b12c23b145cf4e7d860e236253ccab314f135f673e8b9700ae35f2745c923140139f67458b9f1cfe39f2706c6631c1928365158a0c9d4321ac7524e8b80ca248c7458b9300ae280274ac81b07cd02ee05d81789d271d1c4158e269d1739fc4b58b9a9d13131c30c4e7f8dae019273dc6310f4e39ce66b8a589ce3103c2344e599cb2125a032c06500ae39b605280a10e81393611b87be946f2a7451b85269b171d54569c92911b12b2e3f087be942724644aa40bd8bce1902032cb8700ae018403286bd017a2e0c6be86610cd219b45cb8b7f0de62dec5b385d71ae6284c5c5891b159639ac35e866116fe19a45bd866d16ce015c2eb8d7314262e2c48d8acb10862b4a68dc75304421f943c84ad38cd22dec68d866d16ce35cc3308b7f0c9624f41f48ad316d6033470a8613117a293e5278d8b064d2b4e49e8b93083225c45bb4acb8bae2e7c75088db1ae60294051884d116a24f43e48e1516d610647494a138c961f6c263861114922b0c5578d3511f62e3c46d8b9f0967246476240bd8c962e1c02b806100ca1af42ee80bd172e19dc342868116fe1bcc5b38b7b09662e2c2638611148e2b345298a8115962b4c5cf891311ca1be43188cbd09d22e3c509875b1c5f1fbc3de4a138c961ec45b788e50146028442e894f085621ac5c9896914262dda569c91912aa217443e8b8f11d213cc7178cb6926f03ec1bf87b1086a1e0e7438356896702f45cb806500c219dc379868116f61a145b38b7f170e1774325808301021af42598b9f1226239437c8e4d16d634545bb878316de11c407d837f0f6210d452a8a5b158629c45308a0b0d2e0d5c0ab82eb05ea2b4c5b947839a2a2e7c4728b670c5a020c04086bd072a0bfc4808e71018239b419e8937081e1e0c46c846f1cf63322726c8e5019a395c7388a47159a294c3d8863116de13cc7308b8e896702f45cb868516ce019403086770de62dfc32580570d7a24644ac842b096635245b78d1516d60dec7264d15814602841d38d148967019403080bd172e19dc379891900ae2564215868516ce2dfc32586bd16ee12cc5b9845f16de0dfc7268b6b081e3aa2726c0fb11da03341768e5706ae38ce64e8a4689672ddc48c805712b2192c04180810d7a0ee423484b31cae293c53889ff13222dac1c283eb14af0bbc1934991872a24e63fd8900896724640418063010a03040668b6b072a0bfc19d833d120224e410d878309663a2205ecb8700ae018403286bd017a1be45cf8a5713221bca693c7f51169264648c899112a9332e73a87d1172532a61bb8e331d2a2daa4c8cb7f0bba192c4c8868319520ddc7198b6b1d2a2dbc75a8eb699532dec68d88df11f62abc5568ac3159a29245298e570c22030425c84c7171621f465449ad935a01fa654cb7b0142027c5c784f310861d5431a878d0f2603c412e814a93232dfc47785dd0c5a2d9c344899116ee25c466549919ae6246446f864b014a028c04f8e6b1726349c3e487d1171e37c44ac8b6f132203ec5028a0d158628ac5248a5d0c2232a431a4d279ae6237c05180a11c2a23ec5b58aad08322b3424a8a031321295e5c380bd0df22e7c3258057014a028c33a86790dce2dec5b38b9b1d9625ac4b68b9316ee295c1b1c7c906c5295e46f88fb155a2b34501899110da256a4c8c42b08aa113c5b78e4d16e526362798634817b2e1c2ee80bd173e244c73988df0c5a192c0408b270d7a25944b3895f17262ddc5cd86e716fe26443418b67131a1f2447d8e151cfe2dac693811e931b029405180a1116a3a9449c885d092a10ac4a78ad1131a2acc0668a5716d61ec46938b6e93232dfc46f88ef0c5a192c35e8b7b0d1226445578aad15862b345248a530c2218c425c84c709e62e2c5c78753109a1f7c3c64e73817a2e7c32580a50146028435e83771cfa1b9c5bf8d7316ce1a0c5bd896512ce2e4c5bb8499127222d43fb87eb1d1535ce1c5838307122ddc5b78d2716d502f65c385dd014a028c03080651d823b1c3e480bd17361bcc4b5867517262dec1b1c8b30faa35ca05ec7c90c96015c05180a1013e1af437389191a3639d45bf8b7b17261a0c4b887d116ce2ddc5c78df112b22dbc73980fb093202f41d183629d83015c1bb8e3316d63b2c48c8e9516de3ad47604eb796ee25c475b4ecb80c201945cd86f312da19e45bb8e1f16cd3b1e46f8b870bba192c02b806100ca23ec5568acd14a618c47638b9b0de625ac4b686750cf22e4c5bb8b7b16ce13cc3d88b8f16de21cc22a895a9d8f177432588df11f62ab45668a530c6603c431880570d7a) (ReplayFast.packedGroup 6 0x4a43e48d89186a31ec5a18b7f1e9e30e44b2895f139230ca7a7cc7b16862dfc4928e4f110e22247a74f4190e6393a6afcdcb18f730c409487c91e82362461a8c7b1ea230e44af8c37123e10246af4f5196862dfc4928e4f10f621e47a7c9590e2a024a7a0cf41183204a461787cd13f630d27a0c1290faa1f3c61a8c2f1e470ec449c4f1980960552543c21f04d927ee1d88f1883572acc4fd412996fe2bfc0948c35035625944af8c33186e0b9c2048a8709293c2e2ee8c2a950f07845434daf8b9a1cfa57ec87115f92bc649e8af1127d2a7641f884100e52a1e48f8cb294a709f41ef49a9935201fa128c55b103906ae1288bdd025230d447081ab183230e44928de11856194c5438377075e2eac47d8aad159a294c7914a87825230d40d58c19187224946f08c2b0ca609445ee88e116862dfc57f8f4f186e25ac61982e70922125c1f4840303c62f145d5804d06fa23ec07d8daf1e822ad455687eb153a2b346188a8714a63c2a7a7c9250812124424982db03b6024c797c71312b13c8e79185dd185a3cae38489589e471ec437a89589e1713cc7894cf38e26256a57ec86f01252a6e06483ff064d269602f8a6d1349147637c85dd0c610b5646b83e0825306ac1288bdd16862dfc57f83b1025230ac476851d05aa30cc1738491092e0fa42018bc503c62eac02680fb06f636ba540c737116927e6456858711650b5657f8b7f076227e461b8afd025230ac1d881ab183209445ee892512ae24e461782d510da30ca44bc1bb092d0b56492895705aa3c2a28ecaff16fe0ec44fc8c3704a22f740948c2b035630643fd87ef100230bc6188c3315fa0b56279874715fe2dfc4fc8c37105623b4492895712b2217400287a715022a1c5668a9d1536296428e889705aa125c38481e3185a2eac2ee8ef68a3b1bd4279851d14f61c2478b4cc585da23b407d837b06b23a1c31b412987623c8c1d88aff16fe27e461b812915fb258461c49f9923e102449e893f0922124c151858d033a01ca094cb4316fe04a24e4cc37081212542e78a4103b6360c67941ab84a22f7428c89f906ee0ec461a83af17560e8c5e281ab18722dfc57f89c918660b9c401895f186e3cbc2048d4f1407078424a49c984a22f7428c89f906ee0ec461a83af17560e8c5e281ab12ca30e20d5c2ed11c224947a08f2b0cae03ec47d8ab5155a2adc54e8acd14e22a1c5018a5313920d640d5835692f325e400541ab81f62d0c5be8afd16822dfc4ab89590dea1ec431b85df0bc217746168cc5111230c479b84f7001632444ba81ab157604dc4cb80489e83217472749cf85060b4a159c9cf07bd0ac615982b106a93cc61f48f2781820c9a78acd53127d3c46204893c93f327e416d8f19186a2d0c5bf8f11187224944ab89590e2a3cc24fcc25117ba3c9c78a8bab01f623b4248849707d2100c0e58bc505da0dec78c8c350cae23ec5578aad156e2b0c5668a7113f2280c4e4832506b23d04794c2051e513c6640289009e2b3d3416d8f191e293c9643e89569e333cf461a8b4316fe3c647924f4d83c6125a79ec8051e793d2e057819301d93d260fa82249e8f1d543c74daf85da09b41358205044e0c946d783589e8b03ec5d54f43840a089c1324f41808a012c5d580fb070604da79fc04b0aa13cf634389049e770a641ef4f3990fa257279bc8eb04521d3c3d44f358696190c2f9817a9e670a141ef4f318b6a024a793cf27186a3cac7924f2f8b9e22d2796c4fd0c813cae61589251bc13ca611382629e4f3c746154f259e2230e278ac04b03c61a0c0a94f139e261e9a128c3971e2a30d41288f2398663c86400890084a30e5c78a8c3512022dfc5a1839711ee0c1c1b682391e3230e4128849108123c7e4b08c369e3b201433789069e3720144834f15872e0c1c1b6823911ee2d0c5bf8f1518723c66492895712b216d40e280929e2f17746164f15872e3c42789c8c50c693c464b2895f186630dc173840909213c3e26c878c9e1b0f9c1ef8195196911ee428847a9e1721f46184f09924e207a783c74711c6217c3d44f05847a0db2781c2f5087a0f0a780cf0111ce23b46234f0197be23945f64eff91be23845ef4efd98ca239461f4efb84860dd277cc5e90dba24fc6fc846d8d660aa40ca8ce900e511ae236808d08d5394e3af8e529def03ec32a86349deb143c2d285b3115d3bce22e8cee9de31bc437780729aa71bac6a94eef80de01c42114eed867a0ce40cf80e89dd7114c086836e9dd3248c4958c0299f733ec01887909c0b1d1c7024e71883239c2773c2f5085a0d52772c2eb11b13b8e4008d9895432a844654ee1842a1e3a1a4c04106913b564368ed49dbf21ec23089569dbb0b7443d88b29db700b401886269db3119c4ac4ed78bde1ad276ac9191da71c3c4aa4ed185de0bb45eb4ecf8bce19943124ecd88ce1c8c4ac4ecb83861922760c1950d7126a655d89a8800b1e9c00287749d6b00b40cf8d4e9d0b232c7428630849b2c2c1268bca935f00b40188628820301fc08089af152a2702752c2ef064939ee1bb8ca91d6a2dba71cc6111b1e1de2560c45f06e929ee4748e7a9063019436b80650da620c2524c3f3158a24d24c8c2ed199922fe3e5877490632e6c6be8ea5171e23a40328057014a028435e8b7f0baa1d0432586850d022d9c5bd84f314f62e2c7608b930fa6)) (q (ReplayFast.packedGroup 6 0x199c3104fcf909a22aa7e6c11106dd3f2648d88431f923bc449d4fcb8bca178c0af8c8e9f9321643aa891b127a0a9414d8793103e209426a85af1b7d3f1e2798a7a92130ecc4844fc5887a0d5a7e1c5b30a1d3f063a987e10f793efe2f584d5096d3ef6220843f19553eee1d089029f7305846514fb18cfe3ec27dbc57913393ed63f688fe9b83246c7d486f10dde2e1e64d8dc0945f2e1c00b8013002a29ca265c4cb001628ba7d9c2ef14c13ec61d989029f5f25f44e84fad874224027d5c915122e314a7d4c91b127624fc20e8c9a9f4f246c49d4fa58992184251ec55712fa28f27d1c74714c13e8648a891317ed3e7e17a83549f3b09dc4114f9b8e421c8c00b4f998b4e16c42a74f97850a3c327cac0e5082e0cea7c9c0fb0c6d3e460e0817a9f1f11ec03984dd0f253e3616582cf04053e2e12087c69f130a1454e881e9f0f2a7440e4f85812216b47c1c82716360a1a7c0c7e90f793dfe021803f0c893df60e2811e9ef716c428b4f79811e16c408c86449eef10bc21e8bd89eeb07040bc4f73805e00b419e4f498ec60c0c46c4d47922224346014cbd8bd61d8446c4b63838a04825afc75d0f792d6e006800f06212d5e5d780fb17c12d4e31381a10c412d3e18285ed11b12cae02b86db16552d2e08a836e968f243c4888bf696870a5c40f4b3f894e134c5974b3b80de05e259bc02f005a0d02599c04300821f1a597c81d1636216a595c69f0dbe2c6c0394b278bd215a42b0869f09c21882592c569096d2c6e40e829d104d2c1e3268cbc95b724746a3401f9626007a566cb0315992b0e57f8ac2957b2bdc55e4abb95de2aea559cb1b15652aae58b8aaa95532c7c5544aa795f62a9a552caeb15492a8e5738aa295432c3c5504a9f96162a7a54acaf3152929ce5838a7281272b8c0494a7195c629c2536cae114d900f6015803c80672b640194a218042288256bc02f1e910136015804c808f025c0234049812e0122023c035008d012601a804881272b6c0494017802e024a00ac0150125004e0098092803f2d5c00f4acd968e007a561cb43003d2af659d801e95772ccc00f4ab396be007a555cb5b003d2aa65b1801e954f2cfc00f4aa5965e007a551cb2b003d2a865a9801e953f2d3c00f4a95966e007a539cb4b003d29c6593801e94db2c9400f40898112007a043c087003d010e021801e8083010400f403d807a007a019c033003d288656b801e8117022c00f403f807e007a02fca2100bd002e510800a80ff29b403f498394da260a4c3ca95130d25f6555897c93bf2aac4ef49bf955626fa4dccaab1371266e555899a93db2af44f649b7957a26da4f5cabb13d526ee55d89ba93632acc4d84a6195862a8252fcac314c128565618a14934f2b344d344a3959a128a515cacd14bd286e5158a1a939728ac4e54a6594e2299252dca7114b5232e55488ca945b2a9c46549b19546232a4d3ca9f1195268e55288ca8ea329cc3a844a3945a128a03fc9b100fd017e4d3805e9343268402f49879346017a005c9870015260e4c1800a92fb25f40054cf78ec624a467b4f59923e3d62786c9291e193c4e4748f12926f23b449b40058e8e0012702c7cf1c0934ce4748d3299b700dc66d4c9180723242578c0a115e13bd60218ef49d271f4c7494e15871238526dbc0431b6d0ace49482b292eb009c4ba4ef791da3bda126c84d04993cf61da8f3c9e0f1f2c7834ef380863bca77dc3091df53bae1cc8eea9ee324847624ddf8ebe377a67cc04319f1040e01b810299e31d6c67842d781360b5a0e8c09903a1073e04c81ce81a70094069420d804e0832107c027041d041601b8104845b00e411644cb8052132a7b7c91919c132664938c9899eb1d7c67a40478046011a2ddc09d0b750126011804881a300940684ce791a2339a660c92119813d2614c8f489edb0e9c4d94f6b924228024bfc04312fd36b60188dac9cc31fbc7304d9b8062366a05bc03f016d145e02185168a1f010c28745138086144a28ac0430a291446021851089c700c427145d1814a1742073c02d01cd03ae01680ea81d300b407440ed805a03b20f2c0a103c9013601e804c99df010c6774119807e046208dc03f0235047e01f811e823b00fc08e4121807e048226fc03109bd03be01680ee85d3028c17442478082091a653c927194d139601884e489c300c427044e78062139a112c02f04493d2e0168f4a9bfb00c46fe4f698ff624124bac7470e9a1d3c005820f12ea2aec4ee4f678cae1ec27b2c3071e093d8e03884289ec3012c0a94f5f8ace1aca7aec56710493d6e2de85489eb3102457884989eaf14343e34d5f83c61d0a57ec73f0e72078c34441298252113c61c8b4316fe112c22680931abe0b9c7ab83b1186a171c4af8c37107a2d0c5bf8afd11613d5e6af82e70252113c61c8b7f15fe3c847ab8c3512be30dc48f84091a9e24f27abc4071eab078424c4f2187623c827a9c56710393d460ee84989e9f16d42d388b29e8322b42d488b49abf04a42278c3916fe2bfc619896512c230d461b83b1123e10246af8903127e354c39982a30931357e48f8f1098f7012c2a749c98ace16da094c12905ce0b8461989c91abe30d24e4cb7f15fe25944b58c39186e24942048f14825331ec09487c916fe2bfc6c48c35139230643ee8c331e8230e44af8c37123e102457884949393) (ReplayFast.packedGroup 6 0x2bfc0068011001e1b5c53986bd11aa01ac01789030d0a1a043938aa315f644a448088d105d60044007800d098e44b437c8b1f12b2449c88b8af3220e2bdc17f8aa5070a0fac877512d960e44ae3f78b0e86c3192c008800f001a1ec4710863115762c3c27483609fff0044035802f0eca3ffc83151299616210c831436191aa0d8447e87c2a24f23444ac8a1305a2118c892c8830125445e227845516b6444488b512391a244862278958a23f3abc1ab4d8d9b1a184288ec06900ce0c041d68425166d446e26484c1194544664428092a22f0e9c59b511590fe3e0a889c5ad0d714446008800f001a2d6c1978d01220e2a8a887c00f001a10642048310a21b22144ab510b91ae199476d510796b62bcc57782eb0022003c0068b37120610643258af7085a0dfc88386f522121c3c566510995c60044007800d11da03ec1ab8a0b14b61ec47fc85dd15863b04539510795de2d6c59b841915ee0dfc579842d12060bac509866b0cee1a045818aff15f6175447680fb06ae282c52d8ef709e621f4587510583ca1cb40dc89589c4323a4710507f8cc241fa881c847108a01ca739c8e90c6a39cc3d551018ffe154287fc4f509ee323a87ec41f084201ca368c93d12761e3c0d186d0a1f7291c5288c9d13960d5c23b8132a1ef104420990f6a1f3283446550f79de201cc2c5893aa1eb3b0436e893f12761044209858b00e543ce2ea8651019a361c30a50f18baa194483950ef8baa19440668a4f0c2943b62e7854ea1d7129428b50e98b9e1d0a873c6511c5543961ab8cc399862812871c3e105360f9a870c96f182d437e110878ea1bb29e40d590db8eee43664638324a1af249c2f4908f0da6412435a8b270d714256373893b127e0aa484a80730b0e1ce43a1848b21ab06ec0f250958336067c84a4f1191a23c42869c4c70bae43468438774994308246504cad8eb632b2867c74b05e22982866c39506d936de6db8640a1970fcc36090c9864e363430949b3874a26ca863c721110e2572862c1bd02310aee1ab82bb06b1430e2ef84eb0c69430611e839f04d142fe06182f3064d3e0e46888d51f0542f600a8017007d42ee0f18154a17300b4018862a995f171c65750b78c8a16c44bf50b58cbe195462150b38cee350a858c5cd0e8542be2eb8696a15b02b407350ab85ca22c2854c6d7123a250641e8940a14f337419350a58c9e3fe26ffcdff0265428e0f5820ea14304dc4e58a5ca13f249c3175061934a41827efc1e307323f7a84ec6152137367c516509983c61cf284bc3851c154256373862b0e861cf42d3858311fe14f42e850938b461742848cecf0c4e1b94297c52f094a1382847c5e90da618920c4c18903a1423625685ab0a1d422e376893ea00b1a04802507d9f521bb483e50898e221c347f85087999e268a6e9c6610bce374c8408643022a039a6bec0a1014a35f439f4d2590ae3492842c1e30732124a83bc4c30a413f9683b8e6d8eaa3f9202bc0571cd9420e016803115fe1b9c31540578142029402b8742a1031b9c83fc5e70c493a6e0f1866d1d3541f67d48cb30836354a7f2c02f00623f92659c91b196541ee01d80370c69351648e8d44a0f31b5c382873ca05b0bbc1f8902ca0ef246c68e841d1bad41d635f8610a0e7033430a4c938cd2324a838c7a7118a18c2825c309209541be253906d8afa1382835c99b1341417e82f8520a0d3175c3085067923624fa832c57d0d71418e3c787930ff2137a830ca91106d417e03e8a32a0bb1754318505b9eea1ae282cc67b2061414e82986b2a0af20ec3c650558bee0c2c46c505383821ae2828c309209f1d8c46c504d848a1f1a825c23f06d941260c980af01cd411e0c9862893cb04444f28fd49c630bbc1f88e30887f110421f8c8a9f8b0bd47e25045898614aa821cb6b0026005c00a8aa484e70adc139504187860c9c534c1ab142d1b36366898714d140fe00a8aaaa07b07a41468272a0771fcc6ac5039804a008c0008134a06f136c3ca503582220542819c9271bf140c626d8620a05f1354310502d819e0caa815c5db018e184a814ccd71345409e4198ca2a04b2f3c42f8bcca0471af4810c3e9127d216648e893f127a216465d501f898e149a80ec7e90689406e3a5874912f104160548104a03307ec14346878d0e401280bc5d5188d405660b842d17d9404e5278e56a0230c241858aa8a01f044433885050c894036121850d1fe1402e48e89410d6a0fa40ab83c29a47247469150098cde3ed2803c423127d40163fc88fea00719cc5734d39923a1b8c69c5001876601527ffc84316153ff6421893a9ff71d8c13d8f08970f24745c34ff98baa18ca7fbc5d513613fd617783f11fe7033c1934ff1802e004c0204feb8ea620ec7f54fef8eaa211c3c94fed8ea63fae3ef878e9fd3210c62e4ef990862e2a236c91d127e24ec23686b4970f3ea437086e3170d3b0648e86dd1276210c48e86dd127e24ec15485e9135e3be4760819f00e633a435c80af1ee93b0615485e90dba26bc48e86250c5219ec2c584e100e6129c7604fe78e9e323a7f2c8430f25181e19488c50c0e1de24e3c9e3138d3f8e6c083289fc317642ed89769fbf04440a74fdd8bca25f2378c6f119353f6e41c805f15253f665c68b5119553ab653b8d3f0ef23ab41944fd78bce199c7eac1110c853f4e2f18a609fa3))) (q (q (ReplayFast.packedGroup 6 0xac01782e722aa200c3f582630fee2bec550822716161964263874722ae23ec5578ab514ee335c3ba87a91052217440f8f11058e0a1a8abc011001e00340358aab06fa0e2455d8ae706ce3d328aac02b005e44f28a9c02b005e1f2489e51518b9e154289dc011001e00341888aa511a22bdc89d83e907f63a5c5595141838e07041f1513b8022003c006806b15560c445528af7070e234489d8b1f12da2acc8a4914115ce45347b7914f81263b7c2328b5a9edf1c4c7b7514d805a00ac0ec914b8386052a8a4c8d112ae25648a3c87b10f2451638a8092a283003c0068011154a2344175914112aa3dbc43d80932287118c2338b5aa2830044007800d0dea1c3c38987151606024c72f8465157544fe008800f001a01ac55588d115c600c4016802b0c96196432e864f154e2b9c56685cf02aa3784387854903b233bc4aa513b8022003c006806b12ce2aaa188c311163e44c41888b1f0022003c006806b155644ec59b513d85ce09b289dc4192273257c55951318022003c006806b155644a64b38af686230c4438788d114010c464688a0116060c4417f8aef005a00ac00686f516c6408c5738151224f1cb40a5511190f621e404950238022003c006806b1556238417588d7006200b407d838306ae282c52d8f67214a17745618a730da618a2188c2ff15de0c0457988d1085610f465f8b1e80d70c440358ee315d50c460358aeb06220044007800d20462af4885c66b1aa9408e0358aeb05fe408c59b830100ce01a423a842522222c7c008800f001a44b2811c06b07562baa801c7490e9625da1b0c26904da0b04174406b862234bc006800f00220d84559831122162354035802f22520c446d88af72006408a88ec8011625400e1888377070a400c4815023900a2bec188910b15fe131c3e4800d001e00441b08ab311a20bac3f78aa10e8e447455180cd0cb6408c3ba8829127624f435e83e92247293c30c502391a20bac53e8a7f1b3e260419390230c3144763398f79876a240a1b0c011001e00341b09131224e240c1b088010fde0044007800d003e0c448858aff1ef22c2c2638aa11d260ed453e8aa31b3e03348914f798a32449c1b08011001e00343f087f3003e447418888d70022350c8008f790c86190405b808f0a213de646b8011001a3de43888511016e19126dbc8d111ae1c3c6db51359d262a8281ac02d005640d2895c961003d449e3358310a2470c448858aff11a2235c008800f001a0ed41cf8aa30cb6186435e86c114e61c1435a866b218a190a88bc7490e96328a1b0cd2f06230bac008800f001a2c0c1888ab306c2449c57f9117154a44ac55191351616448c589880111fe24043408afb098e43bc1fd83b1157944d646a8031005e1fec3c85123801e00340089117154a449c57f912b15460d8458182eb226a448c87784c7154e44de34088fea26b00340078011222e2a948938aff22562a8c581836105d644d4891c00d0022003c1888ab3222e2a941f98a9507f62af41f48961163e448c22783b10e2a1c4c24882db012544d6008800f001a43bc2639131900a2a9a895c00f001a004434288ff1002007c680800f001a00441888ab3076644764b78af6a22f0c44016802b222e2b9c342911d075a42ea893c8d70cee3b6a88bc3ab001a003c008831115660c04579891105fe2bbc58182eb1202240c33b868115fe2bec88b87fb1615445e2ea912b11da1d1c2799107945a421e52d8ef686c30034007801106222acc58182eb00d2019c1bb908715d60c0417f8b3715e62bbc212891111da355433b868115fe2bec2ea89391b963b8c5858aa106c2007a843c377210e34045735087801a003c008831115660ddc58182eb06f60e1455d8abd060e42cc6ac89391b9620144008af315fe2c2c5508afb003e24442ea88e906c31d1c8438e9286232c0c46888d700d2019c008800f001a0d844d7893b127e2bfc41485d5222e240448187c90c961a143408aa315f60c4455d82ff060e2a9421180cd1272372c5858aa1098e1d1c71243119206192c468893f07d20bac46b8011001e00341a188ed01f6443c57b837f06222bac1808af3220e10b458f910906ae1be448a86f5140a29cc50a86b502ae3c0a188c343221e2bdc1bf83e911ae26bc57f82eb0022003c00683131cbe0c4437a8ce7224e29cc37c8b1ea22f23441b0893f07d2235c4d78aff16060bac008800f001a0ddc1978aa522622bbc88b86f51cbe0ed45734e5f8baa19440668e5f0f6144ce3288936a22f003400788d106c224fc19791310622004488b8ce714e544c6197806900ce0c1c1cd8422a22f23441b0893f065e235c4d78aff222e2c0a896c969003d445e2ea82eb0022003c006839f076a0ec4577831115462bdc8938651163e1be449b43618022003c0068361154e3ffe3408d4c86c31b9c57f8b03001a004400786d714e6445c7ff8b0b06ee175435e88d105d619342638611148e327403e912d11fe1a143938aa306c21be458f895908560d7c577912f91da33321b0c8d10022003c00683610f62239455d8b1f06be2562896cb030dce2bfc7ff8b0b0d7a44bc37a912ca25f1f2435e8b030dce2bfc0068011001e1b5c5398fff161644bc5878f71163e1be4896512f8baa19342638611148e341c474874709e62c1c3d386f910ba284c58f4fff91aa3ffa88bcb030dce) (ReplayFast.packedGroup 6 0x196c7444e978022003c00688ff10021fec40287ef003e2c2c89a8afa9b6319ac57782ed06be2bdc1bc8011001e00348b588ff019a1f243fd88050fde2c2c57d8aa1098e196c3a38619149a294466789810eea0c9c41483e907d624f448f8a9486bf2bbc008800f001a00bc8928b1f06be3a5c58b8f6d154a4604559891f081224fc35e916b1ca245c45398aa31cf236c45664e798bae194471586f91cf1462633b8e02a30f1ffc8954e3b826a38ec1ac5185a2fe44aa8b8c68522e1460e3ff8906a3033a5c58b9125163e258458983b122ff20048aa4e97a24a2c7c4af8e96a2fb239c22280f706ad45ee018802b0b9e19a42a85179907600c401791769d2f0d7c8928b1f0022003c0068ab3123e10244b28e97162545d651688cb14c2367c4c08aaf0c2a0ca43b888faa21300c401686dd1f6f17a4314435f95de4494579835f22123edc5738b1f0022003c0068aab15662d6c552837d22ba078c473802d005645d45068ab922f22b3433683af02a945e632788fb12ca1f2458983af22a945d60f1800f001a00445ad8aa506fa10f417a88e7005a00ac1ab80f1075e052a8aec00d0022003c561867921053ede008800f001a2aac5598b1f087a0bd447383831f6e2b0c84186e70cc226bc58185d30bd203ec53983570df2282c52d8f669f6f2c7c006800f00222acc555838316b62a9421e82f511ce00c4017865d019a45741aa91751f6e2c2c42691778fee1e528bac011001e00345558b1f12ca007a8aeca051b0e34fc19383e9227e419a7dbc02b005e089c7db83291a7e2abc47d87c922b93ede1138ae115b200ac008800f0042003401781e704160b9c13387c910061fac47d8afb15422abc263874714ee361c69f86150c321dd47fa8fe11f6d4426006800f00220d7c5599125163e442457751738cca3b6e2f38edaa2cf1d1c7425109801e00340088b5b154a2bcc21e82f511ce459c8b58e030cd61a148848b03154629cc07d80cd1ca20d5c1f48cc2a2132bcc21e82f50022003c006864b0cd61a145818aa30df244228b8c3b3217545be008800f001a19ac342868116062a8c57d84c721dd45ae008800f001a2b0c33b908286bf2bcc8928aef22d62bac8b7835f162d45be892895f163d45ae58f8011001e00348b5916d92be2aaa8b5d16707e62c7c21e82f511ce0044007800d1c0619ac33b868516062bfc55180fb019a439285dc02d005642ea8b3c02d00560ddc1bd837d15ce2c5c34290baa24b459c8b591251242255a3c1c7830f6145ae22b845922d31c4c0495167a24a457a843d0871415450e2eb9142a2cb121c39e5163876634028b0c8cf12a9457e4908954a2bb0b9c133515b8f9200c401787d70fa235c28acc74511b1455e3d387ad0e9a336a892d1251242453a8a9c4f31ded453e22c91498e2a25628a1c0cd21950d7e035802d005e0d7a887c8cf221d44e622c8958a24b221489251318022003c00685d70baa44e2887c6611db52d6e035802d005e106419f435f874e0cf2188c40307bd01ae008800f001a01ac5558311003e25c44b28abd163e2d6c1af910f08ae11648924b5b8022003c006806b15560c4400f8965163e25c455e913105fe347c5ad91198e261c5488c510f86be2344898800f002200340358aab0622007c4b88abd221e24fc4b28b1f12b21c4c38a872901260b1424a435f8022003c006806b15560c4400f8965163e25c455e88d106be255a5adc8d116b6255a89fc011001e003435e86d714e6175c309513b8c9e395a59bc5710ae639921afd13116b6443c1af8b36a2732b3438c8a72a2630044007800d0622007c0358aab12d62aca849c1e30e7a1cfc3419092a04f23442278f2aa04708e422883729e23082c1fb8324878f0a0c40f4311878e2c7c7888af70022003c006806b155625b4188883d156540764b68ab2878f3c44898432f92ce2c7a188cf1115ee0c44008800f001a01ac555806900ce25b45598d7f22920cbc1e3842286bf2344008800f001a25544ab86f5038e10ac1af8b5b08ae2bbc1d2809315461c848118b029e230044007800d1e222c7c18888d1203a0bfc1d28aef154621b44aa89570dea071c21584572046024c3908acca03b3c4458f88d116b632fa788c011001e00340358aab12be2acc18888d1107a24f41cb910e912f21ac80e47699b0e29843b4861086230044007800d00d62aac1888b1f2272003c008800d112e2b0c018802d11ae1b9c3144311862223447889143229e00c401688d7001a00440078897158618a476d88d110f21c9c4aa4f1191a232fa44bc31111a244ec7888b1f204e2d6c4ab895910f621e444e889701252d6e227845516b5409e89d8f11163e454c89f9026a2a70044007800d00d62aac46888e111ba2aec58784551bb144fe6bf910f08aa4522813d15711aa00c4017879316163c4458f913f2276003c006801106222a940358aab00d2019c559902706fa2aec173830708aa109c2485027a2a60044007800d00d62aac1758ae115b200ac010802f11f62abc55a8a771a7e335c19283270412082c06380cf05ce455440187eb04c62bec5508227098e1d1c3d5877509da409a8abcf11163e44ec007800d00220c4455288d107d224f455983f3152a113c76f895712b2124c43c81bb01253c46008800f001a01ac555895f1566236c89d915306222a9446888d500d2)) (q (ReplayFast.packedGroup 6 0x25542319168849b0044007800d09d6093274bc00d0022003c275caef06be2bdc2168a95086a2c7c49284ea849b0084575806b005a00bc19e824d07562c5a571c713228911e632887b0849b0084575806b005a00bc6d8833f06be2bdc57180310022003c006896712da25c458f8ab31626420c5b1847911f61f248828b0b049a1e5223ccdb106be2bdc006800f002225b4559908312e22c4c4b38b1f00d600b4017802115d60cf45778aaf155a32741ab80f108f20ea480e8aa301f62b343878f6f0a22191a23cc5fb123201ac008800d0f361c3c384913108f217e48ac8a6096c70044007800d0cba193c5738acd16c61c3c8888a129b630084575806b06ee3dca6b8c7f311fd2b862eb86c10c250cbe3ad87c0827f1fac3df4021865e2b9c1af8af70022003c0068021159a19b409f8ab312da25bc5704b638cda00b401581d9021e053209fc13f163e0cbc573800d0022003c0108acd0cda0d7c57b896712d22b8676d8b1695b32594555499b85a211c209fc32f15ce0034008800f00422b34336870f1232284c4ac82d109de2aac4cd8ad9027e043c87d874095b319b4571802d0056053432381d919dd266e1978ae7001a0044007835f15ee4534888894192e2007a277c3b51a0100861978ae70c5a008434283b5128113ae1af8af715de01ac0338011001e0034215842d12b2255c54a87130e2a1c2474b447980d6019c008800f001a1c4c38a87091f22024c5398917152a0ac6141846107cd081e35e873c804336c457f8aef11da0cbc57382ed06be2bdc1bc8011001e0034555864f16c61a0c57d9045163e35c447d8aaf155a2ae469f8c9d13263344103802108620ac423c81cf13ae27644cd84ea88f30044007800d08fe25c44b683eb16262acc23c8a94840f23b41768379086603fc1ab402186be2bdc57783791b622bfc4768011001e0034555864f065e2b9c5b186831ae223ec556807d156a278c57d85d515c22b640108999191613bc3188595008e14a2010c35f15ee2bbc1bc82ed1b622bfc4768011001e0034555864f065e2b9c5b18683208a2c7c6b888fb155e34fc6688aad00fa2ad44f18afb0baa2b8456c802109d6265c4cd89a909de18c431a859501fa148426184bb134225e41fb8207064933461fc8ff289d7193c47d8aaf1b0e2b84008800f0042003427583e907f60fdc559899f1232130c6688e649ae32bec018802f0f921f6c3ea8d70a00f1c4c4aa44eb8c9e23ec5578ab51a7e278c1938325018e2b8456c802109d625e41038047200d13ae25d84eb008e149a822c011001e003489446ff8dfe13bc3185007933e2cdc8224b6386260d7c1978ae70c5a0044007800d15562bdc4b8896712da2c4c58f8ab316c607648888a13123201a4033872908f2401a5b1c02d0056003c006802f029a04845b1808d03861e6c3a0895b048e227c4518266a20b0044007800d22b61f6c589901d154d42a6556807d156a278c2798e210a421bd42dc8738a03b00c4015880322a136c61978ae70022003c00685fb0cf24574559832f15ce18b44a0835f15ee25b41da8b169af725bc00f4941805a00ac006815102aa06dc09043b78fde2412197c35f0022003c0068db115560cbc35e831315ee01a40338011001e00344b8896712da2c4c58f8ab3076e108c23cc9191ede3b7c049846322910ede48c8940865f0044007800d1b622aac57788e106260d7c09183b705da2bdc1bc802b005e0cbc57f80cd0cba35ec53985d71c2a184c3e48a4714a232744c0832708f20d5411382689af70034007801106be2bdc577837905da36c4555832f15fe25b4559831300d2019c48e86d712e2259c5898b1f0e1242a41f48423149e2b342f78de1079635ea197c011001e00346d88aab06be2bdc1978a7322124072197c35f15ee2bbc1978435163e0034008800f085a2a542158db11556048c1899105124a1a2c006806b00ce1c4c38a8f9101261e0e14183e6865f2bbc008800f001a36c455588e105da0d7c57b8379065e44d458f911d0e1e2c0c32b80fb0bba1e0a89ac011001e00346d8912995560d7c894432f8022003c0068db115560d7c57b86f5065e4476008800f001a36c4555812306260d7c57b9105a03a17ec03480670dce420c48c89af127e4584211910512b21cfc230846321f716a40494e979f22024c16583e69b632bbc176835f15ee0de4008800f001a36c458188ed01f644748b580cd0ca243ec72f8a4f064e146c37a86bd13fe2a9c50f86811d2d43ee6d88b03223a45ac32880cd15de03ec47682ed06be2bdc1bc913521f644fa28dc5d50ca2033428d511d95de36c458180fb11da0bb41af8af706f20044007800d15660fec88e864b0cee1a0457f8afb019a175428dd0ef064e27dc4ff807d143e146a88ec00d001e0044559835f15ee25bc76dd11d11fd293e0668651149e38aa74bc13303961cf26d8c66b1db62bfc6d886bd019a2bbc176835f15ee0de489a83271d2e2c2c8b8c7fb11fd44d6008800f001a0fa41fd83eb15662a54892c91f127d3a5e3358edb15fe36c435e80cd0022003c00689fd199e449474b8ab2a24b27fc6cf89fd199e0044007800d11fe1f243f7880515422bec3a3865b098e18543ba85d7105238dc5394db186be2bdc006800f002236c455983fb0cd62bbc1768379019a0c9c4fe8ccf1d2d3db63ff917a9d13) (ReplayFast.packedGroup 6 0xe5c1b9400f81f604ca006c00d001e00440108067005600bc58f824d155641144b38b13157a0e5c8ad424d80560084008800f001a093455e835f8d02350a126c02f163e00ac4b48b1301271ffc89b4031907a22aa017c031005600bc58b806b8d023ed2018c0671232008401580930c5a00bc58b86811f76350c01885c321f6255c88c8958805f019c48c80210022003c006904515c62c4c55e8d1f08aa00ba015c067005601ac57b8ae322d62c5a035c00f001a00440158ac3049a01ac555424da1660082035c011001a003c033802b15864114589806b119e1f12035c067001a0044007802b15861b9c4d7402b95f60d7c5858011001e00340358aab0fb6024c46f84c70baa019c581802100560ddc47d8aaf1b0e18545718abd16b60e641268aa495c7019c8228ae3162500ae0338011001e00340358aab208a2c4c0158af715c7259c58f89191ede43ec68c802fa28e255a015c011001e00340358aab06be2c2c3ed809311be131c2ea806716062d6c552802b15460e2406688fb005b1e6430a402b801e0034008806700d62aac8228b13005a00ac0f1814b004200ac01782e704c60dac24b406b804201ac5738a738d0a3eea035c00f001a004480e8aa506be2c2c26380930baa2c0c0668615149a333c5238d0700420d7c58584c701260044007800d226a0e7c55089010e8e13cc47487cf10021dd43d3888f003d019e008800f001a0084559806715ee25b458b839f001a003c0088ab300ce2bdc4b68b1712de2c4c7b98aa500d60e145738685206901ae007800d00222acc0338af712da2c5c7b98aa512c62c7c5718af305de0fec7648aff12de2c4c1af8b0b100245bc4834067801a003c0088ab30042019c58f895f162e0e6c8ac40698d02460a033c0211d2e0e5c0108455012618b4035806900ce00341b78ae3084e124c84281b70235024e008800f001a2b34007800d00220084049801f14e62c5c3358d4321722bda539c011001e00344b590451565024e581835f161600840158011001e00340178b63157a3a6c551839705ce45fc8aa915b04c62aac3e487eb15f608e45878aa10e8e42ec049870d1bfe10ac224845515e62c7c48a895f15662d6c6e98aa515fe0e2447d82ef019a2abc5308a771b0e28542e985d71c5244fc5398829201537fe0078011001a2d8c55e8021072e42ec015802f05ce098c11c917f155637fc559895f163e44448414dff801e00440068b63157a00841cb82e7092e072c035836f01e200ac0178263047242ec049870d22fe2aac58791550f923a6c5518b0316b6374c5528aff071223ec0668dfea17700840358453022e0dba5b1c011001e00345b18ab312c62c7c3878f6aa06b00841cf8f6d9002241a5b1c02116c62c7c4b38dc9162d2d8e48c8de11ede43ea581c0210022003c006864b16062b9c7b68aab21762b3481a839915ee25b44b8896715662c4c58f8b6322b942ee008800f001a3db45558b0315ce193c561915d156625b485d8abc9edb2c0c573864b1f760082581c64b00420044007800d16062bfc328865b0cba2b345538b171eda42e46a18abca1730044007800d003e25bc4b48ab3163e24643878de11426220c87d4b038c960084008800f001a42e4559910f162e45cc8598b0311fe2bdc32a896f154e1ffc589510f801a003c00890b91566008432b896d12be2b3455e8b1f221e39b285dc0210022003c00690b31556195c5738399217542e632586e721710f1e494875b11020f1a8c2c1bd0235460644d873ea2f71fac22143f787ee45e6105832c9ef71444324403180ce00c401580110a92145c7bd808f1db545a608b837481930ffc064832ca2b7200c8aa51598022003c0069184a2a30b0424b50bb8cf242ea8a4c5dd2291453625e87490ef143ee87d8020a2931be43195145932e011a571c02100d6117c4928e4f06da25641678ae29ee701ac7b95135804200ac01790c18fde4302587c02100d6237446d8b0f163e115478251318baa18d2894c96b003d447635985b5103939b622a8de091ef0e6408888f695df0444336834a86bf0044007800d06be2aac7368ab312d62c4c4b68aef157943ee232846701254116010806b0022003c006897112ca2af458f89191a3e115457187150e1e255c167836d06ea0e6408d4edb83ca1d021afc7fb06bd3a5e010806b005a00bc1c7833c9b63076c39d4aef80420e5c3fb915495d711544ab435f806200bc3aa8790849b03345514021a1f62c4c0109179161500860108aeb00d600b4017833d049a0ea4573424d95de0084575800d001e00448228aab06be2bdc4b68ab31db62bcc17a8967163e246487d8b131d2e2384126864b1b62447457d87db11f62ab464e835701f62b343878a00a23b41140108aeb06be2bbc006800f00222aac57b896d15663b6c57982f521f62c4c74b88e1049a192c6d88031005619a42e7867510062c0c2a58aff01f613a42ea835722133a1c31a510585f2176c53050fb8022003c006904515560d7c4b88af6a1072b8c4ad504580422bac80ec06b005a00bc1d5833c9fe71b5c7c8c91d0d2538b60e58e2c849b0934577800d0022003c4768acd11d62c3c4738b1f09d71c3c7b8424d80422bac1af8af715de0044007800d049a0bd454a8edb156625bc4b18b13163e24942754edb80d600b4017840f067d13ae76f886d12ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c5c787cb101220a43a28eb912aa1bd474fc64b0cee1a046be8b7f16f623a42ea84f31d3d3ae65c98831014a02845cf885f0cee19ac34086850e7e2dfc5c18b7b16ce1bd42ea8fc69d3f131c31887751cf729dc52a4e5989562c7a5b9c8731d3d2c4e335805694e329c45cf896517261dfc5cd88cd1cfe1a4a538c77f173623343a28083010202145388b9312e22ddc73d80571afa192c46f8755171639fc70d893f12760d3c24e88fb081220248218a2f155a2dcc4ab8eb90bba245c4d34a718efe39ac5cd477f8eb639645cf80a50142020c0408085171e1dfc5c9896f12d62ddc5cb883100ae19dc3408d7d093a1cfc5bf8b7b145e1bd43608b071e462e2a3bfcb8f1cb22e7c4668a71172e25b45bb80571afa2c4c5b386790d062dfc5bd87d5140235f427985d500ae192c3a280a50146020c04080850dea1c2453d8a2f10ba1b0445988b1160e1dfc5c54d7d97061c3c6be4b1380ae192c46e80a301423df45bd8b1316de11541cb84969627015c4668b13140145ce17a8d9594c228146664b138cea2dfc2ea864b119a1d140418081010a1bd438487b1145e295448786c11b0e297c5308b13215e0bd45b581571b2a2dca7bece1f11ba23343a287d509e623ec55a8aad19ae01f43d3885d12aa255c37a84551f262dba538cb8f1cb22e7c46a88d3014a02840418081010a20c402b849d0e7e19dc33586810d0a192c51786f516fe2e0c5bd8b67121e1b042ee8e21160e29545c58d8714be1d5c3ac87f31c56395c8578a7112022dac0608157072a3df405f4e598e8a029405180a101060204042890d12be25844b18b9717262ddc41880570e7e19dc325866b0d021bd45bf8b8316f617544728ee320861d6c5c784f31d0a0bb472c8eb985da0bbc75c8b6ea2df05540a980ad024145ae0718624a2cf153c8758550a2bb0e3c19d515b85ce22b27f8c7e51fe1456620e8adea2ab20041184f2592423c92836cc8720d9451e0d08dad003603a289fc929050a2092887c33d0672067c887513586020ce488cc40b081a01ca889c3030eb2444619e83390f1e1e440cf858b221f0aa40394cb18ec620341538cb11a89440e186830f157543f63f78d84a0e3341c03e90709f8f19547e350fb8bce199431050f78bee17d455d50f58b1a068c0394fdd8bc63f7285ed0bb123e1bb46a78cb5082224f285dc91f127e24ec2098cb4a173175c32c8afea12b246c56f8421127d422653c81ab21b21de2842c5cf0cea1ce2841c7eb20fb08ec3df4e45906639121ddc919077641f481a8723227141f648c90459112115c4ab503596de005400980171575408617388b4a03b403460a896718e140364af896d182d402e182875b06062ccc1808f830b02129c25687bd1a363fc63f5885a9f93038c19d4fbb95ca2d944d24fa98ed643627cbc5e9222637e2551cb67002a005c0098aa29f1f0bb447691669f13235c1b683710386046a7c3c5411b593dfe2638e249ee70cf40598cba9ceb028c04f826711fa098a70dce751c35003600690f49eb3003487b4f15801a43f2786c00d21113bc600690bc9a4b00346924eed801a440a659c00d196537060068dc08da300343684e97801a4252236c00d08d921660068858970f00345c34d23801a348a733c00d201939760068ff09c5b00347c74dff801a3ea26fac00d1f91375e0068f889bab00347cb4089801a02226e9c00d1f0d2cae0068b2a810f0034043403f801a00fa045c00d0115010600680409b4700347bf4043801a010a599c00d1665354e0068ef088f7003423d4d4f801a354a6a2c00d1e1933f60068d44953b003454e4cbb801a3bb265cc00d1be932d60068d4e994300346ea4c9b801a375a5b1c00d1b452b6e0068ada96b7003465d4b23801a33f2039c00d00e52c5e0068cb495bf003464d44cb801a32e204ac057156e287c556807d155e361c2ea864f1d1a237c05280a1013e020c04080850d062d9c0668e2b0c2a1af425c849d0e7e019c51786f501ea18c404a8e5c893b02940508e66812b033428c85dd1d1a246446f87c911f6385455786bf0d86361c69f8615093a4084591809515be0c9c19682f1135e132a589c64b0cea1a0c5bf8b670d8238aa587c1a3032e0f8a378cb170cea1bc4468893f001a235c3788b0f16262c7c3148a71033e326a58fc58b09c12c5e0068b0f14e2326c46b86f10c4a23440cf893e9627210c58746f1801a2c3c53886f0961f1b9c468893a961715f42b5429985320a1a3e2c3a30f8a10645858b1311a22c3a589c00d14e20ce414f8d52961700345388fa88f8b003420c8a710f8a32ca57fca61155e23ea3e2c00d0f8a10640438089161612641c78afe961f2bdc49e4afb92322bea585c419090e06740cc893f15e3234419d47c595e2007c20c8491092a0e9c5558b0b033a1f12585c00d083229c46594af187462bc2581c19909292bfe57b8d7f127a2bee48f847295e300345388087008200fc04482e7001a10647ac849109322bec5788d4f11a2066419d4afb9afe24f4468837108e52bde0068a7119361084425891b1e292bce1d5833a95cf1d6c3e34ae3801a41f24d7c4c9098232823e0c75b10d61f023e2c96512d625c45548ab3157a167648c834e849b18d42ce863280cf18cc7168132805f0034020803f05d60bb41778abb15822a52015c20905e20ca2010c4550023) (ReplayFast.packedGroup 6 0x432e08b86429cbb015c72e50838bae420a257c37f095d397e1768e5e93230dec4c84b4b86162d2a862c057032601ca4d7c027135d429601d90fea1070bbc865507191d241c2257c8e5095d420617791429cbf0dec72f4065895601927eccb0d1fb1332e4728cca932323b44c846ff91ca1bfa7c2c5b51f093e4e4768f9296571a84595502390ee420a158c9290561406647291489f7f237c8524f8b8ebe3e2a781c9151e053b7e4928ede9f4f1d8c89f4f7d90fa2b9a789c39720453be63309080820b06bc0824e598eae3efa3c2c2c7203102562d5809485331e1472c41f583ea0a62772c0b521893ace4b78c0e9d4715342d285509d43220c74fc057002a004c00b8aa09d1b015c00a8013002e2af2675cceb1d013a0e05a91849d03015c0098017002a2cca73fc23d18c10d2602b83489cbb005472e4e779396294273ac409224939c63fc89009cd7081425c87949cc30bd41ac4e4b887a3e7a715c019043632ea713c3791d65387e18688d88187030c1944e1b8c7623fa6bec30708be0db26b9c2ff02220e4c1b84d49819a0dec1934b9f81c62e6e1d4833c972f07f41234b93881e250a5c7c67d0c492e2e142881e970708d41b64b7f803203b25bdc42d1c952dde1d4867d01c63c625b9ca771a7e436a5b7c86d1242113c4ab4b67872a240259fc2ed06b12b4e48c893e932b11546ed477f8036039a24ed10121d6153a1b1c7470f51029617f90cc814720bc4ce40a184da09ac0f98224812b12b4288408586022b4a041c2bd191502062ee86f91c41019626a8b3e80c713cc789406191163c2202bc0630efe2dfc04a8b9b014a02840418081010a015c32586770cf2198433a8b9716ce2e0c5bd895f12da237c4b58b9f16ee2e4c70f836311f62ab403e849d0e7e28bc37a85dd00c1018e3bf8b7f0da60192030c0a30142018c03087b10c6638845b780f1171e115469e88731c9e109c24a4363814a028c1b1477f812a2e6c3bf8995173e257c02b8685172d2c4e36484c30c2126563bf80951736015c3428b97132a25ac5c94995932a2c4c3f58b8e96272dcc3bf80570d062dec6be864b10da2c4a5b9c0951736029405086bd1efa1cfa589c0a3014a22c441485d51c0a20ec5c5477f812a2e6c3bf8b9712d62e4c58985fb00ae18b43448803012a2e6c3bf8b9712be2e7c4b58b930bf6015c589862d0d12028c4368a40906311544ac477f80ae2c4c2ea8b670ca202545cd80a50146028441886810e7e2dec37a877f173e25845c98801116a20a47508b8f1c4220ec52a8b8b14ee1d1c3e78e2696d721ac459477f8dea17543288f7d16e62dbc3d88a551b0e184471584b9098e2dac5c587fb0efe08843c84b738baa19446a48b7712de2e4c5b98b8f160e38845c58a550fe6361c4808e2b1d0134563f08900999b17d446c4a6f86fe03341fd82ed198612ba381c3bd14de1c0a665c0f90e0218ca654c3971e0931fe2fb817712561ad2589cb8318fe2c4c5cb4c7f812a2e6c6be895f173d17e6074833e895f10d4666409f8ad21aca04ac095173e027c5cb8ea31f4d025673f8919127e35f40408083010a39fc24e8a2f0bba246405280a10e7e1c3c04f8b9700ae1dfc04a8c7f19960ddc6548d731d1a2dbc5b38b6b0cf20bfc46c823d1e0a164c4a981090f8e12bc2fc4ccb9716386c46f86f50c9623ec5568c9d00fa18c42748f2510fa2b9c113823d0856020c040808516de39c41aa82ed208531fe4218fa68e4b1f9463f40959f4e3be404f8b97171e332c6be80810106021473f849d145e177405280a10e7e1bd402b864b012a19e433a8b6716f635cc7108e3f1a6902565c787471afa020404180851cfe127451785dd013e2e5c7d38829014a028439f86f500ae192c5bf80950d062dec7108e7b1c5102565bf8b8f013e2e5c6658d7d0102020c0428e7f093a28bc2ee8919014a028439f870f1f4e20a437a80570c961dfc5b386891ae634d45578aad012a29dc03e8b6b1a061ec41028b6f05fe23641c88f72813f3e9c41480a5014239fc39f86f500ae192c33586770d021a145bd8b67013e246449f87251a2a2e3c4218b8b0f9e3a7a68ac3e912322dcc5c98d15010602047928e611ce134565bf8b830baa2dec41480830102021482180cd1a2a2e2c26387d91c4934565bf8085010602048218b830efe1f8448083771a2a1e4467d84b909523b948774d1596fe02140418081208603345c185d5040a0cb473089f71cee2dba392cb7b170620a477c8b7f16ce192c2638747171e39ac792887d17261f643928e83126f1fbc480472596ce1df4102864b0efe020c04080850fde398473a87bd16de39c411384e9198a410a04fc0570cee2dfc3358b830d0a2d9c3408b7b1f4e20a405280a11cfe1cfc37a864b0146027c0408085173e1c9472883e910862e2c263883d17261f6449b8d150eea1df43a38205171e1fbc1364d15973e23942ea8083010229d453e807d1b3e18cc3d8861501e22dbc0668b6b1a2a103c2378cc8926f17541bb8e830eea231c8778b6b1a2a0e545bb893716dd3a0e2ea8a7514fa01f46cf87b10c2a3a0c5b74fa79cfe3e9a8c7c33d015a32ea8c6c4b10a21462e1ba825306dd45fe0bb83e49efb020c04080850d821c245174eb989561392538c1770d71202625584e08eff015c3aa8b8b0efe2e6c4668a71172e20c449d883d1726)) (q (ReplayFast.packedGroup 6 0x3b1c0be52a191ba236c46f8c4718ca08f46b94d7d87260bfc46e88db11be35f46238c651f9a35cc08882450486117473392a3155217c495052a39ae60e4c17f8fcd08ba091473381110be64a8633686449afb0e4c17f845f1afa0dbc7e6810d187e091472e88871c9d4a7e22f892512b947e638591f8a53b0ebc0f1814ea5371f341be88faa0ef17544728e848403246c411881d04020a1a59bcb3720ed4a663f59020a52f037c19d5295847a0dc2949c417082a01ca947d28f0d694a462f48df9251f1acc0b7856100e54a3646788d3104e4a2e58d8784a51317d42fb8aa0a50f199405e5285925210445294ad38dce2b4a941c9191bc14a0646e88e117c949fe93d8ba707022e8a93dc38b07062f6286ac74321aa1ce27c4cf89046a0102934ccb924d249ea93ec67b1bc549ee49e893b0dde3c5293cc3a71d9149de10a8790a4eb1ba454e527384de207a938c57d104949be1098338a4db24fc49d926990a63c527e1c7bf1f861f0a92ac5e724d2495462352698bce49a462285ed0bd62b34936896b18824996467926510f621e48a78014a4db179c934926b988a25b4604428185020052934c5e724aa311c6e08c0912e2310441e92678dce28a2932c8cf22c2255c0e3871308ae0052931c8d7042e107c19f52618f8e1efc3f1850ea4bf22244ab525d880e1014039525b92864966209841100e5495e224836ca4ab179c467895f12ca259c6228c4119423022929c4f31d09494613c83dea49f2b7c4a1515990de21c40094b8f81ae2e3a02bc05722b143d602b90f4a21f015c887513580ae44d284ac057212942f602b90bca177015c85d511380ae444a571c05715c5003602b800c9eb3015c7ac4f1580ae3c52786c0571e193bc602b8ef09a4b015c6924eed80ae3bb2659c0571965370602b8dc09fcb015c7f24db780ae36da368c0570da13a5e02b8e9688db015c236485980ae2162760c0571d812e1e02b8b869a47015c6914e6780ae399a716c0571c5937fe02b8dfe9beb015c6fa4dd780ae375a6eac0571ba9374e02b8dd2802b015c00a401380ae004a00bc057002d3e6e02b8f9a9aa7015c6a9447b80ae11ea779c0571de5353e02b8d4e9a8b015c6a24cfd80ae33f254ec05715393ad602b8eb49973015c65c4cb580ae32d2650c0571941326e02b8c9a96c7015c5b14adb80ae2b6a5adc05716b533e602b8cf89647015c591404d80ae0132677c05719dd01ce02b8072962f015c58b4adf80ae2b7a265c057099549362ec85db1921492e3e6820b1a060a5419252498fd221d4923c503065d491602b8e5d0026005c00a8043065d490e3a387cd0ee9490648d883d104548fe02b86df0db601ca333c5e70cce189a91ec8d70bd617b419e8213007d2636329898ca477246448e8c52a4730a94112523788320cec056811b0f8a190425b861d09ce01bc0745235873a3f32919c2a7067d40fe02b8017207d48c6493881ca45f234c916c58b0b1a18a2888c05704424442915c73d0e8216142e852298a661d0288cc0572231489e15482a70681489602b8adf103d488e32086490ce2046287fc05706e21f0c87f87bea443065c0de521f92d625b4608521d815a046282fd05f0c69486e31286290cea138290cc0570dca1ba40395217a42e31c44878c52a42f24344898c50a42b31a44868c6a95ef015c009801715ed484e412881d05960a1a908c057002a004c00b8a94a417015c48592052416107c6a7520f903a208c3b1920d85920a1a905c057121648143768cb2a4132ff448b8c4ca40f015c37086e31e2a32ca902c057212a24ea901d01d18d948065f7896717fd47fe02b895f15c62f4a787c057109a3c3c36851fd80ae136c818878d0f222d4c2c682a700e53db61d88f6ca3f716ac256856aa3f3015c2b080730db205a435a51f78fde1efa694c7f11a5147d608a8374a3e708547c651f1861e0c3455251ef8036046a8d0c88912b906f60de91a0a3db0f6441251eb833207928f4c2d10592207a8f3c7df0f7d479632c87db098e14828f1c5010c81436e40190daa3c30e0c5de51df845208328eec1e30e81476e4f5899c99c31c4c67051d9900622d28ebc83d128947561728498a3a71e6447d51d180ae22b445582e50b9a353c5b189448227044c04351cf838602fa8e6c8290b7222aa24ec25f0939472e21e82f506b947262e88738a38f015c39781e1153a22c28e2c2391bb5470e4b08bcea38308dc13451bf8cd619028d5c4c7235546f612287bea37710f48dcca61159e253a8dbc5b1069132c602b85690ac205bc0bb8073196202228dac4c70c9a17543a38e21236229528d9c4c70c9a23942ea874709e61f3c8d88a55150638844a487a6a36329dc6c38775125e18428d7c6810762460a8d6c4c709e646ae3e78004a353121c3a051a78baa193470251a5977e0bd45de4e4186f239028d1cbfd10562fe28d0c0b502f1467e02b895921fe25528cec7cf0f96308a8cdcbcf178a2f347498bc2a333015c0098ef0917f1d1c45f5197910a25728cac10b01da05528c9c10f0c85464611c836ca30b067c214514988ca4432033c2ed0baa03ec066865106f644bc5028a0b1b0e287c52d86130d7a019a661ccc3225d450e02b8015002e004c55945178a2e44fe2a6854f0b061392892c7211bd543fe0e18ceea1d7012c13650db809609aa866c2cf1cb9) (ReplayFast.packedGroup 6 0x2514478817d0f7d23c696d9180828b2b9c06088f511e202e446d8bd511ba319446f8c47117a22e47068c17203a25c463586610dce42f43108c0309720fac19389fd199e08f40a28945105221343ba8c5c828b1fac0cf8eb5084624ec15082a5119a099c1328d29028a0132971c23d072e1fac8204e0d91b6237463288df188e38340888ce30732142c80892949c1b237c46d8c470cc22b9c46e8c650172383411e839725c64b9c80892e119520dc400c81c308a2039c00a819903421c3439e52e78036142c07386410f8601bc0cc81a10e1a1fac972c5d10e854b8680892e0a5c723543af875d25c30dc408a8aa89de72d8c4a24e0d9a82383408b81150e1a466495082451a512b9e46d88dd18ca237c623823d15ce3bcc77c8c7112d631ac33087eb05ce37c47ef804d1a523504966c1152541410687f8ca89de73be480e4ae791b62374632823d11ea02e45ea88df188e22f445b8c3925be404423e8aa9022a02fc8fa929502ae10ac1ce83971776305c80e80cd12e231ac85e8c0307d6410223ec8db202230e446e8c65047a237c623875f1a5211f462e87e511e7085467d447d91b6237463288df188e08f43af8d29185223d447980b917aa22f445d84c71de603c408881171776033430a8a5113962604099832708fa305c6548451233214349668ae69de7236c46e8c650ebe23d447980b917aa22f445d92951df60e741cb8bbb182e03344b8861518d629443f589811ca6110c1938ef307d6300a96fc8db11ba319411e88df188e00743ae850b0f8e1f0c3f58c6b12e2305c966864925b60042966c11725994b764b58c6aa5ab198431352d3883a326a393c2c3116105f6466893e8173237446d88df0172311c632817d0e4e18fc778472791b602e446f8c4725aa05f446e8c6505fe1c9c9698aa925ba47d2969c0b911b6237463288df188e05f43ae92df038a4b4c3869198a5a7319412292d2a5bf236c46e80b918ca237c62392d50e4e05f417f837525bb09147864727817205f40e387270692236c46f870d188d1c9e46d80b902fa4b5496d88dd18ca237c62382ff0f8e2334469875d155204543228371071e305c4b88c6b203a1c9c93652db838e16d416892d98026005c55452d582fa236c46e80b918ca237c62382430ebe3bc4679863f0f8e48de2da81c705a2005269ec1150be619220becd3d11b6237405c8c6511be311c0be82ff25aa0e4411e8ef1038604549508d2921fe1f943f58c6b12e2305c20c92d70672143410987c7155216bc2f89236a5af114c1a482ff071e11448cc8370a5ab0bfc638901d12d60e3c229845118d64b542868015256d4b5696a864906e217cc2f8824315514b5608a836b25964a843e352d3a59a1f1a968c5f30be22aa2966c88110fe4662965c87510ee4662964cc17258f25c46354d3d91b602e446e8cf318c902e617f88dd0172119c96381170e4634f41ba92c9181e4b3495652c98172119c963872325924b2a967c9df13414b36391811708ce023477d87bb254a19242f98086a59725c44b68959123231a2964c0b9258e1c8c23388dd1a3225b44ad887318c54b1e05c846711be4b1c62287151a314b1e05c846711be237461f896d181235e40e29263258325ac620526390e6256a679c2ff07223c1205cc8dd11be02e469e8cf308ca498c61f92b19812431c44387132561498e6798465017234f40be870f24c63d5c95b92a50c92234c2f9887d16654ade285850d0026010a7abc2430ebe00544438f56a4c71c3c46e8c0f1d3e4b0c32492b7119e17cc4b68c63142616a496092631a9e1cfc49f92c583360792961c8dd0e1e33bc5098e66a56f4a9432485f31541431e00b8013002a2b32778c2ff07224a52679c0b91a7a0bfc46e88df06ea33cc61f8edb981e4a0c733c96d18c533ce1228e5d110e33ca212c2451cce19221b2c879219902e605c811502fa0bfc38790c7256e4a7c4ad846508aa0d9477885c71db6284c960833b054a10940cd81a30e7d4b068f587410e7e198495fc1a101d13b6e8c7833d0cc2039476d52b790f621e477850c791ba431c62f80b9256e237495d8455257b25c460752bb8e1e4ae6490888312b94ade46e90c718be02e48cc846525064ad64b58c62a3430bfc1c89190a18f02e408a8d7d218e4a843e3850d0c7e4682957c07309ba1882950c75f0eba00fa863c0b9022a0dac1228ef11242431a05cc17d11be046c05c88dd254230fa951c96d18894a8617f8cc0a34346642328921234125462d2850e82fb0bfc46f8393254205f49518951021a04446be92a91de24abc04582430ebe0db43e384550b624ac460452b38cf2486431252b192da284c62252af92a204340be82ff07264a8495192a91de235f43ae85090f8e0dac67952ad92422572954c24508ca0db26bec887111246624a8d2a125460e4c17f837102fa090c020836f08ce0d243ae8d7d255225447c252ab92e23102954d2a125460bfc1c9837106de119c1a492a7910e457a952cf9b0be21922951d2a107260bfc46e88df187e3f34088846508ce3a7c95188dd11be30fc390866d0c8e16cc8b052a391ba237c61f92a107260bfc7e6846708ca3a7c390824b8cda3f520bed2a11afa0e4c17f88dd11be042406a837106de119c1a492a3187e17cc39080bf0c9216cc0be824b06794a8e1c982ff02124a520bec14b0322))) (q (q (ReplayFast.packedGroup 6 0x25ca980c56726014c5e0a88153033203b2986c0b9261a310a987cc330baa3102981c9270d6d4c0698093030eb24c3c2da9230a62b4a4c989c38f06714c465fa85d517e54c3e047801d0032249c35b817900de064426f85410a7a1cea986c0b911d23182981d301011e37f400c801d09ca01bc0bc8071124e1adc2da920e9dfb4c0c77e8c46a6170e947e45203a01a480a984c75f11b14c1e62f84f318453bf64718efca60b31ac4b18c10a60723a477e53018ace3e9a97fc339067e0ea407452fda5fa23b44758c3ea5fb2f7c4748be4a5f7007426f857d1f4d4be61768354a5ef37f47d352f581722fa44768c42a5e71c2c0dc873aa5e3160c26f52ef86ee0df41b89034a5db32441aa52e18b1a48c296fc0730ac2374a96dc2cd08e1472e47391caa5b3318c3608c4a904713cc2ea8521147228b2410c823119a2082968c06f00e2109a6ebc9291bad4b1e3278705188d027e49385f5013d334e2fb8cd2a58710e421d8c8aa11708841d183409937422c64d4e1981720e2470c518d91a61d4c32286430b62463295cc7110e1a4ac600a92d8a55b160c2c48742a54b0b6c94fc451092d4a5e17387eb04d54a0649d9281127d238636e8ffc877725c44b58c1719fa31c205cc0b911c20eea940c34f1e2a305c42992c6a3fb1fdc455500da01a4706609896318dd465e73286110bae30ea7b8c07325264a5a79cc21323813bfe2c492929a1f173c68748df8cea237a6bec2fd134d236e4908f38877735f45f38eff11b62fb494083bb1ee145a646a833c9ee335f47b88be6a02308741a043bb87763ee64b58bea9f371c3c4ad466781c6199a7b8c97117b13d5e3a987e50f7d3b6e0ad8fb89afb238405c88db17da4a047b888e101723bfc46d8bed250235f45ec87230e4240d422b8f249afb236c47080b917da4a046be8efe9d8f04ec90e4d7d92da2fac387879a91bf1d4c3f191fc91bb0c24043447d82220e641b9414590f6255a05cc14511ba237c6be8c3f0e1e237c46e847d1afa30c492a8c3f028a3b1c05c8c210cc6346432181171d3e385e44292ac817335f428c80b91db614446be88dd11be30fc23e8e1718613b6e76392b902893b1e46e8d7d11be30fc23e8c310cc235f446e88df187e11f46189255028a119c2328e9f08aa303c3208cef0c7a399a68cc66323c502e605c88dd08fa35f461888df187e346470bc661017934666be88dd028a237c3878c3e817302e446e8d7d028a237c61f847d1862141c7068d19094a006c92a866101cd38362328467002d039e3138b5301cd34660888fd7073a3e6c64ac23906e52a863f884ff192923d61ce92ea916f1fc4923463d8e26284a23ec1450172237446f88b7178e2f3411e88f508fa1d7c8b4901088fb051446f80b9116e2f1c46e8bcd11ea08f423e92db1eae11944448efb0f8e18f466048f5817222dc0a288df178e23745e6830b06122a9428592e0916f23d446e81451afa237c61f88b702222ecc32e870f1a32318c5508e6d12da303a550c92512462a845fd4da985b6098a68cc8dd11be30fc0888bb3019a197408b80f1028a22f445d8d1f181e34645fd83eb064e27fc6cf8a1f0c2604cc35e81cb2506284c232873f0b52466268cc14508be346245bc8dd1afa051446f8c3f1b52308432c88b70be6006c3878d3d0c86144433685b31766284c94f8c6317f642047638c4a916f23746be88df187e051445b84671c1a0dbc1cb8eda9c1b237c46e8c3f028a1c8c23388d112b12a868408c4a916f23746be8da91842196446f8c3f028a22f445d88b70e1e38345508309046a00841ba8371181e10ac22f839d17f62ecc1f592c3019a0c9c32489f713fe234c6a58d9f0782185413784c70406085462a4e0d91be23746be8c3f028a1c3c706846504720dd446891969c1b005c28392a49b53237c46e8d7d187e05146d48e1715420c2411a847d06ea119400a87210a02383270bc8df11ba35f461f81450be64ac496887231c2d4b46009850125a14ac61858465047247d26d4c8df11ba30fc2f884fd1b51491e44392469afb08f40a288df1afa4ac496f895b12ae233446887c70c7e0dd296fc23d25be0dd44688de0a56308f4232845508ce3d5c95b92d122d204fc3e38887002e2504746516988ce11947ab92b725a223548b44d7d9afa119422a8467256135f611e8d7d188221cc09f88cd12ad35f611e896b12e2311460489191a3e00844ab87151af94bae23392e9821a0dca09fc873027d420e0668bef2106305296dc14525b60c2c97092e78a16010a970c23d1ef94b7e08b8d7ca5b708f40a2847d2022119495b8f7ca5a334f43908012a2d3234c11e847d2022119495b92a10e1e1922808c47d06ea47d46be92a102fa00fa807c65d0cb22ea223ec46722d1051646d88df188e05142f385f108fa4b42706c6690c8d323691b92da95cf43343e147258ea61c920bec50b0f8d051646d88dd18ca237c62380b915ce05140be8c6b12e2305c70680eb01da0444807866d03c601bc0d086430e861c342e8417d828a2b9c46d88dd18ca237c62380b902fa407470680eb01da0e640f1819f1919383608a830b11e30e5c94a417d91b6051457380b911ba319446f8c4702fa068407680ef022a0c2c1ce929482fb236c0a28ae711ba319446f8c47017208f43f592df202211f455492e123ea0e740778199033e) (ReplayFast.packedGroup 6 0x129c2fa892b104a47a464383d90d76071c832538198d225c460a537f97c60df45e5537d84fa209282dc7f710061382237c46f0da6416a9bdcc4517a62fac4c88bb8971f0c045c75379925647a413e8f09104a159c44553778386466282dc46f26ee366a7c2c46f0b12416c3c08789124e47a47c2937d26f13e16493801d150a3e140e38016a6f311bc369846f26f2416c6d687f50dae4d627c3c61b1f0d4de682d878108de4dec9bc537d8da6418a9bdc69f12a648c29bcd05b08de2a1436993778ffa36b2542c5f515094dce46c8f49060a021a542c927003615a4542536792ce2594608534b8db201ca995cc370baa3112870c303060a368a1c9d0e126550cfe19f8339072603a2853c95f180631945dd8bd5185230e40668389214e3862663c08f198d4c561c89348a5e72fd407d8ba4a4e34a4c84551ed85fe4c528c3c65d0c9e2eb286ad1d31cc9419e833921f18ce25bc6095067982a31b44b88c68a0cb16d400b505b924e11bc82d869f26d6071c36985891b363ae400e8f85002d416e493846f0da6416a7aec92704f600543b18f5ca0b737f46cd801b0bea2a1274ed29306751c9e1688726998f02442394a85950a1aea646c2f521a12cee3a0848712052a160cb81bf02f111be82d892708de2a143c091e9191a2cec26a85e92066331c74e936701164d843f987e1111641947844cc78bd2249c74e8953198e3c2274ec5e9124e37e41eb8d8a991b419c2088413079249c40394b3b924e2a143c091e920b6323459d81c71d3a1fe49b04e9d9676071c2378927150a1e048f48c8d20b64d5c9b985b51d3a4d8259dcc8d150a1e043c4846f013e2cec2b0935720c61fd49ac4c8d950a1e042378c8d12a64dcc78486ab20cb0f546c54c8d88de118c2278927150a1e048f4878920b6027c6698b3b01162acc2b0935720c61fd490f903e971f446419f4a8588de249c97985e9150a250c2088413079641940394a85a1aa4bcc819846f26ee2e3c9b3905b0f922a142678aa91566461c9b04a85a0664d9c37a85e9124e10ac83793730d7221742da8c8d07b2005c8a1890d104a2a9c9b087450eb63a7c471894f15a22a14097934b218d43563849376971f4bcc2f4846f124e416c168844b23da4dcc83785410a7a2e3c31280db21a94dde97985e9124e1acc83793758a8214f439c52f388de249c82d8dfd264229c459d91ed26e6254c2da801726ea4bcc41283c912854dd6271808b26c21ffc3f6888aa6e7249c918882111a60f6435c51ed85a2321c0444b3b924e1acc98188d323d911be493893b16764dcc26a905b09b640cc493878123d213749ba846f26e640cc59d878120b6135426d84dd0e124dd62f4892723d237e43598f5f02f2159c0368195032248344a18f0915664dd4554895f15563a763f98e9ca6eb249c359856710da174439f5373924e2cec3c091e920b64dcc0e38f85002e004c9b687f90fea007c9ba893b22854dd60e3801312d640fa9b9c92716761e048f4905b013e4db43fc87f526e23d7c49d906c9ebf249c2fb8f5f00254dc60df80870bee1ad2836d06d15654db69ab936d09bd41b68948aaa9677249c49d905b167640cc493936f20da416c59d903326e211be239846f21664d829b8d05b167640cc493870926df17a435986b520de4c6c2a08624a0db416c59d90330bd2249c168936b20da150429e8625263637e4384880512764dba853c2ef214d4dbe16182d111624d62997cc6f265e31b259dc9271bfa4c849b58b3b266e1acc7c285b51d7201c49074b3b9bfa249c59d80170d721394469936d80e2484a9b5c2d126d33e749075367802616b4538c92b0bee29c29b2c6490c8219cc772536381724bdc63753618e0e4ac400b801322db45b48a1535f8e0e005c00990c70c9e2b0a9aec6530c9e30629add35318714d6696e8c7118da259463453578afa129c26f5355a1363992982cbff17a20bbc1e150e1a60a4c7c870535398521934623503985fe463c1b84ae5a0722b929a8c2ef07d60f0a9a7cc7111c6318a9a6c09108d14d2e3328da2a6930bfc19e53478cc24d029a2cbed06fa2f529a1c4f300094d0632180bd233204542838042a67f1cac458533d894a143a99dc0b502354ce62ea8a7a98fb004c00f4c7598ea2fa41bc8c1298eb31d463e53378bea17dc0454b3b802e004c59d84e4a66702e49998c6ea66b02e463088e318dd4b7696e932f18dd4c6e057931aa6672394621497392e6286c46553319206121c3a1532f92c2319a996c53d0b06139a995cc7118d225a460a5301a6462fb44758c64a0b74c0482d90332656005296ec95f25b940ce0e381bf20654cae3b1892723d14bde05c88e717d1416e980801d20b624ac97b87590f124c9c995801502ea071c9818561050a137c40f87e30fea222a995c30d059a4ca613f8202a64f11842318014a5ef4bdc82d531f92c24c12979c92b11a6250c1e586b8a0b7007400c92f3119a234c3c084e51bfa01bc82d86b2a5e74c0498f853d0a82249c8f492f300294c966a3891518014c8e47188e717c94b1e9638c38a63f007427184df0eb21e24037857d263e4c860e381bf26054c7e00a8349263e0b244688202a63f006400a834902f20b2435c88d704054c76233846500294c0698085e90ec6249c2b3881d246e1aca98dc19302f1392677e8c4718ca3924614531985de)) (q (ReplayFast.packedGroup 6 0x15049ab85ef27e2192c2fb88d70ba6234c0a3846f09721f2498685f915562a940208aa7007e02245108a6d01164a2456692ef09e60dd447d90f7156a2ab44f18cd700fa1484710898d0b2a48c442e915685d317dc17487df0d5a41b417482770bd21f8c97d42e98bee17bc2f488d70ba6051c13b84b90f924c34174935727e223f45558ac3154a0104553803f0112022c9448acd0c9a4bbc85488fa91fb17a49ab8fa704ed1ab613b892b127517e62f4827725f60ba613b892b09b2496c3fa85f720da09dc2378fa711ae24ac3588d96828f09dc495846f0602051c17485890c3e48fc88c8f3b171d0ba60a382e90cee423c06e80e508de4e042f48277125617e45c986ad20de3e9c40093d08d5b0c0426b87ff223201cc92893d08bf30c0426ec78111b10ba623781470bd209dc49582e90a82187426e906f14e24e3c8298b931e563e9c5cd44dd8f1213745c742e9828e17a431280dd04ee24ac5c9846f0bf223f417487e920de4e3c8298f2b17361c1c35642e988de09dc0a3892b172623f42f486250bf20374174906f271e414c384870714a6007c56c8aa894a70c043af8213046e4ca247ec5e90c4a17e406e916b125623f4174906f009a4e3c8298f2b0e0e294c5cdc08926c1294e1808213002a09fc11982dd07be0cd413142e98bd21894072830112560ba247ec5f901ca0c04495880705d3135c17445f981ca0c0449584dd05d344645298072828f09dc23781471b363aec6d64147a7ca1504271878904ee11bc9ef8a710602051c47e86851975051e237827727be4f942a084e309be01bc3c480710f02051c4958b9314e217e496f9202828f24ac71b868914e217e418083a91736051c7d393bd00820ba413153e584ee11bc9ef93e509c64fb43ff8a7112562e4c9c093f2a7f311bc79246ad860224ac3af801504fe0f9c35688d8a7ef3c949ac53eda7ca09dc4958b93265a11bc9ef8a7127da4fd67d38aab1566257c55453f39f4e4f429f8c1750e164c0a9f2c27708de4f7c3c093e50fe61f8453893efa7024faa9f2c27708de24ac5c993e51e4a1e247f69358a6534ca400a53e584ee11bc9ef892b17264f9453887890fea137c03785f924061fd426f858327d917e61808403136617e29f6c7090e714b7e43692dea7cb09dc3c0846f27be29c49f293eb92563e9c04593e6a7d31c1c9f3d231277a222a9f2c27708de3aec26f806f08de4f7c538878906024bfc49587810e121adc9f1c3d310493aee3c483011256136488c8ebaa7bf0c04495857d1bfa44643c48ebb87be3aec5c7827d21894f46044808b010e44aa13bc27727a219dc8478f75270a17a49ef906f124e4e729efc80504ed4f4613b8f75278b20142714f758ff609de13b86d704ee3dd49e293590da61fd46d653c391ae43829c0c7091246256290fd21f270138de2f787050d6509de71b8276a72b4e5485a865718354e7e33c916aa6db39748cc8372a02f16c428840b5816a00fa80ad015180538b680b8c38850f1c2c9ef930284ef3dd43c0936d09ba4f149e8878908de4f8c2f4911d124e480c7168f09274609dc6fc828721560a6c172916d8e5e1252143c287273e0b7c99f86249c5b21c48ac916c84ef4f0c7168277270d4f8e7ba936d09ba4f449f0c9270e1637e47fd81b5113e1cfa9b6cf7527a21fd4493878126ae137c9b6881d104a160c43782810e161adc9efc1b50e7d4476493911ca7bb0384959511d8ace44729edc27705b20aaa9ecc28104054f5e01f804100214f565ea8387182d4f4e17f839106714f469e29358a79f249c2b387070d654f3661f87b117654f2e6118bb517ce4c1c77b5187a30e310c61a8651176d461e8c38c2b0cae2eaa139c3c504e60f0a9e4c81904f61adc0b48072a74b24449d253c797b638845f253c5924611bc7954b03833e2c0a9e1c06d02da0224143420da59e08329e0cc11085a2f9a9dcc2f517d14e2e7408f8b16653dd69c58f74a75702b401f538ba71638da7bac9271eea234c2f485f71b361394271932d1bfa01bc0388541103a209490993b90e164eaa9dfc3a306794ee64938179050216d435b4f759eea4ee49ac53bd903a0b2c41253bb86fa0e245d153b9a70a249c384938f0d661ad42a0853d1bfa1cec0da936ea257004c8a1801522564ac29dbc277011208cc10153b5988a30dc5e98ced17714ece1088202a763023444553af910a09dc78453ad82e6021a46ec30b11b94eae35b873b036a05e299dc23906da0dd41ce933aa753087419c53a792c22f9a9cdc96118213dd64938f7527161a4a9bacbef086a2f5a7bac9271eea234c2f48d9b09ca138c6fe807124622094909886f05021c2c9ba4f75a70a4e6c4938f7520a641bc2a0905b83b643a27bad39b124e416c40182e700de15f4271938f0d724e747ba862522b24cfa9d2c3f3078945b600a916d25614e8e3b182811e114e863b1827b10493fee0b481731ff601ca9cdd39b24054e7e039828701b602229cec6b3272e1ae29cdc86d124e11bc4ab4ffb9ff6021a9cccc4518c6388461351a59da2469211fc36f06da00fc11f9198a72f070498d5395975a194c5d4539391a2462a9c8cc01087a2faa9c7d06f09c21624359538d980210bc60a538b8dba366a9c4c2df11614e1e0098178a70b1b4c6cd5383885a3032832c3a706753e163f987ff09c111be7c2846f0956) (ReplayFast.packedGroup 6 0x19a439c53ff8da642129fec5cf0cd21c148558f870e714fee307832c8777249c1dd500fa01e2eac32f8c18a6c34b5c1b74b8f8c963e1c39e873903c2173403943bba6c22e3c63783bb27f631aa720c0dd1f6d2e3e9b08cfd27f62af45c740a985ea4d4472081af015232429fdc84d0dae24ea9fcc97514c14fd6084803ea7e7037c1a053ef8e9a1e9a29bc6490a6e190a9f6cbc306fa2f6a9f4cbc506fa2f729f3c5ef12be3e1c3828ab302da1ad22b8c3bd148a15c20d6c1b303594f960e88138a7c7197c32986591772311461b87050da611ba9efc3f305de0f020d6c1ad026d15c629385290ae216ea9e2c5e90da64e7a9c4d28f2606235c40983e491fb23f46375383984e13cc622536790f222c25adc41116b5117622e845b002945fe187917ea6c31fdc9ac535f8bea1ad4359816f0aba01ca9a5c17719a6438c7c353399f0e151639f85450e793dc61d28f70a07f004c81f532d813e2aca994c5d513194bee00a80170026431c3298aa6a5df235c1f35103860e440a92dc87105063c227c3c6d526953dee33691dc9eeb02543244eb9802e46647bd4dfd8ace21bc9184b9b8da618822a0c563002d11be336909885d30a94214414780c2051c17485890da63e1a0a3c061028e11bc46d8540959b17d400b81750d75150617486d700c21fac9ac4061924e0ba42c48acd00c213942fa81470db237f435d801b09ce15049968b9b02f206d43a04b9b85d2162456680610db201cc6fe8eb926f91e0660983fb17a101862379381124e018214bc08f036e48aa030c2e90b12051c56680611eea17d425382971736006c3c086bb032e496a14bc2e9052e01847ba8b5b123a329c14d893ca5933ddc80a4297924e0a5a944ceeb26d90a5e0308f75094e17d400d814705d2162423786bb032e05e403981b52512329c14d8297092a419a944c0611eea09dc0308f75094e17d40a386bb00360ba40cb8179011e1e049f380611eea129c2fa81470d76006c174819702f206d42c4807308de321c65388a1053612549014061828e11bc495895900c11a9e49588d70d4e438a3c4c0b918c223ac5f4406192561e243c08acd028e0ba42c480610ff2418c9ab85f50d76065c9444061a5921e0456682e908de4bec5ad806112564bba97dd2c926b101862688060a5df4d5c9be52df8e6a1252964cacd05d2162449587f526ae051c26f85f50d76065c3c09289a6fa01ca92dc179011e4f9a928c747025d09de4368c8680c324ac9be827d0d52159c13b90e300c20f8a8f8c043007e191a26ec2e524ba0aaa0a3c2e90b12051c56684dd1f0f1f843f684e689bb0ba42c48acd0d4211bc26e871d0e3e255c8f88f8709c947c626e871d0e3e11bc17486a1028e255c2c48acd0f021e248318f87910a005a26ec2e90b12051c5668b9b1f0e3ae426e4f87828e0ba42c48acd17361e0426e4b9b8fe61ffc2734acd8da60ba234ed25d07c5137634f86a127d10cfe16582c70f8d09e617f833e828f051c25582e90d3e3ccc88e4277861a09e41f3414785d211bc13b8f87028e1a7c350869d0d7a12e43e48b9b09ba2354187830723e2440c4128f331556368c04392f506fa09f4566923f15864d7c86a44dd8d461a8434e83e709ba09f491f8d9aa2af19dc39e511d8e0e1c2c00b50f783c62eea854c30108060e9c1ef82bf092141b6326865117513cee60f8c2f0cb62ec2799c92727790ba649382e89d7730d42ea8c429d2b23448e242e985d212ac25383d29b2f4e0c5fc425384a60b4a65dcabd18de2e3e633896918252af69b392c8954b13cc326933891fb2fa421a8c128d5f175471046ad8b4e16d445843d38bea414c88e93bd002d0ba6237827712560ba41e9893b0d5a334c35988fd12b209dc2be8f85125611bc1c98b8f080a0f3a356c277125624ec237938108de09dc5cd83d3028e2af435786ad15492af63f987ff1f0a41bc271858314e22acc5548963157a19dc6af90d6971f15f47c293d08d5f11bc13b8b9b0d5e2a9653893d08d5f1abc237827717360f4c174892b0b5a2e4c83787ed00c22362357c46f04ee2e6c1e982e90f021f8488e80611b151ab649586af07c20c3c9e843d385d209dc495846f07a62a945c7928f0d5a10148334b8f925624ec3849358954b24ac4a28f2b26b10f4e1748277125611bc65d83d3251e1ab42028aa524050f4e237827705d232ec4958b9b171e365c53886b920a602241e98821127621b49b04d97925615f46fe8f5924ba1c249014b8f88de09dc1748cbb12561e0449d8709171e480c2be925c997724ac1e789451976334c5558ab312be2a945544cbb92560f3c65d8a7120a602243849360997724ac1e786af07c20f8c18782831032021c7279360973724ac7d386af15b12e4e46a892b0d5e3a521e7c30d1e65018618783cf011201825c7c92b27c61ae256cc30d1b2d2a96436895c94a721ec9c448fd92561acc35a857d02de01ca356c2e904ee24ac9478411128516562d885b50f8d0ba62f482e9278a17a417485950bee234c13b846f0fe61fe49ab93ee8bf3317c4b08c648b2b1f843f684e285d309dc495893b0bd20ba46fe85f704ee16549fa85e909ca01c403788d312564b7a2cac5950bd20ba46fe85f711a609dc23793ee8b2b09dc495893b05d217a427187e927f24d62174c5f705d21f7c35685f920d90ba613b85e905d2)))) (q (q (q (ReplayFast.packedGroup 6 0xb9c1d78aef092d1a86636890d18c21d1c9ff8c3528324974949941517fe2f4444c886f10e20bbc9fe903f1886076c2ea85451a1e269c35e8bb7148e439a34fd20302e6318434f86a10e0a1c1c3858c43207e0b7c7118c25286213cc0268bb7216a1c2c383903f05be50c45db870518861bd48b98dd317a2126424a8397085642665f489911d0e3e4a711c70b0e0e40fc36985cf0cea1d0c6e9c2df10e2471a350c69f24060eec9ff82e72862013436985e9124e4f3c04f91730d6a4e3c3504a698d66388c35b469f82e630d463683bb18b231843e4869f0dea1c1462191b51006309234fd419124e05cc61a8c6d121a480c1dd8c5918c21d1c99a869f184a139c1739431098e46cc0268bb71886196c2f7909917fe374c71b93cf0d6a02540ab917317a2033453481e123ff06f43244a6985de0fcc24c849506ee10ac1938a69263145ce1739419288235bca15834903c2511c0394dd385ce42645ff9431176e1f2435e86d91f0e2a74a1c915917a20fcc06682ef0c32291c5288d071302374c1938aab06ee50cc24c51599f0e0b9c36c8a9d287251046b79447150a50cc0205099924e426404f928f10824e8a84cc6d91f0e2a74a1293a28d3f5064a0a8899114221bc43893fd207e310c0ed85d5093212546878377085650842298bb717fe45cc5f4417382e61a7c7afc91d0dba1a4a34fc17312be0eec99a920318c6200c34f90990e161c1c8a18705188a1bd461393e305ce1f24a0c887124ba4a4c8e38bd31ebe2c9c5dc4f5f89e638647af8aad092e4a9464e842b13222faa593c2e710e2471c49386d30cf20ebc3a18b27092e22949b450998d3e480c0b983bb1f213e7633c90989f23249ca0c862f24ba4a4c0ca8427153a50ea34fd20312be4cd44018c2727c60b9c63187c928622ee434f86f50e0a1c1c3858c45228613cc7af849909220b448e34f5f86ee0e5c47d8beb155a01f47c9469fa4060eec0b9895f05ce50c440186d30bd2249c04f862f271e1a7c9f086a1a0923eda34fc92705ce334c350932c82e71a7c90181730e0e257c385914305be30dc3828c450baa193c1dd8c5b18c61d1c37a8967266a5064a0e8871238e51246008803184e13cc74282ef23fe3b5e9498d6e971f17545ee417382e61a7e34f8f9082e705cc4af8f9d18024c941dd8c5b18c61d1c61b92030d3e4cd43e489272832027ca228073184e2e3c0f08ed7098e1cf42dc88a5113e456420b819517a61ad417785ef1ebd456690182e703c2249ca1884950d12483c2f793e723f237f20b9c95f1f3a4c94901869f02e53fee2dc882282e701c460083bb18b6318c3a38c37266a1f244938841013e5114613943727c6131c5e982ef02e60a6c8ac81db0e7e227c7848ffb11a61ad28accc27013e2104493806d18c637f455985f722b24f3c35a90ab0a2206f42dc86491ebf208c62241739082249c172874728621a845dc85f71c320e2435a8aaf02e6181c7af820527b551162a2941503b621bc43891429f3b257c901869f1f3a4cb64958cd32832027c947807324ba2acc46b816f050a0f927ced20312be0b9c34f892b19a61014350c06d153a50e4996469f8dae5114350869f12be1b64383870b1f0e450c54e88711f39512692e844b0929511636b83bb100651144af93352406318c62d8c27186e4c943a384c7184e4f8c1738c0118c61af4a248bd305de0c8c5dc83af03c6125c5428aef188a17549aa4aef8bde19b45778cc70a221902a24c6d9153a0b9c7c386d5287a4a4c6b78a85287250cc559460794ee34fc3038a60a88b257ca2243239c3203341918aaea88f0e8c10e8262a88b1b5c495920328321b647c382e724ba2a7413e9439284a45fc55954358bd21882a09c99928694f5e1cb8b8316964f5a41cc7790aee20e25c1c3091705479604e8097170213cc294459fa4ba504a2cbc59f0b2e4792a21c31f0c295106a0c943c882b0b8c20a543f885650f617383a325261242a0cc5cd283110561d184150921102e420840aa7c31b4ca088fb72636039454e93e0a74709f4493917f28722aaa76bcf870e721cfc0ef81911dae1a226fec7631bfa005443893a29ba7249c3b08569096e398c6e9543b8bd201c449386d30c5e027c9f0931b243550e6108827b055550de10e82e300da01c41d19293285650c49ed83411ebe03a2a1ac0470a5550ce0ed873522b222c2a18c3af285f078c24c542d8ec215a458d542b83b635baa14c16f124e3e1c9c4942783361cfa9a5c5611f4d4a464939290a39f0c3c9a591cf0025509649387610ad237f492d8acca8231734a08440b88160b8c13e821d0555507e49394248e37249c0bb830f2696379c1f3871b0506004a6eac763061a37529fec5cf0e0a19a49fe941f0e8221c40ed903ea84b3e9c1e7856124b9508e187934a89ef219427b87a6a843112c226903ea83f21bc2e2850113914a4691f9290a827249ca09541da64a243460a914324ba506e43882df0896471c24a541387c20f7c0b79412a83320fc0a39410847f0e3c17f850109fa4b5c5a5823e964b1d8459254178af21dd2a0ac5cf26722104855533980e6078499c541384fa01caa08c83f0ac21b542c7540f807600e43d5540d8ac2163a5cdc5e90cea2e6a030c7c909723a64030540b899220cc3ba5409923a1b5c936540783c6343aa02c1b5280706440f254018b9e) (ReplayFast.packedGroup 6 0x31148738bd2a58f248c2319423010d4a4635a873f250306d40c893869f6f24449ef4df99bf24c6c7db4dfd8ace37f2918c2f514c1483e61b864f1889481e5c691e516f147fe00a8017153d45668ac8c1ea2e71eac1a689a6a2b3315461786af187943de5fd8bf517e24c4471050e190ba21ec74f80150026005c8638aa724a22a7a85acc311856494460c50a788ca255a84fc46722853dd638c8923038606fc35d85371ee941e638486d91e53078439f4eb7875e125a724c4611baa02221e9c7610ad20f4a711c7631e1248c40ff8eb6964b17d45924aef88c64c9c00b801315850eee085803e82e71f2499a83bb02e6201c711891d20f22e7458e8c6518de31743a38abd0dae3ca49408bbb15de2f541c48c470cae23ec5578a771b0e01845cd8c3919da439c264892d0f921a2c724882915be1ddc0bf820b0d9d426606389aea0f305cc1dd907918ae259462c50799c460eec0b98807266a41e4633896915c6304a83cc965157a317c7948747176a247436b834f179e0e247248dc11092212c3718c3326722ff4066865d0e0a2454177930f22e9392636b81471c923bca577c6d70cd22bba838c74720e11b8e56f86e3123a132c49f50719a0626bc3ba4aef8e0a2bba7fdc3e912893ece5df838917493e4613e917e83f70b1c0fd82469f1305dc0454f2d922a3eca794c3af00961b5c0f186831a2e151483c87070e1645bc95291989e3f15a40444eff854a0a841314eb581c2423a724c5c92819390648e92072409388e0b993589bfb2c6c94846678ce2199c6fe84cf21c137f633384dd1dfe4c2a6d4c451267529ae1198da88d9f017c53586ce9bcf17d42fb8f889afb0df471a4ca7870e2e82577c5ef0e7214cc3204aab9e5a4382311cf1f186511be6208961188905ce3118adb0c463d7c0b98c65100630a463787c9266a11bc31192c718721bd4a04870527aa311c47d8e3f0d5d273e75a893a8c4705cc4018c2918e211bc37a83bb18ba31bc63293350f921c14383870b188e4ac432991b51872273c6a38c0324062aac47d837715de2f549a2862321ee4a92577c6d30bd21c1c38592b1273e2eec1c18bed08a25102555c6d30bd21c1c38592b105ba200c6148c650e0a311c27986530dea1d1c3e48aaf155a29dc69f807d20e20184710863710ba23240788aab1e262f549a283f30c460c9c5dd80c10cf24a724e7c17308de1c1c38592b105ba200c6148c6f0e0a311c32986f5077631746328747266a1f24901844b139e23ec1bb84970922078c2018bbb07122f524e7c44b1852319462384f3156a2ab466b90711c92217411389ce9557311c9cf86211776013499f80fb10522fb41c88ca688df11bc56d8aaa89bb19f48b5446f88de05cc26e8c0318e2351c55583bb18ba31bc99a86d327fe30a45778bd50c463e745dd462385de0fcc36985e918ca1d1c5b08b1d173a1f241c4865f11f62abc53b8d3f14c20184722924b217e38c46848327133a082406089770c46177c3308c4695df3e445774ca798ca1d1c5578ab514ee335c3bb8f291c912bbe9ff8c29278a2eec32f83a305ce1b4c3e4942b1ade12440f08aef199e2ad447d838317da0bfc22893a906764ac4039931b0ab24c0a577c6d318ba31943a380611c8205e484f446f95de05cc61c84dd180631c46a38aab07763174632874718de4cd43e48803185219642638ca717aa0bbc6be846f188e3fec57e4d7d98062f541f98c39185219648534ca782e630e41dd8c5d15562bbc4018c2918de19646328747266a1f246538ccf156a23ec6be9419252535f655583a305ce200c0b98c6f285650c42488bbb07062fb422892b10b8e2bf42f793ce994f30e462e8803185238a44149419286e4a4c03981e11add2bbe0b98c3909ba300c6388d4715560eec62e8c650e8e31bc99a86bd194e2f541778803185219642638323177635f417388031f0e078ca18829b05522bba6becc39188e38b49aa4cd39fc235f44bb4ca789ba2aac36a8f8725260b944019431009a456226ec1731556329c0b98aab0daa13747c34ca79256334c653809f24ba2aa441f934a89bb1014495884104fa50948bf84dd04222aa2555d203123a2aac7289202994f24ac669809f15520a1418683cf07ca06fc0b78a9d1bf92c9e18683e482e73fcc0b94aab8dae24ec350c8a5284e32d234fc7791b02389a129c2c907c105ce1dd817318b231843e4920318da1a7c35086f50e0a310c4018c25236a13cc61a86d30bd230943858707207e0b7c3828c430dea249ca0c88711ba649749498bd1164e2edc85a8aab153a065435c8813194e094c24b4ca78856114484c4aab8da617a40a3933f0c41260e17789a68d43480c1dd933502e6316434f86a105ce30946368c61124e50647c88c352366310c2f7898303c607840ed848b090a2a740398dfd0536329c5559433169638dc35a8ee51ee9260e0b98c610776316499a92030d3e1a846128c6d1f2230d48d98c430bde506492e8927130638dc35a809513e706548ff498382e631841dd8c59266a480c34f86a1184a31b47c88c352366310ca0c925d17fe4a4c5e882ef05ce0fa4486874716b22c543e486bd0db23e1c54e828905360a94577804d176e03347448a47149a29446a589a7199e26042ed85d91a0a0c9c104837706f6260c24b826317d227cc229834904e6055c6f34aef994e)) (q (ReplayFast.packedGroup 6 0x2a20bcc92701de3a2c2f486d328be37e4837905281df3a2c077892302f217bc7ba41799d162014077892328761f24345817916322e646348c5b186e309c6228e5b244105e6a1d817925fa32348d280ef12463a2c1a58c2f17f2307c5f18bcb187a0fcca258c0d06f24e049a68955110a11a40dc922b0d0a2ec407d851a869705e497e80ef12463234a1d87c91c460d2ca288eb99cb651621a5ce5b0695388e0bc92fd01de248c646943b0f92255442e834b1056388c5fa8bf3235a2fc2711c7c928763234077892312aa21741a5882b12b2116422b817925fa4694488938f0b5e16a483c8a690d7a379c5248bc718360fcc644cc891d25292648887470baa469c4d88a491785379e4888bc5216a0fcc5418dd1126905e607789231d163234a1d87c90d1620c40bc938112aa20140ff45379106427a0ffc85d03fe119c23285371106383498e8013153d14de42e827b0a6e0d2a6d4cbf10e6723a48d6453790ba51644748883218d0d2e3a38bfd18824c3c6118bcf122223a492882ef205109eea288c3282f3248c74585ef0a6e17bc4918959229244942338eb881df05e47458805124e0d2c36a80ee82f350ec493827b0e6605e47c34d3d88de25843118c23260e46aa399ce8b100a249c13d945301df139c077434b991a50ec74587c90d161ccc1a59301234a1f244e48c4118d630cca2b8c569393351ca2a874712c220ac61c8c291c5a131c86847338bde1ad4359809526c909ee04f8e8b100a50ec13d873307260e7c5398de728a61ad49e785d1252202346d44733813e17bc35988d9012a1d8c3248d3d007d08466208c3318ae469c61141f796322e646348c5b184e3114352922081df50ec7458393076203bc7c3943b1d1620141c982e1042207dc3b189030d0a1ccc0268499092e3bfc445c2cd048d1a96634885f18e10d9e04793b083ef3a2c402943b1f0e0b8446c89030d0a1ccc0268499092e0aa477f91e903ee091a108cf8711a6235c2fb85f525c21a949e8821127424edc15182a91116331c248839283ff2c645cc8c6918b630dc6139221188907de0ff81f71c4607f441285af04c60b1444540efa87603bc1c9434b96322e646348c5b186e309c6388c4510be488213dc30906164f420bcc8d311ae17dc2fa93d1046a09ec9d940ef9d160e7c40286bd191a50ec3e48f8706961b641708efd120629cc3988733009a379c07792a5092e12640bc842b08a60aa477f851322563d74113836706d627249e888d9017e21743a281570f522a0c53b8d87142a51a46a3944f2632466e8cd8bcaa8d34c2c5dc54678b1a216aa32cc39188e293c5dd546385a211ca646cc8d1d1651861d58ec882f3249c59281790a29517e2f486d328bb19dc3104c7d802a31f2646ce8b0ff63232715c3031c553dd6402895912aa3dd489282d11d7114de337853728b7467c3204c8d9d162014646892706954d562638c28991b50ec74587c90d16323458c8b9918d2316c61b8c4528b6248c4aa885d26a9516e62d943b18d22e6458c8e8b0f921a2c638885f26ab48844028c26a443175447484c70c9a49449a18a83105e20b49104c8da876249c6468c5728b6512c9aa545ba876315ca2ac96118b932364938e8b28761f243a38805075632349c08d0112aa2174442888328aa4bf49c7933f28a25166a2c896f1809516641584c7268625bc604533fa5fa2ff4620930f18464c1c5da8be712223bdc99f8a54a71f4bf489c938f002e00540098a75003e2a9c7498ac2a8ab119c86691991a253236a1d83932876513c77e8e8b100a1f24a2a8d470e8e51644158961187238b46148bed098e3232a2ccc4118d630cca2bd1b3184551561d5892705fe29cc6f38f4911b21d849e8945323da3a7410e80d900e5514e493806f00e2158436a93c514d151464b78c06a89f5114601544d8d02355299dc95912aa220c99d544b92b2255422b8459110647fe00991fea69308140609348a88b25845fe544192c6303aa1dc8011d1550e64b18c06a20f0bd4883543794b628b2a13c64d0caa2eaa910cd8724423992a06c01b02314886a138614869719ac2f7834b0c8202549104e8b82e6248c7458ec30dae50347fe8806a277220ca0a4e8b82e6248c7459067227650dc795d4151e5550de0b98e8b2276248ca19d06722523caa8e9c64f186544a622b8459267600540098017225144ee4918dea9d173a2c0b948578c9e474c89d446d8bd21b7423646e190ae1b8449d5427831a1b3aa10cbfd12d6300295ad2b518bd488635992210d7550766c390e6a133033c84c50e581fa031c8725417942e0f0a970c8d30d4a4b84597541588ae116481f4ff7a61a3fdc621531584424c529a6c08f269905e6047801b0ac605e435d540d8dae15145098883110a4a049819409901a28a29fec42d225d4f9e3a38c0ea7c713a459253e18aea505a9efc21d27a54f6e2d985af096e022a9d1ceed101a1b649d14f539246220c7a953c59f0e47e435953a382d24c0a9cfc56716353fbe10f8feea71f0b4422c92111d3e005c00a90c7002640d44888ac3153e0bd42ea93878e8e269a84fc95905a2427a9b7c567165d462e9b6810d05fe462a9b4cc5726ab25bc606534b8746084c1a04e9d87463a7299fd30f24622f9a970c56125c14cee22b845922854ce6170848e9bf34dbc6fc532d80de1634534530b986e) (ReplayFast.packedGroup 6 0x4cee0e39370997f248465f412f91d204ba70cc65f1c314a3e494928ea3f3249c8fc4af7802a2bda4c6c0b91319003648e800c9c2b02e470a4aab91ae2aaa75ac6791d69199e2f38666a64b249c9cf4d7d817235f2357c64d0d5d39264428e489f2324a47c8531f85c2511a855c92926f909de490827690ab2154855531985de4e92542ca85013d4c4648893188d27246c3494e558ebe395268cc5e71a314a961cb92a49a6b1f3469a4fdf8cda3f7a8f9c75923e544964909124a44b246c9124fc591ce3f127acc91f1eb1375e3b18dd691f702e447d52c987724b226acc4751ab105e63828178a5731c2450946dd8dba50d274ac4511d2945fe495917e879f24a41e74ad992522b6263ac31318e9451e4779394a273251c98f48e1923a2382889c70f2571441e30f9146a1eb251c9924b0b894e2c2a875c2a921e93ace48a8eb2810734cc5ca8b59162a0814104820b133e267417389771d1613d45db87ab0f4e18d407c80829d673b0c6374e8b875e43aa0a4c0ef02923acc5c3891d0dae3a2c728893b1dde2b7c0ca819b11fe4c0c39f86810ace1742524c7551086292283cc8d30bea33ea814d3cd17c93d166158c071756421c5ee4ee9988e300c5dd8c171c5a2fb417a90f9210d3ae6a328bd49d673fcc0a44ea19e8a30aa72dc537044209b413482db048d390e2f08e428a6f086c88941498a6e3c8c0a44de9987236a64b08c328a771d5441d8ced0a761e32661c0cd06f6330a29dcf6d05ce14ec45a4d3997da32245dd45379bd236a469c8393124614da69cc1491a720e4a687d1371a1d388e11083ab222609b413482dd048d37a66d483930292248c9c0895505a234e42338de911063a326f4c1491b5234e49c0892312aa1d5444190551c1a4c746bd4de78e7e500c9814d3981de23fc34093811246255416884690eaa4e8c3c6878f26ae34e26d4c14901de44dc6764d59a1360dfc5d04d0f924e1d5441d878d0f1e4d5c111821b242533b64938755107629263c6878f26ae087c10a921293934d5c35bd3bd1a7107fe9a6895c82931adc0ff8c5b186e318c60080ef0d1631140a489c918e24c946878c270f9e07dc24e82f51ab22faa4e4c923267505260ff8c37188a300407789c918e24c941c98c4518b6318c0a48c27093a0bd41778beb16ce2f4a24ec64d0baa23a43a3902882931a044838149093927260ff8c6318b630dc5cc8b1901de1a2c491895510ba23fc3408c270f9e48847b58c6882f317bc335864302f246fa0ffc1ff0d6f19ac9d841ff99da03bc0ff86b718aa343c6ac8c3d183e315c3e988e917f22f8c17a89c91246512a35bc1ff19da03bc35b8bfb17e6468ca22944f17ea3ba44aa8d0f10ba36a235bc6b719da07fc52485f892131a144844c8985ea0fcc1bd90ee9493249c9c089552272115c75046b783fe03bc6ac874703fe33b407792fd1bd2467435b8907074e0ecc8d2933f1392248c9c0895508ae46a42d4938e8d6f467497e8747122203bc342933f12c220ac88389232702255422b885d271e16bc2d490791cb61af469891a50d6e379c52483f3191236726f4c1ff01de343e3408de883ff33b49b48d0f19da03bc0ff8bfb23465114a278bf51dd2255442e8733226e2fc20ffcced1d66388c6768eb9233a33b41c980ef16ce1a2c491938103fe255275cce231a1e33b40778eb9235b1a148804eb9a5fa1d1c488933f12c21f2c88389231d7144061da89069d673acc62f508785ea0dfc9fe4e238d024ec2687c27b19db388c1d880ef1a5e388c1cf8e23235a343c5fc931117ae0ed45fa8bfb01de2e946768bf10d021272676c651098e13cc77b8a550756361c6768bbe9a1f343ca208f6b18c9343e6878c0d12c63dac62e4f778d021a1460f8bb109e6421c8974d0f9eee4ec20a4c5cf1a1e1ce40a491010a9e12949c253b181de23fa24ec5cf0e821ce40ce8f8703ca023c24e91cd908222d27bbc74712224bf471191ad01de1a043428f7718123dac4b191069eef192c34089110d0a47343a383771ed6441c7bb882326cb0eac8d248238baa1d1c5308a05150644bc4118bdaa35b0ec48d6532d920e1a14340804d0e6d4b863b9832a95030b9c135826d03e648e41128499054e2a0239bc2e704d609b40f98247059e0b344598737092d47365d182f5213d441e7168c29188e2eec5f684f3220d46b660389631ed630e28d5c96318c942d6606896318b9427e3a38ba9175a1754814d0291045426e1bc837b174d208e2ea87471346333c26387cf24a2208c3ba885d2399388e077890081d302bc0c980e89a7307d44124a69980a2e9c0668e8890b31d1c2638f748dc316342c288b48d6f2f345e28bcb178e469c5e142118422317a350c6d71ff9151648e88590dc23c52077c0ef123a388c36b8e5112761a8415482871dde108c0ca819b0d6e1cfc2b385450ba10a1e72886d7123a34e45b18ce90b0e0a1c5344f75a13618427aec4c71c713a2e48e86d71ca224ec78a85810b0e0a1c9964e5ba64229a26fcc2a7244e37e419c4e239c8203ba6fcc0b101d103be6fc892301de318ca1d8c5f2702255416888831d3e11647594df9a87603bc646c5f918c514de29b895497374664009931681df3a2c3fd80ee8a7b40a409741799246467a077c0ef02f21b4c5cd853d0e7e249c31781b51bf1144e28985b6869733644c840a9885a))) (q (q (ReplayFast.packedGroup 6 0x31942ea82ef122a269c4fb90f522022e1c6315101986230fc2ea8efd17f6319448a82ef134e27dc5168d9f07e617e49c791af1766308406690f1064e131c1bb893918a943d61778c31181e0fac84b89691766317c7fcc6851002440229dc0830e121c1c38586f50a762fd46018ff9170e2fcc9088bf5062643d49838bf109e6193483b82eb234a0e6c2289190a60f30048d794449ff3300c5f9831317de3fcc48e86d7127624fc154842303364c1c5f886af14b2335c41e8bfd10be3fe2983cc030d0e25a45fe4ff397de223e4b18c008a77020c38487070dea14ec5c3891d0dae24ec49f82a907d20bbc1898eef0846066c7f9939f1ffe17443a1864b0d0a4e8c98389151852223c96153a3988e30244b48c40a60f0bbc77e85d51d0a13cc9838c0512d230a29cfcc07187225a46194ff98fa604ba343c68121d114ee17780830e123bf4383870b0dea0c4c34391830a76311463885d5122a28b45308a5b159e1abc6138681235e1a944a78d43272114ee189870b0e0e1c2437a868723060bbc77e89110a7645642ea8a2d14b61abc4fd8ff9184545666238961188141b62ea8e8509e64c1c7fcc961185114ee189868723064e3c400891105de3bf48d7939f1ff214ec61e4ff98baa41b45168e8514b613cc8ac8ff9175240ec07d8bdaa73f013418987651501460e61c8c371cd62584619939f187225846199183271e1d9461c8961186601349c2539f985e4e563f9853aa71f2004484538590022a061d88a811ed9460e16f87ff10e22902343cf530d0e44de6238ffd9812258c62246879dfa17541c991830d0e30546388c5b122a10bc7968a55159e1abc4a78c2710ba173c8fe46878baa0bbc1f98911145a269c52d89f70d5e3ff49c78c290d0e31727fecffd25861fcc4b191371809460e2ea9183270a31c47968a550d5e3cf46135385a36a4e149c7c9631e7a30129c2cf3d1851460e1c985d505de460c60a8c7117720fac48a89e9212d460e2ea82ef07e624448da89a713ee4b0c4b18c05174e1a04066832706ee460a961cc17212e2eea886c9631d19424e3ff85cf15a93ff66069097176103be16e80ee9ea7301c61c8963186d33b63f98cec9e57115c8864ed9a1ce2eea735c013002e39aa553c013002e00545534eb3876a24e2735c0151585348e4028230912b1d5441d91e8911f27dc03e86ae8a7f40ac838413192c63022077c8011159020e0778149261a31845ff82ef1d66020c3a2874718b23f944938c6d07e604c49ac883117d2223c0f1853f0e7a1cfc3418895108a424c2e886b3194b16a48b04895a6b2249c7a98f2a911f310c61a85d5176e461c6a480fb06f627dc64e807d0e072cfc3d186348a7f249c36c8f871dda4ebc7a9914f207d04c63a38c590e8a30d441d853f13fe367c0988c43176e43c425c878c8a7f316441d8bff1fca31b41f982ef186a04c45db80cd064e0cac1bb820505ce1e5413688b50a7e01320aec6bd1f0e184c81582891949020e75981490106316467e8149010631647598c43186a318498680ef18da05749ac892718ce2ffc17785d51222298452a89a713ee2afc1f98b59172a1a2c4a3883117d235245db81e3111e1cf43258683184a1abc3e98702911f1af47c38935111e225429e8c250c130b8410f8e8a82bb052461a930d17fe0bbc62185d51222269c4fb8a4707e6020c62c8eb301de20ec0ae8287819a43c4735832a82bb2edc098d40719d9020e759814917fe03bc04182871a45020e3b282ef188630d42ea8c6116b24c345ca8b1518da24441f989a71196268c5308a75157e283450d8cd714aa020c633932f18e620ac491940b105e1dd449a88310d9618245f4899f20e234cc96180fd06ba08ac988815d1915020e61a8c430baa298452a89a319ae269c4e189f7148e127461294070b9e2edc8c380cd21e2439c193832b09921af43658377040a1dc404182e70e7e03d413681cb008a04c2759c14918c24e1448e86d71d661d1c76c4eb3a70a1b5c48e814918264c346218c3501de3acc76ccffd18b13ace36b891d125a2ffc1f582ef18c22e5458a868b1d66319c4b48c6f257221744428883244240fc6129389176e425c4fb8c9d210e3b645f453898d06076439e4eb38dae0fac17785d51d6612744d38c2513ee173c84b87390d062eda9c2c149124e480c9afca0120cd31ee34185cf18f51c0e5308a5509e618d40d989a319ae34cc29e87ab057a1c0a9a1c0cf0c2520be417820b1a05473e49591ce86471964191518ba342462a969c7cf268547f641d91fca36b1f3c8da4cc385da330a86ac0b921a93c3e3fa8f0ea4a31f3c928526d92564d7a902c92b284545264909148a3eb246c9024df5861647d2470c8e11be913e627c8d4f24d9326e9698c9aa6fb21f449089550e121d6c3898957038e0d243e38e810592209c8f4858123f54bb6474835701fe03f497652218fb24882054c8eb015145d605c91748a7b23a429e50e591da43928e7c177239d019e4768066a17302e485c518b8752462a9a1c8e926854dc60369428a68f24a49c44817902e4f2259bc64d166d3a5e33b8e9690af02e442b50d58c9e43529a0c5e726814cfe2f39346a257005c89551338baa44ca94dc8eb253532c64098cb094df23b45375129a252487a27bc8e509ed42a622590a8a4a323a4928532991d24ca2566c92b1599) (ReplayFast.packedGroup 6 0xfa43b68283164a0f3c8bf8a9e84c324241d981e30d0a45bc1308496a6db1fec484488f8766078c44753539e462e3a963cd4308920e6c3968497258e0b049b64f918dae0e4a73dc75504fa3bb44124d3d98ca311c7169353185231ac62e8e211cf63a4a5c7c6e307251a9e6618bba890f2e3c5ef4211a79a2d6ca0c84870d16188c0fb892b0d7a1b547c3925d1f221a9c226844b22560844469876327b50846311892b26f24dbc414885d042225849fe46a79f0e3e4449583cf0d4e4f6a243c68b16b6506431181f7279a31fc04f93d1061a1d8ca1193ef1a7a10ac226844b2256159c9f5930319ee20a41e5885d0b524ff439f81e3090e03a4a14833b08de019c5e18bcb0e662f3269ecc7f013e4f441428763061a1a2c31181f71dfa507c6a2882910ba4ff42fc89611a7a315a6a4c2ed1a9150a64b08bb4a84711241cd8b82a8333c8c9e654039f0e4a3a9edd3d10ec215a404f86d509ce2cbc59293db0a294ff66328c4718521ccc62e41f798c6316c8ce81f6a7df3d4c5f641f783ee318a9e6cb5b072539465668175240a2b640434acd811a023c5664b5b92561b5c7288b5b1cea104c92c858719d21cfc39c93f10d0a07928e1cbd523862f4a9c2c06f00da216a655cb09169a2e2465551cf808600fc324471b8cde24ac2f786410c86140427e904f0bde47c49d5871b0896473a7e6c11107424e147e653c985ba4ef611c826aa767318c62d87472765387e3ac8e1e84a7094c1f253b7822e46629d9c7cf1a0929a65348c0ca09f0c3482753958bde19043218095272918063008326a75f27741074d138ff60eac8804cc99a260d246644f1b873e3c6a9d3c39f12714e962a684ab227d38d61bc8e34a747087c3ca539f819a38ea9cacee50d7510a61548428943b044450e538586920dc29adc03f00820dc270ec567266e1ae2554c5d51c39088e0368223164529c65388aa8a65b1fec1d59110a60f1e4c0a3878e9583397400b9199206a440c56052c7860e0db28dcc8e909ea4fba8d7c4b923571fcc82b51918972415a371c6e316b5460e01d8037007239ca5adc92b12762d6c49e4e4988c6460a158ce49061e05dc158518382ea2b64046871f159a4b1a8a8c46108c63a32849c6cb1cad2b362b48acc9c9324ac44282831c921d842b4882695df11845774ccd8ec23332836d099064933f62b48285010d1e860a4870b0e0e44dc5c387090dea1e846468b8719fa11bc7a9843d05ea188c7748efd0baa45444fd909320da25843268c22a2a3316c352874723713d4e9d38bea99fb2e1c7748efd188e38b4a268f528c47188c61c47a182921c2c38383a70f4242d474f47a182921c2c38391370f4233f289bc3a71a860bfc96b836d0e5a45449b647a182921c1c1d3870b0f42431c85ac2df10e2374c24c9293283227e23d0c1490a8a2e1c3848ee91dfa1bd42ea8f53216a1abc3268a5514ba06a46c38a0d15a237dc89b82f5087a29844a787470e9a1d3c3d0886510ce2e245a691cb01fe03f4647513797d646d45f150b5874e0524383870b154e4cb416f8dd328324a4c24c502590ba3fa654e88b09ea731749ad8c2917da1d1c85a4cfd874e39ac16f8cfd1a864b5c396849699fb2004996488f8d0a45ba343c40102921c245ea868719fa2f4c8e1939508011a1e0a4870917aa100437a8687179e25845c38bd28d0f2f2c5e28bc7179a2b6c8d78bd3236a2f0a200c401177e2fbc0a487091c82223c60145458ffe3d4a200c687080215140a487090726343e3f98d0e9ea71a046c244018d0e10046078f531c82318a7a9c1490e1246aa200c6871c820524384913702921c2477484010e8e3fa2774c911122a31c2200c1490e120e4c7a981490e123bf437a91551dd2100460a8beb05ea44cc8128bb8880317544b18c0d17b246d460287ff08022e9c3288cec9dd33ba4812c80108013d4e72081490e123d4a343c1490e122f545e386870d422f044b18bd28d0f2f040a4870917aa2f145e68bcb23062f4c48e86d7127639444148eef055201cc0cd90250e662f0c3438969179d40965ea86932049460e4b18bc0a277256489d8954a203088429b90f584da09a41608246a0af1d5482b50b585ea494a7f4d0b518b526d65d88be30f631ec4743908681a326d40684ced85ea50dc3d84c95905222b20a2c465028914ee16f883b10e222b20aec39d1929020e04187090a7605745fd8c030e8e2fe43508c0119da4e54a224ced97f21a846008c0312c62fba350c9270d41057638487070e161bd47f48b8702ba318c1f985f91d3e30fc61886f5271e0b7c5d98e5f17ca0e6c2288dd3092d05765c3815d13f633b479190938e8e424a676d38f19da01341899384a127316c799c96118ad05761898b8723061d3c3a68747118a311c5b08b1d173a31c49588c5d07e6424c8028c2926b61abc52a8d871626057479988451dda17440f087430d0a2eec72f92a517d93cce80287451e664d5c3fd878ca12746bc8804fe98e12424c48e86d712761a4c7f48c5f18ca25a46074fe98e8e3fa44218747181a25a462b50938e12424c6328c0f12c6318a849c7090e8e424c1c9910119da43d2880cced18b9424e38487070e160e4c3a387452126440441d86810ffe241c2e788b504ae1e3a880c74721eb316c4b18c0ca1274ac462e883b212514ee04187091dfa14ec6188c3f17f6)) (q (ReplayFast.packedGroup 6 0x497a6f3c3092611378e2f489230e3a220c2b38dfd0d761d847c44d7b8bd24e7431246e39af608463718d3d1a024e0449182110e1225526bdc6770e124ec26a6d06f0532208269ec7091ed50a668378299104d1b7633f8f78801b003436e4d0f8cf635325c7c0170026397400a8b8e9a031b4c33b8709270245947644b978fce2e5a67ec88120f933ae28784ae99cf08f41cf90ff1e0933960bc84ad095d0b5616a8c06992f22044134b9790e64912444c01d002a143c4448f8a971f010c7be41f783ee2d6e9be80ee83ef03bc3ad81f6845f377c00a41f783ee1c2c11747339b9603ba117c1f701de1fbc3838817095e1ccc383822e965f305421a8bea85b316c42da87bc845f0b6449588810506209c117856900850b66385911d00261e82165c2c505821efa163c2c705961efa0fbc0ef0eb603bc16c81f6950330f45f1899117611fb661c8ed9188d0b664958a810ace21fc99293371f0e1aca0fbc0ef03ee1f9c495886b195a1c6ca0181310bde0b6238dc27d1082207a16cc8ff0d02143a0fbc0ef03ee006400e871b0fda2cbc2f7850f05b20054577c88127150b6607781f716b60b645774b2f861a24ac984471b81de2d6c0fb871b15dd2c96296873a95df3944399471b902e0b66226839283ef03bc3f78b5b01de208c16c94030e3607dc22693cc8e3724ac40b92050e361e844238569002e22045974ae78f7622ba566c06f1ec52a062b3887f19ed208e2fa85f70f41205e257834919de1efa3d0c04100861f0a3b6c017002a473a2a0c091011e17d42a086b28e37481472883c7002e0054021871a8e67375444080148e372b9c9c545ab873e3d92257c7c3219a1ef222fc87f19d505e62d785ab0f7905263df85b30f8503be077870902924e04491895522422d6c0bc868111fe1ffc108c8830e3505e607787091ed603bc384814916b60844491895510ba4e040bc888308c61184553932715de005c8ff80131d3e450c863801f10561cca108c4af01de1c240a4938108be0844394c3ad1a0112be077870902922d6c9c08923224225540bc91710d0a220c23184610856410c57791511582450c86384af15451c6e2318461264e454400b80131af6450a343c5a50e8115162798f8e8803497424942d980e21b5494740ef81061c143358149125603bc8008d430e364e52077c08301de19ac75e40ef81061c149e68148810723bc07787290106100434383a7170e151473887a105b11ca639489fb01dd1cdea148bb8845f24ac117472981de1a046f18b8e895f0fec66144799c6612ba16acc0917b22e9c130c5d508f108be187822e83ef1c2c72840ef91de07dc07780830292100434387070e160e9c68787a1216a4842077c1f7125603bc16a830108060e9c19d872908924e3c026880104c11ca62018c970926078c07446a78b8e1c1c45982e509123e1c39f469f940611ea16ac1f701de0b5428ac801150246b402642d5a0761fcc484804d04c30ec439b8f6c84af1cc447f40ef83ee42f440091ad009a03bc383870b04ae0b7413083ab120e09ac39582cf116509860fb90bd22aa20048d680ef0e0e1c2c12b82dd009a098416a899b1166138e39588fe85ab0b743858707100242f447f872b116622d486682d504ce0c34174c2a70449095e746914312c64ac2077c1f7100246b4026915504ae023416e80ef075609ac13692db04660874902808902633e1c93640ef83ee095c16e808d100246b4026915504c242f477e82e90856266c96d80ef116627e4133826b0b72081415383771f0e01cc0b7928f268e174c1f488ff0262319461c8c29182e31745f68bd5098e1f3c3a3869e85d307dc12b8801235a013485e88ff05d205bc54e887101dd0ba649582e909c63e1c8758ce489c724ac3b692ef0d690ba616e8801125603bc45a82cb05aa1cc467383e285ab0234048892b059643341f383df04ce05bc174425783ee3b8c0fb8801235a01348aa90bd1256095c23887290b8e0b5436c8f8705c63d0414e82a70852099c5cb83de84af07dc72881b9085605d440091ad22aa098485e892b1dfa095c4208a9d1f0e4f149b8873d268e174c2dc83e912020ddc28a42579ca22b340fb8801235a455413090bd125623fc480837709c60b8c12b824f1f0e4f1463f93f12676234c46b8cfd0405138e56684e3282210ac0ba892b1dfa22b445a85b90e621ad499d88170ba6235c1f283e90a2b04c461c8c4717da1a9c5ea41318a2a2c94a1c81310c96208c1768ba117862f345e580fb09e6131c3e7905e90472434a20864b1eee208c84f4b25988a30dc5e98cc3177114565f5896317b109860fb90bd274e098438587070fe646b40268d130e5220ec3aa925a85ab24ac39f940503ca1ad40cd82d484c307dc13085148edb31fc13f827524da0222394ce8d2286431c73592b1206a2a8c53790428a2b46ac41d9357284a36b426f85cd0e721a146f34261a3562b3472893571b5a4c820fbc8ef03ee020c0a484010e0e1c2c343913704c21e845c382d998062ff44b08c0084c323bc04184010d0e4db4108c04d1a2507de10887070e162e3c0fb87290daa1b5c7c3912b05b251220fbc2110e0e1c2c5c792c70a2a1bd44958efd0d1639d49a9912b0c464fbc22590a903ee34f4486846f0baa0984a14847914aa29dc6c38d3f233643c417680cd1cbe0dec25c8a610652) (ReplayFast.packedGroup 6 0x37c0ee8f18895709e42f884fd021e0444341804b11aa12ac81385490b4e0d2498f85c91ee1137613c810f02161a0c1d7804b09ba153427e85f10a9243d42bd8761096d43d634183af21ea3c640ee9010a1eb0ebc06f813b264115369e1803f042629ac8cc85010a9216f4949833889bb078c26e4533a63e01ca26ec279068a201408788030d060ebc0258f1901be4c8426693ab042629ac8cc92bb26b109e61d78533021a153406f813b04f2170c2e4919908a24c8213cc04b075e1a0c1a2853302120bfc26e854d01be04ec13c880510064d648ee84550e26462a13cc4190a2e09e49d5821d04b601cc24784cd25ae13ec7ad454d8d060ebc2a64b7792d630ca26ec683075e038c91e86271d3a162426e45338d060ebc2998b7701c648f40eb862709ba04842c492ee8a671a0c1d7804b0a66078c8b74173816205ca299c3450d060ebc02581d7038a3c6406f90f50a66477287ac1c3264243d49d584cd0b92152287ac1c3264207143fe801d21e944fe2eb85d5187543d62e485491b361cea28bc2130606106497f4345820e1a0c1d7804b068a023c087810d03ae396c5bb90f5003a145a87ac3450d060ebc0eb8f190096041c06f808f021e459c08690f5043a172403943458d060ebc1a2854d83c63c621a2c1070d060ebc02580e301aa037c09d8f3927560d142a684fb09fa466409082db27793ce600e82130a6e299c00a928f0a0244fa1a2d3ab099a4a4c03982e125b5041e34183af00961fc479c9309020e466428192b90a9e153407180d5275616a426893a508860d1409041078fe20ebc0258f390d06041c0e181d7010e3c6427f80df0a9e15342c19321a5264ce4039530984760b6c13552ef860a3a7296dd2c704d6123c1b58246a58f024404682db04d60d2424752b9875e012c78c854f0a9a07742c19011a5264044039529188de311a947c03f0242084c11a8268a503070c239527791a22334782823d21fd030e1c482f3018549b610286b70e8a1de2930c93b0b0e1d0a92dc6830cf2248a919c5a90b6a1d028f3d01d09f22af289dc5d718a544d649e893b1e2b1bac78a476d8c86043c3b640638fa6018a83ec301067644d407282a700e53e3e4d786149d6f1d4c3f081491f1d37ae1c283fb0d82293a0fec1fd11a2235c46a81490f7e2204406905300292d6e21581e31d6d2806604864f180d248e61c935518b91c2683e8c34816302c45ad8709124637ac50089230e1244ec4aa8959110a21b481f91e720cd3b0e1bf8bb694031c244918deb12461c249198ec314021c246f18923229e31f2761c9230e123b0c9af524792aa21b463e4b4390822d0c456523392461c24761888d22522562911c2a3055212528bfc96b22853b0e38489231d8645fc4ac91e718fa25c4902cae31d19479e36b92b928124c8279fc5c31e7d31f600b8c7c9eef466472e8f76a3c31f9486f519f974a35245df519ba4fe34d28bfc70912464ae41688958a2e3075c75b5109895a143a750cc2b17e62f747508f4511da44228b2ca5b0c69454642888aea26f1d4c3ef87bc8edb004c3b6506d9b0e34fc836861099f3218c67c51319d1607cc12350b597be0df45e350a997ce0df45e7424d934226744be824d01fa0aea706c4671c1a004c9ad4faf9f5e059267cc22b06c523d6392823d213e23d467c509f847a3d5a45bc03b006e44c45a24719847a22da126c9a912ee03f412646e38dc6319c62b87db18451b8e38c86e3184941f661284c718b1409e00d9026a0ab1d4c8f347198fae1c62813c4fd24452a5e54b8868a0032c8c10f80729f1f1d4c9304f8b8a1e1f1a7c4c7e10ea612ba7bbc5932085040601b81009ecb124424b925d25260aa40cd84269cd7340461087db18a935b61f48e2685631fc473540b1856202c438493fe99331f34133826d044e0ddc3d48d6d1a69167e11e924688db0e7402593c881630ac405885e912461b4c38486750c5e11b464c86b30ac2419c39e859f1e564a022cfc44f204e167a7b1c04b22cd2f2e5408bca9ec343ac9194f1f98b632dc6314c7798ea31dc5e84ed98ffa49da740d3bb23c22e8273ac3af1ec139c655788fa8e3f1c7c5fd4e4989fe12da540cbe31b2e2a0270bc75d0ebe022269ec7f104c90ac669e82b0857f0afc0fa42b185621c2405885e91246514c369846d1932174483392911bc7115c70b42b19ce202c41588de31c9240fa738c70912462804384846d016217a449186d3193250ca733cbf117f249445fa4de39106159c67b8de29c6720a44104e2f844e2612219ce67181d018e27980fb1dee430c03188c51192178443087ab225e10cc6484a8785c22a1a70fc2e3043a09b210cc75904321e3a680c7cd16571f5460f4a8581c60d0246dc2e304da0a9c45748899aca14aa38fcbcd07e6318a38ecf59127d1c663ee8c1e8dc71f6462c433f8eba1d7c04342118ea6135470f88d9061e1e820ffc23b1ead02c6058867b1f6a1b8a058c92301621c6467f919f250d02c63718d01124638cc3ad887d042207fc38e871f01623a0499e833f1f820a6440f41ff90fa1d6c49188db03fe2a142878e2e8163084437185e9198221f43ad89230e3a1c7c59588891d0218a49ce80b11e3d39ae11d832e9cbf12b45af4e518a1e1ef20ffc88703fd38ce37185e91246379c3ad887d1982415473e8b330ad245247c14dfd88ca)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aca6dacdb51dc6410a6dace23145e244c00b80150026363454f8ac3098e3e2474f9155206a0bb424e8db49f13175c8aa9035029a005400b8013008639745cb87c325623b8c3a288e71226410c48082ed076a269c5518a4720e5388e00a80170026010c65680ee9b1b146400a80170026010c7c48d8d20861fcc01e91551c45363600a80170026010c7c480ef145e1fcc5618da30626363435e86c11566213485d894512763bbc46684df0f19363600a801700262b0c0218f8901de28bc2eb9155206a3a7c47587f31b463a340a68d8d156621347138d6d121624ec6d691aa9adb0bb44658f75130212e43c68795119a08146b6893c9c4f213400b87450f1a36b43494d8d802a005c0098ac300863e240778a2f0bae455481a8e9f11d61fcc6d18e8d029a0fec487912b0e8a33ec10291ab1c4e12e46c6512b9b463a341fd9155206a0bb44658981212e23fc3428aa29b6b34bc8634da39cba005c00a8013007a20046da479f8fe61e7a671c66526e92e6e3f98d2e8fff2a9c34087fe829b0534551864b1ef2077a394c6e70d2505360a68c7d0026005400b864b03be1ca49ba90c7008600f432a87ff154d05365cd8da3154e2234394864b002e0054009803d23324dd48638655154605346718ab30dce44ac4678adf127544ae37392fb0c42050c95692e499c71ca40ef8da3154e004c00a80170c964dd4863865515463ec46714da383be343c3944ce392de3a325cdc1df0c96240a394c1df0c96005400b8013007a2b0c6d190c70ca22a8c67187291735338e00a8013002e077c5618da3218e194467150ed8c1a0ca23ffc7ff21d9368e0ef80170c96004c00a88ff23e2444c3878da3154e1ffc00f912b12d248126d1c64b03be240c32d8ce3876a2a8a0efc64b002e0054009903f19c6007c0ef91f112ca444a0efc0150026005c671801f207e368c4b292b0829b03840ef814c9b47192c81f80150026005c671801f1b46233c863864f1586195c9b88aa2a6f32b4c37382a914514dc600b8015002625ac4b88ab31d1a2b4c37381e324c22d8a6d1c0150026005c671801f207e192c4b2896b12e24ac45598e8d1b46431c327865715862a8c56986e703c62d8c9568620a5f71b9c3124ce3a07e192c00a80170026010c01e937119c62b0c3278659218e2a9c8f887f525f6444c2728d9b0b16368c00b80150026233c4af893b1565338e9b88ce3207d4dd62f38da2a5f7173c2a44ce38c96005400b801319c62a8c32b90c724aa368a671cce310064bea671c015002e004c021919919c54dc681f8015002e004c021919926e22a9c97d86590cbe2b0c6718aa2a6e3192c00a80170026010c01e90eca6df021c045808912ce25b49588ab3109a28a27f3cae3156536ee85e8a9499b719a46dd486381fa336c3d687ab10c63f9a9b6cbd312d62f3a9afc1a30de50f8e2c185890e7d0f761f188d107b93ce6338804b0752043c0858f3900854d6e17f9110807f043c085822f007d4d5631f81c5095d4b363f782ff1de24b3467351f391920e241934df58e4a142c11e87e50ea6052484f8df50f420c2477d91f3276d4d4e8b3808f1f324d2639c8741033a07929a3d2550c4949161cf8f68828f43ac0d187610f261e3c2c484a7028e01cc379829b12362092538c3d314e12bae4368aeaa2432e140588b9c9cbf2fb40588be09ca324948904e178cee423a19fce5f067e05e4728433f8ebe0cfc70b808b24894b263f38b66a27f234c2fa85f70f4208dc7e14e2d9c5a02c478bcf17227e30aa80ad01525924dd299bcf9f25e60d6a993c94f0df23ff25abcb5718754c86570861525ff309c2638c5aa5df2f8421a8c0a9e2f44fc78b52db8fce366295dcc150d82301a95cc2cb1b053e2689b88751f114a3e388866b0c854a1e73b81389b0b20046c2523d8e1e1ce28c5d01712fe023c90e518584722652898d0e3230a0f8238ec91f0dce1c72377c6ef243942de9d48072a02f19942f3901681cf19942f38d0f1b8a240c36e87fb0fde0eac1cf80ad01ce405e85b8cfe81cf19942f380e70ddf023c0e2897f250d039e90e81190c4a006c37784e0815b179c31380e7015a006c67f90170c8920b649e893f1096354a051c82d014543d61f483fb07d631c4601891f1556409e49f884b1a9d3d6e27684f1191d2b9e1be82ed0fb642e2555c91f127a24ec2088d4e87f325dc1fc899c94d71d6c4d9c7ef19cd199e9a486148a9b09ac13482e10449145e3a984430e4a114c67744dd80960ebc98482e7252e3a2c72e81d709ba0a9424c44dd8096041c17383af252e3a2c11b84dd03ae01cc8b884990386067c0a544dd80de01c42e5822509b211ec573854a899b235446b84b68957096c24c434588b2124a083c683020d09e61d7804b226209aa083c1070096345a09dc9611899041e1d78683068a09e426e8419020e2aac68583390276096c255848e820f1a0c08382790cce153426e810b0a2e00fc27e8419021e044402584cd23320b6ca1844cd8122169c1238549263e133403944dd89ba12ae13c810f0216041c1a2880502e61a0c2a6817b02220ebc0259027136629ac16d82cd04c64c7c1098073007e13342af84fd095612da535d19908e61404201830112520f9413e828500e600fc2668f5a9367043c088810b075e17c401f821314d626cc239502788ae44948cc454d875e) (ReplayFast.packedGroup 6 0x30c9588017002a004c017801f1d1a018c81f83870f363a7c48c80b1145e175c01e8e5d15762b0454a8955122e0fac1bc9097064a2a8c102839d04d22284131454b92da450a1bcc063207e0e1c05c814d13ee34fc4d38aaf0e8a1d1c4b888fb23fe31f43e488e11e1e389a0a5c01f1d1a018c4b6903e8187007c746806312ce40fa00fc017002a004c00f90c7018631f41bc92b12226473c4369160805b3864066802c8187018c81f801f218e223400b801500261ffc9589113239e233c6f08ae3225100862e788030a9d007e031903f0172053400b8015002629b401e8a210066466472e8379256202c40108a2f206a17740a5801f0a96410c017837d0f8a2e5c47d8aaf156a2ab469f8a6119ae327403e8b8f1d3e1d343a787030f1608145538d55154603ec7b380c30c6a0aec37d90a49aab1a0c68b470386f24ac43e28017002a004c0a5854b208600bc0588a2f0bba018c81f80b923323974010903506fa053400f8b9711f62abc53087030e8e2a7a5cbc063207e005400b8013008639743e487d70fa247fc74f8af78ea61f0a3e2c0b1145e005c00a8013121e3f9a381c3792562052c2a5904300c640fc8cc8e5d004240d41be814d002a004c00b801f0fa223ec557802f016228bc2ee80b90e062984485890f19362aca381c063207e0df40a687d111f62ab403e8c9d156a335c2ee80b9002e00540098a6d007a28840198e5d0e9a1e2c55387fd04d20ebc55180fb0e051e2e69587d10bba02e471084f3131a1bec431454b802a004c00b801f00c640fc3e2917e82970de495880b1145e17748cc8e5d004240d4031903f029a005c00a8013007a0b9c2a588030fd61fdc5538e9f153e13cc3c590430746098c0a58aa307063bdc71f8d3482970e8c0f19431066e052a3c5c54b0fd63a7c00b801500261fdc54f874700c640fc4018aa709e61f241738379256202c451785dd23323974010903501720534017837d11f62abc5568a6100fa245c4878ef7152a2acc55184092861152e1738379256202c451785dd23323974010903500c640fc00a80170026010c01e826b04ce0e8c1d79043154603ec2a58aa7111e3a7c439832e8a97173c2a588b50f160ba2447c98d1c7e38623ffc06312ca40fa3e0c7eb0f810de6031903f15c6257c8a14063802e00540098379003e018c5cb92b080c700540098017111e2bdc821806304622aea031c3430ffe018a671c91919351ffe447890106ee23fc00b8015002600bc0588a2f1c6a3a7c1bc801f1e463acc7468d55154625bc4928ab30d02388a031c017002a004c01787ff218e02c451785dd1c6a3a7c4748a9f0e8e338c5308a0514aa2a0c44787ff218e38d474f88e9002a004c00b8379003e05345368a2111fe24041bb83b1076a3a3455180630d022a9a671c0b1145e005400980171216245c4878a951d562aca447c88f100a2a9a447ce5d233236ec671903515ee410c3ff90c7016228bc2ee8e351d3e00540098017007a13cc7589143111e363455186771dee2b0c52a86c128393ac65718dbb802e00540098af7208600bc0588a2f1c6a3a7c1bc801f1d1a25bc55989191d6229cc5518385100a36ec711c6771c453ac600a801700260de400f8e8d12de2acc48c8d551d572aac26590269aab3a3481a8015002e004c1bc801f12de2acc48c87ff218e02c451785dd029a2a5423489590dea1ec42778aa29993296c3194af7802a004c00b8379003e3324746896f1566246457b913499931ffc86380b1145e177400a8013002e35548b192790d022a8c5618cc9154d38d671a8b8f256138d600a801700260de400f8b9792d22e5a711c015002e004c56180cd154e1ffc86385dd06f2007c0a687d314922a7c263874721de3ac47124a498ff6210c5558a4899931ffc8639199199240d407d88ed002a004c00b8379003e053401e8d991b66344c3e48e9f153e1d1c27984c71dee417c52a8a5914ee335c45f8891025d36ee00b8015002600f48cc83131b762a8c1da86dd262d36ee74689210ffe431c0588a2f0bba053400b80150026240c47f839f0f921fec40287ef206a4bf454f8aa71d3e03ec3a384f30c6a296452e8cd7141a04bc7558e349b4721748af4d8d91fe1fec4fd8017002a004c54f8e9f1aaa1ffc86380b1145e1774821803d2332397455384f31a2e0ec40108aa31d9240d477b8ac314aa131c87947ff8cd61ffa671c39b08aa0dca3ffc015002e004c02191990c8e1c3c00b8013002a0de400f92b10ffe2e5e74689611fcd1ffe00b8013002a4ac48968379802a005c0098043007a1ffc0098015002e363467190c7172e2a8c1bc92b11b1a368c7469155206a053400b80150026388c5598f5f145e177437c87b11b75388e1bc92b11b4644325cbc6dd1b190de66c68da31d1a455481a8017002a004c0588b97145e338c74f90c725fa17742798e2315662464934904306f20bb476a8a9f0f9e3e2436e8aa29f13146477b80fb14b2297466b8a0d21c2447a711cd8d1c4647fc76ac7f31ac1388e0588a2f121e2e5c74f8013002a005c6c68ce3218e13cc2ee915525fa40d43a386dd1dc62a8c8218db59dee0bb4a1b4d8d9002005400b80131586363454f84c722aa40d40a68e23145e175c7c48e9f11d61d1c6da92b11dc6410c1769073218e3b548a1890f0d823dd2839cac3093a245c4878a95217a)) (q (ReplayFast.packedGroup 6 0x21a044c1c71d95015e3ad801319ca4452020c0410086212402080430b1616340d283a30112015c11b82130ebe2e7c10181d3101e47dc3df87f1009a098c24193f683a71fac1738264834b03742f6862880af022402080430b1616041d180870eba17ac724824901c60cdc0268dcb00ae1fac89e408ba5ae33ca044c04107460cec19c80dd0426021c3ae85eb01161fac3f788d912424d62043c0870111022e69880410bd6010c2c583a31f9216043ae8e49096e01349848509002650ac02bccc126b1010e1d18f95252642da020c1a511a20104045804300ad022e3f887e50b1613843f58ff100ca015c3da80e3009a4c7a020c7f1060a0c0c46888d711aa010403885810b1a18a40718333009a074c14c84cd26e60226045808900250a661d187b70f66098c16d900a83a723441a74041a5261fc418283030746015c07280e315be01cc02682e1263e08ec3db8041099a1594009849903723d920d2c05706660c0c46b80e515be038c06e875b07461e840e981a500e60b84136804d09fe392440687bc83a7162c2678073009a2ac20d2c75b19fa235c0388581201612dc72487bb009a09a202bc75b1666074c67e8057245a0692124c3a306763a74875858b0c51074e46b85ed0bd64efc10987a0834b0e8c91392711d3a216c435900a80af2ccc1d192270eb6246c4218adf00ae21246a98d0b06824d2c83e88d7060a1bc40fa8629099e129414c87c310fe092486681d3034a06fc2474b339b82389c3f287eb0746489c3ad946710b62ccc2c5887f101618a40098b4f11ae17ac9df8213010d389e3f287f10fd60e8c913875b0122220411d8e2728ce216c2c586290bd6179c7c54e27a44e1d6c4248d531a16235c3e3852f0c512cce3f287eb0746489c3ad946710b6402c2c593bf0c52084c2f685eb1665388e3609196946f20fc2e688aa90471d6c711935910d61fac3df8e2326b2480c4358e0f185231bc3f5915b107631743ed8a9d03c20b9c45985c713f237bc63882270476004c72e8c031c4e37bc43587eb22b62a7420b934517aa067c8758237107648e442082e713f2078445985c70476004c72e87851806089c7078c2918ba1f6c5f6875b01721ef4274882319e24a344938c53146e29b45dd865f210230e483f933d0c5128de614842b0902071c7cf826d0e7a2824022804d0c96496c51b4e2797da0b9c05c942b286212549a28bbb0856197c7cf8c9f993e23ea411c75b23f6208c7134e5da4ba113424a4e27a3f247ea711c75b1236388c43587eb107a207c40e88ab168615ec6a7894524b21e146aa4e2398de2b8c55e4df583c61a0c73a4def847a36fe3f58d549b77480c48d91e69b3b10643e24d8d8d0a34426bfcc350d82313a43bc87710ea004a6b6c73f0e7a173c3444d5b8df231425b7cb63092516563ad887512423b145b785ad0b2a4a2c6784d578a063e026aac75b1aad32ce48a8917188e02c461d4c7d97f6303c5f2908717652e5e5fa82f517bd2e3e467919295ef19846b4870f0e7a06dc7634ac385b24d52010c68300960082560c0fb225e3a1c80c4abb9242246c80e4ab381c619e497d4aab89fa3ce2553c915122e305c0588c0a8b3f1194233859f00252a8e3c2882691bb427c6fa823d0e4a33bc0e183710a16237254fc92101622a7c40f881d241a01c48fd4a9f924202c4422884723f648344134a95806e00e459f8b3094db0ebc6ad49ed93da25e4517c16104e528868a78f2b136b37bc0094413923e2aac69286ed082624fa368c7551086246c49d878d0b121b424a0cfff15c61f141f4891b1d563b4451089ff1b3e27dc64e89fd199e03344da8bf1180a2f6c4a090871b3a23fa4dac5fb1236131c744865b136a1af430a87c90fb21a4c697930e9443425c6a48bd8928317ec3e489b50fde03bc4a049b5898e3a2432d86bd0c2a24ec4628e98928330745ed8c210bae245c47593868fff119c00947c5923624fc3768cb284af246c41e86930dd61bb436b893d1a9e0a8414d84b504ae20048e64257913e095a25ac821162e22c425a85c70ad51c0e3498d4f123620f449e829b0dae21b47b7854b923628a440f88210dd639ba207cc3d181a26d45fc4379a69a3cba0a6c58b0c41052e04884708187103c48f893f060232cc0d08af28087039456f403d8ec60a0440f403390763c22017c44922060dd200fc7e515ed004e00f8e8d00c640fc2a58063207e005400b8013003e3a344a08015002e004c0178729158500be06192b1002e005400980b1145e00bc3608ab30d7a28a400f80c32562005400b8013016228bc01786c115663a34031903f12e220f463e402f803e3a3400b8013002a030c958803315822a5455d8f7707d600bc031903f070e466472e85930bf6053401e896d12e22acc63e83792226431c8098a4f01822a8c1ce9127262d00ce0a580c3256202c451785d700c640fc00f8e8d029a005400b8013008629b4019834307021c0c54a8469122e0bd44b6897115664a0c63e8919218e13e43d8904315460fac80987c5153e41b455788fb0f921f6c63d8aa68f8b25b455980b9109a4dbc3fb86eb1ada1d14368470380c640fc00f8e8d0a96030c958801f1d1a018c81f8017002a004c4a0886d0162249441e8e4f1b7e35fc1e492408297030c9588063207e007c7468017002a004c37a814b156624644b8924686f3) (ReplayFast.packedGroup 6 0x4c3358e2711ae234c119890304ba4f6214bcd2f216e372433585f30be2200484f8647052e046285dd39b182942de3358e9083cb07947bbc1b9245526ce46b88d313651cde39b8bba83cb48ac7bb81e4a107301c5d38c050cb6420a84fc5110b4a023c9a4509b8e8e434a841cc07174e2f048418c0aa0fb220c44280129c37389c3f78e1b19e941ce8928ab091e71d644794d599ab2426c5e050638386191a694c2371a51417e3fd8d2ea087305c4728c089d2f095c33b8e971205051648c8144a07f0bbc51650358dd62d8a100cce90401383698e8e0ca05f10b475850278d7a47d280ec66b1a85403e62585d7186116de29785b6a017311c2ee8c5299731af46ff44b5901622c2150c29b054212d24e7ccb90dce273c97d4ff1987a103c2ee8c488fff10f489741459ede0cc40a287fe99cb1d7467240bf817e021a7f3cbd7233e2fca7e9c957038e284a7e4c45909293f0e5fd8bf11c0a2fca7c6cc0305de2f527c5d13b18713e2616782c111593e06956852e9eef48ac037819d23913dce22c80128b3317bc2cc4f718546353a7b3c2df08ae125a670c45919c2004a7b0c91909f13d7e6a7841b23a93ce64a284830d593cbe16f929e8643269c53a8a471a0a0c8430a4ecb9062453c76542c588aa246468f914f12ae1c4c162801287f3078c341874283df1d3c53081ef0f550fde01583f707f20cb278ac91b249d36b63c78795119a1d5c6d689429db30ea49f94ecd88322512765c7130025349689291491d9a004a1b0c753075608848f0826d054608841b044218ff63662182c303060a021a20fcecb083e10846928d3c9d9724647544d3d9a9e28a2296c52d25e114d638985348f3f1d543cf45438ff644047b487910a86013246dc91b0eaa210c68e893b034601cc152814720c514d638a8012861f0c3c04343bf8a1e25441df42dda2ca28b2084c23d0fd63c1494a81c321fe4b2c950875f065e045408482dd12a2013446d822504d10b7611e87eb065e492400982dd279234f429a82e9115d3b1e1ce92e89d3b00743af8fc29d33208c63242bf915622b42e38b0b057e20820ddc89f0e8606ec39c480b90de21c4009414b811e052a348c963181512fe4bc84bf133d198e41d8a9d107a20a442e880b10e2203c437886b1132227444d880d10da004c0df81b91d323a7498086911d8e198c2358af107ca091c76c46638372071c0e184990cc60ec463646638856316c6318beb17a60ddc1d78bb905da1f347658d7d26f60d5407982270cc6333c55a88fb0c9646a2331c7cd16ba2e640bf8d0320e2081461b82670bce013433186429d97318c62d87cd140a28245068a7719ae2ae49218f1f1c3223ec25c84e9184e192c2a34ec79d3e35bc2354e9f86020f92348c86d107a2a74420887110de004c74c8e9d0372071c44d889d11321a4474f8ec708d635bc601846b06ee2f541d78bbb1e5246a490c8f870c9630e48408c529d8f20f441d880b10e2203c4358899113a21b44378013037e06e44068e991d3a3a7c2268af107ca091c180830f05d23b1c0434e9f89323b2a348c86d10d620f454e883b10162034438886f00263a6474e9301037e227444c880f1d3e1a442358af107ca091c1808ed9861e0ba40438ec71d9724049014ec7a40623fc486c3b504ce013429c854309991a4648681b9038e06fc44e885d0856113424c8ec7234a3b2c76c8ac5157e34dc6a5894f12be3c543a389b10ba61aec1d88bd1189e1a449884f158762316276cc90d113620a44af83b117a20fcc49a8ed18d7a3ca2765c95f07622ffa763c1b91add3ac617a90f91f3d3a7e0dc889d288212644af83b118c13a76229915524053a660dc81c71d1b43ac8c04e87919e234c737c81f0b5e2092724c81f104e16042b54e278be617c40434dbb838e004a3c1c92908b61e0a6dcc0e1034618926d8d1f51e2a1f12696cba901862fc448b82f519da298437c8a051852421c48c8a21180933e64758cf89a171fec368453f94ee361c29f4cdb88c611840094cc19106004a63fc6770de2189481780db81b6021a599c09f18fe021a593c5f51b712bc64948285164d2bbe3a68fd29563116422b8012954717b42f5808711a6136c76c44ff89fe257626785468f8f470463647c3976a195c62047bb8e2236c23dac75f04823e343df47b38eba142c320870d0c8a4d5432047a1a28e310c5db865518491bc690c92ae869f039412dc6e90c49090e378918704b609643d088d30be217cc0438c830fd2090c46b88cf1b760d3c9ac424384b2096c8c386f111a617c42f980871906233c387824319b51e862f985f1010e233c46987a119b61ecc64182439efa090c3da8119038625723d9c5f30be2021c4698c830be6235c46787e918ce31bc9ac896918260d3e20c834f127a4afc7b08d4e8f4317cc2f888d30e1a1c4457780128de309643f8864b04b6461c3208645038a1d6c257c2d9095d142646b8f7286671d6c43e8aa31ef9096e8c3850504b3403c5db8c350cb630920eecae10d8234b206fc1c522dd0366226801280af0e8c20c80d910922b7c42581dd01be3dc41a0934b06020c14043849909260b6c12d82592296015a14cd2e70f8e02241a4424980e60b84a1840d98746036420c83a30492489c5788d4f069d092602092bf212903661828d0b01b22b7a101cbbb07062fb20d2c5f70bea))) (q (q (ReplayFast.packedGroup 6 0x152e0588b471802242c1508bfd24162efc5f7854b10862fe4675897117fe13bc5d28e9712822fca2a5c7c5016234f414d863d0a950a86058883d10da1a4c3768d4f0dd60a843e249c98fc24c1c3c6892713911c8e7138d73049608e478647218e421c8c9084dab85ce173c4018daa9bd3350c6d64d479b4e21345b18fed1a87251410f8d4e99f330044b78bfc99db1f9428b8ca89183230446288c90c0d33ae10d9149199314d44ac4c999a5e2fd412b8c01068602c45fb88ff0cee1a145f98ba51dc62efc8d28dea8f3724643cd87eb10e637641bc8fd30e1e14d469283491dba1d7419785cf12a1323623a8ff3240225a463fc25717f912fe80d87770eea082425f4b4f8eba1d7c9d54b2f97060452592c0ed11b12c6e9438612849b23b412643a1804a0e82431c0ff10c51e2e329878a959723ac8b94aa18e8e3262538c8ed19d90eb631683ac805b19740164a1d816229c24dac0ed18fd23ce17690e4866721f41994885803a23ca3ffc2f50ffd00be1a1802e908f17bc89f482f861228723e5c7cb105d1ece38593c48be317c43d947838dce42122f6c7cb19f1020e05880828bd70c1c3c1430b95420372076c5eb0615037618480ec810f0374043416b82d6021a0b8c171010d045608a808681af035c04340d581aa021a0bbc177010d02ce0598086861717b404340af815e021a076c30b010d006e00d80ec82f7006c0bd4019803205ea08cc0190231046e00c811a82430064090429784664b3414b839b11ba379a422d2bb18151ed64b88c3288034d6413dd1491635097607086e909b618aa0eac6fb01fe3efa033c83b10863bb407581d50d56417c3fd8845274e46b4200892111fe2884181833f0d024304215934d2106174412e8bd3186e31145f58067177109764b7825d04f5100697e8f17072632341d889fb03c21ac420087b51bd110066388543085610049c847b5a2b21b043da8961179e2ed473c8be68f6b2f545f68c2917761fb42798a4700fa3bda358cc4d18a2258462946ab8ff635820c8c19b03222bc22fbc4ef176916666a183928a873c5c6288beb186e4dec5dc8c45141603ec32886f9199111ae5978c7088cf302c2eb8c0688bf2484795895512b2220c22c8062875b4bf481493c70c66388407d8ba8843724848a48467136907563aa821b05fe075219fc9210606118c23089b4860724844ac8957058f221429a4241969e32f4043421b8eaa4cb20fec6550f6107561d582210a861a147b441c9a5b230c20b6ccfd08bd05267748d471801047632186490cd21442075c843107602c49ac8015908e3e1c4938eed0eaa005400c801b0bee05b435a93cf18fe1c1438580ef0fc201ac6754015908e3e1c4938755002a021c2fa809f0ad2447463f80ef0fc20b1c64b40159df602c4776884501d60054181821b221e0eb41d3839508d6047407780e51c2d047610d8303124e1d5446c87e10f6a16642f486ab20f2047422f81d5039103ae4238f871df6249c77688450eaa43140b48e1701de1f840fe88d90d6238d443f928d029100564238f871dda1d5407585e90bde03bc3f086ab2606159c406833f15963f04120868103e600546a881d516491aae493870b0e0e1aac71ace350502325a075c8471f0e249c77686b90d6a4f3c8fc880d0e0a004c12080ef1d6a03ac70b4241803a090475b40eb9dda06644238f87279e211441d80eb20b219dc9724efb9f6a3bec0fb4fb58162210c41d93589e372b6491b8cf69df73bb40b78927108e17a491f86b90ad20c3e6c5830d861a0c3a73ec1e30d061cea22fc45f0025373633489aa969738fc47d42c186da0b0458dc9211d952b0e2c6849309220674151807286671d6c58d833292f70bb442c47b78e7a1d0c38985d08cdf31a44879215016231322a2c9291cf910468378410884b17742a2441180ca2c7c40e43a18d2e1a540c1849f19450d4648f882d0822132c6a9893a8217042c9504299923e3aaa052c0b918ce31ac47188e511ce317c6208be7014a08ce1d081110466235c4bd8e2684670e843398fd51902143414c81c7046623547e6429996963bea119c673190214347ea81c71f9a33bc184830b0531029663588e717ce239462088e318be19bc05c8c67014a0d4411990e10ea61f842128117251d109640b814905b20dac212435198d6239c5f388e5188202e41578c66814b31ac4728c410172319c33580a518d6239c5f388e51882238c62f866f0172319c6e6823321c2190432287530fc22b0a052cc6b11ce2f9c4718c5f0172319c78d8fb506a21edc0524fb59e3631ac7da90e18172319c63588e5188219bc11988e717ce238c6f38c5e9f6b238c62f80b91a76319a78dcc6b11ca310405c866b18cd3bee973863f1df534960e388168cdf02e46338d2518d62394620866f1e3534967da8c5f11d234946204fb58172319c34080b91f6a319a78dc0b918ce239c78d8be69a4b02e4633900918be23ac5f389211a49153674e854ca18f21dc19747bf8fde0e7c3df50c19ab22e8c5de838517b142de13582691d3a0b8c11243b7876a0eda6f3c7ef073e49dc78e8de7009a1efe8608ded053e0892127c7bf049e22ca84fc39f076d33d62858b5e8c770ed449b45f388c6004a14bc3b11c4e33d431d83b6846719ac701823284bb31346118bb5179e2ff432d9080846734bc14b870d0e22) (ReplayFast.packedGroup 6 0x192c058892100ce1d5451091e91d4214d46fb8f6b06ba432c83d86351dee1f4c5ab8b65122e2bbc695886315162834976842121810d764908303018a1d5403391e90a6a3dac3358677067e1a14510805508561a0452e8a0d024a17dc5d38421149225bc9bd4125a10e26442108bc0818b19ac19f8055128e19dc71686810d0a031460f8c5517c62ec42798ef714ba2834490908714423032062c66b25fa0cfc02a89470cee38b434086850c9602c40628257024a1d1c4488d8715f20d745ee8be117d6131c711435d8c9619ac33b86850d020314092874725fa251c71690e506b92be660e8bdb122e48c2448c9471c5a2242092c9471c5a02c46108c311766131c092889194aa0d767b586f507590316335833f128e19dc71686810d0a192c05880c5184230c45d984c7024a281452a8c7d075a1bd422f41259862361c8cb90f10d7a07248fa8bcc818b02c433586850d0219dc4a38e2d067e015487092fd0c9646743a390f3075a1bd409282f5018a29dc5308d6712162d1c48b8955170a3074616885d2441031619f80550162192c33586770d0a1a044a38e2d25fa43848ce90f3024a0bd41d686f50e8e0c0c2158a05146a2a0c9038d3311222be460c8c1d1752245c37d80fb132228b416e835d1786367c27a8d2d1922031499048919b464942092c74717ba2f6c5f08ba3098e13cc48b8635204e28d454185210a4e494409288911efd409e263874714ee361c5308e93232e46948138beaa1e71d1c33592fd0cee1a043258a5514b229dc4f18cd721ca2f745ed84c709e6494429088910ee9439652e8a0d14aa0cfc02a89470cd619dc716868501620bd4530890b122e28845d790871815438697e920918be2f9c865874705ea50da865d3cb1881431660e8bc3183242045d450b7a37a3b7284acbaf019a30b2555cbeb17462f845ee90811b322ef2533d2c9073e08f485b45f38be6256212fc25f26a518ce2ee86fb01f218ca0efc4fd0a02012c3258aab02a2054c06a81d90426299c0ef495d89fa257268cc70d1a31420e38890caa0f3162440442bd8f560af43d3505981ae054280dc2e70b9e47627f9d2191f392bfe05c85dd0ca62bfa575c5c726cd0d961d182e708aa2bac74a82ff1c263b741b681db06c93f9e47582ed13d235227e6c9251dbe3f2629a89549147076c45185cd1cb93f0e38a8fa09deb1fac8bd82e71f6a1d7477a451d91ca1472554c6c115513f0616180129f6b1fac11e832e9f5b1b947674fa188b2498a641c70d0e2212be43b801305be22b2085c50d0c8a1904087810b095d14364698c831c4d00fe285850d007d22be43b88ae9ef31a0c8744f3d88a2114c0094efb85fe4d82774d293092612440f082e500e53b7629a895a9d6f198428686409d6b076c7e4457385c6476225fc91b1941017602e85790ae612fca094c818cda32026b5c8651ad539de3f5915a9ccf078c5364dfb906a2682689c96d17dd34469668de699cf0e7c46e4bbf8fc234ba1afc7ef19ce2efc7d6830905fe01343df405586be2fbc6468055180533e633b8d1080ab4df402a4ceb8dce47d263fc1c302352fee7a4808697e719fc3bf4bbf861629aa5d2c6151cee04d2552c1e103790d7e6e5805580aa401463f8bef06be3234552435f89de015482f8c7f17de2f5c5d2837f17e20d7c5f9865b009a2fec47580ef17ee175c02a8bf525e613cc31a8a5514ba344c69f89cb141a2efc8cf8991019a11dc0074c99840a1e7a63fcf2300a92a9660186ab84360c0a1afc6ab00a9039e9ad93150a6e1d5c043405580aa37ec1af8bd7154a2fbc07388011931039e5528bef00aa31fc0738cf898ff01541af8d0f17e22a945f78bd709de2e941bf8bfb11d602c45fb8bf525e6177427986550c6a296452e8cd7141a399c42e892112ae10ac89793651d912a968c4805492a7246474b484b923233aa1afc05518060d7c12b8ff30e4319dc7b6435f9806513c4258c0080ab01545eb872101de2fdc5fd895307360d7c6018bf317f22fc45528dc717e9254e3908eb480ab0154077872118063e845fd8bf7174a300c5f98c8d17de254ca278ae31801254e1a188e30bae2fe43a3825718021b0463f89530c963db263fd10b074e2fd40348aa517e1254e5df91a5019a269c523861280ab03bc3908c0317e62fec02a88488e433ffc0778bf717e62fe45fd8bf10e42254c63f8c01123213bc5d28eb70d7a24ec675909512822efa75bc91917e6131c2eb8e050c2220a4528893d13020fa448c8ceb226a3f9a63fcbf30bae2fe48d186c11f85254e5f8864b0cb63de45d2472197f21c843258ebc8e4303bc5fb8bf304ae3004360895317e2131c2eb8bfb1c0a18444148a4700fa28ac7b5892110da1bd44ab869521ee154c9b5872080ab2fdc5fc83b318063cf45f88aa500aa2fd2552c6f90e8e1f3c5838aa50d82217c63f8c009d6b212460147a391d6231c3d183589c6b082446090ce9ae7173c6b94deb83c60e6424b4d7390063b722a5c54b12a730040a480b1168d152e485854b1096300c675920b177e254c5ff893b0dd61b9c46d8bf317f225042778ba492a7242c4258c0315c60a845fe897117dd212e5718849991a2fba2a5cae317de242c2a58ceb191a300a2a5cbef1096353c41e8bfd10922b7c485896912e2300c5ff83030f8a152c1bc895303361cf439f86810ba1)) (q (ReplayFast.packedGroup 6 0x1e403b807500a6013c02882ef01522e744b1896116ea2e4414b8fd911c629843a38b89106e1fcc81d8a911a5e24245b68fbb1cf22e0214bcd7701522e744b08b9112c62dd469f8d870fce24245b28af921ce2db414b8b809b2b34fc6ca4d779a7e1b045c28d77172a36562fd80ef1b2a18ec5b24d958bf603bc1f982ef15f2425c5b68b751e460d7e3ad835e9aef1b046b8c95f2241359e3b590a29ab3361c308895f0bae448260fc4db0cea189c31588d30d7a307c3c94d2d8aee15d449a4cd585be078ca17849721d61c9a5c3c2ff22b9079636980b103ca2fb466a80ef03ee1fbc60188ff1ab22eec6968b8718e230e44fd866b1a62248c6238c8917a934b60588d2d1f21356631d80ee9a5b02c40f28bed0d7a200436980ef25b623fc34280b117aa095c63881f718060fcc7c6880111fe2eec1bd866b1d7108c6267877f0c4d079611887ef03c934461cf893701dd339ea24801299ab03ac3aa9307043e3e1a666c7eb02e50fc61f8827283171d2c17d89a6830f061c0c58138999300743b185ae85ab0a940cf807281f3302407c82d49823485c0fb8148825731145dc8651025643c25dacbb518222f9c8438c409967172426c85509447288c7734c2192520c3446c430f89aa0c3a09ec13d202d307e4148934979b076c72e4881897224a43b28c290506353442e888125a631925e3c1bf003109061808241050a2c5c57845af903e20942d7856a975b02a47d5921706a2152a07cc6f91815003600680ee81eb03e407a8c8e96af196c5ab4ba1810e0cea5c9c5e70cca3b3c83c862696af03347bf4b339a6244e238ed0a12031050e33b89030dce247c38e882d1d2e18ac0a192588ccf29dc6c386670ef12c062ee837b05da04922a2c927060e33342a245eb81c218aa2a2c5e9124e15148288b3302ee17ac35c8f9700264cec5c94af987e63522572cce71a212aae47787cd1d31292652482530d6a1ae42d68012949305d466a4a2191ae18824d9c7f11bd9254e08890831fae3c4c386801291db41146644891a0ce218e496830284670c4c4a3904311ce2f6411993a71366379a3fcc4f30caa3e4a391c4f3180917ce29a85f2876725c45e7435d9b7a435a062c5e709de19ac06291bf0c8a1c446e48379243a3eb2062c66b1b8a179c27780a907660d7480e908323d603147c090fa8767179c335909086bb3714277835d0fde462a1aec66b1b8a0d7427787ef01590d76335835c86f3179c33591bf0c8a1c4490e940d09c2189a19fc82f0e450c0e0548392858f067c1ee41e58da603ba062c6e7072502a605481e514e6031448183b311fe1fe469d8d71067e0c0c49080670eaa0de48f482c683cb160c0f246878e1e1904343922a8b07248451041e58152031447f87f91a7635c419f83030d5624840338755269a47a429a81e489e301cc90c87390b061882054c92101510b1e29a84f1002502a605482c71ffe02a4062895905a23dac66084f1811e3dda22fc2d126ed02a6062835d015107f62ee812481534df405481fd187e107e387915e83fb4df4054841f181e3ffc61086ab17ca02c462580c511fe118402a85dd100213bc4488bb30dea07f220fc0c51c0502a606289030762031447f80a910022f047ff8bc30d562ef40588bc908c2015406284ef1742224437a870f178e17740fe40a988be3ffc06288ff0d56218c9be84610162200427788910dea1c3c0548f1712a6107c6208c0912de311220fc5dd18a231344b78c0a81534bf43a38055016243840548bdb17c22e8c5ef841f0caa494a054c74711da03144818377016210b40548c1b183a2ea420f812481531d1c062890306ee292427884f309da32cc5c08b01136229848178a17140a02a2524c3eb0e8e03144818377149232cc5d68a611fce25bc5028f4512a63112524c42d0162292448b81fd175d29260928e85284e25bc4a98bb891db2a9c6028bd9174e23ac5168a5b22a63022448c95b269a0792431c4610d564692230c9251c9e255423085348fa72554853853488bf117c181471f83b6004a22fc71f08ae14d422f471f8d561c7c0628ebc8287050c930471f867e0c0c9b48c5b12320de406280b109de3ffc4a981e51e761bd43878ff0883f245c19f854a86bb0eac48140c5a6fa0312092c8ed1b29031619f8055128e19ac33b8e2d0d021a1432580b1018a306c61d8c2b175a30fc65986ab25fa2f7c0928bc706f642040668c45050e0d746d242878e8e131c6d0903e824b19ac062833f0d562e5c97e8055196630fc33b8c2b016230ec3408c1b128e38b40928c451232095c20f9135188236946bb8829213504965cb92fd00aa32cc61f864b0d8221642108da4818b1aac19f8055060610ac4a3866b0cee38b434086850c9602c497e80c5050e27145028a55075a0d7438f82f508423c8c6ac937b18fa3d140928ae5168e43145b28baf0dee1b04976874d09763dd238fc0b108421fec79190c115550d76340867712322922143c0c5060619dc34082871242019c3aa8a2123d22f6429a8f6b17ce25bc5248bea850f0cfc02a82f506ba031403389210d0a2ecc33b8c311a7e361c19f868108421fec524871f050e2f321aec0c5067e015433b86810d0a192c058892106ba28845d48c0506fe108452490c5184d0d76279833f00aa0bd46c380c50cd64bf4181842b128e19dc71686810d0a) (ReplayFast.packedGroup 6 0x16dc49683130dea14d422b887b05be22cc3e48dd30e8612549118f670c9619e433a92d100e60ddc58188fb155a01f4314878722920eb481489058e8e30f243dc53508ae161c453872b0e5e21ea450cc0f0e8e20ec606487ba44601cc58186250b6f4994076448992220bbc0f28863017229843a28f6b204614d2234c0130b8e1ce433c873f210a11a49dd8f2909120c9c23d88b3018218a4837858b0b6d218e17780611ba20fcc4888829126a21b435e80b11afe1e4c43188a110f61c548af48a198c24c34530883b0e8e316243dc87b0e264a9a43dd0230025218e3a288cd14c21f4c97a47938e1e25547cd86611ad2179c84288cd247a190431081c30b8e229440b897e8c3719b45c743e390f614d430d887900261e3c1f1879290631f9c2ee8c088fdb2d6458a8c8e8fcf313c4b68c0a8e6725b459c472192da310a0f2c0b100c20fcc1778297124221b476981e5189e310c60985dd0fa6018450a891105de4bd45f48a61085a1d149398fb683cb24844368ed31222285405880b912da302c60485dd14c21d140f2881e852f248414b461b919a25621f1c1db07c602c4450889f1d6a1cfc3a0861b26bd18ee41d8f4087371fdc8ad427387321154690883112b6234443c928884671fdc173839704d907961378eaf07810186054806080d30a4c9678d6680c30794030823300d22444177867718ba23fc40088050fde03146328efd20163e8a0f2c061046601a46e8891107e607940548c5d18a630e4360893510563af463541e584e601861198069016201843f781e511fe30e433586810d0a0d7c62389231a71079603480610fde079469f83f305de17a433b890480c308cc03480b118ba079453b8c6501de1d1c2f486770c42018447f423380d20e6c05882331a7e0fcc177867701de30e431d8dcb25850e6e119827380d202a413942d985b23492139cd8718a619dc335868518721b043f6423391fe07243f9886283930ec47b440698392462403441c990c601a44b181c904663b54606423380d233e44b181c9181e238c69f891107e60bbc3a38a610cee0c4c4008ff922aa37148608c09064e1774060908f181507263908068827740f403d816480d304ec3998068827701a44b18c0701de34fc1f982ef10c638f46c683771c162e9a034c9631ba224441f9892d027601a423388451816301c49a886303920e6c3a98c0c8393258c57a8b39046609ca034c3b10276251c0e483f31a2a01a44b08e3d128e374448883f3186635645888b55014a1b04139893480d330bc0348f32839334fc49681c912121f9c35841c987e60bbc84a832706ee24da09dc9631a7e07245868c2d1892302c09d8baf15f24e9c5f0413b92121fcc09d4b0d8392258c69f8b0d180e30bc6d487f320762f744848bab06f62c82586c963128e34fc6c386c10bae25845868f2d0e8a0e6c43185f715f2439c5f3901d22b10e6e1f985d70d82326460680699a7e0c4c5d88be3073601a428a4bb19a923fe45d84c999ba20fcc4888935105234fc6c387f30f1a1e3c25c82050c223a943258377120d2c364a388e3014a4c0462a903b181d07264b189471ba224441f9892d19322c346188b51189607248078c0f126a09cc77e901d260109ce419883503d6285469f891107e60bbc79690cf0e921dac76d8273205a476a64cc96312220bbc4b088e30e8e298478b84671ab232646264d599e2e175c6198c998cd63db2482c9050c4a0ddc7934add9866425c2fb41eb83d62e5456e8b75151f258c5474b219932342256ec1eb172a3c840f58b9517222a464b08a8f81522e720f5cd3f07e60bbc0f580c1064e0e1c5ba895f12d62e743b48b908b2b27bc1394297a29e202c13bcf2b1f9107ae029804f00ee01e4028807503d632ac05c829716fa374448883f305de09dc414893512be25b44b586bd173a44845ba8b9120fe2e042ee8a610e8a1d1c5c685950fd63f0c40b8f2484ef2a3c5c28053009e01dc03c805100ea07ac65580b9052e2df448882ef152229842e985dd1702198483f86270b1225b44b5895f16ea2e445ce901b04ee1382548c747171a257c4b6896b173a2dd45c8887d1ced2a3e3458d7083d707ac6b84a2f8eaa4c1a0f5c1eb12d62e420f5c1eb12da2dd20f5c1eb0bba2e0414b8b7d0cc2174c69f83f305de28bc54780c120fe189c90c84db05ca257c5ce8d690e1e2bac69080bd23323e844bf4a8f8cc2174c19391f306fa2d944a98b6c945f1984428847b243207844af873d0e1e2e720f5c29716fa02e469f8dd112220fcc1778a610e8a07ac49a895f12da25ac35e8b9d16ea2e443b48d09064e08140608c1f20fe20ec5bc8b810ca61e3c7f687c911f6359490341eb905202e448882ef14c21d94590807900ee01d40298add009e014450a8d3f07e625b44af896b16ea2e745c887691a1208140f58fed1fb22bbc41b8a8d13d628bc4bb476986fa0e245b68b6505ce11546f542979ba224441f982ef1aee24d414b8b950172257c4b591210bae29843b48b8915222e2405c85d714c22e44590807900ee01d40298add009e01446c387f50fbe2de47ec865915de1d3c815883712fa2a3a3b4c0b91a7e1da447c8fa895230a5c5ca80b912220bbc6e88d7712be44842eb8a610e8a0fcc49a88291a7e1e3c3c6820509723a9447c8d58852f36545c285d71ba235dc1f98911126a)))) (q (q (q (ReplayFast.packedGroup 6 0x29b417383af0fee09945078349034e27345ac8977027605920accb5902fe05640ad847b12ee313c3ca849b09be1b4c8194185942a01844318c6703c629b4215931102ae0ebc173942f106200fc10284891ba224441f9892d05de0c4c1dc84af04aa05fc0c2815b084e24d462782a90ed633344938a61141e0994456836b1e7a0d2422f886b253a071c445862f16fd12be50a842b1f6e09bc9888061106200fc102886318ce1224173891105de02ac0b08a61189e1d146f98747199a1a9c7848c6104ca249c1a482a9046e06943d94255806600fc50a806110c6319c0f18a6d08563edc14681e9262220c4102848916b207ac6e88d8712220fcc17783b9095e09540d381c700d224d435e873d1f3a192c1b58f8f186901a6419806886d719e43368eba84ab078c53682cd075e081424482e716b20d242398a0f1cfe0dac666825512ea054c74d8a610cf23c5a019c03f142a01844318c6703c629b42158fb7051a07a49888831040a122401381eb12220fcc17783b90182060c053803318b212bc166850f06d64a02287cc5916b2361c6fa929d0c9619e43368c350e12310c73285d50d92445c53044af80c20ebc418803f040a218c633848905ce2d640f58dd114ee24441f982ef21b609940e98c250f9233346308c4f12ea057c2878e4500d224d2019c0a7030603040f18a6d075e0b9c3fb8033141e0d2413240d39062018449680d326b112269b19335072e08f40e9413b95de3fac63040d380c2257c5db84af01a624b418983b909122fa41bd813a89130e5c244413b92be01845db8d3f07e60bbc19380cd217e2a6c5ac84af01a600fc01381eb142a374448892f717d23c0c21e8fb703d20a342ca89350276268436689df12fa1a3c107874914c104ee6e883f312220bbc0f58061007e034c257895f1a7e2edc54d90bf064e033461a92f7142a2fa4781843d1f6e07a41468595126a1af4060856d0d8a313c36389d113de04ea363c5e916b2009c4ef897d041e126c3b2921a8b2b0b9c5ac82051052456c80d804d04ce43340d3806910663d1c62c4069804e261c4d0806913a625f453085e302c912be4af87c9007e009c418806103d6285453b891107e60bbc5ac8ccd189e1fdc40187eb18b2309499a8c6104160824577874714c239147ee8edb0b29034e0308dd112220fcc2c880d312be12bc49a86c7199a313a363c06116b200fc01381eb142a24441f982ef0d8e1b1428783c326320a347de450f80c22d6401f883112220bbc34781610fee1fac62c933518c2082c9fc44af8b8e023c414880b051f0b9c45840d38b8e0b9c586403f9062018469f891107e624b4177831307723a941958377018221ec8068b03007e034c5db837b019a2fa461a82e70fee12247a08f4f0b8e214423d92191e51034e4188061201a078c01f82ef12220fcc69f8ea50656030443d8b0318de00941bb81eb142a0b9c3fb8a6d141e10ac79e8fb726224bdc0c180a7006614ec009403384de078c5368b591ba2361c0d381c70386501c94e8c250c9619e43368c35188617545308b130e8a07c4069897d0e9a12ec6308e651afe21ac01940d393a226840b2828f0d8224d201fc83100c20bbc48883f31a7e3a9419580c110f62c0c6378b59201a00941bb81eb142a361c53b8313077231644db92f717d23c0c1bd8183014e2edc17381e3092e331c01f81a7038e070ca03929d0c9619e43368c350e12310c2ea8e6514c2433c36087491f5d00fe5db81e305ce125ca178c590182004c1a482d121b6034c3a3803f18c24a743e087eb095e074c336850f003a0ba2069cbb721b6309462c80c1004a2c842fd867901a626e45c787c90eee39146fd4b8f84ca22b417490eb003a2c7c3154b21984a316461a87091a0a1dec3e48c94807f31643a38c610f821fac25781d3007e0aa40908224936f0bbc488806110620fcc69f8ea50656030443d8b03136e3162507c1e315f250ba4dbc83100c20bbc48883f31a7e3a9419580c110f62c0c496900d06ee0c4c1dc82e7136e2edc0668c35141e12242e38b0d90de22ca244c2e71e7a125c24481db2036004c02693c8941f29dc3e48ccd0fd6313c99a8c610e8e29843bc85d30bba12e496a8c42936f0184418900d10f60b9c1a182ef12220fcc69f8ea5065603045818b5908ea00941bb8a1514ee048c45081e3285e0e342158f3d141e28449888af9136e060c05387c91006034c8018d0518492c0e8068377062602e41c4895f268a2eec1738fdf1142078ca178f3d15f233343fb87eb201631747d18c6495f3171c7a088b31e9e3a32484c37d17b2399c9dd48a185ce37aa43dc83100c24b72431c83100c224b444693589063018449681e50b06419a20fc70f1bc6107a3c9c9210e4321f413b446984ee453c660441f924244948a7801283ff07fc76e41e5816201846e8891107e6079441489350d7a11a420f82970fce17743c3872110611e1e3c98661113648f2399c73316b1122624892d11ec9107e2348dd107e624440f28829126a1af4058894700c224b47168d7f0e1e25b44228d21083e21e438f9180883f251c234841f1c5911a6436841f12220794431896d1ba20fcc414893510da02c44968469108a248413b446992220bbc0f28863017229844b683b91ba20fcc414893510da1af469f8489114216dc3c38d2112b6116422a84688f0f) (ReplayFast.packedGroup 6 0x2e4427c8b98930f1ff49ad4975973e084c07640e381c62e7c10e92b2922303742678a2090c701e403b807500a6013c0288b6324ba01cc16a8b9916e20b8477f886304da384c4d9822715061ff45ce8fd91e0e32aa44bc6f5280d223e183925691030bfc20c931290f716545ba483195c62e62156cb8123ca23a427982ad14651ece5c0864d23c91dae26786208d8f19743738b7c8d8b18bc5c8896712be2dd45cc86a78dce2134779462f92d625c44b28b9916ea338c5ce459592da2e644b38971173a3d845c8451b81f604da287c83b20ae1d6c4358f09104215f48fd8cac89bf257c5ce44af92c200fa244cae316ea109e0548969007d0ee614d8d4e856f19dc313409b81360264216847e855725c44b28b750f262e720f4c97116ea10640f44255973a08ce4af8b98840f25945c841e992d62e620c2c097013a060e29481659aca23ea0acc6590ca649545be413b98a2147462240d38c5212e493640ab860a010a053c75b112d01a60ed87350969018e1d2942e80c30b84039403f9ffe018449c8061274e2fb43fd91ad177600fc47f866b188e03ec7808d0b18e230e4614837707560ec45ea8c1705da0fec28d4061807e30e449180610fde018c1bb83ab076a23fc1d8839f17aa2eec3358c1717da0bb462390f521dd018e49b806198ba00fc6148c6501de1f3c3a38f8b00c2311c3358ebd18d6240c01f8c3918520eac1da839f17aa2eec5ab8941105631c2030c03f01de3e2c6298c5d18ca1d1c61487cf124630e432684f311d2018c12b8ff910023b8c6388c11177601345ea86c100c243c471c8a47040a341c717826880c731944748c29007e30e432680ef1f16314c62e8c6b00c631c414c8db109de300c5ea8bbb1f56033414340638d8220ac8d3403f807e3afc5d686771852240c47f83ab0ff61fbc5ea8c5d018a319477e8747188e402c2798061876a0e7c5dd8db517d900fe01f8c5d002b00543698a2f042a087c4da403fa8be17a436986770eca41bc9e789271af6414c71b8063188e22044148fa7143900ce23d885127b9009e4188061201a20c4431803318d60b9c055806118de00fc0f58a1512220bbc189802706ee0e249a28bbb11423cf42158a0f1f6e4c4466681e9051a314c0b08158804f20c4431803318d60b9c0308c6f007e081469f8dd114ee24441f982ef064e03040c28c2900d231743fb8027177601340668267046630e45f680a7211e314c06993470c4a03ec2ee80ed111e08dc63240d38fee1ba40c140a7906200cc0348c5d1a7e0fcc1778327004e2eec0668c3910c631ac01f8205122229dc6e8806118de0614026823317da1fdc1738267044e30a405c8661188e03ec59f8a0d1572386474c40279062218c0198c6b00d231743fb83f3122229dc6e8803f040a01846378d3f05de0c9c0c28c2901820b9c055802703d628546c381e3075e399c507826508560d247db81c303d20a340a7820f0c9619e433689e1187238b458989a480d320c401983f3122229dc6e8803f040a0184637886318d634fc1778327030a30a409d80a701820b9c05580b903d6082c10487db02b201a45dd81e3075e399c507826508560d2479e822703862fb40a783550c96327a034c2ef122207ac0308831007e00cc4318c6b0156082469f83f3064e04ec053820b02b229dc6e8820518de061461487db05ce02e45b080270246033432f804d187223ec1368267155a0e5c1138c9d17da2cfc1aa80d301ee10e4623925500d219840b2893503b61c44103418581820b9c80d88031c1e20a4745893517761af40668c39183e19d462e862b20b612e443b924318c904ee69f83f305de0c9c06080ab1062218c0198c6b00c231bc01f820503d628546e88a7712220f0c98c842b04de07a415b828d1cce2eec85f80cd187204ec0ed8159030a406c7078c1f0cea20a443b8c5d126a319435e9243097218aa0c2c1e103b610ac7338bbb05ce009c1028c29009a197c1368267072e122c5f6843b01a6311c92a866102ca3174378847b0555059611380b916c21f6c47d8ab5155a335c64e8b3f01e20594632823704764adc32241659eb626120accc6f01722d840138a770f9233343fb88030fd6314c62e8185185104ee69f83271cce2eec0668c39217e03041738c6f01722d840138a77092e12541cb8bed02b2314c09d8c2902ca1f243fb87eb18ba0616632897515de3914651416582760b9c637820502ca034c623413ba03643ac09d41658cc2059480d90eb21d105961738bbb18de30a4026865f20fe1ba4875915b10ba059462e81838eaa2c8a0b2cc6f01722a8474c415985ce31bc66686d30276034c62387050cc21cf209dc67521d1034e5dd80fb0cae02e45b08027040a30a40268267044e2cfc5058a0d14b62ae486188fb12ee1f6c9d740ab9062218c0198c6b00c2285469f891107e60bbc80682e701560c9c718818317762d6c1e140ab9062218c0198c6b00c240341738c6f142a0c4c1bb8389268a2eec450842b1e7a4c44507815b199a314a019c83100c2403401f8027040a218c418806103d628546e88d8712220fcc49682ef06260ee4069895f18ce078c1738489075e29b4a17842b25a23edc98881e9051a00cc0c28c59041e1fdc4ee89e1141e09947458349038e05644d28d2d027602ac0b08c4f02ca30d4364861682cb1b4c7ce413b83c6)) (q (ReplayFast.packedGroup 6 0x78c6fa916f038a070c7f982e122e10b164b3895f12ca2dd45cc8dab172109764298b6284ab21b47074207840e2e72118c3af21b5081e4af8965173242f45c841eb82d601ca0f4c0e316da1da404b80990a3504de034849481c7038c5ba896712da25c45ce8b99028a2e42073c2ef144e28940d581eb064e2e6406092fa81c707a407380e316d21da404b809904622d9409b820711f62adc50f8139018203345be8aa309b619d4313420780ea01dc0288079009e014c0738231026e26dc7ec87fd072e26e41038b9105ce369c80d82551ec904de0f481371702039c1cb876916f201341198b8d047a1c9494b84e9172226e40c2423183d204dc5c080e70ed208c45bc8233171a1c943f284e90a2e061445089b9172108ce3b487d509e60612118c1e3072e1a0c3fe8df500963c64304810d196601cc0cf81a1258e004c2e18f991cf907a609b8b8101ce192c32b864f0ca62d945be8b7904ba2a8c3fe86090de104de03a807700a201e4027805301ce0e5c46e8fd904622e6412a81e9026e234473684de826f2e0c71380e316d21da404b809906de0db491a80f1022a045c11c8f0d16ca004c09b8507143e190455b86691c322de20f4c39704aa07a4119425581ce115479e8b9d12ca2e443fb82e70c7508c67f280e6840f039c4dc87d517222de4426901a81cf038c5b4876900f201dc03a8053009e014465580e7060e2dc40f4820711f62abc0138830840f1f6c3e68b7906162e320f4c0e311ae0374118864b03d20da46fa8b790ca619645c0895316f907a607188d701ba08c4325830903d2081c5c042318c962d9432e865f16fa2de42678b530461081e1cb811113ca11f47898f0c83d3192c06e88d7072e038c5b486570c9e194c5b28b7d16f2078c450804b099e244478c8b9116a6486437288632671039e1cb80e703d2081c5c882331702195c5b281e3058908ce91a836f06da2e0c5b2811704723c3432e933f16f9081e325839711422d9432e865f0cae2df45bc8b811006173c4ae8b2f06dd07a607384551e7a2e744b28b910b8e257c5cc81e90e1a16d45c08e0f0ca62de20f4c64b23ba1ce43638b6481cf0144029807500ee01e40278cab0ed2039c47d8d3513721f6c5c68b9116f208f465492491e79039e028805300ea01dc03c804f1956039c5ce80e316d21da404b8099155e2ad45568ab713c601f450f81e908923cf45b880271732081c5c688f101e204dc5b2811103c62e0480c8b850dae247438385410e7e4fd42d485a51ca9081e0718b6908922dc40138b99072e02e43cb87cd0e8e3cb44b285d317220b9c1038853196a2d8c7aa42079e7a171c1738453203622c43568b79240e33bc2c986410cc22df20f4cab7143e08cc0718b690ed2081c1cb8097013222845768b6516c604e409b85cd10a60334078902116fa4e4c65040e7872e038c5b4876900f201dc03a8053009e014422a91850a6a39447828d1f16e23f645cc8027155e34d2071c391136a038c17f839100f201dc03a8053009e01440738b7d04aa1194655859316f219a40f48117067e1c342cac501231e19041098e268b271da404b809d098e1f6c44488fa88cb09540738b6501c60bfc1c88769012e01e403b807500a6026402780510442237498a8e2b0a12463c81c8fd9018208e478681390c86287c3348ab716f21f5447d425581ce0bfc1c889c704aa2e241108987231e23342c98239136509565b280e30ed2025c04c81e901e204dc50f8ab711f616543eb8b7504aa2e420f4cb6501c60bfc1c88769012e01e403b807500a6026402780511de23f6469a8ab7143e04e4060833b03d22e4412a887a81cf2d9407182ff07221da404b807900ee01d40298099009e014423289c70cea039c655859f1de23f6469a87cd0e8e2abc55b8a77143e04e4060833d040a084c3bc80ed0ecd167e028805300ea01dc03c804f01ce32ac2328b8101c61da404b809901e2167c09b8fd9143e2adc69a40e787221ff4073459f81e219d417f8391012e026411e8cf30fe2167c87f8b9d169e1c748478b84938f2d940718769012e01e403b807500a60264027805116f2271c6798ef1038603c48f7811b026e4eac50f9315156e32ac50ec7db11f5271e5bc80e30ed2025c03c807700ea014c04c804f00a23f643ea92071476278c4e58ab5027234d40609315171111960718769012e01e403b807500a60264027809d00a219842f39083067e1c3468c80bd0c863adc5bc84e901e23f643ea8529138e04da071c64b01c62d9432e865f0cae2df45bc8b8124aa420c68c833f802646842328f3d173a259c5ba40e385fe0cfc5c0864f16fa25d4071433f87220cfa3b4c3770ed22db41be838307022da45b28b7503c628741738e6700c64a4c20c8b9909be28862e68f6708b214d4009873f0b1a4d9a50ecb9112d636745cc47698ed22d941c4838b16d22dd412a820704f62e7212ac365110209524efc8750115274e0ed880a93a31fdc6d3488185ce220420c821d1c8e353c0f08cb51d99273622a91851db926e63ee87d70fa22de45c48b8d136f0c2c676476986ee26d45b4838716ea078c1628b9105ce399ca1787691e7a2e742e3895f17322d8c4298f5f1e721cfa4dac59516ea078c4da8b91058b25944b58b9d17320b1470949b58b2a2dd46b78365083209524d9c59516ea3b2c5ce896512be) (ReplayFast.packedGroup 6 0x18e437a86f916c206145aa89711672078c1d781c51fe60b847094183830607963cb88ef02e62d242ee87c911d200e401a8037007641ec7398a590e8e278c66b8b4d0f5a1fdc3fe8b55167a224c29441858b9e1e0c8ee873316b9060e32987fd1679056647d8e3f20f504fe3f492b91b0623341618dd881cf152c5a3891718a1038e9ae8c1b0cb230aa04ec28504fa05c40b3855f00e5026641e891b01c6039c04c809d1279039e435883d1ced038e12b8c590fee1b4204cc257107a246c612893d01c60b9c04c40e396c616146ff4099803e095c2048bff111a2d8c56d8097122e370461a85d7123620f46868bd105de15b41f48c610f9e131c3a38b1516b202644588c6f266a217479689a711962a0c53a8a1b1ad61e9c3d4877909da079c1058edb13da10fc1e1409d96c620f42e588032041026e48d87551e1d026620d8b63081220f448d886d14a6080203cc80322b501de4b489670baa17ec32880fb06fe098489987b114aa29740d488c305da0bdc17c8c8d1b0e297c5068ad10c2237dc1ad894f007201e448f8077012e07dc5e884f918cd025e6268257189d01de01c86950b3601da03cc96708ea251c6368393261607dc96d8c5118c61a5443280778ade127c51e40759ab63112029c26b04da08dc91c405180a2258c5d38c09180e302c4228e7880a32f7c5d18bdd17c2033432886f91551013e3c884a519f500ce3648fa48047007c011906b0091007e00f8b9500662e6412b8489172100ce00f8b95151e2a445ba8f211721007e028805300ea01dc03c804f006632ac00f87d717221f6c2328b78803f038c04e8b7901362e444b88b7512d62e644b28b9d003e04fc04b8b65075e078c04c8493068a170c1a4409781362e444b58b9912e22dd404b8d9d16d102661fc86ed0491025e0738b7d0ed2025c04c865d019a380447d413f81362e44071896b173201bc3758f1481c7039c5be809d16f2026c5c8897116ea25ac5cc80e316da1da41f48b63083217243758b6907f22d9432e8d4919ba23ea073c09b03c9027604d8b9112e22dd44b58b9900a2014c03a807700f2013c0198cab046637045be409b80a2014c03a807700f2013c0198cab003e089c0718b6d0ed202e404e8b7512ce25b45ce8b9908ca2de41198b7d15a642f41f48b711446026a04ec0e7013a2e7400f813f059a338209fc09d173a09545bc80e700a2014c03a807700f2013c0198cab003e089c6ec8e671bc23f648a387470559039e04e89211739027604e8b7100a2014c03a807700f2013c0198cab003e089c0718b6d0ed202e4725895f058a28345cc8b79157208cc47d8b7d0cbe32843738b651cce3e7416681c715f50276028805300ea01dc03c804f006632ac04e836f173a257c1628b9916f232841198b7c813b24941034033806618bc5c84033813a039c5be87f7003e038c1738da70d4e05645ce803315d6456c7c490cd10e6116412381f307c500ce0ac8b9d04aa2de40738b7d0b6e1fdc1738da7003e089c0718b6d0ed202e44288033027e48645b28787170207a407d89c3193a2cfc1ad943f16d105660738b7d0fee0b9c6d386c4827f039c5be865f02b200cc5b240e78fee17ec04e82e71b4e039c4af82c5173221345b18de881cf027417387f7003e2e740738b8d047621cc7e1851b1165039e04e8b9d04aa2de432c87690faa23ec55a89e3083e1eca04ec7f7003e038c5ba896712da2e745cc884d217a3e2469e879b0432091a00fc01f16fa02748908b9d08d22de41198b890c5e2e4432c80e70ed20dbc5b8839105ce338c6b18b9916d242045b281e3075e399ca188f6715f23dca04ec46916f2007c5be8233171218bc5c880e712ce257c5ba8b9905ce326c4268da7119a2d8c6a1878e803f039c09f862f1722007c5ce89670d8a2dd41738da6803f04fc3178b9108d22de400f87d5171a21cc7ab401f827e11a45bc8769012e02740c28653003e060a0c2c13f0c5e2e440718b8124aa19840c285930dce2e6209fc13f03cb2e444b5897106622e6209fc46916f20144029807500ee01e40278cab0fb6038c5b687690e522e644af8b9d22420dbc4878b7105ea04fc57f8b810cc2061209fc7450e8e04fc5c6418592be2e741b78b7112da2dd42db846916f2038c5b687690e1e35a46db864101e213a42c986e500862da40f28185140a197c6be847d16c9164e57b86248a83173494c42ab8b8e3d3c39c40e788d22de4028805300ea01dc03c804f0a821fdc65582ab1fb21d1c4778173170a1f240718b6d0ed2039c5cc896d12be243c5ba8b9d06de2dc417a8aff083e2e02073c46916f20144029807500ee01e402785410fee32ac1198b7d01ce2e744b383319b822dd2119c6590b25039e03a807700a201e4027805305563f642a087f719561d1c4778173170a1f242348b7901c62db43b483311ec23dbc1b78ab116d22dc48d28b750466245c1f590b91702026c5be92550cc2039a2a0c2ab08d223bc5c8862f100d0aae3f582ab1721146e2e3801289bf1b94858447d8856399c5ba8435085a2e741b78b70803f13a4279801f171911a61628b9d08ca2e444b5897117322dd448c8f2b173a24642344465858a2e7412a839196ea25b43818b9886df24947e68edf10f217ca1b4caa3206108c61738230867f1ff4110833911aa2ba418242338ca608ca0e2c04b075e))) (q (q (ReplayFast.packedGroup 6 0x33145988677213d07960c1809b16a233e45aa418382e62d1401a803b168219340f28b2903e62d3426380a916c223940c18a5913c6149c3ec8ff916a907ce0f28eb31651079604d8b5103ca0ddc68a81e506ee1464091804d02e6026c5a88b4d03e62cb41c2837b16722cc43f7823d0a9907ce5a084c703ca0ddc0b98b450c9a175404d8b51006a00ec10041e582e62d145a0864d0baa026c5a88035006e00ec0f28b3903e62d342638ba5019a2cb41d382019c7a2d543ec8527146a28cc03e907b1dee22e43338b3083e72d040b98b4501362d443f081f31a622cb20f2c519024601340b98b451682193404d8b5108ea07945a687e103e62cb496d836083e7175404d8b51006a00dc0668135174a27144e184b91a7e01f46a8907b040a22f474741e582e62d145a0864d0baa00d401b803b098e2e940668b2d1dc62d543ec80a90a4e2d8451988e500fa060a0b9c1f303ca2ca404d8b5120122cf40b98b4d007200d401b8db30fde386c5728b2d1b8a2cc48608b4105da196c26380cd1c7622ec5d241f38136372c5a841e581362d4433983b682e7026c5df8b508137026c0b988e303c905ce04d8173168a07cc1008b4d0f9e384459e420182e62d1404d81f30f9237145a08039006a00dc48088ff06ee192c3398b29274e10845988b2d05da4e7a0f9c173168a026c0f9874720be2d320f9c207281e07cc5a68a8b141a2a2451c809b02e62d1415a8f1d04022cf215ac377073e2a52100c173168a026c01a803b0401081ea0781f3169a2a2451c8173168a026c01a803b165a38441d58b3d0403373c4818b410c96407a0f9c09b03e6108459641f39516283404d81f3152a0ddc49c41f3a74e026e5ac809b16c207cc10087330e062d72100c09b16c207cc0b98b451242079e43681e683e7026c5b08173168a2d544b88b3903e625ac9418b5c83e705cc8398b4483cf44945588956813708040f38b3101362ca41c18207169a1fdc0f98207817200e401d87cd130a2a2c50682be8137079c598820701360ad20f9cb4d0da207ca15ac039006e0ad450491cb166a0afc1bb837d07022cb459c840319090afe01b803923962cd405c895f167e2d74596891f09f10ad605c80390076335c4c287ad169a21748fe420782e62d1433681e7017200e401a803b0b72173c59e87d5056a278c66b82070a5214944c2865909722d345a08fef24310ad65988039006e28248e58b3512be42f45ae42078faa05cc01a803b13c614a4292865909722d0492a862083cf05cc5a281e7040e0ab612f8e26840f081c0b98b4503ce1c34125420782e62d140f3866d2106081c009426192ce2ce212fc39d105d081e4b2896716aa2ce479e82df1bd5079e59481e7165a02e401c803b12ca257c4b38b5516ba2ce46d58b3d0faa386455a8cd7130a3f945a641e792ca257c4b38b5516ba220459c414184420e8c17387f70a6e09b413280d521164f4c19f888b009a05044c440d587461fdc11082e704da14dc9498417109e2c8c3ca875722d2136406a804c82e705cc10381e581522d820b9c1e516b21f345a687d116aa20ec12f8b5d03ca1f345a687d5167a1f445aa820716c2079c5a4817311d209845a08d75206e136c55187450442087c59682b5119a0ab215ac5dd20f6192c5a986f0855b079c5a4825f16ba243c1038b610bba23a401c803b14aa2964530802719ae0bb459a87af166221744c542618c5a193c45b86c114aa361c73284b90f2a0884596896d21ce009c59c8b29166a456c173844f046221e48b890cc84bf07943e68b4d0faa2cf43e88b55040e2d840b988e90c5a00e401d8919109a24ec787874504be2d0432788b714b2335c3d7885d14263f3c4ab88ad1fa6169c7e0425fa06e087c6a9420783ca081c5ac809b8fa21f543e68b55167a2d344af809b16b9081e01d803903ce2d242ee88e9006e1be431c8a5919ae05cc12f87af0e8e081c1308b4c84bf079c0f281730c5a1e5c42e885f16aa08cc5a687cf167a1a042e78ff91c12241c12f88b284671d5403391ab0f3e22ac15f85c712522c2c40e4207807600e40f38b490bba23a401b86f90c7229745068173118e1d1c5a6896112c62d5459c903b16620ad41ac41e583ce2d242ee817311d21e5c01c8035006e00ec1038b5903ca18e452c89e319ae26143d587ad169a1d1442e80670f1a12e40548b6110be2d5445585b90b9e149459e420783ce2d242ee817311d218b41038b410c9e22dc8c18a550e8e361c5a6823304c31b445ae42338c9e25ac3608b5523223992103c20716c2257c4b28b5d0e522d52103c20716ba1b9c119869316a908ce1038b5d12e208666e08b38840f23bc4b5873316aa081c12a8b3c840f25ac5aa81e7169217740b98035006e00ec329898d230629643a389e3169a464429341f392be2d720f3c1e716b202c45b081f316ba25944b38b5515b62ce2100c96516a907ce0f38b590162257c5b041e782e61e5c0f3400d81de19dc00641e992d22ce20f3cd6101dd079637c8185815200fa0b9c18502e61fec5ac418582e62d643e488e90f2e00e401b803b169a26145448a5b10022d544028b3d03062d04054867716c225845ae800d1692177437c8638830718b432688b682e71f24474862d0f2e00e401b803b11de05cc5a485dd03ca192c329864f0cae2cf45a08b2903062d344c28a8914b6) (ReplayFast.packedGroup 6 0x11dc62587ef018a02a401f8c51185a0d6c7718ff917922ebc328866b0d0230ec0268a670a2a2f845378c0a8ca302a401f865118a111de054803f18a225846268477187619ac328cf6d0d2111de054803f18a211dc60e89fb0d2111de0628c2d015200fc628835b236631221a5d0fb0dde3b3a062c0a9007e19dc48188ff076220043928c0a801f0d6c624800f185a11dc5e48d0f0dba30745d78651189a1ac43f78c4b015219dc062803f120630ec42f83b1073e49445f092ef06951ac60078d61185919460078ebf185911de00794611859003e00784ef175d003e0078bc908ee36c46284477801e2f2423b8ee3189911de496888d07f702a4358400f801e196c3288733183906164b18184801f03341ad8c49001e30747448a51130211dc605838507f6314414c87c500aa0fa452b43fb87f620044b78c4c88ef0d6c62480cd001e30747448a4d199e3c846268ae318a20fec74987ef1895003e4028d8918161d9c5238a51193a272c4c08e111876003c6918be0801f0e14066800f132211dc6a44767a1ce1cce7088c3a87f729444c087331e42302c1fd8d4922aa2f82399c92d1b120c0a392c96918990d6e054803f1e46302c477872506b63142392c0a9007e3c8c34842d99d8a0b6479245b190761fdc40e85a311550c461808310866724847628f25089e50542d685b106651c761ac8d5d0459143e3ef850e8e33214c4a241b7836e123a377c6ef202d1b46047808d0a220074123452f838e46da130c30904c10de62c4852f06f11b3e180828516491b3604386248d8f235c4ba46c581da08dc74e46a780da454414f8b228ce7263c43b91bd002518ee3fa90368c5f1d8c41246098cc23112129d11904a517ce49581a502ee1ae22e5c2070f12269a2dbc3bb0c85167e556807d156a335c56586348b3b31f461f4335866e0cd41364435920a30fa1adc969012d0bde1b082c284674c9c42e823280ef0dfc07d843512261be480c913314aa29740d4896312d2231c17b8a771b0e283456880771bee0d6c4a786bf0d861e742ce820d1846095c613459d98ae095c62d420d898e34143ba8293041914de58285371891166e92e8490803f007c3f6405d803e418201ac035003e017207ac035003e03d21d0c035003e0e82051c01f014514fe01a801f0a7d0fde00f803507ed164e01a801f1eb5161600f80350f1515c601a801f2235083600f820c849b00d400f824c8adf007c01a906c8a9b007c9764101803e04022a3c0351c85150600f8fda8a6f007c9104527806a334a286c01f006a4262275c01f0d9d136e00f803520e1136600f80350ae1127e01a801f1db5122601a900288fb007c9264469806a3f72232c035003e26ba21fc01f2149108601a8fe087f300d400f843e87c7007c01a8fbc877b007c366400b806a002a1dbc03512f10e9e01a801f1f950e4601a897c86c300d44bb435d806a007c6454359806a007c4d64345803e00d44d4433f806a007c1de407f806a007c03f4331803e269202fc01f00bd0be600f89a0858b007c4cf42c3803e267215fc01f1921020e3698082856b24a47d3857f199109861b88c7f06d9086e436914904363b7210cd21920fd081e9dc8bfe8403200c2a341f3904e16b4724416d8fe21d6c0b6413583c619c409a90e883af075c087814e83d30eec0a741e5a3a631020c1cc4510ae30da0b2c01d24250566414855310410516387873c826b173c8ee8cd501371c343888012806f078c7bc4035826a2d6401a8b5d006e2ce404d8b5112be1e4c5b04035806a086401bc13516b200dc23a809b16a205145ae896712e22d845aa836f0f35051609a896d16b100ee33c93790dce2b4c55986211b723d64211403782b22d8423a8135028a2d6201ac13516b200dc5b08261168204d45ac803b1652197401b8b6101362d444b2895f16aa2d743f582e71b562cf40268df116620e0c0b98b4d0fb6059401a417385ce1fac6a3403b806e2d8409a8b5901362d444b2895f12ce2d545ae8b3905ce50c45b188530a8100d609a8b590cb200d401d817282b304d44b38b58806f00dc5a2809b09d62d42085c5050fe2143464940398fe21414338810a806f02c45a48b41026a2d6405c862d0c9e22dc52a8d8702b22cc401b838307020df45948b39165a041c59e80391cca1af4360859d16b900e604d8b510972131c68d8b4c806f18b409a8b590172193c45b8a5d141a026c5a88039006e0d641ad81e505ea10ac59a892524be14d20accb41026a2d6405c864f01622d242eb818302b21f240f48b39028b1ccc4b88b5d028a2d520f4c09b16a204d45ac845511da233448c90b716ba21cc4b58b5483072d040c185831671060e1bb813516b2026c5a8838b070e2ca4596818305fe33cc59e92a90e3238320f2c62d026a2d6405c864f116e29745068039006e0d641ad82f508562cd44928958830718b409a8b590172193c45b8a5913c6026c5a88035007623d45a681738fb6407a09ac135167a026c0358b50826b07940548b6102e62d1409a8655030504d60f280a916c204d40c1cb2903063ec40f4413581522d840c1851902e62d1404d8b51006a00dc01d812303e61be45a4945f1c2e19dc25c80c1040e149c51d89cb026a08041bb835c840f060c3e48d6083e707cc59682018306026c5a8867721f907ce01d8173168a060c04d8b510072)) (q (ReplayFast.packedGroup 6 0x1fdc6d642af8cd20aba0a2c66d03c60512157c5050fd2394c2f88e27022a191202bc22121be4d6c88887910b162344182927109a2129402691071cb609b402b8b5f05ce21f46e59358830b0614006429f85be227476e428788ae1164009848321d64d9a13bc8d104ed09a64c08d08843f087c12bc67524320da2127c29f08da004a119c3af1ea107261c785cd0b8e3cf4774417990aa353a0b8c2e7286103e63fb82e70d3e456a049c185012619dc054803f125a3af485d40a5925239ea049c0a9007e50e4028c0510ff601440b880670bf6024c052800f0d821d54054803f12c623fc3c6864b0d0a19ac25c9197148e01f4054803f1e464e9c07c41718bf6024c02880a5001e1b04054803f12c61f8469d86850cd605e4791913917822e9c6f7817082f302a401f92db1665027e0bc910880a302a401f8963012624b42fd825704661d6c1af87ef235a24dc6e588ff22722f04335886b195a093c0e484e909c61cc44a8809f00a108ce12b80a9007e258c049892d0bf63044077800f0bae1b04134839f076a0ec49808bd917823014606823312f6303a134c257015200fc4b18093125a09a428a8801180a30346078907236619ac7fe4269815200fc4b080931846315c2fc91b31b8e456212bc0a9007e2584049892d07563b8c6d989031846315c2fc866b236611ba119cba70cb630120ecc4ad104d04360ec810d02a507de00985c70e1a3dea0e6c01b077507260548d2f22aa3c020b8cc091cf22f62049c093015200fc4fd9138827702a4257412b945642ba075c92d11210296077875303ee03ac4e4400d801a109c052807504ae36c45e740a58256015400680751ffe02a401f825702e21d94350835b084e029461188e10bee0e1458883eb05de10bc48a8c3315ba04ec2eb80cd0cb627dc4ff90c91a6e352c6cf9351078218540af81610d1a07c425d894f076e002c15c835d10ca1d420b8c00d084e0034095805507d60bbc03a8fff09de095c62b85f718460e1448d8e971866131c4a090ef1b92310209dcc3315ba175c4f4412b853201d2006c075053201d47ff8ae309de2e9c09586a1001a3b046068e41180e2f041af8940825736c42778c05009a2f045d380a9007e015448a87c512363bbc74b88db08ce301c60680cd0cb625041198c0f11c60a1a03ac075012601d44fd8302810705c41f0407789921afc7324075810601dc05480750d0a1662041cff900ef04ec61b80a900ee003c2eb807501064bfc6138c1118b631c458c8bb9009a196c0958bd3019a18545238a4d14a2341c667899304664d3c63181c927661d1c3e7828705e20bcc102820b06360c5c6008269044e3c1c4c287a918d213b44338515076e164c60a89f5039a10dc16b847e84d30e7c134888f10020c0a119ca6b06121efa095c07505fe29ac0548077001e31c4613813b186e2ee432d8c6300ea020c62d87cf072a4bfc2eb87470cce295404082af188901de09d8d1100eb01d43f782330256192c5f58083027630dc97f80a918e219ac03b8c5103ee211c493875b00aa23641bf8dcb18290dfe17a8bb9188a03ec99588e7186e4bfc613837f16f644cc5028a0b0dea361c52d9453276a3bdc27393e3060901de5dc8beb188a03ec09d80a918e2406452a8d871b664ed203ac2330256192c5f58083027630dc6138c5b015231c463180ef0e8e1f3c00785d70cd631149c1807500ee29ec79086a484671a14095c4ef010604ec61b92ff17d62ee4613865b1d2204ac5e98e031b0a0c0a095c0a918e2239c09d8c37019a0bb40e44077827630dc054800f0bae30546138bb90cb631c4473808325fe18b427986f9025601da0e4c0a90276304461b808318b6318c0778747001e175c84e413b9d7e04ea0d4c547098904ee05491890725020e791813b1e460c0c0418f23015231c40d4842b271a16ac23541a9810636345dc92db17a630dc7918c15039231140d481f700aa0fac66193a717d506a60418d8d25b6072462280a918e223949d38542810702a4791808308d6318c63881c9188a23948028c27046630dc60880ef0c9a003c0d4808084673c8c09d40839e46020c09dced50605020e0548c711e46020c9c68149200a07246319383188a23946138c3701de1934007813b035306a41c98ad10fe608ca041c0830c964912041c1c90152020c638900518c64e0c791813b14aa0e4c6c38a730fe63b545b391af2769020e07780830a8907265cd866b015207241c9469189d232da340cfb106050bde06380cf05ed194616e8a83068e26122decaaf155a2bbc64e854c8a6f0e9454244c5898a0b0a20cc2090649015e20c805712850c2e1cb830b047a410223ccc0512ce30a223bc8d30c49118642e8cb687f703b431241fb848e07ec438881e853f012c1ce83fb00e63a8c267829f046a4fd482c429f84d20a7c13543fb89ae16f42a840c58f26312a04bc461242d01ae45885c70b9a2f34009400f812e1fbc0078c0b018a30b41ad8c490152240447f91ad00d619ac01f8d99073e2ebc60e8c3b17922f8426390f105da11e204bc8ef07f6025c49680c5185a0d6c6258537015223fc340866b007e11dc60e4537989614dc1fd80c5185a0d6c62484ef12062ebc1cf83ab12822f2229bc805183a23bc1fd8097125a0314616835b015219ac01f84779876217c29b400f87f632e400743fb87f6) (ReplayFast.packedGroup 6 0xcea12ec1b5092909261c782ff06d9018e1e78ad90382065400c400f801e313c0318c0b12e2092212ac2ad049509260078c4f00c6302c626896d12ce3144629923b054107fe1a2914509b107ae076876b07690316076876b0761018e03183651899025e7948a9c80c7025c03181eb018a31420f5c89b113a214c65a8b630dda078424a873f025f0b4407bc1c70b6a004a031c06320363072031c0f7018a31440ff8c4903d6312c3a3800f189e1f6c04b885d00c62f24124894507d210245fb825505de399c5d78e19155e2ad469f8cd7064e04bc06090951df230ea12ac0f7018a314462481eb189609244a284091de60b9c04b82d104aa09740bc84811442071c239424980c62f240078c4f0d7a1b9c1248c2d175e131c191425d93a6025a12ac09710de3cf20ffc0631792003c627837d07122f845d788a103c6092479e8f3902f107ae435809682f336bc77940c5801e313c062886d012d03e617389d081e73f148be80f3057d03de04b800f189e3f9443680c518a1025e07b8365189a025c07c8c4900c62f2407b8365189a05e462881eb04ba30740ff8aaf001e313c04b825484bb0d947078c4c84ab009c5fb80c512b6506c76e41eb86ca31340078c4f0fb6383c60e409782f231441b28c4d01ee018c5e4800f189e025c2e785cd183a49745fb8027155e07fc3ed81eb189107fe139800f189e23ec4af865318a63e6c61d41eb82f231441b28c4d012e173c60e80f7001e313c3ea8c4b12be07fc629409787d205e4628827306ca313407b800f189e018c5e481eb105243ac04b8c4908f60784203874317ee192c0138aaf12be23ec62987c9053e22ca04bc365189a05e4628809704e603dc0078c4f00c62f245828e6705ce383c5d788b3183a197c3e487eb11f6312c4af8aaf0e8e314c53b8dd11a7e2dcc7228277139a38a449a820b17c20ef41768a9a83d70d94626817918a203dc0078c4f11620b7c76e80c482f303dc1b28c4d02f2097412a81eb0e5e229c24a425584ba0d9412a8c4c84bb0d946268b630b9a214c147417982f22d8c37585cd10a61cfc24688b082f305e40f58cb5114e280a0f5c5cd23a23bcc45492de82f305e44a28f2919690276141827d013a004c2ad856503d501865b18b6f0922078403042498dda353c375841b049105ce12e817081ef003c627858318a603dc218817306ca39a462643658b060d9462941738b06314c0078c4f02e62d8c2e6845882e70d9462684bf00c62f240078c4f02e205ca06cc44b01b111664b28c4c8863120c0078c4f05ce3134218896b18a110c6218923b127e3dc449e4431989a0d960078965189d09560bc91d681ef257c62840c592be314a031c00f189e11ac4af8c53018a12bc626800f189e11ac4af8c5310da12bc626800f189e11ac4af8c5306ca2f8413984ef01ee139c5068ab905ce003c627846b12be314c22b8535095e313422c84e304e6018c45888fb0c9610c439c9275185903de2578c4d001e313c235895f18a613bc22c84e30f2e09cc17382550282018c4588c1d189220a43a380f7140a283453b8ab91c5223ec616865f08c62eba07bc4af189a1e5c0078c4f08d6257c629836517c20504624874704aa30742278bf705ea2ac42c884570a6a1164271842b012e09cc05c8b0506ae03c42998c3b1ef635a45d78c2d01ee131c23e90d08a6702e42a6865309e6177c28ac59f11f513be2578c4d001e313c235895f18a60d945f0827312b63b747cd86f505be30ec03184ef175e195c47d8aad00fa1fe412a8c1c89df0e940f18f6689cf003c62780b90856113c7cf8bf689c7171c2e680132526348422b82df22d9134617383a30921131641982c480c71f242578c4d116627e4520929300c6013415c44af88d6003c4b58c4e88df221c009446b9b3a314219cc2ff00861b940e490b10e720ce42428b8308cf03b46e183b087f7084c19b83fa86730bfc02182e709220ce479e82130d5a03b40a6446383c619e426f8ed684e709cc1bb800f189e25ac4af87e7189a314c1b28be107062ebc0f18e6705ce35bc510929284e709cc5e4424f8cfa200c12744378cf2179c4a94273801e313c1c48baf06fa2f841c38c0b03c6003c627896b12be4a94626827318a5025e04b8b4684e714d41394431801e313c32c865d183a041c5d74427926635220b6c7e30ea621f40b68f570f7a118c11b8a9e87772a8c46f40578746015a1dac0ed0c42189426b80db00e50ec607686cc87570d6c1cac39317d10b6633c835b17d219d45ed83950fba1f545f382d917c90e561ad8be90b062f641ca8be505b225c45f342d98fd60b621cacba306b62fa433a86610b0649ec5ef8bdb124202c45f0839517d6499c755884319d62f5c8d28be3122e0e7e3a38afe872b0d6c5f48583072725b45ec437f8e8e261415e871c86d30d6c7dc8be885b31d6c49082d886bf24b4006435b86b6003405486771d7a24b49f7435b97ba0c6e028800c82b3245c4658a2d1362286c5328ac507821a5449a826f02b10c2649a900d016235fa16bc22b08620d5204bc92d242e21b404b42b98b8e1734a1e92931ade06e40f083490a6505ce1738baf0712425461685cf183a19642e385cd16c620f477986bd0e6a125479e8be102e60bb415c8aae82e70e2447d8e190fb6312c0b98c48857330746168d871a7e3a247478c49040a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bca01fc65d0c22184c0658570803300346098ba724fe195c69a401585ea43e45bd400d8126005493c800d00a224b404980a91e42188a00ac0151b96024a00ac01901de02d428c8093002a3ec433b90d6803302bc18d8093015200fc02a8c3121664c8c00c4055815200fc33580930636238c00c80551eda30ca02ac13b0019006600680a9007e19ac04980b50a32006402a8dcf1f623714859806306ee02b41ad91a50dca0de426a9017087a3e14078835712c228140138bce815f0c6c04980af23122f12057c0a9007e003418d800f016a1464049801900aa009c52a80bf0bba1be40578c311f6242cc5d98655075902be05a80a9007e006402a800d004e2954007831b017e020432580ae817f024c8c48c2a816b02d47ff831b183102d668780b51836381c04940b58126006402a8d0f015200348598fb124f219dc01f835b12062ea48d28bc3087a0ddc0138a05225d02be701809280eb02c400740678e8e07f2032c927001d018e33285e70c4a43ec09e834a803302a401f800d00a2006409494388033019c03280ed15b217a41e78195003206d4061806322ad01960328067125202fc1868c21102a0f7c03a8143243210141af40759252413c05f80b5015e01d461040bf816a019c4948cbd0ec20f6c05f8825094e036c587904681b702d44948cbd07b61d8405f8825094e0c0433b811f0c4d02fe05a8929197a0f441ed8067017e2c3c2c68adf153a01cc15180db0606385c12e817a81b7019c05a8929197a0f6c05f8b0f06022b7c54e80da817f24a465e8301016a02fc314862103262fca05fc4d309aa02fc56f8a9d0cee18944948cbd0602036e340877e817f019405a806d02ce202c1a8885a816b24a4827806500ce061406d8cbd060202d4407880d07ba0aa487584cb017e134c26a807310b608940cf8cf110e2227444c8625048e243448040bf8c5218840cf8bf2816b24a4033806501b632f405f814b056e134c05a8072829724a4033806501b602fc65e8301023f1b743bf40938126003205fc06700ca036c037811f033e06840cc83dd050602fc267861d0296004c97281bb1ac1052e2da85a90e75047e33b825a81b724a41868ea7184102d646a830d094e42aa042c58d029901960328085061a23540338dd504fa03b449480b5103a321c2af8073017f19dc5a940b5810a0c3405a84a500ce375407680bf28b902d60328813010a0c3446a89291cb21334267800d125a3afc208408580ce3754032827d01da24a465e8b251b1602141f080bf0cee0ec431081eb1012050c56680b5255902fe032827d243102d62458902810b019413e92191252019c6ea8b25197a02bc03ac67708ed01960338dd51252019403a8cbd015e0f9a03ac07500ca019c6ea80ed12522354180830d104e129c310867f0efe4124163407580ca019c4948b0f00ea01cc04282a915be2a741ef83dd06021a0482440859baa24a4159881f2232496492e88d50ec202bc8984065810a019403ac58d0afe2082032c067125202145878dd501da01d46e0925d07be0acc33b830d153a0194313408580ce375407689290c4a18a433d830f1a9901d60338dd501da24a403980751842489438d8065056d01d6033807311aa4a141af406786a201d40c28929010a0f641eb8cbd00ce03b40bb80af02d606fc23e8303153a208405a856b161615fc31440b5829616b44aa4075925202141eb8067164a1d6c3a28cbd02ee003c0768d8b016a02bc1e5842b030a0d6c6e080d9089e419490b930101b63c8401f8075238602fc94840db8cca26ac5c940bf85da17744658961141a26442fb4067925202141eb8cbd07b2413c3b185e9178e01bc2d780bf1b82036406d866310fe019c9c240db9252413c05f85e9010a2f1c1eb80d9032e06443b18cbd07b233dc0f985a3090502fe04283d91252413c2f483d7197a1d8c0df818508fa3924054814a810b24a421880bf209e1d8c1428af1018602146648fa7055a47a4743857b246e004c0dc8482810b10c405f8af101860a143b18929010a101c92e8485162e161c91b873e810b02fc57884cb010a10a40c88acd0862030c1428763003a24a40c280a9029615ac7248f1b08fa198c2418367270a0eec2e840c3850a43ac15a40bf86a20d7c06180bf09023b22061c0d9125232f43b0856507aa209c09785a90cee2cea05fc18506b6113c2188dc1089a0364076808512520c3461083e50e8a1d6c13e88111036205406180bf1f62086408f40c3a42e003c21580db2756035c03980c30b4e48642c7861d2661030e67f80c323861cdc5809290818749f42e08512810b24a41808cbd010a100c8328af101662fea042c431018624a40c2808511a603b43678af122321034120923708fa06e423582b51f4e15ec241c6770e7511ae54e8302810b24a41808cbd030a413c0428bfb017e070c235847d09060f24579448392523a7c410922f223111f683e899a88d724a440d8e9f223215fc22cc57d0c5110c649485e9209e10c42f4892901b238742b386db247e1aec92e827d025e0f9446a932488630d441afc09300e9061600681852166024a128c25100e506161af807500a204a40c28c0688370bbc0af89b1282d0ef602a8bfe876b00fc637436d9aa607aa1b2c3871e210ab63b18b8a853f1404009428f8f4618d213bc2f3072109ce20183010746) (ReplayFast.packedGroup 6 0xef21b7d2b5023d0dae9f6814886cf4dfc05f435fa7d204ea1add34507690d369ea83b4869731e40ac4345894a14b2199cabb02cd097e12f8e2719010c26163921f10962af20ecc2c706ee0764097921f157a24643e98dfd08dd07661bb82c717820e245d3823d25d637bc55e412f90ee0cca088c11104be389c097417da606003a097c23d252a0dcc46a80dd0a1605f40978648821b1aec0074031900611b4025810d0b9e31ec00985b300610576088825f1c4e092c640809b0472057418482c905a2235446881d901b90146401846d00a10cce3f5823d1f6a3d5c22184b111aa042218dcbd302960e1c60a430f8c9216942988510861304441ce8370860723543af82450eba04541ba400d801a0c22163c00d18ed0ade0068332840f0034103401f801a007a15ac00d06d50a8e0068cba83bf00340ef42a1801a1002145c00d0f8d099e0068d6c84bb0034411425b801a1b8a12cc00d0f41090e0068242849f003412c424d801a1c22120c00d1fed08960069414843700343c441fd801a23f20f9c00d0f0107ae0069066839f003457e41bb801a4d8a0dac00d26b106760069334833300349974197801a4cca0cac00d2609064e00691868323003497a4185801a480a0bdc00d1be505ae0068b1482cf00346094159801a2fa20a6c00d18cd052e0068c6c829300346124143801a310a09ec00d0d1104ee0068c34825300345e84125801a2eda08fc00d18c103fe0068806817f003462c40b1801a31ca04fc267075e0132049c09f0f790066006809310da2484058800f04363b4c97a82970e06005c00c836f1dba376407f80bf18262fbc6068bd918120bd43e680db1ae6301205fc86d0126086c49082970e0600641b78dd901fe3b7408f8c01017e2faa08fc96d001a21b4049821b12420a5c381801906de376407f8edd17d22ffc05fc42d1ae602fa07fc00d01fd00661b7800d003221b414b821b269a02bc07fc43318c1039e3a4874b049902be49080b10eb63b140e3853506920b247be8c97095a392200cc00d08560a5c43689211da6086c97a80930162003c3cb80af19b60a8400b80bf0b9e00645f482071886304c5ff8c590bba1d1c5308a05210e030c5db4019852e02bc66d8921054200646898c00803321b414b892105423b4c935886d0126086c14b842b015e336c49082a1017e3b4c058800f0bba0062056ca9d0e4d006600685cf002e1e5c97a80ad05ea039c606874714c22abc061801881ef200c7b140e785ea173c00b8797070225b462d8747024a2ee4061c80300961a0c8b340bf92423b4c058800f017e1af406180ad1a02039c5fa8bef0bba03da073c00d1a024bd493585dd01ce303407bc381023e03da073c2f5002e036c613896d1809036e3a385dd15fe194c27980e68187003400b92f5162a081c6218c2518262ffc6368c590bba1f3c27983ed0e8e29844d389b102b22a0c53a8abf142e1bdc37d82bd1c8a24d41e18345106a056c16140bf801a02c400780bf0246005c97a80db018604a458a8207188630946098bff18da31642ee87cf07da1d1c758801514c2269c4d8822b045203fc07e8a2514ea285c72283c10786056c09889d50586073c145847e826327ac1b0903d229904a606180171a0204a45f78c0d180a302417a839e8253340408f80f70bba4a8a08fc74712da316a07bc00d002e4bd495180ef12da309a077c65309e6145206dc00d01b60e545f540db801a005c97a80b1001e036c680838117de30346028c0905ea1d1c27985dd0ca6039e530865081b7003463a8c770162003c05f801725ea2c541038c43184a304c5ff8c6d18b2177427987cf07da1d1c53089a7136229545418a75142e261472283c3068e08a40ad82dd0c72083432586f5186a45848b540bf817e003493f8be91d86304a05fc0db002e02fc061c3ab17d502fe00680bf01862cac62c40db801a17749358c42818700343d092f5017e3164584840f17f230f447d86f705ea16f205fc00d0f421d1c05f8aad2336081c6218125176d02fe006879725ea327403e89a70b964cdc5cb82f5069a26345f840b5801a2fa46218bff14e22eda057c86d1242401a056c39317d502a60068c43184a2f442128c58812724844368cbf112a3f22041c30d0105005e0068017001e243c90b809318da21b4337907d121625c48a78c14813b207c04e881c8127005c04980a901ce393c90b40a9801a005c0739217089e419a049c01701ce3f3490b406390d20cfc54c4017921602c40a4801702ea024c1868177050a1d8c03188271a8a0ab4658856701b211742384063801a02c40a48063002d024e0588149002e05d44858093001a1d8405893590262202c38d4093801a02c40a4801702de242c35183d3153a4d6200bc0b10292242c04980a9164e15a400b40a98126242c2fa85691f0e1ae2049c0b10292242c186809307ca2bc413e81a51f0e2922049c00d01620524049920324ba158467b86d50be5024e00680b102920c3448580930ace20641f380d92405024e05881491216024c35d9303034a0a1431790eb15e1024e48580b102920c340498f1b1f0e17ca049c27d21c60f9416882a9104a234c07b86ba802f50b42da876104fa42ac15483dd22820b4400b406382ea202c9ac405592261a6a028c04b10060e7405885cf0d0614d408687410e7215440ce8589049e)) (q (ReplayFast.packedGroup 6 0x54e33685f081ff056411990a902a60b1c1438beb02b208cc85480ff06ce05541b58e8106ee078c56982cf2862124c1af82e1089e19646a791a504be2f5a143c159046642a4496836884f300645f6423382b23a041bb80ff190a0b1a07fc159177a3a0416380ff17ce03d40f1823306b605e42ba423b92be05620bccb63083a102465a90350b9a331c3938dbb02f108ce74082c703c60e5429a8ab10b8e0a1c39f40ff8466055444680ff09560b1a119c15906ce08ec11990a91f720b1c5b18409234a2f5c81a815506d6056474082c704be192c32c834b17ba0f8c0f192ac84bf09e45f2874702aa0dac0ac87db090e097c1c9448797ca05541b58159177a0e2405c84f3090e298429e8e8505ba2a0c4308006890f18b41638dc1090d09e648b89151cbd097e0ac8e81058e05140a9423382b23a04163825f046617345b1425f858e0b9c0ac8bbd1d022fac07a81e315f22ac44af835a8477056474082c703c60564163837704f20b6c11d8265247207e412f808d811a024440b427984f201140aa836b02b20d9c3ed8bbd1d020b1c1bb84b30a2a0b9c57c80d900262f5c7e181c706b615242bd873f1f3a16e42e6835f16c6131c5f5852b004e28d22bdc1591ebe15d64af8bea8a9f0b9c7bd866d0b9a190c39e81b316c637922a4c8f902b112ce1638159215212ae0ac896b12ca2fac5f682cf92321c8213cc2c706ee4c2402982e702b242a41b482790966054a13cc1590a6a054e4b2835a81bf054c06f873c839b2dfc0e6415582b20554740426b8462200c17382cf04f221d420641c390060b9c04885c5115e09e20aac2c702b2070c1bb857502aa17240308fb92151070e740857502aa0b1c341837704d6070c1ad426b9d020b1c1ca853523b9070e34181e3092e0b847a98d4f0e850556341837700960b1c0f181551a2e070c8b7857b095615242a7870d01360d2416d92ad04d512ae16383770b92170c00982db069209ae135826305aa12aa2a7c683009639f42a785490342187c3fe801b1b3515ee025868306ee0b1c0f18d17038645bc280863f00260d2416d922904d515d674082c70a2a501c010852f046108ce173902110a632d45b182328ae305bc007412b8d86056c09586108adf0ea40bb84d28ad7092c84192c50e7915a637c86ae8acf01c403684e28acb120424580728ac7153c2d9916684ab09541cb87f7203603e40268a8700e515863258d5f04b1157e23780128abb0b7c16788b08ab70ea40ba84ad03b6134c22e82668ab3171c253873e8a8f04a40ac837b0fee0b9c0928f4101b2399a2a2c5cf1a4d150e3fb82e703b6369c72e4533a52617347bd41d38c92074c320453186f604920e9c66d01e204941bd8356813f0b9c04f81d287a31f943a9819703760f4411e8673022e0042296c75320450b8e17191508a2f1d6477044d58eae13543c643e38bce3f42095c12b148d0f161e283c102b60f8a1d9c4d9272e003a184ca5f14c242bc17d849e815f21f431e80af1e49095e00c8308843f087c12b88510c750c26094830907662f0228ace671d01115e556874d00fa341c2c243a18b861a0c8ee430980320c221cac45705b6097a0ecd2a503b23b2a184cae30729097e1bb8f4d1d01076632588d11d2a3bac00981e3246627320d9c3af0932067c0a741018cd2026c2ca801280632f041638389174e14541638bc107122e9c184837702023014341803100a301440c241018612006408040078366001a080cbc107122e9c18482c703b2303c12f81010ca61f5405c8c17030a14b448986f90a3a295452c87291b0e297c4f18cd7180e2cdc0f785170d7a353c72b861120560a241d0452d8612061424185178d260612080c5d30baa177460380750cf2061421989ce800f1eac15e871d000e040212fc4e904be00843918c088a2b0574604451381360952073caa71305016646280e6806b016401a40db8172036a160c38f058113be2eb9320885321bc214441180da104204ec2ad01390f6e38683da89cf246c41640a580da0292271c68b0de51376345856a801f1ae400744d98d66003a269c6b5001d133e9d6800e82ef05dc00744cd8ac6003a265c6db001d12fe36f800e89631aa4007416982d2003a0b7c16f001d05d60ba800e895f157400744ad8e16003a253c707001d1296382800e89171b6400744838dae003a240c6d5001d11fe369800e88f3159c00744718e2e003a237c559001d11b62b4800e88d7158400741a5834a003a22ec5ef001d110e2f4800e8867247400743a99256003a073c8c701cd00d62ba803481b71f3c06d41df8752077a160c2ff058110c62b790c8838b19f40e2433987460ce2214c7550b61060e0c1814a821322ec46040dd81ba0422212c6eb24c110461548df8813b24a404e42f78fee400216bc8eb05ad009601282f681eb0e1c4844001800203d2207c8e31ad510363f884dc805300a42b844018d063cfa1f6c45123890f9e2f386c486171fc418543e591ce392a1edc5e71d6d0f661c78efa87af43ac56143d590ea355a1e9c3a320210f463f28516879f200c23643cb8eb633f21cec9290e3504461ce8110855b24a415643bb88f205221d8c7110c350eb655583b487571d7c69442a1854207aa12ec01904b90e7e3a991e0872b4db40944393a16a050a1c0ca0102cd0de67d983bc86eb483c0a54371a842) (ReplayFast.packedGroup 6 0x159494982e5108201a424c40f584c60994401804c81bf0c14937808681af23543b18761174102ee03286b707660d0204ec06508d6209204cc8d1001e13640e080ba811b02746ee407982de0ab46eb8176803f026403a8079032202340a181f101ea04a4176801f044a0b1c1bb81e320363214733814902f2005c06b86bd0aca122c23f82a505360d7c32685d501be3dd43a28065104a2c5c9ab817b22ee02fa06fc4b922ee093206bc08d058e07c41bb8225190a078c04c80751cce05e40a5812901be49741de80271506295451a8cc7003e406c0a4835b00f206440a1888d024603d40d08e7722b60e6c08f87c906ce13cc4c28747057a0d1c2078065055a13840e9864b0c9a1cf409d84ad0c5600f406b41d383fe1c0431b41a1811a0b1c0f88377044a32140f1809900ea399c0bc814b0252037c92e83bd004e2b3c66380170856007c80d835b00f2064442e82d1129e004c37a81bf0e7a3e7439f817d0c960ad444f935703421d140bd878d017d068642e808d058e07c41bb8225190a078c04c80751cce05e40a5812901be49741de80271506005c00f901b029201e40c8814301ea0bb40d0886b023d068627982dd068e1eba06fc48125a2156406c4099811a0b1c0f880df0132052a06fc08d01be0ef40d0874503e2007c11282c706ee321473383c9079a0a5a0d0c08d01be0ef4163822503e20b9c1bb81a1023e1fac7338a0f01b1068604680df077a0b1c00f81f10a8e023407a80790322243c06f83bd058e089400f81f100320d6c1bb901b0286177409482ed14c2295437c8149015215a40f18c850c9604ec26f925c81bf023403c8143058e007c07a812903e20644487801906b61be42ee802714aa2a0c567843d129e21747078e7722b60e6c0a4811f0f920d9c27987470f560d1c31c407983e2006403c82c703e20b9c07a808d02520bb400f822506ee0d6c0dd8099002e052c06f811f190a399c1f4842b03420d9c16788b10b9a171c92e83bd004e281415f82ad094a117428881d2857f05243e7874702520ef40138a83081e2814215862d05da05ac09182db05c2285c50c8a1b14f226c45328ac91c8a175c09d82bf00f6219c13542bf8bc618b4091834b057e069c37e8013059220842a9906f0d321af41f142bf857e0d648e589bf02050d2e0af815b0d1e0d7449a883505890b8609483bd004e2a0c2078a0502d606547db815f04de09ac410886709ba0d6424d89bf057e040c8e542db8bca05844b942cf8cda399c64282e7101621bc22f8711089a075c3238f7b25a20b54368889f04c906863368e6703c6037c17387f70736068429d8a0f1016117c04d81d70c8e06cc00d8510855b01942368761103907a641a820b0eed06863fb81e8828b1d7c72640df8fd60b9c0f18c851cce456c507887708be1c442a74079858e07c400f80790449018603a804b03c61a0c78c806101be45bc0d084e30e2a17248ee40618d06078c78c81450342018214bce6f01b10186338804b232a01820f8c1f1052d0aa613e90ab01b212c434e42a788f2036214bc2c70b0606d2138cf3704d61d341c8426b9e6e1ea43d3822b0b2505ce33682ad078e389c0b942158cda05ca0a7c14f04f21364269935702ea1e5410a8ce50add054e336809b1c4e054c2db4219925211e40528fa7050d07a626a851701ae07a20e1c40d011e070a0fcc065103a0e74235807282e7026c3b6414f8886135428b856e80f309ac03c408d81ea0df412b8bd5059e0894163837705ce50bc07a837d04ae2f5411282c70a2a078c0bc808c803f089407a82c7043205cc00f837d04ae04865ea808d92be2f4a00fc22504322a741128377058e007c1b3821901ea04a4176827105ce09b40b98e67285e053c070835f011a19b40a1864b21d6078c0a58149002e101c33183bd004e28d452a81210e7e16e445280a1093a011408f85230eb613a43de41218dea1cac35788b30fd6047a046c2e7285e43ac0a78e6703c609b40a48173002e20a4858873d0e8601cc92e81c70b8e22940d9829708e60d240dd8265247207e4090808d094a047c2eb87470f9e4342070c1e30cf2137c7f98073038e0382138c377044a007c10c82c705ce09b425c824d03c650bc33c814f09be43ac2f5807284db012c40180a1054e09b2112c0f51d0214c4094421984320b1c0da814f1a9e37fa10cc583058d07c657182c6803f03d400f837d04ae20ec42181b4803f20ec00f416982d2134a00fc843003e06d2030c6711ce9007e1638ae3058e007c112837700c20b9c4278f6480c30b1c00f822501ea04a41bd812506ee078c24b83d705b6004c29a93890e7e161c2e8401f905203d4163859100c201d412b837d05da0dec0928ae3002e052c38983a10292053c7f9835f0bae1b04441895b0856113c1de83f3126a2b1455f8a4b1a960f0c1e0816102be09bc10c91dd1ef6192c0a181911cae184458989b1097607c40128271003d08662d187551242209a0a7c2e1055250c2070c67900da038410c92b3029e048407642cf92ca42a2030c0611dd909e644281a480c30b1c41d837700de06d4048808f19362bec03040ff885610f4247925d077903d607f8be704f205642ba894701fe2f9c16382e702b22ef4740837701ea078c0bc942e81ff03fc1638fe506d10a1e2b281a504bf11e4119c4a709b1055637880e10431))) (q (q (ReplayFast.packedGroup 6 0xbb47d140af9dca0472051c389177600ee0f192a50a2500c60c784ea802b175c785400395c636c400a8003123201d401d84131d523bbc4218755006228a469e88830536051a001c0151096005403a803b000604ec2eb80bf02ce05ac6d8825702b2007c1768019015e0a640a680b1023e086c1de826105ae1d1c4d389b1085a0fac53a89f7142e0c9c75283c119a2031c81e84db13d6028a001c0151096005448c80750076000c325801902ba1c3c9418ed3224a070423e8e27037210943e2801d0e7a13746a790eb274105761c087b50c9e4aaa001c19b1b62005412b81d30172246403a89470076006405888fb155e2ad466b8299234a098400192831da611f442e815d14c2174c2eb8089185e1a44618415d82ba1d1c0d18c5e800702c447d8aaf14ee000c556807d193a02e47168233155a01f455780b914c210d40d18be318aa365c69585bc83471d1c95e419b815e00520aecc0d12e2315a03bc86b20a9018e2d080628063246c421893b1a3a068c3aa881f103a0a6c6748072802b00ec15180150062059c1da813b123620f403b84f9017e04a41b4819d023e1d1c1af83bd03fe0bbc1f581d50336175c465898102ba425c092419b89060dac0cd84a508ba2514334809513e6134a0eac91b09f204a41de82ef085e07fc08f8747107a050c12085d515a23cb452a81d506b50ac653b8d8714c2510c3bd4031802a00ec0188c390562193c32e8c4702ba2eea158c031054601dc62e83ad123613e45ea834d007630e460b8b1d107a0054446892d11f62abc6c38d3f06be300c7c683eb1fea4b0c1b28def02ba3194623832f05621502197c7471a7e29dc3bb877509b614fc28682f30d7a3fec1934031802a00ec19780310cba259c1c0815d174d0dae241845d094a15ac4a24031854600541978077123613e405c836b217a07fc4b38af5181a303c5f78bc100621f343a38d3505de2abc3038a771b0e34fc71a8f2d04163fd42eb85d508420b0c2418c0927c20574252940114d10cbe01d8967180d01de41e8077065d0cce69f860114c10cbe219848312750a961e7851283fb175c361934283bf0cbc02cc75d077d005615181bb00b20ed40fe891b107a005449d8077090500560ac891b09f204a4176801f107a00ec09d8167017e0da408f8747217a0ef40ff83eb06b6175c81f89b1119640bc00a8fe70836296c50b8ad1130208ac0ca83c103aa3a940b08103207a27c44e041d592261be42b4894f029221742e78803115501660dd82a30076016448d84f9003e0dac0ea807706da30e45f68c6517aa31742eb82ed0e8e42f4601891714c22abc0ef4077923613e441e803b217a1d5468e893b06663bbc03b8d4e828f209426e82a5028d0db6151805906d60754489891b09f220f401d8967180e30345ec8c0f17821d1c5738c050b9e200c2b98ad51a9e026ca00436b85460da648d883d10d61d6c40f83338d260ee43e241df807630e41518c5d06ce34d4614864b0cba173c4018bbb0042012c27e81df0aa213946cd833283ab10cc241845d094a066c2699401012a07521b3c65914390cce777871883ab0b64324866d1dc90166151803b123620f427c8059217a1d5468e893b1dde353c241829b00ef0a947378825028e137202cc2a3123613e400f888d007624b41af9015234a016458e8c17187231747168c4717da300c5ea83eb075a193c47988fb155e29dc69f843119a20d9412e8c650e8e136c9f0854080b30a8c48d84f906be469480a801f037600ec4b3884903fe2bd46038c0d18120e045ec8bc100b24f9c1994059854620f448d886b0eb6207c137835b00b223ec3e487db1156173c1dd40598baa2abc5568d871a7e28545308c9d00fa01dc7fa83c103aa0fbc02c435fa17a0a8a1adc4830d250cce01d89671092301c6068c0907020ccc5ec8c0f05ea175427c87cd14c2007c738435182ea12b4269434b860e48d422d8512868f059c1c2815d024909960ae826485b31174252864081cf04ec0a185d50326039a158c5770af23992140c45d1925042e28282b10136042a138ca771b0e2984a218d0484c70094275901284b712b400941ff922a152a0d4c5d7099241d20cdc4a50906064622e84d881cf332c0924067834a15ba01dcceb12360d442738eef068e01d437393790846067c0cd803b0cea1cf41b684770e261c5400e828109ba41f4413403b89ce0d44675834700324de4211819b033e05fc3738a2910521aac8d2801f015e246c131825700ea0fa477788e100761edc16c80e702ce02fc1de8143024a047c216891700cd039e12c825b0322469400f827111f629dc69f8aad00060c9464e859d03fe2f2c3a38971117e1f2c1048c0517de30240d480e6868f1ca41514271940a2abc5408d350b3901fe1ac807f152e09c213bc2f104ed0d0604a864685c30bbc234849f13de0fc417c42db89d21182119cbfd1882317c5f38233122e34ac577854c85af17b466c82d6858f13a41bf429788d6003c03cc07902ea202a132c0310716329a0e9c387006100ee3738a290cf2074c01d42638bce198438781c084c3245c2a54233a7822ff2112c4cd0465074e0e9862a83ff2ed45fe41f188ce01ca0e9c4a9163d0706a2d864281db179c07686c7046a09820d0c95f11f62f4c1c48bb882f7078c33c84de82f305644a381bb077a081c8dd41778902) (ReplayFast.packedGroup 6 0x1294a0394010e82049435e81cb019a069c71a802b138a27f409c8ccf2816008a0d3c5db084200a416186191b1e502a09ac003017e04a40c4811f0e8e052c46482ed05e20bcc0ac8185038204940668135034e00a4232883507fa0cb46c084da834f005c1ff86cb034e184a018c6bd0d8200c20c4c003002e067408f87470296050c2ea81850312269c53a8a4713ee08c413884db106a0682138c3ff0d96033c86441a1802e1d1c4d38a4713ee08c453a84db034224c420c4231818e40ac49983268343005c3a389a714ea136c014892f1ee9062600180170e8e052c0b582ef05da0bc417983bd02b211240c484c104ee068402d883507fa082c26d90dd14fe2b144c093fb1269068600b84c909820be401281a107fe1b2c0d3ca5114962604562832d0ee624d20d0c2f9004a424a0c4c1891cce04920c4c5d5019a04d671280ff9052406a02fc05f058629141b085bb097a13b42904007800e03fc00c8c3881ff000c1ad40078032000c003834c80f305bc54e807880631294a0040078006048401a80ff1cd6001c01881ff0e8e06144af8c291246196409a8aaf1a6a028c00f41358cb202e453b8d870212502c7148d050bb220d44978209004a1862018c0031cd631c461392ff0cb2061401888fb03420ddc00f804783c63cbc28940318006318c3a38659163202e45578ab514ee34fc08489e3276638a42eb85db0bb2082410584a506c2265c0188bb9008e3dec2dc852a8063000c2eb8b19019a0c8c8f985790061001e73580b901c604d40ff874712be311c7168c29124613cc8da802d021229545418aaf265234cc94d8006826b000c638932b184e4bfc6318c450e8e042452a8a831c4225249284109802e09c207fc0ff0212000c0c283af0269042609080ff034e00d40c48108834f074ca038021046214bc7334189802e000c05c895f18ca311c71687470c9e34d4557802714c2300c176818517da061e2248e668213000c07f810906ee0c6c642803721d6406a084c017000600d463187470f9a3114995837518e203fc09080b91a6a2abc55a8e3514c2335c27b8109034e202c154410985da0b1c01040ff8a32048401a818901fe007c0c381090f9a07fe4af8c648213005c28c81870172257c58e8c6517762fb43a3865d019a0bb469a9175155e176c2ec810914ee34fc71a83910416502c54d82f8830f000c00b80b916322ee46318beb0cba03343e6874725360bb45578ab703fe181c53b8d871a7e38d48828a1f0bb247cc210820b0722265c024818705f211949f0861881ff000c33485cf01fe31c46328bbb071219740668d35155e2adc6c38a1f15c212941bd874101e2072c09940ff92be000c3348bb918c61f340c2828b0d7a03fc70a428b8cd2173ca0087431ba6026a0c4c003002e064c0c48c7118ca2eec71687cd0e8e0e240668e1503fe34d436582f3155e24cc8d88d3f08ca0cb20c4c95f0006005c0c98b1917724cac6318c45071203343e687471a6a07fc42b8aaf155a2adc17882f31b0e01f450f93b51996130413b83b713b226644b38049031204e20dcc2e7072e068c07a880b047206e207fc5d30bae0b641bd806509fa03fa0a9c2e70247383c0d1880a81ff414408a403580320a6c09180348073000c1454035800600d41da813b0296050c01c864d029221ac70789630701014e00b89a714ea27dc876877a8073000c01a8197076a052c14d8153029209346f7801f02b200e400187eb02520bb4435814b03c60b9c1d78e6702e228dc50780ff1166036402985b9077a01140138a05146a0d54291822709d21f0214ac0030309054e001886b055100e64b18166806b0064001835f00060a6c01a865902a600e4613895f1851054e00180350c9e0dd44af8c46806b0a6c01a812390d61fac1e5814502a500d61b48003002e04841b680b90536048c6228c5b265637bc5f582ed0546309c97f87db06ce43545578ab514ee361c69f90cf14c2278c30a8749019e031c01a80250416436414a877c85470a8c14d437b894a1174321436d83a6098400f42a380060084281840d03090a6e00c800305360a8c0a580bf025204ec09283b50eb621ac05381491bde007c0ac87eb028a355467a8e27044e30841de836d140a0f921b6c0cd1b0e34fc2138e8886d7005c84e42a380060d7c001834d0536029c12781211bde007c151836992be0972151c003014e21ac5dc92ff184e03341b38aaf0fd60f2c0a28d87195a33d404d8e2709de186495b84cf00ca0572140c4a505010a6e001829b0546052c094813b024a0ed40a1815914de059c43582e70fd639dc70788b3153a09342e381e106ca32241de4365880e066a151c00305460d7e61c835b92be30da151c00305460d3662d832f92be3172151c25d053621ac4af82a285af0194435875b0fd2173c5208a3716860b7c039856503c23ca42ac825a8547000c00f82a30553383c0c242a38006064c97f8c27276a1e641b3429b800609840c242998d9600a2130c2e7072e068c097412180060482120c2e70fd637c2119c7e905ce08f418583971c1e068c3dc90c6802f000c00b41ff8cba03348ba41d581b2004c0ed849283830e6409a41b98026171c45841a383b6114c24b419b81b21252088c397022201346f640a58eaa0aa423c80a4831f03041e9415d8d7a134a0a3c09509b104765f38bcf18be)) (q (ReplayFast.packedGroup 6 0xfa41998a05005603047a5819f064e073400d8b7f13ee02cc4d385d7094a01941a0810c80574a747ef80f106ae0562006c2ef05da0ef447b8158800b00d40ce8021000e02fc08f8747027604a40068005052a406c01588290bfe1dc4029402b8006001c01a811f017e173c010864b0e8e04ec094814b20360b9c011882903260494066802b040a00a40ac80310bae17f425287390e82163487585650916076c14e803307e60ef41d480392352036422580f51b9a0464123403987be1a7405b8f348067005c1938163126900c60018017027604a406687470296269c7f38a471266185a014c2e71c1e0e5c0d1802901e900ae1948d810ef500a611c8235219a026c71391e2800b000c00b800d0b9e001c1da8035033a008432580bf023e1d1c09d814b000a12e42ff8a611506258c0b38e0f05b60802002c003000a0614011c13520350016001800d000e00d40ce80210c9602fc08f813b0326061400b87472036383c414885d21a200142eb84e905b1003600180170042192c01a8007027604a405f814b02d60bac17782ed05e60ef40ac80230f9200ac26084c90c1a1dbc3b8802902ce07cc006816307ed00ae0018007006a02fc01080230f9204a4176815905de0ef446482eb0b9e0ed4325802b00620d2c0258563055100c600180170c9604ec094814b03260494066802903e600345628a4b0062185a014c4492036383c17383971bb60f5c0d182ab2199008e0018129004600a40c282ed02b20bbc0c383bc8053000c08f83b5005604ec306814b024a00a4019818480530bcc1788d0314fe260419680c907fa00a2019c2f308ca05fc54e901a8057000c0a5882912c6406c0b34023800604a446483b5023e1d1c09d814b004600ac3ba8a7d1b3e185c4b186bd02ce00dc0188192805720a480d80388047005c001814b0c160c7c18e9089158a00ac49a40218006001c05f8035023e1d1c09d81290042052412687cf004600640ce803306ee007c03485d30baa175c0a184a5049604941c2816705ce01940d190511016031c420883f050e3cf47b240c7894a22c41568115061d01a600b83208067000c08f87cf0e8e052c0b5888d033a0ed401985db0bb201a406382090722033c10581a70d920be2067c3ff0d96448a063cfe31a0901a60018017111a05ac0a583b50066175c2ea8143094a17642ed85d30f9e1d1c0668605024a0ad47ea815900d21dd40c28ccf1ef6078c56385c70e7a24d42b283e907e60b940cd83bc80d3005c06680cf106a20cc1628025137a38d41148a05167e0d540d881028067005c3e787470212216413889a721a20dac51a8a830d9229d441a80c7081e3414104805e80471f3c3a3813b0066008c00c83b48067232418b83191b25008e00187cf0e8e22f409d88c902122a0c2078a3505da056417783bd029622340118f7f1b2620a4102896302ce112473381b88047000c00b82ed02b20bcc17888c90f9e1d1c09d814b02d6030406780cd063e0c740928f5d21121b24562805f106a00348d98fdf0285008600c8035000e047c09d8129017e06741da802306ee007c03480210ba617542eb81430cd2129484182d906f63f5427e8501024a04540098385209611440b340218006005c00f83770e8e04ec094814b134e29d401081e90065008600180170e8e269c4fb814b00420dac3b889630656059c1f483f305ce124422483bc8043005c06080cd024a1a0c0258021054a0544274814301e20b72019c003002e052c09d8747134e291c01989f7157e29d45308a83003e0d0c09480e706d603dc0f992e1001903de1bb87471006406c70782e7105221743bb8f4306c5039e001814b02d6033c06682c51422258c1c640698006173c08f87470276052c46482ef05e20bcc18b8319062a01a43e48189106a36440d084b901ce059c1c281250d060a9420080f681cf0a242b280e70779068600b81dc8313000c08f8747029600ac00b8189158a24d436580291b21062653c8a4b0ef60a6430940698006005c17783bd062a0c6418b82f305e223243a3813b0296364c0348029106a136c53e8ccf1b3e2b1c3098ae1001a1af4073c0370ab602864058e0e80d3000c46483170632052c3658613149a333c681802b9052406c0c240238006005c01a819d000e02fc08f8747027604a40a58069004620d41fe820b064a27f44fb81ab199e269c562877b0c0624d2011c00300d2001c01a811f017e04ec01583b5033a14643a38129029606144b1901b026a049401180e70bae129405040e7802e03344d3836b13ee1dc474740238006005c09d8125019a052c0b581430baa29844d38271138a29545238033058a008c4eb80e727c904d617383af04d90286a0088410ac901a60018007006a047c05f813b00561f240ce87470252052c46482ef05da0ef40ac818520360b9c224839704da3d942488497024a01c41f481cb019a02840228b1b02721b2c4e280691a7e45e2034c003002e0bc4179802905da056417783bd1192146480d82e708920e5c4148deb1eca125c15881250ada072c4e280cd004604e2015c003033a047c09480bf0296062409a818500d200ac41a83fd04160c946c08d0280d3000c00b86690b9e052c1ff86cb019e09c419385d70356129456294010e8224d42b2882905ca01a2015c003002e19a42e785190e8e052c0b581a10bae) (ReplayFast.packedGroup 6 0xea4265883f052d008e23c810c8013000c06481eb01920014034800904ae008c3e680b901ee042c38785e70cc235a46db86411ca203c42748113140a2a0c4c28cb7044e21744b5899512b62f9c2158d7c8227009c4b58bfc821703dc00480c9000a01a40118113155e34d44b58c410f86194c0f1810b1845044e07b8009019201a403a86ab022617749604113802e02e44b5811c81ef0024002806904ae008c07b841f002e000c3a387cd00ea02e462285dd15fe29846138aaf1a6a195c5dc81e3021707640e240f780060bb43558bea819300640044023800600641b74009800606d40018185001201a400282e7023205145ea8023088611fc03280cf185203dc62386531a6a2abc55a802719ae300c92880b700f221740894023802e05145ea8b1d02321d1c3e682e7001202e400280c9140a2abc69a864b0046311c0708c291c322eec21b817103c605ec733801117da46941f4842b180635f41aa80f104524a740d980c100e60c9c14489fd13ee333c6a589a71c8a178c17040c9963a1d1c3e680b914ee34fc0138c0300222eec0a38c4724aa1984070805118523864722865f156a2ab44f180c903d2042a064cbbb15360324176820503722fb2085c0170e8e223417c810b219e2984179827700be12f427685550945051e32b81471a69042e464810a828f005c556807d156a335c3a387cd05ce02e42ee8657134e433c699863305da2fb41bf839709e6068c050c0a1185105164af8008826b22c403585cd05064974159412f8ca6020208cc00900d207fa089c4d3001e471c253846b19cd01463308a9d0dd2078420380510e79042e23482091d59031e330830707da031a084c5cf1c1e398c10040238cae194c5dd8023185100460b8817b24b900260018069000a2f4c6318c71036a0614008866101c2309c0048a831516335c69f8a0d156a38645dc843702e2399c5f583e908560bb46be832701e2030494e400980060014034801101c203dc63187470f9a02e40048867057a0d8c274822b017a2faa07bc5e708fe0194252814702050026001800500220384613806918c61f343a3840f12ca2f4c05c810b142a03dc5688a071462042470c83631772002421b817102f6399c5f583e924ba10ac6be8c01035e3c0a085c003002e19843a38b19017228145578e19177210dc0b8817b1cce2fac1f4925d08560bb46be8c0106aa03c4114929d01820c9c4fb8d4b0216269a07bc003002e001400880e1184e01a463187cd0e8e103c4b28bd3163202e469f8a1501ee04245068ab91c322ee421b817102f62fac1f4925d05da0c946008a610412042e1d38f0281ef1f3405c8363044e03dc0044109800634fc53b800500220384613806918c61f343a3840f0cc225945e980b910ba252c0848985044e00240738beb05da45f46be8bb901e205c4798929c81cf001407082e7072e10dc05e80f5012a081456b8e331a05002600b80b906b2039c6ae800915de0bb41164109800613a43d280bd25f22faa05ec661017a026c6e992a481cf000c00b8d3f14ee1d1c3e68b1901720cfc1ac8a9304ee29849258469041220e46814011800601a463187470f9a2c6405c8005188a039c0848d35156a2ab466b8c9d00fa3c7c27b89850a3a25244a58227088611fc03286370c6203c446485df0a9a2fac008825f1e79042600186570ca62ee40118c268207198416c40f7802e000c37e894f085611042228c0117d60c1c6ed40e7800613a40348c630e8e1f340028c45270619d42e7901b004608044148bb90972195c3ba8cdf1a69038614592752035033e33a8e0f20b6202a018c80b115622b42e3803080d3000c0348c5b12be25b44b58c5d181a033c62b4069800600149be81b5030a21ac6f787eb05ce39dc707825d07ce22cc54e884112be01a42e381e106ca309c9c88c450fb6194c47d8aad193a4dec06ec3af01c2399a067c7eb10e61c847e182e7119a22cc811851a818f026c05e40b787520d42015c86b005502ce236882681071ce47ce873d0a1617340f084e1215a18aa034c6610fd617c44358cad0796051495b809b0226190a030c7eb105221ac8ad40538106004a01ac7eb0cea173c27f83ab006a042a028d41b0135012e2568168806b350408988768067171c0f08364800f001c00d403185be004a015c5cf0fd222aa002c003000a00ac05f8031033202c400b8003029604ec03a86c10bae047c3a3814d105604a407580330436056417690d3145a268c4d890d10292367c6678ac5088e24d428683f315c20dc4492844f1bc2064c1d780608063000c015814b000a06d415b80ea8057000c002802b16ee30da015c003000a07ac002802b18ae000c4b58c5a805700ac01886ab003d00c600b8005006200ac03a85d704ae02e401a896b18be00cc08e8aaf1a6a107c0f24035802e000c03a85d70172318c3a3803317d60bb44d38aad1a6a107c1ba403380060a82018c7930057000c00281b480370e5c00d4021800e04d40e14007872e001a00dc241009a08f409784531d8d001e185875d01b900160038129027600840028377003e006c0a4824f0c9a050c02383468037000c002801f000e04a400d8167070a0144092401b800a007c006c37702a5001600c80030042001c05f8035033a00140c28017027605243268143023e093c32587470252003473381710856)))) (q (q (q (ReplayFast.packedGroup 6 0xef401c81490296009c54189c507e60bbc08f816b0eca22343aa883b00ca00f40228033024a033419389f713fe06ac6a58d9f158a06547db815704de134c40f86bd0aca2174864861902260a2446285d90986017441b8181151a04e409989bb03d2147c79b81048067001c41d866d0065011641d84a5087a0564018848b04a900f6003883b0c96093c019cfd50fee456c1d78286804b00bc019803d01c6257c0cd817f02a2058c0a38145045a01a413887d511f62abc55a8aad1b0e34fc50a8f2d13c601f459b8ff50e9a1d3c357894d008a0fbc2758025030501167fa82ef03363a94131828d023900f614a800700731fd42e7883b002215140ed84ad05ca159439f4033852a00cc01ac95f02fd00c6032845d094a097c26c809508da192408b8031022900ce003883b0066019422e802f12be05440b181470faa196447d8aaf1a7e01a4177816310761fdc17384290a76004445a81db042a05a40668e8f064e08141f48795092a0d140444033894a50042a282e50ac900be14a802f000d00c6405803c805f1fdc07c847f08861d54032801100960bda00dc5591e7a125a008c83b0061002603c8ad91252207c40e81f9055a0a0c23c840700a5001e00c8295000e06ec0ce8197055e006a003c01900120ed40088007052900460088009017e001408f87cf0292042c14a401180220a52010c929073a0942008c009076a06d40088007800e00cc1de40078012001c0a1826102b200240a58129004e28143ff8125000a008406e40078012001400383bd0bce19841ed802f01b221ac0288173026e0f1c04d8038805f0364841887700260c0c16f904d048a0b4c285802f04fe0452003c009029604a40138a05000a19842f387eb000e00d40ac8fc507ca03c41138643013e026c6418ddf05d100e6657873d0e7207840ed85cd0026497403982750071008e063844902f2141c9eb40118012047c1da81b50046052c00282e70122050c37c804500220a7454e86e903c2101c067849904b20e5c054823a808b008c00481430bba1be405f87470252052c0b58005077a0bbc01383f304ba069c0d78a8314ca29d455f89f7142e13dc684820b0412011435e9219022606640c488411066056c0b0849f0942406c14d82c3057a04c40a440458012052c09483bd004e29540a18023000a033c02281490b8e15840404091836a0b9c002866101e6014403580d9026a202c45181370f7501ae048886f00d503ce0048005036a03840a482e7023e0ed40118129017e052c0b583bd07e603dc0ac80f3024a05ec1d794311cce040c1438cc721d60a5a079c027140a0f9411587471506103c177917d01e60d742f184bd034e06c44fb8a9b0191040e00483bd029604a40138a0502b23f1407883f3000a038433082e7023e02fc0f1817b075e3e7473381b3050e1c3454e829681ef00240a58129004e2a0c00286610bce0b9c05f811f0e8e10dc05e8397210613a440587ab044e03d4073820504d229fa06ec2ed0fd60b9c0a58027087a28141aa8357225e089c0788125013e19e40bd943105aa4a72041c005010603da011c00508fe110c00480650046040c12f8143077a011408f886b0eb600240a58129004e281400287eb000e2d0c0ac87ff01b90116004814b02520ef40138a8314aa050c05f80050e8e033c0228149108213cc92887ab1292089c15081590ff2037606e8124808b002405f8747029604a40138a83028613dc52a8a35140a0bbc0b5800505ce033c0a484f324a21eac42e894b1292089c45885b9054205647e287f90a9a03c409284bd0cf2345c022852485430b9c1cb8f3d1bd603d41b984910346046c91c425f80ca097a019c86b05ce1fac73b88b300662a72081c47f020504de90c82e5080a04da14ec0090286177405f8747000a0044173901b024a09640a48fc7015221740ac84490269020e002866108fe129414082d901060dea011c6610bce11fc252802300ca1cf42698aa50c8505e6183835307da4eda00bc01702f10a6e00b83c48257005c09540038006159a14cc01706110a5e00b82be850f000c167427d8006138a06dc01701b503be00b80ee816b005c05a40a9802e02a213bc0030c11062e00b818a84e3000c9c141838006060a136c01715fd097600b903e84af005c16e41ef802e07ba125c00309dd091e00b88588463000c97f422d80064caa10dc0031ec9080600193b283e7005c7ba41eb802e14f20f4c0170a4d0796001837483bb000c0f541b5800606d20cac017032907660019398839b000c9c841cb802e41da0e2c0172171070e00b91048383005c86941b9802e42ba0d8c01721a106be00b89b0834f005c4d341a1802e29820cfc0171d09066e0018b188333005c34b4189802e1a520c3c017129d06160018bea8297000c0a5417f80062f4a0b4c0031771058e0018c3682a7000c63441518006318a0a6c00318e1051e0018c26828b000c622411d802e0f0208cc00318b5044e00b893480d3000c60040238bce0194034807901b211c401140c9906a1312004c0030012316c064896b18ad032600c80c88217406c93a80ce807300e41ee8ee513b5040e1d4844300f201a4153800e81ef11fc3308103094a1cf439c8f9d210a07842e3897f0a221dfc31540c9800600241a64069925201a403c925d0d3a0f8413e830d00e611b425f800e80d3) (ReplayFast.packedGroup 6 0x2ab453b81a1193a01447cf8229084227740168c291c52341441a91de805b00b402394631c1d014655a8cd713c631746328747187202e455781c30f9a2c74446842b087610e40238c2904d6165c03f404780061294a0084150ac9011600184a503c60e9433681770e7900a60018027017201740a88069029a04640b187cd052a06d44b2838f008e05a432e88fb155e29dc02292431a0608c41028669005101160018ab519ae278c5578d8714ee2ab41c7804702d204640a88747029a066c02285d70352062c0d082fd01fe051c1258201081e032c149805e8063000c028838f0061017614a832f03fe000c013802f071e06d44af804718722eec32e88fb155e2ad453b8cd70e8e02e41738053248612e44918669021100be001838f05fe02c4735804707da19a4017802d0202026c3234053800607241c781a3105212d2028c00308ba19a4841823f05b10116001838f008a05dc145404580060e3c414803182ee00c201ec0030bce19841a79083007a3cf4228870d195e4d0427886e5042e47b201ec00303920e3c2f38661069e09247748071010a13c42ae809a804f000c33085e7069e00e40138295036a0e8c23182e7006a331c07a82cd0692026c01686d120c500e6001821d042648640f8403580060b9c23183a30cc2179ca1e84d113ce1734372808507f6076c65788b1219a03d2013c295000619842f3908305fe0fb4021809b00261b942df87388047000c03283a301ae0b9c46c8f49060a07ec23686b70a6e03d200fc3130007000c00f81dc80231f44329801108ae23ea00fc0030b0606d2002c0b704be004a001c003003e37bc00c8003003e0ddc01c8129006a04941c28167007a00e40948003006a04941c281670046047c1da819d00a2052412c80bf00060ddc00f82e70346050c094814b1016001401383bd0892011441f8134800b13cc3e780050006007c52a8a8301022614221847f044e097c1504051800a04a40018125070a042c0b34035806a0a5201cc12100060e240e9803500722eea022c4490b3500e6001838903a600e401ac2e70006007c733817103c63cf457c85c70fee001433c92330e8643ac4584023833a000c00f803502520ed41a38003003e0ddc01e8003003e0ddc0238129000a03840a4811f017e1f3c3a3814b00460de40138a83081e0fcc177808305ce068c0b5880b017a13a415e8cb7130a252c11380e714ea352c0d381951f6e07b41d340358242000c1bb8035003e011c1c480a30073257c0b4403584ca007a017c4fd0a023cf49eb40038032000a015c8730b9e05b409f8edc804b1f5407740118faa09b2003c1e70e1e348400388cf0c96093c320802d053d001e1d881f680070a54001819d07a2001a001c295000e00442a18007005e000a008c00700061f7c0084009829a07344af814502d22b040c24003852a000c00385430055000e14a8003077a052c094802714aa047c1da80390012001c0ed8025029200d40a186f90bba13cc2b480810c7204ec325825901e2137c17381b300cd00d60ed8711006a01443368f7b021e1cf42e682e7036609f201ac71103b619840444025877a052c09483f305de023c003821f005a04ec0a186c1149e00940924003852a00e40048007000631940a68bd518063e3401383f3155e00d461487d50066386447d8c391776192c329817b188e49540878155231a01b417b4035829a023c2e7821f005a30e462386c1149e030c5dd4003800600d2016c1db0b9e014a001c03903b6023c00480070eca0174177809112be066c0a881630bae024c0a387d5008a00cc32c81c5028a2abc3a2874f0e22361c0fe883b005a05a41d8866d021e1cf43238003012a0594288402d80662abc69f80cd005a3a3c19384c305220cc44f0820e812720ec80d409183b6087c4af8151028e01140a282770e22022626f873d0dd2019e3aa82f680bb257c03440538e2219a43a040518276052c092824f2101012e0a88145028e01163ea86531696020201cc2950057012c0034009800e00243ef80390752011402884ad02ea00ac033809e8057001c41d802a80a30144033805d08fe014a033c7df088609e202ec05110ee024402287df094e0172028c8770fbe1d4c2e7806701120142033c3d50125014602883a92492129c112823700cd027e086908d1959024e11781a4812321dc3a987df002601141d48091012615c2048c7df0ea611ec16588ac81131a9c2b2405d87521d4c04984d880a721dc3ef827900a21f7c2e384a700a60b8c2b2405387521f7c0a784d302de11ea028c52d002501163ef80450ea6263c22e84a505020ea4811801302ea02dc086848b0aca4d5c23d93a2808b11741d4847f0cc20844310403980120a54003802f8fbe143c41d853b03ea3fb2004c009052900962e780c28013009400383a90eaa20ec03c821901b2002456c880b034a02dc24080a50ac900960178007004a31945ea8c03052a30e41da814d004e2abc0198039185100ce3ea865911f500960178025077a0a54019813b028617540a58129004e295400380390292193408f86af0dea1bfc50283f305de25340228125027a293c35e873d03b6012e3fb8010808b019409d81490c9a17540b5804502b215343a684bb0fee399c13c81f3002206fc0ae4045873200f63fb82e703460042019c13b08ba129431680070252)) (q (ReplayFast.packedGroup 6 0x195c0168c390d823814050402d80062eec32b8c65028231743e685dd0e8e2c740e482ff111a0ddc19c8f95008619d42b68c2909e600b492892d31f8e07ac54484bd0dee0bf417d8a3914b60edc4c68a43025a16ec294402d85ce409200ac003004a05041738053005e041c23180e3002a257c6328c5d185201bc61c4025800605041738053005e00041bb803512be31946238c5d17761d1c3e68657004a38b461c802d1852248c7bf91b1024e2954994402d85ce00041bb8122804b000c3e6874700020ddc01a82e70346072417f80b908fe03b419c802d0086006c3968c2909e600e453a8d070f4e2174458858b0b0200943144039800600041bb80ed0f9a490c68184b9040a18a407a931b0472157c0be403580060b9c0f18c8500361204949402f80020ddc017806700e10076001806705ce179c330834f007200d407a8cc711160d2400e81db09be02aa033c0030cda078c7338c8500ce071c23992930b9a3354858407192be080a033c0030a663212017c00302820b9c000837705fe00f401d8053034600bc1f68009007e093c4af8c6518ba30e44918bbb18521d1c3ba8a7d1b3e019c2eb806f8d823812033c00305fe0fb4004809b007600f400580670d7a12040c78e8880cf000c00582e70036019c237817d01d206f4036cb87090a35e2033c00325264f7c039405b800605dc12f403f800604046e6402d80060bfc02184cb01da0b9c40184d70c5218840168337066a03d429c8235010e12bc25b88cd076500b600180ed05fe010c26584d70c52037c25783b3119a3a5425b84fb07b23cf40db80128023000c182846d11aa01941738f8301662074164883f0435002600193b707b10006000800900221e4c0ee40118032002602d8069000206d414a814d00ce002401f8003003e05140a38653033602e408c87db11f62abc5568d87193a00440c282f5005a3f140b480fd08c6058c11682310342399430a8489031a0342008c00305fe1fac11e92e305ce277c0ef40098006016c03381b5052a000400881e500d208cc0c2810705ea002416b406780b60a540da80690002017c0c2803f014e051c031814d02321f6c47d8aad193a0f941138dbe80c7000c32c865f02c6118c0b4405f814e00ec026824080bb1fac173811100b9015e00187df0ea60e7c02b822101aa3b6423d403f8fbe00fc287878500ed017600189df1de9016e000805b26fa06d2013c003060a11b401384170131016e1b4800080ab000c0d282130a1100fe0018753044500de0ed84ad04cd004600180412035000601f801100aa0514000803700d207740b4865700ea17740a981510fa209ec0c280fb05ea02e447d8aaf155a01740d04055806e000420f81dc802300dc01f815100d200040ee8153033601d4025805500b6051c0c280110289017664e807d051d016e0f1870f0cda1a1c7bd8ca52455015600181e3074a11541608e128097041c001403f806e00fc075401185ea004201fc583000100de00c8001852a06d400181410001009e001846d0175009698d817c8017000c1c7806f03c2122c77485591e79000614a8003004e02e4000815100d2053408c81450e8e1f34005818512ca054c016816908c6041c1168025028d00b632b8c9f0ffd002e0018001023205443e68747004e05140a68069033602e41c7802d02c608b40f288fb155e2ad45568d8714be068466b8d3700fa062c17e84f7036a072401f800b07220edc51f83f9006e1be40d4818710ce0d642ab815f00a900de0018151028a1d1c27b819b076e0fe41c881e5045a05dc01b805d03b100de3a384f7006e05a4665835910ce061c37a8097203500fe27a91b912924172016c003000204640a887cd004e05140a681b508c605a432b88fb155e29dc016804b0cea0ce2016c1510f9a00b2000c003004e02e40da895f12d6319458e8c47180631743a387cd00022fb401f8bbb08c6041c7168025185100fe17a80b90cae03ec47d8aaf156a2ab40d08cd7193a01f42f0912f1cc20aec21d8229087e1e9c0318f928003000c4af8c5d18ca1f343a38c03004e311c0da80b9071e017c7168c390c9e23ec5578aad14ee37448d8818b2816130449180010d7a012401f883507ea044a01fc0b903420bf46c38b1d007e0a6444b8bba809305dc001400181721f3432788fb155a1d1c0c58b1d098207a44ea8997155e068417e83b700fa2ad466b8d33098e29dca058ab7143e37446c38475006e2eec000807b00ce016c41a83f503a20124089860f0271019e16186cb007d000626384c10c9e00041ae8fbf009206b202fc0470369017637a81ce80a3000c33a80c4808f000c1c7803385fe3e540e48a9d05ce068c25a402d8006110c23f825f1e7a0e3c17f8f95153a3ba4014c00300ca110c265846b0766034c19e40278172009c0148295036a00b40a880690232058c0c2874705ea00cc5578051008d00ce0018d35006619740a3810702d1011e00f818505ea04640a8874702c605340cd80b9155e2ab453b81a1193a0f94114842113ba011c0a382011c520a4c8ef404780060e8c25281072802406c2088564805b0a5401480270172257c6328c39180631745f6874705ea011c557802d00a3175c0d04047800634d4019865d1852041c5dd402d803e257c601802917da0bd462e8c650f9a1d1c58e8027187206d414a80b9155e) (ReplayFast.packedGroup 5 0xb200dc05f00ee006a007c00100ca007c2218159077a02fc02184cb08d620fc00780230052055c1f48a751a963c0a02ac00102d500fe000814a802700fc009402180e6015400f806a8007000c03d805d1539000e00180d900f6017401040018002160c03f4001852a007c000805500e606d4035c06305ce07540f08a9d00d501ce494844b050601ca03fc01903b9000e046800280fb0ae4001407b84e6000a03cc1c9000501de231800280e70c4400140718282000a037c2430005010602080028087010c001406d9c3e000a034cf490005018e6b7800280bf0e3c001405d81ca000a02cc2ff000501562018002805f0884001401f8746000a004c3a50005001600183a90602102c03c80090aca0694007800508d6094a00ac4a5032100260018079050a2bc43b19119107e0272000c00100120772000c5830001002600c8001836a0a5400f8015001200041bb80330406257c017403380060b9c3f5810708c6399c64292930b9a27e43708877038e073a00fc00300121fac173801f014e013415c8b6a805f06141c18168803f0054000837700cd005614a800900be000c17f87eb047a4b8c173808b13be3ed49248058801b000c11e808b2492000c020805c80130a54001801f00020ddc00a819b02a201a40a6802f02d20e0c0c2814102321f343a3800d028e197c0198163046200240a2822d04e2015409786f914aa2c1c0e5812b14ee1afc17d820c80ab000c17381a30392002c01cc80b1fd10026001814102a2051c019816305ce068c0e4811905fe0fb404d80090bae202c4588829153a3b44702400980060bfc1f680090066015402d40338066000a00dc00305fe010c372833901da00f417381a300361cb401c8f13002611bc0be931b00d900e608d8e8323de4eac22c817c801b0054000802f02d20e0c0068184805f000c00a814d00d2054400083770172012c0a387d5005e061417a814102321d1c231806300ce05141168271033e25240f5402f800600540a8800106ee01a402581470faa053405c8463007600d40318163028a08b4138812f0df2295452c8a771b0e278c66b8b3703de000c00f814702a2066c0a0811904621d1c095820c804b000c01a800b05fe0b7c17280250aca01cc1338037091a004c237817d01d20cea012c4a704b50056000801500e2000c0128015028200bc083895f18ca300c5f68c4718ba30a417a80da804b0054000802500e100b60019293287a35bc66382d10e3d00960018015005e00041bb810708c6399c6428417252612042e681cf095a02b4239401580060504173802f00020ddc02981a3004a00544af8c651806311c62e8bbb0bba))) (q (q (ReplayFast.packedGroup 4 0x184002400d9bde0012005c075052a002c006800f009a000c00287eb003e0b9c03e806d1166159401b8876801f0b5c002400d801600140048032801700140538045009a12943f5801f05ce01f403688b51166159443b81db2301000e00c8295001600143ad886b0005002e14a80050fd60b9c006804122b622d42e6802c800b006414a8071052a0084000803f000a002c09d86c1023e02fc1da819d003e0b9c00781430df22c1c00881230291003e01f8001003e04ec2eb86c1017e0ed4007820700ce004437a80131c1e406ca00858d0059004e000813b0292093c1234011800200fc02a85d7017e1d1c10381af14c61b041de801703722174432886702b6057c707835d029203243e781c0801f0004173801f027602fc02c8053034600ec1f680130292093c702400b800200141da800b02861be42ee8077023e02fc3a38047016a042c12c400b807a007c00e4005800a000400f800b040e0564007813b023e02fc3a383b5033a012400881430baa00540928193006e03ec40582571c1e13cc0a44015800200fc02591b302910046032801f0092019c22e84a5002a016c269846d015d002e007805f006a01e40058049153a00c401b80250071003e0028001076a006c23f8443023e02fc032806900a205243e7801f001e23540088027107e) (ReplayFast.packedGroup 2 0x1bc0048033000200fc00780030276002c3608005000e029c006c24d20d2292c562811307d200143f5801f05ce3214031804d03b601f443b88b2800f000401f800f001a000c09d800b0d82175c002864b00de00240538007049a0044060861714962b1408983e91909004600481d703ee399c2258066801f)) (q (ReplayFast.packedGroup 1 0x43a987df000e21cc0159137005e013a003c2950002015c002400180320a5401f8001000e003c001813b00161b04006800510d6383a003c003000a) (ReplayFast.packedGroup 0 0x81dd0b0606d4000c0050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466246 : (runProg 6 (evenMask 217) (s2466246,get4 s2466246 0) p2466246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2741 := (m.upC 52 1 [54, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h58 h64 h84 h112 h117 h122 h123
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u84 Z2691 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z837 65),Z3570,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1505,Z4088,Z1505,Z1505⟩,Z2121⟩,⟨⟨(R u71 Z301 71),(R u117 Z2845 117),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u117 Z1043 117),Z3784,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1614,(R u112 Z2266 112)⟩,⟨⟨Z495,(R (R (R Z3100 u122 122) u123 123) u128 128),Z495,Z495⟩,⟨(R u121 Z1249 121),Z3919,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1777,Z2401⟩,⟨⟨(R u6 Z635 6),Z3324,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1382,Z3995,Z1382,Z1382⟩,(R u70 Z1941 70),Z2570⟩⟩,⟨⟨⟨Z35,(R u117 Z2749 117),Z35,Z35⟩,⟨(R u84 Z886 84),Z3613,(R u84 Z886 84),(R u84 Z886 84)⟩,⟨Z1526,Z4107,Z1526,Z1526⟩,(R Z2164 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2892,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1097 70),Z3835,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1653 1),Z2305⟩,⟨⟨Z526,(R u121 (R u117 Z3142 117) 121),Z526,Z526⟩,⟨Z1283,Z3939,Z1283,Z1283⟩,Z1820,Z2425⟩,⟨⟨(R u70 Z677 70),Z3375,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1411,Z4016,Z1411,Z1411⟩,(R u7 Z1978 7),Z2607⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u117 Z2783 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3689,Z937,Z937⟩,⟨Z1550,Z4128,Z1550,Z1550⟩,(R Z2217 u123 123)⟩,⟨⟨Z421,(R u57 Z2924 57),Z421,Z421⟩,⟨(R u71 Z1142 71),Z3874,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1701,Z2335⟩,⟨⟨Z564,(R Z3208 u128 128),Z564,Z564⟩,⟨(R Z1321 u122 122),Z3957,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1839,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u71 Z727 71),Z3427,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1450,Z4050,Z1450,Z1450⟩,Z2040,Z2643⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2812,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z996 84),Z3735,(R u84 Z996 84),(R u84 Z996 84)⟩,⟨Z1575,Z4155,Z1575,Z1575⟩,(R u112 Z2250 112)⟩,⟨⟨Z460,(R u57 Z3003 57),Z460,Z460⟩,⟨(R u84 Z1200 84),Z3901,(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1742,Z2363⟩,⟨⟨Z599,(R u64 Z3266 64),Z599,Z599⟩,⟨Z1350,Z3977,Z1350,Z1350⟩,(R u117 Z1886 117),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u112 Z781 112),Z3495,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1477,Z4068,Z1477,Z1477⟩,(R u57 Z2080 57),Z2675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u117 Z2727 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3577,Z854,Z854⟩,⟨Z1511,Z4092,Z1511,Z1511⟩,Z2128⟩,⟨⟨(R u71 Z309 71),Z2850,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,Z3791,Z1057,Z1057⟩,Z1621,Z2273⟩,⟨⟨Z503,(R (R Z3104 u122 122) u128 128),Z503,Z503⟩,⟨(R u121 Z1257 121),Z3925,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1784,(R u112 Z2411 112)⟩,⟨⟨(R u6 Z648 6),Z3328,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1391,Z4001,Z1391,Z1391⟩,(R u70 Z1949 70),Z2583⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2753,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z3619,Z913,Z913⟩,⟨Z1533,Z4112,Z1533,Z1533⟩,(R Z2168 u122 122)⟩,⟨⟨(R u1 Z379 1),Z2904,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1103 70),Z3841,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1675 65),Z2311⟩,⟨⟨Z533,(R u121 (R u117 Z3149 117) 121),Z533,Z533⟩,⟨(R Z1293 u58 58),Z3943,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1824,(R u112 Z2465 112)⟩,⟨⟨(R u7 Z691 7),Z3382,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u84 Z1415 84),Z4020,(R u84 Z1415 84),(R u84 Z1415 84)⟩,(R u71 Z1994 71),Z2616⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u117 Z2787 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z978 84),Z3708,(R u84 Z978 84),(R u84 Z978 84)⟩,⟨Z1561,Z4133,Z1561,Z1561⟩,(R Z2222 u123 123)⟩,⟨⟨Z433,(R u57 Z2928 57),Z433,Z433⟩,⟨(R u71 Z1150 71),Z3879,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1710,Z2346⟩,⟨⟨Z570,(R u64 Z3219 64),Z570,Z570⟩,⟨Z1332,Z3961,Z1332,Z1332⟩,Z1847,(R u57 Z2496 57)⟩,⟨⟨Z735,Z3437,Z735,Z735⟩,⟨Z1456,Z4054,Z1456,Z1456⟩,(R u112 Z2048 112),Z2647⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z2830 u53 53),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z1001 84),Z3746,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1581,Z4163,Z1581,Z1581⟩,(R u112 Z2254 112)⟩,⟨⟨Z469,(R u57 Z3013 57),Z469,Z469⟩,⟨Z1213,Z3907,Z1213,Z1213⟩,Z1746,(R u112 Z2368 112)⟩,⟨⟨Z610,(R u64 Z3273 64),Z610,Z610⟩,⟨Z1360,Z3983,Z1360,Z1360⟩,(R u117 Z1895 117),Z2547⟩,⟨⟨(R u1 Z798 1),Z3503,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1481,Z4074,Z1481,Z1481⟩,(R u121 Z2096 121),Z2679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u117 Z2733 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z872 84),Z3582,(R u84 Z872 84),(R u84 Z872 84)⟩,⟨Z1516,Z4098,Z1516,Z1516⟩,(R Z2138 u58 58)⟩,⟨⟨(R u71 Z313 71),Z2862,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),Z3816,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1635 u128 128),Z2289⟩,⟨⟨Z510,(R u57 Z3112 57),Z510,Z510⟩,⟨Z1263,Z3931,Z1263,Z1263⟩,Z1795,(R u112 Z2415 112)⟩,⟨⟨(R u70 Z661 70),Z3337,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u84 Z1403 84),Z4007,(R u84 Z1403 84),(R u84 Z1403 84)⟩,Z1958,(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2768,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z3642,Z924,Z924⟩,⟨Z1539,Z4117,Z1539,Z1539⟩,Z2191⟩,⟨⟨(R u65 Z402 65),(R Z2909 u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1116 7),Z3860,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1682 65),Z2320⟩,⟨⟨Z549,(R u64 Z3173 64),Z549,Z549⟩,⟨Z1300,Z3949,Z1300,Z1300⟩,Z1830,(R u112 Z2472 112)⟩,⟨⟨(R u7 Z703 7),Z3388,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u84 Z1419 84),Z4025,(R u84 Z1419 84),(R u84 Z1419 84)⟩,(R u71 Z2002 71),Z2621⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2792,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z984 84),Z3715,(R u84 Z984 84),(R u84 Z984 84)⟩,⟨Z1565,Z4138,Z1565,Z1565⟩,Z2227⟩,⟨⟨Z442,(R u121 Z2941 121),Z442,Z442⟩,⟨(R u71 Z1156 71),Z3883,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1722,(R Z2355 u48 48)⟩,⟨⟨Z577,Z3253,Z577,Z577⟩,⟨Z1341,Z3967,Z1341,Z1341⟩,Z1851,(R Z2511 u53 53)⟩,⟨⟨(R Z763 u48 48),Z3445,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1460,Z4060,Z1460,Z1460⟩,Z2060,Z2652⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u117 Z2836 117),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1006,Z3763,Z1006,Z1006⟩,⟨Z1585,Z4167,Z1585,Z1585⟩,Z2258⟩,⟨⟨Z474,(R u64 Z3057 64),Z474,Z474⟩,⟨(R u57 Z1225 57),Z3911,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1752,Z2374⟩,⟨⟨Z618,(R u64 Z3282 64),Z618,Z618⟩,⟨(R Z1372 u123 123),Z3987,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u6 Z1918 6),Z2557⟩,⟨⟨(R u1 Z811 1),Z3522,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1487,Z4078,Z1487,Z1487⟩,(R u121 Z2104 121),(R u84 Z2683 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u117 Z2742 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,Z3595,Z878,Z878⟩,⟨Z1520,Z4102,Z1520,Z1520⟩,(R Z2143 u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2886,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1089 70),Z3825,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1639 u128 128),Z2300⟩,⟨⟨Z521,(R u121 Z3132 121),Z521,Z521⟩,⟨Z1272,Z3935,Z1272,Z1272⟩,Z1799,Z2420⟩,⟨⟨(R u70 Z670 70),Z3352,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1407,Z4011,Z1407,Z1407⟩,(R u7 Z1971 7),Z2597⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2777 u53 53),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z929 84),Z3658,(R u84 Z929 84),(R u84 Z929 84)⟩,⟨Z1545,Z4122,Z1545,Z1545⟩,Z2196⟩,⟨⟨(R u65 Z409 65),(R u57 Z2920 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1126 7),Z3864,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1693,Z2327⟩,⟨⟨Z553,Z3204,Z553,Z553⟩,⟨(R Z1317 u122 122),Z3953,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1834,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R u71 Z720 71),Z3415,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1428,Z4030,Z1428,Z1428⟩,Z2011,Z2632⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2797,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u84 Z989 84),Z3721,(R u84 Z989 84),(R u84 Z989 84)⟩,⟨Z1570,Z4150,Z1570,Z1570⟩,Z2237⟩,⟨⟨Z453,(R (R (R u121 Z2945 121) u122 122) u123 123),Z453,Z453⟩,⟨Z1191,Z3897,Z1191,Z1191⟩,Z1731,(R u112 Z2359 112)⟩,⟨⟨Z586,(R (R Z3260 u123 123) u128 128),Z586,Z586⟩,⟨Z1346,Z3973,Z1346,Z1346⟩,Z1880,(R u121 Z2523 121)⟩,⟨⟨(R u112 Z772 112),Z3471,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1468,Z4064,Z1468,Z1468⟩,(R u57 Z2072 57),Z2659⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2840,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1035,Z3778,Z1035,Z1035⟩,(R u64 Z1591 64),(R u112 Z2262 112)⟩,⟨⟨Z481,(R u64 Z3071 64),Z481,Z481⟩,⟨(R u57 Z1232 57),Z3915,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1769,Z2394⟩,⟨⟨(R Z627 u69 69),Z3319,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1376,Z3991,Z1376,Z1376⟩,(R u6 Z1925 6),(R Z2565 u58 58)⟩,⟨⟨(R u65 Z828 65),Z3564,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1493,Z4083,Z1493,Z1493⟩,Z2112,Z2687⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u84 Z2692 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z840,Z3572,Z840,Z840⟩,⟨Z1508,Z4089,Z1508,Z1508⟩,Z2122⟩,⟨⟨(R u71 Z302 71),(R u117 Z2846 117),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u117 Z1045 117),Z3786,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1615,(R u112 Z2267 112)⟩,⟨⟨Z496,(R (R (R Z3101 u122 122) u123 123) u128 128),Z496,Z496⟩,⟨(R u121 Z1251 121),Z3920,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1778,(R Z2406 u48 48)⟩,⟨⟨(R u6 Z638 6),Z3325,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1385,Z3996,Z1385,Z1385⟩,(R u70 Z1944 70),Z2571⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u117 Z2750 117),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,Z3614,Z889,Z889⟩,⟨Z1528,Z4109,Z1528,Z1528⟩,Z2165⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2895,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1099 70),Z3837,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1661,Z2306⟩,⟨⟨Z527,(R u121 Z3143 121),Z527,Z527⟩,⟨Z1290,Z3940,Z1290,Z1290⟩,Z1821,Z2427⟩,⟨⟨(R u70 Z679 70),Z3376,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u84 Z1412 84),Z4017,(R u84 Z1412 84),(R u84 Z1412 84)⟩,(R u71 Z1988 71),Z2610⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u117 Z2784 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z3690,Z939,Z939⟩,⟨Z1552,Z4129,Z1552,Z1552⟩,(R Z2219 u123 123)⟩,⟨⟨Z424,(R u57 Z2925 57),Z424,Z424⟩,⟨(R u71 Z1144 71),Z3875,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1704,Z2336⟩,⟨⟨Z565,(R Z3209 u122 122),Z565,Z565⟩,⟨Z1322,Z3958,Z1322,Z1322⟩,Z1840,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u71 Z729 71),Z3432,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1451,Z4051,Z1451,Z1451⟩,(R u112 Z2042 112),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2813,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z998 84),Z3737,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1576,Z4156,Z1576,Z1576⟩,Z2251⟩,⟨⟨Z463,(R u57 Z3010 57),Z463,Z463⟩,⟨(R u84 Z1202 84),Z3902,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1743,Z2365⟩,⟨⟨(R Z601 u5 5),(R u64 Z3268 64),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1353,Z3978,Z1353,Z1353⟩,Z1889,(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R u112 Z784 112),Z3498,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1478,Z4070,Z1478,Z1478⟩,(R u57 Z2081 57),Z2676⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u117 Z2728 117),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z3578,Z863,Z863⟩,⟨Z1512,Z4093,Z1512,Z1512⟩,Z2130⟩,⟨⟨(R u71 Z310 71),Z2857,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1060 6),Z3792,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1625,Z2276⟩,⟨⟨Z504,Z3105,Z504,Z504⟩,⟨(R u121 Z1258 121),Z3926,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1786,(R u112 Z2412 112)⟩,⟨⟨(R u6 Z650 6),Z3331,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1394,Z4002,Z1394,Z1394⟩,(R u70 Z1950 70),Z2586⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2764,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z3620,Z916,Z916⟩,⟨Z1534,Z4113,Z1534,Z1534⟩,(R Z2169 u122 122)⟩,⟨⟨(R u1 Z386 1),(R Z2906 u128 128),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1105,Z3854,Z1105,Z1105⟩,(R u65 Z1676 65),Z2313⟩,⟨⟨Z534,(R u121 Z3150 121),Z534,Z534⟩,⟨(R Z1294 u58 58),Z3944,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1825,(R u112 Z2466 112)⟩,⟨⟨(R u7 Z694 7),Z3384,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u84 Z1416 84),Z4021,(R u84 Z1416 84),(R u84 Z1416 84)⟩,(R u71 Z1997 71),Z2618⟩⟩,⟨⟨⟨(R u84 Z187 84),(R u117 Z2788 117),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z980 84),Z3710,(R u84 Z980 84),(R u84 Z980 84)⟩,⟨Z1562,Z4134,Z1562,Z1562⟩,Z2223⟩,⟨⟨Z434,(R (R u57 Z2929 57) u58 58),Z434,Z434⟩,⟨(R u71 Z1152 71),Z3880,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1716,Z2348⟩,⟨⟨Z574,(R u64 Z3220 64),Z574,Z574⟩,⟨Z1334,Z3962,Z1334,Z1334⟩,Z1848,(R u57 Z2497 57)⟩,⟨⟨Z739,Z3439,Z739,Z739⟩,⟨Z1457,Z4056,Z1457,Z1457⟩,Z2049,Z2648⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u117 Z2833 117),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u84 Z1002 84),Z3749,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1582,Z4164,Z1582,Z1582⟩,(R u112 Z2255 112)⟩,⟨⟨Z471,(R u57 Z3014 57),Z471,Z471⟩,⟨Z1216,Z3908,Z1216,Z1216⟩,Z1748,(R u112 Z2369 112)⟩,⟨⟨Z612,(R u64 Z3275 64),Z612,Z612⟩,⟨Z1365,Z3984,Z1365,Z1365⟩,(R Z1900 u69 69),Z2548⟩,⟨⟨(R u1 Z802 1),Z3517,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1482,Z4075,Z1482,Z1482⟩,(R u121 Z2098 121),(R u84 Z2680 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u117 Z2736 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z873 84),Z3589,(R u84 Z873 84),(R u84 Z873 84)⟩,⟨Z1517,Z4099,Z1517,Z1517⟩,(R Z2140 u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u64 Z2867 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),Z3817,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1636 u128 128),Z2292⟩,⟨⟨Z513,(R u57 Z3117 57),Z513,Z513⟩,⟨Z1269,Z3932,Z1269,Z1269⟩,Z1796,(R u112 Z2416 112)⟩,⟨⟨(R u70 Z664 70),Z3339,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1404,Z4008,Z1404,Z1404⟩,(R u7 Z1965 7),(R Z2592 u122 122)⟩⟩,⟨⟨⟨Z88,Z2770,Z88,Z88⟩,⟨(R u84 Z925 84),Z3652,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1540,Z4119,Z1540,Z1540⟩,Z2193⟩,⟨⟨(R u65 Z403 65),(R Z2910 u128 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1118 7),Z3861,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1684 65),Z2323⟩,⟨⟨Z550,(R u64 Z3174 64),Z550,Z550⟩,⟨Z1303,Z3950,Z1303,Z1303⟩,Z1831,(R u112 Z2474 112)⟩,⟨⟨(R u7 Z704 7),Z3390,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1420,Z4026,Z1420,Z1420⟩,(R u71 Z2003 71),Z2626⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2793,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z986 84),Z3716,(R u84 Z986 84),(R u84 Z986 84)⟩,⟨Z1566,Z4139,Z1566,Z1566⟩,Z2231⟩,⟨⟨Z443,(R u121 Z2942 121),Z443,Z443⟩,⟨Z1158,Z3891,Z1158,Z1158⟩,Z1724,(R u112 Z2356 112)⟩,⟨⟨Z578,Z3257,Z578,Z578⟩,⟨Z1342,Z3968,Z1342,Z1342⟩,Z1852,(R u121 Z2516 121)⟩,⟨⟨Z768,Z3446,Z768,Z768⟩,⟨Z1462,Z4061,Z1462,Z1462⟩,Z2064,Z2653⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2837,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3774,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1586,Z2259⟩,⟨⟨Z477,(R u64 Z3058 64),Z477,Z477⟩,⟨(R u57 Z1226 57),Z3912,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1754,Z2380⟩,⟨⟨Z619,(R u64 (R Z3288 u48 48) 64),Z619,Z619⟩,⟨(R Z1373 u123 123),Z3988,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1920 6),Z2560⟩,⟨⟨(R u65 Z821 65),Z3524,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1488,Z4079,Z1488,Z1488⟩,(R u121 Z2106 121),Z2684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u117 Z2745 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,Z3596,Z880,Z880⟩,⟨Z1522,Z4103,Z1522,Z1522⟩,Z2154⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2888,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1091 70),Z3826,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1640,Z2302⟩,⟨⟨Z522,(R u121 (R u117 Z3136 117) 121),Z522,Z522⟩,⟨Z1274,Z3936,Z1274,Z1274⟩,Z1803,Z2421⟩,⟨⟨(R u70 Z673 70),Z3353,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1408,Z4012,Z1408,Z1408⟩,(R u7 Z1974 7),Z2598⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u117 Z2780 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z931 84),Z3660,(R u84 Z931 84),(R u84 Z931 84)⟩,⟨Z1546,Z4123,Z1546,Z1546⟩,Z2198⟩,⟨⟨(R u65 Z411 65),(R u57 Z2921 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1127 7),Z3866,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1695,Z2328⟩,⟨⟨Z554,(R (R Z3205 u122 122) u128 128),Z554,Z554⟩,⟨(R Z1318 u122 122),Z3954,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1836,(R u112 Z2483 112)⟩,⟨⟨(R u71 Z721 71),Z3422,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1431,Z4031,Z1431,Z1431⟩,(R Z2035 u48 48),Z2639⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2805,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z990 84),Z3722,(R u84 Z990 84),(R u84 Z990 84)⟩,⟨Z1571,Z4151,Z1571,Z1571⟩,Z2238⟩,⟨⟨Z454,(R u57 Z3000 57),Z454,Z454⟩,⟨(R u84 Z1194 84),Z3898,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1733,Z2360⟩,⟨⟨Z590,(R (R Z3262 u123 123) u128 128),Z590,Z590⟩,⟨Z1347,Z3974,Z1347,Z1347⟩,(R u117 Z1881 117),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u112 Z775 112),Z3473,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1471,Z4065,Z1471,Z1471⟩,(R u57 Z2074 57),Z2661⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2841,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u117 Z1037 117),Z3780,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u64 Z1597 64),Z2263⟩,⟨⟨Z484,(R Z3076 u58 58),Z484,Z484⟩,⟨(R u57 Z1234 57),Z3916,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1773,Z2395⟩,⟨⟨(R Z628 u69 69),Z3320,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1378,Z3992,Z1378,Z1378⟩,(R u70 Z1935 70),(R Z2566 u58 58)⟩,⟨⟨(R u65 Z830 65),Z3566,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1494,Z4084,Z1494,Z1494⟩,Z2117,(R u84 Z2688 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u84 Z2693 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z845,Z3574,Z845,Z845⟩,⟨Z1509,Z4090,Z1509,Z1509⟩,Z2124⟩,⟨⟨(R u71 Z303 71),(R u117 Z2847 117),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u117 Z1048 117),Z3787,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1616,(R u112 Z2268 112)⟩,⟨⟨Z500,(R (R Z3102 u122 122) u123 123),Z500,Z500⟩,⟨(R u121 Z1252 121),Z3921,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1780,(R u112 Z2409 112)⟩,⟨⟨(R u6 Z642 6),Z3326,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1387,Z3997,Z1387,Z1387⟩,(R u70 Z1946 70),Z2573⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u117 Z2751 117),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3615,Z896,Z896⟩,⟨Z1531,Z4110,Z1531,Z1531⟩,(R Z2166 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2897,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1100 70),Z3839,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1670 65),Z2307⟩,⟨⟨Z529,(R u121 Z3144 121),Z529,Z529⟩,⟨(R Z1291 u58 58),Z3941,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1822,Z2434⟩,⟨⟨Z682,Z3378,Z682,Z682⟩,⟨Z1413,Z4018,Z1413,Z1413⟩,(R u71 Z1991 71),Z2613⟩⟩,⟨⟨⟨Z141,(R u117 Z2785 117),Z141,Z141⟩,⟨Z942,Z3696,Z942,Z942⟩,⟨Z1553,Z4130,Z1553,Z1553⟩,(R Z2220 u123 123)⟩,⟨⟨Z425,(R u57 Z2926 57),Z425,Z425⟩,⟨(R u71 Z1146 71),Z3876,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1705,Z2337⟩,⟨⟨Z567,(R (R Z3210 u122 122) u128 128),Z567,Z567⟩,⟨Z1328,Z3959,Z1328,Z1328⟩,Z1842,Z2488⟩,⟨⟨(R u71 Z730 71),Z3433,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1453,Z4052,Z1453,Z1453⟩,Z2043,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2823,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z999 84),Z3739,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1578,Z4157,Z1578,Z1578⟩,Z2252⟩,⟨⟨Z466,(R u57 Z3011 57),Z466,Z466⟩,⟨Z1204,Z3903,Z1204,Z1204⟩,Z1744,(R u112 Z2366 112)⟩,⟨⟨(R Z602 u5 5),(R u64 Z3269 64),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1354,Z3979,Z1354,Z1354⟩,(R u117 Z1890 117),Z2541⟩,⟨⟨Z786,Z3500,Z786,Z786⟩,⟨Z1479,Z4071,Z1479,Z1479⟩,(R u57 Z2083 57),(R u84 Z2677 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u117 Z2729 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z866 u20 20),Z3579,(R Z866 u20 20),(R Z866 u20 20)⟩,⟨Z1513,Z4095,Z1513,Z1513⟩,Z2132⟩,⟨⟨(R u71 Z311 71),Z2859,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1063 6),Z3810,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1627,Z2280⟩,⟨⟨Z506,(R u57 Z3106 57),Z506,Z506⟩,⟨(R u121 Z1260 121),Z3927,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1789,(R u112 Z2413 112)⟩,⟨⟨(R u6 Z651 6),Z3333,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1400 u20 20),Z4003,(R Z1400 u20 20),(R Z1400 u20 20)⟩,(R u70 Z1951 70),(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2765,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z919 u20 20),Z3621,(R Z919 u20 20),(R Z919 u20 20)⟩,⟨Z1535,Z4114,Z1535,Z1535⟩,Z2170⟩,⟨⟨(R u65 Z396 65),(R Z2907 u128 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z3858,Z1110,Z1110⟩,(R u65 Z1679 65),Z2315⟩,⟨⟨Z535,Z3158,Z535,Z535⟩,⟨(R Z1295 u58 58),Z3947,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1826,(R u112 Z2468 112)⟩,⟨⟨(R u7 Z695 7),Z3385,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1417,Z4022,Z1417,Z1417⟩,(R u71 Z1999 71),Z2619⟩⟩,⟨⟨⟨Z189,Z2790,Z189,Z189⟩,⟨(R u84 Z981 84),Z3712,(R u84 Z981 84),(R u84 Z981 84)⟩,⟨Z1563,Z4136,Z1563,Z1563⟩,Z2225⟩,⟨⟨Z437,(R u121 Z2939 121),Z437,Z437⟩,⟨(R u71 Z1153 71),Z3881,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1720,(R Z2351 u48 48)⟩,⟨⟨Z575,(R u64 Z3221 64),Z575,Z575⟩,⟨Z1336,Z3965,Z1336,Z1336⟩,Z1849,(R u57 Z2502 57)⟩,⟨⟨Z745,Z3441,Z745,Z745⟩,⟨Z1458,Z4057,Z1458,Z1458⟩,(R u112 Z2051 112),Z2649⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u117 Z2834 117),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z1003 84),Z3756,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1583,Z4165,Z1583,Z1583⟩,(R u112 Z2256 112)⟩,⟨⟨Z472,(R u57 Z3015 57),Z472,Z472⟩,⟨(R u57 Z1220 57),Z3909,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1749,(R u112 Z2371 112)⟩,⟨⟨Z613,(R u64 Z3277 64),Z613,Z613⟩,⟨(R Z1370 u123 123),Z3985,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1905,Z2551⟩,⟨⟨(R u1 Z804 1),Z3519,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1485,Z4076,Z1485,Z1485⟩,(R u121 Z2100 121),Z2681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u117 Z2739 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z875 84),Z3591,(R u84 Z875 84),(R u84 Z875 84)⟩,⟨Z1518,Z4100,Z1518,Z1518⟩,(R Z2141 u58 58)⟩,⟨⟨Z315,(R u64 Z2870 64),Z315,Z315⟩,⟨(R u6 Z1077 6),Z3823,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1637 u128 128),Z2297⟩,⟨⟨Z516,(R u57 Z3118 57),Z516,Z516⟩,⟨Z1270,Z3933,Z1270,Z1270⟩,Z1797,(R u112 Z2418 112)⟩,⟨⟨(R u70 Z667 70),Z3341,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1405,Z4009,Z1405,Z1405⟩,(R u7 Z1967 7),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2771,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z926 84),Z3653,(R u84 Z926 84),(R u84 Z926 84)⟩,⟨Z1541,Z4120,Z1541,Z1541⟩,Z2194⟩,⟨⟨(R u65 Z405 65),(R Z2911 u128 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),Z3862,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1685 65),Z2325⟩,⟨⟨Z551,(R Z3183 u58 58),Z551,Z551⟩,⟨Z1307,Z3951,Z1307,Z1307⟩,Z1832,(R u112 Z2476 112)⟩,⟨⟨(R u71 Z714 71),Z3412,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u84 Z1421 84),Z4028,(R u84 Z1421 84),(R u84 Z1421 84)⟩,(R u71 Z2004 71),Z2627⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2794,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u84 Z987 84),Z3718,(R u84 Z987 84),(R u84 Z987 84)⟩,⟨Z1567,Z4147,Z1567,Z1567⟩,Z2232⟩,⟨⟨Z450,(R u121 Z2943 121),Z450,Z450⟩,⟨Z1163,Z3895,Z1163,Z1163⟩,Z1727,(R u112 Z2357 112)⟩,⟨⟨Z579,(R (R Z3258 u123 123) u128 128),Z579,Z579⟩,⟨Z1344,Z3971,Z1344,Z1344⟩,Z1863,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u112 Z769 112),Z3469,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1465,Z4062,Z1465,Z1465⟩,(R u57 Z2067 57),Z2655⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2838,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,Z3775,Z1032,Z1032⟩,Z1587,(R u112 Z2260 112)⟩,⟨⟨Z478,(R u64 Z3059 64),Z478,Z478⟩,⟨(R u57 Z1229 57),Z3913,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1760,Z2382⟩,⟨⟨Z622,Z3317,Z622,Z622⟩,⟨(R Z1374 u123 123),Z3989,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u6 Z1923 6),(R Z2562 u58 58)⟩,⟨⟨(R u65 Z824 65),Z3546,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1490,Z4080,Z1490,Z1490⟩,(R u121 Z2107 121),Z2685⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u117 Z2747 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z882 84),Z3599,(R u84 Z882 84),(R u84 Z882 84)⟩,⟨Z1523,Z4104,Z1523,Z1523⟩,Z2158⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2889,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1093 70),Z3830,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1644 1),Z2303⟩,⟨⟨Z524,(R u121 Z3137 121),Z524,Z524⟩,⟨Z1275,Z3937,Z1275,Z1275⟩,Z1810,Z2422⟩,⟨⟨(R u70 Z674 70),Z3372,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u84 Z1409 84),Z4013,(R u84 Z1409 84),(R u84 Z1409 84)⟩,(R u7 Z1976 7),Z2601⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u117 Z2781 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z933 84),Z3665,(R u84 Z933 84),(R u84 Z933 84)⟩,⟨Z1547,Z4125,Z1547,Z1547⟩,Z2211⟩,⟨⟨(R u65 Z412 65),(R u57 Z2922 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1129 7),Z3868,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1696,Z2329⟩,⟨⟨Z556,(R (R Z3206 u122 122) u128 128),Z556,Z556⟩,⟨(R Z1319 u122 122),Z3955,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1837,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R u71 Z723 71),Z3424,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1434,Z4048,Z1434,Z1434⟩,Z2038,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2806,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z992 84),Z3724,(R u84 Z992 84),(R u84 Z992 84)⟩,⟨Z1572,Z4152,Z1572,Z1572⟩,Z2239⟩,⟨⟨Z457,(R u57 Z3001 57),Z457,Z457⟩,⟨(R u84 Z1196 84),Z3899,(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1736,Z2361⟩,⟨⟨Z592,(R Z3263 u123 123),Z592,Z592⟩,⟨Z1348,Z3975,Z1348,Z1348⟩,Z1883,(R u121 Z2528 121)⟩,⟨⟨Z777,Z3488,Z777,Z777⟩,⟨Z1475,Z4066,Z1475,Z1475⟩,(R u57 Z2076 57),Z2664⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u117 Z2843 117),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u117 Z1039 117),Z3782,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u64 Z1603 64),Z2264⟩,⟨⟨Z490,Z3098,Z490,Z490⟩,⟨(R u57 Z1235 57),Z3917,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1774,Z2398⟩,⟨⟨(R Z630 u69 69),Z3321,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1379,Z3993,Z1379,Z1379⟩,(R u70 Z1938 70),(R Z2567 u58 58)⟩,⟨⟨(R u65 Z832 65),Z3568,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1499,Z4086,Z1499,Z1499⟩,Z2118,(R u84 Z2689 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2694,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z850,Z3575,Z850,Z850⟩,⟨Z1510,Z4091,Z1510,Z1510⟩,Z2126⟩,⟨⟨(R u71 Z308 71),Z2849,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z3789,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1619,Z2269⟩,⟨⟨Z501,(R (R Z3103 u123 123) u128 128),Z501,Z501⟩,⟨(R u121 Z1255 121),Z3922,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1783,(R u112 Z2410 112)⟩,⟨⟨(R u6 Z647 6),Z3327,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1388,Z3998,Z1388,Z1388⟩,(R u70 Z1947 70),Z2579⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u117 Z2752 117),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3616,Z898,Z898⟩,⟨Z1532,Z4111,Z1532,Z1532⟩,(R Z2167 u122 122)⟩,⟨⟨(R u1 Z373 1),Z2901,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),Z3840,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1673 65),Z2309⟩,⟨⟨Z530,(R u121 (R u117 Z3148 117) 121),Z530,Z530⟩,⟨(R Z1292 u58 58),Z3942,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1823,(R u112 Z2462 112)⟩,⟨⟨Z686,Z3380,Z686,Z686⟩,⟨Z1414,Z4019,Z1414,Z1414⟩,(R u71 Z1993 71),Z2615⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u117 Z2786 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z950,Z3707,Z950,Z950⟩,⟨Z1559,Z4131,Z1559,Z1559⟩,(R Z2221 u123 123)⟩,⟨⟨Z431,(R u57 Z2927 57),Z431,Z431⟩,⟨(R u71 Z1148 71),Z3877,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1707,Z2339⟩,⟨⟨Z568,Z3211,Z568,Z568⟩,⟨Z1330,Z3960,Z1330,Z1330⟩,Z1846,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z732 71),Z3436,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1455,Z4053,Z1455,Z1455⟩,(R u112 Z2045 112),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2824,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z1000 84),Z3743,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1579,Z4162,Z1579,Z1579⟩,Z2253⟩,⟨⟨Z468,(R u57 Z3012 57),Z468,Z468⟩,⟨(R u84 Z1207 84),Z3904,(R u84 Z1207 84),(R u84 Z1207 84)⟩,Z1745,(R u112 Z2367 112)⟩,⟨⟨Z609,(R u64 Z3271 64),Z609,Z609⟩,⟨Z1359,Z3980,Z1359,Z1359⟩,(R u117 Z1892 117),Z2545⟩,⟨⟨(R u1 Z795 1),Z3501,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1480,Z4073,Z1480,Z1480⟩,(R u121 Z2093 121),Z2678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u117 Z2730 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z868 u20 20),Z3581,(R Z868 u20 20),(R Z868 u20 20)⟩,⟨Z1514,Z4096,Z1514,Z1514⟩,Z2135⟩,⟨⟨(R u71 Z312 71),(R u64 Z2861 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),Z3813,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1634,Z2283⟩,⟨⟨Z507,(R u57 Z3111 57),Z507,Z507⟩,⟨(R u121 Z1261 121),Z3928,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1794,(R u112 Z2414 112)⟩,⟨⟨(R u6 Z653 6),Z3335,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1402,Z4004,Z1402,Z1402⟩,Z1952,(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2766,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z922 u20 20),Z3641,(R Z922 u20 20),(R Z922 u20 20)⟩,⟨Z1538,Z4116,Z1538,Z1538⟩,Z2183⟩,⟨⟨(R u65 Z399 65),Z2908,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),Z3859,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1681 65),Z2317⟩,⟨⟨Z537,(R u64 Z3172 64),Z537,Z537⟩,⟨Z1296,Z3948,Z1296,Z1296⟩,Z1828,(R u112 Z2470 112)⟩,⟨⟨(R u7 Z697 7),Z3386,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u84 Z1418 84),Z4023,(R u84 Z1418 84),(R u84 Z1418 84)⟩,(R u71 Z2000 71),Z2620⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2791,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z982 84),Z3713,(R u84 Z982 84),(R u84 Z982 84)⟩,⟨Z1564,Z4137,Z1564,Z1564⟩,Z2226⟩,⟨⟨Z440,(R u121 Z2940 121),Z440,Z440⟩,⟨(R u71 Z1155 71),Z3882,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1721,(R Z2353 u48 48)⟩,⟨⟨Z576,Z3237,Z576,Z576⟩,⟨Z1339,Z3966,Z1339,Z1339⟩,Z1850,(R u57 Z2503 57)⟩,⟨⟨(R Z761 u48 48),Z3443,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1459,Z4059,Z1459,Z1459⟩,(R u112 Z2054 112),Z2650⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u117 Z2835 117),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z3757,Z1004,Z1004⟩,⟨Z1584,Z4166,Z1584,Z1584⟩,Z2257⟩,⟨⟨Z473,Z3052,Z473,Z473⟩,⟨(R u57 Z1223 57),Z3910,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1751,Z2372⟩,⟨⟨Z616,(R u64 Z3279 64),Z616,Z616⟩,⟨(R Z1371 u123 123),Z3986,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u6 Z1912 6),Z2553⟩,⟨⟨(R u1 Z806 1),Z3521,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1486,Z4077,Z1486,Z1486⟩,(R u121 Z2102 121),(R u84 Z2682 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u117 Z2741 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z3593,Z876,Z876⟩,⟨Z1519,Z4101,Z1519,Z1519⟩,(R Z2142 u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2882,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1086 70),Z3824,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1638 u128 128),Z2299⟩,⟨⟨Z519,(R u57 Z3124 57),Z519,Z519⟩,⟨Z1271,Z3934,Z1271,Z1271⟩,Z1798,Z2419⟩,⟨⟨(R u70 Z668 70),Z3351,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u84 Z1406 84),Z4010,(R u84 Z1406 84),(R u84 Z1406 84)⟩,(R u7 Z1968 7),Z2594⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2776 u53 53),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z928 84),Z3656,(R u84 Z928 84),(R u84 Z928 84)⟩,⟨Z1544,Z4121,Z1544,Z1544⟩,Z2195⟩,⟨⟨(R u65 Z408 65),(R u57 Z2919 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1124 7),Z3863,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1687,Z2326⟩,⟨⟨Z552,Z3194,Z552,Z552⟩,⟨Z1312,Z3952,Z1312,Z1312⟩,Z1833,(R u112 Z2479 112)⟩,⟨⟨(R u71 Z717 71),Z3413,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1424,Z4029,Z1424,Z1424⟩,Z2005,Z2630⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2796,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u84 Z988 84),Z3719,(R u84 Z988 84),(R u84 Z988 84)⟩,⟨Z1569,Z4149,Z1569,Z1569⟩,Z2233⟩,⟨⟨Z451,(R u121 Z2944 121),Z451,Z451⟩,⟨(R Z1186 u20 20),Z3896,(R Z1186 u20 20),(R Z1186 u20 20)⟩,Z1730,(R u112 Z2358 112)⟩,⟨⟨Z580,(R (R Z3259 u123 123) u128 128),Z580,Z580⟩,⟨Z1345,Z3972,Z1345,Z1345⟩,(R (R Z1875 u5 5) u53 53),(R u121 Z2522 121)⟩,⟨⟨Z771,Z3470,Z771,Z771⟩,⟨Z1466,Z4063,Z1466,Z1466⟩,(R u57 Z2070 57),Z2658⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2839,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u117 Z1034 117),Z3776,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1590,(R u112 Z2261 112)⟩,⟨⟨Z480,(R u64 Z3069 64),Z480,Z480⟩,⟨(R u57 Z1231 57),Z3914,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1763,Z2393⟩,⟨⟨Z625,Z3318,Z625,Z625⟩,⟨Z1375,Z3990,Z1375,Z1375⟩,(R u6 Z1924 6),(R Z2563 u58 58)⟩,⟨⟨(R u65 Z826 65),Z3563,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1492,Z4081,Z1492,Z1492⟩,(R u121 Z2109 121),(R u84 Z2686 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u117 Z2748 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z884 84),Z3606,(R u84 Z884 84),(R u84 Z884 84)⟩,⟨Z1525,Z4106,Z1525,Z1525⟩,Z2161⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2891,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1095 70),Z3833,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1647 1),Z2304⟩,⟨⟨Z525,(R u121 Z3138 121),Z525,Z525⟩,⟨Z1277,Z3938,Z1277,Z1277⟩,Z1815,Z2424⟩,⟨⟨(R u70 Z676 70),Z3373,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u84 Z1410 84),Z4014,(R u84 Z1410 84),(R u84 Z1410 84)⟩,(R u7 Z1977 7),Z2604⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u117 Z2782 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z3670,Z935,Z935⟩,⟨Z1549,Z4126,Z1549,Z1549⟩,Z2214⟩,⟨⟨Z417,(R u57 Z2923 57),Z417,Z417⟩,⟨(R u71 Z1139 71),Z3873,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1699,Z2334⟩,⟨⟨Z559,(R (R Z3207 u122 122) u128 128),Z559,Z559⟩,⟨(R Z1320 u122 122),Z3956,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1838,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u71 Z726 71),Z3425,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1444,Z4049,Z1444,Z1444⟩,(R u112 Z2039 112),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2811,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z994 84),Z3733,(R u84 Z994 84),(R u84 Z994 84)⟩,⟨Z1573,Z4154,Z1573,Z1573⟩,Z2243⟩,⟨⟨Z459,(R u57 Z3002 57),Z459,Z459⟩,⟨Z1198,Z3900,Z1198,Z1198⟩,Z1741,Z2362⟩,⟨⟨Z596,(R u64 Z3265 64),Z596,Z596⟩,⟨Z1349,Z3976,Z1349,Z1349⟩,(R u117 Z1884 117),(R u121 Z2529 121)⟩,⟨⟨(R u112 Z778 112),Z3491,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1476,Z4067,Z1476,Z1476⟩,(R u57 Z2078 57),Z2674⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u117 Z2844 117),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,Z3783,Z1041,Z1041⟩,Z1608,Z2265⟩,⟨⟨Z493,(R (R (R Z3099 u122 122) u123 123) u128 128),Z493,Z493⟩,⟨(R u121 Z1246 121),Z3918,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1775,Z2399⟩,⟨⟨Z633,Z3322,Z633,Z633⟩,⟨Z1381,Z3994,Z1381,Z1381⟩,(R u70 Z1940 70),Z2568⟩,⟨⟨(R u65 Z835 65),Z3569,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1500,Z4087,Z1500,Z1500⟩,Z2119,Z2690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
