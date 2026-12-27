import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2464782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195139) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 102264782405656) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705583) (lf 139103322218701)) (node (node (lf 1433735) (lf 3277117) (lf 1433735) (lf 1433735)) (node (lf 15906349229) (lf 136351925076026) (lf 15906349229) (lf 15906349229)) (lf 55531042086981) (lf 130307497435301)) (node (node (lf 31338296188951) (lf 3506553) (lf 31338296188951) (lf 31338296188951)) (node (lf 846777897163571348) (lf 138554572243056) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432133) (lf 68727060930605)) (node (node (lf 14966579355) (lf 12214255623) (lf 14966579355) (lf 14966579355)) (lf 105016045559987) (lf 1630359) (lf 1859763))) (node (node (node (lf 172037) (lf 3244301) (lf 172037) (lf 172037)) (node (lf 128104447402149) (lf 105564391079976) (lf 128104447402149) (lf 128104447402149)) (lf 140200551833775) (lf 140202833862875)) (node (node (lf 1543675923) (lf 3424585) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 123158724870216) (lf 16040452263) (lf 16040452263)) (lf 56630151028807) (lf 66527500755017)) (node (node (lf 87421711769747) (lf 139269) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 14027448519) (lf 139104127590605)) (node (node (lf 7084274890716363292816) (lf 1106022) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738222026805) (lf 16711852185) (lf 2072701))) (node (node (node (lf 40134926082057) (lf 3424537) (lf 40134926082057) (lf 40134926082057)) (node (lf 1342097980676988962) (lf 116560312827956) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 106115691421873) (lf 1585320401457348688)) (node (node (lf 46732801122323) (lf 3391835) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849705) (lf 139652204838996) (lf 132503030849705) (lf 132503030849705)) (lf 14027399365) (lf 136904835899593)) (node (node (lf 1946378261) (lf 13422362629) (lf 1946378261) (lf 1946378261)) (lf 35737953443865) (lf 101553901283135817486237712) (lf 140203907735727)) (node (node (lf 15235113123) (lf 12080783412) (lf 15235113123) (lf 15235113123)) (lf 95507501207548606221221916) (lf 122610245066955) (lf 1720444884026638398))) (node (node (node (lf 1286277) (lf 3506473) (lf 1286277) (lf 1286277)) (node (lf 3288703013) (lf 125356540198966) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 1053967672365564066)) (node (node (lf 7822230220957683957892) (lf 3359079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 15301656676) (lf 12282388627) (lf 12282388627)) (lf 129207314768067) (lf 130307900334251)) (node (node (lf 14832607389) (lf 16643981317) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 14698569875) (lf 141303419363565)) (node (node (lf 99517413499043) (lf 15302008932) (lf 99517413499043) (lf 99517413499043)) (lf 7084401006900703232156) (lf 53332555767885) (lf 141304358969537)))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 1204357) (lf 1204357)) (node (lf 819750800968704134) (lf 119856968712216) (lf 819750800968704134) (lf 819750800968704134)) (lf 106115691405487) (lf 9298167940976811344076)) (node (node (lf 1695919) (lf 3440961) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 116561118134336) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 1062975421309026468)) (node (node (lf 10330428900450345598996) (lf 3375485) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1499191) (lf 139654889193596) (lf 1499191) (lf 1499191)) (lf 15906480325) (lf 132507057873125)) (node (node (lf 8191210140627843104918) (lf 12886007872) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648923) (lf 1843413) (lf 991335))) (node (node (node (lf 1220741) (lf 3162383) (lf 1220741) (lf 1220741)) (node (lf 128104447402121) (lf 123156577386536) (lf 128104447402121) (lf 128104447402121)) (lf 9371810785588751548574) (lf 140202833862815)) (node (node (lf 10403094675) (lf 3195211) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622125) (lf 131954818023496) (lf 35737416622125) (lf 35737416622125)) (lf 13893165251) (lf 62129454227529)) (node (node (lf 120407060603027) (lf 10200743941) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136309) (lf 14966972619) (lf 9298226494919463764140)) (node (node (lf 8265006124671490523280) (lf 16107233392) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 33539064504365) (lf 1117015867118911640) (lf 1711436585126035516))) (node (node (node (lf 6198790635083801870468) (lf 3162395) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167038635) (lf 12080431156) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744801) (lf 1585320401457250336)) (node (node (lf 46732801187861) (lf 3375457) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 15705260122) (lf 132504104607917) (lf 132504104607917)) (lf 1663051) (lf 136905372803241)) (node (node (lf 4093878293) (lf 14630469637) (lf 4093878293) (lf 4093878293)) (lf 106115288719541) (lf 8265082710607389065360) (lf 1144046262788145326)) (node (node (lf 55528088969251) (lf 12483436602) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665325) (lf 999920078253867162) (lf 140203773386943))) (node (node (node (lf 1679517) (lf 3211569) (lf 1679517) (lf 1679517)) (node (lf 7315234853) (lf 136351656640566) (lf 7315234853) (lf 7315234853)) (lf 13624729795) (lf 1603340847951945764)) (node (node (lf 100615582834835) (lf 3285391) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 138553766936676) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 131407411765419)) (node (node (lf 4228128799) (lf 17046683653) (lf 4228128799) (lf 4228128799)) (lf 136902151184553) (lf 186922681532436) (lf 141303419347177)) (node (node (lf 125905692598437) (lf 1917073) (lf 125905692598437) (lf 125905692598437)) (lf 9298010295745849426076) (lf 68725987057693) (lf 141304224751857)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 57727649128457) (lf 15704719384) (lf 57727649128457) (lf 57727649128457)) (lf 140200686117047) (lf 9298167940976408625308)) (node (node (lf 270353) (lf 3547567) (lf 270353) (lf 270353)) (node (lf 11879702699) (lf 12885737536) (lf 11879702699) (lf 11879702699)) (lf 125908377247941) (lf 1908841)) (node (node (lf 10268876937) (lf 3473789) (lf 10268876937) (lf 10268876937)) (lf 105015642841239) (lf 5436465227) (lf 139104127639781)) (node (node (lf 35736342732825) (lf 14228185172) (lf 35736342732825) (lf 35736342732825)) (lf 105015911211163) (lf 1843401) (lf 843831))) (node (node (node (lf 188423) (lf 3358995) (lf 188423) (lf 188423)) (node (lf 6789194545579406164104) (lf 131952670539816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1581121) (lf 140202699612367)) (node (node (lf 12013723795) (lf 3342673) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605737) (lf 119860995244116) (lf 35737416605737) (lf 35737416605737)) (lf 57729259970569) (lf 57731139051561)) (node (node (lf 120409073901723) (lf 12080021509) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136297) (lf 8781650092566125297862) (lf 62129856897103)) (node (node (lf 11208532131) (lf 16912539772) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 1558297154291458074) (lf 141304224653501))) (node (node (node (lf 368657) (lf 3211553) (lf 368657) (lf 368657)) (node (lf 129205167022243) (lf 138550545711156) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595545776) (lf 17248821469)) (node (node (lf 99516339626131) (lf 3490145) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320592) (lf 139652607492186) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1486230763086635074) (lf 1117024664621449384)) (node (node (lf 10537361557) (lf 15301640197) (lf 10537361557) (lf 10537361557)) (lf 106115288719529) (lf 1745107) (lf 62129856716849)) (node (node (lf 29140078370853) (lf 13422960712) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021021) (lf 1810525) (lf 1153061708313116862))) (node (node (node (lf 385041) (lf 3424565) (lf 385041) (lf 385041)) (node (lf 11611234469) (lf 109963645616186) (lf 11611234469) (lf 11611234469)) (lf 8338874188302428700867) (lf 128108474425541)) (node (node (lf 12282175639) (lf 3482023) (lf 12282175639) (lf 12282175639)) (node (lf 1387139475112755220) (lf 16643981414) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 7315529805) (lf 1071986469458493610)) (node (node (lf 6375596055) (lf 1105937) (lf 6375596055) (lf 6375596055)) (lf 9150449853405433495704) (lf 14832803989) (lf 141303419314385)) (node (node (lf 8412490009117514285188) (lf 16644186232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244527) (lf 123709890977997) (lf 141304224555201)))) (node (node (node (node (lf 1597603) (lf 3178761) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678582280) (lf 139648178307096) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105015911309471) (lf 53332690034719)) (node (node (lf 1319057) (lf 3227973) (lf 1319057) (lf 1319057)) (node (lf 11745452199) (lf 138551351017536) (lf 11745452199) (lf 11745452199)) (lf 8412670172895966150788) (lf 57731273498665)) (node (node (lf 50031738740763) (lf 3383707) (lf 50031738740763) (lf 50031738740763)) (lf 855785096552530070) (lf 6375989323) (lf 139104127639725)) (node (node (lf 87046200935750735069642768) (lf 15033491552) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844155546) (lf 1646745) (lf 141303956185273))) (node (node (node (lf 1237127) (lf 3211543) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034107016) (lf 100067638165556) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779502624) (lf 9371954918371161129118)) (node (node (lf 7748434236364146507923) (lf 3473749) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494582086001678942224) (lf 15705210964) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12101532530700077023240) (lf 66527500509225)) (node (node (lf 981886983952629915) (lf 12482723845) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524816023605) (lf 53331750395977) (lf 140203907735787)) (node (node (lf 11476983971) (lf 10201735192) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 122610379350219) (lf 140754468831420))) (node (node (node (lf 9887797121271134814212) (lf 3309861) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1417261) (lf 109963377180726) (lf 1417261) (lf 1417261)) (lf 9445602263833815416992) (lf 15369789635)) (node (node (lf 117110136348821) (lf 3424613) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170915) (lf 131956428636256) (lf 12148170915) (lf 12148170915)) (lf 129207314784459) (lf 131407546245347)) (node (node (lf 12684894365) (lf 1916933) (lf 12684894365) (lf 12684894365)) (lf 136901614297257) (lf 1794259) (lf 13577312605488510795824)) (node (node (lf 88255274378863047984037892) (lf 14630920282) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472877) (lf 53332555816989) (lf 141304359002337))) (node (node (node (lf 1302673) (lf 3359035) (lf 1302673) (lf 1302673)) (node (lf 12685025453) (lf 125356808634426) (lf 12685025453) (lf 12685025453)) (lf 55530505150531) (lf 125909316706469)) (node (node (lf 12282224791) (lf 3408249) (lf 12282224791) (lf 12282224791)) (node (lf 103915996995749) (lf 16644915320) (lf 103915996995749) (lf 103915996995749)) (lf 14027432139) (lf 68727060930661)) (node (node (lf 12819112095) (lf 11274616839) (lf 12819112095) (lf 12819112095)) (lf 11584834534455803985946) (lf 1827027) (lf 9445818464107209818288)) (node (node (lf 56628003282983) (lf 17046839422) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956087) (lf 139103053766869) (lf 9482770506746634698944))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 100617059360931) (lf 105563317338136) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705567) (lf 139103322218653)) (node (node (lf 1695879) (lf 3277119) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488486564) (lf 138550948364346) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926681079912863791333380) (lf 1062977070778040516)) (node (node (lf 31337759301641) (lf 3539321) (lf 31337759301641) (lf 31337759301641)) (node (lf 828761849185206420) (lf 139654083887216) (lf 828761849185206420) (lf 828761849185206420)) (lf 14832771277) (lf 68726792429645)) (node (node (lf 12819095703) (lf 12214919222) (lf 12819095703) (lf 12819095703)) (lf 105016045559979) (lf 14967005335) (lf 1728691))) (node (node (node (lf 303109) (lf 3260685) (lf 303109) (lf 303109)) (node (lf 97318121824393) (lf 109962437656616) (lf 97318121824393) (lf 97318121824393)) (lf 140200551833759) (lf 123710025195679)) (node (node (lf 1812111379) (lf 3457353) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 125357748158536) (lf 16040583343) (lf 16040583343)) (lf 56630151012419) (lf 66527500754985)) (node (node (lf 102815008792731) (lf 1187845) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558581) (lf 14966989007) (lf 139104127590573)) (node (node (lf 8264866511433774596240) (lf 1916935) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738222026797) (lf 16711950537) (lf 208915598770268))) (node (node (node (lf 79790579942186610048679940) (lf 3473689) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129204361732267) (lf 119858847760436) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744829) (lf 12986944728738600452128)) (node (node (lf 29139004497941) (lf 3440987) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607919) (lf 123159932829786) (lf 132504104607919) (lf 132504104607919)) (lf 128107132035269) (lf 136904835899561)) (node (node (lf 4093878299) (lf 13422862408) (lf 4093878299) (lf 4093878299)) (lf 66524816023593) (lf 101553901350691461298487312) (lf 140203773485263)) (node (node (lf 8338730055520019054755) (lf 12214255633) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 95509714816837451367415836) (lf 122610245001371) (lf 141304358887647))) (node (node (node (lf 1417349) (lf 3522857) (lf 1417349) (lf 1417349)) (node (lf 4094042157) (lf 12214648886) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 1876069)) (node (node (lf 7822230220957885309060) (lf 3457383) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550824099) (lf 15705342052) (lf 12550824099) (lf 12550824099)) (lf 981897982156300482) (lf 130307900137643)) (node (node (lf 8117414157133615939732) (lf 16644087928) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280873) (lf 1744981) (lf 132507192107217)) (node (node (lf 125905692565667) (lf 835601) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697964) (lf 68725987057749) (lf 141304358904033)))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 123155503644696) (lf 819750800901554310) (lf 819750800901554310)) (lf 140200686117051) (lf 8265136760400524181660)) (node (node (lf 927837191354318982) (lf 3473729) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 119859653066816) (lf 4228243499) (lf 4228243499)) (lf 125908377182403) (lf 1062977070777794724)) (node (node (lf 10330428896601853558792) (lf 3391869) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 105015777091763) (lf 15906611405) (lf 139104396091627)) (node (node (lf 1318945) (lf 13422362631) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 1745097) (lf 991287))) (node (node (node (lf 1351813) (lf 3211535) (lf 1351813) (lf 1351813)) (node (lf 101716705222821) (lf 125355600674856) (lf 101716705222821) (lf 101716705222821)) (lf 9371810785588751483038) (lf 14967070927)) (node (node (lf 12013707411) (lf 3342667) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622121) (lf 136352864600136) (lf 35737416622121) (lf 35737416622121)) (lf 927851487757353094) (lf 62129454227497)) (node (node (lf 120409073885339) (lf 10201636888) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558569) (lf 16040714443) (lf 9298240007367613317292)) (node (node (lf 1335331) (lf 16643981319) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 1794139) (lf 1711436585126035516))) (node (node (node (lf 7379382255801213173892) (lf 3195163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082649251) (lf 15704948788) (lf 102816082649251) (lf 102816082649251)) (lf 106115557171377) (lf 1585320401323032608)) (node (node (lf 83417800140907063963435012) (lf 3408225) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607913) (lf 131956025983066) (lf 132504104607913) (lf 132504104607913)) (lf 50033081294923) (lf 132506789159081)) (node (node (lf 6241624093) (lf 14630821978) (lf 6241624093) (lf 6241624093)) (lf 101717107974313) (lf 8855378520966094717072) (lf 1974385)) (node (node (lf 29140078338083) (lf 12885426193) (lf 29140078338083) (lf 29140078338083)) (lf 103916399665309) (lf 999920078253801626) (lf 140754603065566))) (node (node (node (lf 1679533) (lf 3309873) (lf 1679533) (lf 1679533)) (node (lf 7315365933) (lf 138550679928886) (lf 7315365933) (lf 7315365933)) (lf 15235342531) (lf 1603338648727093284)) (node (node (lf 10268893331) (lf 3408241) (lf 10268893331) (lf 10268893331)) (node (lf 33538930286629) (lf 139653278580836) (lf 33538930286629) (lf 33538930286629)) (lf 7315497035) (lf 129207851638955)) (node (node (lf 6375612447) (lf 17046741118) (lf 6375612447) (lf 6375612447)) (lf 136902151184537) (lf 1531274456545656852) (lf 132507057856721)) (node (node (lf 125906229469349) (lf 16107044881) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808193998979228) (lf 68725718556749) (lf 141304224751841)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678582308) (lf 131951596797976) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117039) (lf 1826911)) (node (node (lf 401425) (lf 3391811) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 15705047104) (lf 11879702695) (lf 11879702695)) (lf 7822338331541218279556) (lf 62129454243941)) (node (node (lf 6789122479188201341064) (lf 3506557) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 100617327796375) (lf 5436465223) (lf 130307900350669)) (node (node (lf 53328528777241) (lf 14630469639) (lf 53328528777241) (lf 53328528777241)) (lf 102816351084699) (lf 2040033) (lf 2039929))) (node (node (node (lf 319495) (lf 3522835) (lf 319495) (lf 319495)) (node (lf 8560081976655523119240) (lf 136350717116456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35737953509409) (lf 140202699612319)) (node (node (lf 14161207443) (lf 3375445) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672361) (lf 123159530176596) (lf 62125695672361) (lf 62125695672361)) (lf 57729796874249) (lf 66528037642313)) (node (node (lf 120409073868947) (lf 12080685108) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136281) (lf 1712209) (lf 62129856897071)) (node (node (lf 11476967587) (lf 17046683655) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 12765570287955624935450) (lf 141304224522429))) (node (node (node (lf 630801) (lf 3359011) (lf 630801) (lf 630801)) (node (lf 837765199746654370) (lf 139650057355316) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595545760) (lf 17248821409)) (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827363070096) (lf 125359358771296) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 120410416455883) (lf 1080992018976014504)) (node (node (lf 12684861595) (lf 15301910628) (lf 12684861595) (lf 12684861595)) (lf 106115288719513) (lf 14698586323) (lf 62129454063665)) (node (node (lf 55528357437477) (lf 14227767313) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138605) (lf 53332555817045) (lf 140203706269886))) (node (node (node (lf 647185) (lf 3473717) (lf 647185) (lf 647185)) (node (lf 12684992683) (lf 116560715481146) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 128108474425509)) (node (node (lf 100615985488019) (lf 3506545) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387141674136010772) (lf 16912449638) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 6241755205) (lf 1062978719843958954)) (node (node (lf 6375858207) (lf 1187975) (lf 6375858207) (lf 6375858207)) (lf 9150449853405299277976) (lf 14295802005) (lf 9445818464107210014928)) (node (node (lf 8412526040113556504708) (lf 16912449553) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356244511) (lf 139103322218715) (lf 141303956250817)))) (node (node (node (node (lf 873787397950718084) (lf 3227913) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678565896) (lf 98967321215016) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551866551) (lf 69825498701903)) (node (node (lf 1450129) (lf 3342661) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 139650862661696) (lf 12819226795) (lf 12819226795)) (lf 8412670172896167501956) (lf 66528037642343)) (node (node (lf 50031738707987) (lf 57349) (lf 50031738707987) (lf 50031738707987)) (lf 828762948696850582) (lf 6375989319) (lf 139104396091621)) (node (node (lf 106113677910173) (lf 15301640199) (lf 106113677910173) (lf 106113677910173)) (lf 846779546229620890) (lf 2039961) (lf 17249018041))) (node (node (node (lf 1368199) (lf 3227927) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 102266661453876) (lf 1400875) (lf 1400875)) (lf 11806208975238511067168) (lf 1843297)) (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 131955623329876) (lf 97318524526761) (lf 97318524526761)) (lf 12101532530700077006856) (lf 136905372803301)) (node (node (lf 981886983818403986) (lf 12483338298) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339638497305) (lf 62127843418185) (lf 132507192090831)) (node (node (lf 12013854883) (lf 11274616849) (lf 12013854883) (lf 12013854883)) (lf 68723839311901) (lf 122610379350171) (lf 140754468700348))) (node (node (node (lf 1286289) (lf 3408169) (lf 1286289) (lf 1286289)) (node (lf 3288703019) (lf 116560447045686) (lf 3288703019) (lf 3288703019)) (lf 1597507) (lf 15369789603)) (node (node (lf 6641530511650192507012) (lf 3457381) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 136354475212896) (lf 12148170899) (lf 12148170899)) (lf 120410416439491) (lf 131407546245323)) (node (node (lf 14832378013) (lf 1917061) (lf 14832378013) (lf 14832378013)) (lf 136901614297241) (lf 1728707) (lf 13577312605488242360368)) (node (node (lf 88255274414894044026257412) (lf 15033171985) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139101174472861) (lf 51133398294605) (lf 141304359002305))) (node (node (node (lf 1433745) (lf 3391803) (lf 1433745) (lf 1433745)) (node (lf 15906250925) (lf 12483084346) (lf 15906250925) (lf 15906250925)) (lf 55531042021443) (lf 130307766132933)) (node (node (lf 6715326495144419672198) (lf 3424633) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103916265447573) (lf 16913350780) (lf 103916265447573) (lf 103916265447573)) (lf 13758980293) (lf 62129722662989)) (node (node (lf 14966595743) (lf 11275395112) (lf 14966595743) (lf 14966595743)) (lf 1414164371881812010) (lf 1728663) (lf 9445818464106941382832)) (node (node (lf 56628540153895) (lf 92369177608216) (lf 56628540153895) (lf 56628540153895)) (lf 34638576148527) (lf 121510733455517) (lf 9482761497348356702400))))) (node (node (node (node (node (lf 548883) (lf 3227907) (lf 548883) (lf 548883)) (node (lf 783718705347707014) (lf 109961363914776) (lf 783718705347707014) (lf 783718705347707014)) (lf 96114251522628260181950494) (lf 139103053717709)) (node (node (lf 1433759) (lf 3350935) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 139650460008506) (lf 1433647) (lf 1433647)) (lf 97926681115943859833552900) (lf 1062977070778040484)) (node (node (lf 31338296188937) (lf 3187075) (lf 31338296188937) (lf 31338296188937)) (node (lf 846776247694688404) (lf 138555109113976) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906513101) (lf 68726792429613)) (node (node (lf 14966579351) (lf 12483354682) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 14966907031) (lf 15168323762))) (node (node (node (lf 565253) (lf 3293453) (lf 565253) (lf 565253)) (node (lf 128104984289447) (lf 116559507521576) (lf 128104984289447) (lf 128104984289447)) (lf 7084410014100092207262) (lf 17114603743)) (node (node (lf 1234000593027235859) (lf 3539273) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 8781505959783715651750) (lf 13422608456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13490512067) (lf 57731273269289)) (node (node (lf 120407194837147) (lf 1089553) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813353) (lf 16040730831) (lf 8855504637150434525356)) (node (node (lf 8265006124671624773776) (lf 1917063) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738222026781) (lf 16711950489) (lf 208915598770236))) (node (node (node (lf 79791760605864921497911300) (lf 3490073) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102815948431523) (lf 123157382692916) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744825) (lf 1585320401457348640)) (node (node (lf 46731190542357) (lf 3490139) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766697) (lf 125358956118106) (lf 106114751766697) (lf 106114751766697)) (lf 15638012101) (lf 128108474212521)) (node (node (lf 4093911069) (lf 14227767301) (lf 4093911069) (lf 4093911069)) (lf 66524816023577) (lf 132505178595533) (lf 140203773485231)) (node (node (lf 1351717) (lf 12215001142) (lf 1351717) (lf 1351717)) (lf 106115557187765) (lf 999920078253867210) (lf 141304358887615))) (node (node (node (lf 1679493) (lf 3309867) (lf 1679493) (lf 1679493)) (node (lf 7315267629) (lf 15704965174) (lf 7315267629) (lf 7315267629)) (lf 14161584323) (lf 59930162274341)) (node (node (lf 1237015) (lf 3309933) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 131956697071716) (lf 12550824083) (lf 12550824083)) (lf 1053955576194228418) (lf 131407411962059)) (node (node (lf 1302559) (lf 16912449541) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 186923151433796) (lf 141303419363561)) (node (node (lf 125906229436579) (lf 1187942) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697948) (lf 53332555767837) (lf 141304358904001)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 125354526933016) (lf 1384489) (lf 1384489)) (lf 106115691372719) (lf 9298167940976811344028)) (node (node (lf 1187857) (lf 3506497) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 123158187999296) (lf 4228243495) (lf 4228243495)) (lf 125907840344261) (lf 61029808136231)) (node (node (lf 10330428900450345598984) (lf 3416479) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 101717107957927) (lf 8707854109071898132676) (lf 132507057873101)) (node (node (lf 53328528793625) (lf 13422878792) (lf 53328528793625) (lf 53328528793625)) (lf 105015911276715) (lf 2040021) (lf 1040487))) (node (node (node (lf 1613957) (lf 3244303) (lf 1613957) (lf 1613957)) (node (lf 128104984289445) (lf 11275124776) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588483047582) (lf 17114587355)) (node (node (lf 14161191059) (lf 3178833) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688745) (lf 138551887888456) (lf 62125695688745) (lf 62125695688745)) (lf 1646665) (lf 66527500738633)) (node (node (lf 102815008776339) (lf 11274616837) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558553) (lf 16040714439) (lf 1957999)) (node (node (lf 2885984291) (lf 16644104312) (lf 2885984291) (lf 2885984291)) (lf 68723570860085) (lf 52233044189211) (lf 1711436585126035516))) (node (node (node (lf 7379454313395251101828) (lf 3244315) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204361715875) (lf 131953475846196) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728433) (lf 17248821471)) (node (node (lf 86321931657363) (lf 3440993) (lf 86321931657363) (lf 86321931657363)) (node (lf 7084346957107568115856) (lf 136354072559706) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 50032947060803) (lf 136904835670185)) (node (node (lf 85837127663781805736280084) (lf 15033171973) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107974297) (lf 8855446076609906966672) (lf 62129856946257)) (node (node (lf 55528357404707) (lf 12886089792) (lf 55528357404707) (lf 55528357404707)) (lf 139100906021045) (lf 990912328639266970) (lf 140754603065534))) (node (node (node (lf 918828892453732484) (lf 3375413) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 90673421238059478307651620) (lf 139650191573046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14161633475) (lf 13134568226422339960868)) (node (node (lf 100615985504407) (lf 3441009) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387141674337476644) (lf 1917030) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 5436448837) (lf 1071986469458690250)) (node (node (lf 2080595991) (lf 139271) (lf 2080595991) (lf 2080595991)) (lf 136901614182553) (lf 121510330785941) (lf 141303419347153)) (node (node (lf 125906229502117) (lf 16107315312) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 68725718556701) (lf 141304224751809)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 89464347790445215167578120) (lf 136349643374616) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200686117023) (lf 53332690034767)) (node (node (lf 663569) (lf 3490115) (lf 663569) (lf 663569)) (node (lf 12819243183) (lf 131954281152576) (lf 12819243183) (lf 12819243183)) (lf 8412634141899923931268) (lf 66527500755045)) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 6376005711) (lf 130307900350637)) (node (node (lf 53330676293661) (lf 14630838362) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844221098) (lf 1843353) (lf 206716307046456))) (node (node (node (lf 581639) (lf 3326229) (lf 581639) (lf 581639)) (node (lf 8560118005452542083208) (lf 138549740404776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208975238779568176) (lf 17114587343)) (node (node (lf 12013756563) (lf 3391829) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 125358553464916) (lf 62126769446957) (lf 62126769446957)) (lf 12101532530700077023300) (lf 66528037642281)) (node (node (lf 837756402579759250) (lf 12214255621) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542185) (lf 53331750412361) (lf 69826572574799)) (node (node (lf 12013838499) (lf 17046757502) (lf 12013838499) (lf 12013838499)) (lf 35738221977629) (lf 1558296054712582170) (lf 139104127525053))) (node (node (node (lf 237573) (lf 3391779) (lf 237573) (lf 237573)) (node (lf 1053937981860438178) (lf 102266795671606) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595480224) (lf 9445746397716005126304)) (node (node (lf 117110136283283) (lf 3539297) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 15033221216) (lf 12282405043) (lf 12282405043)) (lf 129206509478091) (lf 1117020815994978472)) (node (node (lf 14832345243) (lf 835589) (lf 14832345243) (lf 14832345243)) (lf 136902151184567) (lf 14295916739) (lf 13577312605488510992464)) (node (node (lf 55528894308389) (lf 14228267092) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138589) (lf 53332555817037) (lf 141304359002361))) (node (node (node (lf 647199) (lf 3506485) (lf 647199) (lf 647199)) (node (lf 15906218155) (lf 119859250413626) (lf 15906218155) (lf 15906218155)) (lf 46734143692867) (lf 130307497681093)) (node (node (lf 10671546515) (lf 3539313) (lf 10671546515) (lf 10671546515)) (node (lf 11363464596172608667668) (lf 17046683750) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497029) (lf 1071985919098699946)) (node (node (lf 10805829787) (lf 10200743943) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 121510330671253) (lf 9445818464107210014896)) (node (node (lf 1368103) (lf 16912621692) (lf 1368103) (lf 1368103)) (lf 69823350956091) (lf 123709890977949) (lf 141303956119745)))) (node (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 101716168335525) (lf 100066832859176) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866543) (lf 69825498701855)) (node (node (lf 1712273) (lf 3375433) (lf 1712273) (lf 1712273)) (node (lf 16040452267) (lf 116561655005256) (lf 16040452267) (lf 16040452267)) (lf 1630279) (lf 62129454243913)) (node (node (lf 10404224882845128286226) (lf 1105925) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855785096552431766) (lf 7449862223) (lf 139104396091597)) (node (node (lf 106113677910169) (lf 15301927012) (lf 106113677910169) (lf 106113677910169)) (lf 855786745484361882) (lf 16711950549) (lf 16712016057))) (node (node (node (lf 1630343) (lf 3277079) (lf 1630343) (lf 1630343)) (node (lf 32438747504683) (lf 105565196386356) (lf 32438747504683) (lf 32438747504683)) (lf 11806208974138999439392) (lf 53332689952801)) (node (node (lf 29138736029715) (lf 3539285) (lf 29138736029715) (lf 29138736029715)) (node (lf 132503030849709) (lf 136353669906516) (lf 132503030849709) (lf 132503030849709)) (lf 13490512069) (lf 132506789388489)) (node (node (lf 981886983952621714) (lf 12885426181) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524279119913) (lf 62128917192781) (lf 132507192090799)) (node (node (lf 15235080355) (lf 11275477032) (lf 15235080355) (lf 15235080355)) (lf 68723570810925) (lf 121510733439131) (lf 139104060407996))) (node (node (node (lf 1417361) (lf 3424553) (lf 1417361) (lf 1417361)) (node (lf 3020251173) (lf 119858981978166) (lf 3020251173) (lf 3020251173)) (lf 5033730115) (lf 15772442819)) (node (node (lf 7822122132367603810436) (lf 3506533) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550856883) (lf 138553498501216) (lf 12550856883) (lf 12550856883)) (lf 129206509461699) (lf 131407546245291)) (node (node (lf 12684861589) (lf 16107044869) (lf 12684861589) (lf 12684861589)) (lf 106115288703145) (lf 1728659) (lf 13577312604388730732592)) (node (node (lf 99517145063587) (lf 15033573472) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 68725718605909) (lf 141304358969585))) (node (node (node (lf 1695889) (lf 3440955) (lf 1695889) (lf 1695889)) (node (lf 12684992677) (lf 15704997946) (lf 12684992677) (lf 12684992677)) (lf 46734412161093) (lf 130307766132901)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 17047568510) (lf 103915996881045) (lf 103915996881045)) (lf 14832738507) (lf 62129722662957)) (node (node (lf 10671579287) (lf 12080021511) (lf 10671579287) (lf 10671579287)) (lf 1414164371881811994) (lf 1827015) (lf 9445818463007429755056)) (node (node (lf 56628003266595) (lf 98966247473176) (lf 56628003266595) (lf 56628003266595)) (lf 34638576148511) (lf 139103053766861) (lf 3162371))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 819747502366670982) (lf 116558433779736) (lf 819747502366670982) (lf 819747502366670982)) (lf 106115691405495) (lf 139103053717661)) (node (node (lf 1695903) (lf 3408193) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 109964048269376) (lf 3288719403) (lf 3288719403)) (lf 125907571876035) (lf 1044961022799544484)) (node (node (lf 84626873552489231146975240) (lf 3219847) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 846777897163456660) (lf 139654620758136) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738501) (lf 13429788191944442740780)) (node (node (lf 14966841503) (lf 12885426183) (lf 14966841503) (lf 14966841503)) (lf 103916399648939) (lf 122059885166742) (lf 1040505))) (node (node (node (lf 1122437) (lf 3326221) (lf 1122437) (lf 1122437)) (node (lf 128105521160359) (lf 119858042454056) (lf 128105521160359) (lf 128105521160359)) (lf 9371810785588751548590) (lf 140202833862863)) (node (node (lf 10134659219) (lf 3162443) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 15705112648) (lf 1450033) (lf 1450033)) (lf 13893181639) (lf 66528037642341)) (node (node (lf 102814874558611) (lf 1187973) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813337) (lf 13893198023) (lf 9298240007368015970476)) (node (node (lf 8265006124671624741008) (lf 16107044871) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723839311931) (lf 16711753881) (lf 208915598639164))) (node (node (node (lf 110512261243017) (lf 3522841) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204227498147) (lf 125356405981236) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744817) (lf 12986944728738600452128)) (node (node (lf 46732801155093) (lf 3318163) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833321) (lf 14630568026) (lf 132503030833321) (lf 132503030833321)) (lf 8560226109437932765320) (lf 136905372803273)) (node (node (lf 6241394717) (lf 14228168788) (lf 6241394717) (lf 6241394717)) (lf 66524279021593) (lf 132506252353743) (lf 1080995317913600174)) (node (node (lf 29139809902627) (lf 12482723857) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472891) (lf 8191345281055680184474) (lf 141304358756543))) (node (node (node (lf 1417373) (lf 3440941) (lf 1417373) (lf 1417373)) (node (lf 4094009381) (lf 131953610063926) (lf 4094009381) (lf 4094009381)) (lf 15235326147) (lf 1603340847951945796)) (node (node (lf 10256632915856606773254) (lf 3342701) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 6863008549520194945170) (lf 136354743648356) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1679437) (lf 131407411962027)) (node (node (lf 2214846491) (lf 16912523388) (lf 2214846491) (lf 2214846491)) (lf 106115288604825) (lf 186923151433748) (lf 141303419363505)) (node (node (lf 99517413531813) (lf 1916945) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401632412) (lf 68725987057741) (lf 141304358772929)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 10201382936) (lf 57727649128485) (lf 57727649128485)) (lf 106115691372703) (lf 9298167940976811278492)) (node (node (lf 139273) (lf 3522881) (lf 139273) (lf 139273)) (node (lf 7449600047) (lf 125357211287616) (lf 7449600047) (lf 7449600047)) (lf 125908377215173) (lf 13208364209916567142438)) (node (node (lf 10330428900450345582600) (lf 3441021) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 105015777091735) (lf 1695823) (lf 132507057873069)) (node (node (lf 53330676293663) (lf 14227767303) (lf 53330676293663) (lf 53330676293663)) (lf 105015911276699) (lf 1745049) (lf 1040439))) (node (node (node (lf 73735) (lf 3260687) (lf 73735) (lf 73735)) (node (lf 128105521160357) (lf 15704850472) (lf 128105521160357) (lf 128105521160357)) (lf 9371806279240076607646) (lf 14967070879)) (node (node (lf 10403111059) (lf 3211601) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 139651399532616) (lf 62126769446959) (lf 62126769446959)) (lf 40136939708425) (lf 66527500738601)) (node (node (lf 120407194820755) (lf 11275378728) (lf 120407194820755) (lf 120407194820755)) (lf 31339772715033) (lf 16040845519) (lf 69826572574823)) (node (node (lf 1306066984232058915) (lf 16912449543) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 68723570860077) (lf 1558297154291458122) (lf 141304224653533))) (node (node (node (lf 237585) (lf 3440925) (lf 237585) (lf 237585)) (node (lf 129205167055019) (lf 136351522422836) (lf 129205167055019) (lf 129205167055019)) (lf 7121298999747529801888) (lf 15101305041)) (node (node (lf 99516071190675) (lf 3473761) (lf 99516071190675) (lf 99516071190675)) (node (lf 8855234388183685070992) (lf 138553095848026) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 50033081278531) (lf 1117024664621449416)) (node (node (lf 10805813403) (lf 15033475168) (lf 10805813403) (lf 10805813403)) (lf 136901614297269) (lf 8855446076609906933904) (lf 62129856946225)) (node (node (lf 55528894275619) (lf 13422362641) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021037) (lf 999919527894007962) (lf 140754602934462))) (node (node (node (lf 253969) (lf 3391797) (lf 253969) (lf 253969)) (node (lf 11879686315) (lf 105565599039546) (lf 11879686315) (lf 11879686315)) (lf 15235375299) (lf 130307766132963)) (node (node (lf 10671562903) (lf 3457393) (lf 10671562903) (lf 10671562903)) (node (lf 1387141674337476628) (lf 16107044966) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 6241787981) (lf 1071986469458690218)) (node (node (lf 6375596059) (lf 1187847) (lf 6375596059) (lf 6375596059)) (lf 7084382990303170461848) (lf 14832804037) (lf 141303419347121)) (node (node (lf 6641602578041397330052) (lf 16643981329) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356244535) (lf 123709890978005) (lf 141304224686273)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 89464347826474012186542088) (lf 138548666662936) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 105015911309487) (lf 69825498701915)) (node (node (lf 1187977) (lf 3178821) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 136352327729216) (lf 16040468655) (lf 16040468655)) (lf 8412670170696942895236) (lf 57731273498697)) (node (node (lf 50031738724379) (lf 3359103) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552530086) (lf 5302214727) (lf 139104127639757)) (node (node (lf 53330676293657) (lf 15033171975) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844221082) (lf 2040009) (lf 17249018089))) (node (node (node (lf 1122439) (lf 3162391) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123400) (lf 139649252048936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779568160) (lf 17114587295)) (node (node (lf 14161240211) (lf 3424597) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446953) (lf 14227914836) (lf 62126769446953) (lf 62126769446953)) (lf 12101532526851584983048) (lf 62129453998121)) (node (node (lf 981871590655615122) (lf 12214902838) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542169) (lf 62128917192783) (lf 69826572574767)) (node (node (lf 15235063971) (lf 10200743953) (lf 15235063971) (lf 15235063971)) (lf 68723839311925) (lf 122610379350227) (lf 140754468831452))) (node (node (node (lf 630789) (lf 3227941) (lf 630789) (lf 630789)) (node (lf 1053944579064430763) (lf 105565330604086) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933327044768) (lf 15772459235)) (node (node (lf 99516339658901) (lf 3391845) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550840499) (lf 15705309280) (lf 12550840499) (lf 12550840499)) (lf 129206375243971) (lf 1117024664621220008)) (node (node (lf 10805813397) (lf 1089638) (lf 10805813397) (lf 10805813397)) (lf 101717107875993) (lf 14295916691) (lf 13577312605488510992432)) (node (node (lf 55528894341157) (lf 14630469649) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472885) (lf 68725987057755) (lf 141304359002353))) (node (node (node (lf 9961593105864873607174) (lf 3522869) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686309) (lf 123157785346106) (lf 11879686309) (lf 11879686309)) (lf 46734412128323) (lf 130307497681061)) (node (node (lf 12282159251) (lf 3252619) (lf 12282159251) (lf 12282159251)) (node (lf 103916265447603) (lf 16108044400) (lf 103916265447603) (lf 103916265447603)) (lf 7315628109) (lf 1941613)) (node (node (lf 10805829783) (lf 10201653272) (lf 10805829783) (lf 10805829783)) (lf 34638710399003) (lf 990909030104334484) (lf 8892402629997261095088)) (node (node (lf 56627600613411) (lf 17046683665) (lf 56627600613411) (lf 56627600613411)) (lf 35738356211759) (lf 121510733455565) (lf 9482770506747171569856)))) (node (node (node (node (lf 73733) (lf 3195149) (lf 73733) (lf 73733)) (node (lf 92919941079177) (lf 102265856147496) (lf 92919941079177) (lf 92919941079177)) (lf 140200551866527) (lf 15101321435)) (node (node (lf 1204243) (lf 3408201) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 119860189937736) (lf 12819226791) (lf 12819226791)) (lf 56629748359235) (lf 62129454243881)) (node (node (lf 10404368998033204142098) (lf 1106053) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855784546461073558) (lf 14027448523) (lf 139104396091565)) (node (node (lf 123708011454621) (lf 835591) (lf 123708011454621) (lf 123708011454621)) (lf 1548349) (lf 16711852233) (lf 140754200363192))) (node (node (node (lf 1122313) (lf 3408153) (lf 1122313) (lf 1122313)) (node (lf 32438613270563) (lf 109963242962996) (lf 32438613270563) (lf 32438613270563)) (lf 106115691421881) (lf 53332555735073)) (node (node (lf 46730922074131) (lf 3359067) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751783081) (lf 138552693194836) (lf 106114751783081) (lf 106114751783081)) (lf 15638012103) (lf 132506789388457)) (node (node (lf 1286173) (lf 12885991488) (lf 1286173) (lf 1286173)) (lf 66524279119897) (lf 62128917192777) (lf 140203907735759)) (node (node (lf 12013887651) (lf 12080021521) (lf 12013887651) (lf 12013887651)) (lf 68723570810909) (lf 121510733373595) (lf 2089087))) (node (node (node (lf 1679505) (lf 3457321) (lf 1679505) (lf 1679505)) (node (lf 7315234859) (lf 123157516910646) (lf 7315234859) (lf 7315234859)) (lf 1450199766641705027) (lf 15772442787)) (node (node (lf 7822230218758660702340) (lf 3539301) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388643) (lf 139653010145376) (lf 12282388643) (lf 12282388643)) (lf 129207314800843) (lf 130307900334283)) (node (node (lf 14832345237) (lf 16107217008) (lf 14832345237) (lf 14832345237)) (lf 136902151184565) (lf 14698569923) (lf 132507192107241)) (node (node (lf 125905424130211) (lf 15301640209) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 51133398294557) (lf 141304358969569))) (node (node (node (lf 1302663) (lf 3522875) (lf 1302663) (lf 1302663)) (node (lf 15906218149) (lf 131953878499386) (lf 15906218149) (lf 15906218149)) (lf 55531042054213) (lf 128108474179749)) (node (node (lf 18143619768329) (lf 3473785) (lf 18143619768329) (lf 18143619768329)) (node (lf 846777897163571364) (lf 136355548954736) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906480331) (lf 68727060930637)) (node (node (lf 12819095707) (lf 12080701492) (lf 12819095707) (lf 12819095707)) (lf 1414163272302936090) (lf 1826967) (lf 1859795)) (node (node (lf 100616656707747) (lf 100065759117336) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705591) (lf 139103053766813) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2464782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcec403892c922f0c843cf8691122e24f42cb89410b1a25142c9894d01fa0094010801f124215ac45a880d113e12ec29f895d0d9224b45e0832f126924862e885e3173e259248bc5971282164c4a68321004a007c1a0892d0f3e1a44403c6c90d8625744a8853f100e2fb425d48a98b2625342c689450b2e25045f9802500421f543ee896512ba178c490487d922e15aa001c8b5121a232a000c00101ca0094010801f1152164c2c68597129a25144a0800307da24e449e819710fa043c5f5896892732ef445a88bb101a204c43a8939126a2f4c5bd487d87da008c010801f032e0fe40878935107e2f4c4068b9d1261000e2cb89410b1a25142c9894d17e225a45ea893d004a0084001887d0ad622d445d880d102621d449c8bbb126924e65bb889f10b60094011801f0d222f8c10b84bb125a14fc5ed487d804600842e885e312ca1eec1cf83d7078e24c449c82f510e20df4407887c80070094010801f021e20fc40688b50ad617442f189650f760e7c1eb800297d720fc40688b50ad6174c5d2894897ab0094010801f032e043c41f8841101a203c45a88890ad610dc2e885e3073e1eec4b248a991520094010801f17e225a43ef87d5129a25940cb810f107e203445a858d17962512454c8a912792efe3098648977311842554bb5879a1ef25d1c13307392e7e1eb87ba9237240c10b8863902a218a454c7e117e5217647e885c9097190c3d34817972e2d9a403c025004619aa401c71d17d51cde2088bb48c872c544384377962a22da0b6c40717a9015616e841b072d000e321893080032de402a816d0002246c5dc830901ce20e4401884b023a2efc0728025003e258400183ed06ee2f4c498864306420cec19b892d127a255439b879f0d221b3436485930b1a25044ae894d128a14fc5de8b8d09751cde3f08b9e8c87008c010801f021e0bd408fc86f107d015e3e68ba30f9d000e4b0805502da000448d8bb90612039c41c88031096047c08e883b100e20b44548bbf01ca0094011802117ea0c8439b8bf7127a164c2c6894d128a174c2b588b3116a22ec40b880d102622fc4658875000625a42088bd3063a24c419d82f30f3e24b41cf822508a1000e02b80030c2e16bc321851109a12fe614f808a97ef0c840128021068224b43cf85930b1a165c364894d128a25044ae85d3124315ac29f8917916e192c3fac80f11991cde490891b17ee1fd43f687e10fe625344b2896912ba185c2eb86451192205c48b87c10e6a1cdc03b4bf7804a008449e8bf112d21f543ef8965129a16341d385d7128a15ac45d87a71026244a5fac0250042007c087883f101a22d42c9858d129a25142e9856a97e725a45f8c78d12a92fbe443886f921a21ba5bbc02300422dda5f1c025003e1a445f184bb0a7e25725f6c89f11af243446b4beb8e3e01b25f4c901108b234c4224be7901e23ea424c90510912f9647d88fd11112f8e364895503f624b25dccbb912692f862ac862d0b912f7e16b839697bb1be4349866897b71b244ae4bd987ae0d242294bd7879a0e5a5eac2dd06312f4e16a834f06312f461d387a690bf21cc10b88119022217a5e7c62b09be173a5e6c72300d92f2e2f1856a97930da43cf4bc786a20c725e2c8f9178724344854bbf96f225840728bb9126a25543c6896917772eec5df4bc186aa247400e82d516de2ed414f8205002a06c417f830307aa163406e4bbf831624742c9894d032e24f41aa87e108220c6418e845705be0a4c1024bbd804a00842b44bbb86b2062c2c9894d032e24f43f08411063a115c112879e97731e444aa4bb786be1e7a5dac2d506920c625d9c3511763104418e4baf8fca115a5d6c1eb05fd2eae2a985ef0b912ea640a8876974f0da41658236974b18b43e74ba38c6e1d040454ba187b201b25cfc78d12d12e7643782f097370b541a5831a9733204c45d4b978ad22e5646d88f111712e4e1788b9191762e3e4698874971b227c5c5c90d11692e265a18872970f246448b4b858f020bfa5c1c62d0b0d2e062eb87a696ff0b8416f801a96fb0d543cf4b7796ee1e7a5bdcb7b126121e640b887896f7008c01082f096f31e244aa4b7786be0bc44984b758e221ee25b9c35f16e31fcc3cf4b4f969e21ba5b7c2d5069e0c6a5b6c3ad05d92dae43688e1923223825b4c50700d92d9e23f866a96b713f45ad4b658d0e1a14284849296c314b45b04b6384a21bd25b0c2a301152d7e3ee87ca96bb13fc2e64b5b89fe1eda5acc783071217225abc41f083a022a5aac65b0f092d4e39f8b518fae1f2a5a7c90d11f12d365058b4b818e2912471c8f111c52d2605d8566968f107c31b87d2968b04cc2e44b439022236a5a0c6330c62022a59fc80d116a159a59ec6890d061b0c0f74b29800e075c5944b3b8bfa01b259cc3d1164d2cde17182e500352cd637786f5050213fc0364b33838a070a598c7450e86022a415c82b103f0164401881e8ffb1ff40034b2f8cba13843794b2d8cba197c00d4b2b800e2ca602c87fd120a2072593c7190e2e01b2592c4df0c621712591c2d7078a0e5a590c6f9163f0edc3d24b1d88fe2a8258dc00700ee2004483882a963320ac03b4b17822a02ec05c4b15901e243a589c46708c61bb2588c55b0aba006a587cb0d15ce2bc43498afe961b2c34570869b15c92c3634a86a715dd2c2e09a800900d9) (ReplayFast.packedGroup 6 0x25cc03e8c8b19ca0ccc2ac8c8900f6249c4b9807d0f0a33ac2e78cdf071e0e4c59b838913d21bd4597870b0e9133ae62889f10b2e25cc03e84690955210647e884099d332744e24ce78dd6173a672cc5113e2164c6724b77921e23f45bb4ce598a227c402d805f0b1a1842450c8fd1141338e32b868299c31bac1ce438999120e2266fc07900b6337605a813496ff249c4b98b7e97e327a42ac858701ee0b7416f8bf109c2006a66dc2d50f0930d637c8c3499b30b743c24cd788fe15aa66ac367089d334e3c489f099a312ac00b801908d60b9c3c24ccf879a1092666c9cd19663242665ccc51115332634989e4998f2f9c3ca4bc5978a1e52662c8f111dd330e29f84b499830b5c3c24cbf8d761df2199c333197b18ec6078c9e996f23e43ca4cab818e2e3e2b388fb917623465c782ee914f1c444f4482d905a01da307c905114e1342199c05b00be182c307858f066616344f846a18e36316a199c78713f226e44ee8c890ba21a844f6833311f623f4466858b13a214fc325819711a11a863c389f919121f5c65587ca8667162c4e886a106661e5264bc6b90f2923464e6880f0dd11fd60cb86450fea1e52199c333192e271440789cc8d431a844f2480f8fb62f8a1c4c3890f9d16f646988d08713322402f805b071216f43ea87dd0fc21f7c3e989cd0c1e18444f4855313ea32242e8897300be01744938cb7072a1e0416e8b3705ae271465d89c106461bdc39583b709161eb4487880f10e20bb40e287970d0d32de4b989270dce1b743c28cbb166d16f664485bd13d231be39c87d296ef21c417745bd8712322403d807900ba016c3e98cbd072a0e5c2de813718de00545bb87848b7b16f40998cb70f0932f665a89f099771e0c2708b2f0726173a65ac2dd0dd31e2c4e24389991225cc02f805d00b6249c3d986e90f062cdc16b838907d61f9c30785cf09c227a2374c7b3191201f402f805d00b632d41f587e50fce184430785530dd132d63288cb499731be43334cb58f66322403e805f00b618443078553196a1f74374c7d30f0a32dc00b81330b9e0e7437484e4996f01f403d8973124e2cb43a34cb5996a27143c589f0996b016c02f87b30c22183c2a983c519121f4c3c28cb519561fea65ac07d00f625cc49387dd17a61d1c3738b2d015e0e725bbc6e704a9242e5bb890a99630d7c6584cb38fc2026c04c841106aa115a658c09b0132113c3e38458995f0eb43d34cad8dee32ac3bc480d901a242c3d14cab8e7227a2654c91517520bb264ac7490dd90cce1998c94994f065c1db8ca58c8a1e9c651cbc3119532266448ca18b1a327e62889f0993b1e444f24c9b822a16c264cc0d50609325e1a28c958b1e26e2649c7d718d932463c889c4991f31dc3c24c8d83aa19a2645c46b0955322602f805b19021894316860a990f1e3c4fc4c85818e0bc2641c53f0c8132064fc8c7f8f1a279263ec1d505da2e245b34c7b80b6249c07880f701b9204e45d8c53102623ca63cc05d124e06d40f74c77802a005c3304bd597aa22d2636cc6d13d11fd63fa88fa98eb0adc10c4c73832e1912638c34f138931be03c805b016e04da636c09d01361ce4385877898d70adc3ab4c6988fe1592633c39f05d931962b0813498c70d6418d4c6186c61e7a62fc5f30f75201e0cb880698bb13942e74c5b8fae1ee262cc7d70f6d223e3308784902b20544474b15962a236262bc34f05aa0bfa62ac53f0ea9314e29f875c98a31e244f24c4f86921162626c6f70f79312e05d8302989325bc491808d017e03145954c478faa1eda622c5970b1a274423f89d4920f064406181089003241c400482b905601da133c26704c210f2621c3630471310606182ee987f031c2b44c3d874210da61dc5d30ac9207640e805888ab102c22a4c39818e159a61bc6ad186b11fc33347ff972e199a3fec7ff0ff930ce1db87a69863031c1774c2f88fe30b63338b950ac92f3e2ac8bce985707546148b890cd130a606381d506760bc2613c905114d0f9623184fb09310f8e1f2806707c530962a985c898471eec3dc86071005308605880fa97430f6c5d04c1f8a0a14043414c1d86a20c5a60ccc191837180439087b698332f343db87b90c062e8260bcb5b09c530563e587cf082a2d82394c50b00da180c3944c138a0e124a608c5970b262a825facbf51822288c3558aa298231adc3548a2a981f164c4ee4c0d981a1cfc045897b1342165c352898c981b26f42cb89d10d4a2792605c039007a161a604c05d00be0274394877c980f2abc3588aea97eb2fd45724c0197fa1c843918c00980b250c352895698072ff438f871d18032cec0368bff87b61eea5fec7b70f720f6459d4bfb867601040874bf78b1a2b025facaa90d6228c25f9cbf3154a1ac45164bf38d2e1a645114bf18ab2173c2e28587015e17fc09a4b3b8bfe2cea5f5c4130e821f425f1c4110f9d2f6e1f7843697ab20344658644979707fc18d48a391e2228a5e0c6f70d052eee10f8302973b09f40364b7b86ca1e7a5bcc73916bd2dde486885a92cb0adc10d494583d61afc342492d87be0f7449649398cae1bba49ac6570f0900060008b7912c124b638e806c924300940108bca922f0b5c1e282fe91530eb41be48078a7e1922080c7810ddd00060728001020222a42cb89410b2625341908025003e1e7c34889171262)) (q (ReplayFast.packedGroup 6 0x22ee034806b07c121de18182ff02ba03723b5ca7d074e2a4a3b1cb6505ef00b4343405790ee015c01c803b00fe02044bf8b6f05ee0be462d870b13490be61eb8cce85ef015c3ee87cd0e72269212bc6c918c1015e4688c6d0fba015c12b82950e821f7463687cb0c4a23442cb8d1d0ed61de437b869110ee0bdc17c895714922a9440183df0f76308c2e88c2f156d0be63ee8c6d0b2e234443b82570e820a5421087cb0c4a347417b876b0ef21bdc3488791147224dc52c880307be1eec61185d1185e296a17bc6bb0ed61de43858ae284af31b446887dd0b2e022c31b841508461f2c5bc85930ec60bdc2cd825705f21aec57142f98fba21dc17c88d118da022c31b8b790f3e0dbc6888bec85f31dfc364879f06c624cc5238b110e36077c342425791a231b404586370fba2de443b82570d921e7c1b18a4a84af2344636808b05ee166c2c68593084610545ab8d1718da1f742cb88771176234404586370f962de446d82f917e608243c1877f0ec62ee43af8c5b02c2182c032806b1622095c49681c297732fcc3ee879f06de2ee45f6cc5b0efa0f741664bb98f6a1c74305815f060a24b60e28cfb19e5236e3ee8c590f761d7c3cf836f07be256c40142f98fba1e4c2e88c590f7624b43af879f06de0f7c401894f0ba6252a17bc7dd0c6e1f2c0c1858d16f2108c63688d116ae165c66885870b3612745dc84ab08d61e1446d8c5b05f20bdc606879f0d221b2457187b70ba2302c5178b4119ee2fb468a4cf78f22296245ac90d116a1592605cab7154a283c5168bed88fe01042b28b8d096d236e37b871b0ebe1e7c1b18ae317e628bc5f68791156e2a9446d8a0e97db296c52c89ff11b711fc020866717da12da45dc8d118da1f7431685590f9e1f2c5bc8c0b0e82022c0bf81830b92173c2c385fd19ed21de46887dd0b2e31b417488770c5a15643e787cb18162d5c3a0808b0846060c668487785d21f742cb88db1176344c0088013123e267435d871b0f3e1edc62d858d0b2605846098877079e182c606850303de08ac3be4d1391a231b43ee805711b622ec468859718da2d5c43b8c5b1a231c6c5714bf980762fe246dc8d118da1f74385873918b61f34688838316ae1bc40098c169177163446887dd0b2e31b445d86f718b6236c43b48bb91a21f7463688bb11b7236c682c741083a1f3246dc9a51a0922ee3ee859710ee236c2cd87bb0d9217443cf832106d20d6445d48d18c6a2d4a45dcd171a262a9c23f86970aca29ec5078a911176031c1d088d09a2f2adc68ac79114b5344e6168cfb88fe2a9a585c2c10e821dea46dc58d0fba165c43b8c5b0e361c2c37b87bb0ba231b45f98b0b1a261f3c5a98cfb17e6105421188da96171d0458587cc9a2718dc31a8cfa9617104c2108b0b11b728bc68a81d50cd2236c47888b91a260e845448c69150d344e5398c6914e12c2e53c8a8f0742345a43bcd110e821cfc39c8c6d0fba21dc585862d0ab217f43e78c0b011605fc0c185cf0b0e33de23484e4961721dc0b08b0b00d6164c2c6860a961721dc0b08cf71a221d0439f873905d231b41f08b0b0c6e33ee4d2808a981b1aec3454b0b8fba31b439f8741073e1f3c407843f082a1e7c0458c0d0b1a1aec4c6898312f626444ce832518f921de3ee8c6d1a223164140871b0e3a1d7c3cf83210b36164c43b862d0ab21f3c2e4817f02a62c2a67bc7dd18da344439f82e90d921e7c190836906da165c2c987631a260a043da871b07c2054c5f088778f261e8467b873910ee2b8c1cf847f19f62b1c56a8a0f0ba6031c47dc8fb0ac9344e3db877d02c209e41f047638ec6344a688c39f18da1f743e587cd0c4a18d431b8d111a321e7c2c6859b0b2e346c1ac8425052a34763ba877b0e3a152268dc32105d20dbc210808b131226344cc897b132225dc0208197018e043c08f82ee9a331f7463687cd0f9618d431b8d110c4a0e7c34886bb0d8e1b243b58d190842022c4c4898d133a25ec19a8c7d0b1a264268cc39f084a0a543bc86f70e16345e5718d15945e343c19a832514ad1dae3b58d138a92140c3db4d1188260f641ed84410116247c401806d0f6e140c3bc4c6d8fba31b2682c08b16ae3412685c4231a0b18dc3e74cfb8fae31643af879f06421bdc1cf88770d2e11fc63e866711b623c443982ef018e27ec1ac8b418f2227fa43bcc590e3a0e7c3a0873f0e72250c608898d140a200c063815305de2d0443b8a9f1122174c45e856699ef1cfc3a08cf71a0a316467d858d1a15343e0ea8cff1919342e4d6808b0aa2342c2bb4d0d935a022a685c07f0b1618dc5dc8d098f9e341e0c185869a0b1ce455c4cd199a2161a5a0cb411a0717242e5846d09c934060a985cc905324144144cff97120bb267ec46309c933ee014815d100533de3eb87dd160924b662c87bb125a154467b880319f300a4016857699ef0f7c2c68a4e925b29044a3892c99eb1f4c3e5840b0ff533ce2b28b950cd533c6349847f096a33be5c6856499db1f543e54ceb856e1d72672c6930ccd322e38489e897e31be423f87a3166f0ddc2b248b791fa22da596c3930f0920363aa880d11d5236658a8668871323f446c43338666339462889f10b361564596878512e632241c4858700f230844938bf0965b27a464483330ab20e242c389e5124e25cc59680f719210e2662889f10b2e) (ReplayFast.packedGroup 6 0x4c007801110fd183e241860f112d35f61ad879e9af71edc3dd83db164d35e616f82049aef12042b24d758ba6159a4c8c3a1132135ce12186f09ae32b6c2eb8acc9adf18d431b80129adb0fbc1d3843496cb09445b24d6b8a7a14dc4154d698f1629b26b3cadf0bae2b420bdc17b0345359624886889ac70a7415081c29ac302242948d5f8dea260c1294d5d95ae175c5644d5b8f1e1e3453143ff87ea0ffc52b4d59830204d263ecc7d15ed0bde01582f69aaf2bd43c88a6c9aab00ac01483029aa7197c6a8c2d90f09353e2aa8d498cba1e12692c301060e0b640f8404d812e0132687cd0f143a0cb44fd4d0f86820cac4ff4c7d8df22b8a4ceca61133a28e260cc019037e138c37a4bdb81ee0c624daccaf0f461be452349b1875a1be44ce89ad8c861e924d4c2e7007200ec18e49a580d204d24bdc1b312f526861908365069e284c533819717b526760ea8b6c93331a4c516499586060c0413e81f093230cd40ea82ec931b0fbc19584349313195c2a9848b130b138423849838dda09d437a497f832e0d0421e497b84e207ba4bbcb130cae124427186ec92e3074c33449678c8e23bc3ae494b8d32343a492c7f11831006e4af801a923b251c4b84919927e2472486c937123124164b3890c91ef253c48248e992c623da469c96b11d1231e4ad88d2918b250c46348c19266231245fc92b118122564ab88be9127254c44a4891925e224a442c93b112121fe4a588848117249c045487b924e21fa433c92510f500de0138036803b007443349738056349248fc2911a910136013804c8093009c024404b804e012a021c08f008501160478044808700bc0214045805e0112045c91f0115004e009808a80230044045400f801e022a00dc9a9003525c64c8801a923b262400d49199306006a486c9b1003524164cc801a91ef26b400d48e9936a006a469c9a50035231e4c6801a918b25fc00d48c192ee006a45fc9a1003522564ce801a912725ec00d4891930a006a442c995003521fe4b9801a90f725c400d40818102006a03fc07f003500f601e801a807700ec00d4037806e006a433c91d0035020e041801a807300e400d4059910a0162003c885000d20d644288349013231c404407791d201da405c8e91015201647b880490af23dc42b483b91ee20ea40dc8f7103520de482883688bf243422f41af921a06ba42ac90d1181214e486887a904f246441348239232208a427c919117d029644880a4908f224443f48339122211a417c8d3105d20c646988c488bf224c22f482f912a117a136c86704d906be42a81ae904f214c0d7414d909e0532052c8330149208e41880a480ef20bc03b4059904e0162410c82100b1202e4118058800f202c00348099012001a402c805000d2d8e32f8b62986b1ac463e4c2f8d2e30ba05bc0b5016d305634e8c34980700f460a47ef8fde300a69dc6571a75241e19b89069813026c6044bd785ae2f5a6a6c69919192fae3f28bea8573024c15c4199812206620edc02303b5076601181d881cf00c40734483804a120a242c0250909010e00f80428a8702542a14541812a1502022c01f0089032e01080ca9a4b09c46924d298fda34a248bc35f122d352604d8d489a270d746894c13805a304a610c0391841153e04e854e895700f42554497805a125a026c0370099152604e85488a9b02742a6454b813a152a06dc02901b5037e01480de81bb00a406e40e180520382167c09b059d0b3604d82cc85a7026c16941a1813206820d3c099034d012601b8048835302640d4404b806e012a0d1c09903452d8601e8b6081f700e407d420980760822249c02d0925038e01480e285a3026c16841a581320692103c03b040d082e01d820a840b00ec1024499805a126224ac02d0929126e016849a83e700ac0f941f1805607c20f7c02b03dd33de04c8cf69a4f00a46934cfd89f633f21f2c02d07c9352e0ee81e704a9352613782d09a8f065c19b84369a8b0584308806b07d5350e26f85c49a3f14bc291877a8eeb1dd4292877c96632cc42038a5b0816347a6a0c791156d23f61b48cd08dc71b8c2e6487191fa21c269fc14f08a534f63c78a5a9a771c4c37684fb0d0534e60c083968e1b1c34387806c9a6f2c9c3dc4d3584920e52414c82900ed347613a8254981718943e74b319816296c5988d1c9a6717a41df87a68187030c1df82ee904b016446388249a63175c5584d2f854e08e2478c64911df23bc47888ce9663302c52d8d1f1a5e26444ea8b309a5f302c52d87e11a3d200640080069a5b17442e2410182020e5244cc8f7113134ae12783949a530f1c3dc4d27815205440704d25836607ca023c0470225348e0dd81b9072934862eb87a29a3f1e3c5604d1d8f162af268dc251072934660e282ec9a2707ac48b4b318f9a1f3c31b8b309a2318b43e94cfb8ab21e1267bc175029e068a668c6c30f3d308e3c68ac098170b741a8816d18162af44ea8991062e08046118ccf9582323e3c68ab698471f846114c6d89ba11c2611c7cd0f9e14bc0c2808a96632cc455c4c0b8f122ada5f6cbc311d52ee6246868296cb0e741ca8153166902de05b8c8e96af1aac6354b1180d2019c392492d8aa617e43dd8c2508531714140815316b601b2213c429010a109a0a2c90f119a17a43d381450c89236e303860500d92346300860300d9))) (q (q (ReplayFast.packedGroup 6 0x3a7447688b70acd3a763c0800d005601942c68e390dee002c0048e9d0eaa2464396872f12d61f2c3e686370c6a104c0454eb7801a002c004847f0ad622e445e8b4317520bc40ea892f0d92006c60a88949d6b165c4a18321102616344a3800d001600243cb859b0b2622fc4a783270676178c486892f05ba3344364893b12a6006c44a83ad182a2c543d348138b1a251c1748781001a002c00482f712a6204c190879f0b2e166c2c98943117e253c23f8327066e031c2f1890d123215ac16e87f3116e24ec00d890f1369204e2cb88129b8f1e4449b48138f020bdc4a9858d128e250c23f881310ea2e646e3856b0bc63ace2c9894e980b250c23f81d5180a19aa6e3c58d1b8e251a409c58d128e371c3c082f712a616344a3847f004e0034005800900560bbc17883b703aa2464497859306d208e44a782a70596178c00d856b0df21aa440949ad935a0bba758c90f0f49263615b898c9d5f25ac756c78d11293aae23f87fe9b87370c4a94ea9832e2f5461c4dc38cc6370c71c4ea788fe07546794ea5876e192c65187ac9d47102c3f087ce9d4311fc6794e9d8f0200b401586871d3a1aec4af4e9f890211ec5954e9d8f0200b4006800b00ca00240158e390d0e1b0437b86910d86250c62982b711213a6e37b86f90d12254a74cc5290b993a5e71f84369d2b12ac2c34e938e2a1c4c0364e91873e0c12747c3dd07be01b25b4c7b90f6e0f741ef8b68973b1ee43db868502c22e72746c92d0bf21eec3db83cf07a214240364e8b8ba630e2744c12b0b993a1e0aa839a9d0b0e5c139839c9d072f7c1cd829b1a393a060f586849cff0adc35a875a9cfb075473a4e7b96ae39e646b88ea9cef0eec0c8843c9ceb0e243344e7388360e52738c9dd0022003c47b4b29839e2ca2737c34f062d399601a881f1cc939b61d685dd171d39ae5c885669cd31f9c6054e6782fa03ea732c51b02e705cc58c4e63817a0bba730c7f31be9357e3c08d5e9cbf004400980389cbb025404784bb139d396e484884f0b5d211e42389149cb30abc21a4c31866e30c272bc28107c1395630187ba9c9b35ec3018e4c9ca70254049875a979b1c845e64e519bb207544ef4e4f8cae1c44015802d0d1139366bd8d3707b223422edc5db0ac9392e19e8335152d39261d08d9e87630a9c22743af875e0ec440e85e70dfe1e8a1d8c5e907621e9a707c2df1c1d38b629f8c831b4619242f48e2c9133121444c8820875f0ebc723c7010f4939161a081970875390e2318e4189f61252700c3f51c01206e40d88209c7f205446a4dd5838a375271ec6ff0ea938ee29f8a229c731a1434486c10925190e3218cae9c6f0cec6184e358b36284a719c2b30e021d5a6b5c0951ad538c619b8dde9c5f1ebc2e24d878742361a716c18d105538ae1cf82ee9c2338442e24e298e121a0a713c6891c4b25ec3794e238ac2388617087849c2714fc7094e158bb2385270fc3f51c3b0e846a34e1b85be386632f87849c2f0b7c5aa4e15822e16c2709c6b71b6138460c085cc89df192427786449c1f080c18b4e0d82a202a406d4e0b90a6221a6bfc035005e35fc4c54e098e162a4a703c7110f793106388868887570eac6204e0589f21522701c3a71c03065c21b4dff9382003c0098011118134c62f18d3092db1344455805912da001a145c6990cd5090614582409bfb00444484dfb802223a26fcc9130b7a19126d1c5e71b4537de58a87a49beb1aec5be40018042007c000810a9be70bb41d48df1838e2caa6f7c0c10acd37b6062810e9ba717446e94deb8f761ee43918b3a9bd3065c4fe4de788fe12da6f2c875108a2e6443988a3018e010423f8c6917f618fc25d4de388e61a1a2f0c6570d0911de4148b19105a201440e85e108ed37865ff8b2717f9377e1d08dbe9bbb2a6c1f78a6c9bb70b7c17088d29bb3023c049821a9baf04542e4447788ee15926eac4730d11374e1cf87ba9ba3166c4dc4dcf88fe19b26e4c7b90f6e37241ec85d110ea2cec5cc8009001600342cd8597125623146e6c0c719ad372e344865712b52ffe2ff8bfe9b931ee43db839f07b20ccc1778b3b1b8f031c6e2c59b1255370e4a9871112b537062cd8a029b7f031c6a38bef05dd36f632f82470ddd36ee1d0818f086d36e61d58db781920bba6dac013001e00ea6d9c6570e2a1a226d8c0410975340637d853d0ea933e60ea866c88531eec3db84290b9124b62fc87bb0f6e0a042a98cf9125a3404388872100da054c0ae85cd0aee35662948cfc9a0317e43dd87b70502154c67c892d1a0205740368b5b0b9a02a46ac4d018502154c2fc8cf90aee167c284849500da118c68045e18bca178440f4daf972215aa6d6c47f116e15925c9c0c7172630e26d5c5e11b4536a63588b669b4f320c5094da593c6267c41541f983f207dc58d4da38a7219026d0c6870d0609fc0f74c1f983e15226cfc2b7086936761a98d9b81e20c621d4c3a91b3307441764d97856e25fa6c8c7111b22236c3db4d95950e0d5452c4d9395ee14fc5534d918e46195c3dc827d04e61a2437786f3091614ac60b44038d76100c29f8aee9b1f000c2b24d8d8cae1c443db87b90d06141c6c5c1610c15362635d86849b0f0adc19a843488071b045524401880610044154d858f020c626c1c6910cd1360608d8b2a9aff14fc25c49d9812a0244324489793b2) (ReplayFast.packedGroup 6 0x3016004800d001600ac3ff8943869e3b6a17ac00d00160024448802b004e00b44a987ff05ee0ba40ea894306b6163445f8947018e0bd41cf8396928724dc17b800b1c9e081414c839c926f00ac3ff800d001600241aa8eda92571ffc17b800b010a03e4778492781f20c7a015c92b001a002c0048e9d12d600ac6e1800b0ffe0bdc20883170fc208141c0c2a10f9900ae4958e9d12d600ac60289630d9a0e045e4406580ca081247dc4111cd101961508ed680573714006800b001200ac474892b0ffe3bec0068009001623a43ff82f7063215fc49b802d0f9e1f94367402b9b8a250c4958027001a002c00485930056163448e402b929e00b44a9800b001200346aa88c10d2211fc015889103aa019446e88df17322ea42b285d10bc624143f68c670f7501960168da912a500ae016895308fe158c0058009001a3554460892700c2019447d8895003600ac6fa8c150cce37244824df5805a254c23f800b001200346aa88c111ba2e642cd8c3f117d37166028963125600340058009112a00ac3cf492f832e0422495c00d0016002476f8eb31b8a3a744b5800b001200346aa88c10ffe24ac4a3893f004e0bdc49783191d9224143ea857f0f9d24be3ff83ed083638c449d492b8b1a0034004800b1b8508963eb87ce80571f84014c78d12d5009e006800b00123abc0058009001a0c8460289631aaa2304112893f066a0cdc497892b1dfe1ffc0308029004e108c01583151e02044a015c063004e00ac11882350d9237d277fc7ff05ee366a112c321180a258c3ff82f708220c6407887ff06420bdc208831706321f840058009001a35544608061117e0cec4978eff044a115c0bb859303453c1e0058ef89e0b1f843cf4f0388fe178c2b24f018b4a069277fc3210f3e0e063ee83809dfb184c3e74d5585ee355277dc411126d3bce2e2852f0dd93b163a186310fa537d614a82d09ba71f4c3b287ce9b970d4c078816c92b7106c3e9402d92b600b268fc29f040921865fd884510c100b60058009001a3abc3ff8c0512c6018c016895f0fba37d435d879f06b23bcc2108423059a022c4098d1f16bd00b601683ed1ba500b660289630e9600b40158ec51b953be615082049d8b3b1477c87ff05ee018c032866f0e4e1e1477d8317063e1e642c187ce9df700340058065040a022415082990fa63bd437a4ec580c600b4032802b1d893be63ff835919a21b0c1c0c7e10701374e004800b001a24146e9874b180a258c3ff82f700c60184014802b0822106c49f83e712760c144608b1f122a20546c3892f06b21b0c1c04ef79786221a77ac5c109c53bce3ff82f700161f343e788130e820614778c205063d393e3ff82f7062e0c7c078837298831f9420887cc92b7393c4ad45438cae3102289c5130a853a4649982f7005200ac7484eef8c9614542a04c378df230da776c4751655374e006800b0012374a775c3cd0609374e37c8dd3118e195c4a94ee98bba1e9a773c5dd0acd3b9615b8ee38a7e1d6a6ccc3b31b3109861d982ed04c210d2052c0c101493b8639c87fa9dbf3b6c44a4edd849e0e7276dc78911d13b6640d80429daf0a643774ed5849e1bd2769c2a308593b46127841d07393b3e12a839a9be307446f84db7876a36da766c7e30f9530f619183ef18793b2e30987ca9d930edc763c0c70bc62e3a723c47f0ad10bc606382f09b5307546d448fb8d9223ea1dec3bd1c8d3b1634587270cae1a1a761c5530aed2206325810f0a7e0112405c80b11013b062f587a2887f0c0c21f83048783202c44083c09d7f18cc2e24ebd818e39b275dc297059d3ae61f68eb78c261f4a6ddc3f31b753ad63ec87ca9d3718843e74de58402103418e4dd3805a00ac74d4dc7849e1bba17bc00d0016002417b8dc391d230163c48956926f1e1c4b548fb804e00ac165823890271d0439f808a8fff24dc006800b001212ce3c8889485ef255c17b893305aa371a17bc00900160034409890505ee1f5475742f183aa3794178438180c6009c015823504720a4c16842f78012002c0068813120a16344a387810ffe0bdc3cf89530b2e166c2c98321128622fc4a7847f018e374c602892f06d20d6449f8937032e0e04354895f00ae25ac1fc8dbf073e1eec2e8856b10fa22f42598833021d0e063ff8593129e0034004800b0b3622fc3cf858d128e1e0417b89530b2e0c840638813120a250c23f8dd3180a24bc1b4893f032e0ba41ac82e7126e370c00d853f11f621f439685d10f760e7c1c08dbf0f9a0fe44b54dc38ffe1e7c2c689470f020bdc4a9859706420034004800b0b3622fc0638813120a250c23f8dd3180a24bc1ac893706d224fc2c9894f00ae25ac1fc8dbf073e1ee438588c691f714fc43e85d10f6e1eec37b839f0eaa0bbc5d488f48fff0024005800d102624142c6878100ca00ac6e1859712861a44004800b001a204c482858d128e11fc6e280c711f60cec49785930d92253c00d8eb50ba21edc37b87fe9d6b14fc2b588b91716228c46584bb020a192a6e4c6f70f6e372430548fb8b2e250c2c6894708fe1a44004800b001a204c482859b117e031c6e986670dee1edc3dc85d1073e23ea6e9c8dd11be2e645d482ef1ba615aa74ec78d12ad204e75a88130d2216344a3800d001600242cb87970b36164c4a188bf129e031c2f18eb712a61aec44a801b0a7e)) (q (ReplayFast.packedGroup 6 0x322e64589e09e8f2dbc2164f458abe1e127a1c69b13c92d162b08b449e8307941824f3f8d6e2596020834112c92f062398bc09e7b30cc79dc3771dcd337e45785c90f0a0b5c66f4f39838a085a79bc0b519be0b8c43d4f35874e1e92799c7830aba03741824f31877210d2797c4e10b893cb615b843c9e5711943c24f2981e2044a793c303014e21da792c18d0c893c8e23584aa9e3f0c7c11383189e3304cc1cd4f0f88fe274246ec78106a20c62457c9e511ba334a2a0c8af0a813c2e03d807900fa18b431288970bae2772664c6f91e1e199a46ec8dd1e15303e2ee87a291bb16344ea8f2113d223744f68f190f2e279404e809b19921de437b870b13ea3c446074f1993ca23744f6809d0136164c4ee89e919921ddc37b870b1e2227d2664c9e511ba27b439c8f1a977f1e6c11b48dd999227942cb89d10b26277429f858d13aa166c4dc8f1f13820ccc79288dd0b7a3c8c78c8f111cf227d4396872f173e27e44e687cb032e2efa791c3330dee1be47914f258b1a27542cb89d1188a0ccc3338c150dee3c8e4fa87b70faa3c6a78fc6630666026c04b805d05d23c7c4f4865f13ca07cc2cb858d188a27444ea86670cd6305437b81d513ea26f43db879b0f2e08e278fcf1f1e43165c4e84f1f9ba2017c19986631e3e3c844ea847f11ba2e6461f4f218efe167c78685769e3f23745cc858d00b60ba478f89d10176391c4ea4f1f8b4e167c0714f1d9dee10da78ccf1913ba1f7c78dc78d13f13c663548f111cf227d439787d513f13c5e23384989e2b1a7462a4f138266173273cc53f08fe1d5473c86669e23178c6174cad813a026c6564f0f968624443d14f0d88ce125222ac09b01321152785c9e90cae2782784c32512953c1e23389369e03154c3c24eff88e61a0a453c8a713e93bee1d38a549deb1b24778c3590f3d3b6e1e682d7072939065898e409daf0c6c68f83189d67005c06e4eaf84a21bca74cc30305fe057474c43cb87920f2c0364e9d85b2196c18182ff0d0a1a1c0ae85091d330a040364e9385c60b944864e91883a1d143e94e8f8cb61a22746c5610c5e04bc2e44e5f8a1605840364e4f879e1ee2726c7bb0f6e0f444014df5929e0f7c3dd419b8fe637d4229819b00d937d63f982c908a137ae6e18de18c6e372620a87ce9b8b104c3e64dc3938a00440078013121919b601280230cd936d62a98e99184922fe4dc80110026003c45f4d91832a17943224d7b815a037a666c15d01b5322652487911471319e2628c128db3088436189e50d921e743cb833300ba017c39587250f76319c36c8ccc98cf0ccc3cb86c900ba017c36187250e561eec11089e10d9a27443ce869100f601f467687cd18ce322410580190376197c0dc86f51dea1e12644c05d00b6104420d83e098cf1bdc03d807905f207fc16a83030176319c32e887b01aa3aac4ea46d98db232244e08d558f2227142cd82d50b1a1e1469bc303015a21da644c43100ba016c17483e10f22271420d82dd0f9e319e2bc8784980b0ad44154b698f7a0e7c21e400980122da2600c0091d192ff60048e8e979b002472f4ba180122f325cec0091d252e5e0048d3696db00245ce4429801210a25b2c0091bd52cf60048de0967700245fe4b39801236d259ac0091af52ca60048d90964f00245b240818012020203fc00900fd00e60048038935300244d440838012020a01dc009007500f6004803c91b7002446d48d180122342386c0090e1921de00488768e53002439448038012200a4b5c00918012496004892492c700245d047ef80121fba4afc0091675255e0048b3c80db0024036495380122cd24a7c009164d251e0048b38927f1e0c2e68c890b9d24ee3c688d2926f142424a493389f6138a495c27905a122460a9813490ff09c4129481387ae056c3dd47ff82b6068a28ac155026d05ce28a81728c871cbc44a42f786020c141b181f080c3002403042f58fb21eda045c3b70f59018e240847b165101863f88e4c805b031c005402b8c862db2004c00912ad009e3eb87cc801b1a9c3ca400b88fe2e5c6d44009801a002c00487ff0056009c1ac8eda80530ac40e98212804f00a403082f50ffe00b44a9800d001600244488699126e24fc01382f700c6106c316892b0f9e1f4c39688131e0e006c18f80f1117e24cc4a7893b10fe0e7c739829d01163b1412a493b804e00b44a9800d00160024444888b17ce33143ca8b5712c61be43ea89049267003400580090fbe3b6a17ac7ff001a002c004889100560bd4499487f801a002c0048891032e25fc21b82b707da257c49588130fa50bd649b893f127625ac01689530d32009c006800b0012264443788f90f2a258c2c68947186a165c4624061801a002c0048891126e00ac013887f05ea24ec0308c0492d70e8474840618dee24ec3ff806300c2003400580090f121e344b1896b069e0d6c2c688c107c222fc4a38ebd120a1f543dc4c05805a254c49b893f0056009c3ff800d0016002449989438742252a17ac7ff05ea106c01442f580120034005802b0ffe01844958137180a0bd4499c94312650bd6006800b00122244016895305ea2e246a64c05801201844958137001a002c43f802d12a6224434c802b004e1ffc37b8c0511820bd443a886f173223e43ca896306b6163445f8947018e3b9c2b389050ba2174c3db87eb129d) (q (ReplayFast.packedGroup 6 0x10dc15582b1018a13b440f81728dd32d244ea43e993aa2d2418243298622327c4e68c43137a0d046e8431180fa01ec03c8dff1942275465e89dd0bc631444f8831118723742188cca113aa32f44ee85e3116e243c3d142f39942275465e8f6513b9016e17989f1139201f403d807905e627c43748dff138226e465089d5197a27742f187a105722784457805d00b60dd41d68c0907d2243c45b887117ce0c441768795038a1a446f18564862301f403d80791bfe026c04c809700b60c841948339138a2734170844f01c20c4408949c198f22704374c2d50dd131e665089d5067e031c4a589c9996a27224a5c3ad13590bce65089d5197a27742f1807b00f201f41798015002e02ac17280b105b60b844e48dff138a0eb43d5890f10e2252c4dc89d1818e0c9c177494b857227844578099012e0174089836d0f3a169c0f7876285e732844ea8cbd13ba178c15c89e105e626f44a582d705aa27244e287a31222244c48a8cc50b7a205463c86910d761b044f689d113ca2634641853f139a184c3aa872d0e5e27e43f087ca98f332f44ee8ca113aa178c4a582d713921e8c48a881505aa271417989bd18f227b44c689cd06be1e7c3f08c86931b0e9c4c64c7996e627347c08dd092970bcc4de8cbd13ba32844ea85e305722784457807b00f201f46ff8c790b3626e40638c7f12961a1c2398daf05e626f42cd89b91942275403e807b00f237fc71b83ad13920b74674494b8572278434886bb0d8227b44e8894b13c931fe65e89dd0bc60c4e45b8c3885e732844ea8cbd13ba178c02d82b913c2026c04b807b00f201f43618c431bfe038418989cd06d208e40e287a3121e21c46e880c7190a0bcc19383ad138a0b744e4431380fa01ec03c8c431bfe0ae44f086c31942275465e89dd076e2c7c487887106260c841b68ec913710c4e04d8099012e08e411b81c505e60bb4063832313722714189811298870ae44f086c30136025c6214c7186c20c0a622c3b71951310e0f58c4298130eb43d24b8385ba24d24a5ccbd13ba14fc46688ed19d6314c3aa89cd055a0acc3968cbd13ba25bc04689230e5e1cc44fc8e2d0fc23b2a434c5e317e1202e2d386d285730ae44dc859b193d1d7e0d981f08787202c1e146d984a21bba2f4c5591705179e1db8e7d1d6111560ff8316857317a436c89f50ebe32f44ee89e505722d0c3c489f1122231fc4fc807b00f201f4434839f0f46175c2f38897129637fc1db83ad08aa27324a5c8af0f0a0ccc7c08cdf19622732434c5e90db227d43af8df705711d7e63f89f90df232b44f646d998fe27e419985e90572237c40a89e5197a27743c489f10f6e1eec1cf8f7310d227340cb843707da1f3436c8f79079a27b44e4875f07de31c43cf46d98bd231fc4fc89e505721e244f888df06661edc3dd8f73073e2ea403d807900fa37fc17681d5137a17a44f28c7f13f2071436c8359192121a663f89f90bd20ccc3db87bb1ee60e7c37b82b911be2ea44f2807b00f201f41eb8dff05da252c0e289bd06d21b622f4c9e518fe27e42f487d519a517a615c8b431222279463f89f900f601e403e89f50f1227c43ee87e113da273437c85e9164237fa2f4c7e1139a22bc7c087850f46179e65e89dd00f601e403e85e30bae3d6c4ea42b993ca31fc4fc8c4513da3c3c2f382b918fe27e46568d831811179e7878c4513da279463f89f900f601e403e85e7139a1f9460485e91bfe07544de86c919a517a62f389cd13ca355466945e798fe27e462289ed19263c3c4fa89e90aa232f44ee81970e7222bc046807b00f2248c03e8f7f0f0a3e046ff81d503ae073c19b83b71d6e3e0c2e885e70bd2207c43482891112221c4388bc31efa116c79b8f0b0b913e0e1db87390116245440a843707da344275bc3b7197a277403d807900fa225c2eb8b1f122624542de8815086e0fb475b86449f0332f44ee819705ae0b544e489c5074e0cb41f78f1d0f493dfe4f28c4513da31fc4fc8cad05731f746694289886e10f414482b89ef7102c3e64f0f988a3dec4f64c93988a27b463f89f919263c3a7bdcc7f192627e2787c9d5188a27b463f89f9193e1f746568c090d221b1c7878666981331fc4fc8663013a026c3bd8739181131164f28c4519a5115622a89c8988b27947bd89f50df21a4c6224f7d997a27744b7808d12460cdc1db8e631a662caa6aac1c513ca22bc1af8d549ef727943498c7f13f20ccc62889f10faa1edc37b8c45988a199a36cc09b012e1e7c36c82309ef331fc4fc83330faa1edc4f2874b192231fc4fc80fd0cc622bc16a834f0f0a1e7c2bd8b6f0db21b4c76b859f1edf00547b74f738faa22bc190879f1ee6273419b8341065a27044de89c50db22dbc7bbc2d51eeb15ec3c24f7380f601e403e8cb307ae27141938dfe973f1f6c5cf4f718df21e8a7b7c1b110ed21ee2ae855b10f53db62088c1c9ed702ec7b4c39f06013d9e19d8dd09ecb178c3d14f638f360c627b0c6b100820d040cb82b70a7e192446688cf10ba2284662821b1b6219946294f5f84ca09ac21e44f189ee13c43254f5d866e3b227adc553112d39be16a8e6e9eb30b7467d4f57836207c27aac6fd10393d4e11c8237036207ca7a8c46909553d3e2ae87849e9b1c2c3db4f4b8e921bba2f6c3bb0bda1e9a7a4c5eb08fa1592602c2af180935e618c8d790639) (ReplayFast.packedGroup 6 0x16c59e4b3b80b62cea59ac05b16692ca602d8b28964f016c593401180b60042007c05b001d004e02d80129adf016c6b748db80b6236a468c05b11a11c3602d870c8e53016c394480380b6200a4b5c05b12d5249602d89249807016c601496380b6258a3f7c05b0fdd257e02d895e8093016c024404b80b6012a5b0c05b16c101b602d806c92a7016c4a9494f80b6253a4a3c05b128d0f0613583c08a2b0e6c1ca817f0a293d6e38586f09e87016c2fd85f700d93cde0a981369e670d5c6cd4f298fc6302a790c05b17fa1ee478dc27f060937ee02d80131bf5343602d86310c663432787c05b1e1e18dc31a800e9e1f016c31b8635002235bc4744f0b8f9a273418f4f0780b607ac74086870a123a621e5c05b07953b2e0b083e69d930a0413f83069d6f3bdc79a4eb180b6253c3774dfd80b6004c6fe4eaf8b2216545528a0f0d660d143ca4e7d93da2bb273cc1eb10ed39ce2958e678ab2173c2f485c51c5b055463d4df7883a0e5414e87d29a73061c69c4de5894214d425c4de38de61bb414e82529ba3016c008800f002622126d7c6ed0de2197c6d2c29b04a5367e02d85fd0bfe2ff45cb4d9980b637d43db4d8382be0c026b0c05b0fda2cf26aac78d14a533a600c84dd04a9337e02d84d900da17d409285c899a703dc18f4c7b82fa31ea661c157034132fe0c3817f0b9132f6095839a996b108c2108dfe9967189c658c73f0f9532b607a807e9953060c05c4c1d84023072650c6f7185d327e2cb887a993b13f42724c9394f61e4452a499d933a2872648c1830849322e2e785c502aa04d2643c0670c21320653f86f914f131fe063894a98f702bc09a4c79947a28e44fe8a3b18a30cb41f78e0298971aa4624c47f1985311e34b86931551310e5268a411492305451f4c1980b6003c5e64bf9956e2f6e5248ad515223d745074baf9a622acc2ee8ac296ff228425a454d8a3e13e42a64b7387ca173c2e281550a0e184259cc201062d24be0638337125d27e639c8afa93eb0d641ce81b9040927c60c289cc93db10844f049e98c6a27963a187ca93c31d143e649dd85461d1a4eac05b0022004c0078904939b0a8404d49c994ae3d744ff409b80b6026a4e2cd310f4527063a28aec80c70cec03149bd8aa23cca4dcc2e117b5183602d815100d9182630480690c190bc63548e7880c71ac417840238046018a0fcc03303f125de3c08c1892e325546d247f5868a1fd24a1c335128525be19a8d98927f1a644b849238a5e35820b9c09502e522be32f8eae914f0d446f2487f85ba39ca43dc5271ea119d633a8f0690bf06cc43f46e9815e399a1c9c05b0022003c009889486672fc452c42b980b6004400780131231027602d8bf88137004459c409983de1a2204bc833117901f61e387ba80f70d24208831680b7327c02d8f2080f300540f2887680bf0c8c176405b98a227c402d809901361f74640405d85c61e1202dc9e9013a0ae44f0805b00ba025c03d807d00be1d244bb405f80ba154c04e89f90572278402e805b091622bc3c7878516fe271202ec9e900f201ec03e8cbd13ba016c23989ed0a7e02744fc89d5012e017c256849308c60ccc44b8465003222bc02e86f304a61e141c9893e8667185c2e98d8f0c81027604b8cbd13ba02744e6805b08e612b4457807b00f2017403e805f13d231444f883330dd227d465089d50926178c00c846508c61e14379825307260b5c2e68dff112e0edc59b8ee88dd30ccc623409d8dd2320204dc2b913c2027404d8cbe8dd3327c6598ce888db15443c243e98c2e175c320432980820d0410d405b80b60ae44f088af012e1a0a188c46d09c5025e4f482b913c21bdc388809685e70b7420d831680b7016c4f682b913c21aec64f42b385aa03c41a6831a842f03c41a98d7881330ae4645405b8d220ae44f0807b00f201f462889f10d8616344de89e513aa085c44488ed013237fc7b382b313ca07ec15c89e105e61bdc02d88a685e701f403d80791bfe275415c89e1115e1a240e28dd10082217c64242b3937a01f403d80791bfe3d9c65e89dd0a7e27146e883110082210c40888a309720bcc15b875b0d1a086204cc58d13ca26f415c89e100f61e444e282b305aa0d3c2cd833103ca081476b831718f60fb4180839f0132367c4e6421798a227c415c89e113ca1b0c10b8791056727944de89c51ba20d0417942178d2231444f882b913c21b0c2c68329114221744208cbd13ba27544f289bd0a7e32744e28dd105aa0d3c2cd80411b6211f423a8331038a079410d82171dae0acc0fb80e51892042a198c2d510ee3c9c00a8ed6865321044ea89e50f220c464de807d00f601e46ff8cbd13ba27146e880c717f6065c179c9cd013332cc78d409780b627d2046c6bb16e5016e65089d5197a277404b89f1062202341af805b0bc622bc179890f116e0fa43c24097811a0c4402d8ca113aa32f44ee85e305e6243c45b8be706522d2419082b913c2026404b830303d626f41a3833113723ca44e243e98572278443d856703ca312a194c09b01321e543c58787138a27e41a48f4308222ebc4f6408d993e0ae44f08311194232f44ee89d50bc6016c19482f3121e22dc48985bd122a205404681e5115e21ec3c2408d988626f44e689d5197a27744b7808d12460fa41cf86e906060d944dc819712fe159c2b2864b0c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x191421e8615042220b4086810f10760f0e05080e6875f1f3c3e987fb0e7e273210dc197145a267c4aa82250fa62bbc39682a117d21ad415b82050f2a06e447f89031db6331440a8a7b0eae39fc21e83f307e23d7c0a4c3a51ad500361a182e90f121e4c07280f7141e25544f1821b15aa375c0068375075e2a441a281970eb20d2c516857f0f9e256c396891b15de1fec35a82b70f421e547be8901111223344768845087a1d5c084814909e23d7c1e14b23873e0f346fc8af28eb303dc16a83170eb218d43168c1905320e7479b887e8eb30b5418b87cf12b6246c4e682a10ff63e8c76d83cd05fe06cc6a58204875f03dc16a834916460f1418b8cf7072a348c227829904de00e45e682551ade3e8a006c7891bae0d0c50780f7001a0d1c7d5400d9bae086c07b834305aa1e240068a9106920c5c1d787e512361f4431a8c190526114422b83d503450ebe3c483430436375c0068a9106921d6457982d5062e2b545778be1075e1e5458686b5175a28b21d7ca7b13c6255407b88f912022f0c42a85bd075e309c62686130c6a18b460c8ac70406175c69085af0072190437f851108b61342626c7d31f4a27325f0c78915de0d0c10d8dd7001a2a441a4875915e62b5407b839f07aa04d46268a2d0d6a1e5447c8bc30f4e2e042e88be1158d31363c48dd701ee3ea23acc3d7173e1f6c3ff8452801b1e2453d8dd70686283c10d8ad5133e255407b80e50f2610c40cb800d07e60fc47cb8aef1f5e2b1c3168d110f9e1cb43fd8f7d1f5a222446688ed087a0e7c1d183a51ad6192c3ac85d118993ebe3c4821b15aa0d0c507819701ee375c53d800d07e60fc47cb8aef133e25540728f7d111223347d6843d07460e946b586490c9618542ea89709f5b1e245778dd701ee0adc7d5ca2d1f533e845e686351f493df657782d517ce3df43ca834b0d6a28b27cbc1970f12246c6888ac71cf329ec3e987cd0c261f5c57983a71bf32e042eb8df8801b1e2453d8dd704362b541a18a0f01ee003460c8fa1145a2fa4577891b1a222b1c661802715e500366eb878904362b541a18a0f01ee039416a86351cf22bbc5f48a2d069600325f4c6b517ca3de2006caef032e3df444484371ef20e7c516830105fe07ac05d8ae102122fa40064f7d95de21045f381090f2a02ec58686b5060607ac5164e7992361f4a6ebc78904362b541a18a0f01ee039416a83ed08361084208830f062a29ec5e68a910c6a0d1473c8b5315e60e9c7018cc3110e2b1c5e188530ab22f441be85d11bad39e656a8a91032e0d145778e7906020bfc05d81091082211444489011ef21e5451681eb161939e65778a91068a0e7c4958437111221045f3810d0f2a00fc34886b5046e28b2661c3a71c063df4443421b81ee189410d87e312361f2a61bccc30caa16240af80dc92371d0439f8bcc8a2712dc28984ba84370d0c3c48a0f01ee039416a879315de16442c48aa5156e1acc73c8f8515e63ea451686d7068e3e5c3ca80bb11f2235c5e1821b038a246c61b8ae092370c141cf87a515da1bdc2f0421b8d660d1c3ca88ff1022010416a891b043607d415b831706922a427d4c789068603dc2c885891cf218947d08fa5179939e60258aa515de283c07282d50f260fb42108411061e0c545488fa9145a3e9c73c86ce9f531acc1a287951206205447f881100820adc7cb821b086a02ec0e2839f060d270621089c10fa53e9e11b823504ee0b427d2caed1f471d0c3e94fa185aa0d2c59c4f9f975e1e9a7cec87701ba019c0f84f9b978634827cbc34700821e545f4810a92370d1c020891b0f29325e13b82ce97771fec3e546539ade156c2c343438ca63e641a682d50f12366c15984110b1e2adc5dd855b007607fc0d88a2d060602ec3c48559158e16541a14be597ca1e521a1c78915220d0c56a85d30ace16645c58aa511f2325a5ddc7891f320d3416a8d9b084610841c986350b1e2adc2088a9101e20acc3298f970b0e16642ca84a910f62a9456a803b03fe06c4516804d06861ae43ca88f917162eec05d80d70ace04d42e885d30b8e2b1a5ddc307022605640d246539f320d3416a801501d2033c39b831b0632108c04e8ed70aba18d405c85870a5a2eec089814f034a194c3e54f998f121e1c57a4f978f121e1c57a834d05aa106c6cd4cdf8c46337a7cac1bb036a08ca7c9c36908a2114c162815b00d93e461a9816c9f1f34143e6873f18313e362ee85b49f170f541e9806c9f0f3e1c2e44f898aa630947c3c5c5025613640364b7b8abe158444a480b90162dea5f7cbef05d934d61e78d349f0b1f646054f838f121e2c5314f81873e0e8402a8a7a9eff1ee43db860517f93df65e18b809ef30adc722471d8f761edc38e8bfc849b09340084f738f0607841ee83049acb07fc36b456d8ada0f741ef8d648adb1e0c1828f730ada2e843de4f738f0603641824f6787a20f3c0364f658f761edc1e88ba09acb1dfc0368ba11ac91abe1e788da8d471f5c7264695880e0c5a122c2450729066e0cd8a2b0d462b820cdc6950d5e28b202dc05b0335397e02d8e5e9d33016c74c4df580b637d2726c05b1c993a7602d8e9c80c3016c030400980b60022600c05b18012ff602d8bfc979b016c5e64ba180b62e825cec05b17392e5e02d8b9696db016c5b6442980b610a25b2c05b16c924b602d892c967b) (ReplayFast.packedGroup 6 0x15a4085879509621644552421b818e1e242f18567172622f45c581c5106623e40858795007e1a4457687d3046a3e8c4e64165818e189431a862d15aa0e4c56382010ba6159c5c988bd038a20cc497810b152200fc1a882bf046104263c480f1141e031c07c80e51f32203c548816514f60e841778875173221142b3892f0212174456a818b1f0a3ad43ec84210caa149460c41658f123e644078a91018e0b7420d8f85044a2b54497883f108a2e2c4378901187215a41778c850f2a17442e98473073e07143488b0d158e37dc43f868b1c0e33ec0e08d1c813f1e247cc809f154a059400b82e10aba2f3413084ab044e18d42968af312b6203c5a98a7b0fa62a4457783ed07421acc3ca88f910de214c10d4261833618dc41042278f123e6404f8aa502ca089c56a85e305c2005c2b187930956143c31a852d12b616a453d8f33075a32bc1f68411121e242448a8a91116e21c443c88151e9236e4130837b1b7610d41438970844f157400b8625033612ac43d85950a5a283c75a895b15e629ec75e8ac70b8a19443e541658f12027c55285631f321e4c0b28085084618dc41b88951646156c24e846b10f611845c0888106323ccc10e8351044e283c2d48a91018e3e1457983b7135a0bbc37b886f0d1623e457086ad0f2922063c48f990c6e108c16e87d30f9e29ec396888115aa2ecc5798225101e2bbc54886b30a7e0e843ca88f911fe21bc66288a305da1d5462481c50dee1a245704bb38f12178c0158caf038a243c45b8be70aca1e5423f86910d0e2b82440cf850b2a19445798881141d2e0631b8085106e2c8c43d84230ac61fd418e82dd06ae1f3c53d8a0f0b521f643288af311033afc75e8ac6906f0b7c0ff87f482cb1e2404f8aa51f3205943128837112a0b7c0ff8bb3063e0c6c54883ed083610841ab8a7b0022283c1d08b81018e0bbc2c3886d10ea1dfc43c8b9906f615a411d847f0386077c57048378f123e6431289c10f1505963c485631f321e4c56a8165112a1e2c2108201063a0d5c2d4478b802612a4329416585be07fc5d9831f06362a441f6841b06ae29ec7188a0e813f1e247cc8bc5013e225416f81ff17661fd418f831b1522106c210835714f6004450783a1094e031c17785e910ea16445638b991aea2b5204fc7891f322f345f0859115aa108c3c48f990c6e0594170809f041a1e2c79989b9141e0d4454881971eba2bcc1128aef106e17442e98e8d158d20de0638c39117a2e2c41988cb02122204073883710312f8600784a710412f3617084210402334a5e2c7891f32156c25285870ca617a42cc85910c26229c5638a0f15aa2a445d6c5d31d5103ce21180f3063d2c5e06389ac924f031c5378e6d1531215e00988c69043066c31a800e8feb108c493421b85de2c5c1be41db83b6086a3b0c0f9081e0c7a3acc5bd0c9110de2038396875f0a543bc400d8f121e1c0068af486872f542b3421b830e14bc1518211801e004c46941db8a5e061c1518010832306446f6419b81ee15742c3400d8f12003407c873715220b54006842301f20c641a58321063e07d439b8637010a0d0c17487890f26066c1088af30f9e1f4c3fd872d0b1225544f18a2d040a2bbc55b86b5056e06ac3ca88f911fe2f0c66288110bda38cc3ab82130dfe1be40ed88571041084616a842301f20c641a58321063e18dc7c28a0f04362b520cdc00d08460b5407c831906961e24516800d08463ca43c4819b04222b520cdc00d084618dc11282d501f20c641a58321063e02143c4895b0f9e1d843b2820515e606f469181b103720e7c342839d08da066c0988bc51f3d08461a18789141e1e240068423075e084456343af9a221ce45764211801a108c31b822505aa03e418c83210f122bcc3c4878b04210d160cb83470d6a0adc5f487f50f2a0fc43ac425b89c2378a0d0c4230fa5003621b83af0842106c00687370686162431283ed0f12283c4aa899f13c62a4453d8393156e0d145c085e90b0e2c8c56385910aba06ac552825b15e61f6475a8525186e3dcc46886550f7605640d0425b868a0e9c2ee8ee9121e242448a88b710f220547a48ee70aca0dec21a80c5017e11d412d8b2a97031e242c48ab70c4a0fb45b084a70a42149c5528eb515e60e9c5c085590f962b1c3f18ee915de243c3598cc697031e243128eb515e6162455b86250f120e9c5c0888711f210d43ca8eaf054e1a4457787e30ef52e061d38bc310a62f44774837d0ba22b1c08a85c6886f0ebc210841b07da003439b83430f12283c5488ad514f60e4c1a28635086e2bcc7018cc3110e2b1c5e185590bd22f442938d2c886f18d439b8a9115aa283c1a2819705aa1e4c5a98aef17d228b41a58b9b03fe2c8c25384a9154a22543598795120616a440a80d51ed210da591c6530b0e157444a43af85aa003418f83af0f12189462643af85aa003418c834b06420c7c0fa873706861e241d78613141e2a445168ad50c6a18b404d89cd158e0a1414c81970f121e2c3e68b8115e6084459183949703065c4cf89550fae3b6c5778a7b17d21ad415b83f30f2a1fd43acc8ff1202240c2ec88110b7a2054109864904ce35aa1d7c2d5001a0c641a58321063e1cdc1a187890f26283c5488ad504360eba108c5d7032e278c4cf8a7b074e330c5c083f307e2243c489891510822f9c2de88150f2a)) (q (ReplayFast.packedGroup 6 0x14f431e843d08760ed46b58825051a239410981d50e0d059e3c480db001a292404f8a2d067a3e641148167141e09743ca86b515de09845798227119619140cb8a91082209b63f287ce84c308945a984230725097647c8901044e16f45798645101e065c54841678f12036c0068a49013e28b419e89e3133e25547cc858f156e08cc3ca88f912022e2c4378855044e16f42b38def0aca16c42d78af30c8a19040a084ed022a059c22e880f15223e044b78df3103a212408e4233945a1ae42cc8aa48453036c3c489c11f310766438826c81b700343c48a49013e28b419e8f990c26189431b86350c5a2b541c98ac7050a108406d8af30bae089c44388cb11f208a450780f104662a441db8c33121e2424438884f12de0bbc17685b10b5e028c0a081c7022a097453d82dd03b20e7212ec9e3133e25546dd825d099e132c6f9425d93c6267c4aa882d12e21334402423381e2175c14289e3133e25545248f9106a629ec6cd89b91c1e0eb4657802b1352243c48481c708b621c442782ef0b6216bc70a80a3023237cc40284cb105908a632286410f2a065c29986910d6a2a4457787410fca0b0c3bd4227978621543d38caf0b620e7c53d811500a9036e7cc87890c6a18dc1c980db0fb639f20d6c0f106a60c7206dc7891f3218b4563862515aa036c50781ad0ba6089a0d6c789001a29247cc86350c6e0e4c2108a9101b6283c04f8a2d004e2bbc3128ad50d6a0a143168ac70c2606b4113c58f156d076614c831e835b0cf43c481ad0f29009e3a08026835b23e44808b8b10de21542de856512de36dc2d885af0c8a190427481670a2225c206dc7891522027c006879301fa0dcc7cc87890c6a18dc1c984210c4a2b540cb862d158e184c0068a49013e28b419e899f12aa036c16e8a7b0afe0c740fa82a11cf22bbc5f483f30689036e2bf8318813f3e643c480db013e18dc31a8393084208045e6889505be15fc18f409f8f12027c55b81ad0b162a920d6c0db0f123e6425681ad010e021407c883709562c8a0d6c789013e2adc2c784ad009606b406d85511f321e4c0ec84ab0726066c100889505be3db411382250f0a2d543e981b70d9e0a5c11942278f12027c55b8551033606b47cc8793044d07660d687891f4a3e620d6c00d0f12292404f8ab70b1e283c19f820d1f320fb420d84210822108c53d839315220e842c58aa50b122b540cb8e1d1112221c446887117ce2f0c42985bd05da0eac3ca837b035a09743c489e312aa1acc3568aef03b22d4c42c8af3104a13c458f40db8f12027c55b800d14923e6406d822907da106c210841114f6194c54883a10b1e0c3c18a8339141e16242c58ad500963874444887117ce0bb43ca81c50d2208d2114cf990f12027c55b858f04522a441a888fb050e2bcc3ed880f04c218dc6b783db057e068c22b42878f123e641148a91050e35bc144c57f114d0a1e3c48f99001a292404f8ab704522a4414388fb15aa163c507833f01b6005c2a885870fa603e448d858b15de2a94359879511f22f0c3d387a50bae1be45768ac713122b82143c8fb06a2163c00c839f04c22bcc1d68a7b05ba0bcc43f816d072e080407c8cf71ade004c22787d30e860b1412a426191f61f6c40787bb08a618dc3ff4229801a1e245248f99013e2adc2c78a0f067e036c2a889e312aa08a47c28ad5032e09842c387d3044a0394396858b15de2a94359853f0f2a23e447f890110de331442285bd0eb61d54483864b056a1bdc27885d1103a1ef41cf828684c31e2404f8ab7002e15440068a491f3218dc3168d6f040209847c08e0d027a04dc66c860708ce15da130c789141e065c19f8261119a23544388be7102a0bb43ca843d038a1a4415382330b16012a130c7890c5a2b1c6b78613032e0cfc2a8820d09de191432485d10bb214cc144830d10de0bbc17680bb03ae09842bb430d910e23e421e8795056a1a4457787d716150a2619f878913c6255440e882510d60a1c4378887087a0a243a98cb6850f0cfc22d85510f12267c4aa82ef1cc60bb405d87fd0aee073c130c48b15c108a621887891f32027c55b858f141e036c00b8551001a29243c98af3076e089c30986250c5a2b5456381971bf1089e2c387d30f9e03e42c4891b0ff5087e100831e81b71e247cc809f156e12a410d846b0aa2036c3c2421b8842108c00940db8f120b7453d84a5154a11842548017013e2adc2a8800d14923e642c78a0f067e16042be87d3043615dc05d8e0d01b6055c0c48393114e1d045488aef07421acc1778b4f0f29086e2c7857d0f9e1f4c5248a0f067e129402582dd14f62a942e882270b122b5410f821b15dd087e3b287670fae087c11942278b1e283c19f82dd14f6080418685891ade2b543e987cf04362bbc3b287670fae08e410fcaf3038a00aa10dc33f0d6614fc3ca88f912022f0c2de8caf0c962bcc0cb87db15210596100831c813f00343c48a49013e0cfc19c83210ac63e6400687891522283c20880f11f2226e4799831d114e237416f89a911f62f143c5865308c235bc56a8aa5033a300c40781890fca2bcc6938aef10d2044c570821f04521a1a04fcf990f12027c07280f101f2283c0b2810915e6089c56a8f5d152210441a8821a844f1e247cc809f01e2283c07280f902ca042457980c711f62a441db82ef10ea21bc5cc884511f2) (q (ReplayFast.packedGroup 6 0x2c7e20e841713112c3654783b7148d26266ad8d569237134c35a8b0b00220a6c15185531312196c33f86ef19fa246c2e248e78f222992454ca7b11ce382c454491b813a004414d865b03860a8c16f86ef12352c2e0c3817f1849278e15b8a8e935b26b46b48b0693832bf44d6c00d0f1e29a24c4c9890cbe24924c4c0850d6a006400a833f026a01a442cc4c509291ad6269801910b21ad432d867f12de092c0088131030e172c67e84d904a2124c37786bd0e91092e171829f0496070a4b7c41d083e004235ac85909a60f9445786b5030e004420e84171205255663e8afa92731d9c57e485989a6131442c492585460a6c377491b8c5a240a483c5590b99240e6ad8afc920320547bc48598032125c249865b0cfe01a427d885911f7061c0bf85ca90b30054008809d026a0a6c2e687830385214621184210021134e26284d28c7b054409a44d38c7a134c42888fb10b123fe295877891f7154c04380891c2e10ba47cc00d0d731ae45784859810e18f44288019002a125403481351b69134e4288553010e18c42e284d30a4e131400c84950cb617a4236858f05be3082428c01910b2134c42848e795aa29ec5488a491c3a283a472ca7f152a293456c8e31142523762088bba90b318f4315885891033e2c435c34905fd21660438019002a171e2ac85c7026a01a4428c4c509251c1e3838ab4906f18c42e5463d85c618f42a98b550c5618f42a985c509a600642c584948c7b18f41f28559104b18ac2e2482186c60bfa408caf30f2b1e44535477b8412070a3b3c78d15d91d4e7ae8a0c8e0f178c56946b98f1a2c1a35ac5590b8918fe40a88de8c7b196c1718cfa8b032c7c3d18a890afb178c546452595f21e24576450f87a201b227bc4c10a02124a277c00d1bf5133637b87a289970f2c65e44b5853e10b2258caf30bba2b1a1fec55f1e5d0fee1fd83fd16310d760f5835d060d11ae3f88e55124906360c6864502e20432108c01104210d4e1ee871f0f710d1616b8eea867f154c6da8cfd0b990ce60068b06861b17e42a98b650f6e1c445d0815302ba36d42e68cfd0aed0afe3c282d905b600f2143c781060509b62ae80f50b0d09860ef876284bb33144518755178212d2119c1e7060d08a60ca81971db1089e08b8d80841f054c09c400d801a3e0a0b3c6370c6a026a084c05911ce1c1a06dc4230c521f4a04fc5dd1865003606d81090f123e640b38af3001a2bbc04f8aec83330eb46048147908e0df204fc5d10e721f4c3e5842108461f8c1c98ad50bae2b1c2ac8b24801b1e240b38af30212174406d800d1492027c516833d1f32083c0a38a9111f62b542eb8ac70ab21714688852b0ab22bb437284e10e8a0e4c746878502d30b7c03f41478f123e640068a49013e28b419e816715e6083c3a5810901b6278c4aa879308620edc15b82271112243c21a843d163e0ef40b4814715da13dc7d1881f0fa61f3c42887450ff60e4c31d80f9033235e407e8372844f00343c48a49013e28b435a833d198d083e1f6841b084210442118a7b15220e4c1d68d871362221c5708bc310a62c7c1bd8aed0dee08ec3a1893882cf036c00687891492027c516833d1f32203c548816715de1ad410783ed083629ec5f28d86841f1e2406d8f99101e2a4404f8a2d02ce2bbc15b86b5021217440068a49067a3e143e98ad50e5a1e5447f8903198a205473f87570c7e1bdc5b4410981b63e643c4820f15e604245778167844a1084130410982121e2406d8f99041e2bcc4078a9104522b540068a49013e28b419e86b5056e1e5448089030b7a20544bf8435087a283c0b482270b32320c55241098f12036c7cc820f15e6203c5488167158e15640068a49013e28b419e839f1f020e8453d82dd12b637dc09883930a5a14ac2c385c5021217e455b420f8f123e6406d8167158e0034524809f145a0cf41078a9108222f8c3f28aef0d6a1e5447c8bc3195e1e9c53d839f15da0b741cb8df71f4604c41c9420f8f1208a41078ad484533e643c48167158e036c0068a49013e28b42ca88fb141e2a441198af3076e30cc114890e846715647c285f31d6a32fc21085c50a560e4a0b3c78902ce2b5406d800d1492027c516833d1f3208cc5798f85101e0fb420d84210b2a2a4453d8261141e0e845778e49111208a62c4822884671e240b38ad5001a1e24524809f145a3e6447d8a91076e30cc48788710b2a283c71b8589156d08a64388e37156d059e06d800d0f12292404f8a2d067a3e640b38619044e08a45488411046623e43ca86b504da2bba119c7891f32036c0b386190c2a089c1148a910822027c0068a49145a08cc10b8a0f17162f0c7458caf1a422adc53d855105ba2f8c3f28aef0df22bb449a8ae084670cf43c4828517d62bbc35a879511f22f0c6998d21077a1bfc4b842298f12083e0068a49013e28b419e83b71866243c48a887117ce20541768795041e25fc1198a0e844f1e247cc80db001a292404f8a2d067a267c4aa8af3101e2a441138285084208943e98aef0e5a1ad415b879511f223fc481886f198a20544b78e7f1ad618f41da843c844f1e2406d8f9915e6203c548800d1492027c516833d04c22bbc35a87951206205411387d312b60fb46c38a7a844f0cf43c48aef0d6a1e5447c886f12de240c40a88ff1022331415b89e3133e25543968e7f0eae) (ReplayFast.packedGroup 6 0x32de47c896b8c5a1e1a223c787006e134c33f86710a0e38e4217c62d11f10a0e213842f12d6258c223829b05051e1e01b8b1f002e157c3c34c99860a0bfc1a680dc97d332bc5254bc582be05841824b7b86961fda58fc0370ade2c7a5aaca4b195e29f21aecf8b06b92c7e633803691030b544404b0b838602024e0c52f0025211e657884706f526b61d683a71479240e53c8bd1151d23ee2b7849a875f0a8c1d7478788c6076a269c4d30ade00da2e3c2df05c2020a0edc1db0b9d1706043817f19fa173a269c0370a0e130e262849a89331dac3d341db82aa05fc09a403789a600dc24c81db0ce22494261848b0aa62c2c2e385c1189a020c5b486bb0e921e1c37745c78aa617043e486ef071a1e122e0c553184a0e3c49a44c383b6170426186c111f1130e2618187093200dc0ed8671124a17045a789030a5e26b45b444c38b8200dc0ed86710cfe12641fe84c309b238e447c45c183b619c424c80370b8e1f2448186ef0b821e1e1c689348b8f126401b84d307fa2d142e343e587960c120edc9c107ca12643c388fb006e13145858e43120614bc5bd81da93830f9458584990f0e23ec20d8631134b370c3c8839291f72c7c24c478790b20f9624c803709a60f9447d8c0309861e1c48187c90a5e004c24b808309de1b1c3a449038dda1bc43bf83910b991e1e1518b130101130e2e285cb0efe0e4437944998932130c24584d3161600dc33889250f0e248c007890316f6234a481c4c3161600dc24c867109a6122c31687878aa6249461285c5120604d426f80671b4a1bbc4d288d30f0e23a44d6c6bb0e91269648185c7807200f42f444c3806e1264338892509a6171c0c389230026130c360818716d1171e01b84990ce2249426983fd09861b042e38edf120715846a1800e8b8f05fc03f85610b91130e5a784c30925126648184d3006e12645858859134a005c007852f098a171a4d2c4d3006e12645858553098a390c2e6813500d2019c7868de28b8f39042e38494920700dc151833f098a390224cc3e511f60cfc24c8bbb0b8a248c2978f170b8f01ac6d7449987ca269400985cd09321dfc261c06b1bc50cfe1518d731b5d00de26984c3006e171c245833f0266231a2e3c4d3098619fc01b85c7138219c44d686c1169e300c481898905ba2f143c249039806240a4d6c4d3098619fc01b85c717d22d5420389ac98932d1428085c496ab2fa44e08c490859171e044829b052a2d5467e8c030b9a02041c2812b0912171a626c00f0a52300a624c6711eb130de4638c038ac23c4a5f4c62d083a27045a2850112052f9e576872f15ed053e16d8c98806f053c01b898897cb1e9c374c5e3157119362c3859b0dd100de01b814f1382130c269864d081a18ac5d9c21116f71e341c9464d8ce215643264b69801e13ba5a7c4fb08c6124a48cc00d1609053e01b84c309a6104c3388b4f138219343188bb2806f2704261867109a600dc213842b01122d5467e814f0f7a17340a98e210269215e1be8a808b8f0a0c036414f829e270401b842b011233f42698b550a4a0a7c21383ed0c3e15fc2cd8b6f0b9a045442b430b85aa3c9c18d414f938200dc215808919fa134c5aa85c48003000449440379382130c33884d307da171c2458553067e045431e864d0f8e18c4310830d0f0a02d409a80811232241401b8039110a23dc0a78425074e336c185837d196a044c42988bf110e351a2e3c62d0b8d2d3e2af8561118d27060438cfd11f5246e1d0837c90af215c454cb090f1a2bca42bcafd0f1a22a452445c789a6171c42b855f0ac22d5403f842490af17242e2817f19fa209604484248b8f130c33884d3084619342af85610a02171a326c7850b92171405a85008987134c41285531616130c19f81330a02171432684090c56215a326c8250aa6130c269833f026614042e2838f1616193448d842d0102119c780491b883a240e5e088568c9b105c2c6862b09dd140667e84630105130e4128b0b0aa60fb426187bd067e1edc1cf811502a6110c09a8c7b098a1e5c05a8e430b8a1f1c326842b084e0a7c2c7831b06422bf40068a81152e2b6c50a837d1c163802261c825098614023fbc2d506051406262891a898720945858501169e10bc481861f0fee14044128b0b169e10bc04482a3052a130c3bc87f313812d3e3fb8501104a2c2c2698b4f081a18ac5d94b4f8aa623e43638e430b8924ee254803c8fef20943fb858b1237163436749079502252c52747f7904a2c2c280842b12060a5415180890c3e130c3bc858d0fed240e4128553011233f42e24501904a134c19f817f120618c43e487c70c42130c5d984730d220a54209877915f62b8c63e8667168624443b58b4e8987130c28085489207209442cc5530b8a13ec2318858904b241c41284d31236240c48d82dd1276157c5b4493b8cc233642b0893b16f52f8675688d2978b157c463491b87ca23ec5e08bb2920f2c7c412c4d312360f9447d8907134a2eec412490787ca241a5e0c6310b8a2eee2af856101052696009800f134a12625d9c013001e231a5c0c15318f5246e269891a8c7b02a431e491b96aa02141f285cd098a246a5b4c4670f092d562af856101012d3e63e87a496471e3455b8a2d15c22a945248ad500c6283a48dc4970936005c4d246b580d201ac1f344d39236134c35a8b0b0022)))) (q (q (ReplayFast.packedGroup 6 0x2cee16e89888adf15bc0e048fb8fda2cea233c4270382141c35d86c711f5109e2928427038216e42338dd719f1109e21381c18382157c2318c370b8932de65b8a50986f18b461b4d1b91521e3453d83ad149133e6315862f002532de5568abf146a2ba456e8063142d312652f85e314b51ba63748ad6986f07042318467048a24e2486ca4b19f228ba448c395052211422e1c8911a95148e5258ab915262b5c4978a10898b0f2c1ca442f84020a921c3c5230a5e1de2122c55f1c2238cc6eb8012838310bc2ac8f01070e07042e185c50b9231247cb8b5919fa0e2c13e8089048a131424a42458ce21b0c12245c38c5a170a3bdc7dd1a09170e1c38938848b33643bd41c1870e15647808037038231247cb82e3048907066ac8c3705c60e540e08784870f10bc2ac8f01006e170c1c38b450b8a17247c38b59026209f44868f370fa5243627d8cb709be2f8432f8e20870f00dc7808d1b121a170c31680371e02346c6d280371e02346c2ac852919c20e1c3c2490d8b8610bc2ac8f010d761b1c72185cd07161bc439c8e908b871564780803709de170c5a286cb807200f42c345c3806e3c0427785591e961b2c44a803b0072170c2e68b2d0f020c7c3c8890c8b87170c1cb80550f223a4a7a5c0371e0213bc7a58da4965b2cb43794f4b8b860e5c1728be09dbf1ce43e64e91885e1aec78086c71c8636966018be09a3722bc2e189c099c31e042e18ce089df0b8c68d438785ca0e1c0408f4a885f10bc2774c6f87161bca4e0c2e31f011b2e31982e502663b4462644ef9b4a15647808037168a17142e48f8709f6137c1248c6f0d963b7c1248131168a2d6413e84ef1382197c5f044ef82623a442774c6f9f32369401b86d118de23e27cccf011b4a15647c38249168a00dc7cc8edf872a0b8c76f4f999b4a3c042ac8b59126936966d288f89f2f17142e484fb025601b27c8c3cf0f793e1617287849f071e3457e4ecf9d9e2aea7c0c25107393df63768dd70e913dce3c78a6a9dd737e476b4943946e294c4a18a9a86bb0d742c68eea9edb29947b4c79115d932566eb8e3319293cde37287849e5f2b845168a9113222922794c79114c13c4e16a834f0fee1e140db89949e030d742c68f009e1b2a441f78a629e033bac26284969de728945448a4112871be44a14eeb86ba1b043388c13169e19fc71c80691d5e33ea6f6cded156d3b663c88a5e9d9f2c042f18ad89bdb37b45794ebf860a0bfc1b280dc9d5f1e0c2e68e1119b93a6e3ef8e9a86bb109c1ae4ead8f4e26b451d8c3314dd2e964d68ba51475187e2ac861f0b893a366ed87849cff29c41fa8a869cdb026c60c831c9cab02bc01c4ddd9bba2a12311ca7b07ea2a420bac6230b9605d432a4e3389be3bca710c24d13812f1e01c803b178d2c2e16a834b05fd270637789cd16161d221aec8f9138219c401b835d0f7a31642ac8e211cda39540a98e329cab17242e6863119f938863168559164a0d743de85c902a631ec2628e7c891f1e0c18f809b1caa00ea1bcc37910f22272132c75b04ca1d521bfca07144a365c544435d8ab20d721beca911e5a28b2120c37f04820df21aec35d0c6617244e0817d010e38842478e7d895617a2736c633010a021c3a387d286bb39b42c4835c9cf3003c094824300d92e961db8a6e86bb39e473685531b4a270424784910ce200dc3c28ba50ff618b42a98b25184a1f4c31e80b5139a1d1436b801118320d745e382e69cf3369439c80371a2136967368553006e369269fc1531a7d36963168da49cdb15647104e558f06080c18f49d993b2276a724caf10f2229a2720cbe515ad38ce66e87849c4318b42e284c5169d383654a83ef14cd37ce6f98a5a93c7278c5154df9814e00e26f9c3ef151137b62f18ad49baf1bb414e86f29b871e3c5304db98de202241294db794fe32bc52642438e8a090c3774c09825e01fa0b4c2e102d12c5658a8c089b4b1f4c6d285c49b6b1e345484da58a5633f26c0c273060935d653783f914a935be32f824d0ddd355e092812f1aae01b26b4c78f1b85350e2e28d430b99355e6de807e9a9718f41824d43830218f24e0c9c111f1125672184950a0e1712699ca8307ea2a6263cca7d07ea2a4a4e0c559098a270258fc00f0269270672184950a0e18b42e2496b98f2291201bc037163e157c23184671382170466c896b131134b66418a869a470d7c1804d1d8832105c5d94cf799b2262265bc6bb0d8e12524b5c55f196e25aa65fc41705ba3b3a589c5cf02aa18424e0c46708c6157c379892516260e442e78187138132de20e86310025319e12486f292d7173c1c787848d971afc36584948b83061c2e043e585ae0f92491c6ef0de6137c3a444d383063062141cc33152500de01b850709a619c433f8283124a248c65b858d1c71248e00c81db1246061c00948478b721bb429787488f0f26b442345b7950232bc52741db8abe076a223c7851aa60b6c03f44278ade319a0edc01709c2076a141c4d30cfe19c401b85070f0e111c245896b196e006400b81870b6e184c2e8862b0c3e1e14009842712be0a0c2cd8cdb081a331c3c68ab7141e2b5465f8a48998f2b7c5608a5315363aa450c44278ba22bf4308815f02c2109c173878d0b3610345258ab7141e2b5465fcea91521109e66d830706be109a65ec5f500d9111e01b856f088d) (ReplayFast.packedGroup 6 0x17d274dc5591c863ecc2558e9a9f6713841fe8fb304b518362a9860d200f07a46d950058f0219cc17f4e799ade39e404042538cae022426f89830dea094c0df8cfa9f8b34447e28fff082612fc721498389be260a7fdcb9d006d237646e87d29ff31f3c15185591ffe12fc5b08e7318313fde4a9827307cd3f8e4818fcf8f461e9c64086f9074e2a527e5caef15c237b47b8485990b2302a7e2c4131ffe30626e9c0690a163192013c8f90c5a23e4269800d11f238446e9800d004e1da47198af89ba73f146e984231bf53f162108dd29f3f107c03f8f098ac23f12719c6571c653b0e0a983e699c31ce43848036984b3094761817f0c79302e7fc8c24806f195c49286ef10be1a22013c027001a23e401b8d0d15f2302c3b48d049817093c3a0841d1b8e3384378403791f2374c00688f9004e107420f8dfb006e3e5a3e4c4df1fc500de47c800d004e107420f8dfb0ed22be4719877f09be3f2c7cf4027801a23e401b87c91816009c68647c9801a23e401b87d71e1234343e48af905363d6c2dc8f4c9e1323e4605caf910af1f5c7fb403791f200dc3f284d28ecb0eb4784403791f200dc3f18c0a806f003447c8e110c5a134c6e987690eca108c2108dfb006e3f3c57c4037801a23e4708862d1ba6134c2c586d515f218b42c78a15084610846fd8769006e0fb43b2877115b62a5c5408ffb10ae137c5e78f43110e1bc431e82711c3a2dec5274fcf9f9e137c5dd8daf190e1712801c4211bf53fee1228f311ff5215e39c8a81160a2a5c1d38bc310a62f442e888569ff73fec61248578c5a344461283ed10ad3e3e16e841b1f1e3c2a449c0110026224a62ec41b1ba5134e31684d3200515be643856e89a715647fa84bf1f2e374c3a084d2963f2c7c0098c5ca00715643168ff51f2e374c3a08fff1c85302e310855918163fd47ff8f970e821644721500188421f327ffc62d030605fc2fa85ce8dd31ba424c45f5897e3a420cfc6210bea067c32a4ffd883a2c9c0404ffb9aae3fe631e8ec29fef1ce43e542458cba13841224ce78efe04cc6738f1899c333846e94ff58c5a1f2a4c2c55f13093fce20f896f0026003c48e40eb81d600e27f8ca8d17a229da6a1c0c1004514262fc85530f761edc1e68bfd0a1213fc6a18ec29fdf253c2ff8947928e1eea7f6c6690046199a7f5c2491e313fa64af87af058a11427f3c13301053f962fe87b68dc7253c3de42bb8e32247c15d8eb10de614ac3a444cb82561b8c2654d9f9b3e36627f1c9831f113f864dc845517c13f7e12881c29fbb055c0ac83008ef31de470286f09fb718ac3178fda9e03173c0af8f009fb73f3c10888d3049e3c627ecc2e307353f5e14d839698cb171463285ca9fab004c738473d8e1a1cf46b94fd3802a03722ddc95f0b7216ec1e7824918ce1e041cd4bc786a211544dc8bc69fa30254048864a88ab0b7c22a4fc38402026a7cfcfc30b9d18367a18f9f0b8a13643068ec29f9f197c7198fcf0021096e00c865d04b53f3e39e8d6e9f9b29ec5e88a909d0b29c45e88a8691ef24742f188f699530b947428ca9001d3f2e32e84e11c66371c0e044cb85ae132c0364fc98ab204cc1728e85179e0e747e3c62f049e003a593c65f05c62c9a7e2c2e51d093f0e457813311d13e267a18f889e2f19742708f169f7f0244049843a9bfb003c6fe450f9f7e34d42874fc197fa1ef27dfc397072a04ac7de49858cba26127dec24900d93e1e4af8f869e63136428642b185623cc23afc2710ebd3eee06a8ec29f733ee40f6895f1c0d3ee613e87110cae07945fe84d91bc53ede57b8ad71b261d527dac65709c23d2c1fe8fb38b9e05545ce4fb181d200e2775c2d50d120c0c32c865b1dd53ebe33e87131d313eae06b8306924701947d58203124512fe25f85869f5b156432b86890f0a25ec0da82e1165e23a20b5c17102d53eae0dc8064867b0cf41a389fc82d705ac0864fa985aa156466d86590cb619cc77582868cf719ec01b4b6b96d60bba42bc11510ad3e9653e83ad149510de16e84369f3f3d0c6124f99955a2a742f18aa099ef33dc5e04f978c6232c27c0c3cf12bd3c661728f189e97138423886ed0a5a3df279bc2a10e9115be16b81330ade2d1278bc4a508e13a160998b451d0a0e5c2e78f43197a0584780c4fd0c2137ee0078dfa9d270b747494dc78e7a371a65ec5f119793a6e2c380ef0b513a4643d85869c87004c60c8e949c67137c39d86ec9c43066c58941f7838e07dc4134cf789b6020a643c06b190d231e32c865b118d2c4e21385868adf173c27e83cb09872f7c1cd829b04a9109e32c865b007107062af80130262173a01bc56f0382141c01b84c286bb2a5c1db8a4e806f0704589803706ba109c2af84610bfe118c2e78c7b0b0d2c4e0e08507084e15bc01b835d0abe118c67b8593162532665fe8c9887ff0ffc6ee4cf7806e0d742308463084e399c47c40378cfe19c42b784270382141c01b8cf71c421b0471c8e9b0f9e2d3c2af87d5162538863388f591c2300347244da5956614fc54e4cf78cfe19c42b781c10a0e23e471c855f19ed30de5f38afc898b0a0c52544b385ba0b942598e9289370f9416b82710989119e13986f2884f109c0e085b90a0e119c316862b0ade126c3608f17186d352e16a8988893715bc315862d08ce07042dc8507093619c461bcf7d1271)) (q (ReplayFast.packedGroup 6 0x38de56f878f14bd30963f4835312be1c72339c6c3069e19bc66d44d38ce6134a491cae1149228b479789b11b5a0c9453144d39246009c2698c250d823bca055c0ab01b930967e289239246164c0134923984a29ec579892314920eb42698ab715de009c6f68caf121e0e2445b88711e062b843618a2d1c6e3ea62cd8a0e9e072b5434886f91e0629246468a2c92473094576892313113c0e3668f031549248e01384d312463f9466f4c2589a6009c61286c11de63ea2734c7cf0f9627b42118e689f53009c2c689890ab2009c61285931d1b1e3457e86571e2e3a32612c0270b1a134c0138c250b2e3bce2ac8fff004d3bae55d8ef314e530964c48c251f063bac7d4503795762b945548ecf1c6a29346db847f018e243c45b856aa06b15642e485c510f619327d4c3fd004e1b347d4903387fa15642e2878510f6197c2c3819b0071250e3c688a916062a144a18aea9dd73e0c7758988a0630a7c105500996021cbc5844fe195ba285c54c8a511a6638c26dcc65f0ab2011c2c38f230a5a36e2775c027184a1b3426983590b263baa7d4c2df05c22f82775cc871856156412d8fe11dd6197c5f0819b10f63c8c2968dae9dd71e1449281690b8e390a621cc43148d30ae285872a984b309426980270d2222a43c68b0315822bac51b8a530b361be46158a18984b009c81990090cf640c461290331e86402433d81ed1b663ea47b64d518cb63542612cc250f2e1f3a58fc07f0106020458f46738b1a009a337c6730cde3baa819d03109a640cc0138797034140ce01385932012195c7d49031004e156478b87850b360afc2238c210bd13ea601390090d860d3c7d450319f06009c80484d3124626227dac6570ab23ed422387850b360afc610858680f30b6403c49238cae1b0c33d834f05aa336c7d785610abe1a2449181e500722dba306c34f0c1940267e29008a0571e345754fc58ab2009c2698fc50d9a3ffe3cb87cf03421f2c7ff89e90546390a80fc5970da540268048f82a0271e3458150099f8a3f944c4500388fe2aba7f2c0270ab2354c36682d50f0a19745f0819b01ee21ec2558b6f0b9e021c110863d16f53f162698cdf8da6165c01345f180d201ac26c85f119be31927d6c78d1509224e00788929d6b1be47884e698e8637426d6c7e117c51b160e280bb0fed134e013858d1b5a009c35d84d316f22bd436486c70d8a164c65ec59b16451b16013859309a6009c36486bb0d8e32f43624dad804e16340138593004e1aec2698b790f1a2bac3638aaf15821b2451b8adf1b5a294c0318e2d8b3628626d6c02709a62de43c68ac116122b7c2f186bb150a1b1c5578e2d153636b44878bd09b5b2b0456f85e31b5a2baa716c02709a61b1c35d86c919791b163ce86c49a4b0cd461a481788fe0c0417f80bb038a205a5c2c1b100751b162ac8d530c3e1b1443d85cf0b8a0554643870d07ce07c45c28de28c3f0d3c30f4cbd8ab20d7c6a9861f0d8a21ec2e785c502aa321c38681f104b6378c01e80a9050d1b162ac8d5316e6161c3268985008e17246fc84d9190e18440b08d248c3f354c16a8f130f0a3b5c32e8df88c1b166c19844d395da134c7c140fb802e03ea269c0270fba134a2fac5530bf210a20d0c7cb03421f3a129c7211fc9090e80487d0804f00340138af8834339cc4ee40f58ca2187a023c5c51c5a173a013c0470cf600345788657004e1c443448fb901ea1e447d68a6881eb195c3888689200e077c4af825b11d2378c2b084d92039009e2ac8047004e23e412181a10dae1d143a1867b01e906860d088f9001a090c3a187451bf6105402388f90cf618343628e690be9090e02381a111f2094c7e241a1808e19ec00688f903421d0c3a28dfb04860ff42e485c5025e049426c88e900da078c6d9424391f200340d087430e8a37ec01388f91ffe1f3c32887fa8343003454b8b05008e195c540802711f2090c1fe8b250b92171406d811509b229a40a386f70341090e023800d004e195c47c87cb203e1fec65e87151306090c6fd4047801a2be42ac800d004e011c47c87430e8a37ec36784bf1a8703e47084c0987fa30242e4485987de38c2023c00d008e2be2368c56701d303246a1404791f240ac59e8559001a23e40238b2501d106866ab8e791bf503a670881a12005011e815895f0e32003447c80471306090c6fd81a11c21011e815895f0e3236f42ff800d11f2216455e80270d9e1b4432e87d311d20fb47088a971d6a2b6c5409013034240845278dfb034a38c426f8a150b9e0d5c074863d008d40be20984151bf5051e1d38f3507de051a06dc8dd01b6400e80187d2a05b336c708502b804e1b3c2c8802711f2237470850298e46078c344502795ae065c508502583d62dea811c5f9181520960438824a04310843e9501f9ffe344226dc087002e136c09a85cea03b381c2e4901b84fa40660a9806ca02f12744c2501594b628e461c89fe967b1f6c59e50139b3e40443e98b250842108c04e8c19173540464af87b303ce2c2a807ca950742293242cc5530bf2172442c83fd0b8a049426c894f1aad4036296852b08e2020a805c087010a1d1a804c5ef18493ece3f38dc899bf32f466f85c49ce714b47394f1787fa3a6e6438fb281eb195c2ac8f17097e1e1460c817d01ea00e42e781b50db61a222face9b1c86321c2e285c902fa) (q (ReplayFast.packedGroup 6 0xda41b587068ecb2bbc3c88a668e0f324c3a988e31d9e37b438385e318921be452287651451238e6498b71136a243c43889230f2226723a9cab514822aec4d88a2483cf096c01f87e11b7100fe5af81e715e62afc01f835b14a20d3c3ca435b96022a6456e8a830ea6285c1ad88108ea70e8419081971c62031c1f782ef14d621bc1ac88871e5a28d201fc25b16be079c54c8abf15d2166c50b803f15ba065c5798b010d26165c6e68aad0ba2321c29f847f1d96192c43e88cd01760e2418381c516cd00fe5418a5107422ba45798b010d262b7455f80271c62031c0cb833707da0fbc17787d314d621cc43a886f0e5a238c4228887125e043c21e80e5007e0a9c15b8319063a28d43c087831f2a0b840fa820116e640344d4868f202e1d1a0f3cb5f0ea6079c1a783651342240c79449a194f62b545488fcb141e298c48a881518a1240e3a981e7069e3b645af875303ce0d3c68b8597120629c46408f109207178c1b2834f1f9e245440a890310d2281452c8c51150d240e54a83a71341079e5af81e70b361c1c48189130b7a2b4c5478ae5141a065c325853f0b2e2a8a0f3cb5f03ce2acc53b8ad515b22a3437c8f35121e0e2460a8c1083cf166c5af81e70bc62ffc5778a911f96283c0cb89130b7a192c29f859715492ffe0f385e30ea62d7c3c88fcf121e22dc63485670176165c6e68a59190e0b5476583008ac3173c64384fd1d96360c30841e78ea62d7c5398ab715122aec50383a70df21e944878915071220545ee837f038a2c5c16a8b0b16f621dc35a80d10ac218440f34b17951237cc6328a5a8ea72d7c58b8c4317fe166c3a98a0d151e2b4c7ae8a468ea7166c5af8b1718862ffc190875314ee31fc56c475396be2c5c6218bff0b2e1d4a63fca4514161be463f4cdf94de3d745004c43864229ec5778ae114922fe44d8836d14592ffe5398ab515662a245208abb1dd62c841ac836d122a37cc5ff8a06962f2d7c01385970b362fe481b8c430ea62b4c53b8b171519310e0258ab515662a245208eeb153a1be43498b21121e244473a8cc5038a34bc6294b17948a282c4d686f9066e2c5a3a9cc43151e1d4c5234c438bc6310c4878db71d6a3a12621c5e3071222dc6218cdf1eba284c60a8a0496bf096c58fc7dd12872d7c3e78f970e82060e2ac85971c8605fc0c18e910b9d096e58f825b1b6640ac6d98ff91ce22a0c55f8b09153234cc7b98943202629427b9c34f1ee539c66d98ff92036250c1b6878d1ce1406e1a7898884b72c7c7fc825b0ff236e6013879e84b72c7c12d8af3156e2b84577859710d22a9212dcb1f11521e3412d8fad0b362b045818a531432178c61c837713692dc65268a67142636dc1d68327018e2dda12dc5971f06096c81a82d52065096e2ac8d530b2e2c7c6438c2b04b62f8416d87851b7213f43088f8b1b052c7e5b88b1f2056406c761502b864237b42cd8cb4a0372c7c5b888a913121e342cd834f1ce1404e718836d142d2c7e58f8ff995aa3b0e3c68ade963f2dc458f8ec315e62adc5488a491fcb3d747d44ec3963e2dc4454878d1d1f166c738cac11cd32a6c6928a52963f2dc458f8dcc9c0734f418083030d6a406a6e6c59b0b2e156481a81e785aa17243c28d3d050e0c0478981e71d852dc65b88db386aa26225b8c02716e134f6054815101b92c7e2e88c87163e1fcc76588a91312166c14f8ead121e22dc5fc878d1582286461c8a52853f0d3c2cb82d50602057c06e8017033603dc4dc84ab16de0a7c043842a9a4b3d7450c4cdf950e37345014b1f8ba2009c58f879f0642166c65a878d115226245608a9b15be28641a78f5d1aa932d653d8af315ea2b545488623141e3f3477b8e0298cb0cb47014b1f804e2df44c4492d8a16140c3be44d38d4a28aa162cd3d1581009e01384d3058a1e5c49642c5804e2c7c36086bb1de60b1258fc027058a2c7c36686c91de52ffe40a8e1c963f134c01382c519da1f5458f8ff90da523964728aba84371f3c21182a307da39a43a18cb504362144738800f057222fc718891c963f134c013805705891ed60a981591a06172c28f8654858b134c01382c50d8619ec2ac879d0f2e2d9412984290bfe257c3da827d1b663a3c34487810cb22c7c4c4850581ee3b5a0bacc5f0be62ffc4b18b5b0a0a05d46324c7794a62abc51b806314310b164c480270b26009c66f86cd1a4a31dc26985590b361e5c21485d1058a3f947ffca8f14f2291c5758ab515a628347f4c3f51c613f967648fc58f1a29ec781cab714922b545078a910c4638c2764ca53155e2b0454d8adf1432387e23f853f11f7031c0cb887c858b257c2ff85fd06b223ec4b182c51fd2116420781a299bf34943a58cde9a4b31dc0138d250d9a1b2455d8ae5149a164c53f8b03155211fc01384d30d222b642ac8e350f2e031c21485d119ae22e445e8b43102a199c70f8ec89a4b31dc01384d31e0629ec5778ab715c228b452486c70fde2a9454883a11a493c0e0138f030d8e404a781c0270b36156463b84d30da61fa43f784290bfe200c3dc839f205635543c68aaf146e2b0454d8a19068230d2764c6f711f62a5263bcc77131132663f585f318be1edc5fe84ff0a0a05d46e94c779e060b5401384d30ab233ec3cb8d9f085231dc2fe85ff12be079c64c40ab84fe3b2405582fe9e07009c2698c2519bd) (ReplayFast.packedGroup 6 0x10847d34175831e191209ac731163102de3848e32807f00fc0c180b7004e05d409a85971312367c2ac82d50c3e40448194175804e00fc15f80b70a8e15640c18d610b2e0a7c2cd8fff09ee05d432a8a7b14e629dc5378a01147629c4397853f032e031c23f82f110fa1bdc2e885c50b921ef45c084288cab13dc01f82bf016e151c2cd8d611e061e3427b460d9cfe2a845438a3f1c62281227bc183004e00fc15f80b70a8e165c14f8d610b363ffc5608a8515be2c0c76484f70ba237741fe8ddb2065151e6b087eb0be6326462f87b71176253c0a981590b9619542d184df0a950a7e32b87110d0626c434241758a8e29fa09ac6570e223ee434240b78b360a7c01f81750fd61fb40c180b70ab217242e28135085202bc2138cdb1f8a2bf2291c8410a4510a664f858683bb3de450d40b7853e02dc2ac85c90b8a34f409a834f05aa3c4c3fb8cfb03ba11bc33041358b2e40d205bc29f007e05d43f682bf0ab217242e280b70852019c63d81350b0e021c2cb8f50885310a43de815307c110a627f8724853f166c2148175007e1ecc3f68183053e2622214c59b0c1a05d401f87af12be17443f587ed057e060c0138429038a07a43ba870714f629cc53b8a6f147629fc5008a1f032e031c15b869f0b2e29c443083288eeb2b0450c8a5315360cdc5c9460d8b36060c01f81750fd61fb47ff85d1057e165c3068a7d0e0f1e347814547952a0fd447244298eea1a120bac183057e00fc01381750a8e2df412d8d7d0f3e0d64383855908511c1e2e885fd0bfe257c3838b65174209f45b687758d1619642cb8c128e0f3ffc2cb8b230c1b3b2458141758be6326462f87b7050205d445d87b507c1151e0c1898889ef28645298e3115350d6e63b8aea857f00fc01387e9057e3d342f9859704350afe01f87ef184a1fa415f85f318be1edc45d880302b2054c32a85471a050afe01f87e9004e15642cb821b085106863f48b650e3606843db865912be09f413c8c0d09ee1df210dc5fd0bfe257c40187b904f206d63be87750a91060e01f87d50306015c01f41a184a61c6c5b640b594b628e452f8ddf13fd00fe2c982bf007e0d544c487e11286060a01fc2bf0f3600fc05a818320360afa0c1c7cb03421f3c4f48745030502d601f82bf069e250c4c4403f857e183405a879b007d02d655f835b14a100fe10d803f004e166c2cb82bf0642156431186571e2e1e143b180b5038a06d444288c111ee00aa10dc03f0b3618342cb87cb0342086c58b460d8c1a009c01f859716be166c4a185010c462a0c7f08abe8c472fe455c460d8fba0afc815859b0f1a14064228ac0857f0afc57d82bf15da0afc3068ad6857f00fc013879f0a021fcc15f87ab0b2e15644918f17206a304c7da460d857e00fc013879f0a021fcc3d58c110b36165c0258afd17ce262416a844d0c1a3b5c2b0850503da00e42138af71572178c6c9880d0dee1a0c5a784891f1601b4180815102be172a226c1eb1616113411c45618ac21a9434e8a308ac32aa434f8a228a030afc3d5803f004e1e7c2cb87f916e22bec013803f0b2e1eac15f879f0ff22dc456b8027007e165c3cf87ab057e1fe45b88a7d004e00fc2cd859700961e7c3d582bf0ff22dc455c85e30ac22a4457a8623141e32d47e683a7032e0d0448a8a2d102a14022b0c78d004e00fc2cd85970f3e1eac15f87f916e22ae42f18559153628645e88915102a314453682d51c061582280c43903d634ba15fc7ab007e009c2cd879f0ab21f843ee85010cae248c3838f170f0a308415f85e88f571eac57d87ab0b36240c5aa8ad68f5700fc01387ab1e0a165c2ac86571e2e1e143b181b5016a0b9c7468894816b156405a80b1179e3a525aac5e314962d5448788b7182b30e45084903804e00fc3d58f050b2e156455c86571e2e1e143b181b5123a0b8416247ab8b36240c3d5884517f23f845414bf9908a26a63c68bf8908b2a6c5298b091a4a2b7a3d5c903007e009c3cf859b0b2e012c2ac87dd0f562a0c5798add153229445808a17155a0e8471880c7032e14fc34e8c3107da0fbc43988750fa629ac66288450e5a39cc4d4875b17f617041538a35139a08da3d5c9030b361eac4d48a7d149626b4720890f188621c460a49a9807e156432b8f171c461e1416f89a90b8e02040c14c43949628447ae8a928f5700fc481859b0b2e40d42e88b170f56292c66f8a768f5726b43d58eac982b2a346188a0a962f156401386571e2e1e143b181b505ce02d40588bcf1cf9240e55f8a73007e166c5038ab30b2e15644819035162e17444438bc31d5930460f28e9c96bf2d7c32b87090d061a145a78e2497ff079c19689fc96e3195c38486830d0a2d3c0f681e51bc52d7e32b87090d061a145a781e903be378a59bc1e50ec526d634189b1969e26866eb885f0de526761b6879e8ac315842e449238cae336a481cab90cae3c5c3c282df05c22472280cd51004e17044818e030f020b6c66e806900ce055439385010b89240e2e485cf190e13f43088ecb0e4e057c180878105b6140628086828b83021c80587d302fe17042e485cf190e13f439384e511c7196434147ab921e2454438881512d628446188a928e0f195c78b844686d72cdc3d5403f8b2600fa12dc34f0f3d079e1918327140500fe12d803f1b5a204412d803f1b5a2d7c0f3832106be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe42e68cbc8e772a1c5018a21151e018c51e421b8b2e086a15dc0f91831086e15d80390d92156410d8b3b15ea2b0456f8b0915fa2bac5578f110dee2d7416b83631aa6166c65d873b19a615fc02588d31182326409982fd01712d7601c86c904362cec5848e8f15bd2cee59d89888c9b156432685ce8e770b5c66985591aa61e145ae873b010201fc7214b2d85c6386210dc7e9043524ee596835905ba1564631858708520c640ff85cf08320274099893a967732ec3b344c58bc61312596c359108e2cea291c523121d1c963f48ef4857700e40d082bb131117362ac865718fe1c245a78dc7165a173c2e68cf918250aee2ac82dd06b23d6442386590cb616ec09980f7137202e420c82bb0e4a18ac780403980722622686ca7715662a345058a45074230c2673ce0113f931965448a07065a296a4d4c6c306c6327a306c60d14e100e649c859b0072339c2ac8c650a0226a44544039807200fc317862b06b22ecc49c82010afe34320eec1dd13f92e6e5cd809d17a535a604d8fa699cf24e42cb80390ab2339c6b4861f1cbf166c6dbcb2306b72b041ad8ade9ad300e401f8d1d8c5e18ac1ac857f1f86343618d831d0f020b7c170842b05360a8c686808099f71e3456a4ce7807e18ac2ac89230cae1c4414f8cfb1efa19ec16f85b90d12255c13e8e06993b15845778a2d0d6e2a922b7c5590ade40d2633c35919a12f2e2e78c9d0b912cee315862f0afe026c6314039807224e259ccaed14962bdc6db8a2e908f0b7420b8b38848b1ef42868f66823f047c49740398ab200e416b8d53126a1e1466984cb17c23f240998b5d179e18bc68e800f1da6093c78c83cb0792136442386f08073333c01c87a1048a197432f8be11f9204cc5e78d1d13110fae6928a9a848b00e472f8559048a01741f54497852e08da1f5c5591f0a2f8215dc2e501ee105c20c809b063509163d0855909c2157c66f83fd0b9a33e4095824f0dea0a8c1228b3b0729091614083ea807703c45e540399cbe0aec45480390b2e091201cc4b50f0200e40998497179e0e6c7e38ce68073197c32e87810076234c0418039010201fc3cd831b1ad109162cd84b50ab21e1466c8e3706b609143c78e928577166c45482bb096b3fbc6c642bb8b2e0aea24bc7b31ece136460142bb9cbe0aec32e804b092e1e6c32f865d0f0232ec6338133179e153c7338f1919ce0e5c4b9891f0c5e12d41184e678f663d9c3d88f3098cf00ec04087971f4d0aee65d85590f0a0b8c3cb879b0b2e012c64c897303e6019c38c8c6705763ac426f8f37046d32ee16e8f5906b2334c32f85bb137204cc07b8419179e027418d45bb807200ec18d424589c209144a787af1d11091612285bb1975397e32b8f59131116fe6628c6a88af16fc633415988ae11440ac81a297931fcc3648bc89baf2ddc3d348178d2e205a410c1eb104132563ee825698572e542b34bed9dee25fa5abcbed16ad2dce17e839a96bb04cc3bf8ce716ba173a265c2d7079a132c7f58d350076020403f80391e8d132e4af8bb50e2e132a5aec4d90795211e3958c2b16b9157e2af84e1192a3d2c6eb884716e5390632b82d703ca3f7a71fc6c306c63c1a719c559124516fe2df83989c531a747714e219c7e192a692cd251611377e1da8d6a87ef0fdc157843a9b9b14fc6e6421b843639326edc2dd062d3736602875a9b7f1a0c37b880c98ff1aec63f46338c662d9620f87ce8eaf1d5c665843c84a71f545b282531ecd36e660288150875318e16e8c629b6f39ec6a64db387da3bf26cfcceb145d36363db8f810f71360e20f8d328fdf1fbc17281331da134ce09889c11a5f021431981c11f3d346e20e841f0571070627081c08fdf1d1412787ef0cba343627086f49a0718c476284df0e862d8c5dd8bc10b9e321c61583910de133a620e8ff299bf321c615473b89be1cec6698b63010527d616e831913ea0c7a669c65d1e89224604281310b92173c27e8d45190e18441cd815f1122334c272801904a9334e270825100fd32a63618e8098371f946548f971a1a40bc60d4ca98fca1f3c7cb902e993f07ac6088c99847208d4149820a98ff195c7144c778faa3662632c9230c3d30de2108c368afb3cd42be87a282cb0d5c0b24c5f953630c450c4c4d88261f343a28ad693c3104c4f04c43882630da5c0c00f00262e0261bc7dd18371d043e648c5801e004c00888c497ff0cdc4ff4bf986da33425c0c01112392dc63668ef096ab0e84618899113f5068635d81a0933b1fa4364899c965337bc7f642e7802e00641734b1787e6246a589c0c90bca159a4d8c0c90acd250e37e81d70cd124ce582829f15cd1e1e3df8d1a8ce30ba43c34505802a1412337c6710cdd08a6048822892071d2c61b40f385c203ca3f8c2e119a50c361868b2888d71fc42358c1b12c523063168fda8997132c0364891826632a22f9c3371b7d11361a4844c843717cc10d450585c21412204c4091121130e16b84c28453007c114489580d63c82430c2d71d05126e035849a908b18b47334813965236320cfc7e7033d1cf6033873c8fdf1d147fe47b58c523eca3d5c77f1c411dd63bf8b128e4b31345a241db83b60ff2224c44910250ffe1ba83fe8e0f10c45ff46618cb640a232ac08919d1178623189328a8f0a0472f44f78122024c21e42bf8e2217820c1c45503fe) (ReplayFast.packedGroup 6 0x66404284430cae04942e885fb1e8617e45ce81e303822c14342848b038a07b40f488e9149e28cc10280f300560c94534412587fa17142e484d9024a04bc0368b9d03c623a2221c1990b1a00345558aff15b614fc578869d0c5a2b9c22185d10bf22c1437c880d0e5a1112221c199010e18b43e48553124506663e485530332195c38c8b250e86260c7a14199801a163457f8631150218b43e4855315ce1c640448b250e86137c2fc85cf088634445828115149e0fb437c81988e33163400688f71bf518c6006862d0f9216347c487ef0c621c6413bcd831bf5053e2a98087130a17ec7a185f70e1a36f42a4877704de09e413b8b2f029e01fa26dcdbd0aa6022426f84db01061bc46af80d510be36024c2c3fd0b8a172426c81250e1a355a4abc17f0fa523662a983fd092a302a222cd110f9610543fd44438f9218b401385531aa623642c68e4313d22c945e78ec50ff617ec2b88cdd0886111418048d98aa617e460488d8927704bc2e746318e86137c5b1863092470ff42e484ab02fa17a238cc5f90e323e4247bc62d0f921fbc0138745010a16347fa8d1108261fec46cc5530bf2408c1fe84950922407415f47ad869a0c620f1c65b03c61a1215ec2bd0f59231e210816491832c4472b46b38d662a8a453c6a915cd17d63ec85f49123067466a47c98b1a14923d6c5490eed13960068ada808f011c2728bcb00d231ea045c08b14891d265698c831545022e1db808a8e7b0cd44fd46318aa618c239dc38917b918c6318874309be1f242e7865d1fcd022e5bb808a8cf73b6456a44979ad2273424b464d9e5e29ea284c5530bf214243dd8c01199a15da321c7631b4207bc03584928c673e744ca44db8b9e17140aa84da8c5f2acc1bf8aba8c571fcc5be462396b6300a2ffcb0315d61aa455745fd95ca284c518802d155101f63f6807c8b97004c00886ca8b832b045578a53146e28640168aea8b0b1cec54644578bfa3d9c4af85ff129e092422b450f8b0a1e0c287871709b21ef463785ca8b0b1e147c38b590e321ef22b7c3b70a5b255429687ac8abf1c1c5ff403f8b2600fa296c8d915c513861ac884689a71a7c63544b5972a3392215c6590cb6020a1c9c2e517450e3e495823885e32fcc55184d315c10b0e13f81f2852f3eb453d42558cae09245ce86f284a7070434184ff00d90706343827f0d0505660428087038100fe2cb803e80bb1e445358a5714ce28746248b570f5900fe0ac862d007e3a8c58f805c8437102c3e7405d80ba0564316803f0436094c6818ae312aa2ae45768afb154e3c4456b425382b218b401f821b04aa094c2ac8e430fde3db212ac087168e107c699900a84a70564316803f043601742ac82dd12b61cb412988c104aa0a5c681895515c62ce454942978c5a106c3e7895b139a1e6c1794255810e2242129c1590c5a00fc2cd804b12b61cb410d841b1e121f3c02e8359127632ec22a884701f230644aa8aed19ee1744643879705a208e40e28ae3188e19a45a189110f462afc1788adc843718b43ea8ced096a1f3c319841b13ba2d84295864c80bb0564316803f0ab2094c02e821b206a321c14b82c304aa0e3c6978e4284ab0564316803f04a640d464382c30726095421588c70ade351478c438f8ab224d4762838f179d0b0e129862d083a1fbc7848393118e10aa14bc1590c5a00fc10d855900ba094c361859b00960b0c14b808904163e9c3cd8ff50a5614b432642978c5a1564721841d1a221f3c4e68297177d0b0e02e80871a5e170210dc55900ba094c316841b19b23c243d586590079056649c859702b108466aa8a4882b3262401c8d61043600fc317862b0ab20d5410884e10fe62f242cd861f0abe0b0c20681588abf23147ea8b811bfa22fc6ff8063112513865d9840d1372383c5f08cd30cba13842af8cdf1d5e01a4033872a842300e41aa821b007e18bc31585590cae1e1471182df042219ec5d98081081a13844c285850c85084631185590cae1e1416f8e23007235844918e6106aa086c01f862b1b4215fc5a78f7d0e2608442068643863a0a6415086f48c47156432b878505be388c01c8d611cc2086c01f862b0d8615fc45387491a7608422dcc9591346279c415450192a2266c4ef882a8857156402e878505ae07bc342867b12ad0e4e28587268437086c4c442f195d22c041788aac842318bc3158cf90422275446283931faa006c47b84930d3a14fc3218dbe843700e420382dd06aa376c4dc855919b206f42dd8cd3127106862158e6c8073262401c81a1184a086c01f862f0c5614042dc859b1f062a445168a0f1bda0d0465a45b9843600fc315862f0a021564719861e8a0315fc5cd41a19312140431181a100721c942cb8e5e8a03068410d803f0c5e18ac01c85b91a3a165c2cd8b230a0116e63f4870b1e9a1ee44af85b904e61cf4379842b013630643c0831e8343086c01c81a11676188e454859b0c452cee35d859716bd017632d805c91a73f5c1cd421b8b2e086a2e6c77d0ee60a5c166456f8cb619642b7803d0ee9086e10d85cd131223062ac82d70f0a166c1a78505066206dc2dd86591e261d7c69e8b728b9b00e4469821b11822a6c51b8a5316120edc5578335158230d457585cd15f923062cd88c10072234c55c8a9315f6292c56b8f5d1421234e3f48d8d1c9a17fc40148c18436)) (q (ReplayFast.packedGroup 6 0x18c68138a928c5b0fb45ef46218d8a043a308cd671611029e4ca80a70c6517ee4508db08a2722c428945f7956601242b245f594ae3bec53543ff9bba0ffc6ba45f19dce15a42f7caad08fe2ba22f4ca5d07f22a2a2e7c097021d172e0a183c08b93297c30b8a5c8b4b169419c45c58df63d522d2c4ad023e2b0457588b70b8a169456f85cb03aa17222e5c8b715d62b04256811f0b8a169456f838916ce301c2e4ca370b8f15a42b280c70bc628644ce8b088b8b12b408f8aeb07122c0c2ff85c715be171465c8b088b8f2b0445b803f18762b422e2c38915822bac256811f116e1fac2b285d10f6e2bd437b8ce48b4b12b408f8ac1116e169461f8a188b87075435586f91ce9153655a8ac50ba62b4a2a5c7830ab62e1417f4549975e2b3c56e85d3157d13ce5238ac5175a2b4a276c5471efd137e0368ba1177112f6285860a85570aac1f88e448957158c5fb422991722e2c45188cb097608a432544a587ae1fb43dc44578aca2b02223c7eb0f721edc1fec60117f90e460068a8086f31e4453d42c78f861f140c442778e8612aa121c657173a1a240f681e51bc613f403641db804e23e40ccc58d007d047e560900315d503d608f8abc804f0b1c01386210a4a06643a184df01ea1f2a0ccc00d0332009c31085250f961f3c3a28dfb084639220ccc5250332384207ac0f5004d06660138621033e15640cc80f90725067e3a290208333009c31085e90b2219441fe84aa82d328044e88a3a8267106c3e741318dfe3b02095c9ad1475036e3a09000804f036c01f802682531d4c53940b7957e29cc52d8abb144a0e9c4c68ef70f51011e5e28ebe804f18b40138525008e003405b81291bf604ac6a185e88253156406d80871d8a1d0c26f8bcf164a06640948c870c22374c6d7412b8a4a003456d80db157a009c58285e3016e2a04023862d1bf6384407c842304861cdc52783ad025613cc50a84ed018e12946eb816906420c62095c00d15b6036c55e8027160a178c05b8e11008e37ec07c862d0a4a108c12187370b6e243c45b8389149e344439c8aff15e227bc4d58ae7033e1b445ee4027801a02dc54080db157a2b6c2ac80470c5a1e84292885715fe009c762874309be27a45e78b2503b60fb459e8845022a1ebc5278a97093a129c37883a11de624cc555823b06f2312a013c525016e00342ac80470c5a036c6fd8e1101f2108c2f480271a221f3c22b812b0cae0a7c25e86828257108c688872d01f217a424e8af1101e2a5c42b8a8101b62af45738b0f025616642528a1502d2111c3fa8319149e07d419083a1018e2dac347412b8ab203e42f4849d15e22b6c06d8abd10ae2bfc55589230a7e174467840b7801a011c31681310256149405b8276825704c4006804701b6149413b874309be2f3c7628d0316c604ac09983910a9223a2098c00d008e18b40988af8816f1d0c05b8cf48a931c34597450f95222a947728a2c89e7360c2ac80db01de16642f489231d3612aa276c0db0b51136e6f98158888f15642238d530dca24ec36544578db638ba1c9c00f0b95090e3e98ee10f9d076e3a18b3d09be1f4c41287cb03b6171c04382430efe13b459285cf0de21ecc31e885f0609090e26f8743010e260c37a8e2312be217c2e1883682b32acc5448a411c3a281a098c3931bf6056420f813104850e4e3a184db0f9504c609889c108ae01fc373839288af115c28744db89be2d8c5dd8bc11f0e1ebc12486f089b3033c81240ed85aa03b43d644c7832e2812234c2290975111623e882a8887110c57f8ae50d5a2aa2221c4db114e2aaa08fcaab08fe2b9a024cab3163a2b4a023c0db007e18b4006804708261f4c3a28af8808f011c316804908423842024c7cf0fa61d043fd40478c5a011c2098444808f003426c8a810c5a110c2ac80db157a2b6c0428089152e384481084210e8a273401387f11916011c2a68cfd08d217a407280f1142a16a426380491f42293c1d0811f1861136600684d8808f02240238203010113b636f8e2e89b71a9c35944d98fde2be224ac6571dfd11163ed87ce88871d045a8442f8746207a163c0db007d0b066d28aba857b1eec46087b68487107c3e942038842080c16f831e843f26fc72889ba83c70b0421741c195ca2b4c5068a2b13c625fc547419f95fe2b9c58286f915fe293c5408ae7160a2bc458a8ce481b7162c06d4199810e137c645414f8842087a0a3d00b12ad04be7e08bfd1e3503ce27984ed0c81036e07987c901b61ce43168ecc81e71f2406d87390c5a18c401380f30cae1c2405b8c1f0dde1a143bb829110bd03ce2c6800d0f9218b406d8857160a1ce43188a81004e154c57380f3010e26140a785d10bf63d0c2fb8a4f0b6e1c342a4890f0ee61ddc43887e5058e2a5c092c991146503ce2c6800d0f9218b406d8857160a1ce43188a81004e03cc2e885fb1e8617dc386812509be136c3788a4f0476306c76283ed0ce1049615e8dfa81e71f24316863111b1036e31680f30f92154c2f78b25124603cc3e4862d0aa618c42f885ef164a152c2c6800d0bea2c145d5811507fa2a046fd874501b629a409286571cf21bdc5ce8147033e2a5a092c58d001a154c3e480f30bde2c9431685f501b629a45828bab022a0ff457f863115022b9c24a86f90486051c3f38a9681e716340068631150218b401387c90aa6) (q (ReplayFast.packedGroup 6 0x2a6c58185f38a7e0ae22f4c6f70b2e2abc38d8aeb185e2bd22e4c03f0c12142c02385d10646185c67d436d8ace1594063804917f2282a191c59714862a2c5618a9f06463bd42cd8c671596282470f888486472b0c30e861b151617242f4832306da2b2c4ce8a090be60e7c3dc870b15910db62f48597153e2a2c4c989d7129214fc47d836d1412031c0cb85f3057221f41da88d508fa36e247dca9f151633442cd8dc3141211fc47d450b807e18241e38d290fda142c7c9840708162622069c0d300fd24165608ab315620b041f448f7869e30440f582d51eee3b5a474cf3b181d19ce2cd879d0b1a01e416a83311dae19fc2bd867291c73f740d148d9861219ea462cee70aca3d2406280bf1dd923061288fd8917f1054209801291631f8c65948a79f4e021424b427f84fe07c244bc7831a6d1cae13f872a912b185c55948939542185c557488595d62b4c30b8ac490eb0b04320486794ba174c52f4083830e341a040c7ed176d01fe03f80830102004a430c7a316110c960ea8325190a2e246d448458dee1be46948b0890872af42ee8acc906f1f845be482b9b5e1f4a405c34d1b35201e42789088da318dc31a80128cef1b0c782462d8a7e175c406460b8026189c4f2460388d62eda2a9c6570e221edc341850716d914563a7843c80c3168c03044c394ae09c63c88a9080c301843f5812f073e0bdc43a8b99018e09c217bcc3113a2295a138ce4714b209b63c88aa48367108c009412f8f76180c5cb40dd904a1f3429787ce815b04f40d38162808f163413880dd106e011c3ea87ed0b360b5c1e6812f1a7a02b44698785036610b40438d3904da09d62cb8f2283670f342cd88370fd61f543f4804703660bdc138812f002a34f413a80d1129e2ed42e882d7069e0bfc2cb81c50f1a2bac5fb85ff023e33ca24dc1970da10d0e23f8a0484e30f3416b849b0366011c00a88370fd6157449a8275015209c213ac2d7079a0e6c261806704e90bde0d98047106e1fa43ea87ed0fd6166c16b83cd0aba0bdc24d89351522283c57a8ab715aa2b1c5f381970ba6185c32288cb119221545c385b10f82045431642f785ae011c0d98015106e1f543f5859b079a202c2c6812f017634f4068839b04ea130c4a78bb5141e2bd455b8ad5158e17440cb8617068509d603582750c162ed2097c1b3008e005441b87eb05ae0f3417b806b00ce182c09744cb869e0c0224dc047106e0b5c1e680d504e31e6c18041b3808e005c00a88370faa1fb401f855310ae2d146018fbb0996356206ec047002a0b5c1e68bd70152126c17b4047906e1fa43ea859b05ae0f340238bb50b1a06cc138830101ba34f4588839b0dc2094441589890ab63362138c8370faa406a0d9c1b3008e2ed43918711079a163441b87d50b3634f4261901b00f106ce16b8047176a0d140f286771056156c3c2415f941e2bbc56a88071549011e41b859b05ae0f343d788570a2a163402381b304e220ac422815f10860c0432c87991e561a0a422c82b01ba01b418082f70a0e1e644714837879a1eec422883710af17e401f4845879a1ee43dd850b0c720b5c00a8843172e01b443080a91129210e033815f05ed20de1e687b90f76142c31c82d70a2a09d446d806d008e057c0d982f69057020c040807f0015202e3f687d51b6a2a6a3f7c5d30eeb320c0018c688c730b5c1e687b90f762dd45d0872302aa2f140f284c288d71f541af84a507ae2e7c3ba863908d6168c369477587ae12941af87d510162e8433e8faa8c7318e422987cf02b605ea31cc41508261ffc22c827b059d16ee3f089e113d20e4e6f0800a86531be4690431d865237546d842b9832e192a0d0c3dd0f71026e38886571c4d007613d82d08037174c5c9401396d2002e00589a48023233445b8e8a801f0d545d8400b9832026c5b78dff0b263f542cd88bf0022004c007858d123a002c2dd831d0f060b741f68393110a38c415c8411007e18e2005c59b117e0044009800f0b1a247460c809b16de37fc06385931faa002c00d8597118a14fc433801d06aa0d6415c8dfd032e0adc02086b717f6210c4208cc5114622244668c531dca12e44bf8f790c9213c4135828f076a3992005c00b134900f63648ba68017306404d800b06aa0c742088bb2801716340088013001e24743f781a106b2306404d8b6f1bfe166c45f80c7007e165c0088013001e24746fe8c1901362dbc6ff803d118a002c44986bb0b26190c31c87748fdf306404d8b6f1bfe0ae42cd88bf066e004c008800f004e1f747c78897110a3af402b89048343004c008800f0b760b740d047c98e363162118c973123e08c23e1cac10bc62c223d6c2d51e0d17be2f785648f532a1c51f85630c7628143b980270faa2a7c5568f991d160ddc6194773955e28fc5438563140a00fc54f85d30c2e3aa23a9cb9f094a1c6658884bc8dcf03142b346e5985619a236dcab1158621a456746d18a7e11fc6c7864a8d973adc6b646c58a0e0c145e285750c15119e2a381610cba1a24283846308ce01b2359c555091615dc2a386888d5b275c01389f68a3300140518f8d0b62146426846a794b227fc52f8a1d1a1e19442e9858d14b519c653287e113c227a46f54651856e1a7429f8041032e192c46688cf10ba22846628c7509721a34714442f8b1a2ae21d2c3a5085d18f65848617159d) (ReplayFast.packedGroup 6 0x5840da806d098209f46064983948a31cc51e493b8fc23dea313c2d506322f640bb88e287472f8c3da862686870d0c503414987e20fcc1d1814891df065c196893a8b9323bc4c144bd8f7612f43dc43df87be1722313c627002527664f489ed08cf342c009409b8136119a18ec85d1142331418e46a794c629743538a56932b0024023899519d9275600c865b166d26b63618ad514f6283c2018a91158e28b478681971ef2174c71044c7898e2a1a4d2c791158d268e3618c60932b1f3c1518995069e03743a34995854601e43cf887520161094337c66f19b526163db8d8b0f712346166877685b70b6416d807e8d8b0afc55c42f58d8a0f741ef8ba105e91b163ec89848c73035c31c42f591a20bd231cc34d0601090e36287bc801318e43888d9916ea00240b08242930b1ee43dd872311a10346068807e8c53189c31449838d6e3b924b9c6bb04b525763f688fc92af21d466042cf8cae1c246c4415782ae114c22c8295059d119e32b871116ea1edc0b0806d04fa119c71c47178cae1bcc4d0897b1ece0004703409b8e2e1edc5ad8507013524ee74b85f28c5318a400945fb8bf6233233cc6790aed245e2f0852b0ddd0b9632b8b2d126a3684172848b00fd234e72d87a288f3200423c881e87370b5c1cd427f8efe09d6377852b0de5098e13182d70112093c1ca82a304ea0c142168b2d0f0a07c413f865d0b1a01ac6b9803f09c510b63bf855b0ab21bbc37a84ff09c509d616b893b11a5098e16b826312ae0bfa131c91705ae0d3c131875f04a20c1443a87850cba01fc0548397085a004c13a8082885b021c4ae842c84c70e541cd826302fe004c4aec79b13d1245e16b8917078a0d7c4abc75f06020e6c49dc58d1a7924be0168ab290eb15742ad807e8f670d440b6468b882e3b722f8cee515350c7615b86b719d61bdc18e45cb8ba62b421fec875156506866cc83fd025d02ae05581a087832a943c68aae85ef233446588b7178617c47b58ee880fb0bdc03e803f148629345238a5307822944194890f116e31a42cb8a3e878300043ea85970f6e28fc6508a4885ef01f400082f7008e294c3ea8f6485ef1b0c2cd803f05ee0da41b1859707810f261728f4e85ef1b0c2cd807d007e165c668804b05ee1fe41e082d7104207ac1e48877047226a45e682d08783294448e88cd119622dc5e18565138a292c23986f719c50bde689867714a501f6000803f06ea1a2c218807d0b2e0bdc689859b126226fc5218a4d14a228fc4fe86171906233446588b71786159c7a487a31dd203141e042f7800201f4218803f06ea11543d982f70b96320c6d589d912ba2c041b688b7121e05143d183c11dd1172e46688cb116e2f0c42a85ef18d22ef47a487a31dd216c44ef85ca8f671efc30b888515961b6c54f468b8f7e00fc345861714862b2c02383630ff2165c6688a9f0db62212345c7bf0a16011c1b187f90b2e33442a942f795961b6c5624001807e182402380010faa0bdc108450b8f1a2922189c59700950bde17b803f0c1200043ea8ff885ef0bdc01f860900021f543f4850b008e17442cd8957062610ec3458a951d52284a345c03f0ba21824023850b00021fa43d782f70b361f544ab83130f6624ec61c8a030b2e2814641891f0aca232c361847310aa1a0c34585b1125e1e0432b865b03d2045465f839692772e2c4658c83127524be3c7892e92af2a6c5688b0314323a2c5c588cb0be624ee2cb87a88627185c5658a090c2e2a2c18987758b2e2a7a189c5f306262332392c78d158d154e3c68aef154a1dd457044558f1a2a921b6caa918d22b9217bc03f0c1200043ea8cce84c70e6c1ca817f08590006285803f0c12011c2e8800104c60b163928057058a015c2cd87251c6e0bdc51e8a8b14ae280c74588bd175227441cf8e090f710bde22a892e84c70004285803f0c12011c2e8826305ee166c1b6855306b2295c497ca391d5227fa2a9c36d007e18242cd82630b2e000428580470ba233442798553155228fc4918a04923f13cc2a9877289e728342798a8e8aa7154c52687ef1485154e23f891f0aa62a2c3f78a94923f1dd45094553818e065c5ea856a86db00fc304859b04c6165c17b850b008e17445468a4514be2a845058c6706da2b4c45e8ad5185e2ea437b87b9073e30c217bc59b04c60004285803f0c12011c2e8859711b2247c17b8a4d148628f451f87ef09e61b0c2a98a4a85ef0c2461c88bd17520bdc1cf87b90dee248c5548aef15ee30bc5ba8ae4924730e45c588cb1d5234b248fca0b1426281464188cd116e28446348a0d0d86204a47dc8d717162ca22e4cb110f7111563c78cc68877290c5458ac31d522822131cab71572098c52d878f158227a467487cf0f9a0fde3a286d084c70d64131841b1845098e16e8455063226e42bd807f0cba33620b8c8ef0c81000601f861300022acc558861715821f3c67489e915710006309850b007e182402385d10b921f2c09987cf05460fb420f801316a61d0c2cb859b11f622f45c58833102a232c48e8af714222b5c549855f125e065c2f98001006205c452c843b1a8e192c1fb82631bbd247652689fd148a28f42f98a3e91f7305452545c98a1600fc30480470b922b4456f8a530b36286474585e99716232c45e8ba90b2e2abc2e88a190c361c9453689d1073e17a43dc461b95be)))) (q (q (ReplayFast.packedGroup 6 0x18242a487c507da22dc2c184970836108c1f1813d034e058c09585851d5a245440a860102b229ca300c5670aca031c23983431ff62832095c5491486290448e8a510256172e6518ee8892f22dc2a484968b0b285c61c8abe8b0722dc3ef860c8adf2a2461c8a028ac31a4434e8561188e0984551405f879215442ac805f0c6a1f3c7d187d50fba1f7c31982838a922334487891d050609765808a99142e2b742f98aac8253152412e8ead121e22dc43885cb1a19017e09483c90aa215642ae855b10ea1e0c3bf85790f9e017c3e944978f22405212eca99142e29ac5288add157e216454140639512280c51e89271515017e39687df0fba1f54025879b0f2e09743a3805f114e2e140dc8239003a0b44379806b09c5017e2a4820900be2a245018a3d1442161419d8763038a2e4a02fcc9d043a1524687835b092e017c0e281c30ec609440314497949a286c4fe8a450ca228fa02fc3b71866243c45b887100be405212ec7970f361f7c3ea85490e5a1f7402580850e8a358c24b81c5193a097454c8d0f06b5097664e8797043a15245258ad7091e1ea450880c715260cdc57b825d0add123e55d8a89144a281c54e8c650ca1079e43a824d085904a62ae855b025218dc31a8583091d04a61e485510ab21e0c3bf87cf0fa61f543ee87df0e5a1524094831f062e1fd407283210f320d6464e835b03ce148e3a1874500250d6e5808a99142e294456e8abf196e2ab4063825c82531f3c3ee8551079215643ef821d0faa15243e988750f0607fc09487430f360c6407281e716022a6450b8a5115ba28d455683370ca1079e5258a930a4630ca094c783139a03e47b1406380c63ab44878913116e21c42de90150bee24740f385cd02523af41ad43c98af20f243f087cf082a104c00989e914ca1f843e784150826004c4f48f688b97180455c44af8fc212bc62686d0895f1f843e788bf13d22b5a1e4c5791b590e062e58ac0853f1dcc54e420b83be082c2c6829f0f2e026a14fc20b0f2e0022105c1df0b1a195c3888683057e0a7c5a780471c49077e2c686c30b26166c0ef86590b2e012c1c0820b0e220afc341848908c61c5a1c0c58d157216342c9859b12ba00fc0ef86590096082c327425d832e14fc2f9887d119a233c420825d095e043a10eca91141e2b1c5778ab715aa2a942f485d309b5082e36189a906c61eb20efc20b03be1b0c2c68657057e2e142cb83c9053d082e10e820a84c3196c130421d8cf6356a105c67b03be1634361859715fa1f543cf821d0ec6196c1059031070119ee33d81df0b1a00e401f895d0b36164c63381ff0faa165c43a807f05c224d4576878d17ee2b4450c8aaf0ba6186c46688b71d16159c52986c58176409233dc1df0b2608dc0ff887500fe0b8449a8ad6846f164c33d41df92ba1b0c0ef859b00720d642cb804b046e3e9c14a8e0f0fe201fa26dc0030be5077e361859b12ba0c4c0ef84db0b1a00fc2c98597053e193a0f3c70703ce28f2189c59b062626a226dc6c30b3616344ae8c650b26136c0e286c483bf16344ae859b0b26077c32b8ab90b1a00fc023864f807218c456b8a111592292c2e98e8b1716232c32585971b25077e2c686c3079201fc0ef85970ec518ce45b860d95722b5c300ca1115923a2c52545e9941e2b1c56a8e8b1491136e5448a4114e60e845f784da8b9b29d45398a011d1628ea2e3c58d0b8e1f543e78ced0b2e00e42e689dd1a36026c361829e8b9b27a454945c78072166c3ea89a3132917062c68057991e2fda01cc03900ae140e2c68ab680af015c01c858d18450f06420810c86b728344fd8a03132227f201cc057007108ae3dc88bb130900e601c86c70782158c1ad80390d9208ac2cd8989069e0b5419885050c6606dc0d884c19eea2dba1ffc5d11b322b5a1adc56300721b1c364822b0b3617041ad83db8f1a2b821adc59b00721b241ad8a49145a00b4507435b845600e436386c90ac6166c3c685c0864b225455843239472287452d89ff005a2962031c06314b90b164d28a5c80c72b1454f8a27148628241928ab08073165c2c687e906460b1438e80390b3608ac2c9805706b500e62c687e90f3e0c84191803910060b143dd83db073e1c74726870b0dee08ac3df84c10b262b5c2cd85c71ffe140c1ff8a03147a018c54443ff8a061ac455c847f121a237c5d4881507fe351c5aa8a008b8f183454e44c18fd200e440182c50f760f6c726870b18f10ffe5228a3b19ce28f205cc0b900fd0c8e2c985970072200c3f482c50f760f6c7268ef500ae0ffc3cf8321133a1c741cf822b0b1a0c8c3c78a57016a2952191ca5315be2b0408f8c5f1722171a0b4ca5502d229ca162c0390e3e236c4af822b0e161ca42e887e9098217344ce8bc900ae165c162832314a62b7c560811f0bd2171a191c7e90646185c56b432386462ac22e6c057131200e4385822b09821fa438f88db0e5235f42cb8db689e722142798ab48a0f29ec5388c2f14e5140e5108a1b143e27ec7f48a2489831fa43cf834f00ae2622225c363060100e63f487b70f720584225806d12c609e43be864f036a167c4c280270071112e3f4879f02c201ac49686010c0a140c22585cd0002095c1f0422b8fd21aec38d84c10f3e1edc3dc816104f2112c03685070a06303411585cc89831c6c35d87e90efa1edc3dc864f125a) (ReplayFast.packedGroup 6 0x131438986571c7e1e142af80dd0796061c43a865703ca3904593824b0411061e3a287430dba002c20f839481bb157c32b8e3f098a16047d7879906be1c4c0ed86570f0a037418881c30ad21f343e586f5030e09322c0c6570f0a165c2b4855113a915a643a87848387195c3c287450dba082443a81e50385158655f8ab114e6281c5448cc31565157e32b8713069e3ebc47b8e988ab31a7c67544c59a9613122a6ca0b0c2e2822262c7130cae406c7d78e9911ee2622258c4b1156d114e22c84c508a514263e18ade89e724d4259c2e3096506f63c0831b037a3b5a262c295192d0ef619583bc828316c42d7814108ba2caa222c7bb0c0e2e5a1dec1d50779100e42582ec877b3114619439d88062c0a161c5d308fe1ac461641f38f222bba0dac2c303e601ac0da40ab87ba1e743cb80aa864b116422881790ffd0bf63098f60853f009c49c427d82ba09f417e83e0853b215c01f87bb0b423d9c311850884cb107c00942619eca236c3918e4e815f0b7420d81330f9a14bc80587471e160a7443f839d07a202bc09b40ff80722bda052c6250f9500b659085c3121d00462cd859300222b542c9801100be3b0a008c05f0aa200b456088750ab61564192826115a228647458b8b11962abc581853f07020044320864b0c2a186414f8af503262b0474588b91146331445e8aaf160614fc4fb89b312d206ac2b08e290eaa09941568a3704622bac08f88451a02312c2e284bb150a127c3fe80ff044e0292156c2ad088a36c214fc05f005a28642ac855107022b0443a855b064a09845688e8b1716232c5578b030a7e192c0c986410c32185445b890f13ee26cc4b48af512061ccc58c8829053e2bac105900902620ef440f429f8b8a30ba016c551191e00b414f431d8fda2cd4564429f8ab21c92016c8750ab615642a8805f064a09842c9877f053e185c2e981ab063a13144ba89b71252284c4fd8c830a7e233446588cf116e21546628b130aca37bc2d7847508fa001c3fe88ab005a2072262c6170ba63a2c5c588cb1906100e3c68aee863b174c30b831d140a288c745833b1716232c320878d1726100c0e28762863b0f2445e8b8b1752232c2fe8c830e9228146148a22853f15442ad88750462185c2e9855284c306ac4df897d126229344fe8a43148228fc529853f0ba6185c64187ef119a232c4678a47116e215466285650ace16bc23a847d018a02fc00387fd115620740168a1b04631b0c130402d8d6e099439a84d080230c942c9805f0aa221d40d585590efe004451e8a4d13fa290c5228a41147e294c300853f0ba608c42f981df119a233c18e8a1a80230c942c9805f0aa21564016829f00220af63c6821c80232b045688a190702004430d42318ba6185c48f402d8b26017c2a88559151a282c5598ac31542031c1f58add046228a401684f30416164c56b4231857a164c2ac8551064a017c5468ab315862b7c50580c707d62b7456c8aa1009621d43c1877f03be153402486a90ad222e43c78b4314be19ac1ac81ff038a08c40e142bd8b2615642a8832500be2a345598ac315be282c06383eb15ba2b6455088750f061dfc2b382bd11722d0c262878f03be297c279804915ae07fc354866b04a22cca262c5510b262acc50580c70ab22a3456183eb15ba157c21dc20b15ad0fae5d78f3c864b164c02f855110ea06ac2ac855b0efe00e42a485850c020c945468a0b15662b0c56e8c33018e3cea192c1ab007218042a483eb1512281c5608325194e2afa1f5c1ab007218042a483eb08762a6450b863d1d5110ee0d580390c0210ec30b8a8b1eba282221dc039053e06ac3008549087613142b783c91d1637bc2b28b13124230cc35d82610ec625d423a8909122604f40e28805109e16f4015884d0b6219140c7811c898b00e42a488b3116e213c48785af1d5a160426486f7115e1312300c549137e25f44988a3d13fa290c5228a41147e294c52886171306233446588b7178623141dc87a68b0b017c2c28e611311171e56f8ac115a2006c50c45859792164c02f85511b6d157e5058aa1145224bc56943c9987215941a18a0c83bb06442ef8b3f107d04f609e8a030e7a27f209ec13d06760cdc510413d947a0d0450d40b5941e1e3450c405f8b261dfc43a855d0ab215446bd83c900be04f41f681290072087405a88510836276431a822b0f961bdc396815903be32742e388e50abe134c47688f5116e20542e6858303b9134e2698e3b1b3d160e70e8d8713f5157e5228a2914ee31ac6658d86857b2a345058a770742031c7358c3082b31c6415e40b5825215441e48559007208743bf88750aba35ec02f813d016a25bc4f488e6816b15441e48559025200e410e877f10ea15746bd805f027a0fb4412822b0dee056468a80b5099b130c383855f147102d610e80b50985056601c877f10ea15742ac85511af60f2402f813d041627742bc87ca816b05643c880b482b329d453b8a7914e2174c61741298efe21d42ae85590aa235ec1e4805f027a056424b885112de15e45bc8128892f18d465841598ab215442a4877f10ea15746bd83c900be04f40ac841b13b218cc141c8cd121e3ab412e41598aa2156410e854910ea125c14188cd121e27a412e896f1d5904f63ea87dd0fbe1f142a4813d119a243c12e8ead0506094426686ee827b1f7c3ee821d0faa)) (q (ReplayFast.packedGroup 6 0x31c1f5407f9aa601fa0f7c6b719d505a60d881ee80c3165c2c6803f14ea29cc03085d306f101861bb8a7f192605a45378a710b1a00fc0308a7b0b2629dc2cd8a73140217cc0ba88cd143e22dc2e686c50acd0dde1bb83798b2629da1bbc0610d76324c53d837906ee096a1bcc58d14e618ec01f8a7500722a0c0b48a6f14760fac063859b14010dde3ee8fac86d71eb48128c1106b7196403f42e18fba3bd2030c58d00c10a5e22284ed1b3105a61ad829680c329ec7d68597007e29d45398a7914f629c41708a7f06d62a0c3ea859b140205a42e885d30f6e29dc53e82d31bea018451d416994021f54539847f185e159437b88bd17161ee453e8ba911960e7c0b48a770be616ec537416985a6111c0b4436b94e629e464085dd0a0d0b8653c803f14ea29cc01c8a830bba1f74538847f14f630bc2b286f7116629f44278b790e72184c3e685af09920cfc170435b8b7629f2173c6a908fe1bf415a88b511d6314a171c2db0609074e35486fd03a6373a03acc27109216bc22e85b10b5e146408e807509a10b8631a86371ba104ee2b681e502750b7e30e8f2485a71f641e589ed0c521f3a168c6690cce073c23c42318faa1f320fcc5cf0acd0506020890f122622dc420885d0b7a3b9c2b2818d017602fc23a830303f23ce2010c0210281081e3d0852c815f009c05741dd818a0772070cc9d01c1080e01c846a828f06040a341ff803208c201dc2df0075076e349894283870b5431c41a585ba1a2a0cdc2d51015061e6b0829e827715540c340d585be04ea03fc0d500fd049e093807e8243048403f412d825a01fa07bc0f700fd0336066807e819f033c03f40b1816201fa0c3c55700fd02a6054807e82770b8403f40b3816601fa00bc017027504de00b8136802b005409d4167802a04da070ca2d141e2a9457789651521027616a804d01c218dc31a809d030d038616a804d01c2059c0c3c3191372109c66d4175868219420b3c42301390386070807905aa02240b384a7033621dc0f5820482cf01340b380f70856336a0b3c0e10096022403c82d50e6e3b5c0f582ff02ce334464a8797071d059e16a81eb05fe0e7c81280bb004e16a417a800d159a2af45828f3b1dd1038616a804d101603c4159842308421e2c6a8820509b201fa026c77f0f0615442ae88750ab615ec18d831904062e14208841b10a2059c02688970a9630442cc859b03b635945a986b4809b21d43c1857b063606e418c885102ea070c211855d083610441f681ff0aa202b40708187034a081c08985990099061e2ae855b170a21d42a8877f116216440c3420795722b5c5088a7d149638c454941c3973a09fa0bac7830af60c642ae841b063621d4428841107da156c5c285510efe01a40e182ff015a076c0068abd149e05d454041db8ec6124c6b286890ed2125a0e1c7830af60c6c43a820302ce0c64428841b08220fb42ae855b170a15443bf815d06060f8c5a9800d015a2af45278a8102ea061e6b2876282eb2a5c2c88adb1c62166450a40ad8b2e0042045c5d302e901f63f389ed0745017e2c6805f0d8603740ed8b9d0e2a1c4438486f70cae166c2c98549011601f463385970f46243c4888913116e33142de80ad0b76241406f81871dce2d2c7458210830f070c56840df85a62862056c5490b36022c0088cd90f46243c438804b06b218243fc821d07c604ac5d2878505c2343406f80ad030e0214211863705a21f4c11c872d038a100c19b8e35140a282434e862c811715245288acf157e2b7450b8e8b1716232c45485bb0b2e097203ec71103b616342c9854900be166c06e87090dee26242dd84cd040e022c1718a4300fa348477b896a85c71334045818705c62f6a0c3c18715150b8e7ae8b40840f163468b41c395962b1c5618a9f0e5e3c5202fc58d0e22017c454820701ba142c10381db0dee070c2d382e30f1a2b1c50780c711d10b8e02f8cce8387017c667820703861e347d441c38dee076c0e180dd0cae031c4748a270676004466c848e85a72814505854d1b4d081e38881db00be037437b8b0914a62b442558ac10bba1e8c48788b71dce031c71641c380be2622045ca4514162a34063808a830f34841bb856e816f1e4452b405f898a1c440ed85930b1a152406e87090dee195c2cb8c9d0b36017c3c285bb030e02dc3cb8207038612cc1698c210f15070e09e81c300c60de435342d38cae017c3c285bb027a1c2438881db0a922e7437b82e3168e107c0918da10e5a1b74239835b07320e7c1b5420783b61c4c32b80890e8a25dc3218da105ce118c76a40b783b6164c2c6870901ba165c2cd85bb098a0dbc38a82d30cae017c3c287110dee27a43cf80b705c6081c2af841d0e8a093c152455f8da22d9400545058fc227843e587cf0e86105400544c58b2e1c440ed85930b1a182406e8b9d0cae27642cd80110fc21e6c66c850507c6037c0568085084603e46bc448f9486252c53a43cb93da108c30540dd8b26037416a83130b361c440ed80dd05ae0b5426287090dee16ec12581c30b2e1a9c138837984960f2c40882b70d960de21e5c3cb143d09361f78cc2816f092c0e185490d821a9c138824d016d0f2e51a8a29144e0fbc66189fa849b092c0e187911359092e6878a0314420cbc52b41c396022b6453f8a13152a38346618aca830f2adc2478ab281bb) (q (ReplayFast.packedGroup 6 0x37c2b28e6111722bac57a833116860a2a050c58d1582164c56f8aaf143228dc4fb896913662a6c0508039161214244c4830901ce2bac603811f023a00a2073c593146e0d0456f819715822abc02086bb023a20fc086810f01ca031c529834f05aa275476b40a194322a6c1a08adf032e2b04557804113ee25a44d98b0315fa1adc29f80e704162bac08f8f611b62227c45288a111ae2e2c4198863102a23b40e98191021a043c0b58c751e7e3de42f880a1051a072428e847681cf2b7c284817515e900a61a08197008220fc42d8887113e232c0c8810d021e063425b8db10c8a0284073851b0a7220e441e881f00ee00a414682b0823b00e45848ac117162f0c7ae8a53007e2b44774811d1dcd0db66578a52821b065c1a0810c868f09cc37843258dde1bcc29584e285e30e5420c84170025068e4c6806082f31fb41af83d708a211640bc844903450b7e1a3806084072e2c45b88cb121e1e8c12e407595ee1cb4481807515f61f546768aed0da24004473407595da166c57b8a111206009c2c98d5d00ea2b5c1018a930be60bc2101caf71206009c2c98d5d04061cb449d826b106e3e945258a65064e375c063842e80eb2bdc4818593004e3574101872d11962f0c03a893b04d62fa4030407595ee240c2c98ad7004e2b244658bc306522b8c46a8815142235741018a930c620b7c52587a30e9e01d4030876b18a22f9428a897f14ca0c841b58a2e80eb2bdc481859315ae009c6ae8733119a232c5e18ac915261e8c38086ff10aa22dc4f389590e620dd42c68ab90bda3b9c2b285b9103a186403a42df9aba30ca13dc39f104109ae1af8f0484072f9c13541458faa164c14f820306c6268c3a98b9f094a16840a2426b81e63db2129c5d306d9051646d854704f60c92079c72d15fa03cc3ea8ced20021b420a1c2d50c4e111c20788e281e703cc57d8af7154e050c3618903004e164c0a28ad715da28bc5498d5d02ea166c508414582862bdc57d8aed0d861cb4481893b00c216342cd83470ce6239a0a1c0f315ee2a9c57d8ae30b262b5c434842e81e72bdc360895515f62f9c366869115fa2b8c5768a2f004e164c5648ad70652243c48a8389102a19a46a681c514963db416a834f01e61cdc2cf85a71e4d03ce62b839f0d9a28bc54982b712fe169c5084005800a1c9456840058b3602d41ce858d0b2e166c2c98479091e001406f84730a7e050c560811f08fa11fc0798613028a2334487864b0c361e9c3d1818b06aa0e7c37b8afd0cae1a24341879708a5051651b86b700821634560853f0b3622dc42e88a11d163b9c25c8a530176127416a834f00f211143d5830310ea07142c38f3f01ee2a6c238867307aa094a079cc83119a232c45b88a1178621543d387a304d603ca0a1c53f0c2e0fa446688cb116e22845e188550f4e1e8c194826b0dfe03ce1cf80250b6216bc0a1845d01e6274c44c40f38a7e3a2c77380bb088a26fc50d805900821adc45584b90a2e1342002c7a10c122aa44498aaf14462a74502800501e6233446588b717863a2c77387a7147e047605d846a81e70c2432280f3032e3652079c645032e2a1c320853308e6047445b8e8b1dce28fc05d82d5088a0c0c1cf8f8b038a3ba4484884f0b5e132428686f7023a0e2407986ab0cd10476461890f065203ca002c0df13162aa44498941139e2abc54e8a050aca22cc5c588b7170e213c465890f028a16c42d7864105be1e9c3d181310a221d34135881d0f822124613840109a2001408e40df81be281c1608abb144a241435b85fa81bf159445c8b8b1146232c06f84c5146e384c58144c58c2e1306641839c8927186c55740f38c2e16bc1f48c8301e61174288860e891f164c7fc44798b2616340cc8bae88d70e7c222444787ae114c17f428b838a0a2a222c2d509950f7632c86b284c3236c1ee826086b7196c1ad42618c0e236c5d081ed04c20c143c082db07cb122c344426191b607b43038ba10aea1112121c26105ae0f9446d85f90f5e07b41218305088b1a24330835a87cb0b5c09d8bb517421c8406c83e50cf21e1204cc06b0e420262220c7cb0f9a1074368443f8c520992215c65901ed109e43a8d49019d0f8e2ee8cc882a3054409b41358e6604d21e9c79114590e8e37c8f3487331e44570409b8bba2f42004c00901350e4e50d8a27144a3af44fd4391953e28fc54e8ebd14090d1e5648ab91422292c517833b1d790cbe0068a4e84cb09943e7405b801a2be402d82f18b2e2a9a02dc05b0a49078678e87a682831f743bd84970abd016e57688e70f420a7c56484ad03c22a4c576895918fa16342cd85931572284456b8baf032e0ddc52582d5069e0bdc3228fd10c26185c30a8afd0fba325412d8a2f00b60bc462e81410dd10b260e2833083c3003457c876715fa31f43f981e083e331a457141e19886125c1c941b78fc6341431487ca80b714942cd8a2f14220d04549832f14ca2844517833b14960d1c57c832112aa1bdc0db8e6f00b63d5c2c6833080b701ac1e9805b03c106de206840f00261fcc16a81e1036e315c21f8881066211042a285710ae623fc28641b785aa07c47ab81b7098107863f982d500d60f4c1648881189e07844718ed70b3a029a197ca2f065e28420bec6290fa104de09b817d02cd04de72a817d026d0e3e030839086f322fc36887ce86ef) (ReplayFast.packedGroup 6 0x27bc03589bb13a600fc4eb85d300a6273c0278fd113be233446581df116e2f0c4f98ee717a23ba461980bb138e0e7c4df82d70895014e006859713dd0146006859313dd013e23f806f00e20144039804f00a625c434b806b012a174c1148c68812f01bc038805100e6013c0298971001a27bc03589bb06d2025c4fb86ad0b2619dc4ed85010b2e273c34b858d13a611fc2e98cef1cb9047e1e088cc820f09842bb849109162ff417140a78fc606dc682873f087d024e093806c81230b7434a408f85aa0f5c435407b85aa01ea035c06b13de01bc038805100e6013c029878912e101ae037807100a201cc027805312e2023c4f9803913d601ac4e7858d13a600fc4eb80911396164c4ed85d302ea047a048c091011e27cc3f6858d13a600fc4eb806b139e01bc038805100e6013c0298039041a164c30189db137e174c05389df001216e2048c09713ed01ae04789f3012e27dc3ea80270d5a168c4ed806f00e20144039804f00a625c401c89eb0d3e024c0488095020e1cb403a823119da184c2cf89d30ba6259c37b87b9130a01ac5ad86f1070636ba083c08f13e6025c35685a313b601bc038805100e6013c0298971007227ac34f8e5311e616f4083859f13a5041e04880950ba6192a04bc06f00e20144039804f00a61e344b8408f8b2601bc038805100e6013c029897107aa276c04b89eb00de01c40288073009e014c4b8869f012602543df86ad0bae3f444678cc50eb61efc35689db025e228442e809713d601bc038805100e6013c02989710d3e024c047809500ea061c46588cf17863314194875d13be1bdc32b8597139e397425c84730d1a041c344418793b61efc35685d71fa104be04b89eb00de01c40288073009e014c4b8869f0126024404a8889119a23b43ad872d00ea1cbc4fb86ad0b2616ec4ed89cb0bae191c30987d307da3de408fc59b136d029e037807100a201cc027805312e21a6475340978122029c4df8597139e166c2c689b713a600fc06389d717f6025c77340a780de01c40288073009e014c4b880a70f22270a083c1c50429029e08389cb00de01c40288073009e014c4b880a708220f52053ce6105aa0d7c1068e6f17a6066c2c680a6820f024c048811f137e041c1a0832b136e270c2d089d3007e275c0978ee9122a205421c83ed033504be19589c3068226dc190820d073e315c1ce81b10565041e08f89bf041a041c27b8fbf073e0e9c1f689c7025e270c1fc814113ed04be16b8c571cde06c4102808905320bc2083c11f00de01c40288073009e014c4b88889020e1a942cb89ce820f217442089bf00de01c40288073009e014c4b88093011e02446ec8219038a07d40fd89c305aa0d3c5b7830301ca02ec08382b3136d047e037807100a201cc027805312e208341748335076e13dc444885d023e140434c821e823f279c1db833509ee22244388d19059d040e69f813681bf1fac09740ad9dde191201ec59300790286361836a807b12ac2cb859b01be2abc5608adf014225a44d989f7143200f44ae818700721fb4575811f15a20e045818afd0bfe31a429f8b3515ea22cc45c88bd116e00046178cf1093e128442788a317522a1467986f70df61bf425d84a50f72294c1cf80c7039e0bbc11381050206208c2da814d12d900f602580a101be0da45608b09007a1b0c0568cd114a606d62268c9e807b2c245578adf01422bac01e8869160500f61b487f305961b2401e8257047206c40da40df95822b7c0508a9b0516294c1468363119a232c45b8bc301be2c242848bd10f4e2a141cf82d7007e208417b8ad081bf02840ef811f01be115a145c59b15362abc5608adf01420a2c46685a503be3492146caaf1312166c50c8a5315822b7c05082d515ea00fc1c0861b00720ce41cf828d121e22dc6348b49204a2baa19cc0a114a60d8c40b882115d50a2e50c8ac105d22b7c7348b09007200fc1c08492815b02b453687a10a122b04361859b1432031c1938afd0672195c56885c71dce071445b8685121e1bdc43040ad8f42142456082e90b3602b450c80c70ace22dc4878afd17060a2a200ce550b0d0fa61f488f9001a2f0c1d683e90f4e009c22c840088d7163c50a44498fce278422444598b12210a224c7e713d21ed400940a58fc61ce405244479356258458d442f8cae1ce43774419801a2b32200c02707d22f0c1d687a7001a35c21f4c58d07d22f0c3d0859308010fa6013803f07d212aa207c58d0a910fa62c6803f07d110062a48cae87d32f0c1d6878d156e3ba456343d58f1a27da1cec2d50566347c6cd4339804e00fc19c43958a6e185432043758f063d0443a408b8c32022a1b6c9470f6d0a3630887a716110a2e1b68a8483a70f7c25e41918d82017c32b86850d0625ec2468487064905ae32b82bf0e2225ec34189170de5042e0858328823b12cc3c240a18b2e0282085c73b121d029e7b780a68143166c05040df807e0e02050caaf0b262b7c51b8a190b1a2b0405080df0072061c3f68b0315fa0e0400486b70a7e2bac08f8c69171a36c206fc9890b1a2c2405080df023e3984002c03f0009039e1d68dd681bf16342c98509161202845608a37155e286402088b5107e039c06f8a5281cf0d5419d80c7021615ac07288b702da243c657806081bf02841aa858d0b2614245848ac115be2abc51b803f15a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1be42c987a101be2b0c4a481a50a9227144888913122a33142de881518d633ac29e811101ae2822088c34118e604b473b8e45077205f4147817281af164c56180291596061456286f9034a271448a8815121e0e240358a27151600b45218365158e2f740e280d718ae0bfc52e82d70345035e0358a27030a2b145458029159600b45218ac701ae0b5408840d78b262b0c0148acb030a2b1437c81a5138a243c1c4806b144e2a2c0168a4306ca1e845638bdd038a037c4888cc518d61cb4564830301ae109c32f8126834b2a2c2d0806b144e06145628029159600b452182b715921be42c98ac3141204b41cf83a704c60182096cbed0f49048e1af87e1024500a6564806b144e00a452182ef151606145628039159e08c43ee859315861ce43e6812d00c2106c162412d866a0754015858d1a6100a611880290fba04b45644029830a2b1401c8acf01be164c561806b144e252454581a50d8e2a7c1138061134a166c504858d1562152423f8bd1178600a2113c1410461069656382310fba096c088414582a60692081c35502da101c081843681bf01ac5138185158a1a64563406b8eea089c56381450526089c3c98185158a1634558847f00d62a2c06f85d11592366452187b70f761bdc1cf8ce511be166c5d482868527089c06f85d106390a1e6188a08844f163406f85930a9105163ea836881bf0f041e18287158e0da406f8a430b2e2a7c113861305262b3c01c879300d61f5463083c50a0a05121e2c185158a126c5454227958e089c4668293159e1e4c035859719062a7a113c79305262b3c0358185158a1a4c06f8a43008e01841b18949071222dc4508597153e11fc5b38cd7189633940e280bb018a128437b86fb0dfa0c1c3fb817d094a0e7c52e822711de2a2a149c77501be290c1498acb192a08c2149c185158a1e842b185930db50a1e2c98ac281bf031c0c28ac50f26165c54f8cd7117a2e2c5d488cb05de2a2c19b8287159e01ac2f98ac9158638ac06f4287916e243c1438bc918662a2a143c185158a3dc456541b586be165c361859b009606d20c2c185050e2a2c3f08230850f1dd42c684ad0526290c0c28725007a1f74565859315861f54218854901ba289c2cd8a0902ea2b1a088c79114b9037636181ff06c607ac11a804b022231c4143830705b632a434382810912037439343c38b3628221e0c58d15610a4e392803d0b262b0c0c287d5159e166c504858d1eba2ac20dec65b037908d60f586c306c608d411c82931256315c64c43698f1a00f20c2c231061a2b220c0c41b0f9a14bc61b8f8f030a06044fa430d93b20b12177c2310b762b22118c7250079003e208880f04621b442bf82a1001d043e18682ee821b065c1a0810d0786043a0bcc3690ced050e3ee8972811f00e41a7808f0fda05e41168142874b016444d439781aa03dc76b4347868e36ba0dec6591f6206f21b0c0890e7e2342119c361046505c629f817118a90e061c086ab13310e06518869915dd06ce21081b286d7195c4d08688867309f4344433399b6361418f834b04090cae02d87a2862703c44638f0e85e3016402942ef90261b0c004404f836e04ba017c04f088d00a6027802f005104d6017804f02690ab6027802f05590b46027802f05a10086017804f00410b8e02783a4829300bc0a442cf809e1712165c02f009e23ea146c04f005e37c2145c02f009e3a7a12bc02f009e3732084c04f021108a6017804f180903a6027802f01d1089e027802f07f5008e017804f004505ce0178172843f00bc6b5421b805e2022003c02f000d08660178800842b00bc3fe41fb805e013c58c41d3805e013c41641b7809e00bc4144077805e013c03b4059809e01620bec04f103d04be027881c81e73edc576869d154d028639c89ed079605f204bca5d14c2297c50e82c314b100d680f879e8067009c1eb87db03a500c63f2849717d6004a017c99f006600d404b80a10f1a1e444d98981004e164c2cd8993132e25d4097859718ce262c4bc86a5005e16343cf898f0d76174c4d38d7f02ea22744c388e10b7603cc347402f8142025c09787911302319c4bc878d1366164c4cb859b12ea009c4c9802f00620d3c1aa897d130e043441f8b8b1d1606da097c12f133506de2c6898e825f06dc4bc869901421e344d98593132e009c4c9858d131e165c2e9898b18d22e3409741b781421e344d98593132e009c4c980970f22260401a8ef516e2269c2c6898b0a7e263c2e98cf0830f1f343e589250da104be050802f006a16346f3898e825b1ce44f488bf0f99048e1e282d704361024368403b86ae00ea04bc097014300344d540978142025c4cd80270faa164c3ee8993135e265c4d386930652243c4508122824f254c1288ff68247265c2cb8d7e812f025c4d787d50141025e04b80a1004e164c4c985d7132d025e04b89790f1a26cc2c987dd0fc2166c4cb89a7130e25d42cb81751315025e04b80a18f1a26ca04bc59b12ea077c4d7802f0062009c2c987e11326265c4c385d7032e02544be8c33066e0f0448740958b360c4c1b181eb01420274185407395e612c47e64071883e0e5c277812d0cba15a2037c251049204b409184d700d901ae56580391599014e45584d080a329ac1998a60808b17ac6bb401f809e007c40d8044809f00344f7858d00a2276c04b89cb001a) (ReplayFast.packedGroup 6 0x9c02485e30ac61e842cb80790fba1f843cd811f01e62fd40318331038a04a409682070c3e068c2bc819e82532a545478869150d018e00280270052158c031825d1479018e02485e30ac60f2403185fd117a1be440a8b0d0381047e2b182d505ba04ac14188b7079103ce00280790f361f743f0859b0b2e012c3cb818310ea008402485e30ac61e84079841b0842108c7f18fa7121e244c18a88b70b7a1e2c1e48567123a02ec70180b881e701e43cd80050fc21f742cb859b0042009c01480490bc61e8418c831701f215fc10080131f46016c1958075040624441298cc501e501e60028079186e125c2334079804200144ec805b0b2e166c01380290092178c3d0807500c601e410182530ace0cac52580bb121e24441a787f704b60e2466281c50d2231543348aa280f3165c41b8dad0da60a243684063800a009c02485e30ac60f2445b890f138900862cd8597004200142b187a100f2018c16e893502520d3c0264063823e195c4ec85bb004e032c3cc804d19b604f403140cb8cae017c065411f8cae017c36180e5019726d40a840798042001403c8179152501e62b18021000a009c5498837012219cc16f4021800a158c0108321009a032c04a80790265032e02485630042165c21880cb000a009c01485e30f4204f408f86c302560a0c1bb88b71422159402f8494804300840028563012a0d3c03c804d02670e5c32c8cda804300842cb811f85ba001401380290ac6004449a8a4b06ee2842072c41b05ba0d642cb81ff009a0c642158cd88043012421880cb0612001401385e30ac60184756890f122622dc2de80210d86165c48e802b0c1a07140a84021886201242f18005004e3ab448788b70ac60184014802101f61832065c309000a009c014804905c21f740a186bb1cc2165c3cf859b064202d403080218ac60e4c1c887a100c62e942f18ead121e244c48a88b7108216f440a8021124215947a4808b0c2a11d406f89fd005637bc589828c8043178c0108de9194902d63ee8181026500862f18563013e0edc75483eb121e242420189fb140a030445b884f03a2071c7a480210ac9001605a80490bc600f44c4800501961e343d0856305aa0d3c01f8a91158e185c07285970b36283c639819705ee09ec65240e5809200f43c685631312001401f8ac70c2e178c0658a91069e0b5451681b50d76166c2cb8c11141e2a9476b8c73032e0d0402080e5023d06d6024803d0f1a158c4c48005007e2b1c30b85e301962a441a782d50f42166c2cb8a0f05ee31ca065c78d0ac618ac1aa8e6117921a443638ae1145a2a9423f80dd0b3633cc1648a488147243c4848913116e213c2de85670b6231cc6c880a3019503763588ea6800b2624024803d0f42158c2f180b5007e00a430b80050b2e154c63381b501b905ee51f80c7140902d605a890f116e00f42b1803f0b3605ea05ac59b009200f42f187a10ac61e9c1cf8989007e00a430b8211016a1e1c6198e8b1b6a22cc21b884f1935064664188cd116e05ee3c685e882db29646348a6081f7009c0c840498b2e012467d84af15bd024649d87e106aa04cc048816d0a5e27c2024c563151a0124522859b169a00fc2b183eb005101260248ad501f62b640f681431db101265468563007e2b540148baf01f60da45508ad315b21a5c2b18049129a3254514859b141617dc0208341185e22e40ee87030e0a228c02c851281f7166c67d8adf141605ec51480fb15a907b667d803c82f7009c5618563175e2a845f88ad30f421d2c0068adb02f22a3406e8377148903ee27280270ac62ebc5508bf115a605ec07d8ed882f7282c0138ac30ac629141bb84af151903ee1068a0b004e2ebc1a7809d066201ec17981c5151a3fc44858f3e810f0d7c3cf807910ea03ec69182ff02ae19fc22981ed01a237e4471817b00da021c214854f0cfa143207dc35f06120b6c0ab830703da1e3c01e828f0826105407d878a851f1f3475d845082af3acc033815683e70fbc1968cc3030a07cc0ef828e83e70cb41f78cc3030a00e40f94293949a403c655428f84da174c2f988cd116e31a41cc42878176174c5e88ee900c20e7c16b844b060a07143c880e084bb291452689fd147e290452382318ba6126a113cd0d145216fc4394103853a0f1c08141d38ece00f20d8c4810bb5057616a835916f6315c0ae88971fa63acc44741859152165c0c241a3804e0b5430f81b118ae0c0c0d1815d08360bcc5e98205026e27020d8c61f0efe1d7c0d28e6f0f8a1bd437784ff0e5506960d8820483471dfc16a802718ae0c0c0ae86b51fee0f9c74c874304e60c443794185830a27e40c28af30fba125c3e681b30f2906165568593004e166c0c28ae915e6068c2dd89550b1a15246178abe8347009c2c9859b030a16342a48abf04ba000c2f74185830a28d450b81a31532164c56e8aad1602009c579840f02e9068e2dd8afa830b166c50b858d157e164c013854902f22a6456e8029012a294474588bd17162ea4465825d05c205045358061074227420b9c65908c61a0a0a8c65700be1a12096c39f074e1114030841b00aa05445e9410d87da0dea06fc0410556037c0864127895231b2088c6071005037e41d81d281af1064014cac9046200a456787d5061901ae3dc8b11097900a656482310b7600a4565806b144e2a2c15b8185158a)) (q (ReplayFast.packedGroup 6 0x11c48a881500ae290402e812d0c5d015e0028a8915660edc2cd837e808f001461987a7025a2902014c029030900460238001007e004402b816b0d82082a02bc0af0206164c2cd8047007200fc01e8597057900865448a2515762acc54e8175140d00462cb802100ae0042010c0010b26166c02380af164600f2008c0470022336400085930b3600fc16e8b2d0cba00843cd80f70f7226141e88b5b01c602e41c2838b063e3be43784057808e004466c8593007200fc16e80570f5e151c03584bd0dc23a1a02bc59b0072164c0818047007e015c1b4821c80432cb400ec65d072d00061ac84e1004200e402381030b26000402b81d306da1e5c0ef85970b36012c07286e30f7a019c00e8f5281cb0f3c4958f5280af1f541b680ae804306140028021016a015a010c593030a00140108ab515761be401f85490f46243c48983890b7a333c0c28005156600fc2a48021156a1be45988a8905ba106c55b8ce50b2e3ccc54e85f3068500863c9802101ca04da010c0210309040e3f68102815f00e43ea80ae82db174c55c415780c22a020a8c3ef187a382c48d414186b6041a09bc03d160d04ce16a831b1ede3b5a083c577020e12443408fc0826305f42a0412b8e122512094c65f0db1048e16b834d0836070c02a81370631047e32c83e480bf1ce43eb805f0f99046e3ed89e913c20de2088c53d1c79043e32f865d0dd614a42938401073500c63f280310da21d046e240318fca372401840f390fe256c12786d0819703e42c340b7869a2f5c69e834481633ef419240939caa0c7a037c24f049201bc00984d50caa024a051c66905d61e9204dc22516a606ca04bc02701ad023657a8027158d00de23687d30dde0e342a886ef0dda00dc0df887b091602c42c340878b1a025c0468a5b000a29ac04d8a570fda021a04dca5b0b3627fc002859314be29ac01c8a67007e219c531808d143a05d40a840978b2e298452d800514d600e4533803f0b26219c52f8a63011a28742cd89ff14b21b4c19181750102295a046c58d02a2296c01f80050b26219c0468a57012a29ac01c8a6714be166c4ff89890be61f544668c61116e405204ac00514d600e4533859314be166c4ff86c30d9a296426d816c811b19c44c4408780122992031c0631dbe2be2031c8db04e609e4088860700c6009c043882515f21ce41a38eb108de305a043c1b300e70e1c5a940638d5e1a8a02fc41f083a004c39f870b16a614a437883830f7101760cd8a4080a32a442c68ab71f520014013859315e61f540878075158e2b542e98aef0b2e077c5528a2d0b9217ca024c0050b1a2a22014c03d004300146474007860e0bfc0ab82da800b164c010808d0eca04cc01080050092178c3d08597000e0254014886907320142014caa314b221a41364007800a018c2dd8597000e184c024808d0266008401380290bc6158c3d0805f0252166c125812b00a2065c126806104c60e7c3d3805d122a20540e0405f8b76017c32b80730196021c43a878505b6025c2c3859b0f2e3424610409790f611841b540878cae00640f282d91aa638e403486b5137a0d9417f40738cae255c1288e410dde0a84104406380423db202ec5e30f4e244466280630df2245440a85630f4210f41be875100b9018e37c838119d6021a003c049000a009c01485e300c6001c256807318e6065c46688cb194a22dc5e1885507760ee44908565065204c2003c06301fa04cc00382d7000a048c024808d004e00a42b18097150e04a4549811f126a0e7c43a83751a7a230204bc04900c603f4099800705ae0014091808d0042009c01485e318e6065c46688cb194a22dc42e8bc3073e159c05d82870896298c50e817514b1018e2cd802100c5021e1e98a1c80e704cc003800502460084261406393fe014e3c88a0e800f166c024808d02660084002802700521e842b186090bc6001c3f085bb04d60d7c03a86910b2e2a9c08f8171073e1bdc02d8a65200a32a4043400780c20124046813305d2001401380290bc6025c6418641072a14f4039890f121222dc42785650b5e03cc2f18909109e16bc48788b70aca117470a892105e2178c484884f0b62046c2d7890f116e159422e80530cc6178c484884f0b5e243c45b856508ba248441a800701460734031407380c2008400280270052158c3d0809b016e01ca04bc8cd119622dc5e188550aca1e8c24c8fe30b5e11cc37b84c906d502362cb8005026632543ee8021004e00a402481410b36018404685bb16f21ce44f4824b0da21f341f6829505361de437b81810f22068c507408d8266001464a8021004e00a4024808d00b6025c3c88ae1145a0b0c552408d800a050403081330b363254010802700520124046824b0306283c78681a399862a420c1c005026632543ee859b00420234125814100c2009c01480490bc61e843c88a5713fe17d40cb8cc31b6632920c0c021049601840028027005201242f187a114ae28744ff8a590bea15f40cb8cc3194a243c48a83f30c2a210440a80de826704cc024818103063f945484183800a16ec5764181804200143c88671004201242cd89c882a3165c52c41439a0a125c3688264826700846444131826216bc22e83a5090504ae50288691419047e2f185cb190503ce22e860e80f338d46398a9480c72a54547810b152100862cd8021000a) (q (ReplayFast.packedGroup 6 0x2e2c980010006002400281850072002c2dd80328017000c2c98001001200140c28081011e0242004cab706d2002c00040038332000c2c680010012002e2dd8ab880131704001c59300062b541b48593095e0002001c005030a000c06b85d300021fb401c85930ac600242dd859b001e01ac043839f0f22014c52480c7064e2e3a004c005030a158c000800302f21fb4004800f0205000e06b85d3000200140c287ed0b26158c001803d0c2e002c1ed88fd001200842cd81908043001407f8184801700f430b80030ba600140c2803918d22e2c46584c08007165c00080030b762a9a001c4550079000600080870f2216342cb800b0006164c01f859b043900062cb802d00061e4c01a8047011a00043c6813700920102000c0210ac600b401a8003011a00fc06b85d3001600040148060806b0084002818503be158c01f800b0006164c00080af0faa0142014c2931c690086281800b0052000c2c68a41151200b4010853f06d2166c01385930002018450380350faa06142a483e911960ae201ac02d0042000c01a83690b36281c0cb853f004e002c2c9800118ce2ad402b805180a227640ac4057805a164c0c285490df23a9201ac369004212b4001808d001600b402080490053163455d40218b2e163454e400b8b1a00e40c28005007e1e4c55b878d026e166c01087dd0b2e3bd406f40038b361634005829f01ae00b40b6800b157200b401a800b0052015c14f80d70b26165c54980030c32185430980af00ea00140c287d519da3bf41ef8c6100d6402c15180ab00da1a4417c84e702ba071403c8aa91d422b9203ccaa71d4228344a885f3119a233c45b8cc50ace031412b4003806a165c0148057015e002c14f802d016a1f54630869101ae01d42c980030ba2174c3db82c1140e2aec37b8755032e23cc2de8094800700b400585970052015c14f8ab901ae2a9c07280790006094a072cc83119a22dc0f840b581ae00b42c9818512aa15240028f9b11960ff2057c58d01c900a601a8039192a16340144057806a0d8c2cb804b0d86304411a40358b2e011c2cb8035015d002e2cb800b010e09c42cd858d007e035c005808700a6015c043800100c200b40f98791008d015e2c6800b00ad00860c280b5000a3192005c00100c2163401f80d70b3600b42c98597004200e40c28549000a2adc5448a0700160e9c0cb8c95194a185c01e40218b2e00042c6803f0b3600b42c9802101ca03ec4ec87d5030a00147f18a89140e2aec6d289130b7a0ae207dc5d118ee1522072c03f01ae00b401e80fb01c900862cb82d50b1a00fc2cd85930cae38fc105802081f7174c64740e5805a00fc06b803d0c2e154c64740e1858e148a05ac185000a164c00080611be6158204ac6490c8a174c6d2402d8f26164c546812d148a025451480e515b22b543c6813701c202d407e836f068201240998185005a2b5c07d8ad28267038404a80b501fa04b41b785930f262b543c681370faa276456b412d81c20d3c11b40e58b26025401c8185000a2acc2cf80de81c3164c0f6858d0b2602545598005030a00e43ea879f0b2e10ec36940958b2607b409680e5016a164c54680950b26038204acad301fa16343ea859715661e7c5508ad50d2202547558c2f07fe2d3204ac58d15661f5437b87b715ae17444ec8791012904b62c9835911b2021a072c59303be03860c280050b1a2aca05ac5930b36282a046c59b027901262c68027008e037c64e85930002166c01087d513b201d402886f7044e134c665804880a3164c000822a809300d4020802701ae011c06f85930b3600843ea89d900ea012450d8a3f13fa29042e981748093009c06b800100c20e842c1837f07da174c5c78efd018e05ec07285c913f5010601380d7008e037c64e8593127a2a545108a87147a14fc02481850faa166c4ec858d1b8204f403a8a89016a010474580c70036248c0fc88b903a2185430c8193198a228c1568e28806b011c1b485930b36037c01380350b1a008201ac34f0faa163412d8035026615ec337404781be164c000806115222b545168aef154a14fc15b805101c229242cd8047141e233447683411ef2065c15c897f055607bc1f983f51ebe13c40af814b011a18544b840e18b2628b456a8a91000201841d08d971f5101462c980df15de2b5464e800100c22224443888b10e233142878075008e292432683e904160612023c85d1082011c5528a2d0b262b5454880df0b360d3c50780e10682065c0208620808f2a942c980df15de28b456a8a91193a000403087931e1a011c09b805115c204b4443888b178633141d1850f0b3606143968a0f05fa33b2096c2b71c8a3ea206fc039030a00142818039030a1634005c0050b2600040308a891566289401f8a9d1a621a945e8890f1226245442088a10b7a20543c8859b140e0d040208de5031a037a000c00b0002040e7b48086804306142a4800500422ada072c6410c8a14fc26340e38dee1324469400b8b1a002c0c280050002015e6a080868017015c3ea844100160fdc3e740b59512174c54640af8f22021a005c74300150246023803c80bb138c2f084fd0aed002e20f841d0015015e01e8001008f1e3c04340018b1a0002008c55105ba353c59680f6800300040088028800300440c28005007e00042c980910836152454480b51576) (ReplayFast.packedGroup 6 0xdca03ac001146501ce0008ada80d700044b0406180022a5a02ec00114d1015e0008afe80a70004582405180021fea023c0011555011600085a8807f000455e403d8002293a01bc001142900d600086d680670004578403180021b3a005c00115cd00160008b0e80070034000803d014a00c401a802701ae1d2c5828ae71ae200dc02489d9000a0114001803f00650016002873912b6002c3684045806e01244ec858f000500de0008027014a00f45828d71006a2b9c56d80050062035c3a5803715022f444878915116e20540228aab18d22af40238a6918a211aa023c5511aa6009c1a582d51a9e03dc03f80b906320c040bf820e808b00045828d710b1600fe00084ad15b62a045e889130b7a243c45b890915e2258455e8599142a022c02285651dce065c639847b018a02fc056864b0c2a22b409881b7042a08f40e681fd104d00de0008739006e184c023403780021ce401f82d70286009c052803d160a35c4023802701ae1b44020824f1da20e7c37881150f4e132440385b2800b000401f803d014a1ce401380d7006e022404281e71ade00143e9861300a2093c08086ef0de20e7c3c0865d09923b4408a80a900ba15242d98831122600343d38b0480a3000405284e50002001439c8035007a00c43e9861300920144029819b001a2c145408a15074e065c652405380020cbc000843100123ab44878871001a2b9c0928a8080a3000401380d7014a00f403585d7123100160008037011200fc39c80851ade079c0188431007a029401a802707da10744928421052a0cfc3c0865d09c61ad427c83af0eee1f1c36a84bf01d637e41b88301000900de39c86d10fa600dc02881b300910146000803f006210c401a8739094e149c29086d50de21ddc1378360806f000439c86d1006e011e4ad8e10806f00dc39c86d10fa600fc0188431007a029401a8051084a324441280830ca610b43bf88750ebe091c37682cd008e38143bb40518e721f4c01e80a50062009c06b81b300a601442c34053807e00c421887390efe21d413f86ed048e147c1b0405187da03c40068052806f000439c86d10fa60fb43e5803f007a02940188431006a009c3b886d5006e006432f81290dde1bb442f81bf0372011c2c5805101e20c3c198800480a700045198a150682014a028c0270fa60fb406b859906360c8402b40478da21f4c1f68027084a209404184e30b3201a435a89bd000900de00086d50da21f4c1f68431004e21d425f80830b32162c0d380130a92182429884dd01ee39546fc8425001a000468784dd09aa2b6c5828ae7146628545348197077a0784527839f021e00da01fc001007e003470880a50b3200ca01fc001007a2464000802701ae00d405280310dee00fc035806100922764028870d027e1d2c02385d7121e244c48a88b70b7a2054006896115ce2a045788a1500060e9c0cb82d5087211b455e86450c963c4404580450c2a02b409888ad055206da035c00109c9018639c83ed0fa618dc31a81e700922764028800d19b6000a02fc5770b1624da02bc00d00a7000456d8b051502330c50a4051800201444ec8e1080a3000439c80a5007a00c4218870d007e1dfc3c0865f0cba014c36f876d00a218d43e98531104a129c07b867500ae02e40aa85770b52003401940578002034c06685a880a7009c656863702421f4c05c83ed019a03440024051800200f448c800100261dbc370865d0cbe1e043bf870f0e1a1bdc01880350e72012421080f703c60a947ab800d15ce2bc451986990bce293c068830502a602e2024c0011c21011e79a8d2114ed00fe000870d0e7200fc70840418da21f1c695403f92b603cc0a286d0806300040068031152d00f639c805f0fae1c2c7a68c5b007e0f6401e8962807f1f5c7a6803f0e16017c39c802702c20f8413c827300e63ac432e8c171eb500fe38587d700be1ce41a987b91b322ff401ec7cd09fa36ba01ac0a5006900de0b180b0806b003400086570e721c24376802715b600f450a8031030e2a5c3eb8197160a35c401f80350eee1afc51983410082293c01b86370c6a079c816403780021ce456d8031152e00f450a81970e12195c0c387d7160a009c6b886ed007e00d43bb86bd006e16a2020c3b703c23ae4652403580021c2439c8657030e1f5c5828031152e00d4148826f0da20b343e9812b07da293c1ae833703c100fe01384f90a3e1dc401f403d8b3200f201fc17309c500f601980398002392201ac709085d00ce0008031152e1ce40138aab15b627643eb8b051ae200cc3e9895b0b1e2a0455e83a70f4e243c45b856508e6338407a4033800227643eb8b05061200c454b87bf12c2184c36887c706260a140cd8a33149e0d743d38ca5066a00cc4878195031e221c46588711b46190429a81b700ee04bc44183a9080a0ac2001c001149e1f5c39c8c41160a0d7401380351ae200cc4658a9715b62854001861318e500d63f180a0806700040138bc307d2055c0538d710f4d000e0008c41004e035c3e9895b0f960fb454087e3000500b632c84650d1100a600680068043088411782f2801f1bbc03786ec8017093c20b81e28013000448c400780022be2002c38f01ae0034001c00115b62a5c50a8a4f160a0cdc66140018b1a166c000800306be0024002818500721fb404083d700162574003867d0949)))) (q (q (ReplayFast.packedGroup 6 0xbb4309832101e216640268e90801f007c32b8711010e000416e841b126a34d400783d100221a0c26f8b4f115e21d2008c087003e1c4432b800f08360b7469a8023002a025c0108035002205a43fa400f85ba01540388523001d009604580cd10f2232200cc087001a0062011c01f057e150c32b8711010e0b7420d8785005a008c2778067115d008e059831f1e3e019200fc00d010e0344006800b0066021c04b802700e6000401f85d300c200540798057000a00e400f8337006e008c44f88cb0b32011c29f804f0c95008e0068087002a03cc030801f066e00dc00080970016009c039803f171602b42cc8046803f00040438097002a03cc00680610016009c039803f0ba6008c44388cb11d6017c0398057012e174c1ca8061011600cc01c806b0452009400f817d006e04d4036c599015100e637d8481096a06c2012c1db03ae0ecc67f401f8ba6065c063801b046207e413381d5003d008e0438001012e0054079800d00c2002c013807300ae001401c8033007e174c46b8b8b10de076c0258def0aca0b2c01180250dee001c17681ab073e0e840ab82dd0836015443f807100de08ec29186ed035e19740fa809280bf03241da8b8e809f11fc06e853f05ce11a2013c087001a012400cc2d3000d00560438019009200a438880148033021c04b8001001a00fc030806b05d2002c02f80730ba6012404d8019004e015c002803302ae001c4ec8015129e1ec409f81c300da00dc03a807f119a232c1c488b7116a24fc33485670392013a03fc341056e065c2e9808b0c9601fc635875711ea0524480407f8a7a1ccc09a821f05c624fc31f8d9680f722dc0a6406d86960b541808b0b01760714372405f801a021c00387d9034101761a581eb013a0acc185402785aa021c00083cd0836009c03d404f809e01b2025c5df1361004632b8f6707a2123404c80e5138100062c5800d0022021c00080290e22195c2368089002200a4043804b0b120034030800100ae017c04b8157007a01742c7808480bf195c3888551023a122c03f80af006a153c02f82451c0e135c7b3408587de0e8403980470a7e021401b408981aa122c03f80890069017e32b8711012e236c302824901d6401c13a848b01bd0046043800d01a2003402580f300c2004419b858f006d004600680570096021c07980610022055c1d0858900e6025c0528887119636ec2c5858f00e600dc0cb806b008e017c0cb85f301b610f2052c0870b12012c04b80f3001a01840088157000a015c01983a100e6235c437885305da163c01b81971cc60eac05b888b111a331406680a50e660abc2c580a8819b046458b40a58016073c02b806b014a199416781b7042a128c267882e816f21bc01b83ab0742398c039819700160bb40e7805711ae01ac6dd80b5087a029437d8665059e08a410a84a3099e117a052c0570016076c03980d3026a07ec30a858b014902d61f88e5880ef08ec08640118aa2162c2c78010803b007432586490bb201da008c0870052012c008804880ef05f407640118836336416e8b2d0022353c6c2831f00ee080405b86d104ee256a033c4fb1ecd017e29a86150c91012e0068049000e0a5c02587b1002a021a025c049000e0a5c043804b00be1ebc00ac0670029017e16a8d4f0f7a1b8c06c855100bd02960398057008e029429f88f118a9012e130813b05ea03340a080b501b22e847e087bd09220ce2018c04b006208e2076c61903f5035e12787450ddd03460018006819f3e6c46540c58236001a051c8d71786028a05fc19d112203bc1409019031102e634f869b00e902de06a80f7029e1b442c340898aa21a2466c81e911b61ef413e857680031f5c3e480010d4102160cb8e1d11de054444685ad0eb101fe32c848b0d0501ee1e68edb17ae34f4180830506961d7a02dc33b006d013e2f286e6803b06540c7804e8033016c37b80f300320074033802880db02fc012406788423e84042808905aa025c3a28d6f03ce1e1432e80f7072e0c7c14c8edb0de2037c03484fd01ae1ef417d80b8803b10847d0808501121bdc4aa874513b2067c6b7862500a201ec1a4801d00c9006602d80f30032002406886f9008b003402b40198dee00a400ac6d105aa025c4ec80150aa2353c70d807f01ee02e4199858702fe06cc20d87c50a4e035c033882a802b0b4c4ec86d1101e0b5404b80450e86148c3e287f501da03e418c834b034a081405b80190cbe06e437980df00d206a400a80e0808b0b4c36882d50fa6256c0d980450efe09fc43a86ed10be091c26a806d178a3f02022c7d30366256c16a8e1b0f0a197407b8587094e149c022834710560314067823280b7000c04d805b15f5036e2ea80f481371f5c04d80db0da103d62ec822881e7003401e400f8252003a066c13b019903ae0338254802f16ac00b40158b560052072c5ab02cd037e2d584e281af16ac09c40d38cda0b42068c00d001503361308106804f009c09140c5869a0e7205ac3cd04850096012828a8163103460e40af8cba049a056c5d318d101be128806e8157003403a40a980ae01cc0198e29008d018e07881648003000403140a780020c4a017c001005d02960008442814300044834095800203d2048c0011265023e00088dc811b00041ae4087800223e2041c0010d71020600085b680f3000472540778002) (ReplayFast.packedGroup 5 0x175c331806b0b16011c29f869d00521cb429183f70c5a009437b8701023e1a0c0e2822d045e100c1cf83bf089e01640c581771136192c2c38485119a12745bf4029812e175c5a387d30026184c06b8c830dee033a013c65708220354245811f07ba15dc34386f7173a00d4629815b06a20ec2012c6ff0a762032011cb83005100761a888470052104400e86d11f45005e208809706ce003c2cc80f11b9606b40318bc70f161b442c7865308c206740c48147002a21ec693801706d6044c0348223017d008619e805b0079004600d8157007a00dc75e803e800700340438011000e000c0024011801a021c00880070006006400fc9d9009100460068073010e002c00a80070036025c2eb803d0006015c37c83291992243c4888909071221c40088cc510f2213c646866900ea073c2a884730006015c00d80970bae00f403580330092163c2088bc7006e116c05780c3003a055c05083ad017a085410c821b025e219408884e9048204d40b785ae803b0b743d980b105750006000808e80130004004401b8002014a00cc00100a10056007800d0016020c00280570002014c01f80970bba00cc37c803d19921e8c4878389116e2f74074800100a6025c773803e8023075c73a400f801a03440434001801a000406280868003021c00680d10002003401f8061003e198c043801501e61e8402b8049003200a43888657001e004442d8887113e232c475801d04b2008c134825f005a018415a825900e6025c2e9839502ae00941d08033171e02d421a801b05da03041f6803710da00840fb807506ae009a011c00d00c2015c3d08001010e005400f86630092006401487110cae01cc0078011110e227c46588eb003a096404b803f10b603cc0ab8033004600b61908079066e02ac01b80278cae03c4026803b0b32029c7488de280470ad42e98395004a0e845c780b5086a031c06083ed006e008411f81cb03b20bb2010c2b5005e116c06a80f11e660c7c03a80b903ea0744109401d812e03cc030803f00e6055c01183a10ba6015c035801d021214f427a84eb09e219042b2818b032e184c459803713b203c443c884f0b6a045407086ef00ee1f4a00ec061007e01cc0ab8023004a00cc2e9805700d6007419b80370042087c32584330b321d743488090803b01cc2e9839500c200941d0806b171e02d4063821f036e00dc00e855910321664021804708fa1a7425d40238742174c0ca804b0192045c03d40218066015c03082af0e6601b2008c087002a03cc0068061009200640398029001e055c1d08097003e1c44000803f0ba62e2c43788550aca3a2c239803706d6150c26481c50b5e)) (q (ReplayFast.packedGroup 4 0x4c01f809f121e21c40468c310b2a00da009c5890023003400780010007021c00c89d9000d000600680010092020c03e8006800300440018049010e0c840068001007e004c00b81bd005a001a009c00d00e6006c04b85d70006012401e803700423a2c03a88b7003a243c04040018006012400880870642013400680730036025c2eb8033001e015c01e802302ae0fa444f88cb0b16011c29f869d000e195c49a8e1701aa122c0098017006e320c3258613020a000425c8523093a032a009c00f006a3682008c00d00e6006c043800f0006015c01e800b000a1be405188eb001a00f4005800f00ae025c00d80330216075403a81c50df2001400a800300920c8400b858b008e00a40184003801a021c0018449000d000e00680070006003403980870092104404b803d0036007c32b802d006e009401f8ec700220e7c00e82dd09de01046fb8fa3040a1d840094025810e025c006801b00e6175c001800f009200f4012815707d200ac07388eb038a02ec013402d812e003400d80730bae104400b81ad1b3a085c14c81bb033e1d14032861301c61bd2013c6570066015c2a8846d0b16011c34e802680530a9c6294025801a001c006803d010e1544007803300ae0094172858b006900962a884f3091602bc22d86570816158c04b801b00e6) (q (ReplayFast.packedGroup 2 0x4c002800110ea00d400a4005801e00340028083012e004c001800d0012005c005803f012a0f8a001c5890005004e2c88003801e0034001800d000e01240438411002603e4291857f0fa5005e007804480030174000401593aa0002009c7370001004616a80018092021c0088001001a006c0798061012e) (ReplayFast.packedGroup 0 0x9200340038003000a004449a800f010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464782 : (runProg 6 (evenMask 217) (s2464782,get4 s2464782 0) p2464782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h53 h58 h59 h64 h107 h108 h115 h122 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z929,Z4018,Z929,Z929⟩,Z1549,Z2369⟩,⟨⟨(R u71 Z309 71),Z3602,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1103 70),Z4087,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1710,Z2586⟩,⟨⟨Z533,Z3863,Z533,Z533⟩,⟨(R Z1318 u122 122),Z4163,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1944 70),Z2768⟩,⟨⟨(R u71 Z727 71),Z3949,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1455,(R u108 (R u107 Z2205 107) 108),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3375,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z981,Z4035,Z981,Z981⟩,Z1578,Z2411⟩,⟨⟨(R u1 Z370 1),Z3654,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1155 71),Z4105,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1752,Z2655⟩,⟨⟨Z607,Z3899,Z607,Z607⟩,Z1375,(R u71 Z1991 71),Z2796⟩,⟨⟨Z786,(R Z3968 u115 115),Z786,Z786⟩,Z1482,(R u108 Z2265 108),Z3158⟩⟩,⟨⟨⟨Z161,Z3434,Z161,Z161⟩,⟨(R (R Z1027 u5 5) u53 53),Z4052,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1615,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z431,Z3735,Z431,Z431⟩,⟨Z1196,Z4122,Z1196,Z1196⟩,(R u108 Z1836 108),Z2687⟩,⟨⟨(R u6 Z638 6),Z3915,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1392,Z2034,Z2841⟩,⟨⟨(R u65 Z837 65),Z3984,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1502,Z2313,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3514,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1069 6),Z4070,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),(R Z2537 u115 115)⟩,⟨⟨Z472,Z3784,Z472,Z472⟩,⟨(R u121 Z1258 121),(R Z4147 u115 115),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1895,Z2733⟩,⟨⟨(R u70 Z679 70),Z3933,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,(R u121 Z2109 121),Z2887⟩,⟨⟨Z876,Z4002,Z876,Z876⟩,Z1528,Z2340,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z949 u115 115),Z4023,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1562,Z2376⟩,⟨⟨(R u71 Z313 71),Z3616,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1118 7),Z4091,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,(R Z2592 u122 122)⟩,⟨⟨(R Z550 u44 44),Z3873,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1322,Z4167,Z1322,Z1322⟩,(R u70 Z1950 70),Z2780⟩,⟨⟨Z735,Z3954,Z735,Z735⟩,Z1460,(R u108 (R u107 Z2250 107) 108),(R u59 (R u57 Z3001 57) 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3382,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z987,Z4040,Z987,Z987⟩,Z1583,Z2418⟩,⟨⟨(R u65 Z399 65),Z3663,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1165,Z4109,Z1165,Z1165⟩,(R u107 Z1783 107),Z2659⟩,⟨⟨Z613,Z3903,Z613,Z613⟩,Z1379,(R u71 Z1999 71),Z2804⟩,⟨⟨Z791,Z3972,Z791,Z791⟩,Z1486,(R u108 Z2275 108),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z188,Z3441,Z188,Z188⟩,⟨Z1039,(R Z4057 u115 115),Z1039,Z1039⟩,Z1623,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z440,Z3758,Z440,Z440⟩,⟨Z1204,(R Z4135 u53 53),Z1204,Z1204⟩,Z1852,Z2691⟩,⟨⟨(R u6 Z650 6),Z3921,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1402,Z2059,(R Z2857 u115 115)⟩,⟨⟨Z849,Z3988,Z849,Z849⟩,Z1512,(R Z2325 u125 125),Z3257⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3546,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1076 6),Z4074,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1679 65),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z503,Z3823,Z503,Z503⟩,⟨Z1269,Z4151,Z1269,Z1269⟩,(R u6 Z1912 6),Z2742⟩,⟨⟨(R u7 Z694 7),Z3937,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1419,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2896⟩,⟨⟨Z884,(R Z4006 u53 53),Z884,Z884⟩,Z1532,Z2345,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3335,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,(R Z4027 u53 53),Z970,Z970⟩,Z1567,Z2381⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3620,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1139 71),(R Z4096 u115 115),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1736,Z2647⟩,⟨⟨(R u108 Z568 108),Z3877,(R u108 Z568 108),(R u108 Z568 108)⟩,Z1360,(R u7 Z1962 7),Z2784⟩,⟨⟨Z751,Z3958,Z751,Z751⟩,Z1468,(R u108 (R u107 Z2254 107) 108),(R u59 (R u57 Z3014 57) 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3401,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z998,Z4044,Z998,Z998⟩,Z1587,Z2422⟩,⟨⟨(R u65 Z408 65),Z3696,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1174,Z4114,Z1174,Z1174⟩,Z1815,Z2663⟩,⟨⟨Z622,Z3907,Z622,Z622⟩,Z1384,Z2005,Z2812⟩,⟨⟨(R u65 Z821 65),Z3976,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,(R (R Z2299 u41 41) u61 61),Z3199⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3470,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1048,Z4061,Z1048,Z1048⟩,Z1635,(R u108 Z2473 108)⟩,⟨⟨Z453,Z3762,Z453,Z453⟩,⟨Z1213,Z4139,Z1213,Z1213⟩,(R (R Z1875 u5 5) u53 53),(R Z2695 u115 115)⟩,⟨⟨(R u70 Z664 70),Z3925,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1406,(R u121 (R u107 Z2093 107) 121),Z2869⟩,⟨⟨Z856,Z3992,Z856,Z856⟩,Z1517,Z2329,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3566,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1089 70),Z4078,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1687,Z2570⟩,⟨⟨(R u107 Z510 107),Z3830,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4155 u115 115),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u6 Z1921 6),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3941,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1426,(R u108 Z2156 108),Z2902⟩,⟨⟨Z894,Z4010,Z894,Z894⟩,Z1536,Z2357,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3351,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,Z4031,Z976,Z976⟩,Z1572,Z2386⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3635,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1148 71),Z4100,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1744,Z2651⟩,⟨⟨Z596,Z3881,Z596,Z596⟩,(R Z1371 u123 123),(R u7 Z1973 7),Z2788⟩,⟨⟨Z761,Z3964,Z761,Z761⟩,(R Z1478 u125 125),(R u108 (R u107 Z2258 107) 108),Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3424,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1003,Z4048,Z1003,Z1003⟩,(R Z1611 u64 64),Z2432⟩,⟨⟨Z417,Z3712,Z417,Z417⟩,⟨Z1186,(R Z4118 u53 53),Z1186,Z1186⟩,(R Z1824 u44 44),Z2667⟩,⟨⟨(R Z630 u69 69),Z3911,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1388,Z2022,Z2834⟩,⟨⟨(R u65 Z830 65),Z3980,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,Z2304,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3495,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1057,Z4065,Z1057,Z1057⟩,Z1639,(R u121 Z2522 121)⟩,⟨⟨Z466,Z3778,Z466,Z466⟩,⟨(R u121 Z1251 121),Z4143,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1886,Z2727⟩,⟨⟨(R u70 Z673 70),(R Z3929 u53 53),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1410,(R u121 (R u107 Z2102 107) 121),(R Z2883 u64 64)⟩,⟨⟨Z868,Z3998,Z868,Z868⟩,Z1522,Z2333,Z3293⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3589,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1097 70),Z4083,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1699,Z2577⟩,⟨⟨(R u107 Z519 107),Z3859,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1300,(R Z4159 u53 53),Z1300,Z1300⟩,(R u70 Z1935 70),Z2764⟩,⟨⟨(R u71 Z720 71),Z3945,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1449 u25 25),(R u108 (R u107 Z2197 107) 108),Z2909⟩,⟨⟨Z905,Z4014,Z905,Z905⟩,Z1541,Z2361,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3320,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,Z4019,Z935,Z935⟩,Z1550,Z2371⟩,⟨⟨(R u71 Z310 71),Z3610,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1105,Z4088,Z1105,Z1105⟩,Z1716,(R Z2588 u122 122)⟩,⟨⟨Z535,Z3864,Z535,Z535⟩,⟨(R Z1319 u122 122),Z4164,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1946 70),Z2770⟩,⟨⟨(R u71 Z729 71),Z3950,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1456,(R u107 Z2209 107),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3376,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z983,Z4036,Z983,Z983⟩,Z1579,Z2412⟩,⟨⟨(R u1 Z373 1),Z3656,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1156 71),Z4106,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1758,Z2656⟩,⟨⟨Z609,Z3900,Z609,Z609⟩,Z1376,(R u71 Z1993 71),Z2797⟩,⟨⟨Z787,(R Z3969 u53 53),Z787,Z787⟩,Z1483,(R u108 Z2266 108),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z162,Z3436,Z162,Z162⟩,⟨Z1034,Z4054,Z1034,Z1034⟩,Z1617,(R Z2457 u44 44)⟩,⟨⟨Z433,Z3737,Z433,Z433⟩,⟨Z1198,Z4132,Z1198,Z1198⟩,Z1837,Z2688⟩,⟨⟨(R u6 Z641 6),Z3916,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1393,Z2035,Z2846⟩,⟨⟨Z840,Z3985,Z840,Z840⟩,Z1506,Z2317,Z3245⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3515,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1071 6),(R Z4071 u115 115),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),Z2541⟩,⟨⟨Z473,Z3789,Z473,Z473⟩,⟨(R u121 Z1260 121),(R Z4148 u53 53),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1900 u69 69),Z2736⟩,⟨⟨Z682,Z3934,Z682,Z682⟩,Z1416,Z2117,Z2888⟩,⟨⟨Z878,(R Z4003 u115 115),Z878,Z878⟩,Z1529,Z2341,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z950 u115 115),Z4024,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1564,Z2377⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3617,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1124 7),Z4093,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1727,(R Z2593 u122 122)⟩,⟨⟨(R Z551 u44 44),Z3874,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1349,(R u70 Z1951 70),Z2781⟩,⟨⟨Z739,Z3955,Z739,Z739⟩,Z1462,(R u108 (R u107 Z2251 107) 108),(R u59 (R u57 Z3003 57) 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3384,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z988,Z4041,Z988,Z988⟩,Z1584,(R u107 Z2419 107)⟩,⟨⟨(R u65 Z402 65),Z3670,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1168,Z4110,Z1168,Z1168⟩,(R Z1795 u115 115),Z2660⟩,⟨⟨Z616,Z3904,Z616,Z616⟩,Z1380,(R u71 Z2000 71),Z2805⟩,⟨⟨Z792,Z3973,Z792,Z792⟩,Z1487,Z2276,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z189,Z3443,Z189,Z189⟩,⟨Z1041,(R Z4058 u53 53),Z1041,Z1041⟩,Z1624,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z442,Z3759,Z442,Z442⟩,⟨Z1207,Z4136,Z1207,Z1207⟩,Z1854,Z2692⟩,⟨⟨(R u6 Z653 6),Z3922,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1403,Z2060,Z2859⟩,⟨⟨Z850,Z3989,Z850,Z850⟩,Z1513,(R Z2326 u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3550,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1077 6),Z4075,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1682 65),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u107 Z504 107),Z3827,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1280,Z4152,Z1280,Z1280⟩,(R u6 Z1915 6),Z2745⟩,⟨⟨(R u7 Z695 7),Z3938,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1420,(R (R Z2143 u44 44) u58 58),Z2897⟩,⟨⟨Z886,Z4007,Z886,Z886⟩,Z1533,Z2346,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3337,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,Z4028,Z973,Z973⟩,Z1569,Z2382⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3623,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1142 71),(R Z4097 u53 53),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1741,Z2648⟩,⟨⟨Z574,Z3878,Z574,Z574⟩,Z1362,(R u7 Z1965 7),Z2785⟩,⟨⟨Z752,Z3961,Z752,Z752⟩,Z1471,(R u108 (R u107 Z2255 107) 108),Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3410,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1000,Z4045,Z1000,Z1000⟩,Z1604,Z2424⟩,⟨⟨(R u65 Z409 65),Z3707,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1176,Z4115,Z1176,Z1176⟩,Z1818,Z2664⟩,⟨⟨Z625,Z3908,Z625,Z625⟩,Z1385,Z2011,Z2813⟩,⟨⟨(R u65 Z824 65),Z3977,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,(R Z2300 u61 61),Z3200⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3477,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1051 u69 69),Z4062,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1636,(R u108 Z2480 108)⟩,⟨⟨Z454,Z3763,Z454,Z454⟩,⟨Z1215,Z4140,Z1215,Z1215⟩,Z1880,(R Z2696 u115 115)⟩,⟨⟨(R u70 Z667 70),Z3926,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1407,(R u121 Z2096 121),Z2878⟩,⟨⟨Z858,Z3993,Z858,Z858⟩,Z1518,Z2330,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3568,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1091 70),Z4079,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,Z2571⟩,⟨⟨Z512,Z3831,Z512,Z512⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4156 u115 115),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u6 Z1923 6),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3942,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1427,(R u108 Z2158 108),Z2906⟩,⟨⟨Z896,Z4011,Z896,Z896⟩,Z1537,Z2358,Z3308⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3353,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z977,Z4032,Z977,Z977⟩,Z1573,Z2390⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3641,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1150 71),Z4101,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1745,Z2652⟩,⟨⟨Z599,Z3895,Z599,Z599⟩,(R Z1372 u123 123),(R u7 Z1976 7),Z2790⟩,⟨⟨Z768,Z3965,Z768,Z768⟩,(R Z1479 u125 125),(R u108 (R u107 Z2259 107) 108),(R u108 Z3097 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3425,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,Z4049,Z1004,Z1004⟩,(R Z1612 u64 64),Z2435⟩,⟨⟨Z421,Z3713,Z421,Z421⟩,⟨Z1190,Z4119,Z1190,Z1190⟩,(R Z1825 u44 44),Z2684⟩,⟨⟨(R Z631 u69 69),Z3912,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1389,Z2023,Z2835⟩,⟨⟨(R u65 Z832 65),Z3981,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1497,Z2306,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3509,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1060 6),Z4066,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1640,(R u121 Z2523 121)⟩,⟨⟨Z468,Z3780,Z468,Z468⟩,⟨(R u121 Z1252 121),Z4144,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1889,Z2729⟩,⟨⟨(R u70 Z674 70),(R Z3930 u53 53),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1411,(R u121 (R u107 Z2104 107) 121),(R Z2884 u64 64)⟩,⟨⟨Z870,Z3999,Z870,Z870⟩,Z1523,Z2334,Z3294⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3591,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1099 70),(R Z4084 u115 115),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1701,Z2579⟩,⟨⟨Z521,Z3860,Z521,Z521⟩,⟨Z1307,(R Z4160 u53 53),Z1307,Z1307⟩,(R u70 Z1938 70),Z2765⟩,⟨⟨(R u71 Z721 71),Z3946,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1450 u25 25) u61 61),(R u108 (R u107 Z2200 107) 108),Z2910⟩,⟨⟨Z907,Z4015,Z907,Z907⟩,Z1545,Z2362,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3321,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z947 u115 115),Z4020,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1560,Z2372⟩,⟨⟨(R u71 Z311 71),Z3613,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1110,Z4089,Z1110,Z1110⟩,Z1718,(R Z2589 u122 122)⟩,⟨⟨Z544,Z3866,Z544,Z544⟩,⟨(R Z1320 u122 122),Z4165,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1947 70),Z2771⟩,⟨⟨(R u71 Z730 71),Z3952,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,(R u107 Z2214 107),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3378,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z984,Z4037,Z984,Z984⟩,Z1581,(R u107 Z2414 107)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3660,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1158,(R Z4107 u115 115),Z1158,Z1158⟩,(R u107 Z1774 107),Z2657⟩,⟨⟨Z610,Z3901,Z610,Z610⟩,Z1377,(R u71 Z1994 71),Z2802⟩,⟨⟨Z789,(R Z3970 u53 53),Z789,Z789⟩,Z1484,(R u108 Z2268 108),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z164,Z3437,Z164,Z164⟩,⟨Z1035,Z4055,Z1035,Z1035⟩,Z1620,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z434,Z3739,Z434,Z434⟩,⟨Z1200,Z4133,Z1200,Z1200⟩,(R u108 Z1839 108),Z2689⟩,⟨⟨(R u6 Z647 6),Z3917,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1394,Z2040,Z2847⟩,⟨⟨Z845,Z3986,Z845,Z845⟩,Z1508,(R Z2323 u125 125),Z3246⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3524,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1073 6),(R Z4072 u53 53),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1675 65),Z2560⟩,⟨⟨Z474,Z3816,Z474,Z474⟩,⟨(R u121 Z1261 121),Z4149,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1901 u69 69),Z2738⟩,⟨⟨Z686,Z3935,Z686,Z686⟩,Z1417,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2890⟩,⟨⟨Z880,(R Z4004 u115 115),Z880,Z880⟩,Z1530,Z2342,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3331,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,Z4025,Z951,Z951⟩,Z1565,Z2378⟩,⟨⟨Z315,Z3618,Z315,Z315⟩,⟨(R u7 Z1127 7),Z4094,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1731,Z2613⟩,⟨⟨(R Z552 u44 44),Z3875,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1350,Z1952,Z2782⟩,⟨⟨Z746,Z3956,Z746,Z746⟩,Z1465,(R u108 (R u107 Z2252 107) 108),(R u59 (R u57 Z3010 57) 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3385,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z990,(R Z4042 u115 115),Z990,Z990⟩,Z1585,(R u107 Z2420 107)⟩,⟨⟨(R u65 Z403 65),Z3689,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1170,Z4111,Z1170,Z1170⟩,Z1799,Z2661⟩,⟨⟨Z618,Z3905,Z618,Z618⟩,Z1381,(R u71 Z2003 71),Z2806⟩,⟨⟨(R u1 Z798 1),Z3974,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1488,Z2280,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z190,Z3445,Z190,Z190⟩,⟨Z1043,Z4059,Z1043,Z1043⟩,Z1628,(R u108 Z2467 108)⟩,⟨⟨Z448,Z3760,Z448,Z448⟩,⟨Z1210,Z4137,Z1210,Z1210⟩,Z1857,Z2693⟩,⟨⟨Z656,Z3923,Z656,Z656⟩,Z1404,Z2061,Z2862⟩,⟨⟨Z852,Z3990,Z852,Z852⟩,Z1514,(R Z2327 u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3563,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1079,Z4076,Z1079,Z1079⟩,(R u65 Z1684 65),(R Z2567 u58 58)⟩,⟨⟨Z506,Z3828,Z506,Z506⟩,⟨(R (R Z1291 u25 25) u58 58),(R (R Z4153 u53 53) u115 115),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u6 Z1918 6),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3939,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1421,Z2150,Z2899⟩,⟨⟨Z889,Z4008,Z889,Z889⟩,Z1534,Z2348,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3339,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z974,Z4029,Z974,Z974⟩,Z1570,Z2384⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3629,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1144 71),Z4098,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1742,Z2649⟩,⟨⟨Z580,Z3879,Z580,Z580⟩,Z1365,(R u7 Z1967 7),Z2786⟩,⟨⟨Z755,Z3962,Z755,Z755⟩,(R Z1476 u125 125),(R u108 (R u107 Z2256 107) 108),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3420,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1001,Z4046,Z1001,Z1001⟩,(R Z1609 u64 64),(R u107 Z2425 107)⟩,⟨⟨(R u65 Z411 65),Z3708,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1178,Z4116,Z1178,Z1178⟩,(R Z1820 u44 44),Z2665⟩,⟨⟨(R Z627 u69 69),Z3909,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1386,Z2016,Z2814⟩,⟨⟨(R u65 Z826 65),Z3978,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1493,(R (R Z2301 u41 41) u61 61),Z3204⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3479,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1053 u69 69),Z4063,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1637,Z2485⟩,⟨⟨Z457,Z3764,Z457,Z457⟩,⟨(R u121 Z1246 121),(R Z4141 u115 115),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1881,(R Z2697 u115 115)⟩,⟨⟨(R u70 Z668 70),(R Z3927 u115 115),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1408,(R u121 Z2098 121),(R Z2880 u64 64)⟩,⟨⟨Z860,Z3994,Z860,Z860⟩,Z1519,Z2331,Z3291⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3569,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1093 70),Z4081,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1695,Z2573⟩,⟨⟨(R u107 Z513 107),Z3832,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R Z1295 u58 58),(R Z4157 u115 115),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1924 6),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3943,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,Z2161,Z2907⟩,⟨⟨Z898,Z4012,Z898,Z898⟩,Z1538,Z2359,Z3309⟩⟩⟩,⟨⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨Z979,Z4033,Z979,Z979⟩,Z1575,Z2392⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3652,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1152 71),Z4102,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1746,Z2653⟩,⟨⟨(R Z601 u5 5),Z3896,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1373 u123 123),(R u7 Z1978 7),Z2793⟩,⟨⟨Z771,Z3966,Z771,Z771⟩,(R Z1480 u125 125),(R u108 Z2261 108),(R u108 Z3098 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3427,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1006,Z4050,Z1006,Z1006⟩,(R Z1613 u64 64),Z2444⟩,⟨⟨Z424,Z3715,Z424,Z424⟩,⟨Z1193,Z4120,Z1193,Z1193⟩,(R u108 Z1827 108),Z2685⟩,⟨⟨(R Z632 u69 69),Z3913,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1390,Z2025,Z2836⟩,⟨⟨(R u65 Z834 65),Z3982,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1499,Z2309,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3510,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1063 6),Z4068,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1647 1),(R u121 Z2531 121)⟩,⟨⟨Z469,Z3782,Z469,Z469⟩,⟨(R u121 Z1255 121),Z4145,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1890,Z2730⟩,⟨⟨(R u70 Z676 70),Z3931,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1412,(R u121 (R u107 Z2106 107) 121),(R Z2885 u64 64)⟩,⟨⟨Z873,Z4000,Z873,Z873⟩,Z1525,Z2335,Z3295⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3593,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1100 70),(R Z4085 u53 53),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1704,Z2580⟩,⟨⟨Z527,Z3861,Z527,Z527⟩,⟨Z1312,(R Z4161 u53 53),Z1312,Z1312⟩,(R u70 Z1940 70),Z2766⟩,⟨⟨(R u71 Z723 71),Z3947,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1451 u25 25) u61 61),(R u108 (R u107 Z2201 107) 108),Z2911⟩,⟨⟨Z911,Z4016,Z911,Z911⟩,Z1546,Z2363,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3322,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z948 u115 115),Z4021,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1561,Z2374⟩,⟨⟨(R u71 Z312 71),Z3615,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1113 7),Z4090,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1722,(R Z2591 u122 122)⟩,⟨⟨Z548,Z3868,Z548,Z548⟩,⟨(R Z1321 u122 122),Z4166,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1949 70),(R Z2778 u53 53)⟩,⟨⟨(R u71 Z732 71),Z3953,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1459,(R (R u107 Z2222 107) u123 123),(R u59 (R u57 Z3000 57) 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3380,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z986,Z4039,Z986,Z986⟩,Z1582,Z2416⟩,⟨⟨(R u65 Z396 65),Z3661,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1163,(R Z4108 u53 53),Z1163,Z1163⟩,(R u107 Z1777 107),Z2658⟩,⟨⟨Z612,Z3902,Z612,Z612⟩,Z1378,(R u71 Z1997 71),Z2803⟩,⟨⟨Z790,Z3971,Z790,Z790⟩,Z1485,(R u108 Z2269 108),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z187,Z3439,Z187,Z187⟩,⟨Z1037,Z4056,Z1037,Z1037⟩,Z1622,(R Z2459 u64 64)⟩,⟨⟨Z437,Z3756,Z437,Z437⟩,⟨Z1202,(R Z4134 u115 115),Z1202,Z1202⟩,Z1848,Z2690⟩,⟨⟨(R u6 Z648 6),Z3918,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1395,Z2045,(R Z2855 u115 115)⟩,⟨⟨Z847,Z3987,Z847,Z847⟩,Z1511,Z2324,Z3247⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3530,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1074 6),Z4073,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1676 65),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R Z500 u43 43),Z3817,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨Z1263,Z4150,Z1263,Z1263⟩,Z1905,Z2739⟩,⟨⟨(R u7 Z688 7),Z3936,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1418,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2894⟩,⟨⟨Z882,(R Z4005 u53 53),Z882,Z882⟩,Z1531,Z2343,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,(R Z4026 u115 115),Z964,Z964⟩,Z1566,Z2379⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3619,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1130 7),Z4095,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1733,(R Z2617 u49 49)⟩,⟨⟨(R Z553 u44 44),Z3876,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1354,Z1958,Z2783⟩,⟨⟨Z749,Z3957,Z749,Z749⟩,Z1466,(R u108 (R u107 Z2253 107) 108),(R u59 (R u57 Z3012 57) 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3386,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z992,(R Z4043 u53 53),Z992,Z992⟩,Z1586,(R u107 Z2421 107)⟩,⟨⟨(R u65 Z405 65),Z3690,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1172,Z4112,Z1172,Z1172⟩,Z1803,Z2662⟩,⟨⟨Z619,Z3906,Z619,Z619⟩,Z1383,(R u71 Z2004 71),Z2811⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3975,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1490,(R (R Z2297 u41 41) u61 61),Z3198⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3454,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1045,Z4060,Z1045,Z1045⟩,Z1634,(R u108 Z2472 108)⟩,⟨⟨Z450,Z3761,Z450,Z450⟩,⟨Z1212,Z4138,Z1212,Z1212⟩,Z1863,(R Z2694 u115 115)⟩,⟨⟨(R u70 Z661 70),Z3924,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1405,Z2062,Z2863⟩,⟨⟨Z854,Z3991,Z854,Z854⟩,Z1516,(R Z2328 u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3564,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1086 70),Z4077,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1685 65),Z2568⟩,⟨⟨(R u107 Z507 107),Z3829,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z4154 u115 115),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u6 Z1920 6),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z701 7),Z3940,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1422,(R u108 Z2154 108),Z2900⟩,⟨⟨Z892,Z4009,Z892,Z892⟩,Z1535,Z2356,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3341,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z975,Z4030,Z975,Z975⟩,Z1571,Z2385⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3632,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1146 71),Z4099,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1743,Z2650⟩,⟨⟨Z590,Z3880,Z590,Z590⟩,(R Z1370 u123 123),(R u7 Z1971 7),Z2787⟩,⟨⟨Z758,Z3963,Z758,Z758⟩,(R Z1477 u125 125),(R u108 (R u107 Z2257 107) 108),(R u108 Z3095 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3422,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1002,Z4047,Z1002,Z1002⟩,(R Z1610 u64 64),(R u107 Z2427 107)⟩,⟨⟨(R u65 Z412 65),Z3710,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1181,(R Z4117 u115 115),Z1181,Z1181⟩,(R Z1823 u44 44),Z2666⟩,⟨⟨(R Z628 u69 69),Z3910,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1387,Z2019,Z2815⟩,⟨⟨(R u65 Z828 65),Z3979,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1494,Z2303,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3491,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1054 u69 69),Z4064,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1638,(R u121 Z2519 121)⟩,⟨⟨Z459,Z3776,Z459,Z459⟩,⟨(R u121 Z1249 121),(R Z4142 u53 53),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1884,(R Z2698 u115 115)⟩,⟨⟨(R u70 Z670 70),(R Z3928 u115 115),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1409,(R u121 Z2100 121),(R Z2881 u64 64)⟩,⟨⟨Z863,Z3997,Z863,Z863⟩,Z1520,Z2332,Z3292⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3570,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1095 70),Z4082,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1698,Z2574⟩,⟨⟨(R u107 Z516 107),Z3854,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1296,(R Z4158 u53 53),Z1296,Z1296⟩,(R u6 Z1925 6),Z2753⟩,⟨⟨(R u71 Z717 71),Z3944,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1431,(R Z2168 u122 122),Z2908⟩,⟨⟨Z902,Z4013,Z902,Z902⟩,Z1539,Z2360,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3373,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z980,Z4034,Z980,Z980⟩,Z1576,(R u107 Z2409 107)⟩,⟨⟨Z368,Z3653,Z368,Z368⟩,⟨(R u71 Z1153 71),Z4104,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1749,Z2654⟩,⟨⟨(R Z602 u5 5),Z3898,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1374 u123 123),(R u71 Z1988 71),Z2794⟩,⟨⟨Z781,(R Z3967 u115 115),Z781,Z781⟩,Z1481,(R u108 Z2263 108),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z141,Z3433,Z141,Z141⟩,⟨Z1009,Z4051,Z1009,Z1009⟩,Z1614,Z2450⟩,⟨⟨Z425,Z3733,Z425,Z425⟩,⟨Z1194,Z4121,Z1194,Z1194⟩,(R u108 Z1833 108),Z2686⟩,⟨⟨Z633,Z3914,Z633,Z633⟩,Z1391,Z2028,Z2840⟩,⟨⟨(R u65 Z835 65),Z3983,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1500,Z2311,Z3211⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3512,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1067 6),Z4069,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1661 u41 41) u49 49),(R u121 Z2532 121)⟩,⟨⟨Z471,Z3783,Z471,Z471⟩,⟨(R u121 Z1257 121),Z4146,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1892,Z2732⟩,⟨⟨(R u70 Z677 70),Z3932,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1414,(R u121 Z2107 121),Z2886⟩,⟨⟨Z875,Z4001,Z875,Z875⟩,Z1526,Z2336,Z3296⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3596,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1102 70),Z4086,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1707,Z2583⟩,⟨⟨Z532,Z3862,Z532,Z532⟩,⟨(R Z1317 u122 122),Z4162,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1941 70),Z2767⟩,⟨⟨(R u71 Z726 71),Z3948,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1453 u25 25) u61 61),(R u108 (R u107 Z2203 107) 108),(R u121 Z2942 121)⟩,⟨⟨Z926,Z4017,Z926,Z926⟩,Z1547,Z2365,Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464782 ok2464782)
