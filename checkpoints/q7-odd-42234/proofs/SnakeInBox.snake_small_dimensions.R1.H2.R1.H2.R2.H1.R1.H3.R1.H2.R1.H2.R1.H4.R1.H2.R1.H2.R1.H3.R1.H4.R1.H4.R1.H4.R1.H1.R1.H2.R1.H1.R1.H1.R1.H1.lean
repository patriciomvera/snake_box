import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1830173 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 4362575901) (lf 130857454854342) (lf 128658296356966)) (node (lf 1269787) (lf 4899512387) (lf 140203907735783) (lf 1269787)) (node (lf 100616656707747) (lf 14966989007) (lf 67077457805372) (lf 100616656707747)) (node (lf 11216124835161333678124) (lf 6510321693) (lf 117659019165736) (lf 11216124835161333678124))) (node (node (lf 148439304618014) (lf 69823216705591) (lf 132506789404841) (lf 148439304618014)) (node (lf 10805813397) (lf 127008023044291) (lf 9372026984762097385646) (lf 10805813397)) (node (lf 128104984289447) (lf 132506252353737) (lf 17249067201) (lf 128104984289447)) (node (lf 32989107339284) (lf 140202833862875) (lf 131953610063926) (lf 32989107339284))) (node (node (lf 86321931657363) (lf 140200551866543) (lf 129758144315562) (lf 86321931657363)) (node (lf 14966579351) (lf 8560226109437932765320) (lf 974947) (lf 14966579351)) (node (lf 129205167022243) (lf 122060287959190) (lf 3211535) (lf 129205167022243)) (node (lf 4362543145) (lf 9371954918370892693662) (lf 126456722931776) (lf 4362543145))) (node (node (lf 963857191877664914) (lf 106115691323553) (lf 130307833036972) (lf 963857191877664914)) (node (lf 11476983971) (lf 14027432139) (lf 1908921) (lf 11476983971)) (node (lf 4228243495) (lf 52233044189267) (lf 3219847) (lf 4228243495)) (node (lf 4501284810151336230938) (lf 876643) (lf 2080894) (lf 4501284810151336230938)))) (node (node (node (lf 13020446866) (lf 499757) (lf 130857387475110) (lf 139653681234026)) (node (lf 120407060603027) (lf 13691846853) (lf 140203907735727) (lf 120407060603027)) (node (lf 127005875314855) (lf 16040714443) (lf 572024230805094494) (lf 127005875314855)) (node (lf 132504104607919) (lf 123160135041180) (lf 128654135607336) (lf 132504104607919))) (node (node (lf 13825851550) (lf 106115691405495) (lf 16175145161) (lf 13825851550)) (node (lf 14832345237) (lf 1035945575865442498) (lf 508967238281003056) (lf 14832345237)) (node (lf 8560081976655523119240) (lf 6107619411) (lf 17248952513) (lf 8560081976655523119240)) (node (lf 4353683833214512447510) (lf 123710025162911) (lf 117660227125306) (lf 4353683833214512447510))) (node (node (lf 47832447000599) (lf 7084410014100092207262) (lf 7584194667) (lf 47832447000599)) (node (lf 53330676293661) (lf 120410416455883) (lf 811059) (lf 53330676293661)) (node (lf 11879686315) (lf 53332287348809) (lf 3277077) (lf 11879686315)) (node (lf 106115288719529) (lf 436900847076180000) (lf 1638472) (lf 106115288719529))) (node (node (lf 1253401) (lf 7121298999747529801888) (lf 69826572574827) (lf 1253401)) (node (lf 3020234789) (lf 14027432133) (lf 1040507) (lf 3020234789)) (node (lf 11879702695) (lf 122610245001371) (lf 117657945423896) (lf 11879702695)) (node (lf 105015911211163) (lf 59380608024612) (lf 128657222615126) (lf 105015911211163)))) (node (node (node (lf 11275534473) (lf 105565801365676) (lf 7047274537) (lf 11275534473)) (node (lf 120409073901723) (lf 113812943986883) (lf 140203773485263) (lf 120409073901723)) (node (lf 127005875364007) (lf 8781650092566125297862) (lf 141304358887615) (lf 127005875364007)) (node (lf 1080961229026328744) (lf 69825498701911) (lf 105565330604086) (lf 1080961229026328744))) (node (node (lf 5570207763) (lf 106115691372719) (lf 1925227) (lf 5570207763)) (node (lf 10805829787) (lf 128106595147973) (lf 132506789224625) (lf 10805829787)) (node (lf 10994736874783114616866) (lf 4353854988144777773126) (lf 3162371) (lf 10994736874783114616866)) (node (lf 104465886920854) (lf 140202699612375) (lf 128655343566906) (lf 104465886920854))) (node (node (lf 118207768879251) (lf 9371810785588483047582) (lf 925805) (lf 118207768879251)) (node (lf 123708011454623) (lf 129207314784459) (lf 8523800631) (lf 123708011454623)) (node (lf 11879686309) (lf 14564384969) (lf 3162411) (lf 11879686309)) (node (lf 12416639129) (lf 141302345474209) (lf 131954818023496) (lf 12416639129))) (node (node (lf 101715094462601) (lf 9445602264933327044768) (lf 69826438324327) (lf 101715094462601)) (node (lf 11275640994) (lf 15906480325) (lf 8523833451) (lf 11275640994)) (node (lf 12819226795) (lf 999920078253801626) (lf 128653061865496) (lf 12819226795)) (node (lf 103366643761306) (lf 4353927054535982596166) (lf 126458467762266) (lf 103366643761306)))) (node (node (node (lf 1417373) (lf 35738356244535) (lf 7584161865) (lf 1417373)) (node (lf 10805813403) (lf 127007486189767) (lf 9372026984762366017742) (lf 10805813403)) (node (lf 1035927981531660455) (lf 132506252353743) (lf 140754602934462) (lf 1035927981531660455)) (node (lf 483379) (lf 69825364451407) (lf 119858981978166) (lf 483379))) (node (node (lf 84672462880915) (lf 140200686117023) (lf 131407411765419) (lf 84672462880915)) (node (lf 10671579287) (lf 128107132035269) (lf 9445818464107209818288) (lf 10671579287)) (node (lf 129205167038635) (lf 122610110881991) (lf 3178765) (lf 129205167038635)) (node (lf 3825655833) (lf 140202699579599) (lf 1572928) (lf 3825655833))) (node (node (lf 118208171532435) (lf 106115691421873) (lf 132507057873101) (lf 118208171532435)) (node (lf 1008894837821505688) (lf 129207314768067) (lf 2105577) (lf 1008894837821505688)) (node (lf 15906218149) (lf 15101272217) (lf 3178833) (lf 15906218149)) (node (lf 12416524441) (lf 9445746397716005191840) (lf 1835104) (lf 12416524441))) (node (node (lf 7969822190145161576596) (lf 13624713411) (lf 132507192090855) (lf 7969822190145161576596)) (node (lf 56628003282983) (lf 5436465223) (lf 8255135803) (lf 56628003282983)) (node (lf 16040583343) (lf 6510321755) (lf 102265856147496) (lf 16040583343)) (node (lf 4362575931) (lf 131407277777095) (lf 126458870415456) (lf 4362575931))))) (node (node (node (node (lf 1335443) (lf 532541) (lf 130857454854310) (lf 131956831289446)) (node (lf 10404368998033204142098) (lf 112713432342723) (lf 132507192058063) (lf 10404368998033204142098)) (node (lf 127004935774371) (lf 16040730831) (lf 67077457805372) (lf 127004935774371)) (node (lf 106114751783085) (lf 123709890977997) (lf 119858042454056) (lf 106114751783085))) (node (node (lf 1433759) (lf 69823216705583) (lf 15638257865) (lf 1433759)) (node (lf 12684894365) (lf 127008023109831) (lf 1974385) (lf 12684894365)) (node (lf 101716705222793) (lf 1008921229322191048) (lf 141304358904001) (lf 101716705222793)) (node (lf 32989107224596) (lf 123710025195679) (lf 139650191573046) (lf 32989107224596))) (node (node (lf 10470203538) (lf 140200551866527) (lf 130857655943338) (lf 10470203538)) (node (lf 14966841503) (lf 8560262138234951729288) (lf 974931) (lf 14966841503)) (node (lf 837765199746654370) (lf 118761685827734) (lf 3244303) (lf 837765199746654370)) (node (lf 4362543129) (lf 9371950412022486253726) (lf 128655746220096) (lf 4362543129))) (node (node (lf 963870386017198226) (lf 106115557171377) (lf 131957301805228) (lf 963870386017198226)) (node (lf 93469629776035) (lf 13758980293) (lf 17248887001) (lf 93469629776035)) (node (lf 7449468967) (lf 52233044189211) (lf 105563317338136) (lf 7449468967)) (node (lf 4501275802401721630746) (lf 7181492323) (lf 119861129461846) (lf 4501275802401721630746)))) (node (node (node (lf 1122313) (lf 499741) (lf 1908841) (lf 139654083887216)) (node (lf 120409073885339) (lf 1630279) (lf 140203773485287) (lf 120409073885339)) (node (lf 100617059360931) (lf 14966972615) (lf 572024230805094462) (lf 100617059360931)) (node (lf 106114751766697) (lf 1826911) (lf 131952670539816) (lf 106114751766697))) (node (node (lf 1543675923) (lf 106115691405487) (lf 16175145129) (lf 1543675923)) (node (lf 14832607389) (lf 1646665) (lf 508966138500743216) (lf 14832607389)) (node (lf 8560118005452542083208) (lf 6107586627) (lf 17248821441) (lf 8560118005452542083208)) (node (lf 104465954168998) (lf 140202833862863) (lf 119859250413626) (lf 104465954168998))) (node (node (lf 10256777031044749778962) (lf 9371810785588751548590) (lf 893035) (lf 10256777031044749778962)) (node (lf 53330676293657) (lf 129206509478091) (lf 549504032302579762) (lf 53330676293657)) (node (lf 11611234469) (lf 53332287348761) (lf 3211543) (lf 11611234469)) (node (lf 106115288719513) (lf 436900846807679008) (lf 117661166649416) (lf 106115288719513))) (node (node (lf 18143619768341) (lf 9445602264933595545776) (lf 69826572574823) (lf 18143619768341)) (node (lf 3020234789) (lf 14832771277) (lf 1007723) (lf 3020234789)) (node (lf 12819243183) (lf 122060556427466) (lf 119856968712216) (lf 12819243183)) (node (lf 104466222637226) (lf 57181181870116) (lf 131955757547606) (lf 104466222637226)))) (node (node (node (lf 13423018121) (lf 105565801365660) (lf 62129454243913) (lf 13423018121)) (node (lf 120409073868947) (lf 118210990497987) (lf 140203773485231) (lf 120409073868947)) (node (lf 819750800968704162) (lf 62128917192777) (lf 140203773386943) (lf 819750800968704162)) (node (lf 1080969475564880044) (lf 69825498701903) (lf 109963377180726) (lf 1080969475564880044))) (node (node (lf 10134659219) (lf 106115691372703) (lf 59930565173291) (lf 10134659219)) (node (lf 10805829783) (lf 119311039013063) (lf 9445818464107210014928) (lf 10805829783)) (node (lf 102816082665643) (lf 4353854988144777773078) (lf 3195139) (lf 102816082665643)) (node (lf 1515577) (lf 122610245099679) (lf 131953878499386) (lf 1515577))) (node (node (lf 100615985504407) (lf 1581121) (lf 7584194605) (lf 100615985504407)) (node (lf 123708011454621) (lf 120410416439491) (lf 7986798679) (lf 123708011454621)) (node (lf 12685025453) (lf 14564384921) (lf 3178801) (lf 12685025453)) (node (lf 106115288604825) (lf 123709622460577) (lf 139651399532616) (lf 106115288604825))) (node (node (lf 101715094446217) (lf 9445602263833815416992) (lf 69826438324303) (lf 101715094446217)) (node (lf 11544076450) (lf 15906611405) (lf 8523833435) (lf 11544076450)) (node (lf 16040452267) (lf 120960977551514) (lf 131951596797976) (lf 16040452267)) (node (lf 104466155389082) (lf 4353927054535982596134) (lf 128657491050586) (lf 104466155389082)))) (node (node (node (lf 1679517) (lf 69823350956091) (lf 7584161833) (lf 1679517)) (node (lf 10537361557) (lf 127008023060679) (lf 9372026984762366017710) (lf 10537361557)) (node (lf 3837174995301750325284) (lf 123709085556937) (lf 140203706269886) (lf 3837174995301750325284)) (node (lf 417827) (lf 69825364451359) (lf 123157516910646) (lf 417827))) (node (node (lf 1677893651) (lf 105015911309487) (lf 130857723322570) (lf 1677893651)) (node (lf 12819095707) (lf 128107668906181) (lf 9445818464106941382832) (lf 12819095707)) (node (lf 102816082649251) (lf 119311441649815) (lf 3195149) (lf 102816082649251)) (node (lf 35737953558569) (lf 140202699579551) (lf 117660629778496) (lf 35737953558569))) (node (node (lf 118209782145171) (lf 106115691389105) (lf 132507057873069) (lf 118209782145171)) (node (lf 1008911880453079196) (lf 981897982156300482) (lf 2105561) (lf 1008911880453079196)) (node (lf 15906349229) (lf 14564270233) (lf 3285391) (lf 15906349229)) (node (lf 864792845495894168) (lf 9445746397715736690848) (lf 1884262) (lf 864792845495894168))) (node (node (lf 7969822186296669536392) (lf 13624729795) (lf 140203907735787) (lf 7969822186296669536392)) (node (lf 56628540153895) (lf 6375989319) (lf 8188166236) (lf 56628540153895)) (node (lf 8781505959783715651750) (lf 6241869901) (lf 105564391079976) (lf 8781505959783715651750)) (node (lf 4094124077) (lf 131407277777063) (lf 128657893703776) (lf 4094124077))))) (node (node (node (node (lf 1597587) (lf 4362575917) (lf 1071984270166769830) (lf 139653412798566)) (node (lf 87421711769747) (lf 13423386818) (lf 132507192058031) (lf 87421711769747)) (node (lf 100617059377319) (lf 13893198023) (lf 7248511036) (lf 100617059377319)) (node (lf 106114751783081) (lf 123709890977949) (lf 123156577386536) (lf 106114751783081))) (node (node (lf 1695903) (lf 69823216705567) (lf 15638257833) (lf 1695903)) (node (lf 14832378013) (lf 963883583378350274) (lf 62129856946281) (lf 14832378013)) (node (lf 128104984289417) (lf 1080978823360118984) (lf 141304358772929) (lf 128104984289417)) (node (lf 4353710855362368127014) (lf 123710025162959) (lf 105565599039546) (lf 4353710855362368127014))) (node (node (lf 10470228117) (lf 140200551833775) (lf 1941613) (lf 10470228117)) (node (lf 8191210140627843104918) (lf 8560262142083443769480) (lf 974899) (lf 8191210140627843104918)) (node (lf 1053937981860438178) (lf 122060220711062) (lf 3326223) (lf 1053937981860438178)) (node (lf 3825541145) (lf 1843297) (lf 131954281152576) (lf 3825541145))) (node (node (lf 963870386419859607) (lf 141300197728433) (lf 1957999) (lf 963870386419859607)) (node (lf 1351717) (lf 14832738507) (lf 17248886969) (lf 1351717)) (node (lf 7449600047) (lf 122610379350219) (lf 109961363914776) (lf 7449600047)) (node (lf 105016045559963) (lf 6913024035) (lf 123159664394326) (lf 105016045559963)))) (node (node (node (lf 40134926082057) (lf 106115557187757) (lf 7584161895) (lf 40134926082057)) (node (lf 102815008776339) (lf 56630687899719) (lf 131407411994831) (lf 102815008776339)) (node (lf 127005338427555) (lf 16040714439) (lf 572024230804963390) (lf 127005338427555)) (node (lf 132504104607913) (lf 53332690034775) (lf 139649252048936) (lf 132504104607913))) (node (node (lf 1812111379) (lf 106115691405471) (lf 15638012073) (lf 1812111379)) (node (lf 6375596055) (lf 44535120453701) (lf 141303419363561) (lf 6375596055)) (node (lf 8560118009301034123400) (lf 6107586579) (lf 141303419248833) (lf 8560118009301034123400)) (node (lf 104465954168982) (lf 140202833862815) (lf 123157785346106) (lf 104465954168982))) (node (node (lf 87421443301523) (lf 9371810785588751548574) (lf 7315742797) (lf 87421443301523)) (node (lf 106113677910169) (lf 120410282221763) (lf 8523800679) (lf 106113677910169)) (node (lf 12684992683) (lf 48934106505241) (lf 3227927) (lf 12684992683)) (node (lf 12953526455) (lf 123710025113761) (lf 126457259802696) (lf 12953526455))) (node (node (lf 3246879176145877778440) (lf 9445602264933595545760) (lf 62129856897103) (lf 3246879176145877778440)) (node (lf 335909) (lf 15906513101) (lf 1007707) (lf 335909)) (node (lf 16040468655) (lf 999920078253801626) (lf 123155503644696) (lf 16040468655)) (node (lf 104466222637210) (lf 59380607778852) (lf 139652339056726) (lf 104466222637210)))) (node (node (node (lf 13423149193) (lf 105565801250972) (lf 62129454243881) (lf 13423149193)) (node (lf 837756402579759250) (lf 127007083520195) (lf 140203773452495) (lf 837756402579759250)) (node (lf 1035923583082487970) (lf 12396644407632502292552) (lf 140754603065566) (lf 1035923583082487970)) (node (lf 1080969475564880040) (lf 69825498701855) (lf 1490998) (lf 1080969475564880040))) (node (node (lf 10403094675) (lf 140200686117047) (lf 131407546245323) (lf 10403094675)) (node (lf 12819112095) (lf 128107668906183) (lf 9445818464107210014896) (lf 12819112095)) (node (lf 102815948431523) (lf 4353827965996922093590) (lf 3219847) (lf 102815948431523)) (node (lf 4362543159) (lf 140202699612367) (lf 139650460008506) (lf 4362543159))) (node (node (lf 118208171548823) (lf 292768064666533920) (lf 893005) (lf 118208171548823)) (node (lf 123708011454617) (lf 129206509461699) (lf 7986798647) (lf 123708011454617)) (node (lf 15906250925) (lf 15101272265) (lf 3211591) (lf 15906250925)) (node (lf 12953526441) (lf 9445746397716005191888) (lf 1753174) (lf 12953526441))) (node (node (lf 101715631349897) (lf 4765294659) (lf 69826438291535) (lf 101715631349897)) (node (lf 11544101029) (lf 8707854109071898132676) (lf 8523833403) (lf 11544101029)) (node (lf 12819226791) (lf 122060489179290) (lf 139648178307096) (lf 12819226791)) (node (lf 1548349) (lf 4353900032388126785574) (lf 131956025983066) (lf 1548349)))) (node (node (node (lf 1679533) (lf 69823350956087) (lf 7047028777) (lf 1679533)) (node (lf 12684861595) (lf 118211393151171) (lf 8855513644349823500462) (lf 12684861595)) (node (lf 3837174991453258285064) (lf 132505178579145) (lf 17249067249) (lf 3837174991453258285064)) (node (lf 3959873587) (lf 123710025195735) (lf 126456051843126) (lf 3959873587))) (node (node (lf 1946361877) (lf 105015911309471) (lf 130857723322538) (lf 1946361877)) (node (lf 14966579355) (lf 8560262142083443769540) (lf 9445818463007429755056) (lf 14966579355)) (node (lf 129204361715875) (lf 122609976533143) (lf 3260685) (lf 129204361715875)) (node (lf 35737953558553) (lf 8265145767599913156766) (lf 119859653066816) (lf 35737953558553))) (node (node (lf 118209782210711) (lf 106115691389089) (lf 131957302051020) (lf 118209782210711)) (node (lf 11208532131) (lf 1053955576194228418) (lf 2105529) (lf 11208532131)) (node (lf 8707709976289488486564) (lf 1008925627905540248) (lf 3252619) (lf 8707709976289488486564)) (node (lf 1531963) (lf 9445746396616225063072) (lf 1917034) (lf 1531963))) (node (node (lf 7969822190145161576584) (lf 111063963566275) (lf 132507192090831) (lf 7969822190145161576584)) (node (lf 56628540137507) (lf 14027448523) (lf 8188166204) (lf 56628540137507)) (node (lf 1450033) (lf 6241869853) (lf 109962437656616) (lf 1450033)) (node (lf 4094124061) (lf 128108608413863) (lf 131956428636256) (lf 4094124061))))) (node (node (node (node (lf 1597603) (lf 4362575901) (lf 127558852591782) (lf 131957099724906)) (node (lf 120407194837147) (lf 13691822274) (lf 140203907735759) (lf 120407194837147)) (node (lf 127005338443943) (lf 14966972619) (lf 2089087) (lf 127005338443943)) (node (lf 132503030849705) (lf 121510666272924) (lf 126455112319016) (lf 132503030849705))) (node (node (lf 1695919) (lf 69823216672799) (lf 128108608430249) (lf 1695919)) (node (lf 12684861589) (lf 1035941177416278210) (lf 508967238281003088) (lf 12684861589)) (node (lf 8560118009301034123428) (lf 1080987069898670284) (lf 17248952545) (lf 8560118009301034123428)) (node (lf 4353710855362368126998) (lf 140202833862871) (lf 1523770) (lf 4353710855362368126998))) (node (node (lf 1237015) (lf 140200551833759) (lf 7584194667) (lf 1237015)) (node (lf 1318945) (lf 8560262142083443753096) (lf 1007699) (lf 1318945)) (node (lf 1053944579064422562) (lf 1777753) (lf 3195157) (lf 1053944579064422562)) (node (lf 35737953443865) (lf 53332690051105) (lf 139650862661696) (lf 35737953443865))) (node (node (lf 963870386419851410) (lf 141300197630113) (lf 62129856929895) (lf 963870386419851410)) (node (lf 2751766563) (lf 15906480331) (lf 140753059381432) (lf 2751766563)) (node (lf 11879702699) (lf 122610379350171) (lf 1245208) (lf 11879702699)) (node (lf 103916399583387) (lf 59380608024644) (lf 126458199326806) (lf 103916399583387)))) (node (node (node (lf 110512261243017) (lf 106115557187741) (lf 7047274569) (lf 110512261243017)) (node (lf 120407194820755) (lf 12027664488512367419458) (lf 131407411994799) (lf 120407194820755)) (node (lf 127005875298467) (lf 16040845519) (lf 141304358887647) (lf 127005875298467)) (node (lf 864788446912544936) (lf 69825498701915) (lf 102266795671606) (lf 864788446912544936))) (node (node (lf 3422724115) (lf 140200686117051) (lf 1080992019110232232) (lf 3422724115)) (node (lf 6375858207) (lf 3837319128084159971396) (lf 141303419314385) (lf 6375858207)) (node (lf 8560118009301034107016) (lf 1761367) (lf 1157564758318907584) (lf 8560118009301034107016)) (node (lf 101167352037526) (lf 122610245099727) (lf 126456320278586) (lf 101167352037526))) (node (node (lf 100615582834835) (lf 9371810785588751483038) (lf 7315742765) (lf 100615582834835)) (node (lf 123705863954585) (lf 129206375243971) (lf 8523800663) (lf 123705863954585)) (node (lf 15906218155) (lf 15101272279) (lf 3277083) (lf 15906218155)) (node (lf 12416639145) (lf 123709890961569) (lf 128656283091016) (lf 12416639145))) (node (node (lf 119307817394327) (lf 9445602264933595480224) (lf 69826572574799) (lf 119307817394327)) (node (lf 94569275629730) (lf 14832738501) (lf 1007675) (lf 94569275629730)) (node (lf 11745452199) (lf 122060556427418) (lf 126454038577176) (lf 11745452199)) (node (lf 855787295844155546) (lf 1892455) (lf 123159932829786) (lf 855787295844155546)))) (node (node (node (lf 147339658756124) (lf 1564735) (lf 57731273269289) (lf 147339658756124)) (node (lf 981871590655615122) (lf 118211393167559) (lf 140203773452463) (lf 981871590655615122)) (node (lf 1035927981128999074) (lf 123709085573321) (lf 140754603065534) (lf 1035927981128999074)) (node (lf 450611) (lf 69825364451415) (lf 117659958689846) (lf 450611))) (node (node (lf 10403111059) (lf 140200686117039) (lf 130307900137643) (lf 10403111059)) (node (lf 14966595743) (lf 119310502125705) (lf 8892402629997261095088) (lf 14966595743)) (node (lf 129204227498147) (lf 4353854987594686316566) (lf 3350935) (lf 129204227498147)) (node (lf 3825655849) (lf 140202699612319) (lf 109964048269376) (lf 3825655849))) (node (node (lf 118209782161559) (lf 292766964886405152) (lf 892973) (lf 118209782161559)) (node (lf 864779649745649816) (lf 129207314800843) (lf 7986667575) (lf 864779649745649816)) (node (lf 12684992677) (lf 123709622395033) (lf 3342663) (lf 12684992677)) (node (lf 12953526425) (lf 8302034753247350751392) (lf 1785946) (lf 12953526425))) (node (node (lf 6789122479188201341064) (lf 13356277955) (lf 69826438291503) (lf 6789122479188201341064)) (node (lf 1368103) (lf 1695823) (lf 8255266875) (lf 1368103)) (node (lf 16040452263) (lf 1810525) (lf 100066832859176) (lf 16040452263)) (node (lf 4362575931) (lf 4353927054535982366758) (lf 139652607492186) (lf 4362575931)))) (node (node (node (lf 13691617436) (lf 69823350956063) (lf 16175145191) (lf 13691617436)) (node (lf 14832345243) (lf 127007486173379) (lf 9372026984762365821102) (lf 14832345243)) (node (lf 97318121824393) (lf 132506252353741) (lf 17249067233) (lf 97318121824393)) (node (lf 32989107339300) (lf 123710025195727) (lf 128655075131446) (lf 32989107339300))) (node (node (lf 1243008891927830546) (lf 140200551866551) (lf 1071986469458493610) (lf 1243008891927830546)) (node (lf 12819095703) (lf 7969930299079227113608) (lf 1007735) (lf 12819095703)) (node (lf 129205167055019) (lf 122060287959238) (lf 3162383) (lf 129205167055019)) (node (lf 31339772715033) (lf 9371954918371161129118) (lf 123158187999296) (lf 31339772715033))) (node (node (lf 819742003801809042) (lf 141300197744825) (lf 131957302050988) (lf 819742003801809042)) (node (lf 11476967587) (lf 5436448837) (lf 1908953) (lf 11476967587)) (node (lf 7449468971) (lf 1794139) (lf 3187075) (lf 7449468971)) (node (lf 4501284810151336230954) (lf 843875) (lf 1966192) (lf 4501284810151336230954))) (node (node (lf 7969822190145161560200) (lf 1613893) (lf 132507192090799) (lf 7969822190145161560200)) (node (lf 96218610196643) (lf 14027448519) (lf 8188035132) (lf 96218610196643)) (node (lf 62126769446953) (lf 6510321741) (lf 1376296) (lf 62126769446953)) (node (lf 499771) (lf 131407143297191) (lf 139653010145376) (lf 499771))))))
set_option maxRecDepth 524288 in
private def p1830173 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe2c0e4c33f05161a42090c0b101320362037c1c9035604242ed877300de102c09084e7081e10342e485df06aa0d6c0c6876e824304842ea81c9035604242ed868b020a1d942f084cd0eb501be3b981210baa072434581ab020a1d942f081090bb604043b387710eee177c215818d09ce09ac03780a3041a03640798355002604ba3bbc1c90d1606ac07b81090bb604143b2875d0bc11dd622884fc8ee704842ea81c90d1606ac08287650bc204242ed80b30ee21d9c138818d081a177a3b8c1210baa072434581ab020a1d942f081090bb61d9c138817d031a177c235876d88a212a23b3c4cd03921d6a090c1c90d1606ac08287650bc204242ed80f70ece172420781c90d16015c0d580f70212176c08287650bc2040402e8767002613343b6834f0242136c1ef83f308ca11ac23885df0bba063425a812f08b603ca090c4e302421dbe138826b014603623b6c76f09ce14a43b6476f88561db63ae85de8ecf133421683510ecd1dae1a3834b069a17642e4852b0ed310b427347658a421d923b3c3df09ce14a42ef846b081a0fca3b2c5170a321d8e18780c100511d8619485d68ebf14b419084ba88bf07cc0f5809d0c65117622e801d08bd1d761ef84cd08d60fca3adc5290a5614842ef85d90bc213a4371868708d6085c2ed8759821206aa30ec61d0a161d5e10d85908eab1d5426884d70bd91d562cb84cf0b451d4e30284cf0bcd093608781b084970934011824a8ea30a9417f830d096d1d3e189846708261d3622484a6846708cc02981ac8e9713541f184ca8e9316c40fc85c28e8f0bb41914745891200a23a1c19d09aa18fa3a0c4890482145a39fc2470a311cf60cc81970b1d1cee1ef83e10c011ce607683e88a7f157c29f473784f20b7239ac199033d1cce26983308e6301f403f803300cd1cbe0cb86408d9b13ac36646e389d21b8a396c4e909f50f261a583c88e5707e4280472981960952393c4f50c391c9627486c68dd3001401b86e88e4713c42854721806e07b2370c17f0dc11c7e10d850a8a87150c010471d88e2142238dc2210a191c66194838d06651c5e00280930dd11c5610185048d8b13ac362471389de1b3a337c4ef0cdd1c4607081448e1f03b408e470d801a0472385c45109f51c2623383e307e11c1e0cb819e8e0b12a423285168e0703b432c46f589e21bd21e4c0cb07911c060cb84ca8dff03b40cf43ed81da0fb237ec3df09951b2626986c88df7011401c463189ae18c237cc44b07d11bde23283f08deb11a428446f387c2111c1f446f188ca1452377c1cf035d1bb608784088dd70b741b546e985ba0dd2373c2dd06e51b9623883f08dc70e4428446e1862612aa36fc47107e51b6e27586da8dbb08640d346db889613f2299c5610a6518a631480208db301240d446d78626129a36ac197034d1b4e01e81a08da307dc12a45398a72005a367c1ff09fd1afe08486be8d9b112c27d46cb89d613ea364c28d06611b1e10184fe8d8b112427d46c388960f9a109c27905c60a1a108c21300320842360c485021a100a35fc1c903551af628a85190472195a354c2a30d511aee17782868d73121425d46b78d6e173420e85868d6f103c208857c8d6b0c2417e84ba8d6708d428c46b186ae0f6a357c2990801193e242864e8d5b12f40b684b28d5713d428646a989061002353c2210d0d1a9610e850a8d4711ec32446a189a208742864545851a0fc229bc0210a6e151234fc1ff03c11a7610b86868d37085c2864697899a1a5a34cc09303e51a5e23a85088d2b11ac284469384060952348c46b0d1f0f7c1f8468d87be0fd2345c22903591a2608484028d0f0e44342c4cf0a191a0e1dc8681892a145233fc29b080119f60ba80288cf70e9c28c4679873a0d0233bc19d034919d623785088ce706341384671872e1432337c1f909fd19b61d782d706e919ae24085168cd304240d7466787160d02332c3b30689198e23284028cc30b641ba465f83aa0634096465d86f213fa32dc19903fe067a32cc3df07d1195e186864a8cab125c18680288ca70504221465182061094203464f890600a2326c44b0c31192e0bc80288c93147428a464788ce17e2322c2e706e518ee07d83f285ab0b5427585fa8c5f090c1dd851a85ab18bc16a813f028204e427484ed0bfe17bc16c82d705a20024014801f0c76024c12180ab03d918ee31782d5027e050427484ed0bfe17bc16c863b0012190e049836e8c8301240d3463f81f60692318c049066518be318862f05aa04fc09c84ed0bde0244045863b0c5a007c1b5863d85e610ea317c63d06ea18ba31ec2d5027e18bc318863b876e18de1da802885ab13a42ff86370c5a110c16a84ed0bde0b5c0148639848207ca31bc4e90bfe0b5412181f285ab0b5404e862f012218cc31686308c6710f4221815b05ce007a16ac2d5012618ba16ac1eb017618cc21e844305ce0b54004862f01160b5c00f802902b218d60ba80e285ab0b6416a85ef005213cc12085fe8c6702ec0bc8029092218c627485fe8c5f13b42f7462d892618ae24880288c53150429ac0170a6a14ea313c46707e5189616c84408a63000400b85310abe14e2311c14f03d5188616b861f876a0daa30ec4d10442142a30dc4510c33080c27e461785360cfa30ac4d307e1184e169827c8c231504010460f84f210ea306c0570685) (ReplayFast.packedGroup 6 0xf3c2ed818500c6102c0ea826b04e2083420c85df0c9e02c4066842680df018c00585c908321132005c00b031a177c227826303ea0f4c13281850676018c205806f0b2a114427383550bb20c742f0848b0efd002e1e9800a889f0f4c031840b03aa09b4273879506aa1df21e9c5210a56178419d85d900de1654268826507ca113a18ec4d106a2113a132c0630bb61d1413281f5041e083400f840b081a177c0c6831d097a116436d85dc84cb1d140ea86f704d50616031818504ca17241e785db0b92102c0ea84e7080210642ef818d096a12ec13883d305fe1d1a1e7c40f00c509960c28063081601bc2ca8265079e063413186630ef61e542ea85670f22100a1e7c185001707543bd800a84cb018c2058265031a0f3c331426588e6061603184a5031a061413285df0f321d1625286f7831a198e2ef8063081a176a1e7c403020e0f3a2a0c3970bad129603185290bbe1e240ea877687cb0f9414d8762889f1b8c2ea433b889e12940c6833b0bbd14ee04c826c86771194031840b00de16540ea833b0a2e17542f0846b0bb6100c07b84190b921e5437b44a580c6113c232840b0a76083c106801f00da177c25281f50a2e1e3a005c5d50f2a002a29dc44f08e70754135444f8e8a113629485de804313a41058473004215042b0853b0cc6113c22680168e8b11940318745030a099429085e108d61e642ed43cf8806100413383ce8f33102c201840104ce1e241e7c299052a0f3a3a2c063094a1d140fa85210f1f14cc2f0474588ca14842f0846b0bb6018c20581d504d2100c20081070e8a1e2620c85c88e8b0a6401480b103d91c8605e81ec8a7f116422d801e870314fc010420b8702082c27f466389fa13ec105820906fe005a0b1c16502c60692316c03d041606821e7c02903da023604680088393112427e40c786f2175a031c06f0b2a07540e480c70cc618b42f080630bbe06341358271041e083400f85d509ae06342ea81d509ce01b423284e90a121b8c1c583970bb2175c1e783d306d60b9c25e44ab87a612f2036c4b505da12ea031c1d5018e18b42f0866300de16540e485d509ae018c273845109561b8c2ec83590ace004c0dc872103ea12a40be806c8e431e7413544ab80de165433181d5018e1144273862d0bc207242ea80630b92119423585db080603dc25585d906b21bde1e58566895713a41898787095609aa316c0c7039217540ea80630b9201bc2ca85170a320c3c31685df031a1d14348c0b704e118b628b8519061e119431684510bb6125c01480b70f3a09c2331c0c700de16540e485d509ae018c2e484250856176c2ef828d0c5a1a442f0462d851a0f7c26b86f70a2d031e03785950392175426b85210a5617842ec86e30a4217840e485d500c6172429485df00de16540ea846508d611a42ed85dd084a100420180f7020e040c1e585670f12031a1e5c19709ae01243c740c78a42178429585d9072214a42ef8313069218b400486630e42136c03c80c7079518b614f827b005210ec066844504d212ae0be84aa83930754031879b0392177c215818d09ce09ac138834f06a608340908427802607cc3b8812e839307543cd842700c6172422881c909ce0d3c36b85d88393018c03785950b92109c3cd862d0bc2075422884e909a210942ed87990bb20d3c3c3826b04da06140688029074a07223cec17d095118b63cd842700c6172428b8519074e0eec2ec862d06261d363a685dc8f37109c03185c90a5214ac2ef85d90f330c4c22884a6884f075423287990676177c215818d096a09ac25d820f041a0bb400f433b88ca145c2f081d508d611a42ed85dd084a139c2008403069e0d4c19d845f0542040c21381e700121bee10786fa8f33119429085290bc2177c23584e90bb61094200840305460a8408381030052002404681ed03ea1dd2299c4e909f90006299800080c70754031476b86f21b12382c13f03d5109e3be826c80c71e642b3876b031a177c0be806f0b2a109c031842d09ce0d542ec84510f361c142f0479b831a177c26b87910dc6119423584030bb51dae213879900c6002e03785950ace09ac0dc8271018e07d4024842d0ed6002c036479980c61e523cbc4470bb91e56216879386b6139a3c1c0350136010a3b8c0df01e5099e07081ea80c71ddc031806f0b2a109c21682668cc71dc40044267831a177c13384d70a4214ac2f085d90f06176c3c685670f22198c37147918092135c07b81970f1f06e40d4478d801e0d6c03e478b89da1d9e1bc84fa80db065c3b3812e8017002c03647778eee1e260fa85210a5217842ef84e90ee91e160d480e501ee049a3bbc42d0a561e143bb477f8bba13ac27e40638f120994213832f00de1c840318267001e0d6c3bf87308f1310b4213832f0a42178403785290bbe13a4228878500ca02cc134878783ea13f23b5c76b0ace1e16007812f025a03740798157029607aa3c1c46b09ae14ac37185d88f03122c28d477f817207b23adc4650801109e2ea875b0bb60a6c213876386a20d0a213c5d50eb6176c1f2c42705360d442038401067e041c3b140fd89aa03f41f283f28efb04840f6477b885a0d442734779828207aa3bbc1ed024209a23b9c29306851dc601a81ec8ecf03940cf476581ba03ca3adc06f0b2a13542ea842d06a2139c29485210bbe178423584e90a12)) (q (ReplayFast.packedGroup 6 0x6fe0df87428c2b100420384850225156626886668aaf13a430d455584060682229c28d07c6114a2a7c0ed083609d22a4c423054914f611785210a3114de20783df051a1852298c0bb049113260de846f89ae190222bc0b701b5114e2338614840b115c1028504882f006c00c8460862b134c18a43f588520b1a18ac28d082e0fd216fc32105890ab613b82a8851f0c841ee428183da05340f9427587d213240cf41c3816e035a0d1c4ef05aa16b20cdc36f02c30dd405582e5003d02be1ef840d099a11ac1f884e908d6133428482fb0336142c0b080af081a0f7c22884a7070214dc2ac855707ce0bec13a82df051e0e4418a419b88d610341ef8451094e0ab41f3416182c2198a01ec0b900bd00ee10181c30346067c01e803b0992066c1f483eb08aa115c140853088670f8c313439981aa01fa17bc3990d2d098e23c8402805b00b42ef422581da1bca105c5090dea11ac300413181a209ba00bc01703ba00842c6865903fe03a40e085c70a521dd430540e984ae1632010c017004216140748529038e16fa074c0210bfa00b60ff84f50ee900862bf801701d200843558391071613d40ef81b70059008627a850d038a13d4105802081d3086c2dc82210a5204c41c5839103be1c4c1c9837f01d104c627a820b03fe1c4c27e837f0bbe114c33a862881d303a4098422384361aaa0fec555051d057e1a8861681d307140af80e90a69078e1b580bd06e5072e08581aa82bf06640fe86d282630894111861081d7115c07540e7833a1e82041c2e1064500c60fc8728802f176400b85d706f21c4a00bc5e10bb2005c2bf81dd0cb200b40db81c1038a16542dc85670396098a016c20b0a1a00861c983950e260dfc074853502be184200bc57f03ba196400b81c5043608842ca85b90ace072c2ea839104360884111822503fe1c4c10584fd06fe111422b85350c22142401082f6802f0d7c00b81ff033218b4074873504460894389837f005a078c316837f0a720e041c9853d01ce020c098401786be07fc39a80e7033206840748223044a1c4c10584fd06fe00b429c80170a7a152401f80310996078c219813085ef16542dc85dd039a119417b869708de176c2ef841f080212cc21d84e705c20acc19141df8b2a159c3dc85d481070084284402d833203a40d08017005a153c041415f8a1606640ff815f03bd1ee61a987aa8f6f17f423485fa8f6b086c3d847b381c2050a333c1a70a1a011c33341cb83ae0d4c0e58057068206b41d7823100511ec60fb84268a87171c10c85a283f70a8c0144163834e058c2a1804a81d307ec07487348f5f0d441634137826e10f23d6c47908011eae02b83408f53015c0d640cb82fe032a3d3c1cd0b7d1e9607d86de8f47181c18985ce869317641a485c88f4308840d34629844a088c314479f838a1cd23cec5e10a9b133c2ea45438a9a150a3cdc5d90bae0e342ea47578bd2122c2f341c783ee071a2f7c7570f3617bc1cb85e48f370e3c1c885e28eaf17fc2f6838d0bed1cde3ab87368f330ee43cac3bb00511e460a0845e8f1f05cc0bb80e28f1b043420447898a7e10ea3bfc027060e110c0a581428efb13bc27585b080cb0304032477b89da13ac2f946df87c6133436f47778bf60de42f94771843608842c847578a1a1c0c3ab47458e8a1d9622586088ec71c0c3aec5a10dea167a3adc0bd01291d1639986088d871cec36147378b4a1a842c7473387c20f9a38dc4510896181a381c4d10e35196e01183c08cb313bc27485b48c8f191c2fd463f8ad601242cc45ab80b606b22b0c4ed09de16aa2afc19102aa15760a4843c8ab7006c04a45518876052c23140ef81be03ba12bc0ed0cb5071e0cc81c10dfd053e16c827c829710ec0a784428197032c0e3825681df052c07741bb833a08640dd863e81d703ac32c444d82ce113200bc55b002d15362ae854c8a8f15842a3453d8abe154200bc53d002d1936275864c8dc7133c37146a789ea1a9a37bc1d90f29198e206875c846707643c641cb839608ca252c4110e0511ce0a5877085c70b8c39b444f869e0cfa226c1490325109e06581c304a909960558389030b007410a406f801e01f2005c00b045608b4014806f030a09940c6864f084212ec17f840084cb0754132433b85461022132c18500de002c1148595045e1784268822b045a00a410b842509ce065c13285d906b20d3c2b385d503721902132c4e909a2085c132833a879f0a341cb83290e6506161e7806f001608ac1168029030a17640c681d50856139c1e9835906aa004c097812d02b21d921f2c2d70875061600582290b2a08bc2f084d1042e13a428585db001608a42ca822f0bc21344115822d0052119423885dd042e1a1c28685d5071e0612180c30f060212ea1e9c4b5060612f21e7c5db0bbe002c11785e108d608a42ca84d106e3085c031431d85ae123421d42998c62159a132c2990eb60c72037c52b0bb2002c11785e10a5208a42ca84d109d201bc212822b045a00a410b82650677172428585df08ca11a43ad85dd05160c14151830b0baa110c21d8349072207a409c846306620bcc19483710bad0996274821707ca098e34385d4830b175c16b866d03d2110a037c5db001608a42ca822f0bc2134410b85290bbe11ac031c4e90a15002e031800b0b9201bc0c684190bbd01be037800b0b92) (ReplayFast.packedGroup 6 0x11f423f80288d630c84358489b88a21e2a44cc1750225225e10982c0829b02f40f98721029a051244ac4bf0d8d1976101865c9127091c014489188921eea447c2a10011223611481ec8c970c3c061864a911712ec2598155031d0546096812b02a2064a444c2ff054921a61d18868910f0754135826d0316029400f48858e82145c243802891070dbc1b5808b05a2007a440c1d1039e00420e1c3dd03860f5209ec13d005121fe24b8516895f12bc1ec487d841e083400f41c98406072243dc229035521e6187802886bf0d7c2b0865c90ef07ac0f681390116007a37cc3e10df121d60ab80f290e7145c40a81b090e3182c10e85c480cb0cf4032486f87b20f6c175832490db108c16082bd06b6004240dc1af080e206c201486b813e2102390c0c30e4117de27484ed0bed152e274860a8a8f151c2a5414382e2050a3e5c1d50a521f2a16dc30504f60b6a434c2d1003e0e14043836e90cf109420148658046009c152800500c1218e24b851a908302e44204861811607c242fc0d507b52176243851480b30164004485b817e00e2041c4b305fa020a026c04d0011216626f84d907a9215e047824d001121560e688538182030c0d64851883e2132427c3510fed2136061840308020c2c33e463585b20b440458093003e18d4004469b89d21a6a31dc4710c75212e2a48402909313a4284484785b20a92422c28d0d1d210e214832106aa199c1ea81d703aa004441ec3f5058a09dc35d4839881e1a3a41ac42906aa0af2419c2e505b915e62d985790efe16ba409c0bf049110e619f8341107e136441c882f106220cc18287f704f60b1c21c851b017e19f43f0802902e205ac4098051001e002407180f5003a056441e82dc90270cfc13d8305068220fc26e84d9106a004401e8003024e0dbc07982e50e0f00641c44439867e0d0441f8839105e136441888330fee0b1c13d830509ba1484023832f0a1e1444421802300ba015405c849d00220dbc168843906ee0e240f9801903261c1c389878588a216ca383c73d10261c1c3dd85a48e0f080c0da87850e0d210e014849302e60b7400d801d05ca08541b781eb108300dc04a483f8a32206c28a4839906e148441c483d8a3610f405f8171005120e641c84510b8a1aac2fa483b881e10342e8483989f613b438a85bc906f031c2ec48358052002402f87e1039520ce1b583770a42177c22887150b7120c6193837506d6027c1758388864f0bf41708326905f084c1ba836b013e0bbc1c4482d820a06aa415c13f08bd20a60538214904f073c0f980e10229209606088149047091440c48218772207e24885149033124c28b47a7852e0cfa161c2c3058a0ba414343a78a3e0e9c33d450f8a1e12fc3d388190772176c40f83a70a2a1244243830d067e0d442ec85df0b921d3c2ee481f8a4214742ef881d8c3616e240cc50f1032176a1d3c34f074e0d0428a833f103702fc32b481990361f86123824500511e9e28786550ba9143e3f0850f0baa0ee428c851b09b60c3419f450f8bb61f843d385210a3a137440c850f0a36206c0d680c10052042c082881d0b7212fc30c481d888a1ca438d481b89aa165240cc4d51031143e3d384db09ba13542878813102a20660d58594902f003c096481582ee00a2409c5d5068201742ca47a78baa14643ca85170912177c2518519076219ec28b84d5097e124c0bb871b1022166c0d5861b0f4d204606384fa8fc3134c2ed477f88a2129238ec4cd0e391b0e21886c28e5f06e4397449b899a0f8a24cc499004e126a36bc4190dad153e0e0854e8043141c010471d89e21c723b1c4f50ec5187627a861c8e5f135c39746e5861e1dfa1f1c3e30dc903ae20880ea8e4711c439147c1890a1f82338c4cf0ce113ce26787c085ef13cc17b470389ea1c0a407c48b08111ece0b787b28fef0c143fb403d806e00f232ac4d30bb6135c2ca8247046a08fc32a8809901216e2406c4510fe1202e24a8028901315fc0e385a68d5f1abc0144655821210943448655080d1f1e01b87c6900f088433b4707836a1c1a402c23f0355200e10e87d68f7713bc3dd4801820206aa3ffc0030085148e23d85230ffb08bc28b41a9832e06a23fdc69d04e10fce1ef83f28ff303d4071463b89a20f7c208863a8fef09ec15347f58406065c0d047f389d214323f8c4ef03f213f23f7c2d906d51fb604981f08fd711441f347e981260dca3f3c26702250ab616282ad058d1c8e26687228fcb05042204635886a056431a845e8fc70bcc055801e8fc310843efc10708051f7611c85188fb7125c11b85168fb30c8429683dc8faf065c0da81a48fab02ac04f81ee8fa7104c22947d1814209ba3e7c0a501b11f360e787cb8856139a313c48f0c4d1f2624585168f8f02e403047c587660d02394c11502ee1ca23e0c3290f811f0e07b812a8f830e5c199467189e619c23dfc38b0a311ef61b5830f08751eee0ff84fc895b146c25685188f43133400b477589e60e3c35046dd836a1b723a1c13f03e51ca60b7843c8e3f05e41284639827e18e2379c14503e11b460da82190da11b4e23487228d5713b43634675869e0d02333c5290852139a331c1130805089e0898408815b134411381a7015a14321ccc359073119060488375087207ca112c41b044918b611785188c530e8428c4627827e10f230bc4f50e3d))) (q (q (ReplayFast.packedGroup 6 0x26c46983b50a4200a443f800b000e03c421782830305234e1f687eb04f2078c1f58631013623bc45d84d909c2234c49348ef871609fc2058029061e0ebc477820b885a109410548ef9176001c3a281cd035604542118289003a0514488474584ee001c13f840b044e1cce3a288bb0b110fb63f582790c62026c31483eb07d9162645c88ee87db0e2c13f840b07da109436143ed8e3609fc205873307da1622493c1eb02ce09aa0c1c87d0306007a1f5c41f0fd609e4318842b04fe102c1f542e985d20dca492c44b094912be22587f087af12bc1eb46d98b2a1b642b3492380360a22490c44708d21b5a48fc16f02e6102248ec0ed0afd246e09981ea923308340c146f58a1a1d4c37a8870830704cc0c146f981da1be23a9c5c30d42167a318c1e30c6223e401447418a3a1d02361c8bb0ea611ac28484cd0d86180248bc8ef0e9d245604881f2922706dc36c491191a607aa487c30b061e1022486c65b021a00a2485c13501c515de2d082250aed21c643885a09187170410e859c918305040f948b78e761c6c1f3410b8052042c32d463b8bb615fc2ee863b0b29196e46180288af310ec47c84a080c322dc03043e3804e196a105c74507c623041054111822206aa016c02d0af11fae3f584230509161e2c381c70b811fae13f840b050a10a42ed87eb0bbd24262ef877f0afd241e1a485d48c53147c31445a58cb213fc0ff85b50e4a16923dec4ff03fe1b1c2d2453b83fe14ea3a4c4ff09f61d2422485b30cde17123b1c4b104e116c63b187bd0b61241601685b2920700b42d84901806e00222a1c5430b6922de06080b906d91ef637a85b28c630b5c3de41838306057209ec13d01c50abe30085cf0f4622dc15742e386de0dcc1da82e28bcf179c318856e8197159c2bf80cb0b7114ee10185a4813b027429d48ff8b261b242ce48fd83fe169a3e8c0a70fa123ee47d85948f1b00a43c68008806700cc00448fb843216e247cc43b02e6110247bc0230941141628284ff09de1e12047c08f001123d622887ba91e702bc2d048f1815e1712477c46b0a1123b62ef80af0bb5163e2d2821d0b1d1f6606887d8826f021c047801f026e0022474c1ab0012042c01448e384421652372c4ff0d9a1d22307c50b08d7183c23584690c01183e30184710c0d026e37288e30c1e237413c809b05de0ddc1448429085a23a446448eb873e0c42464c8bb119123a60038241045e23a40ca8375013e07a40f28433003d21e60b8816b02b91bce11d86f28c1f09e422088cb0c1e07a41ba80c310f123a6120863691cf04e422048dd81862372472c3b111ca195c28a48e587620cfa471c6bb013523864658139087a110416b84a091bf0d9421d830f094122fe00282d9117d236e00b85b491af0e1400f48d58b4e00b42f0425f82f2145212ec25d04be0f6a42fc52510bd1b9646d809b11ae0d9446a80c30d76001c37280288fd70f7c3f548dd804a02ec171837491b7026c177828906ee10a446cc71b0efa13ea46bc09b04261aec00288bf917e0dd2464c71b09f522fe04f80bb0129130e45f860a8137130c04d8213088207a41b944c38136130c10988c911aa00a4372836a91ab05e421d42b189aa0ac23f4c029060e1fa23a7c6090ba6182c302874f0bfd231e1a2833f06a600f2457c02d0b511f4e2dd85b70b821f4c2e248ad804e092218ac0fb062913de14e8008886703c40ae409b813610ca113c425044d10ce21988ad071622ec10988c9042e09fc2058029075e13dc3a2454d81260022219c21311921532158c0fb0865026e04d8213042e05e40ba824104760dac15888bb0716102446688d08137026c10988c911aa22bc174802906d60ebc1cf8429084610b445c88c691ab084c2a6c61f005113de2a6850c89e313dc27a84f10b6113de2da84f70c11026e109837311aa235a01ac0350135235e109837300460ba4211842d0e361eec2bc48d5804610a417448d383ea233a468c50d0bc1233e38d84fc8ab713342ed42e9850a0a24002855a85730ae4174828885630ac413b82848ecb163430287650949233626285a309aa1812461c13b01c5192e120854b848600a2261c8c30a96001c10b827f0816084c14287e505620dac061864b0052090411d878d0716233445d84c2919b22ec2868744919705e40b8843c9187001c14382130036230a261c4c3098b1334268859c8987131426186050c121d2c2d148c39186232606180bb06d9230e00188c2918f005c2da85af118b02bc2d9409b81360252050c07b00fa0284021454b8a9600941098003000e0a1c00d88c3812a0dca457c21306e51d4e361860887d71cec1f586c301da16222a5c54b000e10a4142420b91760f8c3a2875304150f8e30586030c0e17ac457875307c5230605785f90722179a45fc58d0efe181245ec60b0bd60e442fe48b7851a17a2457c603051a17422a5c8af000e0a1c109828505d20ac4211854b116d1d4e26687528a970ebc3f2838b042e22ec2a588b90416178245dc4e909d6182245cc5d509a61d4a45bc7e509320c42342c4690dc5152e305854b0d0a17aa45ac5d50ace0d2c2ec48b39166135c26a85e69167165c269859c916318642dc48af876a22b6109836a91570bbc13e48a9803e0b443c448a7817e02e40f948a582ea0942451c0b9006e019a450c52d10bd227e1188270913b) (ReplayFast.packedGroup 6 0x17642ad89250ff6176a492c1bf0a52139c1a8836f06d6251c3fb834500ba210400d8019013a08c401482d706120bf423084b28ff722e40df852909ce156c1b7836b0baa24941ad81210cb2178415a818d0ff5249645c82b5124a063416882d7064612f421a84ba8d9f169c2d2c6590d9d156e2ad852912a5156e2ad83770b49254e1bb89510b4d156e4a9855b0bc1254e0df895303aa0ad24a9c94f031a0ad24a8c66f0b71253e4a6894f07112536179894c929f02ac0528272929b0bac25e40778f0601da237c21708dd252e252857e837f06fc4a4c5df107323d42d345d38c56169a2e8c5d1015e231441c85d28ba3182c2e8846b10711d3e46b874e805b00b43d0494786de0dac3fb88c6928b235c2f0402d805a16342d181b704ad23de01288f68b6b0bcc23140e9805a03a42da48c588d6119c30447a1918a16d2315c5df101a16e22d7c5210a32145411b82390c55161e29086b2837f06fc2ed42218b0e16ba0dfc2210d4606fc2f045458f421d8a0dfc545037e169c215894092871cf426549418afe24fe0e385b8837f169c214893d085624fc39e8763037e133421589138afe16541b289130acd1d8e2938429085600540eb80d506b201f41ed8731017e1d8a49fc7a108561e7e2bf891d0ace07fc3cf47a1839a10a4215801501aa0d6403e807f07ae013c1c28042869b0d342b341bf8b02165c0df85688a8b088435184cd08560ad600b85a68443176c2a282b508561e820dfc221037d1e862d387a10bc124962ec85d50bc21b8e23886e28afb1774492857e8a8b0ad42158429081624f42ea85db117215f439d84710a89238e47185a68afb15f449285ce927b0d3c33c833f0fee21aa238c5dd08e2178215ac51d0a2a122437282b50a3224f4449842b0bb622cc0ddc5a70b7216540dd857e927b08e4014486b86d621ac1ba48ad804a22b224ec02500461272292c5250fb924ee49c886985c60daa1f2c49107c91ba6171886906d500de01b86e906ea0b941b7493985ae052a49bc2d70aa124d605a80bf00f91e1627d84ff0f0a11440fc85c48c7b0b4431e493385e60daa498c24302c20022497c0b1005124b617283748db3176c1b286d886cf0d9c140492b8912145a442c53f0511211611f8884895b176c2ea88450b910ad61d888f90dca12b424482b5005124a61228516856b0ec405f80bb056a0dd2491c5a70bba112c3f885b8856b0ad415d490b848224163c8800892071b943f048f987621452477c0510011237e09c87ec91b71c7c2a8431b87060c6c1ea48d7815e177a430c8610116234e0b881ec84df21f4115826e88ab06642d6437f86fe115439648b783a6035413948af85a21f9242dc16110b600a23f5c2d905120b5404d47e981160dd23eac2e31105162604981610cda07cc1d9813f005111de16c858887e721f443b42f985f20fc207cc0f908ee0fca04cc0b10132035a02dc05b052600223e9c31f003d1e8e30385fb0f46129a3b8c3a306dd1d6e0278008856b0d1415a83408e8b21f44464623841a188a399c08b04291c1e1b4827d00111c163f486428dcb0ed442e46c3847a08ec014468583e605ec318c091005112863f2814101c60b5c21e817709411626149827c8af30dbc1b5808b059a007a0b0c0930c860a040b081ec8aa70244272c28109c913c61068267121513960cd81ec88fb232c38242e38706235a16ac8cb05710aee3fb8344857311fc415428985ae11f421d41818702154c0c0427f85a600a213cc01d0e0d084e0ab8214812b0dd404981350266002414e809a80c3018417782e30129026e014809106e9025616a809b012a18a4417409584fe0184177828904f20a1c00282bb0572084c16a8377105e0dd41c28095004a02c42bc83db09e214ac372427f80c20bbc13c821305aa09fc205882f070a007c47388b689831dc42a143138bb20c4c2e443658afe03ec2ca42e388460a2216ac06106ca0e2c13f840b05c60b541d883af0982108c2bc86c2898301841f5c2ef05110ba643e81ee85ab0b541db83b505c601841b282ef04fe102c1448423005223e445b42d585c60184177809b05d20f8c14382890712001c21684230032237c0a287d505a909a613784e504d10ba6171806106ca0e2c177827f08160abc14488f908461cca171c06105de09e6214828880c31fac13c836b07d61fac13c8631000a09fc205806105d21d1417189230eb50ba603083eb07161fac13c863104fe102c26082e908461b0a174c02305d113063be838b055e0fb416a84250b12178216ac40b04fe0b521f6c3af076600a21f3c4cf002d0b5638d82d511b6005c4578903120a1a142d642d589820f9a157c39f03070e8c014406187da1fac13c81e307d618c404d827f0816060c03083b5076200a43e9842d084a241c46882d509d60aba468c71b11611f4e13f840b0e8a10bc26c887e84171f4c2e1406183060fb43f5827906e6022c0f183eb071618c404d80610416109446881cf1059234645d85e1119a234422bc871015e230a105c0270782115c13b800504fe102c1058745884622da105c289002a007426f84e10686010c10a807f03d6017c0b781aa80c309e40f1827f081600a41d7820b071609e40f18029061e0ebc1b9808b08ae001c002874509be13840d681ab0086018408a807f084600520c1c7eb04f20dcc04581e307d6)) (q (ReplayFast.packedGroup 6 0x1b5636a85b8906700f43a7c37510660dba2e6c5e10e9e11ac2e6449b8bb6178424d85dc905b08ec41645778aee167a3d8c7b10b891b560da86d48af715ec3d285c28ebf0cfc1a0827b0dbf00f41ba447d894211f436cc15701e919060ac80f486cb0cfc3fb836a842b07ac0adc15b04290c560ad8644835f19f40d740db8baa23d40dd875f0bb60c5406d81bb0c82002c2ee857f0bc20d9420886de8c830c5406d88f5037608a40e681ab01ee190400585dd0bc21adc36f4641845207340d681ab10b61f1c27281f305020f8c38843159172036c47a81bb0c82176c18a8529031a10ac0ea8301129e1f44441836f08b6024416a8028862b15fc2ca81b7032e0c5442d86d8862b16541ef83150b91190606d81bb045207340d583f30036007422c88af11521ca444e842b0602190247ac0db037623b62ed800b12110ac615886048c8b118c2da86448563182c30485a305621632462c281028922b6451807a8c73022c0f943e587ca024c31c48358122230401183b71262209e16c809a87cb124c09f883505b2110a06dc0db07ca188647685e087cb036c0dd85df103a13ac2ee88ad104e18841f288bf84f216d2413c827005122b612084931055209e1db87fa8ed31c84140882900711c060d6882703611b8e2868509042e11943c8428989d21c0206dc5d50ed2036c2f086e305121fa622284e91161193632685dc8fa30b5c3f4888481b71da40dd80db07820f8c39080bd0182030c13281f305020dcc10a801b014e00e43e846e38bb61b8c2ec40db83761fec06d80291122218616a845b0a7e220c1328860912313a445888758896177206dc7690bc1028e06d80a310c1213e302858d0eca129422282d48ff7008c048836f06ea0b941328279071207c4054883d0fa31f4416e800702891f4616c814100111da60dd875f8e821474372875f076e00a23afc51d0e82152e2a585188e630d643984695848a20fa2bec1d50ed106ee2ed81bb0b4d0a3e1aa828e837700b40dd83a1073e0e8c1c5857d0d291d1e027842906aa0c843e586ad80220ab2027c52b015e03540eb835910b610ac00a873100fe01f402780290086062411887d08afb00a42f088d7031214ac2be86ad015e03540eb8359085609c400a82310e611ab6009879f085612ae0ea84ab0f9515f60c4842906aa1d7c3e5847f0af91a5645c87fa8d23149c21483210d5911ee0c3847a860314a40ea818d06020f0406186908b0f12ec3a384b48377176c01681bb109e22e42c3838b0b4e177c2f084f50d29213e2c383b5076e213a40cc2371031213e29085a7005208dc28b84930bba22442ef45878a52161c45c86e5109d161e2c385a690b7075c1ad86668b0f216c29485d50b0e005c0c6842b060221541e0485b876a213e1db8029046e20fa0ddc1bb0a1e22e241fc51d125518ae23385dc837700b42d3862b0b4e06ec1c587fb8b72088c2f041bb92460ed41db81ba88f710ac25a41bb8a3a11ec28b87fb006209240b5883f085606ea41fc4b5097611143a386f712951fee4118028882b134c489414d8186053207cc4cd01f10ac620a82b08d07128c3fd43bb891623e43e486830a2a0eec41f48438916147c28a83a10756145c061883f8cfa102401481710886232c17382da895714b425546f58a0e1bd241ec09310b51d263be87488ec71d8c05741c989d6072231ac22b124d0536011814c886f10dc31a483b8a52210a21cc3a7087103e620880f8906b124c4854525875a14923fdc3ef11891f8e45f87ee8f430c8441a40e789a2039a260c1dd098109761ce825c8c03141c32c45f982b61f8a2e6c5f90c0618043d085cc8f870d0442783448bcf179c2ce405b86a20d0402d833e8f6316fc2e185b70f43111c36b43d3897a0f4c19147238bb216e43d885668dbb145428c86e5091208e2358c21d0e451a3640a812c8ba722d414c45878bc21764353859481d30d640ec84e6818b22b428d40a5814a0312018c8fb0b2a16e42b381bd0bb216e401885668103149c19086b109cd00b604081bf0d1a00b41a7825d0ba614ac27381b303aa03a212ec34f0682113c28f883e805b00b42ed40af8a560d640eb84e6805b174c346802d0b0e2512016c0810ba61a34016883b116614ac2ef80af0bc2145423284ac805b02042e9852b0d1a06fc1aa84e703aa00b4295835509ce18a4292823704ba1a7e18b80288ba7174c346c0810d3e1a32358c6b107b60f5405280b301ad1ac629383210d620f5403a883c8d3f149c2ed869f039a210c0ea81d70b2a1cf426a8913127a175234fc5db0b4e16e43d0869f0682011c1d381990bc213344a081cf0dba165234fc5a70d3e169c26485a703b225023d0c34f06b2132434fc1cf12811a362d38081037e149c273868d06b20d54009879f09570634096812f01ba21d4079827302b212aa346c0810d3e06fc29384e706b20d3c1aa87a11172176c00985b90ace17242ea828d081e250401d868d01ca1f0a3d0c527120618a234fc081037e149c2738359069e13262dc856711f616542ea819d0991156e12b857e810302044a442bb89de169a11cc351005202ec05f82bb06e90206040864909121a8c28e86e50a3200a411c89228103176c04087a10ab623d4305455b91ae02062f087fb0ab619642d385b90332086c1b780810d3d1fee3fd81d5039a249646682b48ff7) (ReplayFast.packedGroup 6 0x188415788c30d6e22e42ed847109590d1625080288587061c15a84b500da0b0c230405f80be0d1216ac4e50f8e06b202fc621117200cc3e8805f0faa04e422d82d5087a11942e885ed08fa00a41b880da8bdb149c21580e88ba31f4401488b901b61ba410b813908b610f40e5846500c5017e01988c300be00a2250c1cf105910de21b863a833717342728161011621dc0cd815b0426128400445cd803a0e0c44140a1801e0764050443f913a14fc21f44f18b9a0ac20a9c68503d607cc0a9873282f722ec466817b0ba218120bdc8cd02f512f625e844511c21c6a261c52b06aa15f405786ac852311cc00f84f1123200241488028897b1cb426141238852048c01484bb097a05cc10ac41704290a9e38f82a704a111fe2148123005211fc25d45cd88d6018a148c317052209fc47545b78746036a2bac0ef09ef18e410944158b2a065c2ea84150bb512e63b183a3046112ae293842b095603a4009449b8f8e07ca23ec5c70b46163410181b5032e1bfa22bc5c10b7614dc2db418f831e05240a981ea8873056407943f185c615e2161c15b12350ad6011802702e620540f981eb0252022c10941cb8bda072c2d142a782d612ea14bc643027604cc2bc80088473157c1354125885e0494138423183ae035439841cb8e5e15d20cdc2d90fde0b8c2fc88e682f7115c307411791e21702082c5a311e6167206dc0d901220584460800881b3008c012882680bf024411e828105c61dc2019c0db00660ec4016853d00be01ec28e86dd11ca146202fc3b10872036426d88f90a32090411f865700be08e206cc0250c5e090c41a849c80f700943fd405f86121ac2019c0db020a00cc01683af076601ec1a8862100be1f2c492407b81b600cc01683b3075e0414310805f119a0ad429481d50f96063421583530b0e004c346405f8a5207340d78029031208c43b7405180360064231403782ee110a019c10501b6072c3f4805106a200cc1d783b311da14a442d8429002200dc3b98029027608ac0c481eb10fa08343c7806c806f0ecc1d78005012600a4161863b067a1bea019c0db00a20d4401988bb039604143a9833f0682216c02a8297052600dc014871b001208ac09d878703d5014601987e90396041406d801500be0e2c1d783b3033614a423e811700a200141f6822b03120a9c0bd858709be138431a827110fa083c0f380d9059a010c03d8373067a22aa153c8cd08ca0fc2028c2a700a2002223ec029045604ec0f5847783ea11f2028c529012600a431d822b0312083c0f981730b0e137c270834304e2014406c43f191760a7628485e0833722ec466891680bf1fa40e5810501b6251c13c80f50336000c14e822d0456046407181e906ea1f0c3fb805f06a60cfa14ec19b000e00cc0e5810508ee14a406d894709ca022c463838905160a9c18682ff05e612cc205849a8337036c0e5894704f200cc08283f1045a08ac01481450336002413f829d0d61066e049819b0fd90fc6019873b0396041423b852901b6251c13c88cd02c21ca427280090116231c1c4828b053a0bcc17580290312253425c840b08ca0fc42ed447d8a66178223bc5cd0067072c08280db09ee0d4423b885b0e6e0d043d3875f007a00cc2728003045a017a23bc0db09ee1fa4082847d075e0ecc3778029045604fc41583f3102a007416880f50882196c1788477001111f61a8833f06820a5c14980330282229c014822b08fa20ac311878f81ea1e3a019c00900661624115883c89ef1fa40e5810501b6188427b8737875e0ecc014822b05711bbe1d983af0e6e162227bc0db128e09e437784f7000e05043e880f5054e038c4638119033618ea27bc4f708b21fac00444f781b613dc4a347e9801604123f2c22d0e6f08ac0144729804a008c048809b028a0b9417446ef8b12024c116822b0cda00a227bc38905a7022c1ba828385b200220e5c1050452036c0e6868b00ba16ac0d587a903960ebc19e8029102a23a40b4816f105607ac0f9887d06d2048413e8271050614a42e641cb85a6041411481cd01b61ea4345805d039606ac27b84e5024217342f0852904da18060fa853283970d4402d87a7039600a227bc3f3003a0b4444182f30fca1ca2169c0db020a0734345805d045216ac419882d100200a400482d3053a0dd41b5808b07120bac17782f30622053c24c8529031a10ac25e410589ee00b41c5860109ee04142f085db099a0ad20d7c05703a206ba082c0db09ee00b41d983af039e00a408281ab124600a42f087e9119519360c38105025906be0d787a88c0323342f086010e6d18ee46981f089ef13dc31080db1122193431d85e08c9b19341d783b30dde213e42780289123188447a88910bc123d606d864d07da230e11d82b890c312f4259816d031d15ee2e0857b0b2104061a881cf1066040441687a700ba00a23b9c00900be1dca27bc4f70bc114ce43a85328d63231c1ba44f789ee188443086b08ab3065c10e81b50ab11ac62ed85b90bba1ac42ca486181b619341d783b30ddf00a43f482d48c9b218446144f781b618840e7882d1066230c1a2c64d0b71040641981cf0dde0d143e181ad02020dd411e867d012613da461c7d10ff600a2419c1cf105a0fb238ec71d118614323a9c33f06821d7c14b88328dbf0cfc1a087f70dbd1c7638e8752915f16e42b381bd0b29)))) (q (q (q (ReplayFast.packedGroup 6 0x9aa03dc10b04fe08a40ed807b042e20c412e829709be17840f48305067e1d54156c5df0da617720f4c02d084a07a41fe83fb06210a5e016829180b60dac142c377119109fe0ed807b004e0094085802d04a2043c134804f084a07a2135c48d0ca507a61b5837504f207a43fc426986120c1437641db80f6009c085802d04d208a40ed830900b60c1411341db80f60dd404981da84bb09740164269805a042c03d8027004a094412e81db0126190c13c82650de5097618e82d7117e0daa0bdc92d0e2d01ee08587e5005a05ec212807b04ba001c01687fb121a03d400e82790dd50976016817b084a01ec01687fb00522434320862682f7042c01680ff840608b43fd407b82161f94016807b084609742f0810b031e22ec1348091012600a433e823b0812223c3aa80ff02f509a6016810b00f609740c7837506de0b9413c826505ba1bcc13d812902010976085825d012607a400487ef117e189212ec10b06ea0dbc17282d9117e0e2446580a9107a002203dc10b005a01ec101c05f0cfa195c201418f82f2127a09ac7d70b4504a60ba8408821700b4085841f026a1aa4094413582160584016841f026a00940138483009e016c3578401053e0bfc004810301c2099c0f9808b031e14a443e89330965063e20f818f02b61d4209ac02d083e04a609482030a520584016841f026a00240dd82790e52017c0148295031212142c34129805a107c09482038d82154c014412982c200b420f8135001206ec094827b01360dd4242808b08060e240b482f305d612da0ddc36b06de024402f827b001104d60b0812505a614fa094c279005a107c2038401090a20540a2809104ca07ba085c02d021605840948279026a009401381bb03b6080c0278425032211dc13487cf03ae079626c826a83b700b4004882f03370a7c3094135826a04a41bb86cd0bb904d6094802d117e0492094c10b005a190c0ed8129033600240f2836d011604d4211804f040711dc133413588ba1784142860104ce07ac09a801f05ea0c0c17f840883cb009c184805b05920c14376842510fa1f9c20441db8216190c016836b06de02440ed802903ca002416e890d003a002c07a41e5852e15e410681ea83b7042c32187ef110608343bc800882a7084c486410b821600b40a98377119206ee45f831c82a700b4085812902a505ee0bd86a50f61066e013802504fe0daa0bdc5970b360e443ae41298c8612343f789048217042c1bb88bf0251042e085815391762342094c8c9005a049606d86270051045e203840102ee127a085c161005a036c3f78009020b1e4424780288203127c11340ff8bbe1784077c4690bb9035e3db85fe8143100c08680e1122a00a204ac4090f1a038448a40818b361b5c2c9405f880e2054200405b86120c14200404f88060c34203402d8066013c28f83a10c5200b4120824300b60176372802880b7013c01983a1005a18a4121851f0a2a195c11f82410a7a097402d83550636192c18b849106120f541ed845d06ea0b8c04981e91146079404c80a1032a057407280f1000e0a1c15e840b0e361cec1f4405b809e00cc1d0851f0a2a119401686290a7a0974325849106121c6c1b5845706ee1c52027c033009e06ec1ce802c809f00cc027839d069e113c1a0805d00b614ac02f87a710760c6c014822b0251017e1ce834100ba0d943fb838305c621f404a81eb045208ac36f802901aa0bfc1ed405b8066013c1ce834f0682017c02d84290101016e0278033069e0e7402f87a706820174014805b119a113c14980d7042e229438f816b01de1d4c278842d03b2205a077c5cd0faa23842a8801902b610da06bc105073a0d0402e802902c2066c0048499117604ec0a980ff0562156408b405d812202fc272405b80b6040402e86c3021603bc2ba81ea80bf013c019839d089e0a2c1a783650fee0ddc1c1838505c60dd404a809100be1b7c06b85ed087e1adc45d876509fe080c2bd40d786ea02440bd88db0335017e019804f073a113c3fb837501220d3c1b282e3012a0e141bb87b901ae017c293843f07b622ec18c8029047607ac091c1f509fd017e019804f073a113c3fb837501220d3c1b282e306ee017c32b814b1191017e1ce844f0fee0d3c1b282e3012a0ddc0f5819b03ea22ec38d8500809f00cc02f8123024a0e7c1d1804f0e8e1882027c6210956013c20a412580be00cc295812506aa15f441d831b025208b41158029062e0f541bb84bd05c504a643e84e502c204a40f580910116126422e8290824b017c0918033024a005431084b90829061e1168028825317341f941258016017a091c0330a5608a40e6868b0356049415781cd045200cc29582d5024603541ab831b10fa09b2092c16f02d207cc13880d50f8d048e0e68229006614ac27282d50f0602bc06a83590a8a049403f405f80661884293805f073e0e8c1a2812906aa10a419084e7055a0a9c09181db00ea0a3c1b382e2824710a4153847f024504a61a2803300be0e8c1cf838b0c4222e409482af109e13a438e869b057104a61a2803300be0e8c1cf838b0c42149c21585ed002600a40c3837105860a9c452871f063e04a423d815908c10b0e0c3842b056a0b0c20b847a86e322e415c82170fe6072a1a2c03300be0e7c3108527068a0d54214832109ce220415643458066017c1cf83a3068a) (ReplayFast.packedGroup 6 0x13c04585e101b2002404980df075e00a4300863a81bf17841e083e30c02243c446811281b300140cd802901b2223c1e0408b805a028c21280f108ba108c031804f073a0e7c014822b1232022c00482a5123e1a62045c2e300c600b4027839f0052028c22e806101b209ec1b9808b003e0bd41e68063009e0e7c014822b0a56028c38d840b09c2177c138817d0bc2036c25440d98456247c13e8369059a0ba2051c02d009e01ec06f4063809e00b4031841f00f6028c00386c100520e8c04880c30e42230413281850dcd028e016804f00c6107c03d80a308f20364454808b01de0e8c08840ef840603fc01440a3805a013c03180a30046024406181008147107c03d820301460024014806780ce1a62051c41f00f6080c0028029020a121403380990a4e085425a407b86160c3c200406380c6013c1c5802d014601ec27080ef076602440618853118204ca077c02d009e018c051807b084a0e2c014890d027604d436c81eb0d8604b42f084d10aed01ee03d80230122030c460849f014101ee1018029121a04ec09a84f700f5028e0168063009e03bc09380a3026a00a4048810d00120b640f188bf087601841fc814e8147049c077804f11761c6c22e8061029a00b42118425002a018c02783c10052049419c888f067a024c01c84e1014618ec053807d008904960168063009e247c0948699001209f41b48124824f00b4031804f024e060c09ac627091e04fc2218369062a18ea093c04f07460e7401680ef00c60e2c014812707fa04cc270823b035504ce3aa812d91761c6c30c86f50b8d049e077802d08ba0184031804f123e04a434c8707024d04a60c78128824f1c6c45d81258f0e07ba082c3c1111e017a077c0ef00c6013c0168105024a0f0402f82030b12223a092c10501de013c04881118186043400482d903c609940f6410d8182030c3b4410b878207ec02f410581de018c027802d022e041401183e300ce080c34c888e820b018c027814d0051040646281f281df00b4031804f0746080c0c180ef01ff123c09f84430d320a0a077c02d00c6013c1d180df840600a403388bb122102660b681690805019e0b781730805018e016804f121e009c012806303b6043c128809880c700b4027830b061e1004183839f004e0094031831d0aa222fc178870503360022031c39f004e009422e806103360024382827904ca05143f6404f809e00b40318067083e149c241831900b612ec259815510d1026613381f50e36026206dc0ef0bbd01de3aa850a80cf018c027807700ce0dac17e885880cf018c016804f00ce0a1204dc0af0a560d54162857d002101de027802d00c60a44033c2d7091a24ea031c04f005a01dc20f80df00c6001c360802901221d3a031c04f005a01dc06f806700120fc407f80db013609ec03140db883e008c099820303d5018e07f802d00ee107c02780df00ce036c200805f080e1194242809103da085c11e81130eaa17b403181ca81ff00b403b841f009e037c03381bb06ee22ec09140df88f21f5406cc13908b610f204ac0070006008c116849f0129026645d84fc80f7037406f8403031e07aa03bc07b000e013c03b88bb005a1c6c3a78091121a0264212842301ea0074192885906ee13ea04cc0070e9e0244014810d0276243408b8203014205b40f5809902ae14ac05780f503aa04b427382b700250266003818505ba0dac1ba83850122054a03dc04f00ee00b403d845d084a019c078800901b602641f8801d1232083401480910e8a036206dc88f089d026604c807a81b3019c004842501e211741ba836f04f60b8c080813310f207ba04cc105005a108c2128015009e136426f84e110de036c06c8783115a026206cc4e50c76036206dc0db01fe1392082c02d0846013c0c2832503ea01dc45d885906ee13fa07fc1110c61036e11d80d9816a00a203dc077009e00b408b8067111e00240dd827b052a0ddc1c182e30136008c10180d908ba01ec295891910fa221c078407b809e0b8c099838506ee07ac016840308ca07d410980db00f606c40d581d110c9036e0b682b5024e076400940d9826622ec0b4810708ba03c4091815c80f71d5445d80ff0e1621c203bc04f005a01dc03d842301b21f5426c84df10de02d4014890d02b2189a06cc0db020901ee03b8141009e00b43ea801900f6085c101823d045a02440f881f50c66055c23280e302060ffc227875501fd01ee06d812502b2243203bc02d00ee108c02785cd0faa0c9406c807b0c86237c01485f90c4d03663ea8019004603642db8009107a02d402284d906b20f6a03bc04f005a17343ea80190216008c06c85b7001220f405f822d008a01dc1a986788217080c0b0807b80120b64014848f0aa101de016804f0b9a1f5400c80770eaa04e401180d90b6e002441e8217017e02d446f804503ea18cc232807b080e0a9411980ff80c6182c2e3858d08a2153a03dc75501ee018c09a85c680ef01dc101812502b621da03bc23d0b6d019e049817b0c85013e016807b083e042c1358003000e1b0407f802509061aa402786af0802040c08780e11112005412880670a5212ec130825b04b2139c0f8807706b9061600d818484d700b403d841f01fe120c02d840106ea0a7c2a640ff80f6042c016841f01fd097613c8389028a02ac3f641e98eaa0ab42f041db85ae)) (q (ReplayFast.packedGroup 6 0x44e0148113121d06c617382db036106ee1c785d8830f08b40f54143828605c40c341b1886a10020d2c47908b212dc0cec2e10875066e22c831f09650656084842104c5063e0eb835309cd052e33682d7075e0dac04f848d063a052c44285b4830b17d42fe83790d5505260a481908307171c00f85bc82cb14240b2850c82fb074c339417b80520eac40f416d8a56139a0b0c62b0bbd057634b847505f60fda0adc15503250566215865e82a70d540a94157836a1fd20a9c42905bd02ae055838680bf0cf4060805e80f70d4414d8423067e01ec02f80c10685053629583550af9051e1c8838d0b46007c2cc40a18bd2112c050413b84ee1852093c5e1003e04463b085d4821b150c260858e8217166410e85bc820317bc284409981321ae207fc3a90ce903c6140882903d9037e30e858f0a15028e02484d706961c62045c425011502862d487f10b7500de3d9803681230ef400f83c0806320dc282402386060c3c1ed401f8142007c1d0851f005a028c01880230121028600f83a10a3e00b40518031014200a2048c01f00ba0e8401688430c52147c018853101e202441b740c588b6157425a409186ee1d22011c0230051020611f85188063125c28a4023876e1cfa00fc10d005a007c24585150a421e04078805d00460204298881300620dbc1a0809109c6100a018c05d00460434016801f0f02122c28a852101e2020429880310846100c048836e8163156c2d3409184f222fc3d9843c810304ec16b831d12660242018c10d005a007c245851500ba1e043f18031054a1364200403180ba00b405185210189007e016810d003e00c406f848102be11940854031805a0204211805d003e028408680b10a32091c28a8481017623744188129058221b400780308103007c08680b10a3202ec040837706dd0206016810d01621454240871b003e14641238465010201743be814d033a02842dc80bb042e0fbc09481f7036a03fc0d280f7080e102c08040ff8caa049c3ab40b181fe1444088851d003e0174016810d105e20c40a380b0829f1e0c03c4147804a051c08288570e9d051e2118295011621b2058c51d021a20c44178111003e0284012805d005a051c082874f0162137426d878300f200c20a3c423052a0af41ad8030822303fc232851d003e042e050805d0b4e042c3d8408181021682085c71b0fe104063d8871b0f4607e409340ff803e043406fc51b048e009401680ff0201007e00f802d00460434044c6810051007e02e8023028e148412485110a3a00b4086882f021602241bb836b003e09a43f040898a3a01b200fc45d00ba0dbc1b5802900120b24044801f0222084406f411180ba00b4212811081bf065406f406d8e3601b20a6c70b0b65051e0168023021a202c28d41458daa1652070c0e1022504ee44987808223146c12381110c3d008e016810d00ba008a092c13b0b59008e011849710c61454122823709b2049209dc5fb095e16fa09bc5ad0b3608642df4135864e225a086c3b5076e00a4086802d012604d43e4852107ca2022049c425012504d60168493076e0ed41d8817502e2080c40784430846211a086c10d005a14843ed410d821a12240168851107d00c601885a6821b017401681350b8a16cc08681c70b1504d602e802d0bba169c24b84470b7207dc2a7857f020f041c433410d884a0432099c3130bbd04b62ea85df0b92114c2ed412986ea0c1413d874e80df074c037412789d6233a043c7ef06d60dbc16880870a7e04da092c51b018a080a088c51b022209140848029060a1012088c249021b125c3ef410b833600a2082c86b05ba1d3c00d88408193032412a41018a3602ec3a7837504f6100207fc0230a3602ec3a78375000e09ec11340c5892a0312078c4810c9103be122887e81bf051c21940d986ee2362051c3b50d01028629083b70fb9025603d805b06e9024e24787de8123123449b408b8212073c031c81b0eb10176027805d076e090c2a9405d809e018c28e874100b9018e031804f005a1484117853d10fe18da033c24110fd018e0278063076a00a41f2871b0bba13ac458406380c6013c016808b0122019c01484d90d010246016804f0116000c049864300520dd416b82c904b9022e120886280cf019c014802d03b6016c38d836b06ee01b636585dc80cf013c016800900ce080c431802880cf125414f840080c7013c016851f074218a4030c6810c95013e0278067074600b4030841f00c60ecc18080c30122008c42a806d08f22304331406d805a018c0308067009e0ecc04880c3083e21543aa807b071622ec03680a108ca0a72036c0230201019e016804f00c2107c03d80670d8200a2033c063005a018420f8529009e01ec02f806d07820a84101810b00ce0022036c07b030612140c486b900da0f341374061809e01841d9806310aa1d54061809101160e2c1f9828105a2191421d846510921782045c04f00c2030c04883b30046018c01681010046009424f8007012a1524050406180c2013c01681350116076c014408b805a013c0318061011604d40148135084a243c183830f063a24e408984430abe191411481cd03ce0792045c07b026a00a2030c02d01461094031804f00c21364270808b004e243c1d7810f0bc218043f3821703d1022e014890d0db218d2030c02d01461174030842500c6) (ReplayFast.packedGroup 6 0x20dc019837701a60282043c425012611e435483ed010e00a2069c4250f821aa409083ed005211e404340a1906e01744a44089874a00a2035c06b0da1019e1c683910305018603080a100ce147c0448481092e12540be81e701de00a2044c0a10a1e034c0f384930e7608ac28383a7024e132c0cc81970b4e02242ca40d38a0e0e9c093850f00c2028423280670a3e14640bc80d301de00a4248822b0e76177c30d84570c5a1acc4a140ef804a0882069c0a102f2121c351802904561cec123824312850186050806103ce124c11581730912144c38d84fd016b07d40ff81eb0b4d018605080610a3e019c2be801f0a32149435e817900520c5c01183d510be034c008838705de0afa030c3a70142141c0778179024e02d4030811b047e090c1158029090e177c30d85c102ea164205ac11704560284077817900ce147c43a853b0a060ddc1ec83d5016a1a7a08bc5a70a0e0e9c093851f003e049442188b30ac2084c37b83a7099103be28f85188143147c08b80a101de0e9c287801f0ac2141c09381298dfa176a077c51f022e03bc39e41178a2e145412081e681df02240cc85a68143028428f851503ce03bc2ca40a18142147c28b8515109a10942bf40a1836e018412b85a68113147c11f80a10102145c33d81d1075a079c1d58173029d019e09481170a3e019c122824703ce0222033c12d022e16540338161037204ea0b0c3590acd04ee39e846e82530d3c2ea811702520914123802903ce147c0928235025a0d3c1aa85a710ba082c2ed81f902761b6c2e7413b82c214da094c117042e0d64094856f0e5e1672094c51f068e0d3c1ac83550a0e049c094838b0b921bc429b412d822e090c12080290a3e079c28a8487047e085c1ac834f025a17ac2b9872f0b4104b61aa8061069e045c12182410052147c0f38515090e046c2ed85dd0b92104c09641178a0e0d3c093835506b20d1c28f811700ce04ec03085170302146424e838b03ce0eac0b98129029f126c439413b80ce045c1aa813b02fa176c2e484d308320a3438485dc8277177c09d814f0bb5061643a8502829f147c335413b80ce147c1a7835906aa061409d85a7029e24fa09dc35506b2004c28f81930afe10ac326813a8327073c2bf41858a0e049c1a383ef0f7e04a20c0c51f0e8204ea0bec51f10fe04ea033c34f0ba9018628f806100ce079a0bdc4250d11052e28e8741042a052a05cc01b063e0bbc0e1409780ba169a001c0970172000a04bc9010172025a062c263018a1eca0b6c39b043e14320b4c3210a5a026432786ae82bb07340b64125824a045a0adc52709cd053e28f81cd03d208d449481770355030e0e8809506a6015c3d4802d06861eac18580c3077d04ee0f3851882530cbc094408587be078a003c0070275010e277872a80130214004404180820022002c0050085025e00280968007000c04b414b8f32152a0a3c521103216bc4108794826b06142e241299166179c47f83330d9201242b241259046091c0bd411b8a3e045c121824102f5045e28f85190a2e124c0f34107872e165c10e85ba81f700a424686ae81d30cbc1e2838d01d222f2079c69d0d7d03a600f85f481b30de439640cf882203ec08d80ad01f205740c040bb81f606dc208870e8143201411f851f0a32145c1d683ab102902560e883530f56183405085ab012902861a9860d05461eac06181ae812b223c19e824c80f300b408280350296024c0144077825e04ac22681690326056c00e844105b604d202dc035085d014e21c80f3003a0f4a027c59b028e165a01ac02d084a014c0838689003e013c0168425024202ec0508029006a0364115801f0d5201da01ac42503b20d64074839f00b602541b5886b006a0f4403c40a1824207640168425003e009405083590bda033c1d18117025202e40a740a1803e048408280bb009e08ac00f80778bc2043409286870141014e05d8121005a007c027822b08ca05f4327805300ee04161a980550f89014e0ec80530cd1036600f804f046502ee090802d084a007c02780af01760d4c2f087cb0116057c11b823b07160cfc1a080d90542041211dc4d10b61057e0af867e8177048405d817d805a007c027808b046502ee0168425015e076400f8529031a253c180836b06de1f0435a892f005202ec0be4121805a109400f823b047a0754294818d0f82094412a814d0602253c1b7836b02421ad413880bb005109563e584ab06b9094601687c10116063429481d50f9610941a783510d52253c00980290b0e05641d983ff118e0dba124c01f0bc108f600f804f1245036600f802d009e0a8c02d88c701b20db211dc01f009e08ac47e88ce80ef17840868076846f08dc2cf42338466169a11bc5a10b3624842c942338bc2165406d8726845b0a84200422b8ef6007c45d406180c214620bac197045504660ba811884571d2c2e14221816a21ba10ac3b910b906ee0dd85d6807300e400442138e7a1bf4110415f86a2108c14d815f061e017a108c5210ff907c606a852d04e506460c8851683df062444f41e98d6614941d5802883cf0eac0f34191861e02420b5c26d04e605ac0c841e7875a00a20f2c34f021319c42ea40638212108403141e3881a11b417c84a683b720dc27d41d3891a0cea0e5c331066a0e3431f41c784761d0a078c78301e1017e1a1805f067d))) (q (q (ReplayFast.packedGroup 6 0x59c0a4401984e605540b540098092024c212808b001200c402a814d01f601d401e84db006e11942008403052a040c0208019008a006c01c801d00ee06c403c403985b6154200dc05d011e00e4032886b06de0b441c44019801201542128049011600c403a803708ca100400d801908c601da020c0cd009a01ba01bc14d0eaa00dc2f08041029a1d5401b81010bc100f60048055029a012404580310eaa00dc2f08425010600f42004083884a00240ea84e700aa0534024808b00621d5401b85e1056e020c01ec4650079020e0048075084a07542018103017e04bc0c5807708c60b9c03cc44300161eca03bc4250806040c02a829500120534024809301f6009401b843d02861ecc02e808d106e048c0f6407580aa00240ea842508f2199c29487ad031a0acc25d40558012109402a84790a521eb40c684ab0b0e0bfc25d4055884a002402a80af0092022c01885e100e6159c2ea859511c61cba039c00b00110156018804900aa017e2f780a31179015602485e1011600242ca87030016169a01ec03d008301742d38727009e142201ec037020100c60048049006e1094018818f015e14a42ef8079007900c6212815f00120124049801300620a8c014805300820ecc02a85df006e0284385405581a20152029c4ab00a5010602080d1075201561a7852b10dd010601b85df007b20dc3854031884a002404580930ca21eb4200848d0052017c1a7803d0016169c0ff8030807b19941d9803d0cc20162004c42500121eb4200848d0082017c1a7835300a901062128009080211940458049006e01cc2f040098092022c2f0842500121d5406b826301ee036a004c0410126109415082a302be00a4009800900aa0ea41a780ff00b202cc081886f09ba054202ac0490bbe178402a883700e9015601b805d0a76028427f4009812600a40458049084a11e4131810300b203fc004805d0766021c047824b0c7a02941c4400980b203fc23c815f006e20dc02a834109b601dc00487890a7e020a03bc039008a006c19184b3088a22c202ac84d017a00e407886ce8083022c0248093084a076403b840301ee040c06b80dd045a07ec1a9810500aa0d0405e80b7007201f4020811f0f12069416d40dd8bc21d5406dc5b91006165206bc5df006e2072051c05d107101de01b85e108ca11e4246802900ee01ce3aa807280eb1144396407380ea01ca03bc35300aa139c07f852e80931094245812d0146012403b40bf88e610e421e4077803e018441b85610f09012602484250916076405185df012604b405f8061003e046c26d8077120e007c41b80d70bc613b438540d78a0e049c00f88370916100414580d70662114438a80670bb1035e25f870a80ef003c07d8077126a11cc22f40a38a3a046a024c0db084a122c0bd840301ee024c05f801f0092178c1e585988093036c0308425091604b40bd8093017e012402785910b36165c1bc83c88093036c212848b012604b405f8061009216fc05185ba8093036c03084250916100c07b8093017e06f406b85e50092135c0d440d780c21094245817b08020a2c04980bf003e035c32e40db80c21094245812d02f610041458093017e007c06b85630ada19742b540d7898e12fc27681a30bc615ac1a581ca817f122c3cc83bb09b602fa069c8370d8d01de0078076818b120408d40b990ea13ea04ec09d0005014e0ea8529031a10ac0ac812f01ba014a055c1ff03ba1eec299844508f2031421e409f803a00641c34099808a00143ad81ac80e701cc284407580ba037a039c50b020e042a038c5410ba900de0698658804f108c1aa80070642216c04d801102d20a5416386bb0fb1008e1aa82c700460b12003c4290a4e0c8401b8007003a0bc44304007806e02e41aa84290a4e139c003828f00ea054c011c277050d001e01b83550852149c27380b903a20c8403086bb000e09dc01681530bee02ac038807506860f6c06d80270046222a01bc0b906aa10a429384e706421e841fa807507ba0f6c18580d7006e0264445802908f20e8c1c38019082e218201bc4290a4e0c841aa84e701720fd403a83dd01ae1e841ed830b00e201cc0e88061005a17dc16d80ab070e006404f886101ea105c06d8293075200e401482a7118200dc09e40db919a04441e187210425035e00e82f310c102e6190852708520d540088153058e09dc05c828681a701742fb405b81b6034c02d406d906e1b1202dc06d00b611940a7871b0242035c09685be8243036c1248120829f177c115861a827711243b3412d8a42046e28b884d0a29034e03085e0817f100415183410a3602fc101406d8bbe04b406d806d003e018408d80d304561b1a096c0db0bbe01b400f80610236119410881258e26169a090c22b1021046e323877706f2119c2f841178d8e07243bb40d38b8a170c23385c080b7016c06d824880b708ac02d860701a601843bb870a81a7036c304405b80b61094069806101de162c2c1889b0b0903be11285de81a7016c212840b01a611a437c858a81a7016c212858d044a182a036c6830c09016e08b806d08d6016c06980ef0c09034e23380d30d0501b6235860b00c217f400f85f506f201b208bc423085a1c6c08b858b094a180a08bc42308d6045c304801f01a7018406985f2822f108c23584670c0a007c077c0610be2034e44d86468143) (ReplayFast.packedGroup 6 0x64014803b0afe000c02e803f0bbe106c22880610bee165448e81b70c3609d42dc81f5030d006601d800d0bb6001c247848d005215fc001805d007e177c20d845100c217dc2ca801b123a06dc30d82750b7207d43f28130800f000c02e803b001a176c01f8019028204e409f8043000e100c01c8025005e10ec2da84df10b20f7405b8112805f0b2c1678029005e016407f4019807615fc001805d001a176c01f85df083601842ca85f7087a110c02882e703620b6c3198463084610240aa85c901ee06dc30d80ed0b7200643868566807f11e4293841f033610040258402801b00ec1f78023007601842f088d70a4e15fc00183ef0b2a004400285c90ace003405d403b80ba175c001859509da00ec129800b0afe00fc26a891d032e06dc3bf85df0a4601042f0404b80860b6c221403f80ba00ec2ed80570bc206ec001859509a2175c27686e30006165402e85d70bb2176c01d80570bc2012c0cb800b0afe06dc48e819f03ea00fc05a813f0086100c26c84e1083e08e202bc48b0421012e23c80d908a2177a01fc03b001601742eb8003042e08bc3f288990bc2074c084403d8b7206d40a2803d0056109c01f8547009500ee2dc805d00ad00be42582a8800f089c200400380ba175c017857f123a000c00385b9039a08a403b887b0d16178407b810f008e00ec2ea8063010a14ac00a85c900de083c04c8399069a13ca031c05d000e16e42eb84ed106e176444d84ff0bbe07d4294806e8077025403d85670b920714006841d0239001e001802f123a01742eb84ed0c36018c2b3805d0bae13b42bf861b0bbe094c02b80070b92107401d40638bbe107c0e8805706b2056a02bc5d709da034a001c05d0bae13b400185b90046034a001c02f00ba01dc310852900060202027c13b0bbd00be0e7802f00c6002c01780310bb2017441b85b90bae13b403385db0bc206ec1bf84ff040a081c29a84cd009d00c60458022805f00bc030808b0c4100be2ef845100ba175c27681da805700bc015402585da0672011c02300c217842ed84cd005a175c2dc84e90c420f7c01280310b2a0a241b086a08063149c03085e10f9a0d1c1aa834f0b92175408880710d910096030802d0bae008c1bd837d0bc2176c2dc84e90afe03e40758539099a05b417b8380804701842f087250b7100161ac802d002a075c1cc80af01aa01f401280c100460014044402b8056069a012c07f07ae0f6c04f80a90fa5008e2938359015e03540eb807d0046009449a80c104e212c4450402583ae035429380650461008e1ac80d503ae01f41cc8527004a0c6411888a107ba0c1c18583eb015209f43ff875a800b035402b818903e209c436c80a7023205c4071800511dd004621483210062053441d808300220e941d480230f5d02160a6852b06aa057404084230005020e214832100be20ec04d830b0985008e011802905e21a42001c1cd045201bc0d681ab041e000c46081c7022902060e6822900de06b40d5820d041e000c0f9816f0e2101e628c88530321019e28e80670101013e34b804e80ef084429081cd010221ec345830f104901d63ba85e080db1dd42ec405f829a009a004c0090059013e0b681650c21013635385a680031354206868f01fa021400081fc808b135437e404382de038201ac51d083e0312019c03300ee011402180350bc2007c03640458066011428385ef00ba169c0ff8532808b00dc294838b0bc2007c03c8837024900d601a8033871600dc2d785ef0bc200cc02e85a7008a14a420f80aa808b00dc1c585af00bd00d602185070bde01dc01a822500e9010e02685fc806f01142eb84ed008617bc28e80370c3604d2022c043006e007c29785e1008a013c3aa808d085600b440180f704c600d2022c08d011600ca021c38b008a020c03b86a30bde025c0418077008a00dc021838b0d46178410d85ef010e01d400b81c1099e1a4c2f283c71129021e0ca802c808700dc022838b010601dc35185e10bde010c0278755036a00b413180f7100d020e0418087011b007c02e85a70f3a005a043c431006a020e2758431106e02e203ac58500aa1602022c04500ea00dc3f885a6808b01d402e838b0bde146428a8243008a124403b808300da17f2041c78b0bad01de2fd80550bd101d603a84510bf901d6228804c80ab0e441c685e1003e175a021c055008601d40268451009a17841c885ef081600dc1c58077037e109421185810dc2172a03ac0430bde107c016404380aa0e2c00f85d709da0de402186a30171010e01b805500ea169c00f85d706f20134228804280eb007c2eb838d0716146428a8243008a121c248804d0ed617a202ac0370716015403a807700f3146428a8243090e011203bc05d0bdd01d62fe81a30c35015601b838b0b4e01542f781bf083e203445e4055806e169c0fc81a30716007c2eb807700ea115409a87bd06c6078408b8055026d01de205838b083e10942fe858502fe1bc43b6407583f20e2c35186db0bf50026004803480df07343458229013a2232033c23f0d2a211406080bd0e01015604086a31046145402a851880cb07bc014405580aa12443f0405591ee093a026c0e90bd50116048802904be1462020c19f0412033a01ec2010191006629581d701aa22dc00c40378b7e019c2dd40318bda216c003401d8b2a169c0dd87028037)) (q (ReplayFast.packedGroup 5 0x42d386a70bb1002e2ca800b0c41003614c85d48017001c01685e1000600042d380110bde1c0a003c5e1000600042d38351000e01ec262800b0f96004400b400b80f61882003c3510006073403d86670c41000e01880030b7600342ca80190002169c01286a70bc1000e01885d5000600ac2f0801f0bae0ca4006859509ae000439e80350251000e00085a7001a165410c81b509ae19dc07b802b0bc2007c2eb8329003201540fb8003000e109400581d90e6a0394203812b0516003c1a48330801700ac2f08003009200042d3800d0b2a086400f85d70e5e006400585df004615c2015c00d0b2a006400085a703ee086401880370056109c2b4402b807200641ca8393006e00342ca80010b4e08640da84d10e7a07dc0d0802b00d2058c30b4039801a165400087030b4d00de006859500320004026403580020aea018c025001a16542f084d10002169c27a810d065e1cf400c853b0b7206d42aa80ad007900be28a89290f31003601780190002169c00680310b72176c0fb80950116032a018c00b0bbd00361f7800c805f00042d38199005e00b42eb811109f217542ed84d3025100be000808b1011002e00680350002169c003800b002e001c2f0800d0002169c26885950b721e7410d80950e45002e2f0800d005e1344005402f800e178400085a709de00642dc821b0e461ed41118687071600dc0ef83530ab100a648381110baa1e6c36440258002169c00f8007106e2542011c4f903f211241bc850080370f9c2f04019800e1762006c0070002169c2dc85d9005a031c33740078b7201842f080070aae177a005c08b0b29001e00085a700c2178400185b9006217b42ca88af0ace039c035815680072024000c00d000616540cb80011166001c115805d02221cec2654001800200342ed857f0822002c0a585e100020034003800300321652005c01b000300340058023001616e400685db000e01742eb832f0456000c2ca85d90052016c2ef8797004a0aac0cb804506560cb40004029800616540a58074804b00342ed85c9081e001c02d85df02661d3200cc5dd0bb61e942bf400d800e177402e85d70456003403085d9006a013a006c0190b7201742eb80030b2a178403680030b2a00642dc85e1043a134402e85d7001a009403887f2804b000c2ca80070456156200cc02500f60062012c05d0006165408885d50032009402f885b0f36174a012c00b003715fc00380ef0bb900662e4800b0afe001c2ee83e1083a21d439c400d80c2178410e81e4800f00ec003800b004601cc003c03b00c201742fb8003001a176c01f85df000e14ac40e4007801a176c003848d091e) (q (ReplayFast.packedGroup 4 0x175c001835f0bb1000e0018005083e02bc0068007055612ac00140098012000c002841f001602bc006c0010f3e169a005c01f0bc2001420f80030a520034273800f00120d4c00585d4801f000c00085a703fe066400382ab0026159c029891d0afe07140cf400d800600042d381cd03aa165426880208017000400d85a6800b00b400283c50016000c01a80010b4e20dc0ff800d028e0612006c0010b4e00141e2800b0bb6001c15580030bc218842668021003a014c06180128017176c00382ab0051001600585d9069e000c29580070556003c2ef87cb000a0032007c06109461882006c0010b4e000c2ef87cb0f3d002e2ec85db0bae01842f085d5072e0ca445c80070556000c14683cf068e0cdc023834d01aa075c03e80150956235a003c5c90006001c0308521001616540e6823500f2146401781ab02ee1e62005c007001610b400681b70afd003600080b08017000c2908001001a002c1a884e70afa06cc058400d8006075c3c9400b8a0e049c03088b500660032003c0030002169c0058011005a001c0a688370b49001e0038011117200042d38019001e005a00cc01108521882008c0030846003c2ec80070f3a17542f080350002169c0798016801f000c1aa815c8017001c00180010b2a002c007814d004e2352007c5d50bc2) (ReplayFast.packedGroup 0 0xc0008948800700042d381ff0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1830173 : (runProg 6 (evenMask 217) (s1830173,get4 s1830173 0) p1830173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h42 h60 h64 h106 h122 h181
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have u26 := (R (R (R Z4052 u42 42) u90 90) u106 106)
  have u50 := (R (R (R Z4116 u42 42) u106 106) u114 114)
  have u62 := (R (R (R Z4121 u42 42) u106 106) u126 126)
  have good : Claims4 f s1830173 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u26 Z1493 26),(R (R Z2641 u113 113) u123 123),Z4153⟩,⟨Z580,(R u50 Z1696 50),Z2837,Z580⟩,⟨Z926,(R u71 Z1993 71),(R (R (R u62 Z3182 62) u64 64) u190 190),Z926⟩,⟨(R Z1187 u8 8),(R u62 Z2345 62),Z4038,(R Z1187 u8 8)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1547,Z2680,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z670 70),Z1786,Z2857,(R u70 Z670 70)⟩,⟨Z984,Z2054,(R u124 Z3297 124),Z984⟩,⟨(R (R (R u26 Z1292 26) u58 58) u154 154),Z2411,Z4073,(R (R (R u26 Z1292 26) u58 58) u154 154)⟩⟩,⟨⟨Z448,Z1575,(R (R Z2751 u113 113) u125 125),Z448⟩,⟨(R u71 Z730 71),Z1848,(R u57 Z2920 57),(R u71 Z730 71)⟩,⟨Z1048,(R (R Z2219 u105 105) u123 123),Z3384,Z1048⟩,⟨(R u26 Z1386 26),Z2433,Z4096,(R u26 Z1386 26)⟩⟩,⟨⟨(R Z522 u67 67),Z1621,(R (R Z2804 u114 114) u126 126),(R Z522 u67 67)⟩,⟨(R u65 Z830 65),(R u70 Z1935 70),(R u124 (R u122 Z3093 122) 124),(R u65 Z830 65)⟩,⟨(R u7 Z1127 7),Z2277,Z3868,(R u7 Z1127 7)⟩,⟨(R Z1451 u157 157),(R u57 (R u50 Z2493 50) 57),(R (R Z4122 u42 42) u106 106),(R Z1451 u157 157)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u62 (R u26 Z1499 26) 62),(R (R Z2646 u113 113) u123 123),Z4161⟩,⟨Z613,(R (R (R Z1745 u66 66) u106 106) u114 114),Z2841,Z613⟩,⟨Z933,(R u71 Z2000 71),(R (R Z3232 u64 64) u191 191),Z933⟩,⟨Z1198,(R (R Z2381 u106 106) u126 126),Z4043,Z1198⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1561,(R u124 Z2690 124),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z677 70),(R Z1798 u67 67),(R (R Z2881 u64 64) u184 184),(R u70 Z677 70)⟩,⟨Z1000,(R u57 Z2076 57),(R u124 Z3308 124),Z1000⟩,⟨(R Z1346 u155 155),Z2415,Z4080,(R Z1346 u155 155)⟩⟩,⟨⟨Z484,Z1581,(R u62 Z2755 62),Z484⟩,⟨Z755,Z1880,(R u57 Z2927 57),Z755⟩,⟨(R u70 Z1086 70),Z2228,Z3417,(R u70 Z1086 70)⟩,⟨Z1406,(R (R Z2458 u64 64) u176 176),(R (R Z4102 u42 42) u106 106),Z1406⟩⟩,⟨⟨Z527,Z1634,Z2808,Z527⟩,⟨(R u26 Z856 26),(R u70 Z1944 70),(R u62 (R u57 Z3106 57) 62),(R u26 Z856 26)⟩,⟨(R u71 Z1142 71),Z2317,Z4022,(R u71 Z1142 71)⟩,⟨Z1468,(R (R (R u50 Z2563 50) u58 58) u178 178),Z4127,Z1468⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1529 u90 90) u126 126),(R u50 Z2651 50),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z622,Z1773,Z2846,Z622⟩,⟨Z942,Z2005,Z3246,Z942⟩,⟨(R Z1212 u72 72),Z2388,Z4064,(R Z1212 u72 72)⟩⟩,⟨⟨(R u1 Z377 1),Z1565,Z2700,(R u1 Z377 1)⟩,⟨(R u71 Z714 71),Z1828,Z2904,(R u71 Z714 71)⟩,⟨(R Z1027 u5 5),(R Z2191 u171 171),Z3317,(R Z1027 u5 5)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2420,Z4085,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z504,Z1585,(R u62 (R u50 Z2764 50) 62),Z504⟩,⟨Z775,Z1886,(R u57 Z3012 57),Z775⟩,⟨(R u70 Z1095 70),(R u124 Z2257 124),Z3517,(R u70 Z1095 70)⟩,⟨(R u124 Z1411 124),Z2477,Z4109,(R u124 Z1411 124)⟩⟩,⟨⟨Z561,Z1638,Z2817,Z561⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u70 Z1950 70),(R u57 Z3116 57),(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1150 71),(R Z2326 u125 125),Z4027,(R u71 Z1150 71)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z2615 u179 179),Z4134,(R (R Z1479 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1535,(R u50 Z2659 50),(R u70 Z277 70)⟩,⟨(R u70 Z661 70),Z1778,Z2853,(R u70 Z661 70)⟩,⟨(R Z949 u67 67),Z2045,(R (R Z3260 u123 123) u125 125),(R Z949 u67 67)⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2396,Z4068,(R u57 (R u26 Z1223 26) 57)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1570,Z2742,(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z723 71),Z1837,Z2909,(R u71 Z723 71)⟩,⟨Z1039,Z2201,Z3372,Z1039⟩,⟨(R u26 Z1378 26),Z2425,(R (R Z4091 u42 42) u106 106),(R u26 Z1378 26)⟩⟩,⟨⟨Z513,Z1615,Z2782,Z513⟩,⟨(R Z787 u72 72),Z1895,(R u124 (R u122 Z3089 122) 124),(R Z787 u72 72)⟩,⟨(R u70 Z1102 70),(R u124 Z2268 124),Z3689,(R u70 Z1102 70)⟩,⟨(R u124 Z1421 124),Z2484,(R (R Z4115 u42 42) u106 106),(R u124 Z1421 124)⟩⟩,⟨⟨Z576,(R u65 Z1673 65),Z2833,Z576⟩,⟨Z905,(R u7 Z1965 7),(R u57 Z3124 57),Z905⟩,⟨(R u71 Z1156 71),(R u62 Z2332 62),Z4034,(R u71 Z1156 71)⟩,⟨(R u62 Z1485 62),Z2626,Z4141,(R u62 Z1485 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u62 (R u26 Z1494 26) 62),(R (R Z2642 u113 113) u123 123),Z4154⟩,⟨(R Z602 u5 5),Z1720,Z2838,(R Z602 u5 5)⟩,⟨Z928,(R u71 Z1994 71),(R (R u62 (R Z3183 u58 58) 62) u190 190),Z928⟩,⟨Z1191,Z2357,Z4039,Z1191⟩⟩,⟨⟨(R u71 Z311 71),Z1549,(R u124 Z2681 124),(R u71 Z311 71)⟩,⟨(R u70 Z673 70),Z1789,Z2859,(R u70 Z673 70)⟩,⟨Z994,(R Z2059 u72 72),Z3299,Z994⟩,⟨(R (R (R u26 Z1295 26) u58 58) u154 154),Z2412,Z4076,(R (R (R u26 Z1295 26) u58 58) u154 154)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z1576,(R (R Z2752 u113 113) u125 125),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,⟨(R u71 Z732 71),Z1849,(R u57 Z2921 57),(R u71 Z732 71)⟩,⟨(R Z1051 u69 69),(R (R Z2220 u105 105) u123 123),Z3385,(R Z1051 u69 69)⟩,⟨(R u26 Z1387 26),Z2434,Z4097,(R u26 Z1387 26)⟩⟩,⟨⟨(R Z524 u67 67),Z1624,(R (R Z2805 u114 114) u126 126),(R Z524 u67 67)⟩,⟨(R (R Z840 u89 89) u113 113),(R u70 Z1938 70),(R u124 Z3095 124),(R (R Z840 u89 89) u113 113)⟩,⟨(R u7 Z1129 7),Z2280,Z4019,(R u7 Z1129 7)⟩,⟨(R Z1453 u157 157),(R u57 Z2499 57),Z4123,(R Z1453 u157 157)⟩⟩⟩,⟨⟨⟨Z141,(R u62 (R u26 Z1500 26) 62),Z2647,Z4164⟩,⟨Z616,Z1746,Z2843,Z616⟩,⟨Z935,(R u71 Z2002 71),(R (R Z3233 u64 64) u191 191),Z935⟩,⟨Z1200,Z2382,Z4044,Z1200⟩⟩,⟨⟨(R u1 Z370 1),Z1562,(R u124 Z2691 124),(R u1 Z370 1)⟩,⟨(R u70 Z679 70),Z1799,(R (R Z2885 u64 64) u184 184),(R u70 Z679 70)⟩,⟨Z1001,(R u57 Z2081 57),(R u124 Z3309 124),Z1001⟩,⟨(R (R Z1370 u89 89) u123 123),Z2416,Z4081,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R Z496 u3 3),Z1582,(R u62 (R u50 Z2758 50) 62),(R Z496 u3 3)⟩,⟨Z758,Z1881,(R (R (R u57 Z2929 57) u58 58) u185 185),Z758⟩,⟨(R u70 Z1089 70),Z2230,Z3424,(R u70 Z1089 70)⟩,⟨Z1407,(R (R Z2460 u64 64) u176 176),Z4103,Z1407⟩⟩,⟨⟨Z528,Z1635,Z2811,Z528⟩,⟨(R u50 Z858 50),(R u70 Z1946 70),(R u62 (R u57 Z3110 57) 62),(R u50 Z858 50)⟩,⟨(R u71 Z1144 71),(R (R Z2323 u105 105) u125 125),Z4023,(R u71 Z1144 71)⟩,⟨(R (R Z1476 u89 89) u125 125),(R (R (R u50 Z2565 50) u58 58) u178 178),Z4128,(R (R Z1476 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z1530 u90 90) u126 126),Z2653,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z625,Z1774,Z2847,Z625⟩,⟨(R Z945 u67 67),Z2028,Z3257,(R Z945 u67 67)⟩,⟨(R Z1213 u72 72),Z2390,Z4065,(R Z1213 u72 72)⟩⟩,⟨⟨(R u65 Z396 65),Z1566,Z2707,(R u65 Z396 65)⟩,⟨(R u71 Z717 71),Z1830,Z2906,(R u71 Z717 71)⟩,⟨Z1032,(R Z2193 u171 171),Z3319,Z1032⟩,⟨Z1375,Z2421,Z4086,Z1375⟩⟩,⟨⟨Z506,Z1587,(R u62 Z2768 62),Z506⟩,⟨Z781,Z1889,(R u57 Z3013 57),Z781⟩,⟨(R u70 Z1097 70),(R u124 Z2259 124),Z3545,(R u70 Z1097 70)⟩,⟨Z1418,Z2479,Z4112,Z1418⟩⟩,⟨⟨Z567,Z1639,Z2820,Z567⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u70 Z1951 70),(R u57 Z3117 57),(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1152 71),(R (R Z2327 u105 105) u125 125),Z4028,(R u71 Z1152 71)⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z2616 u179 179),Z4135,(R (R Z1480 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1538,(R u50 Z2660 50),(R u70 Z278 70)⟩,⟨(R u70 Z664 70),Z1780,Z2854,(R u70 Z664 70)⟩,⟨(R Z973 u148 148),Z2048,(R (R Z3263 u123 123) u125 125),(R Z973 u148 148)⟩,⟨(R u57 (R u26 Z1225 26) 57),Z2398,Z4069,(R u57 (R u26 Z1225 26) 57)⟩⟩,⟨⟨(R u26 Z424 26),Z1571,(R (R Z2747 u113 113) u125 125),(R u26 Z424 26)⟩,⟨(R u71 Z726 71),Z1839,Z2910,(R u71 Z726 71)⟩,⟨Z1041,Z2205,Z3373,Z1041⟩,⟨Z1380,Z2427,Z4092,Z1380⟩⟩,⟨⟨Z516,Z1618,Z2783,Z516⟩,⟨(R Z789 u72 72),(R Z1900 u69 69),(R u124 (R u122 Z3090 122) 124),(R Z789 u72 72)⟩,⟨(R u70 Z1103 70),(R u124 Z2269 124),Z3823,(R u70 Z1103 70)⟩,⟨(R Z1422 u90 90),Z2486,(R (R Z4117 u42 42) u106 106),(R Z1422 u90 90)⟩⟩,⟨⟨Z577,(R u65 Z1679 65),Z2834,Z577⟩,⟨Z907,(R u7 Z1976 7),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z907⟩,⟨Z1158,(R u62 Z2337 62),Z4035,Z1158⟩,⟨(R u26 Z1486 26),Z2627,Z4142,(R u26 Z1486 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u62 Z1496 62),(R Z2643 u113 113),Z4157⟩,⟨Z607,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2839,Z607⟩,⟨Z929,(R u71 Z1997 71),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z929⟩,⟨Z1194,Z2359,Z4040,Z1194⟩⟩,⟨⟨(R u71 Z312 71),Z1550,(R u124 Z2682 124),(R u71 Z312 71)⟩,⟨(R u70 Z674 70),(R Z1794 u67 67),Z2860,(R u70 Z674 70)⟩,⟨Z996,(R Z2060 u72 72),Z3300,Z996⟩,⟨(R Z1344 u155 155),Z2413,Z4077,(R Z1344 u155 155)⟩⟩,⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),Z1578,Z2753,(R (R (R Z473 u66 66) u90 90) u106 106)⟩,⟨Z735,Z1850,(R u57 Z2922 57),Z735⟩,⟨(R Z1053 u69 69),(R (R Z2222 u105 105) u123 123),Z3390,(R Z1053 u69 69)⟩,⟨(R u26 Z1389 26),Z2435,Z4098,(R u26 Z1389 26)⟩⟩,⟨⟨(R Z525 u67 67),Z1628,Z2806,(R Z525 u67 67)⟩,⟨Z845,(R u70 Z1940 70),(R u124 Z3096 124),Z845⟩,⟨(R u7 Z1130 7),Z2304,Z4020,(R u7 Z1130 7)⟩,⟨Z1457,(R u57 Z2503 57),Z4124,Z1457⟩⟩⟩,⟨⟨⟨Z161,Z1509,(R u50 Z2648 50),Z161⟩,⟨Z618,Z1754,Z2844,Z618⟩,⟨Z937,(R u71 Z2003 71),(R (R Z3234 u64 64) u191 191),Z937⟩,⟨Z1207,Z2383,Z4047,Z1207⟩⟩,⟨⟨(R u1 Z373 1),Z1563,(R u124 Z2693 124),(R u1 Z373 1)⟩,⟨(R u7 Z704 7),Z1800,Z2890,(R u7 Z704 7)⟩,⟨Z1002,(R u57 Z2083 57),Z3310,Z1002⟩,⟨(R (R Z1371 u89 89) u123 123),Z2418,Z4082,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z501,Z1583,(R u62 Z2761 62),Z501⟩,⟨Z771,Z1883,(R u57 Z3010 57),Z771⟩,⟨(R u70 Z1091 70),Z2232,Z3425,(R u70 Z1091 70)⟩,⟨(R u124 Z1408 124),Z2470,Z4107,(R u124 Z1408 124)⟩⟩,⟨⟨(R Z552 u140 140),Z1636,Z2812,(R Z552 u140 140)⟩,⟨(R u50 (R u26 Z860 26) 50),(R u70 Z1947 70),(R u62 (R u57 Z3111 57) 62),(R u50 (R u26 Z860 26) 50)⟩,⟨(R u71 Z1146 71),(R Z2324 u105 105),Z4024,(R u71 Z1146 71)⟩,⟨(R (R Z1477 u89 89) u125 125),(R (R (R u50 Z2567 50) u58 58) u178 178),Z4131,(R (R Z1477 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1533 u90 90) u126 126),Z2654,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z627 u69 69),Z1775,Z2849,(R Z627 u69 69)⟩,⟨(R Z947 u67 67),(R Z2033 u8 8),(R (R Z3258 u123 123) u125 125),(R Z947 u67 67)⟩,⟨(R Z1214 u72 72),Z2392,(R (R Z4066 u42 42) u106 106),(R Z1214 u72 72)⟩⟩,⟨⟨(R u65 Z399 65),Z1567,Z2729,(R u65 Z399 65)⟩,⟨(R u71 Z720 71),Z1833,Z2907,(R u71 Z720 71)⟩,⟨Z1035,(R Z2194 u171 171),Z3320,Z1035⟩,⟨(R u26 Z1376 26),Z2422,Z4089,(R u26 Z1376 26)⟩⟩,⟨⟨Z507,(R (R Z1610 u64 64) u160 160),(R u62 (R u50 Z2770 50) 62),Z507⟩,⟨Z784,Z1890,(R u57 Z3014 57),Z784⟩,⟨(R u70 Z1099 70),(R u124 Z2266 124),Z3644,(R u70 Z1099 70)⟩,⟨(R u124 Z1419 124),Z2482,(R (R Z4113 u42 42) u106 106),(R u124 Z1419 124)⟩⟩,⟨⟨Z570,(R u1 Z1644 1),Z2823,Z570⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z1952,(R u57 Z3118 57),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1153 71),(R (R Z2328 u105 105) u125 125),Z4031,(R u71 Z1153 71)⟩,⟨Z1481,(R Z2618 u179 179),Z4136,Z1481⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1541,(R u50 Z2663 50),(R u70 Z279 70)⟩,⟨(R u70 Z667 70),Z1783,Z2855,(R u70 Z667 70)⟩,⟨(R Z975 u148 148),Z2049,(R u124 Z3295 124),(R Z975 u148 148)⟩,⟨(R u57 Z1229 57),Z2409,Z4071,(R u57 Z1229 57)⟩⟩,⟨⟨(R u26 Z433 26),Z1572,(R (R Z2748 u113 113) u125 125),(R u26 Z433 26)⟩,⟨(R u71 Z727 71),Z1846,Z2911,(R u71 Z727 71)⟩,⟨Z1043,Z2214,Z3376,Z1043⟩,⟨Z1381,Z2430,Z4093,Z1381⟩⟩,⟨⟨Z519,Z1619,(R (R Z2800 u114 114) u126 126),Z519⟩,⟨(R u65 Z821 65),(R Z1901 u69 69),(R u124 (R u122 Z3091 122) 124),(R u65 Z821 65)⟩,⟨Z1105,(R Z2271 u106 106),Z3854,Z1105⟩,⟨Z1428,Z2487,(R (R Z4118 u42 42) u106 106),Z1428⟩⟩,⟨⟨Z578,(R (R Z1687 u105 105) u113 113),Z2835,Z578⟩,⟨Z913,(R u71 Z1988 71),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z913⟩,⟨Z1163,(R u62 Z2339 62),Z4036,Z1163⟩,⟨(R u26 Z1487 26),Z2630,Z4143,(R u26 Z1487 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u62 Z1497 62),(R (R Z2644 u113 113) u123 123),Z4158⟩,⟨Z610,(R (R (R Z1744 u66 66) u106 106) u114 114),Z2840,Z610⟩,⟨Z931,(R u71 Z1999 71),Z3211,Z931⟩,⟨Z1196,(R (R Z2380 u106 106) u126 126),Z4042,Z1196⟩⟩,⟨⟨(R u71 Z313 71),Z1553,Z2683,(R u71 Z313 71)⟩,⟨(R u70 Z676 70),(R Z1795 u67 67),(R (R Z2880 u64 64) u184 184),(R u70 Z676 70)⟩,⟨Z999,(R Z2061 u72 72),(R u124 Z3307 124),Z999⟩,⟨(R Z1345 u155 155),Z2414,(R (R Z4079 u42 42) u106 106),(R Z1345 u155 155)⟩⟩,⟨⟨Z474,Z1579,(R u50 Z2754 50),Z474⟩,⟨Z739,Z1851,(R u57 Z2924 57),Z739⟩,⟨(R Z1056 u69 69),Z2223,Z3413,(R Z1056 u69 69)⟩,⟨Z1392,Z2439,Z4101,Z1392⟩⟩,⟨⟨(R Z526 u67 67),Z1633,Z2807,(R Z526 u67 67)⟩,⟨(R u26 Z847 26),(R u70 Z1941 70),(R u124 (R Z3103 u123 123) 124),(R u26 Z847 26)⟩,⟨(R u71 Z1139 71),Z2306,(R (R Z4021 u42 42) u106 106),(R u71 Z1139 71)⟩,⟨Z1462,(R (R (R u50 Z2562 50) u58 58) u178 178),Z4126,Z1462⟩⟩⟩,⟨⟨⟨Z187,Z1510,(R u50 Z2650 50),Z187⟩,⟨Z619,(R Z1768 u3 3),Z2845,Z619⟩,⟨Z939,(R u71 Z2004 71),Z3245,Z939⟩,⟨(R Z1210 u72 72),Z2385,Z4063,(R Z1210 u72 72)⟩⟩,⟨⟨(R u1 Z376 1),Z1564,(R Z2696 u114 114),(R u1 Z376 1)⟩,⟨(R u7 Z706 7),(R Z1820 u164 164),Z2902,(R u7 Z706 7)⟩,⟨Z1003,Z2170,(R Z3314 u126 126),Z1003⟩,⟨(R (R Z1372 u89 89) u123 123),Z2419,Z4084,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z503,Z1584,(R u62 Z2762 62),Z503⟩,⟨Z772,Z1884,(R u57 Z3011 57),Z772⟩,⟨(R u70 Z1093 70),(R u124 Z2255 124),Z3446,(R u70 Z1093 70)⟩,⟨(R u124 Z1410 124),Z2474,Z4108,(R u124 Z1410 124)⟩⟩,⟨⟨Z560,Z1637,Z2814,Z560⟩,⟨(R (R Z892 u66 66) u90 90),(R u70 Z1949 70),(R u62 (R u57 Z3112 57) 62),(R (R Z892 u66 66) u90 90)⟩,⟨(R u71 Z1148 71),(R (R Z2325 u105 105) u125 125),Z4026,(R u71 Z1148 71)⟩,⟨(R Z1478 u125 125),Z2594,Z4132,(R Z1478 u125 125)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1534,Z2657,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z628 u69 69),Z1777,Z2850,(R Z628 u69 69)⟩,⟨(R Z948 u67 67),Z2042,(R (R Z3259 u123 123) u125 125),(R Z948 u67 67)⟩,⟨(R u57 (R u26 Z1220 26) 57),Z2394,Z4067,(R u57 (R u26 Z1220 26) 57)⟩⟩,⟨⟨(R u65 Z405 65),Z1569,Z2736,(R u65 Z405 65)⟩,⟨(R u71 Z721 71),Z1834,Z2908,(R u71 Z721 71)⟩,⟨Z1037,(R Z2196 u171 171),Z3328,Z1037⟩,⟨(R u26 Z1377 26),Z2424,Z4090,(R u26 Z1377 26)⟩⟩,⟨⟨Z510,(R (R Z1613 u64 64) u160 160),(R u62 (R u50 Z2771 50) 62),Z510⟩,⟨(R Z786 u72 72),Z1892,(R u57 Z3015 57),(R Z786 u72 72)⟩,⟨(R u70 Z1100 70),Z2267,Z3651,(R u70 Z1100 70)⟩,⟨(R u124 Z1420 124),Z2483,(R (R Z4114 u42 42) u106 106),(R u124 Z1420 124)⟩⟩,⟨⟨Z574,(R u65 Z1670 65),Z2824,Z574⟩,⟨Z898,Z1958,(R u57 Z3123 57),Z898⟩,⟨(R u71 Z1155 71),Z2329,Z4033,(R u71 Z1155 71)⟩,⟨(R u26 Z1482 26),(R Z2619 u179 179),Z4139,(R u26 Z1482 26)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1544,(R u124 Z2678 124),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z668 70),Z1784,Z2856,(R u70 Z668 70)⟩,⟨Z983,Z2051,(R u124 Z3296 124),Z983⟩,⟨(R (R (R u26 Z1291 26) u58 58) u154 154),Z2410,Z4072,(R (R (R u26 Z1291 26) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),Z1573,(R Z2750 u125 125),(R (R Z443 u2 2) u42 42)⟩,⟨(R u71 Z729 71),Z1847,(R u57 Z2919 57),(R u71 Z729 71)⟩,⟨Z1045,(R (R Z2217 u105 105) u123 123),Z3382,Z1045⟩,⟨Z1383,Z2432,Z4094,Z1383⟩⟩,⟨⟨(R Z521 u67 67),Z1620,(R (R Z2801 u114 114) u126 126),(R Z521 u67 67)⟩,⟨(R u65 Z824 65),(R u6 Z1918 6),(R u124 (R u122 Z3092 122) 124),(R u65 Z824 65)⟩,⟨(R u7 Z1126 7),Z2276,Z3866,(R u7 Z1126 7)⟩,⟨(R Z1450 u157 157),(R u57 (R u50 Z2490 50) 57),(R (R Z4119 u42 42) u106 106),(R Z1450 u157 157)⟩⟩,⟨⟨Z579,Z1693,Z2836,Z579⟩,⟨Z925,(R u71 Z1991 71),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z925⟩,⟨Z1181,(R u62 Z2343 62),(R (R Z4037 u42 42) u106 106),Z1181⟩,⟨(R u62 (R u26 Z1488 26) 62),Z2639,Z4146,(R u62 (R u26 Z1488 26) 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1830173 ok1830173)
