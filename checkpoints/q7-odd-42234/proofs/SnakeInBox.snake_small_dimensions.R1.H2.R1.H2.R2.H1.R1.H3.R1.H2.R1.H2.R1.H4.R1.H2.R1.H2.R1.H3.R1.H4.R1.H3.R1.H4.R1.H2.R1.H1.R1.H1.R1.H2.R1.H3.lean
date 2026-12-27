import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2314775 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3522869) (lf 286725) (lf 286725)) (node (lf 11879686309) (lf 16643981364) (lf 11879686309) (lf 11879686309)) (lf 5436465223) (lf 131407411765419)) (node (node (lf 1187977) (lf 3539301) (lf 1187977) (lf 1187977)) (node (lf 1515577) (lf 138553766936676) (lf 1515577) (lf 1515577)) (lf 122060220711062) (lf 110620845065368920025317422)) (node (node (lf 14832345243) (lf 12885991488) (lf 14832345243) (lf 14832345243)) (lf 69823216672799) (lf 1826911) (lf 8389615707)) (node (node (lf 56627600613411) (lf 1187894) (lf 56627600613411) (lf 56627600613411)) (lf 56630687948871) (lf 61029808365607) (lf 3416479))) (node (node (node (lf 319495) (lf 3408193) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 116561118134336) (lf 7449600047) (lf 7449600047)) (lf 14966972615) (lf 68727060930661)) (node (node (lf 83418980732527781374738436) (lf 3309935) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279119897) (lf 139654889193596) (lf 66524279119897) (lf 66524279119897)) (lf 598041) (lf 140203773485231)) (node (node (lf 6375596055) (lf 16107217008) (lf 6375596055) (lf 6375596055)) (lf 11806208975238779568176) (lf 140202699612367) (lf 140754468831452)) (node (node (lf 31339370061863) (lf 15704662122) (lf 31339370061863) (lf 31339370061863)) (lf 5436416069) (lf 66527500755045) (lf 3211535))) (node (node (node (lf 368669) (lf 3244363) (lf 368669) (lf 368669)) (node (lf 62126769446957) (lf 16107044936) (lf 62126769446957) (lf 62126769446957)) (lf 131955422757008) (lf 130307900350637)) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (lf 12684976283) (lf 122610245001371) (lf 13577312605488242360368)) (node (node (lf 2214830105) (lf 1105974) (lf 2214830105) (lf 2214830105)) (lf 5033730115) (lf 6241787937) (lf 141304358756543)) (node (node (lf 128104447402121) (lf 119856968712216) (lf 128104447402121) (lf 128104447402121)) (lf 129207314784459) (lf 66528037642281) (lf 3359007))) (node (node (node (lf 9961593105864873607174) (lf 3178841) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7084346957107568115856) (lf 128657222615126) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14765695172) (lf 62129856929895)) (node (node (lf 14698127515) (lf 3408255) (lf 14698127515) (lf 14698127515)) (lf 11658900734476825231388) (lf 8389369933) (lf 9445818464106941382832)) (node (node (lf 1351717) (lf 15704580202) (lf 1351717) (lf 1351717)) (lf 55531042054213) (lf 13134568226422340206628) (lf 141304224686273)) (node (node (lf 15772000427) (lf 126455112319016) (lf 15772000427) (lf 15772000427)) (lf 7315497029) (lf 1117020816129425576) (lf 3424553)))) (node (node (node (node (lf 1597575) (lf 3473719) (lf 1597575) (lf 1597575)) (node (lf 15906218149) (lf 589878) (lf 15906218149) (lf 15906218149)) (lf 6375989323) (lf 129758144315562)) (node (node (lf 1543675923) (lf 3457383) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136309) (lf 136354877866086) (lf 66524279136309) (lf 66524279136309)) (lf 712777) (lf 140203907735787)) (node (node (lf 14832345237) (lf 14228168788) (lf 14832345237) (lf 14832345237)) (lf 12953575583) (lf 6376087583) (lf 2072701)) (node (node (lf 56628003266595) (lf 1187912) (lf 56628003266595) (lf 56628003266595)) (lf 127008023044291) (lf 13208337187768711561254) (lf 3383707))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 126456722931776) (lf 16040468655) (lf 16040468655)) (lf 1712209) (lf 68727060930605)) (node (node (lf 116558702747780) (lf 3441009) (lf 116558702747780) (lf 116558702747780)) (lf 106115288604825) (lf 1794139) (lf 9372026984762366017710)) (node (node (lf 10805829783) (lf 16912523388) (lf 10805829783) (lf 10805829783)) (lf 11806208974138999439392) (lf 1144036915530088654) (lf 1153060608667254972)) (node (node (lf 57727649128485) (lf 16644186232) (lf 57727649128485) (lf 57727649128485)) (lf 7047094345) (lf 62129454243913) (lf 3326223))) (node (node (node (lf 1286289) (lf 3457357) (lf 1286289) (lf 1286289)) (node (lf 91882494649641645491191824) (lf 117661971955796) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 5704933395) (lf 132507057823949)) (node (node (lf 101715094462613) (lf 3539321) (lf 101715094462613) (lf 101715094462613)) (lf 1400987) (lf 999920078253801626) (lf 132507192107185)) (node (node (lf 88521357631641) (lf 1105992) (lf 88521357631641) (lf 88521357631641)) (lf 5570617411) (lf 7181475939) (lf 140754602934462)) (node (node (lf 128104984289417) (lf 131951596797976) (lf 128104984289417) (lf 128104984289417)) (lf 129207314768067) (lf 132506789404901) (lf 3391779))) (node (node (node (lf 1302663) (lf 3391835) (lf 1302663) (lf 1302663)) (node (lf 11363464596172608667668) (lf 139652339056726) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120960574849172) (lf 69826572574823)) (node (node (lf 2214830107) (lf 3539327) (lf 2214830107) (lf 2214830107)) (lf 16980091053) (lf 121510733455565) (lf 203417839222866)) (node (node (lf 29140078370853) (lf 16644104312) (lf 29140078370853) (lf 29140078370853)) (lf 117111747289283) (lf 130307766132933) (lf 1157564759124345024)) (node (node (lf 3288703019) (lf 138549740404776) (lf 3288703019) (lf 3288703019)) (lf 13758980293) (lf 61030211084363) (lf 3195179)))) (node (node (node (node (lf 303109) (lf 3277117) (lf 303109) (lf 303109)) (node (lf 3288719403) (lf 15301640246) (lf 3288719403) (lf 3288719403)) (lf 7449862223) (lf 68727060930667)) (node (node (lf 5570224147) (lf 3359083) (lf 5570224147) (lf 5570224147)) (node (lf 31339772715033) (lf 136355146301546) (lf 31339772715033) (lf 31339772715033)) (lf 5839069209) (lf 132507192058063)) (node (node (lf 2214846491) (lf 14630821978) (lf 2214846491) (lf 2214846491)) (lf 17114325167) (lf 69825364451415) (lf 1711436586065690684)) (node (node (lf 88859811084653856798556166) (lf 14362484822) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1035945575395639430) (lf 131407277777063) (lf 3293449))) (node (node (node (lf 79790579942186610048679940) (lf 3293509) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819226791) (lf 138551351017536) (lf 12819226791) (lf 12819226791)) (lf 7583965263) (lf 110016824881924623630434348)) (node (node (lf 47832447000599) (lf 3359091) (lf 47832447000599) (lf 47832447000599)) (lf 105565532782744) (lf 104576584825608357357961290) (lf 9372022478413690945710)) (node (node (lf 12819095707) (lf 1187975) (lf 12819095707) (lf 12819095707)) (lf 7121298999747529801888) (lf 1144036915261587614) (lf 1720444884832075870)) (node (node (lf 89464347826477860678582280) (lf 17046839422) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 58829979639883) (lf 57731273269289) (lf 3277077))) (node (node (node (lf 1679517) (lf 3244369) (lf 1679517) (lf 1679517)) (node (lf 132503030849709) (lf 128657088397396) (lf 132503030849709) (lf 132503030849709)) (lf 6107586627) (lf 139104127590605)) (node (node (lf 828746454143238280) (lf 3391869) (lf 828746454143238280) (lf 828746454143238280)) (lf 35738221977629) (lf 6241869909) (lf 132507057856721)) (node (node (lf 864779649745649808) (lf 14362402902) (lf 864779649745649808) (lf 864779649745649808)) (lf 13624713411) (lf 6913024067) (lf 141304359002361)) (node (node (lf 8560118005452542083208) (lf 11274715176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1679437) (lf 132506789404841) (lf 3227941))) (node (node (node (lf 1695903) (lf 3375457) (lf 1695903) (lf 1695903)) (node (lf 1387141674136010772) (lf 131956025983066) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 52232641470535) (lf 69826572574767)) (node (node (lf 4093911069) (lf 10201636888) (lf 4093911069) (lf 4093911069)) (lf 1135012671898615964) (lf 139103053766813) (lf 17181909224)) (node (node (lf 88253503491431971867082756) (lf 17046757502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 954875284410613892) (lf 129757943210148) (lf 3187075)) (node (node (lf 4094042157) (lf 589876) (lf 4094042157) (lf 4094042157)) (lf 14832771277) (lf 109412288176133265261609002) (lf 3178801)))) (node (node (node (node (lf 1351813) (lf 3277119) (lf 1351813) (lf 1351813)) (node (lf 3154468903) (lf 16643981366) (lf 3154468903) (lf 3154468903)) (lf 16040730831) (lf 59930565189709)) (node (node (lf 46732801122323) (lf 3342701) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737953542169) (lf 138554572243056) (lf 35737953542169) (lf 35737953542169)) (lf 8120868937) (lf 140203773485287)) (node (node (lf 2080595991) (lf 15436128358) (lf 2080595991) (lf 2080595991)) (lf 35738356260913) (lf 69825364418591) (lf 141304224653533)) (node (node (lf 126455112851590) (lf 15302008932) (lf 126455112851590) (lf 126455112851590)) (lf 40136939708425) (lf 127558852591782) (lf 3260685))) (node (node (node (lf 237585) (lf 3342663) (lf 237585) (lf 237585)) (node (lf 1450033) (lf 14630469704) (lf 1450033) (lf 1450033)) (lf 101553901283135817486237712) (lf 132507057873101)) (node (node (lf 118208171548823) (lf 3539315) (lf 118208171548823) (lf 118208171548823)) (lf 12819341483) (lf 104576584825607806998102042) (lf 62129454063665)) (node (node (lf 14966841503) (lf 11275395112) (lf 14966841503) (lf 14966841503)) (lf 9445602264933327044768) (lf 778321) (lf 1720444884026638398)) (node (node (lf 128104447402149) (lf 105563317338136) (lf 128104447402149) (lf 128104447402149)) (lf 113813212455107) (lf 66527500738633) (lf 3162395))) (node (node (node (lf 385041) (lf 3277139) (lf 385041) (lf 385041)) (node (lf 106114751766697) (lf 139652204838996) (lf 106114751766697) (lf 106114751766697)) (lf 51132995624981) (lf 8855504637150434525356)) (node (node (lf 50029859676187) (lf 3506557) (lf 50029859676187) (lf 50029859676187)) (lf 68723570810925) (lf 68725718605909) (lf 9445818464107210014928)) (node (node (lf 6644080675) (lf 15301927012) (lf 6644080675) (lf 6644080675)) (lf 55530236715075) (lf 1876069) (lf 141304358969537)) (node (node (lf 1342097980676988962) (lf 116559507521576) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 7315497035) (lf 136904835899561) (lf 3227943))) (node (node (node (lf 139273) (lf 3375461) (lf 139273) (lf 139273)) (node (lf 1396149973103861782) (lf 126459138850916) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14899929286) (lf 69826438324303)) (node (node (lf 6241624093) (lf 1089588) (lf 6241624093) (lf 6241624093)) (lf 69823350956087) (lf 995415378645057692) (lf 140754200363192)) (node (node (lf 125355601207428) (lf 11275477032) (lf 125355601207428) (lf 125355601207428)) (lf 1630279) (lf 1892455) (lf 3260675)) (node (node (lf 11879686315) (lf 15301640244) (lf 11879686315) (lf 11879686315)) (lf 15906611405) (lf 109412288176132714901618730) (lf 3375413))))) (node (node (node (node (node (lf 286739) (lf 3359031) (lf 286739) (lf 286739)) (node (lf 12685025453) (lf 16912449588) (lf 12685025453) (lf 12685025453)) (lf 6376005711) (lf 130857723322570)) (node (node (lf 1319057) (lf 3359079) (lf 1319057) (lf 1319057)) (node (lf 35737953558581) (lf 139653278580836) (lf 35737953558581) (lf 35737953558581)) (lf 712789) (lf 110621361578709332567638062)) (node (node (lf 10805813397) (lf 589829) (lf 10805813397) (lf 10805813397)) (lf 11732417495893667069982) (lf 6376087639) (lf 8523833451)) (node (node (lf 30239724216359) (lf 12885426193) (lf 30239724216359) (lf 30239724216359)) (lf 98530627489893313900199942) (lf 56631493189671) (lf 3449251))) (node (node (node (lf 581639) (lf 3440961) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 117660629778496) (lf 11879702699) (lf 11879702699)) (lf 16040714439) (lf 62129722662989)) (node (node (lf 117108525703317) (lf 3342703) (lf 117108525703317) (lf 117108525703317)) (lf 35737953443865) (lf 991257) (lf 140203773452495)) (node (node (lf 6375858207) (lf 16643981317) (lf 6375858207) (lf 6375858207)) (lf 11806208975238779568160) (lf 140202699612319) (lf 140754468831420)) (node (node (lf 57727649128487) (lf 16107044881) (lf 57727649128487) (lf 57727649128487)) (lf 44535120437257) (lf 57731273498697) (lf 3244303))) (node (node (node (lf 630813) (lf 3260747) (lf 630813) (lf 630813)) (node (lf 62126769446953) (lf 16643981384) (lf 62126769446953) (lf 62126769446953)) (lf 5839167571) (lf 139104127639757)) (node (node (lf 18143619768341) (lf 3449251) (lf 18143619768341) (lf 18143619768341)) (lf 1564843) (lf 122060556427466) (lf 13577312604388730732592)) (node (node (lf 4362346525) (lf 12885426183) (lf 4362346525) (lf 4362346525)) (lf 5570601027) (lf 663585) (lf 140203773386943)) (node (node (lf 128104984289445) (lf 125354526933016) (lf 128104984289445) (lf 128104984289445)) (lf 120410416439491) (lf 62129453998121) (lf 3522847))) (node (node (node (lf 1302673) (lf 3211609) (lf 1302673) (lf 1302673)) (node (lf 8855234388183685070992) (lf 131955757547606) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120960574849172) (lf 69826572574827)) (node (node (lf 14698143899) (lf 3441023) (lf 14698143899) (lf 14698143899)) (lf 12953559213) (lf 8389369885) (lf 9445818463007429755056)) (node (node (lf 29139809902627) (lf 16107044871) (lf 29139809902627) (lf 29139809902627)) (lf 55531042086981) (lf 13134550210374361710628) (lf 141303956250817)) (node (node (lf 15772016811) (lf 128654135607336) (lf 15772016811) (lf 15772016811)) (lf 7315628109) (lf 1117024664621465768) (lf 3457321)))) (node (node (node (node (lf 13020217476) (lf 3522871) (lf 13020217476) (lf 13020217476)) (node (lf 15906349229) (lf 14227767350) (lf 15906349229) (lf 15906349229)) (lf 7449731147) (lf 130857655943338)) (node (node (lf 1812111379) (lf 3539303) (lf 1812111379) (lf 1812111379)) (node (lf 35737953558569) (lf 138553901154406) (lf 35737953558569) (lf 35737953558569)) (lf 991319) (lf 132507192090831)) (node (node (lf 14832607389) (lf 14362001413) (lf 14832607389) (lf 14832607389)) (lf 17114341567) (lf 8523604055) (lf 68727731888189)) (node (node (lf 56628540137507) (lf 14227767313) (lf 56628540137507) (lf 56628540137507)) (lf 127008023109831) (lf 13208364209916567142438) (lf 3178761))) (node (node (node (lf 1630343) (lf 3178821) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 128655746220096) (lf 11745452199) (lf 11745452199)) (lf 5436465229) (lf 68726792429645)) (node (node (lf 1237015) (lf 3457393) (lf 1237015) (lf 1237015)) (lf 136902151184553) (lf 52233044189259) (lf 8855513644349823500462)) (node (node (lf 12819112095) (lf 17046683653) (lf 12819112095) (lf 12819112095)) (lf 106115691421881) (lf 1004422578034032798) (lf 2089087)) (node (node (lf 89462576903014139050622984) (lf 16912449553) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 99135754491495030974873608) (lf 62129454243881) (lf 3178773))) (node (node (node (lf 1417361) (lf 3490125) (lf 1417361) (lf 1417361)) (node (lf 91882494649641645356941328) (lf 119860995244116) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 6107619411) (lf 132507057823917)) (node (node (lf 6789122479188201341064) (lf 3187075) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104466222497946) (lf 120960977551514) (lf 141303419363561)) (node (node (lf 106113677910169) (lf 14227767303) (lf 106113677910169) (lf 106113677910169)) (lf 5570650179) (lf 6778806339) (lf 1153061708313116862)) (node (node (lf 6789194545579406164104) (lf 136349643374616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 981897982156300482) (lf 136904835916005) (lf 3424547))) (node (node (node (lf 1433735) (lf 3440987) (lf 1433735) (lf 1433735)) (node (lf 1387141674337476644) (lf 125358956118106) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 120960574849172) (lf 62129856897103)) (node (node (lf 1946378261) (lf 1187845) (lf 1946378261) (lf 1946378261)) (lf 16980091037) (lf 139103053766869) (lf 2039929)) (node (node (lf 55528357437477) (lf 16912449543) (lf 55528357437477) (lf 55528357437477)) (lf 125907840311491) (lf 128108474179749) (lf 1157564758855909568)) (node (node (lf 3020251173) (lf 139649252048936) (lf 3020251173) (lf 3020251173)) (lf 14832738507) (lf 61030211084331) (lf 3244331)))) (node (node (node (node (lf 565253) (lf 3309885) (lf 565253) (lf 565253)) (node (lf 3288719399) (lf 15435874358) (lf 3288719399) (lf 3288719399)) (lf 14027448523) (lf 62129722712141)) (node (node (lf 1220629) (lf 3391851) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 138554169589866) (lf 66524279136297) (lf 66524279136297)) (lf 696393) (lf 132507192058031)) (node (node (lf 2214846487) (lf 15301640197) (lf 2214846487) (lf 2214846487)) (lf 17114325151) (lf 69825364451407) (lf 1711436586065559612)) (node (node (lf 88859811120685952352403462) (lf 14630469649) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1035945575865442438) (lf 130857454854342) (lf 3178765))) (node (node (node (lf 79791760533807327459983364) (lf 3342661) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 139650862661696) (lf 16040452263) (lf 16040452263)) (lf 5436448841) (lf 110016824881924623227781164)) (node (node (lf 47832446984211) (lf 3391859) (lf 47832446984211) (lf 47832446984211)) (lf 136352328261800) (lf 104576584825608357357961242) (lf 1974385)) (node (node (lf 14966579355) (lf 10200743943) (lf 14966579355) (lf 14966579355)) (lf 9445602264933595545776) (lf 778333) (lf 1720444884832075838)) (node (node (lf 89464347826477860678565896) (lf 92369177608216) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 58829979607107) (lf 66528037642341) (lf 3211543))) (node (node (node (lf 1679533) (lf 3342673) (lf 1679533) (lf 1679533)) (node (lf 106114751783081) (lf 131955623329876) (lf 106114751783081) (lf 106114751783081)) (lf 6107586579) (lf 139104127590573)) (node (node (lf 828750302635278472) (lf 3416479) (lf 828750302635278472) (lf 828750302635278472)) (lf 68723839311925) (lf 6241869901) (lf 132507057856689)) (node (node (lf 864779649745617040) (lf 14630469639) (lf 864779649745617040) (lf 864779649745617040)) (lf 13624729795) (lf 6913024035) (lf 141304359002353)) (node (node (lf 8560118009301034107016) (lf 11274731560) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5436448843) (lf 136904835915945) (lf 3309861))) (node (node (node (lf 1695919) (lf 3408225) (lf 1695919) (lf 1695919)) (node (lf 34638441930791) (lf 136354072559706) (lf 34638441930791) (lf 34638441930791)) (lf 47834326425623) (lf 69826438324327)) (node (node (lf 6241394717) (lf 11274616837) (lf 6241394717) (lf 6241394717)) (lf 1564735) (lf 139103053717709) (lf 140754200363192)) (node (node (lf 88255274378863047984037892) (lf 10200743953) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1026932878448541828) (lf 1062977070777794724) (lf 3195139)) (node (node (lf 7315267629) (lf 14227767348) (lf 7315267629) (lf 7315267629)) (lf 15906513101) (lf 109411845445267746617638954) (lf 3211569)))) (node (node (node (node (lf 1613957) (lf 3309887) (lf 1613957) (lf 1613957)) (node (lf 4228243499) (lf 16912449590) (lf 4228243499) (lf 4228243499)) (lf 13893198023) (lf 59930565189677)) (node (node (lf 29139004497941) (lf 3162479) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023605) (lf 139654083887216) (lf 66524816023605) (lf 66524816023605)) (lf 5704851481) (lf 131407411994831)) (node (node (lf 4228112411) (lf 15704342533) (lf 4228112411) (lf 4228112411)) (lf 35738356260897) (lf 122610245099727) (lf 141304224653501)) (node (node (lf 126455515504774) (lf 15435874321) (lf 126455515504774) (lf 126455515504774)) (lf 5436416071) (lf 130857387475110) (lf 3293453))) (node (node (node (lf 368657) (lf 3424585) (lf 368657) (lf 368657)) (node (lf 62125695688745) (lf 15301640264) (lf 62125695688745) (lf 62125695688745)) (lf 132505178595533) (lf 132507057873069)) (node (node (lf 86871620378758) (lf 3252619) (lf 86871620378758) (lf 86871620378758)) (lf 12819341467) (lf 122610379350219) (lf 13577312605488510992464)) (node (node (lf 8191210140627843104918) (lf 425991) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9445602263833815416992) (lf 778273) (lf 14093884496544365527102)) (node (node (lf 101716705222823) (lf 10201137176) (lf 101716705222823) (lf 101716705222823)) (lf 120410416455883) (lf 66527500738601) (lf 3195163))) (node (node (node (lf 647185) (lf 3342675) (lf 647185) (lf 647185)) (node (lf 132503030833321) (lf 119861129461846) (lf 132503030833321) (lf 132503030833321)) (lf 46734814781461) (lf 9298240007368015970476)) (node (node (lf 1270031589472165906) (lf 3539325) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 68723570810909) (lf 68725718605901) (lf 9445818464107210014896)) (node (node (lf 2886000675) (lf 15435874311) (lf 2886000675) (lf 2886000675)) (lf 55530505150531) (lf 59930430971941) (lf 141304358904001)) (node (node (lf 1342130966160048171) (lf 117659019165736) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 5436448837) (lf 136905372803241) (lf 3309863))) (node (node (node (lf 270353) (lf 3391845) (lf 270353) (lf 270353)) (node (lf 1396146674501730326) (lf 128658162139236) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14899929238) (lf 69826438324271)) (node (node (lf 10805813403) (lf 442373) (lf 10805813403) (lf 10805813403)) (lf 69823350956079) (lf 1135028616763703452) (lf 140754200363192)) (node (node (lf 125355869642884) (lf 426001) (lf 125355869642884) (lf 125355869642884)) (lf 56629748359235) (lf 61029942616163) (lf 3293443)) (node (node (lf 11611234469) (lf 15435874356) (lf 11611234469) (lf 11611234469)) (lf 8707854109071898132676) (lf 131407546245323) (lf 3391797))))) (node (node (node (node (node (lf 548899) (lf 3408183) (lf 548899) (lf 548899)) (node (lf 15906250925) (lf 17046683700) (lf 15906250925) (lf 15906250925)) (lf 7449747535) (lf 130857723322538)) (node (node (lf 1450129) (lf 3408231) (lf 1450129) (lf 1450129)) (node (lf 31339772813353) (lf 128658296356966) (lf 31339772813353) (lf 31339772813353)) (lf 5839167561) (lf 110621361574202983892762670)) (node (node (lf 14832378013) (lf 1089608) (lf 14832378013) (lf 14832378013)) (lf 11732696719620923834398) (lf 6376087631) (lf 8523833435)) (node (node (lf 56628003282983) (lf 12886089792) (lf 56628003282983) (lf 56628003282983)) (lf 118211393151171) (lf 13208364209916567371846) (lf 3482023))) (node (node (node (lf 1122439) (lf 3473729) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 119859653066816) (lf 11879702695) (lf 11879702695)) (lf 16040845519) (lf 62129722662957)) (node (node (lf 85772108734596) (lf 3375473) (lf 85772108734596) (lf 85772108734596)) (lf 66524816023593) (lf 8120770585) (lf 140203773452463)) (node (node (lf 86441664369572614550798358) (lf 16644087928) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11806208975238779502624) (lf 140202699579599) (lf 140754468700348)) (node (node (lf 57728185999399) (lf 16107315312) (lf 57728185999399) (lf 57728185999399)) (lf 7047028805) (lf 57731273498665) (lf 3260687))) (node (node (node (lf 630829) (lf 3293515) (lf 630829) (lf 630829)) (node (lf 91880723694654925561987088) (lf 16912449608) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6107603027) (lf 139104127639725)) (node (node (lf 1677910037) (lf 3473785) (lf 1677910037) (lf 1677910037)) (lf 1564827) (lf 999920078253801626) (lf 132507192107241)) (node (node (lf 4362346521) (lf 12886007872) (lf 4362346521) (lf 4362346521)) (lf 6644342851) (lf 1585318752055590944) (lf 140754603065566)) (node (node (lf 128105521160357) (lf 126454038577176) (lf 128105521160357) (lf 128105521160357)) (lf 129206509461699) (lf 66527500509225) (lf 3277089))) (node (node (node (lf 1433745) (lf 3227993) (lf 1433745) (lf 1433745)) (node (lf 8855301943827497287824) (lf 136353804124246) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14765695124) (lf 62129856929871)) (node (node (lf 119857371906203) (lf 3473791) (lf 119857371906203) (lf 119857371906203)) (lf 12953559197) (lf 68725718556749) (lf 1007715)) (node (node (lf 55528088969251) (lf 16107233392) (lf 55528088969251) (lf 55528088969251)) (lf 97926090784102505085681668) (lf 13134568224772871192612) (lf 1157564759124410608)) (node (node (lf 128654538801323) (lf 131952670539816) (lf 128654538801323) (lf 128654538801323)) (lf 100344827939109294114947140) (lf 1117024664621449384) (lf 3522857)))) (node (node (node (node (lf 73733) (lf 3178813) (lf 73733) (lf 73733)) (node (lf 8707709976289488486564) (lf 14362001462) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6375989319) (lf 1941613)) (node (node (lf 5570207763) (lf 3211625) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 139653412798566) (lf 35737953558553) (lf 35737953558553)) (lf 712729) (lf 132507192090799)) (node (node (lf 8117414157133615939732) (lf 14362386518) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200686117039) (lf 8523604047) (lf 68726792364093)) (node (node (lf 56628540203047) (lf 14228267092) (lf 56628540203047) (lf 56628540203047)) (lf 963883583311200390) (lf 13208364209366475784230) (lf 3211529))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 131954281152576) (lf 12819226795) (lf 12819226795)) (lf 5436465225) (lf 68726792429613)) (node (node (lf 30238247673875) (lf 3482023) (lf 30238247673875) (lf 30238247673875)) (lf 136902151184537) (lf 52232909905995) (lf 9372026984762365821102)) (node (node (lf 14966595743) (lf 17046741118) (lf 14966595743) (lf 14966595743)) (lf 141300197744825) (lf 1144036915530088606) (lf 69827243532351)) (node (node (lf 89464347826477860678582308) (lf 16912621692) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1663051) (lf 66527500755017) (lf 3195157))) (node (node (node (lf 1679505) (lf 3178833) (lf 1679505) (lf 1679505)) (node (lf 97318524526761) (lf 125358553464916) (lf 97318524526761) (lf 97318524526761)) (lf 5839151171) (lf 139104396091597)) (node (node (lf 720660063086346376) (lf 3219847) (lf 720660063086346376) (lf 720660063086346376)) (lf 1548349) (lf 122060489179290) (lf 141303419363537)) (node (node (lf 106113677893785) (lf 14228185172) (lf 106113677893785) (lf 106113677893785)) (lf 6644392003) (lf 6778806307) (lf 1153061708313116862)) (node (node (lf 8560118009301034123428) (lf 138548666662936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1053955576194228418) (lf 128108608659625) (lf 3178789))) (node (node (node (lf 1695879) (lf 3490139) (lf 1695879) (lf 1695879)) (node (lf 1387141674337476628) (lf 126458467762266) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 1761367) (lf 62129856897071)) (node (node (lf 4093878299) (lf 1187973) (lf 4093878299) (lf 4093878299)) (lf 139101174472877) (lf 121510733455517) (lf 206716307046456)) (node (node (lf 55528894308389) (lf 16912539772) (lf 55528894308389) (lf 55528894308389)) (lf 125908377182403) (lf 130307497435301) (lf 1157563659344281792)) (node (node (lf 4094009387) (lf 442420) (lf 4094009387) (lf 4094009387)) (lf 15906480331) (lf 61030076801099) (lf 3309867)))) (node (node (node (node (lf 1122437) (lf 3162431) (lf 1122437) (lf 1122437)) (node (lf 4228259887) (lf 15704342582) (lf 4228259887) (lf 4228259887)) (lf 14027448519) (lf 62129722712109)) (node (node (lf 29138736029715) (lf 3441003) (lf 29138736029715) (lf 29138736029715)) (node (lf 66524279136281) (lf 139653681234026) (lf 66524279136281) (lf 66524279136281)) (lf 991317) (lf 140203907735759)) (node (node (lf 4228128799) (lf 15301910628) (lf 4228128799) (lf 4228128799)) (lf 1144019871287591070) (lf 69825364451359) (lf 14020088513050138345532)) (node (node (lf 127005338443943) (lf 14630920282) (lf 127005338443943) (lf 127005338443943)) (lf 44535120453701) (lf 130857454854310) (lf 3195149))) (node (node (node (lf 684626317392527492) (lf 3211591) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040583343) (lf 14227767368) (lf 16040583343) (lf 16040583343)) (lf 7583965261) (lf 132507057873125)) (node (node (lf 47832447049751) (lf 3424627) (lf 47832447049751) (lf 47832447049751)) (lf 136351858360472) (lf 104576584825608357357895706) (lf 62129856946225)) (node (node (lf 12819095703) (lf 10201653272) (lf 12819095703) (lf 12819095703)) (lf 9445602264933595545760) (lf 6376104017) (lf 1720444884831944766)) (node (node (lf 97318121824421) (lf 10200973336) (lf 97318121824421) (lf 97318121824421)) (lf 12175256455500821782594) (lf 62129454227529) (lf 3227927))) (node (node (node (lf 918828892453732484) (lf 3162451) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 132503030849705) (lf 136353669906516) (lf 132503030849705) (lf 132503030849705)) (lf 102157552558725185994768402) (lf 9298240007368016167116)) (node (node (lf 828750302635262088) (lf 3441021) (lf 828750302635262088) (lf 828750302635262088)) (lf 68723839311917) (lf 8389369947) (lf 141303419347153)) (node (node (lf 2617548835) (lf 14630838362) (lf 2617548835) (lf 2617548835)) (lf 111063963566275) (lf 7181459523) (lf 141304359002305)) (node (node (lf 1400875) (lf 105564391079976) (lf 1400875) (lf 1400875)) (lf 5167996997) (lf 136905372803301) (lf 3162407))) (node (node (node (lf 927837191354318982) (lf 3490145) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 34638307581975) (lf 138553095848026) (lf 34638307581975) (lf 34638307581975)) (lf 12617996332616565440534) (lf 61030076833871)) (node (node (lf 4093878293) (lf 11275378728) (lf 4093878293) (lf 4093878293)) (lf 35738356211759) (lf 139103053717661) (lf 17181909176)) (node (node (lf 125905692598437) (lf 10201735192) (lf 125905692598437) (lf 125905692598437)) (lf 8412670172895966150788) (lf 127558718357668) (lf 3219847)) (node (node (lf 4094009381) (lf 14362001460) (lf 4094009381) (lf 4094009381)) (lf 14832738501) (lf 109412288176133265261412394) (lf 3244337)))) (node (node (node (node (lf 73735) (lf 3350935) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 17046683702) (lf 4228243495) (lf 4228243495)) (lf 14966972619) (lf 68726792478797)) (node (node (lf 46732801155093) (lf 3211631) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638497305) (lf 138555109113976) (lf 31339638497305) (lf 31339638497305)) (lf 8120868889) (lf 131407411994799)) (node (node (lf 6375596059) (lf 15704563818) (lf 6375596059) (lf 6375596059)) (lf 35738356228145) (lf 140202699612375) (lf 141304224522429)) (node (node (lf 1384489) (lf 15436226662) (lf 1384489) (lf 1384489)) (lf 7047028807) (lf 1908841) (lf 3326221))) (node (node (node (lf 630801) (lf 3162443) (lf 630801) (lf 630801)) (node (lf 62126769446959) (lf 15435874376) (lf 62126769446959) (lf 62126769446959)) (lf 114912791199888) (lf 139104127639781)) (node (node (lf 117657945956486) (lf 3375481) (lf 117657945956486) (lf 117657945956486)) (lf 1548459) (lf 122610379350171) (lf 13577312605488510992432)) (node (node (lf 1318945) (lf 1105972) (lf 1318945) (lf 1318945)) (lf 1597507) (lf 6376005665) (lf 141304358887647)) (node (node (lf 128104984289447) (lf 116558433779736) (lf 128104984289447) (lf 128104984289447)) (lf 120410282221763) (lf 57731139051561) (lf 3244315))) (node (node (node (lf 385055) (lf 3424597) (lf 385055) (lf 385055)) (node (lf 132504104607917) (lf 125358687682646) (lf 132504104607917) (lf 132504104607917)) (lf 12544200348022960848916) (lf 9298240007367613317292)) (node (node (lf 10671595675) (lf 3359103) (lf 10671595675) (lf 10671595675)) (lf 11658630518499183001628) (lf 68725718605853) (lf 8892402629997261095088)) (node (node (lf 6644097059) (lf 15436144742) (lf 6644097059) (lf 6644097059)) (lf 55531042021443) (lf 59930162274341) (lf 141304224751857)) (node (node (lf 11745468587) (lf 119858042454056) (lf 11745468587) (lf 11745468587)) (lf 7315529805) (lf 1117024664621465828) (lf 3375401))) (node (node (node (lf 401425) (lf 3424613) (lf 401425) (lf 401425)) (node (lf 11437260579666835849238) (lf 131956697071716) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14430027926) (lf 69826438291535)) (node (node (lf 10537361557) (lf 1089590) (lf 10537361557) (lf 10537361557)) (lf 69823350956063) (lf 1135028616763637916) (lf 8523849851)) (node (node (lf 1368103) (lf 1187892) (lf 1368103) (lf 1368103)) (lf 56630151028807) (lf 57731273482279) (lf 3326211)) (node (node (lf 12684992683) (lf 15704342580) (lf 12684992683) (lf 12684992683)) (lf 1695823) (lf 131407546245291) (lf 3424565))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12684992677) (lf 12885426230) (lf 12684992677) (lf 12684992677)) (lf 5302214727) (lf 1071986469458493610)) (node (node (lf 1712273) (lf 3424615) (lf 1712273) (lf 1712273)) (node (lf 31339772813337) (lf 131956831289446) (lf 31339772813337) (lf 31339772813337)) (lf 5839167513) (lf 132507192090855)) (node (node (lf 12684861589) (lf 14227767301) (lf 12684861589) (lf 12684861589)) (lf 12953575599) (lf 8523604059) (lf 8255266907)) (node (node (lf 56628540153895) (lf 589841) (lf 56628540153895) (lf 56628540153895)) (lf 127007486173379) (lf 13208364209916567371814) (lf 3547567))) (node (node (node (lf 1237127) (lf 3522881) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 125357211287616) (lf 12819243183) (lf 12819243183)) (lf 8781650092566125297862) (lf 68727060930637)) (node (node (lf 116558434312324) (lf 3408241) (lf 116558434312324) (lf 116558434312324)) (lf 66524279021593) (lf 12691900401952093700120) (lf 9372026984762366017742)) (node (node (lf 10805829787) (lf 16912449541) (lf 10805829787) (lf 10805829787)) (lf 11806208975238511067168) (lf 140202699579551) (lf 139104060407996)) (node (node (lf 31339370061861) (lf 16643981329) (lf 31339370061861) (lf 31339370061861)) (lf 4899512329) (lf 66528037642343) (lf 3293455))) (node (node (node (lf 9887797121271134814212) (lf 3342667) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 91882494582086001678942224) (lf 17046683720) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5704933443) (lf 139104396091621)) (node (node (lf 88520954929301) (lf 3506553) (lf 88520954929301) (lf 88520954929301)) (lf 12819194011) (lf 122060556427418) (lf 141303419363565)) (node (node (lf 87045020344130017658339344) (lf 589831) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 5033746499) (lf 6913040483) (lf 140754603065534)) (node (node (lf 128104447385737) (lf 128653061865496) (lf 128104447385737) (lf 128104447385737)) (lf 129207314800843) (lf 108807751488355205353373736) (lf 3359011))) (node (node (node (lf 1695889) (lf 3359067) (lf 1695889) (lf 1695889)) (node (lf 33538930286629) (lf 138552827412566) (lf 33538930286629) (lf 33538930286629)) (lf 14295793812) (lf 62129856929839)) (node (node (lf 1286173) (lf 3506559) (lf 1286173) (lf 1286173)) (lf 16980123837) (lf 68725718556701) (lf 811091)) (node (node (lf 55528894275619) (lf 16643981319) (lf 55528894275619) (lf 55528894275619)) (lf 97926681079912863791333380) (lf 13134568226422339960868) (lf 1157564759124410560)) (node (node (lf 1417261) (lf 136350717116456) (lf 1417261) (lf 1417261)) (lf 14027432139) (lf 1925227) (lf 3162411)))) (node (node (node (node (lf 172037) (lf 3195197) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 14630469686) (lf 1433647) (lf 1433647)) (lf 7449731143) (lf 62129722712165)) (node (node (lf 1812127763) (lf 3228009) (lf 1812127763) (lf 1812127763)) (node (lf 66524816023607) (lf 131957099724906) (lf 66524816023607) (lf 66524816023607)) (lf 8120885321) (lf 140203907735783)) (node (node (lf 1302559) (lf 14630469637) (lf 1302559) (lf 1302559)) (lf 140200686117023) (lf 8523603999) (lf 1711436586065690716)) (node (node (lf 88858040197222780681601030) (lf 14362001425) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1035941177349128326) (lf 131407277777095) (lf 3227913))) (node (node (node (lf 40134926082057) (lf 3227973) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040452267) (lf 136352327729216) (lf 16040452267) (lf 16040452267)) (lf 62127843434569) (lf 110016382146554406048989228)) (node (node (lf 30238650343447) (lf 3506545) (lf 30238650343447) (lf 30238650343447)) (lf 136901614182553) (lf 50033349713947) (lf 9372026984762097385646)) (node (node (lf 10671579287) (lf 1187847) (lf 10671579287) (lf 10671579287)) (lf 141300197744817) (lf 1144036915530023070) (lf 69826438225983)) (node (node (lf 89464347826474012186542088) (lf 17046683665) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 58829979623499) (lf 66527500754985) (lf 3227925))) (node (node (node (lf 1417373) (lf 3211601) (lf 1417373) (lf 1417373)) (node (lf 106114751783085) (lf 126458065109076) (lf 106114751783085) (lf 106114751783085)) (lf 5839151123) (lf 139104396091565)) (node (node (lf 828750302635278484) (lf 3375485) (lf 828750302635278484) (lf 828750302635278484)) (lf 35738221977645) (lf 1810525) (lf 141303419347177)) (node (node (lf 725166411895472272) (lf 14362001415) (lf 725166411895472272) (lf 725166411895472272)) (lf 13356277955) (lf 7181492323) (lf 140203706269886)) (node (node (lf 8560081976655523119240) (lf 139648178307096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1053962173398221003) (lf 136905372803303) (lf 3195173))) (node (node (node (lf 1433759) (lf 3318163) (lf 1433759) (lf 1433759)) (node (lf 1387139475112755220) (lf 128657491050586) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 6376054807) (lf 69826572574799)) (node (node (lf 2214830101) (lf 10200743941) (lf 2214830101) (lf 2214830101)) (lf 139101174472861) (lf 139103053766861) (lf 141303956185273)) (node (node (lf 55528894341157) (lf 17046683655) (lf 55528894341157) (lf 55528894341157)) (lf 125908377247941) (lf 129757943210180) (lf 3162371)) (node (node (lf 3288703013) (lf 12885426228) (lf 3288703013) (lf 3288703013)) (lf 14027432133) (lf 109412288176133265261609034) (lf 3326251)))) (node (node (node (node (lf 1220741) (lf 3211583) (lf 1220741) (lf 1220741)) (node (lf 7449485359) (lf 16107044918) (lf 7449485359) (lf 7449485359)) (lf 14966989007) (lf 68726792478821)) (node (node (lf 29139004465171) (lf 3457387) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542185) (lf 136355548954736) (lf 35737953542185) (lf 35737953542185)) (lf 696345) (lf 140203907735727)) (node (node (lf 6375612447) (lf 15435874309) (lf 6375612447) (lf 6375612447)) (lf 1581121) (lf 69825364418639) (lf 1711436585126035516)) (node (node (lf 95668787273862) (lf 15301640209) (lf 95668787273862) (lf 95668787273862)) (lf 4899528773) (lf 1071984270166769830) (lf 3244301))) (node (node (node (lf 756683911430455428) (lf 3227975) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8781505959783715651750) (lf 14362001480) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7583965257) (lf 139104396091627)) (node (node (lf 84023517438318590189256710) (lf 3473779) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1564861) (lf 104576584816600607743361050) (lf 62129856716849)) (node (node (lf 14966579351) (lf 11274616839) (lf 14966579351) (lf 14966579351)) (lf 9445602264933595480224) (lf 6376103969) (lf 14093884496544365527102)) (node (node (lf 101716168335525) (lf 10200989720) (lf 101716168335525) (lf 101716168335525)) (lf 12175328513094859710530) (lf 62129454227497) (lf 3277079))) (node (node (node (lf 253969) (lf 3195219) (lf 253969) (lf 253969)) (node (lf 132504104607919) (lf 138552693194836) (lf 132504104607919) (lf 132504104607919)) (lf 1744981) (lf 9298240007368016167084)) (node (node (lf 1269787) (lf 3473789) (lf 1269787) (lf 1269787)) (lf 68723839311901) (lf 6241869853) (lf 141303419314353)) (node (node (lf 2885984291) (lf 15301640199) (lf 2885984291) (lf 2885984291)) (lf 1613893) (lf 7181459491) (lf 141304358969585)) (node (node (lf 58827026554915) (lf 11274879016) (lf 58827026554915) (lf 58827026554915)) (lf 6241755211) (lf 132506789388457) (lf 3211559))) (node (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (node (lf 1396149973103861798) (lf 139652607492186) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 122609976533143) (lf 61030076833839)) (node (node (lf 6241361941) (lf 425989) (lf 6241361941) (lf 6241361941)) (lf 35738356211743) (lf 1135028616763703500) (lf 16712007864)) (node (node (lf 94569275629700) (lf 11274616849) (lf 94569275629700) (lf 94569275629700)) (lf 1026937276964839556) (lf 129757741613220) (lf 3227907)) (node (node (lf 7315365933) (lf 14630469684) (lf 7315365933) (lf 7315365933)) (lf 15906480325) (lf 109412288167125515646877738) (lf 3309873)))) (node (node (node (node (lf 188423) (lf 3375425) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 12885491776) (lf 7449468967) (lf 7449468967)) (lf 16040714443) (lf 68726792478765)) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119913) (lf 139654620758136) (lf 66524279119913) (lf 66524279119913)) (lf 991305) (lf 140203773485263)) (node (node (lf 4228112407) (lf 16107044869) (lf 4228112407) (lf 4228112407)) (lf 35738356162593) (lf 122610245099679) (lf 139104127525053)) (node (node (lf 26940786663461) (lf 15704342545) (lf 26940786663461) (lf 26940786663461)) (lf 4899528713) (lf 62129454243941) (lf 3162383))) (node (node (node (lf 368645) (lf 3195211) (lf 368645) (lf 368645)) (node (lf 62125695672361) (lf 15704342600) (lf 62125695672361) (lf 62125695672361)) (lf 131955422773392) (lf 130307900350669)) (node (node (lf 117658348609670) (lf 3408249) (lf 117658348609670) (lf 117658348609670)) (lf 1548443) (lf 121510733373595) (lf 13577312605488510795824)) (node (node (lf 4362346527) (lf 442375) (lf 4362346527) (lf 4362346527)) (lf 4765294659) (lf 761889) (lf 141304358887615)) (node (node (lf 128105521160359) (lf 117657945423896) (lf 128105521160359) (lf 128105521160359)) (lf 129206375243971) (lf 66528037642313) (lf 3277083))) (node (node (node (lf 647199) (lf 3424599) (lf 647199) (lf 647199)) (node (lf 132504104607913) (lf 126458199326806) (lf 132504104607913) (lf 132504104607913)) (lf 121510330671253) (lf 1957999)) (node (node (lf 120407194837147) (lf 3383707) (lf 120407194837147) (lf 120407194837147)) (lf 11658900736126696652828) (lf 8389369941) (lf 9445818464107209818288)) (node (node (lf 10699552938607316860963) (lf 15704342535) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 55530505183301) (lf 13134568226422340206660) (lf 141304224751809)) (node (node (lf 129204361732267) (lf 125355600674856) (lf 129204361732267) (lf 129204361732267)) (lf 6241755205) (lf 1080992019110461608) (lf 3408169))) (node (node (node (lf 663569) (lf 3457381) (lf 663569) (lf 663569)) (node (lf 1396149973036613654) (lf 136354743648356) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 122060220711062) (lf 69826438291503)) (node (node (lf 12684861595) (lf 12885426181) (lf 12684861595) (lf 12684861595)) (lf 69823216672815) (lf 1135028616360984732) (lf 8389615723)) (node (node (lf 30239321546787) (lf 442385) (lf 30239321546787) (lf 30239321546787)) (lf 56630687899719) (lf 61029942616103) (lf 3350935)) (node (node (lf 15906218155) (lf 16107044916) (lf 15906218155) (lf 15906218155)) (lf 5436465227) (lf 130307900137643) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p2314775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x300634986e097d32fa453e4bef85da19443298bee97fb0bb4327864d17df224402a8bed85de1c92176c7210e460bb44484be9948216f44f24be795ce28f42de89e095cf168c2d289d6912313c457347158e2a233c3c48891116217bc25686e88e9b0c3434b874c97bb23143764ba9820a0fe45d44b9d8022003c1374b978e0a2fc25b7c6910b252d3e1c4800a91df2dbc376487f9236185c489431d840e015213ac2f90e6506ae49181ab05021bd4491827503562d3c47f8bfd11ed06ae4918b9d11de2e5c4918275169e23fc37280130022003c0d5859d11ee09bc3fd87ff0f021e143ef887f17d2158c48f89130b96176448b8bef11e506ae49186f7124609d45a788ff173a23bc008800f001a0abc47b88fb11e609bc3fd87810fbe20840d5892b0dfa249c3ae891f048606cc2e1890284eb248c13a8bdd04ea248c47b8c01063a23fc3ac87631256247c47d828517da23ca18ec59d052e23cc2ec85d30bb6244c48b8903123e2d4c43d887d0f021e0c45388d5158a249c3a8892b0cd210dc360831d17cd300614086f697ff2fd43874bfd850623ea5facb5f119d09d6491827517e92e5e47b8b970de92fee3448b1c97eb1bd45ce88ef11ee2e5e008800f055a0abc47d88ff11e609bc3fd87810fbe1bc4008800d0b3a2e5a5efc56f0e32118213acbf50912240a0d5c011001a1d5c48f8243035609d43a88bdf06412fde2858bf097eb242c055892308f614045fb88f70dee1674008800f001a23ec5fa826f11fe1fe43fd87590ec61e243c0892b123e2fb446e87df11e61cd413a81ae97eb0044007826f0ff21ff43c4878311ba23545fa4bf991be21e25fbcb9d11de23dc0558011001e0ab447d88ff04de1fe43fe87890f06237446a847b17eb14045f8892b0ea21474493890f17e70b4c5ab4bf185f21cd242fc8c310bd2e5e5cb81ae97df004400685ab048606ca5f6c59d0bb2174c5f38913122e09d42a3866916f62d4a5f5cb3f10f12fa62ce85cf0baa2f965f2891697cf16742ec85d31226245c5a9866910fe1ccc3c288e497cb2d4c4894be380c20c0c40cc7a5113e2062407c8cd101d2f861bf858497bf0b4c4934bb388062eca3d4c0610efe1ea25eec2810de92f6e173872497b30d3c1c74bd78cfa1cc25eac64900a91f963c387e497a718d436e4bd191861f825e7cb5f10f12f365e387129797143439c4b53802600445a94bc98c9a2ea25e3cab90ff92f163348bc38a8e16125e0c5470b112efe5d587de977b14945ddc6a30e892ee63988b5f10e12ede1188074976b173c3784bb3880a1cc25d8c80d05bd2ebe46987fa975b2d7c3994bab91a621ea5d4c64f00a92e9e56987dc974b19cc2c64ba391c61e0c40382769743200c46f881e973f1e0c46047b991961ee25cec4a112052e6e39a84110e652e6617c82768f7723343dd4b978b3a004400681870366245c12185cf123d2e564628b010b0d2e4e1b7805497231ffc0d787e38f0a1f8a5c7c51b078e13325c6c65300a92e2e3ac8b898ba60aac3794b878d1e1d1a5c2c4f30e412e0e3898b81917e2dfe46988d096fb2b4c3fc4b7b90f6161c5bcc78111092dde283873496a32d443f14b758cbe16525b9c3c9099920063c3880096e30bb402a4b6f917e2db646987fb04dd2dae3af86f4969f1d643af8b4e96d32bd43ff4b6786da11825b2c37909012d8e3998b61917a2d7e46f88dc96bb2cfc45e4b5b9182230c4544b598a3a12025abc4d50e252d561be858496a7151c2b14b51915a23125a7c92b0dfa249a3ecc8bb0fb12d363aa872096970de423e4b498022003c13788f6968f172c3784b458c7a1c8a41bc8bb106d2c1658287fa968711144834b41850a061c13785890ff22cfe46f8882967b0d842b14b3b8a8e158259cc10b09fa0fac1fc860896270fac58940c391ba238c3c487830ff2207c403826d0646030c13c4b378422076259ac83d119620aa599c5750ae20fdc3258054966315d42b883f706e12c7e2118b1e965f1a942118074965b152430785f096571a1c3054b298a92185c2f74b278a92185c56185ef164b233c591c8df11212c8620f8b1f846a01d258ec7570e892c6e15f84ca96330a0c2cf86e50486061c0b68587162f06b458ac88311be1f72589c3ed0e412c4615f84c6961f07741654b0d86260c4403a4b0b8d2a2c263a98744960f21ec582c8d3117d2c0e4048b01915a222257fc18b031a2afe55f800695fb09ac57dc1610aed2be618985270e9d2bde15e872695eb1e1443f4af3816209e2578c18704ed2bbe1fc860295db11e45514aeb8bfa1cf43914ae98aee15bc2ec817695af001c0b78ad695cf13bc02a4ae585d62b22571c6a10d3e01d2570c7a115bf011c3bac7750f292b7633085868edf1dbc0034adb8792182256cc00715af011c3b788cb0f252b5613b88bd15a7237c4014ad18b661582567c7510e8d2b3641e88cb10992b2e4418584959319143218054958f14842614ac58c422b0e169871095830f0c1aa4abf80c21dcc46687a0957b1e840304abb8e1e2ae63c188d4956f0d443014ab58b4e1bb2559c5b30dd92ac64fd85a713fd2abe14d8a06955b293c2d38a529557122c24f8a3695532a9c503829b13d92a9e144828f13dd2a965528a7f1512167c54b4aa5954a29e42d38a7c954b16842d98a8695472a8c24a848b14912a8e52a848314c9) (q (ReplayFast.packedGroup 6 0x3366372858885730ae4661c991194312244c44c5185020ab4628827898a7122c4c8478585e61e12620c18704f530864d086890dbd2d2e3478689133a153c4d047e1810a020c6294789910a1e063c088b30dd10ae665087e105721bd44d442b99942260415c8b4b135a26c46518501099e30843c447e19942260415c8b4b135a26c46518501099e0a043f089a90f131bf43c489a5157631044cc47898dfa021c0428cc30b3a1bb445e88bf0f121e0446e88d10e621c3c32f860d0dbd330e37e8087010a330a55dcab30c422aea620c6fd010a020c49888ed18821e2446e873517e20bcc4c28337059a1c4c4be88d50f061ff4136809308ce33461b6800a98831bf40438085117a233c376870f0b3a183437189a50b7e26223f0c9810dfa1bc42ce87e108fa0de462089990baa172c2ec89a5133a25e433481870e6232442c54c418dfa3104668897c9883167446e88e30f121e0c46788870e1e18844d285db0b9e25e44ce8c258a8e31023f0c9810dfa1f841568c2499af2cfc4674cd58f06201c13d4cd380c624c406480ba99a30a0437e808501061cd45f882f3130a0cdc15582cd12f21c4c0b68ccf91b620041354ca185722d2c28084cf00ce018c29784bb18b632844d44ccd8d76332646e8cb791be2292650c9b1135a1bf46648763134a328437782ab196e23743c488cf0e1e18343108999190e15c265bc06512621cc432f8669133a065c2ca4ca1934a26c44d686fd0dee328438788cf0f12237465b4ca1934a019c032860d0c4218444cc8ca11341332e3578602999326044d886fd184b26145f888dd0f12233c6128712998f0bcc1668330998b2fd43894cc38dc61b84306865f19831c3c65dcbf50e6132de4d686fd010a020c398873518ea197c17989a106620af43054c8396fe21ca5a5cca300ce018c275852e911319842a7858490f7128c4ba42b99112328c024804d0a3a13f465a80671262012447687510dea1bc415c8979055e174c3f0847d17b221ea3f0c063126202ea15cc7510de21bd44d282b9133a33044cc89890fc232ea401c0ab16951f864c484370b3a0a043a88243196e229445487890f06200c44187e11302061c6418277073e0bcc62b858a998306743a886f10ab2177a65fc2cd0c1a1c8a65ec2f30e8d31de1bc8c7685731d4437886f5134a172c4c482b9197726141568cb3894225d243dc0a508cd1fee0498cb28573262421b89990ea21bc42ce82430572229c45487810f061fec43d87e1048626644c486f10b3a1bd4140897d02da09ac0d982cd074e1c8c306856685731d4436186c10c1a183c32f82b899730bcc62b86bc996f1d4436186c10c1a197c33082b98572268263ec803110609dc2c382f318af197c3a348898092013428e84fd1946021c042875318fa222463286e30dbe197c347899d1342153c2ce8c5b135217542ed86f51332315c4bc4889911232d64d48c5b893e2622444c049009a147427e875318fa1bc4362888898af25f40b68c570f12220c62d858698af1fe443c856318ae32ce1ab84669113268437885cf133a153c2ea89990bb625e42ce86f50502021c04286df0e8e18341798981030e222423e80ab04fa200c3c4887912fa32c60b68b3a911326741bc85890f0b22243c2880904ed32be185874697f32fe44014cad85f22602655c087010a1b8438c86dc9953021c042875d194f173c3704c758e0631d2652c19f0d79328e64d898c9943180c64fc5cb0d5d3276306855e9937124c4c44c99813a09ba64bc1870b0d2de60c386e90b0e2de44594ba385f22e8c5f84c9591c6324e46188069923238c647c8c3110d32360b6826b16d22cf2645c6370d613226026804909fd321e02588ed02ed32160c38978990716742e585d5133a2694640c18718ff090c0d842b98e8e1c8c15c860498fb021c04286890c6e1b7a63dc2430d7931e6166826a98ef197c2c24c758cc61cc2639cbcf0ac131c62b08c6f90f222c63c488b10dd131b646f87f898d70b343934c69960e1582633c78911ba2fc44c04c658ea61c8a631c7530e41318604280810b3a16ec0e9897898bf23a4413c3230f0f1e1c4134c5d809223b40524c5b830e260262cc6730b09315e1668093050209a44be4c558a161cc2629c30b06713146058897495732ae443e4c4f886e1aea626c4370d85312e17982e7066d3126339858698871bfc6214c4786be157a622c44d0edd310e30b87109883061c2c44c3f8eba1c8261ec277100e1e0c47187329877197c2c94c398a92183c2d9855e986f001c3eb8773919a1dca61ac14315c32b84030477f83b20d041ea850d0a0e1fbc1da877f108d30ce0fa81ef065130c6173872295970dfc21b86bb114a237c5654c2f85ee02d413c4c2d8bf217c41ec83b498571bfc30b8ac298531c0c3398274984f04fc17b8326984b0b4c4be4c2393023086144897c8f271e4c0234abb957623023b8c3610abd1dbe3b8876e983f0b4c3894c1d813a09b260dc55f157621f260cc0610d021e9c43788a0982f2da42b0483d919620f21bac35107d20dd260ac76118262dc45c2c64d1709304e392872309ea2f22608c5470a922a243438a9096e30bbc5b84c0f87e60fbc2b74c0d94fe16d45214c0b96260f2a5b7c38b16dd30261fa8370980f0e242c985990d26065a5f4cbe9180b300c4eb85b71475300e2e185b513bd) (ReplayFast.packedGroup 6 0xfb432d4d718ce61cc26b7c1e1059535b60b0826a9ad7128c4de4d698a0211e26b3c51d0e9d03ee09380fb029d35962ec86f2996f1aec441ccb71105358e1e283549ac3112c5254d5f8d7a35763888bd596fe229a571c28913e5195e3258bd48cab195402986568993197c179894d131a24245718a590e721ccc28086fd0e0a295c5258d5d159217ec07084f1099135764a6898d12121c9c44881e115b6002a6adc28914152b8e1898ae29ab31bfc5964d578ac2159c2a583649aab151c33485869aa7230c44385869aa316dc63d4d4f80a2013c32c4d4d826a04e423d4d4b8602146628c87349a932c141354d4789ea13cc02a4d45886e19842d486110d75350e2d086ed16ba16226a0c54f0dd12cc6598801b0ae934ee1f9843c9a6f17543784c638eae2ed25dbc029176d2c3669d875718c634fc69b8b0c9a7f1a5c69ec3110e8d34ee2928b0a9827304c69cc0170036119a69bc027005611f267ac3f10dbd318e3ab846d05721c941668c630c1a0b9c4c2897d19ea1b143784cf599ea266404380850eae32a4370899d0b3a176c4c08979050634c2586c075161a149c3a44d3182da34c46584d3592d201d2699c5470a922a123cfc8cb0f3d34c65b4826a9a5f0d441e64beb8b0a2fac2af4d2d802e041c5e44d2b8e9e1d14185876c9a53122c15c489b9196226a693c1691a4b0b3c1354d23858a1332690c7510e89347e3ab86f09a3b1bfc30b870e98ab1bf462a4d1b8dfa1c3a68cc2430d85345e2cf855e990f15dc2b785d9190d2f4e04380850d0e2f4a42ec8c310b9328665082b886570ae419584eb09062632644c5b50e1e2ae42b04931918621f215cc32b057213ac65148ed9916239215cc9ad19120ae44be47838eb21bd215cc4cf0656260415c899108f602ac23c8085010623b4498800b06a60d3c2668467057e0b146698783066226c44c286fd1a2b0be46854d138ec62ed2686c2b10ded342e60f8283195532b637e8621178a335c387483b918620ea655c8d5192609e2405c8291015322e5808584990b1c0c399478385721e0a63ec63d19c131b634c874498cf0aa4198432b8092013419584f898b733cc2c2432b865632d2628c16d04dd312e5b087309697308c3764807810e021432f86730dbe18dc4d0432b9a16316c4cc82b91a1a201c4d886f50de21d14140859d06561a3c5a585db0d8a26744bc8723059a25f40b68981030e09ac6368c7c86571d143a486f50de20cac37886f51312177c1578cb28657269432f859d05e62664025804d0d3226244d08659086e183c39182cd0656261465686bb19fa2092403cd0b132a141c382872b1a1a316c4cc82b9100e26946258bb5133a151c39888e31186221c6338c511301319e043808500ca019c6558c8b0dc531462ce85db1909312e04380850cbe1b7c6548637133a19cc4d04807932a141c3828c67130a1bd4140898118961cd447188c3100e09e462880ab08f62642625c0850106312a633c9950a0e1c1463382cd13020be45f888dd11be207c37a8cad85020c8c1908145048625d4157897898cf2654283870513321c8c3068cad18ce26742cf86690e6a239445688ab0d76344621b898898cf1bc42ce85d3131225e41218c4d18ce2292686cd0b18b626644ca82b911da013438c87510eba1d7c4d889a5130a1c142838ca1132211ec6568d0d08f20de4688899d07120dcc66984669a23167c5e28c910e69343e64887309a1b32b423c86f70b3a0de44ca85070e0a019c026873511c6239446188ad110e22ac5e2899d0712163c2e989890796180c4bc89a10486183c6264d0b8092013427e4d09810e021430686170dba1a1c4d04c5b8092013462d84fc9a0f2e043764d058712340e4768931001534062e5859499ef2d843764c5b9312316c668c49f1351330e3318ccd18e9316e62d8995057233d44d28cd113421c1c661859d0b9617644c4899d12f2153c33084371a021d142e5899d1362141c39888e31186221c67b89809a031d443af89b1130a141c398824319ff23943608cfd915a22aa661cc5b0572012c47686f70de21c642b78cc30b2a15c40db8176998724c40338bd908f2330a67bc59d0bb23216642858699a3012c4768067009a18f430183cb06a22ba262dc2b900ca0124476893100ce013467b8c5b135233f467f86af0b9615bc66884f899ff1d4439182b70e9133f603280670e3218f45a386aa99f71d546184cf991da24c46684cf7996a33d63238087010a1d742ea86e299e70de423c4cf18c1e33be2a4856099db17342b747a38f460182675c0eb01b533a62e4856e99cf075417982ca99cb0c2c3a447838f061d2243ac87710e9336e37f86110e1d1e0e15c806700ca0134025804919b632d43a887570eb226b44d2874f130a13f427f8ce50cb61aac4d08611099e0194498804b11da002c4c081e512fa0a0c16582d3097e1c5c46a87830ffa21f4136809319be26642a4846706ae157c2da898899cb26b415c84cf1262013402588ed00162604670897d0506183432e82d306da1c5c46a87830ffa338c1364b25964a17c2671c09308cd33861e48adb0592133266fc36d19bb15bc2c7835499b70ae4267806700ca24c4026804b009223b438e89ad00160afc3a7898112fa0bc43ad8759134a26a427e8289099a0f241a889a10d56196c37f8abb133215dc2b785cd02ed))) (q (ReplayFast.packedGroup 6 0x22ec3bb48599176223a42bc8bb10c91f4645d87d08f6b22ec3da47af91761eba3c7c8bb0f1d1f2646687c8907f233441f47e9919a1fa23e7c8cd0f9d1eb646687ac8f8f232c3e34815919620523f3c8cb0fcd1f5646587d49093230c42447a791861e9a0afc8d302bd215646988688f4b237c3d2479d91be1e72414c8df10cd049641481248f8321dc3e0484b90ee21b21f2c8ad07c91ba645c86e8909322d437447cb916e1ba222ac85908a91f2642b84548f8f215422a47c390b611521f2c84907c91f0642583e482bf1f240af47a78f96057a3d2c7c702bd04963e181248f3b1f0409240618f4e01823ccc7a500c1011e3ce80468f2f1e5c023477d8f32011a003c77d000d1dee3bd80068ef31de400347778eee001a38ac6ff0e2932b62cf8cac81870a1c06148198cd22062646c5bd191932263108c8897d7151c5f54c078012301a57fc02115fd2ea60418ba897fb1d845fe4b278dfe2c9a69dc5471a852e962a78ba49a5f167c6aa4cb18b4a32c23a6c75b0e992cbe0158b2e816f007c05b424980fa0922123c07d048d092e03e824a828f01ec0a340a1801e0282122c07d048905c6008817082e700440b94191804206420c7c021031d064e01081928707008c1c1436780260d9a1b2c01306c900ce006803280630034018443980fe10e2604c6fd15852f6637e873296531bfc5944bd38ebe30c259bc0871a752c7e2e48bd2888300ac5ec401b8036302221fc087087d0e36015838c872300ac1c8439380560e4a1c7c02b071d00de0128036887b021c22040a5810e10f200bc0170149029e00b80a68153005c0544263810a098a130c08504c10996042826482a7020c0a94035804a00d20f4c1e9166d053e041814e86ef00ac58f40bb804e02ea05ec0270179065e0148196817f009c05f437180360dc20a8c08302a106660148198833700a40cd437380360dca0bdc01b06ed006600c817a82f300640bc4177803205da07dc08301f530ee00b8d8496430fa4697437580360dd2571c14505320c8a178c10b09fe014c17843f38716166a196cdaf07e60cb45c448c199921cca459c8d3116635021f9cd8d07e522ae31b8722910f0b9c5d4833a87e70fcc6d7487d829a0cea1f9c3f3065a3682264c6db08321b8a1f9ca4f14a6132452a8d6b149e294c2648a55155a0fcc1858a590cd20cb4179887d14ae0b9c4438a4d1b121c8c39288ab1186230455a88dd9ab627ca455c98d121222a447186bd190a08e4528833b020a2b22443c3f3061629644a6898d060e0c2403a8a0b05e62b8c455487d87e60c2c52c866914160bcc37e873311c6230c4608ae31569132651a832d0556359452684c907e50e561ca86ba899336242cf830b14b219a421b8b211186221c5e2837f14921aec45288df11ba0c2c52c894d131a0c1c184807505e61ccc64286fd0e0a294452b8a4b05ce0f1c5c784c910f92c864548d890d750cb61968dae91a30f1c34d8602865b0cb41f9830b14b225344c68307061201d417989090ec61d7c5298a570dfa30ec39988e111a623446cd85d3129a26342c98b21084a1a6c5288cdb099e13546d94c3b87e625344c68307061201d419685d3121230ec6cdc387001522ae527898d1212294c55686690dda230446188e30e66321437e870514a2295c525863d078e182439381e1112121f6163860a865b0cb46d743db83c21822196ca4f07e60cb4505830b14b20bcc18b819d1316241c3b1875f14a6295c33486fd0e66238c47088e51186234c456887d110e234445583db1b3537461438af287b71bf4334859f1aaa151c3108b3b178a063435d855f0e2207d421b83da87e728d41f9849f14a9225e45688969b9f05d40e94dbf85563592449c26b0ffb230c3fe47a191a6224a3cac6fd1b8619e403087a1119a1e546df861f0c3a011a6e6c63f0c060fa42b74dcb8b3a1bda1f9c3f30b3a0aac37b4ba98e462ea43924dc98c7218ec02a4dc795921c8a3cfc79f00c1371634487469b87138c6e0c2db0e2536fe388870f05b60b6427080469b7b088410f82769b770c046dcc50f0e6936de04d82db04d936d617f8ae09b67130c5254db18c1a1c9a3cdc04710de1e6a1f9c3f31b5f29546d6c49f146936ae37f8da98c221c426d3c4d51495333621b8ccd18a90fce1f98da59492368e2448a349b43176c3794d5d894226f21f9c3f305561bd2418cd5d0d750fce1f982ab146a1d643b1875f14b2294c52b843710621bdc2e98a4e9b3f31d45fa8cda9b3b02ac13d48319062366e5268b4f8bb21bda418c6fd0c421aec45488a51186237c44388dd178a0de441843f385562634484865f169e366c52985db04be1b6c19986e105ca0b8c1f980549b37197c3a38a590cd22e245274b4f8cbe253448487590ec629645298669149e174c5a785929b331bf43884d698a8e2932418cd690e610f6e19f83da8ee71dcc00343db8d7a1aec12283db0fee0d9443788309b2f162c0558b649b2b135466d4d93848a1dd602387750fe5364602383650f2e20be45d882e9b1f085410982769b1b0aac52a8d6b855235aa6c5c09304d920b6466882c9b1318343108c3114ad361e3078a509b0b03f40544d83891a26f26c0ccc90d7935fe3808d7d89aa1c3a5becb7d04f535ee05889bc9af31a643a74d7783ca0b2a6bac18b0aa6161a40cc66b0cda018440c83049ae7) (q (ReplayFast.packedGroup 6 0x3bae3988c750cd22a12774cc391dcf2f3c63a4ee599fa1aea771c01d0042255c770c16d035d3b7e03f807d0d813b763388732971b19445c64edb9cba05b44cb4ed9914e1aea76bc8b9149d3b563c580329da706cc0d7821304913b461b186231c853b3e307855e9d9b0a7c14b8a2e9d97173c37b4ec98c521c42652cd2f0c42329459d4ec7836206bc0f782489d8b133c6354ec3854605141934ec18aa606042c34ebf86a20fa41b94ebd9d2211a2641cc830a893aee0a280a09d7310d41f086ba9d6f024c2344eb5811202da759c21503613ac627584649d5f1ff41364ead8c4e1aea755c43713ad3aa61b885769d4f2f1c13648ed8cfa0df44768bd69bab01fc6ea4ea581a2034c08181509d47112c3c04ea19d22119274ace9509853a7e31a856e9d3b10c41db4e9b8aee232c3044e998b92191c2b84e979522152453f4e958266132a749c1470f321f12748c0fd002d3a3e07e84689d1b18f43934e8b87c62b7a744c16304dd3a1e1f380a49d0b25f400488669b4f137c6d34e8397ea1cd2740ca4f0cd2294a73fc1870b1539f62a385a50ac537d66fa80a09cf719cc5444e798126119273bcbb30a8939d60b18ad89ce7000c00284549ce3151c6464e6f8a9227f2736c9ff0cd227ea735c9fd0cc627fa734c7250e46194c4484e678a9a152c3b94e659c020e245984e63900a238413c8e2f0e6939863ef81ac97db2fb456482ec9cbf110c5344e5d80f201f40d9421f842e087c0d64345868a1e026f6c2791b7a37b405b4e5b86c2159a72cc6691451395e53e866314f5395651586631459394e2a48a6097db13c45f6423b8d7a1aec11d8dd49ca3111c2aa88489c9f04b419b4e4d801200a2725c5f107b217e2724c6410aed391e2e485709c8b188c21a86ba9c8705b42b34e4199de294271fc41d164138f634385929c7709bc373845b0ac538e65b4826e9c6f0ffc1db4e35888e11243b74e33944e172c5144e318926287a717c501015611ea716c4530eed38ae31880471131330e3078437198538a621b86630d75389e4cd895b15c138962e28a3a9c472eac5d785630ff609ba710c5551c3f11443c04e1d830a060455f4c4b98961bb270dc1610ae138662ba856f041205da607cc0f0149233612188cc981718f46058d470e41385e0c38c489c2b2a3c21b8a3e9817194c391820703fa15dc302860906da107c6054e13907a1e4a704c5cb0baa382421b8a869c2318f439087230ade0fd4707c10b09f138363bc87b69b47120c6d14e0b8baa15c2704c5cb14791bee15686fa9c0f153c33987811c0b23843984e0388460e32700c5cb0b2537fe1218c4c9bfb0db41aa4dfb882a02926fcc0a10ef21ec26fbc5cf0de537d63d787969be7023c25c4def9bde13d42798ac916e21c8a4caca5d0a0629aa012c995001200926f8c2ad0de937be390872505de2b226f6c7b50f4537ae3c088e09bd3051c3be87c49bcf1ddc4204de58a8e1e026f1c9f70a0627d26f0cde1054a0a6c4e84de193aa0a7c4f74ddf9bbe0a4c14f89ec9bbf274414489d29bbb3774283850b14b53776534850314ed376e233834f08f9376626a8a729baf149429380089bab10d42188ae09ba7285430b8a109b67127c4eb42a7854e00bc0d94daf89aa29da6cdca830b7627aa6c6c12d029d36266e486029b0b108420e83549ad700ac013847c9ab727244e28d45137535560a285449a871c0437f8a6e9893153c6244d4189aa29ba4b8c9711a632a5430b8a82984b2a5454d8a8d178b19842f74971952a2584541496d9a6625a630b855e92cb21b440e89618a92157a4a0c941151e185c53e495d950627ac5468c251439256629484250a5e01bc09b86af0b1e11f24aac4250d5e14b603785308a5314b4038852892a301b40348530925324a424f84a3137524a64e584a114852476494891c929b04dc05f49498b6e170453f4037810200da4a2c94513a60a344d9494585460a2c4db49418c22188453d493d938202c45074939926a13f4230493588ce0424230492d83f21812494c48b094626fa492c48b116d24861a8836912212476532848d139524664fa848b1401245601580290b3511ce239827a9223180c469865c921b232c2bb49018b821bb247ec59f13c123e61e483c109760dcc23048f5852e23c60b6826a91bf0f241aa48d38c0607fc30548cd828a0a8c19448cb83f605da461cba10641221e3b088869177169469848b98b3e2f12005c921001522de48688ba916b242445c48ad920222da44fc8fd1169223e49488ac90ef249444f486f925a223a436c91d10ed21a6482886e90cf23e4436486591e221a242dc91910cd207648a886480eb23d442d40259222207200ac015004900de00a8036806b005401a403380f200ca018c079006100ce00e8032806300740184009801201d2005c965001522ee4a8800a9173253400548b7928a002a45ac941001522b64b6800a913f25a4005488f92e2002a43bc961001521be4a4800a90db24f40054869926a002a433c95d001521964ac800a90b724e4005481d92aa002a035c06b001501a6034800a805700ac00540298052002a012c025001501b6036800a804f009c0054047903a011a003c81d000d1fbe40e87ee80c321bc030477b90de1dea422c86f10891e4643787908f33227c3cc477d913e1df23bcc89f0ef1210e44f88428eef) (ReplayFast.packedGroup 6 0x30e2798cf31098d40764ba800910c9406e1418276a03319844fe501785ce261280ac24115c13ca626183c91a0524164828f289e0f24147834b8d920a2e32796c9051e59371e4828dc69bdf24146f7431d920a0c725c9c905172539a64828e6897db24145f642ed920a0bb2726c9051c99302e4828c0a80d724140354951920a25426c4c9051b1101a64828068804f2414013406d920a01b2014c905005100ae482802a922b241448a4ba9920a2ea2443c905110d351e4828d468caf241432b4dc9920a37225e4c905179130564828c1497df24145f74b71920a2dc25fec90517f922464828890966724145994ae9920a2ba202ac90500a92b264828ac895cb2414572501389122642808c10b02020b2a807cdf1002d3c8e1428f229b232dfc3c0870f1b860d0c27084df1b214036234900b820e005a804c3f706e5401e3308c4ea00b1c142888730a00740046b5c9051ad5400645b8fff891221a27fec3e907953fee482806900da35ac2984ff990ee3fb64828fec9fef188459d4fef920a3fba7fac103066d3fce082814e9a930a246a486ec9fe31a642cd4fef8cbe19a448a885a9fdb35ac492483585a61c5a1b1c36306ba20d256cc185043e161a0b2c16b02ca2b627f5c69d1eb53fa638886e50ac13f9e28f847a9fcb0e3c24045178a2e2f5a7f1c33f00153f8638285110e693f7e3a987489fbb1d7c3794fdb89863f6621286029faf1a7c290874e822f045408b87349fab1d3c36587489fa7090c1698d5e9fa31c447e7cb7f10413f3637f87129f9308747e44fcb82aa09aa7e4c21306413f1e22487809f8b022456c4fc38dfe22ca7e0c4d90e021c4a7dfc75d17693ef61218fbb886e1b0261bcc3703213ee6167826b03de0c827dbc6890ed93ed62e885949f671c0460f4fb1881a16127d7c82116fe307a7d6c7d903213eae0f1860a9f5308d418a4fa785a60be414188e311d23e963fe8c930f0e09ac13b819f1f470b4c1904c2f850630ba7d0c1691ce93e7e3318c849f3b174c37b4f9b8bb60ac27ccc6f50de217641584f9782da32227cacea70e213e4e0cb85949f23065c2cd4f8f8cf21e7a7c6c30104f2048439a4f8b8c56390c1ef870e9f13022c06d4ec985b23b227c3c301015e09e27c2c2df0efa2042272c4e50e1d3e0e1a083b49f03202c13d4f7f95a609ea16ec77d10220b72637c5b718dd032e15680ca9efb22c445e4b95830e0a4c5ca89009ef719847bcc54f16f13dde1148262979719bc5e54f759b1e1b027b9c66f0a2e1ce27b8c32701e20c82635c60d18d53dbe0b3826e9edb19bc28687309ed70af43024f69847a36f435e4f678cbe08da7b2c1951ec7094c11b4f618bfe0b2a7afc16f04d534960b78d249ebb0bfc6de87329eb7078c3024f598dfa307a7abc22b03353d56144889e9ea716ec0b68c6998d21bb27a8c13902660b2a7a7c5930b321a4c0cb4f4d8a9615343b74f4b855e1bd27a4c6870c0a1654484c22b032d241648489049a730b4c47849099a72124c4844cd9830e33627a3c37f11113d160b682431e87224c41183209e83035406881298252054279fc6990e8d3cf63ac88ac9e770c2c3ac87489e7318840054f379162233a79ac75f17b53cce0a881271e5e131a798c41d09953cbe096815099df05bc6774f2d8c8218fc02a4f2b830e154413d80b30eed0c7639187210ae2042c18e4f2989d61c9439082e905d60fdc02a4f2781c2132a792c8850b0d3c8e2cf8547196222ec0c3887905a62cfc569858704f6206613b811f10312d6e35d8b5b0dd92dee0c38b7a9e4308640ad81d89e3f0b4c14b8f1d82da224a655c2f91956302278dc5b70a92198c2af8f199aa233c65d588a698df15246378cf0995b09e478782f70f3d32961ea836495af31bc2af483582ce2b5a1cac2d90c5a1c4219fc6fd0c42151c2cf8669194a1ccc78c833f0b0a2fac6568885191e004c1ef8bab16fe22a459d87111dbe1af407c81f50f360c643fb8813048a32c416e433f8cd21bf465287310b3e151c3108023072a103478d88a9114e24c46478b7f1676157c5a98d2f0e1e0cfc78e8835070611c44244f1d87be0554416877306ca11244244f1b8dfa19a46528731081a0e5401187331e32048c2cf85470c423b7c35d87a910723c6c2af8af511ae14d43874f1b881a0cfc2858382994b19a42cf85470dfa188447188e111ca24c46478b7f19fa2cec2af8b531a5e329438787111dbe1af40fa815507be084c07c8adf0f361fcc3e98245181205c21cac6690b3e151c37e86211e361cc447188e5126233f41ca855e9e3719a42cf85470c423c6c76f88a912620e5c2af4f1b8cd2167c3108c4f004619a42cf85470dfa188445488a7114a24c45bf8b5f1676157c5a9870f0e221ccc0fa835f01f23c6456f8f109e3319a42cf8621043a085469788830d793c5e29286a30e9d3c563ac8df09e2704bc05d4f11881a048c55e4f0f84f2087413d4f0d812a09b2785c2d30532224a5c9c46508ce042c5c94add8a9e2b72784c5bb0dd93c1e00480269e0b1a1c2ca4f0388fa10842204f018846110277fc35708c133a61b78ce89dfb144c3984e418c1a18dc7204efb8a22297277cc44509652c16582826c975b2eb44674ef78aa2212277ac6210d753bce46788290961307614c8c1c9de30d3c1b94eef8b6e33c2776c35308360e32678c16d19e1)))) (q (q (ReplayFast.packedGroup 6 0x19c5a38763130a3a14659c2f9203530862d88988810b021465a487b8cbe3e4a3f0cf811115072e2e586f6810b26244bc8cb3194200944cc806500c6019c74281cb134a175468f89b10df6261460482d3052e021446a46fb8ec61bea0e5c06700ca018c7428025133226246508083010210dc0e589851e2a0ab44d880d301561bdc2e5899d0cd21aec454898119260a1462041cb85a60a5c68c88a9010b1ff46944025804a26c465a8ca103961d443929017039632d4650802513621d4439282cd0e421834033806500c63a144c085590096013414182b7003202144bc88bb133a308c79f8658839732d401289b1135a1f843ab8759134a261431081ca8fc326b465a887b12ea00944d88c210396261415687e08397019c03280631d0a260465a802513621564025828305a60064042897902da22ec135899d0ffe1ff46118af511aa26942db8fe8810b32d443d8975010a020403282af0396074a6a9c78b006606c2694d08d08c93446372855e97bb2bd45ee4c21804a26c43108c21134933563108f22998f0c8c1948215048d329e344875b195d326e77f855e98d7335446a4c6186c2137c60d4c238eae329a43dc4a11311201e2a681550ac1009640389a9004a21ea5a5c67f17b208744074025969622f456988bf175e019c03280631d0a201c4d48025130a1254694898d1846260463082a912f205b473c826e98c30214041808101a60354055908d198e09e25a5c8071352128c4ba8b4b100e26a401289850ab2012c2dd89790552006463048079312326c4c68ca1004a26140248c6b08ca403c3af8763135a269400b88070b6a344423682ad20a93446033806500c63a142ac8ca113221194230809306ae2604849897902da390c684c2851c7132a613d8ba7035d31ae4ce8025130a326c4c68c6b19420124807846498d700944c2875f0ec6413257bcdf1017525f66628732925f137c68d48eb83e607dc194480f8a8e161a403c621134a173c684407789aa3472012c981210225e4145802505c2267403b89a91e1222f45af9098865718943c942e18516151c2d281870b0e021e445880b173101de043908112f201dc2db8fbf134901de0438fbf134a00948408979048601dc4128cfd1a221b0203bd08112f2090c012808706561c244c0828b05f224bc03b8f71064e0c8409f82cd0e4e183435e90a511522294372893119262d7c2b08b99179605ac0b6818305c2203c55e4025810e260484089790516197c01288e3173e3c244d48807133a32a44d285b711d5201e33489a50eba201a475c087130242044bc828b004a238c5cf8f09135223a43c388e519fa197c19582f9125e23ac65489a5048619c48358f71064e0c8468c813f1baa0b3c4be4025810e0cac4c0806500c6019c5cb802515ee1b942a48bf1134214047944af79aa62674043865f18d632a44d286631342021c195908112f2019403180671d0a05b484d8af70c09426e4bc8ca9134a16dc121860d0ac22eac4538c4d131131ae4d48981210225e414585bb010e0cac032806300ce3a140b68f5318d635226a9c981010e42044bc828b05f219a40c389a5100e1d744d4909b117a2b4c80d897c810f2604840897905160be418b872b010e0214032806300ce26b437e90a32142188430b89a51342354c36e86df0ece32842e7899d030e42a44718b9717ee2fc401289910a02130c84e8478a153324c5cc50a1935a42044bc90a11301429e33190a591823542851c9ad130242044bc860d214325f4145816d05a6333c6044d538cbe1a1c399899d11c6151c2d281871aa5427e26a8b9717ea346a5cbc507172d42761a9838ea1371bb42dc8988a133260417c806500c6019c3998bd90e72321438289ad0a022684012832b1e51425631b8720a10332d42ac9095213225d41579080a133156484a84971319425e33886c0a12b2624809909399420214040806500960134230846506e60d3c23e8cd30dee00640e5c5d30336072a848c01708c9423e0798322a11b024c136897ca1170b4c136492186da2482844c6af0c09421e16b908589ce1c4a841cfa717e142060418081009202a406a5015847a405283fc62904821af283ec56f0aee07142f15077875a41da653c087010a1a3c653507b8ce20bfc5ec50798cfe2f6283bc60d0c05104637e87308807100c20886ba95e70be457950758792130a65cccb9064141ce1218328a0e3005c234506f96c23212836c1f3064141ae30686b50e4e0b3419050698c2e1582833c84f0871306e3108c1aa0cb323c2c250639602239462a50619f9e0c8a3b8c5b50ee1417e2d48c4ea0bb351426f905b914e2dfc66d5059886e0d8435d8cf10abd308604380850c1a185c6105057889637ac7f0505581060204031904ea0a7142c63a505189860092827c0bf01a541364d6833f1349412e31f836b0c06108c1aa504984be1b6a823c60f0bdd4116350874ea087085476e504181c20432425c84b11cd1dc63078770a07f0fe408580549c5b1144716503d85d21c8a81dc7250e420bac5e450398ba240de0ca8594a06b18ac6235033861e1d22818c755205f1a94816c30d0e8d40ae4c08009113d40a609b80baa04f1d8412f86e2a04b40942998712a04b236c3c3853b0645408e3998b9b022e085c55e5021877e182280fc0130022159a317c047113218ba583cab3160e) (q (ReplayFast.packedGroup 6 0x27ea7e2c2d305061ccc47188e111d21ff46498b7f0f0e09dc13c8c1f15863ee41368fcb01ee0f8c7e24d0f8ce6343c62450e18ebe37ba761c2431d85380e2ca8e030b31437e3528746a1bb0b941718054a1b70bac86cc2e900a9435e392872105d62e3286ac3af15c1434e8688c1305d2351a868c7532075433e2a48c430c2e2c9260cc73317363062836c1f720d94336145817f173140fe54085bb13d10096012903ea077009481d4905804a24125c6c02517193cb60128f2c9b8f00946e34def804a37ba18ec02506392e4e0128b929cd300947344bed804a2fb2176c02505d9302e0128c0a9b1300946c44009804a00226ebc0251bad221e01288869a8f00946a34657804a195a6e4c0251b9134b60128d2c982700946094bc9804a2f2260ac02518292fbe0128bee96e300945b84bfd804a2ff2448c02511212cbe0128b2e966700945994035804a00d21bbc02506ed01560128054959300945644ae5804a2b92865c1f705b92b562d7818715aa1bb2864c5a102de2cec0fb826aa18f009469380090056165a862c5470b42157a861c02509da13a402a50c185362ad2834c54920d142fe10380189e1b0a647864d35804a34d285ec0250a42148c69a50bb976e2b7a85cc0251bae21da85bc0251a8e196a85aca9b05f228b2859c889160609e2858c4df1a3942be0128ac90c0942b6012800900e92ec63088cdb15b32f5435d4319850a061c2d2854702da158c43c8881167e2b4c3f28801101e162413b827b15b206b4135826f081e047c0f8831901ea1e7c5d850ab8b32164c854c233032d429639c8c91101d428e27484caa1430be439c509da13a2a843808a76a13b1bf43828a74a1372a6437e8a9a98d316cc63450998f5a1eca84bc1870b6216226d0c2ab0ec63682849c41b06a60f2a846c3c503c942062e98594a0b31a943a750558b921652828c5491886185c68e867b0ac240d407c81f515be143c55e504d83c21812825c67313f90a5614a89eca08f1f543e64f898a9e17ba08ec4b7096204747c44e878d2a1d12209c4131d0d330637e8cc0a0731bf468d8bf517e1406619f89fea02f07e41305013827e37527a9c3611ea53fde37f8cbb1a393fa63c987e703b13efe3398bea9f0319cc1704f7b96be20a439a8731096208842058c1892d315244b44f538b462faa7a3c3eb07993d1679b870e9e530a0c14b89d29e47013c27f4f1b8b46167c5204f07804a3c1a788cd03149d3b462a38ed09a2f151c68b4eff93fe40644fd4ed18b0a16942cf89e486eb0dd426684c302020fd427f4e938f122222732c5250d3e1d12726c6a10e8d38a60128009111d389e30686031281388624b89b29c3b29745118a6313b60b4c31082971175381e1198d269a53125c4db4d27804a3932682cda70e1d340e24b89c499f316ac7bd4cef8c1e3c6a579c28d15e533a62e58e6492db179c4b646a98b3e3fda353c61b19dd03f601280fd00a913ee35380730d5113de27b805109f5334e2da905899a30a5c7a24cab8c42357a630c5b518c10596008816486c700441b14b958b5e2e52652c7031c0d328e0108e1c87730ee48254ca1850632aa643c29f1ea5317603d8e9298b3245c7134c358a92411a5dbc2971a4d2e463248ce8936316dc76849ad8e0e3882153c5c5054d26a62a78c58934b16a47a347718a921dc24d0c6731909267634990389333008c7884991868232924c6c41b21392626012800910b52606012800911590ae60128009122902160128bb6810705dc2bb4025804a2622033c2d300cb0a0c135406385f2061c80d4049827e30d2012cd03004a2664024836d09262632026c09504dd012e8219096809333440128999009215bc04189a5086e012c02680850cb62684306848900ca019c4c0899d0d5616a415c80630ea21c9415b874680c7153c4d2866100ca018c03389b10e061aec45388a50f422d7c2f78c75075a14042839050930312244c8804b009a00944cc80490ade020c042865b0aea26a468289809353009470c8998930300944cc806500ce166470081b70d5a1d446b24979886e16a43308cb71e8d25d64658604810b00944cc860d0c7a3172024d0130092269401289990baa3342041c025133218343238c5c809316740128999093e26a42e580491152267421b80251332020c3068085135a18f44d086610d75020e0128c87133102060178b911931012623682b9093e26a423080251332172c2ec8c93133a25e4041808100ca018c02480671d0a32844c08187094209ec4ba80ab01520332650c2851301317604289ac9843170c71441a58dfa2fda042cca3004a266465081a5184226a40428c5d004a266465ac5d90345314e17c80c317e1308e2868bd69843340c012899906da314c23682b908c12c7e1698cce930b346c43dc4cf08c1069667c846883470abc37b408592f202140d189a90b8a26220d1c98112f20214610899d004a26644c485c3134a308c4d88b1f13421bfc2ce8cd310f605f42ca865f0e6223a43c381a3034a01940318067168e1d8c4c28e8505f23e8a43dc0850b3a25e4610899d1312170c4d28c231362334c032887b1969334e65085010a16264423286f719a611ea65ac979010a30844ce8025133226242e189a5184626c458f89a10dfe1cc44718c9312f20214610899d004a26644c485c3134a308c4d8806500c6) (ReplayFast.packedGroup 6 0x43ac4fc4cef93c233bc53c520ba2921c3c46a88cf12622d7c8db855f22d21cca8f1cbab16fe1c3c7674c9fa3c648348cd8c9f06da48440368869241617542e586af2431484690d9210993f487409c91e3241a466c90b91f10c0610940048869193e482a90ed1e3241a15ac83a84c307823aa290bd1e3242e486e3a192198586181290bd1f1098548561478ad4a41b478c75f920ca427454c54d5211858a131a907c28f0dd9483630482c70995327e2ea8c9e924b002449251bd94fe2a7c54e91bd1511482e24f8876a413227c437886d001601d442d918f240f32444d052059f96411a901ca9f23ba1bb2900ca9314362a2c70b89e8a3ff1c4c26f8a511b52294a8feca95154229645238a9b20ba2a328f7ca55152247bc54e51fba3761bb41449138a3f32a7c8fbc49f148d47d621e8426a3e71ab415c4e6b9cd628128f8c3e906a20dc28f7ca431512417454b51ed952a184454d51eba0ba28b24d2ca23143e28a44d28a2ca3d327fc4fd89f113fa41744f951e79456268451451e5a3c2130a8f1c2c52241450e8a385010a3643fc0048e2910da450c40e51e196420d44036515f9542457c54d51df947629ec4ef8c2114f9412e82589faa3bb28741448a04a287152430b9142a3b70dfc5f551d9869e0e328ebca9323ab19cc54551d39476297424889c2a3a30fbc05251cf82f208328e6cb5f0e6a472e38191c9947e12245304f918ba63e428c7c18715b92abe5578a19050628ba557caa7155d25a68a3918f236e1cd44718b9f0dda25a28e3ca8314b22a545238aa11536152463051c58a362a8a8d1ca9f234628128bcd14923821cd447188e112622dfc767894122f13b3e5408a931d9e2a628e1c9410e21470652c91bf8926291a8dec33f152d46ee24a8a56a37328fc24c8a50a36f25c455051b387de1b7a8b9d149228e16748b985db23662a045508a9315321cd43079140a36b24c42af51b3928246bc39a88e311c224c45bf855f0e2246c651382d313f146be5418a05153628cc4b88ab9158945ce8a3915d235a1cd48ca88e3126245ca8d6ca83140a28744f58a8d146634c414282d3117546ae53f8a9f15221cd45e79068a353291453384911399469e522848f14cd46961218a26a3472a0c54a8a9b143a0a2458351a192822a04549860f1531467e54f8a83152a28cc54d8a1d051e2c1a8cac9df14f229ec50889a11922385a677ca87150a33bc5145147a28e46528cec7350e6645443349154a33708d41168604a333377c376519793d62a7c502829f13d62a3454f8ad5143946568b68aa0a327125452c5191a2d62a7a8c7c87915ea2d7c46287350dda2a7a8c6c9f5091227c28c5caab2313290c2448a64a30f2a845498d0f151546164418d44a30727ec4fa89fd134a27c28c0c0d101a6040c054517f8a9e161a8beca510a9e293a8bdcb710e4d45e62af870f22ef137c526517593d62a545508a8314d22a3450e89cf12da061c05882911efe21e28b8c931191e45c48b9d14922dd45c653d8a5d14f228ec1bf89a8a2df158c4b689fd02da278a4b4ca9114fe25a454e516d8dfa1c0c549516b952229fc5448a9d13422f3c4b64e7b9cf62a428b4ca7b0ce629e28b3c1871a1d45968a78a44a2c745244a091471f7e457c77588e31262323c2af8a7b22c3297453c89a51475457e5238a95151a25c46788d449f7f250454d8a87151e29f4531914b1f7d4576540896b13562a2c4f48a1b0632280a8adcaa10a16299a8acd155067e455e2858a5ca2ab142c52f5153935e25bc4f58a83151a281466a8a1ca2a32a6c2858a62a29f1224533514d95362a1c6878a8e9ab7356c4e3514b950e0dfc52051499a6629ec2a78a78a28f1bf437f8a94a28b142c53251438e6a45065e7855ea27f1c9c39082e70ed544f654c8aa1153a2a4c7748a80a2773bbc4ec4d83a276120c6c1513b9492125c4df51399412285c50a8d45142544de5009135893e27c2899cac30e1e137c5105131940227b44ff89fd13f22a9c583512f95fe09da7f1cfe3103944b602a83c11b1144ae09780bea25303545a78036a24f05b414b81ae96bb16844078b5d0dd944960c291238cee161a749c54f1d2544867988b210995447e2758e690e4218f45c680ff020e447679884cb164211a288dc68b0d1a3c1a88cc6df0db2088c0fc85d704c1445e1ab887a976310dc5d851158b36164c2e68196a22711e423d838b01723c1a809d013064d444611881969e333bbc3078f18969b2d3439282ef1719443e0a282d3158a331a886c467126a005a879c009070a43ca7dac68f1f69442e1e48602a2130b4c19151079c0e1662882c3890b35363612e8d8d066d440e1aa8d85079d440611386dea1ff002443750fd8d3a1a6c78350fb8dc21b641028260a1f31f443cb50f7871200aa87ac009116d36c62678db0a1e7375c240502382aa08640f5902297732ee42a250f187f21d7c878833706660414156805503fe03ec16550f187f2081402a90110446098c31b81e4a1df0aac199833504b2041402a4f8f8cf63e3a813c5d1204d43b61878746a1d71bb41448a10a1d31b5c367820ca1cf1194230810707ee0152872c4c7098603841e08054a08f0b4c7e4832104d63ee40cf90238322411c0b94fc58dfa0be42c085511f893a2e16986fd104623544718fa30646302460f81f3204603cc74550e38512))) (q (q (ReplayFast.packedGroup 6 0x21e45af888f00da01ac64f85011d2a44040298051251a44b487f865f08213fbe15e806b21113d56280886710ee002c437888f1eaa3fba966c51d23154a6615e887710de223c6ef86050dfa4a62160c4cb05821822965c9e10ce6278a964ca83152a4a5455052c79bc21bb2962d20b0e614b0e5488a9d252a29fa960c4c3098e0fa40708054a57f285417c8a2aa57b1c0c62552bb85921822947c29f18953fbe7f7928ea573185c20c52b7943e44c49538a2f145610dc3318b5a9b0331d43318d80a56b1084212859aa56726bc4b78a8313d6281418c8a1ca563482c65d4b258dfe18445928da8a3d717542ac82d31c66287c8f58a20a55f06e411b4419883227a2956c00b00ea21b4456865f1e314aae035806d00d247ca954ca990cc62a82953d0b5142d4a9651482f914254a8e51e8a1f1852282293bd27714a54a863d085f0a53f0b4c6d451959422289c17c9194a53b0be494dca270c2e28aa94cc65f18954a5e26f8a50a52b25b455c8c429f03297c4ed8a2314c23e045065293949e27645108a511f02282a8b5ca2f22d60be450c52918cc6285a947c6fd18954a36344912ca51701b48b1c603249e1aba296c0730a59456606383309f7f457c8b28fbf22b2458a944c06b00da01a47f1528795162a0454c89e91462286c942c66905c14a0e66b8cdaa503274464b89ec9997493c7ed8ccaa4ff2ae42af527d948249ee2448a62a4f328fc8c789d69b47368c51b8493149149d693a8a4ea4ef137c54c527589be2a2a939d23d1ace108c1c75271892a293a937c6110d7949b69058c4aa28b451454f4e5f9cbe2962935c0a308c93f6e1e38fdaa4d3093c1064fd9878e3f62933ca05053628ca72cce591459499667c89b283e71b040f986baa0e728a483989e0a4c71cf419b4ff5820e3fd2930c333066e0aa407d50f9a1f205c28d2d1a513bd2c1658286ec9dd3284450a8a191dd2285a927c603045e1822926c289054226da924caa70dd93f8e71489891fc643fa921c06f0d5d23466bc88d11e7e148c39e8ff10c0a08ac15c52418d4a06542cd521b94220cfc50b5217867e28b2898caaf2261484620f8b20a413464c54f4aa7954e2abc4f651b795062a5455091b71572347264fcebf06e60fd4261441982da280a197c5210a46485a118c0fb066d032e2ce8c9f07ea0cbc904835124364844118856b06da17542e585d924be032c0278419062a2f4c27f520ba41619a43318a84a4172a1c3398a8ea2e7460c66b92208833089c91840cb806e133c179889100aa451c0708109020a13348fe85010e6a238c4708c8f16fe48049108c1f05760c1c004851b017e032c6c142bb9c622882118d209243648441a78351065e327c26782f306ae167492784eb218610648d0925f228e08c400491fb0576482c8b242bb9f2210946914231846a08c4183859b0ed2177c15d9143838a1bd215dc30705e649848b982bb0a02133220cc32f0bb605e464f924f21860cbc904921b24220d441a7841922860c5412e9230a287176c113914288330c449269191163a10640045209865e327c1fa91012412490c2b585cb0bb23aa486192412475482664f83f5065e4404179859d248615ac2e585d91d52430c9209208a3f711e4924847ca28705e491851018baa0dca197cc9f07ea3fe41a8834f243648448a1856b220222441748e6924c200248fd843d065e464439f8426a3f73fe490d9211228615ac64f910111220ba49308bfd18ca0c52880cff922860db490d9211069e0d4464f83f50b3a44048fd5261845a089c106525fa322348a92ac611145947ee17984ff01c213342809191228e47e489b92270e6a2a8c47188e524462e7c67e91faa203450c64f83f51ff20d441a7921b24220db492a84ff01c21334880830724bb002492cc51b23154956188924d0012105c929c4cd020213fa8a1cff9069e450c2ee92532315486e1a8860923362adc16384cd0272486a929d22308f149462af8af51756235c45386bd1532347454751918622148400451439ff20d4464f924f21860f6c7fc924f193e430c1a7835106ae1674908925124a6178412d92552316430c171830705e613ac8c89149228e450c26682c7041a05848fb925911c61ccc8b4904b0ac62bd446286ed0512496e24f8a08a4b324c45cf856321d5495e508828913f1495664f924f1ff20d3c275921124a24402929cc9f249e13ac7fc834f242249442e89101060e00240cb86910b3544063b391010629494691e918aa49f327c1fa817aa49b0c4418980090a421a54213524b8a162982924c51b1e0d484609c92109ca7394c52e5219a28e486256acad51509440603991d12201491e28e923d06ee1d12922c0bb08f5490e64f83f506e54906185831104ca48c291fc6890c0948f628e8478a477466c0f086050c120f1c3575239858e1332197c76b065e48c291bca150c22285a91ac89105d239a2919c6611fa548c616182b704192b564f18ad5142948be25d8603084a1aba916c29315a92fbe3af8beea4572964914c497139d489e52a92258926290a911c1390a36021400482350b35487e528921f14b148864ff8cdb13f9487e4d08a4ea43b2f546a25183a30627fa90dc425001148668d0913d0e1e2354467893116be1cd48db5101846a440290bc9252179478e8d091e2a42301c40988b21099948363af8df0a1d7) (ReplayFast.packedGroup 6 0x146c6d1834f06ae16741b691d4837f10441a884cb01c23a5412881c501964894290851d0eb2002486f90e91b461d643a3822f06d23c542ef90dd01f606fa912c41106a2132c0708e9504a214047ed81c506ae16748a3922524b243a48d092630ba647f48a4925d1dd645ac47191b524c1498e87491a1228e0d5c2ce91c724ba498c8b5526989be282a8b5ca93148a295c8b58a80a4c749848b8887915ea2d7c46b8c75252e346a930ca7b22ee198c660525d9482124c52952598012146c6d1522588220d4426580e11d2a09442808fdb038a0d3c06583570b3a0db479e8009084a146c8eacf911f7d473e8d088e311c224c45bf91711502473c53e5171a2e225844fe51cf94f627e494f8a269e7b0d3c1ab859d06da0da402a91c50ba6093427d91b3059a3cf28e2c1dd0bbe0afc0bc820d04524ad28b8c9611c86278a8b7ca61238a2942874c56b06d6403e86e90e900a930fe29085230e8e1a5c0044251838a30fc0e285d504a210441a88e9523aa3f6c2e785db0a020d5c8e0900f0b3a4654949859d232a451c8a4915d22de21e457a84df16be235c68e928ca01f0714208835104a23a541a787631b462bdc23e425188220d4426580e106d201540e28e9523aa3f6c2e785db0baa0d3c1ab846504a2403c8b891cea3ab14848448008a39f46b45504251a3f609440ee82bf239d45c62e785db0baa14042ce916da32a45b48ae917111c61cc494692c923a9403e3b1900ea38b121424389baa35f1cc4339928c838b10441a881c50985468e1a7851b0a3e47449618008837f06fc1299262837f094c19881bf046d45ae2a4866319a5436617c89ec9dcf27cc0b689d899ef1c9c1b490d8838b10441a884cb057e1c9c0e246d78dda22f45af870318961cd433992a4838b4b3420883511fb6132c0708e950a020d5c2ce81c50dae45ac8d1913d2342451c8d790eb226233dc77351a3857e03848b591a3238a002406585e504a6461a8d1c0e122d60da41ab8501227a46848a3859d23460b3486e8711235e489446751a381c20da402a916b0bca0d5c8d09147019616748d1919f0a024964773ca9114fe2a5c7738960a4b3140492c8009032a077412682370cbe44c4625522596be43aa8d1c259230f1d94930516b8b3a15ac1b685cd06d601548fc850122d62a745488a55152e184433192d0a2d7451c2809199117a2d7c875916b05c643a2875c735251a31d495350e983ba49a236bc1c508220d447ed850106ae167436b91bd229246848a390e911c64b148d150e992622e7c2af90ea8daf10441a88fdb038a13ec26580e11d2a032c1b585e324b20154004824d057e46ca0e2c41106a23f6c74a84cb038a0afc87485d10b921b5c070859d230d482650c82f9145d46ae5138bf11421461e8a3850106ae461c1e88369241248944918967134e280454e8a9114fe290c52a89e7143205b42a4828520d246ac646887906020b6416d8b5f0f263e3c3985225a33222fc5d59225237215244b092b90ac5489651d84931499461e0bc8055041a077492e50e981c20afc87486d70d96032c1ab859d230e496400491b300aa0da490492250ecd4b26825867315160b4c51451d5a52a4752912d1470a020cb491292c924ae4b3c4fe904b1406185c968c4df19814b3e144849914114b263768c4b117e45a45d591d712da46e2957c9f914064a544fe51b383ba4abc1065187a1d217828b5d1c5001143a62b5836b24b2015400481dd21d10fbe2478a22838b071420883511d2a132c07091870ba20afc0bc834f236601541f7916b25871a4c36f92b5844a166a8d9d16b04a246cc106516b801209560cb92b4838b10441a884cb1d2a3f6c8c391470a020d5c2ce85e123f2071416692c324b200248e882550dbe197c39888e116fe45ac1b491bb23721c4c94a9176a2d70b341ab90dd12d107162ce8357230e47e42f0914701c2140406581c500aa0fbc92c800904aa1b7c32f926122d50716280825b259200240ee81c504194b2620b84250dbd25a696492c3228e2a9c3768969189622f4952867316be4a365158bf1142946ce0ee822f236601520e2c59d0372071411b83330cbe45ae8b58aa71895461e070856b06d6015492c800903ba094415f820c9fb73a547ed924f001122b6531848314a5104620891e5115a104471f8b1a99ff2a5470a8a8f241633fc398509194ba122451d50898eae34fa79ed14722924b24905873111c623844988b7f23863b3a4b2d147230d22b62088ff901961c9c8f283571c7e132c07090890a4214742ce886d10ce223c45b86ff251a002c3088f3d103a25942a48c1b15ea137c46b88b5158622b478a90909e7b21b400586110dfe01ac2ce85cb0bb2216c35580750cc21d1c7e98f3ca51b16742ea85cf0eae2074434885b0e8e185c1bf865f17d5422694691470a020d5c2ce886d111e002c437861121124a244b285d3175621a403a88a718414226437859d0b961764844528da28e14042e785db0b3a21b4437908990b601d48b3889e882310448448b1088233fe406584112112130c26390e5004e01ac034801500da00ac07081e10c0a12049468f3b0e923ccc377904f002e2194232849711694a3635785cb1d7d4226844851d200142267ed8d6b00d214c2208c727082137163ab8dc488233fe42ea8ebf103a176c03a85cf10b60d5c433816d1cfa)) (q (ReplayFast.packedGroup 6 0x172c75f8251099a0dcc27590c31de2174c2e784cf06ae167495d91c502f20afc16491a11f222544106865f0d4608e48a391b70ad61c3c5498a810a9249422b5c8d511ae24c467e917123bd032e065839104a215ac6bc874f24221a8c2c7905908f2133407191a292a3002407184cc8ad706fc2b584eb04a20fd41b8834f15d915ae12881bf07ea15ac7788479231515ae1c88251037e032c2ce85cd12d2430c1b68d6b0ad612fc4a88c3e8ad706fc4b4839106da430c2e483db25550e461c881bf07ea15ac0bd5173945e0b4c500516d93b6297c5308a0d030e45fa8a6c437146915ae2b5839104a206fc1fa8ea9069e44ae23c8da2a00346ec54e4fff893229127dfc7130e1e488421e82d324a925a60df83f523e2094492948d193b2061c505443d952a27f47ac8a2a8723234412881bf07ea10f477884790722032c3a7865f0e921d647ea84eb2186133c2ce83571d7e133495d82bf059246844b48239041a05847ff8fbf14ce291454591db15013efe8b986ff1f7d3ffe53d8a3f150a476c5304fbfa34245248f1870f110a229c46a89a522721ff40334969a34245249288a3b14ba29f453c8be11106313221ec39101960db49399000872309440df83f507223bc423c912b09d6032c1ab859d1f7e430c4b4914c872306fc89590c304a20fd4065836d087a3fbc61f84bf01c611fc03584fb0722109c7ff90f4a257234412881bf07ea175477884790bb63afc27590c308be13b406583570b3a13348ea803701c644ac8f58151019a45d48ca8f810a1645b28f5c76304ba437419b8333055a03ea8eac8d10baa3afc0df83db218547462a38be0a35b1a2455b51a3924a34d28afc54f0b1145368618fef87b6078425f83c71fde0b2a468c1bf04a20fd48c588d11de211e289ec49f147d30a65188a8b152630a450d447f8056009c23f5137931a11e278ec35107b530fe8f084cc92a307842758609097e0b2c94c88b70a1621ba468c36d1ff10cbe2e5817a83fb07f4304425184a2234428f851b0a3a0cbc61f81bf097a12ec28083f5019605ec1b885cb0012458c4a88b0f11212bde6ae8a3492ab27945438a17030e45324a8c5d90b9613fc0858105228e47f4267859d2022088c88092c511c623846478b7f240247a460f82ba84a306fc275832f11a2147c28e8c3f097a12ec28083f5099e032c1ab859d12a23bc4128847d249e25542e9916b15ee1da46c6d0dd05952bde8a38af723aa46da4aac59d22be45248a385011e39254628d832f0b960db4220806b04a1234619781bf12a223444488751207925364ec8a51149a288478c89f291a3368c4a8852123b2148c065832f187e06fc25e83f5099e0d5c2ce8955129a174c468837300121a942cd822b23420b2c1668d8d22e242426c6caf511ae1c5e38b9164929b30fc4a88955037e430c22f84ed065e148c29080cb097a12ec1fa84cf07b625341ab859d06e6177c00481dd05960b3486e8f2f1b1a0abc0674d8da34245248d491d324fe1c5a4aac36d20010bb63af82ec92a306fc4a884eb1b4525460df83f51b1a05ec29681bf07ea36347788c3f065e25544a881c51f2125460df90c312d22542880c3370dde0cc24aac1bf2186363461f8501099e0d5c2ce8955220245948af91c924163fdc8485101837e12ec807c1e10c0d3c7696291e311c136366d1836d12a130fe19781bf097a12ec1fa84cf01960d5c2ce85d50bb6173c8808ef102f613b486184eb187e363428f91fb249e451c0ee817922ba0b2c80791ad059a46543899295255e23544f18a15050a3c7261fc757187d36360df832f0baa0fd40bd84eb218613b42ed85cf01960d5c2ce91370a02133c8db916d0ec643746f88d8ca26f06fc19785d507ea05ec861910112d3078456d432fa27a032c0df84bd12d2224489b832ea2d708bc115859a9b5b12546d651678a42148c86f8008a26f33fc587c2e9161d25a64b4916b065e06fc25e850107ea032c27f81050216459c551851d19fe1d948a3859d069e47e4165822b044608bc89b859b066e2abc93691eea2cf06fc1fa896902f644f428d91d122d60cbc67f81bf07ea25a427f810b020a12f4065859d0bae172428e91470a020b2c111822f0dbe1d9c198828123462a4454f8a191512459c4f351a3a28e14048c991b9189619cc938513d954625a60df84eb065e0db4861916b069e12f428083f5099e032c1ab859d12d246848c5923d19fe47e489e921903ba3ba481c82cb21ba4ada4b4c0cb037e12f486183f509d60cbc1b6916b069e14041ab859d231648f467f81dd05960b3486e89690ece468a8bccf1f11a945ae19781bf0976493c67f8aa3065e06fc56d841183c2430a197cd6b00d60cbc7fd41bf88220d4458d81bf09852c6e58d8726a28746848b58a9899ff146c28f800884a3147c8fd41c5884a1ab20dfc41106a2132c0708e9504a2071406581bf0a4214740048cff1b4543a652b8f3d892e273267fc34f06da0da402a82bf0592471412691b3041a1cf48a149a5934a28aa0dfc1bf08220d4426580e104a214047ed81c501960d5c2ce90e91e7a33fc8f585d3228e471c8d09179254e4a948b5833f24c147ae280914706ae16748e3914723ab473c8754cffa28e16742e585d909f647f40cc82c9046e43ac11c88e311c233fc6478b7f240247a48f591fea1d30d4474a8009084a) (ReplayFast.packedGroup 6 0x28225d6c1851d650ad62b48390838706e40e18f2d0c8218fc15a80e10c1a167461f8a89152e2a7c54e8a43140219a46d48bad21ba439426585ff078e36347a883071a692eb654f86fd145e3f645d68c089b53133c68d88d7086e3b9261fc0e124a2132c1e48ff89853280c1448a1a984b126484d86fd1516286c51886692141126639a8731254e19a495243cda4161cca0e1c2b5079a070c0dc85690c1a12620e1c501152e2a7c5488c7511ca33f40e144998a02451c2ce84991542280c50d920b0512312a24cd1470b3a30946d6849908c10f3615a81b9079a196c1f683f909850f3615a81b90ad20f345448a97153a2a4452191ef08c2133c90e8cda92eb33f46a243cd83720ad48a385690c1a16741e6846123f2482c24c8a451406286c54c896985121b5e21b8b5a8933482c267870f11aa235c4678c8f173e33f45af86ed22721ccc89e90e304e631221e6c2b50bc60f341968fff037208141e69147056a183461285e305c6013c02984ff24160cb48a384c3098e0eb48c382f317b223843d091b9093217bc2a78a3c879b06e415a91470c1a16741e686d70a0225a48a3859d154e1bb445e8b5f21d6486236bd147079a1b5c4b4ca97153a2a448b98da88daf2a9c36b86ed15422d8461446d7a28e0f347df84cf09860eb455386ed117e22f45cf87a120022d7c9058c3f257e3e2495243cd91aa233c5cf8b5f2406482c39992491fb10ad60dc860d0b3a18d42eb864b0c92195c36786d30dae25a486e80e1056a04e418391df2186132c7988009079925a686e80e115da131c15a82f3228e133c082833b0502465c4b486ed1b6925a645f88c516fe2c043879200856b0ccc19b814d05691b5e2ce89750a0218348a389691fb2378437686d7117e2a845198a0516fe2b0a7ecd209153d2bb686184c692d3451c8cb8aed22ea25a24bac0e1098e03842768aa3226e13322b5c56b0bae06e47f7897505e60c441898fd89fdf47145634fd9a056262469a922d215925d69668fd48f6b1484743456b8372032c2bb89750bae1ed4179874106220c4c2b58f5580120f0e16283c3099925d606585770bae05dc2eb81b904023c8c3da82f306220c4c2b580090d2a0f0c36f84151bf91ed612884bd1fa906e606581b90f6a15dc56a897524c23d544488e8d05d601541e0928a9eab081c91d8fef1d1925d62eb86cb12e92b5691a87208f6b06e406585770f6a2b540ba8891227d2b563da85e28daf378436b92bf15a91ed68fc81b917fa175c2ce87b515122a444f38a2f14023b3450c8087830e021c70b492596be47348aa89a124951ed606581b90aee175c0bb82070e4e13ac6d641b981961ed40dc892524c221da492c1b90f6a16744928fd922c60f247aa49258f6a06e4065926125160f1c0348924a4c30f241aa860324b3108c8b141b98f6a451c0dc8a9f24332a84612ca05152a2a3454d86610a9e47b449589af0b3a48645bf87a119b636a494f8ec9184a17c407c83d70f361fb43fb8f2115ba2c0464788c511521bb435e829f0422091290cc59d110a229c2c286bb0736291a800ca8d152a153c8f68a9b16fe1e8466d925318492ffe5ff8732837348643da920b228e032c80081b905e61ccc4708b7f0f4249645448a97153a2a442a7861119b6494c2f75259a0fa0eee92884c70986038407183bb00a949468618dac87770ef41dd892588fe01ac492507d82ea15da800d1470a024b144728cfd038636b4230857702ea430a0e1ca8914862a5c54e8d45152106e690c87b50196167483e857702ea070c0dc900110ee49849315001a28e496426384cd21860fac3b280552022042c0ea833324a2400292cc4fb01c2038c1648055046e49641de800906aa0e148c55263898e130c07083bd00a9498686191eea4b321a40368fe5091e43d292aca9311122a62929c4cf075a130a928d20b154e1bb445f88bd0f422d7c39992a7257e4a942a786110be148663da85e293331fa44cc490da18611823dac0cb0bae1ed448691eb242a43fc071925105e6465a486c7b5242a47ac2eb80cb2432243469a80e3027249462bb8251919609440bb490da4321ed42eb80cb0b3a48548f5890d0a022b6c302865f24a24a647a852518a0238a474286fd251e01d290cc7b50bae032c90c857711962b6c43b5225a3d6485469a80e3099a0f2443b52198f6a2aac2eb80cb121a47ac56d838f08f148563468f5aa42326342404fe580123c1c7f251eb878e1a2c30151e785b21c4a8efcdad244d1ed68fc918b08da451c2eb859d23be259c4d38a8913ce290c5488a011432153c14281871c2e343c442888b0a1a143c3c0880b04f609dc04882ff0f461ed425080b6a3bf175c2ce91df23c7127c51e4afb95f609ba8efd199118a2c046d9913d093e385c50451db8f3e1fc412451d582c606043d24db59246259c4d38a8914aa279c54e8a911402286414281871c2e343c442888b0a1a143c5bf880b1b8624bc13b861d0c3e36d28e2c3c300d946de1e180089e47014c79151a3a26e130a8bacde1258e22f45cf8b5f187d02061428187010130fe8f38733209630fc4d0899b12b6245c7458a8a987f267c4af891b1d162a4a576ca8b13d22a745189215143525a654489e7152228bc5008a191f4e26822b5c89f10b621dc916807484a3081c16541bf951226a454840cb8722032c0df83f5065e))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c0df504d85162bc2685c6cf0372012418883131a6a0bcc54e8a7f15124894548904d14ca0c441898d350d9e489454883fd05e63fbc30b86ff0a8e133c68e8f4511aa236c22687fd19261e1c685504d8dfe0ff4544859d1486468c2678d1d11aa236c49887fd19261e1c4b683591a1728bc50c89a7124628048b98aaf1a16406c191826d0112044c57f502d86163f52553c697205901260dc80490eb62a9a7f4c0091039319686888910c9e0ba4632404983720124553d2f1231501260dc92cd009116262458a6083874a5c549404983721d4c2ce8aa70dda22f456988c5160222fc5bf8049209a452426183ad131a11e489e81c31226265c4ab8a7914762a045138a5d13f2284437f8be1185e307c5618dc30cee19d43cf84e10c3e1e4a0e1c6ed118a2c0445f87a116fe2eac87981c313f627c4501897b11ee27bc4fa90350dfe310c30b84e306fe0b542fb8793252616220e1c6ed21e622fc3d08b7f1756469c35381c30dfe25b46218617165241a45a983df05b60b4c2fb867702ce260c7f440499b5a1b2c0dc8753209a01248c550f3917e2dfc68e91a68093430c26781b915f2359c17983111fca0ff40f3859d154e1bb445f88bd11922eac5bf8ad30f0e01248798d1d0dfe289c60f89f8a1e706e450d827901561204879802a8093452453d8a85152627f44cf895f123628ac51f8a15221240d480d818d00914bc628e8fd5248e147409a847aa5df0aa419c504da09a06e434486cf25da462a826c1b91b5a4b34344904d21c93f6e1e48fdaa5db14743a252eb801222d291cc74124714ba65808cfd0cda203c10986bca5cb4b9496e436381320d8a96ed2dd0e41211642287f6a5cf151c42452e5959213c4971cae50e494b8623284611d22448296fc4a313914b7627790db0e454b6e448871904b20cca96cc49506594b5e24a8a52a5ab323c62452d3892a2882968c4ef0e4117765648726837f234c87241b9837e06e42ee52cfa1ba0cc2964d257189530a661486eca5870a2450152b9851227fa95bc28904f14ad631384e11a354abe17c8a1a984b2d7c612529994a60cfc52b51df94c60cfc53341bf837e47e288ec08d0141425611186de96d3158c5b480649c9f04e47274e3b8e06151c0b682851c2e38ec4424d2d89d6304c84a8721179234b407f911c9f7f437418383369c772eac5d78e3b0f0106fe0df8fbf23bd4a4e3f38f209f7f13ac7df903aa51f28f46b88a3ea4db3afc2304d718e0635c2928d0db0e4d442e44884bb07b541462858a369c270f84318439189d611820dfc1b90b3a12a40df9051072229fc7098a9ca0a306e48ef8391221616745448a7f0a8e238c6478931193a414443b510b87222a7437e91df037e1cc432f910b10ee18ec6e483c921863c9a1c8c1b9072221ea828c3c924a2038427684ca8723127c52286fd147a06fc2ce89f11fda22fc45e8b7f22ea2d7c1ca8dc307213fb661f86ec8723240c4c38793148a1bf44a38bd70e621cd433f879f060228220dfc1b90b3a0e4453f8a9d1fda280437e8a9124fe2a2433985471486269c4b3892320a2221447081bf18921ccc206821d024601843cf87ed24d949fe3538ab9072949b630b8f21219e17c416d88950f2624c481a4fed87223fb428090e50c764892933c4e10c56346a7f6c391244d2666407821d0e650e460dc839110f7127c51d439187220eee24f8a44872336b47f69147072214041dd439183724524280887b072232743068af511ae346c26791e490f7079c2ce913d20a22214470887b1a3a235446b8931112e25b48f186170ce631244d489a1169617c41cb8f21130e2662828cb7f1756140430b86d7203e19cc33c899b12b6414451e526386c22882928c3c906aa31dc6c4524b8792234a7f6c5011fda18ec8728dac9fdb14047f69249879247ac90a8950a46b04542a2484f909e48d2709ca89152219cc37e89a71246384c3988c91037d442e8858876870319f41c08584a46b2af421c813f0a89487601981b2a1cb430c872521980f601f41935209a54a1cd2200c4010b09480e426843897b30be4505421f843e2f6410a821d035947be31682d51b31473624a8a0aa38b12544c551978dfa14342878abd15be138c16b8712830b061433f880ea30f0f8c2af508f91921e1c45f8b7f05ae423c389517596fe2eac31590c507be346a89bc02300421622871c89121c9421616d9084a00312545264c9d8b3a0d5c64e83909c271c0c39888e10f422dfc47189311fee41a44b68c4316520f7c0fa80f9080e384c7c14471881a11c41a483829fff0b441914fbf8d9e3e260658460985705b4834496993be325c50846d78f422dfc68e92531651070e4fd8a29185629e20dcc1c31f1225a454f81c30dae2ff454d8a8d152a19842ce81b90c1a47745ad8437148d1b5e0e186d71f1318f40dc46d792d2291c5468a951f122a6c3308a9f24ce25a454f859d0372183436b4db5951e385435d4ce7a29a1aea4b4c1c303722e3417584f101c23e2431e860d0b3a482c4b48a89152e290c54887030a9e10dc35d88a7114a1e845af85f119ce1cca4b4d20b1b6a1c0c5478a3f13fa25a450a4db59f7e238c5cf8db49f7f3efc9624ff9912e23927dfc501098d3e260e1864703713b96201840d1152323c4d44eb3800e1f0a6f0caed21863af26dac6ed1b53127c61fc9f10512) (q (ReplayFast.packedGroup 6 0x6163ef888511c206b440781851b7619f48ed53c186760c247f953bf9d4e1c4a9dec483149d4eee185875905ce2f6c27793b9a1de1c7a9dbc3c709954ed64688d0ea767124c51e53b185562d3a9d7c0e11e59209e17c86fd1b762fc455e919715be236c0a182d7104d4eb653c8a2713be2a0453d85ab04861bfc3308d5ea75729f453c8a811476417453d53a98b6a28f29d3ca7914fa2a0c4ef85ab23294e969058738a7171cc437e8a312716286a94cd299149d4a1e9438aa0a45f0f246659261249e48bc1ba53a380a2013c32d53a192f2287a9cfc2431b014e768c7888318f54a2e31f83c122c60ee4945539b8aee032c2b85399a1121d5c3da938121e948e69b29397062648e487a5397a6ca3f5c9b690f4a47722440f083db24764e5625f82ca9f7716a47dd5393a6ca3f5c9b68988a7230b3c6ea53298cbe4ca49bc93931536482c31e9390a7274de432f85590cc219a497493552723180c30291f103c22ba29bad0890eae1ed49b59375130148e6290869f078e1d1491c860aa71f4d947eb936d1301233616988cc847b0bd411e8326a71b10dc80a86c0a7172a848ad90a0a7134db49a453878f161e4c019816903654e164e490890eae1ed49c0901ca637175474f4fc585063f1498d538393fe42243ab87b51d0a4e06291937f86261d229bec9d9052e282c4688b98a6f70b4c1948821104a2dfc67e88350a6a1afa9bcc75125a339a496890daa6ef189c21a84e10d762f5441a53758a461d229b9cd190d7619844f15371847a1af29b7d36d26ca3fa29b6c06f0a464d9c034536b86220c4c4c053698906288a9b3c3c912a14d96350936383c601ac9b0c3c90c154d7e2908fd7078e1a7c56384cd1e464c341638606a6bb3c8c986503b8eba40ec27784f121b62f24391534f93ea120c4f9531b8dfa0be4141931a890b4bac87a84852691397e8a38a591cbe2a8469884df1e89477e8ef8a5ca437486c50d5299a532296285ed217144d074e3ad81d30f6a42f48c3934e83a71d6c3a487b5230d07460e981d1044a066a9adc6111c122b629acc9d5231e281a9abc59f1aa2220c64b5355950618f454a4fc59f8a2e629a9ca27183a270a59bc6e1166e1b6a726c30d1c994d461868757269f1a5c3a3534d88b209b29a5c6610dc54d260048868a68f0a644db5345855e35926fcc28300ca09b40b38df8a687198452853298eba175499453418c4a05bc59d4d91802236423cac67b0f293cae2a98f2aa33b1cac8ce50a78c1e429a82bc70520ad343e3818d0e8e3f1c7c5e9530b8c8a0f6a8e8c5a323a1488e1c49222a31f16ac8c752e98d664c2a873c02521cd302e88f8c0a845b1a649768f3f177a1d1429380850b360ae4116860b23360fb4849512f84f202d4059912e9ef71c147bd510f8532443a11dcedf047543ae39590ea9f8b00847e250a78e06429a6abd01f1aad460e2bc918291870a0c46151c7a28e471a92fc31324bd43ce2cf90f2a5b7167c974529f804a4b6a8edc07d23b5021e14b8086a1e31bfc94f4fe380123f8a38fc71f21e13dfe0c38f7e969716845a546c580121b1293fc6ff24fd06162d28184a24b153c89250cf8dfe433a5bbc70516ed38466058e10a67f13b4935530b8af24c2a8eac55323a9464609c9190a1cf082c87350b787f242da744c29f1d114c8e18b9322a11b01cc8464f8387aa3e0a7fec3511ff900961058024a67b01ec03e8328a67718f42b853398cd62af299bc2fb0cfe1ce233bc677031a45fa99ac50b1ae14cce1238324a3d718d48f5533194f2293c997ca87150a1b8c51e532d94561b8c50f532b892e2722371c60f19a5132637184c901494ca69688647063935ee6bd8a489ae715bc6b98354a64f4c9c2d885a913c94c9e52085ab13ad31162278c44a64b232c56d5323a63e0a344da53218c1a1aea98fc283050e26e2759c3431d654c765268b2914a14a6694c8a4ca63721247454eaf9d5e3a2a98cd319263613fa98cc3f926314c6e085810506754c661f886e2a62f16c44ef531594ba27d451189db1e322982989c9f90c1e27f2988c9f913a235444f74bed8ebe2fb28c2ca4719a629628c1c9ff13e2460c8c289fca60f0a1414e89b69187230c80d52779e0e4602635c18718d51e263c48be09d67059c75951438fe609124bac97523fa49dc8a1833f22ed25d68d091fd2286346c98388d714fa28ec4ba8a7aa61f2a643348aa0a48701c4921530d87f21972985d20b0cc22a52984c3310ed14c1e8fe833f25324c162498a40a6070d845234ad995b21c3a980ce2311094bfe8588ab912c14bf646a8d98a5f7412c50252f9947e19cc5235169a2d22a0a97bca510ce62962968c65125a14bd65858d34a5e70a1450052258f12425a1b1c09f06c524462b58910a30f0c341878d34a1e708f43368caaa1a328ac1478a14a0cb29745318c3514be198453140ff81fe01521efc3df230d40b64fc854713f53ce6038806f0d5539262a88366978b05d47244aef8a9e2f120fdc4ed21863cb472481fb0c09234e1e388d295ab335c4074135825604d40694845908a0912362cf39103915ae1e08aee809306e496681b9009215ac3238ad48ad740b42b586c50e8940b6367856a95ab1d4c56a4c6593a2061c4fd4049837231940dc92cd037240b40dc80491fa9342e83288d4809301240dc8311062634d468587b4837f) (ReplayFast.packedGroup 6 0x16c41428187192e4f1444585011016367423d4081a502020481d8165128a451c26f8ae70a02482447188e1191e2dfc21e8f59243e27ec4e889f10b62385a573d281010240ec0b28da3128a137c8a38037234611e423d8f23131a02ac05c84cd01c230ec0a8805501aa0fe41fa828115ce452499693c72662233c4fd8f7f13a12b9e2ea856e928b2a2c51889e9148a16c47a34165a50202046d191f1273a05948748945120e262c4a58a21149a26f450589f31dce481c17c8f0b1d1525166d191f1273a43a499489451f322b9c59ec49313e12b9e24b82d31c42271473889ba82cb02049ce8da323e24a0401b915d0dfa446c280851b0a3e2b9c140816514422764505908313e52b9e37b86f524ee1b3c90a41659c62137c37e93c705f22fc481c88e311c223a44988c8f16fe1e1c7ac9087243224ec4fd89d113f240b44f88ae70c563f1c84b8b3d06f605929e3c4df1422274c4f6921f274b05b458f511b9b46468c23c847b1e46263405c911b099a0384896515d94ae2a04522836122b94e763ae92e4a2ef185c4fe41c38e2636640e1861722ed4d365bf8e62a6630b4c17c82831cc62dfc5d78781269a1c4a997c43d21624cb451341d180320742996cd1b1eb210f430b89f8a657235460f5209a35e4822994c49713714c4e16980c2a50302042ed9231834635766ae8a35092e26ea6aec4931ab93cf623c847b131a3cf28f8d31b0c6a47c490a92bb099a132c67f801aa457195c2b7521f9436307c4f65207944226f41468a0aa3ff288412689f2a3d34c9c54389e10b8628f28e3d147273a25527a3ca9314062a2c4f48087143530962668f47098d0206612808112ea309404091470ed21bc42ce85d923fa471c28080a711c623844728c8f16fe33f49009139278a47a416991fea38f368c37882b508f2468c4c68f23099a038402a91b387f22ba2789ca93140628c454c8f1913d125d694c9149238e4eac4ba920b265d3b468a493309a0746cc52c40a9a41629e45138a7d142228ec17c85a909f5020661280811b4602a478985010a3e02ec23e83791a05354690580a711c623946478cfd1da228a46a88a849a0748ac05388e3191e340c5278a4d1172294a681cf991a0622e49954f99892e270a789c47b1f323c4c05d84cd098e01c47a34ce7a40e26a227dca7914f626a46488c848153020461280a9149e28845268a5314b2294497b860f0b3e282c17c921f11ca33f467340a9984a02046d180a909f5354654389e10c1e3542917ca8505c2278a885c28305162742632c9ed142a281c50b8f1913a513ee9d3914917d2177c8d986f724160a0479984fb05f2319428080a711c6324c647932f25021614401824c98cb0be423c847b06f202ac885824d18ca09f2885d20b1012324c58088e31da2321454244fba292442c50a40a9984a02048d984fb01510fee39383fb21b5442e5088a13142e4d2c5044f33945a4cb45134e69a62627fa126c28304f1071e5088a150c1e285a054d20b1b460abc37b859d1e9645246b58e690a02147c67f80a711c223943d08cfd038e18346a78719221636d40548f33075a1c0c2f880d5099607540e481c1058a08da0e3c2af163613c444884bd01520544587824d2462071c06a51b3a2922a345418a9b148e4d2c54a510ba416029c47088e50f4233f46da87030bdd39a66b5847908f6468c1a9838501723c1c277889121b61c64266824d058a46ca0eec1750ae5029e9d292a5274a35c495f4081984a368c0408a4f144227cc52c8a5125ee282c17c82830e0630f405388d08103442c6d18c251ad639a4280851b19fe48bc2788891097a2e3458781dd05e6089c91882b102c21bdc2ce9329140a2a3450e89eb148e02044e75329a74a238c3fe8c8f26524f149e3939d892649e451e532993da281c4db8f29193107766d18c25221639a4280851b03ba48be6b58559163618345c680e109962c841a98e1908fa1674055922f151a28cc54d8a1d13d64d54994939ca50f220c8c7522fa41648bc9e29287278f2a1c4ff89e5010e2a3a9e2ca2913aa28ac9e1c1871a1d4a1e85082f911c623946498cfd04f231ec14189d0a45f28545038a17273e274a0eed10b006e368c6b58e6919fe140461284ef09e2224486d84bd01523cbc0ee82cb225203341798281015648bc9d28a8d14662a6c50e89eb148e4ca499382791f7a33f4404522f91c6324c13c92138926282258dcb1b0e4e0ef486d4e699ad611e423d8f99069e0d4c05c8e190986133427784f121b630ec0a88e690dde44a2885c0a71b4541062788891171a054e0ba8570814f17645a786f11ad60abc0538f990a3e054c05d847d069e15bc5c6871b0e3241027ccc47908f60d4c79ecf13099930967cc8c2527864a62612cf991e7a1c24944910b1f323cf4384922f0c1a4d7483a92130a023092885cf3d1f321c2488592890e1248bc306935d20ea14046129228a2173cf438487691e953096384892f184a233a0bdc3f702f53cf67cc8da31e7a4a1c79392e49e7b368c8858f3d27874b947938da2a217442c91dc4931489442e7a58f279ad60f248858ac90e323c9a885cfdb221633827ccd23b0ed2368c9e18f99006e1bc46b582b507920d5493093af1e5a04140708109099a11dc06653c3a4761da49a28f98a75f332c9d784caa4774a2c31e90db24761c9a9cad39507b5))) (q (ReplayFast.packedGroup 6 0x1c4c31091b0a72b14c487b9218a6a71a740f1860b079200aa9a3c229044a1652998c8d5119e24c45af90eb14b22a6c54a8a830ee2291a115c22b045e1652997c07524ea1084212859300e63e42996c28514294ca64fc8a5d142237444e14f139e262a0298cd31514c5473e8d088e1239e2dfc1b08c09143d48f691e8a52a62f4d4c52652f983c218ec3025245a0d249128aecaa122ba286a97bca410cc628fa978ce571505457651882f922b94ac617884c6a53f3e9c3994e5f952a2a0c2a48e5ea523173c2ba856f036e1b1c37952698a92198c7fc521f80e601c418a43c3878601b21bbca07143649a490f4085a43202141bb85949ff31c0c7fc4c65a52231927fcc5ef1ff23212014c0290056166294ec35300554a6681d8f2300ea173c2cc85930d26381c0f280e325170bc41654ac1870e2b02944c71f25031d7c5c45277801211fa93ac075242e368a924c3870055491672d8a3ea20f00240159107122948f63318a50a43713bc86d889109e22b240f093949623438c58886450e4d3cce5138a2b0a923cca90cc5991c0e164a90bd0f708f1485620f841b0b25481e2ca84230b3147f645488d518f6336c4f151f1a6464d1a691c41f1a4542f6189831105e63a149b5902b0012262471490ad217a002a8efd2f91479420e84191b09a07340c4e6427584ea420a8e3c54f0be146162d58c7a9923451c5458aa1153228c44f48a1b152609d4648918ea2bb2a845408a99146227a48538a92a2372a3454d8a33143a28144f590bd85a6090c0c388c280c72a2c5508a991462286c03189e9261e442c40485ab030e2c042c386e51879421e98889fea107485c514501985f23f8e0c3866918792f9e5f38fe314753fce0ea82369fc74c5c53c4f55a6fa27ca5fac6fd0e6a2fd46cc4e3b945227544f78a2b1c76281a7a9d29d1ba525f637e897c9e8f02c44dc4f0b83c23cb43044ed18bbe1bc2738cbef0ade0fb402a4e218dfa2ffa694d1df14bd340e4e289c9067e270a5fed2a5254e0be45fe4cf5a17a28a25fec33f144d045e08b832297df15d4104856e84eb482c13a4975943a486c509496585064efa437c06909f701bc0389366846346849d68a7c80eb368c03a82310eae0bb697886f08463368c03a886f1b4601d428e82ed113e08c47f2831126ca359c8d0914909f6197c7688f1b08f20de42c28885191e22a46da86d71e16295a44fc07115f24db479c44fba7562932176c51d0ea234843a4938106ee11e2118cda300ea14749bc91a31e4608c417684fb113e4db47f244fb9b4601d428e937923463c8c27d489f9fae0b145c7486f8a3a216e91e84ff88f60e1401342eda6f24d9427d42319b4601d428e85d903463cf20e8c9fb140a280c80c89f883870144027865c83334ac468d4165951627a450d818712c903ee97b8a4e80eb368c04081d105da059427f850112ea1d8c6f8851f01f602ec8ae819900ea33fc1838257038608dc1188ff31f7e0fe467a42318592132c4c6847c83870c1c32f822f03860b3411882ca8387451c8e081c30e6103ee6d1808103a20bb40b284ff0a0225d43b18df10a36175403a8cff060e095c70c8c0f0dc20dac1178fbf01f6363203ac86f10d201d4436885b113e16c49e14975a28e47a48fe92c511c623946478cfd240244e48e38a4f276a294245ac91b12be267c57048659226255c4cb8ae089ff020427f82ed1b46468c79181650ec637c423f886506120c1c7aa48659b7e491227fc2ed1b46468c791816503a225d427dc4fb02ee15c415a8ae889f70fe432d416585da02046d184ff0ec613ec0b28df1116a125c43244fb9b4613ec31c8479249200aa27fc2ed09fe368c94c8bef0a02146c28f8f4697df13fc1768e2089ff0bb40408da323e24a2c27d851b0a3e2fbc18384fe97df368c17691f1251613ec28f851b0102437427f81e300d60b2c1e484bd275d13fe0048ffa89f7368c27f91a285db368c040875f1be2074438f830917de2fb405d830717fa47a417683790902146c67f92eb205643fc8568fe91d0a262471d886c85db02045fe81d123d21c7c1798bed05da293c52c8ce714a10bb60408bfd03a247a438f82f305da18345f78bed1a06482c27d8ed11ea6339c51f41d1810234a415581d11b4239c45a789749eff0a1c64c4e719b4602046d0851f0a361404694832d1ce23d1e7f181e325120f2456d860b0c1a197c7a38a8d151649d46604f479e16137c6608a9b1506151c8c24f0b95022a645228cd38a8e334a738d3b1010107466d18081055634a48d181d1276225d43b1825f0bb64c626dfc07100de038c034895103ca0fac6c641d19b46020469482ab23463c8c7388dbf006a38842ed81d09c4338846d14dbf9b4602046948dbf0ec6468c94584ff89fe0384266847b0792009a738cda3010234a41558ae7169e388623d8375004e468c9ae92609a530aac3af82ed05ce2f6c6f88891253e09649e0471f8ebe1c7c5ed4ae78bb6068a0e1cbf50385251626f932e80c72a2c5018a3113d2018c50d4165879233fc3468faa810347049408165010225145278e211441251694093291a520be44a289fb13a227c497d89fd030e16c46428c911891251624b89c5137626cc57389c6810305949408da3128a02045278e2194a227645058a3513e62b9e2d88086928b28a45038a1f13aa28ac4f786730a9e) (q (ReplayFast.packedGroup 6 0x16d414187fa84634684817888307260a0c1698655234208c415786f7019634b62308467099e024c693cea7106908c68d08e1d046222ec4eb897913c5220e1698a87142e29f454782831e361bfc3fdd2950ff63e52035c88326ca348c9918d27137628dc4f88145016201ac1798fd72711349e2508489137d348e4db84a114113316004800a9107220c655c9c5094228f2441c0190ea21d5c8d08393264640bc169888305a62e844818947130e26ec51b8a3f1476051405886ff0cc2167c0358f9526ee32ac41882f7013610c480a4ba185a616a421b89890942271a4c4c6ff0cc220c2441d1491346258c48f89c914c6290453e8a8f1e361bfc93f929518863e541af88d50136224c424879302ce31121c9ca0907262832434ca0913da28444e984370c423c7c4548d188f0b16dc60d4393942e48dc4bc8a1485db28b451586110725006600c936527020bb47a587850e8a1a7c80e934900123f9466247858a3a148476c901c85db00649c0936505da1d247eb851d09824e5a176c01925ca0bb401587850e8a1a7c85e47858a4242f2176c01917f6148c17687b521124e64260c4892691006600c85210e92348c3a24393945a1e14515422f91063ef200cc02b003208bc35587450e8e4bb429190f507263d2c11490bc8727002480e849110d108be00c802b0d6634b4176822f1e96347c37a85d505024e049ba93831312002471490ad1fd20b4c4368617117508be359801927024e64693938480d709e45d09108803334fc69e82350e9214740358018845324141c8406b8de23d2c1c985df056a118425d8dfd00d50066037865f046a381c114822f0e9214741c9900d0e92147401591a9098240bc0358d730caa474c00c80cb2219006680691a1229200d437981cf0502058400c90bf009e0b2c00b84bd08d20d5c2b2887911022cfc40089a51cbf0b4c1354d738bb20db45f78d728983397c0358dfd06da130425d846920160b2a806c4eb0e4a2414806502fa30627ea3c2ca292742288a015c7590f0a00ac61dc521177500ae3ac8785205e30ec78a802a9db3123487a4d77975610dc76c48b78caa032a3c2c7850a423cea3c2cc3b0eb21e147268f15203a00246b588b71a4f12449a447858f0a0aac3c147859a4e30ec78a87590f0a0c3403587490e8e147432f83931aee4eec72f836d1c31397e8d4927d23d245248e991a11cbe2784815c9e313ae25e44ed4e5f9cbe460c8158cb119e244e272fce5f147940ae64b9183110a2eac6584e5f950a27ec71fc4371dde33c435d4d778bbe37f415a84bb08c11e168568009203a2624355902b001621b48c78747030e0a443c24d2798763c543ac87b526a200ae0049349203a00ac8fd8cc5892222da3f0c37f030e0a4405887e1212d30ee3ac852320652c6e34e903695ef0e3490c4371966238640bb805306e122b690a835324311dc61c484788dc71a74305406d80ea0714036852306264e0479d8d790ea2121607183130a4601bc26392b11e4635da036c1c500ea01b42e7875721121ed434790c680db01b40e280750eb20c2c79d90df0a3a148424246c5948a0ae625089cc80db0714036851d017e01d415c85d3006e172c2ce85210d8a0c449b290df0ea21bbc8c088ad21d245bc57b91a10ee246c43718af511ae42c23b8cdab11aa24c43fe86e3262e27e2371c771248a275c0b689f08d8b002469392eb13023fa49a490ad001600ac21b8ff110da183c3b88cf11a310ae60e2806d0a4201d415c8751220e0c4486f42b9838a01b428e80bf0a4201d488386a5062201ac2c983530b2a08ac0ca803705722c6c68642b9a516132a036c6c500ea172c03a81c517da01b400482b925d63fa49a4800b0cbe1a6443683758a921b8a036c1c500ea1a8c0368ac11a420dd25f6c31120b12c6e0708c3b02a20332362c1c500ea00a41bb808520b200221bbc6a3070e164a178cc930499071603a82f11a2649d458d81c4865f1bf46628730838b01d493a82f1038a2fb48e185cb2662167419782b925d643fc71480092692197c26f86c50dfa002c21b8ad8865f4cc42e98254838b0bc493a8075065e4a2418391f3038a10847c88f26865f01d419785cb0caa032c178927525562b04004837721ee14c21bbc30722d60d5426083bd1b190cbe03a91c324e90bc603a9275065e173c79382f10d0e38f458d8376928b4abc5184377a6a6431a178c075065e173c81d9275239e01bc014837706a63a5479182f103ca3d421bbc07524ea0cbc8e7806f01c604e428f903b0b9e451c79385010b26166494c865f02fa065c26583ad1c7e4a4472f938b11c623846498b7f0f420ddc997894526394cbe5018cb31461473e2e791c3a72a3c9e21084250b250cbe8e19275265e0cbc58dc51f1b452c3e54d8a830b6a291a197d275065e4b947938530865f01d493a9395255647cc29890f7244645ac1978b0f059622448e790da865f01d425e84c116360d541fb832ea39f0ef426551c380ea4cbc9d5859d0ba6172c8e19331239e01a41e48e9526ba180c065858f11bd473e00491cea6631a749b151cf93023a1415c90ff1c5242b4005865f0dfa1b147e951c3a4ea01d49d585cb0ba61674280914722ba4cc48e191b1239e27fc50289fd13da27bc4e882f9214d473e8ae91472662470c8d891a11586288451991cf21d54eae3b486f0a73b) (ReplayFast.packedGroup 6 0x96454e86ff0092074c54b84370cc216a43088d45114e1e8457783ad0986133c56c4049913e11b4005801504b200645448a9114862b0422b84a91d0a01244c084cf21863c4c53f802b0b4628645178a9d0dfe2a242a78967124628048b98c1f11aa2abc49887fd12ca09ac7a2896d011a3aca4c0c0192345227e12c800b002a00644c081d3002a002c00c8259130201245328a891486227c26784ed143228bc5488a9d0dfe153c4d38923140245cc60f896511aa212404687fd1926323c2268065185e05846458b3314fd322e1bf85a323a22f0433a8afe913f0054005801904b2260456084c701c6322c7f78d3484b32b0400c800b09d6468c8c5424f84b2373a00ace750016327c00a90c31582006418582e31ce2359c44f892908f211ec9398423069e3f9412784670192456273ac00b193e13ac00a90c3099e2b0400c8e8500923a9c5548f13227a39d446a8b9f1e7b1bb4797ce3323c53c4e23f836d17dd39d637f8d1d1cea289a753cc9f09d60eea742c00b0eda227c92387489ceb1c4c3878c1f22ee46c2738c75b19c938ce2d085ad1475319e2d38c669a7b2e3402a8727040e15c264fcac1193e131c26180e3236e400a64fcac1098601cc590846099171a5c188874e98d70c443a44c678b7e28f24c0ca91152e2a7430889809583002c9664981948629945488a9712f22a2248aca811406321c4f44019803200522f9c6e50be5241690a8b210ade4e8c73848b78b7e28ea447ca990b662a02434c5690195219e54c8a93186a2a023dac6a5206d148e56080088a430b8c12783308a3b27fc62689f086ef052c633402b952229fc30b8a9c805316e42dd89d6802b462c005c00b002a006628e92168017002c00a869926ca402c48a801926cd002e45b800b002a172c9bc802906da2fbc2ba856f1c32430c0db8cb508d23ed49d1801680170054631800b1d7e22dc00a871700562fb464f837712a100ae45b800b0e2e0054290852300551c5e37780cb120a1952015d1d92431002e00a800b0eae1ed42e7868f27022602005c015116e0a04015871717da0e4423084672342133c049910d055e2fa400581970dde219c54c8a31148a27a45498a811406106421b8d190a92388c453486790ce28b46358a2690cf220c5ba8868903b050c1914717802a22dc140802b0722118423391a1099e024c88682af0e2e20748c88c8b111d20768b38747103a4ab44334c8b8a4246449b58c8b10cd1c5e25e84cf2342148c29088b70502005437787410e7a431c11582cb059a34f438b4e298912291269ec8d50ffa09b48c649819a7a431a45bc015130222dc2e58dcb86da00a245bc981002a349c37a86f70ea222da6b9c5b5189d349e3ab8df6930300540e58981221933660ca908098771a3c58e4bb1899e11a24c0c01500562ec47ce89350a4600dc797904e801700545f6802b18764e043a28fe9001226048568e850cbe21b478c800a99170b4c6934bb1802a15e40158ecb1f3a1bdc1c8846108ce468401b84cf01262ec409a874f0cbe3c4c64588831459322e4348e3318d7287c51589ef13aa152437f8f9690d32fa48fe893110d2229c5bf883524412ec676c904e90d32fa46da86bb0d7a4c448d28eef1d55130614b89b2803314842918008802b00643ab87510056005451888690982147423c837915322a2c5498661148a3cf42d484371112323c45486bb1f7a468465a89e890d34d946b9900b1c51130600c875122ca005600a851d08f600643a88757113e336423c8379015600ac79e91a3131a133c2608cb51ad647a41b6925f08ce359c04980c90cbe21a45168a1f176228aa434d1e9110631ac5428a1313f618444344c6b98d60b4c794826d277e1ffc3728c8a98d727b44e89221221631aa441ca17151e39d44ff44c188f211ec4418467012603246e584c099b34d948058f06898346842608a29145a287c51584370dfe198456c44c1898233645428a1313f639d637f8d2d85a6259266cccd91a5a3876169883505063a9a696c9f91dfe27c44fe86d7114e351266cca0913da285421b82d31311220e1a78c9e8983220c4ff4015802a4d9491c8d732016130200ac0151743297c1c9c48914790bb654391e91a32278200ac0190eae0054817802b05da0e4c65a927d1a5a33645d08a3699b333645d08a3e99b325e43fdc48d13750e4e00c8757205e0e4c01582ed23d21fec66c8d2d8c22472266cd02b048633445308a3f189a0dfc45488a7191e2dfc66c8ac299a31bfc919486985060b4c37b82b51a591fee14182d31346258c48f8a631482452c54789e50dfe153c84b888516fe2ebc7e18fcd1b862edc135844f089a138473a4231938e123453041bf8126133c232406b92621aa200ac0190eae00ac00a82ed271e1d0439f81bf26d5005600c87570ea200ac035823126ca35cc76c801500321d44035802b0eae08c480682d30ff6177c8f486f710d20a0470e8a79272627841798cd09c3b0b4c3ab802b1c3a407431084891176275a80ed36f234a277c7eb818705e6230a806cd7326ca402c74247fb805600646b98ed926ca1d5c5438a1714c629048a58a7d13fe0a0c78d87fb13ca0056157904f002a402e290869f037d005600480149db305440818e07820a11926b9c07126d91fee2a3909702da4c02118d1a1205e0b4c4418231150a28f45098a790dfe)))) (q (q (ReplayFast.packedGroup 6 0x4ae4625438d893e29021b1caa50a02002c1e9838d14f61c0c1b1438d87a6482c55283170a0212a40d38a1509d6002c4fe82891566231467e913f0c1a36d2108c38d1b59069e381866318ea2e3c2a4860f1896238c47088e51b0224c43d08cfd0ac230d459686bb034e07bc1ff8f83042221121c6c38d14fa416450b85010916298c28f851b198a162495c86ec8b13083c547854900162a6c3818a1712c6268c27584a9117e22f45d587a116be1cc46dd913f0cf2183455e856112c227fc3f4883f0d4e059c296cf8309cb07642fb438d916e14041e984e5071a3ba2272c501062a0f4c296851b0a3e1394144850107220d5c4fc8b8f13f91396275800b0dda22fc46288bd175633f45af8c75227e29ec272860d060e13ac1c88357224245c41648db504a606547b3452d8a5a122c506452d8a5a0a2448c452d8dda22f45af8c750b110f4e0058a9515064774583838d86ae0e4218ac38d062a14b454e4315862a140400583d315362a1c5168a17014e238c5cf8049241d0f4e1c6800b062a14042968aa1228e286c5188a8b24160a3c2d38c4a871b0c54280800b09522a941c68a91153e2a5c7ec8a2f14fe2a2433087030c1e029c67390a51b0249a447088e50482101c1a387a119fa2cb435d83d3076a211c3f78f20871b0c54552850100160e342fa8aac871b2a6c5478a2d142e482c1c645f5925a140422d80a711c62e7c24a8b0888b7002c8c94315862a17d454b8a9908b64b5a2fac501001617d45508a9d228e286c51890eb11c62e7c14789498dda16fc52245f5862a14b6005876b25a1116e005876b223d0c56560831525ae2a5a18ac50100162ab45608314871b1c0c1478c4a86c729fc54192f125910c56005876b0af2140496e860d062a1c94166838d06c617d4548436386c6400453f4363929216cc2a483631246259c52a8a9f143228bc500913118ea1c0c47188e111d22e8c7e387fd1ca21e1c7e58fc9186d0e363b58725059a2cbc22d8a5112be267c5488a1521a229ec4fe838d1a91116e1b18a7f15064bc492b92bc86c715241b18a55153e280463a8703155e238c47087810ffa116c13643638a922aa45598c69117e22f45d78b5f18ea471452c896f140a0d8c1364315801612f4448802503fe3d4416592ab062a488c2964c2594b24c0c5414b61a06e2952597d19f1dd22cbc5b08c75171e238c53f8a27173e483a5b0ca911456483c5b090a0971f1524307914118e92cbe8cf8ee925e2395433182f91522434490788bf117a23245d58b5f0f0e2fc48358d109583002c3b58ac104522a62560c501001624b4556caa1153a2a4c50d8a3118ea223c5b0920e925b002c3b5822890ef18ec49686da90db0814105833690b705d459946ab8c3a187c3cb44e5801221b2242c62709c90f0e3528744871b0d8c58241d382964bba005c00b00da074a163c3530719074e7838aad1fd2216c16381d322ce2b020e9cf0710b6407435581d3090a1a541e18d668d57216c80e8fe91a562b1c7f48d2b155a2cbc35542c790b63c1c80e8aad001630945608b8f1fae4d7c07082c721c621da612cf070016295442d901d155a3fa423c8a7f184a2a2452185a31fdd12167838aad0016121469a4ac7884611e242dd01d1fd2216c563422f845e325a563d01d1fd22ab478390ff158e485c75950ff8ea643fa612c38b071234d40718c248c97192c36e51678d3e47ac69543c39fd20f0a883c5c90b25438e6e48adaa16328a451e8fbd13c13c1e0058dac9b7f47fc5054c9f817211ea597d01d1fd22ab464f8d670016441c6df8b2e993f0c4c93b4b59899a327c23c4b2f9e0e2cbc5ac4fb78e9e3edc3a4500f8cda42c2588c18703612b1e5638d3506262c42563c69f158e1d12588d21b16212b1e1e38ac721c61c64807514d95262a642d3917e9e472c0464b4dbf81c6131c7918dbea20f1d3c3a4868f0ed9404e7b89012a1ff4e0497a4eb38d563acc69a50e9831a0bd413b50c7a2921e0285fc2410c2a1af285ec0e1171942c60c6880ea15b16fc2e089d6a10322dc54b8a7d20b316e452048b7916e303281bca4306c229fa556c00b00da002c55692269613293c5108a0b149a168490748b78b6622da556cfe90622420400592d7155a3fa4188800b26ca2c2455187490eda359c32f8bed092a45f45058c5b865a2e544ec4b099fd2002c5f69270955b12540058fe917da2c2482c9365206e29245278a5122fa27cc5108a53155a198486088c51602316a840c6970e9d416618887550e912c2634b8b08a06f11b480e502f84864872815c5cb24312c6e2e98b1aa03b002c551500da1ba0cca805c5b914f13fbe5218a9d00560d8497f8a909fd3002c03692cc9fcb33c46264fcd9dde289a3dac5cd0f693ed68a68a529e27012451e85bf150d3af664f84cc9d670c4c3a74ea792f63b6c4bb4e858c4227fa685c6210a8e342c3874e7595022f0c5454e71955e2aa45004295a49a0a544da4dcf95262a645778a8a993f106c1a98c2482633ce4098874e993724c464d45f58b6629ea2f9c5f30be9322e4c88b351f0521be5498549150100564ff85b313f1002e437801500164d948058ac1a6da34d24c0d07500d1227e75e84c690df227c560801510de402c24f9348913f4d9400a42598eaa37ba024c5a70b5a290200ccebf08c500565608019001600545218a911512) (q (ReplayFast.packedGroup 6 0x298c24689c89beb059c0018f6f04d603d46fa524d9466002c51252478a4e149487a524586da443291cc01f004209ec49f52338e62088439a5223886e135456c478988961e22910c30b0e3d0c76390856f07ea0c7290ec6b50651486e9a18a52a41f0fdc23051ff8e721cd4382866914e13c6e78d8586a3fb118423283f701f9071627581c4a3e718846bf51cf9476183c51f4d879b0e29328e2c5bb1855470e30f82d91b3146de30e8d1a9f0b09bc13580f503ee3e12206cbd70cfa10342c551ab8cc24612459c70711653a6e31e8e9aa33f12dc1ec870ea3230a6c74551838b9a16628c0c187187942ce1bf90b2a2df05b4711516791c62e5a8a0c5d51a3d3d3e2e78f4e8de70be414186f2a1eb4d240048d6b091243d27bec6ed0a8e3df2898c04f03c242ba455c7611155447e86d8e8c8977118425d8354a21f43f49b050ff984e08f49c88328a1a3434437a50e3855e3d2c868c6f70bb61da2854c46707ea1192852c68725f111de23b81372431380670090a90b3142861d886750bdd2e0e5c186ec83fb0094085857707ea0d440fe8054a0df264c00589aea0c71c04831506b8a16140c831ca1d0016283a82cc46508ce0dbc27e50379426287433485070e0a1cc2814d06317c140766c2852e9ff7224c97e41b79c020e242e58ce9036e0dc27f7c04f09f93fb624689c29fd32a842838a749faf424c3014fc79b5e2a827d2ca6709aa296a7b3cffb23c93c1e1a78f4e9ac3065c2cb44439ac2110c5244dd39ba6286a698cd3115413c0e5358a750c2e29ba49ec93d14b5376e50782f9144935862218d6098034d1c6004da79a22110403880ba996f4274550930f0e610df60c3837d0cd6162a633c22b032d27365f882f905e30bc447147758a0e283a0e3c1c703bb119423383f506e60d3c65b8dda838f071c280847918ce44320e3c6f705560a0405381c70eea2a844e68a1b140628c40a282f903ba0c8a3bacda70ffa23543fc8b5f014e1bdc14082ab038e1dd4774ca471ca312844e747758dee0aac0ce8eb30dfa46ac72886fd072a2fc46048c1f11f625fc4db862b09c61dd48874da78dee0aac77489b90dee0aac6d34ee9814e1bdc14080931d6607741364eb393e212844da41c78126208c40f87fd16be071c7598a0313de27b437e8bf09d67024c41187fd04da0774728c9b91b4f128450f41dd85a61b120e3ca33140a422c55040a79a6a1d4405381a3038e07746d384f309d63acc793852f026e394423e4eb388f239461c483732219369e0ee80a7034611842328d2b18cf0d3c63383729a5711f465bd02908f1319e028801683bb07742c2c36d1ad507760538d3508c2351c38c81dc838f029c0d18d28814f34d463385d90ba634ac0538d4708c21194051805501530da46b540a78ea216743af80a908fa11e405580b90a0232dc2c2920b014e238c4728c9319fa394475781c7144e27e46d38a109d5f4a9c51689ff049a285a0e3c1c7189d39464f88a1f1412369e17c824c838f39a430781c7257e0934515458595362a0c5238585151932de0278ac9196e36060658390996f14bc20e930a8b0b151c21b8a9525d2183c35d88a91262323c4b083970b0902a602987510b3a1d7c1bc898d1de211841c884cf0e320f6c8a480a915362a0c5238a8d152a10dc97485850c1e32da054d149241602a46d38d811bcf1c0c3828a6e9b031cc43998d810a0e28926d3c8e311ca323c67e8585150e28f454284370c1e1aea6c0c2f9254e4afc5078a09038e141c21b8d81063e2ee26b3c50714d934d63788f4b1a57174c694d10d19cf339c688cf0308f5339e05d8c7780e204dc220847898cf176c620c75d0de130de2ed86f6981b1d8c6f8446b91be04a663b924a81a30354068846b020a04a2195c6230655206654685ab143a061c14289af12de1c3c56c88d51926206450e8c4115190dee1bd837d157d067e59d86bd100e07bc0cf90f8965f29342688a6a962f369c53a84d114ad1bce1698eae8a63174c379452b8a56002c2984b0987f213e2560c52508f12ab654b8a8915ba2a420dcc00b0371110e222844314b52aa66948a688543002c295874a809b0a8402649498516061c58b8c96925b111453b4919855e3e72422ca5908c21bdc0e582b48fdf0b4c1218faf064117d616982f91eb23a2c7d288da8b130a6417c8af307ff324c74543d38e7a1cfc09d4363804e11f2108c2f920de483a0d3c1a70422489c1b18a9c8423084496b8211034e2a641b1c4eb001644fc5c680e1062b44842304211842236b2089c115022609e2108c501001608445509147152631d44718b9f14360c542df8c3f12910c560058aa10cc64b0c6254211834e0844280831518ce127c7f688bd16be4a3a18ac501062a16746e58390862b496c89e87030cc6312c14491348423002c8fb41a7834e2a440058a9f152e29fc381850118ea23842a48967124612a41088a551f8e3034331870318ea23843d08b2d186a239467e88e31262183c2a486bb171e1584218835d1f06055c6f3421194fe2a440058a9f152e140425488b708ae1c0c3318c7511c21e8461a88e519fa183c35d8431086e322c5c741a7862a0c5c280800b095208445508a9315322a0444781a684230c54108836325ae0d8c8008363154a0c5c28084a908b6069c8dc4363954a1404005836315362a3c50b920b0e06) (ReplayFast.packedGroup 6 0x173c81d8b85275a4e5418e926308862c342ed859d197e28847738290997f282c8b3892d1eaa449c9d54291970a31042ed85cf20764eb44688a0b272a459c2ce875d1be232fc148802f035e1f7c9d5903b170a31042ed9167063a498c0b6859d175639045e953af8a0e292a9d6ca6d088a293a9caca39088a28d2931ca6b088a29328b3c9dd088a276265fc9bd088a27023f0c6e7089628e44ee89c1141e1f845364c2594d2112c53b4c13a07631042e785db063a304c5868c2513f2277c5088a2714d629e4541818705f2406c6499166984b1d7418e8c410bb6173c6098b0d17f2309463ccc410b9e2e142498a4e984b1d7418e8c410bb6173c6098b0d17f21c2463c8cbf184a250c4c189d5140e0c645c29262984b304c5868c79197e151c3ae831d1882176c2e78bf9184a287462085db170a124c9be4c259882176c7948c13161a0c743849395170a3094959539585f22bc481d8c410bb627743828deb088a2e144ec4cbf9882176c50289d113da27bc17c910b15e131e66098b0d2076324c4718c79140a27dc4f68b9713dd31e63ae831d188216742ed85cf18262c345fc8cbf10122c043f188051756151c4ea8a07030e425c0b6828518f206ba65fc805175e2eac3ae831d1882176c2e78c13161a2fe479493ad13a64e5465f8cb0a75b324c4718b0d207631042ed859d224e27745cb89eaa24f202458087e3100a2eac2a38187212e05b48938c79873239f25fcca3b13e2275c50f8a09147a291c0b68285030e0be45cc8bf9100a18345d78c790e45304e6d18b858eba2e14609449b9472270424d8a4aa75727dc22289f28d6301c403786b09cdf39bc4fc53a18e8e04e43a24b1da1ea14ac34b8b1c925b24b452c5399942a28ac5cb8a6ea72f297c2888a6c9df73bec535539593da2844478c8f113a50c7632385d50eba0c72119c233044a1b6a28ec2430d6627c42e1851ca7271d6465750d99e32436485353918e920c3e18790f4a71f278c30b89dea6df0f6c898841f1ff92c263928b090e45378e4fa8de30a16002c50241fda6de07f29c6c1390a55383e3908e0f0e454e2613086dca70b141c63a5383832e4d4a9c0ce191c020dc41c391d89f7b170c7de53798ea21d249bbc7471e723aa6212852a9c17332463a4b458c6a382a113c3350676089c13141fd8c7a2d14390810b00aa081c0fe8ea8a6eb182446590db09ee3a329b7c6430e422c4c1fa8e9aa6db3324398536b8ade4d9e1b590029f9f3f3c19453659ffa107c3025245950649149b14819886e2062922ca83196a491480153639c324d7e1b69002a6bb372c70c5353a40e16648ec8e18a6a31a2c34690f48803167c33584010d754d3e2a3854d03214d263b9835b15bd2fe66588bf915e14d1e302841f0c110fce34d83f2a687181430583ed079537ae6f58bf0a6631d143a38d3f265f04e487a531d8146042c2325317848616dc0d64b85a1b61d745c2531187163c9c23c530b855a1bda486c92124962432422c4cf108a36ba981d301148d332e66583e91a7a3afa980c48914d14bb64e790ef891a29a2312c06d1bb9067e2cf93410c4a067a6d2ca41148a28ec19f8a3c89ef13dc39bcb3d13e513de6ae8da500da13dc66987510eba1cdc1578b4f1f3a43bc8df850725cd43be03691bf21de4b9e2498a38a1df1c1424c84450e0a39164718493147638369738a3c9b4b01b427b8cd30ea21d7439b84cf1296262c4838a211496294c52c87050a0e369415786f7146a3ed45a78f9d0b3a293452785470cd223b45dc8731027e050c4728cfd1c8a4e326d2c06d149613dc669875114b21d7452987371442133c6d289bd053205142838705120e262c4a58d55086a10c450582f9172e273447480af0f0e2b8c87783269b4b01b45258a2110e22d7c5cb8a0a9b07360c9a78da51c1a4c0277cc3eb2125383603692ed00da1cdc66984f70ea2030470688e10906288c5cb8a689c1b01b427b8cd30ea2110c6ee8737099e2154241890b129e288c53482830e0a27343c08ef909622e8c0478119016e0d340ae8e0ca603120c5064aeb95d63d4297fcbbd25de4bf6189831121e94bbe5de92eea5eb174c37852ef8e92437c293c52721e947fe3509246a1df0b4480a4cd39e96357239bc06d09ee0cb415582e717a61d7c30683f921de2e2427c82f30616041419d823904be4ecc39b8a7714e219a48ff8a391aca334c95e51ff94e219a48ff88e519fa3eec51c52ed8906296a39bc32d092e0cb4222806d09ee1d7c5c48bd307f20b9c87782f306160aac27c81050676097c9d992ed1392273c33487050a0e1cdc65288e3138e21245a2854713854bb6036920d09ed4bae86e875f27714b962838cc0a5bb2d9c8015075a0ea400a841c2d321054b368a392c4996f32dc54552c989aa3bce7798d7e9c3f154470f430d861e0c3487a447788fa11dc23c52c3939e198c4e3425584aa43d290ccf2724314aae1f6909325554af6541850714d54ae680f8912a5630c2487a46ad8b2a481c35652af8cc62a5a956c5d104be0732955c5fb0b254a6634386390dba0f9c3015249a49243d2948d0dd06120cda64cca5913d6273c502829d19314a3e349869121e94a2e2888a74a4ef27b44e88ddf030e34ea93ac00b14b549ce54e832f153d23365338a5b1f4a26fc4fa89db0e02307c7e788cca4bf29ac2db89dca4b7))) (q (q (ReplayFast.packedGroup 6 0x2fd271cc6f10dee379e155876897d7142c9664b8f8452002c5508457095207145c78beb22b52e3e54c8a8b0b3e475c5498eeb171e238c47088e5191e1e8467e84011bcd2fae1148a991516167c0058aa123ae2a4c22b84a9038a1404772847906f222e45f58885191e1e844548de79b9e1aec21b8c8a99e714046794d83a51e165a586cb0d136e27b414c8a069ac327bc17c8a0499b341ac506443d99b2197c03685d30de23e7415589190452002c0e286c50ed24a3c6b0800b1b0614040998de7087a133c18a4de7919e2d7c9c592ec887b1c3c389843d1a623fdc8d84d8381c6342626691e1221933660368d6119b234226b0c9190ba6002c0e34d0980da174c48c8593249201c48ec910c99df02e47f34ccf95860b4c8f88cce98cb01cc6b04bcf9536285c4e689fe845308a40364b6d946627ac6ff8a4692f30e242c944c1948e25e45464229872213ac79a8229145606bc516800b14661304511850b06ae44840708de7144e2e3c2da8a1e898313ac79a800b045228cc51581af145a27bc053846108ca275426080930146379c5138c6502da3424777422989d63cd400581c5045227f454a84c108c23ac404980a31bce29ec5e780a713c60a5c0b68a15257e2db47314bcfa39208a62608229035e002c54d89ff09d607142308bcf200647941a7850108fa285c05589cc979f002c0d782291536298c8a884eb08c244840718eb101460d5c4ff8bcf14fa268c48f8f35038a400c8f2833d19ee14ac30683fd21d6285c95388e3050624c46498961225e16747938a86979f13ac26084611d62028c6f344c189d64b82114cd8309d63cd40d7800b038a11841ab912101c2379c11484c1014e3afc2618501258a238c4988c8f22c2183c5c78d17275113069d3860f18ca33bc17c8d17179e0f32114c4eb08c244840708de701c63cd411481511d623a446c18663001607148f28f670a0233dc1a7860d2432167437785d3006e034c0558e390982274271cd39f139a274a6c1c4eb00162814230912101c2379c5418d3513d6350c5234d35814e4c0a3aec4c323c2227a0e2c75d0016451c0e28f351b0601b40d784611d620d5c890809301c2379c69a80a723964c0a69acd350dca39045478a7b13c605b42db8563052e38e2720cd350e0627ac54d8a83052e183c0b685b71c7245c26f3c36f171a49426c1ca2b0e0628ca69ac9fd0e062812114c22900d91d766f38b19035e1d443ae8f551a6a379c58c875d0e0e0c748e44531855e14c269aca6f25ea34d21e1c74917760f0c18990f49a6b48c418e875113ba28944fb8a391a8629ac81e8d349a87170c121860f1fca3bba69ac5cb27012c666a18e4115251d766f38751246242cc5428a15145634d43ae8d8324451d768598de7150a06bc3a88a15246228ac4fe8f5514f62c644f190b31bce2a143a88a151a6a29447a5875c9a6b27f46f39231145606bc7aa8751207a29ec58c89e31e9634d41184b198486061c2d58283163142ce932870713ee379c0d78a0f246228941418f5514da46145078a6d0ea206bc7a58d35216549966f392310e0e28940d78751141e29b47aa86e5149646146c18a6b269628e2918c75117b62f4c18583f925d52c660b68b19035a197c3ee874715a60bcc578503da1ae351c329903ca16724f452d937914720bcc2d490b29b072e146c190d69bcf379c54a870714ed488e0d7857900ea3d549118a51092628fa911c57900ea46163838661147227749438fbca1b328fc7de89e2a1ab124c51d505d8926275a81dc9d519f228aa7eac57913de27445028e6d05f246022fac2970be93e6e17c8f429a070a5c9d28ac499e333c42b04cf599ea28c2260d0d913f10a8e68189ce853b0a744dc84c113690a76151829d05322752151c9ef05462742755d1851d564dca7aaca710e0e2a3a74dc6f11f361bd2743c5251d0d39063838a749af71c049114d29939241744e34cbf8d3e1a8487a4c998eba294263ccde714e2141c4aa4c41938e49944e24c1397f218f44c68e9b1e02180a5fcc47908fa04dc4ac852f083a180a5d4c58522190dae801863d0ade4cec1b6836b06a24dd25c2c0a70bb248c258ec37911112c36991931f13dd2c2e2838d708ebb125c4e3464d949e471c528431d8ea24bfa18cc3b121a90a4625089be835f2e140d78291063231042ed859d063a293451a89d9141628842448a49161a29644f9912726f906be90681ae85230c6462085cf170a293a0d7c319052240ec62085cf0bb616743268b85146a292c4ec8a4f141626f44f98ee711a2151c14e802f035e32a43ef8d7b175e1e0458687051931193618c8c410b9e0c7451d8a4d138634a42488a5c8633310418c875d125a0ab43268bd2925b115c6ae464d8c9a1b4c5b88ba906750c6618c8b0d1882304c2808fd516160c4c58e431998820c642e7831d0bb61d745fc431998f231042ed831d0e1224b451389431306275450389ef06c20c62496c31d188216742ed85cf207624b460992bd207632fc3ba8a1c997f32fc2838a04997f31042ed83610b3a0c743848cbf0a0e27aa65fd10b030e449c5cc92b2925b29ac4ee8a0f14da29dc51289f7030e3902148d03b1882173c2ed859d063a2e142218b0d125a459c9319395275a0a442228a0f030e32fc9068a25275639061459127173132fe148844520762e1424d42919882) (ReplayFast.packedGroup 6 0x298c68886f703461bc406489e518f211940c38a991e02133c6ce932a8253042c51680d106ae27fc52087710b3a243454d85730bb23d2c53e875115323c041699295151e04a493d457381a229043b885730bbd36765208c9304f612240558d1114c5338e3a8903c979f34446498d9c921b042c06887710e0a28b450b82f90e5627fc1418a87121a298c22585111fc2412c47089e50bb2379453e490d8e0a1cac68880ab0a0e2f3a085c0d114824834780810b0ae70db42448d6b14c503460688a99241a034454c839114e227fc50b890d13ca0a143b885730dea31e63a88a9b0e0a141c825457381a22a6448689ff0ee231e44028baf0ae531e65168a1713ca2a1c0c3901b216a1d4481e8ed08ae7034454c89ff142e24344f28285126a119c049826f02c205b453e903d171a1bbc2b940d199c6119c06889ff142e24344f282850ee22a1c0c3932718f23c5437a8a2d01920b4c13687ff0ff22c04569901b05e61d1c32f858b06f2452c23e8a6298f303444ff8a171346258c48f8a9b0de637c451640d1921a25943848771150e4c9c52090090dde034423380a3153649ec230906b028e31e2835cf2d0a42498480140d1a0121bbc3848f0113fe243401b8a171e2a41ac0688a2d2137024c69650098e123c044ff8a1720123c548358a2d19c634b2804c90d13ca27fc50b89a312c6247c54d8461099e17d49858a2c92cb1c2478089ff142e1dc454389e5030e4c9c5208a7d021628b48938e01203641ac85a490d9e96118465a8a7d0ee22a1c2a384670126133c4b28a99014e0e44531890d14e1259638489651e032a64380909b198b002c538496593fe285c0858d2d145924363af875115364a9c82b41299532042c516812908c2119c4ff84cf01260b4c4b28a1682531dc453e8d110172285c4ac865f02521a7c3508cc4825328b43b88a8715361da41708f4b13c9042e53e8a410ee20ab478a8a9b241a2a6498585df0252028c0a6846501aa133c276810b039229c4880850705e61cd44708b7f091234745318a8f121a119a4accebf12b133fe0658921201104a678a8a9b0ee204a454c8eeb2342482c5388bf989aa4b92094c7711e2a49f4094852108c2243675f890d12b324848048602921b256478084788a4313f41f583f90c0649645fc41298ee23c5493e8a9915362a1c53e85471482168c1568d6b079204a48d1846508c2132c67f8d1106d203f416280c70a4104a6486865f0792133c86183db0c1a3304387850111aa11e46478128a167151c14285a522dd06162d2818703093b860c382850b4a3b82841c7f5198d41ae00584d514e138061458e0087ff0ffc80d4c71851631c2825ca9b150e285c9538499200f32545784fe79fce0ba45728d470e413f9e39284f51b8d3f963828dea80bb017402f86809ecf172c9b14eb1845213ac75880a30bb93d56225854917d531c60b6895497d705b46384bcd8d323cfc63693a10622095258fcf910b251dc693e8a170ee2002c5388b1f0b96174c53e89e5179a2a645f58759145a0a2c26a800b14e21c044ff8e0182da21a25f5d2ff0ee12f3618e8770963f1dc458f8b318ea21bc258fc6f1034627fc50b8a990ee2002c53887010eb228b414184d505a62f1c0b089650126279401b816d14fa23d4598846520b2041401380cc8ee327fc58f891913ca0ab40e58be9006e2dac54c925d097629c426a8bcc89770ab437b81cb16d633bc6b590f70ee211f48fd84bb22d6032c8878654979b1bdc0e58a7d02da285c1428a99179a09bc049846508ce03541fa810509f92f3654d87ff0ffa2bd446a8c2b1a362a3c3068d6b07122fe25e3cbcd04d52c7e51689191ad643dc23c847d0a0204dc0558255179e01cc8b581c5221e14ba4aace8b05a6224a23bd3111ad60e2423b41bf983e06fc37948f587123802434cb1f183d021609c80848f8b2f1c47a41e9814e38e20ccc82b0fce07a20a3c0750dee1674114800b038a17544348461099e051c54a8aa1151a291c54d8611086e4ba456c41478dee08a400586f50baa1da45a785d5241601d443484612186079c2338093099e0c5c49a859d045207140cc8a8f133e246c5498a8513c6385450a89fd050a061c9df8c3d15b2443416d830105fe189c06088b50efa14343e281471771066600585d52416024c03a90c3099e21a42ce8229038a3d542a7819912aa2c040b088cb040e08044728beb258a1ccc28082f30596440400b9003097e031c1aa847b06f227d466c8b4113b53d562ea859d15164d6c54349558016175490588690b3a08a40e281991602323c47288a917d64b14399850105e60b8c00b8577040a4404063847b22ca28dc6a291508333002c9058229038a48044d483791eaa255430881989eab1404285847922d93bae5c785de9dcb002c21e91690452475c30b8673171e176c0e28da114523b9452f86f720960a046048a13254a4d32772c43d0ce6002c11491d722d2142c30b89fb062e0b4c9528bf499e72b9c8864b8f887a01b411486551dca1674065800b045246840e28b8f09822aa423084cf0e1e235446b88cf191e33f45af8cf3152a2a6c5469007148d33ce8d0920b1b4a36d46278a87199b35c467989a8898346848a484c1241636948148ccd150d3b96114800b1c712e3e11491a122922e3c5404e4189123692260ca9509822a6a5fecbfd2106)) (q (ReplayFast.packedGroup 6 0x1d8c6fb49698dd625a41578eca92d34e3c3848a791ba6061c384802b14f2265c489895714f625a45d792eb05020ab41578a11144e46c49c78be722ee019c13691951f86058c0498d3100163c0c9318e2d0d56119c23280e707ea13f24b4c70900564bac442880514f245244a082ad055e28445138be712d245dc32f916920361d5c65e52eb8e1200ac765c9411d961c2437a86f70eae1d8c2ce85db232a34c290cc47d08f202e490c43f187e202920ebc1d718594b9630f861710c94ace530861714b949f6959938f24fa45da966ca510c2e293295eca3f0c2e28ea959c9e9140649f61428dd2a2ef45dc4fc527b938e185c4e152658eb61a3c65742338466065a7d8c12f01c93aee0468eba97af2f5c33e8fb0a4c317340dc525d85123e3292cc67d16a949462e8825f08261b728c8c2f92321492628a82fd0e69489e1698fc0861b0c349238748a44705845e34f23883a4e32570c2ab1f3906de0db8d009013170c68c45198cd216ac40445178a1623544718dc30a2e14649198ae090130a5c17c818715e230f440486e51e4545e68bc8ac2a40345d45a58ae08a330bf428c51f18ce2479617d873297030a6c5598b811589404e73385610abe059c9a44f718b6e090c6138f7120261e7c1958d18a1fb04dc87e51e18c22198c6bd51cb94f228f45458c61149d460621b8a98833f01140cf43ff85060ffa13ac6fd04e94586395938a89331cac24c4f9b85063e6a200c5470801452e0d79378959716a456551278a8e4d5a88dc00b24c142862de91268fdf0a5c3f74f1b8a8e3c6a098c133026133462d58cd09dd73bac0dc505f8a9e4282807c59f268131f663e90029fc71a1c6c44faba5d63cd272cc59f201d0206005808099c333848014d9d8d32180a6b3cab50dda16bc4f24cc5a61e25143994cb79992313a604c63d10322f625ffc4cf25b92f661dd8a9c96db034492d46418c8229da4e4cfe9196d206603185d9034614746ae464194e229b451c866920bd15a651c848914b51476796935f12690a7606889c881fb27747f18a6c80c703f428e863d0df2427431a80631542280c5458a1b13d24c3c5ec40638a3a18f431a80fd00c60c5c37c909d0c1a0a743208f2d126a15a49b14641962e33145ff870f1cda23544678c9316be1cd43ba828515e2359a14ec819154103f607e829d1ab903f631a82f300c61904796863f029a0ab486e833104c6088c16580fd22510a7631a8f2d00c60c5c28e86f901ce18f430691e9213a0a7454c8aa1151629d49878b6d14890a768f4909d10320a744ff89f71cda27c45b6c50726da313a14ed1e9053a27945b689d6853b47a414e8a8701a2285c5388187260e35fc46a8d9d22190a765b68a3d053a28e25b6cb6d099e13542448a5b16ce35aa5b6c4370e1e2b6446788d90cd219c4337872f16be21d44ad8a130a8a36ec2508c5c9033427454d8a0513d6291c7e3881880c718f437c851d213a18d430691e900c64a9c2c28945181228cc56188d719fa2db2604c63d0a3a183431a86f923d2018c4a292a7254a376c14ec66917f1018e84e806322360a7472c8a2913de27545038bd9850a460214ed11b17b2247c4b189a3150e03444ff89e5142e0a740c383fe97b3446c5ec89ed13a6284c3348fd297b3442c5ec8fd513f52f666048ca105a6233c0558bf516be1404399847b17b125164a28aa08b0b35844f6451d8c7a1be42c28f2d01ce18d43068fab22c2149c28e50ff944a1114510451d8b3a2c5c6ae80d1230a331415d914b11aa235c46d87fd192633f43c38dff22162d2428e9239048634642a190fe9c1327ec5148e09106a2f541765185a476295a8b0c5851b45452e41a8d7f13ed44be52f85ab13b537fe4e98dff14113eae2c290031c320d3c7d58da31baf375c23c4fab8d420dc470c83511f5508de0f18236a21f491c9bf90f48a4f1d64726830f1cca149a187c7591c9a1d143a4869f061d41ae1218e0797aa3132665c8d517a231fa466cc4f18f6287a2c2cf2d119a161449a48cd8c6a18f479686f919961d6446680a3006e381c06a86ef26c5381e31a863d1e5a1be46658759119a028c70348cda0ba298c4668a22a0bb12243fd4ccb99963cb2825c0a3019940262888a0d05f2288a6f3c5ab1a31332e37885691269331682e89d897b319a49cb490d9f3a379c5a346f98df2331403646f9998a489c31a863f1e5a190437c85010c7a002c3b28ccb198a1254005860d14a627cc52c86fd121a4024179904b1b32233c5af87310cbe182c0f182f30016296425189bd20d62f64510506ba1ba0cb40a68263066d412e07082cd05a60b2c51081e3065a132c1318105066d40260058a590dfa27cc5fa873505a6238c5108b9f065a46642e089d8998b3cb407086411989332e31e8f2d01c2190454e849514ae33168618c79899624361e490028df33cb40708b73200515ce1fc8335066604141028054825311b42818cc522a1042e32f939281a349743b88a871346258c48f8a1713fe03440858a2d050604a4538800b267e2a6c953857301960ad453e8eeb0a8e327456489311d162a622b9ca170ee22a1c4ff810b145a04a4538800b254e2a6c14189a312c6247c2b98a990ed20ffc37c8187055e27922b9c12914e24cfc00580d10ee208a42758ac9199504a609489ff142e042c516828301a229043b88a870912) (ReplayFast.packedGroup 6 0x38242e58c5126fe31843318e090ba627944d1891f12c6314400592a90b964bc42ce81c5142e37fc4988fa113fd3186628800b1c12172c9788a930ba628fc32a80cb234231842678461252d31860e2849314a21c3c46a87fd13c627f4233816d01264cb41374c519c12172c8d085d318c236bc5498e07138e3c541568a7b14de278c01b8a951a82385468d850711aa23643fe88750a8a04f406a8a1513fa024c1428c509c0f128451f4daf98c2197c6d79393255136be32f8c61272636bc33193829bff30ac4ff4daf9c12172c97885490ba6071454d89eb148e36bc9be4c619c12172c8d085d30b3a31845478a9314f628fc4f18a6f145641ac8f94c619c12172c8d085d30b3a07149c18e0713d227744eb89df13aa274426a8d7f0a92318460d88d713b20d5c67e8467213637fa703ce071f2e3bac5a084d514d6350c4fb4f97944a13545184e079c0e289c5188a1f13de15247cb4e078486381c775ca81148a350c5014e079682381c66d4e09a4164e049c18eeb0bb2472c005913925d22a14536861109aa3822974c1c50cc228ac6a089fd21b3278c1218c1f05a60a5c46b88db19fa1e1c1948143027e43628e5d2e9151944e69c1920b0cbe44e49c98a8ca273197c9c992e89dd74e0c905859d0bbe3bac89c82ab23961e0c97451cb8f062a3289cd14927164e040e291390cc229ec5158d4118c2306c90d835708ce024c77f8d2d142944e69c091a12292071453c8a6d1452472c6bf84d511ae306c67e835708ce024c77f8d2d22714e2e51e8661147d4e0e14e84a114814e065458a990cc22a4a9bfd37f04521954065846100d94dfe0058a9b148e4bc454a8549171e27ac1148aa1038a133c9becc8902da39aa9bcd30f15154dd6514895b1336245c50992a518e123d62e588f4966b172c2b74b1b966a0eda4c0c5d316362dbc8b4898121e94dce381866318693bf6924879f1f1e3bf29b6cbe909814d6e4d1891f12c64a9c74553578b52336c66b8888a6971aec36181ef042e364a926c5030a1649329a4c7050cde144c625534186da15da8f3c4d523cd4ce64e98a091f7a281a995c0530ca2020a975c5cb11ea400a966cc0720054af63a287470622491a959c75320794a6e87b859aa507400c1c48d2aa4fb15744ff527b891a26d2931d0f709012c0e5818af09fab1cac7ea5237892e0a7286cc9e30b56090c51f90d9189a19ac33686270c5222d28d7caa114662a0c54d8d0313d546ae1a7900284eb09d427288e0a0b746bc50389d31426285491b905b235546be8d792a505f24afc9419358a35f482c1e68e2111c618446498a2b150a41344f1519793a6340c4f651778dfa0be49a68ac2a22f07fc1654fd593de27ec4f6910b1fa940664f789fb13a227b4885901899a3184466850978cda4ce2830ca231fa6276a815d38300e601bc57b902b20530d3c70c500582fa340204ec9c1013a292a664ccc920093e8646a88e31b761e52786c4d508964b242f68f4489cb2eac5bf855f222e1c3a10ac2d30a92051493f8ac311aa235c46d89310ffa224c44b87870abe3c340b38ae3198e0ca43f882150fce1dbc1a084e49ea7348c6dcca11038a06946068a0715ce274c8bc89ec99e719cc8144b419476275c50f917913e125a619482390dbd250664f90f4834b069495e487f85fa36e20e3c2d709c62e0a0d2c709034a127c015411785fa045a0d2cdf72536250438481c509124acc0e38f031ba6069493d828d22ee0b4c26a8e9b10fe1d5c698487f8e12374c6fb8f53269a1c4a413d0610e2515763ab908906c33a1c88741a5a2ee2ed40d289690b461c246e98df7253645244a0882706ae0d842ae92cd00ce33cc23387ff271e024c3f18b4107323b82413cdf725360b4c5da81a512d2168c3848dd3229225045b4816d15ce4e3a0e3c1a500ea209c23090c303ce3e846fb929b0e12002c6988bb5038a21fc9318f53038e46bc4d0873311aa257c4cf867f232d209e3068709001634c46fb929b176a07147d08c2310fe498c06586f70502374c7a981c713421ccc411895f133e19fc83688269f43238c0e3c1a500ea002c24492b31282071c6fb8709001634c47a98dd3191e324c5da8489256606948a4938f24fa061c84b880304f9071e2ed8ae7038d37de95e91770e124bac0158df712821d8c0e28bb5034a452443f92630c1a36849c7927d17ce374c0c3932b25661bc46f8927b221a00bc0658d111e0602ac13d8ca9100a05b45d787811c3e255c4cb8db708a63e82995c70925d600ac4a08763257a12446f8927a9bef37dc966532382da42cc0c24ecb827a15126e0c4dd1b812ed676581a58e124bac0158941034a344c94d41a58e12374c4a081a50d1e34c432f92eb0056071417c873322ee0b4c7d380c3271e246493d41a58e124bac01581c51ba625049958d31176a1d8c94d81a51e0613545cb88e116fe307c8bb41a592821c24975802b0b9e2ed43b181a50dee10f415841a58e124bac0158941176a4cac69887632536374c2e78919271e45dc7d381a526452ed64a0870925d62ed4015532b92821c24975802b0b9e18343ab86d907871d5c1e1841726614c9e1238326a6474c1c959531fa51e4c1e4bc9002a5d7127c95e52638c56187453d51958842106c261500b9c66402a8b4c51f0a3643d2765ca790c2e2a126fbc4932579369e6d3910c997b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x77e346860503be44b260bc731182e1cca3c2caa91df64e5c288833f14e90d763108d1b119e2d7c46a885d0e621cd4919866f02362af441f878507aa0d741db47858f0a11740458e66982f40246ed4c13a67618f4465856f26ca1822035d1f300d62352606d35f0add2f3e4ae900296d3197c898495d88ca11840518ac919ed0b06275933f1d620e4456482c107330d44801436ba606287401b8ee9237e29645028a4713d60e6455081af241a2a6c1188a330b86090c2f3895d151a2594541935506d636046094965830e0a140b690b31cc125760d78231108b48347f38d6b071211e423e90ab026e1bbc76c825501aa3fac0518ac887333ba48df8a59148e1c241cc884514660ab49858c0d0396167454d82311506188425d8d6b14ee0e246bd847908fa197c09b8921203921161cc8a0525d60c5c3848a1d182e173c96643999dd246fc52c8a0513d628745238a8d0b622114541915312ca05b42a390b3181a1f7c4428a331dc22574169839916d121163848ee9237e29644f58a8d030e28141428e291caa28cc5e784cf108a118423280c91a2139563848a5926163034118851d20060db45b3893522361482714c1c5213a1474801932527352f3e6968c1f012623545e7846698270dac2e5863d035e304a6a0d0b3110934f6778910c9a6b3f6c8014c1794662a6c55089eb150646bc0b686210b6e1b9460b8066883f1814304841f0795332651490ff2075318653a8a2513ba18847e94c518cbe246c7eb8592961f332436048f58e5627ec4fa89f70b0a27448038fe0910701b484e48098a0e329207ecddb01f91016897916c846308c454a8a9b1542184420288d719fa042c52388091a8a2c3c2e18a8d121a27aa404cc4f153508c68df8230880b3ba454a8a9b237e08c45508611021610144f58a470b86313c4548931110620245414883838a042c54d91bf04622a8454a8611080a27ac52385c311060ab45198fd31409220e8df8a95153608c455081c50396051c6be8a76880b46fc1188aa114b22a5448c8a8d0a9e2a6c30881c5148e35142d488a709ca32d4541423194b2101477482311a6a27aa118ca9502162a342a78a9b241a28cc54685ab0462291a202ca59148e318420248099dde2812202ca9b080a291c2e58a830ba627ac54a8a331a862812202c229152a042c628840503d22464976440595361bc498186f713d628cc50282b11e322a0c01b88f517be4c44013836f08f614bc09680cd2096117c69e4231845e2872085c10b0cbe08c420288831336350472a800b1012197c11888831336350472a8e29080a350400581c5091228fc51c86110a063c32404ca61146e299c7d28a23086e184466d88d719fa202425089db123226fa72acd21159e04e4793852a9afb18446be4d419236291c4cd9300821708c4985891b02163ba25dbc06f032d266e72b8883923610148e58883270208c45984883880a246c8e5865f11064e4c4cd4883880a198448d91cb00163504118865f038a4e4c7758eff1106271c37b82af21b1266e5428e551dfe266c15782310ded266e4f08405150a1994333895b13363bac48d91cb0016350432f81c505a6307c3f7829711aa233c46d82f30ffa20a43c39073028604fc3d189e112b6266c48b800b14da284c0328bb702c61d3c18c8e2d0a0212c272ac4050cc2271448d91cb001639545364d419a8213543308a6c9f23307c8788d409caf08c47044e55880a071426a888309423952441c9fd1456307c14c88d911b621d43c388829cab27c411886f70502101466d88d911b621d43c38a1f1107197c169814522120ca417986b70e9e14042a24405838a08c448d8a9b0cbe395454c89ff001629c426a829d01a2268c4b18a17050e4e4c516888305a6051460f8bc7104e235446c88db05e61bdc64988750f0e1d3c1588c330a0206746aa8cc7018a101465687f09cab3e445b64e098cbe4c1a6d7cc2b13c9246e84d872b0462246c6d786f70de2381e15687689b5f1cac96186631c0d08fe2e1823f0c52313248dc6630e5608c41148daf1caa41ac48d92c30e564e6495f88e9091a1e1c5308ec303d2278a48dc2291c121cac90582310a0e36bc72a866f0ce2198c32f81c50dee246414089e3142a39ac48d8e57200a2e8a835d23d09264bda6d7c23118a31d7c37842319b5e31448358e55218e198c89c875f1be208c289ccc511b5e41ac72a8e152415431e84d8daea0d736bc835866321370a7425092f6a0d736bc547866f0ce2482c2e989e318a208a439585cb25e239ac48dc29702da090c4cf891b12be0c5c9cc8a15257e23944748f9b19fa1e1c1678f709c2b48349414e0994e2198c5374dff9a9e2c226d7cc510452197c6d78751159e0bcc70a906b21362a1c5368a5f1426112c77f90c7100a37444e28e091dfe2a1454381c5207a3d2c6ff8c6f13c1431e70a909b18a236bc3a8906b14be08a4536844b038a44e481e90c6a273385484d906b1c122a1a84dd06b16da19848e4506b98a2197c6d78f918ea24af2775ca2d145619845144e1598a2197c6d78751257a3852728ca41147228fc4eb8a3b146e473c7aa89f09c2b31446d7865f0ea24e84690852b00e610847c84e09a7163824249921a9c134ef452f4dff94f229ec3308a7c9b5f2a5454d91cb0b964bc42e98c51148e27ac5028d43146631869068e5098a3) (q (ReplayFast.packedGroup 6 0x37c44b946db92f6015c02c803b00b600e401e822318b2067414b82d3267a208c5e886db10ca169475346db8db6267c1698297267a208c3fe8d6d16891b6e1698297267a208c5e8805700b200ec02d8039007a088c62c86ff1122183497285d5130e16c470d8e5c8447016c02c8057007a00e401d8223116a30cc4bd87f313061b6c4d381c5104a06bc4d582d311224cf443b882302c2224a412c6db134e088c08589a30fe6260c4bd803b00b600f402c803900ae22d40ce8f19132e172c21590028db71fcc4bd8c330076016c01e80590072015c11188b5033a01f403c807f0db6268c2e0890d258e2094462816119fa1f8c36186c10362183432f817d0aee46ac2cd46db833a1b6c2e4848b259a263a36dc97b0076016c01e80590072015c11188b5033a21944c989ab02f21b6a3f9ca770fe5319e24f898694ef29dc5dfc9730942261a55fc497131529de1568987197a268c2e1897b186600ec02d803d00b200e402b8223116a072c4864993853e05b42dd91c5177e397236dc29f0076016c01e80590072015c74c886502da16ec36d490d80b6016402b803d007200ec4328edb177e3bba448c2d3052e3f4499e487780b6016402b803d0072183497285cb0ae11b6e36d86ec8adb1c048374223844626ac03e805b00b2015c01e803900fe00ec43b89a30ada219431085b70d8625ec43b89a3007600f402b805900b600e42b688650b6e22a45e88a771db515b64488877134615b411189ab121a01f403f8abf0ae2197c30686f913261afc5a8c8a716572dfc6bf4abf8ada24342b886f92556182a448c90d033a08ac7c9856d121a17f42b8487790ee24340ce8c671e0921de4868e3d253a2caa2b6c19d02f20674465856d121a38622b6c56d186e1814304869b1ff920962e089010db72d4472e4223833a2434111899707cf18f499d8c13119630da111c90d07ce269c36d898304460a5c4bd4223921a0f9c4d386db1306088c4d185b70ab2067403e807f1d4e1f8c5e8882511524cf43618edf059a183432f91310e4e164c30188911df11b6e7ee90e1055a262c24b897287cf088c4d185b70ab206741498abf0dd9088e486819d035e269c2dd82230ec2260c152890d00fa01e437688c50fc606c4130c17d1e09088e34386370c0a180c36d86d910ee088c1f3826116e222aa486c90d186725ec53bc28512fd0a4e149897e921b067453b89a7006e261c2e789a3007600f402b805900b600e448688650b3a3a9c5e888a9186626ac0ce8493094212244c58973108a263a619c07d00fe18843614a77921a16740ce8a77157f23143f18ea694ef00ec01e805700b2016c01c890d1e1221924e7c3890b3611e487e847c921b172c3f9c987093e269a215d02921550dae821824484632a848eb8e7483df02548ee8a9e83d307a426e84db0f3507a6389870f05ae18ac3cd409586d602548e081e91232174c48689ce83d34c0c54691c1012a08c454d836b03d2029c2ce85d915422a0c52386210a8e07bc10a846119fe327432f8d7683df025454d836b238207a452384370bb22a0c2a380a7154218842ce82310bce0674495896f135e29dc7e3909d23e601ac6bd8c1b09ca233c336866b06be0d644538829189a026c18b84a1199d026e0f7934b048a1fc441e879f076e036428484b4812b025452c8efb245102561b58da1035e438c04a8a0501360854970409b86d6273c50e81af1542368451982d30532051404a8a95228e1acc0ce892b12de26bc53b8fc71dd63b846c08827178e026c46c88db05ea0bdc3c383291866119c123831906ae1fc43f9879f15be10ac30e87c0812b0dac6d08a33035e2a842ed86b3033a24ac4b78abf14ee42747e38efb139e3b840a28a05012a0a641698c1f104e287446788db05ea1e1c5e383291866091c92287f10fea059c7a68e2d11613bee0d7836b1b42438a775c0931dc306bc7e3909d06d636845198aa1140a34b450e4abf86d636840d78abf199f438c4e74abf842a119406082151d2231e219bc7091b962cd498d85750c1a451c0b08cce8543259c4918abe810b3c9c0424263866e098c7bb807300de0a82683c6f708ca0a046c54a698ba241221a2c3430689216e683870e842b216c005836b042a2e3c0368a6909d62a6c5418919151a2a843108ee11262345c1ab8c8f0b3e151c861846b20053b86005885b1506085454d836b00da29a448c8a8d0b3e13ac550862121862e3c4548a47189e197c69ed24b200529a6005885b00da13a44e7848d14d234f4695490d83d243ba10ac06d00160dac42d90c3042a429421e42158016216c5418a8d148e168c005836b10b6430c0d786b3033a3684519890d05020abc4e78a05042a18ec0f08c3795b6400a10acaa1150624ac4b78a95228e34c410a490d801630dc1b5485b921a216c72bc00b03723b841b5485b90b6002c4868eeb1df601d41188e5721853bee00591f89dd7002c77d485b80162434775800b06d6216c03a490d801647e4005836b0bb22434036885ba18613b442d490d80160dac2ec904112193f4e7f590f49df70dac8fc4eeb953e464c861935f17dd395e0ba8e569dd3115c0364ee18bb206e2758c1670ac5398674a852b0985196e2b78bef0cb5395e37c939a9cab127c1b24e29a5c61c82409c79b0f2e204c3c7902f05bd360684e8fc70e262a8267bc10700a9) (ReplayFast.packedGroup 6 0x7448589f513b6288c53385f5141924ce01c801d13e2291448189d7143e17d4504490d807200744fc8a111226289c4ef85f5150122ae4fd89e126ea2a2a014c0291c4a277a20ec60b083a4d0a448c89122d6065a448c60b083a2edc297442b8eb63a1c215474d9f6211f22b6ca7109b2294a298c6fd20c50d7601c801d09b2111437e86211de61c3c4678b5f105231d41ae84b288571d3487a40238b92303200ec01d12c9008687b9106803b00744a3401f89aa3eca00ec01d0912253a00ec8ab0046256c2b689470856255c010801d003e24fc49d8531126e0a142de816d195115b621589570046256c010801d003e15b40d7875f12c6250c4a385b51156246449f8937051631fc5d3827a8adb10ac4b5802312b6007c2b689630eae1d8c4b7894312761bf44488953121a24dc21e893f1302133c68a490d8eae25bc3b189430856255c011895b12761bf42e79179176a22d6343930691231bf400f8507139a24fa2b6c02312b61acc2b689371122254c4a3896b0046256c2e9842b12ae188435985b51af6266c01e8e389123002c57087688adb25ac2b68943112224cc48688b512a5243649f842b12ae16dc3108d7f11aa2f4449d82851dc522d6011895b128e1acc24984bb1295202e4ac84608adb10ac4ab85b712d61884359831704861da400589531afe235c67e8c4d128d10ae011895b168e15b44b5842b12a624fc00f87510ebe25bc4a187050a0e273449d456d8856254c2b68281127648e44028b7f175e202c4a182ad1155202e3808c1f244e422c2678e79129510ae011895b0b96002c4b7893b00da400c486842a8adb008c0e5895a8047259445a80230b3a1bc2011c56d129e259445a85790042008c405854f0a8e257c4ab881912ce162c32f887712de19a469b896290ef1d1c3a2919b248d202e89b888b101621dc4b288b50de9259e49d888b1016259445a893f24720a041428d65126d22d645a896592ce127c4a348b5804222d44ab896512de24ec4b98963067e34bc4b5888b0ebe202c4bb894292e724ec4b288b512ae1d8c4a1896f0042008c4b98bc11116202c4bbccb3127d25ce2d1894692cb22d44ab80210046002c3a8875712a625ac4b1859f23e623546478bc0916b008400e88b5126e24ec4b2896f00161d443ab875912a625ac4b189430e0213542d582971996307a4b2c8b5126e15b44a785790042008c4b9896b0dfa25943b189630cd216ac2c58b0111ca1cc4280850712a601d423c91a3128e263426784ed21864d5c785895e92cb24ec49b85790042008c4a1829712ca258c2ea8977174a257c40c8e9f168a0e6646583990c1125de49b893b12860a5c445880b24712596010801d004619a42d5896492e724ec45a89370042007401181af0ebe258c4a186690b560a5c4b2c58b162a31fa486cb8512d61bf42ec801f0dee4ec4140893f2472250c68a880505a6133c5d78d06916b17640d188ab92662246250894690ef0a0491c46ff80721c0426a8d7f0e2612c425981f707b203b4317456d8912251a06ec1e1200603741df805480fb1d84618407b94e206bc5394079a516299a02dc847076d015e9ce8d1a807b246402b85d3007a123402cc4a1146d015e2e9803d137e12244dd403d8d324c1a01dd247222500e601c898f0912261a01ccc67134e01e44bb8039055e25cc01d89ab014e2afa01dc07912ee319c4d3803912f60abc4b9828100f6260c16986ff104620843fe8b7f04da3074049898b08ca133c3898f590ad900e603d8c67134e01e44bb807d00b6016402b803d007200ec43b86f7014e16742ec85db135643444c3886513461cac310906f16a2313243bc98b0926261a03dcc67134e01e44bb82ab00f61e0c4d7407b90ee26ac03c897718ce269c155807b1b42268a03dcc67134e015c02c803b00b600e401e807b18b201e44bb833f169e265a43bcc67134e48345df407b98ce269c03c897700f62b844c1407b90ee22444d586fd00f225dc63389a70ba601ec4bf897b05f20a0c37f82d31046209c3fe84cf09be341c4c5489180f225dc63389a71f3a21dc03c897718ce269c03e807b05020abc1558973130625fc17c83271046324c579898f014e357243bc07912ee319c4d385d3135e21dc59889aa90ef21dc4c1906f0e021354448828112f63ebc37f489198ce269c03c8f9d12ed21de4d78c67134e01e45c58976904b0b9c45547f38b4e19845ad47dd8cd22d8c55a42938e061cd2111c611131101fe2d786ec80f301fc4d3805700b200ec02d8039007a088c62c85af00f20a4c376407992f623143f1805700b200ec02d8039007a088c62c807f134e16bc03c407f930e01fc249898a80ff25ec5df805700b200ec02d8039007a088c62c807f135606bc4d185ab00fa48344c1897f0a3225944d78ce3132d1b6e3a88fe680ff25ec36d89a300ae016401d805b007200f41118c590b5601f403f89870fba22a446a86c1021619a44d7906f0e0213542448c1f131e149c4c147dd8db6268c02b80590076016c01c803d044631642d58bd100f11bfe169933c8db71b6c37f898280f325fc02b80590076016c01c803d0446316403e8079050a2c4237fc05700b200ec02d8039007a088c62c897f030e25ec142876300fa01e44c385b103621f7459f8ad304f602ac37f898f08fa1bc41bc85d51782219237fc7630922))) (q (ReplayFast.packedGroup 6 0x1c94391830b029d04c60ff8130829f28043aa8573001629cc548870707f22a5c0a78a7f171a13d452a84451512286467c8d08829f2a4454b8a890cc2153c30685590b3e353c32c820510da28643a5814f0552279c5bd8cb08e973ce4727874a8263002c6c6813101c934463aa87250e46371c18590110bfa1d1a684c49713ce0aa44e54cff857a436c810900280d301a487a4cf7915222946478b5f199931de63b8d1099ab0fd47788d2a999f061c5788b9905e6371404a4ccb93f627f477f928724dd32f6068810b045d32b62ea9362995320f43c94ca38cbe19a4567809496072c0c8c74c9583c2351a648cf510a5d31fe99c8a1698e3050c09f831898d732dc5854c43830e0b8a619c0730d2a4e225f7c0531fdd2bde70c836d15ee065a5bac69b0c152bde039806f15ed2d6687b847c96671c649358ac896431c9c1068d46825304a4531492580e6065c90348fd877a400a327c33d2005192e93d89f489f714ac63590f4882310442db88fc882327942d28a86877b0e246fe4315815609fa171cb97192a2e62109c04f0c960804599410d814604320d3c54f0e0619a40d388e51f3e410c10d8c3324dd069e3348cfd16021af41098c488273042c20840cf82d20b646a440a585c6400c07180a50e1213ac1148e95098e44841de81a7124a436c3278726814b0b8c052813901c601bc00584fb16b22c84280812d026e2dd44708b7f062a03368a384cf16ba46a4149845f019a033c157803696eb002c04a9147251a482487591611dca065c2e78b74964301bc07182e309f62d6400580a5027201c426384cd1d7a133c59082930016451c5ae88cf16be0254233809317de33644a38bf70f092fbe0058095241243ac21e8f4e85270254549915b140646a44a28a3114362a04149828311c6119c3fe809304de438c20c4b59a2d22d6227dc2e301c601bc8c591691d7a01bc8b4847885c7400c27d83c91d2a430c0f083db04163d42052c0e317de0294171814b1a112bb654889fd05122852171c30901c6029426384e91b1a2bb40fc8bef00e2133459082e302760cc468486b18192119a052cbef01c60c5428f8bef025a0c24071806f027213ac86184e905c636340ff81f925220cc4052819705560ddc48e46ad8c3229da052c12d0662002c28f806f014a462c88087630d590296038800b0d620294156876305562aa49b691a8814b002c3b281b9014a1b725f7c3092006038c1e48e952146430c0f08d8c96bb069438749a5953e2a0c5ae8a8c88234abc54842b3953a310c53f4139a00604e437c81fb95b610447ed413986da04e415980e303f6249457641fb97de49840fd492580de430c0f28e9508d23d441de8cf68273038c037813921862bb474a935f08d201a41de83c900aa07940838f5082734d7c071813917de17640fdc2510aee082c88b41398016025407182f302720c246a684c717de133c27585cb0baa176492181fb038a0f34648892511c6233c647918d1eb22692159c2b318cf4d7c23342b381c60c2409c84c715da117c5f78c6724c200dc159813498cf038c26384ed002d1c6e1748c6702ee4984968871b26d6436a633d2d10e364e6a62ec61f0c3a1e4a622ca65228a140c0058a7298674a8445344b9897212d44bb84d70f2d30766ef89e725e62862203d0b31009016e42a8b7f162e336c3878713096612c4314862701da0d1c203804700b51fee3fd8a368ef30d343bc87be903b0b4440e4c1993ea112c4fb41fd9c2217640fe4be39ad2293a5f0c2831312324c4cb4bc18ede1e4a5dfc9bd1492124451a4bb794fa06bc5404bb58f3e1e4a455c8ab14f11f863f0837f13661244912854f138d26ce24889b28f0b242c53386f313e914464f0833f13bd07a651e8a5f0922271204dcaa90a221e145384039807207a200ec01d0072026a150c039054118be01c862e974f00e46f448138072204a5c5c01d007246425b1c01d00723bf25adc01d26452d4600e8039212d2c5600e80391f410c6601c801d06312c4601c801d2025061600e818495ff00e400e8f7095e7007401c8be295bf00e400e92008a2f00e400e8516957f00e400e8c7087ff007401c83fe92ab00e400e8954837f007401c81be833f00e40cf432b80720caa55ec0391be90dee00e803906f51bce00e80390de517d600e80390be929de01c8f848b1300e400e8588938700e487c46ab80721aaa4d7c01d188926ae00e8df8934f00e46c949a3807238aa4cfc039270d265e00e80391f89264e00e803920290b7601c82dc931f00e46c8498d803a476a427c01d0072213a4c5c039003a30624c4c039003a3a2a4c3c01d1e99260e00e80391f1d260601c90ca92ff007401c8f7a92f700e485d4977803a38b24b9c01d1e5525be01c801d195925ae00e803919a9259e00e8e3492cb0074733423b803a08ea4b1c01d18b9257e00e8dd492b7007401c8dec8ef700743bd4007803a001a3bcc01d0ef11dce00e87728eef00743bb476f803a1dba4abc01d00722af23d1c01d00721e8a3cfc039003a1e7a3d4c01d00721ea23ccc01d00721e62030c01d007201823bec0390ef91e6e01c879a808f00e4023479780721e5a4a9c03915bd1e4e01c8792929f00e46514795807200743ca494b80722bfa4a3d24d1445250e6da8a850b5228fa49fc8e3191e12448e889c2927716c45f049378072) (q (ReplayFast.packedGroup 6 0x29c2320c9f7082e042c53781c514e2009c535862100f61c240bc852113ba3bbc630887915ea1d6459188d71ab236ac6828b5d03aa0c2c1668df1099e3a8416544178a4227740138a6b035e29d44fb880b144a105c0e28f0322f1105e29089dd13ee202c5128297004e29ac0b681af14ea01ec3ab868917f634fc9988417141e43ec03385cf0ff229b45698cce82f3009c29089dd14d616f451c40fd82da0a1413588bb175e18b40c2407b812a14844ee802714d61bac9738a4b01fa071484e90e100f628940bc8a6d250a283a0bcc1af038a3f9c8708521004e19046a387190e3a05e228bc4e109c62ed207ec51701fa29c4405c76316f5145e04a86eb01fa01ec53a89f7144a009c535852113ba243c5078ddb157d089e16988930a2d03f629089dd004e29ac07e8a75044e28943a5cd0313ed089e07e8a7525ce292c51c822720061d2c25089c08e9702540138a6b14ea0cfc5368a390a424c2c2448a5b0c8b0e244e784790b222242132c66f12ad089e0138a6b0c42148492f86b313ba29bc5de854909ca229a07ec227141e148404a89dd144a0a2c07e802714d60be48538a6f04861acc9738a4b0e96351c322880b06420b340bcc1e11fd609940bc8b2090170be440f8b5f16d21cca3a5c521012a2774512828b05f24b9c525874b103e2d7c5fb873514b6140423091ab08f11d2e512852113ba02540138a6b214e29bc12192e714963b0c19089c1059a49ac2ee46418dd601ec013852124be283c4ee8a6b121e1b9411389f7144a376c0b6828504863e6c16682cf0e4e18342b0887911022eac5af8ad30f0e229c5e58f6915fd148651c86410e9627040d185db14e224645368a39004e29ac290809509120cfc52d80a714e914863a589c10346176c538802714d6246453685470b3a28e47a58521099e1d4453a86211016313c64d88a890171d2c4e081a30bb6009c7a587510a42133c32f880b0215196667384608ad348c453a45218a423d2c436452193ee14840d785db0ec61d5c53a8a25012a0b4c7ac88db0f0e068c4e08ddb15c514869738a4b0a4229d405385688a431484536891910d91486538802714d618844fb92e714960cfc04a8759144a20d446a88d7126233f468b8357147229c40138a6b0b3e18843848d45189e29bc32f846112722fbc986849b87d6180a178c93509f9089e375875f044d07f617f8edc804f009c32c41bf86a6126a013c1fd004e28943af87590ec606fc2b482f107cf172c8018b6706da1484084846685e307f40138a250ec61d7c3ac8a75037e172c2b48a6d0bb227742ce8a39012a29bc67b8bbc837f009c512809da7624d8a013c9f70cb221b401381fd013a02543a886e514ea0b4c3ab8a71062e32d44ee8243052e4d8c2ce85cb0dde29b451c8037141e08bc0c3865f11860bcc0df874f025a3b620dfd12901a6024c0558b7d2115009e04e809503fa1d443ab874b1382283c53a8a71050632d44ee8243037e34b404982d3183e236c3c38329027a196465a846720b200dc1b68027209506fe1698b170a7e3f3c1698bff0e25027618b890f0e560bc484e8a75013a27741f38a711bb606fc4fb8a0f0a333e9c1ff873302fa197c82a43e78a320f9a2c4c28b141d146618b82f114ea243c32f866914da172c2ca89f702fa283c6ed83fe87cf02744ee82f114ea1cac84e831713ee283c6ed929e81fb03f450741bf85e202744ee8a7514da27dc18b890f141e376c0c383fe813b27dc65a81bf05e229d4487809d0de6283a0dfccb505e229d4395909d13ee2704507828d062e376c487858914b64d340df42f18dd601ec4fb82f1170a27741f3851914d90f9e1788b8525d50bc60d7887714da172c178865f0216373431e8c5085e3296c178887714da172c3958ddd0dd601ec4ee83e7038a1cc44728cfd1f7a28e243bc9f70dd601ec43b89dd0a331464507487794b60bc62468cb5138107f63758b7b144a021404a8a0f05f232bc5a38a6d171201ec0fe88770cd22e14399893d05e227da5c4cb89010a02545bd8a2514ea42745a38a6d141e32bc4e082f90cd21ccc98989f6995f32bc5a38a6c995f4d144ee8b7b144a021404a8a0f05f2243c0c3887714ea0ffc4fb48778af228944ee86eb00f606bc0fe85191fa902165a39141141e02145378a6d0a9e2dec5128a71021628e42d4822f13ba17643784085810a20642b488771cca31b6350910e810b172c0428c6c991b1d1c7918602977b29bc538810b0b8618446274085810a3cfa5c4cd3714e12dee6f8886d93821d2e2508a388cb328e4320c4931495126e1c29162890f170c3078e3e844f29cc0d7807b24622f4c79a80950c1a0fe47d582f3044e29bc7cf88e519fa28e43208c2117122772113cf3517a60b9c0d790e11b8e191427b8105044e0ab424d41fd941e29cc0e289f7144a0a0c03d890f0dca07f45358e291fce292c27b89dd24be05b41218487059a0b3c16887230c1a158443c888117562b4c3c388a7184e3da44af8d18890f0a0c3728c8d147107f660581fc84c70d5480141ff80e601bc295414f8eaa1c8c392814f20621d2c53281ff0cb22e3432984f5020a295443687430ae6098c1548487139521b6876852b0842445232cc755029e07fc818874b1a221c9439183f90cb208147278ea9195d07fe5dd81fe8e972ef485c81ffa30e1d220a7cd110eaa) (ReplayFast.packedGroup 6 0x291417882b88a071bd437882ab0bbd0bc61788f15146113ee34c939285e3291429e8a45229e0bc454585031526153c0858a45153216a48c0863b09f627a41178a1a8c772a4c2a7810b038a2a640058027124e2a048d086bb1152229c4578931191e1e8443a8867165a3b3c59d835703d61184267863b0a02491c2a2820f18e118ee58e84788a070bc48b285030c4b18944ac8c77197d1896005893908c2014c1f5930d0c06493c34f92471281140e178800b1032400c1b68b6717de2ba2178ca99148a46048c289190a0627a45408c03140610646a18a930d3225643128d190c1a3674230800b07d60bc2312ca99052e22a45e8931702fa4a6c8a7453d8926295a281c5cb0a0613ec57b93528a07172c23b44fb948a17640d182b889570e1c88a43e9953a2a4454b8a890a9e198459241ff83fe1d3a127c3f507d2130a094c1290c4a0cdc2808f3a82530cdc28081291e763772094c33702520aac2018da1171e176465a8035049e430c28092c11bc104a600580951bc6100c40981c5066e140441184ab1ece455c09487631be241442de8c2b15ea235c5ae84cf0eb912ae411800b19b20cdc2018095102614048aa8673030e12ac8ab900306da13ec156910c89f7002c04a85010806204c41191550ce633640c384ab028e455a255c54f0dae16947924403866e14041878ddd012a100c37c8ce08807455c3958ddd0a0201b487281e10806455419f863b22a1100e80183c916ea1b8c4a8412982520cfc8aa86210e5637742808813087a208c6f18eef10f22bd459188d726e6494c68d433788060cdc2818026880712ac4a38403104613ec19b8ddd0eae04a412180270e021c247d287cd0cbe1a648978de305a60a5c60f88d711b633f43c386c10a7a0ca23e6c709066e3e946ee84fb0eae04a42018823004e1c044a385010e9e0bcc3f78de28aaf1fa44ab44ab89f60cdc6ee875702520cdc01384d5102618444a384031046090c27d83371bba1d5c0858cdb11ae33f435f853d1bc6090c14b937a88070cdc0138503066e009c38089470e123e942018de3183e23543fe806719b1100e19b8ddd0956100c4ca85d902c2155c40984fb0eae009c53188350e02251c3e68f911bc51f3646b8cfd0e2b351451b4557903215c2201c4ab106a0cdc013870109f637743ab89470a8e2db46f186210b3e2b1416988d511ae43cc4988cfd0d522d4c20181670a121e8c4bb8848895713ec19b8ddd19b200f440987570216174c2bc819d004e1c044a38b6d1bc618441698f9111aa235c3fe8c93112e0a0c033908b173a12ac61a85ef0be6408c2aa855703d609ec0b980890ede1f32255c161102613ec19b8ddd0eae042c01389470e120ec425583b30e2a15242ab89950aea15c49d183f700aa079c0b987cd0ede02244b7450b8132027c5e04337928e13ec384800b0ed20254036886d19b2142c8aa85cf1bc621dc0d18337087921de6f184fb0e121da42e78095128e208c9ae828305a60be437e9157034a2afc0078f948a17002c04a894719b20be427d87090ed201b443688130a0219cc4d088e10dae455c2ea8cd9128e378c2858fa70dee0abc411486d8a0218ea291c5232005142e66c894705f2142c6f19313137d20d62858a5e9047142c4ed44fb89f61bc2409ca610a17142c28180950016009a27dc50109f6377404a850b102604a4411860d0c2233845304823825202542858ddd0e12140441a9075099e21b452f8aa90cd2208a436c5d3126d20d66ee8129012a142c48d8823171e4c52411c129012a1bf4285859d0bb241846f1481389f602542858ddd0a02173c2ed85d500ea297431d8f8089f7002c01385030a021d243a283130cbe13ec34a869f025229843088a370b3a35ea31dd0e50c763382405c8cd189e275a3fcc43714791d2e8708c15125219048c5470b86de11821c7d093071e108c30146419bde096459986411a8e13cc275871d083f07841ed841f21260f1464884788c8337bc599825921c244fa2b4c3851ac5150627a8bc8882f0a7c20b419b83363d5c34686048a5718847a2452194ce29745318aa923e649d220bc5bb02da23ba097c127025e034a0ccc7070cc22bbc8e386bd033226420bccf310a55009e0138a6b0a42277420b8a710ad228940bc8a6f02163c644fb417980f6150453a87511fce27dc2a08a7500f61d443208b0901ce1c8c3068a4b082e29c429089dd0ad228941218179004e29ac487816d052e1c2c1678a0f0e9624c45e887fd1362396c7bf88128e97150453a807b0ea219045848569144a009c5358179082e29c429089dd04861c8c306816d052e1c2c50782cf01ce243c41188a9184e31ec68c895f0cda2f345364641882e29c429089dd0ad22894121807b0a8229d43a88179004e29ac16686410c1a27dc0b682970e17224c41188a9197119064fb802714d601ec2a08a750ea2383c5898d9d14da151c166841714e215a451281790a4227740b68a0f052e090c4a48f4305e6328a2b4c07b0a8215a22c4cdff0e451506320807b0a82105c538852113ba009c53589f727261a64536896b141d15063fc882302f214844ee8a25082e29c40138a6b0c421fe44548d190486202c2a0874b0e161624194480b944a105c538802714d6188446a883513ed1fe6512802714d614844ee8f1f13ed1d2e29089dd004e29ac51284170e96)))) (q (q (ReplayFast.packedGroup 6 0x34b404c87730f1a124c4eb8033190107fe09a93b30026002c01381350e7e11b40ff83610a7a1d642958701088a137c53c89131422289c2f682831a5a125c46a88cf11b60264649884910521e1c2a885530ee61ddc3de883509660d7408982f7221120d63d985050a12255c05b8f0e8a7b0d84009800b004e1a9441a853d1e963e6229ec7010a8e14f446a91f3260920d6352873f06c2004c00580270e0211142958a1113be29f467c8a7b1027399463692bc8a57004c0058027088a137c91b85470e0214aa352c13527650d86009855d0e7d080e69f836083ff1cfc09a80130016009c81689f924fa1c0422284df0a55070e3ac92fe826b04d449641b799fa202a09ac135002606dc17880d0836f1acc09a80130016009c380844509be080c3ac81b70b96174c4098e310d3235e44368501119e20a42588493075a389c5a041b7802604d400581b7007a1a646bc8595038625e4923822b0839070e0ff8196836f068c359810b0026080c3ac800b004e1c0422b86a50e7e1bdc0db81c28d4b004c352873f0076004a39fc4571b45080e09a801308ae4bbc6d14151855a0ce419a82031eed04d609a81a3026a004c41a873f02a1070e5f481a51af62d020a8d1110b2904d600988350eae03443a087590016009c38084df0e12172c2e986ef006e04d44098bed21ea21dc0e181510076413a43bcd9d078a400a436c4df0bd9204e2e985cb02162d745ea859d0b96204a41ac01308ae4bfc6d14813834a202a035ca2d144e01ac51445ed8e0235fc3898c1f1d0a46c21b3c6111af508ce69489ba82cb141c5af88290e6a48cc61184b302362bca009c457106a08cc38484570026172c40981651ab9004e26f80950bda23845bf8d1b0e12115c4418507088a215425883d90e2607dc25980ed0466156443680130682011c419836690db204c2f688e3191e217447080950a0e111425482330e12115c44184df08ba124c6ae800f196a282451e8a4113ae47a4334805b1cfd204e119809509be115c38485d50926357465a930b126517b604a85070e12115c44185ed0e62115c2498d5d104628f46f886690ec629022f6c233012a115c2e584931aba4c2c411436789260d9a1aec08b19d508ce77480270466111438484571106391404a85070e12115c44187310cbe111426f835d0bda21ac46a84b120ee346a2f6c70908ae220c86a8445092638321aec49323bd08ce04a8ee9004e141c22288130e12115c44184df0af20d74359823311aa233c5af882909620eb443681a5242636ec5fc897f0bda2122436c7630b9e36843438e3d1e0a180c31c8dfb1802065a119c7630b9e346c5ae860d1b4208cc782435d812a141c22b93050926240c51d835d1aba275c1568f9c90cf042c65d8b5c9027115c409883580da4b9a409c813012a124c411ca09172e287a409c70908ae220c26f88e116fe1c4c2498a1f05a627c23e6c2610a891d7605e813a8daf27b460f8a068d2f3cdc7e0405980b226fa2c8c5cb205514f62228848880f4924919895680f301e452242b98ce2060c61e407980f214f2149ccd5221909865d9879f240502761b2856280f301e436240818a8e350464b407994360204540807912322a2c2a382b90346176c9bc8a991e961674522819d124e1da48c08317013a01ec84e89c911c62394647884919fa39646ba89771f7607cc3fa8244813b01e40d185db148a2464040859d05722a2c8b28a810a8e4de454c8b8f19de02745e1837908f247ec47c924f0c1a313c45482631262327204eca8b0a8e2a642ce8885191e2eac4548c9d189e183488d900280f327a40408a8105722a8450d80791516061c04e8df10ec62a6469788852166280a04ec079146227a450d8a8b030e0ae455080811502280c65990a1148901e650d8a0313d20a140408a81083202742ce8261175e388c135826f10de03d403c900284c30ae45508261013a173c52286eb11c2453c25d909d1fd21cc432f81391ad64a6c1c4889108f1098650d8a0313d20a1404e85cf15320204540841905722a844938a31128a45741218f9b20060b3c16880790fbe208445388e1262e05f40c189cf14ce3dcc57f40798b9e2a642ce808115020ae4550892717562ebc42a8e2304de1b94373809308ca119c26783571242390c2c8860d0656273c065898700f601e40efc08b0965027650d89e901022a0415c930b0dee25141408a03013a299c0ef84771515027650d86f71406020414082b9261625144f48a81013a2a2c0efc40715e1027637b82b91542286c04086f126160a0404e8a9913d228c44a281df14ea4cfc236826105263c1c80142619e0a37247f5819683bf310c82b82e315160984437409d85721acc3b44081a2ca020434b92ea81031a5c4f4809d0baa291415c8aa1151616c436286f70df6280c1408a311436021c6218a9314ea18d48f58081267e33bc0ef90f48d2f027457386c482cb1bdc7038b46813b291429e8697013a172c15c8a99148a1a5c9d889e90b86400c1b6910d055a0f9c0b281471fd10f9e801836d0b960f9c37c911a8d2f2a6452282b9154228c43b486f1168e16742ec8a8b26f227a47de88a519ee2d7c54989c920061be4065911a8d2b167c2a387810f962b5c44288a7112e18ee6ba8198857329148a782b90eae18ec34a8697221d18ee15c875725790bc63ab8b868573) (q (ReplayFast.packedGroup 6 0x8ae90a83ce83cb08ac0f242b58d0e1b72149c755207908ce2eb935f1d3d089e29884d50dad072e9af8afc822b136c45d40858526196203dc3590abd00b66918085005a1bbc4f68115140e2dac78a876300f617647ce897480f7072c016807b0b9628444f68115140e28244e980850ec6285c50a810b090d072e04289ed022a281c3b1802d080e01ec50488ef1e2a35ac25d864480f7101c4f68115140e02143b18f15005a1bbc5b589751412122450683e7010a00b437789ed022a281c78a876316d625d45048a17143a286c2ce8a15028e478403d4115862e00b420381150bb2176c5088a17141216d450d80a711dd045618b8085005a1bbc20382270baa072c50b8a13022a1d4450e8669267222945af9037004e0ad41c84115942e282421b8f2913a60c5c47d8a1b0ed214c4169800b141e135460f88d711b633f43c38c7f047e379c90e81150c4e050c4a942279e52274c18b802d010a101c47d8a11046605b450d853122f2107c306862d0c56374c50b87570b9e28741138a12805b101c01686f68467274c04281af142208cc50b82430ea216dc50e8407141200dc2ef8437058221145078a0d161e197c8988d47179d02160428a08883f14c46814233942e28540858f18810b101c6f889ed1e96274c50386f1010a286c0d78a170466172c5088d431fce2852119c1af207a177a042c40713da3d2c4e98df1140e1bc4384841f142608cc2ea8a1719a22854042872b09120f9c50640858baa285c29889d3140e287472b808509aa307c3f788d705e633f462b8c7e8467107c3788f4b0bbe08cc50e820311dd08ce50884070de227b46f88a071e96274c29891790c5618b4306841f0bbe36e40b68a130dea0a0447d8227844e283411987c5004d08ce26a8232883f14c44f68f4b13a637c450386f10b9e1dc42e58d031421101e9098a0a805b0ab4378802d080e002c3b48869055e32b2203c2af13a627b41568a07005a286c2988407142e340c9b18a10805b1bc420f87750059107e27586fa805b1bc40d786eb13da0ab450382af13a62cc450e8a11119a2ccc20f86f10e3a0b3415789d313da05b45988a1d055a0a04232809304d2224c3ff88e315ea1f8c016441f9662287437589ed055a281c15789d3035e284446685950e4e13cc6a38b31083d233650b8a1502723c623baca0f166228743828775080e285c15682af0dd6304c09c9339114a2d7c7b3920890d3233450846fb84522ccc69a4595941a1224504402d940e06bc50b8243141e1cac81b819d0e0a16dc7779317036628540be802d108a165432f8c16880f06bc50d8ae713a6283c29886fb0dee347c5038281143a27b43ba84d50dae233c5af8869080e05b4508440782c605840d78a1b140e23ec5a28a1505a60cbc33c8406919b06bc50d86fb140e1bdc4f682d305022b9c4e9853102da233450784d5178d23360d78a1b026a282c68f8a1d0dee0a0437d8a0713da0b4c57389d302da3fec315862d0c1a15647a9853111f63d245098227141a1f1661b81e303c245a487245b58ab2282409a8a0b0e121acc31085b50f8a25d40058a0f1af6042c24484a1141a18944db47c59412281c46687c491df122450648cd8a6224648cb4745840618dc3448c8d0e89230e4ee800b13d522ee380886b11aa467a457cb4312ed1ad64648787117a2b4c17b81130645045635a8b5106420454194400d801a00440d94891851e0be4441853317e1220e4748787110314fc1914543917e2ebc69c438f949e04d45458751052e3d2c176c5df16610a5e14b93b3149d0a5e6558ce3145227ec65a89e1052e2a1c0058a6d15161c0426a8c1f05a6235446b88db0ffa33f43c390730a8628f41768fbd091218340858a5f071e2bf243ec0610fed21de154887c880f3d6446788290dfa1cd417e923305a6101c3d187bb12ee12cc1ae93be90db025437e870900d60b4c09a90d1050201d443685010252369c23c486d826a01ac16980950dfa01d443688e311c21ff45bf8f59099e362c232486d80d6025437e8bf11a451f1625089b680eb01d44de8a0b275e314a3a1c4e1236d19b624689b880d7287c035866d09121574511466d8cda1b7c503473f910a238466646df9452025437e89d500d61acc09a8a21195a289c07e82d9050a2d6a336ca1f00d6176c0d184a1137101ae51488ff0e1228b436f8a330016009c7cb87010e7e289c03591f30a8e18842cf8c1b02da235c4678cfd1052287c21b8d7b189a0d7c1ac8d450cda19ac00e473f8e7e288c2448a1e8e7f1b7c51987430e7d1e361408285169e27523a1c00b004e28b451481351442287c2d4838f1456266c1b3438f86de0db4005851d071e0d8a39fc1351442002c384846112722fbc8d946df945a1c2409a8a210e561bf467a8769143e122451186f10bb21b7c23084cf07ce416a36fc70919ea04d49af8a2084670b4c37e87091eb224345bf82330f8a274a352ce790de514f617c83fe858f4854163452b811209e21b0c605202e1b7a119c2f90506398a0ffc10b15aa2d720a8c759061e20646468ea90e86052c0a84135967a1cfc00986a5026a3c542938361092e08ca09ac73f0026157435281ff026a004c0058027125a03040688cb523d2484c2958283050a2752295c70109be14ac60f8e308a571c0422288d517a21ff44248b490aa2154c718870109be) (ReplayFast.packedGroup 6 0x188468b87f8825b47cc2f68a2681a7034c37a86f701aa1b2c01b85d322c5034e04a82ad055e24cc24489368193026c06480d3200624d41a8834f1a56493c23e8479267e375c05c84250a5d034e80180c9084e015485486250136197c1b483bf08c2098c2b48ae9249e428c00b84cf1a8e0de41c490f5004e01e405c870108f614048ff812d012a1bec3988ae711c600dc5f38c8f01a60ab44868bc31155189680183bf2575109e064842708c2166e78e9002884f04ac06483c505d20784029900315b613f21e2c1e10596400c1ed8adb06a61d32064c09b025600b41c385fd0bf6439c80182cb058a01545648dc91e5a081403c80c9099e0f1413184670712024c748862517de02540e884bd0dfa11ec53786b122b10f161a78479097a2fba064c46108ca0d3c748847d08f2032406391ff26121bd2162c04f202247f204dc12b058a07840f18313004e400c15e809b029218341c38055126a0db41a7847d08f2375c6958137012a028c23283c5099e351c1ab807912b22b9c6bf8255115623544868be70a8e46d21c3c3f9241d026e162900303c2026c0a4c603156e0efc49a805481370b14164900302560c4c0f1809b21ea05241a78387159e2504564852908d22574081875c870f400c0a4834f058a0c4c24d4149858a078c04d90f50bfe183432c82c9057a400c095831303c237f41aa836900aa0e1c03c89590292133c08481050806109c05e8e9b02761d5c2944427805a2b9c0cb80370b36412c06a813705021d3c04a90390dbe23d20a4c42702920432213c0bd1d3611943ab81030a5204ea1c3d003058a17fc0f0835506d201540f1809b21ea0b240958313159e2504294895d017a04ec08184648137026c306865920060b140f0812b005a109c1a78421070e11a43a784cf1a8e025403c8403207229c2213c2c50bfe400c09583131bfa0d541b486430e12256421387570e8d109e29484270daa1b44378464380f206bc567852923e9026e16285ff200604ac189809b035e2b3c4a086430a521b4c8fa409b858a17fc3068659200604ac189802d00f2234c4908d8504c61d3c1c380951032026c5fe81d091a7362408480a30da63a6c3ab86d50a52109a369c34f08c1196616282bd200604ac18981e1078b438424d836912422adc1e280550ec6119408286f10da6440224dc46112720fe424d43c5a1c20da44908ab700aa1d8c7fa86d30de10c4e0f181e1014a430c87a82c91e610b16162936120050b16162900314e6182a162c12b20220b143028ac909f90b161fc83eb0c0d04ae162812a856f27bc4f88fbd13a104ae32c8a6d20060b0c0958d4d11a6182c1a983c508f24bf4297412ba0060b0c15b8a6d0cb2009c179802d062606bc7f386db1bba2db404a921f0e0a1cd447088e511d2215467e8787025629d426787191a8e466c302860926de43d432f86af075a0d4c0878b35096212d422584531832242c52e8a2305060b8c40e817d01b616643dc859d0ba60cac4054a758db60254382873511ca33f44718c930bba1c9c746860d021a4ca4539860b0cbe35cc3fd4a7386a21182095c12b1db10c4e1618a6d0cb2009c03c870114e6182c304865f11a618341898095182e2cac4704a73a00619641df8351127129c603589ee94df34b40354a6da0060c2c04a90e100f2191432c8027078a0b0c30586090cbe18345fc48d3997e3ea232cca6d0c8a4edc1e390c3099a19644694a6d814a002c7d48c791a7a430a535c7b90f25296e03c81af08222edc53c85ab13bd1cfe2d2873e9473025438284d50a0e219a39fc4e50e7d28963348993a46e294a403c80703311fbe489859f16a50c8e09f82fd064509a6007801104d106de0db88e48e37140486b87ef0766141c013871b18fa08a238dc5010e361c9c85e84c68fdf1fbc3a88a2e847b264c1418329047a0b3c5da43b3812a2a7a14dc3b3075e2f0212dc29b1a49083612d820c8be71f9c41e81d91f0617ca507c66726e127de168826c8e171c9c38590da93bb254c83348838e66220c4be49c98c6a18143018413223127061f089a2937302444ad49b7831e056c0028c2c936302ac9314007800e1f0a4cdcd4725b926563a7865f0d7d261e3a990d292df15442c0876f0d7610d43c949419fce1c644a049518e4e250664a8604927b03dc58247458ea61d12496c8f90a1a255a48dc50f00ba1cc2487c16d043d23ee1858d7891f322fc45e8b7f16be1e5439848ef8ba24c1a466d031248d22ee3aa903117764e42364c76105ce0c2c7ef87471d52393c3648c3090d30c2c9bb8ce4908b0b9c3aa830b19ca1d1c5758ea884b3161c2c58551070504c660a82e704b21d541858bdb0e46351c27984f502610c367328e4d06191ffe0f982448fdf1d545a647c5886a3ab23bac36d15f51dc617f907888571d6c2158aa7248d10ae3ad903308551bee21292430a5d1b5e32f929a8cd710bc33586ba87ff0b4c90283fe8cb3109411a932e8aab01441b79070824716bc892854f17ae385c4d08d7102462bca204c7330436102206ec1e303c2037487a908d200510262f885f30aaa0f5c2048ca90769191618392b08bb7189c5da45d98c56254a2dbc56104cf099c38845b585ee255a298cfad0f45107e403827687cf201c0c84027804e0f9c53944078d7a3ae44d343e7893e28e21c8ca6b00162a0a160c13500f1))) (q (q (ReplayFast.packedGroup 6 0x188452940bd813601e409a8017007a0cb403681090a4e400c1c480bd08f201cc12a40c983c63fac95586e2807b005c04d8079026a032408c855d14a611b4510890700da009c3808b17005a1bac4f98c1f05a60a0c69688d511ae233c46c88db178e324c6478cfd105221d43c3803d149e43a4093812b05e6057428085050e9e1e8c4ab865f0fa220dc3dd835d02f605643738451115e252c6ba858d0b5211c20acc849096e05641a6877682f7324c14187010006114c044884904f6151c2be818720fe05ca0aec15d08a6077a0aec28302f605746aa8145086a10c411e415d82ba02820bdc14301d6151419484b308621adc35c86e708a2252c2c3415d8f561eb43cf886316a210c42538545063e3eea095ca2113e60a0c6df881d0a562b8c0509099016d049e08982f7104d00f60b0803d0d323b9c6748a4c8233026c03c8135002e2884483806d004e1c0458b802d0886100c52489f3183e0b4c1418d2d11aa233c5e38c93109220a46178159096612c4045877906b9032604d8079026a005c061ca2100da009c3808b17005a02549d78bf111c22dfc60f89f28137005c03680270212046404a87050186026c5e981af019204ac39384f7024e238c801815d1fd6040a0aec06d035e324c01380950e0a00b43758fd5057604de01380d71966111446893ac8257026c67f412789321cc47f5865f2006065c88241198ea2204a064c6eb0a02046406483b28233005c0368507004d040e0cb89ce81870424236809b17a6005c0368027005a133c08187271c520b3417590db0ea20f4404a870505f2030c399865f057a42ba061c10311d21e1c4718c930ffa0be426b84d1120e27cc6df82831f72030c136832312a61ecc75a410389a22882038c06d0886009c01686eb00e21cdc06bc70505062fc44e68fe51746238c47081ab02ba1ff442a84b30962023c08c834d0eee1ef41ae89f701b50326690875101ae1d2204dcac9013638a4080863d15ca06bc06485fd059608d406b81090206109456341038bf6400c00b81030d5d035e34f92fc819304248018ae5002e026c71484f71592040406991050191034e48491110595032600b809b1c5213dc31e81af1da102f6297847881372b24073863d0c1a06bc00b806d004e00b43a8875f012a1c1480180c9013601cc6d180d3070a14541808b1f0932238c47088e511d211f4649885519fa1e1c05580bd1b7d0326801801700da009c3a880950e0a00b43af8ac901ce18f4572860d035e197c2fd85fd01ae32440848103019211e428a83790e62238c47088e511d2323c42a8cfd0f0e264c05e8ed71499040e1c481028213005c6d1410382f60d5206bc425084644aa04dcac901ce18f430680170136078c87a810f2006034e3af8751035e01b46d180c907122c7a064c027012a141c0138705005a126447188e111ca23a44988c9310aa33f43c38993017a241c4f98a21149a293c14190e90b3e403c512895f0d7502f64c987fd1262009c3828445109240b49d980270e0a154c3f78547144e2cbc17c89cd05062e8c2598fb9011e15f44b7409b802e01b43a88ae5268632443058353225501c69b48a20802f400c038812b0592005c304835101364044747409b80e20b2400b860906a20efc1d681fb01ae118401380c90136197c26784fd0db602546ee8705096a212c3984017825601c4164801720222b241fc860d0192026c32f8079099e100c27e8cc10429005e230860d00e20afc064809b02560da41b680bd1592372402a820508ca024c00b80d302124c2c880812702060392084c07101ae032404d802d00f2100c3b4800b004e1a643808d7f119e20a426a84b314de3062069c01700f2032404d865f02561bc46f88f4b0bbe1a6c34e90f5014a100c06941039d5241d2069c079004e03940998d7f0e92233c04a8b5f22c102f603882c902560b12038c09b0256400c03885fd0596082c012846106d20154083846480e3400c03880bd08ce0da42cd8054817b04ac04d900303f6009c038833d0192197c0168093002e034c03c8403017a1c0408181e103c6180402a83d106d2098c2308ae906f2133c08486890d323c540688a6f13f227ec2cf8d0a8213108c1bc865f02124c2c6f886cb0b1e1aba084c095005a112c03c87010dd6458447188e119820cbc42f884910aa07dc8d88475096615340d580b301da2f02081c2cb0c122ce453940bd819227d409580d300f2026c01680271f4a02f438086991e2a29ba069cfe712ba1c746b78d46817b009c04a87050192377404d865f025600b403c8fa50f0a0cbc5118731059a4c2c6f888e105961b2c5bf81e101a247cc02a8a5d06d22ba2038c12b0136400c0648071020e04240518103059634d439380bd03c6180449a835706da034a096cb9904f63d1c51140d380f2009c09684d501a504b603c8403004e1c0432f80950a5204ec9a890f50d361cc40f48aa9127e3692038c12b0136400c03883510c02404423440718256026c3048313249e013c064893508ca319c1ab84cf1a8e041403880d3012a14a409d935121ea1a6c7208aa881a701e4013865f1b3a32fc34483d30dea1bc42ce85df05562db4213812d11a901c603c80270192026c32f80bf017a01c409b80d3061e36743448b6d084e2354096859d03462fa2213c701273a35fa096c931025a235c67e90911dea) (ReplayFast.packedGroup 6 0xf47b380bd004e00f40378057018602940168c63012a06bc03c85cf002e3b648018c071e0e02fc0948461099e03344869039126623544ea8a2b13de16f44988c2a818700f4052928f0b9e01bc3b180c30dc22cdc20a8c64818700f405285cf00de095c12e819721ea430c8ca8d82817b015c6898057017a173c0378d0c817b005c0e28057035e01e405e870f119e2d7c46a89310952173c037802d2616347c04a9399121a2e5c4ea89ef185616f449940bd80ae06bc26a807880af01bc00b81c50216015c0618229017a48c498c8be90912394205ec017018608a402b810b00de071404a8ddd0e62239467e802717d2394462780bc818701e402b8017021601bc0e28be90232002c01380c31ca10466037805700f204a400b86550216071404a88670e62133c47188e5126233f408c81271472009a093c06f007a029407e812708d2227c7488178824f3afc06589251cc103f67c4930a80af005c085806f01fa009c005822917d2049c3b480570dea2eac15888a710160342093c03d014a12ec05d8b5880af03f4013800b002e08a403c8095021601bc01e81c50ed2046437a86f1114e0ac438b8b7f01a21184267805681fb005c085806f01fa0c740e180791afe235446b893119fa04665f4880b1b6a27fc6d78a7c81fb005c07e8109947201e207ec02d012a005c085806f038a2fa470a85070e62238c47481b71262324c3c38a8f123e0a7451690b513fe29f44f28a4122e21a9c75790cd051a20741ac835f0f2e02b43bb40c39af602f64ff8a8f14c629f47aa89e4813727547e68a2a80e3141c5958e0480df2b8403785d308ed01be2e986f100e2174c01e801700de002c052843d0ed2372c4ce852280df246404d864b005a24640388079002e071401381a51afe02f40be88d510be0cdc2e980c3089616641bc806f08e9030e00b81c5123200b40388079004e06946bf88d50ffa2c345ce88db0f0e02f446c887519260cdc2e98fa514ba288c72989bf1aaa3d141698067213e36dc6128fc9024e05bc68f895f24b502f600b81c5005a01e401381a51afe2354586864b192609ec037c1a5004e13548e9806f144626fc0628e1c8137009c01e8919005a174c00b809b17221d5c1158095017a05f458687fb05c6122451140bda0aa380c3638cde813701c42e9803d1232005c6e58b350cb60fe42aa4071807a246458685d3002e071401681af0452029c08592f50ea2025460b88e3192604b40be80632306481c8ec8bde80c700b45868751012a005c0d7810b0452071460b88e31926192c09688e90f0e23843d087fd004e474c031806f889612344248549138d018e5ce8a6114c6288c4df8b2d26e60be47dc881d1f0e086418c403d807a04d403c806f007a04d403c81af00da005c031807125121d7c17386450b12172c4924071807a38c401e813500f206bc031802d012a005c085806d004e11140e286eb05f21ccc4728cfd1326134428380d7056d018e04a803d026a01e403680272502018c5c28ddd09a201c2031c03d026a01e49408017035e042c79985d3007a01b40168027088a1bac2688507092e035c0d189b4807b01b40138017038a00b44838a51007a28840318079035e042c52989f30506026c04a82f9275e2e5c17188e311c2239447487fd0f4233f43c38fb9103a02f40618a4d1b0e15249348b2d1fca0ebc0ad88af0f2d030e5c28da2817b294c0858a2113b23ef451a409b80c601e4037c31d1b45018e01e801714a201b4013806300de026c0858a530c2235ec51a409b8b9e1a3c61d875721124cc41e190fb1a4e1b8421081bb0b2d01be384803d0185018e03189d9146a128448c89bc80c727cc0ce803d1442005c52881c5005a018c30b8ee700ce1ff446a913280c700f451082d3005a0a2c2ce8709002e2944483806d038a1bac526806307662c5c60f8bc711ae236c0b08169035233f43c38571184e0ca4190860d02860bcc17a82f10216294c4af86be80c70be42fa8fa70a323e7c2b6403d865a276401e8a3500c6173c603806f0b7a026a037c03d0386018c0d7807900da2c5c04a93af0b9e27cc1968c07005a276400b8a51120e0714037809b86e22932037cff7185624c458a4063807a070c02dc095146a3ed419689d914a6170c00b810b14a201b401381c5275e4784398807911ca2f4c67e9320807b28d40368443065a276400b8a51038a27cc2c88a4d0a9216f46378beb14a637dc0d78078802f005c0368027005a026c03c81350e02241c01e8317065a2764037805b149a151c4f98ee7050a25ac5298ca7012a03f416d82d9030a2eac5bf8baf1c3e1e0473e926708a61e4c023876f10662af4250836480b701bc2bc809b00f204d400b803d065a018c05e809500b6197c334860514a607840bb8b44817b01bc2bc809b00f204d400b803d065a149c6538151177d016e04d8079026a005c01e832d00de234401689d9120e01b40138701275e1cc447188e1191e02f42ce85d50b16325c52986e700b502f604d8079026a005c01e832d00de15e4031856f073215c2037c09b00f204d400b803d065a01b40138a4f09f6025403785cb215602f432f8bf90c1a46ac59a40bd8b9634046e689092126182a037c017013601e409a8a4f149a00f419680bd00de065c6d1803d002e026c03c813500da009c29380952006441432f868717f2)) (q (ReplayFast.packedGroup 6 0x277c53c93a7234a442c0c3918f045e1d444a4888511161bd467c8163135a1f9415884530ede06c40608ed480c7005c01b8013007a071401680630016009c0388a7b14fa277c0378a7880e3005c0e2803d0026452402d80370822069427288a700c6002c0138057021600b426a8d7f11aa24c42af835708ce024c537908680c7005c00981a500b6015c01b803d229207140168095274e104413a405b80ae005c0858037002600f4016806300e204d403c82b10dea1d4402d407194a6293c4ec8a4d1442361c893406380da009c01b803d002e071401680d100c601e409a8a51149e01bc4ec406381a2015c00b810b006e004c4a68037007a005c0e2806d004e1114009870914b6034402b810b229200b402d8751071e162437a903b059a436c14083d100c62744734912713f1018e5bc87cb0dd223cc4f189df15ea2c0444b88011d26183c807826d1aea2bbc1a3850a80b701b40138445007a00dc009870914b6015c00b9149005a02549d385071fca38ea02bc0370026005c02b8229241a0b9c3af871f0b12353402d4057806e004c01e802d00f204d402b8a53149e2764526896b13e5015e01e801300ae025400b91a10caa01e40858037038a00b4031802700e2034498580fd0a22167406581d1099e430c14284671c42346c0f380930602235446b8f95126233f416d92b9047501c6052805ba00602ec23e834f2219015e009803d0eb2140a01bc037014e01e402b8013002e2e3c013810b00b6069422b803d005a35fc46a88d71262323c67e889713fa27e44fd89ff1a2e35142cf863a80c7005c084405780b600f40098037002e029c03c81a5229200b46d08ae70aba2c344fe92fb012a358402b8e211ff2009c26783ad1d42132a02dc037014e01e401e805b1b422b9c2ae886c80b700dc05380790026005c0d2810b171e009c02d82ab0f062fe404a405b8026005c5c78027021600dc0538079005a00f40d29149038a01ac6bf828305a6235c02b8f9519fa225c04990a908ce119427e810503ba0dcc0d18f4b055e03441a780d5128611e46eb81c1039217c439e87411fe500de01b832d1442004c036802700c6016c4f940638026005c01681af0aba01e404a81a5213d016e0168a4d007a293c51a85a3002e2944483806d004e45240e2810b14a63ed46c386bb1152229c4988c8f10921e844d6900f1e3635d4229864d0ef61fb4790403780da009c01e8017002645240e28445026a01e40d7810b006e2a3c3c088a71286124c8e74037807a4ecc09a8079006e1d44669403780da009c22288090129004e01b807100260cb45c282c0802700dc036803d002e004c0388063006e01b4013803d002e0714085805b088a04d403c92210e3e025417985070e76238478888b31931016e038803700da009c01e8017038a00b45288a4f13b2294c8c7888516fe01d403c922100b501d66be8a5280e301c4031803700da00f400b8075002706bc2ae8079012a004c9d78a51149e276451a88d10b62343a03ac06d004e00f400b81c5005a042c8f48f1100ea294c54789e5088a3de203ad1e90136111424b8c4080e3018c01b806d007a005c0e286eb170a01e409a8a51149e27cc51a8a2105a62c5c03a87130766235c2ae8cfd1a8a294a037cd7d19ae463a031c06300de01e49b380a880c7018c0288071015332d401b806d007a005c0e2802d035e483406880a9199200f40d791e901a2005c085806d004e071401686eb017a293c4fd90b109a20e3c45480951926141c09b40bd8b5602f4222809a817b02f47de8cf9147d02f60c385ab04860a2c4548bd1191e06c42c5839f24f102a60d780d1002e042c65a806d004e00f40e2802d0dd627544f189e122ce153c4588781114a23845cb83b30ea22cc4707859d0c1a3aaa031c06300e1026e527917d13b228841178a3480e301e4037ccb5026a00dc01e8a4f11a2276451a806f26163c542ea805a80df00f409a8a4f0b62005c8be8a5100da00b45108cbd0aba02549d78d0e80c732d401b8b8d00da2ba499582e909f21c9a01bc01720060db45b3893508ce024c5d48cb51c32175401b806f00c608a481e8b8d17a61d443778577012a01c40978d4d04a101c601e8017038a034480c802d01ca3a9412880ab05e60f344718c9304f209343c6406f80a60e1c5744063996a133c01e801700f213f40058095028e0ab401e8017038a00b45378fd480af00f404a8017038a00b402b917700d5015e97d8070807b015c3068063007a4d7c59a40638152015c306806f002e071401686eb034a01e40d7822917a61c9c391810b1cd2009c2678751012a141c39888e3126202f498c80630896034406b809a817b00f400b8057034a01e4054860d0e4e13cc27a872317a601bc05e846701861bbc66a80371e81030e2338373069e42aa05ec03d0152015c306872709e6005c114845f20060e2488184788153015c01e8017017a069403c90db09e6030c0548460818701bc0618037002e015c05e81a500f2183401e90db09e61c84377802d0ea202540e281af021608a40138bd30a0e1cc447187fd126239a417582cd00c603447a0809b0126442c13640c3802e015c05e81a500f2183401e90db09e61c843a88095038a06bc0858229004e141c39888e30ffa39a41668d06817f183c4f140bd80ae183403785cb0ae2081c0bb405780de) (ReplayFast.packedGroup 6 0x134c25a40178a1a23b2009c013006e015c3b180171be2016200bc03700ae1d8c03680171be226cc4eb4017807a0e4c01b80570ec601ac03c806d005a00f400b81c51be212344e389bb0a9e16c43f0800b19e6025202bc01300d601e4094803700da00f400b81c50216015c04a92c511c6323c9c1840500d601e401b8057002e0714009803d012a04a496288e116fe016c6e188e519fa01bc26784e109aa009c031848d1ab60ab40a3406380d601e400b81c5002600f401b8057012a04a496288e116fe016c764806311c6324c3fe806d005a452432a8511109203f4142844f089a0a8c5ce80b10f2e09ec0bf877680df01ac03c8017002600dc02b8095025212246cf8a3e80d700dc036802d00b600f40098017038a06bc114875f24621c7c0858027012a37741798b6d0e76238c6498c8f080a112c6e88df1188100de036802d00b600dc009803d002e288c5158a2900d6275403c8285035e28b49ac8b0316020bcc472914b20a60252036c037002601b403c806f144601c4157866c80e3005c1148027006e004c0378a23089600f45148a2b128e1bd43a88ca5012901be1558b6a80db016c01b8013007a005c384806b05564ec46d087830dee2aa42ce84c080c704d400b81c500da294403a8a4a80af004c01e80170eb221a201bc0131b4600dc2ac8013002e071402b81af00f20694031806f13b645e44fa406f80c6004c51b80630026015c573829080c7015c0318ae720b9018e02b8037062e12240d78079002e15640d281c51681015e03780370ab2005c0318b8f004e042c02b803d1a66004c0e293830b3e01c45308a37189e22a445388a510921e8404284ad20c90216016801300e202144fa8283006e1564485801714c2015c0318b8f2706167c0378027021600f46998317038a1bac5af8b3f16462b4c4588c17101e417c832845108a612bc1d9894b0ea23d2c08982f70f3a02bc4df4085802601c400b8a61006e015c2ac8063171e4e0c2cf806f004e042c22b803d1a66071403c85211f4a2cac46a88d71af607fc60d88a71262225c40340818aae0762038c0370ab2005c0318b8f004e112c9c1806f0216015c22b803d1a6607140168acb0d2a28fa037c01316da00dc2ac801700c62e3c013810b00ae00f46998013038a183c2cf8a610f1228fa031c0170216015c01e80371a66156418b8013038a00b42088063234208a4013931908962de405f89e480c7005c085801316da015c22b8017007a00dc6998013038a00b489389db13c62b2c0378079067e018c461406f802e00f401b8d3300ae004c016912713b62b2c4f18457038a08a4013806388961a5202bc03d00262e8201bc317007a1bac01b83b300ae29e48a0829680af004c84880570dd600dc8a083b280af015c37580370766002c0138013002e018c03c806f14c2298c3088b2b114e1c52037c6eb006e0ecc02b806300f201bc0388cb520b901c6246829d0912275c12185ab005a1bac01b83b300ae018c03c803d002e332c6688a3e80df004c00b810b007a452452e81a514fa2b2c51d4063802600f400b802d22961d44179903d16da29ec52e89f905062c0c4ef8f4b1fd9015e0098da2806f004c01e8017038a00dc01682f900f206bc8ce88e90f0e238c6478c9304522db43958ddd004e042c375805b203609340d5828300ae297c52e8a61080a43a40c5854f103a32d44df8ae31f0e051405682cd059e0a6c4af8ff91b622ee202bc02d062e00dc03c805b0506004c01e8017038a0be40d7919d11ca33f44718c9316da374402b8017021600f453c89c5196a47a48584057805a005c0e2803700f208a4013803d00260be40d7919d11c22db422588e519fa042c02b88b31285016e009918c80af004c8c6860d002e08a4013844b002600f40e2802d05f206bc8ce88e90f0e1cac6ee86eb01ae133c39382cd110100de0168317002e071401b88e311c21ff46498b7f00b6018c02b8c1f05062e7426786a480af005c02b81a480c704d40168013007a01b44838a4f0886265c4f9405b802e071418b803711c22dfc56189f9062e00dc4708017038a2dfc56188e31926015e01682f9002600f44fd904d0c9632d44e84037807a004c00b81c502524822009c017005a004c01b8057035e157403c8095034a016c0318a2713be0a2c8bb89f880c7016c0098057035e157404a8037007a22ac01b801700ae157404a803d00de4b2c02d8063002606bc03c81a5229207140168673030e169451592bf09ca0a2c40288e104fa38bc946406f80b6018c00b801300ae06bc03c81a50aba025401b803d22920714037807114561cfc4ea407180de015c0d7807900c6005c00981a5007a157404a80372292071401682f905c248bc71087331ff223cc26788e311c20f5c23086a512622dfc3d083571b3247bc2f8856501f2055c4e1406f80ae06bc02d8013007a157404a80371155016e03180570ec6016a031c0170026015c0d78079034a04d401e855d012a01b407d8bf91495016e009803d1be2021202bc05b00ae005c0858037002600f4016806314b601bc0388a2913de02044ea407180de005c01b805700c601e41148027007a07140168071012a141c7ea8d5110062732038c013006e018c03c803d05d901be0098017021600dc02b806300f208a4013803d14b645240e2802d1226289c53d89f914fa))))) (q (q (q (ReplayFast.packedGroup 6 0xa8e38480091b85067e3848009157500763848009183d0046008801c807f00fc0cf400d801a267a150c6fd11050a763308c6a852f0be45f0400180022af2148c2891eb90a3e17f82b8851b1c0c5b1428b8dfa2c52142d01f16210a0e38092c884fb21bc76742798516310a13ac70123cd098e93b80d484bb453407e42558012373a128c91501f9093e2d4866a848701cc255400f801e142a11ec705249108d62d5837c845f00444e1422b8506422a012c0250ae508a63479054802b005406a4219911e03f210acc3f01b9082692b80b0840f237406b4205a27a049a0ffd03f01f907ee6cd83b283f336cc09741f7893e04b20f4cab101a9077e6ef812e83bb131401341cf899a009a0e6c10b01763eec06e41c98b4e161a009c0131cf507160098aec8387004c73841c1802630720dfc013134906ee0098c44829f004c0a741b980260aca0dbc01307d106be00982a08357004c74b41a9802649ca0d1c01321010686009891c832f004c5b04185802622da0bdc0131f6d00ae009802a82f3004c8c3416980263f620aec01322e5056e0098aae82b3004c8de41518026462a0a4c013227d051e0098ecc826f004c494413580263042097c01313cd04b600989228257004c517412980261daa093c013152104660098a188217004c54b410980261d92082c0130ecd03f60098a9c81f7004c3b640dd8026290a06dc01314c9035e0098a5481ab004c50040d18026272a05fc0130bc502ee0098a888163004c53f40a98026179204ac013154900d60e782a9006900e643f92330f3d002e05f803901621d1404a86891556004c30183ad0012002c0138a7f1512299404d854708962124435406589aa280a01cc01300ca03440ce846d017e1d140548317012a002400580270bce1acc73880bb007222fc3768e33017e478c032403980260c5c738800b004e2dfc06a803917e627ea06acbf313d900e6005802716fe35fc5ab8b7f062e002c013872b0bce0b4c8d882d705aa23dc816862b00721e5c45085a10dda22f456988c516021e048748977031635d469d840f0d0502ee00983171ce200244938a811516286c50185a10a8e1bb445f88bd11922eac5d788550f02387c56987872192114c874808505a203244d184a307b20f842b1816712ee1dcc3de87f5106a091c0168c2701b5021622984451a92059c4bb87f5198e050c0a289aa80cb004c068819d017e1d140548317012a002400580270d662a7453f8dd922e602144108013062e45cc38988d50ffa280454485471246286473880651092059c0b780bb12ee050c84140d181621a247ad8689248e1d3c06892fd002602fc05880a9062e0254344841b082a178430386dd03f230ca068d24708f102fe058868900163fac06a8af921ee034405f40d581621a247f58d9d01963bb4068c5d1032e3fc2066ca6b01b5032e1638592817b112c7a240b1816202f4065852509fe11e2065c68915f21d1400592fd21ea1d3c0f1841d0c160d4424d8dac81930a3c2d086ed117e2eac86285470ac223243c388bd15a62154643816702de1e0470f90e908a625dc3b987bd0fea1e5c12384d309460f5461388350187036c25a40bd955602c60568013012a29fc35986890e8a00240548dc9153a002c6ec80270c1a35fc46a87fd11b61e1c05e80b10a8e2a2457c82030d9e02fe0648b6f21e902f6073800b004e02ee0098a1908a2114c2228923062e45cc5008e711c02019c4d5816702de05144bb90828163004c3a28a9d001618346ec80091e8902b600991888153004c0548ca7145d02a665380a7893e287a04ac0950586025434486350c0603740538e9f0aee175c12840a78c6a46b480140a58292400a04dc0130016009c532844b188a002454e8dd90961025631a923e810b004c005800916fe37643894079834a35fa03ac013191e2e7c3768aac80e3004c54e8a9114fe45cc94a400980122c64005914680df181406e860280db491c555406ba1ee4452004c0130012009c3808bd880c71ea44514009a006004c00591f9002612a4036806300e20f2407180e10dca1bf454e806b20ea3f6c3068dc91e02223c03788bf118a2eac580855f06ae0d546c28379001222e40f186e3151501be009800b00da018c54e80e100d63f6c6e4888f20ea0f2407186ed00de0784925842500121b8c0e8828912e901c654086fd072101be00983c9001601b407180e100aa01bc26190e5049e0fe42b58aa306aa4d441c481be80df004c005806d01c2015403183c901c612f47ed8dc907ee361400481e30dc646f403786fd2476118452b406f80aa3f6c1fb846108b501b60059003079201bc26586fd076601b4861845a80db2dcc1e4806c80df0f245b984cb00de01b6036924a80df004c54e90c3237501b621281e107b6082c1658f51046a0022035c0e1097e400c031806b1b122442035c0132006018c54084bf01c62a749a8888f00d6002434e924f151618341fc865d18521b9445f88c517562c042af835708d501ae009900300c62a740719351111e2a6432f8a81097e0384372869b08462a2c0dc88df06ae0fd402a83db040a0824306855f10f22bd45d58b3f118a229c2c386ed0d7a05f414081a1039a27a2031c0e301c20f2437c8f0b249e01541dc90f480b7004c8fc405999e2313a02bc8cd117500f68e78a40806f002c013402d8972) (q (ReplayFast.packedGroup 6 0x303a099c2130dba06d40bb401b80060ecc17b80fd005602c430681330b9a054c0f285cd0ade054c10087271a8e006c1fa824300aa4bf48084201a6ce436a099c00307660bdc07e802b016218340c480e50e4e436c1b7932a81cb40f401b84f509e61c74801824326820db497e82c311960b2c66e80e502661d3a0ebc3eb0585000e001818982ae035a01ac25f006a4ab2089c1450579008e09780bb0232061c00981270e06070461e4003822603f417b802b016218340118002830343dc8554003822603f417b802b0162049c05d8013061e000c06d81bb266a23843d08b7f11c6323c308812d01aa0a8c6528c5d0d561f5441e89af10b206040c485c706fe2e940c581188313153c3818c491aea0e040c489b683034cd44718c8f0a9e24ec06e4003817603f430e861f040204bc06e846d0a9e03f438185b104362c043e58457025a075c00180050301075e3818b0111ca1cc42878c23134222143d0854f03ae02041a585f88437153c18e41d78a9e1c0c096888516022dfc3d088e50e622684611850f010230b4423804705460352040c21b010106062a7870308aa001c3e4884303023b0468788850a1e14343d081d712ad0c3e05d854f1616238c647830f025e03742d8831c861f02c4100c60d064907561b6856e8227075418b802b0162049c381860d05ce40f43938761099e351c158810b0272141c3098113258a238c647820102ea0b869a09002840302ec0858127025e463c08c41138a0e079c06a812d02a6037408c81c1086e1cc45dc88e30ffa324c08984a1174e03c40e541538b9a054a0eac02b024e080419380bb002604ac19088e90f0e23843d088e319261cac0b481190a9e03f409580b10e0604b4306903d01aa070c094881d20da2bc4359830f025e0f4472590db03aa1c9c1708d46864f080407e802b01621cac306903d004604a218fc129207908060158127025a183417b861f0c3a0c7c26784e30f2e1ebc10080c1026d08060958457024e1c0c058812d01aa080405d854f0642238c424911d0de60462100c0d10e561c240828b910b92391c264820124d6015218fc2f7005602c430680d5063e04bc192c5d718190c864d082f902310c7e095812d0bea046218ecc9702310c6630a86130f250c3e02388990c650bf61d682be858b1c0c642867b053321fc5cd89568057055c015415b82560354381812d0e662e6c14c867b027e1e4c0ad8ffe85331c0c43f89830e6502be3b082e7015e409c394869107e1055e24980dc828b0ab411190f4815f1d84534402b8ab20c3c01580d7182a156401580d70c1a02bc1588727028a436a0a3c0d5038609b20a2c2b108c203361b49002815f04ac09383190766186c30c8507063a02bc17d873911c623a46498787019a0ecc283812b05f61ce4474878711c61ff409387030a92049608c8507025604b406a81c31bd6000440e80d992ee1e5a066c0c1028a04645868d8f064d02be18e855900560c641d985070256049c381861b0c321524096860d015e0ec439888e311c21ff43d085f9019a133c26b87270efa1e6c16680d50f621fb40ec800302ae09ac13882990141033609387030a0e1cc447088550762017c09684b1096a036422981430199036609385070e062ee421680dc815f0c7418c83b30a0e04ac2ac802b024e1c0c30d86190c1e04b430682c5017635c447188e111d2323c42a8787028e04fc5dc831f13ba10e442688510f3e215c06c84b30896129c17e8125015e046209fc143027e2ed218fc5a307362f0a0a3c12b025a133c26b87270f36254c16680d50fee255c17e813f06460c940a38246858b156401583190766049c381861b0c32183c2a4860d063e0c840b4812b02860ecc283873911c6238447388e91262215443a87870a8a0b1403087a90fee214c21c83a10752158c06a82d102da4cca162c3b30a0e043c06c8125096602ac22580db08f60b1423e43218c1a0c7c283812b025a1e6c4a987f712ae0bf409f873911c6239c474893110ea1e1c427854507420ea42b1812b01aa056c0b69326863f141c095812d099e135c3938953059a255c17e813f0e72056c62f431d824e17a418c83b30cf619e42ac802b0e06186c30c860f02d20ecc283860d0e6a238c47088e711d21ff442a88750f0e141c095812d01aa056c40e831d12a62b8c16687270942133c427415b82b6035218ec507000220744a9879712ae25dc1918ec509610b161c582c486331564187802b0ea60c6486980d686331564015830f0ea6115c101c2031b450c4e85689e50b8a2902187c1270216183c05842f7824e184408542f192123fc2176c4d5033d0bae2a78fc922450ba62a7867516a90b860ba820c85af019442d42d5a26a035213ec4450d2d004600886c284970dac125403f808200fa10cc21904f9090e3518242859310ac364404f809e3c2a163c4a909f90b16254852e81cb12a407242c389520f3a160c4a90795009e2658026857f130c01342bd898e009a15dc4e9004d0ae62768026856f13c401342b3897e009a06fc0df004d0386070802681c7038c01342b189d6009a157c4ef004d0ab628f802685570f1c01342238a36009a0fbc3c9004d07b61e08026834f16a430887090cc2002421b86bb114e1e841b3803700b6069c4528b5f0e62143c61181f7238e088c0f6851715b10aa638480091589) (ReplayFast.packedGroup 6 0x16742d1831d017502f605e80da82f3097c5e4876103b9040600d80b506ae009414081c10386097c0cb810101fa00243068179001618e46e481ef029a028c19e8463099e0ae438785071d0505e61ab801b016a00940e180dd032e05441d283970856006c05a810101fa00940d581c501aa082430681c103de1c0c07f8885135202ec2e8831c82031504230401b861e0a5400d80d4816b0094104860d061e36a406a810b01ba068c0bc81ef016a071432a813903561c0c080821a816b070c0e08179042a07bc01281a31b520374104860d061e082c1ab81970742190407e80b516fe261205ac64101fa002406a810b0c1a067418b88a711c2313c36180b51b7619bc129879f11aa1fc43fe824b03ce0b640b7930d04e1082e10a817903de00940d18da901ba042c06a82090c1a0c3c0e0819d03860c5c14386e5086e124c06b864101fa0a2405a8dbb04ce229c62782530d8619bc46a879f12621fc4105856684cf2eac133428991c62384498826796fe099c2b34287842a05e40f78025034636a406e830f0216082430681c1033a070c2af887915ea2eac5af88d7114e02d4129c10b01aa04b418b843709261b0c06b8641001203f41ca92670546269a10dcc4f00b222a445388a502ce05bc49887a116be157c2f893730efe31d205ac101001207f2059c0b5016606ba080c1010c1a19c465b81fc842b36a4056420b82de092a04bc12d0f3e06bc04b879282f300940d18da901ba08240e1828102f2081e249820682f305e407e80370216183421b91f309aa35ec46b88d90cbe33f443a8c4d0472082c185874f06621404765420b84160e1c32e4179829e0e1c5b8413382ce1dfa080c7030e0a049c06f8ac881ff2eac5bf85b681bf0adc039c0e100d3400c0fb8026804b085424f802501aa01cc0e181c1061e0a1c32b828101a219140a6825f0435009603481ef061e035414380d100e618340e081c30502042c07f80fd0212037c0a5814d21ea3cb412981c502722fe408088cf16be31d43228501201a00941f682be820303f40048711059a191419940df81fe01a408480fd001201cc30681c30502037c4708b7f0e220b3409940df81fe01a408480fd0012042c0f780730c1a07040e182810202094c87a8645004a0cd406f82e521ba3cb41f681c5027231d45fc850106a5037e7cf8735024e140428380df1e590406322833881bf037c15e40ff80e603fc32281c281ff01a40f7863d038a070c18780d5050e03445c6814d02720bbc0858281066208e408080fe821b1c0c38d873081ff1c0c30686bf068e2302034c1c300d2191c0864069838601cc0bc81c1050201a412f86490eb64032034c0fd038601cc0bc8037061e035414380d10c1a0704140810b09aa35fc46c8875015a01a4280924704a61ed405d80dd086e069c2498545024e035c09e8f2d263a0cc2034c60d0216070c039817901fa00dc6bf88d719fa01a411c80dd086e2652034c10b03860704039830f01aa0a1c0688179015a03f403480ff21ea1ed405d9045038a08060d380dc81ff052c1bb80b9041603fc09d40698216070403980ad01fa18fc1f683f7038a03740d380bb0f6a08040344101886e0372039c101061e0b54144807301ba122406d924709fe2b02086cb8d05de053a080cda901ba0c3c6d480d5050e043408581ef0c1a070c18a8f2d0c7a002407e832f0a02141c15581cf02020afa197c43701ce0ff418b832f0ce20d3468d88cf11b22d7c43a8dbb06a3258c2a2434d899e13541558212865f2fe466082ab099e084a18ac10d1b52042c21b830f01aa0a1c09681ef0c1a07040ce81c3062e0a040e281390e060d3407e81a7017617341978d9f09c60c541a8432f83820c3c6d480d5050e034419781ba86a70bcc01282be86a31c0c63a8d9f11c223942708b7f19fa3b244d386be862b0bfc39988e319260c521a6c703021610dc068860d171a05341a3873311c623946498cfd189e16742d480bb062b05441c592071e4e05f418a8480868f2e3417786510c1a0c5c179833d066a08e438c86bf0e36382a19bc2ab057d0cbe2e6838b243107761778876821b18340e081c304be191c32b86490c6a0cbc0f781c50382175c0e1825f061e36a4004828101aa03f414380d1029a0cdc19e810d04462dbc05d80130a9e38847fc84cf075a03840ee433d85e64b3a086c1bb01b61cd45fa88e1059a2dfc2418d1b01ae0384267810c866f141c5fc80131e1a2dbc06d432f85021d6c185900c864f02e4190c0e3027509c675b827083e7143c286872d0e5e1b040f9904310fa092a18ed0f724310c3e10a829f893e0462114c2ab0c05086e17283308427038401342038b56169c09741df853e077a100c38906a904ce322833480570bfc3cf401b850e0342001c0dd003602ec099810b0b52183401580b100060ecc17b80fd024e062410188a9191e22241bc81190cc2153c64b812f0912036c100836d06c5080e149812b024e02ec08586611f7a04bc9af820188c241f46a341e585ce053a099c003076604cc21580ac836b122406e413380060ecc01581330c1a00dc05892b301fa1354093870720064d0406a815d0386488a099c003076604cc07e8753040504ce00183b30036035401b80d70256049c05d854f0e0e0b4c13e401b805602c400183b30c1a006c2e48e4704521a3c8838133082a))) (q (q (ReplayFast.packedGroup 6 0x1e1c7dc812506be0ebc21984d307c903360a881c3026e03344718b9f0dda127c2ce8e33063a28f2066c0a3093e208a051c2b1026e119423080a3038a033486d41ed83da02f4013401593fa39ac4f789ed002a08420f7cebf0c11074e5ee8566838b1c940e287268197367434c80ca838b2f2409441a99a622b0c55041538e0a141c625414d99da054c1b78d4722f5028629580a0829714244ab411385ea16d2083ca3d147600f486240d980aa351c23281070e4d031e09687a3035e253c41b8ec10b1a16c41c140b98b520a72039c2b100e61772057d26d057d014609a8604803717dc2f88679076900660a881c3018e10ac6d482810386070400d8019018e02bc08980bb104a179c0f780dd04be035418780b900a216742eb8209002e0064114404197860de480181f7156e0d5200bc0090a8e005c07e812d09aa141c06c804105b637040d488d5119e19fc4248b5f08a611446dd81af12ae252c0b387a50fd2076a06cc5070a8e04ec00b80d911aa238c13a8dbb24662ed206cc547027624c406c862d02de158206cc54710921e6c3cb80d90fda25dc33f81db02ce062c3d3413ba4ce2ae481a40d98a0e2fe439880d911c5014612f80510db9036664785470b4618ac4248d7501b102e641280fd0cbe4d44345814b0172191419882cd029a04ec07184d50a0e06a20a6c0fd0a020ab426a81a880a3097c209814d00a210ec12f86451b124d4436681d2829b104c26486cd0c05044e12f85d101ff38f494c8dfb056902be0f780c71b52006400d81c10386000c07f80af01fa044c0a6865f251e1a4c5fc80b906120514190414d8382031c47780fe822717440a5931e81ff36a406381c30382097c14080ff110e03f207fc1ef1b52004c05d80c70006071406e80d500320c3c0e080ff0162175c07f80b1022623845bf82151a35044e381873304e6085468d8b7f110a45fc1ce8ba481ff153c38185a301fe2214470814d22fd044642e88491c921172063c111018e00640a480c71b52081c06b810b01ba04440f781130032006c0e081c31a8e0ac40a985070412061466181270c820542103cda902ad06d60f083db0c8a0acc6c64113822207bc0638da901ba042c0e182e7040e36a406e80bb0b5200640e1874b0e4e0714001829d05610446063801919f6070a063c0c71b5203f4085801903860c2c0898209030a1884088803701fa037408581511af6197c11c874e822336a407e810b022608243108185018e070c18580370012037406a812d0382067418b81c5035649fc07f88a7086e13548f98c891af6313460d88cf02ce197c3338665048a0d7c414874f0fe21fd44d385010f3e25dc07981110965044e06381c31b5203f406e810b0032006c08980bb036a069c0e241b581ba06d424480da84cf078c3508604836b06d411cd24723fe3d6a0dac30b19ca1d3c65f814b01720f4c90892ba8227031c0e087b5003600ec0a840e992ee3bdc3bb40c783de36a407e800901ba042c18780d50032006c0e181c1050206d406d80e902261404283850f0a1a09c4063895705fe07f447188e51926323c67e82391c42000c14380bb0b5206346cb827e8473042c06e8437099e137c06b823904cd031e0e180191b52035407e81ef03820c3c00d8009036a036c14080e9022609c408580dd086e04b406384e309be13844a980d705b218a441882398b3a30340d140c7838600646d480d501fa07bc0e0830f00360c5c00481b501b60a0407481130a0e09c4286850f0a02042c06e8437021204b40ce82890b52068c05d8287038a000c66d8e2111ae233c17982ff19fa2d7c3cf86bf0fe208e40c4824b06720ccc23d81e7018e2e4a144cad90c4e18a44a982db054625f446b88cf19fa2d7c0f942879fd608a434d864521ea052c19342718a0e197c09c82298c06086e0fb90028227042c06e843701fa002409680f3037a133c26f84e109aa035c10d89531d92233c5af8c750e62049c32f866901763fac03781128437042c06e843701fa002412988e519fa086c133865f027219a413280bb021e3fac11490f484cf3bd496e80b084cb19c4132425383fa36ec1328730837b03cc2a28bb910e621c4338866f16fe2d7c7648d1b1b76176a079c2a309c6320a074c0db021203f4004813d037a0b6c15180f301d2233c5af88290a7606a439a865f02720bcc19a860321ba0eb425a81ec837b03f4085812d01820c5c0de85370a1e14344b1867105fe38843138629174d06f608480dd021604f407e800901820c5c29f8d9f024e094c05d81bd0e2606a446786710cde2d7c6dd8962837b0b3419a833b0c8a0e2c1f981bd2431094e004866903521cc416688e5067633f411c8fba843716740d1818903aa35aa10ac4df181a035a0eec69b0451065e3208aaa829b09cc39941018c064be40f68054817b038c9a8806e816b054c4cd4025886e1ffc7dd40199b52070c0e0801b016a05e400480250412183406e80fd0202006401b800b09aa07140d58d7f017a235449881968033037410381c30382006c05a817903de03f40048281004a097c30681dd0c7237240a680a3067a006439a88e11656082e15c80728033140428382b900320afa0eec1c30382006c05a817903de040407e802501ba035409680090412183418781c502a2065c43c8af512622d7c46b828b0e6214cc68d419792c2) (ReplayFast.packedGroup 6 0x1d8432380b4801b003401e8c151b5902e62868679189502d6618803c80fb305401e403f8a8e00fc203855e80e70544039803d182a00f40398d5d02f201f401e4073801a00f40f2800d00e60622053c5cd08ed01ce00680a70766015c09c81270006042c01e831701ba01cc05d85a90172313c15888a516be0432039c0a700ae01cc05a40af81c23632053c00d021602c41d980570272049c05380d706ea0372053c00d00ae0ecc0938003015e02ec006810b01ba02e415880a6815f00340588057024e0ecc08580dd0346330c2809216814f02c408580dd034602bc2808cc280af01140c4800d801a015c01e82931b59015e02b813125ad015e0988057012a0064006803d0dda22fc5d580a7007a1d5418688448263003401e813100af003401e805715550036006805a81bf10dc1b2400d9b5a037c00682b125b9037e6d6838d029200640a6831301be054a0a6c197026d052600c800d008a00f406f81531e2601cc0a640df8cc60812039c653216e4b72022c74b007900361c6887b008a04dc06080730b6600f48cc88bf17560034053c49502e900362d98019233222fc5d58baf169222f45af87a1007a0b9c22b81cb014e0ac4393814b0c1a28544fe8c870dca3db400640a7803216cc38280a726923bbc0068a1480e7011400c8ab3117e1e8445e8b5f007a01cc96c82b1029644f2039cab3117a2d7c2838c75227901160228137032e4002022c019026e011401e848b141a19048e64045826e075401e804500e6037c0a4849502d50526564803d0292077415781b500a9011655988bf175e16cc5a480c10e0a4d2424a819713b227cc006cab3117a2d7c0fe8ad3118a1f8c67e88bf175616cc01e83170e1249740b684170f3e352407a880d05be07c4195804503661b0c72183a30019075609b803d092a065c196404f828a013a0cbc1970079072e55988bd16be22fc3d089e30e0631d49b98b071eda141c24f8c8a809f0cdc0274073807a0b9c039417582ea29320c1c2251f7d05d652889f3065a44ea0b5cbe31416293c7408c5a829731d49b9850105f9044e4a9879b0226255c3e98277030605ca09ac18b03b6057a094c5050295041e566843881cb1a1c11440d98a92186c0b58560817f086c0e7403d817e00f40c440cb8f422eac61c8f8326e502fe01e8dac814f4e144fe407f854a01fa052c5d106c1021e0b48c8480c71c145af8ad3173647c411e8531196501660ce80be809f43d407182bc8093018c340403d809200f404392b300b218f405180ad20060db40ea8569017e10fc02783fb1d1a0efc86d40a384ce1a6403580a280b3021c01b8049024e1c1c00180dd007a4acc085812d014a02ec2d48661189e22a445387a125ba471c6a381e70032046403a818b1e42016445940a5807a0364043c03d010e302c094863d00920ecc09581350176029408c8279025e175c99d856f02ea0dbc6a3911e810f01241d9812701ba00f481e8129026a029c02480bb01aa021c09540a7807a40f409486470649021e09785b1010e0462024c049014d028e34c86051b3a032c77685cd05e1012601e80a30092039434c81ee81cb44c46a38106809300f40e180a3040e03944c382d5006e127c51e8a41147e012486088bf118a2ebc58081cb111213cc1bc848b146e2b041b182c31bf9072e0e5872681cb261c16a8037093e18344818a3d148228fc02490c127161c1c2a787f3117e231421a87a119fa2c0485f80e515b9081e051803d01b3036401e903d0e324b720f7c987020e013c0e2c0bf26c5041e31e870a809f18f401b8d4709e607840278bc5268e0db416040e58c1a2e342f880e71e421f9c3c940d9a0060db42308ced01c9028e8fb803d0386041c05181ef117a2d7c32387050a0e1cc40e2865f1ed603620f7c6470dda167460641c5838a028c283870516164a320e2c1c523c5072e16681ca838b041c09ac03d0b92191c6064107863e00f202cc9770fd501460a18eba807b01440a8803d1fce016409b8b33020e04d4220834f0a4a11fa09ac36308f247fc55b41079fce2ccc2309003126a351c38e856925fa0f1202cc987026900f601e80dd00a2261c0d1810b016204ac09682d5006e000c09381ab0e0e041c05d8661189e016400c81191152229c67e816f02ce1f2c64987a112ee43a42f887eb03b1041e01e8051130e042c05882d5025603740938d43025e054409b81c5007500f60e1815100a2261c16a803708ae068c37688bf118a2eac3d08cfd040e21ec09b81ef2292081424f8a41007a28f40838ad10413059c0cc41ef9fce2ccc5e78d4709ea1c740f083c503de4bf42b49002840f21ec0e1815100a204dc01d831121be081c5998fea840f04dc01d898703461bb445f8bab05aa081424f8a411dde275c0e2d0f7248104d634c9003071225e488280a9032a375a092c623188d0366398865f12a1033607a826a814b0ac47f381290c6e1c9c0f690da80a3016c0a880a3038a033405881370182035406e812b1fce04a431b8019023205a45cb82e311c205f405283d121b603640f080512006273c09285a3017504968b78e23025e058410640a5803204ac06a8119172e23a43c388e30ffa3ee43828457024a04d497c80a480f7402c03d41c58146115c06680dd0162000c09381ab026e030406a812b0e0a006408c8169172e238c47288e90ffa)) (q (ReplayFast.packedGroup 6 0x2622045ca1f17162822032c02f000a0e3412f85d1117e2dfc6bf80578c1a03fc0d24049808a1bb2017c00d005e01162dc8a44805f003454c80050ba2054c32f848b260e299a002c015000a2a0c0178029001a002402b8a80805f00a40068009150206943068a7d0d0e180c1d686050dda22fc5bf8dc1117a2d7c42a85e7122615e426a850702a609d45bb84b50dfe48cc317811b089601241e88a5d07fa0b0448489ce800b003400a814f000a2a844f581fb1e1222fc5bf8d7f001a2a844f58f09117e2ebc0b6802f1cbe28ca017c009001a2a844f58f09117e2eac6158a9515361a1c3068603075a2dfc7c58395125637043cd87f7118a1f8c0b68457062e3b4c52380091e1222fc5d58b7f1f160e546e0877d0f7e1e5c42a8baf02da00bc000841704d625dc386811c800b001402280290012015e26a885a808b0034002801503fe27a420c825103a61b9c2a48357082e024c006800903fe1bb445e8ad316be15e40a78507143649745d8897e800b00540a78457008a015c01485790dda22fc5cf8baf169200141698b8b11e10016004862d0c561bb445f8b7f1b821e5c417879b0fee1f6c45e8ad316be23143f18baf17562754002829100c9015e0068045002a249c0ff841914621bb445f88c917562ebc42a87870116015c0068a31128a41b2045c00900860f841f183d90ac609bc373854d0a96047425b87bd01161dda02bc6ed117a2d7c45f8baf00ae0b441354057801a002411e892713461e4c4c191e50519011600480150af2053c22b831700521bb445f88c5117a231c5bf8baf0fc62d7c569887516920114316862b1b82015c4a9806513a649744ab8bb30a2613542a284a3174d0196004862d0dda22fc5bf8dc10c561e6c3fb82490f2e20bc3ed89530c2e22f45698b5f118a1f8c5d78bab02da00140d68d4924ba05fc386895712ee144c4bf40458012003437688bf17562ebc5a488bd15a62d7c18b85790832286c92e8a770a0e18641f083e312fe1b9c2b1400582da087c12481ad03260014000854d054e027200ac00d0012053c22b8a0311ee27e450289ed01b2067403286b3033e2acc26788bd16be038407c831717e20054280804481f300240cf8621156622fc5bf871101f222f45af907b118a33f45d585b3093e13846dd82dd02d607d44168d5681c300240cf8621156622fc5bf871101f222f45af907b118a33f42d9934909b603844a982dd047a05aa070c009033e136c55988bd16be41ec56988c519fa22fc42a8bab0c4216cc0fa81f120d231a435e86e70a963e340b587a3107e25943ec83b7269e09dc13d872f1be5019606c819d140a27e403281970b0a06d4006800913de27fc4f689f911ee280c37688bf117a423c5d58b7f16be2b4c8f78bf10e662e6c280865f03ca216c20f84cf057a03840f783df045e15820cbc9ff0ba227e412f81b5001a002418b89ff13da27e447b8a030af21bb445f88bd17562dfc5af8ad303aa1c3c38884cf01f213846dd82dd03ce07d483489fd0d0e4a647ae822900aa262c070821305e617fc6c6406593fe27e40328197036a27e20cbc9ef140a15e40cb406593f201940da800d00120b5c5014065801a036412f83170ba228144fc88f7140618340d2862b056a10a40328507036606d62dc89f0836700243768b83118e21d42a280f113010366006800913da28144fc8a03029e115c4e885bb1e12231445e8cfd16be0364310819f0366346429a8bf0836700240068a03033e274478488bf16fe188438880f911ee281445e8b5f20f6231467e8bab0b7613847b68dbb0f460b7441781f5047e355a06cc00d001227e44e88f09117a2b4c5af88bf16fe2eac2dd89ed140a23dc50189ff036a03644f7858523de2fc486687331736423c280865f03ca216c26782bd01c207bc1ef89530532378c0d9820f009d07be7378dc900dd07960048ad316be15e430b862b0f26226c7ae868081b3003400481b513fe27e44e88f09117a2d7c46287e3117e2dfc5d585bb13da281447b8a030af20c5c0ea885b0e22133c16680f909c236ec16e81f501b2087c4fe898b0d0e0bcc1148dc901c23d8410941d5801a27fc50181cb8c1a03940d241b593f227442dd8a050af206d40cb89ee836b002400689f913a216ec50182d7001a002418b89f913a23c244638875117a2d7c2dd89ed140a23dc501862b036a2e0c4c085071b7603c4919849f0f9906d60068064836700340048a030dda22fc5bf91ef24ce23dc42d84e30f26254c45e8b5f10fe1e845d589fd22e202e4162898305f617ca0cbc00d00121bb445e8b5f10fe231c43a88bf16fe280c032850702a62ddc03b8b832466012418d8e7682f300240d588b0822f002408b417585b205bc449416b8012255c1328bb31de901ce0048072829f36b40c4414d80fa22fa0a4c00d143504c62ad826a813f002416d84e7013e4efa086c0090cfe266205ec00905b624f45c140b581c2372405e407d80121e02039c54717ae2b7a02bc0090522243c4e9404584360afa004c00d001100f62de80dc801b00340988149008a015c00683b3029201cc097803d062e000c09380b5021604e403e8c75021a141c158407d91ca33f461080dc80af00f402b800d01aa01cc09780b107660524093807d021604e424380dc80af209402b4149801a0622098c03d05ce0b240a740b5807a) (ReplayFast.packedGroup 6 0x16842a386ed117e231445e8bab175e1e845808b5f15a62f5c08680cb08da0384864806d14363e343cc87a900c239cc42387ed03b203d42f380b5024243141a18455011a024458292b7059a0bcc165900303c607dc0a281ce824300242d086ed117a2d7c2a388c516022f5c0868ad31f1a1ea444c879910221ec445f8bab175e4324318804305be09b408fc4a3223903d6006800915422a4c8eb8231069230b2036c009001a168437688bf118a2c0445e8b5f021a151c5eb8b0b00da36ec50d40e18012003454580cd8b423df2065c00d00122a842d086ed118a2c0445e8b5f0a8e2f5c56988bf124e299c057844d089e286c6a5894b08e634ea057c0091bc901a605a8068810b0024316871103ea1582036c00d00122ebc5d585470b42249c3d487a311321e04864897702ce2cec7098562808b00342a385a1124e059c7b7825b04d62cec2b180f5138100ee039925d12e900a64bb87f4800b0334137400190f6001401b8001156622fc5bf91f3023900060148001034600145558137133a00ea000c0090002001416a80370dda22fc5bf804509aa35fc00e806d16b900a60148001000a0b5401b86ed117e2eac5bf804513ca30ac26a8d7f151e0074036c60d145a3fac03688fa808b00dc00580788003003400282d5029e2a64005886f015e0114004800d0002067454c800b1526249c01b86ed117e23245d58baf0f0e157c2b086a702ce49945188a1b135a1e044bb808505a21e5c1af8a448003003422b8045001a002454c860d019628c40058a930c3618640ce8927006e1bb445f88c9175e1e1c50d89ad0f020214168879712ee128c00040cb8d1e1d6c53440af801a001454c82d5083207fc05792651462286c1688d48815f003400481ff05aa2a64005886f083227a478488bf1756158c5d788bd1526094430d8619124e00dc0a784570efa1e5c3d8882f04de26b4458911d094a0d92002c00500b5005608f8304800b001400a8121023a03840ce80cb02fe061400489130dda22fc46288bd16fe33f45af8ec905463db451d8437009602bc42d8ac3189a13844d3404b8012012a0bfc009002a001408e80e1033a2e042d98621033e2acc45f88c5117a2eac5bf8cfd16be4ae4764871105b6499c24f879b12a61fdc1258a090d8614d412940cb90f6003400486b3234206745c085b3033e2acc27088bf118a22f42718bab16fe33f45af92b91d923db43cd804712a61fdc423824b01961b0c29a825314290386070887a815f18343138865021e02ba070c009002a001408e8c050dda22fc5bf8ec91756053c22b862124ce407c07087108243001408e82ed10f5047600683ba8203002431384db10b5001600291f681f305f4024c09104f500160068009009200540028a99145a0b4c0d18b831122285a057c1dd1fa500160578004811300242ca81a1018202741698ac319423e5446a88cf0112324c05ccb5f00120be45f8873317360484237895a813b0fbc50f4005801a00240248005002a15e404e8913150229f451380b91586235446d87fd0f0e2844072c2f907fd02e600681cb150102760068049002a02745f48a9913ca28b42a186ec813b0034024814f002a041404e80f90c1a069434386050c06104c84a8360813b00340028049029e00540ff89e908321bb445f8bab175e019407282511c8621bc1ab826f013a02e2072c00d001207fc37688c90f0e22f45698b5f117e2ebc51889e9124e053c00a860d01722a4c30c8a1b128a0a4414c881d12f502e63438feb02020ae40274065801a469a024c87b00ca001400a8049015e2aac05c80e503461bb2072c009123e15e445f88bd16fe2d7c569839524ce0a8c68d8953099e285c6dd8291125a262c54782f3009e1a740f18f648173002448f860d034a18b431581a3142e1bb445e80bd16be2b4c3c98dbb052208a43cf865f0a1a312a057c5d1005d01260068015000a053c54c8a1b1556012445f88bd023a2eac3d08b5f15a629142dc8009052236ec05c80e5015e0ae46e440b9801a00244378a930ac2157c35380b902ce0d641af89570fd220fc0ec801a80930034024411d801a001403280151556286c45f88bd16be2b4c52285b9001a00241488dbb175e183454c85d1124e067418b857901ca2a4c30c80b914ee01840b081670fb600d40c8819504f605144d840ff84163722032c005002a0194014800d00122a0453e81cb0dda216c45e84cf16be2b4c55580af14f603fc006800915021bb445f8b7f0e220b6445e8b5f0f42216c27184e1122602e447c87950812219207fc00924ba2842032c00d00120c5c00280150af2053c22b806517d22a6448f89e50dda05b445f88c5117a2eac5bf87e316be30ac1ca92670546087c54787930f361e5c44d87f7105e246c769879f0a1a1cc432f82290c1a390c1d38d5680cb053c002801500ca072c07cc0290012115c37688bf17562dfc80f83950e22499c070c2db03f21e5c0b6849f105e355a057c0e5009e18e46e4830703c602ba032c00d029e001400a81ff13d2106437688bf175601941288e4310de0d5c20b80e5013b024c6e482b908d1019600686ed117e2ebc49383170c1a03943568a92800b21ec8fb80050dda1674017c47715550016006802f000a005445f8b9f16fe019404e85d1020a35fc03c860d0d0e036636c84130c05027648f8a2d254e)))) (q (q (ReplayFast.packedGroup 6 0x20bc2a38bab1c3e1e041b28eb112ed006e00d80b50c8a088c03b40258c5a1762002c00510f5006e06180b51b1a0784801805503ee0ae40134005801a0024000801b006e001454584d5033e2a1c00581a51e5e216a002c00d0012006c16a80370002053c22b85a10a8e00a437688bf16fe009401f800501f6204c01d400580520094000801b05aa00140a7403b9d461482002c00d08ae00dc01f85a10dda22fc5d58a9917ca001401d403f801a168437688bf17562a644628cfd0f42151c8d08219152631a424f8208800b0034004803709ae010c2d086ed117e2eac80788c710ea23145808855175e151c2f38a1b1cb200143c08e1f02ce114c4bb8773108204a401f8b0501da03c40168e370a8900fe00484d7008603bc07585451d3a00b201dc00d062e168437688bf17562a645f288c5160233f401d800d153216845f28b0119fa151c8d0938125b6321c01f81c88077003400483171756403c2a385a1006e179c50d8e590f02114c01d84350c46321c14291430d8500ee2a387970f3625dc3f68167026900962d0800100521bb445f8bab17ca006c01b80250012179c16a80370b421bb445f8b7f1b82151c5d58085117a2b4c4628b01019647cc3cb879b0fda02bc50b897702ce062c6ba827702be08840ed4029801a006c00586b30a8e168416a803700021bb445f88c511922eac5d78b010f0e2f940128a93029a1a9c01d8a3100820b440a182eb04d60ca40b681670052091a020c00d001200dc2d086ed0a8e002c0a6844b117e2eac54986a7118a2c0445e86b31436032430c879712ee059c0c58d750bd61e9201dc00d003600dc2d0800b0dda22fc0128547029a112c2158a66804b2dfc03c401b801a0024000801b00b602540e886ed117e22f45bf87a116be2b4c0128a8b150e032c1ca82a3033e47cc7b684cf02962a1401d804f155500ee004820f18b24974509402580120034000801b012a1bb445f8bab17ca22f45af88c51602074402d854717ae009467a887f198a00245bf839505462b7a012c00d0012006c02d8001012a1bb445e8b5f118a2c04086854717ae33f445f81d1062e00ec9878a9918961ccc73a850f0f3e1ea43f8883915e62e543c0802508e100ee004800d00b6025437688bd16be231458088bf17562f945698b7f072a0a8c01d401b801a0024000801b00822a2c4fd8a8d14520b4c02288e114264a948128bf0808b00340048a8b05a62dfc00e889114250106004800d003600042d086ed117e2eac5bf8be500822a845028a33003a06a426784d500d1010600680090b421bb445e8b5f118a2c0445f8b7f1756151c0208a0313de021443f81c700e50106004800d0b421bb445e8b5f118a2c04086854717ae22fc5d78bab0d660104518887f12ae013453380af266a113422780450ee5013600485a10dda22f45af887f0946002423685a10dda22f45af88c51602151c5eb8ad3117e01f40a482f90e6626e495b40418082168405e40418012168437688bf16fe151c5d58085117a2b4c5af88c5160201cc92e887f140d006e000814f00c2006c02e804d0b421bb445f8bab17ca22f45698041143a36f40c681be8083003400485470b421bb445f878117562dfc04282a30196011c423879b1142206c3f68797105e231458087a108ae01046988a9512e215846bf834306ca059c174852c808300242a385a10dda22fc3c088bd15a623145808a1d0b420c5c020830504ee4adc0c580910c9e1dda020c5e70d66043c02f93510d0635d44bb80ff0081032e004862b09c2216a026c0090b421bb445f854717562dfc042800117ca22f45af88c5160221545d7814f08ae45d45eb8b4b054601cc3cb879b008e1df43c9850f1b761ebc3ec88370fda211c39a8d7103b6046c555846d019601340668e73031e34ec1a4849f07050336004845109aa0edc25a404d882e013488e40cb80120332061c2bb0c7207b203dc00909aa0592026c16d23aa39f402683430edd01760048061003616842a386ed117e2eac5bf808500022f944638875117a2b4c5af88c516022154359814f08ae28148ba8bd7169601ec8c6846d00ba138c68e871301da03c406189ed1f1a255c3cc80cb0f9e20b4739819d02e2158c1a18e54819727b44e88263030e09ec1a4809108a9030e00484e30a0e114425a8545076e127c083407b8012033400d40778556073a02eca050b42151c37688bf17562dfc04288bd16be231458080090b4201cc6dd89ec803701840008a8d003622fc79e401b8196053c22b800113f62aac797800908da0c5c35986ed117a2d7c56980f500122dfc1ca891724ce0a8c3be885512a622743c987b900ba39cc37688bd16be20f43f387a117561b9c0ec80771236185c4b69069003601ec4c7407780122dfc1ca891724ce0a8c3be885512a622743c987b900ba39cc3eb87970f5e03840c886ed117a2b4c5af88170f6624b44c5830304f6024425180b680bb002437688bd16be141c0a9807708a6135491986810816017406140e1823e105a065c00113f62aac7978009122e1acc37688bf117a2dfc5af8ad324ce0a8c1ca8953113a032c3c091490a9202d448d80e10a1a316407ac291142503860048c4b0cbe400c0fb860b039e078c0a240cb80122d7c283807709aa246c4bf406d893e00ca030c00d00120c5c3598001029e115c5018a8b1542) (q (ReplayFast.packedGroup 6 0x5f429e403d8d0e3fac30180d90826029201cc00500e6057409583b301aa02c40a780bb0072000c093801300e203ac7fd927f164e433c46a88cf02ce323c5af810d0efe35c201cc07302ba04ac1d980d5025a115c01c88e311c223a43fe8c9316fe1e1c076926705461df43d8811902d2051c57180a080731acc09583b300e606cc0d68039032603ac7fd88d511b605bc6478787021a1e7c3f8824702d23e8a01cc12b076601cc0968017006b1404283802b816a02fa00bc62b0c5a18340d681b3266e025401c813f12ae197c3c9801701e6236c214878712d1005e07692670546254a003c151000e068c00280730162001c085862102120ecc06a812d002e04bc0b68ffb05b20b6c0158127035604e47778c731756229c08c80c9047500ae03983b302161884097816d1ff60b6c16c812d0056235446b88cf126233f45af8e4302320784064816b12a60d7c06e402b9afe00ac0f1821b0dc5005e058810900e6042c31083b3025a046400b8127035604e493f8035019231d4286808501ba10dc09d814b05b61e4a01ad27f0c42238c47088e518e624c467e8961189e048200bc119033a01cc31083170766037400b802b11aa235c4678c9302ea33f45af80f1189e31340f0866f10fa071a015cd1b1afe133c0274017832a1a7418381e31ec5001e00280b1002e001c01e812e800f00140a780b1002e00d405d83b30b3a015c03781ab024e0354039811901ba001c26a8d7f17f203f459588d50cf619e42298451100a238449880f1035e059c1d28564800f0374039812d0056235446788d912621ff464980cd16be03c400380d100f60b647af40d180e636dc18e80d080f701ec3c9850d0109001e270835f086615943e0816102ce0d2c003408593061e7c17f809080f7382404a402b88da01cc096845701da499c68e82a3099e1e4c03d802b11c6238449887fd019a1594137808d03921f1a015c0c90f2a0254048850d005501be2ce88b480af02c4039803d00ae04ba01ac5a301b9005e00283b30162053c00b80bb00de000c09381ab000a03540588073025a053c04288d5119e24c46498b5f185641a44b0812f02c2059c08c80f101960d0c003850717f2114c0c28679035d001e2e8846d08ae001c07c8034810b001405880d500e649fc09692671a3a0a8c6bf8047099e211c03d906910f224c45af8b2302320a2c0658095165214341a583b480f705840b6812f0ba200d40ca8145057a0afc80180e3115901be002814f0162005c05d83b301aa01cc00d84d50a0e01bc6bf8b2b11aa233c47081751262037405d86870bce1acc039812d00f60214373856101a605b4073812f1fc637249284085905225fc08d808481a724c481a85610f2e059c4bb80cc80df01cc26a86870162183402b806f025e05b406982cd0341034e069929a80af097c2e880568013002408841e1801207f20dec009037903a600480e883bb00246e041db801209f2006c00d058d00e6004803883ab0034362409b801a026a038c00d00e1074e004889083a3002414741238012048a0dcc00d037106de00681b6839f00245ae41cb8012216a0e4c0090689071e004824a837f00243ee4011801200420dac00924b906ce0048c22835b002443f41a9801a4de20d2c00d270106860048bc6833f00248f841978012340a0c9c00922f106460068944831f002470f418d801210320c5c00917050616004923282ff003492a417b801a09720b8c00909090596006825482bf00340bd415980124efa0a9c009238d052e0048830828700246964141801230f209ac00d120904ce0048ad8824300244c7411f80124212087c00d22b504260068158820f00246254105801244ca07fc0091ed903f60048f4481f700246af40f580123e52078c0091f1903be0048ec881db00241ca40eb80122b0a070c0091735033600488488197002445840c9801236ea061c00917e102be0068926812b0024398409180121cca042c009096501f60068a9280f7002439a4079801a042203bc00d020901ce00680fc80d300345184061801a280a02ec00d01f501560068a56809b003454c4045801a2a2a021c00d154101060068a44807f0034533403b801217c2016c0090bdd00a60048710804f00344f44017801a00241d980d501fa04b42bc8547002e000c093801324fe009c46a88d7119e24c4647889716be25b42b08b29238e04340998730804f2fe493f854724ce347415184cf0f36254c3f680250a02143428782bf12ae0eb47fc8b29043a4b5444a4025801235c468788e11e424a8200bc009001a0ecc2a386b308da0c5c06a80fd08ae179c00d8507004a2cac6bf8bf910e6238446a88cf0cfa19fc39a893102ea15842af81670052005c0134029801a002407e8d7f119e20a409683d506b60a0c0168453023606ba013c00d001203f4096879712a625dc4ab8dbb00f50096004800d0766141c2f385470d6611b418b80fd025a18ac01388d5119e23646478b5f10ea2f5c0868735004a005e014879f15e6218400b800d0012141c07e84d504c215140a084a6805300246dd8118804b00242838b5f0e6a20a4315862d09aa011c012884712ae36ec08d80cd02c9009e00680fd0c5618b426a85e707661acc09682a3004a009c00b8118804f00243cb85070a8e009c439888511c22f5c086873513ba48d44ab40278012) (ReplayFast.packedGroup 6 0x46e496982d324e2153c0ed89d909aa16bc0c5401780560304012801305aa002c01b8457040a478c00b92c7117e2dfc5d78d7f03ba089c5ce86ab1f861ebc4bb911d04563a244ea402b807a36b2012c1510856004a011c80304f5005e2d785ad13ad004e00b80130311006e24a80548027004400985c91b9600e200bc0110026172401740138022005c012803500e604b406a83b3017604bc00d80d7025a01cc6d184970926120c00988e116fe00b4001892e8027046403984df025e02ec09681b3019200ac09380030026008c2a7892f05fe03f446a84470892323c063402b819206cc0c3809f062e137c359802d0fbe2014578827b05fe1e7c3cc878b0fe21edc01980b71d6a3b1c224808f02b20b6401587930a0e045404a857b019900b62f385590d662dfc42a802b088a141c37f402b805a00ac12b8144806b005c8c986b30022156400b8025006a12544f98055120e293c51089d905a601fc2d788bf117a23240c58b7f16be1e1c27184e10a6614fc0828d7111d618ba01ac0172326005c01284950d6627cc52789d90b5e1bb446288bd0fc62d7c56981b313b216bc02a83170946127c50588d10ee206d4067879f131a354a012c017004a0622016c6350056088c0a2819b0c8a1a3411b4025802e464c00b8025092a4b4c4f98055120e293c1698a0b05f214f40e982a10afe062a012d2d9002f004401a8073025a03541d980bb004a04bc00b801b825604640c3853c802f00d400880d5004a0ecc056812f01760354096807301ba16c400d81270006004c2a7802d11c623846478b7f0f4245fc8e18017252600ea016c07308da0354096845700ae046200dc12f002203742d8831701aa04b403985590d66179c00d850709aa046402888e311c2239c2508c93191e2dfc42a8b2b10ea2bc415182750dfe0c0417f862f0dce0f7492c8350804b067405d83b3025a01cc2ac86b3005a036c0dd8233024e000c00993350a9e238c4708c8f16fe1e8415187432386005c01d89530fce22347908025174a0dfc2e3402d817604b4039845708da046411981270006004c2a78bf900ae238c4708c93019a2dfc3d082a30e86470c00b803b005a011c3f3834b1e4201243e1405797f2153c0d980c91342021417f8799002e235446b87fd019a225c739803b010207ac16c826a802f0a8c3a18016806b0044359803d00ae00d45468043140a28cc4f582d300fe16bc0c584e309c2010c51988bf16fe03ac45e8ad3118a2c045d78a8d13d616bc169892b0ab2291c50e8067019e1ad40b1862f05d2044a01ac03d00ae004402f8077117a2d7c01a88bd16be081424f92a2806b272432f80350129015e55591f7007a0c5c02b805f117a2d7c4628b01040a127c0fc81231479015e00d801100ae238c5cf805f8dda127c0fc85af1479015e28380518c6a025432f92f902ee0b8201ec01126be00442eb8039926a48aa00bd1c30f25004600b81a3000a02c4003803700e6005c08591f311b221d446b8cfd11aa24c4467862109aa0354096814f08ae0044095815d1126059c01c812702f2258450780f508a611443b787730f5620ac09480510a8a10d406f403980ba042c01c80bb045a054201cc5e7006e01cc8f988cf1052235c67e88d5191e24c43108d17080200a406d809b09120f541a08b1b132100a673292bd25fa47fc0af4011800a01cc05880d5002e042c3108007006e47cc46a817511ae33f449888cf025a0c5c008812702f23bbc834845308a2059c3b787f101ba313c626866704890046002814f016203540038017021600440a880bb0bce0c5c03980b1021600dc8f988d502ea1cac08c80dd005206740548180805347cc46b8cfd0c423134627821711aa324c49882450fe21f5440a889b07ce1a1413b805f060900460398621006e47cc46a88d7112e33f449884570d52345c0b38011024e069c0cc4011806e01cc26a862123e6235449888d719fa233c41483170a8e4b6c3548d171962323c20085e701ba10dc09283590021005e0028073000e00dc26a80d5016204b40a784570d66002c00181ab039e03f446d844b08a611443c380db085604ac0ae80f5034205b40b7816712ee1dbc3fa87ab00a2331a003c0050162001c00b81a3025601cc0ae80d5021601cc1d98621055223544678b5f033e236c3c3832311ae33f44988197067e04b406e8c4f0cde1e8c3ec83e70079005e01c800700ee0014039815d076602c40a7801700de053c00280b10766001c03b8039002e04ac050812b076606b403b807302ba0354236802901d6235446d87fd19261e1c02b812700e2143408c8169028e021c2958ae312b5015e2ce8073025a015a01ec53d023100a6306803d0005005e039815d01aa005c47188e10ffa2dfc0988028814306ec0384017825606b405d81b30b46151c039815d01aa115c00b80eb11aa24c4050812700262c2c4d08b27219e0bec64589570aca1fa40b7816703b1028601a80710255005e039812d0006156c00b85010a0e02d415e807b899e0682037c8e116fe06e401481270c1a00f201cc00700ee0014039815d0766035401c806f11c201ea037c0b116fe06e4037812680f700140038077007204ac1d980d5016201cc0378003024e06ac075927f11b61e1c06e813b02d2056a038c0c3023101be0958073025a00f43068193025e174402bcf050232))) (q (q (ReplayFast.packedGroup 6 0x112c012801f11aa235c3fe8c931076323c0668cfd00ce08ac8748c2f0aa2154c06e837f092200b412787a301661f444b9827b02e6160483f402d81ba058405880bb021601cc30686270c5215dc016809706ae1f4c11a842f0f2200c41d5402d82c205cc02c8570803f0054004803700e60004095801f05a900962a38025055100ae00482d5002a046405d8003021601cc000815d025604b40e1803700520bdc09381b701d6153c33088d5019a03ec647807508a609046ba8f2101d21faa00ac02d00ca000c016804d0056002416a8045218223145808149006e22fc0c787a10b4e02bc01982cf05a200a40d2807d002a35d4229829b0ede0c640b240338002070c01681490056011416a8003009a430445e8ad321d2231458085a7015e2c1435a8041006606940bf80151aea02341bd403380520022016c0031e26002416a802b05a600040e18013006d00ae00080691452000c5168a070b4e070c55a88bf0f42002416a88c516022dfc07788ff017a00dc08087930fce00b45158029005500b6330861102a619dc6ba81d88057000404e40298002000c02e8028804b032c4674015918a2c040228003034a05fc0bd85830299004e26a818a80172e2c379849d0ffa324c04c80e5049a02e440f40098006000402d800900e604b406a812b02ba042c05d8669023205a414b86f312fa024c22c84cf08ca035a004c05b0002070c004800100060644005400980b600040e180090002000c4fd8585037e27fa004c0010006016c0e18f130dda22fc5d78b9f173a127c0454007833e00aa000c0190002062400380370006004c008800902a20c2c8018f1706da0ef409a82c30b9a014c1f68082802700040c480070012004428e80a2801300040048011000202b400080bb0006042c03980130402049a009c007026e400c1b689351e5a00b2003c001000e002606b800102ad001e0a880030002001c004801300f20054001810b01ba04bc2e1843700e62ffc099860d05ee3fac0819002802b000400183b30232042c06e843701aa04b4039865f0272009480184d50a0e0e248828dfd077e06f488a813d0305004e0038009014e0542007c5cd004a04d447e40098002000c1d9810b01aa04b403980bb0cd2004c09782030012036c62a88e311c223946498c8f16fe33f476082a301de1f143c98797135e03344b98118801311b400180010026042c05d8203025e0ecc33480070ab2035409680730232061c0e88141060200d406b809f0926061c334801511c623846478b7f1d82325c07781710aa2003c00440158cd206cc01987a3002a20dc46a8c8f04b100d600181c48013137c33480090c4e10d409940098cd21e4c4a98797006620bc4718c8f001235d44b34033819207840d989568027000406a80730006042c05d80dd033a0ecc334812d062e046401980bb021603742d48437025a01cc47188e111ca324c5bf8cfd00260a8c07781cd0f8a269a019c5a9086e19a406481e103660254048879f0a6607cc09988a70c4e18a45bf82a30f25005e37680bd117e22f45bf8baf16be2b4c0778b9d03c206d401340139b7a3dd2000c11d1556004c00c8001002e003601b8dad20060ef41b68b67126a0fac00640179556006400b9134804b400c0fb83bc80433fac02740178042000c02d801706261bb200bc8bf117a2dfc5d78b5f15a62e74012802f002d008600c8021026d00be83d81b5005703bc15180ff12ae4ad44a94021802600840004027a69204045da40218b9a0c7200bc29f141100560778171023e254a009c01703aa005c759801719560c5c00b8013004200dc26a8027052a080c08081cb031618a416d8ab5117a2b4c46287e3117e2ebc101831709460052010c4a30041009e00192de802f2aac01580610292000c00b81df008a359c0178005004e2314580804d231e01f4604802c805f01840ef8027000601146b388c51602013445e8ad3030e09ec055820300b606a4083858b0a022d94087402b862e030400b8021006e070426a8025005627842e081cb0c1a18445428aab005b099c18592470e9e327c65f402b8006005c0e08d67117a2b4c46287e3117e2ebc18b80c100420b5401b84d5004a080c0c582db039618a408080158e56127c5048b9d0f361e5c40d878f0066275c0c3922d175a005413d402580060e32010c05b0382000c0108e6d03d227ec4ff848b020e46640df88c5004a22f2010c1c1004200b4245802a805b284c4f089010b82074405e88bd019e2d7c06480ff18b2189c27081ca8057070400182031ace19a40df88c5117a041c012ccfd16022d7c286850f0cd2127c29c804b03e61e8c5798187106e0962010c1c100062a1c50b89e51ace16bc0c3922d118a22f4067830105fe1f8c5808b5f031a1e8c4c6878f00da06c200bc11d0027004c01b84d505aa00640028003092a0cb478986ed039622fc3068baf18ce400c04987748027016c00c819d062e000c24f8f13147a29043768669037e231445e810719fa2d7c29c81f2801701140df804c800700640a880210026002c00b81270176153c039802502ba000c16a80370022076c07a80d70047024c63340179556005c010c01100261a3c0104017955604dc0098025001600ac00b8069029201f402280270b5e061c03f88c5117a2c04569802322bd005e015802500260b540058037002e) (ReplayFast.packedGroup 4 0x40e180050ab200242bc80070b7e28d4504890305f2002a009c00f00064b5a007c01505a6002400081c3000a003c2ce8dcb0aea058403d8460801f003c01b8001038600541698012801f016c00780010386001400a801f000e16742df8a0912060be44aa81610ae218340444007803e0054169800103861bb445f88bd11922dfc5d78b5f0f0e2e7408b8006801f00040e180050012003c012801700b50096014900304860db41de81d708c1005e00081c3000a002400a85590af2000c00780170626067400f85bf1412240c17c853d131225540aa87fd00c6207c072401f8e5600541698001038600142ac80090af2000c48f92a7142e2624379853d0ffa324c7e59047049a14ac40f80c50171005e39580150002070c00186ed002e2e7c9ad400f8002070c0028009002a0b4c001800f0626400c0c58b0506da133c75b4017802a0b4c00081c30dda062c45f88bd119213745bf8baf16be1e1c0778269022e067c01340158006000451680150b7e287a00ac0010386000c37688bf145a2dfc00a8a07002e28cc04e8001000628b40148d951455005600081c300061bb445f8a2d16fe22f45698b5f11fe00dc519802f140d002600a80bb0006042c00485a901b9002600482d5002a046405d800302160004095812d00e6070c01b802b01b6)) (q (ReplayFast.packedGroup 3 0x35403984d50046050a001c72b000600140858001025603540968073001215e408c816900221bcc4c485590ffa324c0728821103e2dfc5af80eb003a03bc0cf80e101e2189c07b8bb4800b0b54003801b000e0104002848f007d001600081c3000a001c004800b0086009401b400b8012001c0a480010386000c02680410b7e1bb445e8ad316be01a417c8cb3012205f436b4007801e368c00081c3000a00240098007001616fc0068a468017001c0098009001e0054169800103860014376818b117e2dfc07590f10c1a002c01b84d914a21a647f5806a801718342678009000629648f684d90041001e009800f002a) (ReplayFast.packedGroup 0 0xc80050312001400880030766046401b80010256)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314775 : (runProg 6 (evenMask 217) (s2314775,get4 s2314775 0) p2314775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h44 h48 h58 h59 h64 h89 h93 h100
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u29 := (R u93 Z1428 93)
  have u108 := (R u44 Z2223 44)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have good : Claims4 f s2314775 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u70 Z1095 70),(R Z4060 u90 90),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u7 Z1965 7),Z2742⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3783,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1375,Z4151,Z1375,Z1375⟩,(R (R Z2222 u105 105) u123 123),Z2829⟩,⟨⟨(R u70 Z668 70),Z3914,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1553,Z2382,(R u57 Z3111 57)⟩,⟨⟨Z902,(R Z3986 u91 91),Z902,Z902⟩,Z1763,Z2607,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3615,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1130 7),Z4091,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u71 Z2002 71),Z2764⟩,⟨⟨Z443,Z3824,Z443,Z443⟩,⟨Z1391,Z4167,Z1391,Z1391⟩,(R u48 (R u44 Z2241 44) 48),Z2847⟩,⟨⟨(R u7 Z704 7),Z3932,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1609 u64 64),Z2422,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z956,Z4006,Z956,Z956⟩,(R u44 Z1810 44),Z2649,Z3384⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3665,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1178,(R Z4109 u100 100),Z1178,Z1178⟩,(R (R Z2063 u100 100) u112 112),Z2786⟩,⟨⟨Z527,Z3860,Z527,Z527⟩,(R u93 Z1462 93),Z2317,(R Z2884 u64 64)⟩,⟨⟨(R u48 Z752 48),(R Z3950 u91 91),(R u48 Z752 48),(R u48 Z752 48)⟩,(R u1 Z1647 1),(R u48 Z2450 48),Z3247⟩,⟨⟨Z987,Z4023,Z987,Z987⟩,Z1886,Z2665,Z3460⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3725,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1210,Z4127,Z1210,Z1210⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2807⟩,⟨⟨(R u93 Z616 93),Z3882,(R u93 Z616 93),(R u93 Z616 93)⟩,(R Z1506 u29 29),(R u48 Z2343 48),Z2910⟩,⟨⟨Z845,Z3970,Z845,Z845⟩,Z1707,(R Z2563 u58 58),Z3305⟩,⟨⟨(R u93 Z1039 93),Z4042,(R u93 Z1039 93),(R u93 Z1039 93)⟩,(R u6 Z1924 6),(R Z2697 u100 100),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3577,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1102 70),(R (R Z4065 u91 91) u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u7 Z1973 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3789,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1379,Z4155,Z1379,Z1379⟩,(R u48 (R u44 Z2228 44) 48),Z2834⟩,⟨⟨(R u70 Z677 70),Z3918,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u93 Z1563 93),(R u48 Z2386 48),Z3158⟩,⟨⟨Z911,(R Z3992 u100 100),Z911,Z911⟩,Z1786,(R Z2618 u59 59),Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3620,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1146 71),Z4096,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2011,Z2768⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3828,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,Z1418,Z2276,Z2854⟩,⟨⟨(R u71 Z717 71),Z3936,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1613 u64 64),(R Z2429 u112 112),(R Z3210 u122 122)⟩,⟨⟨Z964,Z4010,Z964,Z964⟩,(R u44 Z1816 44),Z2653,Z3390⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3675,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1187,Z4113,Z1187,Z1187⟩,(R u57 Z2074 57),Z2791⟩,⟨⟨Z556,Z3864,Z556,Z556⟩,(R u93 (R u89 Z1471 89) 93),(R Z2326 u125 125),Z2889⟩,⟨⟨Z766,(R Z3956 u100 100),Z766,Z766⟩,(R u1 Z1655 1),(R u57 Z2493 57),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z996,Z4028,Z996,Z996⟩,Z1895,Z2674,Z3479⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3735,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1290 u25 25),Z4131,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R (R Z2168 u105 105) u122 122),Z2811⟩,⟨⟨(R u6 Z635 6),Z3886,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u93 Z1516 93),Z2360,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨Z856,Z3974,Z856,Z856⟩,Z1724,Z2579,(R Z3314 u112 112)⟩,⟨⟨(R u6 Z1060 6),Z4046,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u70 Z1938 70),Z2703,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3602,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u7 Z1113 7),(R Z4070 u91 91),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u7 Z1978 7),Z2755⟩,⟨⟨(R u1 Z383 1),Z3801,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1383,Z4159,Z1383,Z1383⟩,(R u44 Z2232 44),Z2838⟩,⟨⟨(R u7 Z688 7),Z3922,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u93 Z1575 93),Z2394,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z921,Z3996,Z921,Z921⟩,(R Z1796 u100 100),Z2627,Z3357⟩⟩,⟨⟨⟨Z162,Z3639,Z162,Z162⟩,⟨(R u71 Z1153 71),Z4100,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u48 Z2019 48),Z2777⟩,⟨⟨Z484,Z3833,Z484,Z484⟩,(R (R Z1422 u90 90) u91 91),Z2297,Z2858⟩,⟨⟨(R u71 Z726 71),Z3942,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1634,(R Z2433 u112 112),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z976,Z4014,Z976,Z976⟩,Z1866,Z2657,Z3417⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3691,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1193,Z4118,Z1193,Z1193⟩,(R u57 Z2081 57),Z2796⟩,⟨⟨(R Z577 u108 108),Z3874,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1493,(R u48 Z2330 48),Z2897⟩,⟨⟨(R Z789 u112 112),Z3960,(R Z789 u112 112),(R Z789 u112 112)⟩,(R u65 Z1673 65),(R u57 Z2502 57),Z3291⟩,⟨⟨Z1001,(R Z4032 u90 90),Z1001,Z1001⟩,Z1905,Z2680,Z3491⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3758,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1294 u25 25) u58 58),Z4136,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z2181,Z2815⟩,⟨⟨(R u6 Z647 6),Z3904,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1533 u90 90),Z2365,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z866,Z3978,Z866,Z866⟩,(R Z1741 u100 100),(R (R Z2589 u113 113) u122 122),Z3318⟩,⟨⟨(R u6 Z1071 6),(R (R Z4051 u90 90) u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u70 Z1946 70),Z2722,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3610,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u7 Z1122 7),(R Z4074 u91 91),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u71 Z1994 71),Z2759⟩,⟨⟨Z431,Z3817,Z431,Z431⟩,⟨Z1387,Z4163,Z1387,Z1387⟩,(R u44 Z2237 44),Z2843⟩,⟨⟨(R u7 Z697 7),Z3928,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1589,Z2401,Z3198⟩,⟨⟨(R (R Z948 u81 81) u91 91),Z4002,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1803,(R (R Z2644 u113 113) u123 123),Z3376⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3651,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1163,(R Z4104 u100 100),Z1163,Z1163⟩,Z2034,Z2782⟩,⟨⟨Z507,Z3841,Z507,Z507⟩,(R u93 Z1456 93),Z2302,Z2878⟩,⟨⟨(R u71 Z732 71),Z3946,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1638,(R u48 (R u44 Z2440 44) 48),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z981,Z4019,Z981,Z981⟩,Z1879,Z2661,Z3441⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3703,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1200,Z4122,Z1200,Z1200⟩,Z2124,Z2802⟩,⟨⟨Z584,Z3878,Z584,Z584⟩,Z1499,Z2335,Z2906⟩,⟨⟨(R u1 Z802 1),Z3966,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1696,Z2541,Z3297⟩,⟨⟨(R (R Z1025 u5 5) u29 29),Z4037,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R u6 Z1915 6),Z2688,Z3501⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3775,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4147,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2820⟩,⟨⟨(R u6 Z653 6),(R Z3908 u90 90),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1541,(R Z2377 u112 112),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R (R Z895 u81 81) u90 90),Z3982,(R (R Z895 u81 81) u90 90),(R (R Z895 u81 81) u90 90)⟩,Z1746,Z2594,Z3323⟩,⟨⟨(R u70 Z1086 70),(R Z4056 u90 90),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u70 Z1951 70),Z2726,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u70 Z1097 70),(R Z4061 u90 90),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u7 Z1967 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3784,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1376,Z4152,Z1376,Z1376⟩,(R u48 (R u44 Z2224 44) 48),Z2830⟩,⟨⟨(R u70 Z670 70),(R Z3915 u100 100),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1555 u29 29),(R u48 Z2383 48),(R u57 Z3116 57)⟩,⟨⟨Z903,Z3989,Z903,Z903⟩,Z1768,Z2610,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3616,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1139 71),Z4092,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u71 Z2003 71),Z2765⟩,⟨⟨Z460,Z3825,Z460,Z460⟩,Z1392,(R u48 (R u44 Z2242 44) 48),Z2849⟩,⟨⟨(R u7 Z706 7),Z3933,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1610 u64 64),Z2424,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z958,Z4007,Z958,Z958⟩,Z1812,Z2650,Z3385⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3666,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1181,(R Z4110 u100 100),Z1181,Z1181⟩,(R u57 Z2067 57),Z2787⟩,⟨⟨Z528,Z3861,Z528,Z528⟩,(R u93 (R u89 Z1465 89) 93),(R (R Z2323 u105 105) u125 125),(R Z2885 u64 64)⟩,⟨⟨(R u48 Z755 48),Z3953,(R u48 Z755 48),(R u48 Z755 48)⟩,(R u1 Z1649 1),(R u48 (R u44 Z2453 44) 48),Z3257⟩,⟨⟨Z990,Z4025,Z990,Z990⟩,Z1889,Z2666,Z3467⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3726,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1212,Z4128,Z1212,Z1212⟩,(R (R Z2165 u105 105) u108 108),Z2808⟩,⟨⟨(R u93 Z622 93),Z3883,(R u93 Z622 93),(R u93 Z622 93)⟩,(R u93 Z1509 93),(R u48 Z2345 48),Z2911⟩,⟨⟨Z847,Z3971,Z847,Z847⟩,Z1710,(R Z2565 u58 58),Z3308⟩,⟨⟨(R u93 Z1045 93),Z4043,(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R u6 Z1925 6),(R Z2698 u100 100),Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3579,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u70 Z1103 70),(R Z4066 u91 91),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u7 Z1974 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3792,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1380,Z4156,Z1380,Z1380⟩,(R u48 (R u44 Z2229 44) 48),Z2835⟩,⟨⟨(R u70 Z679 70),Z3919,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u93 Z1564 93),(R u48 Z2388 48),Z3168⟩,⟨⟨Z913,Z3993,Z913,Z913⟩,Z1789,(R Z2619 u59 59),Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3632,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1148 71),Z4097,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u48 Z2013 48),Z2770⟩,⟨⟨Z474,Z3829,Z474,Z474⟩,Z1419,Z2278,Z2855⟩,⟨⟨(R u71 Z720 71),Z3937,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1614,(R Z2430 u112 112),Z3211⟩,⟨⟨Z972,Z4011,Z972,Z972⟩,Z1822,Z2654,Z3412⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3677,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1189,Z4114,Z1189,Z1189⟩,(R u57 Z2076 57),Z2792⟩,⟨⟨Z574,Z3866,Z574,Z574⟩,(R (R u93 Z1478 93) u125 125),(R (R Z2327 u105 105) u125 125),Z2890⟩,⟨⟨Z771,Z3957,Z771,Z771⟩,(R u1 Z1658 1),(R u57 Z2496 57),(R Z3261 u125 125)⟩,⟨⟨Z998,Z4029,Z998,Z998⟩,(R Z1900 u69 69),Z2675,Z3481⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3737,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1291 u25 25) u58 58),Z4133,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R (R Z2169 u108 108) u122 122),Z2812⟩,⟨⟨(R u6 Z638 6),Z3900,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u93 Z1517 93),Z2361,Z3052⟩,⟨⟨Z858,Z3975,Z858,Z858⟩,Z1725,Z2583,(R Z3315 u112 112)⟩,⟨⟨(R u6 Z1063 6),Z4047,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1940 70),Z2704,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3603,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1116 7),(R Z4071 u91 91),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u71 Z1988 71),Z2756⟩,⟨⟨Z421,Z3803,Z421,Z421⟩,⟨Z1384,Z4160,Z1384,Z1384⟩,(R u48 (R u44 Z2234 44) 48),Z2839⟩,⟨⟨(R u7 Z691 7),Z3925,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u93 Z1576 93),Z2396,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z924,Z3997,Z924,Z924⟩,(R Z1797 u100 100),(R (R Z2641 u113 113) u123 123),Z3372⟩⟩,⟨⟨⟨Z163,Z3641,Z163,Z163⟩,⟨(R u71 Z1155 71),Z4101,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u48 Z2022 48),Z2779⟩,⟨⟨Z490,Z3835,Z490,Z490⟩,(R (R Z1423 u90 90) u91 91),Z2299,Z2859⟩,⟨⟨(R u71 Z727 71),Z3943,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1635,(R u48 (R u44 Z2436 44) 48),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z977,Z4015,Z977,Z977⟩,Z1869,Z2658,Z3424⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3696,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1194,Z4119,Z1194,Z1194⟩,(R u57 Z2083 57),Z2797⟩,⟨⟨(R Z578 u108 108),Z3875,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1494,(R u48 Z2331 48),Z2898⟩,⟨⟨(R Z790 u112 112),Z3961,(R Z790 u112 112),(R Z790 u112 112)⟩,(R u65 Z1679 65),(R u57 Z2503 57),Z3292⟩,⟨⟨Z1003,(R Z4033 u91 91),Z1003,Z1003⟩,(R u6 Z1909 6),Z2682,Z3495⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3759,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1327,Z4137,Z1327,Z1327⟩,Z2185,Z2817⟩,⟨⟨(R u6 Z648 6),Z3905,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1534,Z2372,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z868,Z3979,Z868,Z868⟩,(R Z1742 u100 100),(R Z2590 u113 113),Z3319⟩,⟨⟨(R u6 Z1073 6),(R Z4052 u90 90),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u70 Z1947 70),Z2723,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3611,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u7 Z1124 7),(R Z4075 u91 91),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u71 Z1997 71),Z2760⟩,⟨⟨Z433,Z3818,Z433,Z433⟩,⟨Z1388,Z4164,Z1388,Z1388⟩,(R u44 Z2238 44),Z2844⟩,⟨⟨(R u7 Z700 7),Z3929,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1590,Z2419,Z3199⟩,⟨⟨(R (R Z950 u81 81) u91 91),Z4003,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,(R u44 Z1804 44),(R (R Z2646 u113 113) u123 123),Z3378⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3654,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1170,(R Z4106 u100 100),Z1170,Z1170⟩,Z2040,Z2783⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3854,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,(R u93 Z1457 93),Z2304,(R Z2880 u64 64)⟩,⟨⟨Z735,(R Z3947 u90 90),Z735,Z735⟩,Z1639,(R u48 (R u44 Z2442 44) 48),(R Z3237 u59 59)⟩,⟨⟨Z982,(R Z4020 u100 100),Z982,Z982⟩,Z1880,Z2662,Z3443⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3706,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1202,Z4123,Z1202,Z1202⟩,Z2126,Z2803⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3879,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1500,Z2337,Z2907⟩,⟨⟨(R u1 Z804 1),Z3967,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1699,Z2554,Z3299⟩,⟨⟨(R (R Z1028 u5 5) u29 29),Z4038,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,(R u6 Z1918 6),Z2691,Z3505⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3776,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4148,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2821⟩,⟨⟨(R u70 Z661 70),(R Z3909 u91 91),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1543,(R Z2378 u112 112),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R (R Z896 u81 81) u90 90),(R Z3983 u90 90),(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,Z1749,Z2595,Z3325⟩,⟨⟨(R u70 Z1089 70),(R Z4057 u90 90),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1952,Z2729,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3574,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u70 Z1099 70),(R Z4062 u90 90),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u7 Z1968 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3786,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1377,Z4153,Z1377,Z1377⟩,(R u44 Z2225 44),Z2832⟩,⟨⟨(R u70 Z674 70),(R Z3916 u100 100),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1558 u29 29),(R u48 Z2384 48),(R u57 Z3117 57)⟩,⟨⟨Z905,Z3990,Z905,Z905⟩,Z1783,(R Z2615 u59 59),Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3617,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1142 71),Z4093,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u71 Z2004 71),Z2766⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3826,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,Z1393,(R u44 Z2243 44),Z2850⟩,⟨⟨Z709,Z3934,Z709,Z709⟩,(R Z1611 u64 64),Z2425,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z960,Z4008,Z960,Z960⟩,(R u44 Z1813 44),Z2651,Z3386⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3668,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1184,(R Z4111 u100 100),Z1184,Z1184⟩,(R u57 Z2070 57),Z2788⟩,⟨⟨(R u44 Z531 44),Z3862,(R u44 Z531 44),(R u44 Z531 44)⟩,(R u93 (R u89 Z1466 89) 93),(R Z2324 u105 105),Z2886⟩,⟨⟨(R u48 Z758 48),Z3954,(R u48 Z758 48),(R u48 Z758 48)⟩,(R u1 Z1650 1),(R (R u48 Z2459 48) u64 64),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z992,Z4026,Z992,Z992⟩,Z1890,Z2667,Z3472⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3727,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1214,Z4129,Z1214,Z1214⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2809⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3884,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u93 Z1510 93),Z2346,(R u57 Z2923 57)⟩,⟨⟨Z849,Z3972,Z849,Z849⟩,Z1715,(R Z2566 u58 58),(R Z3311 u112 112)⟩,⟨⟨(R (R Z1053 u69 69) u81 81),Z4044,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1926,(R Z2699 u100 100),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3598,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1105,(R Z4067 u91 91),Z1105,Z1105⟩,(R u7 Z1976 7),Z2753⟩,⟨⟨(R u1 Z377 1),Z3794,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1381,Z4157,Z1381,Z1381⟩,(R u48 (R u44 Z2230 44) 48),Z2836⟩,⟨⟨Z682,Z3920,Z682,Z682⟩,Z1569,(R u48 Z2390 48),Z3178⟩,⟨⟨Z916,Z3994,Z916,Z916⟩,(R Z1794 u100 100),(R Z2620 u59 59),Z3352⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨(R u71 Z1150 71),Z4098,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u48 Z2016 48),Z2771⟩,⟨⟨Z477,Z3830,Z477,Z477⟩,Z1420,Z2287,Z2856⟩,⟨⟨(R u71 Z721 71),Z3938,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1620,(R Z2431 u112 112),Z3227⟩,⟨⟨Z973,Z4012,Z973,Z973⟩,Z1852,Z2655,Z3413⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3689,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1190,Z4116,Z1190,Z1190⟩,(R u57 Z2078 57),Z2793⟩,⟨⟨(R Z575 u108 108),Z3868,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1481,(R (R Z2328 u105 105) u125 125),Z2893⟩,⟨⟨Z777,Z3958,Z777,Z777⟩,(R u1 Z1659 1),(R u57 Z2497 57),(R Z3262 u123 123)⟩,⟨⟨Z999,Z4030,Z999,Z999⟩,(R Z1901 u69 69),Z2677,Z3488⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3739,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4134,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z2170,Z2813⟩,⟨⟨(R u6 Z641 6),Z3902,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1522,Z2362,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z860,Z3976,Z860,Z860⟩,Z1727,Z2586,(R Z3316 u112 112)⟩,⟨⟨(R u6 Z1065 6),(R (R Z4048 u90 90) u91 91),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u70 Z1941 70),Z2712,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3606,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1118 7),(R Z4072 u91 91),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u71 Z1991 71),Z2757⟩,⟨⟨Z424,Z3805,Z424,Z424⟩,⟨Z1385,Z4161,Z1385,Z1385⟩,(R u48 (R u44 Z2235 44) 48),Z2840⟩,⟨⟨(R u7 Z694 7),Z3926,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1585 u91 91),Z2398,(R Z3183 u58 58)⟩,⟨⟨Z931,Z3998,Z931,Z931⟩,Z1800,(R (R Z2642 u113 113) u123 123),Z3373⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3644,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u71 Z1156 71),(R Z4102 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u48 Z2025 48),Z2780⟩,⟨⟨Z493,Z3837,Z493,Z493⟩,(R (R Z1425 u90 90) u91 91),Z2300,Z2863⟩,⟨⟨(R u71 Z729 71),Z3944,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1636,(R u48 Z2437 48),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z978,(R Z4016 u90 90),Z978,Z978⟩,(R Z1874 u5 5),Z2659,Z3425⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3697,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1196,Z4120,Z1196,Z1196⟩,Z2086,Z2800⟩,⟨⟨(R Z579 u108 108),Z3876,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1496,(R u48 Z2332 48),Z2899⟩,⟨⟨(R u1 Z795 1),Z3962,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2505 57),Z3294⟩,⟨⟨Z1004,Z4035,Z1004,Z1004⟩,(R u6 Z1912 6),Z2684,Z3498⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3762,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1339,Z4138,Z1339,Z1339⟩,(R Z2196 u59 59),Z2818⟩,⟨⟨(R u6 Z650 6),Z3906,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1539,Z2374,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z884,Z3980,Z884,Z884⟩,Z1744,(R (R Z2591 u113 113) u122 122),Z3320⟩,⟨⟨(R u6 Z1074 6),(R Z4053 u90 90),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u70 Z1949 70),Z2724,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1127 7),(R Z4076 u91 91),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u71 Z1999 71),Z2761⟩,⟨⟨Z437,Z3820,Z437,Z437⟩,⟨Z1389,Z4165,Z1389,Z1389⟩,(R u44 Z2239 44),Z2845⟩,⟨⟨(R u7 Z701 7),Z3930,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1592,Z2420,Z3200⟩,⟨⟨Z951,Z4004,Z951,Z951⟩,(R u44 Z1807 44),Z2647,Z3380⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3661,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1172,(R Z4107 u100 100),Z1172,Z1172⟩,(R (R Z2059 u100 100) u112 112),Z2784⟩,⟨⟨(R (R Z524 u73 73) u91 91),Z3858,(R (R Z524 u73 73) u91 91),(R (R Z524 u73 73) u91 91)⟩,(R u93 (R u89 Z1459 89) 93),Z2306,(R Z2881 u64 64)⟩,⟨⟨Z739,(R Z3948 u90 90),Z739,Z739⟩,Z1640,(R u48 Z2444 48),Z3245⟩,⟨⟨Z984,Z4021,Z984,Z984⟩,Z1883,Z2663,Z3445⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3710,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1204,Z4125,Z1204,Z1204⟩,(R Z2142 u58 58),Z2805⟩,⟨⟨(R u93 Z609 93),Z3880,(R u93 Z609 93),(R u93 Z609 93)⟩,(R Z1502 u29 29),Z2339,Z2908⟩,⟨⟨(R u1 Z808 1),Z3968,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1701,Z2560,Z3301⟩,⟨⟨(R u93 Z1032 93),Z4039,(R u93 Z1032 93),(R u93 Z1032 93)⟩,(R u6 Z1921 6),(R Z2694 u100 100),Z3508⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3778,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1347 u59 59),Z4149,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2823⟩,⟨⟨(R u70 Z664 70),(R Z3910 u91 91),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1544,(R Z2379 u112 112),(R u57 Z3106 57)⟩,⟨⟨Z898,(R Z3984 u90 90),Z898,Z898⟩,Z1752,Z2598,Z3327⟩,⟨⟨(R u70 Z1091 70),(R Z4058 u90 90),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1958,Z2730,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3575,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u70 Z1100 70),(R Z4064 u91 91),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u7 Z1971 7),(R Z2750 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3787,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1378,Z4154,Z1378,Z1378⟩,(R u44 Z2227 44),Z2833⟩,⟨⟨(R u70 Z676 70),Z3917,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u93 Z1562 93),(R u48 Z2385 48),(R u57 Z3122 57)⟩,⟨⟨Z907,(R Z3991 u100 100),Z907,Z907⟩,Z1784,(R Z2616 u59 59),Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3619,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1144 71),Z4095,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2005,Z2767⟩,⟨⟨(R (R Z471 u73 73) u90 90),Z3827,(R (R Z471 u73 73) u90 90),(R (R Z471 u73 73) u90 90)⟩,Z1395,(R u44 Z2247 44),Z2853⟩,⟨⟨(R u71 Z714 71),Z3935,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1612 u64 64),Z2427,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z962,Z4009,Z962,Z962⟩,(R u44 Z1814 44),Z2652,Z3388⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3670,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1186,(R Z4112 u100 100),Z1186,Z1186⟩,(R u57 Z2072 57),Z2790⟩,⟨⟨Z554,Z3863,Z554,Z554⟩,(R u93 Z1468 93),(R (R Z2325 u105 105) u125 125),Z2887⟩,⟨⟨Z760,(R Z3955 u100 100),Z760,Z760⟩,(R u1 Z1653 1),(R u57 Z2490 57),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z993,Z4027,Z993,Z993⟩,Z1892,Z2673,Z3477⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3733,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1280,Z4130,Z1280,Z1280⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2810⟩,⟨⟨Z633,Z3885,Z633,Z633⟩,(R u93 Z1511 93),Z2348,(R u57 Z2926 57)⟩,⟨⟨Z854,Z3973,Z854,Z854⟩,Z1716,(R Z2567 u58 58),(R Z3313 u112 112)⟩,⟨⟨Z1057,Z4045,Z1057,Z1057⟩,(R u70 Z1935 70),Z2700,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3599,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1110,(R Z4068 u91 91),Z1110,Z1110⟩,(R u7 Z1977 7),Z2754⟩,⟨⟨(R u1 Z379 1),Z3795,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1382,Z4158,Z1382,Z1382⟩,(R u44 Z2231 44),Z2837⟩,⟨⟨Z686,Z3921,Z686,Z686⟩,Z1570,(R u48 Z2392 48),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z919,Z3995,Z919,Z919⟩,(R Z1795 u100 100),Z2626,Z3353⟩⟩,⟨⟨⟨Z161,Z3635,Z161,Z161⟩,⟨(R u71 Z1152 71),Z4099,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z2017,Z2776⟩,⟨⟨Z480,Z3831,Z480,Z480⟩,Z1421,Z2294,Z2857⟩,⟨⟨(R u71 Z723 71),Z3940,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1622,(R Z2432 u112 112),Z3231⟩,⟨⟨Z975,Z4013,Z975,Z975⟩,Z1860,Z2656,Z3415⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3690,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1191,Z4117,Z1191,Z1191⟩,(R u57 Z2080 57),Z2794⟩,⟨⟨(R Z576 u108 108),Z3873,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1492,Z2329,Z2896⟩,⟨⟨(R Z787 u112 112),Z3959,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u65 Z1670 65),(R u57 Z2499 57),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z1000,Z4031,Z1000,Z1000⟩,(R Z1902 u69 69),Z2678,Z3489⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3756,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4135,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u44 Z2177 44),Z2814⟩,⟨⟨(R u6 Z644 6),Z3903,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1523,Z2363,Z3096⟩,⟨⟨Z863,Z3977,Z863,Z863⟩,Z1736,(R (R Z2588 u113 113) u122 122),Z3317⟩,⟨⟨(R u6 Z1069 6),(R Z4050 u90 90),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u70 Z1944 70),Z2721,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3608,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1120 7),(R Z4073 u91 91),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u71 Z1993 71),Z2758⟩,⟨⟨Z427,Z3806,Z427,Z427⟩,⟨Z1386,Z4162,Z1386,Z1386⟩,(R u48 (R u44 Z2236 44) 48),Z2841⟩,⟨⟨(R u7 Z695 7),Z3927,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1587,Z2399,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z945 u81 81) u91 91),Z4001,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,(R u44 Z1801 44),(R Z2643 u113 113),Z3375⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3645,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1158,(R Z4103 u100 100),Z1158,Z1158⟩,(R u48 Z2028 48),Z2781⟩,⟨⟨Z496,Z3839,Z496,Z496⟩,(R u93 (R u89 Z1455 89) 93),Z2301,Z2869⟩,⟨⟨(R u71 Z730 71),Z3945,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1637,(R u48 Z2439 48),(R Z3235 u64 64)⟩,⟨⟨Z979,(R Z4017 u91 91),Z979,Z979⟩,(R Z1875 u5 5),Z2660,Z3427⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3699,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1198,Z4121,Z1198,Z1198⟩,Z2117,Z2801⟩,⟨⟨Z580,Z3877,Z580,Z580⟩,Z1497,(R u48 Z2333 48),Z2903⟩,⟨⟨(R u1 Z798 1),Z3965,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1693,(R u57 Z2506 57),Z3295⟩,⟨⟨Z1017,(R Z4036 u100 100),Z1017,Z1017⟩,(R u6 Z1914 6),Z2686,Z3500⟩⟩,⟨⟨⟨Z315,Z3763,Z315,Z315⟩,⟨(R (R Z1344 u25 25) u59 59),Z4139,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2214,Z2819⟩,⟨⟨(R u6 Z651 6),(R Z3907 u90 90),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1540,(R Z2376 u112 112),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R (R Z892 u81 81) u90 90),Z3981,(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,(R Z1745 u100 100),(R (R Z2592 u113 113) u122 122),Z3321⟩,⟨⟨(R u6 Z1077 6),(R Z4054 u90 90),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u70 Z1950 70),Z2725,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3614,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1129 7),(R Z4090 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u71 Z2000 71),Z2762⟩,⟨⟨Z440,Z3823,Z440,Z440⟩,⟨Z1390,Z4166,Z1390,Z1390⟩,(R u48 (R u44 Z2240 44) 48),Z2846⟩,⟨⟨(R u7 Z703 7),Z3931,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1595,Z2421,Z3204⟩,⟨⟨Z952,Z4005,Z952,Z952⟩,(R u44 Z1808 44),Z2648,Z3382⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3663,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1176,(R Z4108 u100 100),Z1176,Z1176⟩,(R (R Z2062 u100 100) u112 112),Z2785⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z3859,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,(R u93 (R u89 Z1460 89) 93),Z2311,(R Z2883 u64 64)⟩,⟨⟨(R u48 Z749 48),(R Z3949 u91 91),(R u48 Z749 48),(R u48 Z749 48)⟩,(R u1 Z1644 1),(R u48 (R u44 Z2448 44) 48),Z3246⟩,⟨⟨Z986,Z4022,Z986,Z986⟩,Z1884,Z2664,Z3446⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3719,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1207,Z4126,Z1207,Z1207⟩,Z2161,Z2806⟩,⟨⟨Z610,Z3881,Z610,Z610⟩,(R Z1505 u29 29),(R u48 Z2341 48),Z2909⟩,⟨⟨(R Z814 u25 25),Z3969,(R Z814 u25 25),(R Z814 u25 25)⟩,Z1705,(R Z2562 u58 58),Z3303⟩,⟨⟨Z1034,Z4041,Z1034,Z1034⟩,(R u6 Z1923 6),(R Z2696 u100 100),Z3509⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3780,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1348 u25 25) u59 59),Z4150,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R (R Z2221 u108 108) u123 123),Z2824⟩,⟨⟨(R u70 Z667 70),Z3913,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1552,(R Z2381 u112 112),(R u57 Z3110 57)⟩,⟨⟨Z900,(R Z3985 u91 91),Z900,Z900⟩,Z1754,Z2601,Z3328⟩,⟨⟨(R u70 Z1093 70),(R Z4059 u90 90),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u7 Z1962 7),Z2736,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314775 ok2314775)
