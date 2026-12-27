import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 140754468831420) (lf 286725) (lf 286725)) (node (lf 57727649128457) (lf 15033491552) (lf 57727649128457) (lf 57727649128457)) (lf 1613893) (lf 1826911)) (node (node (lf 139273) (lf 3482023) (lf 139273) (lf 139273)) (node (lf 11879702695) (lf 100066832859176) (lf 11879702695) (lf 11879702695)) (lf 12175328513094859710530) (lf 13134568226422339960868)) (node (node (lf 101715631349897) (lf 3424579) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614297241) (lf 139651399532616) (lf 136901614297241) (lf 136901614297241)) (lf 8265082710607389065360) (lf 59930564976683)) (node (node (lf 87046201075363972919820304) (lf 3473791) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 69823216672799) (lf 136903762043093) (lf 140203773485231))) (node (node (node (lf 565253) (lf 140754603065566) (lf 565253) (lf 565253)) (node (lf 8560118009301034123400) (lf 11274616849) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 43435608825923) (lf 123710025195727)) (node (node (lf 1237139) (lf 3178773) (lf 1237139) (lf 1237139)) (node (lf 132504104607919) (lf 105565330604086) (lf 132504104607919) (lf 132504104607919)) (lf 6241755211) (lf 1612349146650951718)) (node (node (lf 102814874558611) (lf 3408215) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371881811994) (lf 16107880534) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 12544200349672429617172) (lf 68726792478821)) (node (node (lf 2886000675) (lf 12214902838) (lf 2886000675) (lf 2886000675)) (lf 140200551833759) (lf 8265118743802991411352) (lf 132507191877809))) (node (node (node (lf 7379382255801213173892) (lf 141304359002361) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167022243) (lf 15033171985) (lf 129205167022243) (lf 129205167022243)) (lf 8486466154191170060422) (lf 8265145767599913156766)) (node (node (lf 1237015) (lf 3391779) (lf 1237015) (lf 1237015)) (node (lf 103366442385556) (lf 117660227125306) (lf 103366442385556) (lf 103366442385556)) (lf 1695823) (lf 57731273269289)) (node (node (lf 14832345243) (lf 3424613) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311931) (lf 136354475212896) (lf 68723839311931) (lf 68723839311931)) (lf 12617996333166656798742) (lf 132507057823949)) (node (node (lf 125905692598437) (lf 15301910628) (lf 125905692598437) (lf 125905692598437)) (lf 96718788228420168508112928) (lf 14967070875) (lf 991333))) (node (node (node (lf 918828892453732484) (lf 141303956250849) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12685025453) (lf 92369177608216) (lf 12685025453) (lf 12685025453)) (lf 119311039013061) (lf 123710025179345)) (node (node (lf 7895918115861830975622) (lf 3359031) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 66524816023607) (lf 126456722931776) (lf 66524816023607) (lf 66524816023607)) (lf 16040714439) (lf 132506789388489)) (node (node (lf 12819112095) (lf 3424633) (lf 12819112095) (lf 12819112095)) (node (lf 16980091053) (lf 138554169589866) (lf 16980091053) (lf 16980091053)) (lf 66526963769431) (lf 69826438324271)) (node (node (lf 127004935774371) (lf 11274616839) (lf 127004935774371) (lf 127004935774371)) (lf 7121298999747529801888) (lf 139103053766869) (lf 140754200363224)))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678582280) (lf 15436144742) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125907840311491) (lf 53332690001999)) (node (node (lf 1187977) (lf 3178765) (lf 1187977) (lf 1187977)) (node (lf 12819226795) (lf 116559507521576) (lf 12819226795) (lf 12819226795)) (lf 129206375243971) (lf 130307497435301)) (node (node (lf 7969822186296669536392) (lf 3424585) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416524441) (lf 125358553464916) (lf 12416524441) (lf 12416524441)) (lf 1761493) (lf 1630362445917274154)) (node (node (lf 123708011454623) (lf 1105925) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117051) (lf 136903762043081) (lf 9372026984762366017710))) (node (node (node (lf 1613957) (lf 140203706269886) (lf 1613957) (lf 1613957)) (node (lf 58826892337187) (lf 12482723857) (lf 58826892337187) (lf 58826892337187)) (lf 56630151028807) (lf 140202833862871)) (node (node (lf 10182728842672787832836) (lf 3375385) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132504104607913) (lf 119858981978166) (lf 132504104607913) (lf 132504104607913)) (lf 7315628109) (lf 131407143297191)) (node (node (lf 120409073901723) (lf 3539287) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559963) (lf 123159932829786) (lf 105016045559963) (lf 105016045559963)) (lf 14832804037) (lf 68726792478765)) (node (node (lf 11476983971) (lf 12885991488) (lf 11476983971) (lf 11476983971)) (lf 9371810785588751483038) (lf 52233044189211) (lf 141303419347153))) (node (node (node (lf 630801) (lf 141304358969585) (lf 630801) (lf 630801)) (node (lf 1417261) (lf 15435874321) (lf 1417261) (lf 1417261)) (lf 48933166964805) (lf 9371950412022486253726)) (node (node (lf 47830836387863) (lf 3309863) (lf 47830836387863) (lf 47830836387863)) (node (lf 1396146674501730326) (lf 126456320278586) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 7449747535) (lf 66527500509225)) (node (node (lf 12684861589) (lf 3457383) (lf 12684861589) (lf 12684861589)) (node (lf 106115557187741) (lf 128658162139236) (lf 106115557187741) (lf 106115557187741)) (lf 14564384919) (lf 139104127590605)) (node (node (lf 1368103) (lf 1966085) (lf 1368103) (lf 1368103)) (lf 141300197744829) (lf 53332555817045) (lf 827477))) (node (node (node (lf 9961593105864873607174) (lf 9482770506747171569856) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906349229) (lf 109961363914776) (lf 15906349229) (lf 15906349229)) (lf 128106595131529) (lf 123709890961617)) (node (node (lf 18143619768341) (lf 3506487) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737953443865) (lf 138551351017536) (lf 35737953443865) (lf 35737953443865)) (lf 53331750412361) (lf 128108474212521)) (node (node (lf 14966579355) (lf 3539321) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244535) (lf 17047617662) (lf 35738356244535) (lf 35738356244535)) (lf 66526426882073) (lf 140203907735787)) (node (node (lf 127005338427555) (lf 12483354682) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933327044768) (lf 139103322218709) (lf 1153058409375531192)))) (node (node (node (node (lf 1335443) (lf 1720445434923302974) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 16643981319) (lf 128105521160359) (lf 128105521160359)) (lf 125908377215173) (lf 52232909938767)) (node (node (lf 1204243) (lf 3326221) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 125355600674856) (lf 16040583343) (lf 16040583343)) (lf 129207314768067) (lf 129757741613220)) (node (node (lf 50031738724379) (lf 3342667) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184553) (lf 136353669906516) (lf 136902151184553) (lf 136902151184553)) (lf 1794263) (lf 130307900137643)) (node (node (lf 123708011454617) (lf 1187845) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117039) (lf 123709622493337) (lf 9372022478413690945710))) (node (node (node (lf 581639) (lf 70927023841345) (lf 581639) (lf 581639)) (node (lf 10994736874783114616866) (lf 13422362641) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127007083520195) (lf 122610245099727)) (node (node (lf 10268876947) (lf 3490073) (lf 10268876947) (lf 10268876947)) (node (lf 12685090981) (lf 128655075131446) (lf 12685090981) (lf 12685090981)) (lf 15906480331) (lf 1071984270166769830)) (node (node (lf 981886983818403986) (lf 3375457) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 104466222637226) (lf 16107913306) (lf 104466222637226) (lf 104466222637226)) (lf 121510599237781) (lf 132507057873101)) (node (node (lf 55528088969251) (lf 14228168788) (lf 55528088969251) (lf 55528088969251)) (lf 35738356162593) (lf 1558297154291458074) (lf 141303419117745))) (node (node (node (lf 1417361) (lf 141304358904001) (lf 1417361) (lf 1417361)) (node (lf 4094042157) (lf 1966097) (lf 4094042157) (lf 4094042157)) (lf 99135754527527676485861384) (lf 106389051217826615441096736)) (node (node (lf 47832447049751) (lf 3457321) (lf 47832447049751) (lf 47832447049751)) (node (lf 104465954168998) (lf 138550948364346) (lf 104465954168998) (lf 104465954168998)) (lf 14027448523) (lf 128108608659625)) (node (node (lf 1302559) (lf 3457387) (lf 1302559) (lf 1302559)) (node (lf 16980091067) (lf 139653278580836) (lf 16980091067) (lf 16980091067)) (lf 122609976533143) (lf 8855504637150434525356)) (node (node (lf 56628003282983) (lf 16912449541) (lf 56628003282983) (lf 56628003282983)) (lf 106115691323553) (lf 68725718605909) (lf 8658034745))) (node (node (node (lf 1302663) (lf 3162371) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 123155503644696) (lf 3288719399) (lf 3288719399)) (lf 8560226109437932765320) (lf 123709622460577)) (node (node (lf 84628054252200188107210760) (lf 3522875) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953526455) (lf 119860189937736) (lf 12953526455) (lf 12953526455)) (lf 132505178595533) (lf 136904835670185)) (node (node (lf 8191210140627843104918) (lf 3391869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956087) (lf 66526426865737) (lf 132507192058063)) (node (node (lf 8486285992611741450374) (lf 13422878792) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5033746499) (lf 139103053717709) (lf 8389500989)))) (node (node (node (node (lf 1089541) (lf 141304358887647) (lf 1089541) (lf 1089541)) (node (lf 6789194545579406164104) (lf 17046683655) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670170696942895236) (lf 69825364451359)) (node (node (lf 10134659219) (lf 3293455) (lf 10134659219) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 136350717116456) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1053962173398212802) (lf 1612349146718330950)) (node (node (lf 10404368998033204142098) (lf 3375445) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1531963) (lf 123159664394326) (lf 1531963) (lf 1531963)) (lf 1794195) (lf 1071986469458493610)) (node (node (lf 8265006124671624741008) (lf 10201636888) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551866551) (lf 136904298930377) (lf 141303419363561))) (node (node (node (lf 1630343) (lf 70926889590881) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 14362001425) (lf 129205167038635) (lf 129205167038635)) (lf 127008023044291) (lf 140202699612319)) (node (node (lf 117108525703317) (lf 3277083) (lf 117108525703317) (lf 117108525703317)) (node (lf 12617973924) (lf 139650191573046) (lf 12617973924) (lf 12617973924)) (lf 14832738501) (lf 57731273498697)) (node (node (lf 6241361947) (lf 3514795) (lf 6241361947) (lf 6241361947)) (node (lf 104466155389082) (lf 125359358771296) (lf 104466155389082) (lf 104466155389082)) (lf 1761367) (lf 130307900350637)) (node (node (lf 11611185315) (lf 14630821978) (lf 11611185315) (lf 11611185315)) (lf 96718788228421268288241712) (lf 122610379350171) (lf 9445818464107209818288))) (node (node (node (lf 1679493) (lf 141304224751809) (lf 1679493) (lf 1679493)) (node (lf 11611234469) (lf 16912449553) (lf 11611234469) (lf 11611234469)) (lf 119311039013063) (lf 106390194929469984315408416)) (node (node (lf 118209782161559) (lf 3457325) (lf 118209782161559) (lf 118209782161559)) (node (lf 104465886920854) (lf 117660629778496) (lf 104465886920854) (lf 104465886920854)) (lf 13893198023) (lf 136904835915977)) (node (node (lf 6375596055) (lf 3482023) (lf 6375596055) (lf 6375596055)) (node (lf 12953559197) (lf 138553901154406) (lf 12953559197) (lf 12953559197)) (lf 48934106603593) (lf 69826438324327)) (node (node (lf 56628540203047) (lf 1187847) (lf 56628540203047) (lf 56628540203047)) (lf 141300197728441) (lf 123709890978005) (lf 141303956185305))) (node (node (node (lf 1695903) (lf 3227907) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 16107372568) (lf 7449468967) (lf 7449468967)) (lf 1663051) (lf 9445746397716005126304)) (node (node (lf 119307280507017) (lf 3440961) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288719529) (lf 128656283091016) (lf 106115288719529) (lf 106115288719529)) (lf 123709085556937) (lf 9150666052578913616040)) (node (node (lf 53330676293663) (lf 3359103) (lf 53330676293663) (lf 53330676293663)) (lf 34638576148511) (lf 53332287234073) (lf 140203773485287)) (node (node (lf 1384489) (lf 14362402902) (lf 1384489) (lf 1384489)) (lf 1614019) (lf 9298167940976811344028) (lf 141304224653501))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140754468700348) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89462576903014139050622984) (lf 15301640199) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55530236715075) (lf 53332690034775)) (node (node (lf 270353) (lf 3514795) (lf 270353) (lf 270353)) (node (lf 12819243183) (lf 102265856147496) (lf 12819243183) (lf 12819243183)) (lf 12175328519692063694914) (lf 130307766132933)) (node (node (lf 6789122479188201341064) (lf 3178821) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526441) (lf 117661971955796) (lf 12953526441) (lf 12953526441)) (lf 8855378520966094717072) (lf 61030076604459)) (node (node (lf 88521357631641) (lf 3506559) (lf 88521357631641) (lf 88521357631641)) (lf 106115691405495) (lf 119311441764505) (lf 140203773452495))) (node (node (node (lf 1122437) (lf 140754603065534) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034107016) (lf 11275477032) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47833655337027) (lf 140202833862875)) (node (node (lf 1269907) (lf 3195157) (lf 1269907) (lf 1269907)) (node (lf 106114751766697) (lf 109963377180726) (lf 106114751766697) (lf 106114751766697)) (lf 5436448837) (lf 131407277777095)) (node (node (lf 120409073885339) (lf 3424599) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414163272302936090) (lf 136353804124246) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 14832836821) (lf 59930565189709)) (node (node (lf 1306066984232058915) (lf 12482723845) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 7084410014100092207262) (lf 9150593986187843240088) (lf 141303419347177))) (node (node (node (lf 7379454313395251101828) (lf 141304359002353) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 837765199746654370) (lf 15033573472) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486466157489704943750) (lf 9371954918371161194654)) (node (node (lf 30238247673875) (lf 3522851) (lf 30238247673875) (lf 30238247673875)) (node (lf 1499191) (lf 119859250413626) (lf 1499191) (lf 1499191)) (lf 5436465227) (lf 66527500738633)) (node (node (lf 10805813397) (lf 3359079) (lf 10805813397) (lf 10805813397)) (node (lf 68723839311917) (lf 138553498501216) (lf 68723839311917) (lf 68723839311917)) (lf 1540282755446259734) (lf 132507057823917)) (node (node (lf 15369314469) (lf 15435874309) (lf 15369314469) (lf 15369314469)) (lf 106115691421881) (lf 14698504347) (lf 991317))) (node (node (node (lf 253969) (lf 141303956250817) (lf 253969) (lf 253969)) (node (lf 15906250925) (lf 100065759117336) (lf 15906250925) (lf 15906250925)) (lf 128107132035269) (lf 123710025179297)) (node (node (lf 7896026202252887867526) (lf 3408183) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772715033) (lf 128655746220096) (lf 31339772715033) (lf 31339772715033)) (lf 16040845519) (lf 132506789388457)) (node (node (lf 14966595743) (lf 3449251) (lf 14966595743) (lf 14966595743)) (node (lf 16980091037) (lf 139653681234026) (lf 16980091037) (lf 16980091037)) (lf 53332287348761) (lf 69826438291535)) (node (node (lf 100617059377319) (lf 11275395112) (lf 100617059377319) (lf 100617059377319)) (lf 9445602264933595545776) (lf 139103053766861) (lf 140754200363192)))) (node (node (node (node (lf 1204359) (lf 70927023726655) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678565896) (lf 15704342535) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 125908377182403) (lf 69825498701911)) (node (node (lf 1319057) (lf 3195149) (lf 1319057) (lf 1319057)) (node (lf 16040452267) (lf 117659019165736) (lf 16040452267) (lf 16040452267)) (lf 129207314784459) (lf 129757943210180)) (node (node (lf 7969822190145161576584) (lf 3457353) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622825) (lf 126458065109076) (lf 16711622825) (lf 16711622825)) (lf 1794261) (lf 1630363545428901930)) (node (node (lf 106113677893785) (lf 1089543) (lf 106113677893785) (lf 106113677893785)) (lf 106115691372719) (lf 136903762043033) (lf 8855513644349823500462))) (node (node (node (lf 73735) (lf 2105473) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 12483436602) (lf 58827831877675) (lf 58827831877675)) (lf 56630687899719) (lf 123710025162911)) (node (node (lf 10182981046450943836164) (lf 3408153) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7084346957107568115856) (lf 123157516910646) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14027432139) (lf 130857454854342)) (node (node (lf 120409073868947) (lf 3391835) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399583387) (lf 125358956118106) (lf 103916399583387) (lf 103916399583387)) (lf 14832803989) (lf 13429788191944442740780)) (node (node (lf 93469629776035) (lf 13422362629) (lf 93469629776035) (lf 93469629776035)) (lf 9371810785588483047582) (lf 51133398212635) (lf 132507057660081))) (node (node (node (lf 630829) (lf 141304358969569) (lf 630829) (lf 630829)) (node (lf 3288703019) (lf 15436226662) (lf 3288703019) (lf 3288703019)) (lf 40136939708425) (lf 1843297)) (node (node (lf 47832447000599) (lf 3375401) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437260579666835849238) (lf 128655343566906) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5302214727) (lf 132506789404901)) (node (node (lf 14832345237) (lf 3506535) (lf 14832345237) (lf 14832345237)) (node (lf 139101174472891) (lf 16107995236) (lf 139101174472891) (lf 139101174472891)) (lf 122610110881991) (lf 139104127590573)) (node (node (lf 30239321546787) (lf 1966213) (lf 30239321546787) (lf 30239321546787)) (lf 106115691389105) (lf 53332555817037) (lf 2039929))) (node (node (node (lf 1302673) (lf 9482770506746634698944) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 116558433779736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107668971721) (lf 141302345474265)) (node (node (lf 84626873552489231146975240) (lf 3522871) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524816023593) (lf 139650862661696) (lf 66524816023593) (lf 66524816023593)) (lf 53331750395977) (lf 136905372803273)) (node (node (lf 12819095703) (lf 3187075) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244527) (lf 138555109113976) (lf 35738356244527) (lf 35738356244527)) (lf 53332287332425) (lf 132507192090831)) (node (node (lf 127005875298467) (lf 12885426183) (lf 127005875298467) (lf 127005875298467)) (lf 9445602263833815416992) (lf 123709890928797) (lf 2072701)))) (node (node (node (node (lf 1597587) (lf 14093889002892771967038) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 16644104312) (lf 128104447402121) (lf 128104447402121)) (lf 125908377247941) (lf 69825364451415)) (node (node (lf 1543675923) (lf 3162383) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 126455112319016) (lf 1450033) (lf 1450033)) (lf 981897982156300482) (lf 1062977070777794724)) (node (node (lf 50029859659795) (lf 3178833) (lf 50029859659795) (lf 50029859659795)) (node (lf 136902151184537) (lf 138552693194836) (lf 136902151184537) (lf 136902151184537)) (lf 1761475) (lf 131407411765419)) (node (node (lf 7084274890716363292816) (lf 1089553) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117023) (lf 136903762026697) (lf 132507192107241))) (node (node (node (lf 1122439) (lf 70927023808609) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 13422960712) (lf 102816082665643) (lf 102816082665643)) (lf 127007486189767) (lf 140202699612375)) (node (node (lf 10537312403) (lf 3522841) (lf 10537312403) (lf 10537312403)) (node (lf 12685090965) (lf 16107618358) (lf 12685090965) (lf 12685090965)) (lf 14027432133) (lf 130857387475110)) (node (node (lf 981886983952621714) (lf 3408225) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 104466222637210) (lf 136354072559706) (lf 104466222637210) (lf 104466222637210)) (lf 119311307415701) (lf 132507057873069)) (node (node (lf 55528357437477) (lf 14362001413) (lf 55528357437477) (lf 55528357437477)) (lf 70922862567473) (lf 12765570287955624935450) (lf 9445818464107210014928))) (node (node (node (lf 1679505) (lf 141304358772929) (lf 1679505) (lf 1679505)) (node (lf 4094009381) (lf 1966225) (lf 4094009381) (lf 4094009381)) (lf 114912455614661) (lf 106390194929471084095537184)) (node (node (lf 84022336846697872777953286) (lf 3506473) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104465954168982) (lf 139650460008506) (lf 104465954168982) (lf 104465954168982)) (lf 14027448519) (lf 136905372803303)) (node (node (lf 2214846491) (lf 3178861) (lf 2214846491) (lf 2214846491)) (node (lf 139100906021037) (lf 128658296356966) (lf 139100906021037) (lf 139100906021037)) (lf 999917878962077846) (lf 9298240007368015970476)) (node (node (lf 56628540153895) (lf 16912523388) (lf 56628540153895) (lf 56628540153895)) (lf 141300197744801) (lf 68725987057749) (lf 8121032793))) (node (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 125354526933016) (lf 4228259887) (lf 4228259887)) (lf 8560262138234951729288) (lf 9445746397716005191888)) (node (node (lf 84628054252200188107194376) (lf 3350935) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639145) (lf 123158724870216) (lf 12416639145) (lf 12416639145)) (lf 123709085573321) (lf 9150666052579048063144)) (node (node (lf 1318945) (lf 3416479) (lf 1318945) (lf 1318945)) (lf 69823350956079) (lf 48933972287513) (lf 132507192058031)) (node (node (lf 8486322021408760414342) (lf 14227767303) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1450199766641705027) (lf 139103053717661) (lf 8389369917)))) (node (node (node (node (lf 73733) (lf 141304358887615) (lf 73733) (lf 73733)) (node (lf 8560118009301034123428) (lf 17046757502) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412670172895966150788) (lf 69825364418639)) (node (node (lf 10403094675) (lf 3326223) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 138549740404776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1679437) (lf 1612349146718330918)) (node (node (lf 87421711769747) (lf 3391829) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638710399003) (lf 125358687682646) (lf 34638710399003) (lf 34638710399003)) (lf 981902380739608722) (lf 129758144315562)) (node (node (lf 8265006124671490523280) (lf 11274616837) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551866543) (lf 136904298930329) (lf 132507192074449))) (node (node (node (lf 40134926082057) (lf 70926889590849) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082649251) (lf 14362484822) (lf 102816082649251) (lf 102816082649251)) (lf 127008023109831) (lf 140202699579599)) (node (node (lf 14295441557) (lf 3440927) (lf 14295441557) (lf 14295441557)) (node (lf 12617973908) (lf 105565599039546) (lf 12617973908) (lf 12617973908)) (lf 15906480325) (lf 57731273498665)) (node (node (lf 10805813403) (lf 3539297) (lf 10805813403) (lf 10805813403)) (node (lf 1548349) (lf 126458870415456) (lf 1548349) (lf 1548349)) (lf 1540282755513507910) (lf 139104127639757)) (node (node (lf 125905692565667) (lf 15033171973) (lf 125905692565667) (lf 125905692565667)) (lf 96718788228421268288241696) (lf 14832853195) (lf 9445818464106941382832))) (node (node (node (lf 1417373) (lf 141304224686305) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 16912621692) (lf 12684992683) (lf 12684992683)) (lf 128107132035271) (lf 123710025212121)) (node (node (lf 100615985488019) (lf 3440943) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 119859653066816) (lf 1515577) (lf 1515577)) (lf 14966972619) (lf 136904835915945)) (node (node (lf 86441664369572614550798358) (lf 3252619) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980123837) (lf 139653412798566) (lf 16980123837) (lf 16980123837)) (lf 66526426882133) (lf 61030076833871)) (node (node (lf 88858040197222780681601030) (lf 1187975) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197728433) (lf 123709890977997) (lf 141303956185273))) (node (node (node (lf 1695919) (lf 3350935) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 136349643374616) (lf 7449600047) (lf 7449600047)) (lf 58829979623499) (lf 9445746397715736690848)) (node (node (lf 101715631349909) (lf 3506497) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288719513) (lf 16107765832) (lf 106115288719513) (lf 106115288719513)) (lf 132505178579145) (lf 1925227)) (node (node (lf 53328528777241) (lf 3383707) (lf 53328528777241) (lf 53328528777241)) (lf 69823216705591) (lf 66526963769369) (lf 131407411994831)) (node (node (lf 26940786663461) (lf 14630469639) (lf 26940786663461) (lf 26940786663461)) (lf 13624729795) (lf 9298167940976811278492) (lf 141304224522429))))) (node (node (node (node (node (lf 1204357) (lf 139104060407996) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678582308) (lf 15301927012) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 97926090784102505085681668) (lf 69825498701915)) (node (node (lf 401425) (lf 3547567) (lf 401425) (lf 401425)) (node (lf 16040468655) (lf 105564391079976) (lf 16040468655) (lf 16040468655)) (lf 120410416455883) (lf 130307766132901)) (node (node (lf 7969714099905612644488) (lf 3375433) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953526425) (lf 119860995244116) (lf 12953526425) (lf 12953526425)) (lf 8855446076609906966672) (lf 1630363545496281162)) (node (node (lf 123705863954589) (lf 3539327) (lf 123705863954589) (lf 123705863954589)) (lf 106115691405487) (lf 136904298930391) (lf 140203773452463))) (node (node (node (lf 1220741) (lf 140754602934462) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 12214255633) (lf 1400875) (lf 1400875)) (lf 56629748359235) (lf 123710025195679)) (node (node (lf 1220629) (lf 3227925) (lf 1220629) (lf 1220629)) (node (lf 132503030833321) (lf 116560447045686) (lf 132503030833321) (lf 132503030833321)) (lf 6241787981) (lf 131407277777063)) (node (node (lf 102815008776339) (lf 3473751) (lf 102815008776339) (lf 102815008776339)) (node (lf 1414164371814563866) (lf 138552827412566) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 14564368581) (lf 59930565189677)) (node (node (lf 11208532131) (lf 12483338298) (lf 11208532131) (lf 11208532131)) (lf 9371810785588751548590) (lf 9150593986187843141784) (lf 132507057856721))) (node (node (node (lf 237585) (lf 141304359002337) (lf 237585) (lf 237585)) (node (lf 1053937981860438178) (lf 15301640209) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1646665) (lf 9371954918371161129118)) (node (node (lf 47830433718291) (lf 3162407) (lf 47830433718291) (lf 47830433718291)) (node (lf 1396149973103861798) (lf 123157785346106) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 5436465223) (lf 66527500738601)) (node (node (lf 12684894365) (lf 3408231) (lf 12684894365) (lf 12684894365)) (node (lf 12953559227) (lf 139653010145376) (lf 12953559227) (lf 12953559227)) (lf 14967054551) (lf 139104396091597)) (node (node (lf 15369347237) (lf 15436128358) (lf 15369347237) (lf 15369347237)) (lf 106115691421873) (lf 999920078253801626) (lf 1024101))) (node (node (node (lf 385041) (lf 141303956119745) (lf 385041) (lf 385041)) (node (lf 12684992677) (lf 102264782405656) (lf 12684992677) (lf 12684992677)) (lf 128107668906181) (lf 123710025113761)) (node (node (lf 7896026205551422750854) (lf 3424567) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524279136297) (lf 16107700288) (lf 66524279136297) (lf 66524279136297)) (lf 8781650092566125297862) (lf 136904835899593)) (node (node (lf 10671579287) (lf 3473785) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808194401632412) (lf 16644964472) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526426882121) (lf 69826438291503)) (node (node (lf 127005875314855) (lf 12214255623) (lf 127005875314855) (lf 127005875314855)) (lf 9445602264933595545760) (lf 139103053766813) (lf 140754200232120)))) (node (node (node (node (lf 1335431) (lf 1720445434923434078) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 1966087) (lf 128104447402149) (lf 128104447402149)) (lf 117111747322053) (lf 53332690001951)) (node (node (lf 1450129) (lf 3244301) (lf 1450129) (lf 1450129)) (node (lf 12819226791) (lf 119858042454056) (lf 12819226791) (lf 12819226791)) (lf 129206509461699) (lf 129757943210148)) (node (node (lf 7969822190145161560200) (lf 3490121) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622809) (lf 128657088397396) (lf 16711622809) (lf 16711622809)) (lf 1745091) (lf 131407546245323)) (node (node (lf 123705863938201) (lf 1106053) (lf 123705863938201) (lf 123705863938201)) (lf 106115691372703) (lf 123709622493385) (lf 9372026984762365821102))) (node (node (node (lf 188423) (lf 70927023841401) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 12885426193) (lf 58827831894059) (lf 58827831894059)) (lf 56630687883331) (lf 140202833862863)) (node (node (lf 10182981046451145187332) (lf 3424537) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8855234388183685070992) (lf 125356540198966) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13758980293) (lf 130857454854310)) (node (node (lf 837756402579759250) (lf 3440987) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911211163) (lf 126458467762266) (lf 105015911211163) (lf 105015911211163)) (lf 14295802005) (lf 132507057873125)) (node (node (lf 1351717) (lf 13422862408) (lf 1351717) (lf 1351717)) (lf 9371806279240076607646) (lf 52232909840411) (lf 141303419314385))) (node (node (node (lf 9887797121271134814212) (lf 141304358969537) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315234859) (lf 15704342545) (lf 7315234859) (lf 7315234859)) (lf 99135754527523827993837576) (lf 70925010214945)) (node (node (lf 47830836371475) (lf 3408169) (lf 47830836371475) (lf 47830836371475)) (node (lf 1396149973036613654) (lf 16107651130) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 7449731147) (lf 136904835916005)) (node (node (lf 14832607389) (lf 3539303) (lf 14832607389) (lf 14832607389)) (node (lf 12685107373) (lf 136354743648356) (lf 12685107373) (lf 12685107373)) (lf 14967038151) (lf 9298240007368016167116)) (node (node (lf 56627600613411) (lf 16643981317) (lf 56627600613411) (lf 56627600613411)) (lf 106115691389089) (lf 68725987057755) (lf 8658034793))) (node (node (node (lf 1433745) (lf 9482770504547611443392) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 117657945423896) (lf 1433647) (lf 1433647)) (lf 8560262142083443769540) (lf 123709890961569)) (node (node (lf 84628054252200188107210772) (lf 3391803) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524816023577) (lf 116561655005256) (lf 66524816023577) (lf 66524816023577)) (lf 12396576851988690042896) (lf 136905372803241)) (node (node (lf 14966579351) (lf 3219847) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244511) (lf 139654620758136) (lf 35738356244511) (lf 35738356244511)) (lf 66526963769429) (lf 132507192090799)) (node (node (lf 127005875364007) (lf 12886007872) (lf 127005875364007) (lf 127005875364007)) (lf 1597507) (lf 139103322218701) (lf 8658067565)))) (node (node (node (node (lf 1597603) (lf 14093889002892771967038) (lf 1597603) (lf 1597603)) (node (lf 128104984289445) (lf 16912449543) (lf 128104984289445) (lf 128104984289445)) (lf 7822338331541218279556) (lf 52232909938719)) (node (node (lf 1812127763) (lf 3211535) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622121) (lf 128654135607336) (lf 35737416622121) (lf 35737416622121)) (lf 1053955576194228418) (lf 1892455)) (node (node (lf 50031738740763) (lf 3211601) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614182553) (lf 139652204838996) (lf 136901614182553) (lf 136901614182553)) (lf 1761427) (lf 130857723322570)) (node (node (lf 8264866511433774596240) (lf 1187973) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911309487) (lf 119311307448473) (lf 141303419363565))) (node (node (node (lf 1237127) (lf 70927023808577) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 14227767313) (lf 102815948431523) (lf 102815948431523)) (lf 127008023060679) (lf 122610245099679)) (node (node (lf 14295408787) (lf 3195163) (lf 14295408787) (lf 14295408787)) (node (lf 12416491669) (lf 136351656640566) (lf 12416491669) (lf 12416491669)) (lf 14832771277) (lf 1908841)) (node (node (lf 1286173) (lf 3440993) (lf 1286173) (lf 1286173)) (node (lf 855787295844155546) (lf 138553095848026) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510330671253) (lf 139104127639781)) (node (node (lf 11342749859) (lf 14362386518) (lf 11342749859) (lf 11342749859)) (lf 70922862469153) (lf 1558297154224209946) (lf 9445818464107210014896))) (node (node (node (lf 1286277) (lf 141304224751857) (lf 1286277) (lf 1286277)) (node (lf 90673421238059478307651620) (lf 16643981329) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 119310502125765) (lf 106390194929471084095471648)) (node (node (lf 100615582834835) (lf 3522857) (lf 100615582834835) (lf 100615582834835)) (node (lf 101167352037526) (lf 109964048269376) (lf 101167352037526) (lf 101167352037526)) (lf 14966989007) (lf 132506789404873)) (node (node (lf 2080595991) (lf 3342701) (lf 2080595991) (lf 2080595991)) (node (lf 139100906021021) (lf 16108011622) (lf 139100906021021) (lf 139100906021021)) (lf 1777753) (lf 9298240007367613317292)) (node (node (lf 30239724199971) (lf 17046683653) (lf 30239724199971) (lf 30239724199971)) (lf 106115557171377) (lf 68725987057741) (lf 8121032761))) (node (node (node (lf 1695879) (lf 3195139) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 126454038577176) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443769480) (lf 8302034753247350751392)) (node (node (lf 119307280507029) (lf 3375425) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416639129) (lf 125357748158536) (lf 12416639129) (lf 12416639129)) (lf 132505178595529) (lf 8855486620552901755048)) (node (node (lf 35736342749209) (lf 3441021) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956063) (lf 66526426865689) (lf 140203907735759)) (node (node (lf 8486322024707362447494) (lf 14228185172) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 13356277955) (lf 9298167940976811344076) (lf 14020102025498287898684)))) (node (node (node (node (lf 172037) (lf 141304358756543) (lf 172037) (lf 172037)) (node (lf 8560081976655523119240) (lf 10200743953) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8412670172896167501956) (lf 69825364418591)) (node (node (lf 1220755) (lf 3391763) (lf 1220755) (lf 1220755)) (node (lf 132503030849709) (lf 139649252048936) (lf 132503030849709) (lf 132503030849709)) (lf 5436448843) (lf 1612345848116068390)) (node (node (lf 102815008792731) (lf 3424597) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064422427) (lf 126458199326806) (lf 33539064422427) (lf 33539064422427)) (lf 1744981) (lf 130857655943338)) (node (node (lf 1335331) (lf 11275378728) (lf 1335331) (lf 1335331)) (lf 140200551866527) (lf 136903761928345) (lf 141303419363537))) (node (node (node (lf 110512261243017) (lf 70926889394241) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204361715875) (lf 14630469649) (lf 129204361715875) (lf 129204361715875)) (lf 7896134315035445444742) (lf 140202699579551)) (node (node (lf 14295474325) (lf 3522847) (lf 14295474325) (lf 14295474325)) (node (lf 12349374612) (lf 109963645616186) (lf 12349374612) (lf 12349374612)) (lf 15906611405) (lf 66527500755017)) (node (node (lf 10537361557) (lf 3375461) (lf 10537361557) (lf 10537361557)) (node (lf 35738222026797) (lf 128657893703776) (lf 35738222026797) (lf 35738222026797)) (lf 1540282755513507862) (lf 139104127639725)) (node (node (lf 15369281699) (lf 15033475168) (lf 15369281699) (lf 15369281699)) (lf 96718788228421268288176160) (lf 14832853147) (lf 9445818463007429755056))) (node (node (node (lf 1679517) (lf 141304224686273) (lf 1679517) (lf 1679517)) (node (lf 15906218155) (lf 17046683665) (lf 15906218155) (lf 15906218155)) (lf 128107668906183) (lf 123710025212113)) (node (node (lf 118209782145171) (lf 3178801) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558569) (lf 123158187999296) (lf 35737953558569) (lf 35737953558569)) (lf 16040714443) (lf 128108608430249)) (node (node (lf 10805829787) (lf 3375481) (lf 10805829787) (lf 10805829787)) (node (lf 139101174472877) (lf 16108044394) (lf 139101174472877) (lf 139101174472877)) (lf 48934106603545) (lf 61030076833839)) (node (node (lf 88859811120685952352403462) (lf 10200743943) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 141300197728417) (lf 139103322218715) (lf 141303956054201))) (node (node (node (lf 927837191354318982) (lf 3416479) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 91277957943850287122169894) (lf 138548666662936) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 58829979639883) (lf 9445746396616225063072)) (node (node (lf 119307817394325) (lf 3522881) (lf 119307817394325) (lf 119307817394325)) (node (lf 136902151184567) (lf 136352864600136) (lf 136902151184567) (lf 136902151184567)) (lf 132506252353741) (lf 61030211084363)) (node (node (lf 53330676293661) (lf 3408255) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705583) (lf 66526426767385) (lf 131407411994799)) (node (node (lf 26940786663433) (lf 14630838362) (lf 26940786663433) (lf 26940786663433)) (lf 1630403) (lf 9298154428528259072156) (lf 139104127525053))))) (node (node (node (node (node (lf 1335429) (lf 1153060608667254972) (lf 1335429) (lf 1335429)) (node (lf 89464347826474012186542088) (lf 15435874311) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 125907571876035) (lf 53332690034719)) (node (node (lf 663569) (lf 3383707) (lf 663569) (lf 663569)) (node (lf 11745452199) (lf 109962437656616) (lf 11745452199) (lf 11745452199)) (lf 129206509478091) (lf 128108474179749)) (node (node (lf 7969822190145161576596) (lf 3408201) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711688377) (lf 123159530176596) (lf 16711688377) (lf 16711688377)) (lf 8855446076609906933904) (lf 1630363545496281130)) (node (node (lf 123705863954585) (lf 57349) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405471) (lf 123709622509721) (lf 9372026984762366017742))) (node (node (node (lf 1351813) (lf 1153061708313116862) (lf 1351813) (lf 1351813)) (node (lf 32438613270563) (lf 12215001142) (lf 32438613270563) (lf 32438613270563)) (lf 47834058006599) (lf 123710025162959)) (node (node (lf 46731190542357) (lf 3211543) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607917) (lf 117659958689846) (lf 132504104607917) (lf 132504104607917)) (lf 7315529805) (lf 128108608413863)) (node (node (lf 120407194820755) (lf 3490135) (lf 120407194820755) (lf 120407194820755)) (node (lf 105016045559979) (lf 139652339056726) (lf 105016045559979) (lf 105016045559979)) (lf 14564368533) (lf 68726792478797)) (node (node (lf 11476967587) (lf 12885426181) (lf 11476967587) (lf 11476967587)) (lf 9371810785588751548574) (lf 1794139) (lf 132507057856689))) (node (node (node (lf 368657) (lf 141304359002305) (lf 368657) (lf 368657)) (node (lf 1053944579064430763) (lf 15302008932) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 44535120453701) (lf 9371954918370892693662)) (node (node (lf 30238650343447) (lf 3227943) (lf 30238650343447) (lf 30238650343447)) (node (lf 1396149973103861782) (lf 125356808634426) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 6376005711) (lf 57731139051561)) (node (node (lf 14832378013) (lf 3424615) (lf 14832378013) (lf 14832378013)) (node (lf 106115557187757) (lf 126459138850916) (lf 106115557187757) (lf 106115557187757)) (lf 14564384967) (lf 139104396091565)) (node (node (lf 8412490009117514285188) (lf 15704342533) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691421857) (lf 1810525) (lf 1024085))) (node (node (node (lf 647185) (lf 141303419248833) (lf 647185) (lf 647185)) (node (lf 15906218149) (lf 105563317338136) (lf 15906218149) (lf 15906218149)) (lf 119310502109321) (lf 141302345490593)) (node (node (lf 1253401) (lf 3473719) (lf 1253401) (lf 1253401)) (node (lf 66524279136281) (lf 136352327729216) (lf 66524279136281) (lf 66524279136281)) (lf 1712209) (lf 136904835899561)) (node (node (lf 12819095707) (lf 3506553) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 16913399932) (lf 1564735) (lf 1564735)) (lf 48934106505241) (lf 132507192090855)) (node (node (lf 100617059360931) (lf 12214919222) (lf 100617059360931) (lf 100617059360931)) (lf 9445602264933595480224) (lf 123709890928845) (lf 136904768684216)))) (node (node (node (node (lf 1597575) (lf 1720445434923434046) (lf 1597575) (lf 1597575)) (node (lf 101716705222823) (lf 1966215) (lf 101716705222823) (lf 101716705222823)) (lf 125907840344261) (lf 69825498701903)) (node (node (lf 1712273) (lf 3260685) (lf 1712273) (lf 1712273)) (node (lf 16040452263) (lf 123156577386536) (lf 16040452263) (lf 16040452263)) (lf 129207314800843) (lf 127558718357668)) (node (node (lf 1269787) (lf 3195211) (lf 1269787) (lf 1269787)) (node (lf 106115288604825) (lf 16107864148) (lf 106115288604825) (lf 106115288604825)) (lf 1745043) (lf 131407546245291)) (node (node (lf 123708011454621) (lf 139269) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117047) (lf 136904298930389) (lf 9372026984762097385646))) (node (node (node (lf 319495) (lf 70927023841377) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 12886089792) (lf 58827831861283) (lf 58827831861283)) (lf 56630687948871) (lf 140202833862815)) (node (node (lf 86321931657363) (lf 3473689) (lf 86321931657363) (lf 86321931657363)) (node (lf 8855301943827497320592) (lf 126456051843126) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832738507) (lf 127558852591782)) (node (node (lf 981871590655615122) (lf 3318163) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855787295844155546) (lf 128657491050586) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510599237829) (lf 139104396091627)) (node (node (lf 24741763391523) (lf 14227767301) (lf 24741763391523) (lf 24741763391523)) (lf 1581121) (lf 1558297154291458122) (lf 132506789224625))) (node (node (node (lf 1286289) (lf 141304358904033) (lf 1286289) (lf 1286289)) (node (lf 3288703013) (lf 15704662122) (lf 3288703013) (lf 3288703013)) (lf 99135754527527676485877768) (lf 106390194929471084095537232)) (node (node (lf 47832446984211) (lf 3424553) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091751) (lf 136351925076026) (lf 105015777091751) (lf 105015777091751)) (lf 7449862223) (lf 128108608659657)) (node (node (lf 8117414157133615939732) (lf 3391851) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685107357) (lf 138553766936676) (lf 12685107357) (lf 12685107357)) (lf 14967038103) (lf 9298240007368016167084)) (node (node (lf 30239724216359) (lf 16644087928) (lf 30239724216359) (lf 30239724216359)) (lf 141300197744825) (lf 53332555816989) (lf 8658034777))) (node (node (node (lf 1695889) (lf 9482761497348356702400) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 119856968712216) (lf 3288719403) (lf 3288719403)) (lf 7969930299079227113608) (lf 141302345474257)) (node (node (lf 84628054252196339615170568) (lf 3440955) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279021593) (lf 117661166649416) (lf 66524279021593) (lf 66524279021593)) (lf 12396644407632502292496) (lf 132506789159081)) (node (node (lf 14966841503) (lf 3375485) (lf 14966841503) (lf 14966841503)) (node (lf 69823350956091) (lf 139654889193596) (lf 69823350956091) (lf 69823350956091)) (lf 53332287332377) (lf 140203907735783)) (node (node (lf 6715398561535624495238) (lf 13422362631) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5033730115) (lf 139103322218653) (lf 8389501021)))) (node (node (node (node (lf 873787397950718084) (lf 1720444884026638398) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104447385737) (lf 16912539772) (lf 128104447385737) (lf 128104447385737)) (lf 8412634141899923931268) (lf 69825364451407)) (node (node (lf 1234000593027235859) (lf 3244303) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 35737416605737) (lf 16107503656) (lf 35737416605737) (lf 35737416605737)) (lf 1053962173263995074) (lf 61029942616135)) (node (node (lf 50031738707987) (lf 3342673) (lf 50031738707987) (lf 50031738707987)) (node (lf 9150449853405433495704) (lf 119861129461846) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1794243) (lf 130857723322538)) (node (node (lf 8265006124671624773776) (lf 10200743941) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911309471) (lf 136903762026649) (lf 132507192107217))) (node (node (node (lf 1368199) (lf 70927023611969) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 14228267092) (lf 129204227498147) (lf 129204227498147)) (lf 127007486173379) (lf 140202699612367)) (node (node (lf 10537345173) (lf 3244315) (lf 10537345173) (lf 10537345173)) (node (lf 12684927125) (lf 138550679928886) (lf 12684927125) (lf 12684927125)) (lf 15906513101) (lf 66527500755045)) (node (node (lf 2214830107) (lf 3490145) (lf 2214830107) (lf 2214830107)) (node (lf 103366643761306) (lf 139652607492186) (lf 103366643761306) (lf 103366643761306)) (lf 990910679573102740) (lf 130307900350669)) (node (node (lf 125905424130211) (lf 14630469637) (lf 125905424130211) (lf 125905424130211)) (lf 96716463925156082222497824) (lf 14967087323) (lf 8892402629997261095088))) (node (node (node (lf 1417349) (lf 141304224751841) (lf 1417349) (lf 1417349)) (node (lf 11879686315) (lf 16644186232) (lf 11879686315) (lf 11879686315)) (lf 128106595147973) (lf 106390194929471083827036192)) (node (node (lf 100615985504407) (lf 3260715) (lf 100615985504407) (lf 100615985504407)) (node (lf 855785096552431766) (lf 116561118134336) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040730831) (lf 132506789404841)) (node (node (lf 4228112407) (lf 3285391) (lf 4228112407) (lf 4228112407)) (node (lf 12953559213) (lf 136354877866086) (lf 12953559213) (lf 12953559213)) (lf 53332287348821) (lf 1957999)) (node (node (lf 56628540137507) (lf 17046741118) (lf 56628540137507) (lf 56628540137507)) (lf 106115557171361) (lf 68725987057693) (lf 13872528070709319761976))) (node (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 128653061865496) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443753096) (lf 9445746397716005191840)) (node (node (lf 101715094462601) (lf 3408193) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622839) (lf 126457259802696) (lf 16711622839) (lf 16711622839)) (lf 132506252353743) (lf 9150666052579047833768)) (node (node (lf 53328528793625) (lf 3506557) (lf 53328528793625) (lf 53328528793625)) (lf 34638576148527) (lf 66526963769417) (lf 140203907735727)) (node (node (lf 8486322024707295297670) (lf 14362001415) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13624713411) (lf 8265136760400524181660) (lf 141304224653533)))) (node (node (node (node (lf 303109) (lf 140203773386943) (lf 303109) (lf 303109)) (node (lf 8560118005452542083208) (lf 10201735192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1630279) (lf 123710025195735)) (node (node (lf 10403111059) (lf 3424531) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849705) (lf 102266795671606) (lf 132503030849705) (lf 132503030849705)) (lf 5167996997) (lf 13208364209916567142438)) (node (node (lf 120407194837147) (lf 3359063) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371881812010) (lf 128657222615126) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 6241820693) (lf 1941613)) (node (node (lf 2617548835) (lf 12214255621) (lf 2617548835) (lf 2617548835)) (lf 140200551833775) (lf 9150593986187843240136) (lf 141303419363505))) (node (node (node (lf 6198790635083801870468) (lf 70926620958785) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167055019) (lf 14630920282) (lf 129205167055019) (lf 129205167055019)) (lf 8486430125394151096454) (lf 9371954918371161194702)) (node (node (lf 7822122132367603810436) (lf 3211553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12617810068) (lf 116560715481146) (lf 12617810068) (lf 12617810068)) (lf 8707854109071898132676) (lf 66527500754985)) (node (node (lf 12684861595) (lf 3391845) (lf 12684861595) (lf 12684861595)) (node (lf 35738222026781) (lf 16107962464) (lf 35738222026781) (lf 35738222026781)) (lf 1540279456911376406) (lf 139104396091621)) (node (node (lf 11611218085) (lf 15301640197) (lf 11611218085) (lf 11611218085)) (lf 96718788228421268019740704) (lf 14967070923) (lf 1024121))) (node (node (node (lf 1679533) (lf 141304224555201) (lf 1679533) (lf 1679533)) (node (lf 11879686309) (lf 17046839422) (lf 11879686309) (lf 11879686309)) (lf 128106595147913) (lf 141302345490653)) (node (node (lf 118209782210711) (lf 3211569) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558553) (lf 125357211287616) (lf 35737953558553) (lf 35737953558553)) (lf 14966972615) (lf 136905372803301)) (node (node (lf 10805829783) (lf 3408249) (lf 10805829783) (lf 10805829783)) (node (lf 139101174472861) (lf 136355146301546) (lf 139101174472861) (lf 139101174472861)) (lf 53332287348809) (lf 69826438324303)) (node (node (lf 100616656707747) (lf 10201653272) (lf 100616656707747) (lf 100616656707747)) (lf 106115288670369) (lf 123709890977949) (lf 136904835801273))) (node (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 139648178307096) (lf 11879702699) (lf 11879702699)) (lf 58829979607107) (lf 1876069)) (node (node (lf 119307280490633) (lf 3547567) (lf 119307280490633) (lf 119307280490633)) (node (lf 136901614297257) (lf 138551887888456) (lf 136901614297257) (lf 136901614297257)) (lf 132506252353737) (lf 61030211084331)) (node (node (lf 53330676293657) (lf 3441023) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705567) (lf 123709622509781) (lf 140203773485263)) (node (node (lf 57727649128487) (lf 15033171975) (lf 57727649128487) (lf 57727649128487)) (lf 1663171) (lf 9298167940976408625308) (lf 140754468831452))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26bc62b8021003a006c0bf80f3115621f448d85210ba6321a668c2f70fcd301663388a897a330145e84ccf82560ce2666c74100c1332e1ad8802999333244b44bd397a62732664c20711ab221446a48cf92c6233a663c16f051a0ea24c3c2ef05da266c4d382db130d331600f801b040e1ad436486c5135627244df87bf0f8627444d7873f198710443454cc18e821ef2635cc6b134d32763a28c9c98d30e3c6134987930e0d6c63449878572070c4c34cbf8d6a26444c4801f00361afc36489c3135627243b786ad0d5607240f68433040601f414983a10f76209c27384ff0c0226ec41f865699770b6c010801b05d2266c5e681e50fc6270c35a86f113562fb665d842b17da252a65ec267038d32ee35a81c903ca1bc44e189ab197310ac34e4c7785b6039c4828bcd18a231741c587e30d6a32e45edcc771312008400d80190d2a07c400881a505720af41ac80bf0b262f6a65cc6b50042006c62486f117b6270a65bc42b0a75321e64389d0996b0e0c1694c5983ca1ab262ac021003e006c5e682f703921f8c35a8c59040e31544d54cb387320cca62dcc5b18a1323e3058810980b15542b485630ace27344dd89ab180a323a658c63b195f1e0c4104cad886a1aaa655c80d195330044984c179046305c4124ca7851a01f2652c2db05d2303c4cd4ca390fe24d2650c6d30fc1183e419860f0cae1326264880c98b3007c00d86b50de2316264fc3070fc9303e60787e2927f25cc49f4c9d8e8e018264dcb91119532660798c9792ce325649c88b09847007400d80f3184622a2649c28b067131fe5e1893097a326cc5e88c9318fe2732649c5550a1226bc2b98c8f1355324637587e0991f1f8437589c8991b25fc645c87f11ca0b12644c7590d41321e42a89c8990b238463ac97b11e92f9643f896097a326cc5e889cd17ca15bc62b4bd198d231d44e68857137615bc5e84c758af631d2641c9c90da61bb44e181d3133532063788c0698ff15d45e844cf9022133c4074c7d8a42172463dc511136d31e61b882c4916b18a441248958c0a01a408c889512da22d263bc9c30da6272263ac9bb18e7216c4e44c7190862722637c207181e266a636c2fd10b21f8c4c8801906b62f3415c83eb034a083412f82ad0dbe071a635c98900321f043e187bf137e26bc4e8835b05e20aec15c80b5037a143400b4c698f7e2742633c88712f22042632c35b18c70bc41f24c6185520fa262fc3510665317617b87e498b7262400c8bcd05ee0a343f287e30b1e26bc3e489bf0d9a1b9c0f88011034a0ae415e8363017d3166103899a98af30144dd4c55889a266c21581e51385314e3a487fe98a30bdc1694c4f91022342626c99100321f043e187bf137e26bc4e885e9108a307e40187ff06c20d8c60f4c4b8e960182624c6db06221f8a623c76f104531162f887fe92e325cc4b84c438d9a1aaa620c8650fc130263e389ae97c3007c00d82c511c2221c4658c0913362f841034c3f8b021f9a61ec2fd131200645e68c27051a07c400881a505720af41ac83c9017e30ee2c087e498730bf41c782d288b7161442586290cf6154c28984d30fc2116c21f4c37979a077c5c04c358d9a1f9a619c84d17f52f8635a86c1139226ac2c487e110c2218c5f04c318b121f82617c17f17df2fbc4d34c2d87122e32615c833185318144084c2785e20b4a612c99100321f043e187bf137e26bc4e882f303860ae41b0836300c2104c3a486909847221c47082c498431d5c3564c1f8e92018260ec3110552088260dc585179130663198824982f18f43bb807c982b1cfc3de4c1386ba0182608c2f305a930266048c0f8dda2722605c8590fc9302660489a70622302a606c9731235302e5f787e2981305fc4dd8585180f0c2c3f34c0590c22722601c95d180325ec4bc498f88221a3a4c3c7c1137d231e0e48bcc8003263c000898700d2077444b895b118d2ffe42c8bfd85fa1f8a5fdc3070fc52fe642387fe97ef21645fac2fd0fc92fce208847697e31b343f04bef90c627225f6c44d17d7220c4864be98e6a20025f3c5930fc12f964d78be38a1226ca5f0c9a702fe26ea5efc92312c625fa5eec30710c61f8a5edc9ab085611325ecc759101d2f5e42d87fe97ab171c2d74bd393661f0c5e8c509135d2f3e1ad83ea979b0bdc16a4bcb8da62f2643087e0978f0d6c4004bc5886a1b6435748d79172255c46b4bc392f6250a5e0c4b900c12efe425859b0fc92ef61ab8060976312bc5d84bbb8d1e1a3425d874300c12ee6347868d097610525dac4e117692ede120871c976b0a4403e4bb3909220825d8c4b10ffd2ebe1ce839b00f92eb63ba8bab908620820ebc0d1019e075a5d4c2c5174f1a6c5d2c8e7174725644a441d783ae07645c4cb8900052e8620f84e4973f032c1634b9d83a60b125cdc5e300c12e661aa8b8e972f1c5c38e826909620182445c89510ef013443b888a90e321c40014b9580060134438896b11112e4e4ae8b9192f623825c7c73d0e7601825c6c34506652e2e1bd880e971301a443a896d11292e1e44a8068970b25ec4ae4b8387ee1c525c0c5130a2a005a5bfc1e50d5d2df60da82bc96f72a845bcc2eb15012dde5bb8b190aee2bba5bbc5610aca2bca5bacb1b0ac22ce25b9cb7316ea2c0c2b08b0696eb15b42ad8b1896e72c44591855716812dc63e087c31611) (q (ReplayFast.packedGroup 6 0x1cfc52940518b6e014c02785f70cb617f4035806f0c9221146888a3f146e28ec30085c70ffa32f468a8a1f1a2e01443f28d1280a301bc62b8cbb124221f449588ed067627644c8807f00da01441ad8351145e28ac121871b149e320c3e1831f14ae0da468e4cbb8aba208c03689db1975347617b8a26997714f40658a2705b20bcc65d81f09a3701ac02780a3025d3466065853c9a2f01ac4ed80a101c1345651b89231a271f0c52b4cbd811e023440f8cbc9a23005400885b700a6013c2fb86290a35343e3f283c300da01ac1a88c5d074534363ab86989a1714640964883906e220a684c2ff05a9341e18587e29a0b24645254d0383d61aca680c1eb0d5d33fe2ee880299fb216c5294cfb8ea2201267cc85519c130a61b78c2899ef210c4004cf590861ffa47ec9850776221644288fc99e710ac678c7590d3133be42a8a5299db182c4064ceb8f8a296a674c86314a5339e17b82b899cb1d6434d4ce385e20faa670c7c114ad337e0658cdd86d20b1a66dc58119b31f2451b4cd78da621543f14cd5814a0af243ac96d10e933160be888b911601a2660c0cb0591261e3ac8986997f0c2c1114cbd8f72294a444c889009932ee3b78a52994b180440b4c8787d621ce42e8a5290e321cc4384c5787fe315c2dd87fe990708ac11785b10b5e31f6088811708fe11ec5ca4c7b87ee12b420d4c4590ba31dc6098745188931de40188010be63272639c4fd198131c60f2822098270d7c6094c6f896e12cc3454c6d8a2214242fe4c6b8ee607a43564c6185f20b4262dcc5b18a717b46294c5b98961ffc40085ef1825315e5d8849298ab20844128393176926ee21d89ba989b12e420a4c3d8972106a61bc7730f7530be045808f1476290c2c2867a984b2c043638b5097db2fb45a54c1998121d243a58c1898471ad40138029135a1b1c34789c0983f30243a3874518332e6c0308c0f86be200a604c7ff10020d745cd4bef964e160458a4bed95f61b1c54b4be397c62bdc3638a9297c71ae435d8a86973717945cd4be1871e20925edc35b05752f4e21986aa97a31b5435649d5850a1eca485c959121526ee3b886aa936f180c32949ab882214da4d1c76f0d59267e1bd8c8e93370994030498786e2203a491c30d0fc9243618687e291a3072416a48b1910e247c29d48af8ed22eca441c60b11030dc4408487f8c16323c34bcbdf0a75183e4b18922803f25ec48f4001803e27344c380008033070c371868c80032434065899f003e2734635890d0196267c064801f139a2f4400e801b0f821f0c3df8c25137e26bc4e8899b0002275462689bb107e05fc07988ad115e22c443f8881110624d446889670fae31c465f40019322006400089bb0bd231cc60f4001906a007400d817f0c1603cc45488ad115e22c4443887f1102220c48f8979126a23444b3853b191e203430787d706e6331434b800093131d1c48dc361100121ee1b1836110f5246621586988993070c371872d0d19131e26384c8921b007c5e948cd8606318243dc74500c119b61a282b88c9b01a443d889a803f030432680cb133e007c16d8bd1119a32ec4d38c77110e1f944bc80e7003231445e687e30716303c48689bb123227441ad8c6d057219b40d288070d0a32f248cc0c10c9a032c4cf801f05b62f444668cbb134e31dc44387e501ce25e448689bb0b1e3022486cc51071e27541c6838b06ce26443258c8f105e27441ad8c6d0576050c0ca48cd919a31445e68bef051a0b6c07382e913360ebc3ec8c871322262400c87c70f8a26bc4df85930386010415e82b9044614cc05e82610d2601843a082ae919b0b6c3f38bcd119a266c1748bee919b1ad4010801b19021b6c4d58bed138522ae4a1897b1209007e32680cb133e03045e888cd184622ac4d382fd0fc61ad400d80e7003e309c5e6838b0392303c4cd820711a6220c4868bda9157039c48c817f1376163c4d78c5b1155246600e801b01e622bc44088d112163152466cc57133e30bc5f7801b003a03cc456887f11f222a4443897918a220ac1b383bb191e2754420839913a20d044d146a39196081a326c9b30182193435182db0fc632944d380e713921bb4369899b187a0b8c4cf48ab8f8e2742351cbef1312006416f82e9133e30dc4cd464d93662f440608021003a006c5f186a30b0a16044dd89af0c9a0d9c45589a702fe233407989b713a922ae48c891b10fa22ac66a49198042007463e48cd86ce335a326c581135e16144dd864d13aa2f844d38021003a3064290891b10fa22ac61c899e91572fec466801f00361ad46418c6e8c9b16144dd8581135e16244d58be1134e008400e801b123222ac60c864d0a42246c43e890708a21ad45fd49198b0a26ec2c089af17c2269c010801d1832148448c888712f220443028c7a9157008400e801b01e622ac43e891b18fb148460cc5c70ba6332c4e84be18042007400d817f01e622ac43e891b18f91a8e5f186a3193e269a351cbe313662f440608021003a006c28489af17c20d9c66c89d50d4626ec0bf80f3136f22ac43e891b0a42172460c89b699b32f444d98be317c20dc4611cc5d133d1a8e4c889890c52154c3f0882510422ed4351816108b52f8628489af0fca1f843e489bf05ee0c2c366899f1336270c0e98be11845335e1b88cd598a2267a669c76310192f8e5f78bd117c6) (ReplayFast.packedGroup 6 0x22b64b188ac92f325e44c04d75947614440274d7390c632826b8c863193d35be36f87e69213258c4844d4d91ca0b1a335c66b009d23ae47f88ea92f32e8c34c466b8bc2349a03fc1c30d21013e028808f0116013c029866b00fe17dc2fe8cfd0cf501fe03f8a4712f2338269ec8430ede208269dc53b0d3234865d18924949f023c04687570eb21ee43978a4e985f0d441d149799a9a19ac0288d6f12f2297c41287e11042294c3c98d0f100125e66a685e9148628fc30288091ade19ac2e38a531a7632845258d71145e20dc406897f12f2258c4bd8947126234846178a271ae61f92690c08f011a01b40378d3d1a421ef2617c6b50dda30ba6b9c3010fc2287c375817f146615e43294d719ade2f3c6a64d3b811e02343ab87b91a761cbc5258759149d35be6778d4c9adb34ac4064d4d94b601fc6a64d6b97ca1f5a68dc6cd0d59328e2be87d680ff013c029807f0bf60144047866b011619ec6518a5a97e71b945f94d058dc2294a651c7bf14ae25864308a5280ff19ac51f8051011e022c03f8d1514ae328c41587fb14a634f468286e10dc6210c42e86b5148628cc5118a5f145e15dc30282eb0fae25844b1897f1a3620426b4ccbb0fad346e1b3836f1456346c1994ca380fe328c5294bf3811e02245f94ca3811e02346514d1593b2294a617cd150d3501fe52987570cd628fc028808f0116013c02985c70e7e30bc37d87690ece297c52589d914ae341452185f700fe15dc5198d4f8dc2330a682c85b0cf5276639f808f011a215444dc6df0f7901fe30289d9011a022403f8833101a25fc4be897912c625cc4bd894712c224ac498864f0ca634143eb82db0d361a642d785b1039213141f8849d02a6120448888f3113601a40e88a230dc60882682c6b50d7a1a2c2088a32985f1cfc3ab866b147e023c046808b0112013c02985c7185e1b2c3b7868b0f7a297c415885510ba216c52b8a2f148617dc30284110a6a2034519897f12f215dc4b1897b12c224c4329817f143e043416d87d70d920c245114c2f8cd60144047808b00da013c03780530f22210c33d8a430bee1cfc047808d10861ef436f8a570dc228cc2bb86e314461ad467b835b145e20fc17587d712ca25644a48d05128b142451d466b80a2353c325866b128a30bc6a88a569ac3070c368868e9abf0dbc40749459a9e357c52b858f146e25144c84c579a76294a4a2cd5f14ae014c0278d4f0b1e17f42cc8a330b36287c3358555147e0144036806b179e28bc6b08a5f104220943ab8367128a289c1d180cb05be0d44163880111c61c7c39a8973149e253c38382251a360cda4a2c3670eae01b403782f707321f8c51586b50dbe1b34525878b08561cd434c880118ae251419d871b12e60894476831e9ac3184c6b38d61144d359e06582df1a320dc46b2cd1f058d345e68b8c50979f02340458307179d358e00880150a35358617b8cbd0fc5357e6a88d4e83af0b1c0eb82c4912f225c0344d058eae1dbc6824d5d885614fa6adc6cb0d1535463df87c314b617a451b4d4f809e014c29185f6970b25e45c287d69a831b243eb4d139952194a651c73f0f7131fe0bf883f0ca6328c3eb4937927224da028c05114a525be0458089061a165c6aa494382fe3464443cd590ca516de17082ed1a26289c50f80d5017616da028cd5d14b6356c02888491aa501466a88d5d14b6356c6a08a3b00a218042e38887145e250c5138d5714ae353c047808d0fc21f8c3dd85550b2e164c2c782ff0eae1dbc50f8a331486288c525817f08561b043298c7f0d31250e2e380511a8228ec6ad8d5d1aa2221c5178a5b0c02354c52d89430ede292c4b78a230dda1f842aa85970b26163c50f8a331486032c0bf842b0ca615046acc01f126125be0e98d4f0fc215542cb85930b1e287c5198a4302fe10ac360865318fe1a724a1ca5b011e02346a787ba910f296c047808d011635645138d5f07d20fac40f833b0f761ee435a871f0fea25bc44389430f7e295c36986ed0dd6292c5118a3303a632e26afc3071aa5356652d808d01160e3c1f482fd1aa535466ae8a5b1aa620ac6ae8a5b1ab235443f14d599aba296c0288d590b1e290c41e8307145d35766a0805100de01ac2f085e90c8135664158d589ab73504028806f00d6191c2ec86489ab335443f04d578f7e296a6aac0bb0219354e3df8a569aa3294c6a7c6df1a9b1f145234d4b8602042a6a4c367104523864708943058a1a6c1b38d478eae208a6a2c08b01120b6c17082ed144e287c06c85830215350e05d83169a8314240284c158f82291a028c051146e30545294d3f8b16248a69ec08f011a1eec3fb87b69a77023c04688551a731b4c3dd4c15811e02343e18a5710aa1f2452386df182934de21a86d90b1211d269ac5890fcd34ce2b78d3182fe194a697c1d30d3534b64bf88e592c62392695c97f1a53258c4a34d278f8628da692c6cb14a5348e1bd88169a431cbc3c8461f81b20bec085405180a2014c02785ff0c3e17f268fc927127223a268ac1d31445344e045808905b60bb40858a1e9947328c4b04d118f8e296a65ec6df14a526463e48a468b6f022c044806b13b6038407282f502190146037806b00a6013c2db85fd0c9217dc422865b00a226444004cbb803e25724c8ca37009e26543e187c914ae291c3f089230d0a0afc04e80be90fb))) (q (ReplayFast.packedGroup 6 0x56a04bc89d012d223e44f809680d32264034404d91220132446c88d009921e6447804c800721e40014b8180722e0262ac03918a9307e42e8c1e8b6f35142db487b8e7e21ea6f6c835130d36d618a8db49b5b0c546d6440585f6151214dc08505350a6604282988303020c0c040ab803a02aa069c02d01a5076e01781da83bb00bc0ee402180421012056c01d015913be04384ee89db021c27640a9803a02a269ac6e51a6936de42c8db69bd70c1c3364de3811a378a6c7c3031b1d0ed604783b4989b00a46264c3d805230f2283c08f0a0d110e01c8442887b00e421e44418072110220cc0290831010e01980428a03023c2804505811e1412281c08f0a0502fe01280be855b023415642ab811a0aaa0c9c08b032506660458198807f00cc01f419b8116066a020c033008106560458194976b00e45da40e1806a0382071c03501c507d601b81f483df00dc0f740e5806a039220ac02908290abe04682ae832f022c0cb41f3806e07ca0fbc03703ed07c601b81f0883700a420d44178052105a20ec0290839071e01381c69b37022c6cd4d87895a361a63dc02918f537a637387e69bcf06d40df82449bcb15a468c4de384ae0aba6f0c7370d19377e58487c1162137760c8867c9bb7138c26a87ba9bb31ed426b87bc9baf123c3bd871492a325644a84dd5980220324a7c973129d374e39b8715095a1a2a6e8c1690665373e27e86789b9b1cc439980609b9708e41984893912601a26e4c25d0489371e31688269b8b1efc5894dc384f609e41624dc1834e0cc26dfc6130a7536f62e68b049b770a4c1114db9831e0f9a43ac875000536de1a588009b6b1bc46d9c59d0fd136c60d483309b5f09141984dad807a16740854dab97be34626d4c2590661369627c86749b471d644064da184820cc26cfc6f10fcd367645480f09b37057409d81949b331bb43f14d958dce1f8a6c7c1c30cd93636207868a999b0ce4198813f172d1d3e3a18ccc8e9b1d3402f874e9b0707941684d6586f60c82687cb8b101e336e1b78aa098eb07ac16c4c2f80ba016c3a843a7819635945dc43a5874e01dc1d2491f85be05fc68c83bb18ea247a60bc61d10212ee606585670a7d251e4a3896312fe203a5d7c0ef01da05fc547803b15e52e0621e84d309c21eda4bdc28b048925262f985f100c118262f685ef00c113163048657098a14ea470c3d907920b42465c16f07511a8e15e82b9029202fa2a2c38d01ae0b4a21fcbb900521a3a1dac4b70a0109b6424854504da00d401b807100e626345e6843f0ca233dc63b83b48ca30d6c617443f9b3209b45048035006e2f344f388491b4e278c0e98d9313e21b0441187570d3625244ac88e7087e1e4c67b835b06a227b44f4845b85ba112e1b482c4887f2124411826d1b26369c2a28d95104a18a466d80730fc61f8418385811b420ed64fa873f1b1d09b66ca85451092305c6ca88491b26151421f8777050620843148d8d0dda10fc14187771092151441086291b2a364c6c68d0f0f7218041cf839104da2ebc1b385111b32116c1da89c5193a0d8c63b8d9e876b21242a28d931b2a36642888367175e10fc136877705060e441cf88210c0218a46c6845b1a1e1ee41da89a1193a0d8c63b8d9c876b21242a28d931b2a36642888367175e10fc136877705060e441cf88210c0218a46c6845b1a1e1ee41da899d1b3632741b18c76876b10fc1c88849076a0b6c16e82e30fca162c53343b583a610fc14187771092151441086291b2a364c6c68d0f0f721ad4300839106ce14e416288e111ce25ec4ac893d1262232c4a4869d0f92360c2848ad713621c7c64e814d0d6a364c4018c770b8e052c5768b07076a1a040d682be876b1124223844b0ca2193c1da820888b71ad436f8d0f13822cac56f8aad137e280c5228b47158e2a443dc8c9d05ba074c397887b026a0b145a4880311c6239c2e3897312b223b449589490b62320c2d7869b022a0c7c266847b067a222a21fc5451b2a2ebc1b38d991092364c03e863d07260e840b0816b1042116c3ab8cdb0a2610fc2a9858b1b4a369c35186b50dbe2b7c5568b4714e6368c54846a39b3221246d381f51b2a151403e863d115e364c3f182db1b421cfc3a389c1155a2d1c57a8a731522091c5c081d300761b040d588e1035a25ec3514da5909236946d3c6ed1a0d36966ca854500fa18f46cc816b1092364c289843f0aa6162c41087570a120e841c9836717c61f2456b8b0b154a29ac5448da385d2074c5d44da199ee1ef41b082aa9b3f1f245854d9d8f922a926cdc7c9151136666ca854510921dbc69e8ca10da6208c31e854b0d62329e01b8ca69b2f1ddc1cd88229b2b18ec5d64d938b1232426c8c6df0d25363e3e48a0499b71e5c66d4d8d8f6a1eec3a285009a1f1e9466dc501096a1ffa2a2c8490a7235d44ec8cf5148e336c41088230a7235d440185451a1d336e424879319b61f826c5ca1300f936262e283ff0929224e4b588929b0f0fdc24a4d859666164c578487b938221ea6c1ccf51006360c28489b510f5360e4d8887a9323264460a8a56932326445294bcf90b22f3a6bec841104126460278d7d0bc2264451b4d7d809e142c6be4d8190921f826bfc2b50d1d35f66bc8a5a97e7164c5f9491d92c624726bdc779104125064b189409af31f1c51b4d77946e294c4c8c9d91321) (q (ReplayFast.packedGroup 6 0x163c5fa4f0b8826356a30bc61710193c263098b1a9e0f13f433e4f05854e1ee2781c0f11e03227c4944eff90ca2fd277ec1910ced3bee42b85e90a6e19f433b84d509661f8423185029df324644d64ef78bde200a779cd2912313a5643285991d29312e3a48c4a80a301447794ef5804a00a44d885e90a6d0146045808f00a219f230fc1910b0e187a779c08b011e19ea778c6d30fcd3b261748ec884eb09d413c82089ddf0ba40bf83be9ddb0dbc7614eeb8d9e330a774c6e5131d3b9e211853a9dcb09cc1044ee38b3a26e2770c68d0d221b9420a4cd38a12142c71349798ec610a44bc8cd293b716744ed4d4b81b2162c6a54edf86de204276ec85910aa2b9276dc72d0d153b662e781110b613b5e45e85b49dab00ec22644a58cae12943294ed383ce0b42768c72f16953b3e0e98b56995b1b3c6564ecd8e6a2012765c4e9084e113a764c36f1d893b1e25585009d8b0d04761c17f077536f62e98dbc9d8300344764ebf801a249a75ec8bb064125de4bb89370ca53aee3758ab29d731bac5874eb78dbe2ff275ac75916ad3ace2848b22803b16042cb8a6c8037007400d800101dd3ac620886929d5f025429e4ead8c361a5c6694eab900620043a58b9a9d531b546564ea78c1614f2752c75916793a8e3758b669d43310c21c843e9d3f06a41214e939d262e3c6044e9d8b3a3a5274dcaeb06d22ae2740ca57139e3a0274cc081010a082a46bc5891c6908c608c88d704613a5e56f86df15c93a5637287e09d2717946074e918b3a38d2747c0cb14c13a360b183e69d17003c00580369d131cb437b4e878e5a2d9a742c03b08a13a0e365868c9d03307c5b24e7f819629f273ecb8f100139ee48984ec9cf31d9c35548b39166261273bc72f161d39d636f8b309ce71b7c5874e718b021f82524ca49140e222a224c6c915e9111e22484470c9d39be0e881cd171139b644484eb8b9613ac3274e6b8e7e1eca734cc6f0a01077606c82d2833f082c104819f03b9399e5988605167d39960e98ce49cc722c44ae4e61926e193a72fc8ef125a3976641831e9cb7396c583855915e5396e2ab855f15d939665ef880c9caf10ac57d4e55910a2612729c6df16cd39462158d3a9c9f1b7c3464e4d86261fa2725c6df164139261bd82c69c8f25f44064e4589c210f2721cd191565390639f868a9c7f1b2c5b2437d86fe0df44454e3d8da61f8a12ac1b3067a0a5c11582549c77165c71cc3010fc92e5608b8b949c5f165c7174e378da62d9a71ac6d90fc138ce04380830cad0d7e1af85f30be22e3c60988009c632ce458d8603165528fe51f800f0016003446c4e2f86261f92716c76f16cd095639282549c570c043f1435f8ffe200c1af8b8e86370c6c2d84e279c4e38a45948613163138a6302860b162d389e5a28b270c062cda712cb410b9a2cca711c4d509be11d2710c36906820ee2666c2411999387e05e83590575387606585409c372ac43908aac9c3305a40974e1785de00ec1054e15968a173459b4e1382c60652708c74f00c2383e20986909c1b0a2c14781aa9c1707a43594e098482373438b4e079b9a1c52702c07b09b61c744c682429c0713542834e018ace34626ffc17f0ca937f626f84429bf3336c6fc4dfb86de0dec5504cdb902237d466d4b6396c61c845a84df99576220454f4df796ba1c845a54df586f620426f9c4e30f1e37c603b86468c87009c01282bc8c7f190c03c863e9bdf01d403886469bc71e643d187149a8b05b40704c5b9a3e0b2250dca1b18b615dc2be8a7098b72bcc2bd8a6894372d0453d857915f927e6206846e93e327e44f840438112010a50bca1315020b7c5304a1385d20b745314a0f967215ec5394a09967217345954a0594de032c55449f993f22c642b48a7094030ab413189fd84ae1c5a4fcc5610af629b24fac8d90b9a24aa4f3c01113cd117635686b308ba1be24f8cb411646158c53d49ed80ba04b24f4c039006e1aca4f3c0b513c70af415d8265038d277e2c989db8db21f9a4e9c59313731b943f3498d8e2a097438e497386d20b740e982c5190a0ee24b6c85f18b525ae4178cec802f272c00b495b936a256a4acc9b112b1255e4d489569273268449c492f93a624ba495c9bd1255249e4e78926921f275c4874901935a240247fc99911fd23ce4e288f291e3270447848ed933a23b246dc9a511b523664dc88d880fb265403e48c5932a2312019c0230065258e13f8de28087008c021403f804600fa020c023008101f64c6807c801f003c03e400d801a01f2005c00b00f9005e507801692b727e400b495993ea005a4abc9ed002d24e64f38016925f285c00b492b9402005a493ca13002d243e50d8016920327c400b48ff93be005a479ca09002d23c6502801691db278c00b48db93d2005a46cc9fd002d23164ed801680e701cc00b407180e2005a01cc039002d00de01b8016806700cc00b407580ea005a01ac035002d0136479804c80d324bc034487992ae21e2001c95b000522964ad88a4918725b448748a392da228a460c96b11890fce4b183f2911f258c44741a392e6068a04bc973012d22f64b9892a917725cc476489991fe22620adc8ff02b522ce47f88f0913f23fc459489d9272249a12ac95904a90fce48083f284fb236c13e425591b209520d1c8c10345226646181a282b722f40ad48919176) (ReplayFast.packedGroup 6 0x30c05381cf112901f60048005000e01f44ad85091ea901f603e80230c1626f42c78f5480fb3e144d4883113420dc40048005000e009401382bd061a23fc15f833b004615547c3888112fe26143078885077605fc4de85851a3226d202bc023004a009c15e87dd1f0a26a44d080570012001c002807d06ce0da446d88231b2e20947b78769048a05a419c407d80120014003820100fa256a100c009000a001c4cc88f3004a009c15e830d11fe0c2c47680230aaa3e1c7c289a9134208044de85991e7626b2100c009000a001c4cc88f31342009401382bd061623b40e98f87061a23fc06582cb11ca23e44748c95057e0cec01185551f0a26a40bf83b7077603c441e8201125e3e5c3008d7d18471d5c7c74999804a009c15e80230fbe00a434789c1133226f42c787c9136126664d08f870046009401382bd133226d40048005000e0c3447f80cb0fba308c6a688f9057e0cec7c289a902fe0eec41e892f1e9234f2611c367188d26660048005000e01f6284826d1f250166012802700ab0d4415f40239f0a26a44d080250012001c002802700460da446d8055057e0d4449780591ea901560048007000a008c7db89a11f0a26a41b889d7109601f2011cf871f0a26a44d0805700aa00940048007000a009c011882b057a0afc4cc89cf061623b477c892f06ca20f441889bd1396275c6508c231b2e23cc7c78757176618b47b84ef9801200140038025004e3e1c01182bd1332273c18688ff1f0a26a44d08f11137a20dc4eb89cb04da36044da8ef91e9318047cb4f118012001400380171332273c77a8f87004620ac7888f48938b157468c49999f0e008c7c289a9107e3e42011cf85135200940048007000a009c01188e711ca2e8c47c8999139e0af415f830b061a0cec47688ff077605fc4e589bd1f6a218461189c49e231b7c3f049c5801200140038ca111e6009401382bf132a00a434e89c513621f1c3e4892f138221ec6c849c5801200140038ca111e614244da842b0fc21bac4804999805200940048007000a009c15f87bf0f821f0c49789c112b23c443fe8690804726840048007000a0b1c162802311f22f944e28927134200a40128009000e001401382bd0f7e24bc7de8999061223b47df87d70f823e244e089011eb61a3a7dfc6c5070227027dec9a10012001c00280cb0f86256c7ddc50912b127164d082c5058e00940048007000a009c15e830b061a23b447f81d3019627144ad85091362002400380050f8e24bc00b8fb990aa3282011c9a1058a3e144d480250012001c00280270046273c7da82bd057e26f4186833b1d8623fa011c9a1058e03047c289a9004a008c0048007000a009c15f833b077605cc08288ff02fe3e464de8009000e00147c84fb7924e3e463df87c31f213ed64d080250012001c0028027057a0c2c47681d3138a2f2c4e54fb392fe220a7d4c0c11f513ec612783b89f5f1b5c3564fad850e1c5a7d5c291075501f67c289a9134201540048007000a0d9c1b488251046236c316862f0c4601f230dc245066d109e30d84270a753ea60b981049c33057c07245fb8db61f9a03ece19192601f202cc05500b23c4428585fa9f4f218c37587e89f4b07bc3594fa38ebe224a1c0c029004e1ad4347415987020b1c0ac88109f430e0406382c69f3f00a401386e30d253dd630288110b620d9c0878332984700a401186b51eea308a7cec9a506f6182c7cb4ef58012001c00289590b1e3bd21e1c2bd07860afa7cdc8eb05913e6642688229f2f158c7a74f8d86262efa7c2c009000e00147c289270012001c0028f8d1f2b1efc4974f85804a009c7c24f939eaa24ba7c8cef5125d3e3e0e98f8717513e3601280271f170d6c15f4f898aaa15c42bb8ef513793e1e16d86429f0b0c1c15e4f83868a0cc27c0c28505593dfe42288209efb1d5c40a4f7b8c4620927bcc85f10053d6e0048007000a1b3c3748f5b11e53dde11f87169eeb13fc23b4f738c5a2eb27b8c62f00f93dbe3bb877500f93db62c28f6b90ca327a7b4c6ab1ecf1abc3b981ee9ecb087c1118281055d3d8e18a87e49ec31cbc00b4f5f8aba359a7aec10d0212057c0cb4f5b83a623b27acc6ad0d661b6421e4f57871221344124f558f8e26c27a9c7c7125d3d460b383a29e9f032c1638f4d91d2227468c4ef99afa1d5c16f86b50012001c00280cb058e239c5d189cb1a7a1bac77c88f29e97066c0c9866302c220927a4c7c913813d1e41b860b1bf13d1639c873700c13d0e1868f4181760aea79fc53f1e7b348434e4f3b83a6032c21586c100762ee44928929189e227c475820901e20ec41654f398dd611da79bc3fd09a6110a79ac36106c601825e0c8010ffe0d841b18bc0933720043ff868d029a266a799c35306aa252403084bb0ffd3cc627f84749e5f0fd42214f2d819629fa795c33304b60ce2794c333066e0a246e44f2783861a3277dc5e90ffe200c1348efb00c212dc339867d07ae3c960b181929df705140a48efa9e470bdc5e682d101320e5c070449f87320cc2010c49f00413c860e187390e6e0ae415e814900c13c7e521800d001624aa78ec2f705a119b6182866c9e3718ec3c1882884ef0b1c13b82c89e33108c29f4eb790c63ada5dece1f17793c5e3428687097d3c56006800f00693c4e3b386ac9e23009401485369e1f15f42b38b229e1b)))) (q (q (ReplayFast.packedGroup 6 0x292c67c8ce0a0330b7435d81d30d3625344758c7899f333ac5278a271f66288c16e837100a2290c41b87c918ae203c51b8a1f12fe23945cf8a3b0b023ee45294c578f9225bc51b4a4f949e292c675875718ae3382527cceb14a633e452750178a32145c4625015906e18144404fb39f6633827f9c72f0ffd3ece5298ff31b4d25863078fb290fb24c432b405180a2295c43e8d5680a325840284cfd8c2632da028ccfd146e21f452d80510b1e354a69cc08f011a1dbc69c50138d9a1f8a808c8b11209403e0608c50a01b0eac805c1a906714026064861d0a7934460de82be99fb21f4688434386860ee243eccfd10f935de1b88b9e96ff1b445bf487da01235dc43e8a469aef3384028858f1aed40263ff85dd009d401e1b983751f45401615e80990d45400e4228802a0030b6410882d29fff17840274ffd82560cda7fdc91509d93fe62b28e509fef2e8c4c0896a9fe721546754d1582fe344a60acd1514b5022e0458a4b182a1f0c3e08a37148e3fcc345868d081606f47fac50f11893fce3e08a470f7e21f452d4d51821a042c04c80e4982b349460a45b786ce2042045c08f011235442db895d003e022c60a8c87146614ec20f8d0508e9321e00f8cb68117202429c808f011601ac0378c868b6f202429c808f011601ac03785b7190f156c2b08a371486142c324804f0ce916de29c8ff51fe6023404587d70f861efc16d8a3714b616dc517835b190d3fd634a808f011201bc35a86bd1e5e28ca6a8c60b1486022c300808f1aa219d2797c4751e5e11da7f9c82b106601445214ff187063fbc09e8b8c9fdf0bc415d4fed85521ed27f5c6ed1fd30bfc3f14fe786a20cc27f2ca9f15a63994565402785aa009c1694fe384821c6a7edc2bd057205247ed4fe185723f7e1a6834f00c13f7615e82b90d1a1a3c0a484bb1fb709a40304fd98db6301a7ebc30b061a00fa7eac5671ca13f4e25e814d00c13f467e685ef0c1232747e7c35310013f3640187ff06aa32727e5cb8f06c6200a7e4c63d1f8f0e4c4124fc5908e3f0e3c28fc18722208a7dfc84d18913ef6513800d0016003c49c4fb79f6a2ba441a8b6e9f6b20b441d8aea9f5b2ba4568844b156d3e7e35686ab086207ac01c4f9d816a02f40974f97814235127caca1f001a003c00588fe9f270b4416a816b01c13cde23b8f3708e53e467c782c5058e074c0658a749f1f2e7458e4bc1857a02743514005800a2f02799c0051e652ef60028bbc9e6b001479a4f15800a3c52625c00518953d160028f449cfb001473e435f800a0d7a790c0051e41266e002899a9df7001477d4eab800a3aaa749c0051d2530260028c089d1700147454e11800a3842704c0051c1133360028ccc80e700140394def800a37ba703c0051c0d01c60028070806b001401a4075800a01d201bc005006d00e6002803893d300144f44949800a25223a7c0050e9d182600286089b9b00146e646a3800a1a8a63bc00518ed32760028c9c988b00146224c19800a30624b6c00512d9304e0028c12983f001460f4b9b800a2e6a5ddc005177501860028060972f00145cb4b8f800a2e3a5ccc00517313e260a6814106693e1e3e088f09f0b12ec20b4f718c2620327b7c4ad09253d6e13082ae9eab04fc0964e5d917622f472e4f4f8bd22f5a493c927002d3d2612c82429df30d6c0a38802924f0d6c42e89270e8e200277ac7c911e1249e42e835b1006001477a8307124e231477c4f11828e0652786c141025d3be64a48d4c9deb231442e835b1002001464e82bb0296200a6a6c7c312b1308e15d82bf0616071a4ebc60b0c9d273e42287fe9397064c33c49c18f86249a4dec0cb01d926d637580249363166471a49ad8b323e9a4d4c6ed0fd126964328f0c93431df47bb499d8ef2208a321c84310450db60b280e0804b16643f040238c0614ea004c11506da056a003c29703660812002c0050012001c32180251382008c17b807c9333037c16c498b931607c24cac28107d1264e121871693170a3c7d648d18182234244ac6130a79196e27b87b2899f0e6441143b78b1e212c3f243818c262042100c84310490566301853c818710ac79f40a7909a1f8a02cc8590fc500a641487991049009e14681f0804b00a44e78023004a009c17b82bc805300240038005002e002400380050052009c348873f1f29015e428838f1045008e4ca80250012001c002802700ae249c4e580a713820afc011899d1f3e21ec7ca402380120014003815911e6029c4e080591342015c49380230aaa3e1c1c080c30fae25745c88b9c82b3029c4e089cb0052009c365868e81870024003800500ae249c05389c10702272c02c80231f0a26a44d08027105620ec41f8835125e26f44eb873f1d0633d4479865b18462082053c009000e001402b807d8f82249a02cc009000e001402b89271f0a26a44d0836911b601647ca40578012001c0028017001200140038025004e0af418688ff00461f7415f85551f0e3e144d489a1132a015c4eb837100fa24bc1a880a7136a3e747a789bd0c263bd446c85dd0ffe1f2443d40a7804a009c15f8005000e002403e892f06a226944d08f8513520dc415e830d11fe0c2c476833b004615547c38993131614242c28589136226f44d6883702fe00ec77688f911ee23d445688e51176300407880f3058a056419084cf1022) (q (ReplayFast.packedGroup 6 0x3c562ab86030c9d3c2e02d85fe9ddb027c0964ecb85be0da460a4ec98d722bea762c04f00163c52750c6bb152d36f66de8b070ba22ca274fc4d109561412745c1e305a139be17f8339035207c270bc39f1aed381631d8d798efe20826bbc781104535d6148878a9adf349c6abc04f001a003c005892e9aa711cc23a84b30835349e3ba8b669a4b05ac5da4d1d8dda2aca682c03d044133a614789d9809e2762662c567198933861d78f4697a70b7c6bb4a498d9a29223c4c57b17a51e1e027813d00c117e63c3807b0f1117d62fa805d0bf1247e2b1891e998b0b7479d4cbd805e39ba653c6bd1ff1321e41b8ec898ff20dc7764c15907a3b12524ccad1d41270e4e18a4897a70bb463f4a5f8e823c2a52bc55f1d95294e2718e04948f1b2470b4a438ef21aca010c3ef004128ee1438e9e946f069c7a44a3388e6134c23b4a2f809e0034005800f11e528ae027800d0016003c4ab4a2797a6288a1b6c09f06d9288e027800b001e00344f44a1f809e329a4ecc00d1d1526465898b6f19de2c92335c3011dc502361a5880281170bc41c782d080d70dec162404f80d62644523804f146610445138991148e013c5198d050d1501ae0358d2714ad01ae4c88a4700d63052044c011037a1a8a029c8ad119e03c44688206809f013c044405183de1aba027ca53143e264452389d914ae013c52f866b19e9013e0288a43011a28bc4c88a4714a6276452b883f143e013c2228053144628dc4ae8c01011620141a88a2b06de323c52d8a3a8117295c0288d751ffe14e40454a5b87f2142420a4a239322291c52989d914ae287c35a86c91e4e288a51bc05114860234517883f0aee294c50f8991148e1f5c17580191445022e2cf808a913705e4662487390b21ffa047cca913ad0236513887319d221cc4c88a47011e023444d8a5290e7289c52b87bf0f86296c51b835b1ffe21ca525c90d0b41013e0278991148e1a2c513ca1f14a5013e4c88a47009e32f452b404f9322291c692804e918b0ffc249404f809e294a036c39905a1013e4628a3b149610ac0288a430abe1ad44c88a470dc6287c511804f144e0b946438a5f00da1f5c41c883f14b628bc1ad8cf680db074c4b28ba30d39013e35a88c51476292c0288a430abe10ac4c88a470dc6287c0368c8714be1a440de9017009e33d46ab4cbf8abe32da643c0511486157c419860b0fae321c4ae406d944628ec4c88a4700da0b6c1758a2f0d2206f40f8805114860b4416a8367071e030452f88330c1631862a08c2197be323a462c8c514a52fce06c82f505a923164c88a47143e1a440de88c4943f2644523873f011125be35190050022009a044ca5b00d701ac6bc406f8dbe2f72035c7bf14ae01ac4c88a470dce0234044806e928b02ec34fc309057901be0e18cbe80d7354c511869f12de292c35a8991148e294c4a28a2700d630d4180902680d701ac0f5850d1fe901ae2c085971322291c5f9806b00de1abc21e801301c22f324a2c69f0d6a288c4b78a4b1322291c5f98a5318c2297c161894500da01bc50f875718861ab40f78015087a16046b7494580a2290c3058944943f288c34f896f1496294c6308a5f00a2290c417880d12fe183c6b785550b2e160450f8d19147525be4c88a470d7e1b0452b8bf314651a7e6a98d6f0a4a26445238a231ade1a7c52586cd12de107c357858100da1a3c0d281ef1a3a294a4b7ca231ade1a7c5258991148e1b342c08a3b00a2290c5f98a3312de287c2bc803b14a6318452f860b19c21134200868f035a347451382e31c3a24943078c4f12fe081c4b581c9184134764c88a470d9a1a2c68e879520230bdc3f14d1d9322291c5f9806f1886143421e4ce180a2290c30590108d3f294c4c88a4717e628cc2c08a3b085625bc50f808f011a1b7c6708a2f10c63adc3f187bb144e0b6c3ab81d301961a7c7cd894c99c3264452386df17e628cc215896f143e00ec0288a43011e02340bf82e919c2297c42487e30f761d5c34c894b192a409468e4ce180a2290c41e817f085615e430588b1126233843294d6f9322291c8148d6f14a540a64c88a47197a25bc52990279322291c047808d00da01bc6c09027145e218c5f887bd0f761cb43c8502794be0144521882f05b6288c4c88a4717e628cc50f803b02fe0bdc5139025115230046698880a04b01445218991148e2fcc519857901e2032c4a2502390c63932810c84d1c5d407e0d381c69a730d444024cf984821c5a675c0bb057d315e17587d69323264462b8a1e99c30144521806d00d601bc2e985cd19f228da4c8c99119d533661c48822932334e45258a5319b2338451986b91322297c0288a4300da01ac03787c114ae09b42858a3b147e19043018bb30eae3f52670d01f0b26338280fd01f1322297c6c08ce0a03f1bac670501b8022406a80ec8471995406e0d286a2918b145428988c49f670cec6594d3994a6264452f8ce118c3212469c4bd1871e31825e7c76f17a126464c88ce090e721cc4034991932228bc3e28bcf14b5105e29b850d082d326e1648c9b040d315e62b8ce09d4f165c7784d17838e0ae267cc50b147d26464c88cea99df155c7534a4f834a071a4c8c67f0f82295c4c88a4f14560d446778802949f293c035806d10120ebc18c83a90f921f0451b8a5712de142468b4a4f944e3ecc5118a4f2032) (ReplayFast.packedGroup 6 0xc0417f803e9b970d4c6e550038bd2400a85dc6f10b260bfc3f350b985e63f6a85bd0b714ce0b8453150b785da0b9c5504f258cfa3c9433950b598ee42a485750b38b261bac6c050af90021ffc2f88f34a15706ac15c90a584b6091a851c39f20552ef636c8058936706dc347431b8a12142c8468b230a1e14344ad8809177a0d9c1b7837b15b22a9c4d282fd05a2389c0e481a9034a077c0f58a8b163a0c6c4d98d6d163e1c5c3ab903fa07e20326b6c7591ada33924d9c6b50d761a3458d431b8a12143c286895b177a0dec553836706de2b648468b2305fa0b440f58b1d0392142c40489a51c4e2c6458b8a3913ee26cc38f831b163e1d64406897f12fa34a445e894f19123b643828707099611ec115837c86371424287850d12b62ef41bd8aa706ce0dbc56c908d16460bf416881a50352142c40489a51c4e2c5c18d8b251c9721641af431b8e3e2c641bd8aa706de2b642e68e4b101a25f44b888bd06361fd2725c2fd0eae1c742588fda977b14242858bbd15b2428c5928341214a42ac72588110c0242bc5908509211a2c8c4308ca10fc22c743d28bd90ce62c7c2f58dcca1631cdc3668c430d5a40d40d4871ca15f14248518b25211a2c8c287850d215e256a725c50921462c945de8ad9214a4234591850f0a1a256c4be88bb12fe23941a087c5063e2c6c11281bd035607248588e4b0fcd42c616d82f718f22a9a857c7c5163606f4725868ca157202458b8a3913ee26cc58c8e270b9a20444be8971117622f43fa85af0e3e11e418f822519061c6c58f50a5901214248468b230a162c5c2aa858f003a2c64713817f0b9a344c40850a38a12423459190a52146148c2938b210576215485550a3a14a14248468b2321461f92853c1b5057142962848bbd15b24234591850b162e0b6c18682f7061629b45538a8b214a429c58c88570bd20c3477d90ad900642ae3ff90a98e8a3cd2853d01512fe23947c78fb91641429616d8509211a2c8c2858b170a46163c3ee880316320cec63f8e552029428e42a8b20977b14248468b23177a2c6484fc58f1ed52ef6284850b162e42345918605102225f44b890a3164a0c1c5de82bb0a4e427c3f24bbd8a12423459183071779428e28490a29c8b1ab472286aea14731145904bbd86762ef4284850b162e143c286895b0b9a1fd43e2871f1636104c850c1bd0d21427e4318b20a13b14b415f509b807e11ba846c509211a1efc5925099847a003284bc5e9139d425620686f8a12706e41b082bea1231acc35686cf0879423e3c28822a11b1424287850d12b61f0458d81bd1c1f42341b083631c1d423615f90890a56312c402508b866e059c0975089817a0afa1a3c349068e0182843c6cf144d4216402908386aa0d4c030508188f6222a707c0611896383a83fcbb70e2e2e6413484b10ea941f61a989489fa3210c7e64d438572350c15f4fb190b63f42129c2531f6141ee16e81cb18f141e6097806102ce0d4c11a8330a0ef0b6c15e5075a0ea2a4435f8b46a0eb1adc3628a929fa72d042e48b32809f013c7e94fd7809e3f5a7edc04f1fb53f860278fe09fa3013c7e84fcd809e3f327eec04f1fb9001602780049e67013c7994bbd809e2ef279ac04f1e69312e0278c4a9e8b013c7a24e7d809e39f21afc04f06bd3c860278f209337013c4cd4efb809e3bea755c04f1d5530260278c089c23013c7084e09809e3822666c04f1999381e0278e06801b013c006400b809e002a007c04f001d252602789488e9f013c3a74609809e18226e6c04f1b9921ee027887a98ef013c63b4c9d809e3272622c04f188930660278c1892db013c4b64c55809e3152609c04f1825307e0278c1e9737013c5cd4bbb809e2eea01fc04f007d01060278040976b013c5da4061809e01825cbc04f172d2e3e0278b8e9733013c5cc5073866e0cc4786c1671e1941c621986b0a0df2cd41c08b6ea0db013c4ec800b001e003401c86b08e331cbc38c506b8c0632da834c50d0a1e0af40da8034a0cf05147a0506585da15a43eb4d5d8aca3572831c04f1e6a200413382be9d7f013c0078ebe9b17013c31b86391b1541864118ce905b1417e02781c31e4e1a3c25d8fdaa0bb2da41b88ae4a0b719dc33d84b50a0541664308d929fbf013c7ef505784ca41560a68364a0a7013c36c847108da167401f5051809e2e3c38b504f809e0d541a9832900c22e6c24585c49d83013c0078ec0a09b013c79a873f1b19349602782d50d5e3494356504b83860af2824cb6510722cfa823c83b15c937460b78dd0a08b0dc41bd8ae91bd62b42274c42909d2113a821c28f03dd410602785e70bd6018281fcd2b0d3540f638d87150516090a46dc0e302e1229e027800d0016003c46d40d381a602a445188a6a0770a241215039809e178c2f28f351cf93f2e0278fcb0ffd3ede7db8b6a9d27013c42c8e92a06f074c360869c93530c4443189a89a4334842a0503589b20fec249448d802a123412250338db61ab2818c0dd05b140be0db8e0ca05b004c070502b8f0a20a2776c1651dd940a633b87a90ce9409e36586aca04b1b3c356501782460cda802cca9191d3ffe3168ff98eea208214ec29d0f713b1e2688ec6859b0dec1664ff58a0619ca7a4c1e1043d3d1e0f686ac9e771d6480c4f39809e1bac27f85991f4e19cc1898311007e3ce423a83f51879))) (q (ReplayFast.packedGroup 6 0x2d92318c38f21b508468a78687042201ec03c80150022468c1d683a91c0e18c4770805d00be04b42e286010c42138c38a82470356072443986df0d6a2d9c8b991788c6318c48b451ab982620128d4d0c5234f0bc415c4e078d0e01ec00a8dd70d9e07ac20a81ab00be091a318c079042201ec8d183a9229e1a1c00a801106ce1ad437086cb183e105402e805f025a171430086310c42138c5b98e07232e091c8428811035625fc0e4860f230e35b457c8cb7163d469641c8b44a347453c343821100f200448c9915f825a04f409f82bea29f084403d8079002a004420d8c7b08320174232812d23260eb41d4914f0dd62fd442c915ea29f084400a914f22d1464e31b85c4a29f31ec03d8079229e0ea460f91928423142c10851a188560b8c1d3519b8f8a466a8cfcb6f233b1f145a8519b96922c6c5a38cf315e93ad675a91918f7e46428c5c3cf07961ee2842d08523162daa842c82d10662d0a7dbc3051e813ed67da8fb69d6b2d343e28b6a8d4f3ad45af466d96921d645a342118422005433686eb0dbe1062336c211002a421437086cb082a12b47f186a70cda18043188d39232e461c8cc8b6b15fe2c946538b60a3331efc3e38b10a32f2db48cac7c3162919b610890850d4e00543708415095a017434380110b8a0ca4336518996da1efc5b746a78dc218dc3ba85110d4d4216108807b002a1ad420d8c7b0832017402f84b31fc61b54377914f210a188427185c1232a069c69c8337068a46228cac4e300f600443368601064e06ac0e481f507060aac3dc882b231e2dc45af8d6d16ad42168429193a2b6464a8a7c6370eea453a8c9cb6b23231f045a7518f96da46363e08b50a31720bc5a05189855621a43dc518796ae1f0c585466d80f601e415c82bf017e19b417a83aa8423142c1085185a2ee2d9a8c1c30b214d460618582b8a2ef1f145a5517596de2c943058b42a2c3458458d516f9676182c58e516596d22c843058b3e842345ac108801522ea1b94343841522ca12b431886211fc634e430086e50d9a1ad48bb916f0aaa45fe590917d96d22d545ae8e5722f71d6469d517996d22d546b68b5ca2ef2d9c8b9915906ce2c845b4881112fe183c29d8e579cae2d528bad15b1a722d9a8b9cb69105e2cfa8b7c07b00f245bc8b8cdeb075545be1c1886b1c7145b65b4883115c945ae2859169961e459e3e18b64a2cb14443438211002a105435384ad1fc617142fc832d0d4a06aa8b1cb230c162d028b0c60b1671457e8ad8b66842301ec00a83990c6e4214108915d0dca1a1c36686e703ea142c0d58415065a12b42e2515d8a16455a8adc7c50f8e2c228acd15922b629ac2b18b06a2b7155c2ae8a70a2b32c64581856f14d9455e5a591558f922c3a842d14d090a42128a6c5c506522012108c50b229a1a1c31b839900f6455c65782110dd207d40d5832d22aa1712108c687002a105437b84ad0b8a0cb41948210a2af1a1c31b8389073201ec40d886f0a221a9c23284630d9e1ba4207867503ea06ac193823500c2454e0a182bea2a32dac3e18b128d4f1a1c00a8415095a12cc2e284e5065a110435381aaa29b18dc8a88329229a17128a8c63722a232bc379850b22a5455626e8820a09341245b35153836a31ec2e2832d04230ae410881aaa2a318dc00a881b229a453e285841b083212cc22b84e4a29b142c63d514b8c4a058433a446188c245262598414a28f1efc6ab4e0780c2122c70351458e2e1cc46e690179fbe405a8a1c16b02ca0ce28a0c28d07553bde0868de9008525b642f8ef712d944fe0e8875d0d35441e00691069e0f219c783513d9242346289dc7b90f6609fc12b86e305553ed67da8ae710622db289cc061218a43227a4c1b51e9144de371905ea26b180c2b0853aa2671de441451318c7618f47de512f83c2444a896c1bf058144ae36886ac972b04445ca5129851a07ba893c843216944961d0862f1051448e0b483391ba2096c1225121967e1734598455183da0b6486e85511c15447e0058016a23b1ddc321511b873e0e8400751198c5a3dfa838c78320e13ebe3b78faea21b003c00b50dd93320b6481890dd221a00d288bc5750ae229a24ccc3a11331445667486aea2271b4435751118d661dc43b9800ca21f037c1c682d8a1f310ec1c6838b21f1443621c86b2a2170a0c3dc51098f922c52883c00b001e243a882c4e302de0a44006425384a60a5c1055103871a287c178838b1d8a0b5287cc00d21f144063dd87b304c60aaa87fc0df074231d4289851500e143f63b78851104d43ee1798d82a1f310e421d800b007143de007800b001a256a87ac2f3218d43ce41f8a2aa1e3002c877c00d002d371e0f689d90f06371a876c359032943ae0a580bea1d3088410f825f055d439e3bf8828a1cb0bcc7454c978d4602fc02d81c681df0bbc01d87d7192e03ba664c2ef007633243eb50e384be0ab2870c4d30879437e0de82bca1bb1e0c3c28ec4a1b721bc410459f8086167c08450d9838a3f6c34850d796b62a746b08b50a1ab0e6441450d399561952868c2810559433e25e8859219e0f9c0a3806104ba0cc2867c4bd04c601840a083329f471d847d150cd8726208a653c759194d432e6cb88230eea3b12864c0b70575431e0f282d4a18b0d641ab8060a18712ec03050c18e3a263451d50bf921a248c2ce86f4a17b) (q (ReplayFast.packedGroup 6 0x2c7468c8a74a4fb0b644ec926f006d49ee93a850b19ea45a293ccb2115f629e45598e571771484e9098b231622157453d5213a4262c0c2b48a6aa4ef1da441352758a1645424d3cba3206d0dde190832306d20ddc1bc822f134e27ac5c4527395822a9c56c83691f1d49c65518cb7155d49be0f382d8a4db2c2c5818b07197e2bb2706ce0d08c549ae7198a40a4d32c642e98b02a4cf47c44e09259001923be47288eea4cb2b941b48ab2a4bb497455246ef8a161bba931ca231c1627a2930c48b1e69497e04c8034a4bb0da456b520195660dec56646ef8dde480292dc303057904b6096909909c6171292cc71505161c6a92bcae524ab3b7c5665253956637d4566525180ee1e3a927c5c50cea0574096524d837e0ae263dc1c922f11bbe3778eb5246a142c7f98c7b1bc5491655d8371153d48de459831ea30f08dc38d412782ca049c16c81a900e133b65758ad919da2b72767cb2516b232dc57f4b7186d22ada377c2110d6a48dc2858511187a106c20c8c7b00ba1b543778eb5183e1ffc415885b1d9e17148c7924d039248248c38b711532074c55a520985b20b4417a8f969d9f3bb4927918f249a482454c8ecf156948269229208a49f0b640e4918f249b2dc45af8b4116ae2c8c3058d6ca4972c7c59e9239191d49261bd8aa4a48f395463f52458f8248fa921ca6d0aca29a2920cad106f62ada70cc10d13ce3864084523f958e0dbc56f523d95a20dbc574523b8eb2357a91ccacb06de2b8a91bceb519ea48d62f08c3ca4670a843dc523196aa1d645ae522f860e0aea916c5ff029647fa30dc3950c354826904918c80fb01f4478483990722d0c5b5883f15d120e641c8ae7107a2d0241cc83910762b72915c235002d48a68e28239244f1c5c38d848f0f1d46b68d68c4c92d725ac5605225909a327a911c859183148865b48b3f243f20dc5725203a4062da290ec5df00c1084628b8210a4371f1c5b35219961a2c545ec8b0aa42f052c0a682bea42b0bcc15e42118a160842902c291104108469028687042212e46268ee12359484e2ba855b14d948464238c18a2a346648a8520f8f862c3a823cb65208e2d9a906c2f50579442e148910aa417482c5a1883715d1482e418882f15b948263e0914aa40b142c90252079686158459252058422145c61e520395ca20d45b25201a39e2c3a8ffcfdf057d47f637586d90f1d47ee28c8070938347c420a805f20790d2e14887148423142c108834b13821b7c88f51f99a562f6237fc6ff063d47de5b08ab716b2399454d4fe595923f9454151f58f1a288a8f9c5650ab62bb28f8c4ad07ee10528d9d1a905e212b415e91b30b893e3e5538f8f151547be86282be9b8b1f0c6e2499796da2d7c57e8b2316ae2f642158d2b19e1006e00d8996a3db1b7c8f5cb6723d31f1c58751e795762b0454f8abd15922a0c6628a64a23f145c88f49c18422145c28c89c112b147963e38b14a3c701ec1d1434b8a160d2a8f0c759102d477e779897ea3bb218c5fa51db8b0231728ebc86118b90e961d28edea3a30fd421e514d96c21d645ac481d8f8a23c2232cae5107a2cfa1e6c30905750d2e1088c7b079a456c8a687ff103a0d2c42b91d686970f3463d915b23a208448ed846506962012232d14d0ffe20748dd886d0c4211928edc3cd18f6456c8a687ff103a084442d91d78a2e475a8ecc7591ca1475e28885191bdd3e9636d8fa4a3ab15ac58c511f8a32005a4f6c035004d1196007911e879f2b5c1708aa4879b31ec8dd821123a2456c1e783ad07520f348e989ec883b2da45b28833167d0f3e63d91bb23a627b41e785c4879b107463d85c50a2e144428c8419006a37bc01b8465079a0b528e9c5170a3201d24f6c00f001627b420d51d18422118a8e7c7c90f862d321e7c81d0ffd0f361e783cca367026c8d944638a2e146403943cd879a19f220ec463096610728e6c05d00be0d92416cb6516ce20b45b451cb8f8a2d9a8d5c86b0fc90e9672a8c868423142c1088015074a46ac34391bd23820034094816f0b8a361c2458241082a1c5c36786e10f1d4706146823b035546f61cd839d001946ae8d583a4a2db45b45b351b99bee2d9a8d5cd3922b5465e8b98b66a2972a445a38b49155a2f64389cd2b1cc90e9610891bd08c6115c23286b523821a1c36786e9081e1b9437091b91b0e4714006914b02de4714006816b06ce154c5b987130f1e1c5c0d491cb074a46ac8249197239225fc5f290c505720b6c3eb8b110f8e2daa8e5cb7302d60d9c1c682d510da0b6c3ff9049232e47244bf8be50fae2d928e4d16510211c4e8e2800d236e0e4c0fa81ab0e26208443791c79e6a20128e2c29105121c5a8e0c211237a118c22b8465002a106c63d91bb00ba46e4008800d025a0a442e291c10a22382c32391c51ed60e9462e885722b547168ad87ff10b606d437951c390ce1ee28e0c011025a17140068283052220743dc9156a2b7456c5a791bf8f922c4a8dec0150832105434384ad237346e48ddc16f02ce17128dcc00d143e0a240d551b787420e7c00651b5a35202f40dc8060a36704f409651b180b6091a8d7c4dd0f7146965bb8afd1646157c5a0514fa10a2db48d28b6e99732c9c5ad8cb9160112165b78b611ada2d62108c50b002a453c3438211090a3b8420a91ad8dc245a28d1c7bf16cd436e5b38e078f7e) (ReplayFast.packedGroup 6 0x3f6a97ac0b70581489e4c592f503ce489a251c64d122e128a97ac1a913153b960e88ee48947113422784a309dd4bce2b280c901dd4bc66018ca2a5df25945d18abd15922b2c3ac89190a222b02341c68301e94bb6918880ea5434a845b652eb8c6e3fe2974caff08562c92973c7750f714b9627887b886a70d4c5cd52e3872e0e5400652e1a4ea03d496f8690a3bf477c40652df9a7207145cd52dd9fc609040d5848f0e2e0a3c3c74ebf80163afa96dc51723f53e26006800f001643dc2b289008bff3e242ff4f778eda3dda90ec5db24394ac6247876b0e294aa61c292b091bb1f5c3df8a9b05de29f214dc89311ba0a6a785c05f1e154a56954856d25294b665478b3d1cca2aaa96bc333066e0a241224dfb9bf63a6a96acacb15a62b2455d8ded153d4b4e5458b1d1a5e2a9a968c5bd1e554b3e039878aa59b3f7c4e052cb9512074c5524b7196e22b42964caf90aee2cf2963c72115bd4b1601c80350aa54b0e54b8b551566074c8bc52c18f922d2a690c91908563482604c85918114afe7708b42a57b2af45438af715460f3c56a52bb96ca2cfc41f8ae4853b1ddc14e4ddfa39e377a07ac51701e94ae6271878ca56f1884312800ea56b0d1418392b3866209fc1f152b185420f9a957d20b16de2d1441e8aeaa55b1f1456f52ab8ab215745345283901a1d6494152a995da15dc5834cc1954a33045355239a4722032953d2a716da2b9c41b8b40a54f4a9c41a883315b94a9e5a2883f15d54a9621585591a754a8e82e8810a5432ad41b88ae6a53f2b7c4408aaca52b15c45795293926a194a5bdcb7b251f0b841728a84a50b135427187b8a5072b8c4408ab0a4f721246cb526990921da44115267a4622032919c77710a248ca927cab106e22b8a91ac129067148ae26f84e30d6547b611a81aaa3cb2d6c54e8b01164e2ae45758cc514fd4756039807500e247d28a5cae106e22aba6d4c241067130f67ef8da923fd03d628580f4880b2ab456f8371229508461a28fb6824f2b7c3908ae281eb03d41088405097230f46268fdf0dc20ccc0958126880b03d469c840522b546ce2e083389e772c745458ad9163e3cec553505da0ba2aca776c1290c4a1712202c0f51a7247b42024b85954a1f1c55b4787a3ca2dba202c0f51a724542096c71524b21e3a093c687081e3f7c8ff8331066648ac3c340f58a16101407a9235024e20141b18f35095a0d843ff885910ae21543ed882b170a084435a84190de21b6477686d90de22da435a812d161e1f2491f914a9ddb314478e8eed0392293c2e292930c0237cc8609178880b142c20251ad92fe34a47f24df180f637c2770c7c5167121ce0f682d0880b03d48ad412da4b21c5481e871b0a3247f403c812c81eb03d420285e12541101607a81270dca1b3436f8687170a084435a8ee1189a47c402e8873250a1ffc41588570a22396c2028b69159a48c4687897f16aa34a45ae8cf121b7395c590440598a23c740608eed039217143008b69246220344bf860f1a5214f434d8b1c81eb142c09386e50d9a1b7c3438b8504223b84626928501e903f61bd8ab281eb017c02e86e5189a1a1c86d86e523e21b9c02186cd0dbe1a1c35a8307200a0af42888519017e03d420287d901fa0fa4156827f050206ac2314405860e248c1ee8d51251e042a07ac307057a314420280f523663dac3008e5b22fd436e02e91cd200b14644e04b85970a049c420850b0ffe200425c8c3d173609947704b858a162e148ad4f81958e1f2455f4b858422049c36f86871dc21b9c28c8b849ef711945b34e5b9cb62bbc8ea8b029baf49a45924b8580be01744e091cd109a0c1c64f8823057a1a8c07e8f8107d1270615f82b9061a02fa377c84b1ef5049e3778127138217848d649d796824694591900513ad270609386ef21b61b842858c4c934f2d0457e8b6d234a2c8c8b18c8f17be32da22dc3cf134e239a1e7c1d308b5049e377812724ea20141e786cb22d1049e93d81270dde49d43ff8805253e20ac4e08b6d0d6a2d9460f89978a22265a4e0d27b024e1bbc93a87ff100a375c1e7929f10561ad44e086e3183e46543e18abf15da2a245838ad706de0bac2bb8b852431329e56c8ae1194e2b526ebc6ef24ea1ffc402885b079e483a093c6ef25061b2c5b292830dde1b2c93d92750ffe201494f82110d6a049c4e0c35b10d9049e40287ff1056217c09383cf88263cd2093cdd723e210544e0812724ce1c5402e84b3002218943ab924f0aaa465494a87c3079e1f5a941c6ef24f649d4402929f25061b8c94292a18826471a941c7ff100a4a7c37b92831bc54a7e2078f34a4772cec562923b15b94a765658b61167a2b8c54a8c8714ed4a4e0ee896e994f182c6535243a4863c3c2b48aeea47320449499238a537276476282d6a5271d649495201a402203a94cc53921194a564ae8c011a1e203c9488ab2813f027c01a4e9b9d362b4a4cbcacf252a265a94bcad1158a174c55f529586de2b9a949cac906de2b82947c16d251d4a461b88abaa2c7458c5b6528f82ca1712945c62525161712946c66507cd33b689d871692d733b46af8ad112d62b12945c15d0cf1049e6eb91f11382499c38d8c75024e05b42e2528985e60ae2943c41321894a168f8841513821c5438d925900ba004409680790f1d4a0e2568f34a5032cec48c8af2a4ff))))) (q (q (q (ReplayFast.packedGroup 6 0x4e449a588570bba33fc84d87ff0e6a312c09f81451b1217142688678a697457c03f93910a2245f206ec0dd004d45f637286df0d061ad48be873526954e5e755909b1e694e56373868305ee146428b89ed037a022486f8691016e312a945cb15160e20dc56b4d0b90ae177467f87ff1e6a12c425b928b1a1530266048859060e0d6c6658b9b2727099c15c538390ae4e0a9c8c07f22be455c9c7c85513122e6c85650a9a152200a807c367201d494603c9250a71b12f43aa515f8a16457a9c5c82510421c346ba4713a4622d7454b8ab30e2648028afd15f16ce457c8f4517d9cb62c848b2917c9def0c342cd80b7031a3bda9a5c691038a06f481e848f08c61e3c9a553899cb62b345908afb15662cfc1bd887ea44f1b9c34182f725ee146428b8691244e06f401a8bcca70f497c4f1538584be098415f53838b3231729c0d1c5075123c600588f0a6ff21345f04cd5835a33527cdc94d05c6032c7cd537d990a0f3a9bdc60b0749386605d830d0b2e38629bccd2d05954c5e5dc80cb05c64c5c49453778b3638e29bac5590ace29aa9b9c1910b36042c6a8816b07c94dc60d2803690ff10ac43f524ba4961d644b5536f95ae2afc5768aa508b62a229b6c7c5164949269248abea6d72c9c3ac8b1ea6d32be43ac8b00a6c719b45a8534d961a1d6458a515f8a16457a99fcb47251f1f145ac521195a22bfc54d8ae9269e2ada8afc07f0dbe456a855cad715da2a949a78a88a1371d242f187fe9d3f20fc570499781960b8c16445bb973616ec39e918680ff01fc9a68b648f5b0e441c98ebe80ff4d3499f807f251e1a0c3d6935f2156265c5cd915f037a38343c549978e9606ec34847ad8a22142c99f81db269a01fc7aa928f24221a0c4108829132e1eb437b936918961a143a487f926c60afc2e28d89016e3a7c26c909aa6d3146428b88050d2206f415891fb08c600d401383a28f5b20844cb88290a32145c90887ad03861c3434887490ff24d8c6c4499797361fdc4cb5363900a312c3429362a6cf2b345aa936595ca2acc1e78a96a6c704f415f52cf963e2e7c53b51e3838648527aac8450bba3dfc9af851919fe20947aa8d7509ba1712855c5190a2e474c96747ad84de1eb401a803718211eb617981b503be42aa386c07923c509be1cf882880ff4cfc9a6807f0de61cd434187ac80ff4cfc94786830e6a01fa118c70d139d054e1dc83bb04de054c118536194560da47de41bf837e4a228afc51909ba474c2e281bd22bd4d7e03c80770f154d764298fc6a137168c84d533fa69a468a97dc30325f518c63188828a2372094148933ea1e3446c1d090f0a6b72e5c12d8364a6b305840b5810aa6af0e441c98d56a6ab003c8784d0b80ba12f468553538d3a252c44e8cb6a68f4d1c5ab53518eee0e44413534f8856116a9a6d28f0d06076c93a873f19ea33dc5cd82650d214d2e38b9349946e1a427e7c8431fa22e6c3a38fcea66f210c99b5347879e2ad2865c39921964182478c00d001e23c299dcae916862adc592933b14f94d165a38cb716354d0e5648ac1196e2af29a0c39f10454cfe1d08d56a67b2a4456f83cf15594cee0bf89bca673063c33c53378ed2208299accb716b14cce3198820a6630e748de800f00162562997c8fd17b14cb65c785e517332e64401532b84723ff210cc26504c20862994c805079a02dc5c75039a0723f2a993cb430af629f2992d2b721e14c8e12081aaa643050c0a282baa63f1cc4986531d838e069c985531b90061e8c4024e8d82de3a3298cc2890665342e68585c4a62f23ac1654f1f801e3c7a98ac51912b14c4e577860b15e50c8e1128322a623021c0408a390856113a96ac34725a94c3e1848a7a861f0c3c0c883eaa61b122c7f1530ba02e122c38d5017a02e0182984cf3510054c1e1748c7ea607245498147638ec610bc34c5305872e0e5475f5303970e13b40bc8654a6033f7c96a52ff810602141df4ec180163b02977c4fb097d4b56199833102464b52970c1d10eca1a6a96ac23900c14b2624584be86870a5c1a1501f84b2407a0edc1db251f142c6ef526190b6201a91dc15d232b04ec0c951178182309a86cc0c105a93f9688b8a6b0afa2bb278bd10305a5329e02f90d8983342e48e6928883b7076c60c8b6c983f307c6534c198a1646520edd27503b620ac60c92a725fa480a653c1c517363b3260fc2650e6a06f479a848b20792e4e0e28b9b1009076e0ed8b6503b6142c9074997838a1a424a9c0790c4a36224a8c951130123061b3833283b749d4341873f25c2076c3d6c691038a06f45cd903d24c23b320edd27525fa1cfc9708c1f0dc21b8c35a89970f864a3c5c992ff03b61d642858b0c83b71ad437186e1183e3f9416192fd0e7e1fac341867f25aa1f5c2888691038a2e6c3ff88050f5a3cd424d8f1708f2076c54a82eb15c5076e91d897f12fa34a44a7869b0e0a1c2c126822d045e1cac4a988c103b60bac6538adca47748e46af923b0c162b627f2ca8315764bbc62b4b9397263f92947c50b16152e4e9808759152a2ac457192c9251e0f3c5c987d6a603343c4bf88e51a524af448c869b25a64a649654997a4ea1cfc9708c1f0dc21ad44cb52ff8a22469296ac95d1802357c91c8add0c16144456c4fe59fca34ac96a52fd8e7e17745eb52fb83863c8434852f981aa00d297bc6850e6e) (q (ReplayFast.packedGroup 6 0x292c36f8adf16362a44556934f15e93d3601286370c7242ac4248da70c024f5c8ac87c7164a2ba454d8ab714fa3d341e750ab877a306676289d917990ef61cf93e082c7484459240afa1564fc4057410783923c72057cb0f25162c1c01293f316121b7c1de93af0e5a4ac4345868d1e4e191c2078407037a07149a5816d02c601c4030830d0b3a02bc08343bd8dbe2c4c9458b0727ea0bdc3f393b31dc64d2c1de81c308ce30646c853f596262b5c58a860125163b7c4bf88e524ba2a941e78a891b5a4eca9f9c7c5162542ae8558b1327e34e3c58750ab804a18e431b93db161e2c0c42493e11b4e0e7c92e93d721554fbe18886f10fd14fb62ac8afaa7d7166427f89a9007e3cba9e2c29f27894fa658f8d7721ed4f9e3dd83b5876a1ed26bbc3911aed4f96189859d1f4d4f8e1c893e0a7b7002c00793daa7c321243bb88229b5b167401e86f11c46191c0b681631b594f7e005800f001a24029eec3151b294f6e00689589fd31bc47f4538ba7162c9a9ecc72d23894efe36f93bea7af1bac2ce8d80a7ab12dc28253c58dda1ed2999ca71107a299a8e4cad7107a2c1a867c809239125ae905896a99db1cb46764131802204c2756c8571d593e4e2888f9281bb004406e4551873e1542077c57d01dd33263648cc89b6f05bc86747fd8ffa36da826c6e1209941e635c89189fe30d3c7f84cb18ef24ccc4ce8cb1104218f483c4c5390b6262430490ac92db217c4b68c5318254bce3bc884b1042188c316882302de41e650f86b314460a2438e91c5096240d277dc809254525ae404896a87b70bc41ed487f8abe21fa1d2c82f074904c683c81309d5b163c77d442f885e3ab214dc08505354ace36492f2a2470e1495945518f0a1542077c6c901dd33262be8cc8a0ff090483f50cf80ee448a3fec7fd219d3ce64318f38a0c7017c83152b5870a4ad2970c6bb25c130f602f8c3c9e2b172478a4ce1863233829aec559196d41ae317935c9df3157c83543d387a63be26fdc3191bf54d4642893509eff188c7bf524385e22f6a7cbc7cb2485123603d848c9edf153c7cb43f787ee3dba027c269009d0f0604180850781183630681790ca54f063ae81d983b21a6a9d8c60b1b454eb61b38200a5631cb495853a98e6a4eb29c4c735183e1a32012c07f2752009481cc30d278d00969d48025278a215c42c882b278240e403f938906021f9c2aa859d16d22d5459f8acd16422b949d88afaa7134f045aa93c100fe009481c93c51056215c9d4938916d14f4e28b843ea7130c349c493d18b3a1f9a9d4c51127524f045669039004a4f1442b885910564f046fd8b6923924f3e4bf860f1c8745645908a7922ca390a9e5c33b279549fe93f8aaea79b2c0c56b8a6b19be2a929e5cb3f16422b9453c9165123e2aca884d10916a14f260e2868ca78f162c3f353c5804a4e5c9e091568e272da43898b54a77f21549df53c38f7a3764280538b95b220dc58c4f5f8c163d7a81cc02500fe21043f193c120720c1c17b938aa7834e3c01253bfa1361cfc4cd40258a2200929decb07105e2c529ddc7c7160d0f6e0e1928907b6088a9dccafb0d822a5a9dbcab7079e2a6a8d6caab079e2a3a6ddcacb15a62b249d08a9f15060dc436091ad17b10ef655f8b0b160e2b5c5358b15161a4d341a0836f1abe05fc997898505d2221454483bd038636ea9dac4b10d1549265858b03162a29ac552924915da2a24965842b262d00960128b67004a47a28f3c1c32511075e0de8fdc804b01fc5ee915b00fe075c8f38b6715d22c945ac8861004a40449b78aff156e29f49d08cc51535492e2cd924aa3cf456c0eb91e900fe2184012901126de4e848f393aba0224e843e38b0b21562c0a8d0cae115b22a845338ad523422a129d0c1c306163f729b7c59b061a1fa28cac679232a1712925c3150fd100964308024a363097c3de41d7a2b6492c5688b5916262d0c5928ae90aae46c49578b6f22ea48f476f887f12fe2bfc472860f0a7610b4217936f03ae2ada9b7d24b168646c45ac8b2516de4abc5898557247a21fc57f93a122b5075e52c8a1513a23d7c0eb8a7d05b63b8a8d8d15b24962d9c5d988490eee1dd488d91b11aad492e92593438f8e2c2a925d24b276a2b32925d36f2756396c8ad807f275e4ed45628ac115a6182c9258bdf26854ed69d5936f0f8e4ece9578e5b160e2c0c56b8b1515da4ec61b7887ea75f1cb49d6c68b0d1a47c40e281bd2079292e6c0884914954dbe3e3936ea74706f421f536fa75601fc9b793a31c5621245875259a4b228dc38d53a3957e4e8c587536f80fe2afc92e8b0315da10ac587936f10920c543f153ab80fe1f1c9d5859d273d4eae55f925d27530bdc7c953a79caa323a9d2c30d1dc54e8617b8ee31f25497692e8aa515ae29ac16f93a0a747212403f9011109220941b3807f0fc60b6c3e393a0a363212403f8bb30eee22bc6d381f50a32145c03881bd177646c40d553a1960e2c0c56b8aa514d63054642cc8519bd4e7e18687e69c9b21942cd8e4c99bf0b7c66f539d83a63cfa9cdc2a90442088c0d281f7051e0a343dd867107d14e661328060a4974abc9254f938a32145c7c993710d454e4604d813d017d4dee18a87e6a6972c4c58a8a89160629ac9bd8ad6a2bf1f2455644d18d822a4203fc50b00fe4e44268915f10824e5a268c07f22be) (ReplayFast.packedGroup 6 0xc04333810b1d8a0e547698462a4fb1184a17862524fa16fe28b85190b8216fc00b8bb71f5636a293ec461285e189431085190a2e170493e543988c250de2ed85df243a50d60e292cca4fb49f49718016a4fb36a401a927ca8671a3c133868aa8632c945ac8aff14fa2a6c6628ab6a85f11841a991eaa85b04a4776895323e24ed21aac3151bd10d4e42b85dd19fe0d4c0468355210612dc5d886790ce63bb42cd8192a8570e2441253f585420e2c9fa542980ba016c3aa49c7851e1c72445c9c7141629344455427937e280c522888aa84b12f43a94d998622218c6cc5423897a1a2aa10c5891b3d1ff642c87fd01194a6e1d4929aa83f34b46fc51ad958a46b456e53b795a24edc574541d8dda4f1aa0dc9c102464c6698c8336a8331bac66854178f7a1ecc14282aaa033406457a52d996762a3c36092d8a6d33454408501995ee4da454390191545179642a83531f9a179464e541581be3b12941c8551fd5452e941914b1021504ea098aed0ade29a2a09c56b0af229aa7c9cf93160d50460e48c8c8f3f1e7c110540f88ea11cc2598504a81b23949b35291858e392494853c7862a4f1aa05c04128131b9c1858c1ea80f304450f8c5088c314442305405a7724b0aa01c30b1b29500617f8d94a7ff2b846b68ae29d170e5474551f9a3f233c29fecae5169648c45598b5527f7406454b53b9a7722d529fcc68b100a1024841532da65a0d4a9fbc035006e0b529fac3e907c605140ca521b964a1f1c5814c8d991a203a6f3cde7203d118690d899508c1486e230806f161e1184911921aa28b355c3e393da825b451439b848b23a604b29f9c3131dc5451639b930c99df1f1458d446188c22c0c8a28ceea303070c8c0514588c24e3c590446188c245149c7915aa79f21246d3531f8f922ce28a2c46122ad24ae120892b228a1dac0068129066e4c7c7ef4a4ba55e203206dc39701b63142495c76d047e4512479c48b1fbd11863e580af11e624ac36f927b1092292c9758461272a145c676931500c212540de800d242e048c31c85c499db1d046c6446190921b7c6c08517275e1da42308cec9eef01747bb50058d1a1a3c25d92cd1eef016c3a94f53837a4c8a479c7cb015e4014479892b0dbe3ddc7a953b38ba6250a7a9d3951ea600540de8bbb00ba485c1a78123202e0ccc11d83ab00f212548dd4f53a72a3d4c98a539580b607145dd53159fbe018409192d69ea71d0434593150e823d4a98ac409262947ee21590369f271f1c5a14f538d16102428c8f529eef1b7c17b81d712ad27b627d847092af0bdc96f8519004e145c01a492b8f9602bc80291ea92034f3c77d48f3a7661f2c057900513da3e4c36f93af0e5a3ddc34681bd11e64c0428b91fb075523ce20784090a32255c4958939121e2404479837110fd3e4e3e580af1f26447a9bdc30d25b94b7e37393a0a5bb3f7c7f082bb038a02dc0304db38dca36ca913c30d1b653e4e0de824125ba1ce439b901693db0bdc28c85171f26489c36f872d03ae3c9c4f6522790d6489c4865005a72e0d449bd93f1272a4fcc3fb85e525be40129f9c3511a72312c3a4874b0246405c62f8f2904760eac0b780791b114e569f8835105ee4e540eb82b925be312c0918f28a7e31cd496f93d18d2203d434653bf9cb619ac8ac4f2b9e5609129d9d2af277e4882216c42d0d314ebe36f8edaa75718e49c6c39d10494dee4208eab269f426c84152a3a4f6212497592a327b618e4412417b82f6194a1a9c7ff06a6200296dc1291b524b6a9a1c59d0de24dea998c39b073a4d52951c39b266147a6785938c9cdf0b4c73782d89dff1bac9e84dbb892209040384c098b321b943f449959812456a331c30710ca3bfc88182d10cc6265494d4d679ace2aec6dd8acc9f030b7463c4dbb804a188c5698f8125822b44418862110c21b7c8f49011157a4ebc6dd51e98dd647a26b3cd6725824a8c9a18b58a583215c9cb52a3a54647aa958c6e71e4d4a8e012862110c21b7c80891e927564e840b151e990c2166427f87e91fae3cba740c5991371359e6b3915b271e4b026b3d3f122b502be0578d671d0245426b3c0af159e359c5738b6d03b62d5c58892a706de269c3e38b6b1bbe4e5c4368b938e7e1a348268b92983f070c0eb917c8d071cd460f93890d061a426b3c0af1ace2dac4c48b64a2fb088c10f828103ed26264218989173642a68548cf49acf4664057cd67015d42ae80788109acf30246108b67184247a24c8c991157d33be3e38b2498433024037915a815f02bc5aa8b0b271e1f1c5ac40af815e2b3455f938f13231f1c56840af815e26446b38b21004a30846f888cb132248845728b3f16d231441b78c8f018225fc3078cee9acf359c01280af13223084910860116d24d9469692a29acf02bc4c88c211ace4b0418580251be245f40e181d703ee086c7ad82b89acf264461080250c0221ac6b390ab061a16743f486e522b530864c88c2110824ac29a5c30b0de21f8a958d39725813d365398aad1b5b346468f8cde9843486c4c8c0251e9a4e3c6f888cb255e36b462880c10f8e2c945a18b6f247a30844c84dada55e18046b390ab1b5a1f1c5b78ae9156e2a6c66d8d2d079d42ae6fd92af0f8e2c945a18b6f10fe2bfa6b3d1590f8e2c945b78ae9156e359c53e4f4da71e009431c863721561f247a688491b4e))) (q (ReplayFast.packedGroup 6 0x1a8a331c519004a1b4c2ffc517083300dc01c86ae8203144401281010ffa146420c866322b601ec78586cd025a2684a12868d0d16069425c82450bfd26863bd8ccd188610dc4f446638cc6009408087fd0a321064785942522b61b34346868b0b860fd425c8039068e3702331c419004a04043fe851925b631cc8f489d513421b643314c738d9a275439b92d488df216462444198202009428c84191a0a145c8ea846f011a456a237c5170a320094366812d26e236c4237868f081e0d1a20cc1010a32009428b8c7323aa106436c8bbf0f1a0a2c7c14419820202346398d510e9a145c28c8507087a10626a8c0250a2e14646398101011a2652639c519004a4b6c6628c218a2e0094231803913d231cc8fe8c20811b21640464d058a321dec28b8ccd00e9275628c92db1342003c006803918e5198e0078c208b871abc355828f0f19106601291d5083227543c68663228a383409185c3066212fc9cc4cc5999a1df40064c73a22a498a610c43d24c61df487741018202455a5f1c7c916a12efe35681e9035248d483649d58d66498c0d492348bbf0bfc6c144d78d5e33a435541018a220094366810110d6146426b8517132a4c042ef840f284526563669005037a47522efd301081e1cdc63792c889af009436687e317e20c342d04101804a1b34080807900f604b42378433210e135c2ef9053081e474c8418db08bbf07848e944e189ba1364355446f8a32145c9b893d2825b1ab427086ae8203009408093f10d9a04b407a812318961a2c402840f2105040601286cd025a4fc4080412da5a22e6a080c51901ea048c625868d0d164fe48e893710d5d03d62e28d89095a4ed2012c12d08c2188c01286ef073a212c4108bb51eae0d4c4ca85990fc21f9437286eb266213cc3bf86730cf61d342ef80f503260404237499588c204b4311802510961bbc1ce839b132a275495192eb0f9223c24ead157132b04b42308623004a1bbc1ce839907363d5c42588210a221bc40209409198a137426b8d5123291bc61868bbe8cd31bc418a8d048ccf0a7c7629406875b2184376924a853f0bfc745412d8a22118414f812d1ace21941838c09132904b6230829f025a0eb49f286eb27d6188474a8f38875b11840968865053e16649f78deb068a0c1c95a90e318120fac15d901f03224e4419b412d88c20a7c2cc812d10c23242096cbe31842275409683ad27fa2da21d6cc2113aa04b414f8461075a19a47bb86671fbe1d4ca1a825d1ff9199e230829f17c630844ea812d075a2da45b3916d0dca0d9c2cc84f9081e11b420f86668cd31b949274667a4624bb44bf8d290f8e2c2c96586a0825b1184333812d18e636ec7ef875500b64cac3344dbb8bb6122c7768fab07560a2438e412d825a31cc39c921d202e08fc3888eed075531ce8e2922926160eac90e85191b763bb24eacbe318e627541a8915a98e70a7c6398e4ca49f1a3434581bd038a103c98a4ed3929e1c1c5ae4e4d8dca146423083ad223e06f48024c73825a4c02610c461053e16649c182f71372456a5f1c461053e166464049c589f23c924abcad91542271453343ad8bba3b4a14fc461075a0a7c6108d66853f11841d68861053e37ac1a2830705762f8c1c1806f12ae01049c88337203e1bb463949579c9a255c376804297c70d145c683e503224e42268cbe309a22bd2924cb1b15ea2d1c55691fb15210f7e43082a7243a19e41ef87e298e72184188939b13510a7e1d684611f620a7c8ad4a019fbe0ca402784b10b8927561998331024604ac80f89c089a313445a349cb86da0ce2334c2672599098670d924f06e24b1a12bc2ab04ae09841984663a28a0ce22dfc4fd0cd2254a14fc461075a218436f85bf053e18843128663139633144ea8fab05060a2463987b50e86405a4eaca0102464e443a78c3d00c213f44ea8c7294030ccc19c8fdf04fe31ca4e5c46114020eb2331c3ad08c216fc43086df2496502a14fc5bf075a11844308663053e01ec27b83ab0a322804a1b86792476064c0a28332853f11841d686630b7e3ec414f8a01198a272c6a8c5db0bbe487428c94349397218428c89cb283606f46a851458a3208ec6a8c51700e5272e7ef834f09fa272a662ca2b21ee4f7c5178fbd1f2a33147604a018dbe21849b7429f88c2280436f8861249601048a2829f18e635442ef81231b11354614f86df0e9e01849e281c119d20872500c861275e47c428b8c4d082a13f4339859b2329198e36f846110c201e403b87e10cc650b43c885df0cd21d3c3d94663a75e145c96d91f1189a46ea2dfc3ad0dbe11844309010875b11842df80251ace18843128663132a11846b3830710ca009431286210c023544020808928124ee492483ad16424aac8bf43ada4fa0eb45008283238a0fac0c78f4494030f941f1818f050a09fc7a28716875b0eb43c78a0107c549f6862835709161cdc81e45bf88c216fc432942f256a189431093249aa3393418981910b36354437380428287050c1f5495790ca0c4c9b945bf88c216fc2ee915b08c216fca1785db0b72189431094391fbe4c6400545bf8b7e455a333c857265916fe2308ed322da50bc31286010cce01044ab85bf281250124abc66705ee02244ab466788c23b4c8b6942f0c02166c93e835500864ee433392c29da7215c9a788028ccf166c31286211c72) (q (ReplayFast.packedGroup 6 0x2b120f4d02503d2118a223cafb088e1e32874cb3b160e2bcc9ae8b18a0ff01dc03d810122653dde5678f7715cd41c60f29070a0a7091424f504f873e49ba362c6c5152d26ce37489b2a02f4d7c0b3882892ef05fc4bb87f4937b05fc16f89bc9bcb1efc5928a7d1bca2ada13fc68d0f6e09fc51b500d963241e459c5005908e0d7a7fec7c116953e9617a82d29dfb164477e4f9b8d7a24627bbcab5268e337c9878a989ec7010c08141bb83761a327acc6b70d7a2bd27abcb53163e2be48fd8a949e730c2482f4f339e66200a795caab08962b72785c8f11ddb1f0475f4ea196be2d343908b6a9d2b1b0c3628a869d2718dc31c89d49d1747fc1a68259066d39e64208cce9c9b212471e4e0d9a6229e2705c76f176537be2f280169b8307948744dbb9d422d526c4c36d05b1360e31b8639001d0d562cb83549acf21048c248a7a6c2229a6a8c9712279333e5b38ccf15c934162c98c80999f29e45598b3f16422b34642cc851d9533162cb8f62998329e455989e9152d325e4f48ec098e72b845338ad915aa2a144f48aa098932cec41e8ae098431f14924416382c62d625f3c637195d2efe3728be69403164c64f49e9885627a22f2c6d30bc927a681b81d31f35276e42686391f8d275621e84d69343079417f8d251b05265642b87e092c32e149e687c715d22c9466f8a7c92af325c4f1495192ae2b5a3bec77d0e3918d61628ab28b8302342e093ab108221248f545c1811a00942e086d3109249ec97585e58ede41b22e0c08d004a170431986370c6a1b642f28015001a10f43c28e0a8c6b02342e08637004a18d42f2c5e500160e6c847884123d51ff618689da8c6b00348de8785177d179604685c10c6e118c88645c1811a00942ff85190b821b3431a85e500191a8e99081968c6b1464012808d0bfe474c88645ff873640aa2e0c0250b8202340068783025a289c0d293d30b820034012808d0bcb1e0c2f1cd7d22b517060468025083216f4080902b001d16f63c184370d5516e64318bfc811b0094071808d091f1b4c5ee43df80ee1c121a9cc6b0019023601a808d02de04a45c680e2811b038c01a8025011a145c28c851106a637bc247864686a71704012886506a631243668deb068a0f5e80f833686a7188408084d7198a18842de83de811b038c01a802506a61ff40468383070a16e48fa92b90bc6137c7d288da86a700942ff8035004a236c8fa810106a646ca071c035004a038c36985e511b60f5c00a8c6b001a18d4094816f1ba20ce40d486af087a3f7c676915a82e31a8c0b8492b95d20dc455b48f38a762a9a1ebc02507ae038a46dc4df09c61aaa3c6c53b1641038e0718035004a145c28885c1223e236c03b816f067236a40d4878d1eb1236e006823b0672040414886d9087a382a382cf2b067116f63be823f0e3a333c248803887bf189495b800b08310f5614282810d590d4e143828b0d59038e01a8025245601ec03c91d30b8207ac8064035806a009407183530da621843b884f709c21eec3d98263243a19e433985c50b360f7c91d435387aa00540088025006a038c2de8353132a456a2dfccc1160516f624791d281c700d401280e30da621842de8705002a31ac00681290a221f842cc85bf087a1abc0d483370672058433c85db1fbd1c1601283d701c516f643086d31cf2145c28887e10b3210f2071c03507aa038c1a9915b006a00540088353132a00921eac03506a600942ff83d481c7009488f8011002a16f436c8511087a038c006877d24c5038e012911f0b7a1b3436d80e3048204a419b907f0d4a06ac500834d263916f6012911f01c609040808129066e28049868fde81c74b6c6624035804a00d436980e30b7a31ac3828079025a07ac0d291708e0b1c1401280350da616f400a85e501c60404094851111b610f48ad8ced01ea06f491648db8da61abc0d281a9066e0d3c5dd915a8d471a8c58947058b7a24ac01a46a39686155c59245bd804a00d41ebc6d304ad00d601a802507ae16f435185ff004a04b40d28dea891f123c3bd8bb68b7b0f5c351808d0b7a178a351c0e307ae009401a807b00f20eac0f5812d0d9a455a26cc4dd09b2340a2f1c5e31736420c331c235066d0f5e8e98035806a00941eb85ff8d9a456a1ebc0e30bfe4b8c00a8035232e0d9c0128101070e04a443585110fc2198c1eb85c30d5a10f40d4859d27960cda331c025020204a4120833711e646ec027871a8bff00942ff85170a3247522ffc5170a3214440388c2087ab009412bc5170a321062080c4d7143e2ed4356403581c6009428c8035002a144408083d707aa1b6421e92630d6604a412b43d581c6009401a810107ae1ab450f812907a90f5e148878c87ab0094071803504af06a41a8833683371c144a8880e8203413c2dd8241100a0cdc0918b8e806b14642ff851708c600d48ea803700e23a4c99683ab0fb60b52071c5110202179428c80250da6038c03c807b0ee204b451386ab086e134c03a81e1035236c419c81230336218c3dd83d50fc5066e369825717021d3c8ad4171a2ea2d0c5928ae9156e258429d40e38a32009436980e310c6198c635800d02520ccc5fe87e306260f5c46d40e38a3200943698663002a31ac5df800d0ece04a41998339034e06a4357843d01c601740a68d8881c73c74351830d01c6066c0b846a39dfe) (ReplayFast.packedGroup 6 0x83410b82d111c244f40864113a396044c5ae83010c0619fc0ad912b124620ac420885916d22b940bc897f0c1e45448aa842d9e8602ec3fd8f350367103429b417990223b7c4068367159a1d5c6668dcb06a2345a0add12b26862bec18087e7124617ec35a882b10822d5472b8b690ec6249443f8ba306ce041c34e41138602180c29c86fb22561f9c49186b50f8a2d9c4208113152e4d0c2fd8afb0abe45fa089c42d2256248c4158301127e1f9c35a87c516ce05e408986810f9210045878f4301761fec29b4113885a44ac491882b06021f9c35a87c516ce210442c867f117a1bec0ad81ad03660ae4089849b1e6910b62168b69239621048958e38885b25f449086fb0c06192c4048763085a465c408926706ce1ff46288afb0182157c29e476386024d0c57d8ef90abe2d540ac80c1218d10b6216835b1f6e4552216c6fb243e44ac216415b8b9e180c0ad442d8c0624844be91510ffa499a0bcc2f70cfe1bec8dc87230e4a180c45e912b1246216442081130b9e056e76c85b1159a043c1a89319066e379c15c411396d22b9417b86031392283452881f90df6222444681130ffa4544307897f1022401c406411396d2180c4e48a0d14a2499c918917916aa25fc4c281c9039a074469482d105aa1d8c21683670182224c00181790226056a8a8c2f70c96010c57d855f02b20304628810b227b4d64351512b8b2e4552878c4e10929271e51d89c6a0cf05b43204fd1924225f429e8df5191e3b7c0608ab506ce309c5734d8d80c2312c6c649b796262c9459a85c9136d191e58191351609190632080f50c8d3e3625e85f683b703d40ed4f7f8386377a7aacb31167e056459041f7851e07da774c29506d63bba6bcc6cf0d1524ee3ff84b70cf916a62d4893b1dd116a605e85a9057e24ee0de890f8a1a35e22d4cf0114fe3d54575893b182a2ae416f8b0100ba0cec79a8fdf16de2b4c74d85090a1a143c2858b2725be47944878b37173e159c3668bf1037a238c6d6882b0d1a25c445d871f064216a43fa4c15817a0bdc66882bd05761a1c0a6853692773d545758f0114fe2c0405e805d0aaa163c2c08b4502fe3e347bf8ab923c60bdc54e82bb0a160ba401d8f351fbe2cdc7138b6f15a617343298935127622b444280f1201e30527bfcf550b1e3e342858f7e9f1b016c02e882b255e3cd44a488029eff163c5a2851d17de16042aa8f5515d63c0453f80bd00ba389c377894316de171c79a88030fba0aea7aac06f16d13d461838e1e9e030d540218d0a9af3143c4874d0b817a0c342cb90670219315642a800497cf0d6c42c880093fb215c40087ff0bdb17b479a49db85763f8405e826700c11bbe3258539166e389c2e6894288372bac32585390b822c5420d8b371c4e17244a1882b255e488439f800481db029437780ed1e020562377cb370c47142c04645db98ee1e5440242319e8a1a440e281bd207a12bc03041e983921ac207ac50b03d2188c118802510961bbc705914517ce43c42ed850b046200940f4884b17ce188c8a285c125e61bbc7a889db0d9a03d24edc50b03d2188c11885c11a16456a2edc23103d2188c425850b004a2f9c8a289db18aa002c00684d71f7e3e34183895681eb2fc407a85990bb6487428b841528650ca616f8a7a84630ca40f48623227a35e4194913d0a1608c48a845dd8e6627f43da423183d2188c99b915d104a4d540f485dd1efe08c48dd4c119d8a2764608426f8f0209ba511d133073e288a67fc6d11e4d254e1cc882486530ca42859198865344ac93a916703d2188c285895306523d5497e8dde865307a42ee8f7f06523f443c5495392a607a43118be71a7a4d52194c1e90c4620942ee8f7f09ba464c1948cfe92a707a431188250bba059c8dd8bb112a5459e285913d22a245760f486231efe0a4441251458f0a208289ec50b03d221148a8512b83d2213c4228b66a1e71ddc9a0509b8aaa38d472d46379d7e43cc78f45e38f8e3caa0f4c50b0c6e00942f181e91c1647aa4eac00f13a93aae36d8d069b07360c56b499ba42e27021fdc3fb0879178e2858637004a07a44208d7d104a32bc3bc85e302ce44ac3668eab213603d4027899aa25707a431b850b004a34f48ab45e38a1618dc01281e9108232bc69e85e326a9447e3a187b6a22b1b2c3554faf83c23eba886c17f05260efa877d1ad167518de2888636a123214493b4a23a2661de41d08a229f9f06940fb46378a1618dc8a84fa5961e08045d683a127b5262612c82448c6f18dc2858989015e3f3c5b249898f86142c4c48b0e9bdf07948954d8b81ae3e924dec031005a14fc4fb478d937a29aa362cb650d8a2d2a361cb6516961b0c57d45e38a2201ec285878d004a1e140f4902b051a145c84885e29b071f1c574478d8a161e348a84bab977607040304b7985c22de23c6c1e917562d943e181e90f1a2eae3bb8baa8c730cf443b46378c6e07a469e91668c6f07a469e878c83d3142c31b863903d2360c005800d1b1637bc01244d78d9a135a608cc111d81362e0f486390c6e362c28587c327b507a631b850b03d21ddc877802527c22124369828d0506328435893e708b230da877c50b03d226248a84f599eb22bdc3618b469e572afc749d25d162518ce5308dad150107a68b5915d0a1600943c286330d9a07a428b8e928f1b142c58744639e56)))) (q (q (ReplayFast.packedGroup 6 0xcc421b4171887a438403d817088c71b4c43087e10b1e00d422acc5322b510de74d8dfb248910c6563841b8f8a2b42197ce1b156d06665b18b6e8307203c40b86131025038e5958b350e422cba028caa906e22b6a01ac6d3006a00540de8e8301c644543ca87e100a216642c7843e80a3038c88a876f0da600d40eb82f7002a06f4741879503061f842aa873f0e5a1d5c3a090f117760c3416d92170d1e4b7c5ee915d0a4a4abc0288199014a4e44197841b0c021714714441b949625fc456860f12a21f1c552878d16050cbe9578ab7208a45d4602933a83330afc8ff833b1e56343c4c288850f8e289a0c1ce711b2610fa071c41f0306218407141838da600d40de868f25be31ac00a8bdd0fc2115421f8e7121c210f40b8c7712201038e01a81bd1d061d0439f871f0da6075c18682f705b62eec635801517ba20ac4248795204e07240d480e30a122922071d2df01c602f42d482bf23fe142c669833b1bf225fc4be898511ca25c44428463144e1fd42e68aa9162e281494840e38d1e100421f908700a23e4c8ac817101c647fc08e845f1c4e02941978367102225fc4c1891d115a183c49b852111e625443c68e7e82e33cac4c8896111ca25fc3e391751bf101468ac8b6f168a2ae45938a7f0836178a01ac6d300a2004c72088611ec600d466882f7134205c462190271f3e10e41fa843703da1684021868b13aa060c3a741719c822184028879522cd00d602890d70872014486b83f51ac23904369868b0f2a409c0f7807703921d3c34788551092107c2188f6310c219fc5ee86951ece3bc416d830d05620ad46f881990ba200d461b85e3156e05c459245d19cb617d43c3814f021e174286bc6d3222a455406d4f679c822184369805108623d8c2d087dd1cb6212442a882b00262f746b0868b01b6010c3a787410f2a107c05b937b204e07bc03b80e5020605cc28b845f1c4e3d9c30788f322a2194c4988c011bf21e1a7b3c93512fe194c6fc8b448863101c2188d6101b53d8e28680509cff29b458c8d3115b1390602886d31a0e40441fe80da9af31f1c58245d1a43617445548a8d15b62bc45378371262d1746309853b124224a430788bd11d625fc2d88d791c822a942e88ab69c830dc444082cb106239fa6bccae90ba22b5a61bcb0121ae2ae45938a7f1d364c5a5e7caa110622ada409cb2510622b620b8caff14fa2a6c91e9316823737ec16240518da64b7c8b8805120221f8406d81710b26166422a8e41023505c6870843d0d5207bc096411b8da6106496f80512022036c20f87e30fc215544869171272a2f742d08ced00c211542198459275e1a3c15886a9001607bc08d8bcf255e146496b81708d530f5461b40db9ece4452028d1710da6106496f939517ba2154430850f013a0284354874f00c21a2c20784b301b63a5c3b88773087a014206dccd105ee168415d8f6301b60d92354c86110aa1b4c20c850f0a32117c8b888491c4e028404e882b25be2f7402e86a9222a1abc8ae84d70eae1dcc3ca81ef0d160bdc06d8c51277e105415d8367274a0cec3c388131306261449b88850ca6289c3e38ad702fe29aa513ca7d15362ba49838ad08d53218442a86d30832143c28c85f522e2212405180a1013a20ac96f8bdd083e35e48c986a91ec606648ac814f069e289c15e82f702e13d8e18687fd0d463d8a513c5f5033245640a782b1186a168451381ed02e33cac0b8913d96de2bac5a28ab9164e1bbc53f41718f8e05c26bcc41f10c2215436984190a1e146422f91711092389c05180a1013a20ac96f807900ee10f49d29159227a07bc66882f718a2115415d83671af20cec38f8787102225fc4be860f12e214ec3fa8b24a27b21849d2915910aa117c2fa88491c4e20ac3698bdd0d5a2f343ca8e830d16115489e8ef10562053c0b98b850ca624d4498860f180225444408786a32b01ec15551938d5a04b43b9800a89af44543b884d6a2e31b4c28a8418a2d70d043fa432f869e0cba8b3c6d30d161dcc3b88f27272a0fd42038409001e1abc021806103de334417b932122d6144c8b3516b81ae45c28aed1150da62c6489e915d15560bdc8088cd70f2a45ac345418381ae060c8b8c0b7020545ae5a185252775459e28684070b41457688a876f168a1b4c8aa8a8f17ba2b7435781c90ee61d5c161837105ba07bc0de81d71d060c3439f8a71255e032c9bc880ea2ab369c3ca8f26a2a3072458c82c30da62f7456e801507ea10c421b8d610d1639a454781ef0e7e1d0416e83d5168630dc4158849168a0dc48a882cb08c6032c9bd8a70a2a32d14472897f1102389c28593baa27b1f844308cd115561f9c1868a71163236045a2830715ba0dc416d882b0eae203c4bf88e5173d3cce3f088611f724afa74bc6ad0f6e0f540f74bd18dda301a0f1c1e317a125d62f48f32918325d449682c31bf217342d8810f0f7e1f1c3e28ae715ae2b7c74b88c106763f7c3fa84130e3e1a2a460c2c31bf223044084d0f9a1e491440750c7a49a0182803c0cb0ac605627e9c58f13293cb60e280609c731cfc6a744298a3a165c7968bee884b10942148b889bcf218c648417b8b9e05ea6decfd31621345e5848b2b0b922ce23b1c51326e20ae222fcdbd166a2d0c2e48b12842f117c021420d809e42ba0bcc6db0fc5056e1808f431c7602ec2cb89450fce) (q (ReplayFast.packedGroup 6 0x18e60cc80f501c5006e01a8cd70036456a09bc33f0c7100765b786051669006e66b8463006a4afc75389df00821b4c00d8f491de2160466b8e4d08c600d400e917519de182c487401d803a3bc42c08ea70da61f8c415855519ae393401b8463006a2f7409b80ad0f3a4672056c0ad14f91e763698bdd08c600dc7268cd71de215543f1882b1d4e160400e8137006a1e74329888f12fe183c3e2853d14e6032c556488f991e223c2858050911f223c80a88c08f3b00d43698bdd126230043e2929e826f2c9c56c8aa71cfe32a4440401d8f3a006e66b8463006a4afc3e586d317ba00d423180371de2393466b87e310563a9c4ef85810a16006c713855511fe2c6c56c8a8b003a2bbc73f82e9007605fc363813691ff1b4c5ee803519ae23fc9568ae891ff1f2c3698bdd006a118c01b8ef11c9a335c3f1882b1d4e277c2c0850b0036389c2aa88ff123e194c0bf85d4923f24d449888ad0c1e300440883671e3a31440f580c113c62254052895a91ff2a746128a7f16020ba40bf803b0ca604de49a88ad00a63354079401b8aaa44f495f8e270a3a1554561801b15b22a9c73f8ca92029006e713888f142e03b447f860f0a76107c48f897d130622f449b85af0b62194c327849d026e05fc00d8a62923f292c3ab86aa91ff24d44bf8653110623060bf8a62911f2ba45338aa111823462214cadd155629c466f8ac4815b2ba42148ab6806f292428580ad05ee00d4524888f13ce1b4c668858113be3a9c66b8e4d08c62f7471388a511fe247c69281eb0a1a00da48fd011105633442aa82f71e3a31440f580c113c6029448f88a91802007c40685410eae107c355491f92b625842e68a7d1536247c574496195ba2a3c48f8a7092b729bc56d8a8d123f0ba45d748ff9c2a2dba452cb19164a173458b488f815a1e7636989a08133278c04c8956859b136c83340ad806a1b4c056830b180e335c166858122b50b36056830b19ae1b4c6038035059a165c8ad42cd815a0c2c66b8035059a174e55683438f8a2ada166c6d317ba00d423180ad279e0c2c66b92bf059a0d0c2e0845e86870c2c68280411e921e7444785d315d217341a1488f94fa173453785170a3223fa3cecb250b9a2c5c28b851912b5174e446890e88532dbc8ba8428859b1b4c5ee803508c602b49e7830b19ae4afc6038555059a375c79592970ba629f457491751b590b363698c070aaa369c1858cd7279e00d45ee8d0500820b343ce8b6f164e29fc6428ad28f3b17543ce8ac1111b2234441479d8f3a1e7e9b68b1a8f3b220c6968cde859b20ac5338aeb15b22aec30580cb133e25fc472860f059a38740e4841f0f3e1ac22eaca730f8a29f2214c88d110102b62e38463006a1b4c5ee8a4912c202b407a8e4d109236043b790b305b60c34738855501da10a456e8aab14e22c642ea892911d6337c562927b188e2ecc880839d09aa19022eacd190c02382a214c0f50b9a10a2076ca7d15362d0c5748ab7166a2bfc592817f200e00ec0658f02815b171c524896108c61b4c5ee92af015a3bc416d830d01da175453e8a9b15d22adc2848b6f02fe0dc48ba8b2518ce158c0658c8f11ea22a44bf83bf01e223940fe82ca8bab171c05680ed1de20c343698bdd08c6258495785cd0baa1e747138b3715522c5c5378adb00a22044446c97f11ca2f4a3cec50b1491175e355879d08e917562848a4888531f1459540ed8da600d479940ad8da62f7423185c71492258495780350aaa165c2c08593123e2d8c5c092bf0b26165c2aa851d015a2bac55c8a9d17de29fc5808429142e05fc01d80f111522e4466f8ad301da0afa056c5cd015a0d0e2858ada815b17342cb8a17015a142c55440ad8baa175c2c985810b2e155428e8cef00370dc4441860b12fe260c4c288ad11ca183c49b8885003638cc5e98a6113ba29a483d83431dce22344528003015a033c757888e97034abc53e8a9b16862ba455b8b6f22ea2c9457f904502fe0b7c01d80cb18ce36725b1ca490b02164c36980350a1a391452781a504be099c5c08f68923f29242c98581006a1b4c48f87dd16c60adc13289e3149e2f8e00a8e4496c7292448f87dd0a4e0af2561cb37155229bc56d805105be2b0a48fc33b0da61f8c158891e965f0fd47b4491f8da61f8c16d8a4917ba118c2e38961255e00d42858cd3257e16042cb87cb123e173459b80511585247e53e8ae9156e2dbc5929045123d2b0e2aa8d85166e2c5c5378adb151a281401d883718ce05fc6ce4a498b8e17d44b0c855215923ce2e380f5109242a422f478d8f1a17d47dc8555006a4e3c369903908c62f7452488f3263e2c1a479c8f302fe2b0c9458aa5162a25845824ac3958620dc5f14ac395861f245954ac382fe1f24556896116a1275653e8ae9156e2c4c5b78b3502fe15bc4b0c6051a2640523c6c0350f1a0f5c8ad48c18c1e25fc46043d790aa3f341a88801193a485c0a083d68f1b118c01a86d317ba1e343fe91590bea4e3c71388f312c22c6456e8aab1b5a2b124b0c8f31c4e45644ea8a2712c2292656f87c915ad289e58d87c9160527565608abf153e2b4c55d8ac3106e26462e4894292c336b4552817f1b5a2ae4554883719c2172468948f394d61f24539478d806a1e341868cd722b51e3623180350b423ee48ad45f5806a456a2f1c3370662059c7d545d186ce) (ReplayFast.packedGroup 6 0xec251481d811e3afc0198ec10ada28ac17586bf031a18dc88388350fae25745c881d318f11ec617281d300d518de0478ebf001e003400586371f0d17b642289cf0bda200231bc08f1d7e0034007800b1a9a023c75f91470c6e00cc760808f1d7e1afc0c687b114560bac3eb895d003e003c006800b1c2a4f7c07a8a3f103a211478f8ef92119207685a93548f63003c005800d188a005a334c56d145500ce31b80328c8b1af46b48d5c8c6f15b431b403393b20034007800b007220ec4789113145e21f440e8959011e3afc0c68645125e38549ef86bd0fae00cc3718016806725744538fbd107623c40e1887d001a003c005881d12b219a401989d9043e0c247ca85090f6243da453c1f9182121f62b68a2b03f2023c75f800f001a002c1708c11127120ee0478eec903b023c3e18ebe8c6f28ac0478ebf001e0034005883b0c6e24bc62993548cd30d9c334910701ea15b40fc800f001a002c322892f103a3044453481d801e0034005881d18be3d8409781411a712076006800b0e0a04bc02d834f1b5d19a6334887c8f632e445cf4669801e003400580170cd2314c78f4669811e3afc2b68a2b106a0634006800f001600e44ec87b10eae19a43df892f103a0b843e187d70f82256435a88f10d62385451786bd27bd19a64ae8c01011e3afc2b68a2b106a19a4007800d00163b144ec8881102224e41b382d890fb19146ab47b1811e3afc8a3856d0cd2023c75f8a2b106a0634007800d001600cc4ec87b112fe26145f28885103a0b841b887c30fae1f044ac86b511e2070c4a2821d221a3e5240ec08f1d7e15b4404800f001a002c49c82f325361f04478835123cd1ec60478ebf145620d44064669801e0034005860b0c0a375a322c08f1bf517965c788048adb023c75f800f001a002c3df8927125d135e44e853c896722543098e58811f0034005800f002e023c2848644811f0034007800b011e3a6c007800d0016023c25993df0dd600cc01c859308e610442b68f1f103a28ac859910721ee19a460c8fbd202a25fc30790071c323e52047cc191f7a43dc006800f001600e401984b327be15b4320881d145619a476082dd1e3e06344ac808f0b3a3e540658f5f220e03d42f28a3f145e1724301900703a6250c494883d11d624bc9d682ca811f0034007800b12b200e401984b327be15b478f86eb103a28ac60c8fbd031a354c23a84d709ce00946c08a3f220e172441b808f202919a625993df0dd60034007800b007200cc4ec887d0c8a43dc4768f950b3a36d433487b108e9191625993df0dd60034007800b007200cc2b68ec513b22f142c480250aa6360432248ed801a003c005887d12b200e401984b327be15b478f881d145630647de8f5f279e441a43ec00d001e002c01c803309664f7c2b68f1f0dd620745158c191f7a06342c990b30a1211d488390f709ce0dc441b860b26863e540bf8c6710f912ce007800d001612cc77888f1192e3e544fa835511d927d6259800b001a003c28490f700723bc447884d7145e10ac60c8fbd13ea441c0c690371296227467e8e9b8a16236264bc00d001e002c01c8ef111e2135c51784b30a1243dc60c8fbd1d36325a778c00b001a003c25987c5125e215485a4e9b8dda27d488384b3103a28ac60c8fbd111a3c7c719c8610b1e0c2c3f449f58966003c006800b109227d485a892e93eb03d451f800b001a003c259850921ee20745158c191f7a06343e288f10dbe36042c785971e3e27d47ca883d0c06250a259c00f001a002c4ac8ef5001a003c0058959088a207436f93a109661f1c6ab44b38dbe215439f8e1d082a12cc02f94169c3b1a4c3f182b110012076007800d0016249c6ab8bdd0dbe207260ec6ed1839379e2c98de68adb166470e418d831a38cc7ca830d0ad939862f48ff28adb38cc7ca856d0aaa003c006800b00663b14720c0bb021138ce9aa800b001a003c2aa818d0ada142487b80390066159c2b193df1c3a3c7a2b6c18d0aaa0034007800b007200cc4ac856d21ee155c2ac8f1f27be005c70ec6eb1e6115b6007800b001a06349aa856d18361b7c77a456d801e1554005800d031a14449628f1f0c8a15ac4248d9327bd0636007800d001615b400b4105817206340824e1ba00617a413489ce93f313e44fc456d9d7e0034007800b1a9a15b475f800f001a002c2848f890dc23e1a2b6cebf001a003c005856d27be3e242b88fba8adb3afc2aa800d001e002c01c803308e611d427f8f1f0ada25642088f0a9c2b38e400b4dfb8f7e3afa6ebd0f70a22236252bc9090c1e295c7738b889b4b0c2c00d4d139a26367401285f516cd36769578b4308be2752689cb430a12344a6a5cbd1235534967e782229a27192c056cb25255e02b2677c5e71b491e769f3879d22010ed635483d50ee60ed266bd01d17ce30bc7c6410786ce041a3c6c01b006e0bdc3c646a3861a352c0ee81610d4532a6185801b166130de3e28b34980b310c5d7d0430d5d2e060e18689087300fc23b441996fe10e40f286d1025a37bc818841918ea40bca0a4b6386b61cfc42e8800958712e415f92170a6a17da524c83715820b14472897f191d268679780791c4619cc33d81470325258617f8de892b728f407a8a5c923f182c3018ab901ea2aa2487cb7911ff15dc3eb48c19cc2260a447cff712311e76280805f0555))) (q (q (ReplayFast.packedGroup 6 0xe045ef889490fb39945d287b0903b2bac07a8ada8fef0e7c1d0907100151e3e51d871c8ec71ba479c44199bde10640f28b7f176a05ac16a4711a2621a8e31e863b10391a5e30986968cdf00b401782c913c919a62f4880284f7203413d88108ccf1b9c05346378c2645ea311c6e513a610445df8fd708ee19bc6bf85368c37212c3f045ef8b0a26522b6c3a10015154e40185ef1cf9146e58d8adf1e9a2b1a239c70d1046138c4124447929214ac849443f860e302a20bc07b075502fe1a8833725ae016c20b408d811a145405f441780be09742fb8d38817f15b442a80bf16410a7e17b82ba817f15b442b8841082e389c046885910560a7c1a8843f088e02fc56d80a3013a0ccc15d836705ee0e045ef8950888f143c04640bf86a2023405f809d057502fe1a8829f0ada215c42c8841011a105c713843f10aa20ac17b80bf06ce028c62f443f90562d1459b8aeb14fe158c2878b15013a172415d894305ee2ae220bc56d1082188a05fd159017e2ca45388aab1b560e0205fc0bf14de2c147af8aa88427158c4a140bf8702260c49b8b0f0b923832046c56d10aa210442b882b053e0d440468d390426170420b8edd087e0ae415d80bf272230bc19b83330e1e0904388901f06ce111c23983970cce144c1fe863f09ca139c590910916622cfc5878381130624dc78a44738b8220ac2898b211c4e456459f847315722c5459b899114fd11ce587915f1ebe29e221fc56d082e084c2e0808d1a722154420885910ae20ac14f835106160bdc7eb87db0fba10fc15f89c1272230bc19b93190e1e09040f786ad088e144c1fc8f3723ca389c480443f86a2099c80f81c71fce0cdc2f18217002a059c02e8c2f07561c7403d8492882f15b41a8843f05761f7420b443f811a34e43a5873506a2084c2e0871f0ada2154420882b053e4e4419b833325ae08941b38015011206f40d487db087e146c5e28b692462203c769897c882f0a7c1a89181007e023469c8735042617042b688551082215c15d805505ee1f6c0de8689088e144c1fe91591c4e301423993b922fd084e0468d390ada0d441098c4b0e9202f44ed80550fba1a2429b42138c36023469c856d10aa0d4431b86690d46105c10980610ea202f41208c22842715b414f84bb096e142c109803f0aa61f6c23b44178ada3b7469c88551082216414f84170a12142c109850d0aa61f6c6688e4516d22d2c5aa8f3b1982406220bcb8f0e7602f420b46a386a20a1c0d48dc9184602f45c746698ada215442c8963053e0d443ee87d90b260ae44ed8041034e407c39d8245050e088231bc56d011a34e442a884110b2215c1a88fe7066e059c31b82bb0a163e7231bc33702ce0bdc7eb87db0fba178c1d5914100f64f5428685090a161ab47978f9d1f0a14da30dc08d1a72016c12e850b042d02362b68841053e0d443fb808d20e6186c4a482590a560afa30dc99b034e096422386370296186c15d87db07f21a2a31bc0bf00c20aec61184b90fb61a2a2b6c351100618dc2b680f5011b1784046463786a2200440184bd031a004430d8e7d00c23ca404d90628c37016c0a58c228adb0d444008803097a0634839825d129201844cd814b034e308a14fc351061a3d0415c82bb0b8202dc058821704b2018414f8801097a200a14fc351061a0aec05b8f410b8202c410b82b9034e096442c8841053e15b403b8245171e111c0308d39097201e442a84890e2a1e3c30d87d90d1644ac5a5461b8bf630d480f456d825e4c641d58332888f01d40398071011d085e1a88216853f21544208b6906a20c3415d80b705723d042e080b10c6e096403081a727ee215c420856d1c4e20ac223861b203e0a7c1228b8f2652122438a87570cd20ccc1b388148cd33c346c5812e8c6f0d447f38337072e04ba30dc351061a0aec05880b71e82170415c92dd230206f40e28c4b27ee34e420484af0d161b3401380d7025e0ccc30d83671efa1c52223c30d06a23d042e0885705720aec058856d1082389c42a882b016e02944bf8983123a183c49b863725ba4e940de8c4b277e4fdc69c84090b8e1a2c36690e924da111c290463790ae215459f8351061a0aec058856d10aa3d042e08b311642044c5a5456d861a1d8c5f9455386a20ae415d89e7203e02f410bd08b1fcd084e1a8830b2306493415d89db016a02f439d8f29025e01dc0b382451fcd06361a8880110062fa4625874b0282485c0de92d681b339141fe86ae80fb21041838be706b6489480e807d007225b42cc86f480fb0d6c5f38307108242fc625868525e900e601c83e5104a051c709403987260e4478883eb04c60ab2019c84d1aee3814007cfc9011d003681c858b0d462fcc06c8213042e154a005c00d0016003c00b8033220e0034007800b007215b4517808f1d7e1dbc88a8f868067023c75f8033106a19a2019c08f1d7e451c334800b13b200340078ec50ada28bc0478ebf00663b04175818d12ba300401c86370eae1ac49aa86cb00f906360198ec1011e3afc0c6800f001a002c3e08d4111e24f7c3e18e1512b118de407836706e20b6449c456d801e002c006881d127227642b683671d8a0b622b6c637220e023c75f80331d8215b451582eb0d7e063441a87d712ba3004007800d001621f487b838111b21f0c285895890fb003c005800d011e3afc2848d4c9077) (ReplayFast.packedGroup 6 0x27a481b8a6b1296166c74d43d786962c340128b050aaa2c0c1608a8916161d2457686c1085618dc58a89af146a27cc5d889c1160e16843018ef91c5634ec49089250dbe1d5c45e8ba316120f5c02b869d11e62afc56b81cd0b5e16c412a8c7c9763456c52dc6df202127067b990f3001618bc7d24749858200945828b0b0b3216742c486eb160e404420aca6b1c9e2a22160c2c11382456a160c2c105fe1b9c82f42c18dce0c2c60f81c31bd21d24020841501ff03fc16047498616070c3738c1f007a119a20ac6e70082105479a87492561105681c8b0315da00945828b0b06962c345898b0f075a4f3c58393bd162a3be45ef93b086972ec48ad834b25621cb4587434b9762456c72c84151aa62ec41a5915b14b6378220acd5315da2a24585802517620d2c20a90c515ae3f7c55f915b160610ac22d8b8505ee358c01380a100e20fe46f0d3af161d354e1a58bb122b610548628fdf157e390454486e515ae2c4c9d28a6b1bc22c1c6a98d350fc62c3c01a8849004a2c5471383a49aa72ec420a915b0562354a6f0cbb11bc2456a720c30b2562070c85c876328423a0474945bf861637a220ac5bf1762456c20a8de18dca16643f08861161d10565878bb122b60d2c20a93ae8b7f2ec48ad834b161e4ebc2df841587f210522dfcbb10696456c6f081c500c206f458793af1c8200d40128b051616070c583840700e202cc15d82db05ee4b2c4c885be98c3182c0608c609c9f4b2c55282e30b7f2a945358b030b7e347c8034e41861a43226f0cbb122b6354e5878bc18e5a393a233c6e7183e37a4347846700810ab61f283eb05060ab25d8cd5306963cd473b880091af2c1c36c88d721363a448088bfb160629ac5528ad70a2b180c6d6434b8a2a0d2c54489c19aa6369c587434b97822a9428a873b13fa2c1c5f38ad7011a2afc6f08aed138200945828b0b079e1b0422d88e711ca10ac5d1897f160634bc80a8757162a35f4420871117620d2c4114bc18a2a1cec4fe8be7011a37844e08025160a2c2c02e8e4115122f0442080050ffe2ec4808871504621da437a4bc195da1b0417b8b0715ae2afc58a928b06de30a443f897f160600345359413178200ec0bf82e91d7306b40294e418a2a4a0c5874de18a2a1cec0468de11c8249626f0c5151bc2354c9a54de19382145402e805f1bc23ae439d89fd160e2f9c56b808d157e2c240128b0516162a2435d8ebf154a4b2c1e788e711ca2e8c4bf869b202a1d5c58a871510822ec275fc2f719a216744b74e73802a0ffc81e4de18dca363228ad15b0e6e145420786e50d1514568ad85151ce63782754c62f001514568ad8e730a293a6e44e8ef9160d14568ad81bd13822c2c39b92b115122bb43608025160a1a2c20480711ba614543ab8b031d362c543b48b0e9d3710ac3098d3b0aaa4e7c9ba49c19382456c72cc035161d27064e08e419aa62ec24e0c73b17ce2b5c0468abf13fa017c02e903d24b21c6c38a8011138208943ab877906762c54945836f246e203a663c7e70fca1bac43546ef907a158c377409381e203cc04980aa8edb1dac3b6800a801b0c040ee8bf3198e003270ac16102be0b6220bc079082d38365d28d2e9c0b1c5c26e871a9bf7144c2888dd78e2e1c742588492932314544c84db59042208c6cb816f0015281629d853f0c0628126d7c2f9196936ae2cb830d1c8135fe03c807b075135a69c9891a9aaf184c5984d5390aa2c3a1d5c3370662059c1d54d4d92fe4052692c89d02b133066178800992f18f40054c67902e2d2c5f49230983305040304c1185ee075c0e18bc5004e33442a480e0978b0bdc013807702d607c478e4bb58b161f7c2c080890d9a15240134b7fa6420652521c241066d279e43393389367213c7ff498f8a1e1434038841113651e5e7cb8b2314f6159c57e457388ea15cc53d850f0a1a14240388f0f037a2bf4367898e8ae711d42b986cf0a123e5a2b9c57308e915d6346868b038a104c03045738a1e143428480711f2e06f44c744758aaa484c4f385730a2614540388b7f14861b3c0de912f195a1a3401f84750f2e15d2521c5730aaa279c90985130a2a01c452186d516fe15d62ba8a7896ff1454289807116fe1b3c0de912f195a1a3401f84750f2e2d925bfc5150a2601c45178a439aa61abc0f0803e947f18243398fcb0ffe12dc3a84a2f8daa2d922bac575161d28ae368905e8f1f1de43c78a4293cf484c21a85739fca29ec588857315f91d56237821b0eaa1cdc8ad475593ce11bc18182b91e42099e133875493cf11bc10d835913cd27d65a88b390c0a2caa4f3cf4522b50e1e1c3833093cb0e1c00549d996da2c8c2598b3288df0d6c10d8303057211bc7bf49918a2601c228bc5190a2e01c210dc3030a1e086c1ad89910571266e42c8bfa843701d425d850f1ac20c0c03981e1036a06ac10d874d0e1e40cc75a421b8dae0aa410d4991836a01ce286807180e201ca03ac3031c3e4314863407380ea01cc005496396da29ec5998ab5159e2c8c3098dab1be9256629b85090b4923be477831e868f0d1c1c383e684431bb42cb8feb0082349411047738ee61dc400549518c262cd24a1c51b14e6157458d493995922b845578cdf14e924be4298fc2924f0bdc183851a923b0bd40ee49018ede3aa2478c84f0c52209a476c73f003123660d281ee914f)) (q (ReplayFast.packedGroup 6 0x68c2fb44b98d0e07140e1873f09d21dac25c938907ee496225cc3511a724c1419984b9183113a65b1873f1ba62e0c38a91c7189a2e6c1fb807b09ea11d615587b6884b2db45738ab52542074c16e8c79191a23943ac897f16be405459993f10d0508c6118873f0dc21a32118c73f046247c434680b10f861cfc1188c55000a210c5b6882b1d062d5c5b18ae718a62d0450889cd14aa076c6f18b331b7a191c5af860506760d446d18acf12fa0dbc72e42318e7e1a420a0c369079e116c47188e711ca22ec5d18e5f063e4f04303822f084902c605880dd0f96377c6e281410d6a076c5828231160e11d458a8605106613a41a8835b157e2b5c76f897f17ca2c3c37186e115124a5462b44e9961e037411881410f96377c370929515da1b8c5448b0708ea2c5441980b103b62c146e28b6326362b5c2e382eb1a82257c4ae88bd180230a47ba8abe88eb050406e87cb1bbe371423a84e910862c3a274c8011006312c342921688eb03746e28231160e05040588b0b0f96377c19d835106b60d841b18f35157e2b5c625883f08ea1d5c5878ad70dc633d44218a89096a1ee414982ab12e643cc552447581ba08c45838dc506b62b5c41f81410d6a02c458587cb1bbe11d45769295161e1b8c4218a8905d635044b28ba30d3624640e492cb160643cc4cc8fa50c76002a23ac0dd0f96377c23a814087eb0fd41b0836318961d2a23ac6e1161d08c606e84e91b89050606e87cb1bbe3714118814087eb21141fa4157816e1d220a0c47515ae02c458580dd0f96377c6e280d51e4e1a2c54486bf161e205c58a88d7160e175c55f83511a72171c5cd84b9160a0184302814b02821e2415d8c5f14d60d9c17a8c2b1a5a055a2ebc0dd1b8a02c45858ad70f96377c7938a8901aa205c46b8b1505d61afc34681bd0d160c641b785d727124ea492c8ced080e124c26e807b1325175e56b80dd162a20d405887cb1bbe37142eb9219238e25fc2078be5252a1f5a46bc85b0c12505c40384fd1e69205e67b8cf510863cd425c84b50d26070ca0b474b8c12273a3a4c2f50575191e56188048bef04445ca804d08fe2554395819a8baf2c1c0588b0b161a1d6456b80dd106a37143df87c1135e28d44f985c717362c14302880d12fa22ec45e894f0b5e16c423d810f017e2afc1b78ed919060c7c383833d009a167e4aa872a8a2703d442285f689d3314c587447581ba1f2c6ef8dc516c62c3a118c73f161d02c60588b0e829b063439a8fcb17d200140a6823087eb2004401874b0c11036e059807081ab1d2c9e440b181ba1f2c6ef8dc50d961cfc47693950162216c304880706b63cd463794168163037458384e915ae20fc6e287cb1bbe23b454482eb0d961cfc34681bd035a1a2c06d847515da4a546a0895d180202c488a86af0eae1dbc3b981c9162a33244078a6b06ce362a058c0dd1b8a1f2c6ef88ed15122c1c41f8aed05d64a546a0895d1802259448586c908021cfc20f83f5089a01c4626803b19ea34e45358b15157e0bd405880d51852167c2888b0488eb037406d8b0709d22b5c41f87cb1bbe1b2c6e2873f0d1a06f4345939511da2e4c2038d8d209a2c1403880b319ee0aec58a82f50c0a11d4535803f02fe175c289860f126a25fc3298c290b8e34e455f45d781660aec17a89910b46175c4004513883e10d440b40db81ba2c1c2748ad7107e1f2c6ef86cb1b8a1cfc34681bd11da2a243459395154a036c597841f0a26505c74b88430eae2c541b8880f12fe183c5f2874915da2e4c21a8646902f44d45814749907e1b24487451388a64522274c0dd0f96377c5b18dc481bb2c4406e8b0f0bea2c4406e8b0f08c62c4406e8b0f011a2afc7dc88550da6369c486938f0f1a2c1413688d70b4110563168ea887af264428993a30b1232b421a8783281d037658880dd161d0d2e42082c1904a208c9af827389c6190206ec2c1004a2c14585834b161a037441588551092218c430915b162a4d3456b8b0708be1b7c3028da312fe260c472893702ae334417b855503ae194c013817f018229ac25990391605055e5448aa525963e0206ec2c116160d2c06e8c5d154a4b2c0ab8b1322b61b7c3f48d8105b60c1c58a934d15ae0dc44188c8c82af037462e82c11616055c06e8025160a248c6298415160d055e06e82c115122c2c1a58b0d0fca1f8416d86b50dbe456c13682f7011a0c1c58a8aa525962afc7328ba5023503761608025160a2c2c1a58b0d07ae162c2c28b0702ae2ec41368b150c0a13a45d189811b4609cc9458eb705fa03744b781a512ad13a61eb8585160e00945828157176209b458a860505822a243a48aed0b1629ac01d8b0b0d8215541a58b0d19ca0724139897f115a13a456b82e902fe03c40608bcc89d32ec45fe82fd01ba490c1ad910f21d6201c5bf87a707d509ce1a5934d162a205c1b38f1c82af0f5c2c28b070b1629ac1608a8916161d2457686c10aaa00941a58b0d154a0b8c0ab8e651a5e2c543ab826d1626456c22f806f15ae47240bf827311d235245ce4273926e194c300882082af0b0454483d70b1629ac55282e316164b2c3a48aed0076161458386c10aaa27cc4a5894d17d6235447584e90412081c5ce82c904e6093c1b3815705360da463c8abf162a49ec351c6a310490f5e3a48aed05822a240128b0516162c0c21583d7154a) (ReplayFast.packedGroup 6 0x1f240028b4b0f862d943e38b6714f215bc02c86cd004a2cc42e480a901121b94325808d159a02545b4884101aa1f92054c6e515f61b9c54b803b0d9a2d5435a808d159a283452889c905b61f6c18382f7029a2b94559926526ca2d740bf81d301d101660588005001a29e42b787c716ce1f0c5b2808d159a283452889c90f922d2c0548afb27522d740578b55004a2cc42e4805905b60c1c17b830b15ca2acc9328a9727724d940bf81d3007603a647388e911ca313c49b8e5f04120ecc329405980b21f8c04a884116d102be05887c9000a2d2c3e18b650152003432580af01121f9c06ac9910b4102be05887c9000a2d2c3e18b65001a02a40208afb14f215bc32587c716ce023456682db060e0bdc1858ae515662a5c6d6803b16420f5c572817f0ade192c3e38b670f862d940468acd16d2488404a8edf0a3e25fc45680f2815302c4002800d14f215bc32587c716ce1f0c5b2808d159a1f245a580af16d202a406a921f15ca025476f817f0b9225fc4c18b310c1e24dc32b84e701d23f5c17b8d371c8503a6044825681ab0c1c5de40a9800a02c43e18b650f8e2d9c0068a790ade02bc5b4808d159a1f245a580251662172405480950c1e0d6c42c897f202203f463340af811a2b3442087e120222fec2c48ab315ca36b459040a994f2192c0468acd16d2025418388591a6a40447214095a43e2b9468a8ede801b192c00280b10f8e2d9c3e18b65011a2b343e48b4b012a20ac42c884115ca2da476f897f11ca183c00690391642155c29e853b01824e9420f903916420c340eb884110b2023472b8c3518861abc06a828f055e4ea42e18079075231446028cff0386088c3fc80fe801b1b3437286e716aa2bec9b3935d001a2c8204ac0b1000a1f0c5b2830d0c961f1c5b3808d159a29444e487c916964e5c0a68d3f1b662cc45ae8e5b16422bec2e48d95121a2a5c35a86cd16aa395c9ae8e51124224943ad88bd174616c42d7869d022a045c23f8cbc800b02c43e487c3000a2d348ad938f10aa115459c80950dd6364c5138e310152489c53940a98aae1f243e18b4d10aa4044556808d158e4e3c59580e7200e250c493860f014e03a400d897f16a24d8c691409581621f248ad87c3169a4e3c22a8d171672023442a8af50ad60254054826d0b162d444fa8a73015e2f74183835b10020d6c64e87a702860aea074c72f17cd02be56f923f106e4da2054c0b10f921f0c5a6915b10aa369c548809508aa2ce457a856b271e345c0468ac71656291450189bf144e168471880e7061a243400d86b5168e4d14728842b1242249460688bd174616c42d78ed90d3a045408b84cd03a2224c65e88a107de02a4290409581621f2422a8b3915ea456c3e18b4d10aa317442a8ca1168e2ab40468ac7271e2cac6d38c9f12462a4456f933d14e623944f4897f163640541368b50800b02c43e387c3000a2dac01a86df012a02bc4309059181213fc2cc936f060e3f5c4d040af81621f1c3e18b6b0dbe2f7405740bf8196401c17181d318b502be0578b8501621f1c5a180950f862dac01a8025166a2d6457480bf10924f5c9e78d9314fa285c54d8b2503a6034e0658c5b200d02fe05887c7015e02543e18b6b006a00949d28d9c815f02c43e38b43012a1f0c5b58035004a2cd436f8eb719a240443358ae90aaa1624415884914fa2c948ba878702fe26dc49a89310c1e30048558894812b02c43e387c316d600d45ac80250dbe2bfc04a882b10c2218c4248b4308be1e1c2b5801d015e4b7c17b81d719a22ba45ac8a9b0d823f740d68027018202fc592858b14fa05fc01d82e900a64a4a05fc42b10fe3cfc1b381c905a102be3c380b10f8e2ba43e18b6b170a27541b8903910fe2c9204ac0b10f8e2bfc3e18b6b006a2d6401286df17622e144868a7d0082502454d803b0d8227a41718b25183601bc6ce809511ce4edc5ce8d9706ce1a8a04ac1d3189e2e8c1048d2f05261d5c9f3863b1765001639f800510aa1b7c62a8e1c800b1cfc05887c3000a02546ad8b56812b1a5405887c3046206f40e18a99000a02545af8b6315ce314c5a08a11139a29540e281ad0e7e1a2c35a81db0dc22ccc6de8afd015e33d44218cf7031a0cec79a8acf096a02fc9a38ab511c60da40a088bb022e0c8205fc56b21e626441558b230f72180c3ab8e50815f02c43e18ae716da4a9c0d1409581621f0c6298b41029a3b6c42186cb03b61b846f18b6d16ae2ccc6de8afd08f218142b585af125a183c67e89911645001611881c5038602c43e18687015e2d5c002876709d1001605887c30e7e2d8c0e28687102e2db4002882b03862a6457381bd18a62d7c05f8ab5254202545cd91c708121464038409585ba02c43e18b411422273452a8b331b7a181480a897f12fa239445e907b18f20b1c2d785b1039e055404a847f08fa2e2205fc0b10f862db42008b410586095c1fc8991166636f40388b2322c62dcc04880a3017e2b3c6148fd112fe260c60688bd0c1e24dc2908ed9112a183432980e901a502be05887c30e7e2d8c11881c50d0e205c5b680051056070c54c8ae718a62d040de81ad0d2a109425c81a31736144469c80ae834702c43e18b5f0eb22d0450889cd14aa1f243e38b331b7a18146d1897d117622f42d785b108f611fc23e810f017e2b3c1b78c83022e045418f8cbd067a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2134156416f942e299c54282e31541050e5628aab15ba29c46d68b18816702cc39b92df028605bc7ef81db0a1e06f47a98ccd238207d20edc7810efe1c3c047839d066105be5de814325be02cc7a287370e5a076c372868525ee1f7c3ed9217060e05bc281814522a505be39b88f308e6231439c850f1046208438e816f2131076e5de81430e6a1cb40ed830707fa11c4287846700b11ce639a872d0f021c3c0fa85051322333a282c1bd035511c605984250c350ff605983fd0b32186a1fec1db060e4b7c5de814301661cdc396850507fa1c34290803f0f0e3cba1fec72d0e6e02cc0a181db060e141496f8bbd007e0ff439c87dd1c4611c239ccbbf000911c63ee88191e5e18f442a43fda5be2ef401f81430166209487388290fba1e043878f2f170207d40d5899083b74b7c5de803f028602cc39b872d1fb61f9c05381d70fc61a244c8884b00e61684282847107fa110c6fe81da8a0b141426a81db8e1a439a0a1c0b325be1ce439b82f725ee3f6c0eb8bc5004e0284608807126f60ffc0ed839f138e050a0edc243011e1dfc38e40b39e8a1cdc0ed8fdf26f6301417b8ce725ee0aec0598c109813184c553837115b130160ed87371fbe3014604850f800a01ce2878072981309040de8da123820eaa602cf451ea200120edcf45000a3d4400288f31e8a1cd439681db05ee305497b858f10d61f8a0edc1db10d62efc78084678a12333a0edd16d0b1e188c2338ef70a12076c6394bfd8ace36b20edd40d12fe076a233c30b0386119c2cd8de897d32dbc5688ab7164a2a6c06a8a7c97630fac5d883e4977b1cb400b40db83ae036c15d42178e6a3a1a0a5c14b1292178405a8259042d2ed61688281022d044e29c864b0c06044c8b2478f931a1e3a237c35b08de20025d8c28321c5005e00b800496c7180c31a45038cee19f431685028e7b0c4c2cb8c0a846f14342f889490e7a461c11b8e050925044e07a8b30802f044c5b180bb174a143c286890f002d2ebe6858060974b010c6d5830d0b2e35540af850f0a120392089c59716c6044c18087e70a1e02ec5cf850d002e06f448786f4973f02ec9064b9b834a07ca5c9c0f5109644825b1d3a522ee2d8a5c2c06d0732212c41288230c5e18b46744b8392fa20425b1cb670b3a4e945b1842d22ad2d8e2ce8922962b200c2f98e7c8227044c2cd8b6310ae2c52089cb3f022600125bec3630575044e18687fd0f0e2c842cb85fb0a1630d40218b311696044c70c4b63861a0014597c5970fc92c561868c3523092c4642087e0958705bc0804abf8a16009254ac0bb1eb9294e2c98cc693fb27f459d4a278dda2f224fecea51689275637683111352218c1548593044201ec9f349c1a29a26de3e29362935f16045e8491f9556247c55345fb8b2e0c542fd49a18d5a083c3dd499986c21f7c3ec8d6893270fac1f181611e21255e3068b6892870bfc2fd492780ba30bc8e3490f86162df2479c50b000923b64128caf228a235e1ce800a9183195c6ac8d18851b0a340fa48b98dbe360245bc629104121e64328b3e828f051c0b0905a828f416c0a3819290bf18ec7fc4855932242646fd48178efe1e04005443ba36e10ec68147c99662181496147a78c1a2cfa3c4c6051b451e1e28480048e9711f48404749933a1de46bd816f0c8211cc52984df1a051a8e306858f1d5a1f92341d22106be2d72323cc45000918d621593528c1b2154303d0b5000917de28e80048baf0b4c1688d45002207c22a2c5450015170e5438a8b196e2a4a2b5c37b173d154e03c80770f2108067b9820121e615b2295ca95150e33cc54545218b260012100d11d082a08020f4c41f03d1147e411816f1041146600586410eee2eca27ac39307cd13a69c58e7e897305bc41144b58bd2001222acf09165510962c7800488130a3c14087b487eb213466c43d786a2015419b809b027a085a0a3d05b00ba051c7fa43b3904a0e4c00542af80ee4fd2136c6e119d9095e1698c6502be2dfa118d0f3022d089e54a87211521045e5f0906b022d076e5b48acd16622c843098ede834717a4930418d800a14ac4024155975e1aaa0a6c36f18523954777414384de2644904414190be201a08cc3631981045e316800a81ff0c8418f8eaf023222dc45c8003044e21e207ecfcb0aa6013c4fe40e991823b7a06ac0cb05c6346468f8e488073107c01c40af8616070c67f822304c602ba058c5850c3502be0e18f6480b300549d140398eae310a006c16f0c81001605887c90f8e1f0c0028b6516962d9c0468acd001a2cfc960885707ea2cc40a68b6900722c84309805926de404453c8ab30aba36b4054c99b15c9016659086b50d9a1b949f6917e80730fd45b48857029a02342f78f6d0b0a1ad436686e718ba2d549b39231152e3834559400d81621f1c0028b670f922d2c3e18b650c96003402c8b310c0a180c01c8b691642210469f405981ea14448b2403980721804325808d0c0a180c5b48b21108235f40a69403104a0a4401f805905ee11cc3c586cd07ad016604489908073192c183835b10b2488c598860516d24074333803917cd003600280b10f8e2d9c3e18b65011a2b343e48b4b001a29e42b780590d6a1b3437286e716aa009454b8b310b9202a4057885900fa05345b4917f16ba1f945da8ab303a60dec1718e65174a18d2057c00d0162) (q (ReplayFast.packedGroup 6 0x18e264bcdf710c2109462e49a99bee157c2ac856719b22c3465e88611c750d5e00287eb0f7e3a846fb830706ae2be42c98fa686af37dc3f587bf1d42001468b8cc7088a319c65e85670fd61efc750830713521fb42fa8c97124a183c5d1897f06ae029c0cc89c110190d5e6fb87eb0f7e3a84002844518ce1c8468b8cc708560c1c38f86b50dda1a7411381c903a60cbc1ab8f1c98cf218c71d8c670dda2e9264bcdf70fd61efc75080051a2e331c4d48cb70e4126a600287eb0f7e3a8464b89a919b1325e3f587bf1d42325c0cc8df70c16331c68bc5811ae1325e3f587bf1d4203d40718005192e33643018cc719e716049124c978fd61efc75089a98f8a26a25a9c63b192d1c862fa8720935b13dc5a9400fa7c6217c00745f59bee1fac3df8ea10bea1dbc0cc89ad105e33cc66c49ad8fd61efc7508d17135a049a68bc5f50eae1fac6fb876f03321efc7508d23065e0dc44078985110a006c23182db061a33643f88ec3197917d66fb87eb0f7e3a8400285f510c2336443181271a2e0664691832f1ab232f44468d698a12331a6acc7eb0f7e3a840028df70da6354e1868c348beb345c6a985f51bee1fac3df8ea10da624322fac7eb033233646fb87bf1d421b4c691832f197a17d45ee8e71024e22343cf4d179bee1fac3df8ea10da61c7c42487b311da0f744868d17197923b642488ed09aa36d268bcdf70fd61efc75086d31a462f7468b8cc71aab39c40024d539bee1fac3df84631d4135264278d97082a2082676c62f19d935161b39117112934de141800a8c4f189c315800a8daf1b5c0f286b08ee71dcc50f86b09a471fac6fb87bf1a3e3a825a9c85125cd1e463da8dd90f211c865a3872116a5347e17b801a9a2f1834197846319b232140934d159a5a267a4d6c48f1bed26a6679800519ee32f45a38df70fd626942c7832f1352089c7b68307198e26b44f48af899ef1f2c3f58ea1061a1fac75080051bee3a9c3f58b2f186a3bfc415884910c61ad43768199080a338e02183c28cb7219c3b9865b19c533ce2318df699db0e4c87e4ce590ce189c3158ce38ee6002c15087b499b3336459c43c5a18a0f149724cd98e422cf2663cb1f0e422c6a586cb0d0e422c2257ccaf90e422bd2661c8631c7933065d2800489e3223c58d43c38176165c71d8d0b10c23d721abc38b071a002c4318e3d23ba02641ab8ce7078646a44b783c509e214c429991af097d0d5e0e38a4f179a1524070409990c6006c02f8357054e46a467181b916fe009c4d28098997b29dc3908a7287cb219c86283e507c6063c1538060995b1054413489b90a21dbc66c44098ede1b2c7418851204e102446c416591360594008489b813e059400944f5831213d2327c1b9057d129e3278653094e226a42dc85b1cc1186630c8375102131f6658899d071e1d22637c58f1795315e42b86a29793163c6204ad38b1e0ad40e286890863410429b441b982e1a321eec41b159a183401a8430832f0bdc4ef85fb0b2e38ec05d8b9f1e86010c08482651a16355406b806107ba065c42b91cc95970bdc1688bcd02d640b2564c2f703d60b445e68abd82d60382524c5931c69232e2cd89228837001420d8a4911963adc5664abb8dca330a465c41b1196163c5668a9f8dbe2f22465cabb1492106c56288cb153e0bdc56686df19a240444248aca953f292420d859314cb1b946684a49959a2a7c62b8a8308362b2436f8a49109242cc6c08e71157a165c5328ac09493315c5418a9f18de218c55d82dd10c22b1421b8ad31592074c2848a4898df106c36f8ac918ae2a0c54f8e71177e2b0455e8ba514cb27a45324c678b2e408a62bc30b18ae106c3738ac913a62af4633882b187e2b04566884910c62184569843710fe2b12633cd950835315e20d86e712c20bfc85d94011056315c565c58f158a16045608ad30c162b2455e842b0aaa106c2a08acb0166149434545419b4625fc3078d290a8223446444c658b9a221a62bcacd18ab21247f54c0d90961a8a443c603110e3be2106cb15041a3f2a465c83d1819175e6f888cb0bad313617f8d4a88372b1c566860d083530366068ad0986b165c3f34c2998a62b32466c2a910a20e3c6348c29119a057c8764c29871e0be41f14c199c1e305e0de8072982b0dd460b4c11882a2092606c60d1599302e4ce870d158635ea602cf450ae92ef625d87529703086c79343b7876e16043204a4b9082208a50bc1eb00e503b60b780ec938f202452542ad8a720ab2460c5631181053641b814c81d320dc074434b8c1a0d2a4d5c83d27651bbe44686ee80fb183403e46458aca191208dc2c3023521f60b490168f1f1de43c7478d8d7e21f23aacda50ea90f7e41b8c28846f04941ef40b5816a08da2ddcda50f1904be3bc8714816b16ec28b4071816a01c2090c12100e104960928070825704ac03840a3814601c204ec09d00e1026e04d8070814302840384091812201c2009c013025d0046008812e8267004409940e180220382072c01101c924ae54d8cc915fd1e0653e8a9b01de2bfa39cc07b00ee190413740b9817217ac4d54735966a2d0c3018b248e23005c53c44d78c26135a387c92b16dd023e388938d011d1a164268d77104220943bf8393011d140e5a18ae902fe29f2238c84d17e90ff6a188ae8855b49fc938853d196e032c53441db860e) (ReplayFast.packedGroup 6 0x2c841cd80c91126228403488d3192a24dc0cfc17b012501a60ed8b5d0ec228343af8a510e2223cc59892310db62a5c36c8afb00760ba42bc817f0736032403488c9018a0304161860513921b345a586950d6a067c14b8a570362231c1034297926a25fc14b439b9e06225207dc58f10ae1f942f489750cd203ec35142978c0a15e441b82970c2e05ec73641db83b62e145b4839b15ca01f6420814711e601f4185940319ae40745f38cc50ca10e6e5b481470eae2e14420851f1afa1e1c320896f14960ebc046870c83b72e143ab8b69149635f40ed8b531f8a21041cd896f0a3e15341d141db8db21b3436d896f170a1d5c5b48a4b1082147c6be81470c8221040a388f3011a076c5d28cd708e519464a4804f1325076e03d8841028e023408c865108e6384c401880103b60c1c4c9c263132525be5b480170eae2e1442093411afa2d4c30086b512de3fa436d82ff0fca15544cc81c915f12f2e064800895f32bec5e58b5493333dbc684496f970a1d5c4b789991afa210428f93410016137c5a9814718ba168460c86f51a0601ca4ccc6e5169525be5c287571afa21049a08b530a3e19fc57c86d905ee31742c9899912de071c52780e117992be633f8d7d1082147c9a0800b09be2d4c37a8d0300e621040a385a118b9095e12b8af9071a2dfa5c2cb8518731b348c24a95861a165c6858a94979718d45904b85a4622f2c5b48757170a0e3c7cc4b85970a2d9c9188b69028e3dec9188b69028e2cfc07a8b310b9a1c4457d857918722d525e5c711170a2bec9188b69028e2cfc2bc8b6701ea2cc42e68b5515662f2c7bd8c3995ca05fc606c88717fb1e1c5904bcb970a2d9c5e58a970dce45da5e5d23116d22d5457d871113d22c845d8ccf300092e16372918495f30d6c5d882b891a3214c7e18c1088cb119482346178c32224c7d18616916b1efc3e08ae918322b7a40ec6030c162072232c7eb22da051c23248978c22185444b45c18a161702425c6eb15c91e1607788d119911bc620586908cf7039c30dc60d0e210e6e410882307362d4a0ccc4150331051e0a3861b084a2a7c00b461b884a3dac3c3884b084a051c5f88a9f16aa051c2128a9f15ca051c212861b0dce2a7c54b8147084a2a7c5908147084a186c3728a9f15f6051c212861b0dca1ad44258bf1153e19ec1ee88b5170a1d5c61c89188cf710ac0a3842510962a7c22d834398ba2aca0a3c84b068619ec3c284150de2331c2128f6b0f06118c0a388248cf7212c21287e50616186c62e8f6b198e1e1c1a18bcb0dea18343bb87750f361054005867b02c22be466c48b795d22adc5ac8a9b1c1a0f3a1a1c84b116e2f2c5fe884b084a31741a186f1192d2ff621286f11ed62f2c5fe80050f8a30345744bfd9796212c5c284251ed6317430d87e50616331c6718d2308c62c843788d5910962e141ee842518ba331c7b58bcb0c361f941858ce31a46118c6488601192e2bfc5fe8a7c9ab31f145e54d238dea33de306928e99c71a5437a860d19b31f140b14cc79796212c37889b50f8a325c5b34cbd841a001264bcc0d00093246413870d028d2e16411882107361052586c8212682105249dd1190a3e4d0400548b590960e645c28953104622d4180862f082a18b41458b0c81f7420c29b80fb12752f2e5a5884b084a1f941858a9118ba2ab43788a73179626d45a38af513d21e1c58d43a38e1a0e8c50f87850d6531663068b549873252c44e9278961b272c8304af9909649ec60848d7964a183459047f1a11e3042390c6db18b117d607189a50b7247746f386b50da616041ab84f18f8a0eb65a3936315ea2d442788b3886af30e49bf805709c6419a197cb2716b61ad478e8c510392030479f42618eea066646b8824824f21842c787e881c71f1455640b18b2e0c048ee87e71dfe1bb467140238fd61efc75083ad00462be46fb87eb0f7e3a8437580e3024e06648598b0d0ade157466c80b1198d049e3f587bf1d420d5c0938df70bea0cbc13082df192e2c34648886119b205fc3f88357024e20c4390932f1a45325e3f580e30f7e3a840118af91bee15bc2ae8cd920b2331a2fac02315f237dc3f587bf1d421bac071855519a1038e3f587bf1d4237dc0118af90f8e2c3485981991922218466c8357024e05fc64b85f50c0a144407145f580462be43f587bf1d42164c6fb8cd906ae049c8598199106217d43f786528beb0d5c093883100462be46fb87eb0f7e3a8437585f512623004668914a992f1fac3df8ea11bee008c57c87c7161a42cc648886119b20d5c0938199198e223419786eb0b263342648c7eb0f7e3a846fb802315f2164c64849a98c2a032429e40238fd6008c75a42798d3a09e434c488185ea3d02011c005004635a2047c84924f6217c04746398b020012113c58119a1008e3f5802301c617d455f40238fd626a419787210046089c4f483ad997a1f1467b4023804633643f589a9065e1c842158df7075a32f45dc860f12fe325c1ab812704c220c41c040238fd626a4197872108560d5c0938df70abe20f431c8023124a183c5d1897f206e22041138c97a79e06624d4c721088a0d5c0938df70fd626a417b8c9719b220f46ac80e318ca05fc3e38cbd161a0f0c0ad80429ab31fac64b8cd90c720d5c093883d05ee26a4390842b01ea06642a08d238f8a2d2231cc60b0c06))) (q (ReplayFast.packedGroup 6 0x270c5e0888b115a261c512463994821fac04180870aaa18e42c9865901ea117a456c2f71fb903ae48488cf115a018c032804700ce01140248af91386021404080831d3208240d681c903a6289417b8bcd057a030405280eb143a3bfc05d8bf3146228d451c855926212be6023804900c60194033804517ce509c58a8af897cf29445f3803514a92f9e00287bf18322962114c6cf149208a43ca8eea97132e2452c4aeb808e0124031806500ce01145754bdf8f8e28d241bc83d106220da5ccca55171318345284b1594a2183458a8a58970b0cec1ad83c1145918e62aa8a4114ba49ac305863914712d6e3df8a58966f1efc52a4b1580ce01940318049008a011c01a8aea96031cb43b3871695f31f0452a4aeb8f8a509a07ec85701f929fe5988dbf1641289e002822196d20266110858f144e02624eacb5116d208844abc58f153d08865b4809917a202641108da516d1088600285930b2e010404c895706222da443182a9183a2754147822092af255c5b780050b26165c5a285550a3a2fbc580896f14fe2bac0bf8b5b18ca142c59b4ac390d63aaa52bc4010a6d292e39693d093331c7c3464995909e1ddc6084993942227345c44975904620841c88414928f33b432d48d38ed21c5a463c6e31fd9226646d8ac290eb0c446f4483794ba051c520476b8ed641f458a476b97321ffa3b2c0150ca117d61b88380881f2034207880e8b534b843b28373128d14c64bf88e5089f29e45728ab319be2c82207cc0900a10f162078476871b28dc03d83f6865f2a5c53c8ab301aa2c82058c6e5186102665b4809911321b9400285930822274c2d48fd70e9e11dc6c884fb1e59026654e8b010f0e02c453f8993060e231c61288d316b620dc04c8905178632e40e48bcd1e3a2b2c1c680e1270d026654e8b0110ea1e1c0588993118e309453f88d316b620dc5a28307000a3d441618b27085600ec2af844f089a2da427384010c1a218c4ba85b916de0cbc2fa9103071a37343b583c501320a7c0308531090e12fa469c30700362da2463ca7f1602231c5ad86c111a620da4c9c0b114fe21d45a28b010f0e2c9c2af8aeb02fe255c5b792af1132231c5ad8c65157e2cda4bacd7323ba20dc5ad40b1800a02c45d2496f92de4aba058c00501622da24b7c60d2441234e75b8b68919305fc17480f0918f00d45b4489996d218348cf487596d21834002858f153e467a41bcb270ace2c9c55c80cb08564e721a3c189068d1fde0b380108cd301cc1208b971485194638b871b09ba124a1cac331072e0e5400545ff90c226d21e9cbbf13a60c1c43540c9819203145c4419590b20c1c1ad83e307d605841e98194850b1c8463882851b81177e3fe8ba48b9701ec8e8456f8fee177a114c2292049153603d80770c8217fa1d1cd7d1586292a114c41100e6069434741e9860230d20d7c4df1af902a61898c3480d302a45b480f51662051c59f875700d22d740d78b670b9a1c44619846515ca05fc0f48cd10aaa08a459086030ca624cc4b888bd0b5e16c437e810f22d61fd47d98acc845301a40f482f7042730fc00241e980d202a45b48c3315ca1d5c0d78b6708ca03d45988147167e17343888ab317fa076e3018212835f051c4208d7d0a3e266c046901108e6355432040a980d21c440ed8b67035e2acc1148b2103d22c3c7e98b3f111a02a20f4c1e904522c840ed8b6711e62cc43098711035e2acc065853d125223ac034854d167e215c3f182db1c920e8a2a6c2291642076c5b38711035e2acc0348f5f015108a60ed8b6700d217bc59f88f31662142458785c90c0a07a41d18711133602520f4c1db16ce1c440348555132a2cfc2b7856303622c3a0d7c1db16ce23cc598923100d215347e98b3f0c0a2ffc57281e916ba1d7c3b0871114a22724506808d19a20f742aa85810b260dbc1ef809516422bec4bf89850b9e172c453860f01f603040628ee711262e1c87a8bcd10ea222454b81c9045206bc44c454d80d2076c5b38bff11e62cc43888b0f011a404466883dd10ae155459f85c90c0a02520f4c069105640420edc005002e48c403481db15ca2f240f4854d0c1e19441658ab28ca31c4459f8b210ac6032c4798f548a9b01a491881db15ca0c1c388880917922cfc0f48b210ac645943f591970eae24d44bf881106ce15349298deb068a1ab42e08b310b9a194c8c281731702071486883e08a9b48c40f4801705972b2403941e980d2076c5728307187d076e0d88809075e01a40ed8cd120ba2acc91887e705b620c438887570196142c5988613070225fc472860f059607a42a141db90120ebc3f5871100d216042c78b21167e21ac4469011156503ee60a8bdf201101a63888005170a01a457280fb0b0210fa07dc1db24621b6457d8b8511e62cc4002806915ca1b6c54b80fb10b238bc2a682fd04ad153659081db24621b6457d8b8511e62cc4002806915ca1b6c54b80fb167e15e43028ab301aa0e8e0468acc81f7269428480fb15662c841ee83438c260a5e2b380d480d300145c288f303b62cc491886d915f61b6c3888a9700d2215c2c7850901f62c841ee86130ace03541a1406983b61c440028b3f00d22acc44681b18a122c82034c1db16ba1c444048b3f02fe48c436c8afb0af223cc5988605075e488436d8a9705d200ec5288a0d0ebe1d84002851d0f0e) (q (ReplayFast.packedGroup 6 0x15ec303860d16aa181c30681bd22ae181c306882b12de151c36c81b5008602340dc8509152a2524564880305621f942aa8ae50d420f744b780f5166220de3888b210a2a2cfa2a3c0f5034a00543578b11025a151c21e8a491ac51fa64b78f7b16b21ade36989a28cb305a4139457b8c0e25bc34a882b037206940de81b5000a142432c8f7b2166010c54a86ab0af60ff2355cbcd1e3a0e861d080e08d432aac550883d0cdf2acc3068ab68cd72cec74f8b568c0f20ac95d860710711966306894910060ac43f187e50b261bd22c4c7e30fca162437a457ba55a20f4770455d8e3a136c6eb43ab90a2217c1d5455b8ab6001418280bb1f6e2f6c862826d2321156e90783050f9602ec5ed807321be3ad220cc7bf156d0eae9a8800a87474f0c40382a712910d7e1a89002805700ac50880050f82280c3df8c1914290d661a8888085f30be420c41c1908e11ba015ca0d0c1a285401587c5140500ae0158035140d00c65f090f316a500be1a2942b22462d4a016c3030cb21b8c0e18359177500ae015878713ed00ae2bd8a19005e00ac4248a0c805700bc1af802b14061aec5068da713c100ae47989fb005a00c401783ab0a8624a4475889f0af628640a389ff06be0e8c01587e10aaa07044f086c1141a27bc9eb89dd119230cc4f541c18fc60b6ca00866e805f28442ae835f0d6e280c35f89e10d7a27bc506857b14320e8c29c802f0062210c39f87ff038227cc2ad89bd124a2e8c3508757104239ac41187b50a3e135469b41c19d6207044a4457b86be23cc4fd802f005a00c43098543124a2e8c6448a0b0af6284435e86b7141a27bc50186398e5a353c002457b941a183450a87c511e627ec01680310c26150c4928ba3005e3224505835f0d2a280c0598005157627bc95886c113c1122643080b3275e1ecc27b83f70e290d7e47989fb005e00b4018835f14220eac79e85428757184c3018a27028e27fa1afc7c313e612242b289ef07560e8c33f841106bd15763df8a14891300bc01680311e7d0e8e1d18a110912280c506860d0f8a2852244c3a314221b7c50643a38d6a00bc01680311e7e0e8c1d5c7c114050e8e2b289ef0dc228321afc5390d2a15545018f370d161a3c28786950aaa280c0178031036e00fc1af8a11137202cc33582db141619bc4738ba3000a322400b8d8113a90d7e2aa855b0ac227cc4ff80b90e9e28320d7d1f315de15c45814125848208e4092811d09120182093c07700f20e541d540a790ba0d7c002408798a62d92041cb310c1a2cca040c9511649019e5c5891f1019019648884808093019402480e7062a393438840658db61de403287211f7e051c4158f7b181638f447689a080931b6c3bc80651f7e1c8435681e10f0e051c07a806700922c945a18b3515d22adc0ed807308bd012607a8ca900ce051c36d87791f7e1c84355841f0f0e03d4024891f15422aac55385cd02fe158c32989350c1e2812024cfbf00923694572404980ce0b7c04080490db61de43568787028e2c6403380cb0d56107c0e48c5b0a7d020603387870b9a076c6d28b2080cf369438840658d5606bc1d1406380be28ea024c5551fb1011e6828afa808b222c52a8af9008a2afc51e40458af6256c52c89871472029c0318065008e019c022804915f2270c4458a55010228840418087024e290431c88c10b9a158c5128887146242ec002412791162954212888b14aa049c0408a210aba28d47198a50824f222c52a8081024e28822aec88b14aa0204510855d144a0bfc41b87e88abb15ec4c38a390aba222c52a814714ba029c06588a706e23104516457b8af628724c3c0811442222c52a830b111629540408a21000a049c61f483790c22942093c6ed14a1029e4458a551712222c52a8081144220dc5168a5106221bb40938a41105e029c52e4127911629540408a21106e28b452886ed0622049c002495b91162e624a2c73f1826068a484c991034a1a3247dc5e71e0d233e846800491171f0c51a87bf0f82296460c8a448333213c6a48d970eea066232cc1c30571048609080608c73180c305895a8af7020451083c1800a03ae4a28085836a01ca040c0eb14aa02041758a2d0f8628d43df8a51188a2962040c0eb14aa29445ad808118a62902040c3c100c601940238067008a012457c89c301d6295435f88330102313c4b287d7000a15848464081878203ac52a883300c601940238067008a012457c89c30d7e021404082091d32074c0d68a25078628b42bd8b8506a223d45148c0106de1f041ef8bd9148a28f45258a4c8af7018c032804700ce01140248af91386021404080eb14aa1afc10481d3144a3a640d683c11066020c15c82bf05ea029450e857b19321f5a1e1c35b234d0f0652e8a5107822964421860687832cdc075c0eb1711080e0218597152a2fdc5d240eb94a203ac516806f15d503ae0fc83af01d60b6c17482dd143a289477f804307862f7a075c83700c601940238067008a012457c89c303f203ac1e092ff06760d041b38a29040628941b88a5d011e051c424882510463744139420399ce3c740d281f100f60a1c1ca40eb906e018c032804700ce01140248af91386021404088f911ea23ec4678c01126e03ac35a86c10d7628c452285ff0c72360452e865919a206b451281d3040519660318065008e019c022804915f2) (ReplayFast.packedGroup 6 0x2c9409a80ab2566222243dc7bf0f822d3c0028591182e1efc54d8005173e47fc15f91ef156e41dc568833b15d235041b4895d12d22e444428cdd1f520eea41fc0650f7e001414c8aff0aca423241ac0bd23dd20ce2b2872b8a122c9214cc7bf0f8201945a782990e0f0014374c41106f9191e35a837c8b6f070c54d437d800a01cc0de868e867f00142088073037a1a3c15f86e1009e41242c68536867b0014192cc170d210a663708b6683ab070c3748eb082af468c032ca1100c904de2d6832082372a741ef8a8281d300144238bf9100217c460940cd882612fa032c7c1169600140ab80bb0f8203342f48b3905322b7c41f878716ea28342d38e311636252412485f11e6a171c4df912716a204dc5a481d5158e046c074897f12fa1274261860f117a14ec76c83f100c9055e3e08005019a17a459c829915be20fc3c38a0d0b4e38c42f88f350b8e055c4998931117a30045a5912716a23dd41ef8ac685331f043238b4a82af055c59c41d58f822ce441981d50b6e372a09bc7c115be2ce44198249141a001423e847b026e075494f827b1eea186444088bd284e29cc507893302f507563e08b39000a25f44c188bd126e16c40878e8b0176055e5398a0f1a6104de506847b0f822b7c4df87bf158e0a6476f833f12fa207402688bd129e25542d888130e5604544608706819b001428480cc825b1f048938b4a819b28342d387c1019a38c46298b4a819b1f0400280cd188a2d2a066c0cd0f822854506847916960d44401882b0f822c6c2d380050e8e1d1464e88430e5e176c62987a30f52276c05e8b5116922dd431f91ff026e29cc4f98aad05e6407c527839509ca04b420f8b4720ea18da09bc7c1000a0f344408a4f0d5a41d420240cd8f82001406690b5169503363e087cb019a463c4218b4a819b1f0450a80cd1da22d2208dcac7102237d491f92431559033640487c1158e2c6c50a89bf141a1f2c002847f08fa11ec7fe887b193a31146298135254e2b7c91f829916722dd41ef833d026e229c4bf897d103a29cc47288bb02ae0334556811512220b8408d81d51111033640e837d064a08b41178889019a21c214cc7c1158e2b7c41a8edf12fa22f445d923f137e2834459831f0b56204a09bc833141a11ec23e87c1158e26fc56f923f05da05fc1ef897f12fa260c4c28be5117624dc44287d70ca6195c1dd83bf0b560cf409b832511be245411682990d9213b250aca0d0b4e1f043e58005142a142400284551c62425c8c74a158f8220141ad8d390f96286491f8a15231d28762ca8536943328343e0880506b62b7c19d87ff105634e456389bf08f228645a88edf116625f42d588bb117a0c7c11288130e362d2250cc7c1142b33d45a548b3958e2b7c91f832111663b7a505ca0b0f822cac508cc190009283650587c1000a23cc60c8b2a94171efc002850b1669281e0348b648d271d043494a0594e615a458d45078a0e1d3425f4a038e521c9c40e49ff96822c8c8b1860301ea2cca4fdcb23139a29ec4f880c913b127de0058a1f051214124f9cadf111a2ce2377cb290dde2b6a4f7c6df0f3d27ae803871080cb013403249e1965a32dc57849dd92722c724eac5ef15dd273e5a5860d169d2716444881c93870b745ce499393262a6a4decaf50f8a2bfa4d8ca910f8a2a6a4d1c6ed1c6526864f48af493272c9457f89e914f9261e57b8b1d165a29d406585670965256e0e9903e912f355c5904045808a264a015c02b008a225a064c02b008a0322253c02b008a129a30bc02b008a185a3a5c04500561d2a09bc045026d03fe015804501fd20ee015804510750a6e015829a92a300ac02293028947011401584a286ef01141bb4911805601145ca48c1805601147d1437d808a00ac1be4893808a00ac72f40038056000a438c02b10e1222e0158045170d2226022802b1125193601580450c990136022804c90ef011443b481d808a2222409c02b008a320a405c0cb1a41201e3e28a728fd30b8c54b46b795ba207456c46099a5641e22f7cad5111a29a22c4c60d1565161e36f874f0ae91566360891888933a542248a908a373f8c257876481fb03f428d85588af71ee488582aa8a37146c07e8547105606e40de86091f9616249018629139e28fc3a88c2f0b0e12dc7a586788203069400a82d505a205ac6bf810122221b5421e413382ce04ca28dc00501fa151c41581b9034a06f4820857b0bde480c801909706a23cd41b182b1056e12dc25d85370b2215547a583a10cf218045b287c10a350e8616a83a105a117be2bd858998a6151a2c2c2d5157a0b422bdc0fd0ab306f475a40fd8a8e20ac0dc81a5037a06d40a38a270d6e03f48b685ff09a2010c55f8787102615ec5e785591c320ff44188adb15c2299c8d08ad50c26202c7ea4559902613446c1883116b22a6c57f80811626074c2ac86348af72f3478e9377157903f60a38a27105618340468abf07ba161459080fd0dea2bec808857a81fb20ac2cc860901fa183446587e505621fa22c2c60901fa183469f85890b0a17bc15886f50fd3201c61789c50ea11ade2a38147144e20ac0dc81bd036a118c4d888cb22da2bec04680fd0c120f7447986b70b0a1f941588807185e1d4425b8f248d6f2c84564857b95660d0e3888a9706862cc22a3c1a50c0e25bc2bd85471ef61fa435b8c488a8f)))) (q (q (ReplayFast.packedGroup 6 0x47fc05e8071180a0184503941123d9026635a87e70fc2076404c8cd1061a0c1c4358b3f01ea20ac0028a7916622b945598b9303b606c214cc6c116750266002821b0c8e104c35a87e11056218c6c08cd10fce0c3414c80050b0e02f401a809900e6334c0de8505178247fc15f822522960f7421b833b246d0a6601a800501322e6c2c380bd23fe0f74669831b19b625fc472860f257a43bc65f893884a740546968c7884371ad438341d98d6a000c5b5821b16b2094c14c81d915361b043838afe83b31ad45ac8253000a0d544b081d882af1f8443081568533000c5b5821b16b2094c00285930b2e2bfc02086c115362d9c13dc2192811094e0028b4f0d721aec8c28aff1536164c5e8421b80062dac002821b169e094c2c98aff0d8e2a6c6d2918484a71ad466887e7061a0c1c8c2846302ad086e001806516d5076643a8b67153e055e6c08d12818707845f1409180b6447c12f8bba80cb00d45b34003800a1efc3e08a0d00ca2d3c14c8aff00061ad43e687d50fa61b2435e8a9b16ce2d640e1821914be3a0c3968d61156e1d3c10d8b61081602f4574847f08fa11ec34f91ff057e29f40208ad106760da406183b90526087428481c903c22c947d680911b5a238c2d688bb06ed030e55b8ae915a20da44e888f911ee239445d8fad063e0c8411581a11221025e6e181d88007001450680650f7e000c5a1815714fa030c55b829915fe15dc04b82e70fae257400f90072119067e3b7902682af1efc03280c3156e1f045a780050176055c16d82e50b6e0af20abc0650f7e001405d87c1169e055c45a8305022d055e03287bf05322bfc0018b430aee025c3eb895d003e3004506878701862adc3e08b4f0f9640548c481dd02ad030e03287bf16ce01943df8a0d0532000c04b80c315d22bfc5a185770f822d3c002821915360bac3eb895d003e067c28481dd95fe2d0c2bb85a7164a1cd476791350ede107c88a419f80ca1efc14c8aff00062d0c2bb8097141a030c57480050f961f045a7821915360bac3eb8967126e32544ae801f1802169c28e9189003a186413d83df185620345688367099a2224450819f05ea00140ee92dd14be3b3a0cfcb4314fa140c01d819e84331b8c0fbc2f320bd030e3df87c1169e00141788e1f03c6030c08b41e39e5a46a2061c7bf15fe468c02f87bf000a02ec53e87c1169e02941788e1f0e9e384400c81ad0f0a2a6a04bc0030f7e1f040328b4f0f9600144159049229e20e404b82f10116387c3a781e301760abc46685750d9607c40de80c32369078e00282f1022f437c039409780061f2c032883920921efc3e08b4f000a025c28781bd23de0174061c05f1c21025e3df8065156e000c3e58839229e412414c8aff0f822d3c00280bb017a29f43a7801908122a6c5ac802b93d24232001c0650f7e0a643e08b4f0f96001400187d10056025c061852d000a102c2098ab715362bfc2848b25022e47bc86281ad0d0e3edc53e803b13d2032c5ac8c9b0392391208bc0050a123ed482389b3033247440b1876f2229030e3df806500560a643e08b4f0f9611e400288cf00e60cf41be81bd01861d04365827116b247fc8f79210818720ac4169047018623444ba906b0f0627da061c6f706f9025e00187cf105601943df829915fe1f2c04b882d208e0bc4634808b071e03040e48bb507d206246e388cf01862d6204bc7cb00ca1efc001802b15361f3c14c87c1169e11e40028117012e0bc470f80610826094a04bc7cb0f7e0194001882b1f6a2c343bb8775012d045e4158aff000a017c02d81c50e862e7c8d48e8314fa3ed45ac803b067a100408b81e30f724e1429a85331e49078e57f84e709ee1144482801f037623c441386011d9d06ee1cf856c822f29f400287570a122bfc59292e9015715644558ed4812f105488d402b90561efc3e08065169e1f2c01582f320be1b8c416904703c6045a015c7cb00ca1efc3e08b4f03861f3c14c8a0d000a2adc01580eb14fa468c1b5841300c201d405e8ae9057e14248ff833b164a2b443228dad06d2238c2d68ebc8057016c02f81c31056001403a80eb208e0104371874f054a3a0c0dd821d03ee1ed2001c0650f7e0a6457f87c1169e001405584ef0826102c03a8ae901d629f42be82ed0fae257c4ae8b91003e423403287bf000a01d45748a7d05da0a6402087c1169e070c32280a5017a01c4030819d00064a2417981df0431000e29c80650f7e0a6457f8a7d0afa27445068ab71bca032c2d682771e32025c001802a8c8b070c8f191ff156e337c56844ef80ca1efc3e08b4f01562d9c1b5c6e306f902ae03287bf05322bfc3e08b4f13a2283423c80051536055c055883304e2233c1b587430e5a41045b0853708fe11f42c8807306fa29f446e819d0d960bbc4b28b591746191489f80c886d71efc3e0833d169d094e3a085e704a509c600280bd0e9e1a440e2904100c2094e27e84be815700142968157107e01943df87c1169e001420984010532010c54d864b15fe283443d8a7d11ba00ec177896512ba25a4627890b003e22147428ed5093a130c2778913122a245c45180ab23fe47bc5688ae904a61d0c7418b590a124ba2129c9d1000a14240308b25026a26a4026888906d6094a055c7bf0f822d3c002840b08262a6c57f851d035a07140de892b148e1424030809104e2) (q (ReplayFast.packedGroup 6 0x1c6c47188e716be22ec12a847f12220c82261c003139a001475a841b09862b9c039850b0a120df429681bd03ae2ccc2088413057e47fc16d81cf17c60cec5678ab503920da422588e3117622f4190831f0b5a16ac4098b650e5a2d7a261ceb5000a01cc1be852d037a104c8f7441b88360012022c2dd00062bf45918b4113fe275c44184c312fe23943078044884f0cbc0024353800a25243fd864e84370014857882b156a2db44028d3906b637e457392a112fe0b74472860f084e0116773804482730d6c7bc40fb845e244204cc0fb14220262098c6410016481441240fb8132000c002821b01f62db4084d12716c900f605d83090b2a00f4834810881f7026410d80030f0e2d344e68479000a20241a98ae701f62a643638b6515fa03fc79a81390b8e17842f989490bd22ccc1248b41254e27fc0988acf1dbe25f44c18985117a24dc4428ed90b6e29ec05d82bf037201ca2dbcee902a904c679a80050b6e04c403945b7800a140633180728273026400284790006086c07d8b65169a2a643638afd01fe3cd435d8b570d6a20140028747193a02f415f8a4f0bb61ab207fc5f10e8a103497740fb8006026410d83530f0e11e4002850106760d4479a8363159e126c2f883c101f603fc361840d0b1a13e479287f9097d03fe629809881f7000c53d8ae706de202459189cd16824a9c4ff89f102fe323c07d897f12fa260c30788bb126e14ec190865307e216ac09c80fe8a03000c04c821b06a62b9c3c380050a020f340018b23013229ec2b6c003000a15b40d18b41111a2ad4179924d129220122b6c005193a01cc0da90888a03086c5b244ef800a0f3605d83cc86a70264001800504360cbe6228b6484370014284821a850b36ec4e7421b8d6a266c0028fd30c1a086c19785930b2e3b245f680410616341c4208a270e222cfc5728b2116aa22341428ab2865f02341ee86b5000a3f4c3068b110fce301c6688a27061a2c843888b3f0226158c197421b8fd6273a0ecc9f31559026635a800503b21f1404c8eb504362ab41a9830b180e30fc61a858f0f3e29cc8bb8d99279e27cc5a843538f8a2d2c3e28eb506a60c34539830704362ab400284e709a217fc8598b5113e613ba273c7c5155a1f140028307061a29cc01b8c6f15be2ce441e84e709df142458d44e796722b7c4f981db144e03d459543538d6a00143f3859309a2006c5f6421b9d6a1ad400282f719a230fc2c9879f0436134468f8bec84371f1400286b519a2164c57a81e914e6163c2aa901110562d2c082c7c5167200146d28d99168e2b7c0bf8c650a162caa04cc6b5020a07dc04c81050d6a000c0028a9904362bf43608b57039f01cc28481eb01b104de3a78b64820b1ad4002813703961c1c08241cb81760c248254105800602640ec8005026e305c08240d1a82e4f0c8ca8500808b0b1416381cb039e033c0688044820b2bf454c86c116ae00145b28a5f0d6a4e54030804301762ad474191ff057a1cb456782db060a2d7c5738d43242e0da41a08145020a2734002850b0a1203645998e2513fe07246458892820b001452f80610b220414814807302da236c1a941378006026435a8005026e2a6410d8afd0d822d945ab8a5f272a018405e847b057a47bc18b447b982e001209bc6b50e0e02640e1800314f62ad435a8479000a010423d8d610ae62e042098ae70f0e2c8c27383e9272a2eec8ff82bf20aa04fc567833b06d236b466f860111c6171445d81371665139e04c84cd80062d9224ec0c300e511ee04c86b500062ad457e8b57183e0b6c1818ae7000a070c5b2829907d247fc56783691d66114621583a68443000c573800516ca0a641f491ff159e2ad4325817f04423b2c47b8971133245aa1f4c005017a2eea14cc4130d2508865738e250fe603d4525918925424cbc5af4099a5be02620aac17f1bfe194c24e84c30af221dc4a840998d6a0264002830703ae01ca04cc0050132163c2c981d902aa11940ff883d151e00d414c4155800a02642c7859303b2000c0aa822106ee2cfc9dc8ae501ea00142cb858105960a9653c8b2116620a94559437781ea00142c9884903fe165c2c0858f0b261ad401a901106ee2a3c5308a8b151a0a945404377855e0a641aa86c114d236141528aa286ab29d45968aaf054b17340ed41ff95aa0d545424155800a02642cb85810b1e164c2aa81d908f205540ff82a515aa0d56360803515c10a9600285550b26163c2c0859703fe1ad401a82af0532182c15282ad0c1e25fc4e3914b0eae02cc38a42a5806a0bdc0eb802706da0a9214cc29915e50abe57786c116390a9617b8035004e0304305853d0c1e25fc6478edf06ce0f7478e81f1050e0ce20ffca85151e2a1c5308a8b006a05fc5498c650a162a320aac6b5000a164c2c093b90b1e2024435901103fe0014345868d081606f472281550b9623620ffc6b506fa00142cb86b50b1e202443590110b02104c299868923fe333a04cc6b50e0e02640a38a27153e001435a8bc90fce0b6c3f0882b03b2000c32393b90826102c668830d08362b4c57d81ff150a2a041b882a507ba298400288f3151a0c6c30985670c6507fe00286b50fce106c5698cd1028e289c54f8bc905b61f84415800308f241745728ab3054a0f740ff8757140e430435641ff95664804646898503fe221471042a5800a) (ReplayFast.packedGroup 6 0x2ccc2e580870a4e01cc84985230a4a11e45088555000e2d042d29007088a11ac36a86dd124224a454c893f11d60b8c16481c908ba16dc25f8021057a3e2c18b41018b4a314c37c4045810e001c00180050b2e16ac0038003010e155400285970b0616542c889ff142201141e08afd1646001454c86f9224e42d4622931b0f46086c1b0835105ea2e7c08081c6808b284400280bb0006171c2f889491e6a035454c86f9224e31145b692a715ce01144408ab4808b0dc402240d5861244b2043c00706fa1864508808701aa000c00280bb0a1601cc286850901d6424c4a48537145e2a64591800515fa3e1437c912718a6389c8d2821a81ab001405d82f51102490c79a836301d617c429b840d00861be46298f5c810f0df400180051d66000c1be86190a72035404389f081ab0d4c29c861906fa001c001800501aa0d440998a1711e62ccc0c2931b100620ac0c68b6d13b2229c50383671b4201ca0c6c3991b1232ca0c2c3510a7200142e385f1129217a45a089ff02b2248445e85b1021e0cdc0c68e8a8267186406a83510a72000c1be8a7b000a2ad409985c70bc225242f48b33168227fc8038921117a16c408785008267000c1be861901aa0d4412e800681ab0d4c29c800306fa29ec30c8a11000a2b3c4798b3302662ad406a818515ce36b430089ff0c26314c5b68e1b108a28fa0c2cccb203a061206ac003156a2ccc567853914f600142f489ff1b5a2b9c06a8a9908de07040c2c82b12c503562e38539000600142f489ff1682401c49088bd0b62045476c892911d636b457389490492273417180d504ee2db43a5900516bd04ce001837d0c3223cc5998acf06a614e453d8005142e04cc2e385f1129217a479a8b4113fe0564307893512fe06fc0c282d105e22b9c0bf83df0ca62db489392ba826704cc87d90f502d60e5a099c37d0c3211e44798007000a285c099818505b20b441cb80771c2a091c03981ab056a0ac40dc8537100a053c8614397872e00120c2c8f3000a285c099818502d60e5e0708072830b001c0028a170c320df423c82d505e218cc0c2413386da04cc16c435380060df453d84790c32001c00280c101962ad450b90f505b20b54178863306a606142858132830b2844002807303560ad415881b912924c6c402853710061be425d845700c21d443c7814f0efa0ea40c2886c82670014099807286a7000c1be8619000e0d4419b839711e62d940028f9d216a4c6c1a980728c67000c1be84790c3228440038005203e0a24123835100aa06344a4825da6362d920c6c3510319091e508901f000a18cc15f80bd048e01840c6c25d0319091e002805f0be21794123463385663cd485285f1041a14dc6f190948c330df42e5c007000616ae71f8eb48897072422544bd800a104c29b84bd06790f5e05d811686fb001c36686d306fa461214bca270f3e0f7414b87c514fa2bfc8ba856717d10a5e5398a91155a2bd48b0829686fb0df43f280070db6001436c80430da610fc42b8a950f0e0b2c21f808d07ae0f721bec0070da61b6400287db060e0bdc186837d011a1424261c3dd000a1a8c1ebcab30e222cfc590811315ca2bec2af8dac86fb001c3698c38818b45b40a38f7a800f001c1eb80c506fa1f9c8c2830d060e3344273815686fb001c1eb80c506fa00142cb85810b1e164c2aa830705ee0c2c8c284e7015a03d4076437d800e03141eb801b230903160628269800a14941be40c5800a001c3838509083600d41eb84790fc21f9c668882b05b60c1c03980d906fa06940e484130a5a47fc15f82690ea643043ab8779144e10dc062445990d6404405644278ef61c721f7c9f314e5044e0898b2087af001400380730a120f5c0f48ac887af001c4cd8005000e0f5c7e9808d07dd034e00285090a16299c56d80d315b10fbe30683dd000a1554284850b00062acc041883715c90f5e0028509000e3f4c3068b110fc21f9c5138cd310562164046830d07ba14c46fc40c5991a2aca003c4c30006001403980c5000e3cd415f9089031a018412e81ab03c207ac2138d42800f03142d58003000a1424591850b166601cc2618a11169a126c2f883ef039207840d481eb15320f5c55a8acf000e14dc05d8a7b01960b8c16488e9113a401c0438b40800f000c55a8a99000a1424591850b166601cc0ce89cd013215542938f8b057e0af4573833b05b60c5c22583690b22165447188e711d227fc57e88bb189e227419080071dce24421f7c0050a12143400184790986391407f8b64818b16ac00285090a1a01cc26181b5034a06e435686af1c8a25240628537017602f415b803f00c2063425b8476818b111420f800500e606e44a480030a122c8c23c85550b2a11642c68a7b13fe14ec490893f004212fc8e34021800a01cc0dc8003035a1424591819d14222d344e680990a3a1c7c340802107de240c43880c50b6e1d145b245b78eae00144a485090a163cd498480610bb620ac493877913b116ae00180050a122c8c2858b330a1a01cc2618a11169a0264200852d0a52424c2d581ad034a1ab47228757081a3cd48e393090bb61c7c3a8882b0d021de449e8b6d18023dc22d5c0050a5a000c2858b3300e606742848479098628445a689cd1f160afc02a82bd15ce0cec79a8acf05b6126c25d840d039e2f8c24e8ab5039206a454c83690896))) (q (ReplayFast.packedGroup 6 0x49a4513417b800646140108007013211e405987150e361d5c1d781f9058600140bd819d848201ca0aac0210006012c0a6c00500a70c341eb404b800a012c1868c350dda4612025c30d000a165c491918510c235c477f8043152900261868c35081a11a45d740038042183400b8021000a014c725860d000e11e462b8b3f15ca2d54046820d07ba20ac4208a2706de000c3ab804b001223944bf8509219d002686080088097183400285091a0a2c8443f8afa801300149b38f1d179a01cc2848abc8007008400280530c1a08344208a27105602341ee800716aa392c57287111392315c59f86fb0132000c6af897f12fa260c4c28d29117a24dc34d86990392132c1f880e9152e05340e8850b179a020c0608e6702fe002402540e98c1a142468290da8097222c461848309023b6402584a102a9025e92883a880a703a4003802100a61e1c02a813706962104306806901320014046870d18ba164c59f87111642044c04b8b5482672bc43018af281d300840298137000a04cc074417b87ba05365aa8ab3152e38349b24053804204dc002850900a504de002858f10ae248c35140538042289c479860d00d2001c04c8003000a389c09b817b2442499c4bf88e51a52023468283dd16aa1a6c59f871116422b940419367152e05fc0a6856305ee0ba40fd81fd00a5061668285930c1a10b485f417b800a164c21f41378042001409b8859028b2f1c099c8591c5e04ca09bc02111e6389c513860d00d2001c04c922124ce25fc694810102131c4457d857922fd04069408b18812f3f5457d4055828e0d2c420860d026235d428f404581d2312c2f98c0e8043000c23c800500423ad402a8b65224e31145b68ae7008a03fc79a84ef14f615b40804045800600140108eb516ca449c6228ae7216a20ac04b87fb0ff214240224097800a01541e68099000623cc599800500423ad45b2912716da314c5a08605216a20ac0038b5715fa25e46228ae700aa29ec50d8109156a025c6a64109800a0bcc0df82bb129202f406acc9d1009025e69488e500062b9c0bf8b6d0c0a273404c8ab52542405416f8097130626147d08937110a222c252817b07760efc1288876810f02ec4a487fb01a901560108eb500060014084800316ca000c0438ae716da008475a805506a22b3c1b78f35000a14240038b5708f2314c07f92a7134d01560018b6d010e2b9c00280211d6a04e42848073033a2a645a688f31666001c5ab8803100a20ac2d48b6518a61cbc5a08b5f026e11fc23e80548273111c0394137800a22047a08ab505b6074c1294087800a008475a8003065d01563ac89fa808b008475a8c5300062db40038b5708f200148e38d3901fe2b3c1b789a68043000c0038045156a008402a8afd16ae026400280730a122c8c21581371532072c53d879701962ee479f892503922e8c28289190eae04e4296808682732ad45ab842b000a072c53d8bb9125223ac0de82bd057e496c16d8f77064e114411d92a1082a20a209bcb57000a1424591842b00e606f455a89e9206e29ec4a680bb0b220f5c47582bf097a0c147ef8f7680ab000c0c24021800a305c0018045156a001c5ab800500aa10442098afd026e02ec15e91ef23fe0b6c5738acf00423aca09bc00500aa000c2088afd0826011455a8a11000e2d5c53d8787164627a454c8b650dc6000c5a08b6b07d20af48f782db1072088202ac8f3000628445b58e25008a01540038003156a2d5c002833d026e000c002850913fe2c8c19e80990a6e0afc2aa833b02722bf42d286350396074c54c41398aaa1c7c002850916462dac19f85950fea354453d404580aa000c5088b6b11e6001c00280451682389423d8b9f14f604e4284833d13fe27c438f81450a6e0af415f85a505e20cec19f897715cd051619e8005000604de05e8136827300145cf8a7b16d638945a08b3316ae10442098afd143646a4573883902fe221c7594045800a305c0018185008a0864266404580062bf402a800716ae026423c80051532011409c86910d1e2d7c37b82710e9e1e943c987a30a6e0afc28481450cf22c342aa8b230c0247645b6404580062bf40028b9f14f600ec23c8a1111e62ccc0038b570132100420985090a5a2c8c3cb82bf23fe10ac022844d06762b3c5af8907120a22ec5e1801f123232dc3ab85ad06461c720c2c1850e0d070603d877508e906364448e7a80ab01540028c17000600140c680bd026e1a420c6c691009e0afa0c2c6e116c904e63488e890d1d04063c38b22810f0dac5b240558a520012022c00311e62ccc0038b57013210ac2b38ed50c6e2d944829189109e2f0c6868b0c804310ac002836908a2116c53d81cb1531001e0038479010e011401086cd0db21f7c3ec86db0da6040402a4133832a332c1318948820300142c082cb0b1e3d4429285230a4e332c15d82bd218a0d1480f829702021d343bc8b9682031c6c25f85071c0632ba02ac0050042001c3668045010e160416586d30fb21b6402a808d23090156002858109864612010c0050a12000c0228087000e00142e58a1100e6149c0108055145e040202ac1b52429008604380050a4e148c03985cb1422000c591804514f6001c55a802118a6163409c86f915ce06d40f08055057e06ac567833b044a337c1b488ee8043000c591804514f62ad406580050a16) (q (ReplayFast.packedGroup 6 0x20241d7808310d600d40028a6f075e020c1a9880910d61b7c594817f25be2a341748b3501e22aa43778509162d03c65968a8d10121f2c17b8cd1187e075c01385551b0a2c5c71380c1007610ac07888b1115102be0e186e70616087c1118281015e3d6c673917c8163218459840838f96020c1d08b2d06fa29bc13080b106962cd459886df0fc60c2c54683bf162e1bbc4f485ff15e10efe59886df1aa90e861be8a6f04c202c4513834b15b62fc41d08b17111a109459443a18d9a35521bece75121909865548a5b166102c659886df0162355458b40b186962b6c598860d166a02c4130814716520df45378c8504ba2aa2130c3dd24f60984410437d96621b7c6c085970bee2c12058c0b10d9a22646238b3081632cb4300814707422cc436f837d01622d4c31d877727c20a0c9f3437d828e183459a86df1b022aa41be8af1077e4f3c54643bf962e15540e983a98d8218d21d1c3991046138c1de90cb02da05a473743a184ba2cc21becb1716520d2c56d8bbf1d3a2c14537915913550dae3668c3286a71f2c041434b80de2cc219fc07b00ee190219ec4db09be1e3a197cc590cd50c8e71c832280eb4bec2098074864f22f4490414198260502191c73f10ba297c3658c13128a0e8a15ac42b0c6d09de3a381a284e31b8438342698622199a12ec84914b5095e3e28a0915be2cac41e817f110d09260898b3e844b29bc3018a70842b1e7c0378b20832b40b4038415596b22cec53a8a93074a2b82055c60d05ee0f0c42c8195042a095a04cc0eb174900863068afa801b255c5b34007838a3f82001c099000a001c010800302aa003411280ab0ba6097413482710a122bfc53e8b430af20bdc99f879f0492289c8ba863503923c745e68acb0b0a0d9c9c3887f1056369a124caff14fa2d0c2bc800501ea09240e486ab00e509c600180ab230909a6055800304ba00342e98021000a098c5b3425d800602ac00685d30042001c112815501321f1457a8b4b0f8a29cc99f800504ba289c1318b390af2041c284879e84c7163c8eb4107905e182c43f81070c69097653982f7267e001407a814710922ce461d85790f3e38c431a807303920e82055c00d04ba001c0aa822500422a8c5578a6301320014285850915522a9c215856701562ac431b8a2703f72acc36f81fa81570894006825d154605545318005004214245538567000e2abc215804128122a0404c847901661c5419e8757080202aa12ec021000e11e4002850f04ba02cc7f192590d2214b41314097812e1dfc0dd426385ee437a12ec0050042143c28481550006001c04c825d05ee06f486f82b9017a149c29687e50d22329c4158fdb096e09a4131847111c2334c63d426385ee0d94435806d073206a4131426980420bdc3f2882b000a02f400a8007044a11040aa8003013211e40a38f6b0bf20d9479181c90352098c97184e50c0245e2131c9cb18a1097601082518dbe143c17b81d684932d6457f8b250e6a18d2123c339050e1c12112c02103fa000c010800d048e2adc00285930449091e00280210b26003400187c503fa2ab4112ccd10dd6461210dc071178a40b2069c4111e6d0036010822503fa089401080d3001a0b0c0aa80070435089606980032309086e0209409152d034e00680030042034c6cc806f1361034e006815500060084003878700cf019c36f800512ae1c1c020827b14c22a6c5498a8515162a3c543883d111a05fc2b18a2718ca03d45464067858600143cf89b113464f3c51380ad0f8a0fba006c2c302aa000c0108007000a07e4006806704361f141128adf02de2b844ab81d301a62b72112c0051bce0894037933f14e626843cf42259a2e001210dc00514fa2ba45ac8de715fe27a468b8b2480cf000c5b38067001a07e416181550042001c00287c504362b7c0598abb04431424639421b800a14240038b550436019c0fc8021000e026423c8005044221944268a2722ee02cc38a871b0eae37cc0ce841b12b601fc7134221800a28040028c9f17f60c1c37a80b30e36067492c82bd0a661a4210dc0030042001c10d4067800600840038067043703144158005230a1c445aa8bbf193e2bec2c089e91641019e0108069001a05540fc82c30006001c04c800500ce34bc4a5889d230a2b9484f81fd167e49e45d88abf0f92289a033c00716a90036003806716aa02640038003001a019c0108069230a055416180051a5e252c44e81fd0a1249e20fec6e50e0d019e00681550586284c0018021000e0264002806703fa42cc047d33f03a60b0c50983af03f2086c4a688eb079e0b241ee808f0f3e0ff4065880684370b0c0fc80050a1230841fe41fda67e074c51389c11c1a31e2033c0050a12019a0f0c84917661e7426a910080cf008436f8707000a255c20d85870e8202f40f0806703f709a445c41e1800a05ee60b91fe80cf00845138371075e25bc0fc8003000e0b0c0aa83fd001a284c1ee8f910682238c47388e511762e8c4bf831f1eae1c0c033400d8042001c0bd800d01661b7c20d400d82f605541618a13075e07e40018021000e026423c8005267e078447188e711762e8c69787570e2a1ccc3988dcd017a07ec0fe8147109222bc41184730a1200320feca2706e207ec1ee81fd06760c7c112871c83fb0afc80f871c83f72edc7ef8c2283c3074c5ce8c7906ce) (ReplayFast.packedGroup 6 0x204060836720de25fc307854325d2294c0048430806b007471b81e8804b00742cb91dd16cd00766a98ea3174900365b3803508c600d41df8ae9003a08a40068b67153e166c02094092861003601a800d0aaa099a006c01d001e2afc5b78081077e00344158a5b22d9003601b897f16b2003c5b78da316c200d40068025101a2d9c3ab86df091100360068034806f0074592822915fe183c99a403580ca142c1df80350a060074592822915fe2d0c2af800f255e45d45b78051006e221c329803916b100de0078051077e00d4281801d015a29f4592822915fe2d0c2af8e5315d22dbc0fb845905ee075c01b8a9b004e0ba401d80c10735019600783bf003a00d40568e530452168466840359ca600d455b81e9000900d600783bf15d22dbc1b8800f077e4abc7298b43003a2c941148aff16de2434435803510fe2d6201cc9351262183c6008dbf00723dc200ecb67006a2d9c36f903916ce1b7c5ee8a7d16ce1b7c60d800f15d24abc2818253003a089c230401d96ce1b7c1148aff00ca2a6c5ac86c1044e2d9c36f8c1b1686003c00e806515360ba41148aff007615e4589845f1a6624d445682f71d7101965b386df283a3664032825305fe084a129cc1b001e055c2c080251b3908a63c38253000a08a45b342538a4229945ac800f16de2adc1de934327e63b8c54d8b6715d20b6c0e985ff1686094c59a850b08c10f2e3a78d4e877b0ef41dfc06f16cd0ef600780ad0b32099e54f8b66801f003c29082671b022d9a133cea3001d052607a826719ce0af41418149073201b462881f102ca36a2133d01f076e3c7440d871d0e2e12c413343b7834a07c2141c0f519ce0af40a491cd26b60d947ed877f04b6231438d408f87323332007cb67279e023c5b388490506003c7058c471c9a4d5c1e58dda801f003c5b3884916b21f8c2dc831313262ada141ca9b011e051c5a18aff001e2c942af80f50e6a2d9c1418b591d9e1b044928ba3076e0ff41de81e10eae24621dbcb6710922432141c1470ede382c19f81e0811f051c5a18aff001e2c942af80f50e6a2d9c42486b50dda1b7c3698a9b169e2d6476792e90c6a24a469d81c903a6227c3ab8ab700ae2ba417b8bcd0182023c53e8b2f237d023e01d88c8801f2d9c424800f076e023c3ab87750eee002c5a9882522360e741ee82830d6a1bb445b428396ce21246aa408f96ce003c1db8ae91092051c5d9885f10462d4c0dd8283156e4f9c37686df153634fc04743b790921b4c3b78ca107422ecc42f863d0a961dca1d0c849188d003e5b38849001d089603b839d0e0904ce099824900de0f6c51380f504490df609986010d0a389c285860102661a1471384610b7609221bbc6cd0ef244cc83f8c431a36374c81a8715131a1c74858903b21aa07ba18cc4690a6d079609f8164826704cc713805100ce21241be8b2081f31b6c42482ff214607944a1856f1b82010407c872110360b5a099c13301ea019c3f5886b02262afa099c0f500ce1fac4358d1f157d044e1f7801a80cf18041db8377074222bc71380670b820f72033c37707420edc30088af1c4e289c08986b70fd60c64808891f02661d5c3b3896b004a45bc4bf88e50fc20f3c2cb806682670edc0998da7077d04ce1db860106ee0e84457891f0d6e0d04513811302660fa48b7897305261ed405983da87d30c6478985dd14762c041edc7c522c10dde089860102660edc1f88e2702620f743f083e9123e1adc1ed83bf0f96382c41083c30eae074c1e788e717461f1434d83771c610fc61f4891f07b60efc1db81130d6e04cc07a8a2706e21f8c3f083ef22de2f644bf8d29004a39942c986c126250fbe01a84e687d3044c80843db9b4e0eda1e1cb3b06a62c721dfca8f06a62a2a0cdc00303350ede59f835316410e8659e8b1f06a7182c3018a2701ea0142089c35302260edc51383530c160e821dbc3530fd603d4028860313de044c1a9cb3f0dbe3b82098c82510420e743ba8130844b1f1471841338fd60d4c11286b708ca20f458c81330dbe4afa099c601076e312441e87eb255e03d44158d07121a404454793330d4227a409981fd257d0ede3f592af1c161192112c35310562fec1a982250fd6465c71386d3157d08961a98c33044a0d4c59083a18fd627ba1bec603167d08964158601104a0d4c07a80510c0620ac3f5838f123e001495f902104d22efc0378bfb044a2a3c57986cd13d22d521a9c7bf13fd0d2e579900d16750d1e2b28afa867b029452b42a38f962dcc4f880bb0aaa2ddc1518561068e0cf429b43478f962dcc09c87bf240d0cf620883158f822ce2151c7cb211a2dca140cc5d202238ec2c9858105961bd2111c685109a30cc1839225005e164c37a899d07260cf41db402f860e21340a38c2d285600bc32c83f4836f4df476540f1a38613dc27e8347001502c618a8c3480a301445958b310c1a30da041c3071a6a218c42c86e703864f1c02083db0446307c1518d611e4e1d545de40518106014456d8863166101460418051144e212459840498dce0124059868d036e01ca028cb31006a2cc436f80b101e240e402840f180a602c2028c08310560ebc4048353166a02c459886df10c22ca40288b17191e25fc3078e27160a155c9d289e080a301440f48d788163020c05880f084c3001410fc6e50b26142406940f186a6))))) (q (q (q (ReplayFast.packedGroup 6 0x9047c1809d0a1200241be850b00a236a409f801100f2043c28680351fc6116423c85b5125a22f43078933030615542c985970a4e1f743ec843d121e0af452786af055a229473f4183809201cc6d4810f0a16014404e850906fa3f8c23c85b5125a183c6d0813f002201e41fb818300ee017401a8537056602ec15b87e726461e6435281f5190249e204ec04900e636a42858da1027e00440ae818308c6163c33a8fdf096e12ac7f1405d80923334039404980e60124285809d1ea21fda024c09d065a142c28687f700ba19440b3803507a6375c2ae8417115e0584a1480b300920dda0c1c241009e146a0b0c8410ed502762868161068a48bc521809c82c3142c028808d001214341b3803500e614240ce8a431fbe0d3c3348757220a0a441e9807902c20e74513818312fe25f469488bd0996146c7f1845908f212b425584cd06fa16bc2e68b3f0226110c1a5859323fa11b2266c58f0ce9132e6e6873723090f4e40b8faa806b00142858034820b00242ea879f020a26f212bc70502ca016c09f905284a31554047d2bf0baa1e7c99f8257137900d61288399006a143c0478241102e450c6284035800a01cc128803507320f4c26582d9209e36c4737813f10fa0042265c25107323c7425cc1a903ca36c21e9c251073207ac78e425184a20a16046800884a70024306828484a310c412987eb00a2289c002920b04a2399c5728b3f10d6173471d8a7902fe0f4c59085630ca624d4498860f1802225480790ce87a7001412987eb04a221ac8ed425184a2094c51384b900a20f4c770860500a2289c3f5920b098e25f44db880c898f22f4261c5cd07f912f62af857914d90f4e00282f707a61cc47ef89da87a70014039819d1c0a4b8c11f8c5084a312e4002825100e612f40de8bc084a31fac12984b9000a09441e9886b28022d54241cb5d0fd6289c905805127722cfc302926712fe34a42418cf0897312e400283f10d9a073a25ccd1f22ed094e00287c504a631bc5a580050b1e1b3466842538fd612e4002858f12c22a7c4d28253277203140288a2705ee014c25e807321be14247918b210392184c8bc44bd800a02cc0ce807307d2141225cc0050f8a098c5a5403587320e8401a44a19cae123634b8380891317dc58744839cae06c2240c3dd159d11fe5138b6c8237046c542447585aa406c013447390ee3fea237c7690c850ece4238fc5195e0eca022c84700890eae42883ab16a61ddc7e043ab90a23f1c1d5446b85e20b42232c99104823812028c05114162cca231cda11b5205a422ec13f002108960b4822488b33f7c22bc4130649111e17a83d688773444039423f872a07960f283388283219c6e78140824b13fc37087b2824308fc11c81250016121c2468120870b0e144f2439190ce13dc27e800b218a4d441c882a1251903be154830307c5029605280ee88630e0c218443990a624bc83589750f06002a218cc271fe205945c6415f85e2440c1f08b7f02be3c5a216c1910b2223ec8628fb68833010c30f43fb882a21ba1fac00507e31b3c37443ef8606417a1f4c71b0e2e494426e8ce883f72acc0718ab5224e106202ac47300a9038e33780e303f62ae42c48ab707d20fc41f7882f213e2aaa1f8c3f107ea0fec1f48589043e2a8c531842d154e159c5578ab715661b7c4ab8bdd15562a840bf8c650a160142216c50907d1087e01f821e884b22f41fec0030b5d0fee559860d02262ada1fac3f51b4a2aca1fac3e91a0a16241f8804115661bb41858c1f0ba50fc61f883e907ea3aec5d243f59a3a0fc66a983e887df2a84350800d028e20c455c43e9954a1f1c33740b18dda02c21edd28517590efe69e876f188e1b5c26f81ba877b20ac85a4393872642421d1c053067b2c2c3e38c5916b10c3e5a38cf716a90c0637084110b1a13fc4c78438851b02dc5dd426785e213f427b910307c90986154830e84a7274c85e82608453159c388422791e6051c51392670a12225a109c9e9168d061e27083fa81af061c06b810a83e707cc0fa828d051e33320dcc4791fc5063601f8fd72095055e42484730972146209bc2a515c903ce2a88b5280cb1de489980398876264201ac8490746254a007cadd255e3b7a006c13700130014007800d16ce00242c98de70dd6055a007caff0a12003455b803516b2002453e8b25001e27a454d400f801a2d9c004800f1b321bb40ab858f015900365b3800d04c62d0a006cb67001229f400685550af2506457f400d8c9600d45ac800f16ce0024006803910564abc7f591dd0b72379c17e85810d6a4ba48ba8065124a2e8c34e81c90b0a2f34040cacb270d019629d8b2480731cac01a8b590072164c0078b6f0a724ba404081c900c902065e68f1d06ce3182032c03516b200345a780390b262bfc35c800f16de182c31a4039801e2dbc3058539006a2d645b38039126222c4a0c92e88073002453e8b6723ba2ba4325800f189a2a6c174803516b200345a786bb0a062dbc30585390ca6171c01c8aff25d200ec45888a9120a03cc19e8ed4807350645b3403596ce00d468f8ab6806f131c0c6403596ce1b4c1618bdd16ce31bc3698009001e055c2c080ac804b3454724401d8b26367a004c00901621bb45b34009806a2d640078025003a38ec41583010b2e00345b7850b01762e7c4f181b9034a2fcc5e68f1d164a) (q (ReplayFast.packedGroup 6 0x144114805586de1282024c1b1005e0f740a38a2715ca0dbc1a580490b1e1c4457d856700aa038c66886cd0a16395c246805080ab051c513802f07ba142c1a140498696163c31140338a1200ca023c22b01f500ce0198a8b279e2c8201ac02f10820152019c033028e142409988d680670b0c01a8033036201160a3802f115e1da42848156806700d437d81d303f200bc1ee80f500a2051c16183af109a40840198a6d15de2c6415782e30076011c5908769219a208c9f4836709823e3c4738c4f17460824103824f053609d434d4035806a00243068b2103f218349dc80691082074c161802f07ba39c437a8045174e4d9201ac147006a2c642c081470fd62cfc45c92be806b14240fc802f07ba0b0c5d28a6d036e00d2023c177018e0de408a82c911ca224201acad90fd60852017c047006a00bc00687c702022b5c046804901320c344258c34811b00bc00687c7008e040456b89a315c90126023810114ce00bc00687c715ae163c04e8ae10f0e2b640468147144e00d402480e3150a074c2e080510c2627a49ff8ad50d76188c56f4101820200ba046c02f011a040684f8004811b00bc006882b0f8e011c04e80350f0e2b9456b89b51346232c639402f808e027401a878701c6023430680090f8e0404415802f15b22b844b78ad71b4e42cc5d28a8515aa27a4533402f82021e1c046860d001204cc3e3809d009200d4071802f1ae22f7451393bd0aaa1ad4375882f04222c6459d89fd14e2202c5794101811a040430680090f0e0274024802f00de2f7435a86eb09e10406046860d00121f1c0238ad70a16011c56e809d15c21e1c56c808d0c1a002409980510202078456a4131898e2482080c60d00121f1c0238ad715ba0274570804915c642cc5138759033902360238ae5011a040409881f5034f23cc028418d834e2622080c787013a0124426810082631e1c04e804910560d34046919702030e241604047875e011c1a68047075e019c4b7809d006a1e1c071860d00121f1c41e91c918922c6485993cf174a2bcc54789e914e1019e0a3800d1062289a023c005008e183400487c500cd011e0808067013a1e1c0248069026206341138b210c12011a0c6c8f30f0e00d459f8017054a0a12098c04900d20404033803501c604c40a393fb144d04c604e80671b7601240348101006a1e1c0718b3f1642092454b8711258634bc2b180cb01ea0144692894a820302745aa809d19ee019e3c3809d006a1f2c080847f01ea051c0c68067168e2c7459d8b55117218342cb83550011019e0c687cb020211fc0a380f500a20ebc3c381db0c1a42cc424800900ce04c458d8b3915ea078626389211df104c60ed83af0f96040423f818d2166027445c8597008209ec42486df24f61e1c0a38131216601240f08273103e0f4c1128dd1187a06f41a78e1083b71e1c59087cb020211fc07a8051028e0234004803501c62cfc2e681db0e21087e2c986e501a506360c687c705090636587809d075e1f2c080847f067a1e1c07a814700a200d4071860d1092002422f80670f8e2c245818b071172076c2aa8a6b27ba167454492cb07522bb2080c28505be00140248023013a014c0808d05043d04061d7803501c60dc41d1897f05be0014024802300a634a404e8787008250240c680692772103c08092d3026610942af82ac831b00d402482df004602741d780e3000a014c02094090f0e255c212850b075e00d40718371074625fc694809d05be0014024802312ae4b64029878700a2063420bc35516390636694809d12ae00d402492d900a6183c404878701c6105c77c936b031910964ea8af2882f34a430786c103724b62207c50b0b1e34a4472803501c60dc43c3809d0092014c2df8623130e270c29542df875e00d4071837105be0e8a0c6c3af013a00d43c380e300a60f4c0c69409043e4b4c080888d0bde246453a43a38f8e202404e80350f0e0124976880f2432452c9b1895702650b7e01a80e306e2202404e8787009225fc47283a301ce0b7c5e992cf163a4dac0cd43a3800a00d4071837110120274024840f03364d8c3ac83a314e9103e5a4805314ed0f4e05e858686fb0abc54542ad8c1e0ab21bbc60d0f8a00221a6c08d01890d2e8bb800c83eb0124034800903ea289a196c9af00090ade212897c813b00140b0808d000a027484f8c6f018a051c513803501c60cb477d82b712fe23945728bd30e210cb604e8147144e184c15bc005013a31bc5fe409d811a0024024809d005e0c1c5138cc300d245cc2e0805103eb2cfc0cec605098e391a04ec08d001200d40028113167e02740b0c50b00a10276046809d001200d49578113144e181477d8137898e25f204ec161006a00142ef808d001203d404e80c5033a142401a8136837329848038a8a833b027459f41838266380458c4161800a3f642c086db1a0a127204ec6d30ede382c424927b1b6a23b48808e4d0f76137c10786b080930124002405d883e1232024c035009201743ab85090a1601440398da11b5204fc087809d03061dac7258161171e20ac5138cd31fc6103c23c8ed712f9060e04e850900120df42858051009201cc6d48da1027e043c231824100ba1d5c7c18fdf0306209451389c712fa22f426581b90b69060e02480731b4236a409f81831b9a3d148c24183905601240398da1069a) (ReplayFast.packedGroup 6 0x210404a405583fa026418788f300a217dc02a808d000a164c62e8cd110561ad43758d67008a01a417b8099001e00bc513860524ae25fc694869b03922f3478e816b0a120384013405580aa0236682800480ab169c0468a8900aa2a5a046c5a7000a023402ac60d21660152046c0e301320114047808d2309023e04c802f129a23ac9b3408d8fd6183403482531a5d0116002809d013200bc0228d050b2600fc284821f011a0bdc62e8cd1004e1bac2c281a50352079c15e8ce7017a2e5c04b8c5101c249444208148811b0264022809d1a0a1424047809d008a34140b7850901320034017860d041a20ac4208a27086e0234867408f801a00bc00480812166333a042c0e3001e00bc1ee88e50c1e27740dc9007079e299a040c00d026625bc047405581f20022022c509001e026402280550c1a08344158841005e289c0068cd324ae25fc307820d1082289c306871101d22c84285856314fd0156022820d108220ac306809d0132003402a8249011d01563068c1905ee1bd401387e70a4e16140d282bc808b027404c800d005e1e1c02a896f018a4f3c02282f704ba009c2a3828280ab1e1c042809d013200bc02a8101018e011417b825d004e02040d28282818f002407a8051001a02640178b55018e317466740c78aaa2c8457d800f18ca031c5724101801203d400680990616500c12887e480ab00343c38085005e0f7404c8a2702020c2c6a58da715ca2c842aa805502c1040604c8a2700120034099802f07ba0274007808f0226055455f8c5d24ae01442aa8100810b1e1c004882b010a0264006886b013a0104089827b0162352c2aa81048227002400681330132289c01783dd013a003c0aa808f157e014402483df02362b645338ad50d82158c08340498012003c0288099144e00bc1ee800d0266055405881010aaa1f9c36f8048820326144428983126e25fc30785cd09d23be42e18a69190e2b52047ca27005e10dc0b7808e811b34b404640b1944e00bc04c800d05b60c2c17b8787086e04cc047d41f0119021604e800d005e212404282f708cd02164248099016202142c0808e810b1f9c60b80850de9023e07a809d0132155460b8009001a023a063c17f0e2102c615e82b9017a03d401791cd06ca14347ed825b0eca01c204ec00d061a02740028a9501762cbc42080b10202010a058c0bb0b2e0c3461a800d152a00bc2348f41057a415c29b409d829a00bc513800d12de0264007809d157e014430280b11bf225fc307867b018d04064878072818f003c5138099157e01443029343061a00340048d4b0f8e162c2cb926c816300340ad8004813b0c3404c800d005e1e1c0808abf013a031c0588d63171e262c5e293811e39027604e800482030c3433d81011dfe3302080c099001a21ac85f40b1816e2df204aca27001e01443029413005e0f7458785c9012a29e204cc0b10f0e026459040f9944e00bc1ee800d009102c600288f3013203e4006802f020220ac058896e8203040407180f9005e03ec007853907ba044c1068841144e14c44cf4113820200bc07d8539001a333a080c02f01f614e416540f9805e03e407dc1970bf6177a07cc00f01f2158c04c871081f314e416580f900a214e4006802f07ba038c0658a67106e026604c801a81f300bc028800f0a7200343e581590c1e25fc07d8eab1b4a20ac0348f7108fe03e473c40fb8a720b2c028800f02b224a4475802f07ba1f2c071816f1c923374163847f06ce0e84572400f801a2cfc3c3800e8133183400482f70225003e006860d00121f1c58380fb0132039c0178b19026604044bf800f21662bcc17b85670285003e006802f07ba003c5134101801a2c6401780fb0132039c47282f7085103ee00680fb02ae2cfa07dc00d167e00340808b3b01f6289c3c38b1912de2b7401783dd0c1a1b7c00487e70f8e04cc2aa8b071dbe294c4bf8af30c1e32da080c00d00362cfa07dc00d020203ec0bb8c3a81f7003407d8e4d167d03ee0068b19020203ec54780991676051c4e98af313d2038c12e8b3e828f00340808147257d05de4248b3e804f278c10d8026828f03ec30688410502051a080c00d020102065e686ab0101040658387c7020103ee00687a70616003407d80090f8e2c1c61f86ed167d04063d3800881f70264073800d01f6040430680090f8e2c1c185801d02ee010413d4177801a04040abc60d257d051e4208cbd006903ee07d814710823aaa0a3c00d01f61b6c04c80e7005e0024099810118aa36042aa81428203003459f40f985fe05e407c88190e4103ee0068b190132039c01783dd144e03ec0048133001e25fc47284291a3e2b0a07dc00d0f4d026630d8098818f080c02987fd030902c66588748813302640068a7100121f1c58380b10e21026604c8008813b07a42cb800d005e2a5405d8b9f00860a7c82b83188133003453887c7160e165c1868a950fce010c375871080cf0bdc4208c3b0fca152423a40498f8a2b7c59c8a9114e627d41d2400d801a1fac3e380491056019c0628ad718de268c2ff858f0fca0c3417b82208093001401783dd001a051c513858f009231bc4ab886113461f843f282db04c60c3421b8509011a23944bf8cdb0c0201fc3e28454811b00bc1ee80e31f2239247479272809306c4285802f07ba051c513858f00923f645728d0515f6))) (q (ReplayFast.packedGroup 6 0xf741bd881112fe183c47989eb00a1011600d8bfc80670014010802f01f61e1c1654027804e00cc00d9185000a003484f8144804f015400d806911e60144006882b10b2213401380088067015400d806911e60144010800d060e28443669013001230cc4158027833a289a010c02100362d5200bc0050a121804010800d000a427c09983c3002e0034002909f11e6389a010c01b001a001484f800f088a00bc1ee8695004207e402286f5142200cc0138809232e0c6a013c0330036003400283070f9611fc42680268067006c0078445004207e434a80450dea284400480330d820034002909f0f9614e42b38133009611fc42689e9196e038c492808b071e2e8c0e48d470d35012e0068005213e14e400d800f088a00840fc8695008a1bd45088009026610ac01985670076012c3608307005e20248cb88b1120a1134200806700a625fc867926724a60d9c05982d30d2206f410d4053801e006c34a8539085600cc2b3805280cf003c010800d000a006c22281f90d2a011437a8307022d01560068005213e006c59f404580360034002909f167e003c022800d000a427c4cd8009060e30fc0998c330fce15545fd882b144e0084360801b005e01544bf810724a501560078045085600340028307187e1f9c2aa8c33144e1a5400d80538c1e2afc53f4045801a00141838c3f0089012e01081f90d2a006c002800f088a003405480530de90086010803380361c42010c01b152e00341838005004200cc0228c3b0106006c8c2404580362c82019c01b001a00141838859004f30ec590402181ce0034002909f060e003c01783dd0a72159c2158027144e00841b3837b01c63c7416981c9018214fc307897f008a0024099800f00661ae431a4045801a001484f80ab133500ce513869500360034002909f232e2d2c9338075152d009e0078567001a001484f85390d2a009c0048133196e248407a8051117a130c0068005213e1a540138a8f04d24afa013c00d1866006c02280048043006c0068005213e2cfc404801b001a001484f800f06a632fc43f860f1056465c341897f23c1006e006830700361834037933f001a001468b860d00de1e7c010800d1ae215545ee86b5000a427c30680091a2e04cc183801b001e111463388631b4e01bc01980e3004e16140e486348067003c00680051a2e427c306844518ce218c6d3806f005e0b0c14b4021801a0c1c00d8005001e111463388631b4e01bc68b909f06ae038c010837714e6084c5484021801a001400784451a2e427c1ab80e3060e006c019401d830629c200bc3b30011003e002800f002e14240068de71641005e0078aef001a345c57d400f801a003c00b909f15e5005e0068017060e277a00bc593001a379c29c801706220c4c01f821f001a379c1a58b3e802f003443c87e4801f003400780211bce005c29c850b00a200342c982fd137200744ef847117ea20ac5138de714f2009c2b180150b0a06940d48ce707920b4c06080e1096601e49288dd700d1008601089bd001a003c75b8afa801f00340078e2f10c62bec006873d27e6012a007c00d00aa003c2c9843f0b2600346f380e3244a192c01783dd144e465c53c80cb0fd20092007c0e300aa2a1c0078a6901960b8c285805102b224a447582c903a62bdc006848f15f501560068d990622007457d40459c9601f2019c033163900d648885b4801f157c033400d801e0c3401a8eff001a001201ac017001d0036007800d152a03ac021400f801e142401a808d22ad00d6007832d0069003e01a805500820264006807f001e18345e8855504f60412007c07f008a0264040802f144e021491c897f0c1e015400788f300a22bec25e8b2119fa2d52046c0350616015402086e703ae02ba042c00f11e638a2040c07f006a0154007800d01ea01449e78ae50102002409985cd098e24cc53c817f0ca6158c2bc8aee8103011401a93cf00d2026400680550616003c4208d070fca1ad42aa85a116422d541a980e91a7501fe01a8055008a0264006882b1b4e341c03480c515f61c4435a832f164209247ea404981ea014201ac0550132003c01a80090f0e012407a807f0102021420b8ae0810b0034007809900aa00d4004878700fe038c02480f500a2173400281330066021449683fc810320f4639407f8132015403f8787006a002402480f51092003412e825118b9012601a8009001a026402a807f0f0e04cc022800f005e0f74513896f010248e4058815512fe26146948885253a02346688555009213440ff837d0a8210ac5348c87150d012604c804500aa00d4004807f0f0e289c006896f010200bc099923912fe34a44c28885253a02341ee81550eb20124230869b0f8a07241d68bcd1e3a2b2c1e988ad06da35fc14f906720ae473424a85c4811b1ad436f919a80ff00d400487c7161e1424047800d006a02344358099005e00243e3804500aa2c3c04082f7090640442eb807e811f02645aa408d81322d5401a8009001e03d402885cd00aa0314572871115f605fc2bc8c0c80cf158c5344035808a0264033808d0f0e00d2046c02f00ce011402a80990c1a4ee4006896f0e25019e007804511e601440338841144e181402a80990c1a4ee43c3810880cf019c02a80990c1a404460c86f480cf18344798055013200340468c5d0b42019c04a408d8c1a) (q (ReplayFast.packedGroup 6 0x144a03fc07f01da31a45a982cc83e31c7c3bc812f224a002c26c850e83d310d4680899081730c0405c83ca833b2de404282dd013d05d6417819c82d305d40b4402f99f200ba0f3c843077d07962d3864883c3169c2fe40118b4e0042009c5a70025076e2d3849683af169c24941b98b4e1262095c5a70c7d01460958050823f047c028412382460142094c12900a106de2f080508363189402841978c4201420c3c5d900a1061624880508307122c02841798a2e01420bbc51100a105c60b8844082df01ec1da416b90860f6a0b4c61517950596495808082b70bec2a241578f020202093c6e317550196079806481930e1c0934001800203220aac05f1d1500c64288030829b213c118414990a613d205cc5950171051e2c68cee828b16344fc4143a64e020209fca0500d104ce422893a816b02d403941219086080208ed2070101046e5078068822f1714028400980121a9a089c0090c0d042e00486c4821300244ff410780122562082c0092405040e00486c2820300243cb40fb801215ca07cc009257503de0048ea081eb00249a340ed801218c2074c0090f59039600492a081c7002482340e1801220b206fc009229d034e004841c818f00248c740c58012473a059c0091a8502c60049084815f002482440ab80124692054c0091f69029e00489f08147002418b409f80122a6204ec0091681026600489cc812f00245734095801221b2047c0090b4502360048b5e810b002455a4083801221a2040c00916d501fe004886e80fb002457e407580122c8a037c00914f501b60048b5680d300245a6406780121be202ac0090de500a600480291d6a1cbc421876910023f2c79a84af0e29012e23c85b2808b002485b8ab506522b9a014c769008a213c4ba8045109e1da43968029227613dc38a80f509fa2312022c7690e5a011467c850e808b019c3b4804510a22082022c7690e5a1c5407a802900da28dc34883f700d21b8476386e30d6a012c0338055008a0a8c028913b175a20ac46e895d003e1efc0ee406d8ed21cb438a80f5005201a43708ec700960114371805505460a2439c923308de1efc07640698e5a01a2025c7690e5a1c5401480f500961b84034c68d071a3b6a025c7690e5a1c540148ec704fe1da439687151d8e019c02280290dc6010c025909110a2015c91983931e0a462c3dc8a3704860f4434880e5021647c4299810280971b8c3b4872d0e2a01140258ec700aa00a489d8843000a1efc0b18b9f0e7228da033c0450ed21cb438a802901ea136c19f83f7269101163968769008a1da4033882927b21cb438a8029146e1a3434886e10a1247c2033c7690c7a18ec42a40558c721da439687151d8e01543c3800915fa2d0423c8b2313fe012c5ab8cbf064e014a02ac0290e5a1da442180a72275014e00480f500a227fc5b58e250b5d012e88a86cb030d011667c899080531cb44694027a34600ca00dc01b0043002475a401b8732008416c801b1b62127c65982871b92063434883f90145006e1cc802105b2006c0d4828706561c1200dc02700361efc019402787320ce409f802105b21d3c013804500962d4c0148908809700848278990808b06641cc82d9008a012c147833f21a901161cc833905b203d40d2804502d200a4346404b83e21dbc88a86cb21aa137c6db906c804f0e6417982d280430e6407a802103ca0cc2010c021073203d4013828b21aa012c6a480528097002407a83990042009c14584cf050e012c19988e121aa21bc314800900aa4be4286916880ab01dc1cb404b81ea0e6401080270516435402580538a9e0cfa025c021013e06642868488804f1c14122805b02c900861cc80f5004e08ec0104027a2860112010c009003600840cc8e068043002407a802121aa254c01380df00161dd4218886e806700245b24027873203d425c806d0036008486a8953004e03043df800901ea014459189ff168204c429e4027801215544f88b73234a0bec07b83f101a61e64437402181ea0e6425c806d02da2d4c013401b873203d400d803321aa0084022823b03522d4c16c806d004f0bd407040218732012c16c82470732012c16c801b01ea00841438331027e004c05140218732012c1698033099e435400d800b082a137c26a8053066204fc1ec8021222a1d3c01340538066435420a801b0016135426f83990096133c6e48027222a2d9a025c39901ea095c07a839900f608fc143806d0066435417a8f6e8067006c1cc80330096014c649870480a703d40b2805b027e25ec24f404b87320b646938ce88067006c1cc80f500660116198845d067100ce00d828b1add006e1cc80f500f201dc00d816d047e435488d818d16ce1e543cc868c80370e6416c801b21aa36dc0b4900a80370e6416c807700f2006c11b8c75034a06a43c5833902d204740148bba803738b403c801507320b6403b878b003607c2017c71702421c52013c00905a60b640f88daf2002083c3db886e8043002441183fb105100764278678803700245b5801784324642007c00915ce22d4002400d80122c8c7878d1880131f2c006800500360084013800908fe3efc1b58222801300cc071800d000a009c7258009005e008407d8787002e006c84f800f07ba20241bd9197102225fc307801d008a00cc071801b001a00140138e4b213e20248cb8017005e) (ReplayFast.packedGroup 6 0x25c041807d00d612041a08019010a0da4036809f033a03d436081d311c62ea445d86fe80d701b404b807d010a006404f819d0d82074c0cc806d010a11fc072800917510106019871f01da01040418027010a01ac216806e80d705946ad807d00da27a40b5404181da020c013808d0e3e104c4a280810e521c9c02090c50a66104c03e91ef0b2201bc2bf80750a5e14cc2aa8413010a0264343806b05520a9c04f806105c600ec09a818f029e21dc45f80e908fe06ac4f4806c81d304d4343808501960ebc32581270cb6054408f8181073501ae065855510ce37643da87bd1b0e198433883e707d603a41c2829105b611fc240800b0ad6059c47484d7022d01060768413004e020c38f81af008211fc0358867054e0a848208061082a063c33b406b90ce26b40a480e9001626541f388270cca48ca020c413038201b4433807d010a02344048009024e010404f86c103a639944a68ba311d6260434681e703e20184135806b0a6a47ba035c86703da06240c8806f05c601ac240823301e2002c3cd92850ce507c60c785eb03db0f9c33b83671949079e43382a70f5e4104708818f0cf9010643382610dc60aa446380410f220a3c10e41279012104c433868703ce0aa446381270f220a446dc41e78d0e06b4404806d0826102c4338085011a027c36081d31cca253446a81e70f6a1e4414883e7031e15d20f3c293054e081403082db01b5070620586cb1d0607042f585748383196c0c4807710ce19dc33e8e8d19ca1e8415490e111b21ac20d7d28701d906ae365894681db009c38f80ec8107009c38f808301db03dc7a780328107009c05c8032804f009c019405384da4e5489c40358092027403a8053064e3be2013c02700da020c23f8049006a01a404e871f000a449c04085cd0f0e01d4084809d07fa24b43078ef91a9e01f2069c2bb057e070c0514039807203b2013c03500d2020c23f871f004e00cc017ccff0d963a0c0cf876f0d1606f489481ef222a00bc1ea87b708a639a2041c005006a01a404e871f0106034c040803301fe00246a7807d02ca01b444786c102d700b404f40ff982e3a0a073c1d3132d034e06980830e3e0d6c402404d809a25f43c4404d8c0a000c3ac88bd129e0ff476c870b0952093402640d3810600d4034808d101225241ae80e700da03fc4158c7701a503fe04e81b70c0a171c15b8da281cf0c8c01940d180fa027404c807501563b9c27589108107020c0408035183201a2041c7ef006600d4034871f01ce01bc6a7807d10121fac041809d0396034404f806d00121b040b540e781ce03fa0b5c88f02cb142403a40d187e233fc06840ff812e02740bf811301fe194c49988bd07fa058207fc80919a5039e07380fe81a33a0c52f86cb038a0342026c04d0b3d04563788070822313ec1e240ff8a12029a079c33726320632062c077031a032201ac67f018a19fc07b803301ba311406e803502c100de046806d001218249d84035822619fc07b80dd01e6027438f8035006e044423f8605012e0dcc40a897d117a0ff407f8480822300dc33f80f701ba00d4240809d01e611fc089871f022203fc0468605101a25f445e847d0b5d044601b80dd0cfe03dc01a8481013a03cc23f86050226025c04687250e46026438f80ff022a05f408883750c9a245c0b28cab094d059604e850908fe01d42af84ed21a5044604e847f0c0a044c08841158e3e03fc3028097013221dc445837502230adc40a40ff8b8e34e201bc0dd013a03cc23f8605011a1c9439186fd01fe00dc2da809d0c0a044c45e8b82806f1bf423f87610ebe02743028113012e02641ba88c1103a173c0be85b3117a24cc4be84a70caa00dc2228509015503fe04686fd01e619fc07b80dd006a120408780ff06ce317a07fc09d08fe1814089871f102225f445e8bd51a7100d604e80f308fe025c0b5800301e611fc04b836f013a18140898099011a1c8c3928111102a25fc4a788bd117619fc07b80330e3e1c2c2d7822d045e171c2e780350b6a201443b83ed022a0c74445816509823cd403e81b901fd044645e86050ebe1d8437e81110b9e21dc44581150b6904463af87610dfa16cc08a8111138905ae4be83de82cb1c8c3928877063e0c84380822d045e0454488888b080610841f940f38cfe00cc07b884301e642d406e40f38cfe031203fc101088e06ba017c783005e4452031c84f195900be26f84d321fa03ca013c71f004e00bc1c781bb073e018c03f812f9ffa3064907403983761e0c01c407f8e3e0e3c0dd839f0066018e0f3884302d6246c155402f81da009c017871f000a143c0f582d1241204e481588051a720ac485281aa804f00bc38f802700c6311c412882301da46e490486a50835018e0dd8783195e137c03f402780c6206c0dd838f0e3e008403f84d3004e03ce67f86cb272a0702050c58501420b5203fc07f0d65018e03180ed81e63c6c81590ff0015018e017806300ff07ac287406582ca29f2031c01b0e3e00149048073105240ac3b791b90a0a06f434890a5213900be38f80290ef21c5c01781ed04de0e7c70b823d21ba0cfc422807323d500be38f812f0ef200a40f88063099e0e640178c5f00fd018e3bc8717025e00a40248c7d00fe01941ff80ed0376288c0eb8063241103b63bc8717025e136c873848709b240ec8e3807300b6)))) (q (q (ReplayFast.packedGroup 6 0x25c07c912708fe026419d8351090214241b78c7f274e01d204cc0cf183201a4222912708fe027404b806f02fe02340128099100a1d1c64e8745026a02f415f82bb05e6027c0e3901f002a142403a8109014e03942408fcd0bb61ea406840e59dbe25fc4c089830c1e095449b84a50cae131423940d1872a0cdc7f3812306ce076c0958ba10919033e893847f013a025c03780f9019e0cec1a8848118fe23d460083df02c1033e60c8805193a02f4043c10700970fe47c24025804a00ca01ec2bb036a028a012c03d041a1bec042809701f2216c893872f013a11fc072811f017600942e381b7129217cc3fd8087202a181404f897f12fa239445e804b090203d43b3905104b202ca025c23902aa178c087804b0e31009605d809d010a34e48e388050a12120409e833b00ea0424670802512fe25f44c18985019e239430788bb126e22141628d65063e0eec1dc81a102fa092c0688152823f449c23f803d10b6027404b806f010a22340b24047812e0da404c806f1e4a15fc2c6807500fa337c4718003074e22ec4a787090846011c190403d807a048423f403d8066314c0428097013a00f42e381b7202a181415b403d812e021404e850900ea220c4bf8941111a01bc05d800b183201a4856811f193a1e8c3fc87950296165401e807319d614dc04f81ad034a100434086ad0d7601b20a5c07500d201f401b807301b20694844411f811a025c042809d0a1201d4441897d117625fc30788e5111a01bc05d810906e2026407c8d39238e2014240849b027a0cec63c807d0156359418f8ee7034208ac488816081ff0dbc45340f981f20b6c08f80ff1832003c17587c1152104f62068a1c824f02f464e40ff85b603e404b80ff01fa049a092cc53020903f65cf80fd00e503fe07c8c1905b603fc060813d173e220413281250293293c16a414180c202f415d413d85b603e404b812780de0ba408f809e81ff025c07c80ff024a027c174806f173e02ec440859504ca3cd44a481b2824b0b6c08f80f881ff03fc090d1270065047e284807301d6077c2c240ff81fe059208bc361037d03fe23f809701f20b6c29c8161022e03fc05541178a7212cc453836706de12041a8835906663f9c15d82b906da04f480f814b21ea179400440ff98a600ca07cc04501d603c207bc3bd01f103c60ce8b7b012d03760f58584812312bc0ed4083a14e01c202dc1830e350146091805b1c12014202dc1850e29002e00580328083340c4c8401d909e01e403d84f70eea00743dc87b303261b8c02d82aa804f0ba401d86c1085615647ea894b129a34a430a861117d6235441d822d1dca0a540e8827c8047209458687750375002e01180270e3e2f5c07b871f0016008c013804101ae03745eb8081012211fc004806d08f61a3437086e300fa027c041850902c203b603a8f711a56156206ec82b0ffe02a206bc84f136643cc0dd8c108123009c020809101ee001436580b9039d0246013871f0bee3d3c06e4023804e12d4013802309ee002c020871f01ee035c03d87710d9637bc3db80910555035e06b800b015203dc23f8041004e01b400480f1000a061c2f585e718da03b2078c0f7004e03be05c800481db01f403a8f710c2625fc3078cb7088e040206bc027004613dc03d800b00821c7c024884f024210543ba80f7195a1ee43d981250d961b8c2bd805f01ae097c28486f10882076c27240238016009c38f80230cbe197400281870bd2410407b80b900fa142407780ed053a1052076c0750c02079405480ec81df1b2c8d88e8281db11fc046806d0012154c6d187b312fe1ad477940d780be016c0f0402380460012066c3b70d21008e0058041004e1c7c0c385e90bd6179c82080f718da02e4011844700ea01f408080cd08fe02a4309880d12fe183c67e806d038a3a0a066c84f03762092011c757019a002423f81bb004503366ad91d12229008e4278826801717dc06e8027001617a407b80410bd6179c0f1400b8bee0374011802700821c7c07f800b0716440c1e383d109ee068c8e180f709ba0334078400b804e17dc06e871f1e9e17dc06e850901ae009c07f818910ce0104076800b05420bc41f140ed81ae1c7c01380f701fe062407685f701ba008c4338efd008201ec17891a701de3fbc1db81bd032a0b5a07fc023004e010438f814101ee035c433867909ee440c27e83e7054203c206bc5f70e3e03741ad90c508ae03da011c02710ce1c7c0118bc701ed008e013896d004e01040a6808101fe1ad4365806d08fe1804046802303921fb46b640238082020407f86b50dc21b2c03686e30086008c1c5846a8047023403e8601004e219c020871f082a189c23f807500464a9406e80d7001613dc0cb84e31e0a0ad482085551bba040206bc1b1056a155408082fb01ad03fe020871f004e219c08f80ff022e002c15082670f79047e27b84e30f65045e046806d10ce01e403b862f036218ac2a9847f00ea231c092809f00fa1b0415a815b020103fe32d889902da309a078c0f101fe440a078c0f1001603fe27b89e703c503c6433818918c503b6365865a81d30a8414587b881071f1c06e406b832e19d2011c033004e219c011808d01321c7c3ab80090d96196c3da87b302a20a9c27e88c100c204d45014041800a1c7c076803301fe023438f802701da01040198f4f0102) (q (ReplayFast.packedGroup 6 0xc141eb412d85f2106436781e8825318741bf8810824f1fc444c8820824b05c42de81ba82472d4c87e41218f8602d208fc0d10702020a07cc0a1010e020c07b8f9a806b037c05080f91b46031a007c00f006901960078064823b003c5b8411b801e050a00dc00f0035005e00780168233003c0ee410f801e4ba2086c00f02ad02b600780ac8217003c3874107801e0472082c00f0909040e007816281fb003c9ab40e3801e038a07cc00f22e903de007914c81c3003c07040df801e037a075c00f1d9d039600791f681ab003c92040d1801e48f2058c00f016102be00780ae8153003c05440cf801e3eb2064c00f13a1031e0078b60818b003c55b4081801e0202061c00f15d102de0078a7c816b003c58940a1801e2d6204cc00f168502560078b6e810f003c57f4083801e2c9203cc00f153501ae0078ad080cf063c0334069801e2d9a012c1231b9a0092010c00f0041019e1a4806680bb1b0415a400f800a0174622800e80cf0e141f3405d825e00ca028c305031602dc086400f801e0012025c4ad03ad011e31684150376439201ec2f3145500de36880c2804b0144094876c801f003c07b803d006e03f40128067200500f600780f70bd220ac106803d020a400c98480c500d500f60078c5301ed00de508800f01ee17a4415820d01f20094024912720060d7c01b85ed2612046419d8c290e3e12dc24d81fb1ffa011c0464025801e049407b400f804a3064096800e806f012c2f6400f801e03e4012803d1e6a17c460c805d018a4a6403480ab00f200dc4ae801f18020bd41a8816101a20d9c0418127010e2c9c76f8ac0810f056406082d281072d141b78ac4806f00dc0394079807a0d4421b8f350be201740628025253201a40558c1901f2058406380b512fe2f943eb80eb089101a601e8f350be2009402e9299018a02ec60c8351067603e42c880eb02c2012c039908d17ae010c0348b9f05ea069408682d116d205cc1b388fd010d01a65b48347020d0176090805c80cf3cd42f88363108a17b409984b70a123c947a586790c5a18bc0dd8ce92411017602e803d0a1230641a8833b004a03e400787c1018e29cc59c8b1b019e2b1a01bc0370fae07ac35a8be280bb017401e8f350be2019c284840d0b1a01ac03985370a1a314c39d82b3014207ac0d483e880bb3064012812d1832009402e8079007a0d4421b8c19004a216c0b08509211a031c034838080f3009460c807900bb142402e4079807a01ac033cc5300cd01ae79a85f106c610342c684f900e6058479280150ff212fc0dc84db00f2064c0a340678a1200f460c8351004a03e40b081010206026201ec139023e00f202ac4d9084d00f60908139007a019c67580bb019228441e6901f1102009407c806b253201cc1518161034a46342e885db263602d4356897f20ea35aa01ec139004a4a640338055019205840358a11004a03e440280830bb64c6c3a3803d057e0aec1798a4f0d5a025418a918d0f822574093866d1ba900f6039803d211101ae03580c98bd2163460c80730a6e424c2068c5319f5025683a87d70f82046a02ac509027202f402a808381aa01ae04a880280bb1f040638a7303b22c6a02ac02501f201cc02a8161183204fc02e8c530106042c04c405d8bd2019c2c68161017a009407c813f00d601844028c53097612dc02e406b84ee01540b08b69010e01a64bf88e5021d015603385e90b1a01cc05e802501f234e47d88c19027e0394034803f02161f5c4ae801f00d61d4425d84b7028a423423b841f00aa14fc21980c125c631d2035c2350cc603241ca923b002213cc03540e581f200942f48d39183204fc7d880670b1a01cc05e813d0ea212ec25b816100bb4234072805c827f1f0409f405d8fae1ad455980c7001e11b41b8805c81cb257460080e516d104f611a8663019200440b0412b873a004a033c13900cd049e3018605164d019e033811f9d9a2014397811e80cf019c090d1271832047e7fe802481331f5c4ae8c0116d2021e08f8ae480cf14244028c19100602644408067010e049c04a406798a62da46298ae50132058401280f91102040460c8c5302061f5c4ae8c01124e047c0348067211a073c9188f70823f2c843099254822f12c40ed410782061f5c4ae8c0101ca2c8204cc0990a12003c01280f9100a314c60c804b020e2da2025c0bb0b22012c29b4107820604043eb895d1722041a087c44f1599041e5908a7917a62aca072c6131df503464ae8c01231a02d66158381163102665088025231a142450888051006025464e80bd010e1e8c0128073211203ac0d2844917c61f0420240379eb21f5a012c0f9012e009401b809906760d4405a81211e6a08343fd80c500de142403a840d06a212043fc8361067611fc067809d10b6163403985371ce60acc0508a3b03d60fa2067c36f248e323a062c0bb027902d609080b5090211fc1b7809d0a1201d408480ab191e25fc4c2860f110a31fc0378b9f05ea01cc29e81a521b1026601b8099016b216c0194099824200dc10680950e5e02d44024037827200dc0194083836a4a22034d00305e6045c94481b50576020c96b80c50026058201bcc53004a02645cf80bb06b20bd44408c190a12099479a8075027a01f4055803300d2120404e8025012e449c23f803702c203fc06090f502910266019806f013a) (ReplayFast.packedGroup 6 0x58402b80c503a60164082861300a5016605080011b1e01e406281d3068a008c10b81f31a9e3d4c03281ad022a0afa02bc0db0041007e00f834505e20e0c7f88fef234e001c65a8873037a438c92f824507c20cd40ae801280ab008c00086cb0032297c9ca80a31fbe050200ac0230002142400a873713223f7c0448f53059e3682003c05f000d00660e186e300320a643a7804b817a47fa00ac1771322119400a90a100963f8a028c373011d00be0008509004601cc12081eb01ba015499182b10729008e017802280871de401cccf900e500be000803903321efc0008021008600e4014801b0f0e0144050819f0d96153401788d90e820a348ff4051807201243df87870106026430182a30002008402180790052006c06286bf03a618d402780868073000401087bf0072011c0904039834e1efc04a8021007202a40508051010e1e1c041810f0aca0014246844702150146010804f803a0012023c0bb14be05ea021c309226d00960bc80250482290c7ef873100b500e600082110009009e0458e1f03c61d3c52f8413019900060008022802f01e417780b68003000401380170f7e030c17080c4802f009c00080170f7e030c1758078804f00043df8027016e0bbc1738079002e0312013c7bf0002009c06282e5008e01e2013c00511024314010874108ad00063df800100d1007e1818a2a800300e4000801f10561dbc0218027022600843658126804f00840cf804f03d6009a021c3f5004100e600f80a901c200040568020803f1efc03487bf007202440218049000200843b7819f0d96072400f8027019e23a444e8119009b213c09340278d960144027840900b206f43a787411069007e3b791150d96020c0438565009200f40138f4700f235044ae801f0232213c092806280731efc03480010f7e010c010804d0072021c0cf86cb039226ec02b806b00f235044ae8b91019e013c07e8c6b024501ae7d7899080af15c428480b4809b000402187bf120201a2021c7bf008601a2020c0950082020c03f86130fae2574600801f1a8a2042020c03d00f2021c04a804d21f201044bf8be51a82044409680fa80830d9c4078757008101361788c2708d6247406081c9021a335403240438f7e025400080210d96024404381a7017e031406a8043000a1efc061806b0a12020c08f856501fe032c4bf80b717ca072c6a080788087021c028807900861b2409086cb272a297c02b806112ba01343eb40bf8002073c00240ad80620012048c02107ea0002047c761101d015e60083812119013e02886cb10a2067c013804e80a31b2c1f7404f83de01dc0b783910d5101362aa805101f500c652f90c50d9600ae9ca8061017a10ea013c76f00ad000600080238f7e01a200ec4110176165429b8073064a013c6884001809a1efc035802b0062008c03c808f004203bc0028107016e021c01d857d01421afc32580c30052031c02485090106043c01387570eba1d6c0008905094605a449489a88003012404180a1021e02dc043857d0d7e00a45e1801f0d3a03ac6ae81c9039a1804060800105b20fb40dd844109ee139404881170039023e3df802300560084138808f0f0e040a047c4470009008e01887bf0056030c050804d078202dc0108023018a04740778087000a1424228808280631efc0188079013200ac08980a1009a012405680870aee35044ae801f1df2023a056c271004100c63df8099005601341e0811b00421b8c05b80c300d601240fb80c5000a142428a808280571efc050804d005605340628031016e011c03c802101de021c4f4808f800a014e2848082808f00b40104031885a0012015c7bf014201340238087004200b403c808f016e00c4062802b000900c604c857701421af4024808b00620724029408f825e0012029cb630105011e04c80a10092156c05b8021005a01e402380c5000a142405f8082808f00b4018808f00a5008e4278047004501363df80690f7e025406f80d100d602840548021015a00140268087019203dc083c509020503de01080df0f7e02840568005015201ac04a80d1009a021c06486bd0992072c07b80b725e2343a064c219020e01e2026c0050142032433f86e10172104404c8edb01ee031c026819a820f1afc04a80a9020e328c22380b6820f25746008509023d02b63df80a101be00840028129020e1af435f808700f202e428487630159041e3df8129018a001404a80df01a201ac05080a9004204cc07b80c71a1e1e340cd897f00f21c7c5f281cb03aa041a099c129000a1efc06f8021042e13246a78177020504a600287bf012a037c068806b014202a4010821900f21afc09480c723f209c4284810e8253028410c80790d7e085c0bb8d4f0106021c087807f10fe3504217896512ba111c4858ba3180202dc13c81291075037e3df80df00d1041e0438ca3016d037e00287bf004200b403c80a101be142405c842d01b6020c04380b713d2031206fc7bf004200b403c81a7012a01ac05080df0132181408380c50f6234b46fa41078f7e02540d380990c0a037c0508021005a01e435f8509020e023c3eb8cbb01d5044606f88ff0131036e1788e1f0e9e115c0f1408f85e2387c1e540538dc2014c047803f0222014c01f86e105e243140f180db080e11dc51981330d15014e17886e100a504ce3d5815e825f))) (q (q (ReplayFast.packedGroup 5 0x400a81a7004211fc036802d0a12004c04f8075011a05d404e80b9025e01f400bc10100b900560008481034e008423f806d00121cb42648d4f013e01f4009809701520dbc284807508560e04246897f0202239422380f480270004010806d0a1201d4000872d1a9e01f4264809f025e036c03789e90109002e046800b03350046000872d0992353c04f855900f9001e04080018f7e01a401080050f7e0044003800107e2006404386c900f10046010800700021efc05086bf00d201e400c8120800f001401187bf016e00540108001000e0fc4284908d00e600440438037037a006c03c80c50196004c02a80a301c6029415e4013802a00840008007211a008c3df80b70022006c06280cb0a1201cc1f8803700f2021c1a2889b0872344405780a4802301cc0de80430e6e012c7a24007800a1efc03487bf00a600840008011002600640038fdf08261efc05080150036031403c81d3004600fc05b8569019627a479f8087083e1b844f640138f7e0054014806880231efc0088068800f000401080150036008c05180070092034c05980bd037a004c079812b0135004e02483310666091404d807700250046000801507123e0c61683450042008c01483ab10a200449c88d11057e30f44bd818d104e01ec15092a9067e1994033874f2465004600a8851005200041c48f83185a01240108023002e04ec0ae8d9b0e9e0044009839101d209140388c3c802f0d141f392a9054e063415f80bd1c21005600287bf0042005400b801f00aa01a200fc7bf004200540348001068a1b2c52f802a802f1efc034801f01521efc00a802f018e008c010803d002e03ec3eb895d180200040b080950186014430b88a112ce32544b28c4f07e2021c05b8079007614743658a5f272a3f7c0308135017a024c15f81ad0a12082c04183b10701007e3df8023002a008401e8017005e00040b083f1012a01041788383003e02c452f83e4802b1efc034805701521efc06180a1012a008401180010032005406280a3006a0284000801900f203140e98023042e07cc6a78f5300ca06b408a82bc802b009401187bf016e015c06182ed0152028404a8021002a031c02c80b9010e15f415a805280b31efc04a8023023602643eb8c030f11005601287bf0042015c05480c30142025401180b7042e00546a78083021e01fc83286131cc500d606380e51a5637b2012c0010042015c05487bf0186025401180b7004a1424041906512ca25745d18c0101f202e401a40578f7e028404a8023016e00840008d8f00f2015c05880e101b602e428480c5010e27a404140578f7e01a43df80210002363c03c80a1012a) (ReplayFast.packedGroup 4 0x1dbc88a841f0a120004003809d00ea042405581310a75003e00080070012027404b847f001602140b090150c0a04da005c00300421b2c1f881ce8013000c01880208007001400080210f0e01d40058003012e01b405c807d001e0214004806f008a27a4228809f06d20042004c001001e0214036878700ea002c01080b900fa10ac0018097001206640e5848108b6027a008c0190901003e00580d70011002e00080070006025c004804900da027408985cd00421e1c03a8109098e24844998ef900fa013c0008109013a01bc0538d30800700040368021005a027c0018009029a02140058075000a000409780b900de27a403e4003800a0004004800b00220084016809f00da004c04280070002042403a8049013a173400183fd001e24b403e88e5003a039c037401385e2009a008c33f26a1002e1d58009800a001c000800b034e008423f806d0032027c00880a9002600240ba809d017201f428480ec8027000400880a90016008400c809f034e11fc036872d1a9e01f4360850900ea184c009875723bd004e39680388023001c000800b0042006404f81a708fe01b41088013011a00240ba809d0172142403e801700e9002e00280010902008423f806d002a006c04b80a91abe25fc694800b00220592005c00108fe0dbc005401b800e)) (q (ReplayFast.packedGroup 1 0xc365850900ea0584004809707e201f423f80a90c26002c04285f512fe2394307800d00de072c02380f101b2112c2404007800600841f8800f0092) (ReplayFast.packedGroup 0 0x180010065000e002800300421b2c00380090ede0132004c0010042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  intro h56 h58 h90 h105 h123 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3206 u122 122) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z970,Z3964,Z970,Z970⟩,Z1693,Z2382⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3335,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1142 71),Z4033,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1875 u5 5),(R Z2564 u49 49)⟩,⟨⟨Z570,Z3625,Z570,Z570⟩,⟨Z1411,Z4112,Z1411,Z1411⟩,Z2059,Z2710⟩,⟨⟨Z763,Z3884,Z763,Z763⟩,Z1553,Z2252,Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3258 u123 123) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1002,Z3981,Z1002,Z1002⟩,Z1747,Z2410⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3412,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨Z1198,Z4064,Z1198,Z1198⟩,(R u6 Z1914 6),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z612,Z3718,Z612,Z612⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4128 u56 56),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R Z2139 u41 41),Z2758⟩,⟨⟨(R u1 Z804 1),Z3910,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1579,Z2271,Z2895⟩⟩,⟨⟨⟨Z189,Z3291,Z189,Z189⟩,⟨Z1048,Z3999,Z1048,Z1048⟩,Z1796,Z2430⟩,⟨⟨Z474,Z3479,Z474,Z474⟩,⟨(R (R u90 Z1321 90) u122 122),Z4080,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,Z1958,Z2657⟩,⟨⟨(R u70 Z668 70),Z3778,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1485,Z4144,Z1485,Z1485⟩,(R Z2195 u59 59),Z2791⟩,⟨⟨Z884,Z3926,Z884,Z884⟩,Z1613,(R u105 Z2315 105),(R u58 (R u57 Z2948 57) 58)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3307,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1097 70),Z4015,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1836,Z2466⟩,⟨⟨Z522,Z3572,Z522,Z522⟩,⟨Z1382,Z4096,Z1382,Z1382⟩,(R u71 Z2003 71),Z2685⟩,⟨⟨(R u71 Z720 71),Z3860,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u90 Z1525 90),Z4160,(R u90 Z1525 90),(R u90 Z1525 90)⟩,Z2229,Z2821⟩,⟨⟨Z928,Z3945,Z928,Z928⟩,Z1634,Z2361,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,Z3968,Z976,Z976⟩,Z1725,Z2387⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3372,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1150 71),Z4037,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1884,Z2586⟩,⟨⟨Z577,Z3654,Z577,Z577⟩,⟨(R u90 Z1415 90),Z4116,(R u90 Z1415 90),(R u90 Z1415 90)⟩,(R u121 (R u105 Z2093 105) 121),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z775,Z3896,Z775,Z775⟩,Z1564,Z2257,Z2854⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3263 u123 123) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1011,Z3987,Z1011,Z1011⟩,Z1752,Z2414⟩,⟨⟨(R Z442 u26 26),Z3432,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨Z1207,Z4068,Z1207,Z1207⟩,(R u6 Z1925 6),Z2639⟩,⟨⟨Z622,Z3724,Z622,Z622⟩,⟨Z1457,Z4132,Z1457,Z1457⟩,(R u105 Z2148 105),Z2762⟩,⟨⟨(R u65 Z830 65),Z3914,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1584,Z2280,Z2899⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3295,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1057,Z4003,Z1057,Z1057⟩,Z1801,Z2434⟩,⟨⟨Z481,Z3505,Z481,Z481⟩,⟨(R (R Z1346 u25 25) u59 59),Z4084,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u7 Z1968 7),Z2667⟩,⟨⟨(R u70 Z676 70),Z3789,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1510,Z4148,Z1510,Z1510⟩,(R u105 Z2200 105),Z2796⟩,⟨⟨Z898,(R Z3931 u56 56),Z898,Z898⟩,Z1617,Z2330,(R u58 (R u57 Z2954 57) 58)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3313,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1103 70),Z4020,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1841,Z2472⟩,⟨⟨Z528,Z3578,Z528,Z528⟩,⟨Z1392,Z4100,Z1392,Z1392⟩,Z2016,Z2689⟩,⟨⟨(R u71 Z727 71),Z3864,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1535,(R Z4164 u56 56),Z1535,Z1535⟩,Z2233,Z2834⟩,⟨⟨Z937,Z3952,Z937,Z937⟩,Z1638,Z2367,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3234 u59 59) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,Z3973,Z986,Z986⟩,Z1733,Z2393⟩,⟨⟨Z368,Z3380,Z368,Z368⟩,⟨(R u71 Z1156 71),Z4041,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1895,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z590,Z3670,Z590,Z590⟩,⟨Z1419,Z4120,Z1419,Z1419⟩,(R u121 (R u105 Z2102 105) 121),Z2736⟩,⟨⟨Z784,Z3900,Z784,Z784⟩,Z1569,Z2262,Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3268,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1027 u5 5),Z3991,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1775,Z2419⟩,⟨⟨(R u90 Z450 90),Z3437,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u90 Z1306 90),Z4072,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R u70 Z1941 70),(R Z2645 u123 123)⟩,⟨⟨(R Z631 u69 69),Z3758,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4136 u56 56),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2156,Z2782⟩,⟨⟨Z849,Z3918,Z849,Z849⟩,Z1595,(R (R Z2299 u41 41) u61 61),Z2905⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3299,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1071 6),(R Z4007 u56 56),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1825,Z2457⟩,⟨⟨Z493,Z3512,Z493,Z493⟩,⟨(R (R Z1370 u89 89) u123 123),Z4088,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1988 71),Z2677⟩,⟨⟨Z686,Z3806,Z686,Z686⟩,⟨(R u90 Z1514 90),Z4152,(R u90 Z1514 90),(R u90 Z1514 90)⟩,Z2214,Z2802⟩,⟨⟨Z905,Z3935,Z905,Z905⟩,Z1621,Z2335,(R u58 Z3065 58)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3317,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1116 7),Z4024,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1848,Z2479⟩,⟨⟨Z552,Z3596,Z552,Z552⟩,⟨(R u90 Z1402 90),Z4104,(R u90 Z1402 90),(R u90 Z1402 90)⟩,Z2040,Z2693⟩,⟨⟨Z735,Z3874,Z735,Z735⟩,Z1541,Z2237,Z2838⟩,⟨⟨Z947,Z3956,Z947,Z947⟩,(R u1 Z1653 1),Z2372,(R u58 Z3176 58)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3245,Z35,Z35⟩,⟨Z998,Z3977,Z998,Z998⟩,Z1743,Z2398⟩,⟨⟨(R u65 Z396 65),Z3388,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1186 u56 56),Z4045,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R Z1904 u69 69),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R Z602 u5 5),Z3707,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1428,Z4124,Z1428,Z1428⟩,(R u121 (R u105 Z2109 105) 121),(R Z2750 u125 125)⟩,⟨⟨Z790,Z3904,Z790,Z790⟩,Z1573,Z2266,Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3276,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1039,Z3995,Z1039,Z1039⟩,Z1786,Z2424⟩,⟨⟨Z460,Z3446,Z460,Z460⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z4076,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,(R u70 Z1949 70),Z2650⟩,⟨⟨(R u6 Z642 6),Z3763,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4140,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2170,Z2786⟩,⟨⟨(R u90 Z876 90),Z3922,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1609,Z2306,Z2909⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3303,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1089 70),Z4011,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1830,Z2461⟩,⟨⟨Z510,Z3531,Z510,Z510⟩,⟨(R (R Z1374 u89 89) u123 123),Z4092,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1997 71),Z2681⟩,⟨⟨(R u7 Z704 7),Z3830,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u90 Z1519 90),Z4156,(R u90 Z1519 90),(R u90 Z1519 90)⟩,Z2225,Z2817⟩,⟨⟨Z916,Z3940,Z916,Z916⟩,Z1626,Z2356,Z3095⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3321,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1129 7),(R Z4028 u56 56),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1852,Z2485⟩,⟨⟨Z562,Z3616,Z562,Z562⟩,⟨Z1406,Z4108,Z1406,Z1406⟩,Z2048,Z2699⟩,⟨⟨Z749,Z3880,Z749,Z749⟩,Z1546,Z2241,Z2843⟩,⟨⟨Z951,Z3960,Z951,Z951⟩,(R u105 (R u65 Z1675 65) 105),Z2378,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3207 u122 122) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z972,Z3965,Z972,Z972⟩,Z1696,Z2383⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3337,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1144 71),Z4034,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1878 u5 5),Z2579⟩,⟨⟨Z574,Z3632,Z574,Z574⟩,⟨(R u90 Z1412 90),Z4113,(R u90 Z1412 90),(R u90 Z1412 90)⟩,Z2060,Z2716⟩,⟨⟨Z766,Z3885,Z766,Z766⟩,Z1561,Z2253,Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3259 u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1003,Z3982,Z1003,Z1003⟩,Z1748,Z2411⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3413,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1200,Z4065,Z1200,Z1200⟩,(R u6 Z1918 6),Z2626⟩,⟨⟨Z616,Z3719,Z616,Z616⟩,⟨(R (R Z1453 u25 25) u61 61),Z4129,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R u105 Z2144 105),Z2759⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3911,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1581,Z2272,Z2896⟩⟩,⟨⟨⟨Z190,Z3292,Z190,Z190⟩,⟨(R Z1051 u69 69),Z4000,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1798,Z2431⟩,⟨⟨Z477,Z3486,Z477,Z477⟩,⟨Z1322,Z4081,Z1322,Z1322⟩,(R u7 Z1962 7),Z2661⟩,⟨⟨(R u70 Z670 70),Z3784,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1496,Z4145,Z1496,Z1496⟩,(R (R Z2196 u41 41) u59 59),Z2792⟩,⟨⟨(R u90 Z886 90),Z3927,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1614,(R u105 Z2320 105),(R u58 (R u57 Z2949 57) 58)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3308,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1099 70),Z4017,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1837,Z2468⟩,⟨⟨Z524,Z3574,Z524,Z524⟩,⟨Z1383,Z4097,Z1383,Z1383⟩,(R u71 Z2004 71),Z2686⟩,⟨⟨(R u71 Z721 71),Z3861,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u90 Z1526 90),Z4161,(R u90 Z1526 90),(R u90 Z1526 90)⟩,Z2230,Z2823⟩,⟨⟨Z929,Z3946,Z929,Z929⟩,Z1635,Z2363,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3220,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z977,Z3969,Z977,Z977⟩,Z1727,Z2388⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3373,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1152 71),Z4038,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1886,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z578,Z3656,Z578,Z578⟩,⟨(R u90 Z1416 90),Z4117,(R u90 Z1416 90),(R u90 Z1416 90)⟩,(R u121 (R u105 Z2096 105) 121),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z777,Z3897,Z777,Z777⟩,Z1565,Z2259,Z2855⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3264,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1013,Z3988,Z1013,Z1013⟩,Z1754,Z2415⟩,⟨⟨(R Z446 u26 26),Z3433,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨Z1210,Z4069,Z1210,Z1210⟩,(R u70 Z1935 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z625,Z3735,Z625,Z625⟩,⟨Z1462,Z4133,Z1462,Z1462⟩,(R u105 Z2150 105),(R Z2779 u56 56)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3915,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1585,Z2285,Z2901⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3296,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1060 6),Z4004,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1803,Z2435⟩,⟨⟨Z484,Z3508,Z484,Z484⟩,⟨(R Z1347 u59 59),Z4085,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1971 7),Z2674⟩,⟨⟨(R u70 Z677 70),Z3791,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1511,(R Z4149 u56 56),Z1511,Z1511⟩,Z2201,Z2797⟩,⟨⟨Z900,(R Z3932 u56 56),Z900,Z900⟩,Z1618,Z2331,Z3052⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3314,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1105,Z4021,Z1105,Z1105⟩,Z1842,Z2473⟩,⟨⟨Z548,Z3579,Z548,Z548⟩,⟨Z1393,Z4101,Z1393,Z1393⟩,Z2022,Z2690⟩,⟨⟨(R u71 Z729 71),Z3866,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1536,Z4165,Z1536,Z1536⟩,Z2234,Z2835⟩,⟨⟨Z939,Z3953,Z939,Z939⟩,Z1639,Z2368,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3235 u61 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z987,Z3974,Z987,Z987⟩,Z1736,Z2394⟩,⟨⟨(R u1 Z370 1),Z3382,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1163,Z4042,Z1163,Z1163⟩,(R Z1900 u69 69),(R Z2593 u122 122)⟩,⟨⟨Z593,Z3689,Z593,Z593⟩,⟨Z1420,Z4121,Z1420,Z1420⟩,(R u121 (R u105 Z2104 105) 121),Z2742⟩,⟨⟨Z786,Z3901,Z786,Z786⟩,Z1570,Z2263,Z2886⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3270,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,Z3992,Z1032,Z1032⟩,Z1778,Z2420⟩,⟨⟨(R u90 Z453 90),Z3439,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u90 Z1307 90),(R Z4073 u56 56),(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R u70 Z1944 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z632 u69 69),Z3759,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4137,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2158,Z2783⟩,⟨⟨Z858,Z3919,Z858,Z858⟩,Z1602,(R Z2300 u61 61),Z2906⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3300,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1074 6),(R Z4008 u56 56),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1826,Z2458⟩,⟨⟨Z495,Z3514,Z495,Z495⟩,⟨(R (R Z1371 u89 89) u123 123),Z4089,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1991 71),Z2678⟩,⟨⟨(R u7 Z688 7),Z3810,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1516,Z4153,Z1516,Z1516⟩,(R Z2221 u123 123),Z2803⟩,⟨⟨Z907,Z3936,Z907,Z907⟩,Z1623,Z2341,(R u58 Z3066 58)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3318,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1118 7),Z4025,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1849,Z2482⟩,⟨⟨Z553,Z3613,Z553,Z553⟩,⟨(R u90 Z1403 90),Z4105,(R u90 Z1403 90),(R u90 Z1403 90)⟩,Z2042,Z2695⟩,⟨⟨Z739,Z3875,Z739,Z739⟩,Z1543,Z2238,Z2839⟩,⟨⟨Z948,Z3957,Z948,Z948⟩,(R (R Z1661 u41 41) u49 49),Z2374,(R u58 Z3177 58)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3246,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z999,Z3978,Z999,Z999⟩,Z1744,Z2399⟩,⟨⟨(R u65 Z399 65),Z3390,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1187 u56 56),Z4046,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1905,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z607,Z3708,Z607,Z607⟩,⟨Z1431,Z4125,Z1431,Z1431⟩,(R u105 Z2112 105),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z791,Z3905,Z791,Z791⟩,Z1575,Z2268,Z2891⟩⟩,⟨⟨⟨Z161,Z3277,Z161,Z161⟩,⟨Z1041,Z3996,Z1041,Z1041⟩,Z1789,Z2425⟩,⟨⟨(R u90 Z463 90),Z3463,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z4077,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,(R u70 Z1950 70),Z2651⟩,⟨⟨(R u70 Z661 70),Z3764,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1481,Z4141,Z1481,Z1481⟩,(R (R Z2191 u41 41) u59 59),Z2787⟩,⟨⟨Z878,Z3923,Z878,Z878⟩,Z1610,(R u105 Z2307 105),Z2910⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3304,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),Z4012,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1831,Z2462⟩,⟨⟨Z512,Z3539,Z512,Z512⟩,⟨Z1375,Z4093,Z1375,Z1375⟩,(R u71 Z1999 71),Z2682⟩,⟨⟨Z709,Z3854,Z709,Z709⟩,⟨(R u90 Z1520 90),Z4157,(R u90 Z1520 90),(R u90 Z1520 90)⟩,Z2226,Z2818⟩,⟨⟨Z919,Z3942,Z919,Z919⟩,Z1628,Z2357,Z3096⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3328,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1130 7),Z4029,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1860,Z2486⟩,⟨⟨Z565,Z3618,Z565,Z565⟩,⟨Z1407,(R Z4109 u56 56),Z1407,Z1407⟩,Z2049,Z2700⟩,⟨⟨Z752,Z3881,Z752,Z752⟩,Z1547,Z2242,Z2844⟩,⟨⟨Z952,Z3961,Z952,Z952⟩,(R u65 Z1679 65),Z2379,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3209 u122 122) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,Z3966,Z973,Z973⟩,Z1715,Z2385⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3339,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1146 71),Z4035,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1880,Z2580⟩,⟨⟨Z575,Z3652,Z575,Z575⟩,⟨(R u90 Z1413 90),Z4114,(R u90 Z1413 90),(R u90 Z1413 90)⟩,Z2061,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z769,Z3886,Z769,Z769⟩,Z1562,Z2255,Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3260 u123 123) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1004,Z3985,Z1004,Z1004⟩,Z1749,Z2412⟩,⟨⟨Z421,Z3415,Z421,Z421⟩,⟨Z1202,Z4066,Z1202,Z1202⟩,(R u6 Z1920 6),Z2627⟩,⟨⟨Z618,Z3721,Z618,Z618⟩,⟨(R (R Z1454 u25 25) u61 61),Z4130,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R u105 Z2145 105),Z2760⟩,⟨⟨(R u65 Z821 65),Z3912,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1582,Z2274,Z2897⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3293,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1053 u69 69),Z4001,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1799,Z2432⟩,⟨⟨Z478,Z3498,Z478,Z478⟩,⟨(R (R Z1344 u25 25) u59 59),Z4082,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u7 Z1965 7),Z2662⟩,⟨⟨(R u70 Z673 70),Z3786,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u90 Z1508 90),Z4146,(R u90 Z1508 90),(R u90 Z1508 90)⟩,(R u105 Z2197 105),Z2793⟩,⟨⟨(R u90 Z889 90),Z3928,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1615,(R Z2326 u125 125),(R u58 (R u57 Z2951 57) 58)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3309,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1100 70),Z4018,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1839,Z2470⟩,⟨⟨Z526,Z3575,Z526,Z526⟩,⟨Z1384,(R Z4098 u56 56),Z1384,Z1384⟩,Z2005,Z2687⟩,⟨⟨(R u71 Z723 71),Z3862,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1531,(R Z4162 u56 56),Z1531,Z1531⟩,Z2231,Z2824⟩,⟨⟨Z933,Z3949,Z933,Z933⟩,Z1636,Z2365,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3232 u59 59) u61 61),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z981,(R Z3971 u56 56),Z981,Z981⟩,Z1730,Z2389⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3375,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1153 71),Z4039,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1890,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z579,Z3658,Z579,Z579⟩,⟨(R u90 Z1417 90),Z4118,(R u90 Z1417 90),(R u90 Z1417 90)⟩,(R u121 (R u105 Z2098 105) 121),Z2729⟩,⟨⟨Z778,Z3898,Z778,Z778⟩,Z1566,Z2260,Z2856⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3265,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1019,Z3989,Z1019,Z1019⟩,Z1760,Z2416⟩,⟨⟨(R Z447 u26 26),Z3434,(R Z447 u26 26),(R Z447 u26 26)⟩,⟨Z1212,Z4070,Z1212,Z1212⟩,(R u70 Z1938 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3737,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1468,Z4134,Z1468,Z1468⟩,(R u105 Z2152 105),Z2780⟩,⟨⟨Z845,Z3916,Z845,Z845⟩,Z1586,Z2291,Z2902⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3297,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1067 6),Z4005,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1823,Z2455⟩,⟨⟨Z487,Z3509,Z487,Z487⟩,⟨(R (R Z1348 u25 25) u59 59),(R Z4086 u56 56),(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u7 Z1974 7),Z2675⟩,⟨⟨(R u70 Z679 70),Z3792,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u90 Z1512 90),Z4150,(R u90 Z1512 90),(R u90 Z1512 90)⟩,(R u105 Z2207 105),Z2800⟩,⟨⟨Z902,Z3933,Z902,Z902⟩,Z1619,Z2332,(R u58 Z3063 58)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3315,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1110,Z4022,Z1110,Z1110⟩,Z1846,Z2474⟩,⟨⟨Z550,Z3591,Z550,Z550⟩,⟨Z1394,Z4102,Z1394,Z1394⟩,(R Z2034 u56 56),Z2691⟩,⟨⟨(R u71 Z730 71),Z3868,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1537,Z4166,Z1537,Z1537⟩,Z2235,Z2836⟩,⟨⟨Z942,Z3954,Z942,Z942⟩,Z1640,Z2369,(R u58 Z3169 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3236 u59 59),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z990,Z3975,Z990,Z990⟩,Z1741,Z2395⟩,⟨⟨(R u1 Z379 1),Z3384,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1168,Z4043,Z1168,Z1168⟩,(R Z1901 u69 69),Z2594⟩,⟨⟨Z596,Z3690,Z596,Z596⟩,⟨Z1421,Z4122,Z1421,Z1421⟩,(R u121 (R u105 Z2106 105) 121),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z787,Z3902,Z787,Z787⟩,Z1571,Z2264,Z2887⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3271,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1035,Z3993,Z1035,Z1035⟩,Z1780,Z2421⟩,⟨⟨(R u90 Z457 90),Z3443,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨(R u90 Z1309 90),Z4074,(R u90 Z1309 90),(R u90 Z1309 90)⟩,(R u70 Z1946 70),Z2647⟩,⟨⟨Z633,Z3760,Z633,Z633⟩,⟨(R Z1478 u125 125),Z4138,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2161,Z2784⟩,⟨⟨(R u90 Z873 90),Z3920,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1607,(R (R Z2302 u41 41) u61 61),Z2907⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3301,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1079,Z4009,Z1079,Z1079⟩,Z1827,Z2459⟩,⟨⟨Z503,Z3515,Z503,Z503⟩,⟨(R (R Z1372 u89 89) u123 123),Z4090,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1993 71),Z2679⟩,⟨⟨(R u7 Z697 7),Z3817,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1517,(R Z4154 u56 56),Z1517,Z1517⟩,Z2223,Z2805⟩,⟨⟨Z909,Z3937,Z909,Z909⟩,Z1624,Z2343,(R u58 Z3067 58)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3319,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1120 7),Z4026,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1850,Z2483⟩,⟨⟨Z557,Z3614,Z557,Z557⟩,⟨(R u90 Z1404 90),Z4106,(R u90 Z1404 90),(R u90 Z1404 90)⟩,Z2043,Z2696⟩,⟨⟨Z745,Z3876,Z745,Z745⟩,Z1544,Z2239,Z2840⟩,⟨⟨Z949,Z3958,Z949,Z949⟩,(R u65 Z1670 65),Z2376,(R Z3182 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3247,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1000,Z3979,Z1000,Z1000⟩,Z1745,Z2401⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3403,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1193,Z4047,Z1193,Z1193⟩,(R u6 Z1909 6),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z609,Z3710,Z609,Z609⟩,⟨Z1436,Z4126,Z1436,Z1436⟩,Z2117,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z792,Z3906,Z792,Z792⟩,Z1576,Z2269,Z2893⟩⟩,⟨⟨⟨Z187,Z3280,Z187,Z187⟩,⟨Z1043,Z3997,Z1043,Z1043⟩,Z1794,Z2427⟩,⟨⟨(R u90 Z466 90),Z3467,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z4078,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,(R u70 Z1951 70),Z2655⟩,⟨⟨(R u70 Z664 70),Z3775,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1483,Z4142,Z1483,Z1483⟩,(R (R Z2193 u41 41) u59 59),Z2788⟩,⟨⟨(R u90 Z880 90),Z3924,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1611,(R u105 Z2309 105),Z2911⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3305,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1093 70),Z4013,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1833,Z2463⟩,⟨⟨Z516,Z3545,Z516,Z516⟩,⟨Z1380,Z4094,Z1380,Z1380⟩,(R u71 Z2000 71),Z2683⟩,⟨⟨(R u71 Z714 71),Z3858,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1522,(R Z4158 u56 56),Z1522,Z1522⟩,Z2227,Z2819⟩,⟨⟨Z924,Z3943,Z924,Z924⟩,Z1629,Z2358,Z3097⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3331,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1132,Z4030,Z1132,Z1132⟩,Z1866,Z2487⟩,⟨⟨Z566,Z3619,Z566,Z566⟩,⟨Z1408,Z4110,Z1408,Z1408⟩,Z2051,Z2703⟩,⟨⟨Z755,Z3882,Z755,Z755⟩,Z1549,Z2243,Z2845⟩,⟨⟨Z957,Z3962,Z957,Z957⟩,(R u105 (R u65 Z1681 65) 105),Z2380,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3210 u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z975,Z3967,Z975,Z975⟩,Z1722,Z2386⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3341,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1148 71),Z4036,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1881,Z2583⟩,⟨⟨Z576,Z3653,Z576,Z576⟩,⟨(R u90 Z1414 90),Z4115,(R u90 Z1414 90),(R u90 Z1414 90)⟩,Z2062,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z772,Z3895,Z772,Z772⟩,Z1563,Z2256,Z2853⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3262 u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1009,Z3986,Z1009,Z1009⟩,Z1751,Z2413⟩,⟨⟨Z434,Z3424,Z434,Z434⟩,⟨Z1204,Z4067,Z1204,Z1204⟩,(R u6 Z1921 6),Z2630⟩,⟨⟨Z619,Z3722,Z619,Z619⟩,⟨Z1456,Z4131,Z1456,Z1456⟩,(R u105 Z2147 105),Z2761⟩,⟨⟨(R u65 Z824 65),Z3913,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1583,Z2276,Z2898⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3294,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1054 u69 69),Z4002,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1800,Z2433⟩,⟨⟨Z480,Z3501,Z480,Z480⟩,⟨(R (R Z1345 u25 25) u59 59),Z4083,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u7 Z1967 7),Z2663⟩,⟨⟨(R u70 Z674 70),Z3787,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1509,Z4147,Z1509,Z1509⟩,(R u105 Z2198 105),Z2794⟩,⟨⟨Z894,Z3929,Z894,Z894⟩,Z1616,Z2329,(R u58 (R u57 Z2952 57) 58)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3310,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1102 70),Z4019,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1840,Z2471⟩,⟨⟨Z527,Z3577,Z527,Z527⟩,⟨Z1385,Z4099,Z1385,Z1385⟩,Z2011,Z2688⟩,⟨⟨(R u71 Z726 71),Z3863,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1534,(R Z4163 u56 56),Z1534,Z1534⟩,Z2232,Z2833⟩,⟨⟨Z935,Z3950,Z935,Z935⟩,Z1637,Z2366,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3233 u59 59) u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,(R Z3972 u56 56),Z982,Z982⟩,Z1731,Z2390⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3376,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1155 71),Z4040,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1892,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z580,Z3663,Z580,Z580⟩,⟨Z1418,(R Z4119 u56 56),Z1418,Z1418⟩,(R u121 (R u105 Z2100 105) 121),Z2730⟩,⟨⟨Z781,Z3899,Z781,Z781⟩,Z1567,Z2261,Z2857⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3267,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1022,Z3990,Z1022,Z1022⟩,Z1763,Z2418⟩,⟨⟨Z448,Z3436,Z448,Z448⟩,⟨Z1213,Z4071,Z1213,Z1213⟩,(R u70 Z1940 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z628 u69 69),Z3756,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1475 u89 89),Z4135,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2154,Z2781⟩,⟨⟨Z846,Z3917,Z846,Z846⟩,Z1587,(R (R Z2297 u41 41) u61 61),Z2904⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3298,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1069 6),Z4006,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1824,Z2456⟩,⟨⟨Z490,Z3510,Z490,Z490⟩,⟨Z1353,Z4087,Z1353,Z1353⟩,(R u7 Z1978 7),Z2676⟩,⟨⟨Z682,Z3803,Z682,Z682⟩,⟨(R u90 Z1513 90),Z4151,(R u90 Z1513 90),(R u90 Z1513 90)⟩,(R u105 Z2209 105),Z2801⟩,⟨⟨Z903,Z3934,Z903,Z903⟩,Z1620,Z2333,(R u58 Z3064 58)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3316,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1113 7),Z4023,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1847,Z2475⟩,⟨⟨Z551,Z3593,Z551,Z551⟩,⟨Z1395,Z4103,Z1395,Z1395⟩,(R Z2035 u56 56),Z2692⟩,⟨⟨(R u71 Z732 71),Z3873,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1538,Z4167,Z1538,Z1538⟩,Z2236,Z2837⟩,⟨⟨Z945,Z3955,Z945,Z945⟩,(R u1 Z1647 1),Z2371,(R u58 Z3175 58)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3237 u59 59) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z993,Z3976,Z993,Z993⟩,Z1742,Z2396⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3385,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1174,(R Z4044 u56 56),Z1174,Z1174⟩,(R Z1903 u69 69),Z2600⟩,⟨⟨Z599,Z3696,Z599,Z599⟩,⟨Z1426,Z4123,Z1426,Z1426⟩,(R u121 (R u105 Z2107 105) 121),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z789,Z3903,Z789,Z789⟩,Z1572,Z2265,Z2888⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3274,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1037,Z3994,Z1037,Z1037⟩,Z1784,Z2422⟩,⟨⟨(R u90 Z459 90),Z3445,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u90 Z1312 90),Z4075,(R u90 Z1312 90),(R u90 Z1312 90)⟩,(R u70 Z1947 70),Z2649⟩,⟨⟨(R u6 Z635 6),Z3762,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4139,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2169 u122 122),Z2785⟩,⟨⟨Z875,Z3921,Z875,Z875⟩,Z1608,(R u105 Z2303 105),Z2908⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3302,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1086 70),Z4010,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1828,Z2460⟩,⟨⟨Z506,Z3522,Z506,Z506⟩,⟨(R Z1373 u123 123),Z4091,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1994 71),Z2680⟩,⟨⟨(R u7 Z703 7),Z3823,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u90 Z1518 90),Z4155,(R u90 Z1518 90),(R u90 Z1518 90)⟩,Z2224,Z2806⟩,⟨⟨Z913,Z3938,Z913,Z913⟩,Z1625,Z2345,(R Z3077 u59 59)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3320,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1127 7),Z4027,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1851,Z2484⟩,⟨⟨Z561,Z3615,Z561,Z561⟩,⟨(R u90 Z1405 90),Z4107,(R u90 Z1405 90),(R u90 Z1405 90)⟩,Z2045,Z2698⟩,⟨⟨Z746,Z3878,Z746,Z746⟩,Z1545,Z2240,Z2841⟩,⟨⟨Z950,Z3959,Z950,Z950⟩,(R u65 Z1673 65),Z2377,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3257,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1001,Z3980,Z1001,Z1001⟩,Z1746,Z2409⟩,⟨⟨(R u65 Z405 65),Z3405,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1196,Z4063,Z1196,Z1196⟩,(R u6 Z1912 6),(R Z2619 u59 59)⟩,⟨⟨Z610,Z3716,Z610,Z610⟩,⟨(R (R Z1450 u25 25) u61 61),Z4127,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R u58 Z2136 58),Z2753⟩,⟨⟨(R u1 Z795 1),Z3909,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1578,Z2270,Z2894⟩⟩,⟨⟨⟨Z188,Z3283,Z188,Z188⟩,⟨Z1045,Z3998,Z1045,Z1045⟩,Z1795,Z2429⟩,⟨⟨Z469,Z3470,Z469,Z469⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z4079,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,Z1952,Z2656⟩,⟨⟨(R u70 Z667 70),Z3776,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1484,(R Z4143 u56 56),Z1484,Z1484⟩,(R (R Z2194 u41 41) u59 59),Z2790⟩,⟨⟨(R u90 Z882 90),Z3925,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1612,(R u105 Z2313 105),(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3306,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1095 70),Z4014,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1835,Z2464⟩,⟨⟨Z519,Z3546,Z519,Z519⟩,⟨Z1381,Z4095,Z1381,Z1381⟩,(R u71 Z2002 71),Z2684⟩,⟨⟨(R u71 Z717 71),Z3859,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1523,Z4159,Z1523,Z1523⟩,Z2228,Z2820⟩,⟨⟨Z926,Z3944,Z926,Z926⟩,Z1630,Z2359,Z3098⟩⟩,⟨⟨⟨Z315,Z3333,Z315,Z315⟩,⟨(R u71 Z1139 71),Z4031,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1869,Z2541⟩,⟨⟨Z568,Z3620,Z568,Z568⟩,⟨Z1410,Z4111,Z1410,Z1410⟩,Z2054,Z2704⟩,⟨⟨Z758,Z3883,Z758,Z758⟩,Z1550,Z2250,Z2846⟩,⟨⟨Z958,Z3963,Z958,Z958⟩,(R u105 (R u65 Z1684 65) 105),Z2381,(R (R Z3205 u122 122) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
