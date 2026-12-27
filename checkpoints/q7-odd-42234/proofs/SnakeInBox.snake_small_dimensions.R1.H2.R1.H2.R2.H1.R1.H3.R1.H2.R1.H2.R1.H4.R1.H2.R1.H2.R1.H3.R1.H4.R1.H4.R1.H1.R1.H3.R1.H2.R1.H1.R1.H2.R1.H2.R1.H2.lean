import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2453518 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68726792478821) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 3440961) (lf 1351717) (lf 1351717)) (node (lf 139101174472891) (lf 119861129461846) (lf 139101174472891) (lf 139101174472891)) (lf 122060287959238)) (node (node (lf 1433745) (lf 17248919729) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 3375481) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421873) (lf 123709890977997)) (node (node (lf 7895918115861830975622) (lf 140754602934462) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452263) (lf 10201653272) (lf 16040452263) (lf 16040452263)) (lf 8486430125394151096454) (lf 106390194929471084095537184)) (node (node (lf 14832345243) (lf 3277077) (lf 14832345243) (lf 14832345243)) (node (lf 35737953558553) (lf 117657945423896) (lf 35737953558553) (lf 35737953558553)) (lf 14027432133) (lf 128108608643239))) (node (node (node (lf 73733) (lf 16980484325) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 3539273) (lf 1368103) (lf 1368103)) (node (lf 35738356244527) (lf 126458870415456) (lf 35738356244527) (lf 35738356244527)) (lf 15101272279)) (node (node (lf 1450129) (lf 2039929) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 3383707) (lf 129204227498147) (lf 129204227498147)) (lf 9445602263833815416992) (lf 1826911)) (node (node (lf 101715094462613) (lf 141304359002337) (lf 101715094462613) (lf 101715094462613)) (node (lf 1499315) (lf 15033491552) (lf 1499315) (lf 1499315)) (lf 128106595147973) (lf 141302345441489)) (node (node (lf 6375596055) (lf 3522845) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184567) (lf 125355600674856) (lf 136902151184567) (lf 136902151184567)) (lf 7449731143) (lf 66527500754985))) (node (node (node (lf 1630343) (lf 13503516619794991923246) (lf 1630343) (lf 1630343)) (node (lf 127005875314855) (lf 3440987) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200686117051) (lf 139653681234026) (lf 140200686117051) (lf 140200686117051)) (lf 136904298930377)) (node (node (lf 1243008891927830532) (lf 1153058409375531192) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 4094009381) (lf 11274616837) (lf 4094009381) (lf 4094009381)) (lf 125907571876035) (lf 69825364418591)) (node (node (lf 50031738740763) (lf 141303956119745) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685090965) (lf 11275477032) (lf 12685090965) (lf 12685090965)) (lf 50033081278531) (lf 15772442787)) (node (node (lf 53330676293663) (lf 3375401) (lf 53330676293663) (lf 53330676293663)) (node (lf 34638710399003) (lf 138550679928886) (lf 34638710399003) (lf 34638710399003)) (lf 53331750395977) (lf 16712016101))) (node (node (node (lf 1286289) (lf 140203773452495) (lf 1286289) (lf 1286289)) (node (lf 57727649128457) (lf 3506533) (lf 57727649128457) (lf 57727649128457)) (lf 9371810785588751483038) (lf 121510733373595)) (node (node (lf 47830836371475) (lf 1153060608667254972) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288719399) (lf 15301640197) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 140202699612319)) (node (node (lf 981886983952629915) (lf 3178765) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1396149973036613654) (lf 15302008932) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1053955576194228418) (lf 1062977070778040516)) (node (node (lf 8265006124671624773776) (lf 3309873) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 102816351084699) (lf 123158187999296) (lf 102816351084699) (lf 102816351084699)) (lf 14765719748) (lf 1630363545496281162)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792478765) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10773348923200854310916) (lf 3424579) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 139100906021037) (lf 128657222615126) (lf 139100906021037) (lf 139100906021037)) (lf 122060220711062)) (node (node (lf 1695879) (lf 17248690353) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 3473785) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744825) (lf 16980353243)) (node (node (lf 1253401) (lf 70927023841401) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 12214919222) (lf 35737416622121) (lf 35737416622121)) (lf 1646665) (lf 123710025212121)) (node (node (lf 12684861589) (lf 3277079) (lf 12684861589) (lf 12684861589)) (node (lf 66524279136281) (lf 126454038577176) (lf 66524279136281) (lf 66524279136281)) (lf 15906480325) (lf 127008828350631))) (node (node (node (lf 1122437) (lf 16980484269) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 3178833) (lf 56628003282983) (lf 56628003282983)) (node (lf 69823350956087) (lf 139653010145376) (lf 69823350956087) (lf 69823350956087)) (lf 123709622509769)) (node (node (lf 1812111379) (lf 8121032793) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 3506559) (lf 129205167055019) (lf 129205167055019)) (lf 1450199766641705027) (lf 53332690034719)) (node (node (lf 88520954912905) (lf 141304358969537) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550856883) (lf 15436144742) (lf 12550856883) (lf 12550856883)) (lf 128107132035269) (lf 9445746397716005191840)) (node (node (lf 12819112095) (lf 3178785) (lf 12819112095) (lf 12819112095)) (node (lf 12953526441) (lf 138549740404776) (lf 12953526441) (lf 12953526441)) (lf 14027448519) (lf 57731139051561))) (node (node (node (lf 6198790635083801870468) (lf 16040943823) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875364007) (lf 3342685) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117039) (lf 9150593986187843141784)) (node (node (lf 10537312403) (lf 8389501021) (lf 10537312403) (lf 10537312403)) (node (lf 11611234469) (lf 12482723845) (lf 11611234469) (lf 11611234469)) (lf 13758963909) (lf 123710025195727)) (node (node (lf 87421711769747) (lf 3187075) (lf 87421711769747) (lf 87421711769747)) (node (lf 103366442500244) (lf 12483436602) (lf 103366442500244) (lf 103366442500244)) (lf 12175328513094859710530) (lf 6778560549)) (node (node (lf 53330676293657) (lf 3506473) (lf 53330676293657) (lf 53330676293657)) (node (lf 1414164371881812010) (lf 117660227125306) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 123709085573325) (lf 136904835899561))) (node (node (node (lf 1417349) (lf 17248936173) (lf 1417349) (lf 1417349)) (node (lf 89464347826474012186542088) (lf 3457383) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356228129) (lf 999920078253801626)) (node (node (lf 84023517546408279781031942) (lf 69826438225983) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228243495) (lf 15704342533) (lf 4228243495) (lf 4228243495)) (lf 98531217821732469624815622) (lf 8265145767599913156766)) (node (node (lf 2214830107) (lf 3326221) (lf 2214830107) (lf 2214830107)) (node (lf 101717107859607) (lf 15704662122) (lf 101717107859607) (lf 101717107859607)) (lf 1679437) (lf 1062977070777794724)) (node (node (lf 2886000675) (lf 3473719) (lf 2886000675) (lf 2886000675)) (node (lf 846779546229620890) (lf 136352327729216) (lf 846779546229620890) (lf 846779546229620890)) (lf 14765555860) (lf 131407546245323)))) (node (node (node (node (lf 1204359) (lf 16980484331) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 3227975) (lf 11611185315) (lf 11611185315)) (node (lf 16980123837) (lf 123159932829786) (lf 16980123837) (lf 16980123837)) (lf 53332287348761)) (node (node (lf 927837191354318982) (lf 1153052362329948336) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 3219847) (lf 58827831894059) (lf 58827831894059)) (lf 106115557171377) (lf 15101305037)) (node (node (lf 48932092846103) (lf 70927023808577) (lf 48932092846103) (lf 48932092846103)) (node (lf 11879702701) (lf 12886007872) (lf 11879702701) (lf 11879702701)) (lf 44535120453641) (lf 123710025179345)) (node (node (lf 1302559) (lf 3424537) (lf 1302559) (lf 1302559)) (node (lf 66524279021593) (lf 139648178307096) (lf 66524279021593) (lf 66524279021593)) (lf 5436465227) (lf 1044962122311188646))) (node (node (node (lf 1105927) (lf 1957999) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 3359063) (lf 56628540203047) (lf 56628540203047)) (node (lf 34638576148511) (lf 138553766936676) (lf 34638576148511) (lf 34638576148511)) (lf 119311441666201)) (node (node (lf 10403094675) (lf 141303956185305) (lf 10403094675) (lf 10403094675)) (node (lf 1053944578930204834) (lf 1089543) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624729795) (lf 69825498701903)) (node (node (lf 7969822190145161576596) (lf 17249050873) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824083) (lf 16644104312) (lf 12550824083) (lf 12550824083)) (lf 8560262142083443769540) (lf 15504023779)) (node (node (lf 14966579355) (lf 3391779) (lf 14966579355) (lf 14966579355)) (node (lf 16711622825) (lf 109963377180726) (lf 16711622825) (lf 16711622825)) (lf 14966972619) (lf 128108608659657))) (node (node (node (lf 368657) (lf 16040911023) (lf 368657) (lf 368657)) (node (lf 8486322024707362447494) (lf 3375457) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551866551) (lf 52232909840411)) (node (node (lf 1253525) (lf 141304224653533) (lf 1253525) (lf 1253525)) (node (lf 12685025453) (lf 13422362629) (lf 12685025453) (lf 12685025453)) (lf 8412634141899923931268) (lf 140202833862871)) (node (node (lf 120407060603027) (lf 3252619) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499191) (lf 13422960712) (lf 1499191) (lf 1499191)) (lf 120410282221763) (lf 128108474425509)) (node (node (lf 106113677910169) (lf 3260715) (lf 106113677910169) (lf 106113677910169)) (node (lf 1414164371814563866) (lf 126456320278586) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 14027432137) (lf 15638012073))) (node (node (node (lf 1679533) (lf 16040927409) (lf 1679533) (lf 1679533)) (node (lf 101716168335525) (lf 3441003) (lf 101716168335525) (lf 101716168335525)) (lf 70922862469153) (lf 53332555817037)) (node (node (lf 100615985504407) (lf 14093889002892771967038) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702699) (lf 16912449541) (lf 11879702699) (lf 11879702699)) (lf 118211393167559) (lf 9371950412022486253726)) (node (node (lf 4093911069) (lf 3260687) (lf 4093911069) (lf 4093911069)) (node (lf 7010591510958326464662) (lf 16912621692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 5436448837) (lf 61029808136231)) (node (node (lf 12013838499) (lf 3359035) (lf 12013838499) (lf 12013838499)) (node (lf 35738222026781) (lf 119860189937736) (lf 35738222026781) (lf 35738222026781)) (lf 1540282755513507862) (lf 131407411765419)))) (node (node (node (node (lf 1597587) (lf 130307900350669) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 3408201) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980091037) (lf 136354072559706) (lf 16980091037) (lf 16980091037)) (lf 66526963769417)) (node (node (lf 401425) (lf 1851570) (lf 401425) (lf 401425)) (node (lf 96218878664867) (lf 3441021) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595545776) (lf 139103322218653)) (node (node (lf 84628054252196339615170568) (lf 70926889394241) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11879686313) (lf 14362402902) (lf 11879686313) (lf 11879686313)) (lf 99135754527527676485877768) (lf 123709890961617)) (node (node (lf 6375612447) (lf 3162395) (lf 6375612447) (lf 6375612447)) (node (lf 12416639129) (lf 109962437656616) (lf 12416639129) (lf 12416639129)) (lf 5302214727) (lf 66527500755045))) (node (node (node (lf 581639) (lf 69826438324303) (lf 581639) (lf 581639)) (node (lf 100616656707747) (lf 3490135) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823216672799) (lf 138553901154406) (lf 69823216672799) (lf 69823216672799)) (lf 15101272217)) (node (node (lf 801725406134829203) (lf 140754200363224) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315234859) (lf 1089553) (lf 7315234859) (lf 7315234859)) (lf 1613893) (lf 52232909938719)) (node (node (lf 1269787) (lf 17249050817) (lf 1269787) (lf 1269787)) (node (lf 12685041829) (lf 17046757502) (lf 12685041829) (lf 12685041829)) (lf 8560262142083443769480) (lf 15772475619)) (node (node (lf 8191210140627843104918) (lf 3211559) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184537) (lf 125356540198966) (lf 136902151184537) (lf 136902151184537)) (lf 16040845519) (lf 15638257833))) (node (node (node (lf 630789) (lf 131407411994831) (lf 630789) (lf 630789)) (node (lf 57727649128487) (lf 3514795) (lf 57727649128487) (lf 57727649128487)) (lf 140200551833759) (lf 1558296054712582170)) (node (node (lf 47830433718291) (lf 140754468831452) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906349229) (lf 14630469637) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 122610245099727)) (node (node (lf 120409073901723) (lf 3482023) (lf 120409073901723) (lf 120409073901723)) (node (lf 1396149973103861798) (lf 14630920282) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 129206509461699) (lf 130307766132933)) (node (node (lf 123708011454621) (lf 3522863) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399583387) (lf 139650460008506) (lf 103916399583387) (lf 103916399583387)) (lf 14832836805) (lf 61030211084363))) (node (node (node (lf 647185) (lf 17248919785) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 3285391) (lf 128104984289447) (lf 128104984289447)) (lf 96718788228421268288176160) (lf 68725987057693)) (node (node (lf 118208171532435) (lf 141304358756543) (lf 118208171532435) (lf 118208171532435)) (node (lf 11745452199) (lf 1187847) (lf 11745452199) (lf 11745452199)) (lf 127007486173379) (lf 70925010329633)) (node (node (lf 85837127663781805736280084) (lf 3424531) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855785096552431766) (lf 100065759117336) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027432139) (lf 13208364209916567142438)) (node (node (lf 15235080355) (lf 3277117) (lf 15235080355) (lf 15235080355)) (node (lf 11658900734477227884572) (lf 128656283091016) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 122610110881991) (lf 1071986469458493610))))) (node (node (node (node (node (lf 286725) (lf 59930565189709) (lf 286725) (lf 286725)) (node (lf 24741763391523) (lf 3506497) (lf 24741763391523) (lf 24741763391523)) (node (lf 12685107373) (lf 123159664394326) (lf 12685107373) (lf 12685107373)) (lf 122060287959190)) (node (node (lf 1695889) (lf 17248886993) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 3408249) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421857) (lf 139103322218715)) (node (node (lf 7896026202252887867526) (lf 1153061708313116862) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040583343) (lf 11274616839) (lf 16040583343) (lf 16040583343)) (lf 8486466154191170060422) (lf 106390194929471084095471648)) (node (node (lf 10805813397) (lf 3162391) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023607) (lf 119856968712216) (lf 66524816023607) (lf 66524816023607)) (lf 14832771277) (lf 131407277777095))) (node (node (node (lf 172037) (lf 15906676941) (lf 172037) (lf 172037)) (node (lf 30239321546787) (lf 3195211) (lf 30239321546787) (lf 30239321546787)) (node (lf 35738356244511) (lf 128657893703776) (lf 35738356244511) (lf 35738356244511)) (lf 14564384969)) (node (node (lf 1712273) (lf 8658034793) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 3408255) (lf 129205167038635) (lf 129205167038635)) (lf 1597507) (lf 53332690034775)) (node (node (lf 119307280507029) (lf 141304359002305) (lf 119307280507029) (lf 119307280507029)) (node (lf 1532083) (lf 15301640199) (lf 1532083) (lf 1532083)) (lf 110514274869385) (lf 123709622460577)) (node (node (lf 86441664369572614550798358) (lf 3359007) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101717107875993) (lf 126455112319016) (lf 101717107875993) (lf 101717107875993)) (lf 7449862223) (lf 57731273269289))) (node (node (node (lf 1122313) (lf 13503584176538449985582) (lf 1122313) (lf 1122313)) (node (lf 100617059360931) (lf 3490139) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115691372719) (lf 138555109113976) (lf 106115691372719) (lf 106115691372719)) (lf 123709622395033)) (node (node (lf 86321931657363) (lf 2072701) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315365933) (lf 11275378728) (lf 7315365933) (lf 7315365933)) (lf 13758931139) (lf 105784551419033653416149022)) (node (node (lf 50031738707987) (lf 17248821441) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416491669) (lf 12214255633) (lf 12416491669) (lf 12416491669)) (lf 58829979639883) (lf 8634112179769926238370)) (node (node (lf 35736342732825) (lf 3408169) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064422427) (lf 139650191573046) (lf 33539064422427) (lf 33539064422427)) (lf 12396576851988690042896) (lf 15638241481))) (node (node (node (lf 1417361) (lf 140203773452463) (lf 1417361) (lf 1417361)) (node (lf 89462576903014139050622984) (lf 3359079) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371810785588483047582) (lf 122610245001371)) (node (node (lf 47832446984211) (lf 2089087) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228259887) (lf 15301910628) (lf 4228259887) (lf 4228259887)) (lf 56630687948871) (lf 140202699579599)) (node (node (lf 981886983818403986) (lf 3195149) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015777091763) (lf 15435874321) (lf 105015777091763) (lf 105015777091763)) (lf 1053962173398221003) (lf 1062977070778040484)) (node (node (lf 8265006124671490523280) (lf 3359031) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 855787295844221098) (lf 125357211287616) (lf 855787295844221098) (lf 855787295844221098)) (lf 120960776175764) (lf 1630363545496281130)))) (node (node (node (node (lf 1204357) (lf 13429720636300764741676) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 3178821) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100906021021) (lf 136353804124246) (lf 139100906021021) (lf 139100906021021)) (lf 1777753)) (node (node (lf 1433759) (lf 1153052362330144976) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 3506553) (lf 1400875) (lf 1400875)) (lf 106115691323553) (lf 14832853149)) (node (node (lf 18143619768329) (lf 70927023841377) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737416605737) (lf 12482723847) (lf 35737416605737) (lf 35737416605737)) (lf 44535120453701) (lf 123710025212113)) (node (node (lf 14832345237) (lf 3326231) (lf 14832345237) (lf 14832345237)) (node (lf 35737953443865) (lf 128653061865496) (lf 35737953443865) (lf 35737953443865)) (lf 15906611405) (lf 131407143297191))) (node (node (node (lf 1220741) (lf 139104127590605) (lf 1220741) (lf 1220741)) (node (lf 56628540153895) (lf 3211601) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823350956079) (lf 126459138850916) (lf 69823350956079) (lf 69823350956079)) (lf 136904298930391)) (node (node (lf 1812127763) (lf 8121032761) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 3539327) (lf 129205167022243) (lf 129205167022243)) (lf 13356277955) (lf 53332690001999)) (node (node (lf 119307817394325) (lf 17249067233) (lf 119307817394325) (lf 119307817394325)) (node (lf 12282388643) (lf 15704342535) (lf 12282388643) (lf 12282388643)) (lf 128107668906181) (lf 9445746397716005126304)) (node (node (lf 14966595743) (lf 3211553) (lf 14966595743) (lf 14966595743)) (node (lf 12953526425) (lf 139649252048936) (lf 12953526425) (lf 12953526425)) (lf 14966989007) (lf 66527500509225))) (node (node (node (lf 7379382255801213173892) (lf 16040943791) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6715398561535624495238) (lf 3277151) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117023) (lf 1794139)) (node (node (lf 1220755) (lf 8389500989) (lf 1220755) (lf 1220755)) (node (lf 12684992683) (lf 12483338298) (lf 12684992683) (lf 12684992683)) (lf 125907840344261) (lf 140202833862875)) (node (node (lf 102815008792731) (lf 3195139) (lf 102815008792731) (lf 102815008792731)) (node (lf 101167016476820) (lf 12885426193) (lf 101167016476820) (lf 101167016476820)) (lf 113813212455107) (lf 13134568226422339960868)) (node (node (lf 87045020344130017658339344) (lf 3522857) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1414164371881811994) (lf 119859250413626) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 14027448525) (lf 128108474212521))) (node (node (node (lf 1679493) (lf 16040960209) (lf 1679493) (lf 1679493)) (node (lf 89464347826477860678582280) (lf 3506535) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356162593) (lf 120960977551514)) (node (node (lf 87421443301523) (lf 1720445434923434078) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468967) (lf 15704563818) (lf 7449468967) (lf 7449468967)) (lf 98531217821735768159698950) (lf 9371954918371161194654)) (node (node (lf 1946378261) (lf 3162383) (lf 1946378261) (lf 1946378261)) (node (lf 105015642841255) (lf 16643981329) (lf 105015642841255) (lf 105015642841255)) (lf 5436448843) (lf 1892455)) (node (node (lf 1306066984232058915) (lf 3506487) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 855786745484361882) (lf 138551351017536) (lf 855786745484361882) (lf 855786745484361882)) (lf 120960776175764) (lf 130307900334251)))) (node (node (node (node (lf 1335431) (lf 15906726093) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 3260743) (lf 125905692565667) (lf 125905692565667)) (node (lf 139101174472877) (lf 125358956118106) (lf 139101174472877) (lf 139101174472877)) (lf 66526426882121)) (node (node (lf 1187857) (lf 1153052362061512880) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 3375485) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728441) (lf 16980386013)) (node (node (lf 84626873552489231146975240) (lf 70927023611969) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11879702697) (lf 13422362631) (lf 11879702697) (lf 11879702697)) (lf 99135754527527676485877828) (lf 141302345490649)) (node (node (lf 2214846491) (lf 3473689) (lf 2214846491) (lf 2214846491)) (node (lf 11511308765289750265880) (lf 100066832859176) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 5436465223) (lf 1071984270166769830))) (node (node (node (lf 73735) (lf 69826438324327) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 3408215) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705591) (lf 139653278580836) (lf 69823216705591) (lf 69823216705591)) (lf 136903762043033)) (node (node (lf 10403111059) (lf 141303956185273) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 1106053) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15235342531) (lf 69825498701855)) (node (node (lf 7969822186296669536392) (lf 141304224751841) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685090995) (lf 16912449543) (lf 12685090995) (lf 12685090995)) (lf 7969930299079227113608) (lf 15772459235)) (node (node (lf 12819095703) (lf 3457315) (lf 12819095703) (lf 12819095703)) (node (lf 16711622809) (lf 117659958689846) (lf 16711622809) (lf 16711622809)) (lf 16040714443) (lf 128108608659625))) (node (node (node (lf 630801) (lf 17114718415) (lf 630801) (lf 630801)) (node (lf 8486322024707295297670) (lf 3408225) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866543) (lf 1558297154291458122)) (node (node (lf 1286293) (lf 141304224653501) (lf 1286293) (lf 1286293)) (node (lf 15906250925) (lf 13422862408) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 123710025162911)) (node (node (lf 120409073885339) (lf 3285391) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638441930775) (lf 14362001425) (lf 34638441930775) (lf 34638441930775)) (lf 129206375243971) (lf 130307497681093)) (node (node (lf 123705863954585) (lf 3309867) (lf 123705863954585) (lf 123705863954585)) (node (lf 105016045559979) (lf 128655343566906) (lf 105016045559979) (lf 105016045559979)) (lf 15101206733) (lf 136904835670185))) (node (node (node (lf 918828892453732484) (lf 17248936145) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 92919941079177) (lf 3457387) (lf 92919941079177) (lf 92919941079177)) (lf 96716463925156082222497824) (lf 68725987057755)) (node (node (lf 118208171548823) (lf 1720444884026638398) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702695) (lf 16912523388) (lf 11879702695) (lf 11879702695)) (lf 127007486189767) (lf 1843297)) (node (node (lf 4093878293) (lf 3293455) (lf 4093878293) (lf 4093878293)) (node (lf 855785096552530086) (lf 17046683665) (lf 855785096552530086) (lf 855785096552530086)) (lf 6241787981) (lf 1612349146718330950)) (node (node (lf 15235063971) (lf 3391803) (lf 15235063971) (lf 15235063971)) (node (lf 68723839311931) (lf 123158724870216) (lf 68723839311931) (lf 68723839311931)) (lf 1540279456911376406) (lf 129207851638955)))) (node (node (node (node (lf 1597603) (lf 130307900350637) (lf 1597603) (lf 1597603)) (node (lf 15369314469) (lf 3424585) (lf 15369314469) (lf 15369314469)) (node (lf 9298023808194401632412) (lf 138553095848026) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 53332287234073)) (node (node (lf 663569) (lf 1024121) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 3473789) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545760) (lf 16980353229)) (node (node (lf 84628054252200188107210760) (lf 70926620958785) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953460909) (lf 14630469639) (lf 12953460909) (lf 12953460909)) (lf 99135754527527676485861384) (lf 141302345474265)) (node (node (lf 2080595991) (lf 3195163) (lf 2080595991) (lf 2080595991)) (node (lf 16711622839) (lf 117659019165736) (lf 16711622839) (lf 16711622839)) (lf 6375989323) (lf 57731273498697))) (node (node (node (lf 1122439) (lf 69826438324271) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 3539287) (lf 127004935774371) (lf 127004935774371)) (node (lf 106115691405495) (lf 139653412798566) (lf 106115691405495) (lf 106115691405495)) (lf 16711885001)) (node (node (lf 1220629) (lf 140754200363192) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 1187973) (lf 3288703013) (lf 3288703013)) (lf 55530236715075) (lf 69825364451407)) (node (node (lf 32437673631771) (lf 141304224555201) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685041813) (lf 10200743953) (lf 12685041813) (lf 12685041813)) (lf 8560262142083443753096) (lf 15504007363)) (node (node (lf 1318945) (lf 3227943) (lf 1318945) (lf 1318945)) (node (lf 136901614182553) (lf 126456051843126) (lf 136901614182553) (lf 136901614182553)) (lf 8781650092566125297862) (lf 136904835915977))) (node (node (node (lf 368669) (lf 131407411994799) (lf 368669) (lf 368669)) (node (lf 31338833174537) (lf 3539297) (lf 31338833174537) (lf 31338833174537)) (lf 7084410014100092207262) (lf 1558297154224209946)) (node (node (lf 30238650343447) (lf 140754468831420) (lf 30238650343447) (lf 30238650343447)) (node (lf 8707709976289488486564) (lf 14630821978) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834058006599) (lf 140202699612375)) (node (node (lf 120409073868947) (lf 3514795) (lf 120409073868947) (lf 120409073868947)) (node (lf 1396149973103861782) (lf 15033171985) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 129207314800843) (lf 130307766132901)) (node (node (lf 123708011454617) (lf 3178801) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015911276715) (lf 109964048269376) (lf 105015911276715) (lf 105015911276715)) (lf 14832836757) (lf 61030211084331))) (node (node (node (lf 647215) (lf 15906709713) (lf 647215) (lf 647215)) (node (lf 128105521160359) (lf 3309935) (lf 128105521160359) (lf 128105521160359)) (lf 96718788228421268019740704) (lf 12839492372788972978204)) (node (node (lf 118209782145171) (lf 140203773386943) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226795) (lf 1105937) (lf 12819226795) (lf 12819226795)) (lf 127008023044291) (lf 70925010313249)) (node (node (lf 10805813403) (lf 3178773) (lf 10805813403) (lf 10805813403)) (node (lf 855784546461073558) (lf 102264782405656) (lf 855784546461073558) (lf 855784546461073558)) (lf 13758980293) (lf 1612349146650951718)) (node (node (lf 12013887651) (lf 3350935) (lf 12013887651) (lf 12013887651)) (node (lf 12953559227) (lf 136352864600136) (lf 12953559227) (lf 12953559227)) (lf 122610110881943) (lf 1062978719843958954))))) (node (node (node (node (node (lf 548869) (lf 59930565189677) (lf 548869) (lf 548869)) (node (lf 55528088969251) (lf 3522881) (lf 55528088969251) (lf 55528088969251)) (node (lf 12685107357) (lf 125358687682646) (lf 12685107357) (lf 12685107357)) (lf 118761685827734)) (node (node (lf 1302663) (lf 17248886961) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 3424633) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744829) (lf 123709890977949)) (node (node (lf 7896026205551489900678) (lf 140203706269886) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8781505959783715651750) (lf 11275395112) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466157489772093574) (lf 106390194929471083827036192)) (node (node (lf 12684894365) (lf 3211543) (lf 12684894365) (lf 12684894365)) (node (lf 31339772715033) (lf 123155503644696) (lf 31339772715033) (lf 31339772715033)) (lf 15906513101) (lf 128108608413863))) (node (node (node (lf 303109) (lf 15906676909) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 3342667) (lf 56627600613411) (lf 56627600613411)) (node (lf 69823350956091) (lf 136354475212896) (lf 69823350956091) (lf 69823350956091)) (lf 16711885015)) (node (node (lf 1204243) (lf 8658034777) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 3441023) (lf 102816082649251) (lf 102816082649251)) (lf 5033730115) (lf 53332690034767)) (node (node (lf 101715094462601) (lf 17249067257) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466531) (lf 15301927012) (lf 1466531) (lf 1466531)) (lf 128107668906183) (lf 9445746397716005191888)) (node (node (lf 10805829787) (lf 3440927) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297257) (lf 128654135607336) (lf 136901614297257) (lf 136901614297257)) (lf 100949364644900102929465414) (lf 66527500738633))) (node (node (node (lf 40134926082057) (lf 16040943847) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338427555) (lf 3539291) (lf 127005338427555) (lf 127005338427555)) (node (lf 106115691372703) (lf 139654620758136) (lf 106115691372703) (lf 106115691372703)) (lf 136904298930329)) (node (node (lf 10268876947) (lf 8658067565) (lf 10268876947) (lf 10268876947)) (node (lf 90673421238059478307651620) (lf 12214255621) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125907840311491) (lf 105785658223678075989245982)) (node (node (lf 10404224882845128286226) (lf 9482770506747171569856) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12684927125) (lf 12215001142) (lf 12684927125) (lf 12684927125)) (lf 58829979607107) (lf 1876069)) (node (node (lf 53328528777241) (lf 3424553) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576050203) (lf 105565599039546) (lf 34638576050203) (lf 34638576050203)) (lf 12396644407632502292496) (lf 15638241449))) (node (node (node (lf 1679505) (lf 9372022478413690945710) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582308) (lf 3408231) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371806279240076607646) (lf 122060556427466)) (node (node (lf 47832447049751) (lf 70927023726687) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449485359) (lf 15435874309) (lf 7449485359) (lf 7449485359)) (lf 98530627489893313900199942) (lf 140202699579551)) (node (node (lf 981886983952621714) (lf 3244301) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015777091751) (lf 15436226662) (lf 105015777091751) (lf 105015777091751)) (lf 1053962173263995074) (lf 1044961022799544484)) (node (node (lf 1335331) (lf 3408183) (lf 1335331) (lf 1335331)) (node (lf 855787295844221082) (lf 126456722931776) (lf 855787295844221082) (lf 855787295844221082)) (lf 14765719700) (lf 1630362445917274154)))) (node (node (node (node (lf 1335429) (lf 13429788191944442740780) (lf 1335429) (lf 1335429)) (node (lf 11342749859) (lf 3227973) (lf 11342749859) (lf 11342749859)) (node (lf 12953559213) (lf 138552827412566) (lf 12953559213) (lf 12953559213)) (lf 53332287348809)) (node (node (lf 1695903) (lf 1153052362330144944) (lf 1695903) (lf 1695903)) (node (lf 32438613270563) (lf 3539321) (lf 32438613270563) (lf 32438613270563)) (lf 141300197744817) (lf 139103053766861)) (node (node (lf 31338296188951) (lf 70927023841345) (lf 31338296188951) (lf 31338296188951)) (node (lf 11215841098488869093392) (lf 12483354682) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 48933703852103) (lf 141302345490653)) (node (node (lf 14832607389) (lf 3375385) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023593) (lf 136349643374616) (lf 66524816023593) (lf 66524816023593)) (lf 8707854109071898132676) (lf 1071984270166999238))) (node (node (node (lf 1351813) (lf 139104127590573) (lf 1351813) (lf 1351813)) (node (lf 30239724199971) (lf 3244369) (lf 30239724199971) (lf 30239724199971)) (node (lf 69823350956063) (lf 128658162139236) (lf 69823350956063) (lf 69823350956063)) (lf 123709622509721)) (node (node (lf 1234000593027235859) (lf 8120901689) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 837765199746654370) (lf 57349) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624713411) (lf 69825498701911)) (node (node (lf 6789122479188201341064) (lf 17249067201) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12282388627) (lf 15704580202) (lf 12282388627) (lf 12282388627)) (lf 128106595131529) (lf 9445746397715736690848)) (node (node (lf 10671579287) (lf 3277089) (lf 10671579287) (lf 10671579287)) (node (lf 16711688377) (lf 102266795671606) (lf 16711688377) (lf 16711688377)) (lf 16040730831) (lf 15638257893))) (node (node (node (lf 7379454313395251101828) (lf 17114718439) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486285992611741450374) (lf 3318163) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 105015911309487) (lf 52233044189259)) (node (node (lf 10537345173) (lf 8389369917) (lf 10537345173) (lf 10537345173)) (node (lf 15906218155) (lf 12885426181) (lf 15906218155) (lf 15906218155)) (lf 15369576645) (lf 123710025195679)) (node (node (lf 120407194837147) (lf 3219847) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366039732372) (lf 12886089792) (lf 103366039732372) (lf 103366039732372)) (lf 120410416455883) (lf 130307766132963)) (node (node (lf 87046200935750735069642768) (lf 3162411) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11584834534455803985946) (lf 123157785346106) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14027448521) (lf 16712016073))) (node (node (node (lf 1417373) (lf 17248936169) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678565896) (lf 3539303) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 70922862567481) (lf 122060489179290)) (node (node (lf 100615582834835) (lf 1720445434923434046) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449600047) (lf 16643981317) (lf 7449600047) (lf 7449600047)) (lf 118210990497987) (lf 9371954918371161129118)) (node (node (lf 4093878299) (lf 3211535) (lf 4093878299) (lf 4093878299)) (node (lf 105015642841239) (lf 16644186232) (lf 105015642841239) (lf 105015642841239)) (lf 5167996997) (lf 61029942616135)) (node (node (lf 11208532131) (lf 3522871) (lf 11208532131) (lf 11208532131)) (node (lf 1548349) (lf 139650862661696) (lf 1548349) (lf 1548349)) (lf 1761367) (lf 131407411962059)))) (node (node (node (node (lf 1597575) (lf 15906726061) (lf 1597575) (lf 1597575)) (node (lf 15369281699) (lf 3342663) (lf 15369281699) (lf 15369281699)) (node (lf 139101174472861) (lf 126458467762266) (lf 139101174472861) (lf 139101174472861)) (lf 48934106505241)) (node (node (lf 139273) (lf 1153051262549885104) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 3391869) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728433) (lf 15101304989)) (node (node (lf 84628054144109948558278664) (lf 70926889590881) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12953460911) (lf 13422878792) (lf 12953460911) (lf 12953460911)) (lf 99135164195684672269221896) (lf 123710025179297)) (node (node (lf 2214846487) (lf 3490073) (lf 2214846487) (lf 2214846487)) (node (lf 12953526455) (lf 102265856147496) (lf 12953526455) (lf 12953526455)) (lf 6376005711) (lf 1071983720075411622))) (node (node (node (lf 188423) (lf 61030076833871) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 3424599) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705583) (lf 128658296356966) (lf 69823216705583) (lf 69823216705583)) (lf 15101272265)) (node (node (lf 12013723795) (lf 141303956054201) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 139269) (lf 1417261) (lf 1417261)) (lf 15235375299) (lf 52232909938767)) (node (node (lf 7969822190145161576584) (lf 141304224751809) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416606373) (lf 16912539772) (lf 12416606373) (lf 12416606373)) (lf 8560226109437932765320) (lf 15369789635)) (node (node (lf 14966579351) (lf 3195173) (lf 14966579351) (lf 14966579351)) (node (lf 106115288604825) (lf 119858981978166) (lf 106115288604825) (lf 106115288604825)) (lf 14966972615) (lf 16712016103))) (node (node (node (lf 237573) (lf 17114718383) (lf 237573) (lf 237573)) (node (lf 1384489) (lf 3440993) (lf 1384489) (lf 1384489)) (lf 140200551866527) (lf 1558297154291458074)) (node (node (lf 1237015) (lf 141304224522429) (lf 1237015) (lf 1237015)) (node (lf 12684992677) (lf 14362001413) (lf 12684992677) (lf 12684992677)) (lf 43435608825923) (lf 140202833862863)) (node (node (lf 102815008776339) (lf 3350935) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772698647) (lf 14362484822) (lf 31339772698647) (lf 31339772698647)) (lf 129207314784459) (lf 130307497681061)) (node (node (lf 123708011454623) (lf 3457325) (lf 123708011454623) (lf 123708011454623)) (node (lf 105016045559963) (lf 136351925076026) (lf 105016045559963) (lf 105016045559963)) (lf 15101206729) (lf 9150634525732254580904))) (node (node (node (lf 253969) (lf 17248936113) (lf 253969) (lf 253969)) (node (lf 128104447402149) (lf 3309933) (lf 128104447402149) (lf 128104447402149)) (lf 96718788228421268288241712) (lf 53332555816989)) (node (node (lf 118209782161559) (lf 141304358887647) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819243183) (lf 17046683653) (lf 12819243183) (lf 12819243183)) (lf 127008023060679) (lf 53332690051105)) (node (node (lf 6241361941) (lf 3326223) (lf 6241361941) (lf 6241361941)) (node (lf 855785096552530070) (lf 17046839422) (lf 855785096552530070) (lf 855785096552530070)) (lf 7315529805) (lf 1612349146718330918)) (node (node (lf 11476983971) (lf 3440955) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860077) (lf 125357748158536) (lf 68723570860077) (lf 68723570860077)) (lf 12617996333166656798742) (lf 1071986469458690250)))) (node (node (node (node (lf 873787397950718084) (lf 139104127639757) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369347237) (lf 3457353) (lf 15369347237) (lf 15369347237)) (node (lf 1564735) (lf 139652607492186) (lf 1564735) (lf 1564735)) (lf 66526963769369)) (node (node (lf 1187977) (lf 991333) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 3539325) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595480224) (lf 16980353181)) (node (node (lf 84628054252200188107194376) (lf 141304359002361) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12953460905) (lf 14630838362) (lf 12953460905) (lf 12953460905)) (lf 114912455614661) (lf 141302345474257)) (node (node (lf 4228112411) (lf 3244315) (lf 4228112411) (lf 4228112411)) (node (lf 106115288719529) (lf 119858042454056) (lf 106115288719529) (lf 106115288719529)) (lf 7449731147) (lf 57731273498665))) (node (node (node (lf 1237127) (lf 69826438291535) (lf 1237127) (lf 1237127)) (node (lf 100617059377319) (lf 3359067) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115691405487) (lf 136355146301546) (lf 106115691405487) (lf 106115691405487)) (lf 14564270233)) (node (node (lf 15944596496403) (lf 140754200232120) (lf 15944596496403) (lf 15944596496403)) (node (lf 4094042157) (lf 10200743941) (lf 4094042157) (lf 4094042157)) (lf 11953940561512599404548) (lf 69825364451359)) (node (node (lf 50029859676187) (lf 17249018081) (lf 50029859676187) (lf 50029859676187)) (node (lf 12013838485) (lf 10201735192) (lf 12013838485) (lf 12013838485)) (lf 1663051) (lf 15504007331)) (node (node (lf 35736342749209) (lf 3260711) (lf 35736342749209) (lf 35736342749209)) (node (lf 9150449853405433495704) (lf 128655075131446) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1712209) (lf 136904835915945))) (node (node (node (lf 630813) (lf 140203773485263) (lf 630813) (lf 630813)) (node (lf 57728185999399) (lf 3391845) (lf 57728185999399) (lf 57728185999399)) (lf 9371810785588751548590) (lf 122610379350219)) (node (node (lf 47830836387863) (lf 140754468700348) (lf 47830836387863) (lf 47830836387863)) (node (lf 1433647) (lf 15033171973) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 122610245099679)) (node (node (lf 837756402579759250) (lf 3547567) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1396146674501730326) (lf 15033573472) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 129207314768067) (lf 128108474179749)) (node (node (lf 7084274890716363292816) (lf 3211569) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911276699) (lf 117660629778496) (lf 105015911276699) (lf 105015911276699)) (lf 14564237461) (lf 59930564976683))) (node (node (node (lf 9961593105864873607174) (lf 15906709681) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447385737) (lf 3482023) (lf 128104447385737) (lf 128104447385737)) (lf 96718788228420168508112928) (lf 12839492374438441746460)) (node (node (lf 118209782210711) (lf 140754603065566) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452267) (lf 1187975) (lf 16040452267) (lf 16040452267)) (lf 127008023109831) (lf 70925010214945)) (node (node (lf 10537361557) (lf 3195157) (lf 10537361557) (lf 10537361557)) (node (lf 1515577) (lf 105563317338136) (lf 1515577) (lf 1515577)) (lf 14832738507) (lf 131407277777123)) (node (node (lf 15235113123) (lf 3375425) (lf 15235113123) (lf 15235113123)) (node (lf 106115557187757) (lf 138551887888456) (lf 106115557187757) (lf 106115557187757)) (lf 119311441649815) (lf 1071985919098699946))))) (node (node (node (node (node (lf 548899) (lf 68726792478797) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 3547567) (lf 55528357437477) (lf 55528357437477)) (node (lf 16980091067) (lf 126458199326806) (lf 16980091067) (lf 16980091067)) (lf 999917878962077846)) (node (node (lf 1433735) (lf 15638077617) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 3449251) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389105) (lf 14832853197)) (node (node (lf 7896026205551422750854) (lf 2105473) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1450033) (lf 12214255623) (lf 1450033) (lf 1450033)) (lf 8486466157489704943750) (lf 106390194929469984315408416)) (node (node (lf 14832378013) (lf 3227927) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136297) (lf 125354526933016) (lf 66524279136297) (lf 66524279136297)) (lf 14832738501) (lf 131407143526567))) (node (node (node (lf 565253) (lf 16980484301) (lf 565253) (lf 565253)) (node (lf 30239724216359) (lf 3359055) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356211759) (lf 138553498501216) (lf 35738356211759) (lf 35738356211759)) (lf 14564384921)) (node (node (lf 1543675923) (lf 8658034745) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 3473791) (lf 129204361715875) (lf 129204361715875)) (lf 5033746499) (lf 69825498701915)) (node (node (lf 119309428007063) (lf 141304358969569) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466515) (lf 15435874311) (lf 1466515) (lf 1466515)) (lf 119311039013061) (lf 8302034753247350751392)) (node (node (lf 10805829783) (lf 3522847) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297241) (lf 136350717116456) (lf 136901614297241) (lf 136901614297241)) (lf 14027448523) (lf 66527500738601))) (node (node (node (lf 110512261243017) (lf 17114718443) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875298467) (lf 3178845) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200686117047) (lf 139654889193596) (lf 140200686117047) (lf 140200686117047)) (lf 136903761928345)) (node (node (lf 10268876947) (lf 8658067517) (lf 10268876947) (lf 10268876947)) (node (lf 11879686315) (lf 12214902838) (lf 11879686315) (lf 11879686315)) (lf 15369543875) (lf 123710025195735)) (node (node (lf 10404368998033204142098) (lf 3162371) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103366442500260) (lf 12482723857) (lf 103366442500260) (lf 103366442500260)) (lf 12175256455500821782594) (lf 7315726437)) (node (node (lf 53330676293661) (lf 3457321) (lf 53330676293661) (lf 53330676293661)) (node (lf 11584834534455803985946) (lf 109963645616186) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 114912858317001) (lf 136904835899593))) (node (node (node (lf 1286277) (lf 16040960233) (lf 1286277) (lf 1286277)) (node (lf 89464347790445215167578120) (lf 3424615) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1581121) (lf 122060556427418)) (node (node (lf 84022336846697872777953286) (lf 70927023595583) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3154468903) (lf 15436128358) (lf 3154468903) (lf 3154468903)) (lf 98531217785703672605851654) (lf 9371954918371161194702)) (node (node (lf 1286173) (lf 3260685) (lf 1286173) (lf 1286173)) (node (lf 105015777091735) (lf 15704342545) (lf 105015777091735) (lf 105015777091735)) (lf 1053962173398212802) (lf 1062975421309026468)) (node (node (lf 2617548835) (lf 3424567) (lf 2617548835) (lf 2617548835)) (node (lf 855787295844155546) (lf 128655746220096) (lf 855787295844155546) (lf 855787295844155546)) (lf 14497120404) (lf 1630363545428901930)))) (node (node (node (node (lf 1597573) (lf 15906726117) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 3162439) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953559197) (lf 139652339056726) (lf 12953559197) (lf 12953559197)) (lf 66526963769431)) (node (node (lf 1695919) (lf 1071986469257216176) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 3187075) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744801) (lf 139103053766813)) (node (node (lf 48930482233367) (lf 70927023808609) (lf 48930482233367) (lf 48930482233367)) (node (lf 11215908654132681342992) (lf 12885426183) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 57729796874311) (lf 123710025212065)) (node (node (lf 8117414157133615939732) (lf 3408153) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023577) (lf 138548666662936) (lf 66524816023577) (lf 66524816023577)) (lf 1695823) (lf 1071984270166999206))) (node (node (node (lf 1613957) (lf 9298226494919463764140) (lf 1613957) (lf 1613957)) (node (lf 56628540137507) (lf 3342673) (lf 56628540137507) (lf 56628540137507)) (node (lf 34638576148527) (lf 136354743648356) (lf 34638576148527) (lf 34638576148527)) (lf 136903762043081)) (node (node (lf 10134659219) (lf 13872528070709319761976) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 1105925) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235326147) (lf 53332690001951)) (node (node (lf 7969714099905612644488) (lf 141304358772929) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824099) (lf 16643981319) (lf 12550824099) (lf 12550824099)) (lf 128107668971721) (lf 9445746396616225063072)) (node (node (lf 12819095707) (lf 3359011) (lf 12819095707) (lf 12819095707)) (node (lf 12416524441) (lf 105565330604086) (lf 12416524441) (lf 12416524441)) (lf 13893198023) (lf 136904835916005))) (node (node (node (lf 237585) (lf 16040911055) (lf 237585) (lf 237585)) (node (lf 8486322021408760414342) (lf 3342687) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 105015911309471) (lf 51133398212635)) (node (node (lf 10537345173) (lf 14020102025498287898684) (lf 10537345173) (lf 10537345173)) (node (lf 11879686309) (lf 12885991488) (lf 11879686309) (lf 11879686309)) (lf 15369609413) (lf 123710025162959)) (node (node (lf 102814874558611) (lf 3227907) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366442385556) (lf 13422362641) (lf 103366442385556) (lf 103366442385556)) (lf 129206509478091) (lf 128108474425541)) (node (node (lf 87046201075363972919820304) (lf 3195179) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1414163272302936090) (lf 125356808634426) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 15101206735) (lf 16712016041))) (node (node (node (lf 1679517) (lf 16040927441) (lf 1679517) (lf 1679517)) (node (lf 97318121824421) (lf 3391851) (lf 97318121824421) (lf 97318121824421)) (lf 35738221944865) (lf 1810525)) (node (node (lf 118207768879251) (lf 1720445434923302974) (lf 118207768879251) (lf 118207768879251)) (node (lf 91277957943850287122169894) (lf 16644087928) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127007083520195) (lf 9371954918370892693662)) (node (node (lf 6241361947) (lf 3244303) (lf 6241361947) (lf 6241361947)) (node (lf 105015642742935) (lf 16912449553) (lf 105015642742935) (lf 105015642742935)) (lf 7315497035) (lf 61029942616103)) (node (node (lf 11476967587) (lf 3178809) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026797) (lf 117661166649416) (lf 35738222026797) (lf 35738222026797)) (lf 1540282755513507910) (lf 131407411962027)))) (node (node (node (node (lf 1335443) (lf 139104127639781) (lf 1335443) (lf 1335443)) (node (lf 11611218085) (lf 3375433) (lf 11611218085) (lf 11611218085)) (node (lf 16980091053) (lf 128657491050586) (lf 16980091053) (lf 16980091053)) (lf 66526426882073)) (node (node (lf 270353) (lf 1859763) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 3416479) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 139103322218701)) (node (node (lf 84628054252200188107210772) (lf 70926889590849) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751766697) (lf 14362001415) (lf 106114751766697) (lf 106114751766697)) (lf 99135754527523827993837576) (lf 123710025113761)) (node (node (lf 4228128799) (lf 3522841) (lf 4228128799) (lf 4228128799)) (node (lf 12416639145) (lf 105564391079976) (lf 12416639145) (lf 12416639145)) (lf 7449747535) (lf 1908841))) (node (node (node (lf 319495) (lf 61030076833839) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 3473751) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216705567) (lf 136354877866086) (lf 69823216705567) (lf 69823216705567)) (lf 16711950553)) (node (node (lf 12013756563) (lf 136904835801273) (lf 12013756563) (lf 12013756563)) (node (lf 3288703019) (lf 1187845) (lf 3288703019) (lf 3288703019)) (lf 1017924579749298371) (lf 69825364451415)) (node (node (lf 7969822190145161560200) (lf 17249050849) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416606357) (lf 17046683655) (lf 12416606357) (lf 12416606357)) (lf 8560262138234951729288) (lf 15369789603)) (node (node (lf 14966841503) (lf 3162407) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184553) (lf 123157516910646) (lf 136902151184553) (lf 136902151184553)) (lf 16040714439) (lf 15638257865))) (node (node (node (lf 368645) (lf 140203773485287) (lf 368645) (lf 368645)) (node (lf 26940786663433) (lf 3490145) (lf 26940786663433) (lf 26940786663433)) (lf 140200551833775) (lf 12765570287955624935450)) (node (node (lf 30238247673875) (lf 139104127525053) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218149) (lf 14362386518) (lf 15906218149) (lf 15906218149)) (lf 47833655337027) (lf 140202833862815)) (node (node (lf 120407194820755) (lf 3449251) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638307581975) (lf 14630469649) (lf 34638307581975) (lf 34638307581975)) (lf 120410416439491) (lf 125909316706469)) (node (node (lf 106113677893785) (lf 3440943) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399648923) (lf 138550948364346) (lf 103916399648923) (lf 103916399648923)) (lf 8265082710607389065360) (lf 1925227))) (node (node (node (lf 385041) (lf 16040730801) (lf 385041) (lf 385041)) (node (lf 101716705222823) (lf 3342701) (lf 101716705222823) (lf 101716705222823)) (lf 96718788228421268288241696) (lf 68725987057741)) (node (node (lf 100615985488019) (lf 141304358887615) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040468655) (lf 17046741118) (lf 16040468655) (lf 16040468655)) (lf 118211393151171) (lf 53332689952801)) (node (node (lf 6241624093) (lf 3391763) (lf 6241624093) (lf 6241624093)) (node (lf 828762948696850582) (lf 92369177608216) (lf 828762948696850582) (lf 828762948696850582)) (lf 7315628109) (lf 1612345848116068390)) (node (node (lf 12013854883) (lf 3522875) (lf 12013854883) (lf 12013854883)) (node (lf 68723839311917) (lf 126457259802696) (lf 68723839311917) (lf 68723839311917)) (lf 1540282755446259734) (lf 1071986469458690218)))) (node (node (node (node (lf 1089541) (lf 139104127639725) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 3490121) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356244535) (lf 125359358771296) (lf 35738356244535) (lf 35738356244535)) (lf 66526426767385)) (node (node (lf 1319057) (lf 1024101) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 3359103) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933327044768) (lf 9298167940976811278492)) (node (node (lf 88520954929301) (lf 17249067261) (lf 88520954929301) (lf 88520954929301)) (node (lf 7084346957107568115856) (lf 15033171975) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119310502125765) (lf 141302345474209)) (node (node (lf 4228112407) (lf 3277083) (lf 4228112407) (lf 4228112407)) (node (lf 106115288719513) (lf 123156577386536) (lf 106115288719513) (lf 106115288719513)) (lf 6375989319) (lf 66527500755017))) (node (node (node (lf 1368199) (lf 69826438291503) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 3391835) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115691405471) (lf 138554169589866) (lf 106115691405471) (lf 106115691405471)) (lf 16711884953)) (node (node (lf 1243008891726479364) (lf 136904768684216) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7315267629) (lf 10201636888) (lf 7315267629) (lf 7315267629)) (lf 13490495683) (lf 69825364418639)) (node (node (lf 50031738724379) (lf 17249018049) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685090981) (lf 11274616849) (lf 12685090981) (lf 12685090981)) (lf 58829979623499) (lf 15772442819)) (node (node (lf 53328528793625) (lf 3309863) (lf 53328528793625) (lf 53328528793625)) (node (lf 1531963) (lf 136351656640566) (lf 1531963) (lf 1531963)) (lf 53331750412361) (lf 128108608430249))) (node (node (node (lf 9887797121271134814212) (lf 140203773485231) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727112241161) (lf 3424613) (lf 57727112241161) (lf 57727112241161)) (lf 9371810785588751548574) (lf 122610379350171)) (node (node (lf 47832447000599) (lf 139104060407996) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288719403) (lf 15033475168) (lf 3288719403) (lf 3288719403)) (lf 56630687899719) (lf 140202699612367)) (node (node (lf 981871590655615122) (lf 3383707) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835849238) (lf 15301640209) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 981897982156300482) (lf 130307497435301)) (node (node (lf 8264866511433774596240) (lf 3260721) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 105015911211163) (lf 119859653066816) (lf 105015911211163) (lf 105015911211163)) (lf 14832672917) (lf 61030076604459))) (node (node (node (lf 1302673) (lf 17248919761) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 3252619) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421881) (lf 15101305051)) (node (node (lf 6715326495144419672198) (lf 140754603065534) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226791) (lf 10200743943) (lf 12819226791) (lf 12819226791)) (lf 7896134315035445444742) (lf 106390194929471084095537232)) (node (node (lf 12684861595) (lf 3227925) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558569) (lf 109961363914776) (lf 35737953558569) (lf 35737953558569)) (lf 15906480331) (lf 128108608643271)) (node (node (lf 8338730055520019054755) (lf 3408193) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115557187741) (lf 139651399532616) (lf 106115557187741) (lf 106115557187741)) (lf 122609976533143) (lf 1941613))))))
set_option maxRecDepth 524288 in
private def p2453518 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfec5134cfb860e06ec1f6846f159a24fc513c3ad09411bee3d788b886e303540cd810d021e089c1158cf715ca2b545078ad106e22ad40138021000a2ab403e896b12de25244a88cd3142222bc2758a8b0b4b145c274c95b143d0dc61138357021e04340cd80550002334450e8959151222bc483847119a6227444d8acd12922b845788411133205140a384e915d2205c46d42e78442035417385a50df608ac56283710f42336a33ec63b11710dc6562819b021e043406a8055156a00940108aad04da27044e3895f12b228c451e8a6315120c846718aed115e227444d8ae115e219f4513807d12d625244d48cc9159a073c1ca890f06e2111c57a4cc9920e072456e869310422362513c4e30bde168c3b9467d958a0c840cd80d500b2015c02a8ab5000600045568ad501d2260c4c2898706ee25244a68951072a291c4cd89cf12de2b340a3829700fa07242a18a270cfa194a37dc5a503360b9c66483c50442043c08680d500ae015455a800300022ab45728cfb158a08dc4db89b9137626f44a4894d12a2254c523899b139e25bc4c48147052e01f407485430d6a1bec6828cda9a0f2b340e48adc9a0b1e5c3d38ae10e621e3c3c88831109a134c57a85ef11e6340e51a8a8715491bee02c8055004a008413689c1138e257c4ac8a3d1512194c6718aed115e1bec44d867c99f72b94110810f021a06ec06a8ab7155e016455a802700422ab406f8ad519ee1e5c67c8aed0df3333c56887a915c21cc43c787911062213442884d315ea1be44278091153e257c50b851519f601f44b58949145217140e48d01959a33fe1d68cfd927e22ea37cc8ed11e6241c37c88b90c562b7267dc5bd0b7e2b74315893d0da61cb267cc7970f4e1eac5708ad10e6213d43c84cf795aa2b9455a8027004a00840028aad04da27244ad8a1f141e2b44668851700fa13ac4b78cf194fe28422d2c22101aa16945628cf119b533d656884df0a2d33c6190889d11362b845788cf106ed33ce41988ec99e30e5456681c915ba1a4c677c82119db24dc46c4ce98d6a138c2f74cdb99c62bb24efc4d30ee5274633786528b4b01540cd800105ce33244e8814704b20f14087810d01aa2ad40138021000a2ab406f822b15aa2b944ef8aed0b4a01f44b5896f129225446698a11115e13ac5448959143a145c66ccad1141f13d44e6c6230c09169606f8ad504562b9412c82e70442043c08680d500ae000c2748ae9052e1ce44e6894919a622bc5408a8912be256454f8a1d19a22b4427a8ce90f2a23bc42b8af489d3037c56a822b04b20884087810d01aa150c66d8949141e13a44838471159a16945688cd1142e257c51e889d11362b845788411144e194c3378ccd90422382513c6a10d4a180c3108adc8b4b2b5457284f5113a2b8439887b10f2113a62a18ad515ca0c1c0028aad115e2a04544895f12b2289c54f8a1d19a22b4427484f519d223bc57a8cd90b4a33b46668acc99db16f449687b719d721344494ce98d421a94303862915b9277e56a8ae519920f1402b8ab5155a333c56889df00fa25ac4a489db19c20c3a4efc057156a000c4ef8ce1052e2734673c94913b60c3a668c027004233424efc543060e06ec02a8ab5004e00846708acd19ae277c4a989ad039e16fc352851b142e286c4af8957147a2a7c52a8ce70df6194a673c3ad0dfe23bc3398af515e224a4672c4110941274612c82e70442043c08680d500ae2ad40018aad1332266c4cf8949129a254c4b689851372274403e829719b62b146658a6312be2a046718aed19a622ba671c32107360dda66dc9db04b20884087810d01aa009c01080df04562b545728cdb15a2338c5768cd3115e2a244ac8a1d19a1338e66b8ce183922b743158cdf8f6a337649e88b899b7276c27a8ccf15da334c4578a8112be2a7c66b8ccd19b320c43db879299af015c55a830e99ab104446d4cd393b6015c55a8471061d334628b85930a35333e27a862f0c0933360e4847115ba31943148af50da2181a665c00300022ab4074823709c620d43b94cc980ae01540018001028a0a54663c99f14f22742662caa114c5330e49386451179330626785dd069a103c65fc40d00e5329e2be8ca6997b18943014cbb85be0a5265cc7650ec616244128072995f16dc6574cb785561ff265ac303109e0242659c8450ff932c640087e0995f0c0c0484cad924a23f2655c73d003932a65318aa11381329e2bf88d887af0f5c3334ca588aa114c0484ca38e6e2262650c853193f247c47e4c9d86b21dd464dc9e9193329f45344c97845e08c4630cc610011325622a86e51209324e0ad86669923134c2dd4c8f81be0d6a646c22b06b1322e3f5889899131ce444c4c878d1a01ca642c40b18d9320e1978331003932063fb87fd05b215fc0394c7f8c62181263ec96d12c7017c4a6896298f708fc1824947928e002263cc73f0aba1fea63bc73f0e82007263ac00900be251c547896098e72a04638caa113c531be4af84df14c61dca636c81f103a01ca635c55b18d31b7c3324c6786460fec1f24c65886623b2631c4f50c01318603e894b152225b262fc96d00f931765508a8098b712bc25687f498b303d43024c578f120dea62ac0cb0bcd314e26385e698a303442f34c4f975e31361c68b929897312c601861917dd312e307861317e53126602860f183d) (q (ReplayFast.packedGroup 6 0x22f26a5c39b127a22f26a4c1bb155e139456e81c9159a0e84494844706ea0de424f832b05e609326a3c62b074a0c846718375047a1184369860284f30e940dd84e515ba07245668929088e0de424f8279117533f63cb8cfc9a8b1ebc45f4d01804a00844f1895f138209a467087971a01350e4948cca9a0f1e5c3d18ad10c5e22e449e893f1a0d350631788b89a7f0724664c93f1599284e2208c6692a71f3c67c44e58c561392002cad50006043c086819b01aa00045568cc9158a03a44c4895314260014572889d15c234f63988d3b8642226269cc90f1a631a9c4774d11839224446888adc9a2f1a8430146fd86420e541ba44e58da2180a002cad5004e00940108005155a1dac69b8ac11a621e844af8269113a298c4e389c915c21dd43bb895912b6134c2d08a89143e273427288af1a2e146c37e8adc9a6f2adc557801f113a226c5708af106420e5c68d821b04720d1c1a584170832032c039801d099e20ac39a87669a6b09a469989c0999333245608d311a67257c4f183589a63009401089c104d234ae3d087ab19b22b92694c91115e9332655b801f06b2278c4f3895f12ae2a045528cc90f2e34a45728d2b159a227444d8ae115e21cc410d83a908221d8c1a7882b105a034c0394d2f863a1282696c6e30dca0242695c1c915ba348c57a89111a2323bc3508d109a5333243cb87990f3e2b84568889b15e2349e266821b10421da2692c8310f1d348e3688d118c42180a664c1bb156e007c4578907113a226c5708af1043633245668411075212841a7831701a6236c02bc82b00e5000e02b800301be2b14560822101aa346a67bc67f0ccd000e02b8ac1044203540018d1b1589000e67b8ad500ae2b04087819b01aa0d441ab80031a222bb2690c3b7063a0a1a68fc62b19b934463cb8d0493731b9411ac8550121000e3cb8ac10442042468880031a3d01ee410889480072b940dd81c915ba000c3988ae10f4a2b4427a86290c09000e56e846715ca1e5c1108139156e2abc02c8055156a009c010800300022ab43c8878f09a613d427e883115a22144426809115ea1b4c48881b911da117454f83bf12be051450b8999133614544a4894d145226e42e2807b046934463cb822102121e643cf8ae115a2344468fccdb1599347620980729a370c841cb837699ef2b5402b8ac1021e043406a8cf715da34663e78d049a27134c3024d059a0a2b341db8cfc9a0b072456e862b19f30ec445f4cf795822b540848cf903922b7467b82211a0a22745708d131a2f2abc44d8af10c421a4c30186050d9e140468ac4c70bc1344e56a889d15c234460e48d0d15b9343e17e80909a1b18a444d8af1099a1a4c2f04d05941e2b44682802700421e443c784d30a2e28744ac8a89115e24444268af49a172a04684caa1153d33e65668ac1044233e466dcab7155e007c44e889b19f62b84578804b04360ea466d4d058e6211c267dc89d15c2086c1d4828499f32b0467bc89d0f8a2b8266dc4cd08221d9444b8346936f2a2445746f989ba1dca238c89d15c1015e110810f021a066c06a80570df2037c5628cdb158a09643cb822103762adc55787a10f4e1eac5728ae115a21cc43c8878f09de13cc418884d10a211c40488af5159226dc66b82e919d20dec2228acd0392244456e88ed0baa2a7c4af89fd08ea0fcc57889370d2618d43974ce9955e007c673c32d0656007266bcab500062ab403e823712de26ee53f89ba936f1e845728ac50f2e08843d38ae10e621e3c4268af50f562b443c884f308e22b2455b8aaf10a202442f681bb0272015455a800300022ab403d86bf046e26dc4dc8949129a26a44cd81470c96341420e84250372073c37986e68df3015c110819b01aa2b541b88aed0df2338c5624cd3874222ea37cc22106e22bb43cb810f0376035455b8aaf00b22ad40138021155a0d5c11582270df22b92665c3ad11750dc63d08cf915c9015e11080d506e2037c562805719b528464af89f088e30ca4238837a85cf2adc55783a106f21114221809080af0dc406f8ac50442043c08680d5004a008466b837101be2b14087810d0376066c09c80d5156e2abc02a8ab50006000455682e105ce2b240a283291332266c4a4894d19a625b44c289b9115e01f411b8a810b1e257c5188a6300ae33a466581c915b22ba456e847107d60aa404886cd037111c655b8aaf089e113404842e786e2037c173810f021a2844235846f08e222bc540895f13e20f22508cac5044203545668321072a0dda02bc2e10336015c02a8ab5000228c4674814719ce26624dec7b7109a1e4a1b8c2e70442043c086819b01aa01540008aad06e22b140748983130a26244a4894d12a6266c4de8a13028a284466d4cd1874222f2508cac5044200940108a110452334466bc26d138e256454488af113a226c1908ae115e20ddc6648395159933464ed8cd3115e2a044af89f119ae11ac23783c8944f133429d4a1195aa009c0128021000a000c5568ae5046e283c03d82e115a213ac136851709d227221b8cad505ce043c086819b01aa0d5c115822715ca33dc1b88aed199e2b4456a8ae500ae015455a8027004200140008aad144e01f44b5896d12de25244a6895113b6266c508814509d6145c50b895f13e20f24237830e944f0c1c0dd8cd1142e257c4f88cfb07922b246708acd127e) (ReplayFast.packedGroup 6 0x34b456a8aed15ea241c6dd8ac499b3186c66c4da9827236a26ddccbd1b6b1a844778db3954a255c4f383589b5b20cc3bd4da9870236a4576893115e2241c6c98dac9b6313242f04dad86b211dc6d2c9e3154227f26cacad5194a182c562800301aa0d5c6ca8da51b6236ca667cccf1b5936c62338daf9b6235f26d5c9571509369656a89071a5a2bd46d28aed1b562b546d28d2d027224cc5788907158a0e04233847707da0fcc564832315aa2bb465e81b708c60bec1f44da5827224cc6be4999951e2662696c60b11f2180a499c907158a0e042338aaf003e34b457a8da515da24cc56e861b15a2273465e84ed0d4206dc477845f08c62a7c64182fb12be0fa44fe83ed08ed369630e80049b2b182c1c08da51b5e2bd46da8d9515e136e65428a87140136564868d950c0636de4fe86a11af136d630584671b6236ce6c48aec9b4f1ed43e78da715c936c63058109156e187430f8add15a21a4c2f085e5139a180c28e86d30e5e060c0ee4daf9aba2bb43058ab7155e23fc48088b90b721b443728add0122186c4318ad11b5b2b943e98da784562b026d2c381120e369c57a8da915da36945788d951b5727f44af8a9f11de1a8465e4da58c1624cc6d24da98c3a2b7449b8d7c9b4f182c6ae8aed124e369656e861b15a2333c572822b1582368e3e98cf89abb18746918adc9a5b248448e8add0c3a2bb2652cac50702000c0118021023a26344af89e31a5a10741ac841d1322255c500898d12be2a7c0cd8d5d15e23294483891712322bb456e862b1b11329620e8ab7155e015455a8001155a11dc23d83f305c22b240a2899b129a25b403e858f194a2bd46cfc8ef0b4623b26aec99512b62a2c4c88957140226344af8a9f1aba368c57a8d851b3d368e4c889571402365c6cfcaed1b3718946c44d979a0e363e48d8d0115b9341e55b801f08ee0fb444e88db11ba341c5704d2d9322255c500898d12be2a7c4f1819b0272363c6cb8af11b46367c4c8895714022adc5578d931b3611dc20f8ac9064623fc48083eb05fa34b26cdc9191b35368e6cf889b1b4324945764d979b2e35dc6cfcaf51b3b10a41ac4d97920e247c57a842911da11ec087c2e5021d363e0cd83571b1e2bc46cb8907121a246457a8d9b95ba366636889009b2f26444ab8a011b2b04e423b8d9387da0fcc5648d9186460f926c7c99512b62a2c4c88957140226344af8a9f00aa2ad40008aad1aba35dc57a8d8515da36243158add122611ec47788ed05c2168c3538d8d80fa051c4b68d8b9522266a6c4c8bd117236241d88ac09b1308ac6c3c7b515c93616488847b11da22bc18388310f2e22745708821111935de55b8aaf046b23fc48086e50dc608d26aec90708f60b840878cef923e2bd2087c90700aa2ad40008aad11de23b42d1807d12da25344cd81470d4e001649b8adc80070354086810f0006001406f8cef159a2b140dd8ab7155e00940108d7715ba357420e84470886111457a80910d5a35fc57683a11b022bc448588ef153e257c4e0893f113e22ec57087970f92358a6c1c2690f9e2b026c0c3a1126a22ec00f84110642338c1a384a103da09d416787c1043d35fe3568ab7155e007c48788ef154a255c51a889d113617bc5708af109a61044190839506920d1c06580d3043a085400e80730e6a35d6263854b096d35765628d5d159a2b146be89391ae935de5668ac5037635dc6bf8aed1ad30e844a08d689aff35f40dd893b156e2abc22184450122007c2088321072a12841a38377059e07b4137821f049a20842e787ad196a222a6bbcac51aba35dc6bec89b15e135ee2f785a111d535e64af8a9f11dd35de5668ac5127635d62088d73872a126a6b8c31d093d35be564845115e935b620383e499df072456e800501be2b146778d6715d935ae1cd88bc9ad318dc45e4d678c6e352a6b2c3450ecd358e1348ac09ac324f456e4d5f8a2e2b0426f824115c935766ac8aec99df072456e889b15e21a4c44e8cef15c1356e26780729ab30c841cd83749aa725644e34d01956e007c44e889b15c22bc4349892100af237446c84170832015a67ec6d90ab619b2002cad502720354002841d1a022bb467e8acd1aa635564948d549aaf130c2f04d55875a3532680c005083a04e406a889d11362b845788d01159a10446a38d5395ea319c56484330dfa2b126a3cab7003e248c68cc8dd11b6341e34d869d1a0b20b40394d0195aa03540e48ce115ba348c57a4cfd95aa03540e48add19c2139457a4ce1833601540008aad084a10a40a280e913362a444c24a95909a23fa173c69b11b109e654b8a94800b2b54001810d01aa0014576827915ca0b9c1ac8ac519c22b3455b8aaf19c61bf41248445012213f4312860493531cc43d7878c85cf0b9c6808ac085cf1ef46824279800a2bb456a8003021a066c06a805500022ab43b58d07158a03a44c18985130e25244a689511352266c4b78145028e09e41738add0392353c56642e78c56352a13cc3bf15aa1dac13c8af5156e2abc02a8ab5074a346456681cf0d4e33f42c782e7047a024422286fc99fb2ad4556807d107e23cc552895714ce33f43ba4d1988ce07246a38adc9a0f0094010835913c6257c4e08d191582341c1344d498c4a22fa13cc2791a91354617282629a9f0e84557832119c61bf417f824d03da0d1c2428d4d8c4a))) (q (q (ReplayFast.packedGroup 6 0x602c80df158a03546e8805901be2b1400183530336035402a800115ea24945568dcf15992ab61be802700420e2c5608ce3048222ec57287970fa62b442d2cd7709be099e2d28a6a800303540cd800300b2037c562835300aa0df45568d83159a351c4af8a63153e066c06a832119c635646b5844311761e5c6bb8d8715820884557802500421dac670824d143e07b44ad8347139210441338af10002242c6c6c63715b935de3cb822104821f4c5728ad11abf137c3bb4d4786fa285c6b588bb0f2e33d66c38ce1804e008431d8cf4955b3324483805507162b046718aad11de24f455ac6ad15b92ab61208ae5127a2a944ab8a3515ba1ab43e78cf90c762b444cdc4df0bdd26164988af080ab008c010811d131a26444c9895f12ae256454f8a01138e287402a895092db09043c74951804e00940108ce30736088445d87971a8e09a46af8ad0929b000423d4055920e0154566894112522b7457a83718d5a23ba02ac907027211dc23d800115ea24745788d9307e61144564400180aa2ad40008aad11de23b435f86b705ca36321a9c60b0c2e184430a8aed15ba2b44087c93d1b7d0166001819b01aa01540008aad15aa0d4c1a880e9130626144c38949129a2544514899b12de05140a3896d1ba6043c02c841d15aa035437e8acd1aee338457a40599baa04240118021023a26344c88993132a257c4ab895912b62a7c50089c7143a2a2c6cb8acd0dfa111c57a8371121e01626cbcd8515ea365c578891707e611da6a8c86111f9016656e8ab7155e016455a802700421bf422184450122163c36785c50c12134c278851515a10dc655a802500422ab447688ef06e234dc35d82211582354403e4d859b0a35f2087cdd312da01540cd8001155a0d4c1a880e9130a25344cd8147028a000c06a8907021e10746ec837d06420dd26ecc41d15aa000c06a8023004204744ca895b06421bf45458375159a22bc1cb8ce10f2e2b0457a87a10f4e1eac5728ae115a221343988dd789ea1e32087c10f1bab0e446cdcd371581043e0118021023a26344c8895f12ae2a7c500810f159a366c48388ef11361a9c578893b15b9043e483847708f60fcc5788cef120e043c4764dd392da36266c48ad492db0d4c06a8aed12da374620e8d58994b23ac641cd0914a126e647f89b9120125b6576805503360004556835306a203a44c2894d1336051c0a28ad5000603544b68c8306fa32946a64dcf888e35626dac2ff0121360e1be838b1a6a2b02674c95714a93296641893f120e2b341c58ac11ab236d457a88f91979320e0118021023a26444ab8a0114aa338c6ac82ff190618946b54c83920e320c2238941126a2bd456e8af10d4e19cc3804c83920e0efc566847707e62bc448e8c8292db2bb402a819b00022ab41a9835101d226144a6899b028e192c0a28ad501aa182c65283a1117a0e844a0892912da2b444e684ed197a16d467486ed088a0dd2652c60b15da2b546528d6a9abb1ed445c4ca5994a34b66968d58994b0efc6718d5905fe320e2308933836e32f21a9cad5000604e45628933159a320c1a98357194a35745768d831b37336c57a4d83883a10cc6338ac899b7226c66d4d63921e1ac438285978b2e23aa6aecacd004a008c0108d5d023a264c4ac89c719961e5c6c14d5d959a182c6674d47804a00843cb87d31ac5333e1d688bc994b107409c893f15da226c578892318ce2bd42198ac89907000c0cd8109004600846528c8304420d546ae811d131a26544af895b153e2a2c6678af51b362bb4680837115ba245466dcaf1113a2b842088d4686e32adc557801f115e0dc43cb8cdb0091366e6d38cca999f366c5768ccf15ba088455b8aaf003e373c025837112122bc444e8ae119f72084349841111c10dc6457879706e233ec5604ccf921e333a6e7cdd1121e373a6e8cccf1b9f343456e4d5d9aba2bb46c4c61d0c3e2b745688d0d913a34345704d5d8c163622641cca50006320c699837d070a0e245608aed1a6b1f3c45d4c83994a035430581111a6a2bb46418d5d15e9320e3058d3515da22946414dc5905201ca69ac025004222f445c83b70f2e34d45604d9598e22702652c003033603540118021120e36541aa8ca5023a26344af8a9f12862b746e78ccf80aa2ad40008aad11de23b435886a705d63632652c96d15a2182c65289cd09ea2b941158ac1199e0edc45f4d95800636546e24dcf95ea248c4948af11b9b226c5764dcb823a37265458dc794b226526e2cd33071224fc5764db5804e00843128cbd19f2181435087970fa6134c6d0c8ef15a216945544d338046008408e8d331319365606a81111b2a2bd44948d5d15d93656305890719053296576861d12862b72641cdb50c0525b630d861f15ba25045764933958a2b54001819b0272035455b8aaf00aa2ad400f8001155a32946ca8933083a3384213841f15ea2b240a2899b129a25b403e858f1b4223fc48086d10dca2b74048861b05fa2b441f589cd09da320a6d0cd5d1b4136be6628a5092672b1456a89331b5e370e57a8d5d15da182c69188b915ba186c3e68ad09b5f119c6e18daf15d9370e30583811b7937065688dbf8f9a22e26decaaf197a22e435086050b6a36cc4778da9921a244c5788add0f9a1ed4349850109561782499cac515aa04e46d4893315e2226c562838115aa) (ReplayFast.packedGroup 6 0x2a1c51a4059995209a2001caa11461000602c8aed0002037c562847100051db611087788b9316f4395405784361f143b140038002037c562805915da000c06a8057159a17246bb8af48b932b3455b8aaf003e227444d8ae115e20c8437e839508221074221844506ee0d241a3809101a6032c0f6821d1afe00740398add098a20ac34d854b0b92163202bc00101be2b1406e805915da000c06a80230042227444d8d3715c22bc4560805715ea340456e891b039204744c88993132a255c4ac895b14aa271c54588af123e338202bcab7003e1db456e8693126e015a3b6c911004600840e486ad023a26344c88993132a257c4ab895912b628c454f8a55138e2a2c2f7837111d6358c457842b196a1db466b4cef9052332620b88da930b106420b898493e3137c3b9494d8e662262002c0cb02b602e2000cad500b22bb406a8ab7155e007c0028ac50642000456686fd072a110c22283770122227444d8d3715c22bc42088349068e034c065821d042a0074039824d0e7613dc6ba476f84361f14399880f0ec500060028ac506422b5402c8aed0006000406a8025004600841c78d37158234ac3b78a8115122a2c4af895912b627c454f89c7132a09b4134811d08d611bc1108d11079635bc1bd476f915e253469445978b2a165a002c05915da000c06a8ab7003e00143b78acd113a226c5708af108223462568c3a91ae12b261d48d2e930b209c039476f87122b5455b8aaf0046008444d8af10ede2bd46808add1236072408e899112ae2804683841d083e23fc4808ac90b721b9419184071a1e0f8a3b7c89d15c2009c01084290ede06ec0e48d1115ba2a7c68686210d26257c56886050e5e285c4c2476f92220e240118021023a1dbc4cb88af12ba2a324c2c4d30b7a1452002c005159a261449c8af0955b0c8c1fd8346930b01646e6495587520c7424b400580b22bb46e68af1113a2b84002890700b22bb41c480030046008408e899512b62a2c4578cef0edf1e5c0108023023a26344af8a9f085234cc47682210ede20c457287310f1d00160e4800492a3293c2d2c07d12aa25d202cc0d500b2037c562895106fa000c2d28aad159a351c4af88bd02122a7c6c68d59088e2bd4222841d06422adc379837112162bc42088d810692060c0ef45a58b4a33241be810907162b0419088b1130a2adc557801f113e2b8431d821b00960d2c1a382890bba034c1688d2d0ed116961be88bf19c61694560838b199116963cb80270042368c3de8ad10b4a2b9250fca631542285a4a8c05901be2b1406a80031a7e363c4a88acd074222ec3cb8021004a338c1108d35158209a44e4895b143e33d24a8c951039236324a8c023004204744c98959138e28744a84d3f9ac22b1469f8cc90042008c08e899112ae28044c6895f153e3564483841d08ee0dc457a891d08a22bc41f98ac89a9f056c336405995aa035402c8d8906fa22ec6c18acd0f9e1ed45608d4f070a2b126c4c62519922adc557838107162b145608d5919c608f430286030b6a06dc048405995aa189402c8d89199e2b326c4c05915aa000c06a8d889b1f35ac5624d898046008465e86050d4222f42da8d9712b2264c08e81c915ba348c57a8d8f085236226cbc8b90f2e181426980270042287428b8dc09b1f134c45c8aaf1b52363a6c9c4ab0a01363e45c8797004e00846df8da09b130e6c56240599992241c56a800301aa008c010805915ea249c48e8add15e2072408e899112ae295465e86a10db61c043398ad880b3016420e80d5085235645624353907a23aa02cccc906a601626c3c39b117d0d4e4838ad5000603540118021197a1a841a94d7d9af226321a9c8ef153e257c4c6811d03923582001c353000534b6411807299b7104446e4cd999b22a32001c0031b122bb266cc269139725744e54235901e223a001c60b00062b3402ac93f199d000e02a8ac5000608d24e2ca87138908d63058d6a800701545628ad5022203546e880031a5a2bd2001cce30736182c45f87970442241c012802100062b0413489c112be2a7c68b88ee80ab2b5455b8aaf00aa336420e8429046a2bd266cc0d51b86044430580d51172369c6de405595aa044406a80550852016202ac05500b3249457a405580aa2b9466c8d6080ab000c5608907045636ea001c60b12a50006001819b01aa016406f8ac506a60004576805519b611c61c8838f15822b34190837d08e1336e0108023023a264c4ac89c7083a0c8469b8ac1196a08841bd4cb5804a008413487970f421eac3d38ae515a22b8444d873115e2208455ac4cd0ec1015602a8acd1afa01545668ab50046008408e899312b2271c66d8ac1072a0c8455b8aaf004a008437e83770886111c222822115ea024413482631afe1e5c3d0830715ba2b942e78cb51125336e1ce8cda9b0b209c6e24ab5956a35f61be839119b62b026bbc4470df9336e190847188e210446be4471868e086c2384ab5920e008c010811d131a257c54f8cdb11362bd457888ef12762ad202ac02300420e3c08e898d1322264c4ca895f12ae25644ad8a9f140229544e38a8b00aa361457a894d1b3633863cb8ab7155e009401087a10f561e9c5728ad115c22134398878f0f1a088412484f304c6024418384591126240c2de85d50d422b7448d8704929b363c4574055920e226c4a68cef15e1)) (q (ReplayFast.packedGroup 6 0x3fa4abce77168a1d245ba8e6f16e21a84337870d16ba3a045b68625113e2d843e088bf06fa0eb41d883b3169a2d0459e84291582072454f8aa512be255c52889e70e020d641ad861b045603545a88a0f16c93a063a48e6f1cff226c5b84e7d813e02741be8389167a189c73dc0d1026d39de3a48e6f16e239dc73cc89b16d939de3a48e6f16e218941cd88bf1ceb1f04739c89f16c139c61d381349cdf020c03f86890d261bb26e2c0a1013e248c6e24e6d81aa344a735c41d11fd39962698e1c9cc3032c1a64e5f810201fc57e806300c22aec190889919461ccc39a82af003a032c07d80b902c2114420383e29cb7027c04e837d07060e3c5a28b3d01ea189c09a474980c2019436886db0d3e2d7433780a30142247c7328e5f1c0a225444883ed0f2e20c44268e5b16ca2d347308b6d113a2d843e187c5080e2d445a08b490c320e344578a81150a257c4ab8a63140229543ba87730e9208ac26981c9168a2cf4734c0f51a5d398631287c10f9a398445e4e5f80c2019436886db0d3e20845b08e5f1bdd399e06883bc9cbf018403286d10db61a7c48f8e270c4a22e44338e5b1cbd399603080650da21b6c34f891f1c4e2d7472d8b4d12362db431288bd11721f343e08e5f10ce3814730c06515760ccc1a088990bce12bc2684e5f91721ed45b287c10f9e2d043e68797117a0df4040807f15fa23fc20e8e5f168a116c1158e610c0a338419180ff1cc738e444c4e6196ca134c3bb895994d225644f483589cbf020c57e836706c6181444c84b30a01396e03286db00c21b4434f891f0146028404f8e5b1122235c41084a11cba0eb45b64e5d913a2d8272dc6db00c20194368869f123e028404f88fb082212723f7c7ef07d539663198ce09caf028c050889311a2223a72ac0a3014224c4729c7b51125394627a87bb0c5e14e2727c62f117d39360e487009c9708ac3ba4e49954a391e54389e69c8b2a94721ca8714cd390640888649c7f01ec5b04e3d8e721fd2645c08100c607bc64582ae9c7728e452c89ea9c73005c00c87429c6f08ac5a04cab95fa2aec39d8caa9c6b235c24e4ce999d22a12719c3b3026d38c60018a809c5f0e6c5a24e2d968a38ae06f85f09c5322f423f808100fe101c6b5845a9c4f028c050884710222242712c41d1ab22d12711c0a3014201940318907126223ac4178e219062223a70fc1f31131387641887729c37244c5624e198d12199270bc3a506ed271e4e38b3d0c7e37ba4e3c9c71bf538561d888ba9c2727c45b24e118f2e1ed47008b649c1f091c3ca4e0d848e1e424e3c9c71c16176c46e4e0b926237ba704c5610cd9381e2128d309c0b247c46d49c7938e37ba701c91f11b1271e4e38de29ba71d0c44c49c7938e18dc5ae49c7821237ec2f680bb00fe2bf403083450196101c20885db02ba04044e38b4c940b2aac23b895d92ba28124e3c1c90c762d442b7860b1ba62d044e386a10d46199c5ac49c78f5201141c5811d131a264c4af89591462271c2f8826901be08846718b449c03137c6ffc8330ee537f635688ea9bf7227c5b84df9839201141c5811c9bef0e6c19083469beb20cc3ba4df3872a12826f8c8310ee915be2b78def913a2db26f6c66f0bd1287650e85169bd3037c6f3c41f06b5376604f809d00fe2bf4068834b025a0c9c1908106943b12e42f4474988ee1c0420e84250d4224045ba456f8ade2d0410087491bb2378c305863b0c6e18fc5a88b5d167a1ea4022889f16e2379c05d85db1bd20d1c2088b4d0716072408e899312b2287428b84df16ca37ae3da8931117537a619d893111b9379e1a7834b0822101c1908b4d16922d141c581c9083e037c1ad8de58236278e4f18aa1131937666ec8de38c4a2d526ecc3b3167a0eb45a6839b168a22dc1be87450c16037c31d863716a22d7402281c9023626344af8a310be217cc35684df16ea37645b24de183f209326efc40708c1252e548894a9bbb072423e4ddb838e31f663e807c9bb3028c050806500c62134675882f111d375616082bb08f915be1008dd28a8f1f9c3f1856f0a8d33d64198cf49ba7028404e889d16da1f3c6e8c3b1051133ae05180a1123e33aa4b0c96100bd373e35088f2929324e424e49479292251a6e6c4a116993716223849e908301f44208973149a29ea6e1c28f05261954329813f0286151429f8c7485cf24e46e08d1d104e0b9a6e0c8dd11b61a746c24dbd816a03fa68ec4151a3936ee2c285810ec136a642882450f1d369e47e8901089632ba686c4fd1a19368600d84fb0f1a1e44428824a9b3721444494d97813e028c5aa8b5d0c561cb26c7c06300ca028c41788949b032ffc3d48c329aff35fc415882d1b0136363cb802d005e2b4c3d187a915ce2b8c6c4c7310ec9360e6bf8829104e36066438073082a23726bfc8d911b6104c6434d75808a04726b8c625181d35be6b08bf70f522e8a6b0c79b0f3a2e62643c68f190d351e2d985a7112534fe42985cd112534de22389009a6710441a44d2f8c4e1812695c6cf0e4904c60688639026134a626087649a330c5c1444d1184720dda687ca7d14393436427878c9a0f10cc1b84d0195d220045704cf5885223b2670c3b31179335e1d988ba84cf099c3b94cb584420dda654c95f146217ba56ec84719592b163568ac1885223ba557c6ad06e2256e68185ee88e3) (ReplayFast.packedGroup 6 0x20c45b088eb0f4a2a7c62e88ae80f72d743be8749167a01ec5b6863b0c4a2d445aa86a312ae2dd4675893116ea182c05180a116ca137c2f78a37147229f452c8a691552373472b8891102238445b44dcd92622dd405180a1013e0204041883110ca23ac47988111226107444a8b4d116e127a675c9310d46182c05180a10cde39543da8831108a22ec44a8b690ffe235c1cd8b451c5628cc51c8a9714b228fc5378aa90caa1f8c479813905160f1420e83e71691255e3128b550c762d44305891d0fd723f441880a3014221345b284df0bde28dc53e8a690ee61e5c3cd8e3e80f72d743f58b7500f6246c5a6889d16c2252620888211c0901ee3f58b75167a2d7430587490cde247c03d8a8914fa29a44a48b550c462d4430488fd1b9a134c418884d0ee62d924a4ca81154228c45428a8714aa1a8c7158701168a07246ec407b923e1d2405180a1129222745b087c300f52526450860b16a219246e68e8d115d1fae59e85d916ba182c33786a7121e1fac3118b5112922a1c5428ceb14ae2964554895699d7028404f870103922d3449c841109422b241be8b4119171eac4574957921e1a9c4a48a87150a23ac4188e570f2e22bc44e839116c21f145a04949921e028c050809f0cde2954552870111d623bc0e48831083a2d3449c8c8a8fd72d7448786a711422cf43058b550c9225245438a55154a1faa4a4c0a3013a28d454285ef09a614d43cb88af113a0e445b087cb16811fae353890f0e0207245a68371083a028404f841112911df606a877d16ea1fac234c6a70c162be4049866f0212189c31f8b5516da243c2f88a33146228e454b8aa114b228fc5288a811552195438086ff06e223ac0b481930b2e20c41768e5700fa1e5c4b888af14f211a44d681ca8fd71df45ba86a701aa182c05180a1013e01fc57e866f167a1fac5aa81050be228c451c8aa114b229445548ceb16da255c4838913169a0e8424f84a1083a235c4798dc5906222424abc0a1013e0dc4380841d03922d3449a895699d7028404f890f06e21c0420e81c9169a10441ca84968fd72cf42ec860b0cde188c3128b5116da1fac4688939169a396c674889d0f2e1eac5b0876904362d023f5cb6d00fe2bf43f58d3b1b7a2262645ce35112131de64187008fd7028c050808115762bf404187eb01f632ac63b8865113a2d844cac82111211fae5ba890f01aa01fc57e8b4501fe39f400b80b30fd626545a4843311de39241ad4995912e35b23f5c897010201fc031846308ca10041f488db0fd60aba3bec60b0e9219bc6458b491b8a188c313862516a22db4746877d0d4a1aa448f890119d622644ca8b650e623972675c07f15fa0db46de49959b9a2cf406a890111fa10744188ceb1d162d340e4891b115e2a245428a8b14fa2a1c52c8a6914aa26543b987070a22046a675c0d515f2024c03f8afd156e2d1407f80a506b627a453e8a690eea1dcc26c8c968efb373459e80d5013e01fc57e8ce9169a3a2c4918b451b7a240447e8899083a20c43be835b16ca27a453e8a690eea08ac5a0841115911df63be8cea99d3072448d870119d222ba746ce7d1cb62d146ecce8b169937363cb879f19d62d926e2cb550d4637347458b4d16aa0354305807f15fa17c45188aa114a22a046e2891f12020db444c8e8d167a040400b80191bb13a36305863d0c7e03b45a88b6d1956246c457879f16c93a2e4918d369bb3072438089071236240447e8b6d06ce213442388bb0f821d0a6e2ca510c160df46e28b4d1bb22cf40e4838f07161c045b68b41120e34d26ecc37d0c7e2db41c68b411bb2086c72e4dcd96aa1a8c06a860b15f2028404f809300fe2bf455b8b45020a18fc09385f116da28cc51c8a9714b227cc51f89eb123e389c5b48dc31d160f241ad83ed07063732745c0a1013e107420f849f1699322e3a48c8b1d062402645c0d50c1601fc57e841d088211445a68b4519162d5408286a30c7e17c45b68a39070629644f5835a9917114403f8afd0c4e03fc6de80b3080e0d341f48c8b1c093a2652c8a569d0f00640ad8e089d0724945b6891f1cfd3a062ae8c7907c219b2737c09f013a0ecc31f8e7a9b5f07247158a639d0a1c024afc9290142027c22389578742127a3a4ce8116e2255c3a489251cf11d267378e8116e2255c3a48b550d4219bc4af8b4d14c62d1473f8b6d1cea028c05088b91176224c305863f0c7618dc1d28831109a2cf45a88b5d16822d940e484df0f461c046d7877294c719bc3a48b5512ae3a04737895f169a2dc43508e7916e2298c4268b651d062d043e788b90c1618fc31d8637167a2d445ae80df0392137c38085f51d0b000c5284e83845639d445c860b0c7e18ec31b8b3d16a22d740e484df0f461c046d7877694c72dc405180a11cea224a4afcb710146028404f8e83168a3a1424f84a111f60fb444988910f2e1ffc4678a9312be298c44d8b6d0f6a1f3c3e68b6516822d441158d5e9d0b0eb473c4e8396e2028404f8447093e0e8473c4e6f9d022dc473c89071d022dc47378e75117539be7408b711cde18dc5ae8919075a2d32740c749010601fc34486930dd139be4838e8092af1d24041807f0dde19fc37847498e922dd47378b7112ae241c4858909121a2d745b68b4d0c6e333a4abc9570e9239bc5b88e790c4a3a0673a88b89cef01fc57e8121015e)))) (q (q (q (ReplayFast.packedGroup 6 0x182c2ed863f0c762cf45a88e7509be2dc43f58b750d5a279c49f8b4d03921c0452a8a57150e296451a8aa90bea0dc456080d51c49279e05180a1112a2da473947eb96e2028c050808100fe24946568901108e22ec44a841d1b1e1ffc3f58a871532233c1f683ad0736116c19188990eaa0d323f5c37d13ce299c3f587a316820e946478b44953f38b43e08a9f16ea388e49288b8953f19bc03d87ed046a19fc5ae8e2d0f822d942f68de316a2137c30680a30142027c04e80810106238c3568b69112a223c49f883110ca2d346fe8733154a2a7c3b08a871542177c51a8a510bea1c0406a81c91c7d2da6356880f16d220cc4ad8dfc9bc71f347204ac584421dda11ac07b0d1238b456287b5014602844228234944f18ec5134ac58f6a378c3f6866f1172241c49e8925127e2d745ba8b4d0d5a2b1454f8aa114a239bc59e86111c992b1649e8b5d124a2dd4356893f169a241c1b88ac51c4610945a2873116923a5e19488989c5b37ec5b04de39d422dc46f187af1ce5378e30587ed0cde378c483871b16ba18fc59e8925127e2dd45a686ad03921c0452b8a591552388c5608d3d1689378e7508de294bf2a1c52f4de3917601ec05180a1112621345ba8de30cfe2d726f1c7ed0142028c449883116e2182c356890b11d618fc5528b3d150e0e6c51a8e2c8fdb01ec34487ec9b2f2a944c8ca871321257e74f8aa68fdb2d5474e8b6d00f61d2403f8afd010601945b88de30c061fb44838d97121624645ba8b4d11fa257c45e884707723a5c07f4de39d3a378c5b64e83927e35723f6c07b0cfe2d7474e8b6d0e922d543018e9900fe2bf404180651cde2cf407f8dbd01663ab45ba88991d2e19b43f68e8311f93ab630180b3168a020c0328eaf083a10cc7568b489d5f180c05980d516e201545a288e3010201fc0418065169a118c0e483811d5a2d241f984771b4a0d6a756ce8707d62264755c7f30cd93a665b88b551d3a2db43a48625197a180407d889f16c23a642598d3a9d531f0445f4a1b950e286a753c62318c53a96723835a9d47032c1a44ea18d1201ea4f6ca0713d93a7e64c87729d3b01ec3448e7e9d37134c06a86089d332aec57e801d19ce328a74bc0190166382274ac7f307d53a4e03f80611d2302dc0ae4ce795762bf46734e8f803213ec07f860892eb177c097407b92ea2d8403d8dee9d1b247c42688fc9d1717bc3b98e57993228da720c0a3013a2bf404185390a7612fc2834e37814602844188833112220445b44a85880e116a03dca8500f61d247458e3716ea240445c88fd10ce38a446d4e37950a1a4c5ae8b590d4e238c745807b0cde3a346ae8b651d1e2d3448988eb154a2a7c5438aa114ce29447208e37168a3a4445e4e418146028404080831cae390444a4e378f2e1f3c71b4e91874e22e459e87cd03922d4430d87009d1f3a2c4c48a849d1b028c0508831112239544088b6510662da2745c931150939f672288ea9c7f04bc59e4a8596e225d47394a31864625324cac61f115d25d6030806512ea1a7c3a480a300f6027c396899516e1289e3e38a26932b226c49e8b6c92eb01ec5ac87490146027c4ba8e3516da265448388d51cae38fc3d687c30f8a247c49c879716ba2d945a88b4116ea2d3430c86a7071a22bc5428a81150e2a845528a3111de39f44cd8b549cfb107403f8061085210945a28b4906520f940af80b30c0526564ba8994944f028c04e8a26932b028c05089949cbf134c2f74e379c6e1dd2708c327113125d6418807b16b21d24051809f0cde208470887d7108e21143998b7516ca38d45b68e3f16ba25d430c8b511cb71f0c55a4e3f926e1cb271ac821014602844988af98f8222524bac6a715f2028404e8093121e23ac5528aa3153e2a1c54b8aa114ce2a1451f8a510dfe1c0471a88af06fa1dd43b986530caa08842c984a70ad6064c2a48a2513f625d403e822916821f141434e358f2e1e7c3b084cd16a13846410883100f62d6405180a1013e02743378e110e621eb44268761112a2dd44838931127224dc5b68b4d16ba1a9c26685df11d62d445528a9f0c322a1c5508a8514a21c040e48b3d026e0df445787ab075e2d02708c07b0e92028c04f808101062d94432891f0e5a38445ae4e1389a61802708c8210146028448f88950f822db43e18b510c321f145a087971c0a20c42088b4d12360e344578a8914fa29a43f5877516aa08ac72f8b449bb31cc410d87b30ec911a621288ec80f701ec234863716d937362038ceb9042236a672c7311131317606f83811c5610a452ece3b06b52626050809f075a33924b7c39b0f8222ea234c46900f5255e4b7807c8fd720c44268e128efb137c2f9450b8f5a1d82234c89b0d262dc203dc60b16b21d2404f809d00c201945ae869f0bb61df403d812d0c4e18f41be8b5516a21a8c2348b75123e1faa234c63f16da189c5aa863d16a20424234890f0cde182c351895706e2067c47582ed10622be40498e570f2e22bc5418a81152e2a8451f8a310ca619542f785990156137c03e8b6512e2142c53c893913122d3456080e692af2a9454f8a87154228d45428a510bde22bc287c50f0dfd142e487860b014602844ab87970f5a22bc5b08a83150a2a0454b8a871542297452a8aa514621bfc47585ef0a1620c444887ff102215bc3a549578146028444a88931042) (ReplayFast.packedGroup 6 0x29e65638a7894b32bcc52c4a4d95be2932521caef148528fe57b8a3e947b2bac51e4a3995a628e2511cabf144528265738a08940f2b8c50349fb958627ea4fbcacb13ed27ce56d89f281232aec04849d9957627624ebcab913ad00ee014803a80632ac4018404d80520132024c0290091012e014804a81232acc0484015802a0242009c013012100460088090803b2c6400e4a7d9622007253ccb090039296659a801c949b2c8400e4a439662007251fcb39003928f6596801c94732c5400e4a2396020072504cb290039281e592801c93f72c1400e49f7961a00724f9cb1d0039276657e801c93af2bec00e4087810e0072042c08500390106020801c807f00fc00e403b80760072018c03100390226044801c807b00f400e405f93f6017a4c5c9fb131501f6526807c92cf29e44b3494f94f2253a004ca7f0011261e53f898692ff29fc4bf49d59522288a4e7ca91139d26d654889b492fb2a444be4983951e260a254ca87095125a6543896892f32a5c4bc40ad952e02b24d9ca97147d26c654b89f292ef2a844bb4973954225ca4d7caa114790bbe50382ee8347281c0d14179940e05e24d3ca0713ed265e5038996934b296452149a394b228e2162ca7d058907ae53e81ea8953282425442ef93b20bba4d0c9d705dd0b164ea82c483d726cc0f54979936207aa4bbc9af03d5068e4d381a292e7268c0d14971934a068a0bcc9a102f102b64bb80ac92d325e4056407d92e601f24b3c97100f9017e4b4805e92cb259402f494f92ce017a004c94f001132de3a08cb6998300bc6604da1802a368264bc037192d3ac60208eb09cc702dc7314e8f802a3a3a6d3c0411b4d360e49c8d829bc71ccc7874985904226126d4c63b1bc535b64888cf4994f0cac6534cb3864635b2275c73d1b510c3e04c830e861b1ce4659420981320c320e5c0970395073e04b81ce839b025c0e640bf804602fa012c025041103a601a80e881cf00d40734233806e08ca11bc037046d139e01c84ea897b00e42734027804e12f2060c0230181171604d85c48b87026c2e14f25875a2ab2767c3a91d9d262605189889b2701046c94e27923e389a6dec03d1b79141e020850689ff010427f45038082140a282c0410a0914060208500809b00ec02645d78146175a18fc0a1063d077604f81dc809300ec02441e3813e078a025c03b009532ee15b8cba83bf027c0ef4caf808232ba07fc03d01fd040601e8100820b00f40824103807a040a128c03f04a1092e01f824a820f00f408341e1813e0782127c03f049d094e01f8252849b00fc12644d1805e134210fc02d043d3b5e04f8ed69c5b15ec7164f238f9222fa790c6171c553c7e2ad86649e3b076c3974f1b8b7216ac4494f19911a16b444a4f1799061c12539ca7d14e53c5668488ea9e27011c09b4a6f952e29ba788c17b09353c3e40c87f50af61d82786c1b107c93c2e2e9872a9e13204c40a80729e0f0a8c1f1496b92d601f2782c54f0fe93c0e16682ae9e030bb417583589dff1acc4774efd83de0f8a77dc6b70bdd1616446858511253be613c8a329def076424e494b92960022506ca7f14193bd617182e106b13bce15483e29de307dc0fa83e29ddf225c39987371ddb0abc1f14eeb8cde1c02774cd031c553b9e16483e29dcb20cc4754ee38fa622fa770c4c10ec13b7e11082869dbb13b43004edb8db6241276cc98d02353b5e0d2817b03bd3b563e488ba9da7156425b4ed1928617544494ecf84362ab2766c4cb0ec132061f583e302fe3202696c8251a593b2e12083729d9310cc1e54ec798ca23b4762c425175d329e123837a94bb199c33282d902fe329c039493381be297475c445f836624ca22ec45f0116117275ec6c111dd383639e8e0c9d73037c30a85f294cf299c5438aa511d93ace08c811703922e7c0228bf29d6313fc2d485b7111d3a6617e82ae8d331a7434d80728d2f1a5c34c80728d571aac38285930bdd2a16249848506e529a60db8460931316142eb48d7924a262446b803d007e02140438ab319c629a46e08411150929a675c88d7165200f401f8ce3161224947608b0504563ab458a87a311fe20c43ba8a6914fa27a44dc88671c0a10442038b11161a37861bf8b69883e0d624dcc9251d39235e7598989124a26e475e82f510aa24944c488fd0da23acc7568e991bc222445b488d70c4a3ac275ec9891d663af40484ec3841e1d8a760c7cf1c293afe1158c9c9d7b1b940d98cbc9d7708ac4ac87729d733acc4c48925109a3a346ae87b511fe1b942fc87931b6b00fc6da4eb790aa3ad622988fe9d671b8c6504eb19b823abe015802f0bcd3ab63178dbe9d3f1f043b44e99911a224c41385d69c5318942f24de190f6175c2c188d8931324942f680a101461fb47018e991d3e23f447f8e5511261f3c2f687ed11ba020403f8afd131238a422d88b70bf60c841bb8de111313a7e49288671d3b189445c4e99924a17b43f68e75880e2372739c4590dca2402720cb31012138fe0d9860892d72a3c4b54e2d895a1582712cc190c762fc26c7c02b031236124c2cae313092da670188dd0832361454fc02b005e17a252bc2351cba2db251ac45106f5279e49a89888fd7247447e423580f61a2403d8b710cfe2d7411a890712322d3444f8b610f82332a11ac07b0cfe2d745b887ed046a2d943a4866f153e)) (q (ReplayFast.packedGroup 6 0x426639d873d14790ba61ad82e906b9135e26b85f2a02724fc8094d5b8bca179c0c68d5a997f3db465f50978eb61d742c64f53912e3d4a84ac4c920a5424e009801500794246422878e9a57173c695508f8c0a16d46c9508d8c3e1854605508b899e142a844c6bb11d5415625c9054a10f1adc60250858ba61cba841c31b0939420618d8890a0ff2084609507d926e237283dc11b132e28ea53aca75101541e60ed8728a0ef148425584d0a0eb19fc2f2495193e22b4a361c9510d8541c672189f09a0b20ac682409f813e41c23a4c02b005e1a4c2f5409f813e028c3a4872ea0e71a4c2f25071813e028c396506f8b7a1cba631c62918c541b63da88bea0d70e2c81342eb85ca0bac135506984d609a415d830ea0cf0e2c0e4847aa0cb08943ba5063895a41862bd84d0a0bf25f405f505d884a408280fc7b1203d416e31d904ca0b3135c2f75057838e05d43805055817617a2829c6230bc1414631385e485c70b8c13549ad8d1217920e6c9ad03992ace3238ab2a09f15ec335495f907a13744af8352a09b13342f3504b81aa17c2738c0f50c6639c2824c9af14a1411e21288eea08b18ec8025037a06e1992821c80f0ec141063d6873110421d8a81dc675207540fe195903d8e82226281dc13f0ca940e60228516a06f06c433541cb839626b64b389ac8ae71c142b98700a06b09243ca5033879640c64d889fea05f205c46f502d92722d2a815c99114a940a621b843518bd409e2129022a04b15e42eb502387e640860e48476a03f1cc455a501d830e04da80dc19f032e046a80cc01313f5405e0098a42a0172efc8058b8ca02b26c41e54fad8cee3eb2809c7c119a5404618d8894a01f20cc61b500d8b7e1c12805c6a10d5a3ee460540238c4a18fc5c04021804600840008118a01313343b45007969e401626685e0a00702ac2f84d7b8d7e35ea663c6b1198d400646e88db105a321a6ebc7b71bad3ffe398873318423ff64198c229ff71ccc3b14ff983ea0ab27fbc9e515460d6c4778d1781aa345a7facbed083e2f0a7f9cb7515ee360a7f8cfed048e182436c8fde9fdf18c427a86049fdb091c27e8fde9fd7025404c826c998f165c37f4297828e331c14b4fe98f822f8a7e3c3b91f8d3f9e317853a9fcb1d0415087f69fc7037c5bb4fe1835612727efc015002200fa7eec04504d53f56398880f1fa93f6e399881b0ecd3f66022851a9faf1cc47eac7ad0ec53f4e27d86489493017c524867a94bb237452e88d89fa331b446d4fcf8b6238b27e6c9a707953f2e51485c29f9321143c649a7934e2aaa7e3c63311793f163d78d889f871a8406a8cbc9f832d8c5938c7c9f7f1eac5fa4fbd8c363eee02281c902353ee63138fb781ea180a7dac229044a31827d9c6270bc13ec64b08faf8ce23eb62e086fe9f5736ec2eb4fa981ea0dd211bc26d04d6079c11b4fa7845637d27d2ce890dfd3e8e4fa8a411b860f227d0cd0311d53e7e4ae8aaa9f3b137c7454f9b8f821d8a7ccc3b911813e5e219835a9f2b2a8c4754f938b6e13fa7c8c4c7096d3e3e21b843518f93e3644b8374858b1ed445d4207840e0fbc185828f05893e2e31f83a7117931d60a18c749b1718fc6c54f898136025c3824415882a1a7434d8c6d1a3a236a7c3cc1f180a1a8c6094b5996b20054008801313e5362e1dc88bc828b362c0a242c5900a0b1220ac8d911ba10546364f85865609327c1c1cb129e26b26c5cd8b18bd3e067c08f8318221adc6014f838d4e1ab46004f819852303c3518c1c9eff0a743fc4f7d8bce12ac3024f7b984a19cc60c4f798dc61b9400a4f778b5616d429c4f759e9e12cc3024f73883e0fcc23a4f7185563202293c5270a56223a7b7c89b14853db6069840f06913dae06f85f49ed33da45c9839116f13da61c4838716ed3d9e5de880117713d961c8804504d93d8e614867318393d8661987a717553d7e0d581de9ebb34b40398f5b899e1d9a122c2450f293d661558f090fed3d5e78487f49eab023c2d88f538ffa2a841564f518f4e33a27a7c041007a18127a6c1b502093d2e0e487029e9316d42834f3f9d8a3cfa7a3c42508662eba762c8ef1e7a3b127a2cc41100230ca7a1c1b102b93d064e38b609e7f2f145608bac9e7b10cc4774f3b81161bba79cc02d00560d2a79bc7410dd70c9444c46e78dd602343734f35811202143774f3390da21e43fa4f318e7e2262797c1b502013cb671d835c9e573cac79686190c3e2e12796cbf30c3a2dfa795cc25171a186c5fd4b1d897e14ca588cb1d16213ca60da81069e4f1cec3c64f0f864a22640f98346840b0d241a78325043d013604e804c83d7088c102829306ba07ac4f44da196722e4c1c08b7696730e2c1bf8b78966b307c30e8b869663307c3398c12965b2e0c06f8bb4963b2c74601861717092ca62f3818b0bc12c163a4868716092c9607d837496430b1c3fb4b1d8c1e18745c04b19949a183c00e4b1593e619cc5264b01802e0c9c5804b11984a302c3088b8c961b00b4015834e9613010401f8794960b19743458aa100e52c060658afd86960d2416a821e95f718ec3dd88be95e7107c1bf847495b7157425b4abf8c762ace3e388be95431fd416687fc952f07241c5847c9523107c1bf822b06b2369423a4a8f98b61ccc267855f0fe92a1e39d8da094ff242c6fe401d95ae007253ecacf14f9) (ReplayFast.packedGroup 6 0x1d2456190f7130a43b23a4c00f001600345698a0912a22b8c3a48ac704c2290c757860b21c243a456588af150231c46464ad392a22b8c017802d21f12b2e007800d00160984521895115c643a43a48eaf21be2b3c563802d120e245c48d891114b22b7c57b88211fae380c504870921ca23f24a8c00f001a002c13087eb913a290a2c9c5930b891d26007800d0016098452190df159e2b1c20f847393ee446c8764261801e002c006801f005600b41a583b314460d348708ac704c22bdc2398a59080e430456b8acb0e922b7a239c00f0016003423987eb1d5e1ab488b47eba1be2b3c4868ac70852003c005800d003e00ac016834b0766288c1a683ed1d5e182c8708ac1154a2aac238895d08ee072456f862b1c562b5a130ceaf003e00ac016834b116a437c5678ac700d2003c006800b04c2107420f89f711fe3adc4808b0d108e0abc0d883ea84c3003c005800d04c211ce860801c84c3003c005800d1d4a282400f802b005a0d2c1d98a23076227ec757860b21c2437c5678ac704c22b7c320846b15a50986007800b001a3a945048ac7003e00ac016834b076227ec11590e10766288c06f835f1c8e28044f58dc7069a0fb4757860b21be2b3c0e4847308ee046c48c826114b2254435087eb21cb20c48724ea59d5e3a9488bc63715bd3a9656390e11d5e007c015802d0696430456b800f001600341d98a2301be22d488e8ea514020d341f690df159e072423b891914b2445c746511d883a2a5288dc01f005600b488cc4070699431e36a90c6a22f1a844a8511592623572882c0d52209444e15d8474a223189c2f3510f8f721e3a886c2a907d5167e2cf8772a2170c0c23151098552114c1f54db99b7211da883c6bf09b617ba882c1bb025d440e0d38106a2030bf41f550ff8232278c1ae50fd927e1f3446050fb907225aa573cae721f31eb46c450e9805e00b43cb87a121d110e621c80db06b543de017802d21eb1f143b450f38d4e23bc32a841d02720f924fcc94f13f12b2e56584330d5a25423a4c6370e9143c61a5847f069943be4f6835c92a318444a850e381ca17c286fc00f001a002c86f8a43001e003400590e321db226c52c50eb8c12188c28050e99b122b9a873c02f0056182c2f350df803e00ac01690dea1cb08ac8708c9ca1c7007c015802d08220d32870c01f06fa3ce286fc3ad069543761fd83e2a1b7199458a50d9886e3bfa86bc441125e43563658900a1a729e4212832913ed434615487f6803f003c006800b003e290c44b802f005a226c44e8a5915c620843b350cf836e06c41f350cd8daa3282865c1b30259431e36b80909b1b23f4586c85510a6024255cc62b128325046674ab1912e2a7e3c687838f222144125401fa182007a3b6c0f303c111b61dd88bc803f007c31b8eae803f00bc015801f0bcd00a609b8133034e078200fc60b0052007c57b8ad715be002c006800f218e29645868a9f0cde1a2431d89f315a637ac50484df133628cc51b84711366326455286530a7a1db42368907117511b644b800f001a002c3cb8e8b1bfe20c4236476d912e003c006800b11d620c4419846d947a01ae40887f480532b5c00f8af715be002c006800f161a3abc31f860b14460c841d68ac718ba2b3a00fc3230016003400790c714b2247401488ff109a002c006800f218e296448e802911fe20c456b8a9f003e2b7c5868a0900d606d4757863b0c1618fc5698a23133628ec4f6846d158e1e0c06f837d07620d7411589fa88db182c569899b146e326426f846d11760de43cb876c88db2b4c26f860b001e003400583a513f63634745406b95ae003c005800d153e431c52c801f123a00a447f85b908d900a656b8a9f0016003400790c714b2007c0db802900d611b634486e880d706dc047832108b5007e3f5884d06462b2c48e890100522b3c3f58303083a2b7c586866f15722ac4007800d003e002c504806b13e63abc31d860b0c7e2b4c51184df133607242388a550e02211c4298aeb01223e8c22c846d12662b1a586c00f001a002c35086ad0d462bdc03589f2805311042238029161901ae492806aa18f431c44f8ae280d7003c0358cad15ba240442a88530ac20244864c1af0cd9431e44b802f005a1f043b24b0d875a2c32862c5b10cd500a62088067001e0034005833300521e0c51150c18c4a3aba3c1c91d15962b1c007800d00162c3445e84110c162b3c20f83810f061a844a888d70039254606f835b13d6268c7154783958e2c342088acf1596107c48e88bb117a003c006800b0fd62404181845b011a06cc4a8801d0c5e18243c1850092a31fac41883810f2e003c006800b01be0d6c4f48c991d1a1f344a88a088053247445e802b0052002c66190c10c663ca409690c383560782860c7eb12020c0c22d81b3035204b285fc9130d5a3cfa85ec6210bc9206640d881900e542ee1d990b981a20d2285bc06f00da20ba2f9c5f31caf395c3bb44e3943e1462235c22b01be137c3d180451d7228dc51d8d53132e27b4135811b08d60d7a270c4e109c6318285ac417083201ca859c1530cd542c62ea8538a15f12ac28350ad81be2e42855c3e505960faa854cd9107d20bec78150a784361d8a852c1ab03b9428e1cd8ce306e602bc2278100a14311441f1509f96ba004c0088a4c9f931ce47e4509d87360dca84dc1ad01fd))) (q (q (ReplayFast.packedGroup 6 0x170a655c6131f3901960328b610e621ccc3e08cab0ea61cdc39a89d9046a460606585e89957028c05080810106223c44a892510c90196655823500ca1d148c08f410e821cfc06589d8a30f32645538a7ea30318ec8bf85e8995708d42f09181014602840408083124a32ac5b087310e661d3c3a99186995708d42f29189019632aa8c4c065046a1784257874509a21f348c089251262179405180a10102018c04180cb13b21d04417918790ca223a8c2c9311bf5460e0ad866aa30322e411a80650f821f342f0917f895e13428bec4af224945ee20e88eea2f3000c4cd51778b861c128bac0d10bc942be29c90af0a7545ce21d917102fa319a8b8c395069145be18e888ca2db1f3c1d288baa2d7101c19183e2a0c3316c8305169975a2f647d38bd2a2cf0ddc034837495e7107c5799031a0620f228b2c2ab0ff545761a58347031245728b1c323068e4586201840500e5457e192873706960d1c3b18765031216248aec2d900e5456e197833114f145663de8cf8a2af0ec41d98048a2ab269455451538c2a3e728a8c7370ecd453e31285e0a29b162c0c68072a2970c8c85c514989ea283c6eb87931e4e03bc39e803ea28f0bcc44741458cb6194c0ce816f028945162ea86350e49450e3dc9141847e1e3a89fc44b120144f649188632277112447f5139968a004c008801514f144de39a873714f144d60da80fea2670c941938ab0a26323b46cf802f05ca317a897d12d17d62444623512d9212245c5f6512b97d62f5c5b48bc09ea70c9c39c832516120c841918f5309621e343ca87b9049544a62ea89430e5d202e02f8a771015449e06580d302bd43168628666a2432cf400980150022288a88fccbf06b20d6c11580df171132fe6468c068017002c65f50b5801642d2849c00b212534160058d049033002c40c4fd180163f4220ac00b0829356e0058d5a94bb002c52e5001801640027f6c00b1fd93f7e0058fde9fe3002c7f84f5d80163d727acc00b1eb13dc60058f70810f002c0434f3580163cd27abc00b1ead2c160058b04810b002c042403d801600f2044c00b011100fe005803e9e9f002c7a7404180160102584c00b16113dd60058f748d33002c34c4d2d801634b234bc00b0d2d32060058c809e13002c7844dc1801637026c2c00b1b090b9e00582e69aff002c6bf4d1d801634726c1c00b1b05321e0058c869973002c65c4073801601ca636c00b18d932160058c84a23706340c083e687af446c503912107ae18ec3f543d7a23e0f5c46e91271262290a893d11b2247227450343d7a23e446c1eb89d9224544962c484d0a247209c6c784d10bd1448600583d713b2361400583d7223e17842c4911b09a21794020803b0312237489088790a71448643f83d6a23720841eb50f98d6e23aa869c63d025d2ac60058ab09b6f15ec2af4d2f860e0a0a558c6251e9d0f5e0058085007a010404489d905ce445c53e8a4d223e236446f8e03120e24c41f68a3f1486434c55883d70dde34bc511838f039236dc23b43d78cce0f5c860c17f02b92ac600589d905ce29f451f90d32182293401f8041010e00ec04489f30d4e23bc5528dab21f21e5c190911b06720ccc1428ab1140e1e6450450d38852434a88fc00b13b2021c044911f2236281a88fc00b13b21a6420b8dc112621faa88dc00b0646225c410911b0d321a2434d869d082e08742af8cb91b822214799911d85660b6a88dc00b11be42d419d84cf0bd1445e3498ceca1f322bc44d8a5921ca0c8453e838314f1430600590c0a1ef177c2ed8532a1d30b2415650e5882224e4872882911b5439649c841121ca2372873c1830939439600589d90d3143860c0815ea1bf1ce43ca50c786920d341d8821ea183182c7a78b189f8b0e5c10f4f398d5a1bfa757c92111b13a9606f811680571f340154d8d8c8243f265ac7cf11812c3639c885b21a12b8e42b88fe92db247c47f4261835a04020d1c7b912d900ae32088b8803f1a8c2f7400f8a021822006c1410846068a005c00b001e003400f802b15c609841cd87ea95ef1afc1a94aef8936221424b4aeb81aa32d2573c6b70be12b7e2e7888a95af165c2e24ad388a223fa567c6b711dd2b2e48f8900958f1a8c2f8495189be17ca3a4c9291175007e00f8f388b931994048c5b90fe900be0cb819911dd00b6482886d120100ae007800d001600bc52190ed001e0034005802f148600ac016874910423f5c04890df14f9024648382611236244456f8af7219a2b1c22b8459012111ce0ee872c80cf047428c81bb0b9100be03382610056241c017800f001a002c01690131d3e1f045678821117629641d28919121a2b7c57b8ac708ae11648638d8c80d30bfc1264067805e00b47e2402b80ce2bbc130801f005600b41cd834a80cf00bc0168ae7001e0034005802f005a019c3b3882121d9019e873873315d6437c567876b001e0034005895113f643848748261003e00ac01688af15022a34684895d06960d341cc8a2300ce2bdc419846908e5019e007800d001643840338ac7123e43b2033c3ed159e09840348067083a114422b845908ee106c04881c9219a2b7a563c261003e003447f8901161a21540da8ac3849a0dea55dc92d088e23fa4a8c261003e00ac016839706951d2641090f684c3007c55d802b001e0034005802d04c2290c4a88ae3069a) (ReplayFast.packedGroup 6 0x11441b947ed8fda2d545b284df00f62d74306879700c62d843e28ce71682382c5a283871ba22dd46f888af122a246c5b88b4d082238126f8c22b151232643bb4def8c1a266a6e8c07b16ba183448786ad115e45e45404d258d5a2cf62fa8d0306e11fb60318b6100ca1f043e287ad16da2d0467387ed06fa0e441c38b3d168a0c8407a8d450ece07b48b347ed80c62d843e087ad16ca1f145a087971a4a17b43f68a1c9a8b0c8407a839906ed34960318b6100ca339c3b3820100f62d745b68619167a0114692822b1c162d12692cce70146028413489c11aa6331454488af120e37c44484ce780c62d84410809381262dc211ac7c119fd027626385e88127226c5b6809300c62d843e480a1013a08d2513c0d113b30ebc1a5423584363742049ce791682024c4ec8b650f2e018c5b08e5316ea34945a29013169a08d46a283a71bf508d603d8b5d12162d04032860b0c7e189459e838b039208d46738898846b2d040318b61144e2d4459e804516aa08d403d8b5d00fe006426381010bd2356405d841d023a365c1b84dd58202338a692c0930f2e2d044ec8b6500c62d845138e5316ea0d446ea80650102020c692883113521e3c125801b09fe18947134dd5846a01ec5ae86a10d5a2d547148625117e39dc65e4d259682024c4ec8b651ca62dd403d8b5d121623ac55284711c4e182c31f8625167a38ac5aa49d980c62d843d087a316da289c5a84093812639e24e4c1f70495024e5a0806316c201940408e270c4a2d546f78b650f5e349426987911392131c049824b03ee2262049c06316c21ebc032878d10621e44110807b16ba289c5a88e6f167a186c0228e0d13b202947298b7512161ab453f8aa515522aac8098991138a3a244ae8b4d03920e2c08e870104d2375404949c980c62d845a08e271bde2d943d780651a4a134c3c880810eca07b44e4824a9a4b2d047138def16ca018c5b087af0c4a2d5403d8b5d144e2d447378b3d0c3601140328e5316ea1ab4749851709721d9410089c9168a0e147b58a3708e2354c552826914fe088469249c980ca018c5b087af0ec239bc59e9013169a27244348f13873622ea4e4c38b00f62d740e4806500c62d843d787650402289c5a8861b008a08d43c7822104d217a44e480bb1b8e0472749c07b16ba1ab48d24def80c62d845138b510c4a2d5426f8e6f167a028c05087c11bde2d3449f90131176224c5a2837d106208ac06f87791c5f43bc5364def80c62d843e08a2716a2137c7378b3d008a08d403d8b5d014602840e4838b1d262dd449288bb112620c43b98a6b1b8e37bc7174e9380f62d741c581c909be186c02286ad1952263450b811d20aa145a713c06316c23aa40318b610f8239bc6fdc06316c2028c05080810106388c6fd8b4d127e1bec44a8893101e21926fdcb7500f62d74485837d1682018c5b08a2716a22cf40228235010201fc04181c907362d146f7898d1a1246cc5608b590d423a4a6f7c07b16ba018c5b08a2716a2186c11a811d023602ec06f8e2916a936a649f8f989ac324a46c54a618c1e2b1a52bc1ef043d27e620388de87f327e41fc4a1d81a217a24e3c2ab0fed2606068834c91af08e41b9456f875e18f40688f1280c7018c8db8b3c80c7018c5ba874500f62d744c08b650ade29842748def113e22745b88b6d14ae237471388d71b523b045aa8b5123762d046b0861109be01144e38a1c9bdf018c5ba8dfb123a37ba2b7c56f1bf52ade22088fe8adf018c5ba874514ae389c48f88dd156e15bc8ddc89d16da17941a088bc956f26045b291bb16a21e6c0318b75123e1d1452b88d90ffe389c3a584b9156d46ee8dd863b1bdd46ee8dd806316ea388c6f751bb8f9a37ba7a0c92319b52ade2f08f410bd126060318b751ca637ba049c07b16ba024c55b86770cf2253c4c080be9ca72494729406380c637ba4f3c93911c1018e0318b4d113e279c5b84d9586ba36541344ac59c862b128dcccd11f8e03fa8dbce6f1bdd46d631f906c857f0afc161847ca30b15dc2ba8706a01b03ec05c46b18d62403284ec321213939560f6821e80c7018c705c32100ca2262031cb45230a2d040318e3716ca382c6f74e3786fe1e74115877514da27b46ce4e0b9bf6018c5a2918516820dfc214807b16ba244c73788ed167a2a947238c8f16aa189488a406380c62d946fd88311caa37ba031cdfb1c1638da030c07f00c2018c00b82ab02b9018e040806313b2056c15651b392261a9c56051b1896214028c2d1851bdd46be40888d8a30b46147604e7f94a21c1204fc6ad0c22323c71d8f6a80f7027c5b6807b1cfd027e49e809ea35b1adc4cd51ab802e057204fc07b16e2027c31b8e78a3530e0c1af4f8586ea3e141bc4e53814602844268e52a34f137c8d2cca9142d468e06a8d58a34307d41f5519f81ba1b042f84d7b800634246bd519d842a0d32749c0650cce22641918e92a337080413443f787ee11d28ccc323069901ee49b807aa32f10a464751958aba199203dc07b232a20845b051959bde18dc04f407b91b21a0c03d5193837e1c028c8c4b30a01463625985069cbb0afc23a406580ca2db48c68e5ca31f0dec13d8374a31b46345b887350e6e2764065918f0e9e3a842f4518f8e621ccc8c68b710146028404080831042223c44a891f10c946360328e78a317056c1f451899456)) (q (ReplayFast.packedGroup 6 0x8541a5526790c2218c7ef5265831a17a27bccf790c11498e2288904a4c3212c189888ea4bf3294381525d864e0c9451f525b8ff21fd40fe82aca1f720ec87d4cab906632aa92cceb711fe214c7ef5257819a0d2292ac24106ed494e442887905b54946207840d00e5493e714914f031249362c48072a497199c33281530aaa01ca924c3a7074a0122923c6250c013c1e2048f06a48b1f4c31d83a5117d490e1cb832122b949069208b7d07062de2920c38f07122eba852c72f214a1c9291fcdc1246648ea91ec63b0f9a388a91dc8db11b21a6c85a4e7d906639f46fa523987920a2c3fb5237841a0d1a91ac8dd11b248ce41390b4a46318dc4a04f938f1e3e4c3c842a7854e004a757c6931d5d48be43188fea45b341446f522b91061ca21ffc3e9035e057a1fec3ff07fa01ca914c40b081201ca913c53f18f93d6e6828f5aa44b48846e0922388121a62910c91f1ce9444e1a38e67069939761618e5c85830b04889521f86fe088c6ce521d82be01cc0d7840924370a7c1f1521986fa0d2a90bc8491096004290ad2150e7e1d044fd52158fea1fec17e8849203145368a68ba10f4230aa8a6c7990f4e2e8a030c0612299455e0309156a2bb01848ae516380c2458a8afc06122bd42d603090b4a12701848494d0580c2341240cc06110313f460308fd0882b018420a4d5b80c2356a52ec06114b9400603090009fdb01847f64ff180c23fc27aec0611eb93d660308f589ee301847b84f5780c23d5a009c061002500460308010802b018400a4f7980c23de234cc0610d3134b60308d2c8d2f018434b4c8180c23202784c0611e11261603089849b1f01846c74dc180c237026c2c0611b090b9e03082e69aff01846bf4da780c2369a68ec0611a39360e0308d82990f01846434cc180c2330265cc061197101260308048809701840254caf80c232ba039c06100e531b60308c6c990b018464250e187d20f8c0d790e0a427306c5678c46a42301840408011002a004c0208792a41f20443fc520d80c21a2c3438072a4171a8c4cd520981a2481e0c385e4a40b0e3c30b88ae8efb184c3be400b87320344005413b92ca04ec4ab52038e6a1cdc521520180c242d446d91ff85ae0d3280bc061002a405a720c0610dbe1b8472051fd91fe3a4c1bd51fb8b12162c2f451f980c2086c85387650b1245728fbc5ff1e9947d666291c2a3e72edc1158c20a3e310a41ad51ef927a3ab28b0c06122c1002e03090b90696002c8f6c2d5031a106a8f5c2d905ae0d3a8f4c06118da1fda80cc061002a4062750c06106ee1e44750878ea3cf086c1a551e58302409a8f1c60323c302bc07f4f0d836e3c328efc42908662fac7928bd6a3bb13742df8518a3b7225c3c88f270602092a8ecc5e50bd218d426851d780c21a4434a8072a3ab1a1c33551d3885223c28e8c7fb0fea0bf415651cf80c2004c008801513ed472e3fa91cb0ff1473603088471eae1fe447f91cb8e82472617d82aca38f44bc62151c580c2133480287610eca2ca42c582d700e5470e11587a30eed32d61db893f196947062d784b10abd46fe00d8559055d46f600c8100a377218c4825027835a409a8dbc18303b946960db91a4a3631eb43c751a5835e199a8cbc15307d145f66418370a2f31b548b2c85311f9450e3e88894a1d30c4444850df81f2021285fc5a72049428e219836081d703ac04250a183aa1ca284dc23b050942663158600a11709243c7506b906638da420cd09135e23bc475865305da1674420505d8afa1582813c0b302b9408e03089011d4223f27fcc381083e37427efc0610022424a7e0c23d06e53ed61d283eb03ea09327ccc4571ec93e46371885d11f93d9642f88fe9eab214c7a8c061002600540088a589d4306cc6574e938602020273cc0fd0c05020603080809cef01843728f790026004489c803f007a0dea235c61508d539be23390be9c4f0e347134e538702465a674c61d19d12c961968b249c6b01840be807288d70dfc23544e180721382713c61d1ea1383601b8fb499571e7c6554e0b8652428a6fdc91320d537c6489905c9bb724648134dd19232408a0e5c09703952b965728fc099d30e3c6744db59046422a673c5b91ea92dd63d58f6496e321448a142458e7a09125b6c74122c92d9642b90de96c318848394b5d865242825aac7351f212d4617c8ff8969b16bc8d847538ea645f25a4c1ef21d12d06059909a96131ce484c4af980c2004c008801514111fb603080130022005453e426181660982050c061002200540098b0881272e9c1208c36810701846da408180263f7a03fc4cd0bd101961ca844706e5018e219835880c3018c5b0806116a21334673806316c201845a880650f861d8203dc991138a046c575826880c3024c673806116ea3a84701406180f62d740508b4d00c62d8471a8b6d1236339c3f68065010201fc0418b4115f22a046848ea111be101c5a4904708d21a84353883116b219943338e2d095a01843fb4b4180c62d8471a8b6d19ce01943cb87ab214e2d0257cc07b16ba02845a6891b0c32339c0318b6100ca22bc1c680571681279e1978898814707046ed40a199ce279c49f89e700c62d8405180a115f1279e6738b6d11362dc42088ea113cd1fb63f6806316c2019467387608fdb018c5b087ed0f822db23f6c06316c21eb43f64b458652) (ReplayFast.packedGroup 6 0x418c33286a111f21c4c230845d011e0bfc37786271a360ddc1be817511de2a945558dab12ba22bc5f48c2520422e320bacbd9188205d4622536186420d2a9a3c62126e1365e6cb86689a974d1c8d293731a96119418182f526d24d849b74d4b9a964dcc6b4931aa6e7352c9a391a526e61194047830305ea4d2c448893f26354dce6a59347234a4dcc9bb85dd26fa1bbc2dc85ab09124c6c3e7893f11220c6c2408204a70320cc479937fa0e22a929bec4430db218949bdc01126f33d4444d9016a6ef4c6c668c93f19a14dd636c801500223d3a9b9d31b0f9a418c33253718c0618047ef80fb09ee01029b7d2d71b2f4ccc2f24d4ba34a4d1c230936905ea0c0c047845d083a365c9b08d4b26354d8638887131121365e350934b0dde4d844488907128a38a43e687cf0f6a02ec6c9860501aa03d49b68c3f17d6311c61c8ba9184e2e3c5fe8cf30716186c6cb8eb2a6db227c9b5cbcf17c630cc5d08c1f170e4d3e9a79046a6d3023c9b3ce2d0cc94d9625584fea6c730fc4198c38a6c34d2c44888b112894d1e98e92d7035e4d1c36f88fb11f21b2c9a58a4926bf0054008935d9ea24d6644f8a06a6af0ebc1a4534b8a5216042eb5347a5ae06bc99986650af612b49a353499e9e3cd2699c3211a654d1686088dea66702c4999531f80de01c420d531da63e46940099349268a4d2c98e53458e6e1d749a2531da6924c7c8d2801325ae0f5417a8303263a006c9ab9358a6b7084416d53598f9a22442c084d0a6af22cc787531da6924c7496b5349a63e469400982fb01064d2439b875d064a07fa9aac5f909fd4d4e0ec8072a6a333cc9a7cf9f1bf54d3644f8c46a6934d249a5c741267d4d26045801b002e4b5c0ae933300de4d1e99784d0a68b0cbc17f82a503fd4d0e5d08c2b185a2ee46798e451f4d4d0685a88dea67f0c0c17d87f6a67b250c448532d836e06bc334531fa63e4cb4295808d002e431499985e4a6770cac99580d3042201ca999c17d02b94cb6046931f011e4cb4232832b08c24ccc3ae84cf26554ce62d98890a66f312c5fd8c0b0c1a3092990d307188a4c8462353359a1233ca999c08d263e006c00b84d100de05748624d5f981e30ec6af8bfea663311c61f8e7d18714cb698f808f011a005c36f8665218a15342d9815d02fa4cb4997c52b0bc94cb600d84d10e6e226419588fd125a116a995d25126530e541a35321922a30a298fc32f19460cbc00d931f0f9a1344038857b0b02387c9905327913e3802992cc472647227c61953218cca16e486283d5065e3c943e7808f063e224445983469c0330b46028c2b1c022fd298fd0c5263b0f5446f931ba62e4c3644d930c891312242438890a60f4c649838c42a63324244878c26a38f0eac85c512da25a471a98bcc2f113e310a807d00f18794c56616883318554c4e4958724a6232ff46068cab187d4c3e622889b188d4c3644e8c30a6173114984c89d18654c1e4858c24a60b227c6175303863e25144485301845639f297fc3b1246d4bf61d88346a5f7311c60686ad184d4bc69788c04a5f330843568c06a5ef20cc74552f598161ab461252f3989230ba978c6ad183d4bbe33483d511bd4bb639e889893cf1cdc4f352eb91363d42974c3230fee204c7849197a2c2465a973c1b3035a0faa972c1ad0166041a971c1371e460132970c42f0862317a96fc21b07520d3a96ec7310c0a180c2da9190a5b706fc38081a102354b6611488370ee94a660099298a10b250c84251198646446296bd0c51c5a19aa96ad0c50cd638b42f452d39092212c7ef52d19122222c17882c70f8a0c7a896d12d17d22434622525780e6494492b509b841a426a967c58724a14b363e291f8a5971a8c30785eea593215c48252c78dc61b9489c52c591320c941938040a587225c1a552678e6203fc93380170f1a1e543d9824aa583189c8ba52bf8c4e4aec06885e50b0e1a6485a92bd842e0d3a95dc0d122214ae639887b30f1d31d609f8c74a56f0bfc12552b18dca4ac28a4c7b72291047e08f91e0a56b1cf439d8a78a567247c91f52b18dc60202957c7310f624712956c1b106520fac78682cb055d366607a862d0c0e366447e8459195d4aae42a896ca55308f41bd52a78e261c342f052a5802a13dc7bc510f909a443a951c55d0fe94a8627d8040a537072461442c185824a6a94fc73d0f2a213c4288012a53b13ec3ca5233941e44be07d926e94930bd4448417597da182c5d58c330f2e1a845b98af517222ffc022912f132a2a245458a8d040e371c744895d0c4230a437681c91ba233a4325811d0ae605d4524512f97da241c897891b18521c2483ec8d9246641f294dc1b70b720c0c94cc011002a28fa160c5b9036e0c0c009426d85820c2c136529781f6182294ac44501060c841ca84431fbe0dda949c84f10a23f7a948c89311160b4c18f528f909a24b4481528d8aba4742945c321072e3b2a944c4fb09fa00440205287830a0772942c0150022004c00e528386424a061cb9254a4ff4844050877f0c1149f648d87eca4f72f7448d8c029fdb09247f68608a4f3029c07452778e02412432a5275881e077a849c85510a6424a2c9c5170b26146a939c321072e3f02938c073099e1782937c73d0e7600f26e4c391008a22bc6e4811899b30e440228cd9115d49b62d484fea4d718e48eb85e4a4d3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fd43fb855b05964d2c1a7848908b6123e44c8f37064e021223fc0190aba413a1b1c069098e0d8a205c68500e50d8e20581b702ea01a43ae874f0cfe13342ef85d906c611fc3d7848f0dde37541cd9360891f06dc36c88990a0218141b68dbd08ba0ee47e3848f25c511fe1b1817500d219fc20581b70eba161c23f86ef011e3754995846088ff0d8c0ba867f0d12177c034840b0eba161c36c934b036e4e7c9c8939921e20c94043846486c705d490685d90bbe1a2c03484cd0cfe102c0db875d0e9e19bc47c86df26964df445e8363089211fc243801322390d8e44c8363036e14b422d537d91f623e40db86a10f2e1f148408a49009a430c22d80130022427c80b87ed26fa33a45114521864a0c9c7a7440b82ea148420553ad85ea09fa9afc18b031a0d326eac08d1ba916b61cb9360881716b40ba85df00d21d743a785871a7611749cc90f105820c94205531da4a24b7a8e4c30311f916b60ba80690e9e4d7c33f91c9269616b444188fca393483434593ad08924c748e453ad890a116c0478e2d27594ebe708815ca6bf115c9af53ad91324eae748866ca74f0c841a6536987324d829afd1c926ba2262205cd4b0cd901a60ba8069081606dc32e84c526d2316c2dc8014881705d4205868926bd4e5e0d981af010a0cb405c440b8b0e418c9cb84d080d305d433f920d081601a40db93a3274e1bbc04785ab0b724dd423053a9a4a20d229d3c0690db206dc0ba858720ee17649d186051fbe0c0c33f934b081648343e6937522fe22641b6845ca73f11844a28a4986062922034d3a30f9a4e8c9cf81750b0e176420584d100361f3c3da806900aa118422e81b319c54e969d28c2712262faa9d2c90d12162f829d1c17527431a2498d539f82ea023c7169369272f00648275375927e42029b4c1750b0e1a24268935f8f9a4c6a6eac08f08c9102e0ba86890cfe161c20581b711f223ec36f934b2636292400a87bb8f9a1342296c8991c220c94043440b82ea102c290c019095a413a205c48502ea1a242ec85df0d1619fc2c384d10a5a1484300840b23924c6c3dd8dd5125223f42d9866d1cc605726eac45b03c24df49ae88990e8638e40fc8dd4a6bb0cac1968088a65f309c3078c0ca63b24b44299080a39312147168011209f0b043364485811a06bc716866c881705d4345808f011638b4336815d0f6e398a160c181035e05720bad31d02ea1214160874f267e102c26391a523924e6c044904ea5df0f6c44c51c98cce0f744a6440ba05e102420583d300e615ec3fd504f8f82472278fd16106990b0624282c111be102420583d5209e01ca160d2ef234a12149978f1f273605d498e8797058212fc830ca07113e2962160d1a527361a8420e906320c219ac41885b905820f7c00a87fb1472472439c8af911e62a9472189f115624a12977d1a5090a4cbc78f939b02ea4c7447c88fb18b6418483188d9261a4bba78fc48502ea4c7418182fb267e3c7c830889702b615548b083e8a65f46942428175263a46546498667010e281c04483d511be227c7a850618ff20f7c3354f1f8606316c0434485890a46940ba874f267e1d742678f1f20c14726008939c9e3f46940ba84850e9e4cfc98e875d099e3c7c67388f911f61b2c3fb934b055a0b1c4484f1fa67e199c78f815d00da47243fb884720c3118499584649e3f3c7c0084485a34a4d7483088df11b24e0c24288f908c141869ae8175234a4e0c9af8019002243142dc9333265e41829afd35d263a05d48d2935f08ca11849cb852b097e4dd40448f351ad24da29cbd0630cd60574037806d22fe47429afd35d263a05d48d28c6b26bd4bbe3e68a42a0c3418497784d0a7071994333906326664cba9aed31d02ea0c0c2628c5b20c2021c29580cb0bc94bbe03891ca898b0c0c7bf91ca82eb4c740ba875d27064d74262939f11b2237c204840b080201cc2bd92ef11f24e5c231539fa63a05d49ae84c725ae056c3e0939d9ede29629c5ce4519e5131604782fb05ea38b48c1866b010e0f540a984c527154e6e00885b123054e5e3a78e96a6df324c6a58664a6bb05d426784c726ba4dbc9c1875d263a4e5c232808727334944730c3271cc14e5e0ba84cf26de1d74995c3212655099e61e8bfb186e2e9c6058b8d1066137c0228266a7132fe45d28c3518124e245c553958fb60f229c9cc3f178230e47d38ba8a2d32f448b48b94a723110c36c937aa6bb05d426792d727064ccc9b781750eba1d3c98e935d0dbe23ec365934b24a212241a74cbf976632fc5cd538fa4a20d329c6c3cb17a94e2e16d8072a6df4dbc0ba874f1a7611729c4c4df20714e166228c3d17f6302c61b8cf309be2af67228dfe8043008455e536fa6de05d447d93830dbe1b2c9a588f927094e1e7a8889b1c814e163a78d3b1492116a9c1c08d1c5a4cb29bec12f06ce04da9bbcbe719e62f929b9c08f08b54dbe0ba874f263a4d7644c86670cca02dc6a54175a63a46940ba92d702b60f541ee88df1a9619949ae843d08824dba9aec175263a4b5c0ad8d4b0cca0f5446f83dd234a4dcc9ae8463010e12bc44c535d88a631a49ae5373889a11449b7d36f0d924d7600a935ca6df4c6c44c84af15623cd29b4d30d202d352e71684ad011105d68d2841d0f2e352c46f92d711b20fb4999817f120e12144d6815d204e182c29588b1016e) (ReplayFast.packedGroup 6 0x34ec5df822b1bc227a464c877510621fdc6fa8c3ca79730945fd8c45266e302c97a83711a06266a7afd399271e0c94521425b8cfe483412d930f113614847af8bd718722ea46138bfd17d64f141a68619071a0b2c4578a811a1211a467988310fee30fa7afc521271d096e99b930f113630e46068ba9184e2ff426f86ad27c628dc4d18d0f19322a2c28b877704b622ba75dc0b70b0e01a475d868b241a4f2c7af8dd4a79701a405b85d91c7a3aec266852d241a1a2c2c3874f27962f545fd8c371816137c3e28ba7279a2efc7b78be91ebf49447af4f6f9bc23dbc4f453cd805a2264720832b065a021a6f0c22b1bc14f2e03480b70bb238f475d84cd0a5a4cdc3a787970f8a4f2a7afc31b125a127424c83ab1ebe00b29e5c89b1a7630e46068ba917822ff4a07942c8a5b14b476d85b70a013aee33f80b79c7a099c05b4af385162bca133c4cf268102de05b8e3d09721e5ca1294310f861eb43e2944904ce50f4990930f289a12e4133943d26424c3c44d8caba72639149e54267a61e099c9838cab27a1099e98793cd17aa30f45fd8ba7186e2efc60593d109be20cc2198907225a3aec13383850c1645d45c653cda61e226ca228c39187e20cc9e6544d97aa30f45d38c37177e20cca25cfa71c8a3192a24ce3d0e9e34ea9e1cc21179a4f0c5f0506f97a630fc6118be7174a37ec5c54cab9136309c61c8c0d17fa30fc3568caa84cf30f461b8c0b17f6137c6ff8a6b09d2099c289863903b641ba9ead3d5211a185c5f75447978e10945ed54458c7245d2a21c8ef287f50fc9e0544181023f7c1bc543f906650caa1ec6c70c42365c71685af0c0150ee96092411e5622ba248c34b09220d32a1cc37d069d50de1f680bb069950d6059803c9feb3fd45ec538597aa4e142128be8a8672f442128be4a86350940468e2d206d50ae0da942aa85f10a45e252f5a5ea3112a16c89b115e2ea41c38bc0a7a32f549e89384a85706b433454298e2e1272a13d2d10fed37f644d8c38891f37f42348bd7091e2f32a12ce3d0e9e22641938f372739508e067926a8b93156c2e440918ab60242a10c425179a1ab45e4541f8fda473c8239298a8370c841cb8346a82f133c92853afa4d60ef205bce3d0e9e02dc46f941b282e50740bf93aea83b199c33586df1c59506e71e80b711be23643a7941d11ea506c3fa541d816e237c332941b8af642d2a0ccc2113e22fcaa0acc071c562e221e3cbcd17c22edc20f83c6816f505405b54178dc202349b354158dc201a40165413802205449fcd3f900e550464238902816f02dc71e874f108e31ac9f68899064e4e72788c17f1e2102de71e92d70e9e02daa07c4df15123dbe64c91c2816f226405b8f6f064a29627b7c3251edd2b361e583cf083e10bc2188293159a2c3c630540d97922ecc5ee841f197d502e5d8899b1775502648a8f50a1cf062487354079f122d6aa02ce2d242e1b7c48154038aaa42d2a00c0af00794ffe1de8afca7fb1fd417e87faa7f7082c0ff53f990be0a743fb53d982ae02129dfc905242e19929dac217068d4e0e9c192d727b6179290bc5b31c594476165834c9c7b01a49df931b0d12380c71e911d0fa201bc2bd93c70cd64fa481b88df05ce1a8409c8f4301663a448d783ed242e4f6448387f905164c2c9da93f79e8e3b144d383cc9c7b4efc71e931b0d12237c9fac4c921694fce5e2842917594fc60ea9128a7df18140578f4ea7db1d0415387f6a7cb05340ab93e500e537f65f68bdd1bfa2f829f5c605113203ec3a0803ca7d319949ed866a9c7b418c3ea88451c794f9e5a8837aa7cb3f9404253e3981a30e44cd8bfca7c3107c5e053dd9812308c9e0837084870dd41b9803d04863f7a9dfd31b0d124e0c9df852b27b94f7e7cf8df0a7bb4b5c4d693db83624cca9dfd31b0d124e0c35093bf00d21e5c83184d10cd601bc46f82e702723d0c81388d907da02c405b8907135a182c9ec93db0f72398a9edcb0106fa4c2c79f8aa5154636ac4d888af17aa3b245df53d9a7b21f541cb85ad04ea0de29ecc8990f020dea9ebce4511e54f565c0861316fd4f4e813866aa7a310cc5df53cf97ae10cc5e05103826e2c048818132a79b2f5c5fe8c3918862f046068b8f086627c41c48c9b191d14a629585290e494f2e5eb8c39187e2f044198c64a7932f3c2128be2a78f418c26885870cc94f165eb842517d54f0e4198468a7832f4c2128be6a77f4c6c9dec6891c054eee18a8890a77300440ae53838cca4e0c0468e2ca76f1d0c0fe801303f2215447f888506094ed65ea889d179d4ece3c08898a763107c5f14175875a0d22034c06902ea4e8e2578f1f864622620bacf1f02ea161c3dd5001a48e400430247bb8f821eea9cfc2fb05ea0b6a9c8c4530dbe00529bec2a30ff54b8e42985baa23b1f143e884d0a09f30243568c22a0031b647ef4fc788c612160db84848fd71fac5034f1f82ea177c034858727461d742324dd599ce309c621891b17d5339e6738be912323092673c915122e2f82296c6db0c0111961918f1e881306cc7ef4363990e1024800406982ea01a43a78363267e119400d847f19ce06dc00a44658a5a0d8c034874f267e34ec232448f94fe2f22232c48f08c914b61b180690e9e05d4296865d11f61fd2296c1750cfe05d41b1847f241a177c034874f06c634ec99f875d108e)) (q (ReplayFast.packedGroup 6 0x24249c9534ba40622626a7cb4d1a9e01028d3c7350e6e00f2841cc371bfe30f2121c0690f6a090a7a3c01502b219b27a1c85512053b9e7a38ff4892f2f4c5ec8bd1178a35b45d6425ba10601ca048cb9b180e392c5d94069812201a401682430122096c2c387c120ee491c3dd80190f9a1f3c831867f0d1248342ef868b00d21e5c336849710e2409c0ae808d01164d2c43293751e8521c623283230592519a24bc2430f821f3483180910cda096c2c39077248e1f3c026917f0f7619fc344920d0bbe1a2c2ec866f00d21e5c62d8c7927fa4df47998831109221c416582c9002a409c0d28497025e4e046b5834f06fa3b9c9b6889f25e2469a773d381184e303462386ad1dcd46e69f08bd69efb211c62d4f2997f218646114e3390022f8a0d5c041007a181a05bc31b07fa0b6a048c091120e090c12d85870bb2177c344867f0f6a02dc36d86dd27021eec00c91b91ef902de12d82430122241c2c38069016e4f743dd40b784b619fc344920d0122241c121865d0b0e01a49c080b71c7a0c6c3e6917f28b64d2c37793750356219424e82cb0ff5125e24e88b3092d02de12d865f00d2131c90680b7274642ac1988f348123090c12d858700d21f043e687cf0f76013400c85d90d16177c33f8f2901221b747be917d00aa03fc8618e329e5324949ee409184b6090c3e085870cfe1a2490685df0bb21eec00c87cf0f6a197c0348797012251c48be8f2900aa3d0aa38c3232155024612d82430f82161c3e6867f0d1248342ef85d90f9e01348bf87bb0f6a1974350866f00d21e5c62d8c7901223ccc418887105460b2c16486ef036a06ac097849d22fa0d3c1be93251dcf123c5528aa91c8e390c744940d28da3b9ca37d449184d51b65e38b9917ee2ec46f08bda9dcf18344f887011dce2f92874c85521d1517e09783bc8487090c12d84c727414e8e197829f07d5096e12184ad04b619929a2c63f22e9400631b922a9e5f18948004f1187c60bc424c425ba68a517c12d4ccf862a127212dc069048600642569345095e515c12d93a3199e1ed43e787c10f2e3c4431f862511623cbc7a193dd8dbe1b8447f885500293d0e9928d5927b93c469a28243095a12bca2b93a30f824e0a667c93f199e22dc3358f111e85517e49888d8a7034e946238c2912322fb212dd345127a236412184ad095e1b34364801527fa01a49a286c70d424e8ca2f825b0f6a1f0449e87cd0f2e18dc667932527022434a34c89f17c54e0661f8bfd187230349e29380a8bf1b1c350825b127a1f0431b8ccf264a1ed43e787cd0f821e5ca218aa51c86380444f8d6b19554e8e9d18242a8b323ac4199458a45748ac3935345848612b400c946928be19ac81b9344a7634ec45e75443a88623aaa35d46b188a2fa44898c24a8d751ac488890f17c151ae614891b17d951a64fc945ea8cf45841f154658f5a4c6aa31cbbf08522fa2a30cbe315822ee2a2fc243098e4c6a627cc4f28bb0e0c1c38b96a8b716ac2dc8890a8b32f9c5608bbca8af40dc2e493fd002951564928eb69d2b249442388fe8cc7225c3318e948a5b0cbc29654538dc20cc40ad910927354eee42a892d2775514633286670af6054c039544f977a10a45f353b7866222629a1c32f25d94c0e48f931aa6030a7c0ff51a798762eac5ff8c0f17862fb42358b90a0d72f942148bba9dcf07245c4452d85560faa121c0b700d20c8c12185870bbe48348b08ee708c9090e05b83232606513c121852b0bba22dc268834b113201c40f987cf043d090e98187b50bca032c8ba9451016e4c0ca27832300d21f3483184d1278e4754296824320d63cd2121c6d90a02090c5a08604a0d74c0c25c80b713f2513ca28917500d217943e693c70d42418c2968b6d0f9e032c3cb8f391ab24c9478f81f31e4a4e9490a906b234e227c5d48c3926022f028d3cbf918462e2c30d8bf9186a469c9c4521597722f8c21493428a5b1a8481b85e5019645d4191852d0dbe226412193b7147229345048a23003a1d0c53c861b09be3dac51b8c9923861f3c90a53b796da4edaa28d3030c6e41d40698069288a02dca2787cd20c613449e3903700e2160436494510f9e24f410f8f25214951461918013054a0f8c1fd893d2149513e19193cca8570c8c1fd91c6a73b2f8c4008be6a60702dc98185dd273a27e498d539d8eba4c4e2678464a437486c039530380d202dc4fc85e52636032c0698323099e458403983e3053e4e7286ac865260541ae6038b9b17ba30248358bb2848735641cd942b04853cee64c8fa6840b1b2c98940b7816e081434488d91162237c85a857b27d226b279cd42b0201081605b8f39040938f60478f3a840b1f3483187bb00de161c71e87cf040a24fc1d688bd0bba43541a55449913e307a102c58700e2418c98f94310bba22dc1025431a7d217929eed3a52862123c9ee8f3f10664be2a1ed40122cd50c65528cab1c8645a444f942d977210cc9a15425a7d24b5c716940f811a4cca9e8c433013f0e1404f53cd8e9e22628bec32107364d8486ac89903e62bf279cc7c1016d38f633590371d21096e49390d4816f02dc3448e3d0f5a096a75dcc25266e302c8be8f3884b702dc75d825b0cfe4c8212dcebb016e17642c38e3d0eba1d3c25c87970f861f142ef920d0cfe096c5ea8c37188a2e9c7af8be9084a4f2c290834d0596) (ReplayFast.packedGroup 6 0x19c3ea930d113a360c3418689247e4c545d08be3183e21e41c6824311be27e4a4c83ed179e2e1c9ef84688d071a0c49b907c88031004470545d926e2382a1dc1a502f60772a01c5d50c521c929a5c0672635490e33f9144a05f2e847258bb89fe7035408d4f29a52a0dd2639d243263e506a504c38d071e2dda24bc83317cd04c65e8883317a5019e0988a09092e04c47f98497188a04c4410806718761f145d58bed17b20e343cb87c317fe526c6148619115e2a046388de117862084a45868911be31cca1e8d7f868a17a2639c3410bd1125e09884971413241c6bf949b28d51d6e3ad933693bf29cc55344978262522c4108067092e1ccc3b3821d042a321c8e89403205d125e098949b1042019c6c187c30f8a522c3cb89df1412125c34488df0bd20d04a46449798e6125a504c68911be17a485a834501964fa42a887670e6e2822639d34b10662e945de8be71e5251746f08c73115d4d2e7638aa51c8e390c6d5946d13e20244344943a93bf04c4a4d882100ce360c3e187c50f2e2bb45978b6b186e2f545d38bfb17d230f46129385084a20cc6798aa515522aac4e28e471c863a244ae8de1210637d48328bbf09b208841909493291a277c6a2934b06fa1a845c680a5008a37c40e4800904da0fc42b98964a927524c99b4497a2d2391424b549b90421a0c67654998c7a3142a4bcb8f0c3a28f2a49c60b1a761d6ca4992dd0e6a1cdc07d934881db03b401e543d86421d9c1a587350e6e50f24efcd3b13be44daa4ac6090a4a180aa49c6c70eb54db60c0866c8eb7182c3008fb70c062d3479586650cda1a148134131a91604c440787330ece08743ad821523a215540398cab81a64e222b8c5a5145e15c20ccc1a103310b8e11482e282631d6c6559321225a04c498741998332046a2b8c5170a3215c42e241318f8a1e5c0988c4329262ea461c936d17824f3c5368387045627b41ac41318f8a1e5c484813129270e54a46413197aa2e9c61e8c37177e3e9c115843314da27b41ac836106fa0e1406a8b8d03b604c2655ccab261d523e30980dd1b9138360e18c7c99571d6c3e187c50f2e383461c8c43187e2ff4655948f2919524633f9444a91f0df41ca8399278a2e3c679944d9a162652706c75b0f861f143cb944d11362fec5ea8c37187a20cc5d38b6b15da1e5ca468d3b06fa0e541cc920317d22e34052846907e610945528aab1c8625748418df508ee137426c81bd1c1952361908d3b0e6a1cdc3a8943d2585513644d944ca9171d64034475b80ce1d6c41194899a5a034c2325487a41a4312a31d463188952169068666a90300b43e187370e6a225c36586db2902056c8559483a41a353aa40c6e10dbe021c9bc547f84560d7a9cdd39b192551ce42a8315060931a6a398c68a8fb1b7c8b2547b97fa137c60645578aae19b2a3cc853112151de4298902a8eb172c448436386c623629eec44f089a004a033c06727471a244fc537fa6fe23aa827cd091af24be4679904ea3170cc48c55389a41a17a2988c6670cca054c2a880728a5f1cac2978728a2b70eac92b50178022405a033ca3100cd43b6009801500224a143098a38a1a30ca48ad4ef3909643426fed33f1de5102e340840a999f2d34304400f802a3f7c0074aef8ab621243fa4067a61e019c35087c304861e5c5778dfd186e2fec61e8c0b106627c464c8aa711d623cc4839321225a107433f86c90d9a0fec63385e102b61c546679016a01b10f46674dfd8d4237f444d93109e7719fc2f04aef80ce1a843e187c504861e5c363932106464aec7958aef186e2e9c61e8e7d04562efc9a5815b01964032577d2bb0d4228f45408d0911d62bbc4198dfc95df226c61f4a3d915e226c5d48391171d019e98780670f86090c51e92971a9e483410e876715de480a6a7c5e10bd203443244aefa41a08743b387350e6e43b251ec7c304864a5c5778d4f0cce19942f48a3d1e754a5e191801702b6324c06593a30d0e435610e84649a9f2bbc33386650bd22d349ee8767043a085471a855114112bbe1918687241a458410e834d0ece176c94b4a3d80ce4c843e1824325763cac3cb8d4f0f8a3da44578aef17f22e945de8b8b0456336410087670e6a1cdc51e8c9301961a1c2324aef950234245448c990646019c99087971bfe33cc269841d15de005c0ad8c9321564e8a577c2432576019c3e293dd0ece087490686670cca17a40a98ed721aa0d0c1a28aeea52f469c3014d4f9d2e1cd439b8d4f226f4a5c9ee4ad7a1564832187c96b13b60c3a033c2430cfe33dc64986650bc217a40ac853d0c1618e431081011e764c3c05d87c30f8a1e5c56b8907121230e461f8ba917fa30345c7883309be0e4402289f114d6371c27480669e77480c3b3821d042a38d42a88a4295af0c8c37987c30f8a1e5c79d889b18722ea45fe8b8f15ae0e444ca4ad79516371c5408d091512326468780bb226e2d9c5958bf918122e949c48b8b15ee137c0228ca90a3215c456b8a29072204640d0896b107e1dca89bca811a122a2464c8a8314de0c8c4198df519e61f9c110841d05160de41a083e29e773da444c88af0e6a1cdc89b8a89141228f479d89faa8e7155c04454678aae00529f0cb9f18463e9c5db53dda34e182286ac21d042a01cc2a685510af2021c86a53a38cda15f48b093759b220fa417d82aea6db))) (q (q (ReplayFast.packedGroup 6 0x2fa46128bd517f6238c32585ed1db61074a83845b0cde0d443ad8fb9171a07241c58dd1008a280450189911d12047408d870125b6029c36280e91316293a702c7c30e66211c40794370ece240c76d892b29051a36a76868d1c0a0d8e03386e10dbe473403383631d6e4dea8e6c06706c6522c47c94811e3d0d8e41083629c0b53b43468aef80ce43245778363923e0d8a577c06715de522c78f94811c0a4a5c229845526f143264128d2d02a65212702c06715de1cd439b929701112bbe3998847101e1fdc151924a92b31ccc577468da9da019c346882127791a36033868d29da1f0c3e2879712b126de3998847101e4734a6d87f727da509c84093bb0559256636586db18961b8436f86a1113630e45d48bfd1ea2303426f885512b22aec5e091c3070e32644db4c878d961b6c3998847160a353a4accc4b17522fac1c688af1502000c9f1468da9da1f0ca45806712b22084a4d891f29fe380c7028ca1190e1a3434782d105aa175c3b388910e6a21540168e090ac243224acc06712b200b2a86c6670e564ee60d2817b2771542e33f8cf70bd21caca84c1a52665520e10e9482a9e315f43365437908e203ca81495980ce50dca4a841d29da1f0c3e2889b18722ea45fe8c0d09be53c45e0822b070e25648e1543780ce24b4495841d29da1f0c3e2948b0f2e541c9068687113630e45f58bd717522ff4613838d0c3222bc5408a8b151a31c46e3895d1bc22f04a1b8b8f00170c8400554378392011423b811d043a0c84a1b55078cce17a40d79332aa0b1cdc15955038e664cfc3fb945396921d9a951ce4110aa114c95194532a030cc456b536d8ab653ec9b68c6a9543156c55052538806494aa7fc91f29b153f680b8067125a51f2a7dcf0915dd52fe6f08bbea4b3116422b947d202d47f619491fc96c72d8ca5f8b4ea3fb114492c91fca9eb004c00a8a06a92b1b6ca4a94f495af197c56b54f98bd22bf41a58211241953a65f58c2717823034a748b8ea9db53b4841931aa92b535ca4a947d005a215420454f7811a023c429845b120538269dc80151c1153d636d94d728fa00b442a8ccf001d53c6a3e94f0a9e7115c47f54f191fa00b4a77c85508b23d42667c6db036606bc667866ca9db4c0c03354eb97422f8c6f08bb8a9d3072475254e7815e0402a72c19929c701141044ccfa92a333aa70c1d90e5514ae03394d721ce17a42f2852b0c921f540eb83b5093d537e2298f71010d537633393330bd1536ea6c86df0bad473603780712399536642388fca8af1cfc2ae94569d57056c755918a995701b46555473889251caa6bc6db11f947368e68072a9ab112c3708902a9a7300c6068bc91ba22f72a68c0ef007947362aa91cca99f4fa42f44a05940a33ca642cc8511b9533617c81f504a5532e0ad8088a9930b54168827e8a9b15342a88506a98f0c847db8d451f521b6436e808295432a8492554c5a3d64832967cc270c3a2e3a290c63125764b3c25f8520a59f4aeca5292cf238d530e15581fe9dbb060c0c2834880d33b74290406780ce01a49855025912240943fc54a58c7a45d2a46c4d30eed4e8e40994a4a70b237443c88dea4a70a7c1089252a6030cbc980534b865e0fa27f0c1b71fc14b5617d83e4a13f0a6c1f1406980d2241c9a590838d1237048d788d91b0a363c0bf92d49e7714f414587e69cc7005484f43559e12212c7bf406980ce1e5c79d87d126965234a628c3717f630f4419868905ce2fa49c286a11dca39f45528aa91322390c744908313e2302c36e93a306aa01a496b88791cc643046e043558d8e309411086a10bc217a430585fb0c4e02ec5c681c90e0a144468d811d022a0d545df53a38d12530a9c2d34b05ce1a24a4694c51e761f4403387970cce199452e9063169a21e42f4817d27464e148138608a98b019ca46934b1e761f443cb94c50d4222746158bf5185a3b945528e431b563804363868905ce307c5f18619115e0e3c9608b86a98b52349a580670d12227498a94c3179e0b9c3338be32792297409c846910f22a8c46f89b107da0f2aa61ce7510f227e2a46d34b1022090c34488d9110652349a054c197de1ab45f948d78656235a951cf712546290c40a8f090aba483485954bf813602545a984df0a315276194843b07fa5272a5ec3af171941f640a907ca977100c10b8323068d52e60448560a51b006c39f928c9593250c56454b7876a076c25054af8e7e157455054a58aaa2db28cbc323232e01ca83ec40306320a8c10b82da9e773cec43c934b1052209c64390b511b93cee83e8ba7186e019c3ea82432696529461e8833295e2f54a5b88eb1556257434482e711be17845f48f3b07da18f46128b8d071637c2a5bc6891e76414c97a54afa7464d2aa56ca2b295d52969a5824300ce1f54a5294aca96b05648559484a5473dc4521873f25453dc63a0832f1ee152ce7cf9046a95f317c2e181c10e0541f6033907d295e52c6408931aa95f019c3ea907d29524d2ca56c6892681492e906924aa6b70a849ad54ab86464584a4e54a9902615542e884c90d0e1632a53c097013211ea80cc0112031529640885550ba21a342c654a38ba21632a4ec3e507c6054ca4e54a181aa045a56dc73f15b5527e114883f0ee952761518072a92700e401b8776a91b15542c643f786160fda79dc6351e75295e1648a56a0fb) (ReplayFast.packedGroup 6 0x36d63988db49b6f12b46db406185b20182aaac097013211f27fdc8171ff5554e41b955184621dd2aa7c6ad1dc925664078958aa9b0eccaa4554b8c8e22faa0ad4151775552631988beaa8f225478c85d6aa8b2f744898c02933326640a355439c923e5aaa0cbed18522e447fa8bc3175654446e841f18c061ccc40788990ec602d40f881aaaa7f1254144553d978237845d4553b976e37845cf5539924a22eaa9bc21b2835457e10a915eaa631914a98553584360ec4a99d15f05120a141898252aa630eec460552f859e2252a96d3fd16921feaa95c151017154a67cf8370aa4f1ccc69d5525a6e62412a91c89903e21d8aa90c925120214a445d8cad10a62b740d784850cce19b42be85610e6a226419a8764aa3f37446d2cda51bd30e046f4551d912a224c40a8864aa3708ac2f95519953a25747fc551785aa01caa8ac3bb117d544e5d58f971725542e3d18ba0a84f0064a13866c8a5314a404f89312105468e20e91a2997f024464d8cbea87b0bfc1294a4d9c86293404846eb8e6e1baa8f5c21d258647ac3b3474d8ea21d34a1e54f58cfe18dc2f044e389c61dcaa16d40115f94f4616782d106994dae00894f4a1df24a469b5001840202ec9b0409f8a521f0404f94da90f729b41c280df21dd027e29487c110f62b74992887b0a522b743e787c10f9a4dac5eb8bfd2002542c6138c0d09be4f44483938117522af46c58bc1279e027c5c753d189be309c5d48abd285a2f029b5c87b0a522b743e687cf009a1f04800950b27a24e0444f92f126d62af488155119b4a3782881c0d1076618fc88153d18a521f3443d950b20021f3c3e0893f113e2fd45e78ba1183e301426f8abd1b162ee49e88b86aa1f39241af550b8c4a3812557c4df155d53f626f86ad1ed550b66838e4523853816a7e8602957b0e6c79b832122fa22648b3873f280121ee29487c129b614a443d893f1162241c70287cd0f2e2af45eb8c47187e2ff49b18beb08d22a947218dff13e2134c3008c0c957b21ec294893f120e38143e087cd0f2e2af49914e018392047255ece01113e2fd455e84df1809380692384d3113e2af66168abd2a1521ee29487c129b621ec70285290f9a1e5c7008bd7188e30fc5fe8c2726c650b497d8c0d09be1834745542d988e189465e9247117a0354269837d1bfe29b44f68f971ad62f02700c7970a521f343e087cf1c0a21ec44f8c33185a2f3c60f890b285a35ac31292f11c023914772550b985a4f24679487b8a5219fc31b87250bc221ec1215509913e3032a82c01901fd400633f8cf70c6e4004a8485e4a9fb18045a691e4a9df303c4198c08a9db2fe44198bfea05f4c546194e058a521f3c3e087cd0f2e2494480949528fa23f4418885510ce090ca8386870d16382422c844b035e19b429e94db205e2f246068e050121536e615948b913e30e2817ca4f113e2f3c702902e949b391c7218a4c949f2f5c5fe8ba917d6293c5e053ed92322f6a702ca6514da29bc4f693ed196253aa526c9f128d9245648389031baa333ca6a85e30026004400a8a4d122a405a294c363120e14bc2944a5d979a246c5e2452f8d122972294c5290a5e1f0c986452f80ce0d8c7028907292a1f54a4594db1baa333c6a78cab0d0e4834696831b0a5d536e92c886f2a1514be928821d0a5d496692c89029c0b14a43e2930c8a530d8c48380670f2e30dca4a8c0b29da2e9c70287d50a52375469b8bbf045653bc41888671c96090c536949913da536aa77c06706c6241c3ea85291baa333ca6a94fc9c0b019c1b18907291623f442a886f10a6405ca858e051ba953b63e2931aa3cb19948f2866ca9b72e34a5fc0df070a0d72a4dc4490896405a416c82d04261d9aa40c21d0ecd509e2d98560a827359446f53ed986a2f9c5de8de117494ef66048c8f17154ea610d85aca6e702349b942df88ae241214bc47508ee0b7c0c98296a6f31fb420f9138a6bb085ca0d52598cfe541a8e6c92f227d44761648c788aaf4fb4a0980868a5f3f6c3b3950505b514a633f8cf70a5214bc0d28556990f53bc4804aef979e0fcc5f14885835206cc09a468d87524ea22f1c44908963d422abc67f19ee18d499985e286c753b42ab836329da2bbc2abd4ed0f861a345fd8c3700ce155c36d8c0b09be390442a86cb266e1a843e28ba7291622146438bbf239a470a643d25911fd22164968be911f222143e18bfb0db6302c26f8e4110aa1b2c99b86a117aa1f145d38797190e3dbc5df911d04424a5e3bb91cd94d6268c4cd511d860a34ec44b87370ea2480c15880cb2239262ea5f8c368aaf019c2ab875b923e420a2abc68d186e019ca768bd50f862fec3e28ba70aae262c5df875b292a302c26f8f6f17d2333c80b8e05889600b2667c8550892240a3adc68d00ce155c4c58bbf186e53b45ea87c317f61f145d3892d0eb62fa46058a4f89be3dba4c5c98b005a116480b498b88ae00b23adc68d17aa310c033892d17d20fcc4368557186e53b4a458e05187a1f145d387971db61074a838ccf0cde405c22b8bbf1bc227944f482791362326446783c90fb6392a2abc06728fa019c429858f011e02343468c43186e53b4a458bd50f862fec3e28ba7125624b45f4875b1816137c2ab8f6f177d155e495808d005a541c345898b11324d74748855693171f0c3a892030196179c9b486488eb7)) (q (ReplayFast.packedGroup 6 0x50645c48be517a23fe45dd56378bc217a49f488b7096a021c2b0931f1e1d55ceab98c38ac5b1d4c12153678cfe53d43659366aadb18fc670541da83a17a28a0c6df1aa119f63e3867c9ac345046b0892928fa48f4ab68d35002640647ef8015002228e489080411e5e0074b168af92c6a21ec53c5635888e0e847c2487b89be21eab16c7b52c5921ee8e1822b10f5450649486e1227d216e42d9140ac6713fcb024ecb84820e947508ecaac6358042589604ac5f216c3fe562d909a4842b15c01b002613fc4318244ac53218c04384ef1e4d589e76e81e0a377114c8dd562590c213e43c65623927e334ab10c061111d587e2319592ac3b1ed467f561b81160214198959289d713ac009561997d610a45e056178b6a16e43c65593ab260faab0ac2f705e61e3ab09c2f905fa1e3ab08c15920b9583e15188150fed3a1e0ad8e871925581e5f19607183d53c614f83e89d0f53c47434cafac0a020c657878e93bf1f844ef88ecac1b040c0f181b8ac1700fc0208790ac1313bc8ed5607980a30cc5dc91d38d5a256c8e956058f223a4c3c656038e623c7ab00c5b30b5e1e32affc78f0b6e1e42661c3b3198557c67e095f0a9db53b45fb55f19fbe57c2a98c93d0f9e54c27e0c3a51f814b4e9698f090ff1043e320810eabfb0b348c555fb8e6a1cdc043550b8e6a1cdc044440b8b9e1b24449831b0916102c3954d6f9ade542c5fa55f9980a2fd46158bb92b3e2e82a85d50b185557de13083eaabeb2f8c48692149c673d9ca2784291c6557ce18f82c705a20f8aaf8c329074a385c0418374abdf012c14455edabd21d842bf8072abd71cd478f55e98eca0b5c3b0446b981a30e45fe8b8f175211ac5e0558781160234ac355e7843a0d32af2c3bb1e45578e2208900ab631cd469d4c7d862a110cad84ae995d22cac5b38c7cabc32b845918b5f18f9577e020803d0c1134d61db893f1a6957763178ee2a8831184a2055db862608f414355d984562e5aaebcc4723ee55067248f3eaa7b55045ec553b979a54ec5f051f797ae54f45f54eab8646226481e804102b63aac36e91f7002202e41a092d5a5aa0fa2aeac7cd1b0d574e44a888b05ee0c7a9f0cc21173e1e8c9f0538b98722fac5d48bfd26c630fc5e087a31c9610a49c5503d865e40f2ae2d45920d623baaddc6010c0656ec27895c4ab7318043018b4d2b7157466968760ab9f21d4143542f86b63e5ca17554987765522ae6c04b2a6b1f24a9a55cb99c6020c6ac55c987623b52ae3c3a51da957165a0905d8cda41743334ff39fe61822ae1cbe51cfa2f9a7e0c329089a3f02ae0d38b1bfd56fe3828c831dc956f610c8762ab77180430184b12b732d0433655b78c022d3433255b581ea3442ad9c8d5245215548c155b1893e12640c281de9b6736cc47655af87722acaad5d455124a51f4ac59284ab4b227c60252fd84364bf271bcc4726c638da9d1c9251d814ba61918741055656ac9748849002605641f493a322c13aae0ad8eab2b4a19b2ad6d38111d538de61c8beb1862311c5d48e37178156ae42582a925d156a65f681c91721569e52b821f05aa462aad2c55522c13b364118ecca9871ccc19182152985568e036821d197156868b0807302a6556aacfc4df238556763d18f9cab37174429a55998766565e191916122c60d2410e80cd00e556563b382430ec528d604080151fbe44e48688a34ab2742ac15751d38d5a474aac8cbf90f462e92ac7d455124a51f4ac59120ab1b1f04821558b8dc2562622a8900a9bf07143804e178652385a884d4df0662056c88455158c8e1f4ca8a55878aba3d1aa6fc85f0552537c39f855d0ff93ed619483751f6a0deaac2c8ef11d610744188f70aa971f34aa555839ea2004400a801326b142be3e690aeab031f2485350af927a19042ea88c122ae42baab4c92d2b0251f4720949b2ad15606496890128fa526aa99c21b2a653a960e483811bd2278c75250438e66410aabfcb87177255f67158e3b1bd155eea938abcaaf355d4abbcfdf0102338aabac4572ad555ce5278c0c9ff7088484e4817902e3fec5a487f6aae3224c4c4c98911193d962248f64aadf0ee432390fcaadb1124ab5c9252ad3215447f4a39802200540098a38aa8b551460755678e66203c99f556585a22242ab1c7cd0c8e388a9f6d3ed17e555865c2891916f9557e601891917b9123e9d2848ea43b005c90e474d8e9e1d326e4c61f1b9133663d58cd8a55b06dc956555d8f3627c295fc3af257d493e030924ea2e710148b94697926e33bc34b923499f724ec67d5383a70617824dbc959136d123e471848ea26302648984aaf8c1a2aba9a7c90b269d487690e81628e9b1cc43a6430f81320c3aa47c7ab291d3c4621e8f10aab70c8c9ba4dc98f56372266cc61f19b149fe7ef927ea55b022c956520180e2480273bc6e31ced42a619190a8a6db1b7c9b6549f8f3a527aaacc68f1ce902de03880b690e301c443854258bbe50928edc01b23b539be1df8e6e9fe309247f854c78732531a1aac06d06a9537e42f94dea39b1b5c8e6447f88fe46529c8c1b727214bfe19292fea49f0b649274e0f8e7a383a6ccc6d11b31482e306920aa2e70c848b94f598e823d62773c3bf1dcd333e4968cce905b1cdc41655578d121782699c3951a654f5645093d4a6ab16d49aa5269864a49a28dfc08f237d) (ReplayFast.packedGroup 6 0x31c5b2875b0d9626dc0638dd5120e1e1436f86db0142215442b8315089258ec09587591a5a439c2f4412b8faa14ac9c18649076a127c24c812b05b249342f440c78f0a1d6c36586e10dbe1b6c05089b706c63d1c80b9317018e509496b84c7099e175c64a8d2d0ebe05440bf8f331485480e42b92ea9e8f02844db83630f0a1d6c36d86cb266e1b8436f86a12a02353ca1292d7098e133c2eb889b27c630e45fe8f5113461e7c64a8a8b1a5a1d7c457817f28713cce192834c992b2154447831100e60544afd9523010d2c1644e936a8f0b1d6c36586e10dbe26dc3c28b0516cb2b8c7204b058f0a241c75b4ae3a812398a3c2c75b136e4c6c37089b70dbe1e1480b80a106c61b2c36d89e7018e3f3c2639183010d031e2f485e10c92033c0638d2d24061d8242bc855125a0c54ab84785936e1d6c36586e10dbe1b6c986889b0646353c7a888991f9e460cafd447f86320a2416b888e88b730d46048bf92b3e2e920f8c3af23f1028605086db08b64b243c2847f15c6215c3d694370bb207c2571c0a108b61b6c550d4ff2605215e964873918d6199ca8381af0eb232ba3c2c8570e721b6c8dd8aa1192a49fa22dc0a10db65404398884d0f5a3b6c6869641195d0dae2ec860282af055c82e40a186d6028433f86cb19ee31ac8ca92c9035e13fc0418b6481430dac42b87390f0a028496488fd08fe4db427f8b650f1a020c17f87b910f206bc22c87f7290a0a8412540a186d6215c39c89b70dbe1b840508b0508b64e447a3445b90ae1ce422d855d09fe2d9404182f915c621e43fb445b8e7258bc79982fb15c50dae3c294b52c564e843988899109a23f448296410f1e24b41b589052a4a116c39d8cae88b7241422d952505fe13fc3c95641811a5902b24c73b0e7a0212b15c7ad27411d663ac8242ab071d6c98d53a1936e4e844db94b52b064c6cafec9210a5d562ea838904ab0726dca5a866520c6353aa5ad5010f5a52d2a80c75b26054e469c88f26a96b1cc4ac584c71e8d4f1e5db8b6917c14e462558d4e81431b7c37080a0a4434dac6b0c89d202d1e163c28d61136e3a34a3247859ac21eb436f86e12c56488490686890cba1e14ac184532a02021a3c2c84d0e764e44a0e8a9505360c4443c830504861e1425b5221a44235843d69303936e4c6a75ac3232b25358675a930320c6358436f86e109d64d94426960524223c9c8bf808702b64752981c731098e279cb2488989ac346ec9e390631ac13ad64db8eb5237652d44268e8d120a115490896252606483498d89e72bf94c0e3328c93260557f6044815b0cda169c2d7879304960c6444782d92bf9589639d9624a96b46ec1a8926308a20ca443094b514695926198960aa607580439e8c689d6b26dc36f86e12b1621349818eb4ac8f30f46178801188558863d287a71731567690686870cbe0a6c18885d72c420f9aac5c6cb136e1cc4a418764936f48f44db5539864a4bb27a3c6df0dc258ca6b0c73b2c4a3d1a4dbd539136e3584ac589250f6a2134ace8e22847f08fc3c9559da28223f447f86e108b60bfcace8caeab1726dc492947d0f6a2134ac58eb59d6a4842b22c32308ca100c16483e8ac8707245c35641920a06bc82e866d2c7312c479355e589fe1e32a92c8612a4956ae49282c4ab3b1e4c39d9354ab1f2134656556d8e760222a9cc39b2ada54e2abcc32b25d955b63da89b6aa4307245bd54cb86522b5aa62c32b1945525696b9180a83b1b7c3708014a7db18fcaf253798dbe21742ad8aa10cda1cfca6552078022005401d418383c2060c90353678e6647128e7d379239d38e606385e69b4b18fc8ba80d10766531431f83b318a2090c45f49b7924a26da6d1c63b1b452bbe6d28ff895b7418c71c87f8949b2b6c8c08086936f4e8c5268add0dc22bbc91e947d009a26dca2a91fd2b5628d451c8af920320c8c4a6910310f644824dbca4d108e23fc56e86cb0dc248f4a3e9083136e4d9c22b9582a6cf293456e86cb0dc248f44db884711fe51f46b0941d05f60bd48128f09195638e683187530ff92936a3e8a4c88db18fc2364cbf876252ea526caef2ada2932577d4951d39293691e8e39149a45b4577890111fe1a84370883115f2448451c928520321854ace4aef88b255e2526d23d1c722934ac58a352b56563c57c8a3910f64e8c80c4a4da746358471c941d247a293457789010dc25902577c45b11f65482526cd611c7250744189083247a4d9c6b795732c821b844808529083a12140d788bb2a0e19b41be866f0d0e14f465f85d729b658e45268a0114e258dc57787ff1ece225418393ed119611d29f6d3ed2ac2246443d8b9e95df1f8457789191845590657c912114724a1489c955f90f64062a0eccad11fe1b8422d4e39aada35849b39083247a3adcaba885529ae55ac17a95710f9e1f04ab9808b1c722264b1b8da12abe4e0c305963b216e3a44a0e80bb113e58fe60f8b8717722f3c7528c04ac7755c444882430bae17a42bc93e8aabf420cab9841d0cde1a1caaf85d70ffe2922b1bcbe516fa2f745ed8b9710f62eba71cd0830f9e1f04ab9841d112e38e4b1696370cde483434385d714921ffc03082d7068e0df4aafd63b27da557cab0963d09be227c4998bb8ac7b308448c8be4ac772bbc54c8e432bf3227cafc4aef919e227c577563995322a747218a4d12ba)))) (q (q (q (ReplayFast.packedGroup 6 0x47fa710c7731871381622b92a89c033844b054cf7ac7e2f8a63cc7b10e6257a2637c5af096241720aec06f0aa202140ae4c69842a4542562c52516a92a8644d8c0d171e3c845e04a4f86462b5a521d341216a47fa4acc4b11e91155e27784b68a5f1cec39e808682572edc5bc8e01175d02863b1888f05e22d22005c12b0016028448394d8814304ac00580a1108e24ac47e40a18256002c05089b7108e0d8c2978a4f14861ccc40789592086568c6f187630fee3df4a4285571691293e046886b0d1648343438f091fca175c44782c705a20b3c63c8e610109290e005812b154121ae8ca86650cce15540a68f0927c914be05089b706c6002c0958847249614bc9318071102a583c63485d7111e225c16882cf0632444a42bc21d1fb51e1639995e88a5f21742ad8cb726f114ae601955d183d04ae00589b70dbe1b84365812b081614ac5b2800b0a5604ac4838f648a5704ac36586df014226dc2958e4106c6215a295c00b0256102c4db86cb01421b8436f83632405102e491841482571b2c00589b70256241c6ea8689235d04ae4db86db0d964cdc350800b01421d6c1b1812b17f64a8c61b8c0b17d22f5498d899b0e66203c8538a3b1a762e9c4f6898a8257002c05089b706c61d6c36d812b261a226c399880f214e30e46068d3b149d04ae37086df22124baa063c7f9058e223a059c39906e9002e05089b7018e002c483852f0166535c4808303025638846ea412b8cfe1884adb40b3818e002c48380a10a5602cc33f866519ee333c86b8529081502ce063852b0cfe199400589070a5e02844db80b30256174c2e785290ac238b425a925910d61d8498d4595842e0a0a295c0c70016241c29789b71baa028410285290b2a1a2c9068687063614acaa345958142031c294800b120e14bc4db8dd51a6e19943c28666840b241c29789b72bc63752005c00b040a24bc063867f0cca33dc05089b706c6333c2ca840b8816214c90b93b92a1a53742e98877029a112c039840d0939102e497867f0cca4964481840b1c5928d631c90788b2b24bcaf14205818e002c33f86652bfa02844db82050a5202cc2e985cf1c5a158465584b500e6568c98d45138f3e27c2102c0c7001604ae67b81590cfe199449580b30ba6173c2b0946708a63d0a059c92b19ee19fc102872b0c7250ea005c00b136e144c06380a10256381429480b3241a176498d836d843a20943b440b38142381431386650cce2d343048b41035a02cc999909321823b6c1b3836d069104ae00589b70256144c62180a1018e0d8c2ca920d0d0e2b149824595814219943338c932b6e2d340ac86270c122d048499262801726dc0959569014226dc095851306c62fec61b8c0b09be4cdc6218c25018e2fa451a8bd514861a2c9068687263634b4ad1821d0ed2225c25c942506960df47438a010b2a2efc00585ad171a2e9c6e887a3008a107428b8905142e20c463745959ede3fe42ca4e8797aa30dc26f8e4714361f5400585ad171a2e9c3d190388fab2efc4c58de90b2b52f45d34513818e247c297412b818e02844db812b241a1a1c34485130faa381429485d90b2a4c6c10e86eb2bd21cd49cc95de8b2b144c05080c70faa3814313812b241a0ad4344866f113638143058c3915e22dbc5998c2717fa30fc5eb8b8f17d61e7c1c78995039233a45448a8b151a32646e38e8912ba1c1c2ca85c10a221dcc41888371db6107423b847b07e2258c4ee94e518bd144626985111fe51f560638c690a260c8c44c812b0d0e458490680c7014226dc1b187d5158a45fc95d95b90bb611941a4821707793886a3e844b001d2b1686489e7158a577c39a84c72bd11f5622887d48a27226c2894d478632085c1444513936e0284095920d0d1228d40638529266e1a2c61c8c0d17fa137c3cf930d1a5a568c10e87370e6a225c3b48a5909725094730834b05a20df44578a891a1e326428989f10b7a388251ac0c7146a31a6220892d120128d60958687241a1a2c4db8a350bb2177c191916110e25914232834908aa1144972821703c20134a2f4ac582b63a1ca13866d0b4e223c16382d1231528d64db812b0d12031c050836326364324a4187688fab0d441949263215621544298159146904ae06380a10cca199c5a6812b0faa56dc3048627016606b47ef8b41212631a493194dd298a418a3eac0a1136e0d8c06386670cca1f54562892d1a6e1e169728785284a38b4a028d470bca121c18e848b0c923256026812c958b1f54521c9b7018e19943c2942520c638b42f28649277e4dcc69d875726d11f5605089b706c6031c333866502a61e14831936f28a234b4109c73704261d8a3c2c9b71a9d127e3cc879f17e904ae05080c70cca2d343338855025656dc30486271db6115c5a0412b936e031c332808f1c5a353a063c0a1136e1b7c37086cb0eb6031c345920d0d0e175c09589071baa2d9418d885708924eec0308d2d059a12643ea827b28e504ae36586df018e1a1c2eb920d0d1619bc3ad89b701421b6c3708363093e405c5fd8c0b188630dc42a8857062204ac26f8be92ae2223c5ea83f311f21ffc69682cd119e30bc1828a990f362b1224fc0a1136e0d8c36586df018e1a1c2eb920d0d161d6c24f88550622223c295cd2d2635127e37086df25d504ae36586df10aa114cace40c78eb61b2c37086df136e) (ReplayFast.packedGroup 6 0x179c34685872949074631e856f01a207442f394a5020e161c887518b8016019a8a0cc13183e2b1c602511d8602094a887c3270d19419e92892bd00e528fe00c81068eb30c24210906681f3034c82d80d300da2ffc88e8b91046a2fb48c58759221e2f0c1c091a3069a4bf410a8bab008a179433791d7241a060461491410c36072459484c70eae1d743af8a3f0172035408d898d1322295438087070d423e042de860101f2134c8fa8c3b25264a24b0a888ea3471d64069806d1ab5443e069839b1b0e4d841a4875d031a17aa3acd18b046a2fb488e8b9117fe034c037860b0c6e189461481c92282443c5e193a907362eac1a487590716011485a9161183a3e046238bd90ce61c0452a8a5b1322257408d91a31ba1443e11a86372282443c8d8514180da01bc4839381216a1a6446e510fa23a2e446b880df046a2fb41c0863718520724305918b17fe01b4037875907622eac022811b131a31c46f48bd9129a279cad04759a31632ac3ac8637185235c411a8bed223a2e44069834b0ebe450488751b18c6e30a46b886250c16462c11a8bed223a2e44069806f1f02438c6d78c470cde42d446e88b50691462e11a8bed223a2e44069806d064249745e184c7195617a4594869923ae182c6b88c472702438c6145151875a3db2887d18b187601b488791b1223a0e6c8a88b90a363225c06992c306921d5c932518b8c76133459451519786042461d8bff009654d443d8baaa2832ffc30d87c10e6245043b08763098e08547088a3ea28308d45f681c90bda1bcc3e080d30ffe2084623938122821d7c6558c1d1f0219cc87187011786294c1cd832104f20d241f688cea283034c0378d8908ca131c5ec925d22ba0e6c5778bc2a23b4fb40269108a21f2ffc26f860d0ec2429c3b184b9099e131c5d5804d042a01cc92e8a3f0f46034c8848b9103920e2c0228517142e288400189972416046c60e80d52a55442606983b30c7e482409b50e786460d248b180d305ae01ca871c6f30bda30747c086731b5d435e0658f1f26861cec51f50c99b8221a446f50c18e6620643b3821d042a47442be8072a12744749464195832e06541ad5079a2ea2c427f9c38117192c8640a8b2111193f9610e876284b73f7c040825a85bf217c16f41cd8f66429a0c9c19302d207327bec807101225927a1c45112013cce5cb839116f9218e43188fc9db71cc49624e4190aa53ca69fc7c30bad34be80b927d1cc5346e3de8e1498d7040cb0681b9030e199a626c4b109fd2d96412888e960b1cc43d6878c95c70884697847a949b088488749bd83920c1c23d49b7aa7630824acd1911b261d8248ac92d282121ae0fa824a905f07b412947d5818a4ea23adc73d15f91b8616482ae81670c8405946df84824ae2059c0f101651b6e9d88bb88d971cc48d846af99720864039454d8d5e438a24fc38318990d8e1f7896285831ebc398960484b7346c80c423fa4a21262102c49f17ee1e946154157a78e2f32063c7bf047d002e00580c70d9624ac92140c782ae211c0638907040a26f447e420582ae031c483875b136e3d946ea40c7858248340ab88470d163c247f294af04b6002ca5480c7010a4f9419380cb017206cc48240c78016055c42389b706c60b04906868b1e12031c102875b26f5031e2e6855b018d0b06102825b136e055c423875b18d621ac9bd4205936e002c0ab94a90eb60b0434582050e664c6a160c25b02ae211c884808b001652a48ca8667266653742f2854d02a23b6a12dc6e10dbe26dc3ad938702ae096c00589b702ae0d8c3ad8b050581153678480730622149a160cf3722121b6c00585e9230229349f4962912b1096e906865d06a9081678493f882bb220417887f682af1d6c00589b702ba241c6ea82c1199e081412d84bf099220bc92886650cda1a2c906831b0faa055a12dc75b02ba0b0410289b71baa241c69b8ccf001632aca4c89151e862134429825b0d0e44fc704425b8a52526465594dd0cca199ca8381a504b50b060ae854d058126f637086df0eb626dc5b247d580161f5469f482f80161324266875b1c5a1f54417454d8dc21b7c3ad89b70a9a375248ac15d040a1d6c4db8dd5199e241c48a8f7d0fab4504294454d90aa2b8cab442c18dc21b7c3ad89b71baa241cab488ff08922b8a0abc15727720b0424e425b8a9a494412d454d8ba215fc2a688950a6a0c74024415d801626f40ae436d97aa1f545f4415d82ba483434589b700160d8ca808d2d1c8105764db800b1e66002c1b686670cca26dc1b1875b230232ac7f9885510a641e498d95ed0e6e1cd40ae94b8a0f31d6c4db815926f53fce1b6958b0016414c655918106da199c33289b706c60c8c0ac95012bda542c67287370e6a57ec8c692072b3652e2417c92d242e38b42e68d3f11160c6c4174f7d925a002ca6a94dd0d164834343831b1a7e38220abc1571c1131be637866c9e8f0abc5ae4f438016188cadd4f33899a560a790c51d111d0db600589bd06d90d8e3db8362960b133498d436d86da002ca8087c3064e4604065920d1d0e39021b6c00b06da26f6266950086db1b8436f800b136e32ac790941d0102004c0209207137a0d8c29a85d100e60db45824e41843a1da2582c6df0dc226dc5828e409e4332ac00595012bf634b472d4edb9e6e021a6eecbcd16f637745e24e8780c2)) (q (ReplayFast.packedGroup 6 0x19bc5c7867317064c446498a22803b19bc606867318024c44649801c9c7b19bc19c86730cf229f686b8c1d28a217a219ccc4725f60ce21fbc9a92772095c1d88deb28de1ed467c860b1d820ec46f593a3135233fc6d1804b07ee29f46238c0f1722365e5778bd894fb19dc53e8bc90cf319e470d4a7d94fa35f6a848c0494fb386c7248de887ef241c5be8bed17ba2f1435680df1a0e2a94723847114fa428a002c7b519fe4ee412b93a307623b044838cf90c161a847a683f716fa2fb45ee80df1b46012c84d80051dce3cfc5528e4708e20d8453ecf6b0442134cae7879287ef3d343da8cff13524ee412b93a3076237aca3783f7188e303c5c883811b46012c84d80051dce547c5ec43f78d423b044838ac127724e8c71e86e70f6a3b0448383b11bd626a467f83f70cef2e1c44f8b8e800b1b9c19188990e76001479a43f7955625745528e47085219bc1c081c91ca611dca6983ed06464bfc78688990a424e6cab643398cf22b0212bc66f277226a43da8cff27e6095c00595ab124a388c426923d06fa0ecc74e860b06660ce45f08bb7170a300c1fb8a3b13da37a45e69455152a32b494884550b5614821fbce2b0d42563a19cc00b0ce60fda199cb8f1752309c5f58bc118362ff460681c924b2011406f907a84af19bc9f993b90f6a33fc9c0833320da0df41d983390cee2e3c5d48beb178229f462381c908524bec6068d790c22037c1b889fd131a2a9423d811b1c8e095c1af46778cde0ccc19c906d07661ed467f93b927e64e043398d7d0cee3e0460e8bb518022e0c5ef939111de19e65528e471ca519de3378333067219e433b86731afa3b6483693b90bca17840658337097e4f949768d4b9a964d24042936f1b2d3b6619c906d07660df43da8cff27724fcc9c08ed90bca1784a9c80cb1f124f949a4936f28493e2639d94049db330745da8c0117062f7c30880c09afb19bc19987b514fb2a1c8998e2901964bb47a743f7913e304a19cc7b513524452199c7b519fe4ee433793f3270226a4305863f0c4a18ec19983391afa51bc31d863f0c160fdc5f68bc3175635c45c88bff215a36840e48045023626346388de917b2435c8cc43f79cc2189431f83f716fa2ebc5cb8bdd070a037c35689691e7e550c5e2496986462264976873b14f90fde73086250c7e36841fb8bb317262de495a86ad269e3c7c5d643f78cee19e431d86250c7e182cad280c18852386c3568aa515522aac4c88e4708e23a244ae80211f12394c5bb8aff16fe487c1fb905912ca25fc00480c101c6400c4b44d7da7022e3c5d48c2717d62f0462392fb181a2ff48ef81c90702011406f8d791db10ce6312863b0f6a4ee433793f313520ce400d873b153e12ac2f4833d11310ce633783390e721cf410f807109a217a40658a591e6a52e486d43399f2639540f682cf05ae3ac454f43338c7618944d487b5066622d46be834506720b5457e875b1caa006c7c94d7d93520ccc45a8b010c4a18fc30587b519fe4ee433793f327f202ec6be94110e761cf49ac54118f6a19bc19988b513522c049fc833b113150265c88ea517b12cb660e8bb517062f7c9c88381165935f65c78beb1782311c1c08d7ca7f30d2c96183250bd22a7c255960a866718ec9dc89a90f6a33fc45d8341066637b49fc91250ea6006ca02c4ab153d4fe69fc807127a2551a9fcd5d30b02551c8bf9615063d2cb63058e25183a30045c18bdf173a2cb402289131af2072476c53f3926248d263bcc7723654f963da8fc90e723cdc70880409fd311c45528fe8a78f0fa41f181af22154efe20e83e31dcd4e0e27f926d011e4e0a9dcc7b51feb24f431b88b89dcf3fd477393f2a7632f3c9d0c89f17ad3d9e7b38bc09e8b3d1462353999826306c4008c16a7232ed42148bde93531bac4d44d7da7022f048ef92fb1afa53a29c1c84f2521380606985e493534e0c49e8925120e380439887b52b4633fc6da84c700e61d8459480d3195603e4434860b0c4a22d431f85e91f0226a4337806109a6439c1a483211e7e2a9455484711d1217bc9c3cb81180639345ee53838e6238043da8e151e261e0c45d84ab1b120cd444c537b9dce0d626cdd6151b351e0e398878316094de66238bed18522f0c60790e317214db6047831e85832c1442782c09c031ed43988e00a62f0fcc46753058bba4e5a88ac8b9127a4454a3753038da21c920f0d08f1b2602348f04185830a06940f04fe9953229041a88f3f11de23ac33986550ca604e444d889f17d22f8c7f4930307da458446784cf0ffe1f643b08733289d4c0e1a88f3f064623bc20e83e4a5fb2edc3538bb4a59306d430052b993fa34245008e471e7e3f0ca17525d8c0a18040da925ca55349948f052a3836a4782946cec727e623b293fc32f29e149f69da8072a11f18948478cbca4cb02340da8d93248d49768f080ff0bca006434d84d0a4b3037c3088ac69c7318fc71c524d843a01ca90bc1ed1f2548264108e5aa15b18fc8568d70a40f136426e8c60a40724fc6df51f58cea537a542c0612475221619083a721763e2c068863f144e22fc13a827d06e62a144428136a36313242f551a39ff61dda442c8852c4d443eb0085609c1b11d423b83091c191bbe0da8520876b225c25b41d18c7a07441da80470dd3034409945218dd2002c37741d18a420744190863d01a2) (ReplayFast.packedGroup 6 0x1fb49a0866f0d121a645ac82190d4640643d08ce89ff701b415191e89f93226c80b4fa5802a004c00888ef06e21a84728d5df2509197626991c280f7254c32e87b520da01ec7e485e49c6f1f04ac69367211d31562da84f12b712cb630086050dba1b645a08fdf1b7a4b5232ecc271f4a18949c0865d18aa1ccc4a69133165a131c5944c558c4a311c3e08c552715197661c8625270230c471b8e51064640f4798865d14b2032c7f4c5e70b0e38a262ad1c50e6a1cdc2668c5514b139465d4879d178208acaeb91f70d4227a49238c99291919763129161207a197452c407b984e3e9431288bf171e19bc9c08c4717d62f041d88fc900922a1c2f389a90b0e13447538e510d4216f403d8f4a9f93032c7e4873b0e7a29627e4c337113120be41782889f4b1bcc19ccc0d27020ce27c4cd8501a62d827b1c9fd1a1223bc9854f39864247e243ad57110ea4a424c4cd9b2c2a21444c44f358bfe06d4b024ecb883a3fea49ac321064a36f495092c88edb18941d9910901a2288c0998137126a1db2738c3b3064239c47d481a92c4d39861d8801c9c7b227c60d4e0b8bbe0d32704c91317920d647238aa506e137e6392872d030e07726f5c3a51e45365e2a188350fc132fe26385e900c21d9a658cb5700162dca641c6ad0d462f0c0058bb498d738a42f384cf0d3d2cb670886eb1e3e3d3c26390c11a292c2624f8b018c3222ba57dcfa5155129f68c389f0944718fc8848da5257645d4503c5870d3d25a631b907490eb175c038831e8f0f3d1400593988cbb0c8c00b80cb0cba179c2f290c70b0e1986036869e8cbb569c730436385220f22060c3f106c500fe3da8a228047311c3538c1a803b37ac9dc89a928de00fc8da8afb00961ed40118d4720da18946f595ab277226a467f801d1f024bec325920d2b4a1a843568bed17862e4453e8d96803b00fc8368625236a1ed445d89070c1637acad58005277226a467f80c106720074991433986722e3a00ec7b519fe4ee400295ab1bd641b430588bb120e46d4312803f01822bec02580231a8e26a43308701003a2a94238852f913e17c45c380df1771007679f83710a5e4e44906801d08523c7c4b4873902b65252297c52f23661972330c9a90f6a33fc5288d09113e5182060cc0f17ba2ecc9c3807b99062b0201fc023236a2bec025906d0c4a1ed445d89070c1637acad593b913520c849458ecb0482495420e87390e760a1c06a826110ea1e4c269935518de3e0465f803f26462cf46be403f9852300c6088e3d159d008e6f593b9135251bc45087b519fe26a49dc800520da56ac6f588bb120e46d457d8625160200fc06083211f02182c3308c0517ba2e6c0118bef270e0e2c02281c90f5201ea330c7b519fe26a46f5866128d22faa330c8a10f6a33fc4d493b9000a41b4ad58deb1176241c8da8afb0c4a2c0401f80c11f02182c33087870e02072433b478786422954528899108e23424477841d213a356412380d515fa2b9c05d8f348cc30c845d58d8117222ffc1c581c902d30114380807b94aa264403d900102390306305937928de3e043058b2d01822f745d99387190646ca060cf810a5e3684199866108e217bc269878715462aa44d98e890ca6195438086ff0ad605a40e480c116f11e1ead68e1b10624ad43c6466194aa2a943808e1b0cbb07245bc452f97d62df45d78fe91c5513e65f08bb7170a37a45e6403fa0da18948da87b51176241c3058deb2b564ee44d48cff0cba00fc41884f90e762264191832123b63b9c269852f11da2a9472384711afa19845f08bb71ca62e12330c6ad0bdd0ce65f58339178114be7738c2917da2f0c6238c0f17222f646d0951e89f32c0427c873d20c113e658084f8807f2c0401f852f09f354e4b05403f8c4a006c39d8f270f1e12ac27c8cab007e148444c8323275500fe58086250116092c190803f0bb653e232ec9a9160241b43128afb0f6a1974b1c852f2c025792297c73d2c9214bc04492108cbb26a457d9063195614f4580906d0c4a46d43da88bb120e37acad593b919fe20c44278851108a1e1c503845d161202ec2f486610d0e19746358e08940f2bec831853d16020c8ca7c85db140d2c26312860b196230a45f68bc32812303a503c323003a25a486b92ed1e3e10a439d8b0913be29644008a068f0f20c457d90630a7a189419094f9017637e470587871e3d37e69928cb18c4a182c2478aa515462aac4c88a6f12ba41bc6fc8cb1183e2f8c5c38ba11db337ec5e74df9971e2ea46138beb1bf22ff201fcf39265a3562002c005073626a476c8b01007e592469d4eb397c22e7c7598b849e6b2e0c5ef8b9d1d670e2c759403f800a0e6c4d48ed916021ed46c38625236a0c8408095cb06ee213c123803f09f23c9a76cc005073646d457d804b0f6a361c3128f13120e37acad5860b064219bc9dc89a919fe4a2c765824124aa576c20e81b324de0354230929327361e4c7c084d3197e38f44778f629c7b2a94238889f228132fe60692131a0617d212bc1b3213900163da825719f218940024a239f9213ec9f2400584ae1ed467c863f04ae0ec46f589a9000a0fde5dc889f178100761918899256a46048319182800b1ed467f89a92772095c9d183b11bd63b04483946f000a0fdc1d8866f1b4632fc025909b003a288c71e8beb0ce62f7c64989689447))) (q (q (ReplayFast.packedGroup 6 0xe6c1a441ab8c2236ba018c931006102062c485e080cf17842f285891c6900ee39a88988063101c46e803b0d1200c201dc40711b623742c58dcd0646005c01d8fd100e642a40589200807701b40c590c68063101c46d88dd064643841668698802b0c8c0af92d508c63642009c323080e0ffc8b540118392186c383400f80624a640098015002201040078af90306405c4268b05224500c60c19017006224444de40318306405c97589bd0022020400980151fbe003c57c8183202e096c80c838d00762a046848041006220c43c987ad0fd500ee12d90190306405c0d580150026004444e8c8b26d6400451c403188d223b44fb841d085200ec53c400f802a00440098a5914f20204018841d1fbe2c543f6800f253210944fb803ba1a20dea018c0150022004c0c1901704b6406458a87ed071a1e840d5800f253224444578a811a121dac020803b11de3e947318d21250a2b3c4f980670062137c1eb40318ed6003c0c180110026005480b825b20322c543f6838d0f4206ac94c8911115e2a0468488ef1f4a34849428acf13e6019c7318041007600c41ebc3d7147100c600792990306405c12d9019162a1fb41c687a1035624444578a811a1223b441f8d9f002a004c008803113ae23bc7d28d21250a1b0456789f31cc62a246878b5929224482690ce630d420054008801314b24d1c53c4b59808a15c252cc183202e096c80c8b150fda0e343d081ab001e4a6448888af150231c41158d9c922f0e1c115806287af18d4858400f8306405c00a80130022448c0c1901725d6245c12d90190306405c3d081ab002a004c00882e70fda0e344578a8118e2003c6f089f7123e4892007c91704b640640c190170f4206ac17387ed071a22bc5408003002a004c008900114720f5c0058b590ed63f7c0408a7906f648fc49088f91cc6482c0079284937b2c543f6425b84b6245e58a891684b70204009801500220104697936b1ca22be46b08183202e06ac6908a59200228e43cf88af0f8a2a344ae8a8104b644e4697936b043635840098015002235e44de9299162a1fb401d8fdf01020a1414183af060e448423d81c91cc6348c6a592849ca31ecc398879084b7095412d4d61962a1fb412a8183202e005400980110706096c53c4d2f8306358248bc7ed0306405c00a80130022245c697869714b135e620e89bd2532002c58a8255002a004c0088d2114b235e412d91ce9af300446bc8cb31022057c0c089f89af3004c00883232b26057c03684051dd9051635b81450bde129c2a449bd937a35e26a5cc71191d26f64de86971cc526f60c19017162a1fb448881ab002600540088041010226f44188d4b113629647288383115e22743cb936b0f26400457c879f1471352e5408d090306405c4718b150fda24446a5941f002a004c0088fdf01022b044778a7921a210741bd4e7f858e0a0a6bccd211ea126f60c1901725d62c546a58183202e1fb448881ab002a004c008803b010235e45528aab1b5625747288383085222bc44e879726d60f5c10d8a27050626f48904e518306405c58a88e3002a004c0088a79072e510444e936b080e54da6bcc183202e1fb448888ea9a97005400980110d421ab47284d2183063f22628cc6d11bd2c560c19017002a004c008889b21ca2962558c9a30be127ee57386b71f411c3e6a9919a8307005400980111562004c00a8011008200ec4fd8a390e1e398c3e68d210fda55dc89c92850a4218ec91e85372532118c2648b1513e6060c6bc8c511a9535e600a8013002200ec7ef85df21a619e48904c518cce1794a559332962b0054009801113f628e43e6803b008218ec29b84cd0e1e398c69087ed247a4a649428b152aee44e48d98aa508e249648819120962b004c00a8011008200ec4fd8a390e1e398c3e68d210fda55dc89c81ab0c7648f4558853925324a142de842912261ab4a8a9121039235e473f49fb802a004c008906d26d62c548908c5127da27ea628cb15224218fc0088013002a2ac4942804120da4dac1608af909be55dc89c8d210fda3dbc4fb8c51099e566258ac013002a0044020906d26d60b0457c8ab1250a55dc89c8b152abd41b60088013002a227c52c9061926248fa58ac7cf162a4a6469087ed2aee44e433c8e631eeb24f431b83b111812c5600a80130022249458a923f14b12c560058b590022004c00a8ab1250a34843f69577227206ac44f936b0f82388c31b863f1cc62c5489089190d4636ba690c015002600448728f5119fe1f049ac4b198f9e34824bac63b24051c3e320870e835706ac4ba912107662c627a7c693235d2c664ba91210c160054009801100763f7c37449758022004c00a860b03563d3c9428041007618543088e6314721c3e3e690b0835706ac80b860b002a004c008870f1e9e2c62387c013002a004438791210c3e3dd451c470f92ea1c3a7bac7c3224525d634992ea8e1f182c8ba41aba02e182c00980150022010401d8fdf0102418451c90ed0c32187c0d58f751cc644843688e6920da45d43878974a0db17842f392a70e1e475c38581352a3a0c6418d8e66a0c3182c00980150022010401d8537099a48827bacf750f21400626680410076400431a87c30a6d40062668041010a0224043803b1cc61f0c90488210a6e14d43b487310c76188c31e85d105ce2be480b92852242) (ReplayFast.packedGroup 6 0x39043f540b981720212565d2ab1efe2b2a95ac00f0a42215465652a78896127294cd545270d03de0db88fe807b03dc01e529387620d22843d0871825473618082f311192ade4948ab698fb022c63e4ecd8f863b32146ce410519125644784951115400e5d2880117413e668bc88fe851b34dc8e6828c933f1adc823499d8d2651724a7c93b11c10a3636a800e828f0f2c1e49003028e26744cf8009051a253a57dcafb208d39ce7c88f991ce6003a942c0df070a38ac71d8f96a03b033480e527d89f63b6a8aad1550ca949c60db8520a4df037c92c838504563cb2912c0df1e5a4962910c2cf063d47e62698f6e85df08a418482ee8a171cc428551e39c8e262a8efc31f111d473e192832701094706429800ea34f107c6f08f6f13ca27a472389b119323e8c1e495530d520a4c90351998cde19528cac0cd07320d228c3ce0b11bd460e53b880c9b7736ecae9518192361eac5844f7f8daa3dfa8bcc5b90a41450620e909ca2731a9cadf513384f2233a891d24d068d2cf635680d516793e6e399880f1f35438e351957c9eff1b5c0074f2593e2391487c433186620212755c01b0e7a3e4a67ec7570bd1326e3e688be98ab246430890e29097046c08e80a7017d118e424884b001d0f5e04683d6859b0c8c1f441499936392a00ac323002a32240a4401598aa0c8c15492d507c611341818b41002a0d341a48625011e0c8c81e88990c0a087c5b8873f1d5601c42af8f7e802b0c8c96a82a907c611345a08453011602c40be80150c4a3cc465e86c7207a4d220a4c32302920d1c1a48a5707c60fa40d78cfd001d052662a83230736448c52b82ab069a226439f8085280202c41f28463001e06dc166814888c702347928462a2470f8c1f490d7035e2d040078f258dc63e4445a860299fb02c40be815f0c4a1b6455e91e298ab0c8c79283fb075a295c1a483e30fd20fa421d843d001e02c40be8b4102be18943028cfd18a9448647e88ff1d6e06dc0075115a2c20d042f2910d8b0e179a876c44d22194396067818d0bc91ba631f83b30dd14386046808f08c1436eaee804aa1af0fa41f181af08c5434e68191aca1a32a948d950c188aa114c00750b78dca003a064c0c9010931be6d2840306462d0444c866d07d21fcc6374c93a32a324c04250b198762fb45e18bab1bc22f62856c3210736459c04581b3049a4272057d15f06424d8476e9167015e50048d3909b898e1d9276ec7311b121d8c2c4915c83bf3b740ef509185564d2a839c94329c1419e49591789cff120c943420b841639fc9fd4ffb89de3d4e25f85309c7f4f546058b8d0c2a2fea258ce3f171a182c9578bfb09624232774d1d724e138fe30592af09624f526a3c7630ec2087426780729a33034c34a85e489631cc46728e1109612dc616b821e926b585cb0240898f660222258c9350961216e5f986a717fd205e6198c1f0d4e304a3f4c43f07c51e2e21f800e8d1f311460589fb183112c619292a10c0905260db8e3e81131cc48fc4087811208fc4138089047e16242c591810752021c11d820d0f720c741404087810e022411f85891bb215fc042873b0aae0524068834500964c6c1d487bd2a7e332a043c08907520d241a380cb041a12c4042c085010d12c6044873b113108fe1d48f6d24a249f2044c3a9112e0c9419387b92c1612c41738089098e162485b906701a20cf434740898f720c9c19288972c160ea418e80890afe162c2ab85e901a20cf4af7408985ce1ee42588dd9063a42dc1938325112e582c1d4925120ce01cc0688d47009613bc2ab878d2c6221a411f40878112021c007423f894206a411f468d988a2e3460c8bbf17aa302c35b8ee91e7912c6258833d064a034c06880cb0e720ea4b05868f0d1a01cc18b8289009613bc2ab87e90f191a3e2c484bf00e6012c68c468d8e72216c2bf8f53096e155c3c5804b050912c639c87b910b647ec258414987520d243468061029112c634688451ea505262c485e8808341cc98788450f720104446831911161ce43fb87f50af201cc7ef878d16a255648e040418f72211439c930f10221fdc3fa8fdf0f1a08ec2588041029201c49db8b5082931ee498788110e7221143fb87f51fbe1e3411d8b712c02003c0a480731ff6205c985414989620104037806d029247045a8868f2b66199c1988f0ca0eb05343355073901e52c2836c3fd087e1272822c2410f723f7a417c7cf0c7e45b4025882f050d4066428884f001d405e35b8c1aa00318843004cfd99fa156c36c866503021ce4a7d4fdf8e7242427e4cbd117ca2eec6f48b889f4b0e647d44473a606348c368869501fa11ca7a8c6352009047e310892b1a461b4439481a7023d3bb649586d11205398e6858c8a9a2f345c7cb4e5181be323c71d8ae69b5f208402b4d7983da092a6b0c0d51a45352e0688d2f8c7241ca690cacf1a062b9a58ac89b17d52be67d38c9b122d29e644e8be294b30e5ca5d869913f113065f6800b17bd07c61d780470f96086c0f8915f2a66362419384c12c1528e696389f78dca1b8c52c495b8d6e256a4f9d20d299d275e01a803706ba2c1a176c8eb05da23ba4dec60f0e0124c635b92f68e3b1f1c55f84cd0cfa455c29d871d20891fb649388b88fd711640074707980a2f8cabf8bce87ff4dcc47f85b912010f5e0478462859b180c317919084b7)) (q (ReplayFast.packedGroup 6 0x35a40ef54e1a9be3d9c5d48b8f0722591c6ac80d5213a08841c58beb127e3c4c3e68bfd1ad6182c3cb837d003a30e431289511819537ea6f8ba9070a2e3aa6fd003070a53765c58801170d53664a19251093612640ec831b00e5535e7bf8902a9ab21343d68fd7125a473636591cd1af1534ea6981ad002d534ea1a81ad02bd4a9e0ea92a6a99f08441a640a38dfe1c042ba80a28b3f161c268435386a620f42cf4f4f926e3d3aa46c7b323154ec635e842d11dd2eb65d6906113524ec29d0c39b06420dcc67181b323794b26190957922d322647e1c73b01093b560d981009c6f3cdc0424bd1a39e2262322c64519c12eb69d08bad20262f42704c7c715692f469d08bd11bcb18dc66ec7c119b92f465e28bad27422f34a468bd107360c843e08d871e262494a674bd381f64b725e8cbad274218ec5e3c7c71b0d2eb65d68ed5172a4e845e887c117a6249491e8e231d3a2f1c31f94d317912f4ea6a89071daa2e545d694d5127e2f141bf893d179a3b9c5ec93a10f822f441158de50c762afc26691572b1a14dc7048bd309a63f0c6d64de59daa2e545d694d5127e2f141bf893d179a3b9c5ec8bd104564e845e3832725921e8c5bd8e09008a07243128fc322d238dc06a8de506bd53569d087c117a23b545ca8bad1d3a19f45e48bc7064e534e43d8b7a9dbf18fc6d44ed587623b7c9d087c917a22afc5e38ed5120e35245e48925127e24f45ec8ee7155e2f3276aced527413b7e9d087c917a237ac1d292452b8e4fb431b8625178e241c0258bcd1792137ca548bd90d5a533c44b80cb098e1d844078bd31dca2a9472188811dbe36b2a67c637179a18945e48bd90d5a2f445e384df0c164e84a5e894d17a552f67728aa508e2390c2fa8aeb1b5952e679c93a922be52d639a8084a96319cc53154a9924a45b2a4ad08f0bcd298e3518a6324152a163b68a85235d523648c948ca7432f3c83093a09f8729b464c89ed154e0d7c7e18f3ea91b41845eb5483aa5a565293ac63f117d168e2d182e512d52b468e7834c873b0c7449684471aee0e7456881a724e90e76223839d09313af62168ebca8fb1acc0178700a3271acc8c954739efe2402a33c73b0e7a500240cc8191a8d4b8631191c49297021c85343638012252c4ab92e106c5517e31c85e51a2a0312a2ec4d328a31a843004fb78c5a3eda8d3c7a3234d38361c58e0ca5730d4495c43339b420cca8e9c91323a550b647195aca81717b4a054e858c223a1257dc91315f54fae06593ea98ab19e462a4b0992362c229bdc35126f546068e7942c95f31e8457c4e0784aa460217bc9131c0d057617b815ca8770cacada519582aa586a752c6111d4942be9dc90aea1db0c94a1d4fa586424652740ce8106610cb619490ec82c70c847d240cb8656058a042c0cb0109053e0a7808482ab055404240fb81f60212061c0c301090316062808482b7056c04240b5816a0212058c0b10109058e1968084814b029404240198032058a0afc01902bd059600c8164820700640814017802e057a958c01702c903fe00b80fe8203005c0804107802e041a7f6cba919b22ff23eacb8f175237245fe445986423e9407a8d4508b2115c95292b11fda1bac12687d50109083e107827f05021f2c02542df811e022c29082dea89f306c61386a318192ac635b8ab09ecb58646234a39947256240c1485d92523d9447e890110ba112c0c15415984e2fac0e48b8e88d711ac5f5540ba82a502c2f8899b01be2dfa6d0cda116fa2e5c1c28baea8832f345db8be1170a55f4601543b842a07fa708ce111e620212a1ccb9f0d4e2e72a12cc4717ae2f046068ba9250a2e3a40dc81b14621ccca128e1128714b269648bc6964b2c9446b8084a8731bac042415182a20212a13d15f01920d22a12c55d098e27caa0fc331129950762ef95e724193f1e00592d521223f1a198c32f0661004e0c586990d12032c1648012a823104404388daa2ef15cc8bb5409912e0ddc0fc9166a207021c0e64e398d464a5a374c0cf0d161792193c0d1076618fc02691091cf61ba40d38e390c66041c8818327099e42e4a8b834a8c6718cc72c4e398dd20ecc31f8e7b034e38e495d8106a6d303449b4532d81ea423a7e8caa311dd1db646e869d1fa11c7e31f88bc8c670ecc31991750eda1c7c73d40efa65a1dfc0778604a80b06dc65753fb81a200a29fcc00b17fe369402593f3001636945c88c3b178654d45d5887b0f8235c445f539b8c76326a9a6c76b001640bc830939b26994fce8309324a7cb3ff461053d58c6e1f3c66e4ffd9ffa30a29dbc7cf076e32d449f831d0c7620bc0479570a757071c382539b80163984830938ba6c64de644f902ea6d718944a953599dca37fc35084d3248d3a8e44b8ea326594d2e39d8665206e4d549a4d0190f25320e5db8c8317654a8619292a0a187180c861812ea65b1cec39e80849aa313ec793486392023544431931188aa003a742c7051d0a38aa17fc2ff04a14c0e3e08e22a5ef1b4447e52ed8a0216a40468df8a2cb1b8c8b2485f90ba217c0075135864e44d286dc7c92a9254d41d890daa5d71a9c77252a186420c9c9508a9ea44f150c91352c996f6186c5e6529789be4a5a7c2c00f01e211147c2525d8c02181492e81b523c2179a963cb991736266c5d152ab8866323a866c08d01162192565d0cd1596) (ReplayFast.packedGroup 6 0x3bfa442c4ed1ea520063698e788053230c014931a8db7161c8bf4123873242e2014c029058a18944a9850900520b1446187872732048c44286db10c619bc3398e29229e44a40f0908f2546426236dd33910c614246b790031186048c7b38787273200a41628ab9273a4084680880116462d7cafa8f4502d22eb436d8de107e63dbc723945d1f4505a6492945522ca28e2091c169024539b603785d30b0e42920b4c0290c4a0b12091c8c30f0e4e6401482c50a122ae49ce886306420e6c6b58953120e249449e9003024601346b78f45225239c4353867329ba072430d81688f0f00a41628ab9273a1ffc461800b1e8a18944868e6d22521e1c9b5914f0bce400c091866f241a02ec87e91b5073622f4a6394dd0392186c022811d1322280452a8ddb0e022eb43508e9724a6491c2598084a36b18946c350fd90c600a4162850926d635bc55c88c300163d147ddc89f2be91e1e3ff8029058a218c73688c300163d1455c939d121a1e1c7dd8e33271623b27ddc6250ffe090c6c34e6d9a3e090ca7a4787954a1e1c4c88029058a218c312850915724e74461912912a6400c0918e6d265a423ca6e861b1f7539b64618ab900520b143128aa50f0e254c0919003225226449ce85e70176531ca6e81c90c3635d23c3c029058a4dac55c88c300163d147198f671c86391c8108029058a189480181230456470c736835e80532ae49ce90211186137c0148f670f0e4e640058f451c6643f45528e432386400c9ea91290cf24d34a6e955d236943f655c939d1186002c7a2890d0ffe386c477912921fa53d431b824311711e1e46180291ece40843c3900310f637cea6e8885913e46d23c3c7872252230c0148f672042137ca9894dd1d7211c4552888515724e74719890d159d1e1e46180291ece408426f8ab9273a183448c8787003e28dc2388c99154a470c5609003110b4e8c7a24029a042142455c939d118637cc1cd8d67225224649a1939929620724a6e8029110a01329a1c8c31ace44a43c38ab9273a24641cd83211be6408426f800b1e8a52f499cc89f18591e1e35686a30f0d43f64618925127a4ce47a24df38c1a185489494dd127a3e2a55cc8c31136591c1d68ab917f218ec87e4ab99186226cb239479058a142476f94dd0c2a230c44d9647075a2ae44628863268628dc2388c99154a37cc3a48f45271623aa6f9c8c31136591c2848edf204251e416284df075a1ffc3cb87cf0eee400c110822b1ece37cc84e4edf927e3e2c76f87cf064d4d0e461889b2c8e51e41628ab91336408255cc8c31136591c9a18ab922514d0e461889b2c8e4d0c7a286ad058a51e63128054a687230c44d964700164e649a191290d46355416253439186226cb238ab9913e2ae285bc6e3216d450e4a1831d0baa450a810c86329c9341e2e7947890c7230c44d964710c621347a28d0712164ee48944d079186226cb238d072c3a4e72683c8631062230c4268f451136591ca7c8f67085223b4555895d003a4ee41be83b32252232c81094dc90c7230c44d964729f23d9c4318f451a0e241c49f893d273a38cc894950b29ba07241c09343273246cc555895d119611da9a1c8c31136591c3da8d07127a44a449f939d10c63d14a7c8f672a16537433c82c51aa20e040e48e33120e473c465847714024ae472391f126860354042950d82b602e2a85c8c31136591ca84c7b522430ecc93a4d0790c6542468388c31136591c3da8cd69a0f230c7a291291136591c3da94f91ece537467f8e9d273a19e46be48639186226cb2387b50ffe24944458863175a335c68394dc90c7249443185ab2241341e461889b2c8e1ed4a7c8cff1a0e3a7416255099186226c9dc9646aa0f24aca80ceb71efe23f2a70c6d729c153fe36786d3001d53ee3dc82410f253eee06a80f51f765372041d01901061e4aa7cc8c311363634b235479925a51e2a78c6dd0db2003aa74c88d1e322192a72cc2b100230d2a3ac505011e214c2d492909b1b0e6c00e4d07a0c23d9c9dc912915de4e7265ace491a0d2ae69dc91b529ba30ac4618d690c6e3d9c65a900315720eb41628d8d10f62fe28dac8a11186591c1d988c32c8e46d4461871f24ea552c4838925127e1e5c3e78f4519a64852865c3ab24a20334865849a95bf250c80c8adf28e95386225928ea9bf250c36786d328eb40640078315111944a68948c1ea67317b4356912925e11206928848128e9048e091931aa253200461150f18c8644a2162cc0910023012091d0f1058a0df4ab78327003a334499c812322f94ce6190940911312fe65fc880117e93ca61908f28a1e30b141be9339175243c45f55339858a0df4801889f17c643c61c6837f2c8e3d9c70fd54b19a70134014495194fa3012014c0d10c7e3e2c884893d00510b1670f900329ba0e2c9ce94df1ece387ca6e90030722591c1be87ff127e334c66882c50f2e1f343058df3213a356411080d521e220043128c35181225445fc50f19c3e400ca6e83912c8e537c7b3893f19a61f345fa837d058a30ac3ff8df31ab2035484e822119a2182c3cb862512a230126f9c443088a003c49f8cd1064237ca70fd4df1ece0df43ff8ba9171e0e2c1c88beb2c8e0c8449f8d6b29c24a542228df383be37cc6fb90f1265612042e585db0bba4ce42c64df38642387c10f41df927e0c84206831b1be6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30741cd80f90f8234b40578d47043a1d5c80193889d073a0c66892f7187531be162832698d7131ca0f47bba0c24e02319c0d1197d0786026863303c10486090908e83c318940f09061264a1f046c342c183920e2c08d41e18c4a4fcc0f085e71652400c3e095d083c331ac16087bb03c238a2635c9a927e51eee9f984cf098e0b045d58b9117860e1431293110bbe41843dd8c47117224fc4d480f9187614048478c6b00e654f42da8c6e85834fcc3128605248e06d48f085e7099e38a407f9505016a2eac5c88bc3070a4c4483087bb0582311c45c8c3b127e54f407c9161283a31aa3b5c625248e18140da876aa623418431b8cdd26494bfe06285e4a5ef303c30a8c0f1786037c26f951aa0db075483641ff86463cc497b8e1105563dc417f81fea5ef0c8c3a09115010a0d32957c7f70ff616cc2af52a387c6113c226800ea48701c42c595d2a45f037406c8c60a37711548ca51a5811e022c29091baa30f18ec957515d874e49d2894c8970e7a1cec042875a8db7189471486db0bcd26964d289ea83571a8c0d551098c4a400c2f38757069942ee06a8139017142be84488989d7b3af4681919ea1131cec39e8084a0f71854942505ba3ea212a756ca55154a3ab27d8d07b15cd3ab6353861b12260c2c75691f51f61003606e800c9f8f0ecc31f910927f53d86801874f0bcd324e964917c8cc748340ad82a308060fa2196c3291e623a5c81f8c9302b60cb433590c5001e469433140418e8a22847b08799008230ea756d3b112d643ec8444cbf96da08746ad85e70692131c8e74b6d869632fc1a74b2d913622745f58cd917c5130635186ad098121ce35a86b912ad0da650784f50a720da44398792892f18ec24b95d5175d125e31d8be500162fb41a88b6d154a391c721849717ba36946d18da1172e08ac9bd8bad0f9a22fc88a8b2d09a636b45f3936700292db6830800b17da44a448393a51d5a490c36490ae892f002c5f68471092e53d45f086ad16da52645be86111c55125e238800b17da125c33f868917c22fac3568b6d099a51a25b6cbe517b63dac6d28b7c892f11c45f2800b17da4d145be84970d421ab45f08b6d17b6137c75c4b6d927a490a24bc47116da390c723835100162fb45be80df1ed62f6c264863b097e01cc2f291cf010a125c1088bc520b64aac851834722ba368411082d104860a027b5c4df0c2a3daa5b6c00b17da034c34585e512d2182c31f863b17c22df4a7e8bda892f0c8c1a8800b17da125c8b090bb02a63f1c1f244978b1215ec8c38b6d092d42ee191835122c201cc85d92ff053e2df45cb8da1277e037ca3f51878992133c5ed955d17c54266a5592e9213144a6ae28f3f11de561420e94ab2133155440986870cd6515c0ad505b86fa0ecc9558b7c84b70c8412d4b15962a2fac82d889b17d1416e398873317ce32fc1a5905b07620ecc1cd96370c4a179c3a788b9120e42647118beca1332f941cd8baf17b60ec45cb87a3076620cc7d38c99154e4a3488a86252c6d2c560c680611a8e2c543e08be8997f225c65f91ce99b33364416c699082e20b266cccd9204334140698f53883217a43af84c715a133667a982672006504a575cdc915d63362801c73729693d4e13385e8905b1a7434c8d05043a20b41a68897239e37362638766905b1a6410e869d1a0a177c4164cfd9b9a0c8c67e869911a208748c3834d105b1d9c41694b499fb0c8c4fc8d051056034c2328cfd113125067bf845e924f543c8d9420b8476082a3f6c77f09f62f42315c62b21321814369876ba3c2541426885e6834f37949dc81a689cb01cc8eb87250b0217820d3c9270c6e22f41d887ed1ad6250480184e50ed6069c830885510a621bc7bf800f0e5a06a47a99020a1fb2fac5e08c39175205246f0440986061022272c9270da2139481190988ed7249c97b81a7124e540431b89411ad622f41d890030ed64ee4877d06129151dae3b590612043227cab95003924e00aa7b3c8fd29e63dfa66fc37d1179330e0ea800e834f249c31b88bd07622e846b58bb919862e1c4a08cdf005630ac5fa887b034e30127a9c92728aa51ca7a2d06118193bfe91794729c67193c1e54d6990c62ae46b4962319a225d469a87970f6a18946df8df3913e2546615902f17ea30cc4a88c1e9b7f1ed449f83a118fa58d48778abb0b721bba669cc0f18761e5c84e8d59044203542f94bf990a6117e9888900834f18dc711923d277224f40b48d230da253dc92385012a0a117c0d38eed10de1cb2460c93d0c6e230255cc2c510c7227c5dc42c58c7e0e9c66888bf2a961f3c66940299186226cb238df300522fe4461889b2c8e0b1491e8f44858b230c44d964715724e741628f671c660e046df893d225207244658ab9273a24348108a0526710b160148bf91186226cb2387cd058a182c6c342c580522fe4461889b2c8e1f3431d8d871186226cb23802917f248f47a28dbf127a44a40848ab9273a072416288630d4e4e64350863b2b75218e0148bf91186226cb23863b22522ae49ce923d1e8a243443188c90e01218e55c939d121a00a45fc88c31136591c3e6886314a234246c395c4858b230c44d964700522fe491e8dbf127a44a455c939d1e8a0b1433c8f671cf31f3431d8d869b7f230c44d964700522fe431d8dbe9ce31ae406e85f09a030ebc9fd4a39885a) (q (ReplayFast.packedGroup 6 0x18445a18a63248a2d3a7bacb5f1eea2daa74fcb5f16d63a7c7bac0991eea2cfa74fcb5f16d602643e78b3e96772cec5af8b6b01322cfc5b9c3bb0f9e49d2460c099167e2d7c5b583b116be2dac04c8b3f0e931f3c6a443b796be2daca2b8b5f16d6026459f8e9f16960edc3e788c116b6242c3a48b7291832d7c5b58099167e3a7c5a587cf076e2302994c099167e2d7c7308b6aa10b2d7ca0e4f17812e026c67a8f1706e1401e4108d1d1339047e08f85e49fd7173c0074daf8d2242125afc099167e226c44e8b6f16be086c7f290031b5d3f9641685e9099e131c85a8ad0928324aca838eb710a6250270fd0030bd134a63e5821b068e225c69491ce9bef400c3b24dcb829e01ca67ac6a30d5a32c2131c3970f9652e2089c0d1144e085c935409982262dac04c838d1696226c1738b6e8133044c5b593fb01321a5c5ad409984c601d403b805100f2013c0298fe515ca044c5b587a1121e02646a98a89113a22bc5af860b0c3220b4803409984c6044c5b5890f00ea01dc0288079009e014c7f28ae50f42026404a826b1fd608ac1008b4315d22d2c67a9405080e27f45a38d09084a227417b8cf316be2d5c9a68b6699eb01d403b805100f2013c0298fe515ca026404a811316d61e84135822b16860c847f5820104c6243c04b8347069a0e6405d8b3b0c3a372c4574ae986421044994426396e6098c9598b6e84c7044c9fc406586420192089d45702262d2c11a942282270954233811306fa0e2c1bf8b3b1c3e2d0a089ce9f00ea01dc0288079009e014c7f28ae504aa044caaa94a707da0fcc20e8b470646098c5a1842916e605a40d38925120223fc786917884c70c8c6fb909d03da093404782f92545044e74f807500ee014403c804f00a63f945728099012a28044fe89c51a12044c3cb87a30f3a2d3c5af863b1c462dcc5748d8704022d0c115826295d301d403b805100f2013c0298fe515ca09547cd8ae9264633d45a15323873602ba089c9c5132201d403b805100f2013c0298fe515ca026404a80971fd609ac100822104562d0c190839b19c60d2c06a80bb0226034459d4fe59fca504c7f29323239e227444d8b5f16de40b626381e69fcb4fcc9df8b6f205a4c8c1918b4706422d0c9f993bf16de41845b5947f120e517404c8097083e11ec5008dab1fca22ba9f9d3f327f248fc5b7547fa64609543cb87ab088a2d3aa2ed32328ba2dac1be801ca8bb0e1c1908b42a6470144029807500ee01e40278ce52bc24c8c028805300ea01dc03c804f19ca578444f9457a0c22dbaa11c05100a601d403b8079009e4c4274fc919121a3a7aa0ed06116d54fce83093f2a82754245b5540587da1044aaa8b4a9fcb01e403b807500a6013c02884b11fc94efe9df93f8a7f7226c5b753f991362daa9f9cb6f277f01e403b807500a6013c02889a926214e7640793998e7221143fb5323913a2daa988c89f2bc145c625f85e69fcb2274af04e21988e4d8c7104db18e663f926b8c32122e108fe8e7823e96330a8c1f442378e66206c11b8ab4940f01cc8eb8db081f34c4407c482f8776034485c91751b4a179c8728a0681f303e44a980f91cc218ec31f804b01f235c41db893f063a2c649db8301105d1f263e494b89ae3418462380f90f9e35c464293229ae303e431d863f076230a43058d7117fe1eec5c88bed039230eca5893f918394e26696882528454dbe25c85eaa69b203c99253438ffe201c3b1873318794ce6a1a8608a65b03ec05c53258e66565297bc92b10aa51ca630cb2f15da3182957c8ff11fa11247bf5223a9c22b7a8b7c733108e1fda8a8c7c522dd39ae3fc828b1cd60f2283ad61728093c8e1db8f22a053137ca5e4e9f96e6069c5ad4e0d80162c6a6b2cf31010932161d294b8943b056c1f44a15a5860d3c0309594937f177c2ec8cbe936b4dbc7e7866a8ee31eb48c5476d864232222c9cea7141e06d407f44e786424ca20f0c6232576414c2f38b290092021403984ed03c108de3d8918a83cf20b450e4199899a20b40b9c5e92006034c6828d6511c105c60b892230ed905c664288d880bb06340c490750aba02e2012c7ab115e2a344ae8a811a122a246a980451b8e05c4274805d00b605cc47688ef033238341758a8118e22a246a980450f56017402d830f18be25ac2d2807d0ae22dd413589b5145228544df81e70ee2164c012823709764aac27341738f5622bc5448d53008a10dc212843520520c3c4da8b7504d6079c44e802482e305c40b9811c9d0703142f34d8180361d049574d5f8d12237a6a0c0cb1131334e2148ace94cf527c41f842b14cd31be5a4808f1b6d148e291812e83bf1f1c6a040f983be4fcc3e3863b099a2afc07c91571a5a14ec74f85d12499212626985368a6703242f2448186622262222c3212c12473a00ad115002907862c1853283bf2eac5ff81e118de2e4499283ad265a3604b0e8c3b25ee077c50b8cc51abe0884671909d27421114080918083bf2eac5ff931103c231bc992932d1b022e44b0e8c3b25ee0c8461483ad22a20d4460784df008a183428c85170b7a12e4830893f1d06588c6238cd31ad24a542228f09109212040ef825b00e6176c2a7858ca65b2e445ff89a918761e8c80992f6a64b31bc5c8931118522ffc0f08c0f0c1a2eac5f681c920c2311c9c093f3135230ec3d194b125ee) (ReplayFast.packedGroup 6 0x2ba657485e095ff475c85e4ae99cda1342572c6b7250929fe44f94ea944b06c48bc4a21976e2ebc48c8a1ba0c22f024ebc907247e375213ad1cf06421e546a889c904f609d41a745318fa214c249dc22b187100de4969165006d1f4e31e80d10fa624ec92849558c7a1f4a49dc4c90bcd1f4e39691c68a2b473c31e85148e5b473c28ac0d122e10a060ed90f0846f3f84396403385022cbc0198a2082e708744df8766806f333c0074035a39e509a019c033161e05cc5938515006a00dc80f89391b6a1eb468e8039aa8e238418d8698806f208428a40358a2a00cc587893b0d26333428a8173164e00cc5878db51a3900ce1408b2f144200e41408b2f12aa2c1c1c18173164e00dc0198035113a2c8c39890412412080458987ab1b2900e63e98b33160600e457f8281165e2554583838302e62c9c01b8033006a22741ae8b2313d612c410d8dc7023202ec7f2403985022cbc5108237166e002c58d8281165e25545838383006e00d401c8d4b257e2c7c58b8f2d259508de0688955160e0a045978037006a10a48d489eb1c8e268c55289d7163e46cc58d87d316664afc4d68b170c1608da3e9c2810fa5275e14080d1075e18e46a58cbf263525561408b2f02e62c9c44e8d3d1645248e1948407024514561408515165d145e4919410846f00d401c85f5158e1ab411b4281a0c22ccc140889f16450a060b989a9164d08de7068b36833323fc47e933f216d05ce0b98281046e2c5c01b80351d3a35343cb837d292629b44f6835d07362c1a0b9c281046e2c5c0198039165e226c44e8b33164620b40cc92c116262bfc3cf861f292629ac2748517097205ca460cd371c8242da3ccc6e328ed10561fd83232bc63c4485b4281882a2cbc3cc8939144103263b28769112e1cdc39a8d2d01920d32094c21b07520c743e2915f05120a0426592df283634a4a1e804b02522552265c3a90f8a086c18e828922be4944207882319721da439a92c3099603140254799882a2cbc3cc8b33113a2c8c46087970f3e1e845898d27160523065878415165e23045838383006e00d401c89279c5e1dda460c7991666247c3cc8b3311822c8c4108927161620b44fc4927882a2cdc597892716061e844608b2306422c3c4838039084a57044a68b2a924f1e645998927126e2c7a493c237162e230459187991666086ca0d89d715fe101c58583ed275202ec20a8927161e2cbc01980350c3a04644c88a011be2247c59b49d7a7520e5ca1d95b10189249e5878b2f071e0e3457f92bf1605230620a889d165d1e6620a87d28adf400c2f344158ade10548308b32882b10544928b36882b105449e8b1e882b08dc58b8415163636943128aff0f3222cc7544799846e2c5c3128037006a00e46a48d8706fa0eb45838b0f08520d7c4f48e47193228046d68ddb165628c45d64415846e2c5c01b80350c4a1f046a48d8706fa0eb45838b0f0852249a11bca25166e1e644928799118208dc591879d1d822c0a11bc237163600d401c8799143617dc51d89ed132e289459b81a7163e230420a80331172182c4eb8b030f462c4cab18aff0582350c58749d791760df4ae389d68f332cbc51088c10f322c8c3d08b030f3e2c4c5128b37082a247c41088d92012086434c4a25918208dc58d8037006a00e435b85f7146e32646d68b2b144a2cbc3cf879916262c8c399880f1cb528968308b33113e08dc58d803500721adc2fb8a37193200dc6d68b2b11822c8c399880f1c122c4cac087a31605230611b8b1b006e00d401c88c1165e286c72b85f694371adc35180f9034e2c7a460ca1b0c26185c5898aff0a2a182c20a8549899a0edc8e242378a922cbc4608b1f0c1e286c2a48b2f11822c7c307800b166e00e401a86ad0bea22745918037146e32646d68b2b0f3e08dc5894a2191362cca50dc037006a00e42f948c191821a0c5994969934617ba460c5490fa7226c5974549882a3fd40058b37082a00dc01c8b1f0d5a152451b8a3b08e232644f68a55154a36b4595906116661f4c4858aff06e2184420e88c1160e588c587904703922eb4380866f065923060058b37006e00d4851909917591f4e31f915d160e36a470d8b0e8a93002c59b8b1f0d5a00d401c85f6882b105459785490adf2c8c830889f1665152620a87c1165d10563cb8037006a00e42f984150a2b2274591413381a215bc0898047075e074c8e78321147e04ca20ac6130f862c4a1dbc7370e6a3a0a120c90728d64c8466a8b7115d1026e0a880b881330c84120928b072e4a0c75094670691025e15582a302aa052c2a98072812b022c04692a321ad01e649c841480ef418460c4075a02e3032029cc65190623aa028ca250a91013e04c8b3f16be2dac1db804f169e1f4c7ba404f9d0a2d5c5af8b6b26520edca7a84b912d202ec31b8b3b210a2dbc4608b5300ea01dc0288079009e014c5728099167e025404b809b09be185428a8a21132e045406f8b431bd64c421dbcb5f16d64ca4742908516de32c459d88c116a60edc03a807700a201e4027805315ca026459f809701362d6c67a8611280e56fc78b8a5514a22d9c50d8d0914fe20c49db8b4b0cf210945a18b47248a0ca45a78b63129a1e6caf04e85967642145b788c116a60edc03a807700a201e4027805326522b945af8b6b01322cfc04b809b1d3e2d6c67a8e850ce6))) (q (q (ReplayFast.packedGroup 6 0x20a44138d831b0a24dc40890c91102019c71a8be31956054c60f8c2d0c162f3c9e49047154a2a8c72384711b5626c41e8828b0fbe0a4414985c9177211741c18d9d23e2088418294f1001e3014b03858f0a9a038c2538e088b93182c190834d06920df41cb88af16e22c4c8a6851f1c1d05ce44e8907210641fa04dc89d1136228429e8c311836002c04d85c902e644b46968cab1a32131c3af8485a39e33020b9c89b1142172444e8c310a7a05cc04d8485103630fc3ff800b261e1c544768aa515462aac2388dab14de25743f1828b11362284a488b8f113a30c42428f5117fa187c379881b187e002c9878d2d104a208c0698cab1a32465c263875f0ada2f5c8e7834b220e467c148828f069a4e3c1be896b07da2fac64589db041211d238ac81b187e14f438a45c98a7a05cc04d848511362274618881b187e2284005930f2632172438ac7df1a5a208c0698cab098e1d7c8e78465069a2f5c1f6817f079219a44d886a11fa11726450800b261e4c6444d8c27090a2274618881b187e1ffc4768aa515462aac6d58a6f12ba1f8c1458d2d104a208c0698cab232e179426684c70ebe2f5c3058bfd239e0d2c1a6938f06fa0fb45f58c8b1be22ea44ec8b8e890b226c44e8c310d1634b21b5c89720063a1a04dc1730016226c44e8c311142026c2e4867f241a121497d821d1daa56548c587350e6e1da4336943506d51726332809b82e6226c44e8c3111421a84242877111e6086c5d4809b0e2a034c80185c88e2b2284005930f1136227461885e50bd2182c26684cf098e2ff403991cf1eda44b45f588ef071a398a04dc215066a0d0c19f85e50bd2133426784c700e6054404d818f0bf6049c38a864891e74c9476a959515ae462c44b87350e6e400ca1887690cd60d34660815108351dc60b986a1090a2284005930f11362274618806d043a17249928ed5112e400c56b93630cd60d345eb88f302720fb47e644859142002c987889b113a30c433f920d184e4c6410e88ef1daa56545528c392316400c6d59009142a2ff41be86190f3e22ba0b9c8a100164c3c44d889d1862107478b8f1102e612149e293cf072a3db43b88687241a087499547718b924f4c7c645c98ee2351a242cad7090a293c39993fd0b92003a0b9c41d02e61994906821d10e2400caca4173883a4f149e783950cca47949068f8d02e53c5e1918321279d3c46005889b113a30c4450930f1a5a01bc0698cab098e1d7c8e78465271e4f122b6cc0d0c42309a013c56d004d26d60ad89b49dab1cc4aca4eb58e6a1cdc062452d865214b40074ead90461da256bcad71d5a197c96b815b13ce4c6a756cf1f15ae197c2f490032635197e90686870cbe100cb22927f0109399e8b092d48b2b1e5c2ca8b1295af0c8c01d931a80bb022c0ac805d00362b5c1919593036e19b425a889895af0174ac3855d0e7e40dc90682a326fa0b64867452d889e564a02ec15900160cc4296805d290a42ac151843f0806025202ec52d066206dc0da8ad700ba40da296c331011a58440db815907d646540fe8898890b12147338ead1d4101760ac83e521561554296805d00e53ab6518801b090a399c0ac808b1d6912160ac808b13ce12149069485206e06dc3c285e91d4215442ae8073055e06248674ea193ce507c8ca4785898e507c96b448582b21e142638331283e1214855478582b251c40db87c10f09399e0ac844f087e06dc3338e6729091e1604695e90f0a1cd4b084e678d0e591410e91631cce177c801948d0ec93a7e39a8737143931961bb837504423192742c15b0cd53a0e97491610546056c1664e6d9012201c4b04e57984a302c97a86a300163062347cc0b15da2e345888b6f0d1d26660e381c113322582717cbe30cf2307a62acc1118aa2f7a706c7c11af9014602f80509c1300244ab4dc389f2300a6d4cfc9180d34a61a283410511349e5958bee98cb10746324cf585760c3a666c96b12c131d663a8ba899632fd444f8bfc995f2e8444f8ba8992f21ec5fa4c75981a2ff443d8b8e98cb4f5c3ba4c619752242c5cf4c5f81be0e141af404f809e3182405c04f101500ce0278f82804b00cc027802490e700cc027887296df00cc027922e814700cc02780a296d7013c0198eac86c700cc027836296cf013c01992268b47013c01985a28183013c06041478066013c0a34b638066013c9034b5f8066013c8d34145809e00cc0a24b598066013c5ac41938066013c0c94b5b809e3df2187c033061d2d5e019804f29591b0e02780330d8515c602780330ae12b360278acc96a700cc0278c74969f00cc02790fa8277013c019813a908300cc027884087f3013c1fc4b4b806644c2270c04f09c12d1e02780331f1d072e01981ca9687013c0198fa2801300cc00449478066251a59fc033009e317a4abc033009e255a4b5c04f006625aa2d2c033009e16924b3c033009e259a03ec033009e01f202fc04f00bd2596027896492c7013c4b14961809e258259dc033009e370a59bc04f192d125e26084969667227c5c344c197c213045ee4b2f9c8a5572595cbdb0cf22dfa593c7c1164734b46a34b1f8f4627c258dc3fb0fd12c5e3059078962758847df8ba0961f21547764a499122292418f44ff83e607b400d837706e606cc8708caf253e1edc27f4b0b835e4ac2583c22b17512c0e1bb8ed506e5) (ReplayFast.packedGroup 6 0x59c0c083c125be35c47b480a88783226c5c78c27113a30c45f59415035626f45e08a55064211c41a692cb158e08540cec4d301aa293a054c89b00a22e3c606889d1862026c96f8ba91ae22f0455080df146628ec23889a31366265c4f68a55151619541ad82e906ba1bfc457819d04be164408c8b3f0152417a1b1c30d113622740288c31099a228404d864b114e14942f485e70cde162c03086230c6a18f49908dd5289e1a7c40792df030230fc5d48a130a8a150c5eb8d710287226c5c78c0d15e22f0455080df146628ec4d889b313da19541ad835d0282050c1e0822306c514960698d2c861b226c44e805118621334450809b0c960c3429289dd14ef034c801948100e527762928907099a17a42f386230c6a18f49908dd50d3e396c9288181112e1cd439b834901720e547a6913f0209149648389a7203e13340388e5b0e6a1cdc80181e10bd2179c34885830c7a4c846ea80490f8614d47a48da6861b226c028889d1862407c61c89a717521e84266809b0a7a27740378071061a08540f08c0d14ee03448018085171e2ad45aa861709a6149451e8ee91502309c00192ca94ef226c038889d1862269c266864b061a08540f08c0d203e30e45d487a10bd2179c33786910c1618f4613944f147a2a0c54089b3000619549658ac7154204e453b430d913622741868c3093bb226c44e80511862133404d853d13ba2b843b38c49912e400c1a64ae191362274618901f1872269c5d487a1099a192c10e821500e607840698b29181a17a430586350c7a0604613944f147a2a0400192cb158e2a8453bc4d301aa0c84527cb550171277644d8051113a30c4266916124a21f0c72d9009200647b42f449a784361f2c80449858e6654b43b3405180a2243e29e85c8901b109480a45c9905a1722396cbab05ee2e52383cd0d2032422c00745c98ee21722186c7c32011099e39987f4845b16742cc8e8a81c3133c2c640518e0e034444e80e10d26307c1738be312360c34624809b0c963e1c6028699056a1a6c85a866f15c24acc6198267185a20345e7822d15f62a94551856b0b2211c44d985ef2076129c0284707913a03843498c1f05ce2f8c48d830d0136192c7c38c050d3642d43378b870e0e06ac5298a51177226cc6848321256630cc87982f7179d0d56a508602861b22740708693183e1a6c85a86990cde026c325853d256630cc40b890f05ce2f8c1338c2d101a2f3c8238aa51552391c6d58e890e0e189c18692bf06421cb45d08e0717e90c360688bcf06aa26140b19357069a53ac164830d18551c1e3838c1e930b118422e90e114d203f464486030c1222643119190901b227460f890f064620348bd8f0684cf22745f18c1f121e0ad404d85430a7e099c191880d28c20bb487993b1024626ccaf08b87166a294c8fa480d913a307c5518aa913663a2432a81392c8a0344383cb87166a3932133c09b0a7e22745f18ae111362f3c383904707e22a8c4b0805f136629bc53b8655167620340b9c141169e1f8a070c2e7113a269c5dc898501c24b045c38be3071e05cc570809b113622846c288111f124acc0b38c2d183e2cd4a358c330a7e07241338429077e3d8c23b847b07f30af41fc49a7930a227407092c1170e05cc9598c331b0a20447c480d3185a307c59a85e50bd2099c31187531d2d26160b989850136192c44e88dd123e1a5c40b4985913a2612070c09b0c96227407086971f0d038617380e102e6026c29e840711ba0c8c44e8c050c9620a44138d85123e2044864869710f221fc87380d3186630b462486e708ca23cc5c38e2f17720e5c5b88a571caa07cc95185bb2bfe134c615914d1261038691f88a101c2247c98549118a2a4d5a070c89d02e603844088c2c845b2f3c4778f3d279234cc5dc40e191c622745e78c0502e62b8404d88a10a8a150c29f89851b0a0b9c34b816728d62f8c9e48707183e312417b83ef04ce34845528aa312c22e1c72389b11f4a03845dc814116a60e0c9bd822d12d523ce06894a50bd20d349ab912505ae006c10f40e192c22d1c1e88291052625ac07089468e0f22745e78be31222411c55189b313624f24570809b134e0f243278b3a84cf243c04d853f0a8622745e78ae117c64f241c781c905ee2a945518aa9155636ac4d88e8912ba22bc380870508ee11ec32783ef01820f444ee8a2b052208243d585c282e7026c325889d02e61a5c701881682e7227446f841113f2228413393c902e517ae31e85ea84cf026c133889d11be10445f1841907da236448389f9179e2b8429e8e031866411c4d38aa30c9e26c44d983c905162cec61687fb11e6225c39f808501721c1c9694a1583920e3c6dc899491e71d043fd4707a39e02142f280b90c16437c01e80eb0e0d099e44e88df08220fb446c890713f2228409c89a702e7380c985409b913a14f404d817304ce002c3448d5f0cca236433583ed0d42241c09c88f3186627e420889a7979e2f8c9e483cb134e411a479c6890b9123862128fcc8b934d0426785c884cf05cc04d889d0a7a304c13385c9905a17a406990031a8e1d9c10e834500e62384441858c84cf026c0b9889d182620b41334173813622740b985c920fd1dc641690208e2b1d7c2f445c98a7a1a2433585c91a0a05f47a945c98a7a1a2433581390cca1a8481b800b113a2b84619908311a6)) (q (ReplayFast.packedGroup 6 0x135e0388f5c815b2f046ea9321120e2ff40568c0d289e135c08f85e90d3e36d461c8129160e4a5a26bcc0d17823754990890717fa01bc036931d175201340c984c7239e4e3c8ad875f171e535443d8c38832701b403785e90bce061c324915b0756432c8e78a3f025902b65e08bfd015a01bc98e8ba9032617a42f391110302061c5c7804509ae2d5427b85fd0bf2178c66781b92549135e98e8ba91782473c05c938f01aa17ec86f85fd0402365466792671275064e03784c7239e4e3c0a1c757113102b6056811f899e131c9288073239e579a056cd2d0bd21a7c6da858318724eec4fb8da716aa182486f92e3001d016644d8051178200944508dd52642229c0548bfd113a30c429e80d101a6400c5c78d2d00ae53545d48c39008a08ac375808516aa131c26987672386080402c402580a2226c0548bfd113a30c44508025114a229c26b8ba903262f040a184cf098e22b44be80bb01a2034c2ee8085171e01cc0f28045015a303408f912d24a228aa056c89b00a22e3c5e080df015a0462515c8a1113622746188215261e0c6c696935b05b63f5c61f829f18722be45eb497d915a131c8e784cf17822ea45fe90bd181a25f49c7925104021d743ab91c7171e011443d80df187236541108f9292fb22b485e912d20ce25049b29573109a2c12456c4c7239e133c5e08ba917fa177c2ec91d71d0e0874232938f17ae44b45f58fd7187255cc7b786d11c25050e26b88a7114a241c379889b113a0144618853d115a050c3ea8d828287026c028889b113a30c48eb821d1fb630fc2a1854517822ea40548bfd0a7a050c05d80d112fa2e3a056c98f015a26320a1c5ed1142226c44e8c3123ae08747ed8c3f0d2219bc5d485e723d6119431c870917ae0ef40a1938f0d6e473c9878da716a922b644d805109ae2ea445388a500a21bcc456889b178202a45fe94450bd22e3c05d897d808a037c08c90ff131e263411180ad98e2000c056419391420144190889b004a135c5d488a501522274618853d12fa28ac1ca8f6d00e6133c0c94a2b9142226c0288025120e44b47b3885510a628aa50fc7d50bd125f6190890717fa01c4036821d104a4da49958fd7171e44b461c804512fa12e455095a3143e2b8444893d10bbe17748524ae197fa16f42e7851b142e000c3f58eed12061a849f147eb88ae1faa50fcb8f106221bc50f84738c4211ca50fcbfd181a51ec58f8a1f20712a86412832120061d3c7b38e4127a23c64515cf7f190d25f63ea85e90bce1c247b38853190d135e44d889d00a230c426b8873872e1f14a5c44d780a2226c44e8c3104362294054809b0a7a2f0413d91d709ae473c0898b8f0192133c039823f01a62fac1a690bd08ca0fb46068bd7145655f420f89e50ca2405226bc89b113a135c618427b84f6135e26380c884f701b410d8907239e044c02587c51a5a0c647eb82130506447444640258de6014444d80a917fa22746188025043625f426784c7047e473c5f58113171e012c30f838f115e2a0c54089b118e2000c439856d1a323ba413d93a908ca4f4489582210f8a0a0a13dc2b500a2226c11f8beb239e2274618821b15e2026c801808503ca135c5e08aa104f643b4980828b05422f5c61f841f0a8a14fc5a983d084f709ecad14aa1a2c64ed48958221299121ce028889b047e2fac5c7838f0152012c44e8c31043628ac05d80d3010a01cc0f280ad09af506c1cb8239299102b62f68051113602a45fe8b8f0c3e2bc404d8bc11542037c32882e909ae02b400488729457086c9d48465178237a45eb497d80a2226c29e889d1862032401248ad913615b42f040c984361f143ea8769019201842f4402580a2226c0548bfd113a30c429e80250faa22b441291d70bd122b63798d8311362b845d4889d186217a42f391d70e361c6431c821d147a1d9c7eb8a89112e30e464c93d11b8a2c7a0c9c8230d22064a3eac0d3200634b43b3821d23ae01cc0c9c5d30b19009644d8051175202a45fe889d186212e42638193004a02ec06880d30bba02143ea8b8f147a34b410a80d515123f5c6878c392072344ca3d402583262284028889b113a30c426391cf099e12e4054804d17521bcc5fe8af1013622b45c78a3d008a0e445448a8115162a346a98d0f0006371c4ae8fd9207215ac2c885c5145228ac517897d1b7211949c78bd717d6380c15a882512c63f5c01281c318724c3c08d8d6128f5380e5788aff00e630340b38e7100be25ac210826c9b73226c44e8c31098e133c5d48bfd0402087410a8fed16ea2bfc03980a505c230340b380bf291e25aa456c89b113a30c431c88ad043a49aa456c89b17524da4232834d271e2f0490c8bd707da2fac645841f15022a34638895d1bce441423b419380a2226c44e8c31098e473c2678ba90de602a45fe860b115a187c5c791750c6603449c483990756475c5e08beb043a3f5c232834d18722f5c1f691f71ede107c54889e51c8e166418489b114020f2c0c984769b07226c2b685e69a67034c9c74ae18c26187c60692bb171d02a644d889d00a230c405485258c6a0f02054c89b113a014461880a907831f0c186c4cd0bce400c8e240a980a2226c186889d1862133405485250bd10d8e10d8ba88153026c32580511136188ca278c0d0c7a182c6138363061a2274618853d0cde162c2ed80610d3e) (ReplayFast.packedGroup 6 0x8c6218117187204bc0cf80a917521e8c1868bfc81531e5c61c812f27da37ac05440a7917224f4053419f8046310c08b8c39025e18ec31f8bfd00961e8c5d4819590e654d2097cc310f361e745fe8da31751045e0118c43022e30c4097863b17fa1ea47308ba8825f1e5c6c388bf07660eb49dc80a6822f008c4d48c4281533c8c66e80a79c4601ea04dc23b1d5501660368b65059e32e2028c63b0619009610d9159076237642ee8b6c8047226c44e809b00a230c40548bfd00461e5c45188ab11521eac3cf8ba91872086c4398db51fae20944078dd9178234b40438c3f098e034c5f585450a8614fc8e789d908ca0d345c7804b17ae0fb420f802508ea11dc183941505062bfc110823b181a44ac052957d13ca19444d88acc804b2f045f58bd7083e2bc450089ff1c8e26c489583c907960a3c0f48b528047014444d889d1862008c0699003032a2ea40128d2d0399009644d8051032a2ea401180bb004a309c0978b8f014e2f040548bfd0c3201641c488af1516371c44e8c311872045c06d819e822f2e3c08b81292829067e44d8051014e2f040978b8f071202a45fe8025184e186402c88af151232645408c7106ae008c44e8c3115e214f406b819f032e16743b943579e0255420cfc89b00a2029c5e0812f171e035c01180a917fa0094613861900b20e244578a811a122a2464c889d18622bc404d853d00fa29ec0cb87770ee60d5c59b8d390a8a210a0cbc4d3032d065601180bb00a2226c0548bfd004a309c30c8059014e2f040978b8f071222bc5458dc7150231c45448c991a1e354c44e8c3115e2026c29e80451b92144408e80db01ae07240ca8c392386323426982e3032f2d545b181e50109065606d889b184e2ff430c8389115e2a04684889d186222840ca839d06ae34e4987419591362ff402282550c320e244578a8118e22a246a98fed04d63bd467a40238136014444d8025184e04bc5c780a7178202a45fe861900b20e244578a8115163a246e38c711a122a246878d5315e222744508197004647d47d784a5175201140cf8c390a22065428c8fed04d63bd415d8ccc832b31c496d901b032a036c32789728a330884618839d261e23ac41886ca8a2316642c88518894b226c44e8c3104360ea45f58ce90cde17a426784c708ca473c5eb834d083e0fb450a419f80a2226c0548bfd004a309c30c8059014e2f040978b8f071222bc5408c711512343c6a988a104aa01141158c8d077a47747f6835d04d6067c171846719e9008e0cb80511136026c0128c27025e2e3c0538bc101522ff430c8059071222bc540800324b23034546895d15163a246e38c711512326444e8c311142192c350864d0046129461c8511175208ac8e18e9b06b914460258b8f184e2ff410d83a917d6505400887c50a221ddc3b9822110620a0c183847b083a2412252c7311e3e12945d483a9149a44aa252cbc104aa0ef41ce8359083a4a3a1cec22106c5065e028889b01360094613812f171e029c5e080a917fa186402c8389115e2a040019259181a2a2c7448dc71512354c44e8c310c962db4100821b1fda2ea4110822b16ea30e40cb802306c72134365419796da086c5d48b8f184e2bc432591f51f5e065c5f5839d06160b764bf8964832f2db410d81970bd2133c263811f0eba494401a41978e6236d43d6869f25423db2097c89b00a2029c5e0889d18620344097837d070e0d8c5b6412f804a026c3258051113602a4074944f181a034402c8bfd184e186444e8c310a7a22bc5418a811366000c56392cb025e03542698b2d16aa0eac8e78f6d24d2047c05c85e902724662097c051113602a45fe8025184e186402c88af1502000c684809b0c9603a40538bc1113a30c445091b3114e4c3a074c0d11136227461891110c4e4b0426784c7197e1a7c8e783af26be061c026821529a204ba053c0511136026c054802500b2065c5f5835117fa309c30c889d18622bc44398ba9071a22bc5448a8115162a346a98d0f0006371c744895d114a229c2f688ad171e505402282c1023a02ec05380e92072146c2cc85110ad61a8485b839d23ea0b744bd897f12ca25ac80d826c81d312e425280270bd2282c337898325b603a2456c0d10732189c65f48a797fa309c30c864b181a513c9f192cb109a134c58248a580a2226c0548bfd004a309c30c80590136065c5f588a1113a30c44398ba9071a22bc5458e891b8e2a040018d090c964c3c01193b105da0bdc69c88eb17ae10742ce896b12f60e741cc83211f52565c6da93e2873b309c5c79415008a416a0e5c3972971065e450832111362ff46138619113a30c43258467072a3db426b84cf073a4ea46b88b6d07f608045eb85e90cde36d4056930f0046065c5c794971fda2a041108d0906e6107469c419797fa30e44af8109257630349f18f2514c62abc519883f032e26cc81d81ca89af4934995439d91362ff4038889b01a22e3c44e8c31200602ec19083951eda34b47ae805704022bac5d44059804a226c44e80511862228448393211baa0164190839500ca3db469680ad01a2400c63e839d1a8e1eb4126821509ae4cea056c321072a3db46968065275235c4934811f24a217a46da85832776093202cc025114201446ea88a7113602a45fe8c270c322274618809b0c9614f402c80ad0e6e0854192938f00de)))) (q (q (q (ReplayFast.packedGroup 6 0xeb45f1837d1742045c5dc8797007e30ac6b7822b0c76043c91e8c1f18661eec71784291b3a36cc6028e472716280400a8ed8807f227c1d98b87075a2f8c8ab8ba1177200149dc8c1f123206ac6028e9d0c4a2a1c4928c33007e3a9c27a8a0f0b261a840da8f7727de4d3c3768e290cbe2eb201fc89f075a0ecc5c3800527722f8c60f89190356301474e892518660df431284291fee09e40e48bf50c36150401f8c13102e31da01fc00517c600fc3c38f1f262e2f3a2a0c73d010a1b6a0d5cc1f17c638bc0d580f90016304a287c797117e18ec00e8d6e822f4c6c3cb839b1b0e352431d8d7d022e36346b74117913e1e5c6c3863b17ea45745c386370c163c4c483839b1a9202b644f8c1f06420e6c7308d35274630ac5f18c3309be07249788aaf297a52c420e93c9185a4264609407f8f2e01fc0e5811700fe008c5d380ad17f61e8c69e8c36815b1e5c186863d009202b406990031a5a2ad2056c023022e02a43cb830d0c7a2e3431a8c250c46395c605860b099a01fc19085e90cde071410e8215241a30640ce901f0ec2277461b87330e6a30f41b087010dfe07242de8be90a6a0e5405684d3297a4c3a1b0ca5514a611c44d985f1217619520cec66f00463094190853d00c2162c6b8869f17d2339c0c081c90e02295423885ef033a17c20e2c4cd0bd24024030834c80ff1e5c03f8259038a097631e830c84b303441d7821b16d90716011811717f61e5c5d387a3186e1cc40e282278ec2131c5e84223aba6551c9b685d6838b01fc3cb8023022e2fec5d380a90f4630dc39895a301a207149358db500e601343af880f033e32ac61e860b183215142a182232c062f52111d2bb1cae302c06885e9030e32ac7bd8c19184a2fec5df82230866107c9878be9125a064a111c0d115da088c4f58e4713463a245a185ef118e143a111c0e506fa097409680d506c103961ac835b0446089c07180e5009d07165fd8ba70f4630dc6da87970e62568c039816701a22efc5768d891fae11945b684c70ffe2f541be83ab239e2fa4889935f083e0fcc0bf926b184a339c8ba860b0c4e049c6058e57017207141ac822104b22bcc87641c587e6107c4f289eb04f226c44d18e89262e153482c8fad0ce6051a03fc023022e2efc3cb8b8d00fe2e9c0e28bfb0f4630dc6da87312b4601cc06985411b122db42638f5f0779150610a88cd1b6a1cc4ad1807301a6067c2f48695030219249508a87153e097e2fe80b8838b0e140118aed0f2e14f4266830d0c4618d43058c0b184a395c06f8e2b1476265c4f68c8f06ba0ba4115822304be30dc80d811b02321cc463c8d890aae071405d82150bd2029490680bf183225ec4b58541128d01fe3cb821b115213341868635134e1d9444b900300fe3a1c8fd920d26be1a7a454c11700462e3402588a91bb2233626388aba39e3392454c023022e2fec054821b177e1e5c29e8c372a660df41d48be9114622942328bd5083e202c605884319ce09ec57f484380462efc5fd8c372a660df41d48be90436228c452846517aa107c4058c0b0b3630940e1866f2179202e26f89328387008ca9983a917d2086c45188a508ca2f541f98bbf083e0df4576889f10863dcc23b830703860a0c110835913ca09e44d8931707924d0c72e87dd1015210e5ea83a917d20df45df8a0113fe391c13c836d1bce4c5c60580d50ffe188496e80568b37008c5f488a3114a11945ea83f3177e107c44f86f30392186c4218ff9140227fc5018e4704f226c47448b691bce4c5c1e487010462036c9a182b90fba166c03e8a74914b034c8018cb89147133c756484397d23dec466800b269a4c3ca318a051879045e08b8025a7da00941d88da30f92573211dc1c91e961c042b585910c36258c5ab41178f2e33fc08b86370c7602a411d859d12322e7c4d4839c8477045c0548023047603e4326c00b0c7624942ce863f0c4a18dc31d879713523c4c4218b9f16ee2e6c5ce864d1725210e2cc839d0ca21e8c5bf8e250c9a2ec2328cb89182a2eec326c673035516765ed864d172d08ee08b863f0c4a18dc31d860b0a7a08ec2ce8bdb0c9b1e8c4d48be48b3b182c31d86370c4a18fc11d8797135216641ce86ad0b3a502c2388aa5285a5714418880f04cd16764d4839b0642457c8b3826109490e761ce8bf28b332fbc3d18c06894b0e6c19089a922ce035435685f108e22a941b89047083a2eb484e824d05f20faa11dcb97173e2e645bb8b9b13521ab433c8ba31726137c1cd8321297a549cac8411799ba045c4d4823b17e62e7c1cec7a3184108ee05481170476131c8e78797117e0ecc6c389a91c4603e445c893f099e0df4483839d0e66400c3ab85e508ca0d343378bad1dce0fb42888e47094a51b406a908f281a2abc6d4451193ea280454c83c920de1f74467439d8f2e22e4483893f1c46361c45f83b3239e26a407c837d164e034c2f2935f0d16060410a80b901aa1294552839d20d634c460a439d8f2e22fc1be8d870766129455288b9120e0e744f58dc70a321444a1c8ac1172d14463d1822b17e20e245ed439d8f2e361c45f837d1e3e0e72252c9911c8e1294288851996f22ec45d78fbd172514461ae91f12bb11296835835b17750e765d6946d285e544c3d18bba871346cc7248d9c84771e5c0cfc5e7165204be8018b22822f1e5c18640a98f2e) (ReplayFast.packedGroup 6 0x2e345df8c0b1bd227ac4d186971cae2c4471542d7823e1cf439d8085112e14f401985c900462d8461282e717d20b5c2f485e50c4e188c5c684d10ea60724037923b11be27e448383ed17aa0cf45df841f070211dc50089ff1c8e26c43418de6867b1cec39e889701f602e419e81611fe24d2a16bc73d0e76021444b869b0d121a7434c90b51d460d34164821705ae0ef407d80b9067a05848b592a306ca13f49a4433d8e7a1cec07d8897035e06c41bd87890c110b5e39d873d222253447f7917e823f00cc0118899239e0fd408f833d05ae302c95082170d3213ba16bc03305ce17b4011803311320c841fa86971cae047c19e8bbf239e128c1918bd50a7a2fa420f84ef0d121a6460c82c905ae085c3fd8ba7088a476c61e837f266e134c2a185ef1c760392277d0b50cbe17a21fad1cf0a7a1a6c26185e90bc20ed42ab80d109f6064e34b8648823f22648e78033023e1e3c3c8883109a613bc27d86970046302c1908bbf184a4cdc0c9831785ce2fa20c9d1d3028d047e01990b50046226419091cf0a7a17240c9834f023e302c6a884fb25420ed41d784bf24ba1764864411f913200cc011869704420c5c5f483ab0752047a18bc5ed1cae30941be8321177e0c8c5ea91cf16d227ac72389a3154a39bc622800b183249645c68515075e4cdc72f91da8327008c44c8321177e0c8c5ea91cf0a7a00cc2e480bb01a22e3418b8c0b0d2e30940c98ea517d10c5e27d83b5097e177492e419381a601cc44c833701a2473c01980230a7a047c043831726820a242ef85570095047e5c68321177e0c8c5ea8ba7088a4a844e48e3f1816395c89e9285188900ce0118c4326361cc411387ff006622640118be90e6214f419191cf17aa2d5426384fb09a657a43b28c0b066a0cf465f85e90c1619bc8eb8e5719ce17bc77c931680674c6c39882270ffe008c6218aed0a7a119c4a588990646473c190844525422f545aa84c717f6013460584d32bd21d944f98335067a32fc2f4860b0cde047c2c58c251cae1e1c34f85ef0212075c0b38193146611c4096890704f2295451f88cf0e023eb40c883f50065047e8eb86952bd2177c08f459186fe008c5fd8c0b184a395c75d8e1b0b222a9472384710f51231e34c88d5299d22a691d8907177e311446f89f908223cfc5f49463154a0dfc7238471220e1ea682c80e48f0f155c7e9411786c2393203fc117121e01fa0bbd39f213d05ce290800f2392240208bc07f0046418408b8147a566311208bc07f20c2008c08b8c0b185e2bb43cb853d11c605dc5f48147174e1e743d48c3717f611142a687870cde1a2434e86990d26306415a8c2528d6395c0b988a917aa411c5518aa9155626cc744895d2076231ca4c8b8c918f1d6411d48a98046306485a853d115204e490e865513662a8c70d8371177e107474b8fc310e122a693f9645010a1d1e39d855682e7045c011807f20c21e1c3498e5702ee238ca358c250d320ad40a3869d1b0a1a2460c866f0a7a30bc5d387a917f6153485a87970f3a30dc2228be918161d1c57685df1c16295c9cc8c3d0a7e05cc5ea916b2c8a107409c915506e105ce8238aa3136629bc81d8655167605cc4b0478780fe14f40119061028e30bc5d387a917f6153485a879d186e1e5c46f844510523614069834d043e395439e90c90f1d153634d88270992528a0a3c02300fe41840bb81170a9a0fb420390b517aa15a43c381470d2e01fa0a3c023171a2fa421288e318162bb4612946b1cae2c440e483711d7a2a945518aa908e226c474485ef07961c04253864f02de051a3c3c0d117d2109434d88e31816352c58b85e9184a51ac72b84c306e2473c5528aa3144e11c44d8820d0be21a0e85d83ca8a9b008c03f906102ee2fa408b8c2f0f2e153406883af07f24d5c1a78bfb112e473c34b82170f361a6461b8d4f0cbf4324255878c8a9b008c605807f0f2e2e342878bfb1c7e1e6c61b8099177e19e462e8c250d6e1a0c60c450f804614f42878635184a19e45df8321072e4ed41a4869901a617746c294a300e5143e287899d184a19e45df854186420e5c9da869911bd143e4148d850d3238021fcc0d1122105de173807e822f008c03f9061185e4acc985811717f61ea43cd8ba7186e05dc91f4369870210940e4891305ee2a945558e4712ba11ec23b8ef501822cfa0bbc07f257e012c0118b8d17f64acc57688c30f2e14f44838937127230940d58f2b17d207241b48bbf28c60e045608aa515522aac7238e8912ba10e41ac87010d6215cc23d847705c205dc59f80c107f10da69459283013203f41cb95db1bbd045e03f906100464acc9858c2f0f2e188c08b8ba70f3a30dc75384f5141e06d480c8935229244a4024923f05ce0da41de411780fe008c3cb8117186e1a5c011853d184a06ac0b6923e8357309435086a71c3230620b6c6230356034c6c2816d212a4d020b6c023257e2e3449c8be90392241c9598aed0cde1a2434c88d518320ad410b941b177e518c1c08ff715820e244d98aa9155608c432a8e8912ba08ec0b68476835717942f3869911aa12fc10b8ad0822f188c75384f5141e06d449a9467112e17942f3923f0d32235410b8e0a815338bc5dc407f8f2e02a444f807f2636045c5dc8015076233e46a492750c6e35f45c38d35274638bc6194015913e4c6c28783b3170e)) (q (ReplayFast.packedGroup 6 0x13342638bfb239e064c61e88331f3a302c3108899260e1d5c772834d19822a8c1f6880d17d1064e399881b2905045e33290b315ae1ccc40c40e58a7a1a2407289f921663612072c0232106241c29e86890cca1a843358139001631145ea80e511be0fb42088be911c2411a072c8110046243c84188d30ffe1a2429e93e90bd212e433287890e262f544838c2f0d42002c6228033186e01fc61e8e7d10663b941108aa51546297c537874b0fc60804145834d239e0c8425f8bbf08660b9c86488812796117418294f0806713f407280330a7a064c3f68117239e2d541da931b0bb2130c85a9384822f064ca9c802301ca188c5fd8621184a00cc08b8b8d15da182c03f8ce511324c6c39d878121120b9c5f481c908160fd44c889c507d203ec174928306f60ddc5548aab174e10741be8e8912ba0114959811d0482415c2b9826d84da0b74425440b804614f40d5814687eb2a9444c908919ca54e417483e98f724ffa174c8990f021cec672931b2a7203ec941837b083a4acc622824111dd0ace10685ac8327155c08b80e503261edc019411781ca00cc31f94650066008c072860b0c7e189c31e86391cae14f42e481170f722fec6058ba7256648fc173938510f222a420b840707320c849b484ff043d045e06880230cde1a6c34c90b501de2e9c95982e7188a51ac5f48117177e07ae1908122822f10a42c840e58066008c29e84fd0cbe172408b80d1135a30640f58bbf1a5e45d42f38c250d361a6485a907701ca225c0778ba7256648fc173886d188a2fa43ca837f04420e22077c3af2579039632f811722ea1a6c85a803309fa14f42e481eb238e226407780e483d707ac69d411789fa00cc011811718161fb430282b3064244bc44c42b3806613f4011811718161fb429e865f0b92497432f80330a7a172427e8023022e302c2c98ea7141e1efc0da91e11b7a2bf417383bc822f13f432f85ed07ea0acc32f84fd0066008c08b8323080e0ba43c38c19270a101c19185ed0cde1a6c34c8693184a395c5638a331366195409c83e90d065912174c65f022e101c19185ed004613f45c68bbf05d219bc34d86890d321a4c60c8c251cae496451989b30caa04e493f91692c890ba632f8117080e4e140194117856617b401184fd171a14f432f8bd50f12045c5df82e908162fa4abe86971cad102e66d8f4108150ba60118bbf18322f542f68b8d0d26395cabe8be905d22e9ca0885170817241c34642e98cde17b401186931cae309492c8a33136619540a0903b147627b4abe8be90d320ad45768385250a0ba46228b67081630f208bc02309fa14f432f878918322f5415985ed00660c849d987a90d361a6434990b5184a2b1c2388aa526ba045c1b9839517d20bdc0a347a9918e4a2c94181b30f51231e19080332766045c1bd889928ce17923d4c101237a1e4604285e4822f008c27e865f0a7a17243c4832100664ecc08b879106ce44a444c479186421e4208bc32104c24a0c1bd8377022e0e545f447898d1250c2159c5ed004613f45c6853d0cbe172401980d501be2efc19093b325060dec1bb839517d20acc3c48791035e045c99989ac8f23226439e873b02cb021405c4117835e2c2c0b0816500de045a3c4c02309fa0c8429e865f0b9200cc20382cd089e1e1c893923f270a1a6c34e88c702be045a3c3c6892aae3a5c644873d0e7626d2159c53d0cbe17240198a5705f60acc20391190d061a649c24683853e021439d8e9685670c8464488990e7a0aca32fc4fd0aaf519401944fd8f6a00ca04cc0f91afa2eb404c889f171e2ff497d8615284902665c38ba117722fd4978907a806700cc04c84fd0aae22fc1d983ad22b2361c01f80a68aaf00cc04c84fd0aae18fc31286370c76182c1d6839b076200fc19c800b0665155e00e803289fb26a401943379132473c19b8c5289df023c0459632867b38bc5c342d791be0b6c34c411f81d602e204cd061006700cc17382d70046047c39e873b010a225c29e80330b922fa407281eb01320cf408bcb8d1816021485a834d043e2dc49008a431abe241c33786931832309472b8b11022d0d961b08700867b1a6c2f485e50992064a04cc53d0066172408f81eb00460b5c605873d0e7602142d6809925164a0c10b90b5083a0354130869923f647542f485e524763064264860b120e19246908921188907ae39d873d112e0e640769255225103960118be918161ce461e873d0e76021444b853d0b922efc19e8d4b1cae07ac5ea8407229644649ab837d174e087c52b8b7110e20fa450e88df083a04e407241eb8046352c72b8bbf18161ce461e873d0e76021444b853d0b92107c0f5813906ca3a8c1a6935706fa2e9c5b888df1abe03963378c190a8a150c32a89a501c90d960118bbf083e352c6128c0b07da0f2c4d88aa31cde051a0f5c41f0046352c72b8c0b0e7230f439e873b010a225c29e85c915da02e406a81eb07da42d434d91d5162e30642f88a3308e226c47198b4283d703540118739187a1cf439d8085112e30bc5768ea3069a4d5c1be8127174e087c6f385e5135a07ac15a89e50cde30644d985450a7e2d4c32a433d80462fa439c873d0e76021444b8365017204140d99195067a2f521fac69716210d960118be90e7a1cec042833d17aa101c0a791191d460ef410b869900e647ec46f433d8046) (ReplayFast.packedGroup 6 0x45c0688b6d271e11941be8be917aa050c8288c0a822f008c5c680c9098e473c01184cd17f6133c29e85c9004e00cc61b81170046309462188a516da4e3c1be8dd50b35045e06484c7239e4f32064c01f0325009e011803301ca14f42e4801f004e032408b8193857617a208bd369171a310c7bd8c250642306461b84cd099e131c5fd8f2b26562fa46ea81c914c6302c69d86eb279a400c07d81cb0bca0d3423280b902fe0584045930515850326064801f01bb03742f44027803e14f40138a1f01931d5c69d40278a4a008c5fd8d3b00464da45c6801f0a7a17243999003187a17a49d490bd09722e9c0c98c0a803f14f42e487450046039460c8033186e01fc08b80c90642007c9b4935f171a067437991d71fb630f42a285430a7e070c5fd81c520060dac2f393a927a2182c310871b0e322e9c6058891008a064c26f8831004e138c5068a2d0b89070e01180c9003e00cc072853d0b92045c292819da6d22e34190935f0cde306461282410d3e162c3b387690e6a1cdc80192c31ec24ea41a683950c162fa46ea931f039206740f08c0b1cae0d920cec60b0e6e1cd432480fb017204e41ea837b049a023c8c891370d4249da00fc0c9022e14f42e48033043a086c10a91d7003e03742f3819d073234ec39a80ed2811067610d8215043a0c841a886491a761cd43aa875101f602e48b38181072a01cc2c19243128a061c8c887eb226e39dc1bd88f5228d061e047885323bd03768018d3a803f087400f80d320063b34039401f843a475c011821b042a045c0f08e57181614246128ba701920c84337853d0b92310c0728c19006630dc03f85e70c1618f41168b8d009206744ee801f044a08a406e8ac708e2295437f87010ad606fc085c96b1f9503760118033186e01fc11680e518322bb429e80dd01b22dbc27085451d1630f44188266803f008c2f3863d171a182c10080e5183200cc61b807f0a7a061c06a81c3003e134c5aa836101721c0409c810d0216195413489cb1489070e03f853d146628dc4d98c990caa1ddc09c84d3149d061e01180e5183200cc61b807f158e17cc23884d314aa1bfc2de87c30a69032608b802301ca30640198c37177e03245fd8187174e08ac0e1821d042a475c0f08c2518160b742f3863d171a0e1491242dd8046302c03f853d01a202145c68b1116aa037c26985f28387070c15dc0d3200607166968766838714f40e187670eca01841a691cf158a179a0e1c8970f8607120c3c7cb134e086c3b28061189103260118bbf022e14f42e480e5183200cc61b8509030e17b40e18ba704b2086c064864916521a7c2c5856f0ecd090603886608387137c43d91c3171a29ac06889a32416309431c85e6830f008c5df81170a7a00cc61b8aed00fe302c95d8b8d038604a45d38385045601140c38733048208046ca826901b6035c4e08cc518e2470c725835710622d8c3fe828b12ed0906399880f0ecd061e29e8033022e0b7401192bb171a2e9c02285c901ca306461b8aed00fe30f42a1827904020aec44b87670b161a7c0c3824085770804115838508ce4d7c34f858b0b061d9c80192c3069a124424988911062392c53689cb13da09ac1ae8ef50576036c1874279808a08ac1c2807f1b2a09a406d80d7138627046628c712386392c1ab87df12f22d8a120cb2901a649440118c3d0a7a17240198c3700fe0d347af889716aa1d9c3b284d30bf2219c43e887911fa12746229321083a57020e1c023022e302c95d8b8d177e19bc29e85c917d20e040e186910b1630946ea8241187a09e410d90f484f3008c5df8b8d17d20e0429e85c9188600cc61b807f174e0ef4115804505d2225c80192c3069208041f682691386270413c8cc5119e1f6472542e9804600cc61b853d11323c7c8e78bd523f22d52120c02301ca30640198c370a7a1ccc3fa876704362e9c1158847071231120e1c1170046070c61e87330a7a3c7c40789848387008c5f4811725762e345df853d03862e9c1de824105bb18843ea85e6848301140118033186e08ac3eb83810cde14f42e48c4301ca3064576807f184a1a7c03680d3030206345b692692ab608045ea8d9507e6035c5af41c3822e14f42e480e50436070c34f935f112e1f143b241c3822e032629e80c8822f19bc011853d0b92310c0728033186e12e426684cf098e17642ef89bf17f6473c1be811726be11947af80730d3e2f545f48bd10e6e1d3c1208bbf0286302c96e94d1171a012c1de827b038509060118733187a1cdc5fd853d0b920e649d48b8d174e064c5e98c0a8327008c0728c19006630dc03f84df0c2a40e44988a17261e24ac6628e1d1ecd050e26f841f10163dbc5c68259174d045e26391cf028503960118033186e14f4005918b188a0394621931b022e19fc345920d184a087412081930cda34b410e807f004640243b48d4704262fec26385d9286a29f496e8c0a8483002c6228833269a30f20c9c6a101ca4c6c08b920d043a008c0058c450cfe4c1c343868b0066462c61b807f0a7a23ac5528e430ee6134c5aa91cf03260c342ed81c4832714f498d807f0d42008c0058c45260e23ac5528e430ee6134c5aa821d184a310c5fd8a7d181653c44528d2d06223d7c4a29546822f039498d802300163114019918b186e01fc29e866b0cca04e4350811717aa50c49f4860b0bd2))) (q (q (ReplayFast.packedGroup 6 0x225c3999109085207245d283ed1409014e1a8816d0286007c019825500a6052444f816917c61f0402896370c4a35240cf83370eae225c8019109162a38a20b4c97528f208d4a6d8b87192e35f20a4cb8f17d630e44ba8bfd10f651e460640618f8e0142029c06102da0d4459c8143003e00cc03f8053029248f407fd4db04560d4459c846704aa03fc53689ed1bc20d745d681691afa11ac06f8b3281ff2494a6d822b06a2095472587771062134c65688ff036e03fcafc846a81ff18943b581690c0a01c498f80ff23c236f48634149a9b608ac07c938b02923672029c033003e050c0b6835104aa119c0308b391bca1f0402880530c4a3a746a480a71c46067c19b890701f2133c3ab908f112e400c884842908ca035471483ed175a0d6c3378e470a21014e00f8033028605b41a8825508ce1f040288de500c22ce403f846b00a61cd439b81ff01f21eec214822d1b3a36cc72393e5154a0dc4a778c06845b0d4411591f3171219e460341ff88ce09540ff9455044e214c8dd92b4844f249465688750b564a420ffc92500160d4459c846704aa2eb41ff841f256a447c04589e910ea32644188e4b004e0244b1e865080a7007c019825508ce1f040288de50a7a3c7c029892528ea2d545e84053803e03e421484670f7609540a1803306a205b4235806116722eb488f83f313ca27a472389b119322a941e4845b0fbe014a030c01f00c21ccc40787c1044d01860b683511672119c12a8143003e00cc03f853d29b608ac11689e513d226c464c8e4b0eee20c426981ff102a204c78480d3048201840d3892515ba48f447f83ff0ed649c2030c241175a119c1a880f90852018444b91cf0ffa0ed414584bf07921dac1f9846a80c30904798826700c2493c8ec85e50c760262133d0c7069a07cc52b87fc84830c8c65b9161218d07fe23383510fea1fe444b873f0e820a2c52b8085069a2bf41f6824101f210a41e48bad055207fc23283d32be622d445b858484830fb43fc89251cd623fc1e98bac845b08ac6468d9d083a3a5407c416d82da007a0e2c7eb11ee23e42dd41938c7e0ecc319416d96e60ecc31f8ce1127a0154aa5804d1f8d050e830801e822f1844a0540e597e21a8c5f94027a832300a00fc02301ca30640198c370a7a007c98d802725661a5c91f82e7188a30945f486a7022e153485a83f9171a143c0b68c0a822f008c0728c19003e4c6c9598c450d2e309435382e717d248fc483802702860fb420388d511a62f5408b8425208e4afc5518aa9171a3cac4d88e8903920f2c32787008287007c98d8023247e241c17386972566009c0198c370286034495f935727960c84a31414380fe008c0728c19003e4c6c9598c450d2e3094353923f120e00cc61b8bfb12be0b9c5f48027171a3cac0a181c5177e064c86841c5872e4d741a486990387034c0cbcd8511bd064e7218e4700462fa40e48c450d4e2bb403f8bbf28c646cc1c0835715522aac21c8e8912ba2cfc2b991f508ee11ec15e896282872fa40e48c190d4e2bb4191832117aa3cfc5df8aa515520e047238e89087215cc1b4412381a21a6446a80ee81930fc409f903308ed009e00f931b05ce009c0118ba70246050c00f931b0326237c44b80c91b0a034c2f485e50c461d4a0c9c023188a2fa444b801f2636039460c803315da14f41f6840717aa109434b8c2503560bdc5528aa31c8e26c44d9898b07960f2409c864f167630f481f873f010a4cb40644143803e4acc98d4123803e4c6c9598023003e4c6c3498c250d320ad434d90b50cde2fa40138897174e039460c8033186e2bb403f853d188a51ac0d5814302462e3402481c907163d2c38085bd0ad6182c5888f2b028e2efc0c98c3d0a8a20cc9758e7d154a2a8c1128e4313661dcc32a84d302722d4c87b964517a9064e44b903f0e7e021407d93eb0172180c27881b10dd9048e09190b9177e0df40a3c22b0711009e69d80268287294c52889b31a1243cc8238bd48193008c5f48c4501ca306460586b7003e30bc98d8033186e01fc34b923f162e51ac1168a670192089408b88d3102223cc61e854510661a3a08bc01f26361a5c0118c45006630dc29e934113f215345ea84252795032601180e518321adc00f931b006630dc03f853d252e39f45fd8c3d0a9a20449a0402780462e9c00f931b062e008c0198c37003e4c6c5df8697184a08ac0728c1906fe0e240a3401f8192007c0118033186e009c5df9445171a14945fd8117174e21ec60590bd0c4234548018bd0822f008c019801f004e2efc064852517f630dc10d81170bd22db485e84cf06fa0ea4605846517d2050c5ea41178066007c011802701921494a22804b171a14f42e48c4301a6045c60586211dd209ec3e28842822f400c069821b004651145c68bbf0a4a2fec61b807f09be037c30a8eb90be628ec11089ed022e133c03984c7010a08fc8e790ed053e0b2c1b68346822f14f450f40c98046009c5df801f006630dc064821b042a2e9c115811717f6133482982dd0bd1045e0118027177e032410d8ba7006630dc00f822b022e2e341c2820115da01fc29e8279008a30f46ca82690e66036c06b89c1198a31c48e18e4b06ae20c40cb87150fe9045e03f8023294a45d45fd860b0c4e302c72b92968193008c0138bbf003e00cc61b80c9099a133c2638bfb239e) (ReplayFast.packedGroup 6 0xa8ca578e810ff2287485f956481cb227c7c3409f9186116c04f84c11232300c07287c128dd039635084912c7a246446193810016241c70a8cd71e262e7cab08a2110f60394030946e8923230cac79380813f116c4838ccb08b6124407c890b18061b0435f88e511ce230c7c089070d421e5c3da87cd013e1f3c3e08c2117e631842958d8b09be29ac5368b8509d227b430a8b590452317c6418d69293a01c4925449188b6350c248845b094b230c706449188b6002c01286a3118608d4a37445b9136395a20ac89d17e9102e5f9852b18410fe627b8ed287eb02ec9b743e98d3a36121ddc69b0d321a24914921d24fd0ede26683b71cb50a8634d86990d120a846c043a3874603b41bb428791422c44068860b0bce0a1c3078c4b099a0ed644e8c1e850f22845888c4b0c1603442f384cd050d0db602383af203a34021b5c98712ad0d8627985cd0a710a1e44e8c04850b0a14167828686bf0eb449481a71426578c20a8a25156d0cd6a888ff883bf4cf42e785d320da003a029d14f00a638a208dc3bb24e901de312914f16521a7a012c0251826418471e402580ee009449f8bde804b01dc012892501f100960c98077127a26a45c18c1508ce0d8447187c1182207240128b9d0716306c08d8bb52722315460086251a92077c44b91cf066a426a0efc025173a08ac1c581df1c8e390c1af80d5129a181460b84d31b59077e03b8907154a33cc1f4411b982a2e7447188a10736361c1908d4922be459c3058e2518023e0406a804509be046c654898c80ef228403b83b5182a0db45c1836b03be08d460d87c111760ec45ce83f51802315443d810f17e10fd63e08e9c87d3253460b43b586da2e0c1b581df01f208d45ef86fb076a300433c863718210ed63d78e9c86db1f0466b436b92de2ed20efc7c103be3a7460041df846a2f7c8308c1b03be0db40d38c1106d62e0c577822d17690db65d6945517f223f21b5c7c106d318fc71141df83be1cc43d790751529077e60a86a1034e08b43e0836903be42dc37188552ad60bd4ab843698f82388c5da867d17e20da49d18b9c86d33004305822b0f464a5a1b2c45111fe16e4aba91fd036a06c47da4361914201da1abc32321b90cf6047808b0a4108ce4ab89bb046500e6398920900710cde39892170ec50cae1c28c8c862f26cc519419b83362d9a187cd1d129d0c366eb8ea7141e1edc4278f34860b3e244ce4039904224e46da87ad1a3a401c01c42e989be24c215ec41119d509ee414899c84af07241c582c124f20472116c92512dd067e44f8b3117c6304c48c81c914c505b611a8d7c82872ec45bf8bef17e62bbc5ed4117a37a021208acc3918422e245d1934f17c9044e089832680ff045ca05860d16fd014e954908e806733c44ab402396fa2e145bc8b89028e2e0a00fc07f0066007c0a1816d00a6095c01194db07ee0e6c1908115171e2ff40cf8c270c3608b46a6947926d62264483892517d632bc55e917d281203e4022838b187e02ec06a827b023108b65fe8b8f184e186c1cd94db1afa08b407c92fb252e088484e8ce32742071420e9181155e0aee4838ec0845b52a4116419f8046050c02983f71ace007a08ac1430046014c1fb801f0066095c0b6807f113e2fd444f8b8706420e6ca6d819f01f2359c60f861b12160aec6be947926d62af444c917d17c632bc61694090176072402280d5022a09ee4c9898d193209ea15dc90b0d5a2abc7659296833f0e6ca5489251a9a08b2011c16d04ae012c0298143003e00cc03f802316f22f045dd8bb12a6a379411a8bb71b422ebc510861b0392067c0059303176a1894a588bb2833f379411a8a21175e2edc3e080f905762ecc3128d49033e0cdc2678757112e1ccc8019109177a11941f68ee714090aee5578a7d296210747738833176a42645de427b9a124d62011d4c5004507161958b02815f57dc6ac4023803e0e6c00f87c92b6200cc0658d4122ce5004011875726c1008e0b68033003e095c13d80cb22ce0984a0080d51a821ccc28182bb0c6e182c0a1807f004614f42f4866f0e9a02bc12d91eb1e2606349068073120e160c0e280f91f020ba418682bd060a30e2186cfff18063e746104305804600cc12b801f02da09ec15d8d410e66032c8b380d5280217a433791eb241a1d3478989070a7a050c2818261015e096c0c680730b06071407c82e907da182c15e8c35180e305456389fb14661f6489942e98c162fbca7689fb1c490af68b382610c6e182c15e41c5925207148f6837305bb0fac17c9592857b3c4c4839623124a03e47c082bd29de32949c342bd89be1294a5e8be6857722fcad88f611a8109ee312839b1bd609e6ad88267819603ec8b342578286007c02982571cf22f0212bc01f0c76014c44f80612baa2ee2116c321073622648be9409045a090604290ad237908b608081f904ad07fe26685370a7616a48c691c482d3499484741499c52453c05d94a1211d014e0298143003e052469a8235195d0526029816d0286007c019814900a305a43e08de500a2012c0ca8b7717522e8c5cb8b9b173e2e6448c86790392184407c94b100162e720b4c3511afa32bc9ea93a301f20ce444f833c8293014c0a1801f0c4a05244a98cae8293007c312805302da00cc6f287c12606352407c87bb06fa18941a890db066e2ddc5d18b97173e)) (q (ReplayFast.packedGroup 6 0x1d45c7800518620fd4606862519a22faca0a895317521e741c582c117fa052402282210a2e29ac5368dc71396047413480bb073608049b045178c4a03fc4a98ba909fe30e40028c310f3a311c3ba8abd26c50b0631295d482930fd4606862519a2254c5d48beb00ea2e3c5fe804502921a849238cbd01aa0b044c98c9909a613fc61c800518622ea43ce80ff2af638820a4c075171e0fd4606862519a22fac37980ff12a62ea41c5941509fe311c0a4914111dd05265528aa913223a2477581488a2303542fa8a371932468a1fac4ff18720fd431d80ff188e17b4a3d85170442144228bcce3213a107459e451189fe30e40028c3107ea18ec5fe879b01fe311c356929687eb03fc62386ad0bda13fc61c83f514a232a4aea947a87eb01d45c78cd117d61bcc07f895317520e2c27f8c39000a30c43ce9415188e1ab42f687010cde57545fe947b008a32a44c68a17023a0fd481c44ff89fe36345e0410b8b2e042a287c5a5145d13fe3da835119fe4ee43da807501fe029c312833889fb54e404244e3996a3e5a270c63b1dc501d65b98074895b1d4c44c4075895a30e407f84a51f16241c1d38005188e369419080d126d22bf40f68d4519c64274606807501aa10749098aa508e217dc9cd947a895b12943da915c894b44841c4c7cd064d00166f28235094a30341c48bfd01fe311c61392fb270218342568339000a30e4a3d84e10652253461f9363297a553c1d28aa517521e8c83844e1871212940028c3928f603fc11a84ad067230345fe8c270c1a4e043e08c47278a349406a81cb07360c848af9166800b08d4256941501fe129419c8c0d07122ff4613860d27024bec5f58c470e623a5c5d6904715523a240028700895b1f04256915d178112b607f823517d6311c21480ff046a4e0461384a5181a0e245fe8c4713522abc61c44a58f8255343e08cff0f8212943e091b4894b1894053438987121f1c727839b07121f1c31792030a92029a1c4d1870c762f1c61c80ff188e2f0425286472a2a56bc5598ba917d60df4115810f184e0e2460d86e91a5a0eda252c23501fe0ce43208cdc890f4ea48b343b98abe1fe207fc0ff0c760ee4711446b85f221aa1dcc7cd01fd0da60f6824c81ff4e8c252892506d203fcac78a952b56178c2438f1a81ff03fc4928c391176588c1dc8c7517810da65d484a5034e309c5fe80ff181a1834005944f095a30e49f187a3146e32641b4846b2aea089c41889f0895b069c426958f067a089a252c1a7184e2ff407f8c0d0c1a002ca2789250f2e1f3c3da8ba918724f8ca3d929714763a2c110822b132e20c45e08abb17d60e6c67180d509221c7c5c74491808a0b0207fc9251aaa020c07f883110a6215400790b71202321c22a8bad13721e5c3e790fc81ff35540418beb124a069c656916511fe42dc3f582f5178255c43cb87cf0f822ea472c80fe810724943da884d1aba123c65691650dca17e4041448f924a2a5223fc08b08aa564a192c735095a1d82162c3252339039604f823509fe03e400580e48487027c350885d1f0203e427f881b269a1ccc252909317a1046e0bf94d2813f01447c0892508b50146162803f013e230c3e7811b04aa0b140288c82813f090c5d682c51906002c26080f9084a0fcc461809f0d4213f41bf803f0a524be46d2822b1bc236cc4f28e4713622804764813908fe20cc837447f8d42227ca4292f1102a36c2162c2c508fe138c6c6957a88ff0b1427e84c1001603e41218bad084a027c3508d8d0a524be48ae883319e62a94721889f25e20e6c1908abf22be53048b390ad0f462c7c8de95c120ca4b6456a8c03014a1acc5b142c58f9e002c07c889f190a4bc2121c00b01f2116c350805d091e124474b824310da4574162847f1c2e57c40fc85b30cda056c39a84fe88ff1a8422d848f04861244436915d058a017480c8e9707365022162c05d04c246f433685b320b9090e2488e9708b6017423f84e1116222cc43c82430f6a179ca0482c529cd1386248839b0922457423f8e97117e13840fc81c489c31a8427086670cda52142be85db2c891386194826102b61cec8b3447f9d2e0ca402e800b01f21a843e783a502364914af8804b08fe09841ba83d507be3a7c27f447f8cda52142d3847e807f1ed4730803f0039124600580f900ba227c97889e703260c8c78f81050e6a400ca86448f80ba1a84925846300e252bc741445b8d42124427084e315ba3e042478bad117218ec22d448f89c2138c3508add01f2124426088c3077e3c4c641850f1062211424792f9154a391c45c8de10c7e0142287c50f1d8213f2287c6a109c2138c56e8c8309820fcc07c8491013e143c97c8a91060e223440784fe8a1f0efc39c8fdf16422d449ce84ff913e4bc2270c4910d42027c2878f8102e62eb445c84ff1906130476084fd1142563c47e84e1106208ac6f089e91932227c3ba864d1f0d143e27f8c831d8213f424884c1013e002c07c8429117622e401f92f919e62a947218fa70c761e8ca60403f935200fa27fc4911e25138661084e1180d13f65cf84e1173513ce00f89de89c7308c60484e18d5a1a8c07c800b00491296740894c8923138407c84910d5a1292270c4911186002c01286a31c190dae022875906d6095a248c7c1289105ce48088fd08aa214c0b9445b80ba492c81e8463102a) (ReplayFast.packedGroup 6 0x35641ea80b880ef0ca44a688c31ace03e49d28d8d004a1f0403b80af18462fcc6108d870c16189404f8c0321a63b9203bc7c1099a2afc31d924903fe3f9c2e88076815f21cc3e091b5015d123e30d8490815f03e401286a70ce61f048ae88c31ace4e946c683290736361c8af860b22ce03541208261069210148b08d2d099e17a42c1848f11d623bc418841d111e02bc1789592891f2a9455484711d122b1c9c3411988a2123c08c474b92b62b3a38acf0500e51bd65d68bd48d6703e462246618e5a2e5a32fcdfd0ff61fdc86b85b3254519762f48fe5099e1d7c9a046479ee20c8c640880f0dd21fd404b8d908bef258c8c445a3901e015a1f7c80f0e661fdc72d87f5217e4b4215ec741138d009615e8bcb004a306432f840719fa191a15ec02518320af45ef83ef07060e341c78bb5173a2e0c2d18321144d168e0128c190436191a1f7c5f71836009460c86b318220fbc30c861d17e22e0ca52882d0c8d11be2128b4b08de258c15b83c889ff0e6419090b51f4a448a1f7c3ef0bee306c15e8bdf004a30643598c111236198421288e315b2227432e8c13115e20b45408a8b151a13fc6848e8912ba11a48238d9f1f020fd49608bf117060724008847b0aae0b9459f43ef8bee306c15e8bdf004a30643598c111236198421288e30cde227460987150cba22bc5408a8b151a34246e3895d147211a48238f810dea4b0423b847b17060fbc1f882e50b4625ec4ed874b109519760128c19113a304c3b887970cba2e7410d90a720063f923a5c3f529c62fc2330c02518321d2c330475ba0061d5c98947558c4641323a8c82d099e387a243c7370e623ad40768399090d1d2e9598c1c8157107c5418a81151a26c4638895d1bce0f241e5847708ea0adc05589988e3f03449ab471b8e6a3732229c847123e114c47f4719908e25b238ac6b31822009460c8619050e0fd45f844bd8e821cfc3f985b10b5e4ce41664033806612f201bc92d006e42dc42a913a806f24b489f8036857b197c49c80251832227415e8c128df70e5419083728def035465343bb8d3a0eea375c17f002d11fe0d8847e8dd3458426786e59afe1d9a360c639073218ca35fc61f1ae91ace2fb869718351ab61a6834904364eba347c3292546046e08d83ea861f250c785830e8d1b3e5c21c80d7166d1a0e2ea87c31115025e15482a3012e003c2a791bf1b9519f621e878a8cc3226c60d465f8bee306a224c9430b9e174c0079251199e112418a94288cbb009460c87ab0f421e9c5f88c150b82304a327c31d07521262326c14f0b89190621d86408c8f227460946418dfa45cca698c668c1f355c3c8436d83b618e46d78e7b24a22b244aa804c83a3074431e836d294907c63e5821b0ad63ce40f845f7804a226c60c45f59876002c60a45c18b8213346ec45c587ce584c15745c18f621cc4222889887b71cc44a58259248107ee7f285dd20061d9a05ac899120a1fdc1ed87f70fea540c0fd8b4d098e02d430443f7913a2ee21c4d1cf1c2105a650d88630bea2f0c8308bc102d217044859231176d05a61c483f70b8a14dc5d88b7902d22ecc30a8bbb09be2e4c3d180450f82379467f8bb719062ebc6d081c9195229444c68a170e0204ac81c866f20a905a63e085c507120fdc2fa8537068605a48478dbd01aa014c2ef84cf1a920df431288b9120e2f0c5dd8b79075a2ebc2fb821d1d0e0d342328db107da3b9c5de8a050392347c5db45f7975e19bc1c483f70b8a17d429b8bb117862de48eb920d176e4bf40e4861b0a3240ac38043439a9218942f383431bed14de02487c70c7613340ff853709da4b14801904c8beb17d491e8bb08beb41845e081a7176e002c5da86730b8a2eec3e089251d3a2ecc641920b1466178e4d985c9803e194a2e2d061007e2f021fbce611b4641841c4804b0f9e0ec4a9983f6871344845b983888b832ebc510807b034e24345e143b78c7a0eda2d6c4cf03cd166e7cc8d368b2f516c650445388aa114c0078853102232842d887f907a6236a2c9ce8d109a2a54a7d85b50fd51646483923e8b0b1eb47eb884d2399109e5048f32846308c421383588897112c48a456f87223f722b5ceb52585155e2e086f7018211da2a4d0ef185514fe35189bc8a5718d48eb90048a2f033475a8cb889ff2a2c7448a811a1251f222fc3950ba6173c94a94d887ff0c74a5b43f58c4640121d3cab90c7e0e9c75443a18c6e19fca7a87851a2a279c0ad436590f630aa17fd6011899094639e873b018a1d6a0e9c00f0d9e37e2078c1d301e204d2127c24f04a20bfc1808f7086b701248ab91e681ef24941ff80f725690b0649281499d6e459485b845e823324941b28f4281ff2f849c09046814f0d6c4f1811880f74184002407582aa0f92002c005029201d431d89750f9a029a002c14900ea2ff4160862528f2029c3e78bfd058251e45d48149178213fc61c822b00ea2e3c1c28bfd0582014c312800501fe311c5f5807b1b3a1a444f4862b19321972160c149178213fc61c8075171e3034160887b17510b060a4807501fe34d43e780a70c6e0ce20a4c1491ace309a0a4c075171e0524305861b2baa2ff20a4c6f309fe30e407f8075000a0524483938122da3344b118975074218943cb947b25f60b0451b8c990eee08840e28ce327424602160c5ef1819052637984ff1872))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc45f2801517ba00ac0d380f900a201dc0b48b9704560d7c01286b710f6570c5ed879d0e3a2f8a1afc22706b618dc191867f29ea0e8444c84af127a043c574435ba462089a015c2272462089c48380270062014400a802b27aa1914b1b4227804e00c4028801502d2089c483835b17ba2f943dd8ec1247a0c9c5cb8bdb10f62df2113c22706b741840028015006201dc1af823519fe1e5c3e68df2844f0054830800501ca009c018807700a205a45ee8be5044e002c24b80f91b4a2f6ca2c8b7d154a11c47b54227804e2f840188be5002a2f74830800501ca0094113809117b50b060578a32844f4184002802717c200c45f2807717ce48f407c81739066060a04fc1ef0dc1009e013846700ba1eec0188051002a05a48308005123258f4601923d27460c9c5f98b9f10f62e1202ec1a700f6243407c4027a0c2001444f80150062014445080270d66002c0d3805d1856301c610930320c218fc328800480bb228401386b3034e002c0128467002a418491e8925000a116c02e8c05183e2fd4048c0af1466482a02ec4671142009c359923d00624c0c31f804b032a24943e09455002a069c0b9923d00ee089c8bc88fb06460a2423f8f0d10e21cdc10a84051eb9009e04f809100ee00a40188193004e368c29b402780a201dc04880290062119c0b48193009654d419180151bca0a24160805d08ce01440b48429074a2a947218031012201dc0148de527c2064c00a8025004e04163288c06804f390c0188de500a201dc9f0819308e2238c00a8169020a482ca7780268583349c5f941059c8611c43d1811927c10246233805102d210a416083a4804f119c0188051002a05a4191819305120d6ca9a85370122009c33c8b2b13e22e2202ec05d1132279c08287352a190e96471803100a2005403b88ed2b8a40bc6f280e4858301440b4842911c600c400a8077154a391c16081090702394c9de8c0729de13ca160c05102d210a4471803100ee0b04279902f1066064c5c442c1985a064c5c5428981a6400c59341658b322e6a00ac03100ee01440b2936b20c20b0400280f9051251e4133801524290a268308005058203e4486816528f22f8c133d061113e00120b2d5eb02c906362f18aa282cb279c14483310c4a01dc0b294010bca099c036818d26e9099e0b2940104ce0cb686a807282cb0a2419881648513189401889e7016250d43aa9494850b13bc12541838d4e02bc7ca403180620014028803e82eb02bc551411996ee49645cd4077823240f403b817502aa118a03bc11900ee060a10cc5e50bce130c34f418382ea0cc43f7848082eb0c8c798411986460462040c58b010105c63fa8c5b0aa62ca4039411980ee3dc479881830f2200c431d86370c4a182c03b8f711e62060c248821911321ce44a6817102ea00146338118830701dc10c83e51ee2226439c894d1e6205c40ba82a90546063434c91d700e600142c3828503060a2405c82670bce03ac305863b023201dc633428980ee3dc46b2428580ee3dc40b882a304320f940c680731e6201440468e37050a02e210cc17100ee3dc44a68f31054602c41ec90c682eb0aa4151805d2496483400785b1218a3a141f08f3082e301dc7b8817106463cc405883ea82e305d40b8858b0afa1fe20b8c07702ea446c0b841758bca17a431d8c6b15b505c603b887100e501de028807707ba0f7c0d78f31207a056c058814f129a05d410c832d051205c4636869b07ae0ee2144c07707be40f41ee8f310162253402881af02ea0864196814f02b60a241eb81a70d3e153c8fd87f8865b17942f4863b15b50a260ba805100ee0f7c1ee8f31207a056c058814f035e08641ea82890ff247ec8ff80728513157c6db857d0bd105d603b83dd207a3cc405883d502e905c648e8170850b099c082863f221a1242133c6251fd101de1918f3100ee0fec71b817480ef0c8c7988051207a3c7c5188e37017206cc03b821904ce0a8c1e990c684cf0b343fc91fb22c1086642f910a80ef1fcc16691610afa15ec2f44051865201dc0288f31065a40fc331405187364e6c028832900ee226410c8d491a9a58b48a7920d050a12cc3bf925304cd0a1603b805d1e5e491c22694ca843301dc1948899050a014410c87370e621cd4a048ea928020a242ec89b4851301dc19488990e6e1cd40ad85e90d0e591490642858c6e53d4b1688be84330144649807720c2001400580511ade37ca028c07720c2001400580f900ba0ca492283a52be20e9c20e843b0f9e457445f8d491176012c305863700a2241c1429255209e29443af866f241a4e1c18c8289113e086436d8bf48ebf0e9c92283a500ee1f3c6a488bb120e22fc31b832900ba57c48ae804b050a226470b81f920c2182c862815b0e6a02b236dcc2b205230b2056c0050cee35f40568cb0850b0dbc1308285290d0e9e7e083a500ee41840028329113201741a888d706ea564c0ad84b31e5e0e9c1304641ab26534c036817f1e8d067e3058119a8de19dc6be94db033e32c203bc11900ed172e0fa811b1de1124631f92fe80ef01dc04fc031000901de32080771ace03e46c68025013e5124353802501f2230c9d280af15464de447540af936619cc2e4409f80ee0e6c9cd8e9706523cc46c68d670e8238dc55e86db25261b9c2819161013e00f4af884630a9e172c2dd409f8652) (ReplayFast.packedGroup 6 0x4e84144932304c2438412d86ef23da4c7c2b0866880ef1e5c3e0932680c318445bf402980c200fc2a4802900ee0092014c051007e014c00a800b20c203e43dd8da3000a4e6c014837d073605a477380ff257241bc41984f280ef368c3259061247a01da034d64317c501460ca803f00a204846d1806920c203fe002923d010503de0b4805d002a2eb472384711b52046492c8de116f9020e02980e50f7603da034c0510c76368c090803f00a600545d680ff032a01a48308083000a03e43dd80771e623cdc3c88e37241a179c40a93d1044e2a947238a7f29b5089e3e68015175a3cfc76386a110623c84923419580a203fc6d1803f157903fe31d87c726cd01de07f800480d3473c03484ed226a2732028d061007e014c03b87bb2746014203bc19500ee048401f822704820146028822d15790906002800b00a600fc1d895c9033e22f2113c19500ee3b04113419580ee00fc6a683b1004501de01f807726d6008a03bc92501f2241c002812100a6065403b824302d106560028907124a03e401f805301ca04840258227032a254c3058241154a11c42978243920e249401f80530242012c11380ad832a254c30580ac848300fc00a8bad208e3cfc4778be517ba2f6c5f1841d09be1e6c2888d58844f001402980e5007e0484abd80f682db001402e8025007e03e400a8bad00a6039408a8193044e182c45f87c102d9089e555895d15523a2455284710ce64a6490592c716fe37ec5ed40f781f200547738da101ed064e07c8015007e014c1be83b10736008c77380e501ef550407b412183262dcc09041bf88da048c9a24121807e2af4252410f8e624a8467240ff81f200545d6805302d9036e44b8250807f00fc00e405d80ba014c06d810920c203fc08780230a6e51ba087c10f007f4184002839b007d020e91e8083004503fe0299061000a043c02e8109002a300c0728121154a03fc91e8bf307361854a2040ff80a600545d680ff01f104860298c03002a043c02e81091c8e0e6c27c410f80a6043c029801d1842048407c81bf18061eec5f08015175a41843e08005117e0394305904727362a945f98471133506fe06d81bf004618bc64d41bf8f6a3522090c121124a3532090d5ab00a6300c06d8b9f00ba30840908abf17e621ec1168168834f0c8457e824122cd036e1d8874900ba042406d83b109c2048402581948243014c087d06128dd036e06d810f123a346a087c05301b61ef402e8109002a001407294a91c46182ca2040db80a6300c02e8109002a2eb407c9061000a039407f8aa51c8e363427c405d80ba014c5b98b8480bb014c5c2863f07663f1c45f87cd0099008e0268053002a2eb4830800500ba1f040118be52c7a30843128d4926060df407c91b502d24ae47fc8a231711008e02e87c10c4a361c02980db021e2e7c00a8bad00ba189498180f9084a1f0474e89071a920df40b491f300463ff46d940db80ba189498180f90f823a744838d4906fa00540298b97073605a477380230456036c5f3410f80ba1f046a483b3002a2eb402e9061000a189498180f9084a0fcc3e08e9d120e35241be80530686423c06a810f16ee07246ed8a0514022e944c880231b0e1462087d06100ba1f0400a8bad0c4a4c0c07c84251d3a241c6a4837d00a60e6c0b4802304564ae483780db906636ca02ed06129b6418402e810f1a9a249406d80f9002a0014090889f2791048607c804d00a6288c002957b024105b644f8be3183e2e845c38817269d048600a8bad00a6512444f8be317422e1c9a88c2c81b7043c6a6892501f241840298d6f000a036c0b4410f9ade418400285ed00a60e6c0b4802b01f2036e0118fba80bb418400285ed00a6241c3dd963d1a9a00ac1cd816880a700540d380db120e01749dc8de527aa043c31b8be5172e2f6c45e837d07660e6c0b48ee7191a58dc4f4805319321a448e184d30c55044e26f874a81b700545d6807b034e03e431b93b91bca24f49ea88b9117a0df46b383b302d23b9c06d80f71c8e2a9476286a10a52227c84340f7802a2eb40b4911f1f2e3f8ca0640db927a35349ea8de523de4ee403d88c306a203dc34883270c56134ca6d88c3002a2eb444f8caf19623dbc5f1402386a2008c1938da080471eec07c8351064e418400a92b906a2014c33780db16ee008c33b868b0e662c9a06dc015175a10cc06d8be117b62e5c30d87a304560cac0228db313d227ac41f883d1aa63a24134826b232633d206dd061000a0d4400a8bad1ff22e7c1ce8bf323e626dca37804513d21c3c7cd407786a22f745c08381002a2eb45ee83f31806090c6f88f9f1d8900ae01580db00ed03de31285e5229e048402940db8c4a41849818e230f9e32ba03bc02b27462e6a015c02b0d42069c03b8625197a491c06a84d304560954492930319be35bc493407781ca3d12028c1a7002a2b74492884701ee3e441f788ff0c4a42dc17d82f515b640945948f08805701ec0d3802b180618940d388c3260651ba015c02b00a209541a8807728f20c9c5be4077802a2eb400580251bc202bc4f24051802a2eb419a8625260651e4a34402b84aa00545d68351064e2e0419a802a806306fc06d843102820d74723897080572f74461816c804f0114834401580a2089c1918027002a044c1d9954a804f4f541134015804e0d6c5be82270c6e)) (q (ReplayFast.packedGroup 6 0x15e42d38101864a157a023c631111e0bc4163831f008e14e429d84f11b6d030e3998847101e1fd485f8079018603fe0028bfb184a14f46058e5701ee30dc6f7831701f101e6072880f108e247c03c92d081f3001400580251cae310c7bd865281ef2c143d682fe818700143998847101e1fd485f80e50516030c01b8199177e2fa448f8c4301ee42dc154815d05f22f5444786cb083e0fcc1e487c513ea478c5d340f78e66211c40787f5120a03dcab386f508aa0af400785590b5e534430440f7800a211c4828c9f006e002c1df9373263650dc4078a8e81cb203c8b740c39f7239cc47c81628133203c1db402d805a0156002931a805b1144194809906f600b47788b5d05f20154672824c80ab0264061402d8652114404c837b005a07d417c83d92b2500b6194845107d605fc04c837b001634b406180f900aa03dc85b801b194e07b4072802d0ed2023430486030a3e140202ac0050292015404c817f1a5a2504194845106ea0dec005808f01160c04179824902be159c19f80ff11064f348b0858d1136067207fc88f0ed2160407f85d70a3a181207fc5810a4e175a07cc941065211441bd80f901ee0c0419e926281f30ca422883eb06f6002c39b81ed01ca06c4016876281ef09344268b050f5a498c2da92ad2421030e1948451072e0dd204cc4510652002c04c811b07c5026604c84510652002c06182fd24c6541c19e80fb0e6a3a5a061d593055e01b4a69409988a20ca400580c3054a0262061d2e701c902664a0809924c6030c07e91c081870ca4228800b0b962d1402a809924c63d0c06180d51136001400580251816395c61282c10be1030e002860b16224cdc09285c110da07fa04cc329001611442e58b45036a42dc07b405588a20ca400580550186498c04c80e5054a07d485b837b168a03de1cc81008133114419480f706f60b74194845101ee0dec1ba80c315a6498c02a800b01320be41f1817f0926057c0588941000a310c1948e05175211441bd824918721e8404786a1067a03e43aa850081f300146138beb188639a474b8b8f19d21d6c6f640998652114407b80c324c6015400785b50b5603e41f1817f160a34b404c40f98186498c02a800f0b5616d4194845101ee3c0c582809881ef1144194800b0c82030c931805508a20ca4005808f0d1e0be414d8b4501ee4dd4a1a94d300de06042b180f9237a049c68a40f98bfe2d5207bc00b08a2023c34782f9168a0a6c0618ad324c60d0469d80f70e6a03ec19e40f78e26356a061c05508a20ca406180f701f24404ac940f98016534c036817f1d322d7207bc45106520dec4298e928187015422883290016030c072c3e30dd60faa061c05505fa3d5202ac451001602340458055036a06b43479263190e14b404f81fd10d221b43b1405588a20ca41bd805524c64ab40d891a080ab0ca4228837b00aa46540fc81ed03ea0fac0d8814b005a32e202ac84d0652006c228837b011601541264075866201d2056c7f7012e1fd204cc37506f609348c78277111d01ee06180b880ef24ac3954061984e50548bb4055800a0154621405d9dda1e6442a800e80ab21cc986402ba29a01b40388b9117da311c01593410cde1a4c6748c28805736146234029800a179c1a4834d095e07cc10b94d101f60ef2011c005165a2fa200ece970652007405c815b02aa003c226837506f6092417c92a3004643ac30140238dda188488a401d865207e49ee837a802b0014605908d1c55001601183ad003a418411a94db004651e483082351afa00ac01180550c1633fc3cb923120c20014a3c80e5075a007401485091dbe24fc7608235002a05a40d381c504424a5a00ac029004651e491890610a123b7c49f8ec1046a00541a880988057008c1d6801d0052142476f893f1d8233fc11a9479246236fc0b4802b04ce2e1c1b28ba08057008c01485091dbe51e49188cff127e3b046df8169075a0074015403fa3ea2d1a014c02312ea00a45f79479004500a60118029007e48c45f94029804625d48308cb10046404c0118029127e362a014c029007f25d4011402982d201745cc802916fe037c1c28061004a2b1c51d89ed06ba08ac01f8bf680c300545d6800b20c203e4002890b09c5017669a8022805700ac60340538bc627fa028cb530cb500a630680608047008c1d9954b00460ecc0298fc724ea18fc0688da5009a09f40df882f069e473c8728218804700a49b580228053008c014804b007e014c028805d20c202b202ec2bb0045014601182bb00f600fc0118029009654d44618d7d002a2eb402e803f02d201dc02880230052012ca9a80530286137c07b8be717c64e8c3cd80f91dce570207bc8c315de19da041c00b004901de5f28b8915de301a011c029007e01748308005004601dc005808301fe03dc0828be481ef014c02e803f005241840028023010605a403b800b004a19cc072802b01ee29042e440ff923258da041c03f0052008c830800500ee002c4928053045a067c6b54077a0c20014029803f0052008c072805100ba00545d680f90f76020ca218193022a0c845528aab1c86257483780771b0e182c07f8d6f0b3a0594a5e84df16fe37ec5cc40ff807e01440149061000a008c07c80530f76020c00a80e528862a947218aab12ba41bc03b8bad022a20cc0b68775113e08844a88ce3213a) (ReplayFast.packedGroup 6 0x13544788aa514de26cc4d8874503f21ffc3f3865305220a4c337867500a2196c46f8963094605041e18b3f0952163c85a81010962153226ac9b30d4e20e441d87d909aa19d44b18b3f0282196a26ac83910761f6432b8141027e333225dcaa305ed12a6401880512c60f241e587dd05220a4c0a08b53167e12ec26a84a88a931d1495981f888af188c2f2418790c2061c58243b99256535a0c3c5b50b524a3c0c341d18ffe15242a784470fd6115c0e8891f0772332418f454f8a92247c54a4187839a1eb4ad1818681b71cf439d8321073203b492a80da8a9334ec39880548a6f0e9c5c7452f8bc6294a296c42302820f2a24fc8350df10dfe24f811506fe049a06dc73101b511ce39986468513366423941cb82860a220c1c90b030506f63d981ca801b06f400640ad857a02b20e8c91f0b2504ce09981d0869f1cd41a745298c961bc2293c64b0d3d146632586ec8033192c00c40178c96005a0afc64b02bd1446325856489f3192c2b144e18c96157a258c64b0acd05863258160894b192c37340258cd6009224bc6650049124e333802489234f64012415b82b600920a8c1510049121e343802489031a2c012414d829a00920a9c153004905660ac802488ff1a24012446d8aa2009222dc6dd0049114e366802488a31b24012444b8d8e00921fcc68500490fae340802487c319fc01243df8ab600921eec6d900490f6e2ae802487b3155401243d386122daa13ac89704e90cde00d8336877f4e0c281428985124e1a1dec08f13110eee0ae8eb28257011c095419f833e33da152c2a51bb90ee648f85968397072c1ed43b3888e166a006c6b90019051e1bf81468763246c50a43ada92e04121d3cfed02090e961cf8f84874718d450343a18f8a1aba1cec82d0cb90e6e3d5856e87030e4435f436d81960e8a099c643026502563f48094800300045b743658b06490a1b0c40719f90d7e038964486b753fc9a3434fa39e121a1a1c3ab06d90d0639f83f8867f1edc1b043358e62440a199c73b25390cbe49688c086570c8c58d428d92560a32193c32925450c9649792a685ff188c44242fb872a3ca217cc73122510bce967810483e30ebc0f842df8d36425216ec32f0775010602086b285771cdc87642ad923e2b2a0e6c73103990aa69978104854b297437a4289a4f603da13ecb35018506a60d48e7e84ef19a401242518cda0092124c8970e7a092439d825084d71cd439b80fa84cf223c4458315020d096ea688c7e84a303ec1bd424381a6025a03dd4d100f50016002900e848300144eb4235800a1ab2116c0051cad06ae00281aa844f00149ff404f800a013a10cc0051c7d07fe00284b083fb00147b141f9800a591a0fac005131506fe002949a835b0014a3141a7800a353a0cfc00525e506760028f5e833300149904195800a4e320c9c005261505c6002911282db00149834169800a4cda049c00501250596002912c82c70014805415d800a3caa0a1c005162104d600283bc824f00145d34125800a3092090c00515d9046e0028be88233001461e4115800a2efa083c005128904160028c42820300145fd40ff800a192207bc005181503a60028b8c81cb001461b40c3800a30ba05ac739232102860028b1103a24cda04cc0850f22167c2f340978bca17a4311912480170014005931b1022247c229884719de236c8d790b511fe15f48e540798a7a195a023c00524822efc7f98be88017211c023892b255e011c4958733108e203c3fa80e500164b442e78db700f2559c0078455286d01e6023892b108e203c07292d10b9e1ccc3fa800b0ba6157c48194d70e220a740b84047808e03941548847101e1ccc3fa807908aa003c2ac848080f3011c0728847101e0af439987f5012e36448b0857d0c8d011e04c8847008e24b447e40478e66211c40787f5001603940618b490ece36dc05a87c3217e1f143cb80a1013201e40238287004a4b446508907147a2a04001889b114d030e3998847101e1fd400580e5016a1f0c85f80a1008e1f1403c828705f60b7c9dd871911360cca05ac80f0e6602d2050c733108e203c3fa80e5001602843e180b58ec631bc82140a18e66211c40787f501ca42fc0508733108e203c3fa90bf0132011c07287c5009a02d448a892d15764eec2259081091222445a482ad09161d9c08381350bba04b205ac7c5108e1ccc40787f5008e03dc85f807901ca4b4448f889b2ae64da416f8b488133011c3998847101e1fd4072800b0b620cf46db9452808f01e43998847101e1fd4072800b0332247c04c804701d10266423873301ca026448292ef108e02644829567101e1ccc0728b490ec63f543e180b48133203c42387330332247c483803700f21fd4072800b216e1b8c154815d05f236dc36580990f86410a04cc0051e5642fc44787970f8a28f45408c71113630e469d91f680f300143998847101e1fd4072800b184a02645c68079006e06644eb8be9123e07246218f7b018603fc44787c30f5a1f147958ba702021a8485b8701055229545ea8d3b23c504064238079101e1ccc0cc87f5018603fc44787c30f5a02d207fc733006e039417882c70b460c7a061c00b0af2169c441810080f31ccc423880f0fea002c03c85790b4e42fc2af87c3064901e63998847101e1fd403c8e5b01fd026604c80c2808f1f0c0058037008e))) (q (q (ReplayFast.packedGroup 6 0xb0e11594be82c703943ff8129024e058c29a81008573400c3aa41e78e6e3b0a0b1c7a302c6299464c8a6f154e33cc20e801f0fce0a2c1ab41639bea392c110811508760ca40b18e9682e703940b6810502e604920b7c735098e1d820b1c26b06f500e601c803b0ffe104446f405f80be2a8c975405f8d4e007c41989b314de172481d87e70aee0ae402f40398076014406181190d32104c01c80e502c6241c6e04163824a11fc353866f031a3b92051c7310f6656f201dc051023200ec16181e701ca049408d82410aa22aa47448aa3136626c455284711c8e03a408280c30ffe0d841a8816301461bd41db810102de237c91484cf1f66141c07b416f820211fc90580f70c4e3a5c07a92dc81470414051866f0b9211fa051c11b084a041412080c3024a04843ff88df07da0f2c1e483b705220ae408080a30c1605a468a90510196328c06240a389fe15d42df805f02de028a27fd3ab15f613f62bb805e86c3046c061811506c21bd46f08259024d11e635385c886c304141b080c283cf0b0c074803b020a01440f380c2850b0404092812101ee05a482c8faf16a5079e2e0873104b203442d6902d03ce20b47f2905109fe08543ae82851f250b0e01d810504820144061812502321ffc0848361105a1bd423c82c301ca36d49a042c38186153c08d84250392281467983f115520b0c74491848587048427e82c300bd13f608d8425018604842a7805f1be20ae4818403b9192014406187ff007613f4074455199e63b94214816289fb0edc08088e31186041c08d812504b213f409380e5000a1e8c53e80f7115a04540d6837f1d7d00ee08c805101861ffc2a3854f119600ea2a7c1090236011c1c5854990e6049a01dc8e31186041c27e80e5023604940e48241140a10940d6803b0dea400c74b44fd8b82073427e403b823604940e488e3048206b401d870114a234247728d3d01c900ee47181ad0236109437a8329024a08b435394c51a761cd4135803b0171151e084815d028614d63aa90031cb514864c8825689fb3f5c6da87ad09f90afe10d80570eb61da20f0c15b0171066e31184cd20a631a4594882d03c201c4293416b8f4601141c581c90e0229545298a5b1322390c4d9895d023a123c96c86550ca60afc0b5819a8a1b16b427f4507aa9e340c6f744fd843a088a14fc0d111321d6c888405f80be460a05bc487090201cc10e80b7053e1194254c71b01090f763cb87ad07b9129e1ca88731eda26fc26b85831b6a31a413c8d3b092b21cc02483950e6a400c3a68d71197e125407f85350b6e141a13ccd3d04f103761ca8f6d09ae133c06e44798c1640140ae403b8076056a200c2cd25aa027a1eecfa701c908ce045809f0129001e59f89d50fce151c00384a71bfe36b43ce8232832b24e4200404f8526013a09dc45b07ba003a004c009027501463a281f905ce01420a0c1b102c101463a281f90232152435987ff02360904028847f11be0fb40a086f5084a06dc0728cf3154626c423c85e90786009409c819488f31acc08d86f5084a090408c80e519e62aac4ae8aa3136200141f68125097612c42f084a909261a842d884790c4e188c2fd80e9020237c43cd837d008e0cec63244798d42182c3598425023203946798aab12ba049407b833d027a2194080863d01d207246f884792b7e0e2c18385bd024e1f4444744a98dea0fb409c83ca836f1acc08d86f5084a11fc46f83ed048204942578189097612c42f081b7092604e481384d501ee12a41b844d58c1213ec27e41b78dea0fb4120811b0d66049435085b1036e4064290800f0c4e17e407484d51e7e011c9ef44d5a11240d20dbc6b302361bd42128241024a116c0da81b701ee0dc4555895d01a20fb408d80e91be20df4023833b06e912ee24b93db004912c67e78e2d281e124a257c6b3023611fc46f83ed048217a41e1847f004a04e40d586f5084a23bc254caa3136206521e1c57b2681050623f89f8827b04640728005165e553a085c33d09250146120874503f2152409287ff00a2042c09e86b30d4e046c21588f1154626cc0a085c883833a5c30280fb095e2c7429880488283050437a413d82161d140fc80510dea04942a486b304821ffc09e814102321a9c4758aa31366150c329413d8216014437a81250a921acc353824102361d140fc8119100a200c09087ff078603947728aa515462aa472189b31d12050405181c124be12a42fb85c3145225ac09e86548383071c0e08ccc89531e6c286877287871d140fc80510dea04942a486b30d4e090408d8119100a200c09087ff028212c40e384a9083a10b40d685a5145e0f0c65280a28787049430584bb07863a5c919815c89771acc07b860d0b86497a1e1c329078512a609286b30d4e090425444b18ffe0504353811b0242258c59f842d0953063447841418cde27e2085c0510dea04942a486b30d4e04644028803000a1f640a0810b0cb60494353824113663f42085c7d90d6620ec41c81250d4e090408d8121083a10b40d68b4f0652258433a81c70cae26cc5298aa301461c0c305810b0a1205a40ae83c398b203d462b8e96828304643ec85490e8a07e402886f50272050420e8cb28283049435986a704821ffc4778aa3136627444fc4051824a1524359811b0976007c2a486b30236109409286a70482048408c8803100a) (ReplayFast.packedGroup 6 0xe7c078416380121ffc01c8943030e058c0b5800f062a117c44a41878b9e16e4445416b823203944a1808d01161b5c22986d3219a1acc07b91510d06049c08087a305d20e9410c41638e622b7c83a81b50df905560aa8163252905560aa800f02c7173c83984d682ab250c0ea8d72814f1ffc0ca800903f2029c01c414d862a0c04448414b8f5a2b7a05fc31505fa2242053c43b12860e541fd8aad0932087410a8315055e0d5a031c2c70622435a01ac6a10925002608a8039023204843ff814b020202dc01a811b222e041400487311b6a1eb47eb81cd02de351cad18215024e0dfc8e7808502ce029457f823524d62d6c07b821922c203a44bf80df0dea011405f841f014d002608c80e50ffe00e408a80b7006a445c08288071012046c0a581010242053437a83f3083e05543e2805704b2086c0b781e7200603a4025804700c60294004822105060c6457f880b01ed002620f8b6913ca27a44d88c9907960f243ed82910ef6137426c800882ab045420f80e5024e0dfc0fa87a30456279464e89b127290536072811b02020454065812706fe1e8c115894101ca045435981ad000a3272065c7c5057d018e20f81e5045e0a4c04283c916da27d41be8e4716d100d605b803900c600d403780711dd100d603187ff016e00d453b85e680c71ffc05b80350a16052c08081150072188431c80f701d2039443d80ca806b02dc0a5803902321ffc2679007020a2024403806324a2177426784c70202067431c80e90c4203dc2ec85dd0c16133c08a81210eba058c18e831b024e01cc1c2804502ce07640c78963135600d4359815510f6039201ac1670eba045406f84670de600d456f8191029a073c7d8416381be182c4a18f19111a225471687110e46127425081bf0cfa0c0c1be86b30dea003c95581af13d62ac413b4063816e133c01c814b0ffe058c03186b302d6250c18d831523ae01cc7bf81d90e5105ae4a18d07064a06fc00792f7093a240c38b93ba80c7133c0b580e5098e250c08081150232238c0028035030e049c3d1822b1f4e29b464c89ed154e07bc3a78213049a01cc16d80630bbe0672031c943047e07540ed80e9070a018c37a829b03be003c437945b0e4909360ec8695047f1274394841d1b9d084e4a1831b110e475c7ae81d90e5d07be26784c70ec61cdc0f7831b23ae14cc03941ef92862234a74830305fa127416d9352830f250c1ff87c5063a454402594e906020a0a01ac8e3099e250c3ae8757006a0c748a883a129d20c0c77b40358eae1d7410088e301ca133c2638943022a046409387a304563e9c53689cb006a2234a748303093a07646a34035860e0c6c132807306fa00d20b5c4c70e621eb47eb816b0d2a351a0b5cadf03aa022c4a187290e5e3f84a6f8877063a49b46bc879282c7505c05b41558f5a488a05bc0390ffe02da0a5c0390ffe014c05bd11703f1014e292803880a33b34ad192568073014c02880390d6602dc07280c30ffe252400f8129024e052c72d8101006e03e6041812501ee03e418b920a82972524041812502aa00dc08a80f701f2290472384710586482c0b1403d925a225c39a8737006e0ecc720824d0079014e05b80e500721acc0418051018604943ff811b04824acc082867300a603dc1168125003e17245208471241604041db80e902860724064405380721acc041812500a2030c95981050ce60464120811b016e03943ff801f00f603a402981c90a8e1bd4016814913ce57ac1918f1f029602143ad81730bd2179c8b085830afa0324350890521820f5412f85ba8193194c824870080f74aec263807a80a7007c2f681250ce6090408d81210ffe03a42a380530a9e0d444398127033604040b580450d521a94064842112ae25ac4c38e6d04ae04fc4c789b30cb103260e488cb019211dc7368a0113061482029c11b01d207243398121022a107c0238ff91402014c0648e470d521a94736823112d501ee8e78627257645d42c3852726be060410a807a82e70d241a6821b0269052e42a885311ee3a84007403d807a0dea05bc051018600e435987ff03a2028e0e687310f5a3f5c1b1884d0ec2085495b824b160a061cb0a888f0a3a3eaa01dca9f2c0a03f417d403980a2030c08c87ff007600e40b680a30dea02dc072800502e6052c3cb87c5024e512c69d811482e70394094816d024e055408a84330456512c6d987a3070a058e08083b701d1055644b834f094e03720a5c16f01ca396c0808129024e1e8c8e78d471eda0df40a583950229052e2198ebe819704a409340b79b6a1eb40b7823f1fae08543d6816f016e1eb4398816f1db62a7a05bc0cb19c9028e01c803b00a2030c47187ff016e1cc42e08db50f5a3f5c1fe816f02c6343433e8fab0146052c0b981550e0d052e7eb87ad042607bc275807302960f9a0b9ca9f02e605560458155013e0f9a0b9d01904ce4a22051c7ad0e62028c1d081e70c99058e76785c11b6a1eb40b7816307fa3f5c0b9843f087a40646bc934924da3ac4246888a82e71eb40b783310e621d847eb85c102e64d9477e878282e7023c4278d790f1d058e1fe8fd70f5a1cc421d84ef066e027c1f38155029e4064b198073160a16a402c40b7807205b401d80510186049408c87ff01ca00140b9816301ee553c5528e4728563b3c05b80e9024e0b0c19180dd0229)) (q (ReplayFast.packedGroup 6 0x3546a58241048a093695986b281df105c077422f845e008a122c37d008e079c0fc8d4b257e04cc0688cd9042608bc0618115024a08b407b810115822a8c4d886f5047e42e40778897239e1a6446e85e911be21e443484ab10221e3409e423f87da42d4764869b027217a426191cf0696083405c41e7880e452a035d2bf026603444228a850e7201ac09181e6845f0e0c1fb421394f2046a0fcc37f189e046a063c4f50c5221443db85d51aa2031c122853904b601220f7c4bf0e8d079e83185e883bb0f7c24b41db8afa14420e7d1cf246e02120d7c3d90ff502761a4809d239d06a6012849703623a42056c0ad18cd029e1fd80a7161a19f400781591b21061e0a980cf1eb2056a067c3db0e7e1fd2053c73910b2029a05bc6a1092d029e1ef87f4811f1cc4686405987be114424b40579dd2033c57f405382a6009201cc0851a320aec14c8ee88013002401c80a700a6016405b805700ef061c0d4406d9256023404785cf10a601dc448888b03ba1f14036831e83533edc2928621217a200468a8601236e14042e78726830f1b3c2928621217a178468a8d93298a4fba02bc7ff00720024053805300b202dc02b81870d6624ac7208f7e830f03dc072852502021a8467681050232046c002890d1dca2a947218b1f0a91015e02c81190ffe00e400480a700a602dc67681051012039408d8057120e24ac359800510e6049c0c386f506521bd407b85250202137c3d195c1035e076c20e860b043217842f28d15099e033c90d80c4830f03dc0728469154a390c58f818680af016408c87ff007200240538053016e33b408288090352073c37a8057037e1aca0efc38b008a1e8c26f8b1f22a629ac5368e430d721ad427489cb16b20a4417183090452268202bc0f701ca046c4718005121a11a45528e432a6e049c58f81010baa1f0c34180570e56574c866834f00da07720e7c1a901ee33b408c80e5005a1acc0b280050a4a040426f81df03ce43e45528e43039e27c20f3c4970c72178439285cf1c59077e07b810109be0ca410c81cf03b71dccae0893114ca107453783e31e76125a0d4c0f719da03940d486f5005a1acc0b2800503b6137c08085d50d061cac39290cd0c864a1a0edc6f501ee046c08c81af039f1e5c07b852502de04043d1812703ce073c35b90f9155225a430592ff0431073e0ad8492835f1bd43b995c114ca3264215842d14de2a9c57b90f9167e125c24989cf0a7a05fc3f3829503ca056c23695170e3506a607b8ced0232039408d86f30a4a21cca228101024e03a410c84df0f46153c02281af010606a44818831163e3a2c5358a6d0d721ad427489cb0ae20a4417182ee83531fac0d485cf00ed06fe4808f6710a61faa0d7c11b0d66059421295c080af015c2ea87c32b46574a0cec0f721f2391458f41878a4a040208bc92b20ce39043f5947281c340640d1908b001e173c910888e80b31ffc004805903f21eb4398816f1a81016601c87ff222d014e01c8693007203842e780a700121ffc0fc8053011e213c39887ad0dbe223c02c831e80a7045c053816503f21acc070808f011a002401c80e5000a014c1f08187298a0d6a029c05303f106561cc9596830f040407b90f90d6e2a94238899b0d82086208bc03901c2173c04780a700121ffc041892b055a3dfc42981f929ae224444586830f5a1f145248071059e0a2438d85030a2216ea070c0a7001200e43ff80e10e1a1c2438583e10d261a448eb81f909f214940808117032a061c8748f7e830f03dc350852902ca061a0cac7ad2a5e3f5a0c3c6b30232039400290cd1dca222c552879720e1045e35081190da253fc36986b302ca0c4408b8891112a039400282fd06021e5c7728aa51c861dcc2698b550c0a0aec07d41558e7613ec25b414b86d21d9a08bc73102950386053800900721ffc1f0869323ae07e429280e10c42180c800880104d6045c0a5c7ad0e0d045e280821d0e3503c63f58b0e81c3149407086c101ee040410c80f10d66059435b88eb154a11c48d680e5043a3f5a078c92b0fd62402070c83101e2001435987eb01c103c62859365160903864958902814f00e4053869303f2002434a869109ad029e078803900121ffc0c380a708864a54241848b0b9e267499e81f90b6603840aa40a780721ffc88b8039030e07544a180f1228a1ffc0fc814b014e188430087251a2a173c28040a7814e00e40c381d51286002408b800f062a0e5424c4117814e1ffc01c81f9030e07540a580f1128628d4004808f072a139c3278d7106d2085408b8378814f00e40788943032a1c9431080a6832b1ffc01c81f9030e07540a5894301e245142e78723014e34542808600830f03c401c894300121ffc394830f0c4207e405389430e56173c94a85d3093a0c540aa416b87d60fe403940a781ee03c401c89430012046414686b3014e104422f834324a210340fc852b04321a442658db5099e0404395812701ca07543d185e905d2058e9998492814f00e41fe8691014d03c601c89430ffe03c466a81f881e300e467d803900120a3408281630f2e1eb407286b30d4204640788221118a39f2078c00902c61e5c3e187ad01ca1f1402680f108861bea078c119020200e44a180090ffe3dfca7f86b301ee03c400785cf08a216e484082e923ae182c78e821881e3114c174860b0432) (ReplayFast.packedGroup 6 0x38046c240e399b201e419088df105236140698243069a0d2400d8fc481430f6425d40939e6238dc1a6407981262a143eb8cd9022a046c0338f4f2566204409286b3035a028406880e30cde11fc34c869d11aa048c8d986a7056a049c5528aa31552391c23889b113663a2490f80790dea07d439c884523d21fd414582c907a205c408687b70889043683192bb050901e619182a306be4f1c09c8079241d038e0688125022a27e49a088df20a21bd407383ed01ee08b473784e3154a2a8c5548aab01c6391c23889b11d1225741ac8ec9079211dc23a81e9038e0adc142829681434acc0d686b301263d3c0928811022a046c03380e901420432088c81105422a1446a8699064641f40b88013044d043608a89f92682237c37a83ed1be227fc4fe89b11a120f2c8d9813907b20092049c093049903d630190230c0100a63118029141d024e34b81150236049404980a18cde11fc8d986a7031900a684480288127046c08a8125012603dc33c80e919b248d4050887910d2529407b80c3020204f4076c0d10bd244942558f268143046408d8115024a024c07b8e1b154626c455284711c8e19e407480d1045a10a44718cd90186048403389f92682237c37a856901ce0fb46ce810102d23b241e4813d20b207a41478b53036d024e050811b19b2019c9608125022a10a408c809311de46cc67981ab092603945a08a0f20c613542f440a1822a046c21486a111de04944718cd90186019c91a809301ee129419e867901d20344a5285e90202418c09e80250362003c05088790ea6585a050c9f9095d024e555895d0012046496080e9039211dc1f688df270a43246c282431aa2095a033d2b300ce03b421380930d3602841be811101ea0b7c025817d0c1e0434415821b03f505f6190820d045d01be0378321056617a426180fb164a02e49cb81608267118c907411386420d141178245010a12d42c68883111234a2088c06701da109c049806f0142361452c40f586fa028403380ed084e1a5c04980f504c60436084838f0045042644e8b8681fb109469040f58d3603fc0be860e81db024c34d869701420c841be936901a207ac07a820d0bd2130c07680b9030a04b4139836c81eb024c03385ad00460e3444e8ba081cf13242f5409380ce0284190837d216a07ac1a4834701a601cc10b842680cf019c34b824080cf028408d813306420df407a80d501264da40f582d500ce029672a837680cf024c06880a103d64da416a869920a203dc20c90b51246042408d813301ea0354190835104aa529410683930bd227bc2618983014a02e4073819102c2020c033409382360284190837d01d20e2c09380fd012642d403980d30691024e1be80a1023603a41c5812701fa1a64190810d069207142f485e5080e162437a809301063abc0f380fe821b01bc08680e91b0a028408d838b0a82049a086c0a1023603a41c5812701fa1a6409980f501aa0c841be8d8f021a1774688860e821b028408d80e90716049c07e869906fa1784203813301ea035494180e5021a044419081131f1a0ddc46c823d0472021479884b3096a046425d858d0b7a1c8409291390d661fac7bc85c7034d044e69d80a08127046c1c58127014204cc06186b3084a044c07b809304bd044e35981010142046c09980f501aa0e2c093928301ca0444089806682671434074838b024e4ea410d95372006034c7ad90b481eb046c05080f50266049c1c580e926d203440f5863d05aa42d434c91b082670df4050811b01ea4acc35980fd0d32529419081c501a60e8c03982df01ee05f40a18085026611b42a641c586924fd42f440f5a56603d20bec239038903d6061811b01420c841be817d01ee024c44c825f024e0be4a04838b01ea03a212fc47f01420c841be92bf0096097c20390b504c217a41599063098603ec24b8377047a04ea130c321068a12ec117846d0109097e050832106fa070c1a441cf81a63612049c0a10202046c190837d03ce034c06880e900960e2c09380fd0d32024c2038a591e1e0d1c62881cf2152096e119815e81fb105c9ae409382361acc37a84250142079c06880e90716049c069832106fa03f41a38c5126ba073c1068119001201cc3078621024a1a9c12d809306e64384204833304af001427940938442095c049425b86424a0c1bb80e50442095e3cd8e7c81fb046c05081e701a203a41c581270d660c841be90b5068a09142f08621024a1a9c117808501fa4a0c1bb80e504421e6c73e8f31023103f609386b3064203f412b837324e60884049800f0f3639f41a0811884af0dbc9d68460845f08e411788d6848b0c842ee84c30c1e2c9411c822f86ee09fc0d982f508c1079e190837d26c20d2416a8407216a106434c90510bca17a407484c30716049c1598b2501f64c140b080b882fb1acc08d80a106fa17b403381330d2e05a2099c5ed064227ec690841d084a1bd420389231b2245ac1a4834704c205f452b80132506314400240678bda046c1be813301a203a41c581270d2e034423f80ff034e418c25d80252976019c4fc413388fe0284190837d069217942f48407216a418c2c4849711b21c4c25740a186fa011c66c80d103f24afc0998d4b03ce028407786990bd2418c2c8822f0236045407b86f504ae107c95986b3048a34849728024845f33641174257808e)))) (q (q (q (ReplayFast.packedGroup 6 0x5a44578a83150226cc684807f1dce039a03fc35f10e204e420e80b71852070432a403f80661a64416869b08fe1a4c337802900ce057403f835126ba2c4c4578a8b1d1200fc8bf83b5021a14fc74b8166821b04341da403f80ce00cc349815d005220b434c807f26ba2c4c4578a811a120c841a8869d08fe19bc01f85e7069a03fc10885ed02ce3a5c1af8233024606320b3ca8d12ba2a2c6e38a811a122c4c0ae83b50cc2059c5ff8bed17222f6467486a90d4a0daa0b3ca83136611e2091c321069a084474b835f10e208cc39d9435083a113494486090d42014c69c81fa80a723bc614403f8052019c019869302ba20b434c807f26ba2c4c4578a8b1b8e2a04684847f0176048c01f908902aa014c0be930880a730a45f98be127ca014c47641558bb60c8434e847f05ba004c04283470966180430292ad06ce057c6c8403f80fe019c019869302ba00a4416869926ba2c4c4578a8b1b8e008415a847f0cde3a5c984815515163a245408d0902ba34e43538cc702ce511c5be8bc51f5e00fa0aacc2902ce2f82091c06702ba00a458988af1502000c5448c992592069c0db410d913a01a203fc033105a1a6c03f810d0bb2048c268410d80fe00cc349882d0d361a6423f802900ce06ac0e781c5239e055408641c5869a08440e2415582aa13e404685b11d1d073e416869b0d320b740e741ab80ce00a4019869308fe20b403f86990bb606ac08681fd8096422492e84fb239e021410881710f72082a0d5c03300ce00a4349847f105a05741f4804b0d3219bc1918063002606ac16b8079299a2a042ca8d09076a067cae281fb97da33a45c8419f8d4e4c2203fc0330d261a740f1882d0d361a6423f866f0052019c252807f033e177c268801b020612ac0e7845d003206e480c81e703823c9c3cb810919d2008a0e2c1c50699079e61480c117c1073e1918465038b085c113419f80ce00a4019866f0d2611fc416807f01fe179c05d81ab033d01fe0ae807915122a045458c9900063a240db81c100fe072a0e0c6a30d4e303a0dbd3e50815067e44e819e83570c8c85741a7913a2fd4602920b185500ce01981a39022237a019d2b3006506360af874282fb1a9ca2141679516371c5408d0902ce510c477841d288e4a2c0294167950234249d88a8b1b8e2a24687815d0d421a9c42d86bb18462e145e6846910624f9441d81a3173e0eec74d8b5880a710945e68b9516f607241c0403380a60c8446f84ad006504f62bf851080a71a5c029411d915e03b65408d0901cf4c2405bcd39159e300a029ccd90052014c9844097913a4852029c09719b2237c46e8d8501a604744348879105205a40148067034e03b48319125076a01e400d80531502342407380b72885047607f85e4812f025c960811d0c42178446f9125024712ac92e411d96c2034c91640c182ba0ed47738d390d4e2a945518aa903fa264472389b31d12008444e85c9170e2fd45dc8069179e19c43588b69087211dc23d80c105c22cfa086c15d00f22a04684819301cf3b9c69c93e52519025e01492c119b2057403388dd11be00cc6c28827105221e4434906309a2006c6a883b52612014c773807915023424a218d39016d01e610288ae80a7556c02981390d4e571455189b3003e196a019c1cf0bd100a6033811b00f200a4542803307da101c46a80a5012e4acc85a8a8511aa030c07482df01ee101c37a8419082e0fb435980e307460492071c42527be0dc2061c0d101cd025e9598f4f0dea1acc2128125012e03dc080876d155e039204bc1250d660c849608f311c6e17a407490631be206aca59403380523d3c959807903d603a408d8125039200cc01486b31022237c150866f08fe1a74353801d0286038a00ec3210c463cc471b93eb01f613c400e80b90282180a019c0790052046c033810103d603a47a792b3102204940ae86b311be0724337847f0d321a9c9ae8701024e295452880451322342408e82f711de02ec37a841d10e100a604b8693024a046c03c8699082e07ac07481c9023211fc33792b30d661a9c0868509005203dc0a18ebd0e02032452a8a510a8a150c2388d091df64bac17680328053019c03c8321012e19bc349847f0d32105c41680c303d64d740938125023603a40e492b30d661a9c08682b502461bd409e8029061904f635984250d4e072408c80090242039400292eb14ce28144ef8aa907e23a2411d412380f20c8404b866f0d2611fc34c8417105a07ac092811b01d2072495986b30d4e04343118e9705ba00a43a1800509da497c2de81c0821b04940ae80e38a5e1c02052d0b51056133c3a886e4812f1a5c03c809726d20344491839903d6143482882d5216a03dc073810102d2030c37a812500f20c8408d92b3104e1acc09e84af01fa035494180a4812f03a4092811b00ce4acc35980e3012e0fb420390b50dea0b7c2128df12a5203da04bc0e319b2030c28492b30d66049408d80e90392046403c83210242237c4148d85104e059c069834d06920e5c093821f14ae006c04b80f7045a050c09186f51cea432443f810c8247411c5528aa7155211c41038e890ae61c1435585f6821b0c9c166916b02a6107428884a519221d2a071c11925661acc092811b01d2072403380e307da101c85a86f5104e10946f88a0513fa039468482f7036d038e07180ff11be) (ReplayFast.packedGroup 6 0x5740158011216a20742038ee70d36029420c83ed0052019c1ec84bb0352125c01285e90bca1a840d881390b0203fc2318133235604ec7ab828b044e498439c879700f22a0c54689b112ba0f1c021802327ee548423b40339e9e00ae00890b50d360294014869700321a5c00884071dce42d434d80a507da00a4033803303ce01a401580938182008a034c15d115e04245408d091a722ffc1d88bec8067019c0148011080e42d434d80a50d2e02a4413845d0ad2106420b83ed006654e415880130bd20f0c01f84c30352125c2488227027640641898c7a806708140ae80791516371c0108a8d12ba2a046848a8313623b9c1da803300872ffc5f683b1172100ce4769377026211d423b81c708dd00ae5ff87a51865007601985e480330b7c0544013867642ba008d2b3003a004428a871f002603441ce834d14ae18f40f58a850052019c034802b0d2611fc34c869d0d36234410885e7003212fc9cc914d0086534405c814102c2181c0d2852280870a1c4578a811a1231c405b90b0803b4acc033802900561a4c416801300860c84644869926ba02d45458e891502342454189b3150a2344150869d08fe19bc008801d0132039c35b80bb0ca620c429e87f90592024a021d2b3002600ac416847f0d2619bc01481111dce227460f8c3301e634e2015c1a300274acc0088029002603440f5863d0a2a00ac38f898119b2295c021866f08fe1a6410885e7097e01a406494d1141e064c8a6809681934c2407980b680d310748b58ee68087004ca52801080270044009802b19b2010c23f869900d2188c2f384bf239e0d340e2821101f6273430180b909e206c428c406980861a6423f866f0022004c0158cd9005203bc9ae80e70286007c44e8c1f25e201a406440ef815200a2021c0130022115c02140bba1f223ac3538c0280870044009802b00863364014806711be43249c2882901760c841a68349072e2dc472a81f30f1e02d41da9309113a2a040e093151e2902ee2f285e9097e147c8e7834d069204d410682710f26374a021c011002600ac66c802900ce237446f81970bca17a443c8869097e147c8e7834d007e054c0a8820d03da1e4c05a9309113a2a0461693c9266a30aa01fc0251f9e124a015c6930c6a1792009c0670052010c0088cd901a600fc16f807300264d740e180ef016a2a2c6e38a811a120c8423f86230176230c44c8155012a30a45f68b910056072430e86a106a9004e008804319b200fc0e1866f08fe00a4009819301de0254079caa3136622742e486a7183d03be844830c80270fa406982df00e6188c19182dd002605dc0b880850fa213b417f85cd001e3c3430040b5a29a22bc44e827c812b05f49e18c2280870c1401fc0110052019c01f8143008633640e1866f08fe1a642ef85db26ba01240738095016a22bc3cb889d004614ec60f92f1179e16f457d40b582862a045458d0900063a2403180990f6e212477d4095805200fc0088cd9038619bc23f80430d324d7407381430d36176c03382dd010a02d44578797012a453205aca8315022a2c4d98d091d1202d404c40e798522fb46198b911756070471340b5816e1adc20e86550272364204ccc030382072a031d443016e50842604043807e050c069802900ce010c4578797015234148018d46808700fc0a1802915022a2c6848c711d12070c337847f0086370c77381c1016e048a021c03f038600a423f83e90bb6177c34d86990cde02ec008832305ba004c0318177010a05c43e8809504a6226414184b3008614c42de8098815322740c98b870152301204cc14315022a2c6848dc71d1204ac04c8c2318522f846b68c208133070437f40959ff607bc2e684f8807f0044069827b074500ce25d84b10bc1004695980330d3200fc416869b0d3a11fc349802900ce004406881eb01de2c4c0268019012a4aec31384d1021a03cc86140959dce05a408e401986463c1c151835f012a0f5c0af84e10265004601f80330d32207c150869d08fe039c00c801106420d347088f31059203ec05c8099011b05040b08609011a02d204cc321012a0c9c25e8132802300cc01f80e700321a4c34e815d105a1a6423f866f0052019c0e781c51dce473c086808b03220ed404c807915022a2c5468d0918e2371c744895d1a7200845ff8bed18662e445e18c3b17b21e94674801104621a942ab8b3e8133473c42284fb04e9006634c881f054220b434d869301fe179c04c917f20c600649be952d274d039e01f80330d32207c15080850e7e34ec019803f01ce1a6440f82a1010a128c2ed869302ba20b423f866f0052019c08881fd1dce01e45408a8b1a1231c46e38e890042040c0cf8d39024756a438041039dce30a45c28bb7179a055c6108d9f0d19039e34c869d0d26207c1508085021a023439f85df02ba1f5c416847f0cde00a403380e7038200641908c8900f2141454184b7136614f432940198d2611fc25286990d3a04340f1882d0222040c22e80190371043639f84631eae47a42ac829d001d039e0ae8c2917e62f846018b85183e1e9490286b71d7a2a0400191ad108100fe959803e80ff11540af403f806620b434d869d0d3211fc349866f0052019c01f80d103d603bc589807f2576134407383b5021a084c5848414821b3b9c5408d091a72064a073c32308ca096c1af407f9626)) (q (ReplayFast.packedGroup 6 0x17602e862110010636484818c832703cc56780a4831b02ac07d8909014a02ec72880c8830f2d64022822905d61de20c2c0b701520294084851282ff2114049417d86523a5c4f3873504d602140f04177890201ca086c107016e043477280da82db1204243807282cf583c38a41659fd6074a07cc6bd11dd001e00380f880f7001c03d4161800e14da0aec0070a4d056600391b882af001c179402d800e00b2030c00700c10556003856c828b001c4534141800e0eb209cc00728f504de00383a68267001ca0a4131800e0ce2096c0071ec904ae00382a88247001c998411d800e55ca089c00723ed04460038c72821b001c97d4109800e4d8a083c0070331041600393e28207001c9c940fb800e4f3a07ac007261903ce00393c481df001c0b640ed800e0592073c0072255038e0038af081b7001c61f40d9800e041a064c0071781030e00381048183001c5f540bb800e2e3a05bc007187102d60038c268157001c62340a9800e2ff2052c00718190286003841a8133001c5d44097800e2f5a00ec48710260072046c7eb0b9e0a22019c621006501e631a87b70baa01e404691d705b20b4c449901903aa08da04acc711a1210cc68b88ee81271fdc590888d05e20c7a046c9430f6e01e42ea901123ad01e63db863505024fc40249019067e3b4403ac315001d00660a98f0900310156003805480df1e8c174400785ce001a035c9c504d101a61d581d7019a04da033c4c702a1018e09d81dd09260564007405b8daa3dfc3f5927280a70c841cb8088808721143654041835a23b201fc45110c900d60ac8453092500ce2258600805f0544249402b855601d2014c9e5106226c491c4023827200d2010c5af09c100761ec80250033061c0ac84628027188436880f4802306240bf803f0bd1001e2c892b30046004485a869b0052001c96080c301a2029420b840707da019c009816900320c841cc802b15022a34684800312ba008400e8033083a00bc0e0837501aa2984020403382d202dc23b8bff181e30a40dd920b158e30ec06a9045192900860338029002242d434d80a5000e030c960801302d200640158a81000634241cc8321080e0084076841d005e07040198041981e411c5e44033958e03541ba402f985210945e6402b864201e406d88988043001c00c839926d2004c00890b50d364b0406180d10832101c2f48827078600fc24b8185204e0cf4534812d06f209cc0264019802242d434d8007018600a4960801302d2029420b840700ce3b9c00c801d01da01e4457806b1625007640e869b07b2125c012833d0362118c92d40198022101c77390b50d36001c06180292582004c0b480d1014a019c00c8193016e2a9455184711b5626c44578b13113a0ebc60f8c0517722f3c56380d5047d006600890b50d36001c06180292582004c0b480d1014a15a420c840707da019c00e85e9104e0f0c01f84c30b0206a424b81b10d424d548bc801900f222bc3cb8b13111e4d2413789d880333b9c5408d0900a63cfc57a8bc301562f62009cd4b000f4acc34b8011216a001c16f869b014a101c1f6802900ce008c44e8193170e307c60280e3179d001e0118011003200ac003803300ce1a5c0ae8029216a1a6c05280411516371c0108a8d12ba2a046848a891932343c54189b11b56012c20383ed005e10740218b9117b22ffc6208c290a5a00a400890b50d36029461987a5080e2f642f6882706420d4491f8899002630ec24f836b0e5a0e5c089806e80270d4494580130cc217a4022836b097216fc28d4043883a0254a2393c1084a4a2c5e68b7b054a0f4c330403386421064203903f1e6238dc44c80fb011a02e2017ca81151a34244ae847700d200ca003c0230022101c85a841700320c84015804300ce00a434d80a50d2e05740208a8d12ba2a2c7448dc7150234245448c99150629bc2f683510ad20fb4461802f083a018c0038c3317222f645ff8c41185217d43d281c90846108424f847d12d6259c1b589db148e292c10486c500b619ec674400782ba10b42158425288e4f249e08bcd16f60a943d281c91ac601f44e9943f286637d400381e91975018e85a83211132209c34d8013049217a409d83c3092d010e44c88270d360f643a08f31092e03ec22d813b026613149f340418642226403c88af2a721cec58980fb250100be5418a8115162a344d88d091b8e2574010847508ee00bc019d29b172100be47788ed1b3e00bc17286c30392071c2378b7a80571a5c0ae8019002242d434d80a50ad2101c1f6802900ce03fc30781e5003a010c5408d090006018c3eb802b17b62fb45be8be1178a2f7426080b7086a29846bd9059000100ae54080031a122a0c4d9815d008200cc04b80bb084a00ac2d08efb1791018e54080031a12024c5f68be117ba02dc0318a61083a1bda049ca81000634240f2815d008200cc049809797b22ffc6078c2908421a8c9658a6120b2136c0004093883a02ec031842511d2329c8258bc8808701e445782470f2e3aaa020ca81151a34244ae8033016e4a6c23b401d8d36007405085e480672e045bd899f172100ae216842b084a2cfc5e489d515ce03640a24019a566004485a869b014a00a40198019005600cc00884071dce42d434d80a507da00a40338043012630a45ff8bed18662e4402083b080d334e41da40438066) (ReplayFast.packedGroup 6 0x3fc05c8d0d0bfa00ea021c7ad00964e745a8804280971cc4ad1403198c6031ca7f402f80f2021c8a1400f909a2aea006c321069e2262000c00f113602dc04b80310096016c04c87a100be01542928001022604744f48c99005d000605d80a9008a187c05b87a10de6030400580db01060174052813903be20c441b88350002285c2b8800d147639c2000c083014a02dc09c8321017602a430f87a1001633140018777020a1df411082250d420354000837b09461fac28185cf0b76076c09e806c80bf226c02d800f009600c402a80610d82017c08e40618c860f0202dc04b113600c406080b7001e00fc05d80550f8a016c06481590a4a02a4030880b0149018649586d129ee019a025c89b00620304007800b01b6025c05b80e30106090405a804b01321e8407880bb0266055c0a08a8915022a2c5468d53193231c40018dc71d12257496c8de100aa01840548045093e482c247836b0342108c7d791f504d901860ab8133017602d412085090f8606b405286a31ce21aac287806081e3226c0258099016a00c412080b7001e020c02a80d7015218646458a8118e2000c089920b08b2029206bc055019f1f0c12e404b913602d40188241018202dc007803f017604cc0ab805504361f1406780a900961e7c4ca8a81151a31c44ae887302b22b8c07340cf8f8a02ec06080970106098c06481ad21c6029201fc25900a900c644d80b7001e00c414680c9068602ec01f809900aa1494054887b011b00e4052403f82520152018c467113602dc007800b01b6025c04180b5007e02a43cf861900aa1d140948099011a02ec02280cf019208ac01880f113d20d6406b842f1386286407940f1808a18643cf8d531a1e3264134839b23ba4b6467a40318d5200c206bc61910f6029411580450f3e0d641ae842f0862035406b80f10eee29ac53684e9139603ce8ee826919ea0e6a078ca6f1366007c07184d316c6182414986a112f21f942e4903b040613f2067c0b50c3202dc3cf808300ca0cbc11080ce811b02a430c879f01060234064822b029a033e71c80a4811b01946bb832f0442035405281390be500fe05a80b701061f4c05d805502520264024803f0192057493780a4807f0cbc01f405b9256016c0df405d9256023402e40678c42180468c8d2d12b1017e08b863912561b4495d860129ee364a017c92b0da218846918601005e4bb40d984f72a0a03c40b2402f8da218847768e650c01003e44d80ab00ce03cc0608097016e03b402a800f00be02a401780c9019e0264089811d028e3dbc72385ed02aa134c55294511e7d033e02a8067113602dc00780ed012e02ac079805f015200bc3cf876f04b2042405d944d251900be439802f0131017e05b80e30e8a1f0c29284cd016a410c08480db00be13ca017c7a1015603b4017899500b21b0405d402f8f4203cc060809715122a046a98d0f193234241a9819301f2411c17b8acf115a1a840aa86010176134c30f8186801f226c05b806700aa00bc00787970f3e1e8405480990a4a06b40f88130801f226c01780c90156019c0798097016e03b402a800f0212036c9468af909e62a9404c87ff1b5609644d3812a801f00bc44d80ab00ce03cc05b80ed00aa203c399876f1cb6044c054811d1c8e27b45528a8d001e0162017c89b0156019c07980c1012e02dc076805510e602643d095270212036c23495c1154a36ac457860b078202a409c816300b1003e22585ed0de64a3479f8d9f106220fc06787f70fea1b0c1ec83df0322003c153829d02d600bc039412b8152265405d4075816a1a9c4758aa51b5601d44574067913601540948099016e019c01c85250686014405280a9017621ec064406791360154094809900ce02ac04b80b7020e02d4353812b0192245c7248f3c8257226c0558067016a1a9c08380b700aa04a404c87a1035604ac01f88af1c62041203ac12b029a055a033c89b012e015405b812901321e8405580dd0192245c57c89ed01b62a3440787331cb602a402c8f37034501660838b01016901464a18321072a117c7b68d2d09ae133c3488c690bd2163480180850a961d9c94a8345093612640ea8074807f0c841ca8f6d09ae133c69680511cb6174424a401b92860f8402c80671a5a068c00d8c69042a1cdc8e784cf1eba3304928831b05b60a6401f85cf001e114c850403f9286420401f872483470f84033816f1a5a06a42f49003034506a626784c70eba06a20d1c3e10ece17a453b80850ba611b484b406787c2076420780d3031e17a4162806682df34b46a3816f112e1cdc80187910bd21d5c660405987c21ccc79b8059071214140d14051872a1f0c190834f00a106b615c92e08073188468c8ee900e2135c206821d128634b418d871b05b6473ca66938f0072400c53b94ff1972177c6958cc32455066e1fa858b033506ae0948321072a3db426b8d2d099e31a413c40dd86420e547b684d7090e03720d4d1cf010a4e3a0a6c3ab0c4e18ca040c9430c4234644008081252a110c3678d2b26e2139434882112655020622f83950c42346437d94d900e20204272814d29fd058e31083e10bca112c4008162834f121c84a40f9886e03e20d1c3db16a9067e194894c806b00d402c800e833308e410741979dfe41d447e418b877e58943f5415d8f86188c3aa84cd07ea062c29d85d102b9))) (q (q (ReplayFast.packedGroup 6 0xf8c1f282af0162022c0af4017803a24b4005800108820d5c509808300aa0034012817b034a3b5c696801702be112405f82af010a21c2012c3fb06461274806831b1dde027c1a680d31eb9007602a801d2c06000200ec06301da226c06080b7015601540068001007e00740648135004a02dc000803f01320324115800d0e66203c1278e5b2986058410084a916d9007600e800d113602ec03180c1071e03b405b80ab00aa019c06d810900ea149405489950c3e0ba45448a81014a3264684877311d6134c350900080eb226c055800d02ae02d44578d0b25d5019ea938054803b000402a803f1136018c06080b70156019c064801d004b036c0818e451ad900760068001003a009409840678002015403180ed11360304055800d017628c40be80a5240a2a245408c991a120614292810c80c7226c05b80ab001a02ec02a80011d9e026403180ef00a2149401c80c9015221ec05240639136003402a80011d9e024c04c80b70156018c03380c9045601e4084812300ea1adc0464079816e00047678099019208ac1fd800d06461ccc407824f1cb6530c0b0820109520d32033c0631136003402a80011d9e024c1fd80ab087645cc0288d711a5a01d48018831015a0422031c055001e0002010c7310f5a1dbc407802501b205fa001c32300061cc49ce87ad101e21142359043014e1fd43c98de318b6008200cc80f0e663bcc3b78019004a0284031813b04a215f48b040598c42346404e405780e208748b1403f84361f1406588a3291100d63108d19197e12a410e809c801f3c7c3ad9003001e17a2012c02508060c8c00c8b1900490076191801d0032458496a82cd00c60a8c0bb402b87f60cac21f802a8067015c03d400f890e1204196400d800200344a0889b00020c8c02a803f001a002c016800f006602dc1b187ad234a028c6bc88230a2e1192019c00d0106226c00780a5016a1a8c14380010646015401f8099001600b406487a104564a5c06780a8801f0004191829f00a90036006800100aa003c01a8033001e226c0558055001a03b405b80d70152016405281390c261d2c360812c80b3003c000805700a900ce032800f913602ac000832300aa00fc0068067013203b405a800f0d4e00cc05b87310f5a012c06b80a900f21eac02c882315020654684812d11dd00ce05a87a1019e01ec05480a500b238c4905400f80020c8c02a803f001a003c04a80330e621eb40258078806700041918055007e003444d80670132003c05487ab00b22a046848a891932025404480d9015603b4096810311da1ccc418803281430364191873300323bcc019865f02761fc41284035806a1cc43d695a3064603446da9161046900d63d6873106460e640ca8edd104600d407040578c5a034495d8057099e435204ac80f1a5a10140a980cd058a42a2044c195069e07ac24386e8807f0ebc10d856b259900960b58024801f03640f883230112203c399803f0032003c01980c5023e118a044c0d901121f0c0f88323012a1cd439b8eb502b60d7c05c955b01d653448b0961f06ca042a04ac7c31d9a568c8b0807302a60334162955a81130d3c766819480cb0f84a224025864600640124035889e02ca012c025006a0f64733403f80320aac848874122c2204c0d7400da8560006000837d001a00fc213804700aa086c9d495370222062405082d1033212a201fc001001a00fc044403d80ca111c1908f6d09ae34b46da84cf007a052a006c001018e003444d8092801b031c00080551136003404a40c7800203d40de8128813b188477440978336069a04ac099070e0322049c099072202ea044c89b00cf03041c6809880671fd43fb809307b20f7c69f92d08063112c4a1862107c200cca018d2b1b261782017c0d116da08740b68067013a103c0b7400f8f863b82001c3a90111000601780010006241c4268031001e090402a87310f5a065a007c05506c6017c123800e8063170402a402f8006226c00080ed0156041c01880a5005e02a43098055012a016c1a1818c812b0004040cd3d00a900be00180ed020e241c01780008063000c08380ed0002015402180e30062016a001c89b012e0254040808300020154398884d06c61eb41108003001e039c4f589a3028a014e4958196801f0d8c19a805f29aa08540fb8d2d104634ca001c84d160a1eb405280a90c26020c3988053001e422c04c8c8b1502000c0a2892b03160ee204bc0010102015442687ad1aa222aa040c89b0156025c0008055012a02a402180c701aa032407d80811136030404b800101c602940c9861301fa037c55280bb1b560964645809881c736d43d6808f19ca49f427c8b55239d02060548335013201343d587ad009636d404080731502017445740d59a7a0002063c055012a000402187ad00961cc46da807301a612042f484c7002301b400882c4812b01542e080008103342469c8acf016a02940aa8081012a0322043c7ff03a20734051892b0b0901e606c8dbb044501b68e781510172443c13b96171e6a06d4b194069875618e431940678bd217943ae84c70909018642b8a7702ee17a202fc3350f5a1cc44968363001e017a01dc3350f5a1cc493e803a80bf092c04583bd0892366a02ec60b00d207fa02dcdb524a21eb4025807301a60b1419a8731034612042f4809d0bca131c1d591cf02a2) (ReplayFast.packedGroup 6 0x1341628d7100ba017c08a86b3000601a402c91d703b203a407b85e9031e2b94263814f0de9000e000800500aa17043d680171b6a4944162805f0d6635c408a804b00e60cd4026805d024e016c3988107000e03a400480f701fe037c57285e51a421bd40c0841d00061712004c00500aa1eb400b8db524a20b14047803a800f000408a80730b82013402e915b285605348e791db0dea03dc26984330e9500160008055001603dc0048007023603942928101001e045400280e9008e21ec4058127083e004a002c001001e0454072800b01ee002402a85250202137c003811b000a250412c86f51ede049a009c03f0de9003e00481170009002e00280091256004a004c001001a001c08d80050106039409282410ce6015400480f7045a02bc5198a53241604040678001045a049407481431c990026000800d000a015404181250ce6001c120811b00160024072807b01d2153c007811500321bd4191803f1e3e049c09a900304560d2c1a4875504020fb408088cf0f4601140358a9880330034a8c9316801f00040068007023604940e480550a9e00140418673048203940058119001200b443986f5024e4c5c1f98a9b15262a745398a11135e25746cb8dd10eb22a5c296830b003a0004007854516ce04fc0bc83cf017a013a007c659078a1f92003c00101ca01540948127000e00141468115001e03dc00080690a4a03a443d8100800f0004002800f00320154094812701ca006c08a800d000208b407b8083024a19cc00f85c9000e29040808e47019e0b0c074401b872a00f200cc33d199d003e01b8005801a000400c800f00aa1acc072803f024e006c0768023000a060c092852502020674006800100aa1acc0078023000a060c092801b003200fc191805900e2100c412821d08ca05c453b85df00ed008e000801b01da006402a803f024e003c35980e50e66203c72d81010f46008c07b86b709be0094013883126fd009e00080f70e66203c72d960f057a475ca2f8473043210743a5402580021acc35b8733101e396c08080ed024a009c90588311f41008e00080e50032015401f8127101e006c08d800f0d6600cc0cf8115049e04d4a618035028e049200dc00d0002006402a803f024e003c35980e52856006c08c80050306049429280390202012407b401b8002003c02a86b301ca1ccc4078e5b0036000400c8055007e049ca1580e90e66203c72d8101008a03943d1800f0d6600e40cf8125020e0454353822b070a008c418846311d600ac552871b138a466a011c3230fea02b485f867d09123db40b3401980021bd402a86b301ca00c400c811b01da11a45528e471c860094014802301ed009600086b3084a00ba011c0010236003c02a86b30ede049c0fa80250c4201044008462803300340008031001e015435980e502520064011812701ee04640c181250a4a01a40808049843201ba018c0010dea003c02a86b301ca0014399880f0ede396c09381010046046c0768425006203dc26f8acf0e962a940b482191c8e1b040fa403180021acc0028023023601543b78127101e1ccc41886f5001e009402c821d0e36473c020803102e1010602a880f00b2087438d91cf1fb61ccc03b85df069a00c616587f6804b0034000812500f61a9c9a780e88047000402a8733101e396c00786b301ca006400dc0f700360004399880f1cb604043b7812700d20144074887b0229006e000800d01ee1adc08080910249006600086f500aa06ac01c814d022a0494083802501d1003e02a800f00021acc37a801b02361094076801901ee0154072802308d22a947218029005f046400484f280530004399880f0ede396c0938b1f0201008e00680010d661bd400d811b084a0fcc00c80f700aa039441880050e66203c3b787f70fea396c093828b07b2040403087a309be12e4013806507c203a410c90391432285c4d88ca900460f32013c0d907dd006e00086b3004e001402a8129024e1bd400c80e501ba0454219822b005236cc0778525003500a6000837d070a00bc074402780aa203c3998f370712131c1ed885723a1006600086b300aa00c40148019000a046407680e5007e049c0be8041022a2a9472180271f4d00a6000803101da046c35986f5084a00a408c800904ad00a600680010d6600c408d86f5084a0fcc076805501ca1ccc407876f2a4e049c08a81f903ea08ac0148db28063000402a8129024e1acc07280dd0062053408a8125020e03a4115801f004a1bd45188119001200143f08a711c861dd4013c3dd0f4606b40804025800201540948127070a039411584670d6610cc1ac8db313d2391c002883d107e354c5528733101e436472d807d020227843d18026803b0004090400d8186000602a889b003a003400085c1007e02a43d58098803b01540068001113602dc3d0803f0131005e069812e801b0154000832319ca226c000801d00ae00b40648017016e0154006803f0132009409a822b22c2100c267882318d201240528149120e018a024c0550002005c02b803f004a4584267889b016e007401680c9013208ac00680490176185c06f887b0be602a426987c32b35018e00680bb00aa0004af58059012e021409b820116d9015e005801c804b000402a801d005a003409a805701060c8c0b9817101a60854012840100fe02c2012c0830646)) (q (ReplayFast.packedGroup 3 0x170408080170d6603b435b8007022a334c5528471002a49ac074400980aa00143d6804b0016475c02c80031b6a01cc00b85c10e62020c0328007001217a4263806d22be026c09a400b800a01543d685c10016020c4268b0509a6003c0878001001a049407b822d02d20b042f7400f801a000400280550006046c120800b0106021c69e8115024a19cc12c803f01d2006437a400b80020034001812502361acc0038115001646cc35381748017001402a8db50f5a012c03980170b821cc424085e9098e0044004c003000a01540108042800f020400240038002001402a8db50f5a012c03980170b820cd402d9251024e) (ReplayFast.packedGroup 1 0x1402a87310f5a002c000884d00a500060008055000a1eb4025800b00b203dc00480030236)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453518 : (runProg 6 (evenMask 217) (s2453518,get4 s2453518 0) p2453518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1600 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h90 h105 h106 h120 h123 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2453518 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,Z3616,Z845,Z845⟩,⟨Z1511,Z4123,Z1511,Z1511⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u71 Z302 71),(R u120 Z2900 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,Z3858,Z999,Z999⟩,Z1615,Z2357⟩,⟨⟨Z522,(R (R Z3260 u123 123) u125 125),Z522,Z522⟩,⟨(R u71 Z1155 71),Z3944,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1795,Z2458⟩,⟨⟨(R u70 Z668 70),Z3417,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1381,Z4022,Z1381,Z1381⟩,(R u70 Z1944 70),Z2624⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2790 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3660,Z898,Z898⟩,⟨Z1536,Z4141,Z1536,Z1536⟩,(R u106 Z2250 106)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3052,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,Z3881,Z1037,Z1037⟩,Z1639,Z2382⟩,⟨⟨Z556,Z3293,Z556,Z556⟩,⟨(R u121 (R u90 Z1246 90) 121),Z3964,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1828,Z2478⟩,⟨⟨(R u7 Z704 7),Z3458,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1408,Z4041,Z1408,Z1408⟩,(R u7 Z1977 7),Z2656⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2829 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z933,Z3737,Z933,Z933⟩,⟨Z1564,Z4161,Z1564,Z1564⟩,Z2266⟩,⟨⟨(R (R Z447 u26 26) u42 42),(R Z3104 u122 122),(R (R Z447 u26 26) u42 42),(R (R Z447 u26 26) u42 42)⟩,⟨(R u6 Z1074 6),Z3905,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1722,Z2401⟩,⟨⟨Z596,Z3309,Z596,Z596⟩,⟨(R u90 Z1307 90),Z3982,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1863,(R u121 Z2532 121)⟩,⟨⟨Z749,Z3508,Z749,Z749⟩,⟨Z1431,Z4075,Z1431,Z1431⟩,Z2022,(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2849,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z970,Z3782,Z970,Z970⟩,Z1584,Z2311⟩,⟨⟨Z487,(R Z3210 u122 122),Z487,Z487⟩,⟨(R u7 Z1116 7),Z3925,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,Z2424⟩,⟨⟨(R Z630 u69 69),Z3372,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1348 u25 25) u59 59),Z4002,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R Z1901 u69 69),(R Z2588 u122 122)⟩,⟨⟨Z789,Z3550,Z789,Z789⟩,⟨Z1471,Z4094,Z1471,Z1471⟩,(R (R u106 (R Z2164 u105 105) 106) u122 122),(R (R Z2721 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2762,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z870 u26 26),Z3625,(R Z870 u26 26),(R Z870 u26 26)⟩,⟨Z1516,Z4127,Z1516,Z1516⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 Z310 71),(R u120 Z2905 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z3862,Z1003,Z1003⟩,Z1620,(R u106 Z2361 106)⟩,⟨⟨Z527,Z3265,Z527,Z527⟩,⟨Z1168,Z3950,Z1168,Z1168⟩,Z1799,Z2462⟩,⟨⟨(R u70 Z676 70),Z3427,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1385,Z4026,Z1385,Z1385⟩,(R u70 Z1950 70),Z2636⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2794 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z3689,Z905,Z905⟩,⟨Z1541,Z4146,Z1541,Z1541⟩,Z2254⟩,⟨⟨(R u1 Z373 1),(R u58 Z3066 58),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,Z3885,Z1045,Z1045⟩,(R (R Z1661 u41 41) u49 49),Z2386⟩,⟨⟨Z564,Z3297,Z564,Z564⟩,⟨(R u121 Z1255 121),Z3968,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1837,Z2484⟩,⟨⟨(R u71 Z720 71),Z3469,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u90 Z1412 90),Z4046,(R u90 Z1412 90),(R u90 Z1412 90)⟩,(R u71 Z1991 71),Z2663⟩⟩,⟨⟨⟨Z188,(R u120 Z2835 120),Z188,Z188⟩,⟨Z942,Z3749,Z942,Z942⟩,Z1569,Z2274⟩,⟨⟨(R u106 Z454 106),(R u58 Z3175 58),(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u70 Z1089 70),Z3911,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u106 Z1730 106),Z2410⟩,⟨⟨Z607,Z3318,Z607,Z607⟩,⟨(R (R u90 Z1318 90) u122 122),Z3988,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,(R Z1875 u5 5),(R u58 Z2561 58)⟩,⟨⟨Z758,Z3514,Z758,Z758⟩,⟨(R (R Z1450 u25 25) u61 61),Z4080,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2039,Z2688⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2887 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z975,Z3789,Z975,Z975⟩,Z1593,(R Z2326 u125 125)⟩,⟨⟨Z500,Z3231,Z500,Z500⟩,⟨(R u7 Z1127 7),Z3929,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1770,Z2430⟩,⟨⟨(R u6 Z635 6),Z3380,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1356,Z4006,Z1356,Z1356⟩,Z1905,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z804 1),Z3577,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1479 u125 125),Z4099,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2781 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z876 90),Z3645,(R u90 Z876 90),(R u90 Z876 90)⟩,⟨(R u90 Z1520 90),Z4132,(R u90 Z1520 90),(R u90 Z1520 90)⟩,Z2230⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u120 Z2909 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,Z3868,Z1019,Z1019⟩,Z1624,(R u106 Z2366 106)⟩,⟨⟨Z537,Z3271,Z537,Z537⟩,⟨(R u120 Z1193 120),Z3954,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1806,Z2466⟩,⟨⟨Z686,Z3434,Z686,Z686⟩,⟨Z1395,Z4031,Z1395,Z1395⟩,(R u7 Z1962 7),(R Z2644 u123 123)⟩⟩,⟨⟨⟨Z88,Z2806,Z88,Z88⟩,⟨Z916,Z3716,Z916,Z916⟩,⟨Z1546,Z4151,Z1546,Z1546⟩,Z2258⟩,⟨⟨(R u65 Z399 65),Z3095,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1055 u69 69),Z3897,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1679 65),Z2390⟩,⟨⟨Z576,(R u120 Z3301 120),Z576,Z576⟩,⟨(R u121 Z1261 121),Z3974,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1846,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z727 71),Z3479,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u90 Z1416 90),Z4065,(R u90 Z1416 90),(R u90 Z1416 90)⟩,(R u71 Z1999 71),Z2676⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2839 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z949,Z3758,Z949,Z949⟩,Z1573,Z2291⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3198,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨(R u70 Z1097 70),Z3915,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1742,Z2414⟩,⟨⟨Z613,Z3322,Z613,Z613⟩,⟨Z1322,Z3992,Z1322,Z1322⟩,Z1883,Z2571⟩,⟨⟨Z771,Z3522,Z771,Z771⟩,⟨(R (R Z1454 u25 25) u61 61),Z4084,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R u120 Z2049 120),(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2892 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z979,Z3805,Z979,Z979⟩,Z1607,Z2331⟩,⟨⟨Z506,(R Z3236 u59 59),Z506,Z506⟩,⟨(R u71 Z1139 71),Z3935,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1777,Z2434⟩,⟨⟨(R u6 Z647 6),Z3386,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1369,Z4012,Z1369,Z1369⟩,(R u6 Z1918 6),Z2613⟩,⟨⟨(R u65 Z826 65),Z3589,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1484,Z4104,Z1484,Z1484⟩,(R (R Z2193 u41 41) u59 59),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2785,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3653,Z884,Z884⟩,⟨(R u90 Z1526 90),Z4137,(R u90 Z1526 90),(R u90 Z1526 90)⟩,Z2240⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1031,Z3876,Z1031,Z1031⟩,Z1635,Z2371⟩,⟨⟨Z551,Z3280,Z551,Z551⟩,⟨(R u120 Z1202 120),Z3960,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1824,Z2472⟩,⟨⟨(R u7 Z695 7),Z3441,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u90 Z1404 90),Z4036,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u7 Z1971 7),Z2649⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2820,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,Z3722,Z926,Z926⟩,⟨Z1553,Z4156,Z1553,Z1553⟩,(R u106 Z2262 106)⟩,⟨⟨(R Z417 u105 105),(R (R Z3099 u122 122) u123 123),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1067 6),Z3901,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1693,Z2395⟩,⟨⟨Z580,(R u120 Z3305 120),Z580,Z580⟩,⟨(R u90 Z1300 90),Z3978,(R u90 Z1300 90),(R u90 Z1300 90)⟩,Z1850,(R u121 Z2525 121)⟩,⟨⟨Z735,Z3500,Z735,Z735⟩,⟨Z1420,Z4070,Z1420,Z1420⟩,(R u71 Z2004 71),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2844,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z958,Z3763,Z958,Z958⟩,Z1579,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z478,(R (R Z3205 u122 122) u125 125),Z478,Z478⟩,⟨(R u70 Z1103 70),Z3921,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,Z2419⟩,⟨⟨Z622,Z3335,Z622,Z622⟩,⟨(R (R Z1344 u25 25) u59 59),Z3998,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1890,Z2579⟩,⟨⟨Z781,Z3543,Z781,Z781⟩,⟨Z1462,Z4089,Z1462,Z1462⟩,(R u106 Z2154 106),Z2703⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u120 Z2896 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z3823,Z984,Z984⟩,Z1611,Z2345⟩,⟨⟨Z513,Z3247,Z513,Z513⟩,⟨(R u71 Z1148 71),Z3940,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1784,Z2445⟩,⟨⟨Z656,Z3405,Z656,Z656⟩,⟨(R Z1373 u123 123),Z4017,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1935 70),(R Z2619 u59 59)⟩,⟨⟨(R u65 Z834 65),Z3602,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1506 u26 26),Z4108,(R Z1506 u26 26),(R Z1506 u26 26)⟩,Z2201,(R Z2750 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2759,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z846,Z3618,Z846,Z846⟩,⟨(R u90 Z1512 90),Z4124,(R u90 Z1512 90),(R u90 Z1512 90)⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u71 Z303 71),(R u120 Z2902 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z3859,Z1000,Z1000⟩,Z1616,Z2358⟩,⟨⟨Z524,(R Z3262 u123 123),Z524,Z524⟩,⟨(R u71 Z1156 71),Z3945,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1796,Z2459⟩,⟨⟨(R u70 Z670 70),Z3422,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1382,Z4023,Z1382,Z1382⟩,(R u70 Z1946 70),Z2626⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2791 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z900,Z3663,Z900,Z900⟩,⟨Z1537,Z4142,Z1537,Z1537⟩,(R u106 Z2251 106)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u58 Z3063 58),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z3882,Z1039,Z1039⟩,Z1640,Z2383⟩,⟨⟨Z557,Z3294,Z557,Z557⟩,⟨(R u121 (R u90 Z1249 90) 121),Z3965,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1829,Z2479⟩,⟨⟨Z709,Z3460,Z709,Z709⟩,⟨Z1409,Z4042,Z1409,Z1409⟩,(R u7 Z1978 7),Z2657⟩⟩,⟨⟨⟨Z141,(R Z2830 u56 56),Z141,Z141⟩,⟨Z935,Z3739,Z935,Z935⟩,⟨Z1565,Z4165,Z1565,Z1565⟩,Z2267⟩,⟨⟨Z448,Z3158,Z448,Z448⟩,⟨(R u6 Z1077 6),Z3906,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u106 Z1724 106),Z2404⟩,⟨⟨Z599,(R u120 Z3310 120),Z599,Z599⟩,⟨(R u90 Z1309 90),Z3985,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1866,Z2537⟩,⟨⟨Z751,Z3509,Z751,Z751⟩,⟨Z1436,Z4076,Z1436,Z1436⟩,(R Z2034 u56 56),(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2850,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z972,Z3784,Z972,Z972⟩,Z1585,Z2317⟩,⟨⟨Z490,Z3211,Z490,Z490⟩,⟨(R u7 Z1118 7),Z3926,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1763,Z2425⟩,⟨⟨(R Z631 u69 69),Z3373,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1349,Z4003,Z1349,Z1349⟩,(R Z1902 u69 69),(R Z2589 u122 122)⟩,⟨⟨Z791,Z3572,Z791,Z791⟩,⟨(R Z1476 u125 125),Z4095,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u106 (R Z2165 u105 105) 106),(R (R Z2722 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2776 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3632,Z872,Z872⟩,⟨Z1517,Z4129,Z1517,Z1517⟩,Z2223⟩,⟨⟨(R u71 Z311 71),(R u120 Z2906 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z3863,Z1004,Z1004⟩,Z1621,(R u106 Z2362 106)⟩,⟨⟨Z532,Z3267,Z532,Z532⟩,⟨Z1174,Z3951,Z1174,Z1174⟩,Z1800,Z2463⟩,⟨⟨(R u70 Z677 70),Z3430,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1392,Z4027,Z1392,Z1392⟩,(R u70 Z1951 70),Z2639⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2796,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z907,Z3690,Z907,Z907⟩,⟨Z1543,Z4147,Z1543,Z1543⟩,Z2255⟩,⟨⟨(R u1 Z379 1),(R u58 Z3067 58),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1048,Z3886,Z1048,Z1048⟩,(R u65 Z1670 65),Z2387⟩,⟨⟨Z566,(R u120 Z3298 120),Z566,Z566⟩,⟨(R u121 Z1257 121),Z3969,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1839,Z2485⟩,⟨⟨(R u71 Z721 71),Z3470,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u90 Z1413 90),Z4047,(R u90 Z1413 90),(R u90 Z1413 90)⟩,(R u71 Z1993 71),Z2667⟩⟩,⟨⟨⟨Z189,(R u120 Z2836 120),Z189,Z189⟩,⟨Z945,Z3754,Z945,Z945⟩,Z1570,Z2276⟩,⟨⟨(R u106 (R u90 Z457 90) 106),(R u58 Z3176 58),(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨(R u70 Z1091 70),Z3912,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1731,Z2411⟩,⟨⟨Z609,Z3319,Z609,Z609⟩,⟨(R (R u90 Z1319 90) u122 122),Z3989,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,Z1879,(R Z2564 u49 49)⟩,⟨⟨Z760,Z3515,Z760,Z760⟩,⟨(R (R Z1451 u25 25) u61 61),Z4081,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R u120 Z2040 120),Z2689⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2888 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z976,Z3791,Z976,Z976⟩,Z1595,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z501,(R (R Z3232 u59 59) u61 61),Z501,Z501⟩,⟨(R u7 Z1129 7),Z3930,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1772,Z2431⟩,⟨⟨(R u6 Z638 6),Z3382,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1359,Z4009,Z1359,Z1359⟩,(R u6 Z1909 6),Z2594⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3578,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R Z1480 u125 125),Z4100,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R u106 Z2169 106) u122 122),Z2733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2782 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3647,Z878,Z878⟩,⟨Z1522,Z4133,Z1522,Z1522⟩,Z2231⟩,⟨⟨Z315,(R u120 Z2910 120),Z315,Z315⟩,⟨Z1022,Z3873,Z1022,Z1022⟩,Z1626,(R u106 Z2367 106)⟩,⟨⟨Z548,Z3274,Z548,Z548⟩,⟨(R u120 Z1196 120),Z3955,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1820,Z2467⟩,⟨⟨(R u7 Z688 7),Z3436,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1399 u26 26),Z4033,(R Z1399 u26 26),(R Z1399 u26 26)⟩,(R u7 Z1965 7),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2817,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,Z3718,Z919,Z919⟩,⟨Z1547,Z4152,Z1547,Z1547⟩,Z2259⟩,⟨⟨(R u65 Z405 65),Z3096,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),Z3898,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1682 65),Z2392⟩,⟨⟨Z577,Z3302,Z577,Z577⟩,⟨(R u90 Z1296 90),Z3975,(R u90 Z1296 90),(R u90 Z1296 90)⟩,Z1847,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z729 71),Z3483,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u90 Z1417 90),Z4067,(R u90 Z1417 90),(R u90 Z1417 90)⟩,(R u71 Z2000 71),Z2677⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2840 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z950,Z3759,Z950,Z950⟩,Z1575,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3199,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨(R u70 Z1099 70),Z3916,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,Z2415⟩,⟨⟨Z616,Z3324,Z616,Z616⟩,⟨Z1328,Z3995,Z1328,Z1328⟩,Z1884,Z2573⟩,⟨⟨Z772,Z3524,Z772,Z772⟩,⟨Z1456,Z4085,Z1456,Z1456⟩,(R u120 Z2051 120),Z2693⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z2893 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z980,Z3806,Z980,Z980⟩,Z1608,Z2332⟩,⟨⟨Z507,(R (R Z3237 u59 59) u61 61),Z507,Z507⟩,⟨(R u71 Z1142 71),Z3936,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1778,Z2435⟩,⟨⟨(R u6 Z650 6),Z3388,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1370 u123 123),Z4013,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1920 6),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u65 Z828 65),Z3591,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1485,Z4105,Z1485,Z1485⟩,(R (R Z2194 u41 41) u59 59),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 Z886 90),Z3654,(R u90 Z886 90),(R u90 Z886 90)⟩,⟨Z1531,Z4138,Z1531,Z1531⟩,Z2241⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u58 (R u57 Z2947 57) 58),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,Z3877,Z1032,Z1032⟩,Z1636,(R u106 Z2372 106)⟩,⟨⟨Z552,Z3283,Z552,Z552⟩,⟨(R u120 Z1204 120),Z3961,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1825,Z2473⟩,⟨⟨(R u7 Z697 7),Z3443,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u90 Z1405 90),Z4038,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u7 Z1973 7),Z2650⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2821,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z3724,Z928,Z928⟩,⟨Z1561,Z4157,Z1561,Z1561⟩,(R u106 Z2263 106)⟩,⟨⟨Z421,(R (R Z3100 u122 122) u123 123),Z421,Z421⟩,⟨(R u6 Z1069 6),Z3902,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1696,Z2396⟩,⟨⟨Z583,Z3306,Z583,Z583⟩,⟨(R u90 Z1301 90),Z3979,(R u90 Z1301 90),(R u90 Z1301 90)⟩,Z1851,(R u121 Z2528 121)⟩,⟨⟨Z739,Z3501,Z739,Z739⟩,⟨Z1421,Z4071,Z1421,Z1421⟩,Z2005,Z2681⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2845,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z959,Z3764,Z959,Z959⟩,Z1581,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z480,(R (R Z3206 u122 122) u125 125),Z480,Z480⟩,⟨Z1105,Z3922,Z1105,Z1105⟩,Z1751,Z2420⟩,⟨⟨Z625,Z3337,Z625,Z625⟩,⟨(R (R Z1345 u25 25) u59 59),Z3999,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1892,Z2580⟩,⟨⟨Z784,Z3545,Z784,Z784⟩,⟨Z1465,Z4090,Z1465,Z1465⟩,(R u106 Z2156 106),Z2704⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u120 Z2897 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z986,Z3824,Z986,Z986⟩,Z1612,(R Z2354 u42 42)⟩,⟨⟨Z516,Z3257,Z516,Z516⟩,⟨(R u71 Z1150 71),Z3941,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1786,Z2451⟩,⟨⟨(R u70 Z661 70),Z3412,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1374 u123 123),Z4018,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1938 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u65 Z835 65),Z3613,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R u90 Z1508 90),Z4110,(R u90 Z1508 90),(R u90 Z1508 90)⟩,Z2203,(R Z2751 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2760,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z849,Z3619,Z849,Z849⟩,⟨(R u90 Z1513 90),Z4125,(R u90 Z1513 90),(R u90 Z1513 90)⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 Z308 71),(R u120 Z2903 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z3860,Z1001,Z1001⟩,Z1617,Z2359⟩,⟨⟨Z525,(R (R Z3263 u123 123) u125 125),Z525,Z525⟩,⟨Z1158,Z3946,Z1158,Z1158⟩,Z1797,Z2460⟩,⟨⟨(R u70 Z673 70),Z3424,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1383,Z4024,Z1383,Z1383⟩,(R u70 Z1947 70),Z2630⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2792 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z3670,Z902,Z902⟩,⟨Z1538,Z4144,Z1538,Z1538⟩,(R u106 Z2252 106)⟩,⟨⟨Z368,(R u58 Z3064 58),Z368,Z368⟩,⟨Z1041,Z3883,Z1041,Z1041⟩,(R u1 Z1647 1),Z2384⟩,⟨⟨Z561,(R u120 Z3295 120),Z561,Z561⟩,⟨(R u121 (R u90 Z1251 90) 121),Z3966,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1833,Z2482⟩,⟨⟨(R u71 Z714 71),Z3463,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1410,Z4043,Z1410,Z1410⟩,Z1979,Z2661⟩⟩,⟨⟨⟨Z161,(R u120 Z2833 120),Z161,Z161⟩,⟨Z937,Z3741,Z937,Z937⟩,⟨Z1566,Z4166,Z1566,Z1566⟩,Z2268⟩,⟨⟨(R u90 Z450 90),(R u58 Z3169 58),(R u90 Z450 90),(R u90 Z450 90)⟩,⟨Z1079,Z3909,Z1079,Z1079⟩,Z1725,Z2408⟩,⟨⟨(R Z601 u5 5),Z3313,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u90 Z1312 90),Z3986,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1869,Z2541⟩,⟨⟨Z752,Z3510,Z752,Z752⟩,⟨Z1442,Z4077,Z1442,Z1442⟩,(R Z2035 u56 56),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2858,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z973,Z3786,Z973,Z973⟩,Z1586,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z493,Z3219,Z493,Z493⟩,⟨(R u7 Z1120 7),Z3927,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1768,Z2427⟩,⟨⟨(R Z632 u69 69),Z3375,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1353,Z4004,Z1353,Z1353⟩,(R Z1903 u69 69),(R Z2591 u122 122)⟩,⟨⟨Z792,Z3574,Z792,Z792⟩,⟨(R Z1477 u125 125),Z4096,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R (R u106 (R Z2166 u105 105) 106) u122 122),(R (R Z2725 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2779 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z873 90),Z3635,(R u90 Z873 90),(R u90 Z873 90)⟩,⟨(R u90 Z1518 90),Z4130,(R u90 Z1518 90),(R u90 Z1518 90)⟩,Z2228⟩,⟨⟨(R u71 Z312 71),(R u120 Z2907 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1009,Z3864,Z1009,Z1009⟩,Z1622,Z2363⟩,⟨⟨Z533,Z3268,Z533,Z533⟩,⟨(R Z1186 u56 56),Z3952,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1804,Z2464⟩,⟨⟨(R u70 Z679 70),Z3432,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1393,Z4029,Z1393,Z1393⟩,Z1952,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2797,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z909,Z3691,Z909,Z909⟩,⟨Z1544,Z4148,Z1544,Z1544⟩,Z2256⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u58 Z3068 58),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R Z1051 u69 69),Z3895,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1673 65),Z2388⟩,⟨⟨Z574,(R u120 Z3299 120),Z574,Z574⟩,⟨(R u121 Z1258 121),Z3970,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1841,Z2486⟩,⟨⟨(R u71 Z723 71),Z3472,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u90 Z1414 90),Z4063,(R u90 Z1414 90),(R u90 Z1414 90)⟩,(R u71 Z1994 71),(R u120 Z2674 120)⟩⟩,⟨⟨⟨Z190,(R u120 Z2837 120),Z190,Z190⟩,⟨Z947,Z3756,Z947,Z947⟩,Z1571,Z2278⟩,⟨⟨(R u90 Z459 90),(R u58 Z3177 58),(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u70 Z1093 70),Z3913,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u106 Z1733 106),Z2412⟩,⟨⟨Z610,Z3320,Z610,Z610⟩,⟨(R (R u90 Z1320 90) u122 122),Z3990,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,Z1880,Z2568⟩,⟨⟨Z761,Z3517,Z761,Z761⟩,⟨(R Z1452 u61 61),Z4082,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u120 Z2043 120),(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2890 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z977,Z3792,Z977,Z977⟩,Z1600,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z503,(R (R Z3233 u59 59) u61 61),Z503,Z503⟩,⟨(R u7 Z1130 7),Z3933,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1774,Z2432⟩,⟨⟨(R u6 Z641 6),Z3384,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1360,Z4010,Z1360,Z1360⟩,(R u6 Z1912 6),Z2600⟩,⟨⟨(R u65 Z821 65),Z3579,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1481,Z4101,Z1481,Z1481⟩,Z2170,Z2738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2783 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z880 90),Z3651,(R u90 Z880 90),(R u90 Z880 90)⟩,⟨Z1523,Z4134,Z1523,Z1523⟩,Z2232⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u120 Z2911 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),Z3874,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1628,(R u106 Z2368 106)⟩,⟨⟨Z549,Z3276,Z549,Z549⟩,⟨(R u120 Z1198 120),Z3956,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1821,Z2468⟩,⟨⟨(R u7 Z691 7),Z3437,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u90 Z1402 90),Z4034,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u7 Z1967 7),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2818,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z3719,Z921,Z921⟩,⟨Z1549,Z4153,Z1549,Z1549⟩,(R u106 Z2260 106)⟩,⟨⟨(R u65 Z408 65),Z3097,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z3899,Z1057,Z1057⟩,(R u65 Z1685 65),Z2393⟩,⟨⟨Z578,Z3303,Z578,Z578⟩,⟨(R u90 Z1297 90),Z3976,(R u90 Z1297 90),(R u90 Z1297 90)⟩,Z1848,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z730 71),Z3489,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1418,Z4068,Z1418,Z1418⟩,(R u71 Z2002 71),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u120 Z2841 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z951,Z3760,Z951,Z951⟩,Z1576,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z474,Z3200,Z474,Z474⟩,⟨(R u70 Z1100 70),Z3919,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1747,Z2416⟩,⟨⟨Z618,Z3328,Z618,Z618⟩,⟨Z1330,Z3996,Z1330,Z1330⟩,Z1886,Z2574⟩,⟨⟨Z775,Z3531,Z775,Z775⟩,⟨Z1457,Z4087,Z1457,Z1457⟩,(R u120 Z2054 120),Z2697⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 Z2894 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z981,Z3816,Z981,Z981⟩,Z1609,Z2333⟩,⟨⟨Z510,Z3245,Z510,Z510⟩,⟨(R u71 Z1144 71),Z3937,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1780,Z2439⟩,⟨⟨(R u6 Z651 6),Z3390,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1371 u123 123),Z4014,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u6 Z1921 6),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u65 Z830 65),Z3593,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1490,Z4106,Z1490,Z1490⟩,(R Z2195 u59 59),(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u90 Z889 90),Z3656,(R u90 Z889 90),(R u90 Z889 90)⟩,⟨Z1534,Z4139,Z1534,Z1534⟩,Z2242⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u58 (R u57 Z2948 57) 58),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z3879,Z1034,Z1034⟩,Z1637,(R u106 Z2374 106)⟩,⟨⟨Z553,Z3291,Z553,Z553⟩,⟨(R u120 Z1207 120),Z3962,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1826,Z2475⟩,⟨⟨(R u7 Z700 7),Z3445,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1406,Z4039,Z1406,Z1406⟩,(R u7 Z1974 7),Z2651⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z929,Z3733,Z929,Z929⟩,⟨Z1562,Z4159,Z1562,Z1562⟩,(R u106 Z2264 106)⟩,⟨⟨Z422,(R (R Z3101 u122 122) u123 123),Z422,Z422⟩,⟨(R u6 Z1071 6),Z3903,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1718 u42 42),Z2398⟩,⟨⟨Z584,(R u120 Z3307 120),Z584,Z584⟩,⟨(R u90 Z1303 90),Z3980,(R u90 Z1303 90),(R u90 Z1303 90)⟩,Z1852,(R u121 Z2529 121)⟩,⟨⟨Z745,Z3503,Z745,Z745⟩,⟨Z1426,Z4072,Z1426,Z1426⟩,Z2011,Z2682⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2846,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z960,Z3776,Z960,Z960⟩,Z1582,Z2304⟩,⟨⟨Z481,(R (R Z3207 u122 122) u125 125),Z481,Z481⟩,⟨Z1110,Z3923,Z1110,Z1110⟩,Z1752,Z2421⟩,⟨⟨(R Z627 u69 69),Z3339,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4000,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1895,Z2583⟩,⟨⟨Z786,Z3546,Z786,Z786⟩,⟨Z1466,Z4092,Z1466,Z1466⟩,(R u106 Z2158 106),Z2710⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 Z2898 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z993,Z3830,Z993,Z993⟩,Z1613,(R Z2355 u42 42)⟩,⟨⟨Z519,(R (R Z3258 u123 123) u125 125),Z519,Z519⟩,⟨(R u71 Z1152 71),Z3942,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1789,Z2455⟩,⟨⟨(R u70 Z664 70),Z3413,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1375,Z4019,Z1375,Z1375⟩,(R u70 Z1940 70),Z2621⟩,⟨⟨(R u65 Z837 65),Z3614,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1509,Z4111,Z1509,Z1509⟩,Z2205,(R Z2752 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2761,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z858,Z3620,Z858,Z858⟩,⟨(R u90 Z1514 90),Z4126,(R u90 Z1514 90),(R u90 Z1514 90)⟩,(R Z2221 u123 123)⟩,⟨⟨(R u71 Z309 71),(R u120 Z2904 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z3861,Z1002,Z1002⟩,Z1618,(R u106 Z2360 106)⟩,⟨⟨Z526,Z3264,Z526,Z526⟩,⟨Z1163,Z3949,Z1163,Z1163⟩,Z1798,Z2461⟩,⟨⟨(R u70 Z674 70),Z3425,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1384,Z4025,Z1384,Z1384⟩,(R u70 Z1949 70),Z2633⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2793 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z903,Z3680,Z903,Z903⟩,⟨Z1539,Z4145,Z1539,Z1539⟩,(R u106 Z2253 106)⟩,⟨⟨(R u1 Z370 1),(R u58 Z3065 58),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z3884,Z1043,Z1043⟩,(R u1 Z1653 1),Z2385⟩,⟨⟨Z563,Z3296,Z563,Z563⟩,⟨(R u121 (R u90 Z1252 90) 121),Z3967,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1836,Z2483⟩,⟨⟨(R u71 Z717 71),Z3467,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1411,Z4045,Z1411,Z1411⟩,(R u71 Z1988 71),Z2662⟩⟩,⟨⟨⟨Z187,(R u120 Z2834 120),Z187,Z187⟩,⟨Z939,Z3742,Z939,Z939⟩,⟨Z1567,Z4167,Z1567,Z1567⟩,Z2269⟩,⟨⟨(R u106 Z451 106),(R u58 Z3171 58),(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u70 Z1086 70),Z3910,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u106 Z1727 106),Z2409⟩,⟨⟨(R Z602 u5 5),Z3317,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R u90 Z1317 90) u122 122),Z3987,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,(R Z1874 u5 5),(R u58 Z2552 58)⟩,⟨⟨Z755,Z3512,Z755,Z755⟩,⟨(R Z1449 u25 25),Z4078,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2038,Z2687⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2886 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z974,Z3787,Z974,Z974⟩,Z1587,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z495,Z3221,Z495,Z495⟩,⟨(R u7 Z1122 7),Z3928,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1769,Z2429⟩,⟨⟨Z633,Z3376,Z633,Z633⟩,⟨Z1354,Z4005,Z1354,Z1354⟩,(R Z1904 u69 69),(R Z2592 u122 122)⟩,⟨⟨(R u1 Z795 1),Z3575,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1478 u125 125),Z4097,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R u106 (R Z2167 u105 105) 106) u122 122),(R (R Z2726 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2780 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3642,Z875,Z875⟩,⟨(R u90 Z1519 90),Z4131,(R u90 Z1519 90),(R u90 Z1519 90)⟩,Z2229⟩,⟨⟨(R u71 Z313 71),(R u120 Z2908 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1013,Z3866,Z1013,Z1013⟩,Z1623,Z2365⟩,⟨⟨Z534,Z3270,Z534,Z534⟩,⟨(R Z1187 u56 56),Z3953,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1805,Z2465⟩,⟨⟨Z682,Z3433,Z682,Z682⟩,⟨Z1394,Z4030,Z1394,Z1394⟩,Z1958,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2804,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z913,Z3696,Z913,Z913⟩,⟨Z1545,Z4150,Z1545,Z1545⟩,Z2257⟩,⟨⟨(R u65 Z396 65),(R Z3077 u59 59),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z3896,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1676 65),Z2389⟩,⟨⟨Z575,Z3300,Z575,Z575⟩,⟨(R u121 Z1260 121),Z3973,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1842,Z2487⟩,⟨⟨(R u71 Z726 71),Z3477,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u90 Z1415 90),Z4064,(R u90 Z1415 90),(R u90 Z1415 90)⟩,(R u71 Z1997 71),Z2675⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2838 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z948,Z3757,Z948,Z948⟩,Z1572,Z2285⟩,⟨⟨(R u106 Z460 106),(R Z3182 u61 61),(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u70 Z1095 70),Z3914,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u106 Z1736 106),Z2413⟩,⟨⟨Z612,Z3321,Z612,Z612⟩,⟨(R (R u90 Z1321 90) u122 122),Z3991,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,Z1881,Z2570⟩,⟨⟨Z763,Z3519,Z763,Z763⟩,⟨(R (R Z1453 u25 25) u61 61),Z4083,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R u120 Z2045 120),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2891 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z978,Z3803,Z978,Z978⟩,Z1601,Z2329⟩,⟨⟨Z504,(R (R Z3234 u59 59) u61 61),Z504,Z504⟩,⟨Z1132,Z3934,Z1132,Z1132⟩,Z1775,Z2433⟩,⟨⟨(R u6 Z642 6),Z3385,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1365,Z4011,Z1365,Z1365⟩,(R u6 Z1915 6),Z2601⟩,⟨⟨(R u65 Z824 65),Z3581,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1483,Z4103,Z1483,Z1483⟩,(R (R Z2191 u41 41) u59 59),Z2739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z882 90),Z3652,(R u90 Z882 90),(R u90 Z882 90)⟩,⟨(R u90 Z1525 90),Z4135,(R u90 Z1525 90),(R u90 Z1525 90)⟩,Z2233⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z2943 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),Z3875,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,Z2369⟩,⟨⟨Z550,Z3277,Z550,Z550⟩,⟨Z1200,Z3959,Z1200,Z1200⟩,Z1823,Z2470⟩,⟨⟨(R u7 Z694 7),Z3439,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u90 Z1403 90),Z4035,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u7 Z1968 7),Z2647⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2819,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z924,Z3721,Z924,Z924⟩,⟨Z1550,Z4155,Z1550,Z1550⟩,(R u106 Z2261 106)⟩,⟨⟨(R u65 Z411 65),Z3098,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1060 6),Z3900,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1687 u105 105),Z2394⟩,⟨⟨Z579,(R u120 Z3304 120),Z579,Z579⟩,⟨(R u90 Z1298 90),Z3977,(R u90 Z1298 90),(R u90 Z1298 90)⟩,Z1849,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z732 71),Z3498,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1419,Z4069,Z1419,Z1419⟩,(R u71 Z2003 71),(R u120 Z2679 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2843,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z957,Z3762,Z957,Z957⟩,Z1578,(R Z2300 u61 61)⟩,⟨⟨Z477,Z3204,Z477,Z477⟩,⟨(R u70 Z1102 70),Z3920,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1748,Z2418⟩,⟨⟨Z619,Z3333,Z619,Z619⟩,⟨Z1339,Z3997,Z1339,Z1339⟩,Z1889,Z2577⟩,⟨⟨Z777,Z3539,Z777,Z777⟩,⟨Z1460,Z4088,Z1460,Z1460⟩,Z2059,Z2700⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z2895 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z982,Z3817,Z982,Z982⟩,Z1610,Z2343⟩,⟨⟨Z512,Z3246,Z512,Z512⟩,⟨(R u71 Z1146 71),Z3938,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1783,Z2444⟩,⟨⟨(R u6 Z653 6),Z3403,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1372 u123 123),Z4015,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u6 Z1925 6),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u65 Z832 65),Z3596,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1496,Z4107,Z1496,Z1496⟩,(R (R Z2196 u41 41) u59 59),(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2788,Z35,Z35⟩,⟨Z894,Z3658,Z894,Z894⟩,⟨Z1535,Z4140,Z1535,Z1535⟩,Z2243⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u58 (R u57 Z2951 57) 58),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z3880,Z1035,Z1035⟩,Z1638,Z2379⟩,⟨⟨Z554,(R u120 Z3292 120),Z554,Z554⟩,⟨Z1210,Z3963,Z1210,Z1210⟩,Z1827,Z2477⟩,⟨⟨(R u7 Z703 7),Z3446,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1407,Z4040,Z1407,Z1407⟩,(R u7 Z1976 7),Z2655⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2824,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z931,Z3735,Z931,Z931⟩,⟨Z1563,Z4160,Z1563,Z1563⟩,(R u106 Z2265 106)⟩,⟨⟨(R (R Z446 u26 26) u42 42),(R (R Z3102 u122 122) u123 123),(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R u6 Z1073 6),Z3904,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u106 Z1721 106),Z2399⟩,⟨⟨Z590,(R u120 Z3308 120),Z590,Z590⟩,⟨(R u90 Z1306 90),Z3981,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1860,(R u121 Z2531 121)⟩,⟨⟨Z746,Z3505,Z746,Z746⟩,⟨Z1428,Z4074,Z1428,Z1428⟩,Z2016,Z2683⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2847,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z961,Z3778,Z961,Z961⟩,Z1583,Z2306⟩,⟨⟨Z484,(R (R Z3209 u122 122) u125 125),Z484,Z484⟩,⟨(R u7 Z1113 7),Z3924,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1754,Z2422⟩,⟨⟨(R Z628 u69 69),Z3341,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1347 u59 59),Z4001,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z1900 u69 69),Z2586⟩,⟨⟨Z787,Z3548,Z787,Z787⟩,⟨Z1468,Z4093,Z1468,Z1468⟩,(R u106 Z2161 106),Z2716⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u120 Z2899 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z3854,Z998,Z998⟩,Z1614,(R u106 Z2356 106)⟩,⟨⟨Z521,(R (R Z3259 u123 123) u125 125),Z521,Z521⟩,⟨(R u71 Z1153 71),Z3943,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1794,Z2456⟩,⟨⟨(R u70 Z667 70),Z3415,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1380,Z4020,Z1380,Z1380⟩,(R u70 Z1941 70),Z2623⟩,⟨⟨Z840,Z3615,Z840,Z840⟩,⟨Z1510,Z4112,Z1510,Z1510⟩,Z2214,Z2753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2453518 ok2453518)
