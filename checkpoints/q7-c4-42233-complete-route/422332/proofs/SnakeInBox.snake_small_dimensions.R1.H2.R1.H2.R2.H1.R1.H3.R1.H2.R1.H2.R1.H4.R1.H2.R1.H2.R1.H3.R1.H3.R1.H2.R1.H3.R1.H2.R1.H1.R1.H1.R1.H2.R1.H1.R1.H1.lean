import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2450347 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (lf 11879702699) (lf 1513271052884099144) (lf 139104127590573)) (node (node (lf 954848893111279762) (lf 1867876) (lf 954848893111279762) (lf 954848893111279762)) (lf 136902151184537) (lf 12765570287955625000986) (lf 206716307161176)) (node (lf 6375858207) (lf 106115557105825) (lf 14832771233) (lf 17249050817)) (node (lf 95668787273890) (lf 936859236700815496) (lf 132506789388457) (lf 3522869))) (node (node (node (lf 1679517) (lf 3391869) (lf 1679517) (lf 1679517)) (lf 62126769446953) (lf 14295916739) (lf 132507192090831)) (node (node (lf 10330573015638421438472) (lf 125357748158536) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 8389140541) (lf 51133398294557) (lf 17114816731)) (node (lf 106113677910169) (lf 15235326147) (lf 15772459235) (lf 3547567)) (node (lf 128104984289445) (lf 129207314800843) (lf 13355938164705535475786) (lf 3211591))) (node (node (node (lf 5570256915) (lf 116558433779736) (lf 5570256915) (lf 5570256915)) (lf 3557187619) (lf 12544200349672429617172) (lf 62129856946225)) (node (node (lf 6107160603) (lf 136354072559706) (lf 6107160603) (lf 6107160603)) (lf 139100905971885) (lf 14832804045) (lf 1153060609606910172)) (node (lf 12013838499) (lf 117111747289283) (lf 130307497681093) (lf 3490067)) (node (lf 129204361732267) (lf 14832738507) (lf 68727060930667) (lf 3391835))) (node (node (node (lf 46731190542357) (lf 136350717116456) (lf 46731190542357) (lf 46731190542357)) (lf 103916265447589) (lf 14899789974) (lf 9445818463007429755056)) (node (node (lf 10805813403) (lf 139654620758136) (lf 10805813403) (lf 10805813403)) (lf 140200686117023) (lf 1827023) (lf 1153061708313116862)) (node (lf 99517413499043) (lf 13893181639) (lf 130857454813350) (lf 3227941)) (node (lf 15906218155) (lf 7449862223) (lf 110016382146554406048989228) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3473779) (lf 1597587) (lf 1597587)) (lf 11745452199) (lf 14027432137) (lf 9298240007368015970476)) (node (node (lf 87421443301523) (lf 2064508) (lf 87421443301523) (lf 87421443301523)) (lf 1116994424494424216) (lf 122610379350219) (lf 25233924184)) (node (lf 14966595743) (lf 9445602264933595545776) (lf 140752388325536) (lf 17248952513)) (node (lf 1333088032240467976) (lf 1044949476249731208) (lf 136905372803273) (lf 3522875))) (node (node (node (lf 647199) (lf 3539325) (lf 647199) (lf 647199)) (lf 132503030849705) (lf 1728659) (lf 16175194287)) (node (node (lf 101715631349911) (lf 138551887888456) (lf 101715631349911) (lf 101715631349911)) (lf 8389107757) (lf 68725718556701) (lf 68726792364093)) (node (lf 10805813401) (lf 46734143692867) (lf 1859779) (lf 3178765)) (node (lf 8560118009301034123428) (lf 1053962173398221003) (lf 138004750246123) (lf 3195211))) (node (node (node (lf 12013707411) (lf 131951596797976) (lf 12013707411) (lf 12013707411)) (lf 12148170915) (lf 990909030104334484) (lf 1657386792661942320)) (node (node (lf 120407060603027) (lf 131956697071716) (lf 120407060603027) (lf 120407060603027)) (lf 1135012671898681500) (lf 16980353181) (lf 1139548160517701820)) (node (lf 1351717) (lf 125908377215173) (lf 130307497435301) (lf 3162391)) (node (lf 1417261) (lf 15906513101) (lf 59930565189709) (lf 3277149))) (node (node (node (lf 10182981046451145187346) (lf 109963242962996) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 846777897163571348) (lf 66526426865689) (lf 811091)) (node (lf 10805813397) (lf 139650795946142) (lf 17114587295) (lf 17249067261)) (node (lf 125905692598437) (lf 1646665) (lf 16175145189) (lf 3424553)) (node (lf 12684992677) (lf 16040730831) (lf 132507057873069) (lf 3441003)))) (node (node (node (node (lf 145138219417609) (lf 3424633) (lf 145138219417609) (lf 145138219417609)) (lf 16040452263) (lf 1728595) (lf 69826572574827)) (node (node (lf 86871620378770) (lf 119859653066816) (lf 86871620378770) (lf 86871620378770)) (lf 1414164371881738282) (lf 8191345281055680184474) (lf 17181909176)) (node (lf 12819095703) (lf 9445602263833815416992) (lf 1859683) (lf 3195139)) (node (lf 101716168335525) (lf 58829979639883) (lf 9150666052578913616040) (lf 3440961))) (node (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (lf 132504104607917) (lf 51132995625029) (lf 16040943823)) (node (node (lf 6789122479188201341064) (lf 128657088397396) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723839311901) (lf 14832853197) (lf 1711436585126035516)) (node (lf 1335331) (lf 46734412161093) (lf 1876069) (lf 3293453)) (node (lf 8560118009301034107016) (lf 6241755211) (lf 9224444023324234498250) (lf 3342673))) (node (node (node (lf 12013756563) (lf 98967321215016) (lf 12013756563) (lf 12013756563)) (lf 29140480991253) (lf 120960574849172) (lf 132507192074449)) (node (node (lf 1286173) (lf 131957099724906) (lf 1286173) (lf 1286173)) (lf 4362592303) (lf 1826911) (lf 1720444884563640382)) (node (lf 55528357437477) (lf 1026937276696404162) (lf 1062975421309026468) (lf 3490073)) (node (lf 3288703013) (lf 8707854109071898132676) (lf 68727060930661) (lf 3318163))) (node (node (node (lf 99516339626131) (lf 131953475846196) (lf 99516339626131) (lf 99516339626131)) (lf 106115288703145) (lf 1794139) (lf 2056403)) (node (lf 14832345237) (lf 1441187619047702560) (lf 140202699612367) (lf 17249067249)) (node (lf 1026915284316102818) (lf 12101460473106039095304) (lf 16712081641) (lf 3244331)) (node (lf 1433647) (lf 14966972615) (lf 139104127639757) (lf 3309933)))) (node (node (node (node (lf 13423018121) (lf 3539321) (lf 13423018121) (lf 13423018121)) (lf 62126769446959) (lf 6107586627) (lf 69826438324303)) (node (node (lf 48930482233353) (lf 136352327729216) (lf 48930482233353) (lf 48930482233353)) (lf 1548349) (lf 9224371956382669815962) (lf 17114833147)) (node (lf 1297054836638056472) (lf 6644359235) (lf 7181459523) (lf 3416479)) (node (lf 101716168335497) (lf 12175328519692063694914) (lf 59930565173323) (lf 3195205))) (node (node (node (lf 1543675923) (lf 98966247473176) (lf 1543675923) (lf 1543675923)) (lf 1080969475564880044) (lf 12544200349672429731908) (lf 17114718415)) (node (node (lf 828750302635278472) (lf 139652204838996) (lf 828750302635278472) (lf 828750302635278472)) (lf 106115557138589) (lf 139103053766869) (lf 139105067180253)) (node (lf 2886000675) (lf 11953940561512800755778) (lf 1603340847750594596) (lf 3244303)) (node (lf 7181033515) (lf 7315628109) (lf 9224435015574619766954) (lf 3473749))) (node (node (node (lf 46730922074131) (lf 116559507521576) (lf 46730922074131) (lf 46730922074131)) (lf 11363464594523139899412) (lf 14966907031) (lf 9445818464107210014896)) (node (node (lf 4093911069) (lf 136355548954736) (lf 4093911069) (lf 4093911069)) (lf 69823350956063) (lf 1827035) (lf 141304358756543)) (node (lf 10773348927599370608674) (lf 179225630400578) (lf 16040927399) (lf 3178785)) (node (lf 7315365933) (lf 6375989323) (lf 68727060930605) (lf 3228003))) (node (node (node (lf 117108525703317) (lf 1572928) (lf 117108525703317) (lf 117108525703317)) (lf 136901614280873) (lf 52232909905995) (lf 1728691)) (node (lf 4228128799) (lf 141300197744825) (lf 17248805085) (lf 17249050873)) (node (lf 96218610196643) (lf 128107132035271) (lf 16712016041) (lf 3391797)) (node (lf 3154468903) (lf 1712209) (lf 132507057823917) (lf 3375473))))) (node (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (lf 11879702695) (lf 14027448521) (lf 9298240007368016167116)) (node (node (lf 954862087519248530) (lf 1917034) (lf 954862087519248530) (lf 954862087519248530)) (lf 136901614182553) (lf 12765570287955624935450) (lf 25233924214)) (node (lf 10805829787) (lf 106115288670369) (lf 17248788641) (lf 17249018097)) (node (lf 1384489) (lf 8560226109437932765320) (lf 136904835899593) (lf 3359035))) (node (node (node (lf 1679533) (lf 3416479) (lf 1679533) (lf 1679533)) (lf 11216124835161333678124) (lf 14295916691) (lf 132507192090799)) (node (node (lf 88520954929301) (lf 128656283091016) (lf 88520954929301) (lf 88520954929301)) (lf 4094074925) (lf 68725718605901) (lf 16846250203)) (node (lf 10805829785) (lf 13624729795) (lf 15369789635) (lf 3383707)) (node (lf 101716168319113) (lf 129207314768067) (lf 13355938164705535475754) (lf 3457353))) (node (node (node (lf 82814444134824463330082835) (lf 119856968712216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187603) (lf 121510330785941) (lf 62129856716849)) (node (node (lf 6107127827) (lf 138553095848026) (lf 6107127827) (lf 6107127827)) (lf 139100905971869) (lf 16980353237) (lf 1153060609606910140)) (node (lf 11476983971) (lf 125908377182403) (lf 130307766132933) (lf 3195157)) (node (lf 129204227498147) (lf 15906480331) (lf 62129722712141) (lf 3440987))) (node (node (node (lf 46732801155093) (lf 139649252048936) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447573) (lf 122059885166742) (lf 974947)) (node (node (lf 10537361557) (lf 139654889193596) (lf 10537361557) (lf 10537361557)) (lf 105565935485086) (lf 2089183) (lf 1148555359906676926)) (node (lf 125905692565667) (lf 1646791) (lf 127558517047462) (lf 3309861)) (node (lf 11879686309) (lf 14027448523) (lf 132507057873125) (lf 3457381)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 12819226795) (lf 16174948557) (lf 9298226494919463764140)) (node (node (lf 10268893331) (lf 2080894) (lf 10268893331) (lf 10268893331)) (lf 1116998273120665752) (lf 138003676356763) (lf 141303956185273)) (node (lf 10671579287) (lf 9445602264933595545760) (lf 1153043565163184288) (lf 9482770506747171700928)) (node (lf 1333091880732508168) (lf 1663051) (lf 136905372803241) (lf 3350935))) (node (node (node (lf 647215) (lf 3359103) (lf 647215) (lf 647215)) (lf 132504104607919) (lf 14698569923) (lf 140203907735759)) (node (node (lf 101715094462601) (lf 139651399532616) (lf 101715094462601) (lf 101715094462601)) (lf 8389107741) (lf 12839352759550854397980) (lf 208915598770268)) (node (lf 12953329821) (lf 55530236715075) (lf 1859747) (lf 3195149)) (node (lf 8560081976655523119240) (lf 1053962173398212802) (lf 131407546245323) (lf 3457357))) (node (node (node (lf 14161191059) (lf 136349643374616) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 120960574963860) (lf 1657386792527724592)) (node (node (lf 120407194820755) (lf 136354743648356) (lf 120407194820755) (lf 120407194820755)) (lf 1135012671898615964) (lf 139103053717709) (lf 1153060608667254972)) (node (lf 29139809902627) (lf 125908377247941) (lf 1062977070778040516) (lf 3211543)) (node (lf 3288703019) (lf 14832738501) (lf 59930565189677) (lf 3293533))) (node (node (node (lf 10182981059645553156114) (lf 116560312827956) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 828761849185206420) (lf 66526426767385) (lf 811059)) (node (lf 12684894365) (lf 1581121) (lf 14967070927) (lf 141304359002305)) (node (lf 125906229469349) (lf 48933703852041) (lf 16712016101) (lf 3457321)) (node (lf 15906218149) (lf 13893198023) (lf 139104127639781) (lf 3457387)))) (node (node (node (node (lf 145140366901257) (lf 3449251) (lf 145140366901257) (lf 145140366901257)) (lf 16040583343) (lf 6107603027) (lf 62129856929871)) (node (node (lf 1253401) (lf 125357211287616) (lf 1253401) (lf 1253401)) (lf 1414164371881738266) (lf 9224371956933029675162) (lf 16712007864)) (node (lf 14966579351) (lf 5033730115) (lf 7181475939) (lf 3219847)) (node (lf 92919941079177) (lf 58829979607107) (lf 1925227) (lf 3473729))) (node (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (lf 132504104607913) (lf 51132995624981) (lf 16040943791)) (node (node (lf 720660063086346376) (lf 131955623329876) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570810925) (lf 16980353243) (lf 1711436585126035516)) (node (lf 2617548835) (lf 55530505183301) (lf 59930162520133) (lf 3326221)) (node (lf 1400875) (lf 6241787981) (lf 9224444023324234498218) (lf 3375445))) (node (node (node (lf 7748434236364146507923) (lf 1376296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674136125476) (lf 14967005383) (lf 141303419347121)) (node (node (lf 1946378261) (lf 136355146301546) (lf 1946378261) (lf 1946378261)) (lf 4362592287) (lf 69825364451407) (lf 1720444884563509310)) (node (lf 55528894308389) (lf 1026937276964839618) (lf 1062977070777794724) (lf 3162395)) (node (lf 4094042157) (lf 5436465223) (lf 62129722662989) (lf 3342687))) (node (node (node (lf 117108525670547) (lf 136351522422836) (lf 117108525670547) (lf 117108525670547)) (lf 106115288703129) (lf 52233044189259) (lf 2056371)) (node (lf 14832607389) (lf 1441187619047604256) (lf 17114587343) (lf 141304358904001)) (node (lf 1026919682631049378) (lf 12101460473106039078920) (lf 16175145161) (lf 3309867)) (node (lf 3288719399) (lf 16040714439) (lf 139104127639725) (lf 3342701)))) (node (node (node (node (lf 13423149193) (lf 3187075) (lf 13423149193) (lf 13423149193)) (lf 35737416605737) (lf 6107586579) (lf 69826438324271)) (node (node (lf 10330573015638421454868) (lf 138551351017536) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 4362575925) (lf 1810525) (lf 16980599019)) (node (lf 1297071879269629980) (lf 13356277955) (lf 7181459491) (lf 3449251)) (node (lf 128105521160359) (lf 120410416455883) (lf 59930565173291) (lf 3293509))) (node (node (node (lf 1812111379) (lf 1245208) (lf 1812111379) (lf 1812111379)) (lf 1080969475564880040) (lf 12544200349672429731860) (lf 17114718383)) (node (node (lf 828750302635262088) (lf 125358956118106) (lf 828750302635262088) (lf 828750302635262088)) (lf 139101174472885) (lf 121510733455517) (lf 139105067049149)) (node (lf 6644129827) (lf 11953940565910847266882) (lf 1603336999258325028) (lf 3260687)) (node (lf 7181000739) (lf 100344827939109294114947140) (lf 9224444022773874507946) (lf 3490133))) (node (node (node (lf 46731190509587) (lf 125355600674856) (lf 46731190509587) (lf 46731190509587)) (lf 103915996995749) (lf 14899888326) (lf 8892402629997261095088)) (node (node (lf 4093878293) (lf 138554572243056) (lf 4093878293) (lf 4093878293)) (lf 8523341871) (lf 14967070927) (lf 1153061709118554334)) (node (lf 95119098552483) (lf 13490512067) (lf 15637995687) (lf 3211553)) (node (lf 11879686315) (lf 7449731147) (lf 68726792429645) (lf 3309923))) (node (node (node (lf 117110136316053) (lf 1638472) (lf 117110136316053) (lf 117110136316053)) (lf 136901614280857) (lf 52232909905947) (lf 137454121795762)) (node (lf 6375612447) (lf 141300197744801) (lf 17248805073) (lf 141304224751809)) (node (lf 11342766243) (lf 128107132035269) (lf 15638012073) (lf 3424565)) (node (lf 4228243499) (lf 62127843418185) (lf 139104396091597) (lf 3408241))))) (node (node (node (node (node (lf 141841429446674) (lf 3391859) (lf 141841429446674) (lf 141841429446674)) (lf 12819243183) (lf 132505178595529) (lf 9298240007368016167084)) (node (node (lf 1237015) (lf 1966192) (lf 1237015) (lf 1237015)) (lf 864792845361676440) (lf 12765561280206010400794) (lf 206716307161176)) (node (lf 10805829783) (lf 141300197695665) (lf 140752388325584) (lf 141303956250817)) (node (lf 26940786647049) (lf 1044945627757707400) (lf 136904835899561) (lf 3391803))) (node (node (node (lf 13691617436) (lf 3441021) (lf 13691617436) (lf 13691617436)) (lf 132503030849709) (lf 1794259) (lf 17114734831)) (node (node (lf 84122774184073) (lf 131954818023496) (lf 84122774184073) (lf 84122774184073)) (lf 4094074909) (lf 68725718605853) (lf 1144052860663447770)) (node (lf 12953329823) (lf 8338874188302428700867) (lf 15369789603) (lf 3178761)) (node (lf 128104447385737) (lf 981897982156300482) (lf 13355938164705535279146) (lf 3490121))) (node (node (node (lf 10134659219) (lf 125354526933016) (lf 10134659219) (lf 10134659219)) (lf 417827) (lf 121510330671253) (lf 1657386792662171728)) (node (node (lf 10404368998033204142098) (lf 139652607492186) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 864795044384964764) (lf 14832803997) (lf 1153060609606779068)) (node (lf 12013854883) (lf 117111747322053) (lf 130307766132901) (lf 3227925)) (node (lf 129204361715875) (lf 14027432133) (lf 62129722712109) (lf 3178845))) (node (node (node (lf 46732801187861) (lf 1474612) (lf 46732801187861) (lf 46732801187861)) (lf 101716973625493) (lf 66526426865737) (lf 974931)) (node (lf 12684861595) (lf 139650863194286) (lf 1826975) (lf 141304359002361)) (node (lf 125906229436579) (lf 1630403) (lf 130857454583974) (lf 3211559)) (node (lf 12685025453) (lf 14027448519) (lf 139104396091627) (lf 3359083)))) (node (node (node (node (lf 13020446866) (lf 3375481) (lf 13020446866) (lf 13020446866)) (lf 16040452267) (lf 16174948553) (lf 9298240007367613317292)) (node (node (lf 10671562903) (lf 109964048269376) (lf 10671562903) (lf 10671562903)) (lf 4228358187) (lf 120410684874907) (lf 17181909224)) (node (lf 12819095707) (lf 9445602264933595480224) (lf 140752388227232) (lf 3162371)) (node (lf 1333091880732491784) (lf 50032947060803) (lf 132506789159081) (lf 3375425))) (node (node (node (lf 148439304618014) (lf 3383707) (lf 148439304618014) (lf 148439304618014)) (lf 106114751766697) (lf 14698569875) (lf 140203907735727)) (node (node (lf 88520954912905) (lf 119860995244116) (lf 88520954912905) (lf 88520954912905)) (lf 68723839311925) (lf 12839492372788973043740) (lf 208915598770236)) (node (lf 12953329817) (lf 46734412128323) (lf 15772442819) (lf 3244301)) (node (lf 8560118005452542083208) (lf 1679437) (lf 138004616011947) (lf 3178833))) (node (node (node (lf 10403111059) (lf 138548666662936) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 117112082825364) (lf 141303419363565)) (node (node (lf 86871888846994) (lf 138553766936676) (lf 86871888846994) (lf 86871888846994)) (lf 1135011022027194524) (lf 139103053717661) (lf 69826438225983)) (node (lf 55528894275619) (lf 954875284611965122) (lf 1062977070778040484) (lf 3277079)) (node (lf 3020251173) (lf 15906480325) (lf 68726792478797) (lf 3342685))) (node (node (node (lf 99516071190675) (lf 125356405981236) (lf 99516071190675) (lf 99516071190675)) (lf 846776247694688404) (lf 1549304248486494280) (lf 1666396739890462770)) (node (lf 14832378013) (lf 35738221944865) (lf 17114587355) (lf 17249067257)) (node (lf 125906229502117) (lf 12101460473106039095364) (lf 15638241481) (lf 3162411)) (node (lf 15906349229) (lf 14966972619) (lf 130307900350669) (lf 3195245)))) (node (node (node (node (lf 110512261243017) (lf 3473785) (lf 110512261243017) (lf 110512261243017)) (lf 8781505959783715651750) (lf 5704933443) (lf 69826572574799)) (node (node (lf 18143619751945) (lf 128655746220096) (lf 18143619751945) (lf 18143619751945)) (lf 1414164371881672730) (lf 9224371956933029609626) (lf 140754200363192)) (node (lf 14966841503) (lf 5570601027) (lf 6778806339) (lf 3227907)) (node (lf 128104447402149) (lf 12175256455500821782594) (lf 61030211084387) (lf 3522881))) (node (node (node (lf 13825851550) (lf 3539327) (lf 13825851550) (lf 13825851550)) (lf 864788446912544936) (lf 46734814781461) (lf 140203773485263)) (node (node (lf 828750302635278484) (lf 136353669906516) (lf 828750302635278484) (lf 828750302635278484)) (lf 68723570810909) (lf 14832853149) (lf 141304224768237)) (node (lf 2885984291) (lf 55531042054213) (lf 59930162520101) (lf 3162383)) (node (lf 58827026571307) (lf 6241755205) (lf 8781713157805590528170) (lf 3391829))) (node (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (lf 1387141674136125460) (lf 14967005335) (lf 141303419314385)) (node (node (lf 6241361947) (lf 138554169589866) (lf 6241361947) (lf 6241361947)) (lf 8523358271) (lf 69825364451359) (lf 1720444884026638398)) (node (lf 55528894341157) (lf 1026937276964864197) (lf 15638225095) (lf 3195163)) (node (lf 4094009381) (lf 6376005711) (lf 62129722662957) (lf 3514795))) (node (node (node (lf 117110136283283) (lf 138550545711156) (lf 117110136283283) (lf 117110136283283)) (lf 136902151184565) (lf 52233044189211) (lf 1859795)) (node (lf 8117414157133615939732) (lf 1441187618913386528) (lf 17114587295) (lf 17249067201)) (node (lf 1368103) (lf 114912455614661) (lf 16175145129) (lf 3211569)) (node (lf 4228259887) (lf 16040845519) (lf 139104396091621) (lf 3285391)))) (node (node (node (node (lf 147339658756124) (lf 3219847) (lf 147339658756124) (lf 147339658756124)) (lf 62125695672361) (lf 1745107) (lf 13503521126143666798638)) (node (node (lf 10330573011789929414664) (lf 139650862661696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 4362575917) (lf 51133398294605) (lf 16980599003)) (node (lf 88521357631641) (lf 13624713411) (lf 13060772240729089523746) (lf 3482023)) (node (lf 128104447402121) (lf 129207314784459) (lf 61030076801099) (lf 3342661))) (node (node (node (lf 3422724115) (lf 105563317338136) (lf 3422724115) (lf 3422724115)) (lf 1080969475564863656) (lf 12544182333624451366932) (lf 9372026984762365821102)) (node (node (lf 1269787) (lf 128657491050586) (lf 1269787) (lf 1269787)) (lf 139101174472877) (lf 139103053766861) (lf 141304224653533)) (node (lf 11208532131) (lf 117111478853827) (lf 1603340847750348836) (lf 3293455)) (node (lf 10994736874783114616866) (lf 14027432139) (lf 1941613) (lf 3178841))) (node (node (node (lf 46732801122323) (lf 128654135607336) (lf 46732801122323) (lf 46732801122323)) (lf 103915996995733) (lf 14899888278) (lf 9445818464107209818288)) (node (node (lf 6241361941) (lf 139654083887216) (lf 6241361941) (lf 6241361941)) (lf 8523341855) (lf 17114587355) (lf 1153061709118554302)) (node (lf 99517145063587) (lf 13490512067) (lf 16040648871) (lf 3277089)) (node (lf 11611234469) (lf 6375989319) (lf 68726792429613) (lf 3375461))) (node (node (node (lf 117110136348821) (lf 1736788) (lf 117110136348821) (lf 117110136348821)) (lf 106115288604825) (lf 52232909840411) (lf 8523817079)) (node (lf 4228112411) (lf 106115557171361) (lf 14966988961) (lf 17249050865)) (node (lf 11745435815) (lf 128107132035209) (lf 136905372803301) (lf 3473717)) (node (lf 7449468971) (lf 1513254010252525640) (lf 139104396091565) (lf 3441009))))) (node (node (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 16174948559) (lf 8855504637150434525356)) (node (node (lf 152834129715218) (lf 2031736) (lf 152834129715218) (lf 152834129715218)) (lf 1116998273120764072) (lf 12765570287405265141786) (lf 206716307161176)) (node (lf 12819112095) (lf 7121298999747529801888) (lf 122060556337312) (lf 17249018049)) (node (lf 1333091880732508196) (lf 1044949476249747592) (lf 128108474212521) (lf 3440955))) (node (node (node (lf 385055) (lf 3473789) (lf 385055) (lf 385055)) (lf 106114751783081) (lf 1728707) (lf 16175194319)) (node (node (lf 101715094462613) (lf 136352864600136) (lf 101715094462613) (lf 101715094462613)) (lf 8389107765) (lf 68725718556749) (lf 2072701)) (node (lf 106113677893785) (lf 1613893) (lf 1925347) (lf 3211529)) (node (lf 6789194545579406164104) (lf 1053955576194228418) (lf 13355929156955920744490) (lf 3162443))) (node (node (node (lf 10403094675) (lf 128653061865496) (lf 10403094675) (lf 10403094675)) (lf 417811) (lf 120960574963908) (lf 1657386792662171696)) (node (node (lf 120407194837147) (lf 128658162139236) (lf 120407194837147) (lf 120407194837147)) (lf 1135012671898681516) (lf 16980353229) (lf 9445872513899808129212)) (node (lf 8338730055520019054755) (lf 125907840344261) (lf 128108474179749) (lf 3277077)) (node (lf 95669055742114) (lf 14832771277) (lf 68726792478821) (lf 3195229))) (node (node (node (lf 10182836931263069331474) (lf 105565196386356) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 846777897163571364) (lf 48933972287513) (lf 974899)) (node (lf 14832345243) (lf 139650863194270) (lf 17114587343) (lf 141304359002353)) (node (lf 99517413531813) (lf 1695943) (lf 130857051930790) (lf 3309863)) (node (lf 15906250925) (lf 14966989007) (lf 132507057873101) (lf 3391851)))) (node (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 1080978823360118984) (lf 1957999)) (node (node (lf 10671546515) (lf 116561118134336) (lf 10671546515) (lf 10671546515)) (lf 4228358171) (lf 9224371956933029675210) (lf 140754200363192)) (node (lf 14966579355) (lf 9445602264933327044768) (lf 140752254009504) (lf 3187075)) (node (lf 97318121824421) (lf 58829979623499) (lf 136904835670185) (lf 3408193))) (node (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 1744981) (lf 17114718443)) (node (node (lf 101715631349909) (lf 125358553464916) (lf 101715631349909) (lf 101715631349909)) (lf 68723839311917) (lf 14832853205) (lf 208915598639164)) (node (lf 864779649745649816) (lf 55531042021443) (lf 15772442787) (lf 3260685)) (node (lf 8560118009301034123400) (lf 5167996997) (lf 131407411765419) (lf 3211601))) (node (node (node (lf 12013723795) (lf 139648178307096) (lf 12013723795) (lf 12013723795)) (lf 33538661834773) (lf 990909030104334484) (lf 132507192107217)) (node (node (lf 119857371898002) (lf 139653278580836) (lf 119857371898002) (lf 119857371898002)) (lf 1564735) (lf 9298154428528259072156) (lf 1720444884563640414)) (node (lf 29140078370853) (lf 1026932878649893058) (lf 1044961022799544484) (lf 3424537)) (node (lf 7315234859) (lf 15906611405) (lf 68726792478765) (lf 3277151))) (node (node (node (lf 117108257235091) (lf 128654940913716) (lf 117108257235091) (lf 117108257235091)) (lf 846777897163456660) (lf 1549304248486395928) (lf 2056419)) (node (lf 12684861589) (lf 1441187619047702576) (lf 14967070879) (lf 141304358969537)) (node (lf 810742502202319010) (lf 12101460469257547055112) (lf 15638241449) (lf 3195179)) (node (lf 8707709976289488486564) (lf 16040714443) (lf 130307900350637) (lf 3244397)))) (node (node (node (node (lf 11275534473) (lf 3506553) (lf 11275534473) (lf 11275534473)) (lf 62125695688745) (lf 5704933395) (lf 69826572574767)) (node (node (lf 48930482233365) (lf 131954281152576) (lf 48930482233365) (lf 48930482233365)) (lf 1414163271698956314) (lf 9224362949183415074970) (lf 140754200363192)) (node (lf 35736342732825) (lf 6644342851) (lf 6778806307) (lf 3350935)) (node (lf 128104984289447) (lf 12175328513094859710530) (lf 61030211084331) (lf 3547567))) (node (node (node (lf 1204243) (lf 92369177608216) (lf 1204243) (lf 1204243)) (lf 1080961229026328744) (lf 48933972254741) (lf 140203773485231)) (node (node (lf 828746454143238280) (lf 138552693194836) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115557138605) (lf 121510733455565) (lf 141304224768189)) (node (lf 6644080675) (lf 55531042086981) (lf 1603340847750594628) (lf 3211535)) (node (lf 7181017131) (lf 7315497029) (lf 9224444023324234301610) (lf 3424597))) (node (node (node (lf 29138736029715) (lf 109962437656616) (lf 29138736029715) (lf 29138736029715)) (lf 1387137825643986964) (lf 14161600663) (lf 9445818464107210014928)) (node (node (lf 2214830101) (lf 139653681234026) (lf 2214830101) (lf 2214830101)) (lf 69823350956079) (lf 1576312102422429726) (lf 141304358985919)) (node (lf 10773348923201055662114) (lf 1630279) (lf 16040927431) (lf 3277083)) (node (lf 7315234853) (lf 7449747535) (lf 68727060930637) (lf 3195235))) (node (node (node (lf 99516339658901) (lf 139650057355316) (lf 99516339658901) (lf 99516339658901)) (lf 101716973658265) (lf 51133398278171) (lf 1859763)) (node (lf 1302559) (lf 106115691389089) (lf 14967087313) (lf 141304224751857)) (node (lf 161631296610338) (lf 128106595147973) (lf 16712016073) (lf 3375413)) (node (lf 7449485359) (lf 8781650092566125297862) (lf 132507057823949) (lf 3342703)))) (node (node (node (node (lf 1417373) (lf 3375485) (lf 1417373) (lf 1417373)) (lf 62126769446957) (lf 14698586323) (lf 16175194347)) (node (node (lf 10330573015638421454856) (lf 116561655005256) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 4362575901) (lf 68725718605909) (lf 17114816747)) (node (lf 106113677910173) (lf 14161584323) (lf 1876195) (lf 3514795)) (node (lf 97318121808009) (lf 129206509461699) (lf 61030076801067) (lf 3162439))) (node (node (node (lf 5570224147) (lf 109961363914776) (lf 5570224147) (lf 5570224147)) (lf 434227) (lf 12544200348022960848916) (lf 1974385)) (node (node (lf 6107144219) (lf 131956025983066) (lf 6107144219) (lf 6107144219)) (lf 139101174472861) (lf 139103053766813) (lf 141304224653501)) (node (lf 11476967587) (lf 125907571876035) (lf 128108474425541) (lf 3326223)) (node (lf 96218878664867) (lf 13758980293) (lf 62129722712165) (lf 3359067))) (node (node (node (lf 29139004497941) (lf 131952670539816) (lf 29139004497941) (lf 29139004497941)) (lf 99517816152213) (lf 14094483606) (lf 9445818464106941382832)) (node (node (lf 6241624093) (lf 138555109113976) (lf 6241624093) (lf 6241624093)) (lf 140200686117039) (lf 14967070879) (lf 1153061709118423230)) (node (lf 125905424130211) (lf 13893181639) (lf 130857454813382) (lf 3326241)) (node (lf 12684992683) (lf 7449731143) (lf 110016824881924623630630956) (lf 3391845))) (node (node (node (lf 810733705035423890) (lf 1785946) (lf 810733705035423890) (lf 810733705035423890)) (lf 136902151184553) (lf 12765570287955625001034) (lf 2039929)) (node (lf 6375596059) (lf 141300197728441) (lf 17248788689) (lf 141304224686273)) (node (lf 11745419427) (lf 1044949476249747652) (lf 132506789388489) (lf 3506485)) (node (lf 7449600047) (lf 1513271052884099148) (lf 139104127590605) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p2450347 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13240124a998042008c1624a9784d6099c0778080952b0a8444a4805900a19b2549c1e505892a4620e844a924f0cd4493853712122022547c11108c51cd640d8734951b0c741d34a8b847e094a544c5c70d55192e110864a950f174419a8a858d5626b421c47b790261eda3f0c8130fc11d3e409874e946f00240268a36950700241b2809108c52a0613e830694ff18bc36d46e78dce18944194a7d82f6158253dc96d0d1129e62b5856094ef11ac3444a7586ca116a539c04d08b920ce34c86da8c9320cc32487ff90021ffa538c51f0a9529be2b58a6d8df21a32535c68113a610e2534c41d08b5299e28f816b0ade153a4eac9d5087529962b4866094c70b543684a618b7e28e252fc56f0a951ce639c802c94bb15a42a54a5b883a23ba52cc5c10d55295e2de854c90231a0c2e88810905720ac41687f894ab01ec05d4a53938e1aba528c07504d9293e28f867a949b0a1c03d828a94970c9c2264a4786c615dc1c3494d82a6094c4a6892c93b319f4341472393b21c8c4158a469493149c2d84a4785aa1b4a522c2210315290e110864694830cd421c4a3f8c221b3a51ec42d019928ee34e84b30d891f7e3ee85388e33203c38c87df0a7128e62898538946f0e9c24c4a358a7226864d087de8f2b288c19a87b88e431c843ca4a33866614da518c6fd0d9528be29b849b064e113a516c5c70d5928ae1b28324920b144c2df85368e23207438847138e260cbc48247378e6e00b2514c05f04a9289e11f829b04a523a62df8a228e531ca400e481191d22042512c2a70d5d288e19a85368e1f0a9c356470d8e1e1c32510c2ad0d5d287e11f8a1d80c6095250dc53711d21f824bfc6a3084a25fa50bc66302a6285c4a6853894330b5436a4a178cce018c0a982568f4f206c3d342c9863a0efc1a942c78592007c1634a15883e124a4b8c6ff142a25442fd8970942b1b1436184cd135d26c620589b0809f013c0484951857e2542509c3c9078a152a508c17f0ac5283e314817f0ac1282e5058a0d898e17fc3604a0b92f2281a504c12b09921422503c6c10d8613244a84a058db61b7c170891e93bf0d9c4ef4a03879e0094264860a94030f2c1a649ff80160d944fec55f0ac618a40c049fb87960d4a4fcc6290cbd27ce4f785ff0c0227ca4fbc51f0a9d27d64f785fd0bf627ce3f2802513e30afc36249ef8d821b0c15e87e49207003c05047e5897e240a23cc7230fca200c2d084790cd927b616f862d0dc127ae13e812d017127a615d826893cf0d842af49e593aa10f24ccc0ed079e26624f1c22d03611e8e40087a293c313844e7c35f08c11de64e7877893bf189c2af49dd8c1e276e367882b0e462766406868293af130c1a4845093ab1a244e9c7b5101d27460f48024939f1c644e6c80f0d05272e13d86909393149c2af49c7928a207a4e2c27b1255165e2cb829493431c64407868892b30f544d0473f84e2256238bc02d0e2e1cfa4e1c2a705252676212899c938309244dfc52b0cf526f6351867a937708840c649b98bee00924dbc2bb0d891da64098768936b25143ee49b38bf617f40748024936317dc33049af8bf62662473c8e70ef526b647387b6935713cc31c86da93530d8c2af49a7841e00d24d2c5710d19268e4cf878e93430f5c367499f90461de24cec4d908b91dae3b587769337208c3ef49998bfa00924cbc8170ea31f543a8499586c6117a4c9c5770d1916262c4868c93230d8c230498f868a111a38dc71b10211d4e40d8752931b2044409879093171c6c40886828b1f163c4a749898da60f8436849478ce211723aac81d0ea91e4e34289470da51dae391882b0da51c763b582ef0e3a1e4a4c3c4470ce21b024c2c34b0049260e15086ae93031c743b5497f89d60e8424c497d89b2124a4bdc341088d25e6300802484eb09d434849778af225d613f868e92e7189436e497189961b024b7c6af12db203c410c823104125ae28f856b0abd25a6383868c92cf139422e49658ad61a4a4b1c2750d1d25862bc894e92bf1a74249495d883a256e271845c92b308cc1884957883e254a4aac80f0d09254e25784928f031c843c04951857a00923f1c6fb0d211ee621e87e310021ee23ddc7bb0faa1dfa3dac8230f69253e13c8692929b24243be494b883a25261a484c3088d251e4068945905a20aa4a1c53b121a1a1a3fec81110261ff24a0c4ed08c524fe3d18801102924f614887838e461e0a49ac36312691e962b5868c8e3f205c1b7871f0f4924ee2f5869b0d8524e6272850c926f0d8c2b14935883a117a485c90b0ef124ce2b889318e061a32497c23f054e094a496c3350a7524ae376869092530adc0124927882619b2487c3c1121d249620e845c9247153c2a683cd0bf20092490c54f0a9a0f341a6491f87e6244248ec63b07e600d248dc5130b7e168a48cc61f0b75245e33e86d0922b144c2e385a0922720b43f24911842600d2487c3c30d8124363ef890b9046203a476c8ed0009242638e87e2920f149c33d49058e220012481c4bd004924060a481468e6f1cdc47fc01d0e571c4c39548fd8e1e0174386c70d000923ee002801d0e1a206c39448f9805a0ff439a881b0f5923de2f985f1004923d61d084f1091d23ce2e888f1855a1ab2477c36308b523b60168711103a1cda475c737005923a635588e78e362092472c17b0ac5) (ReplayFast.packedGroup 6 0xb6c475437192b20f7c1b8429585220a5412380c496fb0e3423f4b7b901e20343c28945052611d43694b79893e2dc65b88a2496ef0a9c11f825500aa289424d8a9096d32da412a4b7581fa2d7a49ec23f054e289435683b9127a2dcc06a80dd052609543bd878696e712ac38a87c896e3209438d89d896df1e0440c89d8927b08fc49e4b6d952221f25b5c59b03792da602a8a9096cf107c2254b658692111a5b1ca8b029e052c47d4b618686111a5afc23f029e095438a803b0eae03125adc23f054e2d744c48831105e1dec41087851672053c5128293094e2d6c3a9872896bb08fc153872f0e6a1d5c5ae8a250d5a129c2548729127b053c0e7893d0eed2d7611f8825103e1dec3c1829316b708fc59c825500ba031220bc41700ba10ea5acc9d9047e0a9c407880d1042267c3c28a250d5a053c5458b3904aa0ee40a5805d08661ca439680050e821d4c3b68519018a2d5e0de8296865b1cd419688ea96ab144c4374b538d3a1b1436186010fc90cb6394832d0e212d462b989a88e272d3c3a0853b048a1c4a5a7c5170a2a1c423e9c7170fa6135a5a6c5210a992d2e1b2892093e3050c0e349ef93e223dc4f747df8e821f7a5a4c335087219a44964415862e1efa196c415065a10e25a3c3270aa127be34e89ee968b2bfc4234b43866a14f25a0c51f0a9927c634e84bf13e12cfe34e89f311012cf60a985389677105428c866c967308fc152806504a92cde084830c966b18fc30e4b338eaa1dbc0de829700760312598c5210bde1542596c00f06e52c2628f85690a992c061b285668b93144c2e485a28c37144c30d8b0890bb217434e84b90d8a0a645808b2d165e27cc503878b118e28fc4644b2f82a61de45454b2d960a1e2c51f88d896031a7425c86c50d8207b420f82c501de112a550c1530a79217634e84b90d8a0a6420f823f10ba2cb4418485d8972107c55084d10da60b5442a8a070f162c0442e4b2d8ef60954595c05508952a8634e86c50d822a842494b2991ee1b0a593c61f0abd053e11f814e886b19a421a853a963b16c458e86c6964b105420b870c964715ac449472b8ef61da454582a505461caa590c063106d2c7e20d8004963b0e2c58e44cd912a1a6c36186c5099a23da58ec49b09052c6e28c84190f7d2c660a48a26962f2a2c0a4854c962b153c2a581eb02dd2c4e4308b0d11b12c2e585888c9623111c365834b12a1053e151814f04a523b60c6818b026605da060c41b083203044764b0f8e4220d2586c22105dd1a5e14086969617281c4514b098a7223ac2e488fe960f0b7416d8736960b281c469472b831206340f9872b04452c0e06188fa960328fc42f4a078d362bf426684cb11ee281a57fc2810d212bf634d86c10d8a2bee15f88f68ed70b543b587f585361fd257cc1c10b6d2bde27984f500692bd61f383f1070d2bce03e82b904d12bc644185c711012bbe340867d11152bb61068211028d2bae0bf856695d300cc1f68ae78b761f6c0e34ae58ae6157a571c3f107da0c92570c8490c9620da56fcaa50da52b6e56d88d70b8e233a56ec885147e220a56dc8d7119e2b662898536903b207446885c711912a0e2978a0b849219ea4ffc4210a5a19ea4fac345070120b6294855e904709a4137824902e120762e085d1118d206e43088731012232a409c881100a2192405c44d01e2111a403c24b084619ea1a0c31d0682201a404c2a70ba2201447386ac900f16c43ed860c8fb304fc3ec480582a624ba401c26b04d207a40b848018aee1a4a3fac23f0fdb054c12947db8b6207842dd47d983ba05ba3ebc70114151f5629489fe8fa3109c541478b8d3a27d200ec78b00391d7e3c5875e805b1f4401647cb8fa21f2a397c7f50e5d1c563fa87148e77202c39d4005901600123b0c80b0ec11d1640587448a3b207428e47c7903a1fb23e0c81d0f8d1ea640e87a88edf20743b74743903a1d0a3b6c81b0ed91d2640d87488cdb204c33647bf904620123d5c8230f811e1641187848e8320b43a04797905a1efa3c4c7970f11010e3ea8042877720041dd466d900e19b23a0c8030cd91cf6404866c8a3b1f5c28e473b8fb21472399c7db0a390eee3d583ba80871d04021402d8e7a00b2397c73b00590076399801c8e5b1cb400e47158e5e0072002c7150009249e2898926946f10b451b49f58dfe27d2561c521158525d62c2897495af1a7c53f49ed8de627b2507c52b141d28462958a1094131c0450449198a4e246247ac6a311e9241e34f890695ab160c3494a8d877e2a32569c5850d252b4600a80b8959f0e842474acd86ce159a415c82b0da12b2e1d085270c6216c2564c42508b51fae40087ea958f0d8c1bf4ac5802a02ea3bdc8130ef51f9e41187e6958717b42d883bf0a952b06205850a93331b0c4cc86c4957f179c2f480248e6b1cd40164abd89c61b7a02fc05f056a095255dc0dd04a91cc600e87d10e612ae62e086ac8e231c44002479b8fa21e6a395c01d0e561dd23ccc81d0f312ade2048506956b0f241c04ab386b6116a558c709081a197a557c6470d5a2ab641087fa95570d1c2a549b98d3e16ca302c5f91371180e30180230c091e7e40d879e95531a8c2d94aa78da22a9616a88789547008400f86069543123c0f682e781ca243c01242e585ce00bc1724a9f84420b541774a9d899a132c0124a9b898e)) (q (ReplayFast.packedGroup 6 0x2c3c44d476b8ed62c3c37c8b051126054c56f88310fc21dec5308a8b112a0a6459fc69b16522c4e26486c49623142428783e7081d2c1637c85310d1a2c3c591476b8df2225c3b58afd8f4a2322395c18d0e5622244e48afd15ba20c43f0877b15fa08fc5828a6111012c1638388c7168a054c12b805500c60da44584a6182a6298257ec70711f9275e3dd843c939315ac4b4472b8e0e0bac46d89b5114a23f4468896915fe21240078add10621f842b588c902a6144c39583330a7526d63838992831b0634429498d8e0223f657e84c917bd1cf6272872789c200d2391c905136a28fa0c6c18d047e2c4a1eecbb5174d06360c68bc5110a222439183dd110d1b1e484873c87bb1a0c40689450e4e0f7430886d111021a0c40787e7165e0a3448d43dd8d062054393880d128a25e43d1880f133e1ed44e488fd0d8e1b4416e887d029e119459c8bd112b20f741b6833511011b1e341880f133e2724406894512f2053c3da899b07c21b1c26a898d0d06203c4cf814f133622bc59788eb054a23fc2e9833315411b1e4e484d113ae119458288bb117a054c597833516921a6c3634b0589a2257a4ebc95f115923f611f899f1336228447e889e939308fc2618bd68e4f1a0c406894512f2203c4cf814f0f6a14c44e486110da20b74393887b13ae2cfc43f49d789a61a0c406894512f2203c4cf814f0f6a263443e472789a21c9a4e4c4d10e4e0afc0f988a31162134c26a898d88ca2ce45e8497985b6252e30b86d08e4f1c9c50488998bfe25e2363c2991542126c2de86c683e70afc0f988bc8e471c8c44347df81d2143a393c4c3083a2c42391c683101e2054406899b133e1e8c4a286d30d9e28fc30786150e460afc2c88a07029e21f459c872717ba2c1a393c8a113921194583835707f60cc41b647238d0620344a28adc86d3130c548418d978a06341b488db11362e6c16a898d174d0da64eb836911b22c3c44c43698e462c3c341880f101a266c4cf8945029e1b4c3678a3f0c1e185444a87d911262cbc14c82a5099a2c1c5ee888e831b2f1411f8bdb09a206341b488df14122f8c465815312be230439388b508262f7c46985130b7e1f7a393c4c3160a252c28286110b7e266c1fc87fb0c890da64448683101e267c11f899b0e4e0da444088fd82a62f7412b84350f7e145428b88fc97bf2bf45948bd5857a2a6a4afca09096610945ef895f024a0334026899c8087104c11f805d0186010a393c683101e267c4cd84d1047e1c9c0a98b2f04ae0a6402a89f314122ca453088b096531a6c59449f389862f52393c36909a2296c457436989a22f8a0f9c69d13e5063626888d911b627341758369047e266c4cf814f14b622cc5f188c902a6095c3418063086a017440a880d0e2626043938775002606260c6818903e6088a5f1ca090fae2f8633888ee97b72f14442888917b6221a5efc4b309b2142247ec23f029e2ce412b88fd0e512f7619b85d315412f6e11f8683101e20344cd899f128a1b4c3678a3f0c1e18545ec887d171e22040a98257086a017438983de857f1a6c49d82bf0fad252e261894b176e2c14465832712092f6611f84c3178e2f5e5e58153165e095c14c805517ab1b145e9c67108952f2e50388c6978f0d2428f856d13ee2c5409e8560978b08fc5e28b13978e2f2c5e9889905aa2c4a5e9c68310321c845528bcc97a31cbc47587cf09ae104c47f8331179f127421c4bcb847e236444b82d505361a0c407880d133e1e144a2814f144e0954149829113121b440a580ff0076034c0fe802d0e5e23ac38887730eae06f458d80c4978f2f1c58788990d0620344a28ade961f0b545d38b0f0da52f1e46c87238e46225a4ebcaa513ae1e044cf88190f1e2f1a4ebc9d7154a2f2c3688831106a1c6c3908bc69797183c3088bcf0d062f2a5e7c8190e422f365d388789797226446987f50fb2232a589cb1305362ed63c8878f0f1a1dec3c28945029e2a2c1498bb50521275e11f88d9112e0b5414d89d70d06203c4068819133e1e144a2872104aa0a4c14889890da20bc406b80ff03fa04624ebc8d9112e0a6c59788c9047e1a0c407899f04aa287402a89d711652f26257841f16c92f1e3418b1391320a6c5894bc58e022222324c617042e19225e1c2a9178317643564bbf85521ab2324c6490da11f66293869b0bd615b43ec85b2977b0c741df834e968f134452d444184ae11040a48b46977714640024bb986922ede20e84469727147c2a84b8d8d362e3208ccb9302312d062be8b4096d704ec5b54b758e621dcc153823f16e92ed64c48bb38da2052c07f81fd11d618445c44bb191ce28925d7ca25175b239c12a4b75925e2dd45d64ba5924a2a440228ba4975b0a5c0a581bc975715dc4d44a299452053c47f4ba985aa2e9e14d8b0c974b107c5488447172201fc18d8a15092200843518ba387d60e9a5cacb95091d2e862f1854a8fb31f642a64b9f8ad2147c2fa854c973b234c28988ca97371a0c46f4b9989020ec42434b97801e0dba30dc6190c352e56087849697271cbc3ae4371801e0dc24e4c9c9118d2e46071804700fd2aee11f8aba8c37054c30d4b8f8a3e15b44d44b8d8bd61b2255dc2a515752e2e4758b898ede06f25c3c14b04ad2e1629385eb0aa128a611f82a514512e0e14b8b8183662aa25bfc2a90d5a073c14843df85ba) (q (ReplayFast.packedGroup 6 0x106424d808700aa112c45b88b10dfa1a6c2f285271639021e1528299047e095c0a581530e2206142358087116e22c445787d9113d021e18b86fd099a2f64585403f8d9e0a8c152829905aa0b6c16e81f903e60f7c58387170e5e1e643d487c10f8e1ec43a6875d095a046c07f82d503f2034c407899f0d9e0a8c14c82dd0c7e08fc12b8153007e11ac043809b8dfa1b2c42e85f51175021e46188cd179222a201fc80f133e095c0a988170ea22054481809b0802021c001803f06761efc11185950b3a0eea111c5df07320eea0f9c2d503f20a640f980ff80aa03fa0fcc8b7111e1e2c45641778a2e1d943ba81770446061a0f9c619101e267c307829905aa18fc11f825702a607cc0fc846b04360c5e4668bc71151086e37e895f099907e61ed83d70c3220543d1880f05aa0b7411f8371043607e43df41f3916e223c45786fd03e5086e069831683f3203c4cf823f04ae054c0a5881505460a940fc80030e661cec3cd87cb0e621fbc19d821a83f3203c4cf823f04ae054c0a588170ea20a940c2847f03f10c5e407899f047e095c0a988170ea2205415182a50822111c19381f9007e026c08d875b0f821f1c514821b895a086a0fcc80f133e08fc12b8153102e1d4440a82a3054a07e425681850f8e28a410dc5df077506163a5875b030907e63e287cd0e921d7c0c2c0870236026a07fc0d30ed6112c46186710dfa1b12069c4c3095e230a060c02910a5017e23480630d0e242c12a4043826a07340de402b826e055a014c04303f20304442805f01a60a9c11f8029030a034c07f878d0eee2ea401540ff944a127c10d402b81a628942548bc31012129c38a87cf054e1ab42de849f005208fc50e892f04aa052421984d701fe0a4c3c3866d0a220c5c4498b230a9900a6014802b09a62d6a0c5c78f175104e649786ad0292295a069c2a7047e034c09c8185904a207c3bd8783128a24bc0a7829117660a4a09cc51d1279034e2698989138e24f202fc0c1110a017c36682db0cfe0a9c11f880901a62094413881f0ef61ffc3c18945143a2ce44978255029e052c02e8139030a19142eb85c1160e134c5ba41858f6e0b6c16e89590e6a2c1c19687bd07f611ba09cc23f054e1dec12a805d029e2ce424f84a716ea2cec5b140d389a20a9c51286ad0936127c2e08aa50e0e04ec3838509024a21fc4408883133a10943518521009e19ea02fc0c10d9a0b5416d82dd110a19fc153823f10fa04e44128827103e1dec3ff8945125e09540a580550ed6034c43f84d307be1cd439787590f7a1d341bc8a2900be175c08d818503150de65538317842e20ea0c5c74f00ae1c44043838d0832027c336846d062e0fec1dd4185830a2aba069c14f0d9a2aec06985d70766191209cc87d09a20a9c51286ad1786126c2eb80d301a22a444928a69008a01fc1bc8aa481a72dcc2698b0681830a9c11f88850316221416d82dd054e08fc09c8825103e1dec3c18797128a24bc12a814f0d9e28fc0a5861511d61dbc0de829701a600ec47f8b330e22128c0608b7c82730a9c35685c10bae289424d8bc305b608fc09c8b070c2a1b3c418882f0ef61e1412a8b7500aa127c5b6413985b60b7411f8abb01aa1df43bb89810f06251414b86cf0c2a19045c5814b0272061a10bc70715fd07e6021821703f1147626a84d3054e08fc5128bc308ea128c252829311fe1e24475883512f10f7602a876a84370a9c11f8783128a0a4c4bc898901fe2d7210bc885110e0a9c11f8683101e2034410899f0f0a251451286ad1786094c4bc8abb0bae17040a5821705262dec07f8b5e842f2aec11f82a70e522dd43b6847516ad07e602182a7047e22141ee818b8da620c441787690ef620843c28a250d5a2f0c14882930bae170406a823f054e24bc12a814b11fe1ca438a87af0eda1d1c0de80270056085c32481f916be0ff40c5849f001e086a1eec2db054e08fc1ee8255029e015428e8831105e1c6c41087850d062894356849b1576175c2e08b75093e2a4445a451d87ba1b3c4438615029e0a9c341880f104228943568abb0bae2c1a23fc3170a3911ee25184a5160d11e640f879708fd0f76153823f0eee1e043c189451052206436986cf147e28943568bc30d06183c30a88d30b7a175c40d8521160e129406a8b831181086e06180bf00d10636153823f083a2dbc12a80550896126c5b840438086214a09dc12d0a11010e0c6823f0e5611e402188db11360b5414d83dc808704ec37c84d11692086c3be87770efe267c4848797128a1e3c4bc8ba9112229bc26984d5112623ac0a98a610f52225434d847b111e104c5ee87130006010c0618397010a1214230899306ce126c28286c10be2103a23dc6f909860da4492847b0146142223dc6f909860da44928509008a03a403f421b94de21e43fa888083fb01541b4413b912e0a6c16a86f909a208fc5a488bf09a6135457e8777133e1e0c4a2878f05220a4c36882ef08f607f410d874111d6167c09d8b8895fb1be43fa8afc969312cc34e85090d821b140758b4583da0b1223cc47911110de6383812d050214242868695078e0de41f2840e961f2a4422684c1160b0ddc51dc31b069d1dae20f84af089511e6442823f0e0e272426888810ed623f444186110a2616fc53084790fb9257e47e8a3b11791dae4af887e8e570634395876b11b6) (ReplayFast.packedGroup 6 0x9242928a0584d6099c2a6854f01de0f344a5c1ed004907d60fa894a93e71aac35785d705561ca24ebc21305d200c431e49d38a4a15424e8c3cf01e6009220cc419163d0896206857306c62b1c4e9822513a2275c1a982c9079a27cc502803509ca141c0828460940b189c27083f693e718a42b289dd8406196a4ebc57306c62744112841d126a296c08984e1006a283c0068045089508964e9857306c6103456389d1079627ec262893514b6009408984f909c200d411289f893a715cc1b1840d13a20e1c28f8b8f13be158c314803509ca1184046808f002e05ec00649d1884e20b422d86290e79273620984650e9126ce34d88f705861b124d2c40d0a09262e2ba895f82fa15822edc5db146524f634c86eb135624f44aac03509ea0b8436f493d8dd61a6449dc63b05be1b72496c6ff04661982486c6d1131203e40fb88ea9217092c2938249001a086c1e1831d0646157c2b3818114ce240e2ba860c8cd3119433448fd881a1c2428748c7803a1fcc2f044018a6a1002461c683121a24122cec41f0b3a2852025c26b00962a5a39bc21f0e6d22ee293862f135122b61e6834e90bb0efc1d248358986206e37e86c08ffb07740e347f585760bdc07680e90d8a1fbe3398268862f0f5418b47e98a4e18bc2b347d993a610f22efc0630bbd1f3e2c586948f9b162c49847cb976224ba3dcc62f0db90dbe007836f1659177e19a87b90bbd1f1e277845c8f8b0cd45cb47c384060c3a2efc1530bbe19ac49647c1883a19ea3dec4070cad1eee27180fb8de22b5a07cc0f901f61b4a3d8c221055a2aba3cdc22107ff0bbc35688210f1d0f4e092850686df0dbc1e983fe8f330ca447d4669866a288c334843c8f17127c35746f78dee26923c4c413093e10ea3c3c1d105dd1e062ba85608eff1d840ab47798f1e2084510468588ca1a123b7c6110da11d7e20e84488ebb1b4c4c487d28eb3162c142474f8d221a343a6c57905091d2e5d686ac85670acc5e047498f7e25523a1c41f089d1cee2bc86928e671a84249472f8ce21b6a06cc2f301b20bba395c6e910651c6614e82ee8e2729ec35546cd8e021b12363c4e30db51aee406894514c514ce41086ab0f6a1efc29984388d0f04b4188466d8e321a0a324c111016109d638382748c37145428b870c8c3306b40d882030471177e0a98335125a095c33489d68b930a0c34843bb8ce619e427183ba8b4f0cdc19788fa8b3f18c410d459d87da125a2cac207061d05560aa8a388a3b17bc2f6802489af01ec13444cd8042007c30544ad85820b0c01244878d861b042a680f313a1120e206838688ff19143fe868288df05ac2a6446d855a054c20d44418a26184429b8a4313361fea21ac5130d8e298208bc2b1022e0bd220dc7e10ef614e4200c66b04a50426084812e87bf149c59343db8a2e09043df43bb940a116a1ccc2a7093e09543dd843a871b13cc31c86e286f31bbc57f43718dea2af219dc10b01210cb6294852b00190c5e08088ea80af015c1218254854b0cac47d42a388961134079898484472bcc494421b8ce619dc57340ff89860d145db408781fe24ba01fc087110e00fc16d82dd16f22d620fcc61f0ac106362b9865682ef08fc5b44087807e21f40c68886807f0304499803e80bf0d2c52e403f818200fc4438087111208fc14c805f165e0b540bb86fd1126211415e8951025a2a6c0f9c40b0a1d05de2fa823f053205da043c087165e2224440823f0bea05de4e6899f04a603fe0a48b08810f222431f82db05aa0a8c043823f02a61a0c4078815101a266c4cf898104ae017421a871302ee1efa043c0ff1102273437e85f50d8619bc365849b12760a3c15182a505aa0b3c11f87ab03e607e420984d3090a086c043889484370b3c2b486fd0bea1b2c54d8231061a140433041f989661bf44488843153604b4118830c83e7267c3da846900c6110207fc6830dfa0a3c15182a505aa0b3c407880d0f56251436780ff093612cc0fc88bb0bea07ca0fcc413090107ce0fc889081ff1b14365869d0d3617d445d88c7082618645cc8b06807f00fc443409b808a01fa01fc2d5018200fc268809b116e223c37e8a09135e07cc59788af0fae03fc35d8951081614120f9c8b705320a94151828d01fe22bc341880f0fce1bf416a888f0d9a1e2c47e88ad1162134c2e48b0681ff1bf416a888f059e1b2c54d8231061a1404532409b85aa08fc04d8b2f01fd026e14c84d111121bf4261809b0a1226cc365403f818200fc0f9887c83f31bf43658a9b04620c3428089dd0cb907ce59782d5018208fc07fc8890dfa130c07f8671089601540c2c77904a903fe36089710bea224a069c2310cb9026e37e89f2807f262c01f4087871e2c1a01fc68305aa0a6401f887d10621b3c3e1828f05460a9411f880f133e021c04d83df160e1d0c5cc841b083201a45c38710813718641ed84870906104424d809b02a62cac12b409b91121bf426686cb0bea2f2a043c80f13360a6443e88310d9e0a8c15282dd010e034c07f861b0136222207fc2db05ba1c5c3fb8b350d9d021e36782990c320b540fc821b111100fe34188310d9e1fa43e1828d051e0a8c15282db05ba18fc4078817133e1d4401f8087160e1c5c3fb8b990cd218741c785a70772120a043c8310d9e183c3e1828f05320b5416e861907b6121c24184110836)))) (q (q (ReplayFast.packedGroup 6 0x19f444586250cce198c57882ad11e21d2c41280550fc21dec3f688530aea15941b1887b1446292c43e45c781f6219408e867d11161e04429888109c61bc43738ad711122bc423640fb8cfa222c31280fb0936138c37886e70db61b8444486a110fe127c43e895d1522142408880a3180503ee07d867d11161894196856718b2092408e88810cce138c37886e715ae1b844448883059e2a241508825103e1f843c185c712020a4207dc67d111618942fc85650ae603ea2fcc67d11160d8c07dc87b09c60474440867d1116198c37388890bf220ec53b880f13362084483887d144603ec5784907849610a4440867d1116198c03a890711062bc45178a888bf310a4045845c850f138c373411d8cfa222c271851f0ad2277c33e888b0c4a158408e89a7188d047633e888b0c4a147c2b4855f06ca15845c782eb0cfe317c006817b028a04f408e8865141224842a68a4d083a17e4151826c823b19f44458625171e147c2b485610abe0d9462f800d02f6006c09e86e7111221ec175867f0cce0934143854d124616f44788b9b104a015438d8a771076023408e80b098bf10a4047845c967b198c59e4b658a3e15b45b24c5d8936111a273c4e70e55292e20e8663149614da62dc227034d2b9e33385c115cd1e0631287808733018c1cc889a98b30d940064c5788d2119441f4c558b96158a629c56f0ac5285e2df8a1698a3081432e490183662402627c6330c6200d2626c6270c5200d232fc65f0cae079c11a4c4b82b231263b0872c988f1bc43704c458c4a1bcc370409995721704110882510522abc3b4871b0e42184c34482f5005a02643b388ec94670884519882898870d9c01a4c4181e2020261fc017070d30f661e80f117fa020261eca97010230ee0128c398696111a54bc02101d2103c2834997952e020400f8170813b003c3448997013930de0f18236986b15ec2b24c338cde159a618cbfd0895279e0b2826a880718e431d803487ef279c20183f705920e02617c42708bd2fc626f8bf0845308a432d4c2d828a05040d54c2b84960924006492d8aea24b2614c07704d1121624f848492530ae44944c2780f200924d1c6710cea16ec3ed89f084a70bbc4d18252964f130c34c8b26984b1a64611c6e91579042628781090a0930860af854e983f05741334c1d8d8a1b042fd84ac96b705942a8447b8cfa203c4068821128a25e45ad847b0c2a134c5b5447b85ba11ea5adc80d128a25e4407882117861b4c4c484d50e6a23ac5ad89f298371bcc3388c1b0c5a18ac4aa41c5838a00d260dc6710e5e1b7408a84e705be00d260cc67902c20b0413646558caa14224f3c56d13cd305e1338a4d04d91e1e0ea8786982b19d447740f380f603ca2e3c5130b8d1fb633387ec982707ac1364c118d4616c2607ca9d0c1130361e683cf089d16260b5846f0a9e0f344a543c78a1214341e3840e84471c0c2c440f389ae09ac11181e901e60b2a605c1ed03d609ba411c07704e6208a604c3ef084a12644a0848f180f039c5d94c059806117420e84290101300e0228090980319dc2b1882d17ff08440c04bfd8982131401241c78b7216c410681c697f716c42db852f17f3082c0e34bf7897a12fc2568b2897eb26cc3604b6586922d942a5854f10160f3c0f580248f9f09fc38287ce97e70fac19183a497e30e7401284b5018e124a5f7c5790ac124de2bd89369767042c5d94bed81d204ba5f5c5690ac10db6232833506d92bd62b6856086bf0d7c22d42af8af62bd210fc2af043e0bba5f4c12d0a192f9e2c686608e93144c3a44be584620c425f1c1150a152f7e047800c97bb02240064bdb881e14125ecc1db04692f5e3318a1a97a305ec0d64bcb87820e9a409c81310a52ece02680cc8dbf1b7c5d986da9793022c04180ba978f023422e4bc589e618d436d4bc18c6e1b725dac385070e0f141a94bb38222247a2e5c211006900fe126803e8053060c01444418b7e11021ccc413073105562e58154807f060c01f4399847e0e62060c24d0181250e232894286830c841a04b6b8cfa1b3a51cc5131471017e2fb805e95d30fd45744afd8a2623a24c5c62913152bae2958aea95971a8c56541cf839e2daa4f8c20913e115062a08afc8ffb04fc3fe433b809a0cea4f3c9e700692ec60b78550975b001c0b28a9697531604237407f800e01fa5cdc2a70e952e6613d8692971716145c34b8982d609c41334b8785061a4a5c1c2830e752df609f817096f701ec1364941884a2502236c2ad08da20943564b79800e020a5bac6990dd626da5b8c3630ae60f7a5b7c00900fd2db652986d096d31aec3414b5f8baa1ca2415c6111056290a5aec5e50d812d6e25284a311fd0d061a1834088f71cd45e1847b13e50ac61588b5989521aba5abc72105e91cde25383310871086610c87369693176410f86469677138c2834b398ad61a3a59ac16504d926ee00789ba935b26b43c44b338ba22c7a53dca7b0d590f8615086ac87ab0f541f08644965f0e8c2474943866a250a595c26b008a2a5a593c6e90d89171e2e385388e4719f43914a1b8ba2286a542c5c115092c7e24f86aa963b0c841a94b0b86420d3a57ec32111592b9e156874a94cb01ec2254a5784661962481c56f12051ee634f87b8947316fc2d04a338e420bba514c0f114020024040494b84d6099c077894a9413) (q (ReplayFast.packedGroup 6 0x3ee0128929185102f60ae8bd0814b0f14207409d879624a2042c2470e81004e009867d11162bdc042887d01f6221404e8889014a00c452d887b083a257405e8111020a20ec1e3846b0dea21e4344880f10420f842e08883054b18bc195409d814a004c33e888b15ee021443e809d02222572098c32718b9029633e888b00262bdc042887d006a0d9c36e4085885e19f444580fb110a004c33280a506c60d9c1b2887b006a119404282cf05c2041c43c81310852109462c887f078e1ba444482a1093e1e2c543882911021c842ed8b0d10a504c600980a506ce00d433e888b010a0b8443c810d06c621ec2328365085e1a24407899b1042267c36b82a5110204c4444872b0d32155c0da8921163221920dacc2b0cf5061e125800c82630ac44c14085814a0d8c43d846501f6221433e888b013a222404283710d3e1a84441887f0b820fda042c0fb110a02744448085014a0d8c43d846506ca10bc33e888b0cca21e44ce845d128e21fc33a84290dc6127c62c860f0c5e155c5438883110217042ed892110a605943d8886481ef17042d0409d8cfa30944454085802602941b380350cfa222c0888085184a2222042c013014a0d9c01a808d1076023c196836508ae00340858111010a0d8c43d846501f6221433e888b0cca198c33f82b1150e220407b809d0876214c3d987b702f6244c4128187039903de41d842f00aa018c432824902ca176c49089e704da155c14582ff0dc1029633e888b014a116c23080f7011a100c37a872e81ef19f444580a5127a222422d842510fe127c2148461084e0034098867101f6221433286631076024423480f705c21b8c307862f1106170452c8825104e1edc3f5843b0b46168402c806107220e3c1c987110e1a23ac0da872887ef127c389438d8cee09aa158c49b093e1ccc43f41878c1e18bc44185c114b2168424d849f0716124443f41758a3e05ec62940a58db20cb407d888510f210bc33e888b0026116c23086710cf2109c212800d10fe05d40c388810562023401a840307ee139c2b380a501560054444813d04d6214c2e8846d10c90ac607d88850cfa222c41d809108d21a24088880f184a20845998888830f1b6419680fb110a19f444586650ada2e3c2b188bb080604f44418111011a153c612883b064e2224234849f150905d636c800d02620214217867f10f6119437388810bb6214c0ba808d10760a2c04e8bad00c621920bac0fb110a21ec43c846510a61a2440c8721102a260440788210f6a0884373867d1116004c332867f006a100c273838d066622241678175093e1cdc158821f030e288462546e78dba21f423289a105491b7633e888b09c629a2152c67d1116138c07d88850cc62bf451188830ba218bc15246d98cfa222c271842908b51b5e07d88850cc6149c28f888311d22202309c13d0a99176e28f856f06d7057c49041f1944e2192061c16704dd02f622d845d06ce02660468034805b1074532401381f6221401688790cfa222c31d801302fa047443d81cd110202f433184e3184a1b8c444869f0ba2220c1f088250fc21c6c511887d14ee292c41d805500f62b9c432402d817a19f4445863b0bb5004e06180fb110a214c05e867d111618ec0f884e3184a1b8437188890dea1a7c43c888304420a8416985c1155e1ab404c8613104a209c39a802d0ed21c6c3ff87250ece1a2432588ed06d6004a061c0bd0cfa222c31d80c310f2176e27186f50dc10cae34f86e28187214c06180fb110a02f433e888b0c761b743dc8699110622241508a331571030e33e888b0c7603ec05e80c30dd203ec442888905421e6a061c8850dd2222427185c10dc61a7c44140bd8cfa222c31d80fb059e083c16f820b10f2030c36c86d7017a214c19585db0a3e0a9407d888505422c343c7882107c22ae42de85b31105176e42988850cfe22042c885610a4e220c3748889054228cc51643338ace159428f859086570d8c60a8566817b19f4445863b01861b64167820f05be1b5c0e68881017a0a963958888817b03ec44288790cce198c15085d107c2209440f87e10a6e0a943c1887b052202f414942a5982a24da0e6c51f0ade158205ec0fb110a02f433185d1066a0ccc19583e110fa209420e87e10a72073409a80bf12a621fa05fc0bf1605030e07d88850cfa222c16f8879041e0b3c31d86670cc61b9c2b0856706c621ec27188330db62b5c44486a111060a8443f8ab9104a207c41487e10f061c841488293036e06ec05f80c3161a214c2b78881120a176c152474b883a01ec22646e78cfa222c31d866f0d8d04761b18c3481f719f444580fb10f21bcc312811d188a27b439782e1006a171e1b3845a823b19f4271888a81f719f444584e301f619f444586250b8e0474337852b0dc617e61078180823b171c33e888b01f6189408e8181041e311a08ec67d111618945a8887b0e961b9c44480fb023a22040bf8143006a17e41b38781104a0f823c0c6630fc2288c534887c8e97171c429867d11161b9c44480fb023a22043128663005e0604295814316a221ec2fc846d07c2219441287e10e36288c53b887d107601ec52545f98b7a26e457845c78cfa222c07d86250aea05ec2e38c5f065a31642af45c781f605f42ba80351886277c33a845a81f719f444580fb050e222207dc5c70a4e03ec432811d1102) (ReplayFast.packedGroup 6 0x12442a3c10b133914fe471889d11ae0f82072ca890ad20392245c4fd06190396544853f0ada2b2c37380e51596107c163803515ce112a163c63300690396544853f0a8e0144072856f159615b4373834b081e0b1c565840f16ad0b2e55d8a24858f1f64163848b101a25143cd84d117d10b1e6158c1681cb0144544853f058e15b42b78acb0fb21a8c373841f069624a42078a4d01ca285426882cb0895039656580e5059a077c554863316ae00d2373c6a3150a1b9c2128b9485972b6c14c805501de0b340ef8aa90c1e276c0c28876858f1a8c544853f05960b1c2b6834d083e06d25f4cadf11152d5e26f83d296070a4407e80c48dbb08845ab8818837b0a5c14981fb0379014636e805109da0a9236ec6dd083e01443508b028dbb109436e46e7950a2e9401a46dd8d4213b424786dd1509037637380dd14d51c4e389885a97a300d4575800c975b01140064ae984e209aa573c6a3174a0e745748aa903822b9a5d2c5b1041a16e25b3c179028d2cce0ad81468197032c0064b198ba21c3a544c42515112c0e27686e31632123a544ca8916060f2c2bd834e96072c0c2bd8102965f059c1334b1d89b229a2081c34f078a2ef40814b038af60d42544ca891605040e26c810296330fbc5464b138026276a581c4d90dba164257cc2a7052d2ba629781c515512b9e012807380e6003256dc23f10c92b3e08786d8951313645444ac98c5208ac3c14aaf9102220c5788ad8951315cc5288bbd069e12440108bb31339040e2488507020628b2539cbbd069e0f2c2474a51895e27ea4dcc2ff0d5e2a2454a49a1912a170444b4953822200d2480c8830b822212215c26704de092c04040cd885603320c3c67b1506061a066c6a300120e8c06648bb896a0092028c4d900a21fb6215831b08b50b2645c80c110d5014602882c88e5724a41ee4051895e0142164c2c900a215b450042f985ee0be4286467d8dea2fa2244c2a70542219a17fc98311250b2616486a300a21cac08a848909d6294401a42c985921cac08a8051079613ac4d38035042615dc17f4377925209a217fcb0511750b2639584d106ee014416484b909360b3c19389010fae19f43558825103e1f844a287ed0da6198c00982fe92031cac08a84eb134e01441e58b050ae6313445dcb0b0acd1d9e1098c508e570144164841f07962c1422d437789da1a84164841f00a20ddc004831d01990dde02883cb069e0ddc56440cd819a126217fc8cb11be286c46c42c980a20f2c58e872b059204544a9820f0426159a164c0510e5627ec215845a819b039c08680cc80a3014435182c90a7e1ec44d080510d460b2429f87b105fe0fdc3b3800d0d4610b456780348ecf0434006842d09250b2617f8051059222ec35189010ece0bfc02882c91176254a480c41f1372124a3b3c0510d46149c3d842c98d460b243b38a51006a24042478ae907ea2c740118bfa94a3084c57c8bfa938724a41258a508e3f003c38f448b8fb21a0c526405185fe122c0288a7313860ba410782130a7e159c22c899c94e7270c1748033151a24041078213092214fc2b38a7318b12a161df831d0699293647080c110e5014624582ff0a7e10940284a4b925209b246bc8d70b822372028c4dd0d4201424e1c031151a1d9a474c03305c5014633d8493091e014418e800c8917122c45d88e913860ba2517cc5908bd28b624886d90ed5270e26c89c2917700c445d49c38916107c019802f151a12444dcc6d9089523a6276848b0d42107c2478a8d07d62b22245c2ff11d2122c1648767006a2404275848e89171cac4dc86710916116a4dcc8e9059212444d0c11512a713ac01a4905919e235c48288dc91d323a417f89528db3011c36c49539202083c10982c9092e1cac22f804d001a0c842b34907809a0cec36c80ba920310ac216800c91d3083c109872b1865207640e86ac8fdb2b6c47142cb8042008c165472b86ee0c6c1a8439b82c207ba17fc39b0e5622ec01a820b0426269c3f685250a8e2aa417f48bb822a043450a84910d462a323f6c7ed0a5e1a8c3d847138442224a17fc41f000e1ccc38982fe8e6719bc39947ed84261fb41bb8aea8fdb0e6c546802f0016001c1a78021019a136424847d7903a1f5c46647d98026221a3ebc8d50b7e236a3d9c013119e235c46188dc8f371c2c282472b87361cac2b6879a8f63084c10585b28f370e6c395837705921d9c01a821315d51e0e384865c8f030f8444e472b80160d441a685250a8e00841df872b0ecf04540868491892219c424a472b806a269c395820b0e6719cc0a3472b800e00d44d380cd0416125c33c81468e4700c401982e88e27112c36cc0e301990e6e018803307360ba22cecba514d10e6e1cd8031000e1a842ce80cd01c62d9a278c23f13850e6e00586d909e20e6c2b6834c8dcf1f6434044f1806600c427882e88dbb0ddc22d44f18d4213c4212848e8db300cc01882c9000e002c1a98021019a0ba435084f10929135e13984d68daf099c1368277010119f646d88e311be235439188cc8b6f21cc009887110de230c43645b5878a0d321d9c3b316e511b62db866f0b69115e3848be887ef1a8c2158b2e87bb05ac138826e87231c0458987d683e71c240f94371878a0f2c287432b858217f436142ff883e167454684968563238400982990d06203c4cf83dd04a9))) (q (ReplayFast.packedGroup 6 0x5ec64749e5866a27925f5c51f17d51c664468afd1125086610c871911fd0a7614e88fe8dc715ac28f8c92859b149c2bc895e81d70c24187892903da03ac16646538af632a2276c6c509da1b0224cc1110dc5080632982010b650fae1f58498979727446094bb38b0e3082024c04900190fae1f58323179511265d9844895a309f456849d382ca274a5a2c8c310d929ce4378871157221d24abc16d166124563758a06845f08bc0b381b091eb14940b1854c91b724a4641474384ee1622276caa31689112648a84ed089212bc1528527083e1a8447a84930e86043446d891e8893245427682a5019a107c3508a73095e26744ab811108912c7627686a118ed2456276841f0d42267458e836706ca2ab246dc54300a123563eb88210fce235440e8a95122a317246ac8db11aa28e44664a8182422a025d9c4ed14b52ab655683a7179600845d94ca982fa159263bc63918ed329e2e888808a832ef42a085ba92bf18cc4af4b1592422c540b7802306993296648832319252a7e54f8050932f265c4014ca38c6616ea400c27b10013286507803494a7294c36743f187e20fd42af4a9f879a2a7a64fc2070406158264ec4fb0d190836104820d0ac1325664a88b2923f324c4d3891f0ac1326e2b1855f042218f264cc57902fa158a600c35d1801325e45988b9192b18444584c938ac6172c2af4c9187de0fac2af4c8f8ac20fcc2b14c8d8146141a645c22110a5271e36989c70d59322600c81b0990f03e41784c858a9e07ac2a54c8382da09b2640c021003e1832304c3cf0c11162e2c58b8698ff198432b820704692f2e24c8bcb092531f61c2832117692d4e5a98870983b220444185bf1109303e1e68354955717dc5554bf5803e05b44914bc18aa201442a64ba18a422e8253aca1d1089283616f8bc080cb019421d49f3978627ca415c5bf1055208e2138a748f630ae441144858826121227ac69b17e9082e36d84f504150cae37e832b153630721c8c701072228344a8420b934e159c01a820b0b761ec41e18bf2939b004c4e64ae7884a2b9a483c10b120d0616009818481bb004c06e447f802611fa336c0130cd92a5e0788a969047007c4114029849a00a2535c01314d5177e23385de8bb7002c2ed4c0180163002342c0130d092e6e11f8b9a9187004c46149438026250a408c0131021027620e809c834f08b40d34af9847e2be2066c0cd07ed2d7634d8b5c86bf10741af4af58a3e2bd25e2c3cf181d1fd634f8bc485f70bec3fa43bb8dea0eea340c0130d011a0e009868298eb136463a4c538dfe314a636c52518d9279e12489e694531114514405f8a3e017a15fc701057d217618e885c93a307b44e84b4d8bd62d320dec03b037931ee1e18606941305945044c7982ca24825d2cba50ffa16e263bc8e90dc531d6212845d08b61a8437686de8d2f1c1c34b40e3820a04ba023c04701c602025a9c86d0b7e21ba25ec69d16a612f425649ef8df627ba639c1eb1816099c024808098e30f3c3064a0b8a4a282a1f1c3e3077a103a637cbad10052fc60f181e504d91256351802100460e742588bf10929301e0048090897b17fc25e86c0955b123c60384988d630a845218aad0d6131b630081630aa131ae0b6855091d300c44744b59876a2d62634c897053621c2604c3f307de0c940064bf191762fc42474a378d420fcc604404d809a28dc24c83c10925319e2d7814698cb041c08880b885ff0bfc35586af0ba20a8444b4c6384e20574137437784e20dda630c22d060d1b661f0889688931b642244c5f85be1b825f6c10705c51d0e50a8743021a1b625c0cabf17d90a4615088210f0a0f8414885bd170131761f088928fcb04ac28544bf89121ab225cc08b001910ae13882bb09721f9425f816708552fde34e8bf717e902763a5809d067a30aa04ec74b14ca027426b417982f2316a62bc0e901d609a2592c6ff0d960c4409389ae810b2c94042870c966f045459b4a3d847e1d0224ac48f147a1252629c5fd18a30af43654c4b9766118a0d3c27102ce069a5f4c1230db12efe20f8be88bbb17745df4c478e121cfa343c27d0d0d0e6e0e1839a96b30ee429b42b5856a2d625bec1dd16f90d6e1ad800c986b315c420846b113d298e531888e961b22144298b0d10f130ce25484a70e5130a603b826e982b0a9c11f8290982318ac3704bfb86b60c9207dc27301f522ee25888ba97db0e843108c1097d312bc2234655825a19525e6c105078d2d5e552888a965b21bc5108894953f15ac2bb8354951b0fd431e44db89b6137c01a47ed914222bc233884480a3014426c87ec8cab19542834a8990d6054c42c4a5187ce0fd432e435182fe00d2081c2ad157101460288351151229442bb810286a32a24028857706a12a262b58050930722145e6885280a30144544856d095e28023cdcc2b14950ac624486ae81cb1abc3558a950b82260c44b4051951215bc2b4805101ca1a7436086c90ada0a643808a8d069612b4158879b110d2a365428a2d884a1364247479b80261e6c34188190e42004c0608867153e2142158c877047e0ac2277c2d51119039627780e5151228b45ab493f927e2cb2516c4d9145a2a341f58a6896af15b41a68021150a109426c8ae78922123c5d98946944b170432349db97da14223cdc0c110e11b9e060886e89df03940188a8d09de) (q (ReplayFast.packedGroup 6 0x47a419c57b0ade0f341a785750c06240c1a0811f0ab201ec00c81a686ef0ddc3fec3c3049609243edc6790cee0034215cc5906490dde2b7857b0aea092c12486730cf209c449483770c062a8c303800d018608b403d8019034e156c2ac80b70fb61ff41d484d90856312c50a47fd8e461c0418447db8cf219dc06686eb07522b8c4194377925215ec125824904e2047c03e807b004a006411681a702fa156c00680b7073e0ddc01a45418cf2111a075c311020e03aa1bbc125060e045453441ad823e097c124867900fa23dc03d80750a4e09c4006821b035a009411681b100320d745fd85ab0abd086e1e6833d004a00644f141ad8a4e257c33c80230786242c1928bfb0aba00640d6411f8a4e086c2a0895f023e30341bb45418cf2108c460437784e2302c39583770c1a187c485411f843609c460585270d3617ac47b8afb153a27a41378c630cf2092c00687fd089e0cf418d85410ac618c40c785cb023e03d40868306843709c460587db04362b2c48a88f715f62a7413780f503420c1c08682e895971f6c2b7857504e2302c2938c710c1a2b2c1e685a9089e201c33c88c188422ba40ae800c8fb715bc2ba8271181618cc0be88c118e21f6c30648c19816149c2f88a9d13d219e42b38b05089d086e2ba856f118209c401a863115962bec4f48c63049600341cf821a959715bc2ba8271181631c4306890b079a2ba4227815d12ff108c210800c918309c4605811f11ee030c63887db879a1d7a275c8b5093e2302073c97f07421a8c2758425091e039c318852715961f6c5c088f718e12b961b08ae483f3149c0fc4cb191be294c47043218642002c01183cd038d2f1e3388bc6995f19c4223844b068a32b603e802499530d344124ca18de2138c3704c7d95320d3a4b7c01512dd1f7e3ef8108975317d45d44c19827a0602079c6730ce229943a583cb01e51d0e13b858702d61d0c50489f704960cfc00641ff8d9e07fc3694bff8ae215e406042f789c6093433886ed0b8e116c3468691078e155c2bc828505ee1b825f6cbed078d2eae376868c890f0f2c243474d931a1be41268a6d01261d343484443953a110c60c4b5f879a111a55bc07d11ed28364418afd11011fd650687f512a92ac62718ca894930b043614a0b8d320e420a6c14d08321efa0edc1db035527d647b86c892df10342c683868f3b08cc2c68ab0886f10dc12b470d881227d236fc4c3089516661e283cb0a1514ce2608ab6863f0d8c5da8c7d063e20b4108c56311de084439e4485935e116603e8368882f02340458ca100190ede22c811319250e0e1f88c930226117a1adc249009e31645af433986c6291c5d583e91935093e28f896b03b32ffc2b140db932a2d440468c4c80cf25bc341403d88420d0c22789d10aa1000e41087b508261e2c355843903b2036c1db87290e2a00743a3879d0fe6105c0018067049e0d6c1c187be8007000c01e85330671105e3da841308720edc3d58335065217841ad8067007a00ec3df859909090d6e3da8439076e105c1ad870c878310744038a0b0cf600341a183c10dbd0a7e34f8a48853b0a7c14e4997900601144cb49fd8a5227f2655c2a1113927f618d89fc919b21e4150888891531e2421e88a9066a233263ac07d1521226e44d849f111d318664f89f8985f138c2824b9581222d7e089845a965f220c44288790c2228622e9c41d08be116c08985d2961b044c601461b965e00922e9cc030122112c00484cb069d106e2e98b5e87b7054c2e8841a8707186c28c85e086b70f6c12085e10a361efa157cc91074d05e61ae833f070502de33b867906490226044827d002a02dc568806d02420abc586817906b61182586c2af0112273a157c015055e02245688121002a09f405b806d02f20d6c00a827d01122b440908179185e2c320bcc15d02f200d2586c01504fa022405b8ac580da0032051c27d00ee028c5ca49fb88120e044fd85068daf057412482bb0dad022613e80150af602f40d78089006a0d845868387070a01ec5d683e9067e31f44d440898af609f400a80bd01120444090800d158a0d7403b8387070a0f145cac92918c200920d7c17d044e06ba58ec033005e089c0d789a7060d2c3613e8015158a0e1c1c28127078a030e49480c3004929fe28f856d0a95269636083c90a1d25061f483f50a191de637c86c30d82131e26384ac8133026422e46df8cf22d82350c95b0dbe116a26ec2ad04421de417744958e1e21920a2c1450ce619e433b8c8f0ac218cc2d58b9500690f06290851d0aa205b40b281c707820092224c6fd13490fae418834d8e361a0a152c7e115f9033663a88870d4213741f580cd14fd0a460b6854c819b1bc444283eb0de21bd422484dd054a033416785270c5e10944778495069a250443c887d10f60a84342880f10322084148872107c22b6c58685d114ce220251bc80f0d0525063748888904715bc23743eb89ba1a841f58823146e1b6a411c3eb104613743508abd128200d22a3c5cd0b9e1cb21f5c82307d61bd458e8547006932a631d86da87d7109426e86a107d6116a411c425006613743508823155a2672641c51f036930ce3e5886a9787147c2b4855e928310943508111021a0fac4a049f3978630cc4f94c77828606023a4c0130e9131760628296984314ac401421d8b8a08743234c138a56) (ReplayFast.packedGroup 6 0x19d42138429001a04742bd80170ae6221c33884e3132205c43f485670c1e100c082811113f630941a987d707020fe40c7c19d08fe21220b8c5590932024208ecbb50ac605ec00b410b85761c044db86c318822f2c54d403381e2117c22d811309b2138c0198090808b1a0c4068945008a11a45b588b8808b2c4c4274033910e033c08e857b01e2117c22d8113001201140c7810b0496001c341880f101a20844a2803308be1f6400b845b02260024022818f0496001c08684d118de09b4145814916fa05c401181e306a60e041f384fb09fa00d41d284f7061a083c36582cf04261b4c2b3846d119e14443eb866c80671f6400b845b08be044c08684d1053206543378c6f051609843cd82bb056e064c6278567030227c4019846d077a21741c0419589a20a643ec867b18de149c14582bb03272b7440e88e2823b03c4067845b08be044c0048045031e092c08684d1024e2ed429380170332068c0c98269023a0a6420187d9110e065449484ad16ae1f5c0ce81968333002407880cf08b6117c089810d176a005c0938527008a063c12584d1165609b457481990532047430784030fb22d5c0ca84ad0fae065c0ce88df09d632c20cec46910f9065e42789c7109906562048ac7064e23043418886831f04342b98c4d024e2ed42b280170332064c1c6410b81e2117c067845b0226042c086c51f0ada049a085c007019e03c408681eb032a042c2bd8607079a0f241bf410d821a03c422f80450496116c08980cf031e042c2bd8aa30c06049c097866f04da1afc4e889a50959063e12580070516265a086c009000e03c422f845b0226033c0868017031e15b40ca8197079a2ad20cbc0450496292a0cac1eb02e1063e093851f1769049e1f88c92821b092c13880810216180c2b785ac821703c422f845b0226149c627856702fa1cf207dc35b0ff9012e33c804a81e30d8c067cc35109622d423388a6816315e4383896281471a8c516406d84e202c403680a3001a092460f40a386ca02c403680eb01120204051851d181e149c13880f10c62033c2b3817b001a0e7c05b826681e3149c13880f10abe159c0be819d031e319401a40f1816203ac04480810146147460785a90b56149c13880f104ce19e405b818681e301b4293815d04be193400640b184e2020405180c3078614740758089181e09c4058824b04d1033e2af81950acd02c61388c630fb609a2051c021003e0ae403b83dd0c19020613882bb010206a407880a30be223dc2f9869b024e01dc07d826f18c6092c00681970dd61af407a80b1060e2fe408682e9019e0e8c65140b1844e06840cf859f021602c20cbc3110616089c0d0819f0c92167a078c2bb04e208cc37f89af0e7e03b459240a384e2020404482bb01d6028c60583dd04d2318c63d8c0f049630ac62c80b6815b31642af8c091935028e0758081011201dc44c8c0f00da1b5c00680ad0d6a1bac13881a9057603c462c8427064a0f0c051845e831f05f40cb8a81006903c6036800d04e203c413389d70e4619e462c85670c36269a078c25f0c9902b604080ad05762dd41e7818f01e20f74551418f804a08b434340ad81020aec138818f0ade2a8c10d8673136e0f3c0618025045a0c4418480ad02421c8c4d381a68437063c2b78271010206a415d89e904ce01b40f5815d001a181c63d83cd079e26dc338842a835319dc294852b158a27a20c7c081035207ac0b58607079e063c33789b683530aec138826f04ce01dc33989b7079e009411681b1015a0c420c7c2bb04e206a410d8309044e063c2b08c8f0c79086e0838723123d06a6188830b031e275c2b040818e020aec07582710352086c2ba856f167e0ddc55183cf01021fbc4db421b8e020aec075827104360f3c620826f04d2318c061867718b203b42b1818f0621086e15d8271136626dc33786730fde16240408aa318ae1cfa0d4c701057603ac13885bd049610a44f4826700e201140f588f7135e00941e483cf16ea26dc33781a9043600cc0178227123e0c2210dc21b07e22a3401a8561031e2cda10dc4630436310a0d4c1a902d605242bd8887186a20cc407899b110228d429e851311460cd44584833986a1a023fec679049228ba326c4270cf5186e08a8a8e8b3f149c01a8ca50b3d16b628f858886ef2a8c6398606835b144c44041a98af216b2075c27101d6047c1e683c3079e0ddc0d482bb04ce05740d645ad8df6258a10dc701024a2f8c18541a981d6047c1e683cf06ee299c138821b02f6057429581470352180c2d687c0835315d411981a886ef01d4211844e843703ac08f83cd078606b60068529084210aa08fc27115e624a430d40eb84e20924125811f001a06b41bb80eb06860f3426680c300f6097c10d40eb86ee047c0d6824b049219dc006867904e2299c301823301d60f0c1e78bfb089e01ec12f8c8881d70ddc08f81ad14ce180c11984cd0496092433b800d0cf209c449480c3004a01ec117801906ba2fec2af8ca50c9a03aa1bbc11f035a092c1248677001a19cc33c827112e20ddc5338aa30ffa181c06181eb00f6181c11681b1035200640be835d17f6157c648863d019a0ea21bbc27106860f345518607018607ac03d821a823f19cc13885750af615bc1bb83cd160a20cc08f8aa3018601ec2e948c18fb2203c406899b128a2b74482411f956e))))) (q (q (q (ReplayFast.packedGroup 6 0x6c20e811d139508465de8341115a16c20b9c577132a023c045c08b0659047613d8a650a062952073c577175501365c5811d009a039c1668034809b01344b08b8309b212bc2ce411d884a02343e3404d97060132047c211135101363e68461023a10b40048007088225842bc84d911de26742e38019011e013401a866f02fa327c0d5814902e6008c00f83a715ce126c44482b118662094152c88511062204152887a88c31c1c4bb411d819a1184005832d0af231641cc8c99023911861968579019a0034609817b0ac218f401780911339114e33b824b8492092a220c4b30dee1a7422086f90f4a1a444e5828109d9110637c844108a615ac25e868f0aca0a12229c6f70d3a1b0436281ed18f628b2220c69d0df61b144a8890f145910a6332854487330d944164333806a0234230415b82b62e0c1cc84290dee221419986f914da107443e887910f62194429888b044215ac440833502a611044418b3f16ae2b6c14c825286671be437b833288530e64432885302b610742128933110a21f443c887f1112127c2148b5709b910a649986711756138c376892b09fa26ac1e3c0a9078d0f6e47982ad07b620921ccc21702b50dae2c2836a82b7056c3038968847300c409284e5078d056e33a815b08a61394093857902b6138427284530dc6180a0adc5ab083a1094214820f0cf219d42d68607126229b434982850bb605ec5f7815b0c7a0e640ca415b841e181c349828502f619d420e86790032056c2ed8a6d12621094166823903560e660a48399111221f443f849f110a0ac461988250bbe1f843bd85f1110221a42e88b428c0f15ac2bc8603882210742a2c545110116b601885ac81db03b42f9c107078d17c61568a1e8bbf210c41c849f0f9503b61e380ed025d0e66447883d111a119c1cc45d38d1a1d643484399911e20f44338399112116d631a8637006916ae37685aa8b5b0d9c04884608b571d3c33886ef09dd1446438851110d90dae292836a8b3f05ec49b411d823a18f401887d08acb1614536424b849631640ec455988b6117c2e98113180611322a2c86510a621f441d85df10f5014e029800c8a7b2d54436448785c20c3223ec4870d8108462bb8363042106e62df8a4310561fec3f38a3908820ebc33387f9128a1b541ec891b0f0a135423e81b905260a74475451190d22bf443544fd92b61bb4271872f0aae1182076c3c7004203b45ed44ef927626ac4aa4499825a1c241884479884a26f222ac57f15550af654d82bd17c910ae09686ff04e60aec39f83110f6208c44d78a9b07b9108e45288a309de1dba201c4c314610fce34d89f483b307642af43ef84ee30a21eec2bb07a71c0436543c98d3613d459f89d10ef10ea62c18a6c873f147c13c816b104606c40f3816b0c310e0e1b28c828703002c2928c7886ef147c52e435b8dfa2a6c63f86cb081612b2038c07100190d4e1ba85b486671a644c98c2509c62ac44d58bec864b0c6c127430784f62592167c22105420b5438e89ba81430d8c127409f86160c44102823680d72ff45484039813e028401c806a84c31884311803484bf083c527422788f21aaa10dc5b307de16e210ac6311599083e2148427001907861b383f114d101ce0a1844b16c201ca0edc9ad163d06a628f8a04834f104c233878908721cdc03080590f31068e38487e483432aa45f9846c833f108c210800d0cea0d245d9415b82b6076c599419d86ba0cf41bf4199806a05fc0e286330429065e27283d2832b14ac0bf8aed0ac105c6294836502230e0c22d410b88be0edc22d404b8066147c025805f0ad22fd401280ad083a00ca025c51f0066012c2b7841d008a02b43398143004605b40888b310686042c03a89c302e1042e00681c30215050e5fe8c3a82230444019804b0ada107402286730ade147c011816d0aa20d0c0a1879b02e30a2c1354143804619cc019841d00ea1114006810b028606fc0b88367081e064e01a818f89ca251c0bac1050a0d05c622d8333023b138c54641118066012c20e80450ce6147c2a1854501f6111c5df8075178a0f3c0f0810b001a3164192845b07da0ea2085c1470ab62e5422f404b8a3e00cc20e8b65008a19cc05680f10a3a03ec03a804b09c6257422d8c5906ce059461e89f70046111420785070a0a041437a812e81f7112c5e58bc481e315342a5816d130902b603e84c50895012e01980450ce62d9428f804b001a059450489f7069602b42af856106ce05ec0bf8035081e0a2c272879b024a111428340ad95da2a3431e83f308b5012e28f800b068602b2022c51f149e201c07d403381e2033c0198675084e10a40068887008a15b40b28175171e153400b860f0b7a0e1c1fc864f031d011607880cf0066221c21484270222012c23089e109a213945e8860f0089012e07880cf0066221c33a84270852003408e8573032604442bd8017084a19e4338845502e2050c09e85590122012c0188105051627ec0858353074a0e042dd83f90fae11fc0ca8469192d06564278611108d05c6019845501e2033c4438675084e10a4006811d0ae604442bd84250cf219c42b381710121064e4248469116505c63078017019e00c401781050c7a27ec1a983a507020fe40b8810b1102221423f85d1109a11a445b417185161a0c5958815174a1ffc2de86451109044606780f10066) (q (ReplayFast.packedGroup 6 0x42217ec801063d0b962c1851f12ca0d8c19c8c9b01560fc44e742a38e0e25d2135c0170b06147c19c411d90020472134c46700c61e52132c675041e157c2b0836706a1098e294852b0019094e2e388850c22220a11ec29b04a5085e213845b08be13946034203866a2b620e0c56b14e102de29384791856092c1d18365153e02da0dec611147101a615d832d04cd00f601e816d054611341348343185500f6135803d04dd00060348001037905ce2bb89a90cea05ca0d5c20d17b2196a0ccc99f125d00f633b803d1855064e29285d482c7008c2ff8bb0821b2654046810d08b5038e0b481aa815f070423640a9883a029c02880a9015e13e426084c5124a29a404d8a3b089902be02880a910ca2a4402a86f9111205045cd40a9883a029c054845b08be13940718c030c7902a634680a9083a2c3a054c6910d1a01440538055015e0c6c5148b05115a00841b883c502120bf43658889015205066538884815f0154348868d00a2107405380e7177e111c405857906ce155c2aa836509822ff4261807f050a0e9402482390cf600d435281c1028211b2028c41d014e039c028868d0be2130426180e3160a15541b2855b015e1132071c41d08b6117c2728c03180e0d3c2264051883a029c028845b08be139427c8c03152101460288693083a05c41b38c2b01c62edc548834f04ca00341e28195032626fa071c1711856253c34986f9083a09d407384af09822ff41a7844d04c6099400689bf16ae1a9410185bd10f222146458889119a0ffa028c41d00a2113422385550df2107407383650ab602be615800d0c0619ea028c6f904ea107405380e7160a0c6c01184c1078a0f346158a9100a2003405784e109ca155433d8579047a0b940cc40af883a02b413a892501c6141a053c0a7060e029c5cc89cb042e21e42bc86f9110a039c4408c8b16ae2334177878f10420f1c44440a7842e029c26e81630df21a442e480af0b8e2b6c432887905362ffc3318853110221f44a6887a8b8f039c44540af8df20da426180af0a1e17b45db416389ba085c2bc80a702c51376053896914da2e1c0b1c8851112058c65384be82c720943bd8812814f056c44280e7171615ac4b48a6d0d1a147c088817106ce029c0b1849b09f22ff422e808d097200d447a817f0b7a29e430785c710f2214c5ab84dd1111171e43388510d6221d20b1ca6d02e2056c548805500f201bc0a188f5028316f4054c86517362222053c56b0d262e2c28f817102b604441b3830b014e1a34536896901ce2c544908163027a050411e8a790cf602a40c7891f0333066435240a98a3e24840a0867b02c613e4500845d178e152c07681990c11029e26c899d0152029c283876b1176280464244fd894a1cb217bc02517fa14141e28446820f00c42f940ed8426254a073c0e70dda03b45d5810709c618ec31c84fd179a00d2083c4e30c5a18ac32880350a1a041c0828947157903b637682f704ea271407384e3126603b21e3c5d107c103b637088e901d90bde43286ed132624cc3488bab09fa138c0ad86db0b8e0f1c17b430b9426103a11bc12506160c3c15b8236834f127c0d34003893e000a1afc4e106bd193616c8c868c93008420583cb021101460288bbe89d31c24119840d17cd0b8627482e08c7b130454841278e1231343de812685c30b846224127989a00d41158658811718dc22f845b011a022c09346378cea2394107441786ca0d9c20b4635883a188e27085c68c4321f458f887e890f0494243461b87960d3a08dc0f90235186626a82d90da51836156878a8a931be44c9445184ca05b42a48bfd08a1181e2a680f102da05942164603977e2ff4352816103861cca2feca83001917c613a841d176e02b408485ed878a140a11dc363084a136422d4203838607bc3998203047515f62be89308bab148c006458d974a2f0227dc40f00620f9c4ed43858baa05445a1431f8b1e005c4c98a470aee0d8c1c2831f09f629a2186c233081a16343ce86610bca17d42fe89af1406068c09583f5166e244418645df936217d44a88b090d9605a454d45db89ca02344c845ad8c2e0b5c36840038f6a000c3c445ab8486017412b459d8a5214ac5d6456f8a3a03c22b2c6710cde0d8c08845458dbe130c03c80831132050c47a806e8a07103c1f284e114d106e630881b880e725fc03944ed8cfe00fa24ec00b13f91126232849c885b25fc216436b80160daa103c0cd1115080610382008843109c55941478492051a0b8c42702e10a7e2618448812318bc14f408388422d8203ac9ef0881003603a800c80df01bc0064037806e0032004c0090105001e003809089b7226c448449d882612741988a6a897b131454880e9162112360958b1088c32244209888e885b1314039414782ca051a1fbc80713fe0032196c311065a0c2a1d3c06317350326064800c80e32824038826881c3057c5b340a38bc617bc45d86a30a3a17b405183a1084a13644778493081e038428340a38bde22ec05141458bde22ec351851d028a10b4064897c828b17bc45d86a30a42051400683f70746136c2b5820d194505161d385ef11761a8c28e8521018e15ac0a2867b091a118431889a3191d0e9e21283a688c300d40e28ca2874f17bc45d86a312f90d0615d80810d850cb61028c36859b147c2b7808108dd0ac60758822823b) (ReplayFast.packedGroup 6 0xa61398498804f00945fe898e803b152c2a6834b02be05a421680248003267c00080270332052401488dd003a218c40288cf005603443028b08807711ac49f86888057040c000802911c2004c00e899f054e08fc12a819910c6052c0a78805004e208438786af07721c5446387c904fe12ac02e803a803b0004081802911c2060c00e899f10420b2a014c0290206221a014c99f10420a9c357802915760076009823f0332208415386af0e1e0ee410387bf03ae267c12a8433003a2dca014c19910421c3c0eb82a70d5e0ee400980270f0a267c11f880509da13c412a8abb118e00a4219802a803b0664410870f03ae0a9c35783b9003a13f201dc4a708660c94396402b88ee2dca014c8210e1e040c3c2823f0f7e00fc2cd8c14804f208415386af004e126c4cf8176804f040c3ec88210206010c000863f116a27cc3b68753056a238401382a70d5e1c3c3c2899f047e00a402082590866017401587bf00760a4a021c0271042000431f870f0ba20acc1538ab90d5e1e14009819900ae22e4014804101aa2be404a81350efe1dc2020c8210e1e174415386af07720acc55c8785047e1c5439882070eae1d8c3b987bf02ae0254020804280af06640098821054e2ae43c2899f047e27cc3a9876d012a00ac12a4043826a2c0a015c821056a0a9c357870f0f0a08fc219805d0f7e031407e802a80770b6c16e81cf18b900ae60a84f10282073a013c821054e040c000863f0d5e1c3c1dc82b3133e11c43c584a509d622e4396801300522a2c00ec821054e1abc252870f07721e1411f8297028900063c2899f10420a9c353823f019a021c052870f0d5e0ee449782551576075c38a87310eae1dcc00084db003a2ae404a803b004e03143c5887c804f009c16980431829007645f878b116500064cf8821010e02941f282a70d5e2aec38783b9125e075c00e87f30e5a004c2178b730002225c13f814d0bc1000641082a7014a1abc4cf83e5157608fc38783b9125e075c2178b730e621dcc3b187150e8e095402a814900261e1455c85d10002025423b80570f7e11ac04b802b065a1b743414095854e08fc1498af903f6010a02bc8210e1e267c1f2892f03ae0a9c3578abb047e0ee42178b73002611dc3df8137017e0a9c4cf8821014a0f94387892f03ae1abc55d8785047e0ee438a87470e621dcc12a842f1572000402b83190ec600ac34088190e4220543d189810ba223fc3b280550292004c18a8b97065a08845d382f505a20254476432d91260cb4446431990421c3c4cf892f03ae0a9c3578abb07721cc43b1802b06322d8a1f2c821054e040c35780cd133e08fc12a805507fd051610387be814b040c043814510420a9c46c86f5019a138c1a488d30b821acc24d84eb083a116c617844706ea0f9405243ff89362a4427543498d3e1bd43fa41458dea0ffc57b8ad7133e0a9c11f88210692095402a80cd02890ffe4cf82a7047e20841a4825500aa03341ff81458d5e126c548814487ff0b7c37a87b88693033404382a710422ae445f8013133e24bc13fc821054e1c3c35784a504fe151a192cbbb0f7d09fe1dc8785054e08fc13f82970f7d021e410870f0f762bc42de808684ff146c2e7827e85c30b84093427f8f0a2c6c2cd827e852f11dc20c813515f109fe05f8296829b004c4cf82a7047e289c200814c8207039c081420783ae312401541038206222a0d0c1a10206208415380e7118a1e2c45c41a1840e040e081899f10422dda0a0c027018904e615388210e1e16f44cf856b0a3e2c5a081c103027205044e488ae828304e4081899f10422c6445985710d2e1f3c0d0413982061c1c4cf88210272050458c8695036715c4442414182061c1c4cf8139167220840d9857102821c3a0d9c70716720a9c11f869714e904e6153823f04fe0a0449782550342052403188450ad6147c4fb89b50365040e081899f10420a9c11f824d111e04e412a880500c621541a4883c8273267c41082a711262c8c28f813883672484005832483430a9c11f8255125e09344028b211511040e3c2882111e20b542de8c150366040c1ff853115e215c4293861f07be11b40d083bd0e06195a1ffc1030c7e2084510878505aa13c406a88f1077216f411f8b7f133e24bc39881490fe217842c98b4115e1040e4108a210f0a0b5427880d511e20ee460a823f16fe267c153825500761cc439487630ee61d4c44288f3151604d40ab8a2101aa0b544428103174e010c3c680270c2e2514062847514310fc62ba8a56810f267c04343498af2162c34b88850ba212fa015c53500550cb61a4844d0ebe19d424d832d0aa10c5618a8414875f1c04503430f84561c240968499061e27443b3401f8046007c26743a999521aaa1cbc2a100cd0cbe52d89350226001a17ec32714fd0b9628b826b848a1d020ffc1e901de0092050c0a105f905ce2e886ab103e251441287b70d9e1b4c0ff861501fa23ac3d48173075e0cbc1cb4173943610fc01d8b4e814326d40b980a1050a2b52050c0a102e609aa0a2c8bd093e22c2050c583075214845ab80a102ca15342de8145110a222443c8853119a28cc31040a18b0602820b9c2e50a42160c0b983630bb618c462a408f8aee10740474367980230aa1a8c2350046068219cc8250fc22cf201ec07b00790c7e205831e865b16f4359431f8982))) (q (ReplayFast.packedGroup 6 0x16404b8663169e0bcc18b817280b7127c2098933066a016c21c8467109103de24f893301460bfa02dc335093e104c499804d01ce222c54385d117ae119c58f8a1b104a209c40f89610fc21edc3ff8945106e10fc57085ad0c320e1452183fb07ae1cd4475872900b62d3a051c0a312662212051c04d014215ac2178933058e0e041278b4b02920c1c07380a3111502d641e84671119028e43d883b10a60b3c43c4009801212e2026c0b50e0e2bfc05a870712ee24cc02680a1085e039c051888a816b03dc38180b50ba503de432804d0142029c4428881107617441d340b581420bd2051c42900c70304432404d8afa039c21780a30546221456980a106d61614053815b009a21fc445851f02e204440c8860f0aba018c05a8bdf12cd018e24f80f7104a1dec432883b0376018a07bca591659018e24f841300c605fc156860d175e2db45298825104e19ac121824105ae0b6426987b70fd623ac3c4843f0e22119c18988a501ee228a0bfc88d112e22542e0846703b5013602680a38ad602844b48931014e05fa026c42f0ad6028405182a3034224c44328901009a06ec47384be834315ac49881a08323147c2b581cd12d606445a541a1885e0a8c24480a10146039c4458253034220bc55341a1885e1a9c41081a114e5070611d887e8377199c43c883b055a2872050c223136a10bc11d887f01ce028444584890f1620a439081bb03822a944c141c1837610bc11d887f01ce0284244878b104a1dec11f808b143a20ea0ddc42f01ce2194050c58f014106be0d780348147147c05182dd150a07020dbcb6f18f901d64448075037606dc12241b98fbe0f1427d41b790ca1be434880e70df20f24220887f11160b5413c888310a606e40db424591121bdc44241bb911229bc444830f0dee02a4073888b062a29b41268bff0af210a203ac889061e06ec03a81b794de220203ac2750a621bdc054887d062a20ec03a887f08261bdc4c686f9036e229443488a3047e25dc42b8a17086906de37c897701ce01d443f85310dee2634129888b062a29b42148bff08ce104c298886f0a7a2d4c28889270f2a1f741238061036d06ee18a86f9107a06ec2208bf70e9a219a0ddc26903760c920dbc9130e8216842d1824507260e3c0db41bb8df20f2444a86f704a6039c43f8315107a225c446888b0a6216fc289831908c2223c38c84670f2a1f7402c8061122606f448d8393071e06ec0dbc1b711f50c6629886f7015109a643f8315107a1bdc44b888d10ce0c6444a83250a6216fc28982690152223a192cb2314d909a620982688633219c3a6883c862b1bdc053430f8a922222186c2810e0e2ffc34a42f59266029a106ca5b148e15dc64e417f850a2592070c693003213842728035041a327c0bf8147050a30b40704209841231da124c24916690b7605186a30b190b6e15d80810d910b4e5e9897085a30d842028386828315cc31281410cbd0b2e30a88ea858f0b1c1838018858f16141cf42b589ea131c59440b382462f74059405d8ad201720b1c727180901fe010834b02c601fc22742b3821204bc59d870a854f25441e9429796a2296c49a85730c4e0eda149c48508050a462fd86ca83c307840bd817d0e7a00d45ef8924851f1e9c394427f888625fa130c59d08950966006844a807b01ec01e89e712fd0956125867a846f0aec36642278ebe113454e8c6d12fd085e2948bfa83cf0aec04083410d9619cc265811e8137117454b809a81c7079c07142158c4a2faa109c07d032631ac01242078cea2d6c4bf420580f203d2027c113009d07ee29185251589075e06f8b72839f070c01241b183d6252a0c1caf10d5505162b9856482432ff4656844a817f02fc22340db97fa32ba05fc649069d02d610a82c6813f048404680b4813b036c1b187d508be14ac25c4069857601a404f81830ce62922044c8b911ba233c24f8810803f08ec43f801f017e222404e80670532066443e84130d0620344a2880f0f56004c26884e309020514445401f90fe02fc4448273013a019c14c81990d0604b404481b1003e073c22b867d033f067c44241cf881a13fc04f41b1825a02fc444868311fa142444286f5033f11ec44541998086135a04ec0bf111208ec43f849f013a21f205fc0bf0ce61c04195819882e7127c20985d1044e1aac40f89450f2e28fc0b98480833330ac1ae808906ce04b4124867704e606642b381810bf21f0a0ccc12d04e625040cc82130b290666096808904e600d411b811518ca0df428641838622079c04f4177825a05dc47e4043985619e403d804282ef103422b830f0e7902fe096808904e61c0405f806880e330ac0384169883a2d920afc5ff091a22620abc2330aea177a0a7c231153505361b1857b0c6e23ba045c57b06c6022a0a5c4f3182104f6138858102d608cc0d88a0912520ae42fb89230aa6148c1c68347158a0062085c56d0a3e0d8c4d4856306fe27dc09e83e9041e042a0a2c28f0da505062b98c6113f219bc1028972821b083c1b1810c826f17d44a88402826b19d4309820e820713040f940fd833e2d9206ac4e9061a17ec4a840c58bfe0f7205fc2bd11f9029619e8446812b0d9410b408795e20ea202ec5e31742149c30f8aa908da0efc5f983de80af077c54d4043867a1132020c521052100fe615811e8057049428082610f05) (q (ReplayFast.packedGroup 6 0x23601a81c5047900262c3801515a2023405d8035001203bc58e408d811a2b42151c2a30b610d0628f89de86730a3c16b400996f200220dfc9490ce20e420a3c00d015a051c0df814284d719c440d408584d60212159c2ad056600920a7c3910cde1c24206857f08aa19840a782a6865b15a409340c7818e089a192c45b06430c8c5d1431f857a117207ec4c3072203f415342e18ad20b8218ec51f0ad212742a543198a460d0c2a543178516293a18ac5c50b861ca2045c57301150c4e16b8acf05b10c3e295852900dd033631786e909ce03343dc404d8a3e0132186c28506550c1e009879285eb10742ac42ed8a420f0216fc4710d490b7623883a485b711c41d542d9892e21fa16bc48f10fd0b4e249887e8197032c43f40c9819221fa168c4b710fd0b3e25d887e818f031c43f42c789be21fa15ec4d910fd0ace25a887e856312cc43f42ad896221fa152c4af10fd0a8e1d0887e852b0e8c43f428f873a21fa145c42510fd0a2620f887e850b1a7443f42838d4621fa0dcc52900160d940ec409d945206e2045c08b01390086010831e850300842464045883a01120bfc20b15b90456232817e820f0454083427b8e020af213cc20b15bd09d61058aa6814f09cc05342698ae60b42130c51f056109662948b0084a71bd424340d58e020352127c62715c9092e1df8320818709c406141798ada05e2122c52712bd08f62938ca2812b09dc04a40418bde01020a3c525028d08ee295859e8467147c411422b86360d4a113c49110fd088e25c845e803b0074159421f803a2e72106c01d118100ce00e8032819f0074067404b803a012a105c01d0fb107ee00e8c1683e7007452641e1803a16da0edc01d0515073600e870a8397007443041bb803a234a0d9c01d0511069e00e88868343007446c4199803a22d20cac01d10e5064600e88ca831700742c8405192fe0034028861b08990126024867a82ff0cd453540cd8d3e0334293820a82eb1c5c3fb414b9942052c316803480c311a421c843b00c2169a0b9c01d0e1606e208cc0cd10fd013e22d804f08bd013633b804c81b31e4441880d905e6262430c811882b70fd41f4850682830f3c5af413985aa2434176875511fe072c14a41338a2a0d6208ec5cf055229ea08bc0f905e5044e124897f1861041620686f1028102964bf80a500a1040e195866f175103f63388c3881f707cc15340f78e122b0415340e78b46169428c83b107b20a3c1ca40e38e12101c2058035125227b416f822b0915038611982710611031637a84ee816f009454d80c4816b296c49a8b0d152102a64bf897b00a1029e096810314aa24a462381990035028e1198498812b05ac0518742811f09c40534075804212f2039c61f0cb5016e089817480a325fc12c403798560fda00ec0e7003a15ac0398933015100764998073006e00c402d801d016e21f420e809509ca01444b380ad1856147c303830b020a15bc0a180fb0a0e1114642401d803a016c03a82850d2501d601b89690e0e26d42b88238806f24cc442801d10a6023c4328075006e20244404037939200da047c275006f24cc00e805b00ea00dc43e8073012a107405486230ad6147c4b28035050a092c05686070ade114407d8195001901ce03a803710fa016c00e8017041900762bc8075006e21f4499868d003a01cc20e808f14b624d427c826080e701d401b80a910f9007603a803710fa25842bc89691266016c07e851f0032007404a841d0c4607840718bfd00d601cc070809a80b703dc02d868b0e7603dc08b8865016a21e4382888506f2222c02d868b0fc62224429856b1102174418683390929045e0738b83023902d607b805b0d161cec07b805b0d162594429805b110202d444483db0365016e02d8692816b214c07b86f711020934175888504421b9405a40f7939621942e4885315fe21e434680750ae222142b583db1101039e43e80b7806e01d205ac15310f221945ab8adb0479016e141885304f62194140887914da2224498888507b622045d5805b111502c62fa8b9f0ad205b41ad40a782d611bc2c4854f0b7a0f3433c867318561cac19f8343063a01540238a29092e0b6c058888910fa033c0ed887e814707ec1c640a1913201e41134097825a130c0818c53184e0b4a02dc139031500de0508933014e00da026c52b0a522b146104037814600dc43f85290a4e19d43378623133a13645564037816e028c2938af1009a02842178b1f104a209c41487b70ffe1c8401b805b0fd900de073888b1266028c29380b715e22c7c41387ff104a1da43db849f082614ac2948037009a028421c80f71142211405a8329012d03de05b80a30a4e2bc458f88250f6e20a439088270ffe013402dc27500b502de28f80a3809a09d405140b584ea0132051c933009a1a9c21780a3016a21fc4b080b701ee2094466881c81ef24cc05082a4816b01340508933014e028c353842f01ce222c209849f01ee209441388290f6e1da43ff872100b622843f68845087222a41948059012f258446488931142216c389800f1376291409981a70e222d243b2861711d9016e24f84131266028402d888d112e02d4543405b814224cc02680e71116258402d883f114a215c2e882211486192c08b86170c2a025c19b83fd0f5a1ebc39a88ff05b2087a04bc221093e104c21c843f1436) (ReplayFast.packedGroup 6 0x6fc1a5807511320a9a05fc4c3083a111c1b4800b0e020ebc05a8327083a02fc04d84d1041a1a0205fc12d061e143c1b8850306ea0dec088409b8c6a107452d809a816b130c016841d0986002c1ee8141088e02d40c7402180160e4433880fd00421512005c00b0d32308c47486e909c61b1c558828701da0b8c4c88106812314843178091046616cc10487e915ea0c8c54280be82130ad426484f48207187c5f540b1992a298a042c33106520214394409982a6104c28986810e92203c120824313361ed40aa853b0b4e019620984a100c9015e37e801185620a2c15e82d88017069c008800b0d36179430f85270b661bf45ae8057167d002e5ab801111161bf400581030bea2e7c2b4851f06ee02c40a4834108fa19c40a2887901321a04407899f03e102660678111013208ac63041038206002c0848adb044a220443e888310f6144c4e641098206002c1958673028a220443e888310f6104c2898465128604544f283070d02052423a8055101e2034136899b0f0a251414c8a230b2e09d2081c6fd050a0c34158828b057a01e41928a990521035e3da899b044a21ec440887d1106219419a85130826119421e853b04a22732058c1030161004606b8011021214842f5869b171e15b41b1810b0c622d340b880d9068e0b745d2410981ae0044018cb8f0ada0d8c28f85630222326c107813500622784003860111322a6c094815a81af035c0d340ff81fe099a06bc0d710f1036614582bd08b5035e445801100162214341880d128a2d5c13c827509a22204341880d128a1c6c3078013131216b407c88ef05161864151887d10a6035c110846901b103fe0b38a9a81f30d8c329873d029903be23f88c312b20cdc47c40118022069a05fcc2b13a6097a02cc28b063d0046445887905aa004c05f800b00222da429085eb0d36183c2d885b3150a2e140ee813f15362e3412f82cb04b605ba008c01100262da2008c885001621f44408683101a2514077887b002620344a280f910321c8440a87a3101e266c30a82f300b21e843cf801080b3190c320836d0266288a008c725101a251400988190e4220543d1880f0f6a266c08b833508ca190c320822106e6288c334801100b22d3a06bc4130d062064390880f0f6a03fc14e821905e2128406b89d481ff104c19b8bce81df185430b82a30e6a21ec34188190e42203c4cd8465066a03bc209844901ba23fc20d8787168503be009875c81d305d430e40bf9106222c1058885034e02fc1f58422817f184400580e9111e1a1405f880c81d3184407486bb0d0903a61f58a62817f251413a40a1850a01e615e82b105160b5a037c87b110a220c57e887c808726bc26186df088e03a4456850f0636193c41640218a860282005c00b0d321ba420e84e30d41002e261800b004202fc02186fd053e10342878129024626bc201898704d620d41628a9303be07a419e86df14a2197403785cb0e65010e05f802100f2010c0d3407989862a445db833d00de01e407f80250d3623dc29781c30b72086c16e82bd14b5010e2618043017f069c05f80210016130c548886500162b6c02a8079135e100c14c8184817f069c01084c3001610745488bb700f202fc34d83f311ee2a6416281df01de020c29085b904360b7420782bd0a0e2fa416940ef977a2c2c2dc40bf89862a4402a800b15b6042401084c316ae002c5db83271522015410580bf06960fac20e827909a218d42078c8d08b902fe56d81e10d060614406829b18d225143b788948043069c010800b06d2015456d834d106204245a3827880872ee45db83270f660fac5a38b2e8043010c37e84c306d2008405f85f50d9607fc5cf40bf883a130c22386fd028e02fa021c1a70986010c097869b083a0da42238163171a14842f58083069603bc01281df0b72086c16e4163883a111c005816301de06da0b1c41d088e1a6c0b1412f80162b6c1b4805507d604bc084c87702122272097c41d165e18d4268809a82130a6c0c2404380160a2414284c306d20af45c882d28017010c25684cb005a010c00584ad0d36132c1b5409d84c619ea005c043095a002c1a9809c801712b426582c305820d14013840901520a24084800b0d7e0f4416d83ed006204bc299409d808612b4265841d06d2097413184470cf61adc04e40f185ba16ea021c0f1032601ec0218b7b03362a7413f8161089a0cf425c8934833700b40c9c0f1098602d2078c4c301e1063e0a3834e81e303c422c83f281e32c9c0d3802d083a0da4149807d088e0c9c078819305ea0c6c1a783c5031e3014268820d0d05064e01680f1083a111c0b1c6c9115a051e18d82f481e31074223836900fa0a4c0c9808302862264078834b185605b436481fb04ce140c0cd818f028e058a1acc07b06b10de60548024824317ec090436b883a2a0c054435b883a111c1938ad886b30d143af43538dfa00820fec4c30b7a069c11f87010d960a640fe818484470d8c3148573081a0e643298aeb04ca0e1c1118016862305b4173c551145209b210bc33d042d0b6614286c10d8a07b416b82e705a50ab628f856d06c60762015c2ad056624a411885e900560c4211ec283052a14b42d841c78a5629f2046c23d051e071c16c82d7021e0232165c51f14bd0a8e30b82ca847b149c31882a281771c0434386cb045a2a6a04cc73d0131)))) (q (q (ReplayFast.packedGroup 6 0x1ec04d802d0e96027c24d83cb03062c2c2da809c8007000c42040a7875202661f08098800f000460d80ad014e1bcc271895d07760bdc15b823104a6038c0a58c05000e0be4401409b800209cc04d40b9800204b413980b881eb0a54615406980020a94144812b057201f407a844f049201a2060c47b1109024e000863f012609cc0bb887b018221f207ec0ed02b2062207dc0a5000103de25482ab0d5d00ae00082bd0e1204b4139802b0a1103ce000816702ba2ff41bc40678556019a077c00100f600b416782d1018503b6126800081bb031433886f509c618d422d8239006a247462f40d78bae0fec1d483b5007503562b6810d171e0d8c508863915ee0cca068c5d90c8e074c35640cf85160ce2066c40d06c6053461f40c188ca000a05fc1250e12103449c40598516016205dc28b0382033c02cc111082e016205bc2cf0049001600282de816b00140b940a1800a320200ec005003902760028210813700140794099800a226a04bc0051199022e00288d48103001429f407f800a133203cc005039901d6002860a80c3189437983f08043149c30f85b30ae61034010865b04022f6202bc57502e2187c1ef8245038e310c39e8bdf08b9010e2ba840d033a08ec02180f880ab15cc2068388808724d45ef8c4c8053004c235800f005100e62068573035500c606f853916b207545b94029902e1d44406894511fe1cb43ad8745023600e2010c40d031900060d388650d06203c000800a8007004c3408003101d00462ed857301163134132400b91120016105801100161c04010802901360014005802100520afc15d8391141619cc337803100862a6c35c8310808700a4005800514160afc38080210062057c1ee40298016008415d8005072219cc33785f5029e0f7454d823102da00a41734021801600140218021026e01d2010c00500860084261800b072219c4337801100fd010e040800b000a17d40a7801100860c7450083768087002c021812d000a17d407d4043802206cc02180050bea002c3808a0b17aa2a6c13d8231024a1404184876705d1010e00580050bea0a9c20587010d9615a456486610e7a0c0407b4005834e010c002805700aa220202bc32b0ce2002c15d84c30806314c09040558022214c021800500161c04084842b01da015424d8a9b039200cc06e8681101a0b944418681101e1ed43a4824700c101560218005001610ac07683dd135e04ac02b80dd00a9015e47e80ce80ab010c002800b135e03442de870102121a04407880d13360b9407e866b048e14e429b81510b4e21f2021c1a70016010c2618011000a25c404b866f0ce2015442d8845088e0c9c14b88a105ea11ac53b83570e3d01560088043001600144b88671098621945488055088e2b6c19388530016054c12b877d121207f4550404380ae001402180cd00f1010e02b8005032206640ca821f008600140d08011039606ec53087dd122606f41c580990826028204cc0110396298451e87dc80af002c4c681a700ae004442988811106219443e823f0826054c28980b7013101e60f98011810201e4008800b0dfe055a03cc00b0dfe0aec13880e10e7e0bec4cc89af0ce603fc365404380f2222a008c0810aea002c37f80d50022130c20e8043125a102c153401190fa069c040800b01aa027437f801110f61a1406b880e813b002c37f861f0bca0fc2040c005034d018643e8061107500160028079927a002a034c3430191019614585270cf600246154063883a0272027c28b052a28aa004c365009d0016445800500c601d40058701057e002403c812d00ca00c400980c105921194434406580d2002a004c06300ea002c1c886730e02019403c812d04fa02d4287850901020f9c00440b580162f5435c80ba8103002c13e812d072219cc03280750cde1c04287850905020f9c44c840f06160dc42a881a5179227aa03cc0630016001403a82bf0062033a03ac00b072219c438084c3037e01d2034c27300d1018e005898d00f200140098081016a018a05bc7410fba1ddc21b853a816b002c3808033013709cc0968068810301e400984c3083a111c19380b5110a1b9c0608b4480f3002c4c680050102004c04d8079050a2b6c05b4079800a026c040801315b601e405bc87d08261a0c441880f035a1efa03cc00b0e020ac403c82bd01b214141de832081370014040800b0e02130c20e8369088e0c9c4ec820d09a204ec04d408180161c0415d81e7010200ca032c00b05762e22002c88b001603bc1c88285057e02fc0098031016e08fc4428681101e205440687b5133e1ffc4a2887d02fe104c03284d309aa1efc4bc87390e6a220c43d861116361dbc28d8315000a16ac224864703a22c1a05bc0ef00160e4414280bf110a219405b80dd882621f205bc0ef00160afc0188391050a02fc0838681102a20343ff894510fa05fc26980b710a6004c441887b0c2208743b78449160d02de00580d101ba02dc44c832702da2e4a083c2cd001503be077898d001503be4458881017e1a044068945101e266c077841102fe1344477806e81df03bc56d80fd8e92220a077c881017e2214577880f101a251443e80ed02fe13540774081810202ea077c99b002625e40098883183a283430880ee81db002c14282b1046d01d603a81431132314205fc4c300161c0420e8447017e) (q (ReplayFast.packedGroup 6 0x1440048062803732a4217801515e2060c3568017802a2bc444188810d06203c4cd85130061005601d862f003600540088683101e208417f849b002e149c4408027014e1a7c04e85410f8100ee00880150036005c341880f10420bfc24d849f004200de000841d005a2a4405a8446803700543dd863f002e164c0098b570d06203440c89450e4221e444582751312186407481f7012e0bba00ac349003600dc0008015003600440c584530d0620543d180170a4e107433d809b110a04441ab803b119e22ac431884f102211ac0988b96807703043414015803600541a480378d0601c400b4015800209c420e80110036149c341880f1042005434f87c1013e27040048036802b004400d8683002e221401a849b002a0ea201ac001083a02b4079863504e200b422380190bda065c01a817d18b5006e00b801b002221f4000849f08261a0c40787b5012600cc43d8a41110100ae076880f1042004424f84a50946227c45c88af0056216200dc00100362afc2f4803980fa01aa00dcca9002200e435782990002187c384801b17fa08c4069839b09ee01441b28a688073004424d801b8002006c20e861f0a4e18d45488447177a11b410481f90ace0964582800d078a065c0e2402b8bba00a200fc001083a149c4e085b3006e082412c401b883a015a00bc01700221a0c407882100360bfc24d811900f20a0c14582bd05ae0f8c282401b802e004434188150f46203c41082830516007c2de86ab093600ac01c82bd00360b4a01cc0010b7a1aac24d802b0d5a0a64050828b050601b415e82d3019e011c061402b80020a0c0168064803f0004145801700220a0c293801f0316095200dc001057a006c145802b00660cec2318357007100ae0008273025a241c05c401f8022149c00f802b00020a2c1418527036900ae141804f04960d5200fc00105160a0c29380ef004619ec004803e802f005c341880f1042187c145801f0b7a025c356401f80020a0c293823d0369005e008801f002e1a0c40a87a3008216f455f83a90056126c15e887d10f6214c440883b03460cd41fc803a8083000400f80170c3e0a0c29385b10b6608f41478b7d0412159c1ab8041006600e2020c001125209cc1378ac500ee073a01cc87d10f6214c44087c51075007e000828b0c3e0a0c29385751316071c1ef8399188630ac5ef80cb0092014a00bc0010516187c1418527150600dc12c8399052a15d410489188023000400f8039008204640b48011002e03540258681101e20840728055893e21f2020c001023215b428f862f0d3e01045618af50abe27c41b0835d01e100e60008039003e15b428f801700220d8c5c78c9b07d20fd42108c2b03820014527825f0c6e28240ed89cf01560e1a01cc001003e15b428f801706c62e3c2b18633189e00e41b38c190352176c0ed403980022e3c1b1856d0a3e08cc53386370b520cfc0c340278ba2221200fc017002221e44408683101e20841e38884802f005c06284e317c1005e00081c1002e16f4008801f004e00cc340880f104200e435540278002007c00b85bd004d005e000801100aa005c03980330d02203c3da882103820084209849f03060bf421c40758c2228fc3b7828d01cd01ce00b816915e20154013c001065e03ec05240178002015429381c1002e00cc340802700020044038856d0a9a0594156407181820222013c57b06c608ec1078110802f070402a8071002e00041b18a5b083a24d41af870d0e7a13940568027180e0b7431980ae80e300042bd80710cf230ac056802706ba085c41680f3056e08b42d781ee80e300042bd82710a4e047c57984c1068a102405480f307a205ec63381c680470a24141852700460b440464055803e000201cc49f004322e423d88b2802b174423d88ce802302fc008862501f20412008c001017e10340108015007216f40088033002e076c3408a7b101e0a645b8807100aa0702038c0010ae618140bc8070807300042b9801506ce008405f8039002200cc0ed8681101e070400280551412097a02ac82115e202644dc40438002147c5fa4039881a15cc293861f00e60f7c01c8c9f06a100560008021017e15cc02185bd16e200540198681101e208402a86aa802b0004206809504ee00541178389079a01d2021c001004202fc1198b7115e2010c0198681101e20844dc805581320702021c001081a15cc13b801512de02f4134835d019a2b140594021800202fc206857302d206746158043004201ec03f80db002e076c02a8345036201d206dc00101b607ac0f68b7a81b700045fe8359004901ee05f8043004205a4578857316ae01ec00b8363090501ee000840d0ae60674615801300f6196c62681230212036c07dc49b0751036e00080fb0a0e058426880db16f50426000812317fa0d64283802509a2043c10280db8532271c445407b800201ec2068573033a30ac5f88bfd046a283c07d4021800210342b9819d18560424085802100e6036c0f281e303f5042e000861f0a4e10342b9819d0bce2afc05681f9049e0b744d1410980020a2414180ad157e0082066cc4d045200d2063c2b3058e031a05fc001003e15cc05f80cd04461cf202dc7bb0b7a0b84578401d8002257420e80ad0286008c281810901ca126c02d801c8213000434f82ec820f1a0c4b6881c81ff0e5c44b409f8002) (ReplayFast.packedGroup 5 0x5401783a909360032014c011002a037400080ed000600ac0258011002a09843408027085e0bac018801f11ae11ec45288d110be21242e78029094a019a018c001005600bc1a1834b185600345fe8a2911b500365488001069624a41a18c2b00fa003401281650736099c1828303162100be000820712ae2ff4223402b800209cc01e40278002004400a800304c210bc14482a500d22994341880f1042009c2de83a90d5a00ac1e6802e80570a241528446804f000414482a514ca000c008801504c21a0c407882100d210bc225802b004e274c1d486ad069600be01281c903ae214c41d888501ae21ea013c015054a009c480402b80020a94041800c804f0004144828306260a542fe401f8bae1734468401b8c5e1a7c00f401980020a244ab8213016e113a00ac001000600442b480150702009c000801b0ad2147c37980190429009e00080110006001c01380050ad200541c08001003615a428f820f07060762013c001000600442b480150702001c01583a90936006c2b4851f057a06e40188027044e0324302402b802a004400185690a3e16f42a58a85004f15a428f854b00861c2419682c7024a031c2cc8024803700042b4851f0466023c0b5813d07de181200cc181005e038c63040158002000c02f89290ad2010c012807d049225fc00a805b0752126c22540158002000c00a805f125215a4021802500fa09244bf80070a3e001400c85bd0752126c2278343036900660008015000e001402f89290ad2010c012807d04920c6400bcc2b04bd0056000805f125215a4021802500fa09244bf8009859e112a003c569008601744f881028007000c003801515e21a0c1d4880f0936266c41086ad152a0f841ad8892800f001c001c0030232005457880550751001e001801101ba000c003800101d60182001c01515e200440098003020e1a0c1d480df101e205440688210ffe25140048081152a005c36c8611147e10bc04580d10c8a11cc1d940098006005400480110d06203c4cd806f110100260048289085e000c00a8011020e0aa457883a9093600d40eb818b02e2111c1d6834e800700540088003003628dc00bcaf1133620843568a95054222344498203111d000e000801505d60064341801b010e18fc0138033002e00ac0014017802a021c00a8af10d06203c41086ad1336004400b887b11020cd455740318e1206e4157840b0786142c0928126804f00040438273009a024c24d8059057a195200cc0010aea09c400a8af100221a0c40788210d5a0a6438480a3188e038400c81250e4606ba00dc01b0013005457883a90002126c00a8005002210744e0802d1522))) (q (ReplayFast.packedGroup 4 0x83c1c18110801f000c00880090ad2147c00a80bb002e016453d8681101e208435580df102a1e8c4c080110006001c0068a95101a18fc298801307c204744468855107a223c00784a711fe1cb43ba87af0ec20dbc07e84310a36021200bc0010ad2010c28f823314ce05ac3028a851242031c6268398802b00040018011001215a41c0800d0a3e16f405d8681101a25145ab888b00020ddc11985690a3e245c30781d917d608ac4ee8180801300540188008802b000400185690086017c012807d002a32a400086ad0532044a00ac001000615a40048007000a16f4584831902ca005a004c015001200340088683101e2084072849b006d0026000828900060064004851c803300041418003004600641a18c2b062d00560008289000615a4021805f004a002603e8008801b003400a8683101e208401481190692240402a86aa805300540148031833e1a0a014c88b00260054341880f104200c435586ad005e0aa44428029110500c600a8901005f000c141800105160e0c06c402b80020a0c14582bd062e03d416b402981be20344a2880f0fce01d2013c0010d3e0242006c0150022037400680030056009c0148005008a0002014c001000616f41d4849b18ea1472006c011002a03740018027001a0004002802b0089003601480030022) (q (ReplayFast.packedGroup 3 0xc00886ab09360004016801c801f00040048005000616f4119801b1201002600080050006147c00885690c4a08545e1800907022d2c0b585f91941002600080030ad2010c02f8039004900160068009000a1a0c4078821001e00843c58cab00120014341800f0042127c006847b01fd003e00180050d0620344a288150ffe203c410800d0026003c36c86ab0d5a1e0424d802b152a18443b78a3f144a04041ea81f50fa5003e00480050d062064390880d128a203c3c28821001a004c01780e50102007c35480b101ee268416a82ef0c9a04e4178400781321aaa002c011000600242b48007001e001400083810a3e) (ReplayFast.packedGroup 1 0x34e002c0068003000a046400480010d06203c41080070b7a009c48040019952003c0048005001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2450347 : (runProg 6 (evenMask 217) (s2450347,get4 s2450347 0) p2450347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h29 h52 h58 h61 h64 h91 h107 h108 h112 h115 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2450347 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1139 71),(R (R Z2036 u8 8) u48 48),Z2797⟩,⟨⟨(R Z469 u66 66),(R (R Z4070 u27 27) u91 91),(R Z469 u66 66),(R Z469 u66 66)⟩,Z1420,(R Z2299 u61 61),(R (R (R Z3073 u52 52) u58 58) u64 64)⟩,⟨(R u7 Z706 7),Z1627,(R u112 Z2476 112),(R u112 Z3306 112)⟩,⟨(R (R Z945 u67 67) u91 91),(R Z1847 u108 108),Z2686,Z3570⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3874,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1181,(R u121 Z2098 121),Z2835⟩,⟨⟨(R Z553 u28 28),Z4106,(R Z553 u28 28),(R Z553 u28 28)⟩,(R u29 Z1485 29),Z2336,(R u121 Z3143 121)⟩,⟨Z771,(R u65 Z1676 65),(R u121 Z2519 121),Z3339⟩,⟨Z990,Z1892,(R Z2721 u61 61),Z3644⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4021,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1225 57),(R Z2143 u58 58),Z2863⟩,⟨⟨(R u29 Z596 29),Z4137,(R u29 Z596 29),(R u29 Z596 29)⟩,Z1525,(R u112 Z2366 112),(R Z3205 u122 122)⟩,⟨(R u65 Z826 65),Z1724,Z2573,Z3408⟩,⟨Z1034,(R u70 Z1940 70),Z2755,Z3735⟩⟩,⟨⟨⟨Z434,Z4045,Z434,Z434⟩,Z1306,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2911⟩,⟨⟨(R u70 Z661 70),Z4166,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1570,(R u112 (R u107 Z2413 107) 112),(R Z3262 u123 123)⟩,⟨Z876,(R u115 Z1778 115),(R (R u115 Z2642 115) u123 123),Z3491⟩,⟨(R u70 Z1093 70),(R u7 Z1978 7),Z2776,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3839,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1148 71),(R u112 Z2048 112),Z2803⟩,⟨⟨Z501,(R (R Z4075 u27 27) u91 91),Z501,Z501⟩,(R Z1425 u91 91),Z2304,(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R u71 Z721 71),Z1635,(R u112 (R Z2484 u108 108) 112),(R u112 Z3310 112)⟩,⟨(R (R Z975 u28 28) u52 52),(R Z1851 u108 108),Z2690,Z3596⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3879,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1196,(R u121 (R u107 Z2106 107) 121),(R u115 Z2839 115)⟩,⟨⟨Z559,Z4111,Z559,Z559⟩,(R u29 Z1490 29),Z2348,Z3178⟩,⟨(R u112 Z778 112),Z1695,(R u121 (R u115 Z2528 115) 121),Z3372⟩,⟨Z999,(R Z1902 u69 69),Z2728,Z3663⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4028,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1251 121),(R Z2165 u108 108),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z613,Z4149,Z613,Z613⟩,(R Z1530 u93 93),(R u112 Z2371 112),(R Z3209 u122 122)⟩,⟨Z845,Z1733,Z2586,Z3422⟩,⟨Z1057,(R u70 Z1947 70),Z2759,Z3746⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4051,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1318 u122 122),Z2239,(R u57 Z2926 57)⟩,⟨(R u70 Z670 70),(R (R Z1586 u91 91) u93 93),(R u112 Z2418 112),(R u112 Z3293 112)⟩,⟨Z884,Z1799,(R u115 Z2674 115),Z3510⟩,⟨(R u70 Z1100 70),(R u71 Z1994 71),Z2783,Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3860,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u71 Z1155 71),Z2064,Z2808⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z4093,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R (R u29 Z1450 29) u61 61),Z2324,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u71 Z729 71),Z1639,Z2488,Z3319⟩,⟨Z979,Z1866,Z2699,Z3616⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3883,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1204,Z2122,(R u115 Z2844 115)⟩,⟨⟨Z574,Z4118,Z574,Z574⟩,Z1497,(R u112 Z2357 112),(R (R Z3182 u61 61) u64 64)⟩,⟨Z792,Z1704,Z2541,Z3378⟩,⟨Z1003,(R u6 Z1914 6),Z2747,Z3696⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4032,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1277,(R (R Z2169 u108 108) u122 122),Z2891⟩,⟨⟨Z633,Z4158,Z633,Z633⟩,(R u29 Z1536 29),Z2382,(R (R Z3233 u61 61) u64 64)⟩,⟨Z858,(R Z1743 u66 66),(R Z2592 u122 122),Z3437⟩,⟨(R u6 Z1069 6),Z1952,Z2764,Z3756⟩⟩,⟨⟨⟨Z453,Z4059,Z453,Z453⟩,Z1412,Z2276,(R u121 Z2940 121)⟩,⟨(R u70 Z677 70),(R (R Z1610 u28 28) u64 64),Z2422,(R u112 Z3298 112)⟩,⟨(R Z894 u66 66),(R Z1824 u52 52),(R u115 Z2678 115),Z3521⟩,⟨Z1110,(R u71 Z2002 71),Z2787,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3864,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1172,(R u57 Z2081 57),Z2820⟩,⟨⟨Z545,Z4099,Z545,Z545⟩,Z1481,Z2328,(R u121 Z3132 121)⟩,⟨(R (R Z761 u8 8) u48 48),(R u1 Z1656 1),(R u57 Z2505 57),Z3331⟩,⟨Z985,(R Z1878 u5 5),Z2706,Z3633⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4016,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1213 u72 72),(R Z2138 u58 58),(R u115 Z2849 115)⟩,⟨⟨(R Z578 u108 108),Z4122,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1519,Z2361,Z3192⟩,⟨(R u1 Z804 1),(R Z1716 u2 2),(R (R Z2563 u52 52) u58 58),Z3385⟩,⟨(R u29 Z1019 29),(R u6 Z1925 6),Z2751,Z3712⟩⟩,⟨⟨⟨Z425,Z4037,Z425,Z425⟩,(R Z1294 u58 58),(R u107 Z2214 107),Z2907⟩,⟨⟨(R u6 Z647 6),Z4162,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1544,(R u112 (R u107 Z2409 107) 112),Z3247⟩,⟨(R Z870 u2 2),(R (R (R Z1772 u3 3) u43 43) u51 51),(R u115 Z2627 115),Z3469⟩,⟨(R u6 Z1077 6),(R u7 Z1973 7),Z2768,Z3769⟩⟩,⟨⟨⟨Z460,(R (R Z4064 u27 27) u91 91),Z460,Z460⟩,Z1416,Z2287,(R u121 Z2944 121)⟩,⟨(R u7 Z694 7),Z1620,(R u112 Z2464 112),(R u112 Z3302 112)⟩,⟨Z925,Z1831,(R u115 Z2682 115),Z3564⟩,⟨(R u7 Z1122 7),Z2011,Z2792,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1142 71),(R u112 Z2042 112),Z2800⟩,⟨⟨(R Z472 u66 66),(R (R Z4072 u27 27) u91 91),(R Z472 u66 66),(R Z472 u66 66)⟩,Z1421,(R Z2300 u61 61),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R u71 Z714 71),Z1630,(R u112 Z2477 112),(R u112 Z3307 112)⟩,⟨Z951,Z1848,Z2687,Z3589⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3875,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1187 u8 8),(R u121 Z2100 121),Z2836⟩,⟨⟨Z554,Z4108,Z554,Z554⟩,(R u29 Z1486 29),Z2337,(R u121 Z3148 121)⟩,⟨(R u112 Z772 112),(R u65 Z1679 65),(R u121 Z2522 121),Z3341⟩,⟨Z991,Z1895,(R Z2722 u61 61),Z3656⟩⟩,⟨⟨⟨Z391,Z4023,Z391,Z391⟩,(R u57 Z1226 57),Z2150,Z2869⟩,⟨⟨(R u29 Z599 29),Z4138,(R u29 Z599 29),(R u29 Z599 29)⟩,Z1526,(R u112 Z2367 112),(R Z3206 u122 122)⟩,⟨(R u65 Z830 65),Z1727,Z2579,Z3413⟩,⟨Z1037,(R u70 Z1941 70),Z2756,Z3737⟩⟩,⟨⟨⟨Z437,Z4047,Z437,Z437⟩,Z1307,(R (R u107 Z2222 107) u123 123),(R u57 Z2920 57)⟩,⟨⟨(R u70 Z664 70),Z4167,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1581 u91 91) u93 93),(R u112 (R u107 Z2414 107) 112),(R Z3263 u123 123)⟩,⟨Z878,(R u115 (R u107 Z1780 107) 115),(R (R u115 Z2644 115) u123 123),Z3495⟩,⟨(R u70 Z1095 70),(R u71 Z1988 71),Z2780,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1150 71),(R u112 Z2051 112),Z2804⟩,⟨⟨(R u107 Z504 107),(R (R Z4076 u27 27) u91 91),(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1426 u91 91),Z2318,Z3096⟩,⟨(R u71 Z723 71),Z1636,(R u112 Z2485 112),Z3312⟩,⟨(R (R Z976 u28 28) u52 52),Z1852,Z2691,Z3613⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3880,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1198,(R u121 Z2107 121),Z2840⟩,⟨⟨Z561,Z4112,Z561,Z561⟩,(R u29 Z1491 29),(R Z2351 u48 48),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u112 Z781 112),Z1696,(R u121 (R u115 Z2529 115) 121),Z3373⟩,⟨Z1000,(R Z1904 u69 69),Z2729,Z3675⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4029,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1252 121),(R (R Z2166 u108 108) u122 122),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z619,Z4150,Z619,Z619⟩,(R Z1531 u93 93),Z2372,(R Z3210 u122 122)⟩,⟨Z847,Z1736,(R Z2588 u122 122),Z3424⟩,⟨(R u6 Z1060 6),(R u70 Z1949 70),Z2760,Z3747⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4052,(R Z446 u2 2),(R Z446 u2 2)⟩,(R Z1319 u122 122),Z2243,(R u57 Z2927 57)⟩,⟨(R u70 Z673 70),Z1587,(R u107 Z2419 107),Z3294⟩,⟨Z886,Z1817,(R u115 Z2675 115),Z3512⟩,⟨(R u70 Z1102 70),(R u71 Z1997 71),Z2784,Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3861,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u71 Z1156 71),(R u57 Z2070 57),Z2809⟩,⟨⟨Z527,Z4095,Z527,Z527⟩,(R (R u29 Z1451 29) u61 61),Z2325,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u71 Z730 71),(R u1 Z1647 1),(R u57 Z2493 57),Z3320⟩,⟨Z980,Z1869,Z2700,Z3617⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3884,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1207,Z2124,(R u115 Z2845 115)⟩,⟨⟨(R Z575 u108 108),Z4119,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1499,(R u112 Z2358 112),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u1 Z795 1),Z1705,Z2547,Z3380⟩,⟨Z1004,(R u6 Z1920 6),Z2748,Z3707⟩⟩,⟨⟨⟨Z417,(R (R Z4033 u27 27) u91 91),Z417,Z417⟩,(R (R Z1291 u28 28) u58 58),(R u107 Z2207 107),Z2900⟩,⟨⟨(R u6 Z638 6),Z4159,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u29 Z1537 29),Z2396,(R (R Z3234 u61 61) u64 64)⟩,⟨Z860,(R Z1744 u66 66),(R Z2593 u122 122),Z3441⟩,⟨(R u6 Z1071 6),(R u7 Z1965 7),Z2765,Z3757⟩⟩,⟨⟨⟨Z454,Z4060,Z454,Z454⟩,Z1413,Z2278,(R u121 Z2941 121)⟩,⟨(R u70 Z679 70),(R (R Z1612 u28 28) u64 64),(R u107 Z2425 107),Z3299⟩,⟨(R Z896 u66 66),(R Z1825 u52 52),(R u115 Z2679 115),Z3524⟩,⟨(R u7 Z1116 7),(R u71 Z2003 71),Z2788,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3866,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1174,(R u57 Z2083 57),Z2821⟩,⟨⟨(R Z550 u28 28),Z4100,(R Z550 u28 28),(R Z550 u28 28)⟩,(R u29 Z1482 29),Z2329,(R u121 Z3136 121)⟩,⟨(R (R Z763 u8 8) u48 48),(R u65 Z1670 65),(R u57 Z2506 57),Z3333⟩,⟨Z986,Z1880,Z2707,Z3639⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4017 u27 27) u91 91),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1214 u72 72),(R Z2140 u58 58),(R u115 Z2850 115)⟩,⟨⟨(R Z579 u108 108),Z4133,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1520,Z2362,Z3194⟩,⟨(R u1 Z811 1),(R Z1717 u2 2),(R (R Z2565 u52 52) u58 58),Z3386⟩,⟨(R u29 Z1022 29),Z1926,Z2752,Z3713⟩⟩,⟨⟨⟨Z428,Z4041,Z428,Z428⟩,Z1300,(R (R (R u107 Z2217 107) u108 108) u123 123),Z2908⟩,⟨⟨(R u6 Z650 6),Z4163,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u29 Z1549 29),(R u112 Z2410 112),(R Z3258 u123 123)⟩,⟨Z872,(R u107 Z1774 107),(R u115 Z2630 115),Z3470⟩,⟨(R u70 Z1086 70),(R u7 Z1974 7),Z2770,Z3773⟩⟩,⟨⟨⟨Z463,(R (R Z4065 u27 27) u91 91),Z463,Z463⟩,Z1417,Z2289,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u7 Z695 7),Z1623,(R u112 Z2469 112),Z3303⟩,⟨(R u115 Z928 115),Z1837,(R u115 Z2683 115),Z3566⟩,⟨(R u7 Z1124 7),Z2023,Z2793,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3835,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1144 71),Z2043,Z2801⟩,⟨⟨Z474,(R (R Z4073 u27 27) u91 91),Z474,Z474⟩,(R Z1422 u91 91),(R Z2301 u61 61),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩,⟨(R u71 Z717 71),Z1631,(R u112 (R Z2482 u108 108) 112),Z3308⟩,⟨Z963,(R Z1849 u108 108),Z2688,Z3591⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3876,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1193,(R u121 (R u107 Z2102 107) 121),(R u115 Z2837 115)⟩,⟨⟨Z555,Z4109,Z555,Z555⟩,(R u29 Z1487 29),Z2339,(R Z3155 u93 93)⟩,⟨(R u112 Z775 112),Z1687,(R u121 Z2523 121),Z3351⟩,⟨Z993,(R Z1900 u69 69),(R Z2724 u61 61),Z3658⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4025,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 (R u29 Z1234 29) 57),Z2161,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z602 u5 5),Z4139,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1528 u93 93),(R u112 Z2368 112),(R Z3207 u122 122)⟩,⟨(R u65 Z832 65),Z1730,Z2580,Z3415⟩,⟨Z1043,(R u70 Z1944 70),Z2757,Z3742⟩⟩,⟨⟨⟨Z440,(R (R Z4048 u27 27) u91 91),Z440,Z440⟩,Z1309,Z2237,(R u57 Z2921 57)⟩,⟨(R u70 Z667 70),(R (R Z1582 u91 91) u93 93),(R u112 (R u107 Z2415 107) 112),Z3291⟩,⟨Z880,(R u115 (R u107 Z1786 107) 115),(R (R u115 Z2645 115) u123 123),Z3500⟩,⟨(R u70 Z1097 70),(R u71 Z1991 71),Z2781,Z3801⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3858,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1152 71),(R u112 Z2054 112),Z2805⟩,⟨⟨(R u107 Z507 107),Z4090,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u29 Z1430 29),Z2320,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R u71 Z726 71),Z1637,(R u112 (R Z2486 u108 108) 112),Z3317⟩,⟨(R (R Z977 u28 28) u52 52),Z1857,Z2692,Z3614⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3881,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1200,(R u121 Z2109 121),Z2841⟩,⟨⟨Z564,Z4114,Z564,Z564⟩,Z1494,(R Z2352 u48 48),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u112 Z784 112),Z1698,(R u121 Z2531 121),Z3375⟩,⟨Z1001,Z1905,Z2735,Z3689⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4030,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1269,(R (R Z2167 u108 108) u122 122),Z2887⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z4151,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,(R Z1532 u93 93),Z2374,Z3231⟩,⟨Z854,(R Z1741 u66 66),(R Z2589 u122 122),Z3427⟩,⟨(R u6 Z1063 6),(R u70 Z1950 70),Z2761,Z3749⟩⟩,⟨⟨⟨Z450,Z4056,Z450,Z450⟩,(R Z1320 u122 122),(R (R Z2244 u43 43) u48 48),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨(R u70 Z674 70),Z1601,(R u107 Z2420 107),(R u112 Z3296 112)⟩,⟨Z889,(R Z1820 u52 52),(R u115 Z2676 115),Z3517⟩,⟨(R u70 Z1103 70),(R u71 Z1999 71),Z2785,Z3811⟩⟩⟩,⟨⟨⟨⟨Z187,Z3862,Z187,Z187⟩,Z1158,(R u57 Z2072 57),Z2814⟩,⟨⟨Z538,Z4097,Z538,Z538⟩,(R (R u29 Z1452 29) u61 61),Z2326,(R (R Z3103 u108 108) u123 123)⟩,⟨(R u71 Z732 71),(R u1 Z1649 1),(R u57 Z2496 57),Z3321⟩,⟨Z981,(R Z1874 u5 5),Z2701,Z3619⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3886,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1210 u72 72),Z2126,Z2846⟩,⟨⟨(R Z576 u108 108),Z4120,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1500,(R u112 Z2359 112),Z3186⟩,⟨(R u1 Z798 1),Z1707,Z2548,Z3382⟩,⟨Z1008,(R u6 Z1923 6),Z2749,Z3708⟩⟩,⟨⟨⟨Z421,Z4035,Z421,Z421⟩,(R (R Z1292 u28 28) u58 58),(R u107 Z2209 107),Z2902⟩,⟨⟨(R u6 Z642 6),Z4160,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u29 Z1538 29),Z2398,(R (R Z3235 u61 61) u64 64)⟩,⟨Z863,(R Z1745 u66 66),(R u115 Z2623 115),Z3443⟩,⟨(R u6 Z1074 6),(R u7 Z1967 7),Z2766,Z3763⟩⟩,⟨⟨⟨Z457,Z4061,Z457,Z457⟩,Z1414,Z2280,(R u121 Z2942 121)⟩,⟨Z682,(R (R Z1613 u28 28) u64 64),(R u107 Z2427 107),(R u112 Z3300 112)⟩,⟨Z898,Z1826,(R u115 Z2680 115),Z3546⟩,⟨(R u7 Z1118 7),(R u71 Z2004 71),Z2790,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3868,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1176,(R u121 (R u107 Z2093 107) 121),(R Z2829 u51 51)⟩,⟨⟨(R Z551 u28 28),Z4101,(R Z551 u28 28),(R Z551 u28 28)⟩,(R u29 Z1483 29),Z2334,(R u121 Z3137 121)⟩,⟨Z766,(R u65 Z1673 65),(R Z2511 u51 51),Z3335⟩,⟨Z987,Z1886,Z2712,Z3641⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4019,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1215 u72 72),(R Z2141 u58 58),Z2856⟩,⟨⟨Z580,Z4135,Z580,Z580⟩,Z1522,Z2363,Z3198⟩,⟨(R u65 Z821 65),Z1721,(R (R Z2567 u52 52) u58 58),Z3388⟩,⟨(R Z1027 u5 5),(R u70 Z1935 70),Z2753,Z3725⟩⟩,⟨⟨⟨Z431,Z4043,Z431,Z431⟩,Z1301,(R (R (R u107 Z2219 107) u108 108) u123 123),Z2909⟩,⟨⟨(R u6 Z651 6),Z4164,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u29 Z1550 29),(R u112 Z2411 112),(R Z3259 u123 123)⟩,⟨Z873,(R u115 Z1775 115),(R u115 Z2639 115),Z3472⟩,⟨(R u70 Z1089 70),(R u7 Z1976 7),Z2771,Z3775⟩⟩,⟨⟨⟨Z466,(R (R Z4066 u27 27) u91 91),Z466,Z466⟩,Z1418,Z2291,(R u57 Z3000 57)⟩,⟨(R u7 Z700 7),Z1625,(R u112 Z2470 112),(R u112 Z3304 112)⟩,⟨(R u115 Z931 115),Z1844,Z2684,Z3568⟩,⟨(R u7 Z1126 7),(R (R Z2033 u8 8) u48 48),Z2794,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1146 71),(R u112 Z2045 112),Z2802⟩,⟨⟨(R (R (R Z500 u3 3) u27 27) u43 43),(R (R Z4074 u27 27) u91 91),(R (R (R Z500 u3 3) u27 27) u43 43),(R (R (R Z500 u3 3) u27 27) u43 43)⟩,(R Z1423 u91 91),(R Z2302 u61 61),(R (R (R Z3076 u28 28) u52 52) u58 58)⟩,⟨(R u71 Z720 71),Z1634,(R u112 (R Z2483 u108 108) 112),(R u112 Z3309 112)⟩,⟨(R (R Z973 u28 28) u52 52),(R Z1850 u108 108),Z2689,Z3593⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3877,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1194,(R u121 (R u107 Z2104 107) 121),(R u115 Z2838 115)⟩,⟨⟨Z556,Z4110,Z556,Z556⟩,(R u29 Z1488 29),Z2346,Z3158⟩,⟨Z777,Z1693,(R u121 (R u115 Z2525 115) 121),Z3352⟩,⟨Z998,(R Z1901 u69 69),(R Z2725 u61 61),Z3661⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4027,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 (R u29 Z1235 29) 57),(R (R Z2164 u108 108) u122 122),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z610,Z4148,Z610,Z610⟩,(R Z1529 u93 93),(R u112 Z2369 112),Z3208⟩,⟨Z840,Z1731,Z2583,Z3417⟩,⟨(R (R Z1051 u69 69) u93 93),(R u70 Z1946 70),Z2758,Z3743⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4050,(R Z442 u2 2),(R Z442 u2 2)⟩,(R Z1317 u122 122),Z2238,(R u57 Z2922 57)⟩,⟨(R u70 Z668 70),(R (R Z1583 u91 91) u93 93),(R u112 Z2416 112),Z3292⟩,⟨Z882,(R u115 (R u107 Z1789 107) 115),(R (R u115 Z2646 115) u123 123),Z3505⟩,⟨(R u70 Z1099 70),(R u71 Z1993 71),Z2782,Z3803⟩⟩⟩,⟨⟨⟨⟨Z161,Z3859,Z161,Z161⟩,(R u71 Z1153 71),(R Z2060 u72 72),Z2806⟩,⟨⟨(R u107 Z513 107),Z4091,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u29 Z1431 29),Z2323,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u71 Z727 71),Z1638,(R u112 (R Z2487 u108 108) 112),Z3318⟩,⟨Z978,Z1860,Z2693,Z3615⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3882,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1202,Z2117,(R u115 Z2843 115)⟩,⟨⟨Z565,Z4116,Z565,Z565⟩,Z1496,(R u112 Z2356 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R Z786 u72 72),Z1701,(R u121 Z2532 121),Z3376⟩,⟨Z1002,(R u6 Z1912 6),Z2742,Z3690⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4031,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1275,(R Z2168 u122 122),Z2888⟩,⟨⟨(R (R Z632 u69 69) u93 93),Z4152,(R (R Z632 u69 69) u93 93),(R (R Z632 u69 69) u93 93)⟩,Z1534,Z2380,(R (R Z3232 u61 61) u64 64)⟩,⟨Z856,(R Z1742 u66 66),(R Z2591 u122 122),Z3434⟩,⟨(R u6 Z1067 6),(R u70 Z1951 70),Z2762,Z3754⟩⟩,⟨⟨⟨Z451,Z4058,Z451,Z451⟩,(R Z1321 u122 122),(R (R Z2248 u43 43) u48 48),(R u121 Z2939 121)⟩,⟨(R u70 Z676 70),(R (R Z1609 u28 28) u64 64),(R u107 Z2421 107),Z3297⟩,⟨(R Z892 u66 66),(R Z1823 u52 52),(R u115 Z2677 115),Z3519⟩,⟨Z1105,(R u71 Z2000 71),Z2786,Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3863,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1170,(R u57 Z2074 57),Z2815⟩,⟨⟨Z540,Z4098,Z540,Z540⟩,(R (R u29 Z1453 29) u61 61),Z2327,(R (R Z3104 u108 108) u122 122)⟩,⟨Z751,(R u1 Z1650 1),(R u57 Z2497 57),Z3328⟩,⟨Z984,(R Z1875 u5 5),Z2704,Z3620⟩⟩,⟨⟨⟨Z368,Z4015,Z368,Z368⟩,(R Z1212 u72 72),Z2132,Z2847⟩,⟨⟨(R Z577 u108 108),Z4121,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1518,Z2360,Z3188⟩,⟨(R u1 Z802 1),Z1710,(R (R Z2562 u52 52) u58 58),Z3384⟩,⟨(R u29 Z1013 29),(R u6 Z1924 6),Z2750,Z3710⟩⟩,⟨⟨⟨Z424,Z4036,Z424,Z424⟩,(R (R Z1293 u28 28) u58 58),(R u107 Z2211 107),Z2906⟩,⟨⟨(R u6 Z644 6),Z4161,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1543,(R (R Z2404 u43 43) u48 48),Z3241⟩,⟨(R Z868 u2 2),Z1746,(R u115 Z2626 115),Z3446⟩,⟨(R u6 Z1076 6),(R u7 Z1968 7),Z2767,Z3767⟩⟩,⟨⟨⟨Z459,Z4062,Z459,Z459⟩,Z1415,Z2283,(R u121 Z2943 121)⟩,⟨Z686,Z1619,(R u112 Z2463 112),Z3301⟩,⟨(R (R (R Z924 u3 3) u27 27) u51 51),Z1828,(R u115 Z2681 115),Z3563⟩,⟨(R u7 Z1120 7),Z2005,Z2791,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3873,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1178,(R u121 Z2096 121),(R u115 Z2833 115)⟩,⟨⟨(R Z552 u28 28),Z4102,(R Z552 u28 28),(R Z552 u28 28)⟩,(R u29 Z1484 29),Z2335,(R u121 Z3142 121)⟩,⟨Z768,(R u65 Z1675 65),(R u121 (R u115 Z2516 115) 121),Z3337⟩,⟨Z989,Z1890,Z2713,Z3642⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4020,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 (R u29 Z1223 29) 57),(R Z2142 u58 58),Z2859⟩,⟨⟨(R u29 Z590 29),Z4136,(R u29 Z590 29),(R u29 Z590 29)⟩,Z1523,Z2365,Z3199⟩,⟨(R u65 Z824 65),Z1722,Z2570,Z3390⟩,⟨Z1031,(R u70 Z1938 70),Z2754,Z3733⟩⟩,⟨⟨⟨Z433,Z4044,Z433,Z433⟩,Z1303,(R (R (R u107 Z2220 107) u108 108) u123 123),Z2910⟩,⟨⟨(R u6 Z653 6),Z4165,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1569,(R u112 Z2412 112),(R Z3260 u123 123)⟩,⟨Z875,(R u107 Z1777 107),(R (R u115 Z2641 115) u123 123),Z3475⟩,⟨(R u70 Z1091 70),(R u7 Z1977 7),Z2775,Z3776⟩⟩,⟨⟨⟨(R Z468 u66 66),(R (R Z4068 u27 27) u91 91),(R Z468 u66 66),(R Z468 u66 66)⟩,Z1419,(R Z2297 u61 61),Z3052⟩,⟨(R u7 Z701 7),Z1626,(R u112 Z2475 112),Z3305⟩,⟨(R u115 Z937 115),(R Z1846 u108 108),Z2685,Z3569⟩,⟨(R u7 Z1130 7),(R (R Z2035 u8 8) u48 48),Z2796,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2450347 ok2450347)
