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
private def s2476952 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 737297) (lf 155653) (lf 155653)) (lf 3154468903) (lf 1531272257522401300) (lf 17249067261)) (node (node (lf 1695919) (lf 737364) (lf 1695919) (lf 1695919)) (lf 12416622761) (lf 55531981545509) (lf 3178789)) (node (lf 6241394717) (lf 69823350956063) (lf 68726792478765) (lf 3440987)) (node (lf 6641602578041397330052) (lf 1044949476249747592) (lf 1657386792662171728) (lf 10201636888))) (node (node (node (lf 1613957) (lf 105563317338136) (lf 1613957) (lf 1613957)) (lf 16040583343) (lf 52232909840411) (lf 17248952513)) (node (node (lf 1220629) (lf 138553766936676) (lf 1220629) (lf 1220629)) (lf 136902151184553) (lf 15973810342) (lf 3260715)) (node (lf 6375596059) (lf 106115691421873) (lf 139104127639781) (lf 3178861)) (node (lf 1384489) (lf 7315529805) (lf 8892402629997261095088) (lf 15704563818))) (node (node (node (lf 237585) (lf 128654135607336) (lf 237585) (lf 237585)) (lf 7084346957107568115856) (lf 16980353181) (lf 3227913)) (node (lf 1237015) (lf 4362575917) (lf 136904835899593) (lf 3522875)) (node (lf 10805829785) (lf 46734412128323) (lf 9298226494919463764140) (lf 3506547)) (node (lf 7181033515) (lf 6376005711) (lf 17181909224) (lf 12885426183))) (node (node (node (lf 253969) (lf 12885590080) (lf 253969) (lf 253969)) (lf 1387141674136010772) (lf 14832771233) (lf 3277077)) (node (lf 828746454143238280) (lf 106115557138589) (lf 13355938164705535475754) (lf 3162443)) (node (lf 55528088969251) (lf 1646791) (lf 16175194319) (lf 3506557)) (node (lf 90673421238059478307651620) (lf 62127843434569) (lf 1153060608667254972) (lf 16912449543)))) (node (node (node (node (lf 9518817198302440767492) (lf 15704342545) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468967) (lf 1826967) (lf 17249067249)) (node (node (lf 270353) (lf 16643981396) (lf 270353) (lf 270353)) (lf 12953526425) (lf 1603336999258325028) (lf 3211559)) (node (lf 85837127663781805736280084) (lf 12953575583) (lf 68727060930637) (lf 3318163)) (node (lf 1324080283297005574) (lf 58829979623499) (lf 1657386792661942320) (lf 12080685108))) (node (node (node (lf 581639) (lf 125354526933016) (lf 581639) (lf 581639)) (lf 62126769446959) (lf 1558297154224209946) (lf 3195139)) (node (node (lf 46731190509587) (lf 138554169589866) (lf 46731190509587) (lf 46731190509587)) (lf 4228358187) (lf 16712016101) (lf 3440943)) (node (lf 10805829783) (lf 141300197744801) (lf 139104127639725) (lf 3309935)) (node (lf 1333091880732508168) (lf 14027432139) (lf 974947) (lf 16644087928))) (node (node (node (lf 368669) (lf 139649252048936) (lf 368669) (lf 368669)) (lf 3557187619) (lf 69825364451359) (lf 3260685)) (node (lf 10671562903) (lf 4094074909) (lf 132506789159081) (lf 3440961)) (node (lf 7084274890716363292816) (lf 55530505183301) (lf 62129856929871) (lf 3424633)) (node (lf 129204361715875) (lf 6375989319) (lf 140754200363192) (lf 688135))) (node (node (node (lf 385055) (lf 131954281152576) (lf 385055) (lf 385055)) (lf 103366241058964) (lf 1153043565163184288) (lf 3408153)) (node (lf 50029725442067) (lf 139100905971885) (lf 130857723322538) (lf 3178833)) (node (lf 55528894308389) (lf 44535120437257) (lf 17114718443) (lf 3408255)) (node (lf 15906218155) (lf 14027448525) (lf 69826438225983) (lf 10200743953)))) (node (node (node (node (lf 1089541) (lf 16643981329) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 66526426865737) (lf 17249050873)) (node (node (lf 1319057) (lf 15704342618) (lf 1319057) (lf 1319057)) (lf 16711622809) (lf 129757943210148) (lf 3408169)) (node (lf 12684861589) (lf 17114325167) (lf 110016382146554406048989228) (lf 3375461)) (node (lf 11342766243) (lf 12175256455500821782594) (lf 132507192074417) (lf 13422862408))) (node (node (node (lf 1630343) (lf 138548666662936) (lf 1630343) (lf 1630343)) (lf 62126769446953) (lf 51133398294557) (lf 3350935)) (node (node (lf 46732801155093) (lf 139654083887216) (lf 46732801155093) (lf 46732801155093)) (lf 11584834534455200006170) (lf 16175145161) (lf 3391797)) (node (lf 14966579351) (lf 9445602264933595545776) (lf 139104396091597) (lf 3441009)) (node (lf 6789194545579406164104) (lf 14027432133) (lf 8523817079) (lf 17046741118))) (node (node (node (lf 1679505) (lf 12080332852) (lf 1679505) (lf 1679505)) (lf 1482805) (lf 1826975) (lf 3211535)) (node (lf 48930482233367) (lf 35738221977645) (lf 61030211084331) (lf 3547567)) (node (lf 6644080675) (lf 125907840344261) (lf 69826438324303) (lf 3539321)) (node (lf 3020251173) (lf 16040730831) (lf 208915598770268) (lf 15301640199))) (node (node (node (lf 1302673) (lf 13422461000) (lf 1302673) (lf 1302673)) (lf 12416508055) (lf 6778806339) (lf 3162395)) (node (lf 10404368998033204142098) (lf 1135012671898681500) (lf 1941613) (lf 3391829)) (node (lf 88255274414894044026257412) (lf 12101460469257547055112) (lf 140203773485231) (lf 57349)) (node (lf 12684992677) (lf 14027432137) (lf 1720444884026638398) (lf 12080021521)))) (node (node (node (node (lf 565253) (lf 17046683665) (lf 565253) (lf 565253)) (lf 12819226795) (lf 1549304248486395928) (lf 17249050817)) (node (node (lf 1812111379) (lf 17046683738) (lf 1812111379) (lf 1812111379)) (lf 101716973658265) (lf 16040927399) (lf 3522857)) (node (lf 4228128799) (lf 1441187619047702576) (lf 132507057873125) (lf 3506533)) (node (lf 11745419427) (lf 5167996997) (lf 132507057660081) (lf 1089626))) (node (node (node (lf 110512261243017) (lf 109962437656616) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607919) (lf 68725718556701) (lf 3514795)) (node (lf 83418980840616371454885892) (lf 1414163271698956314) (lf 15638012073) (lf 3522869)) (node (lf 35736342732825) (lf 9445602263833815416992) (lf 9298240007368016167116) (lf 3359091)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 206716307161176) (lf 11274616839))) (node (node (node (lf 1417373) (lf 136351522422836) (lf 1417373) (lf 1417373)) (lf 1387141674136125476) (lf 17248805085) (lf 3326223)) (node (lf 10330573015638421454856) (lf 68723839311901) (lf 61030076801067) (lf 3424585)) (node (lf 11476967587) (lf 43435608825923) (lf 16175194347) (lf 3391869)) (node (lf 7315267629) (lf 16040714439) (lf 141304224653533) (lf 16107044871))) (node (node (node (lf 1433735) (lf 131954818023496) (lf 1433735) (lf 1433735)) (lf 12349390998) (lf 13060772240729089523746) (lf 3490077)) (node (lf 4093878299) (lf 4362592303) (lf 62129722712109) (lf 3539285)) (node (lf 125905692565667) (lf 1044949476249747652) (lf 1974385) (lf 1187845)) (node (lf 3288719403) (lf 48933972254741) (lf 140754602934462) (lf 13422362641))))) (node (node (node (node (node (lf 286725) (lf 1187930) (lf 286725) (lf 286725)) (lf 4228243499) (lf 1531274456545656852) (lf 141304359002305)) (node (node (lf 927837191354318982) (lf 15301640276) (lf 927837191354318982) (lf 927837191354318982)) (lf 12416622745) (lf 59930162274341) (lf 3227941)) (node (lf 4093878293) (lf 8523341871) (lf 68727060930661) (lf 3277149)) (node (lf 8412490009117514285188) (lf 1044949476249731208) (lf 1657386792662171696) (lf 11274616837))) (node (node (node (lf 73735) (lf 109961363914776) (lf 73735) (lf 73735)) (lf 1450033) (lf 1558297154291458122) (lf 9482770506747171700928)) (node (node (lf 15944596496403) (lf 139653278580836) (lf 15944596496403) (lf 15944596496403)) (lf 136902151184537) (lf 15570878630) (lf 3309867)) (node (lf 4228112407) (lf 106115691421857) (lf 130307900350669) (lf 3309933)) (node (lf 1333091880732508196) (lf 6241755205) (lf 9445818464107209818288) (lf 16107044869))) (node (node (node (lf 368657) (lf 131952670539816) (lf 368657) (lf 368657)) (lf 8855234388183685070992) (lf 138553297830044) (lf 3178765)) (node (lf 17044108140563) (lf 4362575901) (lf 136904835899561) (lf 3350935)) (node (lf 12953329823) (lf 55530505150531) (lf 9298240007367613317292) (lf 3252619)) (node (lf 7181000739) (lf 7449747535) (lf 140754200363192) (lf 12886007872))) (node (node (node (lf 385041) (lf 12885639232) (lf 385041) (lf 385041)) (lf 103366442524836) (lf 140752388325584) (lf 3211543)) (node (lf 828750302635278472) (lf 139101174472885) (lf 13355938164705535279146) (lf 3195211)) (node (lf 55528894275619) (lf 1695943) (lf 16175194287) (lf 3539325)) (node (lf 11879686315) (lf 62127843418185) (lf 139104060407996) (lf 16912539772)))) (node (node (node (node (lf 1335429) (lf 15704662122) (lf 1335429) (lf 1335429)) (lf 7449600047) (lf 1630359) (lf 141304358904001)) (node (node (lf 401425) (lf 16912449620) (lf 401425) (lf 401425)) (lf 16711688377) (lf 1603340847750348836) (lf 3227943)) (node (lf 10805813397) (lf 17114341567) (lf 68727060930605) (lf 3342687)) (node (lf 1324083581831888902) (lf 50033081278531) (lf 1657386792527724592) (lf 12885426181))) (node (node (node (lf 1122439) (lf 128653061865496) (lf 1122439) (lf 1122439)) (lf 35737416605737) (lf 1810525) (lf 3219847)) (node (node (lf 46732801122323) (lf 139653681234026) (lf 46732801122323) (lf 46732801122323)) (lf 4228358171) (lf 15638241481) (lf 3211569)) (node (lf 12819112095) (lf 106115557105825) (lf 139104396091621) (lf 3342703)) (node (lf 1333091880732491784) (lf 13758980293) (lf 974899) (lf 16912449541))) (node (node (node (lf 630829) (lf 105565196386356) (lf 630829) (lf 630829)) (lf 3557187603) (lf 1576312102422429726) (lf 3293453)) (node (lf 1253527) (lf 8389107765) (lf 136904835670185) (lf 3473729)) (node (lf 1335331) (lf 55531042054213) (lf 62129856929839) (lf 3449251)) (node (lf 95669055742114) (lf 7449731143) (lf 140754200363192) (lf 1106004))) (node (node (node (lf 647199) (lf 136352327729216) (lf 647199) (lf 647199)) (lf 846777897163456660) (lf 140752388227232) (lf 3424537)) (node (lf 6107144219) (lf 139100905971869) (lf 1071986469458493610) (lf 3211601)) (node (lf 55528894341157) (lf 48933703852041) (lf 16040943823) (lf 3441023)) (node (lf 11879686309) (lf 14027448521) (lf 1720444884563640414) (lf 10201735192)))) (node (node (node (node (lf 73733) (lf 16644186232) (lf 73733) (lf 73733)) (lf 12819243183) (lf 48933972287513) (lf 141304224751809)) (node (node (lf 1450129) (lf 16107044954) (lf 1450129) (lf 1450129)) (lf 106115288703145) (lf 127558718357668) (lf 3424553)) (node (lf 14832345237) (lf 17114325151) (lf 110016824881924623630434348) (lf 3391845)) (node (lf 11745435815) (lf 12175328513094859710530) (lf 141303419363537) (lf 688133))) (node (node (node (lf 40134926082057) (lf 139648178307096) (lf 40134926082057) (lf 40134926082057)) (lf 91880723694654925561987088) (lf 68725718605901) (lf 3416479)) (node (node (lf 46732801187861) (lf 138555109113976) (lf 46732801187861) (lf 46732801187861)) (lf 1414164371881738282) (lf 16175145129) (lf 3424565)) (node (lf 14966841503) (lf 9445602264933595545760) (lf 139104396091565) (lf 3457393)) (node (lf 8560118009301034123428) (lf 14832771277) (lf 2039929) (lf 1187847))) (node (node (node (lf 1286277) (lf 125356405981236) (lf 1286277) (lf 1286277)) (lf 33538661834773) (lf 17114587343) (lf 3244303)) (node (lf 48930482233365) (lf 35738221977629) (lf 59930565173323) (lf 3342661)) (node (lf 2886000675) (lf 112163609419908) (lf 69826438324271) (lf 3187075)) (node (lf 7315234859) (lf 13893198023) (lf 208915598770236) (lf 15301927012))) (node (node (node (lf 1433745) (lf 13422510152) (lf 1433745) (lf 1433745)) (lf 12819161239) (lf 6778806307) (lf 3195163)) (node (lf 1286173) (lf 1135012671898615964) (lf 62129722712165) (lf 3424597)) (node (lf 99517145063587) (lf 12101460473106039095304) (lf 17114718415) (lf 1105925)) (node (lf 15906218149) (lf 16174948557) (lf 14093884494345342271550) (lf 12080783412)))) (node (node (node (node (lf 1122437) (lf 17046839422) (lf 1122437) (lf 1122437)) (lf 16040452267) (lf 52233044189259) (lf 17249018097)) (node (node (lf 3422724115) (lf 128658162139236) (lf 3422724115) (lf 3422724115)) (lf 136901614280873) (lf 15637995687) (lf 3162411)) (node (lf 6375612447) (lf 1441187619047702560) (lf 139104396091627) (lf 3359083)) (node (lf 11745419427) (lf 6241755211) (lf 132506789224625) (lf 15301640197))) (node (node (node (lf 6198790635083801870468) (lf 11274977320) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 106114751766697) (lf 12839352759550854397980) (lf 3547567)) (node (lf 99516339658901) (lf 1414164371210584090) (lf 136905372803301) (lf 3359035)) (node (lf 10625473221738958618640) (lf 1613893) (lf 9298240007368016167084) (lf 3391859)) (node (lf 8560118009301034107016) (lf 15906611405) (lf 206716307161176) (lf 11275395112))) (node (node (node (lf 1679517) (lf 138550545711156) (lf 1679517) (lf 1679517)) (lf 1387141674136125460) (lf 14967087265) (lf 3490067)) (node (lf 10330573015638421438472) (lf 68723570810925) (lf 61030076604459) (lf 3457353)) (node (lf 93469629776035) (lf 1468216364241534982) (lf 132507192090831) (lf 3416479)) (node (lf 4094009381) (lf 16040845519) (lf 140754468831452) (lf 16107233392))) (node (node (node (lf 1695879) (lf 136352864600136) (lf 1695879) (lf 1695879)) (lf 104465954029718) (lf 1876069) (lf 3178785)) (node (lf 6241361947) (lf 4362592287) (lf 68726792478821) (lf 3178841)) (node (lf 125906229436579) (lf 936859236700815496) (lf 62129856946257) (lf 1089553)) (node (lf 3288719399) (lf 51132995510293) (lf 1153061708313116862) (lf 13422960712))))) (node (node (node (node (node (lf 286727) (lf 15301640209) (lf 286727) (lf 286727)) (lf 7449468971) (lf 12544200349672429617172) (lf 17249067257)) (node (node (lf 1187857) (lf 15704342612) (lf 1187857) (lf 1187857)) (lf 16711622837) (lf 1603340847750594628) (lf 3309861)) (node (lf 6241361941) (lf 8523341855) (lf 62129722662989) (lf 3342685)) (node (lf 1368103) (lf 1663051) (lf 13577312605488510795824) (lf 11275378728))) (node (node (node (lf 188423) (lf 10201235480) (lf 188423) (lf 188423)) (lf 35737416622121) (lf 1558297154291458074) (lf 3162371)) (node (node (lf 29138736029715) (lf 131957099724906) (lf 29138736029715) (lf 29138736029715)) (lf 136901614182553) (lf 15973531814) (lf 3457325)) (node (lf 6375596055) (lf 106115691323553) (lf 130307900350637) (lf 3342701)) (node (lf 10920688686960707141640) (lf 7315497029) (lf 9445818464106941382832) (lf 16107217008))) (node (node (node (lf 630801) (lf 136350717116456) (lf 630801) (lf 630801)) (lf 8855301943827497320592) (lf 1826911) (lf 3195149)) (node (lf 1252017190627065862) (lf 8389140541) (lf 136905372803273) (lf 3375425)) (node (lf 12953329821) (lf 55531042021443) (lf 1957999) (lf 3375481)) (node (lf 10994736874783114616866) (lf 6375989323) (lf 17181909176) (lf 13422362631))) (node (node (node (lf 647185) (lf 125357211287616) (lf 647185) (lf 647185)) (lf 103366442524820) (lf 122060556337312) (lf 3227927)) (node (lf 828750302635262088) (lf 139101174472877) (lf 13355929156955920744490) (lf 3342667)) (node (lf 29140078370853) (lf 1646665) (lf 140203907735759) (lf 3359103)) (node (lf 11611234469) (lf 12396576851988690042896) (lf 1153060608667254972) (lf 17046683655)))) (node (node (node (node (lf 1335431) (lf 16107044881) (lf 1335431) (lf 1335431)) (lf 91277957943850287122169894) (lf 14966907031) (lf 17249067201)) (node (node (lf 663569) (lf 17046683732) (lf 663569) (lf 663569)) (lf 12416524441) (lf 128108474179749) (lf 3260711)) (node (lf 12684894365) (lf 140200686117039) (lf 68726792429645) (lf 3514795)) (node (lf 96218610196643) (lf 58829979639883) (lf 132507192107217) (lf 12885991488))) (node (node (node (lf 1237127) (lf 131951596797976) (lf 1237127) (lf 1237127)) (lf 62125695672361) (lf 51133398294605) (lf 3227907)) (node (node (lf 29139004497941) (lf 136355548954736) (lf 29139004497941) (lf 29139004497941)) (lf 4228276267) (lf 15638241449) (lf 3309873)) (node (lf 14966595743) (lf 141300197728417) (lf 132507057823949) (lf 3375473)) (node (lf 97318121824421) (lf 14832738507) (lf 811059) (lf 16912523388))) (node (node (node (lf 9887797121271134814212) (lf 109963242962996) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 417827) (lf 1827023) (lf 3326221)) (node (lf 1302679) (lf 8389107757) (lf 9150666052578913616040) (lf 3506497)) (node (lf 2617548835) (lf 55531042086981) (lf 69826572574799) (lf 3473785)) (node (lf 128654538801323) (lf 7449862223) (lf 2072701) (lf 737287))) (node (node (node (lf 647215) (lf 138551351017536) (lf 647215) (lf 647215)) (lf 12819308711) (lf 140752254009504) (lf 3490073)) (node (lf 6107160603) (lf 864795044384964764) (lf 129758144315562) (lf 3342673)) (node (lf 88253503491431971867082756) (lf 12101460473106039095364) (lf 16040943791) (lf 3473791)) (node (lf 12685025453) (lf 132505178595529) (lf 1720444884563640382) (lf 11274616849)))) (node (node (node (node (lf 172037) (lf 16912449553) (lf 172037) (lf 172037)) (lf 16040468655) (lf 66526426865689) (lf 17249050865)) (node (node (lf 1712273) (lf 16643981402) (lf 1712273) (lf 1712273)) (lf 106115288703129) (lf 129757741613220) (lf 3457321)) (node (lf 14832607389) (lf 1144019871287591070) (lf 110016824868412175078228012) (lf 3424613)) (node (lf 11745435815) (lf 13826097355) (lf 141303419347177) (lf 1089620))) (node (node (node (lf 79790579942186610048679940) (lf 98967321215016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 91882494649641645491191824) (lf 68725718605853) (lf 3449251)) (node (node (lf 83417800140907063963435012) (lf 139654620758136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1414164371881738266) (lf 16712016073) (lf 3473717)) (node (lf 1318945) (lf 9445602264933595480224) (lf 139104127590605) (lf 3482023)) (node (lf 8560081976655523119240) (lf 15906513101) (lf 206716307161176) (lf 10200743943))) (node (node (node (lf 1417349) (lf 128654940913716) (lf 1417349) (lf 1417349)) (lf 29140480991253) (lf 17114587343) (lf 3260687)) (node (lf 10330573015638421454868) (lf 68723839311925) (lf 59930565173291) (lf 3227975)) (node (lf 6644129827) (lf 125358017388676) (lf 13503521126143666798638) (lf 3219847)) (node (lf 3288703013) (lf 14966972619) (lf 208915598639164) (lf 15704342535))) (node (node (node (lf 1695889) (lf 125357748158536) (lf 1695889) (lf 1695889)) (lf 12752191654) (lf 7181459523) (lf 3244315)) (node (lf 2214830107) (lf 1135011022027194524) (lf 68727060930667) (lf 3473749)) (node (lf 125905424130211) (lf 12101460473106039078920) (lf 17114718383) (lf 1089543)) (node (lf 15906349229) (lf 16174948553) (lf 140754603065566) (lf 12885426193)))) (node (node (node (node (lf 1220741) (lf 92369177608216) (lf 1220741) (lf 1220741)) (lf 12819226791) (lf 52233044189211) (lf 141303956250817)) (node (node (lf 1812127763) (lf 131956697071716) (lf 1812127763) (lf 1812127763)) (lf 136901614280857) (lf 16040648871) (lf 3195179)) (node (lf 2080595991) (lf 1441187619047604256) (lf 132507057873101) (lf 3391851)) (node (lf 1368227) (lf 5436448837) (lf 9445818464107210014928) (lf 15301910628))) (node (node (node (lf 7379382255801213173892) (lf 11275026472) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132504104607917) (lf 12839492372788972978204) (lf 3383707)) (node (lf 85772108734596) (lf 1548349) (lf 132506789388489) (lf 3391803)) (node (lf 10625612834976808796176) (lf 46734143692867) (lf 8855504637150434525356) (lf 3424627)) (node (lf 1400875) (lf 1695823) (lf 25233924184) (lf 12080021511))) (node (node (node (lf 1679533) (lf 139650057355316) (lf 1679533) (lf 1679533)) (lf 1387137825643986964) (lf 14966988961) (lf 3178773)) (node (lf 720660063086346376) (lf 68723570810909) (lf 58830516477995) (lf 3490121)) (node (lf 1351717) (lf 13893181639) (lf 132507192090799) (lf 3441021)) (node (lf 7315234853) (lf 1712209) (lf 140754468831420) (lf 16643981319))) (node (node (node (lf 1433759) (lf 138551887888456) (lf 1433759) (lf 1433759)) (lf 12752044182) (lf 59930162520133) (lf 3211553)) (node (lf 2214830101) (lf 8523358271) (lf 59930565189709) (lf 3359067)) (node (lf 125906229469349) (lf 8560226109437932765320) (lf 62129856946225) (lf 1187973)) (node (lf 4228259887) (lf 1531274456747122756) (lf 140203706269886) (lf 688145))))) (node (node (node (node (node (lf 548883) (lf 15302008932) (lf 548883) (lf 548883)) (lf 4228243495) (lf 1827015) (lf 141304358969537)) (node (node (lf 139273) (lf 16107044948) (lf 139273) (lf 139273)) (lf 12953526441) (lf 1603340847750594596) (lf 3162407)) (node (lf 6241624093) (lf 12953575599) (lf 62129722662957) (lf 3277151)) (node (lf 25841275035683) (lf 50032947060803) (lf 13577312605488510795824) (lf 12080021509))) (node (node (node (lf 319495) (lf 10201284632) (lf 319495) (lf 319495)) (lf 62125695688745) (lf 1558296054712582170) (lf 3187075)) (node (node (lf 46730922074131) (lf 136355146301546) (lf 46730922074131) (lf 46730922074131)) (lf 9150449853405299277976) (lf 16175145189) (lf 3522861)) (node (lf 6375858207) (lf 141300197744817) (lf 139104127639757) (lf 3285391)) (node (lf 1333088032240467976) (lf 7315628109) (lf 9445818463007429755056) (lf 16643981317))) (node (node (node (lf 237573) (lf 138549740404776) (lf 237573) (lf 237573)) (lf 434227) (lf 69825364451407) (lf 3244301)) (node (lf 10671562903) (lf 4094074925) (lf 136905372803241) (lf 3408193)) (node (lf 12953329817) (lf 46734412161093) (lf 69826572574827) (lf 3408249)) (node (lf 129204227498147) (lf 7449731147) (lf 16712007864) (lf 13422878792))) (node (node (node (lf 647175) (lf 128655746220096) (lf 647175) (lf 647175)) (lf 101167217803412) (lf 140752388325536) (lf 3277079)) (node (lf 1946378259) (lf 139101174472861) (lf 130857723322570) (lf 3457359)) (node (lf 55528357437477) (lf 48933703852101) (lf 140203907735727) (lf 3383707)) (node (lf 12684992683) (lf 12396716465226540220432) (lf 2089087) (lf 17046757502)))) (node (node (node (node (lf 10872733828) (lf 16107315312) (lf 10872733828) (lf 10872733828)) (lf 11879702699) (lf 14899789974) (lf 141304224751857)) (node (node (lf 1187977) (lf 15301640282) (lf 1187977) (lf 1187977)) (lf 16711622825) (lf 129757943210180) (lf 3309863)) (node (lf 14832378013) (lf 140200686117023) (lf 68726792429613) (lf 3195235)) (node (lf 11342766243) (lf 58829979607107) (lf 132507192107185) (lf 13422362629))) (node (node (node (lf 1368199) (lf 136349643374616) (lf 1368199) (lf 1368199)) (lf 62126769446957) (lf 68725718605909) (lf 3285391)) (node (node (lf 46731190542357) (lf 138554572243056) (lf 46731190542357) (lf 46731190542357)) (lf 3422904347) (lf 16712081641) (lf 3375413)) (node (lf 12819095703) (lf 7121298999747529801888) (lf 132507057823917) (lf 3408241)) (node (lf 128104984289447) (lf 15906480331) (lf 203417570787378) (lf 17046683653))) (node (node (node (lf 1286289) (lf 12080283700) (lf 1286289) (lf 1286289)) (lf 417811) (lf 2089183) (lf 3162383)) (node (lf 1253401) (lf 8389107741) (lf 1925227) (lf 3522881)) (node (lf 2885984291) (lf 97926681079912863791333380) (lf 69826572574767) (lf 3506553)) (node (lf 3288703019) (lf 100949364644900102929465414) (lf 68726792364093) (lf 1106010))) (node (node (node (lf 9961593105864873607174) (lf 139650862661696) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819308695) (lf 7181475939) (lf 3522841)) (node (lf 6107127827) (lf 1135012671898681516) (lf 130857655943338) (lf 3375445)) (node (lf 88255274378863047984037892) (lf 12101424440460528091144) (lf 140203773485263) (lf 3539327)) (node (lf 15906250925) (lf 16174948559) (lf 1720444884563509310) (lf 11275477032)))) (node (node (node (node (lf 303109) (lf 16912621692) (lf 303109) (lf 303109)) (lf 11745452199) (lf 66526426767385) (lf 141304224686273)) (node (node (lf 1543675923) (lf 16912449626) (lf 1543675923) (lf 1543675923)) (lf 136902151184565) (lf 1062977070777794724) (lf 3506473)) (node (lf 2214846491) (lf 1581121) (lf 110016824881924623227781164) (lf 3457381)) (node (lf 1384615) (lf 1679437) (lf 132507057856689) (lf 737285))) (node (node (node (lf 79791760533807327459983364) (lf 105564391079976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132503030849705) (lf 68725718556749) (lf 3482023)) (node (node (lf 83418980732527781374738436) (lf 139654889193596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1414164371881672730) (lf 16712016041) (lf 3506485)) (node (lf 35736342749209) (lf 9445602264933327044768) (lf 139104127590573) (lf 3539313)) (node (lf 8560118005452542083208) (lf 14832738501) (lf 25233924214) (lf 10201653272))) (node (node (node (lf 1679493) (lf 131953475846196) (lf 1679493) (lf 1679493)) (lf 33538661720085) (lf 17114587295) (lf 3293455)) (node (lf 10330573011789929414664) (lf 68723839311917) (lf 61030076801099) (lf 3408201)) (node (lf 11208532131) (lf 1630279) (lf 13503584176538449985582) (lf 3375485)) (node (lf 4094042157) (lf 16040714443) (lf 1711436585126035516) (lf 15704580202))) (node (node (node (lf 1302663) (lf 128656283091016) (lf 1302663) (lf 1302663)) (lf 12752191638) (lf 7181459491) (lf 3277083)) (node (lf 1946378261) (lf 1564735) (lf 62129722712141) (lf 3490133)) (node (lf 99517413499043) (lf 114912455614661) (lf 9372026984762365821102) (lf 1106053)) (node (lf 1433647) (lf 8855378520966094717072) (lf 140754603065534) (lf 12886089792)))) (node (node (node (node (lf 1351813) (lf 98966247473176) (lf 1351813) (lf 1351813)) (lf 16040452263) (lf 51133398212635) (lf 17249018049)) (node (node (lf 10109040946669330530323) (lf 136354743648356) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 106115288604825) (lf 15973810374) (lf 3244331)) (node (lf 4228112411) (lf 1441187618913386528) (lf 132507057873069) (lf 3457387)) (node (lf 1433767) (lf 6241787981) (lf 9445818464107210014896) (lf 15704342533))) (node (node (node (lf 7379454313395251101828) (lf 125355600674856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607913) (lf 16980353229) (lf 3211529)) (node (lf 98966516703364) (lf 4362575925) (lf 132506789388457) (lf 3440955)) (node (lf 10805829789) (lf 55530236715075) (lf 9298240007368015970476) (lf 3473779)) (node (lf 7181017131) (lf 5436465223) (lf 141303956185273) (lf 12080701492))) (node (node (node (lf 918828892453732484) (lf 109964048269376) (lf 918828892453732484) (lf 918828892453732484)) (lf 11363464594523139899412) (lf 17248788689) (lf 3227925)) (node (lf 828750302635278484) (lf 106115557138605) (lf 13355938164705535475786) (lf 3539273)) (node (lf 29139809902627) (lf 13893181639) (lf 17114734831) (lf 3473789)) (node (lf 7315365933) (lf 62127843434573) (lf 140754468700348) (lf 16644104312))) (node (node (node (lf 1695903) (lf 139651399532616) (lf 1695903) (lf 1695903)) (lf 12953526453) (lf 59930162520101) (lf 3277089)) (node (lf 4093911069) (lf 69823350956079) (lf 59930565189677) (lf 3391835)) (node (lf 125906229502117) (lf 1044945627757707400) (lf 62129856716849) (lf 10200743941)) (node (lf 7449485359) (lf 1531274456747122708) (lf 141304359002353) (lf 1187924))))))
set_option maxRecDepth 524288 in
private def p2476952 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb2c2ea49dd832e27724fec0b107fd27ee1a5848493f30b2c2e94627926a1212312c6270c4927de2da80b113eb1d3c49c83fe93e70b542ea49f1848e27be058825a93db121445e871493d701bc2aa86570e121ca24f4c1bf0386109421180eb01de0e3c1c488cc93c716a40b489e313cf24a424349e585fa17c24f1c5ab0dc302c40b4825c85e31d4c37042ef85e20164177499b87e6266a4f0c2870373065c0dc418985ce06224efc563033612824eec28704e9275e4eb89db887e14d42ed49d792a6275a4ecc1450882119a4ebc5db0bba11040c449bf86c626fa2a0c3bb00be11042a049d5876e0d4a4e9c3b706a927462b185a4939f024404a846a939b00cc06d49cb861a159c2fd49c9861617e24e3c2e304c927161af849e934716c42da46b193461ac24e1c9b10801270625884a08db71cd436d435d889a0d7420749ab93561ac24dfc561093d26f62a289bb8bd626e63b2863d136f1d142db49b5833a09e24d9c357094926c62de89af925a1d1a4d6c1f100bd26ae31989a98e8e16da4d3c29d0b8926964928756928f251c2f549a38eb61a424cfc29d126d262635880d18c661d1c2de400380061e9c06887930b7a006400a895f8e8e2416319890492bb0f044c446598526257a318c06f0c6219624a2c2cb05691bc64ae85ea8007030400180d1128a1e4c4bc878f1282006400a80130dde1bc431e86330dfa19a436b80db06e20dd409a835707ba103c23684450856267a4a2c9450c3e1e2a4a2c0d10182005c00987930c361e8c4a086f10c661a444a2878312f708c40d54975850a171a4b4c52d00bd259e17185de922f245c3a840d181a2259c3d34917834e1a6631d869881a303443b9c9910f15034606880c10ee625ec3d782fd122d1a4e3a5869292bb2494388477381a203044ba877312d21eba3b9c017002a1dcc3c3895d0b56097435889450c661e0c363861b063a08c43d1495d8ee625724d0c9990ba925763c386110c361eac4ae87a2933f10943cb499d926a23c24cdc52d0b4d26062988980933322ec359499791761bca4b6c1970941256e4c186908c7311542b985f4800725b44ad80030c71264e1b0849e8cdb065c49d4639802a004c06d866d0c721d3c2de496d92ce256e00180c10f4e25b417b82ab12b61e1c4c98017002a004c06d8261132b261c334499381821e9c4b689930b8a0a2c3c582fd12f61eba4c9c96d0f4e187c3c5897585fa25d210ec21d010525b63d38003018225b44c8c28b0c3e17124b6c96d0f4d245e4c68916931f12bc2e0498d850a17124b6c78b0ee6245e3c38917057e1acc4b6831a9317261c3634989878617aa4c3c75b0d61261649285ec92c7258c35749838eb61c4a4c0c53300bd25fe3a7897d8e1a19b24bdc79308261e3c227897292f312d42e04977898a17024bac6050f5d25ce1b0840e92e318d43a446718ea619c24b7c74912db1d2c364496b8c6a1d242db496992ce18143d3492b899624aa4b3c4150f2525962f783cd0bd919ce3aa8672924f16e449385ee92c718f43b285ee92c30b8c13f833292bf08fc19b495d802e005416a82610d5e1ac44ae86b28d2b1a5418c86370d95257631e86330c6a1d94363875d0bda0c642be85d292b70a1413b4959858a17524abc6370d2925562d786af0ece1ce24a9c53700bd254614b85c4929f17544a6c74712971d6c3ac49498c3e17024a3c9250d5d1dce3b9801111fe06740074945851e250e0cb82789283006400a8400927f091c12e493d8952171a487c2970b85241e25b892a8007000c06880c1120e243c3c1491d84fe09da487c019002e0054009879308021bc43198691034d241e00c8017002a065c49d8787048e097435b86390dee243a3b8c287061609ea35cc91d0d291a363a385b88c5f18ec35c418985ca017a001c907023a000c0008771018a199c317868d031124ee1408278927318e437b49378c22171249ac40112671c5c39a86f492631bdc497c70d0d6d24b63ad86f092570a6c2e3492991b61ad2493c745124b1d9c3b249238912237c2dd49218e921d2c398491f8db6247639a874c8d171d0c345491b85661aee31e86ba923309fc13c490781a204740008771018a199c317868d120d245e1238915802e005412e49138c26244614585c4920f006400b80150026000c3b8818b03f606ac4838690921f10043c946978dba1a5a486c4a90b811b7631c86dc92171b6c31b874d0b79242629085dc920f18cc3c989058de21002481c36109451b563a186d4920316ec46ec8dd0d6123fe142827891fb12bc47dc61b0b8123e617185dc91ef0d8425a84a28d4319dc39386a091eb091c165825891e70edc02f48f186961222470c3ad11c123be2498491077214bc02f48ed892612441dc835291c70f6447148eb8aea0f6404148e988de13cc27048e78b6217b2472c7570e371d9c38d48e38442020a470c3af0bb515962b285ff0be9237e38988dd8eb61d1a460c8c10011236e31b871691b318a400448d78c661bc41ff48cb801205ac46548d589d213bc0fa83af00bd234e0ae815a8ca31944322c04d0c561912468c627015618963128008919f02ac05988cd8012232e02686250ea6190a464c06f07ca193c3a986e8918f14a4293805e918b140c461c2d50ba5230603786290eaa194245fc65100dd22f62e888bb8c6a1d7245cc1970945) (q (ReplayFast.packedGroup 6 0x1cd63c687348e4f1eb4393470f8f521c3a386c7b10e191c263d087088dff1e4437f46fd8f121bf2373c7810dcd1b8e3ce86e28da31e1436846c38f321b0a041c77d010500ae00d802a8077006c01d403d803600f201bc087006d00d60438034806f008c01b4035804600d2041c777010500360068082801f1f6c00747398f96003a39ac7c3001d1c9e3f1800e8e1f1f7c007470d8fce003a384c7d7001d1bfe3e3800e8dfb1efc00746e78f6e003a371c7d3001d1b463dd800e8d871f3c007407980f2003a03bc077001d00c6018800e805f00bc007407b80f6003a016c02d001d0136361804c80df1c2403746498e4e1922316c7270c5900263a180088d071d0c34146658e86199232fc7430cbd19063a1864088f31d5423c46c18eaa1b8a34ec7550d391a6e3a9869a8d0f1d4c343465b8e96196a35ec75b0e751aa63ad86fe8d4f1d6c35e46578ece195a352c7670df9078636881e08cf31b44360466f8da219ba084c70d0211027e386809e879f1cd41e7464d8e6a19322d7c7410b5d196e39e85ae8caf1ce42d746558e7e16ba23cc70f08f10f3e37383ce841b1aa410641e18d4e0782326c6a503c1042633c8108813f196c04f406f8cae01ba324c65500dd0136326804c8c8f191c026462d8c920132004c62d00111656088859493b30a2452e49cb8c16272a4eac61913b123ae01888ea846b022c11a413d811204f209dc089027502de00a80b68173005405c4233811608ca0b8c01702e105b600b816c82df005c0b740c5804a03120c5c02703150d6e014835a869f00641a743e5811a0f9201bc013006d00d6009803487cf02341f340b5802a02d24e9c4c10b8d0fde01089d4807f00844e9402b805600fa121c09507ed02f600e80bc817f007405f40938126090a120c093048105260488148807700ac01d403d805600f2471c03111c50d4e0108352848b024c122435580420d520c1c01f0305060600f8180951b130c2e34a8b86c612923a4c7490bd91c7e39a871e86f30d841bc4a898eb216e2543c18506ae128a359c74b0d651c763ad871c8eb31d643a34a8587e611a228fc51d0a3e017a327c64f00dd2a0e22985fa9503113c2fc40ad815a0b7412d4a7f820a096a53ec3d309cd192e02687090c9529ee27a85d294df29bc2c04a79828a0cd2314c629001129de21585e28eb31d6c3ac85d294eb140c2e94a738c420fd42d24a718b0629be2e98a6d92961cba4b4c351091d14ee278858a8a5f14bc4b445398a72017429d45958226178c2ef859514cd29ae0cb827494d3067413e4a6780b6016429e4a65887e110402f4a6380b601741764a6182660c5252fc26704c6044405e4a5d8612031c13b4a5b858a219a476c8ed14b30084249473b8e7616ba10ec02f0439159622a856494af0d2c2d7848511b61cfa327c7530c9d29361238258948b13ec2e84a318462162a38ac503069617444cb83fc8de71d2c37946d98e961c52335c74b0cd517663a586d88887151427440518ad217d2027c297012a02440278051088611ac30a8a45149a18642ec880f1036204c3fb85b105fa28c44dc85ec946301d40288395146129562ff855f0be928c62a28a3094a725342de4a51882e16f2527c76d0b121cce39a8732949b18442354a4b8952292630885c0948f10444d7c5b5135e0ff2522c60108d5290e0be89b1895a124a497c9b107fd1bde37b892f04b5290625385a6947f0bf42f64a3d89e6285a51bc4ad091d194e329806e946b25844a685b4945b129c24749c98c0627224b0c4f50ba124ce47284e0917b13c424847658b6e140c45e47498eca1d9c3964717934a1752389c091011e032c14880e28c6b18d43a485bc8c6f0bdc31b85828c7b0bdc31bc5450bed0a5e227829688b302540478361096a0e021c2c0b104b90a5e40d8a2d0ffe11142158459100625844098297048e18da14bc5c50b8212d43fd84af101e12dc3f784a9100e0a5c27885dd057a0e1431b863382d2096449488f0870b13c42d4847f0bba0af44c687f304b21abc31e8384852f0a5c3fb82310c6605a431bc98d0fe518ce1a5848b0e261c5c31986370d221cbc37a81ab0b160dac1fe429786960a5c15187f30fd605a405884131266122a4b0c81b0ffe25843f98a35146e1fda51dc2f70bdd28e62d885b6946f16c421589f710161faa4fbc091011e27d6065828901c5202e20a89f689af27d42dd43858dfa1ce43b284230b5e17ac1c284d70a8a202a51ac5b1088a26de4db863d0eca28ba518c5471017139c40549618ffe1164516881b088a16c4048808f12c218f43a28a3114661fac06580e2946710542dc4a31850616e420a87ea92c316c43b285ef05ee16c404889610fee28be17e85ee945b01440278442945708c40d44a298462160a513c34b07f928962a385ea8de311bc27985470de2121a511c19d094928860ce84a2926724cc2024a1f8eca18f450ec711090d286e2dc8a198e8e18cc3898486942f11bc243498993120982068c0d10e251b3e4fd834b126918ee31d86ce917722ec38a4a15850a098a509c27f067128461a48484941f13ec2e94a0d88de13f41a68484941702841334a09857a098a46cc46f09e61212314c7550c5118ae315834511b11946328806e940f02b412d4a05848e0afc12c4a0389e627ea321c643009922f645e874894031d1c319875913ff) (ReplayFast.packedGroup 6 0x12ac1b08a210e4d2e16223889695d32ba42f7876b0ede25c431d8b510c322e062db8aa390d60afc5514ae985fa2ba43b5897116a218642db886a95d30bf4181830506ca091c2f58545170221b443588690f161fd43e08a250a9a16dc4338a5d0ca61d1c3a68b550c821a2c4c1898712ae219454e8169157e0b245478b7f0a0a00dc2438ae9034d2e062f5854506060c1417b83650c321f8440a88b3115e15342db8a5d0ca61d1c3a686410d16255c5c18831006e051c1448a9904460cbc15e8abf17012e0e4c389830f5620543f0824716ba2dfc5c0cb3f11412dfe0b4850504ba121c0528aec949f153c1138a4e859b0b345bec50b0ba52dee0ff820903512de616685d2949f293c2f64b77849e0ad2575c22d0a0e059c5754b558a4212ac5aa84e896eb12a42484add82ba2b725b9c47500112dc6354842896872d0c09d4b27897612421c5c15516250d6632586a30596091c59340ad86060c14165824716ba02b447a825b14ba2c8c323815f014a0f84004835907152dbe4b285ed02be04841028b6d917e151c59b4b6b892212542608352933326644ff4b6981622d9e4ff8b619332096a593c8f5164e2d825b2c22d0a16160a12fc015002e097a5b1c08b0b112d8615c815f03892d7e0198ac506e60cf41ad4b5d940e2a743224b5b85fa2d6615f8a9096af125439e84ec96ab1cf424843cf894e14ac248438b8c8a190c45f86250a9a0e2c1e74b53914e11bc44f4b518b6e22ca5a7c3e309ee16025a6c033139a036405280c4969710941cd8428969306144d94b4786ae2d1601983709687192433f43cb80660f2a5a0c19f094929fe1238a7e967f12ac4c94b3b94ba2cec1cf8644967b14842f14a7f859229fa59dc5e914ba16041d38644967322fc59bc69d03892cd61ab83730ff12cce2908494940f091c1648a0688f3001c23c4b318b7223745664b1f963e1daa597c2cd0ba6074c1594a5d860a0c0c45f43cb92ba0f2c1b944d789ae1d1c057894b14ba0b342ea4b2d8fe6003437e4387870e108a595c7470e8a1a9c49282b5083a17ba592c6a716492ca62178b2893a70a444e94b29964227fa091c12302320362593c11f160d2c9604c82b90d7a080c5894995848e0b2c4ff85d3074e246c59180fb020a0ad412d86b30d7d1ac612382cb13fe174c1d386b11646040408280ad132a036a591c43b0c5a1c0a358c165153a076435881aa96431d7458fc97114712c761d3843b0e0a013454e8b1b8c5e1d4451c4b19801a1b4258bc00d0e1d246e123891a962b218444188710516274a589c4d50389000e00a80130006035a588c0cb01c12c3e1ba87f8961b1adc4be80d69617293454e8b0982be2332583c247153a096c31680990cee03c2480c90115392c0612382cb160a25943b587690d66252c3538acd153a27fc15a8437160219c43214b05848e0b2c324864f0cee2c144ff85d3086e10e4321891b953a074c48d86ae960b091c3ae87570d661aec58082b4960702cc12f4b01848e2b3412d80ab01e12bfe05583fe898b13142e44afd94722bee12382cb0e8e1d144a589870d4e27fc2e98a9d149a2b3412d83a702be02ac32186470012195c338869b08ea03c457cc1c505710d063278341117d2bde237885495eb21542a3885695e702bc06d4af186960dc21a0c643068218a2577c4b1132518ae5768657091209343154aed88e611c43144aeb8346121c574c47303151c2e318870b0895027604e80c495cf088c19b495584ba11bc4aa4a1d8cae2872572c19d005d2b8e0118027034d2b86043808b03550d061a083fc95bf25c435f4add8676125256dcad103892b661a5848a8d4303c435081c495af22742a3889a95ab219c2a3886895a705a42434ad188ea196a567c7330de92b3612382c9159702cc12d412d825a0cd2564c6730d3a071415c809901e12b1e28c8ac2958b00cc1ba4ac3894e1242560c46f09fa138255fc1691356293255ec16909152aee50b88849573231c2ee4ab78892111c5548ab588ee18a455a88be94bb16e43a38745125a1aa449283fd084a108c2f785eb01da0e641e38a5c956b0c0c2a988e69567156424f4a9d848e2a72558c4a909252abe2548864955b032c06f45138a2601343924aab896a21fa554c4750d792a9e526815d09212a96249848f03e60602551c845152222b2550c289153f032c13b4a9d858e2a6e0b28258953306ac0d4814d03152a5e19d815d09252a5617e8862952718ec3b74a9184620c622e5c2a30b952a3e1828a5d8606194252cc4af0b8527a62e2828b05222082326c167058208ac0df864c93af0a442e2480381de2332361c803001a1b0a4b1c2470d791f9e15185c48fc71a9438d89e909c1193627f864c8fbf176c2ef82e7118d1f6e0c281a88faf0bf44b1873f857e1cfa3e9c2c506311f3e01981aa8f97086c10f815a8f8f066c25243d581020f5427781e903951f0e4168a3110391efe45584fb11451eee23784848eef1ddc45284fb11391ede00f8a588efb007c00e8266811f023c015477789ea140c44d4767908a21643aa889e8eb7024c0f781e309d11d5616585030e9626642e94753806200bc252454389ce07a42a1473d82b21cf23a5c16911e91d0e133826503e2060a3a0c4b50b8d1cfe123816904b107a627381e909dd1cf60f281808e7718644eb400f8f4a003a39cc7950e71))) (q (ReplayFast.packedGroup 6 0x111407382e70f52204c45989d50a86227c0b48aa3114e11bc2798a1c8a87275440987a90e750b9e22285b70e8e1d144c3892505ce2e142f685450a8e22a43708831028e11ac59f83eb07e20e542a142e78b6e1d1c4c38a9d048e24543a6895713060d941738acd0f6e2b9c0b48ae315c2097432280b10c7e1af401b847108e6069c0138b7e95cf16dc3a3898705ce2b3454e8247122a1d14492874d0e6611143e8879d100e20144ea888f088e2a8c44d85470bda0bdc59d880b16e12a8e3ef8ab905ca29923dbc445139e1d6c25587b68eb71114107409f848e02ac077809e85cf16dc3a38983088a0b9c0b48abf057a1ffc3ca89d5157228f444242e7910611143ff8795041f275439d40e7888a22b445789a90f461f6418b8365048e260c4c38a9d110e039c44e816904ba16dc05880ab0e9a1d1431589570c7e1aac01b81fb8356069c0fd823481cf27543d2880f0e7503161b28707154603143f0881516a21d1c3a6874512ae24942f785eb05ee0c1418185450a9a194c45f86410d162e0c4188037028e0a245738a98818b091c06280e70f52204c4178147041e1dac36c86b31112196c5c68aeb167e0d8425584a3043e15dc22683eb08d5083e40987a90bde17ac51282f70a8a229c1448333066e0b9c46a820f0eb52e4e1f28b91809a1bb25c7c429084603bc075842d119907861638165045a06fc27c81e0971b20443ee87a7113e05a4238847315c62dfa581c24705922c0a5bfc247153a2b3412e88d191a2190a571c34d0a0a2af2073c2470b6e1d1c3a687451306261c4ab8925122a17bc2f58a2505ee15142a680e7167e2dc40b48ae104ba02ac571862b14b92dc6550882895d7242423cc2e70e75039e4128b91028e220c1448abf057a0cca062c247019e0314409803b01ce17bc3b586b3111202c44f7825d057a05a444f8909167e0d8425584a30702087c1f5857681cf031440887dd0f4e091c07385eb0ed61da435986a9153a281c44480b113de097415e82ab02d2227c4848895114e2dc4212839b071a2a3a073c303060a20443ee87a7048e15142a3854d114e2974329888916aa1a7434580b1113e05a412e86b50d5e236c4ab86bb15d60d842528185034615f455e8487069a11cc5768a8f038a039c16482b8818b0c5c12385b70e8e1d343a2874f1306261c4ab892512fa281c2f785eb144a0c1418185450a9a2ba459f87d11106201452e86530c9e02c420a86650cf6097409e815f01aa031423c86bc95d3281c1238915153a05a4570825d01621f2452e8b7f151d2a8e45689bb0a8a1e941b08ae509491c1e1238ae9171a199e3338ba115461c1c3ee881110d60bf45c94707848e16dc3a387450ea224b44c389250c762a7448a8b8f16b225942f687f50f82217c2a7886108222b34225844910c5112e32488bf0e0e112c3228347173310b41fe4b8f85ee0bf441080cb04fa067439a4aa39742091c5c787dd102221ac43d82fd057e08c40198aa30d921b1c36286930d661a9c49281ab03522a7415a82b312ca17b40af820902422db25c7c2470b6e1d1c3a687450e9e1d444c387330db624944be863b153a24545038b8f12ca17b45ac854f0fea1f0442f8417173221825c7c2fd0fea1f0442f8033082e2e5c5c74ba1848e22b43ec87a3101a21a417e82bf0b6e1d1c3a289870d4e249454e8a0504b60ad415989650bda057c0908099040a01bc45f86290d462aa40e24667973a2a4c435878d0b6e199c3a28821124a17bc2f582f70a8a032c5348752973f129424f819f033a133429084e90e7a072c24a805d06a52a4e17e8b59152617ba333c5b7136e1d1c3a2874f0fea1f0442f892512fa17bc2f583050606153432486670cfe2e225cec8ad173726dc4344b8d811e0c5c30c88b3115e2e2e5a8887d0e8e1d343a2874f130e1ccc36d892512fa2e345c58a9d0f5620543f08033082e281c5cb8b8f0bda153c4458b998162273408d86490cfe04f25cbc95d07920dca5c7c5e9151e0f8c2c083a515892e365a8874f12fa1d14492874710fa22bc45988150fc20c5c04785ef0bd60c14181854d0c92199c33f8b89171720c44fac14713e92e264c38417140e2e1e09e8b4c95d32ba45c4862317032e345c78b870c5e261c3a886c717012e1e5c58b8d171e11145c385ed0ed61dbc4b8863b17012e1e2a28547170e16dc5cb4b878ea218ec5ac8b86972f21ac453873f16aa227a5c7c44505fa2e1e5c38820971b2e2c1238b8d171e16dc3ee881110d62e4e55182bf16df1b2436386c50d661a9c4928a9d149a0ad45b782b2971f091c3a387450ea2260c4c389250c7624544b285ed0a8a151c2a78b8f08922e4c5ac87f50f82219445f8b7f16b92e4e1238b9113de0afc5aa8866971f2e3c5c94b9590c21cfc4414b9390c61cfc4474b9196aa22125c7cb5511212e3617e886b0f161fd43e085b70e8e1d344c38733153a281c4308b8d1676202a5c6c44710c52e2e12388ad0fb2203443482fd057e2e2c2db87470e8a1d444c386a7124a18ec12d82b5056625942f6831b01fa04841028b42971722b443482bf048e16dc3a3898713de221a5c4c4450c3222bc5a887470e8a261c4928b850bda15143708831170f0d84065840e8dc3091c59f888b0dc222825c2c2f7170a2a844184b85930e260c5038a9d0f5620543f08247170a29745478b7f1142) (q (ReplayFast.packedGroup 6 0x2e5438382bf0e7e27bc4eb88288e0f091c432816904ba02c44f4466790d20afc17e880d0fb2091c44984470892199c35789870d76249436382b30bda0c64102822b0cae22fc26c8155166d199e308873f0ccd1b8623786328cab031432a86e1115e2a4c43646e18dc22a4c308870713d11d6e22085de8e0f1b84549870710ca05a4123875b0ed61acc12e80b110c11d6e0b486110bd625e442f803310c202c41a5825d0d6a236c4ab8abd0afa06aa383c61108f617045498aae8dc3184443487d70ccf243444e4655932203122f0c1691479150e498840089bb12a44a4444b8dc2148402785da81cf187c4bc40c5848e031442387ed0f72211442180e7106e0bf415f89b90bde2d442f689650a8a151c420844b107e148427481bd05662b7c2db444b857e091c2db8747130e1a9c50282b3056a058c0b581211671039e0628843108a1ee43c187ed108e091c0738839089620ec20885b50e8e1d14496892516a2137441f834b107a111c22488bf0d7a10040558aec89bb16d43a289250e9a1ccc3a38987125a18643dc87850f061fbc3f6824715d6210441e8547088e17b435e8ab701562bfc2188b3b058e096a225c845108620e404786190f0a1fbc4fa881d082e16d43a38745125a2494512884115d620fc41d82e7869602c420040e7818a211c30c88430f721e143f787ed048e0d94073844513aa20f4223844905ce20fc41d8aa31082151c23784f30d7a195c39787690e2216045a88a0d11910f2637483e485cf27543c287ef0e75039e421824701ce20fc1738841144a11bc35e876885cf18643c287ef041f1f7c2208aa281cf18643c287ef15d62cfc1b084ab0946087c2bb844d041d031606280e7048e199a0f0cb6f16b1039e062808f0e0e0c5c07381e1171622ca0f0c08f05ce0f2443d888903c2227c266887b0696091c40887dd0f4e111444a844909ba111c22586b50d5e236c35d89250cae2b8c55e8b510bda11cc28388bf151e1a7416480eb16260ae2225c16910221f743d3824704ba112c05888bf14ba20bc527814707ba11aa26ec16910221f743d38545079a153c2508185117e112c35a88db12ae2af42be81a2889705a41238a9d159a097432280ab15c62bb446d865483c320443ee88130f521e9c1238aeb114e22542a384470892112c3b587690eda1dbc3598ad10cb61a9c39981e1159a11dc5a78a8f0c8a191c00488bf01de070415d444b8892111c2a388110fba1e9c18b8b510c9e19ec4fa882f0162104c22586b7127225f41ff89cd086204f2225c413117e2a745668b5d08962b3c5a743c9811e16dc3a6895709ba2d345738745124a2d4436d8747130e24b44c185430bc217b418283c90eb6111c44043c9953a091c48a8411159a112c4ae83c9172e0db4019834b13ea20a22f0c5b70e8e261c3a68957169a2b9c3a2892516a22a741238915125a260c1e685e108922d544e74b4d8046009c3e88169034d273e2db874d12ae2b9c3a38987153a091c48a898311061f2455f88bf059219142828349157917864408411111e2afc1a585e1144d150e1238987122a260c3e2887510e205a457185430d79137622289cf0b6e1d144928b510e8e261c54e874d0db61ccc49684dd0a8e17b41828b6316e22d3c5a68b7e96c702345b14b4d888e16dc3a2892516a21d1c4c38a9d048e24543a7897d125a0c5c5c08411159a112c32286630cfa27d409e8b4d0f692e063e488bf13ea2d744124b7f953a091c48a88010f9a22044fa8411159a209c2258033172d2dc612389150f8a1fe44398871088e2b344fa8b3b1016208a26ec247122a1b8426e88770faa2024442844708922d562088acd08952d461818ae98a9e17b24a9c53512a52b9e570816910091ede41286f1828e0a2419945e1857a2af421584f10bc11376370889085cf0b9c43d84dd113e05a437882e710f6137444f816910221f743d388a711120d2c3db876b0db21acc571854311e11ede43d808f048e17ac2a289f5105e2e7c01980b108260d5c12e83710dba1ada26ec8130f522bac4538a250ede078440987a915d6229c2a38a250eda1ccc5a78895048e1da455486a90d4e1dac40887dd0f4e2b9c444865b08ee1edc5c78643151e137431280ef05752b9e40987a9112a2bac45388110fba1e9c1c68889171e11dc32d47b7848e0b2407582b909ba10a2173c08f0b6e1d1c3a687451306261c4ab86db124a17bc2f585450a9a0b9c04782970dc2133454e8247122a1d6c56687b702d22ba45718ae1151e27d43da47b790ea1f44402849f08222a3c1ab83e3068e0db23adc88315d227d441246e195d61996290801f00421252173c5b70e8a24942f5854d0bde0c0c1828a250e8e1d3c4be831710ee1f5440489f50c9e194c415867b0cca2e2214bc9cf0122025414b846c81cf22b445788790b6e1d1c4c1892d130e039c173889d02d220343d187d91126221c2088a2711e210b42a1c47108e62dfa173c80f0f4a1d6a073c8ad10f216dc3a7897d0e8a24943a686db0e8e261c40687d9062e023c2f785eb060a0c0c4fa882d140e105c1e5864f0ca619ec3328b86818b031407388af10da2d4417e896f16b1039e5c080e7115a2a4c43540e797362a4c2db878b0fea1f043a387451306261c4928a9d0bde17ac51285450a9a219c5aa8865157e0b245478ae310c103163838247018a) (ReplayFast.packedGroup 6 0x19e17e883713222114036884305fa20dc17b82cb048e019c0a8875d0d66096c0588aa1103905464ff842f1079019e59087b90f061fb416589ff0ba60b34284806709a101b6422806d108502de0a8816e815b023c4fa406d96421ee43c187ed059627fc2e982cd137614242a68a8f00cf28e446e8a7e800b055432a80ad040202dc26e84190ee60b2c12380670d7e10643b980050d8a1abc5ad806c800b27fc21c82cd086e192c35182cb0ba613d421782470d76249451e82b316a200140e2406d88321d5416585d309e2091c4f788f502ba199c4328aaf0921019e035806700da111c58044198ee6137420c4773848e24544c387730df71b1c5ad44dd8eaa0b2c402890d0952187c3fa8b5b0d921b1c359894b11ea174c0ae88bc88330b2c123841909ba1afe3ae87570ec61acc35d89250c7623d454e82b3056a2d442f68b5b02be04842a381c50d46273c03744dd932a1f2433c4419888e25944d28994868302c406b40b7815a080426e85e905fa0c0c2d982cb048e1dcc4e780b70d7e1d743af87570d661ccc35d892513de2b3447a825b153a057c05587d70682160428484f5151e111c1ac43418de60c0c182895d0c9e2a3c1a086fb07c610623ebc24705961acc12d80ab153a2b34217843706b22b4458546bf93fe10bc4c88a9489bb0bf426e469d873e1602333c61f13d113764c8886089a32c8c2238a8e840302b43eb880d0f461f6444382cb048e08043ae87570d661aec49288f504b62a7415982b50bda25940af80ab02420814329806f00121a8c56d42018596091c4ff85d3086e10e448d864b0c8a1c8c10085110e961abc35d892505660ad42f689650242081445f4201848e08043598ad104b602ac58542018d7e1dac26840ad8596091c4648a93015a17bc3b587690eda252c353873313fe174c16682b3056a142428184f504021fd4113c4dd1009080635982470596096c47a815f01f6097c349862d0c96191433086a30dd60714034806d0a9e089c1008b07085e199c2c48387835200cc1f241538a06162a056c8c906060c1454982cb048e273c3b980b7015a1d743ab86b30d761a9449288f504b62a742f58a2502be153445f869d038a0ae407b80990c8a2b243148433070d02de4c887f4815b0b2c2e984f50a1227fc1668a930eaa1dcc4e78303048e054c547862d0c96153433086a30bd61dac3b4876d0d661a9c47a825b06b2057c592842f016e02b458a49cf93221f020a9c303060a091c53f80fb0d6a1abc4ab86bb124a0ae42f5854d0afa054c0e286a30d3e273c037415382be054c0d148c98596091c3ec87a3101a1f5c2f7876b0ed2252c35389ff0ba62cbc15a80fb074e192c39186470d660b2c123874b11ea096c288815f01322b4400447d785fa26444344767866608440f680928cab055432a87670fae232440887dd0f4e0b2c1238a4f088e112433c875d0eae1acc35d892511ea2a741598b510bda057c5b646798892111c165824713fe0b3420e8433086a0ad43228679117e1dbc5a84a4f8fae232444a4a3d8596091c35d8925056a2d444b281211609280628185808ecf1f5c46488110fba1e9c3b3862f0ec627fc1668895088e26e23b3c8c905fa21ac165824704b602843b348c98596091c2db87470e9a1d144a589870d4e1ccc49289ff0ba60b3412f825916a229fc28484f502be232415a8b2b0242200458348c994fe091c165825f0bd22d8c32183590d36107457c44d1856613442f647df8e8e252c4ff82cb0ba60e9c4c38a7f060a0c0c547844715f62c723ebc8ad110e2ca4449465582aa19545ce8a930fbe21ac3fa85b70e8a24942f78a010bd51d9e44489ef03c220ba32ac1550596091c32a87670bde1dac3b486930d6625c44a586a713fe174c16682b3056a142427a80fb048e0b2c12f88f504b616dc0af88110c8a190c31686eb0d3619840e2806900da089c5278201160e0f940d4842f0066199a3b3c3030596091c3ef8915153a1d9c3b5876912e2252c35385b713fe174c4088a7f0a1213d41ac842f11111d9e3ef8303060a17ac512876711921f5a3b3c545048e0b2c12d8a010ece2cfc04789f5105e02c44444a018a9a2a74123891506060b2c2db87470e9a252c4ab89ff0ba629fc284857d0c8e2a3c4e7c68b00462a624dcc433086a2a3a464c8110ffa16dc2178a008fdf1d5c35284228faf23d40af8a9d10221f5c2db818b0e8e1a2412382cb04b6252c35389ff14fe2b223efc2cb0d5e18bc49287630ea217bc2f589ff0ba60b342db854d0a121e9c3ee8811151e10d444a47d7810e022c40885b70d7206a2333c0ef01d602da32ac8ad110e2c6c165824704b627bc050882d03c3051c1448aac82ab03140f088471086055433345af927216ba0aac6110f721fb41238913106e0bf415f883d088e112441d86550d5e261c35d89250cae1b1c1598b510bda055418c88bf0a8e08bc59b4655857e091c32a825a8e0f08a418c4667922620dc15f82fd048e17bc3b586b30c22096c41d86558162275c40e41e1818a091c32a89910cce1f8440a88af10da0bf415f81e08ccf199c30884450e0e1ad435786b7130e236c35289250d8e2d445ad878b0fea1f044318a4b088e112443288bf02d21784360886710c22b8c3158007013e03bc1c980c1084e103c4bc83630856118c2ed852704851c1e30882471496)))) (q (q (ReplayFast.packedGroup 6 0xce251ec169143328642db495188ae020a36ec61f12a11b3636e86cc942f11c4239862493d3015400d801f036e06ec10882448a8705a41a5854304b9275625787a4939f10ac2ef49bd854a17124d6c00b0c3e186c3c6800f0a06230c3ae84b713571f5c36849a9803a006c588499586c20dfa4b5cb0d04b9255628d84e68997132c2e34947816624c61a683451199246e0b58a168a4b1494291805e92030ba4175805e91e717742ed82e905d623ca465c5dd0bb6124408a89ac8def1bdc20048c98b0224842db48bd82fa12423efc2310b111f5e16a81690d7d1ede2378547090a1eb651489830e5d1e6616c8139063d1e0e2e985d105b20b5c1cf8b928d7f1b6435986ab890e19e62d682588ccf058c465465b85b6143c2e9462b88e6092435e45bb850a09d2211c2cb085e0f2e12d893107fd0e0e2b985fc85df183454042ab824e22fa12fc197051e06da0aac621052e091c1fa825f02aa02c4177816904ba1abc35b8925127217bc2f684450a8a118c235814506b210543d482ab11650d6621583fe85df188414b889f11421e7420a85b90e8a24942f785ed088a151423189d5055729944c0823482ab0fd43108297111622243ca888302d216dc3a387451306249415585ef0bda11142a2846302aa168a12fc3f50c420a5c25e8383067600841a8825f1166222c05884150b721d1c3a2892d124a10142f7842b088a118a12fc6210a5606242f281550b4d0806006802c8057097c033862b0b9a08041778621052e0b2c17b835900561afa1acc25f0c561e64333425f80ce18ac2e6820105de188414b82f704be0d64015882e86b3019c3158b2106b103960a380e486b32c6c165867884bf18ac16582470f06097c44442a9855223d212fc0670c56173410082ef04be1aac181c41710e1097e0338621052e033c01d8b210596019c4ff85d3085613c41e54201840218ac16582fd05ee019c12f879906b22afc181435990ca18842dd425f84020bf417b80670f5a097c181c86b0c42196a12fc62b05fa0bdc03387b704be217c310842284bf0b2c1818305048e28e420887470e9a2404598894b130e1a9c36d89ff0ba6097c12d842f086e0fec35e8479160e0d6426a82b88f6f18ac17e8303060a1edc594878b0f821fd457e47b78c562c840338621052e0fd416589ff0ba610ac278846d028e00ec1e547ad840218ac3ccc2cb048e1e0e20c89ef0c5e1d8c4ff8773885e2252380c353092d1afe4178abf10511ac62ac84a08d570b2c35585b8840318ac16582fd00ce08044358abf10ca28e4355c7471296261c33cc5d311ea13c415442018402199e31582cb11122afc441420180ce188417b82010f6d196e378882e88471bc441142018f2a019c3108297019e00ec31582cb040218bc3b1875113fe174c21584f10796222443884170b710f2e310829707ea12f41c0846d0b4e167456183d9028608e411e800d03010806033862b0596091c47a825f153a096c0ae80a5040222243fe87c910e2105c01985b90e8e1d343a287df12961b6c49285eb13fe1ac41e589b88403188414b830505ee0fd444487fd0f922b0c27885190a5e08042e98885028a10ac3ae8757110211ac32d86a5124a111423a84230bd60f1c55a462b80ce23f40a84479811a021c5874429888e17aa155c4f10a362aea0aac23d14c9054617e82f700ce091c0aa81510f52204c459886b0c2a0aac15e8189087e0fcc298846308da111419581470b4620bc2a2894713dd0aae30a86f1105e02c440987a9041e229c155889f02d225520a8c2fd05ee091c0a882bd083210a440b886d10621884015c14705120cdc0f682f5022a044423680e507ea00aa214c247057a106455f82fd0852185414b88650f3a20a41728479028e299426ec3f308d911e60c4801b003a1e040a3828901c910a62958247057a11e20a8c2fd05ee091c0a88abf083210a430a84dd0b772194378882889bb091c29584799352261c12c82a982ba2b0a0a8c2fd06060bdc2bc82c702a20aa44508429082a16e43a38987101610ac17b82fd085202c4123825d02ba21b440b87ad1586080631082010a5d0aa62bc830305fa0b1c0a882a8840305141004151848e11ec0b485b70e8e1d343a28983130e255c48a825d169a02ac31581510d790aa630a829705fa0aa422282ab10ca1e744ea89810bb90aae30a852b0bb90aa62db861505560bf417b87470d52177c2158425111e14ac431879909b9055644482fd00ce0554222888b0ffe1e5443089d513020aa455f873b11050aa644582bd05920b1c1548479110616dc3a3871d0c2a0bf443087950ffe1e4c3e487fd0bd2083c4408885088e2b0454744798c2a0bf443087950ffe0bdc2f28a65047a0cd42308a4082ab1ff417e82f700ce055455f888b0ffe1e5443088830a5611e426ec6150bca299411e833508c226f42d144d19356096a214c86d106218843784235847a168a0aac2470f9208d44b58154846b26ac48a4201866a166423641558e020aac16382c9110205545a58a8e82ab1dac2f5870105560f1c214415188e61a24355818b046a068a033c155000a210c03387b90fda0b2c123883b02a217bc5a885ed12ca151c10087b90f061fb433c883c82a31da44a581508833105405885bb11ba096a100c75d0eae1acc35d82b3056a048403786a311ea01b60a781d10389) (q (ReplayFast.packedGroup 6 0x15c3ce8055001602c40d7873505160a1c38786d102d216f43a38987127d06be02b879d035e091437c862f0e7d0916058824508010b9e1a589350325091602b879d035e0c5c02a8251019e0684153800b069606de0db86fe837715140c284a0836f12d4010801b132906be3c281b7035e1d1a0dbc00b00aa0a3c54941af8f0a02c402b879d0042006c005890506961bfc25c899482ab08ac0b381a282a30d2c5a24083857e2c8202ac05500ae1e7400581bb010605443d881550da206bc38785bd0e8e261c3be874b0df906be25a86070b91055602a875902a306ec0a884b9035d054604180570f3a002c3688151001e1df43aa86fc82a3002c36881bb00aa054426287a882a3020c02b879d0b6216e43a389870e9603563be8788810706ec02a801b00161c9c56486fd01aa1ec404186130e1e16c417386e7035e1b4432a815102a906be00d801f036d020e0dd8083096a1ea2041c05501aa020c3d840d586162724122813104ed020e02a86190b7a1d1449282e70e9e25f43a380570f3a002c56486fd0b62020c184814304ea0ccc19b82bd035e2afc3684083925a16c402a861900161b9c56486fd03760bbc041827701821e54058835901a9020e2d8861900162b2437e830701060fac56f846285df111451d8021003609dc13a840d089a0dec041845d04220cda173cadb00a9091618589c90c0609d42fb821f12a106ee3c88795001606ec387801d003e26a437382450f41097e18582ee848b015c3ce85bd0e8e24b417341bb932201520c9c1690a8616b447840c5867e11c42444055803a007c02a8791048a1e8202ac78d0016097c3878055018a003c4f486d10b7a1d3439983610042006c1be83dd0fbe151424f40c58f1a002c3be86fd057e091c12f870f00ae1e743ca82450dfe0d7c06285bd04ee09d43a389870e7e096c3c280b1032626ac3c040c58f1a002c3be86fd057e015412f870f00ae1e7400d801f05ee03143d885b10b722afc3a887850c7606ec111831886bf0154010801b07da0d7a122c0550016097c38787950f1a006c00f85bd0e8e260c4968987048a06dc3c249d587de167202ac01d003e01543d049ab818e020a468c44f0c12014202ac00b04be1c3c2de8747130e24b44c187950f1a01543d288d109661e12468c00b1542091602b879d02d21dec3ba8011069623c45138abd0b5a11cc23883a708022b2c54d88d080ab002c12f870f0b7a1d1c4c380570f3a1e3402a873f0da101562bc80550036007c122425f8016097c49b872684bf002c3be86fd0f1a26ac30d825f001d26ae3c6800b0efa1bf42e489d504bf015c3ce800b0a0623143ae825f135526c62ff85f892a30f6c04146138c26170a12fc01b003e12dc12f47a184ce1e223acc7b1061629aa122c19714d609140d846f18232046c2f74245842609120dbc197036d031618883130105015e02b87a90042007c55840578042002c00f89b10da2124c2538495001e13c4378805705ee031439387590f620c2c3c6866584620c6429fc5d307ab252c36340c580ae0bdc378801f0042124c25587910016129c00789b10da22b042de87510c7603143d8830b15221e32062c00b003e008424984ab0f222b042de8745124a19943d0805705ee129c007854711cd015e010801f092a13c424984ab0f22002c253800f13621b4402b8545093209d413e80c100162b042de874d0e9e1ccc4be858304621cd459582890dfa1b9c01980d701621e5202bc021003e125424984a700aa002c02b8b37018a072c393853f0eb213bc3d885fd07aa0e52062c01f0042124c2558b370f22129c4d885b3003a17343328ac10f4216f43a2892512a21ec42d880c5149e099a4a8c9510bf9293e005800f0f6203142a3827f149d2cde0cf84a51663102c13e47598de2008400f849509e21d6451c4a4f947e1e32378c01f0042124c25587910016129c24a89b10da2007415e82690dfa1bc43848665149d1bc6005801d003e0af413486fd09e2003c02a8057099e14fc56085bd0e9a1d143a7873312ae24944be82bf0e6a2cc42c182230c321bc417b830b11ce1ec2378c2bd00161bc419a86e7026a00cc06d80d904ae03040d3818504f92cc62a285470f620c2c30185f680a70154029831106260bcc2b280829657007400f827f04cd2ca618585f69363008400f89b0964b0dd41dfc371077e0f9a590c789003a007c15e8268963b0154029801d003e0bcc1344b1b867a233258ac34b080125462298950931f10bc2ea460f8c1e263a589c42f07fd2a6e1688a9a96230b4412c8b0f83aa0c62586c68302dd198e322866296171b1c4a589f2961310442dc4b0785aa0c620b2c16516112b2e1698aca960b151c2f64b018bde25943854afd85aa106206ac0d5026a119a262c61d09892bee5b085d295f315443274aeb8a1a2af41d185d095c70b6c5be436f86da0dbc20b80348d1b1af43464adf8f2a10ac405435f86be0df2062c00b0dfa03143d84adb803a006c0724ad1896e171a567c0b108452b3622b830f0c1a17e2564c01d003e0b8c1344ac188221e5207fc31d01fe0c6255dc6010be92ade1b48404956b0b0418c4aaf8c32177a556c16b05a20962551c745124a28fa23ec94b08fa17421fdc3fb04b911f649686bd08fa0ff2550c4b10dfd2a4e2de870e949f0b2c3934a1d82d211bc50e4a41828e) (ReplayFast.packedGroup 6 0x51c2354ae58d36190a56fc4c90b4d2b6e237868c88b7116c19a4acf847a0ce2564c04f0b3e167411e83f30dfa06242f24ac18486118a55fc1e304812ae62d48952934b28fc4d289e89563067c2504aa18d7a1da42f94201809e08022b8c5710bed0dfe1bf838107620d5254dc12f11c5087e10f89f7809e27da015c251005500160d080048f6f13cc3db40678bce019a549c5b11611246e27f891a805706840154a6588262d7a002c5e70009297e2818a708043005c01041b7802e06da211c2470845019e1288066933310444cc4a53848e2b3a501c5b10bd5235623788d4855711bc50141958ac6065208ec08d0555027608e809c8717074c1c543ed82b20fb2527c04f001a1cd24e2c9c50b93013c00685c8947704c413e4a1b832e211210ec04f043927de006802e8df319bc37c49c184fe0c2c13a49b982f61b424cbc0cb050609e24bdca5313f10a961658afa83af0a942e341a383b6075c0d1493f854a2b42494c9291499007e0b4801e903705640c147d785aa1f5c40bc75d0ba5204e0c78274901f055c368480788de13cc50d47ff8abe27023fdc36109622aca3fbc5a90c651c5e38b85ec8fe72a8c2db47eb82ae060a3d9c5070c851d262a3874914511c4e28d85da809f013c3ff45b982020c6a04ac43508661912042c64f059a26e43d8404f809e1fdc4fb808481230b6403ac4390ba901c621b834707f9013e2dc881b00ea204c2d880950122013c232844500e228ba03ac713010901c63b4894b00e101ce14885c680e324fc40b807300e201d4361877b885e2562114c2290ef5170e285822f0b0516e604a8091009e113c23244d78952170a22cc0b104c10a5e019897a810b1fac49f881700e601c403a808510260a5c30f87f70d8610bc26b88070b72104c22c87fa8b7316e43f98779895225d22dcc42f016227cc4cb8b1289af24fc40b82970c36203c22c87fb08261c52042c7eb082a013c49f88170f660254048808500e601c43bc807508ca1114227881b0d8616c421784d70b7127b652985d293d30b142e949e7817a09a24d5c3c1079a160249fc0950122013c14b86110c02204c49f89aa9393151c51f49ad8c6a1daa45cc4ad117118de31b8318935718643fb881b05fa206c4d4cb1f0b6217ba068c0d113f526661a58922932b076418c498189f6121a4a9c50313d9254621785d0927f111423249198ebe1742482c28301c5240624485ad04b923ce11f859e91df05a44f3873e91ab13cc26f48cd8c760c62465c26704c604440fa805e918f07f457447b18ba2175428482cf0c850eee1dd811500bd1ea6208868c8f4b18bc17585de8f431b64359867909110656259819509411e762868a108f2b180c2ba830d0bed1e462f689650de207fc45f478d88222c523c4c3f50c4211b23c2c019002e122a3c0c04d0e4a14423bec5b711be2362373c7eb001a1b9a3bdc22f0ca1002e00588f28eeb002c4804201801608023acc00b12a5149600585248ea7002c55c473b8016232a387c00b15c901e6005807880ef002c03b402d801600b203dc00b00f500be005802e8063002c018452f801614ba37ec00b14c9147e005851e8da3002c52f454180161502333c00b13011956005873a8313002c0c4464d801623ba02fc00b00bd18f600588d48c5f002c463461387560e52303c545094917fe30a85da8b93002c3a943ed83ca072a1afc00b06bd0aae1e082aa86fb15a4252435f8a8a1d4a173c00b005e00b448c40578016015a107c6010bb506de1a683450ccd035609a846880af1864107402182ce0584466401d82c6092412e401b81620b9a008c4c70b91002e005801100361e2400e828505061c3c37384150e71007606a801b8022008400e801b00160d7c02b870f0822105437f8781019603741b0840f08ba0dea02bc1b700ae1e7400585c70b8a18444d68726836f0d7c008800b05221b9c20981b6835f131c47d4055933223d2008c00b00ae1e7402a80110f020a0c37e828d0da205a4144878d05221c3c041c5bd0e8e007e4c38a048023015402b879d001606bc3c4828504fe0a04387878d0da216f43a8863b07da020c2ff80110f62007c300800f046213cc18c870905ee014e2b485f6802317fc02a81af0f1209fc3c68053027204dc041837d00160a1438780570f3a0a0436885bd0ea218ec3a289250ef61dd400882fd0b622594473831903fe08c445f86310c8a1cac27e85548bff01540d7878904fe1e340298139026e020c1be800b050a1c3c02b879d05021b442de87510c761d14492874713061dec3ba80110bfe1ec417e85b112ca239c18c81ff0c6208c445f872b0aaa191450687948bff01540d7878904fe1e341f6808300160a1438782810da216f43a8863b0e9a1ccc00f8601001e08c4514863d0631014e02a81af0f1209fc3c6808300160a1438782810da216f43a8863b06360c7c17e82310f621e9400fc3ed035e1e2400e801f04d2015413f855f00a6150e2ff85f6898b1bac1dfc033077e2b121f6c055035e1e2413f8b1c86fb002c02a81af0f120a1438780570f3a16f43a3894b04fe1e341be87270a1e0b5c2e9437d801601540d7878905021b4413f878d04560a1438780570f3a16f43a8863b0e9a020c32683190e120bdc17e87b10ad218042fb435f80161ce20d7c00b035e1ce2177c4b312d9091630b85dc835f))) (q (q (ReplayFast.packedGroup 6 0x17c1708b6e9773093c32b45fd8ad217f25d1c19117452ede0ab8490976b12b40ba88ec976712b4250480381d6200a5d8c92d07f92b4e2278a548f5b16a4569440d8bc213cc3d6409d870602720e7c27d039e10343e34bab94d200bc13e4ba78bf217d4189841f11c6103a5cfc0cb081e2a042fa831311c52e3e065828904f5150e2b385428b630a342d8490388a62aea331c197120516c618980c704f515d6058842310d9107e0668574839f00b413e41cd882a1044411409d813a16c42d587af10ba20643f2870d111a22640a5819d039a09e413e82f70cc60d845c5887f10de104415f8b9f10920a3441980b104b61abc35b89870d761a9449c86c705660ad41ff84010632073c20e841f067a2e3a5cfc09d0b622174386819d039a09f43318b8b10de0afc1b0887f05ee22342d585a90c66228c446887f082216f43a38751130e18ec5028b591755198e2d8870d033a073413e84a5174e103a0e6c5b10e1a0674446809d10ba032c066840b1066128c2528b9f174222c4455866310fe240c2558849039a228a331c5b1019a1c340ce840b173e22c404e885d111a032c41980b1082a12940608663114622e44bf8848975f0a345d6c08f01b92eae458815d16712e9e07c870c974b087c2514ba3895a128a5cfc4a50ac2158c0064b9b819a0c2413e4b8b86c60c241838ba69673129c4764a51832e0a1c25989358f4a2772331c34b019603345d08833115602c449a82aa839b13cc4f141318426168a04ec5b107061c3404e819d026219b45ca840d01f21292098c5b1070602742d98849039a101c0ce8a21094a0f6c07c8a69026208045cd87cb02f613320e6c5b10706067404e85a906c2288425284ab096215141ed88a3116203e45348275026208045d0827f0f9622ac437815d09e61eb424340f987b604cc110800c813b0e0c2d881cd06c221fc5be8833173e0d8c5288b39109200cc0ce814b175221bc20b835705ee20643d785ab0b7a1d1c3a687510d4e255c36d863b17160dc41b98af3073a2e8c0ad81bd05760acc04e80f90cc52e8e2d8817b11460d2c4464b39833a0a043368173025e08041098b389717105c2de87510c761d3c4be874d0db6255c3f288190f5e0944019897f06e20dcc06c839d02722bcc321862d0cc22e2c053888c9717189419e80b895e70eec11581aa94a316c41c1870c91a704e457941cd8b620e0c386840f0b620e0c0ce84a50a8a28845be8833039a21bc5cf82f7018204bc1378ba3174222c44558b8b1146234c279872f0e8e28a45288849120621fa5c5c4ad0956212443f8417171507362d88383173e09fc1848307174a1c340ce817b04f212940ad826317420b7c0e64ba5870616c44518b9f04fe0c245d288b116fa20cc5d4888d082a16f43a3807b11a71c744c185a9033a09e42528545174222ac27988e9090e06f44694ba98612087413f8307040209e25d3c00d00612e965d18279033a1c325d1c273173612925cfc5b107062df44198ba5174603340608b9510920944446870d082a06745108275094a09fc2a28b9b174221bc45888ab046216f43a687330fbe160c1d08b9e974b102c5d1ca690e192e862b6856b04012e7e11885bd0e9a255c40c87af09f213cc45184ab10fe00cc4bf87cf035202bc0a68b9e973715842b1820087072e6c1c14b9f82e22e763418646973703341898a6900ed2e5e2af860b0bf523364668762972b0a04535438387060c445c1844f17262e52538c23114e12e56018840e97270674006857315152a0e086814888ab067c4fb857315050e0e5c1827d0706067c22a89f687072e0c13e819f070627da5c6c11301792e2e52887510c761d344ab8033046225fc0d583190142057415e826a971300ec1c04b878ade17f25c1c5751706102c2524b8585e6016c0868115048611925c1c19d00592e0636880bd00b2060a4bfc0330b7a25fc06b49178066245c2de409383d6024a2bac5730aea08025bfc70f04f12df6387899696e308440494af98aa62be25b7c0bb04c927664cb80cb153e27641ae821c96db10bc21342e185c20b7c02f498b8632262c12c4b618c022a025afc28111952d560f381cc96430c445904b4b837a13a204ac5df0bb614c43ba40858b621d1c3a2894b124a2d4404a80850a9a111c5014085860a021204ac745124a2d443a3894b059a17bc4b284490c9e22fc04a87b0839307240064b3b89562712587c3890ca124ce2378a0f09f624ca4f5c5b111ce25944f5499583be26521ddc1db161d013e02783ba9197013c4654057809e015a005c04f00151dd602787748eb3013c3ac4525809e14923a9c04f0ea51cee027873a801b013c006452f809e14ba37ec04f0df9147e027851e8a83013c2a04667809e199a32ac04f0ca90626027818891d7013c475464d809e193201dc04f007500f6027803c91c7013c471405f809e017a31ec04f0c7918be027862e930311bc4c04b39809e06c4481803c963307cc1344b17809e2c5a54dc04f08ae115458b43b388ce11ac1d9824292ef186c4bb4a6d809e2c623d2c04f04f2128c54d84a08c3b29b42c041cb89da139c10d81ca8543013c3d285da80230a8430e8010966f0f4c1ca49038972240a595c1750f952c862ba85fc963f13d442a4b1d894e12821b6c41106960db2479c62111e52c5616b822f06312bee341817095d3) (ReplayFast.packedGroup 6 0x8044fb893a96871d1c2db48bd895a22f207ac11701ea2d0a384c00d0e11322e3c18a3095b7159c61947b1833a28842df82748e6b129c24f42cd859a1cd43d848eb813a2b6a117c22f09f2160a2d8c8b9032e2ecc2d888ea9767065c5d94c8989f208b42c14c878696270a642c87b0696227a55acc2d04522ad43224c838582191249dcb2d127629b251ac00d0af228d2640c46f0c7d31fe43c89fb113931f63f88ae70fd931ee3a685b69633013c58c4c7982f61252472c4df11ca2f4a63bc8a908de228263aca630bc531ce42a885714f6216a638c2cd07aa2c52637c8a7113e13ec4594c6d90da211c450885b046205a4635c2bf048e262a5c0c7a514d51d0e5c087428e830a743a049df93be0032634c54711d12f3e2ea8503179d085610a82110941319e44688b11156228c155887e842f085c10d84a098cb22744168843003621e262ecc5d110d318e43c854710ed2b5e56b88a287a70f5c1e98a22843b087c10e88e3094131861108576805f00bc01884a298bf223443f885d109220cc00d88a298bb151c442421f8946087c24f4c5b87ae0f4c24f43d989420f642514c598de20c6a328c79f0faa20243284bc58f361f444028650898f032c1488bc5153d075e26381d698af169c2ce821504813156066820098a713cc5144c419882215a5e2c21d04f125a62968968977727bc4194571861a15c237fc00d0dfd276e17d8bd692ff02cc1ff47b1859a1ec23a4c4f30e91195620b897e875f17d422b83ae812b18545dd86fd012913be30c865513b606221d7c21d094a172410c84ef178a0ebc59b4783811a1e0a346c09d0d1928d604e8a348f5302743d4479181161e4250ec09d143900ae2f3802a805b09fc01644d1813a13425dfc09d177d038e04e80e2919302744644917882e245a50cc09d1431248e04e8922800b09440024a47813a291a4d7c09d135d049603d81248037104c00d49d9850627625d7cbaf01bd2c2604e8b089593188456442a5848e0a92403c09d100d1df604e877c933302744cc4a3d813a28f220cc09d08311d9604e8764901702744054bd58a662f52601c24718052e7e2278b9e9467027451945b5813a16d22dbc09d0b6d314613f89c6977b113c5de444b8c32112a027c1f5009d313e044808b063d31362908490980f14842478c070921312e1db848e98931a6439b4c4782f623b2603cbdd07db301c1f684ec8b97187c2e54c459106213c44387551075310e0f8805e9883214c2798854987f20d4514884a8b5f16bc1fe4a0b869621fa30ec61d0ba126760ae8a0a84cb0d2c1328263014205744ce402d975200b261ec1eb03e20cd261dc1f1092906de05981b6861f0c341878b16987314dc0bc8494903705f413346a186320c6c0fc81170d410e8e1d1881a8c7b229442087df10cd0bce31e81e705e530de5f585d10baa140c1628868986b00343714c33862217da618c14508d11c165f685d2836f02ac0db443d809a1c1421e4bb997721892096c133025918fe1238656806b18fc01a4c2f945e212a5bcc2cb10a929062878b78806b00d41ba429f853e2902616c08901160c7240dc3a7090916e63a8863b0e8e252c16c85b90ba901d616e807483cb079440d430382d226020e6c1cd06062092538ca3f10c11cd621c84370c8509ee1628a70824b01dc39a807904fe09ea08dc125023530ae16582470565046e08d80d8865b118c196846496df0a545b74c2990d60b5442c4c2788c20cd251ac00f146a1c225f3c03117cd309661287bb10a930963dd8abd10812fd643a8883082620a2197c23f050e0cba305c5670c162fd25fbcbf7108d308e4578547116d308616a8a7a983f219427d8866983b067c13a4a5f8462297a60dcbed0ba930662ea85d114b613d44ac8868982f28fc4254c1585fa217a609c101063d09ee4fb820104f5247e48f8ac4982313d42c14c0f80ce215a606c06710a92c7e58f88569817079c0ad4c09916e21bc5ec89e8838b29fc4ff416d84fa27dc0b6802e83330ae415a8203038905b60cc827c820b2e740b640e381c604144d74bcd979a20fa5a0cb410b91301e273821b09d906360c6815a980b140c4fc49bb813a26ea601c2cb057130060e384ec805b09dc13a802d033208025ffc56304722f0a5fec2fd10c92fee17e886c97f30bf44334bf782d2216a5fac2390b4529165f585d5148a296a5f9c12f04012fc64468067109d2fbe4ff885712c22152133c28104cd2ba63068ae897db0b2c162884a97d725644324131844204c25f4c27f04c92f5611e8bd497cf00b42074be592de2a425f1c8b710ba2f644fc43298652118a5f0c8b717bf019c42d4af595ea21725eec3ab06a52f6e45a806710b1000e001877e8d9b1b341b84bd9915613d44584bd7848e0afc15a4afd911a21bc42e8833116a091c57e4a89813a13ec54445c5851e17125eac6170b452f4e3bb85d297a321dc2088884979f219416a8852979b08c44324bcb8eee228445484f3115d2f2604e88a311561df44584bc78c46118a5e2c221043213a23e3c00d04421f1a5e1c6210b45257e18983110019236645088d9115d2516123894491b3236445440e392be16d2070c0e101c6042c05f4bc184fe098a5dfc46f12450ec61d883528eb7188457446558c321d6c32a4bbd88a21134386c00d0e19137631084dc97770ba429985dc96df)) (q (ReplayFast.packedGroup 6 0x16d43a389870162141c4e180b1003a120c0528261020e24c229ec6110bb504a6095812904f9117e3f785d088b317b438b8769085e252c4498a75111d0d0e31483430c89115e27483d709d9107e2b58a8a881f0b5422c43f180fe020418a400f846228c4278800e86ff115c006437b892612441dc88ca86ab104c58983fd00e202bc0538b1a865b18846184329966e13aa0cdc323150500b64e781cd00ee066c01684ab02f62e8c59f849100761514278838107ba1634464845e805b273c0e6819b06fe00b4207835d088a11445a0854513ed00b603b819d005900fe4198547105500b620489cf039a066c03b832d0962117c1bf84b90076129406683f1005a09fc1f5827506f60d5401f832919350fc65d085450076107c1ee83f088bf20b420a8886883f0dec01f8a4f178d0fc62db874d0e6618f4464858909e62f321bfc1cd139e01dc2278973033a107c252419b80ee066c2558a20833701dc0cd832d86fe128c0c8803a833701dc51184b10972211401d88ad033625cc03b8545065a22cc51a8a4f06f60fc41e8877508be033429e445f8bba117c2f1453d9742003429e81f30f95293e1aa803f0772326c2f1812915050cb644f88951112140c21789510c3a1d743af83dd0db21ccc1bd8a2906760d5401f886b0916016c196815d13cd28d6171861912ce17745c68b190df9066e03b8409089a1144227800d043e2d040cd84b10ada318413e49f78b6e1d1449289f7082a280c44649f7937620ca4e7c361039b07344178889082621ea487c61f121d253e3c2879a927715ac47fc56d001901e603c80cb0cd90a7e02f823b053d23de25083d90aed01e61498197172a31445c580790d8602f4252856b14a2299a471c547115901ee259823f036501e65d48b9480ef01dc03d80790019237e21585d08ee729f42524771832e12cc3584739911a10bc44c47278ee622222b1c5630ac20032386c61903120cca384c39f14611bfe1418a9e8dcf32343ae46e38abe17ee304844f0bf5134e26984628d872ecc01781971172238c09782788b9317ac10585ee86fb255c36d8a2b150e0dc21afc3b70e750b9e2be831e824b0c4c00640318bbe11043a9400f8f9e2b74562400d801a00c43718a6d024a1c342e4800f05ce30d45a0821f0a8a12ac0b6872706be293c373874d0e6628a4278820f841e180437e843f0bba0d4c61d435f85ce30d4006816d09de1c9a0b6c1250e1a003401885c9001e1b0c4fb837d02da2c5c37f8a35085e1ce2173c6e314da003401889f7024a1c341be87090b92003c279816d162e1bfc2da874713061784596874d0e660b9c527835f14511726092870d0abe1722092c77102da2c5c3718a6d013a003446f82f70056049459648df82da2c5c37f85b50e8a249404e835f0bd91dc60b68b170dce1d14492809d06be28fa3b7c52116ad1b8e3b7870d02da2c5c0d0809d0dfe24ec12385b50e8e1b8c35e476f801a00c44fb84a50dce1d14492816d162e0804527809d0a8a28fa373c16d162e1bfc2de435f8a8a1722100c16d162e027437f800d0402268c1af8745124a1b9c22285ea8dcf00345f34201840227dc3b8870c8dc7003401889f706fa128c38484ad08de1b8a263c23f099229ca0b6c00d00620804207844f02da2644527416d801a1c3447e800f06be00c4100840f088a1ce437f89f711fe05b413c84c7165a0bdc14786e70be229b4058876b0ede237c11886f30c7616fc18c8b0707fe0af44e787268dff003437f873887f30fe412e46ff929e23dc37f8413098e1b9a47bc94f13ee23da4a7c00d162e2f9c2228bbd06be26ea46fc00d006227dc25148bb86c20dfa330c0af07fd00be0cb84ad07b22ecc0178a6916563152122c2e30a560912269c10f029111f61478a8c874b253c2db42538b6a237c4c04103929624b44c785d107fa077c08183a50c8618b402686610da61c94269847d016a094c45d8ca30d7911f6003809b08fa0d3a269c92d07fa0e94354834b067a144445d80b50136026435e84d316d922ee49683fd074a2bfc6508624902f174445d8abc8d7f1afc40b4c838586320a656c2c510dd32ae02686ed16491efe3df88b69953223c44b84fb1121275e589840113a321f41a588a0919f21b421788608f6708544e841d78c221712008c88d0022075c45a46358a0a1eca0ebc4110c690046467836504a2075c4378011095e172c62f48cf99560d94505888d11461bcc36c88190fca1ebc45889d7116e01c42818485091611cc238816b119e10024ebc88d06ca282c4eb8ca899571b646568caf195622da657c88d0826275c4194cad911a104c41981d710de12bc2e54cab911a104c41983651416228c4588503157a24fc42449d78c22275a0ebc2bf06ca282c44688a30d661b6465481d7109205a433c88f099531bcc41980b108261002070c0cb01c1329e0b485030d7d329635989f11119328e50b84750a21328631582490a2211dc35e4c9f8696260c4968ad9193b26742004c9b87e20dec01f8464814b092c052825c993312ac2474c9787a20f6c2354c958c2217742ed8c93887e1dd2648c87f111a104420988b5133e20ca568c28f15a12c2e16a823116160c62292c9f910a10eb615288588397149424a817f02f6072c1d6805e991f1dac646c9710b6d282e4468a0b114507d6642888883df07bc0fa83349277) (ReplayFast.packedGroup 6 0x32c25784b314be31bc48484170066027451c86550e9a1d143a786db124a25f41b989650bde03641d0811b150303f454047a5844a16e60668baa844b2b041b18a450eee173417b8b8b183e2b140b683130f7e2b3c25784b3093631bc48485b9147208943a38751129618ec3d285cf06312b3e3878a4509412b165608b8b05ee29142e681f7033e0c443df84a10b731ddc2e685b9095e31ba2dccc1f148a027451c87470e8a1d442dc894b124a18ec3d289650b9e0e9c62c8a809583291453aca2300ed29163bb85610ac60334522807714da29a2522c7770b9a157c3df8ac118de29cc6548a75152610bc3a3894b14892b0647e8776953f00cc54c4a7394e61ddc546c4b107b12756310856313aa2a3254bc621089a1144546c56302da08e42cf4a8b86c60334543c9df00ed2a0e14689438196250a540ca7d1136143c3284a7d8a0213ec5e24a75910a13ec4414a7390ee13ec43a4a6d860e0c240064a5f905613ec4144a4f8c420b841998331028a08f402f47a598322c74522460b8eb6182c1bf439f8c8618d40b5848a85ff0bfc473404b8f4a09d201ac04b074e0e7c1a18abd006928d6378813c91e712cc47949f788920c042f749c785aa263a1fdc48107f52686308897892570bdc01748bb845a06a237cc15703010df6019895706fa2a5c14b450783522d241b844c988021be406b44bb897623ea263c14705120cda1edc50702ce2b62100c92b007612d445d412d847e0fd426484c70b4e146c29585330cce1504196814507b604b419a82210401259e22880c912e5251e21c86ab815e24ba168c50705a205ac355493f8a9e0bfc2f648e58b6e25344624103925a040c58948df849602ac12e434395da121c242816306850d460bf835116dd235e26788e48cd302bc334440d8a8e10322dfc4110b7d205e2b484e68f8f211c48b887c8f6322bc423886d052e21f23aac831108e195443e4743919e218a38bcb7f019a2e0a335c4150162270a2dfc42d068e26ba1cec42d073a26ba2ddc291105915d60bd815a87af0f5c4194339867215d419942df911a20cc42e80b1054906365f689ec82eb05d40c6421180ce207a0d6c24710ae271c17182630c320b8c4b385dd02261d640f9862f0a81024e04982df04ea2e545b8409384ea0cc41088263035a024a03cc2e300f217722bac213012509864a3826084b3268412c45239162134e60780b9813a22b405c82918522032c5bf40b989a6027445680b90a46027436e88ac8a4721a404e88ad120e210c142852305ee221c2698879105a104c2d4898d127a184444e88af04ca0af42ba84d310f20d2c01984130b5220343d1875d0ec61b6433586930bb218ec3ce88d315e632aa2bac887131e224a291c52309a6027445680b9120e25d44c6828509521ec43a14523813a22b42918975093616ea291c4d3013a02e445644d3813a22b422cc4b507b30d84510807681c302e449f80b9011e03821d9c34b0765038614880e087a3231416a8ca70eb90ece28188168293057447640b9932202e2087c8311116052443e40f98eaa215205cc0b9089a1144204840700ee2d0407c8a688173181405c83b3095e01dc0ce8a6904ea102c06685bf1446043c64b83d109a50ece2578077033a0fc41d985bf04f2102c06687c68767043c10ec12b076502e65688077033a181447d8a4914420f64250840b0a8a29a417b821d04423184095857511ae02e44168825104e207c40e842f161502e617b857511ae02e462f8c450a460b5405884590b562d9c4f7842f130e224c37d883c8a47215c5f6883514be214a05cc2f711ae052c47680b902ba13c429187170856237c3ae87630de618ec61680550f7a1e1c42b8851109e213458a835491af22bc42d8be1108e31b42d5823111da0afc0ae898a8cd3234c21888d70cd1052642d884700362282087c3b3021e05222bac8611042217c20988611042212c2ba88628c0b27dc3028a8092bf257c1b18a2293ef181403b863912bd273e42b89cf10a5130e2618a4893630e345874565887e06222a1c5650a862b6c0924749848e20d22a1c54306fe26c22f8caf710a5176e2fb81330be91086123885c86bf0d7c2ed440d89e628a439886d908de1d24243815d0e5e1c7446a87b7073216ac39689250be20f1447489710b6e1e14353840d089210840e082b5057a28d450a87f10f7a27da51ac8110fba27de64188be939f2134155884e821f0ecc02d810f158125a60a38621067112f625e896893970c2c4e5837f172d272e22789ca9213210427d883e91c3027403348cb8dfa0b9456747ef828e11b23e5c843139221023b7c87910ee3054582471794c20c54232807f048514ee399853a8c270b8c2efc6190bc915761508031009e325229bc4c114910ede1db855c87db0fb462d861283d707ac12041cb97ca16f2005c52105422424005811503950ec62ee85df0a6e1bf21bbc37707610dfe229837e8d2b0a6c546429d853a24f231ec231058a0bf434a82968abb148448485db022a017c0f88b6a876f149c2ed88e1076e1dba2adc55b0aba0a1c14788b5051a228c42e8771115611bc43782bf048e027432b86af177622322aec19709662e022adc19709660a043d28b9487af186c30f88b1052e21ba05cc48f09220fb439e861307ae13a204bc0d901b6025c05c40a58ab61574006401d882a))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac5d240e782d20b544f987d704b21d74287824b04921acc13087a0803f007c348405d8482017419440a38eba1b643d6401185962d9a005c00b11fa22c2005c8990af2004407388a30016075c45b888d085e12a4446826502aa039c45180a310fe2124247849106760574148883307ae104c5d8869084cb055430f886f0af2004407388a3001622dc051887f109213c4254829d113220cc4468413085e0df448c41d7852220cc2bc801101ce228c00588b710ba028c43f888d0162104c211889882ab039c48688a28017184400540e78af20044051887f1092039c45b861100ae1574437885d02d21cfc35a8957052e0552073c50308f60a440518a0b111a21fc424883305be00cc20986dd10de08c44f4827b0eba151434985d90a0d028e07380a31219039e0eb8977096a2924073890883af2174074c7410401028e25a80a312ea2172051c61f10de12d452488b705aa274c4198ca5111a1d744c78898802322c445580a30eba1b64074885d04ca004443f81d71092178429b88a2802303a442e80a30eba1b6445588b1002221242f088a309520a3a008c265098603a442e80a300221d72147ca4904cb22dc07480a30eba223442e86b308420b2c1488bba81d3028c3af8733115622c401f80e910920a3c45184f30dba0992147c03f1156028c3af873301d2212452588b1116e13d413284a9121d09964588a2910dd03a634a829b01461d7436c88ab1162228c265887f05562232051c88d014622dc44c8a49095222ac458803f114613cc23780e910ba12d443f80f902ab0a4441940f988260552074c8ab155611bc279861110321ebc3f2836505560d2c64887110e32189c38d893911d223541fe81bf03860e6c1c784310c86189405389a71065028e2e68c090dba2f8a01fc0a31292028c2e38605014615144c980a3007e03a407c829110660a3c424888d116e2f64437887f082609941be875f13d1099601f80e915822b5a0aac0b10d9d042634b8a2a81f300fc30288b0807f00fc08480b915a2303a01fc0a300e6028c4ba8c5d0a8e179c01f80e9115215342a780a315ea2de407c894915a903e612380b113de0a944c386c701f10426051897481f315f4284850b05ce1e6409b865081d3184405185c081cb224c2a388908147039462e85e709fa04240748af501f2028c2d7882a8147039462e84fd0212028c2f380e915ea09342d684a915ae12d4631834b096e151c2a987a3101a16ec4498843082600cc14282650eea0b8c1cb8ad50cd21b9434886d7164a1ba4376804d0d0e062c0aa46e5930624b464e848881d3039462e84fd01d116be07285e709522b5c25a8877069612dc42088a50b5a028c209801b00662bd41428265057a0b8c56a8bf904620c6436486c70bb2327c2bd837489fb03942f384a915ae12d425b80a30172151c4208877052200fc00d8af5067f0a1449b410981ca31742f384a915ae12d425b80e915ea03e408488a50faa1e7c4048891108221dc415834b08260cfc4c1892d0d7a0f6c200847108e6029c00483fd015e10b4323433f81ca12dc42084b510ee03e441580330826179c2548ad70696229434886d706ea0dc41ab87da8213039462e85e709522b5c25a84b70a8e11bc3d1880d0b76224c42188790d7a295c209803306961b5c27f84fd0b5e2c942188b9081f3267c05140e981ca317425484b5096e094407480e50a8e12dc60640e985223192072c605014622c445584b70952212456b84f308de18444c8886f131a23bc42e40a3895212dc05180e511522104452889b0dba03e2072c0e50c0a308a072c605014612a45e584b715ae03942a38843112603a446d875f159d03a618186dd10ad039625480a3096a12dc0478849113221fc56b80e90e3224e44468a0b085e0ff42018413014220cc15180e481d322c42f086dd15e9028e25484b7096a18143728c2301462b5443740a38952181456b84b5096e1b942378bcb158a1f643d1880d0b7621e44218893116202e42a98551159e1d743ab87610db224944c087bb0f3a27dc214816102ce0cfc329864300120b6421a813901d2028c0844acf92a2221a562c4a90c0a12d425b86e50a8e2b12372c60515ae2f2c45288a91082224443388ab0a9a153c2ed88a50c0a22ac43b875d0ebe1d5c36c8733124a1a9451883e3159e121424581670dca16a421a89f70ca11b9623888090f3e1f5455c89f70ca218c445f86e515da0e4c0748426959f21dc1a58884958b12a456b84b5158321fc45588b11322223415588db0ebe3022545c34b0f752a06171833904c510a64fb864f15f210a2539c54d088e26ea10bc217157e168252fc98711e91f6e2a2857f0fb61292522c44f08cd242645b886f114622c41e888488f7f22bc63488a8843b12a4039407f80fe08723d2c22117e5176e28189e8876f240c2ed8c3300190c4e18883130ae60032005c00b076d0d5621783548eef209c05888808e1f21d441c885f0fae2132081c42f020519561808c58844b188411f812387ea2b7a06cca450eee173411280d90bf61efa06cc2250b721e941128ac106c60d5c53987770b9a1c3c006827d03ee030454580cb095e12cc52f8c6f1212105c019809d147219543a687450e9e1b6c492897d06e6036409183a112ba2a023d2c22515820d8c1ab8a730eee17343d2870f001a09f40fb80c11516) (q (ReplayFast.packedGroup 6 0x694406800b178a140c2c582cb102a1fc425b872e85370a6c2db400b834a203400587f1059620540e2808b011a1244278802b0e5e162a0d2c00b034a2b1c40241a58fe20b2c40a83ed030a069425b8690834b05a4045808703490fb60e286b08017057416588150fe2022c04483ed0fea0b541c5831f1022002c36343ed82ba0e2c4c88810871716dc35c8ae085970b2c40281c50a42123c1f68c4c85970b2c408838b080906ee0e2808b010e1b2436586930e6606ea202c0570fea11ec0d087f1003e31f2165c2cb101a071404580870b6e1d34399895703772d8c0dd81a88597183c40881c50116021c151c5b70e9a255c0d481850d610716021804500c2018c0328041038a2f14045808d05462044257880d05960e2c40a85030b161cc4397869312962b842e9815d057a28521c5c6110ab90b2e0d082a3102212bc4068043008a01840318065008207145e287f118fa1a4434989870e621d2c40a82cb011602345b1858b0a8a13c4274853d03cf079c37e43298a8a2d8a165c61100610a8e021804500c2018c0328041038a2f140d0808b010e16dc3a689570db631f40d48ae1030a05741c5880d080a0ca413482a30596098a202c5b3132e00b21d4c0cd17410e2e258838b0ff2105c4cb87e886530af4194438b810e02342ac84b1166a1292194c08b011a0c343fa82e309822052186c5b712de313a165c0a1010e022404685b50e8e1d343a7892d0e6625f406d87e9052a1ff43fa878d0ff212c4518880c854702842788483054616d43a3874d125a1b6c23c84b1101a140c3fe881514ee1012151c5b3083e1ff401684110ff20d844b388ff094907160e284ab094e203425488110116021c15185b50e9a1ccc4ab81a9030a181c5b142a38ff206bc4084233894a2e8413c41c589561fe42548357102206bc043808d12160dca0d7c4110ff9057e4638232823f00ac5a140b7816e10d4219864a816f17542e882d90a1a192a036c23b00bd00ae4c38383000a297c0ae802b116202dc424874b114601b4079852f158503ee20b891f0b7901b60058383005622d404e80b7130e0b2c123825b14be21240af8a9d0e961f9400b8005096e252c4fc85d5074e18b43c08703035e10ec055806c816f0e0c005802b116a068405b898712960712015c02b023e002c00288ad129627e42788a5f0b9a158c07d884517661dc4637411f80160b2c4c38247023e20bc4f78888823f0a3c1c1807b028201f4530812f0596261c123825b014225cc5d7407b94be252c4fc802b09e2002c00288ad02ba03ec4228287032e01ea07dc15d02d22b0c44f402b930e252c16585d5005629fc05bc09d048e12dc52f801712960b2c2ea89f9074e02da015ca5f129627e40ee82cb0baa0e9c04e8017000a12dc4c3874b14fe00ac3c0406d802a10dc19486468057252c4fc800b0d4e091c35e802b09aa30aa002c00b075222541d4894b070615e44fc850315c60b2c53d85d50d4e027452f811f111a001415180fb180601b40a78b0d0d3d0a8e00b894b13f20b2c18685d4823f297c00b809d12960b2c53d84b70d4e261c12382cd0ce21a6c036825b129601d44fc86a7048e02ac35e80f1023e30ac4a282a307150ea64a582cb00160e0c2bc85d5130e263c393888d0f2602740028a4d12960b2c2ea843513f20c361d384b7048e02da036c2cb048e0ad4601820300d902de05b86bc82db18342b8816c855318342b48b2880a31834186837f00a20aa20b6c60d16522b342b7816c85530b2c4a582a907510c36165894b05520c341d4c1d70ba90c36186860d00a50aa615482cb129629ec44987d90f4602740d7c94b059627e40d785d486532dcc35e41af874e12dc1658247035e1af2154c94b13f2234406c84f1055106be23b8501035d0ae6441842f111d0a2e3ee87a7118106be3538aa909aa200c15c400b8c0a002a05bc1dd173a02da005c28b0332252c451800b13f2140c0d788b0854701a4078428b8596252c4fc84f1130e12a455341998652252c2e681990e8627fa0ccc28b12960a8c30f82cb09ae0ea46028a5912960b2c44387a30fb202e421781990bad0ea64a5898f11050a8e30f898712960ea415185cb09ae12bc4478c0511250ea616582470eee096a0ccc4fb0a1a143c25b86a7130e0b2c12389630c5611c423f880303322c0c57243298d4e252c46182fd09e230ac0de84c3099611ec06c84af0ab22acc27583290752186c2ce44cb898615e44a589f30d4e0bf44a280fb11860e9c2788247165e12dc4c3891511ea192c0ae87230a22133c59380d88987252c4f986a705fa251407d88c3074e30ac1238b2f096e261c165825b002a026432586430d0a1a8c33884cb118a29340a784c302dd132e44389ef0b75130e4f980fb05fa09440d084d318422d6403686c500d2153c49280f1083a2792260c503053912de25b87fc8553261c15444b7929612dc4ff40b788fe02da25bc42f1001108e11c8621028e25a419b804f02610fee568800a87af02c400843998dce17421c9c2c507490b9e2d683fa85bf065c49a42a58676326214ec5b5053724842c5424d88e6093432b428f81962eaa13dc83d000a2142074c26101d1099628185d10eae24943ae86f30bd617bc2e4854d023e22fc360826507320d141c9426592a6100c04c8aec84c313041ec41d7912210bc442415592ce) (ReplayFast.packedGroup 6 0x27aa1c5c01f142d0dd600f800b15f10216005801f01090dce00f800b0fc50dc600f87908043007c0058020823b007c08e434180162d72194c01f15d90c3600f800b14b90c0e005801f151d0b2e0058b228573007c3144009803e0022151c01f0c490a7600f800b117d0a6e00f800b0ca50a0e005801f0c9d099600f800b0c61089e00f800b0c9101be00f800b00dd0896005862c838b002c325404d801601320ddc00b0c8d06be0058644834f002c32141a581b217420d0c41f11fd06062a289ba81af002c00f842f0a06117c2e88757124a1a945128265084901ee0a3878907ea1d6c2118029889a11440064027828e1e22012ca39004700ac3a3401f803e1f7401180250f92009c3dc807b0f6a10542da874d0e9e1b6c4be80d7034a02843de881b0fa200a433187c480f7009c54187b88053007c3ee8411004600a45784027803e1f742db81a10f92009c01187470e9a252c4ab81a702ba06043de8b4d00f61f0451587d9079e1f844e387cc80f70e0c3f2801f0fba027403d8067079e1f820d2c01f0fba008c01284150681060601180270e9a255c0d3815d0e8e252c0c087c104fe01143f087cd0f9228244c7418187061f9401180270e9a255c0d3815d0e8a249436d87c9003e1f740148a2b05fa1f64473854515de1f14208837106962ce43e84109889e25cc5908077019a2e4a00fc027004600a409687d1021225e43e2801f0f6a06043e081a50f721f24209834b06e21b7c34c8a2b11fa1f620d2c1090b890606084891082ab104c0588192803f04244de801f0fce1f0200fc109134e1ef409687d10f72007c5a64109825a1f4401380230052186c308861f0fb21f843e08ad10f72055425a82910f8a1f243da8413069604241b84155825a1f441e889750f7904b6254893d07b20a1407040db9126183c44a404180821d0c46282b880832f3c2e8400b80161fb40208ad1102102965db8076811b18041af8c98811313cc4644061844a04b42988188808301843f8808900821fd2045c2870d85022600587ed050e29ac185881914da0bdc04e800b0fda022c046819714a2203451c874d0e8a1ccc4928b630b162c142a284f10ee62022030c00b0fda0a04030800b0fda0a04368817300ed021e14086c280cb14d430940638c4208fc3a38745129624942f682f70cb2293c1988143057a02942e980d9097e266a030c00b12861fb2022c2e31781010e0588413139901062db87510c760afc627400b8016036c408400b8016010c022806100c601940208089178a021c0ae804300ca0114031804100c21944045808d15c21a4434989830e62260440a860f101a00fc27985848113021c0ae800b01b620440aa880d007e0224570415581b612ec40840db8596021a05dcc3d030102266248b62810f010c032804500c60104030800b0ca202243f880db102a02ec0438804817705a4181895b15c1021e0218065008a018c02080610016194405d881101b620540aa880d094e124c05d881118f60cec0218065008a018c02080610016194405d881101121fc406d881502aa2034045808712ae1b6c0d48185034a1fe43ff8819147212dc3a341a5810e02340d7837482ab022c04684f50535036e04487f1017620440218065008a018c0208061001619440458087011a05540d2880d01b612ac3fc81c50e9a1ccc4ab86db035206140dd837308f20d5c19d849509e2181c2c241bb8176204404487f102aa0694406804300ca0114031804100c2002c32880db095606ea0e2c1af0b6905560aa880d034b010c032804500c6010403083cf178a05a41c541558086019402280630082018400586510546036e032806300c201140208043178a2b9c4ad85e08177036c40a860f101a002c04487f10086019402280630082018432880bb0e621b642f088050952124c248853504c20d4a06dc0890fe2010c032804500c60104030800b0ca2036c0aa87f50116023447e880d007e161c39886d90bc2089a0aac2d50a7e313a06dc06500c60184022804109e22dd453e40898112204406d86dd0016205447e880d01761cdc31d81a50fe9036e04488110016183c40680bb0e6e18ec1868a14817715e401f8b628113010c022806100c6019402080bb178a002c194881502aa071432885b515121d3c15e897d04c60284043808901b60a0c3f440bb865220540aa80a1038a010c032804500c60104030800b0ca2021c044829d0b6a0a8c3a7880d12fa193406d80bb0fd10a76045808d094e203427a829c8653055405081c5010e02242da874f0ea225f431d80db0fd20c341418262861b0af41718c4f0fe907162d9808b010e16dc3a68957035200b40c2899682ab002c0aa881504d20af4171830d0fe905560218065008a018c02080610ca216dc3a3894b04d20af450785d314f620142788ac31019054e06c8398801707140058153121e2044043808d02aa16d43a687330db60ca41ab837306c21fe2194cab3093e0ca44064155902205540ddc1af0ff10556016836102aa264a0a9c1c5037620440a988050546203428c8ac3059705741c542a3811602341c585b702ba1d3429d849082a706ec40882cb102a022c04685b70e9a1ccc151815310190a8e04581bb1022021c0e282a283770b2c40a88fd101a1fd40dd81a5858a313a005c2cb102a022c032806300c20114020808d0086))) (q (ReplayFast.packedGroup 6 0xacc5eb814f022e02640fc86a101e219d433b8683044a089c0b783df0a92022207bc2bf0146225418b809d04b2226454a8c8f147e28bc4b280f706360c6437881ff07d903de15f82470d921b1c35986a704b60acc5eb82050242026407b810e84b3113c12c889285ab047c44b4259814622542db87470056295444b42578b12160c0ee83a1035d008605185b71129004e28180a3112a260c4a5892d02ba1e5c20880710ba60d2c3c689fb057a076c1fe80e30142095c239847110a20414010826b0026029c4318295104d082e16280a3112a004c1d2420785ee0c2418385ed0a8a2cea003c5590b41000600380010619075e0eb8433085e1e4c0d741d78f2e220408cc437035d034620884f10a3614ac448888f00d711bc06840138b6e08c43a8863b0fa608c42db87510c76082c3a687330826255c009806b16ca1f7c51481af0b9e19f418f81190276075c375811d0782081c1c341d7846216dc3a8863b0e9a1ccc105806b1822075c4dd873905ee0f5a105c2d9182501ae10582f70b6e1d3439984130462255c00987510c761d1c4a583b300d6046418f85cf05ae0b5464581a70d0e1094019825908b210bc37f885088b31bfc42744258b6e1d344ab82311531104e28487088027004c00b81aa8767082c17b85b70e8e252c1d9888108260b3614182cc882715342a4873907ae075a1d9c5b70e9a1ccc3a3894b076628c428584f5034e075c1418a730e720f5e22785fc876715ec1e185d305060b5c0d3430182760c7a12cc825085e209a002c747000a0214428414980de1ab206bc27f07e60fbc5368a4e81a72f5437e40a990aa02c4415404180821b74051804108b223f414882590b9a18141fd842f07661d743af87630de61a4c399863b015221d45fa882907fa275c19e80a7120e22744328875085e0d3c41f8bcd00660a5c515814d06aa0ae42e186890a9e2a62054c42f11fa1164054885f10d2052438a40a988b223f4020860507f610bc483834f0152208c43c88390a0608c45148a310f32153c2a680d3069a0f9437486eb050606bc1808b1481a708c4217834f07fa100c4a980a701a616a4194831d023a035a054c42f11fa0d2c05483fd082620b21d9c42f11fa096461b40a9869610bc47e80410c0a0fec38a85031572104c4a889530efe1d743af8757120e1b643798733124a207420187c3127e27dc1ed8a2907c60f0c141829d034e02a419442598ef201020a4c8210826217a039c4e9157e168a020c8fd00e61164568804110f221d428189910e1d0106051842f15a20a44039845900822fd4209881f103a0ecc2dd4041814610bc568829100e611640a489910081052621788530e2a215a020c5cd18ca010438a875d10521bcc4fe40738952028c217860507f6252447d847d00e620d442588570462306c5f682fd119901ce47d860508fa0fec033894900e610bc22c85ab07ae208416a814904b10d3e00c801508050cfe3528424861b12fc1a7428592be01da087c0f10ce60a72070cb51092500fe01f810f067e0382096c4df09c20e341c783890382070c0df812d0cae1bbc14281af08621982142c30d053a1124550412d849e0ab415c85f308920a72087c9a1007f116401f404b830a012a01fc291025a00fc568810e807f21f444588310826181401f812d13a222843d5828511fa2b444578847006613f40ae899110da13043348691130624b43728ad9018a10042398479014e0a8a27ec2850da10b7e16f813a89f70e2c24442df844e19fa130c04d0dd908762968c4a840302ac05980b681b70a1c16f40a38c0a00fe13080db10a2028c44b8913007e0afc43140db87f60a4441380db15a220f410e86dd131a285410088630c220574439863d112d135e162840e81b7135c36e80db112e214413080a387f62b4441e821d111e15e42818c050146019a06dc4d7057a2b4441e821d111e16cc06d82e300ae214444881691252178226bc2bd09ae00fe1fd8a9510c62b4441e821d111e16cc06d860f0c2208c418c86c90d961acc399873f10a21574448803f18a5135e43183fb112e2a54568883d043a223c47e8893081f140c332437d8a9a0a7210ec90d043a187c431426191fa224a10ec21d121a292c30d88931102225c254847d107a209c130887308260df43af840f09e2230c26b440f921a292c30d88931102225c254847d107a209c130887308260df435a849102ba103c26bc97510a10c3e30187950c722a6c18785f889ab0a84649875289a706242ef44cb8a621792145c28b1531130e0e081bf090513063d88830897f013436942f185e2069a25dc1c50e46145225bc4f310c9099e0b9826686230b8c5574125862204921e4c283079112d64df8a86895f30bc42e41cb839620fa24fc03f093d0b2e2a28bb2820f076c08382ca893f238c453428b8d160a6a05bc2a3034d002e00580b6806b002c145401f803e002c01a4103803e002c081439f80160e7a249c01f00162c02214c01f001610a2073c00b003e039a241c00b003e26c21a1c00b003e0d0a23fc00b1905007600f800b003911e6005863482cb002c00f816486ab007c0058354889b007c005893081eb007c00580f4820b002c082443d803e2ad2166c00b059910ee00585128453007c00582288847007c5dc41b78016007c0db4405801610f21f6c00b003e1c2a1e8c00b003e) (q (ReplayFast.packedGroup 6 0x28c44a804b10a203c40a38827085622043bb8415125d03c602d80a3112a012c04e827b0c32028c44a80050a8a027407b86fd01e22204172823b104e0cd451982f7130a1d1207bc61908cd018e08b84f100c6225c02d88930146225400285450096214418b809d0e8e1d343a280f713061ccc49281450c5e1d64448888f0bc22894582891b0b0626ac09381fd0292057a07bc4f100c6225c30c805b112600142a2874d0e8a1ccc49280f708d20f742c040f78c32016c44980a3112a027422086fd0c5e07bc44882f71609018e02d8893000a15140258851014622541cc85b70e8e1d343a2894b0e66249457185d305ba03da02dc0050c42016c2c68093112e018c215814f08d2050c2b1414f800a11140a788990ace0dfa0a7c0050a8a028c4dd8894812716342c786210a62199c0c48441028a0cd4049846880c7016c27880a30732225202dc063112e012c42880230146225402d887307ea28e42da88990c16220420a882680c7028c44a804b10a2016c43983f50c42018c2f287ef057a209c08ec881048e1062031c05b10e60fd431086fd047a12c42d3405b800a158c0a1805b00c6225c447811d09ba134a08ec0a3112a10ac440811b88220d2c4d740e58c422a142694063911e00142ac80631121016e02d84ef112d024e110802880b700140518895009621442af80251131001602d8897000a224c049804b10a200ac3a380a3112a28e42fd889880b7024c002889300da1884072811b00b611742cc83348237039400288930c42034c2f28667028a11b2072c005112618840c4843f07e614c42d1832b08d901b6310806d031210fc1f9853108d20cac2d1406d8c42014402d86670b3229e202dc3f30c422b24269859b184d014631080d30bca0cb4333400580a22244002889701462254025885100b620f42db874709de260c2f0888e80b70a1c0258851048e01444488005112e18642bc8093014622543cb806d072e046c0728bb3111e047404489bb057a0b1c16483c10606016a08ec89101462254447846f09e61df42688a19036e220208dc005112e024c30c85f7113101460028057112d0016051889500961e5c0288005113101460b6805081ef028c44a809d0f2e280c473869d0236231c2c14051814622542bc804b10a202743cb889109ea014408b80e50e8e1d343a2894b0e3a1ccc4928ae314f625845828a2505ba03dc101869d023706bc08e88c881ef1384271847507360f14178839080a3028c44a804b10a2014444c406d8c3206243868331028a01b2078c61908821bf421f82e5053d024e04980f111260fbc53640f18146225407b889901e2225c02581078f2e0012049c0f701e222640498893020e045a002c005022f028c51c8894820f028c44a889700961e5c00240938146225407b889901e2225c049804b178613c408b8a3881e303dc44c809305ee041c08d88931786034c333832d088a03c208dc10701ee226417b811b014622540a787451471053e05188950096186402d8579013a249458285ef112211140a786fd03d209ec59b81970949053e30c85e508d20514317405b8146225404e805b087e17943178891191e2c1208dc61903120c8c21f846c820f03dc44c82f714da18640518895013a0fbc1f488930312041a07bc60d076e028c44a804b10a2225c028c0510e8e0082049c3270426024c1bf85f481272264049814f0236012c5d980f6829f012c42880a3029e225208dc09307ba0c8419380a3112a012c428811b029f166c2cc8ac905a9046e4478223014622544498a390e9a1ccc2c5858909e2140c07288970bca13a40f186fc822f1d1c4a58524820f28e43a28925160a00c444840f78146225404e827a81e3028c4d488948127024c109802881270c94193846a80e3008c2da404b8126224c02589cb1131018e23780a3112a16dc3a38983111e1e744a58797112203640d28a0f020e2602025c093112618840be80a3112a027406b8a39009608fc03180f0809705f4051889514721d3436d8747125a260c049804b111e01c40a7887280e3220407b8117104e20f405188950f2e0d2c038840101c60efc05386e90dd60e2c0d789fb03ba248a025c117104e20f4051889514721d14492827f0126224c04e84a706f6057408d88730096245a08dc27f040e12f452740638526018a087c50d035d041e4fd81068127028c44a817d0126226451c874f12fa1d14492809d021e239c2f78545044a053c4398233172a1bfc41e8827006600b408d4233971629d2112c093113205f40518895021e28e43a28925013a0382087c27f0146225404e879705ee0c1460e891d0b6e22043a387451296249408783bd18a9024e2bc860d04fe0c2c4e08093066e050c22a417d912e011444b817d111e015c44880a3112a057444080f7100e025444941f9893209e20f9c61900ae23e418881f30a8105f630c82e3008a05fc0be86fd00ca184c0a2852b04fe0ce2032c05f0dfa01920a7c9d900ee220407b80a3112a09fc36889b9101e057444782791736094c20582331121045e4ec80ac80270d2c28180130915043e5a882cc81ef028c44a8411082a21cc4ec882681e312cc2d240638a8a018a04cc31700421d1c015889701320bdc54a8b611131026615f80a3112a00843a8863b0636091c3a3898704b603f407b8b5906322c4450286a70f2e) (ReplayFast.packedGroup 6 0x188454680cd14d20fdc05d849680db01b42b281ef09e20452036c1890c4213c403680e5151a12d41848143019a00bc234891d14d20fcc05d870081cb129c036c18909e207bc0728143028e04ac2b1806c843b0fbc31084f10ac2034c2ce84a703dd045608a84a715860874621418989e20b340f7862100520c1c11c818908b617920c4c18907e62ffa166c4ef094e049c2788a968593129c4ea42c786a60fdc63a42af80ee28842058a68854f065c47b42a389e22b0a026c04d0e4a145a149c33f0ddd0a16217839284f721a425b8866847704942b98284841f053c0a484f301ed023611d8830809f053c27a81488017002c42b855f009e1cd42fd83630249013e468825f1096045c2db87471296013c569885a809f03644f4400b8016214c046804f0ad22eca027c2930e8e252c2bc825f009e216c5f68c72809f097c0058853011a12b430083b114c61cec0278759021a2912046c27b09e2097c08b800b10a6212c00285b70e8e252c107884f011a1dec42d408d89560232107c27b09e2002c429820f022e097c42588350b6e1d4431d827b09e2002c429857910b62c7c2b4881709d21cf4151839507561252151c453170e0bdc5f68a9084f7045c2db894d0016214c12f884b106a08c408b85b704f61c1442d427b8ea218ec3a687330c020ec415e86368017045c12f884b054609ec2db87470e9a260c4a5873312ae0abc41a8c3f146215141e182a702ce002c10387870f06216a005c3c3106a0d9c1b58c2516f6002a157c11704f616dc3a3894b0546045c0cb82af04ea0a3440f841702122132157c25f109604942b9890313d2216a13dc11704be16d43a687330e8e0a8c157844f058e30fc2a28abb04f6216a163c8550e8e260c23d85790cc6273a157c11704be212c2da87471296014c2ed885a854711ec2bc8c410a060a8a13dc94b08f6097c2bc827a8017097c4258787000a179c26780530aae216c0058728854f097c425874d0e6628c411889570e8e252c4c1847b0f0e121c24581ab0be20da40298c8b10b50a8e42d80538ad2180448183af00a50a7e38e86a90b5a13941578426852716dc08b42918b5a0aea13dcbed17a509661e0839d07d9095e04e892684a7005c12b40478f0a0d0a010c047004108ee3e3812684671d540934225882a251a100c015040101fe099807e82cb005c0b242238c32232a105c0190899041600b810481b712e406d40618c320182103c601076d066e5e8814e825704ac0cd403f807e0c3a01ac03f0069080e01f8b52839b00fc0e6402d807e00b20fec03f075907d601f81f483ef00fc64241ef807e31ba0f4c03f1851078e01f8afc83af00fc5ed4199807e286a0c0c03f054d05f601f862282df00fc422416d807e1e9a0afc03f10d5053e01f88a6829300fc4564127807e22ca090c03f10f5047601f8888822f00fc42c4107807e20ba07bc03f113d03c601f84cc81df03344da40e9807e22cc45488a1115e222c4e8877c81c300fc45988a71266227a06ac2650e55034620a83fd07fe02bc226405b807e1e9c45380ef01d6016a01fc991007d02de42a873f1081028e27084c309bd0106364876b01fe0c744b289f705bd00fe568803f0082218441d80a3109e18141fd81990d8e2d6c47e8886814700fc020883b10c20b1430283fb05fa1e4c12880e910e20a44412803311fa221c207823118e218f418c86c90d8e1b2c349894b0e6628ac4ac8413029a05c43428005086a0712031c3fb1169016e1c78389016d012e24089c28093065c20f8a6d13b9004e13f8274800b0014431801300b5008620885b70ea218ec3a3898700920b4c56580b31312092412589c3125e0d2c19e810105460c7c340823102dd007e208834b0cd6270c52380ab003e1012009c00510c6004c41e80210096082c44b404b802620f4051804b00c5028e0518895000a218c01085b70ea218ec3a289250462027444c8a9501c20266378831c8123057450c40138cc621cc04888970026223c52188bd07720d4a009c021014622544408b090e8e260c009409181462254440866310e6021c447834b012210ac5234091910200840518895000a218c584874713060aac4488745124a1a9c04e82a10c02226404885e3152a0af45178a3f01c204842a28b4b056d0246440802101462254584874713060aac44884f10a4e2b640ae8b5e8043001443180211126024444c82c50c12028c44a888100962e7c4138a330e8e1d444a5863b12b210ac04c82f7024a0c6c1f780d48133224c04886e311310246051889514721d1c4a587510c761d144928021000a218c05188810122225404e8a95058a0262039c9c304aa1222010c897112618542a18899000a00843a28925152a224c30a85431132028c44a809d11ce151403984930de2224c30a85431132001405188951102218c54688730822034454987470ea224b431d831d0636088c15e859f0bca129c2158a27111d01ce2a288930c2a150c44c800503ee154c448851b0ee2255403983f307de0e5204cc31b0ba60c642ea899503ae0dc2031c601174d016e04c88508097113c2228899000a218c0518895013a26da002c0a3112a016c44c8005009611140c0405b889e012e025825f1131012e02d804b00c6225c44980a3020e2252031c0630146225402588510c3203c40a3882701ee179415e811c81ef)))) (q (q (ReplayFast.packedGroup 6 0x3d644d834b029e02742f6854510ce1e7c0cb80b90de20c742bf89b306d902e604e8965127e124c14e85bf01c610f2034c139017203d40bd887f00c62234584874d0e662d3c437822f0ea218ec4ab8747125a10443d78179011e212411887df07c201a417d82f905360a74345847f035e2a6418f80fd02022ada034c06316121d3439987df07c208c45a7822f0ea218ec4ab89710f5e11ec5ac8a91063a03fc09b847f037601a40e0820d030e19f4341813b02e20a5a0bdc0f510fe018c09c80b9111a2c243a8863b0e9a255c43785490a9605e40478849046204dc17b82fb044e0a6c33f868b153200cc41986ff02f504de118806316121d4431d87af16b22a4418e885d026a00142df847f053a04dc41980cb120905ee57a8021057e0c0207ac1390172151c07a85a9013a057c01d817905fa05bc514872f0e5a1a9c38e892509be13844f281bf03860014224838f006903d609c80b90a8e03d40af8a3f0eda1ccc01d8a2902de05e62568bb3005e088415340f581ea323c3b740f58a8e03d43c58861161210443a687450e6624945a78b050bd60bdc4958067106e212c64486ff104200140bac447060610c435540f58a8e03d45518b0881eb323c53840b9829202e4458886910f2221c091841101ea26b42f640f590f2154c2a885450292221c20887a310d211ec2e685b50e8e1d343a287510d4e1b6c492863b17661f2c00289f7085216fc14d829d0cf61ba4390847f07ce1b5418c831b14ca08ac07a813b0a2e0adc15a843109b60a7a09cc13902ea057c01d812100c604740fb80f7093e1edc3dd816f0e221c64492871b1272279446a8a83039a289c20d800482eb02742db87471306319c3a289250e8e260c3b78547160a2ff41558a708273052405c88b110d21e8c43c8887113a2c24208834b08de1d1c3a28983124a04e45068a3f09fe154c002842901c6069a0a6c077005e067453482750196060209ccc7f110d04c607689da825f0be4383412b99022292094c5051421049622b839482470bf445840a986320c6c09b80a8822b05cc0c7881304f206c4097821306290416424873d08861f7a054c1390451028e05489c280b71bf4299812a806b053c01d84e10382137c0b680a3071a016c1618b77006903ae2a7837c81cb1214245847303b60412040c41f032201da036c02b022d017e1da8242807700ec08e404d886203ac14983fc80770134107805f06c622e4026820f00be0d8c03683eb06ba032c01d84ab070101b60b7804d041e013c093805f010213c4090806d01ca045419d8123022e2eac06080cb020e00cc05881cd0991048e5d580cb02461b4413885e316aa056c03b4123891a0aba08ac12102de13c424a815d1756030406581070066073408a811702f601da072c6fd01ca30e403b41158162091c4b540e5887e0d4a036c04d041e017c0278127047613bc1f8405f80da017c157849b166101f660e807c80bf0134107804f024e01b402f84ef051e01dc0ce8a2304ea15dc10d80e480fb315413b406d809a013c093805f029e083c6308a75029213dc27c84f106c229b40af82f7029204845d9816f046201b406680cb04e609bc03b800d1372086408b815b057e057403e406d85ee29b40a48357176601b40b7815f046211ec08a833b0246126c13c8125132e0b1a092c16f0242057c0b68107039a06040198b4504a21b7c337869911a61f3c0d481bb029a2bea091c0a509410456090814902de08c424a848f02ba126c03e82bd0bc501f618c86c90d261acc3e78a4d020e265c08b406d8292057c0b782310dfa0fdc24a815d02fe31ac08b405f824a2d82026c04d03de048c02f817900ed017e278804d03de01b42538123026201f402f811502ea1274094819988a211920bac4f1009a07bc25380a50945017e278806d009a07bc253812302620fcc02f813f00fa164c08a813388a2119a03ec4a7026201f417782410b420fd41f9819e8263158c1778ab1001a0fbc0f585a08247013415181ee821b129c2b18ab1138a0d4a026c11d022a13c430a85e5057a01340f882e903da0f3c08b80f7040603cc0b78199024612cc0d981b5051a00f2079c2470c662a34090404d89e2045430a806d0bca05d40a78ad300c60af42e6815f02620fd41f9812100be1dd4079810d0222045c17e8247026601340b786e101ee067e1a98a2c809b045c2bc804d14d61e94177404d848e04840b6804c8267045c1238ad300c6057c17e83f300be03cc1fa81210b9a15e40b6819f039e09e4099804d851a041c0e680b113de0f2c35786b7074e1aec49c82b30802074c1a5804c839f045c0cc819704da1be406f83cf020e006c07b419f84fa09dc0cb8133975a0602098c4f1022a185409885a30b4e158c24c812908d204cc51d413189e201b430a81150bca05d40988237001a00a406684690cda062609f82ec826313c40368615022a315c12085910262067c0e7846282eb02041f785610b4616740f684b304810456278811503de04ae37e861500ee17740ce81f1181504562788a8d07ee28b2072c57502ea060205dc4a7096901b60c486210176119c03684f10c4202ec2f281ef024e050c16440bb80da062405d80e5028611842b1805081cb02ec37e823d00da188419a821d14d902ee036862109e207bc093821d094e27545368143065e0ccc13f8143094e) (q (ReplayFast.packedGroup 6 0x23ac3a382490496260c496891b091202dc105409b801e026c25386150a560d7c51640b7886225fa04dc00f000a2a3405a809b10c2219c432884b10be11bc12387a881372a3404e857901fe04042db87470e9a1d1435386db124a026c44d885317fa28fc15f824712c61364159409b924a261c04e8a3f016e11bc2a9863f0135040654181cd0201041615f89f082030bf42da8745124a239c2a282ee81ff02744428883109e11bc2db80fd92c61d1a05ac095001d02be0578260801316d43a28925013a27dc3a3892d024602742da8745049a24944b288e70ea218ec3a3898308de154c1ba868d05360a74127800908fe0d1418c80e30f7607640d3409b9306027442988550be220d44268a0d08521af41a58411190e197437480e301360efc05a40318a36156427486150e26079c01840fb94c6132a034c88508de220a007c069001e03d625583d880d3003c03480d5815203542b6802881cb0d8425240d581520ea44b940a986c229d2034c00f006e03dc031815f05fa05240a7866302de10340024037806e2234034886f114622c44558bc90b6e022419d874d07ba1ccc1bc8c5309722122034c8b1115621bc1b285490cc6212445188b1115611bc27987af013a2f242db8a19068a0d343a687450e66058451883e508461ba201bc09d006e219456b87f2806f01a44308ad510ce21a413d8c8f013a0d945828b51060a00da034c09d0fe60d84026c54514e9007600e880a806f23243be895d069a0f22007c069006e1484007814900c6057c60384ad05fa05bc118804d022e091c15f898b02ba0b1c599404d8a4202a45ee804d09ce13b40de854505fa0af418c86c70d8a1a9c49282b30b5617b2054c52101a900de007806302be0bf400780f7023a07dc090815f006e045c12382bf0152045c15f824703ae1fdc0b740a9815202e654181cc8153045c02fca83020e02c437b4037806e2df40e6404d8bc61bf421f80771802071c0924037801e04740fb81490242057c01b8077033a265c083804d057a0bac05e826701e205bc510823100660d5c3668318809b01dc2f186fd088205dc4f3403780d214a431786fd05d601dc01b819d01e2107c25184a100be101c0d0813f08c900de03b819102e6107c0ad826900be07240858198801f01a401b88b1009a02a4072888d10fe104405c82bd05ee2c243a8863b0e9a1b6c4ab873310de301c2568849148e08c4215831f026a053437f883300ee003c53483dd08121192072c069009a148401b888d116221fc584874d12ae1ccc19d8b3302ba0cec247886f095a212411881ab06d2041406acc7900ed02a6034804d006e22c443780a9111a21fc58487510c76104405c82bd152221242568c0681732cf421589ae815301a40268037116221fc19d8b3302ba22341a3852108f62c243a8863b0e9a255c399886f0f5e133c2e68a37109208c454881ab01fe0b041b484bb0b15013601b8a0b11462234458887f16121d3436d8747125a260c20887af000a048c64380e30142013442e8421073e02ac1c587a8809b21fc03b819d04ce265c078884910662d1c2514037813a01a401b886110be2c243a28925009a02e405485eb000a02744348b090e8a24945a88305088e0a6c34585bf05ee1d344ab84110f1600bc41b806710961bfc03b8821029605d4019818b117502e6290886110be2c243a2892501ea239a026c86110d22c243a289250e9a1ccc3a3892d130610443c5809d10ca0d2c05c8b51060a01342f580050246111c071828301aa0c0a026c305013a21a44308b090e8a24945a882f706961d1c496898308221e2c2a685e905060014091804d06060e7c1ed884b172a20da06ac4790b06075456c40b990c221a41a58b090e8a24943a386a7125a260c208878b013a239c4b285ef0a9e001409184490236038c141841d034e11e41cf83db13f62b6407285ad03a20ac201bc2fd013a01a401b87f30153148407a4037806e02743f940378172027407d803710ea2c243a2892501aa02e407580fb006e21d458487510c761d1449284110f36153c2a6809d01fa16fc23f81cb01522a0c4144037813a16dc3a2892501aa153c2a6803701d503f61f68a2e806f0a6c3458641050602742db81010e9a1d143c78957092609340c580fd039a10545418037145620e207ec5b70ea218ec3a3892d024611fc21e831b086203f44974123869a2e62080c5b70ea218ec3a3892d130610441a58101128216fc07181af08f20eec56c4101813a124a07dc09d10e2220c2db87470e9a1d143a889830e661b6c492863b01aa153c2a680eb0536190436a80fb07c614140948349146211c41ad836e81f71e4c23f8a91015220ec5418824817302740348879110e104405c85210b6a1d144928a3f01eb151427484e717ba2ccc0ac8076817301a42678123013a21e444384110b6a1d144928965147e1d4431d87470d4e260c05c809901ab27dc00240b9813a28fc43c841104ae227426785cd03fe081407f800502361074148889d10f21e8c4cc8c7f07460eec21d409981aa1552034c069029e22ac4338877114a066c4428bf9013a268c12b87450ea2249431d85ed127e259404c82cb108208c4548831d01fe0b043788651044e0d1c12c867f01f604ea04cc14f013a219c4d18745124a1d4431d874d0db61e7c44d834b01ea210411880990171) (ReplayFast.packedGroup 6 0x540148001024e05b4541816f011e00144fa842f01ce057a00cc015003218245cf401980020064427888d004a222a00cc001002a006400d8043082200a43b8887d10ea1e3c41c8045813a05a42db87471306252c4c3862b0cb601d457588df034e082c27d40438036006404e801500521dc42da8747005600ee0008987125a260c450887d13a218ac01cc001108e2fdc0c98abd11e2289c0628679074e077c100401b802a00e4000885b0f0e027400a80cf0af216d43a3810300090066000801500360064208802910fa21d40cd80d908de28f454188388033006c00c803a807f040c3a3403b800222a4000809b1141006e00a801b00731044426802992ce12c425a401b8b6a1d1c4a58028802b005408e810700721fec090811701ee1dc400d816e8073000400a8107023a00ec08b8127016207f2014c00110b603644a88004802b000454681cd00520054038888a802b2a3400a87710b6a1d1c00080390056228201cc98300560004418887d02aa211a00ac001151a0054450801981b225ea00ac01901b20054415806b1045005606c85b513da1d1c16d894b002a069200cc001013a00644544029951a0734429884f109a16d43a3874d13061b6c01487710ab2036c1ab8a7480530004429885b01b217c44fd40158b6a1d1c4c3892d016210041738014804f08fc25989e0802b005411282490496082a000c05f004e000403280b50001003e07a80ac800303ec000809d0052041c02f800f13ea0784047805707b2165405f40298002027408e8001013a045c02f816f01ee006c4f1812101aa00ea013c00f0052091400780270053000404e8117001e017c0b78a8d023a023c09089f5020e006c27780f6800303ec000800500720474014803f001e18640418063093e017c101814f007603dc0b6804504fe05745408487143e051c38881070e3600b409640298052000201cc001007200a60078027804e00a404986128053003c171810b01ae0c1c0148050804f003c08580d714da15840694001800200e4013805301f1009e000803901ee045c10180390292053c02f816f0bc218fc3884001801e015c00080f70406047408b805f02de003c02d8169048e18fc38886af11e20e140908027020d006623780b6800300040024015882a1a32000c001001e051c02f82890446009c056400180be000441f88411076207423784150e921a32000c0011136221442a882b082a05a412385b511ba0e12000c001104a207c414824701e100060078317002a1e6c4298883048e02c420a880b0b6a10c421687470e9e24b44c38aa912fa100454e825d0682059433e809f0002030c09e8042802b15e454681cd0b6a1d1c3a68983125a261c36d8019002a03fc427884d141a0d2c0198b25015e100207fc5b50e8e260c00c874d12ae261c237800f062e05a407f848910e2281c1a4810081e305a423780f101fd042e007827f008a0b8c30b805f00260cc411e87ea8203071401986ad03f503e602f81d6807f00e401f800e80c3050c184833680bf017c007823f0966018403cc287150600f40dc405f80be003c30c807880bf03e4007844b00be05e207cc00f00ae00e408e8039040600ec07b81170cc62a0c09080f9020d02e603b80b9015100e602f803880fb29b403e40fd80ee005c05cc0ef1275028e19484848073003c27780b91162028c00788a3111a1054208883310fe276442e89f5084200e402b8849115613cc50e40fb89de003a079c887082221e205cc00f0c3202e40798147051227d4065808f06ba29b42638767171d03ce05180b9005a02745f88415042102e60518663017103c632b87110d5e0fe424440bd910e104433188788147003c27780a280cb003c30c82e3008a09fc0bf8339028a0192051c0bd0145036e40f883502a2213205ec057001d028e05188a3115611bc04e80b510ba02de07e85b48147028c05a8853113a226c007809d0b6a1d144928b0505ee277447040b5801e07cc02240a381b602f405a85b50e8a24943a3871d001e039442a80a3016e21da051c34b190e028c05081e081cb02742a38b0511d20ab447540b58b6a027405a40bd8b6a1d1c496800f18a20114050815d100e22141ac8c870c2621dc53389d90179036e452846f110e027406d800f18a2011413f80a102ba06b432b87110dde121c1ac84f10c25036e42b809b114902de00780db11c102d63a288851902213a04dc24711d500c649680b7006101ce2da8747125a02dc4c1809d009618ac346824b041601ca025c5ad0b6a1d1c4c3892d013a048c556862b08e20804025825c801f017c007409585021c5a041c4d508820a8202fc20706262d82018c983123624b4237809d0c561af4125820b080209545df401988de13fc0b38486802f01dc0ce8a2301ca1284205866d01e1005600c8015002e24043c3400f801e00c402f8083001e053c02d811d151a073404a8a83022e05bc04d80f70a5617fa02fc083001e053c02d811d0c2a02d412880fb00be03dc29583cf145a04342f281f1031204ca02fca8d0242057c15f824701360d2c02f816e816b020c0078095022d026e0af82bf08de03ca041c00f0062003c04d888d0202026c007810b10de02d442e83cf02ba020a085c09b11462234437800f0ab6212408085b50e8e261c39f809510b904062088a8d10fd03fe0b4846f0b6a))) (q (q (ReplayFast.packedGroup 6 0x272c00a80d900ba0054001801100332d0c06c89831296174c52d82c510be219454588608023002c00a8317000600742db8747130603644a781530af202b401680050022006200ec23f0966000c03c40158706003400a80050b6e1d1c4a58057186d005600688d1000a0054437828511190056002800d000616dc3a3894b00561d4431d8745124a24b42bc84cf013a00745f5895914821e2c42f8861002a1044081401d811a10bc04f85cf14e20bf45178319079a07fc04c400d801a006e005827f01f90036005800d0a3a0b8428f827f0c4205145278a130612165c25a400d801600742ac827f0c42035c022823517fe1b440f2818309d603bc1e9800c802300443a3894b000610bc21a843310e22234441801b107500762ac88f28037290400d400381ea0424546800301aa00da001c25f01ea2a3400180d50071000e0058a8d003a035401685b50e8e1d3c496894b12fa000c0028043085e069415283fc803b002c54682950172007406c805d800a16dc1cc8057885e01563c98043911a0214443401d801612ac64c83510921001e1fa84b10ab2001c559801d042a017201fc5b7129a2f4a017c39310d1006600c882480570e644f4809e8053002c5f480a11626105441980258016276401f4015882a02742178b13049a029c068401184a2002e00a800b005e018c00280290292017c02181e902be045c0b6824700561b1c397812f023a263c21780250eba1d5c00880550d661aec0588131020e16c40b78231153a0c7c09d867b0cfa0a0c12981af078e0f34284845e805f002c00a802f02de00a400581490086057c08b805f00561bea017c0290086179c0358bb3005e05e4331807f1275002e03085b70e8a1d44492863b00ce20d4030800b10ba00a442b80431096015c04e84af182e2fb42f48a9080cf00542db8745124a0184005885d013a010c5d98545182d018608f806107060122030c11f002a02742db8745124a010c02d802901060b2c51f404380c200540078107022e017c08e80b100860046123801080c3097c03080490052015c04e806701160052046c305011901ee3318bb500ed0186030811f0f0e21742db80850009003e045800e80c3005404580290a45011603d803e805300a42af823b0bf500a600a808f0b56027402f8117017601140f48005023a00a42178b69020d01160478015151a027400280c30c42051c14480bb0612031c030833301be08f40888044811f005400280bd016a00a4253808f039a030c2da80b30e8e06044c380b7014a13c40c6805700b601440828052816f033413c40b3816e16d43a2892512da151449588e6811f0fd41b08663171100a622884a7005205040648077176a23b4047815701ba2c7405f81130166119a061c11d020e073402f8a53022d02f600a80bd061216e205ec621094e26fc006821f13be1ecc0ca8377154902de0f18048816b02ec00a40b38b261192046c4490bdd0006000808c815f000407040ab80021efa054c0010465027e00088ce813700044eb409780022742049c00118ed022600081ee810700045ef407580020bca039c00117f501c60008b8480db00043d5406b800205f2032c0011151017e000812680b7000443640578002216a029c00110610146000888a809700044574049800222da023c00110f9011600082f4807700044504039800214e2018c001108d008e287810e804300044508745124a1d1c38e89830af222a446c854701120d9c072401f800202744fb87ab0876069c1ba82ff0851006e04e84170066006a00ec3f50962085a00dc74f12fa1d1449281af037619f432f8a35012d00561c180010036018c07b8127002a0524281811d022e05b400e86c70e5e1da400f815f03d2231435f875d02c605ac36c86f30d66008c01085a90b5612140db825a804324fc32a80208047008c21c80b3004a100c12583450571008e08c81af008e0d340558402803f000400d80f7022e047400a8149003e049a010c29d01d62574500401f8a0607f405080b103c2041a00ec001003601b4093401b80360004445811f109d006e00d88530002047c450401b8036005400e800b003e000400288af10da16dc3a38983130e0b440398411021221f200ec0150036008c00e801f800216dc3a3894b003e23943a18764803f21a44e38004803b000401188b70002027400a801b115e21b42db803111521d1c4c1898705a21d3436d87ab003a035443e8411004227ec025801e803b000400a85b70e8e22bc3d5809d003a20c406a8a8310fa104401d40318e8a24944e440238002014200dc0150046006c00088a1000a10bc1548bcb00020e64450401b80460aa4002860d0016027400a801b085e1d945f7812b0ead006e000801b1151008e0008053006200e445088751146104401189a2807300c402985b70e8e00ac000809d002a16dc3a3862b130e24b44c180e910fa27440248411007100c60298031008a105441483d901960a240fc80a8808b000403888a08063014c00a8031000a015c21787650f4602f4022884280af000404e88b70cc6019a018c053002a000400285b50e8e252c06a8bcb12a200c445440538002214c028c85b002a215c3b28043885e001201fc9f51506023a012c2dd087202cc5b3401b800200142db8747006210545cf88308033027401f85b4802b006408e811701ee) (ReplayFast.packedGroup 5 0xc0078021000e001410180f700c6127c009807d077a047421789510eba1d7c3ab86d90e3e0dcc15584e111aa11240e081bf0712120c13282cf0dda0f945374011801a00040a7400f801a00840018001009d00361c180210002018c007816f001a057c17e82c5000a04743bd87630c760022006c013001a009400d8076801b0e0c01080070002018c07b800f02de00340af82fd09ad003e00c8569176600840038001000603dc00c8569000a005408e842f0ba21d7436c86f30cc604840fa871515b2100c00f815d01420aa4040800f089e004403a805900e1006603d8663001a006200ac007004200042788503003a03da004c001000e2a440af4007800600040a440038006129c546801480070084000800500062a340fa811d085e17443ae86f307fa002400f400380420004001815f01121dc40b78007024207d400480010042009c07b850d023a00142178579020e007c01983fd0cd21bd401186db098900a601082c505f603b415a4027800205b2010c00100bd000e009800280170254005401f805a002a00ec8bd0015006e4dc800a802f265c005401384fe002a008c26b0015003e14c800a800f13c400380d880132df4005400380fa15841b18a7480030e0c0058017000600240258011008e01240438031000a000402d8073147208c404e8745124a2d444b2808d00de1a3c3a6897112ae2a7c02040018016021c02480011716004c3b589710b7a003c016401385ee01344734001801609fc48e80130dfe03040c280a9133a000200bc00b013a000c024800914721d14492801b00b628fc2a280168037000c0248009009600440238a390036008200cc00b05022a0c01e811500ed004607a8003001216dc3a289250e8e012404e80d50e3a00ec0258065012602ac58282ad0d79002600484a7002a03d4004c57900060124036809d0076004402d8073151a011c2db87470e9a1d143a889830d4e255c492863b147e28bc2a28051012e104400285bf011a002408d80e307a2107410481ff040a0bbc18c82bb0062068c2d6801f13f500460018051151a001402380970822038c5848747125a026c2df874d0db6260c0128097008e00ec2bc806d00a600f4053802700620efc37486eb0716028c0d781dd11e1000e1c18003002216dc3a3894b000a01544c78cad002216dc3a3800500aa10bc001802f125a0d3c0424015802a002a001c383000600442db800500161d1c4a5892d00aa10bc4c7834f057a00a45f480a11626021407940118016000c00884a7002b311c03b40118022005400180188023002c00a8011000a09fc00580d9007e0e6415e842f04c601a404888828023)) (q (ReplayFast.packedGroup 3 0x4c090800d15d2041c0458355045a05ba005c011001e11dc0e184e0801300440108007002a25842a4854b0006008400380010ec618ec3ae86930026048412f800b0476057c0b7828f058a08c4083800900660bec145401580420014000842f023900360068007000200840028011023a03dc21781a50eba1b64155812100270424001c0010042001c0088063000601ec0b780150026057c17e82c500120f5453d4015800601dc0ce80170035000e003800f0042000c0088001001a0014031849f01ee080c00a815f05fa176c16289a50ebe1d5c05788d70b561c7c35d81c3037e0e3c0148034802b00340008011004e) (ReplayFast.packedGroup 1 0x3c00380110042000400a800d12c21d743af86f30e661c7c004861d18220f7408e800b0006057c514807b02dd000e0018021000a009c0008007089e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476952 : (runProg 6 (evenMask 217) (s2476952,get4 s2476952 0) p2476952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h28 h29 h52 h58 h61 h64 h91 h105 h107 h108 h112 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u27 := (R u91 Z1322 91)
  have u93 := (R u29 Z1428 29)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2476952 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3997 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1122 7),(R (R Z2141 u41 41) u58 58),(R u112 Z3293 112)⟩,⟨⟨(R u71 Z313 71),(R (R Z4114 u106 106) u109 109),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u91 Z1403 91),Z2551,Z3488⟩,⟨(R u6 Z648 6),Z1544,Z2762,Z3737⟩,⟨Z892,(R Z1850 u108 108),(R (R Z2880 u52 52) u64 64),Z3904⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4019,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1156 71),Z2291,(R u112 Z3310 112)⟩,⟨⟨Z421,Z4151,Z421,Z421⟩,Z1419,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3522⟩,⟨(R u7 Z701 7),Z1615,Z2784,Z3810⟩,⟨Z951,(R u6 Z1921 6),Z2908,Z3930⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4043,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1210,(R u112 Z2371 112),Z3353⟩,⟨Z474,(R u29 Z1483 29),Z2687,Z3596⟩,⟨(R u112 Z772 112),Z1698,Z2804,Z3840⟩,⟨(R u29 Z1019 29),(R u7 Z1967 7),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3953⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4091 u106 106),(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1295 u28 28) u58 58),(R u112 Z2476 112),Z3417⟩,⟨(R Z577 u108 108),Z1519,(R Z2722 u61 61),Z3661⟩,⟨Z849,(R u115 (R u107 Z1780 107) 115),(R u115 Z2838 115),Z3878⟩,⟨Z1079,Z2017,(R Z3208 u125 125),Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4005,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1129 7),(R u107 (R u105 Z2209 105) 107),(R u112 Z3298 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4120 u106 106),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u91 Z1407 91),(R (R Z2565 u52 52) u58 58),Z3500⟩,⟨Z656,(R u91 Z1566 91),Z2767,Z3756⟩,⟨(R (R Z922 u27 27) u51 51),Z1860,(R (R Z2884 u52 52) u64 64),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4025,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1172,(R (R Z2302 u41 41) u61 61),Z3319⟩,⟨⟨Z428,Z4160,Z428,Z428⟩,(R u29 Z1430 29),(R u115 Z2675 115),Z3539⟩,⟨(R u71 Z717 71),Z1623,Z2788,Z3824⟩,⟨(R (R Z976 u28 28) u52 52),(R u70 Z1935 70),(R u57 Z2920 57),Z3934⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4047,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1225 57),Z2398,Z3376⟩,⟨(R u107 Z507 107),(R u29 Z1487 29),Z2692,Z3616⟩,⟨Z786,Z1705,Z2809,Z3860⟩,⟨Z1043,(R u7 Z1976 7),(R (R Z3103 u108 108) u123 123),(R Z3957 u106 106)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4098,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1320 u89 89) u122 122),(R u112 Z2485 112),Z3433⟩,⟨Z587,Z1525,(R (R Z2748 u113 113) u125 125),Z3689⟩,⟨Z860,Z1812,(R u115 Z2843 115),Z3882⟩,⟨(R u70 Z1093 70),(R u112 Z2039 112),Z3231,Z3979⟩⟩⟩,⟨⟨⟨⟨Z35,Z4009,Z35,Z35⟩,(R u71 Z1142 71),Z2237,(R u112 Z3302 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4135 u109 109),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u91 Z1411 91),(R (R Z2589 u113 113) u122 122),Z3509⟩,⟨(R u70 Z676 70),(R u91 Z1578 91),Z2776,Z3775⟩,⟨(R u115 Z928 115),(R Z1874 u5 5),Z2892,Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4030,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1181,Z2336,Z3328⟩,⟨⟨Z437,Z4164,Z437,Z437⟩,(R u29 Z1449 29),(R u115 Z2679 115),Z3564⟩,⟨(R u71 Z730 71),Z1635,Z2793,Z3828⟩,⟨Z998,(R u70 Z1944 70),(R u57 Z3000 57),Z3938⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4054 u109 109),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1269,(R u112 (R u107 Z2415 107) 112),Z3384⟩,⟨Z534,Z1492,Z2704,Z3620⟩,⟨(R u1 Z802 1),Z1731,Z2820,Z3864⟩,⟨(R u6 Z1063 6),(R u71 Z1994 71),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3965⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4102 u106 106),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u91 Z1356 91),(R u57 Z2496 57),Z3441⟩,⟨(R Z602 u5 5),(R Z1530 u93 93),Z2753,Z3708⟩,⟨Z870,(R Z1823 u52 52),Z2847,Z3895⟩,⟨(R u70 Z1100 70),(R u112 Z2048 112),(R (R Z3235 u61 61) u64 64),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4013,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1150 71),(R (R Z2248 u43 43) u48 48),(R u112 Z3306 112)⟩,⟨⟨(R u1 Z373 1),(R Z4139 u109 109),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1415,(R u115 Z2627 115),Z3515⟩,⟨(R u7 Z694 7),(R (R Z1609 u28 28) u64 64),Z2780,Z3782⟩,⟨(R u91 Z935 91),(R u6 Z1912 6),Z2901,(R Z3922 u109 109)⟩⟩,⟨⟨⟨Z187,Z4036,Z187,Z187⟩,Z1198,Z2348,Z3337⟩,⟨Z446,(R (R u29 Z1453 29) u61 61),(R u115 Z2683 115),Z3570⟩,⟨Z751,Z1639,Z2800,Z3833⟩,⟨Z1002,(R u70 Z1950 70),(R (R (R Z3075 u28 28) u58 58) u64 64),Z3945⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4060,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1291 u28 28) u58 58),(R u112 Z2464 112),Z3390⟩,⟨(R Z552 u28 28),Z1497,Z2713,Z3654⟩,⟨(R u65 Z824 65),Z1747,(R u115 Z2833 115),Z3874⟩,⟨(R u6 Z1073 6),(R u71 Z2003 71),Z3198,Z3971⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4109,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R Z2511 u51 51),Z3456⟩,⟨(R u6 Z641 6),(R u29 Z1536 29),Z2757,Z3715⟩,⟨Z878,(R Z1846 u108 108),Z2859,Z3900⟩,⟨(R u7 Z1113 7),Z2132,(R (R Z3260 u123 123) u125 125),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3998 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1124 7),(R (R Z2142 u41 41) u58 58),Z3294⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4116 u106 106),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u91 Z1404 91),Z2560,Z3491⟩,⟨(R u6 Z650 6),(R u29 Z1549 29),Z2764,Z3746⟩,⟨Z894,(R Z1851 u108 108),(R (R Z2881 u52 52) u64 64),Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4020,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1163,(R (R Z2297 u41 41) u61 61),Z3312⟩,⟨⟨Z422,Z4152,Z422,Z422⟩,Z1420,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3524⟩,⟨(R u7 Z703 7),Z1616,Z2785,Z3816⟩,⟨(R (R Z973 u28 28) u52 52),(R u6 Z1923 6),Z2909,Z3931⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4044,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1212,(R (R Z2380 u106 106) u109 109),Z3372⟩,⟨Z475,(R u29 Z1484 29),Z2688,Z3613⟩,⟨(R u112 Z775 112),Z1699,Z2805,Z3854⟩,⟨(R u29 Z1022 29),(R u7 Z1968 7),(R (R Z3100 u122 122) u123 123),Z3954⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4093 u109 109),(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1317 u89 89) u122 122),(R u112 (R Z2482 u108 108) 112),Z3424⟩,⟨(R Z578 u108 108),Z1520,(R Z2724 u61 61),Z3663⟩,⟨Z854,(R u115 (R u107 Z1789 107) 115),(R u115 Z2839 115),Z3879⟩,⟨(R u70 Z1086 70),Z2023,(R (R Z3209 u122 122) u125 125),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1130 7),(R u107 (R u105 Z2211 105) 107),Z3299⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4121 u106 106),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u91 Z1408 91),(R (R Z2567 u52 52) u58 58),Z3501⟩,⟨(R u70 Z670 70),(R u91 Z1567 91),Z2768,Z3757⟩,⟨(R (R Z924 u27 27) u51 51),Z1863,(R (R Z2885 u52 52) u64 64),Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4027,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1174,Z2329,Z3320⟩,⟨⟨Z431,Z4161,Z431,Z431⟩,(R u29 Z1431 29),(R u115 Z2676 115),Z3546⟩,⟨(R u71 Z720 71),Z1627,Z2790,Z3825⟩,⟨(R (R Z977 u28 28) u52 52),(R u70 Z1938 70),(R u57 Z2922 57),Z3935⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4050,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1226 57),(R (R Z2404 u43 43) u48 48),Z3378⟩,⟨(R u107 (R u91 Z510 91) 107),(R u29 Z1488 29),Z2693,Z3617⟩,⟨Z792,Z1707,Z2810,Z3861⟩,⟨(R (R Z1051 u69 69) u93 93),(R u7 Z1977 7),(R (R Z3104 u108 108) u122 122),(R Z3958 u106 106)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4099,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1321 u122 122),(R u112 (R Z2486 u108 108) 112),Z3434⟩,⟨(R u29 Z590 29),Z1526,(R Z2750 u125 125),Z3690⟩,⟨Z863,Z1817,(R u115 Z2844 115),Z3883⟩,⟨(R u70 Z1095 70),(R u112 Z2042 112),(R (R Z3232 u61 61) u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4010,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1144 71),Z2238,Z3303⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4136 u109 109),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1412,(R (R Z2591 u113 113) u122 122),Z3510⟩,⟨(R u70 Z677 70),(R u91 Z1579 91),Z2777,Z3776⟩,⟨(R u91 Z929 91),(R Z1875 u5 5),Z2893,(R Z3917 u106 106)⟩⟩,⟨⟨⟨Z161,Z4031,Z161,Z161⟩,Z1184,Z2337,Z3331⟩,⟨⟨Z440,Z4165,Z440,Z440⟩,(R (R u29 Z1450 29) u61 61),(R u115 Z2680 115),Z3566⟩,⟨(R u71 Z732 71),Z1636,Z2794,Z3829⟩,⟨Z999,(R u70 Z1946 70),Z3052,Z3940⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4056,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1275,(R u112 Z2416 112),Z3385⟩,⟨Z540,Z1493,Z2706,Z3641⟩,⟨(R u1 Z804 1),(R (R Z1741 u97 97) u106 106),Z2821,Z3866⟩,⟨(R u6 Z1067 6),(R u71 Z1997 71),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3966⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4104 u109 109),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u91 Z1365 91),(R u57 Z2497 57),Z3443⟩,⟨Z633,(R Z1531 u93 93),Z2754,Z3710⟩,⟨Z873,(R Z1824 u52 52),(R u115 Z2849 115),Z3896⟩,⟨(R u70 Z1102 70),(R u112 Z2051 112),(R Z3237 u61 61),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4014,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1152 71),Z2278,(R u112 Z3307 112)⟩,⟨⟨(R u1 Z376 1),Z4148,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1416,(R u115 Z2630 115),Z3517⟩,⟨(R u7 Z695 7),(R (R Z1610 u28 28) u64 64),Z2781,Z3801⟩,⟨(R u115 Z937 115),(R u6 Z1914 6),Z2904,Z3925⟩⟩,⟨⟨⟨Z188,(R Z4037 u106 106),Z188,Z188⟩,Z1200,(R Z2351 u48 48),Z3339⟩,⟨Z459,(R (R u29 Z1454 29) u61 61),Z2684,Z3589⟩,⟨(R Z761 u48 48),Z1693,Z2801,Z3835⟩,⟨Z1003,(R u70 Z1951 70),(R (R (R Z3076 u28 28) u52 52) u58 58),Z3946⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4061,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1292 u28 28) u58 58),(R u112 Z2465 112),Z3408⟩,⟨(R Z553 u28 28),Z1499,Z2716,Z3656⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1772 u43 43) u51 51),Z2835,Z3875⟩,⟨(R u6 Z1074 6),(R u71 Z2004 71),(R (R Z3205 u122 122) u125 125),Z3972⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4110,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R u91 Z1373 91) u123 123),Z2541,Z3469⟩,⟨(R u6 Z642 6),(R u29 Z1537 29),Z2758,Z3725⟩,⟨Z880,(R Z1847 u108 108),Z2862,Z3901⟩,⟨(R u7 Z1116 7),Z2135,(R Z3262 u123 123),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4001,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u7 Z1126 7),(R Z2143 u58 58),(R u112 Z3296 112)⟩,⟨⟨Z315,(R Z4118 u106 106),Z315,Z315⟩,(R u91 Z1405 91),(R (R Z2562 u52 52) u58 58),Z3495⟩,⟨(R u6 Z651 6),(R u29 Z1550 29),Z2765,Z3749⟩,⟨Z898,Z1852,(R Z2882 u52 52),Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4021 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1168,(R (R Z2299 u41 41) u61 61),Z3317⟩,⟨⟨Z424,Z4158,Z424,Z424⟩,Z1421,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3531⟩,⟨(R u7 Z704 7),Z1621,Z2786,Z3817⟩,⟨(R Z974 u52 52),(R u6 Z1924 6),Z2910,Z3932⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4045,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1213,Z2382,Z3373⟩,⟨(R (R Z500 u27 27) u43 43),(R u29 Z1485 29),Z2690,Z3614⟩,⟨(R u112 Z781 112),Z1701,Z2806,Z3858⟩,⟨(R Z1027 u5 5),(R u7 Z1973 7),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3955⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4095,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1318 u89 89) u122 122),(R u112 (R Z2483 u108 108) 112),Z3425⟩,⟨(R Z579 u108 108),Z1522,(R Z2725 u61 61),Z3670⟩,⟨Z856,Z1799,Z2840,Z3880⟩,⟨(R u70 Z1089 70),(R Z2033 u48 48),(R Z3210 u122 122),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1132,(R u107 Z2214 107),(R u112 Z3300 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4122 u106 106),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u91 Z1409 91),Z2583,Z3503⟩,⟨(R u70 Z673 70),Z1569,Z2770,Z3763⟩,⟨Z925,Z1866,Z2888,Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4028,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1176,Z2334,Z3321⟩,⟨⟨Z433,Z4162,Z433,Z433⟩,(R u29 Z1439 29),(R u115 Z2677 115),Z3550⟩,⟨(R u71 Z721 71),Z1629,Z2791,Z3826⟩,⟨Z978,(R u70 Z1940 70),(R u57 Z2927 57),Z3936⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4051,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 (R u29 Z1234 29) 57),(R u112 (R u107 Z2413 107) 112),Z3380⟩,⟨(R u107 (R u91 Z519 91) 107),(R u29 Z1490 29),Z2699,Z3618⟩,⟨(R u1 Z795 1),Z1710,Z2814,Z3862⟩,⟨(R (R Z1054 u69 69) u93 93),(R u7 Z1978 7),Z3158,(R Z3961 u109 109)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4100,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u91 Z1353 91),(R u112 (R Z2487 u108 108) 112),Z3437⟩,⟨(R u29 Z596 29),(R Z1528 u93 93),(R (R Z2751 u113 113) u125 125),Z3696⟩,⟨Z866,(R Z1820 u52 52),(R u115 Z2845 115),Z3884⟩,⟨(R u70 Z1097 70),Z2043,(R (R Z3233 u61 61) u64 64),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4011,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1146 71),Z2239,(R u112 Z3304 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4137 u109 109),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1413,(R (R Z2592 u113 113) u122 122),Z3512⟩,⟨(R u70 Z679 70),(R Z1584 u93 93),Z2778,Z3778⟩,⟨(R u115 Z931 115),(R (R (R Z1900 u69 69) u97 97) u109 109),Z2896,(R Z3918 u106 106)⟩⟩,⟨⟨⟨Z162,Z4032,Z162,Z162⟩,Z1187,Z2339,Z3333⟩,⟨⟨Z442,Z4166,Z442,Z442⟩,(R (R u29 Z1451 29) u61 61),(R u115 Z2681 115),Z3568⟩,⟨Z739,Z1637,Z2796,Z3830⟩,⟨Z1000,(R u70 Z1947 70),(R (R (R Z3073 u52 52) u58 58) u64 64),Z3943⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4058,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1277,(R u107 Z2425 107),Z3386⟩,⟨(R Z550 u28 28),Z1494,Z2707,Z3645⟩,⟨(R u1 Z811 1),(R (R Z1744 u97 97) u106 106),(R Z2829 u51 51),Z3868⟩,⟨(R u6 Z1069 6),(R u71 Z1999 71),(R (R (R Z3181 u58 58) u61 61) u64 64),Z3969⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4106,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u57 Z2505 57),Z3445⟩,⟨(R u6 Z635 6),(R Z1532 u93 93),Z2755,Z3712⟩,⟨Z875,(R Z1825 u52 52),(R u115 Z2850 115),Z3897⟩,⟨(R u70 Z1103 70),(R u112 Z2054 112),(R (R Z3258 u123 123) u125 125),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4015,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1153 71),Z2280,Z3308⟩,⟨⟨(R u1 Z379 1),Z4149,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1417,(R u115 Z2639 115),Z3519⟩,⟨(R u7 Z697 7),(R (R Z1612 u28 28) u64 64),Z2782,Z3803⟩,⟨(R u115 (R u91 Z939 91) 115),(R u6 Z1918 6),Z2906,Z3926⟩⟩,⟨⟨⟨Z189,(R Z4039 u109 109),Z189,Z189⟩,Z1204,(R Z2353 u48 48),Z3341⟩,⟨(R (R Z469 u73 73) u106 106),Z1481,Z2685,Z3591⟩,⟨(R Z763 u48 48),Z1695,Z2802,Z3837⟩,⟨Z1004,Z1958,(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),Z3947⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4062,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1293 u28 28) u58 58),(R u112 Z2470 112),Z3412⟩,⟨(R Z575 u108 108),Z1500,Z2719,Z3658⟩,⟨Z845,(R u107 Z1777 107),Z2836,Z3876⟩,⟨(R u6 Z1076 6),Z2011,(R (R Z3206 u122 122) u125 125),Z3973⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4111,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2547,Z3470⟩,⟨(R u6 Z644 6),(R u29 Z1538 29),Z2759,Z3733⟩,⟨Z886,Z1848,Z2863,Z3902⟩,⟨(R u7 Z1118 7),(R (R Z2138 u41 41) u58 58),(R (R Z3263 u123 123) u125 125),(R Z3993 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4002,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1127 7),(R u107 (R u105 Z2207 105) 107),Z3297⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4119 u106 106),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u91 Z1406 91),(R (R Z2563 u52 52) u58 58),Z3498⟩,⟨(R u6 Z653 6),(R u91 Z1565 91),Z2766,Z3754⟩,⟨Z899,Z1857,(R Z2883 u64 64),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4023 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1170,(R (R Z2301 u41 41) u61 61),Z3318⟩,⟨⟨Z425,Z4159,Z425,Z425⟩,Z1427,(R u115 Z2674 115),Z3534⟩,⟨(R u7 Z706 7),Z1622,Z2787,Z3823⟩,⟨(R (R Z975 u28 28) u52 52),(R u6 Z1925 6),Z2911,Z3933⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4046,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u57 (R u29 Z1223 29) 57),Z2396,Z3375⟩,⟨(R u91 Z506 91),(R u29 Z1486 29),Z2691,Z3615⟩,⟨(R u112 Z784 112),Z1704,Z2808,Z3859⟩,⟨Z1037,(R u7 Z1974 7),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3956⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4097,(R u7 Z294 7),(R u7 Z294 7)⟩,(R (R Z1319 u89 89) u122 122),(R u112 (R Z2484 u108 108) 112),Z3427⟩,⟨(R u29 Z586 29),Z1523,(R (R Z2747 u113 113) u125 125),Z3684⟩,⟨Z858,Z1810,Z2841,Z3881⟩,⟨(R u70 Z1091 70),(R Z2035 u48 48),Z3211,Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4008,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u71 Z1139 71),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3301⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4133 u109 109),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u91 Z1410 91),(R (R Z2588 u113 113) u122 122),Z3505⟩,⟨(R u70 Z674 70),Z1570,Z2771,Z3767⟩,⟨(R u91 Z926 91),Z1869,Z2889,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4029,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1178,Z2335,Z3324⟩,⟨⟨Z434,Z4163,Z434,Z434⟩,(R u29 Z1445 29),(R u115 Z2678 115),Z3563⟩,⟨(R u71 Z729 71),Z1634,Z2792,Z3827⟩,⟨Z984,(R u70 Z1941 70),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u61 61),Z3937⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4052 u106 106),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 (R u29 Z1235 29) 57),(R u112 (R u107 Z2414 107) 112),Z3382⟩,⟨Z527,(R u29 Z1491 29),Z2700,Z3619⟩,⟨(R u1 Z798 1),Z1716,Z2815,Z3863⟩,⟨(R u6 Z1060 6),Z1979,Z3178,(R Z3962 u109 109)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4101,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u91 Z1354 91),(R u57 Z2493 57),Z3439⟩,⟨(R u29 Z599 29),(R Z1529 u93 93),(R (R Z2752 u113 113) u125 125),Z3707⟩,⟨Z868,(R Z1822 u52 52),Z2846,Z3886⟩,⟨(R u70 Z1099 70),(R u112 Z2045 112),(R (R Z3234 u61 61) u64 64),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4012,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1148 71),Z2243,Z3305⟩,⟨⟨(R u1 Z370 1),(R Z4138 u109 109),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1414,(R Z2593 u122 122),Z3514⟩,⟨(R u7 Z688 7),Z1587,Z2779,Z3780⟩,⟨(R u115 (R u91 Z933 91) 115),Z1905,Z2898,(R Z3921 u109 109)⟩⟩,⟨⟨⟨Z163,Z4035,Z163,Z163⟩,Z1196,Z2346,Z3335⟩,⟨⟨Z443,Z4167,Z443,Z443⟩,(R (R u29 Z1452 29) u61 61),(R u115 Z2682 115),Z3569⟩,⟨Z745,Z1638,Z2797,Z3832⟩,⟨Z1001,(R u70 Z1949 70),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3944⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4059,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1286,(R u107 Z2427 107),Z3388⟩,⟨(R Z551 u28 28),Z1496,Z2712,Z3653⟩,⟨(R u65 Z821 65),Z1746,(R Z2832 u51 51),Z3873⟩,⟨(R u6 Z1071 6),(R u71 Z2000 71),(R (R Z3183 u58 58) u61 61),Z3970⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4108,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u57 Z2506 57),Z3446⟩,⟨(R u6 Z638 6),Z1534,Z2756,Z3713⟩,⟨Z876,Z1826,Z2856,Z3898⟩,⟨Z1110,Z2060,(R (R Z3259 u123 123) u125 125),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4016,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1155 71),Z2285,(R u112 Z3309 112)⟩,⟨⟨(R Z391 u41 41),Z4150,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1418,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3521⟩,⟨(R u7 Z700 7),(R (R Z1613 u28 28) u64 64),Z2783,Z3806⟩,⟨(R u115 (R u91 Z942 91) 115),(R u6 Z1920 6),Z2907,Z3929⟩⟩,⟨⟨⟨Z190,Z4041,Z190,Z190⟩,Z1207,(R u112 Z2369 112),Z3352⟩,⟨(R (R Z472 u73 73) u106 106),(R u29 Z1482 29),Z2686,Z3593⟩,⟨(R u112 Z769 112),Z1696,Z2803,Z3839⟩,⟨(R u29 Z1013 29),(R u7 Z1965 7),Z3096,Z3948⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4090,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1294 u58 58),(R u112 Z2475 112),Z3415⟩,⟨(R Z576 u108 108),Z1518,(R Z2721 u61 61),Z3660⟩,⟨Z847,(R u115 Z1778 115),(R u115 Z2837 115),Z3877⟩,⟨(R u6 Z1077 6),Z2014,(R (R Z3207 u122 122) u125 125),Z3974⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4112,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u91 Z1402 91),Z2548,Z3472⟩,⟨(R u6 Z647 6),Z1543,Z2760,Z3735⟩,⟨Z889,(R Z1849 u108 108),Z2869,Z3903⟩,⟨(R u7 Z1120 7),(R (R Z2140 u41 41) u58 58),Z3292,(R Z3994 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476952 ok2476952)
