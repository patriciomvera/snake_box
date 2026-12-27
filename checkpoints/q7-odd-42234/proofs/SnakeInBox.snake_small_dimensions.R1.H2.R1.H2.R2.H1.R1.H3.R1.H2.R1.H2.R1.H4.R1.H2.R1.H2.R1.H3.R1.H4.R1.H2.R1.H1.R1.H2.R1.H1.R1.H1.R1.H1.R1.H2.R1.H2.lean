import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2305605 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 1941737) (lf 16644915306) (lf 1161964988953313284)) (node (lf 7084274890716363292816) (lf 2072821) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4765294659) (lf 3391797) (lf 4765294659) (lf 4765294659)) (node (lf 123709622493385) (lf 1884200) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 663569) (lf 138004750246123) (lf 663569) (lf 663569)) (node (lf 1515577) (lf 16846250203) (lf 1515577) (lf 1515577)) (node (lf 128107132035269) (lf 3408215) (lf 128107132035269) (lf 128107132035269)) (node (lf 120410684874907) (lf 16107618416) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 101715094446217) (lf 1135039063399416012) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570810925) (lf 9335178535360133824700) (lf 68723570810925) (lf 68723570810925)) (node (lf 5436465227) (lf 3473789) (lf 5436465227) (lf 5436465227)) (node (lf 139103322218715) (lf 1884352) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 12684894365) (lf 1974385) (lf 12684894365) (lf 12684894365)) (node (lf 140200686117023) (lf 141304224751841) (lf 140200686117023) (lf 140200686117023)) (node (lf 14631469267) (lf 16912449543) (lf 14631469267) (lf 14631469267)) (node (lf 123710025195727) (lf 15436824666) (lf 123710025195727) (lf 123710025195727)))) (node (node (node (lf 188423) (lf 15571148998) (lf 16913465468) (lf 188423)) (node (lf 16040468655) (lf 1153058410180968664) (lf 16040468655) (lf 16040468655)) (node (lf 11953868503918561476612) (lf 3350935) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 119311307448473) (lf 1572916) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 1712273) (lf 137454927306954) (lf 1712273) (lf 1712273)) (node (lf 136901614297241) (lf 208915598770268) (lf 136901614297241) (lf 136901614297241)) (node (lf 119860593524939) (lf 3408225) (lf 119860593524939) (lf 119860593524939)) (node (lf 9224371956933029609626) (lf 12886425658) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 1269787) (lf 132507192058063) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 1153061709118554302) (lf 139100906021021) (lf 139100906021021)) (node (lf 13893198023) (lf 10200743943) (lf 13893198023) (lf 13893198023)) (node (lf 121510733455517) (lf 16913006716) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 14832607389) (lf 132507192107185) (lf 14832607389) (lf 14832607389)) (node (lf 140200551866543) (lf 141303956250817) (lf 140200551866543) (lf 140200551866543)) (node (lf 1531274456545656852) (lf 2031761) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 140202833862815) (lf 138553095848026) (lf 140202833862815) (lf 140202833862815)))) (node (node (node (lf 13422952585) (lf 16175145191) (lf 13422952585) (lf 13422952585)) (node (lf 169328817668149) (lf 1153058409375531192) (lf 169328817668149) (lf 169328817668149)) (node (lf 127007486189767) (lf 3457353) (lf 127007486189767) (lf 127007486189767)) (node (lf 136903761928345) (lf 2031668) (lf 136903761928345) (lf 136903761928345))) (node (node (lf 117108525703317) (lf 16175177963) (lf 117108525703317) (lf 117108525703317)) (node (lf 105016045559963) (lf 1711436585126035516) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241755205) (lf 3482023) (lf 6241755205) (lf 6241755205)) (node (lf 53332555817045) (lf 15436562490) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 120409073901723) (lf 140203773485287) (lf 120409073901723) (lf 120409073901723)) (node (lf 138551351550108) (lf 141304359002361) (lf 138551351550108) (lf 138551351550108)) (node (lf 16040714439) (lf 1572871) (lf 16040714439) (lf 16040714439)) (node (lf 139103322218709) (lf 17047289928) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 14966595743) (lf 9445818463007429755056) (lf 14966595743) (lf 14966595743)) (node (lf 7084410014100092207262) (lf 3162371) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 117112149942421) (lf 12886147096) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144037465621381278) (lf 131956428636256) (lf 1144037465621381278) (lf 1144037465621381278)))) (node (node (node (lf 1433759) (lf 132506789404873) (lf 1433759) (lf 1433759)) (node (lf 12752191671) (lf 16980598971) (lf 12752191671) (lf 12752191671)) (node (lf 12101532530700077023240) (lf 3424597) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 121510733439179) (lf 14228570196) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 1253401) (lf 16980517101) (lf 1253401) (lf 1253401)) (node (lf 137451571470490) (lf 9445872513900345131228) (lf 137451571470490) (lf 137451571470490)) (node (lf 14027432133) (lf 3375485) (lf 14027432133) (lf 14027432133)) (node (lf 68725987057741) (lf 13423345736) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 10537361557) (lf 140203773452495) (lf 10537361557) (lf 10537361557)) (node (lf 106115691372719) (lf 141304358969537) (lf 106115691372719) (lf 106115691372719)) (node (lf 8265082710607389065360) (lf 15033171975) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 139103053717709) (lf 16644735060) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 14966579351) (lf 16779215058) (lf 14966579351) (lf 14966579351)) (node (lf 106115557171361) (lf 3514795) (lf 106115557171361) (lf 106115557171361)) (node (lf 9002984002601856041108) (lf 17046896664) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445746397716005191840) (lf 16108011632) (lf 9445746397716005191840) (lf 9445746397716005191840))))) (node (node (node (node (lf 172037) (lf 134156258181316) (lf 17047568490) (lf 172037)) (node (lf 8264866511433774596240) (lf 16980549845) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5033730115) (lf 3424565) (lf 5033730115) (lf 5033730115)) (node (lf 136904298930389) (lf 2031656) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 1187977) (lf 131407546245323) (lf 1187977) (lf 1187977)) (node (lf 31339638497305) (lf 16846250171) (lf 31339638497305) (lf 31339638497305)) (node (lf 8560262138234951729288) (lf 3473751) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224371956933029675210) (lf 2031798) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 6789122479188201341064) (lf 1957999) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723570810909) (lf 9445872510601273245884) (lf 68723570810909) (lf 68723570810909)) (node (lf 14027448519) (lf 3506557) (lf 14027448519) (lf 14027448519)) (node (lf 123709890977949) (lf 15705047146) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 14832378013) (lf 13577312605488510992464) (lf 14832378013) (lf 14832378013)) (node (lf 105015911309487) (lf 141304224751809) (lf 105015911309487) (lf 105015911309487)) (node (lf 1744981) (lf 2080775) (lf 1744981) (lf 1744981)) (node (lf 140202833862875) (lf 128657491050586) (lf 140202833862875) (lf 140202833862875)))) (node (node (node (lf 581639) (lf 130857454854342) (lf 2081016) (lf 581639)) (node (lf 16040583343) (lf 1153058410180968632) (lf 16040583343) (lf 16040583343)) (node (lf 13758963909) (lf 3178821) (lf 13758963909) (lf 13758963909)) (node (lf 136903762026649) (lf 14630469684) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 1812111379) (lf 1941613) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184537) (lf 208915598770236) (lf 136902151184537) (lf 136902151184537)) (node (lf 128656686547147) (lf 3490145) (lf 128656686547147) (lf 128656686547147)) (node (lf 9224362949183415074970) (lf 109963645616186) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 102815008792731) (lf 132507192058031) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472861) (lf 1153061709118423230) (lf 139101174472861) (lf 139101174472861)) (node (lf 14966972619) (lf 327687) (lf 14966972619) (lf 14966972619)) (node (lf 139103053766861) (lf 2080960) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 8117414157133615939732) (lf 9445818464107210014928) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 140200551866527) (lf 141303956119745) (lf 140200551866527) (lf 140200551866527)) (node (lf 119311307530389) (lf 2080785) (lf 119311307530389) (lf 119311307530389)) (node (lf 140202699612367) (lf 17047437402) (lf 140202699612367) (lf 140202699612367)))) (node (node (node (lf 9887797121271134814212) (lf 16712016103) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1387141674337476628) (lf 17114833147) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 13826064583) (lf 3490121) (lf 13826064583) (lf 13826064583)) (node (lf 1008925627771322520) (lf 2080820) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 10470228117) (lf 16980484331) (lf 10470228117) (lf 10470228117)) (node (lf 137451705696443) (lf 141304224768237) (lf 137451705696443) (lf 137451705696443)) (node (lf 13758980293) (lf 3506545) (lf 13758980293) (lf 13758980293)) (node (lf 68725987057755) (lf 131953878499386) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 102265185861787) (lf 131407411994799) (lf 102265185861787) (lf 102265185861787)) (node (lf 106115691405495) (lf 141304359002305) (lf 106115691405495) (lf 106115691405495)) (node (lf 16040845519) (lf 13422362631) (lf 16040845519) (lf 16040845519)) (node (lf 123709890928797) (lf 119860995244116) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 10671579287) (lf 2056437) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588751483038) (lf 3187075) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9003002018649834406084) (lf 123155503644696) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1585320401457348688) (lf 16644833376) (lf 1585320401457348688) (lf 1585320401457348688)))) (node (node (node (lf 1695903) (lf 136904835915977) (lf 1695903) (lf 1695903)) (node (lf 104465954168982) (lf 17114816747) (lf 104465954168982) (lf 104465954168982)) (node (lf 12101532530700077006856) (lf 3490133) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 121510733373595) (lf 14631223386) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 10330428896601853558792) (lf 16175177933) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 137451705688218) (lf 9445872513900345131196) (lf 137451705688218) (lf 137451705688218)) (node (lf 15906513101) (lf 3391869) (lf 15906513101) (lf 15906513101)) (node (lf 68725987057693) (lf 14228652116) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 12684861595) (lf 140203773452463) (lf 12684861595) (lf 12684861595)) (node (lf 106115691372703) (lf 141304358904001) (lf 106115691372703) (lf 106115691372703)) (node (lf 8855378520966094717072) (lf 1884167) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139103053717661) (lf 138552693194836) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 14966841503) (lf 16980582645) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595545776) (lf 3547567) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003002017000365523092) (lf 1490984) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445746397716005126304) (lf 2031846) (lf 9445746397716005126304) (lf 9445746397716005126304))))) (node (node (node (node (lf 565253) (lf 130857454854342) (lf 16644964464) (lf 565253)) (node (lf 8265006124671624773776) (lf 2007253) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1613893) (lf 3506485) (lf 1613893) (lf 1613893)) (node (lf 123709622493337) (lf 2080808) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 1319057) (lf 137454927315179) (lf 1319057) (lf 1319057)) (node (lf 106115288719513) (lf 16846119099) (lf 106115288719513) (lf 106115288719513)) (node (lf 8560262142083443753096) (lf 3359067) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8191345281055680184474) (lf 16912924796) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 7969822186296669536392) (lf 132507192090855) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115557187741) (lf 141304358887615) (lf 106115557187741) (lf 106115557187741)) (node (lf 14966989007) (lf 3383707) (lf 14966989007) (lf 14966989007)) (node (lf 121510733455565) (lf 16107700336) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 12684861589) (lf 141303419363565) (lf 12684861589) (lf 12684861589)) (node (lf 105015911309471) (lf 141304224555201) (lf 105015911309471) (lf 105015911309471)) (node (lf 186923151433796) (lf 1491089) (lf 186923151433796) (lf 186923151433796)) (node (lf 123710025195679) (lf 131956025983066) (lf 123710025195679) (lf 123710025195679)))) (node (node (node (lf 40134926082057) (lf 15973802182) (lf 17047715964) (lf 40134926082057)) (node (lf 130854635831471) (lf 1153058410180837560) (lf 130854635831471) (lf 130854635831471)) (node (lf 14295834821) (lf 3195205) (lf 14295834821) (lf 14295834821)) (node (lf 136904298930377) (lf 15033172020) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 1220629) (lf 68727060930667) (lf 1220629) (lf 1220629)) (node (lf 105565532897432) (lf 208915598639164) (lf 105565532897432) (lf 105565532897432)) (node (lf 5167996997) (lf 3514795) (lf 5167996997) (lf 5167996997)) (node (lf 9224371956382669815962) (lf 119859250413626) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 120407194837147) (lf 140203907735759) (lf 120407194837147) (lf 120407194837147)) (node (lf 105565801365660) (lf 1153061708313116862) (lf 105565801365660) (lf 105565801365660)) (node (lf 16040714443) (lf 425991) (lf 16040714443) (lf 16040714443)) (node (lf 139103053766813) (lf 15436677192) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 10805829783) (lf 9445818464107210014896) (lf 10805829783) (lf 10805829783)) (node (lf 140200551833775) (lf 9482770506746634698944) (lf 140200551833775) (lf 140200551833775)) (node (lf 121510330785989) (lf 2080913) (lf 121510330785989) (lf 121510330785989)) (node (lf 140202699612319) (lf 15436873824) (lf 140202699612319) (lf 140202699612319)))) (node (node (node (lf 1679517) (lf 15638257865) (lf 1679517) (lf 1679517)) (node (lf 169328549208084) (lf 16980599019) (lf 169328549208084) (lf 169328549208084)) (node (lf 15436726471) (lf 3211601) (lf 15436726471) (lf 15436726471)) (node (lf 1558297154291458122) (lf 12483739706) (lf 1558297154291458122) (lf 1558297154291458122))) (node (node (lf 100615985504407) (lf 15906726093) (lf 100615985504407) (lf 100615985504407)) (node (lf 1126004373065261210) (lf 139105067180253) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832738507) (lf 3449251) (lf 14832738507) (lf 14832738507)) (node (lf 68725718605909) (lf 16644522042) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 119857371906203) (lf 140203773485263) (lf 119857371906203) (lf 119857371906203)) (node (lf 106115691405471) (lf 141304358969585) (lf 106115691405471) (lf 106115691405471)) (node (lf 62128917192777) (lf 14227767303) (lf 62128917192777) (lf 62128917192777)) (node (lf 139103322218701) (lf 123159530176596) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 12819095707) (lf 2007251) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 3416479) (lf 106115691389105) (lf 106115691389105)) (node (lf 8117540287063797563540) (lf 15436283928) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445746397716005191888) (lf 138553498501216) (lf 9445746397716005191888) (lf 9445746397716005191888)))) (node (node (node (lf 1695919) (lf 16712081641) (lf 1695919) (lf 1695919)) (node (lf 12349530262) (lf 17114816731) (lf 12349530262) (lf 12349530262)) (node (lf 114912455614661) (lf 3539285) (lf 114912455614661) (lf 114912455614661)) (node (lf 122610245066955) (lf 15033876576) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 101715094462613) (lf 139104396091597) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548349) (lf 9445872513900345000124) (lf 1548349) (lf 1548349)) (node (lf 14832738501) (lf 3416479) (lf 14832738501) (lf 14832738501)) (node (lf 123709890978005) (lf 14631305306) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 14832345243) (lf 8855513644349823500462) (lf 14832345243) (lf 14832345243)) (node (lf 140200686117047) (lf 141304358772929) (lf 140200686117047) (lf 140200686117047)) (node (lf 8855446076609906966672) (lf 16107044871) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1826911) (lf 17047388244) (lf 1826911) (lf 1826911))) (node (node (lf 88521357631641) (lf 2040053) (lf 88521357631641) (lf 88521357631641)) (node (lf 9445602264933595480224) (lf 3326221) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9003002018649834291348) (lf 1572904) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445746396616225063072) (lf 16913318012) (lf 9445746396616225063072) (lf 9445746396616225063072))))) (node (node (node (node (lf 73735) (lf 15973810407) (lf 17047617648) (lf 73735)) (node (lf 8265006124671624741008) (lf 136904835801273) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11953832472922519257092) (lf 3522869) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136903762026697) (lf 1490996) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 1450129) (lf 137454793089226) (lf 1450129) (lf 1450129)) (node (lf 136902151184567) (lf 2072701) (lf 136902151184567) (lf 136902151184567)) (node (lf 129207314784459) (lf 3391835) (lf 129207314784459) (lf 129207314784459)) (node (lf 9224371956933029675162) (lf 2080950) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 7969822190145161560200) (lf 140203907735783) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 139101174472891) (lf 1153061709118554334) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040730831) (lf 2080773) (lf 16040730831) (lf 16040730831)) (node (lf 139103053766869) (lf 2031808) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 14832345237) (lf 132507192107217) (lf 14832345237) (lf 14832345237)) (node (lf 140200551866551) (lf 141303956250849) (lf 140200551866551) (lf 140200551866551)) (node (lf 186923151433748) (lf 1573009) (lf 186923151433748) (lf 186923151433748)) (node (lf 140202833862863) (lf 16644784218) (lf 140202833862863) (lf 140202833862863)))) (node (node (node (lf 10201727113) (lf 62129453998121) (lf 10201727113) (lf 10201727113)) (node (lf 105564995960976) (lf 1121530463204868280) (lf 105564995960976) (lf 105564995960976)) (node (lf 116561924391109) (lf 3342661) (lf 116561924391109) (lf 116561924391109)) (node (lf 136904298930329) (lf 1884212) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 46732801155093) (lf 68727060930605) (lf 46732801155093) (lf 46732801155093)) (node (lf 136352328261784) (lf 1711436585126035516) (lf 136352328261784) (lf 136352328261784)) (node (lf 5436448837) (lf 3457393) (lf 5436448837) (lf 5436448837)) (node (lf 1810525) (lf 123157785346106) (lf 1810525) (lf 1810525))) (node (node (lf 120409073885339) (lf 140203907735727) (lf 120409073885339) (lf 120409073885339)) (node (lf 138551351550138) (lf 1148555359906676926) (lf 138551351550138) (lf 138551351550138)) (node (lf 14966972615) (lf 12482723847) (lf 14966972615) (lf 14966972615)) (node (lf 123709890928845) (lf 16644636744) (lf 123709890928845) (lf 123709890928845))) (node (node (lf 12819112095) (lf 9445818464106941382832) (lf 12819112095) (lf 12819112095)) (node (lf 140200551833759) (lf 9482761497348356702400) (lf 140200551833759) (lf 140200551833759)) (node (lf 121510330785941) (lf 12215058456) (lf 121510330785941) (lf 121510330785941)) (node (lf 1008928926708908190) (lf 128657893703776) (lf 1008928926708908190) (lf 1008928926708908190)))) (node (node (node (lf 13691486352) (lf 136905372803303) (lf 13691486352) (lf 13691486352)) (node (lf 104465954168982) (lf 16980599003) (lf 104465954168982) (lf 104465954168982)) (node (lf 1646665) (lf 3375445) (lf 1646665) (lf 1646665)) (node (lf 1558297154291458074) (lf 1573046) (lf 1558297154291458074) (lf 1558297154291458074))) (node (node (lf 10604445847) (lf 139104127639757) (lf 10604445847) (lf 10604445847)) (node (lf 1126004373065261210) (lf 141304224522429) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 15906480331) (lf 3219847) (lf 15906480331) (lf 15906480331)) (node (lf 68725987057749) (lf 17047175226) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 119859250970779) (lf 140203773485231) (lf 119859250970779) (lf 119859250970779)) (node (lf 140200686117051) (lf 141304358969569) (lf 140200686117051) (lf 140200686117051)) (node (lf 101553901283135817486237712) (lf 14630469639) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139103322218653) (lf 15436775508) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 12819095703) (lf 2056403) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171377) (lf 3449251) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003002018649834406036) (lf 16644243480) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8302034753247350751392) (lf 17047486560) (lf 8302034753247350751392) (lf 8302034753247350751392)))) (node (node (node (lf 113261375897744) (lf 16712016073) (lf 113261375897744) (lf 113261375897744)) (node (lf 12752183446) (lf 17114816699) (lf 12752183446) (lf 12752183446)) (node (lf 119311039013061) (lf 3359063) (lf 119311039013061) (lf 119311039013061)) (node (lf 122610245066907) (lf 1884342) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 119307817394327) (lf 16980484301) (lf 119307817394327) (lf 119307817394327)) (node (lf 68723570860085) (lf 9445872513899808129212) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906611405) (lf 3441021) (lf 15906611405) (lf 15906611405)) (node (lf 123709890977997) (lf 15033958496) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 10805813397) (lf 9372026984762365821102) (lf 10805813397) (lf 10805813397)) (node (lf 140200686117039) (lf 141304224751857) (lf 140200686117039) (lf 140200686117039)) (node (lf 14698586323) (lf 2031623) (lf 14698586323) (lf 14698586323)) (node (lf 6510338139) (lf 123159932829786) (lf 6510338139) (lf 6510338139))) (node (node (lf 106113677910173) (lf 16712114389) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933327044768) (lf 3375385) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 188022797156374) (lf 15033172008) (lf 188022797156374) (lf 188022797156374)) (node (lf 15906709701) (lf 2080998) (lf 15906709701) (lf 15906709701))))))
set_option maxRecDepth 524288 in
private def p2305605 : Prog := (q (q (ReplayFast.packedGroup 6 0x9261b2841084330864124843c838b0d940e2412786ca076412040b186ca0a6406480b1002e105409381a8813b0d9404e8209097e081a0e7c365039d019e1b2810d0856080c03384388993052409444c784b60b3a207c273009e02e21efc3650829003e1b2800e813701e403d809a87ab0d94093840e826b04d40954337866e0f540da83de82af0d940ab44c584aa0b1a261c25705911306045825c897f01dc20e446786ca03bc23344bd866e0aa2237c27d08dd093e14f824e897709441064369850a0da2189c27d062512e621e801f86ca007a25bc3a504f60e8a17bc0a90861031e06382f6896b0a0415c416182c209e2238c471096908be05f822e896b02fc15544b384260a3a185c2d9061512c613d82b8895f035c1644311848e0c42256c29f04f112ae01b809e808700b402142c381ba0b2a15fc2c304e60afa254c1130419117e116845e894f0a8c11340f9827e03e2252c299057a0ae4064823c8947038416544a185a60a4c24fc25b01be0b2215dc15f0576112a08ac099013a01dc01b40b7824a0454091405d80d2017405b449d80be03f224dc18d0629126615182530449125e039803680ab01cc02a4283850609e224ac2730595124e0da82ac892306d40b342f785320af2117c2f705550306060822e891f014405d448d805e024a245c1e3059511d60ef8452860b0b9415e408580da021215dc14b0355091603a80f083fb08d400b4115828604520e8c2bb057203e60348016810309fc0be407183a209fc15c82bd0102005c09d81f503fa03e4038802481030184032808083f30a7c07380b2812702fc0da8093060a059a0eac2e908e906f60328032828b0914103412186ca075201dc02f0075020613d82e103a205f40fe81f9028a04e41448121010105de0af81bd02ed075e0eb82bc891308541034487814e0262117c22f0555121617183ca889b028c22642f785ee024a218c1910861120e0d98458886309f421842f183220bc2240c21b040d11fe13f8187043e04340928203024604ec23ec143011d11ee150815f04fe09e2052c0a5013111e614a84788233002c003811906a5016602c803288f30a0411982c0886f0a1421b42118422081a23bc33b08b10cde0db833688eb09f410e8428867b0cf419f442b850a10aa239c45908e30cfc084842088db0a5c236446f832210b2220c2970881032e14b81cd019511b620a82bc88d7064418a4445843a0a2a0e3c27b052e071c15e82b902be1114119823f002e016c03281ab02f6052c1364469848a0812212c28108490256017809505e5111e10983c08053112401443e381560f2a1a2c02f0362059a048c0a101210cf60848090866b0544089432784260812192c21705150c2e13f818b061504660aa8118862b086c144430b81560a32000c00500020c2a184c1df07150c0e1fb81df07d507261f981b307cd05e61f781b307c505ce00c81f0804701e401b401180460042033c17900ce05ca0e2c1c50392005a17ec27f030e0bc610d828e82bb0b9418a40138612004a0adc33d064d05661a2832480270bf4009415785460bc2088c2150221041e0528468800b001408340218042055a08dc2e3023500a60148158811f00a40ae40818052056a013c027011d00960128080810f00940434083804a020a042c025010909b6099812a837701a4068414784da051c138411b853209ec2354109866a0c0a080c1190236040408440c38376030c15643d3845a0aaa19bc1b307a50c561408446861b0c5419b830c88d7031c15d42f1817602cc02d82f0888b057c0e382bd0896068c02d8417002d0446088820883ab075422240cd802a0332234c0db006a026a127c24f01d20b22233c0ed003d119609581a888c70b3c16380d705dd1186168833088bf0aa4219816486330cd418c445d831a044a22dc113041110fe16c828c8337066c05a436d8426081a198c293058d0cbe198832e86d3085421b436586d20d941b6436784260a2a1b2c36506cd0cb6169843e86570cb4195436586ca0b64013802501ba029c07f4459817e0ab222bc33b06511156119822688a705540f94451852e070415e42b1836e059c21982b0889f0a7c164426382aa098a179c02f02cd00061798000889b00bc049444b82be069a224c13b0272080a125c24b040d111e00b841983aa1062222c1d7002d110e220823f082a005c065c0cb0579110620a82b8887f037414982ca887b0444102443b8196005a188c219040d0c06198831085eb0bd41808420863f0d1418f416982be09e2001c005000605a221cc13f002d08ee11d8016886f0434101423d847a005a21ac247040d0bde17b830288670bdc18c4431843e0a3a0edc0e703b509be0a8826e885f0964163442d843e0a220e9c33d0601073e0e781d3002d10ae086817283b70a7c05a41d983b2076c00b4169836e05a219dc33d06750c6e1758288860f029c06e809a85f70bec1834095812a0c1618d832d060910a6053828a8417091c1054427814e0a32189c21305110be617c8312884b08cc14a82ba8847061c1444421817e024220bc135082d10760a8841c883f096c0a8801e883b022c00f441b85aa0b1a20cc23f0571105e09b82b8882b072c0e680168823032411b42f1844a1044114400185e20002209c23f002d104609b8016881f013c00b4237846e005a17bc2f7067d) (q (ReplayFast.packedGroup 6 0x127a06fc2470835035614e81eb085d034613f821f0845032616c829d03da128a059c253045101be152805100de03ac247406f807e084c028806f03d600fc04bc01f04b6081a045c0e9088101be02882a5007e022c109806e811703a4263406f807e066c00f4061885e0d92028c051002a0a9401f8249033e137400f80bb0346022c10d84a880b702241034051802a053c01f4015807e084c01f819b0029009617283dc802b0054152803f004a085c173805b0496007c028813504ea017202dc2e7042e11a4064827500b5009600a803f049209d401282eb04260176104805b88ba0a22012c03f0426016c152803f004a081c06380b2804b092413a803f00b608240898015031a00940e0820301a204740df806103ed016e01f8213007e005402d8207007e037c0d1806f04ea116c0e1818d094e080c0cc81f7023a082202dc0c90029009613d8024802b00fc04b82170336016c04b805d007e085c0d180d500a2051415280b90376119400a80d0828b025c01f82170289038e05582f0812f00fc0ab8096816305340a4820c812f00fc109805b016200fc0d180d5012e00fc0d180d501c60bb401f82750516138c22d41a38412104410340b1807e084c02d827b007e02c410380c78116097a058c2a501620f7c16080b9009e08da02dc05b007e085c0cd803f042e0a9412584d080bb09ec0e6405b807e055c063803f00b601741528205027e09f41098203027a068a102c03f00b6081411a84de818f031c15bc03f02af084c0cd40c7807e09240ab805b018e09d4152821308b604cc20e804f0166005c05e810b040608ac1ee83f7072610341bc802f0561055e01f80df81be055a124c2a509d1031e13d82e3018d081606f8499003d055e0ab8253003d016e01f8213033609f401f821300b60bb414581f508de02b410984ab040e006406f825e80b700fc109819b00b507ee0a681490409066e10381510411016e01f821304fa07d40cd821304fa0f7c1528133009e104c101805b0581066e1528249046607ec15b819b044d07ee11984790406016e085805a83eb00fc109845a82670694232813309cd070615c80d083470314059413b892e02ea011c023013d03ee1018137002d03260df81a2804b0a9417081c108a203ec06380c900b604ec20b81fb03ea135c0c780248843035c165413f827e090202ec27b05c6017211ec27104d6022401341cd85be03ec21d81cd0479092612480fa80bb0174063441d815610c2069c0d3090d0ae600a8240834f0bdc1ba40ff81ce055a07dc2a50571037e02884ea812f0a9402881a7037602e201fc3fb09c200fc0f183fe810709f40c6842c807f13841ff83c1053a07ac0f682d9003e037c1648089073e09f40538427012e03ec07f8061007e020a20cc0a709950dfe06f84c2864f11341bf42e585e60de2047c13b011d046e050842080e30b84038405d80ba046a0aec28105ca057420c841c85df094414d82d7058e078c0f382c900f60c9c00f822905de04dc26442cf854602e2127c29f08c501c60c1807083a30a040e841c383ca070a0d4c29f049d06160c281a883d307a4167415d85020572093c13f024d072e14b81ca883f0a5c20f44eb854602ea259c27d096510e6140843889d309f413c44e7826e080a272c2d9051510ce22c843305e5138e23780ac84170bac0c780ab0521014e105805289c30fec1ff829d073e103c1e044cd81460dba070c2d905960384163440f85b20b0a070c25704aa03820e5c23f039612d2078c01b01e10f561cc838705e60dba12ec01b00320972167c2dd0945070e0fe8223038601340d24169853a0a140b4413982720b3a15ec2cb01160f52070c0e1003d06b614084cd078d04d60d381350359093e073824e849308dc0e682970492103c15e41a9806205da029c0530351137e06282a10165137603d80ba89a3123c00f444b838a112a0dfc1bf09a110ae13d82e30855107e13d841e89b7054c12f44d984f60b020d1c2a50345053e0a781530419135e02881e503491356039803682e700740b942b987be0ae2245c29d05ae122a269c2ad097f12fc1d443338552134c1e1403d813200f404f42f985f20cca039c07900e6069224ec0650939134e11683c4883f0b8c20f44d18386005a267c08b058d133614e82d3083d12fe05f838885070edc2068403080e0a0c1c940f1803a03c21b2c0e901d6007a177c08b0449082e03d8075034b069413b81a882730374177410f823e04e4087407780ee0d920ebc2170415057617281d702b912ee22184ba87ab03bc00f4283817e0f4a072c2930505024e01783a901260f22071c0e301ca007a06dc0db01b2007a166c24705b60b320a1c14302250bbe17782c6856b039c14f82ce80cf0a14033405d827e0ad402e8016849f093c25f82c88347069c1ea81a281db03b404c4335840e0cd410444cb81ba026225fc24d003d129603d81e701be007a236c20d0887081c10a81128883096c164443d83d2007a062c0c5002d016e064801680ab02cc05d805b00a90d9603980ba81f30d9407c443b86ca1292209c365082507f61b281fc83a30d940e8407186ca01c221cc36508d9071e1b281c688570d9422041d986ca076211dc365047508f61b2823c883f0d94221415d86ca057220ec365087510561b2841e88230d9420e401786ca005a11bc365046d) (ReplayFast.packedGroup 6 0x16002830d0041011e168829305910116013819e808711d4014c1b30791004600883fe80370a6c07040118022005414d827d02c100461cf827d03fa08cc115804f0022062c021801b050e045200dc02904fa00540fe8235046608c4115814701ee006c1fe404384aa119c022814700860ff2022c2870131004614d827d04f200a4119827d073e012c00a81fd045600440ff816d02e20a3c05483fd008603fc067806d013e03bc095401184fa0e7c025804f002200a40fe8047006202a40224047873e013c100804680970b64213404384ae0954233801f009612fc07b80428097012c2754047846200a414d827d002a07f411a82330456051c14480f707fa006c12b8255058a007c04f8077097e010e1c7833d0555006e14d82290252006c0a58087056a033c02b8043035e01ac016804703660e3411783ae808f0e2c11783ac8087011c194833b0085011e1e4838908e60eb41d781df008d013e17b821f030e043400780b680870f2425f82ae80530a6c09e83c0803b04141fb4015805211ec0398233081a08ac0398015003a010a026c1b705e5010e1db83dd06f20e141c980a3005e08ba00ec03f046608c4026801d00e600a413e803588d6038c176401d80e6102c01f8233009a00540fe822b042600740cd81a3003e016c046401d802201cc03e840d076e0e4c1d380bf015200d4021801c809b00a4027827d054207f4026803f042609e40d0819b00c5013e0df804f007e02cc0d2822306d902ce15081e503c20674031c0b3003d013e0df82a10356088c1b6803e802b07f4027802900de09f400a818500c606f4167402980e6102a00ac01503fa013c15081c5057600a405d401583fa013c16782a100e6112c00a8235018a0f1a066c1df080e01cc1f2405187f2101c02880cb842611bc19a40b18322086c148405d84fa0d9a029c40707f2101413e840504360e840a383c480a30b641e2401d87ba0fdc158840c802f0f7c087801700ba03340548027007e01cc028829704f6026406a80b1003a053c17180cb00a5035608980c70419033603983a680bb00fc039827b07c60bc200bc41f021e01cc028829700ba104c00b80cd09b1017601f8213033601cc06a803f04260a5c13d84d500ba04cc02681a3013e0e9a02ec027007e0174039817309b60db202ec03f042609ec170805c81ab043c01f807300a20a5c09084d9085604c406680d48263084c01f4121807e04dc10980d4821f071c17180730795018603082ca81ef0dc404bc38901460df2049c3bb06e20e2404983bc80e3009c13d818300e20a3203dc2c900f60cc2013c239043a0b7c13d8203012e009c1444097826212d2013c09704f6087411c82df05260a2c01380a7074d025e04b827b043a08e410182df0306048415f828b01ee043c11e40978472087413d82df04e2080c14480970306043a0e0c29f05b212ba083c2d305260cb4083819983320b220bec30900e60e4a034c17d00d106ee1098334805301ec0444027812e00a401341b183ce10f20d6c29302b9067e14982d105960b2412e819982a60222034c295046610942588069002d05f614a841708a9050e089814304dd05de22b847482a30b8c140815102eb084c1ff415188520e9a079c209040e054412f401d80360074079406d892e00dc036806a811b007c129808c82d305d413a817c828f0b64214414585ba127a09fc3cb00e60ef209ec1e905ae0dfc00f81e7098904e61758290826b08cc14a84b5040604c609e81d081e303c41648153059504ae02b808700d502560d88094816b09dc06b80b4823f02b4147410587ba06dc2064085801e0492040c29f0841018e0c18176808f0ebc1d58453076501160c58047008a0204031808481f70cdc1f483f503620f6a06ac1fb0255032603c808983de01cc0f84029812e080c00e8089005209aa04bc203028e09c4014c11f005101ce04b829d01f601cc0f182d7058e00fc06a82bd0209025e14e80fb00e6078c16b803f01aa025c064801e820b01cc07d848b053a078c16b8169007e025c037824501aa0bbc109827d037e04ca07dc10501f6035401f41058262007c039829d03d20f1a07dc07305ba0f1a074c1e9003d025e12d82c680e704e401f807300eb09441b6407382d204e401f807504fa084c14e809701be03ec09a81450332103c07480ef013e01cc0d7813f078a080c08283bb0792117c1e14199827200fc09a814501d203241cb40e9842612e420a80e8828b04e415b81f5027101d609c803f012e0a741688461059610bc128814500ea09ec1098439039604cc07c81d0828b04e401f8097053a0b44217814482af0ff422c838e828b04d400f413982d204d404b829d035a0f1c1f983d9081206dc0a2803f076a055c1d1813904b2007c1c88433020e0dda0a2c3fb053a025c1e38157035a093c12c829d01ae05120abc24705b60b1a0a4c247042105162688135803a00fc12d846c82630fec12d820d003a110a04bc1eb03da025c00f40e98426082204bc09701d200fc12b836c81d30fec04b825703d612ea04bc29d0262025c01f82d9093d025e1fd813109420a7407481ed03d6077409a8401080a0fcc204822d036e0aa41a1832b08a6025c1e7413582d20f62098c3c7007e096c1b64097842a025a097c131025e07ca08ec065002d03ee0fd826d04060ae407d40e985b6))) (q (q (ReplayFast.packedGroup 6 0xcac002800d05aa01440178003001206dc22980ef01ba02241dc4025808e001200dc0750665001601781b7001a000c0b1801b000a01cc0228493017a07e4269400586860cac0b1800d0006006c0398045005e0a9c1098005008610d41e2400582c60034001801b005e06dc1a1832b001201cc022833902b206540f98141067e0c640b28103025a001413080248037037405382d9009601e40c9821b09c9000e0068083001201cc022802f036e058c0018001017a006c0c980390102114c194815b032e01241c781db017e018a00dc00d04fa087c0a383c08007003413e808300e601140b180030326045c10f80530102051c00d838f012e123403140038152014416a8444800306dc249833f06720d0c18c81590656000c0b38165032a065c09784530056040c0004083801a012c1e04081834e0f32012c009001a01cc022802f036e0f142298389068a00941b8404b81ba029c16c804b00f31254139809b0331006e16a801a808f02a404c402f805e0efc023800c805f0e341b9802f077e0034039804509220c7417d807900c6034c1ce4079817e0c9a023c0ab05b201741f6403f808e004c01f806104f60b84061403f80c20f2a009c40d074a09f400981470791006e0308079007d004e10f81bb07f9002600481dd00260c0c16c801b0106022a00dc00900260c0c16c80b303ba020403180bf003602dc05d83d3067e0424048800905b20174045401b83ba002400d800c817703341f8408b81160fb205bc3ef0117077c0068073008900fe14f82cb058e03ac126803e81070b3404180de8113086c25c408384e6085c0eb8311010603d40a1407d8406049403e8449048101f61018125024608d423e4045808a0ef203dc0c9013d01e607381a900f2027a022c3e103760fac13e821f028e0e6a013c061008a0b44013803f098201ea011c2d301ba0b0c0838022807f022400f84cf059500ee0ec8168802b10dc0e7803f024d002e07c817a800f00cc0bd4001800e0002004c08b077d001e1af8007063e0024005836300e60d5c05d817e800f0d6c00a83530436001c00482ff06a202dc0c6807d04160d2c1a6808d06aa0d24266803a816f0d4418b835b002a0d4c1ac836300e60b641ab834d00d60d541a28349016302ac058401586c6005408b8009001601cc030835706b202ec0bf832306020464107834a802b0d6c004800b06ba009c1b0836300e60d5c05d817f06420d4405b834d002a0d3a05dc1df001a01841ac40b382fa0e32041c2e906490136035848104ca0da201fc48104a202ea01ac281026a0b440064029801a102a00ec29b05ba094405982c8802b004c00e8015073500760068061002a11dc0d9839c802b003400a833b017e0a9c030801d00520ab407d818b01ee0bd2014c33b01ba0b6403082ad07a605e400d829b05920c1c12a80c8803b018413e81d30676007410e82d502360a2a00ec3f109060f9200ac27d03a6005408d828e802b005419d80bf054e084c006803f055a018401483be802b074c13e800d023610fa009c07300190046175849a801b033c060821f04fa0034008848502690046060821f04fa033c00680110406042c00980bb070a103400e8393002a0de4051847300c601bc1518082802b10741e5401180260304067800d01760f7413e83f7045600441198015006a10341bc84bd067e0c6402683928177087c05d8233086d033e1d381d5079502b6056805c818705d42144013802603060dd83fe81070894113814d0251011e03083a6804b0bdc1dc400d81aa00341ff8213022e0cd2006c00d07a2004e1e582eb010500362018407081a08b40068341065e011c01283d10026083c1c240258726003419f8319017600741e5841d004902ee06880bb083a0bb2009c40704c60fda006c0cf07ba00340c183cb05d60c4c1ff400d819e0f7406b80e101760f441bc8403080e103411683f706d60d1c02383930182030c15481b900260c3c1c28155041e003413182f90201038606783e307ba062c25983fe81af0ffc1ee821307960b8c0358334819f033c20680d582a20f2a067c403080e08b41538163055206d41f5806f050502ee007847e809f02a40274047848602ec023820681770ffc023824307820e7c16c80dd028e09cc16440a585c602b2023c213073e05d40528243008e037422340a584260292014c029077902961ff80730782087c05283cd07fa090c1ff83e100c207041f68063036605dc0ab40a58742101c20c83c481270374052408b83be04fa030c06104fa022c02582d706260e7a045c2d700c20c4c1e04061812601841cf80dd078101860c7808b00c20e7c14f813b013d022e0c1818f00e6018c0458093019e0e3c05d8374819f0e3c1f083d7091a0dd2049c18d05ae024c02e40c5899a0e1a049c2870669022e04583fd052605741e0408b8306063c0458293074a0264039809281170b5c04540bb81460e02049c0a1014e024a045c44103620b2a030c2d7053e018404581b0816f0b6c12380d7089d027604e809881671294163402185ba0514010406384fa018a047c0a905e1018e1d8806304360e5404783b680c70ec41098062811f051c1d4408d814e04e2038c2e100e1021e03581ba80fb09fc0c1831a80db0b44189406b84fe061c18a4063866a0ec202bc08f086d013e13f818b051d00860d8842f01d1) (ReplayFast.packedGroup 5 0x1600083fa8007039c04f80e7053e01cc02a40018052004420c80070796002400980030796002400982d100020052001c27d001e00061e080070776000c1e5800100260b4406540038006001c00281930002004c03683ca800709f4003821b0006002c1dd8001002600d400b4003800e0eec047838901ee000c00c4007800e0f0200dc0730015003e168800e803300141df400f80d2003c14982d10035005606580ac801f004406983c1001e001e00381ba801f09f400780130002034c1dd400f853201bc0b0400d80c60ed2005c04507cd001e10a800d00ce061c1d18025042a10dc003823b001a019c0c48187050a043412580af0422086400f80db00fe0994134849d001603f2003c215001a019c0c48187050a043421b8007047e08cc20981d902f6047402f80e5001e009413c80f3015e0acc02d80d901f9003e10a800d0046019a003c215001a019c0c48285021a10dc00781270572001a007c215001a10dc1428207044209e2006c10d042a00340078019004e05a400a83a2804f003c011c18707450066007804d0745003e007804d0622102a007c0250142003410a811102be09dc21b8027001e00ac0c38181015e036c04f803700ee00640168233004603ca016c40903920e4423983b480570a140868215007605a40e7807c804f00340868215091210dc027818902d2049c128840a801b08542448111086e05ac013800d005600c401e81fd08ce031a015c215086e0a14086848902d6009c006802502de00b40888277001e00cc02c812500ca02e402b802b00e20c14057402b814208ac15c8251081602340098063045e0e22013c10d0476099c0188084801b05ac0868215086e009c006802f0745009e0b58215050a0434013807d001e010421883a2804f00141d14025842a027200dc0f1004d00461cf8025003600ac00881ba80370e5c1d380730736006c1b7839d06f600e41cc8387018a025201cc2d9010d00be17e80a500d500ae109801b007e00041cc8183023e009613f84b700020e6200dc01b072e0c2c1d3401b873200041d2801b05a20e9a00dc01b00ba0e7a00dc0ab072d00362098031007500261dd800180020016030800c800702541b8400180060e7c002827d001a0004004800300e6011401781b7070e006c18b831902b20cfc0cb849308b2012405e8063016a12b200dc163036e0f52002c003072d000600681bb00020b64058400184fa00340b1800100e60582000c009005e00340dd821b086a01440398045053e12fc000400380060014054800d00360964233809880370014054800300ba003401280dd0006001405480ed005e06dc16a801b0686)) (q (ReplayFast.packedGroup 2 0x5e014801b0016005c0d9800908e60032003c0070011004e01481490009002e0058029002a06b40088015065a0a4c16980dd0592054c03d40078146001a007c013045a003a000c0010705005e00083f2802b00041e3401380021002008c0010745003e000840480170004204400980020e42003c00106ed) (ReplayFast.packedGroup 1 0x150006004401480010126001a001c02900260014001800b00420a7c006801d001e002c23880088007005c01480030021))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305605 : (runProg 5 (evenMask 217) (s2305605,get4 s2305605 0) p2305605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h58 h59 h61 h64 h81 h82 h107 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u83 := (R u82 (R u81 (R u65 Z821 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z824 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z826 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z828 65) 81) 82)
  have u18 := (R u82 Z845 82)
  have u84 := (R u114 (R u82 (R u81 Z875 81) 82) 114)
  have u86 := (R u114 (R u82 (R u81 Z878 81) 82) 114)
  have u90 := (R u114 (R u82 (R u81 Z880 81) 82) 114)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u59 (R u57 (R u43 Z3002 43) 57) 59)
  have u63 := (R u59 (R u57 (R u43 Z3011 43) 57) 59)
  have u51 := (R u59 (R u57 (R u43 Z3013 43) 57) 59)
  have u27 := (R u59 (R u57 (R u43 Z3015 43) 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305605 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R u114 (R u82 Z2580 82) 114),(R Z4159 u60 60),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z786,(R u121 (R u114 Z2977 114) 121),Z786,Z786⟩,⟨(R u1 Z1644 1),Z3564,(R u1 Z1644 1),(R u1 Z1644 1)⟩,⟨Z2260,(R (R Z4042 u51 51) u84 84),Z2260,Z2260⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2728,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1375,(R u121 Z3148 121),Z1375,Z1375⟩,⟨Z1837,Z3718,Z1837,Z1837⟩,⟨Z2320,(R Z4073 u27 27),Z2320,Z2320⟩⟩,⟨⟨Z567,(R Z2803 u86 86),Z567,Z567⟩,⟨Z1499,Z3209,Z1499,Z1499⟩,⟨(R u7 Z1962 7),Z3877,(R u7 Z1962 7),(R u7 Z1962 7)⟩,⟨Z2358,(R (R Z4096 u32 32) u51 51),Z2358,Z2358⟩⟩,⟨⟨(R u70 Z673 70),Z2859,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1570,Z3302,Z1570,Z1570⟩,⟨(R (R (R Z2112 u73 73) u97 97) u107 107),Z3975,(R (R (R Z2112 u73 73) u97 97) u107 107),(R (R (R Z2112 u73 73) u97 97) u107 107)⟩,⟨Z2410,(R Z4134 u51 51),Z2410,Z2410⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z2644 u83 83) u113 113) u123 123),(R Z4165 u60 60),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1146 71),(R Z3099 u123 123),(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨(R Z1718 u50 50),Z3613,(R Z1718 u50 50),(R Z1718 u50 50)⟩,⟨Z2264,(R (R Z4050 u32 32) u90 90),Z2264,Z2264⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z2752 u85 85) u113 113),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1411,(R (R (R Z3179 u58 58) u61 61) u64 64),Z1411,Z1411⟩,⟨(R (R Z1900 u69 69) u97 97),Z3759,(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩,⟨Z2326,(R Z4077 u32 32),Z2326,Z2326⟩⟩,⟨⟨Z580,Z2838,Z580,Z580⟩,⟨Z1517,(R Z3259 u123 123),Z1517,Z1517⟩,⟨(R u71 Z1997 71),Z3943,(R u71 Z1997 71),(R u71 Z1997 71)⟩,⟨Z2362,(R Z4100 u32 32),Z2362,Z2362⟩⟩,⟨⟨(R u70 Z679 70),Z2889,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1575,Z3308,Z1575,Z1575⟩,⟨(R (R Z2143 u44 44) u58 58),(R Z4010 u60 60),(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩,⟨Z2418,Z4138,Z2418,Z2418⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R u114 Z2674 114),(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),(R Z3103 u123 123),(R (R (R Z1291 u18 18) u25 25) u58 58),(R (R (R Z1291 u18 18) u25 25) u58 58)⟩,⟨Z1778,Z3656,Z1778,Z1778⟩,⟨Z2269,(R (R Z4060 u60 60) u90 90),Z2269,Z2269⟩⟩,⟨⟨Z460,(R u114 Z2780 114),Z460,Z460⟩,⟨Z1457,(R (R Z3183 u58 58) u61 61),Z1457,Z1457⟩,⟨(R u6 Z1923 6),Z3830,(R u6 Z1923 6),(R u6 Z1923 6)⟩,⟨Z2330,(R Z4084 u51 51),Z2330,Z2330⟩⟩,⟨⟨Z622,Z2843,Z622,Z622⟩,⟨(R (R Z1533 u86 86) u90 90),Z3291,(R (R Z1533 u86 86) u90 90),(R (R Z1533 u86 86) u90 90)⟩,⟨(R u71 Z2003 71),(R Z3953 u32 32),(R u71 Z2003 71),(R u71 Z2003 71)⟩,⟨Z2367,(R Z4112 u63 63),Z2367,Z2367⟩⟩,⟨⟨(R u71 Z721 71),Z2911,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1581,Z3317,Z1581,Z1581⟩,⟨Z2152,(R Z4019 u32 32),Z2152,Z2152⟩,⟨(R Z2433 u107 107),Z4143,(R Z2433 u107 107),(R Z2433 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2679,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R (R Z1370 u83 83) u89 89) u123 123),(R u121 Z3138 121),(R (R (R Z1370 u83 83) u89 89) u123 123),(R (R (R Z1370 u83 83) u89 89) u123 123)⟩,⟨(R Z1824 u44 44),Z3710,(R Z1824 u44 44),(R Z1824 u44 44)⟩,⟨Z2307,(R Z4066 u27 27),Z2307,Z2307⟩⟩,⟨⟨Z527,(R u114 Z2790 114),Z527,Z527⟩,⟨(R (R Z1479 u85 85) u89 89),Z3205,(R (R Z1479 u85 85) u89 89),(R (R Z1479 u85 85) u89 89)⟩,⟨(R u70 Z1944 70),Z3873,(R u70 Z1944 70),(R u70 Z1944 70)⟩,⟨Z2343,(R Z4090 u32 32),Z2343,Z2343⟩⟩,⟨⟨(R u70 Z664 70),Z2849,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1565,Z3297,Z1565,Z1565⟩,⟨Z2059,Z3963,Z2059,Z2059⟩,⟨Z2372,(R Z4120 u60 60),Z2372,Z2372⟩⟩,⟨⟨(R u71 Z730 71),(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u123 123),(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1625,Z3337,Z1625,Z1625⟩,⟨Z2167,(R Z4031 u63 63),Z2167,Z2167⟩,⟨Z2484,(R Z4154 u51 51),Z2484,Z2484⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u114 (R Z2588 u113 113) 114),(R Z4161 u63 63),(R u6 (R u1 Z40 1) 6)⟩,⟨Z787,(R u121 Z2978 121),Z787,Z787⟩,⟨(R u1 Z1647 1),Z3566,(R u1 Z1647 1),(R u1 Z1647 1)⟩,⟨Z2261,(R (R Z4045 u60 60) u84 84),Z2261,Z2261⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2729,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1389,(R u121 Z3149 121),Z1389,Z1389⟩,⟨Z1849,Z3721,Z1849,Z1849⟩,⟨Z2323,(R (R Z4074 u27 27) u60 60),Z2323,Z2323⟩⟩,⟨⟨Z574,Z2806,Z574,Z574⟩,⟨Z1500,Z3210,Z1500,Z1500⟩,⟨(R u71 Z1991 71),Z3878,(R u71 Z1991 71),(R u71 Z1991 71)⟩,⟨Z2359,(R Z4097 u32 32),Z2359,Z2359⟩⟩,⟨⟨(R u70 Z674 70),(R Z2880 u64 64),(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1571,Z3303,Z1571,Z1571⟩,⟨Z2117,(R Z3977 u63 63),Z2117,Z2117⟩,⟨Z2411,Z4135,Z2411,Z2411⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2645 u83 83) u123 123),(R (R Z4166 u60 60) u63 63),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1156 71),(R Z3100 u123 123),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R u114 Z1731 114),Z3632,(R u114 Z1731 114),(R u114 Z1731 114)⟩,⟨Z2265,(R Z4054 u90 90),Z2265,Z2265⟩⟩,⟨⟨(R u1 Z373 1),Z2753,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1420,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1420,Z1420⟩,⟨(R (R Z1901 u69 69) u97 97),Z3762,(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩,⟨Z2327,Z4078,Z2327,Z2327⟩⟩,⟨⟨Z609,Z2839,Z609,Z609⟩,⟨Z1523,(R Z3260 u123 123),Z1523,Z1523⟩,⟨(R u71 Z1999 71),(R Z3945 u84 84),(R u71 Z1999 71),(R u71 Z1999 71)⟩,⟨Z2363,(R (R Z4101 u32 32) u63 63),Z2363,Z2363⟩⟩,⟨⟨Z682,Z2906,Z682,Z682⟩,⟨Z1576,Z3309,Z1576,Z1576⟩,⟨Z2147,(R Z4013 u63 63),Z2147,Z2147⟩,⟨Z2422,(R Z4139 u63 63),Z2422,Z2422⟩⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u114 Z2675 114),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z1292 u25 25) u58 58),(R u121 Z3132 121),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,⟨(R (R (R Z1794 u67 67) u97 97) u107 107),Z3658,(R (R (R Z1794 u67 67) u97 97) u107 107),(R (R (R Z1794 u67 67) u97 97) u107 107)⟩,⟨(R Z2271 u107 107),(R (R Z4062 u63 63) u90 90),(R Z2271 u107 107),(R Z2271 u107 107)⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),(R u114 Z2784 114),(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,⟨(R (R Z1476 u85 85) u89 89),Z3186,(R (R Z1476 u85 85) u89 89),(R (R Z1476 u85 85) u89 89)⟩,⟨(R u70 Z1938 70),Z3831,(R u70 Z1938 70),(R u70 Z1938 70)⟩,⟨Z2332,Z4086,Z2332,Z2332⟩⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z2845,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,⟨Z1561,Z3294,Z1561,Z1561⟩,⟨(R u71 Z2004 71),Z3955,(R u71 Z2004 71),(R u71 Z2004 71)⟩,⟨Z2368,Z4114,Z2368,Z2368⟩⟩,⟨⟨(R u71 Z723 71),(R u121 Z2931 121),(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1584,Z3318,Z1584,Z1584⟩,⟨Z2164,Z4024,Z2164,Z2164⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z4144 u60 60),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2681,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1371 u89 89) u123 123),(R u121 Z3142 121),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,⟨(R Z1825 u44 44),Z3713,(R Z1825 u44 44),(R Z1825 u44 44)⟩,⟨Z2311,(R Z4068 u27 27),Z2311,Z2311⟩⟩,⟨⟨(R Z551 u44 44),(R u114 Z2791 114),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R Z1480 u85 85) u89 89),Z3206,(R (R Z1480 u85 85) u89 89),(R (R Z1480 u85 85) u89 89)⟩,⟨(R u70 Z1947 70),Z3874,(R u70 Z1947 70),(R u70 Z1947 70)⟩,⟨Z2345,(R Z4091 u32 32),Z2345,Z2345⟩⟩,⟨⟨(R u70 Z667 70),Z2850,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1566,Z3299,Z1566,Z1566⟩,⟨Z2060,(R Z3967 u51 51),Z2060,Z2060⟩,⟨Z2374,Z4121,Z2374,Z2374⟩⟩,⟨⟨(R u71 Z732 71),(R u121 Z2973 121),(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1635,Z3339,Z1635,Z1635⟩,⟨Z2168,(R (R Z4033 u27 27) u84 84),Z2168,Z2168⟩,⟨Z2485,(R (R Z4155 u51 51) u60 60),Z2485,Z2485⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2641 u113 113) u123 123),(R Z4162 u60 60),(R u6 (R u1 Z42 1) 6)⟩,⟨Z789,(R u121 (R u114 Z2980 114) 121),Z789,Z789⟩,⟨Z1693,Z3569,Z1693,Z1693⟩,⟨Z2262,(R (R Z4047 u63 63) u84 84),Z2262,Z2262⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z2748 u85 85) u113 113),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1407,(R u121 Z3150 121),Z1407,Z1407⟩,⟨Z1851,Z3733,Z1851,Z1851⟩,⟨Z2324,(R Z4075 u27 27),Z2324,Z2324⟩⟩,⟨⟨Z577,Z2833,Z577,Z577⟩,⟨Z1510,Z3246,Z1510,Z1510⟩,⟨(R u71 Z1993 71),Z3881,(R u71 Z1993 71),(R u71 Z1993 71)⟩,⟨Z2360,(R Z4098 u32 32),Z2360,Z2360⟩⟩,⟨⟨(R u70 Z676 70),Z2887,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1572,Z3306,Z1572,Z1572⟩,⟨(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3986 u27 27),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58)⟩,⟨Z2412,Z4136,Z2412,Z2412⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z2646 u83 83) u113 113) u123 123),(R Z4167 u63 63),Z161⟩,⟨(R (R Z1158 u83 83) u85 85),(R Z3101 u123 123),(R (R Z1158 u83 83) u85 85),(R (R Z1158 u83 83) u85 85)⟩,⟨(R u114 Z1733 114),Z3633,(R u114 Z1733 114),(R u114 Z1733 114)⟩,⟨Z2266,(R Z4055 u90 90),Z2266,Z2266⟩⟩,⟨⟨Z421,Z2755,Z421,Z421⟩,⟨(R (R Z1422 u84 84) u90 90),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z1422 u84 84) u90 90),(R (R Z1422 u84 84) u90 90)⟩,⟨(R u6 Z1912 6),Z3763,(R u6 Z1912 6),(R u6 Z1912 6)⟩,⟨Z2328,Z4081,Z2328,Z2328⟩⟩,⟨⟨Z610,Z2840,Z610,Z610⟩,⟨(R (R Z1528 u86 86) u90 90),(R Z3262 u123 123),(R (R Z1528 u86 86) u90 90),(R (R Z1528 u86 86) u90 90)⟩,⟨(R u71 Z2000 71),(R Z3947 u90 90),(R u71 Z2000 71),(R u71 Z2000 71)⟩,⟨Z2365,(R Z4107 u51 51),Z2365,Z2365⟩⟩,⟨⟨(R u71 Z717 71),Z2907,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1578,Z3314,Z1578,Z1578⟩,⟨Z2148,(R Z4014 u63 63),Z2148,Z2148⟩,⟨Z2424,(R Z4141 u51 51),Z2424,Z2424⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u114 Z2676 114),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),(R u121 Z3136 121),(R (R (R Z1293 u18 18) u25 25) u58 58),(R (R (R Z1293 u18 18) u25 25) u58 58)⟩,⟨(R (R (R Z1798 u67 67) u97 97) u107 107),Z3690,(R (R (R Z1798 u67 67) u97 97) u107 107),(R (R (R Z1798 u67 67) u97 97) u107 107)⟩,⟨(R (R Z2297 u41 41) u61 61),(R Z4063 u27 27),(R (R Z2297 u41 41) u61 61),(R (R Z2297 u41 41) u61 61)⟩⟩,⟨⟨Z506,(R u114 Z2785 114),Z506,Z506⟩,⟨(R Z1477 u89 89),Z3192,(R Z1477 u89 89),(R Z1477 u89 89)⟩,⟨(R u70 Z1940 70),Z3861,(R u70 Z1940 70),(R u70 Z1940 70)⟩,⟨Z2335,(R Z4087 u60 60),Z2335,Z2335⟩⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z2846,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,⟨Z1563,Z3295,Z1563,Z1563⟩,⟨Z2028,Z3957,Z2028,Z2028⟩,⟨Z2369,Z4115,Z2369,Z2369⟩⟩,⟨⟨(R u71 Z726 71),(R u121 Z2933 121),(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1618,Z3331,Z1618,Z1618⟩,⟨Z2165,(R Z4026 u51 51),Z2165,Z2165⟩,⟨Z2482,Z4145,Z2482,Z2482⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u114 Z2684 114),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R (R Z1372 u83 83) u89 89) u123 123),(R u121 Z3143 121),(R (R (R Z1372 u83 83) u89 89) u123 123),(R (R (R Z1372 u83 83) u89 89) u123 123)⟩,⟨Z1826,Z3715,Z1826,Z1826⟩,⟨Z2313,(R Z4069 u27 27),Z2313,Z2313⟩⟩,⟨⟨Z556,Z2793,Z556,Z556⟩,⟨Z1481,Z3207,Z1481,Z1481⟩,⟨(R u70 Z1949 70),Z3875,(R u70 Z1949 70),(R u70 Z1949 70)⟩,⟨Z2356,(R Z4093 u32 32),Z2356,Z2356⟩⟩,⟨⟨(R u70 Z668 70),Z2855,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1567,Z3300,Z1567,Z1567⟩,⟨Z2061,Z3971,Z2061,Z2061⟩,⟨Z2382,(R Z4122 u63 63),Z2382,Z2382⟩⟩,⟨⟨Z766,(R u121 (R u114 Z2974 114) 121),Z766,Z766⟩,⟨Z1637,Z3380,Z1637,Z1637⟩,⟨Z2169,(R (R Z4035 u32 32) u84 84),Z2169,Z2169⟩,⟨Z2487,(R Z4156 u51 51),Z2487,Z2487⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z2642 u83 83) u113 113) u123 123),(R Z4164 u63 63),(R u7 (R u1 Z89 1) 7)⟩,⟨Z790,Z3098,Z790,Z790⟩,⟨(R Z1716 u50 50),Z3570,(R Z1716 u50 50),(R Z1716 u50 50)⟩,⟨Z2263,(R (R Z4048 u27 27) u90 90),Z2263,Z2263⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z2751 u85 85) u113 113),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1408,Z3158,Z1408,Z1408⟩,⟨Z1886,Z3735,Z1886,Z1886⟩,⟨Z2325,(R (R Z4076 u27 27) u63 63),Z2325,Z2325⟩⟩,⟨⟨Z579,Z2837,Z579,Z579⟩,⟨Z1511,(R Z3258 u123 123),Z1511,Z1511⟩,⟨(R u71 Z1994 71),(R Z3937 u63 63),(R u71 Z1994 71),(R u71 Z1994 71)⟩,⟨Z2361,(R (R Z4099 u32 32) u60 60),Z2361,Z2361⟩⟩,⟨⟨(R u70 Z677 70),Z2888,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1573,Z3307,Z1573,Z1573⟩,⟨(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z3990 u32 32),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58)⟩,⟨Z2416,(R Z4137 u60 60),Z2416,Z2416⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z2666,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,⟨(R (R Z1210 u84 84) u86 86),(R Z3102 u123 123),(R (R Z1210 u84 84) u86 86),(R (R Z1210 u84 84) u86 86)⟩,⟨(R (R Z1741 u66 66) u97 97),Z3641,(R (R Z1741 u66 66) u97 97),(R (R Z1741 u66 66) u97 97)⟩,⟨Z2268,(R (R Z4057 u51 51) u90 90),Z2268,Z2268⟩⟩,⟨⟨Z437,Z2768,Z437,Z437⟩,⟨(R (R Z1427 u84 84) u90 90),(R (R Z3182 u61 61) u64 64),(R (R Z1427 u84 84) u90 90),(R (R Z1427 u84 84) u90 90)⟩,⟨(R u6 Z1918 6),Z3829,(R u6 Z1918 6),(R u6 Z1918 6)⟩,⟨Z2329,Z4082,Z2329,Z2329⟩⟩,⟨⟨Z616,Z2841,Z616,Z616⟩,⟨(R (R Z1529 u86 86) u90 90),(R Z3263 u123 123),(R (R Z1529 u86 86) u90 90),(R (R Z1529 u86 86) u90 90)⟩,⟨(R u71 Z2002 71),Z3951,(R u71 Z2002 71),(R u71 Z2002 71)⟩,⟨Z2366,(R Z4110 u60 60),Z2366,Z2366⟩⟩,⟨⟨(R u71 Z720 71),Z2910,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1579,Z3316,Z1579,Z1579⟩,⟨Z2150,(R Z4017 u27 27),Z2150,Z2150⟩,⟨(R Z2430 u107 107),Z4142,(R Z2430 u107 107),(R Z2430 u107 107)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),Z2678,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86)⟩,⟨(R (R Z1369 u83 83) u89 89),(R u121 Z3137 121),(R (R Z1369 u83 83) u89 89),(R (R Z1369 u83 83) u89 89)⟩,⟨Z1799,Z3707,Z1799,Z1799⟩,⟨(R (R Z2299 u41 41) u61 61),(R (R Z4064 u27 27) u32 32),(R (R Z2299 u41 41) u61 61),(R (R Z2299 u41 41) u61 61)⟩⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u107 107),Z2787,(R (R (R Z522 u67 67) u73 73) u107 107),(R (R (R Z522 u67 67) u73 73) u107 107)⟩,⟨(R Z1478 u85 85),Z3200,(R Z1478 u85 85),(R Z1478 u85 85)⟩,⟨(R u70 Z1941 70),Z3868,(R u70 Z1941 70),(R u70 Z1941 70)⟩,⟨Z2341,(R Z4089 u63 63),Z2341,Z2341⟩⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z2847,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,⟨Z1564,Z3296,Z1564,Z1564⟩,⟨Z2034,Z3961,Z2034,Z2034⟩,⟨Z2371,(R Z4117 u51 51),Z2371,Z2371⟩⟩,⟨⟨(R u71 Z729 71),(R u121 Z2940 121),(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1624,Z3333,Z1624,Z1624⟩,⟨Z2166,(R Z4029 u60 60),Z2166,Z2166⟩,⟨Z2483,(R Z4146 u63 63),Z2483,Z2483⟩⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R u114 Z2687 114),(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R (R (R Z1374 u83 83) u89 89) u123 123),(R u121 Z3144 121),(R (R (R Z1374 u83 83) u89 89) u123 123),(R (R (R Z1374 u83 83) u89 89) u123 123)⟩,⟨Z1836,Z3716,Z1836,Z1836⟩,⟨Z2315,(R (R Z4071 u27 27) u51 51),Z2315,Z2315⟩⟩,⟨⟨Z560,(R u114 Z2796 114),Z560,Z560⟩,⟨Z1488,Z3208,Z1488,Z1488⟩,⟨(R u70 Z1951 70),Z3876,(R u70 Z1951 70),(R u70 Z1951 70)⟩,⟨Z2357,(R Z4094 u32 32),Z2357,Z2357⟩⟩,⟨⟨(R u70 Z670 70),Z2856,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1569,Z3301,Z1569,Z1569⟩,⟨(R u121 Z2096 121),(R Z3973 u60 60),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u43 Z2383 43),Z4132,(R u43 Z2383 43),(R u43 Z2383 43)⟩⟩,⟨⟨Z768,(R u121 Z2975 121),Z768,Z768⟩,⟨Z1638,Z3432,Z1638,Z1638⟩,⟨(R (R u43 (R Z2192 u41 41) 43) u44 44),(R Z4040 u84 84),(R (R u43 (R Z2192 u41 41) 43) u44 44),(R (R u43 (R Z2192 u41 41) 43) u44 44)⟩,⟨(R u114 Z2579 114),(R (R Z4157 u51 51) u63 63),(R u114 Z2579 114),(R u114 Z2579 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2305605 ok2305605)
