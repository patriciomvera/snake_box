import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2476843 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 17046683665) (lf 286739) (lf 286739)) (lf 417811) (lf 136904298930389) (lf 2072811)) (node (node (lf 5570256915) (lf 139652204838996) (lf 5570256915) (lf 5570256915)) (lf 69823350956087) (lf 123710025195679) (lf 3195149)) (node (lf 14966595743) (lf 13490512067) (lf 15638241481) (lf 3490139)) (node (lf 7181000739) (lf 53331750412361) (lf 139104127590573) (lf 12885426181))) (node (node (node (lf 1122437) (lf 105565196386356) (lf 1122437) (lf 1122437)) (lf 104465886920854) (lf 12765570287405265141786) (lf 16980353213)) (node (node (lf 117110136283283) (lf 136354743648356) (lf 117110136283283) (lf 117110136283283)) (lf 1144019871287656622) (lf 12986944728738600517664) (lf 3277083)) (node (lf 123708011454623) (lf 119311039013061) (lf 16712016073) (lf 3441003)) (node (lf 11879686315) (lf 8855446076609772716176) (lf 16175194347) (lf 1187975))) (node (node (node (lf 1417361) (lf 125356540198966) (lf 1417361) (lf 1417361)) (lf 4228276251) (lf 53332555767837) (lf 141304358969585)) (node (lf 87421711769747) (lf 9445602264933595480224) (lf 9445746397715736690848) (lf 3506485)) (node (lf 10773348923200854310916) (lf 1679437) (lf 62129722712165) (lf 3506547)) (node (lf 11879702699) (lf 119311307415701) (lf 1657386792662171696) (lf 16107044871))) (node (node (node (lf 1433759) (lf 116561655005256) (lf 1433759) (lf 1433759)) (lf 68723839311925) (lf 139103053717709) (lf 9482770506747171700960)) (node (lf 10805813397) (lf 97926090784102505085681668) (lf 129757943210180) (lf 3424585)) (node (lf 1433767) (lf 1695823) (lf 110016382146554406048989228) (lf 3506557)) (node (lf 132503030849709) (lf 66526963769429) (lf 974931) (lf 14227767313)))) (node (node (node (node (lf 1335429) (lf 12885426200) (lf 1335429) (lf 1335429)) (lf 103915996881045) (lf 52233044189259) (lf 1925339)) (node (node (lf 84672462880915) (lf 131956025983066) (lf 84672462880915) (lf 84672462880915)) (lf 8523341855) (lf 140202833862863) (lf 3326221)) (node (lf 12819095703) (lf 1646791) (lf 1974505) (lf 3375457)) (node (lf 128654538801323) (lf 62128917192781) (lf 9298240007368015970476) (lf 14630469637))) (node (node (node (lf 73735) (lf 123157382692916) (lf 73735) (lf 73735)) (lf 4362526745) (lf 1810525) (lf 69826975227999)) (node (node (lf 954862087519248516) (lf 136355146301546) (lf 954862087519248516) (lf 954862087519248516)) (lf 1581121) (lf 123710025212121) (lf 3309861)) (node (lf 1008911880453062800) (lf 8560262142083443769480) (lf 59930565173323) (lf 3285391)) (node (lf 12685025453) (lf 6107586627) (lf 16175194319) (lf 12080701492))) (node (node (node (lf 1679517) (lf 138550679928886) (lf 1679517) (lf 1679517)) (lf 1414164371881672730) (lf 68725718556701) (lf 141304358904001)) (node (lf 119857371906203) (lf 97322144410151951708749891) (lf 6778806307) (lf 3391803)) (node (lf 99517413499043) (lf 7315529805) (lf 68726792478821) (lf 3408249)) (node (lf 11745452199) (lf 118761551593620) (lf 132507192107217) (lf 17046683655))) (node (node (node (lf 1187857) (lf 128656283091016) (lf 1187857) (lf 1187857)) (lf 106115557138589) (lf 9298154428528259072156) (lf 3187075)) (node (lf 14832345237) (lf 125907840311491) (lf 1062977070777794724) (lf 3178833)) (node (lf 12282355879) (lf 7449731147) (lf 132507057873069) (lf 3408255)) (node (lf 12953460909) (lf 66526426865689) (lf 679987) (lf 15033171985)))) (node (node (node (node (lf 1597575) (lf 15033171992) (lf 1597575) (lf 1597575)) (lf 103366241058964) (lf 52232909905995) (lf 208915598770268)) (node (node (lf 46731190509587) (lf 125359358771296) (lf 46731190509587) (lf 46731190509587)) (lf 106115691372719) (lf 14967070879) (lf 3293455)) (node (lf 1318945) (lf 1695943) (lf 136905372803301) (lf 3514795)) (node (lf 3020251173) (lf 132505178595533) (lf 69826572574827) (lf 16107044869))) (node (node (node (lf 1122439) (lf 136351522422836) (lf 1122439) (lf 1122439)) (lf 8120705077) (lf 53332555816989) (lf 1720444884026638398)) (node (node (lf 12282159251) (lf 138554572243056) (lf 12282159251) (lf 12282159251)) (lf 141300197744817) (lf 141302345490593) (lf 3309867)) (node (lf 6644129827) (lf 58829979639883) (lf 13355938164705535475786) (lf 3441009)) (node (lf 15906349229) (lf 51132995624981) (lf 17114718443) (lf 13422362631))) (node (node (node (lf 647199) (lf 119859653066816) (lf 647199) (lf 647199)) (lf 4362575925) (lf 123709890977949) (lf 141304224751809)) (node (lf 6241361947) (lf 111063963566275) (lf 59930162520101) (lf 3309887)) (node (lf 15369347237) (lf 15906480331) (lf 68726792478765) (lf 3506553)) (node (lf 16040452263) (lf 14966907031) (lf 132506789224625) (lf 12080021521))) (node (node (node (lf 663569) (lf 139651399532616) (lf 663569) (lf 663569)) (lf 139100905971885) (lf 53332690034719) (lf 3350935)) (node (lf 4228128799) (lf 125908377247941) (lf 16040648871) (lf 3391829)) (node (lf 127555161342116) (lf 16040730831) (lf 139104127639757) (lf 3539327)) (node (lf 8855301943827497320592) (lf 66526426767385) (lf 8523800631) (lf 15704342545)))) (node (node (node (node (lf 873787397950718084) (lf 16643981336) (lf 873787397950718084) (lf 873787397950718084)) (lf 12752183462) (lf 12765570287955625001034) (lf 1711436585126035516)) (node (node (lf 46732801187861) (lf 138553498501216) (lf 46732801187861) (lf 46732801187861)) (lf 140200686117023) (lf 1843297) (lf 3277077)) (node (lf 53330676293657) (lf 12101460473106039095304) (lf 16712016101) (lf 3457381)) (node (lf 7315267629) (lf 132506252353741) (lf 69826572574767) (lf 16912449541))) (node (node (node (lf 1122313) (lf 109963377180726) (lf 1122313) (lf 1122313)) (lf 4228358171) (lf 68725718605901) (lf 141304358887647)) (node (node (lf 6107144219) (lf 139654889193596) (lf 6107144219) (lf 6107144219)) (lf 141300197630113) (lf 9445746397716005191888) (lf 3326257)) (node (lf 93469629776035) (lf 113813212455107) (lf 13355938164155175485482) (lf 3359091)) (node (lf 7449485359) (lf 12544200348022960848916) (lf 17114718383) (lf 14630838362))) (node (node (node (lf 1695889) (lf 131954281152576) (lf 1695889) (lf 1695889)) (lf 4094074909) (lf 139103322218709) (lf 141303956250849)) (node (lf 10805813403) (lf 55531042021443) (lf 1603336999258325028) (lf 3547567)) (node (lf 1368103) (lf 14832738501) (lf 68727060930637) (lf 3391869)) (node (lf 62126769446959) (lf 122060287819926) (lf 9445818464107209818288) (lf 12885426193))) (node (node (node (lf 1712273) (lf 128657088397396) (lf 1712273) (lf 1712273)) (lf 1135011022027194524) (lf 69825364451359) (lf 3514795)) (node (lf 6375858207) (lf 8412670172895966150788) (lf 130857454583974) (lf 3539285)) (node (lf 127555161325704) (lf 16040714439) (lf 132507057823917) (lf 1089560)) (node (lf 450611) (lf 15101272265) (lf 17181909224) (lf 16643981329))))) (node (node (node (node (node (lf 548899) (lf 17046839422) (lf 548899) (lf 548899)) (lf 1482805) (lf 136904298930377) (lf 2072795)) (node (node (lf 10134659219) (lf 123159932829786) (lf 10134659219) (lf 10134659219)) (lf 69823350956063) (lf 15101321423) (lf 3244301)) (node (lf 10671579287) (lf 13490512067) (lf 1908965) (lf 3277151)) (node (lf 10994736874783114616866) (lf 62128917192783) (lf 9298240007368016167116) (lf 13422362629))) (node (node (node (lf 1220741) (lf 109963242962996) (lf 1220741) (lf 1220741)) (lf 4362526773) (lf 14967087323) (lf 139104127525053)) (node (node (lf 117110136348821) (lf 138553766936676) (lf 117110136348821) (lf 117110136348821)) (lf 1144019871287656606) (lf 12986944728738600452128) (lf 3490077)) (node (lf 123708011454621) (lf 128107668906181) (lf 1925227) (lf 3457387)) (node (lf 11611234469) (lf 6107603027) (lf 132507192090831) (lf 196615))) (node (node (node (lf 1679505) (lf 128655075131446) (lf 1679505) (lf 1679505)) (lf 4228210715) (lf 68725987057741) (lf 141304358969569)) (node (lf 120407194837147) (lf 1153027620231053472) (lf 9445746396616225063072) (lf 3359031)) (node (lf 11611185315) (lf 5167996997) (lf 68727060930667) (lf 3539315)) (node (lf 11879702695) (lf 121510330671253) (lf 1657386792661942320) (lf 16643981319))) (node (node (node (lf 1695903) (lf 119860189937736) (lf 1695903) (lf 1695903)) (lf 68723570810925) (lf 139103053717661) (lf 9482770506747171700928)) (node (lf 12684894365) (lf 112713432342723) (lf 129757943210148) (lf 3457353)) (node (lf 1499303) (lf 5436465227) (lf 110016824881924623227781164) (lf 3539325)) (node (lf 12953460911) (lf 53332287332377) (lf 974899) (lf 14228267092)))) (node (node (node (node (lf 1597573) (lf 13422362648) (lf 1597573) (lf 1597573)) (lf 12617949348) (lf 52233044189211) (lf 139654890078426)) (node (node (lf 1220629) (lf 136354072559706) (lf 1220629) (lf 1220629)) (lf 69823216672815) (lf 140202833862815) (lf 3162383)) (node (lf 14966579351) (lf 13893165251) (lf 16712016073) (lf 3408225)) (node (lf 128654404575394) (lf 62128917192777) (lf 9298226494919463764140) (lf 14630821978))) (node (node (node (lf 188423) (lf 125356405981236) (lf 188423) (lf 188423)) (lf 8120705079) (lf 53332555817045) (lf 1720444884563640414)) (node (node (lf 1237015) (lf 138554169589866) (lf 1237015) (lf 1237015)) (lf 11806208975238779502624) (lf 123710025212113) (lf 3326245)) (node (lf 1335331) (lf 8560262142083443753096) (lf 59930565173291) (lf 3309935)) (node (lf 15906250925) (lf 6107586579) (lf 16175194287) (lf 12214255623))) (node (node (node (lf 1679533) (lf 139650191573046) (lf 1679533) (lf 1679533)) (lf 1414163271698956314) (lf 123709890978005) (lf 141304358772929)) (node (lf 1286173) (lf 13356277955) (lf 7181459523) (lf 3440955)) (node (lf 125905692565667) (lf 7315628109) (lf 59930565189709) (lf 3424633)) (node (lf 12819226795) (lf 120960574849172) (lf 141303419363505) (lf 17046757502))) (node (node (node (lf 139273) (lf 131954818023496) (lf 139273) (lf 139273)) (lf 139101174472885) (lf 9298167940976408625308) (lf 3195139)) (node (lf 14832607389) (lf 125908377182403) (lf 16040927431) (lf 3211601)) (node (lf 11879637157) (lf 7449862223) (lf 139104127639781) (lf 3441023)) (node (lf 16174686381) (lf 66526963769417) (lf 1666396739890462770) (lf 15033573472)))) (node (node (node (node (lf 1335443) (lf 15301640216) (lf 1335443) (lf 1335443)) (lf 1499191) (lf 52232909905947) (lf 208915598770236)) (node (node (lf 46732801122323) (lf 128657893703776) (lf 46732801122323) (lf 46732801122323)) (lf 106115691372703) (lf 17114587343) (lf 3326223)) (node (lf 53328528793625) (lf 1646665) (lf 132506789388489) (lf 3375461)) (node (lf 7315234859) (lf 132505178595529) (lf 62129856929871) (lf 16107217008))) (node (node (node (lf 1237127) (lf 138550545711156) (lf 1237127) (lf 1237127)) (lf 8120606745) (lf 51133398294605) (lf 14093884494345342271550)) (node (node (lf 12282224791) (lf 139654083887216) (lf 12282224791) (lf 12282224791)) (lf 106115557105825) (lf 123709890961617) (lf 3178801)) (node (lf 11208532131) (lf 58829979607107) (lf 13355938164705535475754) (lf 3457393)) (node (lf 8707709976289488486564) (lf 12544200349672429731908) (lf 16040943823) (lf 14227767303))) (node (node (node (lf 9961593105864873607174) (lf 123158187999296) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4362575917) (lf 121510733455565) (lf 141304224686305)) (node (lf 4093911069) (lf 1613893) (lf 59930162274341) (lf 3350935)) (node (lf 15369412773) (lf 14027432133) (lf 68727060930661) (lf 3187075)) (node (lf 16040583343) (lf 14899937478) (lf 9445818464107210014928) (lf 12080783412))) (node (node (node (lf 1187977) (lf 119860995244116) (lf 1187977) (lf 1187977)) (lf 139100905971869) (lf 69825498701903) (lf 3416479)) (node (lf 6375612447) (lf 7822338331541218279556) (lf 15973810374) (lf 3424597)) (node (lf 1044931881714614408) (lf 13893198023) (lf 139104127639725) (lf 1106053)) (node (lf 3691421747) (lf 15101272277) (lf 2039929) (lf 15704662122)))) (node (node (node (node (lf 172037) (lf 16912449560) (lf 172037) (lf 172037)) (lf 12752183446) (lf 12765570287955625000986) (lf 17249050861)) (node (node (lf 83418980732527781374738436) (lf 139653010145376) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 140200551833775) (lf 53332690051153) (lf 3162395)) (node (lf 87045020344130017658339344) (lf 114912455614661) (lf 15638241481) (lf 3506533)) (node (lf 4094009381) (lf 132506252353737) (lf 69826438324303) (lf 17046683653))) (node (node (node (lf 900799099506311300) (lf 116560447045686) (lf 900799099506311300) (lf 900799099506311300)) (lf 4094058539) (lf 68725718605853) (lf 1153061708313116862)) (node (lf 6107160603) (lf 869299194305052832) (lf 8302034753247350751392) (lf 3375413)) (node (lf 1351717) (lf 120410282221763) (lf 15906726059) (lf 3391859)) (node (lf 4228243499) (lf 12544200349672429617172) (lf 9372026984762365821102) (lf 15033171975))) (node (node (node (lf 1302663) (lf 136352327729216) (lf 1302663) (lf 1302663)) (lf 8389107765) (lf 123709890928797) (lf 141303956250817)) (node (lf 10537361557) (lf 55530505183301) (lf 13134568224772871192612) (lf 3424579)) (node (lf 12282290339) (lf 15906480325) (lf 68727060930605) (lf 3416479)) (node (lf 62126769446957) (lf 14899789974) (lf 9445818464106941382832) (lf 12886089792))) (node (node (node (lf 1204243) (lf 131955623329876) (lf 1204243) (lf 1204243)) (lf 1564735) (lf 12913153249393756454942) (lf 3547567)) (node (lf 10805829787) (lf 8412670172896167501956) (lf 15973531814) (lf 3359067)) (node (lf 1400875) (lf 16040845519) (lf 139104396091597) (lf 12080685108)) (node (lf 3691405347) (lf 16711950553) (lf 17181909208) (lf 16644186232))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080021528) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094074901) (lf 1117015867454554312) (lf 2089195)) (node (node (lf 10403094675) (lf 125358956118106) (lf 10403094675) (lf 10403094675)) (lf 8523341879) (lf 17114603743) (lf 3260685)) (node (lf 12819095707) (lf 13893181639) (lf 16712081641) (lf 3318163)) (node (lf 96218878664867) (lf 53331750395977) (lf 9298240007368016167084) (lf 14227767301))) (node (node (node (lf 1351813) (lf 116560312827956) (lf 1351813) (lf 1351813)) (lf 3691421721) (lf 14967070875) (lf 1153060608667254972)) (node (node (lf 810733704834072708) (lf 139653278580836) (lf 810733704834072708) (lf 810733704834072708)) (lf 1144019871287591070) (lf 12986944728738332016672) (lf 3277089)) (node (lf 864779649745649808) (lf 119310502109321) (lf 61030211084363) (lf 3539307)) (node (lf 12684992683) (lf 5704933443) (lf 132507192090799) (lf 1105944))) (node (node (node (lf 1417349) (lf 131953610063926) (lf 1417349) (lf 1417349)) (lf 1414164371881738282) (lf 68725987057693) (lf 141304358969537)) (node (lf 120407194820755) (lf 1153027620096835744) (lf 7181475939) (lf 3424567)) (node (lf 12148056227) (lf 6241755211) (lf 62129722712141) (lf 3252619)) (node (lf 12819243183) (lf 120960776315076) (lf 1657386792527724592) (lf 16644104312))) (node (node (node (lf 1695919) (lf 123158724870216) (lf 1695919) (lf 1695919)) (lf 68723570810909) (lf 8265136760400524181660) (lf 9482770506746634698944)) (node (lf 14832378013) (lf 117111478853827) (lf 127558718357668) (lf 3195211)) (node (lf 11745419427) (lf 6376005711) (lf 132507057873125) (lf 3359103)) (node (lf 16174686383) (lf 66526426865737) (lf 811091) (lf 14630469649)))) (node (node (node (node (lf 1204359) (lf 14227767320) (lf 1204359) (lf 1204359)) (lf 12617949332) (lf 51133398278171) (lf 2072701)) (node (node (lf 29138736029715) (lf 138553095848026) (lf 29138736029715) (lf 29138736029715)) (lf 69823216672799) (lf 14967070927) (lf 3211535)) (node (lf 14966841503) (lf 13893165251) (lf 2040041) (lf 3440993)) (node (lf 128654538793122) (lf 101553310987325458780586000) (lf 9298240007367613317292) (lf 15301640197))) (node (node (node (lf 319495) (lf 128654940913716) (lf 319495) (lf 319495)) (lf 8120623129) (lf 53332555817037) (lf 1720444884563640382)) (node (node (lf 100615985488019) (lf 139653681234026) (lf 100615985488019) (lf 100615985488019)) (lf 106115691421857) (lf 141302345490653) (lf 3195179)) (node (lf 2885984291) (lf 1663051) (lf 59930564976683) (lf 3375473)) (node (lf 12684992677) (lf 1744981) (lf 140203907735759) (lf 12214919222))) (node (node (node (lf 918828892453732484) (lf 109964048269376) (lf 918828892453732484) (lf 918828892453732484)) (lf 1414164371210584090) (lf 123709890977997) (lf 141304224751857)) (node (lf 1946378261) (lf 13624713411) (lf 7181459491) (lf 3506491)) (node (lf 125906229436579) (lf 14027432139) (lf 59930565189677) (lf 3449251)) (node (lf 16040452267) (lf 14967054535) (lf 132507191877809) (lf 196625))) (node (node (node (lf 270353) (lf 136352864600136) (lf 270353) (lf 270353)) (lf 139101174472877) (lf 1826911) (lf 3219847)) (node (lf 8117414157133615939732) (lf 117111747322053) (lf 16040927399) (lf 3342673)) (node (lf 15637815461) (lf 14027448519) (lf 130307900350669) (lf 3473791)) (node (lf 132504104607917) (lf 53332287234073) (lf 8523817079) (lf 15301640209)))) (node (node (node (node (lf 1597587) (lf 15704342552) (lf 1597587) (lf 1597587)) (lf 93696104730988573316399126) (lf 52232909840411) (lf 208915598639164)) (node (node (lf 46731190542357) (lf 131956428636256) (lf 46731190542357) (lf 46731190542357)) (lf 140200686117047) (lf 17114587295) (lf 3178773)) (node (lf 53328528777241) (lf 12101460473106039095364) (lf 16175145189) (lf 3391845)) (node (lf 3288703013) (lf 132506252353743) (lf 62129856929839) (lf 16643981317))) (node (node (node (lf 1368199) (lf 139650057355316) (lf 1368199) (lf 1368199)) (lf 8120705049) (lf 68725718605909) (lf 14093884494345342271550)) (node (node (lf 819742003734659206) (lf 138555109113976) (lf 819742003734659206) (lf 819742003734659206)) (lf 141300197728433) (lf 141302345474265) (lf 3211569)) (node (lf 11476967587) (lf 12175256455500821782594) (lf 13355938164705535279146) (lf 3482023)) (node (lf 3288719403) (lf 12544200349672429731860) (lf 16040943791) (lf 14228185172))) (node (node (node (lf 1302673) (lf 125357211287616) (lf 1302673) (lf 1302673)) (lf 4362575901) (lf 139103053766869) (lf 141304224686273)) (node (lf 6241361941) (lf 46734143692867) (lf 1603340847750594628) (lf 3473729)) (node (lf 125906229502117) (lf 14832771277) (lf 62129722662989) (lf 3219847)) (node (lf 8781505959783715651750) (lf 14899937430) (lf 9445818464107210014896) (lf 12214255633))) (node (node (node (lf 1319057) (lf 123159530176596) (lf 1319057) (lf 1319057)) (lf 864795044384964764) (lf 69825498701855) (lf 3449251)) (node (lf 4228112411) (lf 8412634141899923931268) (lf 15973810342) (lf 3473749)) (node (lf 127554490237064) (lf 16040714443) (lf 139104396091621) (lf 1187845)) (node (lf 434227) (lf 14564368585) (lf 206716307161176) (lf 16107044881)))) (node (node (node (node (lf 303109) (lf 17046683672) (lf 303109) (lf 303109)) (lf 12282282134) (lf 12765570287955624935450) (lf 17249050845)) (node (node (lf 99516339626131) (lf 128658162139236) (lf 99516339626131) (lf 99516339626131)) (lf 140200551833759) (lf 53332689952801) (lf 3195163)) (node (lf 106113677910173) (lf 128106595147973) (lf 16712081641) (lf 3359083)) (node (lf 7315234853) (lf 8265082710607389065360) (lf 69826438324271) (lf 17046741118))) (node (node (node (lf 9887797121271134814212) (lf 119858981978166) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4093992987) (lf 53332555767885) (lf 141304359002361)) (node (lf 6107127827) (lf 1153027620231151792) (lf 9445746397716005191840) (lf 3391797)) (node (lf 55528894275619) (lf 981897982156300482) (lf 1071986469458493610) (lf 3424627)) (node (lf 7449468971) (lf 121510599237829) (lf 1974385) (lf 15301640199))) (node (node (node (lf 1433735) (lf 138551351017536) (lf 1433735) (lf 1433735)) (lf 8389107757) (lf 139103322218701) (lf 141303956119745)) (node (lf 12684861595) (lf 55531042054213) (lf 1603340847750348836) (lf 3227973)) (node (lf 1368227) (lf 15906611405) (lf 68726792429645) (lf 3441021)) (node (lf 11215908654132681342992) (lf 1777753) (lf 9445818463007429755056) (lf 13422362641))) (node (node (node (lf 1812111379) (lf 136353669906516) (lf 1812111379) (lf 1812111379)) (lf 4362592311) (lf 12913288357382577569822) (lf 3383707)) (node (lf 10805829783) (lf 1630279) (lf 16175145189) (lf 3391835)) (node (lf 7181017131) (lf 8781650092566125297862) (lf 139104396091565) (lf 12214255621)) (node (lf 3691405331) (lf 16711885001) (lf 16712007896) (lf 16912449553))))) (node (node (node (node (node (lf 1204357) (lf 12214255640) (lf 1204357) (lf 1204357)) (lf 11363464594523139899412) (lf 1794139) (lf 2089179)) (node (node (lf 10403111059) (lf 128657491050586) (lf 10403111059) (lf 10403111059)) (lf 8523341871) (lf 15101321375) (lf 3293453)) (node (lf 14966579355) (lf 13893181639) (lf 16175145161) (lf 3342687)) (node (lf 95669055742114) (lf 62127843418185) (lf 8855504637150434525356) (lf 14228168788))) (node (node (node (lf 1613957) (lf 119858847760436) (lf 1613957) (lf 1613957)) (lf 8120623157) (lf 999920078253801626) (lf 2089087)) (node (node (lf 954848892909928580) (lf 131957099724906) (lf 954848892909928580) (lf 954848892909928580)) (lf 1144019320927797406) (lf 12986944727638820388896) (lf 3227941)) (node (lf 1008894837821505680) (lf 8560262142083443769540) (lf 61030211084331) (lf 3342701)) (node (lf 11879686309) (lf 5704933395) (lf 17114734831) (lf 12080021511))) (node (node (node (lf 1417373) (lf 136351656640566) (lf 1417373) (lf 1417373)) (lf 1414164371881738266) (lf 68725718556749) (lf 141304358904033)) (node (lf 86871888846994) (lf 5570650179) (lf 6778806339) (lf 3359035)) (node (lf 15369281699) (lf 7315497035) (lf 62129722712109) (lf 3375481)) (node (lf 16040468655) (lf 120960776315028) (lf 141303419363565) (lf 16912449543))) (node (node (node (lf 927837191354318982) (lf 125357748158536) (lf 927837191354318982) (lf 927837191354318982)) (lf 106115557138605) (lf 9298167940976811278492) (lf 3162371)) (node (lf 12684861589) (lf 117111747289283) (lf 129757741613220) (lf 3342667)) (node (lf 12282290339) (lf 7449747535) (lf 132507057873101) (lf 3383707)) (node (lf 132504104607919) (lf 48933972287513) (lf 811059) (lf 14630920282)))) (node (node (node (node (lf 1335431) (lf 14630469656) (lf 1335431) (lf 1335431)) (lf 12148048020) (lf 51133398212635) (lf 68726792364093)) (node (node (lf 46730922074131) (lf 139652607492186) (lf 46730922074131) (lf 46730922074131)) (lf 96114251527134608588390430) (lf 17114587355) (lf 3260687)) (node (lf 8191210140627843104918) (lf 1630403) (lf 1908937) (lf 3490145)) (node (lf 1417261) (lf 101553901283135817486237712) (lf 1957999) (lf 15704342533))) (node (node (node (lf 581639) (lf 131953475846196) (lf 581639) (lf 581639)) (lf 4362510361) (lf 68725987057755) (lf 1720444884563509310)) (node (node (lf 10671546515) (lf 136355548954736) (lf 10671546515) (lf 10671546515)) (lf 141300197744829) (lf 123710025212065) (lf 3244331)) (node (lf 6644080675) (lf 58829979623499) (lf 61030076801099) (lf 3408241)) (node (lf 15906218149) (lf 51132995625029) (lf 140203907735727) (lf 12885426183))) (node (node (node (lf 385055) (lf 116561118134336) (lf 385055) (lf 385055)) (lf 1548349) (lf 139103322218715) (lf 141304224751841)) (node (lf 4093878299) (lf 13624729795) (lf 1876069) (lf 3522875)) (node (lf 12148121765) (lf 13758980293) (lf 68726792478797) (lf 3473785)) (node (lf 12819226791) (lf 14564253847) (lf 132507057660081) (lf 1187864))) (node (node (node (lf 401425) (lf 138551887888456) (lf 401425) (lf 401425)) (lf 139101174472861) (lf 69825498701915) (lf 3227907)) (node (lf 1302559) (lf 125908377215173) (lf 15637995687) (lf 3375445)) (node (lf 96768164659336) (lf 14966989007) (lf 130307900350637) (lf 3506559)) (node (lf 16174817457) (lf 66526963769369) (lf 8121147447) (lf 15302008932)))) (node (node (node (node (lf 1597603) (lf 16107044888) (lf 1597603) (lf 1597603)) (lf 105015642742935) (lf 50033349713947) (lf 1711436585126035516)) (node (node (lf 46732801155093) (lf 136354475212896) (lf 46732801155093) (lf 46732801155093)) (lf 140200686117039) (lf 9371954918371161129118) (lf 3227925)) (node (lf 53330676293661) (lf 12101460469257547055112) (lf 136904835899593) (lf 3424613)) (node (lf 4094042157) (lf 132505178579145) (lf 69826572574799) (lf 16644087928))) (node (node (node (lf 1630343) (lf 105565330604086) (lf 1630343) (lf 1630343)) (lf 4228358187) (lf 51133398294557) (lf 17249067199)) (node (node (lf 1269787) (lf 139654620758136) (lf 1269787) (lf 1269787)) (lf 141300197728417) (lf 123709890896033) (lf 3309873)) (node (lf 11476983971) (lf 12175328513094859710530) (lf 13355929156955920744490) (lf 3506545)) (node (lf 4228259887) (lf 12544182333624451366932) (lf 17114718415) (lf 14630469639))) (node (node (node (lf 1433745) (lf 128655746220096) (lf 1433745) (lf 1433745)) (lf 8389140541) (lf 123709890928845) (lf 141304224555201)) (node (lf 85837127663781805736280084) (lf 55530236715075) (lf 1603340847750594596) (lf 3522881)) (node (lf 8412526040113556504708) (lf 15906513101) (lf 62129722662957) (lf 3375485)) (node (lf 1450033) (lf 14497136790) (lf 8892402629997261095088) (lf 12215001142))) (node (node (node (lf 1450129) (lf 125358553464916) (lf 1450129) (lf 1450129)) (lf 1135012671898615964) (lf 69825364451407) (lf 3482023)) (node (lf 6375596059) (lf 8412670170696942895236) (lf 15570878630) (lf 3490133)) (node (lf 127555161342088) (lf 14966972615) (lf 132507057823949) (lf 1187973)) (node (lf 3557187619) (lf 16711885013) (lf 140754200363224) (lf 16107315312)))) (node (node (node (node (lf 565253) (lf 100067638165556) (lf 565253) (lf 565253)) (lf 104465886920854) (lf 12765561280206010400794) (lf 16980484317)) (node (node (lf 117108525670547) (lf 131956697071716) (lf 117108525670547) (lf 117108525670547)) (lf 864796144030826654) (lf 12986944728738600517712) (lf 3244315)) (node (lf 123705863954589) (lf 114912455614601) (lf 16175145161) (lf 3391851)) (node (lf 7315365933) (lf 8855378520966094717072) (lf 13503521126143666798638) (lf 1187847))) (node (node (node (lf 1286289) (lf 123157516910646) (lf 1286289) (lf 1286289)) (lf 4228276267) (lf 68725987057749) (lf 141304359002305)) (node (lf 10404368998033204142098) (lf 1153027620231151776) (lf 9445746397716005126304) (lf 3424565)) (node (lf 10773132750418740527108) (lf 1053955576194228418) (lf 1941613) (lf 3473779)) (node (lf 7449600047) (lf 121510599237781) (lf 1657386792662171728) (lf 15704342535))) (node (node (node (lf 1695879) (lf 139650862661696) (lf 1695879) (lf 1695879)) (lf 8389107741) (lf 139103322218653) (lf 141303419248833)) (node (lf 14832345243) (lf 55531042086981) (lf 128108474179749) (lf 3408201)) (node (lf 12282355879) (lf 8707854109071898132676) (lf 68726792429613) (lf 3473789)) (node (lf 11216124826914795126800) (lf 53332287332425) (lf 974947) (lf 13422960712))) (node (node (node (lf 5570207763) (lf 138552693194836) (lf 5570207763) (lf 5570207763)) (lf 8523358271) (lf 15101321435) (lf 3178765)) (node (lf 12819112095) (lf 43435608825923) (lf 16712016101) (lf 3440987)) (node (lf 7181033515) (lf 1712209) (lf 139104127590605) (lf 12214902838)) (node (lf 417827) (lf 123709622493385) (lf 2089213) (lf 16912621692))))))
set_option maxRecDepth 524288 in
private def p2476843 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x284603c8073141f0c2428583fd065128361fe85fc94170f8c504c119094127e61ef838b093d12a625484ad13f217ec3fd46c58e9a1b12503c76f0cf20eca4fcc9f90fa6280e11987ce93f312b450189f891ef01dc03a822b11ee1f6a502c08b0771280e4fe8a0193b61f6a4ffc03f0eee02c405349fd80ee01d447b49fb84fe18ba4fcc043007e11ac23f846893b708d43e746238c460b024a5c94b0e951c5616e83b28daf01dc03986f68cef164431543bf877e1f3a33ac5e10be90efe4e983dd0dae0efc33b87150ff61fcc26289d307f61fac3ff84d70e2e19d43ae8611087e277a38ac7f3098a1c5440185ed130b261426b49c180ee01cc11689c08e2b1fcc262807700ea135c38a86730e9217d42f782350fae1f6c14a82ba8cef17fc33b49b587ee1fea33bc7f307ba274c04583bf100613144da87eb0c061f9c33b87e313b61c54339874907ee27de4c587fa93eb059c27d49e982ce13da33bc4c5074610ac33b49b5936a180c3f349b587e6022c1ee87e3074624544da4677876a19dc37a49db93a61fcc4d8c4c509ad0efe3f985490a821ffc3fb83bf0c9a19544ec87fa8e3309fc48e43bf8dae14fc3f985490ffe15043fb807900ee010c01f8777136217643128603077e13ac23280a70952020c1ed46d78fe61b5c3fd89e90a921ffc4ed86d70e321fea4f4c6d70ff6274c4f4871984661f4a33bc6770e32135a4f4c24f0fe6131426b87170cea1d744f489db84d6276611a87da922b26e416e89148daf022c4e987f3098a0f741fd83f713b21fac3f186d709b61c6433b86f5076e0eec1d1843f0fce180c3ff46d793b61fca33dc67b0dad27ce4ad86189187230c38b49f1871616fa4f7c38b0b89274603b807313a127b616d84d493d327a43f949eb8ca618924f4c7ff13cf152430949e5874a0e9c36149e3898a152c16f84d493b714fc2a485410ffe276c3fb49e18a0a19342fc49df87ee1f8a4d8c07900ee14fc2a089b093bb1e7c3ba8069011e025436149db80f201dc32685050bb9274e09d807700e6274c3fd850d02f127661fe83f70fbe0b743f149d78b1e13ca4eac4c50a8213524e9c13b00ee01cc4e787d713a3058c0b7466b8eaa19aa4e7c22d0f9d235646a8052939b14e42998347066926ce03b80750462089c4d987da939715044dc49c98a1e1f7a4e3c50f09e519fe33f803c938b089c3eb48c5918a1d2a4e1c25b0c2927060bb81630fad26fe14a89bd82c608624ddc097076926e616e84d4936f096c3094669922a1352333c6690ccd26d61fc87de936726bc3eb49b18bba1fda4d7c295058509861308614935b13f43f749ab89aa1cae46287168b3f014c2cf86910e0a1caa4d4c17d0302106c20c80b9017a0ccc19786c2934f09fc31849a5859a0d3c17c49a38cfa1d94469495d8732257237bc16302ed09be13786f693430d5c1a984e0933f16ac0b284f492fb0c444be499d86b20bca4cdc3fd07f621924ccc35905f1265e03a80790fd60fec260499587ee22024c9c5ff0c0622dc237888a93230a5c2d7863a931f09ac106498d860e13ca4c5c5ed0be9262628485dc930f07bc15e498591ba17d24c1c7490be926063b5897f928217d2371c7350dc525f62d484f292f714fc270497992221d224bbc67d0eca18d24bac61112e7242c3ab49718be20a04317496f8a4e09221b3c36506cd25b60f182ba92d70a14317469383de0aea338c0530ce21a4a4b4c25b048d25364a683ba8de31bc43ad870a92cf15dc02645658aca175a4b2c90b0e25258e28685fc92c32454478463388e618ca4afc2ef09c125762bb85dc928f15ec4a3495b91861bca4acc16309e9255e18484f292ab058c10e49538c5625464858708929f073c033494d8de6129c4a5c6750e190d9e1b3862a8d7b1d6c35e49498eb61c524a3c57d0099251628585f687b30c241ec494388ae0bb41e249418cea1d2a34dc7530d35148629085fc927f18bc1b5862c8d1b014c05f868d0d3b1d5434e493d83de0b0a49dc2f1009924e612b8614926f0b9c1e249358b020132499c645126314342fc492f8c2a24b63a4892b8eb61d62494c4ff09e5249e1fd865d0bed24961fb85fc92470fdc2fd48fb803e006c47d492187ee247e27f85fc923b11bc317491b87e612141ea491983de0b1237bc26d009919e633c86f6922f193c2fd4915876e244e38c87350de91b7e36f89118eb61bc2487c2ef08b20f12486c74712171d9c3b249098e961d343984907885e1852482c6e30e6a1d3a481c6510bf11b1e33e86c691f30c2447c432b85de0caa480c4ff0bed23fe32d85f891fb0c2427b48fb87460eda47cc3f507ad23de13582c491eb0fec479c5050cb217da478c2dd09b123be1d185ea91db1394271835b0af20132475c4e509c60d6c17948df86f2237a474c5b906f2019a473c4c50a8214ca472c15d0a1a13da471c5ed0c59238626285490a611c763b3871c91bf074c03348dd8e2a1d6c3a448db9022025c41448c99192001246cc08b0769235e33b871891ab1a34340c03d0cdb19b434046678cce0012361c005007a199c3a9867e8ae71d9c36145718ae615c402648d38be20a1431648d18aa6233e1308612919b0c241e948cb85ba2192464c0530cd61d5434648c78d1a014a462c611118719d43ae48c182c613da45fc145041d22f63eb82290fb522ee113822b1041) (q (ReplayFast.packedGroup 6 0x14a536c44504ca1852535c28d14d311d43174687807a1c143434a678bca1352532c5430c25298e217887294a7294c2df4a6182460b02335c66b00091ad62178a2c8cdb077401e866d0d691b763a286dc94bf150443c4a5d8b1e0bf42794a27944e170252dc42f0c2129661a88588939311bc4e44a5788da18aa06cc0fb01b2049a52ac5190bf1294e309896792561cba2c2c57912cd160e2c1804b0b090b8626b84dd098e0b82528c1f9050a091a527c8d30c5a293613f88369497059c11042a38092011c2c342a1854601841504a2f8eba1c34222861501a61282514ca2911a5118e23184610099117e22e845f00992896107820b01ce029a510c25710ad23ae475802709c928761ab839c8e771cec2f54a03828e138a36fc3b30dbe0c5a4a7c035129d27fe0118027079127461ef83a30e2925fe1fb83c691df0b7447784d511ae1cfa3a9c10907b51a2e3a9868a91ef0b3419f463f8c7e23dc50e87d6917b1524308456580f201dc2d085648e2f154c16e86f38c22256c1d9467d8e9a1bca235c6111186135a232c74d0e2d00fe19486030cfa11943fd803f00860fdc1fd846a8cfb25fc33e87d70fa61e8611287ce8eb31d6c3ac89c28cfb0ca44e884650ff611541ea897f085228bc3e783c90f421f5c14287d70cfa22f44cbc65b0bf519f62f887ff132e18b42fe820f0cfa137c3f749d188aa11943fd832912fe1f5c3ff807900ea00fc021842908d6130432c86430cba200c3ed85f10502265c512862c932f1fdc2c886090fe525fe23287fb065211544bf849908960fec4cb83d50cba27fc3e787db008200fc11787d304ee08324bfc4650ff600fc021846b12030fdc4b146e18e9a1b82232c901100617b44bf89d108ca17d23a5c3f51199119648088030ffe11943fb84290e921d6c3ac8615049e184429f874b0e9a1dac03c807700ea276c3ed82bb04f6238c2c785090bad274619487cf07de0fa43f5844b0fc5273e03c80770a7e17642ee85a109fa1fcc2a487ee92ff180c19449018c0e0ca23d0c6071005188e0a984e688cb0ca4301846507ba0ca421487ff0c0e182440187f30bda28da30ec015061e02d41ed4465944211541ea80b107a61ddc3d0830f0032280c3e9814513a10ca622a807900ea00fc021897f0652119423484c112020cae32b832a865318743fd832908b21fac4bf87e708aa17fc40185ed08de0f4c18487df07d617d43a5874d0c461f3a4e4c5f5121a18aa30ec61d12fe17ea30ec61d065325fc19489630ff50ca63ff845500f225fc03a803f0086119c26083290fde10a452587f70aa618443ae874d0e9601dc03989db139e1f6c3eb864b10061f3c2f685f507e2272437b4a4b8cbe19641954a3180f201dc29f85490bae16843f9476582ba13d2194c97f08aa01e403a803f00860ca423384c114621d944014a3192fe0ca401f804308ce115448f87fb00f201d426083d307aa0c3c50187d30ff628c432f8a00948f1d6c3ac893894631fec31386630eee1e8451080b10032059c0a68219055e082a4a5c4ff09e91d96321864b065728043fd43298c3a1d943fd832912fe1f9c22a807900ea00fc021842909821fac2328a4714621fdc281832b0fbe17fc401846f129529262c88a290ced0cae03c8073065528c603c80771461291e2f68a328ecb13fc3b247338e6a1cca480c64f09811d964bf85fc8c9b0e2c18a432992fe193419487fb0c02015c02c85bb0c7a2402194c64d00ae0164194856b0bfe16ea194c64d0fee163c4bf87e700f201cc21485ff100617b43b287e30746286c1698a47148a0ca43ef4a478a021f7c522c3e5148717d44bc83b29437140c27047658bda10a422c87eb08de18ac3b287670e12286c3ef8a418a02257a51fc5110bb919362ba858f0fce01e403b803f008610a427e85a709c21774401864d0caa194c3fd87db0fd611942f6846f05de18ac3ef876507d61d9c38484a102321f3a4bfc455007e010c4bf8499096a265c1f987fb13b211a251ec1530a06139251dc4fd0bb926ce13f862c91ef26cc47b87d2947323142fa4a37945a28d649685f4936b13f4270497f8fce00fc021846508ce26d44bf8a338bfe200a4bfc7cf0fd60f741fa87df0bda11bc4bf86238bda01e403b807508521c343b58a1b094218ac31787f70232163c13d87db0caa188a4ecc7cf04661f4c4fe89d88c47188c2ec495192a21282518c5750bb11c3e388870e945f01543d080a1016928b62a18610945702ac044467d8eca19f43ab86110aa614143fb4a298b7e289e3b287670e5928963b2867d0eae24e2339c9730c2912a64b9862a891f1fac1f787ce88ab123c22a87ff100612a423684290ce612b403b8075144a1d9433e87570c2a093c16282570fb5289603b80750c5e09ec161827f0fb519ce247805900aa108c24b44a9891e115440184a908da10a42f687fb07ee28443ef87cf0ce612b42fd46738fd60fb43398a238a0a17f250fc92b0e1519ce3ff87eb0fee0e2c24f870b0ce61d6430885531247247c3f744558952016402a845508b2125a247c03f0086121424784670952248c3fd8a1f1443273c3eb4a1f9402287603b80750c7e26ba4a5c3eb1296286a194c3090651286e1c583eb093d248e31e89228953010c01f84a90846119250cc15302f1285e28285f8942b0f842fa4a1389fe13824a5c94b0be9) (ReplayFast.packedGroup 6 0x2d4e1d183b48c67165c3194b51861210124d1c9a30e8d2d3e38282330ef12d363a3890b1365045608a84a69697131c2648666838705d40bc81c303e12d2639989ee8d870b7c16c86c2968f1a3c3ab4b4587e60f1a2b7c56f0ada01325a1c049008e162a5a0c27104e6013259fc15309c52cf64a4872e820304040924b3b82a615bc2b6820b041e039c02641f783ee1a4259cc2630abe184a59bc4c903ee1bf259ac10301692cce0b1817495a3196c568493b878e0f24075893a96630bb45674b2f801e00440194b2d8b4213d22fdc4010bf52cae17889b4965311dc3154b278732130a592c3a308352c8e04180a4964304b40c88182825f04bc0a04b1f953217f258ec5530b7d2c6e21c843b15012c663ab86d908312c5e3678762962b19e43514b13863a0b2c17a4b1187f6245a587c4bd09860dbc0944b0d87f61152585c65d16130fec2fd4b0793aa2c164b2867696071ccc2df4aef80e22bba580c07500f200fc25f4ac9850e24d62cc862c8aff15fc49a4455959201d403c845509852bfe22c83c6959301d403c84c084b307d412c8ac8919b0fe44664afd95f22bec33f84430ab2184257dc44504be185257cc25d15ef156c3094af5859a0d3c17a4af387460eca567c3f5078904c60988ace95e314144924aef80de170a576c9c3143e127a535c07114d52bae285895695d31b6438446a588621a92573c8a9098a22821c3c3870a8a16fa352c0b90835046e08d86850d492b960b484fa94fb00bc0148a7d0f612b8e280895695c30c643ee4adf84ba184c0c9824495bb0a2414388c6869318bc14382890c2a184424f8ab904ba0d2446a4adb8fa60034008800f0e092b661fe88cc94c710fc5314ad7801e1ca256ac6c9048d2b4e3b0870f09412b4628885f887030e042524acf8a56060a566c2ef09d12b2e17783c4959302641034ab988e62ae2563c82d0b2220ba562c2dd062d1c1e28389568ce31324263866a88f719c4383847a958722542c8889295830e941d3866a957f0c3c4754137826e061a55ec85f04fa212a55dc16706222aaa55cc367093d2ade16e84dc956b227c2c8889c9567215c2c8885895630b741dd4aaf874a132c3484aad82020b02555c011001a00d2554c533068e14e2553c4fd09c52a9618784fa8d1b03340de868c94af163c52b4aa38612141c550c5a109e52a7e2c888d2953b1b3c3b8494587fa251254dc3a5074e199a54cc4ff10a92a5e1c583ed093d26ee1f189ba800b0eac0024a498a820e2c5244a95871616442df4a9387ee17da548c50b10e12a3e26583a90df9125e3a588f912ae0dec0858496934326841ce4a8d845e2062545c8a7071621a2544c6f107652a1e3b4862a950b0bac1684a8386da0e72540c289050e235253fc0bd0d8529f61c583188fcf01c403684a48da71f9c008800d001e1b4a53dc6d90e3a26a42994a798e9a1bf43b44a77823619bc3524a758cfa1bfa4c9c993112d29ce44b842f111529ae1c4838311a9293619083230bad25ae051826904191f2e421854910811f162fa85ed0bde212a3dcc89b085e223a3dac101024d1eb60e681d1027105960b284fa8f53141c27947a5806e00cc1eb478b8e9a201a3c3c27f050a20da3bdc62f0e9a29323b3c7670eef22b42a488a48ee71d34422867710851d9e456875511491d6e2a484d48eab131426a47438e86229c2a4889e8e9b17c44b54023804a008c10747458e8a1d341f583f110211d3643283ef10151d1644b881907da21b23a1c5430aa622723a0c3c901d20f1239fc0b104351cf602480c68e7700dc01a84fa80331e1c00c47398efe1ce2394c7970e511c463ce87108e0b1dec38247018ef21c02369c78b0da5019e3bb80668063008401840678ee6019a008c01100cd003e0078066801b003403340198f6a006239cc7ad00311ca63e280188e231f2c00c47058f520062380c7a500311b4e3dc801880bb017400c405b80b6006201bc037003100d601a801880bf017c00c40338066006201ec6d300791ae636986b88d571b4c35540538e0a014a342c7290d0919be394866e800b1d1400246a78e8a1a9a34bc7450d2d1b963aa86e48d5b1d5435646918e9a1a42164c74d05911bf63ad873a8df71d6c37e46c98eb61b22347c7670d1d1b663b386fa8d9f1b6436740d78e22035a36dc7110e0117ae3a185ea8d471d042f546918e7a17aa347c7390bd51a2639f85ea85931b6c16440d78d46035a029c69100a51a163478052807b1a2401e46838d0600f2337c685007900163378004943b1314477446b8aa611aa4e4c5ed13911876008861c933b17c453549918c922642474c03711d1077e03781de823701b408d409b8036026a0eec06f03b904fe00e813e828300740a0438d80e20e321c7c071071d145e28b8a0c933301e450e456589fa1592013c02713391b5e28686d68743009c4cc42f7804e0bda1cfc07907410e7603c839c825301e41cf40a580460292053c023014d049603a8124807701d40944031806200ea093c075024d237e01b88de816b00cc05a42f3804e0bca054c023015107c603b81f085f3009c17c42f5804e0bd217dc02705f5055e012815681b301d406c48f7869e23da4d2c027134929c618884fa86e317541b885dc8e6b075c2e047238e6a1c8a35fc74d0d7d1c7e3ad871e94df0e6425f45698ace15a4026468b8d16))) (q (ReplayFast.packedGroup 6 0x1fbc281807700e6015c02a805902f205dc0a98163138a2b6a4fbc8d30fad248e1fb8923007f00fc3e749db9222252453349d382b608623cec01302661e721dfc2dd087e26aa01fc03f1006274c1df87d693a7274c36b87fa93a700fc225880293070a5410c448f849e0832225c235137e1f6a1dfc229045a1f6c49987fa80eb13142a08984807f276c3fd87cf00b2015c02a803f04662b6a01fc9db0ff617b4247898300aa015c02c803f0ffe0ca43f58075085e1b4c304803f0ffe1fcc2a484c513b61fec24785ed13a6261203ac92b13b61fec247803f0ffe185445e824f0fe60efc3a3890b08961f6c4ed87fb0bda0ca43f5807700ea015c02a8059057609ec31789df88de182436943bf93b627da01fc44b0fb62c344ed87fb06521fac1df87e307c2112c3ed826b007e17b431286010caa1fcc3fb820b098a150409d8984877f112c3ed826b007e2c6c5bc89df0c020b4c1df83ca96f3112c58687da9637112c3ed826b007e0f1416989df161b186c4fe49df807e0ca43f589db0ff6112c3ed805700aa016431286010c0619543f986d30fee11bc58349db92c6277c19487eb161a1ffc4ed843f0c221d74232867d15760ca43f583df05ba299e53383b2961b112c3ed8a118ca224c2339c6730c59112e22586d7142128c621f8610891f0ca42474a118f9e08d43fd438188e60e024edc5530fee141451849c18a9213144f384d7135b093c09d820a8fbf11bc4b8444b88961f3a263c5990b850ca619487df098e28443fd44c786521f7c3e7850f13810ca626387fb13b60ca2263c3290f9e1b5c225c2290fad10e603c80770a7e15244d685d68653112c3ed865d0ff62de4194432b887610e4340432988961f6c32588030cbe1fdc32e87fb0bda262c3a3890b00ea0ca403c84c70fc60fcc25d846d0c5618bc2cc859700aa015c02c8b7d0da61d24495828906561ffc22587db0c96200c32f87f70f3e01a43ba8b038d162be458d8b6488ab004c063444b898e1f8c1f984548653131c3f1844b06512c062248614944b076451246238a7e188a51cc485097527762a98a38898f1f3c19587ff00f201d402b805500b200fc26387fb07f612ec23f86d3086a0e8c4ee8922957728443ef497b8ed61da433e892b07661844169897a94af256c5b049dd86561ffc58686590fee28443ef83e70e2d131e3e783e9170a1fbc11a87db13ba200c2f684c7130527763258b00898f24ac4888949046a1f6c1f4803f06561ffc03c807700ea17b44ee87df098e17d429f85530e8e1fdc485865f097e295c2ec49dd86561ffc01f807500ae015402c83f915762df43fb86d30aa62dda263c2dd13722c0c309861109ba131c2648447033627725c2cb850f9e0fa401f832b0ffe01e403a805700aa01641278b89075a1f3c1198235045a1f4c3ed87d702a60abc39f879c971312fc580847f10061b4c2f68a3516c52e1e12b8612970b1f3c11987d302a6082a5c1c36506d616fa4ecc59113650cae4ec864f0655276658689d90ff52e062cc88c69183140c4604b7f8bda26ca5bec07900ea11fc25d44d985ba1362089c113094113662fa88dd09b119d633a83b496f7152426b4b7987e21f3a583c5ed160d26ae2a989aa8de7150c3794b77886a18425bac11912a12dce21f8a2c96e30e2c16e85bf167a1352580c48516012dbe29f85d696db07bc2ea4b6b8a8214c25b4c20f0416138c27280e706b606c402641b7836e24d25b2c6110c2a156412f867e969f074c15380630b7500161d480049693020c1e34b4182fe14e259dc5091667058427a49ed8aba27b2597c7d7001e003400887388e4b19540f785dc849313142a6817d0a6e0924367872496070f945b24abb8736197c2614aab803e007426e4561807a1c9c2b047018f9e003c008800d0e01045e08b8441094128960ed88d492af16c44ab4007800e2d024ffc007165d15fe003857e8adf001c2b74979800e2cea49dc0071275251e0038aba91db001c555405d800e017202dc00700b500ce003803280bf001c02f4035800e00d23d2c0070f4900de003803688c7001c2314585800e161222fc00708bd15a600385688f3b001c5124797800e251a137c00704dd1e4e00388ec809b001c0264571800e15c23bcc24f040d1cee581874e8e530d3c19e46d581ba031a0d1c0070e75061e0d18186803309ac00c402584d60af2010c0e5024d0066070820c80172d2436a400992f20eda003c02500160024003801900421ca41f487788033001c0058009003117262e484be8e0b14244ac406781660882022c1210585008e1ca85d2803300644ff872900462d3a012c0450f2e00863828021004a1434599404580ce1c140228021004a1e740b1816f02ea071428481f10f2617d23cec9bd0e091e4e38285ed137e1e72033c74700ce1e4c3828021004a142459940678e0a26f42de8b6912161c1413d829505220a4c3ce80670bda18b42c7816314e12da63828045004200940b189bd16d205ba078c0f101e618ba5b4c1c503e12d9e09084ba96cb0b744dc85e5076d2d8e21a861496c30e8c21a83b496bf10fc4e14b5d8d4e05025adc5910c592d66317893f08f52ac61f38ab096af16444734af78b361a2a131c26315ed2d5632a898693ff0fdc4ff477f888e1842382c77f0012001c0058779004608943824a3787d628da534c28914d1) (q (ReplayFast.packedGroup 6 0x2da61878311001a00da5a3c167001e16dc5384a8981c604924a3ca89168e087402a8493128d2d1e5448221168e05a45b2c49300812d1e5448221128f05a44a383da967716b422541f181d2029a0bac17702ea069c0f84a8995ee058c27d8311151215aa59ac04d05e20f12595c04901c204a425d4b1b9256296a581c50f09f12bfe0a6820e95ef16dc2dc856a95b720d451e88a495af0fcc41f495392a6128a565c59d15ed1c96284872484cf09a4133804c95772aec404822b100d2aee11a822d106d130e40a823510ad04062618101097106960d2818895130a6c26c432b828a082a11dc76b0ed21c7c348823b0a6506de2f687490e8e24ac4858ac906562a242cb8477036d2a261448b0286571d1c4858ac90e9224ac57c862f127e11e434588c706562d92535c32f11a900fe44b842b1115001e01f80068aff00fc2bf456f807e15ba4bcc03f12f124ee01f893a928f00fc4a3400f807e003a006c03f0019004601f801088c700fc2314585807e161222fc03f08bd15a601f85688f2f00fc3cb426f807e09ba474c03f11d11e4e01f8792806300fc01848df807e237a026c03f009915c601f857094cf141c2d48a63860e13e251fc5ff0c06223a51dc4c516f528ce0d681569433020c01983d305a20f0417d8049014d280601f816f11fa00c24ffc03f00222b5a4fec37706f627d24fbc03f02a62da24efc3e50be9273e25e84c106aa04a22e4c43f1179171e2e385c8898f00fc10e84f7098e13d24b3c9670b7d272e04180b4938b00fc22b845b0099263601f82ef15961384272874106ba06bc026433d86e60b3c19e48fd8a1e23f24a7c0b104411eb60a387ac8da7040c369492381c20492476c4fd09e90c1618283d2900708b440f47ff8cbe2db23fdc1d702ed1fde28f85dc8fe707b416247ef821a12fa3f5c03f0baa174c0f6839908be09bc31247e3815e016a3edc28503f208523ebc9b312e62e1a3e9c75d08ca13523e7c15d02e91e8605780c5011112761fd83d2836b05a427a4191850a035e37e87690c69024621f88bd0ebe1c8c47388e10eae1b64399875d08ca1d842a484c51356278c26b85bf0b820b640968191070606d453588c70dca2b043358335017a0244352825f093a035a3cfcb870eeb25cc4fd459f92161b64317862b083206fc1b4859e8eb713143ad46d7968e1842369c087018d19d6410881f0c9b08a4402463f85ba0f7c326456b807e00344ff456594c621d421a888289b3057c10c44c78212237a225c1d1008110e605983d4808300fc020432994c618420e4c3e509b1046e036811a836f17b431541a3898a2daa0c3c577165504de26289ca826b16ac59d413187e62bfa03cc193026101de0e4813680e704d40c34069810e2cd202cc98d00af00fc0068011001e068a02ac03f129d010600788ec807f27143fd8abb00821fec01f8a190fa500fe01f87da8087145459f4041940200fe0208043062600fc179892300d100fe19487eb007e1fbc02082eb0fc60f7c039880300d20b4c02b805500b201dc32d86510fee1ffc1c58675087e150c3f986090da60e8c544855a80ef00fc3f78a5500d101ce01f87ef00d201e403b86450bfe18143ff87f30cea14fc2a18a3f0fed01a603987ff0cea01a426380730ffe19d40db806880e701a431f87fa80d3200c03987d308961fdc034865513f901a6401844b0fee1fec2f683290fd60fac3cf80690eea1ffc33a85f50e921d1c495890b0aca1fcc2a785510872238c315847315f62a0221cc6750b1e10e22b2c80308961fdc01f85650fdd156e237842f093d112e3fd85ed06521fac1f5805700aa01641c5898b0e8e25044858a670ffe277c33a407386521fac3fd83eb00e61ffc31f8803089615ac3fb855b131515ae3ff803f0fde01e403b86551475156e3a3890b0ffe18fc56d444b86521fac1f5853f0fae15ac3fb87f30716262c2c8873a80e719d4039844b098f1fdc32489ce889719d40dbc5430c0a1fca039c3290fd61fec33a83eb0f3e01a43ba88030bda17d43a4874f0e8e25044958733121629b403987f7071615642ad8b0d163619fc23a868b036e131a039c7fb06521fac1f588030bda17d43a3890b0cea14fc01f87ef00f201dc28a85d70b1e01cc4fb40418f4200fc3f780410086138429f87d70ad61fdc3f985890dae1fec225874f0e661f3a36bc05700aa016436b803f147a1fba3e7c3290fd62a54519456b807e1fbc29f856b0f9d029600980a48faf00fc3f7853f0aea1f3e33a87fe88970ca43f583eb0bea262c2f788030fae112c3e749df8a8615642ad87f313be2c6e19487eb0ed62c342f6870d0f3e01a43ba8a2f094a18ac34080f117012c362f684730b2e18aa56dc8030bda299e30085ff10060ca43f5805700aa01643f9867708de180c36947a1807e140c3f746758f4219d450c87fa8ceb1e8453387e306521fac21f83e1161a1d7433e894115b6022c33a4adb807e1fbc51ac153041d1f6e3ed822f0f9d1e8651a805900ae015436bcadb0dae1e843eb4a359636016402b805515b6299c3f183290fd61fec1f08a3506521fac5338b5f0fc501ce01f87ef00ee01cc28186f69637178402c805700aa2b6c53387e306521fac21f87cf137619f43ae8b0d94ce1f8c1948a310fd5286601f87ef0a3201dc0398a1894cf00fc3f78503138a24943fd49c5807e) (ReplayFast.packedGroup 6 0x1f6c3d2c74317411096427822b10750c760e587a5020a0c74191842507a51e9658389a5084e05943d24bab891a00425d2c8a5110222b443888b91166226c26283be8f4b04342468011001a0bdc19187a4972319542ec49d5914a22b44ea88b2964f02145934b07839e074c0e584fa8e7b1d0c30944df8ece22e218ec2f705f6005439e42f98092012c13b41cb863a0b2c17b416585f227d400781cb00aa059426f813893eb043408284270c1223da0b2c60903a627d418e816493eb0be447b860703a6018400b801305a60bd402489f5018e109c236816507a214345834aff8e862bfc4514b078c0604ec0e7827b0a12051410e8b91165e18bc3b5876908ca24ac5d188b5114622ac58388b097471d0c26e861304b620aa5c8c8b71096089c41a4b2f807217c44234aff9156150445849fd90be08ac42549f593ea0434082842693eb003c02a81cb02710be617c860715fe0c8c18e806300ca0a9c0318013078e2c9c4fa89fd06ea109a593c0db018d2bfe03180650c0e0a9c57f84df00ca018c009860902ce04e44fe8189008e031c213837306ea27d257fc063002e004c17a8049069e031c246842695af228c56b88b092d307d44b44ad793aa22aa004c0090be9296642c882f130308bc40b42f985f201940318607054e137c03280170c1214040b382f30272012c0c4495792ae21da17cc06500c62694009801705f201240638607054e27f4213495f930218ba4abc43f112122ee45888b9116a22ac58388a28fb71f6c45a47cf8f9e20c23edc23110b91f3e45d881e8e6b0d4c17947118be21f6a368c6071172182445588b10b2221bc01c86d10ed625044c583f110351b4630388b90c5a234c13d89bd109117be024804b04f117b611a823310be25ac41a45138a26257a2d8c65f164d11ae01c855313090a3e14882c2822307bc284817680731c442f78038815f05143e7405386a604a201cc7ab0faa178c01c8ba50bda2114425846b015e20ec3a588390da203bc2d888490e6a0fac5d1838b05520a6430288430a86181c41e8a5b085e1d7c3ab87610e661b1c38789ef0b7e127c25381d70372164c14781110576014c12786b7048a05f40ee4735807217b4425846b015e20ec5d286d100c61d2c41f8ad7123603f44e7864b15751b465d288450bda212c01c846b015e20ec59783110da217fc42483db175e21042a987350eba296c52c4735974a21142f6884b007211ac59783110bfe21241ed8baf1082154c4e588070bbe119426b82330276083c40f446b8926125459740af807211ac1888b2f0bda212c0578299157502be057846b06122e94422803906222cbc1d685ed109617cc2d8884915760f543028607108620f42a184350c221d7c39984050c96048431d82c30b1e1cd22d8c5ed0bfe212a057c5ed109602bc2ff8848815f00e42358311165e02bc18783cf0f4a040c184883907ca2e9442285ed109617842ef8b910e2e21044ab83b50dde19f40ae871d0eba16c45d64957900e022c04b8aff103d11ae1e983db174a21142f6884b0bfe2124235884107ba17843d587d50efa2e4438b883907f220fc2878957108613cc2c78af701de02425c8c43514b3181c41e446b8bda212c1ed8baf08d62e4452c45b18b1e16c44218543145a14c42148435065a109c41e4b9182ba2e4252cc5ed109617fc1ee8ba50bc200cc5d585b10a06210c42488450c0e20f421a86f305a6139427082d102a229625d7caf71757140c2794b83812e207a368c7110bda17bc425883f090a2b5c1e9446b815e0f6a01cc71115762eac2f685ef0e22212c2dc8039175e20fa01cc71102c217b42f7884b0b7213ec17e8ba5108a2eb442085ff1092154c0f18b031072181c41e85df085e296c1c583eb08d61d7409d86e1063200e40b7428f81f22e0c02986d1051d2ebe242864b0c752eb628184f494ff02e453f4bab8bde1c442f6884b052e2aea581c30916052e962f787110bda212c5d2883717562dac4c88299165e14244be4bab8bde1c442f6884b092a124c09a8b2e96cb12545b24ba98e9623e424a84930ad52e9e2f08714974b0aa45d1c71115752636280898c972705a41108b9307a205925d0c25b136e2c5e58b8246973f10ac4dd4b9d84b629924a3c3f506091c464a387109737078c0b74a638b6e298a5ccc16311f92e5e187803697272e4c110894f15ee2a940194b9587d20f944054b93853a019a5c8c50309ed2df6188829305222df25c7cb8b10691c462f6881d0bda1c445c6c23310692e2e119881c970b058c28484c7898e26f250cc4630c491c4650c871107a22552388c9bd02c617b44a38a19170a13ec086837b03a600340088710970b28640b38955137a0f445c284fa97130f4410e4b8586f604340e9800e943317b44a3881d137a28641888b81170928662f68947103a28645c2c23510bd2de605883da9433251c2f689bd05262de44598b81052209ec0b18955016223f426384fb0a06163c5bd8375115a286402f8145140204e40f48188943317b4452854110e20aa4400879b0bc6005c1688a1905a6263c4ea88b90e26235c4a4871d0d8e1d7c39788e715be184c1c385c102fe097c3364b8185260154148856b04392df60078b6896f30f6c10b8b7909f52dee2da85b30ad52de62d485ab0ad5251e4a3829d0166086a353c6a70d052dae2d386490c75)))) (q (q (ReplayFast.packedGroup 6 0x206c42e822f106513ae27588a497f70b74438496792ce18424b0c2dd041a082c045813b12c127064a4892b13812c5e0fc8257170e09f458b4bf986ea0cfa5fbc8930232205206ec1ad01ba01325fac83f1076207c4dd880697e70de41ba82d100bd2fc617d86110c2a154c12b885897df07a415d4bed852e18ea5f5c5af0ad516b608188aa853f018c03285ad053e18ea5f4cb9d12ae040c2a48b87109e172442949ff824612fa374c86f13fe1ba25f3c93910a52f961f783e910e92f8e0d681a902dd2f8607080e304192ab60868aac97bf07d4347426d84da18925eec14f02dd2f6e038806d094d2f660f7865f04ce0af25ebc4430aba18424f2c3bb076602644f2455f8abe09743094bd5967219fa5e9c9c310512f4607b847a8dd324e4426438f8dd20e3a580c53f09ad09961328b0085bf0b7c2ae84d488470fcc1e2423b8ed208ec2114b95972a20341f88860979f2e0410d4bcd9366213a06cc0d90be92f264698844978f1c8c3b64bc182a625e42734abd84b607d412249ff90de218421f886492eb16b42ec44bb92ea18b2180c30105a1108e4958a64856f12e415b84ba839700344ff40d9979a0f845e340578846036402b82cb0a06072a3c3c78715792c9e43a838b10c12c1625b82c08847108c06c46d5964e1b5410640d98a1a036226fcaff09be22c245dc37b0b75198641f843f1075137e455886f10fe228c5e4889882072f0444940d980ae036426f82cd002a0b2c1ed8103137a02d226fc60300ae036430386090a12140c23f850f0cc20b4c23688bb15fe0b2c26f848d092200440b084fb0b1e071c58289bd0bd92c163158b050ed224ac15e824f0e792f3643083eb10e92c161698745160a17d43a48747129224ac48586130c5e28843aa84ec979715045e4c4c50b222dc2582c8a9114222bc2a088a9114222bc582875492e321544b88840978f0f94432436f86de0dec2ec4bc590ae25c44214a278cee16445134bbf977e21ea5e1c8550a92215a5e0c43f10f1015e2868056977f22c421f88948eeb1dd449c4bbd864618525ddc6150c2228842a1893910b12ee613f884c976f150c2e04087810e00ca02bc50300ad040e0858102976b22e442f82a1170d040e08184269767096c469881e843f00cc01a821e960f091407a80be95eb170c0cc85be934b092c12381bb03052596353813e8f9f002406a8a428f6b07e442340578c06015a368c0830065089e1138233100d13ae469884086fb050c09c42f7818a016a0eac553136d015e3048056818f16e40b084fa80af142406c805706b2143c17a405785ee015c28780c681f7053c10540c785ea0d4c1f98af501f5015e287860705a60bd406384df08da01243308491091a015c4de89650f6a2aec0f182c2818f0bd402482d30c0e137c57a866105ee0df421386d307aa0f741e080c6831726dc41440c780921b4c05b804b07b613bc27583110da22c1c2f789a5018e004c062800d031607540f187870f9d031e0638b9700c2062409c49a5827605b44d282bd06450bde28782f681f711fc07d4bb184b6092a5d7c2851075259645088a9116a211c2a4874d12ca1d525d1c89710320f8c43e47a5850a211a26fc871116e137c44d803911ae0fac5d140fb884e12ec07d87a489db09fc42a437d95ea0bd4213804906a61b4c1108a4b09de13b40b4803506fa03140064bab84fe21725d1c74f0be92e7617d8615117a28825c4c841044e20aa51bc8ad10e2226c45988b7146e22e25a7c1090ad52d26421854310892c4e0e2816e93eb270c4178a2d1059036628180d8854f018c15343a182120414044805a8647096c12b882085f724e442a41cb86460d6417d83bd07a503661d0810d01b2072c1de83591626123402a83d70ad6074c4fa4ac784ce08324facb1309f50e8606c81cb077a0d6458983d2854f019415341cf83da2e420e5c0d90742072c4fa810d039e2eaa4bbc9770e25073e0e781d309f527d606c835903960bec191c32307a5036630480d893ab210411688128fb722a445a88af173a20c2034c06907b50c7618e88b88bdb00e459788b680af16ec02b434f958e20d206cc50301b10bce1a782cd05e50c7645688b3173a20d2150c8ad0a8622ca0b2c1f504a2091a06cc603063a1f6c0b28607054214242f682a701b211fc28687db0bda0a9c23681cf169e2e243ed85ed054e0b4c4ea82e500ba2d2447c49d591760a9c0e281cf04f62754597862f0ed61da4232892b13ea2e8c09d803102dd27d61e389cb01422e5c1eb49d5913621c445b89d507d623743e245ed975e17b24bfc3f312fd1e964fa84268bdb0a443ed827b12fe1d2c5b483dd07ee2bd41ed8163084e1b4c27d80b712d6163c3d285ed0c5a1dac3b48941125617d445088a9116a22bc4188541136d17b645b85ed10391e962f18039116a1e944184baf891a2e025d0cb690ad60f5a4bfc3d506170f4c2b580b1061600da150c6070fb60a9415081d3039e25fc06c4b89879a13ea4facb27078d25fe5c484fa8fb7018c4fa40d98c0e0c740b2806500c2074c0e781c511ee109c59383c70a121f6c14883f311ee109c59383c712fe0c8c1ee82d30cc213ec16582f501b21b4458385ef05892c1e106820f049e04ec4d246d18da222d24d2c7430e7a1d74232894109ba1f1445047db854213ec1658037010e08723e7c7cf03ea) (q (ReplayFast.packedGroup 6 0x1d743ab82570cfa242c36385ad080e19f413f887511221fa43dd83dd07fa266c4658ba70bd226cc49f8245037a30122d6c87511060ff41d188ca891f22e4237888c85f72784578850514460f741b588f511fe0bec43a884f10fe123c40642fb983a27842828a2307ba307c1b588f511fe16b417d88531122226c4cd8be70eba1dd433e8ba685f7141447f8c1d11ea0dac5118c1f13c216b41ee82fb10be2074247c1190942291c38542fb8a0a23fc60e88f506d6288c60f89e10b5a0bec377867d12161d7430a874d18c232b217dc50511fe307447a836b1446307c4f08af10b5a0f741fe82fb07761dec04587691256123c30a42fb85f60b74426880b15a61ba217dc85510262b4c17d477b87661784317827b137a1dea2d6c3dd1132217445c88a307fa206c437811909421c34384867d12162e9c4fd45378f7222e21b5c50518c223d460e850511fe307c2fe89e107ee327c65a8cb706d614dc3048be88a6f1d5c485874d1962226a1b5c957193e101c214846d01ba109c304832d0b5a2fa426285490ebe1c8c470853719620dac0bf87bb0fd22f446394cb791ea278428285fd07ee32d447f881b0452217265ac6611091283e08c83a3127222043ae87610cfa1c3c1d984a717f60dfc507495190362174424887f1172223408c83e308de25443ef4cb384522122658c43f180d232e43a88cb193a0eca657c53f0c2532b641b825710911f2e3e588488eef1ddc45c4cab910a22342a4888699532d841db8ca790de0b744514281907a0a04428461790ba10d442743c184ae185a1d0c3c10741329624284b8802b0f5c1e9810b002902d607d804c802b272c05a83c7002a118417a4ca38c0222b2650c22310bd144e2ba8512807f00fc43e4c9f8aca223444c842b10fd3276615886507ce204264dc50d18c113ae62884ea867f0dcc19f4c9992b2230414988de8afb15f40264c9784d6082a5f7c26717de013264ac16103c605da649c50109c10c8627083710bba0c844d04c918746223a48bc87111020f741f283df116e245c44d4c8f8c0e12341e68c48991b08b44084c8b98c61daa376c84b045a2072355c90d142904fe1c6813f0d561bb25fdc88117f622922b5cc7510f901062b5804104391dfe2818b3e8ab315643bf46b983ba1ae43764c098c9a20dc33acc091041193632686749913216c4238229103114d638f8534990f13f42794c85842e13ea5f2cbe5101a0f844084c83909e2094117880c98fb00e42628c7c990302fc1254c7f83b6151c2e04bad82c62eb263ec6fd18f71d242fa4c798232202a63bc15d1239002616e800898eb21b416e88a0919721d4465889098e7226441f889310a622442a48b1696a32d441ea47938f2605440264279870e2ffa0d8c2530d01038e15e82c304ce06c4071827898e310fc5de4c6f898a2f7a610c50f184131b643589b9113d31ae593887a984f309c43a4a6382c6298a401c2271006201261fc501187d31a6458825b105d070645584c5114501ce0e0807298cf07ac0a781788297052c2714c658eba318e4a085f48e77150439d85f4984b22a44508549116930860b084f8859f0b3c279444b984a112c6104b338b6a2cca630c163098d317e32785f698bb0dcc1678c4098b714fc2708afe9827131460943bf877e210262cc99f001d315e1c5896686ef0ddc1bd84f298ab220445988ad114a04dc4384c45988a21ea24ec3110939314e435859110d1314655a88a4989f310402a88df09e92f1e0e985ba806f16442a084c50a622f1c3164035806a00dc27b4c439126229c621889c989b05840f18170989717944d54c4989ee13cc0e885ba988f14340b084f6988b164443c4ac39586226a60ac84f10aa215c2628c14988718fc4344c4189ee112c279437386ea0dcc279491d89ea0de427b464d8c9a247261fc4e5035e138261ec097040d30ee3c687bd0fda235261cc03700660f6a61bc8331092089440d4a178cb6285a61ac3fd0a4107960f2815f02ed30ce2a4882c986302cc2b54c2f8c2a184c2d6854912ad30b60f281769187230c26d4c2b985621841f1880a98570f7c1f6880c9853214c408822f1051301e4278c071019309e448889510ca04dc4494c25808205d260ac859182a2152611c15109c530860e38176983f190450b4c1d8a3227da60dc4e700ae138a5ffc38b144a170a0ecc1d90b8129e60fc8a7895a704645694bdd97fe21524ccc5db133217525c9c95b0c212cae4b9874c923b08bc403423b8a8608ea2dcc29b0b711f9e01c891c86931f9c1a442e195560b8206cc03901b11f3e01c87ce8b7316e45c9400980720022074c0e91655261601c8984948b00e45224a438072290a4efc03913bd1fae32f87ea80eb00e403a49dd807227720e4c039039115f60f48bdc839f15f40e74bb183ea2ec25cfc3a3173d285601c8a148beb00e42fa464d85521932394c29109b10b3616687289833077c1554c1780fa269254ec84d104608bc405416584fe26cc54e8164982b214c42b884d182715045b84c118bba0dc41ce4c0f856a05e2606c35909c1302e32285f88c9b1934604c223044a2022603c2291075300e1df85e50e2d0be642f8c0310690376042820d041e0be406e40db835a0132042c08501b6029a602cbd1048d23662f488d90419300e117881c980320ac5ffc22f10252c5658a83b297fb) (ReplayFast.packedGroup 6 0x25e40d7858c8deb184445c42ab86ae0d4429f82690ade182428685f9055e26f412785fd07ba19743228c9f07fa00c405a813b05561c54129878b0dea265423788748f17219423788708e2b2294448846f11091bd612982dd07460ecc37a88d7156d0aae15588b3103a223c44088711136087c45242ab993e0aac3c587ad0c261d743b0867d0e1e1d3441e884110721c541d1883a8e2b232c24f871518d51eb6458886f1146223443f821f11310aae3b587690cfa24ac30982ab10fd1e36555878c8f5322c4444887b16c210d44f946898b6616d4020461b972e13cc5f98c488ae313d448e85ba86af0d441ab816312aa26f44c78b7d00ba02c435980a709f616cc5c282a286af09ac1a883570ae2142428186010546029c10645718c360d441358601041a27dc05382a317c224621abc61b142209ac1a8853f0026263c105809d010606bc2b88797009a0d5c1ae85ff0d121ea4032806103c6313c15e47a98f520ddc45d804109ea05ac55647a987b614ec3d48b688d13180c50885ed02a604ec135850f02da0af413d8689172a1dec3a487471292242c275898509ba131443482dd10f11a2610187f90f2a228440c88471152222c43e886d07ce13140fc86888ef72e542fa4763907a10ac41f4753908a08b440b453b96a20f6a086c10d0ea50d4602f835b06a20d743bd853b04d6082c0a287628f53195c09087ef057d1dd62c888ae8b0722144438075111114ee02f835b06ba1dec51e877502ba051409c87990a76160a3ccc50903de05c23bdc0a107951dd602f835b06a21d8e3b1805a816b143460785f880bb2e044de405b80b6017202fc96b04ce02d202ec05f00ba01023b1cb9705a101de2d0804b0ace175c1a6853d00ee2cb23adc1630a122cb239cc87d086a222a380c5ab0b520102063c309018e2ea2183c3070f511be6249849506121ba661080408983169c383429f8c8e121431d40e58736121414f8ca509820184072429f87360fe4242829f07aa130407e8040808715d40214689874628744b082dd0d121a442a5854d049e2c5446b86cb048a10dc478812d12c91b5e1d186d6853b0a6c14e8a6300811ace5d681df02c6230446f810904391a361f585f48c67146463041bf8c5606fc31746298a32302a2d6c38b085e259a2abc3fb18bd136e14e8040887b0d6c1e243d985ba202a1e0c6f10769087e2158a9703971bc44e840358aa6296a008c11907da129a007ca5f10ed0036008800f001a00d413d8285043e1ce201ac03503960f642fa874712160f02020c011001e003421e80410e7110f601a843d039506860d0817282372ae408d84a0887b08b438040358a1a0044006800f00690f661ee800f17410f461ff890e878300e4008800f001a18bc2368c38870b226464f895087030fe41ec436b86a60d6425f42fb910210fc45c42ab994e2bcc446428187a2042c620425586ee310408583d684a71f943db87890a1a17f461a8199101e0f741fd83f710c622244418873193620f4155888f0be2092448188510502046412a8441087a094c00542558fca1edc3c48254855714342fc8c3510c6066444485fd07f60fdc1ee863d0491094e1c587e50f6e1e243b5876d0ede1b84399870f0c7e0e0425282fd08ea275c5ff400b84fe18cc5348ac9144a1a2c33f82530aae002c155425587160b744a684a7012a1c3438587090cfa276c4858ba70aae15543198a6915922352124c87305ba223464f8c4b0e2d077e460830f02c6140c48e8bad129e00d452587ad1861075e25c84c101cb039409241c18fca181c400419986d623d460e850511fe288c60f89e107ba2bc417d85ad0332123c1fe80310eea0704237880f03ae21420e0c85f111e283c40e41998a0a23fc60e88f506d6288c60f89e115e20bec2d683fd00621dd430481990eee22b442f88a5117220744388bfb078213143ae84650cfa136c558813b0116083a0ccc6090a0a23fc1b58c1f13c22bc460e88f514460bec2d683fd00621dd42de847508e61a3442e88a3103621bc65381c111562eac08c819903be09545d5881b10ba1f1c3fe83dd174e2ac41d989b3049217a43b488c70d9205fc12242558dde1be4485867b11a60aac374884883bf0f74127820d01160eec377890b11a61d6a0ccc85d103604645d5886f0f8e1e643fe847308ea0f74314859d1596231c3598249129a0eec1c286f50df2235c33d8199055606c612a81b08333077c0cc819509b5092634e885d103604645d587c70f321ff420383dd011e025405f8249162a07e43adcc611091092637285e9074a2b040c0824d0d9a1c3c25383850d020cd412982488d1b2784304850511fe0dac60f8af1183a23d451182fb0b5a0ff40188775173a1d74232868d10aa213442b82dd0eb51a364f0850511fe307447a836b1446307c57882fb0b5a11cc23a83fd00621dd420383dd127209fc12b875d0eae1d8433e890b0d8e1c3c5ed81d70f46204c40582dd174e0ecc1dd89b30bd20e9c123868d0489075e60e89e115e214141b589390ec619ec3b0870f0eae242c3ae867d08ca095c13f88ff183e23d451182fb0b5a0ff4018877507ba046411484a705560dfc0eb86f7108220e40bc82dd174e04ec1d989b30bca163c5b784da8eeb213c440887f180e203449c827f04ae04643b1867b05561ba60b187fa8b5b214c44d889917ce))) (q (ReplayFast.packedGroup 6 0x7d4417898f04d6082c09d8209014e180455581f90a7e06bc42281530106227c2c3835b078a0f744c240a783ea20bc4c7808b115e2254120887b05461d2448880a7085609a2151c895115e090450a887a84832254457881707de17d412082698c062222120c74712161d2437d8895115e07d4417826b102e0fbc4c78601114e02842ff88b3041604ec2f185e90bce11bc3f389c9048210842928985113e0ce43b9420983ea20bc135820904d203ec231426990f607d4417898f0852022c4578895014e24443a48a14814f17a41f083b481070a8c053808312a9082613581f18416071e0a7845e8353179430883af09a905de2818357167d055e05d88d481cf0c3c3f740c58c122222054c2690575021601c88af116617c464d884480d31364020404b9202003a009c6f7056226f2007c013142e003c023cc9b1811004e009800f016a005e3018aff0c0e199452c82f917fa25145f4875d0ebe11943998c27153a0e2c2df834f0f5a08bc5594013802e1434034804b002605e462680310082124456c40138026003c2868157008e02a461a8031192a1e84020404b802e1434246831115b212745bc804a80d3078c498865d05720ac400b850d0c0e326c4b18c35191e012c6248041079e0314087404b8c0e180c5d2833f0be2137c57f831106e613cc034858f084e10a43c540178c0e012c00b850d172e297c62384f702c6142a025c05b11ca0c24303850d18ee057427a85bb038e00c40bb400f8a1a06644b18c8f001e012c3018607033214342fc80b50cca021421381f10352005c56383590c35012e0cc850d0c0e0b3c0258049014e06a2042c00f010a039c0d4c8bf00b5039e007850d0332181c00b86d500c62e5c62440b587f6258a025c60706760b3a007c96307f6180c0cc8607001e30d45d2400f809608340418955001e066461a833e801f012c106808312aa022c4b18199186a0f743018aff09be003c3ae876b0c22234c5df85910205003e30184df15fe181c2328c27016a1da449586111462003c5df40b588ca309c33e82850be213ac3b988d308da31141ed843f07760bf416e863f10d5012e3018607033214342fc866500962bfc1278209056a0abc4de8c35174a00c426f81770c2605643ae87570d8a1b1c19f8a510e2202dc515404b8096180c105820f01ce09dc05a8c350061012e4b1850d0bf2066430386030096053c1058267035219940bc84030061008616282bd01fe008219fca571085003e007833e953307e452bc8411076211441f8bcb10711b8650785808c7f11943708c27188618fc5ad85f110710cfe43d888118d620ec6228a28859f295c167833e94bf0c3c2794a5786ea16ec5fc806118b909d607381ad041209d21dfc5df0be220e442283bf1091273e59e84d69337159452b82609297018c0908487139d22ee458885d10362264008886e8c9b266c440461d82ba23f2285c8bb0b76018c30e417594be14644f0817509ee24a462388c10a1600c430081ab0c9a2a620bacb190a320c444a58309006227840ba4b198612240428c830f11d6054c0b189311206247c300863d0c9a2c62595c22510792c664f088371632217c3b48ab311a52a662c789e111760f4c4808b190ed22a6459548bb96ca22ea595c85f106e17c45274a99899e18f454c85f8963324441fd885307fa213440483dd109e180c42883a3173e10ac41083b3076a2744169808b10aa2a64270857f04e60832584c85d109e31c44294a6b866229aa351c1f50d4529d653a841895a711741374a85875a0b741ec8863173e208a085c1e7172100561e983d7002a042c4e583c893232ebc44040ad845e203a044c08900b500ce056803292ef3244440450b87fa142c1848ad906f61fba2c5c28512ed15a61ae81af0ad216142c5496b852a25ac2448b6a92d712144c8428f83ce0a3a1ecc3d910190ce64b58155029a013402d8b97150a0ce402e4ac189b230c2556c86b10d22ee45ad49eb88b227aa523c24d148e107a555c26b0387195c31241ab82a61dfc0bc81ab02a6070a544cc79109929c6174804c949721645ba89fa813b027402d473586361cd2244c4891495190e3218b0894c7004408c84090949297e3288a549497122c0204a478db61b32166c225103901ce2e985d5072a0b34039853c8b4b168c2d28040944b2c643084a238b6629c2507c42b147d27fe0318065054916062c089f3986a21c22c0c31310be00c440e80110e1a19f42c088a513a228fa2c0c8350b7a13fc3bf81530b02070a4cdc42b111d25e6480888092a321ac4e8889e892b1254020494f9136217c459801187160042487c70f152d23fe04f805a8897295c5bb437d97c2049a19ec42f1632296a193c65f13fd0c0e304833d0a7906861568a8882eb05d4030844a8287050c0d0837c85cb0c0c172832691e3121c5b348df861e1fee1e984830fdf0f5c14083d28fcb271459a47b98146116c1e347ad903a164440a478b850a12ea2b6cbe517450956155850f07ba15b412a83d28c8b0ddc620458d8a0627da2b6c30905572e5440c887d07ce21b2129c2ab0c1214342fe83dd0bf21974322835706a216342b68c9f0a1a14fc1068c610116094c439887f110221d441d86110e2b11bc5954253993e094c1d183b50dde19f4485875d0dea184444c884908de1d32129c2531109163615583570416) (q (ReplayFast.packedGroup 6 0x21c41f5838b0bea1d3c39986e301e6297418a45f9917222dc2fc875d0c2117e644d89410bf20bbc34688708bf3250444d8a151101157645b855d1135164e2fa855d87de20722adc4c903fe1a3a2abc85f116e11f611a881c8807058c0b843438a6e185445c42df8aba1cac16f43378aa618443ab890b0eba19f4315862f037e165c07a88c70dca100c1a182d9066d100e4d583b900fa19c21e6c97316ed0ae64e18834824f0e6422b810081e722cc4f8889a802f005c48f83fb01e6005c48f88b919361f2a00bc0170eba119445688b3114a30d4438813712f103ce0798978802f005c4bc408f8ca209ac15e82c501fe00640934017915a005c04780f3915a22cc00980f302ea2292079c89b182627ca047c89b11662dcc45c4017875a03cc00b88b9111e25dc2ab84ff1166004c04788a4853b0f9c2ad408f915a2a442628541075a20043cd87c9062604dc16e89170e261c6c334871d0cf2239c0d183b302fa06041a28333086e19fc333808f103903ce3068b0b1769027626c82190436100c020403b853a26f200bc6070c0622e2009c0170a1a2834493850d124a005c481803b0026302c5d2403b8a1a24942c7850d002e240c4938ae3099e0ae400982b5181622b43e4880110e22b0c45c82af103a22042ca8593071628b43ae87610cfa1c3c4fc84a701e61a14381847d07462e7c37982d315b5005e286858f002e2b8c0188bad0356302200bc50d0bfa14342c784f3079e0fec57589250076005c04e83fb0572004c28688ad103a3144561864f0dc1027628685f90c6e086c604403b8a1a17e42c784f3079e2bac52f83cd07f613d449282030f3a1b842ff80dd0112027401d87a88dc30fec28689250572004c4408ba50dc22b0a3d4c637021e05845b4478f922219f4385875d0c2222ea327c541098a21c41f68925110225dc2adc09712290d3e37c874a8573004c286881711660d3c4178c0b05710d3e28685fd07ba004c4598643112a302c10f88b10c0e2224217892507fa21ec1d18bbb0eba19f41da88e5011628d219fc817108a08a442c421f8c7a17e2009c50d124a1434009821f1162240c30188f30c4e021440b8c450bf217f432783dd158610ac2378a4a843f004c313821f069e0cfc4228225102d0cfe4808c450026205c313821f069e025c306858f18d2258c5d683dd15fe012c3d4421f8a1a27dc00988a70c4e31442628c9b120231140428817186a314c1f382dd0096258c47983fb04820e8c54c8b148027164400980b51125004e2c8862700260d3c3d68c9b044a210a009c90f1566164410f88ab0a1a163c2fe83dd186a2a2c009855b110e012c51e892902a60b2c19f88ea802716443f885990f7e165c10f88ab121e2acc2868c35006217e400988430e12242c4ce868b0e1624ac3c78afc921f189c10f8499055217de3328930843f1434492860311e631145088ab30b22189c3d6821f0c9e2b0c5fb846f08560f8c25087091216326c5e2421f8c4e1eb4622850d0bee180c479862707f625145618c5308de087c0ba8ab491e722242c8888691cb10ac4a847f7885e1844237890f0ec11f2e1fb83fd0c1a20745d2884b09fe08944fb88348f4320fc44d8ac311a5198616e875484830fdc1fd824084d3018c0598bce848315943c58241142e30a421f8c82848318342b2878b055e326c33082850be22efc3d085650096040c2a18b5b048225cc13447a18c1215923c5cc1d001f182400747778b22068a141c2830d162b2c5944743841e055449d820c8003026c0008c168e7f24bc2fa472983a62d3a36ac553170d190624189468873121c21c4495892612522a4c65f03de14761cd87f689130e54320429583de0a5439486d5091208640908b3a89f314742a4860d09f2309447a87428a3b18343a184f9184a14743c5448b891626ba27cc60d09f21f2c116873e89f3058c27c83110eee0104059821c8eef13e43a181690eee239410e47778a121d0a27cc7770e8614240b184f88eef1d0c38080b312a90c7e0b18a670a0e26f44aa810900821c040e281e518420c7c2eb46418c9225d228ec51d11e62f0a28ec60d0c821ddc3a1851d0a7e07bc32d89970bba2a4c1ee837f0f42003c21f8cab08de2bb2320c7430c82147429f88f31786169c5b648f3845e1cfa011c65f0e02008c47949af85322daa4cdc65f0906121c479c7010082079c2ea48e5861e0c440598c59016123560a287988a9322442a488928f4321e42a488768f170664619882a8e7f20542a488128913122431d463f890618fa36ac64b135d18fe1f9831107a50d661ac82f4850711e4141862e8c37025c4cd45bb84f6077a2d9c3df1805142e20088f289ef2ef43088bf109bf054c29f851909c5127604580888807059c01940f188ea03c4250411388ea044a151c50305450ebe1ad858886e7048425f433f86a22cfa19cc30907f21fea17dc03301820222094c12906da120c1e942f991320e2c45842538be229e2050c19904a5016e050805a8183030402d40b18162016a03dc07b00b50b3e406880f16c6206a15dc61710a1038622d8b4501c22c3a15cc22f10b10ad66158c9d10e90ac60a68138855f0bec44d42a39932077a134c9b714622092120c82910220894359883e80b32ccc02c42098466206a053c73f13a6016a04fc05b013e2d1202cc0410b660162041c8af0bce) (ReplayFast.packedGroup 6 0x1b240fa8b39166e19bc34386a10d321ac400089a5086a013a068c079018a020614c88ae80f3031423386c90d7a24ac12d81f5136e18545328263069602041d68079080e10ec06882070036022c33786870d321ac40008233091229ca068c92b018a26dc2a9853f0276034401c83151141034603c86c91256096c53282630c2a26dc1a584670876007434386b10376103435481f5025e1bf203cc0790406183449580c50b7a0342040c92b018a18342de820306860204068c88b0c121f6a040c34300f324ac4db855304c6096c53286150d9200e403c808101a22ec40dd812d16ba1aba040c01d125626dc2a9825b0c2a0d2c1318a6508ce1b240fa866f0d0e0bbc35086a90d621bf40a081bb010204b4583404f9256099412d8615136e1b240fa83b101261bf405f80f5009d01e601c892b04b6014c30685bd0c2a26dc1a5826314ca119c36486bd03ea080c10382330036035433786870d421a6435880010762024c37e804f00f20c74304888e80f30a1c14480791901013e55e8969009e01e21a1c92b04b6031430a89b70696098c53284670d921af40fa840716c610ec39c87850f6619bc343868300721a6435882bb040e08cc00042bb9256096c30a843b136e0d2c23386c903ea10041a1405380a6142c15d41bb84b607d41238bb103762c82285c231046620221a1c2ef0df90aee062805302f72a3442d4053818a05ec15d83431256096c457864b0c0e121430288a90a861864214873907e60f4c65283c506360db4029448988522d1439c42bb857608cc3028814857705ec495825b14ca0a661198816808b191c0f78515091217542d78041053201120bdc92b136e14fc285856f02f50a7e2d3870482f70a7c495825b0c2a26dc1a58607018a119c0fa885b0f021ebc42880390dfa05ec302885682f713342a8817a853f24ac12d861508520d0c32386070d9218340fa856f057621442068247090a0fcc48d827b194a12f414f839501fa2faa2b7c92b04b6185430380c50ade08c439c456f9256096c30a84290686191c24283f3123612f407e89231689038e15e85ef01c514463e187951191142e1a185090916008a0abc0c50f2a1f0c23386c9157a25a40bf80b902ad05ee3648a8f0a5605ea200c40d000a04b45d8434384b624ac1a189070c2a181c0628a73046620421a1c6071256096c30a80c514e60c0e119880e82f729fc12540c5818a05ec49589b70c0a13e2177c19d0d4e04ba062c30305de05ec062892b04b6183445289b70686154c28588b286070bbc062892b04b60c0c4478b6311010c0e177892b0c1a190c18142ef82f60bba1a6c3ad132905ee48f817b0c0e09043ac417b84b6031448f817b0c8618343ac83f7193d05ee495860d07f60d0a062c0c502f619742fd834c82f714441a680c5080205ec4958859136e154c58f4511818a142c1a640c582f603142888a1710a51446062856f0a2224941a6456f9256096c48380c502f614f450b88508a7b24ac4db85058c1213e2062c92b04b6141426781d50e7a225448380c4809f013c05f45059256096c26889070a0a2214304873c8a0b24841a644d19022089464d883e869b1af4495825b03ea080c1a684d10a0a14f45af8891136e14fc60d813b11b6081a2aeca55112114f61a6892b099e134412d860d0a791416268834d0c4e24ac12d860d0a0a133c29ec609185d1416495825b0c2a21dc120891e89a32c2c1a6817b125618341018b091256096c47a885914ca182442b434d82f624ac306834d0576270a1a6c92b16161834181cc9f138505ee364892b119e09fc130853f157a05ec268855d099e13e430685050b422a8429e860906060d342e9865915e2327a2aec4d10aba08bc40689211025157611782a912562d7c5ee88110cb22952268c92b04c2189c4c088d1045e090448f881288d714245b6446788ce1fe43e6822519361f52233c2330f9904be268812e85df182402542cd8a7e184215cc2cd10950a861e183bd0e8503ce5c588b680af22cc45c80570aa60a843a4892b01e60abc37a40f3917222cc02b85530aae0a843a78733116e0bbc43880f3113627bc3a4892b14b6223c4a482b9037222cc1f588b9055220043cd846b13da065457d866c85df22e445980570aa6226c15087491256296c4478949116e157445c855307ea0ae426a82d3078a10a44ee42b9898a182445642a1916e164c44d4057914a0bbc29f80571482015c45288b905de0a8445b82af0a02226c44083e10a7e13841698a430c1225da02bc8b7113621c434682ef11721d24452853f00ae183c15c83158a06138a15cc92b02a60ae202bc2ef113622dc438868d0e9224ac1a188a5062a015c29f881d167e2e3218ac8a50a7e286a177c89b062a0bbc44088b9116e231450a42ef862a229417788b9116e226c2c4888f14b61d744a0868d10e217141ee8acf0e82119c2b78a408b8b226c45b88b90b12223c6328a5a8adf012445b80390ade0d745678a368b13229418a82ef116e00e42e286090b1228dc2298ace8b8b0bbc50d458985de22dc01c8609146e30fc2c44315855e22941778429062a2b3c43845378bea24242e24315914a0abc1778429078a0f7445c889b088611142ab82a9116e22cc400879b0bea1d243a7892b0e6627bc07981b90c26065c33642ef916e22cc44d82d30bf214dc157805705de))))) (q (q (q (ReplayFast.packedGroup 6 0x70624288cc82f705ec3d340e381e6038c3e141bb81e61f0c284850f0f82038c3d84141828206763d3819381e61f0c0bdc2330f4505060a0815797321eac07987c3045a1e8a0a0c7b302ae181c3db83a301e61f0c014802f0f620f940a086de82af181c3db84350bfe1f1a0a0c2d305ba28f43de40f3926203cc32887af0f4608a464d87aa81e702d43dd80f30f7a258c1fb83fd0f461ec43e387b3087e16cc3e0865b03321ebc11787a6825f150c2d640f381e630743d340f38f46089431987aa81c70c4c1f5868d120a29f2068c053085e296c30a84190836067c1a380cf0ac1031620d82390c5d026e28f8b6c810f22244f0888a80e326641b685da80db16cc41c406b806a219a029c06b0ff2014c05a87e880a701b403887fd0c4e01ac3fc850d0932021c3ec8c9b124a1f543f0843f0136014c1fe870b0f9a1f744958a310a7e285c3fa85b30fda2cfc11287d0813701ac4b187f8810f01c4154849900da189c03587f90f9a005c11787d080e301ac3fc850d12061f6464d87d504521f32036c06b0ff21434400806d043e1ff2036c80100d61fe460f806b0ff214340368a0d0fb901b60e0806b0ff2200432187e9085e026c3f0808700da01c41ef84a70e1624ac27b409b80d624043fc4087900201ac49987f8810315d413789ea80ff0fd44c6407d872a010203cc4570b6101be28d89f680d701fc03e87f500de0204035808680df01bc03c87e880d71ccc371806b15dd01f60f787cd045a1f540b1805d0a121bdc533803080df020403e806f00e21f3411982350fa21f6404d80c50fea170c6318730818b026c01c865f052a031440087fd01a217d406ac65f03de1d243a3892b121618b413d893d17b20af4090824f0b4a184c27c851512b9034632f8295100203143fe81ef013600e42fa87490e8e24ac485862d04f62f6415e8399049e32bc2ec40c58cbe07bc64b826b029e0b1422f81230f2e2aaa04dc06b0dc6021e3a785f480d7163c035807102c613ec4ac82fd0a1e2b8203ec07d00ff1f6411a87cc80fb01fc03e40818faa08b43e6407f8f9a0f7411983e90fa21f844a1805e80fb1f741f887cc80f30fbc3e6405387ba1fa41208bda809f02cc5bd400d816a258c1a683fd0019005e0cc85f6801b013c508804f11020abc0298519001a285c41a801701422cfa029c8b910e2226c4528a170b6622ca027c89b10be013c029870b125601e445c82af127101e64408a0f13c222cc2c0888080a720d4438881d0f1620d444d864d0332253a027cca11936212a006c633057100060298001018a03ca000c00d0002142a006c0c502f6000603c80c5010224ac12d800d00fa00e40008303120e1eec0274001925626dc29f800102762a9c29e407d92560314306800d136e096c30a834b0002067429f801d0276014c23386c903ea225c2848b5f14da21f434386b105de07bc01986fd02f200c456688a1184a04f44f381bb134900ce2f681630f310036062807f10321424019860d040601f432f800c80ff1424019860d0cbe080c0068226809f000449589b7033a096c30a834b003a119c03f40338cbe0e540198087018a1f0c1b0806300020074233892b04b626dc30a853f06960674027888b08762a040ab88a90b4a07bc2ec408780020074233892b04b600e44db86150696067402782330f46203c03fc43b05761a0a027c4fd0a0900ce1ca80630cbe000409d892b04b6013c4db86150a7e10a41b885d303da168c1bd837506f213e4193803309d20134174807f084e115404383da80ff24ac12d860d04660b3a027c0010276031440c8225009e211a03ec225108d01ce38085da80670e5432f803306e213a40f682f1138a0c9c026404f83de100a019c5790b0a2714193400d83de2e0416180e302421524006803103c9000635e81f504b6081c00d807908ce1b2449589b70c2a0d2c06a8001099e01fc019866f0ac21a8434c8073007208cc37e852b048a092c07a807d009e02fa039c46700f224ac12d8615136e0d2c35e81f5040e006c00084cf01aa00cc2b0807f00a6031436488b701362cbc42386fd050a01ca04dc6b3000101ce2958abc80671af40fa825b125626dc0198c3d075a154430688150c120b3a019c6bd03ea096c10386c9125626dc0c9824b00fa02dc56f80f50aa2000430a80d50a7e0344045812f046208cc04d86950d3602fc2038907044e203428a84e309c2051c17580890066204440a88090b4a197c039412f81a224ac4db80c50aa222a40fa86c915be014c45b828504c501fe00086bd03ea096c103892b0c2a03544db80c508ce1b241d8807f025e15440c98adf049603d420680bf0d3e1a5c04d8233028222a2097c07f076203541a5801b0cde1a6404d8233044a08bc42382a310b50236058808880031af40fa825b040e24ac30a80d5136e034400d80c509f2023400083b100fe04bc04d8233044a098e3ad8846837710340a0c609111504be495825b0c2a26dc1a5805308ce1b240fa86950d321a6c3378b3903262b7c452824b0512103405f408d925626dc27c80d100a603143ad85ec80031af40fa825b040e24ac30a80d5136e0d2c00d80c508ce1bf40008233011a1f0c4508b4b17a900060fa892b136e13e429186bd04b6081c06880c504060004450875b1711013e5b1809a800324ac12d861501aa26dc1a5801b08ce) (q (ReplayFast.packedGroup 6 0x21fc64f848f13f10be661a8c1f116221bc19288a30c86226440d83ed05f2181c043893310ba1814455801315fe16fc39787370e3e1c3c19b81a2864b206c314885d0c6632ca140c577181909260a9850d0bfa06ac2728325068d024e0498099059d09065c38b170eba104c348407183de142403884f283cb1d2c18484910c8902b63a3890b007227ea04ac59702ad021e2868c61010e07944284087942224040438c9f0c8622341208962810f021c4808872810f203c124888d010e2c444414087849222342f98087069602b444287891262258c508863d10a2003400583fd10c5002e08c82dd071600444a6870d0e161c2404a867d13b6242c5d38555001509261a48281104e09240cc8888849302b4442834b12c618341d683fb04910d2e1ee83e70a42218a140c281015a221404b8c3510c62ac4508888d0cfa1d741a58a1704c221421a5c0ad110a22242a9861085170a2c49a40ad94aa02b4428834b0143145c32d86510a32054c018817903d228f459f80a1075d0d2e41386331656203a1a4cc3510c50d1e0188346815b0aa428b80ad104e00c40cc83478a3206aa0f2c1e5101d0a06117885083cb08a441e40818a260202092cbc105e2017a080c101024a28e433141c384de070a0bdc7070e9623e428385a9050102062ba8655030e13f4137808103c905b60c0817a811f325c0b6808e8687150442a43378716298a198c493128d0c7602d83c68633060413243178c4a118c0f68020842b02ac10a40e987aa03a459143158b4e23b2177c51513ed0a6e14d84da8587099412641b592fa1c040da804084f316e424a41db8026076a125c3e91029081e0328b8112d9076e3ba88a881a715442a780e2807f076c2ff88b70932264c44587950d921bec38f803f0a662aa429c886d0a8e0ccc1988207062e07fc3b6876f0e661c3c0698431081e06ec12640d387162a5c25180d3017602e413c82c281a7092c12680d30375076e2ff88b70932264c2ef84cb099a19dc3b486fb007e081c436403f91161c7c47388a10d92244424c87950bfe264c45b831507060e2401f853f0afe14cc06585df0bce132c26682ef144e076c0cb885b048a0a8c3d242ef84ca0bba01fc88b09322904649887d007e0b4c1d1856d07650c5624c89930bfe22dc445871f11ce22843ca8315062e1db43b787330e1e16fc29f8a41007e15b424f43178e3e1bec31586310bbe178414482870a720bf635282ba840f222c44b838b05fa22d42ff88b7062a081c1c38545065e14d439743158a8e2bd4397872d0e3e242c29985df0c550bf62a18a7312cd081e3ca85ff116e0994002833105de10c435285e10bd20eac33b895303261da4069820715a90bbe07181bb02f618c410087690d920932002c421083a001421880f2805f1c3401742e98ed61d32167c17b01c50b160a080e280a7014c28842c380a629da014c02900a62d62141c02900a60a0a15dc053005229aa0d8c0530361002e029802900150ae601480530d850abe029896484f300a402982788543014c336429780a600a423d429580a600a44f242658052014c53f42638052014c56541b780a600a40db409180a600a404842398052014c2cf42318052014c53d400580520012113c0291535087e0148670840f00a40298adc8377014c0148a80833b00a41a44193805219aa0bdc0290ccd055e0148053118d050602980290d150476029866e8237014c343403d80a600f2079c0530d0503b6029868081c7014c33f40c18052014c4d440a589f2184203cc507067101662878058805f00a40df8a2f023500b60298029086a0e8c2a98a250c221d5c48586d90cee0cdc20d402b8906121c020402982ae0674014802d0f5e0d44015402981e61f0c3d8807901c61eec01583f3014a1f2401780290f461b8c1f8874f131500be3d88079005603cc3e181410f8e038c3dd81930f4e10a44e2802f0f7a27741f887a2805f055415084e6805300ac07987c3005200bc1e282d30f460fc418b40a58f62038c3dd811d00560fcc2de802d0f5e192c48d848512962bdc31d8297008101e603c87c0813f00043a44079805a1ebc3d8809f01821eec32f802b07e603b40908487097a01e41ea83d3138a116c084830f03da0b0417a87e304ce02941e4411d8c7e00aa076c7b1013e03043dd802d0f5e142401140c18f7a03cc3e181410f8e1a343a4892b01821f2430386050f6e13e452d40c181e61f0c1f5868d0e8e00a4017874f0dc60c641bf890b0e9224ac06081bb01d903060a087c701e61f0c01c858f0b4218ac3df849b1179027e27e809f01821c0408e897d1341047627e80ed805a1ebc0f785d68183081c01584fd09c20bac553818701da00b43d7802b028e0544026811d018103b60158187005a1ebc07987c304ce05ea04fc4fd040e00ac27082eb154e061c01687af0046087c0268147013d030647f80c101d9087e01687af0242197c0f681ad0589081e01584fd09c20f0c1de802b01e61f0c3a1817a83cb304431281ed08c505060ce802b02821eec22c802d0f5e0d44555414183761e8c07987c3045a31843d5402d81e61f0c11a87a2805700ac3de8503043d00ae3d980f30f861e8c1f481410f9200b401585f50e9e1d1c3718573040e1ec45cc81e4843f03cc3e187a3046627dc3d3420781e61f0c1f28029005e2b120f2c7110f55) (ReplayFast.packedGroup 6 0x1be043888b00de02be057883c80df01bc43181bd010e220c445878901e6222434687490e9e24ac399880f046a214402f8afb15f20d0408d86b70372163444241b98716154c58e89ef03720772079c1bd1106021c445806f10c60bbc442868d0e9227043ad888680df06f4043888b101e08d41168851107a01bc4448351063d01be043888b037a203c11a885100be0d04037888511060fbc18983ad0f1217d42a989dd0e9211144a4892b15f2184c079824f0dba082c09d82e0837b021c44581ab8606209a0cfc32911050676043888b07de203a0c9c08711160fa440740e180920fcc07041338b42175a017c94100da00ba07ac1ef00ee017a066c1ef057a24645b680ff0e01002e00580f51091002e005884b0c0a033460f8013108a20e44218133107e24040ba883b18262102005c00b108a2784424801715e220ea005c50d124a20ec00b88490016284441b400b82661434492883b002e21240ba8841107e201c1f1877d186a20e400586030ec504ce12480f5802e240441d40f18e1a1d743b58a2f033901561ca83990cbe2f64133891901fe048c02a857c81bb20ec116880c81a3222c057c22d101d02861978433083101b63a8870f0e8e242c078406b87320e545c08bd8808f073c22f4017816a005c3038087074618341d680a1087e1434302804709f20334615803100d60c3c4998c1f0f1e01b41da8963015e022c1e780dd011101b61d68c2b087e18343c7806d07662a14600406b802e034428685a7019a181402384f91936181c04380a1087e0eb43068c0b0f1e01b405288e500d61d74232822905f2202a068c50d09e503364a283fd06120f4c31c86f8808f143450680170c5214340188c1f0356011a062c311190a0f6a036c43f10b221542d9884c805b242c318401799360284006843f186a00b40438609002e17c441c806d010a004c5a48c5680db005c00685f10bc20eb4050843f0332207c5af875d0cfa2fd200bc0170332285c6044017986a005c050802d010e182427f800d087e1834009806d1426316c16684bb0ebe0a143998839108a2a54421406d875a30d4050802d010e18240098c2b001a10fc169806d13ea1d743ab867d12160eec4698b83100d01b660e8016805b005c61a80a1075a10fc1d1802d09fe30ac4bd402d814230d400b802d001a11bc1d183ad087e13fc036862b0b1e24a427a8abf0266031429f8a1305a630ac1d940c5801a11bc0df862b0c5e0e8c21f8a5b067a1d743ab876106d21b64387841b01ea055c3a6858f001a11bc1d1877d10720f7c4fc8a5f0766211411c807b05aa0664297819303ee207a036c01709fe0284006846f074630d421f83ad0be220e41ef83b305a6138429f8a5b0ec21c3c4fc884503322fd2016c00d08de0e8c267843f0dde244433e86d90e161d7420c86110c2a03142f8877d107227e442280d1033214945d94017814201b40438017186a285c016406b90722744420402d837a003423783a30c1a10fc1df806b019a18ac0df8523005a067c47288450dde267411c419f887e1854308819f0b2e00d42ac8841105626745368c3a805b0034237860d077e10fc3ae87610cfa1c3c47289f90f0600b443341bd801a11bc306843f03320efc035862f044606f43b0870f13f20a1441c41bd806a06f2111c46f11ca211433e82e8837b0034237862f050a2102035c43f0ed61da43b7867d12561c3c47289f900d5033600984a9014901b661a80a1001a10fc06681bd0446066430480131792234c0364223802e03341118c35014210fc50b8261107216cc4224261814210fc11288170b66202a111cc35014210fc41185b3142e20ba0dec0a1087e06f2066c0a1087e03340dec7691256182405240cd908203344158225102503360cc860909d5005e61a860d037a033442088550446005c41541bd8c1a20e44268223002e208a066c0a1087e003461a8261056a1d8438787570d8e1d7433e8787064616cc1ef8ba705ba2ae45278a6907660eec2f483a7068e095c1238245019a06f405f869d02ad0d1e41b8859033219d2130c323001a10fc2378971068e274433e875d04c10d1e41c87df10990986006843f006a22f41a3826110890d1e23783a30be226743ef8239109a1bbc4e84323887e1da449582b484c3066413042b58c2a0c8c0cc8bf084c3207c1308836814330d415a84d110520d1c043804b8c1224c4050804a868f0d1c44a82b5075a0e8c21a83491136302c30284ff184e244c465434789a2066441442b598520d1c3038087056a307c44a43478c1a005a15ac34911360eb440882b5068d0d2630686270b7a0d243328865075a0ad41d184350e2e15721a4c43507460eb41a583490eba19f446580a114a90d2e21a83a3075a0ad446d83b50cfa1d745e94349886a18442a984df11210d1e303888307460eb42b288650e2e22442de8349112e18a442983470c3620a21a4c88307460eb42b287171122277c522874905a608cc49588290c461842192c25f03750be640a880d026e204a0b2c1f5136605943b587690d221c7c1d184170eee21e2124cb11001d072e1d1829c801f30d464d886f1202092445182f9016a003c0438385142e072c458400f9202092400741cb90fe226464f81cb06490cde1b38141071d09261248ad1183a2ff2124c33704922ff219bc6331262028461b43259132))) (q (ReplayFast.packedGroup 6 0x6f411780be86d3133c2ff822286871bec1a1833308310d0e37d86fd164a07fc132427990b20d0c42b40c5853616dc13c80c4839b06e40d78541016906363788a0a829706e42a181ae815f14540f5814b0baa06340a880ae831b07340c6430b892a02cc18543678466000440d43618a0e131a182c3f900560c14020435d8072257a072c3f901c9033628480cc86b70e8c6544359880e182a17bc40708d1032620380c8804b0bdc012434d88a60092061c0c300490cee19d8024869712440124349890200921a3c47f00490cf62288024865f113c0124329889a0092192c48d00490c8e30180248017180c00540e58c8e039218fc60d185d0c7628f80f483cb0974192412783ca125a024c049024d04a6094839e857327f409242af84261dca009c3e50025028628a879281270e8c050401b8036024a00fc01f0571007600e82ae860f00ac4bf43038426293a01dc50f00750be62d4830685d310ac4e842e18a06326216ac46116610b3e3cb8568859b130c0dc42b585961cd2159cabb0379068607f81a085631c04382403f8a1600fa156c427004900fe41082351009002e005803e8203002c0804033801600ca155c00b0aad015e0058056854f002c3da4293801614ea029c00b00a50a3e0058ae68107002c041425580160952130c00b05550926005856a8473002c63a422380163092109c00b165d07de00585ec83b3002c3a241d78016264a0e7c00b112d071e0058794837b002c42d41b9801622a20d9c00b108d06be00588ae8357002c45a41a5801621b20cfc00b08090666005887c825f002c41840bf8016206205ac00b1141023e30480248097016c18e83590791005e005856c80270b74521400f80162aec644400d86a629341ce400b920200340cf800b033202d443a81a50be621ec00781250c0e0094302801310f204bc05f400f816a002c0068017001e023c4814017816a069443d880d10ea002c00b80250fee154c60e8876802f0034025800b801a28440078901002e209464d880d044a002a0d4c9cf13e106960068901186a21840cfc0171422003a05fc5ff001d014602880be8327099400241758c0e0092006c1ab001a27843008012801b06ac0ba800c800b0014216841c801b06ac4f0800d102e069442c400d835606bc301802513c230d4480819f185602d44988c9b0c7a002c60a800d11a611bc3b7870f0352064c08c842b101906be30081ab8a1a003c00b8c9b124a301a0d4c4a5094210ac593419f833e02d442981a5993608a4005419f816a20420cec46f16362a1a0c9c49f09420e2c544414d909e10ac429414986ba10f2092c00d116d0436199832f059d02be0f581b2810f16540ec4025810e222c0cf8025037901660b18a2300b9009602c80250c02221a012c02500b101ae13188d2804b01ac0928213004a09ac5aa85ff054e043409a804080d701640358883111204940ce8a3f0c4e02bc0c9402580b20534092806b110606740c98149004a074c0e2827b00d6148c0a6888f00ca021c44580390e8e242c31688f30caa0c242848998804b01ac441819d0a4605344478149024a078c012865511e6268c0c9c213010e1f14445414d8c4e28fc02c41498612218c0d4819300d6220c043888b07d6148c0a6888500b21314135820b027605240e48583130a21cc32a853f143105360a682b1034a082a0c9c30f10c616344428059098a064a0d4c06b1106021c445830f061213bc431815d13ee2214262868d0e92064c4e0888c8327021c445826b131e082c02d813b039221ca092c83d02c620f44c1888f010e222c10c8b8104f6087440781250e8e242c471858f06223212092c06b1106021c44583ef0be901ae03581b882470e6c1fc81d681e7197c53781c281ab197c06a826f08ba0e642bd84bf0566176206ac65f01a203543cb85cf14c103561cc865f0fd6070c2e88b0481a3197c0238625064e1e5a02cc059111902be4868a9e80d7021c44581ab00b2223464b888d0cae09ac03581c70c4901ae0bb813b110a180444380871116187c0d7806b1112161c03a835b07ba064c1e2887280d7187c32b80d10f2e20f4091806b051e00ac193406f8e9623e45a2848713950166043888b015e06f406a8087111601bc02c887301e6214402f812508ae07740a2820b049e184c3ae8941101e17d41f8805d0c82218a092c06f00b20fcc43940d581aa22240de805910e603cc42885530a862214092888681ab06f4037805910e603cc4288087111600e432f81a9111e203c116883d00d607bc177805f110a073c1ee85f50e9203544e085d90ace221a0e7c05f08ae01ac32f85b10972073c15689d303bb24dc18e41cf80be07bc15e8b81087a0dba079c08701e6222a0d4c087111625ac0574059810e222c05781b903260164151888480b306e403781bd00b22224035896b111e07bc037865f037a021c44580390bea035428485da81ab163c06a4059899e080c043888b00721e242de855313ba17d422384490e921d1c4a4892b15f206a42ad89bd055e0a4c2c18ab700b2218a0dcc0871116067e42880f3846a203a037c1bd01e622140a980871116220c037887307c2183464f820b049e1cfa068c08701a103ce441808700de21cc44583e10bea1d24495819f0aa62224441808700de21cc44583e10bea1d2449585c9110e203c116875b1079) (q (ReplayFast.packedGroup 6 0x30c156400b801604ba035c2a7009206640d981b9012e02d414780b9064602bc1d1806a817317fc0fb40af850a02e2035c6910ed617ac367854d0a96071c057824d048a033c05d80e30bfe01ac09240af815e02e62ff8124812f025c05f40af8d221dac05c40978366018400185ff024a0a140fb853f0036183419184cf0b7a0a9c02481990372071c0578097031e117c5558225025d02be29f800300c2006c32f8341038609bc057845e8173149c46940978746025c21b80b901e21b2c37f824d0a5a107a00dc061000614fc0e6814b0356006c555826b08be0554105401b836601840e68003029606ac2ff8125050a01240cc8323074607dc32b81b9035e15142a382a7038e14fc097810b0d76043410280990d222abc266801a821b0434281845f09c6189409d877882171b1c5ef84cb099a14ac16140f187462abc34884cd0a5614a41328a4681331b2c3b5809880c330240d981bd04fa0a9c0248199000606e40e3853f00c2088c05a828f039a194c2ff83230a96153409281f707461a4434786cb0ed61bbc04c824f0c4a10a422f819903d6053c28e82110492281204cc247048a02ec05c852702fe038c31a808188ee0502024c00f0092000c29f8081029606ac22c81c305e2108a040c53f009226d400183f30092000c29f80810cbe13f4011812101321fcc4e240998046048432f899b0979020602482f104ce019c0974049800614fc11181cd08b227ac02481c307320fcc15b802b0b56042a024c9eb07e6194c6048049000d01fe0e78a0b0379019620a8b408043106457484a08007008405a8003024a14fc03284fd154e0c542d384e1190e02041b6807e810305ac2eb407f86362682032c003024a052c2ff81aa80c314fc3bf4003800614fc01080b50a061dfc097807f00ca018405f82250366313c0ef407f8c4e02d4281800500cf06cc005c225017d00160b185708007008405a862701e2002c001800504f6077c14281b28017140c0fb82e102c6019c0da40058a7e066400281cf087e07bc05a853f0efe04bc281897d0016163c2eb8ae31341002e12d8672800b07bc05a8503035607fc392865509c20c842d482b50fdd000e01080b50a7e03c400181ab029606ac03f818709fa001402f81ef0142280c09788ff00021da427e8a0312fa04d44d080410bae0bec2c788d30365001617584e08007000c01080b50a7e06e4078808103b606bc09e82f105d60c8c0e7846f0546140c08682af09c601343b48147019601ec08e4003804202d429f81b901e202040ed81af0a8e04f417882d30646073c237807f034a071c00183a909960ccc151810d055e01343b5876901960b2437d800b01320bfc002817f0176050209eca1b016904760e3800b02da0262086c503184503c601080b50a7e02fc3bf81bd045e04ba06bc18d0765033629f8aa681370ecc16989b48133151c2a280e2812f00f4393856280e311bc0784021899e088c0eb853f0372152c2a684cf044607341b48071019a06c4010812f013601464de89550a12058c4ff80b30e52316455280b080670d2c1928040805b0e8c21583c114150086010858f0a7e07fc1b74021804206c4092854d0a9613140e38033013200b42f083a7074a035c31a813d0ed61da435f86c90e3e0964126803d023a1b9c3508051139900b6092802d0dde133c1d680bf002e025c1db8b99047102660e780bf173e00b437740338a9a073c0e3828705120c8c1d1842b017e00cc5cf82bb14e900ce21583a301321bfc3524021824a153426281cf038e149c0868125004209fc0de82370bc200cc0e780bf187a080421583228043060429381250a9a152c262853f01ae089c1278251037a195431281ef0041089e092822706de00cc61e80be844f00b435d42018d8219e44dd80be806704ec0194099813219f435f83b909a6096206bc3ad039e071c06b8635044e1dac071867d0d7e110412c84d3002e0a520d8c1b1024907fe32a846a836313140d9825303270e8c191410d86460e8c215869101ae1bfc143828905fa1062066c1b9024a131406681bd0bc617a40e781c703ae0c8c4fd842b06861da2066c1f5025e026e32a826b019901c626781cd044604340dc836900e2066432a853f062d01c619181d70caa073c29f824f04d604bc0c9858f013601c20c9c1f5024a15342a584c5038e06c42f08193050a2e140d941b1824a15342a581c703622e140fb41b183ea13140c986a30d220a1c14486db0e421a9415d8539048610820c9c63501ae1da41d486c9048e0c64122410d899e088c1918199039e0da4092846f037a06e42a6854b038e09fc08687690e3218c42f085e30b361674293852506f2046e122824d03620dd2086c369024a06f413f81cf038e06e42a5854d021a1bec364846f0b3616742938525058a10c40768157017610842f4824c821b1c7c37d8369024a06f413f81cf08de06e42a6854b0a8213140e386310ee219ec0868539032605fc0c08431000a046c11e86b7017e046460c410d899e1bec3648369024a06f413f81cf08de06e40e6854d038e14b41bd86a506fe103c126820103fe04321bfc1cf024a11bc0de827f0c621dbc387817b017e0764504437b8bd2105c12641938a7210640c083a903250b162cd859d0a4a107405d80b905890de636686db0d4a108407683758176055a1b8c12f06df) (ReplayFast.packedGroup 6 0x10c004806b03ee012415383230372066405a800300f228740d240098c021e1c02489fd0086002c191806b00f20acc11588411076210c41c83a3098a0f940e4801300120d742fa813b0816022c3a4874704222524364890b049e26e44b783028087010c005404f93ee002a024c04f0092028e1fc850106121fea027c0490146003c066804f0b6a00aa027c0cd009e0e02066c30915ca0332051c04900d6028c0de8125035e076c05a828f01a204bc06a8b99042503560b2832281a301ac02480a3024a06f414780b503b606640d781b900060c4c24c820301a2049410989bd019e034e4ff8bc681a309fc4d980370ed61da43b684650e3e1ccc4f180d109ad028e051847d10bd033e18480ce8147028c01f40cf9842033601588cc8147028c065c0cb10a9028e18984990146213c559885710b209e4066876b0ed21db4232871f0e66278c3bb88e70b7e17041b1817f02fa1ae41c640cd80720c0c5ad827b043613640598304814700e418984990192021406780cd0e8e242c05140cf840616442a080cf0ed61da43b684650e3e1ccc4f189b10eee034647385bf18fe0d8c096813e819f16445bf40a3814611b446640cd90f2092c2fa40498c020122065c2351025032611a880c8187087c0174085846a205a024c2cd0092032400282b88093032402480050425012606480850b2201ac06181bd136609fc3b586c5009200162818bad03be074c0024049854e06cc0248153001501262818049157e3122061c06b0196030c55640cb8b2201ac065884f13be1d1c4858b5b0b760c0a065c59101962d344ef40cb979a030e3b589410ef5021603581af010a22cc42c886b10f6030c1f280cb191618b2065c58f175a0cfa064c06b0192032c0de8003034a04940cc8239016a09fc0ed87550e261c6c485871d0cf22d6c4d381a304c22e9c2048322819700e43bd8749129231543a3890b0e922524556859116b613b409b8bcc819301ac0d78085116621643c8886b10f6227c4ef83e505ba13143a487471292242c06489e3136615342ce832307460a0c3e780e2819331b443d40c588620452035c06b06e201ac01f40c384fe22ca00ac01505e9028e4fd8ab30c5502861a98128802b0b2c00a404d83ba013204ec145014101ae0358007813a118c00380a305aa0132003c20d07960bb4003406b8bfe01ac19140af8676016a035c03100d5027613880fa80d7003c04e80af00d625540b1821913fe1ca455240af801e027413a8955016626f410b8b13054902860ad89d3043a05bc08481c505490276107820d035a001c1398463078e0f2c17388bf014e02c41d080898192022204cc233102902560d9862703ee0a9c0c840818fce0c8a03bc43517260d6a035c32b00b5019621a86d680c32a8403b8a83026500be2cc8094805303dc0ab8029017a104c10f8690803b135426e84c903360072005c02f1006002a022c38b008a0fac34685370b3227743a48445088624ac15081970c250126188891d06ee056410a83da808b1a3448489f0805f200c0d940238e8e242c237842f005d006e49583670c2220ca001c023039a006c0018311118100962148b53065d000e00d802500060c3c04e40038006006c0128ac107b608840b4802a804b008c00d814b035617fc0e68bc71759008e02282230092054429f80030036011411184fd0562018c38285a7136a23dc011806113d20d641a482ad018629c4012406180c623dc278835906920ab406186d3020a0882024c045019a088a023c50902e1011629f80030ca6011400d8955137a1ca43824045872a16a428485d28047000c29f8023072a0114329845f0b5207ac2ec40458046006c11185a91759008e0018023095612b429f802b090e011422f81e10e021762022c01b008a088a011c01b000614fc011822308be194c02380410e02078428485d4808f10e425981eb1311009e18782d08047011c00d80030a7e008c013845e8047006c022801b016603bc02380030a7e008c0138097035610a40de81b9038e0124065811f01be034c087827b018a049412b893904c619cc3af87570bbe178c391890b0d8e18c412380650101012627e8027012e0a0417b4027808a02cc21c83db096a12cc1fc84fd061e177401381a709d1011e00d800308b2088c1f98439008b13f40da40238092000c32f801b00d6008c02284bf072a2e0415f404580d614fc001865f0046189411181210089008e03580490006008c0238121096e1c0406840478006008c22f81ed003601ac32f82c1008e2e02011c06b0006197c00d853f0446011c27e80231702018204bc329067a0132035c09700062b4c111853f00d5025e00d809704d206d204bc4fd0092000c29f822301e604840d0870101a9011e00183950cbe14fc2d480470ba613f4111406b81d613f4553828101b50126001801b0a7e01ac111865f00560a440f3809703860e640248218812f12bc31082c080d713f4001853f1335018609082be8093079c0e885d8808b13f4011401b800614fc030801b00d6088c02281b900d606ac2a78551054e01240cc81b3038e04940fb8285012e10d4078876b0132097c469874d127e034c2ce84790281025e035822300c2000c00d853f068e025c32f84fd136a008c090836b0141025e0018049068e01ac1118061003614fc19e8327073613f44da802305e6)))) (q (q (ReplayFast.packedGroup 6 0x22941f2809f1315001e00c8025001601641308006804b000c0108833105620d44178553004a208c1f2898b05ba27743a4844708922524495801d0c250096010882f105600941f48804804b000c41989dd086a0022009c1ef0a12004a00ccb990015005622382de80130d1c4664007800a13e41198815101613144dc88dd0be900161048003802a000c00380090bfe07dc02c8004802b001c00481ef017214245cc80128007001c01c80b50bbe00240d78019039e17fc00a81f7024a325c02c8b9903b604ec00181a9034900660038039016a17842ef80090bfe07dc02c8b990092009c00181a5033202fc14e812e800f001c01280090caa09ac4c38919003203fc3cb86250416053c22f837c804b001c010c50918c2002a009c0310ded001e010802500ce004c30081b9005a073c01085ff024a075c00380b5035e29240d2406780261804001828f0bfe00b40e781af016a04940ed819916e206940dc8b9903660a9c54f876b03261a42016c021004f0024135835703e22aaa010c0210c0217fc01640218c02004c05a80270bfe049400181b903b6019c0cc845907e604c402483c5004206cc169846d0b161d52033c013051e000c05a812f00ce2e640d280bf03960c8a033c013004e17fc092828f03b6000c05a812f036607cc03381a511de0c8a033c323119a0e8c2368094804f17fc00ac027002a00b6002800a804f004c05a8015051e04940dc81db0006073c0d78009005a084c0b18b9912aa069401881a913e204ec398872f02de119438f81e903c61d54298818905a60cb40138139016100b60098125002a06e40168b99002602d40e781af034a075c524402d802604bc0098066802b002402c800a802717fc00980250059004e0168013002a22cc4528009192e04ec44d881d07de01d4651407b832a0a82016cb8f002b0054004802d192e263c0098145137a255402e816318c209ec368830d09f6143c2c781d91916238a036c80d04662092035c813046620aa016c013005a00540098b9903b217d43a3890b00d60202034c23716b500b64088233105100563008013005a005c00a85f4805b004c01681d9000e002a016c6010f8a004c00ac74712160abc06687a08027005400983dd005a028c130402d8012195c22c83d100d1005600982550092004c00a82548027002400982a30016004c012c1770011004e3008025114a22b4262802d1102004c5c788a5001209ac19183a312c22e644384025804a227c44e8013007217d43a3890b16b601ae13d89bc804b00b40368499004a01ac0c985f50e8e242c3a4871f00f601fe04c882c80f700e42c88b5b11ce08fc63e406b8bea1d1c48587490e3e00e443c8c4500d61cec3bb8b5b0cee0d9420880f9050e0a5a012c5f50e922444004898f192e022c09d807510f200941ab8aaa80db00b445384c510f600e40368299105d01b60048323131e325c1d1808b0276020c34787130dde135c012853f1555004e00988a5116622b42a0884b005a220401c832303f22874438850f0671004e0058013191613aa009c02d0646004c01c87c50e921d1c485806d074600e403d84c5108608b440a407b92222524004826b0dfa2364105842902762c04555406d90f226445ad4013913e2114453800b098a00b443d8009007209ac19183a303f21a3c3778357041a004c555406b8e8e21e4637882480d303843f2857f04d900b601680498012010e31f8b8107e610e4034402d88b2002432b83f3078a00541e882f101c215fc0e14015802a002a010c63f07e61d2c074401587e611640048aab02920f140378014801317fc004401f95460692004c601001201ac00b802d001201ac19181bd003e008409281990746073c215846f0372071c2ba89b505a60ecc13f86ef12161b1c36c87190c62024c06085e30b3a166c08d402d801201ac00b8323003e00842ba800900d600b44408043113500b6191801f004215d4004806b009200b4021c42b0bea0e8c021402d8bea00244298021005a00e400f8747121626cc27e858f12b1012643a884f08de09fc1ae402d801201ac00b8323003e00842ba800900d600b44fe40438e92244404d402d8f0e10944da82d300860e8c3f3842b140d0086004806b002e002402481cf00d60664191828f00da00240e7812508de007c03580bf039e066421583a3037a0464016807f01ae0084045870b05a6092419686fb004e141c1848b2513d202dc046406d87460494237825303650126024885f003e08ac5c2884a80930024035806d0092213c50a885280db0c8c03d8039003e16f4004806b0e921d1c3a889110df6242c38781bf015a213c429885710aa053404983e105d2127c03683368093021c0248a15015b01ec056408780d60322024c009009101ee191846f00f5007e300801e80f700244298049846a2042021c04910a5007e00f8005001d007e00482ab008606e40ed800300d606bc0de828f016a03443b587690eda1dbc23287330e1e1c7c298832d0a6606640e78c13034a1d5426b8c7f010e16fc16982d9025a0d8c013861d00f6005c029801f08ea045a068c04300120aac0ed81bd03ae269a021c039001201ac021884f10a61aac00482ab1566214c31580cd88de0c8a024c22b107d010e0358009002e322c04282ab00722764166401381160092004c009170a0122004c6010092) (q (ReplayFast.packedGroup 6 0x1400786b3003a001406580170006020c2a982550049000e0008005003a032c00180230bea1d244e086050599008e0008005001e007400b800307ba00cc01881d90f7201c400c89c50416058c5f1401d800a021c11a8080802f000c3028005003a005c0198022804b0014001817518ca00fa00bc017009a098200ec0030c0a13e400280cb059a1314012801c80670014001803b001d0096002800f004a011c0ec402587ba0014007800306620a6c4e984d90616086a011c0b7000b02bc0018175000a022c01180dd086a2754012875304aa2772012c003004a192c0364025800a000c0ba808b0046005c30284f901a9008e000858d000a275400180670ea6022c0ba80c700fe0764058842f13b900760008025135a2612002c9bf0007000c00789bd12aa27fc394809d0006003c4de895513fe1ca40b18b0280070aa400180390046126402080490dda022c06e875304aa02bc4ea85f5000a154c4ee87490e9e1d1c18980250892111c4a48733121609743c68ac9054203b42e085370dd6165c1c64005800a1d4c06e808b13aa17d42a989dd0e92009422484471292007416e803307b101260118003009201160008045014101260208023000201bc022c45700bd010600186b3008a09545cc85f50e922524020807d015a016404d4041808a09545cc85f50e8e242c3a48949137a09ec4aa86b300b2010406780b2808b017431f8022804b17d44968612804702bc024800300ae0aa403181d9011602c44ea85f50e921d1c4a4892b1216011404789410072008c1168024808b000c02b8bd700720264157878d15f6157c534847301a20112031c0490006015c01c808b00b6005c2fa80a70e921d1c047892b0e3e242c034405b8a1e049a024c00300ae26f44aa827b173207642fa87471216238c2c7804196fa3212001c0750006003a019c22d1071008600080d703de02e42848351063a13e402f8001072e0bb42eb858f033a0d3401040038002142405c81ef0006197c03c803100aa03240bc85db0bba00ac2d08701012a0b3c1b9400380ea022c05c80d703de1424031803100920444064800d033e03744be80410006039c3f14003833e076414983d700660c3c5b48003020e1272006c05b0002027c1a881ef0172142402f8089001a010427887e305ce030419d82d080b7000404f835103de02e4284805f001a13c41ed80c100650036000808914be175c02d804b06aa00341e540898b520e442eb406380ea1bb40bd8017000203745518309011602e44ea80d703de142403180ab05f2022408487e301fa297c054869311fa163c5f7824f02b20b8c18f83010eba1d7c19686c50e462384388884280c7018c149408b812608b4040406388da2a8c1848509007213e40318089069603342c7870681131c043744063954613e403185a907260c9452f85d708960254045808881af00040ae88d481ab319400d407580260142023c00107e610e43dc8019041601d40f5804702b6057c18340b7816e31ea058cc8d107d0276000816312aa2a94018809d0161034607181bb04c618b201fc03f0c2102be2c68000814f1d2448880a711f602ba05cc2ef0001019e000835100cd011627c889d114e21a40228892816f13e44a4892b0c26288412b884d10aa198442740b397f61d9a050c00107e61ee400c863f078a00c405088f1008205845cd409f8002142407a4069814a1cf44ab809f020601a45ab40af928200e402b800b036e2252030c3ff00c1029e3c28881036e21ea042c16306c1020e042885880e300041f9891b01660f143dc80a101710136242864701ca048c1fc8438807f2e1c05b4025907e1df4005402186be02bc1e540198002053c0a289c50099002e2178070800b080c000c03f00161acc005800500021acc0054001804a0004092808d004206bc05a8553039e002c0978019034a0e2c02c81db04b6294a03fc0c7000f192c24283f30c7e0f4c4a5804111d22fb2000c00b00021acc002c163000e0fcc31f84391702010405389d303c60c3c50083d31466081c25882bc80030004002808280030004005401b94b6184421a8874800326fc01080570072002c5cc80590d66076403f80990bea1d243a389491256000400d890b0f1a1cf40c5882f08862c340f28b5a819f163c471403f807e0dc2066c3cd0c5503260b08c2c80ef07bc28480488007000c03b401b8006006a060c00306b102e6001810080af000c02b40b78006185a056c003194d028e0018222813f000c5df409b80062b5a04cc00315fd02560018b428127000c424408d800606aa043c00310b9020e00188328103000c40d407d800621fa03ac00304ed01b628485a7091607bc2ed813500f901ae242874a80cf169c324846a80c318fc18487ee809314fc03084f8805b142429f84f90b421ffa013c50907fe0e6c172861d019e23e43f1870080272e6400940078006019c0058007016a06ac01081af0aa604bc013802d0eba11940244067800e0dc2016c003000e002c05a81ab004206bc2a9812f004e1d743ab846500ce1794016406783ea1a3c02c828e809302d42ef802d89aa2e641244027800607540d5400780da01ac0108007004e00b4000874900320362016c0030042001c1048027800620cc414882f087e0f844ee400780da00fc0038025937e002a003c003004a006400388a310ce) (ReplayFast.packedGroup 5 0xb1c1a2873d0abe097c01e86e7066a0d8c5144005802e030435980230036003400180b5000a066400481bd0daa1d7423281370031002600b80030026002c011800d003600ac1548199051e02d409281db001206941248137002a26ac38988d71292112438e875f0e5e14cc2af8bb702fe0a82004c0170006002c015800d0036008c02e8325017e0c441e983dd016a04940ed8009039e02445b9843f143e044a002c00b002e00144de8b9901a60272002c0170006002c006801b004602d409281db008601740e783250e9606941c58b1d000a1cba00dc017000606e200bc605015e000c006802b0046023c05a81250026148c00b8199074610d45bb875d0eae242c363801b036607dc1538285003e0a2c469874d0ab600cc49f802f00521ab4528824d04ba060a00dc00d0046000c0cc8b99034a095438b40178016000c04780b5024a004c00b81b303ee0a9c00e81bd0036007c02281ce803f0034011871500690076011800d00561f5c58b879f017602f406182408037143c030805a802f2e644aa89bd02121a2402c809c8027003401180030a7e154c00e80b4801f000c011800d016a06641248435135500360058003035d002e05c800b002e003a005c0230006007c0068199002610d400d807904922bcc005867d0eba1864127865f0a1207bc48c803102420094039401b8046000c0058013016a00340cc81cf0042006c0d240218046000c0e7800b002e06cc0068199002610d41d180b5154613040dc828f024a07dc2e4806508de06743ab81fd03f628942ce859b12160ccc4ce8052803f003412a400b804600b40018017014618140fb8125001a066400981cf0016007a00bc023000600340098017010a09240cc84350c221d7433e825515e5006e00d895b05d100665cc81a4802f000c3ad80a28027004c007817500a2004e009807900620d1c32f850903de009400b85dd0bb6025c38081210b8d004e0118003002600c40068249039e02d40cc850903de01dc047817914620a3c09d88c28027008c0018175002604940068199039e10fc55180a50eae242c0d983090a0e275c469400d8032003427e804e80331acc006c003003200340de81b3045202fa006c0670019006614f800d801a009c0188018801b0034028800e801b000c0118509039e049400980d703ee008401880c9001a044201cc0230fa62e1a005c003004600ac05a82e907be19f4005402b8006071a011c0030119006628483f311be008c000801902ba1d944cf814302e600ac4e285cb0b9a12e2019c479051a18ba000c04b0001009602a800080471ee4000401d8efe000200bcc67000100164e080008007))) (q (ReplayFast.packedGroup 3 0x8c0018005034a0a3c05a8011039e0fcc24283d30daa00e4187875d05a60b6c16b800108ca0f140958a3b138a04ec0c78265162e06cc21c8b4702ce061409c401180360024011800d00061ad421787610e1e004405f40198b1e006200ac017000a002c001801b004600340098009005600543b0870f0ebe1ccc3ae8465055216542c7828f016a28ec00c80bf034a001c4f681cf03b20e2c4f780c500f500661a78004802b000c00680230012001405a8035039e01ac002800b000d00260ba8005802e03040578017004600ac009800d0006006c005828f016a00140fb81b3024a076c54f82850ed208ec25d80371256) (q (ReplayFast.packedGroup 2 0x5600b80230012004c00d80050056000c05a8019033210d40528011051e1d5c1d18231002a006c011802b001a002423880908033031c00240158382073a008c0170012008c006801b000600440cc80b5086a02943ae8465026e0694184858f138d00460018015037a0064000c00d002e006c004802b0026) (ReplayFast.packedGroup 1 0x578013004600340018009002e00140058011051e00540d285ad001e073c00380010379))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476843 : (runProg 6 (evenMask 217) (s2476843,get4 s2476843 0) p2476843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h29 h52 h58 h64 h76 h84 h107 h113 h115 h122 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u92 := (R u28 Z1375 28)
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476843 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4013,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u57 (R u29 Z1235 29) 57),Z2261,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u1 Z386 1),Z4122,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1541,Z2412,Z3373⟩,⟨(R u71 Z721 71),(R u107 Z1774 107),(R u115 Z2676 115),Z3739⟩,⟨(R u29 Z1022 29),Z2016,Z2797,Z3913⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4050,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1374 u89 89) u123 123),(R Z2302 u61 61),(R u125 Z3194 125)⟩,⟨⟨Z457,Z4150,Z457,Z457⟩,(R Z1582 u93 93),(R Z2458 u64 64),Z3446⟩,⟨Z775,Z1836,(R u84 Z2693 84),Z3805⟩,⟨(R u70 Z1086 70),Z2063,(R u115 Z2833 115),Z3942⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4070,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u29 Z1440 29),Z2342,Z3295⟩,⟨Z607,Z1637,Z2486,Z3569⟩,⟨(R Z868 u20 20),Z1905,Z2754,Z3840⟩,⟨(R u71 Z1139 71),Z2158,(R (R Z2881 u52 52) u64 64),Z3971⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4102,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1494,Z2372,Z3311⟩,⟨(R u70 Z670 70),Z1715,(R (R Z2588 u113 113) u122 122),Z3654⟩,⟨(R u115 (R u84 Z931 84) 115),Z1958,Z2776,Z3878⟩,⟨Z1193,Z2235,(R u57 Z2921 57),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4019 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1312,Z2278,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4136,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u29 Z1550 29),Z2416,Z3380⟩,⟨(R u71 Z729 71),(R u115 (R u107 Z1780 107) 115),(R u115 (R u84 Z2680 84) 115),Z3758⟩,⟨(R (R Z1054 u69 69) u93 93),Z2025,Z2803,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4055,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u28 Z1381 28),Z2329,Z3228⟩,⟨⟨(R Z473 u76 76),Z4159,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1587,Z2462,Z3495⟩,⟨(R Z791 u76 76),Z1850,Z2706,Z3823⟩,⟨(R u70 Z1097 70),(R u57 Z2081 57),(R u115 Z2838 115),Z3948⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4075,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R u29 Z1452 29) u61 61),Z2348,Z3299⟩,⟨(R (R Z630 u69 69) u93 93),Z1661,(R u57 Z2497 57),Z3591⟩,⟨Z876,(R u6 Z1921 6),Z2758,Z3859⟩,⟨(R u71 Z1148 71),(R (R Z2167 u105 105) u122 122),Z2888,Z3977⟩⟩,⟨⟨⟨Z315,Z4108,Z315,Z315⟩,Z1519,Z2380,Z3318⟩,⟨(R u70 Z677 70),Z1725,(R Z2593 u122 122),Z3689⟩,⟨(R u115 Z942 115),(R u7 Z1974 7),Z2783,Z3882⟩,⟨(R u84 Z1200 84),Z2239,(R u57 Z2928 57),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4024 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1320 u89 89) u122 122),Z2287,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z428,Z4140,Z428,Z428⟩,Z1565,(R u107 Z2421 107),Z3388⟩,⟨Z739,(R u115 (R u107 Z1789 107) 115),Z2684,Z3763⟩,⟨(R u6 Z1063 6),Z2040,Z2808,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4060,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u28 Z1388 28),Z2333,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u107 Z516 107),Z4163,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1622,Z2471,Z3524⟩,⟨(R u1 Z811 1),Z1866,(R Z2721 u61 61),Z3828⟩,⟨(R u70 Z1103 70),Z2124,(R u115 Z2843 115),Z3955⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4093,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u29 Z1482 29),Z2359,Z3303⟩,⟨(R u6 Z642 6),(R (R Z1687 u105 105) u113 113),Z2548,Z3611⟩,⟨(R u84 Z884 84),(R u70 Z1941 70),Z2762,Z3863⟩,⟨(R u71 Z1155 71),(R u107 Z2214 107),Z2904,Z3983⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4112,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1525,Z2386,Z3328⟩,⟨(R u7 Z694 7),Z1736,(R u115 Z2639 115),Z3708⟩,⟨(R (R u84 Z999 84) u92 92),(R u71 Z1994 71),Z2787,Z3886⟩,⟨Z1213,Z2243,(R u57 Z3012 57),Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4029 u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),(R Z2297 u61 61),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z440,Z4145,Z440,Z440⟩,Z1570,Z2435,Z3417⟩,⟨Z758,(R Z1824 u52 52),(R u84 Z2688 84),Z3780⟩,⟨(R u6 Z1073 6),Z2051,Z2815,Z3935⟩⟩,⟨⟨⟨Z141,Z4065,Z141,Z141⟩,(R u29 Z1431 29),Z2337,Z3245⟩,⟨⟨(R u29 Z590 29),Z4167,(R u29 Z590 29),(R u29 Z590 29)⟩,Z1633,Z2482,Z3551⟩,⟨(R (R Z840 u89 89) u113 113),Z1879,(R Z2726 u61 61),Z3833⟩,⟨(R u7 Z1120 7),(R Z2142 u58 58),(R u115 Z2850 115),Z3962⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4098,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u29 Z1487 29),Z2367,Z3307⟩,⟨(R u70 Z661 70),Z1701,(R (R Z2565 u52 52) u58 58),Z3620⟩,⟨Z898,(R u70 Z1949 70),Z2767,Z3874⟩,⟨Z1172,(R (R u107 Z2221 107) u123 123),Z2909,Z3989⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4118,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1532 u93 93),Z2398,Z3337⟩,⟨(R u7 Z706 7),Z1744,(R (R u115 Z2645 115) u123 123),Z3715⟩,⟨(R (R u84 Z1003 84) u92 92),(R u71 Z2003 71),Z2792,(R Z3904 u76 76)⟩,⟨(R u57 (R u29 Z1229 29) 57),(R u107 Z2254 107),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4014,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1269,Z2266,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u65 Z396 65),Z4132,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1544,(R u107 Z2413 107),Z3375⟩,⟨(R u71 Z723 71),(R u115 Z1775 115),(R u115 (R u84 Z2677 84) 115),Z3754⟩,⟨(R Z1027 u5 5),Z2019,Z2800,Z3915⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4051,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u28 Z1376 28),(R u125 Z2305 125),Z3204⟩,⟨⟨Z466,Z4151,Z466,Z466⟩,(R Z1583 u93 93),(R Z2459 u64 64),Z3456⟩,⟨Z781,Z1839,Z2700,Z3806⟩,⟨(R u70 Z1089 70),(R u57 Z2070 57),Z2835,(R Z3943 u76 76)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4072,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u29 Z1442 29),Z2343,Z3296⟩,⟨Z610,(R Z1638 u92 92),Z2487,Z3572⟩,⟨(R u84 Z872 84),(R u6 Z1912 6),Z2755,Z3841⟩,⟨(R u71 Z1142 71),Z2161,(R (R Z2884 u52 52) u64 64),Z3973⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4104,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1499,Z2374,Z3312⟩,⟨(R u70 Z673 70),Z1720,(R (R Z2589 u113 113) u122 122),Z3656⟩,⟨(R u115 (R u84 Z933 84) 115),(R u7 Z1962 7),Z2779,Z3879⟩,⟨(R u84 Z1194 84),Z2236,(R u57 Z2922 57),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4020 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2280,(R u125 (R Z3155 u93 93) 125)⟩,⟨⟨Z421,Z4137,Z421,Z421⟩,Z1552,Z2418,Z3382⟩,⟨(R u71 Z730 71),(R u107 Z1783 107),(R u115 Z2681 115),Z3759⟩,⟨(R (R Z1055 u69 69) u93 93),Z2028,Z2804,Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4056,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u28 Z1382 28),Z2330,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z474,Z4160,Z474,Z474⟩,(R Z1611 u64 64),Z2463,Z3496⟩,⟨Z792,Z1851,Z2707,Z3824⟩,⟨(R u70 Z1099 70),(R u57 Z2083 57),(R u115 Z2839 115),Z3949⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4076,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R u29 Z1453 29) u61 61),Z2356,Z3300⟩,⟨Z633,(R u65 Z1670 65),(R u57 Z2505 57),Z3593⟩,⟨Z878,(R u6 Z1925 6),Z2759,Z3860⟩,⟨(R u71 Z1150 71),(R (R Z2168 u105 105) u122 122),Z2894,Z3978⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4109,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1520,Z2381,Z3319⟩,⟨(R u70 Z679 70),Z1727,(R u115 Z2626 115),Z3690⟩,⟨(R u84 Z978 84),(R u7 Z1978 7),Z2784,Z3883⟩,⟨(R u84 Z1202 84),Z2240,(R (R (R u57 Z2929 57) u58 58) u61 61),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4025 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1322,Z2289,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z431,Z4142,Z431,Z431⟩,Z1566,(R u107 Z2425 107),Z3390⟩,⟨Z746,Z1799,Z2685,Z3775⟩,⟨(R u6 Z1067 6),Z2043,Z2809,Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4061,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u28 Z1391 28),Z2334,(R Z3236 u64 64)⟩,⟨⟨(R u107 Z519 107),Z4164,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1627,Z2472,Z3545⟩,⟨(R u65 Z821 65),Z1869,(R Z2722 u61 61),Z3829⟩,⟨Z1105,(R Z2138 u58 58),(R u115 Z2844 115),Z3957⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4094,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u29 Z1483 29),Z2360,Z3304⟩,⟨(R u6 Z647 6),Z1693,Z2560,Z3613⟩,⟨(R u84 Z886 84),(R u70 Z1944 70),Z2764,Z3866⟩,⟨(R u71 Z1156 71),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2906,Z3984⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4114,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1526,Z2390,Z3331⟩,⟨(R u7 Z695 7),Z1741,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3710⟩,⟨(R u84 Z1000 84),(R u71 Z1997 71),Z2788,Z3898⟩,⟨(R u57 Z1220 57),(R u107 Z2250 107),Z3052,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4030 u76 76),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R Z2299 u61 61),(R u125 Z3186 125)⟩,⟨⟨Z443,Z4146,Z443,Z443⟩,Z1578,Z2437,Z3441⟩,⟨Z760,Z1826,(R u84 Z2689 84),Z3782⟩,⟨(R u6 Z1074 6),Z2054,Z2820,Z3937⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4066,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u29 Z1433 29),Z2339,(R Z3262 u123 123)⟩,⟨(R u29 Z596 29),(R Z1634 u92 92),Z2483,Z3563⟩,⟨Z845,Z1883,(R u125 Z2735 125),Z3835⟩,⟨(R u7 Z1124 7),(R Z2143 u58 58),Z2856,Z3963⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4099,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u29 Z1488 29),Z2368,Z3308⟩,⟨(R u70 Z664 70),Z1705,(R Z2566 u58 58),Z3625⟩,⟨(R u84 Z926 84),(R u70 Z1950 70),Z2768,Z3875⟩,⟨Z1178,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2910,Z3990⟩⟩,⟨⟨⟨Z368,Z4119,Z368,Z368⟩,Z1534,(R Z2404 u43 43),Z3339⟩,⟨(R u71 Z714 71),Z1745,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3733⟩,⟨Z1004,(R u71 Z2004 71),Z2793,Z3908⟩,⟨(R u57 Z1231 57),(R u107 Z2255 107),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4016 u76 76),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u28 Z1281 28),(R Z2275 u76 76),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u65 Z399 65),Z4133,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u29 Z1547 29),(R u107 Z2414 107),Z3376⟩,⟨(R u71 Z726 71),(R u107 Z1777 107),(R u115 Z2678 115),Z3756⟩,⟨Z1031,Z2022,Z2801,Z3917⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4052,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u28 Z1378 28),(R u125 Z2318 125),(R Z3210 u122 122)⟩,⟨⟨(R Z468 u76 76),Z4152,(R Z468 u76 76),(R Z468 u76 76)⟩,(R Z1584 u93 93),(R Z2460 u64 64),Z3472⟩,⟨(R Z786 u76 76),Z1840,Z2703,Z3809⟩,⟨(R u70 Z1091 70),(R u57 Z2072 57),Z2836,(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4073,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R u29 Z1450 29) u61 61),Z2345,Z3297⟩,⟨Z619,(R Z1639 u92 92),(R u57 Z2493 57),Z3575⟩,⟨(R u84 Z873 84),(R u6 Z1914 6),Z2756,Z3854⟩,⟨(R u71 Z1144 71),(R (R Z2164 u105 105) u122 122),(R (R Z2885 u52 52) u64 64),Z3974⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4105,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1500,Z2377,Z3314⟩,⟨(R u70 Z674 70),Z1721,(R (R Z2591 u113 113) u122 122),Z3663⟩,⟨(R u115 Z937 115),(R u7 Z1967 7),Z2780,Z3880⟩,⟨(R u84 Z1196 84),Z2237,(R u57 Z2926 57),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4021 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2283,Z3158⟩,⟨⟨Z424,Z4138,Z424,Z424⟩,Z1553,(R u107 Z2419 107),Z3384⟩,⟨(R u71 Z732 71),(R u115 Z1784 115),(R u115 (R u84 Z2682 84) 115),Z3760⟩,⟨(R (R Z1056 u69 69) u93 93),Z2033,Z2805,Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4058,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u28 Z1385 28),Z2331,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,Z1616,Z2464,Z3519⟩,⟨(R u1 Z798 1),Z1852,Z2710,Z3826⟩,⟨(R u70 Z1100 70),Z2117,Z2840,Z3950⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4090,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R u29 Z1454 29) u61 61),Z2357,Z3301⟩,⟨(R u6 Z638 6),(R u65 Z1673 65),(R u57 Z2506 57),Z3595⟩,⟨Z880,(R u70 Z1935 70),Z2760,Z3861⟩,⟨(R u71 Z1152 71),(R u107 Z2201 107),Z2895,(R Z3979 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4110,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1522,Z2382,Z3320⟩,⟨Z682,Z1730,(R u115 Z2627 115),Z3696⟩,⟨(R u84 Z990 84),(R u71 Z1991 71),Z2785,Z3884⟩,⟨Z1204,Z2241,(R u57 Z3000 57),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4027 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1348,Z2291,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z434,Z4143,Z434,Z434⟩,Z1567,(R u107 Z2427 107),Z3412⟩,⟨Z752,(R Z1820 u52 52),(R u84 Z2686 84),Z3776⟩,⟨(R u6 Z1069 6),Z2045,Z2810,Z3933⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4062,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u28 Z1394 28),Z2335,(R Z3237 u61 61)⟩,⟨⟨(R Z521 u76 76),Z4165,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1628,Z2473,Z3546⟩,⟨(R u65 Z824 65),(R Z1874 u5 5),(R Z2724 u61 61),Z3830⟩,⟨(R u7 Z1113 7),(R Z2140 u58 58),(R u115 Z2845 115),Z3958⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4095,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u29 Z1484 29),Z2361,Z3305⟩,⟨(R u6 Z651 6),Z1695,(R (R Z2562 u52 52) u58 58),Z3617⟩,⟨Z889,(R u70 Z1946 70),Z2765,Z3868⟩,⟨Z1158,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2907,Z3985⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4115,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1528 u93 93),Z2392,Z3333⟩,⟨(R u7 Z700 7),Z1742,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3712⟩,⟨(R (R u84 Z1001 84) u92 92),(R u71 Z2000 71),Z2790,Z3900⟩,⟨(R u57 (R u29 Z1223 29) 57),(R u107 Z2251 107),(R (R (R Z3073 u52 52) u58 58) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4031 u76 76),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R Z2300 u61 61),(R u125 Z3187 125)⟩,⟨⟨Z453,Z4148,Z453,Z453⟩,Z1579,Z2444,Z3443⟩,⟨Z768,Z1828,(R u84 Z2691 84),Z3801⟩,⟨(R u6 Z1076 6),Z2059,Z2821,Z3938⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4068,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u29 Z1436 29),Z2340,Z3291⟩,⟨(R u29 Z599 29),(R Z1635 u92 92),Z2484,Z3564⟩,⟨Z854,(R Z1900 u69 69),(R Z2749 u113 113),Z3837⟩,⟨(R u7 Z1126 7),Z2154,Z2859,Z3965⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4100,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u29 Z1490 29),Z2369,Z3309⟩,⟨(R u70 Z667 70),Z1707,(R (R Z2567 u52 52) u58 58),Z3635⟩,⟨(R u115 (R u84 Z928 84) 115),(R u70 Z1951 70),Z2770,Z3876⟩,⟨(R Z1184 u20 20),Z2223,Z2911,Z3991⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4120,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u29 Z1535 29),(R Z2408 u43 43),Z3341⟩,⟨(R u71 Z717 71),Z1746,(R u115 Z2674 115),Z3735⟩,⟨(R u29 Z1013 29),Z2005,Z2794,Z3909⟩,⟨(R u57 Z1232 57),(R u107 Z2257 107),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4017 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1294 u58 58),Z2276,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u65 Z405 65),Z4135,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u29 Z1549 29),(R u107 Z2415 107),Z3378⟩,⟨(R u71 Z727 71),(R u115 Z1778 115),(R u115 Z2679 115),Z3757⟩,⟨(R (R Z1051 u69 69) u93 93),Z2023,Z2802,Z3918⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4054,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u28 Z1379 28),(R Z2324 u105 105),Z3211⟩,⟨⟨(R Z469 u76 76),Z4158,(R Z469 u76 76),(R Z469 u76 76)⟩,(R Z1586 u93 93),(R Z2461 u64 64),Z3491⟩,⟨(R Z787 u76 76),Z1846,Z2704,Z3817⟩,⟨(R u70 Z1095 70),(R u57 Z2074 57),(R u115 Z2837 115),Z3947⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4074,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R u29 Z1451 29) u61 61),Z2346,Z3298⟩,⟨(R (R Z627 u69 69) u93 93),(R u1 Z1658 1),(R u57 Z2496 57),Z3589⟩,⟨(R u84 Z875 84),(R u6 Z1915 6),Z2757,Z3858⟩,⟨(R u71 Z1146 71),(R (R Z2166 u105 105) u122 122),Z2887,Z3975⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4106,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1518,Z2379,Z3317⟩,⟨(R u70 Z676 70),Z1724,(R (R Z2592 u113 113) u122 122),Z3670⟩,⟨(R u115 Z939 115),(R u7 Z1968 7),Z2782,Z3881⟩,⟨Z1198,Z2238,(R u57 Z2927 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4023 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2285,Z3178⟩,⟨⟨Z425,Z4139,Z425,Z425⟩,Z1559,(R u107 Z2420 107),Z3386⟩,⟨Z735,(R u115 (R u107 Z1786 107) 115),(R u115 (R u84 Z2683 84) 115),Z3762⟩,⟨Z1057,Z2034,Z2806,Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4059,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u28 Z1387 28),Z2332,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u107 Z513 107),Z4162,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1617,Z2465,Z3521⟩,⟨(R u1 Z802 1),Z1860,Z2712,Z3827⟩,⟨(R u70 Z1102 70),Z2122,Z2841,Z3953⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4091,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1481,Z2358,Z3302⟩,⟨(R u6 Z641 6),(R u65 Z1679 65),Z2541,Z3596⟩,⟨(R u84 Z882 84),(R u70 Z1938 70),Z2761,Z3862⟩,⟨(R u71 Z1153 71),(R u107 Z2205 107),Z2901,(R Z3980 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4111,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1523,Z2385,Z3321⟩,⟨Z686,Z1733,(R u115 Z2630 115),Z3707⟩,⟨(R (R u84 Z998 84) u92 92),(R u71 Z1993 71),Z2786,Z3885⟩,⟨(R u84 Z1207 84),Z2242,(R u57 Z3003 57),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4028 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1365,Z2294,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z437,Z4144,Z437,Z437⟩,Z1569,Z2432,Z3415⟩,⟨Z755,(R Z1823 u52 52),Z2687,Z3778⟩,⟨(R u6 Z1071 6),Z2049,Z2814,Z3934⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4064,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u29 Z1430 29),Z2336,(R u125 Z3241 125)⟩,⟨⟨Z580,Z4166,Z580,Z580⟩,Z1629,Z2476,Z3550⟩,⟨(R u65 Z830 65),(R Z1875 u5 5),(R Z2725 u61 61),Z3831⟩,⟨(R u7 Z1118 7),(R Z2141 u58 58),(R u115 Z2849 115),Z3961⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4097,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u29 Z1485 29),Z2366,Z3306⟩,⟨Z656,Z1696,(R (R Z2563 u52 52) u58 58),Z3619⟩,⟨Z896,(R u70 Z1947 70),Z2766,Z3873⟩,⟨Z1163,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2908,Z3986⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4116,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1531 u93 93),Z2396,Z3335⟩,⟨(R u7 Z701 7),Z1743,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3713⟩,⟨(R (R u84 Z1002 84) u92 92),(R u71 Z2002 71),Z2791,Z3902⟩,⟨(R u57 Z1225 57),(R u107 Z2252 107),(R (R Z3099 u122 122) u123 123),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4048,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1373 u92 92) u123 123),(R Z2301 u61 61),(R u125 Z3192 125)⟩,⟨⟨Z454,Z4149,Z454,Z454⟩,(R Z1581 u93 93),(R Z2456 u64 64),Z3445⟩,⟨Z769,Z1832,(R u84 Z2692 84),Z3803⟩,⟨(R u6 Z1077 6),Z2060,(R Z2829 u51 51),Z3940⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4069,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u29 Z1439 29),Z2341,Z3294⟩,⟨(R Z602 u5 5),(R Z1636 u92 92),Z2485,Z3566⟩,⟨(R Z866 u20 20),(R Z1901 u69 69),Z2753,Z3839⟩,⟨(R u7 Z1130 7),Z2156,(R (R Z2880 u52 52) u64 64),Z3969⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4101,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u29 Z1491 29),Z2371,Z3310⟩,⟨(R u70 Z668 70),Z1710,Z2583,Z3653⟩,⟨(R u84 Z929 84),Z1952,Z2771,Z3877⟩,⟨(R Z1186 u20 20),Z2234,(R u57 Z2920 57),Z3992⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4121,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u29 Z1538 29),(R u107 Z2409 107),Z3372⟩,⟨(R u71 Z720 71),Z1747,(R u115 Z2675 115),Z3737⟩,⟨(R u29 Z1019 29),Z2011,Z2796,Z3910⟩,⟨(R u57 (R u29 Z1234 29) 57),Z2260,(R u125 (R u121 Z3132 121) 125),Z4012⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476843 ok2476843)
