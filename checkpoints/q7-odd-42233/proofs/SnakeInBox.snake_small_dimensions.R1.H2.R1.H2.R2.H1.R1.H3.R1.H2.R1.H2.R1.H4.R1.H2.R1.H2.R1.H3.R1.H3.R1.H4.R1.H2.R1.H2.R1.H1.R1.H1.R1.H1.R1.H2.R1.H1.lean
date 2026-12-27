import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1831820 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 14093884496544365527102) (lf 548883) (lf 548883)) (node (lf 7315234859) (lf 1753174) (lf 7315234859) (lf 7315234859)) (lf 47833655337027) (lf 69825364418591)) (node (node (lf 1252047977422446610) (lf 3244331) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 12148170915) (lf 5436448843) (lf 108203214782563297027211302)) (node (node (lf 12684861589) (lf 3440987) (lf 12684861589) (lf 12684861589)) (lf 34638576115739) (lf 1080987069898653896) (lf 139104127639757)) (node (node (lf 99517413499043) (lf 123155503644696) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405487) (lf 1008925627905540248) (lf 8892402629997261095088))) (node (node (node (lf 147339658756124) (lf 3449251) (lf 147339658756124) (lf 147339658756124)) (node (lf 3288719403) (lf 131956428636256) (lf 3288719403) (lf 3288719403)) (lf 127007486173379) (lf 140202699579599)) (node (node (lf 84628054252196339615170568) (lf 3440955) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 846777897163571364) (lf 15906513101) (lf 57731273269289)) (node (node (lf 14966595743) (lf 3408231) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 981902380672499858) (lf 69826572574799)) (node (node (lf 127005338443943) (lf 128654135607336) (lf 127005338443943) (lf 127005338443943)) (lf 1581121) (lf 999920078253867162) (lf 811091))) (node (node (node (lf 3422724115) (lf 3293455) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959783715651750) (lf 139654083887216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 110514274869385) (lf 123710025179345)) (node (node (lf 50031738724379) (lf 3211591) (lf 50031738724379) (lf 50031738724379)) (lf 104465551376534) (lf 14027448523) (lf 59930565173323)) (node (node (lf 10625612834976808796184) (lf 3482023) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115557187765) (lf 119311441748119) (lf 140203773485287)) (node (node (lf 128104447402149) (lf 105565599039546) (lf 128104447402149) (lf 128104447402149)) (lf 869299194305118384) (lf 68725987057693) (lf 1900728))) (node (node (node (lf 3556941843) (lf 3195163) (lf 3556941843) (lf 3556941843)) (lf 106114751766697) (lf 50032947060803) (lf 7181459523)) (node (node (lf 2214830107) (lf 3342673) (lf 2214830107) (lf 2214830107)) (lf 1515673) (lf 62128917192781) (lf 1071986469458493610)) (node (node (lf 3422871587) (lf 3506557) (lf 3422871587) (lf 3422871587)) (lf 7084401006900703232156) (lf 5973401625) (lf 62129856946225)) (node (node (lf 32438747488291) (lf 126456722931776) (lf 32438747488291) (lf 32438747488291)) (lf 14161600707) (lf 1826911) (lf 14020088513050675347548)))) (node (node (node (node (lf 1597603) (lf 17114710206) (lf 1597603) (lf 1597603)) (node (lf 11879686315) (lf 138552827412566) (lf 11879686315) (lf 11879686315)) (lf 56630687899719) (lf 140202833862875)) (node (node (lf 118208171548823) (lf 3522861) (lf 118208171548823) (lf 118208171548823)) (lf 1466515) (lf 6241787981) (lf 128108608413863)) (node (node (lf 2214846487) (lf 3342687) (lf 2214846487) (lf 2214846487)) (lf 94905178115550791936065562) (lf 680003) (lf 1135039063399416012)) (node (node (lf 98967590576290) (lf 131951596797976) (lf 98967590576290) (lf 98967590576290)) (lf 12953575583) (lf 104576584816600607743361050) (lf 974965))) (node (node (node (lf 13691617436) (lf 3383707) (lf 13691617436) (lf 13691617436)) (node (lf 7449600047) (lf 1917034) (lf 7449600047) (lf 7449600047)) (lf 1035941177416278210) (lf 9371954918371161194654)) (node (node (lf 119307280507029) (lf 3277119) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163456660) (lf 8707854109071898132676) (lf 132506789404841)) (node (node (lf 12819095703) (lf 3539303) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 12544200349672228290580) (lf 69826438291535)) (node (node (lf 15503515811) (lf 102266661453876) (lf 15503515811) (lf 15503515811)) (lf 11806208975238779568176) (lf 1810525) (lf 1859795))) (node (node (node (lf 10134659219) (lf 3227925) (lf 10134659219) (lf 10134659219)) (lf 62126769446959) (lf 128107668906183) (lf 123709890961569)) (node (node (lf 10404224882845128286226) (lf 3408201) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638497305) (lf 13893198023) (lf 109412288176133265261609034)) (node (node (lf 106113677893785) (lf 3424627) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665325) (lf 122609976631495) (lf 140203773485231)) (node (node (lf 128104984289445) (lf 123157785346106) (lf 128104984289445) (lf 128104984289445)) (lf 869298094524989600) (lf 123709890977997) (lf 15571026104))) (node (node (node (lf 3557007381) (lf 3178785) (lf 3557007381) (lf 3557007381)) (lf 864788446912544936) (lf 12175256455500821782594) (lf 15504007363)) (node (node (lf 2214830101) (lf 3473749) (lf 2214830101) (lf 2214830101)) (lf 101716973658265) (lf 114912858317001) (lf 68727060930667)) (node (node (lf 15235063971) (lf 3408255) (lf 15235063971) (lf 15235063971)) (lf 9298010295745849426076) (lf 6510288969) (lf 13577312605488510795824)) (node (node (lf 129204361732267) (lf 139650862661696) (lf 129204361732267) (lf 129204361732267)) (lf 8338874188302428700867) (lf 53332690034719) (lf 14020088509751603462204)))) (node (node (node (node (lf 145138219417609) (lf 3162371) (lf 145138219417609) (lf 145138219417609)) (node (lf 11879686309) (lf 126458467762266) (lf 11879686309) (lf 11879686309)) (lf 12027736550504854511682) (lf 123710025162911)) (node (node (lf 14429708439) (lf 3391797) (lf 14429708439) (lf 14429708439)) (lf 33538661834773) (lf 7315628109) (lf 1071984270166999238)) (node (node (lf 4228112411) (lf 3473761) (lf 4228112411) (lf 4228112411)) (lf 103916399583387) (lf 5839151123) (lf 1135039063399170220)) (node (node (lf 56627600613411) (lf 102265856147496) (lf 56627600613411) (lf 56627600613411)) (lf 12819325103) (lf 121510733439179) (lf 958515))) (node (node (node (lf 148439304618014) (lf 3244301) (lf 148439304618014) (lf 148439304618014)) (node (lf 12819243183) (lf 128658296356966) (lf 12819243183) (lf 12819243183)) (lf 1646665) (lf 53332689952801)) (node (node (lf 119307817394325) (lf 3440961) (lf 119307817394325) (lf 119307817394325)) (lf 12416508055) (lf 6376005711) (lf 16175145161)) (node (node (lf 1318945) (lf 3309933) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 12544308438262711091220) (lf 140203907735787)) (node (node (lf 26940786663461) (lf 119858847760436) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421881) (lf 53332555816989) (lf 1024117))) (node (node (node (lf 10403111059) (lf 3227927) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 128106595131529) (lf 1013431976714764448)) (node (node (lf 120409073885339) (lf 3162443) (lf 120409073885339) (lf 120409073885339)) (lf 12416622761) (lf 16040714439) (lf 130307900334283)) (node (node (lf 1008894837821505688) (lf 3449251) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 139100906021021) (lf 999917878962176198) (lf 9372026984762366017710)) (node (node (lf 8560118009301034123428) (lf 131953878499386) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 139103053766813) (lf 8389615675))) (node (node (node (lf 99516339658901) (lf 3227943) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 129207314784459) (lf 1053968771877191842)) (node (node (lf 6241361941) (lf 3408215) (lf 6241361941) (lf 6241361941)) (lf 12953526441) (lf 132506252353743) (lf 68726792478765)) (node (node (lf 15235113123) (lf 3539327) (lf 15235113123) (lf 15235113123)) (lf 35738356244511) (lf 12691792317210438467608) (lf 132507192107185)) (node (node (lf 102816082649251) (lf 1638472) (lf 102816082649251) (lf 102816082649251)) (lf 5167980613) (lf 69825498701903) (lf 16980345020)))) (node (node (node (node (lf 13423149193) (lf 3227907) (lf 13423149193) (lf 13423149193)) (node (lf 15906218149) (lf 139652607492186) (lf 15906218149) (lf 15906218149)) (lf 118211393167559) (lf 140202699612375)) (node (node (lf 13745439023113) (lf 3522869) (lf 13745439023113) (lf 13745439023113)) (lf 93091568025196665124454420) (lf 14832738507) (lf 1071983720075411622)) (node (node (lf 6375858207) (lf 3195235) (lf 6375858207) (lf 6375858207)) (lf 855787295844221082) (lf 14430134467) (lf 62129856929871)) (node (node (lf 96218610196643) (lf 119858042454056) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 122610245066907) (lf 974899))) (node (node (node (lf 13825851550) (lf 3162383) (lf 13825851550) (lf 13825851550)) (node (lf 16040452267) (lf 131957099724906) (lf 16040452267) (lf 16040452267)) (lf 99135754527523827993837576) (lf 12986944728738600452128)) (node (node (lf 7969822190145161560200) (lf 3547567) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954128038) (lf 6375989319) (lf 1925227)) (node (node (lf 35736342732825) (lf 3375473) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311901) (lf 103367511432038939215151126) (lf 132507192058063)) (node (node (lf 89464347826474012186542088) (lf 128654940913716) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691323553) (lf 68725718605901) (lf 8523800663))) (node (node (node (lf 7748434236364146507923) (lf 3424537) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849709) (lf 8560262138234951729288) (lf 1859683)) (node (node (lf 120409073868947) (lf 3342667) (lf 120409073868947) (lf 120409073868947)) (lf 12953526425) (lf 53331750412361) (lf 131407411962027)) (node (node (lf 2617548835) (lf 3391869) (lf 2617548835) (lf 2617548835)) (lf 139101174472877) (lf 999917328870719638) (lf 9372022478413690945710)) (node (node (lf 8560118009301034107016) (lf 117660629778496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 1008927827197264028) (lf 8255266907))) (node (node (node (lf 1237015) (lf 3457321) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 129207314768067) (lf 108203214782563847118798918)) (node (node (lf 14832345243) (lf 3539287) (lf 14832345243) (lf 14832345243)) (lf 34638710399027) (lf 1008921229322191048) (lf 13429788191944845393964)) (node (node (lf 29140078370853) (lf 105563317338136) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 14564384921) (lf 132507057856689)) (node (node (lf 837765199746654370) (lf 138551887888456) (lf 837765199746654370) (lf 837765199746654370)) (lf 13423386818) (lf 52232909938719) (lf 69826438225983))))) (node (node (node (node (node (lf 141841429446674) (lf 14093884494345342271550) (lf 141841429446674) (lf 141841429446674)) (node (lf 7315267629) (lf 126458199326806) (lf 7315267629) (lf 7315267629)) (lf 56629748359235) (lf 105784551419033653416149022)) (node (node (lf 10268893331) (lf 3260715) (lf 10268893331) (lf 10268893331)) (lf 12148170899) (lf 5167996997) (lf 128108608643271)) (node (node (lf 14832345237) (lf 3490139) (lf 14832345237) (lf 14832345237)) (lf 34638576050203) (lf 1728595) (lf 139104127639725)) (node (node (lf 99517413531813) (lf 1245208) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405471) (lf 1794139) (lf 1085498367919390896))) (node (node (node (lf 1417373) (lf 3482023) (lf 1417373) (lf 1417373)) (node (lf 7449485359) (lf 138553498501216) (lf 7449485359) (lf 7449485359)) (lf 127008023044291) (lf 140202699579551)) (node (node (lf 84628054252200188107210760) (lf 3522875) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 846777897163571348) (lf 14832738501) (lf 62129453998121)) (node (node (lf 10671579287) (lf 3424615) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 5973368853) (lf 69826572574767)) (node (node (lf 15503532199) (lf 131952670539816) (lf 15503532199) (lf 15503532199)) (lf 35738356260897) (lf 999920078253801626) (lf 811059))) (node (node (node (lf 1812127763) (lf 3326223) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 139654889193596) (lf 1450033) (lf 1450033)) (lf 119311039013063) (lf 123710025179297)) (node (node (lf 50029859659795) (lf 3227975) (lf 50029859659795) (lf 50029859659795)) (lf 1515577) (lf 14027448519) (lf 59930565173291)) (node (node (lf 106113677910169) (lf 3539313) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187757) (lf 122610110881991) (lf 131407411994831)) (node (node (lf 128104984289447) (lf 109963645616186) (lf 128104984289447) (lf 128104984289447)) (lf 869299194305118368) (lf 8389369933) (lf 1769656))) (node (node (node (lf 29139004497941) (lf 3244315) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833321) (lf 58829979623499) (lf 7181459491)) (node (node (lf 1946378261) (lf 3375445) (lf 1946378261) (lf 1946378261)) (lf 106115288703145) (lf 62128917192777) (lf 1062978719843958954)) (node (node (lf 6644129827) (lf 3539325) (lf 6644129827) (lf 6644129827)) (lf 9298023808194401697964) (lf 53332287348809) (lf 62129722695729)) (node (node (lf 58827831861283) (lf 128655746220096) (lf 58827831861283) (lf 58827831861283)) (lf 15235342531) (lf 53332690034775) (lf 14020088513050675347516)))) (node (node (node (node (lf 13020446866) (lf 17114579134) (lf 13020446866) (lf 13020446866)) (node (lf 11611234469) (lf 139652339056726) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 123710025195679)) (node (node (lf 14429659287) (lf 3522863) (lf 14429659287) (lf 14429659287)) (lf 12550824099) (lf 7315529805) (lf 131407143526599)) (node (node (lf 4228128799) (lf 3375457) (lf 4228128799) (lf 4228128799)) (lf 105016045559979) (lf 679955) (lf 1135039063399415980)) (node (node (lf 98967590600869) (lf 138548666662936) (lf 98967590600869) (lf 98967590600869)) (lf 17114341567) (lf 122610379350227) (lf 1007733))) (node (node (node (lf 385055) (lf 3178761) (lf 385055) (lf 385055)) (node (lf 91277957943850287122169894) (lf 1966192) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1035945575462789314) (lf 9371954918371161129118)) (node (node (lf 119307817394327) (lf 3350935) (lf 119307817394327) (lf 119307817394327)) (lf 12416606375) (lf 1695823) (lf 15638257865)) (node (node (lf 14966579351) (lf 3359083) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 12544308438262711205908) (lf 69826438291503)) (node (node (lf 15503581351) (lf 105565196386356) (lf 15503581351) (lf 15503581351)) (lf 11806208975238779568160) (lf 6510321755) (lf 1859763))) (node (node (node (lf 10403094675) (lf 3277077) (lf 10403094675) (lf 10403094675)) (lf 35737416605737) (lf 128106595147913) (lf 123709622460577)) (node (node (lf 10404368998033204142098) (lf 3424585) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953443865) (lf 14966972619) (lf 109412288176133265261609002)) (node (node (lf 123708011454621) (lf 3473779) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665309) (lf 122609976631447) (lf 140203773452495)) (node (node (lf 101716168319113) (lf 1523770) (lf 101716168319113) (lf 101716168319113)) (lf 4765294659) (lf 139103322218715) (lf 8523849851))) (node (node (node (lf 10182836931263069331474) (lf 3277089) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1080961229026328744) (lf 12175328513094859710530) (lf 15504007331)) (node (node (lf 4093911069) (lf 3490133) (lf 4093911069) (lf 4093911069)) (lf 12416622761) (lf 123709085573325) (lf 62129722712141)) (node (node (lf 11476983971) (lf 3441023) (lf 11476983971) (lf 11476983971)) (lf 9298023808193998979228) (lf 6510288921) (lf 13577312605488242360368)) (node (node (lf 102815948431523) (lf 117661166649416) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 53332690001999) (lf 139104127525053)))) (node (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685025453) (lf 128657491050586) (lf 12685025453) (lf 12685025453)) (lf 113812943986883) (lf 140202833862863)) (node (node (lf 963857191877664914) (lf 3424565) (lf 963857191877664914) (lf 963857191877664914)) (lf 93091568025198314593337380) (lf 100344827939109294114947140) (lf 1071984270166999206)) (node (node (lf 6375596059) (lf 3490145) (lf 6375596059) (lf 6375596059)) (lf 105015911276699) (lf 6107586627) (lf 1957999)) (node (node (lf 56628003282983) (lf 105564391079976) (lf 56628003282983) (lf 56628003282983)) (lf 12819325087) (lf 121510733439131) (lf 1007735))) (node (node (node (lf 1433759) (lf 3260685) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 131956831289446) (lf 16040468655) (lf 16040468655)) (lf 44535120453701) (lf 53332555735073)) (node (node (lf 6789122479188201341064) (lf 3473729) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819259559) (lf 7449747535) (lf 16175145129)) (node (node (lf 35736342749209) (lf 3342701) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977645) (lf 1761367) (lf 132507192090831)) (node (node (lf 31339370061861) (lf 123157382692916) (lf 31339370061861) (lf 31339370061861)) (lf 106115691421873) (lf 6241869901) (lf 8389566517))) (node (node (node (lf 14161207443) (lf 3277079) (lf 14161207443) (lf 14161207443)) (lf 11216124835161333678124) (lf 8560262142083443769540) (lf 1013431976714698912)) (node (node (lf 102815008776339) (lf 3195211) (lf 102815008776339) (lf 102815008776339)) (lf 12416622745) (lf 16040845519) (lf 130307900334251)) (node (node (lf 1008911880453079196) (lf 3187075) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557138605) (lf 999917878962176150) (lf 8855513644349823500462)) (node (node (lf 8560081976655523119240) (lf 138550948364346) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644359235) (lf 139103322218701) (lf 8523833451))) (node (node (node (lf 85772108734610) (lf 3375401) (lf 85772108734610) (lf 85772108734610)) (lf 3959857203) (lf 120410416439491) (lf 1892455)) (node (node (lf 10805813403) (lf 3424599) (lf 10805813403) (lf 10805813403)) (lf 12953526425) (lf 123709085556937) (lf 68727060930637)) (node (node (lf 8338730055520019054755) (lf 92369177608216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823350956091) (lf 15101272279) (lf 132507192074449)) (node (node (lf 129204361715875) (lf 126457259802696) (lf 129204361715875) (lf 129204361715875)) (lf 1459208065542299714) (lf 69825498701855) (lf 139104060407996)))) (node (node (node (node (lf 368669) (lf 3326211) (lf 368669) (lf 368669)) (node (lf 15906349229) (lf 1835104) (lf 15906349229) (lf 15906349229)) (lf 127007486189767) (lf 122610245099679)) (node (node (lf 18143619768329) (lf 3178809) (lf 18143619768329) (lf 18143619768329)) (lf 103916265447589) (lf 15906480331) (lf 1908841)) (node (node (lf 86441664369572614550798358) (lf 3228003) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855787295844155546) (lf 14430134419) (lf 62129856929839)) (node (node (lf 11342766243) (lf 123156577386536) (lf 11342766243) (lf 11342766243)) (lf 17114325167) (lf 122610245001371) (lf 1007715))) (node (node (node (lf 1204243) (lf 3211535) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 138554169589866) (lf 12819226791) (lf 12819226791)) (lf 99135754527527676485877768) (lf 12986944728738332016672)) (node (node (lf 1269787) (lf 3178821) (lf 1269787) (lf 1269787)) (lf 104465954128022) (lf 7449731143) (lf 61030211084387)) (node (node (lf 53328528777241) (lf 3408241) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810925) (lf 103367511405016791359471638) (lf 132507192058031)) (node (node (lf 89464347826477860678582280) (lf 131953475846196) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115557171377) (lf 6510321741) (lf 7986798679))) (node (node (node (lf 1220629) (lf 3490073) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 8560262142083443769480) (lf 7181492323)) (node (node (lf 837756402579759250) (lf 3375437) (lf 837756402579759250) (lf 837756402579759250)) (lf 1581241) (lf 62127843434569) (lf 129207851638955)) (node (node (lf 2885984291) (lf 3416479) (lf 2885984291) (lf 2885984291)) (lf 139101174472861) (lf 1777753) (lf 1974385)) (node (node (lf 1400875) (lf 119859653066816) (lf 1400875) (lf 1400875)) (lf 14161584323) (lf 1135030266232520860) (lf 8255266875))) (node (node (node (lf 47830433718291) (lf 3522857) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 981897982156300482) (lf 108203214782563847118798886)) (node (node (lf 10805813397) (lf 3178841) (lf 10805813397) (lf 10805813397)) (lf 34638710399019) (lf 1080978823360118984) (lf 139104396091627)) (node (node (lf 1315075283132653602) (lf 109961363914776) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 69823216705567) (lf 15101272265) (lf 132506789224625)) (node (node (lf 1053937981860438178) (lf 139651399532616) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13691822274) (lf 69825364451407) (lf 14093884496544902529118))))) (node (node (node (node (node (lf 1335443) (lf 115457101795695841518534718) (lf 1335443) (lf 1335443)) (node (lf 7315365933) (lf 128657222615126) (lf 7315365933) (lf 7315365933)) (lf 47834058006599) (lf 123710025195735)) (node (node (lf 118207768879251) (lf 3309867) (lf 118207768879251) (lf 118207768879251)) (lf 1532083) (lf 7315497035) (lf 128108608643239)) (node (node (lf 14832607389) (lf 3195229) (lf 14832607389) (lf 14832607389)) (lf 94905178124558541550665770) (lf 712787) (lf 139104396091597)) (node (node (lf 94569275629730) (lf 126454038577176) (lf 94569275629730) (lf 94569275629730)) (lf 140200686117051) (lf 104576584825608357357961290) (lf 1085498367650955440))) (node (node (node (lf 1679517) (lf 3514795) (lf 1679517) (lf 1679517)) (node (lf 3154468903) (lf 139653010145376) (lf 3154468903) (lf 3154468903)) (lf 127008023109831) (lf 9371954918371161194702)) (node (node (lf 84628054252200188107194376) (lf 3277117) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 828761849185206420) (lf 15906480325) (lf 16175145191)) (node (node (lf 12819095707) (lf 3457383) (lf 12819095707) (lf 12819095707)) (lf 35738222026797) (lf 6241804309) (lf 69826438324327)) (node (node (lf 11745419427) (lf 138549740404776) (lf 11745419427) (lf 11745419427)) (lf 35738356162593) (lf 990912328639266970) (lf 679987))) (node (node (node (lf 3422773267) (lf 3490067) (lf 3422773267) (lf 3422773267)) (lf 35737416622121) (lf 128107132035271) (lf 123710025113761)) (node (node (lf 50031738740763) (lf 3342663) (lf 50031738740763) (lf 50031738740763)) (lf 35737953542185) (lf 14966989007) (lf 61030076801099)) (node (node (lf 123705863954585) (lf 3359091) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187741) (lf 122610110881943) (lf 131407411994799)) (node (node (lf 128105521160359) (lf 117660227125306) (lf 128105521160359) (lf 128105521160359)) (lf 869299194305052832) (lf 8389369885) (lf 15571026104))) (node (node (node (lf 1946361877) (lf 3277083) (lf 1946361877) (lf 1946361877)) (lf 132504104607917) (lf 58829979639883) (lf 13060772241828601151522)) (node (node (lf 4093878299) (lf 3391829) (lf 4093878299) (lf 4093878299)) (lf 106115288703129) (lf 12396644407632502292552) (lf 1071985919098699946)) (node (node (lf 11208532131) (lf 3359103) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401697948) (lf 53332287348761) (lf 13577312605488510992464)) (node (node (lf 10994736874783114616866) (lf 131954281152576) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14161633475) (lf 53332690034767) (lf 14020088513050675216444)))) (node (node (node (node (lf 1122313) (lf 140203706269886) (lf 1122313) (lf 1122313)) (node (lf 12684992683) (lf 123159932829786) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 123710025162959)) (node (node (lf 10671546515) (lf 3178801) (lf 10671546515) (lf 10671546515)) (lf 12550824083) (lf 6241755205) (lf 127008828350631)) (node (node (lf 6375612447) (lf 3408225) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 6107619411) (lf 1080994218401956012)) (node (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (lf 140200686117039) (lf 122610379350219) (lf 958563))) (node (node (node (lf 647199) (lf 3178765) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 2064508) (lf 11879702699) (lf 11879702699)) (lf 1035945575865450695) (lf 9371954918370892693662)) (node (node (lf 101715094462601) (lf 3375425) (lf 101715094462601) (lf 101715094462601)) (lf 12819308711) (lf 5436465227) (lf 15638257833)) (node (node (lf 14966841503) (lf 3391851) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 12544308436063285182484) (lf 110620845065368920025317422)) (node (node (lf 1035923583082487970) (lf 109963242962996) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 11806208975238511067168) (lf 53332555817037) (lf 1728691))) (node (node (node (lf 12013707411) (lf 3162391) (lf 12013707411) (lf 12013707411)) (lf 62125695672361) (lf 128107132035269) (lf 1013431976714764496)) (node (node (lf 120407194837147) (lf 3457353) (lf 120407194837147) (lf 120407194837147)) (lf 1405158271937216536) (lf 16040714443) (lf 109412288176132714901618730)) (node (node (lf 123708011454617) (lf 3506547) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021045) (lf 118211661586583) (lf 140203773452463)) (node (node (lf 101716705222793) (lf 126456320278586) (lf 101716705222793) (lf 101716705222793)) (lf 5033730115) (lf 123709890977949) (lf 8389615723))) (node (node (node (lf 99516071190675) (lf 3227941) (lf 99516071190675) (lf 99516071190675)) (lf 1080969475564880044) (lf 120410416455883) (lf 15772442819)) (node (node (lf 6241394717) (lf 3539285) (lf 6241394717) (lf 6241394717)) (lf 12416622745) (lf 123709085573321) (lf 62129722712109)) (node (node (lf 12013854883) (lf 3473791) (lf 12013854883) (lf 12013854883)) (lf 1564735) (lf 5973286937) (lf 13577312604388730732592)) (node (node (lf 129204227498147) (lf 119860189937736) (lf 129204227498147) (lf 129204227498147)) (lf 4899512387) (lf 69825498701911) (lf 16980476124)))) (node (node (node (node (lf 11275534473) (lf 3195139) (lf 11275534473) (lf 11275534473)) (node (lf 15906250925) (lf 131956025983066) (lf 15906250925) (lf 15906250925)) (lf 118210990497987) (lf 140202833862815)) (node (node (lf 1253401) (lf 3473717) (lf 1253401) (lf 1253401)) (lf 93091568025198314593337364) (lf 14027432139) (lf 1044962122311188646)) (node (node (lf 4228112407) (lf 3514795) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 6107586579) (lf 62129856929895)) (node (node (lf 56628003266595) (lf 109962437656616) (lf 56628003266595) (lf 56628003266595)) (lf 17114325179) (lf 121510733373595) (lf 974947))) (node (node (node (lf 1695903) (lf 3293453) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 138553901154406) (lf 11745452199) (lf 11745452199)) (lf 57729259987013) (lf 12986944728738600517712)) (node (node (lf 7969822186296669536392) (lf 3506497) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819259543) (lf 5302214727) (lf 15638012073)) (node (node (lf 53328528793625) (lf 3285391) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311925) (lf 103367511432038939215151174) (lf 132507192090799)) (node (node (lf 57728186064937) (lf 1474612) (lf 57728186064937) (lf 57728186064937)) (lf 106115691421857) (lf 8389369947) (lf 958517))) (node (node (node (lf 12013756563) (lf 3326231) (lf 12013756563) (lf 12013756563)) (lf 97318524526761) (lf 7969930299079227113608) (lf 1013431976446263456)) (node (node (lf 120407194820755) (lf 3244363) (lf 120407194820755) (lf 120407194820755)) (lf 1515701) (lf 8781650092566125297862) (lf 130307900137643)) (node (node (lf 1008911880453062808) (lf 3219847) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 106115557138589) (lf 972895731106496662) (lf 9372026984762365821102)) (node (node (lf 8560118005452542083208) (lf 139650460008506) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644392003) (lf 139103322218653) (lf 8523833435))) (node (node (node (lf 98966516703378) (lf 3408169) (lf 98966516703378) (lf 98966516703378)) (lf 3557187619) (lf 129206509461699) (lf 61029808365639)) (node (node (lf 10537361557) (lf 3473751) (lf 10537361557) (lf 10537361557)) (lf 12416524441) (lf 132506252353741) (lf 68727060930605)) (node (node (lf 1351717) (lf 98966247473176) (lf 1351717) (lf 1351717)) (lf 69823350956079) (lf 14564384969) (lf 132507192074417)) (node (node (lf 129205167055019) (lf 128656283091016) (lf 129205167055019) (lf 129205167055019)) (lf 112713432342723) (lf 52232909938767) (lf 139104060407996)))) (node (node (node (node (lf 630813) (lf 3350935) (lf 630813) (lf 630813)) (node (lf 8707709976289488486564) (lf 126458870415456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023060679) (lf 140202699612367)) (node (node (lf 84628054144109948558278664) (lf 3359035) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 103916265447573) (lf 14027432133) (lf 62129454243913)) (node (node (lf 10805829787) (lf 3342691) (lf 10805829787) (lf 10805829787)) (lf 846779546229620890) (lf 14698569923) (lf 69826572574823)) (node (node (lf 127004935774371) (lf 1376296) (lf 127004935774371) (lf 127004935774371)) (lf 17114325151) (lf 120410684874907) (lf 1007699))) (node (node (node (lf 1543675923) (lf 3244303) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 139653681234026) (lf 16040452263) (lf 16040452263)) (lf 99135754527527676485861384) (lf 12986944727638820388896)) (node (node (lf 50029859676187) (lf 3342661) (lf 50029859676187) (lf 50029859676187)) (lf 101167016493206) (lf 7449862223) (lf 61030211084363)) (node (node (lf 53330676293661) (lf 3441009) (lf 53330676293661) (lf 53330676293661)) (lf 68723570810909) (lf 103367511432038939215052822) (lf 140203907735759)) (node (node (lf 89464347826477860678565896) (lf 138550545711156) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115557171361) (lf 8389402717) (lf 15638143161))) (node (node (node (lf 29138736029715) (lf 3522841) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849705) (lf 8560262142083443753096) (lf 6913024067)) (node (node (lf 981871590655615122) (lf 3539279) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416524441) (lf 62128917192783) (lf 1071986469458690250)) (node (node (lf 6644080675) (lf 3441021) (lf 6644080675) (lf 6644080675)) (lf 139100905971885) (lf 6510288983) (lf 62129856946281)) (node (node (lf 32438613270563) (lf 123158187999296) (lf 32438613270563) (lf 32438613270563)) (lf 15235326147) (lf 1135028616763637916) (lf 8255135803))) (node (node (node (lf 47830836387863) (lf 3162411) (lf 47830836387863) (lf 47830836387863)) (lf 1482931) (lf 1053955576194228418) (lf 108203214755541699262988326)) (node (node (lf 12684894365) (lf 3359067) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 1080987069898670284) (lf 132507057873101)) (node (node (lf 95119098552483) (lf 117657945423896) (lf 95119098552483) (lf 95119098552483)) (lf 11732417495893935505438) (lf 15101272217) (lf 1085498367919587536)) (node (node (lf 1053944579064430763) (lf 119861129461846) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13691846853) (lf 69825364451359) (lf 14093884496544902529086))))) (node (node (node (node (node (lf 1597587) (lf 17114710238) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 131955757547606) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630151028807) (lf 123710025195727)) (node (node (lf 10671562903) (lf 3440941) (lf 10671562903) (lf 10671562903)) (lf 1466531) (lf 5436448837) (lf 131407277777063)) (node (node (lf 2214846491) (lf 3318163) (lf 2214846491) (lf 2214846491)) (lf 94905178124558541550665754) (lf 745555) (lf 139104396091565)) (node (node (lf 98967322140834) (lf 128653061865496) (lf 98967322140834) (lf 98967322140834)) (lf 12953575599) (lf 104576584825608357357961242) (lf 1085497268139327664))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (node (lf 7449468971) (lf 1884262) (lf 7449468971) (lf 7449468971)) (lf 963883583378350274) (lf 8265145767599913156766)) (node (node (lf 88520954929301) (lf 3162431) (lf 88520954929301) (lf 88520954929301)) (lf 846776247694688404) (lf 15906611405) (lf 132506789404873)) (node (node (lf 14966579355) (lf 3506535) (lf 14966579355) (lf 14966579355)) (lf 68723839311931) (lf 12544308438262711205956) (lf 61030076833839)) (node (node (lf 127005338427555) (lf 139649252048936) (lf 127005338427555) (lf 127005338427555)) (lf 35738222010401) (lf 999919527894007962) (lf 111830139851395718072385586))) (node (node (node (lf 82814444134824463330082835) (lf 3178773) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695688745) (lf 114912455614601) (lf 123709890961617)) (node (node (lf 50031738707987) (lf 3375433) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542169) (lf 16040730831) (lf 61030076801067)) (node (node (lf 123708011454623) (lf 3391859) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472891) (lf 119311441649815) (lf 140203773485263)) (node (node (lf 128104447402121) (lf 119859250413626) (lf 128104447402121) (lf 128104447402121)) (lf 869299194036617376) (lf 105181121531399715726917660) (lf 15571026104))) (node (node (node (lf 3556974613) (lf 3408159) (lf 3556974613) (lf 3556974613)) (lf 132504104607913) (lf 58829979607107) (lf 15772475619)) (node (node (lf 6241361947) (lf 3424597) (lf 6241361947) (lf 6241361947)) (lf 12953526453) (lf 12396716473473078771788) (lf 1941613)) (node (node (lf 11476967587) (lf 3383707) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401632412) (lf 48934106505241) (lf 13577312605488510992432)) (node (node (lf 102816082665643) (lf 138551351017536) (lf 102816082665643) (lf 102816082665643)) (lf 15235375299) (lf 69825498701915) (lf 114852565098911132447113276)))) (node (node (node (node (lf 40134926082057) (lf 140203706269886) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218155) (lf 1785946) (lf 15906218155) (lf 15906218155)) (lf 12027736546106405347394) (lf 140202833862871)) (node (node (lf 14429642899) (lf 3375413) (lf 14429642899) (lf 14429642899)) (lf 1482805) (lf 7315497029) (lf 131407143297191)) (node (node (lf 2080595991) (lf 3440993) (lf 2080595991) (lf 2080595991)) (lf 103916399648923) (lf 5839151171) (lf 1135037413930401964)) (node (node (lf 25841275035683) (lf 98967321215016) (lf 25841275035683) (lf 25841275035683)) (lf 140200686117023) (lf 122610379350171) (lf 958547))) (node (node (node (lf 647215) (lf 3195149) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 2080894) (lf 11879702695) (lf 11879702695)) (lf 1035945575865442498) (lf 1843297)) (node (node (lf 119307280507017) (lf 3408193) (lf 119307280507017) (lf 119307280507017)) (lf 12819308695) (lf 5436465223) (lf 128108608430249)) (node (node (lf 8191210140627843104918) (lf 3457387) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 12544308438262308438036) (lf 132507192090855)) (node (node (lf 1384489) (lf 117659824472116) (lf 1384489) (lf 1384489)) (lf 11806208974138999439392) (lf 68725987057755) (lf 15168323762))) (node (node (node (lf 14161191059) (lf 3211543) (lf 14161191059) (lf 14161191059)) (lf 62126769446957) (lf 128107668906181) (lf 8302034753247350751392)) (node (node (lf 102814874558611) (lf 3490121) (lf 102814874558611) (lf 102814874558611)) (lf 12953526453) (lf 14966972615) (lf 131407546245323)) (node (node (lf 864779649745649816) (lf 3252619) (lf 864779649745649816) (lf 864779649745649816)) (lf 139100906021037) (lf 122609976533143) (lf 9372026984762366017742)) (node (node (lf 6789194545579406164104) (lf 128655343566906) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 139103053766861) (lf 8389615707))) (node (node (node (lf 99516339626131) (lf 3211559) (lf 99516339626131) (lf 99516339626131)) (lf 1080969475564863656) (lf 120410282221763) (lf 15772442787)) (node (node (lf 4093878293) (lf 3359063) (lf 4093878293) (lf 4093878293)) (lf 106115288604825) (lf 132505178595529) (lf 68726792478797)) (node (node (lf 15235080355) (lf 3506559) (lf 15235080355) (lf 15235080355)) (lf 35738356244527) (lf 53332287234073) (lf 132507192107241)) (node (node (lf 129205167038635) (lf 123158724870216) (lf 129205167038635) (lf 129205167038635)) (lf 5167947843) (lf 53332690001951) (lf 16980476092)))) (node (node (node (node (lf 13423018121) (lf 3219847) (lf 13423018121) (lf 13423018121)) (node (lf 12684992677) (lf 138553095848026) (lf 12684992677) (lf 12684992677)) (lf 127007083520195) (lf 122610245099727)) (node (node (lf 18143619768341) (lf 3506485) (lf 18143619768341) (lf 18143619768341)) (lf 93091568007182266614972436) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 6375596055) (lf 3539297) (lf 6375596055) (lf 6375596055)) (lf 855787295844221098) (lf 14698602707) (lf 69826572574827)) (node (node (lf 1324114368627269666) (lf 117659019165736) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 140200551866543) (lf 122610245066955) (lf 974931))) (node (node (node (lf 1695919) (lf 3326221) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 139653412798566) (lf 12819226795) (lf 12819226795)) (lf 99135754527527676485877828) (lf 12986944728738600517664)) (node (node (lf 7969822190145161576584) (lf 3522881) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819161239) (lf 7449731147) (lf 1080992019110232232)) (node (node (lf 53330676293663) (lf 3309935) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311917) (lf 103366625961301253300994070) (lf 140203907735783)) (node (node (lf 89464347826477860678582308) (lf 126455917625396) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691389105) (lf 6241869853) (lf 8523800679))) (node (node (node (lf 14161240211) (lf 3408153) (lf 14161240211) (lf 14161240211)) (lf 106114751783085) (lf 8560226109437932765320) (lf 1013430876934635680)) (node (node (lf 120409073901723) (lf 3260747) (lf 120409073901723) (lf 120409073901723)) (lf 12953526441) (lf 1712209) (lf 131407411962059)) (node (node (lf 1335331) (lf 3375485) (lf 1335331) (lf 1335331)) (lf 139101174472885) (lf 999917878962077846) (lf 9372026984762097385646)) (node (node (lf 8560118009301034123400) (lf 109964048269376) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 1135030266232520908) (lf 8523833403))) (node (node (node (lf 98966516727957) (lf 3424553) (lf 98966516727957) (lf 98966516727957)) (lf 3557187603) (lf 129207314800843) (lf 61029808136231)) (node (node (lf 12684861595) (lf 3490135) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 132506252353737) (lf 13429734148749316948012)) (node (node (lf 29139809902627) (lf 102264782405656) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956063) (lf 119311441666201) (lf 132507057856721)) (node (node (lf 129205167022243) (lf 131954818023496) (lf 129205167022243) (lf 129205167022243)) (lf 112163609419970) (lf 69825364451415) (lf 2089087)))) (node (node (node (node (lf 630829) (lf 3416479) (lf 630829) (lf 630829)) (node (lf 1433647) (lf 128657893703776) (lf 1433647) (lf 1433647)) (lf 118211393151171) (lf 140202699612319)) (node (node (lf 84628054252200188107210772) (lf 3391803) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103915996881045) (lf 14832771277) (lf 62129454243881)) (node (node (lf 12819112095) (lf 3359079) (lf 12819112095) (lf 12819112095)) (lf 855786745484361882) (lf 14698569875) (lf 62129856897071)) (node (node (lf 11745435815) (lf 126455112319016) (lf 11745435815) (lf 11745435815)) (lf 9371810785588751483038) (lf 999920078253867210) (lf 1007667))) (node (node (node (lf 1812111379) (lf 3260687) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 138554572243056) (lf 16040583343) (lf 16040583343)) (lf 128106595147973) (lf 123710025212121)) (node (node (lf 50029725442067) (lf 3162439) (lf 50029725442067) (lf 50029725442067)) (lf 104465954029718) (lf 100949364644900102929465414) (lf 61030211084331)) (node (node (lf 53330676293657) (lf 3457393) (lf 53330676293657) (lf 53330676293657)) (lf 95507501207548606221221916) (lf 122610110882003) (lf 140203907735727)) (node (node (lf 97318121824421) (lf 139650057355316) (lf 97318121824421) (lf 97318121824421)) (lf 106115288670369) (lf 6510321693) (lf 1900760))) (node (node (node (lf 1677893651) (lf 3162395) (lf 1677893651) (lf 1677893651)) (lf 132504104607919) (lf 1663051) (lf 6913024035)) (node (node (lf 1286173) (lf 3178833) (lf 1286173) (lf 1286173)) (lf 1515689) (lf 62127843418185) (lf 1071986469458690218)) (node (node (lf 2886000675) (lf 3473789) (lf 2886000675) (lf 2886000675)) (lf 139100905971869) (lf 5973401673) (lf 62129856946257)) (node (node (lf 58827831877675) (lf 1572928) (lf 58827831877675) (lf 58827831877675)) (lf 13624729795) (lf 1135030266232406172) (lf 2072701))) (node (node (node (lf 1252017190694215698) (lf 3195179) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12550840499) (lf 1679437) (lf 108203214782563847118569510)) (node (node (lf 14832378013) (lf 3391835) (lf 14832378013) (lf 14832378013)) (lf 33539064487979) (lf 1080987069898670280) (lf 132507057873069)) (node (node (lf 99517145063587) (lf 119856968712216) (lf 99517145063587) (lf 99517145063587)) (lf 12953575611) (lf 14564270233) (lf 1085498367919587504)) (node (node (lf 1417261) (lf 123159664394326) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 69825364418639) (lf 14093884496544902398014))))))
set_option maxRecDepth 524288 in
private def p1831820 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36a608c0510631303e39b8806981b14d433c8c0b924a23d2459cad711652f362b18bcc98132f2c3fd4c07866a1ecc3f24ad7928224fa475c8eb15ae0a52602c3730ff9300e38e840918032d2c3fd4521800a0024290483d907a00c25ffcb1b0c6d244e48a891297fb1f3437487e0916f001c06c88b697f72fcc31b4bf985b60f1a5fbc3210fc92fd63e8832d0fc92bde3e88af697e723bc4854a638006298c4344bf18e3a1fea559cab312ad2fbe3b2896592ca24e64b3893897db1d5c36e4beb84fe0c625f4cb530fc92f9e5a987fa97cb18dc3f28be392b224325f0c2e1016d2f7e38a865b0cf12f7605d858697b72f1c3d74bd98af22d725ddc7d31775230e461803097af15d43e24bd58ad62f4e09f863697a3019c14b4bcf8ad22f362718634979725ac491c95112452f2633386dc978f00140038670978b23c44ad894695132a245d84bc384a206ea5e0c7b517292efe1288766977b14142934bbb8e2e1fea5dcc51f01b52ede1ff8456976b0b7c15e4bb385d61f025d8c5050a552ebe0d48698975b06a434a4bab8b961fc245bc47d0b4d209e41388b697531c9433c4ba78bda1fea5d2c5050b7a14ac59587e697470b5413e82a09743138c3b24b9f89c61db25cec4090cf92e6e392867a97331a943e0481592aa2052417c82f0061018e031829495f7019c57d4b97831a19ea416c82d00412e56282881380ce14aa408c81310212e4e204853495e7019c14a49378a2e2bca396c0310e5a210448389369723077c0f185870b0a03045c7c0c7171b119c2318a6497170dcc40048d192a623421b2c3d9092e0fea1b1c36500460d8a158c16505620a925c4c1a303ad2b7e1ad8ade970f1cec0d38692970b129c01485d50e1d2e0e50d8b818ae628025bfcb7d13de15cc4f54b7d8aea15ec4ff4b7b89460fea5bcca2b13e21a8c4ce4b778e761e125bacb710e0e1c1453d802916e70d6c3f84b718fda1fbc1ac8a7a96df0b2400780a494f7174453d4b6d899a13043c24b6b8e7a13bc3c24b698716202a5b3c35705452d9620d869095471cec5514b0b81fe129c5854b638f0e08cc3be4b6183360af2466c94111992d7e0d482bc96bb0bb43e14b5b85da1f025acc6670d212d5e0c682bc96ab1f845a9cacf12ad2d463988806969f1b9c3b44b4d8bda2c945a5cac10a692d264a888f290e719f443981b895132a2429a48ef92ce23ba5a3ca830ff52d1612881bc915300c41be883f126a22a25a1c4eb09512cfe1af835d167d2d062048678962312c45884b3f8e0a00a2421c27f06820a8240ec031103a210a59ec32d060d231e48f8967118d2cee3d586de961b145c58648e591ca256c48647298f6e1ca43fd4b3985aa1f1259bc0d9063d2cd61ab87f090f7209c43d487792a221da599c12d04760e7a598c8210fc92cbe3828b0a965b0e2c57248219042224a595c82111cd2bf61bf8afc9653068c3494b27850a0e5418c4b258bda1ee43ff4b238c422c863a58806963f10743484b1d8ff62c6e567890a963308ec01c4a839506259258bc6a50f7d2c5616a87c2962722444574b1189661fea587c2e70f8522464ad8890961b18142a94b0b8e0e00a242dc91510b52c2638e87fc960f1ac43df4b058e4a1a0242fc95310bd2c0e35a8ad08a631ffc25e87fc8a5314a43c7853090c325544304b01850a0d1c18c4aff8a6a12ec3fd4afd850a0aea57dc5050a592be613e82d505752bde19387e490f322540dc8823904621e257ac7a7111e259c4a24af38c2e11dc2d34af18d5a2bbe17887c095db1cdc404495992b62562575c5730f7d2ba6567888e95cf15d43df4ae584fa0b3c15d4ae38c361562570c4790b4d2266413889895bf0d640144add84fa0b4415e4825904a23aa56dc29715b323ac56bc915112d2b564648ad392b62392568c2eb0f892b3e4b38964959b18642ac4acb8b5e1f92438c94f10e12b2616d87c0913b0c14414c82911392b1e16d87c2919f20944674ac5881a14d425e867895872014560c8f312a225aa55fc2e70f81230e41e894f11852af63dd850d0bea103429a4abb873a2ae61cd8038956f09f416a82bc910724d44414ab584e60cb41494ab392ce247a558c4a300512abe2be87c2955b0d4c0144a9989322a62234c3cd090611a41f98aab91a2254c45d4aa989a22a7a553c1f70dc92a960ce86ad0d292a8e39c803895431cbc372492b92ce24aa54fc23f007129763d98a5c953b126c107802895371c5450e4873923e259c4394a9989361fb254bc7ad061e168254ac0d700712a4e0f3831a95230e641cb8038951f1cf4403492592822492529ca5300052a3602d852a951703642d04a89950623ba543c40913dd2a1633387ae903f207c472852a950720a44714a818b4a29fe28f8a7d8a3a002a53dc5cf005129e61a88a6094ef0d441a7802894eb0a2c539c28d001529c636f86e50436126c0144a6f81a22982536c471005120ee3a38038905f20ec40bc021102e20ba535c7150cf52046408800294d319b423c86e294cf19bc0054a658006008440889531059298e4a9881094c31c0c380802894bf09fc1a0831894931eac5244a5d866a1f8a52dc41d0aa129663dd867894af104c52ac47307d1294e018881512aa20ea528c83b00612086410895c949f1464526c51b0015292e04585549493068c34a4a4782fe0a92522c0f50051) (ReplayFast.packedGroup 6 0xf4c2c28635090610cc0308cf48137202c04d492b917224ac5c886ca8137272c04d8cfb945e33e63dc8a0099ef0b843e0409b99e6026c4da4cf38fae1f7450c40e18fda1fc41ad8a60813709cc670899d143628bc5008a0f0b5614342ae809b15a6236c46e85271762161c2c283cf00ce0184062848301c214d46798cf5896a22fe1f988bb117e204432f840e81c32224477896f12161ffc1bc837301c133ce29a8539096a10cc31a890b159e1ffc678c37910a52146428883c8137157428685ab10ea23c448689690a7218dc3ff8079026204241bc837313be038416d83c70592026c3e082bf04861a6c0c681ba99df0a1c0d64ced828221ae40d886a99d7050423588d710d533a625a840f0006231246ac46b10322352673c8690281038628385ab0c6a18dc588883310d6050407080e90b0e14ac473890099cb21845284ce38fae1f544e34ce199c2338c50685f713fd338e2f385ed13f933865128a0b0bc628620f4c1e90dc1337e3108c3a99bb1314267845a99b7002c1f1855499b307dc4154cd789c213744174cd5847208f40b94cd3834e1a62668cca30db9333e01b84cb0dca241c0fc4ccd8d4e1a42665c7d10f9a273a664c4cf09960fa2663c989130a315c4bd4b9b8cb61edc5cd4cc58e2a1b2260cc12701b525464a88a2a974b00cc31646298cde0a043d746258c5200d43124b058fa21f2c4ea4b018cda1eba54dc12b0125259e334869092b72a6c50f495585021ebc0b482a092a70a8c1548281030925463748a28929f286c2d78a0e929b023c15d494b8f9e1f444e3494984121b7a4a3cbf51369251601280da926b1b744838710923b0b844c1491b854a0a8c10b818492331aac3e2491588f20fa2483c6dd041e1b92482c13f05960eba481c289001523fe2ae8ba491fb1edc58248ab86fe2c02010c8ab0041000e455800290ab22ac42a4031920e00c2419c9351065206e49a881a91af24d446b483f929e20fa40cc94f103121b64a7886c90a3253c4284849929e2122332c9550cc923de4aa890491a72554469487f92aa21fa453c953114d21f64a9887c909b254c426488792a2221a46ec95b128d236e4ad88fe913f256c44f486792ce219a45cc96711f908ae45c822a840f22e410348a39172228a42ec8b910b9011e48a8046911724544814889922a23da3d3c94d0f4d221e4a487a690cf25143d3484592961e9a332c9190cc9210648e8664907f246c33244bf91ba12fa249c8db092508ae445822a840f22241034837910e081a08dc8670235011e4228046806321040184833907e00c2010c837004120c64188020903720cc01040039036000a40cc81900052a9e3378aa697231f6c5c84bef8f722fba5d2c7b117492b163dd8ac480af1e6460c405580aa015a45bc51f116d326e3d98c9a974f1ee45d342b1850e0ac25c5c7d717152c1632d8b0498cf0a1c6334c7d85ea31f25fac7b317e92e1e3358b86956b1ecc55a4aa18cce2a82552c66b1549330e3e58a5c90870b9c4214c2b892e30aa660c17f030607ea65fc28518d532f609f82c7075532ee08285df1973009c1b54cb788ee1b8a585cb0b079132d623b86dc9967134c262878499631dfc2638786995f11dc33387430db9250623b84d4925f25044974cad802602e2655c6d50b49224e4a88892925b256c4964ca981e60f0a653c0f906313296093831896171fbc58587f099471bf437f8028994307bc18b4839907200c264fc20f03f53276307880a9937170419e87e4993317cc3ff4c9781e20a5241ac021120e20d264ac5f70a1a14d2649c7ad0631034e069800a99231f34647c6e90fc5192e325878697df138c5f78ba6927f24fc4a08910991b04841e34c8b92b223c2644c0ff0051321e5a98bfc990b1f2c3f14815902a000a59dcb3b062d320e1a387ee990315fc3e448f392a223cc29c416d82da05ac18b4c7f92ca1d9a63ec0130afe02da63dc7cf0b5e1f8263cc6b517ad31de39287fa98eb07dc18b4c11851a3042639c4150aa131c628b87ae927304740798150923f1d9449c891e98df0f1c1e080fd02a131b6095803897b71d9c3f18a7192b224ea415c31f062e03dc538470b806220e441547098e12009c385405780ae2f6a45fc953117d31ae0d182b898d328dc3dc8a0298cf06a41604c65804a008c3864c638b3e086c07b8a99005103ae4ae890f0b821f940758636975b19ac5d64c198f3e1e8c60c87fc98c30e4c5544c5f8ba617540144c5d8bd618ec257853498b70094013836098b304b41cf4c5789c61c5434e86e90ec931562ae8bbc98a70a941508c51820201ca627c9cf064e278a626c4a109f1312e3598bb298930e6c6244947928e1e9a624cc3f1889311e403873f188b0e7401c4c438e7e31061cb8808987f18845474c3d8aea2c1a61dc623007130e6405838f007130d661a873d0e7e30c261bc0f7005130d640488070c42188c55c4c33893e1e0a618c039073a188c4054c2f82521562616c5a10b460f9423e483992a620e2615c3d908f930a60808b2e978b1e9c5e28534984f1ed44da4853806201fc41f893510a530961398292981b1eec6064ba78f962e9a611c7cb0fc13086128876c983f1f84595852691cf25444734c1d8e82201a60dc2850f5d21664a88858983330644b648cb92a2232a60cc9250cf1305e3e987fc982b1b6c18f4c1380aa)) (q (ReplayFast.packedGroup 6 0x5dc03080671a9635b206fc6370ff618d409884b307860f1c41c821310d20da406f81409adb0fbc6a3c5f11a8d0fbe41c83ef14a1021604289b49ad726ec38e89b69ad301940524d67827e25d21f7c82d07de20526b2c5ed1a7d021650d80851459358e284850b102935860b581f899e30dec678409b870e00e2042c09b010a357e3eb8a2e9abb2dcc5308b70810b02145174089864602226adc505141535664758bb09aaf15e46804903850e240a6aac42500710fbe28483ef0a4d351e5888634810b267404282c513be26746a382c91aaa17b46814d55858a0b245b887fb12da2b5c3738ac91a0a1a6c5ba8983145615fc6a9c7650363138c4f84085810a06c26a6c6670dbd0216042899c9a8715d41e942218646277a042cd47044235342f085ed010a280428b8c630ba22cbc6a1408585ee1fbc3f68c5b0ba20d8404289de9aa31c744f040858fde1fb42e883210ff217b42f0871305ee354444888af197a02126a8c7ef0fda1744190871304e60bdc14a8067010b280404289829a9b35143ff42219a8e08841bd8d509a8f2dc45b98b751a872984125ca2b0e2e28a2110c583049506c64ce81b10bc217cc2f682211a8e25ac4b6889315ae33946a78c2506420c8c3f887ef0ba2350c4ef4221836217b42f082211a8f1ff41b68d4705b62dc46a68c630a2e28026a6c7eb0782085453d4d479a8a1ff2110c99d02f206c42f685f10be625ac4b6889315ae33941108b711a862dce2e88b729a872dd46a18a0116f21a6c5734d4586e6277a110c96b112633942c1822113bd06c64ce82730ff625ac4b88893104e353c6a2837b1a7a06c461282970642019c3f885a913be2354681c983140221f61798d0283630dec3fd8971104e34f4015896b1126353c672827312de244c4b4889f02ee35445b881b10fe20c8414a8307060a018403381071a9a16ec292882d10fa221a0d8c2730ff625ac4b7891312da2b5c49185a90ba223546a386e714022dd45308a2b14522f3c3b389f1036215d45cd83d3144d35464b888271a7a277a6a7c32902f230926a2c99d0ff625ac4498ce51a9e1fec5b88ac90d3635443f8835b1a8935462e88d449a9f160c3fd824b92d625a444f8971104e092c4ef4d4d8c6e352e2ad8d049a9315fc1e94d478d362b226a2c96d15ae350e3738b2f14561d9c3b2824719ad092e4498ce504e60dcc19183a9184a0a541838305048a092c0bb80610196218c432888303ca20646a0c5090cc2221a044c067197a2c4c14a40858a2e15e42a985510112021406d85a709920f7c23e800b14c219bc0f686de9a7f141429c4d3d864604dc1d54ce584e60cac0348294844325c44138969113e25ac449827306e60c8c1838305052a0ea401f80cb04423392366c6cb090a1b3269dc86110fe0794184803f019510f6007843c98c71fc43f68c630b4134e653087ee9a6f132c61548a391460c1a04dc09b136934d639786908137026c50d48a3914625c2681c5790f85144e50e871d1441026e517809b0a262672440c5bf0b76205a289ccf30a2634bc5078cf30ffe0dcc44085ab0a0e09cc16480671a62238c47688b91132161c17e829495b7019c56d8d308a2734bc2898a0e8b5b142428588108a2725ac47385130b5a141c2d58d31110334142bc89828b5b25c4413896911b6227c4b5889304e60dcc19182c5060e309418283a90182031c0bb8179048a07944428881106a16b42838585110e0f5440c45139a6a144a531cbcf1311144e4b588e71a06156c4b482730a2625bc48988db0a0e16ac44385871a6218dc33180c1018e031453181409a071f0c28385ab1a62340a69ac96911b6227c139837306460c1428385ab172134ce271856f0c6934c62b588129a5f179c5074d2d89c61c5c3b24d2b8116154a289c6610a262372694c1930322294a693c2510751349604582ba832f06f40dd8159032d145628a8513018a294a691c46b11a220b246ac55d0a0a25ac4b788e7169223544434d21922618d258ec71d163a2f3a68fc1050bb134765f98bcc9a3715742af89ee9a332b043fd4d17904e25c268ac4091819344e12882c507511f2617987c89a23196c39288dd1a1f25a43fd4d0d89a2109a43ec87d102219840f2409b8c4a0bdc04d4d0b848e1daa684c6a5144d341e1bd8379105d34163e18d0385b60b844bc4d0185c21f0a67fc27100f20aea67ac0c714c90f4e35587be8137026c1b68cf513960f4c674ca1b1402178c50743d387a61f7450748d5922614d445f863487a70f4c50d84af8aba28021e9ca1b136a280450788070b5609cc28284af15a6236c46e852b0a4e16141ea806109060f4c29a88ef121618d42568ce911aa289a674cc0f0e8228ac5148bcf0cc621361f9800311790f4e2d58527090614ac03083d507a622fc25a891115ae23541ea8713144e303c3a08a2b1452198c3608ce9086a1d92257c50504e616ac478890d0a6a14e431a863702120f4c43388e30a56149c0338061079610cc24383f31176213403f43d38b5618d425783d3117e238c45c85870b0a031c2408cff11ab197c32d88d499ff0f4c5138c0f0e8228ac5148bcf0cc633a245fc3d3095e14ac29380610866121c45f4cf599ea272a67ec27311b933d66708a0119e6283c2828a1b136a28bc2d5855d04e61ffc4b5896912de239c5a4888711b6244c2938bb10a6a) (ReplayFast.packedGroup 6 0x216c6e6898313e229440338b951b1e23dc5b780ed0b8d36763eb8d9d12d6260c03189f09b3b1c5c3eb8dcd130627c45288d9d00c624f46c74dd79b8e28a2103c2071bad018e007850500ce0b2413988e710b2224c443852d01420a5c0318d4f07e20f3c03d89969baf28ac4ef8dbf858a36fa103c085145628b43eb82731baa2de46e38dd712d625b44b8889315ae2b1c2ad857d0ae628a438b820713e2260c6c782c900c620c45008d411692141469f888700f6198c40c4dd7977628a26eac57b158d374e3fd8bbb0e3a28c26e8c8df09c9371e07085d51b8d089e1138dbc9b9f0bec3fe4dcd8fae0de439187fc9b97233c44b4dc987e210da6e3c0e11a7237161ac8c5e9b87196c46e4dc189ca00844704207865205e412681df0dda081a6bac273065635d26dfc7d706e636f468b87fe844f22c445788ad1126227c5678d4f184a0c1c11383049b7b0c8c6934461859611826ddc5c106621f9264bc287192d1db6126876c911b0cbc37a87e290e32d244738d3f012e2ec2087c96b12de239c5a489131762043c69f4253907220f44468871032e094c101832f0fc536e6165813f075915de28b85771a5536de32f81910cf536d6200850e8d87058c3614db391260a526d8c37b06f220e446f85c30b8a341c6d686f5049a1a8c27287689aff20d4442832d04e635fa6d5c32d0fae223c44c8acf12c61fec5fa87e30e42170c2e28daa844f14c43fe81770226089c259ca510e2e12ca419c4e3132900c64ab8acf0ffa006e139895710520c14113830712ba224c018883314a22214432801b0a16358c06581771ae920864108bf49b5f0b245794da990420a526bfcab51afe36a2287c50f0a6936b612686f50ecd36ae37a8d069b530c240bb81e49b4f1c745134089858e02226d2c5050a6936860078da09b471c5c69d8a50923315fc48c4be1811615e45f04da1887a10ec1f6841094b715d452d4d9f9172242a6cec2c900c6353c40b4d9b86e6344e1918d129b330dcc3ff4d97983216926bcc273065235e26cac3d7087e0fda6c0cd810b3d362628f82890f5d361e2718d8690d716c46c441418c6e18d4084814109c221aa6c9c373197b0c8c65e4d918ac6138c5e680ed0c75363e26f86eb0ec936361438d8b8cde1eba6c4c0c10b0d361e351843c9b0b11e40054d83824e01626c0c1270b49352e0d586989a4701e40504ceb88be1b7264bc1a50571226e139832b192d124624888168c732944259c87f03c9018e139832b00c50226139808889170cbc3f18201060912061bd837914a1021604289b488c30dcc0ae42cd8ffe0de41bd87e50fc218d46a3832f091620ba0aec327027e0eaa042c085145d043e04b863681bf11842c2408589660bdc0428b05021e037c4cd89990b5e348c5fa837b06f20dcc4ae895711ce22e456785e70ff6141c6988585096e20e444d82cc81bf043c25982f7010a2c1416480df0c7228344c0815d0ffe16d4240463985ee2c14691897f02ba16f431c448196a62fd206fca1b021e0b2416282c3096602141bc837b06da0bdc58287df0b7a2fd44ae895712c222e4567891301be179c3fd85e711ce0dec1398507110e16142c384b70d8a0f54060848119cf156c3e144818a4e18dc31a848719d5037e4ed897f02ba352c06f415d9aae3382087c4b304e6021419682f7160a12044cd89990b5e179c6918bf506f60de44ae8957112622e45678c25052a1fec2838061110e16140ae810e8903286c25982f7010a2c1424040e9907203a4673448184e60cb42408d230b7a2fd44ab8829159e0c143fe87ff0a62089c2f988829a4716bc2f3863997ea2d4c3ff448186e60de41bd8273065a16f45fa895d12ae258444988b9159e244c6728d4f052a019c50785e70a0e1fec2c28887096e1b141ea8d23090218e4434c141107221a2087c4b707aa294a021c10f0086032a08cc1190bd629426bfc1110a4535f64b089130c6d35ee01e85110a7135e60bc82988d871b0c0f24d77906a24c437b4d71984a353c4cbc17714c91b1e28880430a71148e1398d4f052a206c01f8865019512ce517808505ee2c1425985231435006e139895d12ae224c4438829060e0c140b186c703ca006c0bc80cb00c20a6244ec273065a220c298896b12d2224c4ac889f19ca353c5fa83070b8635c442f882c910709cc1968833107221944418bf50fc6170c2e2882d1a9e080444e888e910709cc4ae8957112620a46b883068a47160c139832d0b7a2fd44ae8957112620a45678307060a1ff43ff8b25044e17842f985f11aee156c2b4856b0a46265c4ca88330a2e21942a88d71083a0b0c4cf87c70e3a1ac44d1452392ba160c1968523058a352a291c227112609cc6128d4f052a35c40bb852310ca221c44186c703c935de2de8bf512ae2b3c3ff85f10be61ff4196827310520c14113830712ba224c47385831ada20cc5288865019601a414c852b02b6358a6bac069053135ce28b85791a5535c61398ce5052a01840654d6f853214ac0bb8d629adb142c030852a89670bdc0428b050966286a681c92510892bfe2ff8afe969717fc5a58728896726741b989df09660b241b98d4b09660b242de8bf512ae2584489895d1692239c1398d030bda141431a8535117e219a259c5bd17ea25844898957159e257444988e706e60de41bd8273065a30946728d4f052a))) (q (q (ReplayFast.packedGroup 6 0x7d418f4c99915e25646034c25846a1b7a605c1f5072e0c7a602c5a90ca1300619a83a897e707ec18e499782f2265a5cac3350f66019c2de856b052a225c449882512ba14ac3ce8c0691d7019c2b088eb17292e4e35887c696ff1ecc6d487e296df170c3f04225844a20e2589c507162522961798aae867f206c452833e9627019c0f24b11846609aa579c3711a790dee3eb837b193112262438489177900762ff801c95b318244054ab18bc62f32535c19f070e0afa52cc1f50dbd24263eb8c0491f71f2c60348f98c262a3a479c573161d237e2bc88c785ea1f0a456c7cb0e3a2f6a0afc15f0141228e204800f0d36019c2b08505112a223c44b88cd11de209442d843b0e4214ac5b784d70bc216a409886529143102435fc65b0d7d2276282872117e62f3a44dc55d027e2e54441c8e50c6d21fe34986990d56109a41fc3851015208e35a87c48ff3219c4ab476182aa053c321811f10151d7609081528e431eec5c946bf8e2a296233ac02500461c3a332cc0b0cf918e63dd84090d42003c33e8603918e10ea2fdc6b108b916e6205840d14a515c61ae835f0051148e3f787ed06ba0d7c55845158a0a158403388eb0a59139627b845a89770f5c21744b389ee195a21ac0f906390fbe18c820d063d0f3e5f5831d046e327a1bcc121029d0c261ca831684a7199c69a420785aa0ae20f2c7b5065a16d40f0c29515b214aa0dbc6690cd6002a0dac1a305be07520d9c05d04ee0a52089c65b14d5037e2fd872880631cbc349402d8bee2802015c5070b0d007e00d899c803b1c842028c008037081c042862f005628ac00e802d0afa15cc2bd8273065a156c3eb801b059225f44bd801f0c0217dc018401b84e60cb43eb801f01be25744ab889310522b3c6d783070ffa25f408985f70035037e196827317ea06d42da85c30b8a223c6d7897d0c02228a016c02d058a0b24682402d865a1f5c139802d01be06d4456888f1b7a06ca0dacbf50b6a220a0d9c32d04e636bc682402d8fae00b401785fb1139037e4ae8957112620a45678ab51a9e0c141838dcd0ffa05dc08984b2803b28ac015832d04e618bc3fc80df0ab615f42b9857b03660b244bd801f0cca1204351895d12be255c473889315ae20a45678db11b5a00746b786f319e106ce139832d0ab6007c0d9889912c619920d9c37906f60cb41398ce5156a0a546a7817700c22bcc3328b2b07dd007e2ad85ff097212c45bf897d0d46003c6d78dcb08750076196889311ce0b243fc837906f61f5c0da8b11090236c441c88df11f600742fb8507003e13943518bdb1b5a06cc6ba8816803f121c26f85710a4d00761bd8379103a242441e8273065a224c3fc8db10902239c3eb86030a0a221c00f8487003a14bc6a0866300c2206200fc37906f620e446f832d1b6213943518dad1849007600f801c81bf2b1c6a2406380c235c2021c7d7114225ac35f402b865a1f5c13980df0ab615f42b9857b00c6010c3ff896b12d2224c5a48959113e2fd43f1888d060a0c1c37986e901ce206c432802b059225f42da8b128087010c164897d11e625ea021c273065a010c4ae895711262b3c6d783cf12f9057e42e88f880c70cb43eb82731312281c4fb82c91b5e019c2828063001e2254447889710ce25744b5882311de20943ff87fb0a6a14b41bd837906e619d425d843504a5037e19687d704e628ac06f87ff12d625a44ac889f17ea1f8c4468305060e1bcc3748da3112600ae1968ab502ee039c41a888503ca00ac2da852281bf28ac6d1837906f60cb43eb8273008625744ab8893105222e45678ab5052a353c3fd8bbb02ee1c84528887f03ca0c24071803f102e34ec40a85b90a2a037a021c7d7065a1f8c37486f317ea22341bc80431a0e1c843fd896b12d2224c44f85b51afd010e1bc837b0fae09cc44d80e7112a223c4118829159e0c243fd87210ec21d7431c817702be06da018c0310a0a0cb43eb827317ea1f8c44685c50b861ba440d8831102e21945288dcd12d625a45a48887113e0c1418381e10196010c000853b081220fa678c0691a0d228e19687d704e6227429188a31b99220e19687d704e620a456783071b9a14c40898882984b0de41bd883911be12041398d0709ca01a42af8d6e803b2184139801d090e14bc0308d3b0196058c18441b58eca06d43b446bf860a1afc3fe4b13808634fa479c505079e25ac4b48b4912b214d42028664879f36ac28287d70ff62eec38e8721079e1994030895d19e223ca332c7d717ea223457943cf89020cb43eb82731af20a640bb8af317ea257447388870a5e0f3c3324af38b8a170c68345c791721612103c2071339089e1638af2840f1f5c1398085040e171c5898a3f13ce0dcc19182c5044d2c4e2f0827305ee28ac6c7857d0ae615ec6ce8c2513b225f419182c51b7a2c4c6d74d9d8b961fb43f88c5b04360d8407b80fd0b46194c26084fa9b1f28ac2f082f71b1e368c6ce8891115e277c6dec3731b79368e16187c29b3b309413989df064636bc5008d57130530963eb82730c0217fc2fb89db06e60c8c1628dbd116222bc4568893113e2b3c61282951a9e0c1c6e687fd02ee038c6d14d8f8b9619443f687f101fa23de10d83608b8f28b43178a2b158e15ec5bc8b83158e15ec2be855b0c0217fc2fb862f1bae1c5c6ce8895111e225c56b8acf104a) (ReplayFast.packedGroup 6 0x1f2c1bf8ce313a635744e7479d924a25b449388890e3a1ee42b185ed0f3a1c8255ac2f11569360e3d587a90256360a77ac4c907be11ea066c4710052173406685a09de71ab43494ef1811e0b02777c00701253bb63a6880e9d97048c7654eeb8b6a308a774c0d1063907360e68014995b0bd46564ee789f61932772c90916a6398a771c5730aa13b860d586929dbf23744b488049dbb398c76dcb531b311cb656788b90ffe1fec2c28229096e1cb276cc1ab1daf0b6c15c4ed588ee11e42134ed3893211f2768c55d0bc618d2767c7f90fc13b3601185de9d97014406d44418882111c25444958982125427e4ec986ca169c2cf80f90946177a763c7d91d8b340c5ef48838ad604fc4418d309d87067c15c409f80ce0b1c04f4ec182020daa75fc2df1d7b0c7c0b581ac9d770e6c75a4eb98c423ade3a388069d6b1d244044eb3847e1d4a22dc45908b612741fd4eb18dce1b744a84eaf82522aa274fc23d007137762de87e0917f1e8445f433b866a0cea00dc1af0035079628381e4803f1fdc00f4d11851e3a7a5d4c7b71a2125363da8ddc8ea31edc5d4474f851225322edc74f006e1d422ebc5d7004a176a45fc78d117d0cee19e833a91471ed44514da18ada368200dc7f70035307e3e68c1e91371ed444d41e584e60792438c56110e1007e147801e89171f442454adb8f6a2b6a74fc7f7010934463e98d1095ff1ee457f4b1384e62c4a475c7b511d514563da85148c73159c31c40898f6a0222733c7b91d3d38fe3dc8e669b331f5c6cc4b95858e2e523f4c7b30fd137962b08de486670b141994dbb8fa236ea446c7d1111934c63da8d3090d71f744354daf8f6a36ba667c4d3199d2ea632d8ba899b71ea466d48a18d3a228271dc7251c7d376e3dc8dda9a7b1ec469e4de18f72378206fc7d501bd35b63da8d6c99cb1ed46724cd38cd6334a535c66f1c751b0e3a08dfe85af0b5c5354309850a0c22100c2010d85358611a8d609cef132473b4e0782ce381a5b2cb65007137b60288dec9d5b290c6b28a089d57224445789049d530d1c3f84ea78642016c1514ea58b7a3152751c85910ee028c5ab81b89d43179c2d78634837b003c16581bc9d3f17b45dd4e9d850a0e5415c4e9b95822c9274cc1651b552f4613e808b05a60af243cc7b5001e21e45e84e9784fa314c72f80051b5534b63518d2c96ff1f441968b7e9d2b059c0c2470b869a1fca008c70b00213a4e0fb86de959b145c5664e9183360ae2747c38510113a36002816518a53a2e5f487fc9d1316f46114e87840608141d74e85831605ca6eec2c71bb93a0e17080929d0309f41034e7f8a2e306a6b2c55d1ac939f60b281849cf725ac73ccb491a7d39de1ef84289ceb1bec3f641158ffe045429c43398f620ce4739c5c50fc939c63d885c307e2149a737c2e10f89383e1248e0e9cdb1bd4127876699df0aec67782be9cd701e457c4e698a3a1eba733c07d0c0214e257fc8ef159e2bfa545c51f15152d16351800f05962d12732c1750371398e3e883270fc512f625884bd0ec9398623c859e9cbf0a940248c529cbb04d431b4e5b87c610a2217c3e3085d396610183a8838b0b040e282ba9caf036418e4c1f8dd21ec460f4e55924a25b45d34e538a0a3452728c57f00ed2ffe09f8bfe9c9f0f741fd4e4d81b21692725c7b118ae16f449d895917f9392619a8b7e8f3b1e743fd44bb88b612ec22e4e47859e0a8a722c6b31c870b7c3e04e41869a09fc18b4dab857a36ac15d4e3f8f6e305a71ec00700e538ee0fb86e29c6b0a9415081011c6938e613f82a11c6f0d241a580289c6b086c0144e338d5a2b42718c7e10fca1bcc198882c9c5f0bac1768014978315845e0488b911625ba716c4a7020a00a2715ce290baa317c597834f0fdd38a63f887ed06a22cba453ca6106be1fc21bec78d0f161bac23186c886770cb419d837d114e20b2713cb231c42389601c86231c470e3c4054e218e9a0e34404492b8fb224aa298c2810506002a111c7fd0a62042c1118a509c3f1a4c34884171c3b06a40054e1b8aba1ed40348e1711ca2ec246bc46b11ae219270cc0531535138627085bb1bf1385e09e85bf0c6d38563d682b9057a04a40494e1390162a6c1604e11854a013c6294e0f849e20ba287c3cb0a1d383608280f90635382e3ea85f70ff5382607b80da9c0f082c0fc4e0581f60f12701c0ff02a1380607c80dc9bff199c34c4dfd85460a9c17581849bf718041bb88029bf317b431a47e9866a1fa26fbc6b11beb15ec3df4df38af60f4a6f8c57b17252ad635987c69043208455a4a598cce1d1452c4def8e8220226f6c123012537ae3548b289bd314342f185349bcf01e41604de580fa17e469f472981220b022ffc5ff0e51309661281ac9bc708bc1e34c25847a30926f0c50d1bc12d5e03c8b569bc317dc29c4ddf89e21df204fc13f013d37762de8b950f4a34c26edc7d50bee1ffa6ecc50d0bc614e26ebc5bd177935963dc8d64836b1ab40da4dcd8b3e134c36e4dcb8e8e1874407410b821604343ff426d846209b26dec033012536c63db80849b5708ec0d64da3847a06b26cec7b304a20cd45ed4d8f92b222ba6bfc7d10fc535e61c588089aeb0fb45324d718f9a370a6b7c7b10b6a35063e787e49a7b141c2da852a9a77094469ac4e30ed50cce1998179052534162de8bf499e3)) (q (ReplayFast.packedGroup 6 0xcc24e8451089e178411d843f06da1aac35a8a2f1fe618147d38ffb0ffe25a44ac8a2d1fea3fbc190827d05aa2adc78082a30126029c7fb4ffb9996274c3ed8a3a9ff300cc358849c9fef01440498fd101713efe7ef8a2f0ffe25a44ac8a2d12a23efa7fac9510fc53fce01980371fd2155431649458f6e289a24ec3f907fa001c4a2444d889a12741fe4ff1804a009c1b3443f887e0f5c1fc4fef92a23c9451787ff12d225643f18fed93be0cd44da4feb84a2277a7f4c2af0f853a8e751896a9fcf25445164fe583e205ca7ecc3990071374e7ec8dd306ca3f940968fe29fcb168c06b8fe3872200e27dbcfab1f6d3f6600480051fb21ea41fd8365004a365c2cf4fe1960a1f5c4e94faf8ffe1ff47d6871d1f5d3f7611f82370dbd3f666e98fdd089e00241fd8365004a3f6401386b5162a062a7dbcfb714853f7e3d88a2c9fbb00241fc4fd99fb23f6e09681250b453f6600280391632036c11b85a50f5a05ca7ebca2d1fab3c947e9c08513953f4607a80da973b3e9c5058a37173a27ea59ec27316793f3e4db89af137222844d640b5816a02dc07d80749f9b27444f289bb144202244c44fcb8a0a281a7e4c5170aa13f1e1118fc5859e0a827e1c50513893ef6227843f0aa1374e6e98037006a002400283fb06ca0fe4012844f01b63ef47e0cac7073d3efe7ce87e09f7b18742d14fbb92463ee65148a01144e27c420487509f4f3e9c6348a0a9f6f1f2c3e98a3a9f6b28a43928a269ba7374c00486b107f13cc61758f309f670bac1504fb1945e3e8e7d18a009f5f28742f68a029f5b290450385ed14413cce33587ae9a2f345c7994fa9946610244fb4dd3872a00241f583fb06ca0fe424e8a6b089e10fc3558fa50c2e181c6e987ed145931a63db8c689ba717846e98d011f3d3e86514865b144d374e1b687b106fe374c7cccb1513693a9614587ae9ba73eac7cc8a2b1f5225a47d08dd31d4a282a7d5c7cb0f9a28f27d4c7971f4e3e6a752cea514493e9e3dd8c689f4b29ac2ed84d497df1c5c5f74fa38bda286a7d0c8e3159e28bc3e587fe9f3f3e7c2ae856113013e7e4ff856b12f93e762de8a1a9f3727fc5038a050b7a307a7ccc9510f6a25647cc87cd14513e6652e87e10b7a27727cbc35100513e5625386dc99a300a42388cd09f2709fc36f86fd19463ba671b8ee89f2304a4091831e9f1f28d42da8a1086d3009401383689f1b0a3418f4e618a3a398209ac1350c6e045c051472783261c9c33d4f8b893a128c32b4ec58cb63b127c4c25b1f0f0e1c1e348ab94f60d642e885cb11560dfc06b82d987820f1416c81509f0b0d7438387ee9f072ef4293850713f93e063d582a499eb030467a4f7f86ca115a7b7c127050a0c7c26c820d03f53dae31186211efa06ac7b787ab050e3daa7b7c1ab05823dbc2a78cd29efb0a2401c81ab1de13dee2d58d309ef31cfc4044f77833e0afa7bac6af082e2922724c7990f261ba47244f1b8e963c6a7b9c067138207944f34f718846002a7a3c0911e8d3dbe3948ef11e8e06dc7b5cf6b00151ca61ce87289edb0e441c980389ed7108c34c4f6986fe0c627b3c4fb0cad3d9604781b69ad3134c0968a9e827304e46b44f63811e146c2ac409b8712026a7b0c7450e8600e27a2c7850efa08541344a4d8c4602441ce803318ce1a3c7a28a4d0ab13d7e39b880c9dfb11e477e4f5d84a22f6a7adc27d05a212427acc03d01013d5e08180729eab09f41688ec29ea7314c7a8c0731e9f008c0c24f4d842209aa7a5c4c3084d3d260d5839b05713d1e3a5874d00713d1666f85190ab13d0e1ca880e819b182c0664dc98a0a1ee45e24c89894e32241e283c101fe0bcc014820f06360c5c49c811d051a172c06e4c89894e085401480f91c1a0c64116828b04d61bec0fd4aad85e20f041e18261191107e637086dd02e207e2244c4891b9129b662188090e7a00e22c4c7eb054601c4597449183460af21d5c5b50b11088e1aa8aac840716842cf80d114d903b619a87cb116225744b58c010756330c6038203044603b42484c05866a22c44ae83ab180e04c46024f418a3e002a79fcb5b16ba15fc35b4f3d85c20b7c00a4ca1869e32821bcc65706f2193279dc7db0fb2271a79cce151e6f066c00541fd841a07f279ac6ab0f8130263928c0917353cce1288db89e6305fc1504b3f8fe22cfc3f64d0d8d26343434a42ff92d625a4496888705fe1b2a797c01508a907ce0f980389e5b083c3f74f2b8e9a20221a2c345068600a2794c37f057139661028e589e4f07ac18b4f258f6626d2791c7330e6a00e2565c58312962b2a19fc205067d380618e8317024a3802790c317063207bc78fc0d100513c7635387391e37106c34b4f198a1a178c3904f17842e062278ac5710fde08641534f138bc2202a788c815102e09d41994f0f90123a7c1604f0d8f66007a785c6510caa127c27d4f09820a0d9a783c21b04320aa2172c07105ca254a782c6ab08ae114c2bf80149e070d441a7830d005229ec23885a29d131ec47444eaf857a1a54757869294e329c43b24acd899a145c2d38acd0b3e329607c8eca89b304b46524407880e136421d4f018512001455b82d50092246a77fceff14861f3c50c4eff8f961f5450b4efd8dc61b7411c81f89df71b74370866f046e07e277cc5cf0ba215c469c48a7914e1fb277bc7d30fae) (ReplayFast.packedGroup 6 0xc841a0902b04de42145138241031a19ec516892112b23fd2875c039034a3f92874c0d70c16168a815cfb7148628dc52089a713d228f481587151eb93f967f28038a1cf29ac00550e18dba42843ab42d985b24382872d0bb01252e9601b8ba4a1c706ac15c50e181623f7c1fc86b50d5643848718a2f128a4162871c3f9089e2b1c1fc844f07f600941b2844d16f60ad486e8c13057642ec76585a30b4a181c28f9090a1c30fe42278b14a1bf290c4ea89bf0f6602125f6d0a11b9a2fb286ec2e106f141ce2be8b0e81630b6405843698d560fe216ccb7b0fd90a9e13e82d520361ebc0b4891a81630ad456c83eb16f60fec1fc8365087e0094013844f0d621ad483980b1161e202c40483690c3e2c4416c40b195b2437405889cb1fbe286c51687d121a625744738c55140102c67f880251826009c15380270f5e147c058818502ca081a153c7a9211e0a9c0b48dfca1bb2b6486dca1b0b7a28b2800c93b0ecd10de68d89c313a627244e689d1086e271268dcd1b200227aa851d0a3146902c6013802520c23fc41738b0f10120a9462980b116220f1a609c7ad0b4a36046094edb9db62bda86ccb050fc9435e57b8b531211435658287e520aa27544d488fb1381434e3f290551352301c4e050b1a0aa42c44d450d1810e00e2627c7e50fc2313c37489d115ee2792867c5170c0a167a866c9030f5d432e3eb8d991aa21fea864c01f121226aa845ca1d1392422c4ee50c7947628146eb8a1ea1131ffc84487252179431628f8afaa187274400f89baa183273c00f89b8a17f01440054ae38a2e2b8a85ec9cd06e6278285dc12b0246168a85cc60b0b46047432950b781e6304a6e6c4771b99095e12b821ca0a307cc8284d519aa2279285ac27d1f6542ce23b86070b3d414636f8e9f20a142be2d085a50c3a30aa57dc039215e002a56ac9ff13662bec4c0443789c610246eb8ad5086d42a64e290a917e942c619a89c0995303dc65450af8f5a069416050ad943e044c50e50ab8f5a335453f4e0582023812854c5bd13fd3fae7f5899ca14f00e4669800aa14b1f6c4c3509b8c16426a851c5bd1439428636e82390dc505f60be8172a13f00cc3ab509d8fa2272a84dc5a30c9e047406d50998072401e0cf82b905820b748035097901e167c2668c2aa007182c80150958cde07cc36f50938cde07b43714a678aaa1ebc0478a66a11f167c84785a4a1230ae400581a50071423e0938fd09a8b35144e5508d93a60dcc4f3508b8e4a2422844c9cf06e6278a843c25f0f054216842871d0e2e28c2842ca330e4a28e2559d05d1566418a6e9cbcf13ad0ad615a8dd321070f74840c51d183541fe30384d49ba72dec6e9507d9f42257c4978a291456289c3e68cc4a0ef09fc83b43f78d620fda83dc6e913c92fce1c8828517e541e60f786e2a0ef0a2c0c3507580723c8c23b86e0a0e718647e450719fba07bc837c6df0dc611dc3ab506da06a282a835c58d0dba134c3ab4fc18a3a001c23c8fc0a0d3269c4df8daf131940964ea9025137d419e51289bf13d2220c4c650658b9a00a2831c9bb17fa26e2830c2a705420b4c039505f8206041415342d185a2406a82ecfcf1375416e51d89f9141228d44508a3e9f8f09f47e3505182e6002a15ac2b51ba641442c681e9025a128c5bd8e4f0012333c01c5051a0a2374a82cc0851faa274a65bc1ed007219bc65b505784fa404282ac32d064e26aa829c059001541461b28b7b000e14747e0504f93962bdc4ef504d89460ff2825c223054541260c0800aa08b3f9c8225047978e3f067fe85a6856b374c2518365087e2dec72783fd000e14742278ffd2092172c2d3812d208e0ad431680371f810ad62aa82b50f5d41266e984a307fa2dec1b290490b521ac43558a2f128a28b47f38ffb1fbe0db43f08957159e28bc7da87fca093001c7fe851d0b4e411e30e8abaa08b25643f08a2c9ffb03e409280da9fdf2a2c0054dd39ffa374c7f783651fb607a401c8a7f0b3e333c2698e4f004e3bea0f4c23f03d23bea821cbcb1c754076545901d0b3d410601c84cb1c9b147c72650319f961414818503f947a290c4fd8a41146e392c512503d8a02135281cd03913a540ee4e98a432073007c4de5037939a1c744e85035938a3c344d7503393f6157c50550318dd22812817ca3d13f629045058a370812141432d8715181940b613e8e5f057940ae51e86e9148140a64ec89d713c222844f2502784e60c8c18350258f6a0212811c9bb136e26b44d98e4b1371408652187b71469407e4f18e3b13c140761ec800aa03709f4152501992da404e56b9012a02f021480acf251459404e4f88a29133a286c6968a2aa0230b3c48d500f8092002a806c2df0f85402e047800aa01319043c1500780a2024a802c5051819400e3038038a00315a44ff4fff94fe169406c800a9fdf3fbc7fec3651ba629fc2d280d90626002c1ee87ae9fdf374c7f787ed1ff92d9e13e8b669ffb0d947ed8ffd073e3ffc24e8fd1007229fc2cf86170c0e0b6c35586b5145a3e9c7ea827d12353ffe1b28a809ffb0d9401c8ff98c3a29fc2cf4f9b8f2e1ee47cd4ff7881237227f7c3651ba629fc2d28fef0066127435580551c121fca7f9cff30fae1f4c4e74ff393aa1f6c51e4fef86ca374c53f85a51ff20e1c7f74fd180963f427f7c36514fe16942cf839b1fbe)))) (q (q (q (ReplayFast.packedGroup 6 0x3e927dfc7ad063d3ef62e490649f3739dc2ac4f2788ee1ccc36e4d158abe345276cc72b10713b363928c0c9b2b11cc01c4c19804e3b325e6cbeb063a08dc0fd475d842e0daa16cc5170b4e03640f581e70016107c1b240b181620b64251830e889f404c4af43658a3a00e406b85a6856b27ec5128d35148102c605882b51016113c05882d909460ff41fd851d1f7a1ad41b285a70b96174415a8fa70eba3b2c57c8d968ebb0b6425183fb0a3a393c60d444f85b2128c1fd851d01620ad42278ad91d91113e3ae82d909460ff41fd851d000e113c226836501623b242d385cd0fc7036c08e86548ebb0b642518b111fbe0fec28e844d1c9e0d946ca80b10b520ad434d8ec90b4e173477180d700523e9c83c85db09aa00e40f385db1fce3edc7d08a2f208a42145138921127619ec0c6824104861d9c51543d987b206b22c6c57120c1162e3d6859307dd148e71b827f20c1114651e89b911f6278a21bc4f120fd0c3e35583fc81630b642c7858d0bc2128c2d482b5179a02c430286190c2e186c21b84510d6a1aac727803921c20c3c29185d116e231c43ae827d1b2e2f843cb894520cd148e2ef8fdf145e008c08181051fde2fbc24ec2d512a50c3e24e830f14f5127634d85df01fe04147069001045a0f1221bd04d05b108364dd87b5218502c616c858b094616a415a83eb0fc62b6421b8a7b0a461fbc1a7820d016229a41ee849d0f5e09c41fe844f1a023e7c5008c271f422ef428288e31396289c51487bb0fb6219a21bc7e30c3e187415a8ad9179a0b642c684a30d36177c01180ff020a393c1fe86b50d5600e421b90a120011f8e16c858f09460ad43f18a7b0b960ff435a86ab1f4e30642918d97984e3f4a60cc28507dd1f8e5e682d90bc2128c15a8c19174a0fec72783fd0bbe002435a86ab004641ac0fd8e0d0fc5006e51789a513a626f467d801a98332f3416c858d0bc2128c2d48b7b07ba400c1fe8fdf21421aac5178fb721ea41144b44bcd85b2128c588c6b107f92a4e4a28fd28b3708e411a8698893b187430f8f2b00710f6611a859a861f0d3c54942f992262f3216cc2d9000e14741ec83dd061e0be42cf43d785c24392187c7f30b4a36043d7830f1c110be66cb82d907b20f7421f851d000e0ad434d8f2705f22b64857861f1832382401180f307ae1ad43559001086f0f14588880887af42bc60c802507f90be67938d970bc20b641ec83dd087e0f5c0048007056a0be424e8fdf086e113c35a86ab145e3fbc58a8befa0b241f43db89cd065a26da21bc3fd004a304c8808ffb145e009c0128fdf0d6e061476c8ff120c2425c0d586990e2610da24ec2f907b21474003844d093a1ad435586051fbe3fec2f085a5211e2fbc51790f5054e425a24ec03309392fbe60c902f01e61ef432b44379a8a200217ccffb0bc20fac34d900321823f7c3f186b50d5a28bc68d8fa11f4e3fbc21b8fbf05f23fda3f1c69b145a002400387e30d5606b47d38e811fa91f8e7ef83eb145a3f9c7fd83fd145e346c5f78025004e3e6c13e818520c2406419087e312ba239c8638bbb1455430630b861b007140d63dc808497df40547f38cfb21be021481a90c12186270c5f789c8a207134c3aa5029a052278a880c2df1d8543fe38b8a2aa10709fc1a082e7210543d67d390faa12f25a44ac8a2d211328ac51489b521e2277a841c317045a0f026cbc2d907b23c9c358851d000e0ff40128d96a0fb274c8108084a05f32a460c449d893a1692815d01d13d615b44be501d8abe15844bd500593e215b44c14ff793e228047fb8a269e4f420c16c4f1f850a0c5a6e6d0890ff534de204855f2009166e117821c84af0d0c0f38256892f1414390443f8a3a36046e690a100710fde819902e85b310fc16c902b056a166c79383211a6e167c80e8f1f152e117c24b8f33069e0fdc80a8fe7145a41f484b8fb71fe934de3f68d36a0a31f4c517479d940227c45158a2f1f721e7450d4d3785b23c9c21f859b1a6e1694068902b07f60fe4013844f21e93fbe7db8a2f210a3fbc4a287fa9fdf25a44ac8ff514593c9e2cd843f05b20ad47f7901d1e3e0a2c7934fef9a6e3ffc145831702e2306a2cdc43f05b2166c7f78a8b0b3e16841018a9701ae085c23b800b0cde41427f7c2b505b243fc7ff82b505b243fc21f8c1514e729cc3d7459b85b20ad463a8fef056a0b6463a8fff0b3629cc18c50ff94d6166c8774c158f56166c60a4c75851631d287ec3110dc543be14590eea1f742143fd50f98e7e421a78fc59f0b42125c78f50f781ae0c7a63fcbbb0e2e31fa879c4cf09a61a627f2c28b0cd63f940d380389f4b07ac0b9443f85b2147c1b290e70fda0da487983fb004e40ac1fc86b503161ac42278025087e0d94226851f0f5a0b6415a800b21ea0c6406b8fa4a1eb2b1c1b550f387f21ad435883fb004e0da481582b50316147c3d687a921e6002a7d2c7ad0f520c640b685991f4a3f92879c80b1012187466a8752a1e30cd464750ef83ee0c7a876c27f0f5d433e799800aa0572dec16c82b506ca3934385869b07f60fe4226843f1fbe009401386b10d6a1aac815800b14d6433c1a09000a19f09fc18b816720c140067f38fdf144e28b4515899d13be28a47ce87cd0e2a09448229000a0573934385827f15b2433c874800b1f4e29ac7d08fb70bb641fc01c81f1062e) (ReplayFast.packedGroup 6 0x1acc8bd517f8afa2d728bec57d1a0145ee58a82d508c215f48bbc51f0a3a45dc74b517985b61ac43598019029a15f405b80b90ca2020c2e68074a2ef385477bc16500153a667ce8e3b93be3e8c76d4b4d8f6e10245a64cff8a2e3a642a9446185aa33fa166cfdf0b5a2d447f087b70d661ac44f889cb14363e742b4901708c23e8c8a588f116922564487896b01d60b32230c99d1396145c71d89df209e258c41384611ae6260a71dc2e719ff18a413e82a70f5e36ac336900e8b5b289c67f85ad1c7628b276ccd731d2d38ee6238a2f1fbe451c4ab8acf173728a46a28e3a8b5b28b47ef8cff188e1acc358869b145e27c451489cb133a286c7ce8fb50f6e15a404282db04fa2e6c74490d906420a8c02d86ef1d121bc46dd87b7105a3b644b588e7124614ac6db85ac9db31edc76c8c7697371edc4ae895712462b3c5cd818d1ded44ee4f88d1b1f4228bc5008fb51f46394a67fca2719fe311c358869b227615cc28b8ee3162a0ffc51787c3058628b47fd8a2913be26d46a287511246301289dc9f11f4e3f7c7d08ffb145e28047da8fb91a8a1414204892100ae23726b8c9cb19fa26d267fcc470d621a6c5868d711402289c7d38ffb1fbe27c416d8fa108123ed45a08921124e2224282855f11ba33fc29d4d719ae2026a586c5730a2e2c3474cc5511cee32926b8cd71140215cc28b8b0d1f9213246524d71944e311c7ef8a2d22761acc358869b0a663e9c16d8fa1145e27c451489cb1f721024282855f1242249c6b88cfd111209c44da853b1f8e01e474c8ab68e4b27d439289fa9f6b3ed4517513b806a00942e4846d1771311e4059045188d2b364038acd1015424e8b3913a9e5b10247624acd959a3aca652c59f194a169a427c2730f6a3b1203fc03d0a0a0c9c3e887e512ba239c4ab82731782219c32f8815109e01fa0fec19b02fa07f4796459194f6164438190929f2b1ea42c88f95126945d6266847ca2e7172c403916722e6147c5d5880b1c1245d47595173900e172c8b95175899a168a8b9c59f099a3acc40551718a0a28028b7ca2113ca26ec04f898881b700d4003847301b6169a61bc217186d45b63f68a610d9e168c07b87f0a2d7279419189baa2d313442669064a2cf00d40198752996b1d1c65a40cd9f7a03342cf4acd89a22b32534c20b14d1046632e865f102a16e408c8534998b196c662516588ee241a8aed15d1015458e4059161847e31128afc4771269457611f8517228a2aa45668038838b00e4043827d0389412e171904a9f2b11c47ca515b804a129c5dc515994122f044de480d8e7e0e3440651578732002c882c51f220945562d08653023a00e21b3c0f706cd454e24c85a689cf1f442734109821221a2793cca31e4d447e3ed911ea2a30e54536514f872a202a8a6c9f12297289c24b8a00a2930e6c40451458c3204a409291450b4d451e7ce904ea28b0cc47cd42ef85de0f1a8a1c397228333640054d7fa0aa35fa21fc66d08f210fa89fc6df0f560c7a89ec619100d44ee1c7861f1019245628e8914a27329842e8913794f21fc289ac5170512023c198858f00b144ce0f78e56a26329ec13083c09a1f1f5c6878cfd8fae33f2897ca1f140a17b46fc8dfb1c2e200c1ba8cd6839f085c10981cea25b145c79c512b8b9e29ec0c18fc6995703446558ee8a253145c13e8d2b17a2349430b861b16313be677c88a69def09f415c836d1dee1ff2893c74f1d22002a803c387200d3ce628e851f1e7144960fb8172a24703ec07e82a298e731cc298510b8dfa4422883c18502d2059c8834fa585163e923bbc77722162cba890c2370631447e1398866a23b02c4254511b91c62f025dcc59f1772168a88cc05b17610d6638383590fe9445e0028072a22b2f1c889c28d0f5d31de3e98c76a223271413989aea21f272413989b29d230a1c7484f21868a3c8287ac19f0071437e27a90de9db31f2c2f885f31b7643d44168ed90ff93bf6004866d1df944364e68af713c11b560688fbd0daa442e07e8652a21311c453551079dd211c43714ee984fe3ba40144fef8a2e03641468fef126e0c7c30d81f500713366337828b19b144161468fee9f2f3c846508f96a20315c43f950f59b76341a86fc6fd0162437a2bbc5e113ba25e42f6857713b14386167827d0832105404d874f212124563368914a1bf1bf423885c9095139ce53d8202867b0cf47394e9584163a52863c11d01e703cc0a74fd580f2028a17fc96905fe3f52861c08f082a002a857ca33173628e2845c0350c1630b2837cdcd1212422c2f689d89ebb17142e1882c85f7256449682fb191d23861938f5c8d9b020c00544bd80e20aa225cc4bd097224f449187508893309436681a520dd0cc62ac84490aa5045e40e88e10661043608b810c8d9b05ac61244e7865a09cc182410d821a028a198c4390876121c27342fb865e0cc417d86cd1a0d1b5610185a30f5a1b5418e509795ae315a7b4c2851ed10d2601183ef06920364830507d81a20daa833cc8b180d41961f4800aa08b18745474313862611cc2d3502f869e29ea54ac28b063e090454a4e57851a395a80cc47907d21b7426890e0a02729ac0fb817308ee1b7c11e875696ab2d543fe446f8a3a16842cf80d108de00a27f7c0d915160fbc18c85a71f7a041424c85de94af295c0054fd592b2323a7e9c34302da)) (q (ReplayFast.packedGroup 6 0x20ec514417d959a202c75d8eb9188904660be8a2d0d6a405451589cb133a26d450d8a011f3a277c82790550fa209cc2ae87bb0a0a0b144ae8963110e35645a4882700c2344c579836f023105f6516807f9a36405451589cb13e226d450d8a011f3a277c82785050fa21024139889d0f7625742f788e71692221c5d8853b0cba01fa066c25505661ad402b901500c603347f3817d0ae62b1c51689cb1afe255c5678b9b145d05f65168ffb030e272a066c25505661b44066817d1f79061e7d38fe7145e42145148a2b13e2323c50040cd84aa0acc35a86d1019a0ff40c3425580c6015c80a82b30d6a0d8c28b82551d92061c3684255a1b60952368ce610d6a015c80a80630d36240c36883630dae28b4112cfa7160a28ac4f88a2f140214142af84091806007430082248daf0b7c8be8f39019a168485984fb22aa00cc80346d19cc2145c2cf87af1cee19bc7b1800a8567018c02b8444841b08345204187830e16a415980631fce3e847fd8057202a111435a8b0d1f4e28b44e58ab304e645c47674445a02a28bc3db903913960f6678689b48567015c80a806304aa1ad47e842559fce40fc5168c2312be28ac4f88a1b212e28a20f6c3d91455073e01a909e830f061c35a85a900ae405403182df039e0acc7de8b0d0b9a05f476c89030f5e1964337800b22fa01dc0f684770b2a1b5c36d8059011a00e40cf825504820db45168fa7160a272c86a895d12ae2b3c4da8273110e3f2c5848d5a83db32942d382bb057a03540cf839e82fb1ea43d6851f0a3a002c0cd81ed02f90ace60c8363085e145c77e9127219a19bc0058f631cee396c2688efa839f061c16f86b50b52015c34d84451f7a2c342e682611f4e1f0c8be86470c92005c79c80771f120f1c1e48ed906da0e2410d81cf085600e465b818d05660adc4a0800b0f5e01643898659017619ec4908ad3113e1b4458289cb167a26d2368d1591315111616f86b500c630641b18517085e3bf48938389070e00e423b8ca51df613442ac442f894e1c421b1ca2d1b7628ba0f4ca0711d626220c3d0590f7a018c35b85a900ae405434d8fd11e7a0b6c1708fbd0b9a0d8c51580771f2a111432c87ab0cda19bc0c3800b226a3e9c0f484770da21b6c217821d08aa090c26b903b1f4e2c144e590d520da25744af8505110e2b5c139876b1ad626fa0f4c18706c6405465285a701aa03cc32a84d709da00e40f486e7145a2c1453883d98e3a28ba0f4c3d903d20b02222c7af050e0a24005891508f211143f185a6a0b3018c35b8fd10af61f0a7cac5a9202a145c7ca8fa70e2640ec4e590d512ae2b3c8648a2e9fa3015c80a90590f6e28ba76cc91501b610b26e7d0850e2a28f233fc67f1015180e3018678991f196c4508921124a2564496896d191e373c3654aaf96a63a2254fcab715f206341b690430225015e02b8a2c81330b5476c405780ae2a7c2998fdf00c6272c5158a2f0f6e1c7455786b513e202647f38a291dca392c4ef8b83161d02667ef8099155f018c54f8a2f0a2e1adc037857506623f9c2a88ee5012243844ef4a9f8a2e018c4058acd100e451475c8a9e85f7403c48d40998a2e18a435a827d0f5e19b40058f63011e39dc2148ab70b4e00d40e08fd105a101be28b846080af28b404c8fdf00c61a6c0378ffb0e123e840588aaf1f4e272c5158a29140228bc7da850520961ad44f88fb90abe1024490801d1d8a0bec02b504b8d6e411e2bd8b14955f2b6440391671d662aa426384cd20960bac557827d1e721ebc823859ea0971adc79f857b1e5d01be04c8fdf00de2b6433fc8070e921d1c622406f940214143dd89cb0fa2018c515869b145e412c35a89f10abe1024601801d0c0201bc112c71d13961f444ef8d45064e3b9448490d700ae1bd4379896b12d21714491889f105a19fc1128304a097018c5158a2f0e3a272c3e8869b0d6e26748c089df11c21b9c8bc87a908c101be175827d22fa3ce431487af0cda002c0668fc72096060c0378028819b009401384710b9203345dc4a7194e21f828c0c57b161d45e613e8449156e081c09491779fba0e7a04cc0991459321e13e82d515762be4103909102ca021c74b4099939602640318c870d6a27c45158a291c96286a643c063190e28bc04c8fe71ff63f7c34d8a2b1452267438a88e116d2277a04ccc8700c61a6c8bb86b5001b346c1758fdf145e27c45158a1b1f3a2804204850509c61eec7f0904f12ba258447388cb1692244c295843b0a7618f402d800d00f2026409880b3130545de0318c871fbe28bc50d8f9d1402157465a4fe19016201c1c6838f107532d616a827d08c22da43d4851f0a3a413c005895d11ce2ec402d901b054605940c08ff1040e1c4465a8aba990f018c6dd86b5139605046434dbb9a3627c45158a1b1f3a3e8c44e8a00990f3f7c451ca2b1452286c7ce8a01190e399a0a0c7b71fbe050474c45ad88c20b5479f917682830b9c230851f0a3a002c0a08e9702ca38520a0c3a11fbe02545158a1b1f3a3e8c500871d0aba2e9c4b5896912de2d244ac89131aca22346dd814080c7018c51342cd85921452031c5ad16a228bc51686b10b5a0b345868fdf16a23f843db86b313e2272c4ce8a010a0a157c8c089b504e60cb4451898322f2277c6a282c501da239c44988871ce20a54672865d00c5228e4518daea303) (ReplayFast.packedGroup 6 0x3402b87c70586192c16f8445123a26d44ce8ad904e636bc1b688931809061e0668fdf044a015c325800d15b2061c403464b85aa1f02076c32704e603b2222c2df05aa1112229c3ff09ae114a066c6cf05b6003402b8aeb1396289c36782d520aa1f4416f8fdf13be247450089b5133a1eec28282731b5e223c4338fa116a228bc6a280ec80ff099c0eb81d902ca3c5c0c483c90432192a006c0cd16d228b403f82d500fe2e6c06687f71fbe015c3e2855b144e28ac7ce904f12ba248c61b85790afe28044f888a10d3a28a40068cb4986f3f7c7ce904f12c2244c4ae88e71436277c51587c50ab6260c09f863d09c609f44f88c3717ae280470a8bb10b42016c60c8f09054501fe03f8e791ae6329273cca1b058616f44e58a01136a415413988eb123901fe03f805717ae33fc2bc8ca59436272c4ef89b5194a260a03fc07f1c6b289c647c7bb140101fe50d8a27213a2e6c02b8c8f0f4626d44ef8b951306320403f4c8f991e36ce4e582731369323e7ef85bd21a625748b888869737311c06641258a2e15d401c812502523e6c2d347778af21f121b3c5bd03da28044c18fa3021e2e9a066cfdf0eee033471a8b9b06ce286a5cdc2c3214635cc0ae43679c6a03343bb8b9b0f3240843db8d7305aa0d9a5cdc0cd0eee0b545cd40ed858e019c6d980ec819b033450d436793d2323c4df40cd86ce03343bb8057167a1f121b3c367145933f62828d99128333f44b443679f4e1ddc2de8940819b1ddc06683671c6930de6c782a3054a3fc461b4e3b842e00a21b3c0570f8a15e428b83669c6b28b47ce8fa70eee25021b3c27d0b421ebc6c78f8105460a9c0c183669c2b09f428f851d1c2a3bdc6294d8f809603d40394d118af2340e17a87c4951b09c43d28a8d054532de2dc8534994b09cc5ca4b0d935e26f458689aa991f2e544c64b9b9396405c17a8260967b15e4130483b96562532066c5a91fbe015c3bb87c1058620ec3df857902ba2cf43cc87b7204227a4512898d05aa0b7c5ca80cc82bb273451a8a37143a278485e8985221a363c0ae4b3d8f820b5416f8d969077272c7d3883a961b17b476d4941939620ee7ef8a2d1c7628ba3bbc057159107f625381fc8d9f015c3e041fd893e1e1a04cc6a11339015e02b8099128207f42e58bab0fda086c3bb811906c245cc07b86ce83fb250404c8b0d167a1acc02b880703fa1fb43f88c5b043645b438641fd80ae202c1ce86b3100e08fc2e78a7b10763acc55984cd1ffa169c3d487ad03fa29fa41dc23f10752cf65b480988d9f201c3f686cf0b452c3604c8057100e2c3435b880b073a1b4455480150cfe3acc26684c70f3a173c5598ffd0b4e14745bd8b3d0f7a11520f4c9a313a226ec4f2916b058a09cc0f44b3d9396015c04c88070e26250458686b70da219fc4058eb3099a1e742e78ab31f4245747cf869b144e28043dd8b3c956701545594b3d8b523ff42d385031c2a063433d892115a626d43da82730a56237403390a481b72dec28e80da961b02644058a8f15752c263e180b30b012ace003851f22ea169a4a0c09900ae202c403817d1df23acc266879d0b9e15dc2b890b500ae02640be8ef9100e202c75984cd0f3a15dc79f87e385aa3a5a3cec80b0fda319415945778b9e29ec2b882190fdd0cc607b80fd185a168c260865284ab023c6d541199756172c5b98adf1532128485c8bb88133015c12a86b505be15dc12a809900ae046428b8d7318c60544130c9df139626d45178a1b13060dcc044415194f617442e782df15be098489883c90712054208cc2550d6a04643ad80570d36346c51389cb13e228bc3ce8a1b14021f5c6ae85051a8a2d3212ac1190eb6026402b86b70db6145c1988575011e32942a883df0992002c1438c710cde095236dcfa70eb6272c4da8a2f0daf1ed400f46d18afe340208cc1190d6628aa2bbc5cb161a15da08cca2701321b4436b86b102311b5e04c8b0d145e1edc6cb46d18da21ac451546d180ae1adc3688bab0b961ddc3f646d19f4e02646cb458d936a28bc3da8d108133026451343638b962eac3f685710936128485c915a841b44ac59a409981320bac35a805702fa1a6c1b1820d0f3a172c2bbd17d1e72318a1b1c27d00ae145c6388ef918c62f1c2e785d114f6060c2c642b39fb62ee212ac47d004a173c76585a0840f05f45b882e716e60d5c59a8a7b1e7e013610c8f07009a0a8204cc20d00ae05f435b904701320954103409984fa0b5402b817d0d6e145c6388099066232940b483e705f509567d3817d1b9e095435b869b13960acc04a8363145e3e8434d890912d62d24491867b031a2adc03c8a011aca286a1b1cfa71fe627a44ec89dd13c615dc837855d153e25ac03c8e788567272c7d389df133a28bc6a28a1b1306345c484420780ae095413e820d02fa1adc34d89d11482279451c87b7210a24244b58923215e1d440c683ff156e3c0410381290566145c2ba855085673cfc049425584fa0b545b88b35094e38d410c8a7a841b3be402b417d9f0a29ec59f404d809a01ca02bc057144d046652087b7041903364d48db1137d018e6818b4080af033402b901500c61a6c5b4817d02322b6440381870d6a28b4389869b1456272c4ce89df0fa223844a88eb722c5061e80a8a2d073a0e6c51589cb13e226d450087d1081209cc3dd85051d8a))) (q (q (ReplayFast.packedGroup 6 0x21b4147878d0f2a33740428e09002628bc6528a2a9c130a3c1304cdd90da1e541478e451b2d31f65168e99145d31366ae8fa090db187c30e80391d763e8236dc785189a1dfa112ca27001a089450089cb0a0a1ed466e8fa718fa178414782730db621b46ae8ff3110e23744b588f1092e3e9c2f0808521f6004c4fd46db851e3ce436d8a2a90db1ed42f0828f010a004c68d886c99bb187430f82db07162b1c01c88091d3e08cc15c82bf078e0a240558a9a871b0e3475a40558b4a01547044c7d99ba31f47d34cdd99ba272a436c27310da290c78c89f89e2f0bcc5c9c57f172533761478b7518fa405478a4c7d8c3a187c01c8c0d871a3de2112cc8f1396003478b85e1044a28043da85051283250451740138afe004c35a8cdd0c5a04ac0908c7c928325048654225801a3c5c2f0861d0c3e089450085050f6a09cc17086d119ee346c34d86b71ed610246068713157220227b5c50500720e6c75d819f13ea0afc3ed807911ba23c469f42259e2e28044ef8a2b143608944c14f3985be3cc42c087c29e631ad47214f179e2e272a78cc4090fae372278bcf0d1e2d33f63da89e7141233f45214f178f6a0a3c78ace4501093c36006861f0c3a00e4784c39b1ef13c1e44788ef092d3bee35884c0950f128427e486d8fa209cc3d985050cfe2a1c5e2411982322dc20bdc7b5105a20c4408886d00c20a5414c82c502f5343e3da80690b7e14aa374c71d1a1d18c63dd8630844b1ed411242ff8dd20bfa5f7c7f717dd38c64468e309db31fdc76c41518b9605420e2cf550389332e3de8cca96971eec5a54e158a2e385212ac00504a93b161cd8ec4991304b46444c098fa630223f5c7eb19050b961aa82e49baf15746eb43ab8a0e0eaa6aac75b1aa93bc61448ef09deb1d0489e86671bde2c8c40386231de93bde7c28c5f167d092635a82489deb2c6434c8039046e1b947ee849b1de91cb63ea872c91ab1ed446a42ff8fb60bfa076c7b301d92fbe80a8bee9c631f4471840638f76018a54fc7b7153d32ae65580289dd743a484d4ed99f4e3eba763c65b1d8d300e3dc8c02951b1e445464b4d8ac62d32470c7d111c11b5601186d495ab3e7c56a4ccb85b64372627cccb189d12262af848890f30b2443c401d8f72007244ec56911392d2e2068b4a84ab0a2412a4ed18f9a43c25e6c27f17993b3e1458fd29d8b1d347b54c8980663dba604c7b718111fae3f58c889d67009c78a42e580460b9270dc5bf1c3513862ae84e0879f09fc1e740db8f6e036a113c7b5044d39e61c0908294af29fc52b433d8f660cf26ebc7b11bad39be28e90c49c930a1c87547278cb61c9a5a0c7bb16810eae3e783aa813f15ac04f4e2d8f623baa711c5ab1da12dfe1398b7e9bf71ee46fd4c738f5a31ca70cc2d3225131de3db8c76892f157c24b4dcf8e92450a6acc6151c4535563398dce99ff41045454cb79f823982140c2811e6132d62838f7a975f19ac5d74c698ac63c625b3c1ab1aa92b9e3d490aa93a30b3c5b3411d823a42da3fcc7f718d1152e2a58e188e3f086c7164125902e20b45288125102119fe13987b50b7a1f443fc8bf48c6304dc3188cb68bdf17bc15ac1370c6d049638f81950cf5036e1ba872b1005015e3fc90d2801b003433f8ef900ae0034092867f13a20ad406d8d5d15ce2cf467f4cad93de275c4d68d9312f527466ae85cb06c62eac3f68c5b14c203dc07e87bf0b46194c2bd847709f50ad6092800d0cfe036c15a89d11df23e9c5158a27194b28046138d1b0e3a3e8c4f889b50a0a300c4e5879b1a1d27464e8800d1df219fa4e8c0db1f4e015c4e882491b2d274606d800d0cfe3574130479d8f3a274215ac0db145d092617a8c8080233e9c5058a37147a27a45128a4113f61c5432d869d0812228427183f70c06248c2f585ef127a0ad412882490021317619086e70fe5311e6c785a0986f126c3864b6d815236aa4e2c5750aa6430c2a8479d93ca0dcc7e6467f81b6003402b83311592192c67b82608663172c1b18bab0fda086c08c8c5b06620d82092c0db001a015c0be8b75024a39d42d485cb0cfe30f47d38c271c8a33dc04289c9138a3f0c4e089d5135225dc2f68882824b00345ba817d024a172c5d587ed18b62cbc07e80f70ca613c46164125801a015c0928517187a19fc631412581b63e9c00680570f820b0c67b8e4502fa309c09285a90b9e174453d8b2f0fde0c84109877f19621d645598033047e08f404982c104e202144e289a911d625da33fc5cf0ba229ec59787ef04260732260c57f0f7d07363c38cb109f104963f68c630fe22cbc382851d01ee1f043df83fb0b4630b42c08b6d099213040e6845681b719fc006880b100e0e7455480570f823cf467b87bf188e04948b98eb30b02131c22b8807099a1e742e880da980b0c8c88f888f044d2b363db89e1136e28cc4c28a3100ce3922092c807159a202c75c874902492e6e5cd86a10d3a268a5cdc9f70d3e26525a8cbf516562f023e4c57f19591b3e2be8d02888b15f473740f38ca603cc2d140ed86e603b2112c32304e614142ae813f00ce0b1c04482271ab20dc41b7888f112e22444778913115e31741d78a51049e2202066c3ed1a510036516800d00ae2bac02b8ac90199061e2be87c8819b03340068a27145608942bd89f10d3a061a112c9cb13be0c9c06687d1144e) (ReplayFast.packedGroup 6 0xb5401c83271db63b747fa85a90dce050421f823b047e2adc84a807900160bec69f80830ab62c0c80e4225801a1824517420d801a18247d385e10c961ac419e41419eaa09f415d8c9705f629fc58040578172015c51389b51396081c1068225145a28043e882071f4e00342f08a1b145e36ec1b38013028243ec7f38aae86cf286c2ae8a2f0f623e9c1b34225841a0034285862d15922b1c722869b0d62160417282252275142e006812d02562be212dc8e70a55089623087a91e4d0836006861d0c3e0892103c20d040d08961c58e81044a00e210fc2711dad015e51389cb00ae1e5400680b9043e26d45d28c590bc2280451789df143636644b58b491cd6359210fc9b5043e3be47d0421f801a187c30e85e1140228b44ef8a1b04b6087c01c425b8aba197c3d087950f1a1e6c19385bd0fca25744b088e71692244c5d88d3f0a6a17bc01e85b880af289c4e580b91402003402b8ba518b23e9c12d858d1d022be40d6800505622a6c0548b1484b7096c02b800d174a316428585251d022be40c68a1b00f214147d385e10aba14e447a8b49124a25ac86584b313f61a745ce45258a0a26fc4d989ab0fae0dcc5a689ad00260982285c9bb13ca28845208af90fae0dcc592807909f725ac0e2cb491ac9015e12d800d038a015a273c39b1ea9071630e861f136a071477c827d05aa3cfc74b8e150aee1ebc15387f1178e31420e2c64b1e722ae40e244b385d61ad43e04057801a187c30e825b0bc2015c5048a23137a00e451f87bb0a0a157416a839b192e3d547408af914fe26940c680790d3e14e447a89250226118451d405784b62804006861f0c3a17843dd805705aa12cc4ee803914420e6c64b8e8114fe0634273895d12463d544cd869f08c242b2273c7b11f3a2bda259c2d50a0a1ec43e885bd0aba00e41cd8af900f214e4478848b95a6256446e8bf71519015e28287bb0f621f444d989ab007241542de855d043e1f9402b895d12c209ec13c8b49122614d42f785b8853304fc6be425b801a3c347d3825b02fa309c78a425b974a31647d3825b15f201e414c8a091446290c8468ead0fae3a6a14ccfa70f6231f212dc9bf136626f480a85bd1619089611e880882f73d54230415b85ba3dda05cc00d044a056c4e586090c0e182c2f0817b144e31343d18a2f0172096c3d0879b140228ac4f8855f1805096e1478075002e0a3c5168a0113e2260c196849711e222446d78299133902e67d3828f0af602e410083d914590806178882282f71e8c3c686091f4e181c2f0828f02f6172c5d587ed0642086c62d836101fa096c1008a3713c2432c00f896b1126089c4c2857d04923d9a100c7a30f1a3e9c517820109f6195c2ad857d0dd21e843cd8a2b180627c212dce751f410806517825b03da277c5c5896b003e224c124886c82f71e8c3c6879b0c123e9c303860b0bc205ec01c8a3713c228d410f90bd1db63b743ff85c30b8a25a44ac889f0916139c41a8885040105ee2f086091f4e1e6c0bd833d945e351450089f10ffe2b0424b417b8bc218247d384b3145e432c4b589691126256444f865f0cba1e8c3c6879b051e28b46a289df128e0cb419e848b0b8605ea259c57b0d621f1c5178a2d13be03b448e415b82b6289a1dec6b31a05056e4e5800d044a18247d386070bc209cc0ad85cb0fda1fc42598d5d15be1ed47f984a1077a280428287a71112125c4f843bd8af6195c1de87c28967172c3f687f104360c841398fa7051e316c1b080fd020212cc28584fb0cae15f437485250fae27ec7838b508dd309cc50589d9140e25f438e822715d22e2a292c7b50a49142e3da82731abe142c6ad85051f96276438e8b8b003e25ac3e48893044e25f2285c7b504e6219c447917d097709cc43644b38b961fc414787ed04360d8407e82731f4e1bec3da8ff304b6280428287a711ba22244b4849713ae27ec39283731009096e2bd84b282b709cc00682250c123e9c303860b0bc20a3c80a815b04b6282452185050fae1e9c44484971baa27e205cc0750d6202e212dc7d1051e182c30386090bc2056c80a8fa70976096c2858941140214967d385050a4a157c81986e913ed2506124801f145d142e7d387d10a161ad4500901d0a49096e7d381870a160bc43e386430af6005c01c825b078e2c640eb452584e614145e284091f521ba44fd450b8fa20cb4139828f003e356c57a906889771f44147815b202a09cc7d38075140214143d38889092e12ec284c6b113e112ee05c8fa70a0a40743d38889229902e62bd84f7156a005425d4075830e0534179857d1e2e1acc00c80b9016e020c01c807504be0e1c70242998d6601fe178807f1569056e147901504e63e9c4a08a0b13b228243eb8edb06e60c8c2e185c51b3225ac4b48893110e256444f850b0a1214942458305053220c40ad881896a327a4113898c928314141398fa7051e33f43e887a710ce2374444895712d2125c6bf80390dce2d444a08b638d6213dc5b14b5193ae36644fd486d93be089c4c14225801a08945138ca5189a272c3c6879510da32945ba879b0bc22d445058a0714121c745f390a896a31e54436878d051e02142f08b510026322a5bac28f16ea1ac4646808496eb2dd42f08c8b9a3628b47ce914d065a322c86c4c8d85e2099c659862d025a32325a8ca2d1f3a2d444c14ca59396)) (q (ReplayFast.packedGroup 6 0x277c4ce8a2d14521a7c12887cd0e2a2f6a008c34902f6015c01780110a461c2413f82d5072a3a7457c86bf000a00240b5816502de0ac464387af063e38e474b861d08da164c0548f430f8a131c88e46bf805e015c008839515f20b5474e834902f6148c13f891b035a0124019809301521f1434d900086930044017805705d60d241ca8e90869300bc0bd8349002116b6237800a8693015c13f83951eaa16b40fd820b069116b602b839515f2148c13f831f1bda09242bbca2b144e286c51689f11c9628a2291c27f069a1fbc3f88c6514f615dc1078e5720c100460bd8fa70022286c7db8a2f1fce42142f687fb12d225647448a2c802300440178057069a05ec2ed8fa704fe0b544aa82a10546140c70a818102ce059453d8ee91c820c7455b870b09360db47b6859900f202a425087c509aa221434d83ff0a7623d45a4892512d6148c51b8a410d7e28f2291cfa30e69004601780570022220413f82d51b56246c79f8e5f1bda3a54009c29f063900460bd801100ae00bc13f85ad178e0d3429180d120c23a54720818504321c2c2c785a901ae19c41f183e70bb60b546d5839100f200e426a84d71f4e22147d88d3f1692243c31a8a1a802305ec2d6867100ae00bc1a68fa704fe0bac7d982a3030629ec5e6846f1b1e17845d28013012a330468d80111c8242141b688030e4b25ac5a4914c8b5b015c017827f1136015c017817b0b5a1c9239ad0851005148e13f8bcd063a009c0118e950a451c9613f82d5183636ac28e82fa8b5b015c1a6827f1f66060c53d8725179a1c2c252849b01ae29fc2cf87e9001505ee02b802f0b5a05ec13f866f03ee1cd47c987330072035c18e910b1c6d05ee017879f0f52118401785ad0f3e19b43d48057001623fc1c8817a91ff23fc79182eb0cda09fc01c8cff08ee247c7d98f810e3e403c370830b15f1247e47f803901b21ea423b85a7098a3c8c35982eb0cda09fc48f8e5705461b4c8078781037e2ada48fc8ff0072036423b85a7098a33fc79186b30e3e41d43c0830b037e3a0247fc393011a2be244dc51f0f5d22162ae8a1a9047141454447358e6a07d47c945ad80ae00bc2d68ef9062916b602b802f10461ea4336866f106a16b4440c4b3145a28bc6dd8a26906b0d3441a9133001520d653d870b0e0232aa411c057005e09fc3cf8823106a404c2d686e700ae09fc7d982eb06420a9402d8a1b145a23fc3e58a2e906b00bc3cf817f0b59208e0fb800504fe0d347208281063a0344530906120e2441a3cfc0570f3e00ba3f4ccc90c591f4628e847917da4064850906b1d911e7e13f87af06ce3d02392ce37005203445e646f992d2122e3d8848a8c67165418d46318d3a34d22f5c27510990eb62d483a9075a0c843198b4f0fe516e61f68f10881b0fbc0fd43a58f6a290c4c683350b7a2e543cf87e48477138c11d4333850a0ae211dce0f0ed5036e30f8399101500be4da823b0bd63e9c01787df184e015c5178a271402277c50d8fa303da28ac2ae8e1b0e4a267434f8251066624f44b583a50ece399c6fd80db10061b9c5148cd706da07fc1428f9714f60d9c23891091ffd0cce128869f058a386c2ae850511ce224c5a489230a6a36dc205840d12da25bc4b88ad71226209c3b5876709c216e472c8e8706660dd413b86308b7320d4416893110221be413b8ba8881b10342ae8dfb01b61fec2dc8a510f3e35b419988808e4b28043e8896b1cce200c514836d050a0b7c6508f971d220d9c15d82b914f611c400590bb0e491f465008e1b0aba14145138b49229a359429a86b500f2103414282df0f8a0aec2bf836d1306200c163813f113638fc4b885bb1c1e209c1d647c9827618da1d2c96b127a243c31d8803074a1daa3e3c28517691c960cf8cfe8bd700bc11d805708d21b9c89c8fa11452289c50089df143628ac38a87bb0e4a27c4798899d0d3e2efc49e89230bd619ea392c71509c6228434e891e8bd7063414283950da2384c2e1cbc71b11149661087650e2a2682234c7ed205e1fba017c9b5047600bc5168a1b145e16f45138a0113be07b447d8b53174d00be516823b184e015c2c18a0113be286c7ce8a2b0a0a157419a831512a228a43f487cd183e257401788fe862b0c54234402f945628a43e68ed112be258456b892f122617bc0174469952211a401c85c3051a0364605446981ae43bc392402f9692289c3dd8fa108d2221c01785eb04ea1492392c0330c3e195c8ab46e98d6a340a32bc47906c9170e3a481f51b9e19b42c6c4790dc90c5630e8dcb08ee1d1c5538a7f1ff2169c60c842f062a1b82292c7bb0a6a35ec2dc4469945628a44a88c5708d23312285cc19085d08ee02b823b09b338a42e785d114ee2cbc3f741c5838a243a229c28d09b20fbc7608058887f0a1415d8ebf058108ee4da8a2d140208ec51787cb1f4e14144ef8a1b1f463e742ae8883180e260c4ae896111ce2d244898dd7229a14d431a83eb0d6215fc22943678cda39a219ec47903ee002a11dc057044b310c82282250c3e00e2112cc431fb2202a0a0c00d0c16181c1738ac704fa026c15c86431bc600e202ac9cb144e26d40a085cb0fe215c454c88a7001a182c16a917d1c2a01520a0ca01001a18240a0820d8fa21f5c52141419fbe00343048fa70c0e182c2f0820d044a28b4865896912b225ac5a489df04fa) (ReplayFast.packedGroup 6 0x145c60d816f035a08bc11a831f12720f1a0cfc7eb1d510546008806f05b62bf4048837f0e9e0a1469285171156226c7488039001611cc20f85a70b3e03440a885df093e128c25384d5122a176c13386b30f0d057604582e1044a349204fc25d033e075a037c09f0b1a05f40088523001a186c30b85e10df201bc7f98fdf128625340ae8a2f0f6e37320aec9e1133e261485182cb02b925367ef896912b2451c51649438af23862037c011013e148c00686170c3601bc37cc6b315a2151437c458d8a46027c722858d145d1cd62de8734923f448418e48818f0e1df4119826890872ffc3ff45238022247c009884280db01b400540138a2e09fc29182d51d2e0a9c74a8d8f0025210e5178843013e1364440483b8b7a20ea39ac73513bd25061458d8a907720ec47d48819102286a48fce45013d22ae16f889b218122064ef8a2d0f3b16f44c1873512ba239c4a689b48e6b23ec4da43498ad215ac4bd422785da1dda0adc9c913ba26044d98323044d027e04f80110a2e1cd40ad83490f3a09f416a8e9718e2095415381691ea11e762c689d5204a27a45128a41134e26344df879904a20c8c75590688b1b25146cb43498aea145c04582e10eee2204225855482b71cd40ad8011013e003430d86170bc216342bc85450692116e22d8ab68b1b1cd400c815b013e00342f0801111020d242bbc2d50d6e1f121a4c603069228dc4f48a251482269c4c689fb137e3554007813f0ad6019c69d894310ba0b1405243498aee0d244d987b50b1915de4d587b50aed0d263ce90850c063fcc1a487b721f625b44b88ad7104e22ac0428cad0f6a34ec4c748ab938634ec4c848819c32022c170825501691cd6008809f001a186c30b900d0af2151413086f995ba116e58c8af882b7004404f800d0c36145c0ad857521821c2c230845b04c116364e48db1143915de4e08db113c1116e2ba851701160b842aa845b04aa10540d2800a82b7027c008851702b6118435b826105c21dda0adc011013e003430d861705be056c2a290f508b70af415f87ab050e0a241cf8237047e1634005415b8022027c00686170a2e43040cf815b04c218a413e8add06ce402a1a4d0bd130a26dc04489cc82b7022c0ad8555046e08fc73b8e5b0dc9027e008834908b6027c2ba85768c072e6c519899f0d4627ca137c10300ed09062d38ed30b41027e1a4845b0bb600441428b150aee1cd429182410bc2185c7b6809f145d090614285171f92154c4e2841901223db401c81f1034a0c5c137824088b70d240088517222a116c2ba8a2f144e15e42ad85db1102180c2f086f88c07004428b9085144e1edc7d08b7913be286c515899d130627c4007813f0596138c69d8603127a0ffc42c8fd50ab11be64ef8a1b145628a44c189f1027e138c37c48818a2e306c16f889b1156430444048ab8a8e0f8c79b87c691030b7c44d851718360a142ba8559012200e4280846d07ce29dc0058171063a165463145018b3e13542e7850088b7210c1a485db0022145c1428c1b110222ac860839108b6153c48f8a2e926305d43f1491f8022185c00a85171836247c2348a8708aa1294727445b99b605bc160445988b20f7422d409f944e277c50d8a2b136a28a44ce898318ee1a7c4b5892f10b206346f3809e925f289c6048a28923f42142f089df128a23fe5bc8a1b145628a44f8899d1776259469d48ab8a2e306c1428fc907c6002c0b78171115610647b68a95062e09be109826e91571adc3df48818022145c60d834905be1f1434d889b21822204517489b850a0e447614881a10a3f241ff83e300163a441b68880910b410c3a84881944e28a43db87511796305a421c523002120d63f984a914ed1be631d8b1b18ed0d260088517069209fc3148367106a210a1a4c01106921f7c37c866d0cde210e0058fef01b224dc7b647e9842e062a224c1f7089229ac36f833308ee08fc3ab47d18432062a3cfc5170aa239dc2cf47358aea1c2e35a87be8df30d2400885170df23a9428b8a728df31f7c28b84790fa2142c73085a5218203440fa86e5047e3c7c35fc21b06d518ce0458b6086930d245164523850a35cc1708d250c2e3db21a4d13908d1089658c82bc840f15e428b8d73011639fc30b8e5b0aa905ee56b8bbe80af18cc83c401180222802017cda90fc900460bd8057044a289c50d8057050a00441bf82db057601e41038fa70aba28a451785ed005d081e103817a862b1acc577420780ae0044142837f1e421bf488482db05762b2456383670d62002c041858082f7004402b817b10860d041738207070a1f0473c83c103923d32103ca27002205ec1038a1b0aba0b9c02b827f06820a8c02d8fdf062a16f45d888e3159e0cee51781ed174d0c56008817b040e28b20bdc01100ae0c5419d83851016424c404861d1d3e05ea19dc315184e3e9c19d8fe7143628b47db85bd0fc2255c5678349145d0cee00880571d522dc453d821511550c5600880571aba0c540088d5d145a3e9c613805714360e8417b837f050a0b6c57e8f2100f211fc51785bd0aba1f2c2f68d6511e22d244ac890f12d603ac74487e50c6e2e9c592833f021608a419d43498bda43ea0bdc2db1d3900be73d8c76802328040088057044a00bc008817d02f63e9c16a8a1b0aba3edc2828fa1143628bc5168fb50b7a1be45d342b1944e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e411f823d03cd03f6079839101f908b67f68c8481fb03f40798037085a02e4008822d09ae19043df869b07ce3e842f080f3006600dc2d68011050a45f40a0911515360b040c6892f146e282c4fd89a70c722632116c0fd01e600dc21680b9002238ac11683e7006600dc715828522fa050488a8a9b058208d41178317063e0b5c3c143e783ea437c1f38b11227e0364222422d8f0a1df4116825907ce19d438786bf0936129418b8e570f561eb4145906487cf1bf465183fd01a23e3422241e7850a45f416081a59bda0c7a07ec0f3072210dc34d80f3006e10b405c80111c56441407e844d088a02e40088e2b1f6e44140798033006e3f7c142917d145a024c73782c1183608d40d2867107ce0c5c2cf83210b5228bc3f28fbb12b903f601980fd1f7a079c12c87830e3e3c7a21bc0f3017210dc00845958c8e1efa222ccd9122a002a21bc0331c560a148be8391220a024c1608235045e0c5c18f877f05af034435f40f38b5a03cc104c27f002245f48bd82d51c2a3a5c60d816905ad03ce00880b91c5616b4801844504121dbc3ba87730e261d641b68fdf1f4e0a148be833d145a00e4266873301e616a42e485cd1f7a2acc0a780930caa1ef415e8dab02ca05ac10e83211381082600880b90b5a400c0088e2b050a45f419e803909e216543c182690426008c10484368b2b13c4715833d22fa0a1436a867513861afc21bc14f063a194c2ca8593086e306c1f1842a8eb3004405c8e2b0b5a400c222910512aa1dcc3ac80fd1f7a162c142917d1836024c160816f0359255600880b90b5a400c4aa40fd81fa15f432649c3993e2a740048039085610da36ac6d5194525560088e2b220a0a148be833d128e00e404984f1058203f43c181ad0e3e05b2222c64b0172004471585ad088a28b47ef8fa7067a25541b6803909e23d1438984cd01e616a47f689c1929a28ba4aac33d050a441404982c1087e06b401c80d102da13c435f836b04261e1a222c445002125363e58e8a928f09a41048213062d1d6601a86190eb1250e3c2889b8c821efa37cc219031116b672280b88b1f3ef4237438183363efc2d041d3806600dc11c8e9f063e0c5c0e980d10eb903f632990c7029e168407e8c9283372a2c0f881e70b5905062a58e6e817300440cd8055817201540a089b4833700440cd86070c1613ac1c0458d81f60f22275cac706fe0b6c32183c7066608bc01c43818022066c30383810b1e3ef41428f6d07dd0e06008819b0c16181c2f08fa707021be427580391eda3edc7f38a2d21f616344b58f5512462702275c381033600443f887ed22fa29dc24d84ea8fd7394c51344eb9c9a2a6c2f086f9050a0044305860709d6169418682c121320634301892e87030a14008819b0c0e0d9c7b68381182a19bc7ff46f9946e27ec520869d07ed163687d896b12d2248c4ac86f889d7152c7b68e6e870300440cd8607050a306c6c483670b3216320cdcfa700220ac40cd83811f6e3f7c7f38a2f145a13ac2d485c9068a1f844ae895712462b3c455836d155a2702275c19b09d61adc56444eb8022066c27582f1225a2bf46f685a089d7061c2be88c70d6d0e060cd801105621fac51685a90b923ef41a2913311360e0c1c0803912861ea433784ea92870db47ef8fa720e2457c3738713145e1f2c5aa489b9f7a44cc63a858b09d51fae0cd8a8b1cc2002c1bf82db15923a4435b46f98fd640a232bcfbd040513ae005866d08f239842e483fd126a24548b4842c833700441588fdf145a195c7d389431f6e176c7f38a2f210a1be428e851f0016066c1b6889b0ffa0b544b48e1512b211144a68ff48337147c275859d0b26066a275c285063e07c40b5843f1d060cca0cdc51d0856147c3d49085050a168c068871120fe135c275802903d60c5c19082171fea3e944ae895f031a066c4918ad70c061d9485746f9928600441588a2f210a3f9c7db8fdf145a195c7d38c1b0df20db41c8889b0ffa0b544b489591fea1f8419085a912aa167c6ca86708df3306c4a1911500220ac45178fb7050a28b44a3800b02e205bc18f82c10df20cca4a3cfe71fbe00441f385a70b3e16a43f0895d1246251c4e0c6031f71251e16f82bb22fa37b24a1c28500220ac47ef8a2d1f4e0d9c49c87a90a3e002c0fb894306da3db423b90e70dca1b9c3898a2f0f961ff44a3896905aa256470a8c85088a253619082810d6d251e3e587fd12d225644da8a5d13bd250e28f800b002243bc63a80d10b3a439c35f8e8105aa066c70a86b7088924e614283671282002c06c91050b4e11dc7b648aba10a1ff244dd0850ffa25ac4b4892312b240a482d87eb99864172388c7ad21222bec37cc2e11bd916367b6858c8caf0044158833c8c3311a406b91050b1b43bc0054469806600d432b433d81ae00cc1428393087e0c7c1f791050632021c7de846f21ca002c19e816b21163a04012836a8563172c5d584691d520d4453b84a11532194c32690e90afa053a0a8cfe7056228aa008c01102a218640068619229d148e4a389ca82a301bc00881510aea2b1a16bc91b0f5e2f1c7a9415180de0b5c008887d02a2003430d861705b6148a16bc01102a20034037861b0c2e2b1c56485450d6e0b5c01c4523807211ce12f838718dd099e01280230e2108964a0800a82a301bc1bf8151050a0b6c0088d250666) (ReplayFast.packedGroup 6 0x66e882844d1946002c0688a7f15c103f626c8c19001a1a9434a869100161cec74f851d03f6035c8768cbb0635015e00680fd03ae015c88282071cfd015e00680fd03ae4414103819b0406015c1fe425788422952103c1b70019080e101800d01fa075c1fe42038336003407e81d70a1611320ebcaf1033d066e07e800d067a066c2168ea907f905b60f3816d068a12a426384c30d21066e07e8ea9151600340cd87ad0a3a080c0058709086e1aac22481a70d1e1d541198ae704720e0418b859d06820d141a1844103160bc40eb4203833603f47548a8b001a18641f38a7c833703f4545800d0b3e168406b82030072066c53a90ce8337066c754846f07be0d0c222831720ee1c2412b420381fa2a2c7308203068631d400540fd801a03f428b8207051a44142858ec9036e0de465782d887d30a2c7994379801a03f428b828d220a06dc76482070a16113416ccea51832002c7b883e90932177c706859b03f50a3600680fd040e145c2e78a7705b210942a885590aea30440db828c85b3173c73f866706f1081e28b8a8b036e306a07ec00d01fa1eac334866b001603648828a8b07de29ea07ec2d9006e00d400684eb0d56106c5b284c701fa081c88284ed00122a945bd8f0489db29fc7648a56840f081c07e44eb85b2003407e8057051a0ff67ef84ea851b003401b80350b9e29ec1fe858b0f5e0a2c1468a7522d210846ca850080af32bc02b850a81fb0b6427680fd1fbe003416c842d09d513b601b80350a3a36542cf40fd801a0b645458a75001613b426485a30b5a0d3414080fc8b5b13fc35686890b5913fe0d481e689db2a2c005800d154a13b41a680fc89db0b64545800d14ea002c2768aa509fe1a1c26685a30b5b1fc41a783111d0913fe16c8a8b001a002c34c816d14ee11b426a84a10fd90f5e0d48baf18ce0ae426683d689db00345458bad001511464ef8fa311fd10b654587431cc2450216cc00d05b244140db82d9085a142c7ef845109d728bc4518a2c88a30034226c61914b200e2216c2d9220a003421684370d561f04224841714ea002c3d781a70eaa2b9c1c0819b01a20c5c14d875c88931a54348823d0ea910de21b842707be14742cf443789fe0b642168709220a420421b44458d5a068434a4437801a29d400583f90f5e0f8c3aa838103362b9c068859d062e12a471d442da20a003430c8e6100160f9e66c874500710b6600682d90cce0cf42e78379916e06da19ec00d151606da16cc207067a0034545837907ce1aac16c87ad0a3a002c0d3875503362b9c18b834f1c82062a0d3c693034e05ac87b803887cf00341bc8a8b067a13fc63187ad0a3a109c1fc800b07c61d541c0819b15ce167441a8e410fa10f8e34c90a702d643da1dfc1a9175e319c15c875505c236f21dcca2921fe28ba02bc5cf14ee29ec2e88a6103de015a19ec33d00190b663d7859f0b420b6453a437986f21eb47cb870108e21fcc87e85a286f31ebc7398a970e061fca19ec2df197d0b661ef80d705af1a5474f8690844b13342648690840f0cf453d41e78d26134434a400d8022004c304800d072a2b6203ac96912b2422202ac0270b92080a009c01100aa15cc563801100aa181400685170ae63b8c0f3807504fe1ebc1f182071606004a103c0110c0a003413f85171dc615cc3cf8e770b9217347de85a71c6e0364824906083cf181428b8ee3187a39dc2d385731cfe081c72d90c709e2195203ac01100aa181400682b10a2e15cc2a98ee300ea106420a81e70bb64454005828b0f5e05c40b78f9100720e441458a95062e0c7c109907c83cf145c49c407580220154302800d056240544da85730f3e16a403a8fb71fce081c0f3836d145a1f844ab8acf044a28bc4c1901f058e2b32112c225145d079e02a80110c0a003415885171dc640542b9879f00ea0a1473b85a701b23ef416c82d71cfe0b7c74883e3001501d600880550c0a003428b82b112710156008805503ce00446ea807483cf004403a857b160e079a1b3c65b0d9508b634f8bbe83cf079c008904700e90896455896912b211446119063180e41ea0f3c1e706da004403a857b1f4e0e4c1c8870b07720de480a80390c0e08b41128a2e845b0e4c1c88039050a0db41b3893908ee08b43d4851f14fe0ab487381f70fa205ca1dcd17d002108967f39085044a28b2116c93908ee1ea453f8aa708921c4c3738a2d145e08963e587fd12d2256411641e7802201d40f3803322fa0de411283b90b86024a1dcc225002215ec3858285184e0b0411a82d785ae0c5a112c033006e0a140fa8367063e0364388822486f315ec2e587f106a229dc279837885af0c840a841e78af61c2c142917d05ae079c01c860709da4414049843f0582034486381ad02da0dac327816f067b162c60d42d7a0060ac20f3c60b067905367de847d077d03ce1468b3680eb004402a801101e601d413f834105ce0a8c1bf834114be0f0c0a68d8e80eb03cc1bf8074817313c4303878504ca0ee47de865280eb02e40088e2b01e6079c01b803300ea0b5a04cc09913e10efe0f8831115010b5e16d84eb15fa4414049420984ca3ef432983bf0f81079e05c801101e601fc14282db22fa2bf415c8ded1d7901fe359807f0d9e005a079c5ad041203ca07ec27f17d60c5c06880d91d2a418204cc099144d03ce079801101fa)) (q (ReplayFast.packedGroup 6 0x28ba03ac00d00ae016434286ad0cce19a43d580550c0e06dc06c8039123e036401c8f0100ea0e440d380f307de053203ac5cb14ee2a647264059801a015c33586690f561ea402a81eb00ea133c00580390c5a03642a78543123e01643e2829d0202057403b41ef877223fc4ef4075801a015c333866b0cd21eac02a8075006e134c005869701b203f40e541eb801a015c333866b0cd2015430286071bea109c03ac0751632081c34b407580ea00e434b800b046a03ca03ad103047203cc0054057801a01d402b81d38d4a2b220cec03303a505b65c3803881a31f2c5f487fa80eb015400680570d4a066c03a8b87007204b40958c6680eb003402a80570d4a066c26c8a7f21da01d4397819d19a203440b6860b03d505b6146816d007101d6006805500ae3224352819b051a07bc005803900ea03ca0f7c6a50336001c01c81ef0e7602e44a1419b899e134c348416b894a0c3a02bc05700aa003460d87ad0a3a145c2cc819b03e200cc096831f21de05ac3aa887e83e300e40f8831f051a08fc35581fb884e334a0f7c62d1ee20b5a0f5c12d03d6002c23c8d8119760a1418c41eb825604b422941d79fda1f920e9ca750397103418f416d8e8a07d437280f31b0902e6119822f0d2501d611a82390d25015e02a800d21e6306c0d48a7e80ab003402b82b100aa1ea4334866b0cce01d4352816d017207fc00540b980161ce405c910482db1a943e086670cd619a43d4816d0d4a0ac401b800b0e7213c48828f45055a0abc3e3407580ae003402a866b0cd201d4158800b06fe441203ac00d00aa199c3d4807502db07fc0db407580ae0ac400680550cce19ac33487a903a6002c06c91050b4e0db426684c902da1a6c35686851e0201d20b6c69701fb0ab43e0405580ae003402a80fd0d4a1ce427882250f0a1df410a8fbd0ca619342d1857d0412431a07ec00d00ae01540e582b10336002407e81d702da0da4384837f03de080c1a281ea83df162c7de416d8516002400681e70f821efc0b2816b0af60fe4384816d07620edc10e831d1f7a0344101802882db079c0b282251d9e3ef40b641d781fa066c1458009001a015c02a81cb0562075c1b4870903de07ec1018e3706260b542d182a105460604522420388da2d0a0fdc00d00ae01540cd80fd03de075c356869b0a2e072c15883130b4603440fd836d00eb3f7c1dc8a01145a3f9c7db8075148227a44df8d9d134d01d63dc80750ff907ee0d4828b000a0ccc1eb84c3199507ae1458317063207ac068859d168600a20f7c28b1f7a164c0f5831d042e06a47d241d78336003427f805483a7109477141cb85e211dc3a1916514fe3ef42cf405580ae003402a86a50396074c0048b870072035c12085170f7e15ec2138bac83a7015c00680550d4a072c53f81ff0016163c0eb81ef06ca0f7c0e941ef8d4a09642ca8b7683a7074c00680550d4a0b5c06b828507260c620e9c00d00aa1a9453f8057039607fc0eb800b0b1e084c38f85950f0d072e352872f04a6067432b858f0a2e074a0cec1ef0dfe1b7a02ac057001a01540cd800901fa145c0ce8af103f61aac213820300723f9473c87e90395080e1458009000a00cc1c1875507c507ee22481d38f7e15ec21341cb851605940b381cb0d31067607e851703360024006819d0d56109c02a81d31fca00cc3aa8bae83a703f428b819b001200340ce86ab084e0154145800502ca1a6410383be833b066c1458055001a06740e98fe50066035c3aa831d02d61a4a0e9c28b02ca059c34981cb840e0c5a0cec0fd001a015c28b819b0012015422484270af61f1400282b1033a38dc1a5829b1c5e17242798fe51dd630ac22e419d801211242138005033a1fa47f280330eaa387a0cec28b033a3bcc3aa823319aa081c0e581d281fb0cf40cd4055801a015c02a82b11eda18641f3405594fe003402b82b100aa195c07e81fb151644cc01c871f14b107ee005847900721d1449a40fd88d229ca02bc00d00ae136407e87a90cd6199c0db80d9151607fc2d38c19006e11b40fd41ff81b20b6454540fd801a015c35280fd09fe080a0d3c0251971015e0068203006e069c3d486690cd6199c00580d91516169c24c8057183207ee2ef81fb020a395a02bc203034e1ea4006866b0cd2002c06c85a70992133454584990b52199c3d5803700ae29ec53b81ff1cae327c1058c831ec60c6c1b68697056e0ab402c82a10f8a016c2ad8a2f22e233ec613852b04962b4c48688e3159e277c60b912f1471069e101800d01fa069c1a1851707fa0bc623b82f0868703f419ec28b1e660032178c743154d069e07e828b0f5e069c754859305e1069e02b80fd001a0a2c3d781a718e2080c0d481e706371ab435583b9145e33ec2284313899a13245d742f18516173c53d8a7703d60c7207ec057040629fc07e87af0626002a16cd153116d0a3616b8b1915521a4a103c23f0ea9080e7b68056834f0a2c781859103ee1fcc537831c833703f453e8c1a81fb147c889405780ae1364882800d0d4a06dc07e873903ce1a442108e1c81fb00343528ac909b2003435280fd05162e1c0d380390e5e035c1f78319063e05ac0cd8025020a30b20cdce8106d503f626c9105001a1a940cd800b0a3a075c07e83df06ca169c39d80d10d26177c11784a7093e1e020ebc59f0b42035c16b83df0015) (ReplayFast.packedGroup 6 0x58c426800310321c8441881df1081189e3dc901d0a690a6650d8a2d19d20a62148c2910c99187e6ed8ac11bc1187640a8d63079614b2169c39b073a0b4c01c46199ac21b92304c5af0f421e343cd895911b6308c36085848bbf1eec6f442298ff608a43ff45db89c616bc53845d58072184c75b45d18a0e17dc68a45cd8bee3b322e4c7f10baa34e21e7c28f184e142c433888f13be0d36191886c82cf0b54151404b809603640b3404b869a1fbc3f884a704fe00142e48d3900520f3c0258eb28b93008c0818dfc82cf0d343f787f1094e09fc700820f00520e0408181671bf9112e40187931001089e09f856f0c79071e113857902022f4404581c70896155a274c5e71b310dc61ae87ee86d7003c08b42778f4609d413b88191a5220f4395867a83671f646e1411b82360d3a099c5ab0a0e2b6a08dca7909d101763ee80c502660dc42fc807d06d6046a023c2730a1a031c03d805d0366011c44b45c38f7237842fb8d188b6314343ea85f7180516b616d84f987160afa272c57b0d62139209dc6db09f23d1205fc54f02560b5a05ecb35085a027663284528103350c4f884e308da3bd45148383133a2f644c185ab06921d6c5bc80811192243449d843d043a18f4237834b07e217a42f2813b105d02066a189f108da3bd45148383133a2f644c183490eb62de4339853311b602042f088071646458478940818fb2003c27185ab0a0e34cc2c2802b121e2444231846510b2232c56b8da11182231442a846f102e04ec05f8065017a020404e446f8dda1db2236c5ab0a0e2f646a1834907061d6c5bc86730a6627c45178983133a138c3ea85e7001e34cc487890d1222242c47388cb11b62b5c567843d087616141f883ed096a104446088d308d634b45dd86ed0f12205c032852a875f09f41738e8115ca06a4024410185da09f45f08d25023e04020f7c6ad04fa3d6c7b281ee8757193432a829181fe053a100c57b040103be4ac8ad30f9e141c6b787e10a4e0814077848f105a206c010884b117a24cc1d5846d00d60a441d7846f11b911b600083f287572b4c2838527091e1f3c46d83ed0dee0ebc0358041007e237436083aa875f2b4c293848f1ada11b4408413d827a03941d745a39a4225ba2cec38d1d7238922cdc2510d3a138c007813f0c7a243c488887711962b5c5e1843b0cee18c22ccce55168113e627c802704d11656517830f141d164e52185e7142d0a664ef89830532413a2c8caf90b1f0594024458b8f52147453f81a91a19012648d8049034d0bee13e82d5174a31647408af903520bec0038a9a8aa716043df45438d4a192a285cd5b061e114227ec4271e9600dc27e45019a7a28b227fc07302061fd227ec7391e8913ce4be89ff17a6276205cc0b916ed13b630885730aa50cfe3e58c230fca1214072833e89d718dc50d44e98fe21c0c62f44d9811602d2264c5b10f91129650785ab143512564a78a170b56288a243c34913de15b44c04479936a283c50d85070b56220a225c44b00310d3e3f787ed069e317a237c6610ded11b613a86f70cc62372234c66708bb1ab40f7444d8b563e0a209c12b08b1103e40e88c50a0a34fc29a88530002103a1fac3f50072104c2264415882a104c22cc627061e18b2229c4a70bb1111622884450a551146283850513f911362748456889337645004445929e16ac50b4441848a0dbc6dc4437898e134c32a442d86ae1fba206c7ef0fda0ff62e9857087f30cd41288c9907510fbe16383350b6a23aa1f3ca691df90f8e4ef83df91c226721ebc6ff12921dfa1e9c6f316dd0efe82a89a885df050c17743b18ab60f4c68d43838d5a2eca1c0d05f20c10c6e1ef8426861f0c6c405839d001a0c6c590830e86f3222429d402f80ce00ba1b5c89f204d0da64468f5d1c610d965478c44853709f414d434b8e36342a14dc08705350936376824d0ecd0d1609f897a86870fc4417433d892a3dfa18dc61d0c3e0c3e01c820b00190bc616a827d1e91068635781a084b31fc412c87ec85b328744f7849713fd035600380d500710b4e0d18f1a856328ac50d8983133a3fac48289de853b1234243863483a31abc0e8429b85a60aea131c0190165076613181d904321e0212ccc6511ed035606a8240846b19a412b80388343068434b422f8d5a1efa112c6690f5d087650d89f11a66260a10bc6ad0f81082e1cd8f2a84130a1c79942038d0a0af20ffc2c512e500be3d9802e83e30e2c16d8cee83df068c16f8eaf18d505ae3568e42816300340b580b083d73f7c77c8c26834f3d4c48d40db8e8a1b9206cc05501b603620a9c2ed1231036602a80d90c3a003401c814d8e9a3102080d12302a50366006805501b203ce590803881b30e5c7764059893e13f202bcb2115210156006805500ae19a4335866700b2035c096819c80b3003402c86a5159203cc02c84d9001a1a9402b86670cd619a43d5805501b2185c0db803907223df206cc62d174a002c26784c509a6036467f8697039630640d1826917e61c7c3c040f3801a016435280570cd2015430286071bea400c213873b015b06ac34b40758f5210742ba84590aaa1f14056801480b3003402b86670cd619a43d5805906fe0b6c871800b01b2072a02cc00d00ae015402c8685036e01d430b8fe31de101d602c807519f6003435580570d5a199c02a85e103de))) (q (q (ReplayFast.packedGroup 6 0x25b44b789710b7616fc5a4889f15ae244c4138db50c7604dc70780cb064a0e9c41787230759032e3c887890f160c1c18286c70196218c432881903ba206a04acc271fbe012c0408d4502fa1e2c0268a010f1e157c00e84310f12160c2fb85b11bb6289c4b5896912de25c45a488db125a244c6da8095143612945584095904e309c7ef804b1a8a277c0be875b070626745bc8feb012a0c841d482cb018345f44c140959fbe309c02589cb02fa1d6c3c787890f161724514824b06fa077c63f86e70fea16a42c38b91018a030467a882f031e08aa040c04d1402157c6138fdf02fa1d6c3c582e706ae020450785f70b62289c1718b0f012a15f46e3824b0b8601e413e83af156e0a841c381a91e9a19d41e486490fe902564ce8fdf184e0d5c1d0817d0f1628043c7855f003a10c43c48a1b0b02025417281091a7228a2040c3570fee004c5b88bab1aba0b8c3738a1b14521f444ce404d8862309c7ef804b02fa1d6c04081e305ce23cc1ab887d1436044c2368a0f16e22dcc3f8804d14f5078e2998c2703c62e0c58a41e382fa020451789df184e3f7c02589cb0f1218bc271856903c6283c28b85390b5216ec2df84fb1b3225bc489863b027e071c4c144fb9fbe05f44ef8c27009635144e5875b0f221e243c585e10be217cc27d85a11c1e1ff405d896912da227c56b830718ba1da229cc789184e3f7c02589cb010228bc4ef817d09c615a40f18a0f0eb610c40898d450f1613ec3fe896d12de2b5c4898801044e267412e898289f73be412544038b4636620f1c4e90bce16ac2d141138c5e00345078631094a14e2040cc271fbe012c4e5817d0f221e243c5830f141e2f644c184fb13be1ed45148081144e1c5434e87a1143612942718227121e24344888923113e24b456b811317be0df40ef8765031a100c3738e810fde0db41908307060a078c67a4081861e283c3d0808114351ed675c8ebb186113ee0be875b0b3a11da1a5c4fb1ccd042627186a30abe399c4b5896d12de2d2456b89131a7e0d2c31d8d9102111e7e2f1889c8f1b15cc3e144ff8f1e1e243c585ab0bce37344458584853f0a7c27f4345868a275a0bec17d145514a61738f3482fb309c0be86b10c9505f66138fdf02fa20742528a1b009627c42b4879f189614a461a8579145e18c44c1878d157e0b9c1ab87ef0b1b0d5c59787070ef216344a9478d8f121e2c4ef8d45108514a67ef8c27189626743cf881d143627c42b4817d094a012c4e58a0f0f6a1e3c3c687890f1628042c08ce9012a0bb45ad8b990d36289c8a58e53081223c447a8ad311b62494015858510d619f406280c7096e064c41c8d29108e0f340358528906b30d4517481d9fbe3bdc61346cb8fda347c3f741df8f1a1e2c37681df0d95200e1be87890f1a19e43c7878b0b0e16145c880c5018e12d423386cb0dda04920ecc61303b120063518d3a8fa3399c4b28d2c88ef0c3c7ef8c27017a45fc1738357166a11dc21647cb901620248b387c989a611623e3d04b0c951e8664e860f8ae6183c1ce87c3100e0abc55485568f3f2c5461340fb81f61be61e183c9046209aa1bcc10305ce12cc4a9425d8d5a34420ecc615007107562678c6c83a30de43d3408f83461aa4635849102523abc55181b70cd61a5c047808303a23d2c00b81d9031207520e8c1a30d521a5c78e803904ba027c0e884470df21e020e3c27d05c234945e88b33038d1e6e4a687938b6a283a3c2c7a90dbe133437147738f52146428b876d8dbe1b9424d847a84ff09fc16a82a105463a546c7831c8ec3121c61e8f9e8ebb0e44678475985aa385402582a705f6311a3aac035006e0e7a3a2cd1d18d11cae52484908a73289c2c189cb145e33cc4a28a2b163a27c21fec8a707fa1722273c04d06e10fde2be82eb0ab609f427385391cbe07041fb45398d5a14cc2738fa704fa0034359804b05d6156c57c82bd06da07047d985710ba6229c7f98a2f210a14e4392880487ef14cc356800d08a21acc34d804b05d640b47408ab703060db403c8c5f114e3fcc1fb8a2f0a7317dc50743f78a663e9c1fb8539210a2b0a273c6b305d6194c309861509ce00e2329c40d0afa2da4403880b22c21d1c2638c650ec2194c38f84778ba611da388c90f121a239c4ac85011d4e35ba387ca2b12de244c5e789f08e131c7470545ef8bde18d406484ad11ad1b0e4d7888312f9129e72280d90bae1c2446f86c3094e012c23cc98308f2277a384ca1b1e621c2435682170f7e0bd42c047098d8616a44f88a011456227451346ff9a622b4c48688831ba51bf614585211e651bde63287ee8dab2c8c36a46db96462a4436ac80b1e5630ea361c5e1229e1b0a367c9bb12ea26cc4d589ad044f138c11346c381b218c2253c0d90bae0d1c64184a706fe2ab20afc56102be34fa16ccb4911ce346c22282d88d832cac69e46af84fa0b546d58033025206b4740467b8f62141c2b68d3d0a4e39c4032805f1ae919de28e8ae0817f155405f85508ceb08640c24657931a25fc2e1897c8c9f1eb470846198cce1d0430c86c28c8327bc2f389fa8c6328bc6978a1a8c5b3dc434c859f163107260e483c88b3f04b4617447798ca013438642e38d5a0b8c3e0442f8afa2c5a0b1c93708ee185c28b859f01f21d0c3338caf120e3c9c530842e8063199c01840e78f361234183830501ce) (ReplayFast.packedGroup 6 0x1a9434d8e2b0ec20df4500914f072a178440487130fd5098e10982630662084c61a835901ce02e435886a5053645f468d837d144e0ea437d81cd191e0de21d4c0e7074f1fbc62d86ca86f30de4500437d81ce02e435286591f4239d437d87310dba126436543799e12004c513840906f21c4c40385e11b662f121bcc69b1ca617841b2c36510150d860318a2685370a6c10943318a1202e214dcf85167e0bb48bf8c3501ce02e4359827d1e12162413486cb093e1e0c39e834b22c20a6a131d14f05c20a141ca82bb025629b2109c0b90d6227c4109804b06b2039c05c86a513be283c5138a2f1a8a1f54131917d1aae286c5a68a0084c72c5402589cb01ce283c05c86b3133a1ac4352869b200a260c00782631dee1602131c533133a260c1658a270f6e0b5458a827d1d2e2e0c0ba83308427004c1ac80e701721ac435282631aae28bc4da89df141e289c109900513061f543db8e2b00ce272c1398361111e225c43388251f4214ac2d48e7484c7039c5078a2f01721a947d3801306b2039c35886b30d361f541318e2b1c52346c67085a9136a26744ef8a271402452c50d840911e223d45a68b4b1c36208c5698891119a0dd41bb80611f0612242dc8a5084c702e435283590d6628042fb836722fa098a1b3ca270abe1c844788891136a272c4ef836184e60d321acc0e701a90cc6274813f1d450c162838a108557141c4f6429f804e008c2ec835882e3274413e858d053e314a073c0b90d4a003206ac507141d02e60b88e29167e39143df80b90aea37dc06a87f704c503567228171167e035459787f106b61efc05c857f0aea38a438386fb145e0c3c78481cd04d20aac7d0832481731efc3e080b905c220d42c08a2f11f20c147848c4481731efc06a8b2f02e21fc41ad8b3f1c521fdc05c8573167902e60b88b3f1c8a1fdc3df8e29017215f413140b986c21f0416181710fe20c8459f80d50df61fdc00987bf0ab62cbc1ad8e29145202e422889b5141e272c500802d123a27c44ef8cfb04e6011c1a6851511d6223c1f6882911de039c88f40b98f7e16040b880d51c521bec198800d0172400c44d823116ed0d8606a8b2f02e21fc41ad8e291a8905064c88273131d02e667b80d5165e05c43f880f71c521c1437d83310c160034801889b0c0e050405c85a50cd211f2183cb2514010c167bc82e583b2202a0b8c0d50e0e05c43b882e510121f041db82311c8a09a20b8c7c105be05c2174c809025a201a0b8c64b01aa1bec3838b8502e20b9461a82e9060a3bec183834b8072116439f8806860f1c1c3fb86fb1f422cbc07f80f914f61c7c1838b27039a0c9651389b5139628043dd8273079d0c1e1c783c4860b0b9461a87bf0f82035438386fb170a0b842c042e999662a3a172c0d50df6192c3838a7b170a2b2467b821285c7220c4c242138c6211e20b8c0d50df61c1c38f8b2f01f21f040b88cf71592192c3df8b850426160413182ab9e121cdc6078b6b007204b4404408d811a002a131ccfb1b2d084e38386fb170a30d41304171850a0c641c9831d17e60ab455181710d2507f62998b82839b3cec4e787dd142504161318580805b00b450740d581aa1fb43f781050f821efc0fe802915be084c3c38647039a110c365830f00de1a5415587af175a29fa06ac7ed0fde04143d487bf03fa00a42b88adf04261e1c3bf8cb10c8e073472884430d960c3c037825315461cec0db8d8301a907f63e08105004e07f42e9849f077622042538c4b06c107ae4d98bd3135502fe2ba86ab083a296c26980be83c73c2c01280ff1dcd077e019847283bb09f41c582b903ba07647af81ad02ca3a5a0eec38b165a09f4406818f192e191487c86751cbd0076784801c832b1f24404418f84be3e1a00ecb691ab200720bec2e9097904de5588113927e2002065c3570fe901362568dc080273f7c613811307fa309c7ef804d026e0034252817d002627c408988a70966032c19087ef1a721c0c081849c826f004c4f880e1184d044e00989f1184e411c00989f1184e038450d817d0eb6044c1dc8c271fbe012c4e58a290f1201344ef8a2f121225a449681df11b625ac49189711a8a1e3c3c58a27001a283c31884a506fa13fc4358b910b0e20b4233846510060d9c0628cf510721d8c0ca822a8227013400989f1184e3f7c0be875b061e12cc04a9047094a0384065832102131fc422987ee81c31aac32540cb93be286c3ad8f3f13060ac42b5813f116a2c54489857519d218da04ac35f0ded013600989f1184e3f7c0be875b010211dc0268a2e81030d5c070842d1a721c0c1bc404d984e004c4f88529144e05f45148abf161e1a6c2bd8575143628041a58079153d004e0268a010abe10c4613817d0eb61e3c3c4878b002628bc1878a0f0102286c67484a509c6227431a8a27121e243448883831692236c56b899d16f214d42c283ff08be02544ef8c2110021b9c38986bd179228a204acfdf184e012c0be875b08ee10b438186188103004c5178c271fbe0134500843102fa1d6c16a87c30f820fdc35b820b03b2194a00ec6130071004e2188c271fbe012c0be875b0f121fdc0408095141e004c00e836303d610341c185e114521b9c5bc8feb18fd00767ef8095184e012c0408d4513be05f43c5804d14021e3c2af801d13961e2450d8fa309c62c94201896b12d2)) (q (ReplayFast.packedGroup 6 0x1f0c5ae82f304b1020e0418025023207ec170801d001a0c3c02a87a90f5a147428f800b03520af415c808704060c4c3aa90f316e60aca101c427040e429a041c025001a020c3d7827d0405020e17087ab036e020c15e86850f81080e00e87af061e01543f8825915be0d6c54c8c1283f70b84006830f00aa145c43e857904ba022c52581c70eee006405a86831b1104666a4800c804b0074006830f004a046402a82590706147c3f687f1043630dc84782a68233009428f801d001a0c3c02a8b7118ca1fc456f8a990b4a304c76587af00e70b6c1018ac8804b0074006830f00aa0d0c0db802516e22bc463287f1166a304c3f48c710f5e147400580730d56280451787b91b2e1ebc28e8c710232400c3038cd503f501ce5648025803a0c3c02a825906860074006830f00aa00940398c1306c60df41124025804a3194880436386860034187805518260d8c112c00b0a3a08921b1c00d06860c3c02a8c130cd631c487283a506c6181c305845a874b00341878055182619ac638875886fb0bac52343438fda007424d870d04361fc2130c05504c10cde211896685eb0c3c5174247848e0c3c8288a2885230bd410b405780ae202a123c291048e284a148c7d9145101461428395229e202426991670ea63c3c11c8309063e0d4402880dc848f1f6450741998112293c3d682e1033218cc00c41998af2146c17084d8811306640448a1a843b091c1a1843c811302245178517141e140c0f589b5033216ac2f381e315a6243410e8a2a846f253c0fcc6c1180d07ae0cc8089149e055c28b8503003a3bfc24a81f903d608dc4ee8981141a288c6038067090e1b0211bc157003a07ac24a8291046e279c4c5859311050a464c689e9074a2cac6984237803a055c0f5849503c6239c4ae873483d7125477f8013135625d44d889b3135a26fc4de856b0bce07ac487890d11ce256433d83370fc907e65638541062a06640448013145e2b2416d8afd0d4a2a4a0f1cd31130506662b98ac715d6078c30686110072152c52787ad03f206645da41f983c61834308854b0bc2022400985170a3614640ff81f9003a1a945178afb1eda0c1451387b7130628b44e583ab1db507e635b81e30c1a18442a585490a36146452790a71ad2319a0f1c573011208dc57581e306fa3db421281f883c71a94527857318ce15340488baf03c610dc263829086fb1a942b9875503c6047c78543798f5a1ea422e4139827216dc40f885686371bd419b88ac83ff0c6c4bc81ff12e90c6e18d82c9058e264a18dc9ab0596263a11bc5730a321f0c16f82370aae02441bc81e3003a02242b987c305be146411b855701220de40f18a2f00720b0c0098517149e1eb43d4837d0046062c66a8e4906360c1451387b71306272c51683ab1f6a435a1bec14f0ca2195427a85dc83c73c2c0f1814e86f315cc3df837d06f219321d5c5b51f1e26c450c89c70f6e03b21bec5730f7e0eac0a7837c875703fc1bec65506f313c435b430592f2275c2b68330846f10a4261803507550226182860f0a2e08dc1828089003a0e54131c7b504c50d9611688330a490a6e65e8d1312e507e67f48556813b027412c4089860a312428b84950a0608dc14d830506da004c1ca87b506fa07341b288e706ce07e41bc8c0712be286c56b89cb0112331a1b2c90f12ba0d941d4c94b21a50df624a89b10d9e26f41df8be31add0de64c58d3114450d9e4ee8d3112f10d9651f89e71316288c11389f883f307e450f43598f9e176a198c97913563dcc4ed431b949e07cc3b943058a36146440586230c42152c57d429b85361b5214fcabb084a2eba14dcb231575098e12c809d074d096e2b98ac6846f2b1c29f8b68843f27844c28a111466287418289f303be16ac472822684272b5c42241f9930e284c65a89b883bf26145088a1d1ef626da0cfc9e90f7227620b8c667046e352c18d80da81cf199c6f78741183a04b422c8ccf099e2eba05cc4090cca1c8200ec21305b602e40fc87ef0fda371405c821305b607e43f68ac701ce1a94359819f1aae077c3658a99093e007467785450122151c01c8e0309aa1dd41e3401d81720d640cf8d57003a1acc10982db0d4a09540b88a2f01ce07e4641894506da0e2413187131e463e843188ce3002620146b8896883f31c143bc8adf1615067e0738213053e0b6c563801d01721ac467086250b02096c14d80ab010e063c01c819f04c61c143bc8adf0791067e10982db031e02e4352801d158e156c00980e70d621acc0cf83c3078e2b7c3bd8779153207e426a8fa1039a28bc2158009035a087c7fb429b84b6084c16d80e701721a94359829b0fda1b2c131849f210e33ba14dc213158e02e43588581165e052405c877904260b6c35886b300322c2461483c884c7084c07387ef0fda1b2c1d98c3284b7084c56380b90d621604073801d19c21a947d3855b05b6004c1ac86b300321c4c3b78775085a320c3f787ed0b520a6c13187331f420734517833119de0db41da8805161225ac02d825a8663156c009807901560f1c1b68edf100a39ec888429b847e08f40c780ab057d098e01c8087071233ba00ec21301721a943598c35181a2da46bc801d03e21cf4209421384263c241b282131e120a6c1318331186a0d6405c86b10d4a17840ec8581162a0d9c500429b84c60cc41098c350172) (ReplayFast.packedGroup 6 0x289c7d0862f12a20b6c6f889f1200a05845178fb50ba228045c188f3156a26d4008899d00ce2c4c007852b139623b457e885d1a45058616d898312a21b9c0b081a7062a1e344da8043139505861c5827d165a0b3c13282b91cbe077427a81bf03821e1a054c9510a860106170804112a20ef42154041944e3e8451486ef0de21f342ad857d0af215fc50d8f9d1402004c00689f105ea1eec2828409141e0e24054882311e223d40208ad311b624946eb858503121af40b08680885710ac34d8c81013110ae0068a0f0b6a03545138fa114521f343e1855b0afa15e42bf8ce9071228044f888f11a6e236c35e858488530c3c006854301b201547eb42f58bda0bd4674418795d6061c4c184291be627c2214c9510a8626d40338a010fbe10c403f8011133a003c02189cb000e03645178cfb005a057c03c83c185b62bf2021c99d0fbe004450085050ac228a437786f10f9a2c4c1968273141e36bc475830f111e224c2e28a2f19f6205c57f848100850a9e55183372015097e551803904be1dfa0c2c423084a02440b6900a82d3108c481411594520406378882e80d3180408a401180d206140b482c300223f9a054cd1b08a2004c3d388890711004643e8b99158e45f400883c10a42040405482a6820309f408087ae878309f45b6901080d30b0c7f38b99145a05a40c28fe7133a26d478b89f110fa3c9404c800d141e11442da8a010abe229403488e311de0e26674914c80d334f42938d6d1ce201a41f68a29140233a437888311032198c513819101710616516816905863f9c4ce8a2913be1f3416289b517322e4c7d08a2713e2003450780d50b6a1f0c5ec917f0ab6280467487bb0e42060624588f082d326744c182cb13be260c4ce82c9136a0b0c7f38181133a260c7f382c905862e644da83c107122e6456381811d2e09f40c28e7d02d22adc04985410f5d06065cc827d004e3f1c0c0840d809236aa1e0ce811cfa3a5a132c22307860f040a582650051048e35384ef0ef9001e39b8e8e800b001c0918004800f42fc0918006880717f41bb87fe87f30cd46b743d380ce08da055c1ef0155039e77a80e683f7199c0fd43cf85aa09f40d482b9156e0f160948092877f1a8c61043bb81ba11a21dbc72700f9022e2bc808a876b16ac3cf420f841e080a1d2c7bb18ee25ac5a489230a7a2d5c47e41178b5e178c5fd8c6880fb159c204850d0f762324478853b157a01f408b41cd874a07321d9c1a901190eb639183750ff90eae2f98e5c81df2b4c0778d3c874b0c3c7f943978026238c29542a58a0e003c2b7895d12c2239c42c8877122634f4293813500b6017c1f682a51a52399210ec56d043909de3cc827682a31f7c0a8408b8286022a028c30f00a104e6032813885b3004c16c43878fb6213a1a6c3a1069905763d9815c81731eec05c43818cb617321b4c7b106d10df64818a6686c70b141fc415ba21e056a1afc01315a90d760098ddc86b71edc384421b8a32086a1a1c7b919290cf628b858a86271ec41e9419d81a6067217dc7b91c15095e28e825680df0c3c03742b5949e2712159c2850eb903767ba8902819f3574012400b819e002a027c04f0015014e029800a807700ec0054007800e0372002c00501b9024e002809285130b2c2cd42838b6a2662130c98912f225cc689897684bb16ac15a42558b6614aa081c103131909062b385b0846b1fec8659036820725ec4c0810314c508964b0891309d5086e66f855084332e845df89d6841f3aec1ce85d4841b080c1cc83970ba9080e40588090e920762081c9810bce25fa05ac3c9016a0f0a059c103016507ee6c48d8d001507ce2de8d30836f083458289d281b700e40f980da82df14cc31785e3036e3eb2080c7ab057a05bc6d540b584623d32045c08b05c2006412a8101016906de1878a14834f3a741ca880b101218543098e9e8313161c2c280e3079a29920c1c35f12a50576598829282870b8404581430f5a2d7c527414385c215e46958a4b084a050c09681830f5605720a1c74f0285060e2bc8a4b084a34ac096815d15520a1c144862c82e70b5413e81ef1d021d3c0d481a682873dc42a78c66817f04b41464075883a01d45d68a4f017d020e35682df0105046680a81d6817f02fc58f40ab8d5a0b7c63c8209002e020e0da8b890422062202ac16b001900960128a7b010604641ae805503060bac7d982a905063d5a02ac02514f604641ae81fb010600340558054823f0d743de84e681570b5413e8209034e1ebc3428f0080ab020c00a802514f604641ae81fb0156172c00e800d061e015408f827d0f5e06dc1538b3905f63c046c785810d1a0cf42d3411f823e009453d811906ba07ec0558083001a0c3c02a82d504fa0a9c10481a70e9e363c00387550481047e0128a7b02320d740fd8083001a186c30b803905aa06ac780827d0412069a08cc0ab004a172c041830f04c102ae01285cb0106173c56f8a7b16e2085416d83c90782047c7014083804a173c53d800d02320b840418b710f862b7c826820f043208541e483c10156050c10181730f5a0e1c6c48287046a002a0b9c7af0a3a147c00581a902e5080e3d5807283f71eb428e851f20920e02041c0250b9604642d4801d061e01540fd8a2f19f628ac68d89df143627c44e58fa309c6100a012c01d061e015401280830afa)))) (q (q (q (ReplayFast.packedGroup 6 0x1f7c008899d011a10243dd8fa10cfa24a443d8927119e216c4908959005e277c01389510eb6003c31c810d037612c4514824502020dac2e08c0680830104021c5630ace030450d4041800e10c404c87df0022267404684090f763e8433e8927111224844488959005e277c19a87b3004e02e46da87a50a1a14441498295141e265c078830f11f628ba017c0d712a21f7c0468007004e003450785b5005e0b9c03f8a1b008227c42b480a913062afc625869b133a0044007804310ae21d4464890d026a101c2648115032606e40ba8e96808700bc4a88c4b008227c4054898314521bc403f8a1b0ad2001c0068a0f0b6a2b4c69e867b00b6055c82b4041805e25443588abe805f04840208a2f136a001c4a8862f005e272c7478c43070a20fc39e80430696104c091c127087d01064da8007001a283c28385b501ae023403f8a1b1452010463b8a8303c5035e00380d7145e003450785e70241035e06b812180fe286a06bc30f141e25442f180431401023e0038040811b001c5134043981a30fc7124007800e074c4a840278dde28a2003c7df011e004406b8a2f13be023450087b91f56010c003843112a21b9c2a186a51e4a26d419a8121024619a477080390276272c1b9901704e61dfc12185051802009c45888870d7628a209dc12112a21a94021800708620234500808f024619a44b383e11835048e3528427175e1a5c10581ab139605b401c412192a2150c4da8f250d4a023c4ef80d71f5628bc0468a010086001c37384ab02462ebc34889670076196410589cb01b2283c0908ddf143504862fb850d0f72158c2d7812111f610044ae89571692221c567806904ea08a4529412392a21a94047808d000e10c421084fc811f010c4a88deb0f5619a42a182df011d035e4a880ad8dce077204fcec519bd023604684231206027c05680910582068c3448c67149e0aec01984250086001c218895105b613b409d40ad813e0234211890312a22d9c16086a50309027e4a886a5011a109405680390726027c5758a1a815b0e444a880ad013f25442a189cb005e26d2046c04312a202343528696811b1b9c4a88043175e293c04f811901ae286c2ac808d13be06ac66f8a2f0286150c3ce4119975e402c15b86690d31035e2cf85590aaa183480482310071027e4a8809f015b286c3528aea813f2544021809f011a1b9c2a186a5136a0cdc34b802f1206272c0d589470efd027e35481a30d2d02360218baf12a2023480586a5066d02360218baf149e25443738559011a026c26286a50ef902364a88043011a0b6c15d408d8f561a94348404392a22a8c0218a0101221cdc51780070862050c2a181eb130626d42768a1b005e272c142839305760b6c41d89de8087010c4a88543136a1a943ef8737145e3eac39d8aa30e26001c2188a1b005e2e9c4e58969050a0e4c4ac8ac9023216bc507833d01ae0fa40e5404392a2150c4da8f250e6e28bc3dc853315461c4c003804313be0cd40b580278862006401380870afa0b840a280b6808705844a840279306010c4e580d9141e00b42da80d0800f2544003873913e21b9c091400793e2009c0c38a01013e254435387df000e19a420b896705ae1c4c39b8a2f0f72150c0468a1b202e2e9c4e58969050a0e4c4ac82bb05b61cd2046c4e51a920052003c95113e21a9c003808d154602b401c408d813e352400a808d136a06744a884e5139600bc50d419d92a21a9c5d6816d87260672046c54312a1001e4f88d4907fe27c44c1808d030e280450d89510a86001c4da41218a1a16bc8338534800f00bc4e582470aca254406c85050b7a07cc50788e311ce23bc4ae8343180e28bc00389de811b027c00a89510dce13dc0468b630af600e42fd81211f160fea046c951013e005427b857b0399009e0c3809f12a21a9c373802707fe106c20b808d13be05b44c180150a8626d40d08b630af613dc0ea81cd8bf62dec32641a1848e01e45008a1b0aca00bc4e580d9141e178c28685af20ce14da0b6c08702da1b32046c027082e106c4a886a70dce026c48182db04be0ecc15c402780f2061c50087df013e25443538bad004e021c0468983002a259c3898737145e3eac3dc84e5143615942e18429141d009e4a886a7175a027c3738aa3199a1a5c4b381ab0d9a00e400a84ef08ae1e045648269004e393a0c3c9510d4e10745d6818701220a9a0c3c9510d4e10745d68a4f0aea155204fc6e712a20b7c0d18f1d01ba1a9c6358491025200e45518231013e06842238780805f254401786a5001a283c4a8802f0d4a1ac44f887df04ca00442b48b1300df01044c1402f84ca01bc4ef818713061f7c008832d04e60bdc0e685bd005d061e17987c080df18bc132806f141e0cb417b87b31596257444982cf051e061a167c27300820d32037c26504e60a3c31787df061e28bc80b87b914020e84317806f172a050c4c142659c8a25420c3c951003a28b44ce820b136a2804139832d14362c5c2bc89830b7a36bc44b8187104a078a105c5330416150c21789b50086260a105c6e7003a150c0ee8a2f0f72405a0eec6a504161cdc6078aed0efa0e742628038830f25443ef87970852035203fc95100fe0586352818680ff0774009895105b605846f8807f0131077600981610d36192a0dfcad30cf505863ef800d141e16d406a80411306) (ReplayFast.packedGroup 6 0x2344683846b00020322079c0130a0e149c4748ad3119a243408180f3134e361c52040f38bce34cc51540cd8bce16147508d33053a0f3425683f3155611aa060c0b103f6108c48a40998cce09f4638408f8ae63e72046c32100ff09f40b340638ae62c5202bc0570ae6231a02bcaeb02861ada027c0f50009011e26d8719080a11942fa84be8023011c0088ac6808f011c1cd81d9100e011c1cd839d007207640088437098e193407f917d029d011e0088d01193a01fc1078fa100ae0c3c507804f008e1fdc1924057872a069c8a78809193a0b8430a8098809f091c3ee820d1395011e0088b14807b1ebc48d864f009e3d3c71e4011802200f41cd839d03b203ca008cb8100ae272c01e87f70ae6142c009857b0afa0e2c107839b048e0764008801d100e1c4c02382df0f82194c34d82590b5201744da8fa104e60d8202ec97b13ae26b41398323058e23aa023c03d0736076400888070e2600741ce80390956083c123838b00ae272c3fb85730a16004c2bd857d0ab60c3c3e38603144e1eec023897b13ae27d44d6865b04e63012023c1ff00c61e8c32d865d1426261c4d089b913c6003c191805d008e0b3409c88eb1a5212344cb887880c707fc3dd84091682018c493892904e609ec0a088cf111221ec4ba89bb135626c400784391bca03345e14011807a0e6c1ce8039041e091c1c5805713960db43fb85730a1615ec2be855b061e18bc08b808d0eb613c439e8f450d3628b44c189f10026289c5078a29133a1eec0478010811b272c3fb850b061e180c0468a3513ce27e44c58a3b147e416c4d287bb08120e1c4948251137a21ec49881bc811b091c009810d12b202343dd8121064e030408a8a151312023c51c412193ae25e44ed808f13c5045608a8c9114250436457892120520c9c090810d130a267c1658d26821b043409ac6b70c9504863018a33142a26244fb8a3913461eec00841179c8a045c7f389cb145a25640098e6313bd023651a808d1465045e4908a2713e228a44508a2a822b16d457b408d8fbe004c5188f8f17f9015e1ca803d8ae615f4101803d00ae2024046880b22ce02660ec861304720262060c9f5192227da04cc285034a3c3a01ecb8104061fdc2b9850b0af615f42ad830f139600f404c80c100fe289c086c24700261eec086811513723f3c4ba81171359045600987bb021a091c139811513ea25ec32d85b500ce219c1cb411580261eec086811508123b1c514410d848e26c44f68273022a043208bc08f1241045634e8a26821b28447968a128203263c4cc8b1312e503c64f689ad162625ea060c57d0181035e0a383c3078e0d4c13540c19d02192c16a827d15f2397c0e0858e815316d433d4099807a1d6c4e58b8104061fdc2b9850b002615ec2ad830f00fe02643dd80a920b628ec50b89f91242249c0d98409111209cc29d8e6b137902a601e82031012202c0ec863f0c8608cc11e875b1d022fe412c409980fe289a01ec03d1455023e2da8ad312b206cc13c867b065e1bc43f3403d840628a401e8aed144d00f600e89cb1702080c12387f70ae6142c009857b0afa156c187862f0ce61eec32d808f01320b0c16a82db066202a4139911f0646223c14a80f1007a1a8406089f8807b004c01e80d713f103c6033897e81af004c01e80c187de25ea01ec65b0f76211449287270f4e222456288dd08121c8400881d10bf200f442940a98f76004c4d889bd12ea26b42da90b10d420044569895903661f9c13c86f10cf502663398b810f76196c31785730afa15ec1018247011e06bc4e587f70a160c3c3e0869b015202644da40a98cb61eec009827311ba283c4c1801113e1023e00e89cb170215f43fb85730a16156c187808f1c8a007400989a512e60a0c054911f223502a64c780999d2e3a0413e8590811f0b0c16a82db05be0cc44c789a5028226641f78972811b310c172407f9e560b9202bc057029a076200dd01513961fdc00d807d8fee33ec1ec40438d5a2ca2020c7f71356067c00f402f977e259417d4011801e24841db4007800e023c4c14007800e00444f889510ac230f45004007800e003450785b5048e00bc4ef804100ce07e2020c951002227c4358864b1369009e2da80ee8023010c3ef8041141e009c5008247086200bc4ef808d000e25442ad85790ae6004c4c18a1b129e04fc1e989b504fa0b5438886370bc2179c2f28a2f189626740088099229e0a948a340439a022c544da8041141e091c01789df1306019c2da856d03f10106003800c804f023420487bb048e001c7d08043008226d416a8027143601f4507850d0bbe16bc0c0407d804e286c0378041136a0b5413e8043011a10241878a2f074a28a2037c5ed0bc61652013c041136a0b54021808d08121eec2998431005e277c0038fa1004e25443ef917f1c8a260c4ce80110132003c009800d08a23a5c5078175027201bc2fa85f9022a064c439406f8b6a001c7d0808d092e02e451488f103221bc40df404192a239143d98043011a1eec1238431005e277c0038fa112a21d6c4ce80990082064c0478983001e28a40378a1b00fe28bc1878a0f0a1a01f446e82731396310c0ec914e80ff10243a88885124e24941bb88cf12da17fc1b5406f805e277c04680071f4204fc08b8a0f061e28bc7da85988083001c0218247008201bc00384310132)) (q (ReplayFast.packedGroup 6 0x4c37380d504262efa118c0d900aa013400d42258e262d64010421992d2236c4b588e70b6e14ac0718586810711a4143808282db08640b68fe084330e2c00887ca82cb05940d641cb80660e640e5411d8a6232dc33b811d078503de07b8004809f013c03f421586420c9c03f89cb009f0e54593804f15f1028e007844110a2028a0dfc1bf1f6108461c782ee841f08645d08994841b0b7436682bc833b1a9c39b819d1e89082e36886b719ed080e3f78c65021107f600881f1017907e616a854322fe3a5a0c0c2db15fa0dfc0c08f6883e728bc1238eff0236338a0f8c01d05ce0d5c0d088a701fe0422075c0eb0fc907ae0008b1483d308240414123872a3c248a8812b024505b62ce838d00220e2c0b641dd802200741c58b69158e20243e58cdf0a8a08f42d641d98a4218a20b7c86b1b3e1322052c4090701028e09f82cb01463d6405240b982de02e20d9c287036507561b98a2e83a71c4c38e8809145d07463338c1a82ff05fc16841cd93960dcc6c98260837b06f44c941bf861e33a20dec9d70d4627920ddc65b0fa61c743db84b90ff625ac4b48923125a19e425a8cc48373001c3f041b78fbe06d6515801d145900265358499001106ae15e81ab057106ce15e83c5057106be55b8e8122fa0f120d5c39d0125069e3e087c30aea1ada0d2c6e509961db205ec30f0179029e05382a283430d5c37c83710792085437c419f97b21f8a0cec6a716ee08c4576419b85aa1eb43d4803d081906462d589fe82e31d541cf823f02e103a63c981d681cb1d04333869101d203920c3c2851e51061613e83571f890606654800482eb199c7b08698817f066c05f416d901207c43a3841282cf13742f2863482c317a412e412da26e1fb2090d0e321a20aea004c0090cde0482026c04d0aea2c52026c04d02ce1254040814f002628bc670864b162a1b44355855b1306277c50d87f91456058409f805b044a04b4516416781c20032026cdf30c5e02040a78431145e00344ef81671456369c4a287fb12d225b44ac88db15ae28b400983390626283c513899d1fd603542da869f06361dac026858482cf28ac2f08a2f001a15ec0168c73145a289c5178081001a1edc38e8a0f0b6a277c00990d71396003416a82b50da23a34740836d0f360c8413f4081a30228bc55f869b0d560034040814f092a09f43188a2d145600341d0828f0026283c513899d01aa1edc38e80d10ff60c844b5896912da391c473892312b2236c56b805b1b6e0c4c2c385851b5a14bc19f83cd19e902061ab8081012a04220b0ca01143615746708a2702c22fc20a0ce8102822be204dc09b075d058624a845112d6239c009852a829f3bfc06c81b6829b25bc489896b1692239c62a855d09c2143c6b685eb11a9051e53f87ae82833a34024413b9ade03ac69e40a3827e0b2c051412d811a1f9201ec2d504fa0f3c01e41218dbe1b8c266847a822f37dc6fa86ab139628ac1618a270f6e277c009871d022e0dcc484801f12e2263c4138d26822f277c19189b4822b3db418b410d803628ba06ec2d305be037463540f384fa0f3c80840e5900e02fc4044043845e010c0d180f30b021eac0578bb480431c4c01080e5077203d64038809073604b43e08039055a133c34b40f3836a010c0d182df17121eac15c821104d903a62678806819b16ac0f4408f8bda1ee46fc86370ebe21c44ae8e888043092c38983b900420ba44048807004a45241c5839519be00e44e584ab011e1b44515850b141e28040088a1b13e2033435680210e26201c2f080250d36004468d824709c6004c51489df094a267438d8ab1121e243448888e711b62b5c7c1886b0b0e0efc237848f018a20ba066c02100220094066895b144e1c5450983b51409023e04786ad01c902e64fb8a33142a02e4503408f80421c4c4048395100e452466f838b06da1784008808f01d2272c4ef8a2b143628044f889b504b20a6c2d482f9116903a6403914919be00442c08b14804300845148a2d01ca1ab44ce808f13e203cc1dc801101ca3f9c12380f514561c6438d8a1b141e0e8427185af06ba25744b0856911ce244c31a863d0a0217a407440f594561c6438d8a0f021a004c07a410d802215bc50d40f5802219cc34d8a1b001e138c2d78bfd12ba25844658913087610f45588d33079603d420840f381e600441dc40f39456039404786ad0d36286c4ce8fe7048e28b407989de81eb17a446140f384a20d744af8ad7173e27c2072ca2b144e1c5451440cd93e61c544fa40b98a1a02e2047ca2b14521aac38a8a2680430c3c1dc4001941e15e44c18a2b0ab615d42bc8573011e07f400080f30fbe3bfc51784e30026179c750890f121a239c465895911b61f943f08bfd040a1bcc28383210b0e161407283cd09c632d469e805b00fe263c010800f0d46236421d84b508d500063ef85d71dfe004c4fb864113f60aac4bd8001019a243c48688e712b232d469e87e5135a03ae02d808c80030aac4fb8c1f0001033631b813f13ae18d426b83eb01d6239c65a8d3d135a016c03f83210682088c6b789cb12ae2b3c45c858508be12a437380cd0e2e2eec3ca892a81d724044ae8bfd019900063ef8eff002603cc4fb864113f60aac4bd852711c62b4c4738acf117224344ae80eb0056161431a83ab0fca1f8418984ad0ebe0814416844b10be) (ReplayFast.packedGroup 6 0x8a42c28587022212dc4544001943600040df807f011e03ac0068451141e28bc3fc87df029e16f43d889b5140204e406a855d0862041c3fd8229021e25744ab88e716922bfc5158cb500d20d6c207410f8e2616f43d88c230fca341460386e70642272c6a88b3b050a31d416d8afd030e07d418c81ad049237b2083ca2f0fbe053c2de87b1029a28aa075ca2f0002023c3fc807f037e286c3ef814f0b7a1ec41b68ed912de244c5158bcf01c726d40a68a0081b725bc4898bcf13d605344d6408f81b60db450d85bd145e00040df807f02d61f7c0a787b100360dfc0478cf70762075c4ab8961159e244c59284f281b728bc000807f02d61f7c0a780e30d56006c68d80d9141e023c16d8afd00f2036c01080ea81b7038c3ef8001143616f4517807f02d6006c04782db030e1a24342868703522bf406c8625141e0a1435587b11836014c1f28eb1126a1b7463d84a112ba258426a88e712260484081408f943628bc3558001037e1f7c2de807f02d6006c06c80db08a2346c339814f0f6228ac67d81d714021fec114895d12ae258457f8b49122601a45e7808f081d038e50d85bd145e00040df807f02d61f7c0a787b115921efc67b83b10b0208c400d8a0f08a228ac17b81d712ba255c4b088e7159e22e448984451f0616142c3863702ce13cc14e83cd01c600fc08387b91cce17bc438822910d103ae2e18a0080ff03ac1c180eb0002286c51787df029e16f43d8804d1a36043c4b5896911ce256461187e50dce0c8403f8ba300b614ac2228503206203641f381fa821f00043ef804d1a3603ac16a827d037e286c517814f021e33ec3ff87fb06da1c4c1258af91d02048433381a9028e1b34507862508ea108426a84d70e223a82087c2d504fa0f3c0248af906da0c1a075c001037e286c51787df029e16f4087804d01d6045c51540eb801a06fc50d87df029e16f43d8896b12d20b644ac80ea822f1fe476c87fb06da1c7457c89f3140601e40e28bce821f28bc00087f9037e286c2de87b11402157409c82491306043c50d8117140104e606d81178676289a000ca1b145e1f7c0a785bd022e0b5409c800d141e179c0008c7913e2289c3db8b1d1455000600687df009a00042bb4139822e07bc0f587df1a8607bc50d8a2f029e16f43d880990372001c2274117943616f43d88117027225744b088e71226057c0a18d43020603644e580850f2e26d40a18a1b0b7a078a0bdc9ad00ce25ea081c103145d057e09c8957159e25744738a1b145e1f7c0a7800d141e28ac28385e71aae077c3db8bf082b725140424139822e056c6ab813882b7286c3ef814f0b7a1ec46a181990372199c60d85228273286c51785bd0f621f7c0a787e50642003450785070bce26d44c18bef180e32d44ef88e31ed222e45ee4117943628bc3ef814f05be31e40cc81390156003450785e7022e27cc4fb89ad12f61edc38e8b471969045e50d8a2f001a283c2f385070fbe053c2de8a2b179e243c473811703bd04e63ef814f145e286c2de8143145601544f886310237289c08bc7b71639040e5078a2b0206179c65a8bcf1359032601f80e30191032e10280ca81f71c7451540db8b7a1c3a06ac02117ce06e2065c9f1179e35da013c637027e009a044ce3d004603ea041c37903d1011e0ad899b02f6225200bca2d01aa011c0448017036a27c404189b4814b29fc33386070c16165c06d408393960ff40128b150ae61144008801d0042004c517837307420294041896a814b28bc67d890881072c542b9801107fa00945078a2f1402376c4b28b4911ce192c34d8b150ae6156c13e82d500220ff40128a0f003a00848be8a2f06860fdc35b83cf1236016c29684331fd61daa00bc047011228b406a81b5002228bc4e5832304e60a3c1d0917d002e18bc4f8900510da22444578d9b133a02940658a0f01060032052ca2f004a032c5074089945a012c06a89f1136a004451680d9141e141c06a80a5069e1b9c08d8013003a0084025804722fa28bc3178983036a4014163806701962674017800f177e280409c893d15d6022447388770d6e306c104852d168a19a41f683f10076265a065c2df042e1f0c51385b11705029600e869b1c862de2023ca2d008e277c03dc0d9068e0602023c9df04b628b44ef80cf141e011c2868a00808f272c4ef8013145a2b2434d8ac70ab603540658011019e283c00e8dc7004228bc3eb917d19f626d44c181b513e228040168a2904e6019c0528a2715e2267400782c902be01ec02382971a9e339408b8661132e16cc37584630b8e06ea023c0130fae223c44b8899159e23bc88f8825008e201431386630c3a1202065c011019e283c6e3917d145e00745878abf11e60b9c2ad869b08a227c45008a29014a0fdc0c28a2703420f3c3248675019506ee2d983f109be118c24941178bee09cc3eb911f1b923b7c471840504aa341a06ac57b0f7e1ad44ce8a2d003a28ac08b80d51451045e2bd8ac7208e1efc35a87c3002228bc08d811681ab15ec56390470f7e1ad434d80111be600340f98a0f145e1ae438b8fa1136a03543cc827313960d3c3738feb144e1d9c0dd8c7f127a24ec2fe8923125a09dc33c83d10d9103566f98a27002228bc2bd8ac70f7e1ad400e87b713be035436b89ca81ab0044517857b0f7e37cc35c8fa10e2e1a6c00681f3069e))) (q (q (ReplayFast.packedGroup 6 0x15ec38580011be61f7c000804f01b2283c2da84310022053c517862f136a096c03fc9df145623ec4ab8acf12be2b5c4ce825106c6289c0f6837706ea1a7c11680df10721dac3798dd0809f15ec0088b03187a0132013cf9f0c6a13cc26b8bb71b49000600087b1004e013c170807f072a0e2c4e5891901ce001c5cc821714562de401083e280ff0004013804f05c20c3c5078a1b0f6237bc48c8217173200845bc800700fe28aa030c3e31455013e0138001009e027c0008027009e025c030880e812f1d2c3a68f47157600e46338a4d149e1ca40b4855880d70bc466f817315761d2c030cabb053e109452781190ab1013e0138001061e283c3e78a1b0b7a1ec403580611ade1f8419086e7012e028c1788ba3009e381c62787411a99028e000802700d601841878a0f1fda35ba04bc30f141e1f3c05687e080c3009c030806b85b62b1c79a858080c3286c2de8f9f037e2584489863509ae009c000806114561a943df8e45033a1602030ca1b0b7a25844898f9f037e13cc31a84d70c6e00041878a0f0a0e1ec44ae88e70a56149c1f58b49004e138c4c1813f012e275c29b83ff0d560374782403f90e2260a013c06b05be0b54013800100c2029c2c080ab0ab60c3c50d85bd0f621f7c051803f053101ae00080c70736018405380270b0202ac3d88f310f821ac4051827d1d2e01ac0b28151035603460cd8460818f000403080a7004e16040558f310f821ac4051827d0281029e013857f13e2009c2bf855b00c206fc0008a1b0b7a1ec4053914d11e2256406340a7804e156c03081bf0002286c2de80a714562f3c4878b492295029e19082e1007e272c196832713be26d41c58b2d078609f405340c7861e350450740ab85b61f0479886b102d9009e03080ab1c6a009a055c001158e3fb4035c30f042a277a013cf9900020c3c50787cf00c206fc2838a1b0b7a009c5638d6f12ae2584489895d1692239c3d8828f018e19fc43389cb04e20e5403580aa818f28042ae8da5117e388a055c2bb00f212bc6b7895d16921122035c2e105be028a013cac7000200fc0308001162a42c44e581bf061e283c50d87df1c8a1efc68081ff0d623e7c013830480c300041878a0f143614cc6ab806b158e02ac72287bf007e1ac43b08b1500c2272a055c06b158e355c055870b162a028a055c00100d62b1c6ab830f141e141c50d85bd0692277c05580c7136a078c065cb2b07f1031e16f87c500020c3c5078507143616f43d882151ade2574473852b00b60b440bf81c1156e3a048058abb0736107c10d40ab80d62b1c6ab86b71672028e4da8001061e283c2838a1b0b7a078c47688271fda0ac203fc35913e101860ff806080d7000461a80010f6a001c2ba8d57061e283c3e78a1b0b7a1ec4010806b145606e4811895f0c962b5c34d8d5280d700041878a0f0f9e141c50d85bd03c6239c4ae835c80c3040407887df060a42c428385bd0f620ea44ae896112c6239c42c8913104e009c2938e7102c217941f680a312ea20846b68d0f132d009e3e785bd0f62009c6b38be4804f09cc013403f8246453a013c7cf0a0e16f43d883f9066a220c11b895d12ae05744b9897b00c2239c45c817902ee39c40c48526800328bc01387b7144e01fc00086a5015601d4055814300d6286c2de8a2f0002009c01f87970fbe053c3d88199018e2574064c8e703c626d2063d0d303a206e2055ccfb004d01fe0358a1b0b7a28bc0008027007e1acc03f8cfb011f0de40a180aa80ff1edc3cb800d0ff2278450889b71a22179c171406b945e009c3db80010a86289a01fc7b71a122b22013c001143628bc3ef814f0b7a1ec40138ac9062a1a940068a0f0bce00fc042807e807f286c5178001004e2b24352800d141e179c28386b1158e156c18a82db0fbe053c2de87b104fa1c4431b8131031e00fc0b28e8106da1ffc4b589690432239c4ac88db0916149c61187e50b0a182424180ca807f286c517800115921a940068a0f0bce1ac418a82db0fbe2e8c80d819f0642016c6b782d912b9009e000875b0fbe053c5178a1b018e0324507808f05aa339c14785e70b7a1ec401387ff0ff608a4201871300d6243431b8d47074620f46b78849007d01ae2f385070b7a1ec44ac88db0916308c0dc85850cb21b9c67540278b7a1ec44b4896f1226009a01fc50712ba255c4b088e71172244c295858717aa385c01f806a811f286c2de8a2f0f62031c0648a0f0bce3b6c3ef814f011e26d2064c0010f620322063c0010f62031c50780c9801a03642a189cb00aa0212063c0010eb6286c51787df029e16f43d885830a0e179c06482f701a22b3c45c87ff0ff608a41bd85850b0e12dc063830114a2219c36283d50e5a197c40a40d194361f7c0a785bd0f62238c4ab87e507520c8413e80d08193286c51785e70a0e1f7c0a785bd0f62272c034828511c6255c3f28321019226ac068c2d50546016c673852a8193286c2de8a2f0f62255c61187df029e1f94102890b11c6179c28380010eb632d41b38c9b05c22e4c4eb85691ce203bc31b8969021633b2034cacf11721ffc03487fa811f179c28385bd0f6223ec19a895d12ae03444738acf117208a420185850b0e12dc41c8a511176218406482370a5e15a41e6848307e501fe4e580d9141e141c3d883a103020c846b780d112ae2b3c45c87ff00d3) (ReplayFast.packedGroup 6 0x92438586b517ae156c31b803f09e5018e0008a2d003a008403d82850096005c50785070faa018c6a486ab1a8633847cf806905be1244036c0790b86195c4ff89d9135e06444414069800228b400e8021002e005450d8a01004f16ac7cf80130f720bec4b5896f11ce2d244898bbd07d6009a031c001145a01ec025801700c6050c4da89830c620004516801d141e141c5158017094a000400b86ff1435018e0008a2d003a008402580170026283c3ea8ce114021ee417d8a1b145616ac06d4051803a0142030c96d15ae083c50d405f84fa0af47468daa80af19bc749404f9c422c8461c404d949e07dc3c2403d89a6073c315403b824e072a018c38b09f204ac007402d850a045407b831e800b0c5c18f83510009007e1428239047a0acc18b80f7058100461459124801f06545b4400795820d0a000c01f000200c4027803d0f56003c2be82ed0f8a001c337866d0cce01b435b8f8103820832003c00700020044517804f049600c400f800f00ae41cc3ef814f0f6233ec4ef8ee5139603643c9802d01a9003e01e87ab009e00c400f8001002228bc02686670cd6092c0078a0f01b201544e5806105ce0124039400f803e40140008011145e013c01e804d0cce092c0038e2d12ae2b3c17d895f15ae257443b88e70b6a141c2c1866b0cd200ec018801f0c5e1ec429389f1130601a45c183ed1c66003a026c04f0062007c0008011145e00344c189f1141e15b403188f1009a1a6c5bc8ad10ae600b48a5404d80020044517804f003e1f7c4f889830ada0034507806312d224842da8507007a19640a787b100ea257447385011ce2149c032805f145601a451389df07da01343db80df0806049203ac00d141e018c490803105aa16d40008011145e013c3ef803d0f5619640a787b11ade06e4190866f0cda0a8c8078a27156e1edc0f68b96809b093c18d403d800200c401e8abf11e641cc02787df0022053c51787b11456280467d850500d2003406c80b1009a2bc44e5824b1452026c1e783af04ae00ec1b687fd12d20bfc4ac86630cc220441b44069806200044798a010a0a41cc4c1804f1456007c4f883a1051e1f7c008814f145e1ec4507802d0f2609045138af100d224044ae896b005616146b78ddb05fa0cfa034ca0f2056239c280805b01e501360068af101b22c3c83982e700d2013405a814b0c8604747239117028d01a61a9822306aa3ef42388c130f5e02945dc80331fb6035a026c2a905420224298403d809e00c400f8001002228bc01e8573009a283c00680d91c66272c04c824b00c3001c5bc87b100c10136018801f009e000401e80570ae61f7c008814f145e1ec428385b5009a25744af895711ce21dc56b8acf13e2277c51590051306149c2808e7107da017c032800f1c662b44513869b0f6e07b406f8403075a39b4417400f9456277c4f887b116f226747f582cb001e2d145e181590152205418d8e6d10de1c8c0cb404d8b6a00c400f804f000200f402b87b11ade413c19090ed04fe0a04527403d9402013c515803105aa09f40008011145e00f41b682bb00f2013450780d91a89013600f804d0abe27c2026c001002228bc6f0806311e100f600f8001002228bc4f889df0abe00f45078ddb00c625a201ec04f0062007c0008011145e1ec400680d900aa272c01e8b79000e092c1ef403d80320b540088069007a15f4026406984fa05c40a381a91d01018e0188ad312b204ea027c04f000200c48bf8c4b0a86018c2b981f904fa0b540b28ab7035e0122031cb150061013e018800100c600cc01b8001006245fc625827d05aa116c0498048809b051404380b68063007c0008011145e1f7c027804d1c8a00c450785b5136a27c44c19005133a003c03382c903ca14044e588ed11ce21744ae80a111f601e41e089de80630134000804f003e1ec400680d9162e1a944e58573159200c485880071afe257444984bb13690136027801f0002004451787b10fbe01a45bc8075009a03644e5801b145615cc0cc825b0c0a26d47e481ff084607ec003824b16fe0f7c0338978809b013c00f9005141e16d42838069009e1f7c0008011029e28bc31789b500fe0e8412d8ac7130601f45c18cfb005a013203fc7b101d225744c188e7102501d6034804f003e1f7c006898313e226d435b8a0f00ce15b456485010196277a034c01f009e00040088a2f0fbe0154507898313e226d42da80670ada1404473895d17ea23ec6b789cb13be0c840c0404fa2fa0002018c6670e5e00c412983d71ac23b54550404d978201a4471401f800237dc000807f0022013c4e58a2f0f62013404b801f0f6e289c3558074812f00042bd870a809b00043ef80110af601344da407f8fbe0004008857b009a26d43ef8001002215ec026804f00fe272c08686e9130600040088a2f13be33ec076407f8fbe0004008857b009a013c100810c809f00046ea87df000200442bd804f1bee013406c8a0f0b6a053c3d8807f03ae257447389b50dd2283c50085b51782260a03fc001002228bc3ef8df70af6013406c8a0f0b6a10c40a7862f012e01fc4da4097800200443ef804f1bee15ec02682850002004451780d9141e16d428387df029e1ec40eb8957159e22e450085f70f72376c17d80d50b0a161c1b687130cce117c05d86dd0632099c35f404d96060132027cc3d0002)) (q (ReplayFast.packedGroup 6 0x2c740714005800600243ef801701b20a140028063072a20248a7803b0f91001606c86fc8007036400484510fbe005c03d804b003a00fc507800300220064002801f098200b44048a2f19c23e9c51580151f3e286c2d580271aa235ac38e82e2804f1f543fd8b1b004d00b601f804b00f600543ef80171f3e0364228801d141e0db41ca8a2f19c23e9c3ea87ff12d625bc473891303be03ec50d8027804e16ac279401f8fbe005c03d804b003a00fc06c8a0f050a346c00f836d072a00bc5178a010c3e001c03c8fa91b561c74170821e803f007401f8b790fbe005c03d804b01b220245178ce11f4e280400f802d06660b840198a2a805b144c68d803f01b20a140c681ad006e07d4016882b0576196417080b900671c7410f401f941e1f5468d87250ff5001606c80090032004400187df002e00fc389801f035a0014017833305c2154a017c7df002e346c06c836d072a28bc67087250895001606c8005003f0e4400f4005807e000c260801500121f7c00b8f9f0e26036400c80110096283c00981ad000a0db41c9839518c200e45178ce1098e112c22b896b07d6239c226835e800b0a1400282c0803314846c6400581b2007c01f8003098200540088009003a0a146f6800521de0c6436c8a770f5e014c2a583f5229e073a008c00301b2002422887df002e01ec0258a0f050a2a143338521002203945178ce10c4a1f5400c8d491f3e00bc389806d00f61f7c00b8003050a2a1433380d90012148400880e50c4a28bc00c8d49005e00fc160868f025a00d453b849f09463c12017c2851dc21a445b2841701a6014c18c812f06a2055200cc7df002e346c06c801d141e1fdc6708a010032129450d8635036228aa00cc7b90faa0074487890b16922b3c1a187fb07fe0892008c66700060e4c14680fd03cd001e0038dda8007036400487df002e007401f8a0f050a000c54286670d56148400c812d005e0b8401e839307220e5401c8a2f0c4a1d0c0088033021203fc059403d825a199c14282b9006a1a1c019402f8012000c142812d0fbe005c3558d1b0cce0364507858114021f0c0178def145e1f5401a80330e261a1c6f385c2806b329c084403394ee29e454c86dc805f036422887df002e283c1b6839307220e541568039145e33843a18ddb1bfe25ac1ff8b490c4d004668d8667050a014c1f083e50022021c0ba8f61056e1b7409087012079004603c87d5140237b477785c302521c4c18c8a790db9000e001866d0cde1ea400e803f0d6e1f7c00b804b01b20a14105812d0b5209bc01790bf00660c641a88010806701e400487df002e3e7c06c845100f6012c507836d072a0abc5178ce10f86187c5be86c313b1004609687df002e03642ec849f1a720c8401f80030f5219bc336804b003a082c137802f00f22dec00a80091f3e196435b869b08a201ec142800500221b643de880908aa3e9c1ff803311620ac2019c7df002e007447388591246077c8b781d30cf100be096828520a603e45308d390bb20c341888a9905821b8400f81ac8007007401f869b01b2002422887df002e01ec0258a0f050a1ebc290802f1b560b847cf812d0b5200cc1b6839307220e5401c8a2f19c23e9c3ea8ed912d625a44b6896f12e2239c5a488db15ae244c0ef858709e60d0c2058003145500ce14282c1184a06b453081f51c1900be06c80090a42007401f86b70fbe005c02983e107b600bc00882e10f7a3cf47778455025a00d402c402f81b200242908053003a00fc1c9820b1ddd004601f80d9050a001419981f50359000e4ce871d09560db43ea86b9017600440ed830b000616142d485ab03221fcc4ee86e7005d00463c28a790639000e491899d13be09446db8bbf090a11ac46c88d30006030c52881930455002e28387b70bce2c744d686ff12f500263ef801700f6012c00e803f01b2283c00980611a86002412380211f4201445178a1b0bce002c0ab85ab144e141c3db87fb12d625a44b68971110e236c56b8827145600ac2c28045136a277c514899d1fd60b1434f824d027a2e32005c0611a86002402885750fbe005c01f80d9149e0ad460d8c890ce2105431583dd14961314797400980c215d46a187df002e012c00e803f01b2002c0048c1b128219b415a900b06fa106400880330726034c21f40118fbe005c01c8ebb0c55002600e804d149e07dc02b8f6d0012007c039875680171c0c53c818b00161ea4527851903ee004463a8f6d06120adc20c8557007a0692005ca7914c20a1460d89410cda1b4c005831c80c301d4030807680eb00fc3ef801700f6022c025801d01b2283c123807500a228bc4a28a1b0bce43ec4b5896f11ce244c2d5810280eb036403a40778096066460d803f0fbe005c03d808b01b20a1454289410cda402c3f786cb06a22a6403b9053061a0c441608da30dc10186025819918361f7c00b801d01b20a1437380610e3e080c08486d308690186096803f0fbe005c03d808b01b2018403ac6db00c7018c5174061803a1f7c00b8021048e00fc5bc807b009603645078073043e28bc3db8a1b0bce43ec0308a2a807f036403487df002e129c0b58073025a00fa039c12d00a101a60008a2c807f1f7c00b8a1b002628bc50785e7003a1f7c010801700f61f5451385ab0f6e1fec4b5896f122628ac5e789f1145e1edc2d585e705be) (q (ReplayFast.packedGroup 6 0xc01989ca801b00340008017143600045168019000a003c2ce81dc801f00045168005003a005c005843105b60e2c5648b6903ba00fc018800f0d6e070c1084019941e16ac51785e7000f00040058007023606d2005c9f10016001416d87c1158e1aac2ba80aa80173cc400580191f4e006c0098003139601a43ef80170109006e0028f3101021ac45644019800a0b6c79a400b8aea2b1c00240078006272c3ee87d70b29001600c80150006272c0038013004600142ba870b0016056c517400b804600340008a2d000e002400c80150006098a002c02f0046003450785ab0006272c3ee8007003200540028a27011600b400d800b145e007c4ef4005800e237c0008a2d05be008c00680090032005400180210009008e00c89b5000e050c4c18003139609cc00380191a8606640a1808f03fe00bc1a48001145a004c0338023004a283c28385ab04420782012c0c10049008e00380191a8606640008a2d0046283c012866703f6058c21182d701222b8a011c009000e050c0478d43145600bc28385ab00461bfc38985e701ea28ba011c02f0b56141c00c81ff0692004c00480150006272c139802312f20d9c4eb8993037a019c09986ff11d2138c0f081790bca17a456b88cd0ed60cac10e402384e60d2400983230056078449e806702f620044b94021804e00fc04e401b801228aa003c007144e2804003800d141e00bc004801b14560ed436889f08037277c00a8f9f000e00342288a0f0046004c00189cb003625f40c882c7006d006e017806f0046001c0068a0f08a200bc2d588831305001e00a80351a36004c00480190006006c1708021145e00e435681a3045e010c04180af00520afc1ff868b09a2109c1b680bf040e32dc5078007140100e65178019002a000c4e58cf9010900860048a2b005e0054001830f141e039c14880210072280200dc035002a160411780150012006401780031396006c1878a0f01ce16ac06680211402017401d89de806b352401a8a0f061e000451680250776006a01ac02f0b56352400a8f9f0b06114400189cb0d56008c00980191e6207fc01a803784e625f44ec80670646078201ac003139609cc00a8f9f002600640ff802f001203342c184510fba01bc01a897913260d9c020816f11d604cc4718a2f065205dc45c80e50b0e16145c789e2806b00bc0378003139600640ff87dd00120c8c4418e1b12e6094401588b11202243c0e6829b15e6161c7118a2f06de0c0c0728cd7130e1bb40bc8836805709cc449834c80530b7c356872a804700644da401b800600640048a2f00361f7c5008003139628bc3eb8019005e01bc3dc899d1a8a06d44ef8dbf0ffe345c4ba40198012006401a803713e200d40068a0f003228ac0178a2717b20ed45004019807a015400a84a5005e00f4011804500aa283c00c834913be00ac2f485e500260bac0108001145a02545d987c3023e00a434d847f1456141c4f88983044e243c48888e715ae14ac032823a805700f402a802f141e16ac017802300320114010803d05d601540348bb30d361f0c04a811f005211fc50782470006272c4f88a2b0a0e138c5e7890d1222236c56b802b0b0a21ac3b58a29018a11947074045989600f60348019006a007409a4019806a0004516801d05aa09f4798805f00923a3400c81b28047002401e82d5006a008c00a8005007f1f0c3da8580800b0034507802f0b5600bc0068a0f145e179c1a4800313961f7451387b7046a00144b7403d806a008c01e8f31001a0764068403d806a0b54034801d18f20062002c913000a28aa011c2ed006a008c5c9803784923cfa011c023061e00545ec8ce9004601a445385a917b20c3c01a801d1456283c0178a2714021d144f84023804600d40068a0f0492005400181c70012005468d8fa7005e28bc2f3800313961f5c392823480470bb401a800317b20034034802308c2076453087a9184a1abc8bb8e808047008c0388182806b01a400e8a2b006a2f6401a8069006e0094507803d00d628ba01ec035005e1fdc2364037806a0264507802f1dea11b201aca0100d2007451580e10a66005401b8f9f003a00d45078013005e01bc2c08e330b560014487891711ce209c5d8805b002a02341584037803a00d4507802f002a000c0a98a2b006e1ee4517829101ce008401cc03d13bd00de4ef8533052200540a98d1b003a28ac01a8a0f005e01bc00189cb007200dc4858acf09d200fc0738a2e80730a4400e8a2b02a600d4507802f002a000c4e58131007e00e407381d4807f008401ec9f1007716ac09b899c80732d7414880150a66054c68d82ed006a283c009802f00de000c4e588a701ce16a45178d990c3e25ac03c88e72232041201bc5ab0c6d00d60348ef9004900ce81a8a2e805f005450d402d802a022c0ff401f861e289c0048603002a000c0458069090e1ed401080270dce011c1b288b3003d009e00a8003074d007e00f89df061e283c5138009002a022c3da8021004e263c4d689750b560a22013c013061e283c00189cb04e60c8c14d836d0a0e16ac0f08f1300ce05ec002811312e5007e004801985aa069a00ac001002d00460e480b48013007403440058c6a18dc2718344800701a43ef80171436002400181b7003a1f7c00b8021048e012c06c8a0f002616ac0028051145e33847d387fb144e) (ReplayFast.packedGroup 3 0x9000a000c0348abf001a1ab400a80cf000221f40058ce1145e12940038a1a801b0014001806906ae033c00a81f10405002e002800300d20d5c55f80cf0002005417381fd02120524008817c800300540058431000a000c0008a2d161e160400e800d0b3a02f2006c015001610c40028003000228b45878581019e283c00e8a2f094a28ac50d863108da001a001c0150012004c006800b000a000c4e58017145e01a40678af1141e003c43e808514561e5c50d85e70b562f3c064890e801f0014006801715e2004c0078a00802f001400682db1c4e0014564838b009e20243438030801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1831820 : (runProg 6 (evenMask 217) (s1831820,get4 s1831820 0) p1831820).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h60 h64 h91 h106 h114 h122 h123 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u42 := (R (R (R Z4116 u50 50) u106 106) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have good : Claims4 f s1831820 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3235 u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1067 6),(R (R Z4125 u50 50) u114 114),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1748,Z2401⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3521,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R u121 Z1251 121),(R u6 Z1909 6),Z2620⟩,⟨⟨(R u70 Z676 70),Z3737,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1440,(R Z2063 u72 72),Z2787⟩,⟨⟨Z876,Z4024,Z876,Z876⟩,Z1562,(R Z2271 u106 106),Z2908⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3333,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u7 Z1113 7),Z4143,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1784,Z2425⟩,⟨⟨Z551,Z3593,Z551,Z551⟩,(R Z1317 u122 122),(R u70 Z1947 70),Z2657⟩,⟨⟨(R u71 Z721 71),Z3786,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,(R Z2112 u106 106),Z2814⟩,⟨⟨Z931,Z4043,Z931,Z931⟩,Z1587,(R Z2325 u125 125),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3388,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1158,Z4164,Z1158,Z1158⟩,Z1829,Z2466⟩,⟨⟨Z590,Z3644,Z590,Z590⟩,(R (R u91 Z1374 91) u123 123),(R u71 Z1988 71),Z2706⟩,⟨⟨(R Z760 u8 8),Z3830,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1508,Z2200,Z2843⟩,⟨⟨Z981,Z4077,Z981,Z981⟩,(R Z1635 u128 128),Z2345,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R u42 Z431 42),Z3443,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1200,Z1857,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z635 6),Z3696,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u124 (R u91 Z1411 91) 124),Z2025,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z806 1),Z3878,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1528,(R u42 Z2227 42),Z2863⟩,⟨⟨Z1015,Z4096,Z1015,Z1015⟩,(R u65 Z1681 65),Z2382,(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1086 70),Z4130,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1754,Z2411⟩,⟨⟨Z507,Z3534,Z507,Z507⟩,(R u121 (R u91 Z1258 91) 121),(R u6 Z1920 6),Z2630⟩,⟨⟨(R u7 Z691 7),Z3757,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1453,(R u57 (R u42 Z2072 42) 57),(R Z2800 u114 114)⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4028,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,(R u91 Z1566 91),Z2301,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3341,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z1130 7),(R (R Z4148 u50 50) u114 114),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1795 u67 67),Z2431⟩,⟨⟨Z557,Z3610,Z557,Z557⟩,(R Z1321 u122 122),Z1952,Z2680⟩,⟨⟨(R u71 Z729 71),Z3792,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,(R u42 Z2139 42),Z2823⟩,⟨⟨(R u91 Z939 91),Z4049,(R u91 Z939 91),(R u91 Z939 91)⟩,(R Z1609 u64 64),Z2329,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3415,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1172,Z1833,Z2474⟩,⟨⟨(R Z601 u5 5),Z3653,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1389,(R u71 Z1997 71),Z2721⟩,⟨⟨Z777,Z3837,Z777,Z777⟩,Z1512,Z2207,Z2847⟩,⟨⟨Z990,Z4082,Z990,Z990⟩,(R Z1639 u128 128),Z2357,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨⟨(R u42 Z440 42),Z3469,(R u42 Z440 42),(R u42 Z440 42)⟩,(R Z1210 u72 72),(R Z1874 u5 5),(R u121 Z2528 121)⟩,⟨⟨(R u6 Z644 6),Z3712,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1415,Z2038,Z2755⟩,⟨⟨(R u65 Z828 65),Z3882,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1532,(R u42 Z2234 42),(R Z2883 u64 64)⟩,⟨⟨Z1034,Z4101,Z1034,Z1034⟩,Z1687,Z2386,(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3317,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u70 Z1095 70),Z4134,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1772 u3 3),Z2415⟩,⟨⟨(R u91 Z519 91),Z3564,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1275,(R u6 Z1925 6),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3761,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1462,(R u57 Z2080 57),(R Z2805 u114 114)⟩,⟨⟨Z902,Z4034,Z902,Z902⟩,(R u91 Z1571 91),Z2307,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3375,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u71 Z1144 71),Z4153,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1799,Z2444⟩,⟨⟨Z566,Z3616,Z566,Z566⟩,(R u91 Z1356 91),(R u7 Z1967 7),(R u124 Z2690 124)⟩,⟨⟨Z739,Z3816,Z739,Z739⟩,Z1491,(R u42 Z2143 42),Z2834⟩,⟨⟨Z952,Z4054,Z952,Z952⟩,Z1614,Z2333,(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3425,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1181,Z1841,(R Z2484 u128 128)⟩,⟨⟨Z616,Z3661,Z616,Z616⟩,(R u91 Z1403 91),(R u71 Z2003 71),Z2732⟩,⟨⟨(R Z787 u72 72),Z3861,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1517,(R Z2217 u123 123),Z2854⟩,⟨⟨Z999,Z4086,Z999,Z999⟩,(R u1 Z1653 1),Z2365,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z459,Z3501,Z459,Z459⟩,Z1216,Z1886,(R Z2537 u114 114)⟩,⟨⟨(R u6 Z651 6),Z3718,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u124 Z1419 124),Z2045,Z2762⟩,⟨⟨(R u65 Z837 65),Z3886,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1537,(R Z2248 u60 60),Z2889⟩,⟨⟨Z1041,(R (R Z4106 u50 50) u114 114),Z1041,Z1041⟩,(R u42 Z1704 42),Z2390,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3321,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1102 70),Z4139,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1777,Z2420⟩,⟨⟨Z529,Z3570,Z529,Z529⟩,Z1294,(R u70 Z1940 70),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z706 7),Z3767,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1477 u125 125),(R u121 Z2104 121),Z2809⟩,⟨⟨Z925,Z4039,Z925,Z925⟩,Z1576,Z2315,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3382,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z1152 71),Z4158,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1823,(R Z2459 u64 64)⟩,⟨⟨Z579,Z3620,Z579,Z579⟩,(R (R u91 Z1370 91) u123 123),(R u7 Z1976 7),Z2700⟩,⟨⟨Z751,Z3826,Z751,Z751⟩,Z1497,Z2193,Z2838⟩,⟨⟨Z975,Z4058,Z975,Z975⟩,Z1621,Z2337,(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z417,Z3434,Z417,Z417⟩,Z1193,Z1849,Z2488⟩,⟨⟨Z625,Z3670,Z625,Z625⟩,(R u91 Z1407 91),Z2016,Z2739⟩,⟨⟨(R u1 Z795 1),Z3874,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1522,(R Z2222 u123 123),Z2858⟩,⟨⟨Z1003,Z4092,Z1003,Z1003⟩,(R u65 Z1673 65),(R Z2377 u106 106),(R u57 Z3122 57)⟩⟩,⟨⟨⟨Z474,Z3512,Z474,Z474⟩,(R u57 Z1234 57),Z1895,Z2615⟩,⟨⟨(R u70 Z668 70),Z3724,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1429,(R Z2059 u72 72),(R Z2778 u50 50)⟩,⟨⟨Z856,Z4019,Z856,Z856⟩,Z1549,(R u124 Z2259 124),Z2898⟩,⟨⟨(R Z1051 u69 69),Z4111,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2395,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z3236 u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z1073 6),Z4126,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1749,Z2404⟩,⟨⟨(R u91 Z503 91),Z3522,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u121 Z1252 121),(R u6 Z1912 6),Z2623⟩,⟨⟨(R u70 Z677 70),Z3739,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1442,Z2064,Z2788⟩,⟨⟨Z882,(R (R Z4025 u50 50) u114 114),Z882,Z882⟩,Z1563,Z2276,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3335,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1120 7),Z4145,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1786,Z2427⟩,⟨⟨Z552,Z3596,Z552,Z552⟩,(R Z1318 u122 122),(R u70 Z1949 70),Z2666⟩,⟨⟨(R u71 Z723 71),Z3787,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1482,(R u42 Z2121 42),Z2815⟩,⟨⟨(R u91 Z933 91),Z4044,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1590,(R Z2326 u125 125),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3390,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1163,Z4167,Z1163,Z1163⟩,Z1830,Z2468⟩,⟨⟨Z593,Z3645,Z593,Z593⟩,Z1375,(R u71 Z1991 71),Z2707⟩,⟨⟨Z771,Z3832,Z771,Z771⟩,Z1509,Z2201,Z2844⟩,⟨⟨Z984,Z4078,Z984,Z984⟩,(R Z1636 u128 128),(R u42 Z2346 42),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨Z433,Z3445,Z433,Z433⟩,Z1202,Z1860,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z638 6),Z3707,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1412,Z2028,(R Z2751 u125 125)⟩,⟨⟨(R u1 Z811 1),Z3879,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1529,Z2228,Z2872⟩,⟨⟨Z1022,Z4097,Z1022,Z1022⟩,(R u65 Z1682 65),Z2383,(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z1089 70),Z4131,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,Z2412⟩,⟨⟨(R u91 Z510 91),Z3543,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u121 Z1260 121),(R u6 Z1921 6),Z2632⟩,⟨⟨(R u7 Z694 7),Z3758,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1456,(R u57 (R u42 Z2074 42) 57),(R Z2801 u114 114)⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4030,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,(R u91 Z1567 91),Z2303,(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3351,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1132,(R (R Z4149 u50 50) u114 114),Z1132,Z1132⟩,(R Z1796 u67 67),Z2432⟩,⟨⟨Z560,Z3613,Z560,Z560⟩,(R u91 Z1350 91),Z1958,(R u124 Z2681 124)⟩,⟨⟨(R u71 Z730 71),Z3801,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,(R u42 Z2140 42),Z2824⟩,⟨⟨(R u91 Z942 91),Z4050,(R u91 Z942 91),(R u91 Z942 91)⟩,(R Z1610 u64 64),(R u42 Z2330 42),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3417,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1174,Z1835,Z2479⟩,⟨⟨(R Z602 u5 5),Z3654,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1392,(R u71 Z1999 71),Z2722⟩,⟨⟨Z781,Z3839,Z781,Z781⟩,Z1513,Z2209,Z2849⟩,⟨⟨Z991,(R (R Z4083 u50 50) u114 114),Z991,Z991⟩,(R u1 Z1644 1),Z2358,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3472,(R Z442 u2 2),(R Z442 u2 2)⟩,(R Z1212 u72 72),(R Z1875 u5 5),(R u121 Z2529 121)⟩,⟨⟨(R u6 Z647 6),Z3713,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u124 Z1416 124),Z2039,Z2756⟩,⟨⟨(R u65 Z830 65),Z3883,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1533,(R u42 Z2236 42),(R Z2884 u64 64)⟩,⟨⟨Z1035,Z4103,Z1035,Z1035⟩,Z1693,Z2387,Z3204⟩⟩⟩,⟨⟨⟨⟨Z187,Z3318,Z187,Z187⟩,⟨(R u70 Z1097 70),Z4135,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1773,Z2416⟩,⟨⟨(R Z522 u67 67),Z3566,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1291,Z1926,(R Z2642 u123 123)⟩,⟨⟨(R u7 Z701 7),Z3762,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1466,(R u57 Z2081 57),Z2806⟩,⟨⟨Z905,Z4035,Z905,Z905⟩,(R u91 Z1572 91),Z2309,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3376,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1146 71),Z4154,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1800,Z2450⟩,⟨⟨Z574,Z3617,Z574,Z574⟩,(R u91 Z1359 91),(R u7 Z1968 7),(R u124 Z2691 124)⟩,⟨⟨Z745,Z3817,Z745,Z745⟩,Z1492,Z2170,Z2835⟩,⟨⟨Z962,Z4055,Z962,Z962⟩,Z1615,(R u42 Z2334 42),(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3427,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1187 u8 8),Z1846,(R Z2485 u128 128)⟩,⟨⟨Z618,Z3663,Z618,Z618⟩,(R u91 Z1404 91),(R u71 Z2004 71),Z2733⟩,⟨⟨(R Z789 u72 72),Z3866,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1518,(R Z2219 u123 123),Z2855⟩,⟨⟨Z1000,Z4088,Z1000,Z1000⟩,(R u1 Z1656 1),Z2369,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3508,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,(R u57 Z1223 57),Z1889,Z2594⟩,⟨⟨(R u70 Z661 70),Z3719,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u124 Z1420 124),Z2048,Z2767⟩,⟨⟨Z840,Z4015,Z840,Z840⟩,Z1538,(R u124 Z2255 124),Z2891⟩,⟨⟨Z1043,Z4107,Z1043,Z1043⟩,(R (R Z1716 u2 2) u50 50),Z2392,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3327,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1103 70),(R (R Z4140 u50 50) u114 114),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1778,Z2421⟩,⟨⟨Z532,Z3581,Z532,Z532⟩,Z1306,(R u70 Z1941 70),Z2647⟩,⟨⟨Z709,Z3769,Z709,Z709⟩,(R Z1478 u125 125),(R u121 Z2106 121),Z2810⟩,⟨⟨(R u91 Z926 91),Z4040,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u91 Z1578 91),Z2317,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z368,Z3384,Z368,Z368⟩,⟨(R u71 Z1153 71),Z4160,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1824,(R Z2460 u64 64)⟩,⟨⟨Z580,Z3632,Z580,Z580⟩,(R (R u91 Z1371 91) u123 123),(R u7 Z1977 7),Z2701⟩,⟨⟨Z752,Z3827,Z752,Z752⟩,Z1499,Z2194,Z2839⟩,⟨⟨Z976,Z4059,Z976,Z976⟩,Z1624,(R u42 Z2340 42),(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z421,Z3437,Z421,Z421⟩,Z1194,Z1850,(R u57 Z2499 57)⟩,⟨⟨(R Z627 u69 69),Z3671,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u124 (R u91 Z1408 91) 124),Z2017,Z2745⟩,⟨⟨(R u1 Z798 1),Z3875,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1523,Z2223,Z2859⟩,⟨⟨Z1004,Z4093,Z1004,Z1004⟩,(R u65 Z1675 65),(R Z2378 u106 106),(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z478,Z3515,Z478,Z478⟩,(R u57 Z1235 57),(R Z1900 u69 69),Z2616⟩,⟨⟨(R u70 Z670 70),Z3725,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1430,(R Z2060 u72 72),Z2781⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4020,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1550,(R u124 Z2266 124),Z2904⟩,⟨⟨(R Z1053 u69 69),Z4112,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R (R Z1744 u66 66) u106 106) u114 114),Z2396,(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3237,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1077 6),Z4127,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1751,Z2409⟩,⟨⟨Z504,Z3524,Z504,Z504⟩,(R u121 (R u91 Z1255 91) 121),(R u6 Z1915 6),Z2624⟩,⟨⟨(R u70 Z679 70),Z3743,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1450,(R u57 (R u42 Z2067 42) 57),Z2793⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4026,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1564,Z2297,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3337,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1122 7),Z4146,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1789,Z2429⟩,⟨⟨Z553,Z3602,Z553,Z553⟩,(R Z1319 u122 122),(R u70 Z1950 70),(R u124 Z2678 124)⟩,⟨⟨(R u71 Z726 71),Z3789,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1483,(R u42 Z2124 42),Z2817⟩,⟨⟨(R u91 Z935 91),Z4046,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1595,(R Z2327 u125 125),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3408,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1168,Z1831,Z2470⟩,⟨⟨Z596,Z3651,Z596,Z596⟩,Z1386,(R u71 Z1993 71),Z2712⟩,⟨⟨Z772,Z3833,Z772,Z772⟩,Z1510,Z2203,Z2845⟩,⟨⟨Z986,Z4080,Z986,Z986⟩,(R Z1637 u128 128),(R u42 Z2348 42),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨⟨(R u42 Z434 42),Z3446,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1204,Z1866,(R Z2511 u50 50)⟩,⟨⟨(R u6 Z641 6),Z3708,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1413,(R Z2033 u8 8),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z821 65),Z3880,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1530,Z2230,(R Z2880 u64 64)⟩,⟨⟨(R Z1027 u5 5),Z4098,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1684 65),Z2384,(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z3262 u123 123) u128 128),Z141,Z141⟩,⟨(R u70 Z1091 70),Z4132,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,Z2413⟩,⟨⟨(R u91 Z512 91),Z3545,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u121 Z1261 121),(R u6 Z1923 6),Z2636⟩,⟨⟨(R u7 Z695 7),Z3759,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,(R u57 Z2076 57),(R Z2802 u114 114)⟩,⟨⟨Z898,Z4031,Z898,Z898⟩,Z1569,Z2304,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3372,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u71 Z1139 71),(R (R Z4151 u50 50) u114 114),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1797 u67 67),Z2433⟩,⟨⟨Z561,Z3614,Z561,Z561⟩,(R u91 Z1353 91),(R u7 Z1962 7),(R u124 Z2682 124)⟩,⟨⟨(R u71 Z732 71),Z3803,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,(R u42 Z2141 42),Z2829⟩,⟨⟨(R Z947 u67 67),Z4051,(R Z947 u67 67),(R Z947 u67 67)⟩,(R Z1612 u64 64),Z2331,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3422,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1176,Z1837,(R Z2482 u128 128)⟩,⟨⟨Z610,Z3656,Z610,Z610⟩,(R (R Z1400 u27 27) u60 60),(R u71 Z2000 71),Z2726⟩,⟨⟨Z784,Z3840,Z784,Z784⟩,Z1514,Z2211,Z2850⟩,⟨⟨Z994,Z4084,Z994,Z994⟩,(R u1 Z1647 1),Z2359,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z450,Z3491,Z450,Z450⟩,(R Z1213 u72 72),Z1880,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z648 6),Z3715,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u124 Z1417 124),Z2042,Z2757⟩,⟨⟨(R u65 Z832 65),Z3884,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1534,(R u42 Z2238 42),(R Z2885 u64 64)⟩,⟨⟨Z1037,Z4104,Z1037,Z1037⟩,(R u42 Z1695 42),Z2388,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3319,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1099 70),Z4136,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1774,Z2418⟩,⟨⟨Z527,Z3568,Z527,Z527⟩,Z1292,(R u70 Z1935 70),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3763,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,(R u57 Z2083 57),Z2807⟩,⟨⟨Z911,Z4036,Z911,Z911⟩,(R u91 Z1573 91),Z2311,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3378,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1148 71),Z4156,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1802,(R Z2456 u64 64)⟩,⟨⟨Z577,Z3618,Z577,Z577⟩,(R u91 Z1360 91),(R u7 Z1971 7),(R u124 Z2693 124)⟩,⟨⟨Z746,Z3823,Z746,Z746⟩,Z1494,Z2191,Z2836⟩,⟨⟨Z969,(R (R Z4056 u50 50) u114 114),Z969,Z969⟩,Z1616,(R u42 Z2335 42),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3430,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1190,Z1847,(R Z2486 u128 128)⟩,⟨⟨Z619,Z3665,Z619,Z619⟩,(R u124 (R u91 Z1405 91) 124),Z2005,Z2736⟩,⟨⟨(R Z791 u72 72),Z3868,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1519,(R Z2220 u123 123),Z2856⟩,⟨⟨Z1001,Z4089,Z1001,Z1001⟩,(R u1 Z1659 1),Z2371,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3509,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,(R u57 Z1225 57),Z1890,Z2606⟩,⟨⟨(R u70 Z664 70),Z3721,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u124 Z1421 124),Z2051,Z2768⟩,⟨⟨Z845,Z4016,Z845,Z845⟩,Z1543,(R u124 Z2257 124),Z2892⟩,⟨⟨Z1045,Z4108,Z1045,Z1045⟩,Z1720,Z2393,(R (R Z3210 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3328,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1105,Z4141,Z1105,Z1105⟩,Z1780,Z2422⟩,⟨⟨Z549,Z3589,Z549,Z549⟩,Z1307,(R u70 Z1944 70),Z2653⟩,⟨⟨(R u71 Z714 71),Z3774,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1479 u125 125),(R u121 Z2107 121),Z2811⟩,⟨⟨Z928,(R (R Z4041 u50 50) u114 114),Z928,Z928⟩,(R u91 Z1579 91),Z2320,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3385,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1155 71),Z4161,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1825,(R Z2461 u64 64)⟩,⟨⟨Z584,Z3641,Z584,Z584⟩,(R (R u91 Z1372 91) u123 123),(R u7 Z1978 7),Z2703⟩,⟨⟨Z755,Z3828,Z755,Z755⟩,Z1500,Z2195,Z2840⟩,⟨⟨Z977,Z4061,Z977,Z977⟩,Z1625,(R u42 Z2341 42),(R u124 Z3098 124)⟩⟩,⟨⟨⟨Z424,Z3439,Z424,Z424⟩,Z1196,Z1851,(R u57 Z2502 57)⟩,⟨⟨(R Z628 u69 69),Z3688,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1409 91),Z2019,(R Z2747 u125 125)⟩,⟨⟨(R u1 Z802 1),Z3876,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1525,(R u42 Z2224 42),Z2860⟩,⟨⟨Z1009,Z4094,Z1009,Z1009⟩,(R u65 Z1676 65),(R Z2380 u106 106),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z481,Z3517,Z481,Z481⟩,(R u121 (R u91 Z1246 91) 121),(R Z1901 u69 69),Z2618⟩,⟨⟨(R u70 Z673 70),Z3733,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,(R Z2061 u72 72),Z2782⟩,⟨⟨Z872,Z4022,Z872,Z872⟩,(R Z1555 u27 27),(R u124 Z2268 124),(R Z2906 u128 128)⟩,⟨⟨(R Z1054 u69 69),Z4123,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R (R Z1745 u66 66) u106 106) u114 114),Z2398,(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z4128,Z1079,Z1079⟩,Z1752,Z2410⟩,⟨⟨(R u91 Z506 91),Z3530,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 (R u91 Z1257 91) 121),(R u6 Z1918 6),Z2627⟩,⟨⟨(R u7 Z688 7),Z3756,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1451,(R u57 (R u42 Z2070 42) 57),Z2794⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4027,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,(R u91 Z1565 91),Z2299,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3339,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1126 7),(R (R Z4147 u50 50) u114 114),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1794 u67 67),Z2430⟩,⟨⟨Z554,Z3606,Z554,Z554⟩,(R Z1320 u122 122),(R u70 Z1951 70),Z2679⟩,⟨⟨(R u71 Z727 71),Z3791,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1485,(R u42 Z2138 42),Z2819⟩,⟨⟨Z937,Z4047,Z937,Z937⟩,Z1599,(R Z2328 u125 125),(R u57 Z2929 57)⟩⟩,⟨⟨⟨Z391,Z3412,Z391,Z391⟩,Z1170,Z1832,Z2472⟩,⟨⟨Z599,Z3652,Z599,Z599⟩,Z1387,(R u71 Z1994 71),Z2713⟩,⟨⟨Z775,Z3835,Z775,Z775⟩,Z1511,Z2205,Z2846⟩,⟨⟨Z987,Z4081,Z987,Z987⟩,(R Z1638 u128 128),Z2353,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R u42 Z437 42),Z3462,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1207,Z1869,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z642 6),Z3710,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u124 Z1414 124),(R Z2035 u8 8),Z2753⟩,⟨⟨(R u65 Z824 65),Z3881,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1531,Z2232,(R Z2881 u64 64)⟩,⟨⟨Z1032,Z4100,Z1032,Z1032⟩,(R u65 Z1685 65),Z2385,Z3183⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z3263 u123 123) u125 125),Z161,Z161⟩,⟨(R u70 Z1093 70),(R (R Z4133 u50 50) u114 114),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1769 u3 3),Z2414⟩,⟨⟨(R u91 Z516 91),Z3563,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1269,(R u6 Z1924 6),Z2639⟩,⟨⟨(R u7 Z697 7),Z3760,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1460,(R u57 Z2078 57),(R Z2804 u114 114)⟩,⟨⟨Z899,Z4032,Z899,Z899⟩,Z1570,Z2306,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3373,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1142 71),(R (R Z4152 u50 50) u114 114),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1798 u67 67),Z2435⟩,⟨⟨Z562,Z3615,Z562,Z562⟩,(R u91 Z1354 91),(R u7 Z1965 7),Z2683⟩,⟨⟨Z735,Z3806,Z735,Z735⟩,Z1490,(R u42 Z2142 42),Z2833⟩,⟨⟨Z951,Z4053,Z951,Z951⟩,(R Z1613 u64 64),Z2332,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3424,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1178,Z1839,Z2483⟩,⟨⟨Z612,Z3658,Z612,Z612⟩,(R u91 Z1402 91),(R u71 Z2002 71),Z2729⟩,⟨⟨(R Z786 u72 72),Z3854,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1516,Z2214,Z2853⟩,⟨⟨Z998,Z4085,Z998,Z998⟩,(R u1 Z1650 1),Z2363,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z453,Z3500,Z453,Z453⟩,(R Z1215 u72 72),Z1883,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z650 6),Z3716,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1418,Z2043,Z2761⟩,⟨⟨(R u65 Z834 65),Z3885,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1536,Z2241,Z2886⟩,⟨⟨Z1039,Z4105,Z1039,Z1039⟩,(R u42 Z1698 42),Z2389,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3320,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1100 70),Z4138,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1775,Z2419⟩,⟨⟨Z528,Z3569,Z528,Z528⟩,Z1293,(R u70 Z1938 70),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z704 7),Z3764,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1476 u125 125),(R u121 Z2102 121),Z2808⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4038,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1575,Z2313,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3380,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1150 71),Z4157,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1820,(R Z2458 u64 64)⟩,⟨⟨Z578,Z3619,Z578,Z578⟩,(R u91 Z1365 91),(R u7 Z1974 7),(R Z2696 u114 114)⟩,⟨⟨Z749,Z3824,Z749,Z749⟩,Z1496,Z2192,Z2837⟩,⟨⟨Z973,Z4057,Z973,Z973⟩,Z1618,(R u42 Z2336 42),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3433,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1191,Z1848,(R Z2487 u128 128)⟩,⟨⟨Z622,Z3666,Z622,Z622⟩,(R u91 Z1406 91),Z2011,Z2738⟩,⟨⟨Z792,Z3873,Z792,Z792⟩,Z1520,(R Z2221 u123 123),Z2857⟩,⟨⟨Z1002,Z4090,Z1002,Z1002⟩,(R u65 Z1670 65),(R Z2376 u106 106),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3510,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,(R u57 Z1226 57),Z1892,Z2613⟩,⟨⟨(R u70 Z667 70),Z3722,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,Z2054,(R Z2776 u50 50)⟩,⟨⟨Z847,Z4018,Z847,Z847⟩,Z1544,Z2258,Z2897⟩,⟨⟨Z1048,Z4109,Z1048,Z1048⟩,(R (R Z1742 u66 66) u114 114),Z2394,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3331,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1110,Z4142,Z1110,Z1110⟩,Z1783,Z2424⟩,⟨⟨Z550,Z3591,Z550,Z550⟩,Z1312,(R u70 Z1946 70),Z2654⟩,⟨⟨(R u71 Z720 71),Z3784,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1480 u125 125),(R u121 Z2109 121),Z2813⟩,⟨⟨(R u91 Z929 91),Z4042,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1584,(R Z2323 u125 125),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3386,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1156 71),Z4163,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1828,Z2462⟩,⟨⟨Z587,Z3642,Z587,Z587⟩,(R (R u91 Z1373 91) u123 123),Z1979,Z2704⟩,⟨⟨Z758,Z3829,Z758,Z758⟩,Z1502,Z2197,Z2841⟩,⟨⟨Z978,Z4062,Z978,Z978⟩,Z1630,(R u42 Z2342 42),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R u42 Z425 42),Z3441,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1198,Z1852,(R u57 Z2503 57)⟩,⟨⟨Z633,Z3689,Z633,Z633⟩,(R u124 (R u91 Z1410 91) 124),Z2023,(R Z2748 u125 125)⟩,⟨⟨(R u1 Z804 1),Z3877,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1526,(R u42 Z2225 42),Z2862⟩,⟨⟨Z1013,(R (R Z4095 u50 50) u114 114),Z1013,Z1013⟩,(R u65 Z1679 65),(R Z2381 u106 106),Z3158⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),Z3519,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u121 Z1249 121),Z1905,Z2619⟩,⟨⟨(R u70 Z674 70),Z3735,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1433,(R Z2062 u72 72),Z2783⟩,⟨⟨Z873,Z4023,Z873,Z873⟩,(R u91 Z1561 91),(R u124 Z2269 124),(R Z2907 u128 128)⟩,⟨⟨Z1057,Z4124,Z1057,Z1057⟩,Z1746,Z2399,(R Z3234 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1831820 ok1831820)
