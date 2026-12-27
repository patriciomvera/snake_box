import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2475905 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3506547) (lf 1204357) (lf 1204357)) (lf 1499191) (lf 7449731147) (lf 138554371571884)) (node (node (lf 29139004497941) (lf 10201735192) (lf 29139004497941) (lf 29139004497941)) (lf 1548349) (lf 1117015867454554312) (lf 8389615707)) (node (node (lf 2214830107) (lf 116560312827956) (lf 2214830107) (lf 2214830107)) (lf 11806208975238779568160) (lf 69825498701911) (lf 3326221)) (node (node (lf 100617059377319) (lf 16912449622) (lf 100617059377319) (lf 100617059377319)) (lf 57729259987013) (lf 1612349146718330950) (lf 3342663))) (node (node (node (lf 1188972293469110281) (lf 3473789) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 35737953558581) (lf 53331750412361) (lf 139654017630382)) (node (node (lf 47832447000599) (lf 1187926) (lf 47832447000599) (lf 47832447000599)) (lf 139100906021021) (lf 120960977551514) (lf 2089087)) (node (node (lf 12684861589) (lf 125356540198966) (lf 12684861589) (lf 12684861589)) (lf 141300197728417) (lf 140202833862815) (lf 3522841)) (node (node (lf 97318121824393) (lf 139653278580836) (lf 97318121824393) (lf 97318121824393)) (lf 128106595147913) (lf 8121032807) (lf 3490133))) (node (node (node (lf 1417373) (lf 12214902838) (lf 1417373) (lf 1417373)) (lf 66524816023593) (lf 5839167571) (lf 1007699)) (node (node (lf 10330428900450345598984) (lf 98966247473176) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11732696719620923899934) (lf 68725718556749) (lf 140203706269886)) (node (node (lf 10671579287) (lf 109964048269376) (lf 10671579287) (lf 10671579287)) (lf 55531042086981) (lf 123710025212121) (lf 3375413)) (node (lf 15906250925) (lf 120410282221763) (lf 136904835916005) (lf 3342687))) (node (node (node (lf 1695919) (lf 11275395112) (lf 1695919) (lf 1695919)) (lf 101716973658265) (lf 52232641470535) (lf 25233924152)) (node (node (lf 7969822190145161560200) (lf 12483625000) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 140200551833775) (lf 123709890928797) (lf 3219847)) (node (node (lf 123705863954585) (lf 136352864600136) (lf 123705863954585) (lf 123705863954585)) (lf 8412670172895966150788) (lf 9445746397715736690848) (lf 3162431)) (node (lf 106114751783081) (lf 14832738507) (lf 1941613) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (lf 170428060852246) (lf 14027448523) (lf 1040495)) (node (node (lf 86321931657363) (lf 12080783412) (lf 86321931657363) (lf 86321931657363)) (lf 68723570810909) (lf 1794139) (lf 2072701)) (node (node (lf 4093911069) (lf 125356405981236) (lf 4093911069) (lf 4093911069)) (lf 106115691421881) (lf 69825364451415) (lf 3260687)) (node (node (lf 819750800968704134) (lf 126458467762266) (lf 819750800968704134) (lf 819750800968704134)) (lf 12101532530700077023300) (lf 131407143297191) (lf 3457353))) (node (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737953558569) (lf 5436448841) (lf 7449976937)) (node (node (lf 87421443301523) (lf 15033573472) (lf 87421443301523) (lf 87421443301523)) (lf 139101174472877) (lf 53332555817037) (lf 1720444884832075838)) (node (node (lf 1302559) (lf 139650191573046) (lf 1302559) (lf 1302559)) (lf 9445602264933595545760) (lf 1144037465621381278) (lf 3211553)) (node (node (lf 128104447402121) (lf 138555109113976) (lf 128104447402121) (lf 128104447402121)) (lf 128107668971721) (lf 66527500754985) (lf 3424599))) (node (node (node (lf 253969) (lf 14228168788) (lf 253969) (lf 253969)) (lf 101717107974313) (lf 51132995625029) (lf 2040021)) (node (node (lf 119307280507029) (lf 109961363914776) (lf 119307280507029) (lf 119307280507029)) (lf 106115691405471) (lf 105181121517887267174711324) (lf 141304358969569)) (node (node (lf 14966579351) (lf 123158187999296) (lf 14966579351) (lf 14966579351)) (lf 112713432342723) (lf 141302345490641) (lf 3506485)) (node (lf 11879702695) (lf 1679437) (lf 136904835915945) (lf 3473761))) (node (node (node (lf 270353) (lf 12886007872) (lf 270353) (lf 270353)) (lf 136902151184537) (lf 1540278906820018198) (lf 17249018073)) (node (node (lf 120407194837147) (lf 11274993704) (lf 120407194837147) (lf 120407194837147)) (lf 9371810785588483047582) (lf 9298167940976811344076) (lf 3482023)) (node (node (lf 123708011454617) (lf 119860995244116) (lf 123708011454617) (lf 123708011454617)) (lf 56630687899719) (lf 195720318353509) (lf 3350935)) (node (lf 864788446912512144) (lf 15906513101) (lf 8389501029) (lf 3441003)))) (node (node (node (node (lf 1351813) (lf 3506553) (lf 1351813) (lf 1351813)) (lf 105015777091735) (lf 13893198023) (lf 8523735119)) (node (node (lf 117108525703317) (lf 1523857) (lf 117108525703317) (lf 117108525703317)) (lf 106115557187765) (lf 104576584825608357357961242) (lf 1711436586065690684)) (node (node (lf 6241624093) (lf 139650057355316) (lf 6241624093) (lf 6241624093)) (lf 141300197744825) (lf 69825364418639) (lf 3227925)) (node (node (lf 1333122668064800809) (lf 125359358771296) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 12101532530700077006856) (lf 127558852591782) (lf 3342667))) (node (node (node (lf 630801) (lf 3506559) (lf 630801) (lf 630801)) (lf 66524279136281) (lf 114912858317001) (lf 7315726417)) (node (node (lf 819738705199775878) (lf 15436226662) (lf 819738705199775878) (lf 819738705199775878)) (lf 9298010295745849426076) (lf 51133398294557) (lf 141304358887647)) (node (node (lf 4228112411) (lf 1523798) (lf 4228112411) (lf 4228112411)) (lf 13356277955) (lf 53332689952801) (lf 3408169)) (node (lf 6789194545579406164104) (lf 8560262138234951729288) (lf 7047258153) (lf 3359067))) (node (node (node (lf 1302673) (lf 15301910628) (lf 1302673) (lf 1302673)) (lf 106115288719513) (lf 1531274456545771540) (lf 2072757)) (node (node (lf 119309428007063) (lf 123155503644696) (lf 119309428007063) (lf 119309428007063)) (lf 140200686117047) (lf 123709890977949) (lf 141304224751809)) (node (node (lf 53328528793625) (lf 138551351017536) (lf 53328528793625) (lf 53328528793625)) (lf 125907840311491) (lf 123709890896033) (lf 3424567)) (node (lf 16040452263) (lf 5436448837) (lf 128108474212521) (lf 3391845))) (node (node (node (lf 1319057) (lf 14630838362) (lf 1319057) (lf 1319057)) (lf 9150449853405299277976) (lf 123709622493337) (lf 16711884985)) (node (node (lf 102815008776339) (lf 126455112319016) (lf 102815008776339) (lf 102815008776339)) (lf 35738356260913) (lf 9298154428528259072156) (lf 3178761)) (node (node (lf 8265006124671624741008) (lf 136353669906516) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 113812943986883) (lf 15906709733) (lf 3547567)) (node (lf 1387141674337476628) (lf 8707854109071898132676) (lf 7315693645) (lf 3408241)))) (node (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (lf 101167352037526) (lf 16040714439) (lf 69826438291535)) (node (node (lf 7822230220957683957892) (lf 13422960712) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916399665325) (lf 122610245001371) (lf 17249050813)) (node (node (lf 14832345243) (lf 116560447045686) (lf 14832345243) (lf 14832345243)) (lf 106115557171377) (lf 123710025195727) (lf 3375385)) (node (node (lf 97318121824421) (lf 139653010145376) (lf 97318121824421) (lf 97318121824421)) (lf 110514274869385) (lf 7047274597) (lf 3375445))) (node (node (node (lf 1679505) (lf 1187973) (lf 1679505) (lf 1679505)) (lf 31339638497305) (lf 941365585509941392) (lf 13577299093589848621104)) (node (node (lf 18143619768341) (lf 16912621692) (lf 18143619768341) (lf 18143619768341)) (lf 69823350956087) (lf 68725987057749) (lf 140754603065566)) (node (node (lf 10805829787) (lf 15436562534) (lf 10805829787) (lf 10805829787)) (lf 1613893) (lf 1585320401457348640) (lf 3178801)) (node (lf 8560118009301034123400) (lf 6107553867) (lf 8121032777) (lf 3277149))) (node (node (node (lf 1433735) (lf 17046741118) (lf 1433735) (lf 1433735)) (lf 136901614297241) (lf 14564368533) (lf 1135043460841767092)) (node (node (lf 7969714099905612644488) (lf 138548666662936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911309471) (lf 139103053766861) (lf 1157564759124410560)) (node (node (lf 87045020344130017658339344) (lf 119860189937736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 125908377215173) (lf 9445746397716005191888) (lf 3178813)) (node (lf 4362477609) (lf 7315497029) (lf 1049465172316979368) (lf 3539301))) (node (node (node (lf 10403094675) (lf 16644104312) (lf 10403094675) (lf 10403094675)) (lf 104466222637210) (lf 136904298930377) (lf 136904835801273)) (node (node (lf 837756402579759250) (lf 100067638165556) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222010417) (lf 53332690034767) (lf 3195149)) (node (node (lf 125906229469349) (lf 15033172054) (lf 125906229469349) (lf 125906229469349)) (lf 927851487757353094) (lf 1892455) (lf 3342661)) (node (lf 1387141674337476628) (lf 6376005711) (lf 139104127590573) (lf 3359091))))) (node (node (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (lf 34638441930775) (lf 6375989319) (lf 1135037413527748780)) (node (node (lf 46732801155093) (lf 11274616849) (lf 46732801155093) (lf 46732801155093)) (lf 35738221977629) (lf 1117015867454554264) (lf 1040507)) (node (node (lf 1946378261) (lf 12080300084) (lf 1946378261) (lf 1946378261)) (lf 11806208975238779502624) (lf 53332690001951) (lf 3162383)) (node (node (lf 127005338443943) (lf 17046683734) (lf 127005338443943) (lf 127005338443943)) (lf 40136939708425) (lf 196819964190790) (lf 3375433))) (node (node (node (lf 1188989885655154697) (lf 3506557) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 31339772813353) (lf 5436465225) (lf 131407076245678)) (node (node (lf 47832447049751) (lf 14630469649) (lf 47832447049751) (lf 47832447049751)) (lf 106115557138605) (lf 122060489179290) (lf 69827243532351)) (node (node (lf 14832345237) (lf 126456051843126) (lf 14832345237) (lf 14832345237)) (lf 141300197630113) (lf 140202699612367) (lf 3195163)) (node (node (lf 128104984289447) (lf 136354877866086) (lf 128104984289447) (lf 128104984289447)) (lf 128107132035269) (lf 7047274569) (lf 3539285))) (node (node (node (lf 1679517) (lf 1523845) (lf 1679517) (lf 1679517)) (lf 66524816023577) (lf 6107603027) (lf 24831279186)) (node (node (lf 10330428900450345582600) (lf 100065759117336) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1432213955031851038) (lf 68725718556701) (lf 141304359002361)) (node (node (lf 12819095707) (lf 116561118134336) (lf 12819095707) (lf 12819095707)) (lf 1459212463857270853) (lf 141302345490653) (lf 3391797)) (node (lf 12684992677) (lf 120410416439491) (lf 128108608659657) (lf 3375457))) (node (node (node (lf 927837191354318982) (lf 12080701492) (lf 927837191354318982) (lf 927837191354318982)) (lf 136901614280857) (lf 52232641372183) (lf 206716307046456)) (node (node (lf 1269787) (lf 105564391079976) (lf 1269787) (lf 1269787)) (lf 140200551833759) (lf 139103322218701) (lf 3350935)) (node (node (lf 123708011454623) (lf 138551887888456) (lf 123708011454623) (lf 123708011454623)) (lf 8412670172896167501956) (lf 9445746396616225063072) (lf 3211583)) (node (lf 106114751766697) (lf 15906480331) (lf 893029) (lf 3506535)))) (node (node (node (node (lf 106662426886276) (lf 3424633) (lf 106662426886276) (lf 106662426886276)) (lf 1396149973103861782) (lf 14027448519) (lf 909391)) (node (node (lf 99516071190675) (lf 12214255633) (lf 99516071190675) (lf 99516071190675)) (lf 1423172670715232284) (lf 52233044189259) (lf 68727731888189)) (node (node (lf 6241394717) (lf 126455917625396) (lf 6241394717) (lf 6241394717)) (lf 106115691421873) (lf 52232909938719) (lf 3293455)) (node (node (lf 1035923583082487942) (lf 136354072559706) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 12101424440460528091144) (lf 130857454854342) (lf 3490121))) (node (node (node (lf 7379382255801213173892) (lf 3408255) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737953558553) (lf 6510223437) (lf 7449976913)) (node (node (lf 100615582834835) (lf 15301640209) (lf 100615582834835) (lf 100615582834835)) (lf 139101174472861) (lf 68725987057755) (lf 1720444884831944766)) (node (node (lf 2214846487) (lf 12886425664) (lf 2214846487) (lf 2214846487)) (lf 9445602264933595480224) (lf 1144036915530023070) (lf 3277089)) (node (node (lf 128105521160357) (lf 139654620758136) (lf 128105521160357) (lf 128105521160357)) (lf 8560262142083443769540) (lf 57731273269289) (lf 3473751))) (node (node (node (lf 647185) (lf 1089622) (lf 647185) (lf 647185)) (lf 101717107974297) (lf 46734814781461) (lf 2039989)) (node (node (lf 88520954929289) (lf 116558433779736) (lf 88520954929289) (lf 88520954929289)) (lf 140200686117051) (lf 123709890978005) (lf 141304358969537)) (node (node (lf 14966841503) (lf 125357211287616) (lf 14966841503) (lf 14966841503)) (lf 117111478853827) (lf 123710025113761) (lf 3522869)) (node (lf 12819243183) (lf 5167996997) (lf 128108608430249) (lf 3490145))) (node (node (node (lf 401425) (lf 13422878792) (lf 401425) (lf 401425)) (lf 136901614182553) (lf 1540282755446259734) (lf 17249018041)) (node (node (lf 102814874558611) (lf 119858042454056) (lf 102814874558611) (lf 102814874558611)) (lf 9371806279240076607646) (lf 8265136760400524181660) (lf 3514795)) (node (node (lf 7084274890716363292816) (lf 123159530176596) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 56630687948871) (lf 1603340847951945796) (lf 3375425)) (node (lf 864788446778294416) (lf 14832738501) (lf 7315693645) (lf 3457387)))) (node (node (node (node (lf 1613957) (lf 3539321) (lf 1613957) (lf 1613957)) (lf 105015642742935) (lf 14966972619) (lf 8523735143)) (node (node (lf 117110136316053) (lf 12885426193) (lf 117110136316053) (lf 117110136316053)) (lf 106115557187757) (lf 122610379350219) (lf 1711436586065559612)) (node (node (lf 10805813403) (lf 12483739702) (lf 10805813403) (lf 10805813403)) (lf 106115691323553) (lf 69825364418591) (lf 3277077)) (node (node (lf 1333122668064743432) (lf 126458870415456) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 114912455614661) (lf 1071984270166769830) (lf 3178833))) (node (node (node (lf 147339658625040) (lf 3539327) (lf 147339658625040) (lf 147339658625040)) (lf 35737953542185) (lf 123709085573325) (lf 7315529777)) (node (node (lf 819742003801809030) (lf 16643981329) (lf 819742003801809030) (lf 819742003801809030)) (lf 9298023808193998979228) (lf 68725718605901) (lf 141304358887615)) (node (node (lf 4228112407) (lf 14631256154) (lf 4228112407) (lf 4228112407)) (lf 13624713411) (lf 53332555735073) (lf 3424553)) (node (lf 8560118009301034123428) (lf 8560262142083443769480) (lf 66527500738633) (lf 3391835))) (node (node (node (lf 1433745) (lf 15436128358) (lf 1433745) (lf 1433745)) (lf 136902151184567) (lf 1531270608053633044) (lf 1876181)) (node (node (lf 88520954912905) (lf 125354526933016) (lf 88520954912905) (lf 88520954912905)) (lf 140200686117039) (lf 121510733455565) (lf 141304224555201)) (node (node (lf 53330676293663) (lf 139650862661696) (lf 53330676293663) (lf 53330676293663)) (lf 125908377182403) (lf 141302345474209) (lf 3473719)) (node (lf 16040583343) (lf 6241787981) (lf 136904835670185) (lf 3424613))) (node (node (node (lf 1450129) (lf 15033491552) (lf 1450129) (lf 1450129)) (lf 105016045559963) (lf 136903762026697) (lf 141303956185305)) (node (node (lf 120407194820755) (lf 136350717116456) (lf 120407194820755) (lf 120407194820755)) (lf 35738356260897) (lf 9298167940976408625308) (lf 3211529)) (node (node (lf 8265006124671490523280) (lf 138552693194836) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 127007083520195) (lf 15638241477) (lf 3178821)) (node (lf 169328817668149) (lf 1695823) (lf 8389501005) (lf 3441009)))) (node (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (lf 855785096552431766) (lf 16040845519) (lf 140203773452495)) (node (node (lf 1237015) (lf 14227767313) (lf 1237015) (lf 1237015)) (lf 103916399665309) (lf 122060556427466) (lf 141304224522429)) (node (node (lf 10805813397) (lf 12214517814) (lf 10805813397) (lf 10805813397)) (lf 141300197728441) (lf 140202833862875) (lf 3408153)) (node (node (lf 101716168335525) (lf 126459138850916) (lf 101716168335525) (lf 101716168335525)) (lf 119311039013063) (lf 66527500755045) (lf 3391829))) (node (node (node (lf 1286277) (lf 10201636888) (lf 1286277) (lf 1286277)) (lf 66524279119913) (lf 1008921229322190992) (lf 1657385143260282928)) (node (node (lf 13745439023113) (lf 17046683665) (lf 13745439023113) (lf 13745439023113)) (lf 69823350956063) (lf 53332555767837) (lf 140754603065534)) (node (node (lf 10805829783) (lf 16644522104) (lf 10805829783) (lf 10805829783)) (lf 46734412161093) (lf 12986944728738600452128) (lf 3211569)) (node (lf 8560118009301034107016) (lf 1486237360290627659) (lf 8121032745) (lf 3342685))) (node (node (node (lf 1695879) (lf 1105937) (lf 1695879) (lf 1695879)) (lf 106115288703145) (lf 14832804037) (lf 2039929)) (node (node (lf 7969822190145161576596) (lf 139648178307096) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 140200551866551) (lf 139103053766813) (lf 1157564758855778496)) (node (node (lf 87046200935750735069642768) (lf 123158724870216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 7822338331541218279556) (lf 8302034753247350751392) (lf 3195197)) (node (lf 1369129474381381648) (lf 7315628109) (lf 1117020816129196200) (lf 3359079))) (node (node (node (lf 10403111059) (lf 16912539772) (lf 10403111059) (lf 10403111059)) (lf 104466222637210) (lf 123709622395033) (lf 1153058409375531192)) (node (node (lf 981871590655615122) (lf 12483723316) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222010401) (lf 69825498701915) (lf 3244301)) (node (node (lf 810742502202318980) (lf 15301640278) (lf 810742502202318980) (lf 810742502202318980)) (lf 1035941177349128326) (lf 1612349146718330950) (lf 3162439)) (node (lf 12685090997) (lf 7449747535) (lf 138554371768524) (lf 3391859))))) (node (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 170428463513655) (lf 7449731143) (lf 1957999)) (node (node (lf 46732801187861) (lf 11275477032) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311925) (lf 1117012018828214424) (lf 8523833435)) (node (node (lf 4093878299) (lf 119858847760436) (lf 4093878299) (lf 4093878299)) (lf 11806208975238511067168) (lf 69825498701903) (lf 3211535)) (node (node (lf 127005875314855) (lf 123159932829786) (lf 127005875314855) (lf 127005875314855)) (lf 57729796874311) (lf 131407277777063) (lf 3408201))) (node (node (node (lf 1188989886728896521) (lf 3539325) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 31339772813337) (lf 6510223439) (lf 139654017433774)) (node (node (lf 1252030385236410391) (lf 14630920282) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 106115557138589) (lf 1810525) (lf 69826438225983)) (node (node (lf 14832607389) (lf 136351656640566) (lf 14832607389) (lf 14832607389)) (lf 7121298999747529801888) (lf 140202699612319) (lf 3277083)) (node (node (lf 101716168335497) (lf 138553901154406) (lf 101716168335497) (lf 101716168335497)) (lf 128107668906181) (lf 7047274537) (lf 3359063))) (node (node (node (lf 1679533) (lf 12885991488) (lf 1679533) (lf 1679533)) (lf 66524279021593) (lf 6107619411) (lf 2072825)) (node (node (lf 88520954929301) (lf 12483493912) (lf 88520954929301) (lf 88520954929301)) (lf 106115691405495) (lf 105180088500219139439820828) (lf 141304359002337)) (node (node (lf 14966579355) (lf 12885606464) (lf 14966579355) (lf 14966579355)) (lf 1459221259950293061) (lf 141302345490649) (lf 3424565)) (node (lf 15906349229) (lf 113263389532354) (lf 128108608659625) (lf 3408225))) (node (node (node (lf 1187857) (lf 12214919222) (lf 1187857) (lf 1187857)) (lf 106115288604825) (lf 1540282755446358086) (lf 206716307046456)) (node (node (lf 155033153011739) (lf 109962437656616) (lf 155033153011739) (lf 155033153011739)) (lf 7084410014100092207262) (lf 139103322218653) (lf 3416479)) (node (node (lf 106113677893785) (lf 139651399532616) (lf 106113677893785) (lf 106113677893785)) (lf 1630279) (lf 1876069) (lf 3277119)) (node (lf 797232803100295312) (lf 14027432133) (lf 1024109) (lf 3359083)))) (node (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (lf 170428463505430) (lf 14966989007) (lf 8523735143)) (node (node (lf 117108257235091) (lf 12215001142) (lf 117108257235091) (lf 117108257235091)) (lf 1423205656265465884) (lf 51133398278219) (lf 68726792364093)) (node (node (lf 4093878293) (lf 136351522422836) (lf 4093878293) (lf 4093878293)) (lf 106115691421857) (lf 69825364451407) (lf 3326223)) (node (node (lf 1035927981531652230) (lf 138553095848026) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12101532526851584983048) (lf 130857454854310) (lf 3162443))) (node (node (node (lf 7379454313395251101828) (lf 3441023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 66524816023607) (lf 6510223433) (lf 7449976881)) (node (node (lf 100615985504407) (lf 15302008932) (lf 100615985504407) (lf 100615985504407)) (lf 9298023808194401697964) (lf 51133398294605) (lf 1720444884026638398)) (node (node (lf 4228128799) (lf 13423296584) (lf 4228128799) (lf 4228128799)) (lf 9445602264933327044768) (lf 1843297) (lf 3326241)) (node (node (lf 128105521225897) (lf 139654889193596) (lf 128105521225897) (lf 128105521225897)) (lf 7969930299079227113608) (lf 8121032805) (lf 3490135))) (node (node (node (lf 647199) (lf 14630821978) (lf 647199) (lf 647199)) (lf 136901614297269) (lf 51132995510293) (lf 2072805)) (node (node (lf 101715631349911) (lf 10201251864) (lf 101715631349911) (lf 101715631349911)) (lf 106115691372719) (lf 123709890977997) (lf 141304358772929)) (node (node (lf 8191210140627843104918) (lf 126456722931776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 125907571876035) (lf 141302345490593) (lf 3359031)) (node (lf 16040468655) (lf 6241755211) (lf 136904835899593) (lf 3514795))) (node (node (node (lf 663569) (lf 14228185172) (lf 663569) (lf 663569)) (lf 9150449853405433594024) (lf 123709622493385) (lf 16712016089)) (node (node (lf 120407060603027) (lf 123156577386536) (lf 120407060603027) (lf 120407060603027)) (lf 1581121) (lf 9298167940976811344028) (lf 3547567)) (node (node (lf 8264866511433774596240) (lf 125358553464916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1468220762757857351) (lf 195720049893444) (lf 3440961)) (node (lf 1482805) (lf 15906480325) (lf 8389501005) (lf 3285391)))) (node (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (lf 104465954168998) (lf 16040714443) (lf 7449927759)) (node (node (lf 6641530511650192507012) (lf 12886089792) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115557187741) (lf 122610379350171) (lf 1711436585126035516)) (node (node (lf 10537361557) (lf 105565330604086) (lf 10537361557) (lf 10537361557)) (lf 141300197744817) (lf 105784551419033653416149022) (lf 3227927)) (node (node (lf 10920940896786848227336) (lf 136354475212896) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 119310502125765) (lf 130857387475110) (lf 3211601))) (node (node (node (lf 1286289) (lf 1106053) (lf 1286289) (lf 1286289)) (lf 35737953542169) (lf 123709085573321) (lf 1657385143260479568)) (node (node (lf 819742003734659206) (lf 16644186232) (lf 819742003734659206) (lf 819742003734659206)) (lf 1564735) (lf 68725718605853) (lf 141304358756543)) (node (node (lf 6375596055) (lf 15033909344) (lf 6375596055) (lf 6375596055)) (lf 13624729795) (lf 1585320401457348688) (lf 3457321)) (node (lf 8560081976655523119240) (lf 8560262142083443753096) (lf 66527500738601) (lf 3440987))) (node (node (node (lf 1695889) (lf 16644087928) (lf 1695889) (lf 1695889)) (lf 101717107875993) (lf 1531274456545656852) (lf 1876149)) (node (node (lf 101715094446217) (lf 126454038577176) (lf 101715094446217) (lf 101715094446217)) (lf 140200686117023) (lf 139103053766869) (lf 141303956119745)) (node (node (lf 53330676293661) (lf 116561655005256) (lf 53330676293661) (lf 53330676293661)) (lf 117111747322053) (lf 141302345441441) (lf 3506487)) (node (lf 1071961176731410598) (lf 7315529805) (lf 1117020816129425608) (lf 3457381))) (node (node (node (lf 1712273) (lf 15301927012) (lf 1712273) (lf 1712273)) (lf 104466222637210) (lf 119311307448473) (lf 141303956185273)) (node (node (lf 120409073901723) (lf 138549740404776) (lf 120409073901723) (lf 120409073901723)) (lf 35738356228129) (lf 1826911) (lf 3227913)) (node (node (lf 99517413531813) (lf 139652204838996) (lf 99517413531813) (lf 99517413531813)) (lf 127007486189767) (lf 128108474179749) (lf 3227973)) (node (lf 1387141674337476628) (lf 5436465227) (lf 68726792429645) (lf 3457393)))) (node (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 104465886920854) (lf 8781650092566125297862) (lf 140203773452463)) (node (node (lf 30238650343447) (lf 14228267092) (lf 30238650343447) (lf 30238650343447)) (lf 139100906021045) (lf 999920078253801626) (lf 16980353213)) (node (node (lf 12684894365) (lf 119858981978166) (lf 12684894365) (lf 12684894365)) (lf 106115557105825) (lf 123710025195679) (lf 3424537)) (node (node (lf 128104447402149) (lf 136354743648356) (lf 128104447402149) (lf 128104447402149)) (lf 128107132035271) (lf 57731273498697) (lf 3424597))) (node (node (node (lf 1417349) (lf 11275378728) (lf 1417349) (lf 1417349)) (lf 66524279119897) (lf 1008921229322158224) (lf 1657385142991847472)) (node (node (lf 10330428900450345598996) (lf 17046839422) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 69823216672799) (lf 68725987057741) (lf 140754602934462)) (node (node (lf 12819112095) (lf 16912957564) (lf 12819112095) (lf 12819112095)) (lf 55530505183301) (lf 1585320401457250336) (lf 3309873)) (node (lf 11879686309) (lf 113813212455107) (lf 7047028777) (lf 3162463))) (node (node (node (lf 1433759) (lf 1187975) (lf 1433759) (lf 1433759)) (lf 106115288703129) (lf 121510330671253) (lf 25233924200)) (node (node (lf 7969822186296669536392) (lf 98967321215016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 140200551866543) (lf 123709890928845) (lf 1157563659344150720)) (node (node (lf 87046201075363972919820304) (lf 125357748158536) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 8412634141899923931268) (lf 9445746397716005191840) (lf 3277117)) (node (lf 97318524526761) (lf 14027432139) (lf 1117020815994978472) (lf 3408231))) (node (node (node (lf 84672462880915) (lf 17046757502) (lf 84672462880915) (lf 84672462880915)) (lf 12617998490) (lf 136904298930329) (lf 8523849851)) (node (node (lf 981886983952629915) (lf 105565196386356) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738221944865) (lf 53332690034719) (lf 3260685)) (node (node (lf 1026919682362613892) (lf 15435874390) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1646665) (lf 196819964199015) (lf 3211591)) (node (lf 12148056213) (lf 5302214727) (lf 138554371768492) (lf 3424627))))) (node (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (lf 1396149973103861782) (lf 7449862223) (lf 909415)) (node (node (lf 1243039678521868309) (lf 12080021521) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 68723839311901) (lf 1117015867454455960) (lf 1007707)) (node (node (lf 2214830101) (lf 123157382692916) (lf 2214830101) (lf 2214830101)) (lf 11806208974138999439392) (lf 69825498701855) (lf 3244303)) (node (node (lf 127005875364007) (lf 125358956118106) (lf 127005875364007) (lf 127005875364007)) (lf 44535120453641) (lf 128108608413863) (lf 3424585))) (node (node (node (lf 110512261243017) (lf 3359103) (lf 110512261243017) (lf 110512261243017)) (lf 66524279136309) (lf 53331750395977) (lf 1144045712428351662)) (node (node (lf 1252047977422454807) (lf 15033171985) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 139101174472885) (lf 53332555817045) (lf 1720444884832075870)) (node (node (lf 8117414157133615939732) (lf 138550679928886) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9445602264933595545776) (lf 1008928926708908190) (lf 3178785)) (node (node (lf 128105521160359) (lf 139653412798566) (lf 128105521160359) (lf 128105521160359)) (lf 128106595131529) (lf 66527500755017) (lf 3408215))) (node (node (node (lf 918828892453732484) (lf 13422862408) (lf 918828892453732484) (lf 918828892453732484)) (lf 106115288719541) (lf 1744981) (lf 2040037)) (node (node (lf 101715094462613) (lf 105563317338136) (lf 101715094462613) (lf 101715094462613)) (lf 106115691405487) (lf 105181121531399715726917660) (lf 141304359002305)) (node (node (lf 12819095703) (lf 119859653066816) (lf 12819095703) (lf 12819095703)) (lf 1459221260487196741) (lf 123710025179297) (lf 3473717)) (node (lf 1062952877965025444) (lf 119860593516738) (lf 136904835915977) (lf 3440993))) (node (node (node (lf 139273) (lf 1523847) (lf 139273) (lf 139273)) (lf 136902151184553) (lf 1540282755446358038) (lf 17249018089)) (node (node (lf 102815008792731) (lf 116559507521576) (lf 102815008792731) (lf 102815008792731)) (lf 9371810785588751483038) (lf 139103053717709) (lf 3449251)) (node (node (lf 123708011454621) (lf 14227783764) (lf 123708011454621) (lf 123708011454621)) (lf 47834058006599) (lf 1603340847951945796) (lf 3309887)) (node (lf 864788446912544912) (lf 14832771277) (lf 893005) (lf 3391851)))) (node (node (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (lf 105015777091751) (lf 16040730831) (lf 7449927759)) (node (node (lf 99516339658901) (lf 1523729) (lf 99516339658901) (lf 99516339658901)) (lf 1423205656064065564) (lf 104576584825608357357961290) (lf 1711436586065690716)) (node (node (lf 6241361941) (lf 138550545711156) (lf 6241361941) (lf 6241361941)) (lf 106115691389089) (lf 69825364451359) (lf 3195157)) (node (node (lf 1384489) (lf 139652607492186) (lf 1384489) (lf 1384489)) (lf 12101532530700077023240) (lf 1071984270166769830) (lf 3195211))) (node (node (node (lf 237585) (lf 3473791) (lf 237585) (lf 237585)) (lf 66524279136297) (lf 101553310987325458780586000) (lf 7449747505)) (node (node (lf 711652314142883974) (lf 15435874321) (lf 711652314142883974) (lf 711652314142883974)) (lf 9298023808194401697948) (lf 68725718605909) (lf 14093884496544365527102)) (node (node (lf 6375612447) (lf 14228602964) (lf 6375612447) (lf 6375612447)) (lf 9445602263833815416992) (lf 53332690051153) (lf 3375401)) (node (lf 128104984289417) (lf 8560226109437932765320) (lf 7047258185) (lf 3539287))) (node (node (node (lf 148439304486928) (lf 15033475168) (lf 148439304486928) (lf 148439304486928)) (lf 106115288719529) (lf 1531274456545771588) (lf 2072789)) (node (node (lf 119307817394327) (lf 119856968712216) (lf 119307817394327) (lf 119307817394327)) (lf 106115691372703) (lf 139103322218715) (lf 141304224751841)) (node (node (lf 1318945) (lf 136352327729216) (lf 1318945) (lf 1318945)) (lf 117111747289283) (lf 141302345474265) (lf 3408183)) (node (lf 12819226791) (lf 7315497035) (lf 136904835899561) (lf 3375461))) (node (node (node (lf 1187977) (lf 1106006) (lf 1187977) (lf 1187977)) (lf 9150418326558640242840) (lf 136904298930389) (lf 16712016057)) (node (node (lf 120409073885339) (lf 125355600674856) (lf 120409073885339) (lf 120409073885339)) (lf 35738356260921) (lf 9298167940976811278492) (lf 3383707)) (node (node (lf 8265006124671624773776) (lf 126458065109076) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1468229558850879559) (lf 195720318328900) (lf 3522881)) (node (lf 33538930286613) (lf 15906611405) (lf 8389501029) (lf 3375473)))) (node (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (lf 104465954168982) (lf 14966972615) (lf 8523735119)) (node (node (lf 7822122132367603810436) (lf 13422362641) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 139101174472891) (lf 121510733373595) (lf 17249050845)) (node (node (lf 12684861595) (lf 109963377180726) (lf 12684861595) (lf 12684861595)) (lf 141300197744801) (lf 105785658228184424664121374) (lf 3277079)) (node (node (lf 10920940896786848227336) (lf 138553498501216) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 128106595147973) (lf 1908841) (lf 3342673))) (node (node (node (lf 1417361) (lf 1089553) (lf 1417361) (lf 1417361)) (lf 66524816023605) (lf 123709085556937) (lf 1657385143260479536)) (node (node (lf 1253401) (lf 16912449553) (lf 1253401) (lf 1253401)) (lf 35738356211743) (lf 53332555767885) (lf 140203773386943)) (node (node (lf 6375858207) (lf 15302344804) (lf 6375858207) (lf 6375858207)) (lf 111063963566275) (lf 12986944728738600452128) (lf 3522857)) (node (lf 8560118005452542083208) (lf 1663051) (lf 57731139051561) (lf 3195229))) (node (node (node (lf 1302663) (lf 16912523388) (lf 1302663) (lf 1302663)) (lf 136901614297257) (lf 14832836821) (lf 1745077)) (node (node (lf 6789122479188201341064) (lf 136349643374616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015911309487) (lf 121510733455517) (lf 1157564759124410592)) (node (node (lf 53330676293657) (lf 13422477384) (lf 53330676293657) (lf 53330676293657)) (lf 125907840344261) (lf 141302345375905) (lf 3522871)) (node (lf 1450033) (lf 6241755205) (lf 1117020816129425576) (lf 3506533))) (node (node (node (lf 10134659219) (lf 15436144742) (lf 10134659219) (lf 10134659219)) (lf 12752224443) (lf 136903762026649) (lf 141303956054201)) (node (node (lf 120409073868947) (lf 139649252048936) (lf 120409073868947) (lf 120409073868947)) (lf 35738356162593) (lf 53332690034775) (lf 3178765)) (node (node (lf 125905692598437) (lf 14630469718) (lf 125905692598437) (lf 125905692598437)) (lf 127007486173379) (lf 1062977070777794724) (lf 3260741)) (node (lf 169328549208084) (lf 5436465223) (lf 139104127590605) (lf 3482023)))) (node (node (node (node (lf 40134926082057) (lf 3441021) (lf 40134926082057) (lf 40134926082057)) (lf 1515577) (lf 1712209) (lf 139654017630414)) (node (node (lf 47830836387863) (lf 704529) (lf 47830836387863) (lf 47830836387863)) (lf 139100906021037) (lf 122060556427418) (lf 1153060608667254972)) (node (node (lf 14832378013) (lf 123157516910646) (lf 14832378013) (lf 14832378013)) (lf 141300197728433) (lf 140202833862863) (lf 3490073)) (node (node (lf 101716705222823) (lf 138553766936676) (lf 101716705222823) (lf 101716705222823)) (lf 114912455614601) (lf 57731273498665) (lf 3473749))) (node (node (node (lf 1679493) (lf 12080685108) (lf 1679493) (lf 1679493)) (lf 35737953443865) (lf 1008921229187940496) (lf 1657384043480219696)) (node (node (lf 10330428896601853558792) (lf 92369177608216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1432179870104207390) (lf 68725987057693) (lf 1153061708313116862)) (node (node (lf 14966595743) (lf 17047175294) (lf 14966595743) (lf 14966595743)) (lf 55531042054213) (lf 1585320401323032608) (lf 3326257)) (node (lf 12685025453) (lf 120410416455883) (lf 66527500509225) (lf 3318163))) (node (node (node (lf 1695903) (lf 10201653272) (lf 1695903) (lf 1695903)) (lf 136902151184565) (lf 990910679573102740) (lf 206716307046456)) (node (node (lf 7969822190145161576584) (lf 100066832859176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 140200551866527) (lf 139103322218709) (lf 3187075)) (node (node (lf 106113677910169) (lf 126457259802696) (lf 106113677910169) (lf 106113677910169)) (lf 8412670170696942895236) (lf 9445746397716005126304) (lf 3309885)) (node (lf 106114751783085) (lf 13758980293) (lf 1630370142700273738) (lf 3424615))) (node (node (node (lf 1220629) (lf 10200743953) (lf 1220629) (lf 1220629)) (lf 12752216218) (lf 136903761928345) (lf 1024123)) (node (node (lf 1286173) (lf 109963242962996) (lf 1286173) (lf 1286173)) (lf 11806208975238779568176) (lf 53332690001999) (lf 3293453)) (node (node (lf 1026919682631049348) (lf 16643981398) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 44535120453701) (lf 196819561537606) (lf 3227975)) (node (lf 846777897163456660) (lf 6375989323) (lf 130307430383788) (lf 3473779))))))
set_option maxRecDepth 524288 in
private def p2475905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cc445a8b47113211ec450888108822d3c5acc65d16af201c5aac6ef0ff31fe43214b53967e22325a6c65d01062d344084b4f917219fc5a88655111217945a74b518b5a22b25a7c68f0106208c5a6ca6f08a12d1e2dc8b469697207c5a4c6e7101619825a3c67f166b179459a8b4711592cc622b889d007200d4450844116612d1e32388b5168b1a3c5a1c81b0dca2d06404865c967f0b441964b3d8596224259dc2850d252ce64f58662966f020c0fa4b358cfe17a419f8b338ace27343e94b3188ae227425286450c8e13cc45c88ad08f217a444c8b2f8b5e2cb619f8b2b8ace1f542274b29810608e40fb478d902a1e32157c33307be0d82156c2af00820ab2593c24f164b06140dc4a77855629da591c24f04292c8635c86bd05aa27b258fc3eb06c12c7658e88e50b62257258ec5bd0b5e23ba58dc239003e030a4ffc9ff12be16dc47849ff8b3a167c47244db89b627fa58cc2d10d792c5e132816901bd2c561ba858a962708dc3304b11943e1972587c1b9039a1632586c82d16172a8432e47898fee1e22584c8070cbd2c1e27b8538960b299c4044b038dd62042580c2b90d511abe3e7860d0dde209c3574a018dde280257fc68f15fb297440c4afb8dde1f6c2bf4af98a022bde15c86aa95eb29242324af3901a1ea2578ca0908c92bbe41487a495db07640cb4aeb947e1f3a574c04f057e2b9e38487ed0ec91d6e40b875a95cb1684571c3690af52ace1fc8ab28f7b20543de4ae183c20c92386c7c10dc7013c371870c95bf10b429e4add95961a9a56dc7db10521e0a56cc44509ee124256bc7a30e9607c256ac79b103a1f12569c6190d4d2b4607b827e8e6f1bb439b4733901a1cca565ca5d0f9d07e60fc8acb0d251cbe397857e959f14143564acd85a229ea565c9cb0e892b264e5879c958f18342bd4ac586d215fa561c2c5042d2b060c2858c957f0b6c13c4abd8a021aaa55dc61b0d712ae652e87c2956f073c0314ab58dce1f1a501ca03104d2ace1fd86a68eb31d641464ab1903a1d0a557ca5d0d512ab640e87d09557030c554c811154f1f3438f4aa58c26160a551c74d10521daa550c6e710152a7e405880d0ed92a7635584070d512a6e14b82789533085c18d8278952f119420286a6952b18443534a93853a09e2548ca1b0afd2a3e22084528e6b093410b46e98dd21cd2546c6430e8220a43fc4a8b8bf2011a544c693150f2024542c81d10352a0e4f7874095030b2c4ef4a7f8dca1f7253ec4fb0d5529ee1238216949b293439a4a798996127a3a5c6ed0e9529de154804694eb2024539c81d0e8607da538c249043129be37587a094db114c3eac7d50fee1e7a535c1f70f421f343a44a698f0a299e40e879a94cb28443a34a638c1a1994530c6a914bf201c52ec829104d296e2bd8a59947e201a52bc63d14ab202c40687f294a712ac3494a51901e1992527c789149b1fdc4074a4b86b20ed23c5c6eb0f1529263d4880d10591dfe402877e948f091c5214a458b86164250eca1d0e85290e153832e9483093410c4a3f90521f6a51ec33f0ad928ee2f9803294731a1c2218642946f0f2c1dd8345146b1e3440a877293db10644f64a338c3a10640314a318bd2177a517c5e913b6177c516c819144320a43f249f9882a27b60e9806293b322a4439884f0d0e1a0c4c2899913b227e45168a2f01ee126c36089ed144128be13e8a2d13b21a1c4c2849f145a27e4341899904e61b02516c687130a1a0c4cc88731152281416e89f90cfe265c35d8a2b8d3209da514c6071325289e110859903b228962be81910e5f1f6c414872e93f319fc4cb86831332289435b82770c9a19144c889f9132928964ec868313321a1c4c288a910e628945138a20944b27643438985144a289e20a849a944b1a0c4cc867f132e1af436389490d86265413b827f0cfe265c14e8907046e0a0434189990d0e2614454887301ea018c30e899313ea270a511c29f04ed288616f82dd00c528662d0857c93b319fc4cb8687130a1364454884f09b6011c14f8277143219fc4cb8687130a1364454884f09b6011c14f8683133221cc16582df05ba25240318a0504fa03dc439884f001619fc4cb868313321a5c35c861b083219343288645066e26444838995135e0ce42f182370ace276450fc7d1143b20744044a1b8fee1f8250cc67f132e1a1c4c284d91152213c26d8047053e125c13e4a1780fe07da50ac0f7093d284e164827894231ba43ea4a0f8142081a506c33f089d282e23384511413280c3d24a078836126a502c5250a46018a501c6ef0f3128063d2846493ff136402349fd8e0a27ee01986e18dc21be24fcc2810cfe265c14b829d1292241c11b89f5137d27de303857c93eb20244f9c6e50e8607ca4f8c205100e27be414874c93db0f0c00549e7809e10bc4f3870293d7201c37787db0af927a616e827693cf20543c949e586ca11924f1c5ad0ad127863ed857a93bf0a4413c49dd8bde276e142869093b31914330899493af0cfc4ad49d586e2274e1e1833693a31b844e7c705009d273634789cb8dce207a4e4c829100d271e12a80de938b0d942bf49c38b42197a4e0c1850b2126fe2d6865e937b168432e49bb8b42242a4dcc237122926de12088de936b16844b749b39362245411b88f89363089c11688fc935f26bc4ce8599134526be2d685a11335) (q (ReplayFast.packedGroup 6 0x22a429484f30d8e2254594caf11102037c06c821f00fe2fe2578c24302ae198429c8ab5956a202a375c8a1113a01bc50580710dd6037c440844109ea129401c80350c96191444488b909e613c4041851b179222f43cc867d0dde1e944138bf5111a085c15a86aa94d70a0434946eb9416228444e84f5094a01c4037821f0c962224375888101b201fc44e8a6b11411e865788bc88dd7192c444844101062f243cc87a10dde1bac3d2874917ea223412b8b29110930461b283ac981f192c4444c058142055c2338c038f4a1bbc3e1853894d729ac5e44bb38c8a22d2505c09b113a228422084f5094a01c40378c051112282c45a846718061e9403f80830dde22044038bb301c1282e44e84a509ea3014444809b1142110460788810106282a607c07100de00d441c8c0f0156096404c80e0981f026c44e88a1088201c4037805110ba223405a807701c2087c604c2090eaa1bac3d68466980b30146048c0b8c9622d2604c09b1142110403a807100de014442e84670f4a1bbc3cc8807089e0ce460580b301c2087c1308c0898170ce46038009015622046058899067e303632a88ac97ff09145ff4c0b80ea01bc02a885d076a0eb42cb837b16da198a604c663110a165c2df83b51131301e038806f00a2217405780b504960382602c09b114201fc601c44114153006577880697ff16fc3314bfd8b76198a5fdcba711192fe65e48b87970e1e6a5fbc6610bc6203c5088b6897eb02842334bf387662262581c7ad1606198a5f8c79901421bbc3d2846697bf0284041846717be07d25f7c1d90c6d2fb614081f297d712942af4be98a36157a5f3c441089d2f962168be389ee14d25f0c07300de095c5924bdf95de1d025eec6050d4d2f6e1b283ae97b3135424d4add8bc6182456e856897af2b2c2b44bd58ad22f4e5aa87ce97a3181435c4bcf916a2f362d68bcb973219725e4c44108a12f1e01983bb0f1a1bda5bbc07300de087c1188b76978b16b45e1cb110ad12f062d68b608edf0f1425141f183e22e1c3a146ed8dda1dba5dfc369158d2ef628086a69777028444049cb93961f4a5dcc42d0c692ede216863e976b166c32e4bb3843e19825d8c2b516d60caa5d7c33d0acd2eb633f8bab8bd21a422f5c5eb0682159a5d4c74d10521c625d3c2db11212e962f185ad0acd0e0e2348383017d27f64fe804e974702842344ba1814208224f0c82913c12e460a982b706092a3e0398071046e089c5a988948dbf020c54746978dbe1a5c5c88894973f198c5cec8070dde1f6c5cdc6130af92e4632288b50c9a22b42d6864d115a2e6432888890c8a2e4445a4b9990121b943e88b978bc615a25cac6050af92e4611b86648d2f1b7c34b8b6b852e22425a8c9f50cc52cf637b80328d2f1a5c36f4b3189ea157a4e4c8810fcb020c0fb46978d2e1f9432688ad0ca2222432288b5167a272459847e58d061f9259ec07300de19742cb85b50b3622144588b27111a089c3304b3196622cf430488bc9663209c15a86a90fcb2cf445e46978c9a22b432288b500e601c419583250d2e1b4c363821f115222f434185e30c12198440386ef0fca209c2ef86a7076e13d427d8b6a8dbf019445c867f166222a45a8889d0ca6195c45688890bd22e4440388090dde1b94413881b0d1e1a4425e84bf05020a14019889511221bdc36f870304ee19fc03282b5059622f435486ab0c2e141c0274b9380e601c410f8227064a0b144464b918cae222432988ad0c9222d432e85b3113211d45b7888096a32cc445488b90cfe01cc03784b916a2191c32a88b511122e2444a8b7f171f19743308597044e08ec5c6c88d110a2c9c5c5c5a111612dfe33f8b7e971308dc5a58b3a970f1b945c2c8090cc12e0e40f86e70e8a07d25c0cb7f0cc127364e6880a96ff20245bec6e510362dee2f2868e96f316e432e4b77837206144464b51966222a445c84b90cfe22b42f48b51116a192c444868f103e1b9c3ce87d316ee22642d78b6696ef11fc450888116eb11045b9c08308a12d4645c88ad0bd22cc445484b90cfe1a3c40d86e510122d4432e4b6d8b9609144424b698b662d9e19f8566966322845b68b3116c7194c44e4b3196d22cc433488b516ce2d8a5b8c6a70066144428989d193a21be25b3c441088e2db432a8889166219a445a847b11022d9c5b7c23d0cc12db65b48b310cd22d4445a4b6b893622925b3c89d10121b943cd8743116a22e40f6823d010619642288b670d1a07c25b4cb310cd222d432e88090dca1f4445c8b47115a17945b3c65511122024372881b100e1bbc413867f0d220a04142889511221b3445e86090d522d9615a8276966322e459888b50c92192c323847908fa227444488ad1142226444085e9067e11042d78083166b29b42b34b3191422cd45a886551112194c44e8597166201d4038855f09ea01bc22085b9113211ec440823d0106198440388090dde1b943d2879b08ca114c1b28339075d2d8e2dc8898966b22e459a889d0ca6195c23888ad111222042f4823d16c3198c5afc80916bb1b943e88568966b2cc403a80710abe13d445c867f166a12bc452851b117a197440386ef104e2d3e30486a6966b228433f8b4f110211ec59a889896b70da42324b4f88822d3432e88891012195437288ad0fa22d1e2f48568966322e433f8039006a129422b889d09e6) (ReplayFast.packedGroup 6 0x20244058807103a2034414879b10361ecc41687a509221a9c355846508ce1014099804f0e0a205c39186f90206227426f88b90d1e1a4c0828a3a82072f2408180e48f6b307c45e8cb10a9e22942528c5b09be2274523888108f6226410f8685088a01cc0388c69101a1ed441684910d56038c15a832d112a08dc505888898d31e743d4880b089e11941c0865c948f090c118823d112a2234523888898b7087c658854f006a00e425288b909e211c463488810486225260fc8a5088a32c42a780350072307c62d84f108e222041218b5396a6225262dc54f043e2a3c444807100de129426f8bf9113a223462d88950486220423d88990b7219744048807103a20a43cd87a51792119c03f8cb38136035a60fccb1114a11142528661101220743cd8cb309be22745e4844f183e11ec44c833f0c9a22b260fcc1f113932ce4528445100e20a43d28809103a1ecc40d8cb1006a00e425288b909e21a0423886930922220414080e317ea32644464cb1806a00e422b84ea995f0da4656c4650f561fdc3f0857a9957165c32e4ab9957214e25bbc24516ee2212654c5a71161329e3638b18961320a45844ca58f9a1d5410347cb8f9a1f2a651c22d19432dfc33046e58dca206c64fc67f16f5323e00480f70edd32161d688989907110445046eb8142228201bc6eb006e317632488b4983b0b6c13b4c0798ee32425ddc605171f179431b4b8d8c82119a373c6e70e8a07ca578c21f04d22eec1034abf90321bbe377874d04111506365807300e20b44129832c806f3214028885d15e2225401b8541157e223456680af00f62e3a55fc8a1191e22e457888950a8222045c688070dde1e9440586e7103e13d42528abf17e92e3e16889df11212e36039806f0cc2197411882450b2e2e3254ccc071109150601b8af1112a1bac27a84a500e201bc049825d01c2150423a8c82806f222401b8af1112a32142528c8f11722e3c40486e51036224416586eb00e601c42658543114a0cac3408a6a806f2bc444a8c85094a323c45c8889171e2024372881b183a202c37387c70e86201c37787a5114213d402a80511152149c62b8539092a226401b888d15322afe3208b7a9533228437584f500ea01c4037846708ca2fd404d8365110211d462e80d8806f22e44448891006e09444408abf05021a4c3208467017207d201bc2d1117201cc0388037006a0cb454c8324983b22245c788090dca206c40386ef0f4a2bc444a8c8f1172228464284f5094a01cc038805500a200dc01a821f044e2a3c44685430d6a149c192849515330a0415886931532190404d8466971f2bc444a807300de2e3a603cb2711612bc664f881b0dca20245788b1311112bc664f881b0dca202464286eb09ea129460e851b1152315c57886611132220423a8c06983b327c40d86e51012323c3758039006a13bc2a08661180f08b41218c1d111a22040558093180d327e64788b9094a2dec6478c9d8cfe22e264dc67f1675326655f8890992f2024372881b192b19fc3474c9395de1f0a648c67f0d25323e375805500a2135426f8526991b15fc645cc870fb932263d38c878dca1fec3214c858dd601540288529099614aa641c8a918ae2262640c60d0d4d31fe4df8c7d8bde273263dca3f103131e641686e70ea2082263bc8250e9607ca63ac63518e7209c638c8290fdd31be3478c6d988a2062635c09301c131a633e807300e20cb419782b505021aac633cafd0d25319657e86a698c7311c32f4c618a721a4c62fca850f89317622e83ac98b701cc03886c7167d3166303857a98af16e46208c3e98ab0ad41024c538bc618fa628c637189f181435d4c4d93d61972625c2f30a71312632e8c47900e3116377882718871a0c5a74c41956a197261fc42d0a6929fe321857d14fe1fea61ec2b915ee30ee1028c39905a30de4068750986b15f4619c82d186320343ef4c2f96aa1e625c3cb8708a130b634287f897f301cc038821f045a290c44a4b2984861982523c07300e2291a505ca9311211bae27a84a500aa014459488bd0a5214ac2a084cf092a282c3758bf9117222d444a867d183a198440388090dde1b94413881b0d561a4c15a828104f22242594c039006a2ca4279851b09e1308611686609653308434b8b2898571eb43e6875498531e9c40e87fa984f1e6c37287c50a7130962208369067e308e2328a09089d304e58986610cba222410f8241045a165c442888d037606e40bc81851825308644e88a1094a01c4037854114161bac5fc88b5112a307433088090dca1e6c5e4807f01b2307e44080830ca2222260ec07100de087c1218c1981be2202609c8b10b3622b25fccbf9113a228437588b5141613d42528c131102306460dc07300de19743308597043e08f41228889110a2ddc0dd88b102f22ed44564c19888201cc038880710121bbc37287a50f362fd45e4888d010622241238c17865a3056162889096532fe444e88a10dd622d4505844109ea129402a8051115214a45948895182622045a98661100e202437786e50f4a1e6c5fa8bc9111a020c566888896a701cc038821f04622d4a609c44100ea01c403780df01b2099410f807f110a2f243cc879b0dde1b943d2880908ca198c1b285970b7e2fca594c07100de2ca25fcc89d11421bac45a8a0b09ea1294038806f00aa014401c80350a86))) (q (q (ReplayFast.packedGroup 6 0x25c41138d8d8cbe362e37788069b1318346c3c67d0bde18dc34881d705020c9a6c2cd491735360e1b28d769b0304e4089816c9aff009c0b4847b01bd296652c865c9afb18346264d7b867235de20f83ac9a932d743ee47e19a92093c10a818512de1f846b4cd7b12e135263f089710c8e35dc1278ac3042a06144b787e112e2227443681811ad225d44b38d491afa25b45cd87dd103a206c6bf867b019e1914057897300f619f42f7827905021a426bfc96d113a21b41278ac3042a06043f089711ad225d40d1832705020a5c4b98bab8cfa2eaa6bec24f15861f844b88215030a25bc09d8d771af716646bcc64712d935de4b3824f15861f844b8889d10da08540c08d6912ea06144b78d49065a0ca40eb8281052e18344b986470cfa25b46bac5ef1ab935261278d491ae720b46a2c60d1a8935c6638857c9adf18d4638cc710fb535b63068c6f98de2e6a6b5c5991a8935a63658d609acf0a4414a80988fc31f844b34d658c2625ba6b0c6bb0d7a106c0a480628fc3093c10a8185136a35844ba824f042a06144b781811586026c32e880f100e1fdc41487e10f4a35940a0827e9acb21b444e80631aca2e565ca86c09acb13d429184671ac711144b44d61849e08540c2896f0c26093c10a818512de26d46264b8d900e20a43d2880b101a20b45c686a69abf0d341d84d5d8c6e356e3488d59950a1fc26abc21f044e240414883249aab239c0c1896f1aa7199468dc80f196b1fdc3038cb48bfb013c68d86f08bf717ec02285fc9aa308dc1138943058a24626a7c67f0d2135360ed804f1a361ce23bdc8150ef5352e63d857c9a931b4436a86cb12e625ac4ba867d177a2af430682b512de351e0c282149a8b20343ef857c9a8716c45f74d41808601042ff4d3f8b4e0da432e8c0108d534f640f87c7097e1a4c08485389a770af469cc5130d5534de16c89ec9a6b27d43304d3389c613940234d3189fe14f4697c3f708c934b621686070b4634ae2f286348e2f166c38b865e9a530b3c05682169657110c5954d2786fe14d255bc019156d349616e86ba9a470cfc4964a0d88862832690c33f0fa9347e17186bc94730cfc51c856714221ffa68ccd190ad1347643c806290ef21dc429800a9a3720543814d1994ca07ca68bc3690b3a2baa68ac33307892bae2bd8aeb0acd30a63218c2908c9343e36086b905961b725e5c827116a22b42d68827179622d2548c3651a1d1c5e548880e814b013c05287090fda1c5a689c7a51052201c32e4d11902a1c0c02747d5889e1f542b64d0f813611a2686c2db0439342e3118d069a1302e45e44d078d861ae2682c81d1036334633f8cd0977b19f45de4d038cfa1a3a680c1d90c7d321603a806f06ca0da46424ced8b32159a5f9c5a31589209e4508827116200dc03a806f006a00e425286450c92191c45c84f3115a340445e8d030a9e199c2cc8ced06ca0da45f94d039a0222f432388ad0c962224324889d00ea01c42b0847d08f2220444c808306d216745e4879910521f6c5634d0180ea01c436486970ac1332e2398cca99ff17bc19f8cfb8d1e2b24227479d901a1e72413c8a10206129441385970b82171c45688990bc633ec26a889d08822cb267ec7d50acd33ee2f184a5117219fc67a48278d2e1914413803700ea01c401a80390ac219242794827904e33e6324889c904f191445c85e5007219fc01a84a5088e13cc34786c90daa208440c88bd112a1fdc41486090fea209c35482b9111a2f8444281d90c6e16c467bc647115933d62d78cd699e720343e9471d901a1c72678c6e5105533be2cf856c99db19f42f78ac718f61a3a675c80d0f0d33a6162827699cf30dc1034ce58ee21d5a671c2b5065533862d68b9699bf182466ec6830d51336e14b827690bb20e442e800a998719f45a24b678bde2d9a65bcb7f138530b640e8c2c98270cfc45644ef801201ec3b74103806e01d403880350072229408184ef09d613c42b08cb719861b4c45e8c131169336650d87aa999b1a1c3fc4b0994be1a9a3fccb090ff12bc657888a0976301cc0388bb089df193c2774c6f98661a9a277cccd0206229401b807500e200d401c84a509de158466c8c6f1169336666688ad0b5a22e425288a50d0217bc5a24c6f914222e434088ad0d9222f42f7850918dd335e3478cd5903e334e40687d30ad133462f4868e999f2a1c32f427580f609d2666c0350072193432984f0999717345254c2d90361a3a609c895114201cc0378c13088a30b2581cb0308c9332632e8c2d900e20a46164cc78c1231d46214a4b80ea01bc5254cc58fee1fd2661c6cf0ac133061b4842d071132fe0708880997b16e465dc65d19732c142274cb78d8a158265ac7e10af9040e08188a0996320243324ca595ae114262dc5af172d2e9e306836914b72bd43534103820622d401c8035196211bc32284f0948702841158bf5057232943d6425f80e601c412f8a428ff727bc3cc4103914a32c42a78037006a00e40818509117a296c27887fb111a2a3e5d386bc8ff7229428488bd151e1984404881d0ff6316a634c47b1131316e4528687088a190a5fcc4630afd2a3e10f8a8f17f22222383c707009d307e40e87fb1471296e65884a508da137c45c8a0b8f3622623daca5b0cb91e6e2dc87239686327a081ccb1114a111403284a5183e22f434287b50cc2) (ReplayFast.packedGroup 6 0x35143f94dcd8fbe2e6a6e5c80b101a207c6e24d559aaa09e2370c6910c6a1f6c14484290dc11bfe01987bf0dfd3726284844508c93556078800a9a571e944b880b112aa1b1c366897312d6197440787f70fea35542168d2a9aab1f8448c87a512e202c44aa865d101620343e3842d031e21b444e86c109ea315c29e84ab029e25a450281e11aae35540ea4dc78cfe37162f286909a5718146954db3895625a26c4c65512011f6e0ed86368f4b099c6d9864512e636244ba87db0fc224644b380b112aa191c33d896d0c9617bc4808dc51b8e25ac23e88cb014208943d282769b8f10b463a8bbc9b8b36246c64dc18fea1fdc3e44d899b66259c13380b112aa191c4b686bb0d7a106c302889d0c8a25cc4368dc50bde25bc30e80630cfe04fc6e047db84ce36cc322897312ce02c44aa85cf0b9225b44b783691b8a25d456387dd0fb62074414881b0fde36226e2c3690c8a25cc2f786bb0d7a18142bd87db10521fbc31a84f506d210b44b58cad0a36358a6d9c9670162255436586d10daa25d44b9896b085a36cc5de882f0fee1fd46954c2b814208941048c2b08d5370e54287a68f0f20343c3838e8fa720343e987df0ace0dfc5634dc1865a0ca40eb82811ab9356e6ad86349b7f33c46214dbd897a1a3a6ddc6351b73334c3f94db38d963636304897481631f8448c80b1043e099c1328971119636344b34db18a02144402787090e061fb440a872b0de2009405f80c1010205726d0c19f0b21363e33e86909b1b02846c64d618956327a370c0330dc21cea3bac8050ee914ce01986f9102e1cec0ed40b18fc224644b380b1119602842998655120208943238d8d12e11e961408d8e816321240588d6712d6009c3f089190a66195448085d112ce21b444e864712e2089c33188091016201c40e880d10521d0c41687a51afe07840f18d611b4205940af804700c60d5c21883af06ca0dd420c896f0d7625d430685011b6136861948a17050201fc0fa4d7f97da0c9a6b3c0271ace35fa299c96d01621f8448c8967113a21246d988cb014236ec0eb81e30a6625c411886631012203c40e87f710361fd46dc89751b4218246c3863712e617843d4c2971a661a7a299c1e103ae1f8448c8967014202c41be886d113a174c33d864508f225cc4b585ef0a6625d435d86bd0c0a13d4502863712d21fcc222880d0f52119a6ddc9671b6602c46dac7e11232232c19382911202089414080a11b1d36ce4b680b112ce36d40eb81e11b6e25c46b08d7f12d61974407880b0fee20343fa882d1b6636e635d86050bc618da6b0c0b11b6e009c4b3886d113a212404d8d6112ea36846b3c47b02d203846b383289b6f174c23f867a9b6b02c43f0832705220a4c013886d109205fc0dd81b10b96174c4b7818d12e2074432e86bb173a25d26d7c079022a026250bc02701ad279e0a783248e230a0413b40b18fc224644b380b10e22279c4b6864712e2197440388290e9a202440e87430caa24041138323142e36a65d088ca942f24040138a1701ad279e38881e103ae1f8448c896706fa226c6d789710cba203c40587f7101a1fd44168db5119602841188da912ea368429686d312e617bc33e8c7f0c7e34ec1e98ab313cd36863048da09b531b346d4896a9b6b259c05887111b5e25c432e880b101a20b40f081d71afe25ac6d48db39b2225d26d8c6a70c8211926d7c1d70d961b4436a897512e625ac2f786091b5b2ef46d2cc730c6d14ce050867d03ae063c44d864b12020894104874f0ea6369440e87f710361fd434785330c7d36ae013847f01bd36a640787f70fea202440e881b10da227436389730bde18dc30286c1140a25a46cec68115bb12ac34747118fc2246456e865512021c4414083210c8e36726c7c1f315060822388c7e112322b7432a89010ba2259c44d889d10920c940a7864712e2089c32e8809100e204440e88290f9a1d0c3a6871f1b1e06ec0bb81f303ee082408680a11196021c0b28711008e20141e486fb8df600ca6d2c0a10a0219f43a6875710521dc43e18719106614f40608d3b084a17f40124d9d92e2355c5a84d938fc224644b688490d9636744ba88cb0cfa17bc1128c770d212b764b680b10fc224644b38add12e219746c989750cba201c414874d101620344168da51196028411882089b4b35fc6d1c96b1b2314046214add92ce1b2c36886d512ea25cc4b5867d0a022b744b64d8f803a009c46580a10462030255fc027076902c63f0891901621954480809b0c8e363a3e8c281016717946218afd0d2102c6058831f10da1f8413a8da3016902c64b68d910fa225d4058897112ea21b43f08abf12e619f442485ef0dae3694059813b0cba0c9440482811b4f207440d86909b4b009c23d816901c20c946b3c0771acd2afe14b832504ea04ec05a40b192da026c3f0891910da212436889730cfa17bc6ce88cb016202cc03d813b13be0c944808281044a2afc3484d9d804e06ec325817f038609da3e8c6cb12e21f4432e4d918136259c2e585d312de36446ce89749b47050413c4d9192e218346d0865d0da636426cecd9d12e136864b8896b0a02367e5c6865c9b3b1b1c4b98d9b8bde2f0a2a6c54d0649366621b855a9b2f183c573c04f15ce0b0a6cacd8104f11f46404881d0fa225b43638b4712e5364e3638d9192e62d7e2f78b5e9b1f)) (q (ReplayFast.packedGroup 6 0x191c4b68d951872166405882cb12ea183415a867d0fa61aa26d0c37f0c6936562f78c398c8a25ca3faca5f0cc11d0e058874312e20b2c4ba82c512320ad43fa8d870c12206e10287f7987233723facd9512d91be62f7867d0b5a063c44d86090d5220ac417881d0fee206c3fa868f0df20f4c31a4d958e8602c41658975056a25c42d686091ad32c3466e47438c8e1d0a503c0b1059636324e8c67d103e20b44e886a88fb718246ef47438daa25ac05882cb12ea1b444b9867d0e8621b444e82c70592018c15a896d0bde1f6c4fcc9550b5e10b43048c750d511f8630486348fb719f42e482b510da22741ba8967157a20ac40e881b0d1e129425589690b1627e450346f98bde1a3c348811100661be440b873b0fb51d0e05882c512320b2c4ba82b50e8625c43f0896d1acf361c4b789b50c1a197c6aacd5510151f4e6e7882d0fa618d23f0c96f01620b2c4ba860d0e8625c415a87e11aab20346a6c82d19b91f862cd8dcc8e9b18342cd86511202089c32f880b101a20b46f186ac8e8725bc05882cb12ea0ad436889730c1a19f4354882d101a1f7c3828d788e3f089450747058b322e6a058c70512aa02c46ea870512aa1d0c05847058e0a25b43238d4c8e0b359c38f831903c20a44480829712e635546b4874d0e0a02c42cb87e1123221b444e85ad12e219ec23c896b1bbe25d430d86bd00c6364e0a2827e8fd71fdc3f54d679aaa369c6a6c71f052224043f0891912e2089c6eb4a058cfe17944f3c9e70cc11c7e424889d10da02c42cb8d690e3e35340f08a051b41353644e886d0e9a35a46aa832b1a9a02c42cb8d930fc21c1438f821f1b61353630e8d948e3f227405885971ad235546c989710e9a1c143f0891910da2124193832903c216b44b68d870caa24046ca89751a9a359c38f4d4d913a21b43a68d691aaa0ca419381e11b2a25d43f089190162165c6c989710b5a25b46c387050c9a35344b94d958c36018c09f86bc9b27099c194867b1b6e11e46ca4d5584ee0c7c6c987e1123235544b84d9384ee0a5c4b9829112020c7c18d82810162165c3238d929b6325d412d890104ca1c7e465891912e20df4176818f1136259c050866110222e343e685130e3e36c26f1c50112cd378601380e09bbf11fc4b388cb177a02841128c789baf0a041488d35120136d640986608e9b02c46da89550e9a37562dc89709b6b227442480b10b2e21b46b4858d0b16060c1ba837300c6002c078827e9a9b25ac6a689709b4f099c6db8db512cd35a6058896f136a35a26c4c78d07753536330880b101a20b46a64d87844e36223a2c80d0e8935fe28489689aaf20243f3c81d0fcd35561408291064224046ab8d349a9b2ef44b347a585023712382c6050e0a1e9251dc11306511e9635d8d8c8e0b18143d2831f0e0928161ba83731aa91e9605886290c0a1e941408297064225cc6c680b10b2e1f8448c886d113a1b2c4b889b51aae1b042c68183140a25a4330868113cf369c40447a58c0a1c163828d8c8e9b25543a1c5af1af11c16058859710da22743658971136a16e44aa86c10b1a162c0c1837500c6051413c46e1888a259a058c7a512e202c44aa870504ca232c12d89010fc224645b7880b101a20b440787f70fea087c3a682ed031e226c6f186e112e6226c6218cdd026e1d0c2f1864d12d91d0e31b863508463532370cb6f10162034416880f0fee1fd4404881d0e86206c33e86e093a319f43d4c6111bc2374c4e88dd68e0b377c4b587a512e21d344f387e1123202c44aa889b113a21246c38901044e197c404880f101620743fb880d10361d0c3fa882d1bc635fc0eb81e30c7a18dc21185e10f52089c33e86a9057a013c38288170df2375451d4d7f8fc224643d289711b0e2404113865f101220743a189e71afd361e3d289710e9a279c32a896d0cba2024407881d0fee206c3fa86091b0e19444b94ddf8fc224643d289710162255432e880b101a20b43e3880f0fee1fd4404881d10361d344f3889b085a377c4808de30c6a18f40eb8327065a0a5c0a789730a7a14146f04de38c121d326f0c67d1ba6376c37b4ddf8e9a279c148832703ae313e304863c8e9b1e944b889750e9a279c3f089190f4a25c46f08901044e197c404880f103a1fdc3a187f51bbe25ac6bf81d703c622744248c4f0c6e17842f287a98f5225ca6efc0b112aa1e944b887e11232279c6ef8de11202089c32f880917db20743a18bec9bbf0c9c19481d7029e377a6f0c7a512e2279c058895510da227414889df064e0ca409c81d703c2053c0318ddf12d6147c35e4ddf885a1974407880b0fee20343fa87c70c7a14f430284f50d7d37761a383909bb712fc6ecc2890d25375e348868f051212f40194dd3857a1c0e28386aa8def274451d46e18d520af43708d2b14761bdc37c8815102e1c0c39d804f03b6108c31e4d2b81020a240fa49e78f4a25c44f3874d84ca232c3f0891904b624045b7880710521d3410f8ba112cd279e3f089190f4a25c4058895505da063c44d8d2b12ea259c32e8809101e202c40e87f7101a206c3a187f50f8e20b46e989e70da625cc33e8d3b0d4e144402787050e06205c40a86f90e721f6c2f78a3b12da195448082271bab0a246e8869293cf25d44b586d7085a140414b863d0a7a075c4f34dd39a5636326e8c10f03e935566aa80629b9f) (ReplayFast.packedGroup 6 0x2bd45694e258a0a3892718c60d121538be2808e1e9c5b1d1c5088e089c57021437d86f50046064a714c4411305389e508856888ab34444e78b3d1c160d0422a4e25956614d2711c60d129938866d586349c3f11042334e1d88821c2a70dc08503e9386600380050031385e00f83909c2b17c421586349c27104c40d4e11838605ea707c60d132538360eb863c9c1712ec25b89fa8897112c2b64a6594ca07da704c5b71479331e2f1842d198d381e21687e09c0b22bc4fe4e039612197a254c4a9084f109c29a4e01847619826ffc1d905fd1dee3bd87729bfb10b46fb4dfb888237a26fccad5089d28065008806949329243534df78b8217344af4df58c2637ce643882b0d4d37c62e0858a9bdf0d4c19b4ded8136085a6f5c06d00d214f2452c97b09ee261a080c8a5000e00143db40e5825604040724de9990e20aa6f3c1591bcb1bf43954de3920a13dc4814ddf894e2f226ebc72702b137566ea8241046e23726eac8e3047623f26e7cdcf045e08ec47c4dcf91ba089c46f4dcd8d0a24ca6e0cdc11b9a261428489789b9b13ec28089769b8326644c184f7131d36de4ca84ab131536c62068417076536be2d888e29b5710ac6d3c42513f9365e40688290fda20746108a8717593656050846a9b0f361c46f82451185361e118822f117d3606206843c9acf105c1bd4c09981217a44d04d558c0e177a68cc14501f130262b389a0954717a42b34a9b8ace1fb2531c05b00ae14a243ec67d127d21ee0a480ae90f31904604487586960eb2439c149016921c62d885bb133900b6037802c90df21bc46f822b117d21be11f8229118521b6340893290d71edc255881490d3003c009845e90cf010c07c4865803600642ca486395460bfa430c935095624ca42fc53b1b8218fa42dc59f1a31215e2d08a62909b1664563400b9096002a41cc84910b520a64228828903b210440e481790ae205a40ac84f1029203642a880c900b21644024803908e200a400c83f10011ffe41d87fe8fdb21443f647cd907a1f323dfc8430f7d1ede42687b6906b0b1454d40639072018a3b4c8370ed100560068014805b00340164029801a00a2015c00d0055008e03380228043019c010402580ce0092031c83500c5001e0038062800b0014031400b90de002a42dc86d001520a6434800a903b2194005481790f6002a40ac8730015203643c800a900b21f4005480390d6002a400c86300151ffe42f800a8fdb21d400547cd90c2002a3dfc86700151ede438800a8ed3216c005405980b2002a02bc0570015006e00d800a803300640054015802a002a02dc05b0015005e00b800a80671da4019473f8ed21cfa396c7690e59013e3df804e8e031fb438046fd8fda1bf23bbc7ed0eed1c5640287148deb201437a47b3902e1eda3c7c8170f1d1c3e40b870e8ec320543b0470b901a1c2a3d8c81d0f651dc641487b08e431dc439047ad8f9a1eb2321c8030c851ff640086428e171ff432147098ffe190a027c70b009d1c06384804e80671c0401946fd8dfa00ca6a8c60d1b2d33d62f78cf4965b16745964b678b462d9a590c01b164128be33f8a2e95cb181c5724d4d84d636da69bc01b1a6d34a61358daa9a2b09446944ce78b3e15a2519c01b14650566034815882bb01a40ae415b80d2056a0edc06b03b510be036842e987719f44ed4c398cfa1aa2518c67f1461097e368825e97c317245f04b1f80262c7a21ec07508790dee00d837a86f3006c1bc435f80260d7a016c015005910fe03a843e887701d421d443980ea10e204ac00f0129025e00780968133003c04c41e580e607920f4c07303d107ae03981ea82d701c40b5417180e205c2014c015005105ce038817280570054015416d80e205b24f6c01b13d902be00b80ae831300640c440b5802e02d21adc01306b5079e03981e682df01c40b7418d803206320c5c01903150d86009836086bb004c1ae436380260d8a0bfc01102fd05f6008817c82f700440bd4a0780e236024fcc00f1b5d206e1ef8d14855f004c157480b824a13cc3edc04505651d5e01380de8ea319843a6c80b101a18246a646f9988e1982058c0b1058a24641658975056a1be410f8265119618243a8880d105a1d323a1c6090e991be63a1897101620b1448c82cb12ea0ad437c89730c121944480822718761d3615a8cdc8df325c405882c512320b2c4ba82b505da281c37c896d1b0e206a3a1c74d0e8602c41628919059625d415a86470b921914325896d0cf625cc4808d950cfa1f6c4b5847d1196259c11280a1040e1d5c3b8883313a3182435447db92e619f44b682b50fb627e23e9cc730d511d463a882070142259a3a6c96f01620b2c4ba860d0e860ad43e989710e9a25ac4e8821f1aaa270a4e8c9b512de02c416589750c1a0ad44e8897319ba20b4406880b13863544328890093a302c416589750c1a0b1448c82b50cfa1aa46e7882d101a202c4e18d510462361c48088cb12da0a440b485ef065e1f7e0eb86368e9b25bc3e9897101620b2c4ba82c512320ad43ef897313a21d344b649d181620b2c4ba82c512320ad46b347df81620b2c4ba860d058a246415a867d0d5220b440687df1016270c3828d8712d91f4e3a180b1058a24641658975056a226c13387d312aa36dc2e98967119619ec05086450c9611e44b9890112d627441128ce68fa7)))) (q (q (ReplayFast.packedGroup 6 0x44288f7110ed3cfe4288003000218143208f3f0d623d6441c86490c9e203432d8003000221dc4288599001a004440b8f77107a06d40d885d5043e099412d8c7f0cb21294434846d007605b4195828113cd3dde1178f6f93d62ff279fc00d0006000400886bd0d9a1b1c3658817101a3dcc63f821f045e3dba3efc60500060004031841b082a186c43b87df1e7e000c0008877007a00fc7bb860110863dfe1658cda9eef004c0018001002215dc7bb8f7d8c9a205a7bbc5970cfe3db279fc00300023ddc40685a11e7e1b3436388171ee6352c64f4f3f8076000479f4f7b85961af27bcc7b7088a212a7bbc03b00021b2c79f47df80c6106c3ef8f7710a93cfe35e8f3f059603e27bbc6cb1e0a1af23efc0630006000442885e30c3621dc2cc8841031a105420d86051e0a1f7c35e800300021b1c40b867f1ee13dd614882768fbf003400180010022190435e86cd0d8e205c7b98c7f0d1e087c1178821107a33143ef81b09ee7000c00084a5093621aa79fc0030002128c79f87b69ee316647b64f6f836220f27b6c60714fd3dae0e681e49e57026c7954f69847a3aa2567c611159d3d9e007800d02d211ec06c4109860a042417f4f658d8a1ae27b1c3d107a62f9a7b0cf5f0602042c0838bc89ebf04440868bc89ebb20443e5880f198a18f417b853e9eb7035c41d4f598882212a52dc51114b53d5e41b844101422fd41038ec308d13d560c181e103a93d4e28d86bc9ea318740314f4f885a14fa7a6c181059a086a7a5c9f10cc13cf633e8e250d4e1aac33e88370d4a34f479e85389e9311143408c869e8f27bc1024f45857208127a1c59b16713d063438e6c96c316d45b04f3f888a002a79ec12d13f93cee33e8b3a96c308ec5b04f3982d20cb279bcb9b10ed3cd610288409e6711040054f318b6a2d82797c52100c53bc67778ef102dd3cb604d814f01ad3cae70f884a9e53127c3db4f278dd20642716ce2d03ed3c9601e800d002206dc0dd81c903cd3c8e65388589e431ba478fc1d903213c762cb86d50d92211442c867d1e3717bc78cccd513b53c5e2e388529e2b2144789c52f10ed2cd619f8b3497bf11045ef4f118b620764669876d05fd30f63428c3c9e1f30bc5ba4f0d81c2037409d816e9e17004c006803f1ccb0ec473283b49e13055c6138b749e0f017c3114f058596210a781c6cb10513c0616586cb0d793bfe1428cd50d293bf62f788509df72d5440c4ef98ffe28262208bf514122dca77bcdfb15f13bd620984a09de7003c006815f015a035a2a3c14305c905ce0b9816b0a8e3bc609e86bc9ddf04fc0b74eed88d23bae66c857e8c8733943214ee98886129c5b94ee78882020c53384529dcb0a140f947fb84121fec2294ee38882020c56b84529dc30cc41bd4edf8fba15f2673c59919ce216c3e78285147e27bc2be8209040a04cc6a84edd8c6a3b6e52a865e9db307642dd863c9daf16c430485671dab350c769caad0fe12f4e5e98b969da31a44347828707a63a2a767c3cb06853b3619f84431d972f4c2b34ec993b224d2763c8a9000a20526d0c49f094604941f080468a5f17bc2cc860d0a5e35242bd452f8b3217bc6dc867d0c1a3b1c35384031b421aa409b85990bde2a2c31a8d110dc61e4c3c08ec90ace2844410868f07a614bc2174ec988060f441b68501085d3b1e2cc8ec18bde2f5a6d0c60d0b3219f42f78ec10d4e20b44178cf3198a36842b34ec186d2227c76085991d8b17bc6dc4ec393f63afa760c60d0b3219f42f7863508520dfc2b387cf1422297441086a90d1e1a4475f811113f53afe2018ebd826e273a75dc18504ae06da75cc5d1004e0ec275bc5b50cbd3ad600380169d6705a40704eb18a1a2b4a757cb550e8207da756c44309213aae0b483289d53020c5b78a1d943a07d252dc61106ce296a753c5ad11dd3a9639087ae9af319246bc4ea38c8e22aa750c1bf03c93a7e2f78634949b29340ca4e9d82d2157259bc235166d3a6e22088e69d330e5c198835c9d2f16c45cb45158e1a145274ac33508220de2749c55d0ac6103421c4e91974a3a3e5658c42951701b4035863c8bef17dc5454e8d8256057201bce8d00e201d401b85629d1b01c403a85609d1710bc01987969d13178c2b34e87895a113a742c23b0466253a741c42d187e109c29e84bf1ccd3a063e38d3d084e2cf2684caf30f3a342470f4e7f98be1a3a73ec33307be0d7273dc9fb02a6273a73cc6f50df539be73783889cef110c2274e7580fe0372739c5f30c69279622089e49ce3076c31f4dab80da36aa737caef0f0539b62228c869cd7026c70f4e6988821192733c15113f93996205843a9cbf397c24d4de58a7214d4095815908563792731c42d187e042c29e4e618852179c31a438d803e0e3272fc14509411cae0ac87010e5539760c385949cb7026c05f4e59822a01e404a4e57810e07da72ace0b139d394e1ed89fa9ca310841b3838e9c9f14e429a815907aa3792726c889000a001c4004db3897236ca6ebcd11020e375a725cafd0d553926099812d01810e2e21083670715391e09b84ff139d391626286fd0f71390e41187cb0a71109e25e84269c83272c3484e3b93f638ec4e74e3f8c26268a71ec4210a7938ee2828e25156612f46f3853c9c730d642bb4e37825a14e271acc8b0e092a5e2888a969c6710142324af58a22) (q (ReplayFast.packedGroup 6 0xc24388550c9620043ef885910823cdc50888210cfa17bc34784b918fa213c782883a9e6f121c42a87df10b23cdc41d8f0b108e0cfc2f785af0acd3c1623e8f049e1711fc7828f0b1e2f14bc78b4f3790820004001848710aa192c4008c7d810608940fb800300023e943a0461797061a42243c8430fbe2164007800300020044243883f052207fc32a821f04b621443e685b50cbe203c50d86171e6d1e560c485948c2f1f7c42c80010006121c41f8651102e00440078843052207fc10f825b0f9a195442885b50cbe201c52e867d0cb609dc15a82c705921aa40c480630c0a16342ca83750bb9121e0018001090e1f342dd88410fbe21640018001044e197c4078a1b1e6e004442087df10b2000c00084870f9a31f442880131f02205c32988490c2e15dc113867d0cbe201c52e89ef1e2a203c3c4880915622a1441b85c3108e3d5c35486a7193e12e426084c31d861e544fd868d139e07d4559844d07113d5e3ef860910b1185e113867d0cbe201c52e89ef1e2a20245428837000600042f0868f094a130425784c3167a1edc7ab86171a213d5e41b8003007e1a9c27a8d1109360fcc1e24795906e27ec3ca867d0cbe201c52e89ef1e2a203c6628f931dba3d5c559842e9f2720dc7d44f81800600043e68f9518fb31f42da82270cbe20245568ab103ee07cc798810d05da20dc7b3c28d0ebe1bfc1ec856c9e2b0af410381350d5531f62da8f150cfa089c63e4f15844e16d432f8809156207cc3468f30890f2104113865b0fbe216417688371f2619f47d08f151ece213c25e84bf0cc2201c4088a5d0f96374c71d884f0002000c25c8839094a004c007845f016e121a7b3cfa10fbe21647c988411ece3e04428865310821f7c42c8f93044e1984404867d10923ec64258fa78882321a7c0c2270cc220245568f15108e16cc7c08a3d10913e061138661100e27bc001800108e23e027b3cf15108e063c176800300023ebc3ff82270cc2201c4f78f6710122ac46958a5d101e331441b8fa710a2194c42484c11d5227ec3468f571f5318444e74fa78b72089c330880713de3d9c4048ab11a5629744078cc5106e17bc7ab8611139e34444fd873907a639c27b3c2bd013a081a7abc5b90cfa20dc3538c390c6a04dc211842913f93c56252800300023e9c7ab8f670b96174478a4f67844e004c006800300020ec41b2800b1f523d9c7d64faf84ca2b9a7d6c6611f5730042344f67813602847b3883a9f53004c00780030002110422f88389eaf089c001800108f611b433087ff1096212440384c1098627bc5778f569f4f12941138013001e000c000884f097220e4329845f10a211d44df87ff1096201c05086ee9f4b27bc10480a100153e867c987df10b2210433e82271f42211c2dc8fa396fe197a7d0cc7f10a21a2401e8013007e00442e886010aed3e7e63d8b9a98fb31f432f444b8896321a7c9c00300023e4c40b4f9d90123e6e55887e49f331f944244f978b5a3e527c9c841044e3e4c4df8f958c9a21427c9c841044e201c4f78843052e21045b282049f2300040018f8f8c9e20e27c4cc870e9e0812782c26915cd3be6001800108fa11e442587ff108e0cfc7714eb389821a3a541ca8303e92b9e007800d1d651f7e782800100063e2440b8ae709ea1f7c42086bb0d9a1b2c427880d109621cc421867f0006000477c88390cae194c4008851044e17bc38889e69df3003c0068003000212e413b832106360a4406b8ef910013e362d6865c94d729ac13c4f898fbe1b1c7c44f8b8efe0dba7c4cf050d753e0e4f8865e95cf1f7c5734f5b861e157271bc5031c6d3cfe051846695cf3c1436047df90821f7c573883f0006000479f880d05aa3d6c35e814513be210a7bcc29110853d6e41f800300021b1c40b865510a23cce2d68d9a9c9f1bf43ae828a95cf000c000800b10821f7c7998ae69b6b12e464f4ae78006000479f880d044e2b9c6728db495cf000c0008f3f101a089c16a812905da00ec007800d007e3d6c41d815f15ce1af427a85210a4a052406b82650f9a393c40b864d0c9e214427585b50cc620245568ab10ad207cc2f082810d3d393e00080030f6e213c41b886b0d021984404881115422a143e58d3d1c9e1a3a573c15f044e0b54350800300021b3436386b1109e205c3308809100e1ec45778ae708ce026c0a680e30f7e03d43db886b0d021242573c15f044e04a41768003000213dc27f87b715ce026c0a680f510852b9e41b8ae7040d3d6e00180011e7e203411382d502521a8417688370142081c7ad86bd0d9a1984427880715de2fd427f8ae69eb713d45fa87ad10222dba79fc2d50006000436586bd09ea14842928149027e212c79f87ff0c8a192c3248817100221244358a0897a716c45e94f3f801e003413480d69e67000c00087df05aa3ccc42086bd0d96203436388170d9a190402f800f001a00fc42584450f6e0f142f284a31ee61a3c09c8141103e2a84330821f04623d6a783c05d1e0d3cce00180010a4a3de23efc841000600043ef861d1e7e3e0c3298f3310913e1e50d880f13853e162d08b389edb16947b64f838006000443b8f830caa191c6438801101a202411389c29f03082442580a10ffd3cfe42087df05a618740e681d1000600fc03083c510a2178c79f8f811f07000c000867f102e3dfc3df4f818006) (ReplayFast.packedGroup 6 0x203432988490c9a205c32a8801050a08dc17f81d9107a0c040a78087001e003422083691f5a026c754883b04aa035a754c6531092000c0008647101a195440082370c9a3aa440b4fcf9f92021a7cbcf970d213f3633f89da9f930b144214f978002000c1408f969f8f0b8417180629f8b05ac2b04eed90960da42208eec9f87073c0c54fc184b202ba7d2c0cf015d3e3e0e8818a9e9f07641428d5c9e6b1b2c7924f2f84a205a41924f2d810e0b6c4214ef19586210a659cd1b0cb92e664248847001e00344258485090211041b48169196611a2598c5ad168d2be60508e1e8e33053c598448785022eb2043c0010006121c38c87bf056a021c41f86510c96195440b87111b2d27d6220880910e719fc64347198e3221ca420c51f1e5d1c66043883f090e2114420822d0e3121ce043883f1e6a339440986610e33192c42a470f895e1a04349469d888612bc228438b814627f2043c84b13ea213c0438859090e211442082b90442081461b882d0d062be21a3c1d9085a18f2043c48703da27d400080030f7e021c1a3800f0e3220ec006838b01ae19c406c438b810e00040f68487007a00ec05a8873028e3e947e086bc868f00f401d816f027a04e47e18ef0810f000400187bf108227d438c883b090e211411081ed007a00ec007800d101a1984403881313de1bb40438347056a0e2c41c869d1f92036234ec0870002000c1c5883910d2121c0f6803d00763e9434e82b2871700040018487108a203442082210cc2201c4f782091096110400080030f7e121c42289f5109e203442082210cc2201c4f788130dda021c1a38fb710221f2c5778719107620dc007800d013603641c5814f1a62395429c4347908227d438c883b090e2114110803b001e0034103809b17320362043c841109627d442780030002203424388450442198440887cb100e2bbc38c883b03da021c4248347031e09b43878487108a2104110884b13ea213c33088091562386c40389ef1f6e20443e58a670002000c3df8837139e382c4fd8f63040a08241c585348e1f1104007800d09fe34c47968e1e868f20f42438845108208840018001101a198440389ef040a27d40438481090e211442082211096213c0018001101a19844248441100e20443e58aef0f7e0ad41a3838b08ca0d943878877000600044068f4b8cc2391e4078a1b0eef16844fb470f909e004c0068003007e00042e583af083e14d425387b70e1e14942918f5100c6164e0c185928e1f1b0430d843a87170ad4330880f1436000c00084f509ee118c3db838b10a61b047a8842181ea09fa1c5c5830c0a1b021a3c487108a3f1442040879082121c422884b13ea213c0018001101a0884330880713de3edc38c883b08ea211c7a58fc7088e198440887cb101e1e244048ab1106e1c3c3798e47139e00842108f8f1ca20e2c29a80870b660f5c3898777068d1c3e223870f1e9e021e0aa82f3010e07d27a7c70f088e000c0008f4f010e07d41428fcb8c9e205a7a7c28303ea043c7a74fc783da121c0c7826d0002000c3df8f4b056a27d438c883b007a00ec007800d1f8e026c06b8fc982de04e413c864f05653f1e00080031082203424388451f8b08846c586609e97000c0008f4b10192e660a7816f027a04e45cc4fa9850605547d44f4b9082121c42282211e952e66243884510820884001800117320c027e1c2791f831b0c1594fbf880615ea7d0c22118ed3d4630d8f509f1308847c44b9985023e8253ac1d305d127d6000800300162e6432280030002205c33f8487108a0a1453a8849088227d27dec4a50ab93eee14282210dce20b27dcc28505fd3ede11082b71f6b028c1034e1b8506386a7d4c661153e0c025ccc71910762e6423d884714ea21240018001101a2104243884504421984000800310122ac47d48817155a193442885b314793ece288836708c93ea624388451f0221027d2c003000202d40a081471f4309e43df4b998006000440688410e3220ec243884503da00f401d800f001a2e64428864d102e0acc1428c2110261bb47d080d9016a05040a3827910853e862438845108208840018001029e0c0415a8f9784ee1efa5ccc1ed14ea000c000880d0aca19647cb8841090e21141108a8d9732198253ac7191076000c000844708e23e4440b886909961edc3408445090e211414289f59082088454681f28e3321040008003090e21141108719101a27d4420864f1092020c24388450442000c0008719101a29d45944ea9850a3aa24fac817050a27d45b74f95950e30827c0c2211dc91c664208487108a088400180011f02213c38c88171e6e3e4e1428083097207d43a4874514de207c228864116753e3e27f8e3c8e330004001800b1f02213c00180011f1e21040508487108a055c11088370106110405e871b0e32299c4f78aef16ea081c70f8469096e12ec76143838106110477181f50e821d245778aa707052b5e0418ad716e93e06420884b0142121c42282210006000432286470c92205c4288849050a020c77c8bdf03ea13d43a0874913de29bc553820716ea02f415c84a5029e2164364855c8fbf17bc34a44878006000424388550fbe3d5e322881697e3110c5ba850917e138b60418e2c8fbf0004001848710aa1f7c79bc64910711f7e24388550fbe191c4284c7d817e2ea410447df8002))) (q (q (ReplayFast.packedGroup 6 0x85c15a8acf08a93c2e3248f0a9f5f0b6c35d4f79857627f2795c6850a121aaa785c00300023c2c4064f2381a2033442880870cca2ed42da88531a8e20f2785c0cd10a200040018657100221145898809150a3bb632788171dd70a145d64ea9888a13dc2334d77810e00ec067816f027a085a068c0030002034441c8649101a195c4008d77046e21126bbc0030002034441c8649101a195c400823d107603344288eed10ee166c5da880f143615fc6bb84751d52211a6bbc0cd10a2000c00080d1107219244068eed10ee166c5da880f1436087c32b8801047620f4006823d107615fc1b288110f963bac4278013001e0384434814f109612941b4853f1aee200a776c21f0006000406888390c92203432b8801047620f40438fcf1a8d3bae2388fae97333bac23241a3819a214400180010da21b2c40b852f10b10346068881f15e630c45508f2310aa068c5cc821f000600047ee8fbd10b220f47ea8ebb0ba621dc776884697333f3c5cc41a38002000c068881f15423c8c42a864b100230c457980cd10a21ffc11c8235107a20a475d81a31ef221da068c0cd10a2000c00080d110aa192c4008f0b0fba3cac42c8fdb0ffe08e47ec4fdb9e56216478587dd0f4e034442a80871fba3f245ccc0010006087c3258801010e00ec007800d108a08cc41e8fdb17313f760008003043e192c4008087019a214410b809b109638bc4278f05108a08cc7ecc83d1d763ec638288769e573c2c3d380010006087c06888550c9620047958845046608d441e883b1d7621dc7d88fd51dda174c4014fb1810e00ec007800d05c62e6410980d71fb203725ccc03d001a00445cc4eed819a21442ce8087042e026c7764f2b9e161e9c10f80d110aa021c16886cb042e026c7d8884a8347021c10f82d1042a085c36580010006192c40087ff047220f47ea81a3065a04ec0574f0b8002000c10f80d110aa192c40080871e162164795882905a21b2c10b8fe10ffe08e441e8fdd02921af27f0c087043e000c0008f2b10520b4410a86cb1de63f7435d8f519ea23e3a7efc08705a2085c365803d0cf6033c35d8f6b06593f76043821f00060004795882905a2085436581810d7a1aec20d80629e57299c0008003043e192c40080cd10a208cc11a883d10763cac79a867b1a9a191423e8847102e213c425833f1faf12e45f34f0b8002000c10f80d110aa192c40080870076003c00680111e163f5c4228233046a20f441d8f2b036e3f6e10980d701ba04f47ecc47d02dd3f5e7e78f0b8002000c06888550c9620047eb87cd046608e4414883b1eae2ab406688511e1638244234fd7810e034442a821f019a214400180011a8e21dc2978f569fab087c04382170136212c79a8fb09f7b087c043821701360004001864b100208cc11c882910763c14427884b1c5e21643658fb19f2e387a7d6c59714793e5e27a86bc9e5703344288aad0b2e174c51e88469d77021c00680110b923aea068cf2301a22022791c21f019a2144043800d00222ed44298f23107a061465581b69e47033442884878b6a1972068c0cd10a2087c00780030002004424380d1109e201c577821f010e3ec47e48641000600047918873102d3c8e0438f971e56212c27a85011e453e5e10b80869ef31c1442c4f2985a2351a068c0d1100d3aa60018001153f0da400540d195de087c043800f0006000400880d110a63aa47948d470f9a08ec54f4f299f9e3aa610f8087007a00340088845048220f40c28d4717333f440d840d1819a214410f800f0006000400880d1090f211411b883f0ca207fc243881681a3196c223821f001e000c000801101a21ffc11e8a9f907e3de40ff40d195ce11ec5cc40cd810e000c00086550c8e194c400880d10922a7c06680d1043e08dc11d823d042e20a441e883b0136061442588770882168432e8809100e2a145778ea91e5611a442c850106d2213c401847b15cd034600180010c8e203432688170cc2202454280d110b219f454f80030002193440b85e51f2d034600180010c8e203432688170cc2202454280d09d530004001864d102e034664f865310920004001864d102e129425c84af109e1edc28d8fac819b2a7c00180010c8e203432688170ca6212432a8801010e087410a809b043e3aa442c884b0cc220244038a67150a2bbc70f84f50a023ca442780af04a2034406688450db23ef479d4fd3825a04bc3554fad953e1b04001803f09363dce20a83c49d53000c0008647101a2a7c0438215043e3aa443b89c3100e2bbc4078cc51012299c10e809b0ca62124009800d109611047d68e1f06ca0da427a88030d82181479480af04a2034412a8845075a1f3420f8ed89e53000c00086531092193440b86551002021c05681410ffe020c5ba869d094a3ca2754ca9f010e085410f821d0136000c0008647101a193440b86531092195401f884b088219847d68809100e0d945428aef0b22165470f85c51ea2186c27a83c5015a1af464f8f730d9a09c254fc2b500060004323880d0c9a205c32a88011d523f3c4228237050a3f4c3e681d917fa2a7c17f4fd3807a3f44043800d00223c9410781b49fa3072c0f34ea9856a000c00080871d523f244144ea98b2e000c0008647101a193440b8655100208dc142865f10261bb417f81d9107a17142e88877108e002c00180010c8e) (ReplayFast.packedGroup 6 0x3440668851100209c40418a730f0a0e34401847900750e362cf8369067e0e3201dc0d1007e211400180010f9a20043ff808314e61fc40078271019a21442cf857903b200ec20f863d0c7e181430685ef10b2205c28d8d06807700ec009800d00060ed41d6867506f6359c02f8fc4906b132c434846f08e21c5e32b82708c5b33bc6bb8e2b14e5115614389fc8347175c1d84063819a3bf201fc0cd10a2000c000800f010e094c40680d1049e1f347988bb5101e286c374859b000600043e6857d0c5a064201ec51115a5004650d8704801f003c04380030002068c008885905a2085c10a803d08aa2034791880715de20d401f86bb0d7a05247a8403f810e0b4406880cd10a2004c0068003007e0004366806310ee062c38b806106ca2102031c84f010e004c006803f030e018c36085890c36210621d83ae80c7026c001800100c520d600780870022216416880030002068c01e8455101a3c8c4038aef042e026c10a80cd106a1b342eb884f030e161436080638292018c291884b1d521eda41ac00f002221640d1803d08aa021c1688215019a175c2c286ba88ab021c16882150d9611542e3818b03a21aea22ac6cb010e0b4410b80011fbe115201ec087001e004442c82d1042e068c000803d10aa174c79a8d4d08a900f60668851000600040078087002221641688d4710ee166468d8f22802303344288835034603440018001007a21044068661101e286c00885cb1e25210606688510006000475d8f12807b20d433e80cd10a2068c0078087007a000c00085ef0a5e214c42088551e2e192442487bf058a2b0c10a809b030e079462986d5109e12e4347884b103e210e5798e2e9083000c00087cd019a214441a85ef01a23cc241ac003000220d440b4011819a2144043800d0006000400881b7030a3ec241ac00f010e3f2466d88428f172ab42b641a3908e20d442481a30b2e000c000878b101a033442880d11fa920d60078087106a026c7784835801e20d4535884f010e3bcc00180010f1620344258657100203440d185970cca20443e5880715de29744048ab1150a2a84423884110b20b4410a8ea914ca1eda535c47115cd299604382d1000600044068847019a314404384f50a4634fc031818710a5210605b844701a220dc0018001153e1edc32788170cfa21044348471109e14046ed84270dfa1c4c72b48418002000c32788170cfa033442884a509961a3c42785f50a023cf241ac00300021e2c406884b01a2068c2cb8665100e2bbc4048a85019a003c0438a651082026c057887b042605044218835102e314442c8a9f0cfa1edc24f84a514d5314636085850ba92a7e2228f1a9083003c77880868f17068c423800f01a2000c00088410f163cda532c0870002085410c82cf015d1e2e42780cd10a200040018597067e1e2c3e68f5914ca1f5c537844f09723d5a532c0cd1c1221423c5c0cd10a20cfc427800100063aec43b842d1d120334428833f0002000c3eb878b153e0e22420c0010006192c40088471e0a1ffc3248849010629943248849019a3eb442841a3908e210442a80010006003c3228817019a21446288087007a068c42987bf058a2b0c10a818703ca314c36586d510b2213c33e864910923c2e25c8cf498a7000433d832d02763e920d1c0030002033442880870af2068c32288170a5e1efc42c82c50d763e3c10a4c51819a2144043800d000600040088ebb037621dc0eb859d034619143248817109217bc2978b6710b22ab416887f118a1210642380d1019a21442d98a8c801f003c7ec8846801f21140018001001e20344208f250f9a034406688510b5a19944078cc5100e2bbc7858849010e3f6c42c884b0882314c1b284691e3a026c429821706ea3f1a7edc84500060004007880d10823c943e680d1019a21442d68665101e33146298fdb0015314e0ec80cd10a216b4009800d075e107c6294fdb9e16212422080030002003c40680d1019a21442d68665101e286c4038aef010e0d94426846910a6026c1ba82171fb6210a7eec41f075d3f1e7e380869fb7021c16c82d700c53f660018001001e2034785884901a203345fb88509fab19947decfcf10113c7606880cd0e2e214278dc50908cd3be60ab80bc9c5703344288341106e020c7154d77819a28f4428484181a2000c000800f101a165c3328809155a03345cb8850801f000c0008f57001e213c00080030c96200442280cd10a2210442c8ef91e3a3c946bb85b10f993be606888451e162124007884f1082216400080030c96200414280cd10a23be400080030c96200433d85971aef19f40668f1b10a121063648843010e0b6c35d82150d7a0744420400f8002000c3258801019a21447858849108a14b4007883b1f7a11fc4258847067e191440b828509722f9c3ce881f0fbd003e00788590002000c3258801010e3c2c424884501a202dc79682171f26205c361845590f61af2007c52d019a21447858849001e0034425845510763ef423f8d77108e035c2d7809b1c5e1e9c7e7caad14793ef601d800f001a3c3222ac84b0a023c2c42480030002192c400884501a2020c0ab8f090976115429e8fbd017a3a947174fbd813e36aa22acf0b1092212c28080010006192c40080cd10a2211478484bb02ae020c04380d1106e1f1c3e1879d0e3a297405e809b013e)) (q (ReplayFast.packedGroup 6 0x20244038b8d14ce2a1452e8aef0a12140465f8469020222a425284cf089e22e419d867d0d2630e47af8ec29deb3bb444e8ebb149622645ce88b100e201bc02886051dea197433085bf043e2ddc442888115823bf607080df00ee02d277ac605088222c44038aef08d23bc61b2858a9ddb292c44c8ebd1d762e744588cbf1dda11ac1b28ef1171a18142c54ef38ca622b2778ca4b11322e74458807300e201bc028885d8cba19842df821f16ee217444281b9110200240c280b501bd3bb652588990f5a20445bc4ebb9d762d8c2cb8a4b11320194029805100aa110432e8809100e299c5428aef08ce2a7c1268e2f0a2632fc08088a9094a133c65d88b9067619f4770c6931ebe27f275ec4a50206132c454850118ad3aee2cb8bcb197e19743048b8c9b2b08ec0fb4a4b9496365475ac5970cba201c52e8eb49833087c1228c189d6b2f2c715ccbf188536565ce8a4b179632fc45688b100ea01bc01c83b3076a0d94198833906c221743308809100e2ab45588a5d15de1194235864101361aac15a8e2b11023654446821d030a22142da856c9c5701c4037805300a2015406c807f012638660fb8e4c997f01d403884f50a02156c454485d80e201bc10f8b771102037c070807710b9292e5ce88b100ea01c403785c314960ecc1da889d06ca0ce42208e190f4e1eb4533881108a6198403f821f16ee32fa70cc441173a22c403a807100de119423484f50a02026c454855b094a113c53388090cc2382610f80df16ee22025cece09173a1974704c57900ea01bc02a85970b4e22646d0c3b31dc20ed214ec29d04ed35de2f185de8d471a8c28b4d33973624fa673c2191f86085a14cc2990536011a629c1d917fa314652a863697f30fbc092804697d3110c3fc4baf99e615b25a8c5f5175d2b9e15f876116792b561b98590953b0b5435e4a8d8d8e29de30e82d30d7529ce4468005000e2072536ca9d1fa6273a50fc9bf143e2e92535cef5093d2996042886515aa2f223ffc881000e00143ff4a6384420812434c42b096e18b2432c155097614e2000c0011b4121660008eb48bef00042fb48558002386202cc00100b1015e0008056802f000400b405b8002016a00cc0010031006e000801a90a700044324851800234ca427c00114ed136e00084da808f0004023484b80ea01c45f44849824a046413d48478446339a422c3ed06b921065888ba4907f111427b85a30c0e32ba41ec6850a121a9a41dc00114c520de08b80f88e6311145ab471b8b7616b43e681790fd91c661138b508e2f0fe475e46798a260aec356462d8a0214d2225c2850d290936234840308cd068e23387190179034612782c51a8d03361688087849e086a040cb0508a5003e220800d8106068a001c44b14e500060008003019a2144043800f001a20ec12a87cd04b2203406880638b6a2a32006c00d107e1944031800d107e0004001800f010e0344126880d019a21441248f310f99018e000800300c6205a01dc141015d00360008003007620e4040800d1f950e362848c42801b03344288285001a207c5d6400d80c62a84006885301a203344288003000226fc42a8ebb0f9a16c466940818002000c0668851010e003c068882904a6093c40687cd0b6a19944048ab103e603440018001001e021c4148253101a0334428824f0f9a16d43328809156207dc04080d10006000400780871052094c40680cd10a2093c3e685b50cca20245568837071a3d9c066856910a10e3606880030002003c0438253101a0334428824f0f9a16d43328809155a018c2b441a3867e29b4704403b8106034401d81f70e8e28440668e9710a100ee068883d1f3a000c0008087001e095c40680d10cc1003600780d1019a214404380030002003412b8255049220343ff8801176a2024558803b1f3100fe22284f708c900ee066885100060004043800f001a095c4068bb510122a141248801007e3bb4422401381360872006c0030002033442887cd10961c5c33c880d176a203c3c4873110122ab431687ff071a200c223803b090615e4009800d1e3a0d940d1467990961c5c220803b109e000c00087cd007e211400780d1010e093412c88010ffe020c0ab8a730e361e9c3e28b1b1006210433c84b90a02205c42c8f2d0d863e5a33cc00f00260034232853d06ca107c1d68679075d210642580030002021c00782590ffe1c5c12688010106034401d884f007e21140ab87cd14e61c6c05e80cd10a2167c3ee8bf91e111c5e0018001107219240008003107200fc422800f01a203344288087101a2ed44048ab10c9e205c38b824b1dca200238bc717001d00ee01f8845001e03344288003000200ec3db8841107219244068bb510122a1432b880104e23e44238881710d21a042528b3a9083000c00087cd10821cc606688510b3e003c06880870006000439886e9101e199442a824d04b220047cd87fe9083000c00080cd10a21f342cf803f108a034478f4835813e142c70f462d819a214400180010f9a167c00780d1010e0964125880d10022ed4316880880770334428800300021f342cf803f001e03440438835109200ec12c824b101a20045da8809101e2ab453986e919de28f4715403b819a214400180010f9a167c01f8845001e0344043803b049a20345da8f21101d00ee00180010ffe212c3e6803f001e) (ReplayFast.packedGroup 6 0x1104350852d06d22d6c23481350af6019465f87c09417062c10d484b8e1a0e0c45084410d9222d436688950d9e22e4547833914162a6445885a110952a66651888d153222145b185cb0b8a304c44c4a998b761c8a505c3830e1a1b2445a86cf117211ec5054a8f8e1a1b2445a86cd112a0e0c2208be71976299c2cb85a10b762024458888518422d8c446484b8cba201c577880914ce01c40378c85179211a403f809b01b11c361c186cf117200dc23e847b116a22643cd86cf117201d403884a51e5a157a351c5e916b90e0e1c188bd0e1a2204351884b116a2ca45a9866090970e0c45e870d1142110444086cf117201d4038805300a20154413855f109613d479681010d022a643d38bf508ce223404d8b83103e1e745474b838a82225459d888911220b6c39a4a9994ce2a3e5ba8c0e8d471c3403a8071153213d42af88270e1a0e0c45e8809153213d403a80710abe040c547888d11421104440880715de12244f7852d116a08c43518c869533201c5778809070622f438688a1088222045fa888d151e1ec45428383117a1b3c45c805300a2015428d8f2d02021a04756870f01c60a0464c43838d9e22e433e88a10e1a00dc2208881088e01d40388383116a121460d880714ba2bbc54b8b8311122e2c27a8a990abd2e2e719837d00ca1a9c232860d1f161c1a5c1c8811142110436788b9070622d460d880715de38cc33e8a971012299c0328b75098613044fe4a998caa2f2a1c1c6cf117222843868037110201d4038882708f2157c44c84f515322254325844100e601c4029805100aa39345c1888d01422fd411287af070633941408ce3141d2e0e039807104a6305a54cc88100aa0144029864b1c9a08d404185e517051c3645088810d9e22e4029805117161c3445a86c90daa22f444a8a99111a0ba47d88889181a0a0413b8890981b38245428c0d0d21382615c822b1c113ec61158083050a2a0c7d84a998e1a22d436a88950d9222f4028805300aa1b3c45c888115323f2c726808317061b3c7e44b83850a2e0c61d4fcb8e1a302a399c733032d3f262f288b8984717947a74a9980e601bc10f823f046a22144448be1116214bc45681790b9e06ea386c8811846090c1188895111a1c3454c865c8f831b8c3e085168e1b201c5778b8b0d9e22e438684c109862284220888100ca1b3445e8a9713fa38ce04f851308cd33de1278d46953301cc03785970b4216ec54c4cbf880e38ca54bcaef14ba2a5a611c8a1088219844048c8717171b3c64e46a380ca1a8a386c6cf117219fc5c546a381422fd4507824d026e1c343514b8b91023f245c588bd0d9a1b2444a8b2911692e2e7e48cf711322e2c2cb865d116a17342e388ad1e3e22c25c5c8a10882220403a806f171622d44138479197e0ed41d9833906ca308a5c5c6610cba2ddc5c54cf79f92228422086cf11722de467f8cf711693f2645088810d9e22e44048a67150a2dd43478889181b17bc6064fc78ef20d127e2c5ef0b5a2d127e1c82d0d4d3ef63048c389f670fe420386348d9f3eb436788b50c9a2f344564fb18572283a4e0c5c513813eb634b80369f4b16ec5f74f998b663e62790cf21137d3e667de865c9f2f054429c4f91843a069c10b4f8f8c0e3d9e2f18aea95cb29645724f598d061a9a682cbb51a0a20227a8c0f704f93cf62d4857c9a6b0a2469a4f35917a3cc642e88a0999f333c3474f2d80a6014402a84b9095e22a428d81009e4b2a14791c4af193d3c864048aad19c12cce2f78b3299f7179467d4f1f8d9e1b2445c852f11793c762d78a3c9e3703dc2504f179a5a12e437287f09d7b10b431a8ed314793ad6111885a9c332ab43d34e098e9e283a622c369185130666d58634982b01c403780511df92d8e039806f030a09540dc485d9c12165c42e809b173a22c475a85c5110a3064332880f0dd23864525889900e201bc029805100aa311403f80d911023054726808316c53116704859710ba026c5ce88b11d6a17144428c190cca201c4048a671496226475e8c44982b223404d8f171102007c0cb81d9112a305453d4f1780e201bc12580de983301c40378c189c332e744588e091d6a1714442859710ba026c038806f014208bc440866501be0364404880700fe2ac44f78e189d7b32fc2528ebd1792227270cc22f00a6014402a8f45112a097470c4f1395de29747d986111e0b19043534eb59d6a382277ac8091ddb1a0c6434ebb80ca27f2715cfa7101138265258899173a22c442e809b1c1219844038a5d15de203c37488091562299c029805100aa38ac4568bcb0b6632fc75d889d0d061a9c302858b06f20cc422f865700fe386275dc09b00e201bc220833f08ca114c1b2807f01b2220405080bb111a16440c28193110938ae5ce88b110ba026c7048661100e29747158ebb117219f45258899173a22c442e809b1c1219844038a5d10122a145338065094a1a3c3498eed0d561a9c09986111d7a17cc4e7889d1ebe27ea776cb9d1162217404d8e090cc22024252810314ce01c4037805300a2015428088a9099622745e4807f01b219544408b751c993aee5ce88b110ba026c7048661100e2974029805100aa310c2848501197e040426788a89c1301c40378e0890bb292c44c8b9d116201cc038806f00a23aec42e8ef51dda22742208a4b11320194029805100aa))))) (q (q (q (ReplayFast.packedGroup 6 0x40c45a869710b9040e08185fd0e6a2f842d888848e6b17f42cc88b08bfb00dc45485fd116a19744038a5d14b622822fec037115217f408182b500a6014402a8649113a2c0c416874515e62284717809b0e6a085c726821f04b22722581c8a1006e22a452dc5011eb1290e11a8f928bfb00dc45485fd116222842808c350d591ece25385388bfb040c2fe888517c235a445a45fd99ba20b44158aa1150a1f4c45a85fd117219f43d9484b895633422feccdd105a2a842fe47d384823ada2fec64504c7197445a4103911a040c44282290bfa22d41318eb68bfb19142fe46cf9b7218da2fec8b90bd222e433e8103110a223415c83918c121f4c6a1430382fe06ea131c80713de3d12126cc310e09040e4468103116a08b44df880713de08b47a241038c92227444680371152228428084410206290c44041038c9222744508441031e223415c80b704d6305423f88990b5e0cfc08180371152140452e8aef0d5a2d6c232860511620d942e4858a820700dc454842d0a0201943e187830a7a0e441c4815300420d9c2fe403780ea01c436788b9006e22740818fad049a2264236855b09ea0c0c45a86c90daa332c45e8895115a19f4131888d15ee20ac54287b393ba303a131c037113a01d4126889908da3eb418188b50d921b3c45c8ccb115a22f429788b100de171c1da83390bde1b5444a82631dae2212181c037113a093444c846d06063cd2262cb6d16ed0e0e4048aad15450c0e038810300ea00dc44e824d113211b42ad84f51f5a01bc029805100aa1b34450851b112a04041c18445098a0d9418183b50b2e2c0a181cfad0d9a22541c18037113a09341818898898b3eb43668895070601d401b889d049a2264236806f075a0c0e19c8359143e22b2131cfad17c222c43238302849b093445e8fad0d92098c45a4383806e2274038806f043e090c11b8881111211c4635424d806e22741268c5c86073c7c456424d9f5a1a84367824d05da196c36c42638d9e22e42dc865d10122ac45428aad049a00dc44e852d00ca014c02880550cae194c72688ad046e0a144ee87df0d022d440fa810f1c8909364508fad112a1b3445e86cf11721b5445a8b79100e29747de80371f5a225436688bd049a142428985110daa22d436788b916f2203c6628809150a16e433e852d00ca1a944e787b30f361794730869102221312126cfad112a1b5445a8b791f5a1b3462388bc820700dc44e84cb020500de6418263112a0e0c01b847d08f622d444c8b291012299c181824d117a0e0c01b847d116a228436788b90cfa098c44a847b11322ca44038a971096019452d84c313f90c0e36788b904c622541c1803708fa22d423d8899049a22f4594880715de2974450867d06062d4e355813308cd2ca6039806f00a6014402a865d0cc2165c2d385b30b7e087c45888ad110a2c9c0dd888d02f2089c7264a5b849a22f401b88a114b61444289824d117a0e0c23e88b508f62264450884b0d9e22e433e806516f220245428ee094b71b3c45c8383006e11ec44c88a1049a22f423e88b5109619f40328b7914b620244038a8514ba2bbc34986ab08ce3d7c09989fc949730b43d3403784c6225412680371179209e33e879914ce1e7452e8809103e1a9c32e86291a0500de01b86d5104d212e36788b9049a22f433e84c110961a3c40f879d1142098c44a824d117a0e0c36788b908822a3c44c847b149600dc36a88b490971b3c2f688b88e1b110465d42638d9e22e412688bd0cfa0e0c425847b11422264220870d10122a1454c8a67151e098a54cc2870f83130c34942638e1a2284220824d117a1b3c45c867d100e2a5c1318eba8e1b0e0c425847b11321f0445a870d19521972547c4c10676113a425c24d117a1f04413cf3111691f0612688bd07061b3c45c844700ea01c4413847d0ab613d4325884a84c7093445e82bb0d9e22e433e8263116a0c0c355882d15e62a843e0426380e20e0c23e806f0d9e22e4223824d117a209c03a855b09ea212c13180df013619f4355882d15e6387c450484b8cfa014c02880551c9a00d412c888d1f762bda01ac07100de00d407080df00ee02623e0c70d1162228412688bd070611045ce8b5b18d11c361c186610cba30841208597111a2d8c4424303849a22f428988a0849b0e0c36788b900ea01c438686cd0d92225445a88a10882212c25284c3095e1304796855b08f622642dc865d1012203c4038813155a33144f78aef0dda1f0445883031c3e11a41268365151e04dc0978a9903b222145a98b290b212d4e0c2888d045a082a54ccbbb060a2d4c3604a8f8d4214b428b87bd15310c0e38686cf11720e0c45086c9116a01c442584a500ea3cb42ad847b113216e432e880715de130426184410606181465f86c1151e3aea5a9c22d17f52a660328b3c951f028c5fd43038f8222c438686cf11720e0c45086c9116a01c442584a500ea3cb42ad847b113216e432e88130dda201c577880f0f1233144048aad095e130426184410d9a225435080b70a5a019459e86fb0f7a1bd4547846506ce2a6405181330256223418181d9110a2d8c594c5c518b622b2181c6370d1a0c0a54cc0651a212a3e2dc813508c6145c211838f1db200823e0c70d0d9e22e41c188a10d9222d4038884b094a01d4796855b08f622642dc865d100e2bbc4078a1b095e) (q (ReplayFast.packedGroup 6 0xeac47a833919dd217678488d917ce0ce41d883ab003a009c20f88f50a6a0764119885c982b0d942218599181d1c8636586690cd6199c35a8720981f1a1c6464a2782ae309c5b9472189ea191c322899f0b3225444cb864b121e19244b98981117a258c513809b0292387c3d387ab0f5e2ac43748721182a23646168c1b02de04740898c0e985b0884119892711ea085401381811b62303260dc1f700fe378407088f5003a2bb260bc1810429305604182351df1289e3228647133e19244b9899709ea22f44b1844112a2192c487865b042e22a41108c150c0e1a1c513898d11ea14940b88d2911b20284041815717ea3a9405e417182de05c408d802701b930562208f70981f09e449e4bfb98263032507c149176522f6220859906d20cfc2168e6f16b519c63238645133e26942cc864b121e19244b9865b0c0e178c45e86bb0d7a13d420d862303a226043388441115232b45fd8369141e258a5fdc645050209dc49e4a0f965e23646a68eb511e922f63238645133e269453f89970c96243c32489730cb622f44548a0f13012ea60e98622941f0ad45078951059624f2507c5e30c0e2db44b18a0f11b2353451388f4941f0884050808302ae283c5d480bc94ff1914323899f0c96243c32489730d92260453f82b5181e1ae40e98c15181a103c5fd81a311b211f42b0816912a2088460b8f470f9d305e74b8f1d11ea35344b141a3888202840418225141e1d3c3aa8a67154e1eb422884a5034530563228c1385be24f2541ca83141d303e322851f0296303416e893c94ff192432289731302110436489a50c8e267c35d86bd0c0a146c4c685990d0e29fa606c035000e001440b4671806a13d4324864512e6260422089a50c8e267c10a821d04ae19c4337825911ea00a443d859f195e00244b1837b18170ec41d983e506c12fee45e892697c33e8459d4bdf828e27b25e7c6c90d71216e4bd894511d20a142f7823310b52f2e01381ba9777207c679825e9767074442ac03510a92ec66d9868e973b038c13f4b9391aa290c4a64ae7850a2b9a423c5ef108d188611c8e2c8c3f178c76b44ed8c3e018431044e989d2010c2764b8b8cfa38ea5c1c06d1d152dde6f58de495cf0a245734b6d8b5e3af25b5c2331e212d8e33f8cfa96a316a47bb4b498d0637d2572c5a715c92cbe1128bde8e5701a43954b298c26337238bc06d0e2d2c8e3428eb0962b093c7a64af18762102c1da4ab7806a00140038876948f192449749c9806a00140038828917b0b6c49e48b9962a22b245ac0350c3628cc44e8590807701ec01d48b185b624ea456c035000a001c42948a9924e191449248a191e606144d1489d806a2ada44cc973135a38bc4c048959e4e203a448c18d037122362dd865c911316a45cd4013802611a2442c22103e522065508b788e8300e431a473394ce2f9a23bc42d1db901d621685a30c0e35bc562403996161fca01ac039115a193445c85e5006901be16d8214806f141454a4035807222b401b88a908ee227425c86470caa00d40378071903e3252037c039115a191c5a488b480ab12e45a58d0280a7207c64f40518b7a381a01ac21f00aa014c0288e4d08ee227401b88a9097201d4038806f116a08ec11e8237110a220444a80350e661d0440f879d15e62a845948899114211045e48be700fe0ce406b8a91075d1d0611b8895006e22a423b889d09721a54448828117251cce01b8039115a174424046eb992e1982368c083044a07d2367c81f15422dba34bcc970cb911de01c8ef284c71ccc3f94103942220846684039979e192436788b9179e098c02a805300a2040c72685e30072220401b88a9113a00d425c826904d62254442844b0b623352131c5e3179e00e44408037115211dc23f889d1142226425c8441165d040e3258bce80cb2d7c332403980ca22e42f48037115200e445881031422203c5da88b510421a5c131868e8d2f019464e4263897233e2032c0650206284440780391162191445a859b148e197a032c1031422203c01c8065117a159434b86c3135e098a34bc1031422203c3ec874b007222c403288bd00a6014402a88b9176a22d436588950c96393411a8ee4898b0b2c35d425f8b322d1a081c039116216645cb40398da2226401c88b50206172c4428245137e20245568ce11169040e01c88b516ee3c8201cc039181d018e1b083b48073018c3688899007222d411e8f208073159403a806f0072171c34b89c90769018e368889900ca22f432488b50206097c262818500c62212081c649116a223408186eb1b16040c33046d1806e22a42d78bcd116a1b3c45c867f19f20cfc25c8b328d9f2f345d9454185a22c8a262c21f048a090c4428f291129097e12f88b5098a097c79088b484bf019445e854117c2171c44a88850b1a07642d886050bc61b3a081c2250462302c444406580ca2f3a039caad0ad5019667c8103006e22a40328073117219f42f484b91a06207c40c88230f3a29743e588a10a022af45e485391c4a38dc6848dd680e7040c44a86d100aa014c028825f1c9a2ec4039807116a2087c1298269111a22043f2874113de2bc25a8cb6b065d2c0e63386a894b712e468149c987660cc41b0423f8b6e007c11f815703b210b429e885d8e661f1a081c60902051cd62808441097211946e18d028bfb141471e41039142) (ReplayFast.packedGroup 6 0x19f431889010ca633be2d689088c6312e434786310a692dc6326890f0ca624040e984a5095e24146778b71093533be0a58cee9b73098c48686610cba087c2cb87df1222098c48689bb0b5a16ec2dc858d0b16375c48488dd11fe2274329864d15820dcc4008147028604f4480890f11f201f4220823100fe230401380df08f6241c28084b9104e114264ec8090d0e321a3efc7df193a23e46dc880713de098c48682b5136208126facfb513f93796214833d0711375e1318de5121936e66dc8263121a375c4858df5136219826fac263121a0b541698e4d0cba37962cb85b90b160dd447f4dd784c626f44864db9993a36e26e1c1690ac136e6131890d136219840e98605101e286c47d82df1c9a186c48589bb0af9362e34f829711f535be58286629a2f110467f4ce18152015a654c66d0cce1562642ccc50c6d319633e8c651a052e7612981490296085a3d5cbbd12050e860c3858c84c7192c13183a108361eac312805d12062e7429447ab84c60e8420d864b0d6e32a44838c850c3a39340a28ce08743098c3258645121e191c48485e90cfe192448087ab07421b2448186bd088231740e9864b0c8a243c3248901094a12bc68b890516e3105424f81431c990e863258645121e244413186050cfe221c3248901120611041d084c1098637a45b843a18c92192c48084410c8a243c32383a112111eae32589070f56240a6b4c81f193333cc5a34c858c9619144878647121219244808c838972334440f8cf31931098e323864b1212191448786491202098c485852f1222320c35c86c9120e12e46428cd09907192c322890f0c8e24242f4867f0c92240465489071906342625c8c5c9953192c68442638c9632a41318910995332a43258645121e191c48485e90c9224046b4858b06ca240c5ce8735120d35a6323864b12121914487867f0c9224042e388ff1e16241c684cb9d1205098e65486470c962424322890f0cfe192448082630d7633e42cb85c711fe0cfc7858b33120e12bc28d890499f3052c2c6858b082e2272131c6470c962424322890f0c9224043648667120e162c25c8cd104c6208a654c64b0c8a243c32389090cfe19244808cf912221ae436086c90cce241c2c58f0b195223fa67cc64b0c8a243c32489010c8e24243048d0914620edc68b8cd1104220644118cc514ba284478e88ff0b8e162c4818d6904c633e44834d698cce162c3258645121e182432389090bd219fc3548d6904c623f436a89069ad3350c46e82b9158223e268bc64b0c8a243c3248901094a12bc24d89049a13192c322890f0c12191c48485e90cfe221c32489010fd21fac3f38cf3104220bc3f88f1d193e2eb425c8907120633e43548c430daa144447e8ed105e218ea67cc64b0c8a243c32389090bd22e7435c89110cfa1924480844118ba34242528b9d0c9619244808645121e12bc482849b076e191c48486b9122219f42208cf89a13192c5ce86b919f718244884cf994621c2c3f44ce184fe23ea5cec64b173a338448886c90a3e148435d8e4d05ba23ea677c5191c99338e2578c5c99c3192c32489010882192c322890f0cfa13d4665cde918852e7627a86490c9624042208645121e18145ce8ccb122219f46f94ccb8836148430e8e4c973b13d4324864b12021104322890f1996244428d86b7120a1a042578c9f10321dc42488b9d11f5332e325890b0c8e2424322852f121d32be66c857c99470cfc68b4c9d859623ea3d5c64b0c8a243c32389090bde1924480866b8972110422ac67f18b90e8633f85e918b9098e32586491202240c22087ad06ca119401a864b0c9224041b28645121e191c48485ef0e6a244453787ad088213d423482630cd61af435c8ca313d9098e04d87ab0c96192448083650c8a243c32389090bde1cd448884b917ce0cfc47f844108a201fc19c8c9d11f20284460847f01ba00741d080270cf6237436585b111fa11540ec822904c6350a64ec64b042e1f7e16d88fa8f57192c322890f0c92240425c852d0c8e24242f7841f185a24146ce8c5f17c5115630286c10c92192c4808645121e12e43238909110e0eac1b28ca91216320c64e860f12061e7c3d58821089e11943ef83410a061152654c64b0b1a0dd40e7885519470b7c47d4c9d9422192c322890f0c8e242464cc25f121532163258645121e191c5dd8908990719243258c6b920211044814c699292252c4a18945097217bc2208c5d9df61a3a62dc93711c224e44478847122530d6251849b023203e25c9c04109e529fe2f7893690bb01ec07c478b806a001442c478592162e4c4c9472f8d022cca390c60712150e7e6d9896b095e26121ccc399073e0fc2334c6490c8e19144cf89a512e629fc4cb866912c61e2c4c046719f9e1e12334c6450c9229fc33889a50e42265c33386690d96254442e898d185a191c60a899f0c960eac1da872f08220cd41bd4afb87c20f12397c951121e25cc24d84a506ca26942cc89810e5e2bec3cc472f888200742cc8b7311b2009c47a81d904661cbc0cb4c2d9836128c24d8119184b0f9c2794c1b88120f7421d478b8b320da419f842d07121e2c3c24c15855e128c24d811907d613ca42ec6470c8a267c2cc864b121e19244b984a7182a260427b8c251e12258c46c885d0f321e7c5338aef14221f1475485390a6a026c0a7841f1a52))) (q (q (ReplayFast.packedGroup 6 0x2682852c14b02861272851c93f126e14bc49c50a1822a03e2756c3691d5a2b1a84fc56d126d42762f2856b126d426e4d1896112fe2654696cbf318e331c469650999216240c5f988fea12f156418b855a8103020432e411b81ba037c08d80989fd30b447f4509592621104497505da0ba25b2849ccf318622a8c8475091905a1aaa847c97b13362efc4ae508d933a2a8c4d4508b96522692565c99d134626a45948acb154542263419081965241c43554e3fa102421c4208e3ea10f184c4cd50859baa1992841c65d13454206354907f905a33cc550856d0cba26725a6cb4d134941f64d5884113412d364c989a312de242c4be82a5169941b68368962a0f7179483b8c43105a33cc61890798ace25ec4cd8bf312b941de4cc8965134e30247698d2c821b267c45b89a511ea249c086890ea0eb26b44c08501132d41ce838852f20bf417c4bd5071932614044be506f917623dc4d089a71222211c494506d935a26044cb89a51d5a2fca835c9ad1302267c4cb85e30ace2b2c6c850698a5e2422833ca5f1b2141464b89051132941964bf85011329418e58686aaa0c31f3c5088a5d101e197466f89aaa0bf14044c85053a0a641345568a670dbe415282ec4b91321416e4d689a91d22267a82cc96d12ea3a444b850579d2e239a82ac97f174a25ea829c8db11ae3a44469505189722d8a827c907121e243448088ff09721e6a825c5e5209541363a788090cba249446b871f12fd412e542867f2093276c347894309722522823c90d11f224244d88a1e86b70f941ad4219843e089c10c8a72a08b19f431a86911a0610a40888e44a0870f4c72250418a5e1fb281fc1cf05d140f60a0807b016940ee2f18ecaa07326942578988a06f1f9c3ee503583c20b3419650338bc62682535ca6b10361282818c349075e0f7419b4cd7895e335a76dc5b90482076476d502f8b2a162c2e28188a05b05d40ff502b8bde33546ce50298bc6248276dcedb176d409e2e2858c9bff09046ff5025855e0eba811c5e312f540862f28980a03f308c4a24e219012203c5428cc51bb6388276ace970bc63b5280ec5bb11d9406e35e82db05c20b8c75a50198302087280bc2e105c6001a80ac1810435404e12a90129eef186c7bb501385c64046056821a86030a14180500f97661642806c2c504f1402e0a5841b03a6402600280071009401e167889d048e0b34802c78b0431400e1248d46a003001400d4fff823a05aa7fec007000a002a7fdc24905dd3fe64078c858bca32127fbc3bd083a0f9419b4ff58dba1af27f9c249182d2aa65428d9c817f091400f8665155202fa44ac8950cc93fc62c6818711713fbe0de81e49fdb061c17082149fd7186c30e878a9fd31b7435c455581ba035c089816f0aaa1ae27f3c9111fcb19544d04fab85b61b02729c943125e24644b780d111cd198e2cd82270cc5312e0e481e49573099c193832903c6047c02342fb84a22b0a17ac4411f561972177c18504310a96280867d09720a9434982ef0cc2201c4088a5d0f96312c55e42ef8a020bbc17d8ab915790a9625c867d0a02207c40c8823154229743e58661157a0bd429c42a3854a0a8c0234a6d850a19f43b6881f105a0c0461d8b3b14da042c7294fe39fc6231c11688c29fc7090c11889149fc31a1c4994df9894e0cfc6fc8be29fbf06142a04fdb8b763b725c8cb911b553f662ca858d0b860de27eac61d0d753f3e14a8293008d3f2e2e188b89f930a8414f80469f7b0b1410a4fbb91d209044a24a53891221b45294fb59f6a23bc2d4899a9f6b166c2da88f097f32654253898a806b00d45fc4001806a000242cc03510b117de01a85f6800b00d40024007806a001a69bc0351a6d214601a8850964300d4590484f806a213a26dc03509b528ce01a8a32805300d4014402b806a00aa4f6c03513d9011e01a80469f633eb44cf864513393eb6326864713513e862208f9396ae19827c1c5a91f053e2e16582769eef0dd42c74f71806a215400280070036163a7a6c03509ae134c0234f47888a13dc5ad4f35846e270a798cb5713853cb60e1817e9e3f00d4003880c9a3b00d429185251a393c4635d8bb304393c162ae856107ce10e214cc03505312d3632e88110f96201c52e8809150a140422084b90cfa376c29c8b4d1c4a3be67e9872a9de712e46684ee5806a001c3e64bdf806a08642c88bdf0b191d6632e89bb0b3f19544d744059ab218d2178c923137a2492086c2230b3e15b43e787d9147e27bc39b874b0afa15fc1028209032207cc0fb840502660bc40868d110eb13b860e881889daf00241b0804502fd138601a84dd09c2011a75ecebb135a1a044c74ebb8cfa1a144c64eb5806a001400387be9d63273c7b189fa9d5b286c41787e30f5a18342808f0516b53a961b48bf319b211aa745c5c90b1939be30e86c090bb050442e47df82961f7a71ec5e5121d38ee2578d029c6f16cc19f83889c5b170c2c64e098d061aaa3efc143093d18c6318880714ba1f7c3a189109c0f03bc13e4db98d062af2318c63112052dc611888f88c63098c48687df1222197415a8db90c0a18c44838dd7121e30e44158a850b5a24245b88c9e9baf098c486864d19dd18c630287df12220ad428086ad105a18c4487864f12021104341870a8c63098c48687df12220ad430285010d5a20c43e5882b150a) (ReplayFast.packedGroup 6 0x435c2b390870d511e16873800921f212942cb84a302961adc291851b113a001c80b84f30b2a0b4c05a8123023e036485e90fd0ba624f4347864b04c6207c523879d0f0a2f9c42d50fda17a414485c880921f72ab4542868f1d1143e608c814301f143de116865ea1eb26744d589a90a5e268a876c9210462234a107c573041d0bae50a82eb0935104e00284131e3543964b289a715ca260a861cb9b134942964d6897512ca269c78b8998a13b203c50d8d339a6624e2849c62511593d6e1888f5aa11b183449c503f93ee264a5ccc9651306269c1b48441173130ce4d5896112fe268c594836918662b1a752c967123225544b78ea511952ebe84a893117ea2312565c94512822fcc4a64a7596522532184c06105c9083e15a85970612083c53580f70c9e0bac24d8a750596192485384f5159529d6184820f14d603dc175849b09ea09cc32780ef214a0ad419c8597211a424c1748a75207e072c02c833106960d3c02381c70b2a17640ba8baea127165c16e90f3000e30344e487ed0cfe17a42b38a111042276c32b8e4ca11b0b6c32490a709ea0ad4565c33921190bae40d833300b5083e184864f0612429415a820f21862b2c17590930c92165c19c84f521ca439c84e905aa1cb41848765077a0ee26b284bc17f03612b2e8528339059a2b2c27a90970c92146487a509786721924872508199e633142b5895d11de01444c84acb959642041d290f6a103126c40d8409212d2b2e87382b50672165c87c86491596420483e50f9a1d6171c87bce7d093543ae19c90e58b2e438e83e8937126224ec49a85011d21435632e893aa1a324a4113891095d70da4575508da0fa1aac4168cf31542197484650c3841e0c2485282b505ce424c27a864921ce0ce42cb905b0cae434285bc39720fd429602f90c2a127018440d849aa0ff0cc41bc505980f602ba71fc21f0db5184e30989a4841f0c245358143041e148c75a82e105a6192471f5053850a2daa71fc3390cae339e82389b90db724dc50f893a841f0c24535814321420ad419c85970936206c1ef841506661024030841106ba016c1d283a700f603b432b86490c621ae410782e506220c5c070904d0aab2ab4872420f828642841688fe90ab605ac2aa820f04aa16542eb42ad82fa0ab40e34309855e38fc673907f0cce38fc1578ce7093641fc35a84f50ca2424c15a83390b2e416436d82c506121b4c18b8631094227e481e905301b60e9424046db893641fc35a84f5214a1b6c28c90e320f942ce0be81c6a0ff42dc34f4ce7a12638fc15790a521a60ad419c859721aa41fc87b84f519ce43ac003841b21661e562e48794a1d713d419c859721d60d7a673d0d520fe43dc27a90a7055e429415a83390b2e0b1467380070a32192c131906b2096433441586aa99cf0abc1af85c70ba6128407b866f002e339a87bc2af093541fe86a90a7055e0ad419c8597093613d483f50f5a012438e00380051e3e3a443f643838706197286ac2af214a0ce42cb90f3000e0014606835f0fda17a454d87cf142228fc407865d1e3e171c85fc9f7156d424e71f82af056a0ce42cb81d3039e0b7416b849b09ea424c3288645217e1a0c83f50bb8d0635b24dcc9b9124a08844a749b9936226e2849d0d30672165c84990d50b8e42ea86ac4f521a9424e27a85950b2e437c85386ab105a33cc8498e88a1bf435c4c189a712ca1f3c51f8bf2a1ab429c83f4e3f855e0ce471f90d521be126c27a86450b2e0ad4877907e86130c44184869ea1bf0abc85290f4a1ab0abc85282b50672165c87390f721f24354433849b0a32438c2e390dea1f30abc25050f7855e43d68798867094143ce291849a90cf001c002886706c143c64d0897512ca26b47858998a1c713d428c907d0d5620b44158aa1150a19744b8899d13523bcc4ca4e3f9c7e191419c90e2a0ff41f483f86aaa1df1a0c49f50ed93422e944d550e38b2e24dc420893a9c7f017415784a121aa126c27a82b50672165c8718e3f21d7171c85950e988822f4a71fd0e7056a0ce42cb8e3f039e074c8698594a13b1aac4168cf3213942fe4d590bf1221428603c90a0a147171c85150e5a13a3a22851d0a31279438e02e90d505c2146c87185c70ba64392873c67f1279439649e8c5b04c5438e19c859720a219744048aad150a3a242f2856712da2644870c4b9192941464b889a912fe11048284e899d12267a86fd0a320d5437602e90db80c214a286cc92f125624f449a88fb14862312840cb0d2101435e60489aca1ab0d7c1b1800910cd0e8e1d183e506c5434e1cb833106bd2ebe853859721a2267c5d789aca1a3179486686ab105a20ac6798a850ace1a44867c94b050a2422866c9a11222254c60489cb13b9432e4168aa1215543264b189a5130223647528926a18f17946ae4ea581423a92862c963134a2b944c050c38296050c40d849ca18307644a550bf934224a41138a1ea17b17942f1899ea17713d4859d0a7216242cc5d7c6ab175e20b285ccfe30cbd42d685a89aaa16f09cc25050b59342254c494822d143d42ce4cd8d739ae62ca230fc61f129942c64d689a718121f3c51f89f6a14f19fc85347d391d21f4c4a250af91ee1f4c4a950ad927624bc7b488c4a157373c32f509f905a33cc84f50a990fa429e34189ac9c7f2b2c4208e3e95972b2c4d54e3f9c7e)) (q (ReplayFast.packedGroup 6 0x44bc291880d1002006400b805904321fb256dccc115b61aba1afc5c10b8e0d7a8bfc19d03a9086610c8a1ea2fb016402d8057212545ee30489aca2f3253415c8922a2ef0a146e2516b80fe02028a0d10f1baa3a4632f8809150a371a1c1c657070533f640687ed1d2220121c1c1eb02320e0c1f5907687bf203c50d8ac6870707ac08c83df1e36194419c85970ae60d7c1c185c7228233f288bd0bd222e159c5088aad10421fc45d688f5134a45ac4a85117a17a266c4cf88ef1296417433f860703b2405c88b4cfd90721fb440b8815001617bc67e8fd6a2833c6c3288f5322e92a8e55189cb17590e0e19c81eb02320f7c32885731e36165c3f6880d0706205a851c96f22762d8a83dd14112490f7e1ef9077853209da0f5c1eb0c8a07ac32490a2a0e7182476a506da0ee41b4839907aa2eb016402d8057208145ce2978936a13f24fc84f8c42a2d3061c10a50a38ae645a40f590a306bd45c62be897c97332e644ba516f8afa242a8b6d14f015d45a60f5916d22d217042e3864906bd45b632281eaa2d307ac324916898b7316c47d516b8c0e350a8b4c11903d60ce42cb916922d61f5649b892f0faa24c28b5cf5321d545a62cb8339023207ac7a985cd071324b449e8935127224bc1c48930a2cf44ec4b75165a226260289dd13b13493d4e3648f52a2c721f43494f3b927e23ec79d892aa2c323ec59d892a94a31e245284cc1934a26044cb8cc112c5450e8a188faa2bf165c49d84a521f51bbe3778798a2bb02b43c5515b91c224e45a8891283d715cc0f551599ada24e28abc215018e0872085c10b060d455642a878b0435293e5278e16a2a713d462451518bca24f284ec93b213a1972875c93d21d624d28a7c149229d419683289aaa1cb43944d5514f82821272714ce2912e945360ef81c6810f005c00c8086a29724d42808930a293244411b8952a28f24b449c8ae51261451624f84a10a46206a534c97d17ea23521c4c42d06d23f5c5348388a2870a144955141922e248c572891a9477045c51d513f8d620caa89ec26d01ad445648b8b5b124530066008e1e9bd737ac453511392f212e44b350eb897224ba503c327065609945034baf927619744038aef175d42b685688faa1c702040878cbaa18318dc725d0c111dd07ae8898e4b03d6017c40d8e5e943b287432f4baf975e244a0f5d1131c960ce42cb911509ea07ac28d8e3fa0fa24ec748893683d7444c725911502320ce42cb81eb0baa175c1d3864f06c20abc02184a121c603e432783390a461e1432888591dae194467386c703c21aec0e88e3f036121be59788d68db7287c4b641eba1d6444c72591150232148c40d84a12232193c19c836106be219c0218045074a0e9c2e58a8d0c3a21740f5816f01b207540c3865110de1b6a89dc4b9132544e6113823d118541060028c0d156e41048045137930225cc48786df11b144d653f869490b3216482cc181042a087412a9058a26718740c18594a26301ec00b512f8d82448c24d5127a17a0ce4157849b0a364144893856c80ef01dc00b512d8a5e2482895c9b9208d44a62208ecaa24f19744048aad1d1244962b3905ca247105440d51138672165c889512192560ae4489511989364464250511f80ae03e288ec017042d44660a290a0a22b126c32782aea227155449d4bdd94ba2f7286bc18704392166002885910aa08724d8c9b1137223e2081c9a1135a040c86b4b1193562c4486b45558cba15544044d33841e207c6188d3286bb39f41ae90d387d6126a725c4d5163d216e291852521a51e1600280f88623132c58f420f99a224da08cc573041e116c18891131c960ccc3c2820f07d6129419c859706c6174c2e381190c8a0ad442d51038a32107242dd0b1214e42f442d411985ba0b2c88a81e9094604641398047038e192c0be50f987d6116c1b047858ae61e12830c1cb038d41564b8897f220626a23c2c3112226392c1988333041e0fac25282b50672165c88e84cb09aa0d2c85e843f0baa446485390f920fa1e14830865d20aa20242808a851a06265a88ec20f2237129419c85970ad9446616e80070a46186c20e51178fe218da88ac2dd0a46001a845c921044e242242dd01710b620ac84550f9a14e43e2725c14b1c95444e107845b222531ee63d8bf2a227083c2b98b1ea22326ac6b989a2a21f23cc4d1894f121a443633f85e50c0e3d3a885c29904f93e0e1178f82a2131344023510792ae25e478b897ca20b25cc2208980a20711045b151018502071a87fc93101422312357c96313022fcc4d243118ae61aba187c30f0622158265ac80f196a25ba87ecd6f17cd370e3668dc2984723cc4868c23129d43ee32e880914ce24c45f3892e90df3754437894e8d5f083c22d86aea1f342f482d868f103e20646798a5d0d56435a869cc0d1a3a001c00283830fd9405e85e90fa9c97017c0a1881b09451e164ce8b3313511abe10783390d5e165c25286450adb1e1482a856d12da1c344ce47858fae2844537880f0cba25c45f3897e8d5f083c1f58363074e0e9458f90d3055e0ce43c290f909ea439c25282b50b2e392c2e3893f202e3a2435789a4a02f42f487390168c3f23c430f899a9c9713d482d84f5094a0ad42cb90bd0d1e392c83e47d588821f5287cc20f163e0abc00490f90945405e15a885b8d1e207c40c8cf314ba) (ReplayFast.packedGroup 6 0x187a68cc1a9162215cc88d4ce7a302330e4a78285121931b6016913c973325ac216895484df0cac193816904dd2c4622d81a895b703dc8ba4a079f9e09da424c5c10b8e0d8a2eacfcf04f507ae0f586450ba91f56473896d1daa250a2eac5d5023207ac7a981a9092a0fac25283390b2e281c2798125109209e43ea484983520fac08c81eb0baa3d4c50384f30672165c2e085cd10920e22503c64903d517562ea864503d5280e4cb8c3f12c517562b981a909ea129419c85970206429c5a7901710550a7e29185251faa001a0f5c1a90baa0ce408c81eb22be136c24a829f04f517562cb8339035212940f5905521f606a424a811904fd07ae0f583310352129419c859706a60d2c26a85d50bba13d4501913310b5280e85e8b1120b6330c63641eb835204640f583a7892a09fa10cc79b100506a610c8333035219141d3849a8aeb280c48743a7843206a400481190672165c1d385751ea6281c56d834b21d61f5256dd1451a32010c3248362940f3d4c19c834d06a6165c2e083888aeb0e9c10c857503511f4685e8d448aeb13d42ba83390b2e427a2bac649069a13d42cb85c11732439c27a9158874f15d410c83331cbe06a408c83390b2e0e9c3e88523000e19242b98a070ba617241318adb0cfe2b6c82587dd217a412440f8cf320f1281e2b983390b2e281c2e38711222d281e2ec86671fa9280e4b1897311ea267c31088d88fa30e9c2ba82190666397c0d4811921b60ce42cb85730fa2174c67347d189ea0ccc72f80070836128407786491dde0024501866d0cde192c10b8215013245b40c580e10b8e00b21d3c57504320ccc25080ef1cbe13d40d481190672165c3e885230d961aec0038f751faa18140e683a70c92219c2e980b1140e0a0456d91070882428c656836915462572433c3a702fa17641a481aa8fa315d410c83331cbe06a408c886721b61f426fbc91f097224626a2c96312e6267c79b89968fa313d419c8597000e106c3e885d30b9e339e2e4906c8fa3429c19c85971406094c10a8573031641ac2e390f10fa209da501c3310672165c3ca8a03214a17348584a03a14e0ce42cb8b4f105a20ac4188cf318622a143e590c3140642f48928d029407165c618903f1a8a37dc4b7913b187d219e32481a88aeb08641998e5f0a32001c08c81a91ea6128407785751ea6429c27a83390b2e15cc32586b1188643344d646b1a17a20b44158cf3150a159c4cf890922ee252a2bac649074e0ce42cb85751c5226b46048a11214e1c222bac649074e0e8c85e86d509ea0ce42cb866d0c96158c0b4854d12da25ec48488d31886280c36f43a78aea0d440d5cfcf229a011a0d4c21903520ccc24d41a984320cc4199800902320ce40d481ab0942397c41b869f0c9e15cc32883a70a461b1c35888671e3616540c38ce69e37175c42c8ce6874f0ce427a83a69c7f25c4220897e874b08bc48c41ab8352086419981190b2e397c1d285230a36001c0d586dd1faa38fc2ea834b224d38fe19c834d06a60e220d5c3331cbe148c00380090942346408988370b2e06ac2b991271b530d2c2ee41ab8356078489f4a2397ea234236dcda912310e960d483a4874f165c71f43a589ea165c49f8c4721a906ae0f08325034e07520d4c2190666128407781ab0ca2002432780990ae6397c27a833102320ce40d485230a36001c511861d151a44cc2ca8eef0bba05f40e48187074a0e9c1a486db2202011a511c5d50bae0d24023829f03ba1a7c35883828353086419984a10356193c2b986511cbe046419c8a23069209dc14082971e3606a279bc60916d906a60778eef001202642ee85d509ea14a4240912f030a06a436d4f1b8356046410c83310666288c25085730692175413b8297067213d42ee86511cbe165c28c8007030641f463690590b2a44ac781c60519f9288e10c8333094203bc0d581191446011a636c99d0bc63c0a0d5c2190666397c19885970356148c0038573224e0d2c2ea8b0ba26617720d5c2190666128472f84f502320ce42cb8b0b0ae642f40d58c6d1e360d242ee8659200642d46218b0d1e053c6e2b9811920ee1962636c573035631b4148865898db046413b41ab8ae60d3c19c84f520b642f4853859703560a0414c8fcf0d2231b486641ab81de0d3c02385730696177419c84f520b642f485381190b2e06ac78d90b52006433278dc4f522a63c0e4ce854d9d1e159a0d5c1e31e061464003914d035615341934f038dae281a709c29322992c2e27a83390b2e15cc87a90a7161620b45a7907c9adb249415c894e95f32be44634a9b88822d6a400c4b918c90e0e8bf81c686bf08b411788e285d724446b6890a843308640f583830232191417583391c263c6c1af8f530a46165c4008817102a19fc54d87ed166612e479b4a9b8bca19fc02c85970b82173c43b86230f9a181c35d8f4f1e050d7e8538e131e3613d419c859709121da440b88050c1217947b491751536171c2e4835f14222ab440187cd088e20843f8805120893da678d88050b2e17046b6887690df11045a446dba07a411c89580d90db625c4492886f12fd1b6e36d8f69143e234a8c0c9a91546267267ec6831c0529ae00b8019043e089c10d881c843315cc0f58383023229ac07a80f7043233f26d2cc430c123692897c4170836165267ec33905d613d467e42198672)))) (q (q (ReplayFast.packedGroup 6 0x10e2645cc8b15c5319687d887718c917c619f896488a7110419f8ae315d61f742f88452a1bf25d44b2833f21bd1016202868e998345cc49f467192c60cfc3388cc0a30300148c051b78d962c628dac99120ba25ec6788d909d373a6c4745007a00e44728d9c12d0e55114e533845317cd46ae40f8d8e88a746ac22951b1a10e26828d7c4cd077e126a8d6ca31126d35be6b78bc8a357043c26351539e0e454a8d4c223121932ae655893aa34f0b4c16a8e10a34b38744bf4cab995646663268ff8a2b73d9426786c5093610545d486bc8613017c18450a386d631627fccbcd126d3da61eb90a2995732ac49e40af849602ba655d1991ed200042cb915b127223848d08607125632ac0ec8ff8a32710543114f699ed2464a8d1c419082a0cdc02d51a18d9a2c628cfc6cd153946668c985970ca624f432e88090fce2a148738c9f094a459c24d85e5233113be03d84ef09460f8424f519d894a2dea8cdc2e31a2a3fd28ccc3b71aa9456e8ad86071271465e4048a85101e286c64f8aff22ca2fcc8b34fe99fd21b022edc5db0d1d457e35e81d322bd464e49e8cab232624e28cad155015a3e428c9c7bd126d464609e814701bd463e53f868ea31b00142f787eca317078c1924c11804e30428c4c97313022dd4487486790ce016a172c13d05c903b60768005077e011a8c3c3e1094534262208d08a30b0b5475a5183888221ca8c0c0070fd945fe2be899a953725744cd896d153625ea3b7c785000e1dba8b6c2e10d75457e1718c0c841f43ac107515984ca0cb28a9c2d50a4a1afa8a6c2df1b0b001c002883896ef2ddc70f4001800236144d59047979a26820adc12b02b536160008d85133a411c4cd4d85979a165c2f18d851345451647d823d11894506058892ea27f36444a241b1838606fc0d84d838c1a15a43e78aad147e1fc42bd8d830c6944f64a6823712153a6621d83ac8f7b44f44044517967a27ec3de86f30a2e009474c513d955a097a3ddc41f0c79131e01987bb098d449e1138206a24b17cc25e8d0280230044407511b846e3d0a88bc2371181444626684370ab1443e2978972a21714bc4c0510988822462763c0071d8d44067e782c70655000e556800299031a0c64050fb92ae14044ad50db80da01a429f50d5897a17d468150cd80b60f12865c26502d20cba861c8390972205285ac67d103e3de453650b185b20b5c7084ee5800a3b92852c3f70af5428e1ed85668f830a243e04f7995323de284fc9cf13f642762618f5f0d2542161a085f50acd42061ff83baa0fb100c230836ca0f3203c32e506d8272044c0b5506b8fce2a14668817b14613216642882ea0b70f0402c50558482090c45f504b969a2022823c6090b2e3132822c7eb105d405e0558016958f3ecc20187f318622b1a7b4c5d1228d3cde47f8227122d3c7e480822712313a6609a8e989e3708ec12288c09d3304bc06040018b2e000484e4e5f8c1a18da6e5cfcf201900062b880009adb087410a825122d9352e14982769a6727dc4d14c338dae0cba5a6c7e70bbd2d0e6b689aa95ff21dc4b149c5893226c619b805890ef255425c895a8e6b19fc7d043df9a6643ca000c64d000226ac2cb865d1a36269a0d3caff0d51000632a80010ba21824853859707be069c15a86a9105a2a8432e8c328bb705ec2ef43dfa14e13d45a7882d18622a8432e89a312c22fcc4bf41ab893e126c07783c1008d069e0d389a313521824853859704ee0a046a58dc4834f069c00085d10206165c13f80ef008e03d456890a704ee0a040d589a512c6205c5bc83c1101e0cdc50d89c483570f7c0d5805887bf06ac401805b10ee2b947fe41ab8782176a0d3c0010ba2165c13f80f701ea09dc140829307be069c00c90c5214e06ac0c091550786176e24d841d894a2d0c34943dfa14e165c86281ab1f22085412a80ae835726c46e5865e82f712941db849a8003165c00084f5214e2d3c4158a8502f606ac4d482eb8e2237120d5cb4f105a30c43048e0305d608ec4fb88f08003165c0bd8421000105ee30490a7083a2d32000c0010b2e05ec30490a7038606ac5a682768357107413b40018bb6040c2cb865307be26a488785e5169a25c40d5800101ee03bc40680470782126c19b8d4506ca265439a897e83570114020827f035603dc4ea8e10969b0ad488843df8bb6429c08185971d32182420e800107be397a000c00104f10f7e07b80ef00b2011c1e0849b066e35141b28b4d07be197274cc597214e182420e85db020601140208e99035609dc8428281101e286c861859722813a668538609083a397e13f80f70316275455b878b1dca08745a88a7293ab275402d441d856a107435482c5219538460028f1e9a8b1334884486781ee219c50a4d338786016a68cc3c3000d2e4e1408ce8962301145c9441d9baa42144038aa114ba107253ac80b04ed219e25183e1221521267088276883b29d43548e31165222bc53689a48353070c1594103820634640d483eb08b621221d1c81f210220821b0cc0d04323c7a0f5c00701ea128a08cccf30f8d040e68c8645162215cc0f581191a32040c7a98c148207040c0d48573094a165c699893c82072c440d483eb0ae60d8c68c85d306c20e8c1578e9903d6129408c83390b2e305425184d101ea13b420e800702063dd44334103a14e040c80b86091dbe) (q (ReplayFast.packedGroup 6 0x482c5ba8e1f08ca14e4095836b0e5504fe3238645217a474404b813f214e342209fc647012e4744126865b243a2694487899f135a41d445b91c7117a258c66c912d2496236443488f50ba604fc88748699ad621a47e1524b88822fd43d38ab10fc933664d682531586026c44c8cd90e09492633f91de90f3094c03748698882088c2d288790afa32b405187dd0fc60dac53387cb241621a44fe4ec59d8a350a923c99b129623bc4cf85a503b219fc3038d5ca48b181c6b8c9511ae223d2921c6a324831f744fb523f807609fa335c66b134948f677d8690a477250c4b689750722239a91cca5d19bd1e8622087a0812f025c4b75237808601043004d2d92de34b44b9523580ea2502126c64b049948ce0ec8da49a1b21543c58d0d14e548c630989aca45f0a0460e522da07a037259bc285166d48ae29282df0d790936323824c99072a1422546338c66273c096853c849b19141268901120e2424641890ea29b207c33f870a98d30b7416f918096770b7416f89c894cb0b748a6424d8cb62cec4c08997134a25cc4a888b70cd23ec48e389ad20ea299412684410b3232b41b587c7105a21a433c89fc977728dc6aa4b3b8cfe48ac59d897b129641742208c5a967731a48b2897d128a2eec59d4c69a45631a422091d4a45725bc4b6867f12862eec4ee522981ea489e24f9225901609f2885d10b12f544b68968926812f025c4ba522388fa3bf2910c52f1295487690e893a8a6f0ebc0a7841f0a6d487e0dd81b70392063290ed21304c51b9687586e49913026c6448e2ea437181c2f18d709087210c4164d718b3235c46a15213985e24ea80ac2552029473e1338df38ba619ea617c939242630bc28d84f5212a24fc30690ef1be53d6e4a58b3711a530be9098f5b239e1b2c292852309ea24bc4988eb505a61aec0e68c2f04d20cb40a78645126a439c49e90eb0bca390c3474c2f918a1914873893d21d617945ba8ac90d1d2dce6178b729eb73d6c90cc645127904fe23f80270ba636c42948149027e34a290bc005000e200a90ac3e908753d6e3449095125643ac3448f5aa4270b9449d521183c605dc5e5520f838615da906c47b02c21572203c357008d0fe620383f90c75482e04284bb08a1465604284508723178c1c84ff39fe64652629c24118a5364e0a58d928b3b167457152098b4a27da903c29b19d11f9611287e49ef319f47bc43a3963a0e8a768c06d1da137e62208df887231a0c1c848638af2218a338c2210ce13a6600a8e98a32b09848ca50f1a14e43c2629c5b118a53c4e2888f1295eb0dac57a5007848e401a902c67f22ed480e1638276a0b3017482c5041800e410205fc5bf017d299625d8a64a31b001c8c65077808a41da53ec68514f937962d78de497c7129c5f14fa9846e3ea28cfc521233d104e2098a14a06b093c81a52018b36197a829c2ed20a547fe28d8f64a1030f2c84049b983da26e28fec3cb077547ee35090a8a0171adc8054035838a00d25e5c265179547e604284bb179147de034806b060d47d628181530a7147ce30789cea3e326bc5cbcb97133947be2808c80a3db266c4b7899323ce257a7eec3651fb929a65348922a3d70f8c2ff51e99292479c4a04d239a4601ca638cc711341479e2f18b6c85cb191417251e58b46169447242e58c8e0b928f1cac916e9131e1eb84c6a3c3183422085a319152a0e04182251505473e8e78938a3bf179468451cf926a24c484a893f0a022d228e4c47d04d619ea829d1db04562302793cf270ea53d6e8738c5b9df62cea188c3090d810b9649e893723b20b9436a8389127224bc53f8cc112621ae41888605239d2c8636a847d04d219ea188c6d508f219ec134826700523d4c590919f05a63d6c18783b1086a001c18842e5926e24bc8ec8389127229fc660893112563d4c36486b90c0a074c651892d08f2414c172893919821b2433d855d043e192c13184a518b60a1456b826b1189414e8ec83890cf6192c12b91c91ea60ad482951dd86ca107c1d5400d801a24b28edc221044a231a8ecc93d125e29fc49a90e723af342449851d59df627728e9c005000e30d47b9804307c203e424f51d1932e26444c9852f1331443e23f8027182a30b41da4097a21e25b203cc079022a025a8b0cefb22c132ae4fc80d68b5716ac4774389995619141c451c392f6251476a88e8a377178c4844eff921223746a188fc9a4300247b984a298e324444b288f70c42236a5e8c33500352f3e617844e972325947148d2095d72e446804389871224e2431c90711fe31c484c467190c6298a229c78b000a046a1c4ccab0c8e32ac32491bb1dfe0e2449e8cab0ba6316a1c4d1c91956165c2448389116e267c4b98963130219c429686c917a2114a1c4c937239232ac2cb85ef126224bc496833f07122bac3028bce9dff472465591bb0b2e12248db8eff0a5a3d4c36482b50d72470c2e9893d126e414e2f788e11256414c47d51c38c0a470c49b8605125e17bc49891cf994624b277fc93d126e165c2f790eb12563bfc47d51cd867e3b2a86fd0df1341472e45b899f12c626048e38452a393330449e51c78c1a26b28e2c60d1341470e45b899f12e6258c2298980a3831b5419351bfa31223628dec3ef0c05360e4cf8d83135946ee3258caa9d33006c02d8e989a5b25544b58d2d12cd46e6204917387ba) (ReplayFast.packedGroup 6 0x110433e8c4489db191c13186450a5a025c8e5925316ce498488592550e222cba086c16d061e047436a86470c9619142768479239e444450382c9058e043482044ed8c8e05b4187864b0c8a13b48b385ab012e41bc33e91e089db05b43238645016213b415a90a71dfe437a276c489023a14b40b680b10c8a191c32591cb04ce0c3c13f8ad101ea03bc93084ed1f9e011c0f191c089db1334887849a861f047436a82c504a62b0c10a8517061e146428e9154861f094c162811d0daa0c3c276816908f644447e783288a2f072413f832d02d200ea276c253058a047436a86470c9609fc18789f9164205a423e922301c10c3e13f803b042d05b6323864b04c6191408e852d0912025c187837d02da13d428c851d2082160c0c784ed24a6155c28b4583a17a429c3098a23169e20ac5428dc513b61d2486744ed84ae305a0b6c6450c8e025c13190a702da13b47148953134247544d644eda4a6429c88584410da105b6276830f0c8a191c325811d249e160c15a82d702da440c4e8811d0c8a191c0b6843508f2174c56d861f893e128c87c84110755160e08e8645249e191c276830f012e09fc5688a9104c6191c3228a230c12184c85e90a70e8e187c25283650d1e207c4108277186233141408583154a491a30fc64515a209fc32390bd04c61d1c25284971b061a3c12c881f04ee44746798281066e491c19c8ced0c3d1d1e304849b04ee0edc1409247145e1d22309d0bd135a184c3a34a9190b241649364a3d804e09ac08d430f8c8a191c04b864b023a14b424491cb061e13d45b3867d217a4882187c489023a14b43228647012e472c325826309da437c85390bd2216182492b844124d20ad415c828513b609fc5689253103e03d45798a3d04ae0c3c5488216947b3f0c9238a3d0a5e257a187c6470c8a21648ba83c31fee0d8c19b410d886a15642b0830f094a05a433d8597217a043483441df886e152c7e781df1c0e011a8dfd10122162cbc8bcd25511b1043604b8029021a41bc6c1d10b24aa478c681410d934a043419c8d82a26f26b44cf8951072223d277fd26b22153b8e1e083f08ce30a140ec867095070a1454144c7930226b445b8951124e243c46c92630e3e0a0c3a78a67237e131c89b49d193a2288a6b8d20513912c062d28f4e93a342f430487470cfa1aa4415882f150a33146c790cf0e920a1477f47498a5e25323a3c9a51ae2267a28bc5172216110434186d18da245e44e846d18d0625446f48b008a2f269c4c188bb12a626844d6891111b6166482985ef050a3b8c56b86d1165e0d0426187470e9233145538fb30a2d155e23c85d3004e47241358da10aae3bf2936d10322e9498e4a882b924c5440e21a83711a32440a935c44113a337a44e84af9928a2be448a508fa46e04fa63ec9d5069a016a4ffc7ff1ffa485c7268a731dca0284041822518f916ae4ff895d0b56266a51eccf3186228f48474b9197222682934c943129a25144a08ca31295003e3ff8ee523023ff490b8d85001e3932581c67d1605499e6a281aa9e8b1104643874f1e8a082405088c6a4cb01740308bb304fe09dc0da80ef0351498e4c08973121e2a0c46c510192ea260c4948911165e236a642c609190a310a0efc1df2201498636a8b2104d205a423e8efd244717640d7832c9c3309a40b4922296cf269c4c18e2912ca26845ad8e1916cd48865a7882d105630c45429220a4bf481484c525d894a3172887c02b21be025c85391e10b2e443c7e792031a3245d2887c045221d496e36a816908fa15728f0d10b088242f48f0899b239a257a8f0d10b0a5e47844ae5109a212246a81bd0370bbd31f600f8c7c834f19f40d3510ba21625f292ac8d50a5e234a910d255159545e68bc82b924414966910894ca4af1824354882d105630c45428acb0d5e495661d9098a1bf269c86f859913412c063048b00a39726944cf85992395494e494912d1245494611081f8a397472c4d2524f81ea0b6413f5247a17a491a926c80b1ea1401642a9004a0d3242c4889069121d492e45589fca4670fbc300521b9e5a09da8f4c25f1341479602f805d01ea015c0f583e10ba9471e0c081b88c43250446388e31296188447e516792e6267c4b1833f0219454e3498d8f0bd24172887c17f243d42ee04180c2a0fb0ecc1d883e508753f0e8f288f10b7a257a76ac949132e48144834afb89462bec24f4d6b92a23b5447a4cd989ea42ea552caa51299288e4d389531446268260bc2d7182d2a9647885e31a85288e90d88f6917b47a44a548798442081a126c9152466237a0b6c2d705b2410209fc1c50565047632d921d049a04fc4b3897d10f21b2c16586bd0c8a48ac35d852322ca26043119107039a327c40f8c31241223a41338d4d065a0c9c08e816c90f304fc322896722ca25e44c18645130219f44be889f1e2e327c40f88191862297462185070a0a1c1c3bf8b5520fa2a9209fc64b027d21a604b91d11336269c4d291670bde2f245648a5a8cd726848e28bbc827f191c126865b243a04fc36582cb0d7a454c35d84f50a4618145d988790c8a42f443484410cd6264c48388a71322265c48f8ca3108e256c47688731a9a1e9c511486992de226c058890112da25cc4738847123119ae85e86cb05961af427a82ed0cd6098c3348277050212e42208695103e208c3ce8af30f96))) (q (q (ReplayFast.packedGroup 6 0x9fa3edcaa5145d1f561b989d085d70bac3e8c1a921ba043436881a921261b6e07a814b04fd0bae323810d0da206a428e8adb0a2e424c568801b06e61b6c17591691f82435a175d0a7035213d43ca82eb11511e5640f881919e62974621897513423c744b246db8352043428e86d121262b6c28b864b03063a2c568801b06e6486c5b646d18c8a043432581a9082e106c6f8858b0a32018402f85fb0206184c41d924d08251ac65f78ee4898f35ac4cf4273a17a20ac3588a85067e30ec4a041ab99e61e742b3833f12ae2dd446441a9821a06ac0d480610c8a09cc26385c10bf6040c309917d01ee2b4425182c5082a1e52263c10d09da126c25184cd01ee016c1bb83370b16103c263864706c5131e59086d508f20ecc8e7802884e704340d4864504e617042fd81030c2645f408685c70b821724322865b214e2b4450a82b5094a48ec2638b670c12260c4d68d1712c9131e85e90a70fb61a3c4108819198a297435487d112a509ce0d58645021a06a4325806100be122417284ed0936128c25284cd1a8a03dc02d8377066e162c2078273098e07a432385fb2165131e2528185016a131a333c6db12cd131e0c28339214e14b4131864706c611e41d98a3d0cce131c142894312a6251448a91db1e8909ce2c586050672192c853852d0cb60a041318647217a0d8c23c83b30cce1f543ed8693103e20846798cc50da209cc3e8c8f71a862682139c2730e151b464a58daf0acd199e85e90a7030a009c2638693103e33cc3a2856f03933d6c4b641a98356191408681a90b8217ec2e4864b049a05f48be81c924ce01147098293212603d46e58666839307240d44667849a45f42e485c10c9605f432285fb0946127c19a8d450da2418413d41c98fa2043432585c70b9200b40d586670cda19bc78281c904fa27e4916906c915326b459789268fa304342e381ab0c8a192c3e884390502170485e85c90b2e429c32d86670cda19bc6548f05094a22a40e4c1c904fe08548b480f510a9072655282d7027a22b20d4c1ab0c8a04344e8864b049a006c4e9833506e612942668d4503d6017456d81c90c8e17ec0d486d51c263f3c55c817c835306ac32284d1094a06a413b4b1192023c7447f44c7935a249c4a882b9098d06a6086858d0c0a192c32d828103522c445b6c1cd24ca06cc135802a8393192c853865b0392061c0c18647217a17ec0be8b1d038e384c14088a9962222a4349881f103233cc52e8b670ace2db491d833f0c1225925b6cb6d12ea38a467f896496db1a946214b678c122682454c9ad11522cbe4a882b9226d2c4658e90bd214e1f543ed91c31aba11047258d1717a623923edcd6b1f61093607b824d14291f4602187da89e713cc0928f5087473a5c4744273888218248e141ab835601841d1810d04e60b143e8841509da1e5620887948fa306ac08686450936128c58880ef01ee011c02d87d106a218861bb833684e706ac322864b0c8e1f4407b9225142909368c38c8e83570e8c08681ab05920b1c84941ab8c8a043459785c70b8243c42fd83a3214e1724325817d16ce03d407b8273212645f416b906103561294310824c96cf192c3229226965f19141d1810d15b6192c9144adb8a2e22744f6858c954b074c3124a918c121a0c2f185df208a3372517c1cf0b29288e00c801b0b21274e24d849f01ea2f4428b480b901609ea1d1c64515a20e8c32387d1821a45f460a861386ee274a1d1c10d0c2619145688a231622191c85e84a522fa4794003864b152217242e390f10fa246d4681881910460e8c52e87cb145e0cfc4b3896b173218b2548c9d106e643c43e891b519a2207c679817f15062c745a34a8384ce060c0f081b294eb1f448da90bd0502454c40c83a314ba28bc19f8da312cd28be4ab8d9112b5288e3098a15021a45f46a581aa8c2719143258a750c261d2450a805a849b42f458e824d0fa246d463287d5117a0cfc15c86b10d511d26030805f1a32126a126c91b123e14041264613821a184c2e38ad11445184e322864b14ea1914325922904fe03bc0b78ad10c8e043424d90bd212645f419a89d10e9219b4337802d22d23bf43094a2393a20dcc8be49d18b22162c0e886248e9317240c185908e8f403c42946d18c4a1e52310cd8d163a18245c846138c2618846c646718c122662310c60918e1184e3ea86210c2627644bc88ed21d22642309cc710d06470c77b85ab9232247c48b8b6d1241160e3418dfa8aaf25b44bd89a120be39a228bc5911766162a0b6c5c902d913b620a84110b150b962c684190b2105b61bc80190b21043608686470c96191408e851b05ca3d4c36486b905b60b7478084ed08f205b421a84150ab215842fd84a31a8a03dc81e827320da28f40f490b2861f0a1428b416d85be0b743c5800502da28f418744ed821a191c322811d0a361b2435c860505ca3d4c27684150936128c26680f706c6468a28bd0bd0d2a335492344ed85be0b7490b8a6523022adc6068ffd0bde328a187c2df05ba0ad47268a65167634346068ffd15061ffa0efc415094603dc8d1416d85be0b7415a8e4d1676343460686711dc9043632d8263185e191c32582630c8a0474244816d0daa0c3c08684f50a3214742768479012e494c82081df24060a047e784cd0ac605a48df44ed8c8a13b41638ffd20122adc90b8c0d1b0a) (ReplayFast.packedGroup 6 0x2f344cf49db8c3a39bc35c82d30db9211687387e7235a35dc4cf40ef8ca603ba3a0c61d03061632077c64901de17567fc893a8b0f2f34484449592760e9e855880910222a143e58c9f14050e0e2f1874086c32a1449e89db12550a7e309800684e70b741d3424d8b0e0752077c65301de0a7c12681031cfa2f642fd424d853e192407789d10b2e09342658a790936285407a864f1a320edc1ef88530c0a32a2126c64901de27441b08383094a135468786050c3609cc1268afb01ea33b21c1c64901de274414f85970936127c1db80f50c9e343c302861b19510d8607789d10c2613cc00340ef8ca6148c14f86490bba03bc85b8103108a44cc5e840ef8c92149429180ef1a3a0d765e6918081df0a7c32485dd0a4618740c180ef06f21652077c6490a360b747ea835d053e177430e8d8122660cd425080ef0c9e17ec36e83f11f9e07841c1804686bb134c26a84950baa1b7214fc29f0ca60d844e8835d1cfa21ec0f54361853e148c292907f0a2d0a7e14f8d6b0ca634941b04d6b93a2355e1008fab05b6186c2108d0c9a4b27442658a790936285407a8d1907be274a654d1811c22303451884779aae19721b0c64f0cae0a7c3248ca90596343c30d824d0c0a42f44e88361093e03d490b8ec7000e38448c08e4d0b6629ac23b436185960a7c3248d0f0c3609344e884a509a60d8407a85d484e742f44b08995133a26a433f85af04e50d86003836099db08646064ca98c92343c30d860513a21b749158a731c22460460689c9184241ac404429f8ca60a7a647c99d0bd226a2622c183204d0a7e2928523191e3114100829e991f193c64782cb0a36360429285fb18ca202c1f88a06991f0b2c26984950ba9311632786490cae148c292851b0dba311430e8bd1139200146068e4d050a365a638c99d12ba264476d88ee98cf26744ae8c5713213196291852513a531166928f708623186c1884c3ba40a23ea617c2e11fa930ae17086c097a3148c292800697230a149284b6d9f8634044784b2f84420a1463b920495ff433c9234af9800a001c00a4ab98b622cca541c5e515052a7685e89a5248a267a431c86312152a0e4a68949246a251253ac5231575282e1688253141528be36585251539288e36884ed0945274e1bc8516938b061412b8bdf1a8d19de49689370b5e19da405c4ed066a145a33bc92f212a24b48e689368ceb2be44a145758036006402c86250b1d05be059816f09e703d40e4c2df04fd05be05981c902de0b6c56880b3039205bc16d8201021a13cc4e985231a1a3fb433a8fd489e707240b78201016604344e28523053f343430e83a0839302cc08686cb0596191478086bb1faa3d4c14f84f50a463fac7fe8d0d1d8e36140028015181a110425c8c9f103e208c3ce8af30f962f245fa8c3f0a7201fc3ff8803029e11fc06c416f816613cc2918677016613cc05a810d02de171c2e4802d0b82165c29184f50db6202c16e8fd50d8619cc33a864b023615d40e4896b1286239c4aa896d047e232a0e4c1c9219e2d1c50888211de63b520e4cdc7103e33cc3a28b4703922422405cec71b0a27248c092171dca10b42f18f1d1da634020b7c0b309e6148c0b78677800a0b74568416f8c8e02cc27985230db60434511816f0d8628bc0d5c2dd1fa905be36d80b309e6288c05a852309ea0434517861d05ba01642c586bb06ca0cd42c6864b030600b433b816f0356098c4b389191856232a33bc80b094105be07789f902de3bbc33b41ab963a42f42ba82630cfe09dc8248281103e33cc3a281c903563c7457f4a2f9d8e36145178f70944702cc2798523021a28f40038a22947b187402c83730b1513ce36d84f3138a274e08685c70b821b6c279810d016627444e98ec7115a3614517d181242e18148f349d38166043430d805b0c26341c60a44f3821a02cc4e880f7142a0014251861b077e341c27949d185ba39ba33bc67701ad05be07789f902de03624e2c0b3021a22a6511887b15b639bc003487b8c360ddc2c546db81660434364851b1ea61ae455d864505ba18145328b3b181a179436d85c90b82171c7728c69242e350c7698f1c8db702cc7a9810d0a361b2455d82dd000e0014511454b95a201621b1c67d18ce1a9a0d4c3eb06c502ce0d486db016509ce21684048167191408680b30b8217ec08185c70b9209cc0d4854b10f645f407b90f1214e14a486e8a75225e40340c4487b8c2614a22a5c10d016617242e0864b02fa17ec13981a90a32424c1638e130a962b448be454b9a8a09cc08681a90a32424c05985c10bf6040c004887b0b0e0cd425080ef008e0fc42a58273021a06a428c9093058e1b5432580b30b8242f42e385c9005a165c27a8d6d0cde3864901832d0502075c6d2910090f70b1c3edc33709320f042ea40b3821a06a43688adb21262b4428b801b0a520dcc13b810d15a206a41398b2110f6192c85384f505020a4c32390d702fe440454180b30ae91f464a882b9124d1e5648d910908c91b4620b841b0b1509ce322827285d726842d7896484e71f440d4851d021a0bac2e385c10b92165c32586d109ea424c3ed858704e619bc16b821484e7429c45487951b8a433c139891111f223f446e82b9072109ce45490a70f2a371486790bd13b6250c4a9827318851f6e175810d0b8217ec08186d103521f6c568883b938a)) (q (ReplayFast.packedGroup 6 0x135425286490e4503ce03880e909aa439c26984a5012a03bc32480f30946306c22b817d001234841e28fe908b2187a0bec0e908ae025407984a3183603bc32484d513b601c487384d309ae12944ea90cd0ede0dcc43a83ab0b9605f48cd802881e703bc04a864901d213544ed807121ce12940e380f3000a186c7f488b908b3172c0be41c781de03a424b85d708ae134c74c417da17a3bfa074c0710c9224ec04a864f09360edc03880e90a9503b678381430d8103a60778095093e193c24d80710c92276c0748045008203b414f87851ee610442768fe90b2a172c0c440ed812a127c03880e90082217402280ef0c92193c24d8c1b00be050c09c83c50d7a1b041b986dd0c0a03b467b821d1a2a00a42c283ae81db127c020885d0c9e439c85e85fb0936306c1db857f01da117c23a8a2d101241ac49b40ed88b239641d587570b2e05f48558809101e2a146628dc50c6e0a040eb81c681d3192404a849f0c9e276c24d80e901e603b2074c0ef012a192424f864f13b6126c03880e8945b1974330913919dd1d5e13287568aff33b44878927108a089c65840e993aa126402390cd01d2001a24cc0430782447a038c6570ca60254077837d0c92111c2448071132a26742f1864f135215fc4d789a30c0e41ac3f88635084a1264252849b076e28d41408dcb1a1d126633f8c9f166620843f58499146115fe32489a913a2343c302861b1c2203d424f84a3094a0edc64f8a2d146101c604a86491752134c26a8c110c9203bc04a8ba909a6115c22d84d51a1e13cc65489af217a12945fa80ef012a2ea4269845708b6192426a8d0f09e632a42bf80710c4532a630d843b1361304616d86bd0dba3f3c60e4bf58d2e267c48789a50c0e44e47a1457f8832103c2bf407181de2ea425284d309aa11d432489af00c210ec85e8bf500e233cc550865f0ad2422a5fac90f124e26945fa82271f0d2fd685e8d83134a304462c4ba9812a192424d849f142a0edc07a864f1a1e10548918bf50c462ea44f486bd0dba416c7e74bf58c0a19244e88d6d0b2e32a251ac67f0bbe28b46e249b193a228cc57c83ac812b194c04a485b981a35c472647db97ea249a3b9c7111b8d152e8738939137a20243f391511aa909ce113892282a305446d540958c92025449d8649012a267468e864f135209cc302861d135e152c4d142738c92347416e89a915a209cc4d78649133a490c4d1454b8d463b7a139c6491a3a0b7407786bb101a1f6c36e40958a4a148c077837d0c92111c24480950c0a193c1398ec7230216b41c18ca910b6109424ccecf146a47f2249c57b134909ce04a861d01de193c35b860506fa1924223848904e62b44249427381de152c04a861d01de193c302837d0c92111c2448273092726bc391865d0aaa202440783d7143624e42bd83430ee61e3442283fd23f909ce32480950c3a26bc32786b704fe126430e86050cba20244078a1b04e615ec1b289b084e7266c35189a4812b02542918525092600141398ff88927025426a84a50a4a148c2499181181a3c0633f8fc48927025426a849301de19242a584a500b2175c391c9af0e453bfe6e7866110122a143478d8287a30f5c1e885349c0f203c50d8b4b93ee24e204ac0951ff121665d088f88baf0dcc19b457f87560eb401385d68a970d2c02c439b80520eba04ac5250a460d7432b8b4b05ba281c16e809504fd0e666e3890e812b0b745a580ef06aa1aec324854b10b2149427a849901ee26c41aa83f100860d941cc839b08be02544d7865d101e201c50d8aef1c0e0bec04d846b0afe25f2703c27706360c8477e4b4b8c92193c16e86dd0d75152e32782dd01de192435d86dd0a961f6e1a583730fb506ce2e581b290b3193c2fd46af8496085a077cb4b0d5e132c24d83b70c9e03bc32488591c0d3a762388e9c90b31abc5a5885901de451c76ac6cd1ef521665a586af0996126c1db864f01de192442c8e0792c2268c4d4897f0cfe181c2f2903717e52166703865710b1372e4f4919290b319245a586af099629e424d80f5018e26cc6e580ef1daa21644a088ff1def3cd476dca87240921663248b4b0d5e132c53c849b01ea031c6e580ef1db5031e7d582db082a448c5d9821510b2087413880c708e2117a76dc9b31daa169c32f8809101e2a1450d925f15953b5633f894d1216179414289e69b97193c07790c48d5f193c32486af01de36ba431c2b514c51abe07791470d5e3d346e582cb20ee192407786af1e9a372c26a8293094a307483d8863218939f6668899a9b97192435784d501de1b7473e82b505b6195c54189b31b9539f65a586bc9c27166c2d3895c8d5f03bc35791469b9741ec330880f100e286c4f78a63213136962d08dca8d5f194c3248b4b0c9e126c1db80ef135e42f432e880f14361abc68786050cfe412a5a5c6531b49218e4318c9f044e2d2a541ca8312a1381e07791469b9716e44af4dafa13626a26d2cda50a3603bc324914700eb26742f180749b4b19240778da5135e146c32790bd00ea1974404880f150a286c357867f0e221a426d2c5250a460b7468e8ab71ffa2b9490b407592c225fc4ca80751345365e4fb899a9b1b19fc4f34d83933e243c5b088f49adb186c14f8a330e8d1c8e3918a0296172c2c28b4d6b8b722572692c5af133933b62d6899e97b323d45f789509407) (ReplayFast.packedGroup 6 0xe2c2aa86610cba10442bf8e2d030e060c6e7457f99de38047aa8ea68aab110403a8a8d21ce2d5a1c5c1ad020601d4546861d00e20bb427a838b0cc219742cb84110e820e846e741ad85e6040e03a8a8d05a613d42aa8103132a26a42f2867f09721a3c40f882319e61f2c61f8961035a07762cb85c3168e2672081c07505a6040c330865d0b2e06b42cb861d0e822c742c681870caa373a081c55500e201d4546861d05a60bb427a838b035a13d44038aef1cd20d940ee8809150a170c2fd90bd0206164c6c190e10afd164e4ef80f7107515fe5e68990871720443e58deb100e2bbc70f8e6910122a14533861d071636d44038aef1cd20d942208e1f10221f2c4b18e63085a0d9c29e812b1cba1f6c395438b86ca110430e895b132e1e6c54783671cba130c1c58df68aab01c403a8a8d05a613d44b880b112e6239c2aa8bcd12da170c0d645558b7619744048a851b8e0a044b58c9f097a19fc5508d3d10221f2c40389ef101e33142f2889b05da25545cc8bb70a7a18d40eb814f0c163a0472783251d063444465812b025a094489389188a9704ac05c872a89af469440f44d3a27639f20eac873132d0646709895f0b66266a03ac07500e20434323819102de24dc0ea85b111c1064603a864700ea01c4086816f0c96064224bced3176d12566d58d00832324ac47d89370bc6075447081910ad10d860c18e8a83ab17243a0407580ea07542cf81d506c201d432a845b934649045568b9688b325f422bce4713790e9e8b28c9f13010d861b0865500e90d860f481d580ea07541d3893a822726744b8897f0882253c4ca88b306fa3c7408987cf0fae12dc25d8aef0f960d8423244118b5a195449b43a780ea07541bcc6551ff10d8621683671cf614f2179c071125d075630e82dd0d76194436e407580e2075403a8995121a25fc4a7897105e649247d689ae85e7268c9208a8505e6481432689a885e72ab48f8407583aa01d417982f78b4224e2179c07503aa0ab6703865c80eb01c427a807506fa075416e82ad136a26ec2d085bb115e25f44c9894d227a23c458984411012201c4088ab113de2bbc3e58e1f01360d84698815711aa4054491820505e62212156c1d50cba203c50d824d0cba203c50d81d5055a27dc4be42ad83aa01d432e880f143640fc15689f712990ab6156865d101e286c4fb865d09ea20443e58deb05ba0df432e8237100e2bbc70f809b088220443e589ef101e33141b084250c1634c476c863d02ae0bdc47888d5040a405449143619cd20dbc3be87810dc6382c8fa42ad80e232d432e41e9935e07a2126c72122dd07a632e880f14362f346cb41d583aa24ec0ea861d00ea14942918ff91c5a22747ea864d0db9064611981d90fb21cdc0c841d585ba187435d81d50db907762e5859283ab0b7430e86bb0d3227a20e3cbcd12d906b65688a3c81f3264474b88ec80eb01c403a80f9228e487207cc07500e2149429184f50c3a03e425281ad0c9a1b7435d8c2f039e2b6c8138597092906b608981190b2e1d0458e41198232178c63341199786319a089c961132a26744b88c3f02323c7207cc5230a4a187403a807109ea06b436e90e70d7630bc15a81cf209e071c813858d0b2a165c1bc83350012128488c80b501f2044c636893d127641341d38a8506c21a346e241c7a1ce42f433b41ad80ea071c0d686b50c9a148c2928b0b06f20cd400484a101f220dc6a0869e838f19343a0802d0a4a187403a8071090213d458e858d18ca061c00480b504da046c49b85e3038d06b632685230a4a187403a80711b0213d42ee818303aa040c2ca8379049a0cd477181dd0942011c08981ac83ab17740c1861d09ea350477781d5035b17742cb8481035a06bc7f68efd175d01d6292852309ea01c416e81e90c0a18745d98075209e34b46d78a83055a431411b821d220e198404d8c0080eb193403a89af0cba27ac8f642ad9a5a36bc541907b218a30844fa910683d30b7435d8a2b0db9071e0e38961132a253c4ce88f3047e235a0e3c65d100e2bbc33a8bcd18e106d64b38955158a25ba0bec0c110fd04567da865e81e706147bb40ef85be1b02074c027036903564c088d9121e249c11e8ba081a726e44d9890c818f0b8480c4095a2722dc4460407181de192403884cb0a3611b453c86530c9e126c2fd809506720d54891881b0206017c0308435082215642ad83b30d9a044c0b580470cae009c0f484ed055a26bc85e8fab22562a7457f8bc119cd0256038851b0996126c1db864901de194c32790bd14f211b422f865700fe045472c809521ce428442e805d02c2467c07681430ab61b0421b86051ee621141b9880901a6031c48689a9198626e430b40d3a2ae085c2c280d50761031e4d9865f0b2e16441d880270311025607780710996146c236849b08be29e432b8e5901a601fc1db86490ca6193c85e80f5012a3b544d780c701d226a44d18cc30c0e28d2074c9b30cbe2024542885b13d20a0450e839881a710d420880d2812b146c53c80f501de11b4265845f0cae396424d89d1053e02541e2843506ea034e2ad80d30759025628d89d1077e10dc4d888ac80e3195c3248071127603a422d80710c9e03bc07483590672192404a89af0aa9025604a849b01d2206c20880ef0c9e448c1ac85fb0206162a074c65300e2192449d80f301d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140c577880914ce33140d685ab07e61abc22088370fb6482c126483793ee248a3edca8b088219d43b6c9cf0e821d7e2f389fa8e832a2c75886348d5f01d408989b30cc2201c4f786050c0e1c8449188630d8116ae31180ef217d140e4ec8fa089ff01c44b789b513ed07a60f48113835a01d408986c70d7a2aec1659184853f27040c2828f202628ca147c185204d0a0e05686ae829b001445688a90c0a170c2d541138c9a044c0a6893a835313fc734414d9ff2044e03a81ad1aae193408941198b7216ec4724113829a0b7c0d681130716053416f811302320ad434d81a9132a253c4ce85e30ca223cc0ec8925045224346698b6b0eda1fcc1418aea8353053416f811302321a6c03881ad056a06a4344865d100e204c57786ed053e07b45e6918112f622ac4908991129623bc72583f3088219d41168dff0212013c3af828e853f053416f811302321a6c3a04119835a172c45c4113829a0b7c0d680710226181430d84d28227044c08c81ad029a0b7c7b8807510f6219a089c11900e206b40a682b505be0a7c7b883f30a621f6c459899512fe258440d81130ada140c72a47db829a14c43a0c65d100e27bc15a8bcd1242252c5318908853f25c44b685ad0e81046632881188353071c4b8411980e206b403a814d056a0b7c2cb87410352127c25184a509b234642b683c50f0a206c1f989b30cba0464404881314ce1bb45e6897b1156252c4ae8f610a060cec4fe41a985be03dc0d48e1113661f6a0d4c05b00e21d240d4829e8fb70b7c6348bf7242d1d064b8889b12d6259c6c28943123225b44aa8f1f120219741f98a1f1f52201c19e89ef1f6e27f234dc8711d4e23ca0a6c64d029a01d436086bd035a1a6c1c5c61b0c0a38444e48a331a1a460457c822d0bc6287c62985ad1dba0ce4772841f0715053603a86c10c36181435e81ad029a16ac34dc0f5093e1a6c13d45ab9c2227247638007242e274c5bc842d0b8a203c7728cc51db1053603a81ad00e2134c07a849f152612940a685318e8234944b0414d8ada1e140948383117a206c32e89b30232201c2d589ef0fb6053c298814d1dba3d7404d9127237516ae81485aa9037258419f899c8fb71974404881114ce1f2c29f842d1b56255c8fc88fe870725c45cc838312d91e164b589d71321134e6c28ec7242e479c8c041ad80c201c40d6810d0c3a01d473781cf00ba05bc1ae8fd91a0e47620d6c1ad09a625fa3c0c92f126a24f4081877d950e36d21d3c3a712f91d062d68d6a8b2724b478e893689a7134c0d68930874f26f454383a68a47089c4dd41ad80e212242c985230e8206b44d1476f935219fc6478d08835b26a433f8971132a22cc0d690511b6a179427f850310421b8c3f5879123fa35523a0c0710b26148c269892f0e4724e449e871993ea26f233bc22d12951776116873489a719dc2c9852309a617742d086990b76207c4788aa10cc2087c32a890b044e305c49146b58b42264a2eec5930a46177433b4699932636d44d244d3935e19744048a851966134c4d246778b26148c03884890bd725ac2f589728ceb140c79f461f850a1c622f5c67f12de226c4da89bd0bca181c404880f150a1f9c6628c9f1aaa18d425e84bf07ea2f1a2eac22d136d13be05784ef043902be10a80af0439164e291859308b719344d7845a8b27193429181e88aff306c812435d80120d742ca452380ea39bc0e7861d13a2018429180091fb21752291ce6f039e18744e8805d0b2a01641aec335186901d603885230a4a01d41ae816f1d69152e2e0851686bb01d4291852506ba2adc22b8d1c87ef39345388ee486bb01d468e80710a4614947638bd1000a0d7460690c30433001433f801b10aa3f1410c8a4523010d76292852306ba08046868eb486bb14942918eb50a4a148c5398bd1000a006c0388d851a3a00541ae89c90d8e193432882cb2302393435d85ad0bc6089c3028edd16c2287c8f3841f1dca0ce490b838b8b960eba1aec5250a463ff453980711b0a13d41168661100e2bbc70f80a310221f2c4328809155a2f44002801b0ed20d74302864d230216b42f58da707050d76817835c820726f449c40b98972202440388111542299c57787cb1a7a2f247348e1f0a6a14e41fb854a80eb01c403a80b9021a1b2c53b40b980ea13d40388489020602e44d1921d0afe06b64d4867f12e225fc4ca90510bca36d478b881f10422a1457987eb248239a46aa859906d628da05cc0b90206116205cc10309ea06b41c585930bba16842dd8993134a44ec4788db5103e208c3ce8af315421f2c5e48e1f0cc214e403f80b90136087c0a78a1711a9177632e8809101e286c542903f1b6a16ce4fb89a48b27040c32689af0cba203c50d8075020615fc32689af169515fe1698cda871701c4244889b12d625bc4da86070f6a0dac0e3864d12e626f433f85e510122a8454287e71a7a327c2ef84bd178d06b6081807109ea06b432681dda18a465c4de8b7912bd06b64d7865d100e2bbc5e68a9a820701c403a84f50c3a2a34081897f12f20e9c8b28981103e315c33f8aa112ae3f1432e897b0b7638b40c188e8820701d454685250a4613d408190e7035a0e2c4ca89a90bca12e4347881f104633cc57987cb187e07744f285168aab16c45a341b384b607840c181b283bb07744b0438b835a040c03a861d05a6) (q (ReplayFast.packedGroup 6 0x2544493822d0cc2201c4f7851b18aa1b020f4c0750a3607a4291835d09de24ea291c2e10d7913be0f480750a3614b428184ef0d1201c41ae852305a61af20bdc5e500ea146c54287e7193e05ec6aa45ab8b422d0484a887289df0d74277893c8a07187435c44ef80ea146c8ff861d22b50d760f480750a360b7435e41e980e201d436286cd06ba07a428184ef0b56484c48645ab927a149649c85a10cba202454291431b8d13be03a851b18560744170805d00c213ba281c0750a3607a461581d10c0a0b841ae86c50d9a0174568806f04fe02bc10f90590a06268c4d4894f121a23cc33f85e51601140e26b850312fa240c47485a10cfe407a281c0710e6a25bc4a189b51202443447344d79f0a26920f4c1e9127607a403a86c5135219fc038897109ae140a0f4c35d00e201d436286cd0a5a07a4291c9310e4613fa0f4c35d00ea1b1436681e9128a260448d897d0b4243dc4048a850a0507a603880750a5a1b34362835d09fe149432a81e913661cd20f4c0750d8a0d742918605134a07a44de4525935e197440384410a4a19fc5aa45258cba203c50d85b28a470b7403a851b0d81140e6e3828113d113fe4b9891912de250c4da867f0bca08b432f8ae50c0e134e404880f1dba2a1450d90a31da10d7603880750d8a0174030851b13a2187473781cf06ba3f6449d892f12621104873849988b224da234c15f22b1105671586628433149468f407580ea191c03a8071043205bc8ec43a7800a2bec61a800509320f12178c5c70b210866322807483bb1eb423441d592e63f144b641ad926e24f48758fc4829b01fc50b4113927a03be49b87bd176901d60778075135219fc4bf807112e2477c4ca407581de053410c811303aa053403a82d10d8203bc56881ad0c46181403884890bd60bc463e81dc85e326bc32e8809101e2a1450d857d0d3107560a681d501de0866038878083ab0534077807103aa0e9a107d0bd135e2d120eac07101de044c0a684890bd606a416581d51eea1df4330865d0a460bc20eac441132626f40ea88088353115c4d2414d81de06b4089821900ea3fa430d820f0352053420a84b9193e207c550865d0b763f7c4704415835a24d4107c201041e343210cc0ef029a06a410c8415126a195487384b91f8a24da22cc5ad16b1105687389350972327c40f8aa10cc2387417ec91b044e240a10cc1a9029a01d408980ef035a343c30d82fd05220bdc76380070972086217ec2cb035a0bf425c827f01ea0e0e003821885fb06b403a89d9123e3b1c48380f5044e179424f8661094a2732156c2271f41083e1688420835303bc089893d00ea06b41658d0f15a2186c60680f523ca127a0a6c075022601c407781ad12d625cc0d482d11fd2181430d8d85029a240412390030506085447380290b0a16242dd8655182a30b41d78382829b0804038892f0af20bb40a68e011ca506a6038897300ea25ac0d681a9125e01d40d680711a1e0a4430d82f71b0906a64808f1f0cc224bc0a6c67f11360b2c05886c111ce181430d85e50b7636140948e20822701c4089814d12e203bc4ca897f129e083c3d389a303521f144d484b9116612243b78565055a207c410879d0fd62f9c33f8f170bca2eea156c67f09722a641564113829a044c49d420f935201c44b88a851b6905360a68931082a053417e807101de110422c90e7041e195433091610972252411b8906841f439c77d820e88b70b8c1414459882a053407780710dca202220ac0ef029a24f217ec2f3029b0534077807505b63fd217bc0f505be09e2156c67f0d1e47d437b41f3845a3e820a6c07101de05340f985a1136a25344918f950d3107ce03880ef0cba2024542814d091207cc2f5424d9da218d20f9ccb30d3105360778113125624d4038892f127a244c7ca8db4822703bc36e80750d72181455d8071035a48ac0a6838b09a503be038811300ea03bc32689af03be0ab490e41df8d8e3dea077c0ef0226116a077c113049a03bc08980751f560b6c302829d03be240c4a2897d1e6a07a62d089ea83bf044c07782db053a115c0d680751f56188c1f984150c0a0b6c038896f1326253489e890b0cc207a40f9880914ce01c44b785b9135e077c4af41f38cc2202453391f9101e3314457876c83d3198440887cb23ea129487940ef83d203bc4dc82f681df01d40d6811303d201c490e80ef12fe24940f9874f0f4e1f743f882f713462fcc4b0899500e225c4220867500ea06b407783f3129e22cc34482fd0f461d2c70d84590b323ec222cc6071b56273c3af863485fb0fcc03a82fd0b5626ba17ec4412416181c3ed41f383e60bde328890c83e7299c1f98071243a268c4a7897f12e22654459807505ee168c4d7896103be0ad40f987af19ca298a0f9c4410cea298c3a987550f9633142208a6724162ac430389cf1b5627ec70585e70a7e18ec17e81f285ef268c3038caf12fe01c44b88a67132a0fcc4d184412416181c4fb8c310fe61f6a077c62301de38420d4c36b035107a608981e9049b0bdc15641e9822611643288113136619844078a1b03d21ddc4a641e9822626cc03a8661101e286c40389ef03d213fc4048a67035a09342d085b91376248c4af85030b57218c0efc6c10b5612945f3833903bd16ae50a8c7c8a07188c0778ab6849b044c4d980750cc2203c50d880709fe) (ReplayFast.packedGroup 6 0x1acc16a88b8841f3ddc3c580a915aa015a057c0cf019209942cf85b303fe083c1658279064a09d481e8141033202ba107c59f04ca11fc23d8475019e16cc10745db934a267c4d489731302265c4c68bb508b7129c27b845a841f018c32a85db0d8e083a2edc06306520b2c328820e8bab280c4d445b38b3e018c32a847508f611fc04d8281054e0a444d785b30cba420c4b8898b1352267412f89cb0e1d16ce4048807150a2bbc2d58981132e3aa44c645ab873e44d22cfc2650192195423a847b08fe026c2cf81ff05020a9c14889af012e474487a865d1012201c5428aef113212e48b1459f82f211d423d847f013619442c1c9af0a36025c8e890f50cba20244038aad15de226471791e9134d154e1cf84a71319153e2a681b9064a084c0c6454d80c201740f081b9113a0c922a3c265004e37841d983b102ca0f94292c2a3205a011a27fc18d00c2017427f451ba216260a27fc37b001202d2107d0e709fe24f41cf820e89ff25c44bf876f132913ce13280270b9613fc1ba8373100a13bc279900889ff19544d0865712ea07b413189ab0ca226b401385cb0b22061427f8c0b08f6266425c90a71f8913fe1328027001240c415181ff02ea0664023816501ae0c940a380b489e7060c58744ef8152057c50b44999a8e06145ef445b9012201c4088a6715de1f2c5f3803f0a6a0ce47ee4413881e106c2b04411845228921fbc607134d0f7e059893e874f0a1417681ed14a63cec031893286bf08d414284af15ad0c4682f86f885ef0bdc7d682f709ea018c18889ad124e310c4168aa10cc2089c32a890e8623193417b4309825a081217bc4f500c60bdc4d589a90d06310c416864f234a25c217bc30909ea018c17b85ad1342310c416896d13421a0c70e897a861313d403182f70b5a2684621882d1542198432b908a85ef13d46248063208d09362c18c42843325d42f889a080eb206c4b840718bc61532031c2f700c601d428d86c900e2043453a850302de086412642f780c601d428d86c900e2043453a850302de28bc1af424d80ea018c7a9807102de146c364810d0a06151c126807100c605bc03a851b0d921ae430285e51256128c1db8a350c960a1447d424d80c601c40b7921883d308ac46b41a983820714195417b8f1621541fb406380c601c44b8817b035209344d48a7503d225fa126ca7500ea146c8ad41a980c601c44b880750d8a26a44bf81a903d3268c30384410cfe179438587e9103e09320d4c06300ea05ec28d861b0d8222c40d4817b10f601d4366851b0c361b041848063101a03dc51141a980c625fc0d4806300ea1b344a7892511e6146c0bd861b0d820ad436289a90cfe179403883f312e222cc1148441190e31743a784c3098237d20d4c59700c601d4038897112fe110436289a90cfe17942e285cb133a206c765417b80c607a4708817b245624ea0bdc063127601c4031897112fe110403180750d8a26a40f48e11229a0bda031c1a900e2018c0bd831114ea16ac49c435f80ea146c00383a686230c4403a81e902f624ac1aed19f1d690c460d4817b00c607a4188821984323ad2188c93100e224bc2ee891282f707a40d4806302f5093633f80750a36176a0bdc17b00ea146c1c5852d00e209347bd86890622251438c894c849b01d4296851b245605ec1ae83f307160d7c126438b85b61af2126c661045a093448d435fa456104a188c4ff12cd05ee33f922b00ea146c0388a750d721af47fe8d851a1a001c0028605059611044148c210bca203c662845918d22b6c2cb85c50d61018e0bd893102f601d4366806312550bce4718245118d018e0bd80750d9a06a40f4835f0716090c12082f306221494031881f1542167c32e406380ea01c428d8389235e327c46288e1228e129421a847b004e1d2432a8062862311041af80750d9a146c188868921ce2314470829f09310e2e0d4817b0bca1a2487389e7050a0de447d435f86be08b412182371d6a23ec462845b12250d7e03885e50d12439c4f38661050e0a14404880f100e24bc4478eb5212a23ec5428cc515de04a40ef8b3d1a22182c2088fb31a5e18d20efc5f31d6505ee0d4867f06be077c4be89bd02f620220efc1a90cfe0d7c0ef83f300ea1b34038852d09120e2c1ef894d112617944de8809150a1f9c64f8d55098613045e343df80ea14b40d481df07e60d7c2778237045a093416d83df103e2a843ac43df95a2327c25283de849b179433f89230b420932277c1e903be017c0d484130cc10e2e33f896f128626d42f2824d8c0e2b944de8809101e2a14662824c86bf06a40ef80750a36186c7d5805f0d9a0e2c25285530a9e328410f8fe31dfa13bc48a879b06be009c4a044ef845a1754013879b122d0e2e0f481df00be0e2a210ced11a01104e4048a85193e12941c5c41307bd0d7622b8ab683bf06a40f484f303bd0bde6e3828105ed077e03a86cd00e236147fe8d0d0bba27220d4c1e906ba077c0d480750a3629d45fd86bc83bf01d428d915b071601d48ff81e90a3629d40ef91d2871701d428d86bd099e1f7a0efc0750a3629d435e84cf23fe07a4038922b14ca077c3268b3b082634340039181071608b45fb880286bb01d436281a900ea1b1449e81e906ba01d4362851b05b610847d5435d80ea1b140f4835d0d66108630d842118190d7603a86c50d9a))) (q (q (ReplayFast.packedGroup 6 0x11fc23d80c9039f165c00081fd023a19744048811150a1f2c0cc8973130226342538b0683330e7c29c8cd1114904760fe8971131626a44ce897f0bde2fe427b8e431b39044e40b880d0fda1edc43584e88193005c13280b500fe285c0af808f0a4a009c32a809308fe03240dc81e1135e044c40b880d0fda016c8c68bc282270d2408980068193005c13280b500fe285c0af808f0a4a009c00c834901922274089c3710b3d0326049847f08f6005c13280b500fe285c0af80c90332044c08e86d7064d0476049847b002e2b34054806103a2073c06286c0822702d403f80c90332005c1328a1702be1954049847f08f60a44186832114f602a403081d1018a1afc87a81131271032600b8265142e07fc18e8bca816b1954049847508fe11ec05a89af012e43d428d91d1088219744348809101e299c50d84510972267c38289ac816b024c23a847b08fe018c4d781fd016a26a44b9865d160a0c8a05ac1fd135e02d432e880914ce0c8c8a040b583fa25c44c5899d0bde0c8c5648d9c811f005c132808f02ca285a054c265004e2242049c01704ca009c06e8b170eae01fc049814f0ca209d405480c9016a0474000907c819302a413a80170eae057c013826501ba024c2e586550bce001c60540b5a0fa17442e981ea8153005c013826501ba022c064875704ea19440a7809300fe02a458b801b06e60cd41df80b50ba60e5a05ac0170eae009c13280dd011609d40af801b06e6001c58a80b4877f0474000849b184a368213ac40b0192009c132801701ba024c0548b1704ea0474000846303c6011c21883bf21a60ed2231c40b002e009c58b826501ba024c08e8001011602a40dc8bcb003205d41b89031008d102e05480270b960dd41d98431008e0c4e0ba81e3179509d60f682630ca2005c3ab814f004e099406e809300fe2c5c32a81eb83fa26bc18981eb04e90e5e2cb85d104ea07f418981eb8cba202440381eb14ce2bbc191896712d2118c01f431392e2262c4bf8bf9064613dc61340c98ca2005c3ab814f004e099406e809300fe2c5c27a80c91b62105c20685970ba2172c2e98001075a0ce40fe81eb0cba25c44c589a9133a2fe439741eb9012204453387cb064614e41cf89728193005c3ab815f004e2c5c062c52700c614a2057cbcd127502a6132808f010f05946f040178152005c2e980010ba2165c057826503d602b432b840b00fe023c0628651010e03241cb83390626025c87a820f0101032621a84370f160b340644397804e02bc00b81eb0cae194404385d30ba2165c054809b075a0d941c483139b860b4428f8ff2810f102c062808f00fe07ac32b80ab0152005c2e980010ba2165c057809b04ca009c1cb831305a2107c0438ff301920d241b883ac8817195c05480170ba600042e88597015e026c132802708163782274c6811f8907ae32b80a9002e174c00085d10b2e02bc04d8265004e07ac77e840b829e05a4328827583fa09d44b3897112d2344c754427583fa09d44c5897f17f213dc6018ea884eb19744048807150a2bbc13a840b130225dc34085ef1761102e32e88110f96201c577880914ce0bd47548365131a0e7c7eb8d7b0a7d0e5e04b90f50a363704600865c8003018c00041eb802e174c2e8903d0b2e02a4057809b04ca009c02f805d028e057c0a48de100fe023c064804508160d941cb839d06f60cd427f81eb10a2370c1c4c09721ea0bd428d41eb8a8e0e240f58a9309d10e262528597071213a410782a708a20ca43cc8a670d8e29744048dc1188619744d5454792ce25c44b780b112d626f41c4880712d22bbc75444ff828e03241f886510bf5102e0a380c900fe174c2e88597013601dc1a483ad083e10dc1f383dd229e1944189c1fd06261974404880714ce2bbc19183e592ce3aa44b44323841e154c228431392e2262c4bf82af9d52324c5f1420f888611044bb41fd932a265c7648991073e3f1200bc0af04ca005c0af8de1015202b401380b583fa487a00bc0a9015e026c1328027016a37842a3865502d20594325820f0f1636c41b884190816005c1da80ab0ca2487c0c681750372011c191831306aa1afc2c1420f815e151c0548265004e07840dc818109fd02d605480af04ca009c045808f018a01dc10783b106e21e2c05a81e1238d083e03b83490546011c0f1854e815302bc13280270b96179c054878b06ea151c1d9808b081e2b0405a40a98b96099401380af0152051c0af80571bc20dcc04783b307620f94064c2a32316011a057c027015e172c064805f0baa177415140c9804e099405785cb0bce083c06480cf08f611fc3c58375055e0a8c2f585b303fd17ae151865118650abe05785cb004e0abc2d545e7830607840dc45dd8152015c1b990308bab032405785cb04ca009c06781ff0a9a1e2c054814700ae0c941b985b3833216422d5c3750b3f10c41d742af819202bc32a820f09e6172c1328027019e11d423d847f06920fac00b84ef00f6194415781ff0a9a1e2c172819918650abe1578281052247ec04d84a10b3d083e23a80c908f611fc04d826500c6083c0ff8281054e0a4487386550b3d083e23f847508f605e41078281054e0a44031809b21ce167e2ea839f0b56207c57982751f8a262c4bf8ea9132909d64c389911d5225ea107c0af0b96099401380cf0a9a083c0cc832f064a) (ReplayFast.packedGroup 6 0x1c00290090aea3ff4003800501663b1c2378839088211e490b8ab7021a04043428509174d02d60038005002a215432589ff0c8e099c05a416d80c6040400280070036152c3f685e30d0e16bc76640b3800e001400d88550166485c0b682f1156d08fe0d68ee482db3ff411f8063020213dc05992170a5a001c002801b002a1e2c42a8579067a41f423f847302da1ffc41c89c9094e192c7268a09103a0334505433d847e14b40628007000a0cf4339816d068e27220b6c23f00c6040400380050166485c2398839094e11fc3ff8ffd09ee11143c58855180a05b219ec007000a02cc90b85cd0b2e181c2bc823f00c614b4062833d1a16205a19ec007000a1fb4080801b002a21ac340918d080a35ec599416d944e05b211fc0b3242e00140039009067a2adc3068005000e02cc90b833d156e08fc2cc864723010cf62e38574847f3ff480485010d0631ba0b6c81d14823932059cffd01662adc2d1816d1d5a40220b6c0b3156e3ff4031883f020102ce002800706fa02cc0b687cc81670014003801b0a961fb429680c51ffa02cc19e900900c6040427b823f13921b2c1a3cf7b0f7d0cf6059801f000a001c00d854b0fda16bc2168ffd0ed21404304834706ce385c19e84c910621f2c7318e670a7913265de8f5686cf14042d7842d0f061e246758a5d0f921fcc3568e631c2a18f431a89fb0c650d1e78987831ca102ce00380050036152c3f685af1ffa1da40d690090a021824059804d1e260d9c3e187ef0f06379473185fd068e379a059cffd0a0202ca0d6cffd000e001400d854b0fda018c08084450a4902ce00380050166006c2a58ffd0c12364400280070fda16bc2168ffd0ed220b4417883115e633143e583471c2a18d47318535035a463437e8a9f0f721322059c005000e006c2a587ed085a3ff42238df901651506129852985a2086a293cd0d0f7d02ce3db806301661efa292c68717a513fe2848c3c82f7198427f817b139113fe32e84ff137a2ada27fc597043e001c00280150f16215427f87cd036e1c6c726822705de207227fc007000a38041178e4d200e20720bdc007000a19846108241046e05ec40e415182a214d2279ca5f23dd13be5428ef289db300433044dd89ba3662274c975097226b226dc30d1cee2632231cee10b2107d611e81f4889b183458489bc82d715642b0811f02d50ee61dc86150bbd102e36a8479239d101e544865e87db228c03188ba877f1a041a443978a0213dc1a4c92900c6247219accd323550c8e6fb8926864325e4220896a862f38a403182748417190c1054315895e24ca13ac275041e259a189d121127d082e87f820a861b258c19f899e8617247415c894684eb083c6b141fd92a212bc4a14189840206220f5c16f1269073e0c0854083870f7c4c741938b62326205dc7cf0fb227bc39b874b0412064c05d81f6835b10b4731853d02561caa0ccc39f131a265c253897282ff17244e2411d888a3172089c4ed078903260a480c4811f029470f4019a422101a00bc02704ca179c00c847508f6005a00cc3b323220dcc8004017811e009c13285e70016005c05a885502be00640f18bcb03860cba045c22719dd0066005801702fe2f2c185802704ca179c05a88550592051c0af80d705aa023c6a6818501161f5400c408b80fe050c0a582b5008e0264004808b0b160d9432c893b0192370426d87de819343bc49f909115e62a847c68556811718142c4857f075e0fb458f869f093a3af46e080c914ce06b404540b5837206dc0f1817e802f005c16a8ada802f484407e80270126023c6a682b504ca179c0058aa51ee2057c0a382c90296050c02b80d7002e01fc023864d06ae0ebc1b28afb1b8202d43a787a710561e54621820521a226aa00cc855002e006207ecac113820b3c4f640c9901220ac35689ab21a2198205acdc114ce24fc49a8c43064620b44b3896915e600fa047c02704ca179c0058315062e2c9c0dc8bcb10aa46440a382c905aa052c0a1847f08f611d406b86d7011e19340bf409386e60d341d7408f80fe011402081770132002476b83af06ca0f1487784a30c62370404787a7101220ac2ab8c431f1a26aa047ca67156207dc0458f1f2116083c22c408b92e22fe41078450802f099404484ee8017023c0648047004e02d42e582650bce002c04584ef000a16ac1f58017142e053c049847508f60dd432a857f08fe1944368858b00fa126c302861b01fa07f408e84f31b8242f405888011405002e328808f0192011c05a8265004e172c2f3809308f611fc0cc86550b56044c1b9800a8333172c1ab834900b6002a089c651011e032402380b504ca009c2e585e7012611ec23f86550b560664005c81500ae002c00c8817101a1fb40898f71037246342d680630c0a075c6d690088333024c01380b50b9611d423d86550afe175a064c0b50b960c4a05ac651016a01fc1328017012611fc23d8475004e195450b814f039e26bc064899f135225cc4cb85db0cba018c408884120ea1f2c2268538819302d403f8655012611fc4d7847b0192005c23a819900c6025c87a851b23a201f432e84b901ee2024403887d150a297434789390bde19aa0ccc265016a01fc32a809308fe26bc23d801708ea285c0a781fd023a19744048811150a1f2c0cc40c9802e099405a807f142e053c32a809308ea)) (q (ReplayFast.packedGroup 6 0x2ae6ea8dcf0ce623840558cdb11e907965bc8ab515bd02ae0f288ed043e373c6ea88dd047a22fc149806311ee19cc47088e90a02196c33e844d11e245a468a82fb000a02ac53586130d5a129425c874911ce1b441a98da88d5b018c47b867d18ae3f144728c7d11dd0a4e47688eb11d219cc14986ad11ea336c47046af8c661aea356c81f09561a04349828104ee2382149caf31bda3aa20f2c8dd1baa087c6e7823d03ca1b4c47a86cd11ee238433988bf04ee0a0414982951a2a0bec055827f01f6371c40c8a5d188613d493380568d33312c10a41e5917e05a4339832d0652075c33981bf03ca3dac34c86bb11ed1a66140867311c20a5c8b488f511e219f42d0860d218d19ce16288e08cd72c648cf866a8cdf05a423d856288c7118c2c5415182a214e2336c6d30d3d19ae28f80048cc7240c6f185010c87018c4884393908636421adc39306b5185628f861480a3364463980508c67106c062461986520cbc0e581e48c2b1484002460f882e052400241dd83ba1ff22fec255202104ee09e813b043917c62cc860f214a18d2208c81f153210422f5c6a9160620ac2578a851756261a2eec44513010dee1278ac282e3284478e411b88fe009c2e9811b1a5200240b8805f06f641f22edc2b51a8d176616f82dd0009175620d8f070189088e16a82d3044516ce8a3893a8b3f04ec2ad4595a17a2f022c1c5ad130d15fe0a48efc833b162c0ce85948aeb0b2400245618a6219722abc1471df9154e02384eb03c6432a02dcf8d21da198202ccbcd130d015e02b805b00b200122a7c16908f61d5a2a5c975095e263a2a3c971095e262a2a0c8811059149e4308c9e89ff1b4c427832889930f4c680447380c625da229c9870b6223aa1c1c6cd14ed08fe2d6896c82f7110c62e417992a6018c4a340f385c20b8c079800482031dc440c40b5888a322a00dc87f110622cc6a68896801f178c4ae40078bc625b2002c005000e02d48c08f7d016a46041118ab7000e05b4804800500361d1c2e1921710a618140bc806302022154343823f002a3b940078e110ed21e2c0bd85e507063f6c4f3880f100e04441e98423198a2bbc5f789fb13923ff44e784450a16119c051809f103a1ffc12885288823077c4fd436787a2113a1afc0831b290d1e56986191f7d088e0078e11002a3b942d4865d101e286c1119009002a3b9400788891c2108fe00a8ee5001e38443c5800710aa0014120823f13910bc664e865c8537203c50d8f3c8447003c708829b181a05ec40480630446040214dc0151dca003c70885a9053627241208665101e286c904429b800e001400a8ee5001e38443c586c70c0e2d4440e82d11e2108fe10f822f0a52207200ac007000a005441c80b50ca64602114c5c50b21088e7a48ffc83cf07040f340b5801e2f347084015816a402400380050a4e001c1118e4d002a27240078e11045a02d480480630202001433088091e4a194440b4223816a402403181010d0e02d480480151392018c080822308863e22111cffd056a02d480480630452088c75a4229816a402403181010d0e02d480480151392003c708823700c604042228f9284470014726827f01f60a6c13b40b58f16001c42a80050446207405a82b50439088e00a89c9057202d63a680b4835b1a0c6e940cd9c4a02ce3958538802b3ff40078e110f1621540b6900900c603340808a73088a0054726822701661fe40bcc00f1c22001c002801b10aa165c2d08591156d0056002800700c604042228855001e384400a865104b630340bd880f143605e40db8597035a2adc11185d1158a485a111cab7181a003c7088005000e05ec4048aad04be1fb20d6c00f1c220014003806302021a042e284590fd905e60078e11000e00140bc8bcd0fd905b60b686a1212505b655b800f1c2202ee4de880f143616845cd40b5801e05ec70840b380c61a1c080400f84c602d4804800f13920014003878b10aa02ec77280b3103a18240b6821d056a1aa433e8f5682db207411981d910661bb410e82b51f723d5a059c00f139202ec77282331ffa02d480480b309fe0402059c005000e02cc763800f0c921b6c3df40bb817629cc0f680b5201202cc7638005000e00543c5860902da1ffc135864908fa046a0b6c0b52012003c4e482b91ffa1fdc38f40bb84ae401205ac0b31d8e001c0028063020202d423784791072485c05d816d156d02ee90b8ffd088a168c1b48c0e816b003c0038005016a1f341318007000a00543c581ed01761ffc1358649023502ee031810113923ff400380050c8a1924606835f107102d600280070a4e06b455b85a5001e27240ec80b31d8e1b24114864b1c9a02d453182b50d76181420840b58b4a3c9a007c0b31d8e02d4178864b001e02ec2e4823e8177191c325800f0b2e39340028007002a1e2c3f6834708163b945058a731c32088c05d87fe868f001c00287ed156e192c0078ffd00c604042228e4d002a1e2c42a92170bb20da458b80cd0ffe19245398ba310721e9c19f8ee6801f1b54003800500360054590867b04ce191c3248c0b001d0bc6002800705e219142ba864722e90bc605a866f05e10cf654f8509149102ee05d8e9685e3001c00280150c96191432386492082114c2e385c9001d02d63368007000a02cc763846f107211e423e878b10aa0bc42a080b485e3) (ReplayFast.packedGroup 6 0x2a3449c8931082a073c5b088e0882b23ec20a89128c2705a4128832c8b33244c031840f1262184c6e185991189184e4998445126e178c2cc88c502d211ec238855f094a13122ccc933088a24dc49c85990462197c309880884471b141ae89390c2a088c31186be86bb185455d835c8ceb08b45e045238f5a387a1d3caef14ba19d43208dd285cf061410e42e1894e327a0fac66110122a1426087af07b2340a07fc02d01fe24ac49d81f512260b8449783a7043e08dc121824111f6231447086510caa24f449b8cc112720bbc2d69003013602b417a82e706ca074c72e43a785c224bc49f888f0cc220244038a8514ba0e9c47d8651127a42a40ef8a990f6e12b44fe43a785c224bc3308809212a24fc1d3893d0c9a24dc7c98dcd1782133c2f08bed0d3d12b615d8d38874f19844048a851542201c49f888f10fa077c3db90b485c3193c32b8653127a42a447d893704b308dc0b9c9bf150e277207fc92b005a24ec48980ff00c201741708c2f0a4645b45d98f11127213d410a809b0b42087c32f84ed101224bc542864f0cae30ec49e40ff805a24ec031893303ea244c44786150d7a1ae41718eb507e62aec2078939228e168412c84a50abe156423d846d02e626f4462892f01fe201c2568aef106a27f212cc65d10122a1464f9199127900b60fa89130c8a191c3248263127a24dc497802d00c61b24499886d095e0964495893d0326345c470892d04ae11e46f942598d92094c33582d122da074410a402d8c9242544978645127a098c32381f51226096425284af126604340bf881b1256094c36a802d001a11e43b6402d8daa1924086847d24b61dbc0b48519005a03842b1917322310966324892f0c8a24f4131864704b223145ba879d103e0e9a12cc645127a1924497864703ea244c12c88171256206e322893d10fa191c49b82631982064c49c817f11c1205e43e89370daa330468b89390ede24b21d3c87d231d07d64898935015e1a240fa893b0c8e1924131892f21d6206c416882b0f3a2bcc54283a7125624c45ba88c5102e24fc53f8a5a903702bc0fa893b0c92098c489881b00c6207436591b705a21aec5ce8632903b24cc497844310da1a248758c5b1255206e057868903ea24ec32490eb126a244c498893f10fa19244978441157a0ad440d88c504b2322410b481b8a021924497826314862dd4495879904a62bbc735821683eb07d449780af0ca63ccc49b48158a0e3f4c29c44ef8a0e3e5a0fac0af126a244c25c881509de07d449c881b0caa341449b481b816e23ec8a28f9d16dd07d627784470cb61a2440d88fb0cb22dbc04185c5101203f4558914303e9206e0c286550492400c49b8bdf0b2e172c32e8a7f125a01ce404833f00e513be27784b9088e196c34481ed0cb2206c4048a85074e24ac40e88298b8a03f240ec8c5088e1a2432d81ed0cb2206c4038aef0972202454283a71256205c49f8a5d126242345de481b8cc2197411b85971256040c07ec0fd19ed13be462825511f6195449b84ef101219745da8597093224e2277c8fb0caa13bc49b4815815e24d448988e1102a091411d8241118a23ec4958655126e16d432e8809100e299c5428aef1035205640a80ae903723ec32a89370972223c1768817127e458c52d85f51c9e3d7c4984815888e425433088151011205e128806305a224cc10b893101363aa240acf251266018c43e8c86901b3f8403190ee815f24f432689370c8a02ba402c6150d79200e2d689208d871b3433745eb8d861aea2b0c42d132d0c3e344830e81ef19f42f5407b80c601ea078c65b0ac103b60a280ec81d703c413f405781d6015a078c0f100ad02260448056811b023402b409981ee015a004c009013103ee00480fa900323ac25788e6862b0c5464f47ff83fa251a3fbc443095a0cec65d47ed804e271a0d1c90f12e6260449381a311b11cb64c6899709ee26020acc1590e5a1de23efc1671d251f463e889ac8eb31d6447c444b8b9a242c4a68dfd089635645b647db9ab22eda3eac07f013603723e6ca69222a119c5ad80a111910c5618a892e8f9340e44b74781865e1e0419444e989d226623dfcb6f11a91ef604d87568f73110450086608d2b1a446c7869509d227623dbc441152d1ebe22087a3997219823c5c16908f6156a1f7c3ef06520c9c08f81c1008d1e060e58fee8efb1a042218efb0e1d1b9e11086e6816714043cc8a670f3a297454b87c51a7a34ec059477785960ca23b7c47f0edb171c33d46e794da0a14373476982962b6a2dbc4a7067e16dc595475f8c9204322b5ce410ad51bde37b88c311f208d448a475991fa0ae44884397923e0e5c48d4755a12a24dc5e988e085d70bac4d0821920751d4e4d08bd311ed16f62de80630c8a429a3a4c68312a51c7e34189108b7b191415045038d7a2aec28182df0009125e2de81d90bc6125c74b42a18cfe1c7a03dc2db07161aec20d8f071e22307413f82a100f603ea3a3c6830d0e263a39bcf6d11c5064e4ee8193103d0036497800d1189040608084908e6b49644a8472f827a3c12391d17911b51c7e343898c8e372c4448447199bd21aa237bd05323b623f2372ce7900491b6e8d8857c8d63138c42746ad9312110c4b74673930611144c746139fc2321a006c937001a238203ec07d00ad131649c892d165a24ba149c6cb0989)))) (q (q (ReplayFast.packedGroup 6 0x18140da872f0c12041c2e090bd0b2e2d9c2de867317a906d619d811f22f6041c2e0833b023e2d9c36485c90b7a18240da898f19f6112c08f8965103e33cc78e84978c9225d2225c11f19a212bc32b89748677041c2e090bd0b921b242cb85bd0676112c4cb88ed132225240c989068897112c47a88eb11ca12ac6ce88230f962f94474444b8896173c2db883f0956125c4c345cf928e12ac4a8444b8896252c4a88cf51281112e0ec844b0b6f267c24b8962889720fc3ed8c9e8677041c2e086c90b92165c2de833b132e23b44c8865703321e1455c433b8b7a0cec47a88e511de3c2c32b88e6867742f42de833b131a267c4b185b70cae25ca19dc33b1296251c4a085b70cae250a19dc1d90cae2ec440f882119e633145db8b4712b9041e36485bd0c12156439b86990b9e0fdc031811f067628a421686071312179430584ab0896195c083433b8c121814303872f134d041e4c484ab0bca1ab44b78bb1103e208c5b1879d0f960cec34e8c3f0a7e13f40838e048e6f181c4af472f85260032364c5cd0b8e1a662ac86090b2e181c4d3899b00c6047c4c4902b1451156630389a48a1712bc0e145038c92205a23ec9cb1a0511e634186091aed06c61678005231606040d8446f8b962c920dfc2d104a205a43098329037e1a62209c37d01e10fce3668a77100905e627b850102f10c3e34286110a1a380a02bc05704f906d64d689531342064c47b41a38572337a08fc647023e0fcc0d186c9061e187430d88530c2a06d4002430f87e61924334830f0d6e16f42f2816b0826207c34844138b7a1a841d5c3170e150c3e3508649062e19a408f83f303461b2435e81d3036a001420785bd0bca49742ac41b580be1cba08fc3f3023e185430e85bd0d6e1a8432486450cd20c5c85e816b247906ae48e84af123105ae14082770019047e36481b507e6068c36480630d4211bc0e986490c8a098c18b800d03560b7c33485bd13da001421a84130ab205ac252811f1a9a13c41f583ab0b2e0c3c39b894c88df1b2435e43f38d9200341c0c6bb0d720b7430a41b59ef600320d1c00d036a1b2428182dd0c2a1ae416f8005081e0b6c15a846f08fa191432581a2845719144c041b58d4211bc18b81b510e61f720dac4790356140c16e86c90c2a1ae4302846f036a08ac3b98956836b25bc4aa85a3036908ae23c81ab0a060b2c16f82dd000a1b2430a86b91596018c237847d0d420c5c15a82db0c0a1f341f987e30f9217945f98c9f16c6262446a8923103e2084412850b04561e745798cc50dda2e8c7b083810e811f8e23c85bd0d4211bc18b806312b2179467147cd8b7a3a943f1895712b217943e684af14951f8e3f18ea50f921dcc3e68af300a51dce3b9897c8fc73a943ee87e3150a1eb43e68f2312ed1f2634487c9095e168c57189768ee7168c8b845038d4211bc18b847908fa1b24281800d03561aec35e8f0709ea147c42a87cd0f4e2a1432287732191215691f8f1090a71b244224847919e020c4b4450388de11e44ab8967108e140c4be847d119a168c429864b1205214e4be860700c625dc041869d0f3228fc8b848478a0619a2422cfd51009140e00681ab8d92140c0d586148f53207c41687a8908712ac08e483f92ba250478c88fe9077321c3e2409f888a142c04f84668e070aec3814839811a037241bc4b51bb120d62708e9c906711143fc481d8fea2ef240dc66114be20f240bc16f001917a62f489908ff717a4925475588822d62377c51316a50b3e16682cf000919ee30a86be8cd70a449038247058a2b0c13d8141a262050407d45998d9a2cfa2c9cfd302b900062e280008a1f197454387c0898b089c78a433f844e0a246e88406862739b449842e18a1e0aec3554267830a33dc1278bde801b166413383130c9224bc17085c7125a170449b833f0b2e00343208b3324310c4e324892f05c2099c2e3892d0b8224dc19f800d0626113a133c64b0c9224bc13388c5126243fc00688fb044a1bbc5ba43138f3e28442c9426784c648640f6800d0d12439c133864714fe2c84324868921ce24d48eb892e84cf24ac8a18be0801b003452340518bca0142016c5010a7a1f0c52e8d90801b111c006852d0c8a43aa006c64b101a111c170800d0b8217243aa400d926a24c4189800d08fa099c100802c84cf23ec4628083125a110448982250142191c49b833f0ff50036189844111f6111c322893d095e24cc031800d0cd61312006cb210daa19ec323826700190c4e40684470c8a24f484a83131256102c32388e1126e29fc2d88bd48627191449e866b06251db62888a948cd708042ccc02d12610c4e257893300c624fc17688fb111e0c4c48942e18c8e0b82262c93f1226223c495831386261b9a20ad0ff04110d7627b8c031e8d0b863248939125e0434170892f021a24cc2218939126e223c1ae82630cd212bc20a88c5098a1b246a6893111c2211c01644c58c8a439c49a870b103e212a20ac9310c8a439c787826286bb0434499892f126e24e4496835d127a105425380ff1269105649784430bc62cb21aec92f088624dc53f84af09890b864998443127e373449f8e35126d088e170893c81ff203436286510c9e191447d892f1276088c49882ad01fd088e32689370c8a24ec32786510d8a178c20a866b0c2a0d7411185990d71105649788fb101a) (q (ReplayFast.packedGroup 6 0x484091854d000a10d46d8878a82fb026c0be423180620124025802f249608c441188ba846308c445385b511061b340e786151ef6223a118c02d0cc2170445b88110f9601a403682310a791706016806b00da21944df85ef0b8113a627b850107d900e6330802d913e13a401c88a700d201b401644e989d21a64449822d111608dc4438039114e16d4441804b009200c4034802f00da0fb444f84f70a7a1f1c5798ea901363fec4de8e0489d300e4453806900da20443e5853d09d20fb427b889e89d300e4453806900da20443e584e90a791a6634c8869116d208e432886720f11a6634c8887044e222c43288228d331a64431482380d601b4411486990d2194444348698072229c113888b04622194034806d188214f2433ccc50c122a2a118c4f5194e13a445d40398072222c1138231045a221c43f88930b6a220c00588970b72214e035806d10a622ac3268823116d00e6035806d10ce21fc121889310d2219401c863c90d316d4441860510d2182445d48698d9a0b440e7867a90cf16d44418861110e08dc449816910ca19744078cc51516181430488bb0d9a0b4481a867a90cb16d444185ad0b4222ac41488ae90a701ac036885290c71954455486180960124018802f0caa492c32888b70d3316b434c485d81062c6a42dc28523ed214e2f189e3155a1fc431f48058a7a2ad433045b58b6a221c42988051165214e42988438c8a22da3fdc7fb1085214e3fd806b00da041c31d87f319e63a5c75148439086192444d4843897239fc86d483f911e20960b788a28ff7012c0248031005e191c3fd45b58b6a192c45945b580620124025802f0caa492c2da8651116e2d7c24348238bca17d234cc06b00da1a62402c06b00ce08ec2dd8a4d17f91f8e51d8140871f019c0368a51071d1436288850d12ed000600089a1094a070c7e289aa8fb7078c02347cd81062e1a3e4cbfd13551e165278bfe8ef711c471f4125824a103c2af46b98d761ae416986148ed31b443b446998bde17d2274c501113d12d625a840689ab011402084f087430d143bd836e8003018c00080fd8c9a26b2000c06301fa269c00084a50c8e32dc4d540fd80c603f41d0858d00c6195448880fd0742133c4d689ab12a612948538b8881fb1954031869911b624443c280fd09aa1cba07ec06312221a6446d878501fa191427440fd80c6205c07e4785894a018c26789ad0d922dfc5b7469980c61a640e188f700c619344d689ab000212943b9cb7f17f91a662e28063094a0e844d5864d135a03f434c8d448e674344364400180c619544888647135608f446d91490e66434400082670c9a1d4c6a2921121c91d4e32d80fc8e67070c47b823b13551cbe0e180fc8d93070c4d54699a4221e6c4b24695862e321a27cc0f51425109621284f90a6913a632680fd81fa26b42f7867081fb26b42f289a10b1a13a44d689ab192e197433089bd0b2e16ec4d388f70caa03f486844e99342194c27445f58cba170652a863e8b1b254c2c685f50b8226844d689ab0d922024542893f0d320a1432986948d93198411b8fe68ce32f144d545f58b1a17944d645c19356163479989ac8b1b26ac5e6864d134115868a48bc08a1745a48ae821688fb17d423e90848a073af40b790a8892f33c435344658bca0e3457e8e3a889710dc1ab83b487bf35fc4b343ab97ce0ce429a91dd1cd1015e02b804686c312bc284836285d726344a388eb0bde3d3a16cc27705b20b5c00242e380c20174295422b9df6327a0e1c649062e070c40f85bd0e15070e24b87330bca111c2de850b0d1d041e3048107023e16f40c481c312a6098c902881f0c920eaa0e1c609020e047c2de8649062e070c20586470ea5070e18b864705d506263048107023e1cca083c1c30456070c304898308ca140c08386050e5e0624171891a8313070c30489830a06041c3028361001a0f7c0c4858c86c3070c4a289790c12260c03189770956119428181070c0a16f4225847f04d6009c1b082630b1622e45c8837319c239d2225c94513062334325897900c625dc2558903240a208c41287cb0dda112a0e1c1c30ac21824338860500c615842e086090b7a17943b9467184c6192418b86c88b83158428181070ce2018c30285c10f0a2522364c5bd0d911e164c284450b7a1b2413147739086263c39789468327064c13143df80c2017406289d08387158430485bd0ce21794324884303850e86031864907bd0b8e2c583a111720dcc17180eb00191cde07990028e6719144d646738c8a26322b0c605020e18242b085028c5f39a439987a68bd7341c3b485ea8ac316f432486450b160c5c4d6836500c61cb461444658a06182430285bd0c5e19cc03186450c92191c131831703321dcc23286c9132e258c4c685610e6d1dce4ab898112ce33fc4bd4737933e37e432489728d933bec90245cf950a3582232c947129225044a885cf02f22f943e387c515e62a142328cd106ca37c44a546ad8bca2b72339c6490ce51a6632a89108ce71824322864721e118be32485030c12041c30286450c8e43c42e0c6cb0d7633e435c45b781062cd2281c60907ee19a430385e50c120fdc08f80630a0616f432486ad18b9140e51484ab0c0e2622225c2350c0a0a140ab8301060e0ad431786c109ea14ea19dc6cb05a21aea0dacac300764032083c6450a06) (ReplayFast.packedGroup 6 0x93c1678ae08ea7044426a46db8db6266a136cfb5199d069606d80d9034a09b238ac9a9175a2672383c99512fe419427b806313151c064d48db703f2243237fcdcf11e646a449246fd85aa450c60940cd8f8e033237dc903088a241237cc52f130d1b9e4ab8ba111911b960eb8fcf064d006e00d8de68dc7006c82146c3803647ca34cc01b0f5119c600d8ae88cb7006c373441180361042052c01b014914ce00d85328c33006c85a4515803614522dac01b1ef1155600d8e4e8a77006c573452b80363afa27cc01b1d8513a600d8e8289ab006c722446980362e2a20ec01b139d0fb600d8706877f006c688439b80361b8a1c7c01b0e01013e00d804e86bb006c37e42f780361bfa019c01b00650a9e00d86fa8547006c4fd425d80362cf2111c01b1aa105e64a481791289070623d839a83770514319408f8ce22682034c93b12621ee449740018ca2023c000865700d219844048a8500c6088c0cac2911f1501a60318657001609740b4847b0d9a065433081bb10120a0454280688377018c30c878103820ca426a90610c2a15720cac2910eed029e32d869b0cbd000632b80010376023c05b82a3054e19844038a5d214e029c8b28fa11b45029e853866110221f2c4038aa105da0bdc00d8661100e27bc52e8809150a299c78a80a712f206544cb40a7803619844038a5d13de3c5440887cb1c4a1c1c38a8fa1014e082217bca5d12ce25ac4b983a70a0219f406642a7811e0004330880714ba0a9c15182f719be0ad413b909485ef023c00082a30d063e4a151c6510ea5033669e80cc844724cc4978223126900063288000846316ec474401d803608c2000c6570002023c33088071d7a09d45aa400188f605a417b835d0ca2195c0dd808f0cc2201c52e89ef003a0efc00284350ab60a8c854838f1e2a0002151c16905ee11ec00e808f0cae0d741518651077e001421a855b094a19844048a8514ce09741f6807f214e46744c08bc912e50fb606d903d04f90efe151812909f20e3e00d8661100e20245428a67215224f449f8931125e06563db81f5213d000600089ac803b11ec0b482f70ca206ec047825d00ba3bf400e816908f60d7415192030cae14b4005837d215224fc12e82a32406065400d8661100e29744078cc5127a24c4470892f1a761edc0fa85bb0dc61e5c2178cdf056a1a947068324832b19844038a5d032a1aaa17bc65b05ee13d404786f9071d065615a8661101e1ba4901832511c2075c2dd8194871f196c00588f70f92202455685551fc908c67af8e4e8377194449382310376023c32b865f1012442464342318cfa0efa0ddc00b0b76237a05cc67d0171023e0dd822f011e1944493408f837608bc32b808f123e08c44048a851b6a2462118c88d0375023e32b801b037608bc2dd823112520bb4047891b0cba1444289880714ba1c043b282bf19bd0d7621b84cd0ab5023e0dd822f0b7619444938231125219f405b801b1232246c884865d100e297457787b70dde023a118c1bb045e11ec328892702d2002c12e80630d9a16ec1ae8dc30aba10dc151865704610d76031891d0d021b3412e81690c2a0b4c1948281054610dc20e86c283830cbc0e0861884d7052c295423189aa1862110ca9f04063caa0ddc00b0caa2f34477411b8b722ee2086c6cd037d01b63e2853480d707bc3494069925e24f4387893280cf198c483404b82be33843ab4049863e00e679681ba80630e5c3ca402f80361b92016c9fd0037006c451802d1166019c3af401b803601ac45b889f005a22cc034806d005e229c27484ab0a761f1c3ce864911363ba4131402f805a22cc08f88bb00d622dc024804b005e00c40338e050c8e088200dc06b116e0124025802f0062019c702802d1166006c45d852f1d45006e43f8039113601ac45b802d1166019c08688a3095e16d4441826b0092012c01780311c0a227c034806d023e229c2748be306ba1f1c44b801b15e6192c3658e6b02350886297924a80cf00b445980670c96221a033c5b5110600b4459806702fe222a033c02d1166192401688b3113620fc44f84410442224c03588b700ce19f42da8883005a22cc2e4806d095e2fc443f8b21114e20ec5f1422180ce227c03588b7005a22cc03482b904420c043b58a5d111e3cac324882480d700b432288b280cf00b4459884307da00b445988bb023e229c34087fa807300b432488b2805b00c4024804b005e00b492585ad10a500b6024804b005e00c434c8039112e16e401685b51106197c4078cc5151618142e28ef1071d00e632a8887005a019c0348653113600e443f8b6f01062aaa01cc06b111616d44418655110e00b444f82310072229c403881313de1bb4104809b0a9e224c42d8468900b16843038edc88d3193445b42158b5a178c76e417d804e09940b4854f1dfa05240a3883503c611a2061c2651d5501ae016806b00d2030c44986611022204c55386ed060a0ad440285b51106019c0348215043a09540be48058092012c01780310b6a220c0c286999c0a00b47a540c3913e030c453823189d200b4034806d1009030e1188861110e00b403380690d3221fc432865f10222a9c06180830ca6226a34cc89f046200b42da88830b82225c34c88af13820d94432838e8d3300b42d38369071d17060b4824f08f617442a780271bc24844056844b008e))) (q (q (ReplayFast.packedGroup 6 0x203c6628cbf1f6634bc76e420b8d420b6c1248c171a8e18545ca81a4840f018c1038655120906fe0318933059625dc3668f7b233e19fc28f86151eea2414103891d10aa073c0df420780c603dc4c582ad03cf194c4b440fd81fa018c326898c834b269c03189888287261c03189a0827b028c103813709d903a633088070cfa2a5c0fa802c81b319f47c940579f9e484402b407d84ca022406b40698caa1a8432985c300fa22d418b82df05aa0ad403486f71226203410540698b8601f445a82df101a0b5409e81470c361acc0e9876900c61a843298647004e034c18b80d9034a035c034864d0c6206640f88143067215dc0f3921501d216241d741f192e625c45c48942834b194c350831705be2034031807f0c9a18c40cc86fd03f232944b940d98ca6170c906847b08960364091864d09e101a60cd822906ca01a20a1c7a320a101f632a8c451f960b7c16a813d028e170c2c5837306ea409c3508653062e1da403185030c8e034c326807d06720d5c1ad8395034a01fc04484f10ab606648288b87125d01f681385c30b1631147e58147027a0b54329837505be2034281864d0c8e034c013814306e60d9403e807f0a96066c06f847b03e22434481890100ce1ee20f8c2df00c61bf40f887008a970b7c2bb86310bc21bf430b893c8a070b7c16a858b06ca1da403186f70a0617ac7b28069926201a449a84f71265140e16a82df21b2047c60991432159084e1098bde89b705242cf44c990221f2c2008e250ce1033655084010199125e3438730884312ac62b43878c922464183c10704c50bfe33e87c7103e34f429a868f0d260f542aa42f38d5e2c620d5cc1f12e104be82a82f2825b23ac03188f6821720245428d4e821303dc4c58969047a3e6a05fce8d017d013612085bb17fa076440788071026331452e86ed098e042c02682ff060a0424140868d0d1606ac5f78d0107f63f4c095812f0a9604b460e892e825b12bc2768976809b09040ec8bfd10261bb44078cc50b76042c0268b8e82170a1c085404d8b7609045fe880f198a131c0ec88130dda201c5778809150a36cc24b804d026604b409b83070d1a1a2c680842109920e1c2358967095e25da264c24117fa203c37485bb15d9131e2f984c8892f182c016410984822ff44078cc50b76204c37681d905fe1a345f78d0107a60c14084880713de0c241fdc3fb005912461488ce888ff076c231c04f0e79102e4d289930d9e3672200c8110f96201c52e881482ef05dc71c43ab85c22c8c1df4253857224620b0c161015a037a083c107001907ae36a81ea820f041c223816f01ee12bc2218689023e140c11541eb84a60b142058217052a050413f40db829e036a0c4cd3d16ed05560aa802c820f041c03180f703d612e464f868103110e7e40c884a826329743b886ab0d4e123c2488131080219c2083c00d03d6070c34484470a0612e40b780f709f6041a0c4c189103d041e083849683d7191c0f5433b8eca0d120f5c991088e07ac1cf80f7088617bc7648c5c83d7111c0f5429385261b2c129838b1f7a2b0c20d8a0e84d30ae432d405388a21e7402942638c8a03220c4c4430e1503263248817130209a40648263135a062441e4269819220b432491050a061c2a064c66909b6118c03180f7023e032423f8649033225cc2de899700c61cb44c084450e16321c3fe87c70f4e29bc1d540c98c96236448780c90d96254408f899700c619240cc89730e5a3c244c040c9823e265c0318649033225cc396898104d223642e389270c96243c784895104a60cec168861b01921af2134c4631a9a191c3b78269098d171e504864b121d0326064821689b7165c23185cd217a171c4d2899f0ba623d46a49208898f041c26344859d420ca2231c64912c6047c4cb897300c6066407b846317ca2602231c7c70f3a191c26d41c18382118c14184848ce7045c0a0462b8b523dba2e4ce370c562da22dbcdcd127d021e04880868a4f287c4d0408784ca021a239c4451d92321a229c98112f6146c425847286db1dac1b641cb804e09540de8005030206e40f081cb22ae3c32175c0ad0fd906f6013825515e20d2c80b8838836f06dc0de81b8837709546f0416b85461ca207bc6730c8e261c2f7845301ee23ac083816b1d8a251a0b5c26302d6241400686cb023e2a047bd81bb052505ae08385bd0c8e261c131811f0d12114c07b88eb1d2e0bac50888210a4e371c165816a88a703dc32384528817094c56182c50fc64032131c2630c8e261c322898d038603dc47584530c123a5c3e78a11155a288441087f108f2327c6e38e9f079a0a241fa8d8904b90c2e308841c81ef191432489690f1e191c4c3898d03321be44c485c90bde03dc205864b1642256448288cf0b5e09d42db40f78f02251c324878f0332047c37c8989038626344b48647050a05fc185810701ed1be6324878f0332047c0e186f913191e3e3c78673088e09d42de822a8df3191c37c417182e21e7a3c7c64912d11e0632589048a1b14341df477780c20174062466d909e19b23b5c77f07d91d96019877888ef1e3c20e41278122049a14ec905053a24ca1fec5a108ee1a0c3068ac70d4e20b44158c310fce15ec1fe8d5488ef16843b58c4308ee16843b28137083a1a0c6aa8f9f1b1e1a3c08883cd05451dae2d08b0c8ecb16846b9475f80c2) (ReplayFast.packedGroup 6 0x58e13b893281fb03dc4c582ed0502371c4c680fd052e261c7f08e97035101ae01580150c2a073435b86cd037e241407b898b043e08f40b1832c802b06fc48280f7131600544c7818300d6089c4c68ca7123906a62f185a1142233143f58ba51aaa47f41e587910f1a1cfc3c981db0c720dfc217418381ee262c0c18989005618140d48f43130d06a64998977002a263c366838b123a19341508206830700541c1898e802b00544c685e50305059e128850a802b059c369821501ee262c0df8905002a05a4467823d094a137c4b4884704ea2e1a00ac0f7131600542a980150da603dc4c5802b0c0a06fc48281a9094a137c42884e312d20aa40f188cf108e0cac5b78b87056a201c3208aae83531b4c0b38214802b1b4c0b386a1005606fc48280f71316089c11d823d123a23ac467903509c619b42af8433002a0b3c31381850bf9059e07b898b037e24142f08183131a1b4c0b3859f047608f447588cf02d2138c2ae847b0ba5059e2f08183131a03dc4c5802b0c0a0bb4404880f100e06a45568cc514ba059c2fb89870b063a5c6218cdf0c6e3ecc09b847e835317840c1898d0da603dc4c5802b0c0a203c4038cc514ba06a42af841f0c6a19342c141a98da621443a181a8830703dc4c5802b0c0a06fc48282ed0306160c32982750b8e03dc06c898a830719f42e380f71316333c32f8809101e201c5428cc514ba1a441448182842b0c2434f416382d2233a015c0f71316058c4c686d30c9a1ae44c387470bc62f040b1898d0da600ac0df890501ee262c113823b047a247447588cf02d2138c81a822a833f03dc4c58f21130d060e3448ebb01ee262c2e386a71872085407b898b09820f4c4b486350ca6160a0b1c0f71316171c0df890505da17940b1819f0c1220244078807150a331452e8dc7193e337c6218289042a13041e989690c6a16e44ac84a508da060a10ac13704ba0a8c1df873b0e2e0fe47ed81da82c70b344c786cd0cf6058c4048a851b8e1c44499418381ee262c2e3802b037e2414296819f0c1220244038a8514ba327c62184f50ab605a40c184470dc60854329898683070424467402b805626340c1819f8b8e167a0c1c02b0306263c07b898b131a171c20f82ed101e201c6628a5d0c12179466f8c430c763f6c09b81db0a1a1ce20c1c2cd0d9a1aea0b1c0f71316171c4e1863117fa26240c188ea80571b4c35c81bf120a00ac48e80f71316089c166898f02c60c2407b898b0da6107c32d832b02ce1544023869f0bf2182410a898682c7107c01580f7131609bc0df8905123a089c36982cd03c621440b1865b0bd61a7c27f85e1033e409c402898882c7107c015826f03c21394467884f0632058a272c41f005609bc36982cd02d20994272426f837e241407b898b123a089c36982cd12660a5c32685eb04dd00ae07b898b037e24142a088cf047a00ac2a9c8eb0b76197c4048aad0c9a3a5c4c3402b8a82233c36982cd037e093c27f84370056154c33d8163131d154e12784ff008a07840c0864d212d13fe369884f09fe0c9c0b387da82c703dc4c581bf120a08f4369841f059a10cc21b800512b2058c2dc832d0cca18240eb8a568a831b4c166825102d213961948309852e24ca166c0f7131606fc4828309043e01ac113823b047a263448e88eb119e1b4c16882c5059a0b3c0b485b709c608ac20f843508662564427866d0b720cbc2f081d70be9138e36984df09ca214427182a90aa508ae07b898b02d2157c337822b0a822562184c309131e0ad407b87511315196e27183e90d3d15d616385748c6303dc4c58bfd1386197c4758989204e160a2f5c1d701ee262c2c1865f101e33146274309859624ca0dfc5eb03da0bb40df898f061203dc4c585c70cbe202454286090bca371c64f8edd02220f4c2aa430981ee262c32a8582837f17ac31881bf130d0576184815c87071b341c1919f0d72186c002463185be17aa30bc9bf10122ab459845eb8ca226322a5c0f7179a262a16fc2df1422152a2e3c06b0a5f03dc4c586550bd501ae07b898b120a08dc11d8227047a23ac467806b0a5e03dc48e89471316171c0e585d10bd73ccc4c341cb88ea021c0e582eb82be0baa2e3c91d128e171c4bb80f70bd6262a297c0f71316089c48e823b11d608dc4a3821f12ee24cc1628d47131214bc2f5cae512b114be07b898b046e251c113891d043e08ec475823d119e01ac2978933058a351c4c485a1155a17045a389868a5f19fc0b48809105614bc11582e30d9a40d2297c47102d203dc4c585eb1312182c4ac85c1010e13744c380470a5e078c2cc898e8c17169c32e45eb81ee262c0c285cd0ba72de44ac45cd88e205a401385cb010e13740db8046845713d430a8b4f131d01ae4b4806b0455171e4c480d1126501ae07b898b044e247411d88eb046e251c03588090cba26f42c18829131101ae10f80f7131608dc4a3823b11d6089c48e823d119e25dc33f8a67150a01ac49982c51a8e26244de880f198a371c07b898b0b4205a4140868d06523cbc36681d71cbe263a035c06b179108ae13a868903320a84115459f81ee19844c5454b81ee262c2d69078856f0adc20e45038c2a1b721cac0f7131616b45af90f680f71b141c0807b0d7a187430a435b898208dc3d7866107b2320c40442df81ee2cc44c542d5827a00b2114c80715de)) (q (ReplayFast.packedGroup 6 0x26744ca8d690d59013660e82db020e085c10e804d020206140c380e3037e001432a80fd211e0c6c1c54101809a0b6c13f8107042e087407685710caa423c1bd831b05f606fc42a404d820e040402680e385b6085c10e8585030e06647d7404d801a041c16d81011f2209fc08b80e30502085c10f821d0272018c350819301da03ec0c5806103a215cc78883c71f560c6c36e84f50a8615241f8865305320132080c2db04fe045c1408107042e087c10e813902020614124837b03360acc2bb8339035204ec0068a0512fe268c4b08c7b1b8d06a603186a1062e281400681c082030b6c13f80e30502041c10b821d037e06a40768bb31e223eac18d84f505b6041c10b821f0272018c35081930caa194c026c317009a04020d4c00d05b6041c10e81bf0502085c10f813900c61a840c381a9000a0ce432980fd062e0e2c18d804d0383151c5b18970837f01840c5861b0da23eaa026c1930cc220245428693100201343ff4101801a018c00a8cc30a8e04046e3419f801a308a09cc00d05b6041c10e89a90272031c0c388f5134a16a4659413985b6041c10b81391f5e09dc0ccc31b02fd041e16d8106827304e416d813f020f09fc0318106827f003430289a905b6087410b8bb3043e186c26b413985b6018c02f814b0272364c7d5413985b603ac00682db042e087402f80fd0392457c07381391e0e16242c289c111ea06640d48277006a071418d8047027e1b741f483e30ab637bc0e04199801a018c00a8981088a26a42dd82db042e087c19c834d06a6067c4b1897303b232f44a883f3033106a62bb86551091067e00688951351064e1508063214d060e099822282ff003435d85030d8105de12188da82df0e8c4bd40c9890a0cb2006c0c9001905560318014828320b434c8bbc81931924183826301920e1c325890102822cbc4a1414182de09d405888e70b7a191c5e9896c8263106c207855a823f0b1450341078282045c60e40c98c92032207bce8f168d03260b786450192041c07b894303d605bc32280c9020e03dc4a18293038635e41ef8275002a1a04100819912d604c41cf40f781ee191406481071af2239c0b780150d02064a07bc0f70c8e03240838155023e05da0aac0c9020e191c4b685ef02de005434081990d1e207c579815502ef05fc04b41558192041c12b82db042e026c4b5816f07c903de344826280b3003449d402b82a6055200ac015130a03dc4c5802b131a171c3308809150a19fc2f28bb10ca601620b9cdab003614f20b6c2c519b505ae25e872b0a7d056e2158e72821312f42f68cce81fb05140e440bb85a21b1c294814905e501ae11b865f10122ac470d4015802a2634015c54b0c9a261a00ac0bb01ee262c0158977002a251c223852d0b8e198440488071026299c4f786ed1ec201ac48e852f120a21e41ad8109060205ac0ad406b80d600ac16f898701ee262c2e386611012111c07e85970b7616842dc88eb1312256414f8737119e0424482406b8b8e00544a380f7131600ac4bb8661100e29744048a850d12263c75e806a81fb03dc4c5802b002a251c2e38661100e29744078a1b10122a1405d844719be327c902898f009a241418a820b11d502ee07b80bb131a00ac4c580fd0cc2202454282b5088e371c1408277062902ee328890501ee262c07e866110122fb405d4163901e286c5df40bb856a058a035c4ad00d500ae0b68905002a251c07b8173131a262c4b480bb005625642dc8edb0cbd05ce327896882db195c4b440bb802a251c07b898b046e05b2015c02b131200544a380f7131616840f38987017603dc4c58651120a08dc0cf40bb8176263209dc5d102ed02ee07b81a9131500ae05d89690ca6261c07b898b0b06060c0b9802b11d603dc4c58015128e090475b880f198a18242f18bee805724cc0c285cb08da00ac00a81bf1f9213741aa843702762afc7ff41bf85b206142e582e482e703dc4c58015128e194c4c3898d1d76171c0b9816c830703dc4c5802b131e060c4c681a98b8e01920c1c6c51576406a05dc969123a194c4c38015128e0e54327898c80d7171c07b898b12ee083c54c80e88057060c05d898f0c2a03dc4c58977005601ac4c481a90d8a26342e3866110122a143f3898d0b8e03dc4c58015128e14b415085e5100a2b946aa83f51da106a68b6898e80d701ac0c180bb131e18540c3851f1266052c10e4183802a251c48e8183131a0e544c38653123a060c4b480f7131600544a38977054207ca0c1c0f7131600544a3822d0176263c30a806b0d8a19347ea89870b06262468d89be82db195c48240bb82da262407b80bb131505b600a894700d605b407b898b045a090411b891d11d6400c482416d89ea311c2cf414b85b219cc13f406b80d6052c16e8932829701ac030826a80d7052c00a861505d203dc4c5802b09ea03f403585bb0b061684475828f131103f600a894701ee262c2e38237131a1944482406b81ee262c631898e8057106c01581d3029605b4805402b8c0a00544a3852d01ee262c015898f0c2a25dc30e89890b4201ac4c682a10b8e179457284d30cbd01ae07b898b002a251c326898722360a72015c6a101f90056035802b002a03f620d82e30c4901ae00a802b0c0a03dc4c5852d0d421adc30a89770c3a26242d0806b0cbe20244078807155a2a144f0836b01fa) (ReplayFast.packedGroup 6 0x2402075c90b00ae041c17187210c9a09dc59c40698cba12bc4e640578836106408383d516f223fc4de890b0cba165c18a8359012a09bc01380eb043e179c034805711f503ae1a680931836175a02bc02700ae03ac1ab84578b56001220dc41b07060b8a217cce10009106e08383d50cb90b4e13786cd05a60784180441987aa041c32e83590b2e16ec171821f07fb126446e43d590120dc60aa8f4112050d6633081068603087c79c8094856707b418041818c6e0f5431e416182c22504159894d15ca25120b0c8fd047a231c6ea80d305660b6410f841b0302251423d802702c200144a685a106e20ce41fe841906b2250c17a87d5010110664a685a11f1e252a1fec339129a1684320844507fa05541ac89531296388c7b34371886a0eb41da841906e2359c2e8842f12a63eac495442f929a252c2d08a591099106e06982d911fa08f4463847b043e3754013816106ca106c1d684350302001220dc41b06b2252c19c82b3129a1684420441b81a60b64159894d0b420ff40c9892b00f61d221fec9450eaa250a05cc5010171084e1838e8880d716e403541d583260752108c211042501ee16d807a87f3122427843f5891213aa00ac4a100290fce24d801487e3127c00a4099813200521e1c3c3002903d607a801487830f0400a43ef89b200521f2c51d00290f7e28c80148797134400a43c7899e00521dcc4cd00290eae265801487471a240c98dda86371a240c98c7e81ef16c407b41418cfe05020bec47502f9012618d8048802f172c00b420f81f2083a1cfc6850755042633f810883e3064c0f841bd88ea06f20d8c24f03610e5602187de8713286409f41d583aa045206ac0d5027d0e1e2df878485c31a14170437f8f7e03f200cc5d100310cf6342833c8207040c02c437b8fa6045a167c65d027d03ce85786c880d303cc0344167859e059a043c475010d099e2e5826686d700d41f740f38b9603ca1adc68707710d5623684dc86a7174490840938b86024a195c4a7141908c611881168633200c0a9423f847e045218accef020d0c2635a818a85fb0bf408b430799da04fa180d14500b10bee79b813885e7422c07d42ef9e3e0452174d1490d910b9680e818a85c726ec08340ab81560662166c34d1d710606159913d0b42060462c8a1b101e26f20c0c0d31baa2514159913d0302080410f89bd100e0b3452e836b19022ca416fc5130ce10ace47e823d118e3754069821f04fe0acc4a042dd8e9a2de2159c21f01a6375415991490c122de44038a5d0bb63372159c18505650b666ea80d3043e018c11b823d1292231c22b894d030a09fc4a08b79100e297489f82cd92a60ace037892a84ff009c13f429f96f2315c0f28807102212fc25e8a5d0f963f4c234421b893a0052031cdd501a6087c47e82431182086c47f802700c6452413f913d137635f213fc5cb04fd018e10d88ff1baa034c10f80631216172c0798d4680c7018c37d8015193a26f210dc903053e241c069821f00ce086c48582a1100e2de2150cdd501a6087c52e8aef0542119c04d82ee85433754069821f0c821bec03191490bb61aaa10dc60b1a7e201c04d8a5d15de086c5ad82b50c821bec55e8642853f034c6ea8185053b26ec659913c8533128c00a4293869a022450b427f830a11bc0db8fd11a8d09de138913d01a609d4488806111f509d62f283fc84e3243c09f823712a106ae0c9813f089a2692006c00d035507c600681f081a70034069426f801a1bfa135c00d0e0d098e006871484af00342c6422b801a1dea047c00d011d085e00685b2842b0034699420f801a0e2203ac00d00e9082e0068530840f003434d41fb801a42c20f9c00d234907ae00691a683d300345a141e7801a330a0e9c00d13710736006856c8393003487a41c3801a43920e0c00d114106fe0068e8483530034438419f801a12020cdc00d0db1066600688f2831700344ca417f801a253a0abc00d0905054e00689248297003436b413f801a26a209dc00d0db904e60068960822f00344bf4115801a25c2083c00d1219040600688d681fb00344d140fb801a267207cc00d135d029622084b90d26318440f881902ae054c5798a5d152e119c57b80a481db00347f1892503d2253a071c00d00c224ea063c61523410186083800d00c20b6c10e80e3030a085c10f804d032642f434d865f1012203c5428cc501f23eac1c5860501da1b340638bd881db003407c838b009a018416d821d01c6085c10f81850d36197c4048a85155a42f4031801501da1b7207cc00d009a018416d821d030e038c10b821f030a1a6c32f8809150a2ab485e8063002a364c30a863302fe03b633580f91b3a360a071c00d05b60874030818511e60134647899d1352018c0c9869b01da3eac1c5860501c61b344a7819f1a86195c3f8854716f9038e006804d0d36018c071801481db0034026806105b608740c381850d36018c00a861501c501860068061009a0b6c10b821f043a064c13f818b06f603b40bf89af027e023440f80c7a45e3712046c00d18622a8432f8d3280c3003402682db042e087c10e806300ba018406381d11f5609dc13f8281063607ec08b82710cb203ec04687770a86151485e89af248e117c19c856701fa2844407811480c3017403082db00c6052c78840fd801a26a44ce8cc31545038e00681931352))))) (q (q (q (ReplayFast.packedGroup 6 0x5c194403182a60254004826f072e0bf406982f31f1a201c57780e106ca00c423584750f7903860a9809504de172c0048027043e038423a8efd00be41f2070c04b02a60254004826f123e1ccc1798f8d100e2bbc18c82fd0b96009c10f82ef2212035c0958e2e80fb054c04a8009123e012c399826f004e034c10f808705de01f417983191f1a201c57780e10b960bf4884803101ae38bc1b2812b875e026c19c916b142d038602581530e660bcc7c6880f14361c14491407d80fa248c054c2fd02a60254004891f00961ccc27989bc80fb054c04a80d304de021c1778009123e012c399802700f9024e2d0860d18a226f2048c21f04de034c04a80270ba2153404382ef0e6602a403ec2fd01ae0e4c049809b00f9012e0a980950012247c0aa805d124e12ac0c980d3009605940af826f004e0df447c821f1f8a0bcc1a985d10ca6006402382ef079202442d0892301bb179c22b4091888612ac7e2850f067632ea044c2f3179a054a025c04b00bb054c029c64d179a0bca025c15502a6002448f804b0326249c25580530ca63f141794053923e055449384ab00fe0bbc22180528097002448f826f043e378423a82ef05fa0e5c25380dc801309bc013815301a6087c0b4847b00120384095843709fe012c49486cd06020ca40f181211f9e0ac2025c6a100ba054c13780d3043e04ac004843709fe11ec013816901c22c5c025808924a60b3403b40898b961642025c26f004e11ec10f80d302d23bf417e8153001210dc58b809b01c20d941ce81b7008e024417782f50b42248c1b9804a80bb09bc069821f08f605a402e81d104de009c069847b02a6002421a821f02d2017400280e100fe02242e583b100960ce41a5834d05de442418c8080811309bc069847b043e05a40c6805d804e0172004c095025609bc01380d308f605a410f819f0e660224004805d80ba3bf2004c02708f62c5c0b4857f08f6009c0b480e1001207460c6847b02d2009c1b9804b1df9022623d802702d2038458b80891246172c2f381b707660ed477e81b90c1e136c2e6812307d60fe41e5419f812a034c16986151b85022623d802702d203840cf81e3037244b42e8844b07660ed40238331011106e636988510ac5067e0dc832d0ba21b4c896412b88f6087c137802701a605a42ab8b16801311ec013878b07660eb4091845d0ba2002458f40dd82a60254177826f043e110406e812b0b2e197440488071022299c57787cb08a2387c734853900fe026c693814f142e0bea095c15301ae037419c8153012a0bbc13780d3043e315c17d8027075e0d9473487a115e61eb403f87c7102214e432e89bd029e0c644918a1706ea179c049842e81bb054c04a82ef04de1c345f3862f0b2e1e64533836515de1f1470f85350136107c1c282fb004e0ebc0a9809504de034c25d831881b704ac00d40d785de09bc04a852d05b2107c60d80db00be057c21d843d07ce009c06e814501ae1f1c26940d7812a14b416c80db02be09bc02f843d004e087c20f8c1b08760f9c06e814901ae01fc0a282ef0f3a0f445e440dd85de025406e809b207a0abc10d40dd85de087c06b81d100fe27e43e3821b0f3a377a06dc52d1836107c1778095043e135c06e840d04e6067c17d843f16f20f9c40887cb17c6055410d873313f2140406d81e484e7037420682ef083e14b460d84d704de025401381d10f8e2a844de865d0b5a0bcc218827312150746177821f17c6055439985010c5a14f4252814f1956086a06ec2ef083e14b460d84d704de025416c821f087610f400280c5008a0f9c01381e103a20bcc18185ad0752197406e881113f21f2c5f1821a83a314b416c826f000a078404a843d004e10ec1f380c518360bbc10f85d1086206e40e8889d0c9a0bbc36083f30e66129c27b8dbf035510c62968c1b083e09bc04a82d9043e135c25d843089af14b404d903d09ae089c1cb8e1f15e61f1c5f18535094a005226bc09b04ee0e4c48844bb804e0d3403e80188863009c2e885e70a5a306c20f83530882175c03e804707ce10c400284bb02be299c06b87c513f2134e5f1801482b3009c2f38441016e0bb419c86550aca0df470f8e6901360d941d7841f02b21f1c3ce84bb00be103c45c44bb8a5a306c002843b02be0f9c06b807f13f211441e8c4a7002905661e885350a7a0d1425d812b02b113462d285a10331133e8388c42899b07b411d80aa899709d4838437f8cba0b8c4de837e878304fc1358dbe8667128c1e08333241e011a251c09907e10f2e1dc83cb008d12862ba832884f303d413c449f8a12045a24ecf8102a5126e1128100891315d402c44859f9e0162241c00d1dbd11be14b805887c31a0c350846e82270a641f883e1022501f60b2807c8903045c135886e8833106407d85e51f5911be13581170d9237ec621446d876e0fca233c441022d117e0c584fb08862d2211cc2390201106e2228116883315942f180fa87ab1b14422437180c224f213bc27712120dc41ea890f00c6015c0838155083232842e2821f0932034a1eac2770c9a24221b8c2771212193471e805711ba041c6ea8bfd150e09dc48481550c9a064c48783d50d1d09de5e6810681d7015c083852d05b20dc45c2406381d6018c083890b12121c847a1406391f6015c08380d304ee01ec0314419921e0f5625783598ca6) (q (ReplayFast.packedGroup 6 0x89c13b83151222010c03b8193121e41a401a890700ce3e347e29063102212fc25e82bd0f9605ca01ac02702d211ec2a78efd2322052408d8035231646f208dc5cb0aba156c02484372316180a03bc04300320024113826f01a601dc483816908f6037e36980450bfe0fa40dc40778012089c13b891100320bcc2f0852d00e6019c6214073905a33cc4f140438012089c13b85e105f601cc021890680e701dc17d80190012089c18a826f01a605a4369804500e6022642886d303720e541f4804680e7006417985e108e23e3403982ee80ef00642fd40419bc21d5c03b83730599006602080090032089c13b8cfa8083010432982ee8083010413780df05f6174404440df8032002411382771222034c10182ed0b722de44818d9f05ea20242958a67150a19343ad83991ebe0a2a044c2fd0032034c137809506a6009c004822704ee24441018393120e11ec22580888083002400c822704ee1c7c4888cdf105a1c2c22082fc803301043998009020e089408080190bc209bc069821f0c9a037c0a5812702be00140f0812b1032297408d412b827e064c3488059050215d419341278c9a010406f814b027e064c00c85e101a6087c093882b150a1a4402c82810941049e02080df0e66046e1358c4281bf193409f804103261ccc0048107044a040400c85e104de034c10f816901be00140f0811b1056049c3a18324824f0164020864d0e66178409f82811b1e207c01a821f01a6041c0c98009044a04040b4801901be001413781e1023620ac7e783e9188613d42ad822b0e15046e542869100b20a04163832481bf010432687330bc204fc08d82811b1e206452e81c5006a002408382250202034c0b4860118860fa41f184f50ab611c406f82ee8237034c00c80410e66193409f84890bc2046c4158a8500b209e471d811d8ca6045208dc05904f20e3408b40e78012041c112810101a605a45428d0300b212940738279024e38ec17740d79f4e045a020c64d01a600640f58009020e089408085e104de087c0208093831604fc0aa84ab0326024608e8116808305a4366832d06d607840028615241a157c1f4843880331784004826f01a6006413b8227044a040432680410a3e05a436680450122006c35f40918a3e103c919855e808b078c0e290ca8083002413b8227027e064c0c581550ca60bbc253817a80331ccc02080190ca60bbc34181171bf6364200cc0410bc20024113801905f6010e67d80428033010404a80d3003209bc04382ef0ba2009c0b28009044e1ccc2f0821f246e0aac04881d70126242c1ba89030726035c04d8293075d00660048227012a010439985e104de034c2fb890f19f609d448585c500860bec0138353003216ac023404396f2295408d40418ca60bbc0048041044e034c13789070c9a243c04a81690e66063c1768609246e010c022804724660f24219878b05f616e45bc879b101e130c66280e18a662e3a022c7330c121a0c04a826f01a6087c1a981e3038a0bec1928b79056a2982020c18b00821ccc30485f70326034c0048107044a04040b4826f043e038402281e300fa1aa44168c37041a194c004873305de02a408b40e18bee04fc399804724660f8c32982ef0086037e08b846507e502a622082030e31010e27a83df095e36fa020c04300820226326860080fb0ad4242832480370b2c02c400980120bec0a980a916f2201c52e801b19be1cca02ec15316f2201c52e8acf10221f2c4048a85085a19f406683a30a0e05ac234401b82a6002417d88f900fa247c5bc88110f962024542842d047a034c176815500ba249c25584210746367429f84fd0be6006a03ec153012a034c0b4800905f616e4044821f01be24a4169864d0326249c32e86150d9a20244078a85198a244c1658329065a19ec0eb807d0c0a1eea06fc1530152002416e82fa81530224326800905f6054c2dc88f9047a09bc0c780d305da064c49380a9123e2de42168809101e2a1466283a3019a04dc0258929058205543b18d9d0be60a8a066c15308420a7c1a440a982a6249c15a800905f616e404a80d3043e05a4054865d10122a140668329064a1b340eb8c850e6503761ef83f2819b249c0c987a48153054c00482fb0b72197409b8153012a034c0b4892703260ad447c82ed043e20245428913015224a416081550d9a1d8c41b832905460f247e740a9826e09bc0c780d305da02a40ed82bf0ec21ce2054c6a5124e203c662815300120bec2dc8b8e80fb0a0418f8beb0d25012e28385050d4a11fc31e4039900e297427d84ab019900c630486368023037c2bf855c8013054c04a826f01a6087c01380110152248c2e5800900620c7401c400982a60254004839705fa0044140891f00961ccc47c823d01a60bb432982ef0c9a064c4938323104e0d8c6308dfb23f2184477c40178c1a16843da8b59089a1104201850706d900460698153012a00440b2815f04de009c10f801706a6174400c804701ba038200bc153012a002417e891f00961ccc17990671f1900460a9804b0e66005c491807d05e600444de407d802e01f40a9809504de034c00c80e184de17440a9804b0e66248c30685a1012a002448f802705fa0e5c329910901ae2f6c656401780fa012c0a980950012247c137802701a6087c2e582fd00620d4c00c8653008e16ac32680d70296) (ReplayFast.packedGroup 6 0x84029821f0036049c399401b909e01f40aa86c707ea059400d8328824f0bbc069826f006a0064070c02100fa014c1f040b584d60932054c03500a600841378117024e034c00c807d04d602a436387330167310c3418de88153014c069826f006a0064010807d004e087c05484a509ce0f9c1f582ef0166172c2f383af0b56045c1358365000a1e840af807f142e051c2378328816702a4069826f006a0064010807d00a603f427382ef07de034c02c8f7f08be1cca054c05301a60064237869e80fb1b4c0a486b10cde10dc427402180a6006401a826f01a60024010818b08de0522010c0530012046c00480210e66014c34481390c12479c7d8406d851a0d743ae40218012034c7bf802080bf0e0c07e8bf3022d0026004815500a6064c09c805f01fa168c30380b5022d017e02984190012055402980d3070601b2010c05300b1002639986090e66014c09f8193027209bc069807d094a00842cb85a3041603f432982ef098612bc26082a3001204c405940098ca60bbc0298193001220c402c805f09ea045c0548522816704fc2618193031e0bb402c80b309ea1a9c415882f150a33140ef8533083218ea059c4a500be12bc08e405f87e60fc407a880b0945008603e805f00a604e40ac873300a600844178cc50166014c09f81070e6600844178cc501a6064c004826f084610a40958053027e09bc0c780d305da0382095c18f05da0a2420c812a8043129401a80d302d2014c09f8193020e09bc35386a909ea06bc010841f0262156c151847109860bba010c1af016e063c17681a1004106be260811c83430a2420c8d5a804314cc27c82a30c7a1bcc3f980210f0d0566069873300a604fc004810704de063c17682f30bde36ec09f85ef032604e4211842902560a241518bd702631a9c38b86a882571a446ae881914ba1aa40ed82bd08c501f6029813900fa014c399813f1b7e1ccc0958053093d04ae214842300a6002409f81930832327c0d38821057a1fac1cd87910776177a03ec053027e1ccc02c803501a6017c0b481930032087c09585970416106464f8dbf034e208427a82b5198a18ec0eb832500fa0a5424f83b906660fca095c4190809017e3998053027e064c0048107006a034c176826f0316017c08b40b3883218d202fc139016e063c280805f041602cc61f84b9023902ce28080b30f8a1f0c5428a5d1e260e9c5de841d0c5236f4151405f8a0202cc216805f0a7a1f0c78983a7009e107439e82a303b617cc25e885e8167398c62f83a280bf1404216805f0f861fbc3c18c3f084e0a8c15384b90de61cec3ba802103b637742f78bb680bf3c4c1d3872a80a700d405b800901a60bb411382771222014c0c9890f01660bec02f89071206019c2dc8b7918ae07948318807097e0af4789872a8117204401c87cb0a7e14f425284f507e5017e17e821f01a609bc01a808b0502056417781690012089c13b812b00a6243c47d80b305f606dc8c584e1064a07844888b79100e2974577822104f20014238805f02623bf40d781a10b1e0d9474a84171b920fca0dbc911056a2de44038a5d19f630e20acc0d301660bec004822700a6243c0c9808b05da0bf45bc8809150a077c533801c8167002411388fb04de022c140803501a6087c059890702d2153c0cf903d04f502ce0048227120609dc48880530326198c05982ef0ca60bcc18a8cfb1f1a418c1018b8c81670024113803504de04ac481866301a6172c13b891100a6243c0c980b705da087c223844109723f1405982ff05e62f9c5798158833f009c23d91911df901060b4847b0081052636990cb0d3e078c428412b8012089c13b89111c620b8c626890a81473bf40a4814706aa011c0be80492315022e09580a30ca6022c004412b814619744048a850012089c32783988147002411380a3121e04ac00482271bad04ae00482270146243c01a826f01a6087c0cf81690da604ac15481e3065d067e004822704ee24440338c488257002411380a3121e006406986d310a2362a051c009044e028c483868902562024542839882e729743db8d3b083904ae01a80d302d209bc0048227043e2de417d847b0cba0b8c0208314814709bc004822704ee244433e82ef006a034c10f852d09723f1434982f3103e1e745798aa116f2197417d859705c6240c03381591fad006600c8034808b0af423440358012025424d8106803300d40b987330012006409581170d06082c09c85e10112011415e8d3b014620b461b820c8113108c3088c750ed9011606982ed04de063c00c82f3025617ec10585e1077e1ce40228569155a1fc4738404581a600d40b987330d060064095820b02720bcc2f0826f085a062c0b486d3008a0224238822b00ea3b2a0c6c4290c7d05ce00c81730bf501b609f8139031609ac21684ab155201b20b9c64f02aa0064095820b006a04e417985e114720bba0b5c7dd042904ae09581550d0e00d400c85fb043e034c137816b0316045c13584450e162d5464387c70f321e9c0b9814f0c9e1ecc177417382aa046c0a6c445094e387c228809b029904ae137801901a604ac0b5c47b01bf05a406f85fa8257006401a87330bf604ac341826b19961cca095c117024f110408dc64f022901de6848aad150a43541d1804380661de41a1856e806b02dc00c82f30012034c176826f043e))) (q (q (ReplayFast.packedGroup 6 0x5b60478007017605b40b7807d88f601f20b7c08f000e0e0c364811704161064341864f01f6045403a912882db023c3288019000e0e0c36481070c9e031e34181170202045404184411d5d02ee0b68058814f023c0eb8058811f1944036c64d00da09dc0478155099a029c4048aad092e05ba047c00700da023c05d81cf018d02ee0038ca70d8e0b4435d85d5000e093c65381850175023e327808f00da006407c865f1012055460f81c6811f193c00c806d000e0554350857907060c5c04786611012201c4088a6715de1f2c17885ad047e00fc4bd408f932225e476485ad106501b6326806d1342178c047406d8c9a01b20e9c35f12d5072e3f2896680e7172c0e5406d83a601b40038073126e1a0c82f8c43089a20b44cd8aa101a2081c32e407380da18240ee880d0bc601cc8a586a683c3141c33841dd83a6075e0b6800683a719445e6801900da0c420e8c42d009506e60dc88dc835f1e440d741c599be0ad47ba41b99c622d44485407d80fa001a0d1cf1b0155037e06f896c82bf2de44de895f0b820dfa020c265008101b6326806c81bf02c482b407d81be01f2036c00700da05b47fc407b988611e427a846c80db1944327800705da1a2400c807b094a057c4ba8983134224442d6865f1ade43f44048085068201b44f9415f8c9e01ec1e386510032057c044897a82bf04ac2d68cc88257110c370407b8ca2006432780070da601ec07fcf21134101ee00c80070cc2201c52e80ff16ce25ec49b883d00f503fe00c8661100e297407f86850292110c22c40ff803203fc406909508b103fe330880714ba001c03dc2970d3e310c66f84f5056a0fcc6a591ea800f1934003402b9012055435081c4801b10645ae4007800e003403d864f02aa045407f87c50316129c212817f022e09ac5f1802b0a7103fe60f8154807f129c212844f09ee00fc5f281b9074101ee00381550d0e003432780070d420c5c32882d91f25003600380ff00f6001c0aa80ff0d0e1064328827702a600643278115088603ec0bf812b01fa00345aa87090e9e1e643f581a302be0d6c15182b7040904ae07f80070256016207fc0ff0ca2001c13b81550d42193c18b80b301f2333207fc00701fe04ae362812b07a905c60b8832a80f701ec02c41cd8d0e2b620e2c6870d2907063308003101106e625b8366836f07a466e41af8fce2ab45d291fd08f1068e22184b1232906861bd897a81eb03d41f283f0833f08b449441898b422e7a0becf63170505ee32a8018800f19340034071822a045c220807082d705fc11a81d3037e040406e819882b30f641ed8be6801f41cc0cc4007801e193c3288159204640cc328864f001e056420c91bb0166001c20c866110121104776415982b203e40bd86c9022a045c2208683190e05aa0bdc17b13420fdc4d382e91e8505ee30480f90cba203c50d8bcd22fd05660ac817f0d92045430480fb022e1a0c8398e1d105a066422086c902fe337c33c81e90d0615e41be8cdf0eda0ad41f682e70efe026c1b781dc82b305642b089a082b305ec4bd8159120505ee0bd89430e92252c220845882f72f344b68b6712121a0c0598661101e201c4088cc514ba1edc5538679028e337c1f682b50dea05ec10390c082f70df40c780dd11a60b9c01280831cb505e62ce83690b9105962208b5482c30f94002415f88860d04743415981662f02044c7f50719003e326800e80e338cc080400f8c9e1944038820b0cba2024556871b016602243418071001e01c4105865d10122ab438d80b30112201c52e880f198a252c4ae897b12da2d9c73084ad0f6e01ac016400f841619744048aad02b2003c7cc800682b3082c2b440898432149a038c20b01f6106409c86c9022e045403a86831e3a1824044844100e207343eb8aad166a144c0878a6f0fe21d020a4c38d12cd051e4a589a103462482095c5d90c360e02093c92d12623d1c49c412382aa1984404880d0625039e6148116805710ac015406f84ee087c00c8233038201ba01ac20b027203ec01a818a81c30584121911681bb095413f40b3846e0582054c6871065028e239897881270f0c06e4077998e1b22029c953048223da024c26b02f208b41cb403584d6331a010c4af02f5006e5528f748033006410f80d304de00d4010805300361b2402480110316055409f82ef095e064c08380b705da045c13580770d3a07bc3498c61150a053c3d3814c80ef1e64533879d15de1f140c4401182aa009c0b4847b0d9a37840088efd02460fe429084371b850126029801b0d92008401a826f01a6194c02486cd02f90126029801b0d92006409f82f30bde024a00dc053003204fc0c9802106fa041c01a826f01a6087c35084190c12006c17981c9022e012408a808703162ef403b882a810f11d404385cb004e05a4051854e8093014c01a826f00420064350801b0392045c2e58419027e064c01380d3043e119c2328d09016631740c584f5094a05a423d819f0aba016477e804904f1006e0298419003204fc01a826f0042009c069821f06a6174432982ef003636fc62184b91056062c0b4847b0896016477e80471f9e0b24073401b8ba20d4c013811704d611940b4847b0896378477e80472322048413c80588033193c17780d3003202a4427801b0d3e1b1c399826f01c200d200dc64f0152034c13780350032) (ReplayFast.packedGroup 6 0x20cc4bd416b800e179454287e716f6177c2468c86829b001c32f8e03199e20242458b4c80cb01dc032814d00ee05ac900800302aa177408d416b800601944d2414d80ee0534032c0f900c905360018077134a166c00189a5173e26b2092c0070cbe201c52e839f04ba0a1c25a40778006001c0478155029a267c03b899109562e0203bc14d011e09dc5c28a85070601da07fc0032179023e07f8125011e05344c88b67103a25ea047c7f50006001c004808f029a2d9c85e83ab188613d41f983b7209619820a6c0030b290496001808f133e26fc074c809100e2ab43f38a5d01af000c4cf821308f2310c66f83ff210204dc23b40d59262034448d40ad800e17cc2598cce8123000c501408f811e185c5b3881b12f5023e001899f137e201c52e8003071a2602043c00301a9001600482650a9e009c04385e7015a06f400240758006243c30b8908808f034447d400d800e0c6c2f789bf10122a143488111100e29742d6830f0966155412e82e1077d0026001800901f600340e48007000604fc08a8155088603f43848a1104bd00360018007001200340c5811501f604fc2f784b9008e02440aa40478006002409f800d022a062c25c800307821b22006c00d0032087c0048107008e081c105818502d63ef402c4047801a011c0018007001203ec09f85ef020e079c0b580750ad5011e0048019008e03ea006c003000e002407d813f0bde0454083800d02aa12bc347881f0e8a023c103820b070605fc59b810101ba1272047c003000e002407d813f0bde04540068cd702a901fe0038b54801b001c004800d040e1b2408a810701f601fc415808f03e6207a047c003000e04fc3e08eeb011e05fc02c80d1022e054c69d876d083901fe00380d6801b000c00486c901f604fc2f7800d03ce0cd2006c00901f60454006874f0fe220ac03f40df80b203440cc407f8006001c364813f0bde041c02381531e2a021403f8cd5011f001c0ef82a280ff001c20e830b15663a7a023c07f103e33cc023407f8006001c09f85ef0d222e4c02c400d8012003407d404780062d1c09f400980060024023807f12d625cc04b81550956075203fc0070006011c07c800900fe267c82e8991121219742878809150a077c60f8155000e201c52e89a1080200dc925407f808e03e4004807f011e037c0748155088605ba074c003046e03e48e8872f0cba02e428d40df81d201fa047c003000e011c07c808f059d011e00380030af20494480896d12e609640238003000e04944b9896d120209644a18009137e202455680df23b104960018007001204944cf905d12122e244a5814d0006001c0e041258006002403f812505b2053600c84cd01a24762092c009038e01fe0018007121e241c25c8fc48013000c0038009120225b44b982590bde250c5b0914111cd011e11d82271ca500260048bcd121202cc330816d10110026001800700120554023899f217a0082023c00300121b3413b807f008e087c00c84cd047a018416888c502d2184c81a832903c6185433d82b102430494311408180060dc203fc00904ee011c10f80191e521332023c00902aa011c257831a808f000c18381708013002407c804700fe25744cd8b79238a27aa03fc04700120532023c003000e002407c8587008e197c0748809101e201c4cf89a113362a1450d8a5d0f82077c8e2885705461a9c2958580808f000c00480f90b0e0064266823d0e4611ec0b482eb0a9e009c0dd851b013601fc220820f01020d9419c83ad086a10dc00281b1008e04843af40e981f203a2004c0030b0e073c0f5893703ca002406884cc83cb07ac4d081cf03ca161a0fbc0070b2507960018007133e082c28781e483d7000c0e7858703d6002426680d10416197440481f714fe348a0fbc003041619740fb880883d7073c0f5858683ef441407341eb841603a20e7c58703ae073c4d080070006267c3308809150a1f040f2c97b03bb110406341d78032099c26641cf8b0e071e2d680e8814b000c00386c9031604fc13580a5022d038e00180e28383267c82e8b808327130423e4085800e0a24261808503f1043e0038289080e043c50e4171800e2fa40aa416f800e2d620b6ca8500ed053600381910cba202464384411f32255a08dc0e7101103a600381c081cf001c64340c7800e19844038aef14ba1bbc07440a7800e2bbc52e844103ea1edc377802c811f20248828c8680ef000c003894b22ee267a003c19300071934327808f01f6045403b8207000e000c05386c90706031a053c08f0d06119c03b8bd30331000e328800280db2f5c0e240038c9e1934036811500060554221815500da03ec03b85250331000e0368115020e029c0a9807700321b243418419033203ec0c582070c123a5c5eb80031ba61f643f8874b03ee021460c40bb9f6a1fe203ec5010f7219841b2880717ba162a03bc64d011e001c05d808f00ee03e403e86c90c9e031e047815501fa181c241407d8c9e023c03b80fd022a12040478117083203ec03b80fd0c0e0454651813900fa19440838019018d02d6068805880ef05b403b864f0b96023c135818b022e001c08a8441016a1b240aa865104ee129c34380e716e6321c3fe8bcf06ca04043d387c514de0ce413280270a6e053205ac0b5022901de047816d04d6062c07d820b027201dc0aa81710235)) (q (ReplayFast.packedGroup 6 0x5c0b1818191aa17941884163804e05542558cb6804f0c04013812384ea242a013c301002e009c11e827511a9009e180820105da19844038a5d2112009c707830912f2058c67e40278cc2201c52e908905da08042678661100e297401b81e1058d005e00b802703f213340ea89c3101e286c0ea84d113ed009e00b82ed004e09bc03386a102aa015c09189930612247c47689c3015a3e0c403810f13de0bdc10487670585048e00b802700ce055413784ab02461dcc4784123802e009c137806702aa12ac084c4d11f45019e137830100ce383c4c9862b11d9019e0338e3105c6242c4f590aa80cf09bc033892311e22ff42dd810f100e29740d6803702123812033c26f0311009e0138061002e009c02b84cd0245009e00b8301004e133403340278602080417680271c1e264c1848cfd042a25e40b1c5130a2219c2013c30100ce19844048a850746201c52e80b705da005c2678661100e297440887cb101e3314268860d058e056c2838468802f005c00c8065004e05540b181d5138620240e880ae82c7009c0aa8017003201940c081631326270c40481d1983e194c0584163804e055400b81628303009c00b893502aa058e00c81038cc2173c4044027802e006401382f11f0a0752013c017060200640138e31120e2074481402785da02dc00b802702960c0400c8265031e040c70789930612085432f82b5101e201c0878cc514ba049c1e486e50301049e1518533026218f2081c01706020bb405b8027003219844048a85074620443e5880714ba019405b82ed0ca602c425c831d03be11a2013c8fb004e02ba022c21503a9009e49a83010032244c3308939101e201c40885a10c1a08546628a5d0f96043c0ad8044802f005c0aa8061015e058c08180271269040e6d281270cb9009e2e880270ca6040c497845b1261058e07c865d10122a1449b884b1269005e180801700cf242c03382c6802f0c0410082ed002e25e44c989bd058e201c289851114ba19c4844401786960d1c19381d1060208040c782ed002e369432e860902c5005e176837d0ca602c425c8017137a25f4838822b104e422401b8bc90ce207bc127830c802f02e400b897c86970c041a4c28d03550d1e193830105da194c1948102864f0c0414b80f90cba201c52e8d91056107461808661100e297419384cb1885058e4038a5d2112203c6628f5920e243ec0e8816312f108e678d8239020d0ca61948934853b02cc14e407f80fe2dd21a0c5a70151049e4038aef024e24d219fc12b0236198219dc4af0f9909ce13981e4844b089440f407f80fe1e6219cc66114be3d6219ac2e70c3107ce0f9881e86670d5c08f416d950a1f9c64a816d094a11b2134c26912450aae08784d4814b029408a41f1855607c405c8944866312cc64a432f8cc220244b58a85052625e4196c321018d0cae18b80e6858704cc1614329925e02bc05c8930862b201c52e84ab062a29f2193c1d5051a3202131cba1125105ae0b5882b107a045a05dc065027e03ec0838263017605fa131c2ed00ca1b2413180fb027e002408b84190d461fc44158609071a310c18986370756144c1df873903b63a5c3e78a2100f50b8641e822106150af608b8445044f389c113426380ca010c0aa818b027e12ac20c845508360552021c065008604fc0a0c1e702fe041c20c8c771f9902ee20c82e080870194364818b020e03ec09f8009088e045c05d81c9040e17bc2d7805901a2054c0018141097a12fc6798042840b0c2c15e82048177019413586c901f604fc02c8d6901f604fc760826305022d947044007800e02ea03ec00700f904c6003813082e7001c0b94021800e00820b2c00702c9005e00380168117001c045400380060f0201cc0070071033600380cc8023000c0084325800e20da034c00700d10a7e003829e8647000c8104271800609c20d5c00303550c7e003906280c3000c030404d8006013218ec00708010c5600384c88627001c3b641f1800607c2188c0030815098e001826284db001c136430d800e3182183c00308a50c0e0038cce8603000c39742ff800e427217ec0070a1d0bee00384c485eb001c37742f3800e1c0a178c00324610bbe001855885d7001c19f42e9800e12b2173c0070f6d0b860038f1885bb000c39142d380061f42167c0030e690b3600384108597001c1a342c9800e101a0fec00303f90b1e003844c8583000c18642b780064412158c0030a350abe001838883bf001c0ef42ad800e0ab2155c00717110aa60018492854f000c18340978006025a14bc00323a107ce00381f2852b000c8c44293800e1f02146c00320e90a2e00182ce8393000c0e442138006084a144c007191909ee0038f30806f001c01b4279800e345a139c0071f4109760038a9884b3001c6ba4255800e3c52127c0071fa508ee0038f6c846f001c3fc403d800e00f211ac0071da108ce0038af48457001c6fd4227800e1c22112c0070e1508860038d3a842b001c42b419b8006066a107c007091d052e001814a841b000c493413f800604fa101c00312a107e6001890e8277000c09d41eb800623620f2c00312e5075600189a4839f000c4cb41c7800626b20e0c00312c506f600189808377000c15841b18006267a0b6c0070bbd023e00188f480cb001c03b806501f205b40474171933609d44d0416d82aa) (ReplayFast.packedGroup 6 0x2dbc4038a5d060236440de4037802a073c17680b7007207045bc880710222bbc3e5803702aa06f427b8ea915be12a473180da806f00540e7803903822de440887cb100e297405b82ed060200dc0de828d1cc636e48d98ade807300540fc801703ae005c00a81cf0af201dc2b286530b8606f433081e5056e2024403881100fa299c57787cb038e00fc0aa40299b3a3254257896a802b00540aa8029003219844048039014500a600b801500ae0b440148cf7099900a600b801500ee00a401cc10302a900a60268934804f0ad418f4015804e005400c821f002e00a432e85970b760ff2014c0271206241c180880714ba33ec5de4027802a006400b84cd01a224d400b801500321334068823d03ae0c0417680c2802b0c0400b82ed00ee198400a8907120602e41ac40158cc2201c4f78a5d10122a1400b807706020bb400a8027123e25e417d8313083a0544329896a804f198403b8653100e27bc52e8809150a013c18040158cc2009c4048ab1002e01dc18080ad002a2344476865303a500560138017060201dc3308809015a00a410088110f96201c52e8a8505da0c5400a80370072194c044850709de13a443b403991922334280829e802b0bb432985c30652055c1998e65076a2bc460d83e707e600540a280c4804f198440389ef14ba20245588a85002e0c0417680b7004e00e4045891f05ca25e417d82eb06260e3c20e871302a2395a045c66100ee194c40389ef14ba2024542804f812a246c05c8918807319844038aef002e01dc1808251007224d44bc8ac302ce026c54f901706ee0f0c19b8351023d00e600b8301029601dc3308027009e02dc17680c30602198417680b70072094400b807702960b14561816722d2032480b814f06ee0f0c0458653066e10b45cc857300fa255a027c25105da194c2e18329058a2b0c0b39169202e03241a680cf019616ac73240278cc2201c4f78a5d101e331400b807706020bb40c780a9015a009c48f895b12f20bec2dc8313021e013c20e873d0546076c2f9818c804f19844048017060201dc05680b70152063c40389ef14ba2a141768095101e331448b85b9004d030e8a5829f125902b610080d1051e035449a8605103902a6330880710122a1400b807706020bb43298267065202c4054891f12f205440b940a98cc2202400b807705da0c0432983290162201c52e8a850972054401b831d0839025617d80898746021e01b841d224a0a8a02ec30f015a00b2025c15103be0c2c0934027923e245c21680cd0096017200bc02703aa07e400b81eb047a270c40389ef0152022403080868113009c00b81eb03aa07e411e80891385005e01381d503f20bb400b84cd011e025440389ef0152030c03080eb0419030e01381f9002e133404a8089901e286c0ea85a11736071a00bc02703aa005c0548089018605540308019002206f41a081c08187009c0ea85a105e2030c01381bd0112075400b85c115ca0702061c019167102260138065037a02a400c806105e2071c04481b103aa2ed40308ef5038d02a601380ae811306c40ea85a1176a203c4038a1b14ba0aa42308f58802309943298010804f005c013821f0032022448584cd047a23540b480a9134e1b34168859900c2030c81a81e30c2a19ec09081ba8153022400b80270032242c266823d11aa25f410080a90b8236944af815f1012203c4038a85198a29743048c4319be39846e385130a7502a60448027003203e44cd820105da25f4351882b0626310c16f8cde811302a403180888153009c00c8017099a08f405480ef04ea018446d8983088a056c08d89a082b716842f7822681df009c07784cd0032005c15985c1042d02a6013823d099a006400b815504ea236c054811b8b82070a054c2750b42366c0a14027804e018c485808984ea2442013cf4b12fa058c222802702360252013cf4b002e01940138089134e01340b180a91b4a194c4b7815b11aa099400840a9815225f2044c1631e9602244be416380ca3d2c0c081a512fa058c19c85130a22060c7024181810a06020c1c1a500ca07d40c0c65312dd058e30481a4807b201c52e860d1eb204dc4048a8502c605444b3803d0ce1058e30681091eb1019e4e1880714ba203c6628066813b08542d0860d19fa04dc4e1880714ba203c50d809c82b7110c19d415183be0a4c1514109826e1d8c15f40eb9f060a6c0c18208813b0b2c28a409597fa270c47840678b42183409340279e9624e200bc01703aa26f44078a1b03aa1684177857c802f005c1768027012a054403389930612247c47688d113863e0c4078807143627bc104809d044615f2033c151004e019c07588f903722442033c151002e009c03381550302005c013815100ce055425580950211054600b8027012a05440aa805702b6264c184891f11a2270c056880f100e043c50d89ef054615f4104809d0d85056e0a8815500ae005c0c0802702a205542558017012a32da0a8c017004e025418081511c620b8c59c890a82a30c040c78017004e02541768661101e286c0a88e0f13260c242be4151812a198440887cb100e29744048a85074600dc0ad892311aa41c40d68151097a38120adc661100e29744078cc50b4218340ad812681cb073475480e5160d009e013816300ae005c03082b282c7009c0b180611269058e013805702aa)))) (q (q (q (ReplayFast.packedGroup 6 0x183400b8003003204fc23d85c109a2016467481170ca60a047e7811506c2004421b801501fa1b241dc8cd90ab5005e00a80030032038c0e44011802e00d40018019002200540c5821f027e1b240a58117016a066402c8239058a2b0c0b39169202e03241bb80cf0196010c02881388087170c6af4035802200540c58003003204fc07d803502aa212c40f8cf31fbe03ec74b8198806b005400180190022007400a86c9006a005413586c901f600240018019002204fc03980f70331007611c80de802f005400180e3003100460018019002200540714011802a03f40c5813f0d92072430680168007000c0088383008d004600a80fd00060554083813f0086011c08b8445003a0184439823b0fba066402f81390022194c02584af0229012e08a811700fe0402023c00302aa005409f818b0956045c22285e508a9010e00a800302aa04fc07d80f90bde0af2012c0150d92119409f400580420452001c0150006045408b86c9020e009428985110009009600a81170006045412686c88007194c0014005888204fc20e822502a1000e00a86c9027e000c304816a8007005409f80bb040e002400186c90086041c10580b502a614b407d8597000a04042d781a905da0eac08b80a118f20c4c11083bf00f61bc439387e9004a1c743a28c371a5605740604043802a041c3648031022a04fc2f280fd022e110409f808508aa2d242608513007f14440164039802a04fc08a8117088203f430682ed02a617048c182330f4e20ac038867119b900de27a816c80630054017c6530391007600a8058800700540c586c9027e007408a84b90005007e1158116803b194c0214017822e2ef4115811c802b007400a8383002d007600b801d03f2071c00f801903ae13340e08829037a2de44048807155a1f9c52e8f4101ad007e00b8077003a06f43298272803b007c00c82ed005e240c01881a3015616ec01b89010cba20245338a8503be02dc00e870e806f194c05585bb1b362422018c047002d00be00f8019002e133406888291ff1007e00a852d002e0bb403b85650062012c00f891111b6260c47b86610b7620244088a67150a2a9c03e897502a21b7c17e81df0e5200cc01c8fc6803f005c03b801f120619844048a67150a02b200fc031009601f43308809100e2a1452e89ef003e00bc189809505f610740a88666805f19844048ab1119a072c48d401f8cc220244088aa7100e297400b8077002a14b41768201006e00bc08c804d0106043c00f81dd1195007e4038a5d0626007c02b803f0059020e0448954809b3a6c0b7402f950a0bb41be85c31a6a01342dd88bf11ce05440fa8729005e07dc85d404d809a0c4c10082ed0ce2337a026c1290a263c0c7f840378cc22044553880714ba202454288cd0462259c0a8808305fa1ca401b81f7021202f466e8135061500fe3308811154e144c01f404b8062022c02589111206237428485bb19f633f2025c04b006223dc5fe880901163d044c1404b811600c400b80770146194c3308809100e2a1452e8325012a013402582308147022c03e86611012201c5428a5d014633a4140870f0291028e3308809150a0c94051408b8062022c488890311ba2ff44048a67150a01f405440b7802a005c02088fa815b194c054c90105fe0772045c0150062005c03b808b130623dc5fe8809100e24fc54289ef008224a4329897502a204f420e8983062e00c447b8bfd0b76179411440a3926224bc84a80c68117022c018801700ee194c3308809101e201c5428cc514ba27bc04a82fb01460c4c20e815111ce16ec08782a30be60c0c1e987e0814719844038a5d13de0bec4078cc510122a14118896702a20c2c09883230c69025648d88df123216ec044408b8062005c03b8015008224c447085bb0ca624bc044c2fd03b901061288ac302ce33a47e783b90126405a018c0310082240c4608661100e27bc00b807710522162020c031002e010446d89830cc2201c4f7893f01a2098a020c031002e01dc329833f031e0bb402080890cc2201c4f7808b0b721b9a045c661100e29744048a85101e331455882eb0c12179464f812707a63b72044c01700ee00544148041011219844048a85101e331448d8917011602c48848293018d022e2dc852d088e17941818d8d0c1239843a940898cc2201c4f784151225010600b801500ee20a40c7852d05da0df432986611012201c4088a8514ba2a9c02080b102a2077c1498729005e07dc85d88c302e62332020d09501b100c6018801700ee0054020891111fe240c5bc880714ba203c6628809150a299c2dc818f05da194c6358901151e0bfc67d81268063005c03b8015008200c44b28b791012194c195407d802e194c03b404b907a0b843148331054500c600b8077002a0104414818f05da194c3308809101e201c5428ab1198a29744f7804b0162054401885b9122e05cc4ab40318e76076c2f28030809724b42dc804a80bb0bfc06340578be610a418183d7070d012e489892f05f60bac025404f8cbe0c3c4048807150a29744f7815105f61072026c65f021e201c02e8a5d13de095201fce49063d00e604180bf10b900de394865f10222a9c4038a5d03ee33f418f80bd02660c2a00ac015039e07e400b803703d608f45b780771012299c01c81551dd2194c0f24039802a073c0fc803703d6) (ReplayFast.packedGroup 6 0x1fc06e80f1056a0b6c403923904ad003600b801300da03e432e801f1012201c40885e9150a1ec457787cb001901b60aa801700d9020e16d838b1f5e020c319406d8002095c0098097052e0ac41529258801b12ac1838d9d039a039464884f7088a0414392820f079e0d72004c0090019000e0368002810f0714001401b8036000a005c00b000502160d9800281070a0c00140819ff6000a03fd003000501f6123800280ef277c001407583fe000a039c291000501c60ba800280df096c001406b8496000a031c2610005013e1298942806300c4474404b800609842cb84990321000600186550006017432b8063040e017c02781e5038e01ac221849100960004106865f03820b0440387f721c60a8c0b981bc80d70174031805f009e071c103806781d20a2a02fc1950005013e001805d092200040788809150a327c001800900c6017424880010cae0bb402780f110122a1402f404f840e239c4b6804f16be2ff2032c4910005018e001805d0cae02c4005806303820b042098809155a084a031c0030012002c02e865701620bb40788809150a327c02fcdc7098613042aa405d86f2000a00fc01f0cb901060208942807300e4167824305b9015e18c85ad0ced014647382451195013e1d288e6809b042c32e404b811e08bc1064047806209044a4894b128602e42434045840608b41064043833e254a020c24111cd00f64698243129500e60bb8952806b080c120808e8063238c47682a511cd00be1ef8160805308646044025800609242e58d4704223fea011c661003f20245428028803b00242aa4019a0da157a00bc6550005004e32b8002802325e44b5832100b900260f68003800600242bc8011027e041c0bf801d043e00640df8199002e01bc6a386c9056a004c07d8eeb2472206200ec011027e000c0a0401780220162009c0090022045c001817f020e04fc2e28ac10c0a016432981150882004c3d38af3150a20b40a8801680230024001801104ee23f4488801f0032375407080dd11fe240c5bc8809100e2a1452e8f1305420ba400e8509073606bc484401f802209dc488800311fa07e403a86531202240c635866110122a1412e80c6803b000c008827712220c4c47e81f900120a3c3028c390ca624040ef85b48023004400e85bb011e00940f28003016606f4330880715de0adc0328023003d0076008802503ca06f400e801f855a083200ec011003e0072011c009002602ba00fc011004a079400180b3037a19844038aef14ba203c3748cc51012299c15b820300ca00241748313015e1074009808f03b2065c00f806b054605642148d00803f000c0598065002200940de81e50cc2201c52e820305d20c4c1f687750dea2024533856500460a5436f83d70689004e1478185138234dc1b28012803b02040e3401180220a1400180b31409004600180b300ca194c00881fd1941004600180b300ca194c4a18085002100560538806802305544a981dd12890026001800902aa004409f81e7002a1df408a4015802a194c07c40158012018c00a8011027e000c0bf80d30bca3f34046881e8023002400881d5003a007a008c011003e000c00a80d30012018c0aa8285005e25bc2578c06803b00740314011800600540698010805f00240318ef7003f000c4a680150b42034c6a94015802a038c004401d9e6a203c50d81d505de0aba00ac00900c202bc0048061127200240318ef70012000c030892a8013002400a8115001207cc004813f000605fc07e86c9022e18340838151003e005e33c8313083900560178009800600d400481c71222269c4a989290b42187a004c003006a034c004852d002a005c018801d129a388c4a1803913860a6c0fa808500cd007601a800301a6005c00a80090a5a09a4142800301a618342d08f35042a007467e82c9101e13042618a1b09f215ea01cc00301a6253448a89430b42013c04e401d850a000c06985a11e6a0b244048a85003a17cc7e64035800600d40e38911134e3bdc4a94035800600c401a827103aa0adc13d403580060a7401882010cc200d4004852d000620244038aa1150a00e44a6896f12fa077c19a403990122a144038a5d101e286c55085a10072326c7e683db003a0b2c30c4039807a085201ac00305c6242c47e89010cbe0854404880f100e2a1450d8a5d03be0b2c2da4031800600c4138801080630094091401d8b420072012c0030166004200ec1250555002600481c9027e000c0f3817f0ca6029200bc00305a6011200ac00312161d6410a40118ca60192004c00305b2019418086530692000c16c8661100e2974008800305b219844038a5d001200540f88bbd0972359200ac00305b20cba008c9071c621eaa004c00305b219844048a85100e29744bc894507460bcc0434003802a000c00c8011002e00247ef8199021a08e2004c0170006006400a8009003a08e44148198803b002400a8117002e0044001801900b2194c02080250229002600a80170006006400e80090006006400b821f002a0164674816715863f3c80b834f077a188200bc00300320054071801501fa045c01881150882005c09c85a306d20a2200bc015006a00440018239033200c436480170032080401c4035802a1b2407e8003003204fc01a8139022e016467482810bca31ec6c74035802205a400a80fd0d92)) (q (ReplayFast.packedGroup 5 0x401185e500722f040b840238026017417680b1002b179432e804d10122a1464f84c309820072006c0011342421c01e814c800300340008011802e0a9a000c01701fe00040068011008a197c4048b5d0361004600b806b001a000402e801500c2071c0de850900260794008831f006a0ad46f684ec802b00340aa8067038d0046006805d00c2071c0de8509004606aa006c0170022007c0098015001a000411f8057095e1baa008c0150022000400b806b040e09fc1054015801a00042f2801300d2250c00a8919025608b411b40158bca003402e8061002600540348974802b005c00680130bca000400a80690a1225b401380410011009e0088023804e01fa00ac00d002625ec4b384af1e01003600a800d002e081a006c017002a003400981550a5a000407f80290046050c4a9812d00a6260c18b80f303b220242fa8229155a2a145b48234804700a400a8023000225ec4a281a11f7623a418d81d91012203c40388130982130c5428cc514ba1bb47d28d010c220fec2da824f060900a600a800d002614b400089430082239c33083031012203c5428cc51a9e131c3a9401582aa000400b80150052015c016c661100e29742d681468053005400981550002007c014802d008624a44c183170cba0c0c40384c1098608a44f782d4805b00b4011c65d08820134404880714ce2a1452e8aef05ce3d7c0ef8022805b00044a2891b045a0ae487b8807154229744f782cd040a3372014c01500260554000894312ea2464027822d13e243da00fc01701fd00560088063002e004c0aa800104fe012c03f82b50cba20244038aad14ba337c0144011803e17940098017005a00540088696802b005c00a402d802e017400a8061002e004c00f85e500d2025a00ac155001a004c00f85e50a5a000415880970cba0134404880f155a299c662878914363d7c00a802d0286254c0d281790be20be40be863e805b007c32e8809150a077c2f2804d14ce3d7c4038aef14ba1104173802385ea00b200ac01f02aa0ac432e8809155a00540a1825f0349005600f85e5009a19744048a671ebe005200fc01701f1004600084af03fa246433a896c801b00340098011003e17940bd8022803f0044009800d000203fc00f80570045004600b800d000203fc0088c95103e2a8401840118002055412b8013001a41742d691131f1a20244038a67150a011c02485010021011e000831f02ca013a018c66100ae1972006c01700ba000400680130276020c12b8031040e1974404880f100e2a146628a5d01fe013468191130222011c02a832d12d5015600080551b72250c15d8494801b0034000805d002e) (ReplayFast.packedGroup 4 0x1a000c017001205540038013047e12bc01480011941002600b8009000e082c0068001004a00b2000c007000216b401e400d800e004c11f80010012082c2cb805d00e6034402d8809100e2a143f38a5d193e1294257802301ea09f404c83730126145a004c01701f2001e00b8091000e055402e85e500c2000400480ed060612cc74881112172201c5778d9b11a625ec04f84450452492a004c05d00be001e00080130cba2024542801d193e001c2578008800f001c009865d10122a1464f8dc70502201c52e87e7155a003400a8b47028d005602e80130cba201c52e82ed002a021c4ba400d80ba00342528001004603d413e803b003200bc0c382d704390066836819b07e600642ae91b907ba10241d4880b078900660cd801880471294180807b20b900260288975001225b200ec0070cba20245428023003a201c52e8d9b028d0076000805d010200ec6e3828104f90036000805d00e601f40da4007801a0554013800100ba01846c380130256001a006c02b0bca00745e1800c805717940138001003a04bc32f8809100e2ab452e85690bca266c4d09087006e320200ec05d004e000417680651b0e197c4078a1b0db6197c4048aad0bca009c136804d1ed2044400e40278026009c014800100ba0184076802b0cbd00a602f805c804f))) (q (q (ReplayFast.packedGroup 3 0x5c00a8001003205fc004800f0102026c3648609067a045a007c00101f6003c36440098002001c00c817f01f61b243048013022a045c0048199040e07641c8819304b2321409b8287007d002600f8007002a000400486c90c12004c00c817f0022045407d808100fe007415a83df034e337c54884a5105a0edc10d8cf300763c7406e8138803b005400081fb00fd00560008007003a04542f280150042055200ec6530002001c07d81c90bde0554002c01300090066000806500b1005600080170391004600086c903160294140800d8002001c08a84b916ca069a004c00100b1001e09f8001800e004400b8001040e) (ReplayFast.packedGroup 2 0x400f805901f61b24001801f0002001c08b805900e61b243048013001a062c08a82ed01f6063c005813904163c7413c81930f9e2ab42618a5d0fe2049a005c01500e6002c038827d07960264049837300360672005c01500de002c2e58073010a01d40178079053201dc08983c30ae9000e10380028013)) (q (ReplayFast.packedGroup 1 0x1c00280170002001c00f80090d92182407d800302fe07a40db81a7152220b441583cd19e62a146e3828700661de40738bd70ade16bc22483428007) (ReplayFast.packedGroup 0 0x38001003e00140aa8001003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475905 : (runProg 6 (evenMask 217) (s2475905,get4 s2475905 0) p2475905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h44 h53 h56 h58 h59 h64 h107 h120 h122
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475905 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1322,(R u7 Z1974 7),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z433,Z3980,Z433,Z433⟩,Z1481,(R Z2270 u107 107),(R u57 Z3111 57)⟩,⟨⟨(R u6 Z635 6),Z4052,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1610 u64 64),Z2388,Z3380⟩,⟨⟨Z929,(R Z4130 u107 107),Z929,Z929⟩,Z1802,(R (R Z2619 u19 19) u59 59),Z3651⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3877,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1376,Z2016,(R (R Z2854 u117 117) u120 120)⟩,⟨⟨Z484,(R Z3996 u107 107),Z484,Z484⟩,Z1517,(R (R Z2327 u105 105) u125 125),Z3211⟩,⟨⟨(R u70 Z676 70),Z4070,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1629,Z2418,Z3439⟩,⟨⟨Z983,Z4152,Z983,Z983⟩,Z1835,(R u56 Z2652 56),Z3713⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3910,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1393,(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨(R Z552 u44 44),Z4016,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1557 u29 29),Z2346,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4090,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1710,Z2462,Z3563⟩,⟨(R u70 Z1099 70),Z1883,Z2675,Z3757⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3946,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1415,Z2181,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z579,(R Z4034 u29 29),Z579,Z579⟩,Z1578,Z2368,Z3320⟩,⟨⟨Z772,Z4110,Z772,Z772⟩,Z1744,Z2486,Z3606⟩,⟨Z1194,(R u70 Z1940 70),Z2753,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1346 u19 19) u25 25) u59 59),(R u71 Z1988 71),(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨Z448,Z3984,Z448,Z448⟩,Z1500,Z2276,Z3158⟩,⟨⟨(R u6 Z647 6),Z4056,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1614,Z2394,Z3386⟩,⟨⟨(R Z945 u81 81),Z4134,(R Z945 u81 81),(R Z945 u81 81)⟩,(R Z1820 u44 44),Z2639,Z3656⟩⟩,⟨⟨⟨Z188,Z3881,Z188,Z188⟩,Z1380,(R u56 Z2023 56),(R u56 Z2860 56)⟩,⟨⟨Z501,Z4000,Z501,Z501⟩,Z1522,Z2331,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z686,Z4076,Z686,Z686⟩,Z1636,(R Z2433 u107 107),Z3470⟩,⟨⟨Z987,Z4165,Z987,Z987⟩,Z1842,Z2656,Z3719⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3918,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1403,Z2122,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z557,Z4020,Z557,Z557⟩,Z1563,Z2354,Z3296⟩,⟨⟨(R u71 Z730 71),Z4094,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1720,Z2469,Z3569⟩,⟨(R u71 Z1142 71),Z1905,Z2682,Z3761⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3954,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1420,(R (R Z2194 u44 44) u59 59),(R u122 Z3090 122)⟩,⟨⟨Z610,(R Z4038 u107 107),Z610,Z610⟩,Z1585,Z2376,Z3335⟩,⟨⟨Z784,Z4114,Z784,Z784⟩,Z1754,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3613⟩,⟨(R Z1214 u120 120),(R u70 Z1947 70),(R u53 Z2758 53),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3863,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1354,(R u71 Z1997 71),(R u56 Z2814 56)⟩,⟨⟨Z460,(R Z3988 u29 29),Z460,Z460⟩,Z1508,Z2299,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4062,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1620,Z2399,Z3415⟩,⟨⟨(R (R Z973 u18 18) u19 19),Z4140,(R (R Z973 u18 18) u19 19),(R (R Z973 u18 18) u19 19)⟩,(R Z1825 u44 44),(R (R Z2644 u113 113) u123 123),Z3670⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3885,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1385,Z2038,(R u56 Z2871 56)⟩,⟨⟨(R Z524 u107 107),Z4004,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1532,Z2336,Z3245⟩,⟨⟨(R u7 Z700 7),(R (R Z4080 u29 29) u107 107),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u65 Z1670 65),Z2444,Z3509⟩,⟨Z998,Z1849,(R u56 Z2660 56),Z3733⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3926,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1407,(R (R Z2140 u44 44) u58 58),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z563,Z4024,Z563,Z563⟩,Z1567,Z2359,Z3303⟩,⟨⟨Z746,Z4100,Z746,Z746⟩,Z1725,Z2476,Z3575⟩,⟨(R u71 Z1155 71),(R u6 Z1918 6),Z2689,Z3776⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3962,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1427,Z2262,(R u122 Z3094 122)⟩,⟨⟨Z618,Z4042,Z618,Z618⟩,Z1589,Z2380,Z3351⟩,⟨⟨Z790,Z4120,Z790,Z790⟩,Z1773,(R u122 Z2578 122),Z3620⟩,⟨(R (R Z1290 u18 18) u25 25),Z1952,(R u56 Z2765 56),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2003 71),Z2823⟩,⟨⟨Z472,Z3992,Z472,Z472⟩,Z1512,Z2317,(R u122 Z3197 122)⟩,⟨⟨(R u70 Z668 70),Z4066,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1624,Z2410,Z3432⟩,⟨⟨Z978,Z4146,Z978,Z978⟩,Z1829,(R u56 Z2648 56),Z3707⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3902,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1389,(R Z2060 u120 120),(R u56 Z2882 56)⟩,⟨⟨Z528,Z4012,Z528,Z528⟩,Z1541,Z2341,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z714 71),(R Z4084 u29 29),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1693,(R (R Z2458 u44 44) u64 64),Z3545⟩,⟨Z1002,(R u53 Z1866 53),(R u56 Z2664 56),Z3746⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3938,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1411,(R u122 Z2159 122),(R u122 Z2998 122)⟩,⟨⟨Z575,Z4030,Z575,Z575⟩,Z1572,Z2363,(R Z3312 u120 120)⟩,⟨⟨Z760,Z4104,Z760,Z760⟩,Z1733,Z2482,Z3598⟩,⟨(R u56 Z1181 56),(R u6 Z1924 6),(R Z2696 u120 120),Z3783⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3974,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1477 u89 89) u125 125),Z2266,Z3098⟩,⟨⟨(R Z627 u69 69),Z4048,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1598,Z2384,Z3373⟩,⟨⟨Z886,(R Z4124 u107 107),Z886,Z886⟩,(R Z1794 u107 107),Z2594,Z3641⟩,⟨(R (R Z1295 u18 18) u58 58),(R u7 Z1967 7),Z2797,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1328,(R u7 Z1976 7),(R Z2805 u120 120)⟩,⟨⟨Z437,Z3981,Z437,Z437⟩,Z1493,(R Z2272 u107 107),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u6 Z638 6),(R Z4053 u107 107),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1611 u64 64),Z2389,Z3382⟩,⟨⟨Z931,(R Z4131 u107 107),Z931,Z931⟩,Z1803,(R (R (R Z2620 u19 19) u49 49) u59 59),Z3652⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3878,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1377,(R u56 Z2017 56),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z493,Z3997,Z493,Z493⟩,Z1518,(R (R Z2328 u105 105) u125 125),Z3227⟩,⟨⟨(R u70 Z677 70),Z4071,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1633,Z2422,Z3443⟩,⟨⟨Z984,Z4155,Z984,Z984⟩,Z1837,(R u56 Z2653 56),Z3715⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3912 u29 29),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1394,(R u57 Z2070 57),(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R Z553 u44 44),Z4017,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1558 u23 23) u29 29),Z2348,Z3291⟩,⟨⟨(R u71 Z726 71),Z4091,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1715 u2 2) u33 33),Z2464,Z3564⟩,⟨(R u70 Z1100 70),Z1889,Z2676,Z3758⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3948,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1417,Z2188,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z580,Z4035,Z580,Z580⟩,Z1579,Z2369,Z3328⟩,⟨⟨Z775,Z4111,Z775,Z775⟩,Z1745,Z2487,Z3608⟩,⟨Z1200,(R u70 Z1941 70),(R u56 (R u53 Z2754 53) 56),Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3860,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R (R Z1347 u19 19) u59 59),(R u71 Z1991 71),(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨Z450,Z3985,Z450,Z450⟩,(R (R Z1502 u22 22) u29 29),Z2278,Z3168⟩,⟨⟨(R u6 Z648 6),Z4057,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1615,Z2395,Z3388⟩,⟨⟨(R Z947 u81 81),Z4137,(R Z947 u81 81),(R Z947 u81 81)⟩,(R Z1821 u44 44),(R (R Z2641 u113 113) u123 123),Z3658⟩⟩,⟨⟨⟨Z189,Z3882,Z189,Z189⟩,Z1381,(R u56 Z2025 56),(R u56 Z2862 56)⟩,⟨⟨Z503,Z4001,Z503,Z503⟩,Z1523,Z2332,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u7 Z691 7),(R Z4077 u29 29),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1637,(R Z2434 u107 107),Z3472⟩,⟨⟨Z992,Z4166,Z992,Z992⟩,Z1846,Z2657,Z3721⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3920 u107 107),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1404,Z2126,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z558,Z4021,Z558,Z558⟩,Z1564,Z2356,Z3297⟩,⟨⟨(R u71 Z732 71),Z4095,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1721,Z2470,Z3570⟩,⟨(R u71 Z1144 71),(R u6 Z1912 6),Z2683,Z3762⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3956,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1421,(R (R Z2195 u44 44) u59 59),(R u122 Z3091 122)⟩,⟨⟨Z612,Z4039,Z612,Z612⟩,Z1586,Z2377,Z3337⟩,⟨⟨Z786,Z4115,Z786,Z786⟩,Z1763,(R (R Z2564 u18 18) u49 49),Z3614⟩,⟨(R Z1215 u120 120),(R u70 Z1949 70),(R u53 Z2759 53),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3864,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1365,(R u71 Z1999 71),(R u53 Z2817 53)⟩,⟨⟨Z463,Z3989,Z463,Z463⟩,Z1509,Z2304,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u70 Z661 70),(R Z4063 u29 29),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1621,Z2401,Z3417⟩,⟨⟨(R (R Z975 u18 18) u19 19),Z4141,(R (R Z975 u18 18) u19 19),(R (R Z975 u18 18) u19 19)⟩,Z1826,(R Z2645 u123 123),Z3689⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3886,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1386,Z2039,(R u56 Z2875 56)⟩,⟨⟨(R Z525 u107 107),Z4009,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1533,Z2337,Z3246⟩,⟨⟨(R u7 Z703 7),(R Z4081 u29 29),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u65 Z1673 65),Z2450,Z3510⟩,⟨Z999,Z1850,Z2661,Z3735⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3928,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1408,(R (R Z2141 u44 44) u58 58),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z564,Z4025,Z564,Z564⟩,Z1569,Z2360,Z3306⟩,⟨⟨Z749,Z4101,Z749,Z749⟩,Z1727,Z2477,Z3577⟩,⟨(R u71 Z1156 71),(R u6 Z1920 6),Z2693,Z3778⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3964,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1457,Z2263,Z3095⟩,⟨⟨Z619,Z4045,Z619,Z619⟩,Z1590,Z2381,Z3352⟩,⟨⟨Z791,Z4121,Z791,Z791⟩,Z1775,(R u122 Z2581 122),Z3632⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z1958,(R u56 Z2767 56),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1373 u123 123),(R u71 Z2004 71),Z2849⟩,⟨⟨Z474,Z3993,Z474,Z474⟩,Z1513,(R (R Z2323 u105 105) u125 125),Z3200⟩,⟨⟨(R u70 Z670 70),(R Z4067 u107 107),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1626,Z2411,Z3433⟩,⟨⟨Z979,Z4147,Z979,Z979⟩,Z1830,Z2649,Z3708⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3904,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1390,(R Z2061 u120 120),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z529,Z4013,Z529,Z529⟩,Z1544,Z2342,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z717 71),(R Z4087 u29 29),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1704,(R Z2459 u64 64),Z3546⟩,⟨Z1003,(R (R Z1874 u5 5) u33 33),(R u56 Z2665 56),Z3749⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3941,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1412,(R u122 Z2160 122),Z3052⟩,⟨⟨Z576,Z4031,Z576,Z576⟩,Z1573,Z2365,(R Z3315 u120 120)⟩,⟨⟨Z761,Z4105,Z761,Z761⟩,Z1741,Z2483,Z3599⟩,⟨(R (R Z1184 u22 22) u23 23),(R u6 Z1925 6),(R Z2698 u120 120),Z3784⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3976,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1478 u85 85) u125 125),Z2267,(R Z3103 u123 123)⟩,⟨⟨(R Z628 u69 69),(R Z4049 u29 29),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1599,Z2385,Z3375⟩,⟨⟨(R Z892 u81 81),(R Z4125 u107 107),(R Z892 u81 81),(R Z892 u81 81)⟩,(R Z1798 u107 107),(R (R Z2615 u49 49) u59 59),Z3642⟩,⟨(R u122 Z1308 122),(R u7 Z1968 7),(R (R Z2800 u117 117) u120 120),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1344 u19 19) u25 25) u59 59),(R u7 Z1977 7),Z2806⟩,⟨⟨Z440,Z3982,Z440,Z440⟩,Z1494,(R Z2273 u107 107),(R u57 Z3117 57)⟩,⟨⟨(R u6 Z641 6),Z4054,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1612 u64 64),Z2390,Z3384⟩,⟨⟨Z933,Z4132,Z933,Z933⟩,Z1805,Z2627,Z3653⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3879,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1378,(R u56 Z2019 56),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z3998,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1519,Z2329,Z3231⟩,⟨⟨(R u70 Z679 70),Z4074,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1634,Z2424,Z3446⟩,⟨⟨Z985,Z4156,Z985,Z985⟩,Z1839,(R u56 Z2654 56),Z3716⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3914,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1395,(R u57 Z2076 57),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z554,(R Z4018 u29 29),Z554,Z554⟩,Z1561,Z2351,Z3293⟩,⟨⟨(R u71 Z727 71),(R Z4092 u107 107),(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1716 u2 2) u33 33),Z2467,Z3566⟩,⟨(R u70 Z1103 70),(R (R Z1901 u69 69) u117 117),Z2677,Z3759⟩⟩,⟨⟨⟨Z315,Z3950,Z315,Z315⟩,Z1418,(R (R Z2191 u44 44) u59 59),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z4036,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1581,Z2371,Z3331⟩,⟨⟨Z777,Z4112,Z777,Z777⟩,Z1746,Z2541,Z3610⟩,⟨(R Z1212 u120 120),(R u70 Z1944 70),(R u56 (R u53 Z2755 53) 56),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3861,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R (R Z1348 u19 19) u25 25) u59 59),(R u71 Z1993 71),(R u56 Z2811 56)⟩,⟨⟨Z451,Z3986,Z451,Z451⟩,(R (R Z1505 u22 22) u29 29),Z2281,Z3178⟩,⟨⟨(R u6 Z650 6),Z4060,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1616,Z2396,Z3390⟩,⟨⟨(R Z950 u81 81),Z4138,(R Z950 u81 81),(R Z950 u81 81)⟩,(R Z1823 u44 44),(R (R Z2642 u113 113) u123 123),Z3661⟩⟩,⟨⟨⟨Z190,Z3883,Z190,Z190⟩,Z1382,(R u56 Z2028 56),(R u56 Z2863 56)⟩,⟨⟨Z506,Z4002,Z506,Z506⟩,Z1529,Z2334,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z694 7),(R Z4078 u29 29),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1638,Z2435,Z3475⟩,⟨⟨Z995,Z4167,Z995,Z995⟩,Z1847,(R u56 Z2658 56),Z3722⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3922,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1405,Z2135,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z559,(R Z4022 u107 107),Z559,Z559⟩,Z1565,Z2357,Z3300⟩,⟨⟨Z735,Z4096,Z735,Z735⟩,Z1722,Z2471,Z3572⟩,⟨(R u71 Z1146 71),(R u6 Z1914 6),Z2687,Z3763⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3958,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1423,Z2260,(R u122 Z3092 122)⟩,⟨⟨Z613,Z4040,Z613,Z613⟩,Z1587,Z2378,Z3339⟩,⟨⟨Z787,Z4116,Z787,Z787⟩,(R (R Z1768 u3 3) u33 33),(R (R (R Z2565 u18 18) u49 49) u58 58),Z3616⟩,⟨Z1269,(R u70 Z1950 70),(R u53 Z2761 53),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2000 71),(R u53 Z2818 53)⟩,⟨⟨Z468,Z3990,Z468,Z468⟩,Z1510,Z2306,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4064,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1622,Z2404,Z3425⟩,⟨⟨(R Z976 u19 19),Z4144,(R Z976 u19 19),(R Z976 u19 19)⟩,Z1827,(R (R Z2646 u113 113) u123 123),Z3690⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3898,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1387,Z2042,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z526 u107 107),Z4010,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1534,Z2339,Z3247⟩,⟨⟨(R u7 Z704 7),(R Z4082 u29 29),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u65 Z1679 65),(R (R Z2456 u44 44) u64 64),Z3512⟩,⟨Z1000,Z1851,Z2662,Z3737⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3934,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1409,(R (R Z2143 u44 44) u58 58),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z567,Z4026,Z567,Z567⟩,Z1570,Z2361,Z3309⟩,⟨⟨Z755,Z4102,Z755,Z755⟩,Z1730,Z2480,Z3578⟩,⟨(R Z1158 u85 85),(R u6 Z1921 6),(R Z2694 u120 120),Z3780⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3966,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1475 u85 85) u89 89),Z2264,Z3096⟩,⟨⟨Z622,Z4046,Z622,Z622⟩,Z1593,Z2382,Z3353⟩,⟨⟨Z882,Z4122,Z882,Z882⟩,Z1778,Z2583,Z3635⟩,⟨(R (R Z1292 u25 25) u58 58),(R u7 Z1962 7),Z2770,Z3829⟩⟩⟩,⟨⟨⟨⟨Z141,Z3875,Z141,Z141⟩,(R (R Z1374 u89 89) u123 123),Z2005,Z2850⟩,⟨⟨Z480,Z3994,Z480,Z480⟩,Z1514,(R Z2324 u105 105),(R u122 Z3203 122)⟩,⟨⟨(R u70 Z673 70),Z4068,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1627,Z2412,Z3434⟩,⟨⟨Z981,Z4150,Z981,Z981⟩,Z1831,Z2650,Z3710⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3906,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1391,(R Z2062 u120 120),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z550 u44 44),Z4014,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1553,Z2343,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z720 71),(R Z4088 u29 29),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1705,(R (R Z2460 u44 44) u64 64),Z3550⟩,⟨(R u70 Z1095 70),Z1879,(R u56 Z2666 56),Z3750⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3942,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1413,Z2161,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z577,Z4032,Z577,Z577⟩,Z1575,Z2366,(R Z3316 u120 120)⟩,⟨⟨Z763,Z4106,Z763,Z763⟩,Z1742,Z2484,Z3602⟩,⟨Z1190,(R u70 Z1935 70),(R Z2699 u120 120),Z3786⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3978,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R (R Z1479 u85 85) u89 89) u125 125),Z2268,(R u57 Z3106 57)⟩,⟨⟨(R Z630 u69 69),Z4050,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1601,Z2386,Z3376⟩,⟨⟨(R Z895 u81 81),(R Z4126 u107 107),(R Z895 u81 81),(R Z895 u81 81)⟩,Z1799,(R (R (R Z2616 u19 19) u49 49) u59 59),Z3644⟩,⟨(R u122 Z1315 122),(R u7 Z1971 7),(R (R Z2801 u117 117) u120 120),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1345 u25 25) u59 59),(R u7 Z1978 7),(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3983,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1497,(R Z2274 u107 107),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u6 Z644 6),Z4055,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1613 u64 64),Z2392,Z3385⟩,⟨⟨Z942,Z4133,Z942,Z942⟩,Z1806,Z2630,Z3654⟩⟩,⟨⟨⟨Z187,Z3880,Z187,Z187⟩,Z1379,Z2022,(R Z2857 u120 120)⟩,⟨⟨(R (R Z496 u3 3) u9 9),Z3999,(R (R Z496 u3 3) u9 9),(R (R Z496 u3 3) u9 9)⟩,Z1520,Z2330,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z682,Z4075,Z682,Z682⟩,Z1635,(R Z2430 u107 107),Z3469⟩,⟨⟨Z986,Z4157,Z986,Z986⟩,Z1841,Z2655,Z3718⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3916,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1402,Z2117,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z556,Z4019,Z556,Z556⟩,Z1562,Z2353,Z3294⟩,⟨⟨(R u71 Z729 71),Z4093,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1718 u2 2) u33 33),Z2468,Z3568⟩,⟨(R Z1105 u85 85),(R (R Z1904 u69 69) u117 117),Z2681,Z3760⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3952 u29 29),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1419,(R (R Z2193 u44 44) u59 59),(R u122 Z3089 122)⟩,⟨⟨Z609,Z4037,Z609,Z609⟩,Z1584,Z2372,Z3333⟩,⟨⟨Z781,(R Z4113 u107 107),Z781,Z781⟩,Z1751,(R (R Z2562 u49 49) u58 58),Z3611⟩,⟨(R Z1213 u120 120),(R u70 Z1946 70),(R u56 (R u53 Z2756 53) 56),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3862,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1353,(R u71 Z1994 71),(R u56 Z2812 56)⟩,⟨⟨Z459,(R Z3987 u29 29),Z459,Z459⟩,(R (R Z1506 u22 22) u29 29),Z2297,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u6 Z651 6),Z4061,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1619,Z2398,Z3413⟩,⟨⟨Z951,Z4139,Z951,Z951⟩,(R Z1824 u44 44),(R Z2643 u113 113),Z3663⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3884,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1384,Z2033,(R u56 Z2869 56)⟩,⟨⟨(R Z522 u107 107),Z4003,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1530,Z2335,(R Z3237 u59 59)⟩,⟨⟨(R u7 Z695 7),(R Z4079 u29 29),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1639,Z2437,Z3508⟩,⟨Z996,Z1848,(R u56 Z2659 56),Z3724⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3924,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1406,(R (R Z2138 u44 44) u58 58),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z560,Z4023,Z560,Z560⟩,Z1566,Z2358,Z3302⟩,⟨⟨Z739,Z4099,Z739,Z739⟩,Z1724,Z2473,Z3574⟩,⟨(R u71 Z1153 71),(R u6 Z1915 6),Z2688,Z3775⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3960 u107 107),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1425,Z2261,(R u122 Z3093 122)⟩,⟨⟨Z616,Z4041,Z616,Z616⟩,Z1588,Z2379,Z3341⟩,⟨⟨Z789,Z4117,Z789,Z789⟩,(R (R Z1769 u3 3) u33 33),(R (R (R Z2566 u18 18) u49 49) u58 58),Z3619⟩,⟨Z1281,(R u70 Z1951 70),(R u56 Z2764 56),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2002 71),(R u53 Z2820 53)⟩,⟨⟨Z469,Z3991,Z469,Z469⟩,Z1511,Z2311,(R u122 Z3196 122)⟩,⟨⟨(R u70 Z667 70),Z4065,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1623,Z2406,Z3427⟩,⟨⟨(R Z977 u18 18),Z4145,(R Z977 u18 18),(R Z977 u18 18)⟩,Z1828,Z2647,Z3696⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3901,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1388,Z2048,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z527,Z4011,Z527,Z527⟩,Z1540,Z2340,Z3257⟩,⟨⟨(R u7 Z706 7),(R Z4083 u29 29),(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1687 u105 105) u113 113),(R Z2457 u44 44),Z3515⟩,⟨Z1001,Z1852,Z2663,Z3743⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3936,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1410,(R u122 Z2155 122),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z574,Z4029,Z574,Z574⟩,Z1571,Z2362,(R Z3311 u120 120)⟩,⟨⟨Z758,(R Z4103 u107 107),Z758,Z758⟩,Z1731,Z2481,Z3579⟩,⟨Z1163,(R u6 Z1923 6),(R Z2695 u120 120),Z3782⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3968,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R (R Z1476 u85 85) u89 89) u125 125),Z2265,Z3097⟩,⟨⟨Z625,Z4047,Z625,Z625⟩,Z1595,Z2383,Z3372⟩,⟨⟨Z884,(R Z4123 u107 107),Z884,Z884⟩,Z1784,(R Z2590 u113 113),Z3637⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),(R u7 Z1965 7),Z2796,Z3830⟩⟩⟩,⟨⟨⟨⟨Z161,Z3876,Z161,Z161⟩,Z1375,Z2011,(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z481,(R Z3995 u107 107),Z481,Z481⟩,Z1516,(R (R Z2325 u105 105) u125 125),(R Z3208 u125 125)⟩,⟨⟨(R u70 Z674 70),Z4069,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1628,Z2416,Z3437⟩,⟨⟨Z982,Z4151,Z982,Z982⟩,Z1832,Z2651,Z3712⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3908,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1392,(R Z2063 u120 120),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z551 u44 44),Z4015,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1555 u23 23) u29 29),Z2345,(R Z3261 u125 125)⟩,⟨⟨(R u71 Z721 71),(R Z4089 u29 29),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1707,(R (R Z2461 u44 44) u64 64),Z3551⟩,⟨(R u70 Z1097 70),Z1880,Z2667,Z3756⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3944,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1414,(R Z2165 u105 105),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z578,Z4033,Z578,Z578⟩,Z1576,Z2367,Z3318⟩,⟨⟨Z771,Z4107,Z771,Z771⟩,Z1743,Z2485,Z3603⟩,⟨Z1191,(R u70 Z1938 70),(R u53 (R Z2721 u49 49) 53),Z3787⟩⟩,⟨⟨⟨Z421,Z3979,Z421,Z421⟩,(R (R (R Z1480 u85 85) u89 89) u125 125),Z2269,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z633,Z4051,Z633,Z633⟩,(R Z1609 u64 64),Z2387,Z3378⟩,⟨⟨(R Z896 u81 81),(R Z4129 u107 107),(R Z896 u81 81),(R Z896 u81 81)⟩,Z1800,(R (R (R Z2618 u19 19) u49 49) u59 59),Z3645⟩,⟨(R Z1316 u89 89),(R u7 Z1973 7),(R (R Z2802 u117 117) u120 120),Z3839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475905 ok2475905)
