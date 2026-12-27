import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2195263 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640197) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289417) (lf 127008023044291) (lf 130307766132901)) (node (node (lf 1187977) (lf 14630469649) (lf 1187977) (lf 1187977)) (lf 12550824099) (lf 8781650092566125297862) (lf 131407546245347)) (node (node (lf 119307280507029) (lf 109963377180726) (lf 119307280507029) (lf 119307280507029)) (lf 101716973658265) (lf 999917878962077846) (lf 7584210993)) (node (node (lf 11476983971) (lf 15704342624) (lf 11476983971) (lf 11476983971)) (lf 9371806279240076607646) (lf 139103053766869) (lf 16980476124))) (node (node (node (lf 1351813) (lf 10201653272) (lf 1351813) (lf 1351813)) (lf 837765199746654370) (lf 128107132035269) (lf 131407277777095)) (node (node (lf 29138736029715) (lf 17046683665) (lf 29138736029715) (lf 29138736029715)) (lf 101716973625493) (lf 14698586323) (lf 68727060930667)) (node (node (lf 1269787) (lf 12483035194) (lf 1269787) (lf 1269787)) (lf 105015911276699) (lf 66526426865737) (lf 679987)) (node (node (lf 99517413499043) (lf 15704391786) (lf 99517413499043) (lf 99517413499043)) (lf 13624713411) (lf 69825364451415) (lf 8523849825))) (node (node (node (lf 368657) (lf 786439) (lf 368657) (lf 368657)) (lf 1433647) (lf 129207314800843) (lf 66528037642343)) (node (node (lf 6641530511650192507012) (lf 138548666662936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105015642841239) (lf 119311307530437) (lf 139104127590573)) (node (node (lf 14832345243) (lf 136352864600136) (lf 14832345243) (lf 14832345243)) (lf 103916399665309) (lf 136903761928345) (lf 8523817079)) (node (lf 56628540153895) (lf 112713432342723) (lf 6510338141) (lf 3326221))) (node (node (node (lf 9961593105864873607174) (lf 10200743953) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702701) (lf 15906611405) (lf 136904835916005)) (node (node (lf 118208171548823) (lf 139649252048936) (lf 118208171548823) (lf 118208171548823)) (lf 66524279119913) (lf 3468384250458863616022) (lf 69826438324303)) (node (node (lf 14966579355) (lf 126458199326806) (lf 14966579355) (lf 14966579355)) (lf 12819325111) (lf 999920078253867162) (lf 136904768684216)) (node (lf 8486322024707362447494) (lf 47833655337027) (lf 15772442819) (lf 1187973)))) (node (node (node (node (lf 1204359) (lf 15704342533) (lf 1204359) (lf 1204359)) (lf 8560118005452542083208) (lf 8486466154191170060422) (lf 1062977070778040484)) (node (node (lf 3025491222364862709779) (lf 15301640209) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 64324987297813) (lf 114912858317001) (lf 130307900137643)) (node (node (lf 88520954912905) (lf 12214599734) (lf 88520954912905) (lf 88520954912905)) (lf 16711622825) (lf 48934106603593) (lf 1007733)) (node (node (lf 15235113123) (lf 17046683744) (lf 15235113123) (lf 15235113123)) (lf 12819308721) (lf 139103053717709) (lf 139104060407996))) (node (node (node (lf 319495) (lf 12080701492) (lf 319495) (lf 319495)) (lf 3288703013) (lf 7969930299079227113608) (lf 127008828350631)) (node (node (lf 46731190542357) (lf 100065759117336) (lf 46731190542357) (lf 46731190542357)) (lf 828761849185206420) (lf 14430134467) (lf 59930565189709)) (node (node (lf 120409073885339) (lf 12483166266) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844221082) (lf 53332287234073) (lf 1728691)) (node (node (lf 125905692598437) (lf 16643981424) (lf 125905692598437) (lf 125905692598437)) (lf 14161600707) (lf 122610245099727) (lf 8389599345))) (node (node (node (lf 1417361) (lf 15435874311) (lf 1417361) (lf 1417361)) (lf 16040468655) (lf 1053962173398221003) (lf 66527500754985)) (node (node (lf 1237015) (lf 102265856147496) (lf 1237015) (lf 1237015)) (lf 855785096552530070) (lf 121510599237829) (lf 1135037413930401964)) (node (node (lf 12684861589) (lf 119860995244116) (lf 12684861589) (lf 12684861589)) (lf 12685058221) (lf 1117012018828214424) (lf 8523800679)) (node (lf 96218610196643) (lf 125907840311491) (lf 6913040483) (lf 3178801))) (node (node (node (lf 1302663) (lf 12080021521) (lf 1302663) (lf 1302663)) (lf 1466419) (lf 6375989319) (lf 136904835915945)) (node (node (lf 6715326495144419672198) (lf 116560312827956) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974313) (lf 4353854987594686316566) (lf 131407411994831)) (node (node (lf 8191210140627843104918) (lf 138552827412566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819292335) (lf 1810525) (lf 8389615723)) (node (lf 3837138962656239321096) (lf 56630687899719) (lf 59930162274341) (lf 12080685108)))) (node (node (node (node (lf 1597587) (lf 16643981317) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 40136939708425) (lf 1892455)) (node (node (lf 14161191059) (lf 15704342545) (lf 14161191059) (lf 14161191059)) (lf 4279896855820162596884) (lf 6107603027) (lf 129207851638955)) (node (node (lf 119307280490633) (lf 12214730806) (lf 119307280490633) (lf 119307280490633)) (lf 4501284810151336230954) (lf 66526963769431) (lf 974947)) (node (node (lf 55528088969251) (lf 136354743648356) (lf 55528088969251) (lf 55528088969251)) (lf 855787295642878112) (lf 1135028616763703452) (lf 140203773386943))) (node (node (node (lf 1368199) (lf 13422362631) (lf 1368199) (lf 1368199)) (lf 15906218155) (lf 8560262142083443753096) (lf 1044962122311188646)) (node (node (lf 117108257235091) (lf 117657945423896) (lf 117108257235091) (lf 117108257235091)) (lf 31339772698647) (lf 8043744303020015894674) (lf 62129722662989)) (node (node (lf 120409073868947) (lf 116561655005256) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 136903762043093) (lf 8121131093)) (node (node (lf 8412490009117514285188) (lf 139654620758136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8338874188302428700867) (lf 140202699612319) (lf 3162371))) (node (node (node (lf 1679493) (lf 917511) (lf 1679493) (lf 1679493)) (lf 12819226791) (lf 13758980293) (lf 62129454227497)) (node (node (lf 47832447000599) (lf 119858042454056) (lf 47832447000599) (lf 47832447000599)) (lf 1515577) (lf 990910679573217476) (lf 62129856929895)) (node (node (lf 1302559) (lf 128657088397396) (lf 1302559) (lf 1302559)) (lf 16980091037) (lf 122610379350227) (lf 7986798647)) (node (lf 127005338443943) (lf 125908377215173) (lf 7181459491) (lf 3342673))) (node (node (node (lf 1695903) (lf 12482723857) (lf 1695903) (lf 1695903)) (lf 3959873587) (lf 14966989007) (lf 128108474212521)) (node (node (lf 7896026205551422750854) (lf 125356405981236) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416639129) (lf 122610110881991) (lf 140203773452495)) (node (node (lf 10805829785) (lf 126458467762266) (lf 10805829785) (lf 10805829785)) (lf 17114325151) (lf 53332555816989) (lf 8523833435)) (node (lf 97318121824421) (lf 113812943986883) (lf 4280113054993776934948) (lf 14227767301)))) (node (node (node (node (lf 172037) (lf 17046741118) (lf 172037) (lf 172037)) (lf 129205167038635) (lf 3837319128084159954952) (lf 4353900032388126785574)) (node (node (lf 12013756563) (lf 16643981329) (lf 12013756563) (lf 12013756563)) (lf 103915996995733) (lf 5839151171) (lf 1062978719843958954)) (node (node (lf 7969714099905612644488) (lf 109963645616186) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399648939) (lf 66526426882073) (lf 1007699)) (node (node (lf 55528894308389) (lf 15435956326) (lf 55528894308389) (lf 55528894308389)) (lf 104465954111648) (lf 53332690034775) (lf 140203706269886))) (node (node (node (lf 6198790635083801870468) (lf 14362001415) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992677) (lf 129206375243971) (lf 62129454243941)) (node (node (lf 99516339658901) (lf 126454038577176) (lf 99516339658901) (lf 99516339658901)) (lf 101717107957927) (lf 4280059004650550607892) (lf 130307900350637)) (node (node (lf 1286173) (lf 125357748158536) (lf 1286173) (lf 1286173)) (lf 12685107373) (lf 136903762043033) (lf 8389566517)) (node (lf 1368103) (lf 55531042021443) (lf 1004422578034032798) (lf 3227907))) (node (node (node (lf 918828892453732484) (lf 16912449543) (lf 918828892453732484) (lf 918828892453732484)) (lf 1450033) (lf 14832771277) (lf 66528037642313)) (node (node (lf 87421443301523) (lf 128654135607336) (lf 87421443301523) (lf 87421443301523)) (lf 31339772715033) (lf 990910679573102740) (lf 62129856897071)) (node (node (lf 12819112095) (lf 139652204838996) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 121510733439131) (lf 136904835801273)) (node (lf 127005875298467) (lf 8412670170696942895236) (lf 15369789603) (lf 1089543))) (node (node (node (lf 139273) (lf 14227767313) (lf 139273) (lf 139273)) (lf 12148170899) (lf 16040714443) (lf 1049465172316979368)) (node (node (lf 3246879176145877778440) (lf 136351522422836) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 136901614297241) (lf 122609976533143) (lf 1076488969238724782)) (node (node (lf 11208532131) (lf 138553095848026) (lf 11208532131) (lf 11208532131)) (lf 140200551866543) (lf 68725987057749) (lf 8255135803)) (node (lf 128104984289447) (lf 127007486189767) (lf 128108474425509) (lf 14630469637))))) (node (node (node (node (node (lf 1204357) (lf 15301910628) (lf 1204357) (lf 1204357)) (lf 6789194545579406164104) (lf 127008023109831) (lf 128108474179749)) (node (node (lf 1319057) (lf 14630920282) (lf 1319057) (lf 1319057)) (lf 12550824083) (lf 53331750412361) (lf 131407546245323)) (node (node (lf 119307817394327) (lf 116560447045686) (lf 119307817394327) (lf 119307817394327)) (lf 136901614280873) (lf 999917328870719638) (lf 62129856716849)) (node (node (lf 12013854883) (lf 917600) (lf 12013854883) (lf 12013854883)) (lf 12819341497) (lf 121510733455517) (lf 16980476092))) (node (node (node (lf 1613957) (lf 11274616839) (lf 1613957) (lf 1613957)) (lf 1053937981860438178) (lf 128107668906181) (lf 131407277777063)) (node (node (lf 46730922074131) (lf 17046839422) (lf 46730922074131) (lf 46730922074131)) (lf 103915996881045) (lf 14295916739) (lf 62129722712141)) (node (node (lf 50029725442067) (lf 125356808634426) (lf 50029725442067) (lf 50029725442067)) (lf 105015911211163) (lf 48933972287513) (lf 4501537042519412064306)) (node (node (lf 125905692565667) (lf 136355146301546) (lf 125905692565667) (lf 125905692565667)) (lf 14161584323) (lf 52232909938719) (lf 8523817073))) (node (node (node (lf 630801) (lf 1106016) (lf 630801) (lf 630801)) (lf 11879702699) (lf 129207314768067) (lf 62129454243913)) (node (node (lf 7822122132367603810436) (lf 139648178307096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 100617327796375) (lf 119311307530389) (lf 1135037413930598604)) (node (node (lf 10805813397) (lf 138551887888456) (lf 10805813397) (lf 10805813397)) (lf 139100906021045) (lf 977398781112287384) (lf 8121147495)) (node (lf 56628003266595) (lf 117111478853827) (lf 6510321697) (lf 3162383))) (node (node (node (lf 1302673) (lf 10201735192) (lf 1302673) (lf 1302673)) (lf 11879702697) (lf 1695823) (lf 128108608659657)) (node (node (lf 118209782161559) (lf 100067638165556) (lf 118209782161559) (lf 118209782161559)) (lf 66524279119897) (lf 4353854988144777773078) (lf 69826438324271)) (node (node (lf 12819095703) (lf 128657222615126) (lf 12819095703) (lf 12819095703)) (lf 12819325103) (lf 999920078253801626) (lf 136904768684216)) (node (lf 8486322024707295297670) (lf 56629748359235) (lf 15772442787) (lf 10201636888)))) (node (node (node (node (lf 1335431) (lf 15704563818) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 8486466157489772093574) (lf 1044961022799544484)) (node (node (lf 10134659219) (lf 15302008932) (lf 10134659219) (lf 10134659219)) (lf 2213861519564692815892) (lf 114912791199888) (lf 131407411962059)) (node (node (lf 101715631349909) (lf 125356540198966) (lf 101715631349909) (lf 101715631349909)) (lf 16711622809) (lf 66526426882133) (lf 958563)) (node (node (lf 8338730055520019054755) (lf 126459138850916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12819308705) (lf 139103053717661) (lf 2089087))) (node (node (node (lf 581639) (lf 12214255623) (lf 581639) (lf 581639)) (lf 11879686315) (lf 8560226109437932765320) (lf 131407143297191)) (node (node (lf 46732801155093) (lf 102264782405656) (lf 46732801155093) (lf 46732801155093)) (lf 846776247694688404) (lf 14430134419) (lf 59930565189677)) (node (node (lf 102815008776339) (lf 136351925076026) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844155546) (lf 66526963769369) (lf 15168323762)) (node (node (lf 125906229469349) (lf 16912449648) (lf 125906229469349) (lf 125906229469349)) (lf 15235342531) (lf 140202699612375) (lf 8389599329))) (node (node (node (lf 1679505) (lf 15436144742) (lf 1679505) (lf 1679505)) (lf 11745452199) (lf 6241755205) (lf 57731273269289)) (node (node (lf 30238247673875) (lf 109962437656616) (lf 30238247673875) (lf 30238247673875)) (lf 828762948696850582) (lf 121510599237781) (lf 9298226494919463764140)) (node (node (lf 14832345237) (lf 14227865684) (lf 14832345237) (lf 14832345237)) (lf 12685058205) (lf 1794139) (lf 8523800663)) (node (lf 100616656707747) (lf 125908377182403) (lf 7181475939) (lf 3350935))) (node (node (node (lf 1433735) (lf 12080783412) (lf 1433735) (lf 1433735)) (lf 3691421747) (lf 7449862223) (lf 128108608430249)) (node (node (lf 7895918115861830975622) (lf 117659824472116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107974297) (lf 122610110882003) (lf 131407411994799)) (node (node (lf 1318945) (lf 139652339056726) (lf 1318945) (lf 1318945)) (lf 12819292319) (lf 53332555817045) (lf 8389615707)) (node (lf 3837174991453258285064) (lf 56630687883331) (lf 4280131071041755430980) (lf 12214902838)))) (node (node (node (node (lf 1597603) (lf 16644087928) (lf 1597603) (lf 1597603)) (lf 129204361732267) (lf 3837319128084159971396) (lf 4353927054535982596166)) (node (node (lf 10403111059) (lf 15704662122) (lf 10403111059) (lf 10403111059)) (lf 4279914871868140847124) (lf 5704933443) (lf 1071986469458690250)) (node (node (lf 119309428007061) (lf 136351656640566) (lf 119309428007061) (lf 119309428007061)) (lf 4501284810151336230938) (lf 53332287348761) (lf 974931)) (node (node (lf 55528894275619) (lf 138553766936676) (lf 55528894275619) (lf 55528894275619)) (lf 104466222612656) (lf 1135028616763637916) (lf 17114710238))) (node (node (node (lf 1630343) (lf 13422878792) (lf 1630343) (lf 1630343)) (lf 11879686309) (lf 120410416455883) (lf 1071984270166769830)) (node (node (lf 99516339626131) (lf 119856968712216) (lf 99516339626131) (lf 99516339626131)) (lf 4353710855362368127014) (lf 1744981) (lf 62129722662957)) (node (node (lf 837756402579759250) (lf 117661166649416) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504349) (lf 119311441764505) (lf 8121131061)) (node (node (lf 8412526037914533249156) (lf 139654889193596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1613893) (lf 140202699579599) (lf 3187075))) (node (node (node (lf 1417373) (lf 1106032) (lf 1417373) (lf 1417373)) (lf 16040452263) (lf 14832738507) (lf 66527500738633)) (node (node (lf 47830836371475) (lf 11275075624) (lf 47830836371475) (lf 47830836371475)) (lf 31339772813353) (lf 990910679573217428) (lf 69826572574827)) (node (node (lf 4228112407) (lf 14227996756) (lf 4228112407) (lf 4228112407)) (lf 139100905971885) (lf 122610379350219) (lf 7986667575)) (node (lf 127005875314855) (lf 125908377247941) (lf 15504023779) (lf 3252619))) (node (node (node (lf 1695919) (lf 12483436602) (lf 1695919) (lf 1695919)) (lf 12282405043) (lf 16040730831) (lf 136904835670185)) (node (node (lf 1253401) (lf 126455917625396) (lf 1253401) (lf 1253401)) (lf 16711622839) (lf 122610110881943) (lf 140203773452463)) (node (node (lf 10805813401) (lf 128657491050586) (lf 10805813401) (lf 10805813401)) (lf 105015911309487) (lf 68725718605909) (lf 8523833403)) (node (lf 101716168335525) (lf 118210990497987) (lf 4280131071041755185188) (lf 14228168788)))) (node (node (node (node (lf 303109) (lf 1187847) (lf 303109) (lf 303109)) (lf 102816082649251) (lf 119310502125765) (lf 4353927054535982366758)) (node (node (lf 14161240211) (lf 16644186232) (lf 14161240211) (lf 14161240211)) (lf 99517816152213) (lf 6107586627) (lf 1071985919098699946)) (node (node (lf 7969822186296669536392) (lf 116560715481146) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399648923) (lf 53332287332425) (lf 1007667)) (node (node (lf 55528894341157) (lf 136354877866086) (lf 55528894341157) (lf 55528894341157)) (lf 103366442483872) (lf 69825498701915) (lf 140203706269886))) (node (node (node (lf 7379382255801213173892) (lf 14362402902) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218149) (lf 129207314784459) (lf 66527500755045)) (node (node (lf 117108525703317) (lf 128653061865496) (lf 117108525703317) (lf 117108525703317)) (lf 105015777091751) (lf 4280040988602572242964) (lf 139104127639757)) (node (node (lf 10805813403) (lf 126457259802696) (lf 10805813403) (lf 10805813403)) (lf 12685107357) (lf 136903762026697) (lf 7852564565)) (node (lf 30239321546787) (lf 46734412161093) (lf 1144036915530088606) (lf 3178765))) (node (node (node (lf 253969) (lf 16912539772) (lf 253969) (lf 253969)) (lf 62125695688745) (lf 15906513101) (lf 66528037642281)) (node (node (lf 100615582834835) (lf 11275206696) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136297) (lf 1761367) (lf 69826438324327)) (node (node (lf 14966595743) (lf 119861129461846) (lf 14966595743) (lf 14966595743)) (lf 34638576148511) (lf 122610245066955) (lf 16712007896)) (node (lf 127005875364007) (lf 8412670172895966150788) (lf 15772475619) (lf 1106053))) (node (node (node (lf 270353) (lf 14228267092) (lf 270353) (lf 270353)) (lf 12550856883) (lf 14966972615) (lf 1117020816129196200)) (node (node (lf 3246879176145877762056) (lf 138550545711156) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 12416622761) (lf 999917878962176198) (lf 1144045712696787118)) (node (node (lf 11476967587) (lf 139652607492186) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 53332555767837) (lf 2072701)) (node (lf 128105521160359) (lf 127008023060679) (lf 130307497681093) (lf 14630821978))))) (node (node (node (node (node (lf 1335429) (lf 15435874309) (lf 1335429) (lf 1335429)) (lf 8560118009301034123428) (lf 7896134315035445444742) (lf 130307497435301)) (node (node (lf 1450129) (lf 786449) (lf 1450129) (lf 1450129)) (lf 6863008549520194945170) (lf 62128917192777) (lf 131407546245291)) (node (node (lf 101715094462601) (lf 117659958689846) (lf 101715094462601) (lf 101715094462601)) (lf 136901614280857) (lf 1777753) (lf 4169459615997977296944)) (node (node (lf 15235080355) (lf 16643981408) (lf 15235080355) (lf 15235080355)) (lf 12819341489) (lf 139103053766861) (lf 16980345020))) (node (node (node (lf 73735) (lf 11275395112) (lf 73735) (lf 73735)) (lf 1053944579064430763) (lf 128106595131529) (lf 128108608413863)) (node (node (lf 46732801122323) (lf 92369177608216) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571364) (lf 14295916691) (lf 62129722712109)) (node (node (lf 120407194837147) (lf 126456320278586) (lf 120407194837147) (lf 120407194837147)) (lf 102816351084699) (lf 66526426865689) (lf 1859795)) (node (node (lf 125906229436579) (lf 138554169589866) (lf 125906229436579) (lf 125906229436579)) (lf 15235326147) (lf 69825364451407) (lf 8523817057))) (node (node (node (lf 9887797121271134814212) (lf 15301640199) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702695) (lf 981897982156300482) (lf 62129454243881)) (node (node (lf 7822230220957683957892) (lf 98967321215016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105015642742935) (lf 121510330785989) (lf 1135037413930598572)) (node (node (lf 12684894365) (lf 139651399532616) (lf 12684894365) (lf 12684894365)) (lf 139100906021037) (lf 1117012018962530456) (lf 8121147479)) (node (lf 56628540137507) (lf 125907571876035) (lf 3579091739248066953248) (lf 3211535))) (node (node (node (lf 1433745) (lf 11274616849) (lf 1433745) (lf 1433745)) (lf 11879686313) (lf 5436465223) (lf 128108608659625)) (node (node (lf 118209782145171) (lf 102266661453876) (lf 118209782145171) (lf 118209782145171)) (lf 66524279021593) (lf 4353827965996922093590) (lf 69826438291503)) (node (node (lf 14966579351) (lf 14362214486) (lf 14966579351) (lf 14966579351)) (lf 12819325087) (lf 990912328639266970) (lf 136904768684216)) (node (lf 1384489) (lf 47834058006599) (lf 8634112179769926238370) (lf 11274616837)))) (node (node (node (node (lf 1597575) (lf 917509) (lf 1597575) (lf 1597575)) (lf 8560118009301034107016) (lf 8486466157489704943750) (lf 1062975421309026468)) (node (node (lf 10403094675) (lf 15435874321) (lf 10403094675) (lf 10403094675)) (lf 4279914871868140961828) (lf 1728595) (lf 131407411962027)) (node (node (lf 119307817394325) (lf 126456051843126) (lf 119307817394325) (lf 119307817394325)) (lf 136901614182553) (lf 48934106603545) (lf 958547)) (node (node (lf 1351717) (lf 128658162139236) (lf 1351717) (lf 1351717)) (lf 12819243169) (lf 1135028616763703500) (lf 8523604031))) (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (lf 11611234469) (lf 8560262138234951729288) (lf 1071984270166999238)) (node (node (lf 46732801187861) (lf 109961363914776) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163456660) (lf 14698569923) (lf 68726792478765)) (node (node (lf 120407194820755) (lf 138550948364346) (lf 120407194820755) (lf 120407194820755)) (lf 846779546229620890) (lf 66526426767385) (lf 8389599349)) (node (node (lf 125906229502117) (lf 17046683760) (lf 125906229502117) (lf 125906229502117)) (lf 14161633475) (lf 122610245099679) (lf 8389533793))) (node (node (node (lf 1286277) (lf 15704342535) (lf 1286277) (lf 1286277)) (lf 12819226795) (lf 7315628109) (lf 66528037642341)) (node (node (lf 30238650343447) (lf 116559507521576) (lf 30238650343447) (lf 30238650343447)) (lf 855785096552431766) (lf 119311307415701) (lf 1135037413527748780)) (node (node (lf 14832607389) (lf 125358553464916) (lf 14832607389) (lf 14832607389)) (lf 16980091061) (lf 4501428942933745877066) (lf 8523800631)) (node (lf 127004935774371) (lf 117111747322053) (lf 7181492323) (lf 3211591))) (node (node (node (lf 1695879) (lf 12214255633) (lf 1695879) (lf 1695879)) (lf 3959857203) (lf 14027448523) (lf 136904835899593)) (node (node (lf 7896026202252887867526) (lf 119858847760436) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136901614297269) (lf 119311441748167) (lf 140203773485263)) (node (node (lf 53328528793625) (lf 14630518874) (lf 53328528793625) (lf 53328528793625)) (lf 17114325175) (lf 53332555817037) (lf 8389615675)) (node (lf 3837174995301750325256) (lf 56630687948871) (lf 4280131071041755430948) (lf 12483338298)))) (node (node (node (node (lf 873787397950718084) (lf 16912449541) (lf 873787397950718084) (lf 873787397950718084)) (lf 102815948431523) (lf 3837319124235667931144) (lf 4353927054535982596134)) (node (node (lf 12013723795) (lf 917521) (lf 12013723795) (lf 12013723795)) (lf 101716973740197) (lf 5704933395) (lf 1071986469458690218)) (node (node (lf 119307817394313) (lf 138550679928886) (lf 119307817394313) (lf 119307817394313)) (lf 105016045559979) (lf 66526426882121) (lf 974899)) (node (node (lf 29140078370853) (lf 139653278580836) (lf 29140078370853) (lf 29140078370853)) (lf 104466222612640) (lf 1135028616360984732) (lf 17114710206))) (node (node (node (lf 40134926082057) (lf 14227767303) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 129206509478091) (lf 1071983720075411622)) (node (node (lf 117108525670547) (lf 10201333784) (lf 117108525670547) (lf 117108525670547)) (lf 4353710855362368126998) (lf 4280059004650550607940) (lf 139104127639781)) (node (node (lf 981871590655615122) (lf 119860189937736) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860085) (lf 136903762043081) (lf 8389566565)) (node (lf 8412526040113556504708) (lf 46734143692867) (lf 140202699579551) (lf 3195139))) (node (node (node (lf 1679517) (lf 16643981319) (lf 1679517) (lf 1679517)) (lf 16040583343) (lf 15906480331) (lf 66527500738601)) (node (node (lf 47832446984211) (lf 125355600674856) (lf 47832446984211) (lf 47832446984211)) (lf 31339772813337) (lf 972894631594852500) (lf 62129856929839)) (node (node (lf 10805829787) (lf 136353669906516) (lf 10805829787) (lf 10805829787)) (lf 139100905971869) (lf 122610379350171) (lf 2039929)) (node (lf 100617059360931) (lf 7822338331541218279556) (lf 15772459235) (lf 3187075))) (node (node (node (lf 927837191354318982) (lf 13422362641) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550840499) (lf 13893198023) (lf 1117020816129425608)) (node (node (lf 3246879176145877778452) (lf 128654940913716) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 101717107875993) (lf 119311441649815) (lf 1144045712696983758)) (node (node (lf 725166411895472272) (lf 14630649946) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015911309471) (lf 51133398294557) (lf 8255266907)) (node (lf 92919941079177) (lf 127007083520195) (lf 130307766132963) (lf 14362001413)))) (node (node (node (node (lf 1122437) (lf 1187975) (lf 1122437) (lf 1122437)) (lf 129205167055019) (lf 128106595147973) (lf 131407277777123)) (node (node (lf 7748434236364146507923) (lf 16912449553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916265447589) (lf 6107586579) (lf 1941613)) (node (node (lf 7969822190145161576584) (lf 117660227125306) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399583387) (lf 66526963769429) (lf 811091)) (node (node (lf 99517145063587) (lf 138553901154406) (lf 99517145063587) (lf 99517145063587)) (lf 4765294659) (lf 69825498701911) (lf 8523849849))) (node (node (node (lf 7379454313395251101828) (lf 14630469639) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906349229) (lf 120410416439491) (lf 57731273498697)) (node (node (lf 117110136316053) (lf 10201464856) (lf 117110136316053) (lf 117110136316053)) (lf 105015777091735) (lf 4280059004650550493204) (lf 139104127639725)) (node (node (lf 10537361557) (lf 128656283091016) (lf 10537361557) (lf 10537361557)) (lf 16980091067) (lf 119311307448473) (lf 7852564533)) (node (lf 56627600613411) (lf 55531042054213) (lf 1144036915530023070) (lf 3195149))) (node (node (node (lf 385041) (lf 17046683655) (lf 385041) (lf 385041)) (lf 62125695672361) (lf 14832738501) (lf 62129453998121)) (node (node (lf 118207768879251) (lf 136350717116456) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136281) (lf 48934106488855) (lf 61030076833871)) (node (node (lf 10671579287) (lf 14362083414) (lf 10671579287) (lf 10671579287)) (lf 69823216705591) (lf 122610245001371) (lf 16712007864)) (node (lf 6715398561535624495238) (lf 8412670172896167501956) (lf 15504007363) (lf 1187845))) (node (node (node (lf 401425) (lf 14362001425) (lf 401425) (lf 401425)) (lf 12282388643) (lf 16040714439) (lf 1117020815994978472)) (node (node (lf 88520954929301) (lf 139650057355316) (lf 88520954929301) (lf 88520954929301)) (lf 12416622745) (lf 999917878962176150) (lf 1144045712428351662)) (node (node (lf 12013838499) (lf 15301640288) (lf 12013838499) (lf 12013838499)) (lf 140200551833775) (lf 68725718556749) (lf 4612235521360850026556)) (node (lf 97318121808009) (lf 118211393151171) (lf 130307497681061) (lf 786437))))) (node (node (node (node (node (lf 1597573) (lf 15436128358) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 8486430125394151096454) (lf 1062977070778040516)) (node (node (lf 1712273) (lf 1187936) (lf 1712273) (lf 1712273)) (lf 1482805) (lf 101553901350691461298487312) (lf 130307900334251)) (node (node (lf 119309428007063) (lf 119858981978166) (lf 119309428007063) (lf 119309428007063)) (lf 12416524441) (lf 53332287348821) (lf 974965)) (node (node (lf 12013887651) (lf 16912449632) (lf 12013887651) (lf 12013887651)) (lf 12819341473) (lf 139103053766813) (lf 139104060407996))) (node (node (node (lf 188423) (lf 12080021511) (lf 188423) (lf 188423)) (lf 1053944579064422562) (lf 8560262142083443769540) (lf 131407143526567)) (node (node (lf 29139004497941) (lf 98966247473176) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163571348) (lf 14698602707) (lf 68726792478821)) (node (node (lf 102814874558611) (lf 128655343566906) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844221098) (lf 66526963769417) (lf 1859763)) (node (node (lf 99517413531813) (lf 139653681234026) (lf 99517413531813) (lf 99517413531813)) (lf 13624729795) (lf 69825364451359) (lf 8523751521))) (node (node (node (lf 1286289) (lf 15301927012) (lf 1286289) (lf 1286289)) (lf 12819243183) (lf 1053955576194228418) (lf 66527500755017)) (node (node (lf 7822230220957885309060) (lf 100066832859176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 855785096552530086) (lf 121510330785941) (lf 1067481769849749676)) (node (node (lf 14832378013) (lf 117661971955796) (lf 14832378013) (lf 14832378013)) (lf 139100906021021) (lf 1117012018962432152) (lf 8121147447)) (node (lf 56628540203047) (lf 117111747289283) (lf 1859683) (lf 3244303))) (node (node (node (lf 1695889) (lf 11275477032) (lf 1695889) (lf 1695889)) (lf 797232803100295312) (lf 5302214727) (lf 136904835915977)) (node (node (lf 118209782210711) (lf 109963242962996) (lf 118209782210711) (lf 118209782210711)) (lf 12416639157) (lf 4353854988144777674774) (lf 140203773485287)) (node (node (lf 14966841503) (lf 136353804124246) (lf 14966841503) (lf 14966841503)) (lf 17114325179) (lf 999919527894007962) (lf 8523849851)) (node (lf 3837174995301750325284) (lf 56630151028807) (lf 1876069) (lf 11275378728)))) (node (node (node (node (lf 1335443) (lf 1089648) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 1646665) (lf 1062977070777794724)) (node (node (lf 12013707411) (lf 15436226662) (lf 12013707411) (lf 12013707411)) (lf 4279914871868140961812) (lf 5839167571) (lf 131407411765419)) (node (node (lf 101715094446217) (lf 128655075131446) (lf 101715094446217) (lf 101715094446217)) (lf 1531963) (lf 53332287348809) (lf 958515)) (node (node (lf 29139809902627) (lf 15301738596) (lf 29139809902627) (lf 29139809902627)) (lf 12685090977) (lf 995415378645057692) (lf 4686022498755334094910))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (lf 12684992683) (lf 8560262142083443769480) (lf 1071984270166999206)) (node (node (lf 99516071190675) (lf 116558433779736) (lf 99516071190675) (lf 99516071190675)) (lf 1499191) (lf 14698569875) (lf 68727060930661)) (node (node (lf 120409073901723) (lf 139650460008506) (lf 120409073901723) (lf 120409073901723)) (lf 855786745484361882) (lf 119311441764553) (lf 8121131109)) (node (node (lf 6641602578041397330052) (lf 138555109113976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15235375299) (lf 140202699612367) (lf 8121098337))) (node (node (node (lf 1417349) (lf 15704580202) (lf 1417349) (lf 1417349)) (lf 16040452267) (lf 14027432139) (lf 62129454227529)) (node (node (lf 47830836387863) (lf 117659019165736) (lf 47830836387863) (lf 47830836387863)) (lf 855784546461073558) (lf 121510330671253) (lf 1957999)) (node (node (lf 8117414157133615939732) (lf 126458065109076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16980091053) (lf 4501428942933745877018) (lf 7986798679)) (node (lf 100617059377319) (lf 125907840344261) (lf 6913024035) (lf 3342663))) (node (node (node (lf 1433759) (lf 12215001142) (lf 1433759) (lf 1433759)) (lf 3557187603) (lf 14027448519) (lf 136904835899561)) (node (node (lf 7896026205551489900678) (lf 12080382004) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12416639145) (lf 119311441748119) (lf 140203773485231)) (node (node (lf 10805829789) (lf 125358956118106) (lf 10805829789) (lf 10805829789)) (lf 17114325167) (lf 68725987057755) (lf 8523833451)) (node (lf 3837174995301750308872) (lf 98530627489893313900199942) (lf 3984965149814424109092) (lf 13422862408)))) (node (node (node (node (lf 1089541) (lf 16912523388) (lf 1089541) (lf 1089541)) (lf 129204227498147) (lf 3837319128084159971336) (lf 4058752127208773959718)) (node (node (lf 14161207443) (lf 1187952) (lf 14161207443) (lf 14161207443)) (lf 103915996995749) (lf 6107619411) (lf 1071986469458493610)) (node (node (lf 6789122479188201341064) (lf 139650191573046) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105016045559963) (lf 48934106505241) (lf 1007715)) (node (node (lf 55528357437477) (lf 128658296356966) (lf 55528357437477) (lf 55528357437477)) (lf 104466222547104) (lf 1826911) (lf 17114579134))) (node (node (node (lf 110512261243017) (lf 14228185172) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 120410282221763) (lf 1908841)) (node (node (lf 117110136283283) (lf 125354526933016) (lf 117110136283283) (lf 117110136283283)) (lf 4353683833214512447510) (lf 3394597273064513765396) (lf 130307900350669)) (node (node (lf 981886983952629915) (lf 13422559304) (lf 981886983952629915) (lf 981886983952629915)) (lf 12685107381) (lf 119311441666201) (lf 8389566549)) (node (lf 8412526040113757855876) (lf 55530236715075) (lf 1144036915530088654) (lf 3219847))) (node (node (node (lf 1679533) (lf 16644104312) (lf 1679533) (lf 1679533)) (lf 8781505959783715651750) (lf 14027432133) (lf 57731139051561)) (node (node (lf 47832447049751) (lf 126455112319016) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136309) (lf 990909030104334484) (lf 69826572574823)) (node (node (lf 10805829783) (lf 138552693194836) (lf 10805829783) (lf 10805829783)) (lf 9298010295745849426076) (lf 121510733439179) (lf 4464643554372395663416)) (node (lf 127005338427555) (lf 8412634141899923931268) (lf 15369789635) (lf 3219847))) (node (node (node (lf 1187857) (lf 13422960712) (lf 1187857) (lf 1187857)) (lf 12148170915) (lf 14966972619) (lf 1117020816129425576)) (node (node (lf 3246879172297385738248) (lf 12080513076) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 136901614297257) (lf 118211661586583) (lf 1144045712696983726)) (node (node (lf 1335331) (lf 136354072559706) (lf 1335331) (lf 1335331)) (lf 140200551866551) (lf 53332555767885) (lf 8255266875)) (node (lf 128104447402149) (lf 118211393167559) (lf 128108474425541) (lf 14362386518)))) (node (node (node (node (lf 1220741) (lf 10200743943) (lf 1220741) (lf 1220741)) (lf 129205167022243) (lf 128107668906183) (lf 128108608643239)) (node (node (lf 1220629) (lf 16912621692) (lf 1220629) (lf 1220629)) (lf 103916265447573) (lf 14430150867) (lf 62129722712165)) (node (node (lf 7969822190145161560200) (lf 119859250413626) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911276715) (lf 53332287332377) (lf 811059)) (node (node (lf 125905424130211) (lf 139653412798566) (lf 125905424130211) (lf 125905424130211)) (lf 13356277955) (lf 53332690001951) (lf 8523849841))) (node (node (node (lf 237585) (lf 14630838362) (lf 237585) (lf 237585)) (lf 8707709976289488486564) (lf 129206509461699) (lf 57731273498665)) (node (node (lf 117110136348821) (lf 136349643374616) (lf 117110136348821) (lf 117110136348821)) (lf 101717107859607) (lf 121510599237843) (lf 139104127590605)) (node (node (lf 12684861595) (lf 13422690376) (lf 12684861595) (lf 12684861595)) (lf 103916399665325) (lf 136903762026649) (lf 7852433461)) (node (lf 56628003282983) (lf 55531042086981) (lf 1144036915261587614) (lf 3244301))) (node (node (node (lf 647185) (lf 17046757502) (lf 647185) (lf 647185)) (lf 11216124826914795126800) (lf 15906480325) (lf 66527500509225)) (node (node (lf 100615985504407) (lf 138549740404776) (lf 100615985504407) (lf 100615985504407)) (lf 31339638497305) (lf 4353854988144777773126) (lf 61030076833839)) (node (node (lf 12819095707) (lf 125358687682646) (lf 12819095707) (lf 12819095707)) (lf 69823216672799) (lf 999920078253867210) (lf 16711876792)) (node (lf 8486285992611741450374) (lf 1630279) (lf 15504007331) (lf 1089553))) (node (node (node (lf 663569) (lf 14362484822) (lf 663569) (lf 663569)) (lf 12282388627) (lf 16040845519) (lf 1925227)) (node (node (lf 101715094462613) (lf 102266795671606) (lf 101715094462613) (lf 101715094462613)) (lf 16711622837) (lf 972895731106496662) (lf 62129856946257)) (node (node (lf 15235063971) (lf 15435874400) (lf 15235063971) (lf 15235063971)) (lf 140200551833759) (lf 121510733455565) (lf 139104127525053)) (node (lf 128104984289445) (lf 127007486173379) (lf 130307766132933) (lf 1089632))))))
set_option maxRecDepth 524288 in
private def p2195263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ac2814a5984fe09f400a4a5785e61d72149c73f05210a2e145870f05252956179875e94a70f442184a518cc21d6a527c6b50f05293629d875a88d70fb426f846b0c25292e17f875c9493127c29784fe948f0d341cd4a4584e60bb41654a43869a1e0a520c7330ead28fe1368335051928f613582d3052128ee22e805894731cec1de85f0946f17242f64a3586920162519c775146312443914a1788a6285a517c49f0a6213f2516c60b0c12117c1ea4a2588fa2892515c6f308fa01d2514c21f0d35289e0e686690c61289612a80749447177c00a4a038da225fa18ec31d13021da44c38a0314430cf43c24a1f8382185250bc4550f01280e18e89810ede26243b489870eea25b444388430ffe16142c38059068a285c50d87971406155450ec2110655286e1bd837900e9285e50b828310861ffc14080150e520c744c0877512da1dbc4c485af087a159c50cc3210f2d285e18e89810ed2261c3ba896d0b0a221c3ff858700b20d1450b832704621e0a50bc31d13021dbc1b38988942b177c3954a138bb21caa506c0d701aa2832508c4b9141f22d405588ee941b07140e389c9939200024fac09f09710c7618e8a0f131127b604a872a93d31294395431d93ea261c18e89e9043a087c10c888710861ffc3b889ed12da110c220843b13d6005403a805902620a0c2c38a0c941f27a418e868f043a221c4218a0f06f601d423b8792941f27a418e868f0f2927d618e89e9043a087c10c888710861ffc3b3876b131225b42218441087627ac00a807500b227d4098828306f605341944a0d8652059c2b049f5863a27a410e821f110e210c3ff87670ed626244b68443140600543e2c1310ac10c764f4821f10861ffc18e87c50e5227ac4b68771131227d41b383289417034415a4a0783820aca502c0d109c527d63ff884313d2087c3e289eb12da27d43b8898906461e524fac7ff108627a410f87c513d625b43b58987063a28223e2c9e9043a086444388430ffe27d43e289890ece1dc44c3896d025e04c4094807513c6275c02c86930b0a11fc2af47c593ea27a410e8219110e210c3ff8a05130e1dac4b6812f026204a450187c513c601642af84610d2528164f489f5064a0c7450289f5110e1ffc0a089d7063a1e0a4faca0713ea159c4b687710f262622503c9e9063a27d42b3896d0ed628244c34a058f0e1a1c39549f5863a27a410e821f043227d44b687710ed626244c38a07140a28263428782940f1a1c3c14a058f2a27de18f872a93eb221c42187ff0aca280c4c48767130e27d42c38058863b27a410e821f110e210c3ff831d13ee262419e89870ed625b44f58567140716c42d7807494031a343ca49ff8bb61caa4fec60d0c0e19bc0d749df8002066c4ef49f793d20c7410f8219110e210c3ff87670ee2261c4b6834700b227d62c2856513d712bc256801493d3221c3ff89e913d61c94393832d13ea27dc4c487670ee2261c4b68347068a15944fcc58500b127de4fa89e913d61c9c196832f0e4a221c42187ff06f60de43e280750d2e27ec4c3876b12da16bc2b349f593d227ac393832d065e221c42187ff13da26241bd837900ea10d422089f693d727a444388430ffe27ac4c489fd0f8a1a6c4fc832d06560a0414189f5002927e6421888713d626244fe87c50d361a544f487ff13f627e44c3876b12da110403a837913de0cba4fec9eb131227a444388430ffe0dec195832f0e520a04141801513f21a644fd89870ed625b42d8856693f70d1c4eb49f9910e1ffc221843913ef25b43b58987068e0d1402c49eb93d2221c42187ff0ece1dc44c3896d13d6110c4f6832d13df0a04141801493db1d9c4c3834713dd27ae34c89d7068e161c19687290ac927a644388430ffe27ac09f89e9025e04c44f189f10f8a26243b389ef130e275c4f649f18d2a1a6c11e845500b127a64f5813f110e1ffc4b689f10ed627a24f5c8870ffe27ac098812712da1dac4c389f393ae1e0a4f5c7ff1086278c4f98281064200544f5896d13ee1dc40b08797131127ae44388430ffe04bc09489e50886275c34d89870ece27aa4f9c7ff1086278c443832702be27cc34a869b08aa27d400a89f70252110402c8075047609440c549f792da04d43b581410f0a261a4fac8871086110c21f896d00ea1dc41bc898893e7057c44388430ffe095403a86ed08f226244f687670ee2261c4b6812913ad27c64b6876b130e27b444387ff027e0d1402c845312da1dac3c0898693df221c3ff87670ee2261c4b68345087601624f6c88710861ffc34c86970bc2178c00a8131025625b43b889eb93121f1637786ed00e91ef63e287b7808a1edc3de49e993ae261a4f3c6d10c291ec63d8800093cb1784221869893c717842f1801493c300044efc0450f621f543dd49dd8c9a17b24edc5af0abe276623c879293af1af435d805893ab11042d7855e93a709d419b8328937b1c9c4de49d187f613ea4e7c3bd126d27363a78612939710f41d849c980c21ed43eb87c4938f1f1403049c584e21c8a4e1c3a507421a4a4e0c1cd0c6126fe07184fe937b074c31849bb879613524dcc94f0c82254a28ac51512ba149c49945158a22145449b49b7936e26444cd8639135126de4db898b0c82263a4dbc63b0c9a26624dac9b5136e251c288894a936f1474285895c936b25544b385071309) (ReplayFast.packedGroup 6 0x2ddc39f8b0c96e721fc28380c916e52dde0418081008e1f845bb80db05f2031408f4b7781060204031881d01e2022c185811e8a17020c0408063103a2ddc285889b150e03bc182811e8a170324285887e96ef032443f8063103a022c0788a871136142e2858b73891e2dca5bac04b008e15442c74b738e8a138a5b7c86316de04625b8c7450ea6226c176886e96d714345b54b6f813e2cea048c0470fc202440624b6b8e7e2c2a1d6c78100ce019402483ad16d52db6033806500921e543c987830f022dac18a83ad8442061c0c483ad0d252dae033804b0d2e1a542a983af08892da61de84b496cf0cc41464b658d4e17b25b1c48f09692d860bf872a96bf1b3c3094b5d810a020417b8af0969314145a4853b10f6221c2f3804b00921b1c59d85690af22d6e3c0889e96b32b744434b57895e04ca5aac5810abd2d265a4887696a32d4444b4b538b02227a5a8c89316062d3e2e58b4e9693224c58185cb16862d225a7c69f0bd92d36068886e96971b3c3c94b49964217b25a1c64f112d194e17b82ca8517141404f828b10c62d0c43d873b0ca62cbe29c8541165e21fa329c8871136224c581828b10c62d0c43d85cb169221fc29b88770ca628e25a4c89b11260a2c4318b4310f61cec08985cb010a020c3a2848f0f4a228c5a3c39906ce0db44398b1d10dd2d161d984ba9687044c282853f0a6602f429e889b10fe221c43588770e8a194c52087a5160e228a145c28b16592d06181875c9677123c25c428b8bce0a2c59d4b3f84e22cf624787229677012c02486c70f052ce60ec8634966f0764318429f8096011c14f49dd8e5e2772598c4470acd0a7e265858e8517224c14f86a7113e0d34598889b0662027c581828a853f2cc444d8331013e2c0c14f828b90d60b8c145429f8e5e224c2e582a3053e17b404280810c6e195410688669663224c5908b30966717943954b31965a2cc439e834d10d52cc60798b031126172c59886370bd92cc602387e116622c0c44985cb166617b259ac6db0c252cce32b863d10ce29c44474b3190ee14ec063829f0eb92cbe43b848f160b0ef425d4b039602226c581830905fe219c0cc886a9607224c0c685cb1602226c5818b0510ce0664435808501060e6c1a68b2d964e227a594c27105692c9e44b8b238f5a221a582c0850102080c10681b90c6e19a444b89e7111d2c0e580889b031a224c042808301022c14581886b0332219c184820d0cd20e6444787490ea2228c1b6886e96071c1c2e582ff160621fc29c85310fae2c8c1a68af9113d2c0e04280830ea61d2c5814b1f85da09cc1524b059602226c0c688970c6e021404086510c9e219c43b820d0a6a0bdc58f887e960314140c68893010a020c5938b2910ce2c143a08747114621bc1778b00960b1cbc2e58b2d05a22c143ab4b2d810a020c0408203041a06e431b875707360d3443582d7160e21bc45181d3111e2cae36d861496531cbc042808303321954435834d16521d5c168839a96530d3404280830e8e21bc173839a964f227c3d488968927124c24a89e0964b09dc13c80149647011c3f082a5055a09e40614b218d3e225a58fc75310dd2c763bb89c48faf14d42988877077a21ea3dac7d70f691ef63de806096370f7c2724b1981a20ada58bc30304192c1e042808305ae2c1a58ac7430ead2c4e2b584b48f771eec0224b1186ce0e5a587c5050a6a150443f8b0d90c62c2e24787b3815612e23d8c7b30f612c261f484de960f2c044374b058c9a225a581c86f11462c061b6839895ff02ac1474afd877a17aa53bc4a714ed0eb639583ad15da155c3c04afb8e2a1c1c055819905be0a4257cc6a70bd52bde1d0845107b52bd6250856095e702540744af183a6082a530c35114c12bbe22d84570c0d2bb650b844495d71e4c3cb837114492ba622e83d495cf24dc572c53512b92b8e22e83da959f2b3c57188cb0ca224e2571c65d0c9e2352570c95f0c722582561cac3104a236c46580750c861bc446b4ac395c21974325885315862662570c833127e01d432286f112752b7e4a2865713292b3e567898e95af2b4c35f86c115ad2b7644b87a711452b6e403880315b3174c3054ad793f2016456ac3510f092b4e3c08783069e27e2568c96b0a622562567c93f0cae236a566c4a70ace157c28180930b0e04ca4fcc58713f12b2e1b6879695930d341534ac787f218b2562c72509a92b0e3788074958309941064abf833a07260e48208957b07641654abb83720aca55cc23900b12ade182875c956b06e41654ab38a721d82558c3050ebd2abe1a98782955b0fa43094aab8baa1caa554c275066e0a92553c335062528fe39c8a3e954b1c9c34a4aa385a21d7a550c39f080d2a7e1768760953b0d0c3c34a9b869a1e1254cc3d10c0d2a5e1b68a64952b1b5c2f9c5c90c2517be2f7870b0be529f61b08a7c9527074c3174a918b662a3e3788792951b0fec3164a8b84a201d2544c3df0c252a1e176875e950b0bfc3af4a8384e20aca25ec67314bd12de25b870d09792a0613d833d065129fe1a682e7072929f613d82c894f70f4c02c4a7984e60bb41644a778b5229d6220856694e71b0402c4a718cd229be184875c94db14c43b04a6b8a621d7a534c5350eb5299e1b389d294cb09cc17382c894c716b42814a61869e016252fc3030ec12976397875694b7)) (q (ReplayFast.packedGroup 6 0x222c5f6888f148e0c244358ba510cd2fb6024804b0dce1b1c1c1878297d7221c3d3889697d318e43a48a9497cf011c025859297cb2edc43544c5808e012c262859297c7190c3094a538cda021c0408a52898b13145f0c0c7110e1e4c56e4bdf8a1e2f761f48bd5890a104a5e7c2750e55131614f80c700ca012402387e1103a019c0258bd316ee226c5eb8bd517b21bf433086070c122f3c2c783cb098a1114395869917b727bc1104bd98f061d7c1c1879697ab01940338bd497af019403386b517ab294437c4bd380ca019c2ea85d30df12f4613c872a979f019c025801302f6111434c4bc9893e13ea5e3c5d3035619943054bc58e762da2523c08501060bfc5234bad801e004c2584b718b9617b2590c6650c0d1f1e3e3806096030d643c7429f8a0a220c0418081008e012c443858f053e2c0459081170a6614f429f82d110fe21dc44d87451792290417e886a9643221c4318b77113614c443f84970b322c8456e4b298eb20e62590c53110fe14145d98b7096032c04451859b01921414590887f092e1d2c2714b218a62228c3d2889a960312fc0638bc510e62f1c29785330a6221dc44d8bc9175a1e5c3c98bcb0e56171c594888f0dce174c449888b16422c045e6c72f0bd92f2e031881d05822bca594c7430f2e0d6456580c9165221ba5d6cbad159621ba5e4c659112d2f1e031881d10fe125c2cc8bc717921d143a7889b111e14fc07587970f26025415e872b0c3a1d725e4c87f019214142714bc790fe166424b80c90a0a21bc3a984e2978b031c5e1c3670f2d2f063a98bbf892e16642714bbd802204c45984bbb885221da5dcc729088627941928566976f020c04083050a7e2eaa5dac49714092ece042808306da2ec6179839885130cd43be40c7965a0a24063806700c616042dc4ba7833207aa144c28911462e9c44f87a1110d2ebe13a8328975b020c04082d105ae0b7443588630a662eae05e811e9753020c04080e305f204725d3c0c700ce018c2c085bc968f19a44334289912e011c02585ab0b26221c0638289168e2e8e3d7889a97431b442e68612968f127c033881d008e1f84298875f0eb62d1c433830d0ce619bc18182f70cd22e8427f8aa1080e135400880c09743018c40e804b0fc203a4008808b07ae13525a3c5310eb618dc3af8897110e127c02387e1168e2e8c445866d150a21dc242830b10c614a401a8ba09747223c3ad86370ebe2a14435819917461e545d2c3830f061a745cb4ba390d60b4404280830f220bcc1cb886f066209ac1464b478a621d6c3af82d1093e2e34330888b05e62a14437886b033209ac5a34ba18832105c1d983df09aa13fc04580c0968f0214041804b00921f8414682910662027c3c1839709aa1b1c3c883d7074227fc0098b468513225c0638887093e2ddc44d85310ebe1d6c144888b0e7a2a1443542898c6e0b44330866d0cde223c43b8867090a2a1443582f3061621bc43181c10a5200d40f5841705120f7c07b80c909fd2e7e3678794973b1ebc4434b9b8a6229525cccb070e552e5e39e8199146d031e0258047018e2d642d5858e972b06642f84b938d1a0cba5c8c53915612e3e33086fc971b021c0408b8b87f6199c29a842e971314d43b04b8781560a425c2c523077a12da5bdc26b0e452dd639d8199051917be1de85ee96e706642f74b0f8b921c8a077c73101dd142e2ed869281df14943ab40c780ce018c2df804b008e165403180670b72154c443850b16ea165c06380ef020f2dcc44d40ef90f6221c2b480830102018c40e80470fc203bc083800f04ee09f4062886b01e21cfc08b8b09961e150a083c75d0e4e21fc283848f0ad220743f08b0911161cec5c18b470dce223c5bf8877083e108c1d8810700292d1e393806500921e5434d831f04412c2643f86610cda223c43b83ad8e9e2c22077c72710f621fc4438507091e1d640778541156e0c3443b886b0e7e0a2c1d6888b1702182a1d6c48f16d10a2e02487e102fa06ba077c87b10fe221c283848f10c6150c077886b04e62dc2083c27910d603be39f8b0e818f21ec43f88870a0e142c5ba848f0b2e20743f0872b018e1cc439f873b113621ac44585d70bb20054077830505da2dc443140ef8eba19b42fc8543015e0aa2063cb750e56171c03180670b72155443d887f0a16123c0428083103a1f84145888f0e9e0eb42eb85d90baa005444980c70a8a2d1c08981070139031e43f874f10f6123c031881d008e1f845bd830b05fe0bcc07780c701392dee0428083168d0eb6447887b10fe221c283850b0b2e0214041888b16fe21dc5bd8b7711362e0c3ac839907361e441b3877f07592c1e00780110bc90a2e39589ff0ba6288c445828b013a2e0c445887b10fe221c283804b0092225c3638783069a21ac5c2889b0a8a1d143268107160e1d5a5c2cb490eba02ac1858862970718dc5a84b81876612d25bfc74f091e2c225bdc08701022dec5bec3ab074a10aa5bdc0870102019c40e804b0fc210341ed842a944720743f085dd1445142e2858b7991362dde4438b738f5e225a285c50b0ebd2dc6502886e96df06641484a058ea62812285c50b10f621fc24785970ad2221c2838b6f10d62a1c5b8830510de28144314b6f90f6141c04180810e7e2dbc586c73f0a0e2c2a285c87f10f6165c2b488870a0e2dcc44d850b10d6) (q (ReplayFast.packedGroup 6 0x45a637c18303020c9a636c2d5056d31ae2a0876098d308b41934c678ea207142e7861494371e543cb847f0b6a286c131839307320cec0ba4c65843e0c9a631c3f309fd17c61d985f098a331444aa8c619296317e3d7895298bb16ac3cd4c5b894e1caa628cc59128d05560aa813b02e93126177827b058e074c4a78c5112aa312462a894d0c72254a624c2ef18a2255462a8c4912a53156337875c989309ec1778a7d058e06e40e9894f10f620dc0e78c5512b231244a64c598ce62e2262bc1f907311d8e339876298a30bbc13d82c7039e29f441b887b18a2256462ac7950f2e11fc0b2807498a7125c4a44c518f46254a627c72f0e6625344748c4d83562aa2625c3cf0c0d27c606482cc8d8b0cbc193813f13e11b0e36180570d892e6604d8b98989317243a486d70c29311e0e982c6988b09c41ae83129887310c3a6875312d5310e482874b122d31063a28747120930fe4cf874b12c130f60ec82ce9877015402986c6987312842c0878515ea30de2af823d027e285c02c4c3582c6059c5174b378bbe2cda619c0d10a2e1392618c58b0b120162617c2f90ebd30b62838b6298570aa41528149018530a61b580df0591309e3a88c258b9a1c8a516ca2d1847008c3054c218b922bf260fc5cd0c2930760cf860898370ef42b58c198e7612d260bc271182b1d445034a8b80622a2a609c36f0f29304600f802309a9303e28d849116d130361698b7498170dfc3cb4c09815603ea603c26d04d623fa602c73f0e7a2532601c49f0a62134a50dc07514362ffa600c37f17ff16d43cb4bfb90ae01d25fcc1630a052fd624b872297e717242e5899697c704fc2b24b1d8ea62c723eac1990bd91f0e3ea87c297c30e842234bdb92ee14ec49a4bd987d22f2e2cc8bd69777007c01184d697030a7c5bc4b3184da0a32584c0c909c91a2e1bb82ce853f0a7c596858110f62f2c445873b112e1a2c4478bcb1776104c14f8b2d0b02221c0638569111618e42e4887b0e9e018c02387e100962e04451879716122f64598861297b30f6c57b8011074a12b42b3872b064204ca5c0c48f0a0e16745eb8b8116612f5e3a784de9797221c56e8bbb165a031c3c98bd717b12eee44b8413053e2cb42c0887b110e141c345888f0e9e031c2b48b591612291c5d9886b10de1cfc58588630a820c2c43b875d090a0fa45c18643111619bc4338ba58382186a5c1c63918052d4e35985ec96a309ac5054b31810e02041ef83e917752c9631c85ea96470a2c3954b098d9e1b5c3c988a28d171a2c0638bef16b12c0e3f0881d1649294e29d8a52959b0c943954a598f5a227a511c50f091e2f12345c29f11261a2c31b86610cce222c44b88770b961a7c4f5858110f627be39d8afc93d72c8c44f468b8d161d6a4f1c27b0e551a2e209829f13d6174c445868b165a16044f1887a8d1727ac2e9888b053e1a2c5c1887b0e6a2d4a4f5c9eb113e27bc330888b0e6a2e0a4f7c04b009227ac3648897113e011c2ca84c90a76181c43b888b0e6a193c5a849eb88260a7c2c0887b0d16136c02387e1103a1d744f1888b13de1cfc43583050a8627ac3058609078a1dfc5d28729095e030c15549ef88260a7c2c0887b0d16278c445875d0fc220744f78a230c1627ae14a81a513d61caa511c413053e160443d848f0a0a15a45c049ef8ad2104c14f858110f61a2c3ae84db10d60c2c58449e38eba225c44985e70e762c0c5a4869f13c621ac05588630a820c3443b8acf0bdd278e18188670ca22d42345c66111161cec5c14413853e031c03187e1103a21fc2538b7711362cb460085390826140c345872b15e62b344f18bf3111d278e40e87e100c6031c14f887f165a2ddc44d84a70d161cac2098503180214e45798acd0c222f2c443806500ce1be43cd8adc8d1721fc0638b7711360a7c25384130a06300429a8877165a160443d85c713de223c3458a590bae288a345c0c7053e21fc25384130a061f8440e89e30126159c3458be094b3129c28189ef111e171c29a88770a7221ec031881d00ce012c59880e917fe288e445873b0fae18f458185f093df019c0258a230bb62cc2209c87f16ee226c600853510ee1414443881d00ce0f7c4f783ab080e174c44b888b090a104a4f7c3df053e21fc25380c700ca1f8440e80670e5629644378bdb0ace2fe4190832513de2fec200888f17c61bf434d4be391461d3443f8b771136300429a88771126228c36d85cd17c6225a5edc29f10fe129c5968b7711360f7c600853510ee1414443806500921f8440e806700960e9c2238897090a2fd45ed86b51116104e3eb864f08252fd629a881d00ce0e9c203804b088e1b9c56e4a5997ea301452c4c01818e0a7c43f8b7711362cb46008886980b0e9c2b34c03877a104a600cadd0ebe129c27e8063103a019c02587970f260af4185838301d22bcc3c18b310d021caa5edc72b0d261a54221818717b52ffe3f0881d002a29645094b318022024c5984bfd8d220cba5fdc0c70f2d2fe6031804717ef02640994a598fc2207452c4bf580c6011c13d827f02652b36253850301ca09ec13e8acd088600525f9c06500ce1cac16182c10c6a1e5c37d4bf18ba62fb25f7c6e70f252fb6139872a97cf1abc57e4ba58fc22074592872a898b0c1c1c8429f910e041c5f384c5053e031c5f588a30eb618dc3c9875f0f2e) (ReplayFast.packedGroup 6 0x34fe2e986610c5934f625183cb076134ee2e986069a73204c44d8d29134534de29f8c2e9a6b14fc68b4d3382d60e62698c485082d34be29d8d2d8cce1d6a695c5cb0e4534a668e858b0b12275c693ca610f0534962a0875e9a4725f44af859912dd220e441800d0012002c3e04d218b92172c4a786e712a1347e17c875c9a3b1e043c2835113ad346e0dc81ec9a3309f40ef4d1786161d7a68aca170762117c22e87809a2715dc1df84b49a2323b42cc88ea9a1f252c4a48599128d343668682db05c2238a686c8c505ae231a685c7730ee2247a684cd091a1625b42d0895c9a17166c2ce895a9a1326244b5859912f5084e10986969a0f16cc2da800c88e311c423d842e9a0b33b41d584fe8d8b087c3624d03817e0d2c1534d0181a2139a67fc15b02e933f61e9860c99f7093c129818a99f3075c31a4cf780e611dc67ac69b10ae0882679c76d0ed2249a678c47b08ee0ec2677c06900da16e2676c033005e13fa675c7ad117933a628b8a0499cf1dac3b48972965717343a48b2a99cb05840994af997e62be2671c8290ff633862e585ea998f331c4d086a7131d308e0108c2299bf121401a841699bb01bc2df4cdb8042007c15445bb8bc609dc39545b78b7601c42db4cd980da01a42df4cd78eda1d9c4974cd5894617843954cd382ca03aa668c71909c514b66688cd30a4e14b445a4cd3926e14ac4564cd1930a22fc2948940996f0f3421445198a3232da667c16501e133362ee862c9407280c4c04ccb8ca2196c4c84cc9854e0ab413b81b0807b020401e4cc78d421abc4c64cbd800600141424519997a257428c88b4998b17842f18014998732a42c984d0995313540a584d093d309e44f440c7818e15fc6544cc181ca0b2265fc76b0eda247a65ec5110a5622c265dc83f0a2220ea65cc3a1078e32aa653c00f04f2329a65bc98512ce144c45f4cb591de23ac28888f899670a140178031059932c602a8132995f008400f82ac995b00cc018863499571a4c42b86cc90a705ec4294a3f833228fa654c5530b06215c02c4ca7816e329615482a7047206c2651c3d709a1308629d8a818cce1d82519c4430761217e29d885b8cda1d8242bc69304621a6a429c22d035d213e2898a0490971cec51948478e763082421c50916fd0056407801490771fdc41d48378fe620da416c7eb1059205e40b884a907f1ffc42148339026211a417c819107d20a64058832904b1fbc41748218fd220a240ec7e31041201e40388248ff7200c40e47d38fce1f4a3e5c7ed0f951f063fd87c08fb70d8454040758fc201d23dfc7e10f7d00b600e802c807b007401e4039803a00e201dc01d007501d63ed8074801b003403a400b801601d2004c00900e900564298014907720ec00a4837906e0052416c82d0029212e42d80149087210c00a484790ae005241fc85f002920ce4278014905f20cc00a482990520052410c821002920964258014903b211c00a47d3904a00523e5c82f00291f0641f80148f7f207400a406b80d60052034c069002900ce0198014806300c400a402d805a0052036c06d002900be0178014808b1f2c02240018fa60002022c7c100891ee63df804480031ee40004a298bc628a2650c7510c3528ce2e58a32984318f4610446b8e9e11aa506c02714192e6604c8b9881df0b8c0774bbd895e2ef2575c03315d530ce3a98c32993f0c346394c3d84fa30f2614c2f118512e5e31f8b96945700cc515425f80fa097a1f7c02b07dd289e2ef8a26890f01fc2434b898cda2e2264ec2ff1551313617d8c4c975314e45d44aa180662a82574c02315d12d763348b5c95c7008c5714af3805e2bca206c033081910160198404881300cc204440b8066102a203c033080d0f6601183d8807b00b401e448b810e122a060c01f0181030e00f80c2818b007c0624267810a099a01cc02d007100ee016803a82eb020c0ba4a2580662892074c02f01d103ae01780ea81db00bc07641e1806207820eec03103b903c601780f087ab008c1ea41b7804206da0f1c03103c5077e01881de87b7008c1ed43d780460f5a1eec02307b906d601081b4836300840d841b3804206ca0d7c021035d0556041815497c311445f04af780462bda64dc03702393266220855e992f110434c4c95891210a2649c4030c6926e64dc836719232564647c953191b1e9c4a54c8b8882176c374869298ef28144574c5f888212024dcc953137231dc62f4c89952a2562643c037023d286e0dc8c6c9373254c50d894f137218e44aa894d190b0c2462a4c8182760e5262fca7112a91f0e10c832680c31f0c0304a1b9296286c62f8954989f08c41114c498b42125c26f4b5f8ade252254ac7a11295286e5378c491206286c4a38753189e24c43378669129a253c4a983e916be2a544ac4b5f87d217243a98b5f0f2931b6135875301a231b250dc95310f61fcc50d895906123204641c79f12ad320619e87830f0a0e4c1ca823708c2051c02c4a1b861220dc43d8a1b0a721d7a63fc66f0ec131f62e4894c989f31244818c4f05a20c244aa8307115e0bec63e88e88f6b1ed40004c7d8e661d1c4a5852b0ead2a96552832698f30cf43c14c5185ae1d5a627cc49120631443a98c79115e31ec4aa8c4f0a320b743ab4c7b8ce61d7263cc95318e6255463bc7af129531d634f895098e719cc6354c71806e)))) (q (q (ReplayFast.packedGroup 6 0x392602680510b1e16bc2d8855500ea0de43ca833d049e0caa722c003000a001c72c88170ebe14143ae87f717760ae413d87eb04ea20843ff8e670ad2198433388030fde1cf47228e5b0fe539162828007000a000c2c0853f0f8232f65da881c85732eec0018005000e396440b8e650e5201340288e550f2a11fc65e86e70de601d42d881650b1e304429d84051c8a0ae43ae862305990ae639382b90eb218c2722c727009e01447248e450f061d6461186c6997b000c00280071cb2205c3fb8bbb1cca1ffc7338729009a01444038cbd0b6239a2735c1c10fa532f63fb800700060014403874f1776396440b8e651caa1e5423f87ed04d201d42dc86ef0b02202c3f987770b9a123c65e827310421cfc3914e55800600140038e591caa205a734c7c10b1e125c608853b0a0a0eb43f74e678b2e167440c8e658f2e39561b3836d197b32f47248e549cc718f4730c5c9139b0fa44e64cdf87d2337a72fc6af00292eee0018005000e2eec72ec8171cb339643ff4e5b8c6e1d4c2478007000a000c25a83bd1006198433788070fa60fa41d681c10b2e2d2c30d4e59800e00140018e578f5a005272ac2ff195d394e283848f14092eee0028003000e2eec40c87ff1ca31e9c00a4e4f8dd233d2726c4770ac92eee3948bbb1c9a2b2c179836d14ae29543ca847f1c9e394406f810300ea09241cc4e51803e0074166811704a605c403a4e4f85e6013c026800319a633fc2a182cd073219cc12982669c9b39243c24e4b940a2072724c00500060d3419e82849c8f1ca42988c109c8b32f41a68cae94171d4c5054e438da227325b8c19b16e1390635c86b700b138fe05e82a68d97015402986ca9c7b1d3c2724e358e9e38d271dc3e9186538e61d4846f081938de1a9835500b128ee3c1878106a60d5451d4ab98f061e04304814d157138d61f48e338c961862718c5770b021e143c08345068e117c02c4dfb891e14346fd4e2f873e10325b3cb670f0538b65cb89949c570ca4117832e9c532ebc196824d189d38462e387251c2217aa5a7c73d169d0a362f6871f0519389e18e8779124138963b68e23863a2482710c8870016002441f49df8326277a70fc2ed058d387657584fa9c371cfc19a828e95530bf45544e1982ba03a270bc1d305ee082253dc4d309aa053453d4a359a0628d24f3c5cd13cd33d63938cf49bdf0f346f74e15801600340174e1389fe11ec5504e1187661342707c0c91ae5383603f8079083221d2705c64d11a9382605580f69c0f08d41334e05883a0e7c1eb4df98a2e37e25a7c199169d380e3308a569c03027c25d4ba7804a00a45d3884494e71afc5394dff9b1a066444447d1808a1f42358c3bf0d622dca6feca610f09370e2e98dc29bf702ac25d4df987d2184c38e84de9b9709f46e54df783da07ac114825e8b9f198430441bd8b9e06f430a4df5874237ce22883d69be3372426b4ac58a7619b41e88ac50c15126624884b487c30f8424c4def893e14bc2684ded8ba619ea6f5c4a10b02134a42dc54110b537a622885649bcf1824306866d07a92bfe16f8afe9bcb244445e89751b56259224cc49909bd378e33087609503150454049d18a6a27426f0c46f0915377e2428c389bbb14ec6d74dcf9b9e157a6edc60d10a61a626ecc4af04fe1caa6ebc9a30b9626426eac0c90569374e13e8dd18bc61caa6e7c1610ac937360ed86349b9707541634dc9827a02340604dc7827a135a6e2c02b004a34c44184dc38cc62a326e0c6b50f0d36fe1ef84169b7b1ad430643e589060f9420b4d4584e235126ddc86b00120034005882096bf15e45af4db9893e13526dbc00b0fa536d600588329b671abc51b4db18a6214fc4584daf87a213426d6c3cb09a136ae25385391ac136a624a80a50971369e3af866d0a852f8e2c087810f0a12845f18c369b4b23d436988f69b471e143c186c113f136861de84149b3f260c36989809b3b17543044d9b8ba634fc2008a2c9b3306041104d9795aa275c5694d498a8235226cac48f12d5364e29c8c2e9b2316746b94d8f83b2100c6b74d8d80f201f40f74ba990de218c5d4887e9b17150452a4d8992c635a445d4d878a6a34b26c2c98f0da626326c1c5cb12c5360618582f311512b562c38ad49aff02ac6bec7f71ad21f8a6bdc8b71ad2257a6bcc5411a5935de32885ec9aeb178c10b86949ae7123c271433384da0ccc056828e9ae3056c1cb4d6f801a00240184c39806a10625f1c35114c2285c22f856517c6135a61bc7850f0230dc2b045778b021e143c0823d09422eec61c85770d6a1afc02c813f0292159426b8d6d88ee2f822bbc5810f0a1e0411e84a1177630e42bb814900b2285c2b28be3811a33922bbc23d094216045dd84d309ae14ec22f83d700b20e845f144938af615dc3db4195831e06542494d6b8ad612443d94d698a72345a3d9c51f0f65127624e80009acf14c43ad4d65911a21243de4d63893e14cc6b0c0e309f9357e0df81bd139135763058607047606ba6adc0e30591355635a8d5518621e026acc1c11655355e17989009aab1b042ea8783047208bc30686950d320f2c23c8aec9aa7175435a87810f06181c22e8d51829a163a6a7c1dd002605e45164d4d9a96252c28489369a97141c28789309a9319b43ad4d4786161d926a2c35d0569350e23e84049a8324f43f788771a51) (q (ReplayFast.packedGroup 6 0x39bc66787eb003e336c4098005000e3a1441082d50fc61f6474087e714e20b4400e802106de078c1c68202803f1fac01180d71cde1fdc0018ccf0b2e001c002804d10660ccc246879506de0dc403a85af096232ec725801f003a01443c284bf02360e2c08c4051803e00741c38383022d01360028003000e3a14410826b1cde1fdc02680510f2a0d641b7837100ea16bc50587e31a6a1f642c783870f090cce3f580d70046001400180071d0a2084399874704d6005c39587950b8e0d9c1b783710fda01d42d985af0fee1f043bc8bf481af008c3c9404f81ae138a011c7eb009e0ccc01187e9000e001400187ef10661ffc003800500063a143d5881690070dc45ff4023800e0014001804f06e2008c5ff883a8047001c00280030fd6013c19987ef1066200c407863700460084326864115b5200e002800700061fbc41984db19761ccc16b87470ead1fbe1b88007000a000c3cb85970b6a05940ad87ff0fee1f64427881c8fc319445a747d9803e007418581168c2702ac70d4333809e0ccc26ec3710f2d0cce0038005000616c42da8e58809f1b3c3f5833300e6093c1b786ef0de6184c02780070006001440380150fd6202c2e687d9106619043a88051088e13745448d7c89bb336c320848d0e1a001c002800309ba20dc6578c108fb3123400f8007000a000c0108c850f2e1f4c26e81c1106e304456285310fde38d43fb404f9016013c39287971c8e35fc0038003000a201c3a88015002e1f843ec8813184a39ec40b8e871d0a208439f8837182215dc29885b88fb3001c00280030f52205c74287d91041013e0038003000a201c4058e471afe1b3c027802300a2008473a87510b9a008c003800500060084742860b104218dc3ec8813190a39f23ecc7510e663092309c7eb06661bbc405800700060014379880700a2013c40185e50d8e184c70e87eb0666093c37980070dde01cc40580050bca184c7238d7f0fb1391e00b8007000a000c3b48777102e3a1c3e547d99006001c0018005100e1fac3ec8e47106e128424f85b89c8f1d4439d8c248fb3005c3954613802e123439544dd800e00140018491091e1f62199c7eb009e001403a847f08fa11e423986f10dda078c1118e471afa001c0028003002a201c199880b0d9e013c0288d7f1cfe1b2474284dd10410cce011801d000e001400186370c860cca26ec0070006001440385cd0f2e1d443678007000a000c1ac8e890fce32144198cdb0e660ad4309875701921374282850110753a263a881c11d020aca743c367067a0c9a742c017003e0084741c34d0555336e00b82d105ae336a740c01705a20b4c66dccdb0fd139fe3a885cd0046007400380050006008430786371cf6205c3c18797070a0e0c1018e7d943e1f4a73dc7510b9a005c00f80210ed239ec4098c250e721fa417f82a89cf71d4439687229aff001c002800304e235fc1b387ca9afb01340018d7c9ceb1b243064e598f82125c3fb4e4780ea1bb440580050de2001c001880708f211f423f87eb009e013402888030d8e38746bec7971afa0d9c0994e1d800e0014001879706ce1fb41388777184e1cd439e881714861fa26bfc017000e0014001827104d61f2c3f48337064d35f624687e1000e001400185670f82125c248883b106e3874281853301d132be2828b14802f00140038003002e20cc00a87af0ffd308e124826696df14dc27e4b67832600023f9c30719fd1f7e18c82208fb320ec2d587c0896f073c1b482cc866710ac41242b982ce0584195429382c6045a00bc0170fd20a4c6578007000a000c00a834d102e1eb43ff4293802e0bfc3f442918ea20aca00bc2b9002e1d6c0038003000a14e440e875d1c8e1fcc3938c2310060b440558b6e832b066414940178572136c0038005000612dc401866f0fa62d9c00a8661100e396440b8727004201447238de70d6a202c36885cd1afe1fbc31b87f30e7e09a46be80ab1cea0eec73d827b0fda005c13485690f0a0cc414740178a4602ac39f84b90e7e1f7c3ec801705220ccc0ca4e7b8fd639e60e08e778ea2185273acd7f0fde0ae472387f309b635f42918007000a000c25b88030cde1f4c00a86371bbe1ffa5b3c2df1af912de6bf87ef0c6e000c00280071cb2205c15c8e470fe61cfc26d83bd1afa02ac5b382df0fce19a440385c9096d2d9e6bf87ef0572391c3f983bd0c6e000c00280071cb2205c39f8b670cd2201c2e48e73103a02ac25bc5230bd61a743c08569096d39ce29c8e71861a1d7a5b3cd7f0fde0ae472387f30c6e000c00280071cb2205c3e98199077a1cfc1348b730d3a2d9a6bfc003000a001c15c85350cda19cc3af88030fa6066416882b91c8e1fcc39f84db04d235fc1484e6f8f2a16d42d9836f00e939b63cf801496df1cfc1348007000a000c1848b6e9cd314e46a34b6f96de1f4a733c0ab0e7e0a3a732c3e91c8717347214e5b891e39262868a049c8b0664328828c85730ae45ddcbbb103132f62168de108612eee3ff8007000a000c72842b98fee1ffc0018005000e396440b8e67057209ec3f58e4517761fcc729830b0fc52eee3fb82b904f61fac5dd8003000a001c72c88170ffe399c3948581182214fc3e08505197939163fb82b91776000c00280071cb2205c73287ff1cce1d7c2828e45100e39242c0853b0f821fbc72ac4970759) (ReplayFast.packedGroup 6 0x141c4054ed98e9a172431f8a1e97cb1cec39e8be510f53b5e1d384068b4316841d64cb9879632e22bec6fd0d290eee39b857d077612d276ac0830102011c08f811d0116031268cc2c91a320b32769c73716c53b46330875c9d9f12b43954ecd85de311a3e2c4af0f893b2e0d282aa9d93110c2af4ec7975a284a762c2a9011630aa761c3ab08193b06098832c9d7f1c9c17782c89d7b02c42a34ebb8d5e17aa57cc73515f13ae61d283da9d231cec3278e909d6f04c42b24bd3874a0f5a588c08501062c42593cbd30baa222c593889f16ee226c14f87810bb6223c34085e30d3a1e14042808100ca018c024806716b21e545238bb3070636ec0da81e304062e5c4334bd396b201240258b27113e2ddc44d829f0f021b1c2fa875d17a61e141c187949cdf0e947374eb58b2e2f5a759c39906ce0d5a4f6c09713d93ac608f811d011603c2757c0bd09a538be2178e2f08613ab617382a69d5719943664ea986a2275a753c2f70eb937ce4e18df29d4b0b2c3f382c89d47052c5748ea18022030a74fc21f0d313a6e15482a502923a6a1a0c275054a0cfe19f834100b13a7613b85d905520a94304860b0292117c74dc23d00b13a66140828310593a5e3348a5e9d2b150c01c842a9d27145c1d64e918d3e2bf2746c49f1d193a3e25785ad025a1582746c53109a13a2e25784ad10591276230814d00b1126e24d849c9d130d143c14e8793ae0d543c24e8583a218ba740ca911cfe200c73e4e7f8de6304a73ec86f00160024006882c9cf709e42ed8277195a09cc13a8cf508aa0e841d3863503ba2f1c3664e4d8942393457a4e7790c6002c00680091039390613587530e7a2c3a5e5c729179538e62188e39085938de0a480c09c63239c1d688ea982f1b4447a42b3982e1d4c15982b50382034445c4c1792c2305c48e4e1d88462ba22adc1b90cde222c334888f0b9218dc2ad86cf176639dc437455b8092012c33786c70cd2019403387930f2a0db40f180130306178c0c0869b0ab61caa51dc0850102081c3ac82028007000c51d4e15800638c251ac003146937760018e369b47000c70a4a73800629ca6cbc0031c8127ce00189f29a53000c6944ab980062ae253dc00314f530de0018c369b1f000c6d14d7f8006365a569c00315a535be0018d8e9aab000c6b74be380062f8a68ec0031a39349e0018d548d8b000c362406b800601aa66cc00319b1031e00180c680d3000c034402f800600ba659c003196501b6001806c8063000c0184ced800633b2019c003006532b60018cac9a0b000c6824c31800630c2615c00318552b5e0018ad694c3000c53049f9800627e24fec00313f90166001805893af000c4eb49fb800627ea677c14d02820caa5f4c3e917d1204e6ee881319de349c3948d7f0a7614fc737878509ae052470e4e6f88be0f5a72ec7af00293776001881319de349c39487bf09a2117c1eb8ddd13ae39743c24ddd8e5233bc73784d297b3125c5ec4813800633bc3948813106637744128e4b1076349c35a8829002a1efc5398727006200cc73784d70bfe18c44038e758c863992737c1490f09204e6778d270d7e204c00a4e6b88aa111a72ec23d0e521b1c61d83cd09a2135c29e8e1d85320302677c003002a20fc2c08e1d19de1e9c41789e115962f0c1424e1d9c963872693c7810b121efc6934e4b80061ca47254d278006349a72cc45108891f7e11787de9c9714c46764e47827e04ca113c227047d2bb6116822093c3000c1a6806b15da278417d8267046e1e0a4f0c00315da0d3403587bf15361e0c4f0823708c2099c02c86c7029606ac1564e1b88c21e0a576c34d0f0a000c1a68aed07361efc70d89f3002a01a43c18a7308c21b1c11d82ad02ea043441f8a851c3b1ebc4194aed95da005270dc015069a385c1cd8aed85fe2bb270bc34d028e1e126fec143072d36f60a381749b73050409a4d918bb61b9c31a4aed95da20ca4f0c9e11aff20cc6bec01515db1ebc41f49e180061efc4eb8355002a1ad43fd86bb0d7a1a74018802f006601ac016806d148a20b440c87850b1627e40a5883707b6122c57689df04ea33d436786e7100e1d442e4863913de209421586150ce639aa4efc2a705560c0c0d84819802a20bc3d3883e832f0efc1dc89de8323065c0c889e09027000c3df87a91bfa205a407c36d0fff0bbc16640f581a203d20cac66714ad005e05581948007203c3ff80030f5e1e9c409881905e6005a66dc6e70f29065632b8194995f16b427e4c11880e140a5ffc59909bd01d607382ce802f000c00b836d159601d40b282c880eb000c00b836d15960b1c3ca825300e92eee24b8bba97970b1c165836b01d506560cc81950e3e28e255ac0c915692eee2d084e295b715e46164ac586ee1e52544c4971795213e0ab817480eb11fc03a480b8e9636423fbc6691c2d1fbe2af847f0d251fb637687eb8b5e1e6a3f4c2f101c629f23f3c25103bd1f8e08181748ab7156c22247d986da1e52243c5d51b79119623284868f830ed44f044b1892215cc25c4089814a02221c5c5331b710e1e3ba872286bf08741bc832e866719a43b040d781560652028c1c118d901363368a688047077431a40218e9a0d7c06682b4803f160400ec4a109ad001e39f8d6a8007000c5dd4005823605c40784003800e00140018e5d00461e5406b80030046))) (q (ReplayFast.packedGroup 6 0x2de404287bf0eb62adc2a14085881e018c26d8a59111e2c9c043888b0c162de452d80671aba2d744378a5f07be101400883a903f621ec042848f1866218a52fc08711162c9c31881f318a9296e5938067002605e420286308f7f01240258b27010e222c30388a30d920a7c3c2860b0f7e134426b853f0e56023c14d8e368f7f2c9c03384a5094610143df81790c612966031808711162c9c30388a3112e39d4449406396ee226c31b806310fe021c44588970cc2223c5938a590c1a228c732889294b3021c44588970c020a7c77a48a3810e222c35a8b2c8e2b09ec1bb82c68bdf1674273406380c6225a048c27301c60bac1654083801e030203bc73f170d018e31b8b9d1136021c445866f0cc2136c2098e8d00ee018a040c27318563b140078ea480ef291c5964063911e219c26d840f010602040328063008e019c6dd85ef0e2a09ac3a881c100ee0adc43180c90a72046404880c509fe00442034715910e21bc5d98adc8bdf0b4c5d4455b867a2c42146c087190a222a042c047010a0314041808100c60c3476a8a5b022d0216043888b0cde0214040828c873b02f418082a8851b06ac58b41fb810e222c033829f03f6135c1e587bf080a289a0fdc0871116011c0fd853f099a2f1c06041fb810e222c33280471bc6297c18680c0831f0c343b040978306077203bc751038209ac44384850a5200d40f681eb056e30e420b825b031e0e741f38076810f021c44b8b79053e179c024804b0d9a3bd2043cb79053e1e141988715164e1cac58d81fb010e218c032806300ce225c2f78dbb012e29643af82d1061a3914433409780ce019403188970bde36ec5bc829f0f0a0cc458d81fb0ab6219c0cc8651012e0b4414640978ab601245f588a316f20a7c3c0804b0bce1b1c38a8b270e56021c43180830102018c3af875d022e14e42a080970cf203c45a1c36d19b5156e5f588a316f20a7c3c08715164e1cac043886301060204031830d0ebe1d7408b85390ab6025c0788b2f86da0b1a2f7c71516f22c6c0438863060a2edc55b8ab110f618dc2a08877165e0aa40c685ee965f2de404388631562150443b8bb710f60ef42828715164e1cac24681fb1c012c6e5bc829f0d3a3b6c5ad47158e2a2de4043886315621c5458d809f010e218c5bc8bb710f607ec2828b2e9637021c4318b790e2a0c1413c8ba3010602040318117023e296e29c80f08e2b2fac4518b79053e021c43185e700ca018c02480671b76296c3c0869d1a6a0c2c43d8ed50eba150431b8877077a2dcc4338eeb0e29296e5bc808710c62fac451830b0fb929662618090947705ec0d849eb8a7a134a435c09f0559206e2538a5a8fbb02140418049008e3acc1cd47d783960b1a103c3010a7a02f464341fb810e218c3978be51135021e0438896820f0d9c3ca408793d6041c447863917022e7444d878115361a74083888f0b9203cc5f588a300ca018c0338dbb0e7a2e5c51b85eb10ce063438a81fb05ee021a0fdc5e7010a0204023804b040e28ec3398877077a21ec7748ca30181021e43783b3020e223c59380870102019403381e303f6004c0c1875b0e5614143eb848d10fe1034068842b1c7a0fa443b4715810a02043ae855b0405139600781791855041e5bc810716921f745ae8ef310dd041e40d887714b22fac45184e50dce2d0c04f887b171a21fc247810710d6179c134871517ce2db43158ba3169a2c6a5b6c667164e021c0408065009618c421583db00262db40ee4be7820e21ac40d88770cce2d023eec81b10ee2e3443f87dd16922d744378eef16312d265d18b4896db0bb46524b4989ca206c43b8b8d10fe199c4438a5910f6147c2f3808701020194025886f1dde0344778862b03ba10ac00983da89cb296443d881b10ee2e3443f848f0cce041c43588870a3e2c9c31684e50cce2d1e176875c89cb21bc77780d109c9041e40d88770fba2ddc44d8b8d10fe041c4338b5d10de3bbc779889f81a22cc2083cbeb1146041c3738897113e296443d873b05be06643288b870e3e17b2083ca5910f602ac40d8877110e041c5a1c87b0e76179c043808100962e34333887f16923b842184a5994b22de2598c26b056d296640d8d2f10ed21ce39a8be690372ddc44d88971686206c538886717d6228c042808300ca018c0338cdb0732224c17f8b4f1b75206e5f588a3112e221c1b3887314b22fac4518b7711362ecc4378ef3170201940318067148e29c46dd88670e7a2cc23eeceed10ee2d0c5a34077903601dc3ee80cd019627225a3cb47112d227e5f588a30d3a3b6c5b6889e968f221c7768877090a06e45938ef70c6a0f7c3178529082e1ebc01a8b4711353bde5f588a30bce2e04024804b0dce225c3638ef5910e1eb45ad4b31833228fc598889f06621e12776ceed10de2e8e443889717462fac5d988a29ddb3bb444b888701a221fc5c68ba289cb0f7c1fd84e510fd2c6e5938887171a199c43f86310a262c6a779c2d905ba219c538889a9ddb3bbc0dc88871dda21ec28f8b791de321ec5938b8d0cce21fc318848f16353bbe3a9874710fe2e3444d4eed96ee34bc44d4eeb82fa06d2774c4d909a6128c1eb4ee7876630e2772cd35150a0302651c011094a328a771c01101812ea616f8ba89dc310bc1cf83da9c1f383c08b4edf8b92185276ec2731c3d3b6e35788969017) (q (ReplayFast.packedGroup 6 0x346da4bfb808e16bc2d88bfa9e33011c78c85b50b66002278cc0470b6a16cc0058d0710653c5e3ca8b2d059d3c560238c310d913c4e22f846109ad3c4648481c112fd3c3e3a88ba09e1b12ac074433f808e0cfa785c047146a38fa784c23d04760ab2783c0b905fa3322213c0470cce10ac213854100713c1602389d70d293c0e27d85030a6e03a2780c047068e0d1418b805913f210ec2b14db7808e00346db4b49808e0b2c3188b490c5d3bfe23c84a70ace206c2af8efd82823342778cef11df31ea43d589829de326143d689a89ddb022c074448387ce120c20b4b958c7e172439e8b949aef1c9c3188ccd1a17094c0ee4c1384fe003c52282ed0116329238cc50f07591c262bf8564861f011c7438a430d6a1dfc4eb86bd0282052c18782751dda0cb4155821f05f606c2187c047061e3a1c7778a431de21ad449189d702961dfc34e87170e121c6413b82ab031a06746bb88c88e330c3c7438eef1a1624bc38c8bcd8dde304a38cc047061e3a1c52189d71dde342c49786b51246052c35e877f0d3a1c5c38c87950f26059c77b847714b233d42ed89df055624ac4db818d17991c66023830f1d0e290c4eb858b123624847778d0b125e3bc435a8923123e051c0a586bd0efe1a7437686e71dee249442389190e3224742da879702c61ebc49589df0a6a1ca427e47199df2166477e837f02c61c6277ecef90f2e059477e871991fe1c6445582fd18e2332277ec273059e0aac15381f303bd1c6638c8a049df71a64349824f04413be6282851d0a3e24ac55888aa9def011c0058009001a1f2a77ac6931dea1a5a187c34d061d3bd62f18ef3849a0882187c0470ef23a1c777830f0f06293c4f986bd0296051c778896d0f5e25dc17f839b055a33240ff875c9de324a43bc89749ddf011c2c285871bba27ca743c0471d0e1e02776c047068627cc3c2814b054d35fe0238d7e9dd7011c1e88daf0c0e182c654846104760162774c3090ebd38ce0e08e329dc311d41d384449db719a43174ed781ca0b3a76ac01101d53ace379879a99a305746684e9f8cc618ba748c3f709f539be16e88e29c930dc41b78dba9c8b211c4734e3d8f3e23da70cc48f0a0e137a700c51b096937ee0e682089bf3195c2f54db38db617ca6d4c6db1db1368e17982c69b3728144714d99891e0bcc18588e31c92229a6b2c4430809357e1f485f29aab0fa431e85f29a7b239413888e29a0b114c2234d01924606644644cf98ace157c0a0813299ef014c2ca4cd1812604ca660c0470f2e2d243c94cb98c7a18e449f4ca3808e00246d14b258b922c9260bc8f7182e23ca5afcb5f129615cc4b64c4581ba031408f4beb92a62f9e423893e97cb2e844d24bb78a0e2ece31c83e9077a2f525d4caf70ace157c0a0845d0b292e8e0e782c6973b28144604b8d8ef239025c3c5c916792e060b28b2c96f30df45b64b778b662dc6376879296db1bbc3ca4b5d8a0e2dfa5adc2550df12d66023800b001a002440b4b51881a2d36216842f08ae0f6a5a4c16314492cd62b587b2965f00dc1064b2d84a60a7e023829e964f2bec45e4b238d5e2e5a06bc2df01ad2c0e3308b0295f319fc57c4ac785aa2b1a545c6391515297e3558a5e948f1d2452346f784fe330237ac047027a01622c8c6f500e61bda2c6c58d00aa1642439c7351d75064632788728037006c0c841978036065a58dc0291abd184e1368612962f1d3c6fc4b118e7e37ea581cdc31b352bfe1d28cb895db1d4c6684add900a3592563c75316a12a2e39a8db28d6319443584a5f8e7a2dc23d9c73f0f650f9628783e494b71cfc57f4a5988fe33da529c7531a01291e2e68b3491471c94682489b8b963a42258c7370961225e3a58bba91271cfc6d4488f8bbe33e2445c7731889221e2f18e9e896f0bbc25b487f8bae34f243dc24b1b3121de23a8ed68bf717ec73747df830e1f7a437c17b15d9219e0498e1890c710b423784308fbb011c0058009001a201a2adcac70827011c004800d001632b21d1c04715150a7e0058d54851b255c4d9880b12d10a2e0d7860c810f0be442d4047965a2ddc44d828b05e621bc1858863010e222c023887714a621ec336828d07062d643cb875b0b2e14d472d887e851b2ddc44d829f0f090a2e043888b008e21dc5bb889b03f719b43ae406787a2135a032c2e7165d018e1ae8a828097003c0d28c2a80930a04395404796b22de40318b27008e004400983a30e562ecc14f80490096019445186c91536156c1424065853e1e04596404796f2021c4458c8510ce2ecc437829f00c6103c032804700960f540fd828d0e52025c14580670bfe1e043ee875909a6023c772406780c6012c20783d5010e222c59380671ace182443f8405114618c4449888f0382173471a428d80c6012c20783d516f22c9c146875b09821caa146cb7900c6012c20783d5010e222c64288671a6a218c4438529076618dc6ef889683f7021c44582ff150a2c0c3ae84cd0c060aa2042c49f0e55018e44b8063173a226a031cb27010e222c03186070092012c45186c90c160214209887f00ca019c0fd86f9051a2d6459387930eb61e143ae84eb053a2c8a0fdc08510fe018c0fd8a71164e021c445860b1aba0a2c0bc86310e561efe276875a83f701240258b27010e222c03186071146291c364408580c6103c26d8a59111e) (ReplayFast.packedGroup 6 0x157c219847507ae01647a68423084a134c5b0cb611fa140164c9899d11be2e5447d5001936625a42ce89869ff723844ca899f164623f27fac9ad12ca16744c14fd180e208fc1c4838d06c2327475880c0985f3f8c1b380131fea1764336860307aa3f4402a84510b52221c024848d0f02165c336866f007a19840078ffb185e14147ff90011286400e4b489a51cea2672800c66d0cc2333c7ffc96513323fe45eb4ffd935a266459589a09ff73fcc4a18969133a3a4c4604ff993320fa449f4ff59fc60d9c00983b30c6e2bdc1ec88870cce2fcc7f987811fe930fe3a48c3e97e72fcc4c685cd13153fde7f98ff5935626944c989570d3e3efa7f9cccf135a1e844c14ccf8f3e3fc2617cc2f199e327418580c502353fc63d689889fdf1d9c3b489a69fdb24547f5ce5b11813fa63a78c3e9fa33fa430185d906ce0a0400983d51fa2114444385630b220c8c311818a9fd317641408c5a9fcf259c2ce89849fcb1e1c7e74fe38f023f3a7f0c2a505560c040614fdf8bbe01227eec7350e6e25327edcfdb1fba22bc289894a9fbb141c28688b49fb725744a3851f11613f667ec87530ea225827ecc9050e9e24327ebc3170f0d3f564888fd38f5a24227e8c6030bb20a0400983d508a2115c2b1848106461024312818a9f9f3bc44d589af0f5e261a7e6c74112261d4c4b34fcb80aa015c1ab4ec9895a3b227e4c1ab05f60ab27e3c1bf0dbe18527c3c00b1f0d3f16131836907313f0e4fc834f0b0e1f6c1b0812f1f830e4c1cb82f102e93efe39d85ea9f7b1cbc58a4fbb894239345f085649f7316042508d8f0f021ad4539813f029239342b28be109ad3ede5b184b50922256a227c3c10856113c1d84fb580b20d247ae4dfb833a37ea7d9c45d06913ec6395827704f200ca7d7c5d30c5a18d433281dc9f5b069c1564f4992221ebc4844c418f5e24423a3c0bd07151d0e2e986650c5d1d063a1874718821d0448b8e811e913eae12881dc8e8b16d42d9829e8e871d143a18f388ab7174c2ad4f8b8fc2257a649c5d30cc63baa3a1c74319263e2a7d4c8d30cb6260a7c4c5b50b663ea40ed8f890e4e09f47c886349f13076c1678f8909f2223a7d4c27f0012076c76b4c93959616cc2da8c9301ca09fc004837d1e2d324e3ec8acb0b6616d43798d0719263e9e00a87af1c411d0e3a18fa592fe1ebc4cc4fa38f023e863c2835114e53e7e07182f105993a462978e909f3b05d41cc4f9b8076080a7ccc37d06fe00327cbc4d5195203027cac1cf059926f633583f513793c9e3788f269f270dfc06f82cc9f2310040194f6d81ce3db27c4c075059e3b5c7b68f751f2200ba03ac37f00e93e167c28f889efb100c1b583691ef93e4620086349f171d047c54f8f86c20ca27c6c0e51ee93b365a48ecc833f067c5164f8b935a1ebc4c44f8982ce11fc12a8f87801200344174f8588fe059c12a800a9f070dac1d1827305ce0da465182ca9efb002c7be4f818dd61ba46514f698b6a039c1bf806f187a18ac7b48503095601a27bfc4431df5311e13982e9188d3df62008403001200ca649c1d90bbe002c3788c929ef70034004800b10753d6e13982e91eb539767108009001639726b7c1db1ade140a7bcc34b02e93dde0a580c288cb105423284189eeb177c2ee802e985730ac061805303613dce11982669ee311ec3c94f6f834a0aa27b6c6f10de6328a7b5c1ad1d3618327b4cd070952140a628c63b18a13d9e247874b0e453d9612282669ec711847b183970726051c1858059046205541954f6388c208dc02c8cef0486099a7b0c30907260e54132814700b13d7e1b887949ebb02e41534f5b83a60b2a1a4c34b069201627accc031d1a052422f80589eab3d542b04f5789422bd47aac55f025210ec02c4f538e4a1a6c42b887a9ea312b425788069e9f2adc55885410cf13d362988bc88f870d143e14f4b8ce614ec17b87609e931d0c3a3890c9e8f1ddc3ba891e9e8b1e0c3c08f438b1237727a0c6670eb93cfe0cf860a9a8718bc6a186309e7b16e43cd41a18e5206841a982aa9e771bcc3ca4f3583b2072c33d4cfd9e6a0d4c1aa8cfc9e6b1ca41558f35098e29cc3c34f3992ca3cde3d7895c9e6b1ca405f82aa9e670cec19c80588ab7198c2ad4f31868e0d1402c4f2f8f0a1e041a38a7299fb1c9402c8a7319f93cb61a28c309e570d841634f298e6a1ce447849eb816227aa754c9850ad625da023c0471d511276023849c9d37011c74d4341808e0d0274ac0471d293a760238e9c8007011c0014e15808e385251ac047146937760238ddc94e7011c5394d97808e365a4f9c04713e534a60238d289573011c55c4a7b808e29ea61bc047186d363e0238d8e8aef011c2bb4ad3808e2b4a6b7c0471add2f8e0238be29a3b011c68e4d27808e349a362c0470d89002e023800a8013011c004400d808e0032683c0471a0d30c60238c309587011c5614ad7808e2b5a575c04715d529860238a6093f3011c4fc4a2b808e28aa01cc047007100ee023803a944b011c5124059808e01624ebc04713ad27ee02389fa9b730cb4193815f1b713c9e1fc86329e4b011c14f8009001a002c01986329e47011c2c1857f00b13c8639484a3094a0aa40ce802e9e3f02f40a281471c7e1ca42694f0b85d63c2a5b2c5cb16c93c762eb85d910653c6e0238ddd0f0608ec1554db5808e))))) (q (q (q (ReplayFast.packedGroup 6 0x356446f4ff193663fc44d6508b925e269c4ac88fd133e25ac48b826d207d422684489570e7e23ea844c7390e6e23a2820c8eb11ca238c47a88e9208223ca843c50309f614e44335085855a40642b24e6d9cda4072841c6fb082536966d288fca0fb1074804507788a20e841ea4e6d95f2047483b84a107a20f4c7dd901f20320dbc1b68af90c0617dc08e8e6d0e5616bc3c8809908260a141a482ad1f920bfc33d507786de0db480f85f720fa41da840c98312fe26044848fef11a541fe1a482aaa0fb33cc24684ad095e3fa4745881710521f2c41b82710e6e41ec3308c270fb941ee6da90798f56388283bd01f076639b42d785ab001a00245ac8e211ef620dc769c5070af23b4a83ac23f00b141ce398872d12ad40f64a889471262253c73a8952a03f01c45f0901a9cdb1cac2b0855f013241ba57cc11d15f21284819901f1f7604c418b83210f0e41bc2af836306ce39b481e8cd89cdb16a47c3800d1cda2d62838c9151286267446f8e35838238d2837cbe1074201b280fc781203e4072834c27305513ca679490689a033404472506d922e0b5c47e506b8db61e3a834c9930e7a23ea833c5a9001a00246765065883a418e1cf8404a03f2be408e83b30c6e3eec0af901f0b5e0dbc006800916b220a43fd86a70e6a338282ac18d198e2fcc82a90610e6a17aa830c939131a262c73a895ea0ab26845b2898ea03f2be47dd815f203212842af84510742407a57cc78115f2047482a901c804719a4011505f8012005282ec51b12b9416e40b882f9cda20ba82cc3210e55415e3ce8db4a0ab3f7457b901b076618dc826800d00122d6441487fb0d4e338a7f7c1c113cd2be657c8af7023a40ec2b28131064240f40354af9823a3fbc3c08af8a0a71e944c1505184e62b22827c9ad13121ebc4d84af995ee406c4ed8637203a2bdc82683b319622be2826c5af0abe3fa625684af00d92be67f485650ac6003400483a316b21c943c888290ff618d457c4cb1801a002465883da832326544ac89a7128a26cc4d685cb03213fbe3c08feea0971cec3988990a09341243b9876f124d41264978777134d410e3a0904313613fbe57b811d207615942af8fef2039411e4d5904591be1f8447d5019811a4062821c74b12cd40f61d2872a9fdf33cc0378fef207618dc1be85ab1f9e199c81e4cf399e624b43bb89a4a07b3f7481e892d134a255c4ce891512d24106138903f891e309a81ecbf30766331c5cc903d074a01aa81ecfd90e5609a42f5895f167a253281dc4ad095e01aa818c959128a267c421896aa03b3fcc4d989ab0f4e261a7f7c3d907ba004465849db883a0e7c1ec411d93b6047480e90331fdd40be81089170ea2267a4edc11d203a40cc0058247049a095481785d90c061a548188be11f76276c09f813b0f0e3f3c3ac839aa073266446d8911117a01444b25035a06a1cb439c88f8a06f13c42025035935e1ccc47d503382ce057c57a42bd857a1d7a818c4a1001e134c80c8fbaa057331c8158992a05f40bc2f19024a05f01bc80e84a10026003c7dd81332032015480fd01307ad407608e8013203a407c2ec8603205a40bc005812f02ce158c5f0843b043e0f5434a86630df940be14082510436062a816c37906f6002a80fd01d023a2bdc80f81671fdd40ae4d2869f135540a672d88bea04f1c943c383170ac9407e2b1812f1fdf0d8c0054db39fde36ca80ec11d203a407c3368fe2a04b09541268694a0471cb439b8954a03f047400983db15ee406c02a800f0266158c80f8565094e16fa6d9cdb3136540863a4874d1219407e1b7800a9fbb3f744c9873b12ad407600983d907aa1764301805508a2276e4ed901b82ce057c2b149db801e002c1d18133049a1594394818a884b0dfc1be800a823b109408e89db084601c4250800f1c9a134c80cc13d0265276e21289db023a406c80c4f359e6a23da80dc4a100e201cc1c085d904fa1caa80cc071084a0474009800f07ae01540998e4ca02f23bc80ac7a111f9276e08e84a113b5404e21184d2a00709b45534f3591e623ac47a8e7511cd10ce31a81830e55047600990030bb2180c79a84331bce3f8a062c11b023a050c06250078e82401c4b3501192a6123c4b2500d92a217344a74f119e22234a804c4a709f53cd680186030bb2109403980710026003c8048381201a3cd46f380550266158c2d4847f0d261e043368fe59fe63fe279ac425200601c403990090702180c2ec8fe508fe1a4c79a83cf1f9e29843c3500f8692402e17382a49e6b09f400983d51e6a402a7f2c071001e158c099813f1fc9403613e86030bb201cc0098c8b0cc607641ea900b8316015c1125009a006180c2ec842500e2004c0078fe90266015409f87871bce3f3a803c7410e9e266a801c42500e601c4009800f07b62bdc1ec8055084604cc7f4838114aa3f8a7f4c5af0ac530fe7f48c3f12d53f461b38b609b671d9c3b789a4985f0bf471f4b658e6a2d925b0cc2f16c226bc3d28986985f26244d887ab13652d863ce87a113092aa61558aa9018510961408c2f0942284c1408fe3185e128450a8e4d062e1e1c094832306ce003c7e885a908ee221c6d98423084a0f342698b6100b136ce31b8db31ff3250c80189aa9b67333c4d689991342263c4b28ff9187e36ca7e8c2811fc630bc2508e4d062e04a41918013001e) (ReplayFast.packedGroup 6 0x2ba470e907c844f031c113903d95ae4072813c8e111fa296c4614fe58f66230a64cc0c717ab2b5c5b04b63935227663d38984844f031c11383cb078a0e7c009801113b2059c08e85510c0617dc22e8569076616ac3c885af0e563e641d182850c6a000c2ca814b029a0ab47e78305207a3f6c7fc873716c60e264ae82c18f5a2592113c9d9023a154406385f719320f442648581044e0e243308fe502ce16a43958407058213fa1c4c227023a2f5464c4227823a326479185810992031c4ec81670c0616bc7e7875f06de0e0c1c4800b044d404e2d4800a93ef09dc13c8cec93b304744ec8011095a27da807c2ab054a0bac0614ff781860bf41524eb98296053415549d9823a32644ec8de8870301c41c04e6d85d241a24ecc11d1932160c06384a10bee1f2c3958bf70ace27645f04d7586923f2264cc0c70c0617dc08e845d1bce325e56b8fce884309cc80743178e622d8a109c271184d031e08e83170842059c2a98213018e270c5c7c47f0019031e18b811d0842154c1098167192e3c8c62f8581076618dc80e858102ce1e442d780c700122d642e38b8e992f11745718eb9002629640064421823a3fdc2c084212039317e10b800b0bc6325a210c11d062e32647fb83c31e461604210845d1c0a0ecc31b837106de317c33390270dda002c8094c5f98be1bb47c24c5f98be35d45ac80091cd940ce2c08fcea04f317c6ba901396b200243ee80150ff617244394ff795ee2b8c00884ad105d3e165ac800920f5326622e8c9907b927561a482a6862f275408e83171bd3160480e4c99894237d41eb8011105d2f562c08b60870301cc1c049d5823a0c5c2c083b30c6e27540b387910b5616bc83283a315f20dbc006800916b2002c5c7c7fb10e6005257cc5c70c6a2fca4eac317094204744ea801113ef0e8441749d5862e12843e5811d0b02160c22e83d7068e27547e786670f2611e42b38b99026527ae4c3851112d127563e58be1001220be18a85668f9701c40af8be10acd0d1e12a8792862f2b4c18b42c1858235a457943178766047422e8af715c60f7418b8637068e199c5f98ff6868f2d8418bc011062a12b42b381670b5e0dbc00643158282057c099411d823a2be43e583170bee409418a89d50796128481989eb068e423c0368b610cc21bf4417869493d712841a3879113ee1a521a3c4a115ea0c8455543159b820d141a3831500b2114434c49d5862e2f544ea866d16c127564ea87cb15f20c5c2fb902517aa41dc64c847f171e2d824eacbd515f20c5c2fb86030f963b244ea843b1bce2d82417c31f15551d9e19f82aa862f1f2c80984a10ece1e1c1a28347062e37a402c476797aa404c81987cb105e27ac8478af9023a1d9c1e1905a8ecf40cc2cb84a106b237d464c85650d9e11fc7c2832316b21d9c34c85db0fba1d243c74bd586ce1f2a4f5c82f202640cc25087cb15f20474039825506f20dcc5ea8c991bea108c20e89eb09a63bb452485be9ff73fec4d6482fa02640cc3e58af9023a3b243e28af500d61fec03683170f0e2d64417811d15f21f2c3e28ec900d601b48198af5062e1e1c5ac86371d9201ac819806d006200cc6c887dd0b921cd41d98ebb0029404e3e58af9023a2bdc80d8eb713aa2f5464c87911f0a11fc0069013204e1a6418a8786a0270f64036881720ae400e33386fc99331a4c34b8725064615925eac255138601aa4eac55f0ac61c9419186988f971e044ea9013079604741e8903315f217dc81283b30c060f4c3e58a590012205c7f9901320662be44ea85f7204a04741d9860307960f441e987cb14b200244128033074618dc2d58d91107638843ee83e90a1e2f5400a47cb894240941ac863715ea157c64c8121203204cc22087cb09a604fc2828787102e1db48338381146a400c6dd50679932209401780310066157c220881b1b2220ec3ee801507d22f54710501395f227542fb9025023a404c0b38a59001a0024658866d002a419c3c08b58a0cf059c00487a91b69407e2539066a0272be44ea85f7204a04747648cb10cda404c64c87811de932662578c990011404e0af8069095e158277ac8171cdb20cc6f9c7a9002932c683b8e6d07a927563c0901f023a2be46589033094241d44ea80110012393423f9019202637ca4ead01f023a2be4658903313aa128477a84230786419c66c4ef59bea1594099805500a62f4c77d49d5a03e047457c8cb1206612844ea8b59023a2be46589033203e12844ea800d00121fec77b90750f2237cc2118ef5106619cc3af87d305a228fc17f8dba9deb003483c4df39be63bd41eb50758942157c2b08df52032404a80fc11d15f232c481984a100e6095410989c31be601ac211841d09a640640458af514920dbc2df4fd18e661cbc4784cb195ee406c1098cb11fd2157c52c847f1d723bd602b8ef499632bdc658800d0aca0f6c3928e6d80ae3bea109c25504263bd257cc78115f239b42fb8fd1094241647dd4fd1823a2be43018e6d20ea407c31b8fd10cc219bc3369077212a407284bd02f105a20a400a87d31fde201a84aceb706ee413473e800d0fba36dc414801521271d447f74fd19fa239b2848c7c520de157a83ac073049a091c81d8be11d6e1594035831702520f2483a508f801211dc75bc4af1d6d39b63c08e6c946b09cc1738a35054942364d28915133a)) (q (ReplayFast.packedGroup 6 0x128426980b71d5e09d462e85af0e5636547088825107e201c40e883b105a43a629483e914a5384654e8637110e3fe481590610e6a3842830d061131d425605f8aa904ea0f3419f8059064e1cac10a82190bc92aa613a8de893b709d419b8c2e88a3014413a809508a21174571833f0c062ebc75c813115511146028809508a2276c21183d91d6e0f5402a86031551276e028809508a23adc54e83b3212a0f6c4ed8055171e43a482d8c9915b543a619b8275064e05ec86c4adb9fba20dc40b883f15b620ea84ac0510c0632745c74d9594f20bb46ca9094a1cf240c39b891499430fa46504aa984ea0cdc5544cb18d2642b437e4b8f80a22a747e7445184ea114457b833f0c060c9c5d7876702621bd410c821520dd01466588b8f00a14396463890b11c61f8448750dd9b2a03aa66ec07319b942c60ed82c6a11b42d47524cb180a23ee402890b10cda2ba43c04c5f918a287c471441da11a26ca028d01d2162025420e80510cc2199c6fa83d707b2015422e84a117ee1cac30e8794883b42c42bb87810f06117457189f9047217dc6f34051812a42c41d986371962317c86e8423083a19cc64c875f1a6a0b4417f82f321ca267446f896911f6245402888c0a1cb3404872898b11ae28fc47950e5a1ca236c4b288f71222014445e50e58f5a25f446988ef0d5e2dca871c8db21c328fc47b50dd894237d41eb905900aa1c242d885af19ca1b6c5b68b989a03248c6808925151624a286dc27305da41a4395817f1949317e8588cb1094202542fb86030cde19b41e9872b1a6a1e5c3ca85b10b5616bc86d8c5f14aa4374791855321c23fe47e5d0390f5a25fc3d6893712ba39d44c04c5f98be1d647e58bf71902159281cd03911ed4386856821700120a1286fc93d1fde232a86ec4a109a6426404787eb050a1bbc00550db950a0bfc1a484cd05593f2e3ac87970f2a1fac2d885af0dde4354004800b050932c604a90b119620f6c1ec805500ae108c3398a850f2e1e547e585b118460e4c1cb830b02e9417659188e8996342c404a85f70c0619b46f38ae920ee01545fb872b0f2e1e542d885af20e632c437c4d4d9a9a24cc82e8946a17742ec4b450d985560a9418280c297ef1ca42b28dcf17ed42c664b90b0a1af0bc467f8aca98bb326462e847d080d2f764ce89691356261c5ee8942a1ab0a7c65182cca1a711ec20350c5895e4312049c093005d298e2538a62a1a324b44908579123536560b28d949fcf3f9c4d850cf82ba140a6cac15d0ac51fbe6ca895884c311043f7423f84c208fa3ffc02f00621ffa174c27305d20a92866cb2d05992f862b085650b5e2f82865c961140a22e2864c963218f281445d50c58e520b3c14f90bf0061320609f8c80a1870fa471950c192020eb448650bf8e52075416750bd9302279c4bf50738e5233ec81d4dfd829237f2811d02320e626ba85dc95d0af2251a658d077196242b400547eb97c2428c3f550b984e2244a85bc413111e32b285ac08b005d42ce397894ca1632e3c7e750af85f60aa2856c693049e1a62171c2d705c622a275dc5c91d7542ae37981d10c6942a60d382a4a14f1e7c48850a584c60e4a08ec11d1f7641ec26950a388f22f82850c11d1f76134c2d89018a13f264439e88f8a13b0e5c1c982fd1b79426e27f808b19d9085e2f182170d313b6676c8e7ca133157c83d8564a12f25a44ce8d3d875a250a603cc071a79425616482c7005e0754651507d86ba240a6f5cfbb1bd641ee0b09018a0cf261445f851f12a9329e496835d1229001608f8ca7000941666fa83d708ba157a5eac19911f52e3e3c0882f8b022b8a36dc0090265089e0aa8396823b157c83a807117c1031e06386d70da6265a063c9990db6268204ac095018e2e3c25687cb074a0e8408e882f0b02089c80e4ba985fe0a9a417c095018e2e3c25687cb074a0e8408e845d044e20bc0298c790b2920be4fc901c844f12b48339058818f031c04a811d08ba20bc11385f70c0619846f38f2306ce2f52417c11d08ba031c04a8637044e17dc30186610cde379c250836713c61cac1418281212d089e08e845d012a0f6c2c083672039031e04a811d105e089c063482f812a20bc5c7811d20662ea25c7c3a5074212b434c902513860c8c2b38167171d2ea65698ba8a0f33a244fc4ba9812a20bc25687cb17522d84833c3790b5e003282cd0590acd402648582d711e1387610c8698905f04744178581018f031c5b047cb82ce1f2a6c1cd8312bd37a62fb872a993316ac804476784ea1d9a417c11d018e20ba5ead02504321a5434c84410df920be5ea8ae2862f058c651422793f20d146c740c786ce025608e845d018e17dc3018227204a025418b882f1bd2379a18bc013062e29640b3800c98bf132470e482f9932025611380c70bee4094301811d08ba419c18b80951bce12842c184c91e461cac1b68a8506e2317c41750678aa61e443494f85854a0ab413c80c2812b0474113831720660252417c28517ee29d40044317895a20ba04ac095136a089c06385f7204a04742b483b31f0a12bc2ab86930dda0dc400583169f0b409422e837115ae16540a0856708823e12832c7ab16b10c5e7bd8db5062e20da82bc72b0b7609e40344095844e031c2fb9025023a129c395882f20ae132479184fd02c6025462f802e905f0044221882ea0af) (q (ReplayFast.packedGroup 6 0xb6415b51038baa2fb2653c4a1017e440a58dc0a11635281e48a8ca7140d0c4619a826d0621443e2ff8050a21b3ccc7c7510b867208c419351099c22244a7c7c27b1f1d441e7918af4a20b0c8421e85669d830a0c7604cb1895a110c1d8869308fa32c2881cf2309ad440609887c51c560ca42b38f23029a114c2ca50ff8372279a87ac85321ea06ba7dac2fd1f6936d60048db49d3309ec74c50fd90ee140a608c00d1946304287dc4d109ae02f42a350f99c563c8a12fc0610f92097a67bc43d00192c6602b8cf68a432c6428e8520975f2ebc196824d044543de169826b00ed43d611c832a9be72d646f98db4a1e712b4006812f0acd43c6467896112c624140e08c1ea1df01ac37c50eb8e82266c3a88912a143252c2428930a07f252c4c0903f1211401646681c11205025660f861b07d224f2028c051012a1e5c11f413b834e0aa2028c13b08ba40140288095047e43ac1ee8673214143ae11f80950276401422e80510cde428656990a0a16725744778b11116942862ca8053028e0534801423f95a64072028d0050276117404a8581047e01442d5901c847f198433383d71fc64072028c13b1e46160c26490050aaa117404a875f047e34d41848cff0cf20f0c02890551e6608ac1cb508f845e1a627fec8db133224440e08ffca10b26ac39a898ea0ab3ccc19550538d3e2e5a825c8cd12a225343f088e8900f38c44794551927a265c5bf8950847f04ec7918095200a15542a886611bd20f2c028823f050620fc00a883b211e201a807cc0511d21cec478500595a63f3a7f1c5af0b623cec0064f5584ca1fce53083970fe60e4a3d1c7a320a528761a28a1c9d7709cc807433fa09642cc4aa423f85020854197413b867e004425683a1074a08fc09d855e97fb3aec47d423f8f0e15946e7872b0636391a09dc33f07420e941308fe3095a004404a823f203a2f842d785b119ca391c006805302762ff47aa867320070e5c7cdcc230f293d565f08ce500aa16ac2d885af076618dc1ee90a10a0a14fc3ac803b0f2a3cec59682490cf22f7482a820297fb16c42568be10022339402a83a10026180c6f48f5505e62ff27aac28505fe0d248424f5185fe0a926cac5a90b5a003256dc47f0df508fe19f83a1074a09847f184ad012a0ecc31b85651b9e04a480e85af0b5600346ca8e8b1e7640ac7948bf315b608fc3398d4d17ba17ac772c97d0f5a263a75dc95711be264c06b88c0847f365400981b30cf20f0411f4adb87860f1c69a86791e66055456d4e8b84ea0cdc17f8243864e090c1c94d958c060f2411fcf33047e01625fecc8119c92d966fe8ee4963324c4293894a95b7098c1cb4acd940a22d2500c903163222ba11fc211047d15760cc8b648a43148449b43d983ba2bda130c4ad1b9e0984856800c867f02543c0833f0f2e407219fc0511fc61e0456d833f012a0ecc2cb855d1ada3adc6e78a010b5e16ac3ca8b2d159a0a0450a800b1bd2086c193872b1e6605fc1ec84230ce60f343af8a55061640145d287ad11de234c4bf8b2312f92e964c185f792ca254c4888e5311790f662fb83d8959b205c72b883e94031e0480e45f78cf234d413183091f3515f648789631cb622ea2aec09500a23a2c2ae8fe3067e0ecc31b857d174a16ac6ca883f100e20ec00a8821102e423c39c8ebb0ff515f604a80511d163d442fb809500a23a2c7f18adb08ee2ff46fa86670afa1caa2fbc09500a23a2c7f18adb0bee1984130857d155515767f18adb00a2025463287870aba1f142af8f5500d601b410c8aa50f2e1bf480186611be9157604a805118ca3f8c56d833f0aba2e942d58d95107e201c41d80151042205c84790eb0aca2b343938a01064d43b61928698a1d71fec6fa867316461f4a847c3b30c6e19b45ef88248abb02540288c650aba3d4675b905a959b2b3434c455d8aba0ca4141905a9d17221c2ae845097fb1c9c2ae8bfc98cb0a04632457d85060c64035857c88a30a042284d958b620a0c098835f211d31a6097832e98bb0a0c3954ba5812a336a57bc47b08fe18d256dc051067e0ecc25084af1fc631745d283d915ee19cc56d888718d12b6e3c08ada99c709ac48887e1118d31a641087fb1ea22e543e94adba03a3f8c2508ba507b219cc1ed805718ba0cfc04a83b30f0206dc25084af094e1ca43928ce315b52e962508fe318ba12bc25387290e4a014404a86370cde19b483b8c69110e1a4c0188825005e3d4441d87d30d9e0b3c1f4874f174a3a2a634c7811fc6128462e866d012a18dc6348d952039425648b8e1184d6309a6cac6030e521c94671c7970f2a16bc67d86f898d312bc25388251ea220ec00a8e6510513176330866707b12f565ea88de971f01ac036806921052aa64d586d313651d9e860890488a3087c197433f80a2025413a8451155211742678f23067e31a43b34aa988a212840288275012a18dc5c78aa918ba108c26685310eb237d41eb905905521cac75b8dcf00ae05fc0d8882500d61fec036883b19b219a43ee874f0f2a0fa436785f298bb014422884a115522a7413a83b30c6e134c05b8c5d0e56285400a85db0ff6205c357873519c5317622884a109a602dc7578051171e2aa413a8095212a37d41eb90590e1231746ca8e1119b136562d484071b2a219c27f4e11971e014422884a1179e05fc64e4c5d8b2e) (ReplayFast.packedGroup 6 0x4ce50f82dd05da05fc887866f075e128413982ed1ed63c8c268853f223a3a3465380590aae069430684550265155e13982ed1d4a3b2407543af8bf217d4846417f84e60b741768a1f0942407488a872b1b6e1b0c5838051194e0ebc2f2818502fe291470f906906fe02f407543af84e61cac8c483af1f32155c53c4db78f2e1e4c5bc86ed1b6d3b26139806f06d6077c70f4a1f85ba2fac336901d143e355477e8ff8943f40745f5919b1d923bf404ac2dd0cda18dc3378fd90f261b3c50f8389012a3f540e090df22ef39d446c4cb192a232c44984ec997d617548cd901d05ba19b48bb84a71afa3b2439585391f62415c579881aa2ef407416e8beb0cda443c82f87930dde1bb420586e50f5a1e5c1b88e20a0bf2bac3cb87930dca0dc41b786ed2077002c82f4cb19cea251a50fc9a10b9a287a584cb091d49012e13b804a97a317543068cb1035a069477d844122ee40ec5e8806aa2ef1bf48bb4beb97d6407488ac4a705ba445433991698f2e3bf43c9916916ee09546085115894e0b7433c8535222a469666084faa34742d465251a1877a25128cecd59122136de1bf8b2d194629125f5cfdd17d624b44ab8969091e36dc80e8cf3134a2b2c109891497bb261c4b4850712860ef45ee4db797d640746aac7970f261bb48c14beba33a3b9416e91a10ce640746db902b17d62b2c3c98fd90d9e1eb449b8d5512b9468680e8db719e618dc5f98fdd15961e4c7ec86cf143e1eb44ae890904e240fa50fc8db143e24428cfc94b1cbf1eb44a94db785ba36dc339901d1cbe3b928b8c00922e1397e3cb879306de0dc437680090016003472f8825108e20da8cec9290f5a24826dbcee50b9240748cd8fd90c6e1e5c3c9836f06e21b3c37680091cfa287c6db519b959640728ccc78b2039465e3b98722800b02f4182853f000928e62988d7c90d70ef451c886b097544de89b82a4a1bb05e401850c391a6257486189089afb129c6be84fc946b0bb42dd827321b61cac75285e1216904ce69b8a350afe158c86e813302be29e28c7c97f133e1e844ce51738f4224da83ec7a112b13e9600880e89e6f41f448d4d7d89f621dc2ab42dd85ba2e1e6bf8fce962b0dc40058009001a35f233bc271170d0b767e7867505ba2b5c33b46758942160461b42dd9f9e2d8c31b86750ce23bf45f9833f1932401c16e892b134625544b38777091e2b2c8b942dd9dfa463c7d28acb1e922c5479b82dca31f24a43d78920962b463c3bb8b14a31f26843d78980962b2fcc16e87af232d0b764c78b1518a20b7447b88bd231e2a6a8cbc271167a252a33acfcf15ae19d277ec7931dfa1e5a8a5c6bf2295457e7bf915ea32b0b4c47c4efd9dfe2d6a2abc55f1dfa159a10bc9f90aae1af410b519386de0dc46da513da00e44f20d1c6c1034618328c8c479088d282e4b18a0b117539b60d58e6ca1df12bc2568fe921dd463e01b9148a31b25843688964a31730ec3c3518980e2004421e81330acd447e88f912a889b242448188e30f6622a2225c44b0899461e17580eaa23711f423c83b100d93dfe038806f0df13bfe23e8efe9d933b2458c84431d92446c7bf51778baa45dc34a4e5f8012002c72f87faa30b0bec0ce82ac93ab0bec4ea518386de0dc45ac518184ca0e428bfc05508c22d5a8bec95712d22dac47d510186f601a42579100a2f7114c2b35179929e401450043118eda0c42785c2731e15406657a801d02be40628bbc86f0c1930be2208c2ea2eb2e5c46e5173938a244a896c88d225a21d28b8c00b001a1fea8b7d16f127143e62aa90f8a2df262c4a68b7f12bd45b64a789471abe24c28b5c37d0f29326628289b51932129c2d58cc109f945a62d5816302be159c88a90fca2cf0c1c1cc516586f21b140355075a0ea458e25085612032135a130c5e108860982653c053194d45862d58792a2bf0dc42d887988dcb12b4372515d81ba00ba5b1d04f0f462d8a8adca05122545662c084a10f0a1e041a18ddd08be11548abd0990039065e2e48196a2ab275c2c3915393f61e120cbca37032e17aa292c52b0a4a252a8a8c9f904ca0e4a8a7c13100d9453616b8910a29716143c0514985f60d342c289f9034e09948998421054a09dc0f1914784a20e4a7c2c2fb069a16044fc8587034e3e12777ceef1d0d30be42b8f5693ef14dc3a38c2f078627da7d9c79f130530be3a38eaf1f6630ba8a2c143028a0a9a641cc8312a5450e4b2879f12d13abe29e8eaea2832e5c470513f85020cb26b8c1671ae144f659e8966a2771a745cb4b578abe2d5c2b15139891e240a89bc18d147144d60068e20a2670bec0d38202a2632c1c62e512f924209b447747d784fa1f5a896c07f00f221f41f48416a2571284268512980da111a435c18d10d53dfe00985e11efd20fe41b8579107d449e6ee87848d8b178c14086c4a24b221c632843b1e65440614191009eaf3c8c7ab5123994e0162890c0091b6d388e6ee878694671dcc71146e58bc228ca0dfc1bf0dca3b7a226c44d0bd5186601580290c3128ee1168a3aa23f007429e8dc89ed7015c7b5511d816e00726e0d11d035a27e46e0511d84721ad42ea81a51bba10ec77d511b8ace05046cb511981b600ba846c2730c1a0aa42eb85d921193a6e30086b71d35445e05c82aca22b140c20f84fc9be3441c7918df0a22723a416b8902a223)))) (q (q (ReplayFast.packedGroup 6 0x35fc16e80950eb630443ae87970f262d6c7bf8ad715a60c241858aeb070611cc23c917f0072150c3c2842b22e60c5441784ad0acd0b765b482f305ba3bf4185830905fe0b44817918f180e2dd450389b296eb301c80b8c89204e0cd45ba5027a02e409c3d088b514b6234a77ec0950eb630463c98efd0f2e2ddc3778c109d3b3a74325864311b53a7649f86451195360658881ab1aab0834104826303c52c460d28e9c907f070488842dd812a292c04a8a57180e422416e899d12ae25a448a848f203a35546798c2713490b7680e82dd012a1e5c3c9875b0eba3214575836f06e20c2c2a18b110dda20fa588c30b00721b3c6038fd9211233cc37c904108e610ac1d98b1117d725844b288cf0c8a2faa588c30b05a245e42478b111b0243f645d8c271171438e2a08d4696eb2dd4490507d86161d7241fc00d1c923dec00580091cee20fc5b588369ccf0b54733505b9a3e150a7d9c1a51459357e83b8d01a15a21bc34c4bd5828e05a200bc2df002d0b7604a82dd15961e4c3678d01125a26744ab89931aaa26ac48a85c90c721d743ad8bdd1dfa09c416882ff061223046af8bd500ed34065b482d105fe0c246808ee521c61eb4357897f11de2e5c4694f85929a23a451f88cc97bb26744d586390a7215045ee4c11894e14d4608815f02c643f42b34e45930e3ecc4c44ae38472016216ec2dd16d20b4418482f306162b8c4c3897d124223bc51f88d295c7301c57140c3811a04f40614da984d21c844fa82a6940f281c46f4a1f932a23844618a1f122d2ff64be898911a626046d4890896d302543ae4ae397fa2b8c5b48b758f4224ba5b4c7a116d2405c4ca8b7511c1387e4a58c05a33623ba5b4c335202d2b8e83e895690ef0c2c2a1875a85bb292c04ac2dd012a15dc43b8ad701292ab648e8aad123121de16e8ae310ee19cc70f8d4d20b602543cb87930d9e18dc5658ad3061235fc1b88fd90d3a1d7c5f98b5b0a8611e47c2917f0ad227e43bf917304ca08ec18a839b0ace04542468203037239146028615129e262c5b4893a9c8b23cc4748e4511e12f9e5f38998a33725745b588b4827704ec47b518991ca1f8449351739732406a571c67910ee025416e87970f262b4c5758ad51afe0dc45ad847908e63e144fc877f046e45a43ac830b007210a457184ad231145a63af839b0a8205d280dc011095e46442b34f858f2e1e0461d901a9bcb16144fc8ddd04761e0a43bc09515ae21da6d5c0e51d4935f6498873f11cd21de6d5809505ba3e146f2867310ee35f43ac8539007627e42c28ad314c2099411d9151040644561cd838102b20e8a735cad31afe39aa843c8fd11c2035c4614f859b56416c603809505ba18dc6f2867320be3e14603905f22e6452282fc929135a26644a9898f0ee6172439d90869bcb416c04a911520bd36ae16e9169012a37942538dab186e45de4fc85870b0a0bdc530826522a20e6c1b581749bcb37948a482dd22d219cc6f28f85012a18dc8b9c5c9187e35fc2ab917312d62ab44a251738f4e24dc730895ca2d3379482d8095222b44548a4c995223b1e9c4be51159afe437c3d388fd21e323843f089a6a1bf234c47787e11301423664689589bcb416c16e905f0ce6254c4c788f71332172439d8929135a1dcc136893f05ba0abc04a854b210e136c2538de5015630dc2b48b84a10f26b47b38964a0bf417c4cc50818a6a295282fd05b012a263c47b88db172e1a74569505b812a0b74088905a9f0b267c558c7a712fd04461818ad315363e148a489f915620444784501ba0362d5a82dc2dd012a3ff656982ff15aa0d3454d89f91e9e08ec7848ffd05490ebe33782ed075e2fb27fec08f0185025604a8fef933a3b264cc8e218f5a25fa650c8cb22ee233a5f5cfd921e12f964638ac7114904ce16982df1151025616e81330cda407470f863723363f6404a89ab128625a41f48d5517c9025616e81330cda407470f919b221e025482f87ad0f2e1e4c575836f06e21bb43728e2096970704650413385ba2fac0998a2f1e9a330480e413385ba18dc5a58673203a04cc4d588df12d21d3c56589151aaa3fbc4d24d5f9fb2317a5a5c133128625a43a789930c6e357c5a5901c82673b2416e8beb203a04cc8cd8ffd20b31eb44ae4ffd8f5a1e5c69a890911de0d647b5cac711693b2616e8beb203a04cc4b288f71596244469a8797117a0d645634e1f894e45a26dbcb97119921de25385610abe21dc8434be792a62f9c4c74ca784a2078a5e8c9ab0dae26ca51ec4610d9928e64a988db131e244445e88f7143f06640558a3c8bf323f420ec95912d605fe5b588c2827725944a98b6b117904ce50f813b221e04cc70f82dd05fe287c791813b05ba06b42bf8a3882670b7450f813b221e329c0bf8637026619bc7fe841d205e1eb4840417fa21e365c5e8413b943e0b742fc8673060604ec0bf8db71c3f40643cb4db7943e17e416e83030afe3c8c0d38a398ebe0d2426582ac82ff12840bf413b85ba17e418186730266287c31b902f027629ac5f98ff91472031c8b98aad228528e64d6894512d6155c556413b85ba0c0c33984a1027605fe6fa905900a2157c1e386cd099e3c2209dc2dd0ce628e418184a1194e36dc0bf911d04f202dc09d8f229b6f1b948c4840a8bf3287c16e86790a762a122abc0c70da2269a0bfc5bb20b5) (q (ReplayFast.packedGroup 6 0x2e727bcc939140a150445b4e31891e14144888843140a24fc2a088bc99632a1417f911f12a60dbc3ca86ef049232c41cc83930a823de259fc76d167d349647788f71a4a36663d388fc9a4b0b7447588f711d223bc283848f0b2e16bc2d88dbb1c62431c56a903702ea366469250c78f5a23ea813d0c7121d31ee1818c7a946b440c51a46b384a61e5208ac11513361acc08a892b12aa09b48038967231e409c3bb8d7f1345463e136873f135e1db489e4f9585ea3e528bfc3090ec542ee4ca86b5134d170632189cc822b170408a90df21763fba8b6c7ad133142ee86f901d0b5e16c485d90df95ae35fc5f950d192c62f347bd50bb8b9a28341b787950dde395e4d289a1167b1eb44c04a0d8012003489a800b13e3395c5ac47e3a01a2f3488f41158b8204544a78961124a1cfc247826d0fc6267c61f91968fc716bc2d887dd06de1e54596824913e23f641798a55059a0e4c1cc81450fc527c62d785b10fba0dbc3ca86ef132e26644b0894f124a27c459e8a0d133a2b5c4c54a0d8fc2235c44d8c9f127504562e08115141a424e4b58db792ba1e9c4b24a0d822a28346bdc929124232463d3892e941b3244247873f022a30fc1368a0d0e7e424a506cd7f1419324608a8c9095c31e9c4ac41158b5e16c408a8fd90e9e0bcc1b68a551ef61e545968249058e0b341cc827f0206334a08ac5b10b5e165c6db8115123a248477b8ae106161d7c2a08b5d123134f64908afd8f5a24b2570c28711562b8481b8ad502e92b868688b6a822b16bc2d88db70e7e165c4f880f3061604544b28f7b06de1e5412486ef07260cc469e8ad715a61d7c6bd8ae10d3a150457e89329a7b258c3bb89650e7e25a485d86a10ef90456185873f091e34f456b875d0ebe150433c811521be44d208ac30b0ebe1504282875d0c6e2b4c34e8ad7050e0dbc81b82630f2a0454596820317ae06341f48a371271437e5ae912a9a7b0c2c1438d3d1306261c89a836f0f2a1bbc4218937193e216c86f8ee49a7b123c1858507167a1d7c2a08d3c93e316c42d78597050e27c46bf8ad519fe40dc37c879506da45b47bd503795a635fc56b836f0f2a09241cc8397061229841a7849d036e115481b91798aca2e64723516d9cee396c73e49f19fb627c452dc95d05830b044b449f18e7e123c52d8b5923061e5459686ef134a2c7448a8d7305e627c252dc48f04da0cd46b980c922da22d489a8a0514b6242425b88d2a2db15e45b58cea9b6f254c88f836f0f2a1b3c124916515ae2b4c56a894d0d3a18e46db817506161d7c2a0916c9b6f0e641848db6a2cb252c4a987ad12ad424e1368b3d212626ca8a8c8c3140a245a899c2f306da435288fc009001a447a895c009001a002c412511f801620da85fc6d112a13a9e3398ea6a1271dcc7b3505f88b6122a721c00b04fa109485f872a967b1db41368739167906a613281a90db1283682487228f6f0f3c02c45c185ba266c2e086b38b92325c4c845c185ba26d44c2896712aa123c4cd9007113220444d487a71f9e413c5658ad71afe244c4db89a30af611ac72189e720be0fac50688930b82138a2bdc73f015a15ec25c44938e7e344c0cd87b7092602b425c419b8d66066c51b46778e7619da08ec4a1023936ae0078daa9bd716046f5501f8b5a407a7b1c37d1ec531463978c508eff1dfc63c4f0786963c1a0dfc749037d09be3229092811309bc0444f59893a3d6276bc27f1dad349e7dc8d26a22b1b9c8b085db19b62a443c985b50826093434d902508aa0e8c77086348cef1d4c33b51118ea62cf2730c64f1cc1065e39e8196823b04742684d9985fe36626d4c70f1b510ebe5f883aea197184479a4dab84fe36aa862c581223d3e2624e915084bf01f412f424386c6090a5d7c275175d37ae6f590509ec71bcc7c444338bbe10ca628c75118a11dfe3bf8f629e37015c78d4f0780a63c1a714c2751c513a2e1b18e8a837f18fc0df4d138e76344a7e3c4ad218938ce2e68fc69aef1d447194495802635da044c4950111354e6938d5281df1d0407749f7893e27da845c6ef22c9421e13291328aaf18442ab4f59847a3d6259cc5df16713a4624f8e909d3f174c74f4fc585de3f127dec63b1f793c562308f1497b3143c5ec470989421c226a2c74d1a8941ce3a08a408eaf1d043ab41a38bb2068a828c581225540de39290729edf0b9c8284ea388f640da72cc2771edd36762678ea2965f0e8472c449d847a12720e1c7b70f76271c0e187b08db30c1c59746158d6a36720e1c6d90386185282fc73f1352266c44c8855136e264434f8196862b1b7c0e38c1e85bb0b746bf83149abf175435a86071abe18226e0c5d50d6a37043045041933e269c4d68e751289409e39f8b3c9d2b432c4864a07940e260a5d9c4550d8d2da60808ea496af25645d989ac862b025452b82dd062a2b5c16e8095186e1d6c3ae87810f0a08f425684a718761b1c50b845f08b62d5c038840d06160c2474a431585ba2b5c16e8315012a409c55b9049180e403c6b48b69211620bc3d3905e976726544b5899f13122ecc4a2502785ba02548138b411ff9409e18a82dd012a301c5b49017905e32445ba8c118f4e2ff64c788f7117a035c46d4b75a10e26525b4c9f915a608dc11d858514c20c248a891150409281e4a98965117a24447fa8e52905f2ff44bf431585ba) (ReplayFast.packedGroup 6 0x404c33b43eb82aa00046b480c50b220d942538ad71afe44c4074836315da0fac1ef85030b5236540058e7d1f0e44843ee8d5910510fae0628aed1afe1ee4062811115ae05546bf882f000235a48078a390f4e287c47e424585aa01da062c001203a0c24569833d144235a44fc8f8904ca03120aac36107fa09ec17980011ab60fac25389e3030a077c122824b065e05541cc45918efe28821fec00105e629f407383610dee0fac13d8d5b094e194c38a87d7053e1ffc21e83fd0ace157c09491770b2a116422e84810dca16420cdc0e305f2066c6ad4be7839e082a024c5d90091035e13580d697bb33b40748c628e2f0a046e8465385ee1c5438b82f70e2a194a5ebcbd71262147c4564bd78a3614a44574bd1885e10b422b848a974719cc559c30d15652d5e33783031b012cfe4be8983126e226c4c04b2b85ee1d8a576ce9d1332235c32e893a948f0bdc62a48678ace34142b046b18d622652412c7e111f9207617b8c588ca716a42d684f3053e194a33bc4a709fa19dc43380e90ace15840388d048fc7412c4a943a5885a0e945a647b9929e256452389508e2f16a42d6800b203d1c5613d837317451ac647e90f113591a2e485890f0d3e244233bc4a709f613f41d388670acd06de11c81b68af314d48bf43dd908e251219dc45f07b90b068aa87e283370e8c16540018eaa0454000895d03360a341604323828a05d20cdc001212503161cd83651b7900063aa81150002327419b82ff018a0d9c3ae8e8b072607fc7b940c5a12e00060cd8755022a000406283670f2e457c3ca85970b5e1b3c59686f90e2a0924146833b091e0c8c4bf88ef12fa260c4c389091cc62c8c49b88d3193e3f6c566433b929e26e4474894d12a6255c59188cc86470d9c3cb859706460c2c5d287ad1fd90c8e81583670ebe0e4c1cc833b02ea2f742a087ad17cd0a361b3833d144216140bfcf610efd031680e800103361d5408a8ad3067a288456a89f9046e3f0c062897f12fa260c501882f1cc20c247c4893707360d9464f8174818b1d5408a8a2115a627e411b8fc30002066c062894f137225344a9895112b2401431c8b2a818b1d5408a8a2115a627e411b8fc30ad200040cd848f0a0e031447e8b5702fe0c2c7f2417f94422b4c4fc8237067a2b541c9836522d103168078bf30f4e26843b788f70e2e1e9c488400183361d5408a8d7f00020d9c3cb832306be06fc3458597167e003489a911f194615ec00488431ca600b48958e77061615040624001833635fc7228c83000215e428387a111fa3fec5ab830918e605fa000c19b1906391461f900f0eaa04544ce88fb132620544d99001113a21644d58bd116ba250c14686771cb62304185800111be19cc6418bdd0ec10a361798a7d01920a320cdc19b05fe1d5408a8275066e0a9c64e81ad189a40f45428367200604343dc431d8616150a0cdc755022a1ac481e836722be32143cb87950b5e2cb438a819b196106f64a7895317ae25420cdcad71fde1d5408a903d0d62457c1b387950f2e16bc596871515ae42240cd88ef063a06f47bc419b891e1d5408a903d0d62457c1b387950f2e16bc59687151fb2165c56b90890a0e20743d688f71342066c488471585e61c5240ec48f11f626945bf89430cda352452b88c1122a03441358aed184d1fb64bf89990f4e267a358cad70eaa0454637903d06ce0d7c35881bf0fda1e5c59f911f001a39f400491350b2e2d7472988251a922072637c5d506c209ec179871f1bb229f4163802f18de449419d8d96967f0d7c005902d167d2f765ee89929963253c4a9895112062f5e13788cc96e30c0c62a480b80aa014c36447b99b4e1d72358c35f0d160dec24987dc8d170d7c3f68b3f0fb915ee14f800d194639f474c868a892716bc5b843ed9c56088a1f5c27b058d06fe2d8837b0f2d06f61358908833717343b48b7a81a7363c8a58f30800318e4283859d091e2f5c1f583ed03361ac4249857b101606fc0de87b9138e034c0004c978c72066a329c27b0ca52db65838dd88fc741e43c0435f8fc60a0c098835e967f04bc228806f0b6228a4880418f8ce6063a514c44321e51f8e377821d211617843b6c4430d350c8e2d787ed08821bb45148fe9209a159c58c8a3d06461a5a38fc5e11d9d1c5e13591108cef429c48a45518eda1dcc4d941158aa2045447c900712ce24ac64b8677122609cc1738fcf15360d346f282a48cef266c4c889550e2e35fc4d187770ced1c5e4c885c9067e255459f89ae8aa30454658855112fe437c8b6899c8aa304546588b6d21be40742e685c90e3e1c74385871705ba16bc2d887e3150a0b742d785b105fe1d7486390d10a0a165c692866d0aa23de681f8bcd226915465ae8551179a44aa692c505121625f45ae8f7896db32c486f82dd11e623bc47d85cd11ea40542d785b11c922db46dd4cb1996223cc0888fee996334940888cb12039425e088901ca06f19b45254c83990625627feca5711fd38c656689089963044416e85970b5e16c46588d3d9a7a24a2088cad702223ff2658d0c705fe1d745428cb114b63f64282848f1c62315433690970e6e3f6481b90c3126d40de247876d16ba24048958271184e0dbc5b685509c63123c7ee90370eda38c44e28908a06f123c28290369c631eb471850c785fe0db476e86b321a940de48a899317ba))) (q (ReplayFast.packedGroup 6 0x137469a800906de2f343dc87970f2a2c1c2d58b2d04921fac6d1877e8fd719b4526477f9ff21dfc5258fca8eff3fe441d80b71f95154e26e84a10aa616bc5e1877e8aa71fac21e828d09ba34d4760880b06de1ee43cb8795007216ac1248ec30aa601ac2ec883f0a762f445b2883a907f19e441f4553887a34d426e87eb1d82202c1b787970b563b0c3ca82490f720a3425085d71d66154c41fca4b1941202e005880a851b0a345f1480b801a17946428e988fd710f466285e10bc634a440b806d179a1374249c7ad226910f626e84a10e5610f400782810926002c2d7877f8f2611e467c449389ba10f424984a10e560a042bb817d04ee09f40078d3506de1e5c3ca87b90b5609243bf883b0eb614ec65086090c16202c3f584c917ed1dfe6fe80c089272f34249800a887b128439584dd087a02643bf883f0b5e39343c9857f203520fe25084dd087a1cac04c877f050615dc0478dd913d2004469a800910ce0dbc2d587950f72092441d875b0a7632846ae84c91f7520ee250883b221e1b0c028483b89ae13546de8b288eff2f3400485af14e910f626e84a10efe16bc036843d178633e23bfc4a10e56137469a8ec10efe2f3400687dd1c9620ec41f829f005a1f4c1848c850ebe1d748b8853b0c6e172489589cd0d9e1e541b3828519ea421c21d8df5224520fe73e8d351cee0034725883b01a21d44134883e9d9b38d41f4871d1865337e289864519bd3b0626e8acb06da0bcc2d5879519a643323bfc4dd1a6a3b04184875f0a6214ec3dc800d0efd1ee6184836f0f72098c3cb8399028a33fa760c4a10e56137469a8e9906de01ac3cb87950b560924759840b0aa6292c142828d19420f2c6ae4ca1a07241848158ec11942235a760ceb7172e432a75bc9970fc223ca2a9c4a10cf221fc887855309ae13446fe87591f393ace69a83c30a762a147cb4e99a24200343ee8e7d002a09bc4144e8b86da0bcc68c44dd8b621372742c6eb1d0939ae2028a1e9ccf28b46ae81af00ae0f52730c1d305ee3b32728c919125219744644dd191220e9c50f4c2b98563292670c91b1232248c49383bd19c1369e375869a93e3008c0df802300020d9c1468bc31e763f8c2d79135001600244f8488f8026002c20286f3111d33761828a80989b177c140800b205a1bcc6264cd986f23cea627ca8f001520661bc8eb2825311642454023800204a401185dd0bbe176c40c812f02ce161a082c5d30e4a0fec29a83a509fe1d840828038903300040118129189e16a440c800906c6369a40cc5df0bba2062627c0010046176c2ef85dd0252337466c901d15a60cf46278ec09b0b285c75b46539cb622d22c3c06f00d20a0c1f6431d863a1d72011c129004600040b38da68047194c0948001203a367c510836106c615548418adb0b0e11ec0118c7388f611fc31643ed87da0cba634c9951136251262ec8f112be242c56388b6977b23dc4a98b8f931e22f446d8017127d2c666348952940328044a34a39927e1b4c49e45959b0a26522acc7e111950b0609882c10f890c864ab89870a0e25a2094c001025201cc19087250bba177c2ed806d02621f142b384530ab22c642ca8223029a3b022acc12906421c9400085df0bba01b409885670f8a114c2ed80731e623b04627823e8643407419082810e5628842ac8587850216144fc8f31042a0cb2190cdd102523fa451c872b220a01b2094c12920390b068bd8bbc842f287c1d18a250c5d04a66e88001025217742ef836506c644d47c380091ca104a66e8800114720b040098281142a316c09482170642199c2028365216d0c866e8800105820a0450a8129042e18bc1b283a2842f095437d412985023c0410b821f0f0e0cb409489d6858328e419084ad05822e3a190ca390b0e1cac4f183210ace35fc5c783a718e609541288634947312bc62e45879c7a12b43958e2d0642161c2b38a39074e32c271ec031006618c2716c55f0ac204bc50f83a70065109e1fc842693970ffc4e54dd18002369e80e8d9f94e216426cad0471325363e49b87a7127d3566006800b02a934962ee85df02a93416478826b121520064ac8945100223f2658c6310c5a094c37d4c7f87ea1252639c6fb004531be4c18bdd91de2f744c04c698da62542631cd9f1311288e4b2898f144624fa626c62f03ae06046348f2497bb234c3f0897c97731ecc4584a3993ae2ee250fc631165a18b2448c47908ea18b2417c62f08fa18c2404c405006218c2400c99511c2005c46147ffa28226523ebc2dd11811ef60098d5c8f730c24852477f9ef644ac3ee80151cea20a238ad13912091b6e4d3909511f916b61358e6685bb1e7c45e41118c1608ec30340c5861a31fa000c001018a16ac5e182dc818b407481e80010db614d4062865320920b742d68597094e2b4c0888ad51ad229548bf869d0dca33fc81789f9093a08dc1cb83590e2a267c4708e2d11f91c56063878e8db7194c00080c505ba16b4253903d203a2b4c0888ad51ad233fc36d8c070dca27e424e823707360c2480b46e58f0a0d3c5d991788db735a456a85ad0b52129c52a8a5709e619e425b91771b2a1b6c73585648cef23f471e88fa8ca735fc80e43fd9012213444887bc87d7200442288890f790556019802f0a05031680e80c502aa00042538d7f15ae16446b4913106ca0d8c1f5853517ba) (q (ReplayFast.packedGroup 6 0x45c48908009001a002c41489e1002a1f846dd411596aa2592069c5051a5a353204ccad70af6208404c801d022a32648af80d315360d343c189f9046e427454d858513f22b546f2834d22be2b5c00e879316b645cc23c8cf90e5243bc7fb81a09043154c73f8797162a464a2bdc099003a06fc08a85b115ae32642bd836f01a62a6c1a6878313f208dc84e40d39e92034c3d7898f11ee31444cc40d391de0b5c069457b8b6216bc5838e5c837f16c42d78e7f1a55034e4bf8fbd12f9026600e89f101a632640df8bc3067a16bc2d88a1d01322c1c8b88db50af600243ee89e118a220820dfc01d13e2154c0df8e7f178634ae5838e5d1b6934967c2891a99ef19a45a04cf39d72436230bc1b90c2d219e09788668a4b1494457851d11692dbe0708b6e9037129c0b1815f08ea206a672c27718b533660048d58999b06040ee4ccb8db205e40f14c9b8bbe3292627c1ab06020a9232cc6590cb6232a1afcc4d13520d7c4c74c4d9996382c46e49cf9296273c4be4bfb80220fcc781459f92fe19044c1404f8b3e013a5d9c273058e461c16747778eee34aa202c4050c692e6633085d3143d0d5e2ed86691d09093600e80010bb61bbc2d885af0b56094412682171b221a6c3338d64828b0e4c1cc8f33069208f40a283568dcb287456b836f0b6216bc8b58fc7165a09241668ad315aa435c372849d072d28761b7833d143a1e125c3c84313312d563a98910967f172c58e4b2984e22b0e3a987228ab3156449c4a63a142254a50ec9f90aaa287250cc94712a624c4732894e93972cfc4a5410b872e042c1c9447588ea159a0eac37d03aa09f416742c190d237fc432401d858200721afc65511b50b8e3388f3e812b0b8c73788a6803b007404a8fcf1f720d7a447c279054d20ee33185d3022111d623a83a710cd0a267bf828890330c1c64d480984de266a3e2d1350a223dea3cdc5d30e550cd64d588f7066a24a21afc58122b21e043c2835f047a1b1a0c4c1890e551da64d285cb132519d61fa83b08ac317742ef806a86bf12841e68455218a159200ec01d058302545c3428982be1e6a00ec095003a19d47e742858ed20a2210dc6410c8e24fa08ec03d022d0266140800b043640b4193401d812a00747e7401f86fa3e5200ecfb9012a40cc04c85b1003a025400f8fbb1f9e2e64723918b19c9007e04a8fcf0132128400f90990f021e1411e8bb2813302548198ac2803b026400e85ab17dd026600e811d05821bc437987c50b560d7c2e984a10e56157c2b090a3050a02648b18f91219d1f162e984a10e5616ac024828319e60552096c12d10cd04761af82c1023a00742d584a10abe15846fa91631d1e05746928a6309fa100401985332322015c250872b04ee2ca2160d1610039047600e811d0b56025425091610de20b0469290330ac238b40978c4c86bf1604404411d812a40cc00e85ab0942157c2b08df506be047431090cf20e904762d5811c86bf12842d585610abe20643e2812f19ee313c0aa401d803a1b9c3c9801d0dce176c2d785b108260d7c22184051b220e8c66d435f8bb6369c1268cda851b17742ef8068850b004c0be919108aa183200ec095003a3f3a08ed0190f35007633a85af0b62223c14285dd003a16c42d78009023a005200ec5af050a1774202801d0b621bcc31983a30f290a1600e85b10b5e287c10b8a2b0f29007604a9033012a16bc2d8888f003a3332108c4550f0d047604a8bfb0b5e16c4028c7af226900762d785b1111e084404a80510bba174c41d811d00d63af400e40518de616bc2d8888f0422025425080510e560a14202828d216d0a1625083cb050a00746e683a721310146108835f012a16bc250867d0d8642ac0288405074e455a1afc6f30b5e16c44478211012a12846f5872b06be42ac6e6867d050a204c146c08f01320a32142c011079643ec142435f89423a8c1cf83a72132007a108c35f0421104e2d785b1082518768329134842302542508cd9103208442e980490e560a0c30e85810f261bc46798ef48c3b12843958a190ac1084666c8211094218740288df516aa1b0a30ec095139640cc04a8cd910320844250855f0ac21f14097861d0f261bc44478df28c3b368c39585df0c3a44a43cd84551fad368e14088129397336440c84a10bba272c679c1bf0019336604a85b10b5e223c66c8ccd97f62c1c0048fa69983174c1e580490e560a0c71e4211842219d440444c582e213123a1c1d10e8508461088ac39442202604a8fce84230d9c2d785b1189a3c8c2bf855521f24154393828304222c1c4044a29945e33047a6435f894227fc37385db0e2e0d7c1418ac3195a2c1c5144cc5811e0a12650c3a7199930be334875c97c70df479d4be184fa28525b2c61f05952ca62508df0960f16bc2d8800c958712842d786ed088230bc2b385e1229d2ab62ea8eea954f02c426a4a759bea1a5c2fdcdf50bf61a6a41fc53f1ce120ee2fd80509017385482847b9894216048ac87851c2a38dc26b477f8a7645fa146c4a117c2007204ac095051a154e2d78a8e851b025473f828d087b13745064095851a1374250843d0b8e154c03985af17862b2c3cb87931dfa02541ac86cf0dda11e4525875d0eb633cc2b383090a7604845f58ac320e2301c3bf8925154e23ca3bfcc0721963f645538aac8aa7154c21e8727051a) (ReplayFast.packedGroup 6 0x1d4c2898bbe939314fc2528aa690d7148c25d47b7835a016236cc1791a8516e61f183e71391126e06482b6889f3aa44aa444796be25e44c3856b12ad10be5eb89370a4622d2211c49b0f8d0f0639d886a874b247447f88e518da22aa108c891088d081e0b280da83c706a43db41a788ba163a0aac371042d04061fa83c50855036602c8a73189500be06c85411f9e10bc0aa805902020c1c01b866b1bf633e4227802f015e27841fa83c108550556080866b040d040621780d90a7a0c1c01b83a5069a078c211841f04222db402c80af021a069c843815502020ba46534211869a0c1c2dc8ac9230a09e44f084f708a608422dcc0af02aa2784086834d060e0fc415287270e52345227bc7270e520ec21f8c1ff0735078e1d2842f01b214f4183803703c609941318059005e02bc0aa89e1089e0f045be842b07520fc439544c586e20e521f8c27305363552017c34d005e0c1c01b8ac918e2461413c817107e227820f1c3a5069a0c1c01b820b03c63dbc8a383aa83c710bc36c81a700b20674183803704160e941a680d9015e043486e8c0b03c60fc2227c34d08b2116c3c34429815e27821f8c3c1001a0fc464c41e383e210a40f1442f805e0c1c05c817318e110a61b584c487570c1c01b8ccb04150e9606c85411f9d081e0d382650db1036664f80d91f9d042e1f983f101b716e400e85be81b303640178037060e046c05780bd040e05544f0881902e20fc4006826307560ea406d83a304060a6c39540db805e206401b8307023602bc05e820702aa27840b883f1001a098c1a6810a81b300dc183802f023602bc05e820702aa27841a680d900b2069c843826508421b6433581e304a2042a06cc3c10852122482f84590f0d00be01780d90ce616c406d89f7040e0e941a68a9b07b71e0c1c6c4610b1d081e18380b902e6321a0e7c9a91336279c4d140db81b200bc1838037039e036c1398207071a02e407e83a5069a055475d90b5034e07fc02c839107823e0c1f88c94874b03643398fce871b073c06c86731ede3f3a103c02f060e02f479084d513aa117475741cf81b219cc0178307006e073c75880f101fa2d6a0e7c0d90ce60c1c0b881631f9e0d341ca41c98922123c4ad4155833a09dc1a68fe081b303640178307006e055403880e101be05c46c082070392004c5a841c982aa00bc1838171190e00dc06c80df1aaa058c151839482ab03640178307006e07246438bb3097a055465183f708e20fc423e8b15001e09e406d8ac903c6082c1c6879916c105560178bb301b20c1c01b82630db2082c0ce81cf15aa03741f984f709f205520e4c0d9005e0c1c01b80bd015e02e407e81c9216a0e9421683f107e6328c078826317cd0726009819d162207240058b1507ee2d321d2d0b507820d2402c826518a103660178307006e19ac6fd8cf901b2328c1fc8bb3085e10b405e80af216a11cc1e283a515262a3407840d98cd60c1c01b8dfb005e03640b1817100d2321c1fa80b9085e10b422b81018692460402c402f8a8200bc038844f19b100be01b830707b619ac67c81010206328c1fc802f069234ac15681f10c621c9c4ea4d2b86920e6a017c3db0cd600dc0178cb299f30744131820a99b304041ed866b060e00dc6fd8103055a302c65180d902c601a47ba839107ea07c43184cb387f23266244842a805f04041ed866b060e00dc6fd8541078200bc5adc279157f2b247e7488f92ea260c5df896487b70f6c18381010a6e040c55f839506e20db444780f0957f1504227c34d1f9d0f6e18381010a820f6c156834d16c10f6e1838541020214dc5ad844f16c20d245648f6f04f203c40b184c503fe2afc1ed4b5b8e4e2d6a227c54116c2067464c802f0a6e04041838037069a2b247b7872901e2058c26281ff157e113a64cc1010a820c1c13c8b5a87b714dc0d58101020614f418380370692326421583db002203c40b18394993314dc2458071193203c413c89d4993309cc4ea4c519816082c1c882c503c5302e039806f04c6082c1d1839097670c1c01b8c87085e10b40b9845716db0d247d68058957f0c1c01b8b6d01ba0fdc1f980e1005e2afc6514ad583c601cc0378ad496db0c1c01b8b4116da09e413982771aaa03c414b816302e20e525b6c30716b72b245b04b55a28625aa58ac02f01e206740e58208960f007479e4ad5881a00440784a1d85fe340a08fc0bf060a14fc78f811e905312444bd482191fa24bc1368ad70aee00044ac8a7116e90d0613a82a7068202fc11d80589037342450247a38a6626fa0c3c01d0d36061c67a8ef300e601bc79e46e58baa365c30681ad034a3bec22980588b6300745b145af8f46413a2d5c959234226522a9c237047a0e5a21ec1ad0c11104e006903a849b0ddc3cb4099801a00240058828803b007404c843d0002336c37385db0f260934209443d9f9e35fc04cc099094e16ac3c9879704aa206c66c83671dfd026600e80990b5e00042a98e7f087916be04c8fce8af70b6c26ec6490ead06fe0b891668133007404c84dd037e00042a98be3226506fe04c84dd15ae2b2c1b685af037e1e54596857b16da2eca2bdc099159616bc1b68795037e1be450e82490dca2b5c26e8b2d16da2b4c56a8cd305e20e4c1638dcb14c212745fb8437196513762d88c0a8133007404c80010aa6137456b8a711cfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec433a862b007608220b7c5db080a0d04742816f1e2607c21a0c729094a128c857819d1c7907c617d8f091aea1b320b7c40505f63c242ed86b513ae011c35d8c3115920ab48c283410e5209e4409886f09ae0f0c1cf85fb0c621ba40f88b2d02de053c0af8390880b34a4202866505f63c242ed8a3d0d9a283422f86e909ae00244f48729094642bc0ce8068880b199433582fb1e12176c03986eb03a229dc51e86cd08be135c251849f080929de78485db0d7630c456487290c6a381426b4a0d8cca0bec78485db147a1b3473d845f215e135c0ce84a5094632b24f0c4d909ae127c2a34125824a15922d5cf3306ca0e5a2d4c5e712f615ac24884b3128a16ac700444194ee11042d484a70abe050437485db1916215c4eb8a3c93bf172488848838f6623aa43dc97d0ca2234a41bc2eb1ab520ce6398d54905b05e40ee481790f61a6a407c01d101e1a543498ef300ae3b82407c01d0d6e1ae47708ef30d35200e2da85b300591fee1b385908fbb0a7c52547d38baa1ad43d2c7810c0e1e7622e8ab88e5b0dfc0044701a17e254a0d0cc31098e068237ac45f09a1190605f89d686871344269845f0de905ee1a187850c8205ec00e86498b02008a320c3430f061e14230861d04ea003c32089f300b238a40468f1a8c83014c0a589de82f70d0c3c1878508c2187413a8db9046230c402c8cf3029605ec4ef447188e22f4230ec27506861e0c3c28a4f14e61b040a08eb9034a2eba1d4cd43075218c214fc2ff14860d3454d8033069a290c17f8f4f00a329cc3009116806700cc1ca8797028e33fa019c37106de36f41cd823704cd00565e68b7710062832006c9390d3e24f2005cc7512990026005800d0012005404c80511b6900b60199121013236d4324802d001a002c0048641053e205c4f08dbb05c21d5a14fc29f1f0e02643ce8db489271ad42ea8dda853f00cc89080991b6a19240168ca3001a002c14f80090c821d5c16882db114620b2209c665092500ce89a80991b6a00cc3d28f868067187401984128c8f12443d9461d99460a7c4078e7d0c8202646da802d001a002c004875705ae36ec4f0861c8c8302646da800d001600243968733102e27846dd4033813236d4005800d001200cc14f86370c9a19048b887dd0927174c3184099801a002c0048015013220cc7c34099801600240068ca3053e28346dd8099197620b204cc00b0012003400a8701092620dc00e80990c8e036c6a986f90f251c06006800b00121c043e9883714dd1c06006800b00121fec00a80990fba18e43238f7b0e9e1c0241bc6471ef602643ee874f00160024006801519460a7c31b8a0d1b7632ec73e8837225619cc33691210ff61c060e082d30332079e0f387011dbd20de0058009001a005424980990fba191c7bd83e9003a220c24b802d106e1be475a8792906f007444180990fba191c7bd800b0012003469491350c7620da506c00b00120034506449389262d6204cc00d001600246768f871b4619a489080991b7628364f08a0c9b4733b47c3800b001a00245258dbb013229c43e94ced80160034004801510671e9c89a47c58e9e186a04cc00d001600240198b990ff6005414f8d910131191e41991350a7239dc005800d0012191c41b80150f4e1eb47c38817003a27843e2888299770bcc451c36d059920ce0068009001633b425388830c8e20dc89a8d69150a39dc3e2c0071b75191e29886468c771664421402d882600b489587c50a0a003400580090c8e20ca016c8a30a0a18ec3e28d2d0fba003400580090fd61fec2e4877f2242328c0198a491ef600b489a80db0a261e4c73b86cf1b1639e473e48a38a0a1f1431d8d2d0fba1dfc890800d001600243f587fb194600cc5248f7b1f0e1b5c89a85131cee362c76c40998fc202623e2c00b001a002441b863b0f8a44d428f830b1ced1f16282875f0c75191e24f8cec8c7736d431d912b0a4e44d231dcdb5001600340048033194644d465d851d149220da016c505001600340048033005a18dc3e287dd114636d431d86471b45228e28286370eb520ce7bd850f22691f1631b85050016003400487c50eb620ca3e2c009053e002c651800d0066141431b87c5114618c26d1d171225610b41e888370a3a44d26b2c4d51ab311746014be7860e0e541cd836d06e20804078811689332f9c24c89789aab13e40b28a1e871b2a6c5218c3b0719299613982ff1dba29940ec808a9a5719a41398f5b1f1a3982685c5d31a7e33666858630999706ac30280390861329e22e82ab1d72133c2c74c99893a05342f0860d08ba0e848478058992b128c1e584d7093a1832636c881003a2282629c59d0b32245c00e890698a31e9c48b4b03892e3a4a0f9cd3f0802370c2e98661160605e40f98e669897014c2c944e78e96139a146c5df051a15840368f24811732940458c2a981727544b447ef8fde00740e44b5b877a3eda0e4cb5b0392251a5f3c943077a264a5d9c947115e2d6c5024b7d877a195c7df4b5b8392314a553c49f09fe13ec0b28aa696a32a847764b4d8ede1dc44b94b15a1520162588c531093e2c4256ac531093e1dfc6b3875f107e19bc334830305ee2a4c56a8b119c2628ba56ac531093e2a9c550c07102ca2a847a64aa79dda03a426980110b120f5a549c49f09aa3e5c0458011145e434c27f49d581a2) (ReplayFast.packedGroup 6 0x1c1c3ae875f0cf214145d089e714320f9c1f181b9200a35a404088af11d200d40b680c919762b820b6c2df01f203dc0b68b1a98f7233455c895105e609bc4814c758f2e1e547bf8c4788fe036a5d7c8af175e23325fccab9190a3f74807800107191ede3db82a4975f401448182d914031c3c3838a0096db0c147ae4ab9957245925acc143162b0e541cd824704cd2ae655c8ac1201e377474389f3162a2ae4560900f1d0e37744f9814702961e0c35e82ff19920e6c0ff8b409693052c17f8c7b19912c560a582ff05592b062ea86b5149e1e040a68059047232646f34ab9a2ca2ae48078ac115931aec3c08a1708ba124a560c66f0fa52ae68b286bb14850a0e1418068955b14ec5564a77998235723dec82f0c62350c83187bc8bf3262456b897b09b612cc2fc8945063a2f644cf431d8cc20c7452845f995ae25ec2b584db096619b46a48a4b0bf1287e3318ad91076174c6428ad70e56292c3f58d87175a06ba506c275065928262cd878e93d31a5434d84550889224600b894a910712ac254806890430bbc53e481b8a7e0c1405e811a902f14fc6a347658ad625ea20ec41d0efe256220ec30909661d9420e800100462a04410441d896631643b288fd131225ec2b58c9f08391d96339830318b225ac6178c9f1d4e1d9446189170a0a14ec3f780011035204e49f879f12851fb662c803a8a8f151c4bd47c1927e303c4c74129825238ba3b3c00711611bae50482b88dd3281444146cb975a2852320cc3b0f0518ae548860306f60de4004460395221e5c79d85a98b6a00222a3c00711850f664f8858d067a31e42308f6106ce0f644bd852592da13163d389748963394c45943d993e216344dc8a7118f2118419e8f6106b20d9c1b0902f0fda1a741ec89891306389c36b878f0612342462c893718aa211c4be43d993720f644f8858d02f631e4230833d1ec20d9c003842991fa10163d388f687b327c42c68c7908c20cf47b0836707b222f43d388c287b326e44f8858d14e231e4230833d1ec20d9c1b087ed193e35a46a68d09092240bc0bd89f10ece0f6420288e7108623aa202c49118f209ac39f87230ee21dd42d490ba87b317242e6916f149e36245ec893c82ff3ccc0bf43af8652442c0a08058816b02d4034424584d60912040c5390eb214c4025866104e60204752860309de0eba1ddd14502e90e7639b84910a4612c425a83bb0152028c3e04385843e44fa016c37106de00b21c0c4a5094601a439282e387a20b8a1a0c5df03ae33ec317429b89fe355427d429391861b4c45d420d8a4a419a102c3d90011080e6398a1e83fb176c37388171b2107de2ed84551dc210120e8c365064d042631681f70c6901ae1b2800880630bec1a681d100621aec4eb86bd02e602e47da82ad230a09d413c806907360e5413181ff03fa0a4c03540fd9f2218b488d8cb080db3e4431a806d074500c617d81d1041a0d340188203021209cc0e98f5b188e3dbc17480fd07e22d22101c34d003a2a6c230858f02963f2461d410983a20d3417d82050cca30ec1018275153611845b6805904ca0e6c1c9810902e20e041d190868407081433282fb069a0a9411d8202841b1c9c2ee85df08522b22102c1d1040a08ec0d5820384061b1a102c34d05f60ab405c8a9b08c20164132820d02120e6a0e8c34d05f6074413c8ac9054a02cc11d80590407118454d41f18c5e20bc37d41d199ee0d3417d81d1055a3f24153918504ea2a6c034846116da051c1cd8c3b04c607fc03584c516c507460188f771535067625784ad00d105be483856b121101b60b38bf880d7176c0048dd11c9d00c617d803100da117c22a846103e205bc1a682a5033a01a42ee84a30cea0ec42688f9100d6292c87d406b85f60d3471f806a82df00c4036845f08c207c45e382fb03a205bc0e6819d0bbe0e740c586c30d0a3b6c317866b0076080c1c28cdb16c107c605b84a509ad074601882fb054e0a9405b819d02df05bc034406b8cd2151a034c06900d505be01884a300da117c5e389ff0d8501b617d8d0306922c52018c2fb0e4e09dc13c80311c7a07c4036816f0796117c3658b6d017a0a6c1a0416f80da00c40f88bc70d8501b601881f104f209dc3938e3d0e520bec3ae806d178e30ec0e886c716da08ec05e816e83a31ca4393845508c219d4315416f8d8e09941068205007607441fa86750c5a224437d801d089101b617d83cb08be30ec3638b6d047602f41a0403185f619ac332803108be01b40b78c3b16da02f46ce8a9a82df19040b7406d8cd6199422f83d70d863aac57f816f0c4602f401d908680631994334866b04f209dc39487270062015c22a846109ae02f414d803b0c561b0c37484f720ae01ae036806b00111ba633286c305f61894310820304c639ea315c27904ee1ca4393881307623e4487d40318cca19a4335827904e609d413b82fb069200c43618c3b0d8e204c5b68265017a00ec84386250c4613dc2fd862b0b621122315c071070205d41c845fb8e521c9c00e844919e21e4a018c3490cd609e413b82fb02de02fc05e89d700b200ec132908703a2189401884f7087e00241cd8159028907c60b7829b04ee1ca405f89d7017a02dc2ed82fb1c7a0d040f8805904ca083401d83f50cea1016341862c8683117c1e1805900762b020f8c5db1d0a1ca402b84551cf6)) (q (ReplayFast.packedGroup 6 0x1a413b829d9d720a6600181550e621cfc47c8a9b20450a5e30a89a3069a0a6414e86bf14e602cc78e80690c160e7c210829705d2237214bc34d051200ec14b42e99226079440482a199b218b214ec6090c1e175c5748786852f0d3417d82e9054a360439380310c11069e53987270c1a069c3c342898602445a0d5c00302aa1cc439f88f920460cfc32082970512174c0d5834d1cfe2a6c3c18f73105a29cc300882f028e464c1cb42898006408c0aa87310e7e23e452181550e621cfc00188f904e60a5c4c28641003a25dc14489670b3226d42279023067e00cc35f8a731bba287c2a2829d128212142e2816b06da29fa14ec1ab0072181430085d30dca332c1fc905e852f000c0aa8731130a190400e89770512259c2cc89b520461cfc47c833f0356266c24a8b7f04e6250414e829714e617f43008605143e2fb401c85451c710a760aa873100060a244b389850c8200744bb873f11f20cfc0d589b5092a09cc0d28707053a3a940648bbe852f000c3c190228513000c8118641003a143419f81550e621cfc47c81a50356220c14b849504e62fb45558f1d0bfa36ac072829d05421e1c04e8141026e16d4144449582aa1cc4001873f11f20cfc0d588dd0066266c322870d0e1639e4489429780060cfc0aa87310e7e23e40d28883204606ac3cd8bf104f201a47c8829709291c36001833f02aa1cc439f88f9034a00cc367880713461b444cd85d313b2279c7d7870d12ce220c2008fb08e1b05540018731130a1b3c19f86410066201c4d186d11336276439f88f90356279c4168e9f1282146c0d28faf07be00744bb870d0e0e2ffa4f3c64106da2e7c32049d982aa1cc40018033100e268c368899b1cfe1902403c00320460554398873f11f210f419f46418066000c0aa8731130a1e9c4d8461d8066000c0aa873113b1153e3228e788a1b0554398873f000623e4811861d067d0f6e090854e81730f6c3c2401586aa1902001c1550e76000c00a8939201e3f7420d89e70172265220dc34d1a3a290c4f986bd169102e600181550e76447401940158006055439d80332292000c7ee900f069a0bfc00a840f13ce2a143ae89f30a862db405c81731e0e09e45f34015800600cc0aa873b002a4522166cb7716f2300400440158006403c00a89e68007055439f80032112106c5648c85118a2a24403850d11c62b2c52a82f306da16d42d984f3059a2cb43ca48078c062a44724450d8066055439f88f504de23ca20dc1550e7e000c4778ac1100e1d74475841b114e143438682f31b352b260aa873f000623bc6cc8032958323ac688859d003a23f2403c1550e7e000c475841b114e143438686610cda201a20dc0032112055439f841b118a19bc1868c9f185e1f4c79a441b82aa1cfc001803311de36640aa873f0006106c47180871a9a23bc386801d1a22347c330880695132b24560441b82aa1cfc0018d491afa106c18e88f28beb060c365441b8e7e23ac3858e34800740dc525800302aa1cdc01986610cde267446f841b203a0bfc3af808121ce09bc00a89a48837055400187371286106c46085230cde237c330899d0e1a1c2c38389691c6a0fa487382ed04e6012c584441b82aa1cdc0018661133a250c5c889690a120fa40aa8737000225e44ce8a89130d000e20d8a4b1722000a238c47117a213ec28080711e1911ce29a866d17160fec6e1847317a10a6600985d91f65000e14c85d904ee069455c835514e6000c306429985fe0a642fa8a428533106c441872b04f201a413c829716d20a647bb878496d30ab45b4835514e61e0214bc601052e1e0a5b4c2ad1bba12741e4860c8837106c13982ed069a295c7b78a55190a0a94330866d034a2da42a1441b88360146182834d149601443c1441b995a3f6c20d878b0e1a2b5c6848e310f4e00ca656c41b0066328e3d3895c8837106c21e8ca314962dc44b18661194f46345f54ca3883625ac5b88b470cc20a7a20dc41b156f1984525441b82aa17e45b887dc81fb342481840339306055439b89ab0e76263c39f88f70e6226a455b80fd12ea16640198b9112c903f62cb817b003a00047fa85d30cc2316c2538ce50836370413c89d113f203f483b855e80670bfc1a68ad712ea166c4d68a9b18aa00cc5214ab782aa1cdc4d5873f11ee1cc44d4873b131e1c3455b88bd0a3e328c31b86610cda19bc4cc88db05fe0a7c21e89ad1ffe26843af80812339328e0aa873113521d740aa873113521cfc17f88f6970f24445028964956f055439f88f70e6226a4182873b131e2e4442d8965127e2adc3308b86991727544604c7b98162302630c8030f2d2fe63c08d510f052ebe029858e963717640d74ae184ee09e40344ab98f061e1453986011d71287e05c82eb054d2806653878682ab31840aa46e5885610b482f854508e62a32059c27901660aaa21ec61d0d6a3a1c5278003029a1b9220dc6c1087905560aa895282db06e43de4155a11a25540b68ab913ce174c330841b0c062a440aa441b82da255420d831c93cf00747ee838d201d106e4aa816d14e2199c6bc89e714ae1d7452582d1201e422450085d3037218c420d8ad91aba05f450f416d92aa2ae44a78bf902da323c4ac89e70a6a15045d78a1986da31d24f3ca850eb619b4807416d92aa253c5fc89531572252c63d8931119a19144a887f110f2) (q (ReplayFast.packedGroup 6 0x22256c001000e25d2253cbf32082031c40989cd0f3e266224ac90918a62412213c6690eb504b6250812d0ace41bc7cb43338a7e0c3618683328537129c29c80e1195d06d614d8a8c807719a417b8c5917c200ec3fb8af1046606d21d2c023203904b6257801100e204b21a0ca7100010c4e01181b7803a4072090c2ed04e62f84615872b0c3e304a011c1b7024216144fc8577000200740118ad715a6298411b8a71051a0bcc17f8c0706262ff44a9428d87360e4c0ac8dbc836f04842c289f90ad215dc000801d036e0c2c56b8ad31ad21d7c530823709da0e6c0868f09031608444a98a23130504860908577000213b400e8121036e15dc56b8ad30d3a2a6c146831384221ac2146cacf11ee254c49f898f11b60ef45b942118f4e2f720dbc5771af200020c5c959134e31a44d64121831612bc2bb8001003a008c56b8ad314e21a7461d8785153630dc1988a61142e117c22d85651b9e2fdc0908cd10e56084460381b7092a0a646478c1111de25f46068908844b226c48c41b7842229c41128c4314e220045678211180e000c0db8ce084230bcc5b28a56836f171c25d821114ae06da112c4270b7d08462e384bb0c3e06dc17982ca836f0cfc4458714831715dc000801d0046084422a8ad715a629c461d8a9b17ee316c0c5866710022ef43d3894b139e42ca0c5c57700021154108801d00462b5c5698c3b17ee1cac2568069091a1e1462d834f14e22a6c0db8331000612ec52b875d0eb60d046218c0705a21414112818b03720e943588561051a0c4c09085630b2e1e3c39190270b9616522b0c00311220d743c6890b120a201c7b34313980e0c4a22ac5dd0bbe01a2146c90515062472108c211047f007411f42118aee000400e845504221984363823d0f0908462b08ca1051a08422b0c4790df6464403785611ba115de2a38576897712ec00e90491b66151e00e864913e2202c3c2853f1e6236143dc44ed861a30ba25dc4bb19ce2dd44d244bb897605fc22744eb8c76258a0bfca2118f20d9c230817e898b3cbc61886c11d1112ee5a689a70eea25ea255cc2711e9094612881e088531f044ba419f81922cc200bc49f095612a43928429116a252c49b88ef033e25fc25d88d3002e25f43308a2d21ba1efc31844bb861213b20cfc8830952127c2148983033e13ac4c48749129610bc47788b5015628cc0018729091a407425d8b8b13022db41798a5509de43fc16544bb9296000c25d442989d6127c25384290a8e127c26287a712a5131625384c509d610a43d38ada89db220c51384ed066512ee4e784ba96ff22f447b861312511f5e3eb88c296eb1dd44bc419f8c6e190c74e8cb9033e24e25b6c9091c2226025b4c6ed0dde0022401c42508062ce2275c1ab17ce127c25388830e521234392880316ea13ac2da85b30eb61d7c004863706122f341b787950d9e33ec0c68b7f16d225445b688ba96ff22cc4a488ed120e43dc4684b6980061dd45b488f311ee238c61387ad180e1fec47d4b698eea2da4481826b17292da62b58b69089a17345f64b75893e200c5f384a716ea2dfc4814b7597ce1e5c1b8836f00122ddc3c98bc30d9e127c40184a7091a2f442278c0700061d445ba8c8517e61c8a14ec8f7053a23c25bacaed172a2fb42e68b7497db1d4473c8c5f114a001c468480397ce127c00184a7091a25fc4b688ef1212389c1358bf110062f345f64bf197ce242413584a712da389c24f8003091a1e5c0168b7717db309c4c04be794aa13ac56547658eca25625e8cb69129d2e560018951129e309c4814b8b990a349c21ec43d1511067e2ec819e96ff241c454800711c52d5e4ba88bd1567001c47b47ed8cde2acc5ab83030fd92dd645d897316db001c47a4b69917225c44bf8b3511e52b6e00388bc8e171c2c48f47458e8a2b6a5a4cd2913421e9c4c04b3f84da1dda596c8ab0a522482586cd091d252c2616482c719a6003c0ef40df8012037c1b58d18959312cc001856b181d2a9e1de8b9494ff24d4248893094bf22bc24888b2940313ec27f8aa702ca3bb426a49e7920a125c48349d992d6125c4bd48919e6e2562414c49110130ef428d8c18900f1c746c185cb204d1e7652f825e8e7f125c59f4731800e240a386c56b16191c2e472891b000e22aa04ec09d00d11b9650288a68c83124419f461d9312151e2a389588a1b23bc4698937112222d224acb7512b1113e7a389270ef225ca1d7c82912b10cfe001872286030d74835411d823a150a174c79d0f010a6e29a866707f6274423f829a853b239c44d88e88533236c46987a711c206ae73f8a910356180a14bc79703570dc400441a784e60b2453f815707750556230849d075d02ce62387948067234c3d788da800700cc001902302aa1cc439f88f9069a06ac19f80b30d7e069c30687271571069e001833f204602cc35f805500660554398873f11f20d340d5910f034e2802059c1550e62000c39f88f9052e09e413b87290e4e0a640198003067e02cc2ff90230d8229cc0aa87310e7e23e41a68147029635d430e89b1053a464c801429d80d233c488d8792852f0554398873f000623e40d59023067e02cc14e8a728167000c81181550e621cfc52188f88067000c81181550e621cfc47c834d0f060554398803300060cfc811873f11f206ac14b834d14e602cc78e860b078a) (ReplayFast.packedGroup 6 0x83e5e687930f2e1bb41b88098830f2f346b88009188e296423b8bad030e1caa0a2cbc3020e3ccc6b88c46823304643368a5682330b3452a80870d721adc35a854305f22f341b682670289021e6cb85d50232021c042849f0a6209f413f8ca90796392a043c1190baa123429f80870e5212942518069084a295c3ac820f0f261e545e580eb1c8611dc1bb8f52884b1bbc376842514ae1d645848796810f046404386b90baa278c3958dd304fe01a427a86ed0d06102c43f44f5830e1e5421f8f98891b295408c420f86fe1e52043c0870cda14ec1e880391c722ab2076c9ed01d904662778d970d6a1fac27a803d15da083c3cb87950d9e1bb4623820702b60c4408c903920b212342b3c7ad126d123671083e90f8a1eb47884119817614fc08c4311933a245446f89691696250a107cd9709ea1fac27786b90d6a17541ac8d3506ce2f341b880090dda1e4c2cb84772072061c34d872b041e1234188899d122a237c4b488c11d9a250a188c7eb0ac6110418888ef114e144c4754563a0b23f6474a90c109c60eb406888ac8ac32e1c45e455185fe2c5227cc909116a28144ae44f58a62127c6b385ff195113be35b834905fe1ae46cb8a4b0cde18045ac82ac895f22d42cd88b2848f0e6c1238394895b007422ac6b52039110659689188853154466b892c85072aac140c2810505108623083950726051c11b8058842f136c2cc82171fe90d5e3a0865514b907f62ed885703f900c61a680310f050d2e70d8a9a848f091c7b942c3817a2a6c17e8f451e1230c20cdc4bb061e2a2206ecd35024224fc6b4896501ba2664000819a857f126c08d42bd97b2259214dc0bb0b06134a13cc6cf0f89085e00e8974823f02f4182853f007a047c5d5881b02ae085c5c880f1000a09e41e98e3f15c60aa210bc81b060a14fc5d5815713921d1c078419b92ea2f644c141218a82345a082c0e7068a27ec618878081cf1e142c589f281bb35a44b2830b1a6a3b444a9898f01ba2a0449f83bd1356254c769898281bb35a4185875f130614147a08d352022254c0018ed1131e24fc1de80c51a3a35fc2b48428818b008c5898974818303747ba406d80261004685403b8e8226a44d687490e961d344cc8965122200ec025c2f901c6012c3948abd1105012e17c85391ac226fc201806d02ce012c393819a80db1bdc220404b8a7226fc2018d6102ce066c512827d04fe01b201dc9ad0e9a24443a589650e92266408287411352031402580170076174c3308f7d06d618c41018216809703044d6874d12221d2c4b2874913321d044d48d2b00961c942e98121168d012e4d6874d122203141b5874b12ca1d244cc8f7d0e8226a417680c101ce198402586310406220c10bc2c51add039e3a089a9135a1d2c4b2874913321d344888d2b04e60bb40608953020a24fc388898f159e44dc1a6901c818b03044d6874d12221d2c4b2874913321d044d482170536031417682731a5629e476e86f71d8a42c427780e703b211540348f7300120eec6158d3f035a446c1e4805906960e42062c9ad0e9625943a089a91306085c0608953020a24fc45e85230e9a24443a489990e261c1c47b803b015603142e98661166e2d146ae429b842e26b43a689110e9625943a48999020a1d044d48a87002e00ec27d84ff0ba619844194217935a1d34488874913321d044d4821705362a7c3128edc8537085c4d6829b00771d044d489ad0e962594082801711ee03044a9874d12221d244cc803b171d0a6e3a489990e8229444d44217935a1d244cc874b12ca100406089530e9a24440828741135213d44c18c3d14f23e4447b86f71dae03143ac86291cce2e3a060c9ad0e9a24443a589650e9226643a089a90a62127c10b866105360afc6b18f4d0c4a0af476e8f971c0a015422e80c109a50af64d6874b12ca1d044d482bf0e9a2444517853105790afe4d687491332085c14d84550e8226a4330898f0cd2236c31b874b12ca127c298874d1222041449f835700e201cc23f8af7080611dc59c81b909fe1e8c03482c5057e0b0c45e83b1078e00d425688f707760d242108f73072d12b60cc82df03d50d5e4d6821705361d044d4874913321d2c4b2849f0a621d344888357088213fc07389ad0e9a24443a58965093e1d244cc821705361d044d486690cc20d5c22087a30a62263c46d86370e221c1c00481db1dba23dc0cc85f11f2d11067c884f918790d5e22a849f02ce002412a8be100d90a6e3a089a90e9226643a58965093e14c43a6891101ca13fc3128f7d1dad085e4d6874b12ca1d044d485310e9a24440dac2f30ec104560b38216820b1d044d48115135a1d243a5874d1332259448886670a6a0fec0828a49093e039422a81b4822b04544cc874f12ca1d044d487512102244208ac7411352045429d8356822b1d044d48667003a254c14d811506ae15044c18b4716ad0d5e3a08d2d135104163a089a90e9a0414595891085371d044d485350eb615e433688db131e254c3a089a90536259408a874f1332199c5a388f715f622f417c8c6a85371d044d485351b0e26643a8875f12220bb417c8b2711ed04163a089a90e921d2c3a6899912ca244433383fb020a2cdc44181b4818b254c06288bd14de19a425640c59746254c14d89750ad614e406280030f810a6e29c80c500020a6c189844106ae)))) (q (q (ReplayFast.packedGroup 6 0x258a377c72319c609ac487431784aa0c5a365c49719d11ace4ba87e112e51a9e13b86ca826704cc45382d911c5075e3de863b00e601bc0eb8e6b17320e7c6ae463b9a9e1ef21cec57307390cd619a877c8be70f7c2f945a9972e238a2d1c4970b46033c2714509884a3a445b7800888e714c454244718a662f2208dc0b1023510962d985a8874704bc4e942c58e963122072cb3901ca0b142ee863484070e8c31940c1884a13fc27d80e10182080a212c7251382220a1bfc401016d0da64be86a713010916691916e844b0da41b5800882bb3e0c27740938126057400740938126057400841b1805a31820cfc19f0362199c1228ffc836335ec12288ff125206c448d819f17c62d0c49384251dee0dfc30182251246198482d8a50884b24a40d8891b033e2a3c378847b044a34fc4914245848a067c33389190362246c23884250a4614244558d69123911c60d8891b033e199c48c866112460ef431b89290e3a1244439891f04fa24b2212c1b11236067c12286671232198449183bd0006109425a4245949606c448d907d1156091448e84250d65091683e88ab055e06c448d819f084e292c47284711192035c122892288e329c40cf44278a6a0fec238842700710916036819f0ba606c4516818d20fa22ac48d824511c911065c48473061200e20d8c1b111ca067c69e8d29125229c449388c90c7634d4455819f1a7a09f448f866114ae359c49086ef11fd06c60cf81b108820cce1998cdd023d110617f88ab036223fc3af8531123a248437b8d7a8363067c17686fb036213346108e971ca2232469b88ab0766246449489210882377a0d8c19f05da308469b88ab0df606c42828cf7123224a44908485076623247288c3883630bb48348273054e08e46108e971bc606c400980eb1ab20f5a37dcd37033e2a1c29886fb01d604d40b184d681d70bb413981d901d51bee1768929124209cc26582a720d208e46188afc82c709cc5f0872b0bba01a2075c2c7148a058c0754425884a24a232ac53f1dc510964908c911242109448d8569033e007448f856f125a1e043c28a9b14e234a41a888e51192249c539863b8fc2248a0d7c179035d1096490856b0caa24a20fdc6611abd067e37d819f000224840fd82ff0e1507ee21281fb0c751ace5b588e48c7724a40cf84250d66248431d854314aa23fc49289190d6624741f4819f1236000448f8491186622aa359c91912422494321819f12360004212863b0f4e24bc0a289270b9a1eb4368892d0d6632143ee82f317da23fa359c19f0f5a24b400087a7125e109431d8c550fba1c2a0cfc425124a1acc464819f05e6248442f89290c7622ac535870d1231122e1e8905f09162a6430780571635067e212819f05fe217c48c86fb115624a435988c9124a248438385310e1b337c48e4707950a067a37dc4250c7624820cfcd35084a1fac48c86b3119223fc47282d3124a07043a888ab1d9a24742988a93033e2c42359c3090d651bde00e89d5123d1ace62a84248c3f175c0344425924a10946bd86b30dee3d2c48c82f71242007448f875f0a62187a37bc8ff0d6635ec00e891f084a34d418488ab0ebe14c449086ef93aa2472073c0e71e863a1a359c6b312411ae61d98a928d6723244918d7b084a24a43d6892d1a521f748c444259af634f421280010d6624841c681210e151ace21289210d6623940a2891d0d72048445546b992360004386891e8d67106c212c001123e246c49189190d6610942b58920884b109448d46b39232146c4904425877a1244212463b924a34d448d8001123e35a46a4891d0c76246230fcbd91239113e30f844e885324b4214801d197d195648f8921003a3242324cae1055518a61b682ef0725189667e81a50269187e00e90488bff14c406d4251803a25d407883030ebe260c282853112ca085c5da41e184a21acc0f045f1826a1caa2dfc987090a26aa142c7350509070e30c81c28b5f1cf43ea41e78c72079a273c59d09cd0c063b783008b0f2b848d144a9990a3f3a206c4a9081907f637381fc809f1d4c027457789522fea069c0d31369158e09585868a17220c84d4501833a424214dc4a1053513d61398a1e862b1d4418a44ef84e620da256c6e70a15128e2518dac894b1d542d7427f937a02da13ecd7f004504d6251827e816f09f409a4069816e01a2093c12700d104ae095806881cb039403440b1816201a2057c0af00d104c60988068811f023c034409b813601a213fc4a500d102360468068826b09fc0344011802204d2007c00f026903a600780e881d7003c075448d99d622d222ac3f70a6e1402188c979130e16644b441878d6a051480e411d990a021a08cc4c10eb503c606e88bc810f1154078875b023a03c408c86b5095a021c3c586b90baa18dc3368bcd0ebe083c0a282670616165c0c387ef1a9a2e941c187950d9e158c188411d828a0472217cbd7085e252a08ec6b90d6e0472206cd0709f503c60788145979a083c5bb85b5013103c62068119010e1ae46cb86b70baa03c408ecbcd04ce0512078c543179a05cc185820f04ce2c541cc814906e2047400480f1001e2962206c505010e1e2c27784ad0d721adc35a85d50cda150429a80390fde2f343ae8267028a083c0c383830f2a1bb482f848d076635742158013081912362238003096a4592212c0030969) (q (ReplayFast.packedGroup 6 0x18dc36986e30dc22144406889501e2236c4b280350a620d4c6d2819905be07ac52a8911004206ec2114353809e08fc01180d509222c6424b847312c903564ba86d312e503160278b190f1603546d280c5009e031c33488d90cce24f41f088bb006a148c3c586610b2a0ef411f89a10c6e1b3c20c84150e061bfc1ef89ef0b8e2be41a981b905b207a4487818d069a2c7a062c04f1632000c3c580c70cc216543338669047e008c31b86d30b96203444a80f112ea236c49f89ef0a4600d41de86ab0d52031425a84650aea1f421f0c04f01ba1e2c108c7a718c503560278b19018e19843338669050e035402780c70cc219a4108433f98f20cf4128cc3b0171035606e8b8e809f0cfc3d187b912c208fc275890d04a225fc3678f5f0f26036c2318fd90b2e05fc3df8c07004625c424b8999132e1b54424888d100a12ec4ea88b9024234d412f8d4b00062efc02783e101aa271c3da85d10e451ee63d1833f09d608fc12880230f7e305c3dc87688f7f008c14f830316e20e3454d8a43107e15ba3dcc251047e0cfc27586d1121e1e8c4b1802312e6280c367879506b22b1c45d812117b2097a3d1c6cf04a21e6e3ca87930f1b0dbc212477d8ad61f0212fc25f127d0cfe36782510f260cfc3b7ce7f0849154634f89ee867f199c330866909d608fc36782510f26008c31b8551001a0cfc3b4c0f112ea1cd64c1896513aa2442006c93f127a232c49c800d0e72239a2a8c0230ed2154219fc23f0cce198433484eb00461cd419f8769823e0e3219fc637047e19a43308023067e25cc468896f169e23b219fc4eb0cd2198419f90e489c71f84471433f847e094436787951ebe1e4c27586690cc2199c06d8005092e12ec39a847b06b21d4c27188d51a0a23c416987691a6a0cfa3b4c6610d9e1dba271c637047e094436787951ebe1e4c27586690cc2199c06d8463000a1d4c24b87470e6a11ec1ac84e311b223d4169826b0ed21dbe55d8af88ed31cf43a984eb09761bba271c753092e143c36787930b2e1b5434f85cb0ed21f944328823118a1cf42f583b7009e138c2f687c701aa2d9a3b4c5cb0d3e2df42d78d3511d11d1e469898112fa2d3c47747398b9616ba39ac23f04a21b3c3c984eb0cd2198433380050aa22f74380c6cf0f2a0d64389870118b91c4e47a88d9121e0b4c1358a0a8e031b3c3ca83590e022f94462470180461f8436fc8ed114e2754471456f986212742b74551802a0d3467f87850f06154417f856e800b00f44998963119e360c4af869f16fa251c00287e111d62a6c7a2834d05fe30c42b7c237051900164af88cf000a1f8447544eb8d9e1f6412843bb8da21c04275897284a309444d389ad050a19842ca85cb0d3e199c4a2866911c208fc5be89591a6e230c4d688e101e60bcc41281a784e6069c389836b077509464d389ad050a19842ca85cb0d3e199c4a2866911c208fc011863718c62df44ac82511a1225ac4ec850f0b5e369408f915084a323844128531093e251424288e11722230c50080350a5236fa11fc2510aae1984361823e8aaf395c1288661205619a43b786cf0aae25e44c989ab0ed2237c4a18aa916fa255c2b3cd351182261c46f89930fc223ec542853112d215bc2aec9d51229155e12886690aae236c3d688d28aaf094433085570b963b922abc76f0aae159c49f4557a03a0944330902b0ede155c07887ad116a34d44e545578d9e198433486370aba155c3d6896c8adf0bfc2b745578cc2155c2828529150a1b764be86ad8fc223ba2abc6610cd218dc3d6897d0f261f844778a850aae2574298894b139e3efa2abc2ff0b2e03cc26d8497140a242454b80eb0aad1576367898f12ea260c5be852912a61ab42ae88f68d5b260c0798a8505fe14c44b28599092e2814488856f86da2a5c07587990aaf059476a858686b72cf44d243358f5a237a142c557133d09463a3825084bf24ec368893c84a3031c3be891113321dbc49f80c7135a260c39a801d12ea15bc4d085cd0c6e1b3c083819f04be236c337902b131e27bc4a98251050a305a12fc6cf018e26b4083819f13321d444d085cd0dba1b7c49f80f110a21cd401a81c105b238d44b28739066a1ab4541835b04be07b239cc0030e7214c454288f6866b24fc36780c7135a041c0cf89a11332173471a89650ea2260c39a801d12ea15bc25d89c50922254c2988a8506691dbe36786670cda19cc0638bf320561dbc4c789a1135a421446d89990f1a2444083819f172e23dc542853b0a6a46343f78b1c8f1b1dbc33380c70efb26b436787d88edf199c3a3c7350f5a280a39ac99d13561b444d2416382c6436a036c66100d91c763308d3a8e2b19ac5784713869a091c15244a7959e129a386c5310cc219b454942ab855606b453d84d5054e0f2c57042ab85520aac156448b87a219b429d8431085a11bc245464987d2145c529461f85021e6a1a9c6cf0e06346c31a42ab8e4e325457040bf817e0a8e6188353055502fe31282a314e602fc1aa84d70c0a0f2c32442a38e261c3430f860d05461e2230fc5d90c3d1c4e31284d70e1b0f4c71142ab8b1630c453981ad0e1a0aac3938ae10e230f2c306470d986206b42c58a73099e18340d1861e8517015c35f828a8e1725d455980f08a173b8c041850a87af3bb47d283d709a91c1e0a4832a8df708c419546f7994e) (ReplayFast.packedGroup 6 0x22e272808a850b0f2c141418b8316057e0af80208317062c4ac8989128a25ac80e85f9047f09f44ca897b0eca20a20c8c0bd0555062e6b489451312062c4ac901d04fa00844bd8765087a20a44ca418b9736230c4a2823f07be0644470899f0c9600d44c48529031506460c8825f8a62294211fc49f0a6226244a288c30a5223847a684ff02ca3bb426a83b3135a19746ef4191893e14c411f81911e9a13fc0b28eed1ac908fe0c88203893e14c47a684ff02ca0f5a0c8c8e115be230c4a28035131214a41ef818b9a6226b20afcd292039056605884d28267126c58840fd82be003a06ac6950d3211e42224069864e0dd41b98008809f2db44bf4021804240740278069133e008c4c48d6912d6276468481210e322512063c66d07a229b4087838a80d3269c027899f004625644d688c3018e238403489ad0046230c063803911c2262466f89450a76035454288fc81ab26b447089a7050e122c8298994818f107456a894512d627645864069933e2b4452a826f122d013e011897b12b2269c02786690cc201a44ca40c585fe0d341c9839b02b2385c0ba406992b234d446188e1131226b43f088fd05fe2a140d38ad113aa245a027c02314ae205c6b3875b12d62764684850522a100862598021074a292c3ae88fd06161872010c4b30042013c01180010cce0642027c9a7004226542e589ad0d3e2624259800309760ebc3d689b300d223840278b7d122e2514333899f0db6084c0bd819e80d3269c4d68021132a1a7c334867307ba267a027c9950b9626b434f88e116fa2514333899f0ffe23f41768121034d00864c484b30cc219b400083af0eca03f401088fd1ad23f92010c6610cda000407e83af1fe2267c00189a7097605ec0cf8213122e19bc0408a84800b062c06a804f00421b3c00280c512d6257400e895b0f261d6c0348d790b2e3d7c282853b120a22c406d87ef128e01cc6398f270ad6177c0ee8b410dd103160628a7101a90316063800501aa008436780c518c6234c0838a4b14ae067c6978d7911de04cc4a586131169031606287ad018d063e4b788b713aa242a063c04f0406031c0c74203803a008c4d9418f800a062c0278021031e29343f7418f8d9e008406a818b000a063c10187930f2a059c06d807318e63c9c2ef8a7103b9080e101800503160354062804f134e318c684841d0b2a23842e5869f0ca216bc47e8cdd1186144c8a84203800a035402780210d9e174c69f8e9f07f2080c10885f912b108463c981150f29063e367802101aa062c002891506221d4c0c78d3f1d3e0f7c101832109bd080e29d8c9307a204d40bc8ad8831f26940c5831112f2261c06a80050406308429d82110a2623040c783051b29084648a8211050e365464f8b9c842308444c3420392f224544c389570406084647d8cdd1915080e48a82871ca6365464f88c083e7257c39e88ea83df25744848f6b11dd01a63c9879506fa059c3ae8009057611ec31940058042062c00288770eb9001606a8a710042035440b818b009e1b3c00285d30c5e06e40f782d105e60bfc03485d30d9e18bc69f82ff0376418c23d8aea8377182c0bc8d5c80d3230c4b589171886227c6d24005818a013c0108069118622d45258a57000a1eb4460406983760314027802100d223844698a4b14ae001419a41bb959e0084525800c80d32b3c0c580d5018a013c01086cf006a06ec0f98c6311fa121429482ff00d236fc31640698e4e177c2ee8069193507ce00e8a4b14ae1d6c47588ed11de238c5608505176906ee062804f00420a1c0dd899512fa263452b800503e6264a0ddc02114ae0a1c56780c5009e1d1c0dd86b1000b062c0628701000906ee14380c50f5a41144d2418b8042359c06a81ef0616008417984270376013c367813b031507ce3d686dc83df00843ae41bb8042359c367802101aa174c317875d05fe07ca09dc75b0f261e547af8a9109e2080a06ac0c5009e1b3c14287930f2a1e3409d80c501aa1b4402782850d9e1e541ac80210eba292c52b83090e2504ee06a804f018a0a14010875b1406007429c853f0a820eec12f40d580421d74185804f018a0a1436780210eba0b443ca83590f26292c0838a5706de0c244868c07084a0acc46b40c58042013c4d686cf14961d6c3ca87930eba3d7c4c1801d12ea03743cd896501b61da423d82bb0c662664062853b17b224fa062c9530ad604ea027c78b009e03c401d80c51356008c06a80c7122206ec0f7896501a22eea0f7c78b009e03144d5802118c6008c0f78b1901ba292c5ab41ef8042359a0ddc04f01e21e2c0108c630a3e144c58c8d6712c9031e0108a56818b1e2c7f9404f8da60d6c01180d50da61e2c010875d14960c2c6d28293009e2c640038c62809f008452b878b0eb614143ae830b004603546b38d0912c6125c8134021809e1e2c01080c51a6a031c14980f0818f013c01080c5047e031c3698b48818f013c0638021018a1e2c33085950cd212ec4d0803b0b9606ec2988a55150a369439e86ee8377013c063866714721e2c11f86610046035401080c50cd2236c6318529006a16544d086e10dc600ec4288d350c6e25940dd82f3034e36940cc82df03de168c3ce41bb847e008c3b44021809e1e2c010821113410086027823f004603542488b19092e1c84063866714721e2c33085950cd2))) (q (ReplayFast.packedGroup 6 0x10c03e8add112a1914896853f02da21d402d805d0082017c01f804300fa2b7444a864500f201fc24f8e0d082e0ecc1ef838b01ff13fc07f875e81f705b443a805b00ba010402f803f008601f456e88950c8a21842948cdf10fa14c407d416d80b60174020805f007e010c03e8add086a227444a864503ca221409d88a118da04843ee886110d20b7c0b687eb1bfd05b60018d6b10f104ee44287a7112903ee70686b9225901ee03e807900f6141489685390a62218443c82df1811039e02d805d0082017c01f804300fa2a9c56e407d912a06b407d87270082017c021805d007e016c07383fd02762254002807d00fe06ca09dc1e5027600e40f488950cba194443a88890882122c162413b861635e443a88950cba07a4434813b01f61c9c0f2807d00f237fc6f186610a7205b40f641e981f61c9c020805f0086017401f805b01ce0ff403e807f03d2088444c8cdd10ea2254002865d036706cc38241e98582226444a82a9058221840f480fb04e621b4570813b0e521c9c16341e9913207a443042db87861342163c07900f601fc07c80c901a221f42008d150a06449c2cb85690b8a2212160c89501f61c9c020805f0086017401f805b01ce0ff40f2807d00fe00140d987050c6e1974159887483671a7434f86a11112227433087a4827703ec09d889905a2010402f804300ba00fc02d80e707fa1d7476883eb112a001434f82e482770b8416d886904e621b207dc04100be010c02e803f00b6039c1fe80fb031a04ec1f585cb0366226444a869f13b907a6295888483670104021805b00ba017c01f813b07d603ec0c681b303d236320d9c04100be010c02e803f00b6039c1fe813b07d601f403f81b30c6e2254002869f0e0906ce020804300b6017402f803f02760fac0d981e98ca222520d9c2d1027603ec0c681e500fa01e40f481b90582177c2ee81b3194a161c0578a4510c20b6443642c185a21d84282813b03ca01e403f8631105e0f7c20b887518422a0443082df05b221a41b9886c827703ec0c6813b10ea088444c88950cba36341688ed0827704ec07d86630ba606340f282c1113234fc318825314ae20b2160c8950cc6174c32d807d00f218c40dc81e8827707941fc83fb112a0b04162813b11310b1643c887d00f601fc1a9878b18da22142b585990a0e1712160c2c11a5e2262160c89507f204ee07d818d0cb601f403c8d8d03d20b4416d81b910da089416340fb81f6088444c40fb8082017c021805d007e016c07383fd112a03ec34e869f0582222207dc0e7000a22541728885086a227444a80e70046220407d87a7114239fc3ae830b058a21f46c3860302761094548801706e20c5c5158502858b125c2cc82c485cb01f403f86370e090b163ae875b14ae0c2c282886d140a2182160c5d30b9d03ee07d8899112a109c44e834d1ea103ee16282c1013e0b9403c807b083a0d3415282fd01f6218220ec2d1069a0a92172c2e511090b061608e8311390b9628e85270a56144443c8875083a2182073c0e708d10aa63d4889c83b7320404940e7912a039c0d6c1db1131039e073875d1a5209f4525830b10f222144408869000e2182073c1ad01ce22620d6c46905520b440d685db03ca0b9416d82e110c221b4434834d1ede3c1c13982a513ae30a451d84870936188478240e788d2079444a84eb10d222142ed87a701ce3bbc450820f028a2f343738b431ebe1a9c10244eb912a221415482d310da2d0c272c7a7004111a644e8435910a1eb444a441d93ee21f2162c89d05831eac44242a98442226415482c10a0a2a12160c1e5035a18dc16042a98c6e01f403c8d1b0442226433388950082010c02d805d00be00fc0d683eb0c6e363443a85db00fa01e403f8e0d082e17a41ef86350d9e1c12110c89503b71ebc44241d9878613520d6c6630cc2226431b81ad10d20b84839887508d222620d6c6611132198c43a8637035a11a40ec41ad8cc2226417281ad10c1076644a82c5113106b620e866111320b4416d886d04e63a6c614849b0c4607640ed848700120aa415381ad066e0d2411084350d2d126e2ed86351f020b2a243c5db0c4607640ed80af001210fc349441d8cc621d4330863707be226420e84698a4e221220ec07900fe105a162c7570f52000c693889c847f25d4162896482bf09cc756402182be008411f841d1fe108fe4a289591312008480e8c85047d119e4b687ad12e90456639811488cb1e5474586ed040d118e1cb8267184601cc0378b06884f1eb4442409184e602443f38d5a884714ec3b1441b803a106613e901c882b0f0c77184d487df00742d880210cde16c21f0c19d0a0235b42b243dd8e523b2c44143d787de119c234854c87771ad452787d3090e1e0464c867115d10ebe8a98780824b06740a68149024a110c04e43a58162135206ac0130bc6035211cc239029201621bac0b70e5500561a98a4b0cce000480e834d0836005405c4373844a29921adc70b13050d4e149901c866b1754304860710a60f3c1e280d486433424621878e85272b5c33680211a92295c02681c91a123f6c2b087a709f1062e2ea86150d6a34043038b2f079e0f14039886f01a900860c582930cda00843e9901c85770a0439542938316048414988fd00423fc4694827d0c390ace1398c7f15c10aae29a8a848527062c010841b2039) (q (ReplayFast.packedGroup 6 0x6860d0813488d316cc748444f80ae312a0c8c0c5153608dc6184163817a064472c813481d7058c0758134888701cc0378e6a8883025c395443b91ee1cf44c744178852105c0c789d50e7a229a21ac8d50e7a2312214c8ed0e7a25ba10bc21712c9109e039872b012e20ba20ec97d0e7a23ba20bc90b0e7a238a1f0c58b1f410d1e06d8009068e1e5a1d1ca610f09068e26c84d51862068c09a40c7818e122a1c9c7a100410d961b2893686fb24cc325896086cb192c4bf433986fa1cb2162c60d1bda183a115c5d51a0218320c9c00303131e043c1858914c104be3d788f6825b1cbc3d7897c824b127421041238bae176405740678702019a089c1250026048c097806f094200741b283a303120fb4393811304f62bd488384750b0215fc19c90550456064c0b88157025a140c16283928723268c47a82d7121d0b165b083090a761d6415082c483270d94097811315ea15fc82a8417220d044e0c4836507460494009812f0942056c20e8dcf07c210dc26b84d103263ccc82a805304563b8c0898390883b056c1b2812f1e4615fc82a8417845616aa162c2c516a906261b28125025e12842218dcf0e123c8c10c9054824b04bc092910705020d94715412583120a04250816702ca43e40928dce83131284140807110ce059c097832f0312158a092c12f065238ac21d8451024a0162091c1230b61064e009806f09423c8c1118dcf057210dc7994123825e01bc250804902463c8c8838dcf02ce064c26b823d086e110c02c822302920ae211ec0490506158a0c9c4a107960a0c7dd4123825e128409183cb05020a0c3e58e2a82471284024812f06ca38ac3938275022219bc87a860d047a1bea00fc0e3003e3c62022c7cf0f9a325c0c9804502460c5a1fec19d026215921fdc98512ce3f9c2cc801d12ed0fae68688dd232a244a16ec53f05b90cd608e83348753252c4ea88ae874b23ac24b88ec873b34a4002878e87371b5c55843579aa619bc21e422998fa253a0f6c58918622984360878283d7070401a82d903d607b4633822906ad0e3618782e4871722bc4a38e3b12610dce03082e4807f125c5bd4025804a00fc2dc4357804a00fc1ce41c3807e070a0cbc03f004a065a00dc025007e006a18bc0250f690c3e01287b0861b009401f89c680c300fc0128060808b00fc02242e5807e1eea163c2d90f3e236a162c4a71ff1074619b81d081ab221c22980d485830584623405d89760c3c02e42a9a17224aa121c75d0ebe14d433c4221803a0e3202ec05d0851076657081d883d3024c27f402f869a2c540158aae805300bc17e84a5003a00a40d6834d01721e0c0b9802a83b302bc15341ad8eaa3f3a0c3c7550eae3134060c8db06ae263a014c2fd0eaa14f405e8029157d00ae1cd8237162900a65708729017a0762012c841004a21543d78850804f19ac1fd8537018100960148849004e20c43338841004a0074525883d104e34bc41a80071af2207a012c0251072210442e859d0e9600ac0c38e191069061e0148849004e34bc4184027804a20e4013802b1082143c0c3885d003a20f424b81e909c1061e01288391082143c013802b09cd0096014884914e200a44248d871062061c42280250056208c32b81ad0a0a14c46d08834835b00a44248d871062061c4228657035a207c542882705be2e9a0d6c0291092361c4188187108a012c29c8b911056209c186882305a6195c5d34187805221246428851104621046c38a511062141432e8dc4805306b441c822100521d444158d931082207c0c3804d148e20c441185290c9637144284187844200a43a8882b108a061c411863f04860b441768ba7104d090e11080290e922174420801d107a06b441c8a6b0ebe20d429a856b105220c20c3c221005221040d688390ea220ac6c9802b05ee20744288a6b085e20c42428b83106900a611081ad107200a40c388450c7a18fc41885791045061e0d68839044200a431b8d67106a0094013804d0eba1d6c41882d10a0a14e4325881f10462dc47048826805306b441c8221005200ac30c85c70b9a17244268845030e186c367824310ba1b5c42842438f2a1e4c81284248443215442887af1081084619b82751786090c21241ad835a20f424b874f004e00ac27481e98b3221020d9c36f0aa506b63a780270056007442e81ad10aa210428885ee835b007442e827d10a21e7c42c416d8bb2175c1d24155895623ca09dc04f11dd01e6227899b1346084c495405f928e15ac4ae405d997e1de44bc405b958223ba021c6690083176c373862d1ee2084201fc895007e22843d38884807f01e44328221113210d444e889506121d74339887500b60174020805f007e010c09d8add18aa0fac2e4875f0a0a18dc0aa8ad5028a21e42a883fc82ab44b409dc221113201e4538886481f71c941d440e7870236ba03fc1550f0501f613d8f2a80f709cc1a6900a80f301e444a406584e6019203cc1ad00f204ec4504079886a227403c887900fa00044408491000605b443a805b00ba010402f803f00862b7444a864503ca05fc3ee887110d21de40738889087a0ff4109886d00f6295203cc88502da21d402d805d0082017c01f804300fa2b7444a81e500f201fc4308cdf08e621f203fc53f150e047a03cc0fb02da21d403c850f1ad221f203cc16d00b60174020805f007e) (ReplayFast.packedGroup 6 0x25242b4895b0392165c074849d14c2285c25684331012241c49a8e53024222ca074c4210336083c2cb814512b6119c4bc8d1d1a522524050896d0f0602e435e814701d200ac483830b0961066e05088d100ee25bc210846712f2044435988ec831b09443c1411194860644051822081eb083c5258a85015214ec33c8cdb06e2057c2ff40a985fe299c5e182110582041a053c2f314fa0d840ed8f8e81470bfc1a6802f1d0e051c05c40a1814e25d40508949014615a403b896f06121d7468e867312e6226c49a40a78142111c05140a1814220fc45940a192da1dfc49a8a7112e202841818a6b12ea256c0548021014e1b3c5cf87930b2e0db48748906814f01dc731896e814301dc4b78a7112e21dfc49a80a105ee29ac4ba895b015200841b68b9f1cc5028603b842911da25bc3bf893514e225c431e85c912da14a407980a30ad21fe44838975019e256c64b844b17be0ecc1db80f5013e028405384d705ca04d40bb830e81eb0b542e180f4819f3a342748c02815301dc4b78be9061202a2051ca6f0cd225c405189490efe24d403b896f12ea193c1848a6b12b60fa45f48467004225e4694897307aa3c3c48340a98eaa24d45ed87628147028c4598c9f126a25d44b6807712de13b47398971176e256a051c96d022223b467b897509ca044447680a30b2e119c4bc8b41041e1efa051c97108ce25e44ba807712de0444476819b06061cec051895b18b224d41de8b250d3a290a051c6390b921cec3fc848f0e9e30b459d8e5b1ae6344c23583b9013e028c0548907019e41a40e1818d16a5066e2828523097a24d2088c0ab00ee25bc0888b85126904463398a6e810f04443038431010e2bbc36440878c0e10c421686b71bc101de64288d10842066c49a807712e2192c1cb829f0baa021c0a2895b07d210cc48381c104f2036e7af869308ee036a219c145179a0db4232429f80ee108414f83d5120d0e5e210820f053e2b2c483429f92e6066c49a8c8511a201dc4b8864b08420e5c0e0875111da292c14f8557183d01de0cd807686af19842e98115012f198452b8a4b14a2174c6428e7f0c060d5c31d81dd012e06ec2608a14872f0e5c2338978872f0a1c0cd8421190a1d5417483968337108464287eb1a920134336800312920724459895b1496295c476890704d610cc3e9819b12e6396c613859712e22a3c3cb8aeb06e22e62219c949088e2daa210c525004101de64286611496295c768830b1166241c47685d300ee359c4ad8a1b0f7901de64286611496295c76882d1061623b4483826b1166174c4a4831d00da28b40c68076872f25c44ba88d112ee065c4b9839707ab0db45658a550f2a31d421284f304a632ea1cbc26f120d0ba62e9866114a239fc52b83570376077404b82e90026284c35f84c107a90d5e2e986610f7a18c42128aea832f349c1ab413989ee0a0203cc07300de036a00dc7830f0a01e473f819707f6259c09c801b14e61b042c5814712aa03a448983970f221084231830720510e5e00e8f5f01b611ec7d78bad086503a61b6842105de118a00dc079027239fc0cb801b13461e143c18461003a30ec6eb86c7017208dc6b88c470f2a0db41b382a91cfe065c09c8c470f2a0db47e6801d12ee259c24b83fb01d20b0c45f851922b503a63ba80e882732a3c09c419795223c6409cd1930f2d01e600d89a30f0a1e0c00e899b02720d9c1b7836d21d60aa403c81971e322bac1cb8c3b08e202e21cbc5cd003a25dc3ba819314e6162c5188954832f1e143c1801b02720d9c1b682a921d6268c4cd85cd003a25dc3ba8967092e065c0c98722832f1e143c1801b0272268c4cd85cd06ce00744bb8967092e01e41b682a921d61dd461d80b9058603a684f872280f31e143c1801b02720db4489801d12ee22fc03c83fb12ce14645da40798f061e1400d807902720dc41b6836f003a3c6457580e880f304e41b3836d122600744bb819314e6162c03c40e98f0630ec05c849f0a062bcc0748fa5166501e64aa849100f104e621089a31352266c36885cd027223e417382fb1226153c46e4139884200744bb89a30eea118409c8991032629cc360858b028e25541cb8491032e0bbc7cd4197a212266a09cc99b0d3a179c61d86c7046e154c09c8175060e45d209ccf7f1ae21e6200dc7850ad21e0c34e8d29149e27cc4c88139028e006c47c8355136e266c4aa898509f200b45bb819689f300744bb8491072a266c2e485af0f66237418388be832f26d4449819686ab2fbc66d83672326057e23b847b03f9006e00e89771a522554248878513e6052c09c8a4f132215a43c1869d1352057c5e6801b1336176c01886e7222a2fbc7af8205175a16ea00dc9550006172431c85eb07720efc51b818d055a0bf417d820d117e237425c80a300350a9e0a58355054d13c62e986d90c11069e3d6893e82af055c16440c585da01ec06281ff034d13ae6a2802089d32d4458844e79faa2452237c99d128625a418883ac860b0f44216843108de3b0c71c8eea82c7117470282028163058c05885d713f9058e29f830502c5138649a8599126d12ae7968780832334d40c844a781e224fc2948ffe85730ae42de449b818e14c424f8a931ace37a45888aa115e5031e56a848b018e00e21f0c0b7059d064e001819307c229ca243c13509ad11d654d82c30add))))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc3be41b58f5a2442050c8eb1cb6238a021c77b00864072045c01d0cda0cd2021c043053e00742598b5f00860a740f5404383d612cc3bd80430ce6199c72281b5042e24241768273152e0194050808a842f06d425981eb0086199c0008077092219cc54282ff04863d3c2828ae502522b320dac1eb0086199c4be897f0b9219cc469863713061abc2d788ee8087260c4be86af03d612cc021800112fe2d7c2e48639149623bc2d788d3193e45fc45a8b6b15c9010e0f580430a6a2b942a08279116a04a472d40438ef640740da84b3036e2d7c143812912ba260c0f589090086085c43d874719ba194a10bc1eb1d2e327c60240438086085a143cd8703d509e652b890883d712cc0f589cf04f21cdc4c181b716be1e7c4c481451a9a3eda0dbc77b036d07ae14381ea84f307ac13c8287853e3fca13cc279130225f42e583690966273c6a689370e6e0a1c1a08df911a50a1e259873716be2d6a13ccd6903d71dec0f581b700ed07ae4c1827911de389439b84b309221e7c4c48a85149602a42a1819f028a26044e5866103d625fc109890884f30a1c13c8ff280fb041c179824d00fa29f423f8b80853f352449b830b096600746b48ed11a9a07244ae8129075a25fa14ec66d009a292c70f41eb8ef607ac25488d283d7380c49b865d09661ff44bf800112da333c0a2800503d509e6259842f003a25b424884b316be000c50841eb990a234c02689371ad222d4259842f0ae6124400181eb097224245078a8701022d1a13bcea100a62d62132c8ef11ce23a456488f084bf10bc45688af116e297c60d88b4814f151c19e80a684bb22a44808e931219096e14e88f484a3262c46b8eb71331079e0e08aa303cd017602e901c849739b47524217803a176c373862f0c5a0fe41fa89e90413092c666405d8412017400e8217122a2d1c3ad8d1f0a6a14ec460844722f9085e00e8077041201744c3875b0a6a150463d420980ba199c339899d11be26ac1048915042e09bc4d242338b9239e210bc209122a261c00e8077028a0c444b482170ebe0c2c645421780ba082448a853b0a823fac4ab420980ba07be33386730cda0bcc1218151943210cc107405d928607bc02e899302a218441048145205608444238956842329ac6b3820b861219e2104c1ef02a2250c460801d00ee0c44581896882a3082c4ce8209128607bc02e88c1130e007403b8151134a1b9c1084151918229c446f8035130e007403b856d0ae226ac4c9864f0b7e205433f869f000a159c37886f304661c14004896904ba096c0a883e506e5082e4ce820b134a08244c3894303de2304294805d0b7e26ac00e807714e2085c37886f3230608cc18889690b8a27540b5891505e62ec411cce07072908ce3798d67084a18847a64217933a29c400e856700ed084673f87950f260db42128c0b1229082e0f788c1130e007403b814512d22d0c2ae4209928607bc02e8987118214a400e8003088e12644ab41ef9286261c00e8d350616000c22389570a3607bc4ce8ed1093107be00e80771a6a255c2488943130e146c3088d6908dd017646089ab190a237c4a18987003a01dc0f788fb14962adc05482ff150a01744ce819f19be25a40a28a6b010226940018957122a124410941ef930e250c4608529190a237c4d5865d0b7e0a1c104899d19be25a40f78d671dce1c32104c987003a01dc104800712ad082664288df128626ac32e85bf156e19842e9898704be25a43de850f03760ecc69a8c39118107be4c3801d00ee111c323895683b71cd445e41cb80de0dec1f641c384ee3b2a0dfcfdf0ba6198453b40ad842e260a049c13f0125029605280ad071906b600084a1146905b64bf816d12c1066e4c0896302db16742cc8021003a01da094c77b203a0e242cb87971de2165c1b6849506b2083c00e80770b322604094897f02da13844c1826f11a6327c3398a4b03dd05b61078981003a01dc24b83e91cea30cc07841298b2e0dbc1b88a8f0011046e1b881be81cf3f4484f40298a0a1d5428a89b50a323ce4288802912fa0f440d681a3017629cc0738daf02da162430682390f05039e0d184c70f0100a679c8511130600a43d489ea80533ce4288898301ce079401485e70eaa26d46948bdc81cf3ce428885050a2a1d544da851911a6039c1e6811b033503a639284d281cf1d547e7811b0eaa14644da8f390a22234c074850509b202ec02c812913021454073897d006e1d044c1864d0386116c65b843107be19ac5d0897e83873ce428888d301d21e02094cf390a2214143aa89b511a603a428c8ef913d6070c26c80bb0251070e08d8f390a22141428a8755136a234c28c83cd0337016405d8173060e321a08dcf390a22234c08d81ac8253275c3c0411b81d20d3c3c240e98eaa14641838755136a03a46188fce81d3141428a8755136a146408d8029196a3ce42888265033603a433885b112fa25b422784971c4e070c094890883870d3c1328629094904a64bf85c90e661d045bd40e9806e04a403980e90755066e1328057006e1d043358715033632f448481b9099e09ac16b82be823702ec0a38c8680531d5428c80290a2903a601b82f501d2016443183c30336072c88c811a83370824119820a81d30f3424484308143362c33c8d1e80ef1084233897912da028403b896f033634a468e8145041e) (ReplayFast.packedGroup 6 0x26201fcd29014e1b1414181130be2176c14f85c7026a2aac083803e855b034416e403f8a62017403e8fd900ee029c04b89d31e521dac5aa803f0ced0aae1c7875e854b0a0c10c8c3100ba041c7f9429f8506029c36285f10bb61a4409a8cd50226087410c8127011a04ac02c800904f20a9422e845909aa14ec14f42a5814e1b142f885db026a335404682830432049c02c8279043a04ac0048691022603a426b853b08ae0a7e20484810f2a16da089c21d0432044c7ab8f23001211dc72683fd064a1c7a141c0a70d8a0a0c14287270eda0a02142ccd502620cba141c0a70d8a0a0c142828799aa02341974285850a0a0c05386c5026a1c9c13a82810d360e84268853f1dc637243834285814e33bc143828513ae164a142cf3315490a0e1428283050f118422986968507029c1428cef05050a1605386c5026a134c26b853b050a29d2141c0a70d8a04d414182bb1e0a2bfc2c984d68507029c02c86c5026a1c9c2ea87c30b2603a426b853b14e909fe1bd83790131029e1b38d29014d09e62988d64814f3fcc02e407d80fa029a0acc1350a7e0562053cff3014d09de02e82618086322212ec35b12a5092e2f08687024e0cb2053c0a700b9017e02f87b2847b09e4193423589a2195426b42178bca17c20fbc19f125507d601089b083db0bac1398ddd09ea1eda091c5d90ba6048c88c82eb049507ae2eb871083af39fc547829683970cf41b38bc30f2a1bac62341b196ee2f340d841af8d6a293c5308a17079e08aa0d1c1ed1f45059e2bb915c82bb31942288161001f04fc007410f82c2072a084c36d11460594059407792ea25b403b87af12ed02d609a82db0169024e1d98b2480d309ec0348093065d040612a816708fe0022035c36300d5024604880e302ba13bc7be888319e2140a043c04300b9019e33185d315320f4456c80871dd614ec0d181eb00ce1ad4080810f16c21b9c30f880f0211043e33185d31532019c35a80871dd614ec5b086630ba62a6403380871dd614ec2d881a303d627fc37381f70e86156c087823d19e9019e04380670c3e040633183d103462b641fa810103ea104a087c1a30cc60f4456c83f5020207d4319406783460f445e381eb0cc6174c54c883b1e2a019c087827f1989068e33185d3010e068c159872a8203021c1e886630ba62a64080867508da417a0d1c6630ba60f4456c8d5d02fa043e2e9872b010f0f4441d866315b2174c54c8381042e06bc74f8087021e068c26c87eb1e2a1b9c5b0410f897e198c2e98a991f4214ec7e7408789860e041e886630ba62a6404381d70d7e00e465e408789860e0433183d10ba6021c01c810f10b63f3a10bc3d1026a069456c41eb8bb20b8a05ac13509a2134c1e680b500b106d60898261050204c41978e4d043a00220b7c909012e3104489409789ce025c486816f03d614ec10b890b036a231c6948a850d1616a20f5c9111212085c0b78097121a06d446381eb1152240433c8cdf1ace241210bc4e702de025c48681eb036a00e446388a9122224240fe890119be241406782a3093507f6245853b07a20a8c31284d082df085c04b81b51206010c48a81eb000205bc48384910fba113204bc911121207f40da8fd30f4e245448b83710f2e056c04b82ff005d025e48487a7122e07f47e989151ebe1b9c487837104fa241c0da88c703d622a447187e11216025c697873083fb06d446389111fa6245411a827d12121e9c48b834702fe1bc4547847708f607f469f890f12160444271423592223a046288908836b29c44848235036a245211ac23515aa097413e89e684bb08d456a8495046a2b5448281eb0612108c12e4235920607ac4868309190a1d7c3ae890b0ce6085c4808543108e051434541eb9a6a000c4818043122a0c2c0f5890b0ebe14142a0853912020ef413e816f1f6d085e48b89110f4e24220f5c30b10b62404481875f1da214e4486849510862412059c0b31595075e53980bb034505464dd828281af0ab4152827715c102862e9866103ad01d606e88bd131e035c46d4043814208d41558075050e24440a889990ea208d4050821700861fb446d8aed038205140028c1f1341010e1438043042e00740f5807684f303f41964213920224ec109893c81b7083c08e85d501b6311c3c8817101c9028605080430f5a23da050c0a1042e007403b80431ad2001c24640a184f201d4094829f01420a7c10b801d00ee001c021418f831e257a14fc07502a23f6410b801d00ee1dac2488737115222e4453826b053e0afe58788b6853f321445388b102a222e403a88a91fb204a410b801d00ee1dac24880430e6e390445b829d0b9a22ec0458b5d11590a7600e8077092222a45bd88a682a3054411ac12904f201d402184b30f5a2e920a8c1ab042d03961858399072a08d461140818bea3eaa03ac27900e9012e02582f9188e347c3118f9280eb020410b8151053a01d40728798853b3d8c21240758de21bcc7b68339001230f47b4888300ea0dfc28140e58672200c201888301ca140a0a8c08109660bcc52a8f410a85020610b808104f212cc52a81510a850a1e3d6804284f3010c3d680dc82a33a9c0a8408194aa020410b853514ae2b2c33c842509e612da040cd69190a010c10b848d14ae01f452a80810f5a23dc5bf82df11b5090e47380ab1159085e1c9804283d7)) (q (ReplayFast.packedGroup 6 0x42d429884d5050237a46b340678a62127c00a8a2f09fe11ec3f58406802b29c4046806b0d3a029c2e980150cc201f4033871d079602ec14080848177174c27887bd08860772053c0a700d61a7401f8cc70f060172053c03f00d6029c663805d0d3a12ac00a40a780d61a7400a871d07a63cca035c06b0cc2005403385d3011a29c40df849f01f604640dd4017916a005c49b406b94e2005401f807d1a5e0c4c053849f0a6218ac6b4901d0b222804201806a814f29c400a8d2f159e00fc0468755014e07d43fd805d015e1eb43a340af91ee26844c7873911b5029e53880151a5e2b3c046803f00fa02663b487a70e8d02360bd805d01523fca045c8a513aa233a00bc1290d96257200ac017002a010c0bf805c80e320244af4017802a010c02e817b13e200fc03e8a711b3e0cf4035818d0ba61984149831d084e39a400b4015802a18ac02acc8f0041005603e80971372015400a88e9128e27c4466803f12a201dc4a987e1129a35241d440158152005202ac05502f602a402e8a950041015603e89b9119a00fc4a888e9014225343f08952807f00fc02a805d008626e4466808d0116253403888e91646254a045c08b01320082045c07d012e0234308805500ba010c01f89b913e202a40a2808b0392036c1c5409980aa0174021803f1529023602a805d008600fc4a78c890dce041a038c05500ba010c01f89b913e209d419b8c9d175228ec506832703a2030c09e801101fa02ba02acc7900aa05ec01f89fb13ae1af404c83af0ad20f640a3814100e21cac19688830d0a041c4f8807d00421da458a830b0f4e387a038c9d7075e050435a89fb00fa1ca405d86850656095406a80e1014e01c423f847d0119029e3428683050200fc4f886fd0572029a070c03f13e201dc05d89d7075e05044fd868506560354010877106b21b3c03e832081ab1bb413f40bb93ae0ebc01f83d900aa27ec04c82810b220c7c035843f0d35029e394840113a20cec27b40998e4e092a046c4fb0a0614e4579405580aa27ec4eb838502820eba02ac03f13e2087c06a8780807f0414053803f026a12840ae820f203900fe01f80a70e2e026405d82810576049c098812b0d1a2da41938055011a162480e408d9e62164a02ac7170176026404682bb01d20154098803f02562da403b807d012e041407f40bb8132029c66a85e1064a038434c83a1017633bc6e340bb8132335419285e101c21a641d084390e2e02ec13a8235020a164a070c09919aa0c9405380e119de11844eb805d036e164a070ccd504ea026407084d709a204f432a40e1878e0f2c0768059046e044c07084d28227335404c831b014e14fc11340ed80a604143664099807e029c1418cd504ea0264342832b093a03b41e3905481db135c26881490ca90266053803f0506335438b809901da047426a84d7020a044a08ec3c702b20162089c53b0176017402a8cd5007e13242c98439027211f420586e71fe503b6053803f05060264070ccd504ea34d477140bb8226279205ac7a100b90266053803f0506178438b805500fa02640a4814b0176050c19581b50f0e03b410e868f01c20f0c1e584cd01690386053803f0506335402a8139195211f429d840b00121b9c08e4099814e00fc141809907421a3c67784d68133029c01f828319aa178402a86990632038429d8099095a2da4376840b09ee13240a7815b0f2d026602a807d014e00fc14185e101c214fc07687170d32044c03b8cd5063242b404b85b701321e1c07fc05d004214145aa82ad112d02662648147027205a423e809881c3029c01f828300a632a42698151078630c405ac05d1fe612b43af820b0eb5015601f80a700fa127c38b80b501fe0154093828280ab127c2988ca900aa17841e183cb07420e7c10190ad09fe13ec14d840d01c211fc2de40ff816a127c38b803f014e03fc02c827903d20864141c28117260aea10cc49f01fe016413c8cd504ea35a477141e9811a33542f0843921d903fe05a849f0e2e14c4053821901fe1344601828702b31c9c14083a11c3903fe053849f0a6202d407f83450432015c0ac8e2b050227942c94159814e127c29880b501fe0d1410c80570e2e0c6c142859281ff0864193832b0e4e0a0470e89e5074e07a205ac49f0a6200fc0538681053e1a147ac8bcf05760cac05a805913ae03fc0ac84d51ad237220acc531093e0e7c27d8555089d03fe298849f09a2300c1cf80ff1b9102d60298cef068500fe053807d0d8a04d41418219007e1c9c14080b50a62056414f805919520f0c1e5839f1ad2080a14fc4610de9056634989c3087232a402c411d8b6e05a205ac283007e0c9414082750e4e029c3628113043a04d403e8d29020e16dc05a853f01da05642668ee300aa050c0b48009087e1a4c09c83ff023a32aa0acc07d007e1c9c05386c5026a0a0c10c8113050202d429f80ed020e16dc192821d02b2135c14f8693087210fc02c8bd501310a7e05386c5026a056426b807d007e1c9c141821902260a0405a853f01da041c2db8d29064a08743448461027201640a3816900120ffc08e8a3c82b300fc1408d2915fd02d66948aff09a2330c23084530d2500fe05386c50506044c10e8219026a01f466a85f11556176c348829f06520a940ac803f09a2134c05a8bd308ae42d40678409020e0aac2db848102d2) (q (ReplayFast.packedGroup 6 0xe0c5d2879500ea251c4a689511a422c7203ac2af0afa033472d810a80d71e2c3f78a4b005601747ed805b055e000c0208d1d1fb202342b48c051772019e15780e11cb60a7407d88b680b71e2c3f78a4b11d6016c47488ef20fa141c372404d800200743c58061000600546a4866d009a295c52587ef012e301c015805d00d6019c049807511d6396c453409381c2165c0cd81d7184e05b203aca571496019c3c587ef012e00ac02e8fa30ad2007403b8e1f0ece292c3c587ef14ae025c00a8c071fb6000c0338c85003a03843a98e5b21fa174c26f83df1a1618c40c18ec680cf1e2c3f78a57012e3f6c00e8947115e343c502402b9fb6010c0948074800301840008c8506a5000603080931d4e295c0338195187e000401082770242295420f80b7015200ac1a783511eca015c3f38013175a06141ba40c5802a067c1368405225d015e17982c9109e2ec2015c2f300ae34743c4802b187605d41b5815680af0a347b28057175d02de17987270e5202dc68a8a6117f202e43c28147005502a67ed800100ee0bcc16580c9112e328c447409380c2019c04980a900ba018413040a98cce025c010806104fa0484069875b039234242b087a7159a2b9a049c067024200046848021002a067c04b835d188603843c7839b140d02360008bb280eb31dc4a34067a102361c0109021012e14d47748a85191e019c3d388ef11a625f40cc81e712fd019e03a88f680c3019c030853b011a024c5428d87004202a402e87a1018902a66c380210a7600540cf827d1a522b540638a5500ee031404b90210b3609441808b48812734bc046853b16aa34a452a8ee90ded023629d8015033e2a143af917f0fd60b4404688eb12ca233c4af8a3f00ba1f846948962811b14ec3ad86371a5e1fac8bf8a8514aa025c0a2800504a2024c04688da812714ec542917f0fd634bc0a28251015210d446a88d90d3e024c29d917f150a1fac46a8a55012e34d4697814504a21d44002849f0eb618dc65484d50be6142a054c53b14aa025c542917f0fd634bc0a2825117e600143ad86371cf101860338933020e24dc49f8061034628a43b7821080cf02a449b8d2f0a76136c070875f05e60c2417f830b0072019c062801d00ee125c4c1897f11a625f420e88ef027606646948a8b00b9031629d875f05e6025c184898312fe234c722826f1a522602054c0a9018a14ec52a40c581520bcc0688d291a6a350452b80c501fa0f54083cd8f004103f6473893f14e23b442ac40d1834e0172054cd35012e136c00a819f0eaa041c01c80a90a76034413e8d2903fa2a143af8d2f05a2044c1ac835d01f9044e03b8097002a067c13884db0ed21b7c50589d5021722943f088b681a3025c26d805d01a2007403b80ff8f5a076a07dc5c91171034602e8015033e00843eb80d1058e3512054c097020e1d4c46580a9115a034416c80fb002a03fc0cf41078612108c05488ad01a22f0420d8076820b34a43df40ff803a13aa07ecc7503e903ee5df807681c300540cf87550ef21dcc07040ed8b960e1a074c79322d61092070c077003a07d206ac5cd070d033646789631f16259205dc0a9017622c2054c50f0151030e6a681c9128e343c1d640bb8a5224ca058c01d00ed02a628988ac810f1d4415f407d8ebe0b342a1406b802a19b40c540499a6e0cca01fc5691789008e01f8023009214c43af82110612068c469806111b50126011893312ca233c4ae83091a6a1d74458806118ea1efc1ac88eb05aa0122030c7ad00b901264b189650fea00540cf875104e20a4415a8025838a071c3218751019603340128ba08047008c01fcd29028a0e2402e402383ca0abc011805d000a2fac0f28d67034619e2011c02306ca2604002803e8047008c0248d3519d501260e0875101e60b642988015033e09c45428133152500fe0e08751183d008e0e081e5002a067c3a882af12c624cc1be802311d6047c45882d90a5200d43d68483009238cc01f404984e2033415b403f80c21f240e08df6804717340e08751002a067c13882d3166230546bb831504de054c69a83e700c222c43e480351bed0056035808700fa00540248fd9007e12ec011817f0b2200140108d091601021e05483d91372288404340a9815201ae035901c81533ba429f8309144215bc63c40a787e2091a035c049002a00fc1b38c7480cf14ec336830480930124033853100d6021602e8043233d01ae4f8803f067d019e0338049002a00fc035802302f635a419e8a210b2231e40c68c31186a30ec24f82110462021420a823d042d01ae0338049002a0174021806b12a6320c4a788cd129a02a482e408d8466263a035c06b2039021624f801500fa09d41408af309fe0fcc1cf8a9280d7127c024801500fa2f0c69a82110b6a01ac1408af3021613fa035c107178610941278d3506ce02a424f832f064e372413c8f3280cf019c2988ee880cf26e4021805d07b205ec4f88077009201f404b85791ce61e14198826500ee16b412f4049990a01244f880770006005401f84bb00fa00140338491008601740bd87fb0b2204ec010902f06b22822033c049002a00fc03e81bd012d012624f85310092004c1e584a31952019c04284c500d5021626a8057053e02c2035c03f0626164a033c5310092127c1e584d51952175c5e78ee28093127c024849f00ce) (ReplayFast.packedGroup 6 0x412c03a825a806b002c0eb81ab004a29c400e80170bb61b9c66d8f5f01022bdc1a3402b8016075c73f81ab004a29c400e80170002103c3af854300560dc4040834708f6364400581d7035629c473f80170002103c3af854300560dc41a3847b0202009400e808101ba028456781c9002a301c04b8077000603843a38af9209615ac561807080571e5401e8171188d009600582f3035600d200bc41b1a6a009400b802b03e63ca4694843b083a013420b402b802e002c03b8025002a067c01582f3009e01344b288f7131e268424b826d006a00ec3bb404d804a002c025804c809f34a45a1901c80970bcc3aa87a7009501360058a71002e2f72025c03503e900ae00b800b14e200042078acf00ee00940268d2900560264010402b80ee01346948097002e002c5388001081e2b3c69a802503ae06242cb869d00961d1c05d802b00ee013c24b80cc809f000420780bb012e01dc04590c90fc2063a026c0971a6a0094000805d071204a40ed84970f5a33a445a402b805623aa025c0170002103c56780ae807b08e41cc403594ae0db40eb87950c460422012c531004a017452a8097001606ac010874d002a067c1ae801715aa34a4002827d00ee03845048c6e804b005c0058531002a067c7f9814514e21d7c16882991dca43843d686ad1679005e000840f0016198440b8d6714ae025c01280770346017407f801680570e9437240258016198452b8c850002103c6b385d30f7a06e404b8ed105a200540cf801d0042310c031400b8836002c01a803d0a0a00042078d1717ad002e0158035007a23a4026804b12a6002c0a284e48017254c2728953001600144a8804b1ad222bc000840f14c6253c4a6863d04521fc400183d5012e1d445cb88cd061200945d080010c7a10442f5402585aa1d44000863d002a067c1368c1f0e0a009412c82b501f20d64699404d805600d401e804d1cbe0174642819700b60f54027405b805600f44a984e50069013e4668001081e2bb4002894f1cf2025a026c04b201a051401081970169012e4a78001081e030a01ec001081e1d5401e804d03ea012c69481a307aa00145f980970ed2013c2e08022809f1d5402681f5009634a41ea8097006a00f4000840f1a6a02ec03b816d12c22ed445c404b807a017401a87ad00ee012c764404d80ee00d42cd803d0002103c3d38965092e129a025c2bd000100f62988a55006a00f40109021012e01dc2cd80b5002a067c1ae80e1073900f629884db0002103c69a8a551ace2a4c04b80cf02c6008c0d18ec900b900d60158001081e1d5401a84db129625fc298803d03ea008c52a8096807b14c469a8a55002a067c04b835d12fe1d24298912f11de000420788b515260b546ea8b10806b00d4000897f12ba26043a783e9007a2e844c1403d92fe00043218982806b00ac03b8001129625fc4ae8d291a6a125c02e88b502523a4a015c0770002103c259804309220174015898312fe190c01a8d4d12ba1d3c1f48ba11302065c68e803f12f900d6000804300ba00ac4c1897f0c8623bc259800300ee124420780e11ad210bc45a8a0f007a00843a48b0512fa321421e88d3009e260401a82df05e62e841ef80f7016e2ad485e403d896625fc00180e1028a0f545b6402b8966097401580010a3601dc2b584b30006124420784b5077a091425c88f11ad202ac12f402b80021214021805d005612cc001807709220054642843d07aa025c603804b009a016c02f830b0966000c2488001081e00f428d856b0dee12e404f85c502d6383a02fc0970966000c07090fd1cb61bda026c04300ba12cc0158c85087a000c03b8491002a0f5460380e1012e05542b58d690f6643f2025c04300ba12cc0158c85087a01dc24883d5012e3f643a88d6917a100ae01087a706b500363d3898e8003000449b893f09ca01840008931008601740258145001a0bfc52582211da21efa006c04b028a00040308931008600344568015033e00ac13882af00ba09f453f800301c2239c12182d5051e0cc40c68c8505d2084a025c001001a22b401580611262010c02e827d1266138472d400d80c20004498804300ba09f400a8d6920fa18dc0258371068e013418e866903ae04440af800c809b01840008931008601746b4827d126600540cf802b04e20abc53f800301c224ec4ef8939190a036c109404b80020184498804300ba35a46a6830b20fa09f403b89370ad629fc00187950f2e11fc623820702e20e64072820113ea045a015c001012e355c1b68a5715961e5423f802b1ad2012c059820700f204240b88c571a3100ae0308001012e29541b68d5700fa150c30183d480030004015809705e607bc3ae402b809a0004030802b0ce6199c035805f0fba2a147a7805d0a0a010c094808c80bf0184000878b00d61fbc026802b0cce000c0908fdb00b6017c37288ea80bf3f6c001878b0fde016c04682af1fb2007403b805f00ce22c202fce5b00bd016e00a819f04e2016a02fc05f12b901ae6b485350ebe0184000804d005605143338535150a19cc00a819f04e2007403b800301c20b44128806b031a0cc43f1849102aa16b4043406b802a01ac02e402ba1c629a4015406b80863492015c015033e09c43c580030fde00ac02dc597041e024a015c05b0f161fbc00a819f055e0074001802b00ba1d74184806b031a)))) (q (q (ReplayFast.packedGroup 6 0xf6a073c0f5002e03ec026826b004a039c07f81018546035a07fc0fb009a09ac01280750d3a03fa073c0fb009a09ac01280750d3a039c07fca9d01ad039e07d804d04d6009434e80e701fb290c02440e78ef6039a07dc0fb01af037c02440d186c2034c0688f33221a0164193822d042a07ac06b400b80164072073c0e70162407207dc0f5002e1a7463c81f704da0094173834d0f0e15a4151802b00e236a206ec2251f81036e0b080dc80ef036c83d807681eb179c07a40f98f66008a07bc65911b6197c49f40f5809e012c34f801681bf013c350804a802708240ee86950d36004c35d847701bd03ce012812f11dd03c616681cb035d01fe1348c07067a01fa032c0650326022a048c013012102e62eb80b881d7152c2c740e78a961632072c54b175903862a5844881bf152c22240dd8a9604da03bc56500ed036e2af807681af04c403b40d38afe01da068c58300ed033e21b8076819b161403b40cb833a01da064c63f046502461758090818f0e842fd40b386da02ca062c2f101bd02961d180048033006405240c38ce2078a05dcf39007d02e65708122816f1e0c00240b5893e1422057c34d069502ae1298744815319c40d440a78b1237ba051c59f00ad028680480168137444c0154099a0da07d204bcfa900ad00ce019805a8127038c7ca400180020e42046c00107d5022e00080e6810f00041af408580020fea00dc0010035020600082c480fb00044f0407980020d5200fc001003d01d600082a880e700046eb407180020832037c001039d01b6000913c80d7000487540698002410a033c00116c50196000903480c700047e640618002401a02fc0010a5901760008d3880b7000446e40578002261202ac001102101460008544809f00044d1404d8002244a025c0011351012600089ae808700044a0403f8002259a01dc001136900d60008548805700044aa4025800223e2011c001117d0086000867a803b00044cd40178002264200ac0010cf9004600089b6801f0fdc1f9833907c10036000894112aa211c4c8400b801601bc039837704f600745628f17049e01a2005c00d104209ec1bb82cf00161cac0c281df0c4e2b12005c27b06ee0b3c00e800f03be0604005832f02c20932007c27b06ee007461e83ed013600441118327027e003a008c377187a09ec00e8053001f0044087824c801b09340b28425188e2b12005c327001e0cba002cfcf00031d54000840f001600340028015002e07d41078a7106ae03d200bc00d002a34a48cc4015800a00940118097004a00540108017083601dc0cf802b00ba1eb44b289a1131e421439f402b801600340c88a42804b002c55b8004802f002c0028ab700160034010895d000a012445a8017012e008e5388022802f106c03b84970002145c00b8a048047002c0068005009200840754005800a25fc4cc802300ba00ac2724023800a3b22010c00b08e6003200bc00d00160bfc5358597000a05b40eb8129004a3422002c0050002103c00b81e50c22008c33c803500ba002c00682ff14d60e22002c001081e005c0f28611004619e401a805d0042136c28b8129000a0fbc72a8076800b0004207801703ca18440118679006a01743cf800b09b604a41f480210a2e192c0024035801a02fc00540239496002a002cb170c9208fc00281ad012d005e00b802180460084078800d1a6a1e9c45a40238002002c006801d00ee34d454288b517b236c200bc0170c22008c01a86110046125c20c80768047002c00682ff003a01dc015849714d6296a00bc0f30c22002c00682ff0002103c00b803b1496008c5358097119e0194139836d03f2287402b403b802e00d6010800b001a0bfc5358db6802f00d400b8020806b136c308802b00ba04a474980008057002c52581050019005e0008517002d009613e805c802f1e2c000901d04fa168403b400d802e002c17f800101ba021413e8a4b150a0d346b481c90c6e14140158021006a00ec334800d07821724558400d80560084012800c8077002c042834d04fa0094051818c806b0154015c00b010a0d34525827d004a005c17f8111017205cc0538288804b005c04280510015005e00582ff002e010c02e8a4b069a009464280d70c02290a012c001081e002c00b804300ba2a142a18025028a0882012c021004a0036006897c804b002c00b804300ba292c010827d00ee1244000840f0c6e0d3421782ff078217242e5802b0f4e09f40058999004a2682015c27d001625fc4c0802594e2028a00bc94b00160004207875512a6323c0fa8a851496150c0a287ad00ba06ac3df400b8002103c00b802b006a35a413e8077001629c40128021000600540cf80c5191e124401d81fb0cc2174c7688a5705a2025c036835d0e9a28b4733817702f207c4120803f0b3616942d384af0ffa283c186886b056a0ed40658316807f002c000840f002e0094010802b14e200d46b480c5191e00ec3308a57012e1d3400a819f06ba07ec00280e10f1d00ee5fe87a70a1a25f201ac00b005629c413e80250042005c000840f1a9a072418e803b0ed232343d380348077002c0158a710002103c00b831d04fa07240128d4d004229542a180dd191a012c01ac97d11a623bc00087e1130200fc68e402ba03a00960128097001629c400b8001081e06ac0eb80a10b2e00ac1858bbd006a) (q (ReplayFast.packedGroup 6 0x3b8c019404181e6004400c8087011e01044c788db130602540498952812b14748394093933244ec0c4404181e6004400c8065011a019c0478041031200ec008849f03c2024c282829f006e1b1c212823704620dbc12b86cf0f5e05bc4be88d3019225fa049c0f3002200640328186807703cc0088019010e00ea047c06701e6004400c80650356023601481868027075c73f80b10dce176c7af801315ee0022008c06700220226565836d0f2a11fc01680891efe1be4623809304c63f14191862881130bbc1b68acb0f2a11fc1668b7916d23474103815b024a0b2475f83950fbe1a642298a60805b0bbc56581ab03a60422008c02d000203cc04480110e82260c04689530a3a2902046c02d1306000403380f30112004483980290a4e127c02f893e8077019c07980750075022603380f3005a2444135898f00ca02c43a081ab002a25944d0849701d900b6016808d00831ebc020407596ee2f3421282968083019c03280f301621d044be8909129625fc713826b09222c3a00ac1d7035639fc37380410bb6072c7af866b001211ec00a8a58805b1ebc016405f9a52062461d852f014e00dc363842500ea33fc0d9402d80ce34a4046818918760004079897d12fe022424f805f08d214bc053802d006e3d54363405f893e3ef4282805f053e00dc18380a5084a0dbc092408d8002019c07981ab0f5e0226014874112fa19345204079916a23bc077894a805f0bf4017406f8006266447b88db0032137202ccc25009d01560fb87791651010e35a8781149e05342ea86950d2608bc50b805880771d040148a40802b364437381cd002a18b201bd1a509f900ce0478b32804f1e9c0fa400d892e012c3d381f500360cf459f81f6800302ac00080b48017052c00540018002298400680b6801714dc01b8c4501510006055808d0016010c01b82d100aa15a42c4845d0006026c000866b004e33e4659803f0076002459d8171013e31c410381d700cd000602a85890136033424880ab008600cc012801d000201bc0fb877900ce06bc0d880a11c8200fa037c00d18f10006055801d00d6162404d80cd0922000c019802504d603540004055801a1e02021c043013202ac024c04b0f4e015a021c0bd01560034024801d18f2010a024c00d0312026c05880ab011a06ac03c8063000201242e980b8809302ac019802504d6212c05040458ba62c82021c0b1015607dc3bc80bd001a062404d80570ad6010c28d849100ca00cc012826b0ea22f1400b8fa30036298450b845d04563094000400d801a002e019809500160092006c067000a02c40558049007e125c031809d00660094135808b001a34a402e8073070d003602480630162027402280ab0066009413580a10d3a026c425804f00f2003400e4049816202740558033004a09ac0508049013606ac035801d109606c4027404980ae127c2998049008f006c14f8a60808b02ac012809d0142022c34e8033081e019c0588057008e000436180730186136c0d5806b0022011401580a714c2006a022c04b003a1b443ba8055092215ac2f58ba1077e0ee41eb806f18ce17b43e682b1008a022418b40c380ce02c402380010eea02ac04e807300660094135808b007e018c5fa404781560b4404e8067016200cc012826b0142022c05e8d2913ae011c04d807902e60e5400e8367036207dc01f877913bd02f605580b580ae012602587ad009102ae01982d701e502a629b8818813b00cc03380f305ae0014042ca7306a2006a03dc537190d00ce0268033121101d605a80a704c60dbc3f9406d82e602c401b80a90ce23e8c0618a7300b2036403d8459086210ac63c87250e4e175c086810315d6036c04e403381e61ebc8a6401985c200ca007c08b0e45002e16a8022800f037c02480f5002e068c0278085003a012c35186a501be01242e6807703ea02c43ba800b00ae1a74015856b00da003c021851b000e00740258643016200ac2488003009e1b445218025003e01340358ba107c612e46338018803f2b2c1b680e901563e7a007c00b00ee07d4058804f0eea021400e85cd00da037c024869d017a01ac0078007804600ac05880571486001c012400f809e0074025807501c614dc36885cd084a007c0ea805b1106191427f83df0c2e003a03ac53701c601d422a81d50df20ce43cc40bd80ee07d400580b1009e1dd4042801d0b9a1904015406d8056000c036408581be012407a80170ba61a7404280b98cca1e92042c08500ee07d406f804901ea005c0d185d301621a747d1801b0356298422e860d01230a2c0be80e51425021634e80df01f901ee2ec8c1c80ef1e2c03340759106358427e8b6f02cd002e07a801701ce002c04280d700ea07dc136802501720bc4015826900ae0d347b7807b03da313c04f81a503b20f24048803f007602f406580cf019a01da05ec70f0ad62cea042c69d18f2035a005c0e701ea005c34e8085017a276c012826b009a03443c3800a81a303d400b80e7010a02f44ed802504d6013419e800a817b09a40fb807504da0bc40128e3f017a0d2472c83d3090d0216073826901ea005c34e808501a603ec4ed802501a209ac02640fb83ee01d4785826d0049021607a8017010a07dc13681010049021607389db004a09ac02680850fb6002a042c0e713b60094135804d0fd202142b487210e36) (ReplayFast.packedGroup 5 0x19c00080af069a2a6c0588011000603ac029814b028e2c547b7802f05a201c401a8029003200dc46d84dd133100660338011000200d41108009153602bc05880eb028e00bc00c805100e200e41a68053162a0b440018a4304d22ae475c8605197a03dc3ab403780060102014c00100ce2a6c52180af016200440758035044200a40a5834d03863dbc02980091cfe075c1338d71040900d6000800900ce2a6c05780b1002203ac0a3802f00e20d340298b1505a2000c52186b5030d0066000800900ce2a6c05780b1002203ac0a3802f02963dbc1a68053162a290c03a822107ba00a4395801915c20e7c1e28035006e13fc2da8af280531c9c2fe8eb88033019c03a81ab0012000405780b10e562b8414a860b00420fcc1d880c708f20382008c009000202fc00882d1003200a4060812d01190066000806700220b9c5218a9b186208ec11b81a1058634a4057834d035600643c98aeb006e140c7bf84cb15e641fa00cc4250b6a0dbc84e400980ce00040578a9b01620bec00880eb00ce000454d8a4305f604941b7837100120d9c1a682a702961c9c7e49185187629645b48792802311d4521400180ce0194008803b0002010c014803d0032236c4cc857b122100f61b680b30f2a3dfc3e980f100410066079803b0002006402180290079010e000803b0022068c021898312a61474037404380ce01d40798001003200ec00881a30086007c038803c8087019c03a803b00223e8c0d180650162002c020c7af121225fc713894b1302124461340018076019c0088fa303460194058878b0e82022400087ef001601044888983133225944a980ad1ca622f402180d51341010e0d187d300862da41dd81ff023501060338089000200a4020400b980e0d9c03f400180ce0044044800100763e8c2b481a300ca03cc058800b00f2260c4cc895309221ecc45e84b9060e41cc04f821b00da01ea005cfa3034614140388521060e01b40058c8680f3019c0448041800200ec079803da0e61ebc051403b80ce00447d18569034601940798e7f0356075c014803b06da0224059815b007a0bc402080bb0f5e22f458589528083025c03c403b80ce00440eb859703461e2c0d587ef0052174c73f80f301621d04000803b0082259426f907307be18dc150863101ca1102020c067035600ec000802901e641cc3d780968077019c0eb85970022068c0d585d31f4615a433281150f4a04941838e1f0f5e17da008c03b00ce023c020836d0f2a3dfc565801100ca03cc623801f00fa0064038818680fb0db43ca8f7f1596311c00f847f0df209240c4849f18760374530849d014e00ce22f807d0106))) (q (ReplayFast.packedGroup 4 0xfc5c681f6801f0004012800b009e016c006c0170fc2012a004c6071636183a003c019000e002402b800b004a019c05881a31f46006c015856914c2124450b845d0926003400f80f8801b3e8c004801b14c21174565836d0f2a11fc005803d040e174c61e828a800f0024005805b010e005c033802f011600940cc800d000e01cc2f6400d95960db43ca847f01621e2c02b800b16f234a466d8075018a1fbc0158b350045002e008800b00c601a4016806080170044004803f001a00540fa80b11f46021401781930036125c044800b14c20cf4229845d03ee0114115877900b20072006c009004e002400b800d003a1724008803f009a00a4027807703ea02c424b8775005e0094135800e805f00241a6801a805300240268017001a00742e48011007e01dc0fa80b11a52072c24b800300a9009e044804903e900560048048801b00240088057002e00fc0258015009e009c058803101e6022c0064015802a019a008c067002202240d5806a8023004400cc009069a006c03340118012009403380b100ca02240d58075009a0074027826b0b9a1dd400881a30031004600480670356007403a804f01621dd42e6802501120134135806500220066518802a8023019c03a81ab0012062424f801b008e30ec02f8a61093a14cc01940098012) (q (ReplayFast.packedGroup 2 0xc0d1800d00b9000e00080070016003c03380110006013c00987d3035e0082001c0010056019c0588491001e3e8c0018025000e0134135800b0eea006c0428c2714c20d3c00e845d0012174c0d5866301220202008c33d0035003e000802b004a002c003804d002e019c0588491001e004c03a81cb003a) (ReplayFast.packedGroup 0 0x50032002c000805b004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2195263 : (runProg 6 (evenMask 217) (s2195263,get4 s2195263 0) p2195263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  intro h64 h96 h112 h120 h122 h123 h125 h181
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2195263 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3925,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z996,Z1786,Z2580⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3997,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1260 121),Z2005,Z2727⟩,⟨⟨Z557,Z4065,Z557,Z557⟩,Z1415,(R Z2221 u123 123),(R u64 Z2868 64)⟩,⟨⟨(R u65 Z830 65),(R Z4142 u112 112),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1586,Z2361,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3944,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1051 u69 69),Z1837,Z2626⟩,⟨⟨Z424,Z4013,Z424,Z424⟩,Z1309,(R u121 Z2096 121),Z2755⟩,⟨⟨Z580,(R Z4082 u112 112),Z580,Z580⟩,Z1466,Z2237,(R u57 Z2928 57)⟩,⟨⟨Z876,(R Z4158 u120 120),Z876,Z876⟩,(R u65 Z1673 65),Z2394,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3963 u112 112),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1110,Z1892,Z2652⟩,⟨⟨Z468,Z4030,Z468,Z468⟩,Z1360,Z2145,Z2797⟩,⟨⟨(R u70 Z668 70),Z4110,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1513,Z2269,(R u57 Z3000 57)⟩,⟨Z907,Z1720,(R u64 Z2438 64),Z3380⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3979,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u96 Z1191 96),(R u70 Z1951 70),Z2675⟩,⟨⟨Z507,Z4047,Z507,Z507⟩,Z1390,(R Z2192 u171 171),Z2820⟩,⟨⟨(R u71 Z727 71),Z4126,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1561 96),(R Z2325 u125 125),(R (R Z3102 u122 122) u123 123)⟩,⟨Z949,Z1748,(R u121 Z2531 121),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,Z1796,(R Z2589 u122 122)⟩,⟨⟨(R Z391 u137 137),Z4001,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1289,Z2038,Z2736⟩,⟨⟨Z564,(R Z4069 u112 112),Z564,Z564⟩,(R u96 Z1419 96),Z2225,(R u57 Z2915 57)⟩,⟨⟨(R u65 Z837 65),(R Z4146 u112 112),(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1618 96),Z2372,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3948,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1069 6),Z1847,Z2636⟩,⟨⟨Z434,Z4017,Z434,Z434⟩,(R Z1319 u122 122),(R u121 Z2104 121),Z2759⟩,⟨⟨Z616,(R Z4086 u120 120),Z616,Z616⟩,(R Z1477 u125 125),Z2241,(R u121 Z2944 121)⟩,⟨⟨Z884,(R Z4162 u120 120),Z884,Z884⟩,(R u65 Z1681 65),Z2419,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3967,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1146 71),(R Z1902 u69 69),Z2656⟩,⟨⟨Z474,Z4034,Z474,Z474⟩,(R Z1371 u123 123),Z2154,(R Z2803 u120 120)⟩,⟨⟨(R u70 Z676 70),Z4114,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1518 96),(R Z2275 u112 112),(R u57 Z3010 57)⟩,⟨Z925,Z1725,(R u57 Z2490 57),Z3545⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3983,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1216,(R u7 Z1976 7),Z2682⟩,⟨⟨Z521,Z4052,Z521,Z521⟩,Z1403,(R Z2196 u171 171),Z2844⟩,⟨⟨Z735,Z4130,Z735,Z735⟩,(R u96 Z1565 96),Z2329,(R u57 Z3110 57)⟩,⟨(R Z974 u148 148),Z1754,Z2560,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3933,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1032,Z1803,Z2594⟩,⟨⟨(R u65 Z403 65),Z4005,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1293 u154 154),(R u57 Z2070 57),Z2745⟩,⟨⟨Z568,(R Z4073 u120 120),Z568,Z568⟩,(R Z1450 u157 157),Z2229,(R u57 Z2920 57)⟩,⟨⟨Z849,Z4150,Z849,Z849⟩,(R u96 Z1634 96),(R Z2378 u112 112),Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3955,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1093 70),Z1851,(R Z2644 u123 123)⟩,⟨⟨Z451,Z4022,Z451,Z451⟩,Z1330,Z2112,Z2765⟩,⟨⟨Z625,Z4102,Z625,Z625⟩,Z1481,Z2252,(R u57 Z2949 57)⟩,⟨⟨Z894,Z4166,Z894,Z894⟩,Z1687,Z2424,Z3317⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3971 u120 120),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1153 71),(R u70 Z1938 70),Z2660⟩,⟨⟨Z484,Z4039,Z484,Z484⟩,Z1375,(R Z2164 u122 122),Z2807⟩,⟨⟨Z686,Z4118,Z686,Z686⟩,(R u96 Z1523 96),Z2303,(R u57 Z3014 57)⟩,⟨Z931,Z1733,(R u57 Z2506 57),Z3696⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3987,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1229 57),(R u71 Z1993 71),Z2689⟩,⟨⟨Z526,Z4056,Z526,Z526⟩,(R u96 Z1407 96),Z2201,Z2849⟩,⟨⟨(R u96 Z771 96),Z4134,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1570 96),Z2333,(R u57 Z3117 57)⟩,⟨Z978,Z1773,(R Z2565 u178 178),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3938,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1039,(R Z1825 u164 164),(R Z2618 u179 179)⟩,⟨⟨(R u65 Z411 65),Z4009,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1301,(R u57 Z2078 57),(R Z2751 u125 125)⟩,⟨⟨Z575,Z4078,Z575,Z575⟩,Z1459,Z2233,(R u57 Z2924 57)⟩,⟨⟨Z860,(R Z4154 u120 120),Z860,Z860⟩,(R (R u96 Z1638 96) u128 128),Z2383,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨Z188,Z3959,Z188,Z188⟩,(R u70 Z1100 70),Z1884,Z2648⟩,⟨⟨Z459,Z4026,Z459,Z459⟩,Z1350,(R Z2140 u170 170),Z2786⟩,⟨⟨Z633,Z4106,Z633,Z633⟩,(R u96 Z1509 96),Z2259,(R u57 Z2953 57)⟩,⟨Z898,Z1701,(R Z2430 u112 112),Z3321⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3975,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1163,(R u70 Z1946 70),Z2664⟩,⟨⟨Z501,Z4043,Z501,Z501⟩,Z1383,(R Z2169 u122 122),Z2813⟩,⟨⟨(R u71 Z720 71),Z4122,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1534,Z2309,Z3098⟩,⟨Z939,Z1743,(R u121 Z2523 121),Z3897⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3993,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1252 121),(R u71 Z2000 71),(R Z2696 u120 120)⟩,⟨⟨(R Z552 u140 140),Z4060,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1411,Z2214,(R Z2855 u120 120)⟩,⟨⟨(R u65 Z821 65),Z4138,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1575,Z2341,(R u57 Z3124 57)⟩,⟨Z984,Z1778,Z2571,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3926,(R u65 Z21 65),(R u65 Z21 65)⟩,Z998,Z1789,Z2583⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3998,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1261 121),Z2016,Z2729⟩,⟨⟨Z560,Z4066,Z560,Z560⟩,Z1416,(R Z2222 u123 123),Z2869⟩,⟨⟨(R u65 Z832 65),(R (R Z4143 u112 112) u120 120),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1614 96),Z2362,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3945,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1053 u69 69),Z1839,Z2627⟩,⟨⟨Z425,Z4014,Z425,Z425⟩,Z1312,(R u121 Z2098 121),Z2756⟩,⟨⟨Z587,Z4083,Z587,Z587⟩,Z1468,Z2238,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z878,Z4159,Z878,Z878⟩,(R u65 Z1675 65),Z2395,(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3964 u112 112),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1139 71),Z1895,Z2653⟩,⟨⟨Z469,Z4031,Z469,Z469⟩,Z1362,Z2147,(R Z2800 u120 120)⟩,⟨⟨(R u70 Z670 70),Z4111,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1514,(R Z2271 u112 112),(R u57 Z3001 57)⟩,⟨Z911,Z1721,(R u64 Z2451 64),Z3382⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3980,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u96 Z1194 96),Z1958,Z2676⟩,⟨⟨Z510,Z4048,Z510,Z510⟩,Z1391,(R Z2193 u171 171),Z2821⟩,⟨⟨(R u71 Z729 71),Z4127,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1562 96),(R Z2326 u125 125),(R (R Z3103 u123 123) u128 128)⟩,⟨Z950,Z1749,(R u121 Z2532 121),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3930,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1002,Z1797,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z396 65),Z4002,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1290 u154 154),(R (R Z2061 u112 112) u120 120),Z2738⟩,⟨⟨Z565,Z4070,Z565,Z565⟩,(R u96 Z1420 96),Z2226,(R u57 Z2916 57)⟩,⟨⟨Z840,Z4147,Z840,Z840⟩,(R u96 Z1619 96),Z2374,Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3949,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1086 70),Z1848,Z2639⟩,⟨⟨Z437,Z4018,Z437,Z437⟩,(R Z1320 u122 122),(R u121 Z2106 121),Z2760⟩,⟨⟨Z618,Z4087,Z618,Z618⟩,(R Z1478 u125 125),Z2242,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z886,(R Z4163 u120 120),Z886,Z886⟩,(R u65 Z1682 65),Z2420,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3968,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1148 71),(R u6 Z1923 6),Z2657⟩,⟨⟨Z477,Z4036,Z477,Z477⟩,(R Z1372 u123 123),Z2156,Z2804⟩,⟨⟨(R u70 Z677 70),(R Z4115 u112 112),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1519 96),Z2276,(R u57 Z3011 57)⟩,⟨Z926,Z1727,(R u57 Z2493 57),Z3613⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3984,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1220 57),(R u7 Z1978 7),Z2683⟩,⟨⟨Z522,Z4053,Z522,Z522⟩,Z1404,Z2197,Z2845⟩,⟨⟨Z739,Z4131,Z739,Z739⟩,(R u96 Z1566 96),Z2330,(R u57 Z3111 57)⟩,⟨(R Z975 u148 148),Z1760,(R Z2562 u178 178),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3934,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1034,(R Z1820 u164 164),(R Z2615 u179 179)⟩,⟨⟨(R u65 Z405 65),Z4006,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1295 u154 154),(R u57 Z2072 57),(R Z2747 u125 125)⟩,⟨⟨Z569,Z4074,Z569,Z569⟩,(R Z1451 u157 157),Z2230,(R u57 Z2921 57)⟩,⟨⟨Z854,Z4151,Z854,Z854⟩,(R (R u96 Z1635 96) u128 128),(R Z2379 u112 112),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3956,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1095 70),Z1880,(R Z2645 u123 123)⟩,⟨⟨Z453,Z4023,Z453,Z453⟩,(R Z1344 u155 155),Z2117,Z2766⟩,⟨⟨(R Z627 u69 69),Z4103,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1487,Z2253,(R u57 Z2950 57)⟩,⟨⟨Z895,Z4167,Z895,Z895⟩,Z1693,Z2425,Z3318⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3972 u120 120),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1155 71),(R u70 Z1940 70),Z2661⟩,⟨⟨Z487,(R Z4040 u112 112),Z487,Z487⟩,Z1377,(R Z2166 u122 122),Z2808⟩,⟨⟨(R u7 Z703 7),(R Z4119 u120 120),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1525,Z2304,(R u57 Z3015 57)⟩,⟨Z933,Z1736,(R u121 Z2516 121),Z3854⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3988,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1246 121),(R u71 Z1994 71),Z2693⟩,⟨⟨Z527,Z4057,Z527,Z527⟩,(R u96 Z1408 96),Z2203,Z2850⟩,⟨⟨(R u96 Z777 96),Z4135,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1571,Z2335,(R u57 Z3118 57)⟩,⟨Z979,Z1774,(R Z2567 u178 178),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3940,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1041,Z1827,(R Z2619 u179 179)⟩,⟨⟨(R u65 Z412 65),Z4010,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1303,(R u57 Z2081 57),(R Z2752 u125 125)⟩,⟨⟨Z577,Z4079,Z577,Z577⟩,Z1460,Z2234,(R u57 Z2925 57)⟩,⟨⟨Z863,Z4155,Z863,Z863⟩,(R (R u96 Z1639 96) u128 128),Z2385,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z189,Z3960,Z189,Z189⟩,(R u70 Z1102 70),Z1886,Z2649⟩,⟨⟨Z460,Z4027,Z460,Z460⟩,Z1353,(R Z2141 u170 170),Z2787⟩,⟨⟨(R u70 Z661 70),Z4107,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1510 96),Z2263,(R u57 Z2954 57)⟩,⟨Z900,Z1704,(R Z2431 u112 112),Z3372⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3976,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1170,(R u70 Z1947 70),Z2665⟩,⟨⟨Z503,(R Z4044 u120 120),Z503,Z503⟩,Z1384,Z2170,Z2817⟩,⟨⟨(R u71 Z721 71),Z4123,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1546,Z2313,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨Z942,Z1744,(R u121 Z2525 121),Z3898⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3994,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1255 121),(R u71 Z2002 71),(R Z2698 u120 120)⟩,⟨⟨(R Z553 u140 140),Z4061,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u96 Z1412 96),(R Z2217 u123 123),(R Z2856 u120 120)⟩,⟨⟨(R u65 Z824 65),Z4139,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1576,Z2342,Z3158⟩,⟨Z986,Z1780,Z2573,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3927,(R u65 Z22 65),(R u65 Z22 65)⟩,Z999,Z1794,Z2586⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3999 u112 112),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1263,Z2028,Z2730⟩,⟨⟨Z561,Z4067,Z561,Z561⟩,Z1417,Z2223,(R Z2882 u184 184)⟩,⟨⟨(R u65 Z834 65),(R Z4144 u112 112),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1615 96),Z2363,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3946,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1054 u69 69),Z1841,Z2630⟩,⟨⟨Z431,Z4015,Z431,Z431⟩,(R Z1317 u122 122),(R u121 Z2100 121),Z2757⟩,⟨⟨Z610,Z4084,Z610,Z610⟩,Z1471,Z2239,(R u121 Z2942 121)⟩,⟨⟨Z880,Z4160,Z880,Z880⟩,(R u65 Z1676 65),Z2396,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3965,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1142 71),(R Z1900 u69 69),Z2654⟩,⟨⟨Z472,Z4032,Z472,Z472⟩,Z1365,Z2148,(R Z2801 u120 120)⟩,⟨⟨(R u70 Z673 70),Z4112,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1516,(R Z2272 u112 112),(R u57 Z3002 57)⟩,⟨Z913,Z1722,(R Z2457 u176 176),Z3384⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3981,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u96 Z1200 96),(R u7 Z1965 7),Z2677⟩,⟨⟨Z516,Z4049,Z516,Z516⟩,Z1395,(R Z2194 u171 171),Z2824⟩,⟨⟨(R u71 Z730 71),(R Z4128 u120 120),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1563 96),(R Z2327 u125 125),(R (R Z3104 u122 122) u128 128)⟩,⟨Z951,Z1751,Z2537,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3931 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1003,Z1798,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z399 65),Z4003,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1291 u154 154),Z2064,Z2739⟩,⟨⟨Z566,Z4071,Z566,Z566⟩,Z1421,Z2227,(R u57 Z2917 57)⟩,⟨⟨Z845,Z4148,Z845,Z845⟩,(R u96 Z1621 96),(R Z2376 u112 112),(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3950,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1089 70),Z1849,(R Z2641 u123 123)⟩,⟨⟨Z440,Z4020,Z440,Z440⟩,(R Z1321 u122 122),(R u121 Z2107 121),Z2762⟩,⟨⟨Z619,Z4088,Z619,Z619⟩,(R Z1479 u125 125),Z2243,(R u57 Z2947 57)⟩,⟨⟨Z889,(R Z4164 u120 120),Z889,Z889⟩,(R u65 Z1684 65),Z2421,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3969,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1150 71),(R u6 Z1925 6),Z2658⟩,⟨⟨Z480,Z4037,Z480,Z480⟩,(R Z1373 u123 123),Z2158,(R Z2805 u120 120)⟩,⟨⟨(R u70 Z679 70),Z4116,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1520 96),(R Z2297 u173 173),(R u57 Z3012 57)⟩,⟨Z928,Z1730,(R u57 Z2499 57),Z3644⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3985,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1223 57),(R u71 Z1988 71),Z2687⟩,⟨⟨Z524,Z4054,Z524,Z524⟩,Z1405,Z2198,Z2846⟩,⟨⟨Z746,(R Z4132 u112 112),Z746,Z746⟩,(R u96 Z1567 96),Z2331,(R u57 Z3112 57)⟩,⟨(R Z976 u148 148),Z1763,(R Z2563 u178 178),Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3935,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1035,(R Z1823 u164 164),(R Z2616 u179 179)⟩,⟨⟨(R u65 Z408 65),(R Z4007 u120 120),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1297,(R u57 Z2074 57),(R Z2748 u125 125)⟩,⟨⟨Z571,Z4075,Z571,Z571⟩,Z1456,Z2231,(R u57 Z2922 57)⟩,⟨⟨Z856,Z4152,Z856,Z856⟩,(R (R u96 Z1636 96) u128 128),(R Z2381 u112 112),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z161,Z3957,Z161,Z161⟩,(R u70 Z1097 70),Z1881,(R Z2646 u123 123)⟩,⟨⟨Z454,(R Z4024 u112 112),Z454,Z454⟩,(R Z1345 u155 155),(R Z2138 u170 170),Z2784⟩,⟨⟨(R Z628 u69 69),Z4104,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1488,Z2257,(R u57 Z2951 57)⟩,⟨Z896,Z1695,Z2427,Z3319⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3973,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1156 71),(R u70 Z1941 70),Z2662⟩,⟨⟨Z490,Z4041,Z490,Z490⟩,Z1378,(R Z2167 u122 122),Z2810⟩,⟨⟨(R u71 Z714 71),Z4120,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1526,Z2306,Z3052⟩,⟨Z935,Z1741,(R u121 Z2519 121),Z3866⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3991,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1249 121),(R u71 Z1997 71),(R Z2694 u120 120)⟩,⟨⟨(R Z550 u140 140),Z4058,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1409,Z2205,(R Z2853 u120 120)⟩,⟨⟨(R Z787 u112 112),(R Z4136 u120 120),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1572,Z2336,(R u57 Z3122 57)⟩,⟨Z980,Z1775,Z2568,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3942,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1045,Z1828,Z2621⟩,⟨⟨Z417,Z4011,Z417,Z417⟩,Z1306,(R u57 Z2083 57),Z2753⟩,⟨⟨Z578,Z4080,Z578,Z578⟩,Z1462,Z2235,(R u57 Z2926 57)⟩,⟨⟨Z873,Z4156,Z873,Z873⟩,(R u1 Z1644 1),Z2388,(R u64 Z3265 64)⟩⟩,⟨⟨⟨Z190,Z3961,Z190,Z190⟩,(R u70 Z1103 70),Z1889,Z2650⟩,⟨⟨Z463,(R Z4028 u120 120),Z463,Z463⟩,Z1354,(R Z2143 u170 170),Z2788⟩,⟨⟨(R u70 Z664 70),Z4108,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1511 96),Z2264,(R u57 Z2955 57)⟩,⟨Z902,Z1707,(R Z2432 u112 112),Z3373⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3977,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1176,(R u70 Z1949 70),Z2666⟩,⟨⟨Z504,Z4045,Z504,Z504⟩,Z1385,Z2179,Z2818⟩,⟨⟨(R u71 Z723 71),(R Z4124 u112 112),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1547,Z2317,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨Z945,Z1745,(R u121 Z2528 121),Z3900⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3995,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1257 121),(R u71 Z2003 71),(R Z2699 u120 120)⟩,⟨⟨Z554,Z4062,Z554,Z554⟩,(R u96 Z1413 96),(R Z2219 u123 123),(R Z2857 u120 120)⟩,⟨⟨(R u65 Z826 65),(R Z4140 u112 112),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1578,Z2346,(R Z3183 u190 190)⟩,⟨Z989,Z1783,Z2574,(R Z3923 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3928,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1000,Z1795,(R Z2588 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4000 u112 112),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1269,Z2035,Z2733⟩,⟨⟨Z563,Z4068,Z563,Z563⟩,(R u96 Z1418 96),Z2224,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z835 65),(R Z4145 u112 112),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1616 96),Z2365,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3947,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1056 u69 69),Z1846,Z2633⟩,⟨⟨Z433,Z4016,Z433,Z433⟩,(R Z1318 u122 122),(R u121 Z2102 121),Z2758⟩,⟨⟨Z612,Z4085,Z612,Z612⟩,(R Z1476 u125 125),Z2240,(R u121 Z2943 121)⟩,⟨⟨Z882,Z4161,Z882,Z882⟩,(R u65 Z1679 65),Z2398,(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3966,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1144 71),(R Z1901 u69 69),Z2655⟩,⟨⟨Z473,Z4033,Z473,Z473⟩,(R Z1370 u123 123),Z2150,(R Z2802 u120 120)⟩,⟨⟨(R u70 Z674 70),Z4113,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1517,(R Z2274 u112 112),(R u57 Z3003 57)⟩,⟨Z916,Z1724,Z2488,Z3385⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3982,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1212 u120 120),(R u7 Z1971 7),Z2681⟩,⟨⟨Z519,Z4051,Z519,Z519⟩,(R u96 Z1402 96),(R Z2195 u171 171),Z2843⟩,⟨⟨(R u71 Z732 71),Z4129,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1564 96),(R Z2328 u125 125),(R u57 Z3106 57)⟩,⟨(R Z973 u148 148),Z1752,Z2541,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3932 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1004,Z1799,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z402 65),Z4004,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1292 u154 154),(R u57 Z2067 57),Z2742⟩,⟨⟨Z567,Z4072,Z567,Z567⟩,Z1428,Z2228,(R u57 Z2918 57)⟩,⟨⟨Z847,(R Z4149 u120 120),Z847,Z847⟩,(R u96 Z1625 96),(R Z2377 u112 112),(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3952,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1091 70),Z1850,(R Z2642 u123 123)⟩,⟨⟨Z450,Z4021,Z450,Z450⟩,Z1322,(R u121 Z2109 121),Z2764⟩,⟨⟨Z622,Z4089,Z622,Z622⟩,(R Z1480 u125 125),Z2251,(R u57 Z2948 57)⟩,⟨⟨Z892,Z4165,Z892,Z892⟩,(R u65 Z1685 65),Z2422,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3970,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1152 71),(R u70 Z1935 70),Z2659⟩,⟨⟨Z481,Z4038,Z481,Z481⟩,(R Z1374 u123 123),Z2161,Z2806⟩,⟨⟨Z682,Z4117,Z682,Z682⟩,(R u96 Z1522 96),(R Z2299 u173 173),(R u57 Z3013 57)⟩,⟨Z929,Z1731,(R u57 Z2503 57),Z3651⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3986,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1226 57),(R u71 Z1991 71),Z2688⟩,⟨⟨Z525,(R Z4055 u112 112),Z525,Z525⟩,(R u96 Z1406 96),Z2200,Z2847⟩,⟨⟨(R u96 Z768 96),Z4133,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1569 96),Z2332,(R u57 Z3116 57)⟩,⟨(R Z977 u148 148),Z1768,(R Z2564 u178 178),Z3916⟩⟩⟩,⟨⟨⟨⟨Z35,Z3936,Z35,Z35⟩,Z1037,(R Z1824 u164 164),(R Z2617 u179 179)⟩,⟨⟨(R u65 Z409 65),(R Z4008 u120 120),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1300,(R u57 Z2076 57),(R Z2750 u125 125)⟩,⟨⟨Z574,Z4076,Z574,Z574⟩,Z1457,Z2232,(R u57 Z2923 57)⟩,⟨⟨Z858,Z4153,Z858,Z858⟩,(R (R u96 Z1637 96) u128 128),Z2382,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z187,Z3958,Z187,Z187⟩,(R u70 Z1099 70),Z1883,Z2647⟩,⟨⟨Z457,Z4025,Z457,Z457⟩,(R Z1346 u155 155),(R Z2139 u170 170),Z2785⟩,⟨⟨(R Z630 u69 69),(R Z4105 u112 112),(R Z630 u69 69),(R Z630 u69 69)⟩,(R u96 Z1508 96),Z2258,(R u57 Z2952 57)⟩,⟨Z897,Z1696,(R Z2429 u112 112),Z3320⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3974,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1158,(R u70 Z1944 70),Z2663⟩,⟨⟨Z493,Z4042,Z493,Z493⟩,Z1379,(R Z2168 u122 122),Z2811⟩,⟨⟨(R u71 Z717 71),Z4121,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1532,Z2307,(R Z3076 u188 188)⟩,⟨Z937,Z1742,(R u121 Z2522 121),Z3868⟩⟩,⟨⟨⟨Z315,Z3992,Z315,Z315⟩,(R u121 Z1251 121),(R u71 Z1999 71),(R Z2695 u120 120)⟩,⟨⟨(R Z551 u140 140),(R Z4059 u120 120),(R Z551 u140 140),(R Z551 u140 140)⟩,Z1410,Z2211,(R Z2854 u120 120)⟩,⟨⟨Z792,Z4137,Z792,Z792⟩,Z1573,Z2340,(R u57 Z3123 57)⟩,⟨Z981,Z1777,Z2570,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3943,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1048,Z1833,Z2624⟩,⟨⟨Z421,Z4012,Z421,Z421⟩,Z1307,(R u121 Z2093 121),Z2754⟩,⟨⟨Z579,Z4081,Z579,Z579⟩,Z1465,Z2236,(R u57 Z2927 57)⟩,⟨⟨Z875,Z4157,Z875,Z875⟩,(R u65 Z1670 65),Z2389,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3962,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1105,Z1890,Z2651⟩,⟨⟨Z466,Z4029,Z466,Z466⟩,Z1356,Z2144,Z2796⟩,⟨⟨(R u70 Z667 70),(R Z4109 u120 120),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1512,Z2265,(R u57 Z2956 57)⟩,⟨Z905,Z1710,(R Z2433 u112 112),Z3375⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3978,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1187 u32 32),(R u70 Z1950 70),Z2667⟩,⟨⟨Z506,Z4046,Z506,Z506⟩,Z1389,(R Z2191 u171 171),Z2819⟩,⟨⟨(R u71 Z726 71),Z4125,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1553,(R Z2323 u125 125),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨Z947,Z1746,(R u121 Z2529 121),Z3901⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3996,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1258 121),(R u71 Z2004 71),Z2700⟩,⟨⟨Z556,Z4063,Z556,Z556⟩,(R u96 Z1414 96),(R Z2220 u123 123),Z2862⟩,⟨⟨(R u65 Z828 65),(R Z4141 u112 112),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1579,Z2360,Z3204⟩,⟨Z990,Z1784,Z2579,(R Z3924 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2195263 ok2195263)
