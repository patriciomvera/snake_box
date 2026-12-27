import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2472481 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1135037413527748780) (lf 286739) (lf 286739)) (node (lf 31338833174565) (lf 3391829) (lf 31338833174565) (lf 31338833174565)) (lf 8338874188302428700867) (lf 122610245001371)) (node (node (lf 99516339658901) (lf 1728691) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685025453) (lf 3416479) (lf 12685025453) (lf 12685025453)) (lf 12175256455500821782594) (lf 69825364418639)) (node (node (lf 120407060603027) (lf 141304359002353) (lf 120407060603027) (lf 120407060603027)) (node (lf 29140480991253) (lf 1785946) (lf 29140480991253) (lf 29140480991253)) (lf 15101206735) (lf 15504023779)) (node (node (lf 123156108132504) (lf 3277089) (lf 123156108132504) (lf 123156108132504)) (lf 138001528627387) (lf 119311441748119) (lf 62129454227497))) (node (node (node (lf 147339658756124) (lf 69826438291535) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716705222823) (lf 3490139) (lf 101716705222823) (lf 101716705222823)) (lf 15369674949) (lf 51133398294557)) (node (node (lf 87421443301523) (lf 1153058409375531192) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449600047) (lf 116558433779736) (lf 7449600047) (lf 7449600047)) (lf 7315529805) (lf 140202699612319)) (node (node (lf 4093911069) (lf 3195139) (lf 4093911069) (lf 4093911069)) (node (lf 828761849185206420) (lf 139652204838996) (lf 828761849185206420) (lf 828761849185206420)) (lf 6107586627) (lf 13134568224772871192612)) (node (node (lf 15235080355) (lf 3244331) (lf 15235080355) (lf 15235080355)) (lf 68723570860061) (lf 66526963769429) (lf 132506789388457))) (node (node (node (lf 5570207763) (lf 13577312605488510992464) (lf 5570207763) (lf 5570207763)) (node (lf 8560118009301034107016) (lf 3408231) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007486173379) (lf 139103053766869)) (node (node (lf 84628054252196339615170568) (lf 141304224768237) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1369121227842879528) (lf 123156577386536) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1695823) (lf 12986944728738600452128)) (node (node (lf 1302559) (lf 3178765) (lf 1302559) (lf 1302559)) (node (lf 31339638497305) (lf 125359358771296) (lf 31339638497305) (lf 31339638497305)) (lf 46734814781461) (lf 1892455)) (node (node (lf 125905424130211) (lf 3359035) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022027194524) (lf 136903762043033) (lf 1630363545496207402))) (node (node (node (lf 29138736029715) (lf 141303419314353) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703019) (lf 3424627) (lf 3288703019) (lf 3288703019)) (lf 14027366537) (lf 9298167940976408625308)) (node (node (lf 7969714099905612644488) (lf 210015244501054) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11289668610479358230546) (lf 136351522422836) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 13893198023) (lf 9445746397716005191888)) (node (node (lf 12819095707) (lf 3227925) (lf 12819095707) (lf 12819095707)) (node (lf 1116994424494424216) (lf 138554572243056) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 8117540287063797563540) (lf 131407143526567)) (node (node (lf 56628003266595) (lf 3211591) (lf 56628003266595) (lf 56628003266595)) (lf 5570601027) (lf 12765570287955625001034) (lf 62129722662957)))) (node (node (node (node (lf 1335443) (lf 7584211023) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 3539285) (lf 57727649128485) (lf 57727649128485)) (lf 55531042086981) (lf 8191345281055680184474)) (node (node (lf 810733705035423890) (lf 206716307046456) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 15906349229) (lf 3539325) (lf 15906349229) (lf 15906349229)) (lf 981897982156300482) (lf 123710025195727)) (node (node (lf 120409073901723) (lf 141304358904033) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363446580124630417428) (lf 1966192) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16174948557) (lf 15504007331)) (node (node (lf 2885984291) (lf 3227941) (lf 2885984291) (lf 2885984291)) (lf 105015911211163) (lf 999917878962176198) (lf 132506789404901))) (node (node (node (lf 13691617436) (lf 132507192058031) (lf 13691617436) (lf 13691617436)) (node (lf 97318121808009) (lf 3342687) (lf 97318121808009) (lf 97318121808009)) (lf 56630687883331) (lf 68725987057749)) (node (node (lf 118208171548823) (lf 17114816731) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040468655) (lf 125354526933016) (lf 16040468655) (lf 16040468655)) (lf 100344827939109294114947140) (lf 8265145767599913156766)) (node (node (lf 6241624093) (lf 3293443) (lf 6241624093) (lf 6241624093)) (node (lf 12416606359) (lf 126458199326806) (lf 12416606359) (lf 12416606359)) (lf 14295916739) (lf 128108474425509)) (node (node (lf 1351717) (lf 3211569) (lf 1351717) (lf 1351717)) (lf 11658900734477227884572) (lf 12691900407449987498068) (lf 16712081641))) (node (node (node (lf 3422773267) (lf 13577312605488242360368) (lf 3422773267) (lf 3422773267)) (node (lf 3959808043) (lf 3359083) (lf 3959808043) (lf 3959808043)) (lf 14027382981) (lf 123709890928845)) (node (node (lf 84122774184073) (lf 141304224653501) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849705) (lf 136350717116456) (lf 132503030849705) (lf 132503030849705)) (lf 7449747535) (lf 123710025212113)) (node (node (lf 6375612447) (lf 3293453) (lf 6375612447) (lf 6375612447)) (node (lf 1405154423310975000) (lf 138553498501216) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 12544200349672429731860) (lf 61029808365639)) (node (node (lf 99517413531813) (lf 3522875) (lf 99517413531813) (lf 99517413531813)) (lf 1432179320012783646) (lf 16711885013) (lf 1941613))) (node (node (node (lf 29139004497941) (lf 9445818464107209818288) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703013) (lf 3252619) (lf 3288703013) (lf 3288703013)) (lf 15638143185) (lf 69825498701915)) (node (node (lf 7969822190145161560200) (lf 141304358985919) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12148170899) (lf 116560715481146) (lf 12148170899) (lf 12148170899)) (lf 16040714439) (lf 9445746397715736690848)) (node (node (lf 14966841503) (lf 3277079) (lf 14966841503) (lf 14966841503)) (node (lf 34638710399003) (lf 139654889193596) (lf 34638710399003) (lf 34638710399003)) (lf 990910679573102740) (lf 1071984270166999206)) (node (node (lf 11342766243) (lf 3162443) (lf 11342766243) (lf 11342766243)) (lf 6644359235) (lf 12765570287405265141786) (lf 68726792429613)))) (node (node (node (node (lf 1122313) (lf 62129856897071) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 3473751) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13758931139) (lf 9224371956382669815962)) (node (node (lf 954862087519273109) (lf 141303956185305) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3288719399) (lf 3441023) (lf 3288719399) (lf 3288719399)) (lf 119860593516738) (lf 140202833862871)) (node (node (lf 981886983952629915) (lf 141303956250849) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103915996995733) (lf 117661971955796) (lf 103915996995733) (lf 103915996995733)) (lf 1728595) (lf 59930162520133)) (node (node (lf 3422904355) (lf 3227943) (lf 3422904355) (lf 3422904355)) (lf 9224227824150619963546) (lf 999917328870719638) (lf 136905372803303))) (node (node (node (lf 1433759) (lf 140203773452463) (lf 1433759) (lf 1433759)) (node (lf 101716705222793) (lf 3490145) (lf 101716705222793) (lf 101716705222793)) (lf 1468229559387742274) (lf 68725718556749)) (node (node (lf 14429642899) (lf 2072701) (lf 14429642899) (lf 14429642899)) (node (lf 12819226791) (lf 138548666662936) (lf 12819226791) (lf 12819226791)) (lf 15906480331) (lf 9371950412022486253726)) (node (node (lf 14832345243) (lf 3449251) (lf 14832345243) (lf 14832345243)) (node (lf 12819259543) (lf 139652339056726) (lf 12819259543) (lf 12819259543)) (lf 14430134419) (lf 130307766132901)) (node (node (lf 29140078370853) (lf 3309875) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 14564384981) (lf 9150666052579048063144))) (node (node (node (lf 12013707411) (lf 132507192107185) (lf 12013707411) (lf 12013707411)) (node (lf 102816082665643) (lf 3285391) (lf 102816082665643) (lf 102816082665643)) (lf 14564335815) (lf 139103322218653)) (node (node (lf 101715631349911) (lf 1153060609606910140) (lf 101715631349911) (lf 101715631349911)) (node (lf 131953275027624) (lf 1474612) (lf 131953275027624) (lf 131953275027624)) (lf 6375989319) (lf 123710025179297)) (node (node (lf 4228112407) (lf 3244303) (lf 4228112407) (lf 4228112407)) (node (lf 16711622837) (lf 136354743648356) (lf 16711622837) (lf 16711622837)) (lf 119311307530389) (lf 13208337187768711561254)) (node (node (lf 810742502202319010) (lf 3309887) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200551866543) (lf 15101272217) (lf 7584194605))) (node (node (node (lf 10182836931263069331474) (lf 811059) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7315234853) (lf 3449251) (lf 7315234853) (lf 7315234853)) (lf 1044953874094915720) (lf 53332690001951)) (node (node (lf 50031738740763) (lf 140204578824415) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824099) (lf 125356808634426) (lf 12550824099) (lf 12550824099)) (lf 53331750412365) (lf 827491)) (node (node (lf 53328528777241) (lf 3162395) (lf 53328528777241) (lf 53328528777241)) (lf 34638576115739) (lf 52232775721031) (lf 1908841)) (node (node (lf 15503532199) (lf 3342667) (lf 15503532199) (lf 15503532199)) (lf 13624713411) (lf 122610379350171) (lf 139104396091597)))) (node (node (node (node (lf 11275534473) (lf 7449927759) (lf 11275534473) (lf 11275534473)) (node (lf 97318121824421) (lf 3342681) (lf 97318121824421) (lf 97318121824421)) (lf 125907840311491) (lf 68725987057755)) (node (node (lf 47830836371475) (lf 140754200363224) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243499) (lf 92369177608216) (lf 4228243499) (lf 4228243499)) (lf 6241755211) (lf 122610245099727)) (node (node (lf 2214830107) (lf 1157564758855909600) (lf 2214830107) (lf 2214830107)) (node (lf 101716973625493) (lf 126458065109076) (lf 101716973625493) (lf 101716973625493)) (lf 5704933395) (lf 57731139018789)) (node (node (lf 12013838499) (lf 3424553) (lf 12013838499) (lf 12013838499)) (lf 33539064504365) (lf 48934106603545) (lf 136904835915945))) (node (node (node (lf 1204243) (lf 1144046262788145326) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123428) (lf 3424613) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14430101703) (lf 123709890977997)) (node (node (lf 18143619768341) (lf 208915598639164) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450033) (lf 1376296) (lf 1450033) (lf 1450033)) (lf 14832738501) (lf 53332690018385)) (node (node (lf 12684861589) (lf 3383707) (lf 12684861589) (lf 12684861589)) (node (lf 101167016493206) (lf 131956025983066) (lf 101167016493206) (lf 101167016493206)) (lf 1744981) (lf 1062977070778040484)) (node (node (lf 10773132750418941878306) (lf 3473717) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 851282596235411612) (lf 136904298930391) (lf 7449894987))) (node (node (node (lf 12013756563) (lf 141303419347177) (lf 12013756563) (lf 12013756563)) (node (lf 102266259734699) (lf 3457393) (lf 102266259734699) (lf 102266259734699)) (lf 14564253833) (lf 8265136760400524181660)) (node (node (lf 101715631349909) (lf 2089087) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187619) (lf 123157382692916) (lf 3557187619) (lf 3557187619)) (lf 14027448523) (lf 141302345474265)) (node (node (lf 10805829783) (lf 3391763) (lf 10805829783) (lf 10805829783)) (node (lf 101716973658265) (lf 136354877866086) (lf 101716973658265) (lf 101716973658265)) (lf 121510599237829) (lf 131407277777095)) (node (node (lf 1026919682631073957) (lf 3195205) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1144019321196232862) (lf 1794139) (lf 8389501005))) (node (node (node (lf 117108257235091) (lf 2056403) (lf 117108257235091) (lf 117108257235091)) (node (lf 11611234469) (lf 3187075) (lf 11611234469) (lf 11611234469)) (lf 5167996995) (lf 69825364451415)) (node (node (lf 87421711769747) (lf 1153061709118423230) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339638579237) (lf 138550948364346) (lf 31339638579237) (lf 31339638579237)) (lf 1513271052884099148) (lf 6913024067)) (node (node (lf 123705863954585) (lf 3440927) (lf 123705863954585) (lf 123705863954585)) (lf 11584825526706189451290) (lf 12617996333166656897046) (lf 66528037642343)) (node (node (lf 15503581351) (lf 3211601) (lf 15503581351) (lf 15503581351)) (lf 14161600707) (lf 138003542139035) (lf 1135039063399366860))))) (node (node (node (node (node (lf 548883) (lf 1957999) (lf 548883) (lf 548883)) (node (lf 31339370061863) (lf 3424597) (lf 31339370061863) (lf 31339370061863)) (lf 1613893) (lf 138003676356763)) (node (node (lf 117108525703317) (lf 137454121795762) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906250925) (lf 3441021) (lf 15906250925) (lf 15906250925)) (lf 120410416455883) (lf 69825364418591)) (node (node (lf 120409073885339) (lf 141304359002337) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661720085) (lf 1835104) (lf 33538661720085) (lf 33538661720085)) (lf 16174948559) (lf 15369789635)) (node (node (lf 123156108116120) (lf 3457315) (lf 123156108116120) (lf 123156108116120)) (lf 103916399648923) (lf 122610110881943) (lf 66527500738601))) (node (node (node (lf 1417373) (lf 69826438291503) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 3277149) (lf 128104984289447) (lf 128104984289447)) (lf 125908377247941) (lf 68725718605901)) (node (node (lf 10268893331) (lf 17114833147) (lf 10268893331) (lf 10268893331)) (node (lf 11879702699) (lf 117657945423896) (lf 11879702699) (lf 11879702699)) (lf 6241755205) (lf 140202699579599)) (node (node (lf 6241394717) (lf 3219847) (lf 6241394717) (lf 6241394717)) (node (lf 846776247694688404) (lf 119861129461846) (lf 846776247694688404) (lf 846776247694688404)) (lf 6107586579) (lf 13134568226422339960868)) (node (node (lf 12013887651) (lf 3309867) (lf 12013887651) (lf 12013887651)) (lf 68723570810925) (lf 53332287332377) (lf 16712016101))) (node (node (node (lf 1812127763) (lf 13577312605488510992432) (lf 1812127763) (lf 1812127763)) (node (lf 1400875) (lf 3424615) (lf 1400875) (lf 1400875)) (lf 127008023044291) (lf 121510733455517)) (node (node (lf 84628054252200188107210760) (lf 139105067180253) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1369155862660497452) (lf 125355600674856) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 5436465227) (lf 12986944728738332016672)) (node (node (lf 2214846491) (lf 3195149) (lf 2214846491) (lf 2214846491)) (node (lf 66524279119913) (lf 126458870415456) (lf 66524279119913) (lf 66524279119913)) (lf 51133264076869) (lf 61029942616163)) (node (node (lf 99517413499043) (lf 3391803) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 15101272277) (lf 1630363545496010794))) (node (node (node (lf 46730922074131) (lf 9445818464107210014928) (lf 46730922074131) (lf 46730922074131)) (node (lf 3020251173) (lf 3473779) (lf 3020251173) (lf 3020251173)) (lf 15638143173) (lf 1826911)) (node (node (lf 7969822190145161576596) (lf 1720444884026638398) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482931) (lf 138550545711156) (lf 1482931) (lf 1482931)) (lf 14966972619) (lf 8302034753247350751392)) (node (node (lf 14966579355) (lf 3277077) (lf 14966579355) (lf 14966579355)) (node (lf 1531963) (lf 139654083887216) (lf 1531963) (lf 1531963)) (lf 990910679573217428) (lf 127008828350631)) (node (node (lf 1324083581899038754) (lf 3227975) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 6644342851) (lf 12765570287955625000986) (lf 68727060930637)))) (node (node (node (node (lf 1597587) (lf 7584210991) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 3359063) (lf 57727112224777) (lf 57727112224777)) (lf 1459212463857246274) (lf 9224371956933029675162)) (node (node (lf 954848893111279762) (lf 206716306915384) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8707709976289488486564) (lf 3359103) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 113263389532354) (lf 140202833862875)) (node (node (lf 120409073868947) (lf 141304224751857) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464594523139899412) (lf 2031736) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 132506252353741) (lf 1035953273856082082)) (node (node (lf 6644080675) (lf 3309861) (lf 6644080675) (lf 6644080675)) (lf 7010609527555859234970) (lf 999917878962176150) (lf 136904835916005))) (node (node (node (lf 647199) (lf 140203907735759) (lf 647199) (lf 647199)) (node (lf 128104984289445) (lf 3375457) (lf 128104984289445) (lf 128104984289445)) (lf 56630687948871) (lf 53332555767837)) (node (node (lf 14429659287) (lf 17114816699) (lf 14429659287) (lf 14429659287)) (node (lf 11745452199) (lf 126454038577176) (lf 11745452199) (lf 11745452199)) (lf 14027432139) (lf 9371954918371161194654)) (node (node (lf 10805813403) (lf 3326211) (lf 10805813403) (lf 10805813403)) (node (lf 12819308711) (lf 131955757547606) (lf 12819308711) (lf 12819308711)) (lf 14295916691) (lf 130307497681061)) (node (node (lf 29139809902627) (lf 3309873) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 12691792317210438565912) (lf 136905372803241))) (node (node (node (lf 82814444134824463330082835) (lf 13577312604388730732592) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3959775267) (lf 3391851) (lf 3959775267) (lf 3959775267)) (lf 14564253893) (lf 139103322218709)) (node (node (lf 101715094462613) (lf 141304224522429) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030833321) (lf 138549740404776) (lf 132503030833321) (lf 132503030833321)) (lf 5302214727) (lf 141302345490653)) (node (node (lf 2080595991) (lf 3326221) (lf 2080595991) (lf 2080595991)) (node (lf 1405189058262794264) (lf 139653010145376) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 12544182333624451366932) (lf 13208364209916567371846)) (node (node (lf 125905692598437) (lf 3277117) (lf 125905692598437) (lf 125905692598437)) (lf 12819325103) (lf 14564368537) (lf 7584194661))) (node (node (node (lf 46731190542357) (lf 9445818464106941382832) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094042157) (lf 3375481) (lf 4094042157) (lf 4094042157)) (lf 1044953874766020804) (lf 53332690034719)) (node (node (lf 1269787) (lf 141304358887647) (lf 1269787) (lf 1269787)) (node (lf 1532083) (lf 117660227125306) (lf 1532083) (lf 1532083)) (lf 16040845519) (lf 9445746396616225063072)) (node (node (lf 8191210140627843104918) (lf 3326231) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064487979) (lf 1761367) (lf 1044962122311188646)) (node (node (lf 127004935774371) (lf 3195211) (lf 127004935774371) (lf 127004935774371)) (lf 5570650179) (lf 122610379350227) (lf 139104396091621)))) (node (node (node (node (lf 17716936713) (lf 69826572574799) (lf 17716936713) (lf 17716936713)) (node (lf 89464347826474012186542088) (lf 3490135) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14295802051) (lf 1810525)) (node (node (lf 1237015) (lf 141303956185273) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 3473791) (lf 4228259887) (lf 4228259887)) (lf 1679437) (lf 123710025162911)) (node (node (lf 981886983818403986) (lf 1157564759124410608) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 99517816152213) (lf 119860995244116) (lf 99517816152213) (lf 99517816152213)) (lf 5839167571) (lf 59930162520101)) (node (node (lf 87650737709102135901454371) (lf 3309863) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9224218816401005428890) (lf 1777753) (lf 16175145191))) (node (node (node (lf 1695903) (lf 1144046262788341966) (lf 1695903) (lf 1695903)) (node (lf 128105521225897) (lf 3514795) (lf 128105521225897) (lf 128105521225897)) (lf 13893165251) (lf 68725718556701)) (node (node (lf 14429708439) (lf 68726792364093) (lf 14429708439) (lf 14429708439)) (node (lf 16040452263) (lf 139648178307096) (lf 16040452263) (lf 16040452263)) (lf 14027432133) (lf 1843297)) (node (node (lf 10805813397) (lf 3482023) (lf 10805813397) (lf 10805813397)) (node (lf 12819161239) (lf 123159932829786) (lf 12819161239) (lf 12819161239)) (lf 14698569923) (lf 128108474179749)) (node (node (lf 55528357437477) (lf 3375413) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 136903762043093) (lf 7449976907))) (node (node (node (lf 14161191059) (lf 141303419363561) (lf 14161191059) (lf 14161191059)) (node (lf 102815948431523) (lf 3375473) (lf 102815948431523) (lf 102815948431523)) (lf 15638077639) (lf 139103053717709)) (node (node (lf 101715094462601) (lf 1153060609606779068) (lf 101715094462601) (lf 101715094462601)) (node (lf 131953275011240) (lf 116560312827956) (lf 131953275011240) (lf 131953275011240)) (lf 7449731143) (lf 141302345490641)) (node (node (lf 6375858207) (lf 3260687) (lf 6375858207) (lf 6375858207)) (node (lf 12416524441) (lf 138553766936676) (lf 12416524441) (lf 12416524441)) (lf 121510330785989) (lf 13208364209916567142438)) (node (node (lf 1026915284316102818) (lf 3350935) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200551866527) (lf 136904298930329) (lf 8389501029))) (node (node (node (lf 10182981046451145187346) (lf 679987) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315365933) (lf 3473785) (lf 7315365933) (lf 7315365933)) (lf 1044953874766020744) (lf 69825498701903)) (node (node (lf 50031738707987) (lf 140203773386943) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824083) (lf 126456320278586) (lf 12550824083) (lf 12550824083)) (lf 62128917192783) (lf 6778806339)) (node (node (lf 1297054836638056472) (lf 3195163) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 32439015923739) (lf 52232641470535) (lf 62129454243941)) (node (node (lf 11745419427) (lf 3457357) (lf 11745419427) (lf 11745419427)) (lf 14161584323) (lf 121510733439179) (lf 139104396091565)))) (node (node (node (node (lf 368669) (lf 7449927727) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 3359067) (lf 101716168335525) (lf 101716168335525)) (lf 125908377182403) (lf 53332555816989)) (node (node (lf 1252017190694215698) (lf 140754200363192) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 7449468971) (lf 98966247473176) (lf 7449468971) (lf 7449468971)) (lf 7315497035) (lf 140202699612375)) (node (node (lf 1946378261) (lf 1157563659344281824) (lf 1946378261) (lf 1946378261)) (node (lf 103915996881045) (lf 131955623329876) (lf 103915996881045) (lf 103915996881045)) (lf 6107619411) (lf 13134568226422340206660)) (node (node (lf 15235063971) (lf 3457321) (lf 15235063971) (lf 15235063971)) (lf 33539064504349) (lf 66526963769431) (lf 15638257833))) (node (node (node (lf 1543675923) (lf 1144045712428351662) (lf 1543675923) (lf 1543675923)) (node (lf 8560081976655523119240) (lf 3457381) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15503843527) (lf 139103322218715)) (node (node (lf 18143619751945) (lf 1711436585126035516) (lf 18143619751945) (lf 18143619751945)) (node (lf 26941189365801) (lf 116559507521576) (lf 26941189365801) (lf 26941189365801)) (lf 15906480325) (lf 53332555800657)) (node (node (lf 14832345237) (lf 3178761) (lf 14832345237) (lf 14832345237)) (node (lf 104465954029718) (lf 136354072559706) (lf 104465954029718) (lf 104465954029718)) (lf 48933972369429) (lf 1044961022799544484)) (node (node (lf 10773348923201055662114) (lf 3506485) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1135011022429913260) (lf 123709622509721) (lf 7449894955))) (node (node (node (lf 14161240211) (lf 141303419347153) (lf 14161240211) (lf 14161240211)) (node (lf 102266125508770) (lf 3482023) (lf 102266125508770) (lf 102266125508770)) (lf 15637995657) (lf 9298167940976811344028)) (node (node (lf 101715094446217) (lf 69826438225983) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557187603) (lf 125356405981236) (lf 3557187603) (lf 3557187603)) (lf 14027448519) (lf 141302345474257)) (node (node (lf 12819112095) (lf 3490067) (lf 12819112095) (lf 12819112095)) (node (lf 136901614280873) (lf 138553901154406) (lf 136901614280873) (lf 136901614280873)) (lf 121510599237781) (lf 131407277777063)) (node (node (lf 1368103) (lf 3227973) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 52233044189259) (lf 8389500973))) (node (node (node (lf 99516339626131) (lf 2056371) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992683) (lf 3219847) (lf 12684992683) (lf 12684992683)) (lf 6107537483) (lf 52232909938719)) (node (node (lf 102815008792731) (lf 1153061708313116862) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339638579221) (lf 139650460008506) (lf 31339638579221) (lf 31339638579221)) (lf 14027448525) (lf 6913024035)) (node (node (lf 123705863938201) (lf 3178785) (lf 123705863938201) (lf 123705863938201)) (lf 11584834533905444192282) (lf 12617969311018801217558) (lf 62129454243881)) (node (node (lf 1035923583082487970) (lf 3244369) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 15235342531) (lf 122610245066955) (lf 1135039063399366828))))) (node (node (node (node (node (lf 548899) (lf 7584211047) (lf 548899) (lf 548899)) (node (lf 31339370061861) (lf 3473749) (lf 31339370061861) (lf 31339370061861)) (lf 46734412128323) (lf 120410684874907)) (node (node (lf 117110136316053) (lf 2039929) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992677) (lf 3473789) (lf 12684992677) (lf 12684992677)) (lf 120410282221763) (lf 105784551419033653416149022)) (node (node (lf 102815008776339) (lf 141304358969585) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782372) (lf 1867876) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 132506252353743) (lf 15369789603)) (node (node (lf 1335331) (lf 3178789) (lf 1335331) (lf 1335331)) (lf 103916399583387) (lf 122609976631447) (lf 66528037642281))) (node (node (node (lf 1679517) (lf 140203907735783) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 3277151) (lf 128105521160359) (lf 128105521160359)) (lf 1026937276964839618) (lf 68725718605853)) (node (node (lf 118207768879251) (lf 16980599003) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 119856968712216) (lf 11879702695) (lf 11879702695)) (lf 7315497029) (lf 140202699579551)) (node (node (lf 4093878293) (lf 3227907) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163456660) (lf 123159664394326) (lf 846777897163456660) (lf 846777897163456660)) (lf 14430150867) (lf 130307766132963)) (node (node (lf 15235113123) (lf 3522861) (lf 15235113123) (lf 15235113123)) (lf 68723570810909) (lf 66526426865689) (lf 136904835899561))) (node (node (node (lf 3422740499) (lf 111225344864161882050265136) (lf 3422740499) (lf 3422740499)) (node (lf 3959791659) (lf 3457383) (lf 3959791659) (lf 3959791659)) (lf 127008023109831) (lf 139103053766861)) (node (node (lf 84628054252200188107194376) (lf 139105067180221) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 97318524526761) (lf 126455112319016) (lf 97318524526761) (lf 97318524526761)) (lf 5436465223) (lf 12986944727638820388896)) (node (node (lf 2214846487) (lf 3244301) (lf 2214846487) (lf 2214846487)) (node (lf 66524279119897) (lf 131956428636256) (lf 66524279119897) (lf 66524279119897)) (lf 51132995510293) (lf 57731273482311)) (node (node (lf 125905692565667) (lf 3440955) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 136904298930389) (lf 1630362445313294378))) (node (node (node (lf 29139004465171) (lf 9445818464107210014896) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094009387) (lf 3506547) (lf 4094009387) (lf 4094009387)) (lf 14564237449) (lf 53332690034775)) (node (node (lf 7969822186296669536392) (lf 1720444884026638398) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550840499) (lf 139650057355316) (lf 12550840499) (lf 12550840499)) (lf 16040714443) (lf 9445746397716005191840)) (node (node (lf 12819095703) (lf 3162391) (lf 12819095703) (lf 12819095703)) (node (lf 34638710399027) (lf 138555109113976) (lf 34638710399027) (lf 34638710399027)) (lf 972894631594852500) (lf 131407143297191)) (node (node (lf 1324114368627269666) (lf 3293511) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 5033746499) (lf 12765570287955624935450) (lf 68727060930605)))) (node (node (node (node (lf 1597603) (lf 69826572574823) (lf 1597603) (lf 1597603)) (node (lf 57728186064937) (lf 3408215) (lf 57728186064937) (lf 57728186064937)) (lf 1459221259950268482) (lf 9224371956933029609626)) (node (node (lf 954862087250813074) (lf 1693419987324829752) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1433647) (lf 3383707) (lf 1433647) (lf 1433647)) (lf 119860593524939) (lf 123710025195679)) (node (node (lf 837756402579759250) (lf 141304224751841) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608667668) (lf 2064508) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16175079633) (lf 1876069)) (node (node (lf 2886000675) (lf 3162407) (lf 2886000675) (lf 2886000675)) (lf 9224227824150620029098) (lf 972895731106496662) (lf 15638257893))) (node (node (node (lf 647215) (lf 140203907735727) (lf 647215) (lf 647215)) (node (lf 101716168319113) (lf 3408225) (lf 101716168319113) (lf 101716168319113)) (lf 1468220762757849154) (lf 68725987057741)) (node (node (lf 10671546515) (lf 16846119099) (lf 10671546515) (lf 10671546515)) (node (lf 12819226795) (lf 131951596797976) (lf 12819226795) (lf 12819226795)) (lf 13758980293) (lf 9371954918371161129118)) (node (node (lf 10537361557) (lf 3350935) (lf 10537361557) (lf 10537361557)) (node (lf 12819308695) (lf 136353804124246) (lf 12819308695) (lf 12819308695)) (lf 14698602707) (lf 125909316706469)) (node (node (lf 55528088969251) (lf 3326257) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 12691900407449987498008) (lf 16175145129))) (node (node (node (lf 10134659219) (lf 141303419363565) (lf 10134659219) (lf 10134659219)) (node (lf 10994520702001000833058) (lf 3441003) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15637995717) (lf 123709890928797)) (node (node (lf 119307280507029) (lf 139104127525053) (lf 119307280507029) (lf 119307280507029)) (node (lf 97318457409704) (lf 139649252048936) (lf 97318457409704) (lf 97318457409704)) (lf 6375989323) (lf 123710025179345)) (node (node (lf 4228112411) (lf 3162383) (lf 4228112411) (lf 4228112411)) (node (lf 12416622761) (lf 126459138850916) (lf 12416622761) (lf 12416622761)) (lf 12544200348022960848916) (lf 13208364209916567371814)) (node (node (lf 125906229469349) (lf 3162431) (lf 125906229469349) (lf 125906229469349)) (lf 12819325087) (lf 136903762026649) (lf 8389533805))) (node (node (node (lf 46732801155093) (lf 9445818463007429755056) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315267629) (lf 3408249) (lf 7315267629) (lf 7315267629)) (lf 972891882010476680) (lf 53332690001999)) (node (node (lf 50029725442067) (lf 141304358887615) (lf 50029725442067) (lf 50029725442067)) (node (lf 1466531) (lf 119859250413626) (lf 1466531) (lf 1466531)) (lf 8781650092566125297862) (lf 1859683)) (node (node (lf 1318945) (lf 3424537) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 52232775721043) (lf 1071984270166769830)) (node (node (lf 11745435815) (lf 3244363) (lf 11745435815) (lf 11745435815)) (lf 6644392003) (lf 122610379350219) (lf 132507057823949)))) (node (node (node (node (lf 17717067785) (lf 69826572574767) (lf 17717067785) (lf 17717067785)) (node (lf 89464347826477860678582280) (lf 3178841) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15369543875) (lf 53332555817045)) (node (node (lf 47830433718291) (lf 141303956054201) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449485359) (lf 3506559) (lf 7449485359) (lf 7449485359)) (lf 5436448843) (lf 140202833862863)) (node (node (lf 981886983952621714) (lf 1157564759124410592) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916265447589) (lf 123159530176596) (lf 103916265447589) (lf 103916265447589)) (lf 6107603027) (lf 55531981545509)) (node (node (lf 11208532131) (lf 3326247) (lf 11208532131) (lf 11208532131)) (lf 9224227823600260169882) (lf 53332287348821) (lf 132506789404841))) (node (node (node (lf 1695919) (lf 1144046262788341934) (lf 1695919) (lf 1695919)) (node (lf 128104984289417) (lf 3375461) (lf 128104984289417) (lf 128104984289417)) (lf 14430036163) (lf 105180088500219139439820828)) (node (node (lf 963857191877664914) (lf 208915598770268) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16040583343) (lf 98967321215016) (lf 16040583343) (lf 16040583343)) (lf 14832771277) (lf 53332690051161)) (node (node (lf 12684894365) (lf 3514795) (lf 12684894365) (lf 12684894365)) (node (lf 104465954128038) (lf 125358956118106) (lf 104465954128038) (lf 104465954128038)) (lf 14698569875) (lf 130307497435301)) (node (node (lf 55528894308389) (lf 3391797) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 119311441764505) (lf 7315677259))) (node (node (node (lf 10403111059) (lf 132507192074449) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 3408241) (lf 102816082649251) (lf 102816082649251)) (lf 14027382921) (lf 139103053717661)) (node (node (lf 119309428007063) (lf 1139548160517701820) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466419) (lf 117659824472116) (lf 1466419) (lf 1466419)) (lf 7449862223) (lf 141302345490593)) (node (node (lf 86441664369572614550798358) (lf 3293455) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711622825) (lf 139653278580836) (lf 16711622825) (lf 16711622825)) (lf 121510330785941) (lf 13208364209366475784230)) (node (node (lf 1026919682362613922) (lf 3547567) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 17114325167) (lf 16711884953) (lf 7315693645))) (node (node (node (lf 86321931657363) (lf 203416228479026) (lf 86321931657363) (lf 86321931657363)) (node (lf 90673421238059478307651620) (lf 3506553) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1044953874766004360) (lf 69825498701855)) (node (node (lf 10404224882845128286226) (lf 1153061709118554334) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1482805) (lf 131953878499386) (lf 1482805) (lf 1482805)) (lf 62128917192781) (lf 6778806307)) (node (node (lf 1297089471455674396) (lf 3244315) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 11584834534455804051498) (lf 12617996333166656897094) (lf 66527500755045)) (node (node (lf 127005338427555) (lf 3490127) (lf 127005338427555) (lf 127005338427555)) (lf 15235326147) (lf 121510733439131) (lf 139104127590605)))) (node (node (node (node (lf 630813) (lf 8523735119) (lf 630813) (lf 630813)) (node (lf 92919941079177) (lf 3391835) (lf 92919941079177) (lf 92919941079177)) (lf 14295867589) (lf 51133398294605)) (node (node (lf 10256777031044749778962) (lf 140754200232120) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 4228243495) (lf 102264782405656) (lf 4228243495) (lf 4228243495)) (lf 5436448837) (lf 122610245099679)) (node (node (lf 6241361947) (lf 3162371) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163571364) (lf 136353669906516) (lf 846777897163571364) (lf 846777897163571364)) (lf 5839151171) (lf 13134568226422340206628)) (node (node (lf 11476983971) (lf 3162411) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 53332287348761) (lf 136905372803301))) (node (node (node (lf 1812111379) (lf 1974385) (lf 1812111379) (lf 1812111379)) (node (lf 8560118005452542083208) (lf 3506533) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15503909063) (lf 123709890977949)) (node (node (lf 48930482233365) (lf 1711436585126035516) (lf 48930482233365) (lf 48930482233365)) (node (lf 62125695688745) (lf 117659019165736) (lf 62125695688745) (lf 62125695688745)) (lf 15906611405) (lf 12986944728738600517712)) (node (node (lf 14832607389) (lf 3211529) (lf 14832607389) (lf 14832607389)) (node (lf 104465551376534) (lf 138553095848026) (lf 104465551376534) (lf 104465551376534)) (lf 51132995625029) (lf 1062975421309026468)) (node (node (lf 95119098552483) (lf 3522869) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022429913244) (lf 16711885015) (lf 6644391979))) (node (node (node (lf 7748434236364146507923) (lf 141303419347121) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102266259726498) (lf 3359091) (lf 102266259726498) (lf 102266259726498)) (lf 14564335813) (lf 9298167940976811278492)) (node (node (lf 119309428007061) (lf 210015244632158) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959840803) (lf 126455917625396) (lf 3959840803) (lf 3959840803)) (lf 14966989007) (lf 141302345441441)) (node (node (lf 14966595743) (lf 3522835) (lf 14966595743) (lf 14966595743)) (node (lf 136901614280857) (lf 139653412798566) (lf 136901614280857) (lf 136901614280857)) (lf 121510330671253) (lf 128108608413863)) (node (node (lf 56627600613411) (lf 3342661) (lf 56627600613411) (lf 56627600613411)) (lf 4765294659) (lf 51133398278219) (lf 68727060930661))) (node (node (node (lf 117108525670547) (lf 1859795) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218155) (lf 3375485) (lf 15906218155) (lf 15906218155)) (lf 6107553867) (lf 69825364451407)) (node (node (lf 120407194837147) (lf 1148555359906676926) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834789) (lf 1736788) (lf 33538661834789) (lf 33538661834789)) (lf 123709085573325) (lf 811075)) (node (node (lf 88521290514584) (lf 3211553) (lf 88521290514584) (lf 88521290514584)) (lf 105016045559979) (lf 12617996333166656798742) (lf 66527500754985)) (node (node (lf 1384489) (lf 3342673) (lf 1384489) (lf 1384489)) (lf 14161633475) (lf 122610245066907) (lf 1080994217999302828))))) (node (node (node (node (node (lf 141841429446674) (lf 8523751535) (lf 141841429446674) (lf 141841429446674)) (node (lf 26940786647049) (lf 3490133) (lf 26940786647049) (lf 26940786647049)) (lf 55531042021443) (lf 9224371956933029675210)) (node (node (lf 117110136348821) (lf 206716307046488) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218149) (lf 3506557) (lf 15906218149) (lf 15906218149)) (lf 120410416439491) (lf 123710025195735)) (node (node (lf 120407194820755) (lf 141304358969569) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782356) (lf 1884262) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15101206733) (lf 15504007363)) (node (node (lf 2617548835) (lf 3195173) (lf 2617548835) (lf 2617548835)) (lf 105015911276699) (lf 122609976533143) (lf 13282196226605860044900))) (node (node (node (lf 1679533) (lf 132507192058063) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 3318163) (lf 101716705222821) (lf 101716705222821)) (lf 1630279) (lf 53332555767885)) (node (node (lf 10671562903) (lf 16980598971) (lf 10671562903) (lf 10671562903)) (node (lf 12819243183) (lf 123155503644696) (lf 12819243183) (lf 12819243183)) (lf 7315628109) (lf 9371954918371161194702)) (node (node (lf 6241361941) (lf 3260675) (lf 6241361941) (lf 6241361941)) (node (lf 12416606375) (lf 125358687682646) (lf 12416606375) (lf 12416606375)) (lf 14698586323) (lf 128108474425541)) (node (node (lf 8338730055520019054755) (lf 3178801) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11658617006051033448476) (lf 66526963769369) (lf 15638241449))) (node (node (node (lf 5570224147) (lf 13577312605488510795824) (lf 5570224147) (lf 5570224147)) (node (lf 32438747488291) (lf 3309929) (lf 32438747488291) (lf 32438747488291)) (lf 1035945575865442498) (lf 139103053766813)) (node (node (lf 88520954929301) (lf 141304224653533) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849709) (lf 131952670539816) (lf 132503030849709) (lf 132503030849709)) (lf 6376005711) (lf 123710025212121)) (node (node (lf 4228128799) (lf 3260685) (lf 4228128799) (lf 4228128799)) (node (lf 66524279021593) (lf 136354475212896) (lf 66524279021593) (lf 66524279021593)) (lf 12544200349672429731908) (lf 61029942616135)) (node (node (lf 125906229436579) (lf 3506491) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 123709622493337) (lf 1630363544824922154))) (node (node (node (lf 46732801122323) (lf 8892402629997261095088) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234859) (lf 3539315) (lf 7315234859) (lf 7315234859)) (lf 15637979273) (lf 53332690034767)) (node (node (lf 7969822190145161576584) (lf 1720444884026638398) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12148170915) (lf 1523770) (lf 12148170915) (lf 12148170915)) (lf 14966972615) (lf 9445746397716005126304)) (node (node (lf 14966579351) (lf 3227927) (lf 14966579351) (lf 14966579351)) (node (lf 34638710399019) (lf 139654620758136) (lf 34638710399019) (lf 34638710399019)) (lf 990909030104334484) (lf 1071984270166999238)) (node (node (lf 96218610196643) (lf 3342663) (lf 96218610196643) (lf 96218610196643)) (lf 5570617411) (lf 12765561280206010400794) (lf 68726792429645)))) (node (node (node (node (lf 13020446866) (lf 62129856897103) (lf 13020446866) (lf 13020446866)) (node (lf 89462576903014139050622984) (lf 3424599) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1459221260487139394) (lf 9224362949183415074970)) (node (node (lf 954862087519248530) (lf 1693419987324829752) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3288719403) (lf 3408255) (lf 3288719403) (lf 3288719403)) (lf 119860459299010) (lf 123710025162959)) (node (node (lf 981871590655615122) (lf 141304224686305) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973740181) (lf 2080894) (lf 101716973740181) (lf 101716973740181)) (lf 1080987069898670284) (lf 57731139264549)) (node (node (lf 3422871587) (lf 3211559) (lf 3422871587) (lf 3422871587)) (lf 9224227824150620029082) (lf 999917878962077846) (lf 128108608659625))) (node (node (node (lf 148439304618014) (lf 140203773452495) (lf 148439304618014) (lf 148439304618014)) (node (lf 128105521160357) (lf 3440993) (lf 128105521160357) (lf 128105521160357)) (lf 1468229558850871362) (lf 68725987057693)) (node (node (lf 118208171532435) (lf 1144052860663316666) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452267) (lf 136349643374616) (lf 16040452267) (lf 16040452267)) (lf 14832738507) (lf 9371954918370892693662)) (node (node (lf 12684861595) (lf 3416479) (lf 12684861595) (lf 12684861595)) (node (lf 12416508055) (lf 138552827412566) (lf 12416508055) (lf 12416508055)) (lf 14430134467) (lf 130307766132933)) (node (node (lf 55528894275619) (lf 3277107) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 123709622509781) (lf 16712016041))) (node (node (node (lf 10403094675) (lf 132507192107217) (lf 10403094675) (lf 10403094675)) (node (lf 96218878664867) (lf 3457387) (lf 96218878664867) (lf 96218878664867)) (lf 13356277897) (lf 139103322218701)) (node (node (lf 88520954929289) (lf 1153060609606910172) (lf 88520954929289) (lf 88520954929289)) (node (lf 131953275027628) (lf 102266661453876) (lf 131953275027628) (lf 131953275027628)) (lf 7449731147) (lf 141302345490649)) (node (node (lf 6375596059) (lf 3211535) (lf 6375596059) (lf 6375596059)) (node (lf 12416622745) (lf 131956697071716) (lf 12416622745) (lf 12416622745)) (lf 12544200349672429617172) (lf 108202919607636519910162470)) (node (node (lf 125906229502117) (lf 3277119) (lf 125906229502117) (lf 125906229502117)) (lf 17114325179) (lf 16711950553) (lf 7584194637))) (node (node (node (lf 46732801187861) (lf 811091) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009381) (lf 3424633) (lf 4094009381) (lf 4094009381)) (lf 1044949476048404616) (lf 69825498701911)) (node (node (lf 50031738724379) (lf 141304358756543) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466515) (lf 123157785346106) (lf 1466515) (lf 1466515)) (lf 1712209) (lf 6913040483)) (node (node (lf 53328528793625) (lf 3490073) (lf 53328528793625) (lf 53328528793625)) (lf 34638576115755) (lf 48934106587207) (lf 1071983720075411622)) (node (node (lf 127005338443943) (lf 3293515) (lf 127005338443943) (lf 127005338443943)) (lf 13356277955) (lf 138003676373211) (lf 132507057823917)))) (node (node (node (node (lf 11342651529) (lf 8523735143) (lf 11342651529) (lf 11342651529)) (node (lf 89464347826477860678565896) (lf 3227993) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117111747289283) (lf 53332555817037)) (node (node (lf 47830836387863) (lf 136904835801273) (lf 47830836387863) (lf 47830836387863)) (node (lf 3154468903) (lf 3539327) (lf 3154468903) (lf 3154468903)) (lf 5167996997) (lf 140202833862815)) (node (node (lf 1286173) (lf 1157564759124345056) (lf 1286173) (lf 1286173)) (node (lf 103916265447573) (lf 125358553464916) (lf 103916265447573) (lf 103916265447573)) (lf 5704933443) (lf 59930430971973)) (node (node (lf 11476967587) (lf 3375401) (lf 11476967587) (lf 11476967587)) (lf 1548349) (lf 66526426882133) (lf 16712016103))) (node (node (node (lf 13825851550) (lf 1080995317645164718) (lf 13825851550) (lf 13825851550)) (node (lf 6789194545579406164104) (lf 3391845) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15503777987) (lf 123709890978005)) (node (node (lf 1253401) (lf 208915598770236) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 102265856147496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906513101) (lf 53332690051153)) (node (node (lf 14832378013) (lf 3547567) (lf 14832378013) (lf 14832378013)) (node (lf 104465954128022) (lf 126458467762266) (lf 104465954128022) (lf 104465954128022)) (lf 8043744303020015894674) (lf 1062977070778040516)) (node (node (lf 55528894341157) (lf 3424565) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 15101272279) (lf 7315677227))) (node (node (node (lf 14161207443) (lf 141303419363537) (lf 14161207443) (lf 14161207443)) (node (lf 95669055742114) (lf 3441009) (lf 95669055742114) (lf 95669055742114)) (lf 15638143175) (lf 9298167940976811344076)) (node (node (lf 88520954912905) (lf 1153060608667254972) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959857203) (lf 119858847760436) (lf 3959857203) (lf 3959857203)) (lf 100949364644900102929465414) (lf 123709890961617)) (node (node (lf 10805829787) (lf 3326223) (lf 10805829787) (lf 10805829787)) (node (lf 16711622809) (lf 131956831289446) (lf 16711622809) (lf 16711622809)) (lf 117112149942421) (lf 128108608643239)) (node (node (lf 1026919682631049378) (lf 3178821) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 17114325151) (lf 9150593986187843240088) (lf 7315693613))) (node (node (node (lf 99516071190675) (lf 2056419) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686315) (lf 3539321) (lf 11879686315) (lf 11879686315)) (lf 1663051) (lf 52232909938767)) (node (node (lf 10404368998033204142098) (lf 1153061709118554302) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538930286643) (lf 136351925076026) (lf 33538930286643) (lf 33538930286643)) (lf 1513262256791076940) (lf 843875)) (node (node (lf 88521357631641) (lf 3277083) (lf 88521357631641) (lf 88521357631641)) (lf 11584834534455804051482) (lf 103366625961301253300994070) (lf 57731273498665)) (node (node (lf 15503515811) (lf 3178833) (lf 15503515811) (lf 15503515811)) (lf 13624729795) (lf 121510733373595) (lf 139104127590573)))) (node (node (node (node (lf 630829) (lf 8523735087) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 3440987) (lf 128104447402149) (lf 128104447402149)) (lf 15369609413) (lf 68725718605909)) (node (node (lf 1252047977422446610) (lf 136904768684216) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 7449468967) (lf 1245208) (lf 7449468967) (lf 7449468967)) (lf 6241787981) (lf 140202699612367)) (node (node (lf 2214830101) (lf 3187075) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163571348) (lf 138552693194836) (lf 846777897163571348) (lf 846777897163571348)) (lf 5839151123) (lf 13134550210374361710628)) (node (node (lf 12013854883) (lf 3195179) (lf 12013854883) (lf 12013854883)) (lf 68723570860077) (lf 66526426882073) (lf 16175145189))) (node (node (node (lf 3422724115) (lf 62129856946257) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034123400) (lf 3359079) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 118211393151171) (lf 121510733455565)) (node (node (lf 84628054252200188107210772) (lf 1711436585126035516) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62125695672361) (lf 119858042454056) (lf 62125695672361) (lf 62125695672361)) (lf 8707854109071898132676) (lf 12986944728738600517664)) (node (node (lf 8117414157133615939732) (lf 3227913) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515577) (lf 139652607492186) (lf 1515577) (lf 1515577)) (lf 51132995624981) (lf 1062977070777794724)) (node (node (lf 99517145063587) (lf 3211577) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022429847708) (lf 14564384921) (lf 1630363545496207434))) (node (node (node (lf 1220629) (lf 141303419314385) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 3391859) (lf 1417261) (lf 1417261)) (lf 15638077637) (lf 9298154428528259072156)) (node (node (lf 6789122479188201341064) (lf 210015244632126) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 131953475846196) (lf 3959840787) (lf 3959840787)) (lf 16040730831) (lf 141302345375905)) (node (node (lf 10671579287) (lf 3195157) (lf 10671579287) (lf 10671579287)) (node (lf 136901614182553) (lf 136355548954736) (lf 136901614182553) (lf 136901614182553)) (lf 990910679573217476) (lf 131407143526599)) (node (node (lf 56628003282983) (lf 3162439) (lf 56628003282983) (lf 56628003282983)) (lf 5033730115) (lf 51133398278171) (lf 62129722662989))) (node (node (node (lf 117110136283283) (lf 1859763) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686309) (lf 3391869) (lf 11879686309) (lf 11879686309)) (lf 6107521091) (lf 69825364451359)) (node (node (lf 102814874558611) (lf 141304359002361) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834773) (lf 1753174) (lf 33538661834773) (lf 33538661834773)) (lf 132505178595533) (lf 811043)) (node (node (lf 123156108132508) (lf 3244321) (lf 123156108132508) (lf 123156108132508)) (lf 105016045559963) (lf 119311441748167) (lf 66528037642341)) (node (node (lf 26940786663461) (lf 3375445) (lf 26940786663461) (lf 26940786663461)) (lf 15235375299) (lf 138003676356811) (lf 1135039063399170220))))))
set_option maxRecDepth 524288 in
private def p2472481 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x149c3054d7791a6234432a8cc69aeb07c411f4d73896e12cc39b4d7183ea1daa6b7c52d0a4a197a6b6c82903ea1da26a1c4451a8535ae25e80290ca220026b4c0b3006d359e25c84249acb20a44354d63964e1dcc5944d618e021cea6afc52d0c22181c2c880550c8e04326aec58b08a216425dec6471779356e27284d910d53566415850310d5355e21d876698ff16d463f49bd8f261da249bc9bd126e22226aacbd9110d354e164886a9aa321b415488629a9f07a419c4d4d91020cda6a5ca911a9324c44434d4785c60c826a2c43b1a87209c3b34d418f921cda69fc1f7067134f63258d3b884215a269cc88f1a6f314c5364d35850a00a2699c0e50aca113c2c64d31802e0392697c35d113934b651a880d12722a2c4734a0b9272282c2ba4d2b916a34a66218a7c9a3b0d5c68e4d278e6e231c2af4d258f46227a691ccdb1a4330a42ba4a0f94e2283a68fca8d141534762ea889c9a37175444f4d19981e28d24e7c02f0792254c52889ce9a2f07343d087389a2b1f3445b4d1392ca29e44bd44c9898e132249bc93714ed344621e859092af28a4496c02f125a255a687c39d06ed343667e88dc9a1724e45458d09900e2372664c52d199128065008a811459341e439854a9a0b0d4444f4d0382160e52680c7ed005133fe41088dc933329c44cc4cfd988628d267dc16919f30ac41ec4cf786aa33d63d7889e99e71fac678c4210e6d33be3f887f3026600a2663c7f1198d33b65c989b699d72e4c5014ce9901a339e377874a99cb1bbc3a84ce38dee1d32670c6ef101a1dcc3a64cdf929e207c0174cdd83e21da265ec2eb079e32f266dc66f11c133663518cd7905e23d266ac43d0ecd334e1588036977f2efc5454cd18f222262667c351113933363398ccb8d86132626488dc936b2a044da4cc98d0e162a51bca81146d331e3f9802892df28cc4b74c47971220346234cc58f522262661c8170ea9330620e855e926324c4537497194f225c265fc43d0b1932f6455838e9977207446f4cb9805e03dc4a7897394f625ca65bc5c9113d32d63ee8773181532ce3378cb1902e2372657cc4511c132b62ba84d311b932ae535867912722a2c4704ca9875e0e3a653c90d194b0d442e7889c99471bdc650ca73148a1d3264fc55f10f2233a64ec4230051326e289854a93370b8c1a88336926724cc4cd4c9990ea26cc5468a5c992f1e8c44c4c95882e157a649c7f70051324649c8a8b11b931963d78c64991f209447b4c8d88861642645c4e10915322645c8c8794da32165408a7e925f24bc53f88b8990716cc44f4c818b66227263fc5250b1931f62de889898f71ebc6284c79914a182a63bc92f148131d63d78c4e98e719a44704c718a4a16bc348858a98df1a742c84c698a4e31a2636c437173d31ae3d7889a98d318dc3054c67926e26f2632c5bd114131866308a0098c726d4630c92f18bf29b44454c5d85c60d3419c4935926a281a62dc54b147728ec52d8a0498b30c2462bca0718ab28cc4dd4c5395022802628c5bd113d313e1ad889e989b2f144dc4c4b839a08e2624c80d111e311e46f8c4594d6310e5468a8a98831d2c61fcc0f14d530f65378a7114ad30ee34d85909873186445c4c37951624e4535888a932329a44c84c3586ea270649c89c0986710f460d4c318f3e108423a4c2f8b922262616c42b0aea13543a54c2b8aea239c614ca0f184f29c45484c25887a1daa611c95113c729a44f14c219272297437b8874983f205c46f46778a3619dc2158574983b109c3a54c1b8a4a16c42c64c198f1a1daa5ebcbd71369305e1718351067130564888898982710f43cb85bd0ed621f42c64c1185ae0e741824c0f951a28fa606c4b90051302e377871c9813241c2e9889c980f01fc2b14be3895e2f8a602c5250b66162a601c28f049930061ef8497090210345ffc9e914f2275a5fec73b0e7212ec3f7802897e313a45f84bfb906213a401b4bf98de21f2c3e04bf783d61e643b54bf58de21f4c3df4bf394fa29265468a4897e30ad401b4bef920a23d25f6c6f10f8d2fae258827d00512fa60ed81a697cf09541ca4be5900a2d0a5f1c4b1119d2f8644083830c152f7e128839097bb1c144414bdb9056240447a4bd9946e2f5e5408a6c97ab2a9c0368ad8948b296c5224b999732001a5e9c05f0a912f460d4873c979f0f4c35288fc979b04f41c74bcb8216182a5e4c42709d92f1e539871b178b24cc51d4bc38af215245df8a0a978324840034bbf927227fa5d4c007036e2ea25dec64500512eee2df858c977323fc47c4bb78352069a5dac94f176700845d8c92312852ebe402874c923b24740034bad80de2eae0038ba98042247453c8940974f1dfc38e4ba5805e13dc5d0cba112992e8e4f48ba194f227da5cfc87f170d2e7621e8588973710cc2438400973300bc4908a7b129d2e5e4a7802e972b22d45c9c93115052e4652e8a8d14d52e3e1a980e6971b07ac3b54b8b815616325c4c77911112e1e0f8876a970b1dfc4444b8388421cea5c0c1bf06412dfe042856496fb2dac4454b7b8ef2221a5bcc1cd0e752dde56e877915bd2dd658c877916352dce2c98b6b16e310842af4b6f96de2d445ac877316bd2dbe5b78b4d0ef22d3a5b7c7750efe2d5a5b6cb270b362d025b5cb6b16da2c442cd8b1496db16842cb8b2496d72c745968595168d) (ReplayFast.packedGroup 6 0x75a7a7c2ab04ad3d3613c82569e97067c0ce838c9e93109c3b34f47802e17540734f458c3222d27a1c7cd1a123d0669488b69e7f0e5c53fca8114fe22da79ec27907193cee28386e29e7321e42c54f378cd232c279ac4f917432e840174ea58cd23a92799c4150e6d3cc621a85889e5f1a6c47e4f2d8572076c11b4f2b8a5a220a794c24317f1394e3d2889a947f394c51f4f278a362c4a792c433082a11c2791c8431e4322dc78fcc8514a93c7620f87369a032a4446e47fb8fde34023fcc7f9004e1fea71dc05b1c75277e53c89de9e371c7439186f308153c660f88334948729c4521874c9e2f07dc19e4f15804a008c3fe4f138a4e19044698d791e23181c1448f0f825e2f8c0144f0d8e023c2e21d876a9e132a0c517862f1172048435f4de78e12379a75bc8711d6e237a703c2eb11060e341c983cd1c0d3c1e1e68bf09e0b0abc12b4f038caa194c0144f018c9e19440144eff845e08b423a4efd898a15d277dc025004e0ee26a6c35701563534073845b1df622726a6c13302fe05740ad8d4d0b153bee2c6858f11020cdc19c88ef19f53be60b483d89def241444c4ef58b2a37fa779c775111230fc3a84ef186420c74777c13901153bb64828c7c9dd71eac6f94a5f94be21d2774c1c10e713b9e41683d111ed3b963ce873e9dc70f5c47c4ee185020ee276fc5250b66158a626c1b5189a38e276ec1650b213b6e305860d07fa122a63bc87518ee1d2a4a6ca791299313662683049db30fc42454d198e96346438d4ed78272331a709c8751c2615d276ac91b11e93b4e017809b12a629444b44ed185ae0c12767c54714761c7a766c3cf06793b2e05c8df0972b23fc7424a398e362e5451c4ec98ee61c6a763c2eb06793b1645a8ceb0a8d280e5388a029d8722b47374b9397261c72760ca7114713afe5098a33152a23724b6ca7112d93ade75b8a929d7b227444f87a9122d38de37787771c6d3aee3ee8ce91caa22d2749c5b11d253ae603f831e9d6f29143a54eb585de0432759c7011d630b8c4414d959b2a221a757c00b00aa377a756c74b084e39f2755c1b506113aa648088251d093a9e2ba874b148a2842752c8871d47311446e4ea1911229be5378a71152232c2613c87511ba309c5304e9f8ee633a471288e09d3b19a46844e9b9c4a237274cc797113d3a5e0f587689d2b321c4444e938a4a2e72748c3c306693a3e40388de9d1b1c043b34e8b8e52220a744c8df188a2222743c4270ae93a1645188f494b3296c52c4e83910e3a0669b85469cff1e3439b4e7d8a4a162273dc701039a1e3c39d4c5594da223a503ca0718aa0c1a73cc7cb1ced14de004800d0a6d39de378871c92a325440174e759b26221a739c7890e6d39c63f58ddc946328cc5184e6f85d6220a5f9cbf30f8139b612b83909cd710dc2004e698016042c6ef4e67884e3996049857c9cc71f344214e618b92227272fc39d117139763098e4a9cb7203446e4e59970a395e3ee8d929cab303c53e4e53951a294a728c08501d1393e69488b89c9b22d469488dc95171e14685888892733424545893914fa392e3e688b49c931afc45c8e47990a28b2722c35701cd390e40286f70e953906175838c9c7b017c71e4e3f80fe0c8a63fc0ab18fd38f620185649c7738544414e39836a302a71bc1b50e3d38d62d088869c670bac1c74e31921631f63d48c7c9c5f1f2438d4c23984600ba685cd0b14d538b621e87970b7a11ca715c5a116f538a603683089c4f21d43a68c7798ee297a712ca911c4729c45214e218f2e226270fc5a500da318663085489c3b16940368d891119386e05580e69c330b8c1c74e17884e282a52ec93914ba21d270ac00900161c2a709ca0d1502297a708c3fb07ea11ba707c3c311c138361cb88b89787144c5e14e0b9a3e29aa704c42708d9381e02d810e9c0b038419680e89c070d5c44e4e019006219a6ffc5130a8d37f640188dc9bf714d40864df98de21f2c4038d0d0e3937de1aa83389beb0e5c46a4df386b6226a6f8c5130a9137be0b786c29283008424089e9128135566aa871c9bdb2f6438e4b9190ea2e444464deb90ee37a60fb876e9bcf07dc3b54de5914a18ec4694de38ee211ba6f0c7fd11a9377e24586109bbb228c48088d09bb7228c48088ce9bb3228c4674dd798c60c326eac70b1105374e40b874a9ba3201c6e7c66f11b922f628986290a9233ac45e4dcd915623da6e5cb931b5537260ff884297272e4c51c4db186a236c26e3c775110d371640b874c9b871e0c4434dc183ee069a6dfc51d123936f633186069b7718a445a4db985c60c8a6dbc7c911a936d628b8519175536ce02f8d469b630b8c18e4daf8de21f54204871a9b5b1e44485889a9b571f4c45b4da991fe233a6d3c42708dd369637887cb0efe1c6a5e0c007131e248653d89209247248c2038bc0976b2ed40174da38f8e1f0424d84809b431eb44364d9f80d20c1a64dc06d193536763cd87669b3725040104d998e32152a6cbc8b9190e222a6cac7cd1b272e545374d918a26363e03685489b1b164c4434c5b868a222a48fcc5b0e35247648f891c9b171f4c45a4d8994ea24d42a44d8780da0c1a6c2c40308dd360e122824b0bc617840778d8181e635fe23f847b175535f643c80ab177527a653c89e8877b0fc4256842487770ef401183ba9af7065419783209af3)) (q (ReplayFast.packedGroup 6 0xb5c7f8c615205e3fc44ff502f8a9201b468e8aa2a05b2c045818ad10c2a144c16b8ff70de2257449a85130a9201b468e8a98a043270c30a85490bc2151c35f811f00760f9424b9021203e2ad4815c2d7139140a64d78a491b061f027f7cfef01e9409e2ba8579203e052c4e480f505b224944ba5025828a010c08c80f4a0470d5c44d5021946e407c4e482dd124a402c4a287770fae287280fc6ef0dea402a80ec40d13ae277c48e901b8df610ba80cc3c51fe5405e1e28ed2a02b1654581500f93922a3a7fbc51505ae18548078a0d145a15d42bc86bd0d7e13140a28ff70682344c2f18a1f1406405c4ad4d13828a03bc07981731a26026a7fbc4c5036a145480a86f30dea405c4ff8a09135e319c2f185e11da203bc07984951fed405e37a86f30dde37c40339008a02b06d428a82d712b6257443a8a1f126a319c2f185e11be23b44077849500da0e64809c173202324ac4c0500f8a2a0b5c806c6f11391402e2659009885e001c4f3500785ae314c4da89c906123b4437986f500de019c1cc891d1b36401631390038812151a800c6f713913ffe49289ec9ffb2b6456b866515a93fee58a8b130cca2c427fccaa71fe62a927fbc39917553fd64bd81729fe7145430a86bd0d7e13244a3898102e6046408f85e30a92280c50f4ff18de229727f7c973172d3fb630a89c91fd71ee42f04fe98a3615e2666c6bf199a189c5da4fe795720d0c5684fe59fca3f9c599867916493f9e334866f16453f965a58b310cca2cfa7f1cb470c322cea7f0c6a31fbf1a9401b4fdd89ba139c2394fdb801e0fec2c64fd995721e045844fd7911622245b687831582166c55e4fd589ea13cc5da4fd388ba118c4334fd19696186459f4fcf8ff600a47e6c4230e793f2e15782b3034d3f260fa876e9f8f36ac5a84fc58f261d9a7e1c4e7088d371637b8dc49f733ee47e0c7d316a93efe5b18b5d1f7b20143df4fbb82c604327dccfb516a93ede37887d30e353ed6378871a9f671f343e98b4e9f6300c435746ab85ce220a353c6ab00661a9a7d7c16701693eb620e846c9f57104c2364a8198922a027d4c7070ecd3e9e3c0878516a13e8e173888303360c72734c31f064a0b9c0e94c4d9682169c5544c4998922c942cf8aa69443288462688b49a9b34cc32e855e9a67159409d855e99d30ba42958882995302c419b4c4d916e0e7456c861915ad31262cd85a71545298600482e914c12a363b484570edd2a065a38b2d0b3a2aba53dcad915aa166c5704a79873a1f745328a7199da22da513c197144d29a63c2888894cf0d5c54d4a65836a3042531c7731589298603f8a5f86420c7c14281d29443288445a4a5b8b923a62528c5cb113e14940558d4d1a6528ce2e48d24944f09e40e84a2195de18645764a1d8366302a50dc777189922f62ca88bc942f1de46244a13915a39a24fac77319d127ce4538ca893a70a8c7d1402193a60082003c9d3000d26b64e989ac92d7274c4b5499593a62652017ca27005d24a6513892893df289c4f749e5944e27924a3ca51128d24ae528892a924f2944493492594d224924f5ca69142d2626534898892cf29a44b3496194d2258249fca69127d275653d89ea933f29ec4cf498794f6261a4afca7b12bd273653c89cc933b29e44ce498d94f226324b2ca7912c9256e538895a93932a0452f404b9502012a4e1ca81143926c654089c2935f2a3450d427593aa09d24a9c9d512a526964ea89c889af28cc26b494b9466252a4c1ca33144125e65198a128953296c254419394b6064a43aca6710e92576532887492b7298443a495994c621d226bc9f509ad12a64f984a885c326bc170495593620b8213ac9a504e9064e4c1819282ab25e40aa404b92b2012a4a9c95d0095252e4ad804a805f2554017494792a600ba010c94b004125164a280209257251c01040079256001a494c929000d249e4938006924b24940034ebb8ee63aea68cc6ef1a31357e4528d5e96fb2df45a34e3b80b238ea757c5351d5d38761a28e1c9cd314d47344b73910a2dca779c6ef1de535ee1768d7a99871bdc6614f0d8f1a3c3278bc2ed1e2d3d1e1af8f4699530b946544e398eee38e26b6c7091ad935c63848d7097b7228c5ed4bf78e122fda5f0c87b17c13d463d18c50980709e47a84bcf91562f3a130c26118053b662568ed89f4b1e9444f4fa384ee0b3a7d0c2eb1e313e7e09e86611f3b009c1e04f9b92622a447474f99888a1dba7cbc4eb09ba21aa7cac86509be21b27c9c01708e53e462748838949f296c5274f8f887a16dc2354f8d843a11ba7c5c5b70b113e26498888a9f0f005c0744f85962a2c745888b6b1f0730dc6e74f818e72107c3ff49b794e226da7b6c51b1a41292e3e08a6d129f2a0452549439ee22074017894f14f6250c7b687db0fb200827bfc41508013df620f873e9ef7222c53fca7f14d93de60b1838e9eef146c588494d929a00ba7bac27d04ad3dce34888f89ee318bc7b7c3a511713db645b88b5074a0e8c31680209ed719d44704f6980d20e941834f67824e0c1a4a4c021144e25227b2c6791ec7146c2ba4f6190de1c6a7afc881071d3d7630c8b129eb7109c2c44f219e4221027acc6690c3224e2490c921000d3d5e58c881716412ec61608021176226a27aac021081625144edca6913b5276653d89d89ea7109c2be4f51832e) (ReplayFast.packedGroup 6 0x1dc447083c7078a1e3428d8b5920aa221c30a8a751c3a28c47f950519fca41445a58b3116422cfc57285950c2a144c16b87a320ae1bdc70989c914ba109c5068a2d13fe15e435e86bf0a92151c27780b9080611ac2ea8ab2a0af0b5c5988b210a262d2c30a859511360d5c559806d1be227fc68f89af14ba15d42bc85e10dfa1bfc04a900aa0a32bfc5688fe505ae41442c98e2120aa144c2ca8c27168541565898b190a36309a828cb0116060b5c7f2851b184e4142829c13d0cb1414628d8fe5160e38842ea9053141a314c8285053960e146c2ba84271e92200c46e8a911406414654f8afd00da18542a44cf392ca33cc827c7a3185d309e37b8817184d413654788dc9e931c043c5876699e714e44b28fe519e62cf45a48ae316ca2cbc5658b690a360b5c1a1859b111629b453589b5138627246218fd699e733cc5684e8d8ee23a94403881715be1e2456e4cf39fca3a345b38b31167e146c16b8acd06862d2c2cd888b14da27245358d1f0aea0fa437686f70dfe3d246798b5d084e1d9c3b582b310721304272902d201200e4813c1f7001d3d2637b878d16b93a367f28e8d165a2af41a18f49152224c444487710f0a1df42108b2b209a2ca27a4c8dd1a12205c595902716513a367f28e8d0dda21bc7a48ac11592166c8278a91141e24c42ba8c5b110e109c54c87710e8a2b143b3876b056633cc41c84df0842172c235504f8dda1bdc6848ac5158e1e246794f499fca3a343768f49152224c48278b4706862224534877119e62d12827ca911262413c1a1859b1115413e43786ed0dee1bf437f8b59209e164c54084210f1a358439b87f5050e00a478180830ad1413e5ac8a91141e15d43c6842716b2379c2138b590ed61d9c1598cf310721304272902d001e00e4804502d8a52106c2004f49a09e270c43786ed11ba200c816834320a22ccc2cd888b14d61bdc6848d1f166e2ce42ba87891e91414647083c5078e237443786fd0dfe1ee440e85e912a203cc4924fd7868623841e283c711ba21bc2cd888b14d629d468f8a310aea15e41f484d31fad3a3616b905115822b2455f859b0a36384c4e4842714da2a3c44388dd0ee21d1c4018e8d1589414616b904f1392146c28e851f16662cec2cd8343111629cc5358c4311c223741e383c51006342440b881d16722cdc4a887890e0224943b481ab0496076c0c9504f94da2a3c816834311162224534859b0ee21df45a28421168641363f587010e6d40b646e8d09102e2d7c5ac90278fd61e247fec70119e125964b28b049faf254481381ab124a1ee47fe496586c625948168fe51fae2cb45988abd15aa0d0c3c19043036a0b5c5368a6b146e26d4621830511c223741cd8399078e0f14378881d201b1c745cb87d517653f5e7f28fd715ca2ad456c8ae115ae29ec3c1851b0de2221c7528a6d14d6270c4e48d1f18860b7416f85750af223842698151078a0dc44a885e907ca24927ebcfe505ae40343788fd7167e2afc59d81b506861e0c8218a6d14d628dc4da8c430e3a0c14825c8e111ba20743ea87d7073641261e39045878a2ed27ebc2d70a3629745358fd716ce410c5664fd785ae146c4e48a8f12ba25e452e8a6b11c223741e18803208a2b242cd8dc71fae221c7098579158a0cfc3b8842701261d9c823c87f066d411616b851b14ba29ac585904386863f5a806c2d715822ccc5a3851b068640347eb502d9fca2bfc8168b00a07f1e4444d502da05a164c81f8ad90b3a380c54d503f8b26146c81f859d208322741ab8a9ea07f0b5c5a586f113922a3c46e8d09102e2d146688b42a05b40b4581503d8b9a380a816d02d15a140e60798baaa05b2ae481682d70a361bc44e48a8f206b2384587502d836a0b5c28d85390de229744ae89c91c2628ac4d9897913062a3c2bc8b0f204f05441e288dd09a6251c4a68963130240b42f186bf01de409a816c2d70c36185c6cd839906163b4401d834100e5409e1b4817306823b427fec0430bd13fde1e288dd09a6308c217496592ca2b9a7f8c9c30bc6409c2f0496592ca3fec7fb8ff116d63ff48168b331646144c81d502d8a2a40d43328b2d20722af27fbcb41164e199459a4ff19ffa0b5c8168ff716462c9428a8ff09fef2c0c3328b0092cb25945b58ff7162e2d445618b4115b62c9c59a903786860b5c2898615111629b45358a7518a6272468f9031946215d4810d01d0d793fde5b58ff715762c4c5888ad3163a146c8184ff79fee2cb455e8b2315aa2c941a181b50a2a40da7fbc513206a3fdc55a8ae115ae1e0c71a8a6d14d629d46298d1f146215d481085789fef144c7fb903b957e2cec81cc1b5068640de445900714d93fde16b85130c2a3fdc56486f114ba25745158a6b12f2260c35f8c5b0af2344c2f1503595822d1c56c903186860b5c445900da01a29b24b2c96515fa40b62c9902d164a168c44e8357154540b62c985950b32380c5534965a05a2c5c5a08adb164e2cd430a82d70a26259462989c3139215242a385e107da019c24b9030a0671bdc5a650318dfe40be206800713b9259628982d70c2a283451685750af21af435f8145205e29744ff85490a8e01b403383dd093a10344eb8965013540be30a86bd203a27fc4d785e30bc203cc37b83e90dfe402a80ec3e9098a15242a38067093a4072816cafd205a2c8c56a8b250a2a))) (q (q (ReplayFast.packedGroup 6 0x270c4e48a311b1e15242a3908f00de019c1f1903b0cd61bfc493891d130241c46cd503b87c6178424b8d9b0dfe24727f6cb210c2a14545668fed21122d527f6c2d7036a42348488ab29fd7064c4b28ab91fd60d0c7f686690cea19cc5898b3d2076168459a888b14da29cc5358a7518a626d44a78933188628c484b8b9712a225344bd89a720f6423c84c8d8f0a8e15240378bb320e3127483850998c56189c5d9508f868640de16b9036a0f724fc58985a106860b5c43785170a3224940d583091da201bc036853f073205cc5d986c509de125427a801316720b0c3cf820f20ae063440187c69fdb2ae41a18afd0b42222c5368a6b188623747f6903b166a200c6848817167241ec59b503b868616844458a6d136a28dc44282d7036a1e0c81d908b8612150643785410e3d3fb646e89c305ae14547f64ead8f063ab283fc88911161dc43c1877d0f0a169c58b8b1916362a84380843d0fd61dac39b8739082a0654007853105de35f44414feba0fe3fac3348b131676423c8455097878a425640f88dea12706ac0d88db4a11f423c3349093036a0b5c1a0806d061226cc52e86ef0b7a388459b508f8cd2198c16b8511211e424e55290918b82380a847c1b5068201b418489b9148a16f47108c7d0b122cdc59c8ff9884e27d27f5cb011616237447083c5078e0b5c57e85150c2a282482085930b823fe45178a2d12b6270c7f54a098c2a145416b834100da363c4ff8a09135e319c2f18369060d42361a08c5980da31646c750858b7a227283fca8f13862a4416b907f163a2cec28a86150cd2256c2f185e101de09d607980f104e90aee0cb873c84eb0fb454789c3152e360c37f847b08fa1ed4490891d1b362e5c1cc81b1057609d283fd07f0cd2421283fd07f210b2c4c842908b966a42262de8c96a10f145c28c891ca10b0b5c37881b515222a3c4e485bd136e3b0444c889d0ee20cfc38f8541061141fe83f85bd05ae226457e85152107309c840cb050f162c1a83fca8f05ae1bc483ec9c90a2a2bf283dc7010f1233526c7c5a31b1d064e581819315a1412e29189248327064c55c4c81878e23820c9cb0f032632044b24ead836a1bc41a1888914da29ac51b89b518861c748258ed099030b5c2928ead1902198c3348b3516761bc40da85b320f2162444e8771084e0cfc71e8a411ba63a4c59b4c819d5a32043b88b0b20f316cc44c4c819d5a2c140da8df919022a3c46e88170b622c2c7108c7d16ad32067568b0520f20cfc6408b0aa0f306d437882d70a4a38f42d98b0aa043148c48e89d708153ab62d88ead0ee21e0c3be8b4d1d2630cc83281670e0e1c24356800f1fba029400c4ead8b620d0c16b8525111229b458286f1036a38f2750c7a916c538f651b89b50e3e38f4184419392ca408475086631d5a2d2c5608b33168e2b641a1867d0cfe3a4c0c98b42a0ef14942da90758156162a756cea10cc640844b290750cd22afc56b8b3b06863a4c2d88b370efa205c37b888914e6291475650759d42198c810896516ce2b3459f8ae50686199c3358e9316ba064e3be888914da064c53950738dfa14844e4507182e61b120c9ca4505ae1bdc4e485230a4241bc3a6881b12a2249412581ab032541be0ef81dd17313a867508b0ea0d305bc831c94d13ad415675188889d4340844b2905515c62b2c5b2834320c62d6c3be8ea0a0c71c043c69069152224c4444878516c23a4c6198d4320c5415682a8ad0a0d71084619843d0aca03242385055a0aa41ac6588a9112622c2c292906d0b2610842af8f030fee1cdc39f8877050a2342836cfe7111541ae82a8cb11522388c3b88525102e1bdc3a58427084216c460d8d330aca02c40558088a0ab41548338b06a0d31c0446e880319a9419e38090659d2630cc66a84eb20c7059c35650618686222a82fc70119a9417639d873720b30a1c0e850578fd6218a82ac77120aa2a44498878d16b22b141a18888a0ab1e343cf8cf2a0a302ac19b5037873206c4182503193be275a810c9650b66325a80cc5230a4203c45cc4ff393d2366a746c39711ad33ce46e8d091403205c5ab496592ca33cc5008b0c9c2f16542898a91152a280c507903112b528063868fe520a22dac5008b6716962b345988b21167e40dc5724a01a0a22dac7f28a0116222cb455e8b2315aa2c9428a86150686222c5368a6b14ea314c4e18c43146215242f188e100da03c480c4a0195a23f948288b6b1d1a0b5c7f9851b14022b045a38343184e2df470b8b429fe70b5c5898abf1676144c1a18c2711162cdc70bca6b0e02347c621857511ba109c401876694030b5c386851b1c2e309c5004e178a362a4454a8a03141e24c44ad8a310aea415c445834320422aea500c51b05ae23744018d091fe61c0457e86151616385c3f588630e6e13bc20186bd1402151a70bc8dd10062b1c1a18e169417282c5354ff396b241545628b57068618543f58863111613bc53a8a310d79385e44587671c2e29aa746cff315b22b847468ad69fe71dc416b90590a363fcc5a3888714da29ac4e48d1f188615d446e874916861e2482dcd09168941663b88b131676144c4438a6d14d6272468f8c430aea23743a48b370f12342459c4ff385ae1dc4386851b20b2309c7f950598a362a4454a8a03141e24c44ad8a310aea221c82bcb1d204318548104ff385ae) (ReplayFast.packedGroup 6 0x401c86d90e6a00f26d451b85a105ae06d43c1908b200d439e4458a6d136a3ab44d882d711a2233c1cb861306ee0dd48718cb8a1cb16844458a6d136a40dc7568c5305ae237c1e2894d12a22e5c6cd9099080a438c49281ab061201b48698a9ea1c714640338c60880b145c2028546a1c314b483a8aaea1bb2cb486cc52d21a702ac861c5bf0b1542f684688a505ae23841e383c5161616844458a6d14ea28dc4da8a311d5a40dc66690d102e601b486190bd060d43464bd897d129a4264865c4c90d79430e03683090356432a846ca911fef24c458589c58b42222a4ddcab913760d0486c49bb9572423486188a505ae26ec331866f11b63fdc86989c521a2234c1cb837701d6182c2968afea1a3191c86e4ff786c6229440188d1119e191c1dc8281218a1ea443249bb9572430c4dd90d3152243743238ff721a22c127fbc8a511a60e5c76889b31a3e2ae48698a9111c20f1c3e482d714362c1c86f8aff0b2a144c2ba8a5d0de63fda86fc5bd1c41437666390c4a1a7229476089b71da242f61cb90bd11a526ee40188a506c6234446783970c26191c76883b9136626ec12f8281188628c447083c7078a434c86cca9f0baa4102869c5a30d7e1af40b884ef1faa21a458450c3a18606c40d581b5114a434c331866f21b2436e86d87f70fd62ef4788852d100e2caa86dcb270a5a3c443238cc7219143660da81a9100622941b188d1119e191c1dc8281160a420486c873916121c044068b06a1b31e7443250d385ae2c14840889b06ae2a7c86590d18fd643366848b08a197234446783970c26432a840cb0521021e744068b08a197168c0368307137624d45188d8f0a9e1afc35e908702e212746cd50c9900e2d3a861c8a5219606d458290c30fd643164038b08a18706d4866508d9572431433186750ce619bc86890c311be0f1416b8aff128e2e5c29690c912d23c442d1806d0c262ef4184908d04be26ec28c893512de027c2a780bf02e22ecc20485bd192e2c12861c8a515223b044db90c2a1a3431433786730cea198c55c81b5035606c486890d2a1af0cd486ac1db1b89434e46f83c5114a0b5c5828aff12a22e5c29690991e222ef43fb88d1072e43240368307137624d46c785170a322492868cab9218a432e337866315223b048658aff217a433e2968f10a1972a444db88a505ae23441cb90cb060d431655c88a511ba2a4476089b7206e431486183c711ba06ac0da8a91136e40dc75682d7152a28c454789b11d82229458290cd217a1fac4698b09072e42c4183837700ce050c49289450c4e13d436050cd85ae4332862cab9218a0f1446e8a91136e3ab476088a505ae433c861ced1072e430a867ca9314b206d458290cd0f921fac5848fd5041321041048846a19b2a444db88d1119e0e5c30983071c2e432e0368aff21932a7c2e09040a18b176446e8a91151e26c44db8ead05ae43141cb830706ee019c03680f712ee25c44bd8173152a28c449586270d7e431e2c99040a18b2ae446e8a911d822294861c8d3217a2342860c5bd08e942fe4218841057a3f5285ec7c90c8e2ef466387f716122c1437881b50f021c72858c5170dfa256a856c4e107ee122a84dc5130af13ab616b839b00de0c1a181c193213642b45b48b6515962c7c75686630cde2cbc858804b8cde19cc33a86630606012a7f5c30702360dda181cb2f163e205c857404b965e2b2c5b28b1f0a4e0d0c8358a6d136a423c53a8a3114d6310c5398a451266253c16b88df078a2e5c4a6802f20ee269c4c98ab10b4e012c1828307035601840348921176611e437e89c90f7e0f9c25387cf09421d2c16186c503ca02ec10a404b965e2c7c83b8ab111be0f145cb83c315962d944da908f129e0d0c16b839b06d20d9c5d9804b0612018424d86fd1fd5012e29382d70606253c24d886f0dfa1bdc7f58b5b0072012c049859121773c5c85bc443001d126e3e0849b0f8d3ab658f8acb16ca149c1a1906b14d6310c46e88031d5a2d4c85b87710efa2d6c380842120b31da439d8737032a416285bcb1f1596149c1a1906b14d6310c47083c5078e237453689b5211e29cc49990b7159606a44018d09102e20745b08b5b129a1e2438089a70ed20b0c0ed8210a16f237458f90b7216b200c6848817216a2d845ad807d0e021e243b4873b03ee106c00750b7963e149c85b90b98842159a85bc643216b342440b8b6116b61fec859c7010f121ce2756cead16c941ae444888b0ee21e0c3be85930b36169c5a98b5b165e41ac55850b18efa42be7498b5aa15b428c57e50ab8fbe13d4420500d8de2207c80650a982e61b02853c3431615429676c8566a1470d8c84b4937836a1e0c49b8ed0a12f229432088d3119e0a2429383b9212e3c42850c1b50e45427e4db8931060e222c02f85930ac5426e0c98b0d21362bf265cc29b19713c4645288d3119e3c44305509d8f0237e284dc3631e25425e09781390c1e159c83dc4e31db13c4e452864111a6233c14485271e2641c409c802917c6183c0278fbaa0e3149c32090458b92158a0c9c19315a140ee4e4867f0cfa41cc7f5c6ff12423faa7f6c515111629b45358c531386310c2a385e30bc2238446e80f1092e133c8224feba12e2e5a4b2c81d172d064e58182d7032625947f58acd16422cfc28a86151fda2d9c1a185a1111629b453a8c53136a)) (q (ReplayFast.packedGroup 6 0x291c49f8bb300e605cc31680410d8a256c7ea86f70586004c10a47bb873a26dc16b8307206e0f141e38e5f1ee222dc316911d1b362ecc495897d12c605cc0398041129a256c33987b706f2271c4d28a31152e332a26bca83225110c689288dc881f2a844dd8b1080cb0e7416b8431150626dc183805f1da206ac0d48a65150e28c453e8c43150a293c4988999078a0f1c26b87bb1112103c3be8785003a18bc032811f0f7a1b047c2c4c91e691ef649888890ee2169c2cd85930cc619cc46d8951124a1bf44ad851107d61efc3e487bd1f0a41dc7498aaa9f0b2c9c4b2c4210e7d1ef67c2907515411eee2c98b1d16a2149c254c4210ac9103e1ce8a83136e299416b8307206e2a1c5188a7d1886270454283c5078e103c31686b51766259446e440f8b4e0f141e3840f176625f45cb81730ce61324360440f8b4e0f141e382d7073a103c46e881d128e258c0398041007a256c3dd8378881f169c1e283c705ae0e7433986b9128e24b44b189dd00e61f640018041007a103c4ad83790f7a12a226bc39d05ae0c1c44584d70c5e3da408f8aaf21a21afa26bc88b163a0e7476881ab14ca0b5c183903709ae184c89644d7878a0f1c8658947005e25445cb8981132626ac5238bb30fb2135c35f88dd1a1205cc05d8787902e0b0c10ac78703ca085226bc6630cde236c5969077155e018449286fd08f21efa218c3c5078e0b5c1ce8e5f1ee222dc309862d225226dc4989037060e2ecc495805f13c2258c89685930d6a1aec26b85a700e6000c020895b08622e5a26bcb1d0a4e158a218c8890b361df421889430f6a237426b8a94a25b0b5c1ce830700be29944458b1d16a2149c85c512b860e017c85c512995220e7445b8e5f0c5a3dc41e283c722360f141e38673172e1f6c5d951278b262dc288cc3c5078e4462892c3c5078e250a891ced1206e44860d58baa8087147c0218578a233222c53689b5206e2ecc5cb86732231447e20d855ea23b0b5c81b8307125600f44bb80f6a237250c46e5119952228bc4be9119172d318e631908ea23313240b986c28a7714ec58748a1828e1afa29dc1930a762284581511585ae2a0c53e895b13821eec1ba50ef92e2366a4b9c2d7073a251c4a6897712e6397c45b86310c66366c61ad03704ce30d44d9497385ae2a0c53e89b7138244541bb48a185ae0e743148e5f14fa2704621837706ea237c470829b12e62284877511793762bfa877c6291cbe29f462188e10ce619d446f839d05ae27041ba829b06ee2a0c4db8a030bb244244a38b9712ee03dc037830b0a92062487b50e180de0c2a4b9c6730cea198c3148e5f150624c44b98ac921de27124b9c5390bb225cc2c98b6b0b42168c870511585ae3ab4183806701ed25ce3148e5f150626dc50182d7073a2e5c4b9910901ee01bc889c30b0a9206ac87b51098a32019c2a44b7d8c52397c5418a03150e28c453e8c43136e0b5c1ce8ed11d5a40dc18381ab00ce442229dc19316fa14ec581510f948a2562656c6811959443626985749a431a046908cfe8a7714ec55c48a18b26168c820453b8c52397c5438a3114fa310c54189b7078a0f1c16b839d1fee0cfc1a08a9f221e06d41858067221a14ec2c98a5d11421bbc888c797160d443676090cb2219443e848902315fe42046e7510d972e175487e88a112b61dc42a04ff78c52397c5438a3114fa310c54189b714060f141e382d7073a3b447569037060e06ac033806d218e44225becab90a723fdc5a383432216222c4448b7d0b4a1df42968aa721e22d0a885c34305ae0e745368a6b190a26d472f88b7211e3b447568307094e06ac033853f128a249437e8a5c9fef429c3148e5f1fee2a0a884c405219719cc8654405929a10145cb419383262b42883cadf101a2b72882c8a511a623443fb8bbca2071e4c66a5101903a237287fc5a1129a2e5c84c90ff21ee318287fc06b00c610166cd84051241248e87e8a5d0e3e0b7449150fd8dea1bcc49050fb8cde426a0c9cb0303262c3287cd0991b1e43de28b8519124142f62de858aa02f0f1c80b49bb8a5a170483a43038b42222c53689b5206e3ab453a8a3114d6310c0d583e3217a0f1c1e288db053d064e18189bb032543d603780671b36251448e893f03ba004c10949bb93762c3a879c5d5192d43ae2898b30a00f0bb4177800e937726ec80390eb1fce2b22878c0ab197d43be1a28a9921db198c33790d9157943ae80389bb214d43a62968ccd0b22439e34c8036997f16fc65f50d18cc619bc86e4cdf902e2d62666c445006d0a7e2d090d102e63332107c2d70b42222c53689b5061201b403390371d5a29d45188a6b188629cc49989b111be238433a8673053e337c4a68b97127625ec4d38d9b12e642640b980f70d8a0dec27a818d00260b0c107429f852a0a6c14f820f06f603dc4ba893f00254396075860aa11b0a6c5da4cdf8b42222c5368c5321190f8e2d0888b14d6310c47086730cea237c53689b51d5a26c462981ab05ae0f8c0d8909919bd0f8e87190e50a2e151c1f189c8a1cb249c492897712a203dc14d837aa1b725345cb8d9b213210242a750bd8b42222c53689b51d5a29ac6218c5311ba237c33a8673078a42364a68951172e366c84c840521c62492803c9bb114a176455c908d217a198c33a86730cde2c2c57f85a10a5a222c53690e511b6) (q (ReplayFast.packedGroup 6 0xf1c7fb8b0aa02706ac1844ff78b46316c7ae8a751462432a7facab907c70f8c57e4d9f85ae0e6c6cf47cf8f9e366a1f1c5d91fea2c2c03685a306820b5c62d8a6d136a0f8c1844ff5878a19cc33a8f5d16151f3e3e790be9ebb01b42d1834105ae316c5118a6d18a626d418481ab21fd288655c8a2119732bf465c8f5d16153fae29680ab066e0cec78b82ef03f2003c874844318dd3d7647083c5078e288c631829fa0c229d4518829e9cc32a8486c8b109c6f14b483a4303a1ba2aba107c3430606083a65cc5a11615318e1a1888b17ae3ab2511c34318c528863378aff0cc6436454f49c7878e0f145cb493f8fd22872032c06515a114ee3cf873889af23841e283c7117222d435e90cb073e12845da44318a5a43c2032c065161d064e2cd8b3080cb019455c40bb990a397a032cb0301760d0403281930862135c85380ba8863085472f8a8314fa26bc6218b010cd2237457e866905ae145429d42158c523d7205dcab901762c0a05ec4211ac102ee0328193017602f44ba8431042a2cec4ba89c701760b5c1ce8363207a2a9449f88e115222a3c64289b1144200ac1ba85110f6e256a10ac39d126e222c4448b350b361dc43be8b2320ce2cda05ec0bd18ce2a2472f8619160102f651183c5078e0b5c1ce8ed1206e0c1c0d58b010c3219a472f8a7d150e26bc6218a31197225f40308a970b3a02f410a4cb99cbe2a1c5188a7d1886431c08fd0cb0d7e253408f8ff4944702ec16b839d1602186472f8a83136e24c4768830714ca06a402f8a2316152e0e2108b7d8a4a159254bc66921961af45cb8bb31242125429085e0948f04dc0744a23911622242cd85a70ee21df4511887d0a4a2e0c8214a238b2612a44b9caa9164e43c45a640bb85ae0e7405d8975162618a472f8a7d1382310c1ba88df11c232ec14d867512e525d630c86691cbe1eee69488e0817702ec7fb8afc8a7717843dc895a81770e7405d8b13163a186433489371cbe2c5c5418a7d1262310c445888911ba2dac3b8877d1006417c58c40bb878a0f1c16b839d0c522df472f85a1150629f459d89b7135e310c33485151da20c1c46e85e112b606ac03384cf07da2e62032c53b00ca2b3459080bb06860d045b3903d156502ee29d80651642149c56682d703260e7405d8b670f762a0c4db830714ca2d5402f8b210b9212a23ddcb21159a149c05d8b67073a397c3dd89b9178a2c842e486130abe100c5b88e2116aa38dc5ae47bd8dde1ddc38f47bb8c260b5c360c30700be411205dcb2105ae0e7449b8b550d820e7449b8b551642397c30980bb073a2c8449b8b5505ae44aa032c065160518d631a892b14451b0654189b712620c1c445805f0b2612a205dcc6714ee449c44540658a7617640c9806501762aec29386c1067e3f9c7308ac88d830b5c1ce89c70d8223845488a8f136e32144d88ed11cbe0dd413181890c5a1b164a289891b5606ea360c9c705ae0e7433a86730d822a0c53e89b71382310c183837706ea237c01e8cb88d8319bc55e86730cea198c4e3839d1cbe22dc309862d0d6a1b044458ac90b6641e42af844d1cf91b0616b8a6d14d626d44d88c431da20dd446f8271211902ee16b839d15fa1b041a18341017623845488a8f136e283c4d8837706ea32142ec82d7073a397c7b888b70c5a099c58590410b261b144a2892b12c225dc52340bb8cde1ef405d8aae8d832bf429385d905ae0e744e389750057271c16b839d1cbe22dc309862d0d821eec4708a91151e2a544db89b114620c1c1bb805f0ac6164c5d9911d13f200ac0a187cd152d332e4d883768f771eec4e3c2d7073a271a61ac5a718b525d65418a7d136e2704621830706ee238401e867501ee25d44b0893f00e52a5e27c86c2948f010c03980f70616052c0d5857d0af20f9c49249c79ee22a0c53e89b713823faa4becf7119da3da249fc6730cea0b5c1ce87bb150629f44db89c118860c1c1bb837511be018465c47bb8ce619d416b839d1cbe22dc31686c117662e5c40f88df15222a3c4db89b1223a0dda360c2d7186910c616b839d14da29ac64289b51362310c72f8f7106ee23843168675223901960328ab8808f15f42ba80470135019629d819300ca10c457e834109af172482044798f3e3582218c1930a76429c032440f83620c2a05dc6630cde41dc596406580ca02ec2c983c5078e0b5c1ce840f136e3b4481b83070356017c8638f690b3a02f40308afd0a4e158c3098e5f150a2a1c5278a3108f208563608fd50429103e5418a911cbe1ad4218421595fe31f458440bb8bb2135c10a839d05ae26dc18380611ed23b440d58a65206e266444283c5078e103c5428a7d150e293c6218a3108f2237405d8d9b0f0f20744a640bb91ba0f141e3862d21961afc35e802f01763f544c989ab148e1e1a23cc3c5078e19cc46d8951172e24945d984790fb21bf43df440f873a0b5c4db830700c23da402f9037078a0f1c72f88b70c5a44746cd9123129a19cc2078379134a2a5c88d440f8c261edc4ad851d15fa3b7c57f4215936e0e7416b8307110a17643dd8a8714620854317811f0d7e198c337840f0f7b4104362c5b30b9a2a8a10ac7bb150e28c453e8c43136e40dc1e283c7042a19cc86584c90c5a404c3614215873a26dc76881ab14ca0b5c18390371332251c0178951172e258c4c089931356) (ReplayFast.packedGroup 6 0x614176877b21ee220c3768c76881f103c5288b0ca1bb26bc5154df98682367c81b8bb294a3012c6fc90dd15220b5c1b18b01153e17341ab889f14b629443d18b0715fe2c1428d86ef12b5437603290dd009537e6032804b121602dc86e8b090032201c547834105ae17246fc87710f2e1e8c8938b069bf32c245498a591522388c7608a8f06820b5c88c911d0f9237e45839125224f2c140da86ef1392144471e512588421cdc23891238dda307288ec84109de11d42018421224537e658086691ffa37e4582511996121dec3c08b07160a108438084750e6e11c425b90ed89b6143a86ec90b16021b0674e8b08881f2c34207852700960b5c032890b114a190436088df15223b044db8b0921ba447454f85cd0ac6157c02f84030b9a0d5c44f90ed22320c2c1cb88d50f921cbc891d0a1160944761b185c9016e190445285270ac6157c7b3901b20f6183a504cfbb0c1d1b06032804b12164312207c04b00ca28245488a93136e29643608b0d06820f1c29382d7121622943208a9f161243742e6856300be201c207911906160e5c1cd88d522371f2485f5119867e06d487fca331609103e16b8399081d1b06032804b14122a4c52c8a91136e2c341e3852705ae242c452864116121b0454f85cd06ae158c2af889f00be43b61838309072e06d446a872f16091b06293864121ba229481b82d71b3e201c85f87c911aa0e5c36050dd8f022c14863c5c916e1282686e8a09218d437605b90c70cc619bc5868aff0c8243462d98c051cfa322e05885b30a4e3b7c2af901b01120fbc30480251915431e586890b2199289651286068097019402588b1122941ae40b8ac492e718a44e28c871cbd012e581804b12e641ac5854275a022178413a85e2a127424c29e84f50d7942d62a7854b0c4e424a835ca91126241ac5658b1f0b424182835ca91126241ac55d85a120d942a629a907f85de220a835c34320c2168483f8b6a92e725cc58550678f121c043f58738a023186c8544df9836a37e20b9c6bf0d7a05140b984f520213aae02f8eaa92e741ac0258a91126225cc565834320c222242cd87710f061df45978b5320ce2d6a4b9c9731571349e27386ac92e7012c5488931186a0d0c83088890b26166c3b887830efa2bfc2928065160e25cc38084211a4d41ae0258a911262149c85a8acb16ca0d0c83550b580962c2c55c8a91126230d42938641114a0b5c1a19061213e22242c983970f061e142b1855f11aa2a7c0418421198e2d3a025c04b160542be37e89c8a15303bc2f1508d8bc612642f4404b96160194025891487c71c041f14ff5902e2d6a7ebc16300b9288640e8a209fab017c18481a9036a42d45a9404b80962ae2512c1630c1d083e7ea90a88097083c0258fd7144a237454f8ff50d4e1494878905f902e2c1a821c173128e26027fac3630a4e22943208ff50b26166c2af856315fe020c03c86991f76406676c860e9feb23841a183c5078e41845368a75126226d45188ff5223244044a3898102e61b0c24f86be944b0d0c47083c50b4e316c5118a6d14ea26d44e18a311b3e34245128b012086271c5d986170d7a12542f085e506d240640d58ed0a0871a9c2608cff0d5a059c6198b06944b23842d38c5b068629b44da8d9f146e288c1e388dd2086207432088a50a4e16c45b88a24a08b07e43b7504391c2237440e8aff0b4e271c32088a50a4e0d0c62d8a6d136a367c5358d1f129e28dc51180b7078e0b5c51284210ace017c80d83070612183c1cb8367035611dc46a8ff70f9215e443787c4a01b024c0604ff7812a248428e89c907d215d27ebc3430096083c29c82d71fee403435a8b010b36222c28d8a6d139226d44e18fd6a01b2c0447080b7078614e48068aff0a4a16c473e858b087210d405980b1001e0bb41b08037202f07cc19a500d8b4e316c53689c3136a0b5c28d8fd713913fde29388a50c82181c6bc8ff71a12238405b901b0ace12b41f885a718b60d0c53689b51b3e28dc51183c711ba108451284c10915289680b8a25169e06d48064a258686289458288d5072e24da80bc783202e2d3a80dc12d009e022280bc77d0f061dc45128b051ffa2c1a7fbc363153e172c7b34ff591c20f141e382d707360dec08f83068097083c0258b650cc619a459d866f165a0d8c7fb404b8cde198c1078ff5165e42bc3348b3d159614e43be804a9fef16c47b34ff5841e19a4580866306c63d9c33785b115fd3d9e29388a50c82157c2b18d790c0e3d76096804f021a39861f884ad0066122a1bdc2d706f532e64038b38944b1fac5828a21836a1e0c8064a098cde198c35aca9f20ee2bfa107c20f16050f8e3c68cd48607271c181849f17650a7e1e283c718a6405c2028951128e00144f18a250d0a144c2bd901b1391083e107829f157232e457e88e114120f8c59d429f8cd22c02107ca21041e2ae414f8afd16160f8e47083c5078e237440e8f5c853f0a7c57e437b87363d9a14fc62b161623841e283c70b42288c14f420f8c260b5c33186750ce619bc35a820f15962b2455d8abd114a14b430580eb21da2a641a28c5b00da29b44da89b1060e0e6484c89c711be0dec1bb8265053642645cb420f87c6083a181c8db138e21042538bb2841f19bc3318e610cde198c18186b50ce617645119099138e083a510ca211fea2ae457e88e1078a))))) (q (q (q (ReplayFast.packedGroup 6 0x457c8b5d161160941061a090409d5745ac486915f1d562bf416b8b05036a0c2403690409d570b5c57f8b051d563d9a8b5c679160145a631d88a50dca233c4699167826a459614483b8a2c7149c31b85628247048c0ba51618f0239e24abc9570d09294614f9113161a173c584915f14a22c128afc90d192d45766e28b56a2b7315c2a5429f853e2ae28acc6930d1e00da8abcda522ab33f46844959978a25628a9ca59108145461e2914f902a237a649c7f51925433e09986ea9ecf192c545c5250ac50a7e8898b0d214e0a7c58590a715162c224a5c63b219d03ce28a82d700ce03cc4a54e79836a39e210bc64b1ecd084e10b821305220b0a8a6c4f7229700844fe514988121f7c8505059951e34227fec6f11f371f2c38d4f6791a621e42b14db788421c043c690588ea7192c2108ffd0ad21fd43fb808300510c0e30e8546853f2c241818db70cc60f0c46d8b0b153e0d0c3c288890ba229b453989b5148a423c14f8aff20ea02ac440833d0b1e076c213843d0ea62c1a14fc88914d6347c5398a5914da198c35983630cf20a7c7b38b0086072c241a083031b6f36dc7cd8889161545162928b709b6f1e1458543038682198c16b88db16161e144448a6d14e629ac62989b514b22914621908f1b3e452457f914b15fa42040368397061206ac6db89c7060645126dbc67d09922c04420863b114a36da8a5c5b70c963a4c2928e7d160e2dc421389f5160945266cf866306c61a042cf867906062c046c88f6795fa170c7b34d3d8b8634f28a3c06d0a950a7e33c8681136a314c16b8ead0b2e0c0c884829ea28b43dc70e51438b86450631b852716e12e762db8b9ca27f1e14584513d8f22227a89dc62f074222e280bc2ed202d44e61cf87e58fca22da765ca0f14063b2c84d4dc999c21f746e48c0aa26f0e7c45b51358df607743a65133857e1f44421513193b22ecc0d98f1aa25f205c56e5113a2262b42896c78d1ff9447627a84a51081445e28a8546a22b03ac1bc511380562c3a870c42101393d0e02f8566813b14942d8855e807700ec04e4e878a4e19042b149c1929e270c2f4886f0f8d00ae0158b0292eb0f1c1e2894d13ee18c431990490fca0afc27b884685371754692411f873a3d0a032c5131d0d012e747839d009500ae0158ab880972a3c023cc851a2900ae023839d00960b5c032802b023e25d457e86291cbe29f44e08c4306ee238465d88df029e0b5c53e89c106ea0a6c1bb8a83136e251c5cb8977222a146487b80f70356438287fc7a30e7133b66768e5e823f0e7445882d7078e0f1448b8afd0c52397c5418a7d150e280c4db8c431462420454f90ff2196271c889811f0cc619a43379117160143fe1ab859312f942061a08d86a06f33b41834cb7938e42c44904a97916e18a43e68b1a8057011c458804b00ca245c01586630cd219bc54b4c8b8a4a149c7f24a9796022bfc29385b320ee39f46028a9f191602c41a086130c86397c0448a830aca26dc1f78a651822003c58281a90e0a1e745fe402b80562a7c2e6835712fb1ea444f402b868225f44ba88e1151e32145808527005525f616b834112fa0e741e383c5196e2c0430c8e5f150629f454389b7135e310c5188307182240dc532805f00c206ac5828a970b2616745c18afe996f0d0488e8cb711ba2a444db8a6521fd32de16b834112fa420465b512b8a3a15d2840c39d05ae1e448408b0714361fa441087e720914476293839d05ae2254449911d060e3044532805f03522c142b186130c86397c5fe8a7d0e0244a6621912799622c1a88ec9b319220f141e38c671512250a88dc2bf0fca210a87cc771113d322e6458c04a13b397c72386bca127186472f5083873a3452023c04715713a7e07280e7026605fa74ec51b1391103e307860b20f6157a023c04b00ca103c0238b0c9c8b170444f4a51836a42724ccc5130ae90fa63cb8cd484eb02b419b40479216011c58482d715fa2c0433485150c2a3a745488a8f12b6270c13a404794a2420c5848afd153e011c331866f222d011e54f8a9514622a4c52c8a911c46283c4db89991d822a3c16b80471c8a0cfc849833f0baa0fa474c889f09e62c1c3d18b0519c21bbc74f81dd1392144c28b90f721eb27842165093953e20345838e998baa3a62722c8071c893fae1cb83769c8b2a444db90371526296471189991d820b5c849420f815617047224047953e0b5c1e183c7078a0d5c10780471fd613cc5cb85d5113e1e8c3cb8b05160e338437781dd216b43dc4e44feb953e0fa62ea889f0ee21e8c3cb8849160a2c1c1018ce0808f2a7c409880d128e24b4583896913ce3fac57f85950a26011c4e483e9085d083e1e283c705ae40dc756820f1026424e54f83570baa227c3b887a30f2e2c1458381b50dde42ac4fa83090e3e0f7487a420f972e251c84c8981041d420e5848d090cc619bc88b8a9e94a3229416b8341161229445488a93152a280c4db8a59146240dc6cf8afd00da168c18481a9035606d485a90f9160a100c84186630cea19cc3378b97102a1e8c88e873f0ef6446a841c06d068226dc50185a3061242d420181b5160a06a4849895b0dda420c39d512585da003a528c2d714a23a3a88ecaff160e44662968c778b7a2e72528cafd1a12198c339866f11b6271c57f852d0b7a162c2c480b1084e10d421e800f160e) (ReplayFast.packedGroup 6 0x174455841e583ca2c2a29dc79310c50b0e2118e7283cb0d0c16b83970b26418453689b5060e079403685d1153d07961cb8343126e2c14161839706860b5c2c9906114da26d418281a9121e1fac0f288ce86d319f446e42c38c962bf20f2c7eb10ee14ea0bacb0d161605d42c98a2318c60d0c16b906114da29ac62181e50c2618ec8718b010a2a40ec7f641e5907a0f1451181e5121e1a1446b4175921e0d8c57e85c71aee192c84b8a9f10f2235c3e487eb06860b5c2c9906114da26d45358c431a3e0b0c49b8305162e2cd42f281ab0b5e23740ba8b2685870d0c2c9906114da26d451b82d706d20b0c2f281b50f061c8c57e830908063d0a2f2cb17166a16bc2a0c679164d0b0e1a1859320c229b44da8d9f14d6310c68f89c3146e288c1e388dd14422c5c59a85af128e2c9a05fc20b222602fc58582c3161a0d0c1cb8937160a0b5c1a1839706c61fac2f2863b027a2c041dc8515050a42cc583877d1112150453645e58fd6243c16b8343072e082446788a50bca2c02161c343058624dc5868b05121e0b5c1a182090fd6235c468894b0bcb145454f854114da418444485970efa2bfc583843d1af915064da89c9060a1bdc0d490b3160d0b0e586883d078a0e6416181e586860b5c0da8783111229b45398a6b146e26d4499830900ce150449189c9131e26a437a86ef03c90b0e1618b05121e0d0c3f588d110f2179453690611112165c2d2877d108d179648787eb11ae184c1b483990736270c4a585150cfa17942f3494b8c762c02161c3430586418444485970b4a1df4582890f0fd6234443c884795fe2a7c8788b068587243c1b48399073629b453589c31886237416186130c762c0435ac5150bc50b0e46988d7114a1fac59a8515103a423482440bf817e2c2a106c04d011102fe1059113017e2bf43318343041a24dc35a8b53108e22243be82c316b619e4462ce93165d211e1a182d714da26d4183805f22c62cf433c8b83165d1ad6487864b0a1a1b82106c3970cc62c34487864b041a1b9467788d6842329b444440bf8416444c05f8afd068624dc10582d72226084435a8b0c8b5b02dc2d646b5921e192c35a8879118a427c2b18a9100be04e446e83071006319c53b88890ee2219443182810a1600a235ac8cf0d0b1fac5824211868624dc1088b0d0c961a12108c343126e0b5c05b884720c222242cf87710efa084440188dd152226dc35a4847816e0d0c49b82d714da26d435ac30700be08345a985ad8032085e2868c30841b243c10b41758b3e146c2bc85751fee134c4e340bf86860e5c1cd839906d20d9c05f893120c222243b8877d0f062bf410685ad0422167c0ba864b0c9a2d6c5a987fb225905d60ba8685921e234c46b88790fd6331c2b18083155116b640188dd151e27042d685e588f641222d6c47d138108461088b5b16a60f8c5974211921e192c46988d710ee1fac5a68cd5164d083610682c3121e234c46b88a50d0902fe54888dd143e0da41cc839b072e0d0c1e283c70d6602fc57e821120c222243c18847103a4124496908d1432146c2d54211817e2a4446e8a1f06d20e641cd834305ae29b44da8211103a271c824895f211a148c290807320262482108ca6d136a28dc1cb8afd152223741cc839b06860f1c16b820d144216b435a8fd4817f2a4446e8a4d143e0d9c1b4839907360e5c1a180bf20c222242cf8783042220742f242118422211e1068846817f2a445268a1f06ce0da41cc839b017e252c2f2d049211a21bc23d87c5094e17924a5ca912201251e2cf851b0aea17a42f184d30932412205fc397017e08444a3805f0b59251e108820d14da26d41cb834305ae0c240da884785861ad648788d721461a163f58b3485872cf48a08b5284232c7c5898b11121e1a1c4a541e583ca0b0c108417596b636dc5a940bf87360e5c1a183c5078e0b5c359859f2202271c4a3898102ea02fc02f8afd0b5b08348b18563167a16a643c829f921e234a05fca7512de29ac68f8a6d136a0c2405f81ab1fed083632586371679082e0258ab8841316940368c5b040f2f5c183418b8b2e426a08fc77f1585027e0c581ba80970a7c889916d1612027c02540c3941e15ea04fc5cf013d030603680c0813f047c584809f21062a0c53e8c43150a296406188850d661f34501834111b60f141e3820d099225d44a689f7142a081c33c851509ee12742d68546840f0f1c1e2892d1452254416b88db12ea280c342851312b6211c24e854d21621bfc03389248187236c1ce82d721062a0c5428a7d136e29646218c11060e06ac03380c30f9a0822061c4c9196d027e584811f013e0d0419f88db0cc60e7416b8afd21f2420c54189b70d6a19e4580916300be0c2c10287cd1e45027e08f88db078a0f1c5848663110a0e7416b86b315fa420c54189b718220c1c02f9163160219f433c89c7129a251c4bd8a1512d21ad46fc8f690fc605d4103896d00c2027c2d480c2840f082c1038f22823f047c58451718df2256a8b6d16d053d211e1e283c717490836420820d108d45be3ee8840a2db2c24585839d068629a4023c04714d945a6297800e9513188c3129048934b2694544515f9262222214fc29f15713aae49a895c94a3243432585690dd6117c44c49b98a262aea14fc29f2226294458685cf16122434331836322d2410475589b9178a)) (q (ReplayFast.packedGroup 6 0x159c39a8322a4973b044db8c630e3d492628685c30dc1491e3ca81ef0ed127361ce83a3079227346cd52438ed2490c3b35245886e003a921c437204d49065c28bd91b491b4629386d11af148fe02b8faea47b13d4313921aa477220419a833902ca02d2858c475216211c2046c053011948e609c8088a46f23e47d7833ca46b0c840298ef0a2570f748955233827a04c41c8516da2da37c27aacc85139222d47b883e10c5a18a47aa5153a2a629ca918c67911b948be2e58088a45b4664443522b85020b3a914c12f0219489e3259225921e233a911c87b063d488633c8ea2a43f04c40874969898e25a23dcc7b906e2297290ec31f06460d6c0e9521b8cde1af26ecc9031bb12e0e20484071705486614e91b6a42f15ec2688578a42b06cc0d68baaa42706bc16c8308a423173c710520f9a6e152a906c0b3066d482e3488e9299db33b46085209920223da903c783111d48160af80b4a40719e468452018f2a33728ffc093067947f604b867b213547ee31288b8a3f319fc47051f781660cf2034c3a500d20c328fac68119fd47c628d91f0a3e7109c277846ea3e319e42bc51ef8ba211b28f6c3cf1b9947ae33c88e0a3d3228c48088f8a3cf32146d551e58a3619942bc51e38c5237fa0a4c4270b9e11c20a3c147029223828f0c4e50915477e15382cea3bb23f442988f8a3b702ac2dd8cc8a3b305f437451d7856207ea79fc6ed10ee1d341c68f3f1481475615981faa3a7054c4e751d18f4e1cfa8e7c18f030e0c128e6c3af0645472e8008a6ca393187c45c51c78a2a187c2a451c5922233428e1c3d10719254e0338952a3830e5c1c74b7d8b6a2df28dfc7950ed146f6268874aa243095c1c941b1836244828ddc8a711a946e63cc889ea36f24844b64d91855e0e52503c06d0b32281c6c851b5900e2fe28d9c4c909ed46c63f390a118cf128c45a47e587461f924aec88b10eb382c2bd471992ba21d44e4893518ce29b42a583090e3222328d7c6411397149c2b343a9875224ac4e551ad8b2e222a8d5c631116946a63e98f7aa34f133c8d2c3df0901467628a919ca34721e447a48a18ce2228272bc6290efe395c44343a79256272c1d351a18c52392a8cfc5cb01c125663c08958a33b01b44c05173806245ca8cdc8892333297453551978f3633727b5c3c71ed546561a28208a327165c6f8519192063a128c7c129024a37c28c6c8130ce623728c5c68b11f135266a48a82a3130e747bd4d939b26222a388cc850e2222d22a2c54506111c4662989c90e22151a8c3c783036a37b66f68888a30b1a545ed51838de61bd448e518186be22728bfc7a922f545f637388910dc529c65388306a2f7173c44c51798c622eaa8bbc0e901ca05640bf50ed88e243b423a517590fe0c9c44b876aa2e700cc41b516da21206dc0d7806f22d310242038baaa28f297453e46d189c6183a0c1c18302fa1b440ad88f8a28305740bf5131868e222a545c5af151539de0db8e76a2170d74880c085063d43e60128023100142c61fc84db088d428e214842b1731427e1da83b70051303646888cf076a0edc606509791a2233c39c813d1a6941861d883b31e0600a425d88cea0773c4c32088d3119e0ec41d99013897600a27fbc5151fdb18546c74fd58a2616648a34f698a2616640368a070a953d0e28684729e470fbc2234ebb884e11c2748c131072539e62cc8d909bf309f41c94dc9836a2b326dbc38f04f60e526cfc841187a2222677c297031a0932662ce1907260ab47ba4cb7839a1ce22f2c6ed10fa179438d49598de2256473c4c9d89ee44c44fc4c6390e20c12528c64b119e234c1448a51005212dc62bc6e10dd605740be4a51826a04e45284c3186a2305c19a804d17af0f3405a4baf91560f3c1c64ba9892e102a5c1c1af17512c4e1eb80b4947f076c7484a2987461fa445b4a218dea286616c89c893831f743778773101a286446e89c10e96346475d8a411c46128c51b8c8514ae302c45b8841025209bc01084c90d6e27f427b49c1901a286446f89c111ba1dcc37787dd1442295c52a8ec1190a302c38d88b5116e128c094826f1429288e1a883349443203450c88dd09a2237c4e081530ee61bbc3ee8841129a24b44fb89e714421c6c5e28a85116a127c35b84f6944313441ee849d085a19bc27b4a19901a1dcc37787dd15222a3c5498ec11c46321452c8c0b0e3633846e488b5116e210c13784a3052204a45d84a15976625b24e0c80d0ee61f7414e829319c228fc4214981873a187c1838c570a9125ee3518975905e23f24b6c4d112d3054c5cb406180c20b6c18349478ac6159409e8c9c926f1e9c499c01708e1248e37b8bae8b5b1e0c4444431883a027210bc67d19fd02fe10b85ad16160d0c05f83c3153e10c430f8e5f150624c4444888b0efa165c5838aff015643c478b88478a6245a2218c3431602442c444888b0efa165c583843115fd16b610b80bf073a0b5c1a082091615085e88985ad042d1a161a189368b5b170c57e4217817e0e741e1820b2226429c5858afd126e2c142d68a9f0f3e085c21086850c26193472f87fb15061cfc4db81a918211a162108b710ad2220406d80c9066d16b61ce8937160a16b457e40bf8416444c0f280be8bcb100c2af41e58b9e05d64888cc4817f082c16b9113017e05d41cb81e516ca0d0c2e18b1f0412) (ReplayFast.packedGroup 6 0x1cec69984bd276b0a1c0144fd790fe21f40b38fd6891313841fb8488a7671e643b453b18f3630929d7c0b106794eb60e08fcaa757002c05a4f35906223f2752c7750b423a9430a8515101a3cd29afc15f26bd4ea6099817ca74f1f3456f53a382d24e8a9d2c7890ed14e8e0b08c78a743040c1c9539f887216229cec5930b4e16942cf8ad915a62b5434784391cf9348e2898d22a73713cc420539984963ffa9cbc3d726e94e567258adea72733bc4ce8d9aa723005c2eb538f8d2a4e3641588f4a717005c2365389858e21a25c8c6f11721486e057800ea29718a433785950a262a445478a951406283c6428a311bfe37c42ba88b51172486c204812508561fa48a5423184620062050c0a1001d4e1e2138ea6a70b041c78b800ea707012407a53818a26145456a869b15ad4dfe12187c0a6fb16e42c4537b93922a3c4735379850a0e329bbc1f90ed14dd61ea8036a6e7165433286bca6e30ac49b7c3d7006d4db65838b0316122c1457e8aff0dde18a43ee936b8a264da68a388b4a6cf2bc40da8ab6a6cb1844303813102194d8e0118660a6c301b4538535f80aa04329aec8f9267a23d29adc83711f94d563779354a6b31bbc764535795be201456e53558e961ddc3b98ac6842b085458a861f16654d4e257848aa6a309541c6534fa69a18443038131096a19829a6c4d90956143a9a5c3bd0c22181c09884b90cc14d26054858aa21f443c721534783da0cd2698c17f030204cc698534582720f029a1c355072a06740fd5341856a20da99fc47108e612cc212533d82ca2fc299dc2b3006d49c6059858aa03b085445a4e7790de407205fc2f5017d012e0fe804a930314544c0420b91b2082a015c2f5005532a63eb8e76906b0bbc6544833825a00a232dc833006a20d232bc657004a196a7f8c51b1fe127361d289cc817f07f405f42098b4a0822025c8d90095260616b89809d971664765420b85ea082a015c8d90055467616b919c98630bac61851878686461a8fec6f124e145262cc91fc85871fb4161501f8f02452250ec7771439402e1f2900a87db0fb480f4dd38dee374a7edc87d1fb524fe3bb893ea48f20a49234fc98e123f22773c8ab1dcd49ce45392729ecf16bc7b34ba987be2ea25d7c2eb175d40b6381902ca673100c235533788e2136c23a533589ce1e5c3b34d579aae00da902c05524094cce03c805ca66329ac6218dd0a65f017c18f532d8c523bd2995c3511a494ca641283e29e57229479553278012071c778532580be153a991c2f111054c862928882a63f0bac1e78334a63b1234200531b85c602ac1a78338a6330024044531785c63bc4683800924dd4c561a8831c9b2716843148d9294e30e74538531386ae0a6a988c085261f0d64190530d950624c461a530b873a22da984c8ab11054c1e5358c43196529fe53f888899eb1e343b4435f86be33d2982cbc5150a362a697c5d51a5d4c0e2cd91e4a603065c0e952ff875e235260ecc1d08d94bf62e58562a5f7352445b4c3b8a5a30ea7b0cc53146e3d8297cc1e906694bde1a8889aa5eb169c6e352f38f523bda635c35518d54bc61ad8c6aa5df00240ca8ef09ec33d842a352ed8dea061c38e4bc19782078a975c9c914194a763bf86f1253926f641289bca5d327441e452e79046237c14e92d4a5cb13cc4098d9ea5c728dc38d52e18016022296fce2511c94b7672788dea5b7225419b430d936a0c3296cc6f11aa94b5e1a88c50a5ab1bbc3a652d386ae02d2968c2e314454b3e4538e6ea59b14b473750fb8b2a43ea965c7d30de236ac38e92c9872e06a418e52c7832a074a962c7e11b354b0e54988dea583283c84d4bd18f922f4295fc6250c462eca95ec8e1257705442bc52b98a263a0a95bc63311714ad61ab889ea5671c4420652b18126266a957c19d07294ab62e7889ea5570f3c19b510d812e1a0c2bc44d589aa4432656cd1f188632b2954c535021622b430552a7838e0c8a952c4030e6d4a8e5488a8f140632142a38d41916a100c6a05289a51229b2950c4c709aa21025c3c78f170d4a7e1f98882a53b1f2c6aa4d07864201347784209868a08240368d06a5370fec223529985be272294bc90311a5089619e8225066d4a564028d198f963462949c88717b21c7a948c10b07254a3e3e9871c92c325840384a6f94de371a8a5d14b09f128e63ee8a38a51b068419a528b8c523b163e68ec4a5133214943c61f11694a162ea85c901214a0e1fa8424924f042c30742e1924e0b82940c7c910cd49fe0428562a4fb184c6c5527b88e63c8c23a5279805e49de4c981e2a4eb1eac1aa889aa4e70ebc172838ca4e31f2c3df526f8672475c19b514f86420c7409c914ea4db0b9418e926b87560eb4014526985ce1c14190831d0e721cec09c84bb229f0a2401444d38cde23742ba84d3085d0a4e149914ea4cf1e646275265916a22e43f183a11b35498e1ad835d0031498600c846ea4bb149492e525f8e0a1cf292ec5b30abd496e25e813d0051412e290904aa4b30b948805257887a30cc8818fa9014a4956384800ea4a7181c30488ad02ae04ac0864f358cd238d42d08a6d14d629d47528e831386310c51884090d6a238486586bd029a0a8479a5251a49e229c3288f01198e3fbe1d888d0823b17a42f0814d023a3fba927c8a711a6233c1d98cc6a49b234c46b887910f6))) (q (q (ReplayFast.packedGroup 6 0x11cc3e58ea0a033149c3689018a14b19042939105119e324c09781390da24294307552f882211bc2558400aa5b1e8465b552b8a3619942cd8574aa53170ca84552785be2972a92d4891105548e43f8320aa4314c40578590aa3f50942da927eaa3b16d4a8c80850ac612e4781909f03920c92a8dc8fb11fa228c48d5519810a2df281cc7010f1e1da2077c0ef2071529621e94a4aa2f2a0c9e95515877a11baa89cfe11d25495e3c99256a8ab228ca2a55118f261db2a2ac90128a950ee380943aaa1f028c1b0550d8f9a2cbaa85c3d70d2e23f2a84c7010f1a4edaa83c16305d60e547bc827b04ad536635286a32a0a07e4a83887f05da5362a83c1f9067a536c2c38fc8aa0b0bbc01b81f9275d26961ce930b134a0ddaa81c0ab0b763ce42c78f7311ea0f5c5f8550192e203d2a7fc39529fb0aac19e5209914620b490454fb8826157a9cfc5b1273d53e60f6833ca9ef06bc48e54f58aca34cc04454f383da0ceaa78c567019a157aa77c6cf29dd31b63cd8c6ca9df1b2c2af54ed8f36503aa75c695232153a63cd8238a9cf228c44154dda99e1a94a6e54e585da07a48fb540f905e503aa71c3d729c3029c19d51bf904a46fa4c0c06d15ce260458654df8166525aa6ed4cf0d4600daa6dd1f7275e525c9fa94d9a9ae003a8fbc3d723ed2e1e3808b869c7b38f453654d788861dbaa6acc3301624fd2a69ce930b6213747d554d1854e21a2a67c0b10a6216425dbc243176d53369fa876ea997209ca64c829006d531e435886305060b324c4c9891289524635280b307ae00c478b876529221644298800ea98b0e5c61c537fa6fe0e32a61c2e3069a3c627ccc1f70e1200dc4178f98a98304d40be54bf872e0c7aa5ec2e3069a51f2a5dc1f9199b33342c854b98f0a2b12797c8a91e5d439630990e4a96f04ec0455483905a520aa5ac01908e552ce01b83d501624cec0f988fd001e21e479854b1847e08f413f82cea95f0b8c1a69346a95b3bc4a55c08b0046074aa54cc851e89529e3b481f91aad52963cd876ca94707e41ea8f3510ee1da2a50c1f907aa3cd443b876ea93f171c9e08562a93b071c190549b83f252661ea8334a92f20bc4188036a92b14042765493839e453c39e54919fc214bc2c8548f8872163aa46c3cf115623f2a45c2c910cd522617482e7001d521e2898e128f0f207c3c348758b2e144c43a9402a90b3b9c47b9483905600daa3fc8cd28fd5206040831ea8ff0c7c0408cc6a8fb07c419c547b8b4a316aa3cc035005251e416887f9051551e64308859051551de29994758a6a003aa39c35706aa0062a38c5b31cf94a5e32588a3252d51be45189031ee551b63d785c906aa227aa35c34d05c6453aa33d23b03d2003aa2acd7728aa519aa34c5c925e5519e46888cf0ca6427aa32c8a71105518e0d3831d28c309ec12c545f87aa07e479a887b066951760bc83d7014e05aaa2dc1c10e753a6e40b8e9b1b8951660df831ca8af234c46794558fe2427aa29c7dd11694afe0e3873c99772a44547894f12b62a261b587c086d329b45358c851886454465d8a8910260da2544c3c722722a244a69264997729ac621915114da321489c88e1197619fc4a68b97257e4992a28c7b50bc1513e00c846ca89b059c0b48f16a89722040e183b50645500637b9400a89321e4a1fc83111ed3f36a1f83b5076e3f32a1fc88110f20c8ca1f855519262352a23c85f0dc951161c98161021d510e1e58036a883198c27388dd0ede205c594543f9102021c191543d91fa1e3441b543b8f1a355aa1cc87910fa1cf42118553286f2354a1ac3b3076200a2a19c8d3119e0ecc649543188f62ed27e6c87d0052324c7e6542f920250b46bb83b11e0550b6480924ea8570f3c98f88fd067a0d4c7d75251921e4942a14c6f11b561f4c5f9542790f221f441788fd09ce1dba4bac8790d2a25d2a12c52515fd508e087802902c20ec4a10c2530719507e47b88f9055e13ac01b541d80f24bf2a0dd41b15861df45a6541b8eea1e0c562541996a61e0c565541784e60e9a90fc393071a058490f54158a2646648d654138eea06dc6058273060950463c98827281f10ec3b6540d904a26f43b3843b19a5502e37787750e35386e1a98e1aa813190c31f8028a80f2204294852b064206fc0075405810a04d409b91011102158aa01c597110d50068cc8b88a7ff21ec19a80d106794ff61a793dd810a4f72947c6f1251d4fee29282eb115631c434885af016202cc47e858909d200dc9e182af27f30e54097810ea7ef0d4c82853f58e124fce383800ea7e31c0c382800ea7df427c46893ed850e0c8a9f5c69f27d31a8401b53e791ee4cec19e53e59e061ffa65bc1cd196e1cec9f1c4bb229d4f864888c7ca7bf47ac2cf8c36a7bb440419093db850a4f6609e83bea7af0a241438324a7ab38d453a8a3114d6310c5368c850cde144c2cd86291b9e3dc435f8e1d219623840a382a120854f4e3148d8aa7a31e5c237846b0baa00629e7c53300522ef42428606a67b0ce43b5933d0ed14f362c993cb96f62c1a78fcf1f10814f2627293c78a5a184461d8607278b04c49af53c391560f441c682af11f93de60b48f78a78319243268028a77f0bbc0048c1706a2013452f53bd91ca389496a52df901a4b7c6704ded8efe37b29ddc13b063d4ee63f58f1d212d4ede2108b710e6e) (ReplayFast.packedGroup 6 0x3f9c447558196ce2da4590958116954b0e4438b58995f088c4568035001a100c3b88425077a009c25987930f5a567c43e852d2b4e4b0c34484eb195e076497f959a995f13ac01a959d16d6198c81982f107860df40d381db2b364bfcaa58caf110e554e74d8b58aa97568c57252c3801a22b411183bd2b4e1dc42018425004a009c25987930f5a567c296887d2066118c1e195530c1a552c1c4837f1006214c3708b6b258606a4ad295a991be2a4476089310e3e221c5a852c3a0660bc400483c31b82069c0ed9587258629143a69597ab2e2d6aac3d58716d1569e34f882b2a95567e456860f0c0e0dfc344869f09d6567aad2cb6725262d52ad0cb59158a56845a655a396ce2b345aa95a1836a4a4aacfc0352b3b2354acdc2cd2b332454434559796862d6458c8add27aa2ca2ac3cb67159a2d547e0918715c9370618e8323069e022a111c8ad05e2088c6e085270da20dfc08183890f5e1074ac38028ab2b0d6ca2c558986b60c72ac3d5892b0d564e5b48b2f0cde2d22abad575164d56465a1866f1651563e5b18b2b0cde2d12ac3c03505a20a2a6e0c2230f46370296fcb631d362d5a6e0c223079e0bc4456800d0786100c3b88425077a009401384b308c611343cb87af2a92198c34c86892b0e21f48198dc12b1a4bfc46a81d906fa069c0ed8b0f2b1e4b7c74d8b4ca5bf4b7c583558f96ae2d3c40b93bcab1b2d845b48b2f16a62d243e5871b2b1733f46e84dc18cc63702819c6f12065561e344869905e222b4307837f2b0e56260cd8882ab0f198c178800926461bb446a95870116555c1918dc115c62d845978b53163e2ac43e5851300da247aac3c9171c05557e5a58b210b2a2cc26e0c3c31b8155465b48e9b16b53706aa88dc1151e557cab9cd092acf56245984dc1aace2c6a111c2230842088c38283cf05e222b41e184030ee2370434c86892aee1e34998851111054a2e9458b5e9b83088c38283cf0786100c3b89553259a118c226845f0f1a5524ab985111b824cc65b5958716c22da45b28b2f16924cc4443558796d65554ac3928b110e29b45358c531886562446f8cdb17c956265a5932d16414a2e58e928b168d561e58d8b5f168a56063148e82aae70bc4ab1c8ad1105552632d84eca59b1c1415cc8ad2599088e1e788ad2ac61b4415c860109b2118c1118dc1aa921b82111c3cf2ac6149c45686d107120dfc15c84e10c02120c081802908c6162427288d505e20f0c20187711b821ec40de828b04462c2c0d38b0d1f6655ccac08fb314da1c8c51b8fb90bca55d4aac557396c62cac5a2866f2ae537063848dc1032a1dbaac2cb2d0cde2d1aac1cac7169e2d7c56f86f1230d0ae645695630da20dfc46a81030712149c1e784030c0e198c34c8689083a00a4ab283c305e2198c3b88fb32ae60ae458587232b03221c0c98b6d13822c1a391ca6d14d628dc6218d091f710ae67d9866307861dc415c8dc10352064c4708a911d821c8cab5cb6d16a1064e5a5819316cd37063848dc085730ae40d4956b1f721c8c5a8957f9a96238215cc28b057255ac7dc88e12afb2a4c52c8807108555ee3848882aae72d8c5a786f111c233f438d556b946a2f146218a73110e3a3c5b35563879e22b40068403084a0ef4012802708ce1134ab1887d0a5a55ac33185fd0d1213acab995779232233aab9d56516d65584178803507861dc47d98de90f62559c0f495730726065cabb936d90e24db2ab9c3c106fa0bc40df9572aad7100c1e783bd001a1094013846308ce558c296851110fa12cc17888ad0ee2554c306954b07120dfc401865b0f361d6c0d381a903b255acab7c9130dc155ae5b5956b16c22d94ab6d29d16a555ae5b583c32aaa55acab78a352ada310c5908dcf162955be7d9956f1f721c8cabac66f168155b651e89352ad9558e45686070c1e1a64344838906fe558caba891911ad55d633195650f62198cab08b6b07861dc4ab3957b03522c1c58286f1252655d2abdc3c30cc65584ab38b6b006a07a47d982f1034e1bb4abb55798c522d02abbc2cf046e0cfc582871b178a29cc583888f2aeb27045b3557383d2069aab8c31d06460d64045556796c62d5c5a78b2b168a452c470556396d6198c17883c30ee21e6cab381a903b24bfcab595632adf2dacab595611f66557cab6886f0a262cb46aa8b26aadb152c2a3805f0c520c7c19f955caad72d3c5af95698de24a4aab3c70905e23702ab2cb612ac72da45b2915716a5558658b8b211636455c58e555f93fe28146218bc511c23ee2aaecb4124822d1aaadcb5f1b262d12aaccb2d164e36945955557aaae5564550859d162955662ca8599154d555e5928b110b462a8aaaacb2516224a2c5955553915a554c2419436aaa722b4306837f11a91d763ae81a6aaa33ecc642954f916a2bf4aa6c6291605552e3038527084a12cc22684ecaa93120c178800d115a551c305838906fe040c46a89130f461ebc441819b28f1551e4568527084a1e8ca1b8912aa8b127c31a55438c6e170c28691632a834ea437153a1a4d64e82a9fc16502be0e52a9ec77525aa30fc444553b8f3e33c2a9cc5a10b2e2d2c3438b30979714d45e555378f9a201437b87790e961f044a78a40aa6b077c40d874caa670d1c4e28a6d190a4f4c5aa510f8dee443aa98c3b50fe623428e6c2e523993a865aa84250966)) (q (ReplayFast.packedGroup 6 0x119c23186070cc6117c22683c308061dc448995652c1e1abc375812b02fa04349af804f01ca0d4c3d8876f0dda5822b07c463077a183c226858d00aa0cc400795eb87ea220a945cb6b163a2d94596851325151b56018846708c60a9c15a845f080621a43c987ad0f521dc41e188ef19fa198cad68b0f122a57ac17188e10d0e1b540d48a911262222419f960f01ce297c0278ef0ac1f015405a95d701d15816b02960f115221dc22682b1056a1dbc81988a510f621e422f83bd0786100c3b884630f5e58943319035a06a5824b14cb531f362d82b13cfb3116d58963b886090b12589437086e31126494c02a8338ac4b40cc48b958d199e5762b05c031006a582c2c186aeac4722a4587560f8f525816226845f0806583c2319604ac4327045af560590ee0ac415a876f20662294454887907861dc4b108663206a5824b029616ac4333f448985890dc2569c5b5961f9a9657cab07c877089a0ac415a876f0786583cb0d561d963e38d45a4561b8ee2100c45488a50f5a56b2b0ccb1f28062cbab0bcfb916d156b667e90331fce561cad68888ac2b567cb09cfb71619583e43b844d05620ad43b788a511520a9c01883bd04460f0c2019613004a009c2598a0910d22454b0a960f0c11585643d810d26be013c62e81d30645584e43b844d0ede22944548879077a100c212800b08c6117c43489152c1e584692986e2ac1f1dc445488a519fa2c3c331903511c21a1c5488a8f12623214444833f160a2bfcb069403163d583643d92ca9413009401383be8447282411195dd288558267d98b0f11c22a4476096018e362c12af6cec11f6d55e64498fa29413088c50495dd006e1084abc55dd82d20584b005579aaf20ab415880311412088c00484030ee23b64b0484632bba581c0d48b0f0cc640cc1e188e115223b04af6560b865a245c44e56078a4e0024b0395e390ee578aaeec5272bba1822b04c2b5089a3f22b03c5632bae4062afbcfb32bee2d4ab02cb6516a6455c5b05603916e2bc41ce8adaaaf3088c9cb4a0984462824abc87050e6657fc01b810902d2580676c8608abff0bc415895fd84aa069aafdc3d12bf30f4c01b55799412088c1de957902d2510aafbc7cb16c157be19f831cabd3500c58555798c120424a214cdf99fa40ccaf4871f252628d46218c0f161e238457f8cdf0ae2374c58c4a09801a0024abc887710fa1c9c21283bd004a28243035579844657bc3998ed92af157ce47088df2b1e2034ac85579aaf257cc0b4803719a60ab417681a6abeb012c57055f38c1203f401b8cd3055a069c440887b0c0d57be111844d001a100c21283bd2bca0094abc81a900121dc401b810d056a182433193971f9240cc1e195eeabe3198c38f9293146a310c4709539aa722c8267eccfd16cd57be81a95ed8e3e2c12af5d0330cc61dc43d88869122a1a1caf4871f206b28d46219034abd32c5c5938b5519bf337c2cb8cfcabcf28d45e28c4314e623844448b66aaf355e4af2c16902c2182630488790c1955e601b8cd32af20ab4af1c87b034d55e6004803719a60434156860f1102069a111c2232af2578601995df806a0f62aeed5d70ac556ce0158af9156e56cc57855dbabaa57668898afb15e22bcc4e08af4abaf04b408655d5a2262be2abcd5790a4e088c019800911521b44086812d2ba7118c2b155d196a636945b055c785ae343aad2c76f033e220aabcc223006a00cc20187712af21c1439995a50906138427284d909c643fc23184670f1a1e9c3cf83d9115256ecae386e31bb20bb4441851128c25734ae7cafd1612573c57f8b0b280629b46428ae721062b42ae7cb6515f22b8c5ad8fe705ae5002ae6c31d06460d3c9d4546185da518409a81a702fa0ccc19580e500be2bf4585920f0b2e2bfa907d20f110d571e4548b6b2b86235484f82ed28c2069c0ed95c6ab9703940738133011d571e58495c72b93567458555c794e62914ae2c923160d570e4548ed4ab832c6c2898b2aab7f1bdc58c55bd96362b7c64d8aacab7714b42c455b99d362c62ad2c223006600d4ad283d8ab6f4cc488995b595d6144c57455b188c611342c455a5aaf21ccc3828223006a00cc00484030ee222a434f8caf0c0e043428888810a5a008c096812f0256235487f832308c6113422f878d0f4e1e7c37184ed100609640d381db161a2dac945959d14e629146718b06aaf3088c01a8033001a002421283bd004a043465783d8a8f355e458b4caf91521a7c3064223915a0bc4657852717ba088c3d482230f5a22b465786d106fe51e411183cf0d321a2426e84eb0a4e5692ad4cb511f6e2d92ad2c8d5006a100c3b8959b004e118c3c995a8a8f3088c65788ad0da20dfc46a83cf02060e2429383c308061dc4303848309ca136401484630f261eb4ad886e128f206a40e190332b0e33f47f390332b4956ce3e99186ab6300a4201939f2b5323541e18563122a21a413f95a7206633f4ad48fe72b5e29ec5b6888914da28dc38f81b5157156be67e959d2b5b29b45358a37188656ac60f8b5aab57237c7db959eab5302149368a81067e56a44474cfd96a22d645b28c1f19fa3edaad4ca6b1886307cac888e0ab4f2d9c5b48193110e2f647dc55a5911229b45358a3718861c7cad1d59f11bd337e81995a92b3e4a4c66f559f902e2d32657c2230f52088c3cf8caeab3b) (q (ReplayFast.packedGroup 6 0x1a1c3b795a32b323eca66fc40304460ef4226845f1ace118cb3c86130ee2337c67e87a90f2e5a0267ec533001659cc30885892cf2184c3b8967d07861dc467e95f7116a2a0c53e8ec11886585caac88e111be19bc40184ed006e056c48986e92b1e4a2c6d28b4099fb1dc43c987ad19fa3f0641d803307b133f600684ed006e05941e18cfd2b463f0443d83c324de0cfc4448a6b1886237c3e9959e99bf088c6b384b9089a0ef420192832cf2184c3b882b505621dbc66f87a92d032c34b3fd5f70786568e81995a299bf088c6b3853308c611342c484030c261dc466f967d963e2cbc5b2967b8a2656ae2cb8e8299bf0ef41118d6709724a0c15a844d05621dbc81984032cf2184c1e1877119be57dcad1c8b5150629f47608c432c2e1c6cad14cdf877a088c6b38533001659cc30884b925060ad422682b10ede0a9c15684630b12100c22f967907861dc443486132c46337c48a81a90c7a00a41458e0d150629f47608c432b5559e600596730a6622a430896778d3e4e5ab3aca37190a22d4b145673826205840865671a4d60c8ab10c161001e14d430555d38a4e574c30555dd96ca58845ac4e2591aa1b561d883b3083e00a2301ce25183d088e11186d52bba180a622cc45280558c64568bcb2caa181aaeed6312bba0f2c20a800f2cdf00dc2718927915a14d44935631915a2f2cb2a9630acdb2bdc5b28b5f21062b8271fc2e91c7d2a5e54b88b89b1b29b45358c851886238457d8d8d16d159ae18e832510f6575c30755f595ee2d9cafa8ac8934b2bdc5af8ae105ae1f344d24c3f987e248ab34caf916d22b2c0258ae2a0ff29b45358c851886237c57d8d8d96c6420c5724603abba1b5439382231b1a0f6401a94771db2180c45288d50c1e04bc83f810ca01f3f9c44446038daa108436a87a30c05332e575820b15a9180e66586632bba36341ec82b1056a1b5439383c30ee2180cb34844d0ede2c3c80788e1152224c444487a71fcd59a611194770daa118c22684152cc7593c2c646039b1a332c11195dd07b251dc15886d50e66598c301834f1a8e01dcb2d46038e4e57741ec82b1006a1abca3b8eb10c060b8c3999665065a118c22f879f082a244c0078c572ccf01ec02e5663a636598cb32c2e31a0e0ce2b31c32d08c611342c64ccbabba36341ec80351db2088ca3b86d50c0e22942108ccaacc31f3457a565d8f9a2d8a6c6cd8d2bba1a7c9ba4ccb90f6363436a872704460f0c1ec8035056a0ac476c860901d6575cb2d805502020ce4b2e844d0ede1e8c19f873308061dc4b308323069e0e5c0be846308be1e7c3718b6b25164cc444788732b6a332c5365661961e403c444965f94d6310cb2b565d889a1642b2dc415001d403e58e8af7165a2d6457082d70a261bdc8078c1eacb31bdca0a5657983e2c1a6c6c8a90daa1c9c11194771106182c30380592ca91b5636a8d8d115a088c80c810b2c9959561f8800e9b1b1b54aee8d8d114a4064aeb965388c63a1ab28d367159d40d62d79034ac9340cc67e95a72be62a4476089312c52221c7d9871b16d958de5788aeb15ee2bbc57a866f22ad582629386092bae158aad4ca911d8224c444395a8a06b162c73e8037016210fc0074d8dac6e1b54aee852704460f0c201877107b20ad415896490cc63634b28844d2c1217142b195d7203221dc3b79034ac13113420187712aca594c8199608aca71dbc43b90192bae118c8b15651806a1abc22684131836593e058800eac972bd45388ade9b1b1ea436a95dd2c6e0f6415a82a72c920f0cb25964f0cc60ac41118d8d2032575c8b1564f8d9a1b3c4344d8d8a4e100c3b8887b0f2633f4b1195e711c20cfc548964f126236342b1564f86720134b26c413001d592e22f88690f522452aeec0332bb9592636a8527006a00c476c86092ba7575cae9564780aa02d2b22ca73110e2c2ab21caf115ee490457a564186b20c7ab1bc6d5115240640b095d70a4e574aaf5c3bb05151b5611183bd0daa22b4af588d506fe58dc299860eac7f1a2401b563d83aa0a2ab1dcb550de2552ab1bc3bd2c6751d4456860f2c1f042c00755ebac1e1b541119633115a0bacb1b85332bd558e654788e0ac6f1e5c3859635a8ee3b0ab19c3cf077a57941e184030ee258cc7cd8036ac6722b41de8bcb2c63181c299800eac1f0f2c36a55e7abce585c4708a9112622224ad446d584461b54b0783bd2bca0f641de80372c571a7cb12d4770c0d583e36a960f115205841ec560f91521b541de8ef90c1158165a986f12b193e6e33186990d12569c5b588e115222a3c4988c85110e2c745a88b6527a62d1a36ad605077a088ca3b860f0daa00c47cd87971c7657a691488d49f3700c4b0283bd044651dc30786d50c0e583caeb84630cc60a9c15882b5006a117c22683c308061dc4b1595612bd25894819962f11c22a4476089312ab2500c5a88f9b16bd58be5988b672c5a2f64a0156258d0e24642c688d7025e4d7aaf4c4032ac2118c22687710f3658943b7887f2506235477d8a5f067e579caac962d11c22a4449895e8ac5b2d545b18da516cd58ae434890f0d5e16349af812f11a9583e47788ce8dab0ef4b02822328ee183c30386d52c1d575e02795d6ac4b163402a94ccac1f0ef4a3b860707aa00c433182b1056a00d41e184030ee2583c3cb9035a06640d2b07c3bd0c1e) (ReplayFast.packedGroup 6 0xf3c81995f7078659d454783cb21ce57ccad18b68ab7b56f459555dd8f9a2c22890c3cb05d64482ad7cb6b1ffb337c7fe8b17163a369458d4ffd99be556467e967b1ffa2d7a7d9cb510de23eca998c31126623b0e1fa85331d854cc6998842104464cc4b4d95af0f5a157423183110ee21134233879b0c8218dc32183c3079a0f2c873817f1c0a2a04587961f2bba2d42aaed55d14da19bc51b9558ad67220cb58c2f32d5b0bc400755af84460c44998861308c618dc32095af2d595abe3788b26ad5b149c21082eb079622b42018771089a439c44186ed16d956be9988421044612e43c9845f08ce1134b4d93310c821574321863708c60c442018771122a5344b5690e72b5d577e0b495deab5f0f0c1e6817f1c0a2a04ad795a6a1cf0f3487395baad5b502445696ab85ca49acb3882790386583c1c956a98d365a1c5f888f4ad4b1e6c8198b6cad0f1a6cadd567185ca59c2998c223062212e430984030ee2359c39387330f1a1e9c3cf969b266218f4b5288810a6a5a1c9358dc0ad4b184cb52968787860ae45858fe7111229ac62196872d4f59ec57f56a5915a5a8e1728882a663359c2018ec30a2214b41e193312d432ef4b4fc3b12d3b2464882569b879e0c42b4cce4b16115a5e34d9660ad2b332c598567795ee397c570566188c64e5622695ba9b1b444c57d47bb8c7a00a2188c7bb08420c42696d3952cc222d2188c311044617bc2f587bb0e661c9c30984030ee2118c87f844d0f4e1e7cb3b8d8d0c765a4c69695c8ad2724646064d8d8cc60f0c3b896931b1a403cafa56938bde17ac7585691963e144c597568f8d0e1984b46d48928c10c463dd841506215a1eb438b20a72b397c9ca568b90061dbab44cb1d15ee2cb45ac8ae10a2637fc37b82d71d555a1e60f8b18a8c304ec09e832286231eec21083108be70d346a343118f761ccc393822307861dc423190ff08ce113422f878d0f4e1e7c2f98311114a18ecadd9460ab932dacafa91132b572ba4ada8e82a8c32dac48c8c0d161e57cc54889312b910c4625c94610276198401489130dd2056c9d483d905620ab4153828b07760c4403b81a7001d5186add84b90786100ca30863d2b5600a2af5cae91642082c56955b78b4a165c55155ab92261ba40ad817d07b2573c15682a72bd5518633095b7027a36e22f9d0ff2b7617cc31d8b6b1152184c20195990a225a1c58545f3a1fe56ecb44863d0be6017c45486130806566428888810a6a023c045834f063a0e5ca308b1f165e56ac5b2546191722a0c501854d15f917ceadd96891152100cacc8511110214d42f99460ab9f0d3c6a35461801e0f541eb939709da23b437494610646573ab44c8a90c26100c5b5928b200e220c28896879d062bf2b05cb5316922cbc2cd9292abe305940b0800f05de0172af3c39d15a156a63778a38a573118c2c447bb84461eec31b95e72b5205a495c95f12b5205a411195e70f7619042ac86370a4e113434c858d006e582c3d495f1ab52198caf382230f76190430983c308061dc4af895f72aca22d45418a7d1d82310c4709616abe356a40b482230f7618dc22f86412bce0f6448a94d1856a5342ad4d5e704461eec32085590c6e184c1e184030ee256a43d487af0f2e57c4b24c917199d57c68898af115f21f4cad155a9abe2088c22687bb0a4e1564af395bb0c82157431b83c308061dc4ad384132b525924b1b879b22260f64019816502c2577c17188391bd659e602e800eab531eec22f84672bce088c22685592b761dc420186410c6e57c4a04855d0f261eb4ad455ad94f64b62ad4d5a707860f6448a95ad02ca056c171919f150256a4434827f05020b2c19192d8ab53200cad488dea5b3444c5788af915ee59443e992d8abe3088c3dd863708be11342ac95e72b765024320861308061dc4af887a90f5e1e5c81982a7055a0f0c48b8b0f199e57cc1dd95d915220a2c5a98ec103521c7aaf8c771054e0ac415a891510d257c45b655e7acee579aaf8c6ed0ede40caaf3c8a90f76149c11195f100160fc4af355f18f76149c45495df0446502432085590aba190c31b840308ce1134add83d52be259e43d487af0f2e05fc1688e05200e220c3858e15034206940cd80b50516305c1dd5679ab7659e25b6d5f71f6659d4536888716da1c6c5e28a85116a5a165a496838b362cbab3ad5f72ce959e6454861302fe566470296791daa20bc27296819c2a579ab3cc7710f2620ac38588f5034a066c430828b072e2a04b3c8b5116ca59feb228bc51f6d59e64438a6d190a22e458655f1abbe00daaf3d6730c21577e01981611db21842accd00711053ece5a88b6514722d7a3ddc22309720ef42268d672506002c29984632ce61eec4528fb30c214ae6aef86ae9f6759dc0b4853307b218ec0b480351a5a1aba7cdc331110534b679583310b1933f658b92b916a1337e51e8bc5126a29cc4438b1d1bfe2cb23ddc22309724a0c6b3845f089a0ef430983c308061dc4b3c8cdf02d21eec01b8f9b0d121a643d487972c0a57dcad147bb8cc6184c1e187710f761ea43cb8b0f206659fc5b096291a5a2d6a3ddc66307861dc43dd8b5316d22d94ab286f10f261eb45ad8acb1d36579c10095f08f770a9c15a803502d2198c30983c30ee233f435786cb10d257dcab088b50f7658ba67ec2a705620ad430983c30ee2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2372b6fc7b10eb656c434e8699006e3f2cb6ed3af001d32ee81388031ace57dc20187712dba5b9c33186872aca5584b1788dd15222a3c7608931190a5564b13851328062bdc5a886f119755b763d890270eb6200c2128d67089a118cb6e84eb107200c4357858d2dd6002402696deadd7198c3b8887b2d860cfcb1196e9a0aa2c2ab6ec87b004a0ef46868608a04f21dc6b3844d0f621dbcb6e90272dcb5b94b73c9132be5409e43b87b1089a1dbc23184030ee2409cb1b96e181621632b1bd5a7222658dab6ec425004e21dc3d8844d0ede4b1c43d83bd1ace117c23196e12dba584402786092dcb1a3434481f9006d58460078fc92c225b8e346963eadc30ef46b3844d08c61ec420187712dc25b8c004804f2da218245b596050cc63ff4aa69560adc721dc22690270edd5b8643b87b1089a1dbc21281f72dbf21ec01381d32dbb282419156d990c21134231822308061dc445496872db25b6c30995d316da1bb4acc56db9152568c80c85630d42575ab6cc7b11152359c21283bd004a5b5e303860f144a3eec02a8eb52a855b5634695f28f7b444c57b8af1156e59445678af306861ef2b69c39d06f15b462c696cf809a003a3dec7bd11115b360af8107067a0674007550f867a0cd4a87800ead97444c57b8afb2d933f9c82a56c7961e566e57f8dcf16051ef65ec87bcaa67181cb5c860ea44b575c1914d0da6be0cf2430c22308061dc44308d0d0a2221e444085270a5a14d46b3842508be0ef401284630f261eb491288cf11aa243c77d959b0c122c3ca9981db2d8b220419e8335069e48faacdd35f067a076c5879533aa662d1c5ac8b2d0cde3a6aa99cb6b110e29cc5228dc5160d48960138025244a198c587959b0d1a1a24a9996c3866a5b06007961583e600daacdc66320662dac00795ad2a660cdc19a81db1af656e402f951716a22d943e9891ea44b183408680330062055c41d86e32b35343668688a52c164894686960b1afa118c3c98861089a1dc4b0596bd161e585458556bd914a406474396b982c6575ab0ac6632c16229421283bd004a183c9af858d16d6221c8948a6aaa87220c3ab833c9afb2294b5c4d0d90c2088c3b895431afa118c3c987ad08062c3c331961516a22d945ac8fb7102e3432b0ad5d30d1a1a1c58786632c2a100c998833f1fce2984171927f2cd702d419b56158806574c3468689161e3b6433184252c2a183c43d802714124cc419f8fe7066a4b1cb355615804e00943318fbb2bae00240e98a092c0f4cc419f83251fcd4ff646e833515220cfc8af4dfd988637f296cc1f9067935f6aa1886104461dc46be8463089a117c3c987ad2066198c20192d9161e54ccad99607200e56b49fe927eaa6754cc5855607961e56cc80395ad14c2003c7d7833b032a0c842ae80871f764062ad9c6990d3a20d4aa9c037202e003aa99c33f26634cc444452d99ace10941de860f004a009c9af81630b1a1abc01a84eb2b3535f6430954304461dc4231844d0f261eb46be4dcb9b963eda6bed0330bde21ec331840325b235f4ad395ad24fe0d3c5b58337066a028c0ed800f2b7235ec02f95532a2f221c9078a6d0a2628dc5938fb7165d4b662f7887b0cc6100c96c841d0ac6588ca8b8a810d321a742c680b1006e003c80b81f3067e2c2c81984032b6631344448a6d14d628dc621871f11ba06a48979607010e093c01455179616221c998ca6d14d628dc621961511b94b663318403084a54cc96c933116a22d945a38b1d2bda545a998ca81110e29ac62188dd26623fd296cc0250cc61a6434e858d016200dc007808b202e4b64b5e96bf968e2abc2d18b1cad7b0cfc01290332b6622246268a6d14d628dc621871f11ba06a48978a091b814b6696c8a0916162c1419181a92ad154ce5908b6716d22d2c56695331565585e43d8224a60b2d545b493052c2d57ce231845f0dc156b6ad691132b662bdaaa1c861044657ccae995432d73181cad183bcaa87574caa1561b95e25944378871eac13182437181572c11550e3b8840308c6117c3d686e31616586caa18fe7111229b451b9613ac262c12aa1c56300fe49fc9298e612a85586e3d687930ee2588c43d8425077a0094304935f02ae0cf419b817d03b60cfc1a788892c3629cc5228dc5158a2bcc05f8adcabe757cc3c9903326961eb4226846310c2100c3b895bb2b4e401c58595b32b5a568c30996b8abe71eb4af956bba6be0892af9c8612b621dc4b11887b0446118c3c99033161656ccad695f30c26359cb5cd3fd1502221cb5bca6d2d6b3214b4dca01161957ce58595f30ac649fc043807f1502221c58684032d6a3b6401980b52d355ad6304935f2d370cf40ed8a6d14e628dc5228fb71b8a2d32af9c403084a0ef4012860926be0cf419b81db067e4cc45a98b5b16ca205ca9e48618446100c3b888a910c2149c29691dd1ace1a2c6ed87930f5a4faca3b90331102405c0f9833d266248fc5a98b6515960d3caf9561f836a2b8ab05c6411acd574e31b8d66ab47181c73095d290c3088c454879323ba1a8434f95a30e16069401b81a1105a23dc43082b6abe72b8c0da960aab4722a4acc533196d659fc5a88b17164e51e4b3d4a019b162c12188c8071401088e1888ec30445439e34484ec84474cc43d1822309724cc43d484630622184c2018771089a109431b86410f2e) (ReplayFast.packedGroup 6 0x2be4577862915d156068759580adab44942fc84212da95c560b39714ab0b56145b3571582be1822875d0eb16415c4634697150c115b5648984030ee2118c22696d52dee1a74add56f7adee4a2ab66d6cd2e220cf2b8ac1570dcd5c4e041949eadef2dacb7b571182ce1832b87caef0cde2baab86c2e3069a0c72ae6c2e32b995c260978eb4adef221c5368c53287b2bf45868b0323c62bfa892c5f90e4e088c454912511aa376cb7b943d2e115c2e454860b0c1e1a7c76c57099152220c17682ef2caa48a430756f7915217e489288cf1bb2235411185270a5a14d4b7b92292e06198c34f88eb089a3f245b585110ee21e9c20f909f2e162bdc5ac8ae10dee0b5c4e48a0d2e115c2e5b5959d14d6347cb84c5112e0a024cb83c57915fd5c1601b96f9001d5c0e45488fd19961832b7bc5f9224a376c111943c84db2124136884099372c545928ad919362a9a892c5f904464494b7b943cae0356dc5968b1d0b322abaadbd5b71622167c55056fd95aa2b4c8f18ad8a87b1a840188033115250f2b7bc6a11152088c8ee51258bf2108445485f90e661c9c11196f70d16449429a88fd2de65bf430696ff89ca00dab7ec10d02565bee231845f0dc55bde2fc8223224a14b45b585350a22100c3b896f70cc61a7c3cf928b001e221c01b8a6b1a3e5bf4b7d8b2eadfb1444aaa96fb8af2024cb7cc88103e60cf2b7bc8a911f2477448d56f592462d0ab79c8811f9651dab29cb250c522c42892c8a90446594caae869f1db2183c02c9124aca717e445495438e4e220a6bec9890371218690781271d0517e62fc88a52c1635f429a852708be0ef4212802508c6550cb73800f10c255dc0188033114a0ef411186a10c1a23f40af8f17106d550e2fc88a51afa149c1de960b0a6a1094012810d0c1a113446a888110c2088caa186891df6594c3d896f1869a5b0ab29c52d0a6a3f2499d96c4aa8717e4452960b119e218448c85f9114a35f429383bd2c1614d42128025021a183446a88cf089a2184111869f11d63bec7e487b1295e4faa7e4c0371f92003a6bec5f92c1622946be80331db22892103c207111135f62fc960b114a21841118d7d2ca61a2476c860f2de2109401b9543004a009c3d8935f11aa0ee41a694f2ade32294b5e86cf119d550e21280251d6a4d7caa156538bf2582c6be88a52ca6118cb5e8425077a0094307810d114a38eab29d6530bf2582c45288612aed594e2fc960b1afa229443082230d3e3b64a999653089a109401b80270f3620c41698fc904b607e415b56e78d1a5b9ab77c62916855bb65978b1f15c6326c55856eb837a069ab72c107001d556e3ee930a8bf3218411184030ee257dc2fc88790a4e14b429a8d67084a117c1de844d004a009c23196e50f3640cc62296e70cc61a2caad56e78c1a1b8c0ab810c988b57dc62256e58a6a14b4293888110f221f43b887b12dca1c8c3468689006e51dc7e481f51f965b140ec4723abee1c8ab72d5f70c1a04340ab86e30e455b7ead38036ac0757dc4438a6d146e3214ae8871b2c05569e0f68335067a0d4cb23555d91fa332c30353ffabee100c1de86070d161c8e5b5928b1ffa221c5368a372ba23ed4a3c45f990c2088c20187710bf25574391861308c6574c982844d0f3640cc1888b6d2cea2a3c46e86632b751c8e39193ff08c632ea9ffc7232aba569c23193ff0ac5585e0e4831ca7ff117c2319617009a244c00786eb2be607a49ff86871f5d5b6648986e702ae05f2ad3c7232aba100c3b88463089a1e6cad38e7d0cc656cc19f962326634cc458555a78ee2569cb6bcb072d972c14b52cb0d2c6f27045845611a6162b62391c425077a00943cd87230c0e58263078e3b1f751c8eaae879b2066109401283bd2bee100c3b887232dce198c343955baac258bc18888dd15223b0449895590e36500c5a8472390f61dc4b0486632aca5584aad83352b66076c5b5928b25be1c8c443555baaca57dc19f955b16161c8c44456098c124d7cb0b555d88061dc4aae861308c6574c22696872d495576aae95a388c65b6aaaec8a92bee100c3b88d67077a1134231879b0c0e5a1c819868b188b2dac9458b6d110e29b451b96290e3651e22fcc8610446100c3b88463089a5b6462285f91976184cae9955d222659a45788af50de228e2aaec7710f6237acb318b6d001e1bb46744deb85ce55ea65dd5a320325ae42b145f9988a117c22684630f6221dc43d85f92ba6458c65d876f19965824343833d066a01340658fae99775b943d845f98bf2311422684630f62100c3b896372b621a7434c86630bde00dc2b196d11f92200cb6545f9988a107422f84630f6217e4ae99163010e01fc0148cbb0eb6332cb04868910720abc00781c32bc5332e2728ed89977117c22684632c2217fcb7345f990f621dc622844d08c61ec42fc85ef0ac601fc65d875b09d60cd441c800f06323f2a2fcc87b188a113423187b108061dc4ad895a71996184c2ae94090bf23eccaae88030eb65b5c52f833f1bd64152b6bc87b10ee070c0d3827b0645557643d88770ede32ec5309027865e01726f5c8892aba563a665c87b0ac649fc043807f19761d6c19e935f016a39843044cbb9bd6003a622c7b11ace10941de80252dae10940138d6708061dc443b887b204e200c65d81d92dbe58dcafa95eb2dce58bc3318ccb188a)) (q (ReplayFast.packedGroup 6 0x1c7c9498cdf163a2d943148b4699fb2dac5a98b2728f233f2b0ad517197617fc45692ff0446247c49382e508061dc43d89033188a14b43038a250d325bc2a8bccbb084a009c2ff88ad0446247c49382e52e5a57f4a8b87ad2e8e585443e870b0c0e068434496c3067a5d261a7973eae8f0b9445681d3258e065c1c68315066958562ff8223123e32ec212951708be009422695fd115a249c17296150c0e1a240079745806e07cca245615924e0b946e0800f115a5cb417296150bfa4abcb625615abfa22b430686e1070a214c0d390e72c29545e2ff8223123e57f465d8467084a009c012844d08be249c17284030ee21ec4a8b865b21ce5bc2afec1090d1a1822adcd44903ce00daa8bc8ad2e5a4bfc172868b0c0e1834371810911fa05f4a8b81bf28ed545e81995f706b2200c43e96f3261e0b3c02f823703b6545c38d8a35178a303c53992d525862d6458c85971651545e5a88b17164e165ca8b555f870a0954b818caf27d15126afe8036a5bf3f24b7980369d4322b498489751236373447c9449105e4fa24bac8ad0d1625d43068f351b1b042401b4cbb8bfe088c48f89270e660b94456841f24d638640818dc0923f0b9445684ad077a49ac399838d1c3259c4085883304a659522ffc27b2e6617fc452960b119e2354448891f1df632ec212491f84f617fc45297332c16233c44888d5213e12b448f85272a663a1a48fc5ff114a5cccb05827b11aa0edc84f84ad076a233c486890b1126224487f82230ee2113423387af0f2e36344cd8a2301264d7c0ed92c70c12183cb9183210cc6144402f903325be247c18895b91a122a445078e230e9a5bd487d8b28923f100c5aa8b212abe3a8448f45ff84f61e5c2ff5743a2262b9ab9fd715016917fe13d87a90bfd3ec601a8fb0aba721ec6c645ff84f61ebc87f85ff2e66576c87f85ff122e09ec2318cceaaa7270457845ff84f61e5c2ff554184162b6a8c5c1f9066917fe13d845f2e7e17148b197332ba6088c2ff807d02661bac37188930d121a34aa945ffae6609ec22f973f0b8a458cae982231eba462c43d85ff2a8257cc3718893018e0cdaba0d6cf24dd5cfeb9990ff04f61ea43d787972e7e576c13d97330f2e118c2128025077a117c6b3822323171dc48c5974110f6588c19a833703b64d7c30486632db55d066c683372e2a4d7c304860f0d1214d4b61573f84f65ccc3d78223084a009c171835114465cf69638a0906393d7629395331eba4062b9dc0332bad550676c85ff00661364aa056db9d362c1a8c5c89306ae315a87fc27b21fe1e5c8c550ff915209ec47f8f13119e23446b38bbd050a1c9c87f518b961a09ec8c597332e76100cb6d86132cee2a0c76087711f6e2c1265dc52719755cee3d7852711525b6c2ae973985c60d446a388830336297ab6dc4630a4e5b6a8c5c22304f6100c3b897331ace10941de844d08c61ea43d796870bf25ce48c595a9ae762c5c58f8b192b522c6ab9dcb032e762d4c5ad8acb165e2b8c37781b51d9f144c767573bacee2a0c5018ef5164e2ca4ad48b2aa317282445480251b1a009cb9d80271152220c29a918b03a606545114ecf8b2a3b3ab9dc87d2a660c8c0cd921cae7317e4b9bcafd160618a458657338f4609eab77d69316315a9eb298b2ead2f2d843148b44ad275bbc5ad518b804a2824892c323063a0d740454d8d9102183c5128eb48bf322a4483918a84f71dc42fc8727224a118c13d878d0f4e1e7cb4b8d8d2d2657d26c6c63b0c82184c20196932b92363429695eb22262bbc5798e3514e62914b5356938c762294b495697a24a09ec20187712d2e5ccc585573598a637fab99c6410c2656aa497c3b5125d09ee2fc878d04f55cc6b4387591e5d09ee2fc879f04f55a9eacc85ef0b125a3e2138dd284f72c2c13d91250bf2184c39984030ee210843d395ab0c261dc4b478fe7111229b464296772cd15a3e226846309725a3cadd568d95d259ec57555abad4e2bf213dd1250bf209ec21095aaacef22e4b30d5e715cd56ae25c86130e66100c3b886612d2e2dacad58b65163a2d1c5968ef514062a0cb469676ab57184cad588872b6629b46298c851cbe5a34b7e427ba24a17e439987270ee21a2cb3087a70f3e09ec585572f814e00da13dc40304f6184c31b95b30c7a5a64497915f95063f9c8af55b3963e59ec597492f91520b8c75885351b8109ee25c863d005209ec1cb86371152184c20183bb1d6214444409477034e076c49795b72b9e017cad98a412b8a2c22b95cabd28062aeaad9cc53190a153445c8b1e925f221c7418a6d125e2c7a892d1250bf256cc452972b11a95cb629686870c0d5cae3d3841f0f3e427cb94cb0f2e4f2b9cb92c20b15a156ce2fc879f2b655c8e1719051262d5c8619a80cb06795c7e2e3927eadd329b45358c531886237440b8b5b16522c648f18b42ab9b0cfc19255b3a24a17e411195cd0a5a1dc43c695b12b660cfcb74571d86224152b74c663161e0c44b74571b9b8a2bcab82ced9006e5b7c0f68609066a198c19f9054adef14d4b8256d595ea082c56f56c180aa003aae6d1252daa17e4399822308061dc4231845f08421e343d389132dee1b8437586630d122c3c18888dd152224c4b8c95cd026a315cae780c7069e01dcb60833aae3357acafa94032d295b562fc879f2da931be2968c6eae2f) (ReplayFast.packedGroup 6 0x17fc10f88ad04465572a8bc5ff043e5c2c08493ff05e2510411582230f62118c22696872a2e1a7cb6f5517915a5572a3ac8ad0c0e182c2568103005151062ff88ad043e1c9c99193ff8bfe087cb18924ba0f658ca5f9c109072908ae3c985ff115a088c115901902162fcc00750a7aafa34226d4c4e709d61dba5f9c70905e222b480c8103083a00a4129838d050a07dc2fd422b8f1a087c2ff88ad123e100c3b88425077a1134013879b124e289430381d90456003c5f98bc785e22f1a5f9c8ad0d321a24abb8722978f1c24a24875d83ea00da115c69f0eba21fc115475d801e1c24a24875b1f9117ee12981a684575ab4984421f8eba149c212891f043e119c2318025077a14d429688810bfe22b4111822b119e224c4868bf3011e05fc5e3422b8a4e087c3cb822b0eba1094013891f0f5e07643d48025089a0ef422f8535110217fc4568223001e0f041c781090bf52fceb8a8336978f03a4b35422b843e149c3ae87af0f52119c2318425004e00943cb85ff115a247c11184032a2e36a42fc903303b2149c29a808f0a5a220443e88ad0ee257dc007822b11260f04582817f071a0e3c38d80e9048617f451a8a3d2aae23f4524893510062fe4ade475d8f46087a2fdc88110fa22b41c78f4b0bfa5524a2442cf8f9a2fcc68a422b915a23e46e6869f1f9620da10fc5350a4e22042ff88ad123e088c20187710bf6109422f83bd089a009c3ae82cf119e23541cb821f1bb61eb4928885303b2003c1158109072a0674b66473388522eaa115c5270a5a08ac8198b6b2a962b245a88ae116b25614302c1b5214e205c9258d00845740cc296852716d6552c4438a6b188608ac56c8ad5225e373a115c52d110e29cc5228a6b20662204288887d115a568411584ed0bfa0e540ce91ff0c0908ae440887d21aa512210fc75d0bf61ec42ff88ad059e149c22683bd08be14d448f8223001e2f1cabb865b2bfa439c3998037180608ac10f82b6978f220429a85fb0eba17fc45682cf001e1ec446a8527077a21f4111955f178e069c117931e978f07a43d842cf844617fc2fd875d059e149c2128027123e1eb40ec852d08c6009422683bd08be1444201877128ea2f1c8198b6b19fa5bc496f8fb7146a28f452e89352dfa0bf46e552dfac3e2b2a5e3c3c128810b3e3ae85270bf6119c231844d077a117c29a852d123e17fc11184030ee21ec4167800f0cb61c8cafe90e7006e1ccc12a81e704560ada167c527084a009c01284032a2e51d4819852d0a4e22b496f8733006a1a7c58595f7059e2dac67e8bc7110d0b3e371817d07820b3c7a58353046d4b7e44088ad18060f041c6475d8a4e17ec2128027089a0ef422f85ff115a247c3c9879b03b24ffc46a95812aee57f429a887d001e4b7c344875ca7ff17ec2938425004e247c3cd81d90f26118c226845f0bfe088c20195b90a6a220443e800f27fe4b7c3b885270a5a1c8c344956eab7317ecac0c91f0a4e1094013879b03b20ef429a85ff0446560400745fb88c61e342fd5555aaaa2cbaacbd69716351d76acb888110fa22b430684ed070a1d72acbc88110fa22b43ad84eb034e0e143065581910221f445695172b023d2ca139448ab03220443e88ad2abe0e540d385fd0eb623f2a20d5fd110221f4456838f1e9617f4a2486e110a6439a65dc94f0f811cce440887d2b7118163318c431a3e15e4a208b308bf7149c2ff88ad083e50dc3998727123e17fc1118771089a117c3cf8cbb0a6a003c2968b6b1102100c2fd95812b2e18149459747110e198cb745747915a1834aa481092e891816201852d16d6560444088ad08ee18141ca824325160c444438a6d129e1bdc3e345fb910222b4ba385fb0bfa0e3caaf8394ae8f22b4aa3c91b11f132ee29a800f0f3e107c3d388810e661c9c48f85ff115a088c3b88cbb2a8e1a2434685fd17ce00daaa3c45f0bfe551c3704cbb8a5a2204456868b11fa200c665860d020600a4129838d034e0e5c0ed8cbb16ca2c7c5ad8b61165e165c79ecc3f16f532ee5858fe7111229b45398c85148a34546718b56923f17fc456822305ca247c65d84b90aba50249358f3d2ce132ee2318cbaae631f4c5825615884659c265dc2230bfe247c293856300fe021c17288ad083a49ac0148cbb0719247e2ff82e5115a088c48f84b91ace49ac399838d1c320c8c08588331977094c007491f88c6247a4baca73148a374a48fc5ff0446247c49388ad25fe100c3b88cbb084a00944ba87a90f2e003cb0a83972e0740ccafb8b050e362f145428dab16195856172838d032e4492a8bc1090d425c0a750c2d3188b07cc15b4975997611342ff8223123e249c45692ff05ca100ca8b879312ea3a8400793ff0ee22c14622852d0b121a64b0a4c458de231129ffc709115a00cc018810910720e540ce876e9caf168472b4ea19976545c3c985ff115a4bfc111891f05ca1dc4b9893ff10fa3a824baccbb2a2e1e4c2ff88ad25fe088c48f89270ee257f44ba8793122657cc344800f2c2b0b944568709006e09541ca85fd110525d6456972d12ea4ffaa8bccbb0bfe22b497f8223123e249c17284030ee2545cb0a87ad001e5d1c2968607144a1a6401b8255071a0e5cba58b04ae8f109401380252e8e5d328a5c8172296373aba6c8ad25fe100c67e892705ca37041cb974b9b962c32b78ccfd16d6))) (q (q (ReplayFast.packedGroup 6 0x29b45358a37188633ccb165331855e0aac3b7505b8d3e1a84a1f80369d9f02243de863b1d862dac5f0861308061dc49298ffc99fb0aac9a84be199fa088c04485ef0be21ef45de8db917c255cc5ef863b1d860fd433184030ee2494c3c987ad1d9e2d9caa482e31e553b3e3318b0f2066100c8358b05224e2a4476089310e3e22240d4833f2e452f7e1d88bde97c333f404487bd0c76191c5de8ec31b7217c42f784b90c26088c5f04cfd81121ef45de869f0d42240422f8037105a4e225f0cb6b0016198c2018771082a1e4c819947517c22d1c58e8b2d2d122d44767909f0352337e1718dc097c3221c5358c43224e2cc4b3d8b208f7b3b0c6dc80890cc6184c20187712b0e1ef45f0869b082a5584afb8fb32aca4c1445a8a8314fa24c46218e3520b52f865b5928b2b6636545f047bd811212e476195870cc204f409d80231b7200342f885ef0cc6184c11184030ee2337c34d9253260a1e4c3d681d31c661ef4ae6933099bf022476195871b72184c201877116d61054b3e8cfd19be3edaac3cec30cc6022430984030ee21a2c343958724a655847d993052cf62cac8ab8b26ab0f022425c863d00521b2436596e31d86184c2018771058e21a440192530d161a1c331967d260a55f646e8a8f2a873214500547585d636da929c4151b713b0e2098db98112088c2ff84b90bde17ac6dc84252d62550a6dcc5f10bde5024391c3831b6e0bcc007438385e2094c1ca408984460224005800d0a660fc41fa8723070636e430386092c6221ec45487a924a610543d787972b62576c76180312af9494e929845f22f950861ab973e9d870434aeb9229004648721c1c8a511aa183c5128883070648a26dcd42101120fc43918533001a002c11184030ee23b0ca3a88a90bf25c2c350869b2a663eec9148023082a104c3d7879703a636e4b9b95a8ab035a6468a9596a8eb50840448723080610543cb86630ee22c3ca3a8cf2aafb1dc420184152c0a00343cb81fb25a25762ab9c6990d3a00daaafc4eb107151d6afb8a911d8251d2aa4d12722262a44760961aa8431ea4391c08907e214cc20187712842181c45295492abe105420995b10e45557e00583f10a66494cb7d554981120fc429994210c0e229420187712a921e7c20995b12abd558e43d834d063d55469149224aa93022400583f10a6650849298463288f511c371544186c20cdaa10c08907e214cc0058ec3284222943078a252bd1508676180890446100c3b894411152554420a94210826198caa45421882a22a443d866307e2002c20187710d121a1c346803708265584b1795730f36558ca1055738ee2100c454962f249621ec3d883112e09558e0fc833d2e920cd2aa8c089288221ec45484150cc6088c20187710f261eb4b118b0516164cc4893906b067e2a4454783351d8232140ed960d2aa15106a20868b01121a6c2018771082a104caafcb6b19fa59fc586544181120fc4299860f1d86002c7dd812b0cc6100c3b884152882244c231845f08261bacaa4d5612bee2c3c92595492a9716845815549a496221ca8bca6d146e51d67da8b04a883022476183f1082a14cc307800b1f76008c51292292a66198c00684030ee21e4c3d68b0f03a6581c5855421ae32342cb6a524b96a22d7c3e5924aa7ff024c0c55351854a0a2a761cec301114a36935838ca4972d445af91551f692f8658d95972cf62caa115c1ed056d087e26e84eb10d1022610f85ff115a247c111822b01122f2c303963117c2492c1de84630ac639bcaa49238a4971c9c73740898456022410f85ff115a088c83d89270c1e0e0c92588cf1126220c946800ea49717fc11588ad043e41ec30783830206249c48f82232496550cab181a126a23e74212535188c6158cb9092389f732414773422b8112087c2ff88ad04462354115963128ea0bc4a10422b915a41ec4938a2504561a7c00782f126a200da115c8ad20f6183c0818a250cc6100c3b887a924960bc47a5838d04a609540d28029006e139c27586990d121dbc3d195f720661074ac68fb9116a51e4acb8fb7146a28f462189352ae5022604487ad045518160f382b684574ffc2ff88ad043e552c83d860f020608aca8b9441123e1dc446a866308060e5c1d88029083a557c8358ae115922d443028b58a0d7403c5368a3720665b24582912f0e3e06d4835555f96ce54e4b1d53ff81121eb4a8b9441123e17fc456821f2a9641ec3078103144a198c11593ff05e240cc11184030ee2561caaf838d1e96289c12981a5289200a434c8689083a5bc45b58cfd2dd24b7caf6888715062d1c9e98b1caabf100c6e5c397160a557c6e58b64aa970224a8b85ff27fe0bc4a20821f115a088c303860b28ea118c22f83bd199604240818253071a0ec41408869122a1b8caa5817caabf403c5368a3720662c147db92df0e3d552e44185632a930684b9040898bfe22b410f8223123e08aca2093ff2a2e022483d860f02061dc451295490f620bc4aa59576845f07a419a822f034d552e34486872dbd552633182f1115a100cab28fb92c4e0e5c1c6825304aa00a401b841d0d321a243914fb9950629f47608c4319e63ee2044c2f1115a181c30583bd0206118c00488830ac60684b908088aa2f545c2ff821f27fe247c11195491bb65c2c08182f1115a4fac4168255071a0f041638c44aa93) (ReplayFast.packedGroup 6 0x268c4d58cef124629147118a7314ae22244218343051e0b02ad7c77114da22241a187a715994ae65ae86f72cba2d8c642894f1c9655247df42238f3e1dc42ec8311257256bc37695b30cc633cc5488a8f1526388c4a78a592b722d645af8b6527e2088c74d87cd00721efc3e08841098612541f28481031a3ffaadcc6630e520b94188877120aa0cfc19087a70e061c14b67833f24dd56ce43e82e5062256cc5af8b6527e21f34a3a8bcb0786184c695cd2b11bd56ce39487050e0621f417295b3067e49b40138bb9001d56ce188877110fa22245358c4311be0f0ca3a93f0ab5f4ae4044873d038e51dcb5155a98802003aac6d4771772563444355a1a812159a5dcc2e502162ee45e5558dab420b945dc85f728121eecac655a18c16181c0818029090a003aac6cb6b001e10d420052b98f4e4ae2ac3d1db153d5596299860b0c0e040c2428028aac3390c5b055498c264ff623b8606a5731e7c188877124a64ae4376887d10fe1c149f8810b28ea0e546db838f0cc6090c12b839705564ff45af82cf16c951d60858bcb1b6e0e3c30894090f7604f42578660a7131c0c0075379820617aa982c39726fd4ae63b892b924a7494c58552b9a5721dc498281d105e2289c1c68395025e17aa9b1c99f12d94d4629394090ace48bc2af5305944e0a1458592531c812e6e5cd800ea573022439e497592ea221a946c6e708d21b92929c3c319f9492e44083948f7718e43dd515fa6f207428abc6370abd43fea6793f0a0b736dca044fb3902e3a9a767c487001d3b0e24380369c67009c9b14cfdacbe403a5dcc611095e49ac3dece1907260ab412b4727838e003a2ffc335067a0d8406a80d1288d17ae14283c08447374c5ac408984f61e5c2f580890c26088c20187710f7a22a48ee85ff0c761904393960b0a6656c4ad745ff844609ec2f587bd115223f4665882f0eb2477479a80890c261c9c67e85ff278e104c3b88403177133f66e58d670a4e33f26e5c53319fb00dc08486108f7b09ec04487bd0c82372c3c9863b19fa17fc1f78647114a14cc2f583f10c224d7c005810d18de2dac30984030ee23ff26e5c0890f7a190431d827b19fa17fc1f78647114a14cc2f583f10c224d7c005810d18de184c20187710f121e3c75995c899fb02243de86410c762ef413d85eb0c26088c201877117c21c9c22684630f261624ad747bd84f617ac04486130f7a21e445685ff07de1e3495c841308061dc43c98bb88f7b09ec2f580890e4e1ef42ff853307e21844098800b021a055c209845f2696118c3c989130dd11ef604485eb044633f429394090f7a33f4293827b0bd618440858e6f07ea495267ec727011212e4226827b0bd6184c2018771084a118c3c985330b122ee6b3e8fb32bee22d45418ec1126255647da9403162d1c9e3c6827b8bd6088c6e588a519fa2ee46e58cfd0bd609ec04484b90e4e109429987af077a2294308863b0c8e088c719935f13365d0a719c27b011212e439384250a66372c45292831cdd372e04484b904f61c9c21285330bd6088c67e8dcb115217e49a54dcb8e4e33f43d48db9adae2c3a67ec089097209ec39384250a6617ac231844d0c26100c2c48771147933b667e81fa8e4f1c9c20a97328e4f1e8c3934be1915a22042fa8db68e4f1c9c13d808908061dc4231844d2d0e184c51ed5ab1615286e7b986d92d0d1c9e3d18726923f49ac17291248e4f1e7c0448727177a18ecb4f47bd8bee1ef2393c0890f3e105448f87a704f6184c20187710e4e59f4585915f2d311c9e39382b884f7286c6dc827b0bd602242269471143622a411188f9112618dca04855d0c861564233841328ea042c084817f01d2591cb5683369437286c4568a3c9437286c51ec4130bfd286e2f58089089a286ca0485270446196c3de845f0826042c2fb8109001e13b41788253006e0e340f98281056d286e3d4827a926b59c41728279251909ee04486370c82156429385eb0c26100c3b8827b08421134819858916d909ee49a88ad082609ea49ac4130112190421094090a4e17ac11184030ee217fc48f87ad0f7a042c00782f104a6372c1c647bd8c220e0c6db82f32ca917ae3de80890be217bc25c822317c217ac343869b0d321a7476187a30f5e1e5c9418037126a286c79582e32e85286e3308023027604f4aed83511cd124d649a8bdf177924d6330813d1c651c8e5638b61169e2bd456f8aad036a0d0467645eb97c21ef404485ef0bd6184c11184030e4617e449a8bbd0c8223fc60688d1072e0ec487f83f520b6220c16a87a308c61ebc44e8e03067e555c51e8b2b164e2af45948ad50f96286a51ed03315fa37fc2898eaa926b1c8c11187bd0bf22f8404485f10bde12e430984030ee23b0c3308023027604f492987af0f2e2c1481995f70e3628f45e28935150a38ccad48e692d320d7458f8b2f2aae37fa6dcc41321fd1c8e3de80890be217bc2f582231b722ef431d872307ea1ebca3a8eb12e851c8e04485f10bde088c3914db9a4a62f843de80890cc6184c20187710f2e4c148198cf32cea2a3a391c7230bfd2f863d487bd9d9e1a6c04487bd1b7255cc5f0863b1d860fd41f7866308061dc420a924b26a2198cab0915714da29ac51b8c432c5a23744019044a6a3198cab0935122ae492e9258b66a2af198c4438e352a722d048ab8b44a6a3)) (q (ReplayFast.packedGroup 6 0x37060588435001d0d9601394928327064c1b2879f0f4e3702720d46b14125c326e0d2530ee222b44528b091c8241fc5738ab9161a2c1c54f87cd0dee0d1c6e088889c8322b44528b0915ce2ae45868b0715fa1f3437b8dc1111238d4a0183471606561c57f4dc1862229b45358e41129e310c3e083672b91317640b8af286cb1e9c0c988a5115a1e7c1b2426780fe272a0c9cb0f1616064c6e092531d120b8c133834d039a0c84b8683b7213e324c322873d10fa1c0c38295332d9e120c1128c5d2746334a133ce8905c63704929877104ce2a4449892b90e4a324c3fa87310fee3cacad0914f067e0d3cb80888ea5731e7c6e092b9213e1914467891922864d8e3b8936284cf3a24171879f062237049298771224e198c58386f704ce1f243928c930fea1cc43fb8f2b0c8e0edcad0914f06460cfc1a7812d2e02182444784772b7a29b2133c79f2b92449c74483111b82494c95c909f0c8a233c48c86b32286141c25f8477160e1dc4133936391120cfcac68f5f95fa500c57f42678dee054c2ec8a6d14e6253c52287bf0f8e374c6e282670532063426889570ae627241b7936304993a263d3879f2e4e064e3cf8dc103261f243928c930fea1cc408186470766441474482e513e633141c995ff04862464b1680370d12182423b8f5eac5b00cc3468eda9d131e9c7444f5f86223d7c547894f0f853d7eae48f5f19e53a266e0819319260ecc081879f06221f243b88e8916b21bdc1758393071e090c1e187c1183e588e5278a929d130c44175838f1fce0f0c7444f5f8cc60f0c7af8c78a367449c581866f15fd37066e08b0ea24718cc3188d9a9b833704585507f8b962dfa6e0c7a71b8241fc3cf92530ee2448c4438889067e5634b0691432e5646ccb0c561f8146003a8d9d1432c3654dc406888923662a4454987cd1c46296442182031b8954de5959403163546ce8a1961b2b9233cca9b91b2ac372c64a018b28ac1b164c5b58b7f150154de1e383c5110e176435987cd2c0e255c2b8856d2a6e0dbc887529985c61cf419087030e0a5d028d9cb2b2b1e500c8a18b1aa24729ac6218a73148a29b43b883112b9233cc1e283c70cc646cc5ad8acb224644d437b8dd3165e15cc94c90a2a36729ac6218cf3078e0f14188877116121f345368c8514e629645358c43116a2104950849f0d6e2e848d95123ac0a448c87f4dc18f4e370457c907f0f3e494c3b88ab72c1a221c4448593067e0d1cac68a9d15d62dfca018ae8ac1b2bcc57a880d0ee217645368a7314d632144a78a451886237c46e8af3101a5c6c0ef86f70f9a374c72587bf12da581c1f2849913aa120237cc6f90e952dfe2938b7eac0f4a842688a571c46374a608c59108ae162a5e8c9b5190a4c2c5e88c10abd70b04424507f9b821e7c3d3836586221dc4b6a96690f9a581c105911315ba2ad48a195eb06ca16dc34391db2b7657a454d842717121694a9b907f06ce3dea1b2d5eb2cd25a54b8c851314da41fc8008c8506ca3452b03d6d50f9a0c445798ab7159e1bdc1a18b891b3e41545368a7320fe321452281531a2a392ca9a849f139958162968eb0ab43149c04395a0abdb0e7416b8374abd30d0c1a38a9aab9b149c31b971eab1b0b8c2968eb10e061c1439497412a45494e397827a9c8357b45364dc18f3e064c398872f0e4a1f243b88e4105721e9cae68025096212f425b8b0b124e0b941b18dc10a4e450c2b380850c0e2a04443866314d6310c6798b692b1a2b326e0cdc1072e2c3caf492530cc633cc54795ed990a22dc5865253a4a61822af4cb6b110e29b45358c85188622dcaedd59319e557363ff926b2ce249b4011827d069e0a3c04585271d61572618888deab7b253c3df55b9948a248a720c79f03261cbc3d387c90ee22c3c1888e410ffe009425884bd096e249c9a88b0b1fce415433186070c1214b49298fe7111241545368c852a9e564a929c9130dc21744b6c4e41961e494c13e82891c8156cea048d78ab5f008c6db83ab02163702abbc48b124d54e608183c0a5231a7c9c64bcb87622ef20c9cb0f0f3e064c3b8953910fe1c0c382929127e21e9c5ac95770c764bfc31d8bcb0cc61a243468e9b006e076c1e5950ea5231e9ca9c879f032602243b892912aef5a84abb52918e0a1c0c43f83110c764bfc46a83b30762403c0148a6b0a0e310c25f95af0cc6180447283c3252156be5e593f0aa731e9c0c980890e7a1e7c32d95392aee2ef4142969caa73088c513863b11aa0ecc1d882d3005207442838195097e120c7df9443879a510a95cc8d5220a18ec48c5291872a3d3ca874fbf85e20e5415b8d8c851f0bcc9484223a5fe073c5de41938f3e0d8c3b8822316ce2da41478ae505ca4ae40c987030e0a1ca40078fbf14da2224443833f2a7201fc1904fbf96ba1bdcb2e8b63190a253c7258fbf0c2611dc493419386c62d9c1478ae501121dc439e81cd159a0ae4ac688872a72450c0c9558d96ba2d8c40286f72cba29b45398c85129e29645228e4b1a2a3efc3e0911b0e9a04a424c9392a573088c1b1879f16ce2da41478ae50ee2563443e87030e0a1ca495c800f14da2ee44448027067e49b2ac6c22306c61e7c5b38b69051e2b9404487710e7a073c0e3958d14da51dc95c428f96ba2d8c40286f72cba1dc4ad78c85129e392c68a87e51f7e1f0409484991292) (q (ReplayFast.packedGroup 6 0x3cb43e48b09002e2294bac88d2aeb7374457f57598ee2184c320975b15fa2c0c2d097591c695d6e3b88ad315b238d45358c1d188616fc6e88ad49e5b235c3098641160e1dc458480172eb62b4c56c85a11c6a1f2c94e81a91e595d6e3b88afd1606168471a87cb2eb34a7453697591ec2314c2df916d15fd5d663e58c1caeaf253c5fc571bae362c1ca23c7c9032608042e896a50c761dc43d88b09002e511c60e8527283a455c444841d08260cfc3fe800f050e0a0cba8c1e9046d5c6eb52863b2e17229446a56098f96511a97ec52725f93cb640680170ee229cc52c8a45108633841a98f2ca88f064c10085d10f62005c3b88c1d23b63d7a60ec80d0ee229b45398a3714b2291442084ef0ee21bbc4068e2f18394e5629694669ff32c2cb52819304021ec43b893951ff224644529751119e234c84f84bb2c1a4ff6443930f94d6404e62191b29ff35a940c982010f623fe4b8d915704f61074464974f0ff93fe6b52863b272a22940c982010f621dc47fc9701110e29b4535894f18860c445849127069a519c33193fd23f93fe63b885d1002e58248199013213e511c84f8507075e582400b85d10c7622942369755097e1f244648ff92e163f0c29995d32a664c3abaac483090a111a809c63b114a23543e4970d0392404c7fc5753929e47f27fcc1a903921c740148a35178a141c6078a7308da54dc7fc961aac1317441ac808102f63e1a9cad6a5032608043d893952d4a080448c81930f6214b445297511e22233c4698f15075e427c5f19608aea319145de909f2e9f0724b86574d8a5a0b8c83a931b20a21a6434e8cd2a72b5d342db8687272a455aba6c52d0b6e1a1c79891db1e560d34add8e1507f61c2c0cd8ef0ae974f5ca0456a5ad4a2c3aba4c2931cc55d1e5a1859b16515cde5a185a715555cceb289408ae5727045a254678a6614d4a33572391be272414e818f24f15c6e2e186370a4e57348b1855f010e117c62b56a5960e064c58282012d49377e9af84351bbd5c660998135063d3cc67989488ae1718e428386e0ae0b2c6c4e08b1e9daf3b5c46756fd8b9649faa93d0872a4e2472b78d6f111a55bee02f95ceade3216446a45fb85e217ea100c201161d0ab6156838eadd30b5c52e56d9811212fab66c5130dde3b045078e2312b63ed4616910d1b8a0b7c203906ead930b5c5034dfb8c0e37ec30656ad947638e2b50c25107195a7e45286411aee233c6638ed7025e40644e5430d861a29b2b4ec2430f8d422e51b89b521162722b4ac009011508063d68200ad1338541798882acff149c2af567d95d60b5c56a567595de0b5c56c566b925a279c1f352f985da4be2b2fc62d0fce22d2b28c3ab03920b9418e51378fd244dab23caef1cbe2b62b1dc1350dcd4e8617293a1005108061008b0aa8eb0bcca3a4def80422ecc4fe8deeac672084215874a9bdf2e5c27c8deeac63444c578562f898a1d2ab09d09f11a943663318b03153e19bc86c8afeabff077c41192d4ab5b2c7c204967d2b1b129c38d55878c7212fa633cc85146e1f9c633940aa927129445a52b7874a4ada8abc5270b86455a717c771080638bc13d530184f24c027dfc8ad1f7d3a26319918f1171274620487e70e3508061008b068bff13348d242018bfe064c3b8949304022ae21e4d549110221ec7444201902e40cc4e88347153e0f2446e8e9b1522076c1008ec112624c6c38f8aff0806500c83f8afc8793198c1e488870b2638dc57f94030cde2bf4ae68b02879329b45398a6b148a310c1e48dc4aa9328dc64292ca93a3205c444953d20aa29b45398a6b148a310c1e4cdd3183e205c0a984d1129e077c017895113a2278c1e483e72a9227221f3c4d10ae60f9c216554985be0dbc83783e517d9524e0c98b04a88f12ec13d45ff8bfe2c1a982c90f11ad4ba60ab812b02f94ae628685b70dc147be6e984d11b8a22245368a6b146e26d46218ca91b5e307c0a9829d142a28f60178ead25d117fe40b85ff03261dc4b648663147a149c3208f1118f22164044855f20d7272c2e5901a947b403c5398a451b8a29ac6218c1f102e5b246e98a6d129e26d451b8fe7206617645828ad1053a054c2688ca9147a2aec4a6802f1b5e366c4c9806f2426078a51ecca9053a134405f9187036a28f27aac637249133f64ec840a99df1f4c51b8c8519523edc9478d8b1b56128c09482fd1eaa18d2664c1b5251d17fe2ff8b0c947b25b438f87d5133e27541ee8cef09022fb22ffca3d0ee2064c8078a6b188629cc5228a6d190a33f41e18b07102e37146e996c903b6109c331906b199221ec50096c70c2617fa664c6630a4e33247449574a0d716c4add4e89929e32146c5954917e933262938c690a1a170c31b9249288e21640ab812b011205f423680d70ac128f60c98a3d2bce2c1455c868515a128f60c98771201e29b451b8b07199228f44568b052ca24a3a664cc85146e0b5417590011402584c29e8ae8947b1dc40c9900f14da32145398a45160e37140ed88172d92253c67e83c3206628f419a833d06c202acad695751b561f4c9824a3d83261dc48078b0714e6291467e83c30a1a332451e8dc51ba6076c2138335067a0d8406991ee999314b42db868723b6220c664858906c238541fd80b308725b0a51ec1930ee2100c13d8a3d20d6216430986632be5064e58781931615) (ReplayFast.packedGroup 6 0xf9e4e58a5f0642070ca04427b80c209ec1f3869f0d4233be01b83d524110f9e03083e704f622a49488cef1d0909ee1f38061115209ec34592911c6d09ee1f380610ee209ec7469218a88f20b48dbc3d511ed3a36454859316d65a1c296869b26ba162a13dc27b161938de47a8cefa3ba3126416936e84f701841f394470ee21eb46248887111247bc13d900e98933a34331806107ce511c2938539206620f445485d914da29d451b8c85129e28c45008cef0c265bf46248b050c26149c3b88e2f1c6e159c23b95329d1b01841f394470ee246dc44388891d1a47bc13dcc49067e09ec25d808527ae20028dbca6d190a280430985272b4646daa23c52711521a6c8ee91cf0b625aa28e7c69b02ca30421f3c0610ee2240448483e70d36473c972cb6b24333ffc44351cf80c20f9c34d890110b2022448491ef14da32148e78b0ca3df1dc44438c490f5a41fc80751cf8a4e14e403083e70d36198c42c8089121240cc41e88a90ee21764500861319de272cb06907f2a66221c23b8a6d14ea28dc4a78a31160a38de57387d31f6e4a3c6d58bf50f8a128c13783a1160e2c0c54f8249103237ba677d0330ee21eb48078a6d160a473c6778ace87cf018448089091c6e0f9c7ffca6d190a2c347fcca0128f22bf49e98b029c6f47bc7fc806110b202244548c1d1af2099c7ff810c87cf24243b8888707ce164c71b8b6aa3df018448086131ff25adc42c8089121222a43b888870b265834b438439272e47727fcc0611202216404489091d1a29b46428ff9236e2c34500971728f2473e3e98cfca36f22a46bc89cb2bae3ffe0b091dc9ff33214309969a9d1b1dc43d6900e99fb579c45b4c1d804656821f3c3e7110d0296052800e97d3291452c881125aa0a44421417382e6426a50bc067170501860308b0e8327190429388a511a6233c1d7909f097612c4a9989ca80c3064c0308b0492d327bc4d548cd8f963a6c65890a715220a441608ec11406269c97690871b1d01860308b0a84131bbc104429785ae36f48158a5d14aa27fc42086b71b1d08266058b830e3508062898dbc80c323347fc820103261dc42ec80610f9208245ab8add15560d144448a6d14e629ac51b894f14b2310c81983110e36367c42191fd1a12237c24e84c9052646944ea896884131dc40c982010f625a947fc88cd00c20a5c3e488a50bb20c4450b8cfd17d208242938c1d1b8e164c2a7c5631a1659fa104ce8d062207f45398a6b0a9e2964621884104121adc6584be98ee20c4450b88a517d2473c293901908c63d8680d856299fb1dc410081932d4a3fe446687b100c20a5c1888a170f9207f43598b0919fa153e5368a730a9e28dc52c8a45003a302c421884113ea33840d78291098a13dc4fb898d03c5285e37788a5142e46dc2e1916322ae342e80d90188a9f20345368a73146e29645228c0b281621044fa81b7093a13148a642978f9207f42ec86130c8218ec1048add15562c64a3d8a6d14ea314c4da896f0a9d0826bac831115be2b648268ad3110e29b45398a6b146e253c7b08a59148a310c6d791fd108627d46798c1f231a469414989d512d901864668ff92d4a22940c982010ee21764044903306220a5c0308b5715ba2aac1a287cb111249046cf8ded20aa29b460e849d098e06bc4a7851123fa27248d283df05b63ffa030c311114a08248db91cf00c2272c04e901b189235e444386631a153a366e383e7ae6e0f9c550406192323a3403051cf86222ab45f48345013a563c82a51b795be413450b88870a4e3072104c311114a455c50b970b072e018667e8be914da29cc5358c53136a291462189f519c22a7c1a291cf00c22bf410484071a124864ae44cfd91120d1454f4be9862247bc58d4a1795be2b4c54d87cb0b4a355444381a914da29cc60e894f148a21f444085330a6a2fe4670800f04862fa214bc201032640cc4668ff92d4a22943d887710c261904322863b160e0c440fe91b72e36511c14b8b1515422ba41a297370f960b5c9209401142e367c97283e1138e127467e544795b22b4c71a8a6d14e629ac5228c4313ea511c67051b7a86a5c8a14bc29728f60f9e71a8aa6852f29b45398a6b146e314c4da894f148a310c4fa8ce107ce2a9c2d087cb1b4a2fe46588c1f22124bb42038297236d47be556834528f629cc82a8a4523dd5d66584975f2eb229b2bafcdc72ebb5cdc54f5759936a29cc5358a45188627d454f8afd07cf0d140368e1d242643dc68489e107cd5cde2d385a516295c8e48c88d08a9f2aac1a286130c822ef431d8b1904be2d0cb9b806d1c3a484c2a790f7210e102449e8d9b002a05c40625447a88e2b645698ea31c695c6e56f8aad168a2c6c57a8c35068a169403682d714da1c64845820718a6145c28c81af036e0e6c4928b83128a189c2a7566b8a5a182c60880552451511e2688ad9159e19d48a8966b2e45413656c85a715353cb65678345153936f6815904c983b29b4535894f188647f468484771b7923365858b070402511c48c8f2d0ee2064c3d88ff91612005cb5288a52e361f2446682891e2a0ee40148be30976249c9a88b0315fa38d45358c1d188616fcbad571b8402511c48c81930f623fe458480172d4a22943e59759119d58262e5855ea88f2c1c1008b09288e02248ab96089e5b2c1c10081930f625a947fc971b1232))))) (q (q (q (ReplayFast.packedGroup 6 0x2b6c56e81b9181505be5de88cb2e9d0556586822f02aa09ec9c580611a1e2f448a188a902de14d42968533110245cc9b18a6d190a5a64309922526825b0cb7b975f869e02d2912c53511021394a3b8609038e55420b7d14322e622a41718eb126c61c0c5368c852d3205bc30984e5244a5d66504848a97a3343c117827b2716494c030877115ce3f9c807975914da21f46428bd1274e33f2bacd1731152403c5368c851a5a33f430987c90c0e182c272934126765cdeb8588830e7a0bb475a802303a15c2e43f87030e0a543a687c22f02aa09ec9c58061115223f48a18d0f2a164d8c1ea8a6d190a253cb4c861316121f34583803716da11dcbaf50e5abba22da687d2530ee22b9c687887d2bce3f9c8078a6d190a2f448724d0f8ee22b9c45488fd0786579c8078a6d190a343c872cd1515bd343e16b8c85136234b48728d0eab875544b79860909ca20daad4c4e909ca56a29ffc7cd16d94f260bd86e2a7331bdcb745375915213a49e44155a6ea09ec03088a902aa246c9cc4fbd8c26565cb7786070f9a3ef2757c0551d5e1844257860a82ab09ec9c59375100608bc929806111521dc401984df09d213949e3815516d64b944438a6d14e629ac5228d1f2b862d845ad8af916922c7c5658b2f1c86338c37b85132a6a44d40ed89c92dd20b5416f8ae321460d3c33893ff0671570e4a78c8509ca00cc4019253115205bcae1851128ee5c2cacb97172dde345437b90010f9a2a22b85c8b50f921cf40e38d2cab8722a4ad6860682df21f443f87290c22181caeb861311720e5c1918d2c82ab494c3b88527290a1844309864301d6575c08685650072164c2e5888714da29cc53a8931190a291451895ad16c22d6c5a48acb165e2ac472186f72a6a44d485186711142025c0b78154ab5b184cb4c538b8f4e08ba972c5d7289d3ef623b8b6c9d1b10e4b434b6d8dee3ef24cac73d25ca0a2a117c27b00c222a43b887b103fa08bc5b68e8d27162d6c5a986ef2b863824b0c8a6d14e628dc4a795ad1329570e45488f4a7170184454827b045e2db43d895c31c124e2c9cc4e559caa4b529c5c8a91d1a1dc401984df09d213943fc95f701124e2c4438a6d190a22d4309928d195e57ce0958dfaab870184454822f11e93a3631b8c692be64a340ab970a96db08bc13d87b103fa018445487711d1a2d845ad8b5316922db4b0e8a6d14e628dc4a78a592b86200c8558995932a4e62704c8a91c1223e24cacb530dde291440192d516c2176426095f72ba22fa497687bf03c626548d24b6d9d1a2d6c5a986ef04f608bc03088a90ee24dd45b6939991f20ad49b74b6d9006149c5a48af916a62d8445485d9006613049cf84e5165e57dc30886070b3604c40868613110e00e45b68a6d14e6253c52c87bf0f8242ac8d283df27314dd613d95c300c13a3611780610ee24dd474688872e3729b46428ff8a6eb018413d822f115223e447a93410a4e22a427286110c0e38ecb394e09856a22a429691cf17e24f2401b422f961a0184b8d8e09045e09ec3d887712bee4dd4443877100c209ec3d8937511120cfc2c99033160e22a4b9b88fd100620dc15482b32eb25a1c7af57598ee2109c22d874b046e29040d48a37161232d458257378ee2164c7af806107aa5cda9bad033160e22a45368c852c365a6423b86132e5a181c304888126ea4d0441b80312dbd4dd6a85937511f95cde2968d690b155c8e0ad816501cd5aee582962b916a1f74584496992d20b02a29cb57169a5bbca294e0984f61fe404491572e35377e31f86430a4e16c45e4c8a91822377cb43422f84f61ec40fe87710bb2130481987f92bee0224b5d971b0a025c8c5e4880309d24e2c4438a6d14e628dc4a78a45045e2d845ad8b532ba2248c5fc8be92b5a47f48d2818d03c626564ca89f0845f5aec3b8827b0f621fe4044971b0a020184b918bc909ca23b401a803311523824bac962b1bf621f4440802304b208ba5e4c06104f65c6cb9185012d761fe404495f720661ec43b88bc91c125cdcbafc501006622a42768caf1bf6115c09586e297932d845ad8b532c3220145368a73129e29148fe8e4308ee2f22bacc5012bee40cc70486072e6f11dc270938b110e29b4b0d8b06a717164c9c59700ac37253c3df9537900a2c22704c6130db228045418e231262221ca9b961b2e02390c00b8e08ae4714b421c8f8aae3709ec48d556daada2d82b5dc27b0ff2022401987b100c222a4293971b11fa139430386110c863ad4b5d571b915200ccb8588ed1da95c2e293863718d2170caeb8560ad53009425e8dfaad4b2c7c5978e7915c509ee3cf827aad3722a41e9800f28eb14d4a3a55a3825e0efaad0c4af0c21489643e8729244a182a6bccd7913960584aeb54859af2575c4e552e58e0a097290ccbbd0fe63fba82dca37190a253c82d4f5592123d5213dc27b161547be4168036a34f2c7c2cb8b2e9eab1a2c7aa485f879e521213dc061234e1a8434f885f04f63b9c01b51a780c222a413d83cf23b9416e6c58fb71b561f4c94784a3072e04a4137838d1b36090c4f487c1234e1f1271bc5f120b5217e0308e370d362404484877125ca018471b88ef0d36240442c808910be242413d91ef14da32145828b0d05d61a8434f88a91b56362c1cb8613071e2ebc3008103097e00a412880369c6f0184429948d04f5) (ReplayFast.packedGroup 6 0x1e8c604568182623ad2b02cc171336076c1e18603124555e61739326981305543d7957916a61bbcae18b6118123cc45b4880d0a5a05543b885bd2bee16242139355148228dc38e81a9278b0d449e2557998125814798c1550f5e22a429681550b7a30442c48f31142e10e421a935d112659acbac9578acd75b3c52f562b84fe0a041914c0998122c32652c90719493026b1595c30ff202246049605ac0a2c12604c155115217e448388f522e64d045f884df09ca59ac1ad8c0905c6519c44196810c0d59ae69785cf289d58160aa87712c0a2c3a78fcf1f1169554eaa98afaac5758ac586565985c60d449cb899b14465b0c0ca80a7262d58ae58295c302aa57dc81987711ff22a0c760871d03520d441718d47063a017c1cb88bd15fa2c0cb158afe917b2cac58d88bd168958ae31485952c562a0c7608a03196a37c46d9c1a91b65554eaa98af4ac0b0d441e455c38f520552701c5d31c0555c60ca800e937326e455e5463902e5b1a1e4c81705c60f245208a8f1b8a307c0ed83c314454f164dd9316a6d7567c5aa52e58b2e2c6a69cc5971a72464a912c5270c823c42529c8a911ea294c47c4bb78fea19144674a53a6ea4d0250bc607278a18420aac15516151cce0378a168e632924529422f8c524daa0aac27b00c2055411a822f24a61ccc43e873122e651dc6868bbd176e48940e396f3106d34363fb81c50e791cc6399852d0a4e220443e815500c209ec11a822f24a622a48d18bb71a1a518cae18c930e621fd446495710646182476d8081269a138497255c38a6a14cc43e87270e79518e29a853328c534365de88c71793073c39e4bb780c21ccc293827b02aa08d42968b6b0a221dc44438a6b15ce2c1c37b8995add22b42399c15500c209ec11a822f11522edc8b987331e2231e430388ed09ca4cec4ca8bc92e1204bc6864bc985c655c24cac27b176e45cc03088a90e66181c272933b08ee055411a822f1e2223b463c95c324a626143b8900f14da29ac4a78bc92e6e1f24573899527332d5cae0939915bd2f26454860708ee45ccb3588d50f922c244cacb6d160d1cce0aa8645177a09ec5db917300c208d411788a90e663ac417181cf076a1c0c19191e12bae1842399c0611152055413d8235045e494c5db9173130a570c3228647177a1fdc5e48fe70e66220c16a8aff160e596457e47338ee2570c03088a902aa09ec11a822f24a62edc8b989850c8a191c5de825f0fee2f245b5959d14e6291452c8a6d1362314c30988030e061ca48f0861101d6043401c8733132a0ad4159970a932b1c1416881fb132a5c2c1cb83c32ec91cce5798af5156e2bbc5748acf15d65a34bb98e43226a447403787329793494c454877126ea30445e480ab0b26115c87f960511061cf47f3959d05aa06a453689b52ecf2bf45688e29153d55c646a8c930e6255c2745cc9311aa1cf414283b8976f570c0aa8e8b18f203ac030827b046a08bc5db8b731152181c3b897672ed623f476183c3200e2f74441872511aa48a402a803724de120c19f909f111e29b44d8872511aa0e5c573976586ee5d8e16b8ad0ab8701840aa827b046a1e9c1175571825a0c8a8e7c1cd0be53a2e13d815500c208d411792530f4e2ef43fb864711525d9cbb58e85006e0b44465958d132a401c7454bb780c208d445491cf2ae2181c5db8c10aae301848e782351152191c608935f0c222ede79788a92ed602c41988ec317ba003a4c2c641290908d645489030c7641ac8b982350a6a379447c92292ae24d0211ac63b12063c42117c27b0f6205540308771046a14d429685270a662204288887d045e26144019173176e51dc0df95c2aae313943044bb796d6221c536894f14d640cc57396e92ef62b6c0078bf9253a07a45db49858a222204293852d0a6a08bc299898528c75dac007834d110221f40df81e928c526165b5888714da253c454976f15ce182423b9769110e29ac81996e8845f07f43098bbd0c8e097c11781c9076a55c2117cb6b1ffa221c5368c5314d640ccbb1822f2dd24d5a11ac27b046a45cc40187b102aa0184454898518f2181c2729341106e5d94ad397092eda3ad2bb2c8a90c0e11dc63c877118224d7c012848b086a5a1c2c9888714da253c58491fd1609261611a880304f61ec40fe815500c21dc43098641177a097cbbc8b6b1ffa5dd4117c88714e629145368a3714d640cc573977b2eca2b6c56e8ad325aa101c94e87cb030e08bca938984aecb221c5368c532ec95deeae096e915bd5de63238645177a38249ba88c7119620dc5e482af0552164c14581a92eef2c2494e8b04aeeb0ed4ba7577395d256d42a4423584f6055403088a9046a5dbc63c5771a82a2bfabb7d7671c7648a4086976d9e2a235211ac15500c222a411a88c711e908d613d80612ed608d2bb2cb09160a5d9457e576b87aa546a11ac27b00c208d4bb38036aed32b6c9ab91fd15bd473e8e78f2eaecf0f5ca8d423582aa191c03088a92b1a08d2bb2d76115fd5d8e5788af515d22b3c5759761a2da4a72ac6c0330016121c0868610846b1dc413d87b102aa018474288cb006602243238bbd1152401c4418e150e1604340d2819b0c220a2c23b934d09c208d4236938b8b26221c536894f160e2c24582880523f94d8e142812f005141ae31d890323463c42687d06b2cfd2f46251958c845f)) (q (ReplayFast.packedGroup 6 0x245c4549769942e3abc76c848b27e25602bb2c7290b7a055444c8905161a5cdc39485d913760d5428ecb0f0a3a00ac5748aef2d52168c54f57378e523d449b656a9960e2c0c58786292cee2a1453e8a87149e310c51890cb224e19d437b881715a22b9c62188df2dd20f1428b8b972b47275487b824b1b4556062588736aaab0734b864dbf8a3e36fa934c1c724d14ce62139338a8c707349ddccb7264f1cec20a9488a55b12e439b51e38cde309a394c72902aa478c1a892aca3c72b9c99381550e52478c5688b0f04160d5495652b58ba64ad2993d5a30e51478e39481551f7b24448bd4e0984fe21b2394cb0d160e05547048fbd02aa4db43948e0915fa0d44171923b26c64c9c43b91e316054c9e9dd860aa3c718a4aab8aff161e144c95194629f7b17541ae889e9c132b9c57e8b030c521bdc7044c4986ba0a6a394cae7189222a49b68155264e579c57e93131f7a21f428888a902aa56045418a0323c6100c39d8737050e1ffc25884bd2d52579439451e3aaae55548f18c9a9f7b579cac08a85149e3ef456882d70dee3042993c8a906a20b8c14d932726c648ecb9b5759add229f2b9bc60b0c2238cc257866127b21ffc09d831f10fe0ba4b2a8736ae231c0c39b570b8a5a16e42c5937d1152241c9ae55a3920e173cb88536d960e4db42e795a302aa5c44483970b113d5c460aa8898ad93109c277846aab474db448881551132173c9b65523962e2b4c58d8a7915754db6586936d06a2055444f85d526da568c0aa88a918a20b8c91d952326c64eee3088e33095e4f649dd8660a6db5c449b695a311520554b64852d26964d3cb6485bd2e5751cc23a56c996062bf41ab8629067e2b9c5688aff153e579cb64536d82aa31445818b072e224db4b888afd0c5259dc5418a031d825cac439976315ea2bac5788acf0b2a32d41808548ae5718a46085711ab463126454890511f24a446248beeae170d441aa9540ae0b2d245a08b432e562d2ab05d705162d568ead183511e25568eb0595a316962d245a194631a523fe2b39d02b151d568e583815518a2568a9b1d605063e0c845049362ac17055462855a3961a568c3148afcab47280453e8c4328c62c3aa91c2e30c16220cb029523063e5ce40e495a2a4770b8c29a8533247655c47785605809e04b404555c38eee4a3a5e9c2d510e62f4c18f4e0995a20b5c7044f1395ce0d548894e09961a3046b3b8a8312b6225e2898afe86cb12f425a886c82ab05541b288a5112e149c78986411122158c7ae855e912f05543d181550f5e30441b28155172a23fcae188a511f20f5c68e8bf100324d0427284df25321914b6696730c2214ccb058e09112e11b2958c2d7160a256455c4e0995ce0d940aa8c11172a200c45288ff2562570c68e88f92682139494c86452d9a40cc70487712c0a2c1ab6ac7cb15b55b3671d9552ac0b59cc30885112476076c3a68a4120562b42ac5cd670a665632aa9c00b0a6a478430852b198220d94452815511fe23e45ca8e2f2682139494c8645251a427cb86836502aa304447f8e2f172a229447c934109ca4a649468d2f06a24c5a94cc8a511fe23e44678f1525614a364528645177a427c14388d08c1b04bc09a8edb0c1a13643734c1182aa1e8c6085167816249ba86cc8a5220a2edc84f47258f4a494c45283510e4a14d4299800f05c6071c993949d253202046494c1182aa1ebcaa990d902aa0d944528c112b16243431d8de5251a459c4674c11914a3042ac5d58b107a2bc456d820b16a9562eac58afb15ca2b3487595b185ae2562ac5c51d22262bac55b8aef2b164582aa9c1550f5e43640aa87a92c914f167558546a1b3436458352c1914a243431d8de5119e427c25884b72e225aa286cc1550f5e4362958d5e51bf530462968c110b7a285c2c483f709c2122c012864526be31e286cc15506ca329c96090d925614b06171815506a20d94452852d1e564f146088a1703360ffcb3550d98ee2554c05b8b0f15fe2bf458190d923661654b028a9101264b02aa9cae72aae2c3c5828aff15fa2ae454f91b30f965b3454852b182aa0d945848e2f914a242ca988bbd28ad1c963d283510e4a3ac21b2c365160d377e1e192b086cb05543d183648a3b444c567436582aa5b5429383650b66554cad8939f1bbe157a1b2cb0d160a570c1b296d52e162c2457381550fba1bbc3d785c90a4e14e43b88cfd15fe2a0c5428ec11c462fa465a8e2f0e36157c3098ad105ae38e40d7895b1582147428f8929000e264c4ee81e308161d4424e85730ade4272b85d1572e131fe404456d5aaa60d94ae196a5115205542968c110b7a02c40598589087210d49ae8037001e224c1ea9016ad4b2c345828afd16122b9c3ee8cfd15062bfc37785132ec6256aaa9c1550f5e570c1b29541ac9259a4aa99541161d5926b6a8b62aa832704aa04f3196c220345b44c09ad4a2ac2355c7050d55288e0e7952327ae1cf2394d17311f90d96604852702aa0d441718a2324a61e9460e872506ca5024014925d04ce157c2e683bf063a071c937800f090a5cfa392c7290e4a4a62511c2e302aa0d4460485272b8659244548f3111061fe470a8089183a5b1c38581a10336305c5118d4707ae021405a56c785c622a4441958d07fe4e5c50b899aac931fe4044968d0b925922b46c5270c6e17142af4c0982aa) (q (ReplayFast.packedGroup 6 0x304484092b1161a23fc87952b185ea5dfcb525081982233bc57e8b0d11fe4ac4882839715fe23fc16b8513153e31ac8408ab8a5632bfc47f8513161231ac958577f91fe3472677cae7182233bc17a8b0d2efb444c9b0c90b24e933be4668c110d421a7c6778b0ca1034d848404f6992161e747b48898aef71ea42ea8ef6982330445734209a2120822bbcc4b70a1d5dce45497718d3e1a844829447006d304616b88b105ea2bf4bb896a718215dc6289958b16053e4e2e8850d1f2501be037862b0a915dbe802976917664264bb5c06f0a915da63f081b71815250e40f8942a4cb44e493254b3816652caa15c8ab2855508e004942294a32434528523b8a5a48ea8b3c00922cd5af632096bca9b30f54a6c57658d6600aaa83c1692a0d4ee63cf93b88ea71e343a95565915a5592baac8ad28e9528e41894a2a94320c4a50540d86b250329e3c8a9278d146616d8518a75f0bbc9d75531921e54c4780945682e716540b94f3f90fe3cfa269c59b09a524be011892eadcf57f4b734c9baaae326aa11d42302255d164558ed4817f236405f4a518b8a2942690c42b1a41459e17791669a1f19046874be98ee62fa23dec2e50f79569e01895a6ad7b5af4b3f50358a4a40d2a6cc83129b1569638495a4aa0f00c4a8353ef804e4fba91ec77525cd38de2ca923c998b0b9466247538b961d4a025c2f5009531f637d8c7c90bf22ac42f45ef8bde38da5cdd477173557fe3bb95fe943722a450d4dcb915a372a49ac02712693d762ae8f5cac4305a4b1056f78a665bdaa9ac2ed2e8951261789448a9a710e4a69551d8dee54d2a06c5252a394dce30a9372a78f1a6c9e353fb879e4fea538c7932819254e16b8a708a3314644a9503b914a40ea874c1f921d15d361a7974ca74322b49d0529191524a425efc8a717bd5b4e16b96d2acdf59bc954559585ce5652a2ec69728b95076295941c9bd31c246f457378a4a4e7a67ac70119e95c9e3ba888caa3f15aca8f55038d22540a9f2c4bd27c94eb638293aca66714ac99953cf914a4f3a830c8a720c134363828d0ca0d71a2c835567f8c8259fa5dbc8a5176d17fe24b85fe851f22b414756f390fa5bca852c8a521495276173949ca5ff229c97f51a5892e4692161c701058548fe2c2923ea4b70a2492d570b9766366c5cb8c7d1239562e16b8629228e397a85ed11d08193c4e037862b232531f640881e10e99294e4078b96919b0a5c5854729a28e59da306c8fd066e20b4415972e86535dc4585420196062bfc3378200852f0a5c0aa8f12852f233439482970c1a14b463c90bd00aa4fc479583291ea1183614b88cd0e5218344868c7d02aa562c5298ae6ab1722941a882e3247631e43038eb12c0a4d346a3831f039a1cb484f975524c1294e57f860d0e5224345298afd2b1659a637b8b06ab17144c8d9967315a1294e5298b0ea8cf23247be909ea3c7581463c4297919a1ca4452829723c614b463c86072c0a0d4417197391a8e3cac0df83ff0e15478e14b88cd0e5222941a882e3247631e430388832c0a0ffc385819b06410a5e466872918fa229414b852d18f2181c96b802326be42f214bca530e5218344868b052066233463e88a52e862c3c188835528ce31e43038e3b25ae008c9af810d02c20cdc16a91e316121f2c14b51e395e62bbc57595b523c50a5e5878afd16122c1c5818a9f15a22bfc3b98513052d4b5e96088d5025e0ee2960c4b10ff92336394860d02aa2334960816f86ba232c5de816f05c6227c18e831f0386033493752c1919a183439488c711962ef44868c7d114a055496081cf0e721cfc43e887f2b120c741918019112a5814308934d1db2138423952c1919a1834394815525ae232c32388a51ab70d44171923b11060c7c70a808a919b233498988cd0c1a1ca44638bbd0c26243452988a502aa4b042968d5b038a37062de858b1b821622960cae715a22bf4aab82d72226072c39c873f0dda100c44b93c4919b05544668f1386ae346a466c7290c1a2434529974314a61ca4306890d177a097c3098c7d02aa07f41aa889f0b7a2c1457e8b0f16122b445818a9f15fe19bc58387731199356e29687390e0616f42c5858908725da2306ca530e52055430692f71e26226a306c8a50c764b046f288cf05123bec30683b898fb1ca4717890b114a31f431d8de5119e3bec6638135025e1b9c2828eda98fb1ca4485815511323da463e8d5a9ed3242c45291050fd6233c7b48bbca53311744364d5b94a61ca4485815511360cfc81192751c5e22946ad86130c8a191c5de8cc711a20e5c14088651f2a20ecb668031056a0acc05a833d05aa444c5748aeb159e281c54e4f6985020a14436845d1dc9356e48588a5119e3c444698cc70fe214cc097889b084a182476d8d5b09c21364118846e94a71ca40aa88ff11360d4439488ff114a23e45ca83d717e2055444d9473204659a4529934109be11bc2019299220a0e5c57f8ae711fe226c19f8afd15a20b5c7b48a9ea5332e5427288a52532191cac556698e522e5447f88a511f20ad4948936ea6db0c1c9b0d6e913651ca60aa872926da16e444f83510e5205549b685b9113e0cfc44c89112e1626ec1aa96692e4e2b9457d82d716422b9457d8ab32cba4d829b6d73706a24db2b54d6a915f94db6394852d26da05542de88990b16162421c84352eca) (ReplayFast.packedGroup 6 0xc44337891f91ba2a3c6428dbb161905be0b78d01110a08641d795950cb624d417288ad06a23e8c18e831f0a2248ec0e18197032a2ef49d092730726305c97f84b10786510c2fe8093019a12dc57e889f09da40543b884270af628445078a451522247c5ae8e4316c5247e18897972aea4d54ac8416f926a34044428219115a05bc48b891f05ca0d449378a5f1a5e341c9029301140b0c6c1c9491f922e4bc20b7c9351e8e221410c8d0105ca5a6c70a83af115a247c0819125260249cc1e18afd03a60a1c97f861311a206a443e835124de5ce46ad809300be05bc3b890151786563c6f889ff140a2f14bcc8b5d16aa1f2c6055799988657227a3c9352d361c2c44282191a020ebc17288ad06b6562418f81c9177a1ef4ab28f472c095a6e44282191a0224d4b4d9794af2f0c44472491f85ca1ef41c9802700464c0448f579585ca22b41a88e6f24de14ccb35569b910a08641d782e5115a0d6cac4831f03921ef41af9604ab6b56d458c56698d425a6a5dcc02517713d3e39c873b0976247c5dcc0230ffd24d644282191a022ee417288ad06a20f3c98f899b2cd21c0c38293f12d9e042c49a8f4f072959a6680888504320d444568e6f262648ea5dccd01177259a2bc9c023039e2ff2bc8d26b115a00a408187bcaf1f1fb478e576f9c1a2a3a5dcc79d110a086417288ad06a249a4b1a887d0e065dbcbc781cd039e1cb400c926f240a4fc43de8bb924d63f0c284846eaf1f49b43f6841f1dc95dbe3ce835124d258d438182e52f1e0734bb7926eaf1f1e741a892692b9e5e3603b800eacd3221410c8d010446245cb34578385ca49ac936831f039e02040144223875e0b9445683510e4a49a418e82231926040c66255378e7a022439c4d019a022bfa9cad313154534066808b069c2f442470b8d1da2565e0a680c8850432340468e8fb92a6d347640b8b0e9a032bf4680888504324e545418a911606347458686291b9e2c3c7dc96989a3b2c0c7b48d1d16123744587578b9b6e095abc4c2eb06694e5657e8d01110a08645018a0f15a24c4c58185950a261c3454f8e791faa18a45868d1d161e19bc87d912b272a0b6461353959cf23f5404a9394af0f4c4c54f46f988521be2bc2d31315355e0e16c902eaedf028c9f853958c4e40ba8b6c6a122970f4c47c4df7915a37da80fd3132aad37de73783552729347647f9105176f2edca1a4d0195a22c1457e914b1a3a2c1c57f8b0f16062c24188866f1bee2ae468087730b2a19bc37785131d4e10a42158ec11406283c7119769203e5dbc03790fb2bfe44d44a28b97013224926fbcaff160e452c5848afd160634745878885043237dc8b657818c5605c60b886be9bef283c71190fb19c2024c0ed8df6a2db2a446e84ec9946e314cbb74df785d637da68ecb0515a23b24442821911fe452c4568b0716121dcc402916d1572458451a8c0f25aa076c17583cf1a3a48dcb05ce15215145b647f8c6a979722b44678bcb11a13b265688b0d160a452c57e8b0716121f747648a832a9d3b263ee86ef1d82280c65a8ec915fe2c0c2ca862922d90d7e2ea835ea4331dcc377874b215610a4205514b910a0864456914b12164864927534385d60cdc9a1833ca2972c3457f8afd2c162c3c5828b07107a452abbec3571a371ea468d560b910a08647dcc8ad1f72241494893e92c155b2e6218cb0a297452c581560b920a3ee4afcd5f911f156d6b058b20a7772b449dd83510b9e34929ddcb0715a2329c9dd96cb2b695dceb1b8b04ab6b0a5c3458b0ea77724443d492f69a8318a46298c851a824cb2777c1cd0f4e4eea10ccb0b160e1bdc58382970cc6233410c8aeb159e56d45748aef1dde2bd4bb98fb115f63be4406899b01263afc87d577395de2ba42ca82970cc622a434f86a1006e0f54968899b0566024c47b857911fe283457c97172d4b3214b4c4eef86a22bac5748aef0b2a56d47178af92e2e5dcc7d88afb1df2266c04996a521f508664668afd15fe086477782971f623be4568899b1606024c28986630b2a15e45078a912ee333cc5874eef9dde5dc286cc3d5295d3bbe45488ff15a231ac86c82e306a234bc98b923b251a220cb9c88d31c2a3bbabb8c2970d421a7c10c86632ee22cbc5a48ae3006e2d84289859507aa52bc968899b1596076c049877b2b7315e4adc8a10aee32bfc14b86a10d3e198c5688b0306a2144c3148595006e0f544cd80930af25a965068e0d98a632144e48e0d17a54a063d78c6b06aa227c47780370baa07b419d833505de02d210cc2972ee20864717977c84333ec477c866315a2266c0b3803709ba13ac586899b25a20b8c1a88aff0a26024c3d4889f0b2617542bc8d07141a065464281fb2d4a0864940577191525dc414b56a5aa9a22d2b39c1fb039a341ab34c7a325ed53ce8fe8daf090142061a994f2919b2c2c100d6690401225e3db95ec84032c1c5738201119a2434452863b119e243457e87c9112e173c16b8a5d146a31ac44c87a3160a354671c8ab8919b2334100868b0d121a343318afd15fe144c16b82f5161a297453e8cfd006e1f246a890812cb9354648887a90a1a3542100d66904022c1a958c3d5182133be73c8ab29823241441688f684032b9c6778afd182208027a3c5d5002e1ebc7ee86af02ce05747a35081ace633ca100cb0f161220341004c1199de)))) (q (q (ReplayFast.packedGroup 6 0x33dc17588ad019e37dc6bd80370d121404baa80b526860cf408192e903f63d2c1e086e303423da65f08e6e9bef5b8c5e540cf8b9e33dc17588ad1c064ad41ab890d066a0cdc6bd81fb006e3d2c051912903421a2428083971cde040c2fa8bc30dc6022406795f7160a2c3c2368311084e2c3445b8df715052ede06685cf0f462edc9899565003222647b48035006249ec369928c9ed34c4c0668bb7115a35ec7b4963f28e93da65db8d7b115a173c7b480b526865bdc97485f50bfa56be28086e29af71a346bd5565819a55062e78cf6a9573ba49de545397722f0a9ded65b1735340e1798d02976f18ec5db53a185ca22b470c838d0206042c98091249e833d04470537f867a4de69028394a6ab0a044365353859a09dc140838ca68f0a1c0eb524b915a4b4c925860aa64700c401a88ad055e4cec1ca838d26f208ea969d2a904aa0944ab2800ea51b22b4baa8f69016a5bda5dbc8ad121a2edc469516d9c621cdc2588028a2cf2aac55689c1155144a6175839504aa06749a192d32f113e96bb98b069ed33f6c9c48e6e9c631cec14387369af7042445682eb079a0e546db9755071e1eecab2800f033a58b4968802507812f2e456890d0c7637945e583b3286a12dc5f186e70dc257f42e9817c819b033429680910d3622a414b85bd2d0e162c21c843526ba23fc482934f1af600dc1e88f2f2eaa4cec00782f11fb64d2c2de851d19ee4c7c00c8893218135ee8b98bce92fb12f43ff48bd83b23f2a28ec0ab06ae22f48284223859207b411f4091844614740668091052e1a7434c83511af6160c4be451d81220a5c33182230bb214747188f692baa3fe48948b0e9ed31eac1aa9167113d38c61118e310199147604882230bb23da47d295d5262614727d2c3551f4a459e2c996a9161944a68948a7c9fb71c1499142ad855a0e4a048c0cd0b7a088c3d4889f206e22b429682eb05720d44a3980911d565a2421c8435001e510c0d2838d1fb63e7c2c386072696122c25590c081230bac29687030e0a003c0488dc0940b21b443182a9059924d629688ad05ca220c49a835122ce4c5c0cd800f0e065ce49809605140940de4858bcb249e40563238cc69ca71fec39b44b388e611c4259850e992f0d747224725a8a62d6a111c223019a1c9448b8e530b7a333c5838c972a81394e392891718ca0332392c223019a14b44528e530b7a4054ba182e306a24c5c3928f2b22ce5ce40cd94aaa02b16f429680ab06ae391480a845b0b1935ee6bd8c168e4b0d44392889ea02b5d34055835722ce572a729c0cd1c5f16f467b4d7b99a6266a111c0cd0b7a088a48fc3551ca50b4e30893530c15088e11189170cb6033464b97052b6a31941698663161e57dc188891e85a70bac456852d2b76162c6e084390166510c01b825503e60e3416982b698cb0d546324223915a033429682232d1216f46bd4df79c464d545834d7b9af6088c32d80cd0a5a0bac9678cf71bee55cc1e58fdb0b0e2c3c06695730d32198c00c852d259e38bc755889317965de423684bb25053f6e7ed8fb983420cf2755c47107ea4cfa717c3cb113e5e243b881db2db538363e488c926fd37de29692cf05d622b4add83fb001e06840d2843928863efc1c682d385020b4a6efc2eb07964d1a301c6031ba535ee49a80cc9ab75b5456f4223844616f406642239ab61c14381887f044622b4066800f021635ec048c6990d3a00dc08588ad0a5a24d405883cb00ba0e3c09c80909b9f0d547d24d7b8a5a16242c58eaf09c218426adcd010199353e3238bbd1926072c39c4d018a5a4b3a5ebc28503b12f0e14483c0942302ac6a7493585d626ec1ab90510d32510a45eccd30671150e81b88b887933aac6c7422f87864ef2066c0cd15fd05be0e69588819b221410c8d0105ca24d40668e2f117a05bc58c8b15162e2c7c55d8fb90eee2c8465983512a922a3a0b7c0cd110a08647dc816e832322b48b6416f9a0203347178513117a24d4819888504320b941b1835102de2d0c5ae8b5b2dde1654508416f86a205bc0c88b4b16922b043bb83c92a92198c5478cb0832305bc81982f50b2a150c0c88629045e22d45418a03265a37c4203805f007e297c0c282e082df2d042ca816e942338345068a8f21f6377c66d48bd9a0224d4066835b0f56221410c82e51a3637dc70a8ef1037e0724007979108220fec284846f043a4b445eb8c168323144c5b495931fea309c6598a91151e283c4a790fb0aea1f04022842903220b822a1c16f0fa62c320b7c51320662d045aa8b5326d618a4bb78dce819b2bf46ad8935110a0864680816f14221fe417288ad06a20f3c98f899b0a860024006819d032a06846bd965911060e5493693170d3e120c2fa80cd291a227c26f96d88a873404442821902de0f3c4cd809306a24c7c0ed8d5b126a28443fc95f705ca22b452f966b2f2a07ec02f804d07fe0fd401882b3055602d4a468baf072a033433185f1072e49ac44f84bf0ee213bcb818543117a2d822a1c54317864054b4945438b2a150c5f28f1f1691405628995b89ab705bc680888504320d6c6ad8f47879e4be26adcd0102de221410c82e5115a0f3ca578d5b04ae09e4ad74d5b910a08641e7899b05ca22b41ca835f2409284617288ad075e23fc46888d31e2a2ef4946827d051e44920b7c93502de5c14ada8b0f2bee) (ReplayFast.packedGroup 6 0x4912adcc6af216e3d3aadac7dd16094916922828f045a033c87995b500623ec45e5912902ea42daadac0cf115a0a3c1168037021205a421b95a1ad62561ebc58394a48b033c147822d0d1a44a47a78037179605d4922533585520a943b446cd8d9a1b4c44c4bcb85560abc3b446c78d8e1b2c44c428f819e08b42759334845b033c11687090e0e21f41478a13001d0a3e1478bcb019e08b4384870710fa22b4007810b28ea4aa430884e509c21e5c3b6832b11361b6444f53a197c21eea116c0cf0f2e58d4067822d264707dc7854fbd8f2e033a677cb051fb23ed25ebcb2119de2cc2116c28f019e08b4393c7911f7908b606787972b0e0bc445680cf045a1c9c5e38031021220e41c9819d0ed11c9e1788195032e1da46e5838c845b033c147958721e6173c44f8009179622b4393822d24d60eb418a92630c72141c5e396e71db211d2116c009045a2f5c9d08bc6845b0bc40f593b310720aa47e58dcb045a4c8a393c28f0b9e00340048bcb019e1c9ca2987390e6e07142f584490f7604d43715587819e1e5c067947721e6284c9224f69a1922d52680c4490dc50a3e45680cf1a0240dc7b4887d0e124fd408592a914261844719803509060a3a509c8ad0216284c95455819f3e3b6c7cec0251f395596719828f8cc2095c09e828e9a0334044568f6910fa033c3848707001e042c30884e109ca4d3438092a91ace1e5ca9cc76d03e24f427b4d635019e34040fb8f68a843182417888ad0c8a2ef4a1a93e184a60e4a509d5a114254cc622c823aa2533d3c6698bf10ed1372e15a88389a03510c6804d458f7e588c46f4d019a0240dcbaa80cf0f224fd46a29037019e1e444568dcb05e235b401b81091b6e0e3c1ca819d2252009409e8edaa2534b441e04dcba06e5d540678791115a003c299933122520fdc6e586111052040c3b48661054a12f425a8866a66322b4303860b02123d3c1fb800ea25340dc71980cf0f2222b43b58767001e20a499d853304ae0424b518f9f07213da63cb8f0a9c4b10ec9e84d9189ca13846f44d01915a033c7128d910a5a3da4680975526964fd4894924b85e255ea894ce33001e42dc20084af0cc248cc99882569a03033c6c88f690a5a340422285bd0b1134063228d0114264fd27b4c8ad0a5a4aa49fa8e6e9b2322b40678d9110fe1c1c384800f021651d49548db7177936466c880350066389445680cf0f2e10ec6ab84df1ed244a4baa924b001a2fdc6b393d0a49751dc9a58b9aa25344a47b4cd91019e10ec45692a924965ac47b4800ea49700d401985331d86181a7b4c1f71bd23c5c19a84e5284136460678f692eaa4fd47b49755115a033c925879721e610dcb58800f11062fcc2fa8d911071492e7b49755122e22b40678797113643cc21b96b1001e220c5f988392de6492c9698103071a0c542f550f38ed61d9c15988389ed3033c7b487070e1243cc3229564a1e7033c38487072a713da64568f6927c2389445680cf25521e5c87988810a66003c5f9883925a65bcc1c683b124e607625f9c8ad0ed207d40ce8bf3006d5596509800eaa734aa400753e1a776033a9dec89f08b208fa879c8ad1106181c63c90f32d614eee1aa8fa0a51b2c5c5938b552aea2662879c3f702123d3e3b5933b0ecd389606787010572033c3c587011c4a5d547a78f0b03ee4ef27a7c0cf1c4a245c879928c8e4f1e2c38087271e9d4a36baa878b0e024a349d0d243256b00c441c4e25819e1e2c38088ad1c4a00cc01a8f0b22fa10eca1d84df256a44a49e892a9083e4ef4a1a8f4aa56b1c046a781eb2c4945f627284e10ecd44a64568f699ed22ef2712c0cf0f161c047128bbd1c622f8420a96b128c9389645682970206324c7128736852f182476d84ad2b01033e06780cd0d160a5c1e785f8972757dc81988bf17262c12873c61102160e1c9f888829e7f13947ed861102164fc4ad44d7ba40a0cda49ac3551bbd0806270846a819f03340678687052e16e49f0820118ea24d2100c0cd019e1a1c14b8bcb115a14b42dc858b26fa080421c84350cb65a2400782f1110606940d0953f006e0f2c681c2f1115a3efc1c68395050254e2100c8ad0a5a1a1c7ed8dc0819f033444280cf04024eea0bac8ad1a05033e06685cf02ea033a618cbc307192ede37b87c0819f559406780cd0b9e329c1a88d7b1a4a3cfc1e183cb28861a24280865b2bee2edc5868b0f06a20b94ae48a8f190a589c45a83970c260c7418f966f0dc655c461880c7182d3cfe06685cf06a2227c6928ca705ca0cd419b93a124d60eac31c8507258e341c19080a3018e45f434496c3082212143fc9586819f033479f91291b72033479f91290b9e33dc00c80cf07960f341e187a321ce2c3c00c95c9151e321495a88b50c2600dc344850108e61b8c27092e90c114ad65488a03274e00dc280847508061f3458d8b2b1faa2ab2873cb5b16d22d8401b8acb0a021dec23984270c053cfe06693131c0624346dc4df7ac6e2c1a5dbc50108663b0c87340cf976e22b406685cf19ee033c0188f3f003244a458783111bee582c05a4df7abee00c401a80cd0b9e0bac45696f7067a39bc0ed82ab25363aac3b88df6a25322b42e7890d0c76234c1d994350a0e315a79fc2eb115a380c95a8357121a1dc419a901703b60aaca3b8e6f2bee2c3c1888df7961a3cfc58340cf8b9e)) (q (ReplayFast.packedGroup 6 0x58fc5fa8b04ac7f2d848fe8b52a44b240c912563d99fa2b9ab1bc9012d3d5846b088aeea2a71f2c8a98886a94701fc86851d587a2475400744418e0e1102509cb510fa62d92207c1ef2071067e0da8ae0816302c452d87971152067c207882f281e0cac47e440f833e02c429385c90f2e2264a34890714b622a4509841305a6103c08394a3006d103e2e485270f2e0e24b12419f8162149c2e48797113223fca34840f120e296c454869f11d6284c2099637001e1c24abd819f0ed158de2e485270f2e296ca848a131eba158c3098403215251b468283570dda1c8c5868b051fb228e2509c5c90a4e157c31f850f2e55103e2e480b10f2e226448394690a4e22a4925840f142658d6417948c9427149c5099625ac9a149c2af863f001e143cae5c43708d5103e45485270162492c2e4879711321a7c35088ef006e54e4179810b0bde103aad9ca1709160b4c012935ea077224c044903b0ff14dfe0f7876ca3ab0bcc2f750d185ca59c41d5827907253d861fb8fa89e47241481f4ced8e0e220a5bfc82517dd26ee1ea92d8917f0f54a1f438985da55ea12ec25d2c790c3e187936483ab22a4a2f81d511fa0f5c9b28037061f3b0c6c8800e83ab517c417875b29c600da058c52711520c3c47f890503aa1a6c4dd85b3180a02c4059939f1b8251b49cb94b3006e49fc79792d1055e57dc7b090d129ea2ebc586861308060e5c45f8a831d8233ba0eac30f120a241c1c481d4962729e455c47299e4612ca1c4c5c91a4a1e8c2109473266e0e220ead46d0b920c3c48288ff0a4e22a40ea835706a21ca4201841316263d742b186130e462c348198b0514721dcc5834b13879e39bc175870b034a06849bf4751a40a0cf20eac30f120a23fc3fc946d0b92149c44f80890abe475434f86a111de17b401b95770e52075458647299152582c2e48527162653d20ead5f70b92227c3b8946d0a4e1fe4044855f0c2628045418e231d82405c14694090aca40cc5bf8079160a07541dd8b07001e33b457f83db066a21fc16a84010e52109c28f874b0ea24d5c9768e39178155de17585eea3ab22a40aa948d1cde4c7c0d091d4a7d30f5447e427584ea003a93fc2ed17b9385634f86a111de00dc0f6833b066a0bbc7d74b138a4e22a417183511106385458981a1001e0ffc93f81ed07ea30749f596c72e66181a93fc1fb0566475c9378faf11f92c4e1a882e3182e2c4c19a527d9d8232d22f2ca37190a49f42f2523782fe04cc09b85629e4320147904f619ec2009c29391732d9a4d9466594f49ec3149cad994091ec1439e29390e6a30301e42b24b7f8b9a149c93f808506ba5d2c2e6835d16fe022444f50e7aa66158a1c4c5270b92431c21093b70c7e4a6c287846a870f172463a430f8a4e22a41878033006a1a7c94888f911ea2fc426f84e50c0e1844a0493e921ce0e1c1bf8389110655dcae592370b9a460291bd01b246d572e1ad9650aaef48943fc82d10516066c0ea870b1a5e00642e48faaa7d30c3c34f95ca861f22a41879469106e4fa447a430fa8d222a418791b6a46f172491b430fa07a0c3a929d03b2cfd48de44c85271d0e15949299708861f149c45495772bfa48dc44185c9209e226444e87f9011253d41878564ac4748e41c85237915200c415a933b2aee23e434d887f246d57f629386410326234c81d92390acd55de45495772151494e293889924a61592aeac8a90d3e335aae5c155185d55de8278e14a95b07c41aa933d1e314fce48688989cdb45f41fb8f4e8bf352b452f428f8f921cdcafb4191915a08b414780330d420f4c08481910bf223fc36382f1071e0e54ac0819d25a11b1e08483d30d4200c401988ad2cd2561c29982e50c1656047198e6c851f08b445680cf051e0bac1e795770d8e002c08593f302ea0e3c34f941f006e23fca4d83511f3d55de1e7870903ee525c98f876911263732363cfbd045a033c363869f2a7200daab2c35d1d314ef61ad93bc97e71c2417880372bf620c45f955399062003c21b8fa8aa0b5c640bf53f3819e22b41169037001214d408592a9006e18444178483172a559281bc3d11e691b1e11688ad019e4fcc007844122523cd401b4441905e11043b3428f845a17e445680cf0d16241c66b95fa845b22b4067822d051e1c1c38486c7021205a4ad046c7aa721b1c81b80cf0f220a3c384870710fe08b4abb869927ea00dc1e59504aaef22b43578fb1001e139c26e84eb021659bc3b695871c6607c4166912124b6219a7cfcf9d1f3e55da755c70110fa10f42de8eab0b1a227c0698018aa73033c39386c7819e1e5c363544d97c6249a363c0cf045a1b1ca9c84e7289954e6067828f0e021c24383822d2b9600d426e84eb001e59bc6b39538ab97572c6698dcb0ed9572eae580370eda003c1558174ab97557c1578175001d1b1e067822d051e1b3436386890e121c1c43f88ad0b9e226444f890d001e00dc0858927055a41ec245847524c63e72ad0c0312b4156ee6b68036a89b10f43574e4f9c9e2372147c22d019e0a3c3c892452b7635b4a268036ab7722b4067822d051e541c3c89245225256ec0078037179605d2addc791248a002c01b95b910524cd448886cd10d5491627384eb0ecd0a3e11688ad019e0a3c92282f12af617f4add803102d220e43cb8bf2ab7700dc12a83950f2e44a2922c0cf0f2e) (q (ReplayFast.packedGroup 6 0x115c816927f001d35c66878b730c82184c0c984210d36149c2e5856500f24fc46b893b70ee21e9c8078a6d190a2c0c69696829ae310842e5856500f24fc49db87710f4e56745368c851a5a2c32687cb73079e55da5b9c1930842149c4548b7304ce4fc47584ca18e024c225b9c1930842272c2938b710b9622a480d860f08ee2dcc5ff8b0d160e2c243e693cd0dee586c5364bff8f1a5a7a5b9c8a90a4e064c21089cb16e2172c80d860f0d362dcc350869f0162429447788eb1a1e2ffc75a848b0e06220c5838b0927d635c40f68779100a1bdc0ed8fe71942223a75ac7f52f3935c6293842113962dc42e5901b0c1e21fc0288e8b2f2e3ebc011848b001a096c19d82b706c208cc113873a97ff1e346b08cf5032a2ffa687c6a10d3e00dc4548193214a23bc2108d0f0556272c6b882f3009a0cf26b8c52703262dc42e584211396406c91c8cbc9a1f05d46874bff8f1a1c0467a943b03de417253dd6131e2a1ff475a96bc91e70f5419e419383261ca60588b0a83271a8434f8193006d15865d48bff2349064e05888a91ae223ac0c988f30d421a7c34d852710622dbc2b087290806104c20e907b20d2183c3098a7b26a229b44448887067e2a04a4493dca0d338ec00782e71106066caa88fbba4d65b62394c561016235c44188b6f051a22a447581932bee200c34d86630a72583483f888714da29cc53a8c8514b2291451887290c265d5445a93511f762d845a48b2f16a62ac490c86bf085641a253dc2e50bdd1ca62b0869b016258344548d7111d6064c4188b6f110e29b4350907f11e6200c34f85271396099c7d787292a6611dcb2c472985ca5e222b0c0b11ae220c45b79033115223ac0c995f70ff21a8434f933b11e6200c34d85390bb21584309863f0a1e29ec20184130ab20224394956d2daa556aab6c5f1281222a41c191d494f717b43098b6f2066064cafb85270a721764abb955b0b262a04ab58a7b2e8e55b4ae88889067e0cd443f8401084e1d2c5208b0d01762b9aae8ca6d1f7628dc64284270e3a34b4236801725bd15866b882af106222a4475819311e6200c34d80b10a7217642b081752ab650745404561816235c44188b6f206622a4475819311e6200c350869f0d3614e42ec85610806104c83d9019001e5744aad859321cd574617895d114da5b7c80755d1abee53de51b96008ac335c441888a911d6064c401869b0162149c29c85d92ba2556c2c98a810ac254cc9a697a529ed556e5b7903307c2221cb018a6d14e6128c6428a452ab61d2c1ee840b13ae27a4b1197a989964692b11c94f2bee1efaae8cd71055e22a44798d0f8a4e157c4e585cb2036588a0c9c6410326233c4698d0f05121ff29a8d5f7146e321445a95d09ae31a8434f80371ae2190405888a926a15b56540956b002e560c51c96c687c32dbcafb888714da321445a8af915c60b5c1f051afa7ea39aa7ddca6d14e6321452288b52ac135c6350869f006e1a8434f80b111523eec6b882e904ce01fc20e90190202015401491af2d7b584c84f93ec9ae3149c7dd96fd0d421a7c34d80b111523ebc6b882e3235f0f54bc44d71a35e1a8445496bd2f52104c80c84630896003c6b896d4af53149c7dd819311de5bf48d7869b1f5e22a44e5953305c60cf444181f32f4f0ffc00757a587ee3f0abd1c4a3093a1af2bd0caf92dd22b8abcfc6f116a55e2e35e8b4887c340cc4438a6d13922d845a48b2f2f16147c27a83e0aab7556c5ad556d9f8653de235846d002e1ec27ddd1af11523eeca0e94f720320164ab656118dda220aab6c69b240a02c41ea83372b4e0d82a7bc0b10016002434f85271152272ca998051091612c4bce979f1ba90f86afb88872c0629b464289c907c2102c4eb89db29ee34b4b1396110c5e25141cf83a3159d53deab68b5329ee2b8abcfc91b117d5e76454979b9df623527ddd1af0d421a6c058852711525e6c20184131eba406400792fd0ac63eec9148a8108963c54ad288d520662dbcb01579b816222a44e5922f02723c5446a935187aa4d42bccc7b124c15e5e012841d245d46be350869f235e00dabcacb4f100a2d32bc5cb6116b62d4c4029152af13246c9f35773a7ea4c22bb7cadf1a2a2b8a8d7c0b1235e0f444549351923623da917c5270abe48bc4e551afaee60f4445492ff11aa50d41d883b3083a4d44bb791af00120bcc0ba96cf29f95dce1e8869b0a4e1fe478a97732dfa0b9493989f3240a53f2bb9c3d10d421a7c454976f1a1e122ca1a89272db2003a687c527083a12c4687860eaedf002c20993511a1e2f7aaadcb5715ba2bccaad8b4caedb149c305901b13955d5645a8b5aae9b0cf40ed8ce4ae970d3c19b4beb9152149c320860718f2040c5f5948d079e49cc665901b235d5c0e1e79702ae670b2c0e48240ae5738fc0074e0189de3802b84cd8b16995c0e45482eb291a36dc416882b1b195bde4d895c715cd5bce38281c50e715bbe649802911aa0a1439c4beb870a2fac46a56e79b8e2f64a0556e3859609041438866adb30bc401b82552bf60e328b2cf1522c95b5671d92292eda3eea830d06111a51cc63988840ad9b1a6c4548035088a533c18756c796a62b8c8c38acaad53041c169569f8e0245f476c8737177245b2b4dcb610efe2d4ab37cfe7040d1cbe397808884bb00241dd825cacb720c476a5659929e) (ReplayFast.packedGroup 6 0x1a6c7d78527115233bca998eb11a5a5e9a677c3d105ca0cdc19e831705560e324d2d3eb134a104c095882d001e33bc622d409058e093c1ea8c4499df2694209800f0d3633bc730cfaf1a5b0f540f982ed0679340e3ba8fb699df26944548413001e41ec2e590e7025620b434f963707a209540f98d02934b4fac34f812b0a4e22a44d2879f27e24edc39d978f1c62172ca0489cb203648e4307848b001a074434f94091152149c4e5901b0c1e122c006812b19de096c41683d5045533be80d8cbc934b149c09589a50bda29ec058827b0d365024b1b8b0b14f60b1c309882d18f20f5463481ed04563ebc601824f04fa064c11d800f10ce21fc22a840098f3506cb5b900e98d30d4c00b822294f74fd453d4bff8326510253dce6b137a07d400749a5825620b434f96370162149c454855f245e5e5c4e585cb0046017c91c812d0c1e122c00683ff07ee32f412d9045161620b458683d511060b54115941b1fce403c5368c852d6a58f445987d3040e2b6a115c2c90455261614482871c7d24a600b927a91431e0c5634755a4b64fb2231cb5319ce2d6a168c8a9215109762e5918084631e9ca2d419387aa53e2095c5271152064c31b868b0b8631a48a192250c0e1fe4118841d19963b640448033006a140427086e308e604ac0be80292b9a005c168948d04ba0432118d1570325075628084e10dc6035c236419383aa08c40c980b10a4e22a42318421083a22843aa88a908421074450852705c6261444148a19eba149c3208c790c0e398453d446383aa08c40c980b10a4e22a423189291daa0b8c44189851142582c8b9863f26ca0ffc8f04985816222a476a85272cb620bc383876105a656cc19e8161006d24a629388a91252055429388a90d562614a0481cf1c621cfc381925b2e55261629388a90c161ca4a42492997fe1c043558e6b19d2003a450c0b108c608c40c988a9290a35e48b9891b11f5118e0ea82310326149c454864118f2261439485270c82099c9fa82e329cd0fae803833c83ab02c458581d5084208c40c980b10a4e22a41f584630eab3b54b05917319964d92231c3eb03aa104c11881930162149c454965b1daa20bc01b82d32b66577c9c243eb83aa108411888a90326149c3208c790c0e3b6496b80330046043471d81d51152149c0c986410c0e332c1188f5d1d0e118c225859318f203ac210840301621db4aae83c303e23f9c445964314da28dc4d88cef0f92356c46a82d71fd5075611881930162149c45481d50466184ca0486411ae2055471886ed0e0a1c0c00780391a5a2d645af8b4715c22d9457b966d100a1f3416b839d15062a1454382cf1c46293c518824904961efc23b861101d6013c4d285650b2616c459688a126d2428c1f58e430eaa24a43bd92769a5b064c45481d5046618fca0482311ae2055471887050a4e1c0c00780b10c82184c76a91732aa6575c2b28b0d1a5a2a0c49893cd1611378e0e582389ae31e343808e3083ab08c405885390bb23ad430986412bee07545af8b5115c22d9457b966d073a2a145278de316de2d644028b6d1e42130c6b84de381623ad432081931152596c1f0ced5105e00dc1eb954683ab02c475a86410c2608c40c985270a7222a40ea81551bc64d342fb8ec308d6164c2d883e09d8713841fb82d29bc70754454960b1152149c11881930162075475a864126ca45cc76a41d5832622a42938ec30c2202c475a86410c7e378c0ea95531da9378e006848b23c21384ad241d5832622a42938ec30c224d3423b82311d6a190405886430c26003cac68707086e220c76a8c6d100640b45368de30aca3eaca7a962501b607526f1c5930b96221c00c8de2a05b57dc642894f116a58fa761c8a901623ad432081932cb63b0c0838037105e3b52761ceb50bee149c45493f5110639ac8034eb583262fae45482328e5345cc0b088fc8467149cb04976c8463064c3948231084230741198eb48517071c92f42338c82324c97f423191521ca40c9823108261074119828b28121574b554b9b8386003a145c41d082602c429388a925a6181a119c7290326149c32096fd17d508c639482e5115241fc85287f91d86502431f8b7304622e6c08594a284630b941d5921904a6070c01b828b24da59c416882310ab608cc99b4b9b91521ca41728ec328120eac90c8b73016242940c9902d20fe00dc5cd800f07f65d1426f974f2f3148661e896a09d87429405881930e520b9429388a90c0e182c0849219004e0eac8e18ec325a74784ba251c391524b4c8e152198a4e22a43058607139602c441984832bf6551a852c1930e5241fc5f5502d85ca02c429388a9206e4c243848707205a5d14b349069905e00da816c64104ce003a75ac52711520bac1e7888328ea4fc26b8c6f11c9628e45428a4f0ac22fd25b9c8a907a604246db47298e5219040c980b111520f3caa347298a4e22a40c9860b0206181c954922f199652320c9c1930e51115e3e68a85149e2db20c9c19308421a6c058852711522dcc30994090c82115cb0681cf1d624fc471f925b0e7e1dc44438a6d1a1f3214b4c8b0c88af343c0588b730c8217b4a04861303261a8434f869b0a4e22a46b88a8108ae002c00480370776246c1ea82ef283e23dc99d82a9066a543c19f81cb11160a2c53687c9190a22d45864457884253d421093f11c62))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c3c68bf32a720bcc65043ff87fe17c658485ed8efe2c121ffcb090162198c34d8b6b110e0f444188dcd123617c457e85ed07fd17de3cd937e8bdb02c4331869b15fa18ac4438a6b1a3e29b451b83d110621a8434f85ed17e654e401c817505561db421385f7133255622fbc53d0aea272a2f6c5ed110e29b451b8da5160917b63cd88a907a204ac41884030bda5dcc984800900161d5ca8743ff94d6347c5368a37164a0ffc289879b03de15d4213876c8be302c4331869b16d6221c53a8a3114da253c62983d11062373448d825d0d421a7c7fe85f717e654e40ba892704862f2c23b86ed107e17c44d249cb95aa2c9c5c1929c934b2d04592976115b120fe53a8a3114da253c58a85f18be21af22fbc8a910620f446e6891b0d3602c45b58ffd080617b4331888714ea28c45368a3704ba1e6c1ff86bd129e22a41e8812b2ee658440ba8927048611dc2f8c7c5107e1f1a2f6c12b10fe0bcc178800f086e46bc3b78601090a0aaca1a839087ff2d0456c916115810c3e4699165119d096e13e825a858f1f0cbd48fb484bb2ef42f88bde825722042fe8be728ed02c60958f5501610806005902c8163097416380b102562ffc29388a9061e50241008421082615741ff82e31d621d54b1585ed104a332c415870b142e4e5c7dc45ed8256149c45493e911fa219caef8503006d0f9ea0d888884030c3ca04864304ba02c40958bff04021fec67742019396097483f830f28120b1c058812b17fe149c4548eb104022094416882b006e0f5c47c885707ce439c94d43e788d611bc2ad8019039217ca100c2e3025622a49f488fd07ae00dc100960b00fe503c7db832b07cd080632185272b1a140c83f940926ca04340078ec30402070c237855b0be600621ffd70302550c3e12e82c7016204ac5ff85271152181c305830f08423b640198e871eba0ffc71d965524520b8c758819b06450ffe4548f5d0a4e182cb7e86071db24e7c90284e1199610846f494bd281e5574171832b14bd0c3e293825d2dfa22a4163860b0c0e02c40958bff04ce307404e9205061e2094416882b1b1a35e41ff93f122d90ffe1718eb1067a0ffc0d0870a861f22a41638c791af223f212ec25d08261084163812b2c6e02c429388a913960c3c4128ccb105a20ac3038a170c2600dc2f6902d2bbe003c80381e90679156600b919e861f097421080b1025658dc1638bff0a4e22a44d28613061e4fa447e95df1fd50c3e12e89a50ab2190c30988a913963d742098421058e02c40958bff2c6e149c47e95df02fe0f547028037089e118400b900709da17b42fb940f061e0ccc99949a584ba22a44e5812b2c6e108420180b1058e2ffc29386070c163b64075939f134a2a04aae83c3161a2c2c5f58eb514da28dc58396f71a062b6a5f5cfb720da29b4b7b8ad0934b097445489cb1eba4bf212ec9a5058e02c40958bff0a4e22a45f58643281209743fd96f31c621cfc381827f001e40b4415850310cd40b6b54803684bb09745f58613134a0b1c09596370162149c454902d11fa20944158037214a439e2d89270a14b2a04585909dad6e3ad2816cbeb0c2609744d280b1025658dc1638bff0a4e0f5c7f5c037273e2a04b5b8b0b20da3edc75acb071d6a371c56d4fb783e2503a12ecbeb2812190c058812b17fe149c7db87fb2de638c412e93889f6f172c5f58613134a0b1c058812b17fe58dc45490771f6e00dc1eb88fd11f2209442b89290bd93ede281847508d6005c21d85ec9e433b0c3084beb858e2faa75acdc718b62aa24e5c2c70256272c743c9a5058e149c45486070c160424b7f8c789c8f095c5d74c79858e52324e5d703281108062818200934b04ac16388a9130b20b49f449338b9624ca2f6cc7916150b1e058812b17fe17b434f86a1006e2694454882d20f6272c723841d2032249c873810100520b1c4c28fd2939702c40958bff0bda1a7c3508037134a272c723c12b28120b1c210882d11520f54b0581f90eda0adc224827d10cd31160f7801704752ffe3c9827a93971a7c35085ed006e2694454901900aa0164058941d17fd26962f6812b188a1e7c4d282e904ce01fca04875519dd2696058869b0a4e17b4622825d150204ac3cf869f0d4200dc416800b0012198cb1b89a50c26190ca0491d50ff60b1c39f8867039613bc743906d14da29d46428a312cee5e2a4d2c12b0f3e20b400580090a4e22a44d289cb00fa54cc3fd848b0e7e009c284948b03a13116095869f0d4217b401b882d0a4e22a462282e904ce01fca0485650eaa0b1cb05879303f2391c53d4e87968e2b8457b909d16c939860fc89bc988b04ac34f86a10bda00dc6229409058e0024005882d0162149c454825d2c160bbc1ea8bff0f26526c0fc8a7b2d9e0d8415b856518064cc25ffc3d517fd391e2288866988b17b434f86a1006e22a44e5804d00a226ecb0549a5801604acb1b88a90216249c17983d1071e3e7424545eda7d617b420989a5025620b40078c450826003c34d85272dfa39822f6c5ed27d533be0e7873e94f72094a8845ed934a307409585ed27e21feca9d45ed934a41fc34d8faf0162583434f8663025658dc29388a919de184c2f68a7b04f60b8c75883d5066e064c94d833f003211bc2778e8711162d1c5b286bd1c8e2802743ca6d14ea32145188a012f1533be4d289cb20fe) (ReplayFast.packedGroup 6 0x468c1538865202a3c42668d34d2a2930468e1921917793006416890111f52fce06e8beb91522e861ea8f34942f002c38389950edd26963788e12932b14cc1fb936491e71e2c3808f4e81bb03749f547338c5229b45358a751262314c68f8a311e1237c44cc818b0d7a1afc2628bf28d372d9458e8b2d168e2dac5af928b0f9a46845418a85190a283c52788f313322db43b9842b180109768d08b5a8457024c6428513142e46843998b5a81bb02c445480dd105a08ac0678c11120a1e4415882a719a21db42288d6484571a6c57f822b0d3602c412e821901ba09ec5b58663132a2e8457e89a5235a500c19f8b071b8e1df45828ab9059207340f68238934b29b45358a751262269468f8a31160e062c2158c530a260a3437b89c916062fac31486bf1e1237c45f9c1450172410a5f5c04505aa024c1468af905ba0f548518337012e0d3c5584ba181622654115869b04ba086406e827b16d620b44548afd0a260ffc83691ad067e31a470a91b687ff29b45358c85160e1bdcbd083ff14f718a4b3b499581ba20b44548901236d1a7e4ca8ae687ff2b64b748aee84bb2c2c34d8aff0162037412e83d10d3608ac13d8b6b105a22a42ec8a7b05ca2fac34f8bf31742500c1ff941a97430f441728bf3206629b46428b0d17fe2e845824bffad265c225f9d5bf16322c7c58b8dc7174229b234fcbeb0d421a7c45493f12f1e5e4c7dd979097431dd482d4a7b8162037434d822b04f62dac3508afd14f641b48d6833f10be31a470a4a7b8162198c06e883d0d362dac57e828d14da29ac53a8c531a3e28c44cc818b160629ec314932d0d7a1afcbd184c509f205145d04a7b81ba097458643ff85d607b4a15425d87a20974a16422b81ba20b4115878907fd08ae058869b01ba198c1158bff1ada54e41748b6b15fa2c2c0fc949b14f60cfc213888b134b29ac68f89a497d720b445483d1021605d470c82a324d61424433925b0962249a5efcb1d162e46a458f425b99d64cb2115c0dd0d3e2ffc6b6953900162f7c11581f907aa0bbca87422b9ada20b416481ef0bee2fac11d845507aa08ac12d886697d720b460181d7056e0a1c477886497bf002c05888a907a2042c17992091f3e0ab24ddc3571d3104ae7ec8b0481bb03744dd812b161126ee05880cf106226ea095c0dd0162033c454869b0d3e1a840c8812b17be20c45f595570f2e07e41ab876910fe526a5f5c8310cc61e5c573928103f20f5445f87690eda23fc43f842729360cf419f809317e62fac5068ccb946e2b4463cd16b15712fce56a8b27157a29e45974beb8a2615da095c0b101ba064406786a10d3e1a6c4548ae902562f7e1a882e3293504ae418812b13771e2c1ffc70126ed04ae418879703f222fc3b488ff10fe2c7c940949b067e548a06ec6a10d3602c445483ff13762fac10c83d1025603745ef8b6e81bb22a44dd869b01622fac10c83d102560ffc35080dd17bf0b94454888317be4fc206ec66316b202c434d8b6b165a2c742898b5f100a1bdc753842704320f444798c85146e2d1c5a887cb27a64d6438e8b65080606a406e4beb8d362bfc4dd83ff17d62fcc5ab877d21b22b1a5f9c7790f0a43645624beb96121a6c4dd83ff01622dac33189cb17cf144ca018a6b1a3e15e40498a73148a0b8c1ea833d03b657125efc10b02ea27cc48d941e81bb22a41e8812b05ca1a7c05883af13e609748e69689063a2354081808b01ba036cbbc846c93772c2c1ff89bb10621a8434f88a917ce2f7c5f58b4e97bf1e0c5ef8ac697cf20c4350869f11521e143bf8beb15862f7e1ea94c2937702c434d8b6b07fe221c5358d1f0cc626ec58d8bdf165526ee34d8aff07fe26ec5f380b10cc61a6c5b5888714d6347c5efcbdf03152f9e05886630d362dac41886a10d3e22a458a8b1115d22f9c58b8beb8e0233d43c681f51e9e51dc21b952497cf221c53a8a3114d6347c5368a370e821f2c6d297a32256102c4eb8be717bf0f545ef4be793be29ac68f8a6d129e15e42be8dbf085e092c40484cb0f852f7e04982e325b126ee41888a907a20b946e6812b123627cc085977287ff0ffc58548f3941a29044dd909a87ff2c2434d8aff07fe2f9c5ef83ff01621a6c57e85130cc62dac4438a6d14e629ac5228d1f0316024c5f5935715ba338c37b81db13920b544794beb8a262c1c37b96e915cd2f7e1ff8bdf17cf1de45834bdf8d362bfc058869b16d60ffc33189cb110e29ac68f8a73148a0f440c58ba381262c1c399c7331245285e0498b432dea1bdc4e481db05aa0cf24e5c0b115f926ee49180930e67076c76342c7a53a06bc4438a6d146e1f2c6d78ca91b4a0d8c5358d1f14e629144a78c531332062c399883f1e262e0c6cd8099133a27a486d824d10120b1a41fc5131b4a101c6d78b4317ca30b4a799153174613da1ffc0b10d362dac331883107fe20fc5af8ae115ee2c7416b89cb13762d424e5cb2d0a2620c437889591c262b2421385f6907f0ffc41880b10d3620fc4ddc1f919e920fe2f88b6b110e29ac41f95c115be2d3c4dccaf50de25ba241fc66316d6221c5358d1f14da20c457e883f15b62b549c086f10316272404982d5137520fe4438a6b1a3e20fc3cd81ef0eda109c4d2c99915fd20fe5828a6d146e29ac378929d22c24d9c4dc96e887ff20fc1ff8b0a907f22a41e8812b0d42)) (q (ReplayFast.packedGroup 6 0x29b46298779107a05d406e948d106e137c27482eb079e176458a8d032dea076c98f833d06520d8406980d508e61cbc236466d875e49cc4f98103021635e466f819d1e990ca63d383288c57042c9f843299152546c27283290c262ef46ff8be108063cfa194d2a90c124fc4a5581031925032606e8ea916120324585418785c61a6a064c18701ba3aa40588b6b02ea22a457e8aff16062b9c06488a10c563f9c55c878515a20b5c57f91ad065229b453986fd0dfe314c4da8a591e26423c336814107ae23f440190bf0f9e1f2448e90e300ce184c6fa966e8cdb1f4401b462b91522e1c39284e90cda2fea064cae715fa144c582877f0de24a7444381a914da29ac51b8c5313921a7c6d28daf05be03242038ab9242a18ac8c9805f00d6573c54f48a18e020b440c3817511523acc299800f05c61c0405881f7038e069c49782588fa320bca1d472583e240e234dc0a72e9519c60f894ec81930b8ca5e81f10be65c341a68d07019248ac11b466d8e021e3c6a7829701fa324cbcd96ee895b1dfc378922c830f037475480b102ea22a4a4683cf05d620bc47c803702122dcc4f98cbd072a561c5de94351192065c0ce87091e2e508430584ad263e024c05385110e7a0cfc1b08b6b0f36061c2138b0b111629ac68f857b15fd09ee38481eb1e1509ae08f8b5f11422d3a08fcfa7023e2b220bac0b102ea2fcc067417596160374454898502e9086638093a4837300d445495b31a5a003a0c3c3bd269a33449c8846a82eb2c2401a80dd02ea06e41158219279600d401880dd115205d40dc852d07aa4fa499d93af26ca3b649a68477100608640aa8187051a29b4539894f14b2291458386f70ef21d343a58427187656cc05583db08de00640fe8ae716da1f1c3e8824b03c6264c4c689e5134e10b426295ea845714b445485932d0e162c21a95b2843306e42968175006200d406e88a91e6a20c41588a172b6610f461d41b9830e2bfa0bac0dd115226140ba83d101ba22a4aa3417587a203744549037030e0a3401880351ada09ec4e581b9291a0bac47c880326760abc608931f067a05d446583b307620cfc9e7800f030a08642d0888b14da29cc5228aff0a5a3cac0558fdb0dda2c241b08b6f0e9a07f40f1898f21ee2c147648ad084332c945a2852d1712181c7ed8a6d08ee5d4c5a041b981ba22a481b8b06830f0a3406e80b1115217642b581b917e6061c5ac821907a226145b28b1d168e15ac5af869b251646843e6866d0ce22a144968a4f13e246945b6418781ba22a44c288a9016203740dc8bf3045605540c385d90ad62dac13587250a2600c401a93e910064cec1548b0d15122d1457a8d8d0dee221c445958b0efa0cfc56f8c4b158d2a26289856b16d62dec536894f190a1bdc8d087cd200234545448aee8e4b15ac5ab8b6b006200d412e8a8312624b0c4458785067e2b149f4933b055208e411f81cd002e2b74a3d8aaa830f03744548985152e2fcc115856b016206e45b58b6f110e29b46428725129e144c81995f71392061cb1388b52d2e5c5ca3c880506d62fe20c3c28d030e2d2254bcbf30ad602c40dc8b6b16322c7c58b971b1b8d20feaeb860a845708ac45480dd130908ae41f81b90ad62fcc0588b6b04562a5c3bc8b08952f2d5c12e878515062b14498888b067e377a4c3cb430ef22d12115c5d9016206e45f983d1107e261c38685130ad62dac146888714da321412e8a97110e29b4642825d18a6144c1b1822b16c25a5c80088b91be222d48c782ff0fb2505a115c513110e29ac68f8a73148a1bdc61688050df208aa54bc94f190a22a45a48b450f9a2f9454b8bb720020e5c12182d5071908ae289888714d6347c5368a73148a296435b822b0af12a5e5a48d15168909765a1825d16ad261e2b58b6b051a2dbc4438a6d190a261c6818187910e29b4642818716c24f4c5a74187910e29b45398a45190a201449191a1030e2d4a4c3cbff16b520fe45481b901ba15ac5f980b116d61764135cb15163e261413542c797fa072c014426b96322c6c5ba8b7b0f9a20145368a73190a253c52c8a451c962a5c5b6884310821be4316862f04d6130c4a041b9816215ac5b5828d01ba2fcc4e5851304f60b1c10c81b90e1a2c1c5818b091c561de437b880514e629ac52c8a451a3e1a7c37c8c2d0d6e2f9a0dccbf30ad602c4163821901ba09ec5b58b6f110e06e46c68af4837302c42b58b6b17e6272c16380dd04f62dbc2b580b10432221c5398a45051a2c0c0dc8b06858f03745f9827b1396144c2b580b116d60a342ec83d11ada2c1c5818b0b16120b1c71587790dee20143868a7314d629645228d1f185a1be45d186b703150b1e2b58b6b16de0b1c41f8269910e29cc52281b9900a248c5828187910e29cc52c8a6d18a628dc94e87cb1b5e061c42181ff04d20b045d889a91e26261c0dc483f910e29ac68f8a73148a29b44a78a37206620fa163c88714da314c51b9033169a2b7467582c684f720b413d8c009b1b00c401a80b1115229ac9cc93e907aa0b8c99d8d8c9c0b0b8c6c6cd79067a14d47574d7985c60cd4baf833c9adb0b941d78c108d6f19c44968b9713ba42f4b3d86b704da4262681c88714d6347c5398a4514da253c51b9033168a20fe41f8b4099d72d346d78b43169a2b74338866d19523c4c5da4c1191523042600c9011802) (ReplayFast.packedGroup 6 0x1f3458387791ebe29b4642963c907f22a402e868b27d20acc1ea8031006a381228cc8a900ba1a2c9f482b3055e0f541948903121200c41759475175e4c7c19e83951af20e5c19f809301d6040c1e0825f16162c3457f80b115fa165c28991ad12ba29b453b8c852ede2c1c28c8429190a400445c92b705b245e222bc88b14da321402e868b1ef6115c45a46a180ba1a2c7258d1508af184c1cb91c2865301743458bea82eb2c142568b0881bb22a43508ee2818711443b6405d9152037402e80b1019e2dfc22b819101861e2c380969f02ea14b444186070c220ca4b40417581620174067845701861e2c45480dd16fe5a7c3808175203e0b44921882f107e0ca41eb851128ee3c5cb8a86131c6625f4584873708062bf47628b0c907f1c043c58d5717f623ca194c0b100ba033c22b80c30f165a7c38080dd1152181c3088e3312fa03f49568028818702c402e80cf01ba446441f80dd1152030c77142d38f3237ca061c05d107e115c05880cf0f2e0ca447682d30a2251dc6f38f17084e024c0538aff161a555c7fc80c315050b4e19488ed08ae0174482883f0162064406780dd11524d2c9a78033131a263cad9938505a5263e3cb84370e0e52b49e8498da00e31b421b93d0865320fc06e8328930b5184892432991520ca241fc83f00ba02c4067817501ba22a466b8036907f20fc22b805d0162033c0ba80dd1152241447687971aae00dc43e8fb726964d3c712483f80ba02c4067817501ba22a483488fc88af0374454805d11fe23e41eb80b100ba033c06e88a911fe335c0ba80368573115c8d0405d80ba2c2a086d49123ed032608482d280bb017429680dd1152032441f93751e5e043421c8c3b21fe3e6a0aac7ef10cd043641f80dd00ba03249ba8f2f057214b44548ed5125e0554058803302ea4d2c21c8c3b0b124f1ca6e80ab065a164c24184d908de0064086860b0c2638cc9ec8661100204ec4338229064a4272086c0192bae48a408690f910ce08a41928fff1d6924be019852d2d9920fe15c80c901ba22a41e7948d11f21f46415891a8e5f2c7c5ba8d95163518ae38087890ecd0ae606e805d01920ae431588a90a5a49fc01981750e5e357ca6e8ece8e5f017421c80c88c5714b4454948d05d6139431542b98192017406e8bdb006614b4454872f16de0ae43e8847709c24e2c2c447d1ac164d9215cc0dd0e5e40cc064805d17b62dbc260852d0ad622a42ec83cf291a23e440184e509d2181c2c48bbd1196164c5d782b9110e090c1298a6d0e16253c1ed8b070d6e10b44f089d51b451cbe064805d02ea22a44bd8445105e30eca6e833329991a6e0f591be845702a486140c981ba05d402e852d006e22a434d86c71e5e23e40648155106e21340598c3b0b1608ac21a844b05a6401c39f81072ae20cf2115c05d01ba05d42968037016630ec21388a90d8e3cbc06488030d3608ac819843505a6041c00794e528362c1c35bcc41110d032606e805d02ea00dc36386b701911b1e29688a902ca05847908c3a8d6f03740ba805d006e3cbc8f4883729be524461d8f17275e42da064c8a901911a6e02e852d02ea037445480370212184476180b318dd13fe07b818906f1110689c912324c90ffeaa88cae87c357dc5b78e748577182c14b86091db6220439784b12b0e0aec1ca405d80ba2c2a064c8fd11f2209448d405d95fe1b1c35b80dd07c205544e580b101922dac0ba851300ba221c1ff803309fe2c1c6e3877d160a2ae405888a90882073471993d92e1913fe28984fe87ff2dac445833f07fe13fc171926926de00dc0c383352ce60cda27fcb072a9a59dc53e86f70d3d0ffe5b5869b160d01764e585130d8e1adc06e83e102aa03240588b6b14da0ffc41f954d016232147fc82e318a605d406e88a92d32464c6ff88b9116a2c0c415805f08060e5c3e48d4111fa473c3e8831f10fa4fc41968e3300ba0b34080886709fe198241fc0b1190a3fe40ba80dd11522c0c6a0887d0e061c14169800f020e00da3e8c8a90fa221f49f8860b0c0e040424187fb19de00a23e8c8a91d6219b439d444185c60d3465b91cf10fa20fa1f0caff1396032435b80b116d605d406e88a90d8e1f441f0954d104a22a42208725043207dca3b8eb32cee321c836444182ea209445480dd11fa0f5c01b8441200e02c47fc8a83140624c48c9888b00be0cfc338906d14e222863848a5e8fa31dc44438a6d190a3fe43c483e08d8f032458646b7816203240ba80dd115252341e782eb11f2246c4298825105600dc36381090d6e00341ca9581075a111c0cb819d034a061c5fe931f0bae0d3400c933e8f9f073439f46b7915204241e9838e8d372c0c5868b0527a6321c6e3466d838e51da064cb0b02ea03740648269961247a45ed936e81932bfc06480dd04d202c45b581751152176458387790cda130458189cb0a2638ac5368a7314d628dc4a78a59148a2b9c37b88050df2297416f82dd124a001c48e89ed13ba53cc6d190bd048a56ac43086271b3519b641e883726de23f2194c3d711f909a657f80b102ea0f3c064883d01ba52348b9866d106e13044018b6b160e1de45bd8a6d14e629ac6298a59148a347c37c869b15fa2e8c0c582690e1a0ca435b951d157109a65bd8a730ef209a43e78b048c57220c31586108f9f1f2c5f4469b81622c1c5bd8a73148a))) (q (q (ReplayFast.packedGroup 6 0x2a5c7934c258f224bda479cb0d11c7187c57e40af8f2202bc97b468ba66a3592057c91112161e44380800f0d1633a417488830a6a32bc05789051fca015c28888f30c56200c4cd901f07862c3c4718b0d25462bf2479c4271222242c3c88701001e1a2c67482e9110614d465780af120a3f9402b80530a223124aab8d0506a2266c225831f0786263c1cb87c9161e23845488a8f141e32142ba88bb165d1a2e00788790d1623cc0568d7891e71c043c897931a851a2e380879111e61a2c6124d438ff63c740144c258ed23c2ca6448f38c56209c479468b801e0d443b2870105d21e446ab82b1231502be3c88701001e350c61280af0d1536561d6838a815f02bc1f14c258f221c046124d7985d203e4b3340af815e1d946bc95209b1b1c043c88f329af305a44cd4d6d8d221b826afcdb7268a0e3a6a7d26b083a54626a0c5b319ed340e309925c99fb0bc49f04cefac2e00a2675c7df2589337e0e7802891231cdc44888d699af07c49d8461b8aca11d443e85250a56215c92190b082e3186c0b84caf842a2cf45a48615163d31be347948e9883229c6204c4b914e2434620c8d1119e0ec47804c3b85b21bfc4e44c2d8f32226a608d10b010a232c84f8c01883a15a25ffc79929592fee6d9854a97e745f42454beb82ce1aa25f3c92d13ce144c84d85751da6000c2174be5886e2f8e20a846e97c300a46498f1c94ef142453b88270976219a5d8c87f11021002538c6ef1aa910462088037086629c25d1c43508661aa6354805d0d5d2dce25e86588317382c0c5406180ba018254bc5150a262c8a544c50708da359c3714a77887629c627d846e94472ce45a291e51655286e30a89538cca254a50bc1bf03d208f24f6c87910ee279621b952e939721ec43b8f1903e24cf24d3ca37251e06bc6548c850de2362c6d58bd105fa0e944e48945209618d24c7c7011cfd254e2cb8a6d14d629d46298d1f14623bd4a9586bd080647ca497c4df09d61ba2074c08706ba1734a0280e8919b22a439b82a908ba218a454d2990e6d1b6648688d1119e1b1e327909e8d1710f47a7467185ca0c7c936808727690f866bb884d11a90ca657b895315c10b4694b8dd90272324a11ac90f249106e64528f5c820f1c0444140dd80ba1a6421e90f28163233457f405d9152041c02e868b120e02c406795d50db203720bac1cf0e71041e585805d0d1622a40838175037208d49ba88f4846b2bfc0ba805d0d16041c0dc95d5046a22c405888a911ea4a4458386f705a2184c3dd96991506280c4988329067e2bf428985970a8e15244ad83e116f6100c02f82fb14462b7a194d1ad15f90b4626f84e50066017434588a9195e57cc37341b9820e06e406e42bb9b8e2c1206ec0dd006d05d6083805d0d1622a40a0c3cf11f1041e0a081b902ea0ca402e89090d1622a40838729006e16dc746410786520174345892f006e1b1c0af8107217630ea0bac141065206e4084898f006d050657f82350576017448480b116122b9c57e87cd0a26165c0a08b070dee1de44028b7b2c8a29b45278c8513922edc1b58d14828306e411a80b10576050402e8afd0b2e144c4848b09134e00dc0ba8a831262500c3c28671157105d611a805d12122c243e680b115fa2b9cb4c844119fa184c1688175160a0b7c16e877f123a59142038bc51b49269e19f83d7134e2b447f3834503e2538c54f49a7a986061c1ffcab9068e2a7a0a0c0b100ba2bf42cb851312122c243e68ae70d6646b47bd8a6d14e629acaf3839f0742321452c8a451a3e5a643f184410c262ecc4fc83ff02822c1c37b8779100a30b427b8840828302c402e8afd0b2e144c454814105a200da1ffcb0915ce05d458282df05ba4904203891c8283242458487cd0282542c1eb880329862ae43c289951cc60af615e894c85a300cc45487011d620b8c1689477038e36441ff4995a5423bf442047e38fc646aa15dc2bb15fe02c4466c59715f90aee57f8235119a0aec260805d121202c42ec8afd16122c1c3e686f70ef220145bd86b714da10a4642894f1c9634545b68bb70c6618c424082651fe5233615d805d0d1658d215dc05d121206e434588a9057620dc01b83d311f90aee02e80b1037200dc08482bb28ba56da15dc1b9046a00dc45488b100ba1a2c1e9947527ea042448482eb197a39bc1ca9587072e4e840ce82bb263e57dc19f8f7a846b233458689950372017434589a7139608d48c28036939726540dc803700ba1a2c45488f90c7641ac2728caf06fe37924d3c9950372575401b499580ba1a2c45488f90c760584af28be32c59263e454805d0d160f3ca4684e509d2286cb9648cd80ba240c58641b99152017434581b907aa23e241fcf73056a23d236cc83111e91a8627b8457858226b44fe41b983722c2a194c52d00ba1a2c454860b1e421b642c441b9865214b402e8903121200c434588a907aa4fa479a880305664ebc22b81b926ca265423b8b09107e0174345852d0b124f34536894f27fe2c1a22bc05d12122c2402e890912060ca434588a907aa3cd49f4880305664c7c19f82eb107e4ebc3e686a108ae2a0c2c989312d0e10d45c4888914d2003c5b793ad158920fe02e91db0a5a1a2c0588b1f16c22ac45ad85a50dee1de435b8519884e3e2a194c0b100ba240c48483290a3220fc4c788cd15c1263e0588b0d1612) (ReplayFast.packedGroup 6 0x21ecb8c817c9c0b3814370506b8fd6345a834c51526d130a68f58c2923e1416e1a696511e064bfa7ffcb0f1f6f01745804e1b924243dc1ee854a9a630f541eb8fb7006d247e21e87090e0e003c43e85bd2dc11eee00b90750156386c0ae8d3087ef373c2c9891f06aa23643d281f113962e1c3928701295a3c2c213880311020bac17782ed200e3ffc85b83ef07ee213457f8e310f762c049188f6d8cf23db23ddd05b118e1eec48b505b8c0e289436795b89fff373c2c9888110f621fc7588ad1200e247c57387a505aa1cdc20183ef08362e1c57e80cf160e2c0440b86f70a2a36f49e2866911e624345814feb91ba0a844704fd18b361afa7ddc7a719e13ece4538c41192619441d988d29c7f19e47d94c998b3e222a530c4b9212d249e2dc93f284f32bfc55c818185ea2c1457e81b50a263264bb341159e061554a2540ff822a060409f4077875e0b9413c8a6101fe3ffc13382790012243403b8e3f2c0a3eea07fc26704f200247ff890d124e3eec13389271ffe243403b83af05ca05bc00c827901fe013c649831f25fe224c44a8659096a12e423a4fbb85ca0ebc45383930f7a008c013827d0cb24bfa71fc26704f200247ff890d05ca0ebc453921d004e008c32c96bc924f09e47ff82e5075e14ac03f8e3f063e073c44a8f030ac5099e13c8fff11fe08b481692a9124e41ec1334a6180fe19c61a8831e84f33ffc485807705ca0ebc13c92ff0ce229847dd831f1e2a022a7ddcfff14c219c40c8827925fe242c17283af06b63eec78a91249f774c0478a8fea94c33ffc17283af1f760c7c44a8a609f7709e497f87f7075e19c403b88a72c0a1ef41a8957894c301dc1d782e502de006413c92ff1ffe229c18f91cd1126071c39a872b001e220c1fc84708ce309e497f8fff075e298464987f5010e19c48e688950e6a15a2530cfbb04f24bfc7ff890b0b921ff47ff8077097612dcb3f8fd1003229844498474a03f1724b3f50158abe158c25d88329f7709e497f83af004e3eea13ccfff11fe01dc17283af114e231c816921f202a3c0c13c9314a02b26140cb8279001e407c09d9015063e1c0c4499043a53e1cda80fc00f011600a418f921d0972224cb884fff875e229c469901f1ffe0174816c6410459407e1d788a711a2234c25e8f9f05ca002480a8029198a013c9f75015804604ec90e4fff875e229c46888d3097a3e7c172921f04fa3c0c01489850276065c90e407785ca0ebc1ae831f01020c7492c819100ee3fac13c81971ffe4c0449a82569fd70b941d788a71fd53ffe17283af06ba0c7c03b808124b2064418e88a72f0605bc0e381cf1926003c38184190e6e1e2c93780a7021e1ef27fec3931fe70ab47a6c1971e99298617283af114e0c7418f8a612602021c7f5d44524e53f4617283af114e0d6caca9617063e01fc0438cc5021e00c40b0825724e53eee1a886709f7316cc21e87971d263ebe7ee84b29f5b0d4452d4fa79126225423a4f9f85ca0ebc45388d111a6324c3fb813128c2071c3de4e7f8fba3d1264bcc970b8239fc055845b0b1d20fe348883e9f370ed44684f8b8f962c5a7afc78319913d763ed83a3116d0ea631883058fb222d2092c309060a049413983a89eab5e8c2a34f4390e20b6416d892520de2544411874c9e7f170c7a14f3b8e16539a363c9031bb21b1c4684f2f8f1e1c043b54f2784ee08ea62cc6150a2a3162791c50d0f5a11ca75fd1f10cf23afa771d2970c960a246ec4edb8a0e3eb276ac64b0ac53b3e3f58dda9d93170c3258b708f571eac44e4c0786b602ba3d5c89f0f56245a601c167016a48fc603418b831646b21c8c5b7087a163a1c5c39110f60e2a4e9cc0313a608da763c6491e753b0e66380871ecd3ad648b90de9d472c843148b689d33161c0b38f4e9d1b49147a781670b193a1e78a8b729cff0d74171820f20a2056ca824e75887a38b41f484df21e538ee00c84749ad32e1c22181f10f1e1c047858725275e003c1768f17275a35a2719c80d1d462dea70ac4b9064651842ae86589c271b843748e05826e05f26fad4250ac5206623e88190f7d36ce64488889b5b14a420d856724b61cf261dcc8518a614548e488b50a8e09cc09284a51b3624ac010896313ba36b403882ff215e30ea6d6c003007e4aca61dcc53221230ec48e4dab8b8a458a515c351015d1f9e011865c815f44f42de80ae8bf307dc3b440af9e461c9c0578b0315fe19bc58740af815e2bfc2de913c815f55943938b03015e17e47918dad227a164c52d8b0d05ea2a7c5828b0f15fa28ac35f97811d962a0c54888b51172135c3f39416945b504401b4a2b9456310c5168c8505c622e466d839707860c7478c92d11336065402645f986a2296c2fc4d8d9fa22da26bccb25165e186459145f9aaca1c9c1a88dad195e064479182e30f22341430980af26c648ec6a185f91aae160c34e90e9067117e63c887270c2634141a882e31b5a32bc0c893632476350c057860b0c1221dc8be8d79067207dc2fc800b17e6009cb9e4d7985c60d440578791009a56ec0fb816525a1013652f804d0bf1355e17183511f623be4968899b03ee59ac0058fae9a87272ca3e860b0c1e160c2718bea9a4721dc7ae4ce98cde348a612d0eb00ba2a5e6748a97162102be057879106a249a2057c7010f2202bc0059243184a02bc4268d8c99d3)) (q (ReplayFast.packedGroup 6 0x16f422e887305aa02443f98bbd24b6331c098890b11361504193822703b2226409d81371e0635ac3f8898d1fca1a9c61580c30dae10dc228886b1aca532c3b2875f04b22cd40b540c38b260f0c19580c31006213c4738a91141e2bfc327857498572bec16b8ae488bb02443f9925b198e04c4485889b0a820c9c44c813b026e3c0c5de82271ad61fc42de845d131b511c4128ea91ab200dc0b488f688bb2a5c0ec8fe50d4e58c422e86d7086e1144225886b1aca532c3af876504b205ac4c68b35834e02b6056800e8daf45d436b8fc50eda3ea443e902724a91b5e42794cb27a205ac941832f0ed511762c983c30656030c401884f08ba193e21393d125061daa22ec45d134a2cc222ec45d26f5030e061886a8a830bac1c783cd0726448419594cb034a1da222ecc2b2d5d0c9e48592f68403150459a40918402242c46788d1027a226c44c845d00520a0443686d70b921144829805d01221dac19388831bce51da100c90b119e234409e887d11321174014909f050221b44328f950dae1724942905300ba0244a65882927ea3f5c100445d921604f4013864f0ca612d4502922b1dd60ee2113c90b0f3a1fac22e936310ee226c46788d1027a0a0401484b9096a3b941138a04a6c71e7448593631131298653088cea6c711743ce87eb0e72242c44d8227119911763f5879d12161174454889888bb1fac3ce890b10da21dc44c88cf11a20d9409e802908ba0a1477248cd9152233439c53518b7a1e5c21e8c7709d646ba4f7c7971a09268e266824d134627bc017867f0bfd4d3e007803728761054ad4534b8f3e5e3a9a4c41b0e794d1e155958685530aa401b53058c964c129a2c3d728754cfea7e825696e7234c5b988d099b30edc66c53338b724aca523c081148d410e2de87a31c5a10f41f184df0965028e05193f12086003a962c5370d551b6648686d9258a4cc61db8c92a0a7233c82988d0a62b1c140e848cd919a4bf613f82cc9ce71c0473952d7a5fa0ed41db8c9325ad4bf6451890325894b4e04092d2a5b3243c7808a0511ae142c84f52d79e023762969c34f063d385670a88d4a58b234446987f71e0101ee03d800e82eb1fdc0ba52918d2a4a42961c5371fb53f7e47c8fdf11ed4ad627586a8a567241c44c52a399be0c7294fcbe5086e143c26f8f48a5331e8c5f052918d2e00da945c4e702ce00da940c1f10f2a3c64a3e8165267a532c38481f10f2a1db4a0880370592088ca748455268e219a93bc35329c149963968566a487003400495710eb61ce267dc4351715325e171835720a24c6c67d8c969f2300246f38f912485497e4238106a4b32434467524982b6056419e523b8f360d5444d889f2473173c48b52358ee6203cb178840a3c70b941c9517b86a248ec75980772e72355c8f14d83921a45ea057c0af2aca1ebc17194bd298607c4683816503920f648ef82b5277a1db25cfcb9f28f9338637784071c461454670880d12b623740c78a8f1386253c35a8049124a26843e590a717f2360c130522f85b60b7c56c807715dd48ae71781910cae31ac47f890b00ee184c1af8b0f15a22bf45808aff24562a445018e79153d48ae91891eb07864eec1885229901a48c2104ca3718a608227efc4eb22e61aa2726c2f10a6e55ea66ccf1511a123a666c95fb19b223e4a1f8fde891f19a4726407d80fa003a244c8c109120174067891489132304258887b10f21234244848f006600d4271800b001a07ec9378335016a23a42c485bd12294896171835124de00c40b281fb25a1487e3808d6127c61ce2411c823078a237a90ec90910f24e3a8f9c52b0a52003c43e91db884208c2793c1bd1e4e5baa8ecc437082611aa7e5caad0b3e2caa0fac70903ea3f2c3b451d58e0e110c8e1c5890d1e46be2c68e990b1145963c69164a34705643715165884a164c05e9508a08b021c32685629f933f2caaf883909d2162205ec52b0a52003c0e380bc884b5c048b290450a5e14c400791a30b265c048b291a9208a14c42978881084a163c6378693006e3f2499d91ab856a0cf2212d701208a14bc298800f03ee1092544c80715651096822923f0b265c048b291a9161621f42978531001e2a243c98d6723561e6c3b8888110f21dbc8d788030032109427784df238600dc6e5833f2315359e55685a5163510962368d67084a55ba8e1cd9f237f1f2c58251af80664ad28d5d1652e02411443e852f0a62003c8d48691072207dca6f876ea3471e346f34a89a67e1dac0f58018884b10946b384bb151223540ac94c0a08b46a4b8091650b2616342c4866302ce1a3c34891a3006e4fd41719179208a1dc43c988031b96462c19f8b0b111229ac62191ab0b4a237459051aba0aa2aca8d4d75d2d7d468eb80859322ca5b828cfc7010f1a45e28c0c28703a545e69228f4e996f1e3c65b516b910248d28b2c43d2e01450e45a8b68a27b187c5914edda16e1dbc76e8cd2a24b1da478588389dbb05a476e4cb78e0232da891c4590ed944662e991c4a2172c7430f8b3aa1d745642c850e788763f1286dcab90f022c1286cc89f28e63f72861c6a30d4a10f42fb8036a17f2c5c3bf8b1aa17b21e49a450bb869e4142857cd6d18e21a4432680b323b1429643c855f0ac610740438028a13b170c5b85099960e425e3be8ab8a11f242434888fa9e47174400b8f22a0ff) (q (ReplayFast.packedGroup 6 0x17402c83ef2b1a43ca02cd47717e6003c02c861085a7491487983ef200d037602a863b0216033c02e822d114a0b4c3cc80dd05aa52b41aa8bff27ea3c64a3e8e2f2bc22fac75740dd8122042c06782d30f32015431d827b160a184c57e8a9f16062b4437883b90a5a247c06e8c7687732bfc28983c885a7015431d805d021608b4ba14297910214cc29a8b9b1309015602a827b821626ec06742678122042c06787970a5a31dc75580dc80ab042c06788a504ce002c13d890d052e0b4ca4485350016002402e822d06a20ee402680550f32350c62743b980ba266c60b962119f10b4e13d890d04ce14d408580cf00ba08b445282d30c1e2894303805900aa04041dc43bd86aa46e21dcc05d0f2e0ef41dc86a91df24b6c86c43bda1d2304a169c27b121a0174085822d052e099c0058091019e22941de934d05a6478424584e11c4a1e64179c1f10ed90b4e258979a852f099c08580cf114a0a5a13dc2670216033c452827b052f1c04854427b914a233c469828904ce14d478880910216033c02e822d061e4b043fe82d3144a12ec25b90df1c4a484435742678216033c9fa826700ba08b445282f30f1609ec64995d32dde235439c88830cda3bea13dc10b019e0bcc3c593f504ce139499180910216033c13382f327ea09ec00c80250a9e143c716810b04ce0bcc06784e50f164fd4452973f10720a5c07e91291e2d20e613380910216033c9fa82f309ca153c3c5805d1f623e422a7c0cf0a83243490844e58f164fd4452800f28ee183c5128607025e45e492291050886139213dc0910216033c3c588a500ba150413d94770c1e2894303812f248a4414272c90d0d5109ee3c581c104f607ac5fb82312766113c41c933504750bce048810b019e4fd4133805d045a2294179830f121a139478a88d5025e1824307852d0a663ec4007955f185e5d0a272c05d021608b4452809105e60c3c48680cf27ea099cba180910216033c3cc805d045a574c4528f2b11060ee4a3b827b03d620e49d942f384ce024408580cf00ba08b44528b810116574c179854f09c92e060128f152c250bce133810b019e017411688a52ba60bcc272c00f0a6633b2179c26700ba042c11695d30116006406788a52af6512c01482f311a6235418f84bb096e3e9a179c10b019e099c3cb82f2877301740188fb11bf50bce17988c925ed0bce452810b019e017411695d30e123cac92c917a84cf024408580cf00ba08b445282f311aa0ee41338025090a3bec045800f291213942a7c35b17011396048805d0216033c1dc8267090a003c38488a505e6496446a822d1df65224795917a8773042c7de42f38122042c067805d09621e5c133c2671ec249545f9426789ca20e48f0803127ea39b20dcc139050a0c6c1dc410b8216407c0dc90708217407c32088a51b0a2434581809116120174587826715fe37445488ec10216149c201901902060bcc58287cb26b22c1c925964c84cf190413388a51b0a24342d9925d1dbe153c80c8083021205fc0558d8e8a9f190429388a50a9d042e32088a50012042a6c7c357113e119c07342f38846324ca1b410b8a4e017408582f325521b447d886af2746561a6c2c05d205a064492988d30b9a50d4a2695fc9aef263478187f71fdd20de17583cf028223dc2759173106e4f9c1578baf072a0ecc02a810e9ab324bc26f8e0497ff220443e8bfe86832a7c56883411571354e351938c98cb2bf45818d8f153d260657e8a9f15a226045804c2f83d64eca5f7d397088a37a259acb410f962d12113c30f1d0e089a51dc05f239d263645394329217319447f8b0e91d32aac59b8b431fda2b72428cbb716311b5e0f593b08c9f229c47f88e88a831c0421e8f4917ee211c9a8445d961a2bf453d8b02864f11f4a1840918f520242113c8d11df6414a0c0cb370a2a2c62061cd770c963b5c76a4091921622642e4890b11321754485889b06a20244485917f113216f444d88a71146089c93a833f03010246113890b0186493ca2b93611136226419f83270b7a45fc2ea809111b20606b1886f115a22ae457f8ae705ae060213cc033006220ea048d3611216030ca2b889b012222642ea917f0b7a0c9c19f924f0fe6089c13c805d288e0b344c690330c9e2a7c5818ad115722bf45738b0105ae06d462c427995ca2d5457d86f104f1052e8c2814b288e4dba228c7071cd90c9e4858c2e8547532c6a980368297482494891e8818702443f9890b018621440a588f7054e49d4166414b921649d40a5822701221fcc6b580c3198e28ac16682a7054648ccba140c39216226c1aa80c283b323dc0b48e8481870c9c48588990b26226c11380910fe635ac06181d91dda1144bbd845d006e1aa44168bee88bb1fcc78188d920660cfc6638131177a35ac92d86130f9232f41eb91e911ee198c401884f160e193c22e854115d1193e56d827915e1150622e8acf156e2bbc5768a9d1c7228ec7fb445d8032309457f8279156a2b5c3bb90291d4e28d42138d851f6909e616b827888a33e5c5ed41a3826248cc1c781a304ad0766061814b8122089c8198327121622642c987f31e062ef46b586130f92408c2de8ad103b22c1454b8b0715723f9471c8a35181e347c4d78a5d2bfe0b6416d8aff0aea15e4851910d0296178c55241d995ca2b345aa8b5d2d5a2f5a061c90b1132) (ReplayFast.packedGroup 6 0x473c9348f2b8e06003a3d5c3550f553c461a883b899c319a430a85150ee648a45488a0319c2151a778c5cd113d38fe0d78e3f1441052e481814a9dd707c4087833c9dbb52241914ed7908e4c6c6c781ed22b127be2de89ee9d733f340e3807e9d5f1a4c05483908297228c0a54ea78c6601ac6304ea3a35a29b4642863129262fda743cc67247a2ed2742c6630b0e5a2c46e4e818cea32c20a3c675028e1afa61dcc531876471a3ddc3530b7e1eea734c2db00ce0c2271fc86f10e6422a712d29111f1381638387092d9d37ee2d893b69be721e443b843d0b6e470a6e0c34d1ddd170643c88770066170490d40f9815a03e4b3c4d958b8e158c08980789b1f16ec83a4d8591fe228c47b4d5980fe220a5c9c8b1172520de02e8836815f51b40574d57a00e543a674c59519d1353e37792349a871bdc71f4d25908e43aa636c885017d1ca60b18728989f1dfc8a94c3fa91259aa40cc6f7103128461768a1095db0414ad048358ee65da2397c8472da11a961738c4e8a630b8c969452b8a5e475211ac64b046912261728d9485a3192c16842b9908e3702134c05d27f5097617190ba822714a488f410f98da401a03fc529021d003e03f800e81f303e40074105820a003a03ac075001d01e603c800e80a30144007405b80b6003a029c053001d043e295800e809f013c007405780ae003a01cc039001d002e005810e8013002408940b58012043a046c0090169022e047957905c6023404586910d4a1a8c6698531066e20d400c85830b0e003c9f8841508e211b4200879f2699022e134937105c60cdc059933b11f6023441a93f11d62228c01b945f011e55e4007853103b601747a88435296610542c985b7080232bc23b8489091a1cdc012934b0ee2022c18f83970572221c3978a6d14e63214522825d1172248c5b042b9963a2d645a38b5f05722d92298c2e3039a07b4683936f066d09a6047957905c602340198035087243fca67934f1de207340fd40ff91e62c02047c2e3217602ac98d83d707aa334c7f0808e811b22042928531108e14bc1348339066e34b4ab893971fc202348b5808f887216fc2c7408d908e22041348339066e4e5c04683d70a620f3c0f481f70a4a14447a8808f177a05fc07f85bf01c503fe58591a906822c1c44586f70d3e29aa046c88104d20cdc1eb853100ba0f3c19c88471a5a3f849cb852f2ae207a40fb81db0a4a30fc18e8f51177a10e42c785930b7e023407f83410cae2f6c5848b0716162bb44454c3f910209a419c88471a5a3f8419b9397079e14c4297957103d207dc0ed851102720c841dd8bdb187e3d445854c3f95a22b9c7f382d7187e2d5c56390010efa084261fcb071fce1de44448aed8ef230fa134c8470a62220443c805d016609a41e7931f033a4fe47a542699a4a211c29280ab2af214441348f2d153a2b3c57485a500da31842928ae900ba2bb4055923f0166160430f861515f22bbc69b8ca3a72e51ba134c0b30a6202ac91f8581108e14bc44088790a2209a447e833525f25b0c40194972906076c6a18d4f15ba4e7456f8b7719462dea6a7cd4305ae0d1458391cb19d9350e54d8aab15322ab416b95e9280109a6423852507aa4e5c7cc8a9f1a7e2bf4568805d068a09a44c08d37920635648c84269868a01745808b0713022c0c1348ff71a6e38aa69fc5a515f934962c08d25161534ee2d2806d241d33e60e087a7047133b65c488890efa2b1a668c69112351936041864d1a752e3e00b8b8e842f085c1058d2b23a6237212dcb0d15fe096c7a24c6f80be024c0724c4f838e069a617cea31695304e5a18c3515550406080800e98233f9cb308f7a9417144c2cb8a0b2359301e1e183971e812ffe289859719592fde2cb85131d0246b25f8c4152b952ef62db8c6e973721cc2d085488a7b21bc45a853d0e3526162b586b30cca2614ac74b918f062e420d8c3090a9644ac0d84b8190fe0ce40d0926e8e67166c535873318863faa090c12102523f424cec7f50846194c25f498580ba2ce248fc0852b9d123e30c848e90730b946a79100906722ac98f83cf120e23e46e686970d2a4cea3fbc52501560d5c1758b8b0d5e116c722478b85c630423b1c3b71cd11abe19b80e701ca5c8c041817e8b83110c8d7451d86ae02ac17788811a7e211a177c3570b8241d45c584450d5e05a4177887f0a391abe41a86ae85df17045c5844520ea05a428e8bf105da0bbc76e4727a2523c2c922833329751abe85b85871e2d19b60b491288c771e5c2a7c43d1d56379c423810a8a6b275c4ee899d129a247401082610cd6148c80845338a4e50242af85632032107441944e5810a45da1dcc5c91d790ba65a1881716950b4e4889274852f32c46e98663084e51c213dc87f1d724fd2116d4cb0ed9032645680c882174d4466a40599c5e015402c810b019e01741168727160a2c347fc8a7d0de22bf4133caff0a261a7a085c0cf00ba015491d40dd980e1e6448b8df280b3033c93387991be6301c02e923900ab042c02a8bbd04f6016406e83b504ce07241ad9589064a0ba4a5b42678216033c3cb827b0032042c02a8bbd00b203741da82970c760244067805d045a229413382e311064fd4b9c8d57277e58143b18cd10c21016602a86450c8e2ef4048810b019e017411688a50f161c043fb87372de651dc44182d328ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2545cc4dd5884e31da177c25b218a0c3c587425b84b60bbc57f425b9c42249c458825b2476096c7108dd513b334c41aa810f1e31096e49395dd160637548628b091c420bbc4938ab910063bc412d8b0e8aef2764206425b984a22c402e8b0109ca40744dd8ca515fa2a0c5438a9f2aae096c5018a0f1462100c6f893730d7e13bc05c93d1084e15da778c8b114b617245ca8351203e2c14568805d22c22c045e28a851e892e565ca8cf499ab22ac01a80310d5240da493ce211baa200c66a892716193aae69894c299ab43145874c7793325cd45064b958b925424210807f032a3582493cb951b0a23fc1ea8169113600dc19584e70ed9242e1ab8ef085df37546288e2110060bbc43e83e885df242c710880305de430c63b42ef85de242c1878e211baa006421e85bd1f5e31da485c90b1c4237544018eb5124e41e466a8c331d2638143658a8a924f3754710880306aa3dca485c2ef1c4243146ea8803124e242c66a8f391d550bbe710880305dd1d7643e88470ece1da4222875c9faf430c7494f739d56335279cc0191f713cc6682923925ed3cae3838709001d2fee51b8c5317f61c7a710cb09100a2c1a272cb010c322c32074c35d0b9a03a42724e15900a2d72701c8ab2d4537565848805222136b67eb97389aeb3cc45ad4d5b900e47f26a8c8810abd34de3cd8d7498ab1df48008c54920f406c6af43218642073c4a38565063e106ca4443218642241c1924ca58cca19bc7ff4ca18a3648b2644c4210f46172423a847109b63d2242bcc33087a11cc19788570ed92afe409867d20a90bbe3cb8cd510fa0bba497d6b1194119c617186708edf1dbc497833c94a73224443490790fe36b4a4443138626224678183b5120d0c4e75c83131926021c1db85670e6a106c76e43139d72294c210855f14ce1cf439b831b0626224446b94e71d921e7c48c4a678e0a3caa529ceb92171241e32a8f031926073c483832310fe4d24a4449079e06073c32a8c930aba294a463c8a71aee0b944838f030c82231c0e78e150646294e39e8d0d1e55241e17288a71aee3ae497f87eb19261fd448c80872ce24994a7348fb8b4e19948f280b91fa11f863f08ba689e3199c30b84f10d7923d6455839491e322b41ca40a9997e16fc054919f0b11227694895f890ab1c0cb274833a5c24c64397482da36a2d82187c5cf061e1e8c95948118c4a2512364c94f0bba2db2229c81114a50c3e22988f510062c142e7890700ba23ec331929111e220b4418903325662274aa08771067e2afc4198ae7194a2b5c56e8d5b15aa215428d830f0c261b24325902915fa28d438d8a67080651cc2cc938708d92afe419805d08a62afc54b82f5120e173c44e833f2a8223d447d9291106220b44788b0515ce2154325830e957f2afc47a88fb252220b4582883315ce56c45844abfaa822ae253cc05b1ba924be417936e91f723d449785cf120e45fc71088fb0b9e241c9a091731c0634da47dc92f079e241c2e7889d067e5504710917f08a62c1402e88fb15cd24be2298b050b9e241c02e88f91156228c44e917f1c425504573833f11f7333c42acaff2ec623ea229c8f50b9e241c348889d08a600cc2808bbd14f224ba229c6910b9e241c2298f39272e23e2229d3330f2e241c2e788f510aa22743489173006e20fc43c937d08a61ba453cc0d11c252156348882d1056215401b86e902b6056479c8f7291eb329447a48fbabee40cc53c48f5a4223fb448383d115ce2c142e7805d241240cc959889d1c060cfc1aa88f507aa23ec3488aff0f5257dc53ccad114f2146c8ea8abe94f32c246a88b5b14f22b126a8ca5d146a354247ad29121b20f5c01b85011c250f464558dcd11ea0f44948521190665d8c57351b791ea46dc9485209914653ac0ec91b7006d475659e8a79167120ce48388ab079e20cc0a08dcd1ee60d5c34b92910d2a0abc45582eb26f24f9a8e2c7072c9d340e51b8c850e3622d42018d028cf7146c33d80970af130ee30f8c3a84573f84b9b822b006d46f61ac84e481cb005c50b850d0ba23e4c23a83ef2f1a587c07251b98d1e5cda8d7c69324e144061a7910081130224b46519182c64d0a499c07901c90db621a841312650486332861914da29ac53a8c851a3e28c445c82731386166c28d857902423f444e485e3028a01146cd836d2a0128563ed8cb1183e28546e94da18a1a36827b7c6251edd461648488ab1dce4a4447a517b8d1e3a4a8bbcde92c9e0ccc383876e85e71e541794f838b363e0a8bad22119313e560f89411021e1e4c78c947d02ca00dca6582a7044617dc22a886690cb21947ca883a96ff1e4448288bf104a2dfc647886307ae137401b5153971a163288fc353223d2e3643e8b8d108d447e0558b9f28fa44162219006a1d702ac0fb8847197d43a634192bca1bf5cc458650d9a52223ea85dc7930a06218a85bd0b702be02d285bd6c102be002a854c1c30645422e1658da099ff33fc41091bca0e34cf419a5053910e321c95b502d8b762e2a813c6ef146e32144e48cb520470bf445b45458e2a151280fc9171c413fbe2e291c49fdb241c9084fcd86a20b8c0fb8fcc9faf0b8c1c488830e0e003a7e6c335182e3ef60b2808c9f6317349704fa78b9238827cbc19503a13d8647f92f6982b1e7460a4f4988425de42878cf10e7e009c98a4f2da8c6) (ReplayFast.packedGroup 6 0x33ca1a1c78d1f4e2e54426912c8617532c1f1430791fe052215ec3430b5909c6340867d164506ee5b48ff508c503deb0f9678817f210c4ca82bc81772d2c2d08b20813f00a49e08cc080e71fec3f797128083100c2b4400183762c3c642807303fa010495b800080e70c2c642839d117226d417a97651fce00ac039809e80830c2c642839d017622e498587c9210626d416b836303fa0004317837b0c4a0d145808a9f16122bf45818e750b8e479c05f8b0480033214985839d1172129c020827113620b5c495897706960f1c07b8307000213fa1a5c041136257b40c48306861702ec5854307808232149858271073a22e425386c4817f1c4c8b1409f86f60b5c0208c85073a22e498584a7013e272413886b3136a0c1c29f80f70c6901ce0208c85261609c41ce88b9094e26c44da82d718da0d0cae3830706f602fc29f807281ef0104642930b04e20e7445c84a70ba62042039c5df0c6901064da82d7073a0c2c76889b1190a4c2c45c84a7024e0104039892b12ee258c1a5834513921edc1ba8379029a00f44c580f686970b5c05d8041190a0e7498589b50616348c33687c906962abc036912d16390d2e05b81bb01762d9c642839d11724c2c25389b505ae0c2c0938073176626fc0208ed1069602fe642930b017626c416b89c9017e225a039cc850fb64c2a020cd23136a0b5c1ce830b190a22e49858ed101761f6c020853f0a22049c30984a700be24ac4b18073068a42e458e498ba39201ca2e9cc85073a22e4312930b094e26c416b85d313150b4e68a8b3923922c6a0ddcc8503760b4a4c5c09f13910dde3ee8b1683770ddc642839d11724c2c253805d05ae2c044e486ff0fb606ea1bbcc85073a22e430985b9121201744d888b105ae03fc580851b0bbe2bfc1bb86910b5e31c41e18d6d0dca423c282815923dd26263778b268e6316ec85e466da0022d620ddc9b120e61edc0dd45d38bbe412c0c496d28b730e7464285b918722c0a2dcc8b100ba32141ce88b909ca2cca0ddc0ef06f102ee05d8d22813f09c44c4809e817702ec02e81bb161d1176922866c81770e740dd845d0b720c3c45880bb0b9232ba2dccc8518a622c459f87310b8a16e42e98b210c3e2f5a22ec1bb190a2c3c02e830f08ba1e748418b4521262ce222ec1bb161e32141ce8ef721c906ee0dd8c8505a70e7487241bb88ba06ec169898b16090b4e0dd845d122217144da82d315724104532498b8b8a30520ddcb031b0e11744d88c85073a22c416b8f71261622e43e484a70c26348c386879d207e06a413887391dca252443b898b005607f40dd84e50312445480c503f9a460e7422e89b51da20cfc5194d87990a0e74b1388b111b2388422ed1b5190a22c417a836308ba2bf406789b5190a0e7416b90e5122240fc88c833f1b0e2a7a8dacc85116203fc72f5083990a420a691cc852e624c2a389c05f061606a4a9b8d230e7d027e389809ea33f18946d95031881a40c4217517f908e43c2888c2e32636475c82850d98c263a5674a88b4a087104c97085649f5f0d4c9024f318396259273cc2ff173539d63ca806089e713cc33386bc9c1b220495388469b1b05c404a970a987b221c61e884a9b071cdc71887fe9a5349a4381978c9a3b235c9268c4f810e324a5eac42f2062102a5dfc42d099613442f04b3d8dea285616e8a5c901313cc4048c4e8e63363445c8b688db3462cb9783368b3301e42b242178fb228520d8c285027200a20c0c1810f2e3cc20c0cdb9029306040a486d92626006458790c50362033c5688b0d16122c0457e861f0f9a392c5418a7d1c46310c55c8b070ef6547410b4149a6261b6400c81810f462c3cb94819102921cc456f8ad315aa2b5c9d392031a524a1a0a4cb3d16c22c7c5978ab1240616645488a03141e3024b768f65195e100c0a4473195fe2c2407f8b0115fa2a7c73c8bbf24051b660c087a31e6106c63d187011ce9060658786d900aa360c0d8931321123d442de87a3218a312400c90431606060458d8abb16322f54711873083032ae43d18c49218a16f47a890890032410c5818d1d1406388c5848731030223a2398c2eb114e1bdc3bd874b084e3ebc2c790ff08e612cc19684ef09f650d41c68a270e721f243988e0c9a3b2c1c5eaca911e6e2c020d8cb0f0f461b6402a90c518921c3454b8fe52626555c1a090d922222ccc5608b15154e2c9456c8bd524623afc30e86211522025450189b7141e06c468e8fd4a2232bf430a8b009c6f3bd42ca84030d7a5b244cc4e17952a28c45488a0f14063bd42ca8e371c2d43667f28a97003243645998b15154e2c9456c9231177e39e286cc8dd177e555c46e8a91152a283c5188aff0d7a15d4277842708de40de201854715f9360e36c8ae7222631263d18d828db3015458787a3189221dc43f87010e0a1b64682835124de164c2de8093152e3f946798a91141e5c1a624c7a302ea4a641db8db10f4605d494c8025189200640e39037082a1cdc86c86d9253e0b8c6828351244a49bc2de93aaa1b31e8c46092f6a06f1e8c0ba81c725320edc03d8670a05340a473f410b8f2e14940855029a4fa2a0a0e2c1c50051407604283208c93017c338450b8a1619227f6c0790ac519263248c569ee7494c0674f39a8860e32778c03500621ac2710c917209d2df63d184211906036c5be4097812e)) (q (ReplayFast.packedGroup 6 0xa7c2cf81971926020c0968a9b15660e4c0258a9c861b48ec02f887d10f2155439e88d503520e5c1868888a533194c7818641114e50d4a118cfca50b10842cc953aa50721f42b1527da4822d1293ac7ad0a1211d2938c77f20a948e60ed96f4a37b2bfc2cd8b02948f005c1ac9239148e46f271ece3d111149b621d850308e524ce0ab815f01cd14d64028b6d176e42ac4218535175113ee00b835309f600a499b841304fe07a4b0f893284ff08f413f823e89f7107427d8474a4cf3f745f586a902ba039a7c3c3531f0d03963d680e4a4cb1e4c412868b298d407e2e4901e9027204c5cb52618a4a16cc92e8d330cb902be47f80ae9ae738c439b84751ae61ffa92cd47307752e06382870117011b6e48881490f46172421083bb08ea1b6c92e515f944e457a8c8ce2f01222df40a4485f879e4ac442f816723212ec65d896b081c300d401886a8814305e405080e0a46720c467a5103a632159a86ed01121ba05c274cd1031d2630cc3c988271d313b0e7619304a107420c3f99304864f09241228326a18f172443c88770f464eda7dec6630c123f923ccc3550f32272a644c02113b917ee1768fbc89b7401cb27926e88e3003c91293aa87771084238847509b64a6c85893b687074e5c47688ef09d905660ac83bb026a0f0405a85fb06660e0a3c5c5c90f1634ba624c4211466431c3d190b10ad247cc9194b7d9a8202446248c8916fa006292ad473191134563d386551a29494e3d390e1132a34566498d14822b045403f46a38d465cda5c0c7032c3e2e023f3c0270fcd493e1e18602a49b0b8c8804751879e1d4465e501d801e158a7e6c085203a527403f4dad9b5a3f3403f4985930a2caa6fdc5251bf5490e20e909ea47715a42b28f031a1a01fa5becb7d191148e60428359280e5bf2531c7071cd50dee440837a8f0348e43c08a62a4732b1c3bb8b56a46b27545cb51ef884647ba919c0db00313bfe21084bd096a3bfc4b2432fa00e0cbcb3c50af8046055413f8bfc86431494042834f0b6a0c82796c7a1069a3cb2853c5af215d398e92d85669793021c5338bc9005132ee43e92bf00fd2cfe0e687a712c906e60dc873c93fb194c21849ad90ee54ea406cf03050a1aee3cf89648d7316c46fa46a18b124ea4680449f9e960aac7ba4099929a026448e4291965e16bc5a442038ef2080c37b880d2c0e23745488a8f1c46253c3a584cb16d9080e3bc880d135a1aec6848203149a293c4a78931150a295444388b510821ae424f42038ef20a44350815312a226445cb880d16da2edc4fe8a83150a388c4988a591b8a2224421818d0406078a4fec8b7116a04a4132849917651aee3bc8a91151e2a4c4988c85129e296444388b516da210424c86bb09ed26b63bc8291101a27dc4fe8b3f135a237482a8e9b214e2a3c1018c85129e0b0445b8265176d1a863bc82910dee203446f8d2b0c06311c6a28a91151e2a4c24c84cb1c4624c4642894f14b2371444388b7176e210c42086bb04ca080c3504b3f8dee277c4a681530d06180c59f842c85231bdc406829115263a3c14982991976398a148c80d14b2291442182911b8948ae4068a7314d6296462182931085488638187052f1948464018725062142e68f990b8a2c70bac8b180369adb07341a68d6d24d947be3f6873ea3cf2aac2cf8b28a3af2aa42cf8b26a3ab04a431a51b58a4e55cc7909470819303240068109006222b41759163879a561a80cc0d5019615927bcd41b1d2928962e585688193149c45696b1006603240b485ef144a122c012810911e22bb40ce90191ef2059c2b3855f22c60c5c19d51638b964c627e3cfc716c944b67ed8aec845f0ce419b81db045d03b64f389e1106a06bc01080ed124144663ed87d91b352cee5a38b2d2b0a199402e8b3a997732ec52a498993122ca288acb4f01222d4a4e0cac51586270456350bd9606329457f4ce18b2a3382852cac916a2570c5ac50938ba249827dec3391f7a0cd2841d3c10b864292748c3af1d222dca83bd397066941063838709243540fe3be8b56a00752248015015a90200a2801d78d063d3ebe9728b2a893f127c27b4b399672187c58d4f999f322af45348b2a9f3346b44448f7d95761e1458d4f738a2a18542d08c609e9f5cc47a24ef79a62043c19a4eefa4861daa772d4cb294d3b7621e870107c61e34417876b29223d3a1c8c691087a2e741c894a1108e02cc7cc4b8d887a1e6c5c68b9c9ceb1e6c88f4d878d1e363a508c353142135b63f68f7c9acb1c0c7584d29886a401a691c1cd181a1cfa68ac96503963c0a486c0cf0b8a24347b9459990fa1c1438185988d171e4c3458d6510ee0a9c6474bd7962218545924b95a8ee0404b3c4b6785c607c4a61834d297a4cf4702831e967f205c30183e51a892cce3b8873716dd2c8e0198f3894cb56d445a49b18c62400a054c847087a02a24cac5b1084247cc699498b90fa211c0ca8738883722442b384230836427c76e496382f21baa44ec8ab12124614773882b1139225e8f98b709023299c2b347b78f4e073418e887f264d1c4ea1a92968d8b0cd47d7833c8cdb09f480a45df889616422e9c4391a0e16240df88468a7f0d343d38f2c86f30dec1bc44ff9dde34a48e7437ba62206fc03f4379810a4c440e4949e86eb401c2098d50841f14942e69077041e057491b434b8cd2) (q (ReplayFast.packedGroup 6 0x1640ff84cf217a01745808b030c520e5c0d682712cc22c1465e80eb0d6a26bc5848a7d1cfd09c61cb805d1602217c6d841ad872e016485e805d16021454581862901da27fc4d785e301d632f4995966081db0e5c02c805d16021454581862901da3fdcbc340ed81da168c2a4864915a103b69ca85951be2017c338978480df01640ff90bd00ba2c0428a8b030c5247245418a7d150e280c50789af1462178c03781ad14ba0124138932b01d909c638690bd00b201745808b031fee0b649ca8595265a44acbd1902e835b01bc386805903fe017458091c9150e28c458190bd0c522a0c5078a03265603b47fb93950b2a266473b937281db2b543d18e3680df133c584903300b2017458081ff217a14545818629099e472453e89af0bc62974024806f0bc22a0c7608ad106a234143b880ed0b2a2ca45938cf704e21f749ac89d1157a06cc0d683df01de0b82076c5150c5247245418a030a92017c42f8d4680df016402e8b0103fe42f428a8b030c52133c8e48a7d135e178c2f08a8714622a0c5078a0305ea2c24076958b14ba2b9c16a83cf11d201ba076c9890b2a26649b9804307da39da037c5150c52472453e89af0bc617845418e231d820cdc19a809303b601bc2ca898916522c9c6b18ce513a240a41f280ed177d01be28a8629239239245418a7d150e3b045018a0f1c4626bc5188547221201bc8f285e10bc613ccbd183df13122ca45938d63028620d4b8548e986aa1d3a267d2f300b107fe02c85bd25e601642de81ff099e01745808b030a7233dc3a78351262e217e0d487b996122c148148b068e9f016402e8b0116062c245828b0715a22ae40da902883ff0164848890516120d5c72280ab099e0d7c02c89050ee22c0c31482ef20662804b988a83150a3c7c7608e2314b2293c2778843160a1c7448282ef160e2ae471c81ff17ea2b443a784771336109c1c144cfa626133c02c805d16022c0c7a8835116122a7c5688ff714062a0c8d044cf9dda01621fbc9051156217c096405991d22c3c29c84cf1602033c0c88a2b15ce444c1fb8058899f2c0c58786290a2a19a42678363122e310c4d788e111ba17843dc85e2922f2c0c458862913fe29f445c9677072e0b8c48b44cf96062c3c3348515116218a4573814d05d627fc53e88b9072e133c568891786a20c7c02f85490b263af2267cb030c5214e44ff851511d25df4632414d988626bc47088dd1fd617842f1814d099e273a474cb0311d22a3c64291a1161123a647490bd2ee214e45818629161e23a448b81491612299453e8c432eb5245e4588355122e30b2474c53911d20d4463d88b1030123a64588eb5175629f46218a8314062c0c5878539019e2c0458485150cd2312c72d88e8989722c448b9090975738bc58186290a7205245004a5588064c92524c03d023603d24d0c2ef2af924360368c3a908b292452e87bf0f820b7423f847b048a2eaa2a0c921138e239a130cb0d0b9e4fcc3d78ab9161a024458485cf194e4fcc3d18771061e15044868b01161e1acc5688d5105b20b6c16b8ae718961f24582880722c228d451b8a4914aa356c5fc847d08fe11ec490892513f2268427b8261108935462a08b07061e2c3c40385cf27e61e8c3b88541121a2c04607cb050f9645844ac8a350a3614842918c0f1492339c89a8819130932e633f89ce99072a3c4e18a91140618842a4811b0bc531263c38d9a90af16cc83c885719052eb68c1871e8d9b00647dc8e931c5a1e5c3664ad789ce0ce4552c16919a52a262e48c4893a7473c9374985924243d2460c19503f51d6641890791fc21d64a38488596ca2d7c5ac86f7100a0b3a3a9c0e111f91586455803107a6561a297c7030a5e380a1f8c70307e21cda173c2e7254d155e3f692ac8aab267c5cb445f88ce15a2223c98516890b4609790b684e32c948148b2a80cf019c5d64201a7565b3a096c8ab028102666e38a75146229ccb738be92f46102c04c89d6818f3a4c21e869d22f1012e02580c7237a192c2c9930511aa21e42af84031612047e9208b04818f012c8de92970c96164c3e480c71182243c09691571aa2157c43e8511284a01fc2948f1505a2021408f8b5516c62b943788b85230e29b456689c9002e30ac70381e906a6274a08fc2d1237a164c4428271169e080486490550ee22dbc08f81eb002e3c9c23a8507005109c616880850a7246f42c9888504e2560c00b81e906a6274cb7597211c0e00a48ef95e11db634dc22342718efe2e145368a6b146e253c6218d0904e219e465c91fd0ac23ed2186c1f707865c82168c59f23ae3f2c5528ab315121dfc33c9054825b104c2ab8403237a031c48788c10f92012c14f80790826100c4878885025a2dbc3849598825b545c44440c78f92012c8de92970c96164c4428de511a621dc43c887b114e157c201812d018e117c280844921e62dbc819888929ee29b2063c29f237a164c37586e11de203640638ef9066d0a7e8eb92411f9504b628690cf198d012e8de804b02723b2464982d10b2621f443c8527284a01fc75c8557244e4c6439b877111120c345358ad715ca310c3a991072461012e8de864b0b26012c0968879284a23542cf8c930106225c54c412d9d9246f2025d1bd00963b2443e94250aae1cf42cf8c9301062a7a025d1bd05a2192c76488791102509403f8eb911aa) (ReplayFast.packedGroup 6 0x21c60e8567115e04c4528848906560f3457bd4cb043129465e5825686871e3438080bd276e172c2e484211ac2071c1b041998f1a1c0405e93b70b9600642e484211ae2358467889bd0686324c7818567010e01f40cc836113c90d0e2a88342937b02f4a9484210f1a1c046788be51cd61364bbc45518f1a10846b081c7017a35c43808cf127ca2ee42b3916d1cd6003a1a1c78d0e0202f49db85cb084235c4678905d27ca2ee488140bd8aa247cc2108d710f1a358405e8f971e1a289c292888110f21c0467887c913ca29443f58343137a2e4c2b493c124b6444c79c8af716fe2be25c9c5cb06c1294644089e50aa21e348f980bd14a200645c985c906c12e4e210878d0e0248ec6b94a518aa210846b8878d0e0233c42e593e50ad115468f984211ae21e346b080bd1f2e33d478688810e0233c42a88b9314a25c849cb8dca94a322043c6870119e247cc2108d711ac202f47cb8cf50aa22e4c4f28f0d00fe21e400c931908ea3d245dc8a5106c12e4e21087fb109e020c71d4b7fa37a30424f2c78d0e0241c42108d710f1a35843808cf103e207dc7cb807f1d664edc2e5801916fe021c00789e500512dfe731922296e70ccc99e4a9b8f1a1c0421e88470166593c20a8e6d0801299638291da9493059c8d14a2f80fe157c2b1841d00fa00a24ecc07f203926de00b823b188a07ac01b8079014121164e482df1089262626a880b172d2606a1f929092e329b44e18c850c323d14a28812090331fec49f453596da206423f853489af28bc5418a911e121af445a88b909ae1284a0b493f8b964a1210fc21f17b5245ea8392af067924166a98ee7006e3f848a548e99d52209464782f309ce4e5a450d45700ba3e7c1d782e51bba2dcca3f8e9128c20d6498048998fd6419c3c481cf25b1217e19f946307fd185e2db86168fbf44f45884617887a1e4c6f3852b108e598a27ac3970ee2294a278cb430b4e5d1c2ea8aaa852b2c6402c977f16b5007e00f84f121561f7c27a8617187a1af414a866b058200bc4d547bb91121ee64d38a6c8e9f1e7c21085c30a1a1a3c23a81cb00311b6e649808324751a3e3cf84210b8614349e088971c7519265ad8b43261a3d1231dc4fb18d200da30dc47b0c3a17822eac7bb0b9f2844423414794ea28c45358c43028d16562d29130899f241c2b185cf0ac901a61f48b07099e01a42ca8afe8b9f12e432e81311799165602c8afd0a4a51a458788b10772172458182f50f560d5ca398ab922262b9c2ca85cf14fa3214621829719623cdc3bb866316022c1496682b88b9f0bac2e487a911320bd44588a01116a108486387c90c3634cc99b8fdb12ca406c8b185eb05591656292861309ca02742b188ad1a150c16316830480d3016457e88b107d2133ca3483b9067e2c1c58787a90b9220f4581856b194a1eac1ab947315722a7c1dd859d160a1bbc3bb81b50b2a2a445478a951d8226dc7118c85146224fc03495ff2c66597c6f74595994a449a14bca41151e0a5a267c3e91606133c587805d160216542e78b050f7206d467b8ab88b9f0fa42ca805915fa0bd42d1cdcf24aa28ca2cac0590b922bf2267c8b100b22bf41f488d91c425b5a1f4c8b1061e2c3c16781e52dae0b862e28dcf061e28cc82794730db50b3e02c8afc848f1c24383978d1141080601b868f1c2507fe0bc80a701cd016629c8059061e173c0ff8c1519ee05220ffc05903ca016418781ff15ce2c3c100820b2a820162100c0590a7222c418785cf04022b420ffc05903fe079402c830f161e14e40c88b010c3e2bfc33c89a0840331d40c041ff83fe079402c41ff80b2173c67b853900b20c3c587863b1f4905be29c95570d7a2bfc2778da7133103b637b83c880df2414647405980de26ec037805901da05bc0d6d4d91fc105be02c806f01da06b40b788fd10ee0fa20d6c82f1062537c9cb80371e2e524442391f7220a16420b7d39701eb2fbc222884722ee1642076c06f00b22c0c31480ed2d3222d43e48a2b16fe22acb3b40ed960618a45438a310a72555c85e8aff0d7a13bc02c8a8300de017458085151406151c2018a0f1332109c3cb89d927a101be02c805d16021454581862903fe42f40378593048e0b3c48280ed01ea2a0c5428a7d150e280c50789af146215242f186bf15fe2c24279803d02863b2c84d8ed315562aa43ee8be881eb03b41678059120a2c0c31496ba81db01bc1678895048e07fc02c805d160214e407a82e32af203b48e48397063e05bc9379225040103b6386806f059e016448281ff048e164c85e805d160214545818629150629f45438a03135e28c42a485470bc2178c35f8aff161203b401e849707be3b2c0d6902f0df62aaa07ac70d00de0b3c44a805903fe091c2c990bd00ba2c04581862901ea0b821f6d2a50a8d0b868e49677072e0bac1e78d7b19790b3e02c81ff048e14e4037859300ba22c4167833f06a2260445583cf07ee3f7a07ac5150c522a0c53e8a03141e26bc2a48547160e17842f1803d092e0f7c20686f7023640bc4eb895b12e20b6416e8a9b15aa452407a42cf80b2091c29c8b030c5231ac44d87710f461ea43a7931704e206a45c942478baa01ba0d6c5150c5247247248a8314fa2a1c50189af146215242a385e10bc613ccbd1803d07be050c206902f13ae25c44a68a491016091c167406f80de)))) (q (q (ReplayFast.packedGroup 6 0x644580864f10422c3c7f288dd160e18545878aff0292338470b8ada8f4b00cc01891628c9f0ae44588261114e0644175864f0f4a23fc1e78dcd0d4e158495a47a59d522c3a353c8ff0259193e0c88e4c89db024458443559eda47aa15cc2b90c9e208215cc2b900ee464215cc56b11620984048816f03222c042a7825b206620845878b030cd20ae40c28afd0c2a2c1c28a88dd15222a3c711895b13861ad42f08049160a1e0467384cb07ca261215cc54f104216f44588261114e05bc0c8884705724b3ca83870b17461ab41fa8b8b09ba513a0b7c19108b20d54410816e86ab0d540c88b0105d638bc1de81f1277651f42c9931f0786024c5878c291d522c4222cc2cf161905be5808b0f1162024403b88a704c2196c628870d1b9e38bc3d2859325863f943538a9719e6326c57e8a9514622a3c4e18a91141e280c2c98935160218542f185e10a8e1af40758477080613bc1af916302de11642764c9b812233cc54789c31522283c50188b104c22b645a18b15164a400430d835f133248bc16c8c9b085240ba628c8b104c22c0c6288afc8a6b4bb429a4c51961e2c0433480911162249c58388dd0f5f2a4454a8a3116122c3c30a866906aa0d7c67b87af18a2164c35f8aff1d9633845544ea980b22c34048892705d60984580853913761e5c2a78fe52aae3aa41aa947d01263afc57f4ea980b22c34048892704c200645818e9195fe185429c955724622a4454a8a03141e28c46ff840302dd153e3cb8e2f0a9d20de00685291ab20fd42af8fb10acd156602a88b104c220847f28091161e15646798a8f129e270c17782eb114e184c46586551ae6356438588370726090c5848a2f97f22c1241bcb0101d6002c2f18b230a36090c5958bf9164d156602a82eb114e156478186551ae60ec46ac88d10e1609f41c98b2300151566048903d05d601dc45388cf20c23c542ac4821914e024447f88368ab317247d3856926324b843858d5886272b441898afc8a47299c20d4521911606bc0da8ab90ab229ac2908a5d0dde2c1a290ca6b188614842918921161e19a463988dd160e20844e38ae68ab329ac6218a6d03e21e54587866918e63fac46e83c310061bc440e8769139221fc38487070a36412c19e89512c9e3dac575436d9e0628ba0abc36d2d6201e405285592cf2055c91b4e7b85c60ce4977926e8837159c20d84230e6a584a407c779101e4e6a28fd0a305b6147a73bc1e3031a00146d14e6d83fa1df41b090d699df0bac73787090e0e2bb4b2794bb067914c6171909f0a6233ba735c34f05c6427c29892a29cc707dc52f8847191a5e32396ca670e5a5852730c5b10951204643e8891084620424e9c7050e024884b0f834f13a5397629796c08aef15dc5cb471590de1c549074e5b85ca0d3c1e78531197a42dc19b4e45810a590234dc7090d3538eebd1840a9c731c0c9a44e3781c24fa2716c2db1249384e5368a6b190a310c4a188dc82e73c4c0b94e07853a273a701c5cb145d379631687d91d29369e3ed839f1ef532be309855f195d11e60e384789af7092424c4d738caa4a626b8c12f016915860b185609ac7076ca9e45cf8b9e363a6a9c50d0b6e384a6a8c5c7069e3f32517c07f29f628ba6a7c7a71e6134c61d78b669a171434484926499e301e4007836099cb01fca7d89d896e3170c72e8b70994f0d3c4f99605239932561758f3918eb0b441ca4c4baa6221dc8354c459d723b2228fc51f139125a65c48a6d146e20d45398a4514b2253c3bc91610f9649043df88431a9e2fa44b491a4985b198c82a4c1d82a6305614e8956982314343cf886298031df4a8e86f719fe307c8e98cb0928343a43c38b9711ba237c14c84998f821f0c37e8499099a25025f7c0012c712f6e5ff90e908812f3604285c718012efe03f8c9513b12ee60df831b00fe158a023c04716f511068a8894d0881291e2e58a468c77172c3d6863a9757280c4ad82fb232513fe3d384fe97274a4448d4b7f85a20e321e8c8a712060f4441b88f910624a4259bc9092a0529468f48bdb272d245e45583cf05d620ac95a8beb02c6245a4f2ca6b1a3e29cc52c84d525423bf46cf49bd96ba017459b484f911629ac6568ea31769122642385908687066453284210f1a1c046b88cf109124f9485c884f2d9e0d0c775492f94a20e2a1a1c0bd033212244278343125e26f46e58724937b066421d8b86909f1e3421081990912358421b89bd043a3cba1a1c1990f1a1c0467884211ae212249f290b914ca02f442783430e0227943c6884f08ba02f49db85cb0842066473d8cf11ae212249f290b9203645b45f086091a6222ba4f2c199021e27940cc878d0e0233c42108d7109124f9485c8a65017a2dfc1a1c025177201f445283431cd52dfe3c68701017a4edc2e58421033239ec6788d7109124f9485c820d1dd50ca6445832893cb1c0405e888289131224427c701033202f4087888289131e343808cf103321fec05e8a6510f6491c244884f086e01f407c484f83321e342108d610e0233c43158f2f109e3e32244d4cb28750d0e8be848c8363406c0d883928467198c7f288ad281208ca0ccc78d0e0233c40cc87fb017a10845bf89e509120d0c4128e6120ba18ac8738037010e10dc07c4b7f85c60bb482e44898f1a1c0467881990ff61fac05e84211ae22794441834320ba) (ReplayFast.packedGroup 6 0x2c3c3348cf31522388c3a6874b03b6109c60b92d12bc205943569471011a0ae2187c38715f9091e01180810ec502be4f780ae81bb1f0419387be815f2bfc7d684591f5a2bf43cb956500de03749318019015e226a06ec0dd16021e5cab282471ec22c3a123c24d0f2e02444588ca50ad605244938e90830321fc12340dd80ba01547d68a2b029203740c042e180b2015458642b985c6297c238926e852f01bcba1426191fe444a126c149160503a648585cd029201bc0748085123e19c49ed845e83cb0d4447f90848293098402c8afd03ca51b40a4826111620c3c587824d14b65b5a126c351061e01bcb94414986860b820a0c555049904662e487a30775042e57e86151605032627584df0dc5022628d92eb0af101be044947306ae0d44037805505d622b40a4852711061724299802320860324382870109521e8cb07890707760f2c8da40c9829201bc45685c90a66008c044835706a2149c08593190aca032408c87a9207503260378055161a0174044814906a20d5c45685c90a66008c08593191b560bac29388832506184c5008a85149e06940d0924b030a5cc412f82b90dda2c3c064836311e217bc19e838d240a0e5c1409737052e3efc01b8803051a393c33a8673172e267c12687c0823301bc02a8b0d00ba02240a4835106ae22b42e485330046042c98c8dab05d6149c44192830c26280453e8c4328e62c3c1e19443065a3f742c590bd11c1042e044835106ae05242e4806f0a4e22b42998023208651cc175888301921c2cb0787971b6e0f2c19680372cf21b442ae9336811301bc02a814900ba28cc2e4889f0f521fe404483b880ef008c0978e4680df01dc1e788ab02920bac085806f023236143538f0309d615841d89219006d0466037810b00ee0f3c18788ab05d61f9c08c813d05a24b444cd90b7268e23d208cc3cf05d62ebc65e8131216e4cfa037c10b00ee22ac037830f02920bac6b987e7023205041688cbd0e5204c405a42d1827a0f020a0c077079e0bac968814d1335042e03b88ab079e0c3c0a482eb05a2356408581412c9e0fd492e414180fe0504b60920507ea53c20a0c8ab11ea36dcac38f050ea5042e03b88ab02920bac6ac807f02160f3c187899b066e0d5c48384cf1dbe159c44a83f5028223dc57692b485a301dc08588ab00de0f3c175811905a20cf46968f4b268604bc39480b485a301dc08588ab00de0f3c0a482eb029a4c7c9688357120e096c76f808c84b745cc0b3948c829b22ac0ce8f4b05a223d208cc077115601bc187825b161a0f3c0a482eb1e2e1c240fb924b26424c7c968942716122fac1ab8c95025a1d44121819711260e5ca2987392c4e2a145278a2e82170f3c18788ab029223fc6c286a710421d6441792b517d63c5ca83407782920bac0858b0d00ee229c0a68d5907d21c1c08c849509da406c2ac88d507260e3c13e91208ab3042c5868149029a15641d8836c8ab317240a444ed914e05241758d590b924a0a24ac07f0b9a3fb208cc10b161a052432a861304c212547f2809107d2249c45382eb029a35643838b01161e2bfc28d9231151e270c2f180eb0f4a05fc08c83572c3e01e42e680e28233042c58680910292249c24a8aff04c22c0c781825f0c262c3c580836309da046224ac10b161a229c0a482eb029a35641f4870700fe09842d9849489db042c586814907d22a7c1308b03114e0bac0a68d590e0e01fc2c9859d15fe1256b278c050b1a541c69341198cd2146c9188a95130617842f18a311d7e1afc35e8119204a125487743e982162c34130814d07d2229c0a482eb1ab201fc03b85c906da008c385883720861fdc2ac43e982162c34453814905d605346ac80770e022df451985c90f4649620a6c10b161a229c0a482eb1ae605345ee852506862a220a6c10b161a229c1f4924b0e12053404887971f223c2c1e58bcb192a5be21f4c14928da042c1308b0f16022c0c334810b161a01dc0488b0f19e62a3c51b8b0515722c248b08ad0829b042c586826102920bac0ed81f7034207a4a328c8b029a0ba60c896db161d064658680910f0244545a6877b15850536085814905d62c340d094650a4a07dc6b98a8882170fa4458810b161e0644580814906c605342d987ab052e19a45808b0f2e6252a454788dd26d62c0430c88b1161e362c53e8c4319620ee41a8806915b90a5e819973116822d0c5608777052d053658090bd2e622c3c1fb8a7d188623740a682e887d322c408581491c4222c4085819102921e742108a330b9251cc1dd90c10a1249820c8c14906862c04587810b2e620fdc53e819106c60fa485e8b03029b186457f851b02990fde7a28b0287d31e440a4890b28da006442b41919162042c80f81488217042c0c88b05068605221deca270bd60e2a0c8c14905c22c14085c19102162c0214bcd03052d042e0a483e910f221dc2e28b0f0f323fbc7ec810b15fe0bbc38697310cf248c44d08a910c263b042af84031f690ae6a368148832305242e28b0f16020fdc4888b091bee0ef47ec81910a3a1b320c8c1490b8a0ef43ee870d161e0bac57f8679032201fc0fb82b915a236b49688c0722010ae615c8ab887ef05247d383e88573455466441918fba39bc2f2905880df0f3c03783f682df153c58c414988b222c41308b0315fa0ae427680911162098412d807702de)) (q (ReplayFast.packedGroup 6 0x68c01b4227809a090c024889d032e094c175805d079e053498f83610e0a1e9c7c08230841f222c536894f190a017458096990c3e2ce43e6885080930134107948d025a012405987d1006d012617583cf00ba053498f8b0d041e5234096822705d601741e7814d263e0cfc0c280930092222c5368a6b190a253c68f825f1af2093212fc803012601745808fe923ca09342ed87c70f861bdc3e68b43104a288a126c09300ba22e47258397144632f4415815f006d0126026805d16022cb47f18b3b168e146c7f48a0d141e270ca5485e30bc21f6c3da89c91e1201246bf4227809a164c5408b6b01a60d0c1dd88531235083e175805d079e053498f88ab02ce3f8401b92b5011a034c06a81910f3e3f720f2c38d1ae20e520d1c0c905a2068c05a8cbc8357100c9714199809a200c5b28337067a0cfc6b14191809a37345c988fc82ef382c6e34137802e1eb41a9805d0a1a174494881ff0dd21b8423a8137097218ec32f416f904a1e5466e8877236d05262d285470a9201ac8b441198cc62c3c89380f1952224c41f340ed8a4a159419183f50336593a074d51909723914988940d24d64f6a057c04d0ee22c2c3be8ab918d2005c1e185d10b7e172c2c98037015e2b9c1e78b0f0a062c0c85e8aff15fa1dc407684270e8e11bc47284031522280ca1e87eb01d103b66748b0e81d3229c3b884270e8e11bc4728403083e2a44a1a8a0311aa184c77a40af809a0d4c27f8ad10ee231a42e88b030b962bf42c98b0b06c60f6403480af12e62c32073c04d0b7e2bfc2e58afd0a26174458190bd16161dc41a9806f160e1de458484ff15a200cc07383c3272e0f345878ae719d21d1c3a28dbc81cf17442df8aff0b962bf41a9806f160e13fc56880cf819e10548038336819f411c2898b03066e0bac39b8ae70fd61bdcac58b0c819b005c03785d518d2033407481e9019e3a7c0739047006605dc93d8509058d033e05380ce81d3005c11e833b24ee0704067c0371e4a587a066cc69002e5c8c01b8e9f0a064cdc199847307de08f40e0961e8123172c1dd406f83e2043c380907080d31dc45818fe7067e01745808091160e1dd458285d5002e2bfc85e851b00de1de45368a6b1612347c057952b161a13943a2806905ee2722037c33f1fce02445838775160a01743b88b0316f62c240578b0d09ca01ba057c05d0fd6228c480893f1bb637749dc813d10fe1c1432c80a325563bea048c77103e23bda037c05d16021dc45818fe7067e2dec3ba8b09160a175400b8c6915fe42f403483972cc222ac1e78cbd05d63d1c3068163066e1aa494584dd17c6587a034c51b067e22e47248a8302da283ca9591e50e8a024c5d580e700b3172c57e405591223472026c04d029201bc57380690b7a33dc88980910a7202bc0678059161a01a402a804d029201bc47f88a32112089a057c069012214e42a7409180d202440b78091160e01a402a851d28da1b32048cafd28da01340488741015e01bc586966100aa01a42d9824d0292576402e8b010c3230e45418e230d464e5c0668b050e461bbc29287731472100c6998565208620cc1069007084e5d32066c0690292242c107845b18fd02be02a80690b6601340a485a2812301a40268b7d00d2350405788b100d235043a0819100ba2c0404880551611024602a82ef009a01bc5738ab901222b4416b80cc81232b444398c0e80d301a457e806901d203b4026814900de2b9c048829506be444a048caff00b22c3403480e9019e2c04126805501da2c240488ca501e25dfc58740f18c2a33cc6708e1681db01a4074809115fa01bc57380cf152e2c04126861505ae2c1c0768a9e81d301a40748b0105c22bf2074c0690292042c0348afd137601a41678b0d01d223fc58780690bb22a5c0378ae70f2e024416b8055009a093454f9725021e0f2437694ac81d326ec034809118d62bfc0378ae705ae0524aab804d068209342ec8a97194a2a7c55c8c6521ba281c62c89ff073206ac4d785e31b021782048c04d15a101a6a36809101d240f4026814900de2b9c568806904c22c32074c09100aa01340378ae700322bfc5688ab916120b5c057805d1602146c08c80cd92b22c12048c091015f01bc5738149009a444a048c055009a01bc57389bb1f4e06641a088ff161a2c245828b1315a1015602a946d029202440268296812351a402ac09108b10136026835d1a36013402a878b01d1015602680af06be0d7414d8d2f049a052403780cf16022bf402c8b0d11fe2c3c3348c9705d233cc0ed8a91182e283c04990fb15fd013602687a300aa0d4497b8a3308b202441834055809a1e8c1ad838725e21edc0e6946708b101360578b07015e40cc126806f15ce0154580825f0a72016430a8515161a0244177835105c6033473d8191009a061497792d10bf60f0c0b281e507b22c3c146866919e64dec54782df1d6e270c35a85e101e20f942658b98819b0d4402c8b0d01222c0412680af029231ac63d88ff1fca2c3c3d78cf280ab02bc0a4805d019a0154788425f815e40cc126814900de2b9c2ec8351061e2bf42e48ccf1a0a1dc43d482b911fe2c34afb861904e222ec5418a7d1d8226bc582871d0e3606a42018d471b62021c50483bf1a9a498412f851100fe42f42f185e1030a0f7c24b80ee85730bbc1a885d9015e40cc126814900de) (q (ReplayFast.packedGroup 6 0x90c0cb809300922c040af9449284e0564a46866325223f8429b822707ce46f4a128a6b1a3e3fa20acc04d0092200c41595f71616044e8198a4b07cd032602e80c9197a044c85b40c9879e4be41a9923f025a5234401834d067e0bac02e814d115602f40d28243032e094c024839702b20b4406480b30322079658697311ef650a48eb4191809a2d94a148b5081930134a2480c90119044e02683cf25f20d4c91f812d291a0bac02e814d115602f40d2819702be1b149748131289203262c0882b0192246a068d58701a22dfa03bc049079e0bac455805d067a044c0f881e92b0e06443948a7900ee002a0c8c8ab05d60f3c0248337069a0cf40f481e50442089444e81912a0e3f8448b82150d51079687c8f751861064644e82eb079e0cdc1a9833d03e20cfc024805d160252340c8973107ee2a0c49882270333222c4448c4d0eea13c20c8cb5303322d6a089c2eb079e0cf402488ab00ba044c3fc8191033a07941ca8163291a213409641918092044c3fc889d21f20bac1e78337067a22ac0fd8f75104a323c1c6948d10b221745e195071fc21aa41a7926b003229da089c2eb079e0cf44558113110606840fd87570e0e1d84576948d006e13740c888ab26a6219a089c04d05d60f3c19b833f067a076c02488ab00ba2c0408981fb206606747a581e5072a0e5c3948163113a5234401820f16a22d645648fc70eee290c541420fa0660f9ca0d8a6d14e63214522874d16b63d3c5a14113809a0bac1e78337067a22ac02e8f172b0e01fc02d83f307f2044c12b838d025e002c0148561291a04b4412875b0782246c1a780190a0e11ba089c3cf1e2e0bac19b833f00920174580802300161584a4688252bee2c34026826b15fa089c30f8e9480930f3c17588ab00920cf40898f4b175e32f41558f751e9a083c0fd870126121cf41f9805a841f013402482eb079e0cf445581131e962ebc1558f7504ae009c011827704363d341218cbd066e0cfc58681f1044a0d4c394873f0e720644585803710fa200c27584e90b2210840269701041d086e17583cf067a22ac1268225058e21f4381912d006e20aca46821589ba219a089c2eb079e012419e88ab0226067415583852b0d044e17583cf00920cdc19e88ab0226086c14487ff0976085478b81f104c2096c6b04215809a017445582eb079e044c1ca872903ca04bc005804f00b6086c14487ff097625f41cb8049066e0cfc586856717860d3410a825e8437044c024821b04a2098617583cf067a22ac3ad81f903210946026804902260bac1e7821b044a08544558395025e0e5c19b833f067a2c3402e872903ca002c0fd805b006a0acc9f3948d12361b2c84e82688437044c17583cf11560e54097839700920cdc19f833d161a0174128819303e20d341a981e904361ca41e081910e7e002c01b84eb09d2100c02d85911a9e013402e88d9184a5c04130888b14da32141694261809a2d7c8858ec516390946026811305d60f3c4558395025e0e5c0248337067e0cf4586805d042a0944130872903ca002c99d93e704b6013ca4686a90d961b3c39c928304bd09a607f822684c30bac1e78049067a094445583951e2e1c040fc8737006e10540824251879e0bac455805d006600d40f281fb105e1c04922948c842b0bac1e788ab072a0cf402e825103ca085401a897b03f5094617588ab0e5204345e74215809a0bac1e7833d11564cec9f38cd12919044e17583cf11560e540978049067a2c343fd821504a209841268fe1032a477439f898b022509864558b0d0092085409787fb05d60f3c19b833d1a5a0acc152884704b61e7c433873f1fa611242c6425b862a457a128c89d05d60f3c19e8251049a0acc070948c84a30bac1e788ab072a0cf402e8705032a07940b191dd0e71093645581fb104a18aca4684e72a0e00da10ac04d025e1fec44e80eb072e0bac1e78337067a064c1a6822506a607a410d873f0782100c1268a811a9e017458088d9042a309445c8a8314fa280c4d785471ff6178a126cfe1108e044e2ef858a80930f3c17588ab00ba012463a838c809301241e782eb115601740688035055e5234126838f02264614070964f0a5e16142c387031f3a12347bf4113809a0bac02e88ab079e012406882af23da0aac126838f072e4c7c19f948d0cc609441218093161a236448d86cb0d9e1a4408994af081e0d4c6af8885247e251c6129701111629b45358c851a3e22e42bc87de8227013419f805d04b6587c089825f961603fe7cc8a6d190a03fc45c425b809a0cfc018809300ba2c049d583612466276444297011f3229b45358c851a3e22e47f487de849b017445582eb079e012406882af291a00d4b6090b70e060094246824d01c216142c38f7e849b012402e90b702625b0407588ab05d60f3c06882ab263e0cfc15791ed291a198c58088d9113a1b3c34881132b4e30941138f9914da270c07f85e2844f013458540d1ab0e095c01190b680930f3c17588ab00ba02f412a8048817b54fc0f2404980ba22ac1218049113a034435582270166096c05e92c4844f0bac02e83cf029a4c7c068834f11561aac12180492522523444e819704a61c1401b808d04d216040d194c124d6032425c897d0e79068e65e960505cd0346455824300924a44a46825305d601741e7814d263e089c05380d101aa) (ReplayFast.packedGroup 6 0x532c57f90bd161e49dc03481c1161902be9fb8aa506ad01863048b0080b31d045688345153e2c0c7f3833f0baa005c8de8aff217a01643b880610f5a1e9c5808b09160a146c4438a6d14d629d451b8c531a3e28c441a8579012602bc2e58b8f0d5e0dd40b686131fa102be5818afd021605ca02ccfe715a20d1454f85d5067e03240f681e9015e024c05380372c3e10cc85e8aff237a005c3a08b03019a140c2378059082a033e4bc8b0514ea371a066cb0916f629ac68f80e723ca3ffa057cad11fce0d1454f85d5217a2bfc8de801716060cfc06680331d3e172c57e80af16122dec0738b0f00ba2c040858952815f03345688fe70a060d1454f85d515fe005c19f8033217a46f40eb80171d3e172c57e85d515fe46f46e38887160a02bc06741d7867e00cc74f85cb15fa144c5368a6b18a6347c4cc842708de100c2a582fb184103360648fe703da00dc0ed8ad1068a2a7c2ea91bd019a2c243bc8f3c81cf38cc58440cd9fce2b441a28a9f0baa2bfc19f8069161a0334536800103ae0f3457340cd8baa46f46e38887160a039c06641d7961a0cfc0008ae705d60cda0e0c3c3079a075a064cad11fce0d1454f85d5217a2bfc19f823f18d2032419d83c303824e5c01b8b0f00d20f3458681d797de2b9a0e0c33f1fce2b441a28a9f01920cec11f801704fe08f42ea90bd15fe46f401985031d3e172c0eb80af0382221c57e8513160629b45358c531a3e15d4213846f0806105420f8ef50a96401c014810b00be2e5458041d795a20d1454f833f1fce032400b823d04fe075c1768338819308fc6348017047a17548de87410126029c01b850300b225e453a82bb002e0704b0f843317c5016685e8aff21360164064423f802e09fc11f85d5217a2bfc8de8b092962477c5bd8035210229ac0498d1f213615f457e84270b9612ca111c79b021e088c51641d98c222c02034c56b237a3f9c19f8345153e029c0348b0703e21e544e58b9f28fa538c19d842711022c3c1e1816102d20d547908b0080d30d1454f80a70ad646f4019833f070a01744518b0100d224049cb94e30a36076419b81db0dee200c16a8e26870b1d041a28a9f0ad62c0c8de8fe7067e2c3c1b085cb15fa0e1458293071b8d0e163a080a7070a2a44498940301ce0d821c2ccb316050d863d68c69002e0d8458185d5237a033457f9267217a2c146e38a6b14ea347c51880c909de140c361803702da029cb91893302d5032600b87ad019211cc01984271cca3a7a1b0c7ad18d2005c0ff850d1f26243c01b84e909ce218c82b96e306bf35ac370410f83e2043c69b827f23be3c6209bc7ad18d2242409b435d8f2a07c481c8cdd10fe4a021adc4e9267646ac41d435781560d4c19c43518622053c82a433390fe1c240fc87072db90ca638187052c9d0c9e3bc874c861f02ac840430796c208847198b5a85df02945dd42e99112222c3ba8c13209901360268e6c85c3013467842d3809a0ca2168c04d16750b3e0268b328573013446342af809a1092152c04d22c90a6e02691a8852f0134ac14061809a018214ac04d2ad509de026966c84e30134b80426b809a57d2134c04d15010986026836084bf0134489425b809a2d1a12bc04d1231094602685d6849b01345af4225809a2452110c04d16c9086e026891a842b0134596420f809a2daa0f2c04d1639067e0268ae0833301345574191809a2d620afc04d16a1056602687b0829f01345b7414d8abe100ca0540ff8bc2179c0a7938281d301342ea91a881ab321402e8b012cc230e457785b915b1034e074951e81a346f46508afe81931eb449440bdae620fda03bc049079e0bac455805d00ee00c405e833d1a5a0aac0fc838d072a29e4097800a817b01dc01a8049079e0bac455805d192a0aac1578255263e523419f80bd2c9e536c05588471cde160c34883f5044e32bc586973114023de45418931033102f60268b0b009a012403b805d115600d41e78c95055e5234070889d2bee02f436786cb0cc60aac98f833f01260bac064834f18061d44b80839701a5032602680770192012402e88ab006a0f3c64a82af291a038444e95f7017a1b3c365866305564c7c19f809305d60344ad38353071e357c1cb85632e02034e5ef8f7b03162cba068c04d11560bac03b80c911060124b08805d006a0f3c64a82af291a038444e95f705564c7c19f825504862c041358d5706c2560cb6388890e0e0fd45828aff14da044c80c8ded0a3627249ab82fd01fd032602e88ab006a0f3c64a82af291a038405e86cf0da60aac98f825500ae0fcc1fc923f01a611b205ec031006a0f3c17588ab00ba47b49f382af192901de02682eb11560f3c0af838f072e01dc02e80d1017a069444180c90486053402480d516ca2d445098ac9032222dc4018a83291a3b049488fe117d636a485296c5033d0356175805d079e01dc45580d1029a4c7c0af838f072e0cfc05e81a511060324121804901aa0d3c91f948d1006056401b80b303c9056602680190066509c41584e909be02343d8858108e5035602682eb00ba0f3c03b88ab01a2053498f815f071e0cfc05e81a5110603242888243032e094c04980491abe0b441b080a701560354a2485371bea509c1f3815914d6523468f8663252246f42bc415f85d601741e78077115603440a6931f067e02f40d288830192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x972003cad100b23f9c1a28a9f000e033457f80cf87f207fa066c0591fce03345838ad1068a2a7c00380e7067e15ac3d680171e461744286847524f613a42198fc306c25b8c2018137161e043c067826d09f64f049e4426d8ad602c457e88f318ed033e2e8801708ea15ac13682f701622bf40148999083e033a087ca9f0a1a174400b87ad08ea15ac33c826d01620bdc014810f083e0bee3ba8b0485ef05ec30686e284db174427d85ef2791043e54f80e712e9030e2ef85c70a4e030a073c4271e45001e5688345153e3f9c0668059067e001c08780e715fe07fe8ac85ce81cf174400b81ff006e2c1c58487790ad6039c201826d05ee10840588afd10ea31bc90742f7960e2c243bc9295160909b6201856b160e2c243bc886f10e6146c3448fb708422c3c58283111a31039e2b58501160e2c243bc846d08ea13a421984e11f861e9c58286ef01ce1444439851b0d1217bc2af40e7960e2c143778b0901ce2c3ca46835d15ce2c34b7487dd02db29f498540e7960e2c14377856b16121de4b6b89f5148229148158a7315262b9c4439229114e02c429385ef0c0d001e02c8ad1068a2a7c2e8833f1fce005c0ff80cd160e2c24213816d15fe09b4003846d0a02039c01b426d8ade146c2b98e331ffd001e0668b07000e108458286ef08062b441a28a9f1fce005c02c8427081e05b457f8b0904da15c417d9359146a2f146218a852dd22b9c2538b0d14ba0bdc45b44a78e26342458742fb8f962c22136c0cd160e1f2cb734007819a2c1c7f3805915a20d1454f842702da2bfc21485d1002e2c243bc80b115fa221c2898a6d14e6314c52c80070dde1d2437d8b050f4e24dc239840309de151c907884104da129c0334007961201645688345153e3f9c00380cd160e1de4213816d0d11001e0668b070ef23f9c02c8ad1068a2a7c213816d0162221c5368c5315fe2bf4289842905b60b6417c82fb000e152490789dd09464a74206468995fe02c457e8513245917362e6865a81ff21cc07f46878cde1cca2a2c8710a891716a8190a683ab138c0ea428d851a17122dec7a70b7919c601396bc88373ae420d45839202160a198c32d0661080e3e6820289ff1c0c27f43d1879e0f4232fc8a71aed17662ec86b08cbb176432e46598bb222ba32bc5d90d59193e2ec86588013176400440b58bb202d2005c5d9001519362ec86568a6f176429b448d8bb21232248c5d9092104462ec81108c1f183c58046078c0e2c02305c60b1601191eb728b008c8b583c580410182022c02243c487160118fe31f8b008c87190c58046418c8e2c02300c601160103f607e8b008bfb17f4580410382062c02084c109160117d62fa8b008c7b19045804485890a2c0231dc645160118e634e8b008c6f1a34580461b8d122c02308c6871601183631e8b008c1318e458045ef8c6e2c022f5c6991601120e2418b008bcb51dc580452d8a5a2c02293c5271601177e4528b008baf22b458045cd8e123f222e4c7091f2107562e881d4852b0a5494645c5af3e58a22dfc5151905087e480821e8b7b3bfc44b40c7818e419227dc5cb09f516e617587508a5314a4821450b804a142a2d9c5a51d4d030e48780c28b47146c6a1459dad8e08822c3c20f287916169cb93e681d303a4107409f8b86027a163c7a1058d106e448841a80bb017472d4583914623a22c0c5150c350cc61988b728afb1dd453843bb86860eea2b6c79f1ad903e680380f88ac30f745ea4559869e4442235d09308d50ae61d782b881cb0d3c0724555982606422a7c02721a114ceb0c82208a635874110452fa2b240d228ec34f0a6113fea4489d287a349441e844f18f2649b2276c79b1d55139e38394d689cb0bac79c422b8a4a08aa267c8272175132e1a68a16892f284476b44958b961932238c78d17e1117e41390e688b70d34a3144598b863b1a212c78d17c9103e2e18eda87f31eb463442318e0a08c21fac8ab24310fa62928e60879322aca1743c186b213fa1dcc8ab12090866412821882bf475c0af42f185e235ca1c3d1e703210e16349873086bb240c90443578e0a1a921aac7090dad0cee6b3824c861f42fc0f242edad0a088215dc98704b502c60588226851b5a6c110427fa34e088211fd419044108f6626815e83af2dd40f241c196ee067a0b9c15b2981043e58480e79fce07b45688345153e039c213810f15fe34a41ab410f819a2c1c3bc8e43148a29cc5bd8a9314823f9c0f6828d067e043c02e8b0107aa0cd428d82d5221d043e0668b070dee05cc56840e7819a2c1c37b828d0ef22b441a28a9f00b23f9c19f816d15fe043c7218a41148a29cc5498b7b01ce05ce5878603196247d40a9856d2056273a087cfe700b22b441a28a9f02da2bfc0668b070dee07b41468779067e043c5bd8a6b02e62c3c02e8b01263e146c34f4173988610ac37b8cb1183e1a0c2b996e9139d043e7f3805915a20d1454f816d15fe0a340668b0703fa0cfc0738b0f0ae2043c74d416d9422211c816410f885215bc2b88c2705b60b645e040e783da00d42e8801700ba0f5480b830f06760cd4b0f80b110fe22042098edb263903365688345153e01647f3833f00d3005c2e881ff03e2005c11140599fce0cfc5688345153e016458380690193005c3cd810e80d33f9c5688059160e07c41a28a9f067e1e541ae911f104a) (ReplayFast.packedGroup 6 0x1434502475181fa018237fc6ff00cd1c4e3d087128e9f100c739440d8a16427a170d00705c25d0208dc5150bc21ad423f840d023632223a2c34f24d21562086c0f5021912be0ec860b095e2fca36bd6b10bae00dcadd8bcb0dad1cf60f891248e67193430541ef8f1e1c0441481ef05921db443384490e6d1cc63d0860b03b2190431d83f10916478401484d9059605522fac52d0bae0bac7378fdb0bea0ab48b1864d087243fa396c5d7131a234431d9434871742cc3c496f3032e56ec01480fb0715078637b8dc52c66078473b449b8e0a3ba20a0c2990281090e45384930486126a391c5271cdd1c4e0e68d170e5a1cfa362c6410d891b7e322967885670ae41d7831f063a581435841fb91463edc1e781fb29ce01fca1c82f1032a065c8dd833d11ea0ecc05380b483f71c0438187052c3e0cdc19e835303f60acc71b46dd908e41d2054c7010f1a02a41f1843d1ddd1b5e3228394820f14b40834243848650d41c646d39202294448b91ec8da338e400744db9d66359426d46cf8b260a6c8a282688d9b11dc30345f58c8a17d438188828d8b18ec01446b19fe6478a357c0311e9a2c8a356c3af24e627ccb02831f06460d3498046a9972e27543788bed1b4600141f28dd319861ddc93c464d8c7217ac01b459585c60d3c12e80cd263602ac77c8e628af31e4c2f345519cea0a6a28ec7072c9e3442267c6072d72183a262d07b1db25cec30544b38e121c1c03c43138b96330210fc7092d6504feac380e10c1503be825894480835cc481987c91f6e23648de804116522cbc59387750faa1f5ca2a8a511bba30945888bd70cc60ebc6e38e8301de2baa020cb05237a5cc48198fb7027e087c18980771692010458f86151f6e5cc45a4866500ee2be43eb87d50a36221cb3d80ef94da101c0774041a49a247c0428285035246f49ec95690b960102189cfb70a361f24451945514a224046ed86631142184c1898ae9162a1f5c443922d14da0b7416f89c30bc240446bf43138f92376c6ee8a51027a450445189010c26198ca238fb70a360c4ca0143d58852101c63b40ef9386272435a82dd01dd0c4e1a782e314da29ac6298d1f1be215e402f80932b9e0ce406f821d1181087e3e48fb70ee21dd4a0d871716b62d0c28e8017114651544808ddb181a199425a8b190c263754237413f827e05c63ba8b06827f46f454f8b03110e29d45188a6b1a3e29cc5228a6d107a3edc981952b012a1f543eb8b070cca05c46cd851b085610a48008def103624740c792d4815b0fcc35290de80f702b4451887700f600cc01a882f2876154207cd50d165501ee05688a321be02b443c88770f922b4407c8831006e1e344c78415083e1ce40e3807a81f32b44056887710f203e43c6876681f303e401b878d26ed03e63e4878d131e33d421b841f0e7207dc03dc1cf005201ec07c40ad8f922b44056813f272e0f5410f8313161103d69cb882f035a03d2189c7cb160a04fc9cb882f07aa4d1210fc5831202087c7cd82cc8137240c04d413f815a04fc18983f3a37e2c22189c901191d094647d8a9e827f02b456887c905c6043496b8eb31d723edc29b8511131e107c20183f32c26427c0298613063e0cfc113820f111629b46298547062502b656882e3015a04fc647809b11f223dca61810d2bee20bc95a8eb317d6061cb628f1700321d6c3b2807f04a212ca09fc8bf272e0f5c417943b0f92133cafb40ad815a4e5c09f84c50aa3117cafb44c587ae23b41ea943a831717ec02b833882bb1c2438382e3069e587ca3e8180815b2b44171810d015a04fe38090de821b06b44bd88fd1e6a043401b40ad95a21f247db818b03f207dc0568825121223f409f90b321bd04fe33182e30f261d9c9228427251600dc19b816302ba0cfc18c8315110601fc32684c5027e5cc49a58cde8433117c36c40ad831607e40569291043502b60c581f72bee3acca6188fd105e1d6c3b2933b051e061c1f98019015a016c0b5821b0dba1b7c239418b85c6062c44196c511fa20942a895f683170b8c19a834f055e2364612833d01260cfca618219165e2b2c5588221163e16540c58a6b0cc6347c47e857b104a109c60c95f684330b8c19a833f29863edcb9882190d521aae7cc8a6d190a238cb4c46a98f9a0932262cb2f0442282c58f409b930223e2021c4c50a3610bc4f3896b0136010c2f145e7887a379c8bf4373929e270c43988710f8a0dcc2f346a7885a27844f3892118fa24b2352c90111462944a238fe08d1f1a3c24a88188d1f1d3c34787ef0d751a763f58e71101a3b3a34cca6d108a29aa346c5972512221a2e9c7370e7a1e9c513403d8dfe1bf462989c31be237fc2c086b5007a40ba05fc989017d15ce28d8a6d12e21f64a54443f9fc202ccb278589087e00da2b7c34515ce000455844fb8a2a451c8e444ef99a62bda274c87b10f202ac5c58ad720e9138616b936c83031c040c044338f260b8c2538339066a504419881650e021c1c7028037187e0c7c1e58f9508661fc450444a78e1207dc83844a1908612844244433869a01bc7ca93d7005220041db8b6686c32bfc1138593016246f42cf850d153e005c23a841d06c200a40bd80831f0d0d86791843b002e14348ec82cb136e0a1c0de886700f20284a6542b183de08b2136c5df2a61043e2db91590ba600da066d31b0562)) (q (ReplayFast.packedGroup 6 0x1dd4abf47ef84d205de85e8b0515fe2c1c0bb8fe88fcf1f3c32987d9810a107451247d18f9e192c5e687cf004e0094113833f07fe1d2c04f47cf844e0b8c19f909f249a0c7c18e8087005207241ff47cb85c61d2ca7347c7863e490c2b3474b8a4a01fc1bd86c783d217ea20bc0870a4e18f42ef83af2ca21d5c4698555005212c420b94ef0c0d0be6760893112b61c7417c88888cd7054c95d46058cd24152162c8a30d8d08de3358b9683cf49f45a041bd960a0fcc38d40ad8ffa1f1a028c9fd12061a8c480850f0b6214942c58589086a5b3c0568051037a427cb8640ad844e3a4c48081590b6214942c58589086a5b3c2139033029e27f448186a30a1e228c0f38085213e3e8c00c833f065a11d405688fd0806200c4448a6d14e628dc522871b0e962d320f3c60515a1014601185250f9601442c5820d2d9e005c11580cb037a079c16282368f9710d429480171f551816095900f14da2c2451b8c7880a323ac7f08525058a430c302824f00a118162928fe111de23ac30290c300a3014479d47c780523c0c2b1813911a91f162098a628e775e8c2b042898bbe233c46982890c0e3c3c30546c98f421f3a2cdce8d0b1115be3e287c1103a120211cc7ad04711556a449459001d14d630f9068896b5c643fd446d8e123a5a223d04b22e22492183c81510250b4e46e8e010d790b0640a82c085a3145471a85a10c2a362213bc61b0c0d096e5f485348383040c30741938a36166c9188feb21d2134c26a8c22832316c404e9519087a3a4c00c846d096a137428740f994d6310c5398a5914da253c51b8539100e237c684866302a63a4caba86f10f961c6c6ad8bf925422ea414c9062812319946c6407d8bde149c84e404f844e03e40278d15217201f421087a70e7606a47188b7900be0d0c0c9809123e63b245688269111629b453589b518860c2416a82d729ce2c3c67982332e1d03e602787a7084201f45bc91f31d9203e203ec04f1a2a47cc76488770a4601f407cc059044d01f602788771a2a299485c870300fa324c46a83970f4e108439f81a923e6148c02f8343032602447648269044e375c568404f8686064c0488a6523e61b240c8804f213a42e43678b0f01f221fc38196cf0382089c587888b14d6310c67995932b22080c22341c1867e089c3e38a6b066e310c1e195c881f30d0c0c980910d92013c85c901b00be06448f9909d161e1b3c3d384211f760a3c6c184b11f7a33cc1838a91151e24c464288b503821f1c12d80f904ed070644582d304b603e630c85d70c1d013e3d391f30aaa4edc1a181930d92064416891f30aaa12a402f8a6510ee21fc381804f0ade03e49e08d4f04fa0a243e483930fa207043ec8b688fa31b245b08adf0fa2592a3ecc0f90bde0d0c0c986c903220b4404881c1165e2d6c558859f0cf238ca07cc34303261b240c882d10c2610848de87e71116353c07c41c18686064c364819105a2184c2f793c11a9e1f2474a81c10ef21fc2168c613049a0884587821505a224e433c85ee8adf0cfc532870323e6155425496cf009e21fc43b86ed0686064c3d383bb0c261b240c8809106720cdc0ed81ed043a0f0c4b287c924b63dd41c9856f148229b454787c72b923f2c1c387b7064d15be642856f116a2b8a3e3c8870382316c3ec8aaa8aab184c36481910686064c04884210b26170c58782d10fce353c07c8555111503e65878a6d14d61f1c6428c4301f233ccac9866f0466591a2aac88703821f642aa47e78c262c3c16887c90f8e016444542d1849a088416889388f8f2c3c5368a6b190a310c45a95da8d931e9c8f98421167e2de443f8a670ace1d544be41919f6e0d0c0c9809115a21f1c3f381910fe21fbc28d8b2b01f22e243bc8a6d0d923a523f8c343032602448f9838716ae2aac44587cd14da19246428b708fdf06443f3834303262b4404880770fa24004a008a6d1f96222a0c8cad11f6e01dc1a18193042a146c0c886f70fdd1f9e1a1819315a202443e38fb70fbe146c3f381910dee01dc3f7cae72eb209da3f3cad1068a2aac55680770dee1f34573975926151f7e10a834515451f661a28b7b155902463d38343002e02423e8c2d715cd1f1e7db8221165e2d6c5588b610a360d14a0082d70f8701dc57c47b79c2a2d8a0c9d1f30b6229941f487a71bf61c0cb67858b0cc6494c210809d0c26064c18888dd1a1e2a3a0c9d1f30b6229941f487a71bf61c0cb67858b10fe2c3c0c98fe08f6b023478b47b1885224723d7c2eb072a0424322803704623a823d5c4f7124a27ea244cf17091116360e6834d2cc9126e3d3849b108e16341948f332c9d1ea62eb86450c151e8e47c91b710564e5a3cec8770ea51e66275850d10d2218c14087ad0599103648788d70b5e3d9c64f8139081a027c286844d26a910367b381390b5e243c2c6902d081a08322bfc87912124874a2393971c490586349857f0dc503f632c863700c203f49af816106791416a65920126ee00dc28292fd10cd1e5e3c487011dc9063e0c2818f108e3d6c6614791869e5e0a3c5c7891c1242ca3a9cd170ea51e0650a95268ef700343838443108e10023bbc5b7235d1dce304860d0051155e09e87892166155c69a4763a69600a23b0c00b009d1d6e282861b0dcd1bfe1c788810c151bf637e86fe8eb3186c371475792964bfa3a9c79f2f26) (ReplayFast.packedGroup 6 0x27f4134841d0ca60ebc11380990bbe149c2b384cf090a003c6f58b0f022b2c0c57f8b07260e222a078c34d1395024616f836f17da11fc23e8b9880ab45745b140518a4e106c2b140278012427c32983b7076a10742e1809f0a0e2efc2938c57001a232425f849109c600cc0be8458801349340049297057251544518227004e0b8c1f98323063e06a41a6812b00a23c0c329811529ce584421182690321014600482b928aa009c171831f069a04ac19181a907e64a5c4518227013214e446988d500a219c48c082690ffa4b1c0cd849309763ac42b48511284a0154819819080ab04ac4478a6b1a3e3edc3a08a8d11da3c5c04993030af6485c2b081e6804f002415c80271e06194c08a855d0ab64a5ca2a82e32e9e539c00c8f2b0659009e00482b928aa228c46988d500a2002445188d505720154582800928aa4a5c3e488a3093e009c113809904d20ae40a7888f14e629645818a6d146e29d45188a6b1a3e29148198fb70e362a7c57f8b09217a2c1c0bb8ab90cf6203cbd1912b143a024202ac8a3252e235424f802705c6234ca2a834d2eea15543e587fd25820fec0b384b70705009e1718f2b1d6201fc00681f703160c640d3827d04b203845d04009a49a002402a80f10c7a3c0c08a80270b62159420994890646070cb278c1b0b1659e421c81630cad009e0788f030c7a184c0048055004e089c04c826905c61d54b158b0f111629ac6218d1f0a1e2bfc4018f6504a6093c21388771f8a121a129ca6b18864fbc12b84c5049e2c143c986f104d229b45358a751386310c51887d10a1e2bfc46d851b05a6178c52e837115dd03c600480f10ad61ae2078c009056e01540138227013209a412983e110ee21e42b185670896558c587852301e2093a291cfc5100630dc287d23111ba19a4592446f8eea2d521f0c00900aa09a412982b7004e089c04c88d311aa0f84b7887c910b61fcc1718323063e06a41a69181258e066c23784030ed240cca0d83e70a1e1f3c6aa8a6b0fde567c648446f8032159c23794251916109c3b48f631c160f9a15bc055004e095c46988d710f221ec78a8567064610749da42538012015401382270bbe149c46988d501da158c2b382570f92216442684130896522419181a9023204040df81950eda40cca0d81919aaa2c1208cc60f20f6182a02ac64b0b86311467285630ad221e4a25841d2a623782004c099044e01540138087001227f4014974f0232157400c8191056e0f9c5358c4304a618f20c8c5b103220cb60ac90ec856f3cac74c41918b62149421e81911e561e6c2cd411980aa009c043800913fa00a42d88525044e0264207809d19ca106c20184130386522407688772e9e046474c83e714d6310c129cb0f049f1f9c58141198b9a046421e8de882332c3c0f3866906a103b646987f111a90156043800913fa00a42d88525044e02643258ec3188a027467284130386522418e85cd235e5d3c8dc803703e6093c0d395e301da235414182b7065a04642c5404b914e094c67e8b23016900261138099009609a401380090c7a3c0c2ae855b2e9e006402a8b0f111609a45358c431a3e46cc57f87931d763d92262ca6d14d6270c6218aff0a361f4433c83c30bc603ac70c4055844e0264262402780aa009c12b4009810e012c2078269044e02642918cc711aa177c4458a6b188600243acd1b3161d002668f8c4310f221dc13480870f26117c5b380190eb21f14007800903ee379c7de8769084e200c7b188dd16611d6624889ed0919148e12b8b0f11a6177c2438a911262223c3b8812b16ce053a207c8a70ff24bfa025c2270132192c2e18ce5081e106c622804b0a461f1c262c12b111e29ac6218487161d106e2ef8527082f133c262855e881f192c2e18ce5001a522404382270132229c97f92510836012c20b80190256223c5358d1f0eb21ff404f84bb096e103c288942508ea109c0ac857b0876024ca218f168eb3094c67e8b2309ca4ba405a85010eb11fbe332866916611f9e3349126890f2bfc9018b0884ef121c13b441b989e106a3e8cc7323d62c923e7cb552dce2d72287cb412dce2d0a211d24d2e9e006417185b10d460434287815921da38442ae90a90e1506e684f83af1d721fd421188110372159a3e3c1bf2e191ef64a78f2924e5105e45382e3069a5dd4b8681bf063e15543de86af0016105a2dccbbf0051148e8419530893f16e45d783cf093d014645182e313fa1a8c99085b10ffa4e5c9418ce504fa0a0c02881a111d60adc7f040278fd626b401344c18b164d742c440ed8b6203b461943f58d460fd4afd8fe12a264d6a076cf2b01d90ae64488eb911464b5c20d85230572021c649961311aa108c0dc40278fd6224475c96130836148c46a8025004e0c6c7e740998a720cfc17182270f9e1f4432987e707fe1d2c3f78fb711465154a7386ed0a461ffc13487c70d8e3cac007814f07b60fcc0b383cf272e13045818b09160a2bfc5738b0702ee034416e90bd0131059e19b93ab22e6059c47e47ff93fa1f3a3f7c7cf0ffe27f43f747ff844e1f9c1ff87cf0ca61f4401288a7075e416c3fcc8d30fe3331c12b47ef867e089c3f383ff05c61f443e786530e961f1c3fb853f0fe20f0c19b802501264d7c3f785df099e120c5f5860a8fef0b8c78c947d1e561e6c19847f184d242f45828b0f160e))) (q (q (ReplayFast.packedGroup 6 0x15d456880512606024c53689c31146335417580392c22286201cc7411f6e0bac73783cf1e2e1c1cac3803901d6402c2f44051a37a222c5358d1f14e6291453683c91f6e2d045928b450efe3fa4049805116861bbc74e82d5079e48e419e4051a37a3edc592851b07921d045a0888b14da28845358d1f0aea2d143bf81e7166a12b489589e505b64022022c0af2179008e5878009015e008c11385250a4e322c03f888100b250948de80451116444c5358c431a3e23847f483c303d247fa011c22700460024057805901be01440978ad1160a2b9c581911302662a444988889186a1dd408e413395ce0b5c58185b111ba200c2ea8133153e2c1c18885a70eea1bbc2908e3c826730cc749843d21e253540598de91b3a195cb27801929a504be3348b0280a3037c2d880230c7a014208eca9f1cea2c1a06fc009015e01648de888b14d6347c6218023015e002485e88e111ba449c1e1880315ce2bfc862911305e6399c7754023961e002405783630046322c11380458a4e01fc0c285250a220164a1291bd111629b453589c31886347c6568feb11c223748748f651fd22e5c4a8811d1242278c022842f0e922722011cb0f044e00240578059025e04fc0118a911262222c44485a70ee2037c076d4d5018d037e00480af00b222243b883e701be0ba455440df8b6203b417881568047037c09f812f18e60f0c4fe94350b62229c00482eb1cde0e340d2836d004604cc3858cfb0a5104fe0578b0282674714619412f81be00240578059237a222c5358c430fa2143c581888b14d6347c6218a6d13860d8c0978aff0542236c68f8c431386146c7b2866b195a25444f1811d09a61d043a4959f1442147a08ec00307ca0472097c2a111b62b54659881d0a36064c001847f0239037e45380af001218f4076812f0b62027406f8562825f02bc0048059237a04bc4458a6b18860bac707813281db229c2e583130ac650d404180ec826718f44538009026650d41d9841d0626159c80d9319027d04ce31e88a701da040c1c7412f8c7a229c00486630c16040c07683b1286a107411940d79cde1c2406b40a58b12162c221821f0149035e7378cef0e0e0f2c1e6964f1999030e08c855e815f002432580af02964a5c1e88ee31bb23bec01487fd027234f2057c0af01863d9c292864b01ae10340418cc681b307b411d40c3815e036406185c7121e192c11a850d0dd605ec0bc8cc70bb24c1401a879881b302bc06bc90f0c96170c09940af81ae149476480d7025e02ac32585af0a4a157c5c583ef200e46bc6c380371ece01e40f98339067e5c841e59075015e002413580d9161d04be06b85251d92035c7b385af0a4a46bc9d480090c96157c8dc8375082600dc0a08663044e2c3c00380d9041a593c011812f06a105066808588825f10f41aa8709117a37a206cc5251866162c0a786632e39035e32580090b860dd406b887d10f201fc06c84210ad2343409784950db63a2c01494390a0e06544ce972103aa510a097c5c30c9603642108569009e0d0c06b807f10f20dd4004834104c2006480d93190bf60eec09c819d0ee20e4c11385270a2250940978b63185650045ae412f8cf25c7206cc2270012035c03f852710fa192ca1280d902822c3a06cc0d901ae5094004807f0a4e14440ac812f14d6310c68f8a9f0b3e059c5b18b55185612b206cc0d701b22c3ca12800900fe149c43e864b028103261a980c8828319e42e18141029e0c44003905482830dd40a08a91126205dc444900f067e03220bbc77102560d4c253414183ee0dd40bf92310ad2200c0a040d981ae509403f85270c96170c1ba8009161e19e406c412f825e2e140af888a81b3056406c835082b30cfc3638fe681b3003443e81f7031609843cd873d00620f2c3da40d7844e192c2e1855f08263b541ba8ec90012035c2018b0f01b201e4028848715223b040ac814f206606f20acc4b303ee5c84af08dcb028337a4226876881b3192c2af8403001203642438a911262001c14f888a825f2b7c5568fcb18b50366004812e81af192c2e1855f0826107476a8ec906ea229ca1a88d50372020c03c817d028202b40bb804b050e0a0c280861b0c0e1b8c85680d901ae11ccba881588373157c209841d203605020c8c7011cdd060e0818c9282ff19e4679830d23d505f62598e6e82ef229c46a866d09c9059e0b38f650cf2200c2138de919e5059e9188afe82c714942d78691098104ce2868c570dd604cc09a85a90ac5050645394352d6202b46fc88d4825f192c2ef85270abe3b5406fd01b023102662938139025e025e08c8566804f05045fc40098012427c32987d9004d023619b833907ae4b1c0bf821d01bd009e004909f13fa0024013808d28aa3edc84f865303720ebc113809904d22a7c5818ae715fe42f4445851b14d6437468f93031f6e222c5358d1f0cf629b44a78a37160a146c59e8b090efe0fcc4f286f11b4a0374895880b012d010e8958042812b04ac276814e811b228c171909f0ca60edc48182c506ba12ec25b85c518ae060c37386950d2e4e5c2c2933b2d8a4eac04696cf0acd009e004909f0ca606e41d782270132009c4fe826902c62c145878a9f16062b9c57f90bd11164f7c1e383c50a3629b45358b3d195a270c68f8b972a564c0c04a809721fa0f9452e83710bd1058e0138009213e) (ReplayFast.packedGroup 6 0x12c0048afd16122bfc8d68a6b1886480c08e80f50cb505f61d79554823b03d44a58fb3114e33ccae486630786047497f817d076250d4283841f097e1214241802b0f5e06942e940f581ea05f436a898e83e7054c70341e78a5a18442c441d585d602ac5de94430679032e0a780cb025506760fe80c929863bac00a8a9f033a2b420c1c4a1030506e65cb894d176633ac2049358835b144c46f90e91c0d050665591ac80970024025814100a2089a0c8c52d173901460288b0e831710f40c5405180a22c140c881a18efe2c220c8c6b315fa431458483f3000e2b4457386f11bda367c4449055248206bc2638a6b093a101c27b952713ed062e2fb91591719014658285b703161dc40a7812b0a5610f41aa805083171acc57e90c516120fcc573818b15222a3c5498ec11262253c52c8daf03622e146ad8bf91082210c2618249048a13dc102845683171acc747915105c60f0c1e3825d03220cfc1ff8337295e02cc0874141961e089c0258009161217b40a0415981922aa20a0cb05100e1bc457e8aff03161a24573940306de5d5c536404b961e0fcc0048141009605641b18b09044e053c0ab814f20662c141888b07000e2b444b48b890a2a06820c8cd9f248213242048ba482b3032c1f9813f82560a5c113900f199629b2013ce3f004d032e21e85b706aa1e6c2958051ac9e454a025c1410b6e229c00482e5075e032c02887c925fe1d5c0258c4080a300240a080cb0622196c0a78051044e40cc004813f035a2d3209fc3af05ca04fc7478a911d8224c45d38889035257ba09fc009078604fa065c3af05ca229c0c88f1502b2473418e803901963abc5de8cbf178e211a0acc1911e2a0ebc17288a70d620a1c35780292582141c25d81591f1e02d43cd81d283631bc45d34051875e0b940a085b7114e01443e492ff0eae31040c8804b8d96012c4238e6f0b120fec3854051969e1bc40a0800900a2053c32d831116ae06b609f83c307960f346a2860322b200dc23b8427292904fe172813e80a305040c880510ee234c40954191875e0b9497f875718821b2c0258847173901460a080091e2a014478a843d169e1bc412683af05ca229c0d486b1050e1abc6aa802925820cec25d81590ef602d402d82ee80a30ebc17288a7001201420a0c19100120fcc1b18141044d06865368a7314d628dc4a78a2114b2310c654802682832c3c0d08b2b164e5abc56a877f028106865848afd160a02c45688513095a5ddc378877f05b206dc17c8a4d14ae2a44013419d80da40320c9c3af05ca229c8e6831d06b200e2028d1cd00a20c720c8c22703222c3a032c66300c9064600490c516122c14058818b0efe221c1e187bd14d9062e8628b09160a02c446f877f1a95061631b803683074534424417f8a2a1024181417d8bbe252c46a41678bbe059a0bbc7010f1e1c946b482b50e79041e2ef810682cf179475841598c22252c29686068097229c46a8f010ca2012a0abcf8b162e2b4c3788141800e22246f68a6d14e629ac0db81af129e29646218026827f09743564133866a02ac130411d914e324c46481030dfd03d645381910bca0bac4a58fb31926232408180d1871e510c30d8d9100c102be0c1875680a30d3c01c40279a123a3c40392a102a6009a01cd6952c0a3312015c5e50f51008e45180508013089c00480af00b2008c015869d16122b441a18b07171229cc5228a6b0ef2228c7db86f71c86109c01c8ae70d3e0b5c28880d124fe43842d88c1b18fe593c32a8528807300240578059004600ac34e8b0906862c1c5c48a7314b21de4402804f157244cc5228e43084e248c0ed86f714da253c1b182eb079e4c7c1218261007231fc0fd40eb85d654fc19e40398f92324c3e08117272500ae00480af00b2008c5688b0f00722b9c015834324a6037e8de8114807302bc5818b0f00122b44011865f04ae1fac01c8b072a7624fc35d887f153e037c61a930715fd037e45383e913fa494c51381b0808b0b6471640398686008e1138b05008a002405780590072008c5688fb70a722b9c5818b0705ae1dd4377888901a229b453986a5146e26d44e1894f28262c245228a59160e1bbc3ba83f3037a096c49140458046228c0228525015b04340d680f5200e23f422194df0b210116582802311460114480805194a2160c647939709ba4992022caff001202bc02c91bd111629ac01c802315a23edc28d89b900a2222c5358d1f1f6e54ac332851b137229d4518874100890146b3a84ac8073089c01c8525015e46f40048059111629ac68f942500463edc1e4807f16064794049888110fa01444518fb7079e0cf40ce8f4b072a0ecc39480b480a346f402c888b14d6347c7db952b084e47940498cd500a1011629c804480a307dc3b74045a482202439d4039804600e44fe94350d4616c41e488a31f6e02b424683f52d62104c21a8bb08073089c57f80af0012008c5688059008a01447db91bd111629ac68f93030126146c5398a4514da0f2401c80df169a053c819979513921d3416a81db1d99037e0118039015e46f4004805915a2011402880231f6e146c0048ad1015e01644458a6d14420f240a78a3714d6347c981809314ea28c429c903313920b5416d83cf29ce0cf40d0870b07b624744eb8e3b037900e605791bd001201644458a6b1a3e008c7db851b008a)) (q (ReplayFast.packedGroup 6 0x2c3c13e80f100b2222c1758a6b071a03d462183c3219255d447240f580b22c3c86290bd24e22c22078c029050e50d400482e50646453c0c9805f067e04ac69c8afe81cf000c07392ff237a02ba073c003237a3c5404480af80b2222c5358c4301232c3c862959a8113000c1d7840e80ab000c8de8257161e002458a8b1b162237445488931110e222c1878f9f00b1000e1138003161d012e6d78ca91d5a36d2009c1b50a2a1bc44468b9114da0b6416d8a3718a632a438f817d22d1000e001890f0012004c3f5804b15fa015405885a5153e14343cf8c11015621b413c8bbd05510156001801324a2243c3f5808900122bf428a804b160e01545738ad105ae001c62a8ab91b420b2c164850d18223c0441d88d709d658ec77040898bbe252c46740558fd6243c3ce9530809749443f5890f0012419c3c487011ce602bc0d48505080629842ef800700962bf45738ad10a2a0b5c02a8aff070a2a7cbb3806d22b501565688e73080606a43c4867900aa28347b28427170e379c0e8850d0f15015628a8c53136a270c815854b1da216041cc86fc80971e2448787eb0e0239cc53088790b2646bc02a4013800620f4004804b206603d40788afd160a2c1c57385150eea022456880070d3e40ac51a8997136629ac5208daf19523ab44468dd31766169449e89a9153e004c0738ab9036a084a044c00915fa54c40448593016216940fd8a9e811354c443c82e3160e002457e8515160a40cc487808915fe0244b93833f0a1a16dc8d781fb20fe08040ff83fe81231dd440b851514e6024452286630a32374a044c775102e19e42d1842b08520244b93833f045e024c8f88089141e0b7416f8a910a8102465368a6b129e27246218b3d11ce0f141e38090840b2ca40678aaa83ff1baca5788c329a107ee12e834f09d107d6022894483ab2c9c3ba8b28833b32a46cd417d8a2a1884bb540f58006243c4a580f5000609b40259033001203c457e8b05160e2b44573800715fe02c43ba82d7111a144c8cc40f1a4a2000a025c0030c2e000c0259251001203c457e8b0515a22b9c0038aff0162145437882d70cf22e4438c89a5157201b4213817c81e3000c025925100120b8ca98887701e22bf45828ae715fe02c455c8679033a0f0c0ea833f04320ffa0eac3c7078a1e0c3788515240e2e4453682dd05be0dc44e1894f0bd21ad484680910f6611fc31092151aa9067658280032a6203c455c87830cf21bc40048afd0a2a21dc48781d5067e0ffc1238cc703ea2fec5068a8f033907d6201850d0f2610cc431876508d5075633c8515240e29ac6218d1f033b239c2ba842710063f12078c79501e1012e487894b009614b4308828880974944136800900963f9c55c8afd160a2b445738aff01620b5c2898b9080971e54286804a831f48040f8880329960cf493b809304e23afa0becf23153d03d630892b8815f312c44c40558fd6243c2c982710a1a30443c594cb1e02258a026c6f1162d012e48785df1296234c4678cc7026a1d6c37386370545002e08486370c15000e113804b015e015400580030b6e03d4b248b0f1fce0c44583877919da311c82a8a730786198c5228e4315a2109c105858f0b122adc0558881009901562db878d0a56401c02a40f5801602bc2db804b0d660b8c02a8b0902660ffc587831101ea2c1a099ce6b0ab21fd420f828a81eb1de42b58ced188e41545368a7314d6054c331894f148a310c37b8cff1b8a390c0ed829d084e24b44ab858913ce211c216835708fe5a7202ac78d1be603d2005c0af00960024037870d02ee2c3c0038b0716121de4188856b0d66311c5c4905502a629cc53586630dee291462185cf064e33fc0ce8c148007012c0be800300163f9a001c17d009602bc45382eb01ea000c58782eb00aa2c1c5c48779188e29cc1e18a451b8a076c099833c80ab0c441758ac716ae1df46768a7314d62914621805511be076c1e181d50099000e0be804b015e16dc453811d05d603d458783af05ea229c1b180090622000c5838779188e41541e1866304ba27ccb028e0d05ce3ac442a858a80070c442b58b1b158e2d5c28a877d19da41545368a730cc619f433f9001148a063ca8e8dd3005e24b44aa89e7000610b20bec04b015e16dc453811d05d603d4386800902fa05d40cec007033a2c845b18b5d0f6e2b9455985150dee1de42d28d3b1c3a500435b861d05b20b6c0d2c3dd205d06762b5831116122bf45838ad1153e145437b8b890ef2311c2d28d3b280229cc82a8abf02a61adc16d8a4507ba1a9a0bac2eb27ee0f2c0ff411d8a5a184473783290b1503d63c6843d1bce497a057c04b01ea02bc1138007004a002403783ff09fe39ac3fa841f059e2c3c57f831116122bf40588ae7160e2ae4a0185130dee34847198a73245a1adc3418a4505be10a4837832680df1e9c8e781cd2aaa370409c946710ee324c6914025867e1e34380806f1fce0ffc0ba8e6b004a2f82057c22701ea012c003800b85d6229c19f83af02fa0c7c18e83ff01021ac40e386af2006002c05740f5844e2c3c025800901ea2bf48628b0915fe02c45738513235a29b45398a6b14ea253c5228c431a3e2ffc4b7920321d23a3c8a883c3138e25344ea893b023a2c1c37b877928021be41b78da2823b0024058819d2e4a1c043c682e302ce071c0fa85c881eb) (q (ReplayFast.packedGroup 6 0xc16287c9114654c448186b31f6e002466c805515ce0d7440180eb162e145405a8a6d129e026c819814f0d3227243df801d10c20b7c16e80f081370d74451809b105e4e5a075c8031f6e2bf428a80b514da29cc5358a3718a6253c52c8b3d02fe03ac3bf8841095a36948fe82df080e11f43d540eb9f6e314c28a8b3d0de221144e4801b0c420b7c04a85490292355402f8aad0352573a05ac095110d0156162890311463edc1d782e511a63c0413e875524e6478c1e980b50ec1000e0018226804f189c7aa4003804e01543f58003001203ac07a829b041e02ec07480a902660164aa58b1515763d5c58c877d0c0903d658780eb004e01543f5800300122bf428a80f50cd2185408a88871116016401287e7160e2a44613877d14062e6c51d8ab8822b14545368a6b18a6310c2a3874f049d03c623f902e81d7009c02a87eb00060024075829b041e1e7c05480e90e8a03c4ba141078efa2aea075c0eb0dee050c02a8b0710de1bb42ef80270fd6000c8338e73027e06a42018059111629b462989b50a8e184c46a839718c62b42075cb0f00aa009c00180eb020e045402c888b14d6310c07891270cc65d0c29685df004e01543f587a102ae21fc803873708320fc416386410c0d055e29685df004e01543f587310f42041c078927f11061c0c19490ff1aba0404323835b10ce0b2c77080290c762352078c5df0a5a49fc1758e6f0e060ca432280f1005619341e594fe81e303c446585f4822b009c02a81070a5a177c1718eb109fe0ca408a86630c9a449c548893111160cfc1ff81ed0671045629685df1d620ca493f87eb0b22162c3cf806f0896136c39f8315039e1b1446a41078a5a041c18590070c7202cc64640eb8286015400180eb02ae016408a415780aa050c0758003217a2c1c8938a91126201bc84b888681d7177c013800320ce1c0409f8059111629ac13387010f1239bc2f281f7032e379c3b487971e0e03aa0a1c00915f904fe0e3816680ab0154113412f936a314c714806d1b31015602a8b0e81bb28dc0c68ca918a61bc471f908713920b6c8b4854b060255a205cc6f10fae055a02ac027107a000c004812f00aa02e457e8b03160a042c28a8ea50b4238d43788dc3160e222c55c833f00b204fc6398a91151e2a542df8a0312b6270c4a78a310a8e05fc5e986b50bc21af435f8717075e11f427c814315ce27dc3c380dc827f0f0ca6140b980aa04bc013883d000600245368a6b14ea270c6218a311fd62bf4581810b0b02168435e81471f09015609780030012015457e8b03160a2c1c2d08a6e80ab009c001800915fa2c0c58285a100aa370c445813f1571015658286f100062c0c0048afd025e009c41e8a6d14d629d46218a3111c223741e18803103a02e457f819300aa05dc88940b998863fac68f8c530b42144c87490fb133227248028b97139e0b7c16e8ed31c363e1405c86c2833b129c2f241938a5a177c09788e111ba0f0c40181930c9a07e419984e71d0a0faa02ac52d0bbe0b8c02a8883066619320abc1b30e3904fe19f813f00b104be001812f02ad00be017829a82ef07c4a524157801203d4339867502ae40cc57e8b05160e168440b87751b8e1adc5368a7314d6253c5228c4319c6595c14e896d139e1aa41b7824b2169055e0ab852d01ea19cc2ef86630006002457e8b050b421bc40bb8059111629b4535894f1886067446f80d703261a7c4e385172b45067657e85a100b2222c5358a6d136a2b4458286f10cea19cc331881f172e035c0c9869f2eca0b5c87b8e75035e5d9a0c9c0d715cd06366d7819c82ef14b42ef805482af000c85e413f83e210ca07ac003160501566f582e30a3a220a017c43d1bd245fa013c22700060024013802f16062bf45848e2b160d00be02a8003161e009c188825714da29cc535894f148a310c5818b09160e0244b2b834b19e646343bc86f71c86248c296829d0bbe03c43318675084e25b4573802f21fe27544c98eb11cee07f48894055804e000c004814f00aa221c073d54b15f902260748ac080ab009c819814f00062c3c188800914da29cc5358a37129e29146218afd16062c2458283f3160e06f402a85a119e62fe48fe977724560c9c1b1818d04c6268a01cc94f146e00e46d240278006002401380890e022bf45818b090b42039c54889311c6a222c3b8878500b2217c1e08ab881cf2b9c0018b0f218a2c0c04888dd02ee19a488982e3020d02be3c685e68113009c0018b0f00122bf402acb03218a2c245828ae70b4220243bf888714da29ac4a78c4317f23dac8a888df06de092c5cb90f7095900e68d28d5a804f000c12b88a7004e263401c88d1286a12e44c740398006095c0138f9f131a0024649864115fa552c5878059111629ac62186c11605009e02a88a70006095c004803901ce0fcc013403980aa229c00180090f923c5401383af05ca022425e864f005214b43aa8deb110600e4383978c804f0d8c587813f015e154402c8363161e222c5358c43004e2d045a78d091d1e198c33483c30a5a33ba013c059161e2b4458497770efe06dc5358c4314e62964536894f004d02be58d830f02ad01560018257237a01547cf80ae80ab000c8de825700aa02bc073c8a7075e234202ac0e71e2a12f402a40f1931a1cb43208c9280ab00a4a1a80e70c26015400191bd114e) (ReplayFast.packedGroup 6 0x1b4a3d8a6d14ea314c000896f238e2bcc29681e70096175c8d78e6f086a10e4049964f006e026c0cd82c900220362051c007014603862d28a9e818b000c55885a5068a16dc0018b5b2e4e29cc5228a6d0eea06ec213808b03cd00560018271002a2da45ae8ab30eea0d14051401584e20054062877515562ca41a28c990a2629b46298c85025e3f5451480f0818b414c4438a6d14e629ac6428a451886347c51480a3068a1f7c55585131a4243a474340a3910e29b46428a2918a6414c71f804510de21c437789b10e2203d45554045910e29b46428a29146e414c4e88d9b210e48b416d916901464a4a00ac00304e22ac4b488b5b165e0d1403687750dde5c9c0708d3914da29cc5358a7505b20b6c6298a451a3e25bcb769633221a101c7a18045124225fc49e80150246031209ec13d110d0436289948726724f12009c227021a004c099c909104a1e4c2e8850d0d1621ac431929105060d7a009c01315a604340018b1f162e0134b989187024a2aea098c783036a0af45368a37190a26d471f8a29256e46c47348d9b22d22eb2052c88b14d6347c62190e9109d004e0868ad100260454001859704fe2c9cb5787d3230e049455e401395a2001c08680b7026616ec00997310262222c8c48a6d15e230ec0524131821a2b440038133002639d4098413d987629b2009ce750025012e308852d0b15004e0018b530b7608fc565804b00262be4052c6110a5a175c052413382165cc4568810d016e04cc5aa8b270a263a8c4458f7b14da29ac1d183a5190a253c61d8c431a3e2ffc5d98d9b12822802099c10b15a204340928131911629b451b8f5f157104961a98068822b3abc3c990f129961d72088c6110321043630b810c81eb366c4458a6d136a314c0369213210e152c2a280f4821b089c5688afd04e2001c4458a6d190a2c14629810b14522a7c57f8fd50a261bc407a410b80062c3207ac0e101e316cc16c82db22d1012e378888d14da28dc4da8e3f009640aa075c803185903862d2806d0e3103763378a0b235a109c5358dfd0ecd03062e18474803f169c3bf9073003e408425640ad8a5a434a04dc3450181019e85681c080870334460931a807327c401c4027955a169c5a240259a12356c33186cc80472b4c2898ad4803714547bb400982562d3c56386f10e362f649034003844e000c00480e7000600240124003844e009c01180031ce23b3c09e801b1f6e00240a586a50c9e1b4c77d4027804e006c0018ad1000e008c3868fb70012010c359888b14da29cc6298a59148a2bf40858b071612145487185470ef240044028e4305b244740d24043804e006c0018ad1000e008c7db800915fa2c0c5838b090a2a240c7d9877915ce223416b91ca804f008c0018701004e026c738402780ce1d0400d8003000e008c38688a31f6e222c5368a6b14ea314c68f8a31028614540218b031612009c57f409b9d9e1fac2ab40678136000a011c023044d010e05688810219008e021800901ce006c021805900062b447db80091162008c4458a6d14d628dc62989b51a3e050c28a817d1606042c5828b07200a44242a380670dde1dd41048b83080e2c24b7487e103ea0492033c00300362b446298fb702fa14543528a510de21b4c33189c905ae59d416d967d15e618541ea8ff08047002400188a30036010c011805900ce2b42051c301241d019e4458a6d18a628dc0338fb702162c2463c80c918c9022e629817d01b9019e46c8511015a3092013c61509e6151c332952b2256009c818405d80ce0c2438787148087089c001801b0012001c0a5809b029e010c4468025804a02c2021c00300362b441e88ae705ae026c8198fb7001241f4536403d8cce08da00dc01b044d008e4808022803b1a549489397295d006e001800900360074012808f053500962c980031146240ca379503194620fc1eb85010401007600d80090161006e012805d0006006c00e86a50086009417192d711463edc5368c530286145458186150a92151c02f8403007a211c7588703065259e43948111076e04c4191872b11a901be1a681cd01164c6cb32401d804a007402ec2e30006006c451888b110e0cfc3b8926900de0ffc9378e6b0fea028a00eca75146229ac68f8a6d1386314c0a1800900062364612801b00864b5c7db805d0c2a152457390bd15fe007484d405d8006006c96b8b0280870b8c00192d7114600241d783cf00ba2ebc65e81a30566329c7a693c30556038472e833c804b0b8c001801b25ae228c7db88d900121d040868c250286010c012888a808729b45358a7518a6270c68f8a311606185485e8aff1fd21afc0a286150a8e1524332952b26064dcc47d804280ab0b8c1a68cb6807b0b9c998828a803b1afc35a88fb1a25006e582801d00aa002400188a300362404a2b861302861a947db8b0315fe008c58380410eea371c2be82d114d629d40d4805f1a3e28c4ae7825080370b8c7db83f300362d0458b8af10c2a145405a8a6d18a6151c07589c9206604345938665007903ae30a82df06e60b7423d80f080373edc1718afd016a29b45358d1f0a2a0fcc37889c916062c240858ae7003620141b98b3d05be2c1c805810d2a562bfa02ac2e3000600241d783cf00ba1ab200dc51514da29ac34c8a3718a6272459e801b0c4206c416f81490a9206a4b7d8a9e803b))))) (q (q (q (ReplayFast.packedGroup 6 0xc48486b3104a2cbc1488163211e45ec63888770b8244a201cc00300422b4456580390f860e6c3424039800601dc001979f0b3a1f543eb894513b608fc56892df159616b45368a370e3e3edc008853915f20b5c839840a80432c3c0228ad1002201e406580d9027e20f429c802116823da47c18b270f3603b461985b1018e24e47028122804339645c280fd0c5a29b4535862f190a310c3f2918d004200e209fc0110a722b4402280cb0d662c1407ec77f0f722e12076c6631d2655d206cc0d9008a436c44480f9002103660658079008a2b44359800321b622245368c850fca28dc41e80110a7257dcb138a01074a4754aa284a31b3e3ed47b440cb800601e40228b53170a29b45358a37129e310c0018b53107a0a344168d5b1a123a3c14c84cd0bfe054c91a4079808a01e406580d91eb22d0206cce59018718645814079808a2b440088079019614e435980c3107a05643cd85c3107a3da48ba8b27284a3a4c21e852b06aa198c8e1872f024624e2061c77f0185032e0018011008a2d4c5c28a6b1886000c68492030cc6231203cc6b3008a20f456880110a72436c1058079018622245368c850fca3dbc55f86b314d6310c5398a59107a3da46848e8f005a32e2061c88914da32143f28f6f14e6296451b8abf0fba39643118949176625144d589f913b613dc78d916f109606d4160407980062d4c02290db111229b451b8ad122c22b2a022cb0f160a2c2403c804515a2004408580c30a7204fc8de888b14da32145148a75146229ac68f8a372e6228047bd83a515fe2c0c065965f0de23ed439080ed1b35030e06180d90021036e2f785270dc64ba4305806110ee45f476c855e81b31e542e1850d23b217bc29381f1200e036406d94cb2402105c94140db8c6e492437140d9800607c4a0887950b8614348ec900710ee465c2af94cb1db203f2061c0110f2a170c28691d90a4e17bc00594cb0bae11b432280c28017175c0054079960a2c24008804515a21d0429c807902165cc409880d880f32b44008810b2e6217bc29387930a1a170c8ec837500f2036c2eb811902121914a6587090bf1036eb3088b7150624c415e8ab880f31e4c2e1850d23b203042b4801901b6129c03c413f8f2a3a64749843d18664104158864c8263535474c41238c264a0a06cd1bd111629b464288b7116a04a45148a75146229ac68f8c43146e03643c18abd1582032cb2f8d9b13be03b4390886f0de6134a076c1af0e1e0bf46df89c881b346f44458a6d190a22dc45a8129145228dc06c8abd036a46c46448f1a81b3222c5368c85116e22d45148a75146229ac68f8c43146e032c850871b158221bcb2f8cdb1f0643a415089cc819704a425191d5128a19bc4ed912b1c7501165828b0f0022048c444888b0ee2011407691bc808b048c4458889008a036406580c91f950366022801101b2048c44588890ee20d840224123821601145688a6d14d6321458480bd00220364642879514523dbc68f8c432e6222d457f83610c46146c91891eb0cd6312206cc7950b8614348ec835501b2062a022cb0515a20044078804502461e0c55c412f9262222c61a91bd24ae2a62091c53911123a545368619134d0116001804501e35cc408540c18f26143406040d99866486ca65408b9cb21f745c28a6d190a22dc094877f157e0da473f8623074e2e145398a5914da28dc3bf82bf193a212a02ec1290e3a2f44137863480b3143429d4013800601da008c22715fa2c1400880d901e2017402c80030246053c09780131f6e1684b82405d80060044078812301b2053c2988a6d00b2000c5a4814f01163edc02e40d995fa2c14078805901b104be30f8e59168a16844e28f73024f243453640d98006042c00880f102460364009888b0efe29b4acb954281b30a6c10785a11cea0362045c5a10115048e0018ae315b2395c56f40f195fa2c1400880f101ea3edc003810b0c3e396458440f5800636e2078c01115a2042c0d08003000e004c5848e59016223cc088402d805a0a4c0c1405d8006053c4448a6d146e29ac6218a73148a26d46ba8b6116d22d6c46f846311ba20d4973815309a228f40dc4045af3e1672008c011044d004e4458a6d18a626d46428a29008a21c402e40118022016457e80030022004c5a9947916822714044d54314d9004e008801301e2000c2d08b4902620222078c011111629b46428ff902150116022888a81b304c4560405d90de1bd437989b100b9004e0018ae315b25cc46c94011844e00445698013000e2c5c58c80030eea2c7c35987ba818b0e946d98127040d0046001801300223edc81980c516a65cc429a800315a20b5c03b8af0818b004c0b8801102163edc30f9731000e3a52008c0111609005629686110b6e143437192e90c1500460098011016e00542b580c528361dd410240c580262b4400880150216001c0628b5d0dde22245368a37190a000471f89d114524adc57d8d9b210e272416d916902ea372438f40c5800e004c4448a6d14e629ac6428e3f148a310c51492b702620314633923d1292264c0f18ef3084e3c8c55c40c58ad602dc1028ac481471844056401595a2001c009810b02e20052022ca6d1c7e011200ac88914da38fc58386ef01620112008cad100261acc008801481371bbc67f8e86802316dc06280a30ee2506c3ba8aab0b4a) (ReplayFast.packedGroup 6 0x143430881b5019e051c0f38877087210d49a582c70916183403092e90dc5051e2db852d0c22033c00a81e70b16182430690ad26be076206fc77d1576363ca3d8a9881bb29b45398a6b000229146218af318022ada06bc00118bd02ee00680a98d1e06d2006c2271606037c0da800d03722c3c08580d7015202ea06bd1bd028e222a006cb0f01be06e406b81b50f121c040a8812f01ba444c006807882a3037c0dc81df111629b40da81e3001a2bf43438afe801b14b43c48701061618e400640d7961e037c0dc810b03be222c53681b50e02078c06b8ad103be222c53681e3036a175c0ef888b14d6347c6218a6d190a1e243808cdd05d62e1c0a894cb1e0e22e408491c081af175c29692470c9a035a0f1cc852cee2b4431481d082cf44646cd86231169049e30f85151116049c630400d8bae04243d2800d095d037606e80ec8177222c536814718a62c840f18ae4815302ec14d83e30152200c3e4848e82a3059c7c1866f19b6200c4a1862b02a23d4a0efc20f053614b487841478c3224c433481471c26135a0dcc1b50686037e1138b0f1606037c0ef8afd2226042c2d081b915cd077658c81dd1575077e0ef822683c73fdc61d41df961e2c0c06f81df01d22bf408581b991162b445368c850c5222e45358c4314ea28c4865814718a6253c1b18e79160e595c37b88171e6e06e20efcb0301ce222c5368c8515a2074453d810a83a304bc0008ae8837340040dc89cf0a2e27a414c8da281bf037c11341b99ee20c140dc40df961e037c0e881df0369078617585250bae39bc7ed870306520b8436f41df8a4a10843cf85b107d237ec0dd8d3326321c0c170412182423d120eec77d111229cc5358a45188630020e8cb0f01be05240da87a1084216c487089950ff6353c4b2802924ea08a41b241bd9b4e37945d941bb8a4a16d42cc8d331ca506e67ae8d9a836f307c65881f31b8905be685890902dd06d60088226826f1f247a04003800604da0d9c0030cb106c6001865c8093000c02441af80060ef20d2c00327b5068e0018c2e8343000cb6b419b8006450a0cbc00311e5064e001969e8323000c147418d800630220c5c00327b1060e001970482ff000c13f417d800614ca0bbc0031c8105d6001959682db000c7fa416780065a9a0b1c0030b0d0566001969282af000c5044153800635ba0a5c00304bd05260018224828b000c110414380062b8a09fc003043504ce0018ab0825f000c58f412380062d82089c00316b503f60018b4881df000c5b440ed80062cba06cc0030cc1032e00183be818f000c5a940bd80062b2a03cc00315f100861018b5480230044582401f9112415474a8a6d0bb656f2008c003003e004401080791f6e2b4405e8b5b1686186472c8b5714025cc454186491ef224c4555888b237a0fe411540bd800601e43ba8ad11f6e004429c888914da2c3464297311e8a269a03cc01f160e00845878ad100062c3403c8775111229b46428f71160501e65818775111229b464286ef146e01dc5358c4314e62914740809a8043007c00885390d662b445838775017a008403c8b088043000c008801f00422b445838775017a22245398a45018e1a4429285af0b12109cab040c780061dd444486ef1f6e2cbc28d8058817b007c0108b070eea24240859731018e0ee405e40c78eea2b447db82110dde1dd451b8c851816408c4e4851b15fd02f6b308a7e80f31bbc4448a6d190a28a451b87dd1cb2409c65a88b717a206bc09480ef23a90086010801100f21dd40634079803e2c1a03bc7e9116e09bc38e40458eea22245358c4314e6291453680390742467a01ccc85226e1dd43778cff18ce3a1c82491f88043000c00f8b5b0dde1dd45b48ae3004207f43598011111229cc5358a4518864b9c0018b5b16d222245358c4314e629145368ff50376415446f84270cc6054c4b689d500722cbc1488e7c807333fc4a88991129e48c40f0851e8043008400f86b3002214e401c941b0f720f9a01cd731003e506c5728add156a44bc444953d20aa044c5368a6b03be077451b8c85129e310ca058a1d116e2fd446f836713450086001801f15962b8ca0d83e714e629ac5228c4300062d6c3778b6919fe4b9c7fa905511be054c63689ce803f2c140108ad11f6e004429c80450efe2e145368c85003e39fc4d3401f800601140108ad1002214e403b8b490072000c0fe8b8514ea28c45398a5914da28dc3bf883d1f6e57dcbcf828d0e3a01640d788730a36007c5978e75156101de0228b8500422b4400880031f6e5e7c02c851b24162cba02cc00300f101160108fb7008a032c02c8077168a5cc47a28a831262222c0138e75237901de0108011104a02f4541893111163f5c8de4059808a00845688fb700220164b98920b1656146c001807715ea26e40b64059800600440108045018e1dc40658825113a2424b98963d150624c444585930a1a04cc02c850b10d60b2c40040c78d66031c56840cb808a00845688011019603640958783104a02f4560812f150503660658045004222245368c85017b02f47db40cb8042032c685812a81971acc0228ad10022031e29c87ba808b000c0108ad11f6e00445b088252f3e00e434d8795008a3f5c59782ed0a36222c03cca6b2dd21f0a022c0032f3e3edc44e8af9008a146cb748a6b1116167c0998ab0808b)) (q (ReplayFast.packedGroup 6 0x2ec587800d161243143e6801e81bf089c06f800d15a2042c0038b09160e2e24536800100262b9a06fc227161e042c00680d7960e03561018b08819f0f8c07580a881433d1405040bb8bae1c0439140a9887a1e346f38a9b091102869438b1481071f943f192b7176501e65348b89158901d63418c8080b3013c19d400d844e001c0064053807201261d091fa805707a467c4023990a44ec7b5809a801b089c006802302de00ac006802315a206d402980490d1e05fc445405380a600ac0068ad100f23eda015c02b0215014e05480228057008c015800d12120ee43488ad10afe020c2c991af1aa500ae0068b37004700347db81b5004620943158427005646f44458a6b1a3e014c076952b01f9014e8de8074805706d400693290047003456881b5005646f4445802300933edc07681130a361bdc02c4023a37a222c7db8049004500ae085802b001a06d4029829b00eb222c536804901a901b630c8b1480b71e7c2d883e90842438409d84750a1206c2029c02b036a00342928fb700260354536888b1112164c367877107d24edc351813b10fe1c0c3828329272e06c419b85bd05c100ae08585d5001a004c5688fb7036a03545368ae711121dc4015805b00a500ae3b8877d158200ac02dc4210375014e58c8973168500ae1ce861912e6041c6d9402394da00045778aeb0cca15ca006c0bb019e008c015800d036a014c02d806d00ea098400c82eb0f12129c380850d1dca10941e6827480eb0bac3c4870119ba2e1c783818f161d01b600d821501da2b545518b110c3e387a02dc053004606d4006878900ae0bac380850d08be17442388ee5014e0f3478b833d0db22bb40828879065e01d40d78bfc80af1c0466e8b8706a63c1c7d040538176033c015805304e22b44085806d01ad014e01580cf01760034011812501be06d42e8850d08e2401c0d987890e02220c29b805300ae016c82e879702f20284071844f0ed61d9c195880302d6198c46e8b0e81bf2a445478931190a037c070814502fe41b2070c61f2ced037e0e88ad281af2b9c0cf8199233a0792067c1b500461e2400680cf0d26045406b40dd879a483206bc50d0b6e10f45c694b4819f0c2c0da406d81ae222c0368ae88047089c011802b001a06d4568810b0d1e01e6058812715f901b60368a6c80e71f2474a4023961e2b4400681b50056008c08580730c3e145470f8a9e80e71a3c57e4023960e0034067802300e6425c444407386c629cc5358a451886300455c406d98a624348e340338ff61e844324023844e008c309802b001a06d4286879f0d1e00cc039814300f20b5c07780ed0cf205fc097811300da174437b810c80e700ac00681b50d1e00cc00d80230c261c340398ae515ba2b3c56a8ad30cf23a8c0a0859717ee282c1e283c71a4210a42bb4073806600340da868f01bd00ce00681b50d1e00ac0198b5d01de2b9457d8c2b16420e7437b84fa8067042c00680230c2600ac0198ad08077222474a8db314e629ac1d08a451886208c10b40338ad606d434786b315ce0b5c06b8001073a397c2a18a8f15062a1c893867f1a7e19f45838001151e208c4a889eb12ce0e7416b803b0b5603cc27d86fb088d008e00681b50d1e00cc0398ae500462b3a039c033001a06d434780df021501b6138806d01de2bec559919d164101b6138801b00e60b5c06b811301da04cc097816d0cf201b437b948709c2256c9bd842b07360e6450f8581209101ce54e8aeb18ba45d2019cad1001a00cc0da868f15ce042c0008a6d1116019e0708afc80672c3c0da800d0d1e00ac01982d70216598403386ed09f62bf2033c00d005606d401982d70d1e59840008a6d151e2224033866311ba2c1c57e874309f5019e2db879f0a1a1b8c0bd87fb0dba5bcc3b14033836a1a3c03c8af315d2598430f8db30efa033c55b402b844e06d406e800d00e6047401581090c6e00cc0da81110bae14341a18271111629b46298c8500ce184c304860d0ee6063445c87fb072e33f42f281d902060064212848a82071e240e58ed90e7d019e08486370f121c04005806107fa4d2c5f9402b823a532c3c487010a1a019c01590af0ee5019e22f815080571434a6585d70f121c040158019084a4d2c8578029020607040a3860a8057532c2eb802b006e07bc2fb87fb0fda019a015c5d72822186c13b81eb0055047608e8179021218dc01985d70f1214342e8847105ee1b8c3fd86090ee6122c0ec96f30bc90546add85e4823b14342e884710239051e30d848a823b1c0422f87890e0213bc36b407381ba00340da814701de2b9457d800114da04745988c99235a2acc0398b20828f037400681b5028e2b3c088834300472b545698597235a29b45358c53190a347c62181431b4e2b5456980231d462ffc74490e9109e412484a41478216047406e81510369020e445814714d901ce16185270bde171c03985632166365404181c482a30d0c06f411d801a044406ec227161e2b4406e836301760474583810b15fa2bfc05885131d4646b437b88171a4229b45398a6b282a32145228c431a3e0b6416d92b71eba06b46cd87b11985047600681b501ba175c2db811c81bb2c3c06e8226828f000457340dd81ba02ec0858ad101bf2b9c0008a6d0162222a06ec10b15a214b400686110176051c06e888901be2c1a0a3c00d0b6e) (q (ReplayFast.packedGroup 6 0x44e45d980b3153e2c1c4448a6b1a3e29cc52c8a6d146e0484a128083164d04864fc859f0cf619dc22984f722de2c1208ec001069a1b1a059c5c30d2231c429280b3013a1a8454540ff8002053c926839701fb2224643962680e7042c07e801d00463edc581861900e60a6c08e888a80e7008c7db861901fe0074039811dad4a29b2039c88911161dc403991bc81fb042c00e80fd00462c1c6768a6d190a2c0c7db86192d3101fe0008421010a172c254856900fe32ec92d82e6823714541f64119827a2c6a083c0c32d7503f6000801d00463edc52383c101db053c4448a6d190a238cb5d40e181ca000200ec01d021501ae3d0806a80c7000407e87ad148e005c0978a1b0baa03b200ec063003a1dc40838023213201ae00082e3039a14fc22d91cf2aaa0d3468381570272411c0149397059620ac281815480c7008c0838141020e008c7db803d237a049c445403d811e008a00ec023027600f408d81070f3e1a3c00e80231f6e04645838271111a29b46298a6b1a3e29cc5228c8500362bf430f854915722bfc54f90012a3a19dc33d806b00c60b74070411984e222345368a6b1a3e29cc5228c8500463edc00d8af3153a2bac08c8ab715d21f6c33b867b2a3a16cc0a2401d8002242422d801d10ee1e8a08dc0231f6e2c1c4448a6d190a2c0c57f8de50dee048201ec13b0046045409d810700462c1c4448a73148a29b44e18c8518a61c347db879f00e60a6caa7811d028e2b9c57e861f0a2a15242d991c91606151c1398ab9094a06f4a8e803d0235051e0378000828b25340b34143aa5a0002047c08f000104ee08380230276050648480010ba214343cf82e309fe0d3c3a9934b2f2612d48a79015034a1baa09dc10700463edc444812794da3214000879f05c613fc1a7934b2f2649a480a83970316472461c8e03162903864a684052232038208ec13d1541041e07781068233046457541158afe242434887771aa5041e0838115004504663468ae8822b5cc47db810d832e3a52083c107004603fcb9880010afe242428685c3208a436462b4107804603fc082c001010a15fc48f924d050a527a07fc0231f6e0354077c17116090356b9880c31d2900ee5368c85014100b603b83a68047042c016803b004603bc57d4023800200ec016802301aa2bcc5ab8369111601e41e0804f01e5035606a803b961e2c1c016802301fe00ea081cbbd19a500ee0008ae715fa065c01d877d157255541e08397153e16946cb40ff8002008c796802d1572205c3be86050d1e2c0a016c02d161d03ce58c85a5155500b6583802d01a9036600087710efa1de422d8ac680fb4ba4373402d961e2c1c06c877d0ee203cc03e802d00462ae400081cd069a0394aaa91cf08b645ac0bb873f04e20e5cb0288771b2e184c08c40d9911229ac6218a73148a29b44a78c8518a601f4359802d01b2449c8fa88170dee374c6e28c1f0d062bf437c8571053a24b41d48e8913e2085c24087be81e701f435980230ad603643be80010b6e012c1948dc1157103664448a7314d6291462191270dee371460f8cff183901f65878b0701e62c1c01680230a5a01f43b8877d157200040e68dc12aaa473c1e081770e7e21dc0ab81392c0a036408c407d960e00b45738b0315fa18a401d402d804601f45878b07005a03ce8de888b14d6310c40b959a805b008c016877100e503be5ae8b63171229b44a78c850ef259743db88b5116e2edc5b686f706d617748cd40eb800207348e840cfa07e2b1a039c0011bf6299c1f4402d805a008a022ceb1000100b6000842121c20fa40168bc90c2601ca011c10b161e2c145838775111229ac62186ef14e629145368a37190a01dc6338ae7008a008c3e980ce81c30e7c45d40df8002170c67240cf8eea22245368a370dde321403b8a6b1d2a22dca0583a123aa101c6cd853d0f0103163f48ae700462c0a05dc001039206fc9e085b8814b11bc5ae40839cb21f74309814c80af14942d7856b0bde37d42af8611235e079caeb80611db2120c856402d8c7e10c200fc0010086247a008d549000100365838b0515ce2c3c5818a9f0eea4bd45368a7314d632145228c43226e008a003c2f50003089c568810b000e004406f800d161200041a18afd0f0a2ae400f87010e4a2e1c66b80c9084e2bfc0588a9f0a2625748ca80932cc23c1c7754001800e0034584888914da32140168001032e392a000c007001a22245368c85161200b457e80830fca29ac68f8c4314e6296400f80c51f6e2c3c0008aff0162144c87480a5060e5d22000cfb7161e001c4448a6d00022b9c29680df00221c043c680cf079a1c9a016c00700220d0c06f401f801a2c2406f800700221c0416a887305ae2b9c00f87710f0a2ae439281f1170e015c1a18cd71e0e0cf4213827115fe024c4ae401f85ae2b9c16d82d910e621c40068b09000e22245368c53190a270c3f2801f15fa1f8c95b8945125624944bb802d032e472407f82ff07be1532016c00d000e22245368c8510e20b5c573801f15fa4adc58487e5010629ac68f8c4314e629644398fb7161e02ec57f80b127aa43a40528307005902ee003887105ae2b9c00f8afd10e602ec17f80e11c3a318454f80a301cd038600382d715ce21c400f888914da321405d80df11660444aa740bb801a22245368c8521c9007e00880df0026) (ReplayFast.packedGroup 6 0x7b469280290d92113cb99404b960e0bec0008033092e2c3c58380390096019c029404b80122c1c025888714e629142db968f03cd012e000852d092e0b8c19f8593235e012c0f3810f084e493ca57403980023cb458382fb000200cc5878b071e5a026401c8053910e29b45398a6b190a29146218ae700a62c1201cc00100120cfc01c8f2d0e960b8c1bc859302be014405480bb0f5a143404f8613063a05dc16583970472219c45c81db1006395204cc009067e17bc000874b0b86339482281e9037e026404f40a980021d2c2c9805119ca027c05d81e901330b2c11c403980021d2c17185af235e411405d831d01960b2c11c81e903da14ba019c10b00662c3c00f9099237a4ff2006c00907fe01fc000800907fe493448f81a5003e46f4a0d800d0a4e5bf200fc00100120ffc171833f003e010c066825d1df202b401180e700721d1427a831c8073039ca0d80c48067042c000814905c6002419f8099237a02a4059803301dd0036000888714da29cc5358c85148a310c0068039298a493204cc00102920b8c004833f0132034c019c1432aaa473c27f858d027207b406582cb0065034e2ea800c818b221c5368a7314d632145228c43160e015c58780c51609026600082e31e5a026205fc7750e8e0a52059c88714d6310c3ac40a980023cb4006809d948e000204cc00d01a60002036c61b030901265668347156500e66428b4115de01245a1803916950026004810a80af065c45a40518002164c82291bc806b1f2408d40238c3e01b200ec00104ba4c6c0fb8cd32f1a57c2004c01d004600241a180351f6e015c02886aa80af00740048edd006b00740048343004600d40288f9914da3214b4c8197003a00241a18023006a01447cc8a6b188629b46428b0f2d32433433186130f1a1c0404c80570326018204cc035003a00241a1802300a23e645368c852d322c3c57388b7161202c406f405780021f240c88739083e10540e781c7020200a2028c0010012015400e4035803a00243c68701004610f41f190f32bc213ac0544009800200247db8023012a222407e8a6d072e00d492680b2806b00040119731001202544448a6d190a2c245358d1f14e629647db8e950c46007406a839101fa04a42768ae7073e2a7c55c8aff02ce2ecc2cf867b0a3602fa004c023003a002401a973100a204ac086405180020b8c1a6879b01923c64a5e82af06623814a5f8f7a806b002402880b100690146000800900460074028852d1ff243c454182af1f110026011801d0012009c095888914d6310c0d98b0f01b6121a013c00105c60d343cd87f71e3217cca5e81f116ce57846e58165044606948918bb880130004011801d0a4e0264095888914da29ac6428c432d76184cb7e9731161e009c04885c30abe100c14f811f0011009e000801d0a4e5bf40958057013a03e420180270011026600082e3069a1e6c3fb89cb0be60c7c0e481a50132032a076c19d1d65037e1cf8129111629ac6218a6d129e201c6848e8f06ce126206dc00105c65354990403d8bd602b2011c001003a008c01e84ed1a1502ce64281971401020e00087012f2500d6b988082806300d401885d88107222c5368c85010622d203cc00127821f64014403d8002008c286801d0f26185c039803d00f20abc00c888b14da314c64280b30e025e4c9a584251dca117c014848b01b6006c0cb88b50f9240dc73940db8ee618dc3a840b380020074011803d00f20abc4458a6d190a185cb988a01032e020e5878f7b0252222c5368a6b1886253c573839f15fe2bf403a8513109e3fac40f8d7a80f3000400e82e3004614343c9815d0ba20d3c77284a7006205e40c380a707863be407186e32f1a184c21b84711f525cc44018d2b161d00f6000807305c614343c985c3007a00640608f3f09e201e40d9807b2782154c2ae962b0eaa220c3af886680f700042e182e30a1a1e4c06f870903ee56ec9248a490dc6117478b40798b8614343c985ef01b6037c31b95ba80e700040f8834d086500f6000834305c61e4c0928072805f000455b8af10f065522011c007003a008c4128fb700f60fdc5418931111646f4098802e804700040a4801d0f26008c01e91bd111629b45358c53190a310caa787c91ff21c0402a8e732f26100c50295670892566c401862a807b00040118149003a1e4c21e85791bce0abc423888b14da32147fc954f0e022e1c3e488cd0b35008e00e8793107a0d0c09891bd111629b45358a75190a310c518807900462804b9888b702522b9c1cf8b0f160642f4acd862d007901e6000834305c6291c039c085069e129c52f403d9fd620746f74023803a04c48de888b14d6310c5368c8506862acc54e8aa9154e2a8c03a91372cbe44ec6248f82803b042c00e807300463edc01e807904e203b444540798002008c039808300de008c00e8fb7016601e4076ca6d190a03b40398afc807b000400e808300e6008c1e0803d1f3229b46298c8500023edc171834f15fa47240588397265e471a076c61f2d31020e039801d004603b47db40738106007403980231f6e013c03f84210b860064059807914da3214ad6909d21c242c43b88ae7160e0004210909d0a2232ec3e48e950c4a201437b869881670074584408380e600740a7888914da3214b5d86130b86008c7db86250c461acc07f8b0915ce)))) (q (q (ReplayFast.packedGroup 6 0x2dc4438a6d18a632149fe8b3116aa068c612819b1d121fa43888df11362251401f896080070004004833f001a000c1ff810b002e07348e7955500aa05dc09c8397160e032c140802b003a01bc138806b008e2c2200ec6d10001005e0858003160a007c00b8b090efe1f740338032802f000400b810b003e00240018b05001a0b8c1ff833f09da025458386ef07e6007200bc0090b26000c1ff833f001a005c0018a9f0b3e2bfa00fc001001a000c00f802f2e62002458283ff09da2c1c3ba8033801a3edc6a48056805f0a6c08a8270803f5cc45828001003e0024001800d0de20b8c1ff833f09da2c1c3ba801c803f00042c9800900060ffc19f874b001a005c8de80511212143428580bb013e51ac845401780021d2c17186a3272e4be4a57843f066d000e00b8003161202640018b09003e00340478aff1f6e042c57e87cd0d19000e0008009003e2bf400184ff05c6042c0068fb7067e1e7c9a592692f2640541cb802f23922a0c507803b028200ca01dc00105c6117c9cb86d8806700040048017003e0cfc006808f01622bfc1718fb7160e49bc3be809323ca2b02017c00100120cfc001879f09fe4d2c1719793202a0e5c00f800d011e02c47db810b15fa187c529401f80fe000a00bc0010782000e000800d1f6e042c00b800315fa187cb5d8a83126202d404780b080070004001801702560024171810b001a0cfc042891f249a297c0e192c7034a032ca4c931b20ee5c6400f85c7252256ba00fc00d1f6e041c8de8d48802f00040048003002e2bf400680f105c6042c7db833f011e2bfc346877128360604772845f07ae1b6200bc0010012000c00680f105c6042c7db833f010a247c0828a5f03864b1c1fb931b06722a0c57f91bd0126283c8f28b028007042c000800d002e000c276814f05c60de405b8fb7003e221c08c8a6d190a5aec02b861f06ed007e0008017092e0b8c1bc80b0802f00040068fb7011e46f400b8095110e29b464281070215005e0008a47001a13b40478fb7002e031c03181130eea05f200bc001002e002419f87ad2e66132c006808f09da01041fc91bd148e3edc7fc801f1506280c01791c700be00cc00082e3019600a4192808d014e1044b0f40338002001c006808f237a3edc523801b00463fe45418a0309da010400f802f20664da48e3803f03fa02dc004811700e2257c4df8348805f2c643ba8b16804f03640198b56803f00ec443401d80024bec9648d54801b2b9c00f8009004e0ffc017800d15fa0074584810b161e02bc0588aff009602663c28ab88097144c4438a6d14d632146218d1f17b5007e0008009004e0ffc01784ff001a2bf400e8b0902162c3c5838033003e02c457f88871c6629b453586830d023214621844115cd007e004802702160ffc19f804b003d00be0008009004e2c3c1ff801d0342165400e8027161e04ac0068afd1612042c0588aff110e144c5368a6b195a32146218d1f21d21104017400d8012009c1ff807f0002002401383ff010a0b8c19f8a5f0002002401383ff249a247c14280cb026a069404282e3021600740a5833f0b9639442b4846108ce1bac253800c804f00040048099013655548e7813901960a04013833f039a0b8c6838177161e00740a58dc10f4e03ac8238de30482100c232844f24220f0c0b981ed08c2126c46f8ef915221ba45018162813700040048099003a03d4a6194bd02ca0f6415381f1004e0abc582833f29d206a494e8b08804f000429f801d004e03d204cc01d019200041e0801d01e902063bc94b880eb2aec1a38aa080c313f43c6843b083e11aa029c6090c36120c030403381b252e2017c00105c6002419f802e806300cc8b38347138100760188009067e01cc1ff801d00a600043c4926902ba14342e88ee508e205e4053978d01c5014e004803100e600741ff810b161e00040ae82e3067e1e4c28685d108be3b9425386d902f2029c0b483c301c61b8cbc68613086e1d9c40180f11a5500760188009003a01cc587814900a60004171833f0f12487c041810b07fe05749a5843308be3b9480a81f90db2029c0ad839706360b341e180e3217a04dc4544053800200748de8009067e00c4039810b15fe2c3c1ff82e30072021452f81f7086500e655c8b03160a2bf43438dc2803b0004171803100120cfc03983ff20a2033498d95e11df207dc42380ab191a0072019c0bd068e04ca018c009067e00cc01c83ff161e012c57f80310162042c58390970012221c5358c43067e0ffc0298b81016e2bf409e80010f3e14342e8934b2f26449c014866305ed014e583941b110e29b45358c4323ea32146298ae7160a2bf489b882300ea319c7448bb4806300041718085249a247c2e38d5114be055c14281a5032a527c014852702f6143419a86e300623be2025c00105c6010c066825d015616ecae7831d22b20f640ad97230b16163c040815708aa054c0b040398216000401982e300120cfc01c804b00a62c1c58780990ee21dd42868b05028655540e691cf02ae341cb3281390052411c0f682cb1f82055204cc00104e2002419f888714da29cc5358a45188602640e690d52cc902666298c8504e22b9c5828aff15fa44dc03a8e890135014e00080e50065012e000803900660b8c004833f092e012c3d081432aaa07348e795790b1a0ca40ab81770272) (ReplayFast.packedGroup 6 0x164c0048889284a29ac33c96ca802b005cb988033002a009c000800306c601d40ee8b20802b000c2eb8001053609c400a861307fe3de2019c033002e00041ff8b05111a29b451b8c8520665cc400b800306c63de497d807717a204a405240338a4e000c2eb90332e62005c000859307fe00cc00485ef002a057a019c5930002002411e402d8002019a015c00101e5009e819973100060d8c44392fb14da28dc642894f140218cc3188021814a01dc1328b4d16aa567c5db4017802e007e009800280372d3c0108b4c802f2c1401f800300a22c3c583801114822a3c6e28a3f183d002674a88890c2629b40d5855e8003042c00b8771004e0004004800300a200f4074801b003e038c063804300aa12dc39a846b294e018478386d8803f005c3b880270002002400180e900363c74076401b807a01a40954017803600b400b801f0d1a2bf2003c0071575006e0138009000601442eb803300361dc4015812a8037000c2eb80270002014401e80e90086006c03c80ed0bca011c04a81f72a6a01bcb90837f00a5006e7db800907e62c3c00d80390066007c2cb940314d6347c2898c4321d229b464287e325f6314c8c78bff14e6296400086b300060d8c55c80a5057e446c61e88151749007e00f8afe8037000400d8afc8067009c01980690001009e0168afd0076009c00b801f0d1a2bfa01dc0030bae3edc045802d004e005c00f800100a200f407380ed0c1200e401d804d0b2e500c97d8a6b072e347c0378057008e02cc2f28419090a10040328606809b2ca41018b3080772c641018b208073002458440278012009c0a740178072005c3e6801f001202dc7d78118802f000c00b80ed0f92000400480511f6e18240a585d1083e141c07f84bf0dc217942428601016603da01cc07f002d00b6000802d0005009e07280238102033a00fc0010076000a00bc00907e500060048023157244fc00b8039000600040218009027e009c00f8b0f237a00f4028888714d6310c3e8850f0786200c8c5943a80730004074803d000601442eb801700f2179402381f700de069c1be8334802f000c0008023002e009c004813f003e2c3c8de812b110e29b464283f3116a00e4b294043879a029a013d0eb0111008e00080090191005e03f80030002008c00480bf009a005c8de8085072e04ac52986130201008e05f80e9011a03141c08e6e802f02d406580891cea07dc0e940019606000c004813f0002007c02180e701ca009c00b91bd0046221c5368c85011d008e0048001000604fc00f804301da107c07391bd0f92008c1678d4a811f36ec57e402380020024001813f0122007e1e7812d23da029c95a4017800600f405a80bf072e013404e801700fe4b1c98f8001237a00240a781830c32294a00bc01700050006081801f00460414004800300a200f4047905100022c3c1e1806f072e0c4496e401f8116000c2eb852d003d0416072808a820701fc045c0030026010e0048fa5161d001e003808a8003010c000405580aa0002080c7d9000103fe145800081f31c4c00040f5aaaa0002078c4db000103b63c8800081d3057400040e789fe0002072c3c10001038e90f800081c311e400040df96f2000206cccb700010356795800081a715b400040cd9e5a0002065c3210001031ebc18000818b0dec00040bfa49a0002007c00f000102d648f800081675e3400040b184f60002057c2af000102b615280008157001c6be40a9a39e0002053c1870001029600383a68147558c000409fa8c2000204dc5f300010266b388000812b52740004093a97a0002046d4c30001022698d8000810f001ca0b4085a4d6000203cceb3000101c6043800080df0c74000406b862e0002031c32300010176192800080af0c7c000405185ca0002026c3ab0001012e1d68000808f071c0004041839a000201fc34d000100f61a7800080670d6400040098006004c004402b80020d3c076401f800213fc02240098012000c00084ff26961e42004c0090215006e00085ef0a4e5c7a004c02b00360024001801f005a00eca0d80b7016200ca01dc001069e0b9498d905101560374081402d8002247c9268285075a01e2015c02b0006005c00d8009003e506c4438a6d190a2804a0d888714da28dc359973125f604a400e8631160a001ca0d973125f640cc4438a6d146e32140018363005900be55d8783162d00ae00180170036028c058401f803e000200dcb0f0012006c0008003005600bc00fc79302ba007a017c023016e506c0178033827a2bf2017c001069e000c17291bd20a20f0cb98905f1a5500ae000834f00060b94042891f249a20e452f839724d646f40ca87d90866184ca0d8a52803700240008003069e006c3b8941b0302007e77283cd030d006e000801b069e000c00b82e5110e29b451b8c8514024b2ca3c401b80020d3c00182e5237a414401e9442802f00042eb80850a4e172cb7e85650c8618fc20980292ce2070c322854e8013042c07080010012291c05b800301d2005c2ea8afd027a30ec0ea8a0d151e029400d87d10a1e19e487484d5054202fc5f340098012042a00ecb17009a0172004c00101ca002200bc00106b21e547d094bd02ba0cc2006c089111500260008a470baa03a40398afd0012005c006846f137900360068a00802f51e43ba8158801b404c53e4009800e)) (q (ReplayFast.packedGroup 5 0xe5c07a400f9112000c1b18a6b188629cc5228b0715fe47d40db400980120014001800f000f14e40008067000d003e02885d70a5a003c7ed870306521914b3c80d301e201ac2fa82ad0e65002657e8b0f000a0024347930f1111004602087a101f247bc3fd8071013100260048afc801f175c2968e6e8013001400180cd03c21a3c000801900b60012003c88914da3214629800306c6187c28a91c9027a3a5488b85b3094a021a002c10b003e00240008005001e02bc4438a6d190a004450080150c3e001a00ac0010012003c057888714da321450080052c4e0e5c5358c43129e008400186130002052c00a887d0bca07dc048802d240a17f49748f17003a1b94a2184df151900b62eb805101a1005600185d70c260004028801500160094902802d00da07e41e5833c805b4ba40a58607003a1b9425584d908d2114424540258bae0144156806d0c15008600185d70a5a044400a401d829601f200ac613161e05d40129478800f01d45908b17000e2c6a008c0010012003c057888714da321400280110002000c028803f0126023408e9205079a4eacb679627072e01740518ffc80230024000800f015e221c5358c430006014401f8093011a377c06e83c3006e11148bb880311be2c3a007c00f003a5cc4002800100060d8c1ff88891d2a03f453686250c4628dc00a400fae62002400880010006014401f8093011a04741e693ab001e026c02b839700964bec2c980bb23790046004801d2e62000c028803f012602346ef80dd078600dc222917b22ee2c3c401848f11be2d040088a8e803b007400197310012000401383ff21b1007600480030a4e175c01f80271cde02c431f80848037000c2eb80da800b0024000802d015e221c5368c851402065cb988001001200b4057888714da28dc6428a0125f60014359801d0c6204a4001836300360052002c0012e62002401680af25f6221c5368c85140204a451b894f00060d8ca3c80050de202e4010400582525cc40d19479251e1bc41378bd11b3602ac4f48005031215ba00acab9002a2c12016c02d2e62000400d83ff1d2a184c00c80090b8613c403d402dae62000400d83ff1d2a030cb98800100360ffc74a86130012000c013c5270bae01141c480d50e0e191404b401b80e6002200bc1090f2650441168bc7086e191200ac0b90149002600f801700060d8cb9890330012006c00a80fd1ef20f9c0948a6d146e321403b802197a2029200ac00100620122004c015005a002400ac01520665cc40018363110e4bec5368a37190a253c50086230c4a0082004c01520665cc400b80010b260ffc58280090a4a50941c3859f1566) (q (ReplayFast.packedGroup 4 0x4ac00c800700060144098800f0b8603042788403083a01ec04286130aba22d400680631506057c0d48ec10de21c82007c00f001200041ff8005237a003430c801396821e0c560400f800e000c01380070036002400083ff0c2617bc8de800c8013003c00440118686001a004c0090be20012007c055000d002603980078006004c00380050006002408987790efa048c06980bc8013001c00280090022008c0eb801d001e008454180152391008650191c700be02a2007c011000e00140118003001e0084304802a8043000c010802b810a03d2010c0030bae00143b8841f01be08c4075887d0e061914258860e803b00140118007000200ac3bc8058801f001c00280110046010400481d70002000c02882bb161e0a6c314800f1116365c6c98a6d072e1f24629806314aa03aa008c0052132001c06980028013001c0028009009e008a004c007000a000c0089098800f03bc002c0030026042c002800100060144003833f0012001c0028b0f001f00041ff800301a6035a004c0d907fd001e0078009000e2bf2004c009000a007400fc00300a2175c38080790bca011c0fb81a704aa1e34892401d800a000c00bc7890bae1c0402880790bca011c0fb8de717fa005c3b4804b1e0e0e3a007c00906860012004cb0f01ae00240078b0e802b) (ReplayFast.packedGroup 3 0x89c0858007000a1dc40008009001602b4380800d07fe222c5368c53190a003c7db8002801f187c01a88b48007002c001801f000d0036001800d00123df40024003801200040058007001a0ffc0568003111629b46428017000a1dc4041870100a24d2c772845f010a00a41e680fb125e011c6f380e107163c5c04f844908961f2452480a0801b0044005c009000a04ac00380012e62003c057802f07fe364c7bd800d00260e5c309861f000e00143b8800300161c2401681091dc9002e00380050ee2000c2f2800b004a3b9438386448027004c002400f801200041ff9731000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472481 : (runProg 6 (evenMask 217) (s2472481,get4 s2472481 0) p2472481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h53 h58 h59 h61 h64 h91 h96 h100 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2472481 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2804 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z953,Z3708,Z953,Z953⟩,Z1687,Z2317⟩,⟨⟨Z459,(R u121 Z2944 121),Z459,Z459⟩,⟨(R u70 Z1097 70),Z3875,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1874 u5 5),Z2399⟩,⟨⟨Z613,Z3292,Z613,Z613⟩,⟨Z1277,(R (R Z4093 u32 32) u96 96),Z1277,Z1277⟩,(R u100 Z2042 100),(R u121 Z2516 121)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3472,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1458,Z2200,Z2660⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2823,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z982,Z3739,Z982,Z982⟩,(R u100 Z1733 100),Z2336⟩,⟨⟨Z501,(R Z3103 u123 123),Z501,Z501⟩,⟨(R u7 Z1130 7),Z4021,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1921 6),Z2424⟩,⟨⟨(R u6 Z647 6),Z3319,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1319 u122 122),Z4122,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u57 Z2081 57),(R Z2566 u58 58)⟩,⟨⟨(R u65 Z834 65),Z3521,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1491,Z2235,Z2686⟩⟩,⟨⟨⟨(R u1 Z377 1),(R Z2880 u64 64),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1003,Z3786,Z1003,Z1003⟩,Z1784,Z2361⟩,⟨⟨Z551,Z3186,Z551,Z551⟩,⟨(R (R Z1184 u8 8) u32 32),Z4040,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,Z1958,(R Z2459 u64 64)⟩,⟨⟨Z686,Z3372,Z686,Z686⟩,⟨Z1389,Z4140,Z1389,Z1389⟩,Z2126,Z2594⟩,⟨⟨Z875,Z3589,Z875,Z875⟩,(R Z1533 u96 96),Z2259,(R (R u53 Z2722 53) u61 61)⟩⟩,⟨⟨⟨Z424,Z2903,Z424,Z424⟩,⟨(R u6 Z1060 6),Z3837,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1838 100),Z2381⟩,⟨⟨Z575,(R (R (R Z3234 u59 59) u61 61) u64 64),Z575,Z575⟩,⟨(R Z1237 u27 27),Z4060,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u71 Z1997 71),Z2482⟩,⟨⟨(R u71 Z726 71),Z3415,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1427 u96 96),Z4163,(R Z1427 u96 96),(R Z1427 u96 96)⟩,Z2165,Z2633⟩,⟨⟨Z911,Z3644,Z911,Z911⟩,(R u1 Z1649 1),(R Z2297 u61 61),Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u53 Z2809 53),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,Z3715,Z964,Z964⟩,Z1710,Z2324⟩,⟨⟨(R Z468 u66 66),(R (R (R Z3074 u58 58) u59 59) u64 64),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1103 70),Z3879,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1900 u69 69),Z2410⟩,⟨⟨Z622,Z3298,Z622,Z622⟩,⟨(R Z1293 u58 58),(R (R Z4098 u32 32) u96 96),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u100 Z2049 100),(R u121 Z2529 121)⟩,⟨⟨(R u1 Z798 1),Z3491,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1468,(R Z2217 u123 123),Z2674⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2839,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z989,Z3757,Z989,Z989⟩,Z1760,Z2341⟩,⟨⟨Z507,(R u121 Z3143 121),Z507,Z507⟩,⟨(R u71 Z1146 71),Z4025,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1926,Z2430⟩,⟨⟨(R u6 Z653 6),Z3325,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u91 Z1351 91),Z4126,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u121 Z2098 121),Z2571⟩,⟨⟨Z845,Z3546,Z845,Z845⟩,(R Z1505 u32 32),(R Z2244 u36 36),(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R Z2884 u64 64),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u53 Z1019 53),Z3801,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u100 Z1826 100),Z2366⟩,⟨⟨Z555,Z3199,Z555,Z555⟩,⟨Z1196,Z4045,Z1196,Z1196⟩,(R u7 Z1968 7),Z2463⟩,⟨⟨(R u7 Z695 7),Z3378,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1396 u27 27) u32 32),Z4145,(R (R Z1396 u27 27) u32 32),(R (R Z1396 u27 27) u32 32)⟩,(R Z2140 u58 58),Z2606⟩,⟨⟨Z882,Z3596,Z882,Z882⟩,(R (R Z1555 u27 27) u32 32),(R u100 Z2263 100),Z2753⟩⟩,⟨⟨⟨Z433,Z2909,Z433,Z433⟩,⟨(R u6 Z1069 6),Z3854,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1842 100),Z2385⟩,⟨⟨Z579,Z3241,Z579,Z579⟩,⟨(R u121 Z1252 121),Z4079,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z2003 71),Z2486⟩,⟨⟨(R u71 Z732 71),Z3427,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1431,Z4167,Z1431,Z1431⟩,(R Z2169 u122 122),(R Z2642 u123 123)⟩,⟨⟨(R u91 Z926 91),Z3661,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u1 Z1656 1),(R Z2302 u61 61),Z2771⟩⟩⟩,⟨⟨⟨⟨Z141,Z2813,Z141,Z141⟩,⟨Z973,Z3721,Z973,Z973⟩,(R u100 Z1720 100),Z2328⟩,⟨⟨(R Z473 u66 66),Z3095,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1116 7),Z3883,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1904 u69 69) u117 117),Z2414⟩,⟨⟨(R Z630 u69 69),Z3307,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1301,Z4113,Z1301,Z1301⟩,Z2064,Z2547⟩,⟨⟨(R u1 Z809 1),Z3501,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1478,(R Z2222 u123 123),Z2678⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2850,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z994,Z3762,Z994,Z994⟩,(R (R Z1770 u3 3) u36 36),Z2346⟩,⟨⟨(R u91 Z516 91),Z3158,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u71 Z1153 71),Z4030,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1941 70),Z2434⟩,⟨⟨(R u70 Z668 70),Z3333,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u91 Z1360 91),Z4131,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u121 Z2106 121),Z2580⟩,⟨⟨Z856,Z3560,Z856,Z856⟩,Z1516,(R u100 Z2251 100),Z2695⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2889,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1032,Z3823,Z1032,Z1032⟩,(R u100 Z1830 100),Z2371⟩,⟨⟨Z559,(R Z3206 u122 122),Z559,Z559⟩,⟨(R (R Z1214 u72 72) u96 96),(R (R Z4050 u32 32) u96 96),(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,(R u7 Z1976 7),Z2468⟩,⟨⟨(R u7 Z703 7),Z3385,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u91 Z1405 91),Z4150,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2147,(R Z2618 u59 59)⟩,⟨⟨(R Z892 u66 66),Z3611,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1575,(R u100 Z2267 100),(R u53 Z2757 53)⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u57 Z2927 57),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1076 6),Z3861,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1849 100),Z2389⟩,⟨⟨Z596,Z3251,Z596,Z596⟩,⟨(R u121 Z1260 121),Z4083,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2013,(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨Z752,Z3441,Z752,Z752⟩,Z1440,Z2175,Z2647⟩,⟨⟨(R u91 Z933 91),Z3670,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1673 65),Z2306,Z2793⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u53 Z2818 53),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z978,Z3732,Z978,Z978⟩,Z1725,Z2332⟩,⟨⟨Z487,(R (R Z3099 u122 122) u123 123),Z487,Z487⟩,⟨(R u7 Z1124 7),Z4015,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1914 6),Z2419⟩,⟨⟨(R u6 Z635 6),(R Z3315 u96 96),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1309,Z4117,Z1309,Z1309⟩,(R u57 Z2074 57),Z2557⟩,⟨⟨(R u65 Z826 65),Z3510,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1486,Z2227,Z2682⟩⟩,⟨⟨⟨Z368,(R Z2856 u117 117),Z368,Z368⟩,⟨Z999,Z3778,Z999,Z999⟩,(R u100 Z1777 100),Z2357⟩,⟨⟨Z528,(R (R (R Z3181 u58 58) u61 61) u64 64),Z528,Z528⟩,⟨Z1163,(R (R Z4035 u32 32) u96 96),Z1163,Z1163⟩,(R u70 Z1949 70),Z2440⟩,⟨⟨(R u70 Z676 70),Z3341,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4136,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,Z2117,(R Z2589 u122 122)⟩,⟨⟨(R Z866 u2 2),Z3568,(R Z866 u2 2),(R Z866 u2 2)⟩,(R Z1528 u96 96),Z2255,(R u53 Z2712 53)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2896,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R (R Z1054 u69 69) u117 117),Z3829,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u100 Z1834 100),Z2377⟩,⟨⟨Z565,Z3211,Z565,Z565⟩,⟨(R u57 Z1225 57),Z4055,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1988 71),Z2473⟩,⟨⟨(R u71 Z717 71),Z3403,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1415,Z4155,Z1415,Z1415⟩,Z2154,Z2626⟩,⟨⟨(R Z897 u66 66),Z3633,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1584 u96 96),Z2276,(R u53 Z2761 53)⟩⟩,⟨⟨⟨Z451,(R u121 Z2940 121),Z451,Z451⟩,⟨(R u70 Z1089 70),Z3866,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u53 Z1858 53),Z2394⟩,⟨⟨Z607,(R Z3260 u123 123),Z607,Z607⟩,⟨Z1271,Z4088,Z1271,Z1271⟩,(R (R Z2034 u8 8) u36 36),(R u57 Z2502 57)⟩,⟨⟨Z772,Z3463,Z772,Z772⟩,(R Z1453 u61 61),(R Z2193 u59 59),Z2652⟩,⟨⟨(R u91 Z942 91),Z3690,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u65 Z1681 65),Z2312,(R Z2800 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z956,Z3710,Z956,Z956⟩,Z1693,Z2318⟩,⟨⟨Z460,(R (R (R u121 Z2945 121) u122 122) u123 123),Z460,Z460⟩,⟨(R u70 Z1099 70),Z3876,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1880,Z2401⟩,⟨⟨Z616,Z3293,Z616,Z616⟩,⟨Z1286,(R (R Z4094 u32 32) u96 96),Z1286,Z1286⟩,(R u100 Z2043 100),(R u121 Z2522 121)⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3483,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1460,Z2203,Z2662⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2824,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,Z3746,Z984,Z984⟩,Z1736,Z2337⟩,⟨⟨(R u91 Z503 91),(R u121 Z3132 121),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1139 71),Z4022,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1923 6),Z2425⟩,⟨⟨(R u6 Z648 6),Z3320,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1320 u122 122),Z4123,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u57 Z2083 57),(R Z2567 u58 58)⟩,⟨⟨(R u65 Z835 65),Z3524,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1499,Z2236,(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z2881 u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1004,Z3787,Z1004,Z1004⟩,Z1786,Z2362⟩,⟨⟨Z552,Z3192,Z552,Z552⟩,⟨(R (R Z1187 u8 8) u32 32),Z4041,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,(R u7 Z1962 7),(R Z2460 u64 64)⟩,⟨⟨(R u7 Z688 7),Z3373,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1390,Z4141,Z1390,Z1390⟩,Z2128,Z2595⟩,⟨⟨Z876,Z3591,Z876,Z876⟩,Z1534,(R u100 Z2260 100),(R (R u53 Z2724 53) u61 61)⟩⟩,⟨⟨⟨Z425,Z2906,Z425,Z425⟩,⟨(R u6 Z1063 6),Z3839,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1839 100),Z2382⟩,⟨⟨Z576,(R (R Z3235 u61 61) u64 64),Z576,Z576⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4061,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u71 Z1999 71),Z2483⟩,⟨⟨(R u71 Z727 71),Z3417,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1428,Z4164,Z1428,Z1428⟩,(R Z2166 u122 122),Z2636⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3645,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u1 Z1650 1),(R Z2299 u61 61),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u53 Z2810 53),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,Z3716,Z967,Z967⟩,(R (R Z1715 u2 2) u36 36),Z2325⟩,⟨⟨(R Z469 u66 66),(R (R (R Z3075 u58 58) u59 59) u64 64),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨Z1105,Z3880,Z1105,Z1105⟩,(R (R Z1901 u69 69) u117 117),Z2411⟩,⟨⟨Z625,Z3301,Z625,Z625⟩,⟨(R Z1294 u58 58),(R (R Z4099 u32 32) u96 96),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2051,(R Z2537 u117 117)⟩,⟨⟨(R u1 Z802 1),Z3495,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1475,(R Z2219 u123 123),Z2675⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2840,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z990,Z3758,Z990,Z990⟩,Z1763,Z2342⟩,⟨⟨(R u91 Z510 91),(R u121 Z3144 121),(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u71 Z1148 71),Z4026,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1935 70),Z2431⟩,⟨⟨(R u70 Z661 70),Z3327,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1353 91),Z4128,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u121 Z2100 121),Z2574⟩,⟨⟨Z847,Z3550,Z847,Z847⟩,Z1512,(R Z2245 u36 36),Z2691⟩⟩,⟨⟨⟨Z391,(R Z2885 u64 64),Z391,Z391⟩,⟨(R u53 Z1022 53),Z3803,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u100 Z1827 100),Z2367⟩,⟨⟨Z556,Z3200,Z556,Z556⟩,⟨Z1202,Z4046,Z1202,Z1202⟩,(R u7 Z1971 7),Z2464⟩,⟨⟨(R u7 Z697 7),Z3380,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1400 u27 27) u32 32),Z4146,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,(R Z2141 u58 58),(R Z2615 u59 59)⟩,⟨⟨Z884,Z3602,Z884,Z884⟩,(R u91 Z1571 91),(R u100 Z2264 100),(R u53 Z2754 53)⟩⟩,⟨⟨⟨Z434,Z2910,Z434,Z434⟩,⟨(R u6 Z1071 6),Z3858,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1846 100),Z2386⟩,⟨⟨Z580,Z3245,Z580,Z580⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4080,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u71 Z2004 71),Z2487⟩,⟨⟨Z735,Z3430,Z735,Z735⟩,Z1433,Z2170,(R Z2644 u123 123)⟩,⟨⟨Z928,Z3663,Z928,Z928⟩,(R u1 Z1658 1),Z2303,Z2790⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z2814,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z975,Z3722,Z975,Z975⟩,(R u100 Z1721 100),Z2329⟩,⟨⟨Z474,Z3096,Z474,Z474⟩,⟨(R u7 Z1118 7),Z3884,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1905,Z2415⟩,⟨⟨(R Z631 u69 69),(R Z3312 u96 96),(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1303,Z4114,Z1303,Z1303⟩,(R u57 Z2067 57),Z2548⟩,⟨⟨Z814,Z3505,Z814,Z814⟩,Z1479,Z2223,(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z2853 u117 117),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z995,Z3763,Z995,Z995⟩,(R u100 Z1773 100),Z2348⟩,⟨⟨(R u91 Z519 91),Z3178,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u71 Z1155 71),Z4031,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1944 70),Z2435⟩,⟨⟨(R u70 Z670 70),Z3335,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u91 Z1365 91),Z4132,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u121 Z2107 121),Z2583⟩,⟨⟨Z858,Z3563,Z858,Z858⟩,Z1517,Z2252,(R u53 Z2703 53)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z2890,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1035,Z3826,Z1035,Z1035⟩,(R u100 Z1831 100),Z2372⟩,⟨⟨Z561,(R Z3207 u122 122),Z561,Z561⟩,⟨(R (R Z1215 u72 72) u96 96),Z4052,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,(R u7 Z1977 7),Z2469⟩,⟨⟨(R u7 Z706 7),Z3386,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u91 Z1409 91),Z4151,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2148,(R Z2619 u59 59)⟩,⟨⟨(R Z894 u66 66),Z3613,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1576,Z2268,(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u57 Z2928 57),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1077 6),Z3862,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1850 100),Z2390⟩,⟨⟨Z599,Z3257,Z599,Z599⟩,⟨(R u121 Z1261 121),Z4084,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2019,(R u57 Z2496 57)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3443,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1445,Z2181,Z2648⟩,⟨⟨(R u91 Z935 91),Z3675,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1675 65),Z2307,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R u53 Z2819 53),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,Z3733,Z979,Z979⟩,Z1727,Z2333⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R (R Z3100 u122 122) u123 123),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u7 Z1126 7),Z4016,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1915 6),Z2420⟩,⟨⟨(R u6 Z638 6),(R Z3316 u96 96),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1312,Z4119,Z1312,Z1312⟩,(R u57 Z2076 57),(R Z2562 u58 58)⟩,⟨⟨(R u65 Z828 65),Z3512,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1487,Z2229,(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z2858 u117 117),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1000,Z3780,Z1000,Z1000⟩,(R u100 Z1778 100),Z2358⟩,⟨⟨Z538,(R (R Z3182 u61 61) u64 64),Z538,Z538⟩,⟨Z1164,Z4037,Z1164,Z1164⟩,(R u70 Z1950 70),Z2446⟩,⟨⟨(R u70 Z677 70),Z3351,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4137,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,Z2121,(R Z2591 u122 122)⟩,⟨⟨(R Z868 u2 2),Z3569,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1529 u96 96),Z2256,(R u53 Z2713 53)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z2899,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R (R Z1055 u69 69) u117 117),Z3830,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u100 Z1835 100),Z2378⟩,⟨⟨Z567,Z3231,Z567,Z567⟩,⟨(R u57 Z1226 57),Z4056,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1991 71),Z2475⟩,⟨⟨(R u71 Z720 71),Z3408,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1416,Z4156,Z1416,Z1416⟩,Z2156,Z2627⟩,⟨⟨Z898,Z3635,Z898,Z898⟩,Z1640,Z2278,(R u53 Z2762 53)⟩⟩,⟨⟨⟨Z453,(R u121 Z2941 121),Z453,Z453⟩,⟨(R u70 Z1091 70),Z3868,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u53 Z1860 53),Z2395⟩,⟨⟨Z609,(R Z3262 u123 123),Z609,Z609⟩,⟨Z1272,Z4089,Z1272,Z1272⟩,(R u100 Z2038 100),(R u57 Z2503 57)⟩,⟨⟨Z778,Z3469,Z778,Z778⟩,(R Z1454 u61 61),(R Z2194 u59 59),Z2654⟩,⟨⟨(R Z947 u67 67),Z3691,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u65 Z1682 65),Z2313,(R Z2801 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u53 Z2807 53),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z962,Z3712,Z962,Z962⟩,Z1698,Z2320⟩,⟨⟨Z463,Z3052,Z463,Z463⟩,⟨(R u70 Z1100 70),Z3877,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1883,Z2404⟩,⟨⟨Z618,Z3295,Z618,Z618⟩,⟨(R Z1291 u58 58),(R (R Z4095 u32 32) u96 96),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2045,(R u121 Z2523 121)⟩,⟨⟨Z792,Z3488,Z792,Z792⟩,Z1462,Z2209,Z2665⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2837,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z3754,Z986,Z986⟩,(R Z1744 u66 66),Z2339⟩,⟨⟨Z504,(R u121 Z3137 121),Z504,Z504⟩,⟨(R u71 Z1142 71),Z4023,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1924 6),Z2427⟩,⟨⟨(R u6 Z650 6),Z3321,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1321 u122 122),Z4124,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u121 Z2093 121),Z2568⟩,⟨⟨(R u65 Z837 65),Z3534,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1500,Z2239,Z2688⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2882,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u53 Z1013 53),Z3789,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1789,Z2363⟩,⟨⟨Z553,Z3193,Z553,Z553⟩,⟨Z1190,Z4042,Z1190,Z1190⟩,(R u7 Z1965 7),(R Z2461 u64 64)⟩,⟨⟨(R u7 Z691 7),Z3375,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1391,Z4143,Z1391,Z1391⟩,Z2135,Z2597⟩,⟨⟨Z878,Z3593,Z878,Z878⟩,Z1549,Z2261,(R (R u53 Z2725 53) u61 61)⟩⟩,⟨⟨⟨Z427,Z2907,Z427,Z427⟩,⟨(R u6 Z1065 6),Z3840,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1840 100),Z2383⟩,⟨⟨Z577,(R (R Z3236 u59 59) u64 64),Z577,Z577⟩,⟨(R u121 Z1249 121),Z4062,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z2000 71),Z2484⟩,⟨⟨(R u71 Z729 71),Z3422,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1429,Z4165,Z1429,Z1429⟩,(R Z2167 u122 122),Z2639⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3649,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u1 Z1653 1),(R Z2300 u61 61),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2811,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,Z3718,Z969,Z969⟩,(R (R Z1716 u2 2) u36 36),Z2326⟩,⟨⟨(R Z471 u66 66),(R (R Z3076 u58 58) u59 59),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨Z1110,Z3881,Z1110,Z1110⟩,(R (R Z1902 u69 69) u117 117),Z2412⟩,⟨⟨(R Z627 u69 69),Z3302,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1295 u58 58),(R (R Z4100 u32 32) u96 96),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u100 Z2054 100),Z2541⟩,⟨⟨(R u1 Z804 1),Z3498,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1476,(R Z2220 u123 123),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2841,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z991,Z3759,Z991,Z991⟩,(R (R Z1768 u3 3) u36 36),Z2343⟩,⟨⟨(R u91 Z512 91),(R u121 Z3150 121),(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u71 Z1150 71),Z4028,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1938 70),Z2432⟩,⟨⟨(R u70 Z664 70),Z3328,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1354 91),Z4129,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u121 Z2102 121),Z2577⟩,⟨⟨Z849,Z3551,Z849,Z849⟩,Z1513,(R Z2248 u36 36),(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2887,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1025 u5 5),Z3805,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1828 100),Z2368⟩,⟨⟨Z557,Z3204,Z557,Z557⟩,⟨(R (R Z1210 u72 72) u96 96),Z4047,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u7 Z1973 7),Z2466⟩,⟨⟨(R u7 Z700 7),Z3382,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u91 Z1403 91),Z4147,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R Z2142 u58 58),(R Z2616 u59 59)⟩,⟨⟨Z886,Z3606,Z886,Z886⟩,(R u91 Z1572 91),Z2265,(R u53 Z2755 53)⟩⟩,⟨⟨⟨Z437,Z2911,Z437,Z437⟩,⟨(R u6 Z1073 6),Z3859,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1847 100),Z2387⟩,⟨⟨Z587,Z3246,Z587,Z587⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4081,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z2005,Z2488⟩,⟨⟨Z739,Z3434,Z739,Z739⟩,Z1434,Z2171,(R Z2645 u123 123)⟩,⟨⟨(R u91 Z929 91),Z3665,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u1 Z1659 1),Z2304,Z2791⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z2815,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z976,Z3725,Z976,Z976⟩,(R u100 Z1722 100),Z2330⟩,⟨⟨Z478,Z3097,Z478,Z478⟩,⟨(R u7 Z1120 7),Z3885,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1909 6),Z2416⟩,⟨⟨(R Z632 u69 69),(R Z3313 u96 96),(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1306,Z4115,Z1306,Z1306⟩,(R u57 Z2070 57),Z2551⟩,⟨⟨(R u65 Z821 65),Z3506,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1480,Z2224,Z2680⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z2854 u117 117),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z996,Z3775,Z996,Z996⟩,(R u100 Z1774 100),Z2351⟩,⟨⟨(R Z522 u67 67),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1156 71),Z4032,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1946 70),Z2436⟩,⟨⟨(R u70 Z673 70),Z3337,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R u91 Z1370 91) u123 123),Z4133,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u121 Z2109 121),Z2586⟩,⟨⟨Z860,Z3564,Z860,Z860⟩,Z1525,Z2253,(R u53 Z2706 53)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2891,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1041,Z3827,Z1041,Z1041⟩,(R u100 Z1832 100),Z2374⟩,⟨⟨Z563,(R Z3209 u122 122),Z563,Z563⟩,⟨Z1216,Z4053,Z1216,Z1216⟩,(R u7 Z1978 7),Z2471⟩,⟨⟨Z709,Z3388,Z709,Z709⟩,⟨(R u91 Z1410 91),Z4152,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2150,(R Z2620 u59 59)⟩,⟨⟨(R Z895 u66 66),Z3620,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u91 Z1578 91),(R u100 Z2269 100),(R u53 Z2759 53)⟩⟩,⟨⟨⟨Z448,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z448,Z448⟩,⟨Z1079,Z3863,Z1079,Z1079⟩,(R u100 Z1851 100),Z2392⟩,⟨⟨(R Z601 u5 5),(R Z3258 u123 123),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1269,Z4086,Z1269,Z1269⟩,Z2025,(R u57 Z2497 57)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3445,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,(R Z1450 u61 61),(R Z2191 u59 59),Z2649⟩,⟨⟨Z937,Z3686,Z937,Z937⟩,(R u65 Z1676 65),Z2309,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R u53 Z2820 53),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z980,Z3735,Z980,Z980⟩,(R u100 Z1730 100),Z2334⟩,⟨⟨(R Z496 u3 3),(R (R Z3101 u122 122) u123 123),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1127 7),Z4018,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1918 6),Z2421⟩,⟨⟨(R u6 Z642 6),Z3317,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1317 u122 122),Z4120,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u57 Z2078 57),(R Z2563 u58 58)⟩,⟨⟨(R u65 Z830 65),Z3517,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,Z2230,Z2684⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2859,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1001,Z3782,Z1001,Z1001⟩,(R u100 Z1780 100),Z2359⟩,⟨⟨Z540,(R (R Z3183 u58 58) u61 61),Z540,Z540⟩,⟨Z1170,Z4038,Z1170,Z1170⟩,(R u70 Z1951 70),(R Z2456 u64 64)⟩,⟨⟨(R u70 Z679 70),Z3352,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4138,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,Z2122,(R Z2592 u122 122)⟩,⟨⟨Z872,Z3570,Z872,Z872⟩,(R Z1530 u96 96),(R u100 Z2257 100),(R u53 Z2719 53)⟩⟩,⟨⟨⟨Z417,Z2900,Z417,Z417⟩,⟨(R (R Z1056 u69 69) u117 117),Z3833,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u100 Z1836 100),Z2379⟩,⟨⟨Z569,(R (R (R Z3232 u59 59) u61 61) u64 64),Z569,Z569⟩,⟨(R u57 Z1234 57),Z4057,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1993 71),Z2480⟩,⟨⟨(R u71 Z721 71),Z3410,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1417,Z4157,Z1417,Z1417⟩,Z2161,Z2630⟩,⟨⟨Z902,Z3641,Z902,Z902⟩,(R u1 Z1644 1),Z2281,Z2764⟩⟩,⟨⟨⟨Z454,(R u121 Z2942 121),Z454,Z454⟩,⟨(R u70 Z1093 70),Z3873,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u53 Z1866 53),Z2396⟩,⟨⟨Z610,(R Z3263 u123 123),Z610,Z610⟩,⟨Z1274,(R (R Z4091 u32 32) u96 96),Z1274,Z1274⟩,Z2039,(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3470,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1456,(R Z2195 u59 59),Z2656⟩,⟨⟨Z951,Z3696,Z951,Z951⟩,(R u65 Z1684 65),Z2315,(R Z2802 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u53 Z2808 53),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z963,Z3713,Z963,Z963⟩,Z1701,Z2323⟩,⟨⟨Z466,(R (R (R Z3073 u58 58) u59 59) u64 64),Z466,Z466⟩,⟨(R u70 Z1102 70),Z3878,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1889,Z2409⟩,⟨⟨Z619,Z3296,Z619,Z619⟩,⟨(R Z1292 u58 58),(R (R Z4096 u32 32) u96 96),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u100 Z2048 100),(R u121 Z2528 121)⟩,⟨⟨(R u1 Z795 1),Z3489,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1466,Z2214,(R Z2668 u36 36)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2838,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,Z3756,Z988,Z988⟩,Z1746,Z2340⟩,⟨⟨(R u91 Z506 91),(R u121 Z3138 121),(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u71 Z1144 71),Z4024,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1925 6),Z2429⟩,⟨⟨(R u6 Z651 6),Z3323,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1350 91),Z4125,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u121 Z2096 121),Z2570⟩,⟨⟨Z840,Z3545,Z840,Z840⟩,(R Z1502 u32 32),Z2242,(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u1 Z383 1),(R Z2883 u64 64),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1015,Z3799,Z1015,Z1015⟩,(R Z1798 u67 67),Z2365⟩,⟨⟨Z554,Z3198,Z554,Z554⟩,⟨Z1193,Z4044,Z1193,Z1193⟩,(R u7 Z1967 7),Z2462⟩,⟨⟨(R u7 Z694 7),Z3376,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1395,Z4144,Z1395,Z1395⟩,(R Z2138 u58 58),Z2600⟩,⟨⟨Z880,Z3595,Z880,Z880⟩,Z1550,Z2262,(R (R u53 Z2726 53) u61 61)⟩⟩,⟨⟨⟨Z431,Z2908,Z431,Z431⟩,⟨(R u6 Z1067 6),Z3841,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1841 100),Z2384⟩,⟨⟨Z578,(R (R Z3237 u59 59) u61 61),Z578,Z578⟩,⟨(R u121 Z1251 121),(R (R Z4077 u32 32) u96 96),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z2002 71),Z2485⟩,⟨⟨(R u71 Z730 71),Z3425,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1430,Z4166,Z1430,Z1430⟩,(R Z2168 u122 122),(R Z2641 u123 123)⟩,⟨⟨Z925,Z3651,Z925,Z925⟩,(R u1 Z1655 1),(R Z2301 u61 61),Z2770⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2812,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z972,Z3719,Z972,Z972⟩,(R (R Z1717 u2 2) u36 36),Z2327⟩,⟨⟨(R Z472 u66 66),(R (R Z3078 u58 58) u64 64),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1113 7),Z3882,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1903 u69 69) u117 117),Z2413⟩,⟨⟨(R Z628 u69 69),Z3304,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1298,(R (R Z4101 u32 32) u96 96),Z1298,Z1298⟩,(R Z2061 u72 72),Z2545⟩,⟨⟨(R u1 Z806 1),Z3500,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1477,(R Z2221 u123 123),Z2677⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2849,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z992,Z3760,Z992,Z992⟩,(R (R Z1769 u3 3) u36 36),Z2345⟩,⟨⟨Z513,(R Z3155 u117 117),Z513,Z513⟩,⟨(R u71 Z1152 71),Z4029,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1940 70),Z2433⟩,⟨⟨(R u70 Z667 70),Z3331,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1356 91),Z4130,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u121 Z2104 121),Z2579⟩,⟨⟨Z854,Z3559,Z854,Z854⟩,Z1514,Z2250,(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2888,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1031,Z3806,Z1031,Z1031⟩,(R u100 Z1829 100),Z2369⟩,⟨⟨Z558,(R Z3205 u122 122),Z558,Z558⟩,⟨(R (R Z1213 u72 72) u96 96),Z4049,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R u7 Z1974 7),Z2467⟩,⟨⟨(R u7 Z701 7),Z3384,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u91 Z1404 91),Z4149,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R Z2143 u58 58),Z2617⟩,⟨⟨Z889,Z3610,Z889,Z889⟩,(R u91 Z1573 91),(R u100 Z2266 100),(R u53 Z2756 53)⟩⟩,⟨⟨⟨Z440,(R u57 Z2926 57),Z440,Z440⟩,⟨(R u6 Z1074 6),Z3860,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1848 100),Z2388⟩,⟨⟨Z590,Z3247,Z590,Z590⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4082,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z2011,(R u57 Z2490 57)⟩,⟨⟨Z746,Z3437,Z746,Z746⟩,Z1439,Z2172,(R Z2646 u123 123)⟩,⟨⟨Z931,Z3668,Z931,Z931⟩,(R u65 Z1670 65),Z2305,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),(R u53 Z2817 53),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z977,Z3727,Z977,Z977⟩,Z1724,Z2331⟩,⟨⟨Z481,Z3098,Z481,Z481⟩,⟨(R u7 Z1122 7),Z3886,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1912 6),Z2418⟩,⟨⟨Z633,(R Z3314 u96 96),Z633,Z633⟩,⟨Z1307,Z4116,Z1307,Z1307⟩,(R u57 Z2072 57),Z2553⟩,⟨⟨(R u65 Z824 65),Z3508,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1481,Z2226,(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z2855 u117 117),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z998,Z3776,Z998,Z998⟩,(R u100 Z1775 100),Z2356⟩,⟨⟨Z527,(R (R (R Z3180 u58 58) u61 61) u64 64),Z527,Z527⟩,⟨Z1158,Z4034,Z1158,Z1158⟩,(R u70 Z1947 70),Z2437⟩,⟨⟨(R u70 Z674 70),Z3339,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4134,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,Z2112,(R Z2588 u122 122)⟩,⟨⟨Z863,Z3566,Z863,Z863⟩,Z1526,(R u100 Z2254 100),(R u53 Z2707 53)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z2893,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3828,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u100 Z1833 100),Z2376⟩,⟨⟨Z564,(R Z3210 u122 122),Z564,Z564⟩,⟨(R u57 Z1223 57),Z4054,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1979,Z2472⟩,⟨⟨(R u71 Z714 71),Z3390,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u91 Z1411 91),Z4154,(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2152,Z2624⟩,⟨⟨(R Z896 u66 66),Z3632,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u91 Z1579 91),Z2272,(R u53 Z2760 53)⟩⟩,⟨⟨⟨Z450,(R u121 Z2939 121),Z450,Z450⟩,⟨(R u70 Z1086 70),Z3864,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1852,Z2393⟩,⟨⟨(R Z602 u5 5),(R Z3259 u123 123),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1270,Z4087,Z1270,Z1270⟩,(R (R Z2033 u8 8) u36 36),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z766,Z3446,Z766,Z766⟩,(R Z1451 u61 61),Z2192,Z2651⟩,⟨⟨(R u91 Z939 91),Z3689,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u65 Z1679 65),Z2311,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R u53 Z2821 53),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,Z3737,Z981,Z981⟩,(R u100 Z1731 100),Z2335⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R (R Z3102 u122 122) u123 123),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u7 Z1129 7),(R (R Z4019 u32 32) u96 96),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1920 6),Z2422⟩,⟨⟨(R u6 Z644 6),Z3318,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1318 u122 122),Z4121,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u57 Z2080 57),(R Z2565 u58 58)⟩,⟨⟨(R u65 Z832 65),Z3519,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1490,Z2233,(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2862,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1002,Z3784,Z1002,Z1002⟩,Z1783,Z2360⟩,⟨⟨Z550,(R (R Z3184 u58 58) u64 64),Z550,Z550⟩,⟨Z1176,Z4039,Z1176,Z1176⟩,Z1952,(R Z2458 u64 64)⟩,⟨⟨Z682,Z3353,Z682,Z682⟩,⟨Z1375,Z4139,Z1375,Z1375⟩,Z2124,(R Z2593 u122 122)⟩,⟨⟨Z873,Z3582,Z873,Z873⟩,(R Z1531 u96 96),(R u100 Z2258 100),(R (R u53 Z2721 53) u61 61)⟩⟩,⟨⟨⟨Z421,Z2902,Z421,Z421⟩,⟨Z1057,Z3835,Z1057,Z1057⟩,(R u100 Z1837 100),Z2380⟩,⟨⟨Z574,(R (R (R Z3233 u59 59) u61 61) u64 64),Z574,Z574⟩,⟨(R u57 Z1235 57),Z4059,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1994 71),Z2481⟩,⟨⟨(R u71 Z723 71),Z3413,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1421,Z4162,Z1421,Z1421⟩,(R Z2164 u122 122),Z2632⟩,⟨⟨Z905,Z3642,Z905,Z905⟩,(R u1 Z1647 1),Z2283,Z2765⟩⟩,⟨⟨⟨Z457,(R u121 Z2943 121),Z457,Z457⟩,⟨(R u70 Z1095 70),Z3874,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u53 Z1869 53),Z2398⟩,⟨⟨Z612,Z3291,Z612,Z612⟩,⟨Z1275,(R (R Z4092 u32 32) u96 96),Z1275,Z1275⟩,Z2040,(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3471,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1457,Z2198,Z2658⟩,⟨⟨Z952,Z3707,Z952,Z952⟩,(R u65 Z1685 65),Z2316,(R Z2803 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472481 ok2472481)
