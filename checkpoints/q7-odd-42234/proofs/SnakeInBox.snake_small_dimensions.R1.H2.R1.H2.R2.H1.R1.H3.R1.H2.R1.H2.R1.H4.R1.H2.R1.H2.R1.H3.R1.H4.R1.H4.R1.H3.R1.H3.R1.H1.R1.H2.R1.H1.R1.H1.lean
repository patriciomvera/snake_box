import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2471313 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 140203907735787) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 100065759117336) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117047) (lf 119311307448473)) (node (node (lf 3025491222364862709779) (lf 7852564565) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 12684992677) (lf 123157785346106) (lf 12684992677) (lf 12684992677)) (lf 97926681115943859833552900) (lf 123710025195735)) (node (node (lf 88520954912905) (lf 141304358772929) (lf 88520954912905) (lf 88520954912905)) (node (lf 101716973625493) (lf 138553766936676) (lf 101716973625493) (lf 101716973625493)) (lf 12175328519692063703115) (lf 3984965149814424109092)) (node (node (lf 12819095703) (lf 3318163) (lf 12819095703) (lf 12819095703)) (lf 4501275802401721630746) (lf 8855378520966094717072) (lf 9150666052579047833768))) (node (node (node (lf 1220741) (lf 8855513644349823500462) (lf 1220741) (lf 1220741)) (node (lf 3837174991453258285064) (lf 100066832859176) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1581121) (lf 122060556427466)) (node (node (lf 117108257235091) (lf 17249018041) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 16644571200) (lf 12819226795) (lf 12819226795)) (lf 1630279) (lf 9371954918371161194654)) (node (node (lf 50031738724379) (lf 9482761497348356702400) (lf 50031738724379) (lf 50031738724379)) (node (lf 279253416822489110) (lf 17047715964) (lf 279253416822489110) (lf 279253416822489110)) (lf 6241755205) (lf 495453140528414758)) (node (node (lf 106113677893785) (lf 13422862408) (lf 106113677893785) (lf 106113677893785)) (lf 33539064504349) (lf 4280059004650550607892) (lf 1941613))) (node (node (node (lf 110512261243017) (lf 132507192074417) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 105565196386356) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171377) (lf 68725987057693)) (node (node (lf 47830836387863) (lf 563017031416119388) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783081) (lf 125358553464916) (lf 106114751783081) (lf 106114751783081)) (lf 8486466157489772093574) (lf 123710025179297)) (node (node (lf 837756402579759250) (lf 3293453) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772715033) (lf 6375989319) (lf 62129454243881)) (node (node (lf 55528088969251) (lf 12080701492) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 423386749323591750) (lf 110016382146554406048989228))) (node (node (node (lf 1433759) (lf 9445818464106941382832) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 116560447045686) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644342851) (lf 139103322218653)) (node (node (lf 7896026205551422750854) (lf 17249067231) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 123159932829786) (lf 3959873587) (lf 3959873587)) (lf 119310502125705) (lf 9445746397715736690848)) (node (node (lf 14832607389) (lf 3195179) (lf 14832607389) (lf 14832607389)) (lf 136902151184565) (lf 53331750395977) (lf 136904835915945)) (node (node (lf 125906229469349) (lf 2080775) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808193998979228) (lf 53332287332377) (lf 139104127590605)))) (node (node (node (node (lf 1204359) (lf 132507192058063) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 116558433779736) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309471) (lf 136904298930329)) (node (node (lf 84672462880915) (lf 2040039) (lf 84672462880915) (lf 84672462880915)) (node (lf 1433647) (lf 131953878499386) (lf 1433647) (lf 1433647)) (lf 117111747289283) (lf 123710025162959)) (node (node (lf 119307280490633) (lf 141304224686305) (lf 119307280490633) (lf 119307280490633)) (node (lf 101167217803412) (lf 16644882534) (lf 101167217803412) (lf 101167217803412)) (lf 120410282221763) (lf 130307766132901)) (node (node (lf 1318945) (lf 3285391) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 5839167571) (lf 4501501009324950700106))) (node (node (node (lf 188423) (lf 62129856946257) (lf 188423) (lf 188423)) (node (lf 101716168335525) (lf 117659019165736) (lf 101716168335525) (lf 101716168335525)) (lf 292768064398032928) (lf 120960977551514)) (node (node (lf 99516339658901) (lf 141303956185305) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 119860189937736) (lf 16040583343) (lf 16040583343)) (lf 56630687899719) (lf 53332690051161)) (node (node (lf 10404368998033204142098) (lf 3219847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416639143) (lf 14832738507) (lf 16040927463)) (node (node (lf 7084274890716363292816) (lf 15301910628) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738221977645) (lf 121510599237781) (lf 62129722712109))) (node (node (node (lf 630829) (lf 132507057856721) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 119858847760436) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 123709890977997)) (node (node (lf 84022336846697872777953286) (lf 4612235521360850026556) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030833321) (lf 16644735060) (lf 132503030833321) (lf 132503030833321)) (lf 57729259987013) (lf 123709890961617)) (node (node (lf 1286173) (lf 3244303) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 14966989007) (lf 57731139051561)) (node (node (lf 55528357437477) (lf 13422362631) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138605) (lf 14967054551) (lf 132507057873101))) (node (node (node (lf 139273) (lf 958547) (lf 139273) (lf 139273)) (node (lf 1053944579064422562) (lf 125356540198966) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624713411) (lf 8265136760400524181660)) (node (node (lf 3246879176145877778452) (lf 141304358756543) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 33538930286629) (lf 138553095848026) (lf 33538930286629) (lf 33538930286629)) (lf 128107668906181) (lf 6778806339)) (node (node (lf 6375612447) (lf 3309873) (lf 6375612447) (lf 6375612447)) (lf 106115288604825) (lf 101553901283135817486237712) (lf 132506789388457)) (node (node (lf 8412526037914533249156) (lf 12214255633) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356244511) (lf 119311441764553) (lf 8855504637150434525356)))) (node (node (node (node (lf 1597587) (lf 131407411994831) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 125354526933016) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833775) (lf 9150593986187843240088)) (node (node (lf 46732801122323) (lf 2089175) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 109964048269376) (lf 4228243495) (lf 4228243495)) (lf 125907840344261) (lf 140202833862815)) (node (node (lf 6789122479188201341064) (lf 141303956250817) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339772796951) (lf 16644915306) (lf 31339772796951) (lf 31339772796951)) (lf 129206509461699) (lf 129757943210148)) (node (node (lf 53330676293661) (lf 1187973) (lf 53330676293661) (lf 53330676293661)) (lf 103366643761306) (lf 6107619411) (lf 131407546245291))) (node (node (node (lf 1237127) (lf 508967238012370992) (lf 1237127) (lf 1237127)) (node (lf 128104447402121) (lf 126455112319016) (lf 128104447402121) (lf 128104447402121)) (lf 106115691421857) (lf 68725987057755)) (node (node (lf 6641530511650192507012) (lf 1153058409375531192) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446959) (lf 128656283091016) (lf 62126769446959) (lf 62126769446959)) (lf 113812943986883) (lf 436900847076180000)) (node (node (lf 120407194837147) (lf 3178761) (lf 120407194837147) (lf 120407194837147)) (lf 12282290327) (lf 15906513101) (lf 131407143297191)) (node (node (lf 8265006124671490523280) (lf 2031621) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 68723839311901) (lf 990910679573102740) (lf 68726792478765))) (node (node (node (lf 1679517) (lf 141303419314385) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 128654940913716) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545776) (lf 139103053766869)) (node (node (lf 118207768879251) (lf 141304224522429) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855234388183685070992) (lf 123159664394326) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 3837319128084159971336) (lf 141302345441489)) (node (node (lf 10537361557) (lf 3277077) (lf 10537361557) (lf 10537361557)) (lf 136901614297269) (lf 16040714443) (lf 132506789404901)) (node (node (lf 95119098552483) (lf 15033491552) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472861) (lf 1777753) (lf 130307900350637))) (node (node (node (lf 1187977) (lf 1007667) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 16644489270) (lf 7315365933) (lf 7315365933)) (lf 46734143692867) (lf 9298167940976408625308)) (node (node (lf 88520954929301) (lf 140203773386943) (lf 88520954929301) (lf 88520954929301)) (node (lf 2213861519564692815892) (lf 131956428636256) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 8560262142083443769540) (lf 6913024035)) (node (node (lf 3468267126628559306774) (lf 3195205) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 7084382990303170461848) (lf 123709085573321) (lf 136905372803273)) (node (node (lf 30239321546787) (lf 14630469649) (lf 30239321546787) (lf 30239321546787)) (lf 34638576148511) (lf 123709622509721) (lf 1957999)))) (node (node (node (node (lf 172037) (lf 140203773452495) (lf 172037) (lf 172037)) (node (lf 8486322024707362447494) (lf 16644243480) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588751548574) (lf 122610379350219)) (node (node (lf 83417800140907063963435012) (lf 1761463) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (lf 8412634141899923931268) (lf 140202699612367)) (node (node (lf 7969822190145161576584) (lf 9482770506747171700928) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 279253966913945638) (lf 138554572243056) (lf 279253966913945638) (lf 279253966913945638)) (lf 1053955576194228418) (lf 1892455)) (node (node (lf 123705863954589) (lf 12214902838) (lf 123705863954589) (lf 123705863954589)) (lf 35738222026797) (lf 51133264076869) (lf 130857723322538))) (node (node (node (lf 40134926082057) (lf 132507192107217) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289417) (lf 138549740404776) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744825) (lf 53332555767885)) (node (node (lf 7822230220957885309060) (lf 8255266907) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 91882494582086001678942224) (lf 17047289928) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127007486189767) (lf 141302345490653)) (node (node (lf 102815008776339) (lf 3178765) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813353) (lf 8707854109071898132676) (lf 62129454243941)) (node (node (lf 11476983971) (lf 2080901) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 990910679573102740) (lf 68727060930637))) (node (node (node (lf 9961593105864873607174) (lf 9445818464107210014928) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 17047126068) (lf 102816082649251) (lf 102816082649251)) (lf 9445602263833815416992) (lf 123709890928845)) (node (node (lf 118208171532435) (lf 140754468700348) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691421747) (lf 131955757547606) (lf 3691421747) (lf 3691421747)) (lf 110514274869385) (lf 9445746397716005191888)) (node (node (lf 12684894365) (lf 3277083) (lf 12684894365) (lf 12684894365)) (lf 136901614297257) (lf 8781650092566125297862) (lf 136905372803303)) (node (node (lf 125905692565667) (lf 16107233392) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697964) (lf 53332287348809) (lf 132507057823949))) (node (node (node (lf 1204243) (lf 549502932790951986) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 109963645616186) (lf 15906218155) (lf 15906218155)) (lf 55531042054213) (lf 53332690034719)) (node (node (lf 119307817394327) (lf 141304359002337) (lf 119307817394327) (lf 119307817394327)) (node (lf 4279914870218672078868) (lf 126459138850916) (lf 4279914870218672078868) (lf 4279914870218672078868)) (lf 8560262142083443769480) (lf 59930430971941)) (node (node (lf 14966595743) (lf 3342663) (lf 14966595743) (lf 14966595743)) (lf 9150449853405433495704) (lf 132505178579145) (lf 9150666052579048063176)) (node (node (lf 56628540153895) (lf 2080785) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405471) (lf 123709622493385) (lf 62129856897071))))) (node (node (node (node (node (lf 1204357) (lf 132507192090831) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 102264782405656) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117039) (lf 136903762026649)) (node (node (lf 10134659219) (lf 7852564533) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 125356808634426) (lf 15906218149) (lf 15906218149)) (lf 112713432342723) (lf 123710025195727)) (node (node (lf 101715631349909) (lf 141304224751857) (lf 101715631349909) (lf 101715631349909)) (node (lf 103915996881045) (lf 17047519332) (lf 103915996881045) (lf 103915996881045)) (lf 113813212455107) (lf 4280113054993776934948)) (node (node (lf 14966579351) (lf 3211625) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 8855446076609906966672) (lf 9150666052578913616040))) (node (node (node (lf 1351813) (lf 9372026984762097385646) (lf 1351813) (lf 1351813)) (node (lf 3837174995301750325256) (lf 102265856147496) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738356260897) (lf 999920078253801626)) (node (node (lf 99516339626131) (lf 16712016089) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 17047224384) (lf 16040452267) (lf 16040452267)) (lf 47833655337027) (lf 9371954918370892693662)) (node (node (lf 32437673615379) (lf 3162371) (lf 32437673615379) (lf 32437673615379)) (lf 105015777091751) (lf 7315497029) (lf 468430992672604198)) (node (node (lf 123705863938201) (lf 14228168788) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860085) (lf 4280040988602572242964) (lf 62129722712165))) (node (node (node (lf 6198790635083801870468) (lf 141303419363537) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 109963242962996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557171361) (lf 68725718556749)) (node (node (lf 47832447000599) (lf 563017031416119356) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849705) (lf 126458065109076) (lf 132503030849705) (lf 132503030849705)) (lf 8486466157489704943750) (lf 141302345490641)) (node (node (lf 981871590655615122) (lf 3326221) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542185) (lf 7449862223) (lf 57731273269289)) (node (node (lf 29140078338083) (lf 12214919222) (lf 29140078338083) (lf 29140078338083)) (lf 139100906021045) (lf 423386749323591702) (lf 110016824868412175078228012))) (node (node (node (lf 1695903) (lf 9445818463007429755056) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 117659958689846) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644359235) (lf 139103053717709)) (node (node (lf 1253401) (lf 17249067199) (lf 1253401) (lf 1253401)) (node (lf 3691405347) (lf 126458467762266) (lf 3691405347) (lf 3691405347)) (lf 119311039013061) (lf 9445746396616225063072)) (node (node (lf 8117414157133615939732) (lf 3309867) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101716973658265) (lf 62128917192781) (lf 128108608430249)) (node (node (lf 125906229502117) (lf 2080903) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 48933972287513) (lf 139104127590573)))) (node (node (node (node (lf 1335431) (lf 132507192058031) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 117657945423896) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866551) (lf 136903761928345)) (node (node (lf 1220629) (lf 2040023) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 16644522042) (lf 3288719399) (lf 3288719399)) (lf 125907840311491) (lf 140202833862871)) (node (node (lf 119309428007061) (lf 141304224686273) (lf 119309428007061) (lf 119309428007061)) (node (lf 103366241058964) (lf 138553901154406) (lf 103366241058964) (lf 103366241058964)) (lf 129206375243971) (lf 128108474179749)) (node (node (lf 35736342749209) (lf 3252619) (lf 35736342749209) (lf 35736342749209)) (lf 104466222637226) (lf 6107603027) (lf 4501501009324950700074))) (node (node (node (lf 319495) (lf 62129856946225) (lf 319495) (lf 319495)) (node (lf 128104447402149) (lf 119858042454056) (lf 128104447402149) (lf 128104447402149)) (lf 292766964886405152) (lf 122060489179290)) (node (node (lf 117108525703317) (lf 141303956185273) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 123158724870216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687883331) (lf 53332689952801)) (node (node (lf 10404369013426501156891) (lf 3227907) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015642742935) (lf 15906480331) (lf 15638257831)) (node (node (lf 8264866511433774596240) (lf 15436128358) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738221977629) (lf 119311307415701) (lf 68726792478821))) (node (node (node (lf 9887797121271134814212) (lf 132507057856689) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 123157382692916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728417) (lf 139103322218715)) (node (node (lf 84023517438318590189256710) (lf 563013732344234044) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607917) (lf 138552693194836) (lf 132504104607917) (lf 132504104607917)) (lf 40136939708425) (lf 141302345474265)) (node (node (lf 4093878293) (lf 3293455) (lf 4093878293) (lf 4093878293)) (lf 106115288719541) (lf 16040730831) (lf 62129453998121)) (node (node (lf 55528894308389) (lf 13422878792) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138589) (lf 14564384919) (lf 132507057873069))) (node (node (node (lf 270353) (lf 958515) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 9298167940976811344028)) (node (node (lf 3246879172297385738248) (lf 17114718431) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 33538930286613) (lf 17047437402) (lf 33538930286613) (lf 33538930286613)) (lf 119310502109321) (lf 6778806307)) (node (node (lf 4228112411) (lf 3309887) (lf 4228112411) (lf 4228112411)) (lf 136902151184553) (lf 101553901350691461298487312) (lf 136904835899593)) (node (node (lf 8412526040113556504708) (lf 12215001142) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356211759) (lf 136903762043093) (lf 9298240007368015970476)))) (node (node (node (node (lf 1597603) (lf 131407411994799) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 126454038577176) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833759) (lf 9150562459341049888920)) (node (node (lf 29139004497941) (lf 2089143) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 116561118134336) (lf 7449468967) (lf 7449468967)) (lf 125908377215173) (lf 122610245099727)) (node (node (lf 7969714099905612644488) (lf 141303956119745) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638441930791) (lf 138554169589866) (lf 34638441930791) (lf 34638441930791)) (lf 129207314800843) (lf 127558718357668)) (node (node (lf 53330676293657) (lf 10201636888) (lf 53330676293657) (lf 53330676293657)) (lf 104466155389082) (lf 5839151171) (lf 130307900137643))) (node (node (node (lf 1368199) (lf 508966138500743216) (lf 1368199) (lf 1368199)) (node (lf 101716705222821) (lf 128654135607336) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744829) (lf 53332555816989)) (node (node (lf 7822122132367603810436) (lf 8389615723) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446957) (lf 131954818023496) (lf 62126769446957) (lf 62126769446957)) (lf 118210990497987) (lf 436900846807679008)) (node (node (lf 102814874558611) (lf 3211529) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552431766) (lf 14832738501) (lf 15503777959)) (node (node (lf 1335331) (lf 2031749) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 120960776315028) (lf 68727060930661))) (node (node (node (lf 1679533) (lf 141303419314353) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 131953475846196) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545760) (lf 121510733455517)) (node (node (lf 100615985504407) (lf 139104127525053) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855301943827497320592) (lf 125358687682646) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 3837319128084159954952) (lf 123709622460577)) (node (node (lf 12684861595) (lf 3162391) (lf 12684861595) (lf 12684861595)) (lf 106115288719529) (lf 14966972615) (lf 136904835916005)) (node (node (lf 99517145063587) (lf 15301927012) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 53332287348821) (lf 139104127639757))) (node (node (node (lf 1319057) (lf 811091) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 138550679928886) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 1826911)) (node (node (lf 101715094462613) (lf 1153061708313116862) (lf 101715094462613) (lf 101715094462613)) (node (lf 4279914871868140961828) (lf 16644833376) (lf 4279914871868140961828) (lf 4279914871868140961828)) (lf 7969930299079227113608) (lf 7181459523)) (node (node (lf 10805829787) (lf 3227973) (lf 10805829787) (lf 10805829787)) (lf 9150449853405433594024) (lf 132505178595529) (lf 136905372803241)) (node (node (lf 56627600613411) (lf 15033573472) (lf 56627600613411) (lf 56627600613411)) (lf 11732412989545260630046) (lf 136903762043081) (lf 62129856929895)))) (node (node (node (node (lf 303109) (lf 140203773452463) (lf 303109) (lf 303109)) (node (lf 8486322024707295297670) (lf 138548666662936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751483038) (lf 122610379350171)) (node (node (lf 83418980732527781374738436) (lf 1144050660230742198) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 126456722931776) (lf 12819243183) (lf 12819243183)) (lf 8412670170696942895236) (lf 140202699612319)) (node (node (lf 7969822190145161560200) (lf 9482770506747171569856) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 279253966913945622) (lf 17047617648) (lf 279253966913945622) (lf 279253966913945622)) (lf 5167996997) (lf 57731273252903)) (node (node (lf 106113677910169) (lf 12483338298) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026781) (lf 51132995510293) (lf 1071986469458493610))) (node (node (node (lf 79790579942186610048679940) (lf 132507192107185) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160329) (lf 17047027752) (lf 128105521160329) (lf 128105521160329)) (lf 106115691323553) (lf 68725987057749)) (node (node (lf 1237015) (lf 8255266875) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 117661971955796) (lf 97318524526761) (lf 97318524526761)) (lf 7896134315035445444742) (lf 123710025212065)) (node (node (lf 120407194820755) (lf 3195149) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813337) (lf 1695823) (lf 57731273498697)) (node (node (lf 93469629776035) (lf 1187975) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187741) (lf 1761367) (lf 68727060930605))) (node (node (node (lf 1302663) (lf 9445818464107210014896) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 102266795671606) (lf 129204361715875) (lf 129204361715875)) (lf 1597507) (lf 139103322218709)) (node (node (lf 6715326495144419672198) (lf 139104060407996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959857203) (lf 16644751446) (lf 3959857203) (lf 3959857203)) (lf 119311039013063) (lf 8302034753247350751392)) (node (node (lf 14832378013) (lf 3277089) (lf 14832378013) (lf 14832378013)) (lf 136901614297241) (lf 1712209) (lf 132506789404873)) (node (node (lf 125906229436579) (lf 2031623) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697948) (lf 53332287348761) (lf 132507057823917))) (node (node (node (lf 1543675923) (lf 8389566565) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 116560715481146) (lf 11879686309) (lf 11879686309)) (lf 55531042086981) (lf 53332690001999)) (node (node (lf 101715094462601) (lf 141304359002305) (lf 101715094462601) (lf 101715094462601)) (node (lf 4279914871868140847124) (lf 128658162139236) (lf 4279914871868140847124) (lf 4279914871868140847124)) (lf 8560262142083443753096) (lf 57731139018789)) (node (node (lf 10671579287) (lf 3162443) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 132506252353741) (lf 9150666052579048063144)) (node (node (lf 56628540137507) (lf 2080913) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117051) (lf 136904298930389) (lf 61030076833871))))) (node (node (node (node (node (lf 1335429) (lf 132507192090799) (lf 1335429) (lf 1335429)) (node (lf 127004935774371) (lf 105563317338136) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117023) (lf 136904298930377)) (node (node (lf 10403094675) (lf 7852433461) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 126456320278586) (lf 15906349229) (lf 15906349229)) (lf 117111478853827) (lf 140202833862875)) (node (node (lf 119307817394325) (lf 141304224751841) (lf 119307817394325) (lf 119307817394325)) (node (lf 103366442524836) (lf 128658296356966) (lf 103366442524836) (lf 103366442524836)) (lf 120410416455883) (lf 4280131071041755185188)) (node (node (lf 14966841503) (lf 3309933) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 8855446076609906933904) (lf 1925227))) (node (node (node (lf 1613957) (lf 9372022478413690945710) (lf 1613957) (lf 1613957)) (node (lf 3837174995301750308872) (lf 109962437656616) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292768064666533936) (lf 122060556427418)) (node (node (lf 117108525670547) (lf 16712016057) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 116561655005256) (lf 12819226791) (lf 12819226791)) (lf 56629748359235) (lf 9371950412022486253726)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (lf 105015777091735) (lf 14027432139) (lf 495453140528185382)) (node (node (lf 123708011454621) (lf 14362386518) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860077) (lf 4280059004650550493204) (lf 68727060930667))) (node (node (node (lf 7379382255801213173892) (lf 132507191877809) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123400) (lf 116560312827956) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728441) (lf 68725718556701)) (node (node (lf 47832446984211) (lf 563017031415988284) (lf 47832446984211) (lf 47832446984211)) (node (lf 132504104607919) (lf 128657088397396) (lf 132504104607919) (lf 132504104607919)) (lf 1646665) (lf 123710025113761)) (node (node (lf 981886983952629915) (lf 3162383) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953542169) (lf 14027448523) (lf 62129454227529)) (node (node (lf 55528894275619) (lf 12483354682) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021037) (lf 396364601467912214) (lf 132507057873125))) (node (node (node (lf 1695919) (lf 1007733) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 119858981978166) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 3615931174303144902723) (lf 139103053717661)) (node (node (lf 18143619751945) (lf 141304358887647) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691405331) (lf 128657491050586) (lf 3691405331) (lf 3691405331)) (lf 128107132035269) (lf 6913040483)) (node (node (lf 1302559) (lf 3178801) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 62128917192777) (lf 136905372803301)) (node (node (lf 6641602578041397330052) (lf 10201735192) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356244535) (lf 53332287234073) (lf 9298240007368016167116)))) (node (node (node (node (lf 1597575) (lf 140203907735759) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 119856968712216) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866543) (lf 9150593986187843240136)) (node (node (lf 29138736029715) (lf 2039991) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 138550948364346) (lf 4228259887) (lf 4228259887)) (lf 125908377182403) (lf 123710025162911)) (node (node (lf 101715631349897) (lf 141304224555201) (lf 101715631349897) (lf 101715631349897)) (node (lf 846777897163456660) (lf 17047535718) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314784459) (lf 130307497435301)) (node (node (lf 53330676293663) (lf 3187075) (lf 53330676293663) (lf 53330676293663)) (lf 104466222637210) (lf 5704933443) (lf 4501492001575335968810))) (node (node (node (lf 581639) (lf 508967238281003088) (lf 581639) (lf 581639)) (node (lf 128104984289447) (lf 123156577386536) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421881) (lf 1810525)) (node (node (lf 117110136316053) (lf 141303956054201) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 125357748158536) (lf 1450033) (lf 1450033)) (lf 56630687948871) (lf 53332287299617)) (node (node (lf 87421711769747) (lf 3326211) (lf 87421711769747) (lf 87421711769747)) (lf 12819292327) (lf 14027432133) (lf 128108608413863)) (node (node (lf 8265006124671624773776) (lf 15704563818) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311925) (lf 121510330671253) (lf 59930565189677))) (node (node (node (lf 1417361) (lf 141303419347153) (lf 1417361) (lf 1417361)) (node (lf 96218878664867) (lf 125356405981236) (lf 96218878664867) (lf 96218878664867)) (lf 141300197630113) (lf 123709890977949)) (node (node (lf 87421443301523) (lf 141304224653533) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607913) (lf 17047388244) (lf 132504104607913) (lf 132504104607913)) (lf 3837319128084159971396) (lf 141302345474257)) (node (node (lf 6241624093) (lf 3326223) (lf 6241624093) (lf 6241624093)) (lf 101717107974313) (lf 13893198023) (lf 13282128667113555558440)) (node (node (lf 55528894341157) (lf 14228185172) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472885) (lf 14430036119) (lf 139104127639781))) (node (node (node (lf 401425) (lf 1007715) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 128655075131446) (lf 3288703013) (lf 3288703013)) (lf 111063963566275) (lf 9298167940976811278492)) (node (node (lf 3246879176145877778440) (lf 17114718399) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 31339638464533) (lf 125359358771296) (lf 31339638464533) (lf 31339638464533)) (lf 128106595131529) (lf 7181492323)) (node (node (lf 6375596055) (lf 3350935) (lf 6375596055) (lf 6375596055)) (lf 136902151184537) (lf 114912858317001) (lf 136904835899561)) (node (node (lf 8412526040113757855876) (lf 13422362641) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356211743) (lf 119311441764505) (lf 9298226494919463764140)))) (node (node (node (node (lf 873787397950718084) (lf 140203773485263) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 128653061865496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7084410014100092207262) (lf 9150593986187843141784)) (node (node (lf 46732801155093) (lf 1892567) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 117660629778496) (lf 7449600047) (lf 7449600047)) (lf 125908377247941) (lf 140202699612375)) (node (node (lf 7969822190145161576596) (lf 141303419248833) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638441930775) (lf 17047568490) (lf 34638441930775) (lf 34638441930775)) (lf 129207314768067) (lf 129757741613220)) (node (node (lf 87045020344130017658339344) (lf 11275378728) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1548349) (lf 5839151123) (lf 131407411765419))) (node (node (node (lf 1630343) (lf 132507192107241) (lf 1630343) (lf 1630343)) (node (lf 128104984289445) (lf 131952670539816) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389105) (lf 68725718605909)) (node (node (lf 7822230218758660702340) (lf 8389615707) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446953) (lf 16644636744) (lf 62126769446953) (lf 62126769446953)) (lf 127007083520195) (lf 436899747296051232)) (node (node (lf 120407060603027) (lf 3227913) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 15906480325) (lf 1071984270166769830)) (node (node (lf 11208532131) (lf 16912523388) (lf 11208532131) (lf 11208532131)) (lf 68723570810909) (lf 118761551593620) (lf 62129722662989))) (node (node (node (lf 918828892453732484) (lf 132506789224625) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 16644472884) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595480224) (lf 139103053766861)) (node (node (lf 118208171548823) (lf 140754468831452) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855301943827497287824) (lf 126458199326806) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119310502125765) (lf 141302345441441)) (node (node (lf 14832345243) (lf 3211543) (lf 14832345243) (lf 14832345243)) (lf 106115288719513) (lf 16040714439) (lf 128108608659657)) (node (node (lf 125905424130211) (lf 15436144742) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 48934106603593) (lf 139104127639725))) (node (node (node (lf 1450129) (lf 811059) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 17047142454) (lf 11611234469) (lf 11611234469)) (lf 46734412161093) (lf 53332690034775)) (node (node (lf 119307280507029) (lf 141304359002361) (lf 119307280507029) (lf 119307280507029)) (node (lf 4279914871868140961812) (lf 138553498501216) (lf 4279914871868140961812) (lf 4279914871868140961812)) (lf 8560226109437932765320) (lf 7181459491)) (node (node (lf 10805829783) (lf 3342661) (lf 10805829783) (lf 10805829783)) (lf 9150449853405433594008) (lf 132506252353743) (lf 132506789159081)) (node (node (lf 30239724216359) (lf 2031633) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405495) (lf 119311441666201) (lf 62129856929839)))) (node (node (node (node (lf 565253) (lf 9372026984762366017742) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 17046896664) (lf 1384489) (lf 1384489)) (lf 9371810785588483047582) (lf 121510733373595)) (node (node (lf 86321931657363) (lf 17249018089) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 128655746220096) (lf 16040468655) (lf 16040468655)) (lf 8412670172895966150788) (lf 9371954918371161194702)) (node (node (lf 1269787) (lf 9482770506746634698944) (lf 1269787) (lf 1269787)) (node (lf 252231819058266134) (lf 16913465468) (lf 252231819058266134) (lf 252231819058266134)) (lf 5436448837) (lf 56631493189671)) (node (node (lf 123705863954585) (lf 12885991488) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311931) (lf 4280059004650550607940) (lf 129758144315562))) (node (node (node (lf 79791760533807327459983364) (lf 141303419363561) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6789194545579406164104) (lf 100067638165556) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 53332555767837)) (node (node (lf 30238247673875) (lf 8255135803) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751783085) (lf 119860995244116) (lf 106114751783085) (lf 106114751783085)) (lf 8486430125394151096454) (lf 123710025179345)) (node (node (lf 120409073901723) (lf 3244301) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558569) (lf 5436465223) (lf 57731273498665)) (node (node (lf 1351717) (lf 10201653272) (lf 1351717) (lf 1351717)) (lf 139101174472891) (lf 47834326425623) (lf 68726792429645))) (node (node (node (lf 1433735) (lf 8892402629997261095088) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 105565330604086) (lf 129205167055019) (lf 129205167055019)) (lf 4765294659) (lf 123709890928797)) (node (node (lf 7896026202252887867526) (lf 1153060608667254972) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3557187619) (lf 138552827412566) (lf 3557187619) (lf 3557187619)) (lf 128107132035271) (lf 9445746397716005191840)) (node (node (lf 12684861589) (lf 3227941) (lf 12684861589) (lf 12684861589)) (lf 106115288703145) (lf 53331750412361) (lf 132506789404841)) (node (node (lf 99517413531813) (lf 2031751) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401632412) (lf 48934106505241) (lf 139104396091597))) (node (node (node (lf 1812111379) (lf 8389566549) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 117660227125306) (lf 12685025453) (lf 12685025453)) (lf 97926090784102505085681668) (lf 53332690001951)) (node (node (lf 119307280507017) (lf 141304358904033) (lf 119307280507017) (lf 119307280507017)) (node (lf 103916265447589) (lf 131956697071716) (lf 103916265447589) (lf 103916265447589)) (lf 1663051) (lf 4280131071041755430980)) (node (node (lf 12819095707) (lf 3211601) (lf 12819095707) (lf 12819095707)) (lf 4501284810151336230954) (lf 132506252353737) (lf 8855486620552901755048)) (node (node (lf 56628540203047) (lf 92369177608216) (lf 56628540203047) (lf 56628540203047)) (lf 106115691372719) (lf 123709622493337) (lf 61030076833839))))) (node (node (node (node (node (lf 1597573) (lf 140203907735783) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 109961363914776) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309487) (lf 123709622395033)) (node (node (lf 10403111059) (lf 2089209) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 128655343566906) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907571876035) (lf 123710025195679)) (node (node (lf 101715094446217) (lf 141304224751809) (lf 101715094446217) (lf 101715094446217)) (node (lf 103366442524820) (lf 131956831289446) (lf 103366442524820) (lf 103366442524820)) (lf 129206509478091) (lf 130307766132933)) (node (node (lf 8191210140627843104918) (lf 3342701) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 8855446076609772716176) (lf 59930565173291))) (node (node (node (lf 73735) (lf 1974385) (lf 73735) (lf 73735)) (node (lf 97318121824421) (lf 116559507521576) (lf 97318121824421) (lf 97318121824421)) (lf 292768064666533920) (lf 999920078253801626)) (node (node (lf 117110136283283) (lf 16711884985) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 117661166649416) (lf 16040452263) (lf 16040452263)) (lf 56630151028807) (lf 1843297)) (node (node (lf 50031738707987) (lf 3195139) (lf 50031738707987) (lf 50031738707987)) (lf 12819308727) (lf 13758980293) (lf 495452590436827174)) (node (node (lf 123708011454617) (lf 15033475168) (lf 123708011454617) (lf 123708011454617)) (lf 68723570860061) (lf 121510599237829) (lf 62129722712141))) (node (node (node (lf 7379454313395251101828) (lf 141303419347177) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034107016) (lf 117659824472116) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557105825) (lf 123709890978005)) (node (node (lf 47832447049751) (lf 563017030879117372) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751766697) (lf 131955623329876) (lf 106114751766697) (lf 106114751766697)) (lf 44535120453701) (lf 141302345490593)) (node (node (lf 981886983818403986) (lf 3211535) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339638497305) (lf 14027448519) (lf 62129454227497)) (node (node (lf 29140078370853) (lf 12886007872) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021021) (lf 423386749323493398) (lf 139104396091627))) (node (node (node (lf 927837191354318982) (lf 958563) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944578930204834) (lf 123157516910646) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13356277955) (lf 9298167940976811344076)) (node (node (lf 3246771085906328846344) (lf 141304358887615) (lf 3246771085906328846344) (lf 3246771085906328846344)) (node (lf 1482805) (lf 16644784218) (lf 1482805) (lf 1482805)) (lf 114912455598217) (lf 7181475939)) (node (node (lf 2214846487) (lf 3211569) (lf 2214846487) (lf 2214846487)) (lf 136901614280857) (lf 101553310987325458780586000) (lf 132506789388489)) (node (node (lf 8412490009117514285188) (lf 12080783412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244527) (lf 123709622509781) (lf 9298240007368016167084)))) (node (node (node (node (lf 1335443) (lf 140203907735727) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 123155503644696) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866527) (lf 8265118743802991411352)) (node (node (lf 46731190509587) (lf 2089191) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243499) (lf 17047175226) (lf 4228243499) (lf 4228243499)) (lf 117111747322053) (lf 140202833862863)) (node (node (lf 119309428072601) (lf 141303956250849) (lf 119309428072601) (lf 119309428072601)) (node (lf 1499191) (lf 131957099724906) (lf 1499191) (lf 1499191)) (lf 120410416439491) (lf 129757943210180)) (node (node (lf 35736342732825) (lf 3219847) (lf 35736342732825) (lf 35736342732825)) (lf 855787295844155546) (lf 5704933395) (lf 131407546245323))) (node (node (node (lf 1122439) (lf 508967238281003056) (lf 1122439) (lf 1122439)) (node (lf 128105521160359) (lf 125355600674856) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421873) (lf 53332555817045)) (node (node (lf 117110136348821) (lf 136904835801273) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622121) (lf 126457259802696) (lf 35737416622121) (lf 35737416622121)) (lf 98531217785703672605851654) (lf 436900847076180048)) (node (node (lf 102815008792731) (lf 3350935) (lf 102815008792731) (lf 102815008792731)) (lf 12819292311) (lf 14832771277) (lf 16040911015)) (node (node (lf 8265006124671624741008) (lf 16107217008) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723839311917) (lf 120960776315076) (lf 68726792478797))) (node (node (node (lf 1417373) (lf 132507057660081) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 126455917625396) (lf 102816082665643) (lf 102816082665643)) (lf 7121298999747529801888) (lf 121510733455565)) (node (node (lf 100615582834835) (lf 141304224653501) (lf 100615582834835) (lf 100615582834835)) (node (lf 7084346957107568115856) (lf 119861129461846) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 3837319124235667931144) (lf 123709890896033)) (node (node (lf 10805813403) (lf 3227925) (lf 10805813403) (lf 10805813403)) (lf 101717107974297) (lf 14966972619) (lf 13282160193960214593576)) (node (node (lf 88255274378863047984037892) (lf 14362402902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472877) (lf 999917878962077846) (lf 130307900350669))) (node (node (node (lf 663569) (lf 1007699) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 131953610063926) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 9298154428528259072156)) (node (node (lf 3246879176145877762056) (lf 17114587327) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 33538661720085) (lf 126458870415456) (lf 33538661720085) (lf 33538661720085)) (lf 128107668971721) (lf 6913024067)) (node (node (lf 6375858207) (lf 3178821) (lf 6375858207) (lf 6375858207)) (lf 136901614182553) (lf 132505178595533) (lf 128108474212521)) (node (node (lf 1368103) (lf 14362001425) (lf 1368103) (lf 1368103)) (lf 34638576148527) (lf 136904298930391) (lf 9298240007367613317292)))) (node (node (node (node (lf 73733) (lf 140203773485231) (lf 73733) (lf 73733)) (node (lf 8486322021408760414342) (lf 131951596797976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371810785588751548590) (lf 1794139)) (node (node (lf 46732801187861) (lf 1892535) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 123158187999296) (lf 11879702699) (lf 11879702699)) (lf 7822338331541218279556) (lf 122610245099679)) (node (node (lf 7969822186296669536392) (lf 9482770506747171700960) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 30239992635415) (lf 16644964464) (lf 30239992635415) (lf 30239992635415)) (lf 981897982156300482) (lf 1062977070777794724)) (node (node (lf 106113677910173) (lf 12080685108) (lf 106113677910173) (lf 106113677910173)) (lf 35738222026805) (lf 1744981) (lf 130857723322570))) (node (node (node (lf 1122313) (lf 141303419363565) (lf 1122313) (lf 1122313)) (node (lf 101716705222793) (lf 16644374568) (lf 101716705222793) (lf 101716705222793)) (lf 106115691389089) (lf 68725718605853)) (node (node (lf 7822230220957683957892) (lf 8389615675) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91880723694654925561987088) (lf 138551887888456) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 118211393167559) (lf 123710025212113)) (node (node (lf 120409073885339) (lf 3326217) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558581) (lf 15906611405) (lf 1908841)) (node (node (lf 11476967587) (lf 2080773) (lf 11476967587) (lf 11476967587)) (lf 106115557187765) (lf 120960574849172) (lf 62129722662957))) (node (node (node (lf 385055) (lf 141303419117745) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 138550545711156) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933327044768) (lf 139103053766813)) (node (node (lf 100615985488019) (lf 140754468831420) (lf 100615985488019) (lf 100615985488019)) (node (lf 8855301943827363070096) (lf 128657222615126) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128106595147973) (lf 141302345375905)) (node (node (lf 10805813397) (lf 3162395) (lf 10805813397) (lf 10805813397)) (lf 136902151184567) (lf 16040845519) (lf 128108608659625)) (node (node (lf 99517413499043) (lf 15704580202) (lf 99517413499043) (lf 99517413499043)) (lf 7084401006900703232156) (lf 48934106603545) (lf 139104396091621))) (node (node (node (lf 1712273) (lf 679987) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 105565599039546) (lf 12684992683) (lf 12684992683)) (lf 55530505183301) (lf 53332690034767)) (node (node (lf 101715631349911) (lf 141304359002353) (lf 101715631349911) (lf 101715631349911)) (node (lf 4279896855820162596884) (lf 17047486560) (lf 4279896855820162596884) (lf 4279896855820162596884)) (lf 8560262138234951729288) (lf 1876069)) (node (node (lf 12819112095) (lf 3162439) (lf 12819112095) (lf 12819112095)) (lf 9150418326558640242840) (lf 123709085556937) (lf 136904835670185)) (node (node (lf 56628003282983) (lf 2031761) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405487) (lf 136903762043033) (lf 62129856897103)))) (node (node (node (node (lf 1122437) (lf 9372026984762366017710) (lf 1122437) (lf 1122437)) (node (lf 3837174995301750325284) (lf 98967321215016) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9371806279240076607646) (lf 122610245001371)) (node (node (lf 99516071190675) (lf 17249018073) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 131954281152576) (lf 11745452199) (lf 11745452199)) (lf 8412670172896167501956) (lf 8265145767599913156766)) (node (node (lf 32437539397651) (lf 9482770504547611443392) (lf 32437539397651) (lf 32437539397651)) (node (lf 279253966913847318) (lf 2081016) (lf 279253966913847318) (lf 279253966913847318)) (lf 6241787981) (lf 495453140528414790)) (node (node (lf 123708011454623) (lf 13422362629) (lf 123708011454623) (lf 123708011454623)) (lf 33539064504365) (lf 3394597273064513765396) (lf 130857655943338))) (node (node (node (lf 79791760605864921497911300) (lf 132507192074449) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123428) (lf 102266661453876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744801) (lf 68725987057741)) (node (node (lf 47830433718291) (lf 2072701) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030849709) (lf 123159530176596) (lf 132503030849709) (lf 132503030849709)) (lf 8486466154191170060422) (lf 141302345490649)) (node (node (lf 120409073868947) (lf 3260685) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558553) (lf 7449731147) (lf 62129454243913)) (node (node (lf 29139809902627) (lf 11275395112) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 52232641372183) (lf 68726792429613))) (node (node (node (lf 1695879) (lf 9445818464107209818288) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 109963377180726) (lf 129205167022243) (lf 129205167022243)) (lf 5033730115) (lf 139103322218701)) (node (node (lf 7896026205551489900678) (lf 17249067247) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3557187603) (lf 17047404630) (lf 3557187603) (lf 3557187603)) (lf 128107668906183) (lf 9445746397716005126304)) (node (node (lf 14832345237) (lf 3211559) (lf 14832345237) (lf 14832345237)) (lf 106115288703129) (lf 62128917192783) (lf 136904835915977)) (node (node (lf 125905692598437) (lf 16912539772) (lf 125905692598437) (lf 125905692598437)) (lf 9298010295745849426076) (lf 53332287332425) (lf 139104396091565))) (node (node (node (lf 3422740499) (lf 8389566517) (lf 3422740499) (lf 3422740499)) (node (lf 15906250925) (lf 119859250413626) (lf 15906250925) (lf 15906250925)) (lf 97926681079912863791333380) (lf 52232909938767)) (node (node (lf 119309428007063) (lf 141304358904001) (lf 119309428007063) (lf 119309428007063)) (node (lf 103916265447573) (lf 16644866148) (lf 103916265447573) (lf 103916265447573)) (lf 58829979639883) (lf 4280131071041755430948)) (node (node (lf 14966579355) (lf 3342673) (lf 14966579355) (lf 14966579355)) (lf 4501284810151336230938) (lf 8265082710607389065360) (lf 9150634525732254580904)) (node (node (lf 88858040197222780681601030) (lf 98966247473176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691372703) (lf 136903762026697) (lf 132507192090855))))))
set_option maxRecDepth 524288 in
private def p2471313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34d616c8b6e9a6722cc6914d31856a20ca697c46f0df934b639c86fc9a3312a468c4d2b91023142694c87d1181349e3f987889a4b064c2134d238f562302690c6e50e7a332a68fc6e50f66314268ec369089d346e2c88cb6998717646614d198e7e1c7a68bc5d91a2b12a4689c5650999344644e88d69a1f07843ab87129a1b220464e4d0b85b60bd2684c6e70dfd341e3ab870e9a0b0c6c5bf83189293252402c4d038ea21c3a680c0c3194d33fe3eb8c8499fb16442e14cfb8b2219d42e14cf9802204fc6434cf7875a21fc4654c539166314a67ac8b3118933ce0de86fe99e316445b54cef916a2312676c7b3119533ae45a88c098bb22dc62e4ce991d61e5a5e2c8b71789339e1d188c899cb07e418e4ce38f662302670c8230f2d337e056811a99bb0eb443f88c499b71fcc66cc6ed0e3d335e1ca8cd585b20bca669c1f9043d3346053830a999f0dcc0568378999b220c0e58b9c9997072c3814cc98bc2331e0c986b0998b177c661c5650d5d330616c8878997f220465ec1cb05e532ee23c87009973072c3804cb78dca21e265ac10b01fe0222659c58918ad32c64fb888713f532be2ea8c90995b030c2eb85c2995707e4654c2b50445316e44285d318b5329e2c485c2994b175c6504ca381163242650c88518b5327e15a882e993b11e42ce4c9b872a0bca64cc5890b39325e37387a30dfd325631d88c0992721ec4604c918b121682647c2e1191b162443c4c8b8c962362644c62d0b41321e28c862a990b23dc46b4c8391ee235263bc87b18ed32062c4863b0b4131fe170831a98fb15944194c77916631da23bc4770df931ee2c9892298f30f9418d4c778f56230a63ac1f90e4531ce2c6858f169531c648188d498df22ec5984947831e024c0744927931e249a137c94700b109b6137826d085531b6061831c98d715944164c6985b20c6a633c18d07da10a2632c09305e9318e1cb842698c3162c317859c927324e40254c5f872a231262ec3a31189316e2c48c59812a1682492c3e30715248e492892298af12a42e04c55812a0bd2629c7a51181314623c86fc989f1b9c626c7ab0df925ee4c6897a87b711a4293849c87b30f6c02783d8977b242c6258bb10fba2ef2625c8d911ae19945f54bed8af62fb25d8c3d117613126298852d0e1d31166228c478cbe1f8446a4c45977e235446b86611761310e5c28516988314dc02a86610fd930fe2998496987b14cc24e4c3b95721d245814c3798661f843f18c36987330cc3ef87dd186f2d8402a8c3587a22362619c8d511ae0f3c5b04c31868e00e40774c2f95be17ac5664c2d985a2abc3a48a30985b1cec39e8a24985705d40c0845496c3195c5b04c298aa215144304c27901a15cc4304c2586d2069c08c4c238c0e1b82610c3cd060d2f8e0ad853717c5307e4318c1d853a216260dc28300a930661008242982f1e843874c1585020152608cc111361304e25487229823221c4db4c0f85020c22606c1e10ed21c42605c7df07a6235a604c4a90e3d301e2d6830a980b0d745ea4bb986ba2ee2601c3b7060925361ae82cd089d24be02c892f129930061d1837e97ff15943594ba590fe2e925fec8770b452fee1e188da97f304fc1c94bf7877a23625fac7d900a92fce1e688d8975b007400d8bac97e3124c3874bef8fba218a5f6c7d910c52fae3ee8be28e0b1b9439147018e02219c3824be988160e325f3c2a500cd2f9631886b097c71f7c02a4be189261c4a5efc65917bb123c2d74bdb85c20c624abc98d12ad16960c2841c8b3f167c43485a497b30ef41c64bd78a0611b25eac2cd08ad2f4e1e1838c97a30c0c38a4bc7803a00645e34bcf901a2f362ba885e979707843b787109793125402a4bc78b12168a5e2c39d11892f0e34985130c552f0624485ae977f1f8c02a4bbd8cc623525ddc3fb16792ee61668458976f14543154bb58c8e18925d9c36b059a09125d8c3cf00a92ebe249865b0b5d2eb6372870285f7221417b42f185e221ac17d4bab91f623525d4c7cd11ad150e25685c10a861c7a33fc5910cfe12b42e04ba791f60f3446b4ba585b60e8c1794ba385b20ce417b4ba18a6601525cfc88108f21c0a5cec6e50dfd2e6e1e48054973322e45cbc58b10f12e162948b84972b1c4c38885350fb601525c9c25f0f3d2e4637387ab0f112e3e3d58b3990fe2ce25c6c52b04f201525c5c52b0c512e260fc8720970f18845c2c52b11a92e0e127838e97031e8c37e4b7f818e03145bec1fb03fa2cd659a800096f70e243154b79811616825bbc08b05ed2dd61c68b73830a18925b8c13f0c492dbe061831a96db07e418c4b6b8186170a5b4c5370f2d2d9e46f88d696cb103c1c64b638e2a1c3c3b681e4969300040e68b4896c3195402a4b5f881a0e4a5aec3c716852d6e1e383c500a92d663cc879f050a14ac02a4b57854a06ea5aac8170f31251e4a3893b809624a6494893a96a71fcc3904b51924a0244491c92300012d3e28a879c969b024404b8b4b80022d260258923131a24e25a3c27907152d1657b888715e52d0e3ea87d300a92d062898b3f8d32188259ec3b707192cee3d98b39875a230a59bc4b10a1e11b259ac059124e263c4a34b33928e0162598c2e110f12cbe2348796965b12843914b2b815a16d2594c493164f07843894b2595fe2c2439c8b1696472b2456d85d315e5) (q (ReplayFast.packedGroup 6 0x79a4e3c2db068632f24e2c3e5067a10924e1c48d1383145423649bf8f2e09e43cf49bd84ea07924ddc2e107ca0cf45b649b58bb62daa4d7c8811ac926a64408be2934f174c5bf49a5921a31124d1c87d1a3d26862ea8cb2802b26bc00a499d934a272a4cdc9a3138d26664ce89c4932f26644e14995936a27024c9c9a7137d26464d989bc931f26e44dd498d935a263a4c5c9a1131926264cb898a9303264c4c4496d935626024b0c9a912d925764ca896092a7266c4ae407587ea2f62017c99112a5007e00f802e80cf008c6db4047852e01d2022c01f008d010e00f8042807f007c022401780d2005a01dc0690075009e034803e802f009c00b403b804e00ea01fc027007d003600680668017002c03340098012019a00ac9d90029272e4e78014938f273400a49c5938e00524e1c9c3002927064ef8014937f274400a49bd93ba00524ddc9e30029263e4eb8014931b272c00a498b938200524c4c9bd002926064ea801492db274c00a4961937e00524aec9c50029254e4dd801480bb017400a405b80b6005201ac035002900ce0198014805f00bc00a405f80be0052018c0310029012e4b6804a800325b4000493792da24da02cc98100b124b64c4892c9257262c495494f931625724a5c98b129d24d64c589349287263c4b0493f931a254a02cc94b00b1012e4a1804a927b24f4025492d927e012a000c92d000124ae49580009bab14dc02a4d658dce2e62649c7b319252f8e39d8d6496ff21f46404b7d80522dfa015c02b16f901ce0398be29a3f1cfc68f4c39921630e259dc87b16752e3e4598b8e9b8321fc6ea4dbf90fe37624a3c345128d36ae1b78dbe999b0dbc6d54c5d90fe31722b3c73d1999032e01480ca857301b415c419580d6065204dc01901350ade03682b6839f006c0e740c9805203220ffc02b03fd12be01684ae88ff007423f447d803a11f2240c01d090100f60378566802f005c01e403b802e00ea2b5c06f0ad515a60378568807f005c01f4099803202625c8c8b3172136de13a8db69b13241c6e04d6786c2300a03ac0751c2530fe1ae8d8880ef01dc6b34c3d804a30fa2c3c0251879161603b8584898700d426144bb806a12ea25fc035097d130601a84c0897b00d425e449b804a126a023c02f008d160e03b85868aff01dc2bf458180ee160a058c0770b01008601080b0816b008405a40b3804202ca05bc021016d0b4603a82d0859f01d416742d580ea0b5216bc07505ad06a603981a8835f01cc0d74043805e010a0d8c073036101160178044835701cc0d540db8062036a06fc03101bd037601880dc843300cc10c421580660852070c03101c1125e01284968173008405c42d380ea0b4a0f6c02303d906b603981ac842f00cc10b421b8066086a24ec025093912660128498893f009424f41eb804607aa0f3c02303cd07a601181e883cb008c0f24d9580e636526dcc0211b7135062938d4087b700941ed4e1583a607741314e1384e60b4a708c7cf0e21109e0c98345084d383e0b086711c1b014c1f04e039216380a705c0410231382628986209c0f144c3ce4e05877a322a701c3bd17c61162700c5130f2d37fe0d084589bfb155c2a488609bf7216c2a588629bf3144c40887969bef2dac5044df5808213e26f9c5130ab137c6020811a9bdf1e4c3144ded83be1c426f5c14f08a537a612782aa9bcf1f3c3cb85270e1d37960aa838c9bc705fc1c64be391ae2f8c46c4de18f921f2c02a4ddf84ae0e2a4a2c94500b1377613c82629bb714cc38a4cd9895233626ecc6411baf0ed44624295852a0a4c18c4dd581260ed417a4941809626044a04dd38b2217026e8c8b31b9f1e944614dcd8c622af26e5c6d310c5372642d853110c1371e23784cc9b8b05e422b4dad85b2030c6d649738f6620b24b3c1a508a9249e493800092530adc025892912cd0a364c5897285170a3414583189b8736cc5644971931e25c26e0c3bd11ad36fe3bb8dbd8c1622c26ddc7f1105d36e60428151016d36de0db81ea9b6b01040884db3910e2b326d8c4a109f136be0dc838a9b5b0cec18e4dab8082182c08c4da9916a369e31888c09b4b06f41794da3863a06f40f7823e9b430e544614d9f84ea0e2a6cec1fb0de21c826cdc50d0c41366612f838a9b2f222c55d4d9582e6053c0d54d93833e04f40c34d8d9b1a1c7a6c8c7b31185363e2c88abc9b1b21cc2e24d8b922a15f44304d8983c2300a6c3c4910e1d2fd61c9838b02a62d623f3c7db17e91f963f280530fcd25de4c689769b0b1d1c64f4d8380a2013c3f44d818ca223646bfc6250c420a140a98b8500a910664348d7c882f106403084169afb030c2ee85c49af70a8c1314d798cca198c02a4d778cbe198402a4d7580a2014c1eb4d738aca1fcc39f8d718f4a20b26b7c5d3193135b6184830502ba02ca6b5c6ed10f135a6543839d1539359e298857e9acb1b946284d638dda1c826b0c2e107ca0c626afc1d50e2135761708b6c97cf00cc5f34d5b917a21e26acc2c3101e21826abc5df0b1632726aac2db05b2296a6a9c88511062b026a8c5eb0b65353e4ee80669a9b1cec37e4d4b910e224456d4d498b2221e2582c6e50dce2c126a3c1530c5135160e586fe928b26344a24d4385b621e26a0c4690a3134fe010815d17d534f62548d3b8cea170269cc021004a16da69bc2db05e5) (ReplayFast.packedGroup 6 0x5fc3144dcd82a202140104dbf8f9a236a632c7cd0e290e8616d83a118c9015e02b8a589aa302940b14d258c023a8a4f3c39d1a4924d64f38009001a002c4c44057926a015c71e8c5c92c718ec6e6416b82b6046a02bca3b00ae0ce453a807d911a2c7a02bcea114762bdc30b893502d62b3458f83a305b60bd4045837b1aca36fc4fc89e1136e3174461862d0c7e35442d98adf0c06287404689590b260e7c4a089631a6e06fc16d837f06fa01f402b8eaa82d73a8457b8935159a28ec58f861707460dec6b28c5d1b7e230c31f816a82df05bc33d8b329d6f1b9439e870282d718b44fc89e1136e0b6c69b839f05ea06fc4a0808b12c635442d98adf0c06287404689590b263adc1c0816b00f93ade1478eab9d5621e275ac00b12b93ace00589909d631ecc5ce4eaf8aba1aca756c5b30c5a31724f4c88d13d13aae3c3824a9d5314342bf4ea789261c5a752c5b315913a8e24985ae92b334dc1cf81bf169504a624685ae80fb0b6c1cf82f5125a01f44ac81289d4324d474e8af68b1f163c04885a09d3b18ec62e4935926a2962741c65111aa23647418d7e9d37236446b87e316c1396e3b3885a926b24d4590458d9d0231642c6858f124d26ae0dc826092ef02ec2e149359cb625dc4d588bb162a28ec4fd89b9163e36045518343137227ec6c08aa3072e0b6c1bd8e9d1d3e3a6a110c93503e6005c1104e9f97521f343b588d50e220a045b04e9d937227ec6c08597197e2c0c5d487cd1aea23545b0827705022d3c24b8714935728ec58f8e9d068626ac5514427872e109a74eca3b163e26ac551839711162b7c2c4888d1a6e06f46a18e9b14ea3a7438887cd162a1bb473c4e9d8ea626ec5864e9b938e2c0a74cc58915bd3a5e55183e514e93a564468a74935728ec4fd89b9186e3a546198b030f422d0c0e589ab1a122c5274ac65718690e7e1cf81c71a6d26ae3a3873d1d2a30e444489aa9d2b22245834e9384aa1e62748c09705e9396e72d8b1e9d1f05e422a4e8d801a00240194e8b8fa21c52744c03909a53a1e3a887109d070f445d88b850a6a18a474185b69cb725dc590837b13f634e45664d7f91b235fc46a4d8192f2195432b8e5a9a8f2d0c46b4d398ca2236446a82851a7236046a387cd0fc201540a9815d0c5216dc742c54f1a81351e32888d911aa0a1469c8d811a8e057402a8b850c523a0e0428e1c9a8f0a143288d390b6616dc2ff8535093201542348d46952f2a5c4dd8a6692ef39f44bb4e818c7a18e449d4e7f8c5e162c62cc5e118b139f64458b1e9cf71c4c387828303c939be624857e98871f346218d7911a939ae53a89bb1545310e3f188d7050209dc38a87990f3a12342a88c4292ef25dc7358b21163e393c72c8af715be2b3452c85d30b120b6c7378e77162a35ac73cc889161939de3e688d511ae1c3c29981610cd139d62c485c09ce739cc55f85d5155539ce2e985d9154939ae4bb8b1f1642393c72c89b915ee27ec56f8aeb14b239cc2e885d91cd62ae2739c2db0b2227ec4dc8e6f11122c347388d6b162939c63e6871111aa235c1408d789cdf1d4c3b58b0d18ae2ae2736c7650e2139ae249876b18371c4c3878bd90fc2306a734c36d1161399e19c8b6c9ccb12342364e638f5224ea4bbcb0306f6398c4bb49f785b635224d9c9b313ee39745884e6395be2bac52c8a3b1cb20b6c2c8887916421b9c4dc89fb162a39744e38aa29cc301bc03586b29cbf1b9c43c4e5d92f219943318e5b96862ec446b4e51910e2a2a263c88715cd12be4478b08800311fc000897488c7118c29e85a10b3a0244263851d095d25de7288887151e39644bb8a589cb322f4575497792ee2b324bcc8d511b20f445a1497792f22c0a257c47f12de25dc49186f1095d25e64bc8aea9caf2234510497992f22b7c2e98af692f3393c56f897915ed39564468a6692f3162c31785c10d5e304429e858b1caa1bac37486e5005a16746488479012225e272ac58b1a85256e496895a92f312bc00089789ca718e423d859c9ca32c7c5648aff15ce2a2c52a88bd0b160b6c4478cb71611271e1cb89c69c9f2bdc56f867515d53936128879a9c972bcc3188ae69c9315242a984f89c8f097c5fa4e458ac6157c1374e4389c613a442e4e41815e0f2c1834e3f8186171a71ecaf71c7718c45754e3982f206aa71bc7e700aa125438a4e3585460a9c0dd4e3395fe31dc5884e3184be37843cc4e2f9bc21e5a716c0650a9e1e7c4df82609c5722dc4598a869c53154c2a7846c9c4f060c06f4e258a921612711c5530985388670d8e1f962a1eac5814e1d82fe050270dcb151c2e2c0a626cb05189938664c689611c2f1b9c37e4be397c62c3c3d58afc98eb2c0c51d8b0d14ea1b9463a4e138aae208c350c0610d451a7635080630d39376602f805b0d4536de41e88470f2d359645b8a8e9a3f21bc2e14cbd891e13ca622c18301c101c63a38afe808b01c402241f185c207c418e49fd988a288419f89fc988b0d2419e8a0097c71e943d98afa809b003c14f8261009a00225ecc5b502be16ba4e7ccb10c9e273a5bfc8b5116e29fa4f1c2d104fe277e139879893bb11a424489d4939b003c4e649d995e62b6c2ed8a1893af01440a045bd8b7a0c724eac797137e1fba4e9c715137b06dc4de49d183962e924e7c6190ca626fc02a49cd814e272e18483070502))) (q (ReplayFast.packedGroup 6 0xb644448b0d066a116a0b7c883110a3b045814093911a29d416c8889161a222c56f88a5066a2c840498b0302de1e843888223143a030c0df845b86d6339451d41bf837a21fc53a82d9066a06fa111c093160622940b787a10e2206f4590887f111a29d416c833506da06fe5a98aa282df024c5818b21111a29d416c8889161a222c56f88a5114e0cd44fd89f913c226e44db8be1163605bc1b7836d14762a8c0fc8741075a0ad418e83191e3226ec10f882f044610ac05d80c5018e0f8c1f58a8f037a06fc3f887f7006e06245fa87111c22391c599811304f2249c02a845b013a263a0b7c09316062c8443f842308de223453a8889161a222c56f88a7066a28740b78c9b15723b062498acc9d7304dc3144be181262c0c590842308de223453a82e711122c344458adf114a229c19a8eb9157212a40b7836f147607e43a187250e461fc43768b150f8a2f820b7c4a910fe0b6417389f913c226dc50e80c30bba326c566831d05220c6c2e283591c7e07ec2c88595124e19cc575816f15ee3bdc3238ec09d73223453a82d911122c344458adf066a3ae4551836d06d6287451d8f2f8186339275cc88b15be108c0498b0309262b342c48b2110fe223453a82d911122c344528335075a369438887c5162a22cc6b54d218f8a216264dc5890bae3ae2049cb2110fe108c237888d14ea0b644448b0d11162b7c453833518360dac1b78aa3143a0eb464d809305e9335e2be84f88df3119c261453f8afa1b8a049c1cd038a030c1d686e510fe0b644fc89e1136e022c04a8093011a2b342d98cd705220c6c3de86f907da24f449d892b1666164c255871f0a7e119266bc62d1195326e5908aa3075a21fc16c833505e5306e5868d211475108e4468a7505b2229419a842316423cdc43f836f06da28ec5518f2f16a70eb41794423911a29d44448b0d114a228445383351836108c51d81f91e5e326c3d08cd716a63cea79ec0c314392d4e5d487d7162a2c6c376874116a5326e51d8f2f14ea0b6464d4f35894212a479a4c9b9936235a211c88d14ea222c56f88a5114e0cd41b5836f08462a8a79dc56716053cce0aa83909e5f06f40e58f3a8847306c16c82e713f626e450e80c31e5e3cf4547831b07c63ccc56685d701d2108c17a4c1b93f626e444188851606306c5664f3d85b231e279dc71316053cde4538a1d1e5e3cdc5904f39871a0e4c13b83e09e6f21fc4468a7505b2229419a82f705ea06f41d6871315462c0c1b581cb14753cd627b8ab89e6716d42d78dcd1af23cc61c6827707253cbe04580950b6a2b32796c1730db53cae1c6839105423772794c1e10e213c3e78786fc9e4f1d1c70b4c979106325a0c7c3b1031e10aa01ec8c311820ec41d7851f00793c9643a82f29e4705e40d4451b8a3611f2790c1e10fa21f3c182830902ba01524f9c9f3001600244c94b49838a2d2278fc88507460bd2251c35f18050a4618d829106390d662c984a30b89082e105835904853c7604682df05e92f262d985b502c22f225cdce4117353c6e3b7804109ed3c6658a8b0d1e2f1bb45a94f158e121c2c29c4f13891e3b72788c00b001a00c2787c46f0b5d3c3624a8d029e1715ec3714f0992122352783c2cb08a93c16165885e9e07069c2294f019b222bfa77fc2b108493bf60d386dc9df70d1462a4ef989ae119c24c4ef78c8e16ca779c66111b13ba636e86e30a9202c264bc1cb192d2efe4bc86611de501b6037806d106126b63f08bbe8047008c57289ad186d00960ab86e280473ba43e68023004a1c5277ac65b0b653bce4bc8d47079e35da778c65b11b100a601680290b893bbe2b886e0807b00f4025897e9ddb11ec3da8cb89dd32ea41e889a497031b9c5c04ec986862a82763c7a111b53ae604a85a29d5b17e43238ea280af015c52c4e89874a0e9c49c863f0f7223021d3c641074e23121d2c3a51b831eec46143498692064c21441f38de207cc3904be19d721e624e8c46912b3149c24c439f9b9a16da02bc0571dd228ec58f839f0d530ce474a439f94760e7c4e88b02873f2bdc1cf8e9d15990e7e57b89590d52256451d8b1f0b2e27e44f089b715ee2f845518dc10c0630bc50e867d0cf60e7c31f8c5c873f0e7c59983e7084d37061d182db1d912f8658f83a305b60bd40458af712222c6c7568603143a317416d8ba5037a0e8c17a808b17c22ae43a5862d1d1216da4acc3a305b60bd40458eed14762c7c5d281bd07460b6c17a8be11572165c4fc89e1136e2bdc7638603185e28746e0808d18ba18fc76f89589ddb17447564be18ed62f82774c05716423ba458f4eeb89521332774ca3b120e2a8c4818b1b056a0e5c51d89c51d293b9635781690d69376e6ed8ee49dcf158c291882c9dcb1c54388883d0ece3b8e59784969dc3162c2ce4edf89463b2a76ec5e90b5d3a2623784931d122ae276dc1bd16ed3b662f685b29daf19442d94ed58a4e18a2769c7110e2a1dac24b4ed1868e3152767c4a70e493b3624985b49d97164c2e04ec985ea3b1e0458eac9d8b222c7274e4580de39121d0c797119a18821cfc34707420e7c49d4e898aca3a22761c5ff1d453b066e686249d433a843104ebf89261d9c75ec7c50e1d1aa63548c5c9d7726f43ce4eb9937a1c42755c63d012e32424adc5630d5d065658886e715fd059e35886af02ce06542b1895a9d43) (q (ReplayFast.packedGroup 6 0x3fe62ee8c569fef1e8c6284ff58bd616ba7f9c53702c201527f8cfed0cc235dc5f58fef878a235a7f6c8d911aa0f1c5f54feb96860f5446c4fe98b6e1c341854fe78afa17e436c447790f61ef423b419792223f9c229819700a93f9e48882cb08a127ae4f5800b001200344cb4fe592160b344314fe38c8e39c24c3c57d122a1b8a3e0c04b130e1f027f0c0a7015e050a760cec10c493f7e2e98fd893cb2794005800d001226027eec2d9110632da7edc2d9066e0c627ecc1910c7a1ac27ebc15d00413c964338f249f5f287c5278a3d148226ec51f4fa995aa357453e4ecb89d230f222ec2b304dd05be22e8eca8007000c0b7445b8006116a5a9c00316a52e6e0018b9a837f000c0df4f1180063c424d6c0031359386e0018e1a9a8f000c6a34e5d80063972790c0031e4130560018c149793000c5e44d7f800635fa74dc0031d3536060018d809867000c6194e8d80063a32741c0031d0538de0018e3692f3000c4bc4c438006310a718c0031c61391e0018e4680bb000c02e4dd980063762717c0031c5d273e00189ce80b7000c02d4031800600c202fc00300bd00ce0018032806b000c01a4073800601ca701c0031c0535e60018d788fcf000c3f34d77800635da5fac00317e937860018de09adb000c6b64c4b8006312a620c00318812fae0018bea977b000c5de4c37800630da4d2c00313492ec60018bb09873000c61c4b6180062d825c6c00317192e560018b9496c7000c5b14055800601525acc00316b12d0e0018b4296bb000c5ae458d812a064c7d78fa901de163449980269fab14d424c4d3d8b2234f27e9c73f1e953f4630080209f9f18040894fcd8a4e145a7e5c27d05a53f160a981409e13196c7844fbf84ea0982017c02f120e26426eac275061500be0018fbf079a01747e2802f06ba0b4413f88d6805f3f141e68bf3000600bc182830704f6057c6bc8dd501653f161e688d900060f347e2802f1f96351c7df88d7135a14dc3f4828306093f2e1e68fc91f8a11627e4c3cd02b623627e3c15708a93efe7df8fc586c226427e1c15b03553f060aa81429f7f242c1e68fbf059a0b2c46b87d703ce0c127dfc00312160f3403984589f7b2644001802f16860f543e687d5131e23d446c8fbb82be3ee6183830b06ca079a7dbc15f060d2efe0018bbe9f6b23e446a4b4988f611cc5a44fb383521b7a2a0c5c50a82170a5dfc90d177d2d2e0e481c116953ec62c485a303963ebc23982f705e221d416f814b0dfe24ac138893c9f5f071416e82f69f5b030c07442fb812a0bea7d5c773116120e64098f588e9320e436f42fb8e920bea7d4c3a9039a0bc27d3c0e50851271e44189c685f7072c17d8875173d3e962ba88589f47064c0744fa18c7635ba69dc5911a753e7e2aa88f29f3b18ec64c420b8ec2082a7cdc6211f33155c3cb4f978746230a7cac7d70e293e4e15a8741105d3e461a883089f1f22dc4614f8d869a0c227c5c8a706113e262c489fa9f0f04f43124f8587860c2a677c87d0c6a33ba7c1c58b0c6a16827c0c3a9038e0bca7bfc40d07153df62f685b49ef70b6419b8c789ef322e443c4f77929e073a7bac63b19b93dce154841c96bf09745af4e9185b20cdc1f680c706350eae44283ab1d21318e19b83e518c53abe0ba80e098ab0eb443f8c54937319ec7574003800626e26d6c1f91b593dc648887711161370643f88c287670ecc6e04f6f8ca216da73fc8851cfd3db632188c0885b0c24216830a9ed7317c1c64f69886e1b72003c0c70b85001634d86208007001c0028003110e264264bc747192d3c7e04a8f1e9ecf0fec1de838a9ecb22cc43c4f63876e0e2a28fc29d05a1053628e851f1931052e0a6814b19213d8647d88d69ebf19d46614f5d921a23627adc20707fa0cca7acc25d0f313d5e15a834885f7072c17d4f558dd21bac5a54f538dbe22a436d49c5856a27127a8c6e50df93d3e04a8f4d910a0bd27a5c4a919b53d262c48cac9e8f046c08b817503593d163e387969e87064c35a4f418e763cfe3728c089e6f21f478cc63b17893b8e23d8473169534062e98d009d83153c3144e9f867e2dba73bc17903593756183830511ae236405482831ba91efe3df83af119539c62f385b29a1307346844e1b8fa21f3c02a4e1183f21bbc18e80c5125533961b38c1b815a0c1a5f0c051009e1fb25d0c77109f527ee2548d7c884712ac2568b34837f0f4c1ea805482df235c46a83d307aa2e82049c889161a223453a888b15be229445089fb1372108c2378093037e28741b78a3b03f205bc566888518362c0c5f08ab90922339460a87d716361d0478c4c1591ae235438881611829339674f87cd175239dc46a8711050235da5f0c4c509521d0c39187250dda1fc458a8de70f9a3b8a0b7cb0d14ea28ec0fc846f13f626e40b78c1b160639c42498b1515722d6e376841882df07e4433816f1572106625482238e861c8a0dfc09308462224586888d14ea222c56f88a1066a06fc551822302de2ae425484188447030c23782d904462d6c64d8acc96b72c0c23789fb137231e45478b5311ae236462587a11af22c6c3ea87391c352d4e1e283c71af2015429a88d488b734e432888d911aa0f141e3853500a9088e061846f13f626e464d8acd0926125455c84a90bba17142c88aeb1a722d6c74d41bf91162b7c4468a750186) (ReplayFast.packedGroup 6 0xc245cd828102c20f72899c28505060c32898c0a9225f0d7c183512d8c762312895ccb116861e6275accb1078e0f141c2805516c214343134749906e1d226f1ccb1001a3ad206dc08301b515760c28de2894f129c2ae84d0a2531cf43728ccb9106332a893c011001e127402981eaa24b16cc2db85f90931448e65886590cba0152890c1bd043d447e34c8b20a23b176462b511b8c9e18a2263cb21116a2baa0a3ccb1221e051c3e688d316861f540aa815f098e0e44185825f037a3ee458f87c70f9a1e8488d888f1649446e43688650dfe2bfa263c4c72233394454741479962443c46b83d3037e0f0c294814710df1e743cb82a304c1051e6589119098e235c1e1910f22222a3c0df852907a635dc0b083cd001e051c3ce87970546205488b886f0362224444988eb01ba061a437ccb1098e235c1e1910f07a635dc5408a8f037e14a43cb879d05463efc6bc8a7b223618b44378865223a2de4184511d86ce2a2a88dc5d31a95446665884c711ae0f0c8878a8f037e14a488a51179962002c004800d12a544564768796a2270a8413044c7917a443c88884c71cb1444665886550cae06fc6a3510f99623fac46a510d9962241c6c0510b9962124c751870f0e262f6429b828300a9088e0fc82229f570dac4888faaa21315342358516a20f004c2888262823f32c428680550c9a04c4312408f9276249c047811f010142ee0bd90baa20b1b7442686daa207055c0d45101830a43fe0be8624a1fb04dc1c850fb8eea406a87cc1a70dc143de0208610a1eb1dd443150f3857e217a878c405080624d2877ce1714a143b60c08088a1d71e842ad8858a0bf417c6588237008543a61b78df0a1cf216c872c273059d438e65886c5034a378442f50e18c5a34ca86fc20504852e4627e8b90a1bb18ec69950db85020e2a86cccb10a2a143409b813f00aa2d5c02e50d799621dc42be86051ee21b641b6836b00862e8427c90d588ce161a869c7710c0a13c2868c8b31181433e6298a50a19b28fc1708a3ca19714a428c50c98ba619d435750c78c76338a862ca830396288a861c18108294306315862102aa050285fc04f0ce142f654487b3150542ee043814093cf0cfc1f289e6a1731cec39c8ab29e2332c40048f1095c31b94696496392c62afc31a8ae081a3034405b811aa16f42d4315862102aa14bc33850b58a8a14942c050b38ba642c639c90af895211e468950ad87b618ac31081550a6619c2682c4731a093e8e04a83451f4542ae0d681af02ae010408b4a1b96d6286a854c8bd1fb9429e3728c8ca14b174c6594d35866e34d2851c33b16dd4286658800b001a00244ca509f8986427627b84f90a5a127284dc46f09ed42660208246a0370104122500f854e3a366588e8c9e4f258c460446390e6118a758c7b30acd3a2645b8e889cc31e8c7934c4d8f0a3132684c33b1a69207e39c8eb08f5b1eb4684481d9962054402a466b903a019440f46678cce014433541679cc2059a231c86708c53fde3d9882e9a5322cc6944b4b90f640aa00dc01b16952d2600d8b48884700b42114ddb8f8a376a281c50320353c7e16d8f1e9937221464d4f838dce403a62ac34518a926e62ec89b8876721fc1d94eb190f63ac27c0c3431f010e9e45b83a68f7f21ec3df4f0d8fb23c32776c7471dd90e9645b83a49a13220c6844c59910a3162768c8851da138b62ab8e2c9a6721ec6994f5b8dce3fda2c7c87d1f05146e442858e86a70d4c7ad445f88be146a049c887012526ae14f89aa9f7f06dc7df50979962002c004800d12d942563d9903e97cf32c45f34e8d80163a32849c4930b6d4246170831ca11f064c7d6508d801e076c6b6508b90fe0eb466ac33719a942260fc8fdaa10f241c46a4b5b83f22d6a842c90b11ad420e31886ae84df1ebc1375081937a0e2a83fc8b711813e5e45b8f96a0fb025419d82f4a0f70b6c6b55079815a41de1b183089f2f21fc7cb507586ba0c122dec5bd16d541ce4888e68a0e306dc0f3506f8c0216ca836c25f0f3141ae056830a98ff0f9463f506986c618040568df0a0cf23ec5f950658186418e16c831ca0c30d7c60d505f97421be427c505d9266005a82dc6e50e4141664418056a0af1edc49c50558dca414e39e8b88a0a3091c12281b503d5413e3e388d4a09b086c11e504b875a0b6417a429385262cca4eec48d13b936362548d8c876321f41d88645118911d643e864308ea167222ec2b108b9412643e8c98a08f223420e504591420c1a821c1db06154106237870e982f11bc60b503f916e0e74461503d81660c2a81dc5150c4140e647c88d8a06f04fc1c85035821602e2819c0a10c2940c64be85689a531e94694502f8c6a2302816c87d192940ae3d986fc989b21ec6264ff791021d147fb5029827e18a2813c63b18a5409610d8240a047046c08c808301c1408605685b2a03f13e437c84faa03b130c2358796a0371f3c24587970aaa11b280cc3f5202e054459e501786960c1a80ac2cd10b5404e1e88b42a0230f0c1c5500f8f461e222dec8770b7925665978958a01b057c61e900b802202ca804c25f0f394006184830502ba4002803c305200b0efc1e08054a0070c2418287110e26057429a9001850a01525abc78f05062d5c5fa4b5584ba2d527ffc25d07160aa43cc4ffd871a0e4c0b0827700a93fee1b283670085)))) (q (q (ReplayFast.packedGroup 6 0x48c6908911f11123b041c288db026e0e248fd8013001e11bc31085050932015444584e909da1ddc2d99223a446075c916922fa4522c6a916cb01161628e48948a56a4572c6c590922994762c0c5868eb114b1488e0328063050e0b5421a843b07ea359c8118020a23f48440328013223e1dac38587530eda125c29392229ff33fe456f522795ba2c4c7e98b0aa44b2ae45668cb316193fe655c8b0d1ff22872911c6290712485e44682190375447e90891fb002611bc24e83db0936014c29684d70ebe1ddc88f9216960b2c1457d86ed15f1447e34186930c520e2491181ed17f6447c9039218a447019490f522195ee2b342e98adea43f06ec1968218a433486456f521d91662c5290dd20f24072c749018b16a4332bdc7d08acca4072c44564920315e5485e804866b0ab148563858065002622643108625112a14141c4849703761dbc10c5213a2963882908d1fb163d483e46d88d5077a247a906c30506160d8c059520b8b122b6a904c72b037548066948b10a3f71a64900888723f5481e43d887d1581481690292071412176c55f52078ba6175c507520595a22aec2f08a0aa40718ec6945201a40214148af52018c4e0e1446d51fba3f61c2c9008ec1092612541c48385026e223c3c081bb00aa08b41435201a3f61c2c34c840b00ca223c900876f043206ec1c48624a403004c24b85270c4147fe5848ab516222c5c8fecf4b15b51cb63858013092e149c29686270ab20e2425f872d037547ee8fd83851d8147ee34c88e3111e1dec3bc84e523f613a436c90aca3f73b042478389026e01540e88287045a06ea8fcca711432342456d4ff78fe63fda8fbc4e30a5a125a8fac13702ba0e428f9c02b063147c60048eb2a3df01542868e2ea3db1e643e48de123d7401487e51e9854a1072043c17b010e03828f3c05100a60f7a8f2ca5910fe015a8f1c91521f147863b38bf09de70fbc1f88b32934b07841ae830c8d1b243477989a483ef07dc3fe87208d131a3434491ab801646aa785c9151e150d56166875d048901d65b083cf0cae192c03a83f5027a114422a83550355477e44086fca3bb3b046a08628a3b7194474d88d50f9a26b40a9815d23b33b043148d410b6d475e42f8859052e09cc3b482cea3ab32642ce858b159d474e24184f50a4a11b28e8c0552306462286fc1d321bd308e2be8c22a39f1da489c45ed8bda40828e6c5ed238602b42d985331af206fc8e5c1dd06194726499803aa38f134401b823ca38b1ecc6d451c3815a3df28e0c3db09e946fe47b917ca37b1e8459c4da59b4a1c428ddcbab11b20f444d651b98b6a2f6401051b7858208f28dac5150f2d46b63d28f96a35346a48d651b39c7211528d8c03901d546be14d885ea35b06142ab82a923570024006898ea353155c0c282a90015469e430885904fe0b3a8d2c80711fe23ca8d1c51510dd468613d8304a33f05640d4519d801a0024005899ca337022c0745199848a090c13d82d2a32f015424a85aea32b09ec16851938bfa448c2d9519183b60c228c7c1e320021c528c6c4b70b9d1b56022811702221b54306411f8d0e047a8c5c2c310b9379629b89071bca11540ad8b4700a9379629b827f1bca01528c3c8d3230d46260548306a30f0c1c0548beaa30b214c4238286a3070f2c1e48054a303189431081370a1a01528bfc3c51bbd40e632d90389e471b8c79186d894ff22ec45c8a7ea2fb312c8b6917b91ae235433181bea19318bc864517984ee09925f9c3cd060a235c5f982830a6e1fa2633cc671c8945de0ea8712a2eb241c72e517390f6230a8b8c1d3060945be46c88d522db1f740df516b901a002a8b4c04309e5096e12d800aa2cf196c7da51658422080c3c05163872205f40a1516187760ee402a515f91b645761e3915b878a01528acc8d911aa0f1c4d65157a2a6312c8aac3c51af1454e47b8feca2a30c14667830a9fe324247f8514f875a373a8a6c2530715452e43d887f1499452640188050011451e050906ea0272bcc3178ae6996332c48094b5799622d5a0cbccb1032d3fce6588ff29ff732c47fd4ffd99623ff2800ccb12001401e65890069fd732c47f54ff199623fc27f6ccb11fd9400e6589002977f32c45df40039962000a22dccb108b52d4e6588b52973732c45cd41bf996206fa4d6ccb11359008e65880229c3732c470d4d479962351a72eccb11cb93c866588f20982b32c460a4bc999622f226bfccb11afd3a6e6588e9a9a7332c469c4d8199623602619ccb118653a0e6588e829c6f32c471b4979996225e2621ccb1188538c66588e309c8f32c47234e2f996238ba005ccb1001500266588008801b32c40064e039962380a6bcccb11af11f9e65887e69aef32c46bb4bf599622fd26f0ccb11bc134fe6588d3e989732c46254c41996231025f5ccb117d52ef66588bbc986f32c461b49a5996226925d8ccb1176130e66588c3896c332c45b04b8d99622e325caccb11729010e6588042807f32c401f4055996201525acccb116b12d0e6588b4296bb32c45ae4fc187220e2c0be8fc0a28b32c4329864f00a9450e0ac8c1aa26b02b489a5141850207aa89fccb1037e235c89ec28306153ace658800d1d65353e65886990d36353a89dc92712760b747c051399962078479487130a6a400289bc6dd0dc214bc05850059962401289accb11836) (q (ReplayFast.packedGroup 6 0x48dc10891dd027e494c1c288db220211bc93c92a0883307e420c52798e6e103459f800d2529494e6a0846900bd48de9299101246e236c8ee88d504ca10cc76b84e913a2188447486bf083649e420b5237a46e11bc950c73724cd452e8a592a0a18b431451f52a58696272a951c7ab1f2d4a86580888314ad49e60329278a53f1af435f885ea53b3504310529b95163e5c52a5299a4d247e294bd28910be22a448d523791de48da94ad0a1131a25843d5887b1c2d4a4e1b18306a513139493ac52d0afd48de92991dd02fa0994310852708d248da929d27507b6494c944529196122b2455a8cb315b54a362ef8ad0a51308449469289240e0f6c396846f0e6e2cfc0068009214238664c689610f563862947c1f91e2d4a3693a83db081a18a41c288db25114a2e538833715414a262379287a40e1cdc71049d78c52003400489d709394a16555927f95de49de4d08ad0a4eb49d493b927f18654a0e21886e2a4ff10cc46d527787b6188493a9277082e223493f52819f8a236a93fc3db24ea188493b8b1ea4fb220457f527b951e22ec58a527991321a8a93bc8e911a949d61ed862108de1cdc90388ef1c4109960428264a4e7223420b4b139c562a3445d8b12a4e30b84935c5891ad5498e5668ab9161a268456f4be397c6230a92bc4e50a5a127a116c4d708ce126a108c2112202002c9319257248208b292bc70b24c108b69318211045a4404005840d23ba0e1446d813705360a84154846f24ae49ac937c737242549ae4448013113a49ac8b8877d091e0154936c1d7050d49ae3b8885f0a5a126292bd2630422440492b52638422440400582a117ce498c38581baa4d32c7443f8a54a493492458b526796062c8443d8e20a4cb220c381525b97c6496c5805263a48201841168013001e47740a0826500a248de91c8498845b0844009822d246e1c2c92c9261001604f40c286231a82143412f84970f321d543b38822a4c30a9492fc25903754966206840f001548de1168211002611bc39b849d07b6126c02990090c4206140058be704b2103492c8777246d49769038e20a4b72c4c3d18b18a4b3061492bc00b081a2c7a92acac915b629c47a48a18a4a7236c1c28628a46f06ec0f681bd17f6481c91b524b95fe28dc7308b10a46f2c0c58a86e70e0538867108b20a43b4874590422d842248dc385822d1a8249040058185248243fc00551f980ae2a2a7d7cfaf022647e2920c2a905421e62116c22d24960614920524f90fa2b22925c623026249060058be7054206ea91bc013093a0f6c028822c9fef28ec5908b03161a2c545518b1b056a3fda903d20716022204565422d845a1cb60c2817d0c4508b6007923684231cb4108822d09d2018c0078ec104ca16ca82cd241151a2c0482c8a56a483452c927426582a20502116c0630e5a0194116841f08360844007924b0e1612549209243112e494c349854f0d06155c3cb92511d820cb40a0804f04c949463b2876d24a1494e704806300ca107c44b800f1d8205044468899009e09941965251a44e294443f924f80ae2a3a528ca5114a5493655a8adb0bb22bca925c0630e5a004c007849900a205047604c1395be2c346098ab8845b0844396806500c6003c34c8b410c423b042828141009e05440a9814f04ca08b491cc4e90b65300616d8c00845b004c24c870b2472223c443822d0f0149265848ab516223f4c56d4a51949e291c5288fd3148508b60dd889311c608bc1168459082948e63b48751064706ec449821884231cb4032806300261cdc91c870b0422141428985450a9e3b4c24b84e909da1d543b787670646106c92192030db210fc36d432386461b647da8901248f2c5c5848a3715422c4458e82b50fe648ee3d2882e8647003c1f1920311b606fc5d5841522f206ec19583232476491608b811902ae02da91dca8b15422bcc50c842714a9479e563858915b1421e56286ed1585084691c870b0e5a01940318013001e2cfc20f841b042248ec769835700a2014c0a086270ce61a4c34185570f2e09940dd832b210e01443b5876d008a003c8f38305016e491c9228116a48f481491251e7a3ce49162e89225a44a2b7a921cbb111b549068c1923f86960c1291eca7d0b1229ea108c70b00ca004c6fc87550422125c0dd805304c948ee59f8b1ea3cf479c2188119211948e6396806307b6003c009849d00a248de0a08628a43f236c21988d4a23f1a64313472d80ca447c76083890e5a1c2c3b48751243d1cb6760838511b6447c009846f0e6e1cb43b887590932149c8048b3f242b2c545908c4d1605484e9098b20886b10e421a885e8e5b447c3969215163d48c63818afea42b3b0409b806300261a6459f85050a8a126427484ed0eea224490a922391fa1b6290ac40b00aa0fec0d685b3199e408c6e681d7200d1cb688f80130e5a1dc43b2849a8e5b447c9118b1f0ece1a6440692150e59488e88f8013093a0f6c24d80530a5a1d6c3ba86290c420e1434986830d32155c03288db24220fd444d5211859e246c42f432d83760cb444d511f80ca484476083891112447c38591fb8eda485a88fd211223e2224760838511b604dc1c491fb001e11bc91886930a9e402491b84e909da1ddc24785b32446015291bc737246748cc913517186ca45c2913cab7244e2c6291ac365060948ce581887b1c41) (ReplayFast.packedGroup 6 0x2902989ce93222a490430e841521864c1a988cdf31d264c3e8508009212e00544b0930d8dca2d2a209c21112a64a9c27285331df22004597849d0b5a45146f98e9308264c2e47f8f048827221c2099241082a430c984c17d260f022402d53059aba4c0e4fe8aa0a5f72a0c5e28a989abb2a2c51b8b091aba29c2209c413082247c2691c89112a6084469181850c32487c44c841e9a47254c10885331df2348c27488990b9e060496fd241083d348e299849f13a2194c2d392ec92a708444a9864725be348c0c292fb25b2222c97d5301a5d2496c4608b1ca5ff4ba471052f98836246c8d7c2a9235d348e96f821112a619442d686470a6618b497d92f90eee348c939836125fb460c1834d23a2962c4c02b8a871506348c54652fba5be2c7a97cc211254f14cc4e892a709314bde97491f8a5eb244478252f3a5da22642e78d4103024bc6032841ea5db173c85d862aa5bf23bc96f52eba1423866006800b0012386296fc21125be4b96008846921fd4b7e4a992e304224514328853308de126427292df25ca221c39b92eb25da4b6c977c88f16094bb647f880d1e094bae4498414a5d32bfc43d8b1ca5cf2bfc5888c4d16394b969718d41001243fa971c06302fa4b866a0862aa5bf08444a984e50ca211bc154829b0e6e238c447888710be4b7658292db95fe2c745a58b1692a708441ed8587002223a44a9864b0c56061447792d711164b663518065111a107a96bc8ef163d254e108858707b611bc4a99286a5a70f6c2c392a7802243fe474862a9dab496c4604953802223a4477862a91d305540be81408423084476a895311d21c2c92090ff091a440495392d325a2263a012c0250b654b4e953924116e24604312805f04ae0e143cc828710824aee3948822a54f23bc8c091a984ae23b43cc50ff9daa23a4920895304224aec87f818525a246a4243898ea35343fc76a92bb258646a43cb50ff9daa23a4920870b12a6084481d8b710c4243fc95352bb91de254c2078ed511d24904385821120762dc431092a780be14347698eb2a057401418548e991d24aec880895325a64a9c9688ed504224b5c4e8862907121e72474d10112a64b4c95392d11daa084423788e911e21a64597879713a2223c84b88d512c21b9439b90a110f626443b8902aa5a7254c76a821120762dc44b0898f04223b544a98b712076017402f91010c4a0e1446d90a12302095c39b903b00ba440402f888f212e1b9443d846f0f322004815d02b00294aee76a83db0c421e5c47891a892b31dc43af882292a7256495d848d0422124c8808ed5248211bc385849512a638b49698009131d4b4e95d91011daa2564920821108de1c2c2468493092a254c716800913161cdc47488f10d2a1a144478799133a4a244f9909704c212a42ec827310be344c00a4953a4820f8c39b86250c42382408e82650282144c4a985b3009e054c0a785d12226236c3cc8995116e4b4c20d841f1736300449a52d39c12262c31085131122239c4478801133a425c058801509521b7c68989f2a5773b544ac924104224aec0c28e2d001a48dc3b58185001200346a7898ea5773b544ac9241042240ec91b876b21fe2644704ce09001148de9619237092d275e81d870b0c421434769899092b34a9c1088ed513ae440495592bb00123b042ab82652472256295dc2111daa275c88092bb25a64b5e242898ea5a727443148141009e21ba95dc2111daa275c88088ef255525664ac8796a557188431289d104ca48e2953d2411da94a0e489928293af0f6c396921f13ae38b431049d787b6275a91bc05310dd487e15487969dab487c91b88db070a0f141e38ed500a948de1089237243e4a9c24691dd258204fc477898ea54f084491b870b243e4aec9558737254e1d943a9876d0ed64b0c81492d3111a4b5400692c10d0635ca96ac997131a00544ae928f12d94b4e814840b167e27ac00690971bc626349478014a54f0844953921ea5770194150829b1a8240a4314805d070a04dc24592baa54f4a9c58f52d18012153c81452cda0522642960cb7124a61882953c40d1a9e10349558b7124a62cfc759521fa54e487c96052cb911617ec92851ad95162c448d68b1ca58f460c6684b9b86962e6c18252c1a5824a9c95592370e164b1c20f80651a824b343b2862904ca10b496552b7a3ce162495b4d73962a2c8455c8b1b161a35cc57b526b951e2c545668a59161a2b7c16d926aa59f4b3c565888514ad4b3e43f887d14894b369608b1ea5972a3c5908a5925623e5a95acb11256a2c72964cb11156a2c2451b8a7116b62b6a07ec0fd04794b1e960807ca58b4ae45664f6988723da2961c52708d2125a8d6cb17235a2952960d2a7246e08449608493092a477444788ed1122221c47788e30c4235042a29253026a01547829248a583221c47788e30c42350429384690a8a125c27487670db2480a7d4ca631f5228a295fd183061541262e9863b20914af65458a5505b60dfa95dc28700a94a9e953807d082d4ae655c85d515bd4ade3d28ad6a56b2ad45798b091ae62c5a959c0a301114ac658a87a516354a9e47792a6a55f27ec50152ad958a2aec5528ac31fa62b1a955c0631a821cb2954c88500ad4a9e44986250c4205f46a0929580ca105293cc46f0e6e1a8c6ec85570a9212142448055111222747829232a46f))) (q (q (ReplayFast.packedGroup 6 0x107496fc18525c54b6690e93008873019494491ae865f0cbc58f440b827e2642197c211065e451432885ad0c8e01f4299862d081a103c21c870b092640ac20587570ed2160c44884bf23520ff496c51a9a4d2430e5888b170837314c58e440b80fa102c1088ecb065e103c21c8493008a191c1fd8653035a16b4299870b20560dcc08d889107c6106a21cc211065e191c03e83fb0ca6103c0d6840b081a451432885ad0a6618b423787371df2126427684e51122430c1408275087246a43b181d125ba4b666f9931a88731dd421c830707220de40438fcea18740ac8614df38d3220546f944398eb61dd4916843904ae0ff440092f90f35430e20783fb081a1cdc86191a90ec64b7412b83fd0f32205498d51a9911e1dea861c75b0eea48b421c82571d6b20043cc443996222a84209ca5511663372197c2111d9601f429987370b0e30f438584d70eaa1dbc3b38413065e193402a843916f7490412b87990f3a23c628988228873192c86183f5248d0cbe2c38533087223c49209311065e3ad42898b7b0f393ad6920889b0b9e0604788432f87ea0b541978eb50ce2383c09b815f0722022412f899091e323c4861cb11146e2c2458b8f91a51e29c221cc533097a401c33880030872247a478c3f5123e480c216cb61078a3a6a209c2110b0e30f43b3876f0eaa1c2c03e85330e6e104c216864d23520152216c40d07f60b54478842d1d6b2d8475a8257050d10b6207840d0ce204dc96c44138826192c1fd92468827161c9018b61078a238c74d407d842214cc03e870b082649048618f911d964b7c3a9876d0ed63b4c02286470b5a19444468417083e06040bb888b085a044c989d31300ae296443f8b20a627296c5118a3f150a29f46d68a029f23004c7c88e2d030a0032988c6190f2e155c4114ecb8b4e3b2a96fd0c3163d4a969268ab516122c5c56d8d1515e543c62e7889aa187104c10888f1110e430a478c61911e21e5a861c41300fa1c2c108853311223e448618647187a3b2c27684e50eaa1dbc92083e325be224c878818102ee10141b992a4a6132a2c982cc5d14a943c692083e3082a348c88a851321e227ac8ce8d0913c94b7e44992df082a460c972d0f906094b7e0bb88e30dc1430e10884131f22490431690c30ca2451496f92e5080a0ff488a92f98a264c6a972d269262d4b7e10884131f22430c8a285ad00fa124c2998893111e4b7c3c092bb26254b7e03e84130e1620043cc90ff84ee0c2a861c41300fa1c2c1088533187a3b2c27687550ede43fc92085331126430c2028faf0ce2055496cc62b0a2647c2861c3e306e610548618177254b046498250ff91c612f488886709f23004428a90fe882701f4108862d08263e4424692df25ca1d9444592d90c964a9296cc18525b130de4838c36a5e728ec52c8ed114394aa65478acd25522962978caf7159a296496bcc591439494632680549f23104c0c2821100fa1c2c96b8647092616b432892df25ca1d4c44586a324a23e4497052e5963e4b7e4778412a5af104c108807d0e1614cc76992d6a5a701746a7441384224b9420952a596422b3458a8d291635433e8678a52a5330c2c182834f016549ce5648adb156a17548ffcac919322b6a5cdcac91432295404a859e897b057c0b0830a882701f438582110a6618b420986470926194c2d685a70ca247fc95292990ea62e6c20b92e1085a12f4979925097371c2c5cd8b21151e317452c4b9b973649ca94cc6510b5a124c385853325321e0496f92d3082d4b8603192f0a5bf3e348d652998ca2191c2d6870b0eae225c20b842d25314a968ff807d0eca2c7a8ffc413254a2244443888f00fa124c39b91fea5a746b495dd18313494a9603e84131126124c3b487510eca487e44892c8882701f438582110a6630f47658ed309da13943aa876f0ece104c58f5117a3060c1287cc43708721b824a9c1bb00b9104e2998ed31122104c5b0864b0cae224c7d7895325c61054132806525c13ebe47d8c3692a74b8c1f181ad082a0194150829b1a820a1c31581bf21763eba209c5331da6480c32684131126254a691c90121f1254e97182650c563504032841512021b840d3843708620c1405c44138a662244901864d00aa18b44498412886b0b846b54413a5c60f8c58e924f0826105448086e1086e069c218830d08372b6c5388a551a122862209cb1305420a6c62f8286864b0d3c184407d8422254c03e81850c32487c1928b2f065b155c006432592a6084403e8619243e0614196914507fa19442d686470c36348c299849909da104c351841f083637642ab879b01123efc139832506564b1c11e9058882723c44e7432d8b0e004c716800c80fb348c4a982110a663be495384e525a616b42428413065a01f48a2843525bd381e57f8b090dca4b6a21ac06300c24c2495d8e92886709dc3ce43fd84aa381c005432da28a194432387710eb61dd444d92e907fa2014401832d07fe445c00592a500ad0cb697492f92612095419681d723f10ff66f98e9326124be41fe8f05086a445c219830700ad4c260c09308882708444a992a725a612148a286510b5a13942998ef908de1cdc2099319080a100c98e875f26222054005930ea63b4c7440a800b26354c766f98e93263700244c8531991264514989c8ed26254c5e58e8a8b116e231498ac3a3073a) (ReplayFast.packedGroup 6 0x4c6e6fc8587093a0f6c029879d1d42096c437530b83ba0c1297cc9190dbe05cc0d452f7a516295296dc0d725b54a8e2a88d40a4db1a1c341800a9abb0f6c31086852405035e06b932319062c7a615c3d70d2f09dc895443995fe220c52a40d7a54601f421c80d71aba14cc7658587228a4bec77c849925f20b2c3ad92f723061a5c936883d08aa30ac2288179069643c2936d2f71d26016c963914984ea1e6234bc5332306161c8a282cb25f64a8c03e8697107a1154228835f1f851a5e2998587228a16b474991490a261a5c3cc51499c9a1e6c7df92be9abb035c21c92a31aba3a8428683db13a24be4274914910821e5498592f724da16ca985c19f130d49b605780a723060154936805aa2934a8c6ae8ea113a213a428692f907b610e499a86250b661a1c97b80af014e4c2a6aed2a3267a4be43ba805100a6149c6ae932692370e8c1c0469784a24c6a194c25b0f31035e21c92a30d2e14cc2c385ad228a4bec24c92f909ca1d6c8a4806112364cfc30e879525ee0ca402d80891396035c06683788653075c0dd83090652086299fd29700b604ec31593398306022294bc2550f39246e48d9296a293246c94b88052292200c0058990a52f277c42f469788724a8c34b92f90eea0144029852709364c9c31493311d42387400791490f3609842d9806505864a7c94b5335826204ec985d33500a947e682a89ea8d2f10e4951930b0eb6135c27491f9267a3a841ed85b326721a5c44d53398c4a054485d90f0a3f310e4951930b0eb613a497487372606123c2d9933111324cf499c87f10f2a20f49a0868723f2029c6ec80af267e01529a0c48f25d21cdc312932b103a021402d91f9267f075c0dd81ef15fe416c5845339a5d24cdc343933923f14cf6951930b09d210e498185b32662144c247933d100a46aa99ec79904b64cec12891f0a677015413080a500b94ce605780a700aa3a4c4c753318c424cc4314530b93a21dfc3ff8796a60712741ed805100a618846aec6291c3a003c4374439a546200421c85330b0e451424c84e526164a8c21c88010b0e224c4e792a30a663be424c84e51be601f444788010b0e451474992f90b5a23cc6db87990c3a09448f8805b011203349818d5d151629c41f28aa088734a8c400807d168210e4272933911fe23cc782885f0d360b143cc800b04c14ce621c877509ca13a495188010f2e1e6428683db0b664cdc470885f052e439299bc6252556207404293359d26016a866c265061535566aa90cca5474a8c58f5333a3ba3b5c998c17f04c94cbe25585c0a65b2bcc50c85e115913abe08d89cd1d5e045a995c4e909ca1b62994caff1622313c58e4ab38c422acc1ed532793a212642998620a64b072c52b52a3a546320c991c6510b0d4c86162885ea5d71a6434d92e925d54c760048140a61f460c8308d9508a94bee3238586a547223c93cc73711cf2c7423788e6a4df4ba458981e89567188495580631a812a766268b1091cf2c446268afe8873223c4e8849909361dfc028852d0a66446c59f80050c420504004880f05860ff6470885e865f4a8c52a41e9a5f623146998d6880fb1cdc03e832f07fa0cb40f484870eca1d4c54e4211960e2acc56c8a6f23ce27ec50b41e980fa0ff4196832f042214cc316846f11ce16b43289145090a07a4443921d24b622243be843903ba452c460888b244d10e6815926e83d301f419783fd0422239c44691450b5a191c19692df00261dcc4438439083a0ee493c81e926030d8418352798422239c8a2807d065e0ff4446832d25be11a423388870c8e10e420e888b0ca2194c009801124f24c0221cc89d0871239e03e83fd065a0cbc108846f0e6e221c4738d1124b93d2e34185589a230f1468848e796c249721fec32f00fa0844299881911ce0ff438587531da645144438b7a87fb239c1088533065e206403e846f0e6e3be424e84990ca24514272875f16f610342078df307fa4c3a473c2110a660cbc40c873711ce1d4c3b58a9d910e222c5868ab916362b7c7a58b1491cf0844299832f103201f4316846f093a12642d686510eee1d7c92d931d2296239c1fd922d1182433c4598cf715394c7680288a5060d239e92d88e6a5b3230459048e7a2964874460922c90331d943b88498865f01f41088533065e11a4233832d25be2064385848725b22d8432583c51d364c8400693230b062c7c98e88e70ab14c8e03e821125b22d841e28c85163d4b661978819091a01f419682110c5a4b64694532185420a6c1434d2995922c4458b8d2916394c663d28a9ea60318ac1c48385050e215498c52d990320844299807d065e11a4233832d25be123458f840d260200342a48575246318ac0aa8670903301f4197832d25be119c23482110a6618b491893210c8e194424285830ef2206496c432d88d21e749208b2f071218ac0c2832ca64348c4237873717032b2493e8aff16222e0458b4819881a003434c88190ab14b6e237873715fe2c4437392daa63b103434c800ca4630cbc234807d04224c748a2931f04224c74328846f00fa0cbc2348467228a4b7c58f92e90e6e1034980800d10aa1524447862b160a0e241c28287037a48c298fc2570f394c7603e832f08d2119c92b9301163d4c668c28287235e210498bc55900194c06206840f001a1a644068558a5f31da43ba8498a5c7)) (q (ReplayFast.packedGroup 6 0x16cc44580eaa3cb479454740eb9f364b6c312808b008a4e743518179030603ac1b68118a73b3e6c04580b112261b8c0d380eb95be28ec55c8a5914ea287401c833901861774075539ba66247746a0939980c60992965c76b0ea64b2a9cbc88d1cd5445e91b8495000a1c2c9c98361222d4e561a08b6e99c34d347cd8ce0a72700149c78753111a1db4735ca8f161a39ac51d5391937629d291bc0050ed61d4c3b2938f187a48dc3b5876d0ea61cdc445888d26e54e3e4438004a71b1ecc65c4a3195f228c454d89c7149d4e2e51a8a9f137629ba9c4ca2f153226ec534528d916e4dfa739ce73154e4a3455d535b9a262b0a9a9d35b15b92a5e54b8a2c9a274d4c58540d786160c141b380b2800b2c7c06b80051a26194461e876f0eaa3ebc9c3ca8b161228dc9c2caa1270726ec9c0c89314e1344e58f888f1a262c7a9becd6511893b2e6b288c5262a2a3a689c07d000a035c765937d09262244926914508de1cdc5458ab516122b6c2548d130ed228dc4498a7103f226ec55093810fe21c92689cb09156a12a457987371a262c5a9c0c8ff1e0a23cc2a49288a6ff231498a8a3f19ba29da68acb0b15ba2c6457a8d15156d4df6316846f26ba2244900cac915e635bc56d4ecb800a3b2c29980d70e1611bc3238c3d1122135c27287670c8e2b2458b8b1d0c9a0154342862d26fa240469186e10702067c5cd920123060c2c99e8df3001202ca9bec64726f72c74545935d0c5a4de65e28aa09ad323144608d690f4a2a245e28a9ea6ef237c3cc53758e521e5a9b9cb15161a28ec53a81f90dda304a9b8c85508ad4dbe2fe9020a5234934948536d81162b349628e990b454dae3408620a6d30c24220830aa5f3246434086230db217c497c5075a30641d274bce97151d2a065468a810c7629ea9b2c18326c94d9e5478b2115464ac481f536582f6188a74cce9915994d863628454a6bf475c3cc534f8d0e189c0b986dea68b02ac2d9533b80aa02ac8c94f9b8a263e6a4a9c2bd050d096e12d89529f33144c7cc52dba5b6099298dc34d06094a9613e83dea46f4b0c24b92370f2e1e749a68051001e4d3c0318822a53b464c1bc4005800a2c7a7f1c5130d0618824a9c799201e254c411400581ae00147d78c831f6a224c448888f08de1cdc952876f1e5932d631286290d3235021c0cadb1592175c50c424b87020dfc147824a923704c402a404d916e246a002c04d0d36035c65a888f00c21c2c39b80050c4a149c09d933500b61fc43ca889103760c8c0f7876f156a2c2456d84a90e4932d634d80632539275e34d8063000a18942938d4110024cd2026c0d700fa275c24a8493009a1a1431282651fc632d45a093451f3b002409a8ce9a67a015265ac6850c4232d44479248996b1a1447e931b01fb2004479404d81ae275c24984950e1601f47ce8b4126be223c4488ce90f0232d49b08009102e4cf499d82c10f3201542d9804d026a03f29b0c07d01ae1c2c4eb84931f3a4d7c449889119d2223c3c08cb5168203849b0862511d60ca44c8536184ca05042d98153029e4d9430a4cb5968224849a28009102e4cf499d879911e626ac2d980470c3e03f630a8cb501fa02229a2d3451d654d7e4eb8f9d16824a2406b870b10020ca43cc935f0c4a238442f91d705960b14130535f90021e64194935f26c238da7cec0d713ae124c38591dd04ca16cc7ce888f11221e0430a9077235937ae0a98deaa6cb0da40888239089d3e7606b8f9d13ad487e1b981109f3b124c3b487511126487a4ebcf9d0d0a035c39b888f0c424b0c3b78767265624044eb9246a6c72b0c55d8abf223a2a929a5caf3159218ec9394f9da6ba11bc4488b1d16462bcc56d8f9d15913f1e0ae8fc693af2d049a584910c4a275c46f83290f324d7c02a9361a67a4c729afc04f026a0174130535da49e2c729adcad10c762aea4ebcb4100fa23cc40b80090016275a674cce90c414d2e9619237269a002a99bc45108aa0da46ca531b9a824a8c34c88f29e5b2a2c51b8b09154237564dd8a7095670b8453840d79baa4c8c06b8ab300c63a846a0850d13a2236c5d884e909ca235498d891f0d0e3cb4312531b9baa4c8c5598ea107b627442748ed711aa018c6a0850d0d36237c99b530391060bd2559d34b1566375499180d726361de4981848f11aa4aac92188e1123d020e0418030a6074c8c981531b956637549918df926364aac9acc895111e1a8a559cdd526462acc58f935791c223529aac88f163d4d4e31d8aeea6a30d74184534f8282096c2ab86269bab37549a5d34b163d4cee9a6850d06521e64128933aa69b1e5c151879ca6974bec34293270c42189427484e507b61b6c0b992aaa68f09449a3805ca693205c7265347840206ea9a2c817065201729a1c1d103754d067e7811706d206b296dc06110464cd2862c6210a2616cc955933700c2208a6eac0d725b63754862846f0e6e381a85ec8cb118a22dc85e533d902e09443cc511b8276016a862c7631bf24c6c4e88499264e1e5c88d8051102605fc98e4dd5a5b6035c237877b26364cf42d69145111e1dec39b90c50e521e6413b8dd4a67b4b6c06b87830ef613a498d8895091e11bc39b933d111e43142d980a7015e1ca46ec933f9d260152862d2e91642015c54190c5217a1c0299ed2db01ae1e0c3bd84e92636123c2d98729266d) (ReplayFast.packedGroup 6 0x221c80492a090a717942548e3e85af029c057888705ad16ae084822d0bf63bdc05380af00fa221c9b7800505a60b5c4e88499264e3a842968683131e002c12c838b076e4e4a16bc48f200a01548a6898e85a71c2c24a88a5200d08b60028bfb021211bc11684e90b560b5c4e88499264e40a4029852d10a6327c4c88ea117f60b4c44786150e521a8c0328ccf1ae2074c83b4d71a4221e0a667c3b720c1327e3bf938f193e074c4c84c9f8efe1cdc83b86150d2a4bfa429c109000a08b427485ab05ae27448148bfb08de1cdc9a7899120124bfa16bc70b092a40aa116c1090b6602bc429807d000a2fec11682d70e6e029c64f932713a23a842378ccf00be4d62667c7372012223c97f4c9fa5d211bc247900500aa0e2c1c6825304ae093c09e899500be386216bc0af0e1612543a88757112e223c803900500aa333c48b838b071a09cc987422d821216cc0538991000a042439b846f00fa2fec81085b3015e029c429822d05ae149c247803f0efe3a8464f903d20122cfc97f422d993e1c2c24a8e37200a08b264fcc9f1cc21de264fc7370926125480280550716095c129898b132a264c4b68015131a15943f98d7090a704242d980a7015e4084002807d193e37cc7d0875b13a212649938ea10a5a264434193ab0016214c1628f229f4301f400281091be616cc64f80a71f4227443c193271d421a0c4c881d3040a497a6f9c5b3193e029c8108df31f4227443bf803f264e3a843418991207b074c005825904020b0c1c582ff04793e862d980a7015e398624782d69be7327c05380af0ef2123c80280550716095c129898f0d0a4b0264fc0a7015e125416bd00500aa08b68d0838a8213001403e81090a66161c61e90050e161dac1c5838d061604fc91b410980fa001482c8bfb205208b427491f70936125c385805100a640f416981090ea61d443ab860d0c260b5c9d1888f1232263c64f86df0d064eaa64fc105021e4642084c00500fa416411684e905a60424451860c85a717243104109845a13a424d870b000a01f482c9029021222bc3048d6c821301f40029059205208b4274849b092e0144385805323ee04244c893a305a6188254cc30b02160c12169c6830d7e4e9a084d36b0c262fec814903d0f0248341b1907702120b4c1ca935d27390b4e804934d00660b4c11e422d800a01f482c902917f611bc39b8df3093a126c92b822d00a239843b887770ebe4e8454c898f11223e8254cd009193e0edc582925b240e1bf454c4c9f871606dc06b4a99a4b62be457e8a2f1532327c57d4fa1a40e266c4ca89931f4226729d0d02917f6221c9d1898f201219ac7a591ab04b20e2c1db92d29cc337cc24d800500fa41648148bfb274a1d6c73089912012480a730cdf309364e943ad849d00a601440028bfb240e01f482c902927464e846ae8e61076e0e2c9d6805d04c54eb61db838b205206dc81e4e618ec61d6c23782d712324cac34193ab12ba26344b08e6100294eae005820f04b24ea639482aaa743001403e905927414e9e005925f1c6a0a6442f53a59be601f400290590e6e11bc5fd90291322402497353a3827a1a1c311534f8d0a18826f9c00500fa41643858df30eca1d4c3b68d6720522fec443936d269d4dd6590887d15994d3e39b92d396422c3458d8a3b15462c549588c9f8fe6327a6f9c70b000a01f482c902917f637cc7438755092e0144296903d111e4b4c9ba9202a5a71c2c7438919000a40a436c934f0d061cac969525fa4be002a969c98f24be46aa6f9c70b000a01f482c90291be61d9c24b8051207a4b4c58f53a1a0524e3e8048990a5f3002c12c81bb041a226a81ec3b7094640f2969c9d70ece125c296870b000a40a431088eb0d322384969885f23ae002c14c81baa4471a1491152b5900247ba6f9c00517f61c2c03e9059205211bc9c78781092e30fc028852d1be64be495a936da012017c9cf52f992324d7497c8f2326da41da9cfc797269a208a6f9c00500fa41648148bfb271e125c028852d112212fc9cf92b51be64d34804805b1d654e7e03e905920521e04385920d072a2fec9ae86850c4e0e1c3ce939d96222c5c6e88b1ca71f1c2c248900520560e2c1c69237903a46861298990a0b3149c1ed90050e160e2c1c6902b027e207412b825324a5001600280eb20b24c8c9895059800a2224002923701d6468482c46a180ca1a828d0c77113a2468440c5059800a48dc075905913a212648d0c5331146431699885b2a0b300143bb938f234203ac82c8005246e43142d69145271b229488b8281060d431627492370b664e6c91b848f000a13a42d980af00aa029c8d080eb271e43144458dd91c263a4a8d0c005246e17ec77b80eb25f646843b8938ca343001491b85fb1dee03ac97d91a1271b274499851a1800a03ac9c7846f0e6e1ddc8d08b0316422c6c51d938d14b1468691b848f000a17ec77b807d015e01549ce83612306244c8d08450a73b001491b85fb1dee02bc07592fb204213949c9c89d1e4548de00280eb09361d7c3b8938f0e6e11bc5818b21161a4c3458d40eb800a03ac91b889d23b54c4e44e88d481d700143b6870b271e48dc07585ad0c8e4b2e96d9117914a0c22075d237092a00143b5876d0ea61d949c79117272603ac965939b0b654b6e8f28b2081d7223407586030bd617ec98940eb911a))))) (q (q (q (ReplayFast.packedGroup 6 0x221c82c88870d0219cc2378737219a497265cccb921dd4336243875324c541662378737091a499a65cce17197228ca81ec38b052e11427d0c70b0916254e8b0895300a93d9e162845498e337ac70e4b8f846231c40f684690462221c35f8b8e9d4b2adc5658b0b13422b72118c1ed08d208c43104e6195162c745888aff15421eac81f4e359f8a43326aece3316390ff6545832f963a2c441978afe846307b4234801107fa08c43148ea12501099e9058ac8846307b423486bf163e1a14118888f04ce1de42428d5c84cf12349014231963e1a1434c81ed08d23a84006869500261afc1fe80110c5238740278267029e0144998807d08de1cdc71a82310eb64b9a118c80f093e165c73082c3055608bc1188207010e044430a8ea49cc3223c3bf4e3588de121c246935d26962c726fccaa11e322bca665cb09156a2b244d08ada87fb07b42348629026e0ff46658ea100fa2c7c34c800d111e454c3bc877b090601541e282bb11ba23941154dcf91b612248ad4ccb8916456c46d4c4fa2c20e2a1fec1ed08d218a409b86bf163e1a147508699001a4a244479279091a122c02a9203101e0ff25f1c24f0715275e1dc8953849e254a4acc73725d211bc994422b849e08ac14346bf9d423e6c9a6800c84b70b0435f41ed83da001412d895913ae188431292c1123235041c38889050201948fd93270eee485a536d21d17c5275e0f6931303da221c00281ed12b2096c742862900fa04244eb83871d4211bc39b8c4f24ce487433983950e6e1c2c3a9876d0ed6227444681bb242e222c452806505321a8c58d8a59164221fc969916108ae12540d392ad1b9e29b456b8f491429313e12d81ed171f11bc39b87650eb248524ebc88713ad256612d81ed000a042403e88db12b24b048a6891892b3221c7428ea108de1cdc4ac89d70716096400586831112499c3b58d7293af3a14395495988de1cdc3b2921284b707b400289d7171e2dc43108625230204f41c38281110e149c40c8513000a2564107825a92b3149c40c851300ba25643cc4b8f83da4c4c4eb8005132e2e3c03e80050212149c30f83db13a2458427485b302ba3ce25c7c07d000a07b4084876b132e4b0c293861f0726458412b88a31e7205745e449d7800a01f44eb8ddf2301256641189590ea627424ebc1ed110e01f40028d9913ae1cae814898e83db07b4002807d0e56313c0f6800500fa3664395800500fa2e3a627c9970a4e265c30f822d0726095c12e805502ba264499c92d0971f4b344ebc61f0719265e31483870f39262634d813f16be4b42395c1ed000a460412b8625027a1884289807d07162dc414089911c8e38d40054729859e217a35fc20105551a4e52a8b11163a2a845c78afe83db2c7c35f8693000a01f465a813d0e5607b43ba89d1167e002c407825904020b0c15541ed8e56001435f869303da042403e87370efe13943948c83196a04dc23792eb101e09641c5895d07c20ff615f83fc92bb203c47f93208e53001403e891904a6436c394472b800a32d409b813d0d7e003c34981ed021201f439b877909d213b4448872b0ce61a64342800b04b20e2c47383c51ece01540d6848f016e224c043811324a91cae48c825307160e541e2914b27391a4e0f6870b0d7e1a4c3b48b1f0e5300144eb87290d321a144709289274d1ca631089191a82094c03283228d27001435f870b03da042403e87290d26483c46d83c512321a0c340868725f11a4e385872b0ede1e0c48c86731d0a18a4750813700aa12544ae925f0d261a0c948495da2ca080444d86931d19246631086250a4e20e609b80548f0749a4129838b072a4e72395c7370f02124c248872b1d0a18a409b805504a60e2c1dc92468e571e04312813700aa094c1c583b912324cac9014729800a1afc38581ed021201f465a813d0e52188434c868511c2497c00588d504021e0424992028e5332d409b852700aa094c1c58395078a49a49ce46bf800a4b0474292cc83db07b4002807d0d7e1ca472346bf83da001441c888f1bf201f435f92cd0a4e187c1c6839304ee01540ae91ab03064c1a35fc00516e226420f6c00502121cdc35f872b0eb61d744e8849923ba40a402981ed0f06257446d83872411257635f8737021211bc588914b163a313c57f478388de26244b0898d12ba1b9c665472b8d7e0014084807d08de1cdc39591dd027a04fc44789910f061d8c9938997241e4bfa4cbc2050d06002c1078259046a4ea23c1d1dd026e11bc3c1848f00aa094c1c583c52296492c58b472b8d7e0014084849d09360f6c029876320523a8431081ed111e264410786832435083e92f820f00151afe002870b0d7e477424a813d027e04dc02a872b133a265a70cc3c511b5267612981ba932f017c70c46bf8eaa1d5c0228005112e1d443858109092e4b0c02890290c523a8431080b70ce6223c44a872b1cc2235446d920f0d7e2434363838706e6046c0dd8981133626747a489969cc3386434192029c331cac92f89909be72c0c51d912914b1367e5868ab915be29d46b8c9fb1439327e53a85ab85b235aa115c22b05550b5e9928a38845b097c1c94109800a01f4084822d0a6616b48a282d3a00a367c815422d845a228c08485b3014e16ac002822d05a601f416b9327110e222c6ec822d08de00140848bfb05a601f42d982d713a2) (q (ReplayFast.packedGroup 6 0x4240f68b6101e6192c55880050d0214cc03e92c3092e160c233862b027a0f145b38211a4960e2a084c0f31562001434081ed0a6601f439b821109d21394243876f021234a46f490cf0ce137a6326925500a934a6923920322c2193402a89011126348c1c5837704e61142108cab1000a1a040f685330c5a4b0c315815500aa4c7c69440f395621c2c002868103da14cc03e80f30eda1dac76992c30022119c446862b02aa04f402a931f21e208441e2889d1d35254e74c8d9e8423055400880b70cd6011439b86711116021c6f4916112a600342ac855b0d921b3c089920b04220ab491392b1106543c680280d69bd34b3c3169227243a37a2079cab10e16001434081ed0a6601f40798b610cae192c1e28e9b123e254c8a684d709ca495433590f11f43121c67c8fa0a29b4b0c24b8583263e119c335862b0ab204f400640f383da14cc03e80f300aa433e09b8ffc81e72ac434081ed00fa03cc26b84e524aa19ac86790f1a4221562867c07d03da2ac4079848724aa4874084804f000a4d7438586810a6618b467c8b1d1bd2254c7d0ceb3027a08c402d40f380fa07b434080050a66013c33892c3092e2ac43c0931f0cd63cc409e8fa10022119c079862d219d3e86233804f0a6645847d082c7001a156436686cf08a9433e90e935d163a37a646288c1219e2c541d693189563001434081ed0a6601f43b287690ece2c7c96184970026119c4498ffd2502085c0aa813d001a015440782bf1bd103ce385900520564a6480380b3021603cc8784a519ac61c942548ab08f0715d47a540058f06221c002481983ba0c22002c7830d0207b4528888b10321944329846f0e6e4534002801108d21214315814100c64e7c919514d83da2944328807d08de1cdc909926694a31e0c0f68647103219448a286810a6618b403e876b091a160c002810924aa4874798861d027a222c9138a51229a21fc127921aa29b19ac25f8559235520663c181ed0eca19442378737242a1e0c3b2877113a21a0431581ed0a66206432891450c5a01f45978b4f269a4c7c401884104ee00340b9920b1642483c8a6478383da1944299807d08de1cdc8ad87830ef2121400291a125b91e0e3c181ed22b6194493e927925132004597525d88de1cdc92e5281901a23cc4288558a4fb01f40f6853322b619448a2846f0e6e00147fe861d24bb4c7c97351a1a28a468498f515b83da1944246810924d201f400291450a6618b47fe813f0c3a4c7c4c8825307160e5458e8cf51621345637687228f0707b4328807d08de1cdc8ad87830ef21214002921325b9263610093428f07456c0f686470ca245142d386810c5a01f4237873709261234002810924d249543c18f31027e00544c69209249a314c68a5255a4224c7a925c24f262d48de98f8e20a41300d401885cea34318747fe515b83da194490492e9228a18b42378737234248dc710846925d24c7c8ad523783da1944904807d08de1cdc00292e72427451412b9212a34307b4328920925d2191c8a2868100fa11bc39b91a108d21214315877f1c420b2c5a78db704ee4cda8d0c1ed228a14cc03e800522c20e341c5813f234148260f686510c5a01f42468005021249a49049213243a2c7490dcc5f0715484e8a2879d242318747985209891a4514299825308163ff24acc7650ee2127a340c681111625628b2cb0d14762c549478a74953b45841c749598d02221c34081ed0c3614cc03e895916c2192c3288a9d093e1ddc79892a9113a000a526cd53148a220452650db920e30ca54ec1ed12b2194434086730ea61dac931495992b21a040f68533153a48243509165093e1d7c98890daa2cb1a044449164a41f21ec581520b88aa22ac2275165a41207b48a29165090a2a744ac862d1c26482c9138b151a662c0a8b2c1ed0c3601f48b2520b83da1864597879b04ae0012904ca9d03da1864237873725f6191c5c79207269a388254ec9590d0207b430c8753153a384c3cb90db03da186c03e848d228a45967988004953b1a043b5875303da19cc323926292b31a0444381ed0d021d942998771093e19448a285ad08de1cdc4ac938d242525660f686810eca14cc3b8849f0c8e19448a285ad0ee620645a7825704ea4b2a35cca79144a2abc52f89bb15211a068b281ed0d721a0454e864b12b219cc316846f0e6e2e042438af315922c5c6628ab4a1e7186c7fe4b83878a2e0a54ecb1f03da1ae43258b610d021a6434d88f72512003440790f28d7325648b286b924062a7434a8b1e953b07b429989590d724594340867308de1cdc58e9209093e2bfc3ad8a9ca413121c3a892908d7307b431689590d72459469446b992b2459423787370d721a149ae8e208d731a045c781ed0d721adc299864d00aa0afc42f82a322ca1a1490e895926ba18b4385828718be2c724acd16503da1944340848d12b147ee58e8b111a662bfa8b2c68103da18647cc934d22ca00328fbd191164618b423791fea32349f456451658d362c7a8adcb1d229b2a3c5e28aa28d0307b430d853300fa3ff4002423184a60e4a0f6c1ed08d208c498986810c41416605989ca971f1a0c343800c8d0308c4443868103da11a45c786bf0462416486d50ef94ce18ec53050db88de1cdc44493751ae61dac710505983da11a435f9058a19b0edc1b0903c8d0307b423486bf0462) (ReplayFast.packedGroup 6 0x2f3e29585370c4121563168c528e53188427e87888adf451431242d5826e0f82134c269163e042438a856f03b60b54206840f0e5221469688b708e531b5475942d582121c542b781db03c609a43b38b1f0e5240141db82d510a214e442a88e10c492156802850503b604fc09e838710a90b5658f8bcf07260b542928628979f04fc09e83870daa21564498769042e3acc407805d0556142442a8f148e5308ac1c5813f026e098c36a805500ba14242368891098115be084871504d21da458f89bd0e5207942b78bcf11fe084409b88e307252f3e0f2800f137a2f3c20683fb070a487c167911f101a151442f4bcf836a0e4c09b813d0422256400586991cc9256640782c5055515be913856e8e531da44de8b1f0502076481b86d5243e0e2a36ac959167d0bf6005826284d31d9c3b48b1f02121c543948bcf03c6076c8a28e0f06060bf413488e30726224c44880870daa2c2455a8a711592352c7c48a1884d30e1c47082689c1f08ac09f861d1122238c1c5826300ca0174260846c979f23fc47e8769137a2f3c8a28e0f244f238c1c54bcf8ed20a0447190808e53042438a862d0ed22c7c58e8b11179e078c0ed91450e524d741ca8cf4a2d7203442f4bcf8ed22c7c4de8bcf03ca451477c916a9ccb20344794bcf8ed226f458f827b050239945e79081206e487e206840f1d651ca611581370c360154297921f081a0fec4768728a43f0e2c479880f04c545ae2b781611c1e01541fd852f0726257430d813d22d623ca2b7c391071604dc20683fb24b20154167880d0ade217a732c769137a2c7c13d828103b2160c81b9081081a103c4c8800d101a143c42f85471cc9486e1408b7b24aa36fa90ac769107a484e4de8798885b10b446a521187260aac09e800aa41f2fec0f18b60a41740141c652018a2a11b43cb8555273d47de804825f0376144c3cc82a71045468631688c0a2b745142db514d8c4a188409b850900a9433e09f8b711e620e3431591451df2058429486709fa316dc7e885aea1873be48064b37966e017a85fc1090e2942ee1dc8daf1339403636f84ef0db907b64de81ed03c93e861af91d09eb333745504f07900a3d6277cc64924a137a628988030f2d376e1fb8f669b6f191c2d74d698b5e16dc05686149a6b003c09f8b71014e09a43278d2983c640aa688c1e30e292e6e798914496cf0a048a249598a1e017a340c50f0019160e02990be85ab35ec8eb42698c5614a4802822b871a0e44150826284230a041f041ed85020e3a084c00511124d5400240eb801a04f4315407d8d6a2bca002c07d110e042403e90db0d0200140f6853301d6127c24e877712b20f6c315864b0cae2d84009801108de1cdc108814100c601849cf82d504d24aa40df8287037a2c0c1158881159908ae5818b050e0508460f6807d021234445b0407d800a03ac0f681090c9618b4237807d11224644900407d800a03ac1ed81ed0a661a04084865700fa192c77c849f09d24bb48fb407d800a03ac1ed81ed0a66127434081090c562d8492b8ef900fa0f1498f813d04221dec3358559001a0aec1154211800a03ac1ed81ed0a66127434081090c5604f45b083c524ae3be403e88d7107a0842084c109110e160c00281ed0a6603ac0848959240e127400883db0d0211bc39b90ad0c5619340a08063273e38822c1c00503da14cc075920707b61a042378737215a193491b80548213001407581ed0a661274008849f09d2495c1ed868108de1cdc856862b0c9a160c084814102e61b8447e8e068c1b203c479458383da14cc00280eb093a1a04856864d07b618ac008849f09d2495c23781090282018c0b986e1250e36dc9cf4109800a07b429980eb07b61a04856864d24ba0152079caa1075a2952075c109110e07b42c1864b000a03cc07586810212195c234862b0a66256486d876d0022050403082d50026018c5b0870b273e09a414381bf2551160e084888703da14cc340800501e603ac2348487021225643b6801100fa18ac0aa814100aa19c40318173272e244c89b88af08a609f422b42399146227489b4109963e07b40848b6101e603ac11c8b2f169e09dc5b34239963e224c07980eb090e01f40f6862d0d02001408486570c9611a431590bb002205040b988911f5e160c3c0860d00c2018c5b080130e1609a441088f311a2483414380b70472044c6a58a8b154229c450c8a5515630f9469a45839646121c306801108de1da447b8045000602dc0898b9a89cb011490f44d79e0e0152084c0f301d611a400880050d0207b4299862d00fa18ac0aa814100aa19c4031806102e604242c184e5169e09dc13984d71202115226bd35d09ad13969ae8b13104223cc48084e48b0703cc07581091122121c3b4928911264b22084c0f301d611a4340862b002207b40aa814100c600149ae862d02124e7c86144e59ad22c72084c0f301d611a4340862b002207b40aa814102e60014299805526ba121c233870b0c5a01f40848ddb165e2d3c420827708aa135e58e937915150426315815502820184031935d0c5a11bc41292730a660554338805521764d7431685cf0d961b242f88f0510be403458e827d06163b2a079c0f3110e07b403e810916c245fc03e81ed02122d84798861d01e6160c08484e509ae07b45b083c50d0214cc03e8b67071615641278fa08b07))) (q (ReplayFast.packedGroup 6 0x2c7447f889115b62cb48e48d4f112629c416286730dca1cdc9538b110f561c143ba8a3703f2159c3918a551aba0e542289061066a28644ec85bc8e0b2b6c55a924d05c22c2457f86e525d22c7445b84a910f2164c58889f51362336438287fb16fa171a953cb1f11fe203c16289cf2842378499e92b4a3931b948e44b2da54e2c7457f84a7163e101420191f11a9e506ca1d8b110f5610045388b090dca1cdc51b81f90ace295459691f10efe15cc58f88ff287620346a7855927861a04282885f0fda2e341418323258e017a953cb1d15fe129c58f8405080647c46a7941b28762c443d58a8b116e4ba43ba92a72342505a953d2a7255550ee6f08de8894f2c749748a8b16122bfc3728b1f11222b6c2538ac90b1222dca1bc8930e532cc453844a7963e129c47e868515162c7445b8aff0c8e2ed493994370c422c444e887ab0e521fc4479943982fa505a253caf315162c74550839d116e4ba4253912d1591129e5458b1d15420e7457f8c77094d472639b88f30fe2224c604872114e22ad40fc8775146d129e5798aa115162bfc58489f513b626c458f8737162250e44488adb286e19cc4498a71137628dc3ba8ab5249a12a462b8edf0e0a171c71f859503f62df449391c9094d50de4008a8b163a2a841ce88b711e6506c1f188931bc21e645388249286d50e658f8b11108e2a2c58e8aa1073a22dc75a8249112629c41f2943785c20df2a1ac62d261150ce4488b1ea8632c7c47f8403058a508422884551c72040c2db542f801600344b0542ba8562ab25cdc61b173550b63429406a8572be45608cb315a510560318065101a10544795429a63a003464353bd8d0a4034312814f2779509e4488b22a84b1a143269423834a1b7aa10cb1f11223f1c2db85b309d218543bf81a1283f0da422b541b8ca6506aa0ec40d1c8e01727c7d3151f1d506e312813128334aaca0bc62504ca16da754cea90d3215fa88ac05100a64ad2754c80111e644546f48ea8a82b50545b08c828d7f145435f5415809e200489582771909133e02784cea47348e402a495988062562a09c4050d3623caa08c61109e541be055906e82cf059c6534ee58ff220a47728b32a81f2d3c4c7540d81222d22a05c65111b223541e181bf0a6a14aca04d3310b6d501e3258d7ea8071b94a0154059686195c5ae88d8a8072e745a486fca80316cc9fe85ae926f24dc4ba53ff9b9a16ca9fecdcd23b94fee85a85810a961e5a9fcc257206d4fde32a915d11ad06e614f81b904354fd609f805ea7e718042d753f18caa23529f7c91f11b14fb60558ef6a7d71f5402382bb22561e742a888229bdf04dc6f791eaa7d3141428484c2a7cf236c94980a916854f961f19010a7c716042795111a222443a9f0c9bf25f14f7e8a285aea36f08048db53dd84be06ea9edc15702b20c1a9ecc6490aee1b629ebc60120414f562b38a3aa7a71f249a153d183ce06dc99b53cf9212322a9e6c25303ae46129e5c64b27964d2e424934b17d54f2e32588d4a793159c5844e8f830a3a3a983d30707194f1e150838ca78b09dc5ac53c18a0a4f0429c50e3858a201487147298c8e2bfc58486e50e514f0e42082c5059647c402a85050ab14f0641a8558a3b31944625904f11aa2fac69f815323b14efe36081a722d14ef62be900d0db205cc30381a8a77706f45cf53b982a618929dbc1370c4927ce00689f2a76b37844028e4ca76745841fb8454a763003c059423d86ba077411e4eb98ca216ba4f7ce47236a26443e58de10a2a451475c406980de01a44f784a909a14ebe1b18a18a75b11dc4398474a7570b249d552d18af64b429d5c35d0792245422853a99f2e2a2a9d3c479189931ce2cf859d012e31ca992c7cb2649102e205862aa74b0efc98553a183ba48329cecde9273a002a8d1c01323454e764028328a727074412a8286a71f0da40d38458a6f314544df5359950a4d3e5e28a9aa697056436f53438a1a402299cc15f00a943b686790ed00114cde8f5850d0f394cae28a8de91e0e03aa994c1370c5547ae8f58054a59715ec9655325877e0b2412b81dd050d4c860df88d8a63340fc55053179df24602989d1f1027a3cc42b751b59c8e46d44c8530fa01236642869160a60f0fdc1fc91f0a5ff2e24538440ba012102a97cd145230148e68a284cf015e48e2976d16125994bae80292cca5cf1f242868579091e193c29c4de38012378a29ec53d0e3d4b7630e8390a5a706fc46d52cd871a0e2c09b92cca5a31f2408492caa18701540d290c2a033460c1fa901907164b3612b8054a5971f2428686490a714b265b09180a55b143429c4db78bf236da838c27520e1052e322814b11894a8623d87bd0df94a4648a9289834e308a943c90911b94a060b9927d829e06a293cc5b70c023732939c6471fcd463e029918ea4cf1434921525d971228ea92bc0a70b6d494692881e316c236fa92ac4230e3d494614087cd03b606fc286886ea4972d8446d52478d0e1892790c35d1e4148de28a9201207648ce31581551c35489e3008b2a9e4307847908714a3a317445918b2b13b1456e38487cf20012666054830c93031bbc38f497f82aa18aa497c341063915ae4cc91d11301133e057915a82db24bc4bf84ce82d305b40b480ec899f133c268851d0ad5447e323936e9ccb1c1c00245ab8b5629c2707c3b9168d) (q (ReplayFast.packedGroup 6 0x143bd8d7f27522d0c467813513221a5c0a881d306151a5e58f84370f422a8454593c3112629c49af8ac916122bfc4fa89db0e6e2954945889115b62c8c1cb82e123221b945a4869723bd2d268c88c9101222d229d4d3351a4e47c25a4d19127511a5e2cd82f4874346445a4423b886e2d843ea8e930c5a2a8458f935f159246449e18aff151600144fa89db0d2e0e8428a89911126224403c8a7104762b6c5918a55072e2d26648809728322d2466a5419a32232629d4cc91012e500a11dcb1f26be4f0c3bc877b112208ea91cc403080a47c221bcaff000a2c5c58e87b3151622dc97487790ef62c7c1c286250c42143481f8aa12752295491c8ac9192a2bcc48088f3282610da91cd18306ba506491c840502e609a29d4caff000a2c5c58e87b327510e1657f8005162e2c743d98a8b116e0e12a10cc8d15b5506e5b088cd1a212f462db84cf135a2f4446d4f8d83c23e32a0ac651282d504647d835d17e54a5603192948a1f018c008850f028218aa9f0c893163d4f366df86250502054c02a53c38c9623e46bf5279a4f216ba9dec8df22214e1647d8d808477444458f8b610caa195c46688d103ba0424749938500c6160480e89c100b60c2c182809f047650429c2c1dd267a3454004920c8d2f35fc5b086570d2e351a9afc6510c4a506481d8621026214345a19334886f18948068265086210dc18352fd8aaa1544236805e9043018c0308820a58f191c4f751699c361e3c3269168a5571c547df81e30f3a143486152339df2189290fc8150a26345490acef90c41380640a8e00823f3be408f8620a2d304c431146118c2245a28dad03b0b06145481d92332345452683f91450ade16dc310850d103941fe0ef8e8a89df37e427794169a4f0ca47ce805c93871bb469344ef9bf23a8c31284ef09be270a6fcc653228a386c8a48e8a938704c470d89c3255a4cd268ac513137d2da628989d487bb2d6413b83dc94a305dc0c08118908f0d7497e483d8f6641fa216c50d16d10e1697491a084d30b1c2274005963e00143b38b09156a29441c286730d2a1a141348adb249a34521c2cb1f000a2944216883d070a487c21688010f8a46d21c2c0050ece2ad45848b1f11222b6c254889314e21da451b838516221bb4111483d963e10b4423883d1bf24aac8dacb5526561e648f8825f222937e64238b1f085a37a49554a51800a1d9c55a8b09163e294434a8adb09521a1434d86990ed228dc4708ea916221bb444992149a2b32cc5644a51951600143b48a3716122c7c5288faf2709294654580050ece2ad43b48a371612399458f87371bf2224456d84a91a2a224c53881f91baa2a8495391f128261fc44008a509a2b2034479889312fe29c458881f91a2937e68da935d163a2b245458b1f11fa23fc6fc4dd59baa2c2295ac8f723b14a9e407840311e546d65848b1f000a39948da8b110dda1d9c55a8769146e224456d8893095248561118a70a36b1d9c40087c512fe1c544798891242a23f48da4269963e1a1434a842d0ece1da473292a704d21f6c3f3914517b216dc0558614885b1f5c216521f84d21f6441a8cf9243e23ca955c84704d1445620790cf00b510b647b842c9e0b1f6c3f381370add3aa640087c5222a3aa43cc832926be3c144ae8260a54f1a1434a88010f8a1e644e78d6913a547fe31286df239305cc0a7931ca36b078c8a28d68a367141402a50e18a5218aa4bfc8010f8a25fa4f7c6250b6e05f4132497fa482129e3cc8fbf0e29001658f84a7000a102e47b9153045f2d843ef8fee800b129c57f8b1f163a08bc3428d4f081a27bc588800511fe0b144bf8b9b2842102c1db8ccf2365102e58f822f1a9e001416288ff15fe2c7434284a713de2c44206897f1736508452a840b1c1e1fb429a852b0b6e16bc8148021020a042c22b440b963e129c1178d4f081a001457f8b1d0d0a27bc588897f17361eac459810928620e546e04005963e129c1178d4f13de2c44206869515b61a1458e8aff0d2625fc449840b000a14d43f6900517c525fe4bf8af2a11f2ce452a49ef9e0e378409b8b5e9313353c407840d13de2e6c4c4422f894e2bfc5848b1f045e23fc1fd889123922b6a117cb1f094e224c58e8b0915fe08bc4488d4b219e472442388fd107a042457991b51622102c4bfd0dd1591102e5888af3154229c458e8aff21c21a4c2db8d6923a2489c0458775143227f4847422f963e129c58e92e916122bfc372840d081e47c4406840b045e2b241c28b110f5622cc39b86fd118211e4316863b156a4ef457943858a2650ec4bf8b40845f2c7c206840f23e235745888b1f081a103c8f88b1d15fe43845b886250c421b5409b83850712141402a869303ae0c8c4ce822f060946164598a5501e637026aec51327c1341686e8b1088172c7c2538b1d15fe2c24206840f23e2211c2058b110f5643845b886250c421b5409b83850712141402a9185279a074452a8cd98ace28da205c5132656102a253cb1f094e23dc4488adb23b22b242c4919115162c2457f86e5112629c41708705162222ec43c4b2d96121b9456d8ac90b122a2c17089f513b626c48ff85431a091c163e39414894f2a2c5848aff0dca2c7c9748b1d116e224456d84a7112629c41708c8d1591129e58f84a711fe224456d8aff16122cb48e4868515162c7c2538b0915fe) (ReplayFast.packedGroup 6 0xc1413d845108b205dc0d553878fe62c5291ed07f0efa03fc91e8109091e1fbc14188a5200148f683f911b01fe1df42ff9237244e16bc2da80430c9e451405388a5247a0c14800827727f648043ce84f30a26130a91ec28303ae48044c752378c8e35ce2fd85ae894f37e42534c51a3064f6c22944a7894e03fc628876b1cca41fc6b9876b114a2274451918f1df218848adc6d90a8a149405844a781fe222c83f84a718a1368653e923d1b41129e07f888d0eda1dac0228e65114a228c91b918f22b61c540ed886f0a261434253805500c201749ed80a3026a408c955c0df0111129e41184a6a18711e455c4c8784f609f41854c5181fe4dc46fc8b0318a203fc39b8c870eee38869038acd157211e47104c87a0fe314495580ff0e6e1df49c18ff70c0a244c1b093d92186460c027938d060a09ec228845925c2069c0cf80b304ca00446435383911a03fa628c0ff255e03fc443907f01fe4e0c3bb92070e6e1b9458d87b3159a314455c53858a1a1924310538381fe221c07f92ab20fe1df49cb860512260d849ec90c323060c140eb8275050609ec5a787990f3a114422c898f0552144c0cf8008a6f740fc55152aba55603fc9b8c88716414c66004942ea18f481c8638b02a55703fc95592c7910e2a3a955c0ff25564abe4438b02a55703fc83f9207110e431e45b8b1b159a431c57b507f81fe221c83f8b0c946328c4542507f81fe221c3b887730eca1cdc83f4f9191163e4456f525593fa2dba757c0ad06ce180c75752319aaa21e290fca29152a291c1a182db197d47f648787710ee601141b681a70c120464370902303024dc28efc3471a6d45a60d386090232408c0c08452a2934eec182512f836a00ca88dc88b01fd41fe4458adf15723e464468eff895231d26fcc88701fd36869578a5a96931f3446a4b2d84f60a0422a408f85c21b942c486fd08f611cc38f87211b3a12b40fe8b7d011e2cca34bc6511afd18463f093f089df4b1c47943a1867229520b2c589286d03fe58f8737000a059407f8b17162213bc3b783a11569147e480931889df28dc00280ff163e1cdc5888b09162e224c7c84437818624ba1d0c891070b47f458442ed9516224c6ea423b85b62214a1040ff82ca39945458b09163e03fc7d78aa104764e0c51b423b8f9a1c5483f81d516c221bc28693cc81ff05947328b1f01fe40ec5a086250c42143411d881723e204ec0988384847700141768781163e03fc310850d0c4a2d0481d823b163a059473293a90e12386c2778131026a2b248f8840311e624045798e350c76106a176cb1f01fe18842868625168240ec11d81651cca0bb440b91f1026241fc02a42ed8a1a4ea470d8793026204d48f889910806096a07fc23b163a05947328a8b000a2c7c07f8815102e47c41768781146e22441d08901112645a453892ab0e2a29540de833917490e865458b1d102a205c8f88405146e0e8431690b70b0646d428f84c30c22066c984835f11be115a1d0d1451d1606f4140827b03c629545d28335068e113c0cd8a1881ff08ec0b28e65000a2c7c2168df905da1e04a1983a1086e47c44f184052826240485b8671236a05840ad81550986113c0c3861101f603fc27944379bf210b4316840311e6240485b8671236a05840af84c30c2244bc20dd30916390e86289921f24610bb60b28e650c5a08ec58e8f21261108ee0b28e65163e08ec40a881723e20bb481d86250c4204ec098850d070b264402a81d91d1508ee5508b1d02ca39945458b1f047645249ae82ed20762d0431286210a1a40fc3d093a885db0594732823b22924dea11dd387163d059658480050476106c57f823b16222a2c45d816516121b9458f88fb11263a0c4488a7123225064564423b82ca2c7c9c28165163e08ec40a881723e22bfc002877b15162c5c58e92e9116e1ecc1c2903b0c4a188409d81310a1a1e3c4c88055058e36849c94165800a059458b8a8b15fe2c443d188bb161250f458f800502ca2c5c545877b154210dc57f8b1111762c24372865116c2464456494310e6e001458b8a8b1542059421b8651232218b458f93c315fe2d2452a416585da08ec58f93bd02c906ce81d911b0c49059611d8b1f05da50cc5848005162e2b6c5458aa114aa0e5c16d8aff102e20548f881650fe21b944fa89b10e6e0e8481d8625027626440d9889314e24a2c1f286971dfe49521d0cadb15162a8452a839705b62bfc4fa89db0c5a19443258ac91646224c538928b07ca1a5c1d0442787ca109a176caa115fe00145458b17163a4ba484a423b96122bfc002877b162e2c7c39b823b16221e8c8ef9441278623ec4498e83112223cca138a7123222b2456d83e31afe50443168a55165a2e741768c90a8832c2420dcb1d15fe2c5c58887f308362e463168b910c41106e58b8b1125d2106aa1fc0972819477e0028a8b162e08ec57f8b110f462c2445d91df287b233c31051df963e001458b8a8b0ef608ec550843715fe2c4458488bb0dca19445b091df23222b24a18c3d303ba4c6c538889128330b84a10535f95420f949c051df95fe29544418b1f0e6e001458b8a8b04762a8421b93c30c5a19445a4c89314e24a2c1f2889116462cb2467c4fd138510de57f8b110f462c74974903e84772c7c21b938504751a5e062831a84772c7c11d86210a1a10dc3128b412076)))) (q (q (ReplayFast.packedGroup 6 0x221c547888724fb2bdc5668e9d14b143a630590e89f532bdc9588c949f1f24447d582cd09c6218a75dc60b20e530a680686210c4a4b0c614870f1cde1f9c4308deb0552209260bc911059a0dac80686210c4a30a46ca8d4108b21c3c0a987e69427284c9b84ab1a8ae290253bc60914ed284e44680ff068e284c443945d1cd52a6e30483671161284e4468a12952f2b3460b8a1c9427221c9678a97068e284c5478adf14b203fc5668c17270a024c7358a1d1f1e1e84387871103aa077c77c805510de18940d192c31b72021c6da4a139426221c967936694d71b7c93e862294274b3c54b8347111a284a520c7c50e1e1c449618eba942703fc4438f19121e35545588a41150a2b0c54d8a4f14d64c5477d83371ef6284c05d82f50116517ca244ab19aaa2aec53e8a63152a291c98a83e51df60cdc50586091f5229de1b788b094833554a0d94491b72021ca2f8ab114ee2a4c5028a5d14824c547a7c33b1e9d517e487860911620dbc0228113034606743f381410e1e00449618c3d0c415126312862b1df24b0c3ed870ea8371f14a2b93850e1e1c4424b89bd169d4d66a0d833f13fd2ac66aa8d65151e4c545589359147a3bec50053598b123a7c6b58a14956329145308ab114113c6648786050afa22c437086d920be068c77c8b950fce09ec4314a97952e4dc2765c39728912a5e54b8ac326b621f49ac4a97910e2a3c07f8ecb111a0d1c78c8a9728bb0d9489c4f19910e3c64566545b8f8a1c3c38892c303c6076c4375459813e0c1a765c887159a2bdc9678ecaa8af1f14a2ac70f0e224b0c0ef81d510dd305e64d8c171f2d514e0f0907680f7162443c8c910b8a1bbc378807b16fa249c39287f916655146961944fa69a3efc3ce4f1990fa3c62765c63b1d950d1e1a39370a887243c30288b12886417a1a3c88b255e4b1c1a394309cd3244c3048e68868f22341a354418d9a510427d544d8c4218941ed80870c0a010466686d709f5512e45b8878a8930b6c77d5447910e39aaa22c3db09e211ac2a684c29e7f175479f5443921e15f461186d9021a2e84a20c4f908ce4bea82fc90f0afa1b8436c815b1df206a4031806120be50be43188610f9620921a3d207116e1b94443942e85f70d1c17d4dcb859a091412381b5228207ac22c82831b9550de1668245048e06d410d82a7054a21843698456a863221c586542f9d32509e5988a749d3f0f9474f541b866e0cec5024e9f85c23a7aa0cc34505e936461ce8d90a823287431d8c58a80f26ec51d53f18e7631329bfc63b26fd43ae14080549e7f1b9423c873b1e7e3bac37e87f121d54f8e3d08858a79f2c849e5c63b15994e0e48880ff06c2222c45886250c424f2c9a591830a1a14ac2929382a797183c9a783072306143429585792707141442c8863053a20929a7c08502a202ca9a5c307020a09940be8452a5e7108c2e052db85b63152956cb79060d327664e8ab8a2372a149a78b0a9e333c64551500d949640343384a4b8a6e292a806c16102b611627dbcde10ce2292e2978862941f283c5254bcf898613d2517c3cb1f6d129e3a18a2e81ff03fc25386271a72194445485b30c4a16bc0a8810916864e6a507cad1194a283a313c0ff110e189a5c3c65516c206fc14188d68c4f03fc2538627170e24143258c8b11aa4ee44d64b87894e03fc3138afd8eda4aa444e877c94a7506c3bece9b0c2206fa313c0ff094e2f3c3be89050c96322c46a934b050a28d46ba83d70fd2054c0ac86270dbe144c80680b0946b322c3258b8717611df607f888b01fe1cdc3be87770ee62c348578b1a8efb4e0c5e784a701fe1df43b88a351606294c8868e6a946b28d45834a5394b228ec64b8b14946b2f3c25380ff0efa1dc45448afd14a628d42b389c70f42436c54f477d894e03fc3be890322364f2c9e7511b979e4aa283fcab91d3234325e7c4a701fe1cdc5e792ad20fe1ddc88d90af16194ab607f92ad094d2f3e482864b191623545e781bea15f2c0c7398adf15722b348578af6a55b3d5458d51e5920a501a8b6d2ad25a541fe07f84a720fe4e0c7358bf39eaa241c1b08bf2a0ff03fc253910d272d3d564818c0b16c245ba6fcd16d11b1129e07f8887094d36860488f54894f2c3407f8887223603fc6fc876d1cca129c6d0923725b5368659084a701fe37e43b6876b008a41fc8f293831b4244dc7354da19aaa29646d092f3159936866d08a78a26f244c30481a706da44dc0319022a5e70e8c9794df99bf22c84253907f151e2c0c58d87b327bf3e5c52c53d586862e929decb030f664f52710ce2116054eee152821aa09b019c128804720994d1e29b87ee9747072c04a8ba2a52f29648c7cacd15be20666528a1c85af452c58082d71739129e07f888701fe20643b69383094e3fde1b08e6a894f206473284a701fe228c8c793de91e3078c8998714903303fc44380ff1fee1ddc253907f0e6e20644458b0516362ae456f93871811206607f83650eee41fc40c89d1264e042431084890fde16b4899481981fe1ddc445836520fe133c9dd8819131e074c8b888a30b5e193c8a2918320024d1c94b88f107b9206692b80a7103245129ddc9c10a1e13027fbc0ff110e3fda9d4d389150548f601a805f27c53fde25380ff20fe1df42ff8737247a1f9408484cf246e489c2d7864f228a3fdc1b09183113a) (q (ReplayFast.packedGroup 6 0x485e3a0928ea39b0d8c8e64c43a3b6310a623c909181635dc8b7468d921a1a346238bb0a3e70c6c06380c523e516361a2858c9f632f1c7d841678ba6059a035c06b25e531ce4428c729dd7222490b406f8baa3baa01ec06f00794d0644194029e7f220479f4dcb922a372a754d1e51d5137be6f78054a1db04fc87644638c024d02016c02d08c54d2e1af934aa7db2214648523d803e48f29dfc04f262d3e767008f9c83d338ac0f446cb8d965102999c6c5277d49e63289278a3fb47f4734514f9166453a81ec3f7207937969998eb891a7234c6f250d98f26436286bc91121ad44fe029913e96af097c5ab4efb910a3bea871c6c721c543361fb90cca54321ec9504e539102394a169c05305a54e6e2d6939aa56f165c95b41f78dda07da7d1c5e11f454f0e2fe93eca76b2404a12506f8ca641ba9acc04f2769434e40b941c847b0b1c11e404d85b60132600c8b7180134f62ec8d3c9f9315f4869443f887e3f22011c90d00454a9e2109358a51b23fc95351078d0a4f0a344c68b0d11428e03291069f9b11a47e64ff3850a3fca84cc67d194e2c7c06393808527150c4fa89db136206f40e281cb039a28dc49d8939059a248c75584ab14321c8c38f85c501820a4a755c369213134de773847e8d571aac214497b8f9a1c421a3d0a3068e03ec59180ff16122b245798adb14aa2a8458f888505b60e5c946940d1d5634dc372897b15fd3aae4428eaaa81b29549f5c89325154bce0c686ab25e54ee633e8da5831a1ac269bc785072e0b6c56488850c2e11944bdc7cd1b49119658b839705b62b244428adb161227d44ed89b1164a2bfc232809105e911961cb82db110a162417a8d37039a0714a0684650f6a500a232c93912f6119449145018fee2cca232c4ab08ca150c280434781f62a2c07d8ac915e60d1c52a50a381f6428c9dc8705163d4ee607d928d15154e0e3fe81fd1ac54a3694680fb14aa22145848b110dda22ec94bc2db28414a3607d8ac8a14703ec54580fb26ba2b248518af2a3cb1f146f450a3868e295c31d928c868f3a7458e40fb868e479444580fa9b37366c0df4a058f9a1c3ca28871081f7221c50280fb068e03fc91090a325522e1c07f8347140a428c954911101f6221c94b836727162d8446888cd060e0c1404f827503ae503a954c7cd24a21c4294bc887143a0d1c5028adf221a22345519297151d428e4438347140a443407d80ff2552428c82693830f9a51529c1c88701f603fc1a38a05221a4aa4851904d24422e1a826d04d0f9a1c3c388849103be2d849e6504d86de182c44680411b5644349c586550cae2d8446888cd27d64e4c9fd904d09f60f6c3ce4a0591162234502532395be3cd65868b1516363f4c55c4a05910e4c8c1a38a05120a241c07d80ff1e6a4e0a9c5c60b0c4242d4a224f35961a2a3c5518b1b14ea4e2c79a5165961a45943a08a3aa7170d9c4dd913914753cd65868b150dda2b3456f8b0320fa220439c87a30dfa42bc66d846f0c16010479a5383910e355493d8adf159a2c3458a8a590dda4dc64428c8ca647222c4468347140a221c483931595be4ac65478a1d15464a5e74f8a74a4d714ac3f4523391023242912c1e30e2142c62a684f8a1472b345478a59110a3b2e50e8a591d962a8a502c88d068e35fc1a380ff0caa195c50289ad18292e1e58d8acd16062b7c5868af721622ae2502c3470caa03ec4438a05170e06fc91a8bf3161a2a3c9c5907d96061ce48b24a05910e222c526927b24d503ee443834701fe240c5028a03111a1f1c48188d7209e2d8413b8b4f0c96428c445827d1bf6130c42d880505024c8c83e8dab0c16086445884f701f6041c3ce81bb0c3a022400f507d9206413c7aa888b200718b494b4a05868e240c502864b191623549dc8bea940b22341a38f551206221c07f8a052006428c501888b149a2c146aa927b20fa29ec6468a7ca147195432b8b6117d6235c13e8a12a0fb29346d58056940b222c5024a1390c637ec2bf4a05868e3d546aa88871872240c07f8a8f1d2e280c61c8f551206400c32b8b6117d6235c13e82811426216c6fd8825054e08fc19a8a04a007240c6bf4a13949a015a502ca4d140a298452e8a3d14020e5c77d4a05949a284c83e9003152a3424502507d948e2dbc4ff5003960a400c1cb8efb1415400e8518a1511763232509cabb262a2912501c6110fae30521a3c88b068d15ae49781e1048e090c160821a868f0d1c07f8a1314060d842b589131cd222c430290032306192431092c30a561c3a801c305060e078c9a792328ad7221c590888715be22342b54df7957648146fb4c7b8b2a31ea497c1db200515ae07f83471426280c1b088871aca41f42108b0d151e4dd457b8acd163629d431d8fa9125e287491291b51aca4df446083950f420c1c182870f013e078c0ed84910ad548961708acd15ee18ec91089f913c226dc5869225157219ec33e873f095201ea497c2e1018644e451d81f9125d41f607f83471426280c1b08887270628bc3f38671147f14cc3874a03911a280a21ec43d0489280e9678a1325624dc407f8e691aaa41f407f8e691226221c566941b150a28fc52d8a030676030c7c48a790c0a22c41b58a2303f2418aa0dca5901fe2b346aa83a31cd229d47a78a1ca0fb2aec53e8a63148e282c1d1907ca62b342450452b1a6e2) (ReplayFast.packedGroup 6 0x2a8c57b834716411bee47a91110efa2c121a3c86710da0e74896423ba8624b1c446888715be511c0118db3068e221c52c823b0df60d9407d86a115fa0784497821b047e3f2c18246fb804603ec6d98347110e2c6c37d90af0e7e2ae237dcecb256108ee443823a888728445b58a68868f221c1a38f5514b10d1e446823b964222dc43e8347191a0b8452e90ef1789008e011812304761a1458f423b82462a2c5848ac9004608ec37286ed15fe2c4422186fb0d424bcc3e68c391f324e7c98892668df72bfc57982e71f5e2c7431d930888cb205c47f82c50f8a396c754444382462c2411d86ed16221b9457f8ac900462c7c6a7846515e61bec58e423b82462a2c564823b163e0b6c56d844311f64dc445d8d811621110e16d8885163a22dca10423b82462bcc5648a8b00462c7c74e8d4f163a110c11d88bb162211963e6933d16c24d5a11dc12304762b22221c12315922bcc56d8a8b1542008c30b8b1f1d3a2c7422186731fbe2c8c11d88bb27d6119211dc23b1515110e16d8885191a22ec3828b108247008c091868508862a5c5474b498c9624145a44a978d0a19cc54b8c711619490e1b58777116131c656686e512262b7c5818c71243f18143b58efa952f1a1454b864b120a235458686e50dda354e58187cd16292a5e3428b0d0ce61a1454b8acd15be31c64d08ab8952f1b943428687152d307e09a8162952f181456f8b2116061dac54b888d1cd6024c6d580410d8e408a119c605121e1dc4458857d140a218c388800b04f608cc0f244438046048c3428b0d0046048c3428443151d2b5e4d08a788887008c09186850d060b6c60f864b120a235446c8285243e30dc8868c391762354c93d926b0a6a14c45668443191a2a9c56c8ad31eb62b5a221c6830c0a1b8c941844311621ddc999862909860044638521f920a192c46a88d9050a0e5416d82e71aea0f5c0ac815d243e2b3492180b10dc618246e25243959a490c93e4371916222341b8527d954628ec4469390a4870b6c8748dc4a43f241432588d505b616643e38d5324f6487c566453f8c0a14fa60fc02302461a1460f521f991a2b7a8d1c6050afa3eac7d8c043203d372e1b58dcb1f55307e17392cf159a307c56f4efb812622c26e2caa31df6287260fc58905b6512c5904a05921e1dc42be8c1e85f30b0c17c41238046048ca188887140a3804547888705ce49f45904ab192220dac1668dfd0d4606146e24a05910e2a3c44382e710ce015c56686ed0dca3ec45588ecb16061db45028b149f632b3457b86fb1641380661b910d16091bee433886d05ce4dfa03bc86100ee216a091d4311c02221c56f8887151e36cc2c48885110e0b6c091910d0df5048e0918b209e7f0db43058f709da328745b58a74940700240068a029c034b1c0118db3110a19cc173888700ae38047658adf15ee429455c4ecb8c1601043bb8e490d46060c0bc8ccc9c032214558c2e71d9528d6004800d0016262a501c00b13351bee93d88788c8b1f149204643872e487a2ccc9030eca280a2c9c5310b010d1e45f9353178a2a5217cc77310b5048e45b82db10fe3232073c59310f1008e07d862716120d1c32180e705f2185c3728aff0dda008c58e8b11163e2a2c1d18ac9110a0b9c4498a7102460e8c16d8ac91e9e286217cc6e50dda2c4457f87c5122a2a2c30b8023163a0e8c16d8ac905ce0be49448ab085f3221450c80951da20bd417c8a37066a06f41668717048e218c273803e81cf190c1a380fb01ce2bfc3468fb085270b1c0ef8eaa8247069c4808a8b116e230c98487a10c5a380436e86df0c0e4e1405840e78c860d1c07d8a8b0c4e039c4868a3481cf1bdc16d8adb159216244428b0913b627d44d88b1d116e0e8c0738b17163e2c943d992a1173a1bf446488930c8a1664538893b2682150c77980c5064207f460081231665039e564888515b6162448a8f3f156a4a242be8a19070202547688c9b194a0bd417c8a3708f618b43228335037a1bec14982cd0dbe02fc1238189006e039a321c3470c8603ec8838b1e9beb181c0ce86dc8c8703ec5848fb10dca1bc43778a8b163a22dc5508ac9110a37d458b83a50762190a86ac49100a9190e58e88b721aa190c66e50d5872e0b6c4ed89f5136243526fac0fb16123ec43768b110dca2bfc37886ef163a2a2c550839705b62b2444289db13ea26c46fa8bc50c86191486a4df58f8a03ec5458627068e2b2496d8a1923ca0b6c44282e704d63e048d18a3709862ac4303857d1be943564428939127a248c4a7809105ea0be41a181cea13313e486a84fa9f6303ec564888515162c7445b9296868f03ec564888515162c2431382e721321b943768aff16220d1c97988bf1f5e1f344bd8fb100ae1c3c24881df16c2490a979caf3163a18ec1d1886d110a231284cc0fb16462b245459099068d2fbe2bc8bee8c7b221404b863d0b4142665798adb0b122c244fa89b11d3a2c749798827163e3ebc5928aff2132500e4428e53173a24ec74080970b4142662c489db13ea42642a1940316652e763db81cd1739500e3fc8b1f0e42224c0fe8a70a5e72bcc74e8b1d18722c5a1a3c0fb15160b9c1a34fb1963a281457f458d910a1632047c881011d3e764428fb09c231bc470844638082118a6f2c13b1f392f465298bd09b1319446f248d391a63622898c3cb2261))) (q (q (ReplayFast.packedGroup 6 0x21c08b40819b3a1624230859b08fe00044b780c50102255c0954d379b3a24de2c485d3005222145e386f70b3a146c2308d368e37174c50e8095068a064c7d68e94804f009c49b847e81db064c2e98589254e030c65685c50a8203b433e871b004e0c7c49883eb128934de491896f1a6d364637b800103e6367472b44618956118438f4ced910e29644438af71b66221c2c689e319da2c824f1c63b209211bc4f18b1b1b031d9475e49e3917e278a696c1f303f23a443928fdb07d6108a689c137072533b62cc8b1a992b23d4646ce9b0c2318448ae458d910e29644438b030b1a2eb64438aa28b1b221c2c68ade95fb1ddc020860b21324e2a2c6c887161a2d1464a8db3110e163457e84c5136e27e451d8343056a072c2c487390ba600a47768f9d2806089404a905c8b1b36cc64a88870b1a2bf68598ab894a7223452f458d9b663254529888715fa131410e85890e72174c0148a4d175a33b464689f90b1a2872676c6e50b121ce42e98029270e1c7c2508739175a1ddc262821d0dca27e458a858d0f46287469680410c16426a64aca53191f221c58d4c8d8eee3b2c8264c71856220ba636d3f711a92bf637d8a53149a221c57e8b2098a3174c2c4863d1c892fce2078c5096bf2fcc09f8b5e98a304f411680610d364454619c51501d52fce40b825d21a614543cf4afd95ee2b345518b03163618ec1d68cec94a701ec529822f920608bc7f64a53910e29644438b21110e29345518b0314a63a5443883ad066e2b349108af70c762b7c9f689f913c24864a1f82f294a72b347ba8af6949f144c994943a93c7487466e49a5a43a2b3457b8b211c3e3252360c6050ed622c21a3c0fb0d0e1a0c446836112261a143b283471162516c36086bd134a0b1422b82a910c12696412841f17e523c607d8685161a03ec4468685159a03ec3428adf01f629a49038685047616245818a750c4f1b9459843ef8c12408a0b2c0fb0d0a059454743478ee20e9a0b2c08f068e05921d3c90f0c0a15f44588ffb203d0d1e07d8685111a39ac190c3650eda44e20b2c0fb0d0a2c3404780fb0d0a19cc0b28f550c96241488789051636498c446907d1b564c520b2c0fb0d0a059411dc8b71641059607d868502ca481c58d8aa316423644581416581f61a14446816482f32c0c55c93a7162905964878aa314ea4c5454d8773280d023e07d868514b101ee0bc8b1f02ca05e4591802314aa2b6c9c08a8b011e3ebc584823b0dda2c441a38b170de221d458e935d1592162457989db13ea26c41d386730cfa189c2328a370e8207e42a18a1900f60c842e283ef06be24ba1f7c9b113ea2a2c1f7842300f246d44c8407b8cfa19ec31d88b70b7e01ea2a1c1f9086d11961ae9138874f276c4fa89b10de21bbc2c485c3018a248c744434791fe20048f2941308ca47c211dd38115922bcc545808f1f5e2c7431d88b726ba162458489db13ea26c42ce846f0b42022c11d8b17205a23141d283a70f421ee41ca870f1276269439b8a370a863b945c4423b95162b241708b09047619cc31387130e1e07840f187d9146e460c7d081f9060e286419a8c6c847716245b589a114322ad41af876711e21c3c3ec8fa0811f4e045848aff15922bcc4ed89f5136208ec47d8c3920ce36046198b17164a2d8458887a104d61fcc047867d018e329a11dcaff0dca46445648a4f163905960bc8165163d065e0f0892f053105960bc802314aa2c240b286e50dda2bfc58881970f9a49449548e650e29065e5508af315162b241a38b1c82cb05e4550802314aa065c58e823b02ca224c58b8a8b161229c44f1873701fe39944dd8a370ede2ad47128a53070a2c443e6916c93c72a2c5388adb25522c446ea8a37152e2c240f08363125e0a640208ab50e7e0e1214cc24704860a6410d416582f2008c52a8a8b032e2c7456d816511762c440a38afd0ce6224c5508a8b13c6302e6ea8a3693c72a845458a7113c60d8c54bce9f1431278e5388aa11516278c74f8a1901522d0c54b8b6111a24c2a57ec89302f22b2456d802314aa2a2c5918197163a2bcc58490a5156a059445d8b11028e4644550858914e22dac50c8dd5146e2bf434c869b1a9e23946058c51013e02a45a183290d7e2642628c36327ce0f540df8e770a1a36d40438628981718645b088cd26912bf6564858916d628641b1858916d628644f1808b01522d0c648862d152f366c46d47298e522a2a4f1d111060e23444f1416582f22b24545919102ca2b6a4f1cd9b060d08ee47b8c0b16c237e4641419782f22b245458aa11e6e2bca0bcd4310476008c57e8e01110e2c84011823b15fa1bec0cb88870dda1b944f181791505278e4438e010dda431c0bcc0fb0ce6498c70986a106c21dac4978b152272278c7168de70d46460c0c28179089d065e011823b15fa1bec0cb88870dca21cc4338b0312220d843b288b10ba22bdc31d8a97072a4ab20cbc8870dca0d8407d908715821f148f287650e1e1a8ca2d8491030a460c0cb4afd8df6221c547888d110e2b7c534888715fa2c825f9c76512220d8442c87d918a21f9a57ecdb310fa22dc2c48887284d2a5e43e863b26f929a661b910d17e5293e45b8c8e8df7221c52c423b804608ec5348ac3161a293c43386fb1a26446a534d2c704761bb43728023110e29645348b0315fa4aa458a4a69959a) (ReplayFast.packedGroup 6 0x5e4438acd002e1cac7aa8383017e255a4c0ce1f16411cae4438383017e260439580bf070601ec00b83c322e22c0c4e58bfb0f422c345518b1b14764e1c6c249cb801e195c5b081d701ad1cae1c180bf0e562606566895795ee2c0c59090dd16291cae03d801707860e0c395813f206e08ac79582751262235a395c07b002e0f0c1c180bf0e562b344ab813701ae079c1418bfb11ae18b4581888115ee174c450898092af08ac1c88053009e41c4878472b80f60f0c91a81dd16c2151c1158bfb0a6a14ac09e862112ae37621c1c07b002e1cac4cb88870705265e12f8b5123da200c005813d07224f4c80249819946272a1c1c0170e563d5405f807b111a2d441c18997027e2e2c49b806316c62dcc05189e31142260445293f9071a0b3c7db910093c72d445c58063027e2d8c5b980a301164814903900700a614348f790290fe218b464889e8932f0e0c03d80170e562d444468f55017e481c4c7851513c63a84031862d0b0603ac0f382cf0aba12f480291ef0a661fc44e084c10ee23edc45089cb0116265c4f4cac31582298482a8a26932f32442e98aef15da299c82a8a2c870701ec00b872b16a222347aa80bf240e0d9499289e9027e2e2c0318b63070648145b99235200e022c3e4850d132e18b46488acc971704fc20e800910a20e347f98de8870704fc0318b6316e60c0c81b855d07052dce09f80891c4e43b25b1c09f019a02224f4c07b002e1cac5a8888d131e3a644f44b51900a09748f649e98a2a005c395807b13c6018c75080eb0ce615748028533138212842608ecb240a17024f1c00d083a50ec02892ea8e57221c3954981827e401417f850d0112389c3154937a0e2079c14090368e370f0c38d93f922fe017402d90468e5702fc03d80170e56097c49b91f7037626044468219054a0a9c5fa498180f648d41df83c11fe62d647099180926f01ec00b80bf0e5624dc57b920704be074c0eb888d27a247ac3d093470a562e4c7098623027a3dcc6cc839516424f2c465493784be003c1e1901122e20e4409b8b4301ae2dec9e8472b80f6005c446872b1302278c182830b06ce4d3c1c8838d04ae097420e893700c6016c8808823014610b6216805493c740141df850d126e263c09f896f0c563e649cf498180f626040f3907105060a045bd838a930301ec1b281dd126e263c09f896f266e0e0c7cc86a3273e1574286900492df1fbc9a38b8a870704fc8c090cf0c560e0c2869339060d24de28a89370fde4d1c29a903b1d42255e71486a2926f14546709201269a4c44856472b87864444395893191420c12395c72b03ce0a0c5bd917e8e57077438dcb6117f61f4c6f740bf910e02fa2cdc3e3063d16663ec8d8688eb014402787ea88c3076c9ee40bf80f6005c05f84750eca22342c684610026076c5ca8051097a0f0409b91eb071a096420e80630a321cb2230c58d08c2151a2c6c04f03c62e522a3d00500aa04dc11544618fb21184387448ba00a401c18381e3269e08aa230c52708c111d605f8017111a11c6190832d961a2c6c58a8a75242e28ea158c6ed1a3102fe03d8017017e2234158876523ca36043e28f070e22076c0f1847125d6401402a832d083a157402d80a321d911c62868461891614cc39542b1802e01ec19081f325d60f8c1128af715462c6c50e8f57147508961b3812a83e71f3c286934d273e338498885030c5604fc9b6412ba00a401c18381e301520152077c76b1b7903b63e791ea817f1df41e18c950102223405f88cd0caa195c5b0920f01ae401c09f903711562f4c12792e30e2d02fe1e18bfb135a1f843f1813723d62f4c795825916e61072040c7cd241e01a638a81090e21005e4438adf2862005c4438af6802f2eb44438db300f6163400b8069259e020405f89e314b102fe03d858d002e01a459040818ba616243fc87f7164229644db89e113f20eb431d863d2092146c2378e9519aa3a440de8b330e261dac3b68ab9147611d4238913a80d3166464a8b1b192a16643f886f70fe64e1c6a980690f2e1e64961825704be2d8a034c7cd192a1dac4bd870f0922486c8ae924a80530fac1588428804f1c3c2379048802f2eb44438a59110e2bdc67680170e82221c51d8db319da005c39f8827110e16340138e950ba61cdc4428589061e2ae4305802908de35bc2d1862d011604aa014c0411e3613ec2a38c490b01009e6d98ced002e1cfc3a088871d2a16242e9802913f203b450e4017910e2bdc0e38db3110a33b4443858d00f60dec30b85d3178e166c00b84a91342363403487250cf61c6a00bc6f7004e16242e98029110a2f1c31e81c70102395c05f89e906860ad40f9863901de005c5a885a2838f12ac4c04017926224e400b81c7044903be37b846108fe36444ba82df1f02012a05fce5703e624da040c5890ba600a44428bc70c7a1bdc16c8e91017e18e404085a3012228ec4fc8d2c817f16242e98029110a2f1c2ce851b08c23b9c6c840278b12174c0148885178e02541a28193194a3e8c64d80ef0c7202fc2308027186228ea013c02703e600022cdcdb3110a174c5e388870b3612a44d08c091b1a01a4392867b0dde1c6e5be8e948b3722342c68db319da221c03d871b06f629d42c485d3005222145e3863d0dee185c16c8e911a6e18b431c80810b46022c55c812b86de0104765860b0c4a)) (q (ReplayFast.packedGroup 6 0x18a49618e7a9147467451a8a030baa228a69bc48b01de2234535890f0eca29dc659c67319372b3456f8a751e922872535c88d09161d94077890f196629ac0328575083a326c69b8ab70c9a3be43f38dfb1a5b09cc13e838a993715d43b2890f14ee2adc3268ef90fce0b246fd4ab78dbe4a043124a6b81de122c6598a6b111a34b469b8d6f1b222adc324864d1df233e464d4ab7921e2dc46cd8ab703b6078c6d94dbd96e209641278db3a29a01726cdd005078215ec7d94d91a33a28d4501909713d63e244f24d6f9a6e1d947f8890f23560dc4a2481370fce2e543878211137a4b0c1c586210d9246ba69bc0450eca3fc448786091536512409b80871b721f9c5ca81130e1e08444de92c3071618847b9841d05361b3c4304d2d81de1d944878a77007e46ac1618bed1a5a19349db4d2d85861d943f3805505f2077c807824094d7243c6c087c525864cac61e84970af61b643048a6a99671d94077813d2891228e501919d146a32cc84b448b8916228a676c8f1151d228e45180fa857b0af49d94ce19cd20db40d3860920461db402243ef86da069c1f74c9f82ae116261bc91306da45a2562c2571c361e724eac9050e55122e24588a38ce6498a308cd091439127e482861111b1122e0778bad0916127c61b448b893e03bc4ea8913175a223445186491df2327c0229137091618b44468ac4993f0dac3b682c703be39a464ac03f048d228e3128621026e4b0c5b488a322b52da661c870f0a5601525abc36d034e182408a448b86c242342454ac5a43a4b3c5908b5723ce230462992b715892d5e90e92cf161a2a7658a8c9f14b1127e4ea80ef175a2a7424f8625027a2d5a24fc64922c2127c1fc83f723562da4636c7f118d9127e77c93f91b32127a62ac2d91e9d2a7607789d5122607cc30e903b092e10f428980b10dbe1b640d288a31872015221ed03b16e24db421e86228c3b07cc3268ef91c36095c5bd931f0c3a2a724eac0ef175a31544468c95186e2d5c3248ef904ae33847b9841d16f6312486c89d499c34b347fe8ff30c3a1e725abcb710c423f8c8c0849f00162d5c7ff828123ed32560778bad18aa223464a93229937078c8784c9581de325420e92410fa24c5a64ac1f301de433c96692eb1916263c11681371c3608447694c8b8a2a40ec77c8ff3263d127e4c785152076192424f89d513824bf42604c6d961a2b7c55c8f41160531560778bad00c604f4312862b0c5a192477c8ffd258605dc11c8c39240e2c84624921d1da931265bd82571fe60e4261cc71305061c3a61bcb0d1c4242e45814c33827a491a618cc29027a433c116805a985301840318c32982f3cc477c9246975b24143258c8b18da2fdc1e3915d0a622e1436f86d9274618240d44b8b961a28ec79d8a58970f014402787ee96e704fc004808914d2057481a4afd8a6e1faa576c21b048913b648384ec9587081c1224ab781ae2ac609b8a69a78e0e42533c52f053b218c42c829d059d293e32b8bea945b2b2c5808ab708f248b24f9c1eb053127a616c8c5493c71f9c38749cb89f213dc2968580832f1db41b2819681df222c07749a78c56432c3124995866e0cf450f40b982ba02e24c9c65716c226b46f64957850a0f8240cc535093d1caea028c6c81df221c56f8017910e005a03ad0710715005e395801706c201ec1db8307011603bc03a8c39240e20645618aef26b6174c6484819959a2bdc395801706c201ec1db8307011601d448890cd1ace03bc61c92070ba620644c98391269e3cfc4ab49939c2a41c240cc5d306c20edc183808b1872481c40c895799022c044698ab690330d841db83071ace3cfc9a78391103241c2469c6e50e764522395c8870e55206661c8911059a1dcc1b58ab1201a293c8c0862500a6013c3e583b9027a3c1c43184591d1a15fc87d81aa8e57370c57b858900ea03bc00b8c390ba62c8431d8b0314b241fc62c8f3f143901d644380ef002e01d45348acd15ee174c1b0807b076e0c1c04592071902005c03a8a69164101d6443807489db234c5fb407581de1cac03a925b15ee2b34590921d205901d657b8acd002e01ec4838bf70c5a03bc2c485d314b22e1c03a836d25ad01d64838bf721b62d8413f8075077a09e481b828308a211641fc83f701c23f0c8d5860b1b5622c49228eeb09da2cda395c88701de005c8868af7159a2c8431d85d314b248bc5c388191d9642dc57e40ef910e2b3400b8c3700f603bc1b083b7060e2c8404589a715ed1c86289862881df221c00b80ef00f61c843958b0d1d2a255c79f8a5905b228ec50e83391e5d255e58a8a3b16b62ae2395c01712221d9461b82cd06d62ac460b8ebb18511c863b28c3723ca36043e2846f1e0e1c443908a41137a16642439161206e255c4c9904914061cac4cd499393e61cac4c94957a1422654395c3f9261d1c864888765059a3e3c737886281df221c5668017186e03bc90e92cf1f522c82077c887159a2c3400b807b03e6458496680ef111a0f8c52c8a7514760b64733443d826e386a077c07b002e223461b872103e6458496683f907ee086c57b8a7501de46ac339843c8e43097c0ea872b0e4247da21ec51308791cae3e793428e43386c8b090fc887b188431581370ce103be1b5876d24c6340450e80ef008210f21c1c1f90e821c8200bc887002e2b7a05fc1e12469) (ReplayFast.packedGroup 6 0xd1e4de8d13042105e609e8c1681f722343b580ef0c0a010453b836f120a03ec03090230d8e433c070924481f7466410d81d51b5e3f2c123407581de122c03a812301f605940478673068e23c406dca7d150a2b5c53d407581de122c487807501b6359c1db8361060e12fc1fa85050d9e00fc9a7839120e21dcc0bc46cf9cd230dc3b980448a0b243c1b084bf07ea0fe41db8d6719c2076c0f1934f1df208ac31492c31b0112fe1db8b3d08a6069c9a740db80ea122c07780db07f20fd41fb84bf05f2129c36744bf81de243c3b28ce1007e05e425f86830d9215442828dfb0fb61f9c77c81a50e9112fe25f8a028d9315d43418861059610ec77c86de897f27948ce8a35126a27ac6f180c30bae025419d91b081b7122c03a84bf01b631b436444a7985a129c55646c9891601d425f80db01de0be444686c90e6e1b3e5868adf1dfe2ae21c3c3870c511b26162890f1b9221848b093b30d8a1b3c6de838a81b70b14077890f0eca036c5f682a3189d12fe24584bf00ea31b4077890f111a1d94734803f02f2290441286830aa214145f68dfb22c2259c3f345058596485225fc48b01de3fc403a80db05f201143c1888d0f2a213c36490cf01ba364c6d984bf17c2228c62780530c92141225fc575121e4bd40848ef9229a1b7c25f81a527820152427d1fd0d0e0fba3cad2d125d91e0e07780db05f23fc44878e69111a1b24867879501ba364c6d9857510c221641658ef90fda14168a685050f051e563648c311b6615d43ca88588d931a0c3438db285f3243c3b98dcb14ee00fa06dc0ef121e22343b28e69007e05e406d857b22c20be48408e6c85f315ec8b087db0fce213c77c81a5026e3f1c0b140db90c2216416587d90fce3be48b081a5026e058c36f86e308a6491c05a80db0d062dca0bcc90f06d650dc7d54075891603bc7f8890f14d601d44c5888d02f2201415182a9071640142bd864911a619cc4a98737171905e624580ef1fe201d44c58a6b05f2243c44686c905420a6c4578b510e6e05e459048af9b92216c80291eb206e013c4cd46c981de28b4802857b0d9219cc55b8737115e2e36752817982f22b3255bc0ef12a7243c54d8952945b0e341c58137027e41c406b44a7894e2be24cac25d17e922be12e88af0f3125865f08de6915f344c6f046c9921e234c77c824f057e217c7f9838a893704dc4ab407585f229ac24580ef1fe2243c364849b13162234457883f12c2107486788d30c921934802807521e1258641a8109107e018c4b084c1104a05dc4cb92d113823d4c802805b27f23be2457c0ef091629ac17c898b111a1b2424d88af0af615d48d59005027a30cc1c8864d1df241c412b8cf901ad22be7f8890f132a22bc20e90cf1a5a234c42f86490c9a3be44cdc28321e122be4878063133605dc7a986e10c92193477c8609115e33e487881d720b1266e09e8d2d071a3cc41c9885f07823be45c693a2932b265c9688795200a4bac42f932b083a0b3c9fc805a931703bc2458ff114d60be44468a2d159a2a8c5818a7514b228ec1d6899505b232fa469cab70c121b62451cddd171a004c0058783897e1e0a3cad3bf1bc11b2633986830d0e228a24dc2f914d6122c0778ff1121e1b244468795083a018c09e88d3104a30a44cb849b2202016c9658ef9200a4fe2469d1a70af640141c890e704f2262a3cac0ef0916243c3648a9b111a0be45358ff1219e34b43ca89611b2215d46fd8803156e2f8477c80b305a51e566e4885b200a4bac3f68be10506035a364c2f914d6122c0778ff1121e366c1b8888d11a61074031813d0c4a18ac77c86c9234e50bc412879504fa0e42469cd2d11a61fc44b0899b0aea37ec6b68ab69b6727946f19319146a280c17d89349b37122c077890f0c1234da696cd2d059d35b677c8ff3168d266e6f1931923f2425a4b0c06318622092469d1a71b9215d44b6813d23550be624580ef121e22343b98a77196603bc245890f0ee629dc01f888d1fe2234c03082c305f20d94122824723d208040ee90cf00ba3be48a642f98916234c161806101de243c3b98a77007e22345358ff112c23dcc8f482f91b920904141898b9df246043f649618916234c077890f0ee629dc01f8ff105861dcc4b082f91b9225b409b805512ae2f8a4b6cffd0c49258603080650546403c1c9838b048204dc10848d381de122c487877314ee22347f88a6b1b660d944588de9083a433c6b681dd03a63be48a689611336262c4b68d9b11a537a6031813d0c4a3be436482c9285d36ce077848b121e1dcc53b888d1fe236cc20e91ab0aea2adc3268ef9059237ec13c8de792ae0e2a6d9c48b01de018c6d98825027a1dcc7f8890f1866193477c82c910b609e44ab83909b6703bc245813d00c6243c3b98625023e0b24a178d6f8d9234de4588c1d81262962308cadf14ea184452c4199a19e03740c381991e7129ae077848b121e1d944468a6b0d061a1c69b8db31b2235bc60e8f7305360a845f6885b0fb647aa60ecde7026e4d3c3f382d300aa15ec60e8bec9bcf0e341c99005052e2fb26b7c6870eca243c1b886bd1ade3dcc6ecc29b10c136ce69b80ef14d61a1c3418673111a122c3b2890f153629044518d6f1ee60a6c4308bed10b61adc3f381370c524b0c28c80131cf535be7f88d6f026e2e5410890809adf3ce41c9864d04b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10a15ecacd257241fa11bc2570f961e620bcc13f02f22dc2119c73110b908b60288e0c83e74b3c4d241b184a60e420bcd0e119f105a653490ec81bb03740d8818681f72b3455c80fb14b105963128137135a1c3c46d849122b901d6443807482471ddc1b7901a81f72c0c51d82fb143902e6487877314ed023e2a684f080eb222c00a4067a4220e2c1c9827d05a900560778075002a048c0b2808f12260d843608cec802b03bc03a8605017200547b88f3f0ee215f41b091a30d06435c87c8168802b03bc05c891300ea181492180151ace0edc1b090cd232a1b0422c830720e2069c9a78390802b03bc05c89131c0a01d4302888d2486019c1fc83f7002a46ac34185710db243e477c88b10e6e07cc3d08b7b24b500561fb83f91226181492186c1002a1a0c8d5401587ee0fe487c8f690ae21874006800b0012378c84b80150e824b52033c0ef0172244c03a8605248613b407d81790fca019c3418687235608b41198109114a40f48b086490a721b8c9f493328467244c30292431cd23ec2116c5770d8a458415e8ab100a9019e05c80ef122601d430284ed01f605e43f2866b219e4f648b0896d071604f409b806700aa42ec4eb898f070e46aa0bcc0b901de13b44468179045a19cc34191ab04ba2fe407083931b722d5c64d422d81de01d405c860512264f6497641f3a45e0b5c58540fb81de02e448980750c0a490c3b58e69008603ec0b486830d0e407c2bb86c522c211541c5829704e60bf20b4c60512261dac92193d922c225b4282838b026e121c4de80551c1e3b4a07dc1f325d902e607780750c0a02e448787710afa22c4446816901f60e9c54d868320bd05a61fa868702ee1b8207dc0fb01de01d430280b90ee2243c4588ff10afa05a4a2186830d0e407c1168771046e46ac4308863054625820b4c771121e3c64341868704661f6c3f38ef9026e14fc0ac838c81f703bc03a80b90ee2243c446857d02d203eca21868707eb3dcc6ec841c81f71dc478c868701f505a607780750c0a02e43b8890f11623fc42be817901f6510c341901f02d208b61b8810d0a7e192487941698ee208dc8d5880510c103ee8f287c5046502e605c80fb111a05a419680ef13aa0fd4116843d200a1fbc02793f9133510f6324850d27463dcc20e82a10f3d0fd60f9822d0fa23be48f5825d0f264e8c20e416981f602e40778169145a0e541e190051642481c53686490a1a40a41fa87a116362a8c5818a3b1b0a1fc4723898f207626545c743f58a1a40a49a186bf131d05a644680fb017205a419643e1a00a2d1c3f541998dda1e2a0b4c1f325d503ee05c80ef00ea18143bb888d06ca22c4190890514ea2b340cc83e301f60f845908b0d15be3a644db89f916362a8c5818b15143a1ce49c3833f0186175c7688b6f063e15040e3923b05ca07bc156802b048a00dc0b443e1845a0f84154829b054a0a8411f879f03ba14343f743e1883a1a1c09e8f871892047a116d24116f6107477c86872301066605c80ef00ea1814190877706ca22c44829207111a13143538199045a496c90e8b0d15be26dc58d8aa316062c5439c938719b620b4256803c868f142429c422d81de18143bb83651162241456692eb02f2014c32485770a1a46047f1939f0ce60d1c29a84f109422b7c74c8a1d0bae17020ccc6050eee0d944588905164102e644680b907c606645868aa314ea29648448a3a833303bc03a888d01720f8c30880fb8c0a01041b78a51083a01941a340b9911a02e4077807501f62b3453a8aa3164229644f48a1c817306640308065111a02e403a80ef045a48ac1a3c6050eee010453b836f203e1b5c811422d817203bc03a89050c9623546d587a1171506660778075068e03ec44680b90c0a08b4335819923561a0c2b890cf070e263c1f0838d07164a041298ef90db50f8690e925b149a467c36d862d25b10e1e2b884b10d023d2a0ccc0fb033108b60778075068e03ec0bc91ab0d06144c8678387131e3664116849b20110e1e0778683200640ea1a3c88d017201d40778347245603bc3bb804114ee0dbc3659199289a49b410d4347975a1a0c34391aa81f71814482864b11b20f1c8ae85771e4502e607780750c0a1dac24f80fb0172010c1b8838700ca407c36686c316e20d1a1c3c0b901f603bc24f80750ed60e1c446821907c246ac34190cf07e90e1e077849f070d02e607d80ef00ea1dac446843d00c2037c245813f011202e4534448b80c20194245805d0402075492f448b890e30e477c8cb3229910f603a80ef111a03ec24f876b070e0f848d58683219e10f425f81d508ea122c3898daf0922267402a44bf9abe10f2245c47512ad10f659b848700bd0f8624f81998d0e04f40cc438782f246ac341843c82f31a1c61840fb81de127c03a876b01f605e42458065097e0d1c008813f14d23cc41c983e100a23be428c8386868f193412c838b07260d1c09b89570e2112fe032825d132a0a9c25f8bf90c9912fe25f8d988c9b39ec243805c897f0d1c92f448b8ed6223424f8179043246ac34190cf09160fd224fc64b093d122e5a481f323564b3434185131fc6322c7f990cf26d910f6289843d0c9a2b1477c43f5891612fc282848709221c341fa805e8a0b420438944bfa1021c42245c48b0e261c3c23a82108917121c248805f068e1c441fac99d0fd5) (q (ReplayFast.packedGroup 6 0x1cfc04d8d4f16be2a2c34a8adb09520c6c1c78b1d13ea26c492686730b2e1334073846f14aa35a43168cc281cf22dc16d80e70aca3174320863f0e7e12a426683a51f2e24f43d9828d0901039e37780e6871f23ec72e431b910e1a54342924d0ce6223c55a8b0915b60c6c1acc86918ad0c6e443809b0d321a1418d8801111e00146a78b090d9a262495a8b1d0b2a1a5434d83591ad211bc30686bf071e2384754438f93a212643cd852d071d0d660028b090d9a2ad456d84a9151649342608a550c2a0d62366cab50e861cec51b8aff05861f14737885c8c2b11bc5848ab5000a1834266855b10ba0a5c3cc460d8f421f147a88afe86b30b6c45b8ab515b627d44ed89b11382278c57f86e50e7621e41ac84770f4237840a486ff039a1b322cac653228a193c30c8de10afe13963cd827310b90d669ce835900b90e3e14b885c86b3259c2db431b910e1a54342924d111e1a64260809b156a353c5798b0915b62c5c5af881709521cfc2b28a8b09a21334237835911263cb410e831b139e35a218dca7105c22a841f28b1d13ea26c452a926918ba4a2c31f8641074a24ec499831b018600ea1acc6511ede3ae44e093310c2a143405080ab00ba2d0c99f410b82ba231a04dc891071e026c3238621176a223c44383591202224c55a8b1116122b6c53886ed1fa62c5c002928d059e139440692a311da10648ff85b7021628dc2bd93ab1039139648086470c4213bc47986c91a81104e2fe8efc86b30e3c04d8bb5023a26944478887156a2c445848b1d15b62a844598fd3162e104c4498a8b14e20e7417083e506fd00ae25480c31afa0d646c6887310ee16543fb872316de0fb40154413976a04f4323862111fa104c2bd85750a321a04206860c882723f45da864724461b7c2fe9280813722444438b11111e2c243768ab5071e2b6c9248005013623fc4498a71059e104c27291450c9e0b2c509828320ea106451b44e58c4218946b4939b0a4e16cc51a861488270e3c443888f1512492404d82cf163a2954a1a8887071e223c544924901360b3c54588ff251a001458e862114da4a8c6a0854527c63e5a167c88711fe4a341fd88f3101a4c4a04dc88f110e2a2492480050826026c16791450b1a13924eaca711baa3a7c9d78a3689cb18b4197d26f16390b3e1c788870c4218946b489d52736149c4e88d41254616cc0318545059e185204dc88708262a2458e9435110e104c5458a5505b62a249348aa1163a0e744479249000a2bcc4fa89b1071e165c3108625261218fc320832f13c64e6c2938d41254616cc03185450c2a038c272814100aa1f9c03c826b10ba24f4164894b146e026c76482f489cb221c4478a8908262a2c1c78625163a49a41979249000a278c9cd85b30c2a18845508135029e494c4498087207e13943d08d5e8827221c4478a892492001458e8b1113d218b48a284131a66163457f441395422c442098b1c93d3221c550888f151249240028b11163a22cc1c786210c4a04dc4f489e31ad21eac8474a89871e223c443869711ee22449244a858592077412341e9a28a18b42c681e894df0cd460d4a6d871e18944438d69142f50e4085c8ff256a1894479880d2392505c2db85af026237340858a16859f16345168055059e04d442e870d1c6927a64e892c112321f9c478c1d90e21239e8c19060918f26b402a88db05021c422e3c8fb0d2d126e15f88f0871f1a1434c849b0c9e15fc8a2862d13d24ad4443888f0d3600148f88b11163a203c53582bf071e22cc550885d15160e743d088c6871f1a1434c880f081a0e3a24dc49b13d24ad4342869b0d321a544478887000a47c458e8a8b14d62a8447389e32736477424a857f0b8e1e843f3870d02a640fc185926891cf2c2455a8aff0d261cec4738d688b8f203c470885889371a1434a8673111e221c2e3888713d2223c002849a93c716dc2d786150156278a2e3cb110b8e2bfa535c80f11fe0b1403b45c7956a2c2439d8adb09521bb44fa89b1249a3d0476f85c70e461fec475cb7d2701126e47588e113d21a1434c8e6f10b21f643f3813709361a6409b815d0c5229a44278518949b0b24123828310b92906005825924b20e2a51ad183269528b61b19138942f114c9528456940723848ed49eb91f63a0a4f4c887111e1a5492449e58276269a4ebcb1715fe324c58e42878e8a2bfa114c2c7089e08a414347078e0e04224eac62100ca01846a09416934b23e434b499b814e234a4c5c40d1735259e81985ae92c334cc58e49538336347249ad0d1163923c62bf885c8f572c4457f87ab16390e9e588918516390e3e8a2864f0c36093c15f857f074e0e3a469d02b077e09d41c8464d9632193454f48af802204fc88a80df16e216a404440dd881e04f406e46cf8d9e408a451c6f91395213e34c869b00191e5643f914e8f171fcc7c947838d3220546ae46d78012003400f46cf835a055c0ad85b28d9b24e40e28c7a8d971b9420c46c38e8e2d2a360c56f228a4ffa343c0a10b69193650b8a6f15e2279c544461d9fe60a0c603450f93a21e7a282c3652749116e22d8eb889db3f5c1c7449f8ca2502c46c845b1fae16da24dccb50b6d00867e380208917106425488731af910f6315862102aa143a1fac52f0b010e9e7f9885c85fb2e1481442fb96362c0c3a28ab885af222403a42d5821a) (ReplayFast.packedGroup 6 0x22c56d89d9048113664438b1115fe2c5c3d181f101ce13649748b1d111e22cc5848c530c5a50f226cc8870136489c50c8af30ca2171c76e8f6f11262a8456d91d10116136226ac40d17c5084e6de8f7e83e3039c04d888703e2124c109862d0ca246a215dc09b0bd2180400788ae852f019404d8493166e30e40ec82530ede0c8a0f8c0e7110e2c4458b8aff14aa220c0f88b1d111e2c243f98b9118a5084e3128b71026e3f420f8c88715fe29544418b11162e1e8c373809b0ca2189493c846f111e231a098c40f027a3cc2073c09b110e039c2498b11162e0a5c09881f1228a224c61c8a710ede1d5451b9217161107c604d8493110e2c4454588bb162e16dc1099331163a223c27e87a5057504c6443829701ce04c432891ac8263221c04d84930d3216dc99881f10022146409891ac83e3026c24985b7266213f44438ea30c022c4454588bb162e1a640f88fd711b61e8444782bb93862c2214bc8870d2a2b6c5798d4f0136039c249869b081a13548e89227099e0aec50c81ab0b6e022c4498a7104822a841db8297071509060c9824089ab221c6a7840d1736221c6a78b171622026c07384931d4616dc3008dcd14d20e545018b1d24d2374215dc61b0c9e451404d88d313360efc53485a90d361a64427800b24790a5e14b88e108a9084e04d849317a107c624985b71d4618046e686291fa2147c02784750a322fc438a80130ede0792098c7e10c29039e04d88871622353c58b8aff0dce039c098846f03e245143288b1d0fca2d2c08486c3164a28dc40d820903ba0aec109873483e304c4742809b091e121423780e7110e2c4457f8d4f0d2a19cc9eb91dd13b228643c68a8b2736431426a84e903322c7427692e9163a2b6c5798b1713ea276c4d8881b0e6a224c1048a71146e030c1a08b6b03e231ec7444199a5a61c8c3f44131910e2bfc588819901ce221c5888aff162e1e8c2db888f161204c454593311176233a098c88716222c5c58487f3164a495c2678aff0f46353c20681310fca20b42ad88f107260e2c30f8539200923c6127825900aa0d1c4c844d9832629c4120c33f1f59039e4438b1115fe2c5c3d18a551106039c31686511269084e26c824081cf039c237888715fe29544418b11162e1e8c3738213118f2c9437e4213910e2c44073846f013612142478e8523ba1e348d688871a9e206c5888a8b1176477408e8a55013636244f584d509d22a8439a8397257a084c1f28a708f1b2bfc34d8699205204dc4c88055148245741408b1d041e13b65928c4c81cf221c57f8b1101ce0666316865112c1039e4438aff14aa220c07391ad110e2a2c16d809b1b123dbc4f5860101162a8450c83972831039e4438b1101ce221c58b8b1d111e221c5848aff1a9e103404d87f30f461e3445984ed049206623c6c8b30dce2fe4814824909fa1e32073c09b11c2039a3bdd005148113b62d785b70c02373427640e78ca2502c46a88d901ce0a143f44723a5a606fc89e452188d6388a28ec5210a3a1aba382c4b508d918564f58d7511b516c63bd804309e9147e028848f1fa113be050849b8c0216c2222c4450896408a098c8e12815039e247852b24f218a204dc49b013604c440089e301ce221c3238bb5270a23f45a0903b0d9a13bc8f893270f8a349a24dc09b0262200444780e713c603fc24d87c523ca39bc3cc871110ba0a5c7df449b910e026c07381310e0a2c7440089e3111e03fc24d86cd0e4650d224dc8870136039c0988705163a20044f18a8b111e03fc28f862d0ca645143278de1093610f4982449b893647c228fc09b01ce278c30a431b8806205c47941318636191c44780e713c603fc04d8887118e04c4443888f11222b6c55a8b0915fe27a428f48c78636026c07389e3270a191c5a080b1110e269458e8bb520762a2c8f888170a3e505c69388c70f42386c934903f276a2a8228fc88701360c6c32380e7134a2c7481d8b1713c62a2c57f92e9264e1ecc28f84ee8637221c4f18a8b111e039c07f809b063624840988653228a194470d8b1d0e2206f40f181df14aa28dc4498ba5067229c2098d03b0c42189428681310276015470d88f11321248644389e3151624843168651163a22dc4eb4921911e221c5848aff06362ad4073809b207622449938adb124227a63f88f409243026c073903b110e189409d89910c421434098805504aa223c03188911ad201844f191c902fa4cd44798b59225609fc1418921089e0e7c1b483228637026c18d8b41102a34548a2431b81360c6c4438ab5162e2bcc2b2888f16121cfc8f8889115b6493425489e90ca6451451ace1b267927a607389e3110e2ad46e394168637223c4438aff162e278c54580e701fe026c18d8615163a18b445b87b325d223024f1c0e70136270644392f916be1e0c240896797e647c2463cd271c361c3409a8e348e47018c3668653228a193c6f08e930afe2174139827d04f62d3c668805a887b3a4c0328513087a017c3cd80a71f7e43fa366d03b0c42189428681311bc24cd230ad03b264e505a306c1e31d150e7e1cf86248b2b04c45a188df2669120632887d51c310e9629084cc86371944a0a903b264e12549e6897a81cf0c6c3428699111e221c6a780e7162e001453540e7910e2ad44478b090d2a2b6c342924d0ce60d644438ab50d0a2bcc2b2888f1612))) (q (ReplayFast.packedGroup 6 0x4ad444391dd27ae224c70e8fc5218a38d45f0830709c6074c4ae8378820304040d941f183c61c5a0d9c8871a9d040601084cf01b2026c080813b8fce4782080c021099e1a6c04d92270356221c06c92b5020218b48a282bf13160cbc47f840307921152080c021099e1a6c04d9227035603642db810111fe0b14201845705fe1152080c0210b6e026c9138695110e4744045889301cf2bcc56d8aa114e2019e1208a188043221c6a7809b00421214249888701b21a54407805d00ce194c8a2861b0b5a0afc12681010276039c44788ff0806096c002885b0f42066652a8aff279228da073ce7701ce07c209dc40d04610406208820d0555019e06c880f00423a1404d848f09264ad44438067111e23fc1628403000a218442d84e30fda383c86240678042026c242805d01b2124c44392b524d239848ee888701b2203c04d849308de1a6c34c92b5081a290409b8259072a0844033820f040238cc91640e78c02311408a8fcf00820dca010c8871a9e1a6406c809b01ce1d9c8858bf10e26166461c86010f4245142db8dcd0c52146400981e50586040447f84030041040606c8887256a0e9a073c0d901ce221c31692b523f5039e06c92b50136221c2d78fd10b6e18047eb815107fa10341c640d981ce11bc44780d90d0a269404d88871d5a1b02073c19901b3039c04d888706ee124c24784270202223c12a80a70366165407f83290ade10f4031813b0d2e18945b180890c5a169c06c88a30d86010a21ec0091c12205421e91448adf026c1bb8493091e109c12a80e7020206cc2b78329915e1fba0d9c00f0ca206cc41e4255910e026c1bb84930202223c213848f090a039c3c185c725d20ca44278bf300b61a5c449825503ae0c8c83a90790c9a2a2c57f8b1d212a2a82427c377084e0404194888701ce1e0c8f8432981ce026c242848f0b8e1e0c249806116be205c02e83290fde0a141418e35061616b431245c78136221c32885c725a606fc9eb8b431f7a02bc449861f86160c1c0e983788203109c04d8377091e039c34a86990d3604040538009102e224c42791471c4e022430f813500aa3934457c28505063342427d1450c3216c4726483d814e026c328838f25a606fc8a381af183e2d0a213c88706ee11bc04d8493084e20f22b7cde5267a15ba2cacb5f1035109e213859501360ddc24780e70ca2189409a8b431bc9109e04d8377092611bc4438427107b223c360442781ce1a642ca869b00122d7c04d88870ca20e3c8a3889315e629545458a1914e2109c55047838f0618522cac88701360ddc249888f08de1654360cb1715fe2c743d9883c8d2f246c2b7459581360ddc080848f090a039c32886970c4a165408086510b8e18941bb809b091e039c443884f009e04dc83786c10bd213b2427c05509020502080c88701ce0ddc237809b0926121444781010d361a646a7881700ba0ca43d0883da5d22c5c57f8ae116110406443869501ce0ddc1c7810109da194404d80e7090a223c34d86990d2a18048378b4311aa042447288a30652007a361d2e903ba33441ca90bd163916c67f9913c86ef0ddc2d8888f0ca2451431688870d8603fc61c92e9162e2a2c57f883d16391b0e32880e7110e2d7c361481b8f062fcc004478d8c021a1a361c78312cd18560318513218116c61bb80e70136221c5a0903b0c42189428685b127ae133c92b8edd00aa1854361941700b6223c0eb825511260c8c83a81f08d87221c09e91f08c2b01845af81408b630ddc290c29701350dde443837701ce353c40b89ce86ef1b0c34a80e70136223c1bb93d7099e495c2db93310a2a143485a852100aa1834073809b110e16c46a7805d04a226321bbc8871a9e223c36185b72662039c28685150136221c470889311de18541bb80a5146a01521bbc5b70b5e18047e88fd700ba055c3c6837708a63cb23c6c76f22ed1856477889311c2039c40b8695111e1b0c2db93310a4242d42868515013616bc30086150d361a6444385b10f1a07c405282c11c72015422a828526791e362d786010b6e37347e8805d009e25bc19446c381ce221c5af8d4e8c2b1a54073809b110e3ae43008101071e13b644981f195162a845388a9715b50406470872a81cf026c07386470d0a17e45da8ead134a18843f281f11a82042403185710a9a1b6436d84f91202053c0d481011ded07c607381999b6e026a073c09b110e07c42768b1701ce11bc249848f111e2bfc5828b2503322d2c58e40e79126221c58b8b11111e2c243f981f101ce03fc04d84ed244e28645458af314e21b0c58e861524b64ba459289e71e2e485c4178aa103de28dc1568c5306ba18b411f862513de16dc1818d95089d1b0e443809b244e286432885c71dba2a8474f8ada83334e6c32881988c2b133c44780ff16d230e48a2862089db07c444391ad110e07c45458b111176295407386510c4a171c08e8aa1072e4d7c95e44d98a9a11ac4d3439f86d2382a14bd3f3073d07c6073809b110e07c426c84931a6a223c26784ed052e188427e8b11162e2c2458e87a51166270a14bc09b0926451432781e3077e04c426a82972056290400685a92479147e0ed871489db19444d68bfa89b307c4073888725de2c5c57f84d908de13b458e888f164a2d2a276c09b091e221c57986510b8e4f5c48c8aa11432224c391889114e2) (q (ReplayFast.packedGroup 6 0x2d0436691f081bb026c06c802125ce0374329810281bb023c06c80211002224c9468b5f00c2026c97388872076189413280dd27ae505c2d980e7026a054c30f805c81bb023c312811d00420364449928d16be4ad44438a8b163a2a8453888b707ca03da047c887013603641078021011e03746a7410f8596216a06ec0d911fe026c9738801058a100c08788610ca63f1c2db84e30b65023e4438d4f0042036406e802116be023c443809b01b2083c973880111c2224c08780af099e16cc2718d59111e3cb2073cde100aa0afc721408f804203640d9808f01bb451430c9358811f036404d8887041e0084973880111c2043c83780d90042200404d92e7110e083c470810f11264ad404783d901ba1214249869b035e0dd4073888f00ba4e743d081991ab20b0c10084e70489043e6f08055057e216a06ec88701b2008406e91450c324d646a740dd811e1a5444380dd09d9040e6f08ce881cf04d46a840dda7e6026a047c88701b22624010407d88aa040c228402181b24ad404d8887041e008404780dd251a23fc03e8493090a123c1069183042218843158653228a0b2c613810f239223a422a407d8042036406e88ff251a023c443809b041e133c913889113b2039c31691450c9e0b2c1e48c27026250a4202845508a206240b9835d0c56010c26c84f50ab601f2098c3c907f604c47e1845481cf008406c80dd11fe026c04792271122133c9468887041e18843128d9501ce05e44f788070282460c26b41418af214ac9f4886309ea0b3402140e78136489c06c88ff251a0fec1db813d129a469447984550d02010c4068845179d037604780dd0ca64514327809b01ce12142d6801f110e036495a849325d2083c0f48b1c82032a2c4ea8aa0803f026c4439005112640ac4698131060e07740eb813f035a0de400f80311f9d039e06e91450ca6023c443809b01b2083c07387e703e1039e44380d9256a040406ec08f0042221c04d80d9041e188431293d701ba039c9cd85b309d6223c9cd8d4100c6026c247849301b2221c449814106f20c1c4e68fc4828335040328063028204d492981d31c69050602a814103ba0b24007902481cf221c047809b27ae008406e889113b2123c9608919112640140eb830b0116039a06ec893011e16dc04585af0ba2026c76e93d7110e039a047c021110e026c06c820f256a023c2498485091e037494688ff1126083410886210c56194c8a282cb184e4c748e4810f25be016c22b91a508aa0cd4448917905020c8c0dd836903de295456d8a1920ca29c2108c8ff254635042b98c2710b20b2c3f6420d859e036206ec09b011e124c44380d9256a1a4a047c021110e026c06c820f256a08c404780dd041a18b48a28c39162649a458e87ab1181083606c8a170c4905e606c88ff0136504ca0b8653228a193c1658c2728510376443809b01b2083c106914518720372087c9e52851037604780d9256a221c06e40f781e64af206ed2691cc1023e1188021110e026c06c820f01ee037447f889307f6023c479880d052e194c8a282cb077204c422a8a4108a2003436b81ab006a043c27b40f7910e036404d820f1e0a2fc206ec2310042221c04d80d9041e084410686531126224404780f7101a037475940f7910e026c06c820f00420834449808f0422193c11892b504aa03da047c0d9256a026c15d808e81ef0dd48a28653041e3acc2b980f702f246e207bc04309ea12e407b41798ae60b24526885d09c2255c13c92dd0ab1023e0bc813f011e18aa108c02101b2026c443820f04621804126862d256a084212ac13d081e3ff2126c6210c4a2dc409e8681011e002c28c80350dae15e465e408f8ae6023a118c0d9041a45143168021251a221c04d820f256a30e4108ca55163a1eac67b8aa0841b008429040f78f560662010c8870136036410786990d360084004880f041a3a1407b80a70422451411882bf0b6223fc42d4231910e026c06c80210d321a6c004820d101e3a1407b82310423123c8ee9029218a04d402a82bf115e390a080c62d23f503de10680d90d321a6c0108009101e221c04d820f0202194c8a2861b0b5a0afc10888ff0806216c7f9845508a2022407b8e388463262c3168493256a0cba116c27910b9084608080d9256a008434c869b0012262c589862d110e29547ac8b1c841f1d6c002410181b21a6434d80210012026c106848f23ba04d402a82bf02023a1440790c509c613a44708860841b008406c809b041a1d9c1079257014e45142d881f0841f221c010820d01b21a6434d8009256a083c316898b0835083e06c809b0ece203c008800f020216dc05293310fce146438b80530af2462c0f2420d80421a5404d820d24ae029c913861b0112224c713420d81b21a6434d80210012203c04d8887041a194c8a282bf041e223c47f8403000a216c7f984550f1a38e2107c0d90d321a6c0108009041a262c31692b5110e0cba106c0d90d321a6c0108009101e00444438101041a223c47f82c5000a372428c9408841b1a64010869b0012040444386950136008427784ec8203004406c92b5013604fc814840d071a14642bc852b12ba08b2010c8871a9e026c080848f090a124c010869b0d32036495a888700ba1dec9cd820d0c5a45140eb92bf065d083634c869b0136123c242805d0ef64e6c742849301b2) (ReplayFast.packedGroup 6 0x29541708a8b05c60b94459806313b608460bc8c531ba209341d8862d072a0ebc42889390daa248c0e984ab19b61cdc1188b24835f1bb42c48f64829b22440bc91f1029a0844545889314e20b840f48b13003e2b2456d858926ba2c444478d6b16110536588800511f22c7447e8b170f4a007c9ae8901154206bc00f8b11000a23e458e88fd162e4d740bc814d23e101ee002868500f509663d787b1127909561fd88f30aa22154310424d8f723db2118d20d08ea3ca20a6cdd1072a0532109c7db00d209ec42f407b9df2188403d862484230014342840f027a25b43248624841f10d4545420d998229520bcc893111e224400f820d249e05e47158ac916222b6c5848a7124e22a2a0bcc01f041a493c002868502f21034479880f05460e2c1ca8b111ba22c5a106cb1d03e3441c00241e9a85a00120bcc01f000a23e49ae890111fa2c4458e8b1715421e940bc81afa07e2a2a0bccb11000a23f458b88f9163a007c9ae80050d0a314c6e8862d072a084a087c19b283d0016443800481af12f406b40059122001207ecb1719c62bfa073c10f15fd001600f800501cd023e2898d150f3e1854007826080db1fe40d7400791fe03f2002c007000a023c00f806d12ce20542898b3f0c56160c09b842c80db1cac96488e322fd001e00f80e700da001c002808f003e0fec90188ff11e620340bc91f0838f3aac0ccc1b5043505e609e896d134e14243154165927a24e44958199018a0a42036d381003e2c8c4478ac9000e2bcc56d8aa1161205e45888b1d13ea276c4d8935d02ca1bdc37688b30c76231446083b1204e01b41d787af07d64e0c0fe87fd12761c9c4be8983095215a43a786af067a16fc18f41b3869a44e20a6c13d16c901ee09b91b280db22cc67a88c127720ebc1374007803e223c003807b11f60fec1de88d71c1e2d845fb40079126001a033c27504c5001e447801f00f6001c2058b16800f223c00f807b14e22a84002808f0366001c19a928b067e0cf452a8a19146e0f0c949809f060a07740e98b610da9001e0478005111e007c03d8827036614ec56d8ac90b122c245388aa116222bcc4fa89db13622c8c0039217146e01b452a83c300ce0f0c3f98cdb270636740e3814d0846052403c82e5241a47cc70a93e480db2c445848fd3156a485c51b8af3003e2b24047800503662a844fa89db136201b20a6c7f3029a4e0c7228b33105a1e9c49d406d8a76209c047806d03d22c92036c5890c7a0b6444287f300da07c2033cb2503c23e14182808b06c6019a100c1e106c60c120f8c7f3038e47ca0d9c1b323e105e62568178829b0acc3d4882e80db01b45e38589000e0fac599814d0f4e398a0a6c06d178e20bc416814d08b907a63b7899316e2189425f8137135906ce09e840f12da195431241af83fa416a0ccc945124603142a041798cf639d20b9c09f06f101c658b8071146d05061438ab481372ad423c8afe800b221c0028d4a804f0f6c85a81ad21ee13c2002c08f003e16ec04d888f15e601ec5648b1d16be1034901800502ca05040134165963a05e458841418fce1f6409b896c800f19f4003409b803e16ec447807b011e223c0a0809b15420ef40cc4141901e001447b81af02e5026e2dd888f003e01ec0a0888f003e16ec5918289011e2d7c5798b09162e2c440d98a5503d2026c39f8741156a059451b409b836629545848b5f16221fcc4fa89db06f610842dd8289013619f433d805912d607c451b82b51d92485c41883f30d5507c65888165070a2ad204dcb5f01362c420f4cb09162e1fcc4ed89b1164a2bfc3d181e90cfa20b441782b318a107a65928b0901362c5a0d9c3c3033106be14d885b149e35fa0d6d0b52381066610984d516c105963b7899302c905ce40788f711e5023e443808f1a9d04d64008d20811f023c5af8695003e039e447807a81b31f3485f897a811f007c07380d908061a6434a801f111e01ec0479203101e23fc16280051b92216c8b08e0f10724c1a098c45108ae45848c1828502b20f7a047c8fb08060ef404788d881b3221c34a801f111e01ec09a888f01b2001400f813116222bcc5508ac9163a22cc7ba8a5502e605e686e8afe82e71a6c34c85990b1a1dec2a34141803e2b2209ac88f0d2a19cc00f8cca826310340479152821f2bcc6828b1c8207190c52340f796d62862073c88f00e903664438695003e03644478b17161201ec20680e70e6e2c9439f8741156a28dc47081e10e221c4c646849107c1039e4478695003e2b245848adb162e2c445918673013503762508e7481b3007c34a8b23111e2c4458b8a5515422b2444280d9229e2c9434a801f00f62c744708c8c81b32c5c584801f159219cc34a8adb013716242e084ab095a27d44d88ca711d63c5a047cb610c362e0a010caef157e49dc555401f8136036400f868511fa49ca00fc0d90042200404d8887041e039c32991451bc2007c47f810e803f039c8a280d9004220043298de11d264de406e92b5011e007c07b805b07ba1e647df8cd081ef026c06c80211002221c10780e7228a194c6f080f701ba47c200fc08f013603640108801110e083c07391450ca6378407b8e9326f2037497392b517e6206c00f86d7006a16b42d484f6811f039c06c80210c5a023c44392b51382106a07bc5730a261392073c0dd011e221c06c80211002)))) (q (q (ReplayFast.packedGroup 6 0x354069819b0ad641a40738013213d039e07a83690062066c6f880a9011641a406a80fd01a601042b58063203e05ec0c0808306520a6427b81dd060611ac02a85770a5e14c41c6944f11b62c14589920701ce221c53a8acd15ee2b7c2e9858919222cc45404031804e03f407a8369008202b404f80a901e200c4041832909ee12c42598f1101c20b0456140318026074c4978c19001600c425b909c8653020c241918300aa0b1c19440fd81ea0da4020876304120f7478884b901fa027c44b889501c10f763b183690082437c07a80cd0302066c02d8df1096a02a427c84f70a5a09a68c1826900a9082610482c104890e9e25c83878ada13d21c2d2bb0922343a198c385163903d6198876301ea009a1c2d19107090cc61b480f506620c1a1bac8ff17710cc6198804106d203d41b980f90c02181c30583cd06ea06f41c383a7059a23fc61390fb180a10145f343a796122c5c58e881f15fd0e1e002877506f72c5c5648ae7163a2bfc57987b306f50e164b190bc86f722d4816437581ea0da418443739f1a1dbc2b5434d86d23082198c60b163d0cae4b1862f15d10ca61018245089e0cac10d420380ca0184160824517ce113a07ec369008237c427c84f7034214b4067d18323960152018c03101c2074c1018242804f0da40208307227230841848847076e074c0138245059a0b0422484471b5641a40888df10bea0ca407e8f110662226c06780310962474a198c04106d20c1c0138245088e044416091391842211c1db830903a60b3421784491b5641a46f8832901fa3c442fa889301c200441b98e231f3d03f630385f501a6226c0028b1d25d22dfc4b180fc86530da41838041004e09142238df10c0e044483484491b560b04166830903a6211c61083311e2203341948030866312e439a82079022480a013c3690612074c18383b7108e308489c8041044e009c87481111be20cc43038207111e0824397873323a60d34197841f1d1a115c2b6891709ea14d4721420786d20c240e98374804f0da4184822703a60c1c4238041034e066c218844b1b560dec08b85f5004e0e140328207054e226c002869f11e50e169f0821a804f01041b488470612074c11381a703360c1c225837b022e17d41e58463227236ac44782090e5e1ccc7468dc9004e15b42ac808f0d390dee02080f906f608243998e8d0ada13e21bdc331043601941538dc9139617342618377802203821bac369060e0f241db89ab0796308402090e920d204446f883310c0e086c1538b5901cf039c564437386d20cbc18383c9076e308489c8041059a0b042248447001236ac83481111be215b42e5860709ea009c29a886f24050d361b48041006244bc6da844704890cbe066819b1b690ca625a91d2855f0abc1f3834886472ce4551431b8eaa1c3a17fcab91fa62c32167cb1b163e2224446916485872c6c6618ab8857f152c2ab86e0852f0c84155829685770d8472042ab8ed60a8e2ff910a852f22341438045051302bc1b386032286046a143cab914ea28ec444888b161a367c56f827b90e61062130c903000509560de86a704aa2c3439b876b0eca2ae458d82b504c22b34132889904df29d419e8cd284cb1a9c56f8e4f214909863b58ab90d4e078c12a8aeb161a35e47fa825b9a7a2b7a12acbd101dd093644480ee8463022c2cf42138b162baa108c3cd120e235a0f8c90511ae23540f4c65f037d05ce1b28c1c802f2c7c55181930d4e29d406185bb067e005c2ff919b1dad00ae39f802a823f0c1c80380af05060152080ce4f16d5026e70d871503c6076c437852900a9023e0028b1e80f71d5c5164023959a430c581401f81362b22002c887000a1a1403d808f02020014342807b03e2223c448801f03d205cc0118a55270a48e418d811f23e10406002868503e2223c448801f03d205cc0118a55112629c454582e1163a22dc07f935d15922b6c2c48b09154237540808a37227232dc57f41f1803e001434288fd120223e458b8aa126ba2c740b98a8b116e0e7444788911126352c07f8f2d0046295408091391e0106be19f8a1882e701ec5af8966811f019440a8173011d061e3e589df10b505e613f828508a9047e0028685023e067c18d888f003e460c22a8453058e09ec139827f26d20d7c1918b4f01064d3c0c341738a262054002868517264c5c315937927e905363ab8f2880f70014342814d0462223c0d78b17101a224c479807b01fe1b2494a407b84620014342814d035e2c5c40688f307c6224c5388575111e2c24031817907f601ec550821303e2086451b91a70efe07e419e838706320b6452a817303ae24dc4c8417380a62674815900702e626420f8c231035e2c5c0a6880d000a15d403d821315fe07a43d58b11003e2b249ae888f16121bb416488610e6e1dd404d86fc835f22444498a71003e2b2456d8589111e2c440f88b1d11664d7458486ed035e2cc454541af803e05341188b1103e22c749ae80050d0a06bc12a8aa0835f2c444478b09049a007c5648b1103e22c749ae888f15b62c240d782d914aa0b8c172801f029a209c0f8935d16222b2458e888f15b622cc584806313ea276c4d88210846322449c0800511fa2c5c588888f161208c4126d217146d08c64d889f5003e2b24588814d000a23f458b8901154223e49ae8b1d15b6223c58481af05b2) (q (ReplayFast.packedGroup 6 0x72c64c8a3b0c5a1d8446a8b0d0f422b820bdc4c511164b12019cb03159a2c7c2628023072a0eb41cb8b21151e0b5c0bd8aeb16360bec2c58f5b162a06b42ef8af7120a00cc0e3c8d90faa35da0d6c3951106168c2ce82ef0c5a3b1c65d417b872e2a3c1d68b21098a008c5668b03110603d41178af715d6177c63040f581ea13140118acd1606220c2108123017228ec1a181cb18763c945cf4123943a371404a85e317f9044656688830e321b9439d8075173e2bac0e5858b147602e450e80950bc6168a07ac3ad072e2c847f88a8e8057177401540d39a7a2baa067c87f118102de3af876b161a3ac4581409d8b2e180c79e8c2e80fb404c564407b92c62ba457a862f159500ce482803191ae23541e28d76805f3fcc8bd402785264352006c055135a361a005c04106d2082400482cd06aa3aac746819b0016013c14182750502077c114845914a20604202890b122a180408880b7224e003439884db1499003627a88430f3207ca005c04100120b341b483551d560814005819b00aa07ac006912f096a121c27a8027021e11640c0815d0221009e426831a801b0da404e832e80170144029857903d612443f3823309e900261b48041006201f400687630412437c013805500120b341aa8eab00163a340cd8111013e00cc25a912e801715e41d388090a6a2172004c00b0c02182c017807d004e0154018800d00820da43b182090c0e01ec04f832f00120e146da84b9074e06b429a80cf048a034c1db89ab01ea1e6c90140f5808200343b18369041201ec04f832f0012002c303860b005e180410340d386d2516403d40cf888e0c1a03dc07d004e0154006836900821d8c86f800b0c16033c03d84b51321033e241899080f700341b480410ec6437c005860b1322002c020800d0ec618043038d0f035a1c12017c07d004e0154006836900821d8c86f80f5069a027c01784b5090613d2013c00d0ec605ea006c07d001617d4300860b06d2010401383cd00f61dbc27484df001a033c02a809f020a077411e80d304d24c6c9dd400d86d230841e68369020a0034160844f08062c7a006c09f01a600bc0829191011e0f341b4800d0246071c58f4123813e034c0828053079a17441b48143153208d4227808b079a0da411a845911f6107c6e1822b01ce32249f3400da53208d422783ff17ae003203dc027079a01f400585f50c02182c0188369008201ec16382c100aa0d3404f810501a600bc0918a99044e071c44d83ff0665071e47d840508a501ee0138369184201f475581dd00aa074c1b48041048a009c1e6800b013e0414897820300f6048a07ac3cd0a5e14c446d402786d203d4045804106e6002c300860b0c0e009c3ba808f06f5048e241800d09620e1a013c0f50116009a07ecac915b6404c64840f5801617d430086070c16174456d935d15922c746408af280f7089c03d821a819b1dbc516407d80620da405481a11b6901ee1ff8952806b0da402081c7048900ce1b48041150a01541b48041059a15e487d84f5090600ca005c03106d2010408b8c25019a0e7c04580ad013e066c03e80f50246002c195803500f60cc407e407b806a048c018839f033601041b48117015a1d8c03d8209001a427207ec0fd203e13dc4e5852d150a015201ac03100820da408b809f01ea0e7c0cd812300160cac03e80ad0116309401a84b506620d4c07ec77701f90d4e018839f00820da408b809f184a02b403e80f50246066c005832b006a12d419881890116407c2ad80fd110e393c56f8af7159a174c359432b8b9e12cc904412381ea00c48c6832b02460cac0188041184a0da408b80ad066303bc047432b819a01043b184b909f215b402a817b83ba0b1c755412380ca00c41cf819b06d201040918777111a36ac222844d22e22bb2091c07d006201041b48117015a022c61280fd95e62c8c9ae817a81eb01f402080f51c92154c2a487370ede1dd43b1877709e611bc70340f5808200c41cf819b184a03d2005c1d3236e002a07ac0eb01e3224473e40eb8d3e0014351407d81d600c40208369022e027c05680cd01a600bc1cf819b096200341a982c1096612d403e840317ce048c44d407d80620e7c0208369022e027c05680cd01a600bc0cd84b1001a0d4c16084b3096a0f3403e88fb120e226a075c04106d200c408b809f015a0334069802f079a309407593a100a903ae24184f709e61dd42b685930a5e236a06ac5370cd103361b480a9034237c2041cb1716123c5c5884031810600c43bb9432810700c4041877727c1020e07a8083015a16d49eb8533108d020e0188777011e03d405d83690082020c81181a701e1020e01887770ede464404380fd01ea0da4020806300c203340c0819b030637c404580a901061374261846b01aa03ac6918b1e81d72b2419580eb17a6199a195cb230c5a03fc07385a081ab06040c191910db64d9459180d515e605ee1948ac881ab0f3422782352419020e0c082690eee02ec06a8083090613cc2bb852f0a4a4d94078cb2302f503560c0826903061ddc3b787750176004c06a8b2301e213cc85a852f26ca05ee0bd8af28653039c19585a082f72b9c67d8ada81e3034c00983db0b0e4d940788395076e0cc2078c1d32419039e2c58589159d03562bb84f30b0e1b6a069c1d3079a4832018c0fd01ea0da4020803100c6) (ReplayFast.packedGroup 6 0x10c46b889d203d0b3e38c80b3015e051402985811ff6229480f40bf8e3202cc0578145014e02fc227917103ae0c1416788a111ad0b3e38c87d5065905166bc80550942236a05fc719016602bc6728485096216bc6bc80bf060a4c2c141804311ae227427b40bf890a1c641b28ffb09ee22ac6a3832c81673394023830706163b5c2d985b51ff635e43328485227e075c455844f1146018c0a292aa808f0f0c1678905120e23d44818047001e004425b8719017e120405980a711160c1c7dc83511ff622ac45680530b6a266c24c813911460956032841c81670b3c25a88f5120e241412a888d111602cc25f40bf896e1c6425a80470022003c167890311ea241c4828255078602fc25c80431116135c534838d09a636fc3e6888d113a227c20e870f00c6228c61e44d7859e0f0c02380852089134e1e183910456013c02982790cd22fea25fcacf15a2393c9028abb0c5e081a25cc047059e0f0c0538cd1060e078c4568d790b6512de16788f51cf112d60238011001e0b3c47a890705ae120c5b8902924ae1c6c7424481808e003c1e18bd3010a0b4c7dc4047859e23d44828255008e0a7e446811f85ae222c56f80b39c9e039c9028ed0808f02cc5fd82cf0786011c4d687e1015e047c7c288ad01af1c342dc404781ae02cc5fd8481008e0b3c5fd8903053e1fa4250c5350b5d0a7e5a180af0b65011e1678903120e011c12a83c3115a22a42ff8305023e00fc0db90710fa6098c14f824489030b3c0598bfb078640441c8817d11420c1c08f8fe10a6a09d644f8eb881af02cc5fd82cf0786014c450811e81670b3c12a83c3119a120c7e080b31af209d449840b381ae06dc13a80b302be4112059c0b300aa0c1c7dc853311561c3a167c3c311b2120416784838ca20b5a240c3c311ae236429b844d001e11dc6a380551e56021489f4477809e3eea167c3c311ae236429b844d1f8209e46bc805501ae057c0db8fb884ab0f0c1b38c1b060a0c1c16b80a9013e0b3c13a805504aa235c29b88d8889f017c02e805b07cd09564458254859f0f0c2274255920a23d457b83670786306c16b8aeb159a18bc183808b15be488412a80bf24662c0a12ac90711ea2a8c4828af712060f0c1b38307013e02a460d82d7060a0b3c51d8b4317f63f04334853320e21c3c3a9825488c71594864444fa2c64042226c3c311ae23645d489ad0fc6055425e81db0455112e5538a07154a32b452f444990f64712223c8f91f6a07a446b41c7838e00c2222c58b18b110f60f09350886b0b343ba8d8a838f2d740e344338ca212048c0442d8cea2daa213c6350b39106e3eb888520821672208c77317650f8630283e0881719d44d043fd8cb6413a1f9d1f107cf221c8d543e18ee2335a1eec1cb043d0f6e81c865b050a3ed21dac7d719050e9e2fc8bae870f180c0208dab06de1b3c0318061203e215c87d81998332091a1c2c1610cdd0dee29685330dbd0dce0578fe886ab0f343eb908486a714cc18584bd0b5a19a211cc88b111a39a40d391fd07de018c11c434da03e018c72483338db21b840ad81a88663022c05685a11599096e575825b15ed0bee2f282fa865f13fc3fd87888657244c302924286373fcc0b087150a6611a42198054861f27c400289f885f715947a142f98e0e48da174c18302310a4e299866c84d317ec77b423394ea2a3c1708232847b331c50e42339d2e2a8c53a8adf24aa2872117ce3d164108a674c800501cd089e23c91d484370e441c5817d1ee508261f1838b1d2d039e10480e71575082e5b5820981ce363a103ca0b15a2331c54a412d825a4aca102c7f70e49080e34185710db107ce5518a5914ea412c59041eba2ba0e320d6caa314b229d47bd8a8e82f74c2c02a41118186176c67d4093963e0b645818b2110f6131404980ff11120cdc1d68b0d05ea0bcc372873b011606f40e58a3b11161dcc56f8c1301f607bc11f85b30592451207fc30f0066180c58184c5154603fc58d88891f562c346168c75111612a456f40ff964200cc3018b0311061ecc07f85af08de2b8473c40ff96422c0c3d9874515460b640198603110627e44db811111122c343728567173a2b84036847708de03fc4898af70aca16d404582f5076a24a441941238c061a1a07fc0330c0603fa088c62d16422c0c3d9888311122c3440f82e9119503fe3438b21160600cc3018889161a207c0de86e50e8a220c2628efb11162b7c6098fd3181207bc58a87f101f6273c8a2937901fe26744c740fb95d6131c6a4403380662c7a07ac7b520ad00ce2628023159a2c0c441817b00662bdc01d859d0c5e00da01dcacd0b1600de16b8aea806700cc262802316060b9c07a811115462c3417c87591cd203ea019c17b098a008c5668b03110627e44f089b716360bec01b8af700662c849d687b30dfa1c0443986eb0dd207345a685a2806f2b3444189f913c226dc2b2812309a62c3401b8cbb173e1ed43db88730c7a36842d14037806e220c4fc89e1136e06f40e581c5039a28ec1058a7500761bf4439863d0b46394c6d0403b93f227844db87a10f661ed45908c730c5a3a0446d8933072a315401d4123959a220c4fc89e1136e1c643728ae1173a01d45cf87b515d607143178c7280672b345818f5b162a05ec2628023110624145df8aa30066048c446860914ea3bec4458cd515be))) (q (q (ReplayFast.packedGroup 6 0x1c440de80ff14762a3c2cb8445143a07649ea8aa2888b2a3c1d1887f0e2206f407f91df147503fe5478597111a29d429e870f0e22125424681bd03be075402a805b014a16cc3168665164208ec5d280ff088914f654786f70f0a118e3d08d531f2e2c82222c33b1439105e3878711289e26f47e685510f31033e11780ce87ff07bc83142218e7a24f41108ee2801b1dac00642558e721fdc29e882c82fb018c12a40938f8a37843e387a10fe220143c888030ffe20dc41d878f10020fcc0be8177088a0ffc0498b011616105c2318a5716162c040bb84590ace28e41b58b1c882f1b945398391082e2ee48298a38812720043ff87c71bc21f143c7880510060fcc22283ff02ee05f441d88370f221e841f18b0d14ea15a419a8093082e2a3c170856d17722db451d456da7be2a3a049c7c70f8a20143c8880110060fcc0be8de10f1e11141c84033812600ca2b4c45908c70e4420b43ff87fe102454743ff8f420ffc590937b111a4ba2222c177030a1e841ca8ff30e5a1d242638445111a4ba44618b20888b0e5423184448ab701ec460446387820f2c20b4445a2962bdc5908e3b1195106e3cc85510f390fd629985b4852f02ac0b085b2849b0ad43a3821e83d7457448186631fd9045e3018367015a045a0eccacd0c0639a48398af71636222444582ab03b22b7a07fcacd0c0622fc32e829717b22bdc52c84931df62ae40f5842112222c6c444888b01fe2b7a0f5c29714b2337455141d9959a2ae445f842101ff223453a86030bb22c34254873f0aca209c2668d3b1fa611bc5758b151656048c2d78a59228a03fc3e88e8b240207644c741ad9546064c2f086a71c9e1ac2059caf7002e2ae458680b3159a01d413241018c5e2baa059cadf002e2ae45868b1b0e7e2bdc2b2860301662c3425485d91b8d02ce57b8adf1d72034a00bc777016629642228101159a222c44685ff1df6240c48381ad1112005c02086cf00c60b0c45185ae802f040456685ff0eee22240598a591df6241c4468a7511162b7c2228af7143a176c00b824c835b02cc52c8101159a223453a87770bfe3bec483888b15be11141b78a1d018606b41268eb91dae123c6e68d0907c607aa126caf715be08f60888aea820305cc2cb82d70b2e222c1148777016629642228af715d6393c317841b1546241c6d5918e81671ddc1b2888b15be02cc4448dab111a22c450e8a750ba217fc302822900ea0402059c88b120a240c11e8acd111222342ff8b0d016623445ee81be847b24144458597047a0934727423d91162b7c4828af70ba6165c4838aa3008e2a3c444807515d618bc11e859700ea39644458b0d15be1624020888d032e29d41fa8b028837165c210888900ea222c56f877714b21114231841b1b56240c4bb860b00821ddc9228ccd002242ac03184c31395118e5758af70c5e165c2b64445920a181477d441b911648821fac8810c4d07a688781e9059d00864458020841715a4575402185ae199c01088f5008e18b4073820b25e10d461c8838b02fa1072161c3f5203d082e16b8667004223d456682d70c5a0084333890311ea039c57b8e4f15be174c2e186b10176062466682c280430b5c33380470c5a156c44584450416283c6d588890041082e22282d70c5a199c023855b0416222c3b9888d08c60d4416b8667008e106c5678a471cfe282a20dc2d70cce011c20d89ff0222292220dc2d70cce4814073862d110a0b646808a0d231e3bec3078583142a22e420d8e5f1421160e3e3880111ae21642bc915c88c70b5c2ad888b01ce36ac4448e73110e2ae456f8c571619111616b855b1116039c4468a611bee36ac444936286a3299451e84451401082e44583511caa0d4410582d70cce011c31685831112118a2c1cdab111a280451e8c5b14c5118e10582d70b062b8c5838ad508c62aba2c1ce7305ae039c1a8820b0ab618b45298c570b290d46105855b05ae22241a88dab11164a142c18887157116566628ad88b07221c1328b0c86a3222c105855b05ae199c023862d01ce4814507835113fe221c8c74581a65e47ca1a8cb6b06a115be6c188d68adb2bac2c592f0881b103c20683f284170b5c2ad820b158e18b44458aa5157a2afc7af8aba841736ac446888b14124814530820b157515ae07388788ab7221c2ad45699cfe28722adc2d71d89155e32980748a930e34707815500a904a62fd84ff0b6604a4052805a8a8340ec5b8805a8a770eb4677432981ce39cc010832926c514ae12f83908a432454a114519880a100c1f944ffa246465a278c7110e1e078c24a805489df02bc32e85b289db0a0c0f344eb96424dd446044e98306408a1fcc3f907150a8688982a100bb0fe41f9405b80b601720bdc88926a9017e1ae8e41230605ea02ec05f00ba0fca273c03f0485139631a8cdc89c302bc2db44df834e181c1cf41998ee6180c446803f0332091226ecac90c6a2b9a26dc80b10120fca26cc6df0dba15f4309435198b2291a05fc351017d08562fc8ea2836b06d410a44d7815a17f477a44d3a28a4f5a25fc36917a912e63b78bf0878f00c44d68661078e236225bc3610933244c458448195364dbc056938d2245113e3e6844391aa1c3c2998c14859f23643308d46828b21e437293a8817f110c56940b3910e02fc38c80b3015e05140298ce50b020b3c182930b0506) (ReplayFast.packedGroup 6 0x221c14341eb920607ac6254211948a2a4c1088a26894f2964225cb03151e2a8c4e38a3a8887290c53c8a25138e2a42108c9c714f500865238a2914fa271c54a401588860844481802111b234fc8b78fed0f8e0d4c443888d002a16cc2ff8603050d00564468d5511122c14443927b11160052221c2111206008446c8d3f22de3fb43ef87c706a622346aa88871112222c93d8b050886005600180150ad5110e44485b30bfe16dc4538603007e3f5400989f28113022402d43e9873221e2105caf704162b321eac40508a90e6e54782db14b10e6653f8a87117a2b92109c213159902fe0018878804308445f5815f0fbe35e45b083530f8e31047f987dd0f42221c444888d1116393c0738399004211dc2ca83070ad202fc0098043114e12745d0402184221f7c6bc8b6111160d4c3e38c41110e223444487a107d2039c1a98b05000600821ccc2110fbe35e45b0888b01ce0d4c3e38c41110e393c4448b05111a000c5f5815f1fe61e844818399073602fc221802180420f52221c88b1112223444384a726e511064438c1c817f39cc2ca8307159a02fc58689a908950e6e10887df1af22d8444580e706a61f1c620888711122c144468beb02be3fcc3d0857307360fa423b8595060e004c02188a7098613da1f4c88711122e2a1ead27b24610e6e001802124f615a49184399910e3fcc40c858709c6004c45884771839084644588871206235446b862d06a60e640298a4b0cbe1954331852f01ce0e6c108829d06ca22c42e88003002e2c0c64e8acc8737240c44588871c9e223431683530736110445885d116062b3464d8f3f20fd0e6e0b0829d00420f5a1ccc8871206235446b816100aa06fc13e88631ade0e620a2cd55028a28c21ccc903110e284c1cc86690bfe34da1ccc8891206476407743538fae1d9448184428693069c48a8458855f1d9c2cc4265858a100c22b42618a6e3fcc2a44231834e181c37140d98cb64a1a04dc7cd18ca03641a940039b8622141328a5501364d748c88003135a12f4118400384ca4d746e1888514aa000c1e68f610c2908c61328dc3110a29549ae800320ce2c7a001c09b04ca370c2f1888514aa4d748c8826104620f544d680028463370c442826514aa08c42f18261104e46449ae85e500fa2a8404d8af313b626c498d830b060a28dc19a834f056a2864996934f03260d245458f5708560abc1f483990736391435a4349889a2fa448f423184c2209c132919126ba370c4428a550bc6179404d8349135a08c4216c3530e2908c66e1826514e22a844428a5526ba0f0c54581bf072a09848c885e30136209c2f2807d069226b4579871508de124455a82fb143208c44e28a368463370c13285e315e6177c130882723224d744428a550bca01f404d823120ed000e41385e515ce2bcc38a8353000606fc48f84911a96223c55a8675214a2c221a4c2651b8629c42f18261104e46449ae888514aa1794573809b15e621a41ea83490c322864996842d15b6224425e93ee8c330d8c4cc45e5800a247c3be434984ca370c5508261146e0ad44428a5501364d740288a710bc62bcc2f28a1906f2401c54583e5069117961ea80a90615026e30a888f0c2a224c6e18265110a29548c881e1146e098458487410136219c97f409b84ca1854130809b16221fcc257409b84ca4d7430a8dc30bca2a2c4428a552322078451b809b11f62a84449888f1ba918561328b1e8bcb099458f82651b864d748c885e50f9a2c444428a5503c228dc1308867111e224c5848a710fe60e0a2f2c2651b86219c4428a55232207840f1935d089a09842f185e5104e247c51b861517f6055402a85290a661c3c39b86191622223c4498b0914e21fcc5c4461991be1e5a30ac26504c2209c9ae8dc3110a29548c8844d0bc6179448f88e317a517966e1826523224d744428a55089a23ec58f45e39b8609944428a5526ba46442e58b1e81ab236406a88d68adf0f542b7453d920e0f344bc853d1a8d09961328dc311024aba238d10f059e3fcc0f842ed920a29da132c2651b86221437d426585da222c132416b815205aa006c76b0b4200341ea859484cb22242e78261104e370c44682650136221c238426580ea011c48388f515ee2c341328ab9002e39aa2e7c90503e216a41ea89ac84c309842e3cc8f162d098613085c68b9b0f345f5884b193e0c1a2e3cdc311020d569578afe84c309846e1887d163a0bb6443937484c309846e1888514aa1d9448187d711aa235c1768a3f17610bb63eb890311ae23543b282ed1fe20f148ae802114cd0bb63eb89030eca35d460a42618fae0bb43b282610e1d0bb63eb85c705da340c58442ed8e3217340f08a3706aa2a8458f88f7089a0bb22e3c7d706aa17340f1870b0b8e2c7a2e6c7d71f2a098400188f7163d172e2e583d307aa26b42df45cb91f216a22e3cc85190623dc0df85330a5e1c5c0f0829c8b7f35dc7da435386a6236a04dc44d0f9a443c5d4800302c2026a2d4c8d711b21f8c6bb45a18fc64892222c68f0889167e3b28efa8b2b0d9c8c445838f8a39b22b4c365060d14f61b08a2e88c7118c16b915d0a2e36fc2a880212425118e3ce944f137a45740108dbe888b1a441f941d98bf6243c77d410b96422bdc6d48aea81ff2a3c37b878508c603fc173870f092a076459084170ca23b5c0858dbe83b3)) (q (ReplayFast.packedGroup 6 0x5a470d81370fa245143148ec10f260e4c1c891f5030a2f242e480ea82d3386c09b81690a56058431241699c3604dc5db87d10f9a15041b6805b1fe6057c0b440ed9c3604dc3e880ed0f2618ac3e880ed0f22386c09b87cf200a29a4002855d07e62f0c19387210aa630fc80c8a2f097a06d41b087090e6a226a076c0ed266d0c9e0028f990f9e386c80292eb1bde057c183832702f90db62a085130c56055409f80550a06016a174c60122150a6e29b845308a2056c13f805485130a6c8ca4239815a419c1af917b226635e20bac6dd0dc61a3c05841238156194c2d9411791160db40d383ef05d208e2070c0ad06ce011414480e111163abc24a8c1b21d60c22070c11706ce180c66f81750246470c0704325815a0c9223cc9d108f1120e2c88fdc88f327747ea879688b70edc60190cd232a11621e2c443078a2d746bc88d4888723643328d4687d302ac2dc43af87f6114a05bc7771636296405b8a3a85ff45142d785b323ba123c40e4171800a2c3403a8ab911162b7c0b88045050e0a24301911f045702b47a34171800a0c841a38b0315ee3d0438c800500ea1fc4043877300ee0bfc2f586030bfe2b7c01f8a1d15460fa41b28a851d2a064c0028b150ff61ff4059835313022c844f089b70c2e0c3c58180c31a6631dc81f863f0c820e541d78a8f127645c41158b33023a19f41f6817085ff02cc002871900ea1fc404380770422110c1b282ff1641110e059800516420fa438c8075000a2c0c58a8d3318ee18b41ca85af0b6647748b8930b014e110c40e43e98e3201d43f8808700ee00140598b2104220bfa1a3c0870ee60b5c2fd890f11620b5c1b78365068d01de3b9836b1f56244416685ff0332019403b429986ca180c056902125262d9c184408791120b5c05980050fca021c3bb810905320d4e581887b16410a6600280b324b608441a98f3515be46847fa408785ae021c1b7836505320d1e13492370c8e4ff214cc0b311120014043836514b20dac16b888b123a0d1c2ff8efa810f0b5c444808701660a648a58353000a222c92d8211068e17fc458891d234216bc2d9848f23ba121440e80851b9a016c163804103a2091a1a3c00526450a66059888905ae021c44583e922e20d1c458888d0c0617fc14c434787d2001405982d7010e116c48e4299807e1f9414c81dd228a11e492b85b7099e016c02a8509068e38942c2914d2732188a23cc00514ea287457b89d10c4219cc0028adf000a2c344298ab888b745c444f830700be029c3278bc100b5021e1f482d70bf609a491b8647116222349cd91dd010a021c98591710a8e110e244805a810f0b5c44592370c8e47740438889000a2b7c13485fb1b9a110c31086c7199a2c5458d8b0d16062ae43f98f40888727446a08545008242c21f4c353016600141ca925b042245cc58143538166001459042ff954629644c08b38854b116422881771f8502ce05982d684eb01446c192d2816702cc69c82a504e90bf60ae828106060f5a152c0b31a724e6c44f8ed6816702cc0028b148167001400a8b1b054a12d4328800514b20bfc2d78ed723ba04dc6e682fd160602cc64b8a3a8167241400a80b285ff227c15242118422001490e801505ae165c1a985ff11122c5458d82ff185d0d4e1088005243a49ec2418047054a241416b80150b5e3b5c23791dd026e373417e83530167222c44480b286a72964436886506a62c3c57d8a3303961d1c381435390ca28ec58d8b030f461d1c65c42fd892a26b48af42a589060b5c22d88d90c06457417e849e8423221c1084221a2b235e43f18fee84232c5445c8aea83d70a9410c4103902a205c1f9410182022b3200ac88d002900864418d42802b008408180150ee60d4c3b8804509c6222c75781eb110e129a081c103042100861088021002a1dc43b9835311162ef45608aa5144e29843658aba842300543ac94308207008400a87710ee60d4c5608aa5144e298437284191b2d00860818549002a1d641a9859700060884446821100423fc45df8d55160a0fa2010c211110e22342a4888b1c9e0082108c0150442240c10842278cbe2ec2110c887002a1dc455c854915d608842218549002a1d644458c471c9e49fc2cb8003044d110e02380150eb21dcc1a9888d0ad1089e3178d56844300543ac8b0d06a62c0c00a877308f20d4c6f9421186c20f342e688d682071524081888b01cd040e4468bbd03d6152400a87710eb21dcc081888b152a298c5148ad5137629f2081c8730b222aa45158a6508322b8a06dcadf0b222baa010c021177a00543ac8771110e498a010c88b002a1dc43ac877301b607ac35c80db03d600543ac877306a615a406d81eb002a1dcc01080db03d600543ac877306a628c406d81eb002a1dcc0818a5d147a28844e38a5a820700543b9854901b607ac25486e5044628ac5118a1f0b2242a206dc0150eb215243b880e701b63fc49b180150ee2000c27180e30eb21dcc1a981031392267c5568a43144a27b45488a5f155e0b6419c912908f6072c7c083ab05ee0244110410381b600543b88ff11ce61d641a9942b1206036c7f6862d002a1dc47f88e730a92000c11340db802a1d643b8877306a6036c10884430ad228c44d08103152915a6541938915f1110e2218aac842308445604549802a1d6448191d900e9138e00a87730ee2) (ReplayFast.packedGroup 6 0xac43028771121e22c42be82730b6a041c5d04273921e1dc4445888905621814458857d110e1214247856b07c2041c086826923261b8413985c980ca01843524273a34e0afc28b942f104a20ec139879c8ad71be40328555234d0ac62be890f0ee21814021888911160d32084c57d121e2814696886281670b5c263408799ba18b47614037962a2c6c2e480b316061b9c444888d161a29d439c925d006e2b3404385fb021213bc445888901660d1c06d82b112260cac02f84811ff2014c339856a856300dc56680870bf6042427780b305620d4c5908b1516362c0c3d1821126ce23046e885050c5a0e5402a8d730b6645c4244805a821302cc15887e5006e2b3404385fb14b22c8458d8b150f2a2a8c4898efb021222341a982111112222c58680db1539185632d89051ae63bc40f88535037d02ce01b80b31599021e01b8acd010e02ce155888b15be222479a4087962a2c6c01b80b316421e9457b8acd0b922c0c1a984491a662bac316808714761d1c30a8ab90bfe16bc2378e168c2b1d1c3d28c6a865b112457540b395ee02cc4448b0d065a28ec00b888b15722b7c06d8e4f22390cb658a8b1b161a223490b8a74806f00dc59082b1962a2c6c2e4832d1572222c56f888905622c32196c889002e223419645e59e822c322f1c4b714b100de58a8b1b0f4a165c0018211118218d401b45dd943a176c76842f995be393c17c443795be10dc53a45cd910633022e4c889191e50c444393868b5b24140e345a38b3229a431286290a9e0fca2ccc13d16e916560de82f68b270c240f18bc9060d16163d986fe8aff12a42ee8e3e885b4bac4cb850d0f92193c31486bf027d0dce6bc83d31af2078c1858d7903c619944d685ad0e29088611083731af2194446681e308590dce5fd8373135915b65908b03161a008c98645018ff214022b5c05522461b6429685ae8ad321ec84a455b9e8220a4695454d8e6e358a060c1f91ac100e601c80c08a93243c2fd88b084570d8c115434f869e306a084c109246d150648a82cd0a81151e8918fe68a8315f487a45138c6e375a209d123082514261f985038aea1382278c33b1e3d12fe34884be89cb154c2a6862089c717646e944e191fe45aa26dc05f108e057c33844cf917e13063d58887130112d648a84db1f4a12d225fc405234912d626d83f3058a216a24fc52f0afd1266303898688db111447943d5833e0f5222cd1e312ba11121fec90907f9110e2fe85b88853069c48a84be863f06f418f435786ae126220ed1230b71062e1f6818b085107de3a58d30818307dc06043999116183a0b6c60320e500be221802f221d03062ee84a90b22171433f80c102d90c7643a871d06390db61b6839887df09dc3cc43899002413c3308d77278a0b3a0c7cd31031e319a1c3cbed0fae2ec474388dd03be35da1b6c00524f50cbe70d84f086533cfc1c3432791063512015c33f00550c8e43a8e10863f21fc17942f98bb61aca12ac6e504a903f659180fc85771c649f842a380063c9a120c6ed065d050e2ed8240814f1ce45ce406d8e7201b202dc0a700b504ce099805a827304e402d40a18142016a04fc09f00b504fe09f805a810b021402d407980f2016a008c0110285003e0078142854300642c48597000600742d142898c5e369211dc0ab0cba124c2dc4209898e2bac56684e51545081e3b682a2829f05640a7852a836b022c2c740cf8f9a023c44384c70f42033c59082ab0006081a067c12d110e1f340478e1b0f9e1f143d080cf036a000c2638b21040f2bac8178acc819f221c051808f0f9a1e8406741b5922619742fd81a51dd1033e59084c7019e2962096c7cd011e221c26380a30f422964076c3231641035e32e81288147221c44680a301da0c843e782250086401404787d11c36222c09680d701ce058c1f18209071a097440e812f07e640ac38687091b3e18142b884fa82c72c3453a8aa31476287456f80c303f227f418f40d7815e19742fd80d7205504b63e780ed0f9a4014590808f098e386c3d0812d071a05541b980030ab504b607680a30f9e089480281b511161f141908043011e386c0be8593047609743c98389083a06040bb812d00b6058c8159007015e229c45280e7203e367a0b1c7cd011e393c70d870d0e1211b426082a30006199c03d920502c6081c6518acc8477028c0be87cf01da0894802888b0f8a0c84021808f0fa2386c1c8821b02aa20743cf837320560c1c88480e70e12229c4e58d9e836b097c0ed8d9924c20d42051c0ed06421f3c11290050f9a023c3e88e1b0f8a0aec1b08d6700064f6c84683070e1a03bc04580a3103a244c02d8391071a1e4c150888b08da393c258832881db386c446832101da3fcc0af8ff7060d03b604787d11c361f3c3e687c50f4203b4800870d09c24f6c190888d1116131c00180e7272e460c7d080ef1226393c03d9205118229cc50d8adc81df1164144845281db0c84052c88d1fed023e70d80ed014a023c0da80ef0aae133c057870d1f1616ca0dac889011d05a69e78af6814b00143e68b21014a00143d0856c81ff08ec6b28a8c81db023c05ac7d11df202d4007812905ad02d670d80b5111201d40578268816b386c4448075278609a40528005016a17ec17c80ff14b102963e88e1b026e03b404782d7228a05a49e18269025202947eb852a82d3))))) (q (q (q (ReplayFast.packedGroup 6 0x1940be84e50aaa40146968351045a45120c7c33d0e7a0ad43d9881f1b0a07243fc818e841322340b680471cd5076656f8af71c9e036c2ee416d911605b20ebc52f09e505b658180e1009e2bdc0b68f3f163600dc29e8b2106a61ecc5868ae11b5211bc575922700e905b61b08b03161a28ec070804f143a223453a834103f205b42ff8f71163600dc29e8b2106a6075c3d9881f15c206f423783050b5e193c8c141d7865a2bda0b6cadf01862bdc2ed822900ea171472785bc81c3223451d80e1143a222c56f8ab914ea122c73c412d895239e2070cab9111a29d40eb860301c22964096801502da1bdc019416d911a29d40eb80e114b228ec19c812d002a2c8416c8b030eca05b455183ad03b208448de820596420c7c38841d983ae04b4581876502da2a8c4468a7501c2296400a8b210b0605fe0de908a825b013c4468a7503ae038452c8a3b0672222c57b8ab915be176458d80370e9615940ec8aa3056a222458681f9095205fc581812d040a371c38a420594762a8c15a874b2241080e5a18dce83b300dc027888d14ea075c0708a5914760ce44459175164221fc57b8ab9163615943a582d90c062b7c2ec8889161a48a406784a91b8e16d476d871483af222c55c804f15ee06ee44480d395be2c3403a80d2833b02b42c9417f83f20ce41ee4109884222fc0848a74822f084c2ce40fb95ee2ffc58d404f9476013c55c817f11122c3407d888d01c22874445811681f7013c55c8a3b01f62c6c0bf8889161a1d0c52c81d90eca3e420bfc88902fe2b3407d8b1b002a2c84487804f00ea2bac31a819d14b2222c15e859f1605067644580fb1636243c446804f157228ec586874315be045c2548a1d15361d9463a417f809e2ae451d85ef0c1228744448b0d111a045a0b1cacd05ae33bc575411794ea2b7c13d811681f7013c07d888d050d051650e8e79022f2b7c4fd8a7481f7013c022860911162234444811715722b7c58684a914ea28ec3a589f9136e2784551822310ea0cf40fc832316da0fb41f58205129102de37b80371572222423c89e91619015e37b8ab904ba143c3f888130bc9013e3028889161a058c581804f120a244c4878b2106a62a8c05b8b1b006e296402b80fb098e01d413484ef246e2234247848500aa4bac02d825703d6075c0dd40fb91122c340b1804f121e241405b8a5916062c841a98b1b0f66207c0de88c3072a24c202bc7b3207e4b1a027c889161a28ec0b18b030dca013c3b8803700ae29644468a7503f211c41a9814511162b7c0bf92c705c2067403a80fa833b120421b8a1c82ff18141b08d67219a0edc22d907126020e441fc81a7269e3f841f986470405051602787711636058c581805714b200dc2388b2111122c34302888d1cd6207c0de88a5222e401c182815d0aee051424086591e45051658d8b0300ea2b3459087b3098e0514575405791122c340b1804f0ee2015c05b80370b5a112a05bca3b16362c0c7588b2080af0b9c0278771006e2efc05b8b20809f22245868605009e12dc734835700ae29620b1c6050ed6058c90f85e3009d058e3b58889161a28ec489890f15462c6c01b82b50e82033c38881bd111a09ba0a2c63509d504265518b2114762c0c0e5908a80af287453a8a3b0e32015c0838b2110fe04243b8890f03b2487c5668ba31605042659082e7006e48bc067876b243e2fc448980750411041e00a85ad006d015e1738057164200544828037243e2efc25340578e3239ac43f92c714760b9c02b8107243e2c0c2b38eb10f422c6c502877103b21a2486b410794ea07e4173839b086d015e4898056814b1e643ce85510a2d028e4438e59098e446448283c4809f1814444804f021215c42bb88b1020e221c05180750c8e223401b8e6b183a40142cc8fff07e5028e302888b111a222402781090ae215dc4588107110e00dc7358c1d200a3fec7ff8823203a1e5c7e684f6809f013c30288b115361102027c1090aee18144588107110e028c4448371111a222c990804f019e1fac052816304f20a14492404f8fca1fbc027828304f20a141858e6b0716086c1a8839124c226fc030808521b20042086c38b0812101c1f940a39fe6010c08485710aee1814083888906e2223444580a309ee130c235810d1872033c2d48afc821b004c7f9888708ee13b402a830b04f2402c32d87e5137e086c73540a391123fcc2bb8887028a043433580a3059e127430e9346828b3fcc0098487090a11dc276900b06150436444810d0c2a173c2c3410d8ae215dc08682ab019e01d423a866e821b1f949a392fb0a2e26fa084c6051162221c08486e105aa2224445834d15363072084c605116204247fd88870c0a34da084c6051c921814444888b203d041e3b8890f0afa042408380530a6a0a72083c109020e0ac43028771121e22c42be81450a7e1b64086819d034639241f083f308ce28143f3849c828b042408386050ee2243c45882b106b62a6c2be8015110e22244458075070a19bc02781a3053a1b840a287c50b92469c15f8824828b013c14e84c7093a2f840a280131c5a01946fe817d1a59051600180e70d4a15740a241099f92243c2be86050ee222c41588ba1021a1b842a986e3020e000c1ad8a9b002a221c444888b00ea388c26380e70d4a004c030818502fe39ec8d38825028a04243e48ffc820f) (q (ReplayFast.packedGroup 6 0x2764468c6314e901de4448365111a05b408f40759f56005414c812301420f646f0805505924e4a02cc03f006616cc02c8a1d0246378435f8f9b1e0e02841f3825f027a44041c940598066223453a803f0b66022c0068fab15462bdc445814315bd00fe44480750bfe180c01f800d013a0dac02c82cd082201dc153819880b3027403a8597185e17fc55c8b0d0c0600fc50e800d163600dc8ba8b21111a29d402c8a59032e0d4c58187b3021600cc07d86730afd03ee310850d00bd027603a8603013a29644468058813b01d404e8015006e227c017409d80ea180c50e8aa3161a17fc55c8597185e26dc4fc809d163622340158a74813b2c84446800d0ee601d42ff8603007e0d945428af70b2e30bc55c8a1d15462c3469e8aeb006617ac53a817113ce2a3c8c0842d0d42169203ac09d0c1617cc50e8adf15ee22244468075047a29d2072c32114b1027655c8af7073217dc0dd4059961a287453a85d115ee165c2f585ff013a30bc55c805904162a8c0c9908b18c62c845478015006e03ec33984331c9d01662548a75143a0cec57b82e7001a08744db89e113f206f40728aa30326050c4a3826d13720bbc308842b07d60fb402c8b3312d224ec15c85610e7e0e9417d40e58952287419d82d915ee0b9c006818f163600dc07285650e7e45d42668b2108de21fc17a839507462a3c11180330b6e37342d1422395ee2bac1178f5e841729d410585970bfe30bc55c822310fe2c8400a9175006d082e03a820a844716ec5868a1d067600341b582d90ba21314254860f05ee0bcc1ca80e512220b3403b822308a103960458af71636159439f84cd09a211bc07282f9006616da111c2a90331086e2fe85f104cd08460d383490aea37ec4308dfd1fe61d220ebc80f088a20341f9871103ae1c52104c9db13622cd20f7c8fd11e614642818575059610ec89186de83cb12fc25a41e388ce15620ebc8fd033e0dec0028841107e0f5436f86e10b4e0e120e8c7692029072e2a78fcd0e2906b63b981731161063e7d5877306d60b3430185ff1929062644389f882fb1d7480a408f892617e42da4033800a023c581862d001a22340198b1b05ae19448a2864716422bdc3d9817d0532180c1b7888914b22c343728739103e06f467b8aa3058e222c56f818918262ae40f785650bb212a48e341898eee010401a8065058505f600280331636023c58182d70ca22c843d9864715ee4514135864f001a223453a821d0c5a278430b830f143a222458686e50e7205f4210836b058e222c56f80c303122ae43bb84db14b20b6419d8da3103d062668c87f90fee330c33e894512ca0adc63e417d96062c6c50e8af7164229d455187b3001a279c547850519ee2962019c2d71112194c019888d228a191c0b6c005002a00342ff8fab15462bdc590877314ea222c56f8329143a030c19f89e7151e141452c8c6907c63ce46e685b5090a04fc0e883ff133900ce002808f16062c34372888d001a451416480150ee629d455c888b0e76045c08f8a5902da180c019416d807e09140f78c12823f1dcc14c803f1509045e0b9800c811f001408b808f163e00dc3f388890aad045e002811700d2077c8a282d7163d045e0068b1e8213157c33b86ae820340240f240e18bd2470c76e85b517b2010c02d80550966075a060c67905110296140815d00a9021e44480ce809f3efc0328fcc808f25ec3e6944f0e1e3f34248848700ca3efc052400d809e2bdc07080c10ed6021c01b82ab159a04243888117089e241c08f800d008e494450e8101111606b208fc08701c203043b58037022e0424388870f090e124402782ab08c60b5c20b4117818203843b58087006e0424388870f090e12441558117137a0b5c052411781c203043b581090e1e124438882ab03c60b5c08b888d111208947d08e6a822f013c07080c105562b3457b8a1d0bc21dac084870f02d211bc00181168213013c07080c1010e00dc1558af70f421f340478b21098e0a8a043c0e101820aac446808714b2222403a8213002a013c0b4800301c22bdc084860b06ce045644592211c9e0452084c04f023d021e00a80e1009e021c551817d1e7e222c2e885ff143a2b7c56681691941021e00a8b2101820384027808702d202cc66e4087802a2c843b584931d7a084404340c1818229640b68aa303120054590888d0211062651d8b03018229644448b0d02da2a8c58d8343039609340fc8e9482db03840b685ff018229640be8037031245d4590418981c2030452c816d0bfe05f458d8889277a2c320bec77112223bea0b6ca3b018229643548a3b1606030452c8889009e03840b68b21002a2c6c4468b0d0dca1cf40e58a7503f20c9c10f882b171105b657b807515d6112458d8acd15ee01d408088bf0166337455182131e7e5042060c889111605b45518a3b111a29d419e8b0d03f20384027817d031e03040238d61258d030606d8e4f06ce182c551833d15ee2c841a98e3d01824b1c1049221022b2b3456f8ca70d6202ec0c48331022908260568c1b0b6a123c802418f86ce01d426980ad181e306a0becadf02da2a8c51d888d14ea0cf458681f9160603840278af7136e27840218a1d0186076403a85ff04122c84119818f163605f42bc8573200a166c966838b071a0bfc127813d07e505f63b880750bfe2e8480f84f9091e) (ReplayFast.packedGroup 6 0xf347ae425b801a10e212cc0ad2525093e00692e8849b02b4a294245801a2c7211ec0af1a220152119d44f0e2908be17e8714845b1d9c75342258006088e47d8bab11ae198c5d840fd800603f2109caf315b62c7c33a800515cd083e51b83a114e1082e0ed84a2810f23ec1fd80868413408466780ad07ea44d2103d0710f3108163318d7917621f8c46b420382e604f20f9c169027907c689181dd89420152023c047041103ee02387c0807303ec023803883b303ec023850081eb011c07a41d5808e1602015c0470055059607d804702c906ee0238258835b011c8f9400181f600020ccc0fb008e11720cbc04701f64d020c7c04701f63bca00dc0fb008e006a0c4c0470845060e07d8926830303ec495417381f6248a0b8c0fb008e2cca0b6c0fb008e25220b4c04701f625120b1c0471259051602389408097011c0254143808e24f209fc047127504f602389388273448c738413787863ccc06a413395662a2a097c8ff04c904b647f800506be0edc5dd83fb024637ac0cd8011001e04a604f830682470edc1d7411f802621ba08bc9010d161b7208ac1a7093104361e19038821717f447c83db0cb640e426b85af052e2d4c1eb4107859a1d741c340ff9d4e077c6bc40fb93b60036443800c81db0db4584820f1621039639b870f1649036e12f8257027204bc285805481b30184031810d06a100563e3890b11ae005458f8bb112161f1c40080d7970a1e5a069c7752029033e3eb8bb101b102e65d888d6816f196478540b586e616dc24a81bf061502ce3ba857d1ab2111421a8541059a20341f9819f07aa3fcc36f409d859a0272055c76f1651028e3b48464814301041b481a709be408c0c1818108260b1c087409d86d243ea043c3bd17ee020613088d680ef1dbc885407582660152018c8f9006101ce5c2915c80df17f48c980ab09fd01a61b48f0280b323fc1e6807306e9015e056907903ba464a023c18913e900fe1e6923e8077133c460403792f600dc2d087cd0e1e513c0238527258635e4969403781024942019c00d163d008e2fc8bde802f01548918bdc801b008c006803b00660cac5518017164200dc1d68162807700340118017164200cc1958aa3006e223453a833710fe0b9c302803b098e3bdc04581f28077008c0068075040e2c0c00b8b2116361ecc019832b15462ce401bc00d0046005c59080330eee181452c8365111222c41908b0d121e2c0c1a986e516361ecc39c803709de00ec9d280ff00ed00ee8918055091e35ca01bc033001a008c3bb860514b20d94458890f11122c341908b0316361ce400b8b210f661b941a980b300ed008e006802301ca00cc01d89131546008c01b8b21075a00fc0b1403b804600fc006876d00762ae4019806914ee22342f78144806f00343b68033120a00542278036804700fc0118b03159a2ae4006888b11122b7c586873b0dca015c3b98b1b0ab601ba02bcb0315722224586873b007e222c1148adf111a29d4019800d00ae02e4176856d1635015e6b88ab8807f00cc006803f00ea2c6c01b8057014602744828b21113a028458180870f66016452c40a18e1e1c4424a81d503be035c02a409d807e00cc03a8037014617ec006888d1116222408b8a7501b62c34458876d16061b9404385cd14b1021e4448b0d16061b9403a888b15be00fc06d888d14ea00cc01b80a300ae17ec00681f106a621e405b82e10b5e2a3c282912280eb00cc2fd800d121e06b2034c1171161015e01f80330146015c37b888b01b622240348a5900ea0d4c482865b1fd501d601f888b01b601a452c8b0d00ea3a5203bc6ff118606f41ca923480eb015c37286f70066003443c82e1151e041c28293470fde14d46b9406980ae2c343728883111a330453a40598066241448980ec80af2c0c02b8087006d015e006876d00b200ca01fc033001a00fc581876d00ae02d401b8059822e152202bc00d0066191c03481d503be04a201fc033246e191c2fd800d0dee0d1c4e88fe3218a3a849b583e700ae2b7a019c88900ea016401b8b1b15ee0034586888b15be00cc581876d019e081c3878ab908de1cfc68b403391162c3403a8059006e00fc00686f700ee005c55c825b00663ae44e886210c52431470981371726080c09f407780b22c6c57b8b21065a016458d8b210f661bdc1a98b0d0e721b9403a803f00663c3a03ac88b1112003414f8af7007e0b5c5758acd00b200dc58d8adf2442393c03a80d31572010400b8b2100ee11245814077819e1c3c2488d3b27f636c203acaf7001a1ddc3b08ab9214a2c3202cc05905ae01d402c803f001a0b5c109801502d205cc0018af700ee045452c407780b200fc006801502d202cc7d58aa319ba2c8202cc00d007e3eac551801516421dcc02c921d162a01dc444888b161a2b7c4468a7506522ae4254809d14b20eb419b82d9014200cc2d7846f0576370458187a10409028656f8af715d6393c271409d86de02b460d9021053216d414b829280ef0164006803f1f562a8c00a8b2115ee287403b888906ca223403a8a7502e2279c17f93a5151d01de01f805900ea00cca00405980b201d402c8aeb001a1dcc57b888911162b7c727888d06522ae409684e280eb222c44681d880b3003401f8fab15462bdc01985b300b22a3c862850d0a2a01d450e8193013a2964057807700a9))) (q (q (ReplayFast.packedGroup 6 0x3e640088fd0d1e001c4498415034603e40828e311bc238bc17f85110111037e031860701be06a49409103029e022428884b10ab101d64008007112623f43478415046e3fc42ba80631122013c891807502be056c0aa81610a56044c3cb85590f4201f461184b105d9044e00685750d1e23f40038893082a3fc44008237224601d40ad86e10ba205540b08391112208a43168065009e1e4c42c81dd0eea2ad45648d0d15fd01d64008005050e19ba003c00711de044c948807507f60f8c4488893001a29c40998adb146e4e5450c4113801a01d4003888f047214642ba880111fa23bc027877f10b2061c3d08de10a42448c03ec00d00f901d600680070a3215d447e88ef112202cc16685031bc21f2c0d285210dc208ac89181eb0c25001e02788fd177e0bec400888f1122224c002829f000e11b487182c508aa01d47178239079609f407dc00d15b629542418afe80fb2ad456489a915fd01d647e880108da001c871812f058a11543478147009e2efc4478893000a3f3403e8de10f921e4c7f983cb1f8e145c4ac85b7002601d410b407d801a0b1434888fd12ba216c94f857d05721adc3bf85af00eb0da400682911639013e40080050f8a0c7c3cb807d11fa013c0e88075000e11b42a7869112ba3f3415c89d280eb200403e88fd009e01d43e2879701b625fc47781ef2585013e03e88fd10021f143cb831f000a475c2ba8fcd009e19141f9840f12fd013e006807d11fa20043e2831f23ae15d43cb80050af6145c44880db111e224c0a388f308da0e2436286bd0d22094402782ef06ee1da40018229008a2b6c55a8b09163a2b2426e8caf0512022c0894075863e20043e2906d0f2e01d400283fb11fe07445dd800703da072a027c7c50e22013c75e407d801a26c437b80050f0a209c19187671d7e000c03e8ac911222c8c0cb8321026a0bec58e88ff154203ec8ea419790021f143cb83230ece00142928545032e145a191c891001a2ad45798005053e2b6c1098591111e44745844321863e1f1440088f7002a475a18fc7c51d690c3e72588c48107003404142ff8f3201d43cb42fd920211b20a3c8fd028d0bee00682fb053e22d458e42fb800a00ca17cc80f07e50bde006825922a108861e18220854b0a9446e42f58c623d7a179c6ed1ef10bc6002829e836f18bc6644067836e019a177c797165e142c5ec805485db037c044419983320cdc2158029075207ca173c7f518e102d62db80b5092a1c3496942e1827e40c216bc6011d99035647b80d485ab147423e42cf91ee455a164c8db0716095c6bc4073900223dc3e3807282ff05fc38842c391f61f345d48bb1170a1244119420591f6081415fc8fb2375079e1db830b060e0d740f342bd86160c1c0f0929c82bb40e48b385f902ba3bd215dc57d0ece218206dc57d0ece216203ac25d04ae036c1f98507214601d202ec3f700b90ae648a85750af60fcc8c1928d08060b149b042b7859a0d7422842b18aee08c2155c1a70bfa02dc4734149801218040a493d6854703140c442a187da05c214fc00d15cd0a664478755221617fc58f4297872e0bc213ec00d14e105ae6048d4a826f35e4140827704fa19948be81371aea224c0b58801225505ae588816b15162a844478297053210e41168a130ed2302a14ccb090dda295454582db000a356c5734297800a2b9c2c88d4a826f45548a94073990a01cc7a240d5a2de001422683c3190a03548c38137097a0d8c83842718006230a07dc8c1118a0ec4138852301f507f60fe83eb06310a4e7bb8142822f17c40d38116852329c450c8a8b159213c452a4239910e2c22115c403080a0fcc2178ff309c1089616c8290833f15f42fc895d088a151c37082cb033e14220efc767092617e42be821909f6077c02142198bf2448c751420386d237fa0f5c2cd271d07763cc90e510bd06ae10b821903d60a9c723402d8ba639d4150802d2191065e234870e82f3024404b8202821f1014087415d8cb6057414281dc82d719945f5414980820d8c0b5822a828f265423640eb80ca018407540e7911e039a076caff1172008452a40e7912223ec46c88d7028e039c1fd840102662c4458486ed000a2b9c45c8adb0b2203b4112887881db23ec46c88d7028e039c0768b1116121bb41fd800515ce2b6c2c88149080204cc45c8d8301aa08e421c8878829323ec46c88d7028e039c076840114e200145738a191122084c56d89d919e103b61fd840114e20014573903900062b242c580ec81cf2c4458486ed000a052481c88910006039c0438e51112631bc538414991f60a6c5888b1716121fcc376814914aa0d2c1ae8a71070628da0a4c8fb053600145738b11117214dc0a48aff044a26b43328ac90b16224c2d58b0882932c243d086f71b061fa413f8179029206ac1b48cd88293208474788f2828f23ec46c862d11ae1e8472e8bbf1752351c57f8149028e29544478b2516122b244488b230a36065a0a3c8fb11b2351c0af901702aa2eec099814717522bfc72e8ac90006223c6a590a716110a265388a191a9627ec55a42878a5238ba13dc6d10da603ba139cf21092a017a0a2c145130a1f0a137c5d906b109b647d8225800608944d68665186903fe3b78665135a03fa135c0ad1af2234413242699a7a2ad2133c65b04bd09961b191ca84c323349a28b4284bf) (ReplayFast.packedGroup 6 0x22445a2812f042609bc1a14317820a1bb418b40bf9b86162c05f434785e22d1469e812e86873524097418782f6041401982f103e60d543d0830701e204bc5a28d3d030d0cde03d81dd198d003647b83b5001a33fa18bc8910623370c001822a860f051c01982f102f6000417bcdc30b16000c17981048417123438741b79fa604ba0c3d1e102690006000803282c70bdc1a64129860e0c149a7834a80032244178800100f604a40cb81f306aa2d141098163036e370a0b1cb45032e01ec10981dd02c60cdc110809901ad058e178819317ca0912000c3530002370c094819703e60d540a387a104fa04cc16c82e305ca035c110824503be1ec43d791e1006604d41228b4518222244097821303c6061c0a18edf030100062cb800101e203f2095c2d903f2035c60681a880030004019409985b201fe449827c80032244094819710ee21d4435887103e60d545a2812f04260264122836501ae00cc178862f0b3a17042e1807f0a4605bc449827d02660b8c1888317078600041008cff0992132c0d48ca90b8d0266109812f0252065c4358871168a051c60887b10f5e061c0b1895101320eb489640998c7621ac0c380e306a609f41728099192104a60948353026504a61b081f306aa1e841a9827d05b2035c25183b706be082c095812900a20d9c04388db068e0d0c1a5436786a609f416c80d706c209140ef812d00650d9616c835304f90d861ab835304fa01ec5a2835b80662244088812e86b3485c082435785e200ca1a9c89300650d4647d8032869b0bbc02a434b872229a4033434780c2019c06c434380220bba19cc8d711aa0bbc5d8417d921605f20f9c339006506463008bdc831b06440c681f286731bdc11684c10f4223dc19c8dc3177a312c0068c82867f224407e43398dee051c260833904590cf609988788673352c178858b1172223c449810504fa0ce47ee80d686730bc42c888f70dce1e848df88d700060f0c88c8d5b066f224c099423b895639d2116c1470b8e1e8c1aa41df828e1e942e3413b83be08ec09d41df83be08643ed822c866333bc178432d8e1e1c543b789bc865715c43038d22810335541de8080865307b4136825a864f09f419e81a8805b19d401641878c82061a191c0530e450c8630b866c863f185c337430f8c2e19a2007c617001d004630b801085ff185c28b429f8c4a0a7a17bc657053d0bbe32a829e85db1a0c14f42bd8c960a7a15cc8bf05f62cea151c8bf05f63372108c827009d00b6317802c80d71ab403540398e8600e2050c6010141052e43e814a83af1a340eb4209818e0a8a0c5c9150421005e2fc8016816b0dcc05a417986be082200cc01902f103661fc80d8804f0cfc0c5401d8ede009a005c7630015000600e8000816723fc059429b92020f52148cff3053508ee300823a848322e412040a79106029a0a8c15101f90a363318f12826f1f44912400d801a04da144c00d05790a1e00692f6841f00341074071801a01c2109c00d0425039e00680e681db00340764269801a0a22099c00d0265011e00680468437003410d40e5801a03920cac00d0329094600684d88473003494d401f801a007a0a0c00d028108de0068dd484570034a1040f3801a03ca114c00d1701085e0069248841b00341c04207801a4c220f7c00d22a107b6006926883c7003492641dd801a27620e5c00d136506be00683788353003451b4197801a2a820adc00d123d051e0068b10826b003455a412f801a2b6a07ec00d1645035e0068a5480f7003450c4079801a226a039c00d0f01018e0068778809f0034592401b80660016400804f00c601cc06b812f1122006c0068b23000a01ec97482fb053e26c45798b1d15fe084c09a8ac902b6061c66e87bf02863cdc4a5911920da01e40068ac904262bcc07e8cc9013104d600687970a22004c97482fb000a2c740a38e4b05fe10347b5401b801a006c002804f00c601cc06b842125d20bec58e80f3061d006e002829f009e018c03980d7111e2244082812f1002006c0068af315b604d40068af3029209a20a8c00d13b20524926401b801a001414f81050b2e108497482fb15e62c7457f8adb042628dc725801b13b2317c0a8401b801a1b944d8807f02b61efc0c3801b095634ea00dc143051a164400d8c5708fa3ada0c3c1910d61056e3de8da880ff33f42c8807f10f105461a7820705ed053e0068f2c828f00340028b1d1516392c5e24135801a276458e8e4b1432084c663412f801a1e840398063009e4ba4002829f15e636a458e40f98e7a0c9a06bc0d7001a013c0398aff1542223c58486e5000a0a7c4488adb0b22224c53892e905f603e410640d7801a013c0398aff111e2c243728005053e224456d859111264ba417d872880e7200447b87c7190a01cc06b8bb080e723dc827812f00e620040b08c2a825f1f1c47b880111ae035c0df40f9900208dc1fd8e47009e2eec0f382ff02a23782031c801009e224c0978063028e223c07c8104825f23f41c44113911e04160068b0880c7003425788fd1126013c031840d071203e6448800d000a0a7c97482fb02662b6c68d8afe81ef003453881af1541037e006813315b62dbc50c4075801a29c407b8ada80c70034003880111fa2244449804f00c61a3c2ba841500ea1b6436f80df01f206a4309910300a216dc89289d103c5)) (q (ReplayFast.packedGroup 6 0x2d140198da705e106ee1668beb1216075a095c0410eea41441418246818f09f40dd80d6818b04ac0194047818e0314023412b825604d42e380b106aa083c14382f1112207ac1228b8703c624040f9888f03e204144d18dc283e317f40f841e3848a04d42e38b450426078c2b2908283d70bc4448812f0b2202c413e80d705b2096c14388fb03d60e3c0e581951ef107ae058812b0f42223c03e81048257035c058825b04fa0a1c01982f10256051c3f2819503d6036c6e1828d1762039a06dc8b901b507ae01982f10256051c45c80b1032a09f406b82d904b60d0a095c335050e02c401982f104fa035c16c835504b604ac1c788fb168632c46e1888f0342114c2c5810507f605fe88c88bd196d04ae19a8287041e02c4019812b168a0bc42e3835508920912095c041034e240430381f3025622445df9347006904ae0d387e5121a07cc3f48531025502c60588032826317d41cf40b1850e02c43eb81da81630a1c0bf8519041e0cd405882cd0fb223fc09840b1848a0a1c0bf851906520bc413e80d7067601ec3d0820f066a04640d3890108ae0a4416083f3088a37d436f8531016105fe3d0827d041e0a1c0bf803305e20ca406b833b00f6076c17d824503d61a3c0d3890103e6104c6e18635040623cc1fd8ce72231080e34788150a962bf436f41f3858e0a149c741eb848a0a1c19481e582320bc20edc9ad07a2039a0ebc3d1040505fe1078287059a1da43eb803303da1e8417888ff101a21841228575023336a45a2409d91fe0b3480a8dfb05f1019603282a90e6a225425d4035823213a436e400b813a1dd416682a7006a2024005414d88920d52095c90d1aee1b8a07fc90b059a3f943ee8beb1762080a055c74103510296249876f025604e405583a701fe0774849808b09722c9c38987e11b9a06f4052817f01ae01ec0978213029a065c0eb82f10b220a5c88c8be916d609f20ebc15b11b105fe09c80ab01fe1dbc2498b2701ae01ec1a28197029b0afc01940ab815600cc14c812b01ae07b417882fb028e041409786ed0b22224c660827c82731dbc174412b8bd201da072cc0d0afa1d9c2c6829c819f329403d409791fa23ca01cc039035100061a98000810b0044042400180020d5a018c57505da1b7a000c09700021e840678245006200ca06dc58b1981033e019814703be133c13e80010f4223f4448888f025e041406787f101b604d45ad81a9181a074406b817f032d033e04b81df0002223c08288fd112204bc0678dc30c6a133c2c5827d028e1e8407282d90256035c606814d0a9a04e20a6c88f020a23f41fd8b3d076e04b47b1934f04d2410c1698d7b01b504e66e180030b1a1c3c14e846f0afa16742ea813481cb223c17b4097819e370c0018001028e1e841b68133012e039409c84c100660bc40f2858b029906ee19d807a8273025c00080e5122a04cc1b680cf1b86000c3d08139032a2e5c19c4187879e16fa09cc0970d1a0002072c097045a075c0004097819e051c0cb80e5050e04e411685c70f521e9c01986f72232035c1cb827d07ca370c0018c11111e04144dd8d0b17b6025c0fd829319a904e6072828701ae44640cb80cf1b86000c0a381390982091401987b10dee0e5c13e83e518223f6c4478105046e07ec68580970376422a09cc0010f42242409c82bd11a905366b581048273033c6e1858b02660db400188792232065c07280d7072e09f41f2813306da051c3c3837c81cb000407284c1188e08b2072c133019e370c00181470f42039409c8e87020a1bb40198b9905e104e600081df048a172c01940e583c206a488c817b046e065a067c27d00021e840c380cf032e07ac0f980e51e1a1d44743814d041616340ed832700b604e41449193025e401403d80c3223204cc63c40e583e61e840008187019e07ac0cb80e504de4464606834b846e06a2137c10500660bc4448812f0b2209a49b780ad00de196469441f3828e1e840008187019e07ac7848245032e039409a80d7006605fe13e8891111e04bc0828b5b03521da40bf41bb839e253c0dd41eb80021e840ef824522ce00ca067c1870002033c0ebc1df0d1a0912067c187000207cc067805100a613fa067c1f30f42061c0eb80e50002033c38a8281014a1072067c0cf1a06051c0828915026a09f4137807b055607ac38a80d703da06a4107834b16b604ba1a5c2d9037a2ddc7be426f819e16d4045823d01ae07b416c833b0b2a1c520f9c7a1030e039409a827d0002179c09781f30b220d5a0f9c5fd00f6179c0978d7d006612a40f2810483af061c07280010f42075c09a85fd00f6179c097827d00660bc40f2859113f604120ebc187092a000448a87a103e600cc13785030536075c1f9870b101e216a137c91505960b148918055088a069436e41d7922a140c14d851907e6075c22a88f30d8a25720f9c1470002061c0728357122a04d413e87a100660794082826f0d161114097880f16b607ca137c1e5020a04d4137807b112204bc2c889fa83cb1d440f2426f922a11642098575050214640eb88f283e707440d4418780021e840c340e580021e84072818789823c2411640e5800204ec0ef83a7048900060a387a103e60d54019817b020a1bb40c385c70fe60c1c0008135112609f42498105097203945c481a8800300cc0bd8001028e041437682f11172) (ReplayFast.packedGroup 6 0x394205ac2f1028e22e42c880d705b2096c050cd6b0225022645e911880c30f140c8826122bd00962be80251e45004e12981b101b2003a008c0131e5600440308ddd01b100be0198893016e00bc04488f90065022606385c7016e00bc05a827d032e02240ad80bb0142234413581a900e20ad4835888f037a334c08240a1815a2d1476c812f01a206fc050813505e2034e4478d3d020903469eb88db168a171c09a8565026a1e842e3825903ee06a205dc0c7016e00bc05d815a818f46fc01940b7816a09f401991bf016e196c8b39039021a23e47288275037e14d429880c7015a110a063c19700f63c8c2f38e9f025d02de01991bf000202d41aa8197168a02dc6bc83d301a202b4063807101a6180483585b5037a11bc38040d38b8e06a415a807118fa04d205bc033237e02d40a3827501a202b405b80a10646015205bc5ed025e46fc2e380b70269034601980bb968a0bc413e835b00f502d601983730b9602d411080af135a4b4c46d8495045d0286247849a81130d4c019808901ee02748e6812f09ae05441098cfd05e1022607b809d015a031c6bc85b701a206fc24480bb066a0c240e98089023a0e54050827d0266446418a803305e222f41bf40d194de03da063c3d304c902861e18c1a813b0c9c0cb404d8cf205c2020c3eb054100760a38cdb0209002e1ab800781e20a1c10780c7000e00740208245002a051c00588b904fa035c16c804d020a0d0c07d826d00650136143820f000e0074020824502fa201c019400b848a242c00a82cd032a1bb43b481d1020a340c07f8dfb0016041c93a404181e2083c143801d04fa035c16c8007018e21fc45a8033006b0b3400288ff021e02743b48195068500c6485843125c2107c46e849f235d00760198891003a0cd4143820f018e013401980a100420bc41228dc30c6a07b417d80d701fa00c42c7402185e201040d38607120237c401080352046057c18f86910aee348a010c607034e37c40108116814300cc02680c7041e0a1c300807701a2240444880a081a300cc178801d048a2d140a685c68043057c010403185d6231200ec007050e00745d888db050e001c0188223006500c600e8287041e031c003804d066a00cc01882f1061e06840af8df11b6a17442fa80bb025e084c67e40218bea01040688130803b0a1c1a8817b003a198c6e182ef0b160a1c026827d01ae041401080d3223222f401982c31fba0d52069c287010e00ca010c1050cc6370c177858b000609f406b82d905e6051a00ec04d018e0644143800711ba0ef40298051041e031c02685c70006034c237801d0a4e0d540108105042225e437280010df900861aa8dc32232083c06380070082035c19a8763112a04bc2c480ed06da065401040d39b86034c1438007041e031c0268031008204643b1889509ea04bc10980fd01b9046600380d30a7213f414388dd077a171c0828979028e00041b689c281a7031c026852d27e60a1c02980d704fa000c6e180d312f2051c08286ed0066036c17840d3850e083c0638007009a00c485a88dd077a010419a876301a603b6a27879d1356090a069cdc3112a04bc2c48287000e23741de9119028e00cc17882bf032a03b2018c90d0062089c118857717610136019804d050e223c082808705e2446445e804d000e0a1c1118dc301a62d1431781350bbe162c47d832904fa035c16c8d0d06aa0afc0738bb1170a14cc1198d6b028d034e0038287018e083c0c38030816f3f4c08940939a96223c082889107f62d54049845308ae11143f8916118120dec3728355016e08d438a404d806609140f681350b8e001c0638287066a01341fd80d306aa05043d981210232069c480888f1122115c08282ad1b76024a08cc2f102320912090c5c7006604d40a3888f112206dc08240d38066013414381350b8e001c063820f066a05ec082873f01a6051c37687f302d5034e1fd8b5501a604840d38901088a115c229823522c20dec38a412185e2091409a85c7168a18c47af8d4a81a704141788245026a171c448812f0126040c0cd80b7018b0bd45a240b796aa0fec480844508a64584058c37b0e1d024e5aa83fb05fa0d1a026c033111e091406b911900660bc417d81350b8e09f46088007020a1cfc04980010f721eec3d280b1016e1fc43cc8249009902de88c83a305b236740268c0104960a3c18983f112863b3c0b840b18e7e04940908127027e050c0ec8d9d03021bbc252871e812708e412240658b8e314c0a34031921a4e3c46e82c71aed007e00580d2800f0a1c10780c7018a06ec058825b0f4209140038b45006636a41784007803e0a1c10780c7018a06ec122833501620b341aa825b122a069c214834903e63fcc05b8dc3000e174410d806507be01742ce8635006101960638335050e083c0588355018a007c166812b037610a41a4891503e602dc6e180070be204bc10d85d11fe6091409a825b17c2054c0498065084e0a7a032c6730d7a2684430875d0209001e16683491fe624540f98429034e04ac09a81bb04b61e8478591050dc61fb48b081850aea2124003841f17ce08fc8a0801300ca04143728d4c816f069c2fe80b72675007e19a820f018e02c40628287059a04ac237801f03ae24540d383490bfa07cc05b8ff307d201520ebc0b1041e031c06282870376091417d825b0f42)))) (q (q (ReplayFast.packedGroup 6 0x340018dc319b61bf4255847b1b3a1eb400c9303072a039a02ec00d079a039a026c27d06aa05ec08286e501e204bc006803305e20e3c043859100060322024c00d12161f5c6fd8e6e808300540064037801a242c19c87df17d6058c61a402d80ba115200ec00d11f635541fd808080230034486801117ed004e00682bd04bd0046330800d177e2434008808c801f099c006c03311260074019800d067e004c007803305e223e42d4802d1aea00dc0bd8105006600346e1800f01ae0bc400181470dda026a016c013006623e41e3401d8066003c06b82f1001a00740028353028e09f445c82d9111e0c5a014c6ed062100761a9801d0066003c06b82f1001a370c13e82d9032e002c026862f0756171c6088003005a3d3404880c1021200a402482b3033210941f5889105e209f42c58c11025e4324447810500d6070c66a402d803a0134007800b04fa171c0cb803305e200346e1862f001e035c1d4851b0053065c01982f1001a370c0098785001e035c16c83ab0dee22fc448862f02120304353858b182204bc10989b519f63d7c864809f017601fc2b1828b052a07f418c813f028a20bc0fa89830e990076019800f01ae0bc40068dc304fa065c005804d0b8e004c001814705b218bc60886f7003a3d3404a809100821bcc37a818301820424016802880830b642c58f79028d00763178c110752036c37986f500c216ec0608109003a146c020406185b20eac608812f01820b642c581650ac64322026c013001e00cc1788b4511f20f1c2d48d75006e00cc5a288f900260f1c88c82f10112003c06b800d1b86162c001814702f641ec0824041830600a201bc7cd016a3ed42df881504ee00da014c95502e2032c112401d832601840148181030605b4026855f0d65004e019800d003a0cfc00e8b4506aa00346e181970066003c06b82f1000605ec0098827000a0c1c0a3835300160414317858b1352304413e82d903fa0eac2ce847b0482020c17080408027003401982f1001e035c0cb8355003a2d140bd85c7112604146e1862f1822000c13e800b05b201b41d580c10212029c009401d86a600cc178800d1b86162c1aa800f01ae000c13e82d9010a223c00e817f0209026e06d827c810b00cc17881471172065400780d704fa0b6400680be810707341d48cd4803b23e40e3400f8066003400e800f0b960cfa007c353003a0034019800f016e0cfa007c03305e200346e1858b0006051c0ca88b9067a00740068033067e23e4623856f001d013633b804c808f06bc094401d806622440198893025e00cc178800d1b86162c0cb827d017a2d1410989b500f6011c0418085111e0414205801d0269021601982f1017a011c0419119117a04cc0068003028e05ec08286ed0685020e5a2803305e200346e1858b04fa04bc0cb8213136a01ec1e180850402171c04e81a9056a020c04d888f037a04140fc80ab043d020e5a2803305e200346e1858b04fa04bc10989b500f60f0c10081a9010a171c0a3817b06b1011e09780bd168a00cc178800d1b8609f40cb82131822000c1aa80c70352034400285c700e205ec08286e504760334082862f182201b402387b70175011e082806d025e08ec3728d850fee020c68f804703821bfa066c2e505c603340b987b7013d034601982f1001a370c2c58003028e065445c833d00660bc40a388b9032a000406381a9025e02f41aa8b45001a370c2c5827d032e084c4da807b1822000c04285c700e208a42398879019b0b9417181730dfe072404f40c786aa04bc05e8b4500660bc40068dc30b1609f410989b500f6000c0bd81050dca031c064d119117a2cc2063c03305e200346e18b450c5e162c00183c316f24a4a05ec03305e200346e1858b000623e462385cb016e15bc0a38195001e22e419e40b791f207a2042c033001a0352007c44711f20bc41e188d91aee09e42d890110722103c0078084816b1f3446a8ba902c21e643cb8277170a015204fcfd9027a18e44ad408d8786235a041c1050dca08aa01bc79d05fe0a0418d401da23200dc06687550695004e0b88169027e03d423d8ae080230f0c6bb82bd0b62004c008809f003901fe49f816907d60322017c21d00e500769d8934f1e55003601780b5003a065c019800d00fe124c04187cd18860cb49bb4083853204142e38001028e02943c581a880ff00cc44880b680c3023405e80e8803b05ec017803301ae00741aa82f104b6352c08291190dca22f44fb401d8066224400e4041831a1ad43598633027e013200ec033059e00bc06b825b016a02dc0cb812f000e01042e881dd02f600741e2826100c223446bc82570592106c2064041816a084c01982cf025e2d141aa8197016e00bc06b82f1111e0414027809900fe16442e084ab0cfe33f43728c11098a165c0ea81fd041201040e2897105aa499200ec355020a1b9402782f10b22171c0a3801d117212ac43c81470b8e325c0008c1105b20b7416f818312be020c17381fe81771ac435781090ac6063205bc03305e202d409a8b4501a604ba003c2f11126001a05ac353016900962fc8024816b196c0198891016e0ff4017810b032e02d413e40b78066057401988f90cb63ed481c802f0016065c13e80b716862d743e98159223205d41f285fd01bd02de0cb865b005e042c05ac12f11f201ec05a91591d3e) (q (ReplayFast.packedGroup 6 0x2e68c18006816f401400340b5925e001a058cc3f000d02be6068006815b0f2c00340a9815e001a053c0a9000d02861858006813f0efc003409b8782001a04cc3b7000d025e0f08006812b0d74003409386be001a048c00711fa02b49b791930b620b4c643840d11da2f32029c00706c6014a047d20b000d023600a8395000e1bfc0de8ca30619022e003876f08c902067d0800680b7001c28f870f0e2a183489185b70b5e016c11e83010606142c0404087800e0d7c2fe819c810309ec78a405f800e008c02f40718b1a001a032c2c50575018609f905c80af4dbc0034045800e17f4056835f034e046c02b804480bb2f2c003402190de1c3c293802080b3001c05682d680a7473c003404b800e02b4192834f0502464a01ac057000d00be00384ef002e0f2447f819f050615f40178403088a4b92017c00709de005c1e488ff033e09fc22a857d0b5e13ec35d8835012d00b63b481b3000d0086961811f092d00761828006801f09cc003c17b000e00cc17880d70036065c03880350066035c1a9801b000e065c04085c7020a09f416c82f101e204bc2c882b906aa03cc608802d003a01843d087b90286253c00780110de233540de81cf005e1c42007c03305e2006c003819701ae02041518631168a171c15c83550c5a0852003c033000e05ec082803305e2035c01a8891025e1644449827d05b2003c0148146801f012c019805d07f60bc4082808d1122240406b801b010202140298dc30c6a01940d3802100b21114168800f08aa01cc1dd91611c3602c202cc8171329003e30381a712020bc422282d106561b74691800f0a5e0162032cdc3019e04ba010c89307f6240404085c7034e0da40348021077604d470d873f0125014e02e803307f6012c0428105011a224409780812246014a02ec03305e20414046804b112204bc04085c701ae006c01a9119074601740ef81471a163f4c0458135002a18d40478dc280bb446402e80651b8501be6ce808680cb035c00d83a3066200ca02ec0330096224c13e801b01ae0e8c16d82f1020a0234448812f0b223044040803500a6448c02e807b01863c745b78dad044a418c1f881a903f601dc0c48d7d026901763e8889304fa240408281a700ba06a45b683e3165a1c4438a849300e5017648082c7021e4e3c08183ee80a7224c13e82f10b22240410a8135095235f403d81a70bfa01bc02981748097023437b803305e202042e380d7003600d45a2863100ba03c40978f5f01fa084c0978dc30b16006c5a286311822412431e8ceb0f721eec025897502de11fa02ec03305e2006c5a28631010200d4032808d00660bc45a2809101e204bc04a803301022d1407885c705e2006c318812f1ebe04d404c8601092634945ec805d1c36014c29481010e29026609782f10272025603d8893022209f2048c03305e2006c5a28631040d023608283550066035c449827d0dca0bc4448812f0b220b6401a8010811300346e1408784121c92042c3b91bbd020e6d480190c6a2afa010c369004201de2fc8076810300cc4478033000a051c06b809905e200d408286ed01e201aa03ac105000a051c03f813516b606a43b4807480ff069c47f857d0c0e045494884591fe61a3c22285191ecd01d6166842906d2062c28c40718a76370a036c001001900ee3188037000a00ea006c00d205d01ae00683428017002c0f1402180160082030c00d0a250176005832080b3002c18f404d801a09c2024c00b02f100ee006803a808300340a5403f801a2cc201ec00d045500de005824e806b002c0f64031801a0ec2016c00d076500a60068d6a803f003401e401d801a2ce200dc00b0489006600688c0802b0034464401388da0b4414d8102801f06940074011801a21e2007c3bb0059003617d800b801a005434680150032003c00d800d002a243400c81e900ba004c0a388b9032a000c0088dc30b160cf400a80190036000c006890d03d2002c038819500020d54679803e803700546238019801a00545df8355032a000406b8033001606a444780f90209005600a8019006600345de805c8033370c00a8353001a00cc178805d174e22442c58beb042603f48988074802b002c00681a901ae005401988fb040a2ef400c81ca802b002c006801b006623ec00e801f028e0054447844f058601ca00fcdc300660bc42c5800301ae0d4c13e82d91172028200ec0870019006e6e180d706a609f4006835500660bc42c5888f010e0414854911880330d5464b85c68017003400c868d001a002c00c87d70ed23f9448582cd00922fbc05c4019801600646238353001600341ab80410066021c5de8d5506aa051c4d78dc28033002c07883530032006c0974019801a016400c401b84b6002c1a9801d00361644078800d0066084c0a380d704fa2ef445c82d901fa01d40dd8034803b00dc0054019801a0b3448583cd06ba2ee415b843f1c0605dc5f58031001a0b34485877517de007c5d882a4801703c4006800b00660bc410282bf03b601740738893003a2ec41de85290a6644646838233117a0414014814680170d4c1aa817b020a1b9402780f1025e30442e3800d04fa013400081470fe600cc17888b900ba035c00582d90032096c66d8c090dfa165c04384ad095644640d68f83031e25c422f401984fa017406b82d90016171c08287f30dca) (ReplayFast.packedGroup 6 0x85c2628001000e006c60883550f6600240cb8105001e051c3f98d85035203c400586a7009e00dc12a801f12e5003e0008011020a0d54372804f006e0d4c13e800901e204bc00981a9001e00540de80bb016e027c04d8659002e015c09a848b00f5005600d8585000d004e0038c1101e204bc082835304fa00240cb800b006a01ec009802b0269004e078800b002200cc00485f9006a032400b8257013e13541c8838b088a4a0420688e31ddd002e000803305e204bc2c8835304fa2d14005821301d226d403d40118036001c1aa8009032e15a488c400f8036001c016803280130414019800f028e00241a98011000e04d444881b68023001c13e81470fe61bb41788013000202c405281330021004e0d480ab171100260008105001e051c019804f06a600bc48080150352004c04a800901320fec06c903d00c601a40dc806709cd0056003928f04f90026000803301e200bc0278355006e0022009c35300660bc4078812f0b2200dc082800f0052051a007c00100660bc4082835304fa003c00a80f1025e1644009813500e627ec067807b012602d400e8901010e069c06980810f9e008200ec01b018a001a009c001025e06a40118901003a01ec012809907f6029c0428012804b09f4061834103f2010a00ec9010126069c069801d015a02e424882b10a52386c119401d800203bc00e402385e209f4011812f168a084c07e8025022201ea012c2f10842038c00d8b450006020c60880070036370c31a87bb0082059a011c12f0b22009402c821301f10056082835304fa003c0d481f900662244097802f0046005403d8341018603940214015800e006c01982f1020a0d4c007803706aa1b94448812f005e008c6e186350f6602ac04986ff037a00541ca801c80470bc42c8827d035207e4011804504d1008e13e85f900460324024805500f60d04061804307f60212017c007003600b61aa87b3006e0792007c01b00660bc4016800f0116370c09a8891025e17540da80f28013006c01982f1025e0254004805f1b86083431a80070036041437287b3011900b60008007003604141aa803706a609f401982f1112204bc2c8802d026a002c4d184a91b8600d46be807a805b001c00d87b305e200b45a2805f011100b60038449003500960008077092617e402d80db1c36448c05485b8800f00042e34005825e175477040018066223c082803305e20014000802f01e204bc2c880250072011c016803b2232224c0038269055e02da01dc01b007e065a016c0470072000c01280f1006600ec47e8105000a051c3768769012e00b401e8133015e01c45ca87d9017e02f440e8157011e23bc1284047804a00cc078812f007623f40178197020a00140a386ed06a609f402581a91376446402384190269012e0298024807f0e740264039807209f401d8025027604d401982f101e204bc2c88105007e27ec03d403f807209f40128033007600bc0cb81050122037488c89bb035100e608280f1025e00ec012813b026a00cc17886a7000a051c413804b005a00e403d40258066001401b8025007d00f601e8dc2807f006c178806d1b85009601982f101e204bc2c8802f032e041401f807b06a609f407b80c318fe4464035803b006623f4017857d0bf200940119123016e135422283330dc2103c9408f30804b00cc01d88fd005e009201fc01b006e00cc01d802f032e0014000809122320e7400a862d00ad00ee00d802f032e00cc002800105e204145a28631007603c40978d3d026a019402c803e80cb084c19b8b44807f000c041403b803600cc178803b168900be019800505e2041447f802f007e224c13e80f1025e164403f80750266034404c80cd07f60364134934f01ae03046bd806504c501d6082802f014606a401f8033112609f4078812f00ea01f203fc087027601ec035c9fb026900fe0198005028e0bc4078806b00fe0d4c01f80d1013203341fd80d9269e019c050403f84fa000c0978591020a1bb401f911880ff00cc078802f014606a447f8005020a224c13e807f0266034406683fb01ea036203fc12f068e04d402c807d8a8601ea035c0eb251900460018dc30b160042014c133005100be0828033000a0004078812f00d6224c13e802f00fa01fc059807b0352030c0fc834101ce010e13e9091223100be019806b112609f417880f1025e16441aa8037020a00140a386ed0002037c03d80ed0352010c39e89fb026a17e4697802e81db03c4097803311260bc42c8803711fe00140a38105005204cc04c83fb01d901ae01982f101e2084c0978591006e041400281470dda0d4c13e806b01a203e603d81dd16d501ae178813300d503d66ca809908aa376c1658067014202a471b40e7813203341fd934f01b241c405040e5813203341fd934f010a366407340a787ee097406c40618062018465540478c0e15f407282af0fce02dc05381a301ae1b8c0aa8f2a800f011c00340e581ca001a079c43d000d03b615b800681d3052400340e783ce001a070cb27000d037e15580068093012400340dd849a001a06dc60d000d03667b1800681af410c00340d581c2001a069c123000d028e051800681a304b400340cf826e001a066cbbb000d032e1978006819313bc00340098012001a063c461000d03061698006817f12f400340bda056001a05dc1ef000d))) (q (q (ReplayFast.packedGroup 3 0x4140558353001202743dc87bb001e370c13e8061032d004e608810506a609f40fc8009032e0fac5c4872500de0c72008c01b0016003c6e1800300ba1e84006c033001a0bc2007c0010016003c00881a9014a03c410b4011800e051c1a9835904f9003e000800700160d4c13e8009032e041400781a9029e02ac04e82b503f2004403980cb00a202a489080bc80230d4c004800f029e002c0d580c704fa0164249807b01b60354097807905e2044410c8b44801f002c06e807b001e04d40198891025e304400381050012065c1a9802b04f9003e3b7849301c1002e00d8007006e0d5401987b305e20224000800f01e2) (ReplayFast.packedGroup 2 0x12008c01b098a003c6e18003002200cc17886350032304400d800706a600240198891025e003c178819703520ad404e81050156370c13e87bb0f7200542eb8017027a0074009858f1f4e32aa00ec00706a609f40048197020a1fdc3fc802702d1005e00d8009032e003c0188dc2802b006c0038c110352)) (q (ReplayFast.packedGroup 1 0x4d439f800b06a609f400481970f4200140d4809d00e60ad40fc91210e21001600d800b0f42004409a800f1b86000c04b871508de00cc17886351122) (ReplayFast.packedGroup 0 0x5ec00d8001001e370c001800c8003000400381050022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471313 : (runProg 6 (evenMask 217) (s2471313,get4 s2471313 0) p2471313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h60 h63 h64 h122 h123 h173
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2471313 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2834,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z4017,Z925,Z925⟩,Z1567,Z2264⟩,⟨⟨(R Z391 u137 137),(R u57 Z2954 57),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1100 70),Z4082,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1718,Z2409⟩,⟨⟨Z564,Z3300,Z564,Z564⟩,⟨Z1309,Z4151,Z1309,Z1309⟩,(R Z1876 u5 5),(R Z2564 u178 178)⟩,⟨⟨(R u71 Z729 71),Z3756,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1453 u157 157),Z2060,Z2698⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2855,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z975 u148 148),Z4033,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1587,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z451,(R u123 Z3085 123),Z451,Z451⟩,⟨(R u71 Z1150 71),(R Z4099 u60 60),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1746,Z2431⟩,⟨⟨Z590,Z3316,Z590,Z590⟩,⟨(R (R Z1348 u59 59) u155 155),(R Z4167 u63 63),(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,(R u6 Z1923 6),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z777,Z3916,Z777,Z777⟩,Z1487,(R Z2140 u170 170),Z2753⟩⟩,⟨⟨⟨Z187,Z2892,Z187,Z187⟩,⟨Z1000,Z4050,Z1000,Z1000⟩,Z1624,Z2345⟩,⟨⟨Z481,(R (R Z3179 u64 64) u190 190),Z481,Z481⟩,⟨Z1194,Z4116,Z1194,Z1194⟩,Z1797,Z2468⟩,⟨⟨(R Z627 u69 69),Z3378,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1383,(R u7 Z1976 7),Z2654⟩,⟨⟨Z849,Z3948,Z849,Z849⟩,Z1513,(R (R Z2191 u59 59) u171 171),Z2776⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2910,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4066,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1650 1),Z2371⟩,⟨⟨Z526,(R u123 Z3243 123),Z526,Z526⟩,⟨(R u57 Z1229 57),Z4132,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1834,Z2486⟩,⟨⟨(R u70 Z679 70),Z3519,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1414,Z2022,Z2682⟩,⟨⟨Z886,(R Z3977 u63 63),Z886,Z886⟩,Z1533,Z2236,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2838,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,Z4021,Z931,Z931⟩,Z1572,Z2268⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u123 (R u121 Z3027 121) 123),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1110,Z4086,Z1110,Z1110⟩,Z1724,Z2413⟩,⟨⟨Z568,Z3304,Z568,Z568⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4155 u60 60),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1883,Z2580⟩,⟨⟨Z739,Z3823,Z739,Z739⟩,Z1468,(R u57 Z2067 57),(R Z2721 u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z979,Z4038,Z979,Z979⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z459,Z3095,Z459,Z459⟩,⟨(R u71 Z1156 71),Z4104,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1754,Z2436⟩,⟨⟨(R Z602 u5 5),Z3320,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u123 Z1357 123),(R u70 Z1940 70),(R u123 Z2625 123)⟩,⟨⟨Z786,Z3926,Z786,Z786⟩,Z1492,Z2156,Z2757⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2897,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z4054,Z1004,Z1004⟩,Z1628,Z2357⟩,⟨⟨Z495,(R Z3183 u190 190),Z495,Z495⟩,⟨Z1202,(R Z4120 u60 60),Z1202,Z1202⟩,Z1802,Z2472⟩,⟨⟨Z633,Z3385,Z633,Z633⟩,Z1392,(R u71 Z1993 71),Z2663⟩,⟨⟨Z858,Z3955,Z858,Z858⟩,Z1518,(R u123 Z2202 123),Z2782⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z2917 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1056 u69 69),Z4070,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1673 65),Z2377⟩,⟨⟨(R Z550 u140 140),Z3247,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1280,Z4138,Z1280,Z1280⟩,Z1839,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z695 7),Z3550,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1418,Z2034,Z2686⟩,⟨⟨Z895,Z3985,Z895,Z895⟩,Z1537,Z2251,Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2844,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,Z4025,Z939,Z939⟩,Z1578,Z2272⟩,⟨⟨Z431,(R u123 (R u121 Z3037 121) 123),Z431,Z431⟩,⟨(R u7 Z1127 7),Z4090,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1731,Z2418⟩,⟨⟨Z574,Z3308,Z574,Z574⟩,⟨Z1325,(R Z4159 u60 60),Z1325,Z1325⟩,Z1890,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z755,Z3902,Z755,Z755⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2076 57),Z2730⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2884 u64 64) u184 184),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z987,Z4042,Z987,Z987⟩,Z1616,Z2332⟩,⟨⟨Z468,(R Z3104 u122 122),Z468,Z468⟩,⟨Z1172,Z4108,Z1172,Z1172⟩,Z1773,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z610,Z3351,Z610,Z610⟩,(R u123 Z1368 123),(R u70 Z1947 70),Z2639⟩,⟨⟨Z791,(R Z3933 u60 60),Z791,Z791⟩,Z1497,(R Z2165 u105 105),Z2762⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2902,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z4058,Z1034,Z1034⟩,Z1635,Z2361⟩,⟨⟨Z504,Z3200,Z504,Z504⟩,⟨Z1212,Z4124,Z1212,Z1212⟩,(R Z1824 u164 164),Z2478⟩,⟨⟨(R u70 Z664 70),Z3417,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1405,(R u71 Z2000 71),Z2674⟩,⟨⟨Z872,Z3964,Z872,Z872⟩,Z1523,Z2223,Z2786⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2925 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),(R Z4074 u60 60),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1695,Z2381⟩,⟨⟨Z554,Z3257,Z554,Z554⟩,⟨(R Z1290 u154 154),Z4143,(R Z1290 u154 154),(R Z1290 u154 154)⟩,Z1846,(R u57 Z2503 57)⟩,⟨⟨(R Z709 u143 143),Z3633,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1422,Z2042,Z2690⟩,⟨⟨Z900,Z3997,Z900,Z900⟩,Z1546,Z2256,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2849,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z949,(R Z4029 u60 60),Z949,Z949⟩,Z1583,Z2304⟩,⟨⟨Z442,(R u123 (R u121 Z3041 121) 123),Z442,Z442⟩,⟨(R u71 Z1142 71),Z4095,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1742,Z2422⟩,⟨⟨Z578,Z3312,Z578,Z578⟩,⟨(R (R Z1344 u59 59) u155 155),Z4163,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R Z1901 u69 69),Z2594⟩,⟨⟨Z769,Z3910,Z769,Z769⟩,Z1483,Z2128,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨Z161,Z2888,Z161,Z161⟩,⟨Z996,Z4046,Z996,Z996⟩,Z1620,Z2340⟩,⟨⟨Z473,(R u57 Z3122 57),Z473,Z473⟩,⟨Z1186,(R Z4112 u63 63),Z1186,Z1186⟩,Z1778,Z2464⟩,⟨⟨Z618,Z3372,Z618,Z618⟩,Z1377,Z1952,Z2648⟩,⟨⟨(R u65 Z830 65),(R Z3938 u63 63),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,(R Z2169 u122 122),Z2767⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2906,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,(R Z4062 u63 63),Z1041,Z1041⟩,Z1639,Z2366⟩,⟨⟨Z513,(R (R Z3207 u122 122) u125 125),Z513,Z513⟩,⟨(R u57 Z1220 57),Z4128,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1829,Z2482⟩,⟨⟨(R u70 Z673 70),Z3446,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1410,Z2005,Z2678⟩,⟨⟨Z878,Z3972,Z878,Z878⟩,Z1529,Z2228,Z2791⟩⟩,⟨⟨⟨Z368,(R (R (R u57 Z2929 57) u59 59) u185 185),Z368,Z368⟩,⟨(R u70 Z1093 70),Z4078,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1707,Z2386⟩,⟨⟨Z560,Z3293,Z560,Z560⟩,⟨(R Z1294 u154 154),Z4147,(R Z1294 u154 154),(R Z1294 u154 154)⟩,Z1850,Z2554⟩,⟨⟨(R u71 Z721 71),Z3651,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1426,Z2049,Z2694⟩,⟨⟨Z907,(R Z4013 u63 63),Z907,Z907⟩,Z1563,Z2260,Z2813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z4018,Z926,Z926⟩,Z1569,Z2265⟩,⟨⟨(R u65 Z396 65),(R u57 Z2955 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z4083,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1720,Z2410⟩,⟨⟨Z565,Z3301,Z565,Z565⟩,⟨Z1312,(R Z4152 u63 63),Z1312,Z1312⟩,Z1879,(R Z2565 u178 178)⟩,⟨⟨(R u71 Z730 71),Z3794,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,Z2061,Z2699⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2857,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z976 u148 148),Z4034,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1590,(R Z2324 u105 105)⟩,⟨⟨Z453,(R u123 Z3086 123),Z453,Z453⟩,⟨(R u71 Z1152 71),(R Z4101 u63 63),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1748,Z2433⟩,⟨⟨Z592,Z3317,Z592,Z592⟩,Z1353,(R u6 Z1924 6),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z778,Z3918,Z778,Z778⟩,Z1488,(R Z2141 u170 170),Z2754⟩⟩,⟨⟨⟨Z188,Z2893,Z188,Z188⟩,⟨Z1001,Z4051,Z1001,Z1001⟩,Z1625,Z2346⟩,⟨⟨Z484,(R (R Z3180 u64 64) u190 190),Z484,Z484⟩,⟨Z1196,Z4117,Z1196,Z1196⟩,Z1798,Z2469⟩,⟨⟨(R Z628 u69 69),Z3380,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1386,(R u7 Z1978 7),Z2657⟩,⟨⟨Z850,Z3950,Z850,Z850⟩,Z1514,(R (R Z2193 u59 59) u171 171),Z2778⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2911,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z4067,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1656 1),Z2372⟩,⟨⟨Z527,(R u123 Z3244 123),Z527,Z527⟩,⟨(R u57 Z1231 57),Z4134,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1836,Z2487⟩,⟨⟨Z682,Z3524,Z682,Z682⟩,Z1415,Z2025,Z2683⟩,⟨⟨Z889,(R Z3978 u63 63),Z889,Z889⟩,Z1534,Z2238,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2839,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z4022,Z933,Z933⟩,Z1573,Z2269⟩,⟨⟨Z421,(R u123 (R u121 Z3028 121) 123),Z421,Z421⟩,⟨(R u7 Z1116 7),(R Z4087 u60 60),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1725,Z2414⟩,⟨⟨Z569,Z3305,Z569,Z569⟩,⟨(R (R Z1320 u89 89) u122 122),Z4156,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1884,Z2583⟩,⟨⟨Z745,Z3854,Z745,Z745⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2070 57),(R Z2722 u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z981,Z4039,Z981,Z981⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z460,Z3096,Z460,Z460⟩,⟨Z1158,Z4105,Z1158,Z1158⟩,Z1760,Z2444⟩,⟨⟨(R Z604 u5 5),Z3321,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1365,(R u70 Z1941 70),(R u123 Z2629 123)⟩,⟨⟨Z787,Z3928,Z787,Z787⟩,Z1493,Z2158,Z2758⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2898,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z4055,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1629,Z2358⟩,⟨⟨Z496,(R (R Z3184 u64 64) u190 190),Z496,Z496⟩,⟨Z1204,Z4121,Z1204,Z1204⟩,Z1803,Z2473⟩,⟨⟨(R u6 Z650 6),Z3388,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1402,(R u71 Z1994 71),Z2666⟩,⟨⟨Z860,Z3956,Z860,Z860⟩,Z1519,(R u123 Z2206 123),Z2783⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z2918 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,Z4071,Z1057,Z1057⟩,(R u65 Z1679 65),Z2378⟩,⟨⟨(R Z551 u140 140),(R u123 Z3254 123),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1281,(R Z4139 u63 63),Z1281,Z1281⟩,Z1840,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z700 7),Z3611,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1419,Z2035,Z2687⟩,⟨⟨Z896,Z3986,Z896,Z896⟩,Z1539,Z2252,Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2845,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z4026,Z942,Z942⟩,Z1579,Z2273⟩,⟨⟨Z433,(R u123 (R u121 Z3038 121) 123),Z433,Z433⟩,⟨(R u7 Z1129 7),Z4091,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1733,Z2419⟩,⟨⟨Z575,Z3309,Z575,Z575⟩,⟨Z1327,Z4160,Z1327,Z1327⟩,Z1892,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z758,Z3904,Z758,Z758⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2078 57),Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2885 u64 64) u184 184),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z988,Z4043,Z988,Z988⟩,Z1617,Z2333⟩,⟨⟨Z469,(R u57 Z3110 57),Z469,Z469⟩,⟨Z1178,Z4109,Z1178,Z1178⟩,Z1774,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z612,Z3352,Z612,Z612⟩,(R Z1369 u89 89),(R u70 Z1949 70),(R u123 Z2640 123)⟩,⟨⟨Z792,(R Z3934 u60 60),Z792,Z792⟩,Z1499,(R (R Z2166 u105 105) u122 122),Z2764⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2903,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z4059,Z1035,Z1035⟩,Z1636,Z2362⟩,⟨⟨Z506,Z3204,Z506,Z506⟩,⟨Z1213,Z4125,Z1213,Z1213⟩,(R Z1825 u164 164),Z2479⟩,⟨⟨(R u70 Z667 70),Z3422,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1406,(R u71 Z2002 71),Z2675⟩,⟨⟨Z873,Z3966,Z873,Z873⟩,Z1525,Z2224,Z2787⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2926 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z4075,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,Z2382⟩,⟨⟨Z556,(R Z3261 u125 125),Z556,Z556⟩,⟨(R Z1291 u154 154),(R Z4144 u60 60),(R Z1291 u154 154),(R Z1291 u154 154)⟩,Z1847,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z714 71),Z3635,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1423,Z2043,Z2691⟩,⟨⟨Z902,Z4000,Z902,Z902⟩,(R Z1560 u63 63),Z2257,Z2807⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2850,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z950,Z4030,Z950,Z950⟩,Z1584,Z2306⟩,⟨⟨Z443,(R u123 Z3050 123),Z443,Z443⟩,⟨(R u71 Z1144 71),Z4096,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1743,Z2424⟩,⟨⟨Z579,Z3313,Z579,Z579⟩,⟨(R (R Z1345 u59 59) u155 155),(R Z4164 u63 63),(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u6 Z1912 6),Z2604⟩,⟨⟨Z771,Z3912,Z771,Z771⟩,Z1484,Z2135,(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z162,Z2889,Z162,Z162⟩,⟨Z997,(R Z4047 u63 63),Z997,Z997⟩,Z1621,Z2341⟩,⟨⟨Z474,(R u57 Z3123 57),Z474,Z474⟩,⟨Z1190,Z4113,Z1190,Z1190⟩,Z1794,Z2465⟩,⟨⟨Z619,Z3373,Z619,Z619⟩,Z1378,Z1958,Z2650⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3942,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1510,Z2170,Z2768⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2907,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z4063,Z1043,Z1043⟩,Z1640,Z2367⟩,⟨⟨Z521,(R (R Z3209 u122 122) u125 125),Z521,Z521⟩,⟨(R u57 Z1223 57),(R Z4129 u60 60),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1830,Z2483⟩,⟨⟨(R u70 Z674 70),Z3472,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1411,Z2011,Z2679⟩,⟨⟨Z880,(R Z3973 u60 60),Z880,Z880⟩,Z1530,Z2230,Z2792⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u57 Z2951 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z4079,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1710,Z2387⟩,⟨⟨Z561,Z3294,Z561,Z561⟩,⟨(R Z1295 u154 154),Z4148,(R Z1295 u154 154),(R Z1295 u154 154)⟩,Z1851,Z2557⟩,⟨⟨(R u71 Z723 71),Z3661,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,Z2051,Z2695⟩,⟨⟨Z913,(R Z4014 u63 63),Z913,Z913⟩,Z1564,Z2261,Z2818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z2836,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z4019,Z928,Z928⟩,Z1570,Z2266⟩,⟨⟨(R u65 Z399 65),(R u57 Z2956 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z4084,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1721,Z2411⟩,⟨⟨Z566,Z3302,Z566,Z566⟩,⟨(R (R Z1317 u89 89) u122 122),Z4153,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1880,(R Z2567 u178 178)⟩,⟨⟨(R u71 Z732 71),Z3816,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,Z2062,Z2700⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2858,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z977 u148 148),Z4036,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z454,(R u123 Z3087 123),Z454,Z454⟩,⟨(R u71 Z1153 71),Z4102,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1749,Z2434⟩,⟨⟨Z596,Z3318,Z596,Z596⟩,Z1354,(R u70 Z1935 70),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z781,Z3920,Z781,Z781⟩,Z1490,(R Z2143 u170 170),Z2755⟩⟩,⟨⟨⟨Z189,Z2895,Z189,Z189⟩,⟨Z1002,Z4052,Z1002,Z1002⟩,Z1626,Z2348⟩,⟨⟨Z490,(R (R Z3181 u64 64) u190 190),Z490,Z490⟩,⟨Z1198,Z4118,Z1198,Z1198⟩,Z1799,Z2470⟩,⟨⟨(R Z630 u69 69),Z3382,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1387,(R u71 Z1988 71),Z2659⟩,⟨⟨Z854,Z3952,Z854,Z854⟩,Z1516,(R (R Z2194 u59 59) u171 171),Z2780⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z2915 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1054 u69 69),Z4068,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1661 u161 161),Z2374⟩,⟨⟨Z538,Z3245,Z538,Z538⟩,⟨(R u57 Z1232 57),Z4135,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1837,(R u57 Z2490 57)⟩,⟨⟨Z686,Z3545,Z686,Z686⟩,Z1416,Z2028,Z2684⟩,⟨⟨Z892,Z3980,Z892,Z892⟩,Z1535,Z2241,Z2800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z4023,Z935,Z935⟩,Z1575,Z2270⟩,⟨⟨Z424,(R u123 (R u121 Z3029 121) 123),Z424,Z424⟩,⟨(R u7 Z1118 7),Z4088,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1727,Z2415⟩,⟨⟨Z570,Z3306,Z570,Z570⟩,⟨(R Z1321 u122 122),(R Z4157 u63 63),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1886,Z2586⟩,⟨⟨Z749,Z3866,Z749,Z749⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2072 57),(R Z2725 u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2880 u64 64) u184 184),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z984,Z4040,Z984,Z984⟩,Z1614,Z2329⟩,⟨⟨Z463,Z3097,Z463,Z463⟩,⟨Z1163,Z4106,Z1163,Z1163⟩,Z1763,Z2453⟩,⟨⟨Z607,Z3327,Z607,Z607⟩,(R u123 Z1366 123),(R u70 Z1944 70),Z2630⟩,⟨⟨Z789,Z3930,Z789,Z789⟩,Z1494,Z2161,Z2760⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2899,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1031,Z4056,Z1031,Z1031⟩,Z1633,Z2359⟩,⟨⟨Z501,Z3198,Z501,Z501⟩,⟨Z1207,(R Z4122 u63 63),Z1207,Z1207⟩,(R Z1820 u164 164),Z2475⟩,⟨⟨(R u6 Z653 6),Z3390,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1403,(R u71 Z1997 71),(R Z2671 u60 60)⟩,⟨⟨Z863,Z3958,Z863,Z863⟩,Z1520,(R u123 Z2216 123),Z2784⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2923 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),Z4072,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1687 u105 105) u113 113),Z2379⟩,⟨⟨(R Z552 u140 140),(R u123 Z3255 123),(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1283,Z4140,Z1283,Z1283⟩,Z1841,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z704 7),Z3613,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1420,Z2038,Z2688⟩,⟨⟨Z897,Z3991,Z897,Z897⟩,Z1540,Z2253,Z2804⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2846,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,Z4027,Z945,Z945⟩,Z1581,Z2274⟩,⟨⟨Z437,(R u123 (R u121 Z3039 121) 123),Z437,Z437⟩,⟨(R u7 Z1130 7),Z4092,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1736,Z2420⟩,⟨⟨Z576,Z3310,Z576,Z576⟩,⟨Z1328,(R Z4161 u63 63),Z1328,Z1328⟩,Z1895,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z760,Z3906,Z760,Z760⟩,Z1481,(R u57 Z2080 57),Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z990,Z4044,Z990,Z990⟩,Z1618,Z2335⟩,⟨⟨Z471,(R u57 Z3111 57),Z471,Z471⟩,⟨Z1181,(R Z4110 u60 60),Z1181,Z1181⟩,Z1775,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z613,Z3353,Z613,Z613⟩,Z1375,(R u70 Z1950 70),(R Z2643 u113 113)⟩,⟨⟨(R u65 Z821 65),Z3936,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1500,(R (R Z2167 u105 105) u122 122),Z2765⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2904,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,(R Z4060 u60 60),Z1037,Z1037⟩,Z1637,Z2363⟩,⟨⟨Z507,(R (R Z3205 u122 122) u125 125),Z507,Z507⟩,⟨Z1214,Z4126,Z1214,Z1214⟩,Z1827,Z2480⟩,⟨⟨(R u70 Z668 70),Z3424,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1407,(R u71 Z2003 71),Z2676⟩,⟨⟨Z875,Z3968,Z875,Z875⟩,Z1526,Z2225,Z2788⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2927 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),(R Z4076 u63 63),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1704,Z2383⟩,⟨⟨Z557,Z3291,Z557,Z557⟩,⟨(R Z1292 u154 154),Z4145,(R Z1292 u154 154),(R Z1292 u154 154)⟩,Z1848,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z717 71),Z3641,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1424,Z2045,Z2692⟩,⟨⟨Z903,(R Z4009 u60 60),Z903,Z903⟩,Z1561,Z2258,Z2810⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2853,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z951,(R Z4031 u63 63),Z951,Z951⟩,Z1585,Z2311⟩,⟨⟨Z448,(R u123 Z3083 123),Z448,Z448⟩,⟨(R u71 Z1146 71),Z4097,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1744,Z2429⟩,⟨⟨Z580,Z3314,Z580,Z580⟩,⟨(R (R Z1346 u59 59) u155 155),(R Z4165 u60 60),(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u6 Z1918 6),Z2610⟩,⟨⟨Z772,Z3914,Z772,Z772⟩,Z1485,(R Z2138 u170 170),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z163,Z2890,Z163,Z163⟩,⟨Z998,Z4048,Z998,Z998⟩,Z1622,Z2342⟩,⟨⟨Z477,(R u57 Z3124 57),Z477,Z477⟩,⟨Z1191,Z4114,Z1191,Z1191⟩,Z1795,Z2466⟩,⟨⟨Z622,Z3375,Z622,Z622⟩,Z1380,(R u7 Z1965 7),Z2651⟩,⟨⟨Z845,Z3944,Z845,Z845⟩,Z1511,Z2185,Z2770⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2908,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z4064,Z1045,Z1045⟩,(R u1 Z1644 1),Z2368⟩,⟨⟨Z524,(R Z3210 u122 122),Z524,Z524⟩,⟨(R u57 Z1225 57),Z4130,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1831,Z2484⟩,⟨⟨(R u70 Z676 70),Z3491,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1412,Z2016,Z2680⟩,⟨⟨Z882,(R Z3974 u60 60),Z882,Z882⟩,Z1531,Z2232,Z2793⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u57 Z2952 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z4080,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1715,Z2389⟩,⟨⟨Z562,Z3298,Z562,Z562⟩,⟨Z1306,Z4149,Z1306,Z1306⟩,Z1852,(R Z2562 u178 178)⟩,⟨⟨(R u71 Z726 71),Z3690,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1450 u157 157),Z2054,Z2696⟩,⟨⟨Z916,Z4015,Z916,Z916⟩,Z1565,Z2262,Z2819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z2837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,Z4020,Z929,Z929⟩,Z1571,Z2267⟩,⟨⟨(R u65 Z405 65),(R u123 (R u121 Z3026 121) 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z4085,Z1105,Z1105⟩,Z1722,Z2412⟩,⟨⟨Z567,Z3303,Z567,Z567⟩,⟨(R (R Z1318 u89 89) u122 122),Z4154,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1881,Z2579⟩,⟨⟨Z735,Z3817,Z735,Z735⟩,Z1462,Z2063,Z2707⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z978,Z4037,Z978,Z978⟩,(R (R Z1610 u64 64) u160 160),(R Z2326 u125 125)⟩,⟨⟨Z457,(R u123 Z3088 123),Z457,Z457⟩,⟨(R u71 Z1155 71),Z4103,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1752,Z2435⟩,⟨⟨Z599,Z3319,Z599,Z599⟩,(R u123 Z1355 123),(R u70 Z1938 70),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z784,Z3924,Z784,Z784⟩,Z1491,Z2154,Z2756⟩⟩,⟨⟨⟨Z190,Z2896,Z190,Z190⟩,⟨Z1003,Z4053,Z1003,Z1003⟩,Z1627,Z2356⟩,⟨⟨Z493,(R (R Z3182 u64 64) u190 190),Z493,Z493⟩,⟨Z1200,Z4119,Z1200,Z1200⟩,Z1800,Z2471⟩,⟨⟨(R Z631 u69 69),Z3384,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1389,(R u71 Z1991 71),Z2660⟩,⟨⟨Z856,Z3954,Z856,Z856⟩,Z1517,(R (R Z2195 u59 59) u171 171),Z2781⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z2916 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1055 u69 69),Z4069,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1670 65),Z2376⟩,⟨⟨(R Z549 u140 140),Z3246,(R Z549 u140 140),(R Z549 u140 140)⟩,⟨Z1269,(R Z4137 u60 60),Z1269,Z1269⟩,Z1838,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z691 7),Z3546,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1417,Z2033,Z2685⟩,⟨⟨Z894,Z3984,Z894,Z894⟩,Z1536,Z2250,Z2801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2841,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z4024,Z937,Z937⟩,Z1576,Z2271⟩,⟨⟨Z428,(R u123 (R u121 Z3036 121) 123),Z428,Z428⟩,⟨(R u7 Z1124 7),(R Z4089 u63 63),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1730,Z2416⟩,⟨⟨Z572,Z3307,Z572,Z572⟩,⟨Z1322,Z4158,Z1322,Z1322⟩,Z1889,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z751,Z3868,Z751,Z751⟩,(R Z1478 u125 125),(R u57 Z2074 57),Z2729⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2881 u64 64) u184 184),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z4041,Z986,Z986⟩,Z1615,Z2330⟩,⟨⟨Z466,Z3098,Z466,Z466⟩,⟨Z1168,Z4107,Z1168,Z1168⟩,Z1769,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z609,Z3328,Z609,Z609⟩,(R u123 Z1367 123),(R u70 Z1946 70),(R u123 Z2638 123)⟩,⟨⟨Z790,Z3932,Z790,Z790⟩,Z1496,(R (R Z2164 u105 105) u122 122),Z2761⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2901,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z4057,Z1032,Z1032⟩,Z1634,Z2360⟩,⟨⟨Z503,Z3199,Z503,Z503⟩,⟨Z1210,Z4123,Z1210,Z1210⟩,(R Z1823 u164 164),Z2476⟩,⟨⟨(R u70 Z661 70),Z3415,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1404,(R u71 Z1999 71),(R Z2673 u60 60)⟩,⟨⟨Z868,Z3960,Z868,Z868⟩,Z1522,(R Z2218 u105 105),Z2785⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2924 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),Z4073,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,Z2380⟩,⟨⟨(R Z553 u140 140),(R u123 Z3256 123),(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1286,Z4141,Z1286,Z1286⟩,Z1842,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z706 7),Z3632,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1421,Z2040,Z2689⟩,⟨⟨Z898,Z3995,Z898,Z898⟩,Z1545,Z2255,Z2805⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2847,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z948,Z4028,Z948,Z948⟩,Z1582,Z2276⟩,⟨⟨Z440,(R u123 (R u121 Z3040 121) 123),Z440,Z440⟩,⟨(R u71 Z1139 71),Z4094,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1741,Z2421⟩,⟨⟨Z577,Z3311,Z577,Z577⟩,⟨Z1336,(R Z4162 u60 60),Z1336,Z1336⟩,(R Z1900 u69 69),(R Z2593 u122 122)⟩,⟨⟨Z768,Z3908,Z768,Z768⟩,Z1482,Z2117,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z141,Z2887,Z141,Z141⟩,⟨Z994,(R Z4045 u60 60),Z994,Z994⟩,Z1619,Z2339⟩,⟨⟨Z472,(R u57 Z3112 57),Z472,Z472⟩,⟨Z1184,Z4111,Z1184,Z1184⟩,Z1777,Z2463⟩,⟨⟨Z616,Z3359,Z616,Z616⟩,Z1376,(R u70 Z1951 70),Z2647⟩,⟨⟨(R u65 Z824 65),(R Z3937 u63 63),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1508,(R (R Z2168 u105 105) u122 122),Z2766⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2905,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z4061,Z1039,Z1039⟩,Z1638,Z2365⟩,⟨⟨Z512,(R (R Z3206 u122 122) u125 125),Z512,Z512⟩,⟨Z1215,Z4127,Z1215,Z1215⟩,Z1828,Z2481⟩,⟨⟨(R u70 Z670 70),Z3441,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1408,(R u71 Z2004 71),Z2677⟩,⟨⟨Z876,Z3970,Z876,Z876⟩,Z1528,Z2227,Z2790⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2928 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),Z4077,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1705,Z2384⟩,⟨⟨Z559,Z3292,Z559,Z559⟩,⟨(R Z1293 u154 154),(R Z4146 u63 63),(R Z1293 u154 154),(R Z1293 u154 154)⟩,Z1849,Z2541⟩,⟨⟨(R u71 Z720 71),Z3642,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1425,Z2048,Z2693⟩,⟨⟨Z905,(R Z4010 u60 60),Z905,Z905⟩,Z1562,Z2259,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2854,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z973 u148 148),Z4032,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1586,Z2317⟩,⟨⟨Z450,(R u123 Z3084 123),Z450,Z450⟩,⟨(R u71 Z1148 71),Z4098,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1745,Z2430⟩,⟨⟨Z586,Z3315,Z586,Z586⟩,⟨(R (R Z1347 u59 59) u155 155),(R (R Z4166 u60 60) u63 63),(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u6 Z1920 6),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z775,Z3915,Z775,Z775⟩,Z1486,(R Z2139 u170 170),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z164,Z2891,Z164,Z164⟩,⟨Z999,Z4049,Z999,Z999⟩,Z1623,Z2343⟩,⟨⟨Z478,Z3158,Z478,Z478⟩,⟨Z1193,Z4115,Z1193,Z1193⟩,Z1796,Z2467⟩,⟨⟨Z625,Z3376,Z625,Z625⟩,Z1381,(R u7 Z1974 7),Z2653⟩,⟨⟨Z847,Z3946,Z847,Z847⟩,Z1512,Z2188,Z2771⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2909,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z4065,Z1048,Z1048⟩,(R u1 Z1647 1),Z2369⟩,⟨⟨Z525,(R u123 Z3242 123),Z525,Z525⟩,⟨(R u57 Z1226 57),(R Z4131 u63 63),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1833,Z2485⟩,⟨⟨(R u70 Z677 70),Z3500,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1413,Z2019,Z2681⟩,⟨⟨Z884,Z3976,Z884,Z884⟩,Z1532,Z2234,Z2794⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u57 Z2953 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1099 70),Z4081,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1716,Z2393⟩,⟨⟨Z563,Z3299,Z563,Z563⟩,⟨Z1307,(R Z4150 u60 60),Z1307,Z1307⟩,Z1866,(R Z2563 u178 178)⟩,⟨⟨(R u71 Z727 71),Z3696,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1451 u157 157),Z2059,Z2697⟩,⟨⟨Z919,Z4016,Z919,Z919⟩,Z1566,Z2263,Z2833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471313 ok2471313)
