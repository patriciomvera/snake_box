import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2437828 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507057873069) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 15301640197) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 48933972369429)) (node (node (lf 647199) (lf 141303419363565) (lf 647199) (lf 647199)) (node (lf 1044936280432230564) (lf 15302008932) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 9445602264933595545760) (lf 123709622493337)) (node (node (lf 47830836387863) (lf 1157563658807279808) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446957) (lf 123158187999296) (lf 62126769446957) (lf 62126769446957)) (lf 127008023109831) (lf 1843297)) (node (node (lf 2214830101) (lf 3211577) (lf 2214830101) (lf 2214830101)) (lf 3825655861) (lf 15906513101) (lf 130857454854310))) (node (node (node (lf 1597603) (lf 9298240007368015970476) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 10201653272) (lf 55528894341157) (lf 55528894341157)) (lf 34638576148527) (lf 990910679573102740)) (node (node (lf 401425) (lf 9445818463007429755056) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 116558433779736) (lf 837765199746654370) (lf 837765199746654370)) (lf 1613893) (lf 51683221127194)) (node (node (lf 118209782145171) (lf 3326217) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 117661971955796) (lf 3959873587) (lf 3959873587)) (lf 114912455614661) (lf 123709890896033)) (node (node (lf 14832607389) (lf 3227975) (lf 14832607389) (lf 14832607389)) (lf 106115288703129) (lf 4058707078566841499718) (lf 132506789404901))) (node (node (node (lf 1122439) (lf 132507192090831) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 15033491552) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 122060287959190)) (node (node (lf 10403111059) (lf 8389361724) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 125356405981236) (lf 15906218155) (lf 15906218155)) (lf 125907840311491) (lf 68725987057741)) (node (node (lf 3246879176145877778440) (lf 3277077) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 270246767524986900) (lf 126458870415456) (lf 270246767524986900) (lf 270246767524986900)) (lf 8560262138234951729288) (lf 1876069)) (node (node (lf 10671579287) (lf 3285391) (lf 10671579287) (lf 10671579287)) (lf 279255615845777434) (lf 62128917192783) (lf 61030076801067))) (node (node (node (lf 630829) (lf 8855513644349823500462) (lf 630829) (lf 630829)) (node (lf 127005875364007) (lf 12080783412) (lf 127005875364007) (lf 127005875364007)) (lf 292766964886405152) (lf 6510288981)) (node (node (lf 117108257235091) (lf 17114587327) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 138550679928886) (lf 4228243495) (lf 4228243495)) (lf 56630687899719) (lf 6510338127)) (node (node (lf 1269787) (lf 3227941) (lf 1269787) (lf 1269787)) (node (lf 279253966913945638) (lf 17047568490) (lf 279253966913945638) (lf 279253966913945638)) (lf 1679437) (lf 129757943210148)) (node (node (lf 87045020344130017658339344) (lf 12080021509) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311901) (lf 132506252353741) (lf 68726792478821)))) (node (node (node (node (lf 286739) (lf 139104127639757) (lf 286739) (lf 286739)) (node (lf 6644080675) (lf 15704342533) (lf 6644080675) (lf 6644080675)) (lf 7084401006900703232156) (lf 48933972254741)) (node (node (lf 1433745) (lf 132507192074417) (lf 1433745) (lf 1433745)) (node (lf 1044936280432214152) (lf 15704662122) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 1597507) (lf 1008925627905638552)) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953460911) (lf 131954281152576) (lf 12953460911) (lf 12953460911)) (lf 1646665) (lf 436900847076114464)) (node (node (lf 6241361941) (lf 3162431) (lf 6241361941) (lf 6241361941)) (lf 35737953542169) (lf 8707854109071898132676) (lf 130857387475110))) (node (node (node (lf 172037) (lf 62129856929895) (lf 172037) (lf 172037)) (node (lf 11611185315) (lf 12214919222) (lf 11611185315) (lf 11611185315)) (lf 106115691405495) (lf 990910679573102740)) (node (node (lf 1450129) (lf 6577340466) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 126454038577176) (lf 3288703019) (lf 3288703019)) (lf 55531042021443) (lf 6510321749)) (node (node (lf 7896026202252887867526) (lf 3260685) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959840787) (lf 128657088397396) (lf 3959840787) (lf 3959840787)) (lf 119311039013063) (lf 9445746397716005126304)) (node (node (lf 4228128799) (lf 3162443) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 16040730831) (lf 16175145191))) (node (node (node (lf 1122313) (lf 132507192058031) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 15436144742) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 9371810785588751483038) (lf 1777753)) (node (node (lf 46730922074131) (lf 17249050845) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 138550545711156) (lf 12684992677) (lf 12684992677)) (lf 125908377215173) (lf 123709890928845)) (node (node (lf 119307280507029) (lf 3277079) (lf 119307280507029) (lf 119307280507029)) (node (lf 103916265447589) (lf 17047486560) (lf 103916265447589) (lf 103916265447589)) (lf 7181279307) (lf 57731139018789)) (node (node (lf 14966841503) (lf 3187075) (lf 14966841503) (lf 14966841503)) (lf 35738222026797) (lf 62128917192777) (lf 486447590205374506))) (node (node (node (lf 1679505) (lf 62129856946257) (lf 1679505) (lf 1679505)) (node (lf 11208532105) (lf 12483436602) (lf 11208532105) (lf 11208532105)) (lf 106115691389105) (lf 5973385241)) (node (node (lf 99516339658901) (lf 141304359002305) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 116560715481146) (lf 11879702699) (lf 11879702699)) (lf 98530627489893313900199942) (lf 6376054863)) (node (node (lf 3959676955) (lf 3211559) (lf 3959676955) (lf 3959676955)) (lf 279253416822489110) (lf 5436448837) (lf 1892455)) (node (node (lf 123705863954589) (lf 12482723845) (lf 123705863954589) (lf 123705863954589)) (lf 95509714830349899919622172) (lf 8855446076609906966672) (lf 68726792478765)))) (node (node (node (node (lf 1204357) (lf 132507057823917) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 16912449541) (lf 11208532131) (lf 11208532131)) (lf 9298010295745849426076) (lf 396363501956268052)) (node (node (lf 1695879) (lf 141303419347153) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 16912621692) (lf 58827831894059) (lf 58827831894059)) (lf 6644342851) (lf 6376104019)) (node (node (lf 87421443301523) (lf 3285391) (lf 87421443301523) (lf 87421443301523)) (node (lf 16174686381) (lf 117661166649416) (lf 16174686381) (lf 16174686381)) (lf 44535120453641) (lf 123710025212113)) (node (node (lf 10537361557) (lf 3178821) (lf 10537361557) (lf 10537361557)) (lf 11511056563710617616408) (lf 6376005711) (lf 57731273498697))) (node (node (node (lf 1220741) (lf 62129856897071) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 12886007872) (lf 125905692565667) (lf 125905692565667)) (lf 106115691372719) (lf 423386749323591702)) (node (node (lf 1812111379) (lf 2089195) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 17046896664) (lf 3288703013) (lf 3288703013)) (lf 55531042086981) (lf 6241820749)) (node (node (lf 18143619768341) (lf 3211535) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538661834789) (lf 123159664394326) (lf 33538661834789) (lf 33538661834789)) (lf 119311039013061) (lf 7181475939)) (node (node (lf 4228112407) (lf 3211601) (lf 4228112407) (lf 4228112407)) (lf 33539064487963) (lf 14966972615) (lf 15638241481))) (node (node (node (lf 7379382255801213173892) (lf 131407411994831) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12282290339) (lf 16107233392) (lf 12282290339) (lf 12282290339)) (lf 35738356260897) (lf 48934106603545)) (node (node (lf 46731190542357) (lf 16980353213) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 109963377180726) (lf 1433647) (lf 1433647)) (lf 8412670170696942895236) (lf 139103322218653)) (node (node (lf 119307817394325) (lf 3244315) (lf 119307817394325) (lf 119307817394325)) (node (lf 103366442524820) (lf 138553766936676) (lf 103366442524820) (lf 103366442524820)) (lf 12175328513094859710530) (lf 468429893160960036)) (node (node (lf 53328528793629) (lf 1089543) (lf 53328528793629) (lf 53328528793629)) (lf 33539064504349) (lf 114912858317001) (lf 15906726059))) (node (node (node (lf 1417373) (lf 62129722695729) (lf 1417373) (lf 1417373)) (node (lf 12416508041) (lf 13422960712) (lf 12416508041) (lf 12416508041)) (lf 106115557171361) (lf 5973286937)) (node (node (lf 6641530511650192507012) (lf 141304224686305) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 126456320278586) (lf 11745452199) (lf 11745452199)) (lf 118210990497987) (lf 123710025162911)) (node (node (lf 102815008792731) (lf 3162411) (lf 102815008792731) (lf 102815008792731)) (lf 104465954168998) (lf 7315497029) (lf 4058752127208773959718)) (node (node (lf 106113677893785) (lf 13422362629) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187741) (lf 5704933443) (lf 68727060930637)))) (node (node (node (node (lf 1335431) (lf 139104127590573) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 139271) (lf 1351717) (lf 1351717)) (lf 35738356244527) (lf 121510599237781)) (node (node (lf 927837191354318982) (lf 9445818464107210014896) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 96218878664867) (lf 100065759117336) (lf 96218878664867) (lf 96218878664867)) (lf 13356277955) (lf 6241738779)) (node (node (lf 118208171548823) (lf 3350935) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691421747) (lf 128656283091016) (lf 3691421747) (lf 3691421747)) (lf 3837283095438648967176) (lf 123710025113761)) (node (node (lf 12684894365) (lf 3293509) (lf 12684894365) (lf 12684894365)) (lf 12953526455) (lf 7449731147) (lf 7584161893))) (node (node (node (lf 73735) (lf 13503521126143398363182) (lf 73735) (lf 73735)) (node (lf 15369412773) (lf 14228185172) (lf 15369412773) (lf 15369412773)) (lf 140200686117023) (lf 122610110881943)) (node (node (lf 3422740499) (lf 2072701) (lf 3422740499) (lf 3422740499)) (node (lf 7315234853) (lf 109963242962996) (lf 7315234853) (lf 7315234853)) (lf 112713432342723) (lf 8389369885)) (node (node (lf 48930482233367) (lf 3326223) (lf 48930482233367) (lf 48930482233367)) (node (lf 31339638464533) (lf 131955757547606) (lf 31339638464533) (lf 31339638464533)) (lf 128107668971721) (lf 6913024067)) (node (node (lf 10805829787) (lf 3342701) (lf 10805829787) (lf 10805829787)) (lf 279256166205636650) (lf 1712209) (lf 61030211084387))) (node (node (node (lf 237573) (lf 140203773452495) (lf 237573) (lf 237573)) (node (lf 15503646887) (lf 2080903) (lf 15503646887) (lf 15503646887)) (lf 292768064666533936) (lf 5973401673)) (node (node (lf 83418980732527781374738436) (lf 17249067199) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 125356540198966) (lf 7449485359) (lf 7449485359)) (lf 47833655337027) (lf 1135030266232406172)) (node (node (lf 7969822190145161576596) (lf 3244321) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1499191) (lf 138553901154406) (lf 1499191) (lf 1499191)) (lf 129206509461699) (lf 130307766132901)) (node (node (lf 35736342732825) (lf 1089553) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977645) (lf 132505178595529) (lf 62129722712165))) (node (node (node (lf 253969) (lf 4169459615997977296944) (lf 253969) (lf 253969)) (node (lf 15637880997) (lf 14362484822) (lf 15637880997) (lf 15637880997)) (lf 141300197728417) (lf 123709622509769)) (node (node (lf 1237015) (lf 1157564759124345056) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 17047175226) (lf 16040452263) (lf 16040452263)) (lf 127008023060679) (lf 140202699579551)) (node (node (lf 102265051635858) (lf 3178801) (lf 102265051635858) (lf 102265051635858)) (lf 104465886920854) (lf 13758980293) (lf 131407277777063)) (node (node (lf 7084274890716363292816) (lf 14362001413) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021045) (lf 5839151123) (lf 110016382146554406048989228))))) (node (node (node (node (node (lf 286725) (lf 139104127639781) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 15301910628) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 51132995625029)) (node (node (lf 647215) (lf 132507192107217) (lf 647215) (lf 647215)) (node (lf 1044931881714614408) (lf 15435874321) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 9445602264933595480224) (lf 119311307448473)) (node (node (lf 47832447000599) (lf 3162371) (lf 47832447000599) (lf 47832447000599)) (node (lf 11215908654132681342992) (lf 125357211287616) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 7896134315035445444742) (lf 53332689952801)) (node (node (lf 4093911069) (lf 3178813) (lf 4093911069) (lf 4093911069)) (lf 35737953558553) (lf 14832738501) (lf 1071984270166769830))) (node (node (node (lf 873787397950718084) (lf 9298226494919463764140) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773132750418740527108) (lf 12080021511) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 34638576148511) (lf 120960776315028)) (node (node (lf 663569) (lf 811091) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 117657945423896) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734143692867) (lf 50583038410778)) (node (node (lf 118209782210711) (lf 3178765) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691405347) (lf 123159530176596) (lf 3691405347) (lf 3691405347)) (lf 119310502125765) (lf 9445746397716005191888)) (node (node (lf 8117414157133615939732) (lf 3260743) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416622745) (lf 14027448523) (lf 128108608659657))) (node (node (node (lf 1237127) (lf 132507192090799) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 15301640199) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 118761685827734)) (node (node (lf 84672462880915) (lf 68726725247036) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 126455917625396) (lf 11879686309) (lf 11879686309)) (lf 125908377182403) (lf 68725987057693)) (node (node (lf 3246879176145877762056) (lf 3326229) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 252230719546621972) (lf 128657893703776) (lf 252230719546621972) (lf 252230719546621972)) (lf 8560262142083443769480) (lf 59930162520133)) (node (node (lf 12819095707) (lf 3309935) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 53331750395977) (lf 495455339820105802))) (node (node (node (lf 9887797121271134814212) (lf 9372026984762365821102) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707295297670) (lf 12214255633) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691421881) (lf 53332287332377)) (node (node (lf 99516339626131) (lf 140203773386943) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 17047142454) (lf 7449468967) (lf 7449468967)) (lf 56630151012419) (lf 6510338079)) (node (node (lf 17044376608787) (lf 3309861) (lf 17044376608787) (lf 17044376608787)) (node (lf 279253966913945622) (lf 138554572243056) (lf 279253966913945622) (lf 279253966913945622)) (lf 5436448843) (lf 1062977070777794724)) (node (node (lf 87046200935750735069642768) (lf 12080685108) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570810925) (lf 132506252353737) (lf 59930565189709)))) (node (node (node (node (lf 548883) (lf 139104127639725) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 15704563818) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401697964) (lf 51132995510293)) (node (node (lf 1695889) (lf 141303419363537) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 16107044881) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 977398781112287384)) (node (node (lf 84022336846697872777953286) (lf 3227907) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686383) (lf 138551351017536) (lf 16174686383) (lf 16174686383)) (lf 44535120453701) (lf 436900846807679008)) (node (node (lf 6241624093) (lf 3211583) (lf 6241624093) (lf 6241624093)) (lf 4362543157) (lf 1695823) (lf 1908841))) (node (node (node (lf 303109) (lf 62129856929871) (lf 303109) (lf 303109)) (node (lf 12148056227) (lf 12482723847) (lf 12148056227) (lf 12148056227)) (lf 106115691405487) (lf 1761367)) (node (node (lf 1712273) (lf 2089213) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 128653061865496) (lf 3020251173) (lf 3020251173)) (lf 46734412161093) (lf 6510321741)) (node (node (lf 7896026205551489900678) (lf 3293453) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1482805) (lf 131955623329876) (lf 1482805) (lf 1482805)) (lf 128107132035271) (lf 9445746397715736690848)) (node (node (lf 6375612447) (lf 3244363) (lf 6375612447) (lf 6375612447)) (lf 34638710399019) (lf 13893198023) (lf 15638257865))) (node (node (node (lf 9739988966106397196292) (lf 140203907735759) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 15704342535) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 9371806279240076607646) (lf 53332287348821)) (node (node (lf 46731190509587) (lf 17249050813) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 17047126068) (lf 15906218149) (lf 15906218149)) (lf 125908377247941) (lf 139103322218709)) (node (node (lf 119307817394327) (lf 3326231) (lf 119307817394327) (lf 119307817394327)) (node (lf 103915996881045) (lf 126459138850916) (lf 103915996881045) (lf 103915996881045)) (lf 5302214723) (lf 59930162274341)) (node (node (lf 8191210140627843104918) (lf 3219847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026781) (lf 101553310987325458780586000) (lf 495454789460115498))) (node (node (node (lf 1286277) (lf 62129856946225) (lf 1286277) (lf 1286277)) (node (lf 15637733541) (lf 12885426193) (lf 15637733541) (lf 15637733541)) (lf 106115691389089) (lf 6510288969)) (node (node (lf 117108525703317) (lf 141304358904033) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 117660227125306) (lf 11879702695) (lf 11879702695)) (lf 98531217785703672605851654) (lf 6376054815)) (node (node (lf 3959644179) (lf 3227943) (lf 3959644179) (lf 3959644179)) (lf 105015777091751) (lf 6241787981) (lf 56631493189671)) (node (node (lf 106113677910169) (lf 12483338298) (lf 106113677910169) (lf 106113677910169)) (lf 95509714830349899516968988) (lf 8855446076609772716176) (lf 68727060930661)))) (node (node (node (node (lf 1335429) (lf 139104396091597) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 16912523388) (lf 11476967587) (lf 11476967587)) (lf 9298023808193998979228) (lf 414377900465750036)) (node (node (lf 1433759) (lf 141303419347121) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 2080785) (lf 58827831861283) (lf 58827831861283)) (lf 6644359235) (lf 6376104011)) (node (node (lf 100615582834835) (lf 3293443) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607917) (lf 123158724870216) (lf 132504104607917) (lf 132504104607917)) (lf 44535120437257) (lf 141302345490653)) (node (node (lf 12684861595) (lf 3195205) (lf 12684861595) (lf 12684861595)) (lf 106115288719541) (lf 7449747535) (lf 7584161895))) (node (node (node (lf 1351813) (lf 61030076833871) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 13422362631) (lf 125906229436579) (lf 125906229436579)) (lf 106115691372703) (lf 396364601467912214)) (node (node (lf 3422724115) (lf 2089147) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 100067638165556) (lf 4094042157) (lf 4094042157)) (lf 97926090784102505085681668) (lf 8389369941)) (node (node (lf 13745439023113) (lf 3244303) (lf 13745439023113) (lf 13745439023113)) (node (lf 33538661834773) (lf 125358687682646) (lf 33538661834773) (lf 33538661834773)) (lf 128107132035269) (lf 6778806339)) (node (node (lf 6375596055) (lf 3244369) (lf 6375596055) (lf 6375596055)) (lf 33539064422427) (lf 16040714439) (lf 16175145161))) (node (node (node (lf 237585) (lf 131407411994799) (lf 237585) (lf 237585)) (node (lf 15503515811) (lf 16912449543) (lf 15503515811) (lf 15503515811)) (lf 35738356162593) (lf 53332287348809)) (node (node (lf 46732801155093) (lf 1153060608667254972) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 116560447045686) (lf 3288719403) (lf 3288719403)) (lf 8412670172895966150788) (lf 139103053717709)) (node (node (lf 119309428007061) (lf 3277083) (lf 119309428007061) (lf 119309428007061)) (node (lf 101167217803412) (lf 17047519332) (lf 101167217803412) (lf 101167217803412)) (lf 113813212455107) (lf 486444291670442020)) (node (node (lf 35736342749209) (lf 1106053) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860085) (lf 123709085573325) (lf 131407411765419))) (node (node (node (lf 1679517) (lf 62129722499121) (lf 1679517) (lf 1679517)) (node (lf 15637880999) (lf 14227767313) (lf 15637880999) (lf 15637880999)) (lf 141300197728441) (lf 123709622509781)) (node (node (lf 7822122132367603810436) (lf 141304224686273) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 128655343566906) (lf 12819226795) (lf 12819226795)) (lf 127007083520195) (lf 140202833862863)) (node (node (lf 102814874558611) (lf 3195179) (lf 102814874558611) (lf 102814874558611)) (lf 104465954168982) (lf 7315628109) (lf 468430992672604198)) (node (node (lf 123705863938201) (lf 13422862408) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472891) (lf 5704933395) (lf 68727060930605)))) (node (node (node (node (lf 1597575) (lf 9298240007368016167116) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 1187847) (lf 29140078338083) (lf 29140078338083)) (lf 35738356244511) (lf 119311307415701)) (node (node (lf 1187857) (lf 8892402629997261095088) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 102264782405656) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 6376022043)) (node (node (lf 118209782161559) (lf 3178761) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959857203) (lf 131954818023496) (lf 3959857203) (lf 3959857203)) (lf 3837319124235667931144) (lf 141302345490593)) (node (node (lf 14832378013) (lf 3342661) (lf 14832378013) (lf 14832378013)) (lf 106115288719513) (lf 6375989319) (lf 62129454227529))) (node (node (node (lf 188423) (lf 13503516619794991923246) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 14362001415) (lf 125906229502117) (lf 125906229502117)) (lf 105015911309487) (lf 119311441649815)) (node (node (lf 3025491222364862709779) (lf 68726792364093) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315365933) (lf 116560312827956) (lf 7315365933) (lf 7315365933)) (lf 117111478853827) (lf 53332555767885)) (node (node (lf 18143619751945) (lf 3178773) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538661720085) (lf 138552827412566) (lf 33538661720085) (lf 33538661720085)) (lf 8560262142083443769540) (lf 6913024035)) (node (node (lf 10805829783) (lf 3162479) (lf 10805829783) (lf 10805829783)) (lf 279256166205636634) (lf 53331750412365) (lf 61030211084331))) (node (node (node (lf 368645) (lf 140203773452463) (lf 368645) (lf 368645)) (node (lf 100617059360931) (lf 10200743953) (lf 100617059360931) (lf 100617059360931)) (lf 292768064666533920) (lf 48934106505241)) (node (node (lf 83418980840616371454885892) (lf 141304358756543) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3154468903) (lf 126456051843126) (lf 3154468903) (lf 3154468903)) (lf 56629748359235) (lf 1135028616360984732)) (node (node (lf 7969822186296669536392) (lf 3277089) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638307680279) (lf 17047535718) (lf 34638307680279) (lf 34638307680279)) (lf 113263389532354) (lf 128108474179749)) (node (node (lf 53328528777241) (lf 1187973) (lf 53328528777241) (lf 53328528777241)) (lf 35738221977629) (lf 132506252353743) (lf 68727060930667))) (node (node (node (lf 385041) (lf 508967238280806448) (lf 385041) (lf 385041)) (node (lf 15637881009) (lf 15033171985) (lf 15637881009) (lf 15637881009)) (lf 141300197630113) (lf 123709622509721)) (node (node (lf 30238247673875) (lf 1157564759124345024) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040583343) (lf 109964048269376) (lf 16040583343) (lf 16040583343)) (lf 118211393151171) (lf 1008928926440472734)) (node (node (lf 1286173) (lf 3211569) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 15906480331) (lf 128108608413863)) (node (node (lf 8264866511433774596240) (lf 14362386518) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138605) (lf 680003) (lf 132507057873125))))) (node (node (node (node (node (lf 548869) (lf 130307900350669) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 15435874309) (lf 2885984291) (lf 2885984291)) (lf 139100905971885) (lf 51132995624981)) (node (node (lf 9961593105864873607174) (lf 132507192107185) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1044936279761125512) (lf 15436226662) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 9445602264933327044768) (lf 123709622395033)) (node (node (lf 47830836371475) (lf 3187075) (lf 47830836371475) (lf 47830836371475)) (node (lf 11216124826914795126800) (lf 126456722931776) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8486430125394151096454) (lf 436900847076180048)) (node (node (lf 6241394717) (lf 3244349) (lf 6241394717) (lf 6241394717)) (lf 4362543159) (lf 15906480325) (lf 127558852591782))) (node (node (node (lf 1089541) (lf 9298240007367613317292) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 12080701492) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 11732417495893935505438) (lf 118761551593620)) (node (node (lf 1187977) (lf 811059) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 123155503644696) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530236715075) (lf 51682550038554)) (node (node (lf 6715326495144419672198) (lf 3195149) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691405331) (lf 125358553464916) (lf 3691405331) (lf 3691405331)) (lf 128106595147973) (lf 8302034753247350751392)) (node (node (lf 1302559) (lf 3293511) (lf 1302559) (lf 1302559)) (lf 12953526425) (lf 14027448519) (lf 15638257893))) (node (node (node (lf 1368199) (lf 140203907735783) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 15301927012) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 999917878962077846)) (node (node (lf 1220629) (lf 68726725247036) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 128654940913716) (lf 12685025453) (lf 12685025453)) (lf 117111747322053) (lf 68725718556749)) (node (node (lf 88520954929301) (lf 3211543) (lf 88520954929301) (lf 88520954929301)) (node (lf 270245118056103956) (lf 131956428636256) (lf 270245118056103956) (lf 270245118056103956)) (lf 8560262142083443753096) (lf 59930162520101)) (node (node (lf 12819095703) (lf 3342703) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 62127843418185) (lf 495455339820105770))) (node (node (node (lf 1286289) (lf 9372022478413690945710) (lf 1286289) (lf 1286289)) (node (lf 11879637157) (lf 12215001142) (lf 11879637157) (lf 11879637157)) (lf 106115691421873) (lf 5973385289)) (node (node (lf 117108525670547) (lf 1153061708313116862) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 105565599039546) (lf 7449600047) (lf 7449600047)) (lf 56630687883331) (lf 53332690001999)) (node (node (lf 3959660571) (lf 3326245) (lf 3959660571) (lf 3959660571)) (node (lf 252231819058266134) (lf 17047617648) (lf 252231819058266134) (lf 252231819058266134)) (lf 5167996997) (lf 127558718357668)) (node (node (lf 87046201075363972919820304) (lf 12214255621) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570810909) (lf 8265082710607389065360) (lf 59930565189677)))) (node (node (node (node (lf 548899) (lf 139104396091621) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 16107044869) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401697948) (lf 414379549934633028)) (node (node (lf 1302663) (lf 132507191877809) (lf 1302663) (lf 1302663)) (node (lf 25841543503907) (lf 16107315312) (lf 25841543503907) (lf 25841543503907)) (lf 5033730115) (lf 1008925627905540248)) (node (node (lf 84023517438318590189256710) (lf 3252619) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607919) (lf 17047224384) (lf 132504104607919) (lf 132504104607919)) (lf 40136939708425) (lf 436899747296051232)) (node (node (lf 3394471143134332141588) (lf 3244351) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 3825639449) (lf 5436465227) (lf 62129454243941))) (node (node (node (lf 565253) (lf 62129856929839) (lf 565253) (lf 565253)) (node (lf 15369281699) (lf 12483354682) (lf 15369281699) (lf 15369281699)) (lf 106115691405471) (lf 52232641372183)) (node (node (lf 1204243) (lf 2072811) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 131951596797976) (lf 4094009387) (lf 4094009387)) (lf 55530505183301) (lf 8389402717)) (node (node (lf 7896026205551422750854) (lf 3326221) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339638579237) (lf 138552693194836) (lf 31339638579237) (lf 31339638579237)) (lf 114912455614601) (lf 9445746396616225063072)) (node (node (lf 2080595991) (lf 3342667) (lf 2080595991) (lf 2080595991)) (lf 34638710399003) (lf 14966972619) (lf 132506789388489))) (node (node (node (lf 9740205138888510980100) (lf 140203907735727) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 15704580202) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1581121) (lf 48934106603593)) (node (node (lf 46732801122323) (lf 16980484317) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 102266795671606) (lf 15906349229) (lf 15906349229)) (lf 7822338331541218279556) (lf 123709890928797)) (node (node (lf 119309428007063) (lf 3162395) (lf 119309428007063) (lf 119309428007063)) (node (lf 846777897163456660) (lf 128658162139236) (lf 846777897163456660) (lf 846777897163456660)) (lf 7181295691) (lf 486445941139456068)) (node (node (lf 1318945) (lf 57349) (lf 1318945) (lf 1318945)) (lf 68723839311931) (lf 101553901283135817486237712) (lf 16040960235))) (node (node (node (lf 1417349) (lf 62129856716849) (lf 1417349) (lf 1417349)) (node (lf 12416589991) (lf 12886089792) (lf 12416589991) (lf 12416589991)) (lf 141300197744825) (lf 53332287234073)) (node (node (lf 117110136316053) (lf 141304358904001) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 123157785346106) (lf 12819243183) (lf 12819243183)) (lf 98531217821735768159698950) (lf 123710025162959)) (node (node (lf 10404224882845128286226) (lf 3260711) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015777091735) (lf 7315529805) (lf 495453140528414790)) (node (node (lf 123705863954585) (lf 12885426181) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187765) (lf 5839167571) (lf 62129722662989)))) (node (node (node (node (lf 1597573) (lf 139104396091565) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 2080773) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 414379549934518292)) (node (node (lf 1695903) (lf 132507057660081) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 2080913) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644392003) (lf 6241804363)) (node (node (lf 118207768879251) (lf 3318163) (lf 118207768879251) (lf 118207768879251)) (node (lf 16174817457) (lf 125357748158536) (lf 16174817457) (lf 16174817457)) (lf 3837319128084159971396) (lf 123710025212065)) (node (node (lf 14832345243) (lf 3227973) (lf 14832345243) (lf 14832345243)) (lf 12416639157) (lf 5302214727) (lf 62129454243913))) (node (node (node (lf 1613957) (lf 61030076833839) (lf 1613957) (lf 1613957)) (node (lf 12148121765) (lf 13422878792) (lf 12148121765) (lf 12148121765)) (lf 140200686117047) (lf 423386749323493398)) (node (node (lf 5570207763) (lf 1925307) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 102266661453876) (lf 7315267629) (lf 7315267629)) (lf 97926681079912863791333380) (lf 6241820701)) (node (node (lf 18143619768329) (lf 3260687) (lf 18143619768329) (lf 18143619768329)) (node (lf 29140480991253) (lf 126458199326806) (lf 29140480991253) (lf 29140480991253)) (lf 114912455598217) (lf 6778806307)) (node (node (lf 6375858207) (lf 3342673) (lf 6375858207) (lf 6375858207)) (lf 34638576115755) (lf 16040845519) (lf 1080992019110461640))) (node (node (node (lf 368657) (lf 140203773485263) (lf 368657) (lf 368657)) (node (lf 12282355879) (lf 16912539772) (lf 12282355879) (lf 12282355879)) (lf 35738222010417) (lf 6510288983)) (node (node (lf 46732801187861) (lf 17249067247) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 117659958689846) (lf 3288719399) (lf 3288719399)) (lf 8412670172896167501956) (lf 139103053717661)) (node (node (lf 6789122479188201341064) (lf 3178785) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103366241058964) (lf 128658296356966) (lf 103366241058964) (lf 103366241058964)) (lf 129206509478091) (lf 486445941139210276)) (node (node (lf 53328528793625) (lf 139269) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860077) (lf 132505178595533) (lf 1071986469458493610))) (node (node (node (lf 1679533) (lf 508967238281003088) (lf 1679533) (lf 1679533)) (node (lf 12416589989) (lf 14228267092) (lf 12416589989) (lf 12416589989)) (lf 106115557105825) (lf 119311441764553)) (node (node (lf 7822230220957683957892) (lf 141304224555201) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 131953878499386) (lf 16040452267) (lf 16040452267)) (lf 118211393167559) (lf 140202833862815)) (node (node (lf 102815008776339) (lf 3244331) (lf 102815008776339) (lf 102815008776339)) (lf 101167352037526) (lf 3984911095072614334532) (lf 495453140528185382)) (node (node (lf 123708011454621) (lf 14227767301) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665325) (lf 712787) (lf 68726792429645)))) (node (node (node (node (lf 1335443) (lf 9298240007368016167084) (lf 1335443) (lf 1335443)) (node (lf 55528357404707) (lf 1105937) (lf 55528357404707) (lf 55528357404707)) (lf 35738356211759) (lf 121510330671253)) (node (node (lf 139273) (lf 9445818464107209818288) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 105563317338136) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 51683221192778)) (node (node (lf 100615985488019) (lf 3211529) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187619) (lf 138551887888456) (lf 3557187619) (lf 3557187619)) (lf 3837319128084159971336) (lf 141302345474265)) (node (node (lf 12684861589) (lf 3162439) (lf 12684861589) (lf 12684861589)) (lf 12416639129) (lf 7449731143) (lf 7047258185))) (node (node (node (lf 319495) (lf 132507192090855) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 14362402902) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911309471) (lf 122609976533143)) (node (node (lf 10134659219) (lf 8389492828) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 117659824472116) (lf 11879686315) (lf 11879686315)) (lf 125907571876035) (lf 68725987057749)) (node (node (lf 3246879176145877778452) (lf 3195157) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 2213861519564692815892) (lf 17047404630) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 7969930299079227113608) (lf 7181459523)) (node (node (lf 12819112095) (lf 3211631) (lf 12819112095) (lf 12819112095)) (lf 279256166205571098) (lf 53331750412361) (lf 59930565173323))) (node (node (node (lf 368669) (lf 9372026984762366017742) (lf 368669) (lf 368669)) (node (lf 127005338427555) (lf 10201735192) (lf 127005338427555) (lf 127005338427555)) (lf 292768064666468384) (lf 5973401625)) (node (node (lf 86321931657363) (lf 17114718431) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 128655075131446) (lf 4228243499) (lf 4228243499)) (lf 47834058006599) (lf 1826911)) (node (node (lf 7969822190145161576584) (lf 3178789) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 30239992635415) (lf 131957099724906) (lf 30239992635415) (lf 30239992635415)) (lf 128656686547147) (lf 130307497435301)) (node (node (lf 53330676293661) (lf 10200743941) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311925) (lf 123709085556937) (lf 62129722712141))) (node (node (node (lf 647185) (lf 508967238012370992) (lf 647185) (lf 647185)) (node (lf 15637815433) (lf 15033573472) (lf 15637815433) (lf 15637815433)) (lf 7121298999747529801888) (lf 119311441666201)) (node (node (lf 47830433718291) (lf 1157564759124213952) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 116561118134336) (lf 1450033) (lf 1450033)) (lf 127007486173379) (lf 1144037465621381278)) (node (node (lf 1946378261) (lf 3244337) (lf 1946378261) (lf 1946378261)) (lf 35737953558581) (lf 14027432133) (lf 131407143297191)) (node (node (lf 8265006124671624773776) (lf 15033171973) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557138589) (lf 679955) (lf 139104396091627))))) (node (node (node (node (node (lf 286727) (lf 130307900350637) (lf 286727) (lf 286727)) (node (lf 3422855203) (lf 15436128358) (lf 3422855203) (lf 3422855203)) (lf 139100905971869) (lf 46734814781461)) (node (node (lf 1302673) (lf 132507192074449) (lf 1302673) (lf 1302673)) (node (lf 1044936280432230536) (lf 15704342545) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 9445602263833815416992) (lf 1008925627905638600)) (node (node (lf 47832446984211) (lf 3195139) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030849709) (lf 128655746220096) (lf 132503030849709) (lf 132503030849709)) (lf 8486466157489704943750) (lf 436900847076180000)) (node (node (lf 4093878293) (lf 3277117) (lf 4093878293) (lf 4093878293)) (lf 3825655833) (lf 15906611405) (lf 1071984270166769830))) (node (node (node (lf 73733) (lf 1957999) (lf 73733) (lf 73733)) (node (lf 10773348927599370608644) (lf 12214255623) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 11732412989545260630046) (lf 120960574849172)) (node (node (lf 1319057) (lf 679987) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 125354526933016) (lf 1417261) (lf 1417261)) (lf 46734412128323) (lf 1810525)) (node (node (lf 7895918115861830975622) (lf 3244301) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959840803) (lf 126458065109076) (lf 3959840803) (lf 3959840803)) (lf 110514274869385) (lf 9445746397716005191840)) (node (node (lf 2214846487) (lf 3342663) (lf 2214846487) (lf 2214846487)) (lf 864792845495992472) (lf 14966989007) (lf 132506789404873))) (node (node (node (lf 1630343) (lf 132507192058063) (lf 1630343) (lf 1630343)) (node (lf 10846928735012479320070) (lf 15435874311) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 7084410014100092207262) (lf 122060220711062)) (node (node (lf 29138736029715) (lf 17249050861) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 131953475846196) (lf 15906250925) (lf 15906250925)) (lf 125907840344261) (lf 68725718556701)) (node (node (lf 101715094462613) (lf 3227927) (lf 101715094462613) (lf 101715094462613)) (node (lf 270246767524872212) (lf 138553498501216) (lf 270246767524872212) (lf 270246767524872212)) (lf 1663051) (lf 55531981545509)) (node (node (lf 14966579351) (lf 3252619) (lf 14966579351) (lf 14966579351)) (lf 35738222026805) (lf 62128917192781) (lf 495455339819909162))) (node (node (node (lf 1417361) (lf 1974385) (lf 1417361) (lf 1417361)) (node (lf 12416508069) (lf 12482723857) (lf 12416508069) (lf 12416508069)) (lf 106115691421857) (lf 48933972287513)) (node (node (lf 117110136283283) (lf 141304359002353) (lf 117110136283283) (lf 117110136283283)) (node (lf 4058562945784431853606) (lf 109963645616186) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 56630687948871) (lf 53332690001951)) (node (node (lf 2080595987) (lf 3162407) (lf 2080595987) (lf 2080595987)) (node (lf 279253966913847318) (lf 17047715964) (lf 279253966913847318) (lf 279253966913847318)) (lf 6241755211) (lf 129757741613220)) (node (node (lf 106113677910173) (lf 12214902838) (lf 106113677910173) (lf 106113677910173)) (lf 95507501207548606221221916) (lf 8855378520966094717072) (lf 68726792478797)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057823949) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3615787041520735256611) (lf 16107217008) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 9298023808194401632412) (lf 414379549934632980)) (node (node (lf 1433735) (lf 132507057856721) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 16912449553) (lf 58827831877675) (lf 58827831877675)) (lf 5570601027) (lf 1008925627771322520)) (node (node (lf 84023517546408279781031942) (lf 3260675) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953460909) (lf 116561655005256) (lf 12953460909) (lf 12953460909)) (lf 48933703852103) (lf 123710025212121)) (node (node (lf 10805813403) (lf 3350935) (lf 10805813403) (lf 10805813403)) (lf 4362543129) (lf 5436465223) (lf 7047274597))) (node (node (node (lf 1122437) (lf 62129856897103) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 12885426183) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117051) (lf 423386749323591750)) (node (node (lf 1543675923) (lf 2072763) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 138548666662936) (lf 7315234859) (lf 7315234859)) (lf 55531042054213) (lf 6510321693)) (node (node (lf 1253401) (lf 3162383) (lf 1253401) (lf 1253401)) (node (lf 31339638579221) (lf 17047388244) (lf 31339638579221) (lf 31339638579221)) (lf 128107668906183) (lf 6913040483)) (node (node (lf 6375596059) (lf 3178833) (lf 6375596059) (lf 6375596059)) (lf 33539064487979) (lf 16040714443) (lf 16175145189))) (node (node (node (lf 13490135177) (lf 140203773485287) (lf 13490135177) (lf 13490135177)) (node (lf 11745419427) (lf 16107044871) (lf 11745419427) (lf 11745419427)) (lf 35738356260913) (lf 5973401685)) (node (node (lf 29139004497941) (lf 16980484285) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 105565330604086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412634141899923931268) (lf 139103322218701)) (node (node (lf 101715631349909) (lf 3195163) (lf 101715631349909) (lf 101715631349909)) (node (lf 103366442524836) (lf 131956697071716) (lf 103366442524836) (lf 103366442524836)) (lf 7181262915) (lf 486445941139456036)) (node (node (lf 35736342749213) (lf 1105925) (lf 35736342749213) (lf 35736342749213)) (lf 33539064504365) (lf 101553901350691461298487312) (lf 131407546245323))) (node (node (node (lf 1679493) (lf 62129722695761) (lf 1679493) (lf 1679493)) (node (lf 15637815463) (lf 13422362641) (lf 15637815463) (lf 15637815463)) (lf 106115691323553) (lf 6510288921)) (node (node (lf 117110136348821) (lf 141304358772929) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 125356808634426) (lf 16040468655) (lf 16040468655)) (lf 113812943986883) (lf 140202833862871)) (node (node (lf 87421711769747) (lf 3309863) (lf 87421711769747) (lf 87421711769747)) (lf 105015642742935) (lf 6241755205) (lf 495453140528414758)) (node (node (lf 123708011454623) (lf 12885991488) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187757) (lf 696403) (lf 62129722662957)))) (node (node (node (node (lf 1204359) (lf 139104127590605) (lf 1204359) (lf 1204359)) (node (lf 93469629776035) (lf 2080901) (lf 93469629776035) (lf 93469629776035)) (lf 35738356244535) (lf 121510599237829)) (node (node (lf 1695919) (lf 9445818464107210014928) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 98966247473176) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 3615931174303144902723) (lf 6241804315)) (node (node (lf 100615985504407) (lf 3326211) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855301943827497320592) (lf 126457259802696) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 3246987285079943315464) (lf 123710025179345)) (node (node (lf 10805813397) (lf 3260741) (lf 10805813397) (lf 10805813397)) (lf 101717107974297) (lf 6375989323) (lf 7047274569))) (node (node (node (lf 1105927) (lf 13503521126143666798638) (lf 1105927) (lf 1105927)) (node (lf 15369347237) (lf 14227767303) (lf 15369347237) (lf 15369347237)) (lf 140200686117039) (lf 423386199232135190)) (node (node (lf 1812127763) (lf 139654890078394) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 105565196386356) (lf 4094009381) (lf 4094009381)) (lf 97926681115943859833552900) (lf 8389369933)) (node (node (lf 31338296188951) (lf 3293455) (lf 31338296188951) (lf 31338296188951)) (node (lf 33538930286629) (lf 128657222615126) (lf 33538930286629) (lf 33538930286629)) (lf 128107668906181) (lf 7181492323)) (node (node (lf 3468267126628559306774) (lf 3318163) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 34638576115739) (lf 8781650092566125297862) (lf 1925227))) (node (node (node (lf 630801) (lf 140203773485231) (lf 630801) (lf 630801)) (node (lf 15503581351) (lf 2080775) (lf 15503581351) (lf 15503581351)) (lf 35738221944865) (lf 53332287348761)) (node (node (lf 83417800140907063963435012) (lf 17249067231) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 123157516910646) (lf 4228259887) (lf 4228259887)) (lf 1630279) (lf 1008927826794610844)) (node (node (lf 7969714099905612644488) (lf 3211553) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 846777897163456660) (lf 131956831289446) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206375243971) (lf 130307766132933)) (node (node (lf 53330676293663) (lf 1187845) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860061) (lf 123709085573321) (lf 1941613))) (node (node (node (lf 918828892453732484) (lf 508967238281003056) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15637815461) (lf 14362001425) (lf 15637815461) (lf 15637815461)) (lf 141300197728433) (lf 119311441764505)) (node (node (lf 7822230220957885309060) (lf 141303419248833) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226791) (lf 138550948364346) (lf 12819226791) (lf 12819226791)) (lf 127007486189767) (lf 140202699579599)) (node (node (lf 102265185861787) (lf 3309867) (lf 102265185861787) (lf 102265185861787)) (lf 855785096552431766) (lf 14027432139) (lf 495452590436827174)) (node (node (lf 123708011454617) (lf 14228168788) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665309) (lf 5839151171) (lf 68726792429613)))) (node (node (node (node (lf 1597587) (lf 8855504637150434525356) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 10200743943) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211743) (lf 120960776315076)) (node (node (lf 270353) (lf 9445818464106941382832) (lf 270353) (lf 270353)) (node (lf 129204361715875) (lf 109961363914776) (lf 129204361715875) (lf 129204361715875)) (lf 111063963566275) (lf 51683221192730)) (node (node (lf 118208171532435) (lf 3227913) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187603) (lf 17047289928) (lf 3557187603) (lf 3557187603)) (lf 3837319128084159954952) (lf 123709890961569)) (node (node (lf 14832345237) (lf 3211591) (lf 14832345237) (lf 14832345237)) (lf 12953526453) (lf 7449862223) (lf 7584161865))) (node (node (node (lf 581639) (lf 140203907735787) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 15033171975) (lf 1368103) (lf 1368103)) (lf 140200551866551) (lf 122060287959238)) (node (node (lf 10403094675) (lf 8389492796) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 123157382692916) (lf 11611234469) (lf 11611234469)) (lf 117111747289283) (lf 53332555767837)) (node (node (lf 3246879172297385738248) (lf 3227925) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 270246767524986916) (lf 125359358771296) (lf 270246767524986916) (lf 270246767524986916)) (lf 8560226109437932765320) (lf 7181459491)) (node (node (lf 14966595743) (lf 3244399) (lf 14966595743) (lf 14966595743)) (lf 270248416591036442) (lf 62127843434569) (lf 59930565173291))) (node (node (node (lf 630813) (lf 9372026984762366017710) (lf 630813) (lf 630813)) (node (lf 127005875298467) (lf 12080021521) (lf 127005875298467) (lf 127005875298467)) (lf 292768064398032928) (lf 53332287332425)) (node (node (lf 99516071190675) (lf 17114718399) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 131953610063926) (lf 7449468971) (lf 7449468971)) (lf 56630151028807) (lf 6510338135)) (node (node (lf 7969822190145161560200) (lf 3195173) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638307581975) (lf 138554169589866) (lf 34638307581975) (lf 34638307581975)) (lf 128656686538946) (lf 129757943210180)) (node (node (lf 53330676293657) (lf 10201636888) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311917) (lf 132505178579145) (lf 62129722712109))) (node (node (node (lf 385055) (lf 508966138500743216) (lf 385055) (lf 385055)) (node (lf 828759099600830600) (lf 15301640209) (lf 828759099600830600) (lf 828759099600830600)) (lf 9445602264933595545776) (lf 123709622493385)) (node (node (lf 30238650343447) (lf 1157564758318907584) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446959) (lf 117660629778496) (lf 62126769446959) (lf 62126769446959)) (lf 127008023044291) (lf 1144036915261587614)) (node (node (lf 6241361947) (lf 3309873) (lf 6241361947) (lf 6241361947)) (lf 31339772813337) (lf 14832771277) (lf 130857454854342)) (node (node (lf 8265006124671624741008) (lf 15033475168) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472885) (lf 1744981) (lf 132507057873101))))))
set_option maxRecDepth 524288 in
private def p2437828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x279460c8a14983f17b43084c1d879a230260cc8ab142230740158bcd139b30844f04955897e187a4a7c81900ed0016002841513f204dc0d680f900b200ac0148001139a30644f6895513ca043c60a894513c224244a7816d076e0d0a4aac1ad01f2255260cc13701f2307a4aac35b005600a460c89ed073e255450a8415180a0eb460e4c05873e0734600848107fe30124aac9ed082a07340b089d7139e01644ea8001139a27f40f28955120a24bc4a6816d0842285404286ef11de162c0e584850612026260fc415005600a4228834713c2307c4f28c21872a0dca60fc4171815307645989e8983700b40148be098271bc43204c09805600a44b6c319068500164fc8005027204dc0d680f900b200044e68c0913ca043c4a28909129e05b44b68c13140930561c98372982700ac014825917fa278418d834297bb19cc5ee496d93f225b44b9c9ed0732285421a837292db07340ef89fd12da1e4c3cb8a0d182627c24b6c1df13fa25b445185ef13ea1dcc3398972981300b40148361114a229c18c832113c227a45e78a0517ee27b41cf83ed182a273c012834f06a208e411580e71402008c60484ff0f3a2fe65ef89f0979f2fdc4f6839f07da2f3c3c78c0897ef077c4fe896d805a00a430889f50ce62fe2488c315090d092e4eb89cf04961bdc37c80988497275c4e786470a021df404c843911c9001607c800502062794125823f17fa0de44f0831b13d210fc50a424b826e001408189e5047e03e412543eb805600a41a3424b981e2ff44f04005847e04dc0d680f900b2000c00089cd13f200145fb89e5021e25144a48bfd121224444f0894f12da05b4125831b07d52fde00289f9026e0d745fb4c158c2227d25fbc3eb140a1e2c11f87850f0213e44f8879f17ee28321f5c78b047e00ac01487930f1e1e5c5068a0113e230544f6831507d530661a189e0982f100403b4c15839a077c4fe8c138cf2178c609872b0dde2852609c8eb1429001611f8137035a03e402c8001139a00144f2810f128a24244a7816d17fa2784608c31b181f00ac014834297fb0e541ba4005827204dc0d680f906ba0d7c002497389ae190a002c9f9025e00140ef89fd17fa25cc4f84c0d8986187a4b9c02d004e25ca605c9e911662852603c80d0ec12ff64fc81df13fa19e45fcca1517bb1bbc3204bdb89922f66365861e92e72854377851b09ae191a1f5c34313c20cf61cf8239050100164f689f9047e01640158029000200144f4816d129e2424498833d12e628144d08a01068627841d9c39f07da260a19ec23f13aa273419e83b3010a0914502400593da27e411f802b005200141f58973140a0ee41a183c513c20e7c4d08bcf930628024d0c72f1811260e11c834e92e700b40138bd913e2146c26b878487d708fc02d805913aa00b40158029004e273419e83b3140a0914042892f120a25544c181e507720d0c1f586ad117a25cc4f8851b0a3e1dac2e48c09141a1ebc50049738f661ec450687eb14010ece0168029004e1e945ec87a9140227c45068c091146184428d851f13ea135c2e48bdb0c850cf65ee8bcf140900164f689f9047e275c4e7805b00b2275401280050006273416d83b3067a27841cf8bfd17f20214497893112662414484890d12aa25cc4b589a103ca0a5c12487371812280411c8c0705020a1418a8051141a142441484e90ed93026016802b0ea1301e3d887af13e228342e4882910f930064748c0497f708e4264876497f30b6c02c89d518022fec482895503ca2fe450488ad180b2844601c6ad1181300611f8bdd14092ffe26f876c979f00b40158bcf13e21ec4500872f0ea12fee02d800312e22fea5eecbd917b92ff616d805b13aa000c4e6830312f22414497896712e202141248bfb852e2fe641987370eda135c26f89f117be2f144fa4bf7908a28525fac9c712d52fce3d38bf1908a1e1a5f7c4f917bd2f66016802b005213e45ef89f50c22228c3a88bd897db10d450a4beb89ce18bc2cf876c97d3135c3174be7938e26825f2c73711512f8e2fa86e909ce18ba5f0c5ef0c212f7e33a864297bb2f3c4f84bdb8ce627f25ecca010f461e125ebc845113d2f5647786790dde1caa5e7c02d004e2f3a5e9ca1517a322ac508433d805600a419e4bcf8a36163c28f4bcd86360f4c19f4bcb895e1d425e4c72f0e9d2f1e1fd8076978b17bc4544bc385a60a525e0c7650ec216144088076977f1d943b0858509992ede2d98bb6977b216c2d9809897771cc43ec87c497731cc43f087c2976f0bec04c47cb8e621f2a5dac7d90e992ece0848107170d2ec655280d3157d2ebe4148874975b03143074bab84321d9a5d4c10306c52e9e324863f16d52e96066860e972b003c1108b94974719f43214ba192622e7e0318b9d921224925cdc8290edd2e66481800e972f003c5cac06312062e4e4e4892297231e643a74b8f89c21db2405c80b101201da5c6c7eb17170f7445f4b8989f218fa5c3c243048a2e160078085120e272c4984b83926202125c0c32111512dfe1ce815c96fb046c3214b7b84b21e125bcc2390ec92dde5618793158d2dd6593879316552dce5b98b310cd62c425b9c6550cb22c4a5b8cad10cb22b525b7cb6f159e0e2c5594b6f87020e1455b4b6d96da2d2c3c98b4e96db1e3c3cc8b5696d72da4590865516452da6330864f1661) (q (ReplayFast.packedGroup 6 0x32e50d89d70152029404d876f0eda21d443b823f091615a4285858f04fe0dec4988909120e24944c9800f00c612cc18f80cb0be60d040c5860e92630b5450d809b126225a44bd899f010a091c18184e9083e0424667c31906c51dc6667877099a31f845c54ccf95122a5447388eb152229f4666c7e119971ab445e47718ed22a2405580a9011602243c787710fae1f8444e8a9111562192660c0cf06811dc610c8a890e621d0405480a50e9a1dc41bd827f047e1dbc05580a900d2019c665477195121cc410c8741015602a4052806900ce1dc413f823f19961dba3b8ca890e620864250877114e212bc53a84a50e8202ac054806900ce3304665c827113a2a54455882299930f1c22d4cc79436275c04d836106ce081c19280ff17093306324876d0ede135c270850b0a1a137c53c86730cee29f452e8cc114ca0e6453681df0e16050436e8cc581f2191a660ccc3028233040ef8a61073e29b2661ca1b13ae026c07d80ff170d330618c8a1b13ae026c1b18141027e06a40638b868ee302ac05480a50f66227c141853f104e08fc26b8770997f08fc3b74cbd87160c6c1e3833e97af02ac05488e717ad32ee2f786a90c1932e612c8378996f248c0314cb5878a2302659c3d3118132c62f68ca8995f1e746504cad85be0a525ccc905173132ae270862e9953034c3074ca7886a1212652c0d30681328e3ed88bc994312bc3a64ba382362e8a4d4c9c91351103624d857909a5102e20680710815327e1e28486989317846244c9d8732326e12c8286982f100c60b4c998b0215f43af4c97909209743c04c9587320dc2649c1f50da21c9a61dc501187532462c380770da2208a647c583099932362c184d29917212444f4c8980ce01a405588231141321e3b28a02990b0c6418d8acd11662b8a641c6410a52191a640c1bb038a120a63fc84b0bb2227a63ec3a503ee057263dc6850e5531e61ff835098ef13dc3bf4c758cee190a639c6ed0e4531c60de837298df1e9c3c04c6d89f2190a635c23906a5302660489e498d30c5423f4c658702302262fcc2f13e93176127828498b709441ba4c5984b20dd2627c4f50c8930ee423877e98671f5c3af4c2f8c9e3062610c6df0e0d304626b8788980b08fc1b04bf994121f845004bf7809e056a4d0c4c90c4925ce11f8374849725cc502400581f2001408189e51876092a4b9c9a11401092e002810313ca03e4125897288a330444f4424b800a040c4f2845101f2092c50a4bcf880e101462d424b805600a40138143039a077c4fe8bcf1842092c4f04bcf93ae273c222843f088627a45e7809897db1cdc3c98b8e979f1bcc45588b111b2284450483cd118222fc35387db0e52176c506424b868e30441ee89e9115e2842002c0f908a227e4002824b13ca2f3c4f6838d182227a45e8c39918812f3e1c6802b0052009c1a18143114e2fda125c38d1811001600289e5049627b407c8bec93e308e43d787fb0ec1092e1c789f908a203e4617400581f211444f089f1000a28545e889f9049631644fe4939873e21c2125c02700520e1c4fc8c5d13da050c0e6812f189e27d41258bcf082a0e7c24083c51809092e4fc81cd13ae273c0128a05127228345f78051073e0c543d48485050e10dc1254939986624e45fc4bcf839a2f3c6328a0d12220f141f683bb13d124461cf891098b7204c03b4c2f8052009c0a181df18b627f2600c5b90a2d27c64fc8c5f13da27c46178a1093e327b41c389e108a203e44eb89cf0052009c0a181cd142a23bc47689fd141a313c4fa8c3313e219d45ef84f50c82236c37c809918020f141cf8c67861211f2619c02d004e1e7c6194939805a009c26b84f9127227c2627c02d0052313a632c793134228041cf8239179e318c4f483bb078a0d3a631c3ed069d2f3e45288a706422f3c4f44c61873e0c5423e4c5f88a203e462e49398f3e146a48cc085123224e262ec02700520e1c0a181df13fa27e462dca1518b32f7460d89f490db117c436870a98af0f4c1dd4c558b921c2a629c8a70c21314624c8504989f1af430a4c338b92147a228c65d08a104de4078076800b001407c8c330206279432e8136989b13243af4bed97da2782625c8131141312640788a0986b204c61a4c47886a3052622c72f0ed9310e3978772988310a41b94c3f84b21e02619c4511866001407c8136987b13e43bf4137826e30ee1c6838f13c227b45f6cbed182930e612c8bfc88a311444fc4c3785ee0262619c9f91866279261ac81500ed30ce0028451070e04da228c0f908a130c63648c2d898a187a4e6c32106c111462288a14929b27244a644518cd219bc4fa8bdd13f904de01480270285001607c8137000a040c22889ed13ca07345f689cc9817154c24f49cd93ca27b44e68c0b185a28424e6cc2f139a2784607831b115e27a2617c8e9142930b60158c15179a27824e6c3ff07261202438c31509091146002810313ca04dc07c887108a210540158029068e2732615c4cb0c4e307e1a58766983300b40148c1e90e330640ef89fd000a040c4f28139026e275c4e7802b0052285421f8443088a27a404c88ab14220f341a388bf08b227843eb82fd10e22834475884b0bb62272438c7d7005a009c43987eb10e2147c50089f1185308e43d88760984f1e4c612c7370edd308e26580769833001407c81370206) (ReplayFast.packedGroup 6 0x341a696cd351a8629b46998a8d198e1b7435380a7014a03b41d0815f0e1e1a0c6964d39814e0294324865d14ba03b41d0815e9a6b29846a28d4314da34dc3538d39152232cc534842f0152029c3898d349a8b348c04580870df5350e69c8a911a6e1a9c60e8cda9a6734dc46b86a71a4629e469b8d39152202ac0548d331a7f34c444e4d339522209c422883f1a762a145448d330f161db445e84e11a7d34ce6998a909a832a2441f889c9a7f1f8453887ad150134f61908cda9a77211441f8a850e6e2a2269ccd23198e022c04386cb0df534de691808b010e1bfa696cd2d14f934ce05580a91a6534d665a84829a672284698c7d7117934be3f588bc9a47348c54a4d2d9a4e29c2695c8291a531cdc3b64d278b9219ac3824d2586320cfa67fc4d719fd347e0628d1e9a47019403486ef11561b62690c11b18e934363378d0c9a3f12843124d1d894214f2663c06900ca331c54a86ef0dad346e3318d0c9a33034c1a14d178cbe34562e487049a27046c1cd815c9a2319a46544d0f82360572663c08b010e01a40328cc70db534360ef87069a17193c2f686309a1319446584d07820618c2682c4af0c19340e35387289a0317b43064cff904e1db267ec7310fb21d3a67dc79d179533b6250861082c7032c676816299f317b43074cf783aa1c2a0b1ca9515121cc43a0874f0f161e643c7816299eb17b44544cf384be1e22678c25f0f0933be2f786a90c1d33b654487e119c133ae190836299d3172443a4ce78b9221fa672c393090d338e413876e99c324945484cdf895a1d3266ec5f7173133560818904998f22ac37f4cc3865222a2656c5ef0c19266647888d292d717bc30747798ef20de2491c4a10c4d24363f088be921317c42f98b96920b105c1b147498e621f8c258874c86b703141a94163950a2f5c54640cb81962a140b18a890e820d6c2278cad1519113e39887d90f321d321adc7310f161ea43a687d91519058e0658a8504322a2439886491436275c05480a5013612843a4874b19862a340b18a6504b20a0c13f87ab06f60e641ca839d14e229b45308a5d195e12b4252821f044229d41ad8a79089e1dc40318923120a240c00785f9018e18cc286813e8ee30764067813c889f286c4eb809b01f203f40078903120a248c03181d907b6116c20a837886b729743248a1b13ae026c03289db0ce629f42e481df10fe21d4386870b05fe20ac3538627018a03c409e80ad03662e120b1c74b0e92128454287310c92286c4eb877114fa058c1ad844f06f624345388caf094a172453a887f10ea19dc484882d14ba080c12480fb001e25a4483c9cb120d243605580a50f5613e429f490985621d243a587311436026c65784a50b9229d443a8677105620b452e8a95198e03fc042892f120a25e4181841719b5113e07c874b0e92086450d89d70152029404d827f05121dec3d5864714e21b7425685c90e161c1443f8875034e061415882d910562e821adc77114fa1d243a58a8504321cc450d89d7015202941ad844f05121eac5388caf0b9229d443f8677056229741c3836506322662227ca1b13ae0dec1b2831914c226641d1839f056e0ac452e8a6d03be11821adc74b0e922a1410c86491436275c05480a5013608fc101828304fe1eac1bd8a71195e12b42e48a7510fe21d433b82b105b229741248967120a248c4ae80630446033c0ed813c82c71dc453e87490e962a1410c8a1b13ae02a4052809b14f20d6c11f8203050609fc3d58a710d1a12b425285c9074a21fc43a8a6d05620b64415824912ce25a44b589051212243449189071266018c007808503ba041c0b186e7083e06da1adca790e96086405480a7014a335407c810314ba0d6c1bd83810512055453087ab01da1a1a1adca7904321d2c3a48cd50206297407c873106b60d8422783a514da105c54a8cdb916629a266cc1dd17432e84042444f882a29f405480a7014a0a240aa87ab018a29c434385c901da21fc5308341078a113c23e8a6c86b7086450d89d706420c641ad899914d2298415b82b10746318c22c8a6c99ab29e453e864919aa335e36f863099ab02a405388a706ca0da41bd8385070210545368a6108fa0f141ff88bf1521245626b86328ee319243a4874b150a1cc450d89d70ee21eac5388caf095a129453a86810ce6297453c8387020624541b288a7063218cc4cc850b17270ac443f49158206286c4eb809b04062454319850b0a1a21fc43a813f02820ac416c81810492018c5c98966922b286c4eb88a70bf20d8c00782e11226092448a896e8ee3128410c8649015602a40528283051208fc3b84cc381962a143d48cc28ee31dc42578a710d0a19e429f8a5d14f2135c2f68cd3820618ca661c741195b2a545ebc0ab015201a4033884517ae208c44d4999840e0c84192822312ba24144818971001e12343e18cad0f9124c615b82b108c11dc653a837b0c92286c4eb867f0d0219cc5388a5d14f212940818365114e081c19283190c66003c530850d12060e7c09f8141120a29b40ec893b01b5032e54487310ee22a343ec8829019524964558a9481971e3410c86491436275c05480a501361d343b7876d10ea21dc11f8203091615a4285858f056209fc065837b14c2088c1d1839512ba257c4b18a5d14ca241448489151986240c48e8999001e013425980c9027d))) (q (ReplayFast.packedGroup 6 0x263e4e780228123024401140438086008a031c98f00c5003e4c7800e92cb263c4b2494b931e252a490c98f1241250e4c78942810b26dc0424913936e244a4c4c9b7134924a64e08928922f270448b490f9382243a4b8c9c11345259e4e089969217271c4854961938e25824a3c9c7128d24fe4e3893e923f271c48f495f9396257a49ec9cb127924de4e48988926b27244b8492d9392259a042c937010924a649a808480c724b40314927924e018a48bc92900c5003e48b800e9227244c007490f921e003a485c90b001d24561c389149cab1cc45e24ddb8cb2376a6dac7911b692ece01d8bb2970f00f45c34d7b8f2a35ea6bec01b1af9394e0158e529b831cbc6e04bcf901a2f3a3b8c3890ee132260548c8897db20a45f64dd5808e37526dec39b1b79324e47a8c92977b011c5de410d80760432182c0a10609078604f81e083cb027c0f241e3813e078a06cc02901b1036e01480da8607028418142238056088a113c02b044d08960158224821f00ec087410b8076042a124c03d0491091e01e8246849b00f412644e9807e13a2276c03f09d913ae01f84ea896b00b425a44b3805a12ca2e5c0a30b95012e013804a8b9f028c2e745cd81461732026c0270099035e01480d69c070afc7014e4d815239326dbc0ab1b6d31460238c50991f00d46474c8d806a3232283c0470a0d140e02385028a0b011c28244d1806a13422f5c0ab0bd5179605585e48bd302ac2f445e78156179a078c03101e103ce01880f281eb00c407a41f9814e07e20ffc0a703fd0146020805097870aa45e141fb814e07ea5dbc047176d04960218124824f010c093412b808604aa094c043025104b6021812c899b00d426640f7806203da18bc0a9062d07f605381fc84c7011413144d3806a134a267c035099d135601a84d4847b00cc11e4df3814e37ca206c0350819245632e810306ce0d8c11f88a7122a1e1a729c72f0e721cec481c00f044a240c4e4895c9ca319746834e4f914a0c8c111874e9c9b0af418b4e4b900a1d82724c1df0712116a723c04f02b939162e8853c9c8714043c44e418e521c8c0fb868a9c7f07c42434e3d8b6a169c44f4e3b913216a44504c05980a1e0271cc04f0a8538de27c86790a75385e70b8b2a9c6b09a429f4e33809e057a0c7c18f090138c62d2877e9c5f131c3b14e2d8ffe200403b492f925e0212160c2c10545379e2708de69a53138469444b78a3a147c24584b69c571b0c714c3e51181389e17282e306c1389606783e50681388e1f288c11c4306241a0492b80c626dc4954e1f8bea18ba70ec8a30e99386e0cf87249c331f5c3b34e17965238563ed88be9c2722642c0889e9c230c64081837f06c9383e07c83649c1b33141b24e0b8e5e2c92483c907001d38263568ca2973b0c0c0318b9d12f526564e389949c0f0b5c16a83609327272c4c94e0586ca229c3194e03842608f2700c04f02a9164e2c9887e9bff135c3bf4dfd847e0d926fdc2430e761dba6fcc5dd0e4937de25087509beb1ab46974df38372063c0fd4df18d4e328a6f3cde70ed937be1e288be9bdb1fac45f4deb8dda18fa2acc559093d37a64598b2e9bcf228c3194de591ee178c44f4de3898e1d7a40ec085125e246a09bc811026d206e40d8075103926764e4899c9bc309641b84ddf84be0de26eec07300e2207a6edc4e10c69376608186349baf040c32d86329bab10f45db4dd385ea0a8a6e8c6d50da601da6e7c6cf0da201da6e6c6e50e16372e2c7862e9b9301cc03a84089b8f07242244dc58b9220a43ca87db10e9370e3258d009b831e3c3b94dbf86a60d3c0ce80f29b7b10cc08b83729b772bcc1e68b06977f2efc6dcc0350ec936de2c085e49b6b1cbc6504db3864236c620b83609b5f08b43b04c37808a30da6d6c30b109a227a6d5c031006a189232fc65f0bde34126d4c31b06322b326d3c1c50c8d3696397873116a924be4e4892e979f280c5e78ac09b4700c401a86269b43211454649bb939226ea6ccc4d71b31367e042810b126a27044a44d9d8fde0c0443f4d9b86360cfa6ccc0f90c65365e21f83789b2b0c645d44d938fc222f26c8c23f0ee5363e3c6874c9b1b0f144614d8b8cea2e226c4c4151a59361e1aa8a609b0b0c641c083629b0708e413f4d8181a618526bfc4af0a2935f600f84ff024a191a6bdc72f0fd632826bcc3a508f935de20a845e9a2b194c68a4d7584a61e0238ec71d198e02ac053806500d21a9c4928a910db21cac54a88ef1ae722cc5368c1d14d135c61ee88c09adf17d46554d6d8bea1b7c32a862e9ad719943064d698f5a31326a2c4d70c7d1c7603280691a8a1c7453c8673124a1b6a6b3c2391acb1e943b24d6384721d9a6b0c31b06811c760328069152a1c7445586da9abf1eb44504d5d95121f640658d5b8e621d3a69fc7a50ebd24ce49980848e3b2a546a2871d0d4e19fc3658a9114e202ac0548d571aa234fa6acc4e10c65355e5468d559946354e4588a889aa3209c4228d3b150a353e3cb8b8e9a9b1e843af4d4b81f205526a4c73f1151351e21a88e49a8b019403489250db1350e2fa8d398dbe341a69bc5f50c61335e2fa8cd69a6b17243864d3384720d52696c0f906c5348e10c874e998f34dc05480a71a8629b469a8cc714ca10d41c988d70909331e6638d2314f2350c5368d351a7234b452e86dd0bea) (q (ReplayFast.packedGroup 6 0x1fac43a4ee783ee3b9a7e8c64f1ec93b9e1cd8ee69f9f1a9c6594fcd85fe11627e5c1f70e4d3f261c48ca49f8f149424c84ce9f8b0f146cd4fc38e4e1cb42d385e69f831bc43768ecc9f7f128406286109f7b028c050887c9f77029c055871d0e51253e40b894e9f7312bc2274fb7832e1cb27d6c803006600d43b34cc7998e3eb27dac031006a27dc3658628998f029c0558cc70e593ece0fb867b1a253ec62f7831b019a3ebe0b580ba9f5b029c055872a9f5719fc7d4c6cb0c453e9e01f803b0c652f6e33f8bda9f4b1a9434e816b02ca1ac45cb4fa3818a188a7d0c4ab1f3f1ac43064f9d8cf63b727cdc0d30c212e2633c8b889f333e4c7cb8cb70d821fc445e4f978d863e561eb88c09f270f547c8c7f3117d3e3e15c88be9f1b0f5445f4f8b83be117a7c4c49b0af2133a7c3c7a318993e1648f89269f07077c06c4f818b8e15c443a4f7f8e7a22a27bec73d12153dee26c8f689ef32eac1a14f7789923dca7bac0c50c4d3dce33a861e9ee302bc0864f6f8e5e2d6a7b6c6770c453dae33a862297d317b45f44f698bee18ba24ac4950aa13a060518e809ecf056c0ae819703f93d962f6862e8927124c2754f638b4a17a27b0c7fb0ebd3d7e49f80d89ebb24d414b4c078f42301a7acc6af1eb13d6e32985c91a2a061438545c58b8a1f7443a4f5982ca1a7a7abc5510d4924a60f0892912b53d56385856b0e0d3d4e1308788832322b459b40bf832202fc0784f518f3e21fa276c51d09da147a755c03f00723aac5194e21863638827a7c7a3187938861e88e2099830c6c1e88cc09e9b028c04f870c9e970f5445f82af07713d2607c86409e8f0f347a2c1df08b53d0e255851e9e83298400b801b0032271a79fce7b19653cf632a8b3c9e77066c0af4f39836206a40a04f37836a1b945c14c6598ca2792757ceaf01b1170e36085c29e6b02bc2fc86309e6700a40138005027d3cc626487629e5f046c0ad4f2d8992187a795c5f9016e18c2794c59d0c5d3c9e35e8cb29e3f24bc78f8b829e4b1cc45624f23895e146a790c7a718793c7e65b84a7120d3c7639a8733120d3c6e2f885f3120d3c6610a82a09e2f0f1c7244f158bda2cf2789cb0d082e2b8a788c11b18db19f46364f0f84be14047664f0d895e1842785c49111512e962f98ba4894f17c4253860c9e13183425087669e0f12bc3aa4f05878e075c22d4f0386360f44780c0d506813bfe0df84829d9b006c00b80448e133b343844efd900e1d9a77dc7a10ec13be63f685c710e93bde39d8b849deb13e43d38ef3907a1dfa778c6bf0d762e7a777c3431ddb228c303875099531aa42f78ca89dd717c42f98b989dd3172433687049dcf046c0ac4ca98cc632a2772c5fd121513b624584ec9dc72a0c5238ba09dc3077c0a04d1f8ea2347c1a14edf8cee3b7608d86409db71cf476cc5fb11513b5e2dc889c9dab24bc4c84ed38cee187a768c21919793b3e35585c38b861c12766c1cd09053b2e64c85e49d93046c1b9499d933a2642763c5fd0bf605a45c24ec58b721c12761c5b30a053b063d08dfe9d7f16942f24ebd86363aee2fa88a89d7322b45a18eb78e6222a275ac0d9121e2502759c0f906e53ac60b58b969d5f24fc4934ead915a2d82755c5c90a393aa6051809f0e153a9e36f8b329d4b12d4007899a9d43124c2c7860f0c1a033428585691d413a8e18d88a89d4312d44c8899d17321cec2754e9f83c2245c4ad4e9d8d763a6e258860c9d3322ac5644e9791562d1a74ac8ab16a13a4e39788a89d2322ac59d4e8f8dbe2af2746cb491d171b7c59e4e898c4a12643214e878dee1be400d4e858b4e16c42a14e83882e0f3422c4e818b8e17045d04e7f81de0ff41a84e7d95ba1f8456c4e7b8d5a2d2273cc1bf03f539de17a82f9042d39d612e87889ce71e9c3bf4e718b6216b424f4e6f80de01ac36c8da29cdb011c02186429b8b2ab45548dc5153d04ae0e3812a9cd716c42834e698d5a2d0a730ce611ccf2d843f08b529ccb2d845b28b5b1cc720a43e14e6196c239745a9416382c62a0272fc9cb134a3976398874c9c9f393c5ae87e1169d36e60198db89cb700cc01883529cb33964335867115493966589866f153d395e262853c9c9f1f6c3f58b4c9c9b1ab459f4a5194a22cc432e8aa494b328f452c88bc9c0718940cf861e9abb04841b94a59917e0f4c52ac6ad157d294632a866f1545293650e8655145929263568a1c948b2afc32a8abc9483011c0228788947b22f43568aec94730c647274a318f323572011ca0f004528b64fd8a30945327dc5164a2593de28a2510c9e71449284e5098a20943b27fc50e49cf942e273a4e5ca0b139527264f989c8938f278c4e349c193be27024dbca07136d269650189a4934727ac4d1409993b602624cbc9d9132d01060178040806f274401b498f804a263a51ac0331c05274e1748e4c80a300bc028404b813a012a026c09d0099012e01c804a809b00e4026409993a6026200dc01b0131006600c8098802f005c04c402394a2008a518ca3d004528b651c8022945328c40114a259452008a510ca55004528765208022939f296401149cb949a008a4e4ca350045271e51280229383288401149b79492008a4d2ca450045268e5168022932f2874011408f811e008a046c08d0045011e0238022808b011401140418082008a01bc0370045) (ReplayFast.packedGroup 6 0x381c22f81e312ae256448f8f42a1370c641be841f02120d8a84ccfb513ee193c82589df212e1a144f985ed13b2274484c8b8309ba1ba4317509980de27bc4f3837d06323ed44fb864f2096277c84b8685142e321c78089f30bda27644e880251e86246c48f892f09ba18bc3198591020e145425584a3124e241c1ec821b067d3c061ed8f009e87005400980111e860f742394c8793e600d4019878b0f3a321a7a1c64f06820cfc06689d913a2009484c89070436012c7a1509989461364025851aa12b42545094f43973e41847a15097a096277c018802f2132426c84b8156a13701bc4f789e7002a004c00881cd211a33261be84171991426603789ef13ce0df482589df006200bc00a80130022284c1ee909702ae0734844845aa12f279c18c806f13de0df400a8013002203e48448362a127138465585150dba16e43914fb5a096277c03789ef002a004c00885ff0d023ed4509862920e71a9c6b8504b93ce424c0088015002601bc4f7837d0632412c509908320e5412e03789ef13ce0df400a80130022424c353904b212b0f1c846504b863200540098011194a412a849ca17002a004c008806f13de42464558d711425423e8198a12a11b22bc4d1508b8dbe3942844c417210f268c842c8b3142d420e1ee8ca49cbf280c00a80130022282c3f08e5ea1031a9c460507f816205b283ec3e31f2141de07f8362a0db0e940a65069806a00bc2f186790a8940c601a80330f5e1d8a7fac015002600444578a1298d323cc6344fb5802200540098a290d023ed246bc6c51179118e83489f6829b00c40178ff480df285c03788e100de235c4f380150026004403788ab0dba00c401988b313d6118c4f18353074227040a686ef13f61c3e2fa8e50829b00440098015029a284a231c8b313d6005400980111156284c83b88b300da01ac455832b0822004400980151426279c4588a0b00de1b7437986ef0dea02644fd846313ee1acc81889df03ee120c186908288c700d401886270e1e36aa094c031005e119c231815480df04a44f380150026004403784739156284a037c0130022005423989c7070201bc3538da30d6627da037d07f13fe22e483e88e5086e10e404c842f13d610540098011002a11cc4e3806b00de22c4505908113be07dc83680150026004439485db2107328c0115081863242040bc89f6a10336ac3398ba913f541fe83e88e5085e27ac0098011002a11cc83a89c6a0fb004c008801508e6271c47788e9142641dc83dc8b3134541e60848630a0ef27fc83ac015002600447938cb320e728a4837c6a71b4511ce018803306a60d54239846311c9419e190836487cf245c4c383e688e700c4019835308e60d52737c78b006a00cc3cc8c86994313844f94129802a004c00888ab1166284c4f58129029b27fc7378a49029a27da0bcc0d3200d053601880331e4e278c65a8354825301ac00888b302f2237446a88ab20ce10e404a806f03de072c6508129029a41b636d86811b55053639487270d0a05342f3888d090932860088015002622c450588ab1426237446a806b006a01bc019906d13ee1b6c39487270cf227cc2f38845110626dc3b387370f2e280c3f08ca0a0db19cc6d5506793ce419c83750698cd22702833c0150022004c42d89b710ae282c04b88ab11ba41b483485ef0a0e28a48338daaa0e300c401983ff06a941be04c885514160054009801110b226dc4f385b30b6a41a4836c8b313d641ae1908be4a0d300540098011115617d42f78a2d145218fc833c6731cdd3c1620d8f04a0cb381c43e4d158dbe3452831c45f03061162830c5690ad6340282fd05d08b606140c08cf8a0bb062c0c38cf8a0b719f4320505981aa183a82bc5ef1a21415617f8e2710ed414e17e85b910fd41461e988bea09f09542188376a05300d40199028a09b08841ec833ea097368c5144139839a03e4018802f0c9204e40ab89de8e871d0c45e460b8c160d0a3a1c8a90e861832824c3430e961852823c1db0e19411645e8a12a08707dc2425041805e00cc81d503f839a055281ec1cd08b540ee18a8288a073257411150378e661cd45cc503580da00bc019828505120bac18b50339156285a797c031005e3cba818c5ed0ca2341a817c15f02b606ec0fe4f638a823d8c2a2502d8fd6008a815c4b109522e5a814c7d70fd61d9c50150278ce6188a6adc2211ab5201e403880500ed409603980711045408e1e28354a04313846eb501f89ca139c5c2501d880a101c03b501b8ff6225a80cc4990a0d405e32b86e51bb10a5616d820b0529405611c8760a027229419f5011837e07e22b2c5650965403e11c8807100a0d3c1a9819d00ed287653e8019002e28725cac21f172940361f1900b8fee22fa804c735063a22a2802c03f173e4012803c3d3068107060e08124a00b166c0da8b82a0070d8c1708364a00317dc26c86329fff031c18f83409847188c31281a118452f1e73f8bc69ffb1ec47fdc04f0a812e6e39b8b9a9ff313147b94ff78032006c0214ff583ee057a7f9c83d0f0118a601880350c5131ce2ed8c729fe316cc6284fef8942187a7f6c4cb1a993fae051809d0a3e29ba7f4c5e10e593f9e2f7869e9fcb02f40784fe38b6a21927f0c31311393f7e0fb84809fbb081415582969fb7034c09e4fd9841208927ebc0d3027d3f563f5887e9fa7)))) (q (q (ReplayFast.packedGroup 6 0x219c81190539aca01ba822c5ed0c65408e1bd8fdb80de01b401780331ddb09646f08c8704fd368e1bd80310066368c737c9ef1c330e2c6dcc35313c5368e09c8a030bfe0dec0188015002600440198ca113820e344f19071069a284c1e28dec994301bc0178fb3029a1a146504c8785da0c5a620c39b023631025e7c1f90e5523360ef8fda88c70c7c454413988c604e2439c6a71179118e00a8011002600d40198da30d4e1d9c3eb88cd208904e60378013002a004409c8a25073221cc4db84631b721ec44fb8c8719422f3c08d8d4b9aca0dca5e7c0150022004c43989b7027228942318bcf138e408c0118e6f1b721ec44fb89f3006a00cc4e080d31c3132864fb89f3006200bc4fd868b0d0e17b427081f71a9618ca643c0130022005443989b7027228942319023004639bc0378399006200bc77689df1e5e056c4fd80f9190e17b46508632a06307bc3924eed80de004c00a8011027228941cc8463179e271c43989b72046008c7378c8713e636e4069803500661d9c3eb8fad1dd9408e03783990f5e410270cd0231c323bb60378399005e00cc776827f047e1dbc43a87751146142c3085023802a004c0088fad9052272c4588a169ddb01bc1378c951acb10d450b4c87806a00bc01987b10ec60a242a287d720a5118e0378399002a004c0088649190e3cbc6d58462990f192400a8013002227ec526865d20da277a09cc013002200545e789c7071604e25e7c06f006200cc505c39506a504e600a8011002600c40198139078a0d544e383c7002a0044009908693cf25a41234139806a00cc70c81388ac70b842b149db841a080c19f456385aa116209cc0150022004c43989b700de0d644ec802f004a00cc09c80231cde22fc5098fad141620a439b887510ee1f0c3e2876f05fa0bfc180820b047e091c13f8bf50ac60e741ca8975124e27044e38cc1052921ce01a80331ac904e600a8013002240c4406813880df276c0188015002600440198c8713c621cc507806f14060d541e290310fae2f3c09cc8bf142501be00a8013002221cc507908913ce42a464389e300de27bc01780332046116422d82fd1dda272409c89fb0f6642b4144823f074642aa09cc13900de27bc00a8013002219f433c89c103be27fa85ac3250be622a2856c02f00661ecc1414eeda15201bc4f7908920461164439879d215a42d416a90b71dda12b43aa874d04061cbc124830521772fd44be50b7a04642b485a823f0f3a42a403789ef2112116417e8873141e00bc01982b11792281c3d482829ddb42a403789ef2112408c22c90ad216a0b5422d887313b200947768185173e25ec18250b593ce005400980112152422464389e3139a268c45f90b6a15b1e7403789ef215242244f3902308b6116464389d913a2009415a90ad030a15cc4938961216a0d8445283250646242c25290b984461d4285ac9d9215a15cc01290a900de27bc844902308b20ad422d8185216942be2c785cea15b42a403789ef2112279c00a8013002204e4324902308b20ad43ce845b190e278c01880331dda12b42b687f50a3e284c856835313d60e8c19089c1026a0d8a776c0150026004481190b900de27bc854908908b6116477690af145142e64f38015002600448549089190e278c4e689a3118242de8568a12a15f276401290af216b2e7c4bd887305aa0c12857c13900de27bc0ee81d913fe1a044ef4eed8f3a01bc4f790a92112279c09c86492046116c4ec89d1004a12bc30a860d0302229c2f985f11dda249c1b082031215408e64389e3006200cc81150298e1a16442e64873802a004c00888731426321c4f1803100660d548148dee90e742bc4ff80150026004403789ef2112279c09c86492152321c4f18035006200cc8568e6f06a60d544f583c506420d8c22c845b074627040818131026a28b4339867913ee27cc85a8a071ace280c25790b110e6147a85ac13921520054009801100de27bc85789ff13ce321c4f190ad13d60c848448363006200cc1a98355078a11641d189c1020628b433989f708b604c433c89f301f6076418089cd048617bc09c864913b22744012860f0c2215bc859c4a3172d42c62578caf11461842857c06f13de42244f390a9190e278c018802f006642bc1e2845908b60bf40e681df13be0e8c0aa827f01f208fc1b350af990e278c018803306a904e650b8011002600544f38139064241ea856c03100660fe41aa50ab9382040c1b35089802a004c0089088827300540098011027242264f3806f211227ba09cc139215301bc4f7838513cd429e35988c08273279c1b180f9190e278c03789ef006200bc00a8013002200cc1aa83c508b6073409c8157138204c46d589f7211e42962f786b30c1d428e2e4887ca1430f6419f909f8562116284ec6df0e15426602e83db068211840c48d350609425e1ed81dd08b541d633b8624a0971ea43c04c87990e285a482c31906fa24127c2cf85009540f64b08224a0671af46b84c87990e27fc00a8013002222ac4598a1320ea27aa643ca17190e01bc4f789e7002a004c008841720f5321e4f3831900de27bc1be8011002600548198a132096277c6438a2d1a5a0f7433d8031005e40f40ab4fb58d4e1c9a7a1c6b31ae1321e7da89f713ce1c0482589df063201bc4f7837d212e1a144f98a17190e3c0484d9099083a) (q (ReplayFast.packedGroup 6 0x55a6c8c5790ab5360e16283169acb0bf41414d4b871e3d12638c7eb17912e560cf86d70c3a186429e4a17857e0a82507c30f04fd281e330860e93ef0ffc23589f69407065c24149ff915622bc22549fb833607ea4fbc19706a127ce1c08d2493df0e7c6c149eb896212a45ca49e380220114023878b0f1e26dc41e878293bf178c3d3853e93b318cc2cd8630938f209c3c449739156273a253c399085237821a6c21f063a0d0a037c435004b0e641bb4015820604f2009c31b1d6d004600a8013002200941a6866913be01bc324864f145a0e74797434d802200540098a29004a19246d5413991061ca2094c83d005f1ea461f402580220054009806f005e0e544e384a713de0e744e0897313ee04e4501812901a6278c0128ca5078e268c8418ff4804b034c09c8a0313b200944538611096212bc254834d123632dc02681d90285278e1ec8221068d274627085f50dbe18ba4b9c011002a004c017806f094e27bc1ca89c720de424450b41b782d2106c0db48cd82ca0764068818c8c531ae446044a7805e0e64037445d82460de20a6c5f51152033e18d907a80630f940678346805f04e450180150022004c018806f142e10d46f089b7005e1174011878d0e5e0dc411f814d0edd11763d99040829b00540098011094d00ce0f78484805f04e450189f3006627dc257802f0f1600540098011142e22ac4588e5f142501b62f7806b8d661832019c02f006201bc0198d651b5619cc0a68e5b00de01ac1b9812303f6285c037837100da01ac45988cc829b11740374033806201bc01980f91a9500ce0188033029a27fc66b89fa829b1a040a64033802200bc018806f006618a4093836f0376421472d803100da01ac50b88cd91561044137847c8c5300c46a5806e806701bc008837106ea10cc093402f93e600c409c8a0300de00bc00a8013002200cc3ce828504b2410411f89b700461cbc73744a79052364222ec6771e5d104e25287330ea10d364e88025063e0c745cc40998a2621fa018c4a7006240d201ac5b90a7d00c601889eb13de004c00880151cb6271c1e3831b18e227dc094806f08ba272401a809906e60dc41a080d304aa283c4ef409993d627bc0098011002a396c4e383c7094e04a40178033082a0a2417e8458806b129c00a8013002231c44fb8035005e176429f84d709ea13dc4fd89b70bda25ca018c4a7006a00c40178015002600440198413069a271c3148a2d08ba272483489ff119a02642ec84f50a7d233663889f713de04a403788cd06e50266037843d0876026222ec4a7002a004c0088c7113ee27bc0948139140601bc01780330f3a12bc1428259051226dc17e872f195e2f2c10f82211f5a034c19d89df08ba278a314c0130022005401984a718e227dc037802f0bda18a44f9828504b226dc27089728c5331c44fb85ed094e01bc31484d70c6625cc07c8a0706e60dd413084f7087a0262314c62b006a00c4017853f0a82178c344862913fe055407c8cd692e704e4501806f0c66370407c8972882722bc2094db989ae3702650c5db112d233603780150026004407c811b119a2702209c031006601b403583530825129e0188033094e36e2507c1170131129e0948015002600443c58139140631c44fb89ef13a200946508a0f0f661ea44f989b7095e1cbc3a68bcb0572087c7d680cd01a603547ed856d0ae6129c28f8b992047246c0254fdb93b227440128b9f196e24745cc804b09b6146a7d6c9d913a200943088615114e3bac2b98f01196d32864338129002a004c008878b18e227dc09c806f1fb626dc3da8ca106e204e4501872f002a004c008823f1cdf3eb43b74d919162272a650c86713de01bc0368031005e00cc20a8c8704fe0dbc50b843f13d60c6c1e38ca508b6277c0e68e0098e30054008801313de31c450980130022005472d89c720de35c2638cc71006a00c4365862698e3004400a80131cb6423c0098011002a271c4f78a491ae118a6037806b029631c40fe4129802a004c008837b1cb6271c094838b13dd04a600a8013002218a409489b68c530dec03790531bc104a600a8013002204a4514837b1cb6271c1c689df0272280c01780330f1e1cbc31486830cee39bc4f989fb062a13846c8827e8c53004400a8013025228a41bd8e5b138e0e344ef8ca113fe01bc018802f02be3cbc31481cd13f61a9c6104e6f8272280c397878f0ed200bc01986830cee27cc3da89fb09c236441424ca18d0241b24f1c06f06e603e408d89fb0bda3562094c37b006200cc7378ca113fe278c4ef812906f6004c0088015006600c41a689c70272280c03789d913a200948298de120e226dc45288a7063e0c74196832f0f1e2f243a8860f0ae612a435e86bf1216284c4938c690fde008a70cc4351bc104a64f189df06f6005400980112046271c70c8a1307e627ac18d907100de00bc019846502520dbc13f50718272280c0378015002600446f08373136e046c3978cf513f5408e1e28015002600448388da31425278e1bd8031002a004c0088033071e0e3451289e320e20d345098e19878a368e35e88c0994317fc1bd8031002a004c00880331b46283c81189b71c32289465089c1071a36e270cc37b006200cc70c445d80de00c4017841506de40fc22e502386f601bc01780330f5209641424da386f601bc6d18a071bc2) (ReplayFast.packedGroup 6 0x167c2cd859108c224c428a83051f022e7a289c79d0ca229f404d89d70e163d54289892704421d42893ca950ca229f478b8cdaa24b194453e8415087e3c5c5345121952a34743288a7d0e3a29c4336823f17fa0e5407c8371082a10d453681df027a116c06283c506a134761bd838f1c3229b238ec23f0e3a2994530c65114fa2a543378d1d224203e41bc8415087e10d45348a6d1e2e2ff45304d1d952a31bc54680ab014a3472890c65114fa13e466b8a788e3b1c7411f810322491c7654a8387047e31bc546865114fa02ac052871d114e19bc8908d1d8f12213c5448a311a3a113a890c4d709f218cc53c511d8942151238ec23f0ed2400c38e8a75223a4484892ca79224713e43d58784a243080c3288a7d0cc6286c04d85ed1a162764373893317ea092238eca9518de2a34458871d151228c488fcfef089d447654a8c6f151a354c67ec79919f931be4228c6ea23703e40818bef14f1402e1ea900a9a471e6469151198742414a88bc72f0e99445600f80f0a22715cc2b6870c85670acc1825103a20629a2888c72f0edd440e45791031521443e3f08731121a44363a783c504320d3a881c65114fa22d46668a88a1fb1fbc65b4fbb85120a1c108823c9757080c3a748e38fae2eaa328c9251522238c7dd8a69079a2a5432888bea1bb061422d4651924a2a4432888eb151a3f063ed8d529f7722cc54a4f7587ba0c641a04cc79eea0d02471d10d0ca3194453a8cc70ce629e433f8a710d02297405580a70e3a1ca436e86490bea341c6558a65150a09643288a75198e19cc05580a70e3a1ca404580870dfe1a0452e864914f217d436e8d0714ca18bc26b867f14e232ac542863101f21e2447183789b0f06c43184d7387c2355e36388c09aab1b14255860c8ca32a544928a910d6619426a8c38506cd34ee17f8fc09823304431946518ca223ac54689251aaa2a42658c6ef0e4919464928a911ae6355c6b990dd0ca2331c3428a710c9232c469d8a850f422a042578d009a7732c46b98651198e1a1453890dd0c9224945488d3b1aa135ce49286b31521354605480ab113a1f5c2f68db515021fec3ac8a8917ca183c46180c506660f146c34d3b8ca2331c3428a7121ba1384658878b104e34ec3b64cb1a1ba1944663868514e202ac0548d51113d194688186510dba3eea328d0fd0bda29743288d070c62299407c8a9514ba43f4328892515221acc6588a61188e35ca886d10d14d9440e4928a910d66440a7c8c3df1f2144364778a94a2171fcc45f82b310ed44261cc8de09e53167c7945103a2062a344758a94a20743f42f68a5d0ca22494548860d196222f42508a610fae1fac6b18a80a1fb297487e91031501441e3f590e0a20729e488186690e3a29e44928a910156029c392867914e24416257806ca2071bbc54a50fd94ba43f44928a910bde1acc334860f01a6298430684a11ac544061e290a6a1fb1f5c87e50ff879a22fa87ec92521c22a4287dc5910b3e21d25bdc7a516f543e61a980bd1b7d314e1c68ca501a6314a87bc38f08b543d615a8458a1e70de41398372a1e33dcc28350ef83a6116a876c93f01ad43ae06290a4a1d31f843a750e38bea438a873c9b10b9943963598ca2a1c7196465550e18d6622f26a0c0ab01521f5c3f08d40a1bf03140a150dd94f21bbc7dd50db8d66344286cc485085e104286bc4d721ab193c8224c33894230cc45e50d382be057405e812ca1a303b431150cf8ea222941a150198a8640642a250cd87260d42865c3cd1599432618a8898a18f1f643e14c8f833e323c862c01f01e542f61a9834f033a42f2861c34f21830fd41fb8076a17f0d4c1a787610eca06742c290bd859a01da85bc919138942c645e88c10fe20f5c65b50ad85f6112c04a88629dcb161c0d080768f0f17ec77247138bc61e9c53284f90cf238dc8588713215a42dc269840d0b0a1e1c85e90710de21c940dd8644a17b211c37685b68f0f21243c382eb113542de5f78d8b038e1bb483888491e411c4e8588a650f4e13e433c85e31c6e42b42c18c8d0d9a2fbc6c58077038e1c4c3769071060e322a858ca650f4e13e433c85e3215a150c7a78c3b0f0a212483886f10c8a047c1298040a15b00843bf863f0f0a21247a250ab864e22a2854c8d30c4e1d741aa50918bc619fc391508f8ce618fa844c7a9210f095c3c050858fea337a83dc5c30e0a1c1c2de8183174141c65328019002e006c510506f91e641b618a88a09b632c2c57b8db115c141a633290b0a0a703b41a850418bc623dc3965035805a00ac3aa501d80c626e43fc500f8e8a404a4e0ca5d0032006c00b89c09fef0c641be83609feb077435f87069fb720a456245378a6e323a7e0c30117413da6250866f0c56077c09785ff0e02189c30f80c50d1a050c28486df1a1a2f1c2b784b3133624840264bc789163da2008c011178d3eb6008901c9e8b00447e04f2f80223fda4a7c011129d201e00888069e1f00448074c238022308a766c0111e1d39be0088ecc811f0044047408d80220232021c011008502460088090808b00440224e6d802239b2023c011008d29060088a409ba300446e84137802204da6e7c0111b9d38b60088e2c9b7f00446df4c918022324261ac0111869305e0088c16978300445e04077802201da405c0111015397e48e804c9cb716142674dab8d06))) (q (q (ReplayFast.packedGroup 6 0x45ce164823ca2e30e74764516f85960d528b6c0651ba220828b5c065047242fa8b4c8a506c9459e1c2820aa2cb1c9c395857f0bcd430603290c08023019482983530022458e16491618342103a8afc0e907420d428aec6bd1b25456e20b820aa2b318fc323867d024904e644081389cdf01941ba87851cde1e028abc64122ab02f40925153803e007426980750479454603286c90d9a01da8a7c653195545360328019002e006c4d1514b927a25128a4c06509923cb43af87651c06161c1658076a28f16ac24e855aa28b04841bc5143845a39da8a0c01f024d44fe39388910e4944f60a2913b832e07e289cc7db158944de3d087809aff19943ce8d7ea26b13d431f4da18f663682899c387156544c647b90c8a25f0f34853512d925a2572895c321178941fe12182229ebb07dc395420b879a0c8460e90ff1f2627341dd83b90ae605fc3ed8cb70ac6082c7ae41af8d461a740d7907ea2531ecc4505127887210dc7a051258626121a890c23f222144763988caea237047c046510382220232878c2fb06e143660e381c906e5431e032871903ea38b444e4c9584aa325285bc253050942661308780a11316c4548425d84ba085a841c4e10f223112827cab506422aca80fc64b0dbe1c1280bcaf50fd62bba803c383082e3d1a797c065002e3cba6c7c72f1b1d3f6e5638fdb15853fb63568fc58d662c8a7e0c11501ea057a7dfc5a30aee17a27d2c1190c812fde12a837083ff07f40ff819717ed3da621c844116160f1c57b4f1980ca006400d801714253b8e2838ea18a82150c2be84d29cdf07145db4e1d809e0a226d0c04f050d365617c8a8c9ab7048c3204a8d80ca2a326a9c8a31d4132961c68ca49a830dfc6ca4c718f1a31c242fc7e51ab5217642e809710bd34f62f78fa498a719a462949eb805627aa692c03f203d347618d900682f30c6c0bc4929813e24a2675ca051dc5338639890c687130e248414cdb901e3fb266cc849211132263278cf898ef213c3c44c378732413a50bc6731f511596246856484270bc478c41c18426285a060c0c103812f5e2a085a50a8926de0328019002e006c4db4bab80ca006400b801b14492a5663b8a4180ca005c00d801914812a460328c36951b00647374a898d7e183a542c2191f892a06264862694fb0e4c21a837094f317bc8354a75818a0d42538c6bd1b8529b60ef801494d33efc3b34a65803a08cc6df49258d521c1a328c37d1a49019654a865114fa01945368925152222cc53489d78d5a3072055c7af202902a60eb8cd880cb33840328a81015602a44eb87d7152a299454688ed0f5e2282532cfc113ad297621f83709203046c1cb837482c7007407840a78bea022e18d8be4811303b41d18352810f08e4034c39f069d019654a88ab00c9019e32a8cd680cb2a54459808b0112021c0328f41014e2a443f5905114d101960328651014e219c4808a910fd601a452e83a100cd029e5468a91152a058c54a806511da29b487f8cda8137041c1b2406580d2297405480a7124a2a4404d806514ca0e846f7848694cb29b404d90ff2205019e0348a5d0ca229f445f88bd078a1af48298a7480cb2a4404d8089010e022c7a08065171629b2032ca9500d229741d280a9014e019c03290d9090d298612883709463007407a471d882e33aa2c8c3a30d0603b4719409b952a1fac6a08a8c80d301a4542872f152a2494548809b0f1e1d3c0b1c7e11aa5032e273901681372a54458809a814b116c23082d70609026e4928a911512032c04d87e110e5026e4928a9115121f842c88a31151a01a4542872f0e8202ac052808b02c629c438e809b14c21e2c532874c8137249454887e114622a340348a850e5e2a544768a6d0f1e1d3404d88bc82c724945488a890fc21d042c88069150a1cbc3c8874d0942058a532c4a121e214f22c8ca95115616445484a61952a1d0405580a9113e20fc644459194ea194453e86bd0b222a52518c92515221fac4ebc651199629f204dc38f0942194453e86a70d7a29d47b98f6914f101a604d8a710f5601a23cdc6bd1a5d1dc600e82111b7d093670e860c80d3093404d8a71152a04bc3a080ab014a01a4422884f151a2a24518911d089d01a632880ab014a01a43bf8c3d09e61a242698544849b026c538824d04b2298238ec4bb02c5093604d8a71049a2a545328387223634f41b246c386320d920b1c1630c3d026e54a88ab0ca229f438e8a8d0b9219b4548809b14da077c356870c81371dc4544844d0e3a2a3454887eb0ca229f42e4879d089e21d4256882d10fe194453e809b13ae33f46c982b10d862e7238eca950e821ea44588bd68b23364c6a9424d952a08fc38e8a71049a1e2c3cd8da10f01093611f85910f021ea411f85910f12135c1268a65070e194453e871d14e219b43b4809b13ae2a342e48515095a1dc454487d919fa21d443f8a1b05620b8c1248969125a257c5cf89791472088c0ed90990605286e39a8baa931b42dc41d477191622a522c8ca950e3a29c43288a7d104e21144278a8d15121724289c7d910e9093611f8a95049a29b4213c435192909360458089010e44847a08a951a3a1c74538879d06b2194453e866d047e1da450d809b13ae077c892837901f204f40a08771018e449c170824d12d225bc4968bf51e3a25e44c68513036a109c04283c7197a) (ReplayFast.packedGroup 6 0x105c5704da99b52413a974cf2f06e54b9e5518659153d4b9656c8add1cfa3972971c30d11394b8695e88c11b2636ea179caf7168e2c2c5648f17155d0bb617982ed059d4b7e56c838115814b760e28f2ea5b72b743ed8ade8a6f185c29b52d9965a17b459d52d799664b565638ca315894b4e1aa834f072e03ca963c19f258d4ae604a92b8a5a32bac0818a9aa59f467491f52cda33a0d3a965c6690c9e2a8a964d29f11794b1e0d083549ebb23bc7ae52c5872e0d4a961c3cd15f94b060e281c30186023295fc3d3079a2ada95ecaef183a2c0a95dd19d06a1474e17d91d2a573025c22552b7968e195459d52b1a4ea4ac2940c31325014ad62f6864f0c194ace93a88bca56322f45da52afa1820d52956cad9070e2a9a955cb61163e2d945ad8bed16794aa63278a28a54f19643278b0e8c9b193459752a58af2126c266464d963e193459e52a3a1f20dd2950cb2f15f22c345a483cd1b453cce79989dca53f2d843ed8b64a53b2ca45908b0f164e2fb459551d5863647521c4cb2f15f22c345658ab106360e2294dc097088d4a662509272a52f19cc946529587020d02949cae115922cec6a08aaea5232b8c1c08acaa51f1f84828528d8c8218fc797812109f6011a945c3c524fd4a2624c8502a50f0e8c1a85285802e008a941cafd070a2b4a940c8f3113949fe72788be8a6714cc2be84d4a4fb08643a8527b80e601d420744d18a4a126426852798cde2ac293ace4f24ea2d4293bc29d042d49d65af87d916c549ce5a98b61089e2d92938c8f7113949be87f8b0ca4db1114221801898af0c6c62b52539586494c55e526b82b605740cb80f4a4d32cac2f68b38a4cf4674932c393069d498e57585ed15d1497692e8b2488db11b4234889c9b8b37145554bb596c62d7c5da8b509b4b36945a687371695498659e8b4914e22cba79ecf3d1691495e92b8b44a4bf2d8c5af8cfd16a1497635e8b3ea4b70d3c1aa83a301e549663988750a4af2cfc2278b42a4ab2d8c59d8b1d16b22fb45af5253958a2fb455c477b8ef6085a928cb8b117a2bf4927c6bd160149365b18b5f089e2d42925c57d099949265c38360a48f01cc03a8410a48b23dc7ae52438f1e4442920c42108462e0a91fc239073e0d5a91ec8350edd48ee37886ed139f00644e74fe991ee3fa291cc309246f10c42425235862a1ea41435233897214fc918c577093d48be11590b6a45b160c8ce4c7b8bc631ea915c7af22d548a633f91eca44f1e943bf5225909e30f2911c7a5045a2efa910c4a11acd487e33b90d0a43b19dc90980ed0c46160c6e88fad243708d41ab52198c7e190428081191e5d3e160ee81df1f09485e48e804aa42b25e4181521381da41d2908c7a50f013ac60b28eb0a41f103429f52098df24822906cd8b17de1be437b8f2ea41705148aa52098dee2a328f6c7a3229146ee47291ef06f247248dd4e7584c20de48f6863d1ce9481e1b78788a40b25340b652038cea44d2900c25506f147fe2218445003503c63128e0301e147f631381490c3d47d61ce91f4a3f747a48f6844311be47043c451f9861209fa8fbc17915513a1e00d84fb1d0d45e642c9178a3eb11148f9c11706ed412e422904aa3e313fc02351ef824646928f6d1e906f245148d291df008547ae3348665153d47a6222845ca3cf0f7422d51e583be2d228f1cd950f0947863d28784a3bf13fc3c451dd8e5a1bb42f351db873231628ecc25907321ea48ebce6f221147561e383baa3a70bb444e49cf802e006c4e751d18242191a8e7c43315220e4c2188f2f06e9473642388491e5d472e4b08926a3931be4091877d0c8d471e1e28c02a38b211447688e4a3870e546f051c189fe140400b8046a37f06640fc4a2d8036005c00c8a2c9483191c2808a40a37b1f6c43b51bb84c23b3432351b9909636528dbc3cb1d01154e2a985b70afa127a8dac3fd03f546ce48d804ca363031409e50af8a3642bc28f51af872a2fda8d5d1ab033e454407951aba35603cc8d6c0770996187a8d5c073032e179c39251a98b4a140a8d3c68122a2188a8d2c85910b63cba85ec23b217a1d9a743ce870c8d44b65ad8acb1ace2d4a16dc20305b60aac89651a3964a3d9459951a18f5241ba8cfc6b30d4546761fe83fb00ed44b6124912d0449466e1ca90bca333466454e8385153146661c78387159d465e555838f160d404639690110e45465612c8426a327110c8c8c26106e1463e0f68445022e072a8c6c3c1077a0c9c19483d707aa2e5a8c5c22d0ec946263668e2ca30f08ac1a74ec38f023b0c3c25167882e459a8c2c3cd1c29460e14f8018a3030fc41f78076a2ff1e8c54a50f58a922e8284fc2bb21e93b9615b909e80cb019477250bd80ca42f2861c065218542fe03290be9f5b01947d64f4580ca3d124a7c065129d201e03288069e1f01947874c2380ca308a766c0651d9900660328018802f019400b401b80ca006a743c0651d0d37460328dd0826f019409b4dd580ca37526e7c0651b9d38b60328e2c992301946484c3580ca30d260bc065182d2ef60328bbc978301945e0405180ca01425dbc065176d01de03280769017019440545f18be217cc5c3517d8f1e08845e482bb067d45ee3d3884722f313dc3c15177908a31bc3bf84f7152145d6397878f0e99343e1ce8d0e9ab319646ac401181da0042874c73121d1)) (q (ReplayFast.packedGroup 6 0x354a17546f8472282aa36cb0919fa2c0a94dc095253551ae7a08bab197a45329e2c56f278951a65d5841720e1519e11a9326a8cb2f9458254638b6616bc24f8090a8c3025404988608fa71f4c10b4f0f873e3c3a731c7371cc5517e1e38340a1e74ba408b90f2a8bb280453f8b4f15de2c0c8b38ad8a8b706f40e2815ca57b4af445e88c1202e1fac1e68b08a05b005c00c902d13494aee1cf92baa4d349a45c08adea8b310dc21c8f18a8af0c3c23e545595ea43fc5845453909a514621b88e4a89f2134797544d965a193c59d544b95064fa453754498032006c4d254478ee60d74454544584860d82931caf115d62b9c9318caaa887025404b884b088e23929a3cb0321fe2bba8aed2e1266249749a387e121fe2bf48ae8b00a88307d4394543f874a1212a1ec0170036284ca1dc9a3183a2892a1cc115008550de1e283f306820c6c57c5435a532187a935c04f074a19f493554339062444416a8876a8631fb465b834d06863bac3a58610a85f03344f5542d834e078aa15c8a71e0150a63978bc913d61d32a13c66f0cd22c8aa12caa10cc22a92a11cabf0cde2a5aa10cab5071a2a6aa0fc2f1042a098aa0ec2c9058a09faa0dcb0507162b0aa0cc685074603a40f98e32a82f1a9ca005415968e19bc5575413866a1d4297bd2f700ed48b69099401245a4462a08c5b910f9503e06480baa81b093c8fc540b96ae2d2c5ac8b27261634baa04c38b152d501e0cb819906a1501654d8a9d183a2abaa01c8f311a6121c0f88c34a8031a0c8684cc39dd6330c5cc53ff89ae310a77fc1c91dfd431e1868843218d4ff640a93fb8802234a9fcc2191795287600d8a1ca7ef460421584829ddf3bbc45453f5873e08d413f53f3895e3faa995c39914c2357499553f1878e0e2c22c53ef95d60c6c55e53ed95da0c6c55f53eb8fee1d3c15b88bea7d3028c04e8a7709c214729f3d085114635529f2c3350c213e563638f94a7c70c541cf88f7233a11fa484c6150c1a035448453e187ea4bda9efcac507a62bca9eecafb0cca2bf29edc8f712214f66025851ea7af0e940fb8486a7ab2bc460e8b04a7a723dc0f7891099ef018c5cf89b51706173467b53d1813e028422f53cf8b1e1db29e6c5df0b114f2e421830d0856431c24153c9a13e1d3a9e3c1df0cde444c386856922e94f162b9874ca1bb0f8486e88c0a78700fc01e87729aaf0f946ab53738d824dca82ec6c720ba23029e0c4b10fea1d329dfc8af14cd4ef61c98370a77723dc0fb8c7aa773178c33c8722a76f0c6445453b58ce6187a9d9c0f902814ec607c8374a75f13c402351eba3d62a843388b0ea75b473c1b950bd80ea42f29d5cae70cca2ba29d4d19b24f64c9a9d3ccbd15954e960738626a7471b1c3628cb69e1f08e47878766a743044c021539f81d20d5a9cec7390ed9238e82888e317994e6e55c838115a14e6655d838115a54e5648c89b527294e5e1e9831b07714e5628d851d0ad2173a9c9ccb315954e4645f8b66a71f2c3c35e8b12a71b2c742708b3aa717212c44e5389909623929c3c4f1093d4e1626b8d2aa7072d7c6958b62a7031c8c23c87248a731ca429c8726a6ff17b46ac537d8032006c00b8a2d0cb227229bdc67b24894de61f188c0a6ef187c31380ed0d194d6e11d92aea6af4d6c3309356a6eb0c6468c53738fea22f29b8cdbd25d14dbe59185c9161d4db66518b36a6d71c84241504fa09e2bda9b4c7370ee54d9e02380430c894d965768c1d16014d8e2da8862a6c32b5c35e8ad2a68f4d1c5a1535f872a0d429aec315073211f29adcb0f0cd62c8a9accae31a0e2ac29abc66516254d562d385b51139453e3b988a3229d4d4e08186c2a5c7213447692e2a6a30c64652534f889e2c0a14dc29b042d3df67be89329c8323dc720534d87ba3852986d30d15a94d2e1f69118a6932c0c3f08b0682a70d540a9834ea68f1af45945277a4ee00629a2d30b164d4c5698a8b3aa6174c2c5ac52d7a5ae4bec6518af2a687328c4e5534191822d9a99fc8c1257e2ad46b88ae4a63f4afc98f8ab4a67b0c8466a533b918222f46dd87db26732bd460e8b08a633023498c414786e2051c1bc52e7a5ce19c432e8b109e2b1a04868464d965e193478a8610a66f16c42825335a2761c9a89cd139158d4cce7898af8a6632bdc57686bd15d12fb65f68af29e2b3c54597532f857a085a38cc71909054cb607591a6a657010c0228024a6532b2c1c58b0ca64f0e541a75325858a10425f6cae715e22bac5f68af4a6472cd46838aa8856b21f415a8874a5974b2c590865d15414c861df83bb05ba0a5a98fc3dd15c94c765688adf15b62b745f68ad4a63720fc47253198032453478c8bab20e2008c4c7899722cd064e60789e0831f064c0c7530d95a232ac56d420b94e627d45748b2b15a62bf4986820aa62f2d0c5cd8b4094070674501531596621af45905313a396088a986d30d15a54c4630881890c194c3e05e8042a61b105c57e530b8d7a2d02984c39f06a54c1e1c0838d15314c16114827ea607093c10b5301802e3c644db8019134a008c3f59174a5ff08a410b52fd9b56056c1d281fca5f72bd46598ac6a56349d495852f990b6095c3c452f7846a0d3a97ad2bf117d4bce8288abea5634ac45da874d24b94bc60f79040a5df0f4c1df52ed8c8602f473652eb96762d646558b1ca09f) (ReplayFast.packedGroup 6 0xd3aa5dc3a329751b9627386e4931326244b1557586021f7c43b5573863233d2ab8c245222147d65bd82592ade47d45de556f84b24842822c03f0076411451d556d925e2e6408389d885b70b6c1dc46e58dca3d92ab5c3211d6d55a601f803b21aa28eaa8dd51b169e1e7458d556795d21984576556595da2b5c20b8b00aa371e64a8d5563983a2c1c8358acea41f0c843a1507996821e4c5a2501b978208dc03b435d8c660d743b946e78dce41e279acfbf241d341e41f901a843b192c2f687931a4e18345e3953b19f2342c7b28d071e6a1c1c08484e7030224a410e90c71d4955865fe8f40843b041c27384e502122e1c3c9864b0bda1cbc74e821d106244429a1c01700324d0a6cfc03b1b3d557e23f8485230246741668199082155769348af4aab72b947518ab6aab32d043cb8b12aaaf548c58b95558f3a2d2a10ec4e50212041ca528d250fde08743a755118f5654429b7d36f1655549ea938b170f3e2d5aaa9c2fd08c132fe3c78cbf050555460a08a5a829f120c0a7847eaa9f27ec2414dab809e36aa8bcc25922f13fee3418ffa860f013c141424f860e1ecc1278229050155361ce804f0615552e8ba945d16a155260279018aa8f2a44a7d8fc70f115436a868b04a2df01948b74e1196762abc5648e1115c1462e3d8918aa403110c9005133a60e44cc54b55458f46539a723c3a51c8d550e5578e5115c129b61c38a6caa8320a4a9fc737197d54f60ea8e80aa7715bc2b48704aa733a8c564553796be1cc45a8553589e6127aa99cac70f322b02a98cac5158e54be70a8ac885d30ba40e04efd84763bf2a96c7d7202954ae6598ae6aa53229c1dd4fcb8d023f2aa93c7930f2e2c6a6a7cb4b162a353c5994ccf89c2040c6eb90011bce228c45385f9105e1dcc5d4841f170d144626b8511199d54961888235051108c61188760aa471e3c3cb8b14aa430e2ca8a551f86220a24165889aaa3b0e8c8b5550f968e2bdca878b0aaa371e7c58a551996c61e645a84ce1861e11f413382ce977349d4670927f1b762ee49a34ce196c62d7c6708b50a10f216c84352f3a5e62bb2a8bcb8b20a22b926bcc1eb1af154561ee8340aa27095c908551184ae1e0aa34c19b0c454536a34914caa1f3c5c564550d95522cd45788cd515b5542e4299086aa1315fc2f44c97992e0062a83c7d71df554162d885b50efd540e17782eb0f0154065978b6516c22d4c7dc8b1e85e30bc417a87809a832cf45658ae31a822ac2a7fc5210e4953f63be889aa9f716bc5488bb70f0153e602280470f0953de00d801929bd53d63c2877f05f2218a2d7c7851b2a1dfa2d5c5af0b561dfaa79c7810b661e12a78c5a50e5553be5ad8b1f1af72d946bd8b52a9db1cdc3e254eb858a2282a74c2cb0479539e3b282cb0ebd53960698344a9930c3421894c8a9c728245258a87174153865008a4314fe2e82a6fc0470086191aa6ecc7116a534665648ae106322b245708aaf06ff0dfc68c430b8616536e12a82868f232d645a8872f0f2153663f08ac4a9af048c79747918f222f2aa6ac30b050d534e2a185410afa17a2300c601068153464ae8224a99f067c07b4ccfa766191a5fbc43b17ed0df61be8ccea99b08dc3b04c5b8236316a26ac58509a9532e021804506e95326242847f033207eaa63c3251215531603980711041530e038823b1781428e3ca90a29b2f2a347978d9720e1530620e82ff08bd4e76272939ca97f1afca5ec1db0e0d30ce17f887694e31af46198a70a97708e485f94b985120a141758262a96f0c8456b54b5954e341c56c5487915232d4a43524fa1fe493c45e54b3847243e275acb0d1f922ac26dbc89f1b6e22624e4c017003600644e4465186fa19441a0821f1d6952c64148b28a8532e94a1454af8b0217a2a56c6c30ed618caa55c30f046e387271cc6850bc638e2a54c41b23a9312e2ef8c4a9513035454454a78fde08845e450b19f2642c297ec04f25f936063328d80a1e746bc8794f85813e3e1273ac4431ce9457e1fe915ea43b0e8c90e519f8bde467a924c3630212041c92454318fde50c267bcea919ed41ee754907aa603006c98052fd8d064bf26a9c03f1aa543ce1d190f2947340d451c54338f1a50ca7c2c0271f0939d642d8e74a9331e7c67350c78e765262816c01b20591c6e38d90c6a4470084911501f8d52407a8bbc7a722ed4fd618793f4a503205494052ef86364bba8c7c6f5231d48e61cc92389dcf19ec773516d8dde3e724e8c58722d9194e32989d09d9b098476653fd91e64ff2a29c8ed28a532562188c94a4770e4c63c4d918dde48ea647c61d191d126e24d8d9080cb0b3403254a5973e32dc5c19499173138761d28e1ca9473e0425a54a181aa1afc644549f813e0284230549d90061d82a4dc1d70e0d526641882410edd525e4178b82a92b20d41228c24a92702c4990403589ae00d2991d32315b552465908afd15423354569548f914238ec2f2548d895e2b9aa45d0bf04720a24142830904c5522611c932699bb17e466e50bf846642fa66ac32107063352a43c8a7175a0d42a42c5870afe2282a41c2f704c552065978b3d1a122ac2a3fc82916c14a1600c9284a8fb12bc58f547b85860b141aa5449802e51221adc21906b54fe69fc834ea8f308440225477803e0492a3ac2c30592120aa39c64f165551c61908e92a85f))))) (q (q (q (ReplayFast.packedGroup 6 0x4fd425c80768227044c0968111023204540a4923102360e9402782ed081a0c2417b827f27ea08ac03b80430972155c9c3440d916a112a176c4371e5e13d4722412d82260524918812d2be204443d8922d023204543d9878b074a013c6d2881b05da010c295822b094214cc268840d281a3cbc42e86f71eba496c1e28bb490bb369442e85b70dda4ac2722c6f70c7d0bb60a492310222046c91695f1025a1ec4027802109e2391429e84b9233a01dc11a93f505da098a918c3a501d243ce0f88e329c8b14cc24f85770b461572089c111023204540a483a5009e044c29584f10a7a48c47224bb5abb62ed2722c149074a391471981f12b9d39161d280e9028a57ba295c0430456503479784f50a7a174496641138222046408d81152be20e940278113028a07c42958f2f2b9e12e4021822b281914ae04b852b004212e41318be1a7ea01da295c04304560d4a089c111245a04b43d884d10942046c08c811502920e940278e33018a03a4af784b9261e08aca068f2f02262cbc295896b969219845f0452b8dda571a089c6f722b104460968149074a013c0888117022614ac4b580c501d2051472295d52bbe577425090f3165e2cf43278be0abbf175c2ee8f2f086257baaeec04f074a05240968111022614ac4b580e9028a3914aea80f90a7a135c86a90f39eba10d437990f29c8b0ffca6e92d3261e08d413b807708fa12e48e784ef1c8957564b580c50a5604b43d987b101f25752ae6c4ef0a7925ae088852b025a1ecc3d8814901f20e94719923b03ee141a2c8cb2d164a5734595452b829214aa088c149022214ae07686252802160c95d4111825a1ecc3d8814901f20e94027811121a607dc0a28c790a0f2dacae895df2bca335c24ecdf51675044609687b10f6657c40a480f9074a013c04a811103d6071c71980c501d2577426b85250a56141c24e859112d63d7486acb2f21aa2cf24b5d5f316d61a9c4b555f396d62c8466b8b228b230714af781c701f21c942c495f30b2222c440d55f387fe11f413b925aabbb0714af780c52bba4c3c25c92310a7957760e295ef038e1ec43d980f900425374ae395d596d657446778cd7164157465a28b47167e57367f68d2eab8f177429e8c8d0e4953761158ee387fe496a2c8cb6b11f212041e295dc825b57c40a483a5009e04b404a8119022e07aca45859129ba008477154dd825a05241d281eb1c66013caf880e92baa150404a81192032045ca5c823500ee07141a585dd18c2135c10c85912916537445588b12b8e578aa6ecb6b29ba57264578e8d29b722b48d1412dabe205241d2804f025a38ccae895d929b63cbc27a8e8509de16ccae6801d022631e4a5c826304320a1c18a847b08de2394a6e54db82925744af883a5009e0c2470e828704560954ae4811509e218f4a6f412dabe205241d2804f01da037c0748145217e4c3caea854109de13c4797812d0612536a85fc021045642fc62e80192b9a13d475055d5a61e12e48ce8077061e5752af8c149074a013c3d595ed2be23cbc27b95d10a86037c2d48c3f187a04b2af8c7ab074a013c9178149022207140f5808d1c6613cc07485430a8215f4af7d19d28ae01daaf6c25706120a1aaf5c4f72bd3174429f55e7a59e131c6b355e5968a335c59c55df967e335c5994149874a0524aef8350abc72cb459d8b47006b1aa436f8034abc323b448855df8cfa1a0c342864901f20f141ff95ddabb62cec66b8b46abb73fb446055d9a8de1ec4a4555d7874a31e2a6ecb6716ca53745ad55d5aba60a1c23e836f04c5574e04b809306120a1c548847caba30e940278e330a8615040f8857d2b9f467490d8076ab93098c04b80932b91468e5b091a32abb33f4aae55cd808604b4ae5c22b04a20a12ae4c507003e04b2ae3cfed256557160e2844aab872d9c6388b64ab8304440f58e00a46713cc91955bf9bc2096473755bd871a0c7c06383429b2743a410f885f0e62364c48693c506620f944548787124d370e3d1875e806b193c6e18d6d0e0a128401a55bb8b5216d439555b98166061c5cb55b78ebe38ec45085311d9556d6320811929ed333e3ca8ccea177080c16a82b1049242ec18155b3959a4144559508b8bea422aad8c731276d56be26b823f0eed56b61cf916aab5706a40d383628b1b16343e155a98f4a5472ad3caff0c9e2bf2024c0490a3d51f6597947d16a54a1600d9284aac33cbc5469560ab4b0c0415c8876ab471e9480a55a18f2e2beaacfc7e70fd2249a4e5c01b002e00644e54dcba1f6372c43a48d78fe2235aacecca31611566e594864f166d346668c8b2cab3327d45398ae922ce2b4a372c5ed070245f4a508e9d0dca1b9c5d0543f83d650faacbc29307715656a488ae8ab27204444d5591965a2cac6978b24ab1f1e843bf5427964e37045925425a84e50926b2c23f1aca117aac6c2532095416e08c905aab170e8c140558995ea2bbc57b93311a5d53de00b94f6a7473e4c9d190b0aadb0c846fd939d19ba55b45cc82450842041c1b452698e5e34bc9345571906255c298dc8ed2635309e5af8c2716c5561e70e821104c5561656a83811579560e56f8381158d4d0e00d9342ab031cc4ab9557f924e32dc485956d020e400aa65c0df28dd47fe22291ff002e532aabec2390ec555ee60e8accaabb3694aae557989161842abbc2390746) (q (ReplayFast.packedGroup 6 0x211c2c2889a8227044c341814f12d6054c03b8111025a013c1d287ab2bda1a1423c80df2b82005caf38e01029213dcaf58f350432161429582870a5e0f141f682130a661f5429845338a5e0f14027812d0f560e94af6847901be570400b81490432579c0a788510a6349fc92f452f874a11e406f83508a5711d41a84479829e25ac0a98077025a0e9402787ab245e044c3428479098e12e42834479829e04b41d2804f0f5648bc08986851ace141c4b5815300ee013c09687ab2465053e4b5815300ee04b41d2804f0f5648bc089814f0a56575c06f897309e612e429f4153825a1eac299412d92d6044c33e86830222013c096814f08f21ec41d28c7907fe0e940a88153061230dc23e82f7085610dc13f82190aad054e06f815107fe0e942978153069e14c410c827708fa10b42abc8ad16c255745a9415382a20ffc1d2815304ee27fc23e452fa5a609ac5fe4479825a053c1ff896b022619f434186850c9204441d2804f0a5e0c3c18480772bae037c0a894dd12e614ac25c84790a7e135c5bc81530432099429895c908660dda298c8e908721202297c12d074a31e44b58e1d046a01dc11583a5009e0a1c09683ff0226037c0a894792ba6155c23c452b87fe1a1429885291f7e0d4424f80df12e5053e1ff896b02261a0c34283a5062a1ecc61a940320de15fc36b412d822619f434186850c9204441d2804f025a0314aec8e01039a14bc2958315029e3682295c12d018a0e9408881130c921a14341867d009e576470081cd0a5e14acaf1462d96a61fac5b2452b809e0e9409680c52bb2044c34281110c921a0c33e8e01039a14acae8452f8f6657442958b2d16761aa4610452b9fda1c1c75386df1a5e2ce2283ca13134a008c5248d2e88f312e400d84ef2bd1053e1a8812d018a0524132821902220e9470081eb12d6573c02795d902261a0c33e868508ce11e460a840d012e0be437d8e1311ca502cae18b52829304441d28e0106ae11d470e412d874a217408986830cfa1a143248507025a0734089867d0d061a143248111188e053c18a87b30291053eae8814f19de2cb20a7d5d10d5a33bc5928b271bd249a4574414982921032096c1130cfa1a0c342864902220e94027812d09ae14bc294852b2bb2053c18a8da1047e18b462388ed1b5a1032316c62d166a3704599462da84e17b4316860f16a61e3c9a2462d8c1e2d4c62193448a57044c09685230a5e19f434186850c920e9402780df02a205245bc862d04560d2c02384ef0036155c29582868aaf09942ab82628c5b19f434186850c9214ac70e412d825a0bb63d8951c825b044c5da815101be25ac316812d012e19f434186850c9204441d2804f05da14ac143840d1c3a0844623834b008a23e46724bb592d618b40968097022619f434186850c9204441d2804f2bb23804176852b081a3054233835092d704441d280e903e23802316c3a50c5a21763d8916a8c5b044402783a503d6055404981130cfa1a0c342864905da14ac70e840d0696155e2198d788a570c540a74507965e2cf45a485ed0c1e134635e8b66881b0e940279587050d04b6089867d0d061a1432483a5009e04b406f80172bb2573c18482ed050e36540a785df1136161429f41498222013c1d281550612574c1a58e1c825b044c33e86830d0a1924206804f074a0524089867d0d061a143248111008a053c11c948b1c3a30dc969846525d101161d2804f2a4a01dc1d2804f062a177c6d0853f09720112089c111074a013c0ad8c7d2462391c06280ed01be07340f58113025a14ac0a485570a0e1344283852b0222391c0f5804f074a056c07687ab2b5257b400d8ea089a3134480c854129a615f4a9280768a0f044402783a502b6037c0968e4703d614ac0a485570226073407680c518fa13440888e47009e0e940ad80df18fa48c40768113025a14ac0f581490aae011c279801b186e073406290192972522c11a80770bbe141a2abc64509e24d9a295c12d0222313c2954533846a0c3c70e452b8226044472381cd009e0e940ad80df01da031463e84d10a565474283452b874a013c18a85d9050e38742a1821109de0112283cb6b029d13465b5840d8f620bb63d9814f8a0e57441768cef164218b46b6412d8226044472381cd009e0e940ad80ed018a31f436e812d1d0a16c42d387b10f6614f4250814f0dee2dacae882ed99de1c1c7f68b2c829f25ac597412d8222391c0f5804f074a056c06f8c7d0df605249d7804f0222391c0f58c7d02590526115940d003104b632186fa8227013c1d2811102b6037c076923129ba25cc1ff8e4703d6044c277801b061204b46d082f718d104b6088804f074a056c06f80ed246253744b98e4703d613bc00d8c37061213c427984d718fa04b421b8a9108563a344f7827f115a2dac10c91a2825b0444723804f074a056c06f80ed246253744b981eb09de006c61b830909e213cc26b83ff18fa22bc0a788e91d1a2dac09682190472536a096c04f074a04440ad80df01da48c47714113809e0e94088815b01be03b491894dd12e60ffc63e811300ee08d492d41138972150429e87b31f7e127a088c149022248b408a811b023248c408994dd008613c48ac81492be20444916923102260454a6e804309e222ac1ff81190236013c0968f2f0dfa0c2447a93d6825b025c2d382630a7a) (ReplayFast.packedGroup 6 0x1dd64768a1d149a20fc4568f190d5a332c38287d71dad053600d8019002e05345168d9129bd14c62f187b30a850536526801b0032005c4cb8041131e00dc7978a8d139e01bc83885f5029a008c2988f41019e0e044548bf1136e1ce439d87750a7e08644e4902d1382040c72895bd0c66400c3758d24a05b1a1463e4775939e006c00c8017029a14c47a080cf0bea22a43ba872f13492fc600c801b002e011c5468c770f0a272c3d28731134927be00c801b002e011c546878b0f261e144db4775939e05342988f411e5e2a3403790710032005c00d8023019e17d44548381149a17d400d8019002e265c020898f006e2a3439c853f13921ec414283a51382040ca56453f97c61e4c2fa8cab09c2356437587748a63006400b801b004617d47978a8d00de41c452689970082263c01b832b12e60e7c78c89ef05fa14fc142878b17e226dc5f185310f62272465584e11ab21bac3ba8739288d14c64db878b1e32006400b801b0046265c4c789a5205a1ed49808d2f18e222fc43f85090ad2062c35982b70a612fc600c80170036008c0238997131e2a3463b87a513964d0c93f89a51d6e062c35b8cfd06460adc989453f8032006c00b8047151a086411c853f134927be00b801b003225cc78c839f008e010454689ef04fe269410c853f98e233f44db8c77139505364e785f51e5e2a34037907111de006c00c801700820c5429f87b30f5227244db84e1029a3d041cf827f17e2375c4e04bf1873e07dc9eb834b02a9053629f87a9136e006c00c80170f5e2694397814d139d14fe18a89cf0bea3cbc546806f20e223bc00c801b002e011c020828705060e7c1d289c1020614fc4e48d5917e226da29fc5e30a7e22843ae94e89bcb0c543d98de4a0e7006c00c801700822a34143828306f60e7c1cc83a504323d0483893751381395e2ee8e56949b006400b801b0c9239b400c80170036509c0118649145a4df4526864f0cba28a44e090951e8251e483950958036006400b940101da1a9c36586251e32132469789a4a0e7522c8388bab145a006400d80170c9e28a4526937d2552509c0118649063241cc4d290951f522e3478c5095818a0d04a8a9094a9172eac516865d13820e74a4550738036006400b89731e5a41cc78c548b945a19744e080190036005c3278a29255219240208f2f151a05740ad8377039a03b420a8f4108b6479c84a508da11a284a954c6490032006c00b804700823cbc1bd948b17560e2c1c78f411382190c0ad8a2d01da4aa2a45c6490032006c00b80471e5e190ca3cc6490036006400b80411e5e28b4526865d18fa2702a13c6490032006c00b94271452193ca455427a84e192400c801b002e51e44e0865d291739b45165479a8f21ecc9be54798032006c00b80471e5e31d2a13c0190036005c0238f2f284e27249be86650ce228a463a89c0a84f192400c801b002e011c0208f2f0a86178c50e8a4d0cc22f7c51453f59156273a9f0c8ad1395278e00d8019002e1e644f19284a75f17dc7bf4ef78cf213e43224775820e2ecc3ba877310623bda9c3c1a10db54d9e2be85830e5128d63408c0c93a728d44e9827e9bf31b246fc50bf986a03bc50b41158cfa013c1d18119022a42fc02344d189a22cba6d8cdb115ee0c8457051cd8f5221143bf8501192f13fc3208119022a325c021463d8c7a071c2d7514581a2183a8a1cc6d1e4204648e6436b86d6105465e83c7063608641dc83410516031410b92c09bbf2dec27f82590f4a53ccab7914529f2377c8a194d6a68b160c1aa92c70c3a1b5a974c7230e564b4e0cd81f899a3334458652cd8a9a20cc3e14479873e4f821adc5ef214e22f430682bb030e15c465b891700c625044cd89b9259a4b4c06b833306b611e445452d3801602cc3a184b4a59b17bc3068571095e128c3fc835b01ae02cc05888a90f7a467a1adc60d0ae22e941ad8b98a563002c058919f1fce165e2cb8550a4d301c436c525b85220ee28bdd17b1e5d48ce5808ad7154a335457652319cf62d9a917cb310d5a2cea8d1d36115c1432e56790cb15c1454e2fa85ef164143f673e8ae09f7f273496883669eeb399c5b34f35a14a1844789cb1d095e2d42771cb0b0d662bf2753cf131399322ea818c8a9d432b3cabd8ae09c8b1bbc3914de3905222c45af442784aa109a670c199037207f2667cb0d15962b8c7ba8b66989f190c31f81c722aa0494311801f0da6133a610c7ed21f92ed632d8cce92d708ec03b488b901a35a22abc4db09be2e12299c6af297914c64939313132a0034259452f891613a2295cbc910ee286c15893128a533fb45a386a91659140e18c8bc488f340dc39e87f886b7402418e8d490ff10afe1ad861082a7148c26685030c36409a0a7c287050a0c3c11e4149987e2dec2198bb6825b13cc25e853e822701dc4a78de28223013c1d295ed008a0c5491a8e1d151a07ac088807105960afc164823719c2121ca2d81c50d06055407a915302261df4294951e822714fc4458e728223013c0228315074a48d470e8253022207ac03b823d022651e427984bd0a7e04b4a1f8487038a06740aa412d9116489a089c3a501ba5702088c07300ea177c11e84c7026e53f429f4045874a013c088896b025a1eacaf6922f02a601dc0898315246a38740a48a8d03d6055406f804509e651e20a4c5df2bd6))) (q (q (ReplayFast.packedGroup 6 0x41c4838c050c5e1ba49204a1d8c56192432c95a723da2bea298c685009e14c2078c50518a2007c07849e38bc6278a509cfb7202127bea0381f893c71bbc4ef8e450e56024c96949df8bc622cc33c86ef2886190439581bb002d273e40680aa939319ec60946e58dca2c324e0c0ed136f1a047d446e5a3322dbc56788b1160e27244598ae5064222ac37289b71381272639b8731160a56a458146e591622c1c5678b6f23320dec585832116021b9457e808920a6272411c867716061cc44e049c981da4344312858303421b62372c6ad159e2dbc19086610bde1834372956309422c0c6b38b04936f466433d89b693833aec57f49b7959e2dbc8cc837b16162b94190801115fa2c344588b071dc617bc4db946493771ebca8e49b78dde4734ace411589e20452008d0d12426160c00849a5843e00241a6833f030e3aba4d1c9071e3655e24cbc5f50bde2bfc33a8afc83ff110c2229179002d06fe0278edd0236343c0df81fe931f55bc6ef825916f62edc0e2837490e31ef434e4753807600f43618a268cdb0e9443845078caa1c1a23dc7b1189911ce435846086ef111400b4325a9622caa15ed4b51665033e2c2861e808f12bc54f404183be19b438640378d8a006e3f388bc803354ec30640178032006c00b8047151a0c94a2491e1136e01041bb875300462eac4e7801b0032005c06790a1065600dc23985f5057a365c4d1946b078e475445483410162394a239c7530082006400d80170a0e28a41bb89cf00462eac0238f2f145a2f7463a8a1d1382077c78b91e721190af6020837700462eac7fb82451b0a273c00d8019002e033c3a98a4d132e263c01b909b17c624bc5d9847b1db64f8450940418032006c00b89cf08e62a3400c801b002e011c192944923c226dcab089cf004622e402087af11664c62020d56120e20c94a248f4104721d4c00c801b002e141c5148377139e008c5d58a4d132e01044c78f2f151a0a1414183a305fa270422f81df03a628745ee8a2d02060af412283668ea7008c5d5801b0032005c1c2838b13750c961bb89cf00462eac00d8019002e4fd478c89a50ea60c941c289bbaac228823a9c9cf17e21cbc4db4325939e3cbc00c801b002e141c51493f51e32008c5d58325199628745ee8a2d0bea263c45f83df06ee43744cb88bd0d6e249c4b090ff1346365c4d28047008222a41918a39044627bc3c7879d0ea64a144db89c90942277a192c02317560ddc9fa8f19139e437400b8019003626940238997131e00dc54687f5213e1f843f58927196e2e7c4e5897b18ee278c4db872f14920f3445d89a31b2e0c941919444864b1cbc4dd896104461e1c3a888a9064a2e64245848d0ee61db434e82450b3e20da524c459060a158c16c876e934b265c4c780370716033c8508d7107ba2e2c86e86b7067e403c4938973843e1e1c4544317858e0c5a283c9cf0036006400b85070d6611ca492c7310a05141e00c8507139e008c455943c8dcb17bc3a14377939e008c00d8019002e1b9478c837714521acc459943a86ef1b9478c89cf06ee28b40118bab0032006c00b80471e5e2f7463a8a1d149253dc4e087758dba3432372c8af004610547978a8d06f245321bbc9cf0036006400b8473139e17d420a80231756006c00c8017006e3cbc5468507134645341e690ff06ee2ff4ab0837b073a51ac06789c1057222a47ff8bf11ca626da283c8b3139d11ee4cb898f1ae2033c1ee8b8b0d721adc19f82b9196d0af65d48103114e0c941918d250c65087615e82828047008c4e7414d904e1f52037c6ad26f1008e0a68a1d0032006c00b804700823cbc546806f20e2008c3c589ef250a0c5423d8287136e0e7c1d287970f1e3d044e089c9289232a451484c90a8219d48458a2c80472a340a68a1d0032006c00b8047043a26dc63b847b0046141c4b98a128a0f1ab49a1447b862a2fcc47687a9108a36da10ec21d0eea27243b48f2f151a01bc838814d143a293400c801b002e011c020847b1382422c5168bdf14521aa465485ef1e82183c4b9839f018a3c64aec90a70a0e0f14af0447b9e5e053450e801b0032005c0208e47074a055433e8683018a28b451486a9191108763ba89c91e5e2a340379071029a2874526801b0032005c4cb8041131e00dc0e68925138201141d28f41019e0e0410e80c502a20d0c1a08e6d04320adc51686fb04fe35b466b8be308de11ec2728107176623947298ce2843b006c00c80170eea27240228f41019e07c47978a8d00de41c40a68a1d149a265c4c78037205a269497e821d24d628a43d98a2d0dca55c40114925a0e2287452680190036005c0238f2f211628b48ac8bdf0dba2494514502d9e5e2a340379071029a287400c801b002e011c3d8821d138207ec8458073145a4b3c7a08bdf195228a210ec7691e5e2a340379071029a2874226801b0032005c4cb898f006e011420681f125fa49ac18a8a29145a008c35486df04391dd60a68a1d149a006400d8017008e3cbc3298a2d0eea270463a8a290d5217bc30684af289253dc36e8d27250a0c543d790729dd308e49844775829a28743298a2d0036006400b94f70dba1dd40118ee9149211ca3bac14d143a194c51694f70dba3cbc546806f20e2293400d8019002e263c01b83150eea272ca4a88ab1e321ab466588c10e0e0aec76bc1d520f5) (ReplayFast.packedGroup 6 0x3abc66d87a1298601dc8f690351cb13abe3d28eaea0ef45448d650738de21904838c1bb0e493abe797864923da396497390352076201c83880e71d5e1bbc5ee863f23e2140411991ab0eca01d430e85e70e4a1c8c0dd88ef03f141c6311916f13a140ee3b0875f0476132c03b503581de1b343114eaf8c923cbc757808d046635d473b936310c616cc31f4eaf8042130c757502d955a19a45954f2fa84a4b2c79786490c7e1bbc7fbcab10cd22cba7dbd5050b5d3d063d2916a9e5f4b2c27c91ea9e3340d450048c7a6de1c12412c85110a6005a216c42d002d202e039807107fa03a491f882481e703cc46388ad1015231e1ff839f062a23cc61a89110336500a405c8c710153abe8f8877f28c653d2405c39f01e60ffc455880b04b230e48e1923b264e05147378e6d84ee121a405c08f10161e9407980452a01202e4058ddd87fe01a2405c3ff073e22bc6ee40f387fe023c1cf87d7118e03cc63c834f01c602f44058c3523b622ac4578e6d1bbb3774757847f0612099478bc78129e6218a757c1bd257253ea6eec48709020994856878081e70ffc1cf8351118e0ffc04780f3032e22b475789110f4a3772757c3ff073e22b41a8916b01e63774a0389109cdb08e410c878b0f562d4c3a787550e622c642578b289b4f2ac41c38ae290132b7c1c38aac8d1f191c32084f90d1d15ee0e48da6811f0e7c04885850af6161c6b393a5011e22ac40483ff069e08ac046849f09fa47c43e68e05915e1f465a98ae315f22d8459e85f52ad5023e04885850b0e4e946b3839f011e094c11582171a1e1f4440d4d0f8f520c54140408f811e0f1404885851ace15ec1cf808d2a6a343c076834b00a238143d4903a9c0b1f5c40d88b127211f368e791c2811f02442c28d670b0e15ec1cf8351069e414c073822b011a54d424f87cd0c3e135c27e91f10f5209dc40d868d1162381400b81ef08fa10cc0474e05992a023e58f8ab115c62cf42fa8dd6811b023404747cd812216146b3839f20a615eca9a85870c3e0d44073834f0456127c8f880512bda13f400b8e050d1a07bc3e649158bea18ca3e6c81b116256fc3e6878104ca11f420a8ab115c6245459e4e05a7a61a32048c39f1cfe467497b408f8122023c00b4d89917a2d9a687c39f06a24aec03285850c4d1ffe6878b490ffe1f5c3fe8e2d16ce22d457c90ff20a222f45868acb09a20e7c73f47ff8ffe04a457187a9107a43246c488988fff22b43ff4ce399aa2be23ffcb671a1e23f43ff87d71827332c5a447ff8f520c542bb8d0f02522b8c41e889b182608fc3bf84d70b4a17940888f211562294459e8387020638122bbc83d00ea1ffc44d857719c5343e687812915c623dc58683850f5223dc7f9823f15c622d47538af899c722d467187d49b2f22d457c4d0f82522b8c68783151b132c341c282fd161a2b8c45688b516ce3a0c57c4d0f82521ea441e8899113e1f5c3fe8e2d0bb62d9c66c801703d2304c11f88b515f222fc87f83c5161a2b8c18a93d309064a4420a89cc99ff4604216848299c7084c7f94c7783ee31da64bc18b286131de3428e4698271ea47f94c058d662cba424c849108e005a5f9c7290e4e178c3454bf189f24be49064bcf91ea305c240418f890212140c79324976f1bdc37c84f92a22005a5d5cb250f322caa514c3971d9128767228bdd0dde1b340918bce8dcb187c31184c501de01da08fc11f16121b9457d8a1d15ca22d44578b0716161f6c6518ccb14521a9c7718b01160619fc88f4a2996161f6c6518ccb0d4e3b8c5808a258cfe3cb250ec9df11722b3c19083a90dca2bec08f8b0914d627b45868f9311622c1c99d8edb0d4e1acc77186ad0d721adc58080630cfe266c79684b3269d1b9608f8b090dca2b3c5358a2f13da1e7c58688ab116622c45858ae5160e0c843ed8f9326764bd466586a71dc61ae435b8b011e2a2e7c54e8a21105620b450e4a21864221d443b85bf1c0e287692090771705047e08f89df96161ef64558b0c823f047c58388b11619047e08f88b9143a2bfc3538ee30d5a2c048138b0d0ce623ac5ee86ef0e4e06ec905411f823e2b3c5358a2f13da22f43f487e7161a22cc572832111523b6c39f87bd1d621a8a4cbcc3b192e18fa08fc11f15ca23564598b0c823f229c50e8aff0dca2b3c1d48b0d115622c458585ef15fa288457d811f11aa2c045ee8d89151923563568ccb25c21f5c6b4411f943a2bfc5868a2115f6265c4588b0711562c2c5358a2f13da2374425884d11aa18fc320801713be13c408f8b01144a08045144a2d908a3c82510cb0d11622c1c4558b0b143a2bfc5678a6b145e27b45108415084610845168b05108a2a34580866b0d5a332c7cb8c030fd21f9c83d8b9f0dc24902546c8eb0dde2392516ca21082a2c342f78afd1146287457f8797145a292647586730dde18fc67f88e4945b2c3445888ab16160ea458086ad19964b8499f87d70155288658688ab161617bc57e88b1160e229c50e8aff0dca2b3c5358a2f13da27341b18a2101f22c145ee8243160228a63c386ad11820f5cacf8cca94432c3442285ef15fa22c458388ab1616229c50e8aff0dca2b3c4e68363047e03e489b8bdd160633345804a1d8dca2b3c5358a2f13da17d458688b311622b94583832111523b6c5f287310e7e2c1458188450f42563c26b8a1d0c66)) (q (ReplayFast.packedGroup 6 0x3e0e05a8f82abaf160c26755d5895e1e7433288a30ea232bc110821f1dd6246c65b85730ada185428f80d300954a5655a8acd1b524a52ae8c67b16f9572639788a918e20cc445f55c783ee23dc336460b8e8e182aa83c2192a0d049e0e281269d9b3b341bc55c38afa37aaae0cae70ca62baaadcc8a50ed60d92285c87d0a1634aa99ac5e7012a169c99a4eef843e3bbc80455a983ee0e6c242559d8f6636b2ac3c64f15d5372e7948dcaaaf31724674887f21f60b6449755718bde35aaab1c9011f3a09547a255618bde1a7c34e92b102da02042a851b5862a23b421a8c472aba24e40dd91b4aabb10d41cc847eaa7b19cc3934023862a178c3d98de511421ff44068815186a32448e781f50b6a3bfc24182fb0045547e624880d182e3bec46982371b9d54265e083fd25ed540e3ce8e5ca9fb1cc45c854f98bea3adaa7bc6c72289537e3f783d90442404c5c854dd9bea2bd2a6dc7a5029244221adc35b2149534e1ce867d037d3bbe45188a71ddd532e4b78248a9932b643cc8adea97f201c81d52cd81d6253c3af84cb09864b3403b54bd8cea45227bec7c70f9220b44158f7ca97312f4a9a54b583de1ca2a58c08f2029496e190890b120e24cc920925aa94f13e433c9094a94b3ea436580eb181a253c83b92cd84620382846c095211a446a935c043024a030a927c3992b7d47fe340862323a330340704deb8bce16946f5515d968e17245b150f9a7865292295c0610a5514fe32c853e997f1cbc65f50bd9172493a7d0c8b922b93a9e397926a9b7f00a4adc48c58d7a2312536c3591d4d144e3cc85128f1b19947d046638e6e4b3232bc66b18a905d632b8a6c82e7198ca5f40e78f1a529a046c0e7011905be0b9808c824b05bc046412182ea023207ac1210119037606e808c81c3038404640df81be0232056c0ad0119007e00f80f4803b00740924127803a049a071d4ad01c61bdc6df40e3a95a038c6dfc23904aa43e48ff837281c752b407184f523a208e46df40e3a95a52cc0714a659542429c55740e3a95a025c04a83731d0e311c21f8239069e2994046946f01c622ac93d840f099a42f2a56ca290236240422284431d0e0944a65808ca93713d433e8644a9172f945ae4f9b8cd23e6aa3cc22d04fe0a043d88050a8d71aa4a4d4fa18bde3e828eec6cd204e065c8ee5403873e500aa32c5ef0d6215a43065463900622c45b34b7f809e2dfaa30c6eb0212342aa24cb470dbe2cea7e1c1f51f8551165a38b0b03be2abaa20c233042d493e99890ff249e2bf2268c4d1169150f611f92109abb3574530808ca8772cec7e88b2c952b07dc342872488eb005c4288a9485d7229c50340bda87646741b88c4708ea0bac64b91c314c209944729367116251846ca9463017a0d4aa1dc37108fe09941a7503f818a40fa079c7a501e64052a18c1830316141aa13c08f2b45501e07692c4a11b13fc846540387fa11f29fac1c929f52f0e4c8899b126a24bc5cc806317861b8c2fe8f58a7c303b481753d383ba1c2a9e7c8490f054e9656b86df15a927ee243847f037a27ea9cfc4ff0efd10260ce82c906961022936c09503de1bc48b248578a0a169404a92e890ab215442b801699e749b42808cf2a7231aa459751dda3ba1c9a891c253224543d62a690f48e3f1c7c89246cf8d9e305a8ffd26d23fd4df62f78b26989f18fc3218c4f038e455431253798bea2b529bac5f516794d8e6d288a8a69f025404988648187030c0464f259e4a2b029a1c4390905047657c831b1595010e08e8042a67f17bc597532585f20bac44c531983ee23dc243530981265322980c587059638b409b8822a5ff0c3421b8484a46f0c3491b433986721842892c8d1224a373a8afc1f711e60e841ff848722be0c4c61a8dcf25a54bf60fb86850e594be639d88a9041a1dca023c0471541371e6e384490e4a02542f349998d9626628dbc41908360f248db52f787464e7a97ac7072a7a1c12969c3ff257723d44694f3b81d23cea3bac6a70ee94aa6071808ca49714849254c978de6325a8f9c5b50df5325e37a801686d716c40e38016829f1ea412c8cd1073a2ac40a7837901f21e143c084d71092048c59e865d1229053e0a78c9719a20e645868acb04b21ea43c2878129e653ec6ea8af906f60daa668c2590f5239bc6f04c978f52126e1ca95be829f09643d4814f072a39bc8e1414f8f5209643c284ff09e61e04424802102522d4c565814f09362c32629c39d23e5053e12c87a9062a0e640a784331a1e01448b98d7889372cf45b08731089a33445b388af1d7a2be206dc141028602bc06d42e9912e22642ed849b05d21f52421c8411086005a3a5c66901a60e343f7874b0c22314c4538c968e97034c1c6834d0e9656f41a3818b20554a160de81bb06f149ae3c6882f279e21d291dc72f0e6a0922906c32106322bdc1fb8ac89c872144721520b812a025c224452b8f1a529c3f7852a918f231c59151f1aa12406237cc6f9002d479e5a48b0d16ca172402040e581ca02321bfc31906fd42cea0381fa8ccf17bc33390a50c1a355406880c92165473e47b9440a39b451c3ea51bf8e723b628d6c439235710dc00b518b88ce46fa8bcc4c923150876114821d25fd4566279914d897614ea88fcaad0cba2ce2818c6f1206142b627f90958c7e1bb4846c6430c7a18fa757cf2f0c92) (ReplayFast.packedGroup 6 0x1bac080863086b71acc1ad4c5d8df2480c82d8016808316f445c8f7500823b14af940419c9e0104af687b311723dd42de87d70bc623ac6d695d9192e587caf786b32c2929361d193e0822b13c427a804f0c9204540ad815d01be07b41158c5d1499351602795cb0bc61a1471c85450932037c9d0815a97f313c48a645a18dda480a05cc6f11ab5010673380410a1238c4aaa85bd269258246d296191c9e1684af988eb17f257c432c84e111524fa45c78beb05c635646558d6f104e511c05c86eb11ca57d46cf841507c2076487b4bf98b4257cc0208e311b4a2fe409788a90dde393c47588b90b7a22ccb0d92e106421a9c35990fd2bde19cc5ee86230e4e048c89d4bf98b4257cc0208e31117257a48b690fd1166586c19093628b4316f476240418a1238c4aaa85bd269258246d2961917f2168432485ef2bde19cc33b95f32bd21ab40208d0d0dc20e3c0ef88c10dba1b8c1f085112bea0b8e3b982e30ed92fe62fa95f08b432fe445d86a7114e22e42de93492c32393cb03961b1eea1ae434886ad0d2a1a5caf983bb0dde23ac20a8419083618fc3918a8d2bea135c2dc88270b41344e1cb905297f322e42de960525c11c2603985e10b0640422dece4f2a7a57cc38485bd2bd22fe436e8d13104e399c476961711ca1ab4af7842f1182586c1e283d322325362689cbf90dba16f47188da52c121c24a9195ed171e1db4af884d72bd2585caf786770c7d2fe62de95e92c121c24a918e311b4a393c7338ed717f2585c3f08827109a57bc6a7876d0df219dc6a24bf98e1254f4af995ed0cd6393c3eb88ed0d5a1c142dc8315113916f645c8f752a7a1c24af696092a4657cc33588b91a261f842de87f71c6236945fc96191c9e23b473481a7118257c41e28ed70dba1b8c459961b27be3e5c90294e31096239420a843521fa0e1c836c24513993b5ea9e95f30e1257b43358e6911820f147278707039a22ccaf093de8b7b57ccb048e311b4a137c2de876d0b3e39a43824d139c623694b0487092a4654f4af995ed0cd64f0c5fc8b4d0fd21ab44608ed71a260204370907a9daf2d34b0487092a4622e4a9e95f31eea1ab446083c51c9e23b4a4a90fd062a5572689cb4d2c121c24a91953d2be657b433586ad11821fa47188da527862fe46898ed70e0d344e45c953d2be63dd4b0c86e3116657d47cb961a8e1322e43848f74974f03840ad488d8cfa013caa68d1303d63b7474280168e1354f4af98e311b4a2fe4b0c87092be2069e36f86ad034d1c263eb8e4f1c6223b4446906d0e1222ccb0d953d2be61ab46d288c119660f14a6c920510964e2c90184f511ca57bc5d384690bde521a902ce4f28a623b4b048e311b4a46b400b88e5104e1db426b864703763182446ce4f0e12514ca9e95f30d5a23b42ec91ad002e23944468c83196a3202384d53d2be61ab472788ed0dba48142dc85a7235a50c4af886f9061a23041e28708a8631b7432a8704a40b1b74a9e95f30d5a393c7188da517f258643eb92e30df257c40d3c8c10576069a37cc6f70df1069e32a85f50c6250c42838f4d11521a7c0d380b9196e0ec4902553d9c9e1f5ca9e95dd0bc6576c73355ddaa7a57b4aee95e90ce222e47ba8d6f8dba58243778d6f2be154f672788f72c1238c46d287d71cce514cb1195ed2a4658948dc8017235a07bc9a188e5078a209c46090a7171e1a9caf7953d2be1589618a8e4eac47393c3eb962191ee0c54894561fa2a24242894c5e3225138a635c8e28ac1338c4b04561da1021ca2aeece4f11ee5774af7961d2c1a3f2c18986a7196a4f5ab0ec1f71c9e23dc7338c97086e19b2aeec12f1c9e1f5c45c96170bc61a14aee8f74ac2f57b43328e311b4a2fe485386b30bde4294454860d030e02cc19984af01ae2d3453f893f2b3d58368a88fcaac0719cc078863ea373176c9c550dd873e0c5421a8c95194e578c1b881ef237138c645c960d21fa38c49a48f751166586c20b8e312c0622e47ba960d21fa4d24af990dd1166586c1c28bf92c324f4484f8b9f12ae4b8445d86b30e3a116caf780f9285a040c5ee95f0a1bb0e1486e56118f3a147ab01d6071c62585a762c6ad2c2938c645c8e4f2c2238c445c8e4f1d8a57cc7ba96018dea580a762ce312c3a393c3eb88b92c023dd44769603112e1b743568ec49c63587472787d7117238c47ba56019c9e195433595f11e4257b2718c8ed1c625802b0ec7a91c9d586e57987e115dd58663fa87e71699585e35692e0ac2b22cc97056138f5209643c15611908a3dd2b07cc8d0e455836727960d108a399ab06c02f1c9d5556a919554a71723b49c54c15812232541cc8c1514c2048c07a801709f612fc605560b913238ec432560996961f845aa506d8f1641b2650c8f710923284b005607917258164598f74ac0710e48e256019092005c18688989a930c8c6a455ff8456343aafec39d2bed57ee321863f02323edaafcc57f0bc957de08d8c58abe757cc59f55f5abea2d343fb94e2abeb1fa43f094e0abe71f845a155f1966e1f8459955ef96521f8459255ed96321f8458a55eb886210cc00b54d9a9b22b02af4caab0fc22a9aaf2c8f7233a120423f81f5062601daaf1cc9711c938c647688451c62225a653c8ef194d577e33985010c7d4d0e0f79342abbb4914aedd2e3192d5766188912881531c14383856d0151)))) (q (q (ReplayFast.packedGroup 6 0x13445b3929f030619843f987f10fae2a4c50a870510de21a42cd8acb10422ac40b98927132a1dd413cc50916a61284a518dc30922122c13c482185ce01140c14775a67e18322cdc32b0ae909e63b68b5a83072d2458f866b16ca17243cf82e711f2142c5b3929f04f2128428a8b530fe61f6c3f887d7089a2a4c50a8a57268222ec693870d0b3606ac0c18cb7124e245c4d4892f12c2256c0f087750ec21e945ad90c709b608943c38b990aa256f4351816b07cd1dd611c8575916a4e4a13cc7d724622d2458f85c90cd62d4c5b3870d039a23041e2875f0ece09e473644558ebe539c41042e785ce1154285cc1316cd115622a8b1f05ce2d9c5868b6516921fac5a9850b0c9219bc3308f3d15622cbc2648f2d24261a9c6b88aca8a172d9c3f587f30fe22c7c28584d1165e2d9c5868a93142a4cfc460860d079a0f8465b8927214a25344ca81af091a12d2285cb670fd62d4c22bc7d708f511561738b0d16ca2d24284845516a6115c3eb850b159608e43b392312682128469391e7078a1dd47468ab1165e4d1490f450b96ce0f749a0445796920b9c6658b6688ab2d2433582e716ca1e7c5b385090e822c342e487eb170a339c17f83010a1651f425684a11526285452b8b8b117e34bc56584550316115c3538cb718aa4ddc3139579242603140d9813d1561142e3f5879f089e14543a68d8f0eaa167439a883b1716088c4b289c485cf23fc5b28b49115e0b9c2ba8b1f0a161d047328b2f28fa1dd2732cb490aea2c7c5b288ff115e0b9c28587410cd61e7c4568b6124e61f6467e84ad043239940448ab09ccb2c345b28b1f1692339c1808a93142a295c0ef91e718aa1abc3719579196d142e57c8b0d1526285452b8b53115a2d8473290a928fe142c59793e90c4e03bc4a78d628a171cdc3cf86a90bde1dd43b68d2711521b8c19383290a160bfc2ab50a9865644b2732c4a10eea2cbc9f484cb1f5a307e46990a901de253a3bac6a92ae115d617388af15f223fc5b28b490aea2d4c4568775165e4e4499f8661183e3eb45a98775165e183c0628d32983f19845b08b530a12285452b8561102e131c6e18b5b2c0e1e4c39b876d0c1a22a4245832706523a923bac4c927d2189c077894f183e234a2bac2e7161a15d44568b2f0e822d2493984a10eea19bc79e921315611dd63a0927309422d845978b650f3214245a486071cca1da43ba8b3d1d1a35b4a9d8bc71eff13ac4ce84b28eeb484c7b98d8b0eea2ac2732cb610e622d943ec8a93142a295c5ad96071cca3094a198ef9177655d443b848d0aca286c5e1457596ca22bc57c82e71692198435485ef0c1a183c2ba8eac93b71b8ca3549038e6a42aa303c5c11056144a2bac7d90f321cc43a78219018a181c75b832106a60e5457142e7915e2be45868acb197a08644568b61115e2d245659329023a0b9c5978af9161a0f1c5b2857516a6113c3988341094222a40628cc70d4e18949ba86750cee479c558457596c22a4c50a8a570e82240c3d287650ec2128426487d7129e2c7c0bd879f0b92526443a82ff060220ac78290f51a761aac2ba490396c20f1c50a8a5716b6581c3c9808b0bfa17ecaba8c2513b6240a173caf9161a0f1c5b28a1514ae32945588cbd06820334b198b5305ce2d6c3c98f7f115a2d84b03808b2aea3baca684f7f84062e6c75642e795f22c341e38341019a086478285ff0f4a22b43b08b610fae0b9c7bf873f04063a8c53691532bfa2b8a7bfca1514ae3dfcb1a42e785fe158c20c882d05220b9a7bfc9071e363dfab1ac7691526295c4b48b83049217044158a6d10f62b8c17e839d04b20a02b19cb0d15f23c0c65e8a9314ae1d044f588ad24e5093612687ed121158c648b892712a6242c24681aea68348c49a0562f8306061c0a1562d81c218929c9d39315f158ae164819d00ed58a65568b0915be335459c56278d662ca2b12c5dd098e1512b11c0ed1845586e4d48551233d31565a48c5516c958662f086c9202137f618c8dfc970b2d946748b488203040407e8b84ac2f07fc8e15615967634bc5994bb7976e362ab04c5ef17c90afe15f8750836f04040db5607a8fe2d6ab02cb5916c620a45af55f5843249928f3d1e7163d57ce34b83beabe31e3caf7c7ff16b53e3e1f18f8f202557b6af5801728ae0954a0e55e98f56326aaeec11b01723b7c61b95db8dda005a611c3530476308c1a8553d90ea21fc15882d9173953c63cf85ff1966414470a907d0fd61fc435c831b13da29ac65b8927126a24fc4b094f1292654f42fb9001115153c618d834529e20892a49c0d90012524aa9ec31b145e27b41c68fff067e2e64a78c2091d75400626c8491200204cc28d54d98dd21bac499549786f643448138c0d16de316c07053e99ba210146e8823b27d20d52a18c4c30ecd4fa66e8823b0daa253c30e8766826319bc36f8cd70262141a8f1c7ef172116ee37086ab0b761c12636cc6d0cfa13e47a787a3023218fc2da91e2a7c322cc98f53df91662ad29a4cbdd15754b86129821ca5bb08dc1415205a22a058c97651f798b6558a8b2c6b9124d4536377863f29e2459287bc6951cc5416e41894969daf01dc8a887230afa187a762c2fb25b9399e3f590fe9c9f07bc00b45e79932179a71cd1f7164d38c684c95e29adf0c8472a4d5b96322aac8108adc8ccf1acc3334d4f8bea) (q (ReplayFast.packedGroup 6 0x16a45e68c0f0e8a22c45ae8a4b20a2230483e85731c4239b2732c7eb164916a6477837b071a23042d48c97086e0c2424281f711622aaa2d4c38d11de22c435396271f962aaa0c7c99d11de00cc1e988b906560ea470a8e6506f60e041c68adf155a10d40fb95a9031e120491c830f231e104464b80172bc606860d085a90e51399601983d31c2a293c50689ed17992e56a8995e293db1d141e9905111821ae45ca959e8a6f429c51b4033933a41443eb89ed0a6e1edc0208e3111d60dec18a87af237222644268017087200ca718d0510fd20f4c48688c10e8a0c6c6078bcd1c42567c4b08b95000e08925cac5730e8a0f4c18d8b951cca22a24f6c9ed1dce0f4c46090510ae6267447588670e8a0c6c1c58cbd1152303c1a08e211f1e403c1048927203a1edc5f2873d0f7e01041dc83bf082a105c058890b148e289c42287a11c6127b677383d3118241442b98745063627b451788a9172a22c45834b958e7e1fa45ca4ee787a62304353899d11d622e418d8ee71dc617d434b8aff07761bbc3398bdd082a39143938a8d0bb606eca274ee787a6230482885730e8a0c6c773838b197a303c1a08e21057218144938a371cc93b9e1e988c10d4e26744758ee70dde19cc5ee8727037644f48134ee787a6230482885730e8a0c6c1c58cbd181e388415c89270bea28ec7324a4191d6290433988831c8933ce3978b32948323ac3778a8d0ce62f748488e450c7e187c0e285db111e53ec6284a098ce602e24e5c67b1f4922264268c971096222400b47178f2e34a2336c6ef151a110c2228cf314820dbc8fd45b791d623948d691b90bb60c4c23791510e5114de4ce874507a60c6c29b88b10082292c5048b4d0b6e230c5e686b70d7208844938e6526c61ea4b008ca08a6f26741e985370432366c45885b791d616dc1c681f7155516de1c0838d15ba2aac21a866c8a6f26744758717087210dc00b8c972372176c425831308de225c394872b22a21eb43b38537254a12642db4717933a23ac45c871728a64c6c472884b139622263b3876111d607bc9b38889110e4d0c394872b0c2e4e1a38bcefb133a23ac3778c97109a4b8c18685e30e221c5c44c878b1dce1d9a785d15311513b9e4ce84a111622cdc5aa8b190bea19648494ed591622d0a740c7af219139361cd843528a62394425937099cf1ebc18a8399051126761e988c1133a393445c831b18063a041bd838107160e3456b8b01154a47d421a8ec9168248bc2fa8be519cd3a061e98c0313fa28fc46086b920a215cc3a2831b179a0ae4736c9271cd339944ba88a8972b3b6c3df8b949ccb1a5c3c3820525dd37762e484b699cf22c47344c5585261f225caceb1077d26763a09051116201024b9c3d306360e2c65e900f12e525d615c91cb0e0521be265948e903b54149fa474587a60c6c40e80c500ae014c03d807d00aa01e443794e1068a087c50c89d520a22304486874511521a5c3c389752641238e4588a86903b015c029807b00fa015403c886f29c2207453980a101460f4c18d8c0314f6238c1bd838107160e345318a6b14b607dc3408ee71c6629dc53785f50f3a22a4397873115062a1c0948fd51515238e1e98c0314f6015c029807b00fa015403c886f29c22074539831b179a267445485f511c629da5c2c8b1152526763a2905092cb1ea486448e39f9e409a437d051103a29cc3eb8cb30d4e1ab453d88e3071621bc53548e3903a29cc1e9831b179a0d044718219018a12842648761204e29bc3c58a770cb23faa437c381071a298c52d886f11de2a4a437c1f71f9648e464b8a9290430e041c68a6314b60c5421a95a8903b1acc659477594fe536c54147038e8a3f622e0c4c90cfe1892247c48f1e15166e2b8856f118515d618688f703ee4c64242806523a515a603a80710db5124625a899d09d5118e3308ba50c1a2a24815445786660baa0e8c5c10dc21c12034cb650f32060c1738b4917221d3410c806908ae16e42e485c10d5e074456582e71bba060a0e8c2191526295c0e885ff285e4cfc30741d186562c7c0bd84a10f322d245498a57165e074433a8f730c4a374436980c5061e118c5588fe503b614cc1c68bef0dc6050c5ad804d28662072231c575009e135c5ca41d180be2d245498a57167a3a346b68bc70a0e3dfc25981d128663b5222bcb650d5e1e6443a887f05b201742268a9314ae1c3438281d121f6115a034cb650f321d34173844d16922a4c52b806900c215bc2b48ef92a761c3443f90fb03560b6422bc08512fe0c0a034cb650f321d345c8821903060b9c2268b491526285452b8069043e0884a9e8cb7124e172448f804d08ae2cbc4f58eeb08c5115e2e48b1f142a2a4c493899509421e642ff84b3091612440628457156215d4341830f1ba2187a2bac3a5009e387413f87ab047e310c5ad4457871a115a248cd6d167a19d431244578b922c7c50a8a57027e050c07c81d50e063a045e39433167a2fbc5ad42799b162fbc0e3801c80d3060c56582e707fe2d945c8821900d1060e5b38b6502e61fac609417396a6142c0c1845703062d4c5b3850b253e2d943f987f10fae2d245498a1514ae2cbc268866102e612442ba87a316b64cfc9a090a50dc618340c38927173e265482d82788aeb2d2459786610fae1d7c250877489231e2c80a857482e72d245b2850b165e) (ReplayFast.packedGroup 6 0x29dc7358a6f0ce2199452d8a732bba298c1c08a5f18ae434481a86c92b9d39ae7358a6307020e1c52f804514b539ae72b8a771cd6296c0278fb29cd719241c6866914be29cc618cc310121395e324837b0c561974327865914b629cc5378045009e07dc63b8a5f02be0e040758a63022e3f7472b8e6b22a257b42eb95cc9cd7013c63b81f702be03ac7ee91fc9caf3f749878251201e01dc6fc85dd1cae15143d58e6aa01f0c3c9824fdd898a12ec03b930f1fb30c3c12893048e8b1d1452f4fd587fe49927e7c8ab151d3ed654980071166299a7bfc3dd293d1d163a28a669e9712ec30f4c6f98de2a4a62bc6650ce2315a79fc8ab15253b9e1e283ff1db3527c5354e6d808222f2734c0a10146209c41e887d151538c605080a31fa9375e330866b0cde19545398a6f1bae296a6fec103028115e641e87d50af2451c7794dd7a45a29da673c3c50142028ca4f8a6b07fe3f545474c638cba193c62bca7301da296a616c09d01461472607d5f1172f1e645b249eda0521c1a390c1ef0e42210c938497387424c623fccb490cc22cba302caf9000e2b2a238c39f18c50d161a286b90d6e24aa1a2c8c1117a0f843fa892a85d30c3c03b42ab80ee4544616418fab72375a0bfc13710224cb2003c18f065605fc17482ab2652001a174c18f1e7d0b766018b488557063c3818b65062a05fc021874506360cac47b82dd06f60e349488ab105d257ac20a82af272e315c10282ab02d625ca16ec18f0e062d94021821907a60c6c1a080c505ba2d4c1a28ab101a62cbc23886230f5e15ce3668bc088e3063c16e8b5307a60c6c1a083451562034c597870316ca010c10c847100a2339c57187af062a0a0c11f8572868b063c3818b6505ba2d4c3d783d30086086418d834108e22c7c06288f7062a05fc015874503ee0e94ae382af050210545489397038a08141558159044a1924340867b12c62cbc8a98d5512550b760c783d3008608643818b6506360d0416e80b111ee0c540bf87450442087c4b9834515620e94ae382af05021054af5823f06c22b8a1a2c31b0e8a063c021870316ca05fc10f83d306820b74058822112e608642388b1f11ee0c5452b802b025e034c0288b2f05120a0c1cc823f15c61b0c1b0860501fe108459e83450ce627b446181ef0de23ed2238c0c5062a58843d98de50fae38744618ab10d4e034c59785c10cfe2d4c31092f1094221248ba8b5a85bb0f4c18d8341018a05fc0c7870316ca010c3a283bb25de1054145820505ba0aacae38ab11ffe034c59787f903de25cc23896211bca170433f87d710922d4c4618b5b0d4e45d4532c4a10c4111c60fa81ef082a571c18a802b04322c7c028828905060e642388ae30846181459e867313da2d4c83b8137059d27b611f8a570f3a1b0c07c89ed16b6094c12b91c10c8527b62ab8c4292e7295c015878b0f5e1ecc3d48b5313da2c7a3fcc3412b8e2ac40698b2f1ffe031447b831514ae00ac242848307322b8c3fc8b1f12e61e2c3d787a916a627b65ad8e53237e42145cb49738ff20c5410c89730c0a2cf23fcd62100ca1fe24b9c67312e65884032904092e723dc18a8051204e1a9c366806511864324413897317822d4a4b9c741197e57bc02047f98cfe4102302cab1020608640288dfd050515ce3399353167905fe0c7870316ca0f4c18d832b11823e5c0bf8e2116920eec1c69329252210541748ab0868b1fd4015892712ea3b64485400786361d14021802b07a62304828857312ea22a415c892b12ee0d1434b80071c624c821a2c04320a20ae41e988c10ae600ac3a287f922c90abe0fb80b526310626028830a816b176c71d889f1c7a019409c404386360f4c1a280291b361c0c3a29051118215cc0c489ed0e8202d40218917203a25041c688a90f7e0efc0588c0e80870c6c1e988c11e96010ca7286bd0bfe10544b98d9b031e22e465e816114ca105415782e916190abe35e8b4882c30e04302404386360f4c1a29051055e0efc0b08f4b082a1fa44f688c10fae25cc0628d9b117232f41c0838d1806010c302cad7159e571c983404380862a8457e852905d30c5447b95a880871ebc1d487610ebe08b426180c32742010c5528aab153a210c47b82e8816b0c6c1e98345118241446cd8745016a0abcaf940b5816a18140c485730052245c4a0838d01b127b61e98d9b071a0c6c82880410f6e0f4c1a2818f13da2d4a607d0a701b127b61e988c1031241442b980290e8a0c6c8068917125625044bb86b3292525ce0c78b650e071d141e9831b20a2230470a907d0ae627b42ff86b90e06366c1a28029122e24ac4a0897712e51c0e1e98e1520fa230482885730e8a1ae4015892b12ee3b9c34b896306361c0a4f6c3d3031e26e68538b2e92e70e34a4947f987a6230435c90510ae61d1418d8e688b5322c4b13418f86362674019818f0b52303c1e988c11c421d148288573179a0ae403189b9124e39b45278b0913da25cc3fc4e6d87a600cc0c788c1133a16a471087450636303c8288573179a0ae449589771c2a39b4773c3d306360eec97782dd1fb939b6019818f20a226742d48bcd05720f4c4608e210636303c2b987451256258c34b87038e0622a22d4c3d311821a9c82887d711720e2c1c68b091dc62a743f586811606525c23d8aff15f61964a78418f87a60c6c4ce8033031e))) (q (q (ReplayFast.packedGroup 6 0x120c339863f0e2a1882245c07900f6015403e805300ae33ac7188a8b138e29dc4318a7b0f5e538424586ef152538c619e8a6f0f2e3ef441488e391c62a4a4e3c33d14de1964315809d00fa01ec03c805700a6028c02a8e3129c21e74a25851d09ae1e143d48a8b138e214a718c33d14de196404e80a31c62135c27091e115053d3634094a490c711d44314f3fa7d2189c2658fad06a9218e19e8a6f0cd60274051886309ae38c628e87970f3e2a0c637ca8b20962a4a431c33d14de19ac75486dd091629fc051809f0e1a1a9c03e807b00f2015c029805523c233ac3cb8feb0942218c3548a7290c729dc410809d013e18fc33b862721be296a245ca77067a29bc410809d013e028c3ce8ed90a3a29cc26b863f0cee122c32344758caa3d3219ec0a100fa01ec03c805700a6028c02a8c6f151638c44138475012a024c19e94e310c621ec3ed8fce9e3b47b4539433d9c620cf4541884f1525214e3cc8fbc88eb38c419e8a830f563c74543885308e93c766378a8b1c62209c19e8a830146144c53f91e1177a2a4a718c33d15061eac3c04c6f867a31bc5414dad8f66178c6d68c971bca588418a884b002e07bc9a180650e510cf619e8da3952629ac7e7810f14c620840508e831b4525ce0878a6312e637f620b8da2867b0cf46d1ca671b4322cc5494a95862a2a5219ecf3f151e30a454587b3067a20fe4768a92867b0c5403e807b00f2015c0298055000e297c1cf833d0502538410c878f17921f5c2de90c9107e2a4a614c0a101461e4c0038a5f10fe1f5c3f58c2914fd2fee3d88bfa804758840118813182d339e4b98a6a952b0e946d04a1981f236124eac95f14ed25ce41093d092e31acc68049678f2621fa4afc10f14c6208404e809f1bf925261d28fde925b527c7bf83c70eeb4efc54744b983ee0e6434287b118ee013c71994ab022e589403b819d033e574c00b85d71d0a2a52245c0f92aa1043e549810f14be22cc4558a67000e2a3a0dfc11b22e22f7c76f85b12bd5043e04e807d00f601e402b8053014601541ca81bf021e122c535804514de1dd428f84a10972538476c8a7320a603b431383c507fe1a9c4608a8e897306fc1ca810f097229ec2458a6b04724c9ca038fd5078a29cc6d18a8e8eeb043c2458a6b008a29bc3cb879d0ee9122e1ca81bf021e12e453d88210142027c051949f08be0f1420a8d13145229cc80f8a76821f06fc410809d013e296c7188a5b037e0cac1ac8821013a01e404f8053091629bc4b98ed90c56050c0a080db015e452c087448b94b606fc1ca83591042027403e807b00f2015c04f805300aa14244a4893b19d61e3c4968a7702860504057848a92770e5412c91c30f5639ba496c32b1042027403d8057013e014c3c7872f0286036c062893b12820d4c496896704321d44259800d09ca091c621494999ce29ec52d81bf1042027403e807b00f2015c04f805300aa050c0a080c901f230e4675878f09163d3453b448b80f201ec02a807d00a6015c07c8c3919d60cac1ac8a1913aa18ac0878bfd128a252411f895f1e3a25c462184e9001a122c85c4ed9813a028c257961099cf296c0df8821013a027c6738e3194fe437ca374ce794b606fc410809d013e4ecc52d81bf072a208404e807d00f601e402b809f00a6015461c8ceb028603141a888210f1e0f146738a8b1fba3b626ebc39510b925ce52d81bf1042027404f8973276630e24b9ca6f037e01f403d807900ae014c02a8ceb0f2e512a0dfc8210c9206fc52d866f0cd219c432e8a7b14e629bc53b80b90b42005c8d784152bd64f4453541bf837e29dc32a864f14f6395c53941bf8c920e548fb8a7b1bae19ac0df482186f6208453d8e3114d60e3c1c28a5b14c625cc32486550cd629dc0dfc1bf14dd25ce7188a6b070a298c549838b14be0e3c52d8821201e29dc5148901088648244558edf0a5225ca807c82114f63d3604f80a3213938c67a6882114f60dec8078a5f071a0e0452d8a631c62192432a866b0cc229dc5378a730236316c5be804f09e22e9a807c82114f6375c7184f4d9e7e2a3a718c6ad1e9925ce4108f4d14f520861bd882114c60e041c3838514be296c53581f71c620c54ae38973233a2a4c735c5e111ee4bfc21c8c97002e1ca42c3938a9c6301145458a9314de1e7c05080a311562a3c43f87db11c5208605080a31042296c1c6838f14be29ac7358fdd151638c443e4fdd91ee43745494fb38f5e3122735c8271526318e4778435084e578a410cc6306f612e452f838b14d607dc4108a8b1c623ef44138a9311de10d491c95e29c631e643c9877490430dec63184b914be0e2c53588f710422a4a25cd1f71cae12e47358a7f22d61e2c3d2944a8973395c25c80c523ee29dc53985ed014201f403d807900ae014c05180550d0a013c7d9861109423f74a70900f0f6638c2807c05500ae01e403d807d00a61a140278fdd29c202840518d451c632a2c43f8e310fb22a3c4568a869fbb1ec4b12823923361d8a7d9c78b1a8a2a2c3c995bf150512e653991f714ee01f403d807900ae014c02a946f29c239ac25c92c49cd729cc537879d27e512e611a822b0d0a013ca0c815b00ee03e49d085dd0972435c29e4e5781da39aa631c37b1cae29ac1c783850716296c5318a5f23ee29dc3278c6314e639ae0448235234d395e324837b1cae) (ReplayFast.packedGroup 6 0xf401f885314a6370452188e70f26273c52748e7945e239c513838510c5239e4108a2311ce290c4298a530472232c993492d939e23fa473c03d007e3702429c853146e28bc52b86b311820f344598a2a90c700f401d91692785214e45c8a2f1042288c2458a3b0076214c4318a2711c71c7451588db9166295a431c03f007a3704521882110c6288a444ca4b1162295a431c039007608e46eb946f011228cc0628a1f0ce204fa429ca2f06f60e3c1c28a1f144e47dc5148edf11b623f2410ca5710421e4c52788eb11da239c51f8a2f14a620fe3568d709043295c9e187370a2f22c4525448b94ae122c2fa803b007e1e4c3cb878f149e28cc52188210a2e20447d386371ada193c36e8a3f2c3e28da410c03f11d635b451f451789161e3c52187971466145c3ba8a371e62132411b85f5007e3e9c6b68649147e380c83b47758c561dd23c0cf31046e37423bac64f20891c5632e8fa6891718acab48a370916196451986490a2e00f401f8c432292290a28bc78b007a00fc28b848b0cb21ec451945179886290a245c5f51f4d11d619194c6867b1e9c645410fa54e2c443328b2081472ccc5538cd315b102867478abe813f1ecc864409d9b6e01f62d2889e80f71d9424c8bbe80f31be490c40578fd62cfa02ac6c51d35009e029802700722e82029cb851b42015402b807900f601f4029809d29c2538c398833d047e043c531882114ce0c841b288a9152603e42f785f514e629dc5ee88ab14f63334547409d91c6122c545807900f6015403e805300ae027467587932a820cf204ec0a1067a08fc0878a631042095c12995a314be0c6404e8a6f06ca03e404f86490cd6196453d8a771e8a190204fc48b15160274537879f1f7a209c3d28dff1859027605095a314be208404e809f1f0e29cc38a810f14c60284ad18a5f06320cf411f882118da29dc23a8a7b06ca03e463b8a6b1b663dfc3ba40a189162a2c19e823f021e298c41080a101461f5c28b8a5f063220fc54188530f3e29bc3c0887b06ca209c07c8f4f14ee11d44af8a7b14b631dc4968a6a8f03122c54588530f3e29bc41f8a830c921e0452d8c6d14ee193c78e48538fae122c54580a1014621fa41fc7d709162a2c05080a312cd1e063d886490cd2452453945178fae122c545882100fa01ec03c805700a6015428b8a6b07660e7c5338781107e29bc4c180451dce3abc5478c2919d520fe11c8c5706a51e062458a8b0142028c43f87810f3e296c0228a6e8f03122c54588210142027404f80a310fe1e7c3c98a6f1506050c06295e68a2f0cf411f810f14c6208428b8db314cd145e11c8781150e200c4028807151e4304957851725ee031453985ef0d66296c334860e8f0308e43eb848b1516208404e809f01461d1454187a51ace54742c28a5b1d5e437c95747458f262eba28bc2390fae122c545833d0142028c86182730eca13247a88a6e8917043c53188210142145c539878114d6122c406880f026e2a3ca4f8e8307ba299c52f823901de4aba245c78114d6122c3d7833d021e2084050809f152635dc47593252bc621143a282628f03145c539848b0f5e0cf4087831511ee31243be8a930f024324992884504c608444444781891623dc5498dad14de145c539881102fe1e048a88a5b148227523c0c51714e6122c338817f14b51df64068c1713311c5652d80d30cd2050a28bc48b0f5e25cc53588f7062a31245498dad115629bc5478665214a429c06283c5259e4f5c52f80d314b5122e6d1883f14f6122c54785170a331f5c665451794f60c542458a8f0a2e11d453b87af067a38ec86488a1291e365438a85188e8b08443b04715a38e3bfa28ccc83190246748c087448a2f11d453b87af067a08fc0878a631042203c70993251142177c2be8a6f0ec619ac11682391d52098c52f86dd0efa0c64706448b8f5e20348378c99067a0c5471d90c91b2a41bc53d948f182e320477f8475190629da19ec33d10c629ec4e38a770916368c28b8a5b0cf607dc28c87a91f9d146638a886314f6145c52d8da30916146453f8f4d29622a3c7da8a5e8a33122c4e38a7710c629ec28b8a5b0cf657ec26b8715067a29bc04e80a30f3a1464250878110a62f645474853867a29bc3ce8da30a2e296c1d2848b00fa01ec03c805700a601544138e6910a6538c54590e90432343a38ac48b067a29bc04e80a314e6199476c8a7f23c2135c28e879f18dd145e245833d14de208404e809f014619c428b833d14de19c44e38a7710c629ec410809d013e050407c87148a2f29cc76c8a7f23c2050c26b80d30a2e488452f471597ba2a4a245c71519ce0cf4537848b0ce2296c3328a730c92271c53b886314f607dc54986ef17ba38c47ae945302323f762ed80169bfb1b247f44715867a29bc245867114b619244e38a7710c629ec0878a630e2a37f453581f71f9f2a4c718c8ef229937f60878dfd14c51c5620a95c71bfa29aa245c33d14de01e403d805500fa014c02b8ceb0f2e043c5318e311516122c54988b314ce3f3c20a84170e2a29aa7e7c10f14c6218c53d8a931166299c19089c714ee1bbc19e8a6f0f2e028c04e88210a3a135c66283628e2b0cf44108feb094229bc051809d0a3a135c4e38a7710c629ec0878a63013e571c18a88f714b601440a18283050e031410c839f14be27cc06983c514e6)) (q (ReplayFast.packedGroup 6 0x28fe01c8e529477014c5d94a3380a62e1a517c4c50b1128ae85e88bc944f43a45a88b2d2a6e3c4c3a84a23909a2a3250fc7a7294d27566488728824f0dd409383708e131c2430f4967a2a219fc372493ba2a2409a384c709099d24563298b1c91b71ecc29d406996b62d4c39780688ea743149874715864217bc749466d91da4bfa31ac1eb023205622ded43902b114de0e48fa4887f51cc59c4367965e2d948838b52827f22ac5714043818a31e201fc66119dd00f653a90a4807723bc3778726807314dc5178043007200ec01e8a27070e011450f403d8076010c01e893b148d00ee01c837b008614dc517803d148e288c1c08a270f5609648eb4039807600e40218715148628ec3368a530a6e28bc01e8a470b7a1fac77a8a4e807319b45298039199628fa01dc3670073010c21f867f0a6e28bc01e8a47007200ec01f87ab11b6288c022839f143e40d43a98a3b0cba18d40a0813f0dba07340628df92b9d1d4e21f80430cfe00f4523816389f24252021c03d148e010c29b8a2f087e058c0478a2282c719b45298537145e00f4523875302c6293c29b8a2f007a291c1c091d9144d058e0b18a230cda294c29b8a2f007a291c46d8381144e129c3818a2a91b719b45298537145e00f43a98a4682c7010c29b8a2f087e00f40478a46808728cc01d803f02c6010c52b8a3312ce28fc525843f0ce6219c29b8a2f007a291c4778bdd0dde49b48d291ab11c91d4e0038a2b094e1d4a021ca4f146600ec01f804302c728ec32c8914808714dc517804311b628fc47b843f007a291c33989d503de1bc43938dfd0c8218fc8a886cd0232071427f83130906133c88d919d02c61892525c43f007a291c51bc6ed2bbd275601e8a470086236c51f8537145e1ea465048db8cda294c52b86179162145e0208cca808728cc01e8a47007200fc3d0875f0942185c51f866b00862124600803d148e1e8429b8a2f062a226a021c517087e00f452387a10ebe130c77d8cdb008614dc517843f045a08dc03b81a383ce068a021c03d148e10fc77d821919b619b45298537008628ba30bc03d148e1e8428b843f0ebe130c77d821919b619b45298537145e32840f7823700ee08b40d18043a33a460451180431455068e07281250345145e21f803d148e1e843af861d0c2e145c77d82190cda294c46d8a2b179a568c51145178a6e28bc21f837b1846288c1c68517143d271ea4788d306263742471c79f19d11c5621f8a3b007a291c3d194bc8cdb22ac52b45378a6e289c1c2803b11c514de3368a1f0a6e28ec52b85f5007a291c01d803f0c6619645198259073a1eac0ff83708cdb14dc51d85f50e2914de52b866d147e271c50f838f0a6d271e01e8a47087e19dc76f8e7500f119b652b803d148e10fc4598bdd145647bc45888ab1496294c33683cd1c2a293a1b3ca3f0caa0d9a4c7c399131d25ce18a87a92a3d145e01e8a470f52145c5138381144608e4a8445178f520964017814918a6212221fc43f14ad122e27c8f4f0f4621643c291c90b5d10fe28b8a3f146e1aa421f8a23091628ec2f7803d148e344450f95fd144e0e043a949678f3e259a28bc48b147628dc01e8a47007200fc3778b891466199428b878b0f4a3c8c5214517946e122c51d843f144600f452386ef171228cc4318a1f071a145a431c67b210e01e228bc665007200ec7eb443f891628ec01e8a47087e145c51f87758dde2e2228bc03d148e145c2508d671486122c51d843f0f56489452588ab199a294a28bc48b147600f4523843f09f21eac3ba8a370a2e32b23bbc7ab09f219f4afd4775807a291c32495fb1e5d10fe51b85170bde28cc332843f0c19145e35988ab14a5122e3ba8a36887f00f452384a1095e359c52143678076335a01ec48b1476295c28b8367143e10fc3bb8821144e00f401d8a5e90430e6c21a8ec88eef122c51d88211162292c39b8777144e0e04511804511ce548c9e14777823625cc726443f86ce287c52b848b147628bc3bb83850716289c511811b22da28a4900843f0df228ac4558edf14a614a460e477786ce287c28b8a57007a00fc3bb8dc11486218c5138a3f1042122c51d8039007e1ebca698a330f2e19ac9e1851d0e6e16e46838a4a90c71da401e803b06b2218c3c587970d8628cc511804f29751dde5178367143e122c51d8a57007a00ec8b688b3144e28ac20b8d5086cf145c52b8821138e2754517853706ce28fa29bc039007619bc7704367891628ec52b85170eee2754517882114ae145c4e3812f091628ec20a8367144e111421f844314561be400b88ab14a63d1c1e68a3f0bb64ba4339853686cf208452b8517138e00f401d836693ab208452b8517138e00f401d89d514c6105421a8367144d298e2458a3b0eef22c45258737007a00fc3bb8a8c93ab208452b8517138e00f401d89d5144e297e459906714551dde413877694b71bdc9c449d594ae10d451f866f1042145c4e3803900760e6418a8485039a05024e3c12f070e0e341c78a27144628bc86e91b48a2f295c5278793007e34ac28b4973986e1be24b3c5090cd63aaa4afc6ed1f3922261ce8c5a90a71ec48a4482190a6208401f8d2b1111214e4298a4f11da295a473c39f13061ebc11c83fd17812086429882114461e2c3c987970f1e293c5198a4304720e7c4c1919d101e38ba429c8211446) (ReplayFast.packedGroup 6 0x2ce42278ba7966e22c459e4b6995aa2da459a8b3106320e040fe8ba7009e12ec2628bd700ee3de431192e101c13de62628bd700ee08a47cc44f789ee17642a14bd781d6188c35386d516ff066c59d8e3311820f745eb4b6996620c641c081fd174e13145bf8b6900ee03ac31186d503362cec719951517af0e9457f4b7f86320e040fe8b3309422ce42278b3722ea1fac5bf4ba789422ccc3d98b39089e2cdc6fa8b7f915a2cea4e9cea7178517a656a8625018a013c30f8e0313a615145eb857f00ee17a45b4c31107020c641a083430432387457f83dd0939274e3d98b3115aa0c641c081fd0acb2ccc59c8df5093b08a459d41fd89923cb43128e030d4e03148a487ad167207f47bc422991562cf20fec94f100e4db459d4191916a2baa007cb730a1229445b58649073a013c5d387b30f561ec459c8b351666003c0d2945b022e314c0ad823f04a2038424492431b8220bc4188fcf09d1003e8158b6b0c9218948158b73174e1ec45998b310f662ce43d58b350f1640a45b58a5116d219240768a4503221274027839d0c3e37440078fd92c59003e59c89f90a1212244e988af27de22b459b8be51b1e2f2473185fd043e1594007899a832303b40628b3316622ce402789f90a122bfc0fe838b16fe039c6fa834d1676187c6e88229274212244e98d8f28663a9c0c88bc39052398ca768ef910ee2f0c2b249d396721f640c84229873a094411489d3042d40ae5b9902914a2013c1ce8b6b0c92131425d8077205603841288229265e09fa815c39d02b640bc7ec93a0974f40a45b58a5116e619245d38db8a05329445b98b6b0c9203aca34901c9b73013c1ce82c3002e09541438077098a15142bf861e974f29445b9804f073a2dac324945b022e32e4629815b166a452411f82511666038425d8db90a81174608b8b7e8587013c1ce85d100ee2f5c25d828704a24e845d34287850a0b0c14345d1898a17442a2501d873a38ca6a2c7b31a890f861f08a46a01f381c5ce5005949e3832123c93317ea091a1aec8a706b91df6445877c9e1f576c8ab4cb19e1e132c04841f9a02207e465888fa9fd7305c95d463d9e42362c5f787a7108e18f24e3d0bf13311df640688f319b61e8460b877d138d205640a89989fbf1eb4a5e4cd385220a3c6694fd7a27606f40dd83729f9f2f9c4994ecd8b62455a14ec017087602fc76680e5033a0a741e14ecda40a3f9476685049f7b018c4cd4fb5839242227d3c2d517391e063d886d5129e1e027d2cd4f125d3e6603a92689f0f08ac5054f7f8746486a7bec08d0c453da611f8db29ea31b7c59c4f478da6204c26293cc98d703b41d18c6a86d303e41b44e9f89963a7a7a2ccd516213cde16392dc9e6301c4ac982c317813c8e42291369d832c745a3866b167651249758d6d108a3b0278fc7af1e3b0e548b5496b92d6499a1bbc44306ed28763398a1c9e37242c67b4ef18cb219c459d9213155d3bae11f8a7c9dcf08e43d88f309dc331443af44098c4e10243b34ed99876212484c80169d931eb47984ec795963ac64588ac499872e8422f8cc308c13aae0eb8ba0820b041452746218d061882754cb3b0ce62d1a752cab920a22b9a633c097073257ac6334e9f901e1d8a238c22b08e13a6e554865d16693a4e553865d16653a3e562838115b93a0e0ac827102ad39a65a9924316b5394e983833e9a8f23b46a34e0d8fd21f9c5214e0b8d4a1a843c386af124d37fe21c931f1ed137e6a1c86409b7f511c3194da3921624ca6d0d2331661367e48789529b2717d455e4d779c162c9a679ccf3166935465278a429a7b12bc5e5874d0572316a23ac92f14850d168c0847e807300e423a405380a60d124bac05312e934ee029901c88c700e402984629a4b014c74f424d80a600e41264d0f8072014cb184d078072014caea4cf78072014ca6c435b8072014c1ad41018072014c08040a98072014c0544cef8072014c82d4bc38072014c5e14ce78072014c92d4cdd80a600e47be4cd380a600e487a452b80a614aa4d1c0391345330e01c91b68e9700e4029874a9843014c6104cb78072014ca1449a580a62692650c03925e9155e01c80530aad288602980391441199e01c80530ccd14fe02980390a7d322e01c80531b7d26360298039131931e601c8053205531be02980391b25316e029931298af00e4029956c985b00e4029957e9853014c9d14c2380a6567a5dac05317693006029924897b3014c6cf4bcd80723372328c0390ca12ece02990f8975f00e47524b9d80a62e725d0c03900a634ea5cfc03919852e660298039285d0f9e02983e6970f00e467b4b8580a600e49ca490980a600e44844b8380a600e48c64a9380a600e49204a8f8072014c7584a8b807240da543c05322cd2a0e029915a8be3014c2f8478780721e1a53fc053216129ee01c907a93d700e402989ea94ef014c7cc4a758072014c69e4a7380a63492537c053200929ae01c8f1a94cf00e47754a6380a63bc2494c0391251297e01c80531e3d295e01c80531e6d244e01c8912801f00e4007490f8072243a483c039120d294e01c80531d8d242e01c890a949f00e45cc4a4b8072014c5c149338072014c499492f80a600e449749198072014c48c40858072014c042491780a6245a495c0531255018e0298062924f014c4934a4780a62e7a521c053196d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x353c3f380330e2e2b6c42288b3159a3cec0b286b907ae1a8c34f854f0a9a1b74472841507762e0c19483270522368a3f3d37915aa15244f288b3159a22ac57086b70fce1a7435187c70f861ba40b5829305221cf46d1403391563d8c4588cf30ce62b849bc8ad515a222cc5668fe1117e1f5c73e803301562aca7f0c8b3159a2b8486583d315663f843ce879715b2509c56d4fe191662b3456e89e51a522b6c7f08bd70fae568c73e4fe18e62509c56c4bd791520ca45eb4f6399e619cc56888b115ba2b7c3cf88ab15c21f6c98e8e151166432cad99427073e443c56c4f5f9e5220b45254cf391622b7456b8cf315be382479d4cf391622b5c4558ae119e623b43568ccb1cda1f5c3d783152b6d33ce3568cf3159d21c63568ccb10e2069a79dc8ab15c139263568d2699e722ccabd4cf18e5e3aea5f0c72f18860b8c1234bc3894a1d32435d2cd0c45208e73186630a9e2f0a2a9c4fb0aa50006005800119e51d6620f95ab08b51c7e4358cef035311640d484608a0f40f4493446f8bb6178447b93e3233a24440de81f515222f82236c67908d900ee33d81f7007511b627c87a719e242b407a864288d70e1418c8341214236147248927015e3d7a234c6df0a0d00f62178437087210d401e8af1002e2b6c0fa846f0bb60c849c581371c5a36942348f3b148240ba234c03d03ea10dc21c80170bb611bc9c58c3516b211ac233842f15e24c041a79044807b10bc578843515b60c8421b8439002e176c4258c9711d61ca43958465007a454436686731fc204dc716903688cb10dc21c801708ca01949c5403d886e10e400b85db11d6325c394884b1ec615a45ac842f15e200f4003858715861b6c963819f11620d4441184690eb2227a01ecb27086e10e400b85db11d6325c39586490e52212c2178af1113a11b4232871f16b2001c01e8ac2a08b001c56150379b4a40be75d8b349df30c64801406180c216ec77c87ed0b8e1aac43f87050e1a0b6437181df20570c0c814c08512fd3fee45a8b549fb308dc7964fcf929e03ac3124f2d8cfe45447964fbd96b23e666658b4085870b0caa680169ef303a45e04f718a921ac434e4e3f874a38fa7b2c3930bc2176caf595e49ec74a046e74f51862a4f5a449c47d1126120279dd37d1151006e360801a9d7340345214e75958a034c5554e0f815e0d8a6fbc0170dda4ba26d5c1ed022e05726cfc0170bb61bb49bd401f803e50e26bfc02d0052184a6a9c551035d33ce7de84b4983339d437c464b8c963d9460c8d53203d05f6058817d02d9260e4c18d67098e4672664cd9f02d931163548d049427284c2be933497af22a43e187c5064e153c2a4828f1aa12dfe25886b11a012da65968b470a52197a522c5cb00c626d2507c5b106ea0724548494789ae311227ec4fd244d23a67a88b448dab033406a8d508cab24bc706461d9226532a04ec3150f5202743bf45e9a92a29ca2bfc439287d15668df8c00897735fc4348cae889f2c241c28ade880313ec2ac415b81d6056a183c6d5186908760208b8a82b70e94879400f8c922dac0ad800f0c3d055e1ce93a106e9003e5288b6b001e2dcc262807701d619240ad8622801f19245b98b6b001e19540ad8f2d14a2013c0ab8a45060e4adc311861f094212ec070821d116a0cee0038aec843b2cfc020840106760872200c25322ea2d0219dcb4313fa1e2c637430791563cf20adc00f0caa2dac528815b074a0e7456b83070bea2dcc3c08b3f02ae291418c8eb8860f003c32a8b010d4e055c19d8a4482b71a9c5288b73009e003c32a8b6b0c920c1c0ad8dd100ee4adc262857f0a8a1ec43d98b3f1a5e2d120adc44f0c922dcc5b58a51060e055c522800f0caa0c3c2f4815b0c3a1ec459f8f990bea10044a38ad6880310041878f3d11d255724a3cb410e5e4eda30ec04f23e2025c161840c82b70c3c03a804f0f5657a41438f6315ae08fc30e83190702383c0ad45e9889e29445b9804f0c921ecc2f484f7022117a60078655089e2dcc52887b329562cfc0278a0f04322a5411f8b6b16821cbc3c78df716822cfc9ff8ffa889f29445b9804f0c922dac183902f0c3a113c03a80c502ae003c32a8b010d4e251c5078f630f621eac59f8b411f321cbc2fa85e9115129364598aec941f1ecc1888288928f055c522838b001e195410c8d71256e0d0c2f4c8af27d9113e0ab8a45001e195458086a716d6374419dcd71256d0c1e075819b1c65055e5288b6b16e61924183400f94a22dac5b98649001e055c5228307a1a201140fec04f07463cec52641b9925625fa0abc1570bd1064659d8b331bea2ce20abcad506320e040fe8b33060e06e459c87990942013c0978b690c46055c59a8cf322ea1d4422787eb043208fc59d8dd103220e945074307818a2da20dcc7b309422b5418c838103fa2ccc09781b9166a33cc3c7875104322da4311833b0d4e113c11f8307062237444608b3a889f0e043c783190ee6490c1b086c31c4e16740d88f71128e24ca0dcc62302af1a9c262815700ee37445bf41578f56013c56a8319070207f45998157050e0e940c88b3906220a0c16581b9108a2cf20dcc89b0a421e0a0c8caff09422b542278b37037236ac07c8905032106e657f81cd199206420abc4bb09420c641c081fd16662f5c12b82530f56013c27b80172206055c0dc80c297af) (q (ReplayFast.packedGroup 6 0x33ca861c3c52be942fe1ff8c1fa7d2307a85ec9fb11a542e62118a329d572a3c3504e0b83ba3aaa350ce0b0d561a82669c7c519a61f0a0a8c151216542de57f908b1539033e2c380cea163332c45f8abf07ba2c024dfc54f0a92354241cc731137e249c2dd87e30a9220e43e14f8b86423b6c45485f50bfa0d8438e8907128a25a4124807f1c0e3e2c0864f6f8056219c110821f121e42c49998af90ffe2c3457183c723aa2d84782816b1db6339c2dd8a8e921f243c7b788a8921f17bc3c385fb0bfa25f4487894115f22c341e380a50682077c0ee80d8a1631d040a7504d87164132167c311059d30ce4168c32a1531c149e993c51485427652390e6a13343b44934e0f8166383a84ac1df1a1a1c3436e8510934319d44d0509394520ddc08d86f729351d1e45187470c2105764938c79127e0572844c4f5002d421e07c871ca0f703b49435071aa7612ca82dd5b90c65411618f890a998b33146c24e4384b2390caf5910894c712bc531804b071a3e6c6608d0694c71e3c3978bcb043e088465784af0cd6147c28d856d09b6242436a86bf1a0e1842126c4af0cd61cbc3c785c919f645d4110821f049a147c3a58a63242d40f615a83029e7328cc5e691b31e7123161f187f311893e363f48f8ca06f4c2437c502f870a03fc38e40d58cca0e2c02e83db1e0203541a388a7063a0c7c30884af0946293ca6850238b7e20bc43a4fe183a603fc09e4fd192663ece194890a838706c40e14f4f808243fa7a5ca6711520c7c63c8ef7a8261842741c5e30cf24ba2615cc2b21812e164979023170939ae34083972c4538d67a58f7c8da3220c44288f7102630d460b86d103ea120c39482fb039216d400b4bcf916a0102216c3151f650ba647a8c17179e11fc0fa82e8885710ac216471991ee176c2f08017233a514c21b830d0e3137fe18a839f08fd36e60b7812c8feb1fd452341e5ab5607924c1c39f1305342e6c58bef204e1bc48aa4cb99b2244d261ec0910d923d9447b8fe90e4630f42338a6112ab25547be434b8696188a61ec091062a11fcaf580cf26a929660fb86811bfa467488c49a39cd6467240ecb9d10ed200e7c98a468f9f01140fec68303fa50020adc68302b617446dc42c38d061ecc16145d183d617423c1c7eb0b571d3c19bc337117d14a66c88f9c8a470c5498c44c7883e292a191ca1b06460d82220c18707cd0bce4bc830485471cec4854275973a21f2105c10906c6070e0da8d0a82bb184498880d680172b2c0928b2f1562034c3348ae3226628543b48509267e057459e810326b2353c77c89d90c6633dc5258be709d6002c00689a282bb1e8c0928b2f06323d3c27c8785047e0be41b280f91a221aa45a48d911ded037646f951322fe110421c81bd038a070c3d1877f09e648441298125187a454c40e80dd16f20bb4925852301863abc45588d9018a565439585290c1d0376a89917f088210e40de81c50f461dfc279921104a6049461e9153103a09d40278b6f11560574263924b0a463a0ca2d80c501ba09b436d80770e4a564c2948b6b0c1e082c596415da4221e8c3bf951322fe07140de8439024a30f413a88ab16de013c0e184f309ae0a8c06287650432099c0ae868505e62af455d80a11fa10bce2208dff068d0a8e12980c284eb22ac21c8441082a56549498173a63e429a092c2a30f463134092880710061f5c0b9827485471e8c62681250ff61324a9a87cf0f0509d68bc80e51fc22a020b9c8b1024904b615183c2824b1e8c2649545189a04944e88a8122f204b4072811304ea1d0491488b302e504b63d184c9024a1d94279812d04d2478213ac7a3189a1324aa2812513a22a048bc85ab04ea1e8c20a91490d0613246b38c4d2a8a48a43eb8113116e237ca89917f0872296417947838f4613243b284f3025a09a43c142758f4631342649545024a2744540917904ea16ae03980e50b5654d213ac7a322921a0c2648d67189a551409289d115020314914876504321f5c0898fe5197236a452c8ac922660d0a095c48104ea120a092c7a3189a04dc81791490992359c4068cdb22f21a0ca5e95450546336481b903d1c6a13cc072812524d6030c6d480f90256071445b8845226e00cc8e2823f16de0d9271ac7a309921d94626958f23c2220c71a503d8b5654d4072816f018607141e15037909245fa2d5c5ab0ab940be0ce80651501168e424913685470bc4151412da45213243d18c4d025a54d42d194ae9fc31a9c6c44e6f86de39ba116c22d0f4a42da79fc0730ce6477273ec83d113533ce0e39070970752c4635919890e33cfc30d87668d330c542bb809085cb0c5423f8911219206f44244033916200cc33f867505bf2b7479d8ad715aa4e949bc89e505a31ab434e854910e100ce4588add0c9227945688cf30d0219cc54c8ad526f23d8c43380331a9e22ac5708e7d11521f9c17282df05a243f445987c9159a153c2a48b830d320ec446147e79e5202144e188390f2e13843f3877285a3209c47582d1106a325caf18adb1166336c3d0958f1b52530c8a8807701de189c26192892352473c94d4e7d95c22b549bc8f29104e279445287310e7e1cf439b87c115b22b6c3d088b30efe2b3426b863302020b941dc9397219652c455947e791520834123403399e63d8c475867326f22b543408a9915a222c456e864913ca) (ReplayFast.packedGroup 6 0x40067288a969e6b0dec82191329dbb10d447688b1158a278404b884b1dba296caf186dd157a22ac55f8ac905a317d41684edd9096351a750c32b071a50840038aae8b472a442d14a0f82362df45078edc8adb21dc2b6887c9cdf19e46c89135002d0bde48082f71451297655b837516de0e3454e8a5d1cdd321e45588b3190e2c2a52eca5d160a2c3445885f511662c1c39b955a9cdf43cc57f491591462452325c6df0c95016e02e805a8cb7196c80040bd872602f2001c31d0005278e33c89e285cb1ea4172435d914a0d72305c8a50c1528768b68a1c9a1f17bc79a4ccfa652333a5c1c7a5170506de0e981b686db0db473744fd90b213f24d2ce570f9d245645289148c971aa4325452b8052343a288c6b32ac1016e02d852a8a1f143c288411587460452001c0031349278e47589e29d27468c7504c8f91724aca172c39f05c9284e6478a1281473a4c051515b8d664ac215ece9305792e0e78e8b8281ab1ecc34c405980b2035261ec39f187906de37581b6855f23dc157514f80e658627e1c3992bd937ae0398fc28bd737ac2f5514d8716537a8a5c66929ed004633b8010a28f19dc4cb41538932054a5b8cb7126193a6e74d9322a0474eac931501b983246ea682c6651a090aae33f82aa9fc31ebc80d4f718bde3dc236ac79520450e0e1c18fe082c300a436a410187160582002c005020135161cb8d44911b1ecc446513da1ba46d2892c8f5224904463d5811098f300b463c4c5b8056316a5d7c02d175d07fe6c8929681bb07fc06e44f78f4e13da89bc7ab2c2d44b63d5924e9c9b23b47264975805625d26d6c8ed1b59437647590dca20723bc9a14bf98cea2fe287dc393275940fe1ca95ca91132224ab1402391ea008a0ffc7ab03fd3ff63d894aa8cbf1aa432f41498f4a0522389c46d0e253fe63698ff893971bc44e54f678a125552763cc3526011ffe45887fe9b5706f48c544bd897a3ff2185c04f0d0a36ac1854a5d86f62dbc55b838d153a29749944d93909200ba52ed5f715fe09648fa8a5d0bea2c0c572831b11521cc40038b07115a2c2a185c259009e0c2a143c04f0f560a1a1bac375071643ec58588ab2651321e0038ae486171eac62c8287061645ea1bac3751b262dbc55e8c870142003c1bd93b10c610dd655b838f152e2dbca69837515722dbc11f837b156e0e3c54b811b18b2506c3cb8f6709ae4da47634f6796de095408d864724124ca21bacb6f156e0e3c1ba8a96990f2afc31580a116de08fc12c941b190e2ae43cb84e1229d321e994862b16de2adc1c78a97009e2afc007837b19ae03e41b984451ece1a0c55d86a9191240fc234428784b257a41438c871bc143ce7ce8d9104aa0dd2123cab7071e2a5c5b790f3048e43f67ce86ef265143ce87990fba65243e6459899c848f364c55e941b158a1cdc55b838f152e2dbc1ac90f915963f6c41a883311662ad40cd8ab90cb21e5c27088a9064e1dcc65586eb048d43e655e8ab721e6506c5b78acb11664c7c1c78a9715962b1438b8ab92a62066e3d9954d11d6066a87acd6909921a0c7018136a1e72b241c58b0a9907191c2d28c830a090dd608d839d06e942c630f84a122e940e611593029efb3df459d4a5594aa2b227bec5f528920134aa14f2b9e561a7a490c4e512424e7241bc08d1efa575c312459d848637ec6e0859d106d19462fe85ef063227cc10f878712fa02940ee81df0ca137365a08b590d5a4f526dfcd0d155e307454d499da63e300c576899d157d342687f8a3c997f22a48df85fd149e40e24e2cb471ada2cea044c089243d24f65ac8ae128e22d42490c2e3106d24563998735185921763d995488ea719642708dbe8deb3564573424184822d1a146cb3b122a2d1a138c0412161099e41b89191389090659d800f19ad067e4758728809b219c5578b0b071e2cec32e8a110bea067c5a394452892343435786ab0d52353c3188dcd1ada1c2c07e84d703962d6465584e5213a173449889af136226d44978a4f127a248439d8241051a083c026831d01b5072e4229612833f0d644338aaf11d6439c4588b5916be43cc3d985e3033e2174ace884b002d067e47590e716b2024c22295e3104e1ecc13388eb0126066c5578dad0bc61ecc45986f50e561ca433c867f0d4e15a40e58b3b165a45846848ac9264e4d7c0cf822b0ea5072e222837306f2072c1368195290a1b6a133c1bb03d24a141b9826704da09c45e08cbf16a1289e57088b116be2c743cb8a27088a2a3422e88272a7d289e58e8797155e19c457082c311622d7c39b88b315ee219c4f7844306ee212c2ed885d1bee1ebc3398b51165a289c25785ef043218447518ac9018a282a4f7ca8d14b62756426801685871bbc1cc8315086a329ca298a5b1c9d066e02787b3073a178c3428c971b561cac39185450336160c16186da90bb2b844588b5f0e6e22cc57b885d151a110c22283770bb637dc44b86730cf21f5c5968b1d0bde3a8c6578ac916a208e49d4485d955e2b844588b5f0e6e22cc57b8b3b0bea43cc2f1959d113e225c64b95e306221114a9c839510ba27bc4ea50f3967617d432e8737163a4e343cb871705c643b66a787e6a1cf211401750c18cd2183430780d118f10226909858320f6022490e90c122c5437e3419148a1af22bc5b348fb91f6284a862c67317ba409c30f91552b86))) (q (q (ReplayFast.packedGroup 6 0x2d7c5858b4712025054a228aaf09be005c459836f071e2d643c78af71b4a3434386850f027a03e45fe450f8dc6162c3f187e506b2031431c8b1d0a1e310c3b68be126be1eec481820d078a1a6c1df46398b1628442849203213a034459644df888646ba1b7cb0b12022abc1c786dd0dde23845a39415288a0de46df80f90c721a9c3548b2d1f4604f20a0c8211a8e0e4c47690dd206d009e45888ab00822d7c5a887e30fca1f5c01382550df1009e4558b0b047e2d644588b5f16a2137c1b78a29151a2abca0a8b47288a0e3c9218dc1106620d426b863f0c8e19d407c8b2d028204f44ed80d1004d0dbe1bb836f09ea191a26fc23f11562d645a884df08862364222836f1d0e320c44b826f1139137e4558b1d161622c45af8a29151a2abc72c8b47288a0e3c6e0924309ae137c41a86470a1e425407c870b0d5e0504371802690d314848e1402f89d600bc8e146318c622ce242cc8eb2bc500be46f88ab11621f5c27595a3005d18c659b87db167500be01792748b1f196436f85398e6217d4454890306523d647bd89bf1d5514861bb885918321404903864689d722c4050851d115613aa28ec1cf01422adc4598ab521ce412c5b78f69156513ae56493e12a6104162fa895d12c224bc67b8631178e0412085c58f0bea13ac4d3894b1e56042a113c66b0b92089ca4c44e9906220bc3c78cef125e264c83891750fde21a485444b789d2267c4d38907218e24621dec66b0b92195c348870c86bf0d7c45485fd0bde46fc3c783610486293c4c882f517921d443f68c2109660774357866b1a690bd61b082431dca32fa0f1d3e1117d073e45880a103c62b0445981ce848f1aa468241cf9156091a0d5c41b02d20ef41dd845908b60aa414988a70652073c0d589bf0d49091e5628ac9263e24320f1cac301422adc4f087410a3a219c4588ac511662ad4290870111562b24123931f0a722aec4088ab90f2e230435b86b921fe1fa46118a47132a25ec4d881e3152e19c448f85cf096e158c17a80268ac71cdc2b1923c923f1cdc4198bfe83c725ec4ab870101422adc09780a503c601fc17ac305035108c63d783110462226417a8237059d0bd617a82a490233f6479688111d9114e605081731591148645580a1133a2b2228ed3df01422b1c4558ac9257e54bc758427b87be291a095c5c90cd621d443e82ff04f6137c09586e31266247c28e8e0b03be3e049ec451d8e1a444c3578ba084f7172443e82ff056a19ac28e85151f023e1432b870d0dc61b843578026844f382c386412b8b921c2c7678e0a81631cfc39e8cf91a023dc47f380b1175d028613d8ab302562afc4f080a10a4222c44598ac511562ad46d48ac914aa332c6668c031cda3e5c3eb82bb1846258429c8abd15861cdc5f287870526090c113820e957b23b4422809c8a7322c45628a2d1ad22b0cb048aba8a4304ac29040a1825622c456280a11d3109ee0958539158e22c45628edd11da10d455f88ab1592295460183c50142208480d8ac30e6e1174a1186dd04f5117621a94531a8e005c413812308ba56bc323427b886a1c1c0e6935c81432afc4f08abd01420b42095c12b086a442409588b1158a2b0c39b8c4d1fb62b1c4f088ab11662b2455a913916ee2af42fa827b17ae1ae46474b77916231344558ac9227223bc7ed8b77158e22f443a86a70d6616e4722867315753136095843511de3b745cac399062a32547278484825723bc681812b1a5a31346d68ab90f3a1e5c5608ac3108a2e52696d5c7226504ae681812b158d340e21b8439224e340c8998c4d1a5a2b1c5bb95330f3e21648bf8ab89a5b1e2c89388ef1096176c18a889e9a0710dc64b912711de07dc68185db0e5211947a84d03a24e10dc64b8d0315722b1c3cf8d2c9ca319ec7184d2d989a215464b913311de22c44558ac51592328c35386b31f962aea681c5d70d0a3d72626cc4d1a5a2af455988ef13c22b1c455812b1592105421b842f224e325c55a8da90b1627345d48559047e2a5c56181f7116221643c492d50b4a340a696cac7025622cc6d48ab3082a2b1c4588ac511562b241b18ca301f21acc9a44c4d956623bc4588315158a313455e88b31b52394420a912711be176c44f87af1582395455d8d2d17b9394637788b1158a36b455c88ef13c227bc54691c5034a209c5618737115217f46fd876d292a155a626cdad15722acc2fa8c4d2b8e2a5c72881030dba35648e28ac2989b22c418a88ef085e449c6d4884b0bb63aec44f87af1e492156477843706123cd229cc8670a4322ac5648a5511624b5213dc86711562b2465186a70d66295455d88ef144a09ec8b68bdd204e3cfc7f2427b8f6e10d48849252825722ac4338ac902562af437788b125aa1a9c359803b1576409c5ee90c50ce618fc7b991550a4233ca095c86715922acc477844d13c217d480088e5104e410c5618b77273a14fc55c913510aa07bc09583c5117e230485387d70fd61a9c55d8ac10a723132095c1ef159223bc240910302560bf413d88770fae1fac3b08ac0a26b219c56489e1158a44e4a9892d5292a53b48de818b055a1adc5ce504391de239456488b110b62164459953125aa005c6d483c50d4e1acc0f788a90902440c55d87291e4a09ec09285e6a0032acc64b85f50dba0c2482183a52001410e64b843711de17d436e848503ee) (ReplayFast.packedGroup 6 0x160454044bd809e38cc723822d261e13cc25e415f826e07c41f88892803f19f402784b50232057c00b801f033a574a08cc119096b19f4723447790b6544a232c30f059a4f5a206c67d1c650da628094f32a0a08fc1b4864687df013c3d885d70d0a38cc7428e1a87031e9428095fa8203100c71f400180024a441c084ea80032dbc1bd91330202000456f83150f5e2b8c476857f04221f5c406880f2abe10dc00b83ef055e2b5a1f7cccb15c108464768315219238ec4ea4001a52200049cd8ab304222b5c2e4866b071a27945b7844d11562b843568e491c5641f4665870d0dc61fc46924211a2662dbc0fb800127361e7c559837b15c621544558ae1192e23bc0038acd085e120424295e305fa08444139410861341dc075893a85d30fbc1f8907684230f1423b961c833f19ec8564101a5223cec0cf958302024b7c8998ab316de0dec45c8df515ae07dc4778481085e08441e98acc833f040496f8ab316de0dec18a8ae3116223b4747847f085e2b34455928f15c1040655982e915be0c2456b8101252244cc5b781f710aa325c8d685db08ca067a184c13f238e2b82174c3c525be08444559290842337b457041138806044a00fca31003d00060009290801b2a543d9831505f210344238110800344cc0278b6f06f6000418a87b3152a23b42bf8c7f051236547098a9104224324aaf880d29d1000689982e915ae560c4558ae1000219845698e0b1bea4b7a000d13305d22b5c4558ae10d5a2dbc18481f12b0614244f28ab31a5e4b7c7fe8e0b00ee4e642b085ef0d5a34bc4628d570c1a018c000899b000e12d4307800d0a550c261748ad7130a0314184803f27310c2650382e916de0dec3418e4701f20c240079585274a34da184cc5d1ff20c2421b8c1708f9281e1748ad7130a560c57086ad140e382c69792de940f2b5c57086ad018a4e642f78a06930b0ba456b837b1c66380433e80f900ce5612174c04f16de0dec0fb868517aa057c4c285dd05d22b8c4778f3509020c3c0ce918108212f568998685252244cc5b78855192e3d72540c8f51b9e1cb24c2c68506f6013c5b781f718fa0714869898517aa4a424c2cb6f0bae46b49484347a73a0012156cbfb17b60ab445582e6855b37248bc8bfb0f022a0423d894f01ca12240bd84c90f621d9410c87d716f203140928d351d0e2f6c52888b9089a22ac565834706863ccc452831b063a0c7c485898507d20ab45b08d2d0f8937267438bfb0f6213245bc88ab159636fe1c68ab097f71ec48a48bfb1b7e19fc0c14dbf824a34d42758dbf1d2a37242fa8b37167218c487b88bc9d2b04945aa8b570fb63ef46f88a249b93049469a84eb1b7e22cc7488dc917c93a465ae870315e53a1e3d890de9c171ec401991489b930c6c57a87db117a1a9c3568a2525e536fe59d8b5f16b217d45f28db9863636ae4598af69abf3aec59d4d358f6252f2696d60716c93436046903528820a6483b4d0396f61e94944875e9a03242c4d94cff949e1eea67cd19129ae0dca14ec239072a4a8a12dcf9d102219cc81380b9181a18fc89d85050bb61c92119c6ed1b221bc437788110ce6409c30f8c0d18a22464976825b116e49dc119829c970f0ddc6d585db033d252e376852484d723c445588af2416176c04b839506e20dcc5c3960b26aa09ac4a54b87872a176c1378265170e252e50587290e46052c7eb452591e2234c3398a170c3e06743218c510556178c29294ea8c87285c0ce867311e2190cae8894b1fc932fe3d0881119b6213477d82c92c5624ec12c8ec286930d4c7eb872921b21bfa17bc34919a10986339863d0c3e02e400b884918923b641308f5323be1c247e382f71b91320e2ed88470f52225a626d0ab173d127e27f849e98931e8476c4a2386ee288a621c8eb11c916ce2a185b320312ebe0f78848970f176c2da8896804b0964012442d91ee10b25bbc30d05f2227252ac73d14a92ad62f18d5e952f1ebc47b831503de312467f4a65a33a17849bd4a558e7e05824d8c4a11a99269e47b8f510f5e0c5474080512c160be414149938bea40824a5d14f1f5921be6b487af062a21bc3af49199a424cdc76f48e184b23c5a46cc7a10fbe3f846d78db8909b130c3af47df8f4a53323ddc7df0fba290a34dd4310119083e3988293043e090c10746398d7e4512287c787124d139e0ee81d708e9137e7ac81652a5108360208e9100823a540208da50fae083426f84e711562d7c4598b470c722cb43548041168e1b7c4598af716be1f943f18a110bea4ad4254850e8c73344ca0380ed0592086431c8e4d14fa23b46de826b23e6432231cd161051a49643418a648a1f22a47f38327151d0836020820d09bf1e3c273420d801e0104125820d11562aba106ce9710ce019c6b680fd09be1f8c3f2820d09cf22ac5ac420d8dbe14cc52185f50ca6139c2728be5170e20d4527820d2221137e4558b5e804f009c221c8ab116249d21b7c0c918f1009e45888ab005e01045ac8b510f1e009c413884d1096005c89091e8804f00bc45588b100822d6427583590282009c8f4890106de23ac54683770886176c6fb8679144d0dbe275802f115622c40208141004e2c2c4808aaf071e2d7c5a887e30fca28444338b47282a51141b786af125625fc0528bfd078a03e48d8935e86df050401391e910ce22ac458804116a2)) (q (ReplayFast.packedGroup 6 0x2ac41af8b5315f22c7c59e841b083217d449780851266240c4ae897708a611841808ba104460a5c0b284131f660efa229c92f08a607646108877131a13845f04621812e3eb436984090b5b19cc29cc8ad286914d604b8fad0ac20f1409f92e71e662d94558835f161a149e22c845b03a6281a1afcb1f167a13743748e1e860f2b3c85b8b0084f322ac4568278859f1884586427984f2025c1fc9333078a2d245588d4b16190a9658f879d16a509e604b83f91f5a0a9413c88f1229e047c3398620854b101c20282aa84f3025c7d686d304f2285c339861f1196284a13cc0971f5a1b4c20483f9027e0856973951b1e662c7c5868ab115f22cf40db8838812f22b404b41759536422c57541438e5e0d7a04bc8ab20f6025c0a1892d1ba1050e04b81431ed6050c04b8fab26be14e204bc14301de05d47fc807728ce08540a185ad01de05d47fc807705ce0c1c45788c90c7a08d43d98311059e582c44c8e770cea023415284f1012e024c8aa86fd0c8908560a180ef02ea3fe403b946701de16b40a181751ee63fe403b86751c6a08bc13c82e7186a1ecc18882cf042a0a6414185350a4e226c7f1863e8b5b05d44e3814317b61b2c94c8f7282eb050c2d68175183e222c47f41758b5a22bc0ba8143027e0b9c4338a510a123ccc31d8b49161a2d4c5588b3d15f22d6c74581df0bea019c6b6890317c61c2c7aa80fd09ca34042e6463b8f4e126a0bac5ad018a22bc6d0811f15622cf40ba8ae28b5b050c5ed86cb028619fc372881502861b2c33f9434828722b4455814286bf36cc1af871c8287050c6e885ad01da1ef22d6c1431ba2519c0a18dd10c7624b224fc49f0aba02542d68d7c8c7704fc0a186cb27d20b9c4388dd10c3222bc5fe863b16192ff60288c4f09fe02343d492e097af28cc6e0492d846a0d52438c1430d9614e65588b4915c6422c59e4143915a050a286cb151666194c5a541439156050a142c3230f0d09ce34a8bd6828704fc139853905ce2c345b09489163e344c5588b491cb20a145a98731028603143138355094249f20a1cb5303be04f40a180f9264e053c5fe821916b608fc92c850d1b810a163c59523072a126c1428b168a7314e4139836d0ce6187c250948924e5205e2be85ea8a7322bc1398d1325ce205c9bb84a11692285458f8b61167a2be429c948916a514e636f95030fca1f8c29c481784e6344c97388af027e0db440b8f3315622c7c5868b3d15f2353ca4488398bea2d945b08b5324e61f6475b89031b9612946198fd0902f1e2c78e951a84e709cc08f88af20f618865718ab119c62cf2139d21f0c4219cc4e3861f094249cc339861f142e03bc4e38c0d20ee253c81d84cb04760d3c2f5827320e634347874621a43e047c09f8e590c4222bc999863b0ed22b8c5a48b531562285458f8af916c21cc40ef879d0642352c45483cb079229b422f83bd05ab0b5441c878706461f8c0dc83048c7739647998ae316a62ac458f8af916c22d6c6d9879d064240bca4a891f04862f943c389328c4324b460f42f781da0bda204cfad07f2205c265840886e7255403b436d933230d4077935e827f22ac09f434986e646bc091801714c20be64aa808d0c3618ec60542858f1656fc7b34177953e0e3c57d40f580e63e1c31384bf01ea357406192c102ed04fe09f815482af378462c87ab06d90556558838f161904fe17c86d3050a04fc1bd940701da344c1158627097e4e840618ce102aa09a40ab42f7898a1882142c9c105ee0a1410c823919060e3ca368c7c850b0be4039807506f604fc155805106920bdc7768285102e21c483b428580a21ed462e828504aa360a641c2f7155a086411c8aa719fa31f6456919686930bdc09f837b1a260d3c4568219232e08e4a36838f155a33f455342f986f63eb41a8834f01de08d403b42f78d960dec47882f71f5a0d4446980ef18690bde3658f15115622b4478813f06f61784409914f0ce60bdc1a48c8304d50bde47888d311560bdc1358c7d10ca0be48784c7d912e09dc44e4c5d80a21ed4144412784a2049a3dec4051efd01262e48d150e161a9c0e6862702aa1284024413f8f7a0e1409f4bff87f2414a5fdc1f70d0237f25eac11d1d752a067ba8b8b16cd28c6397882f17fd06d60da8d86940f07645d040d99c1e0362054c0a913ab1b8c52544c7883a131a235c38b212e11aa4e4ce750c21266e2f78f9a930f025476649858f5e55f242ac0ef2b461e946b384cb098601dc04682531e6d0a0601f8b4684ff09fc14087b300a11b3e8c3808c85273b6c35b85fd0d2e249c4858293078119f63fb82210e9d16f63d785bc88cf1ea418a95c722620abc4248ec5139107ae47984672572112c46995f923a504660f58118896b19f40278fc109691afe47a88550d9e4bf42ee8c1683c325640f043e98d7e1aec1f48917130d224e6fd876f0eda09142ab47958f2a05a40b2816b148e249c6778dfb12161ce426d876c903f19ec40f485b8cf636440cf8df88b7b21346d780e10b7912f60fb86850979215647a93d711a60c3c6e7481f9b2256d2006c00d013d206e33b87df0f4a374443546838d961a0430f84cb1fd50fbe2e4903d2145007e1f7801e8b031d343aa8735056e316a080c315186a23cc08042cb809e1ecc7dd82cb05110cde19b875486730ce4783450183ee206c47a8465103e) (ReplayFast.packedGroup 6 0x2e221fcc8af00420fe45b08b5322a6047475b43f9915e0164284870100420cac50a8b0d16c22cbc5b28b5322a62be43ec87990e6233f475b832724e61d242548b9f12ba26bc11185cb10561632111c87f0602088a02dcb5b16ca581c5b08b530e621f643cc8b9124e639a4101805b0eda3a9c11189890a5d0dc6399816081a326bc068436991524f945e5429d8e5e420c27084ba80b322b402c420b9742308443b41d9948a21f2068cc2101a104f62f784b11f3d03462e58ba110fd01665b088af004211ac5b28a15161a2be45978b1f0cca1e7c10583f92aea17141b4853916b61cdc48f876d184a135c11f829d082a106c20c8a4b148e01645658a2906f20dc455880f906f603440ec813c853b2c3450a95d115620a741c78527078e2b2a29cc021115e11ac5b2820b07f214941b4cb1f165e1e7c2e28b0d2aea2be450a933315c60e141908db306d22d6c48f8dfb17ca299c2f88a4307961d621b4c32106d2086411c93a687f3082c457846b16ca209cb03852515f22c345718385287a36ca105cb1f115e11ac5b28021165e1e7c3328af9161a454c9558b3d07f255d42e2820b16f61e9478e807b0a6b3b44565420b95f22c3450a933315c60e141908d490416417c9d78c2c87f31da40109153104e20b4ab78b3d15f22c3450a8ae3070a0c846a48db30e3a4ebc1fc45258f4a55bc6ef82fb11c10da63d2836900f653d2235c0212a0106b605b81ad19b9116618c94611a923b6c8508c2c88a72b4456f8add1f722b4a224cacb1da2301a202cc350d963ea430f81971cb61cb424c88830efd0086455802086fb0c6c1e88181068108f6ae08af08437105c1e3837d0eb211ac2fe85fb0b76565c6734097926a290a010cb0d047a11244068d69115e114c11e8449101a219c22c809700420dd42ff8a1516922c7c57c811d16b61e5c1e387af1b5e0d0442680ad237e32f40b48219293a2d845f28563123e24cc042893f121625fc202821b060a1182274c0c701f604f2273c6531679137e18e904488b308f42248c070432114c4578cbd15f1114e04b8aca88930084173416982d252a2209c54b092d102620c8fcc880f01fc4168cd2876f1cbc335812b106217241418a31076d10160ee8f8286fb0f1c3ac846b1a923b6c2dd834106fa02bc673401395ea004c5ae43f9820e18721dbc4e70e1a1c2c35783b68773075c38583b7948e275217bc21f1045075e3579046836b18bc27284e9036a075c4364297896e2f5a141c7ed19bd09860ee86af08d108f6455823d115e2d4c04b811d26522b2c57c8b0d004232f410f904d05ce219c5a48a1504c2243c7b7914324f1098604b811d26522b2c57c8b0d004232f41738b491e7a3dba11ec097004222bc5658b0d2652047457c8b5305ce2d2458f866b1ede32f20a3c6ab278d029e59f879d162501c67b38bc2804322ac14b86cb028e23c40538a170ce602e411e8071004244ec4068c4912961c9a11eca170d9611b417b85a10a4a03ac61a4021814e0a5c0a3802100e319cc365861f142e22bc4788b7d12be03ac24c8505186a09844cc4021812e1b2c05386730c3e051c14b80b9142e23c4384913b00a2008424c91150e5a07fc3218071133208f4447889504aa0a0a053c147115e22b414b8097076e20344cc8cbf15962cf457c8b61014e2d6a17bc8f10d9619fc17b43b7812e0ed645788ad167a2d4c08e94f916c10856a7f863e828f051c10a8a16859f29741c79408850f0e741434147828e19fc7d48215812e22bc06282ce83db1d5c7e74147842a0a5c36588af076a1a0451a89b710d6187c07080eb0eb6132c1289077042e0a640a3844903da371a1dac8af012e4b9c5658a15161a4ca45b28b3d163e2ac408e8af90f3e17d46a783c7197a0d7c4548fff0682082432d890714960bfc20c93f0842b085434086cb0a710b3e5658b0d265204741674215915a025c457932904290e2e1c58a5c852f22ac45780971b520a5c0008acb161a2be41e38341018a26da17bc5e320221cb40cb8622852f22bc04b8da9052e285c062800115962c34167d45f15f10a5e45782ce812f22ac04b42799252349471382b4827f2cfc5768ad72ad62d0a04bcb0d115a04fc04b8fad0da6102413c82f7243e0a5c5b983b5280e08641cb856107f20edc20a8b49167a3acc66b43b7942a2d4c57c8b1f167a2d845a4858f0f3a1cc49e443b5915a0ed2154c459142a2d4c5718af9167a2d241908759077217d474584df11520aa448a43b5812e0fe47d686d304f2487c20487d0852f270413cc8ab161a0a5c04b8fad04f21b4c20483f9078a04fc1da88ad1ff22d4c57c8b3d16c20b9c5a487310bea3d1c74588a90a8e0edc3524279961a025c13c8405027e0a5c7d686d307f20f141da8415072a0d2407a4405852e025c7d686d307f20f1409f868d12aa2c341008e59076a2ac457c8b1f167a2d2420c86df1ada019c7bd84dd00090ed655891e508b50a5e04b8407080a0aac13c80971f5a1b4c20483f9078a04fc14b88ad11e2204c2f0914f0c9219cc7998413161a219c1ac8b5315f22c7c59e8b61083610642fa87310fce240c4548329076a1f2c2a7854d1b45104e586845908b60bf40e688a1113a1ca42da86ff269e07240e38778852f09e41ac80971f5a1b4c204856107f20f1409f832b0c4214d410a87b7161a4b9ca8d8f3316ca)))) (q (q (ReplayFast.packedGroup 6 0x23d436583b517b607b43398f3f20ee253c9fd41ed80420ed45ed81ed115a536ca938ead167a2d6c6968d29163d0ed645686cb076a19cca1a43b5876a07b401086cb25a63f543eb821916ca3ab4a7e8b5283db1b2c01088f503da19cc30f859f17b6132c79f85ad929e3faa2cfc6cb0b5a07b601088ad11ea22bc2cf85cb1b5207b457c8b6126ea2b2c7518edb0e7e2b8c29c8b3d1a822ac49ac8421020633dc48580c71f5d07b601086830d0207b47a645cba17e00822dac8ad0fa1167e4568e048b1f2c9c5f28b288b1b1e5c587454f8e76241c0864549a9162d5a293c9070a27043420ec6e32b561c1a086c9451496043477c417d8632276c3548ca9183617bc76d8d491152241c485864b128a2544086890520060dbc0be42d38bde352418c8edb1152306c26385130f3e149c16984170839144e18c8edb1836131c2f78549149e144c3dd8dca8a930c642f780cd174a0d0435883d91859144e4858a4f12661eec82a4491898e306c19a440d898e1034804852f1151000e34886970d2a4f1400186a0854746fc15188a880331aa40e8860d0dbe35b468a8bc700321242224ce2713191036452813d209a402439983c982c21d1c1a143779aee22a21b7c6e113a90d763798c9706ee46ba010c8ab00410c0635a83cb1199038e1ca823901c6240495142d7872a3d020d4cb4315ae2d048358aec82631cdc1ae410b8bde240c0e8860d0952183c60d813d1a0a276c085872f173e22a41948907149633bc171820b04c212da085cb350dbe35b4033901f0262042a068c72f0f3203446c787510fde316a068c4a918f2293c18083c903520342133caf528e22d5a113c6a90f1a089a111c63906dd077e4d785cb0445037e01a8b3c80b3167c133403983ba0f2c22d4021915a008200cc6bb0031008602c80210ff2037c2248039101a016401088af165e2d845a486a90bde183c30680c5094235345ad8be528de04720bec5ef02f9037e02c80210ff2112401c880d00b200844578b2f16c22d245718af90bde1aa41908be516b626c430640b381be0d4a01cc021165e01645a4866116a62d843988b0d142a11242f786a90cbe04f4454860d0c1e12a401c8375159600ac19a83190f1e2b8c0a78b5a807302cc5a48b0d0cc2276c35485ef10ce0cac01c8ff51a361a742a4870480732c7c5a98b49161a219c74586e100722d6c3c781df071e0e1455894d315c5077e0628b1f142a0b5c28981cd03be2ac41d1840c80732c3458f8a1510ce053c3bb8ae3156200e40ef89b313d90b5e0ee818713da118422d89af05ae24ba289c7310e1a42743f289310e9d0cd6289885f0e623bbc53388a9063e31e4308833524b1152e3f2893117910d76454835d216a35242f445498a9a173406b8943136905f6307817d1fcd144e3a485128a8f1f94772874e805750ac5444029805a00a401590cf13c114e663289e08a6b30bc4fc452595fa1984580444985ce01664568021165e17bc4578b610a4a047402c826b97ca2d6a02cc05904d622bc57c8b0d0892149602c89cf04d50bfe25584a3189a290a135cb6100422cbc58682ff16a61cc413586490c9e19a459e8ab1115e2be41cb9329023a2b2c1e38601115106ce0d98b8484d700845978b6116a614945ad88af0a6a1e3c39882ff0a72151c13542ef895231e44858a8f0d6a33dc7f3426b80b2178c17f88f10f6644a4aec889705de373c13588648a8f1cc43eb88cf0e9e0864993453980422cbc2f78b5316b61e3c17f947d072a0afa29acaf90f1e1cc450a9329023a2b2c4548eef0e92217c7818a67148514be18f8c791ded149617f814f00b10e5e5148397141d144e42f8a42898f17bc35a9058859f1f5c61a874f0e9a05ec4f5411786f60b3c62c81171b250bfe4568021115e0bfc457805900422c345978ae316c22be42f7956b16a6301c4e7853488b31c4c5688ad915a62b7455984af0e621e742f786650c221d4419a8bc488772ca43988b2487f32b8c5b095b11595070e57e8b0716062bfc5679581156d016e1c28ae280b30fe445781c300b601640108dd7115a14945978b6116b60474b0443f9915a016402d81c302c622bc01082ff965e2b8c5b08b5b14f22be20b1c6790f46058a170d171087614a20e1c05900b60fe40e18dd72651070e45688af15f200845978b3d0c9e454c5b28b0d142a0fe41ac80590a121c045b082e11a5a2d6c39b879317362f945f5939d2aea0c9c19481c3120e0bfc4f342e1915e008459783f900b601646eb8af9161a047456583c7050e3ad20e1c64f0ada21f40ec85cb20be26bc0e182e1125d0fe602d805907f20004176919887f322b45868701004222bc9998a1516c22d948a98b3d15c62be41908be5275e352438e8db319aa041c485890712b225a41fc8248883b10742a686e913b21a940838cc8883b107428984c685a70c647808d4928c2193c6c284592142041c3ee85491ee21ac483087c70dd2297c169887a8a4f20b47948f5f0a2724cc4838be7020e124c31944bba1fa0b3a258c6790f16058c5b642b388be0acc22d43f985fe5304831942c83b315b40ec405b915a016401088af07f22c345b08b2f16ca2d4c57c87d90e6212c402d811d15964ca41e3927317222e641a0405b86562d4c5b28b610c561424939805b0a2612842dc87ab1c6d12c65b288272c0e11ae27c95111b22) (q (ReplayFast.packedGroup 6 0x8418a88f3015a1ddc27c8c4b182e055c424889f2a22176400b415799023bfc34740ad91562cbc0108043062a1ea4056808311562b2c5a98b61124a2b8a063c0430f5200844798023018e1b2c3398405234217847f540c791562cbc4558b530086055c01083150f52008c0568083018d055e0108101074a119a063d1eb018d03ce215848281bf17bc68886b50d620dfc9a882b70a0d031e2f780c701be03cc55c93b715a103ce2f7879d095e11646a487491836183428186b51a79037e56e85031589031e3988b19095e2722056c3992bfa014464d4083804223cc41e87fd12c901a62868b3e808722ac02140618e5e0c644548edb041e45f433185fd292a241c5298a9306de1a841dd83d1137d010e02180f300d1010e0348b6516a6010c0108fd5043233f4756404380d200841cf8083169201845978043007d0186034808316922d94030806900420e7c90e8bff0b6901860108ae316a61e6450a844d156219bc8458061167a0a3c58f85c903ae22bc57c88ad16c21cc43ec8cfd10fe101c1588b9c80d300840418b49159601a405680c7163e1ec40ab8b2f0bde1aa46888ab1009e046406f4157915a0ab2063cb650042020c5a48acb00d202b4a6d8b5b0f262854226866b0b92194c59e80c71562310408e8157165e17bc35484c7174a349c38682a30dc607820abc8ad1a424e145b040c796ca17245ad8a15004211340eb88ad16c234b45cd82b510fa17147d340ad815a04bc4568b6115962b8c00080690e82020c5b280c706322d2450a8b2f0ff217bc01f86a9019a3b6c6a488a9120e192c0e88512818f22b45b08acb15c60c64000806901062d245b28a15055a2c7c3cf80c716b634b45f294951a5637ec1de85fd2b56155a063cacb01062d245b288ad00d20ab458f8ae306322d8476d866b000228544578af9018e2cf4745835f0bea019c0838f591a921b9c0d640c7815a22b403480c7103502b6558808316922b2c6548b2f15c60c644568b611db619bc0348b65142a0ab458f879f0b92075c0568b5b1a5a2f943a28dfb0bfa33fa056c08316922d944568069159632a459782ad163e17243cf8ae321162cf418c8b611db619bc0008a150ed21e940638d3f109a1d846d784a1015a086428f896d027604cc1de8ef906ca352430e40c780d21e941568b1f01062d245b280210fae20644a789d111c6100c41392272a264e7c6ba81a3238101a6565808316ca00845a98335018e055c3fc88ad16c249cc3ec947d00d204648a983b482af031c19a8b6516a61e64565808316922854010844d115a2d843ec8157163e19ac2e488e319fa01a443f882d043e0884afe83b506062cf45e6897882af056c0df87ab001e01a2063c08316922b2c5588527165e0e34337833516ca2d4c50a8021115e2be408e8cc107320eb4063815700d1149e0418b4915962ac4337833516ca2d4c3cc8a15004217fc4568b6124e61f6442f8cfd00d2087c1da88a709650cd65b28b530f322b2c0418b49142a2b8c00088ad16c249cc3ec86010a4e2cbc3fc9501066a01a4a5087771679149e5a98b610fb253f410f84a10f32217c39883191692285445c85ff0a4e192479e866b0c4a435c58f80c515f21ddc1a08edb07a22d6c20389d28a4f17fc0978a150007181c3ec94fd043e1e6442f873106323b6c75b85f50bfa000c293460195962d4c4568b6116ca1e6404187d929fa087c0008ae316922854558866f0c022cbc7dc9351066a2a24b178a6b1cbd18065588acb16a622b45b08b650f32020c3ec94fd043e49cc42f8ae306322d2450a85ff096719bc3cc8edb00c23adc2fe8787149e249c4c881d70b9212ca2f8c0f920050eb6069874b2091031e5978b53142a51f458f8d071f3502ee2fc80c71ffe0eb405d45e9abd633e22a9c39301221b3c60a84bf2bd639c42a9411982362e8c08c8c3721111736550838d157516fe10f8d1e8b5b2b5c552870f1661167e5a68b191cea41a2280caef15d232bc573428f80423fe4048426b966a17d474d40838042020c3248501115a22bc1478b61165e17bc334864f0cca2ac459e8b1f008a31b408e826a8a03020c324859f165e19a45588665163e008435f88ad0a01167e36588ad01061924a1a454d9d462a6a25ecb2b0cca2c6a147c02111ea1b2c5ed861f1bd6132c2d641ed804232546c8419f965640b433287771635020e0f6859f115a22bc0418b2f16c22be45ad85ef0e6e03cc7518aca81e700841ff8086810700842cf94db0042167c45780f3023a2b2c25e81ed165e2be44568b6116ca1134571816300022c7c3cf8bc50e7a1cfc2638b1f165e28543b487a52446067c4898a4f120e25bc4bf87bb01062a4c0d6836100fe0922041c0830a9a20ac2df87c710f20a3c181419f8b9602b40cf8ab08b970c842f7816b01f6503a25ec0210b3e536c59e88af15f222b45b08b6503da2cbc50a8ae301e600041488aca87830e9425e4291864217bc9d78d49098e51842e58a4f120e1eec7af81ad0dd215343e3828f14e906b652787bb120e242c1908ce712662a4c1e78ef905220f044df81ac8b97041c7d840f38b3e03cc010459f915a07b42e58b2f16ca2d4c5b087310b9a2b2c2f7859e8b9b1f640108fd5043253f22e5cb5316c22b8c0f68b2f115e35bc57c459f9d4622bc57c4131a8c204c21dac7311d46129c57c41ed8042) (ReplayFast.packedGroup 6 0x3bbc10e4083959602b404142cf8f1e2d6a041c00d16ce28545ad8ab10f1e0e343348082856f1cbc2d5428f8cf2178c9dc872d0e363642041d00d1aae3bbc10e88a3114a1cbc02a874301062aa210ed00d1aae4f047a58a42838723dc18a8399013a09fc42182551fba49c2056c00d015a13ac459821d015a13ac45988b10bde051427588b30386001c57741c389d617bc45988b121ce36a40dfc007037d0546475884511621e9c34285e3067a227c44b8c97058e324439140ad801a02b4080cb2d157604740038150815b0404056828f0386193c59e41c3815a04040e1828f907a1ea4a858d7510b5070e11481010a6a070a114c00d16cd070e097886706b504462c088be815b00340808acb015a19940889143032e2c72088c00d0c9e1924087959b289a2ccc3f0804f09ee04445c595a6815b040456580ad038604bc43395fd03d714e41ad41c3801a54dcafe850315c102b60f58041159604040568041117e0f141ee81c3074a148a056c259015a364c45f8c53087a4c7a0f5c00d1596040459d953725b200345a881eb1e262c743ce836883d70034ab98ae1073a44b41854101801a040445984eb03d60876596820f800e2ba20f5c5ef116622c4275814521ce00046d481eb154e2aac4928a9883d717bc0bc8aef037f3adc57941a38d66415a0a2c00d2a6e3a8c57b410182022cba08ec00d165a01048288de915d1044e45a8aee820304040898ef523d62b2c433811d028a27741ad414581a6429208ec00d1dea0512089cacb022604740cbc04121c104760068ae12a6e140a089c00d020211b48f58113023a27d45928b2d161e1e740cacc6f000e2ca40a8c8b515d10476094800d08da00dc08e8aa6806f054402080371556447454f403780820e3445f83e307ca167c01b8e6d1e66020e0418a4282a300340a2caaf023b034c6874113820211b455d8ab9025200345608ac900823c9465740f387e203ca080c14f0ffe2b2c5a98b6122a656c4571408381a60d3453386110c16020a063c00d160608745a840ad91ee0c541cc809d1b25027e18a87a91939020e454914b063a0c7c63c40438cca2c7a011d425008a4d5a010c5fb0bfa241c52989bf06de1a82006c0430046003445580c6801b020c0108043004620343d7906f1b5e23cc45683151c763a040a281bf1896003460b855d1156234c04f87810dae533c42494b9032a320406140838042010c011880d0f5e41bc47983151c760e64af5847f1932305a011c043010602b40808023022608a2011c0210046457c02881ea8227040445688ab03d904060218021015a008c1cc8197115622b45ad8da516a62c7c3c781010226068c597410181062cf42fa8043032e2d6c5b08151023a2f92056c043010602b40df8101045106fe45581be820322ac107400d804223cc080800c841f02b445681ed8bea0fe45a940ad810622ac59e804300420c541cc88ab16a6065c5ad878f11e622b46d281ed07fe33940568dff13ee2cbcaf58c35034638ec3d98b1e83db010c0a88bd483d7008447983ff122237fc4fb846f03de30d48e989fe837f008447983ff073e24446ff89f7115e06f461a81eb00420c5447987b31896003460b90bc834700841ff93f8832f4764010415794c629ac48e415180420e641f9842918d1044e01083ff06d902b6010831511e60ffc88c8091102642f2041c021008623cc18a88ab015a020c40687af115a41bc0638145037e044c04f4145804223cc4068e3b1d95044e02188ab015a020c06387af101a008483788f3062a38ec740877d10921f7c765811302ad031e01088f30f5e22b44068e8112e6031a056c8ab004223cc1ff839f1bfe244445789f7037a30d41a888d3069e08d46e790b302a201141cb81ea8107010c4558021062a23cc04180ad034622b44578da5028a3ab45a48a1515962d4c5588b5b023a2be41c6878f115246fc42f8cc10bfa0184571839903da42f44fd84870fae30d40cb89230e9907b601083c5182e0cfc2b0821f0a1d01863c7885f00c2083c3f18d50828b008418a88f3020219dc1d281bf028a283c0108677028a14dc45788ab11e64ae437e81eb0c7e121c62888d11da5051601088f308fe121460b88d11da63db42be8145113a3fc463a41a3815a010c455802111e6068c08081bf16922d4c58f8b2f26ae07862f78c44837f046400641ad963e197c59741a3815a020c02188ab0042113445c9425034622b46d2809f0fae30d40bd8b61169228545658b53165e2ac45ad838d01a61e3c65b81ad22ea217c1a086031d460fa204fc021062a1ecc4798c4b182e027cb0588d3269e0becaa741ad863e0b3a0d1c083008622ac01088f315962d4c58f8b2f28fa2ac45ad95571f3636041c680d30e5e17cc35381a2815b020c010804311e6008c0d680ad0d9619cc50b93fd0c3e06fc0f68c931dad06fe627898718a106b601081f702020e9433d91251fd23faa056c0430042008c45580ac83470b3ca1b88d2818f008418a88f30da2582c83782fb0bc2305c9b58fea815b2b2c597947d13362ac204ec1ef08661212041c02100860c5447988ab0f52031c056863d19b230ec04e8017104e06940419147039250fa041c7a90042493c00088af1b52020c18a88f3142a2b2c5a98b6115622be43988cc119a61f5c8d0948f290a15f446983c5198d02b606380430f52))) (q (q (ReplayFast.packedGroup 6 0x12a069c00d020200ac01b80d3158200345a8925d167e3c9c063958881a70474015803700861acc6978a0d168a198401f80d306b50476006802b006e010c08e837500020e3455795fd225a051208ec00d005600dca8c8b4716c62844021804b9dde19842f786a9007e131c248813d03a22e943068463173212a48f1901312160f3c4a889ab1aa5010e0068ac9157e1e6c5634037823a00dc021804b1581010e01580370086065427581a10d663d0c6978b08834300342f78b590e5e020a0cacacb04522d945c68b0c808700dc015804309d60e2c0ca800d0bde54645b18b0b229a1034332944d0eea2c72021c02b006e010c1148195801a06545c68ee31a5d06567a18b0880870034564802b220e2b1a01bc037008600340898b508087003401b85ef11de13ac015819500860dec000838d116222cc21a8da50a9a07dcad4923909020c3c64b95e30822067e0d08860802722cc0094195806e010c056c37b1c320002021c037116622c4275802b0086017e35992d680870034a8c953700be2d7a01bcb53015a00dc565802b066a010c000838d02af0db455840ad805600dc56580ad00862d4a056cacb00020e34558868503ee04642e88c77009e407459e80f9018a17b432790d50c22135c250853d0bae177400b8fc300ee0674633404396da08a40df86690c9e2ac41708b3c806f2d4c0218acb005602b400084a702ae390cafe91eb006d055ea8d8145000e405ca468336828b0034a8d810f163a3c4c5b192d906723c341b490090fda1fbc1b840ad8056010ca8d8acb045206fc88384bc8087029c0218b52814f44b400040438056010c05382290d6634bc0cf40a7801a010c015944d220e10fa021cacb0056010c11484b1037d010e0158043045206fc80694c90f320654ab98b38808700ac11481bf000e1e642538af480570034080800d008602b49ab88670056029c5008b5115820e341ad40a7808600ac1ba8001015a0e740a2809f2aae0e349ab83351aae001c12580a70d7a064c3a18d0715ce310454f40a7954a3104576409f813e029c0284145801a00ac02180ad00020dd41ce838d155e029c0068b590e5e2c741c68aaf168e284419a87911882087c1968af702ae22a2053c2591b2610cc629402b801a010c0158b5124ba2cfc0a28ac08057010c0569357073a09c445885ef00562af4199402b805606fc053879d0d7a35c457d402b801a284458e8f13168e2c2c3ce802b1dde341c7868e9d06d22294399904d02c109c602180ad26ae0e7411481bf0f3a2c7a0dfd00d032a00a41854195914a0ed2056c00d015a2aec5968de9041d02b6056804306ea06fc560838d0f660c54553819516a623b4108c57f042106fe0068043015a0dd4000837b073a0e343d98315037e22c447684352aba29841e291731c3a2abc4868aaa837f010c056837500020e74896838d04522d245ad8ab103261cbc4468f0a83271af419782ea815b02b408ecabb023a22c459740ad801a010c1ce80ad16a2497459f81459e4e2bbc063c8b51cd902b60068043073a031c05686610a4a3d0c5a340ad801a010c063839d015a22c42f782712a6e0c7445440ad8086031c1ce8145045240340568193076a0c2c3c78b4120662c120a2c00d0086031c1ce822924a240340208ef5028a0ed467a8aff262a35c20a2cef50a6a2294607830a818f0034021839d028a06fc3308b4716821e3c39787f9116222cc02080c72acd06fe0df88b10bde0cce6d288a911620c764598332837f08a480680ad03260ed4167830a815b00346ab900d114a229c18e831f015a31e43c7930b0c1905160218145284a450c5b5414580860e741d688b1116617bc19981bf02890cce006831b27da2bdc01f8041066622fa1d6c39d075a08a48068bc5076b228c39a873300aa0f221d6c043073a229c18d8319063a0c7c1d6900d1aae31e430686110d7a4d845d88f1124c10eb60068af7094e2b821cec51d15950e5e47b81f7246e14a21bfc3151bca23dc1cc809d04fe095465c8d9485970cb43a84195862a0e9416540ad9dde22a48068d570a5d010e0568043032a2c921b6c11b186e14a20cac00d13ea2aec5968b270f1e06521a6c063148626d452785cf094a136c28a421d91662bba063c74d07a618246b040438086031c089c6b3116239b2063c00d008622c40568da50bde13ac041cea31b55017e00685ef1152124418c8669289a2b848b68aae8087010c5a9404b801a2d440038113018d010e4338701015a2b2c041955700be012c39783352aae092c1a6804304390d366ab8eef201200041c68d0721e62a7a025ca05162e1994257804b11461cd43998f0d27ce40340b0405f801a555c380886714222c747898b590e5e012e3328cfb043e08841b488a71a0e299c02f891b135e2424857818b194a012a19ad557021e0cd41a6872f2aae355c125821d201217b46838b10869b2cd45028b170bda12bc6ab8d051e1a1b14066836915163ae219ac00d25b22c747898b590e5e0da2041c0ad059e02b45658083066a08a41a682e196b61cbc50a80071dde4f048068d5715f2290c53388a906320b8457143359596020c1a686850bc602b411483350f161e3c027853110ba15142d98e8509de134c6f28c8d0b0a2c14392889b07ba0734aa9434d87164eec2988a951f6a571a19aca1516b62cf4397864f0617) (ReplayFast.packedGroup 6 0x18600681e31162219c397878f09d600c4001824b05662d1c5af808310be229c0308b0b02ca0f6c0ee8563067e118410f830b06090596006878f0e5e22c40418b5f10be36ac3c783c7197a158c10f80210f0e198c3f1892680c30034015803103c613ac3c788b10006092c159872f010617d459d8b4711662bdc030817b0d5e0f44660837d02ca063455780c520ea3db42c186d880c3003401881e309d61e3c458800304960acc39780830bea2cec4598af711da17ec2fe88a716be2d1c0308ae1086a109c52d86f908b90ace0208ccb18de2d0a0f1c03104522b2c0f18b48851f22a45f5892109bd091671382451cd1078e00680071b2e3dd466541b998822ac2018c1e3000600c427581b9051e22cc3c7800704962bd43c781c2851f003401881e30056000c27581b90f1e088414786ef116219cc31f9605128d0a3e006872f1abd08860068db883c700c44588221051e01040f1428f801a088401888eb116200ac00184eb03721e3c5af8b0b051e1bbc33988b30c7e2bdc18d83c70ce60d0406290270c4a24ec36484a109320c4472e84cf0fae44a2147c00d0e5e0c0a110c03111d622c4015800309d606e414780411b5a088433988b305863214397878f000e347c8df88a9049645d48be8ae7043e17f42509085149e187c52186a707ca230a110cdad1162010443381b90e5e1e3c380800704962f248ba8221115217d459b8b1115d60ce419b8aa28443087c11088b100820c7c19888c30b361ae45218a4f00e222cc573428f806200ac00184eb03721cbc3c7800d1b5a2c744588b5f142223ac04188a70bea17f42fd891f16762f7445982c301f22bdc5708d8521720d920dcc00d16b2001c4598af08063000c114803116da2b2c12581b916ca070e397900d0fd634bcae48c71117e4f1410f818b0a1d06e65b6824b18de001c7fd8af880630034114803115962c340038d97150104760dc82b280632b2c18e832f045200ac50a872f0f1e001c57c833715620e7459e8673051e047458f90850ce200c433e834c80632ac47128031063208640e18ae2869b1cbc4338701124e0da480488a9063e137c1a684a509b6104a1b4c8a706d10e76397878f062a23dc2fa865d115240245f58d4f06322b8c5f0839909c2027458f88431bc90dc61eb8628823b19cc71686cd03ea0fc408e913e86d316fc3c343398f1e2f2410f866310be42143388339063e0cc41a686b911850cde47b833686732f94712850e849b19cc64a824c866f3d445fd918086671a9c858432f8452000c18e878f04962b2c6378b60863b000c5ad428f91ee0a3c8c4962086171e1c4be42d9801a17d45a38d39155d087645981be81e7439c08f80298f522114b008315113e33647ee4003800603cc275800d00272d44003821c800703cc27580130f3200a400180070615000e00680130f3200a407984eb005617fc16c8b47116200343cc886724ea54dc5af924d0e9e020c42f821f114e17d42598b3b155e1ddcafe8b1d15c219ac00142d980261e64014886701e613ac015844311620034380953716be1d3c42f8219043e020c45385f50bf61e1c59d8ea90dde2f7419a863f163a0a0c4938dab001a13fc54783d119820efc557828b10c61deca1c4083801a020a009c32f05b203cc275802b063a0ccca8d8335167217d44588012866b1bbc6c5433381e60b6418e879d116222cc0208ea5117e36b498f432f85b203cc4588041199622cc979432d867a58048bb8858863b13ac0038029061731bc45882eb91662bca16cc00d01e613ac0158b63108a22c4a9b958d0f520b64175879d163a2edc181cb3b0bea020a175c00d05d622c45af874d0e9e217c10f8dab001a2d8c4228a111d4617d43c38b3b12fa2edc55e8b1d161612b41e3892706fa0292175c00d168e00346d5800d16c61f5c1708b0b11622d7c3f2958d14220c6c75183c71db617d43288b3b15c209648fd42e1908a23b44b242d9801a22c4a9b88b315ee3af40d8c00d0e02211459d8ea9151a28dc5ee908d29f503ce0068769159603cc5b38b53171a1e643f58d2f161a001c83e88bf15f20f94170856b0ade4f147e9887f0eaa229416c90bb094e0c0c571897906c21b0c49b81b108490b860068b67000e2be483e8a150f3231bc5c68b0d0fd61da42538ae306320b2e165900f10ed0b2e49589c31c4e2e742c9883a84e31fc435b88bc849b364431f41ed8f0e22a20dfc00715e9068633981a0829f27cc0c3896c81e72d4c0068b6716ca1ffc02080f3001a142a079c00d15961ffc5b08a1516ce00ac0a78b3d01e606fc58f414f8ffe053c0f641bf8f3a31ba0d0c7a9215a20f4779950b1aea47046c8911b0c8106563eb80411cfa20f42bb8ebf0efd06463d487d7008220f489840f38f5219fc2f19159224603cc235418399962cfa0a2c0071b2d047647b93cb1b2103ce5f7911b1091034e0fa80f280871a543e440378bc61e9c44b402b801a00ac01b8591001a00ac0698037008628045a8925d167e2b045a78b4b0cc223146ab8ba51182235c22b8927009717bc15140438056034c01b8043009617bc3598b6d2012092c80688bd08c61fac5a24101801a060a025c00d005600dc02180d316da28445a38b6316b209343978b1d01ce012c1ba8001071a2abc08c819125b2528480488a9063e31e4165404b801a2d1c5b18a1116da)) (q (ReplayFast.packedGroup 6 0x20f409084ff0af6191c06087df1df6374c10c83c30a1a0f144dc4121a2360484061c4ad018503de21e8dde80e71e849cf8d750242446c06180f700e613346a643898026032c006830d07e215cc14783888ae7034c00943f18f4230ec0928673215a034c04986f10172207c3208051074e08b488d43378f423bec2b9913e861b004c065800d010a034c1478229061a2b2a147c0930f4230ec40f40d38f4230ec06940858f4230ec04280d399b2005a042c67311ee1e840f786f10e4e19048a88573038a51d2006c01301a6003419b822915961d044338b5b142a2c3459e8b1f07ba17d43cb84e10cb2230445f86b70d722f8c65586eb07e224cc5258085125e291c4e18e0d1f1e0a3a1f8c3dd0ac60b8c7c78d3a866f034c1f8425b866e2c32006c0d30196004c00686f104522b2c58683dd11821a9c3598b2f0ce6096c2da400d81a6032c009822915962c341ee83f111821a9c3598b2f0ce600342dac623095b031425643f184522b2c58680cb0026204419bcf43165d0c4e332835a81cb1ebc46088bf0d4e1f5c60686230c3e36bc07283f0846f03ac36486cd1fc1034e0b780cb00262b2c0698a9704520cdc11b8312866f08a44088313965e1acc2819480861b2cbc0d18ab081a7004c065816f061a2b2c11480d3165e1acc2f78d110a062ac211bc8f7085a22d418a9181046e1b340fa93f7062508de216813700ee08dc4d34313862a1ebc21688f7002e3f842ed8e3d239d034e33988f70f5e0cdc18a831318e6303431180d30a0a4812186c30d0cf2204447b842d062a37942da81f52b76034a304c1ef11ee178c37886790e550c4e8a883130d9a04dc42688a11c761c44282908e8c0b2bc43cb8ae68ab72f94197400d8ce6187c2658c0d204e096c376800d18a2156c3024457800e27a457493ab08ad18163fd88430faa460c9764389871208a2301c5d7045105ce073817315d10c3633c85e311ee410439181f51b2204dc1868ab48c03095ca6a450391ee10b48c08f5082df1814114408b81160cba075c17f23fe1ebc6d740cb9692032c075822881972d2411480130196219c0b78503165e4e445658cb315f2129c65481ea8a072dac9ab8c6d284905be00980cb0f42336c0928fe1013e2b2c3ff8ae3000e2be48c08ccb0fae21346d780e511b205bc20a8a190185115e35985ef1a220d6a065c0cb00261d045ad8b2f04522d2450a939115961fe45d28d570a06230415d84570c022d840258c228c03219c3db8d3b0ae232b2107c20f060503ae0758aca8be71cdc00d82c1834e332a0afc0e524d5032e565822901962d24075c83f1619032e565822902be175c06580eb116a31945ad8b4916c22c7c59e8ae30e6e1e5c27087530632525448f87730bf217dc1218c011476241c52b8dda81d7032c009815f0bae22d416084cb01d639646328b5b16922d8458f8ae31c561e5c18c85bda92a247c66586ad083a1952075c3a50cee3f8407581f11eda16f43538d308583004c3d78b490a321d7a065c01302be1ebc28484c921ea3d847ef800f18ca2d6c5a48ab116c22cf45718d410e6e040c065831906ca22a49d782430bf23ce20afc0130bae0b0445a80e1001e3a347998b4916c20b4459e40e188520e643d7815f1b5e21349d080e101861d7c0b783f189963f82160c42907321ebc6208d5d17ee298445a884d058204dc1f8935d1be60f0a2ebc00715f1169647586730dde28748478edf0b4a03c22e8c8eb086a2e544258c628b9f3f746fb424d849a10a411984fb265502fe1e180bf204d08ce5e88c9529ad003600682328ad300342b44281801a0a020cdc00d0335171600688b68b7f003436c45b5801a1b6a2d9c00d2875167e0068ea08b3700343184593801a3df2146c00d051916460068dcc8adf0034827456b801a50522aec00d1389155e006893c84830034120404d801a01322a6c00d144d14de00688fa8a6b00345b4452f801a3bc2294c00d1d8107e600681f88a4f00349c64455801a1152292c00d22c5145600696148a270034b0244d1801a1342287c00d22b914360068d188a170034a224011801a0042281c00d1b1113be006920c89b7003440544b3801a3b8a258c00d1bc512b60068cce892300347894487801a4b62241c00d219512060068e9288db00347ba4463801a4e0a22cc00d184d104e006955e88230034a9b440f801a552a206c00d2b21102e0068e10880f0034ac44405801a497a201c00d2a1d0ffe006951887f300345dc43f3801a53121f4c00d28090f96006944c87c70034a2c43db801a502a1e9c00d27510f4600692ea8793003492a43bb801a49321dac00d26610eb60069274873b00349494369801a49ea1a6c00d248d0ce60068db086630034812432f801a2d7a18fc00d11f10c7600688fc86230034570430b801a2b22182c00d155d0c0e0068b2c85ef00345b142c3801a2d62159c00d168d087e0068b1c83c7003420841dd801a102a0c6c00d081d060e0068b5081cf003457b40618fee1fd2018c00d03062d42009c00d00c200c40098ac080c32d4c018c00d000600c40f1806116b2185c5a04061801a078c2758031000600ac2ff8061031a2d1c458800d0f1e2d8c073824b0e5e49d4b02924d16be50cc5c888e305ed070e0068daa831b1e3c001803100c2092c0f184eb031a070c5a2418d8d5a37d40b2c8b325f5) (ReplayFast.packedGroup 6 0x3ae00680131166147498f80eb21ce36a445f95071ca503ae00688b3263e03ac07b40dd908a23ac2f180dd067a578a075c00d1166077447588b101d6004a078c085001a147445880f104b5047e3cb875281e303c4039800d11664c7c07bd0a7018103c603e800d0a3a01cc0428013102203c443388b101ee05c445981a52a1903de1ac88b3263e4b9c0038af115ca2bcc5738aeb1536181439b85630e2e17d487640f180fa004c00688eb00e622c445981dd01d705fc075823122a10216006807d00e6004c459808501e221147918a8d047e148419c40f1801a147404288b1065e0b0c39b81eb001a01f447588b30dde01cc00988110ce6169431f9443046e03c2042c00d00fa22cc039851d0026021442287a11e4630ec5468a91038a2f7408f4085801a01f447588b30dde01cc28e808501ee510c08f800d0dde004c408960281ef0034459851d01ee047e003817281ef003400988110b490216006807d11d622cc039931f0dde1474009916d1b52021443384570f5a4ee463d856903e60cfc10c80d2810b003437788eb116645b4a21867b263e004c408863f0a0a314408f8a3520ea1a9c0628c1d252901f6039800d002601f4422958f09ae021487c855c810b004c006807d1e4608fc3d0884500e614745168c3b273e03dc04282b3060a32a41818cdb1d9622cc798833900ee312412f815e81ef004c03e800d145a2114ac787a100e614744588741010a277c19782b3043e19ac0bd831101ee0c0c01f80cd02f905ee4598c1901ce3b7c65e821900f503de009800d011719dc23b807880fb003428e88b100fa05ec12d407d80e6003428e88b10026219c03e808b0a160b0c07b8304841f28cc3b940f7865e1cdc04185ef0606229c15989df1166039c20183c71e0a32f420c834108c224c406289a1043e1e5c48f892f05e501f603e8073001a147445880130116277c188832f05660b0c39b80f703d70c0c2f7808281ef0c64458832f17a617fc87a821f0cd6086c0e140d3826e38bc03b408b801a01cc87c407d801a01cc28e88b1002622cc08d808513be0cbc16180e7078e1cdc18d8083068217bc06283030cee268403e4085a1f2003203ece89123101ce039800d11da147403e8085093a022c01482c2811717d411080d2810b01f400688ed005203dc03e80730116003428e88b100261ebc4598da9041e02140d28e3903d5083e18a95c7074a0abc8d640f780fa004c40880730116003428e88b101ee05c445981a503eb001c57841a59b522f942fa80c282e32d5459b8add1632264c55540f7862a1ebc476817f042101f6039808b001a14744588013001e03dc8a9807d093a0c0c188832f05660c6436f8be5058621145f4958e81ef01cc006801300fa12742fa80f70586049429440f7801a14740458311063201cc24e85f501a722c42ad407d801a22c428e807302e222cc006407380e6003428e88b100fa034c07b81a481a70034009960101a507ae578873703d503de006807d0dde514c07b80730116147464288b3116202140fa8e3915e107d639b800703d72f14574408595e62ca473a8d1c80fb01cc006851d1162021403e81a586060cbc16185ef047902165168abc80fb003428e88b300e6083c006851d116601cc0458867025e001cab381eb15d101ce0428013001a3f7c04588ed0a3a22c40398bd306220cbc10f8abd0f5e0c541618737010617f403e86f711ba36da03ec79711da514c0bc8415235a237c03e8cc482f3296c4728017104e06944494085802600347ef88ed0dde021433994530c7e03dc078884b18e61b3409b85b681ef272c6cf407380260034039851c8117004c04587a1249d022e00680f7045a454c45888b30a3a05e4161808b01cd05e68a988b1116607d414782d106360c340bc858e861b2aa45f28aaa85a32ba486d8a9a851f39341cd81f70cda325a116c0f7001a22cc28e88210ba2083c181830519520aca107c007076a2ba482b8a9a81ef004c006851d01ee08b4458820f04b70b0c24e832f0bea08f639b8082845b004c00688452add083e00685d10026003428e80f703eb22c40bdc8b302e3001c2288aed15e62bac36f82d082df001c09cc23d15d903de4768435203603dc52d88b100e60b0c197873708ba109c37c40f7941227ba039c8b300e61f5c065d051147901ce476886e801b003407b8073001a08a45658b2f0d6652040b780130a06032a090c25916f637546cc837881ef08a412d8aca8183083c55d409f8d664ad2006c0c1013e004c0068cdb00e6032c3a08fe102f61b34075853904522b2c5868b3d15c61ffc6b883dd0bea0c645b086b7117e352472987e90a0d030e0038aea8183004c039800d01960304061843d012a049466d87a11fc230fc12c8d030d9a07a41bc81c70271030e009800d109255ba060c013001a0494039809f0f4230fc4238d030fae2b2ca8b8228813f004c065809f152e05ba04fc013001a049403980cb0182212447b8cdb0f42027c18a8fe112ca227c36681f50bb6005c37f8257227e4f3c0a98627140610546a040c190921e843bf80c10b621bfa060c68103ee23dc922960d066e176c2d1947480e7004c065800d061a0fc42b9828f0f421bc45c48051071203dc1d3822d00e61fec09b880f0182221409082890eba127a060c171273e446c061407380a203dc1d3822d00e6))))) (q (q (q (ReplayFast.packedGroup 6 0x59e0b280090f2600340038aef202e0ada0b0c36d0b3d03663978782801300240bd40818bea020437581091a6e18dc32c8492801300240be40cb93e625d445f4009819605cc009816500de1e4c83e82711c5206946048a43124e06644d481cd0bea4e7426f82a317ca059c0048c09124e137c48b89411256258c523898b07521d04226822502c2045c1a18de9015e356406c8ad11d0e2a620e6d07d0f2609c47148c09124e2b5418c8dfb0f0e2f945d340d981b2400c212419982ca05cc4598198834b22cc0d28b3c82cf17d404086eb02ce3d5a0d2ce2920fa1e4c1388013116628544958963124e17d43a08199273a137c1518009044a045c1a18ab1015e12e46ac8b1e833322d4a3f419398be27e20b0c92b124e258c26f8cf50e76058411283428197032c0bec17311662d6a065c06f02e605f40b28e2920fa09c445980130e82003450a8ae3124e0c648df81991562064c00f8b2f163e199406541938cf60ba40c941998632291c3c9810d022d064e33988530bfe1d0409781f702fe38c420a8a1515c624ac48b831912c625041b080d904860626112896c82ff19cc0fb83a528ae0c220bec17311662d6c0b9806f02ca41f46208429265632541268233091236446f484fb11ae355c31f86491e66249c26f80ca82e705cc0bdc1cf159505ce0b98013001a175c458800717da4b5c15686b3018105ce0b2817303ea36a4226800d0f2609c4711800720fa11445668af911623a44a4a87db105220720b9c16500de07d4226800d0f2609c4003907d1c52114457c88ef116210d437788e51d22209c8de8fa7173505c633f8852803f0e940fb801e82cb003456381bf02bf22cc5b2401f8f62007c25a407f8c922ab4816867110a62c6a037c0e1061605941888319001a0b0c17b806f0ad60c141c680130f260acc22680651952422c8df8303093a01fc0b882b50b9234d410f414f883a1b8c0ea815e80ff12741c682f705861e4c5e9807f0a66075c0ed814f0dc61b842e484e9147e12dc107407f86321d041c682f705861e4c5e9807f02e237ec08b85bb0ada381c81541179256249c4b1811682e322c4289416f9162096a0b2c0e100de15ac1858305071a004c159806519520c0c0b2849d04b61b7c2fa946308f60f420b2c0e1061601bc182838d00260acc00682c305ee15ac0328ca906060e6421a8793089a357445984890986039c18d8cc102de059415383cf1b36331c10c876728c627420b7c5c70d561c340e684b10ada21d417e87d708fa2a14a184165856615ac1828ca9060601fc3a0879317a6291c495892712f6258c67781650d4e074452590c7022d05963a08305071a1e4c1598f770c4e087c06283ef0686431c112407f97a601fc37181d51942057e32b86a71eee087a0adc8b30201045e11295bd121504361218dfb06ca03fc67740e180ca028407080071499038603280e11166003405086ad117a1f6c078c8b11d210386032800d168a1ab40b240b791620cba05ac00d043901be22680e100020194050806f062222cc0068013056603c417b82c3063246fc5e9812f016a039c31580b7060617bc3548ba51152074420e854e816f003400982b301e20c6417b8bd3025e19dc429821f0a1e02dc69381d10e1a107436e837d0c8217c449440b78cee0c643a086a71c421aac7b680b7018a08041a0896d079e141a078c6490cc219ac1818853043d01be03288b300dd032e3598ba5009502de8e88f6c80df019405080e1025e003405a806f15da1c0c5a2406f8c5636a40508001001a1ab407885390196001c714806f25f638245668af1083a07443f891bf00c6291c4d68a4b021a154480185fd016e1a8a078c6ad0142004c32486610cd654ac42980c081c301940508821116602d605a82b30586039c24e831b0dbe17d445490e30e5e087c0c1864b1d0e0c0a05ac00d016a05bc19d87b1009e3a1c0608007006a2baa05ac00700fb2bbca6e8aec80cb0404006c00d00fa000408b806480fb019400691d90001019600680650a3a0e2c03e8065001a1744000407d801a0dd403e8065001a00041bd88ed086a22cc18a955d090a0d340cc8fe080fb00341ba8065001a000421a88ed116222cc28e837b071a0c54aae83c5069a104c0398305155624345534073862a23b44108e4d0afe4d5437d4065959601f4006838d07160194554800d0716019447b831500020dec039842d0b3e10a41a24073801a0e341c58065154e1e3c1c689dd060a167c637807280cb23dc18a800d0002571c7a881f72bd602d42ed87af00561a04add872d00ca49c203ecacb001a0e34558800d000201f41ba80f101c2056c1148b5b16922cbc8a98b6103262f920adc8b50c050386070860281e300341c6807d06ea0004015815b01e20c145548aa70e5e1e3c2d58bcf0b3d056e5ad8b4909ce2c7a078c7b302b501f6565800d06f601f407888f700020e5c18a809d10ce0e3418289dd02be03ac0b885cd02e647ac1ad41738bc619e4b10808506fe1d7446d41718f5e20440c481fe82bf003403e80f100020dec1cb802b049a167a078c4bb000101f6565800d00fa36fa075c25128f1021627884f52bd64caa03ecacb001a00041ba8c410c0501ce45a8aaa801b01cc006801300fa02140788f23047e03ac0af90e70815057e006807300fa03c407588b300263c8c11f91f50671) (q (ReplayFast.packedGroup 6 0x277c3a0876901ce15bc19c83c705b632f2032c0010716003400382f70026007c092821f0f3e277c5e98065093a196411488b30bea039c1e3831b081232f40b48ebb0412020419793af0142372c52589071ffe47d418240a184121f7415c87bf151e0efa040c007116208a2032c01f00bf08a42908dde800f01941ee800d000e22cc02f88be800f02040328007269a2be44588af28103003405a8b6480cb00040038ae50002235200fc01f000202bc5b780a10586003417b8081060617bc03281cf06220c648df88a901861cec18c879317a627cc3ac8341019a241c51f8cef2b49020600080af16de004c00f81cf001a02045e982c305ee0c4418c80bb093a096c0b2946308f6087a061c3c70385000e35b86b914862a3c00140af803e003405780c305860bdc18187930bde22c4161801f039e0034289846308b21dac04140c3803e073c03283dd015e22cc07b40af80ca000400f81cf0716004c1ac800d116602ec04082c305ee039c24e8793078e0c6c2fa834104b622a4a31901302d2102410c87670942132410f85270cb2356428d8be3015e04cc5ec40818176007c0e788b300ca02040fa801f039e0f74000838b00261e4c13888c10d72001c4ce88bf20fa0fac5758019124e17d49ce84df2a420a8c06280af0b821bd205dc01f0002073c1c580131166019400680a105860bdc0738793078e0c6c1a080c51342087c05d80c18dde02fe339863f09ae22c423140bb8586019400f800d05ee1e4c5e982b3015b22c4289812a8143020400f81cf00ca22cc006934d01e1020600f80b5039d019600f8001190e073a00fc00d000208a4565801f1619017e45a929e803f2e2c0a2929e803311cc38f8185148d002e31f84d708c500265f8802a800724d499040018012000405680090006000445980a1116200340058bd305ee0cbc073801f093a006418183e50522536c18840198016007c24e80090006006400088b1065e028447782211d761cfc39e88b301ce2f4c3b4847729b6325c1888065060a0e742058103084202ec30e401f8016002400c800111620cbc0508221001a1bbc5c4802b06062f1439f8bd300061d0400f94db060a037c188400b800222cc458800b001a017c060400b8002028400c80091166000c092800b001a00ac06185f50e8223bc458847729b6325c64280650a72001c454907d1c524b5c54d82eb0e7a1cfc35b811680cb583423287de805723bc3778673146e18fc9368017177a5142005c00d037d000611480090016000456584a70bad009645a859a80172b2c0158009000600940068b651562285459e865d000e41f457c84a700162b8c18c81031c4a3be46a7827106be11d2015cacb00120094001801903ee0f04015800d0ed22d9450a8b1f15c62cf43cf83190cb2388c003907d0bea09c41af8ebb0196291c0318a43133e26b44a680811496389c8018e07020e21dc8de816d11761254351402b8f4a003425382592ade05245bd8c531d8653cc24c8825002e11541a68c66804b00941bd8001001200644c7802b146e17a2012cacb00320034032802501c22ac40d18b2f0ce60024001800b000e2be41748a370f4a22d42f38b611be200640048673146e10ac81880bf05e2005a070cacb001200640018c6d004a019450a8b1f15c60c641388e23000e41f457c8063122e26b44a980e1165e17bc35986650c1a328c307848f035e165c28840e1946e10ac0b3408b8cf60e0440f40658012263c0014025801a2d9200cc009089a0034070830b05660bdc00c80010622000c18c8741004a003c24e86df0bea22a43258e1f21161b9c1818125043e143c3cf86571eb613740538928804b019400480190002000c070830b0622003417b82b3004a15ac1828ca90606049410f850f063232a41818125043e1e7c053814f0c562f4c3b4808b0dc224cc5fa8be709da05cc09a813b0d8625b4101824882e71b8418c879f014e1c3427483bd0d261aac45483b9056a11243e087b91a923372045c3190606049410f879f014e075c767808b0cad029e713906481170c0c092821f17a6113404588b1065e20ac15a827481171d044998a4b132a291c6ee82b5026a209ca1e86c2804b0194070830b00320c4418c80090002000c00682f705662f4c226812f18da087c335850f0f3e022c18186a90f1a131c0e8870d083a09e200cc00d01c20bdc159830b001200642b58305071a000c6548303024a087c287879f131e127434686df19ae345432b81350d4e3fbc28f4019801203841598019043e19ac03284351042127466b80f90049006600480a70012003407082f705661da400187411e220494007849d0606121c00c406f99963f1445e401d8376007200fc00d03ee19ec00f8e30801301bc004816f916608a2037c0090616039c18d817302de003400482f705861e4c03786ef11620cbc2318be509ae17bc31f8673060505ce004822882cf19ec174817e803f05c400f4165a37e14fa06cc8b10a910026037800d00120dec00080d915860e3455481f716b623bc4588435194e22cc4a49239061e325caf1819f03c5036606c817a82c329fc34f816b149d03660b28009000201bc1c6816102ce22cc5588b3d0bea03645a984b9163e356407c8bd081b31e4c06c4167916606e20b0c009000201bc0b08167000201bc00680070b3e2be425c88b117d9) (ReplayFast.packedGroup 6 0x22c46d281691792086413f823f0ede209c3b881672906514c54686dd22a6408c5c08b7082d32bbc56c912b1649059e000877104c505860008315073e07dcae389a30a450576009800d028b22c401ec04100dd004e00688b1028a2d2c6d2800d11622d5457888ed01ca2b6c19088a9199a17d45a08b35007a004a0abc001074200420a0c00111da10d453e8c470282048c52d8d94829f0f5c461414d951a310c57586dd0e1d00ce0198fef25c9052e5688b11019a2a7a0a4d07f1f7d051600688b100820514aab878f1b5a00c20a2c001000e0c541cf800d01ca23b422688b11b4a010445e86a70d5a1adc35c824b117e0f14af0847f037a105421b91ad0b16041c1ea892712c205140a48719192e46e43918a4100663efc190855920fe2f24599414984962cfc0d4828515ad051688c800082771ecc63f4107800e2bbc9f583e681cb0004623843521ba23b489e893900e602440a580ce801b08a4083800d01ca285457c8b0d02022d945438c1d15c61a9c3598b2f21fe1f5c0008e6b0472375ca3787670c3614da072c001020e00345ad8af9161a0f3409a8ae3064227c45b08737214e2cbc6358ab1200e3aec5a48b3d0ce6039209acf1f000104ce59386691551048620d90ee822f3c7400040ab81560002083c229001a2d6c50a8af9020e04045b282711f26045c3db8121165e1acc2f78c29214e3e544d483c5124e04ac5718321237e22a4025873b02d605842cb919e8257000435990cd018a4294644866902ae2cf2090c061022d03c600083931cfe03c44b5411796b62d9494f8b611a5a22f445f94ed1cc61cdc1d786951151041e00088e7001903de6778c5681eb00048ce808681e3132c40280df9ac60002041c00107fa5222030ccb1000100361148083001a2d6c50a8b3d15f22d4c586872f0f1e0f3460e93c51cce43fc48693eb01be454c59789030c9e1b1c5f58061148626f44908b9e81bf2d4c0418b5b0f1e1cbc9f58af9161a0f344868e67183a4f140068b3d142a037c02985f517c61ae44e188a91206248452180e18652293a06fc001167a196432e8b1f134a2ac2041c08304510336190865d020622a42fc85f71752419c8018423048628cc539876d1bb220cc02c408396a6020c0068b5b167a2be457180cb8e5e0c8475d40bb800219fc71a408396a62d6c0038af9001a1cbc3c7824b27d62cf40419153165e240c45493c11f2a193c19480a102b9020e000800d167a1e3c125872f0726443c5b080bb01062d94061c7eb18e2430c45f408380020e4c73f88f71eca38b418a809d010502ee5a4803fa6e60b02006cb53007e00345ad8b2f15f21c5457140b5800e429c22090a4807f08a401f800d165e2be48978b0c807f2d4c01f8b5a815f2db4aab8c950c1239ba050c6690bde1acc85289030192430201fc001072600fc006872f0f1e092c9f58b2f15f243843f58b65072e17bc3598ab1120622a419490c0811700047b288f7072602743eb80410107210c44e403f8452007c006824b16b62cbc0808b4915f22d4c3fc84d110ce1cbc9f585ef007e0d6c48182230c19020647b80010ce640d405c80812bd610c43768c73251a3b5c364822f24cd02060008f65072619cc81a93bd2bca01d40678ed716ee3642006c00d0451017e0008235045645441b9401380020c5452c839f0ce64f8c6ff89390bc21b24067834b03de31cc9388d9504fd003600f800700be00343398af904962d6c5718b5306421cbc8df93eb00ca2d94009933314da2c3417a8243079a3074874800280cb34bc3f583328027000452c83150025017e000800d0ce62be481a80b9072a017c032878b16da555c15585e30b4208d45fc80171416093c0464065800e2d6c5a9872f27d62c341e68c1d0d4e1ae435b861f09421d4462d832712060814af9405f80020e5433980b9192a02446c880170d9203d431f85d309f64e0436740138026187c3539151117a39b41fd87d70e424f6a009c0010f1e0c541cf872f094245d43a887d700820864b10827f1f1208fca0f814d24850036114800d15f2004c00fc2cf16a5004e5a9824b05ba0f541eb8b5b15c604045a4872f0642219c9b98ccd048a22a4493892b0f0e270c2ce400d8452004c000800d2aae0e5416e83c506a22c34367805f0082007c018405f8002024425f84012bd6305200fc001221e2d82006c00d161a004e57c83cd05b9003600087cf0cea0e540488e7f010a13145ef863f1ee6048c37e85a71cf21a9c46d853d0a760c7c13e8c9f1181001e1958001800213ac5654001803e1da400680010716004c00389df05ee0194181805f093a0f941148081062222c484d82d3065d02061f2849d090e003417b800113be007cab78b7b23ea020442784d7060a039c19780830b6618cc1e384090e7a1cfc374800481030484ab7405f800e08a403283030002020410f878d0716277c02f831106323c042f788a917a6004c3a0808b07b2249c4b088b1065e352452a81888117007c000838b0026001c114847700ca0c0c0068081043e1e3433289df00be0c4418c8f010bde22a417b8bd313e63f244ba830501160acc35481d1044d0206000838b000e0194181805f06220c642f788a9003e2f4c009874118da0c14286820901bd017e0038001003e0e2c02f801280cb0194003816e80cb001c0328311063200041c58013003e))) (q (q (ReplayFast.packedGroup 6 0x311c53093a1028a00040488d13097e0f1484091fc809b000400980450f9e0bb420392bd0d660712009c0a5002602c4161800d11620cbc39b80e7029601343d7813506220c8405c8131019a23ac3779443034902e605c80cd9d761272026c30511d6277c458832f17a6060c3c7804d0172153410f8321082e2f9476d85fd123e03fa026c1830f1e0c14458832f0e6e2f4c433849d009a0334188414b8002004c161800d11620cbc39b83a3029608e43d78c6b026a3de41ab8bc106060c442778bc482970294058801305860034458832f0e6e039c0c1814b06220c840b38cf1093a05f45e2830282cf00041d188eb0bc61ecc3428531009e56742a284992a4a325cb0f960e829700040c1878f074622c4197873702f645b46a2830322a6043c09dc491057d047629a821e822f424c00040a58002004c15980b113be0b0c006813b0a1615ac05282390f5e045c02881350ade359419c41178f5e0c14458832f01ce045c1888321026252f46a1849c814b001c0008013027602c428583050566277c00688b1065e039c16188670306164c3c781470a96047401383951792198c10c834f078a04842b19029014904760738bd3062215bca4a80390239050600083950cea0d3c7b98e0306d216fa09dc00100260acc09d82ed04721ebc635876506064d5c2508cba8277000400980b10586039c0c18035043e0a340448534806b000415987b30f9e013c18185ef006a155ca69849c8163004c00680e70162000416190dd06220c8409d830511da22c4197873717a6239c6d69523043e3aec24e86ef28a62f9476d85fd123e06bc07f413b800222c41978a59026102c600080130586003407380b1043e239c159879711620cbc39b80e717a6060c29a891f0ca612740a0815706220c141908be51db617f407f8415000223b41cf8e7f127207ec73c809302f103fe19089cd06c603fc5194131ac120c0a058c2c3003600042b588ed11620cbc18a913d02760c441f182d9064237fc49c849d17ca0ff40fd81bb0bde39e432086750605006e02280008027004c0dc801b039a02c43028135026254343cb8a9f15f62b4499e8b10826300340098131003602c409a860511d61e2c0dc86ef288606940f987d702ce1e5c8708b0e816300340dc81cd026202e4009881122a64b2c2848741116204d40a58a0515e22d545548adb164e2cd435980b08297052c0b6912f292105b69659153159a2bcc5758ae90e6e35243598d73256a183c85390b5117a15c40f1414b8326454c9658ae5160e12cc5678aff153a02c457e4131803606e409886052ab21ab42c88c1d2b4104c600688b103720734098816d00361e2c0a5801282db0c1c0d186ad183a05d20a5d4bd284a05cc51587d703b904c600d878b022e004a054c2ed0001006e0dc8013001a22c443381cd0152006c9738f33026a543409881890e6e052c0b6891f183a0f342b18f8d0d6e1ae40d5847483132b745838b3719aa2aaa098caf30e6e05fa00dc00d116206e40e680a90036004c43387ad10224b2c0c981172a1a04c4a4886b3183a2c1c39b816c8037003c2c881731e66006c0c48d09183a0f3435686b902422d0c5988e0d0ac62f8c4974189960e2c042f98afe80372b945798aed15d6342400d8737034d02a600681b9039a02a405c86ef11d6004c45887af026a510c0d481a503e61f5c0c481eb15e107ce80a800083d72b945668af315ce2ba46b987370d6617bc307878d214e42d445e8d490c1a078e15d852a834b000433981a48353000432491eb034b18fc81a81371dc102e637788eb0172278a054c1cd0372004c00688b1034a39647998135015105ce55286ad07d102a62c880a903524d944608c1d1f2e120c6dd817315f506a635686b916022d0cab28ad7035234243f48321052502a65728acd15e62bb45738d09292a006c3f486ad1806247c1f080a8834b219c3d694bd284a28ac79987d7034a077600080e3130a12840ed806d15fa2b4c8038b2283b70ed46568ae8839b073400941cf8d4e3c520e6c9bb0001071657e89d71645070e9158000837f52b400041b98002239c00940b182060c846a488a90b963b6c058890b200633da0d7c41502f106961ad8aa08263064c8a9813115d5068e59885f5035105d6566817515d905ce19085bc802700344588041002605cc0d2878f034506964588041268d05ce009800d116201040b981a382ce2bc205cce830cf202e20b9c173001a22c4009819f808206660c490e115d1062645e90ff096505f6000817b0d0223ac37792130c7e510c628417b800203b4a038d130592469a0b9c00d116201046d2801302ba05ac433824b02e601440bd817d02fe43fc0b6c16d159d05fe5668aeb15ce047e2fa811e82fb00044588041072a05f40bf82191792061687f8b0282ff00041ae88eb072a4c9c1a983c506d203bc7eb88c300ee1a9ca92941d0e522e1c12a888710b105f60008aef221e2bca0bdc8eb0dde19cc5ee863f1492215c0e284fb28ee288c2e7417391d6178cace8c9710e642420b6caff019a2a720b5ce570001059e87f8b0482bb010445e86ad16023d3c576401382ba0034aab8dad002605120aec001002600344588da5008205745788b271f3217bc86e8b8115b5057600688b10082004c0b3815c82632b34579813115d1059e006800102c236b418a839f21ba) (ReplayFast.packedGroup 6 0x400c675892f0d7229fa0a0c16b0106033408b8321116205042fa8be51ab505062cd8b37117a398c34a8be4822f22c404c40db801a004c010816b15e22b3454d8ae7019a05fc57592d11146063a066c00102d623bc3398bdd24da455477440c9800205ac4778af515be0c840308239073e15241a985f516721bbc339926d22ad02b60108171003902664f28add25b620a470a8ca30e6e398c1eb8272810700044778393086a020c05e896b08fe132c1e288bf0fae037a00ec007001a004c010804d16da11342ff87010496032400e827100b23e4c0b580ad16962aa456d8b170fd634bc1908671117e1ae4523892712ae288449f81e51c4e036c2c08b9d013102b60068021019205ac009804d003a2db422680591f2609c412580ad019a4b9c07e8ad91666264c58a40fd800e1fac6978c711d4e50cc35c8a43148e249c49789611a9e2b545498148819b19cc06640ad954e2a64056872f064219cc75d8aa2803b00044778b4f16ae2bd456f832119e22ce43398bdd1c6249b40ab801d28ee20da064c0c90041033637788b10c7e019426b8d2b1699032600080c38cfe30c2056c065154d01660098b6d04e2092c5788aef202e1cbc69788bf0d72041a026c00111de0e4c21a88b1017a4a2c23f402180260034026805917a6039c17b82b3060a15ac01089df0a1602b418185ef0d52276c31c81d10e1a519466140ad80b20134006801301ce0c142b5802113be0b0c17b879305662f4c06180c90622422c24e8d350159032600082c305ee1e4c5e98dd70159030e0038059001a004c073804d060a15ac01089df05660bdc1618bd30306030c18883210285030e009800d00b2039c02683050ad600844ef82c305ee1e4c1598bd3015a0164006801301ce0134182856b0042277c16182b305ee1e4c0c181470e5e17fc5e98509018612742fa8cd70dbe35b41308be309ca353c48180fd036a293c10540c3800e060c16182f70f26009c8ba8bc9094208640a0402185860bdc1598bd300420c0c2f786a90502074406480fb06220c848df82a3083a03fc210893280430b0c17b879305660334061821f0a1e075c07d83110642029c458832105860bdc3c98bd30a260cbc15a8dfb17ca247c01040fb80020b0c53e88b1047e144c22c40c38566030c188908b1a6a1272066c2c305ee1e4c1598bd303061cbc06683110aae422c19085fd0bf603ec10f850f14620a0c1de81d703aa2ecc3f78b9323c503ee24e831103060acc17b8bd30a1219d407d861f0d4e074420e829681f7128445883ba819b000417b82c314fa08fc258924280b3004c00680cd0d5a01640a240cd802601640068b4516022bb41e68e151da901660268013019a396479980fb00b22d045a28aed154a2c4c5918f930d6617bc8a58d6b05fe1cec33340598002300c05c805881f701340668e590026549c799800d022e2d045a28aed154a2c4c7c9827102962b5c19091bf02da22f436a86b9148e2a4c1b180fb01fd05b65a287db1da9045e02c8ccb18061f5c1e28001247e08e41cf94310d9d03360008059009a004c08b942500de3ccc0668b41168a2bb45528b231f2630a43f887db0bde452c85390a51352249c1e280c522b64334a5b82a2822f0164009800d022e2d1483c814b1a6a01840d1414b800229f411f88b1262d045e02c800119961f5c77340c39bae000202cc04d002600345b6824b00fa045c03380c31cb202c402c8b41168a2cfc5528ad704e23e4c3978d2f06421ae44548a47124e04343c3405980262db412586ad1f2e332c60182bb00b209c46fa81d11c92291c5a58ad9152641b41b7405980262db43568e6d0f6e332c60182bb04962d3c5ab8adf0e5e099c19085fd083a224c713805914f5045e03e8b6d049650941ed806f00821edc02b86ad1f2e300c20682bb0bde429430685711486249c4d4915b00960c9c64583b1091a467a061c00d002601f4033861716822d1459f8ad70fd61cbc697832122ea1a9c75d84a11ee62cc2033c001188e03e40338b41168a030c59f4067800e332c03380270ac90136009800d009a2f4c16182f705661e4c0a589df022e02a4056c0ad043d045e026814b13be0b0c00982f70f260acc5e9800d0306042c10f850f1b3a0eda085c18313be0b0c3c982b301ce05b418185ef0cc21aa42ab8359022e042a0b6c7cf0001052e000804d0586004c17b87930566039c097800d089a052c18185ef0cc21aa4140860d03a205cc0b68311008a0c8410f841d0a1e1c340538181125105b600082b3188e06fc0b64173800217bc2488557188e045c0b6c0f919ae12720a5c04d0586006c0ab828c828b22c499d411f8e1a1b8c692406d941a0d6c595406993d22bd457488d7016901360008013009a01a4052823918d64d5c51587d70ece12840ed806d0389029695e807d0d5a2d145808e67167d01a6000804d00d208e4635806f0fae1d9c250800126ae01bc3eb8239014a033459186b32ae103360008c0301730f1404340a5961e4e3c2f78f0880d3004c0269527025e0034052807d00d2055c9ab806f016202e402bc057168902e612580130d5a300c7cb840d07aa17bc1ad8d550cbe183417f8d170b92291c56c88a5014e0dba058c0b1162901a603480b101722d5c6fa8b4081731cbc05c8b31023e2b5a05cc6530ac902c658d8df51625029600083a3086a)) (q (ReplayFast.packedGroup 6 0x60c11c946f0f620f4c0628ced0ec5009e182801d13be197466a81b70cfe0b0c17b8be30bea214c000867f06220b0c3c98bd303061cbc48188a906522f845399035055610241e29466803b0c1432e85f5058603ec18881030642416c454400b8032006c182801305ee0b0c3c980e717a60084006800b043e009c4ef805906061e34180801d062215bc19085cb237e012c07f8927213e1b5200ec00105ee0c0c071801c80b31bbc05f82c2804f000417b82c30f2622c4289832f0182009a005c0190026008400682f705861e4c005402782620c841888eeb08b1002e45886ef0cf2002c161401b802600640068027003600ee45883c88037000400c8027093a004c00680210586039c00d89df05ee2f4c380850900760c0c1f2804705da060a023c00717c617d43978b7f120633d419480d100ba0f2c988840905dd00ee4d28000804f004c006802100320b0c073801b13be1bbc33d90f306223d2438e401d800e17bc16181830922155c0138d8e80370bdc5e9801b014601a410f83110282127200cc001003a00ec07e814323d601648a98147003a01648a981430026011c07e952723d63ccc086827115fa2c9c5748b0f16422a8487f8f91183a0f342708d5917c6006420492f9068d01660098047001a01640008013008e0074006810d0076038c0904143800203f401d801d0286043c8a98145028f1acc30688bd09421f5c6b14145803a004c07e8143001a22c494e41438026011c07e801d025e048c138802102861acc2f790a71afe328c9ea88bd057643cc24181451f2a30746148321124e2bec4d482a30cca456c3074145800e429c35988bd057617bc57293ab1ae6183c48b8063128226b48ad80d6828700040108013003a011c07e812f024622240904123897a01b207ec013008e003402c801d0246004c02380fd2596064c086850900421c0457e8b2715d22dd45908aa1079a06dc7c890ff183a09c45f180190d722e840ec412380020034009801d008e043401d80e30f62048435980012a5a22f2090d59915f9043659586b3267103f600082ed007501960c98b2b087e0d6a02cc6b30289011e00688b1008d01362268058808f011c006801d0076013403280fd04e23e4c08686b30bde35fc7ca8ca3124e2aac5aa8add0642172c151410d80022ca405c8e1481fb007457490e515e5011e0068013003a00ec026804700cb00041c994b3188d0136000800d0042113401d801d0026006c051804d00ca01a4087819322a603f4359860f214e03141e2923e81fb2c9c5878ad301b30504590406983ee3942032c013003a4eac02ccae900d2014e35987f31179013600680130042028c00e804795ea2cac56f85ef0642036201dc01d002600ec95e86b309662ba45928e67165500ee00688b1007600340098021003a2db40268053089a01640328f93049609c41d68da524fe39b40b4874d07ae1acc2298047148e2c9c5878325144100ee032844d00262db400e8021001a028c0568059049600ec087915301921acc697860d0a2a2b6458a84a30a7e2d2a064cad306420dda01dc8b100761a9c73640ad969e2cac58d84bd2209028e00081f7074223bc21a80bd194d0196226801316da0074010800d00360134029827100b2092c7c9806522a6028c5a58aa901422c9a051cf93015a1acc6978aa715b205a459980a3020656e2056d2cb164a03f4550406591de19e445883ad1cda1a9c3598e45164e2ca42dc874480a7004c00e8b4f16ae2bd4595871515bd00760108013001a007402980652a4e02b4064814904e20434973950d1e6604847c981230286307487f83cd150600642048a9915aa2e3c6f3939d17c61cec0024143959e2bfc0a0c32102c9048e54f8afb1e8a2b42090cae515362b9c5668bb515d50436000867317ba40d483b80750bd622c499d86a719e607e2064c00118d6014a056c0010026007403280530042003473580ad000208e4a3780db07a61a6a056c0011cd602b445886a7267502b6000867317ba048c30f9035102e07e2032c0530026007401084c9144a000435391511dfa4cea029c013003a00840068b6d04964af435386b70d7202b4029945d010605243f588bf090601947c981411cce0c845238927160a043439781ec80cb004c0108af10e5e103c0bf84a12769014e056800d002600745b692bd0d721adc353824b0042020c02980c91f26290c0a1814100ca4b9c0a38b0316660f340908be3081224ba0a3c7eb1cce3a9ca198fa515fd01960038673004e01940c240c980022bc4577901718e222fc10c83c5264d014e0038013001a2d3c5ab8af51612014c39790ff064e3aec0138b38815b0034009801d16da4af435c86b70d4e092c01080bb04020324a2e8147029202b47c98e67124e2c14567878728e1052657a8b092c522b7c8438bdc828f0004a0b92bc81930084009801d257a1a9c05d800d0106032406d41439696399c5824141953a399c55340db80020e5409340c98cfe1bbc5ee81231ee6409c89d8214815b001c5b68af115de1cbc63893eb18b5014e00392bd0d721adc5b6824b169e2d5c57a8b090e5e4fac1e690ff121a014c5218927004e270c3c38b39223e22a45f183291242293a041cf150001007600e80210026003404180ad02d6032413880db1f2603349738f3302822aa456d8b3504d60c846a781030dd2) (ReplayFast.packedGroup 6 0x439c07988bd0d4e1ae435b80331e2a43fc45f8a9b15de00c41ef814d18b610541914015800600540158001073e0004020927f117a0f14359834f08762cac6918b24805703f4006800b005323b40148abc802b000400681312a36113407e800300160e7c01581070e0205ac8ca80910ac21b240198001001a546c001804125ce3c64005876924fe22f406d83c503160f541908351122e03144ad81e5027e443c00a8b32827f0b2c5ae41078002010445e86a70d5a4ddc25092568057001c006813101fa000c020800b005649fc45e83c503161a9c35686b7020e2d145768b43167e3e4c67e8731027e316c0a1c69518a9050635c814e8263002c07e81298002023c170412181220002083c00123b61f3493290cd012208ac17c4103808222fc6dd8103079a2bec581911d15f9040e57787310a0100de01b90ff15f61e7458140ffa8fa398207ec0030b89038600087a9011e0e7c33b846701da265c31a95050df9036e0208f191cda22fc0c58af315de1cc49e28106806f2b9c3ce8aee80632bcc8748aee8037399c59240039162000c00d803115f1000e01b801b11621edc0068a1515f22c345a98b1f167a30741e690ff0bea19643fb890300061ccc25284d91ef61a4c24b40038d721adc52180e1000500de00d88b1001a00dc0688b0d225e2cba068d3ab15ce2ba48828aee806f002c00d800d000222c441e87a9034230ec7f98d75273e0c746db808d04da09941a9401b8036003401b88b101f900de45880010016006c061803716ca04045a980d1039e34ba061c001011e1f3464a809110a201d42aa87d503820a84a0380da803700dc00d88b106cd006e458800d006e002c0808b6501861a9c00d88bc81870004339903500be28dc1cf921f0c3e014440b9031002e095c8fc4037806e22c400680c301fb043c071cb2f28fa25c459e40dd907a1ea418a91310aee226c75f8ef28187002c05fc0010f521a6201bc8b1006e003459785ef0d662d4c6828b1e806f000445880370fae38b440080ef1276304a01bc00b001a1ea418a81a1187639f42bb85e480632c345b28e6716a5007680b8007117a22fc0c5951b15ea2b9c5748aef11ae12bc2c0400d8016003400e8031024a00dc458933b0d6612cc5948ae9230a2caa01bc00b0062049400e803722a6301459788bd0fae370c25080bf2b4e44bc02c4037801600c40068163020100c601880e301860104006801d24fe22f424186b3096627d406e4031800203f407180c30082002c01b800d003a1eac4d280310cfe4af493f94550d4e36ec71a8253045635d410b882705160fe45dd86950d260af207ec0c3006e0074005833502b9038e0008037226e002a06ecae9150e2caa061c8b1006f0074009800d0c590076000801d1306002a00ec00b003a009c01b80c322a622c473686b315a610ec454832115d1030e45880410eea01ba00ac015154d00de000800b003a009c0618031801622c40208bf1001a0b7c665807d00620c845a194f91661009e89b8000803b002c00e812501b9007601b87d7005e000400e8045006e1f5c006800b004e22f43538d0b01a100663d58018806f171401b80dd80020034005898306cd034650a8af9167a2d4c5b28ab115c617d469782710cba040c190870f0c661ae480183631f2629ba01bc00b004e000433f87ab073e024473f86c9098a17744aa805f0b12094c3e98d74804f0034080401b8fd62d4a006c00100161e9c00685e3004e006c458884511d6037419e846b006e227c89b8151192e2164163961f088e06f46488bf28183530c00040bf8c1a23049618ae880b3561c574401b8036009c02c87d703310166000801b004e002cad1819f0ffe002a00dc00b001a04940138059003501763d38d750175016600085e30f4e19fc8ac883d1aea02ec046915128f645bc73e403b8cfe178c84890110e5a07a437f4027801a178c00588f7004e211419640278002002c4c1800b001a009c01d804b980a39b2023c0011bca2ebc9ed403b91ee009c41e80370fae00be60288bc804f00040479620803b44b4005400d8002002c00688b1003a01bc3eb95a30081007600e800d1162002c092815c803b0034005801d00de1f5c170401d80020034458800b024a010400e80450c7a0b7c0188ccb117a05d41908b430b5a1a4475b401d800e002c00687a7005e0074010cd0919962c0200ec001108a0e4c6238d472326071c1b58fb6801b002c006801d0042011c51587d7004e00ea023c021001a007400587a709f21e1411f848114da2be2010c00d003a008400581250077003c57c933316922d4c5869373079a0aa2010c63d00150076006800b003a008451587d702523e84013cd4d09424982010c01d001a002c27c8ef516f63e8200ec00d00160494094801b8082004e9378af8801b000400587a700260034011801b15f2007459e8b4914e22cba00ecb4916a62b8c597939122a6483a00dc0010026002c77a898309a239b200cc49b0001004e000800b024a011431e800f1e662be45588b3d0026040c1908ba920062d245a984231f2e1ffc736804116c21b0445f87311f1a0eac52387c50f921664525401380162b8c006c63b0001002e005801900360034009803a8037000400c801b060a002c24e865d001a17d400982f70586039c5e980210e02142400e89df19aa0c440138303008e)))) (q (q (ReplayFast.packedGroup 6 0x7c4a0181592a165712057c005002a08a405f8041000237bc88c408b8002001400a80a7007e000c1bd80450182009c057868901aa20f404540d5800600fc01380c100721af4736408b8f52035404584f31de5022e00083150f5215dc8ce808b1ce63fcc296826911360d5c9548e2c81ab000418a87a90aee467400a92350c02549427b8213002e01dc0f3891101aa13cc8e684d31122151206ac5410a8622442bc40af8002005406a8516814f0004002800306f61ea400a8315014e02bc47b8a1f00a211bc3008289113e22846c8883d10920cc476394b4815f000c01f80a70182001400a83150f5202bc0ca80e121c200e2070c0bf0b89036e42385d5113502be01f80a7000a18f400180390182005405740c186220e1c18240af9dea065a053c001000a005402280e10ffe2d4c23680a196c22c7ca3e9502812704740c1408b8002094caff403f800a000c1bd8cd0800b000c002803f00b5022600085310f660452042c9df070a0c4203cc37b0385016e02d8b0c807f001400181550002021403c803f10ce000c1bd812f1a8a070caab8b5b021e1c0459e8b53163e454c59784e126fe1cbc6558beb05c606ca042c0010006001401f888902a90206553838f160501e60008003000a00fc72b815480e32aa41c78b04807f08a40388005000200fc5a491c71a2501c600292a0807f0554001401381120002002c22900020014473801316b62be45718b3d01962d4a014caa9070e2b6a004c001233a4f8c9ed92b905f6393a002c00111ce0c5400980090006022c0148af9167a00bc0008b5b11ce2d4c7b2837b187a39fc33f8b1f210600045ad8ab111ce2d4c2fa8315104e49c47168b61106620d4270865d0e5e22a40388327000a18ca014c00111ce002418a808b008a29645ad8b53163e36d459740138012000c1bd80130052369a01ccad3070e2a82014c0010cf607dcae3852300520724225919d0bc215d47f440298002299429140138002239c18a800911ee000c1bd8081011602740578c951cde2d6c5a9947d222d003654d838715990026000800911ce2d6c50a8b49167a2d4c397803e80130004006800915f2000c4738da7025e0114aab83710016004a013cad7070e2a92009c00704962d6c5a984d115c651f4597872f27d642d430a93c1213100360008af911ce00345a98b49035a000464a802311ce1ab46018e6d078a21042a990cc8017000433b800a801b000464a802311ce0c543d98085023200347f68ab100262c8c59f89fd20160282009ce6d0a32004a011c00129ae43ea009c5d91082226a006c0010cea02442ef84c511b5002600080230c92000c0048e5900174344909858301210026000837b0f6602442ef84c517f23dcc31286a7196a1b3a001c00301ce002c0068009002612740148027062200e44ef833919aa08fc18280010f4a568c11c8477062e562a01cc001004e0c4419085f517a601e418188b111520cbc39f873d00720c141d08f4080f3509c000403986422ea438785cb08423c6a009c0010006004c10f8029001600340048039004e1e94ad18d670472161425088b100560c0c03d85ef0c221e14062823f259e0ce201cc0010c923abc332866b06060acc2978bdd146e207c18484c3287208ec14c825c8053002c001800d0012009c791823f002a0ce2013c2d70001004e000800b0012003400187a309f2122c3c2823f13060ce2004c00d0006039c005801306220c8403c800b0006003401381830052087c1ff80e700260c441908bd30ed200244ef83390ade1c7407c8039114617bc1818bdd11620acc19783ad14363e2a01cc013012500260c182f707fe113401c88a90bde0c0c00482b30a1e0ef405395ab11620cbc1d684050c0e21fc49782b1242900a6006800301ce002c0098311064200a403cc49d0bea01e2014c0030306039c005800d00260c44190802881270c441908079915200e6458841080531eac5f892250606395419740278006039c005800d00260c44190818311621044013821f0f3a3aec24e88a90bde0c0c03c8001116210440738311064222a42f78303093a0cbc422886703062f4c3b487a92b1a00a49cf81b113be0ce441b82b30ade151c33b803905aa142c22f40798002211432486710cd614bc18282b3243e01e45468a370d92024caa340279162104445488450bea3c8424e4013804e087c009849d0cb202e600085f504b2470c61c844501f24694608401390d20002006c229000702e4001800b001a036c0cc400d8182000c006800b005622c400940c1801602e400180db0332000400580030026036c422958f0f42030405c8cdb00ee03bc07e88eb22a2188c31381530de60b5ca2140fd81720082015c0012b46359c63583f30b0a014403b8855059a34ca009c0b900260004001802b001502e600080030016036c05c88be81e747ac034810e81b700ac00040438d6622ec70b4037abf608e403d403380021e94ad64031965e429c1e2812a80571f5cad1401580021e84ad64003800e000c0208015005649fc45e818b1b761adc01890ff07aa2c0ca36873118b6050c4814031800e000c020801500560034a8d9455117a1adc93f8dbb03162b9457780311f221cc462d8207040a010c454402b80560054001800d020500ae00a80030082003401b8001000e002c07e8845002a000c020815d11d6) (q (ReplayFast.packedGroup 6 0x144a00bc00f006600040068045000a0024005800f0472005c03480f3025e048c026801d09421d9c3eb84db117a201c359929c803b454c00e806b03262b4c06c8b26803b2c3c04f8b108033000411c80450f16549c5bc876100f62efc26d858509fa467403b85af061e10e46bc40178002002c7f6804526ae00340078239025e113403781230fae1fc43f987670942076c46083c507ae48fc06290a513ea2c8c9b7811f118d003e000800d008a002c002951b001e060c181849111620eb4208874c802317bc12382b2801f0004022800d025e002c226800500060dec007801111620eb46f7800111de25249eb834f087210dc132827729e6005a008d357080e3fb4091806f081a34bc3f887f300ae280458a85c91c923e5408f400f80020114006800b00120014068800f00d2454c06486b31162323a007c0ad01a24d5c7f6801900de103469787b70fe21fcc02b8b4b15b2280458a81690f2a29dc39c81d12c350036000804500160014458816111ce4d5c01e81830606087c0f082b28017000400480050006002c5c18c6b00c2239c01480c1001a2024156800f019a045c1c3832113ba2a8c54f8aab275e14fa007c003018220240068029004e02641c38dc480170004004800500060dec00881290016030440492ad0fd61e6401188b111de024403a896700a2007400a8f630e620e1c555400b80020014008812900121134001837b025e0114076816b0016546c007803105ee127410f82b304821b7c07c80488063546c03e80b1006200dc5998b3f0dbe392201bc001000e1fac69788bf02821a9c35b937709421602018c00f141a2b7c5a28b3911d21ab47cb8ccb180617d423486e70b860aec6924023800603046fa802680230024002800306f622c46d2801100520304956878f0082005200ec00122a239fc048805f1dae2554a068c96802b000488688be80230024001837b002200540738183058612740658310802300440004015800a22c4020816b0012002c66581a280130004002800306f6311c00a8009296600040028015227a465400e80fa80333fb464740098002001400a800306f610d45308a7d188e024400c946f1bae3c74004808d0c3209bc1a4868d228223bc04e40198002024403a800306f639fc0028015188e03e48ca8019003a0c14161849d0cba17d431985270556090200ec005002a00048ca913d086a019c47788b1017a0eb46f7955c803300040028435182900560008007000a000c1bd843514c2311c07c919506b21134097804502364e841c88981002a028c0078019032604e4120806d1fda01bc7c988c10fe20f5c52340198002311c08d80a3232a03e463580670481005600084271b7a005c02285d101ca239c0398e4d09aa39c2002c01500060554001801500b6000400a8005003257f41438259238630e49058ec50f124a2400e822900020014001837b1e82005460292bc803b0004a038d130a4a47f200cc001002a006400e823928de0bb41e980c50ece128401f88890c9900760008019000a2be4597803f11122cf432780548033000400a80051cae0b9a00ac0030032369c000801d002a01140198023006208a2011c023045100c6003810f000a546c59e8b5322a62cbc58f947d16ca41743f58d550221008e0008045003a005401f867b00461e9401b40238002001c022801d000a546c57c8b53165e51f45b287eb117e34bc1eb86c50b0100760188019845200040118005002a0b5c00e8f2f0032546c071800105ae390c07f401d8002001c011801505ae0d6401f844d000604bc022836d0722260411480052a36043c0c9801d167a2d4c5978b1f16ca41749f388028047000400a91c308661f348ed82d7007e0014001837b146e05ac061812722820eb4987835114160f1410c88bf080900560018023045200546d3400d801a000a00ac0050046011c04580152a4e0254087819316b62be45718b3d22a62cbc58f8b6520ba4dfc6aa8c291f26291c08480f6812b0014001803f008e022c1bd809501432cbc5b290e516c10256000867b047207dc07a88050ece15f42c184c10e4a02cc6c8829f2071022e0008047004600140018af91b4e2cbc0228b1f04523e546bd800716da2d5c5a588d7095e1fac0884047804600c601f800302d6369a011c229004600c401f40238002008ca44919d007e00140b880f1001219cc9554023807e001457c80471562022c597866900462cf402ac229000e17b45b6905d16b62d4c5b28c710e5e01549f5890318b5008e64a8023012a39bc11494ef165d022e1148001000a2db4048803f0d92000c1bd8e7f00ea0aac3da8af9008e014481f89550c92092c3398b3d0ac22ac45ad8b53163e2d948418f93106220bc1b88d4f08e9011e000804506da395c59e8b2f16b62d4c58f829d16c900fe0028100802b00043d895ac8013132c06780de800b000c002803f00b5001600080a7007e0014001837b0f520c5404588f70142030400a805108de227c45088490012023c2c381ef0d163fa200ac015032237bc02340a1800223dc18a87a9008a2964ae38523233a1784709948510920724720408b800a0054001803f011608a40508027015e00e435e8e6d117a1f5c06e40af802a02fc28b40a1807e029c0028015011608a4001837b015e1a1c06a804101422d4a06ac001062a1ea406e8e2d01d2) (ReplayFast.packedGroup 6 0x429c01c90a4802f00c42ff8021000e00140048a1516b62ac400e8b61161a1cdc6b9801715c6525485a803f008220cc3b68dfb0b2a138c80287c2808324bc5258e0d117a22fc362827a807f074c20f83830072116a00bc03100122d845ad87370bfe007435985ef002e00fa01cc3c5018a015a01ac029000500c60038003165e00a600d87af01563a7c09b8025806600f2010c007002300e40014007800622cc11480031166001c004804a800f00240208011117a2d4c5b08731000d00460088009008222f435386730042187a009c009002500862508e608027000c01080050f5201540908047062a013c06d8059085623dc009812c803b00147fb4015800a04ca003c6b90d6e1d3c9f58007040e081445485f50d2a1f2459b40139be600d2002c005001705bc0014005800a1e2c022801d0052001400590e11755001600e802921c222fc1e2800500be2c92002c005003a00a401290e115fa005456988bd0d72317c0318271117e0f7c4938bf512c2290c0099153117e0f7c1c28a3911524154545923b013500a600e8067117a1a9c0414015803a000c4598015005d009600e801321c22c8200ec01300ce002c00187d700ca1f6c3f887f3004a17d4030801d18be00a44588b292b36010a014c0030016004c01285f50fe61fc43ed8b2f180a00a200ec03100b601d400e803c80b7015c8a8805a80cb002c0af800280532304327802880c7004c005812f00c900560bd80668027000c033801500d6004c03488bc8087010c031406b8006002c0338015002604bc02f80a9078a048c3ed88b5214e2ca200ac061117a005400180698d6637a2031c02911810186001800b00c100a6097860f030e018c49389ad127e456c01440678016056c00140158016000c00a8061916a0eb2005c0031166002a000c8550001017eabb800080b730ac000405985ca000202bcd3300010156238800080a752fc000404f811e0002026d5a3000101267578000808f11e40004007800e316a022d51d000100fea438000807b4abc00040398766000201bcd67000100d66308000806703bc000403181da0002016c355000100a600380d6804f0fd4000402387ee0002010c3ed0001007611d8000803708e400040198456000200bc3950001005600080ed10e63db2009c0010cf603b4909830909964d6a008c0031cf6031a007c0c70005002e114800110ce04bc0058e57001e285458f8313165d003e000800b1cae219c097804f0f661a142f185450942285459786b306b64ad40448b3c801700041d18867025e003c5a48b1f0d5a19ac460800b078a414c597400f80020014433812f03fa285459787f906b5002e2f7800a801b429459740058002000c1f695770002000c9a583ed008a37a40028183043e003c217800d0021003e0028228801b23bc4a44005800200140228003269637a4226812f0d66048c00686651a5e2c52006c6b30bde000c1d48d2f0c1a280458a84ab00a602d2004c8b500050016000800326960e841f6812f008a148c04980031bd24d5c00640038002000c1bd80050012003c8cc8015002608e4a37948907a606741e2818d058a03ac4589197002e04d470a810c802f1a6c00040138026005600780090006277c1c78304802700144588041000600240078081232e1cc41bd801302ee1e7400a40138002000c0078009000a22c48cb873123320dec89b80710f1e0052007c001001e0024001823918d60bb400980850606087ca3783d30bde199453440138002003c1768c6b0472005c009801900021acc001837b11820f1487583568033004c00480030cca4f741c28ad0802f000400b800f05da31ac097800529120f1445f88c102461f6c2d44017801e01e4001401380124a0c001400f8006003c0048013010a001445880190002003c0018009010a010400b80ed0d02469c3118f7f0d4e363200bc0030012008404240138006002400780850026113ca2e87eb002e05ac0cc40178002000c00480850f9e01ba009c0030012003c04280051162059c0ae400f800204bc002800f1cae222400b810f0036004c0c1830305ee087c24e829d01720b0a009c00900da034495e80130965006e000800f1112395c00b810f000a454c001837b1162439c6d295570032060c09d83028033002408140178002001c0078e57000a22248a987010012142489b819b16da005c5e980e713be060c18182f707ca1274161872f027a240c5f5844322ea2f24a1984a9020a31340ef401780020024002800f0336395c097801700da4af40cc86b31cc9005e0008005001e066c4448e570012569c21f8059002744bc00d400f8012003c0098017014a024a00bc001002600240029407043222c405284048027003c00480051162004c08180928027000400288b1001e0024a038d13002608641e283690a4a4ddc26784990396555c6d2820d117e1d3c0c1400f800200240029137001e029408582f6801f000400291370012003c01a80e6801f000400288b10f9e00f2006c6b30bde219c005c60d005a0d6a004c0030012002c00680c10072003c0009101010d003e001800d00120014060800b022600e2006c00100160014022800d001e006400b82f7043e007403480330002011416185271a5602da00ec001060619942f782f704720acc14086a9018a18349678f0909421f5c4028ce91ace))) (q (q (ReplayFast.packedGroup 3 0x1acc96480070f16000c7258bad007900560038009000a00543c9807e802f00440048005002e47ac00e80070b1a2c9a00bc0090036001c3c58017005a1d9406284a1003e00842f7861280430044597401f8022301200bc0070f16000c013802301a5004600480070022005c1569526802f00d400440118012001c3c5800300a6008c01980568013000c459801f000f000c45982290012001c002801102a900260048021014200840028007002e012459786b3117a32b43eb89b0804300240038017024a00d401540178012005c00183a9142a2d6c94f8b6116ca34b445e88bf173653b4731910b03160a542b38096803b) (ReplayFast.packedGroup 2 0xc4598003001e002402687d7005200ba007c0031166000c0088de90d66003a008c00f000e0a9435686a700220024003878b000a000c31e8013169219fc2f180bb00ba456400c8253108e157c14d803b110228bc012807680271ffc00440118026002600188b3045200240038011002e2dd400d80150bde)) (q (ReplayFast.packedGroup 1 0x22cc00380010006006c004804d006e161401e80c5000a012400640018006006c004804d006e161401e8005024a01440004007801e001c5cb8b52801f) (ReplayFast.packedGroup 0 0xb0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437828 : (runProg 6 (evenMask 217) (s2437828,get4 s2437828 0) p2437828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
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
  intro h45 h58 h59 h60 h63 h64 h84 h125 h188
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u109 := (R u45 Z2276 45)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437828 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2783,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z792,Z3925,Z792,Z792⟩,Z1522,Z2121⟩,⟨⟨(R u7 Z296 7),Z2887,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u84 Z999 84),Z4002,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1636,Z2262⟩,⟨⟨Z481,(R Z3316 u124 124),Z481,Z481⟩,⟨Z1178,Z4094,Z1178,Z1178⟩,Z1789,Z2435⟩,⟨⟨(R u6 Z644 6),Z3582,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u60 Z1379 60),(R u70 Z1947 70),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2803,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3944,Z863,Z863⟩,Z1545,(R Z2165 u105 105)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2911,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z4021,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1693,(R (R (R u45 Z2300 45) u61 61) u173 173)⟩,⟨⟨Z516,Z3359,Z516,Z516⟩,⟨(R u57 Z1229 57),Z4113,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1826,Z2476⟩,⟨⟨(R u70 Z679 70),Z3645,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1413,(R Z1979 u167 167),Z2674⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z3964,Z911,Z911⟩,Z1576,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u65 Z405 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4056,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1725,Z2343⟩,⟨⟨(R Z552 u140 140),Z3417,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R (R Z1292 u58 58) u154 154),Z4141,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1849,Z2541⟩,⟨⟨(R u71 Z723 71),Z3823,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1454 u61 61) u157 157),Z2019,Z2713⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2855,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z942,Z3984,Z942,Z942⟩,(R (R Z1613 u64 64) u160 160),(R u60 Z2235 60)⟩,⟨⟨Z451,(R u125 Z3253 125),Z451,Z451⟩,⟨(R u7 Z1127 7),Z4075,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1754,(R u45 Z2384 45)⟩,⟨⟨Z580,Z3491,Z580,Z580⟩,⟨(R (R Z1344 u59 59) u155 155),(R Z4161 u63 63),(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,Z1905,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z760,Z3907,Z760,Z760⟩,Z1497,Z2051,Z2758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2787,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z802 1),Z3929,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1528,Z2132⟩,⟨⟨(R u71 Z302 71),Z2892,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u84 Z1003 84),Z4006,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1640,(R Z2272 u124 124)⟩,⟨⟨Z493,Z3320,Z493,Z493⟩,⟨(R u84 Z1194 84),Z4098,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1799,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u6 Z651 6),Z3606,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1387,Z1952,(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2807,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z872 84),Z3950,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1561,(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z4026,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1701,(R u45 Z2330 45)⟩,⟨⟨Z524,Z3376,Z524,Z524⟩,⟨(R u57 Z1235 57),Z4118,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1830,Z2485⟩,⟨⟨(R u7 Z694 7),Z3661,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,(R u71 Z1994 71),(R u84 Z2680 84)⟩⟩,⟨⟨⟨Z141,Z2839,Z141,Z141⟩,⟨(R Z921 u20 20),Z3968,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1584,Z2223⟩,⟨⟨Z425,(R u125 Z3187 125),Z425,Z425⟩,⟨(R u70 Z1100 70),Z4061,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1733,Z2366⟩,⟨⟨Z557,Z3427,Z557,Z557⟩,⟨Z1306,(R Z4146 u63 63),Z1306,Z1306⟩,(R u45 Z1860 45),Z2557⟩,⟨⟨(R u71 Z732 71),Z3866,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1483,Z2028,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2862,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z980 84),Z3988,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1618,(R u60 Z2239 60)⟩,⟨⟨Z459,Z3294,Z459,Z459⟩,⟨(R u71 Z1139 71),Z4079,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1768,(R u45 Z2393 45)⟩,⟨⟨(R u45 Z596 45),Z3500,(R u45 Z596 45),(R u45 Z596 45)⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1918 6),Z2594⟩,⟨⟨Z769,Z3911,Z769,Z769⟩,Z1505,Z2061,Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2792,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z821 65),Z3935,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1532,(R (R Z2141 u58 58) u170 170)⟩,⟨⟨(R u71 Z310 71),Z2899,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z4012,Z1019,Z1019⟩,(R u1 Z1650 1),(R u45 Z2277 45)⟩,⟨⟨Z501,Z3324,Z501,Z501⟩,⟨(R u84 Z1202 84),Z4103,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1806,Z2463⟩,⟨⟨(R u70 Z664 70),Z3632,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1396 u20 20),(R u7 Z1967 7),Z2650⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2813,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3954,Z878,Z878⟩,Z1565,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R u1 Z373 1),(R u125 (R u121 Z3142 121) 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),(R Z4031 u63 63),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1710,(R u45 Z2334 45)⟩,⟨⟨Z528,Z3384,Z528,Z528⟩,⟨Z1274,Z4124,Z1274,Z1274⟩,Z1836,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z703 7),Z3690,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1434,(R u71 Z2002 71),(R u84 Z2689 84)⟩⟩,⟨⟨⟨Z189,Z2844,Z189,Z189⟩,⟨(R u84 Z926 84),Z3972,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1590,Z2227⟩,⟨⟨Z434,(R u125 Z3194 125),Z434,Z434⟩,⟨Z1110,Z4065,Z1110,Z1110⟩,Z1743,Z2371⟩,⟨⟨Z566,Z3445,Z566,Z566⟩,⟨(R (R Z1318 u89 89) u122 122),Z4151,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1875 u5 5),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z743,Z3897,Z743,Z743⟩,Z1487,Z2038,(R u125 Z2735 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2872,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z985 84),Z3992,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1625,(R u60 Z2243 60)⟩,⟨⟨Z468,Z3304,Z468,Z468⟩,⟨(R u71 Z1148 71),Z4084,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1774,Z2415⟩,⟨⟨Z609,Z3517,Z609,Z609⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1924 6),(R Z2617 u179 179)⟩,⟨⟨Z777,Z3915,Z777,Z777⟩,Z1510,(R u57 Z2072 57),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2797,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3939,Z845,Z845⟩,Z1536,Z2156⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2907,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1031,Z4017,Z1031,Z1031⟩,(R u65 Z1670 65),(R u45 Z2285 45)⟩,⟨⟨Z507,Z3328,Z507,Z507⟩,⟨(R u57 Z1220 57),Z4108,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1822 u164 164),Z2470⟩,⟨⟨(R u70 Z673 70),Z3639,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u84 Z1406 84),(R u7 Z1974 7),(R u60 Z2658 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2831 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z886 84),Z3958,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1570,Z2203⟩,⟨⟨(R u1 Z382 1),Z3158,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1076 6),Z4051,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1720,(R u45 Z2339 45)⟩,⟨⟨Z534,Z3390,Z534,Z534⟩,⟨Z1283,Z4128,Z1283,Z1283⟩,Z1842,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z714 71),Z3817,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1450 u61 61) u157 157),Z2011,Z2701⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2849,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u84 Z933 84),(R Z3978 u63 63),(R u84 Z933 84),(R u84 Z933 84)⟩,(R (R Z1609 u64 64) u160 160),(R u60 Z2231 60)⟩,⟨⟨Z443,(R u125 Z3241 125),Z443,Z443⟩,⟨(R u7 Z1120 7),Z4070,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1748,(R Z2379 u109 109)⟩,⟨⟨Z576,Z3471,Z576,Z576⟩,⟨Z1322,Z4156,Z1322,Z1322⟩,Z1890,Z2580⟩,⟨⟨Z751,Z3901,Z751,Z751⟩,Z1492,Z2043,Z2754⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z2882 u184 184),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u84 Z992 84),Z3996,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1629,Z2254⟩,⟨⟨Z474,(R Z3311 u124 124),Z474,Z474⟩,⟨(R u71 Z1155 71),(R Z4089 u63 63),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1780,Z2427⟩,⟨⟨(R (R Z631 u69 69) u109 109),Z3545,(R (R Z631 u69 69) u109 109),(R (R Z631 u69 69) u109 109)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1938 70),Z2627⟩,⟨⟨Z786,Z3919,Z786,Z786⟩,Z1514,(R u57 Z2080 57),Z2776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2784,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z795 1),Z3926,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1523,Z2122⟩,⟨⟨(R u7 Z297 7),Z2888,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u84 Z1000 84),Z4003,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1637,Z2264⟩,⟨⟨Z484,Z3317,Z484,Z484⟩,⟨(R Z1184 u20 20),Z4095,(R Z1184 u20 20),(R Z1184 u20 20)⟩,Z1794,Z2444⟩,⟨⟨(R u6 Z647 6),Z3598,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1381,(R u70 Z1949 70),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2804,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z866 u20 20),Z3947,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1546,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2926 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z4022,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1695,(R (R (R u45 Z2301 45) u61 61) u173 173)⟩,⟨⟨Z519,Z3372,Z519,Z519⟩,⟨(R u57 Z1231 57),Z4115,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1827,Z2482⟩,⟨⟨Z682,Z3647,Z682,Z682⟩,(R u84 Z1415 84),(R u71 Z1988 71),Z2676⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2836,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,Z3965,Z913,Z913⟩,Z1578,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R Z3183 u58 58) u61 61) u190 190),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z4057,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1727,Z2345⟩,⟨⟨(R Z553 u140 140),Z3420,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R (R Z1293 u58 58) u154 154),Z4142,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1850,Z2547⟩,⟨⟨(R u71 Z726 71),Z3824,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1475 u89 89),Z2022,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2856,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z950,Z3985,Z950,Z950⟩,Z1614,Z2236⟩,⟨⟨Z453,Z3257,Z453,Z453⟩,⟨(R u7 Z1129 7),(R Z4076 u63 63),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1758,(R u45 Z2386 45)⟩,⟨⟨Z581,Z3495,Z581,Z581⟩,⟨(R (R Z1345 u59 59) u155 155),Z4163,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u6 Z1909 6),(R Z2590 u113 113)⟩,⟨⟨Z761,Z3908,Z761,Z761⟩,Z1499,Z2054,Z2759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2788,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z804 1),Z3930,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1529,Z2135⟩,⟨⟨(R u71 Z303 71),Z2893,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z4007,Z1004,Z1004⟩,(R u1 Z1644 1),(R Z2273 u124 124)⟩,⟨⟨Z495,Z3321,Z495,Z495⟩,⟨(R u84 Z1196 84),Z4100,(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1800,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u6 Z653 6),Z3608,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u60 Z1388 60),Z1958,Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2809,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z873 84),Z3951,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1562,Z2170⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u125 (R u121 Z3132 121) 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4027,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1704,(R u45 Z2331 45)⟩,⟨⟨Z525,Z3378,Z525,Z525⟩,⟨Z1269,Z4119,Z1269,Z1269⟩,Z1831,Z2486⟩,⟨⟨(R u7 Z695 7),Z3665,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1430,(R u71 Z1997 71),(R u84 Z2683 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z2840,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z922 u20 20),Z3969,(R Z922 u20 20),(R Z922 u20 20)⟩,Z1586,Z2224⟩,⟨⟨Z428,(R u125 Z3188 125),Z428,Z428⟩,⟨(R u70 Z1102 70),(R Z4062 u63 63),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1736,Z2367⟩,⟨⟨Z560,Z3430,Z560,Z560⟩,⟨Z1312,Z4147,Z1312,Z1312⟩,(R u45 Z1863 45),Z2560⟩,⟨⟨Z735,Z3868,Z735,Z735⟩,Z1484,Z2033,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2863,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z981 84),Z3989,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1619,(R u60 Z2240 60)⟩,⟨⟨Z460,Z3298,Z460,Z460⟩,⟨(R u71 Z1142 71),Z4080,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1769,(R u45 Z2395 45)⟩,⟨⟨(R u45 Z599 45),Z3501,(R u45 Z599 45),(R u45 Z599 45)⟩,Z1353,(R u6 Z1920 6),Z2610⟩,⟨⟨Z771,Z3912,Z771,Z771⟩,Z1507,Z2063,Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z824 65),Z3936,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1533,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u71 Z311 71),Z2900,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,(R Z4013 u63 63),Z1022,Z1022⟩,(R u1 Z1656 1),(R u45 Z2278 45)⟩,⟨⟨Z503,Z3325,Z503,Z503⟩,⟨Z1204,Z4105,Z1204,Z1204⟩,Z1812,Z2464⟩,⟨⟨(R u70 Z667 70),Z3633,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1402,(R u7 Z1968 7),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2818,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3955,Z880,Z880⟩,Z1566,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R u1 Z376 1),(R u125 (R u121 Z3144 121) 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z4048,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1715,(R u45 Z2335 45)⟩,⟨⟨Z529,Z3385,Z529,Z529⟩,⟨Z1275,Z4125,Z1275,Z1275⟩,Z1837,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z704 7),Z3691,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1436,(R u71 Z2003 71),(R u84 Z2692 84)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2845,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z928 84),Z3975,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1595,Z2228⟩,⟨⟨Z437,(R Z3210 u122 122),Z437,Z437⟩,⟨(R u7 Z1113 7),Z4066,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1744,Z2372⟩,⟨⟨Z569,Z3446,Z569,Z569⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4152 u63 63),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1879,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z745,Z3898,Z745,Z745⟩,Z1488,Z2039,Z2742⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2875,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u84 Z986 84),Z3993,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1626,Z2250⟩,⟨⟨Z469,Z3305,Z469,Z469⟩,⟨(R u71 Z1150 71),Z4085,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1775,Z2416⟩,⟨⟨Z612,Z3519,Z612,Z612⟩,(R (R Z1371 u89 89) u123 123),(R u6 Z1925 6),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z778,Z3916,Z778,Z778⟩,Z1511,(R u57 Z2074 57),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z850,Z3940,Z850,Z850⟩,Z1537,Z2158⟩,⟨⟨Z315,Z2908,Z315,Z315⟩,⟨Z1035,Z4018,Z1035,Z1035⟩,(R u65 Z1673 65),(R u45 Z2289 45)⟩,⟨⟨Z510,Z3351,Z510,Z510⟩,⟨(R u57 Z1223 57),Z4109,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1823 u164 164),Z2471⟩,⟨⟨(R u70 Z674 70),Z3641,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1407,(R u7 Z1976 7),Z2659⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2832 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3959,Z889,Z889⟩,Z1571,Z2205⟩,⟨⟨(R Z391 u137 137),Z3178,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1077 6),Z4052,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1721,Z2340⟩,⟨⟨Z538,Z3412,Z538,Z538⟩,⟨Z1286,Z4130,Z1286,Z1286⟩,Z1846,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z717 71),Z3818,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1451 u61 61) u157 157),Z2013,Z2704⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2850,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z935,Z3979,Z935,Z935⟩,(R (R Z1610 u64 64) u160 160),Z2232⟩,⟨⟨Z446,Z3247,Z446,Z446⟩,⟨(R u7 Z1122 7),Z4071,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1749,(R Z2380 u109 109)⟩,⟨⟨Z577,Z3472,Z577,Z577⟩,⟨Z1334,(R Z4157 u63 63),Z1334,Z1334⟩,(R (R Z1900 u69 69) u109 109),Z2583⟩,⟨⟨Z752,Z3902,Z752,Z752⟩,Z1493,Z2045,Z2755⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z2883 u64 64) u184 184),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u84 Z995 84),Z3999,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1633,Z2256⟩,⟨⟨Z477,(R Z3312 u124 124),Z477,Z477⟩,⟨(R u71 Z1156 71),Z4090,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1783,(R Z2430 u109 109)⟩,⟨⟨Z633,Z3546,Z633,Z633⟩,Z1375,(R u70 Z1941 70),Z2630⟩,⟨⟨Z787,Z3920,Z787,Z787⟩,Z1518,(R u57 (R u45 Z2081 45) 57),Z2780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2785,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z798 1),Z3927,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1525,Z2124⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2889,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u84 Z1001 84),Z4004,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1638,Z2267⟩,⟨⟨Z487,Z3318,Z487,Z487⟩,⟨(R Z1186 u20 20),Z4096,(R Z1186 u20 20),(R Z1186 u20 20)⟩,Z1795,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u6 Z648 6),Z3601,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u60 Z1382 60),(R u70 Z1950 70),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨Z35,Z2805,Z35,Z35⟩,⟨(R Z868 u20 20),Z3948,(R Z868 u20 20),(R Z868 u20 20)⟩,(R Z1558 u63 63),(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2927 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),Z4024,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1696,(R (R (R u45 Z2302 45) u61 61) u173 173)⟩,⟨⟨Z521,Z3373,Z521,Z521⟩,⟨(R u57 Z1232 57),Z4116,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1828,Z2483⟩,⟨⟨Z686,Z3649,Z686,Z686⟩,(R u84 Z1418 84),(R u71 Z1991 71),(R u84 Z2677 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2837,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z3966,Z916,Z916⟩,Z1579,(R Z2221 u123 123)⟩,⟨⟨Z421,(R (R (R Z3184 u58 58) u64 64) u190 190),Z421,Z421⟩,⟨(R u70 Z1097 70),Z4058,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1730,Z2346⟩,⟨⟨Z554,Z3424,Z554,Z554⟩,⟨(R (R Z1294 u58 58) u154 154),Z4143,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1851,Z2548⟩,⟨⟨(R u71 Z729 71),Z3825,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,Z2023,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2858,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z978 84),Z3986,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1615,(R u60 Z2237 60)⟩,⟨⟨Z454,(R Z3262 u123 123),Z454,Z454⟩,⟨(R u7 Z1130 7),Z4077,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1760,Z2387⟩,⟨⟨(R u45 Z590 45),Z3496,(R u45 Z590 45),(R u45 Z590 45)⟩,⟨(R (R Z1346 u59 59) u155 155),(R Z4164 u63 63),(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u6 Z1912 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z763,Z3909,Z763,Z763⟩,Z1500,Z2059,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2790,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z806 1),Z3931,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1530,(R (R Z2138 u58 58) u170 170)⟩,⟨⟨(R u71 Z308 71),Z2895,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1005,Z4008,Z1005,Z1005⟩,(R u1 Z1647 1),(R Z2274 u124 124)⟩,⟨⟨Z496,Z3322,Z496,Z496⟩,⟨Z1198,(R Z4101 u63 63),Z1198,Z1198⟩,Z1803,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z656 u142 142),Z3609,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u60 Z1391 60),(R u7 Z1962 7),Z2648⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2810,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z875 84),Z3952,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1563,Z2188⟩,⟨⟨Z368,(R u125 (R u121 Z3136 121) 125),Z368,Z368⟩,⟨(R u6 Z1065 6),Z4028,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1705,(R u45 Z2332 45)⟩,⟨⟨Z526,Z3380,Z526,Z526⟩,⟨Z1271,Z4121,Z1271,Z1271⟩,Z1832,Z2487⟩,⟨⟨(R u7 Z697 7),Z3670,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1431,(R u71 Z1999 71),Z2685⟩⟩,⟨⟨⟨(R Z164 u20 20),Z2841,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z923 u20 20),Z3970,(R Z923 u20 20),(R Z923 u20 20)⟩,Z1587,Z2225⟩,⟨⟨Z431,(R u125 Z3192 125),Z431,Z431⟩,⟨(R u70 Z1103 70),Z4063,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1741,Z2368⟩,⟨⟨Z563,Z3441,Z563,Z563⟩,⟨(R Z1316 u89 89),Z4148,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u45 Z1866 45),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z739,Z3895,Z739,Z739⟩,Z1485,Z2034,(R u125 Z2728 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2869,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z982 84),Z3990,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1620,Z2241⟩,⟨⟨Z463,Z3299,Z463,Z463⟩,⟨(R u71 Z1144 71),Z4082,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1772,Z2413⟩,⟨⟨(R Z601 u5 5),Z3503,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1354,(R u6 Z1921 6),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z772,Z3913,Z772,Z772⟩,Z1508,(R u57 Z2067 57),Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),(R Z3937 u63 63),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,(R (R Z2143 u58 58) u170 170)⟩,⟨⟨(R u71 Z312 71),Z2901,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),(R Z4014 u63 63),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1659 1),(R u45 Z2281 45)⟩,⟨⟨Z504,Z3326,Z504,Z504⟩,⟨(R u84 Z1207 84),Z4106,(R u84 Z1207 84),(R u84 Z1207 84)⟩,(R Z1820 u164 164),Z2465⟩,⟨⟨(R u70 Z668 70),Z3635,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u84 Z1403 84),(R u7 Z1971 7),Z2653⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2819,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z882 84),Z3956,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1567,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u1 Z377 1),(R u125 (R u121 Z3149 121) 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),Z4049,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1716,(R u45 Z2336 45)⟩,⟨⟨Z532,Z3386,Z532,Z532⟩,⟨Z1277,Z4126,Z1277,Z1277⟩,Z1838,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z706 7),Z3696,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1439,(R u71 Z2004 71),(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2846,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z929 84),Z3976,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1598,(R u60 Z2229 60)⟩,⟨⟨Z440,(R u125 Z3239 125),Z440,Z440⟩,⟨(R u7 Z1116 7),Z4067,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1745,Z2374⟩,⟨⟨Z574,Z3469,Z574,Z574⟩,⟨(R (R Z1320 u89 89) u122 122),Z4153,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1881,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z746,Z3899,Z746,Z746⟩,Z1490,Z2040,(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z2880 u64 64) u184 184),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u84 Z988 84),Z3994,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1627,Z2251⟩,⟨⟨Z472,Z3306,Z472,Z472⟩,⟨(R u71 Z1152 71),Z4086,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1777,Z2418⟩,⟨⟨Z618,Z3521,Z618,Z618⟩,(R (R Z1372 u89 89) u123 123),(R Z1926 u166 166),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z781,Z3917,Z781,Z781⟩,Z1512,(R u57 (R u45 Z2076 45) 57),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z852,Z3941,Z852,Z852⟩,Z1539,Z2161⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2909,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z4019,Z1041,Z1041⟩,(R u65 Z1679 65),(R (R (R u45 Z2297 45) u61 61) u173 173)⟩,⟨⟨Z512,Z3352,Z512,Z512⟩,⟨(R u57 Z1225 57),Z4111,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1824 u164 164),Z2473⟩,⟨⟨(R u70 Z676 70),Z3642,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u84 Z1409 84),(R u7 Z1977 7),(R u60 Z2661 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,Z3960,Z896,Z896⟩,Z1572,Z2214⟩,⟨⟨(R u65 Z396 65),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z4053,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1722,Z2341⟩,⟨⟨(R Z550 u140 140),Z3413,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R Z1290 u154 154),(R Z4131 u63 63),(R Z1290 u154 154),(R Z1290 u154 154)⟩,Z1847,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z720 71),Z3820,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1452 u61 61) u157 157),Z2016,Z2706⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2853,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z937,Z3980,Z937,Z937⟩,(R (R Z1611 u64 64) u160 160),(R u60 Z2233 60)⟩,⟨⟨Z448,(R u125 Z3251 125),Z448,Z448⟩,⟨(R u7 Z1124 7),Z4072,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1751,Z2382⟩,⟨⟨Z578,Z3488,Z578,Z578⟩,⟨Z1336,Z4158,Z1336,Z1336⟩,(R (R Z1902 u69 69) u109 109),Z2586⟩,⟨⟨Z755,Z3903,Z755,Z755⟩,Z1494,Z2048,Z2756⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z2884 u64 64) u184 184),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u84 Z996 84),Z4000,(R u84 Z996 84),(R u84 Z996 84)⟩,Z1634,Z2258⟩,⟨⟨Z478,(R Z3313 u124 124),Z478,Z478⟩,⟨Z1163,Z4091,Z1163,Z1163⟩,Z1784,(R Z2432 u109 109)⟩,⟨⟨(R u6 Z638 6),Z3547,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1376,(R u70 Z1944 70),Z2639⟩,⟨⟨Z789,Z3923,Z789,Z789⟩,Z1519,(R u57 (R u45 Z2083 45) 57),Z2781⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2786,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z800 1),Z3928,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1526,Z2126⟩,⟨⟨(R u71 Z301 71),Z2891,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u84 Z1002 84),Z4005,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1639,(R Z2270 u124 124)⟩,⟨⟨Z490,Z3319,Z490,Z490⟩,⟨Z1193,Z4097,Z1193,Z1193⟩,Z1798,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u6 Z650 6),Z3602,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u60 Z1385 60),(R u70 Z1951 70),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2806,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z871 u20 20),Z3949,(R Z871 u20 20),(R Z871 u20 20)⟩,(R Z1560 u63 63),(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2928 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4025,Z1057,Z1057⟩,Z1698,Z2329⟩,⟨⟨Z522,Z3375,Z522,Z522⟩,⟨(R u57 Z1234 57),Z4117,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1829,Z2484⟩,⟨⟨(R u7 Z691 7),Z3651,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1424 u124 124),(R u71 Z1993 71),Z2679⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2838,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z919 u20 20),Z3967,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1581,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z424,(R u125 Z3186 125),Z424,Z424⟩,⟨(R u70 Z1099 70),Z4059,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1731,Z2348⟩,⟨⟨Z556,Z3425,Z556,Z556⟩,⟨(R (R Z1295 u58 58) u154 154),Z4145,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1852,Z2551⟩,⟨⟨(R u71 Z730 71),Z3854,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1482,Z2025,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2859,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z979 84),Z3987,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1616,Z2238⟩,⟨⟨Z457,Z3292,Z457,Z457⟩,⟨(R Z1132 u151 151),Z4078,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1763,Z2389⟩,⟨⟨(R u45 Z593 45),Z3498,(R u45 Z593 45),(R u45 Z593 45)⟩,⟨(R (R Z1347 u59 59) u155 155),(R Z4167 u63 63),(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u6 Z1914 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z768,Z3910,Z768,Z768⟩,Z1502,Z2060,Z2761⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2791,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z814 u145 145),Z3932,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1531,(R (R Z2140 u58 58) u170 170)⟩,⟨⟨(R u71 Z309 71),Z2897,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z4011,Z1013,Z1013⟩,(R u1 Z1649 1),(R Z2275 u124 124)⟩,⟨⟨Z500,Z3323,Z500,Z500⟩,⟨(R u84 Z1200 84),Z4102,(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1804,Z2462⟩,⟨⟨(R u70 Z661 70),Z3613,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u60 Z1394 60),(R u7 Z1965 7),(R u60 Z2649 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2812,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3953,Z876,Z876⟩,Z1564,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R u1 Z370 1),(R u125 (R u121 Z3138 121) 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z4030,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1707,(R u45 Z2333 45)⟩,⟨⟨Z527,Z3382,Z527,Z527⟩,⟨Z1272,(R Z4122 u63 63),Z1272,Z1272⟩,Z1833,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z701 7),Z3689,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1433,(R u71 Z2000 71),(R u84 Z2686 84)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z2843,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z925 84),Z3971,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1589,(R u60 Z2226 60)⟩,⟨⟨Z433,(R u125 Z3193 125),Z433,Z433⟩,⟨Z1105,Z4064,Z1105,Z1105⟩,Z1742,Z2369⟩,⟨⟨Z565,Z3443,Z565,Z565⟩,⟨(R (R Z1317 u89 89) u122 122),Z4149,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u45 Z1869 45),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z742,Z3896,Z742,Z742⟩,Z1486,Z2035,Z2729⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2871,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u84 Z984 84),Z3991,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1621,(R u60 Z2242 60)⟩,⟨⟨Z466,Z3300,Z466,Z466⟩,⟨(R u71 Z1146 71),Z4083,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1773,Z2414⟩,⟨⟨Z607,Z3505,Z607,Z607⟩,Z1365,(R u6 Z1923 6),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z775,Z3914,Z775,Z775⟩,Z1509,(R u57 (R u45 Z2070 45) 57),Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2796,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z3938 u63 63),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1535,Z2154⟩,⟨⟨(R u71 Z313 71),Z2906,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4016,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1661 u161 161),(R u45 Z2283 45)⟩,⟨⟨Z506,Z3327,Z506,Z506⟩,⟨Z1213,Z4107,Z1213,Z1213⟩,(R Z1821 u164 164),Z2466⟩,⟨⟨(R u70 Z670 70),Z3637,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1404,(R u7 Z1973 7),(R u60 Z2655 60)⟩⟩,⟨⟨⟨Z88,(R Z2830 u63 63),Z88,Z88⟩,⟨(R u84 Z884 84),Z3957,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1569,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u1 Z379 1),(R u125 (R Z3155 u109 109) 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z4050,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1718,(R u45 Z2337 45)⟩,⟨⟨Z533,Z3388,Z533,Z533⟩,⟨Z1280,Z4127,Z1280,Z1280⟩,Z1839,(R u57 Z2499 57)⟩,⟨⟨(R Z709 u143 143),Z3756,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1440,Z2005,Z2700⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2847,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z931 84),(R Z3977 u63 63),(R u84 Z931 84),(R u84 Z931 84)⟩,Z1601,Z2230⟩,⟨⟨Z442,(R u125 Z3240 125),Z442,Z442⟩,⟨(R u7 Z1118 7),Z4069,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1746,(R Z2377 u109 109)⟩,⟨⟨Z575,Z3470,Z575,Z575⟩,⟨(R Z1321 u122 122),Z4154,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1884,Z2579⟩,⟨⟨Z749,Z3900,Z749,Z749⟩,Z1491,Z2042,Z2753⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z2881 u64 64) u184 184),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u84 Z990 84),Z3995,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1628,Z2253⟩,⟨⟨Z473,Z3310,Z473,Z473⟩,⟨(R u71 Z1153 71),Z4088,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1778,Z2425⟩,⟨⟨(R (R Z630 u69 69) u109 109),Z3524,(R (R Z630 u69 69) u109 109),(R (R Z630 u69 69) u109 109)⟩,(R Z1373 u123 123),(R u70 Z1935 70),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z784,Z3918,Z784,Z784⟩,Z1513,(R u57 Z2078 57),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2802,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z854,Z3943,Z854,Z854⟩,Z1540,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2910,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1043,Z4020,Z1043,Z1043⟩,(R (R Z1687 u105 105) u113 113),(R (R (R u45 Z2299 45) u61 61) u173 173)⟩,⟨⟨Z513,Z3353,Z513,Z513⟩,⟨(R u57 Z1226 57),(R Z4112 u63 63),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1825 u164 164),Z2474⟩,⟨⟨(R u70 Z677 70),Z3644,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u84 Z1412 84),(R u7 Z1978 7),(R u60 Z2664 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2834,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z3963,Z898,Z898⟩,Z1573,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u65 Z399 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z4055,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1724,Z2342⟩,⟨⟨(R Z551 u140 140),Z3415,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R (R Z1291 u58 58) u154 154),Z4140,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1848,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z721 71),Z3821,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1453 u61 61) u157 157),Z2017,Z2707⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2854,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z939,Z3983,Z939,Z939⟩,(R (R Z1612 u64 64) u160 160),Z2234⟩,⟨⟨Z450,(R u125 Z3252 125),Z450,Z450⟩,⟨(R u7 Z1126 7),Z4073,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1752,(R u45 Z2383 45)⟩,⟨⟨Z579,Z3489,Z579,Z579⟩,⟨Z1339,Z4160,Z1339,Z1339⟩,(R (R Z1904 u69 69) u109 109),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z758,Z3904,Z758,Z758⟩,Z1496,Z2049,Z2757⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z2885 u64 64) u184 184),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u84 Z998 84),Z4001,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1635,Z2260⟩,⟨⟨Z480,(R Z3315 u124 124),Z480,Z480⟩,⟨Z1172,Z4092,Z1172,Z1172⟩,Z1786,(R Z2434 u109 109)⟩,⟨⟨(R u6 Z642 6),Z3550,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1378,(R u70 Z1946 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z790,Z3924,Z790,Z790⟩,Z1520,Z2117,Z2782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437828 ok2437828)
