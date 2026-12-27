import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2455142 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 70927023841401) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 16644087928) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472877) (lf 123709890977949)) (node (node (lf 1302673) (lf 3277079) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 15033573472) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557105825) (lf 106993846205060452603936802)) (node (node (lf 100615985488019) (lf 3195205) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959857203) (lf 123157516910646) (lf 3959857203) (lf 3959857203)) (lf 129207314784459) (lf 61030211084363)) (node (node (lf 4228112411) (lf 3359091) (lf 4228112411) (lf 4228112411)) (node (lf 101717107974313) (lf 125359358771296) (lf 101717107974313) (lf 101717107974313)) (lf 121510330671253) (lf 17248919785))) (node (node (node (lf 1597603) (lf 141304358772929) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 12214919222) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956079) (lf 53332690034775)) (node (node (lf 1450129) (lf 3211559) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 102264782405656) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 129757943210148)) (node (node (lf 828750302635278484) (lf 3490133) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11363464596172608667668) (lf 136351925076026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738501) (lf 59930565189709)) (node (node (lf 1318945) (lf 3375485) (lf 1318945) (lf 1318945)) (node (lf 136902151184553) (lf 138554169589866) (lf 136902151184553) (lf 136902151184553)) (lf 8120967255) (lf 203416228479026))) (node (node (node (lf 1122439) (lf 3227907) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 15301927012) (lf 1384489) (lf 1384489)) (lf 140200686117047) (lf 123710025195679)) (node (node (lf 1220629) (lf 3309873) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 105564391079976) (lf 4228243499) (lf 4228243499)) (lf 954875284410613892) (lf 131407277777063)) (node (node (lf 102814874558611) (lf 3318163) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579116744491030) (lf 14630469704) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14027448519) (lf 16980484301)) (node (node (lf 7084274890716363292816) (lf 1105925) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11584834533905444192282) (lf 1794139) (lf 2089179))) (node (node (node (lf 630829) (lf 3293453) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 12080783412) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738221944865) (lf 123709890896033)) (node (node (lf 6641530511650192507012) (lf 3391803) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (lf 40136939708425) (lf 57731139051561)) (node (node (lf 10805813403) (lf 3424615) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023607) (lf 139652204838996) (lf 66524816023607) (lf 66524816023607)) (lf 5704933443) (lf 16040943823)) (node (node (lf 1351717) (lf 1089608) (lf 1351717) (lf 1351717)) (lf 68723839311917) (lf 68725987057755) (lf 16980353213)))) (node (node (node (node (lf 286739) (lf 70927023808577) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 17046741118) (lf 125906229502117) (lf 125906229502117)) (lf 7084401006900703232156) (lf 123709890928845)) (node (node (lf 1433735) (lf 3244315) (lf 1433735) (lf 1433735)) (node (lf 1053944579064422562) (lf 15436226662) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595545776) (lf 59930162520101)) (node (node (lf 1253401) (lf 3408201) (lf 1253401) (lf 1253401)) (node (lf 3691405347) (lf 136351656640566) (lf 3691405347) (lf 3691405347)) (lf 1053962173263995074) (lf 59930564976683)) (node (node (lf 6375858207) (lf 3506547) (lf 6375858207) (lf 6375858207)) (node (lf 106115288719513) (lf 138553498501216) (lf 106115288719513) (lf 106115288719513)) (lf 14295793812) (lf 17248886993))) (node (node (node (lf 172037) (lf 17249050849) (lf 172037) (lf 172037)) (node (lf 88859811120685952352403462) (lf 12886007872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705591) (lf 69825498701911)) (node (node (lf 1812111379) (lf 3408169) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 10201251864) (lf 12685025453) (lf 12685025453)) (lf 1613893) (lf 1062977070777794724)) (node (node (lf 1269787) (lf 3473751) (lf 1269787) (lf 1269787)) (node (lf 103366442524836) (lf 116561118134336) (lf 103366442524836) (lf 103366442524836)) (lf 1695823) (lf 68726792429645)) (node (node (lf 53330676293661) (lf 3473789) (lf 53330676293661) (lf 53330676293661)) (node (lf 9150449853405433594024) (lf 139654889193596) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 8120885273) (lf 141303956185273))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 15704580202) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 105015911309471) (lf 1144037465621381278)) (node (node (lf 46732801155093) (lf 3473717) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 119858042454056) (lf 7449600047) (lf 7449600047)) (lf 1026937276964839556) (lf 1071984270166769830)) (node (node (lf 120407194820755) (lf 3514795) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465954168998) (lf 15704342600) (lf 104465954168998) (lf 104465954168998)) (lf 16040714443) (lf 9298226494919463764140)) (node (node (lf 2617548835) (lf 10201636888) (lf 2617548835) (lf 2617548835)) (lf 35738222026805) (lf 51133398278219) (lf 1794235))) (node (node (node (lf 1679505) (lf 3244303) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123400) (lf 12483436602) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 96718788228421268288176160) (lf 9445746397716005126304)) (node (node (lf 30238247673875) (lf 3309885) (lf 30238247673875) (lf 30238247673875)) (node (lf 11215908654132681342992) (lf 125356405981236) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1663051) (lf 136904835916005)) (node (node (lf 10805813397) (lf 3178857) (lf 10805813397) (lf 10805813397)) (node (lf 35737953542185) (lf 15435874390) (lf 35737953542185) (lf 35737953542185)) (lf 5839151123) (lf 16040911023)) (node (node (lf 55528894275619) (lf 1089622) (lf 55528894275619) (lf 55528894275619)) (lf 95509714830349899919622172) (lf 68725718605901) (lf 1153060608667254972)))) (node (node (node (node (lf 1204357) (lf 70926889394241) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1187975) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298010295745849426076) (lf 139103322218653)) (node (node (lf 1695919) (lf 3211553) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 16644186232) (lf 4094009387) (lf 4094009387)) (lf 9445602263833815416992) (lf 13134550210374361710628)) (node (node (lf 3825410069) (lf 3293515) (lf 3825410069) (lf 3825410069)) (node (lf 1482805) (lf 12482838586) (lf 1482805) (lf 1482805)) (lf 7315497035) (lf 58830516477995)) (node (node (lf 14966595743) (lf 3408249) (lf 14966595743) (lf 14966595743)) (node (lf 136901614297241) (lf 136354743648356) (lf 136901614297241) (lf 136901614297241)) (lf 52232641470487) (lf 1153052362330144944))) (node (node (node (lf 1220741) (lf 17249018049) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 14228185172) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672799) (lf 52232909938719)) (node (node (lf 5570224147) (lf 3162411) (lf 5570224147) (lf 5570224147)) (node (lf 15906349229) (lf 126454038577176) (lf 15906349229) (lf 15906349229)) (lf 55530505183301) (lf 61029808365607)) (node (node (lf 50031738724379) (lf 3391835) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163456660) (lf 125357211287616) (lf 846777897163456660) (lf 846777897163456660)) (lf 5302214727) (lf 13429788191944442740780)) (node (node (lf 123705863954589) (lf 3383707) (lf 123705863954589) (lf 123705863954589)) (lf 1531963) (lf 8120868937) (lf 16712007864))) (node (node (node (lf 756683911430455428) (lf 3514795) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 89464347826477860678582280) (lf 16912539772) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7084410014100092207262) (lf 8657838175)) (node (node (lf 117108257235091) (lf 3408183) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 128654135607336) (lf 16040468655) (lf 16040468655)) (lf 56630687899719) (lf 66527500755045)) (node (node (lf 2214830107) (lf 3375461) (lf 2214830107) (lf 2214830107)) (node (lf 104465886920854) (lf 14227783764) (lf 104465886920854) (lf 104465886920854)) (lf 8781650092566125297862) (lf 61030076833839)) (node (node (lf 3422871587) (lf 12080685108) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 12765570287955625000986) (lf 70926889492541))) (node (node (node (lf 918828892453732484) (lf 3490067) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831894059) (lf 1187912) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421857) (lf 7181475939)) (node (node (lf 47832447000599) (lf 3375425) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702697) (lf 138550545711156) (lf 11879702697) (lf 11879702697)) (lf 58829979639883) (lf 136904835915945)) (node (node (lf 14832345237) (lf 3457387) (lf 14832345237) (lf 14832345237)) (node (lf 66524279119913) (lf 17046683734) (lf 66524279119913) (lf 66524279119913)) (lf 1744981) (lf 140203773452463)) (node (node (lf 55528894341157) (lf 15033475168) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472891) (lf 68725987057693) (lf 1720445434923434078)))) (node (node (node (node (lf 1335431) (lf 141304358969569) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 11275395112) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244511) (lf 9298167940976811278492)) (node (node (lf 401425) (lf 3178789) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 17046839422) (lf 7315267629) (lf 7315267629)) (lf 5570601027) (lf 130307766132901)) (node (node (lf 88520954929289) (lf 3211601) (lf 88520954929289) (lf 88520954929289)) (node (lf 11363464596172608782372) (lf 123157785346106) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 13758980293) (lf 13355938164155175485482)) (node (node (lf 12819095703) (lf 3506553) (lf 12819095703) (lf 12819095703)) (node (lf 101716973658265) (lf 136354877866086) (lf 101716973658265) (lf 101716973658265)) (lf 5839167561) (lf 1153051262549885104))) (node (node (node (lf 73735) (lf 3162371) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 14630838362) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405471) (lf 69825364418591)) (node (node (lf 10134659219) (lf 3309867) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 139648178307096) (lf 3288719399) (lf 3288719399)) (lf 117111747289283) (lf 13208337187768711561254)) (node (node (lf 10404224882845128286226) (lf 3178845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579666835947558) (lf 138551351017536) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449731143) (lf 15906726061)) (node (node (lf 106113677893785) (lf 3539327) (lf 106113677893785) (lf 106113677893785)) (lf 11584834534455804051498) (lf 6510157849) (lf 2072811))) (node (node (node (lf 368645) (lf 3178765) (lf 368645) (lf 368645)) (node (lf 128104984289447) (lf 10201735192) (lf 128104984289447) (lf 128104984289447)) (lf 9371810785588483047582) (lf 141302345490653)) (node (node (lf 99516339658901) (lf 3178809) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 100067638165556) (lf 12819226791) (lf 12819226791)) (lf 127007486173379) (lf 66527500754985)) (node (node (lf 6241394717) (lf 3506533) (lf 6241394717) (lf 6241394717)) (node (lf 31339772813337) (lf 126458065109076) (lf 31339772813337) (lf 31339772813337)) (lf 15101206733) (lf 69826438291503)) (node (node (lf 11208532131) (lf 12483338298) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 14967087323) (lf 1711438235534327868))) (node (node (node (lf 253959) (lf 3227925) (lf 253959) (lf 253959)) (node (lf 96218878664867) (lf 1187926) (lf 96218878664867) (lf 96218878664867)) (lf 106115691323553) (lf 6913024067)) (node (node (lf 84023517438318590189256710) (lf 3547567) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953460909) (lf 12214403126) (lf 12953460909) (lf 12953460909)) (lf 12175328519692063703115) (lf 16712016041)) (node (node (lf 2214846491) (lf 3285391) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023577) (lf 128657491050586) (lf 66524816023577) (lf 66524816023577)) (lf 46734814781461) (lf 16040927441)) (node (node (lf 99517145063587) (lf 15436128358) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021021) (lf 105181121531399715324264476) (lf 1720444884026638398))))) (node (node (node (node (node (lf 155655) (lf 70927023841377) (lf 155655) (lf 155655)) (node (lf 99517413531813) (lf 16912449541) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472861) (lf 121510733455565)) (node (node (lf 1433745) (lf 3424537) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 15301640209) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728417) (lf 1876069)) (node (node (lf 711652314142883974) (lf 3227973) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187619) (lf 125356540198966) (lf 3557187619) (lf 3557187619)) (lf 981897982156300482) (lf 61030211084331)) (node (node (lf 6375596059) (lf 3391859) (lf 6375596059) (lf 6375596059)) (node (lf 101717107974297) (lf 126458870415456) (lf 101717107974297) (lf 101717107974297)) (lf 14765695172) (lf 15906709713))) (node (node (node (lf 873787397950718084) (lf 17249050873) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540203047) (lf 12482723847) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956063) (lf 53332690034767)) (node (node (lf 1712273) (lf 3227943) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 105563317338136) (lf 12684992683) (lf 12684992683)) (lf 13624713411) (lf 1062977070777794724)) (node (node (lf 828746454143238280) (lf 3359063) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916265447589) (lf 138550948364346) (lf 103916265447589) (lf 103916265447589)) (lf 15906480325) (lf 59930565189677)) (node (node (lf 35736342749209) (lf 3391869) (lf 35736342749209) (lf 35736342749209)) (node (lf 136902151184537) (lf 139653681234026) (lf 136902151184537) (lf 136902151184537)) (lf 6510272537) (lf 2039929))) (node (node (node (lf 1237127) (lf 3260675) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 15435874311) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117039) (lf 140202833862863)) (node (node (lf 29138736029715) (lf 3375413) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468971) (lf 11274879016) (lf 7449468971) (lf 7449468971)) (lf 1026932878448541828) (lf 131407143297191)) (node (node (lf 120407060603027) (lf 3342687) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091735) (lf 15033172040) (lf 105015777091735) (lf 105015777091735)) (lf 14966989007) (lf 16980484269)) (node (node (lf 8264866511433774596240) (lf 1089543) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12819341499) (lf 52233044189267) (lf 2089147))) (node (node (node (lf 9887797121271134814212) (lf 3326221) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 12214255633) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 96716463925156082222497824) (lf 1153045214564942032)) (node (node (lf 7822122132367603810436) (lf 3440955) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 12080300084) (lf 35737416622121) (lf 35737416622121)) (lf 5436416069) (lf 66527500509225)) (node (node (lf 10537361557) (lf 3457383) (lf 10537361557) (lf 10537361557)) (node (lf 31339772715033) (lf 14630469718) (lf 31339772715033) (lf 31339772715033)) (lf 5704933395) (lf 16040943791)) (node (node (lf 29139809902627) (lf 14227767301) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311901) (lf 51133398294605) (lf 141304224653533)))) (node (node (node (node (lf 548883) (lf 70927023611969) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 139271) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401697964) (lf 139103322218709)) (node (node (lf 1695879) (lf 3277083) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 15704342545) (lf 1417261) (lf 1417261)) (lf 9445602264933595545760) (lf 59930430971941)) (node (node (lf 18143619768341) (lf 3424585) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405331) (lf 138550679928886) (lf 3691405331) (lf 3691405331)) (lf 5436448843) (lf 61030076801099)) (node (node (lf 86441664369572614550798358) (lf 3539315) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136902151184567) (lf 139653010145376) (lf 136902151184567) (lf 136902151184567)) (lf 120960574849172) (lf 17248886961))) (node (node (node (lf 303109) (lf 17249050817) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 589831) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705583) (lf 69825498701903)) (node (node (lf 3422724115) (lf 3424553) (lf 3422724115) (lf 3422724115)) (node (lf 15906250925) (lf 119856968712216) (lf 15906250925) (lf 15906250925)) (lf 55530236715075) (lf 1892455)) (node (node (lf 32437673631771) (lf 3490135) (lf 32437673631771) (lf 32437673631771)) (node (lf 103366442524820) (lf 12885606464) (lf 103366442524820) (lf 103366442524820)) (lf 5436465227) (lf 68726792429613)) (node (node (lf 53330676293657) (lf 3506557) (lf 53330676293657) (lf 53330676293657)) (lf 9150418326558640242840) (lf 6510256201) (lf 17181909224))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678582308) (lf 16643981319) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866551) (lf 1144036915530023070)) (node (node (lf 46732801187861) (lf 3506485) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 123156577386536) (lf 11879702699) (lf 11879702699)) (lf 56629748359235) (lf 127558852591782)) (node (node (lf 837756402579759250) (lf 3195235) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104465954168982) (lf 16643981384) (lf 104465954168982) (lf 104465954168982)) (lf 14966972615) (lf 1957999)) (node (node (lf 2885984291) (lf 11274616837) (lf 2885984291) (lf 2885984291)) (lf 35738222026797) (lf 51133398278171) (lf 1144052859522465978))) (node (node (node (lf 1417373) (lf 3260687) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 12885426193) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 96718788228421268019740704) (lf 1153045214564843680)) (node (node (lf 47830433718291) (lf 3162431) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751783085) (lf 126455917625396) (lf 106114751783085) (lf 106114751783085)) (lf 58829040083011) (lf 128108608659625)) (node (node (lf 12684894365) (lf 3359083) (lf 12684894365) (lf 12684894365)) (node (lf 35737953542169) (lf 15704342614) (lf 35737953542169) (lf 35737953542169)) (lf 6107586627) (lf 17114718415)) (node (node (lf 29140078370853) (lf 14630469637) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187765) (lf 68725718605853) (lf 2089087)))) (node (node (node (node (lf 1335429) (lf 70926620958785) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 10200743943) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808193998979228) (lf 139103053717709)) (node (node (lf 927837191354318982) (lf 3277089) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 16912449553) (lf 7315234859) (lf 7315234859)) (lf 1597507) (lf 13134568224772871192612)) (node (node (lf 84626873552489231146975240) (lf 3342667) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33538661834789) (lf 116560715481146) (lf 33538661834789) (lf 33538661834789)) (lf 6241755205) (lf 13355938164705535475786)) (node (node (lf 10671579287) (lf 3424633) (lf 10671579287) (lf 10671579287)) (node (lf 106115288703145) (lf 138553766936676) (lf 106115288703145) (lf 106115288703145)) (lf 52232641372183) (lf 1071986469257216176))) (node (node (node (lf 1351813) (lf 141303956119745) (lf 1351813) (lf 1351813)) (node (lf 100617059360931) (lf 704519) (lf 100617059360931) (lf 100617059360931)) (lf 96111964126363120197550110) (lf 69825364451407)) (node (node (lf 3422773267) (lf 3195179) (lf 3422773267) (lf 3422773267)) (node (lf 8707709976289488486564) (lf 128653061865496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042054213) (lf 61029808136231)) (node (node (lf 32437673615379) (lf 3440987) (lf 32437673615379) (lf 32437673615379)) (node (lf 1499191) (lf 126456722931776) (lf 1499191) (lf 1499191)) (lf 6375989323) (lf 15906726117)) (node (node (lf 106113677910169) (lf 3408255) (lf 106113677910169) (lf 106113677910169)) (lf 34638710399019) (lf 5704851481) (lf 140754200363192))) (node (node (node (lf 237585) (lf 3547567) (lf 237585) (lf 237585)) (node (lf 89464347826477860678565896) (lf 17046683655) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9371810785588751548590) (lf 6510321697)) (node (node (lf 99516339626131) (lf 3424567) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 136350717116456) (lf 11745452199) (lf 11745452199)) (lf 56630687883331) (lf 57731273498697)) (node (node (lf 1946378261) (lf 3391845) (lf 1946378261) (lf 1946378261)) (node (lf 1515577) (lf 119860995244116) (lf 1515577) (lf 1515577)) (lf 1712209) (lf 69826438324303)) (node (node (lf 3422904355) (lf 12214255621) (lf 3422904355) (lf 3422904355)) (lf 33539064504349) (lf 12765570287955624935450) (lf 68726792364093))) (node (node (node (lf 253969) (lf 3522835) (lf 253969) (lf 253969)) (node (lf 58827831861283) (lf 14227767313) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744829) (lf 6778806339)) (node (node (lf 47832446984211) (lf 3408193) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953460911) (lf 139650057355316) (lf 12953460911) (lf 12953460911)) (lf 58829979607107) (lf 16712016101)) (node (node (lf 14832607389) (lf 3195245) (lf 14832607389) (lf 14832607389)) (node (lf 66524279119897) (lf 123159932829786) (lf 66524279119897) (lf 66524279119897)) (lf 5704933397) (lf 9372022478413690945710)) (node (node (lf 88253503491431971867082756) (lf 15301640197) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665325) (lf 68725718556749) (lf 1720445434923434046)))) (node (node (node (node (lf 1597575) (lf 141304358969537) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 12080021511) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956091) (lf 9298154428528259072156)) (node (node (lf 663569) (lf 3227941) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 92369177608216) (lf 4094009381) (lf 4094009381)) (lf 5033746499) (lf 128108474179749)) (node (node (lf 101715631349909) (lf 3227987) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363464596172608782356) (lf 125356808634426) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832738507) (lf 1071986469458493610)) (node (node (lf 14966579351) (lf 3539321) (lf 14966579351) (lf 14966579351)) (node (lf 136901614280873) (lf 138553901154406) (lf 136901614280873) (lf 136901614280873)) (lf 8120885333) (lf 811091))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 6715398561535624495238) (lf 15033171975) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117051) (lf 105784551419033653416149022)) (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 98967321215016) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 13208364209916567142438)) (node (node (lf 10404368998033204142098) (lf 3277149) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835947542) (lf 139650862661696) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449862223) (lf 16980484325)) (node (node (lf 123705863938201) (lf 3178881) (lf 123705863938201) (lf 123705863938201)) (lf 11584834534455804051482) (lf 8120967193) (lf 2072795))) (node (node (node (lf 630789) (lf 3195149) (lf 630789) (lf 630789)) (node (lf 128105521160359) (lf 11274616849) (lf 128105521160359) (lf 128105521160359)) (lf 9371806279240076607646) (lf 123710025113761)) (node (node (lf 117108525703317) (lf 3211577) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 102266661453876) (lf 16040452263) (lf 16040452263)) (lf 113263053914246) (lf 57731273269289)) (node (node (lf 4093878293) (lf 3539301) (lf 4093878293) (lf 4093878293)) (node (lf 66524279136309) (lf 128657088397396) (lf 66524279136309) (lf 66524279136309)) (lf 1008921229322190992) (lf 13503516619794991923246)) (node (node (lf 11476967587) (lf 12885426181) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 999920078253801626) (lf 14020102025498287898684))) (node (node (node (lf 385055) (lf 3277077) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 14630469649) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744801) (lf 6913024035)) (node (node (lf 87421443301523) (lf 3391811) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953460905) (lf 116560447045686) (lf 12953460905) (lf 12953460905)) (lf 113813212455107) (lf 1117020816129425576)) (node (node (lf 4228128799) (lf 3309935) (lf 4228128799) (lf 4228128799)) (node (lf 66524279021593) (lf 136354072559706) (lf 66524279021593) (lf 66524279021593)) (lf 6241820741) (lf 16040927409)) (node (node (lf 125905424130211) (lf 15704342533) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138605) (lf 123709890978005) (lf 140203773386943))))) (node (node (node (node (node (lf 286727) (lf 70927023841345) (lf 286727) (lf 286727)) (node (lf 125905692598437) (lf 16912523388) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971885) (lf 139103053766869)) (node (node (lf 1695889) (lf 3162395) (lf 1695889) (lf 1695889)) (node (lf 1053944579064430763) (lf 15302008932) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115288670369) (lf 59930430972003)) (node (node (lf 819742003801809030) (lf 3342661) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3557187603) (lf 126456051843126) (lf 3557187603) (lf 3557187603)) (lf 1053955576194228418) (lf 59930565173323)) (node (node (lf 4228112407) (lf 3424627) (lf 4228112407) (lf 4228112407)) (node (lf 136901614297269) (lf 128657893703776) (lf 136901614297269) (lf 136901614297269)) (lf 120960574849172) (lf 17248919761))) (node (node (node (lf 1089541) (lf 141304224751841) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 12483354682) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148527) (lf 69825498701915)) (node (node (lf 1204243) (lf 3309863) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 10201137176) (lf 15906218155) (lf 15906218155)) (lf 13624729795) (lf 127558718357668)) (node (node (lf 828750302635278472) (lf 3408215) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103916265447573) (lf 139650460008506) (lf 103916265447573) (lf 103916265447573)) (lf 15906611405) (lf 68726792478797)) (node (node (lf 53330676293663) (lf 3416479) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614182553) (lf 138555109113976) (lf 136901614182553) (lf 136901614182553)) (lf 8120885321) (lf 70926621024313))) (node (node (node (lf 1368199) (lf 3293443) (lf 1368199) (lf 1368199)) (node (lf 57727112241189) (lf 15436144742) (lf 57727112241189) (lf 57727112241189)) (lf 140200686117023) (lf 140202833862815)) (node (node (lf 46732801122323) (lf 3391797) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 116559507521576) (lf 4228243495) (lf 4228243495)) (lf 1026937276495052932) (lf 130857454854342)) (node (node (lf 120409073885339) (lf 3408225) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107859607) (lf 15301640264) (lf 101717107859607) (lf 101717107859607)) (lf 16040730831) (lf 139104127590605)) (node (node (lf 8265006124671624773776) (lf 1089553) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 855787295844155546) (lf 52233044189259) (lf 1925339))) (node (node (node (lf 1286289) (lf 3162383) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 12215001142) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 96718788228421268288241712) (lf 1013431976714698912)) (node (node (lf 7822230220957683957892) (lf 3506491) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416605737) (lf 119858847760436) (lf 35737416605737) (lf 35737416605737)) (lf 4899512329) (lf 13282196222757367775272)) (node (node (lf 12684861595) (lf 3506535) (lf 12684861595) (lf 12684861595)) (node (lf 66524279136297) (lf 15033172054) (lf 66524279136297) (lf 66524279136297)) (lf 6107619411) (lf 17114718439)) (node (node (lf 55528088969251) (lf 14228168788) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810925) (lf 68725718605909) (lf 141304224522429)))) (node (node (node (node (lf 548899) (lf 70926889590881) (lf 548899) (lf 548899)) (node (lf 8412490009117514285188) (lf 1187847) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401697948) (lf 123709890928797)) (node (node (lf 1433759) (lf 3522847) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 15704662122) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595480224) (lf 13134568226422340206660)) (node (node (lf 1677910037) (lf 3162443) (lf 1677910037) (lf 1677910037)) (node (lf 3959840803) (lf 139650191573046) (lf 3959840803) (lf 3959840803)) (lf 5167996997) (lf 61030076801067)) (node (node (lf 10805829787) (lf 3252619) (lf 10805829787) (lf 10805829787)) (node (lf 101717107875993) (lf 126459138850916) (lf 101717107875993) (lf 101717107875993)) (lf 120960574849172) (lf 15638077617))) (node (node (node (lf 565253) (lf 141304224555201) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 1105992) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705567) (lf 69825498701855)) (node (node (lf 5570207763) (lf 3457321) (lf 5570207763) (lf 5570207763)) (node (lf 12684992677) (lf 123155503644696) (lf 12684992677) (lf 12684992677)) (lf 55530505150531) (lf 61029942616163)) (node (node (lf 32437539397651) (lf 3342681) (lf 32437539397651) (lf 32437539397651)) (node (lf 101167217803412) (lf 119859653066816) (lf 101167217803412) (lf 101167217803412)) (lf 6376005711) (lf 13429720636300764741676)) (node (node (lf 87045020344130017658339344) (lf 3539325) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9150449853405433495704) (lf 8120967253) (lf 140754200363192))) (node (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347790445215167578120) (lf 16644104312) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551833775) (lf 1843297)) (node (node (lf 83417800140907063963435012) (lf 3522869) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 125355600674856) (lf 11879702695) (lf 11879702695)) (lf 47834058006599) (lf 130857387475110)) (node (node (lf 981871590655615122) (lf 3228003) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101167352037526) (lf 16912449608) (lf 101167352037526) (lf 101167352037526)) (lf 16040714439) (lf 69826438324327)) (node (node (lf 6644080675) (lf 11275378728) (lf 6644080675) (lf 6644080675)) (lf 35738222026781) (lf 52232909905995) (lf 2072701))) (node (node (node (lf 1679517) (lf 3293455) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 12886089792) (lf 1400875) (lf 1400875)) (lf 96718788228420168508112928) (lf 1153045214430625952)) (node (node (lf 30238650343447) (lf 3277119) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702701) (lf 128654940913716) (lf 11879702701) (lf 11879702701)) (lf 58829979623499) (lf 16712016103)) (node (node (lf 14832378013) (lf 3391851) (lf 14832378013) (lf 14832378013)) (node (lf 66524816023605) (lf 16643981398) (lf 66524816023605) (lf 66524816023605)) (lf 6107586579) (lf 17114718383)) (node (node (lf 55528357437477) (lf 14630821978) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187757) (lf 68725987057749) (lf 70927023726655)))) (node (node (node (node (lf 1597573) (lf 14167680482238152835136) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 10201653272) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 139103053717661)) (node (node (lf 139273) (lf 3359011) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 16912621692) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 13134568226422339960868)) (node (node (lf 84122774184073) (lf 3457359) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538661834773) (lf 12482953274) (lf 33538661834773) (lf 33538661834773)) (lf 7315497029) (lf 13355938164705535475754)) (node (node (lf 12819095707) (lf 3449251) (lf 12819095707) (lf 12819095707)) (node (lf 106115288703129) (lf 139653278580836) (lf 106115288703129) (lf 106115288703129)) (lf 12617996332616565440534) (lf 1153052362329948336))) (node (node (node (lf 1613957) (lf 17248821441) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 1106006) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405495) (lf 69825364451359)) (node (node (lf 5570256915) (lf 3244331) (lf 5570256915) (lf 5570256915)) (node (lf 1433647) (lf 136349643374616) (lf 1433647) (lf 1433647)) (lf 55531042086981) (lf 13208364209916567371846)) (node (node (lf 50031738740763) (lf 3490139) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772698647) (lf 128655746220096) (lf 31339772698647) (lf 31339772698647)) (lf 7449731147) (lf 16980484331)) (node (node (lf 123705863954585) (lf 3441023) (lf 123705863954585) (lf 123705863954585)) (lf 34638710399003) (lf 8120868889) (lf 140754200363192))) (node (node (node (lf 368657) (lf 3383707) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 17046757502) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751548574) (lf 106390194929471084095471648)) (node (node (lf 117108525670547) (lf 3473719) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 138549740404776) (lf 12819226795) (lf 12819226795)) (lf 56630687948871) (lf 57731273498665)) (node (node (lf 6241361947) (lf 3424613) (lf 6241361947) (lf 6241361947)) (node (lf 35737953558581) (lf 123159530176596) (lf 35737953558581) (lf 35737953558581)) (lf 12396576851988690042896) (lf 69826438324271)) (node (node (lf 6644129827) (lf 12214902838) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 12765561280206010400794) (lf 1711438235534458972))) (node (node (node (lf 385041) (lf 3178773) (lf 385041) (lf 385041)) (node (lf 10994520702001000833058) (lf 14228267092) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691389105) (lf 6778806307)) (node (node (lf 47832447049751) (lf 3440961) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751766697) (lf 102266795671606) (lf 106114751766697) (lf 106114751766697)) (lf 12175256455500821782594) (lf 15638241449)) (node (node (lf 8117414157133615939732) (lf 3309933) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953443865) (lf 125358956118106) (lf 35737953443865) (lf 35737953443865)) (lf 51132995625029) (lf 17248936173)) (node (node (lf 88255274378863047984037892) (lf 15301910628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665309) (lf 68725718556701) (lf 1720445434923302974)))) (node (node (node (node (lf 1335443) (lf 17249067233) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 12080701492) (lf 56628003282983) (lf 56628003282983)) (lf 35738356211743) (lf 9298167940976408625308)) (node (node (lf 1187977) (lf 3309861) (lf 1187977) (lf 1187977)) (node (lf 7315234853) (lf 98966247473176) (lf 7315234853) (lf 7315234853)) (lf 6644392003) (lf 130307497435301)) (node (node (lf 6789122479188201341064) (lf 3391829) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363446580124630417428) (lf 126456320278586) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432133) (lf 1941613)) (node (node (lf 14966841503) (lf 3187075) (lf 14966841503) (lf 14966841503)) (node (lf 136901614280857) (lf 139653412798566) (lf 136901614280857) (lf 136901614280857)) (lf 5839167513) (lf 811059))) (node (node (node (lf 319495) (lf 3195139) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 15033491552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691372719) (lf 123710025195727)) (node (node (lf 10403111059) (lf 3211569) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 100066832859176) (lf 7449485359) (lf 7449485359)) (lf 125908377182403) (lf 13208364209366475784230)) (node (node (lf 87421711769747) (lf 3342685) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437233557518980268054) (lf 14227767368) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 100949364644900102929465414) (lf 15906676941)) (node (node (lf 123708011454621) (lf 3211649) (lf 123708011454621) (lf 123708011454621)) (lf 11584834534455803985946) (lf 8120770585) (lf 2072763))) (node (node (node (lf 368669) (lf 3244301) (lf 368669) (lf 368669)) (node (lf 128104447402121) (lf 11275477032) (lf 128104447402121) (lf 128104447402121)) (lf 1581121) (lf 141302345490593)) (node (node (lf 117110136316053) (lf 3277113) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 105565196386356) (lf 16040583343) (lf 16040583343)) (lf 126457193447558) (lf 66527500738633)) (node (node (lf 6241361941) (lf 3359079) (lf 6241361941) (lf 6241361941)) (node (lf 35737953558569) (lf 136353669906516) (lf 35737953558569) (lf 35737953558569)) (lf 5839167571) (lf 16040943847)) (node (node (lf 11476983971) (lf 12885991488) (lf 11476983971) (lf 11476983971)) (lf 35738221977629) (lf 1810525) (lf 1711436585126035516))) (node (node (node (lf 647215) (lf 3293461) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 14630920282) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171361) (lf 7181459523)) (node (node (lf 100615582834835) (lf 3457347) (lf 100615582834835) (lf 100615582834835)) (node (lf 7084346957107568115856) (lf 12214517814) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410282221763) (lf 1925227)) (node (node (lf 6375612447) (lf 3342703) (lf 6375612447) (lf 6375612447)) (node (lf 94300641436780481776779288) (lf 138553095848026) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 6241820693) (lf 17248936113)) (node (node (lf 99517413499043) (lf 15704563818) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138589) (lf 123709890977997) (lf 1153061708313116862))))) (node (node (node (node (node (lf 548871) (lf 70927023808609) (lf 548871) (lf 548871)) (node (lf 125906229469349) (lf 17046683653) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971869) (lf 121510733455517)) (node (node (lf 1302663) (lf 3195163) (lf 1302663) (lf 1302663)) (node (lf 1053944578930204834) (lf 15435874321) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7121298999747529801888) (lf 57731139264549)) (node (node (lf 819742003734659206) (lf 3227975) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959873587) (lf 128655075131446) (lf 3959873587) (lf 3959873587)) (lf 1053962173398221003) (lf 59930565173291)) (node (node (lf 6375596055) (lf 3473779) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719529) (lf 136354475212896) (lf 106115288719529) (lf 106115288719529)) (lf 14765695124) (lf 15906513073))) (node (node (node (lf 73733) (lf 141304224751809) (lf 73733) (lf 73733)) (node (lf 88859811084653856798556166) (lf 12885426183) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 34638576148511) (lf 53332690034719)) (node (node (lf 1543675923) (lf 3375401) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 116558433779736) (lf 11879686309) (lf 11879686309)) (lf 111063963566275) (lf 129757741613220)) (node (node (lf 828750302635262088) (lf 3424599) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 103915996881045) (lf 12885491776) (lf 103915996881045) (lf 103915996881045)) (lf 8707854109071898132676) (lf 68726792478765)) (node (node (lf 35736342732825) (lf 3441021) (lf 35736342732825) (lf 35736342732825)) (node (lf 7084382990303170461848) (lf 139654620758136) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 5839069209) (lf 1693423836756508728))) (node (node (node (lf 1630343) (lf 3326211) (lf 1630343) (lf 1630343)) (node (lf 57727649128485) (lf 15704342535) (lf 57727649128485) (lf 57727649128485)) (lf 105015911309487) (lf 1008928926708908190)) (node (node (lf 29139004497941) (lf 3424565) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 11274993704) (lf 7449468967) (lf 7449468967)) (lf 8412670172895966150788) (lf 130857454854310)) (node (node (lf 102815008776339) (lf 3490145) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642742935) (lf 15435874376) (lf 105015642742935) (lf 105015642742935)) (lf 13893198023) (lf 139104127590573)) (node (node (lf 1335331) (lf 10200743941) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 52233044189211) (lf 1925307))) (node (node (node (lf 1417361) (lf 3211535) (lf 1417361) (lf 1417361)) (node (lf 8560118005452542083208) (lf 12482723857) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 96718788228421268288241696) (lf 1153045214564941984)) (node (node (lf 1237015) (lf 3522875) (lf 1237015) (lf 1237015)) (node (lf 11215841098488869093392) (lf 123157382692916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 99135754491495030974873608) (lf 15638257893)) (node (node (lf 14832345243) (lf 3539303) (lf 14832345243) (lf 14832345243)) (node (lf 66524279136281) (lf 15301640278) (lf 66524279136281) (lf 66524279136281)) (lf 5839151171) (lf 16040911055)) (node (node (lf 29140078338083) (lf 704517) (lf 29140078338083) (lf 29140078338083)) (lf 68723570810909) (lf 51133398294557) (lf 139104127525053)))) (node (node (node (node (lf 9518817198302440767492) (lf 70926889590849) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526037914533249156) (lf 1105937) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401632412) (lf 139103322218701)) (node (node (lf 1695903) (lf 3178785) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 16643981329) (lf 3020251173) (lf 3020251173)) (lf 9445602264933327044768) (lf 13134568226422340206628)) (node (node (lf 2214797333) (lf 3195211) (lf 2214797333) (lf 2214797333)) (node (lf 3959840787) (lf 105565599039546) (lf 3959840787) (lf 3959840787)) (lf 6241755211) (lf 61030076604459)) (node (node (lf 10805829783) (lf 3375481) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297257) (lf 128658162139236) (lf 136901614297257) (lf 136901614297257)) (lf 5839052823) (lf 1153052362330144976))) (node (node (node (lf 1122437) (lf 17249018081) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 14227767303) (lf 127005338443943) (lf 127005338443943)) (lf 69823216672815) (lf 69825364451415)) (node (node (lf 1812127763) (lf 3522857) (lf 1812127763) (lf 1812127763)) (node (lf 15906218149) (lf 125354526933016) (lf 15906218149) (lf 15906218149)) (lf 55531042021443) (lf 61029942616103)) (node (node (lf 50029725442067) (lf 3359067) (lf 50029725442067) (lf 50029725442067)) (node (lf 103366241058964) (lf 123158187999296) (lf 103366241058964) (lf 103366241058964)) (lf 7449747535) (lf 13429788191944845393964)) (node (node (lf 87046200935750735069642768) (lf 3359103) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9150449853405299277976) (lf 6510256153) (lf 17181909176))) (node (node (node (lf 684626317392527492) (lf 3482023) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 89464347826474012186542088) (lf 16912449543) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551833759) (lf 6510338141)) (node (node (lf 83418980732527781374738436) (lf 3359031) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 126455112319016) (lf 12819243183) (lf 12819243183)) (lf 56630151028807) (lf 1908841)) (node (node (lf 1286173) (lf 3260771) (lf 1286173) (lf 1286173)) (node (lf 855785096552431766) (lf 17046683720) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040845519) (lf 61030076833871)) (node (node (lf 2886000675) (lf 12080021509) (lf 2886000675) (lf 2886000675)) (lf 68723839311931) (lf 12765570287955625001034) (lf 70926889492573))) (node (node (node (lf 1679533) (lf 3326223) (lf 1679533) (lf 1679533)) (node (lf 58827831877675) (lf 589841) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421881) (lf 6913040483)) (node (node (lf 47830836387863) (lf 3350935) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783081) (lf 136351522422836) (lf 106114751783081) (lf 106114751783081)) (lf 58829174300739) (lf 15638257833)) (node (node (lf 12684861589) (lf 3441003) (lf 12684861589) (lf 12684861589)) (node (lf 31339638497305) (lf 16912449622) (lf 31339638497305) (lf 31339638497305)) (lf 102157552558725185994768402) (lf 140203773452495)) (node (node (lf 55528894308389) (lf 15033171973) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187741) (lf 68725987057741) (lf 69826438225983)))) (node (node (node (node (lf 1204359) (lf 17249067257) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 11274616839) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244535) (lf 8265136760400524181660)) (node (node (lf 270353) (lf 3457315) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 17046683665) (lf 4094042157) (lf 4094042157)) (lf 5033730115) (lf 130307766132933)) (node (node (lf 101715094462613) (lf 3178833) (lf 101715094462613) (lf 101715094462613)) (node (lf 29140480991253) (lf 119859250413626) (lf 29140480991253) (lf 29140480991253)) (lf 7315628109) (lf 13355929156955920744490)) (node (node (lf 14966579355) (lf 3473785) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184565) (lf 128658296356966) (lf 136902151184565) (lf 136902151184565)) (lf 6510272597) (lf 1153052362061512880))) (node (node (node (lf 1105927) (lf 9482770506747171569856) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 14630469639) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405487) (lf 69825364418639)) (node (node (lf 82814444134824463330082835) (lf 3260715) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719403) (lf 138548666662936) (lf 3288719403) (lf 3288719403)) (lf 97926090784102505085681668) (lf 13208364209916567371814)) (node (node (lf 50031738707987) (lf 3539291) (lf 50031738707987) (lf 50031738707987)) (node (lf 30239992635415) (lf 136352327729216) (lf 30239992635415) (lf 30239992635415)) (lf 6375989319) (lf 15906726093)) (node (node (lf 123708011454623) (lf 3473791) (lf 123708011454623) (lf 123708011454623)) (lf 34638576050203) (lf 8120967241) (lf 2089213))) (node (node (node (lf 630801) (lf 3211529) (lf 630801) (lf 630801)) (node (lf 101716705222823) (lf 10200743953) (lf 101716705222823) (lf 101716705222823)) (lf 9371810785588751483038) (lf 123710025212113)) (node (node (lf 117110136283283) (lf 3522871) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 139649252048936) (lf 16040452267) (lf 16040452267)) (lf 98531217785703672605851654) (lf 66527500755017)) (node (node (lf 2214830101) (lf 3457381) (lf 2214830101) (lf 2214830101)) (node (lf 31339772813353) (lf 125358553464916) (lf 31339772813353) (lf 31339772813353)) (lf 15101206735) (lf 69826438291535)) (node (node (lf 87650737709102135901454371) (lf 12482723845) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860077) (lf 12765570287405265141786) (lf 1711438235534458940))) (node (node (node (lf 647185) (lf 3195157) (lf 647185) (lf 647185)) (node (lf 10994736874783114616866) (lf 704529) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744825) (lf 7181492323)) (node (node (lf 84022336846697872777953286) (lf 3522881) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686313) (lf 105565330604086) (lf 11879686313) (lf 11879686313)) (lf 12175328513094859710530) (lf 136904835899561)) (node (node (lf 1302559) (lf 3342701) (lf 1302559) (lf 1302559)) (node (lf 66524816023593) (lf 126458467762266) (lf 66524816023593) (lf 66524816023593)) (lf 51132995624981) (lf 16040960209)) (node (node (lf 88255274414894044026257412) (lf 15435874309) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021037) (lf 105180088500219139439820828) (lf 14093889002892771967038)))) (node (node (node (node (lf 1597587) (lf 17249067201) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 12214255623) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956087) (lf 1826911)) (node (node (lf 1319057) (lf 3162407) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 100065759117336) (lf 7315365933) (lf 7315365933)) (lf 97322144410151951708749891) (lf 129757943210180)) (node (node (lf 720660063086346376) (lf 3424597) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11363464594523139899412) (lf 128655343566906) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906513101) (lf 68726792478821)) (node (node (lf 8191210140627843104918) (lf 3219847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288604825) (lf 136355146301546) (lf 106115288604825) (lf 106115288604825)) (lf 6510272585) (lf 679987))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 8486322024707362447494) (lf 15301640199) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691372703) (lf 140202833862875)) (node (node (lf 84672462880915) (lf 3260721) (lf 84672462880915) (lf 84672462880915)) (node (lf 3154468903) (lf 102265856147496) (lf 3154468903) (lf 3154468903)) (lf 125908377247941) (lf 131407277777095)) (node (node (lf 120407194837147) (lf 3277151) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835849238) (lf 704584) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027448523) (lf 15906676909)) (node (node (lf 123708011454617) (lf 3244417) (lf 123708011454617) (lf 123708011454617)) (lf 11584825526706189451290) (lf 12691792315561036808216) (lf 2089195))) (node (node (node (lf 630813) (lf 3260685) (lf 630813) (lf 630813)) (node (lf 128105521225897) (lf 12080021521) (lf 128105521225897) (lf 128105521225897)) (lf 70922862583865) (lf 141302345474257)) (node (node (lf 117110136348821) (lf 3359035) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 12080185396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 126457663250566) (lf 66527500738601)) (node (node (lf 6241624093) (lf 3408231) (lf 6241624093) (lf 6241624093)) (node (lf 35737953558553) (lf 138552693194836) (lf 35737953558553) (lf 35737953558553)) (lf 6107603027) (lf 17114718443)) (node (node (lf 93469629776035) (lf 589829) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311925) (lf 53332555817045) (lf 16980484285))) (node (node (node (lf 9961593105864873607174) (lf 3227927) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 15033171985) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728441) (lf 7181459491)) (node (node (lf 100615985504407) (lf 3178821) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691421747) (lf 119858981978166) (lf 3691421747) (lf 3691421747)) (lf 129206375243971) (lf 61030211084387)) (node (node (lf 2080595991) (lf 3482023) (lf 2080595991) (lf 2080595991)) (node (lf 106115288719541) (lf 139652607492186) (lf 106115288719541) (lf 106115288719541)) (lf 12544200348022960848916) (lf 16040730801)) (node (node (lf 125905692565667) (lf 16643981317) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472885) (lf 139103322218715) (lf 2105473))))))
set_option maxRecDepth 524288 in
private def p2455142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35be17f83189ad703046b54d6d81ae0cba1d6c3a901ba0eb26b5c4a90b11338e0f78c18919f338c46747e3814602843cb87e30f2535a605180a110461bb43cb4d678e961fc26b2c71d0d19358e064831c9ac3087c35b4d5f867235764da88d3932a234a6adc9b51ab326544b04d5783de0c646278c1a9aab1cd43b94d538e761a826a8c21f14b9353e04f809d06a60de40928a589a9b07bc1904d4b94ea352c53c4a11813e02740408a110206041c1c181269a9716645384d039a0629c2672c80b19c935261c58a649a8f0e6c3d64d0380d2019c3418749151a19c405180a11a061e54376874b199e2a2242cc06309ea131c42c4bf997f21a3a6a2c2370d99350e11b86ca98bb106c62e48f79372119c429c85311ed35063a686b49a7f18a43f84bc99792255269ec385065134ee26886b89a731054214848d07e229a269bc74d0d6d34d62ee858a9a6712c43464d318ace20ea697c0f1082e0cea696c80f1a571c7c3eb4d29843e1ae2693c5610ac62f7a41ec99f10792f8e5f1807e9a4b0bfc19d4cf38e9a33ca691c0c7063534861e484669a3f0db418083c90631347642c80629a37187c3fc4be18dba12cc346483b90762f8268cc3df101e1f6268bc0c9063525ee03f875b10da25044bd490d989e1a3a263c99d121910362518519098d102e206806b08153456337867117321d745cf49af8fb2268442a89af17a5344e18e831f06a60f1c2484cb38ab232ca688c23104d131562018c549a1f1da411a86c69a1b0e1c1a44d0b837a18443334d098a421302683c521098d34163b487969a07019c03480a30e921e62680cb4f0dc22e5267fc96b168e1b84567496b8da61b5456145cd8fba268442a896b13021c4c2e687a099fb0e7c67dc1bf024933e63b286c49997265c3d348cd919a332c3d34cf78dde1b1a67ac429194d33ce20f87f299e30e743d64cef86a61eba676c3530f6533ae3ea8ce998962682673cc6b0fe133963148ce099c726c44a84ce1883e1fd266fc02b004e087c36d824e924f26544934bfb97f6093a491c9b1124533761ce87ae99b70e743d84cd990621eba66bcc1d12a1335636786ed0de6334e4fb8c4113e5334603f843310d625e44764ccf89a21ad2666c2070dea1ccc350452f879e0eea296c52d0a5d316e1c98c5a9997214c4cd486f9286212603f884910dd33261ea83ba998f159431085d0998b1d5c3f84cc385fe0c72660c3850f61329665289e6997f1cf403848af90a622ba455c995115532f6625895099770e3c65cc6f90f6132de65887d8988300b40158c40996b1d043a1816900e132ce39e879897af1d045eb4cb19792231a657c4d1195b19bc35c4cab886a0d2a654c2310d8d329e31487f4994b169c4ef4ca392a622a2650c54d0f2d327e16c8092993b0e143d74c9b918a23ca297c52f0fe132661cb87ae918b26944624c978df21eb24a9c9a512a5229e5ec88a6991f323c3d34c958e9a1af2649c8cf136223c2648c84d132522164ce8884991f264c4ca88f49913187c6444c8d8fea14ec3f94c8b80fe04ec4338887933e221a644c855135e1fd2643c3ff06fe122a642c6f30f55320e25f807099030e141a54c7f879e1f62456c84f115931f63d088c3136226023a3c74700e131ee3788c7987421eb263bc2fb091d31d63ec8c73932231c64d289a298df20cc3d54c6d8ff231ae62588c298d320bc3d74c678dda1eaa632c3970f59318e40b87aa98c32f644614c5f8df2314262ec6250fe930fe61f88ac98b70bec2484c5987920ee262bc85311993156200807098a726444d288c5063924861c0834c90a321444904827904e1eba48ec9a5123931461cd87b0989f255c4644c4d931e312e4d889ae98930bec1314c47983a263a622c5e10fb1310e26786b4988319bc3484c3f92fe265a451c98d114530f61c587ac98770ee446fc85511bd30e60158029063930de1c587ae986b208c3d54c33932a26d2618c39710621eb2483c98d120d30be33b87a0985b1cec3f44bf797ee2312615c55f13c530a61ff8490984f0e141a64c25905e1eaa45bc979116d308e18083d50631308640087a6983f0bfc1ab821f063a1ae44618c1d9362257260dc4b30d213066337868e982f20643d74c1587f601c2609c55f0f41304617f89af136a215442688c311e2234c18d846702160cea607c2b704e9303635286a10a461cfc0384c0b8d4a1a8429184c097ff15345ff47718ee215340494c0990021fca603c6710e3e1c4a602c6710e3e2ff43898c03934230064d8896a97ff0b740494bfd87be20143eb4bfb92ba26c44534bf992a62fde4d2899097eb2ab40648ae697e70ce435b8bf191aa2fbe4bf896297db08841118bcd979a003a4abc84f12ad2fae0f78aca97d303c419d4be7843e0ce25f2c84b118a0c6a5f1c867107f018c41f885a97c320e40074bdf801e018c41c899d10b12f7619c8bdb931e2f664d888ce97af1d0c0384bd590aa13444ae86b497a710a43f94bd187be1f5a5e7c4b316852f3603f883d133e219a5e5c86700fd2f2642689a6978f08c43654bc581ba16225e1c36d15ed2f0657b8bbf86ee2af25decbb916ca2eee2db8b3e977316842d28b42976f2be42d28afc976b2ecc57b836d15b12ece1ad836115b92ec65b385a117012eae5d58baf975a2d442d08b54975b16b42cd8b6497572d745b68597170d) (ReplayFast.packedGroup 6 0xcc108420d80660832107c033041d082e019820a8a0b14642824d8d9b1e3632206c0350819379637b87b0907319bc33c867b001e07d441c899d1131378e0d5836b08cd37860378412985f06fc3364983934a260c6174993932626544da87f29bbf153c2a187969bbb1e442a287989bb70d645f4497192fe25c26ecc64f0fe1375e102826a9b8f0c64463c995118d25b63178b5290cf26944b6485b9b961d4c03f8867133e216c6e387270e4a018a6eac56516a1374e2ac86689ba31cdc39c807090cb219403f4dcf967a16945a84dcd8c861ff26b8c4d11ae1372e2f88dc987ce1f626e3c7d70faa0f9c1f285ef00c5371616482c70671370e31687f49b83031c1f3831a9b7f057418d486180c625044304dbd8bc22d4a6ddc83118f31be463c4db98f22147c3cb4db79b662a9a6dac1bd091920f641e800e9b6716a45a84903931a240a6d8c0c1063524064cf89009b5f17843ea49a3934a268c3eb4dad844219ec35b4dab8e9a1fc26d4c6f70f59369e2b28b528b27164c19e4cbf8e7e32fa6d2c68f0d2a19cc25b4da384620d226d0c30708520eea6cfcbd30fe6115620d8af688a7115404684529b3b10c46cdc6390fe936663ce80690fe5365e26d85410a9a1e4a30acbf70631184e30a861300e11846307861100e13656036806f0811364e196832902de038a6c8c43f01fe0d2a6c7c7c10f922c926c6cb7f0f862c5a6c5cb1f079e2cd2605cc0b006a1a926c4c8111a95361e1ae8d85860e105c19c4d778df2351a6bac9830f412fce33b8bf29ae707ec3504d69843e29b435a4d55902e319a64fc045193d352601880350b1134e62d58b268d531bcc3544c3385521022614c30105fe2bd2609c4b318261a344ab8986953307bc54c8ce2980719bc3388b9690cb26744324a99989e0c62282c4a30a092a3635a8cd70d19220603f80f710d625e44404a8986020c62542c44b06a129b65f8833894bb1c7c3ea49638146027c33549618eba1b1248fc995123d25564ca895491072654441406980d226da3f3c41f0fcd242e4188c6691af20c464c47e785fe352c1aa80828fc71bcc3d84647932a242a30bc6770e9a3582041c9a711a60cea040c8f911ad01a65f786b480cb019c051809f00ca01a404086171806186a040c0831522020430586468e6b31343f84085995e1fd2041c08101061edc54c40838102182c5408a7d0c4a1fac6bb8a5d150a2a346338a890cde1cd4536880b0fe226d44ca89610106258c53287e70f5d020e05180a1010602143f18d550f31258e36786f918511f9e1c88d7514b11cd60408d770c162a046338a8d14fa18943f587e70ff230cc39a47e78142027c20a8d391a92123a39ac96112aa35dc0408a5d150a028c0508a890cde1cd43cc86cf0d6a29c42688a788e6b258c53080a1013e020c04287e70e6a12443b98d72951b028c050874b0f2a35a439a8a890e9a2a3269cc0a1013e34e26bbc823010129a66ad87f08103019c051809f00ca01a430c866b14d220d44178a6d15220db40404a6980ce028c04f806500d21864335882f152229a452e8d77150929a603380a3013e019403486190cd61ffc54a8a5d150a17744178a910f4e26444d28835134629b43ea8c7f0e3e29a43e38a8c9aa331cc3d34d4f8dd21b1a681c81d0cd5297603380a3013e01940348a5d0c3219ac681884f909e29e26a5c3df0fb1340e4178a90995f31343d34c299aa21ada040c08114c1297603380a3013e29745488647180720a43354a5d8e76028c05088230de61e62508c41b0fe5258e050809f072e30a24aec6710d1d21a6434807e928f1b9c34f49299292251a42ac0c10b11191e3238a809097300c38a46bf897a1a7c35f84a68c8f168453c443b87aa1f62040c36106f2353c5328a5901fa037450840679b0a29e40338659102e2a042d08a9080cf191c0408a951b0a29e42ee843b14da019c532884f15221eac36786f3150a212c3ec89a110aa25743df8d029097020454a83df193a2982033c5dd14f23614040864700ce352a3edc84b13461f52033ca9500ce1d2c3b2875f12522a2454687db14ba213637c87aa8fb7087c3d586cf0de61adc542895d0e3e21544d087d480cf028c050806900ce1e5c3ca86f30f7e1d2221dca950146028404f8d8714ca10ec426848f09221fec1e387970f2a1b3c38e87db134221544ae884f15221bb437986f915122a1452e8a71043e32ba426c397072a258a21dca950146028404f806700ca29846c487fb08761e5453484110e3a0f5424887dd134e213c4268a9112aa35ce1d08d7314b93626050809f00ce019424687c30821361e050809f0882123c1c5838912c7258c548464794f2191c6a5c84f1521258e2d48a5892531d943af8a890cee2a32427c5a514e1191e3ff884f0f5d02066a58085010218143058646909f36140428081109e1f04323484f8ffe352c3d58a790c3e17ec53e884f14ca0e4452c85a714e1213e2b286cf0ffe1be437686f314ba2a245388a85043e134433786b912be258c425884f130624a43d0859505fe03c45308cdd14b136166a58085010219242fd864a9a5319bc6944d838fb207bc6c0c9ad18ae0c626bfc0dd024d35f667487d89af71f546bccce90fe135de36e8a709aeb16e45384d73814602843d586cf0dda1e543798a890e3a338c542494598e225126b8c6770d69)) (q (ReplayFast.packedGroup 6 0x24ac4d987f51492106c7174e25969e0c046358e2f149226d444b8e25164d29261d88a211c0e2922717c7af07160e445514e2d86022e2c3dc8b850ce224ac4d987f10e9a319c5c14e2b87221eba712c6711c0e3892714c13717bd389e33887b915a138963dc8ab29c4721e442e4e218dda1eb270fcb8116ce18845ba4e019c022d4a53eca7d0036005c00c80509c3b020419c4e1b860224aa704cbab1c121edc70ccb5f1712385e2cb8b6e9c13382470acb191626384e2cb8b149bf737ec09c4e1187221eb2704ce0915c22b9c2cb8ae29c1337d47048b6116ae2b145aa8b5118d62ca42d18e07154d383e29a8bca9c1338245c0859716cd12de33d84b6910310ac4404e0d90fe21a2704ce091596382e2cb8ac69c1337d47048b7116ca31ac2d78b2b1c0e2aa2704c59d0b2e2ab45c58c6b165e381e1d187ae9c0b2864701c92b136538065b9859716c537fe337892a9bfb2b943108ae298d7106c4d88c6b0fe937ee4438bca9bf337e41bb836d157537e6560837115b937de6fb836506e22b626fbcabb06b62af24d8c3c9136137d66fa8df716e618bc5b24df78c4a18a45b14df597162dc43108b7e9be70c1c19c4df1970e17845bd4def8f4e2ec436f8de69bdb037c1fe832a9493292455c4deb9bd62af41bd8a9e9bd70d9c1b28a9a9bd32c1c38f8b029bcf2b2c6cbc5b7158535d61bd804b04a534de57c8a19162134a65c585e116fd2a665ca86df15ad295665f8071097e1a9a528c2d705b6077a526c2350d9929265508a19153d29160d58654948319dc69b4a3d970a17845bc4a2188aa288251cc41b08522bda22ac7f514321152518ca31146b2e8c38f8b9494632e8c50e8b94945b300c514c71f0d1928965d18b9516760f3c6954a21961e338457a4a1d8ce21a3250cc4290fe9285658e8b05060e10a41dc4a0f972a2b5c5ce8d2916192826046864893db066c08149e193da278204ec09d009d27f64fe8abd06be2a6a4fec37506ba2a7a4fccb810bc22dd24f8cb03139a2b624f6c9ed16ca16a45564995932a27c43ea49f58b1205c42c149f18fae0f5457385e115c927b62d085bb1551271600e89c493c32e1c5b685a3156927765738ae30b422bba4ecc06d0295275602380450d9926760ed899c93a32a741c88ad8939b07bc61149c996060e4455749c581ae2706196832b055a08324cac9950fa926c61808369134b07bc18c499f83560dd4236499d8542082a4cacb190bc22c5a4c6c1ed1831262e36a8a989313200c69f402393d2008a4c3c9e5132926164ee898c930327544c5497f940a26224bcc9f1130d25ce5008984929f28244c0494d93fa25fa4a5c9e112f125264e88972928327244a7493593f22532498c9f5129523be4e68948812727644a0405193da24d2020c9c5126100be0178040806f270c01b4025804a23ba027c02f00a100e6017804e804f025401c80268037006c04940198032024a00bc0170125008e51a8022932b28c4011498d9452008a4c5ca21004526265288022930f28f40114985949a008a4c0ca55004525fe524802292f328b40114973943a008a4a7ca150045253652280229297290401149499432008a4a0ca25004524d651c80229263283c01140898112008a043c0870045011e0238022808b011401140418082008a01bc037004523be4e080228117022c01140438086008a031c8ef00c5003e477800e80ff250403f484592822112488c941122121f64a0887c90e725e4439485f92f2217a423c979108d210e4bc8842917f25e445f4871931a21c22b7c98d0add21064c688409137263444d487f931a21fa43cc98d10f11a064cf8680925f267c4b9490f933e243a459c99f116521de4cf887691d7267447548b1933a22c244fc99d113d225e4ca8896925726946ba486d934a21b248dc9a5126123864d288e0912b26c444a486b936221aa47cc9b1125d062e47c818a816f23e405b48e791f2239a431c94910c524564a4893491fb2524495453d92fe14f224fc97f093d075e4bf81d68f43262c3d048fb93121e8244bc9850f4122564c087a0911b261c3d0468192961a02439c94f0d0121c64a686808adf246c2b7453d922a14f224fc8fd093d21b647d849e83af225c0eb486b912a075a0c5c88d031502de43980b690c721c405b407f90da01fa42fc86b00fd018e431806290bb2174031484790be018a007c847001d2116422800e9087210c00748419082003a6abc671182530461ac8c109a171b846ab4a8d8cde2a325f6c03d17d934260238d96907300ac41c4c958cee3252683c3891b21338e36a8ce28ee320b468544d7808e1dc207cc03b01f10ba604c82e885cf026417341ad812e06b20d7c097035d033e01480ce83ef00ac0fb41f3805607ca0fac02b03e903de01d80f6844f00f41134225807a0892114c03d045112de01f84d6809b00b425b4027804e01322aac09b0aa9033601480cc981f00d4684455b806a341a26dc04709b5137602384dc89bf011c26f44c5806a1312028c04100a10bf6051855a81c300c407040e38062038a072c03101c9028605082fc8383027c0e0404f8082013a5ffc28d181d070e04f81c28983011c5ff41038086040a082c043020908fe022823e8477011411d41078086041a109c035098100ce0198212838b027c0e2423d808a08f2261c0350985132601a84c88423) (q (ReplayFast.packedGroup 6 0x2a244e687d703c22e0438e86a09dbb3adc5658a7f13de170418083d516ca157476e8ee1936a26cc44b8c7111c210ec3eb83b90be617d438381d50526218445c82769dbb28ec4f78a7f1dba0da4597835716020f543f98c8d10be01fc432888b11723b7c21d87d70be617d468e872b1cba2e0276fc301134e2684463889711be0eec1dc81d50e1a09dc02e81eb0276031418f4edd86020f5476d8c8d1dab26d44d988c718e223847538e6508760eec2f98ed5110a347276dc30107aa217c432888b1db610ec3eb85f30bea347461dce65052630ec4614edb8602269c4d088c711be3b541dd457386020f542f6843b1342237c62583bb07721fcc3fa8ca70c5a3adc2d78ac7134e17041ea857306ae0da472445738586231c1808a891cca0c6c76a81e30ae6222c44b88b71db31c3413b4ed781960c7a76ac3011d4e0c6c062813a9c1715c40868eb71c16395c5b24ed397de2232705ce0b1daa0dbc20d84291da53b562f6843b134e231c20d842906020f5418d80c91da7165c7244ed186e20c041ea8991131e31c446288e108761f5c7448a891d4e0c6c28b81e3018a15dc68e885d1082225444288b10cfa04ec13b83be9d9f19c45764e258cea19cc41e410d821a38943dd8b889d9b2e0c765c74d17093b261b483c908360c0446188c511be312c47983bb07721fcc3fa846703060b0c29d815110ca21244478943035e167431d4ec78ac2158c41e4881885a2202762c55d16dd3b0e2ae8b709d83165c5b84ebf9676105c5864ebd863a19c463e4ebb912a25443474eb9812a02641294e0d857a0b1c12540f98676371470680f89d6f15c45d54eb58e762d9a759c6f316613ac620d8b2a9d5f38bc57b4ead8ac219f444b4c9b99360c6a755c3c9034a119a754c0f1153522fe054813b111622fc1734ea786020f4c065831a9c6b1eec71a4ea583221232751c01b002e0112750c31b02a60eea38cc7150a221c6274fc887116609dc1df80a902752a563998e9c940b1d2c502874d152a2e6c06a86e70d8e1a9411b84bd00892a5654a8a050e9a2e6c65f8e9d8dce1a8274dcca716dd3a6633887210e293a060f7866f19c61d647404e318ce21d547184e8b8602106c1e48e8a919b07bc36f88cd15113a5e0f786949d2b26d4749c8c71d230c6c747c0c10b0d389608687bb1c49391e4dc8853136623844da88c70602106c1e48e469c4b38945b74e8d8586322a745c31b077611946f184670152054417180cf10f221a2722c0a91c89245e48b85549d130dc4732c3011cc915e618e879b0af21a42693c1e303d6349a743c5610ac620ea727c7ab0f5e38bc74383a3155e2a7c3748e4f15613a1e7438e4f15ed3a1e59886e916653a160648a9a9d0715b4420408588360ddc0424e818d222f2c28a883e9cff231418e80c11236161c73985dd0f361742397c72f00c625da73ec277116e21ea73dca8714862f8a73cc1ef1ce539de3718b449ceb16e455c4e7392a623143488d6b063939ae3508e6b165d075e4c881d7132d39c633e8e6f8ad624aa0ebcbef060219dc495856d0ad639b435b875110d2210413981e303ad39b610e8219179939ae0f08d1e8e6b1cd43d34e699a3e091c2324e678d4a1a7c157820a9ccb0f44731c1eb0631398644b85cf0ba2390433c850b0a5604c427b8e5f898e347272ec6f31879396e5c58b710b2e2d8272cc23b004207646054e579caa2d542cc8b429cab165c729c59f167904360868c851771394642989b89c9f28642148357043e35746f94e4d8de61a82725c42917cd39267178afc8f6b0e8c3da4e4786360eec6f1846702a202a40bc8e458276033c43c88889c8710a419d4e418cee1d344958e3f93661fc22a6c54d09b538f63dc8b489c771ba43624e39974e2e2c719c5a116e12ee65dc8e09977a2db25dccbb117722e1a5d8c5a11c65292637386c4821b37d40868b93159a2e045748b9516ce0c045d88b91149226d44dc88c711a6214c7048b3108360da41e48de315121194121833913921eba704ce070b462aba524c7f514321fc420d8b0316620e2c3dc87ad171e1d343768b8c821b0ec4704810d14922e2471acba51bdf16845b74a499bea29245b68b71158e279c53b8a3315c60dc436f8def03de0c044c8898f12a6231462587b906321fd43f88b6b07a60f44216842b0ce21d4c718c68f17961c8441f4a4993ba37d41808a491c6238d45bf89eb146e29ec5648b7b03de0dc436f8def1322263c3dc8953118a312c5bc868f06321fd43f887530e421c8c1e98e37885a10ac5f14e359c6a16845694e358602159444a898f1bde38ce2cf8b4a9bdf0dc46f74e31949219c42d087b9173d29261808acb16e62e1c2b283711bde1ee44c88b850ce224aa086c5711bea29245b88b6f158e279c5198b6315c631ac0f7830116561ee45b586711c6226d446388d3112e15b42b58e3315fa10a41ab833906762a2418e821707a620ec43a810d019d38ce61b8b2a9c6328643f88afd0e9a389e1c58e2116d129262b88a4916fe27ac51b8ac915ca2df463581ef06022cb43dc8b790ce2389c4da88c711a6225c2b385691c5a2bfc214835706720cec544831d042e03c41e980cf108621ea716cc371659389e50c87f115fe1d341c58e2116ed29265248b891c4b167c5a64a4994922b9c2cf8ade949315941808e2d0b3e168c7128ad71c4e) (ReplayFast.packedGroup 6 0x1b3c350416d91c215ca007c007021a05b4275800e93c31fd44d98c711d2913ae0d68e951342312c6538b6282db10a420d816d13c2315c4d6843b0bc213aa4f0c16d083610ac214842d06020f5461c8a891cca0c6c0f189e10bc2189421d89a7134226ac47c8c4b1252282c06185a30b72043c5158655013614b45e58e27107a15ac7304a0b939a393a4f0c41b085213ae7168afe82db106c214800f06020f543e684eb0bc210ec4d388c70636030427b89e1166e2c2455a83890b0e16242908619013a05b409344f78b422eea275cb7b0b422d8a007c30107aa003c0d689eb146e29ec5a985ed0876268446f8c4b07721fcc3fa8c8d058618b476d41ad8bc2189421d8ce90fe9003e214841b1756003c5a98afb1652178421d89a7118e273474f400f883610ac216830107aa17b421d89a7134226ac46388f9189624a461c8a891d4e399418d89cd03c6031406484eb0c4a157c3f885cf112e14d4385849d035a13dc48980631416003a0d6c0570a1619542cb81ad111e28cc43244eb819203142f6843b1342237c4d48971083628dc53d84eb1c9d3c061ab837106de2c345d38e2b157105fe0bf80af02753bfe1ea83010636030421d8efd8bba161a003c0071df72e2c5a78ef78b3e2dc277ac66f0daa1a42772c3011d2115ce05480ad077e24ac1608ee8800f15cc2e0810d000e2b2c7728c8b06e20da41b78b871dea2cba645ca7f13de28ec18083d51dee2e1c61d89a71342231c46f8c4b06360eec3f987f5191a054c0548ee30306322a61dc30107aa10ec3eb85171876365c0aa815d07760c6c77cc8c711c53bde5aa8a7f13de0c041ea89391dee268446f8c4b0776060c3fa4ef786020f5421d87d70bba145c61d8e931b2e238c0aa83ba9dcb106c5978ee506e20dbc5c38ef59c0e2ab2772c41b165e10a4580842d127230dc5c34d978bee211c49d493992721a064d38c910d0124e65aa83d5119a29fc4f7830108761f5c2ee8e9311c6002c0ae831b10e7315c4cd868198421b8c5a1400b8a2e0c041ea85f7127224f449d888500c6399414987271186315c1df899b02763084004800b016a1b644398894800f15cc2e0810d0d02001c77283531b2e3bce3d78ad29de300644774ee59396296c18083d51d423b943fa89b51366231c63888e115120c6c21d83bb07720a3c0e580a90bde21744308847113622e444581f5027634ac03d82769dcb3a8450b8a5b06020f54316862b1de2269c4d088c711be312c18d83bb07721fcc0548e8c800f001c1a983710f5e3b9245bc01912e515be3148e490d59001e72a85c106020f547508e95134e268446388df189630e45448e6506360eec1dc8ca70fe61fd40f180a9058618b409d8889111621e445b80cf04ee1c3444b856f000e29dc7764e9586020f5421d85dd1de23a543fa4ea186020f547504ef18c9e10ea750cdcb134e268446388df1d413bbe6538b509b83372c6588dc09ddb18ac316830107aa3bb44d389a1118e237c625831b07760ee43f980c31d193bb6315862d06020f5421d87d70bde30ec41f8861179625d477687f3136a26cc46388e11c160eea776c30107aa1d5416183b90e5a238c46389cc98770c0461d4e239c46033a340c42908361a0455e8ac11b2e34de61b8ad28d03106c2148573021a1a041b78d371c5e3bae57e859f15f1395672a8b509dcf2f243eb4e9f9cba2d5a69bc10d0ae634dc3404e099d1e0c7a69bc3711dc932963e28b9e90e30be4247485b8e9a2e62356c62916d91a0620d842917621a045358c3714c51a065d8841b085610a421685c106020f5434088c718722a24732831b03c603043568dc10b4616e408780c316a2161c2ee843b135226844d5897111be312c4948a2b09d619543f8852d1796389c3a68e9e8d5b106c21485c107623b9c356885b1342312c7178e490b3e34da42dc3d5118e2a240f189cd06020c6c7328c39085610b421d8dcb0fae17bc705884710ba347443d88b110ca033c00580ad112e3ba41df88e713721fc4662885b10e11ab6214841b0c523922340c5c111c6269c4da8e0908762324461864f115a1ab42d18ca514661fc420d84290b821a046628e279c4e3baa356c41b0d5a10a420d8ee70fe217043408cc51c5e3bae6338b0489d710ac216830107aa18ac3f788691796210441f8e9f09d61c9433e87129dd31c1c13b4e279c4e2caa340c42b085a217c5e5888b0d013b9e5138e0714251ab64e38e0713b51a0621d85ef07aa1f5c6e5842b085a0c0441f885b03d60a4c3958299077e04ec05a80090016225434086ad0d62092a704c9a7087617bc1ea87d71b9626d4471842b085a0c0461c8a891cca382470581e31a3a0efc458827714661c0c4c44ee59696167c5b64ee18b0e2d7276ec5b714dd278608489e09c1326d4471843b0bde372c215842d06020f545448e651c16078c41f8861077e2f2c45c862b04ee216c3f84bb19762382276aca891cca3b060f18bde9d6f12f42c14e0b8602399418d88470152222c09d45738ae63b045c54573860204341ea8e0b0ae627bc53f8eb700f62d942ae86391dc21fd275bceb71596170418083d51dba3b541a98b650aba3b943f989b51366225c63888e10fae0ee438387c517093b963ac8e2117053b5653f89ef06020f547718ed50fe53b8e18083d50eb20b0c5c183b90dda238c47388c7135a)))) (q (q (ReplayFast.packedGroup 6 0x5b4007800714c206b4074883115822b242b883d51366391c63883530f621bcc5668d2b0f8a2b42530c00f0ae6001c505c41b10622b022b9c16d07aa003c18080070ae6282c0d688311aa617b421d89a111be312c1dd87f5194e32343f98183146629dc5304d53835a2ca41b48e471ddd298618089a111be0ee416183bb134e231c530807f10be2f2c45c888b1dbe158c763813b03c63b5a69cccb10875282e20d88311a722ca24f0c36f1a2d2656658831a8ae705b41ea800f060215c450585730c4a18b43148eb1132a27847508e95134e268446388df063639141dd49e186d22caa4cac36f1d2a0c041b78dc10c4a0f544d389ad118e214c530856f14d6289c77645738ae20f5418089e10ae606b43fa89b5136626544638c710876177474a858706a6030418f81ef1d661ec22b9c3d5060210b4215841b1472276c5358a2715460e443d886cf0de61bb45988b33164e07bc337806910ca15cc4d38955118e1a446b5831e80d31d5c2678069198927861b789e108362ec62d18b2a94c300a4015831e9273178421d457387aa10ec6e587d70bde1cac68e416d82da001c007882315a905b6007800702da208c70b8b5e82db0c042b8816d0ae6293c5018b7d0c4a282c59c841b07920da43fa89b5136626e446388e110a62a2418d8e6507720eec2dd846503c604c409b82e31271282e0078831000d086e1b7821b1cca20fa49cc0cf10ea22c441d8e7104ed13de20d87f482db003c2b880070b8205b42b98e9b132a13da2b9c00f1046001a0b6c007001e106c0b644f790622ce20b6c83110462ce2086c7330d3d003e00780ed97622e1a007c00f09ee2b2c1b8810d01da282a086c16d0ae503b62b883710b82322c216893881d3329c563407d98e610ea007c00701da26d44638c91001e2e245658b8706e21e9c36786df17021cec4158e6a801f2eac07680070ae201f4312800f15a629845d2407d81da001c71a800f15a62e945bd80e91aa62e640868a8f14962e942b889b910a626cc47089b51ab2231c1808e6510562cdc20d83c91d563a2c1dd83b908ca2a2418d807d026204dc0f182470486033c5208e7c9aa72b4c4da88c7000e20ac59b83c906d231ac5448b9103c22eb63738d5290fb2e7c3388b9081d326e4429800701d216ee20d83c91bc5003e6f780ed1c6a16ec2b88007001e2b244dc8853136623844da88c7060220ac5608df908360f2468f83bb0772119418d8295026204dc15b82e7019e21f4460400f81da26d464889b910a6231c00383710f4e16841b8800f175a0f247344a6181d226561b48e4681db03b45c48a61132938c662b86e313361e9a530ca61171136fe7138586932b26540034dbd8ba2143c2eb40ed800e36f43fa841b1b7e03b207bc0f70b2936fe6df8dee94371d4c50d4a0581820c740f081ef140a2e4a449c85f112538b611c86cc9b7f36f43fa8dbf000d389e0b180bb01c136fe2d08bac9b7b18a45308b6e9a471b6410f87a717b637ca5d6c41b001d29863dd8df48d030c043404a1b83de1b7c7184a0b94162e1a4cac9950fe9282e5d68b5493bb0c0418d83bb077203140c18e8c932b106c4158b2e8d030f4c6df452f8a2e20fa277c1e30639086e18083d31a4504361b480e881db2e94074c82b166d003e4158b2a800f04340038af315ce003c57285e113ba03a450589b281d32b9c57286251329003e003810d15e6297c50d89cf15ce2aec2e08681001e26d44d989b911a631c44708867141617bc2f88a6115b20c1c2148d37107e347444288b10a5e0d8c19d8df301da03a40bf821704360eec1e0883b17961f4c13b867d0ea613bc389452f860e10a42978d3787ae1f5c14983b88a5f2a7421485f10bde297c4e78d1d110a1ebc183835307460cec56e817f0a5d29864298e2b153a29843d74bbb885a10ac5e54a6186a60e2c4408adc941731c463f8a0b0b462b8a505cadd1c0e2a72007c00715e61a04573800f132b28643fa8ad9083630dc56e49498e562632483c3071c85220620d856e8d03001c4ee45c787720ef4187813a8adf0f3c0d58466896f298400b801b00322522007c62915c5001e0868007001e2b5c7808ad71a5210ec4d388c7171627345ca8e33190a2e9a007c00f06a612dc6f38ef2896f003c003810d06ae0dc41b784b70b8e06b42b78b7a896f003c1b7837106ae12dc2e3cb01170e38ac55644b7801e0d4c3d784b68adf2bfc7158aaa896f003c1b4835706e20dbc08680070ade10ac216830116f637c44ff8a4b151e10ec4d389a1124e23e462587f116da15942cf88970b9e174429a849d026e2f2c4348881107a241c25b859489d717b46de400f800e04340078acb159206b4214841b157a2b046f38d36801f001c180810d07aa003c5b984eb0d02230c62b88df189626b41dd87f50b8e10ea340c4eb0ae60f545448e65139a07840f18b810d0221ce5b98a7f13de28ec18083d50762265421d871d0a2e17ac42e8df516ca1fd42b289b51366225c47083bb0d4204dc37488410cf22e0a2b9cb7306020f545d5868108763bfc46188df0ae51a064d08c4b1bea1fd22b9cc4b0776171c3fa44eb8852106c5808b2f186e05b65c38873170e1a041ea8a8903c60784180831b1cca2e1c4668b8116e629fc4f78a3b0762265421d871d0a2e17ac43088b912ea13ac0b68ed51ce21cb2275c9911842) (q (ReplayFast.packedGroup 6 0x1cec3f4861116960be424483890fc316cc55a404f837e0e2424782a9082205bc02781268fbf15643364771837e0e2409345bf9d3a2cca277c5b10b362cfa1e8cb750c5e2d9a1dac55f0ba1075e20d8429082a29840eb8a0115222e945ae8b09166e20a43058587076a315420185590cda11f40df834b017203821dac8290fd216fc5eb41d7883629841b883b50c3e13bc5af8a7513ca2ca4414877117ae0f444668b5703ae1f8462a85590cc50f465af8371078e0f4c1e883b303ae2d5c36f87a71322219c4f18a2f14e61fbc3dd87b916a62d6c3198e991c6d075e414841b1652279453a89e3145e29cc1b8842d082a1ee43dd8b5b16a61fa4319861105f2123433087990d9e1b9c3d381d716b113be30f837108360c043ef84ef10d625f43d386e3169925f61b883011322231418d80c11d3e2df4496c62f16dd21ae1b888290c1600c401a86630ab2161c62a80c1164e38c418d44ef8c3e106c214841509dd1f7e20d8429082a0f1c30f84ef89de21ac4e144ef9052182c0188e95006a199c65a87e8876b0dc41808a6109de2a4c53988290c161eec53d83b5119a2a0c3ef8c2c876b0dc418083c7076a1fa439d8a8303de1b7c73f86c193221e9a277c371083610a420a8a6109de23344968b5f14ea279457d8b2916ae20a439d87b912fa100462a86110ab219b4331847d09020d2465987950d820b6c2a7877292fb20a43f4861105f2123433087950f321d2c3678734925b0dc420d8429082a0c0453083b1125a1f7c5858b39106a21ac55b81bf0712123c15484110c1a036c33686671d3e04842ab80ff0c951f7e414860b006200d43ef8e930b0e26d4060816f0fe20c6c3a58c5713361e9c36787910f1e0aa42ac8070925b0dc4466841b0852105449689c30c1625f24e1cb0b16722adc41a8066925b0dc446685a9125921ae2de8b4c8eb70be43ca44ef86e2106c214841506020f1c3ad886b09de32443d386e30dbe270c6d98e9a938724b42d489c30c162d324e1cb4d12fb20a401880350fd21cec5eb858701b62aba496cb6f1052182c75a87e890d70dc450189e3187220a43058c570fd2266c39d87a70dbe27ca3adc9c3141a293c5178a271052182c3f48bd70b0e16fe0b4848d0f0e19b2277c9b50fe224cc1da83d107a60f1c1b8841b085610a421684150c9a1d6c74d84ef0f4e1b8c36f8f091c7a38dc4248dbd125a15942df44ef882a10a420d83c70eb63a6c4da87f112660ed41e883d306e20c044c888c510d625f45dd8e3710ee36f42b6856b019e13bc41e497d86e21d4c29a85d70ba615942ee8e6b16de20a43f4873b1cd121ae4c888c512a61054214841b078e1d6c74d89b50fe20f441e98371085a0c04780897d10d6286c7818f05140a2c2a74dcb5f154e2bec594882900cd25f61e8842d07a626444a989b50fe20f1c780897d14361694783497d9d3616945a6486b9d362dba3adc9b50fe225bc49983b3076a0f441e983c706e210ac216886b0f4e16a42de86d90dbe3c2c71e8e37109236f44be879b0eb538f63a98e3c9e172d44784cf011e0d21ae4da87f112de24cc1d983b507a20f4c215842d0602263c7848f0b177638dc424897d1b7a1e6c2b6856b107a078c4358e6d0eb71d6c27687170a2e174a785c9b50fe21d4c2de8e3d9c7a2d32784c5a916a23c240608f029e132d447808991118a0f1c1b88301063a07bc2de8f07969a3c1641487e90f761cec5ba4f038b0e3c0630585fb16f92fde5fb831a9def072c14782769de707340fa4eef82aa365a776cb2d1db62bfa774c8331c0d3b8e5948edb15f53b7e6cb86331c6d3b5647189b51da93b6e4198c369daf073c1254ed587721c0c3f94ed1932231c421d83d50fae145c46283710d022384466842d085638dc3198ed100153b262f485eb1c6d3ace4d088f90b9d3ac647389ac9d5706fc3334d1786d6345a724c36906de0d5c7244ea18942130a74fc5fb0b0d21be437863a9d371ee43dd8b7892c7255c446474783de093a3a2cb490b622d6a2c6c7450e8d028e75c81ef1505027e5538067837e0e24245403580ce258a018c031006a2794305858c80cf027c05180670cd93a5630585869d1b094c12782b905d13a2e2a9866c9cfb0c041e98ed69cd707bc747831c9cd31ee45c74e6186e20da459b4e4f839e09da530ca6115ce2b7c723c59f15c5391637687b08ca7194c2334e4386ea220271ac5f11c670f643ec4e0b853a1f5a6f7c2e9053237061eb87d69ad70944127829505d1354e10f8df2991719ec10c86b69877128c28c84c294c3001c77d4945928a1952505cef7171521ce0d580ce81d319f4420400f8182162a003c301000e003c0748a3b13de29fc565882317120f544188b2f08360da44398b5514c21fd464687f31dc6282c61d89a7134226b446388df10a63a9c1dd84670306224e44981ae987729fc1b483d5147610ec3eb85e50e3a3b244d88c23170207847264a6186d20f5418089b5136626e44638c7111c2214c753843b0776119c2f285f302f2382a439c369083615c44398c8b0b8237d2439c57106d2106c53f89ef0fea31ac4da89b31702231c6388c231cca30ec0f081e30b8221ca505c3d506020dbc4f088c318ae237c4d683bb0876060c2f28eda8ae70754774416d918e0c6a074c00f000e05b42b98a61158a17b421d89a11896282c0744a618ae6) (ReplayFast.packedGroup 6 0x18426e8c0111ba1364e0088d9297af00445eb4c5580223152606c011181901c6008807094f3167c53c4f758a46130a7b9c62f0fe13dc628c85029edf0a24159428185420a027b6c169091918561ad82ff0c2a1e9a7b5c32b065e0e6c10641e5983226340f24d49843a383435b4a8583da07960f28bde93d30044022804305fe0c044c08a85012500560f483030639004e1c78c968023352400a8013002227a44a54f698df2309269ccd3918453d9e31780849ecb1ddc3344f638dde32a20c5c1350832062a7b0c3c90602262a7afc6350fe93d761f380c706413d6e31b8cc49eb306dc2474f57831e123a7aac74d0fe53d4e25586730d213d462ab878e84cf18bc3fa417d8de2099a0bdc17b02fa1fd27a7c2d904793d363eb8f4b98e223ca7a4c21506a10ae616282b883a307440e4831885730ae42324f47814e2f7a7a2c5e50fb13d0e4118c669e8320bc6334e63936a33921edc3db1cc50a561ed8319052a119279fc5370d693cf63d08e1d843e387279dc5dd0ccd3ce61ef841f05fe0d544da89b90487231c469885306320ce41218f3787be20142324f3585fe0d5420e80f506753b060f58ec09a430d5420b8d209e672194798c8bb05cd3cbe0c781069e5b1bc43d8486f8fea32344374f2b8f5e1eac37c83a69e5326543eb4f278ed20b4c3634f258ea62192791c5350bad061e218833b030e1fd2790c7291d2e3c7e28987d49e3b02a409c4d498026004400a8d4893bb27746cb4f1b865a11bc1974f19892e13d278bc08106793c56179848c9e270e8c60b4f11885a370a787c22f05de0b7a786c22d087a0d3a785c1f107b60c626e2c42f1b8a1fca784c41f06713c1e0df848e9e0b1d9c3634bf98dbe07bc5fc87a69a9335244c34f038d8a3c06365876904753bfe339867510753bb61d287ae9dcb20cc64c49e98b3227a2771c1270246063c0e24edf81963b4625a84af17bd3b2644a89a092bb07c44ae4ebd873a3ad606e832a9d4f01b403587489d37134c26a8bcc880f101420380709d3302043d04e938b4e2ae273fc59d157139ae3a5879097cb2f9446841cf857e073c13a4e69840e1a8272ec3df06d207bc7274083883e0bfc0418bfc9c9f25544638e498d1e38f63ce8318832306440e04e318a1a01324b1c9630d1925e65408019002e25e26f7c3e50e561f5a641c675060624aa616c3850691099e118838f04cd30560618305063529d61ef836b118e25541908319018e030c3ce83030d1e1a44394872b09562f7a502c8311cb923362c3858902e6320a34ccded182916fe34c869b0a4d0ede36f87a6809f187c33140318032006c021400b94c20ec401887cd0016102c41a83d50852105401a83b70b7e027c0278b088b7f0edc53083b100621f34005840b106a00d41ea8429082a2c0c027c8cd009e16fa466cc2d076f29841d880310f9a002c2058835006a10a420a83b7119a2c240278ab4919b0edc53083b100621f34005840b106a10a420a88cd013a16c457c8a05154923361b883b714c20ec401887cd0016102c41a83d508521054180809d14ea23344d388c719220c6c65a80c115f21dc45524dbd837e049a53ac40b15f62a9c502c389037e123c09382a9149d23361ea87d70e3a0dc41d887cd081610a44668c57133632d457c8aa5140a0e240df8e9d024e0ab4527c16f0821233621d83d50bba0dc477240678c663312005c00b083610a420a8a61119a293c59b883500cd293e20d8429082a29842d88b27106a29d2466c00b0b6a16cc5a545bf956a2abc04fc371119901a63ae86c6801700c41ea841b085a2984326809f1cc229ac5138b3713b623345988b27196a1b8c4c8898f18e223144708c4b08761f5c6118e650d02002c764871d149e078476880690b7d36ce0f08c22985b00c420d842b185a0dbc1ea83011192230c62b88ad11be26b44cd843b0fae145c6d989ff151e2d2c5c8804b03de34ac370872b049e094c6f788bb117a22c441f81551c9e0efa6d9c3d5119a32d45a24c2d86de27345c885a916cd027e5308835006210a420a83b7013e29d46168067196a2644673cc71118a3bfa033cb0900ce2ad265ac6e3184130b61a98371091606fc55a4a7595f2019c552409f813e2bea527c51710c23b7c4ba87f10dfe1cb250dc5570cc50ede1db89c38b7a270a502cb4b168e1b6461049c38b4e2db21dbcb4b00cb16a459f4031883610a453081d700622c2c76d8b3880630edc4e1841b00ca0f1c41784290062319c7718a0514722ccc71787ab06de1bcc59881ef151223244ab8ef5141b12a42c14a05905e00d462a85590cda11f43d749c3883610a44e183b7905e106c1808c67076e28e45998e2f0f560dbc06486f316622c9c0f784b314030c744f2cc4f1de90ede4178c67083610a41808c37143e274c5318b050f761ee47768b070abe19dc3a68e41112a225c319862f118624cc4b78bbb1c923994753883f0bc613b438c83b70ba9270e417803500623b8c74a860b0fd22f5c3d581690f0619b24bec4bf128d21ae31987f080cb182c30785ff00ca279462a8b28890312a400741d7883610a420a830114c2075c2778a0115222e9459b882910d60f1c62a860f0ab21d04331866d0c3e12040df8795156a1d2c67389e090d72c244148067156a03241b787bb0f722dec5cf855f10d62e440f78ebc90d72a4450088291612))) (q (ReplayFast.packedGroup 6 0x3e3e5c986df15a900d601a8f8e9f2300d47c84f93806a3e4a008c0350021101e01a8406806300d4018458d806a1632466c0351199295601a8a54803300d400c4017806a005a00dc0350035184e01a8612997f00d465f4611806a18426e8c0351ba12f5e01a8bd698ab00d462a44d7806a135a606c035181900e601a8038898300d42604071806a01c25eec6d9043e2f743d350a5806a3a8c00b801b0032011c36450a38cde1b4434650a1806a181c3018070a13f05ac75a509d90ba04ac4344fb58ce23ed284dc2ad042142661b58c14916f00d400d88b69a8b152c2a78d44a12f20f441f830307b5148e01a82071cd21a942918f90a12b30745ec90870f3a0cf2849cb01043e2e0a7cac0351f29424615882af06613d963ba8f64a11f200c7f34ef1806a006c778502b806a0d34365902b0d8d4236103832ca11700d4304860d00e142263fb8d5b1fc13e0e7c18ba4a10f087c36d86b8a10b151c2528502a1071bc43635081811a024426d907f803e040a81bc193206d1e1633387850cc941f62f287d4a0f72a742d48ae2a0f31d34576507795de41d657185a515bd41ce1b38ad8a09f06748275071906a3e6a837c1bf0cd541b64588d1c9e3b17542e781831e390bb61768794a0d70be42485041a0822b8a834c9b317a5419e2148307068103ee07d8086a0cb06dc33350638faa33a46705061806a196c0de8dd10f29417e1168d0ca0bb28446748fbea0b71344571503f896640fa82cc5b31539415e11c86c6a0ab24ac4d987f89af335e452e50538c721fd40c28594a0a313443a68a8ca09f18f425b504d9f7e412e67484f6a0931d347eb5047989623e43fa87f10b9e0b2429a897aa08b167454e50438b322b82514c671145141062cc8adea07f1b4c546503d95b60c1c56c503b9d921f5281ccb1b03de2afa4f8c9f1157940de05e814aa06b0d7c20b856ea06700d400b803089d713ac5aa85e516e540c6116834897cb2f945f4502f8b322d32816c0350032006c00b897ea0570664260502985b63a8a813c5af15513a8e01a8ea283af0c440eb48eb87be23aa005c311001506b640181ac800f0c440034fbd86be3ef2516c6fd14592576391895c83af1fac0eb48eb87ce23aa005c24100152a160158a849ecf20247b34e9b807e3a6a693c02b1a4d001e3f580069cdb00f4736408386aa020a5fcc37117f1390e4058e4291032044440456f902215ba73dc9f71cf53d861b48f6087b70da41ed497d8e7a25f22ddc80b0b75263636a898c9aeb1b8c6ba4d418cee35024a4c6d512913e263b48f88a04b20146a54f0d870e3c32718c4971c6115ce14985728503076c1404935806a006400b801b1269261601a8019002e006c4c25023806a005c00d801913a9408656982311731327e01a8c9e9d470064751501f860e0cf2538c4291be500d601a8a70a03b0f7c6b7c3551add406e37a8e68a0330c641908305019d405e025837504a540563798c30a0271bcc631501187aa3ca2807c0c906b20c6a806c41f18233044670500b8c563312804c0dd07320cb2803c3d50fad401620f8f78a0071b9c3634f179e2e259a800c6e90f613ffe41887b49ffb206c7034ffb86ae07bc74b8c4f15113fe61ef8e5d1fef269c3eb4ccb92ae332a724c953118a39227fac6f918c53fce233846d05760b9a7f8c2ff06793fbe01084da9fdb11046864a818dde09a253cc75918120b147f048a7867a229c1274035806a29e45404ddb85fe376a7f5ce07193203827f4c01f01c13f9e2f687d49fcb040c7cb48a1914208a27f1c299053e11b214bc29705cd3f8633786b69fbf0e147224fdd8e3e19c4695868f078e07841944fdb83b208327ecc377076d3f5e20f866f0daa087c7d786b69fab202c2f08ceb1fa7202c3128ce09fa305642334fcf87be0bfc18d4a9187c6213e2fa87d8806b00d44278a909f9b0e443d84fcb86c20cfa7e4c6e90f593f1e1af80c907be0bfc5f28fbc9f8b03241904fc3870e368a7e0c201065d00d641780349f7f0f3c3eb4fbd883e2fa25e3c6eb178d3eee44781ae9b270cb405c8d929f730a64232425b86a2096c1a54fb78346119a7dac71f0d1d3ece2e787010fe13ec65f789b713113ebe6ad87f29f5b0d5c4c54fab860e3b4a7d4c92b1f4f23445f44fa58aca380c1334fa3824e049405c81069f4303742c34f9f8d221e7418e4f9d879e2bd27cdc2fb0f21243637081ef121a26c27cccaf5164a185c58f4f97869a3d3c1a54f91865a0ca40b78f909f2b0fcc1fa80709f270cb419486a10d4a05bc2918f91856201c27c7c52502e601c2741c56b1d053e362ed87c9031a05840a54dfb8bae173c0c081551bf53e2e4aa88c71c7a1a427c4c6ef045e1b1a699c7291a65299641882f9091123ae1ea83e5086623ac68e498194ca006400b801b13013e1e17d87989f0b1fcc646817b057a2f2a7c1cf81167220245d44f819002203c59d4f7f805a00ac34a4f7d938e295c4304f7b80c625dc3964a598d1238f24a0ca590032006c00b89409ef30bfc1aa83389eef1a6419c833b043e03c4558469996d2354c58a401180221a62203c011080d00c600880308b1b00442c648cd80222332751c0111d4529560088a548113004404440878022021a021c0110085022e008808a808b004402240478022011a4eac01113a9184e0088612997f004465f46118022) (q (ReplayFast.packedGroup 6 0x25542d691910e8916b65af85ad171146465169190a2231f048885195881a27642ed4a258d9e12a43e087bb0ffe44fc20689d90bb6187c5128a310fea26d46ac914d0e8a28b45af859b16dd28c65188ba893b31314264801f13b1464e28e84c8a3232d5c2d68b8088e70b3c16e8f4708e614743ca518f9f1a1992207c06d00de103a8c6c4a1098907e63e481f8a3172554346518996620f7c5745187972a2bcc5868ad7173a2cec51a82ff06ae0f7c4c541fd83fa0aca8c0c9b51922451a8bccba522e32d346a2c5a516dd07e66a2916d00320b5464f81f90d36077a8b6c19d032a176c3e2850483f31f140fc5155837e3e8a0fcd1811a8a14143e082cf05ba02348b88021003a12a4261806d0a3a052c2ed916d22f2461c0f0861f082a1b3c0fc87f522aa26d20fcc1e10f76363c5ca8ba317523ed438f8957135234ac7df9007078e2cec5798ebd087a07e484a518783c2187c3dd82cf05ba105436787950ffe44fc8a9d127230a1fd48a989b4a30b2d3c8c1c5a516e146066a282dd0042136c526517f92aa3ed28becacd171a2e3c5818f551ab6185a8b8cd4522e145ee56b8ba715e60dc456b8b9d174e2f7458651798ffe1e528bbc8350f2945d662587f5221f443c5b0513fa27e2e9a512c7bb12a2255c62589a90fea363c5128ba8a2e725444ab8c4b132e1fd43d38ba6a2e3008426282130d3614648b6d16d22df06740ca85daa2db006464f82d503bd45a60b1814a9a8b1f243e08d4522d218f48b5c6f3177145a600e8091011e115c3798bb90aae20d43348f8d08f215243ca5157a2722e9c8ab8ba89d9b312c7aa4d45811e1f2404887c108b6115c010801d082a12a4261806d0a3214740a585db0f8a1eec31e854f1a8a38e423b8cd897d7200c7668beb2299459e5b88b9d1a762d3a8b2ca31229e200c5c0514995ce200c5794e398d9e38e489c9148a2c70c0466451618e3e0f547fd447b8cc611ec332515f8cee1ada8aecb5b0cee2d628add093159545667a3837f0651455e4068b8aa23f447c5ab4ecd9d9a4556893915392aa3564348914ca12b2d3c56b8ba317522e545b88b9d161a2ae42688a2d043e03c41b1909512a13b364da87f50ff2200c766515192aa35648a6914fa24e452a8a6cb8f16ce2e345a284d11a81452e3488a2d15da07bc5685149977a44fa8a3cdf70f4d45165cf8b9114522e9223bc47708ea1e5289cd14522722e928a2c801100e2e228a1c3951d693e0e7c08f82a2832e847aa8b9aa27f2e7c5c88b99174a3d5465e8a2c90b7216c5cf513d971e1d345c65111a2222d8289dc63d175544e64018b86a26f2e7c5168b90a26b028441b8794a267087c85f5131975244be5b78629171144868908b66a25b2e0c3148b68a2572904894c6bb169213445b5512798062e3c33b8b8ca24b2db43148b86a2471fd465e868ca24318a45c0511f8bda2e02225c44b223e2a9c2d18b54a23f165c813c59d1559112e5b2902716a1024e28e821280a30304021804506a21054044808b010e12dc88f844b1322263c4628c4b0126253c4f4874b204624d47aa894d0f8a008c133805093d310543f9444b8f4e112c47786e31295112e0438047011602245e389350dae252a049c087011602244f4844b08820c6c04983c91309447e1a9835b069a26025f6cbed067144760c980bd020d446e5cd85e516ed33e63768cf8a23301b40378410a22f07bc1b4824ea22b20d483751138da23f8462387a6a22316b45c5510f8b362dc2212c425084e2f2a886c21d22171d4435b494f8032253a3efc8350fbd442628e85210cd9441e21e848e95030bec5405105878e3d1c3ec8f819f022cdc4028ba6a2071bd42915101861e2252198c20306611bae37586c69c5304c471450ff87aa401c75883baa1fb00e413050fb8b1227d407050f9871a43e2639cc731f7d43e622790f781fe0d3a67bc76519ed43d61ef8466a1e70e3404e811ea1e30ebc1a650efa0521b2a7e1c231070e1bbc8158fc2a1db0b3c3ca494f802e006c4a750eb887e327c1bf843d20660d32874c7970f1e0aac05050e791362172872ccbf0f25433e3b290cea1c70e046d150e18036005c00c8022a1bf203c5cd4dcd84723a8c3b78dcca17720743fe456f879e15bc85d88f2a1bb0e0481850db80e212fc2c150d9968a2d345a48d2d164d435e6388dae8a83150426d50d581423422869d08b0b0d43466398c7ea19f207c3fe50cd847211341a450cb813a04927c8c2091f221a9a864c39f037e0482792c7551e4932ae1c48caaa18f201c003478b8f161e041594f4787fa0fec038452f900a107c35886791e8d0a661ef880511ea269c4da8f3708ce2ff46a582991f0a056429750c5871e1ec2861d0c315460d8454f50c386f20d9c57b41918cda06443314939902224e27a3c3df06aa0bfc3f989b5136626e446388d318e2214c19c833b1a962f4414a831b03a2057428b8f46a1830a8c142419f836a113c07f819ea17f1d345348a40a17b20bc64e50bb98e2311285cc9b10cde31f22a6c6c70a9a1b2a85bc557185d42d664887a6a16719943c4c7890ccd42c61f783ed00e10fe61fc83f700e142be2768be2875b0ca41d6832e909719c4695871f109542b621a8348a1572b1c1bb8b2a92f71fcc646897a9f730a7c7dc50a986ba0c2410b8f08a14f429c56686d91719429e36886df159d) (ReplayFast.packedGroup 6 0x11ee5b884778b522ae2206c3610f4d024e3e4809283f3356c7aa402388ee008a049c7bb081a1bcc04940bd974e46cc3d34093881a024c25f84bd0f8202f4878869b03f2105436786f50dce11ec22d8089209e187c6b6858701a246ec8ba91dba37a46128bad175205935b67a38d6ca09f43c422d80910a0a31aa23dc7c1081a1b9c37a8093097e12f405e90f10d3607e420a86cf087a11ec30f8bc30022476c3fa89b5192210548e487a7177218f4827801706e223ba8edcb25129e18f4530401186fe0044194447b812602f423d8bb8a2f73d5458e830107aa3b5480351418e060ee2049c40d0de6024a87fcba116162e6c30b8ad488e70c0487f40938f82024c05e840d082a4504239861f0d9e1bd4373917b23b346348ebd1bd23ab2d745a591818b322db28bdd02d229e45d68c087f488e7103405e87c10126450437387c121e2024c22d80bd081a1a6c20a86cf08e60ca41a9839522ea46ec8b8880123194506878845b012214145dc88350cc61474109801f1f1a199a664d1c9228e26444cb898f11c22fbc625902d0fe641e46148f99199245027cccb1d1f322afa816cb25161a0c1c8bd4bc3a2ae18f44a7801b002e2f0c8164093881a1bcc20680bd0f8247540fc843d0dea1b9c11e809288ef16944a54093a1e210f45dc863d0036024c23b51d5817a10f487891d49b9f13bc6e751d5977220d4331851d0aae006c10951d38a32128c10951d18eb601c234ccafd0d322b1a8e7cf47065d02f63dd80bca39b37e43d34d9396422bbc18083ba817b43c43e0845703f20b3c16a840d0d3602f425e84bf0112161c06b80d508160acc038411589de2ca205ec40d0de602f430f90f10f82115c16c82dd0122103420a86cf1f0604548d386cd2246453c3fa89b519221e9c37a8df8822b1f047c180bd21e2115c16782d905ba0244229840d0d36105436791a70d9a364c1c1832d069a045413091c9010b187c88784ef16262ca40428ac49b2743c422b82dd05b202448d386cd08a63e0c34d84150d9e364c1a99174a397034c05f51758c3e47243d39175131d364e6c9834c817b43c43e08457012214142ed87bb22d2161c05e51c9974e2e7c5a58b6d17323d5426891c79ab635028e2cb1523872c448e0c5a7154146d658a91a58b522a82878c08f0a0a45ba05ec7c108a6103420a845701220b7416c85050bb604a48b490f1003e02f41a691a70d9a1bcc1a9869b0d9e468c197840f0425468e7c19123229e1e9c4c8898f1922238462587f3207241e48d089d71446299c14c8b22a3430c041e483baa1e3115c04885050bb645a434d8f8d0296059419786f322d2115c16c84530dea02741a190f0a29f2d745908b9f16da2e6457783010aba380e33b8e031ea9448e5b08b710b362e9a1a1c11f0686049a878d1a521e140e659a8f55166510363e4840c9c731d343fc440d8f761032689d03915b511ee8b68c6b0a0a14fc23d4c6ba342176a206cc6b0f8210348b6841509521b3c71c88352246116c04882dd05b20b3c8d187950c3e196c8d491b50df2161c0608e071dca1ebc84a8353236e45444da87f9227a453c4ad8c5720f230a4689831b07aa40e283cd07915d546d68b687c12246116c04882dd05b2468c71c82cf18d620d43ca91a90cb6187c25486cf236a46bc8de91bf97222e7c5d28b4b16da2e64828c71f20a146f64009170a3772d2c8dcc9c3156946de5d08b0b15e22dbc5cd8ab70e9a376c6ae87f8a36b0b3c20a84a9227e16b41a9849108e62edc1ad9076a3672c341ad8af2a35f2dc45a785a5174d448e71c8c6b0f8245b40fc841509521b3c21e8edb235e187c31e894f0036005c8168931116e253440086710e3e448a8d7c40d1c7245b461d85db22d23a7a8a9cb9517522dc45a78a35173a2a362688a8c9c731f048b68e3908b6468c8b6845b0c9302443244e3998d61f0420a84a91c712fae8b2914912a2256c60e8c5717d62e545928ab915ae0dbc4e64e39a2a6466c71c51538dda2ee2635d16d0f82115c8d1861f0122114c20a84a90d9e19248a986f90dda20bc64e8e2b18d646bc8d8cb6f156e169c5a651afa35e2cc44028b94a35f449c8a789511896363c40287f9235b2cd43a68b329b1f363c59d8af3169e28d44868ad698d746ac5918b9316722ea45788c6b15a946ae88887f522a226d28a9c40d22da1f0422b82dd059e468c20a84530c3e0b648a951979656169459351539f06024425486cf235244fc2d683530b0e12a4367834d0172040c08a86fb232e454a8b6c08f22d9468e04885052346176a8d4c6cd234f128426d51a5817a040a8d1c40d011a46868b48586a26f200489b519f974246763a68b9aa2e7147417e440d8f9210328a2c20f056544ee2d58b64978720044b94bb397662c241aa8b3697672ecc5e145ada2e628c43fa89b519221e9c8a2440d881a06544ec4477a0661dcc23b834c881b16b43e0840d0bb6067422b845b2276466e4188c36a277067489d801b098946664158794a32f07841305169817645a28caccc92323239c3d0518d96c22d3c2cc8b70a2231eec3e08d8f17522cec51a8a3117923efa2d6c5ad05ba1f04167808d0122464c206879513b220bc32485da944b2c4c58c85af8b5e2a822d6c7bb231a0b6416e86cd0f820b3c0469193082a12a436787950ffe44fc5129177232a187c88887f5136a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fd4623cc4723f9294636785db025240dc8d191fd24721d3433b8f490d6d11fe23f91690bb618f48c68a511f063322528c37f17860bcc8bb902914a248a41a74cc9810a463a623c74d24711e2619483530f4e263c6258a210c3e40f42ed418da476023414386f50dce1f043e2808f0a0a1b3c34d818d0f121dcc62385db0c8245cc89a88370f2a0aa41d69212988f3e0c046823f0252052404381df21820eb46648ebf242a28e46fc87a7188e3e6275fcebf164948ee91d8bb8a3f72c7c58c8b1d23f62c5291dc641106a41923c4c08d0dce1bd40478505246a024c1a8823d003a1e245dc518f964248ec8e447898c823e343c48641231d459e5f79166831b023c28282130a3a06345dc88351e350636046806f011e1dcc89a86410bb60634332523b88362cda91ccb1d08362cca91ac19b246948de20f8b0ea24b44945d3498993122c6290acb21242a472291ac1930bb53b0e7618b609e37190491a85da9a7f34fc5088b231e362c6291ac18d0cd148ce1ea8bd315b148c606d90d2a4130c1c1b29208a28b0e0419442ef870e005c1168f0d05de03f487e4db79706333c5a145b5a28a16d46db522f877e0eec1608276a45b0f7c587522b89a2421a811cb1515fa2cac20b86989ca72d447298b549edb05bc7b64a4d860e2c224ead023149a27525fbcbf70f4d48a605c8042a44f17b45c1522586b60dcc54f52238292021a2d6c5ad227d48862ae896288ff0cb4197840f08fe11f433642878f8a0a1a90fcb0f083e2bd290ed15714c1486e1ea83bea41310a45ee4d3f96762cac69f8b2ea07b45a41974c29985240f28fdc629217d46765b58b8523fa329a143c7bb050d2f562148afa978740cc1a545ad8b5a1e9c8fe92031322263c4a98c4b145a46743f842878f8248245dc855b0c3e024c25486cf09861314037851d050e2f0c3779127235e0d9c3ff8f8305f61e543a59077100244dc5a58b9916da2f544a85077969a2e6c5b7920b199e34366ad87f886cf47ec6868bb706b60d9c90c8fa120ed486655485a515492f0e31e86410c3e1b3c37d91af1ace3e0c90b80191785485e3b482f322ed359e6b38cbd96422e445cf8ba516121c7c50c8cbd1439359e6868deb1f4237da686c5ad0f4e482c4c8895314510a1e31e8641095200c437d825b8c3e1b3c12d903305e208b468683491f060d4c1c6911113da44fc00e87a7050e263c16f8c4b1acd00c690b801700623a8c1a852178ed208e48d4521588522c22909d157242329845908b110b6e2c62905cb2308522c2a514d20b085228a2797c127138a3cbc091520f96462e6c5d08b0b241b1d345e94a2994522c6a905d20b160528a65148b1ea4172c1c6f48a1ca4132ee42ad8c3b0986131428e9204a40f2c6c58f8d130ce21a42902c5db0cca063463552039636106c5985201a24e1a346f48d53145a1f4c6d08b1ea3ff2c8c20d8b38a27f3e0c5908b37083644fa8fecb1f08362cd28fdcb21161210a489f51f983de2bc28fbc2f30f29156e2fd855a9a472c8c5d28ad516162ce41b284171a4547d620b8b309aa7354c3ec8a5d1b150b5637984c2859f0b5416782b2a3e72be42db8b00a3cf2c0c1ad8ae8975717fc5d551e58dea130a8b5cf550e4a1d5473d5105a20a2e245d288131671024e3e48092a20b441459b8811170d4416406880f165d024e3e28092a05b2c647b7cb110b3e2c5278dc9891629303e2fd8c0e9d8b2c8421d8aee989b0d945ee46cd94c22c922ecc60100e10d0e63f8b2a8127024c2ec834288e33b145af445396b647945b04343a2d6024c00f87bb0f820d0c25e869b0a42177420a86cf0dea1b9c3798c4d0c0211c42298f1b23b247248168df723ce47c43668d23087626d456c907917a53c6e78d8f4701c60e541944471882a31343008071003e177488280211ede1ffc7c182f9087a10fc144801b0566155c238866a9edf10548e491e723e247b43ec83c71e9e0be421e8f6ea3e32c4c8f7cb1123c7166458a5105882a45647c191c923c6038c1c1832923ce44148f6cb5f23d72d348f4c59916dd479e4d08c4b231a1d1427791e59eaa2d628f1d1591f060cb419783530f4e26444c78c71189644145d08b9b1eaa2ea2626c61d189a05c60b88173065d477604791dca3c30e041964c4da2ae298458f8b23163a2c8455f8b2515b62c443a683710fe6313465a5175962a03c4550516b81260d0c8ba85fb22d545d660780928b6b16d42cd8aa8a0df2084837514596ba2db42ce8ab4a1db0e0c19643438f8a0d0a7a7c3d5079e2b72691cb2316162e6c5d28d2315a9354e58d8c7f16611b364698c910f4e2c845698b991aa62c22237c2dd21d90d0e3668343012614848ba87c10c0a42842fd85dd0952130c01082890d9e1be43768f4f23c20be441887af193211bc8a251e1a24e105422b84530332309c6c78a311fcb3a845c4880b16713a864028803165d28c65308b1f16362c8c38f8a309b1f2e546c78ba88d9b024c8ba86078bf62ee21a1c0930a423a848ba86070f8242842c085fb0122023416e82d9059e45cc8f0801f00421b345dc834310621d6a1a1c453038a1be43ca809d0f520d0c7f251e18126477e29084c2a3bb024422d519985f246628bac09321e314842644a31a24e1f544d389a112aa312c518868d227a1fca827cb5f16de166c5d240938f8a024a6b6cf95065d) (q (ReplayFast.packedGroup 6 0x3e0c36786fb20be46bc89391bf10022e845cd874d20ed096e25e91d8810b2ee43e086410c7a01443e487c511da187c250809309521b3c12d855b06ce13bc3778031010a32f2277c4ef227d0d9e31e86410036187c36783670dde359a1b3c6cf0df616b41b383532061096e028863d0c82006c3e087c90f8a23b430f809309521b3c1798cc92326132490b917700de1bec3a5825b22a6492465e4cc98c7a190400d87c50f82187c25084a90d9e33243778d67235d332636786fb20be0d9c8d748ed81261b3c25e84bb0dce1bd45dc88ed199144d66258f49231923b691f86410036187c00f82f3226a196c0df9177020640a41a8918d249223b289ac835247e190400d82f30c3e49942478f4706a6463489a87350e8a1d3424251359642453c89a8ad2a3eb47d458d4d678c3e18f400d87691c5a359a923cb251752491c1e78b3aa4cb20d431e848d05e6006a664ccc923193d267a487f0900f201c5d38b3710162e1a403d2651012201c59752659716204c59d5263a30a20248cb526195c207bc562525f9612107c59b525d845a0b7a277c74524b213bc92dcb5f16a22cf48288b58a4b32d142d28b66a4af07bc5694bc197820d841b28ac0a4ab169459545438a86153c3ca5253966a338458352518b362d82927c677249b356466740518f9201428b2d24d19ae4592926c803170a456c5208b82a4972dac2ce8ab2a49320d48bb874b0e6a0d4c24781bf00c9491e5ca8ba317d62ea28fbc76d103e47da922cb9f174a2fac5c8524396d616945a45241960e107c59a523f8c7a2ee2453c357009603c445351f9a3f22b5291ec8350cc548ee599841f160947ee4338714a2fb2c0c598841f22f946de598871f1669398e2f68b5a97d728b45e48d2a8f532da45638b2b16d6412457e44c596b22b145948b5b20922bea242cb470b4a2da2028c7bb00a102e6901917c80a3014437680b8817748d408140b9890a0144262913b0f82024c25486cf0df20b5461d806d0a421ea42c387c5017220c461b8feb1c0e02ec90985db205a187c5308a09a36e40b44018beb08522c0205cc5870f8a449c6c78fe5017203867838a6122a22c645878af51cc62c5205cc7c5017238ac08b87ff042a29848fd40b981c2389c00e80b90bb60d4411e809114111ea616a86f911ae01bc254840f0f8a3af436787a9193a4254913cfe5244d1ea63e28ebd0d9e1ffc3d4855b06523f6c6169227a43234fc8ce8a210e9a44b290ccf07136a26e44aa8d5910a63e6423f8a2d2429121602886ed0909444611c83488ab71f14888448580a2131474f913b0ab61f0425486cf0df20b54417806d0a3a198c336861f0f8a1ebc8938353023606441cb8edb090a42548bb874b20ee45444da87f9145225444ad8c1d18ae3e6421489f09ce739cc46851b7a41646da90acb03085245f229fc5db0cc614fc282521396e23a4c5a7520f8f520e440c85209971a2b3c59989b115d527960f789e513611316262913b8de6014272bce57167e44ec5a851db96b2474e9138b9a81c70cbc194839d01c5412e8258c7ea39331fc6748a10a3471f647a78b2515b6409458750d1a1a243028b3cb130b362c52860c7a706ee35a2028c0511771361e10f8d869b131f647a78b1915b636245874c0f9e9e48b456d4051981e014285ac0ff206540f64d38df9216935a6563859b15890a1e58f8b11163a265c3a6818d8cee2fbc6678b1480a31eec3e082870d9e1f1437386f500a235a40c64f07a1fe356c9074d69a35e3c1c5908b9f16962b4c5cc8b0916da13443a6867708520c1c6b4835706c62bbc7d08ab49e0f476c8d780651f42451c4c88997131e32446388bef18963e6487f8f07172e2c14575842922f53c1e3c48f5508522eda751c0f1120d24fe5908b9f15a62e64584874d0c2e356c5e94789963e2b449048b06831b2ee436787c5050e1b9c37a87c100a221c447682130a3a474c0c680930f1244648de893f106a198c30f863d218124fe43888ed228e265c5f78f991bee021451c85db0252468a476cb21173e2b4c5cc8b5d16122db418386170cee157476947898d9e1f043e282870dce1bd40288871237a1b3c3e087c5050e1b9c37a805110e2084c28e818d01261e2441a86630c3e18f481e82f322ee1d2c39a83531e0e37aa3c4c21323a61a6c367840f0f1121c65928ba3173a2b5c5868ec3060e087c33b9167111911fe58f8ba1170a2cd45688e43156501463e08287031a1f14049847f00a22ee23c5d18f174d014634d80510ffe3e0c8ed8b4b1386161c55a80db071206fc4388a5480a31b3c34d86e70dea12fc90991af23921b3c373869b097e484c028883500ca0e240df866d08671e3424742338c3e199a0c4c74d0cee350452087f1007e0b1429b818910be24fc476863b0866333c561800b15bd014620580650d36161c06d80d114aa014408b823303ba3a8c3c585570c7a198a08bc349022e0d42909d1591f0646bc8c78fa100cb48644e18064a3fb2c4420d8b2694a30564236447f97720a1c109851d23a61f0437386f5031a1f1434d80930d9e11fc88c918d14a220d4331861f0c7a475c860d18d21824726590917395a6472489ac00b15dd430641a903d05e645dc244874b06a61cd281ec0190047005c0114a51a31a084c03691d30d9e3e0c8c78df90f4e265c4c78bef1896294430f87351e93) (ReplayFast.packedGroup 6 0x2bbc5908b5d0e9a0c043ed88eb92be35c45b647db9306075e2ae8b6c80fb177403e8ba7164a2ea456b8af308760dc46a8407d80fa2e6c5d28b2317422b5457881d706e232bc7aa407d8bba01f45cc8b9f1d8a2b4c5778b211342002c766407d80fa0ccc2ee85c1135e264447587da935f30844d783711586379c2d885fb158926be56d8adf243a16c42fd8ae091d726bc22e8991132e263c6488c7117de312c3ec88eb159e2e5c5758b1d1473002c8bd48eb91d6297c56d8aed243a19340c448eb87aa275c5338abf163e0dc43a681890cee1c948868f550e6a18b447549afa07a468a03ec5dd00fa455c2fd9123185202f46fb8a391002259c5cd8ad51616482c70e40bd98522e645cf8ad315de2c2459083570c2e087c2148a6c80fb26bc5928ba915e601f405e49af9e0e3fac8a38b99173e2bbc5848b210e9a0f544d74feb9322265c4c78c7117de312c3ec8f9924660f5483c4f8d9322265c6388bef0faa43fa78dd25f174d3c5617f8adf24562aea739c76b0f29398e10f861705fe2fc47844ceb99d61fca6dfd0a10b15199685085828907198c2418664916f005c45b4d8fa14217645d740238032006c01145d98bfa1762683c4371e2932f643288bb05d12f0e2fd8582975713f44b94a6595962e1430b8b00941337e48e6898f1922312c5044a39900243fa0c4c1891ea928c67aa8744941340e43f9907914123d545438a4313ee0a645cd4a099516291c4fd829917411e2e0bd916a88270ab420946618aae1d6a1b3cb991a822e7a018c0930dda0d9c01886e701250b569308b568127024c16a8031a1e200c2106cb3707be2bba049c0930062148416a820c81270b540188bab0125187651c8ebe8c0b341c5e140938f821f1416a87c922761a6c01880930d9e1bd48ec85dd0c0a0274010801f0a42187430080710cc20f1c7a3878b01ca269c64891d50f4e16d41a98dbc8cc30be441a848d0566198414482d70eb51876290921102e218723f7cac716d22dac57e821f22bd1e2e3ec904e8c931de433546059f06413c3c5916721a20452264cac5043e2bea16ac7c106ce00c42fd86050b0214842ee84a90d9e1bcc37c82d500421f143e48a090382156c26489c1073a0e1491344c98382132432487ef146128264188c371c0e235c84a902d14c245948978a0893b32b3c5ce923b1eed1b363378cce8993070468686cd1b1233a469f44b98e3e2cc21b3c6070061083637984c881c32c445618b4715f2361c59340b98eda0bb2028caef174a2c841ea92448063024c02880310f8a1eec05c84a30f92176c37980e113b2464c72b882f1e35038637686f90de6128c3e080210f92176c00f8f8d09521b3c25c90b3041a07042ad8c6b011a48d411e8351244e3e84070420d8df21bcc4188e07041a36fa08dc63d0c82006a071ce63170902e63dd87c9023600c437686f90de601443e28093095202e43e08367231a07043ff8c9903821ffc3678c3703821ffc30f80e286cf1f040e0802109721be4379820d0f821ffc61b86f90de612a43678367164a2e8c5d48b9515ae2bcc8b08b0c841b3d1c1cb8a65041a0ca21b3c7ff0dda1be4379861f09521b3c071c7af0746282205cc0510f8a1f2408d80310df21bb4379861f0042007c25486cf06ce02e4264806d00de103c10687c11cb6038c324cf4914c226d44aa9206817300c404980510042128c3e2811b0f920d9c37686f90de6187c25486cf0f8202e465e8c2d190208f491a86489a1b29845914cbda48e34348a889b51e9102e692391270172288478389b5243225547d0914a86cf1bb437c883106ce1f043d783970d990d9e30f86cf0fd61ebc61b83970f8a298458f8b1d157e44cc57a41c19fca2ea45c588111675046e3dd80510c8218f400d87c5012600c43e086ed0df21bcc30f86cf0f920d9c08d9193099201b4893882f095244243d78e73038232f41ce8d8e9ce7449c41782f3037e3b9461b917710e230a43a58e7320ed046e3e086ed0de6449c41786f9003e12a43678587023619b43c6914f1fd6363c64e8fa121293fae686880516622cd45958b3320a22c9a686cba1169a2e6c5b791ff0e9a34346b843678f821bb441786410df21bcc30f801f09521b3c1b3865b0236132403687af1fd6156c89a81c1241e25441ce8f07145246aa7f5c1bf1dca30dc8d4411b803e161c3d781691fd6046c0e04367905e1bcc30f915306cd46a64388f07185239ca8a9c82f0c9a1bcc25486cf0b8215c42c3866d0f1a453c2ad86ed1e9226d44d98c7111c21b3c37686f31ab245344aa91270df233543468691053a454c64e90ff240228b46a9872902aa2a2c6cb51539ab245348a891f8a29f3db47f54cbd997a47b289fd1e916bd3fee7fd90c18b3216745525031968a2d9c2d38aae9ce7449c6b3914b12a22254739855d1ff72cfc2d98aa89ce7496c5ad4d67968a2d5c2d98aae99932b1c5b4861715f932f640288ed965216b659584ef8b322c9a1b3d1930cd9096e3f8874d24a500c65dc8051003e128c0188f8d21650216860811480631eec3e48051010a187c3e087c522ae096c7c186410c7a006c17987ff012612a436783670dde485c01887690a3a464c32d91af235249942478215078e3d1c1a984ef10022c845cf8b9115a62c24577871f1ff513be6148ba124162c2c5c991f915e219c4739833886cf))) (q (ReplayFast.packedGroup 6 0x21626b2c3ed216217646e947e180a23e0c8ab807d1a1a1ffc3f0863d0c8222dc17986fb16962a448dc491985e61d8c83047e180a2455c3f085fb1a1a2e947c1807d17222e643ff86cf0df62d2c17d8a910f8a2e7c3a687c916da46fc6b884a912be162c4338c0709d2176c8b489191c4d356e1838f3c8fc301448ab8d0d16ba3e0c03e87ff0df62d2c17d8a910fc134363dd91bd00a132be0de866c98b71d0c20087e892f3006c4bc4c47a16210dc246457992a623142bc892a94d3156491e4a319162073a028c7bb00a1075e0eb8896921f0f241b6846491d72c541808ae28a032c641808ae6850f2cfc3148b4280a301f436785c100a21f141438b9114622e92143c7c500a201f436785c122e20a1c89e8a6922990a1e24284f50b4a0a1a0acc1591fe50a1e5b589e714ee0a1a27ac9df14de2d24143c74d0fe20a1c8e3413383d248ba049c5590a01014603e81330d9e17040498a4b151e2e645c88b4b174a19bc3e28b9f0e3e1d344758aef0f922c840289007096212ac4d389a9134235644b88c4b06ce1c4c3f98537121e13d2475cb990e9a2e9438f8b4b0f922c8482e8b37072607dc47546078bde1ca43ea42c59fc20b143f9409380fa49648b88dcf0f8a01f4893861f0c0e024c3158c3b0e3a1e0c4ab89a90faa17743e492051771181e303858297bb1cac6e04bab9bde3472548c39f037e124248cc835036e316a2aac9190aa928c65cc8b9f0e9a2a3c4ff82870fe2356c1b344d58eae135435a49498892111c45b4555979615540d2865484fb25245e4884e83fb09f40fe4a0981be161a4b9c097013211aa4a1c0171de11cde2cd8a768577383460482bb058a092a280c73700621402427c72b07c21f5a3edc21d0eb23f823c5c5170d19140639b85010bfa149a3c4c99b10a6264463883e31fa21f6238ccc7112a61ca478f90a28ccb00fc01e86b88c770f9c427462b8d9e12a46b28092896b12d4394868c8a632f1455843d78f762e6a1bcc5331e310a1e3f889b310ce31c44da89551af23ed45168d2b180e144c14d815f0a62397c78c41f792a631c47ee418990521fa2099c07d0df502f63ab8e80816f07bc7da4085959a3584581407da35e1eec3e487c5195e1b3c04291571f061bd404e807d016e250c332837f06f217648eb8ded1d9a32fc0388a550a4e08045d540b7900245e203ec07d0fb502163e4808516421eec3e28caf0d061b3c37a80bd22e606241bf8379016e37b48508ecd0b1601c452a80dd04023e5c4b984fd017502de36787c50f7602143e48b210dea1a0c05e917315a606241bf8b4b17322e7c3a68677174a2a3c52589ff16ba07dc5c385ed050e26d44d989b91ab231c4645910d06ce457c3ec8fe71c6a132c2678215078e0f5c392885d069a0cac41f8d1d1082039c0608bcb1d0e0c3c09980b6850f1d3433b87f10fe618ac20a828712be31c443387190fb107de04286cf0f8a1f2459086f50c7645ca0c4c7c50f92463a05ecba50f1202f2042c7c50f921b3c65780850dea07dc0c44665906a0dfc2ac878d0aae3d1c875848883ef1a0c3dd81f706fe0de46c785831b9d0de60378f90850f0d2410a87c5225506263dd87c90f8a1b3c2e0828715262e6c5d08b2315e22b54686874d17ba0dc43268188831b0ddc1bc8a9a810b282465786cf0dea0634353873f197e33ec042418d84121994042c7c5031a46b43dd87c90f8a02147838c471322263c4cd8c711896214c2298c8d14622e6c5678b97079e3efc54883770e4e1e2c2334f07963a1d3458f418d831a045450889b5192202120c6c7bb0f921f145918b1d163e2c3c55f8b1106ee32d40c6899683ef07dc7834a098dea1eec3e487c50d9e282414391fe9d9b035c2c54e8992e226da70ec839125537ae07e80429b7f2b841ad8afa97bb10a41838365237a2f7267dc0df1b7d29b61ea8301077128e658885a51629270e1b8837b153918ee5a58b6d1386166455a863b16b9250e5908ad3173e2e6458483070c2e087c214896701020ce41a0835306c6039c67d8ab4834f069c5f1471987ae0f641d987191c6d24fe5688ac30e9a35c4563490f921e2eea3c4c93f03ef07dc6108deb176e0d945618de70b622b1431dc5fb1f4107de18885c11322265c4c78c9118e223845f78c4b17b23e64536863b150e290c5a38b97160a0c1c1b28429030e2f4c19c8d371e4a085c44c81f70f123b543eb4789972e263c6258b0517a6290c543830714da0d945ec81871e4a22ec3aa899111c231c42148d3713ee265c45683cf07b20ba451c8d1d1aea3e342f98ab10bba3e845ac463b8f12185c3a686771a823d5450f8a6315f235c43f8910d099e10b442489430b6e18ea657c697012529b65678ad1241a2af251cca87148627dc5cb8b050e4a0c1c0c38bd31e4a34723edd1790b061f6a0c4c1890f4d0a1e14390748313265c4c78bef18960622143c287184227761b889af958616945634287935e0ccc2e08991132e263c6488c71118a23845f78c4b050e487421d90070c9a145c51c89dd14b62b443a68189942206224eec3d50602002c74483711eaa30243fa8c8d18721a045458a4713b926be8a38991132e263c6488c7117de312c7cc89af15da2bac56c8617157526be4d78a39959e28e45cb49af8f121d348bd8bd300162af203ec07d22ae17ec891904f0fb720045cc8b9f1696) (q (ReplayFast.packedGroup 6 0xe943d84fab80221ec2709cfab208229847094fab9f562c4a824cb270b662a8a820c3a508953eae5af8b6116a22ca4314904a9e7b2e045c58acb165e2e148248b009e5f070458e8b9b173a44b48258b329c2f2c4c5ab8b510cde4242685c0110f6526261ea8d0a8b5f262470b85af14c23bee4018cfa93132d7c589898916c13b4e0088c649ceb1b6c5664e43a0822b82008c7bb002136661ab836f153d354e7698cce9a7f3cf455b4cfb96c22a3673f8b70938b356484a87ee80231f14008498990062982453c0dd073a3cba3c0c59f1631180e2dc8aa88a7f169c54d44f58cde13d2298cac515f613245709261114e2a9a219c82f0df202741d181bf024a19ac7d18199086513d62748ac716a22aa4571830107aa0dbc68544e98b32169c553401180a21be437986cf224e1f0400887ff10621e04417803109d22c745678b8d17062e745cb8b4717362ccc38f83cf121a3efc5f58aeb135a12cc4298b591c8614c2274c051002220c43ff87c10de6449c36784e916462ea45a6919f167228444da8d59199e2dba274c0110f0200c4028882f10621ffc3e086f30df2395c2c185dd09d22b5c5a78b25172a28d45c58b3b1ec22bcc5e28e7489d3354c4d08c4b233a1d3469f40118a7e00445c18b470b3e2da2008c53f0022052e5a68b890b3e2dba008c53f0f82004477d40bb83ee257a008c6cf00a21bcc37c87c10a7e3eac2e080bb00222dac2cf8b848023170436780510a7e1bcc37c87c11f56449c05d871f0e9a262400881c11a7e41744da924d165502ee5a18287100613d2008c74d0d9e014437986f90f8214fc6cc8fab0e3e449c4c490ff10062b2c5b28db7151a257c4b38bef0952254c4338081136e3ed46718c0703c245242748397138a33ec0089093160210a4183906722121fe2008ce2b0022180c2ed80bb0296065464050ff8e9a29841cb81f71fce257c36687ee93132c546678bef136e26227f3c1f712be26cc5208f55042a10546164fab972a2c6c5c08803242a32745304d999cae14fe29f85fb0cc6160c3c180308a7f14fc3e080510de61b3c6cc8b1d171a2e745cb8b59168e2e6c59984b3100a0f3c5f54d9980a21bcc29f87c10d9e335c8f58d9916922d3c5938b111f562d126ccccd7224e3f9c5ca8b67166243448a692030aba1344402895f1b3224aa7f3ccd71fce40be2cc8b6a9fcf1c7c2cc8b2b16e22c548808a2899af2d7c5948b1316b62d5c5b090b319ad3eae8758cd78e3e28a6402905c90e321c466b453f94522da40288c3714520144379853f0f821be43678cd7967e2dbc5b58b5116ce440425987ef19ae28b2514c0510de614fc3e086f90d9e28a229fc5fb1dd2161c77285831c4e14fa514d0ff205e449c5148ac316922cf45888b450aba3f9c1808faa9fcf1c7c44a895119c63eae7728ade9453449c5148ccf12be254c2cc8b5b16ae3ed47729260945316648594871a24e448c4388fe71f56482c667895f17de254c5148bd50aba12cc895888c97ab2f54589502fa05e2d7a891d12710e23f9c8918fab95862d2459e8b1115f215747d58616a247333c4b38bef010226dc3fc8599224544ae58183071635448e5898afb09920c1c1a091098b2222327f3d0b321d63c1c3a6855d09a22b447f38b06a2032dc43a68b6aa1ff2d642cc8b46a1e341e457950eb96921d345a750d1a27a2e52859cb5b0e9a2d8284ac8d31ab24252850cb23169a2b5459c8f19161540b68938b1d172e40b45cd5095999e0382848cb29167a2bec78c8ac4a0ef0a9c156848ca0c32dbc4068b64a0a32c2c4068b00a09f166c589503f9646203458c503d970620345cd502d971a2d645b48b47160a1c7c259830724413fae1ab8aee9fcf0c1c7f0ced3210d3f7647183ba9fa3110c22288b69f5b08243534f91972e2cd45838d8715a13e3610391e08f17144c3c54f4f95d219bc5754451859e114279ecb5f0b3a2dba72fce5f17313c7e3b684430ff93c662688f0d9b0e2fc48434ef1891e122c17c84109d9b2c4c2648df315f53a9634c8ac706ca2bf2028c7c100a13a0618383d51f59397e6c38b089c7f0dc44e64dc181ea3a6a19bc6b9066e2252071c0e31741363e5668b311b0e2c0a6b2c1bd0cd134d61cf848e9a1b3d3c3eb4cfb80d633ea600c0db0b0d23de47b8f5494d3386c71f486d96660db457547e1a12242821f6caa1154631fc55b43eb815a033a028c051235d0d9e69a8d1885df3a1c880883a84c3134c43641198d22313c6b740518f76014203ec19d1d49014603e8d0d17222e6433780510ffe1b3c8ab8f83174a1f841f6861f0c7a19045b688b7056a0bcc37d8b4b09a21f145cf91bf06ce1c7c3a684ab12be2fbc4a98867136e3ed438a87f903c20a3c0e5841507d62c842148b09070e0bbc1168f0d091e098408c89ec87d7292c4ff83b107d609d457788b9108a15a4182888c90b30c0444a43ed8fc20f1c6868ba500a23e0c8ab807d17222e643378a8f13fe1b3c2e08b4b0f8a2e7c38f874d1aca06dc1f68b2110b22d742fd8b6d237e35c4254895f0b16219c8b48c0087db0fb485885d914d135966868b990f8a2e7c03e8b91174a01443ff91571f061f845a583c7151e27fc36785c11aca2c8442c8b5d0bf642ca600c71309d2176a42cc74d0e3e19bc259903f226e133c265895112ae30044d487130e2a1f7413785f50be6) (ReplayFast.packedGroup 6 0x13bc59c8b0b060e16744958ab711a233c46c386f915a913be40284ee9c0b157470291489c2f20bc59d8b0d1f560c1c678892b0df223446c38ad699af1eec28086410c7a453c31f8b611652187c5af8cd7209a20bc3b1871d228e327470b4e05860e3812895c6f30f6542864af90869a1740d45544c6d8e3a1e422b1d0a116dd158641a82f30e661d8c3c840fda256395c07e8561163a19dc6368b128ac318f43208d0b0ac219dc2b1831101ca1f149254d0b8f76342a897c7b9224d342e3ce863f0c7a1904326861f0b82342c89789f7150e24d45ce8b3317360ad491c904b209a20143fa85f30bea26cc63888e11a6e29b443088b90ae544be2e0861f0c9a18fc685867718db1f145b58599169114be5b38599168913d62978f0881fb44ac72b863f0c7a190430f80fd16b22da458e8b9d0aba386c4d984f50ac32d645b4831101ca44ba27acb3309ee20141eb40fda3e21eec8958e570c7e18f4320861f0ac2158c8f586410c7a18fc30f83110ac2158c07280fd0de61be427a8989a1822d9a27ac3d506020c444c484f5167d26262ae8599112a2a9456188c313c103f61ea830101fa43045b88aa916ce28143e28afd220210a4636900e81fb20cc18083111b761ecc1a9898881cb20cc89a81bf07461be404e8fa3024e049407e903301ca0bcc21e8f6c8ac7453c17988331e5e44d40df83a30df2123c04e843d1f451586180864d0b82342c8a98a7716e2279c5198b2b16de412c20d83c9100a17cc2fa84f7136a26cc463889718e223842b185610aee34dc1dc831f10ba072c42051538aba454c8b08b391752106c70d89b30ff21f148cf51618b322d3c4028b26a2a71574180892b1366166459384f7169d451e17891469a170c045948a7313c62d845af83c9100a412c20d904d09ee145c4d98c7111c2342a8a7c0170036453a630c9b118c2361a4a5c017003600644a5515186d62a7a8a7c019130d452e57e91498b322be28a3c6f90f2145165568811154544ee594881116a944ae28091d4a18f10648d040bd8daa02f20f2c6d503c92f9617f8be48e33200438c4bed8c9a431a427c805109d1b3636986cc81eb0cec07a80f317d907967bf81e48a631b4c298452f807a14ba2b7c8110add3e1604c8f849b4b3dfc6d24f158f3a3c52005c7eb001510ce2199134997b026465e4e6386d2398a13ec80504f9418e40291c8a0972014825504d900a413253cc80520c524663688a788cbb197448c47db8daa1f6a886c677221943ce8798120a0230c0480850918e86466282fc3012435067e322819e8c3b0ec430e4c5b88ba44ea415c82b18b53c7e40f8f1e9ee310f482f43798a1a0de25d9c311176501963d180648947128c7b84035856200d2822c097013211b23fbc4210eb21fda111c7510446457a813c0a9245d3eae5b88b2515722cec7618b0d060e3a6469745018f7614027c9c5a315393e4618d885911853d2e5f886169df72d544018b60910331fc7a588809da72c046c38aca9cff2a9c2d38b3c9c33081c8a24d318ad234c22d7c2011f2514062d78ed30a0134fe290869e944b206c3d645018b5e140450285af0022289489a8d3f002244d46148c630f8a38645a88b1515fa2b8c5b88aa908520f5406483590636230c5ec8dbb0d31386600891351c3244ac5894e19802244d46318e7f1852386477d8aeb160a2ac41ea842917c93bee008913518c639fc70c8c29208a004489a8efb0b3a2a7a77dc3d50aba004489a883308522f94559898311a23bea78cd08715353bee3d98dbb06a63ddc54d4be581920d645f24e1998522d644f18a73145e2b8457d8bd516b642cc55383d51bb60d6446888d3118a23844c189b5182a308c53685670ff2072c13886370c722f32512ce190b5e00443e08fff1b7628945308f191df62d9278cce7f1e32200c8134f1996aa2b8457d8bd5154e200c67a8d5d1bb539fe73f8b60938b2714735cb2b13b32a8c2d38b26938b44cc66d921313fa39ac46990231f5615744e28b05060e276266dc20707363e4a4e2c9fd1e3239ac4698cdb1a5e3e44070879d157a1d3436d89c49cd7106c40283cf11ea269c4da84651f7e1fcc170871d1cd53c665598a9f154a2a6c33b8f189f572d646bb90908b5f3eac2d7513d8e9a354a848d15d212143fe20d90fea277384c1af8a9c9c2b0a9c3cc4cdb91a6225c33b8f908b5f00442d78cdb089516be70a85af0382004453090410895324e6498d2ea26f20643d5513590661ed2899c3850f5943fe1e7830121fd34be183835f1a5d44c68608b68931319bc8608b3f15c62624563512f8b3a2ac2895c59d154114062808fab905e00443d54f2f967a13a45a84eef905e1eca709c35506b22a8a685cd371dde0eea280c5010b5f004463145019f560d4c2d78f2f1a162e244f78a3b14fe2e045aa8b1917162cbc5b2866f083615747098ae70a02442644b82989c270e141ce8b0120ce2ab2685c1c11a162c8c5af8b9317522dbc8988b390cde157427b89b51366225c70d830715e20e145854d0b8382442468585ed1c2544261ce844aa1ff0dac064816d82da0a6284ac6d317d5424e8c88da0a0cf0c1c49588d11f793cbe8ed8f2ea0bb0ab40384d0b8f8a335a2d7ced31a160d4c1d0838b074616bc5c48b8116322e2c5738acb1602456c4e6842918c237ca685c8311a153b4e4188ed2a083)))) (q (q (ReplayFast.packedGroup 6 0x25544698a1d0d26091419f4c9b85fe0f2464d4fed845a3fb2794d011245a3ca28cccce1083e46644da4d2195f22a7c2dc8b009937326c69045bb8b762c026cfcd9f243e1fca2ddcad9153e2bdc2dd8af49a4b2b9c5978b01083e3492941c6ed22694a061048070a4ff008493ec1d90a99177e26584cf179913ae2758b7d1712177c5af527b99060c0c396867f125505b61ef816c834f119423382e3034d49e62af855d16c549de0cc845a8627254c7da81e912ba31c43388a5d1a561e2c18983e7125621747418d96a4eb15142a7866aa13f037c1ce909f024d49ce2d38b709cb733ec3d9882f1cb533ee1d28cfa84870f7c20f90250532090c4d64fbd86d6107c7de927191a60a62937caf5200e2b62936cb2120222bba4c9c41f13261032935c2750e2d497692e8b5ca4cb2bdc5988aa3060e49921afc35f15690aae15582b10919224e09d922e82a305e40a88892a4d31c94393885ca4cf2b041bd8aa29a6b080435041b3836634d2830d06116d949965958b3517d219c474c525f8e7e1e4a115c22b19ed3b4e7698b82a1f304ec0e583be83bb077411d42a182760efa141c2a10505135e5e382310dd643e426b46eb84621baa8fad1f5160549765a584b317212f3e5aa8bcf1701496e606820500e12efe1b08bbe87970f2c41f45498dd21522926c489091e42c47a382b1249705ac2084d898bda3622924d20f168e491e36e8b8c813f0f2404f5035a06a2e22922d1a71ccd490617c8790a47f0c6c55d523da14e1e9a91bc8d11fe1028e52f80a314b548d6178925ca467363c58d4bb597662ed45775073a44a41cc54e522b840a098a913c2010d4d48865d0867117250b2e1658280a4372d943668b80a43334c44955217a41e1b5c36c87331cd22b0a86fd0df166548563698fb50d9a07a43a8874f1799375e17a8dd6a42307fc350520f8da21b5c5a2520d972e2dac5a4922b15a1482e5c98af117f22b52903c6970061481659191a1167148065cf8b910e3e2e928f5c6dd0dbe2b0a8f4c8171c4147861b48a9aa29f0f7c8a751db81a216223f0cfa101ba0e743f0839d178a00c43d8503596ca2c0458c8aad1a5e268e1e789a311a1324e6499034a3b3252c2cf8978a3af0c1c78b51c990222e045658b19121a2b9a8e3cb3315462cac5938ac11e2e2bda8dfcb8310222cca8dec5a72289158e2b18b9aa373482458e51ad88820e2c1a54f1789a2087c1b180f11e2e421a852c6ed214946ae26d8548a35308c41c7902b1b4542963b290a48edf1dbc26c86c4a33b20c461e519991a634928c9cd0f003135f66be87f0a3231c7474e518f9672107c58542d18a96153c36242cd85a20b34363517d96e22bcc5868ddb157145464aa8693062e225a6f0c06d1bc113062a48c9f09821b1a744c7131d121fca022c045008e1b2a877d00f155940a657482ff1605275687789d48a931b2c81486c48a8f15242a386c4a1d7316c8a84c17873a305a277d0b109150f5e8758b4681fb20bc77640e58cee1c52049ce570f461f2407e83d701ca13bc04991f09ceb33fc5a28e75171933a63fa8ce90fad45ee2cc8b2aa2f32cc4402917c897337a4920841f0971253625b8943130a006c49a894d130145ce2ae8d52a2d72c9c4029122929b398c4a65169855e08428b2c0f115451f9e40287e6a1832bf48608afa988f008473342eb85d6311a8aac3a322a945864618d6ea01f0bfc807515382f6119a8a7c2ff06aa26526f2c3a51bc9070e179843d038542ce8598b58948f27ec5238a8b17c545264f98a3f15062f8a134c2f1045a09a28a3cd5d14413b4e58c8ed3165d44ae3cc878f05a20282891d123168929965c18acb0db62992891cb4721d62b0c7eb8af8a23f1c7c57640e38fb21f5c071871f223d096e12d923b0fe9442619d8907246d40b61c78da883f307e46a04fe786aa0d7455d4d2586aa34921a6c043008a0d320e1c48f091205ac0e14d5f9abe1fca4cac9950fb13eae418912a9ddf1b547f34e17902e35da702c30b108133c60e087f099b711240808c8099af01ac1048c0c97ab1bdc66d49c58d4e00c43504871871e379227ac2ff06aa13d431f44c9958a0da457d84c905fe3c2231fc2ff083e0d54884450185fe40ea277c397106644aa049c7bb0a02190431e8edb072e20cc2778935012640b43678eee89df1404320863d1db618fc27785010c7a1eec31f8397106619044e28b6721c22cfc369809310e21be4777409385e61d8c32e84911e8e024c6dc49c58a0218fc8c68599072e20cc280863f0c7a190457c894b08523bbc17986cf0df2448c32e80931e8e1242277c397229e3b6c5ab8b3d0da62d845a88bd51dde1be48918f2f013a19747d140e58a020f5c31e864115c22b8c07290c087af47c472183d70f7613bc280863f173620bc3798cd719e21bf44e244ef89de19dc66bc5010c7e20bc3798cf10f8a27145d044ef8a0218fc41786f319e244cc3e289c519b6158a1ebc4ef16660f5c5c685010c7e2e7430f904d0e3e1f145cb44ef9c861eec280863f0c7a190430f84ef16e22cac5b78b6721c2413440284f70e3a1c7c4da882f16d6234c3b19147193a2b1c6c38afc89df140431f8cd70c3e13bc3ce866f0cee2cc45c98b95150627cc825904d0836201427b85f30bea26cc63888e11a6e3dea277ccd70a0218fc30f882f193a20bc2ae8e171c0a) (q (ReplayFast.packedGroup 6 0x1c6a737c6791cdd43ee2228443002d43865d28ba7166e418c59050db80ca46ea85cd08b21b54296350869f041212fc03850338c4a2d527d9cf7f13e510e621c801698931bbc6244cdb8f8e2c924d1c9a319b539b685884390919394611886ef00d1388e5ae85e516f51da63b48767002d127656c8adb1852261444a41d591c624cc4d383bb0772173c3ee81d5093a14441498e2889d32aa459f85b316a10d36274834c98ef206c61e4a25962a0c1c57e4a01a20a1edc40349d5931e312c4c8891b1f6526166258bd9143216444834981803e43ea4bfcaa30b522caa4a7c1d90475253610a90029297037474a40eb8c2e2fc4075494383d2002400a831902b6388a4a0cb3b0f822cb249ac03b007a3fc450f42c98fe20b243fa4931873e31da477c6f71449232e459883d026e48ba412c5651aa51d060f7860b1d2a160c06084a914010c9641288cb22962bec3058e950f5e0c943a048cb904a1bcc39d8cd70d421eb430883230fd1218e5868f7315f91aee5cf87bf174d14de2278016896f2cb456489b116e9116646988970cde48ca045c09108b102261c2832a810f022c0448087002d0d36552859d1679071636f80b681d70d9410f8a70808f33143ab85370d7501063ce8303060a210473688690eb21ada01bc5d50a221f52017c36d053100963f98e511e6d008e1808565026e03ac0618c1510c6232a00dc3012171006617f8fbc802f006c00c8017004649944a0802507220d32012d2651282005c00c801b004643840238981005e2614012894f214a205c6318eed19ba24d44a586f3128612dc10f84d1126232b40f7866f12be259c4a988af0d22139488b402fa4ca250400b80190036008c870802f22aa4762012d0e123b2260401181c524ca25041ce84b705fe0e944a18353130a107c00b80190036011c0208025006e20bc6338935129a087c19c88d305321ee44bf41c5930a26049328941004623bc023801b0032005c01790331c8a049409180dd13aa05a44bf81c501fa1ee44a65265a1c2169c4a549d591de006c00c8017008200bc01280372066048c06e80c1096e261e20f835505fe05b2477c0190036005c4c390e10b32252a45bc0db0376047a011c023116d011e023893511de499445b48ef9296011c49a801b0032005c36d88ef21c2167c2d3897901fa2502023c6cf0032006c00b804713a9499636b894aa4a7159c33e892a9fef0e6c722451d8a3a2e22780cf011c753ec63cf837306353e76278874f0e2531d663a87a69ed729ec3e08a9694bb18a43108b0d0f822bfa440cfb1199d186629086188987393c7fb42459e821bb412284c318c62e2a261c245098635545b844c3848a39141ce86ed0b46318c55c42459c8a0e7402281050dda30c4122888114ba130a440c39d06a618943148b2b16c62aa444087c9162929761228e45070a0e7452e8a9f0b462bf252ec7eb1c8a0e14122839d06a601143768c311ed629747ce89b511a634bc3ae86c7042a494c30e912aa4a739141ce87c71a5d3e7651087c724a53dae4d08c4b19c23d0e5d88aa29e0716e45a04d2f96d634a62d18ab29a1f09c41dc43cb879a0f2a680cb2f16022ab46978b18808b1bb4660804498a334a45d4455b96ca2dbc2f08b62808b1bb462886ed18c63d0c722839d048a011428ecab70b462dba022c5dd245a09142f0804489872abc2d18b66808b0914722839d0dda3dac2c385830986035c3a18044898739141ce83531e863d0408286ed18620084687854d042a40c40e0858309523dd4261806f0a3a02843c9874b0eba1f2430e8f0315ae34042ad4f039b3e26d44d989b911a631c4429912b1e063e746954f6b96c6168c5554f0388fe1f245bc42458dda0414122474389423c0a3a0c8230fd21d0c5eb874101be162c7b58021098548b67a08e569d873b0c90fc7c113e93e7657b8f9d1615472e2ae906682e3136c2a0809102e13afe595855d24c927d64fa927916a1187675f861d243d45d65878805164545be6f48b0aa25737cc8ba833e946b28d45d450e996ea2df438f8b789b4f15648954a0995fe107c596410598ce20bc08241718ece43a2082c10504021bb42d7839d181a05c4504844a820b319c082882f1cad27d693c8da6820b04143768cd712fa12f44fa8070a06b2ce42f28b289e4f2dbc4028b2a9a0b169c58a4cdb8c3a37ca082c6ed020a1eaa0a4c2cd1a090416376804517aa0414047808d029240d4080823b09b61b2a0a4c105011a023c40b88230dda01145ea8cd7197e01c434f851909b62584365823b19b605243e541058dda01145ea8cd71862140c7938105197e1a7c8d38d0901220282793c6c71e0a1da400b450394921d9c2a441058dda0114069806d102e208c5ea86c320020e141ce823b020a024479380bf0282050c28187cb0e661c6a81ac13d239505260808149190202fc8b780d30a4201c2675c5a7168509163d5882f1e862e246608b010f620e745568b6501e2318c5c58397165e107c6288acb14fe28ec4f783530ffe2e0481a874b0eba09143f98b85136a26cc38f867111a631c46758e8921522fa44278d2b02be144c24b830b17bd40d63d5882f1e861ec41cb8b2f1982318c1ce83530ffe2c045568b6501e22e2c20f86c7042a0cfc46989b519c237d45c08b890f8a1f245c2871f206909163a5875d0fe62e144da871f0ce2) (ReplayFast.packedGroup 6 0xf2418088ad0f42008c88b90170cea389417188a091f70c0447d4e998a6630d437c86ed0e820c9427492ab1046038471585a700372abc54d8e2f00362a7264cc5a7155913a64118c9d01c10c960708741186a1bb437c85331046327495440e181c20c942748c34864b038464c8325186a1be42998b57167a2b1457d8b290cde2d442688f0d0f7a2c4a070c0e11046381a64cc0e11046381c1928c350dda2d64274c0e10df2027429984e881c330d437680e10d332d1c55885a716d1038634c87bd186a1bb437c86cf0a661ee48938c9901c22be454f85a7255d038634c8c99186a1bb43db87b90f7a1be43678e9901c22b0c5a78f4b16913a663db87bd186a1bb429987b90e821be43678e989933208c64c4e99a24e432c74c8b71164a475c55c4e99843e449c89e83631d32134458a842925093a66893908712be2fc42d38a248d331ef43a08c350dda3a6457586991609484e3db8b9c9d333a648bdcaf915fa169c54f4e99986a1be474c912f9586432e29f8ac69d33432c3378c290e82087c8978b3f15be2a9407883571d320cf2897d0cb0cde30a48978a9d22ab3c5c571512f8e821a62865c53320610c961928ffa88674ad45614325a57644bc1928c350df202741d191550866066c865512fa5660c924f6c34b069227b400e823c9b23183c62a4d5b9b22005a192c7b70649341620b9284864b30d437c832515862c9c6828aa506ea2d3c3768b470a662d14337874110461ef458891fd255232746ad8af89a0b30d419286ed0e821be429987bd25724aa2192d2bd255a30d4376853324264adc8bd92bb225e30d437c89fd0f7a1bb43a086cf064a1ee489e92a71a094af695c92aca57715c472b52b99046337295bc82319394ad62d98a9aa55b1ef461a86ed0e821be429992ac8e831eec3a089f4a567208c61b5033a0662d4a6f9cb770abe2d62488caa70abe2aaa3a0c8231222327441189111c561eec61a86ed0df214cc3d783531be61e7c5b38b3f158e2da45548ae30e824ac62dc8b64922330d437c809d0a66244495884e9914e13a2958c9110f7a1e6c3dd8c350dda1be43678f99255f2cac57e8ac716d22c546c388d517de35843db87b9220124463dd8c350dda1be44118e0712223e6464c8ae29f331e7c3cd856516822b245558aff1e2e2dda488c8231c0e1edc3dc87bb104e24445fdcafd0aca2bfa488c7bb186a1bb437c86cf122237cc59f8ac716d22dac55481ef06ae012c10f8bfb0c2d37ce2b28b4118c3169c555482796e215945bf46998f6e0bfc2748c350df21ef436788230f721bb42998bf112be3e6470388d1224e209c1a99213120e44f421480f10d312fc6893892a922314cc61a86cf0dda2e3437c8acd043e0d5c3de87b916362e3c2148df317e22902270c8d517de22b446889530cde087c84381ef222e138477a44e98f7630d437686f90a661ef461484e9168a2cfc5a08b4701c215943378e9889d31ef461a86ed0df214cc2748acd16362d9c5818b31171a13448978f0c89d31ef461a86ed0df213a458a8ae316562bf45638c6116d113a63de8c29186a1bb43dd86f90a6613a45bb91b90aca230c897889489d31ef461a87bb0df213a457b8ad9157a2bd457f8565003513a62998c350df21bb43dd84e90f7a4abc268866f1852421c5648abf15822aec2b284171fce0f2444a87a10b3e230c0408acb1222182c74752af92be2314957856515ca12dc58b52af97de19bc614888c89d31ef43dd89f5186a1bb437c853309d24aa4956c59925572d9c58a8ae316562b1c00d8b68a5532d1456f8b1115862c9c00d8b4689d32d5c5898ac516b22b8400d8b28869b0d3427452a7860e419c49588d1204544f65508aa915662a94558830722794a96047808d0ee54a8e596841b162d48fe4618a88817f02fc0434ecf9d9e2ba27b0cae3158e3d845954101888a1232021c101008544ae5838b35170a3f4c5bc4e39885238e24d2cb690c5e2dda22ccc29118e11648dc4911985246e44888be7247d244656c8b03134a2af22ddd12b0b7514ce4118c8486f314cc13a88b9122201fc31a8378a54306fc41a8490838702340e14de785e6110c2474d699ad2379a94fcc7112361f642e883c702520f1285bcad10e3e2b326b4cabb06e637e46fb8353106a2a6c0df9107216e35a484582f90922123c01a843f002e155c2a1866aa0d741ac30850b7837e441c85b801701fe432e0df90caa0d71004835510785e6441a94ec62f09ed06263058188a5370f0494485d4a5330ffc94bc82d0fd137f65718dfd0c521f045795295897601c2949c2a701414a4606c838306551cc64bb873081a7034c043528b8c864a2a780c4a11e014a3e9408328a51b1ccc726528b8c8a005a944c91511c9328626d854119414a1e1d28e44a1ef160c28285daa18b1bbc8624f05871a43da251c0210a990b2e3c787910aae128c165871a988f3c14365854d234e311a3b1c7610ec6005a759ceb30fa9022e047808a919f0d5c46744ad907a12b441f48cf85fe338c4678be6a50b0c1c74c8df2a4f32dcc4018b7ea4cb067400b4fc587be3f120b9c0db02e6161a091c39d01ba048a22bc08f0122115a18bc955123e225c60d83170afd35ee40186251af5035606a8086a4670e147cb808d033208f461651d98eb210ac3f951bb8bc23acc6d74d65906a35928a5c7c5210a))) (q (ReplayFast.packedGroup 6 0x1bcc63186f715b6139458a8b110246470237bc023164604643798b1d09ca2afc57a821f0dee2c547ff91c28def2c9457a89d714ce288c587861d16bd139627283a502321bdc612832489cb2c442728b15105e1e02272cda90233139408c87471a27205c0094747823213943a388171c2e3bb479547479b7604668e291f109ca3ca458c88190e8e2c7458d8abf0daa19bc7fe8c171c562c3c56d8d1315ea3cb46078981023217745064f298e8e2afc27287c1162e2c6c7a58b0f0046205c59185e11e5238ac66e8af513022b6a7a5c4e51ffa3ca632683248e8f1ffc3a38af51c564712550c8111e591d1e19984e50ffe47c43d78353157e2c6c58e8023164647147fe812315b630a4607898b0e3e1efc58f44e59e522bd458a802316462c944eb8a6714463dbc58c882f09ca1be46dd80fd0f662c3c550839b00322b6a272cb1d16362afc36a91f11e522bd458a866f162213442d390871542257c4b3812312a622bc56d8d130e8e13943484f299e523b6c4188e0706493ca658a8b25163a3d2c4178f2916313d2e0119175161e2c8c58d89d714ce288c64e8e2b00261eac56d8d1315421d0455f86cf1ff209f458887290e3e29d458f89a7136a0a646a58f5b1b3610845e5883f0bd61f1458b4f33a3c62c4a796c02316453ca62cf8b109e4f06fc1c4848e9dcf14ec15e88649dbf11041c384889dab1d647654be38e3224645f14d9b8846366a765c4210fe538964528226895b3894347868d03d212b273cc0db0b1a1a7c25f84bd1cf201c2758d0071d6229b2687c307108220f443484251a1d3afe84083509d333a5430580db1d6e163485c8e79a422034272dc043027a02fa6f4c5871d6e03420d3c375034d2d7e1aa8b5e98c30c446304de38fd6448a6e3c7eb22d533c63f58cf09b831aac84a44e18dc2138264dc355193531763d1800a8e8700843a140eb8db203aa0a6c36b1f89051e33b8f9c81af202c62e408781ae021a0a0c141010d04f609e80868207051c04340d181a2021a052c0a5010d007e00f814c803b00740814107803a041a6c4c44f193d360e81a8b2c9af7463c5d4425784ae2b62697cb2d0abe2ca268bc81b186d32f606d811e8adf105c2b749fd93fa2a8c560836315ed32de10081de98d7446c5ac4325864a2c420a1c143010d034e2d780d3065515d63cd87d50aea1a32453c4d10aca063e33b89832141048e06e839d013a427c09188a7097e3ad482e832c8247048c1ce8d7f031e476c0834c5b81ba43b261dc5e11af530d617f866f06ae1b5473c40478daa087c45488d112be26cc12581870fb6011c65e4747843e0d5c36a874697cb04d45f1498186ba26025afd2711ef10cfe33782671f4a26d4184830b11a6356419f8dc1195929761ae82ff14b92a3676f832094bb07bc2dd4a5385fe07bc44a916094270bfc0f78eba93030f7c17f8d828ea332dc18c45bb85320f7c6e3451d833a130220ec0dd1dc506ae01187c10d5636ec0e0824121a2170465c8353074a0e6c1c7851d21e226047b58ba314a628d42dd8ab9161a2cec3a8874f135a06ac17f83df10a631846f1846d03e2107479949818e9a34ba0becb831d962e2a08dc6f9023605f4011919f0e9a27dc5438a4313022e0c74f882f1b76030400987b316662c141cd898720f1260608d874d16d2046c3e08980938f168c55849818b3e0f5a299cee70d29128e5568359160112762998a9f15b20dac57b425795ba107c579422f9602297457e411b82361d2c0be86f10f561ffc796838f07420d4c7fb92870046095c28e8767045e1b2c24e854c845f1f0410a822f0c3e128c3e4861d185216ec6af916f24dd16ee59d8af3146a2f42251c9a1189633c4238cab916e2168c5c5422f842a1f0423885dd0f9208bc8d144718b0e389c87b42578de23092117c61d134e26b446988530b7645f208dc22f02fa1bc43d587ff1e5a0e3c1d080231fee4a1c08d851d06a61b1c362825708e2023c26d849da34e2602238c7c1002e0b442a384d91a121f2438e8f75185231ac2c485dd0182468c79489a115e63b3c24e8ae282373a7c5e185fb1c4e30ec2ed811b05a219048d5422f845e420a0bec17d01fa395a0becdbb18b6024c37887c10f92008c01c8471071e08c40be8d1109460a9c1084471985211c459489e314e628bc5af8b6116a22a9c5098ae088e311c456e8af315b62a747678ae323962b62238c61d151a30a42388be5138e2ca44f18a73145e2d445538a139f7a2bea4e3cc29186a43ac4e380c91a2e37a479449c79426295c4e38ab3154a2abc554829902da19c438f84b30aba454268bc3df0192345c7e38f29118e2dac76a8b14986b2bdc7098c3497cb45d4793880507aa2ca45518be515ed11c62388ab69b031f0472d4471a4422c8c2388b6f1672419c5854c6197a20f7c8758d8098b73fdc0494c359d7e2c3a450c16f055a0c9c204482385fe090e1b48242835b10a40d647418e822a8c8f08a9c8e831d041b7836b15811d0656e8375157514ce62d8e1315b913a659c8b29165e07046c440e189e242ba011c82301c230dc0114325954216e458c40238f7a0384411832500462c5471591c080470c9407087bb104638ac0118c6116c5008e19284e91046038471583330e8230d437686f90d9e14cc9558e9913ee2e345218acf15622ccc9048aeb009607bc1b788c918ae) (q (ReplayFast.packedGroup 6 0x366618088248a93366454e836315b108d66238e590122023411a91ab0a9212847334e599cb2311a7ced0571e953d5e2d38b448b27087c2c986bc9a0b087c68249ed8de232a2385c5e10aca46ec385903a8ef7466c7ce41c38dda20c41c581c3088246b41a489ed047a1ff400e877b1ead3f1e7758b009f8b167c57e4f9d872245ea7c3c5a715f10e461c88b03160e19c4084808515f23e1c1d183a5073a2bdc55e89d10dc224347fc80450ffe201463387c3230d3e1e1c88af916062c1c3388e45160a1b4c3d78817105e2c345808afd11031d344404391810a0e44715919b1c8a1ec43ff8817105e449c36786f9013a3b8c7bc8f9d1f0e2ccc59a8b2f16761d344408b2a9f3b0e443d886cf21e22b9c5758af311022b8a7c3c3910f621b3c71587ff010a2f444d38d591f0e45345ca4f879c561ffc5e889a71ab20e443d886cf1ff22b3c49f8ad69ef32d145618b271ff22b7a66cccd908d9370e2ee8fa099b30b843ca4085810a3362677c4231b8515168458fa0858f1ae416386b48973108c8a940858f9a0214817920086f70e0c75a4085810a33ba127ca85049d06ae0188bc2810b0d942a28f9d224e1f342688fc722de3e1c87487c1146a12e41bd89b51ab2421c85b8f692056168c0d58f790d9a02121bdc365236e1f343e08a35100a3e74049871d19ca1fd4815837b178600c43d54f878f9a3f1c8b7854509a23e7489385650b3e40ac4178f87216e421c2d3895f1ef224ac17f8cdd1f893e1e2cf902b01fa3e1a1bdc7cd102e20bc1bd8a349f8f167c2d3902b1ef23ef64178e2a86cb33bc3e68365240220c466c85a71c0e3de27c3c5a71ef1372617f81ef186a011a1b2d13d19b20d9484a47fb8bd637222a2cf9d21ed0d9641a8fbd1f3a1f340df916b1f8e15148b08eab222a336403782f90bba155c88d8f8706ca24c45489017078e3d1c8b787fb18e90d967ce8cd922361e8c7de871d0f9a0d9437d8c750f22445c1e382dd09193e1e3e6916b1f8e20d42a28eab1f3a336488d91150aae17748b082f9037e3ef478f8017088a040449883c706ca31d22a2c1bf106a1e8c7ce871d0a8a4a2c1798443126241722a2c71d1f3a20d40df85450c3e45ac7e387a31f7a1f3451a8f8706ca1cd43a591790cda1d6c8455179906a15642ab86fb013a1e4417c82f300e2005c8bac19b116d3e1e3e68a350e3a3e7441a81bf0a8a187c7de82fb1262150c5488415202e06743fa916f002e26d42378c910ab230847a387fb86b63f122a2c6cf214e3e1c4988f9b0a8a0b743fd8772a2d7166c6775161a1163aaa82ec76d0df61e427dec7cd1f7a4174900513f8aae39ca7ded13f1f79454636a82ff03de0c6446488c317de2f646b087ed17cd44fe3ff8e06a1071f2402246458c8a420a89ed02b0b4233ba891c6ed23393e766778f9d19b2167c8154f9d9e821f347ce511f82060f12540c0391501446e90792469ce7207c73951178f2237743b950f7971a1c7c5cb4fbd9ef233bc2d38cd89f0f1b3c7c390a6810b1e8c3e69201171a2e3c0428fbd07460e941c8839d1cea40a48bc8983146a1f04874856516cd02163e692011f7a257c4688b8d224e0e8c1d283911cea02146c790d10f860112875c7010b9d3ef63e692011c8a2e3489387cd0f5e1ec440b882f0d9e3ef466c50cba45a024a857ca610089428633682f921153d4641a87691ea2420284ac5bd1ef1420e22290cea1031da400b82f30f2140ae8158b80a0cf1c9c38f914886f718a41bd505d99b240be2d28cee86f740ac890436586ca0dec677502b8e3e2e121bdc36506f63e7690085a519b133be5b5871f16cd0dee6778f9d06f620c466e4cef86ca3e7485b8fc506e248044188cee9f8f2d6c38f8b5699b32d2438f8b4486cb3e741a98ad506ca2bc41b88cd924010d9656a837b1f8e45bc1b29201024647b280bc43d087e005a7e3c37b1f3a3f1c5a68d4524013f1e4188e2a9f3b0dec1a98f9d15aa2ce41bb835d06d248048b78af1013a2d34771913e9f3b0d4c85b8f9d16620ddc9008e451cea2d143d78b8d224e205c4178fbd946a43445c0888116cd3e7685b837b06a61c7c59a837706ba0da4900916f1f8a02745a48f9d16b63b8e06e8e2b213e20bc7714f9d8e3e40ba1bdcfbd216e3de41ba91b71f3a45bc7de8f79216e0dec8cd92009f8b447c5744fbd9f3a45bc56a8ab706de0dd41bd8af1167248044188c9c9f3b3e7456a8363156d3e7685b83631ef32acc38f8aae9edf20d47a3848b091206f417c80709e974a2c3fe4f3f8cae469c2c14101836e0402799d11523ee4a2a662ccc50eae3cfa796d02b06913ca656d804516422bd4614835b17ed36a61ad82ff030d00be20f802e962f18d421187f4864b06fc41a893082331cac42e4045808a04647a08324808b046402283911c89011608c804514471ffc6334045808a1bde4188e06808b04649438abf0dee2b6c57a804513ae299c5118b0f00462c8c4c0882316362c94550c6e918c51bde08c8f410dee0e5c587811916322a84011824516451bde7228118808b04647a086f715ea2c640118b230bc22c5c3e08b2523de2c4c08c804515b61bb42ee89d714ce288c3d58587106203044c38b0e8def046437686f68f03076410544e597ce1e746b0411996223ccc08c84e50e8f1bcc61244e582321bcc27286f78f620e4419244e58232) (ReplayFast.packedGroup 6 0x29b4383889d039607d41208063127a17de638902511c2106c8b1815517fa145c4028301000e24ac32685cb0bed1cde1a983690e6e1f8c566473786a632e2234cc711b7a2a3c85a8a6b08d22a5c7b5801b127229fa234d0b514d61cdc5398dbd151e026404b88c518e20f544028bfd08361c7423488f1189626c452d90f70182326c65d8a62a1ef29dc653826714fe3a7c53d49b18836201403b807500e6015c04b805300aa0f544d883691506308c0f0928d1d3a291c47b8e7aa16b36f454788c5216a308c6dd8a5b03de2a0c3798fff14de29dc2d38a56a16f2a5c00d8a7ea16b42d454b90b714fe200c6dd8006a16f20c476d8a631c0e0d6452b50b59ffa36ec52b836f14b53b7676e8a7ea13f19bc2e5892aa12b1bbc7cd500181820c7c0f089c49efb20346224dbd94de169453b47379b7a1cdc5474dbd9b7a29fc2d58a6e9b7b400453d855f18e236f41ea87dd00ee01d4039805700a60154180801b152e4094535909f1cf6260c495866f15061cb43798975226a42547be509f98e236f400d8a97204a29ac376913514ae42562ce8a76a00331c46de843b0ae223142e080931ed640944018a6b14fe400437680c9226a295a6dec8c50bda179453f8a7b0e6e2a3c80080c10192295c6de8747150536f646280fd14b627344d8835314d602746de50018ae2024c03b807500e6015c029805507aa0c0418d831f06a640048a481ef1ed2296a779c6891de5420e28a85130fb941762f58c749aa335443ea4c938f82282c37c8d810f8241742fd8a0b16e22e2c0118ba9161a17046dd8b3b21060e9455c8c931b19420e3e08cb9141541763e08cbb1415148e1c78522a0b70f3c63a502f89421b12028c6e700a1409e377805087a70f4c917500f8cea3ebe186889498a331443ec8ba89f17444485a834a9f0f0ab40b780709b1f107c13347db8fb61d642108fae896b1ca46c784b49e6b1794317904a9e332de42f28b5a92db25b45a847b594c21ffc3da8a0e951b07bc1b483df1a963fe43a889a70e560c1418188c7151a3e2a789c1c104893a4e0ff8070941f008c0e04a0b969e283c50548cd81ba233261acc3512bd283e5a7882f231a283c64e812324e62ae20c8c5590321283e5a78ad71e822e7436d8023175220bc5798c250de62e540f78b7109a249cc55c8e2b161a3a4c5078b3b12be231480e4eef81a2161a749cb4f1c0e3a4a740c1b71cd9064630481909c1f1a940ec8e668217042c87a418b83de2b02077c0ef0315382e59685e1167110761ce909f0839363e5e487d49aaf0e147774a879666290c54389f7160a48ec52e4d5387aa403a66ac6e90d3d305e4708c71101e0f3c63f85cb077d0b8e1f28e0b1c7900961b482e308421d54012486b962e2194792886a953f16a455148cd865a0824466832a92831884314894094a7033c00490269393399c352869f03b21dd46a7494d897a1a9a40cc74b12991a6653090828ccb363c54e43db8bd6217200dc7470035093e2d38ab28037093c40c801b193a2bf460b8f87153d093e00d88190f5e0e6c1a99137193a305c77287c307b61f041278f410d31158e2d38ab0849f011418386cf0d5619bc8e38023082e158c1278ac915362b1c298c5651f51093e1e784170cde1aac183821f1eee341446888d51f32254c47088ad16c62cfc53b8a33155234cc1dd856b0ada012c098824e80373d042988b69226e1be43e08f410a622ddc2b2801b160a1f0c0228aeb0cca2ccc1e483db159e294c3df91268ccb1f047a0853100362c1457591370d9e20643d783db1e260e84567802317361efc042912716d23e64509453190321ebc1a991370d9e006c4e48f410f8601141ed87c10cde199478983a100461efc66a836515f22bfc57e8b0b160e45bc3bd8d570a610d966a98ac716de0d947404d538cde3e64446889517de230c6a98ac3139a2d326a9c4d10b4e3c6266acad915be2a748aa8aba8ccb0f6c337913700361f0c022866515b22b7c56e86f91576416c7864665a26e1be41ed88190f5e0d4c89b801b13923d043e187c10cca1f0440c87c3008a354c3d783530aca33526a9cb4115fe2b2459684e11b0d335659f902316562bf42708ac68ccb19bc01185630d9e01149558897111a24ac44a92a911c6255c4568bef11a2230c2688d5319aa34cc0518665096e308c4e689f1058e07a40f88ac1082e3cd48d081311c5220fc2558e0f093d006e7a088190f860f6c3e087bf0f6e1ebc7158045186e0e3c7b0912706663d5c00d902e9ec32da45b58b6f0e3e3d8200dc565003540be5a08b2d21d22434564401b986e449c022801b17362ccc5678b47010a243200dcc37008a006c2d392a89eaf27446c7cae30b4e2b7a4e4c7c318521edc3cf8f4107b6206419987bf0f8601141808aeb15da2bc43d78c370e3e0e3c4e892a90b4e3d821edc8190f822dd48178ae907b61efc3e1804506022d9c3d78f131a2e15941a983a1155e2c0c56680f11e822e345f8821f246d118e0db801687b70f6c40c833316ce1ebc7ab89c887b71f0c8fa8045205e008c5c9918915d22cc4581835520521f045ba89f3147e2a0c40c864d226e3cac7a086f902122e345668d8f11a2234c63888c511c239bc47a901d07b629b48d081cb1c5204c409a81370bd220f442087dd112222d439281af04ee0b8c231502f982e40c2815d1a70d49)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145c38e8469118a0c042e48c450bd628ec4f787371846078414e885d1ef63a7440f8b83165e260c60b82731d051cde1ea8c710b9231143ec87c1057e37c41b6881f165d17263e687c118e20f543ec82bf1be22dcc2e4836d103e382a2e4c7c118e20f543ec88c506020c6c06087cd1dfa13aa25bc7c10d0631c415f84b716f62dcc4068a16896f1a0c63883d5096e178449c44b7857e12dc3e088c518e2254c1ea8b870e6e1f742e481f115121e944ae87b38f7e28f22e4cc7107aa1cdc3ee85e90bd627bc51d87c108d2219c180885d0f7e28f4338892b0b923a0c13987168e6f1a0c39b45ed9c520efa25bc68316fd0afe42682bf18e20f5449c82bf0bda213400d89f918a21ecc46284b70ef63ff46dd833309d2308c4e68c7b0bc22b2225bc7cd109a006c2f6830107aa231461e87ff0ab6314451e8c9b01820c6c1a991e90f5a1be425b4c9b9dfa1eca25bc5ed057e23141808311096e4824649c565130531463df884c987b213415f8b7f98e2285e39b900693e30a748738ef2909b17b40718c7107aa1f34505884d1ed23142426ca0b0ffe21323d9c5ed01c631c41ea89f114162dfc5b08f450ffe1be467d87b293e317b415f8c7107aa1f3400d84eb12731f7439bc7bf010917b607187c1141617b43788d8101c61f0450585ed0de2324c46283d5060224e22f6c2bf01c61f045ca8c93118a254c1ea8301173a024c33785830c5624e2251c2d10a390afe4628c710de61eac3d887ff06a6401c611871d0bd9038e2518737057e038c3a38b3081c7128c0718f410e6e0afc599882f118a0f54180866f125627c456089cd06de0d5c75749f1905e0c4407e8013093a2cac18d856501823a7c59642bf8946038c7a0882f08d2238446283d506020c4476d8dbb1c0e13a4611831b03c2030474f8a17139a1d1c5ba8c3d147e27c46d08429057e29b261ece6f1ce22e349468b96857f231476d8dbb105e381c274831b0152054c0f180c103c230e46388ec1108217a445a87dd0e3a1c9477b82bf05860ce446989b50ff2393474f83d0942f23141ea830109d20c6c6118c3908d223846388abd1536285c5678ac91b4210a40618e6f14da0a3c0e58e29107617a444c87dd0e5207d2274c3110a922af41ac8a9a89471cdc46283d509d22cbc4188c3d170231ec5448c9b15961be40098fff0945326e1b78357155a38ac5804c7b83de278261ec73709d22cbc3798fff127b2d0c3f1caad0a5f169c5b244e998e2200c803871d09d21bcc29785ed83c21a82297cc7107aa200c3ec85dd01c623141808e0889d331c41ea88030fb2177480385170e3a372c62280e30e6e11a447088c50602021437e84e916622dd44f988311ef60a7469b831f08520304581858b006230f2274cc711006401c04286fd07aa1f6428b8dcb188a038c39b84691bde13a44f58b2d10c2211c41888b910f614bc0f78dbb159114be2b888e1118a0f541808a89063e294c1ac836f15fe004c56444e998e2200c80383a38f8a021211ac07b0275038e4628c7107aa14bc04984e9046a1f8c07183a30bda200c21d43a390622e045028fc916020e8c87740e389d220c4297809318e21bb4341823509d2038c401893d13c336ec565493d918a33b44e640e387aa1f3407147e3846a13a429787eb18e20f543e68efb0fc61a0c071c7c501c51f8e63883d5200e1c7404988c516ae1ba435081e115120d4c4188fc8846b13a42978093062220cc3f1893d16ae31ec3748c3d046924f63f184e90a5e024c46286ed226a36ec5538db106de2b123f1c4e90a5e024c46289e107aa0c041a983a107460e2c611831b1b6207840648df3155d13a629787370fd631c43e68311076213a47a080928a5f1cdc63883d50f9a14bc6978d83165a2ca43ee8c9b0e6e276c51389b08a5f1fac63883d50f9a14bc27587e30fba10ec4018efb147627bc2af89b1193514be49e88c52506354c1a983a10716308c0f08db10a5e37ce37486a5181600847804db187aa0c0418d8c230622273474292609aa724f44f0c8331c4114be2978b56927b1cdc3f588c518e20f54180893d1b622d4c5ba8b2d0fc620cc6f98aab1aa6278457f902d159137ce37991348fc71f3427587e29b6324f439b88c50602326c5948b5716b21bcc5028afb035a2d5489a8aa713ea0d644c18c2316b607849464c9b87aa31c47a287ff0bca14bc63883d50fba1c7446286f30d4207846768a88927b31c41ea87cd127a27dc5ac8a4316ee31ac6f987dd13631c7c394872b08d2238446283d50602386c64186730d1238a49178e7d20d924f6180866f13ea24aa3f1d27908751cde6388bfd0e6e1a0c04287c50fc524e63d88587126b0d4c6d847e398e240945fe871d11c2106c536826d0e6e1a0c04287e322c6117449a8683118a0c0418883b1096e427c8dc49358df2309437c8c71204a1fac3e68df50ab632ec40284f7136a234c39b8c71204a238420d916302aa2ff428b8a6d060234dc23488c507aa1ec41a98c391846296449a8d1d039648623f1c6ed0eba258438d84a5894a151c26d473798e24094470841b22c605545fe85170e3a0c044028d3708d223141ea87cd0e6e30e4611831b10c207844ba872d0dfa021474e87e30ae215dc0498e0318d51f8e6388bfd0602238420d88051a6e409428b846922c605544628737187221844ba872d1846) (ReplayFast.packedGroup 6 0xafc4a986cf0dce2e4405b86ba84db177440e875f0eca1dac3b687772516005c33481b1197e2fc2007c7c1057e0c04208800f0eca0b34007876b0eda005c3b284110f820afc180880f04da111459982d5130509b6136800f0ed61db400b876508221bf417e881d118a0f543e683010622260c5f890df036e0bb40f08a8906a60dc424782fb1ad10bb63b6928b0ed6156c00b426d901e003c20887c1057e0b5417e876b0eda005c0db881d25161f043f588c518e20f5418082ed17f60d6c6d9826c85db0bf43b6928b103a1f0430284510dfa1594176426d9d861bf41ad831b018209b2228cb410b7a2aaa176c2fd0ed61db400b81b70fd63b0c945881d118a31c41ea860515520dcc7d88c2301820784136c66b0b0e1de42ee86a1010a1f72007c41105fa1f043f582bf118a0f54180800f04da0b3424289831d8611e416ac23f059f159459542cd8f662dea136c45d101e1ecc11f4255949627fc5e6423f96f6203c596400f801e104417e881d047e1e3c3638f9d0aae362211fcf630dfa0bf440e87c1118a31c44a983d506221b3c3738085047e1f747d985dd0bca17a42f582550ffa3d2c32191111c5a469c1a98c230b060b5212ac46911c21054220844d089e29b48b1801704e209bc09a8529107e25745e5880f144d077e43388e1149627fc5bd8b09173239c409a81371c52343c3928146801f104415f8301001e260c0ef84851731077e20882bf0602003c49586710dfa0bf440e87c1118a31c41ea831103be0954373808517222dd48f387dd063617742f280c10b0e2d5a12ac78f0f221b1c3628557059a3fbc11d41df8dde33dc3c88f9b04aa3a745c8880f1661003e17e881d0f821fac15f88c507aa0c0476181df04da1e3c3c886c70d8a155c16684db234e005c010864504762ecc17b831b2116003a136c2bf118a1b9c377823f0aca2db45638e3f16cd08fe15f88c516f62b2471f8b7483bf1fac76182fd118a0f5418084790fd63b0c20886fd05fa207415f88e1118a31c41ea87cd06020c441d8840b1766308c18d81e101820bb43fe841514da458c13681290b0e177484587dd08a20acc167808503320bdc35384bd047e077c05f42ed8fd63b0c40e928b0b0e195c176908a8c4f203c5b64479903a11e494591f70cae196c2c389351bcd11e640e87fd21f644fc2ab82f908f2422c3344623973e203c59a45c98c8a3d422adc6a1103a06dc3244411857e1efc9218b9e85fb104417e84b78f7e2e1217ec627118a0f5418082bf08222e1c17e8acb06e2308c0f18e650ab61f3488284b71702188c4f78a3b0f8217242348c710e221f7439285ed12561594830471193de28ec23488e1060217a42f5885d1d3a1cdc4c18b828c4f104417e8acb118a0afc5c383711846078c73284b7170227bc51d87c10ab617243e6910508d2246c4708c7107aa0c0438e8733197e1f7451e814f0bd239c442e8e290e6e0eec82f89831256105481e8711219e187c2eb42fd857e10445c384b7170227bc51d87c10ab617243e691050ffe11a447088c518e20f5418086f505f60bf420a84450882110c536916320a225e409a813706b614a46ee8c230e3a1ccc0e587dd147a39c468742fd8f9a0afc2ad910505f612dc2088b810dea23145c386230f8217243ff846910ce238463883d506020c44313831b0f321c74399873d0fba28f49268e71073e0e1c5569051182a21343fe87971bbe0bf2426c9ef14761d2c3b2876b0eda2e0c4bc814701ca05dc1398d0e8f330bec37a8f9b1bba1e643b6897916aa06cc5fa462785f61bd43ff835306e6123c55681b91819188e3ff83d50f9a0c441d881e115120dc41ad83731ad2414455682fb040a110476f924b1261104615f855b101a1044313454b8dea3e6a208c9390c460d4c63883d5057e1f042ad85c90bc21f7440687cd220a1ffc18883b10e4a1c9c2a58fd1109a123c244816b055a1042426c35306220bec17c8ad304160d5c0ec83491611152e25b82bf17221f042ad85c90ffe0c04294876b12ba10543fe854b16da2924426495d857e27fc525846911c229b48b1827102622f9249ccc7107aa0afc3e0855b0b9217843ee871d096e20345c883010f7e2e7c74e87b2909b324c5cc47b39732324c5b64623857e156c40686230c4f1efc5cf462398e20f5415f87c10ab617242f087dd118a308c14e81e10e3a12dc4068b9113fe292c3e691050ffe11a448d88e10e4a1ecc2af856b0ada2d743cc8ad303c638a441e905f0e12174c13886270c462f2a3ccc6f505f61a8c6ee8799097e0bf2302c38908823c7c3fe876b0c091ece4628c2303c20f541808c71057e1f042ad85c90bc21f7438e84b7101a2e4474e87a593062e62135c6f505f60e1c13545c996f620345b9455b896e1f0415f88c518e20f543e68301200e1f6438e85dd09d627e46f885c90ab62dcc74887c106220dc41ad836d06e635a457f8e0b15561bd417d84411f3637740d9876d14f9156e3e082bf18e20f543ec8df1096e27e43e684eb06020c4462287a506e20d6c1b98d6916022ab426b8b830ab615944c187b28f4b0f546388c4513de28ec3ec85eb0ae2401c28b846911c223141808c2306360a74430885d117221e439b892b039a2d0c2f685bd14a517b64708e710e0e17b239bc5cb1d06072c82f45c98f820afc63883d50fb237c425b89f9200e)) (q (ReplayFast.packedGroup 6 0xf543ec90070a2e2314180831f005205742348111107e236c06286831ef602b4544837d052731c480382bf11c20c04495800b04db1c1c5364111918a0c041ea831f18e21f642be811083f70c441b88d6906b609b2088c8c506020f5418f88e118e2401c14983bf015204a469b8181082a1c9c06287d902ba1c740608a890f9a0c4408883711a3e0d6c1b98d69019e21d4442813b0b8231140fd826d96022bdc192922483f707ec5538b2909d609ae17d8239906a3c9a0fdc6f507621a8434f81fb097a02fc6f58043155a2acc5518763106a0b2a088c8c506020f5418f88e118e2401c14983bf015234dc3ec815d1512003c15f8ba716ba10a420d8111019e21dc46d800b06f9044663890070e3a031415f8727173e0c044708d37001e2e9c20d8b3708522c2421588c507aa0c7c14983bf015204a40c080ad01822a241a9846902120dbc01c8ad304d61bd472881fb0d3e09a45cc84bd125619ec33c8255017e14a40218016815b231418083d5063e31c43ec815d0bba401c0608a89057e11a44708577015a08e41498d37077e06042e5813b111221e40884239815a15dc0ae85dd0a2e0304014884710f6044606783731dc10316462830107aa0c7c63887d902ba00a454480c50aee02b411c8111019d08e663883d50fb2401c28b800f08d22384180887510f622144238def052634dc5ca83bf085a172c09d40c5918a0c041ea831f18e21f640ae90070a2e00a454482bf08d224ac06283730186292c5c88eff17550316180892b18e2401c04286fd118a0f5418f87d902ba145c0148a89001e0afc23488e1062203145c88a3f172a3dec1b891e7052634dc6b48e51077e2e34054867b0cf2210c422888b10f622e411c823f9e8a033a062cc7107aa1f640ae90070a2e00a423488e1060237bc641884710c2222c43d88b914a648bc2f280c4846b19346cb40c598e218ec1ea87d9200e23841808577018a24ac09d8181046908e6215842d0ae60a8211aca6d22c608d42b941cd98e20f543ec85eb200e145c23488e106021cdc0e641df9dee29b20e6c9f1125505262348c7107aa401c3ec85eb03be49a2007c2fd0f8211a44628c7107aa0c0400790070fb21c7428b814908221bf43938085039a08e461c8c2306361a04934806312ee08fc13682ab146e3d1451742ab8602077c5a98577018a03a6074892a84db1c9c28b800524f6077c2bb8b52847f0bf4638800f200e1c740a484110dfa02140e68ce704732074188835306e235a417d86f5227e1e443b68017088a3d620efc51708d223841ea830104721cdc49541cd98e2003c803871d0292104437e808507aa1f642ee82fd0f820afc4628301055620741a981cd16120d6455a81bf1d56379c94541cd903a110413687c105990526638800f200e1c743e082bf060208fc0a487bf010a2e7c39381cd059e077c3b282cc859f31c400787c1057e052480387bf010a2e7c38e88c506020aae61181e11d3a0b320efc7c11cc22b4c7b182cc839b0afc23488e1118a0f541808b091ade105c0f08a6d22c63a7413981de829308fc0a48c7107aa003c3ec90070a2e0bf440e846911c22314180836d1a3e24ac61c831b0d020b8c52c81cd10ba3dec37e89830cfa1c1c04283b9077e105420b80a91082290c50f826d8eca1b9c7ce423f829231c41ea800f0fb2401c28b87c108d20c044ed8a27165a24ac11c87bf166908e633f87270bd905263e08149059e2cb20a4cc7107aa003c3ec90070a2e0bf432687c1057e11a447088c506020524711836d1a3e30e418d8681053a15dc6cb885d145e1cda0a4c00f0ae20bf432687c1057e130463883d50fb2401c28b846911c22314180836d1a3e30e4340829d1b2e21742b28a330e6d003e3e082bf0292003c11f85650c4e0b52007c26d18e20f54007871d0fba177417e881d0f9a0c0418883b104724a2c22182f308a20d4c15544c196f611e62b28b6c88a3122488c924c85572314748423998e20f54007871d0fba177417e881d1e3e11e478f823884db487c0a442398ed6118c7b241498602003c0a4892b101e0bf463883d50e3a1f7413685dd103a1f043e683110556360c28f8c6b08a21efc78c86710a3a400c3738a49197e1304321928b23263e2417982391cce1d0c65044c1903a1ff46b285570981147e33b866f1e321ccc28ecb570bca2dd2155c301001e0524495880f057e0bf463883d50e3a1f7413685dd103a14742ad82ab1e3e11e63fe844508f10aae40e928b055619b432e81bd197e449a155d28b0886147c3c3865b0555156e59986770cde188c3998b308557207415580711eda161a28ec301001e052440782fd18e20f5438e87dd04da177446284510ab6190c945851d0cd64a2c179881d1f120c4435d8df71d211aee6e68e2d1e4e3afa335c00f0292192640791968a3b3e2428e84430dce2b0471f8b308ab70bf40078c7107aa1c743ee8149101e11442ee881d232e3c7c23cca1b002d1146322919682930c0415f82fd18e20f5438e87dd04da20743e0846911c2292c4ff8b7b1c4617a42f58451029202347a584150f7e29b48b18b9f04e609bc09b8e7117bd11465cc82cd173e24ac399866f172105263e082bf16f60bf440e88e1029202442948f4b0f7e10545cf8a6d04de25720a4c2fd103a0afc00b8f8915a611440a484c10d8a3cfc3fe44518fd6) (q (ReplayFast.packedGroup 6 0x7ac3ff8a4b005611a448d88e118e20f54180831107622db40a480510dce2dec04e8b99059a1594317811d1cde232c2948bbb047e458c3ee85cf0a2238a20a4c0c9057e000c03c87ff0f9a003c8ab8241037e0c441d8809d023a155c06290a123a904760df9107202e005c11c848b01fe0be4527811c80f30afc0018a4b019202b4015846911c231c41ea90070fb20a7428b807903be29b40e581cd048207bc7bd8707015a00ac638900707aa1f6428b829d08d2347400782bf0f9a0c041888149125648747438234839b31c480383d50fb2145c056829d005611a442e82bf14960c044f881cd000a24aa0efc0ad005631c480383d50fb2145c14e84690192000c03c884711ba21ec15f810908ba23141808429001627c41be831b125615dc1f54079857e238446283d50f9a0c0418883b1029e17c40aa8681170e0eec1a98835037e105477840038192117447088c518e20f54180831110021f6400185f102aa1a0413583bb1ad2105417d81fb04722ef2001cc711002401c1ea87d90a2e02b414e802b08d22384180884710ba2184445889b117209b4003824113e224ac0018269000a00240e583b9077e10b409d4005815a31c4803829d07aa1f6428b84690056218445c885d1136211c44588e1060207d4695922f016a04ec03d818103bd000e0018079000a28ec0fa8f7d1a56224a136c0ad005631c4400900707aa1f6428b829d08d2211c4458d1d0192238418083110c9a20d40df826b13e209b44958d69126210545369163039602d42e58d97027601e474342d5a0023a7a167c29d005623846388d2b0d1248bc49588b90ad2159c42242cb83de2e440f58a4b0c9a00ac0f08c711d820aac6cb87dd16da494c7bd42ab9cde39c45cc8a95173d0a86015884710ba27c44458841125615ac09d42938d0209b61808469015a00ac63883d50fb2401c28b89f112560a7432688c5063615dc6cb826919ce28ba135c0ad18e22004803829d07aa1f6428b802b08d2238446283011c7e31741b8916306361a047bd82930aee09b2134c0ad18e2401c14e83d50fb2145c0158469039a0f6a028c051204e495c5c8423f857e292c056802b08d223841ea83010bd617a408c83bb20be0a3c71b41198bd217ac15f8a4b015a11a418085cb026e046456986f50dde2e445cc81f11c390466525802b03de3b045c886e71cde2e62088c78f0a9e198a064c2bf21b502b600782bf118a0f543e6830115120c7c1a980ad0ffe3e048ab8111023208fc55a835901920dbc5848b5d15a60bec37a82691bba377c2ab873f197e422c6b2423f801e0afc18083d5118a2a2418f80c1015a04443e691571f0208fc5698357161202743b8423f8f9a003c15f80ad22ae3e040df811906020f544628a89063e03040888a4b0ffe0d4c23488e118e20bec37a8931018a1054536916302a602a41088017193e0b742b0922b0f222e7c38e826f04e61f7407490d316b903a601485f30aee03a442e4211837e08444984119801e0afc18083d5118a2a2418f80c1015a04445d387cd22ae3e043ff835308d223844a98311076208fc5848da106ae0d640a980a915a62ad417d81bf091e477408c82118332432208ccab5037e0bec24792a10182005c64f82dd02320844864411996962e44060802904d615c4067887905421b3c3478d3302310a86131879122d200d40108f750b0909ae5a58b9116ba497460d86930d9e31b2108cb910cde2e64377908118920ac40838210847f0c0415f800f07aa2314544831f018202b40888b9114961f348ab8f810ffe00a41a98c7112a608fc569836f156a06fc883812101fe005c2ab82a1185e1b3c2ee8fb50fba2e7c38e87630eb61764845826a85430afc00788c506020f5418f87cd015a455c7c08a8902222e4411f8ad306de2ad452587ff00520d4c6388557018a0be461785dd0bb2422c3ee826b96f62d744fa89b0818b06fc06292a0847f003c15f830107aa2314544831f015a04443e691570c9a3e043ff802906a611a44708c7112a60c441d882fb047e2ad406480c704d609a42ab8ddd0f2e1c7422887611a2a1f743498415173e24ac8418a6d22c609bc136c5cb1b2d09a617d9017091e06dc00b803904d109ae81386ef16f62e643378479125508fe15f800f015a3e0417d824106660c041ea88c515120c7c0888a4b08ba1f348ab87ff00520d4c4708953021209ac0df92a106fa105480b88d911b6458c062887702a602a436780cf1dfe306c5a541118f9a455c7c087ff06a60c441b88373100235a48d98ab905f609ac0df92a1202e031481386f50dde209c5ca8dff173903162ab8ddd0f2e377c01a8f64815b231418083d5063e00a4544846911c231c480387d90a2e05740628683015a04444238f7b111621ec136837312561c1c1dc83bf030202a411f813a84db11a463883d50fb2401c28b88c506020c7c01480c50d0605740888f7b015a003c15f88e1174e0a84584892b085209b2150c301057e02b42348c7107aa1f648038517118a0c7c01480c50d0605740888f7b0f4a1aac544835305562cdc1508ab506de2b4c8108a808557003c15f8ba7149611a463883d50fb2401c28b88c506020c7c01480c50d0605740888f7b1a3a02b454488e108360da453691631c062b4c13980a91732408437a883b09261532150c1090666003c15f8ba718e2) (ReplayFast.packedGroup 6 0xcc73d824106220da41ef904511ea22ac04d91490daa028a04dc09b15160f7c1b481cd208a23d4455807300ea015403b805300ae00cc73d928d03c23ae436d8a6e81370f7c1b481cd208a23d432388ab00e601d402a807700a6015c0198e7b012a026c0a4871d20ce29bc36d8eb903c21aa425484e709a229da071c8311c4100ce01980699b7a2a3a019c03300aa015c039807500ee014c0348a4700462a4c8338c6700462a4c3ff8831048a29ac0a48a5e80d336f454786e9184a36f454781fb00d20784550810514be038c09641fb820a297c1a983691f9220c4535412d94fe2a8454b8a230132025412482151a9e1d2c0828a5f00462a4c4858a6b07be411447988f118e2312c6ec902481c729fc54b8023152622a463880e314ce1f244858a7b14d61784812406980aa01dc02b807500a601cc0198a4700d2297c0968a8f03f62a4c11a8211150508d61b881ef0dbe07146518eb884233a740968a8f14de16f452b85b10b6e29cc0288a7e83f701a452f812d151e0dc402a807700ae01d4029807300662eb48a481ef0dbe3ae445487bd00aa01dc02b807500a601cc523867112a61a4425488c514ce0c042bc831d10aa29ca096c12d03d7008c549412d80d21bb40198a5f00aa01dc02b807500a601cc523812d029229ac7a08a7f14ee3ffc2d18a5682930f7c1b48149039b204440290b682933d34822412d80ee01d4039805700a61c7483386e90d4101a60348a8f025a008c3768f4118622a4c53f881114d504b60348a8f00460842034c06906a604b41964069825a01a40a48a93065e0ffc53588090f6e2a5a0a4c7a3101e20345358a7f065a0cbc8e7839507f611f43ef908b0b6901a611a803300d22a4c19783c707fe29ac647904480d3015403b805700ea014c0398a470f4e2644638832f078e34ac3eb9191150500ce3dc8a93048207340198069029209145478edd151e29bc04e85b10b7a29cc52b8395037e35fa0a4c1cd0f7200cc0348a6b02922a3c1bb81eb15061ccc74e81e103f608d63718a6e83f707ec3d341eb813229ac0a48a8f06ee025436f81cd0f7200cc03481eb1fb108461228a9282931ee45498033039a0914034ca9300d229ac4078811151e3d0453f40698ffe31945478801029100ce0198069152a2a0a107c7c3152d01a652f87b9152601a410a820f115211a43e38a66841f07bc04c8095049a1b845374069839a01a2019c1cd0482267411a820f0066076403782af0eba452c364410d8e6608440864235848226740e6810d039a1a74108c75d0f8a1c6c28c908512c107ee61f8eb883d7265c456825103bf085403441cd9b7a1bb454741498f7e2a5a096ca770b52166c53980dd14ad047600783710d810466043858681d303a42f585e910c103a63ec87d507c61ca443040ad815a3da450540c9874a037475a8fa10fc216240b98618815b11c45058079874a32e2028ccbf0e7e48c2007c00f00060afc8d740058c1a3032001c00f057e31c40018f8100a2090403c863b000901460288c7107aa0afc00780031f021f64462831117da37e4003826b052501e60288c7107aa0afc00780031f021f64803871d015a238446283010762090400285f102aa1a042f583bb20be0db459681cb1652289c5978b2b059e0b54901400598e20afc00780031f02401c1ea87d90a2e02b414e802b08d22384180884713e2222c4958079085a106c5138269000a002487c407998e20f543ec80ad11c229b48b181cb0b960012028cc71057e003c0018f81200e0f543ec8517015a0a74015846911c20c045258b37083629b48b181cb02aa21844238d1d12ea24ec028892b0b963a1c00282410bed014614e86890e0e1cb2001c0ad0056078400782bf08d22384638891d07aa1f3418083110762032400180790ffe455c0df80e915a60bec1cf89312542105488c8a6d22c6072c147811900a22e440fa86f5113222740628263193e067408e8861210604b405a813716f605245ae85f30afd05262fd8eaa825b06fc49882fb073e1bd413180c5193e05dc4428a4b10760aac09d411d9496053c0968131197e20ec5bd86a30926084c2fd916c80a3238415f81bf15a624c420a916318e20f543e68683023a01440aa81310fba2dec3e29200823b238420a9163057e0c0405a813712562dec3388ca480a302b447082bf037e2b4c498841514da0a3c0e59163001e292c2348c7107aa0c041d88051023a05dc0ce81491e761f720a4c729054104760df8ad312620b641cf82fb193e116c062834704ba049208cc0ad11c20afc0df8ad312621054536828f0396458c00781e1076203040a980a9023a2e4402882d921920d1c93b4051857e2b4c1cf80ad03c20bec525846918e2254c1ea830104c631245a586cf00a22e645bd8839026a046469982a10fb9047606081bf12620e7c17d86f50422031464f826281d30f5423482bf015a078401580c9000601e43e6800f22ae07bc4628301023a0d4c18d88e107122c246d08153085229b45a580a91722078c08480e9173e46043998a4b019e271443a8b7b055620ea074c0c103c607ac5258c7102921f742ee80e91dc1052652587250e0e0b2c693892a823b0afc00780c900061f3403c9157037e23141ea8301023a2c241ab831b0182090404e8126823b0afc00780ad0192000c3e6807922ae09040f78b9103c6)))) (q (q (ReplayFast.packedGroup 6 0x37944328b7d00322f54572401995562bfc4f5801916c521a62cf8b6290cb1e8c0894225859e228c112411fa2be44a207dc1b501f6047a430d27d0d410436373810c90bf0d8c5f3485d8bda0a3a426cc55252d0386138826f01c121261d088ee908f2aac3108aac908b014c0914843873a23323f2c09d0839184e5a0862116850cc606e86130fca0cc2420c21f104520fe166891686630e64198483d812202348d543a7874e1ec241dc27309251a8e7c98ae28b732ab45b28b0101e23492295c0dd0732423228cc4bf0d45142e522850b0a5616e41488518904f209c5a14839967e1b6c5b448278db62e0a411cfd31aba3c221a2c345017d2036035925f054e303229bd28122b1113622685368f670e0488147a582a2119a3ccc0df1f5a01c23c3c6d915851d8606d81748ebf2b7c8038b108d471cf43514743940e27dc3a689fa8e6f2ac42d48b688e5f057c194471b973e2bb41ad8b068e2302143ea46e3974a34ac5c846df81f22252360c7270e4a0a3a35dcb8716da449431087c116f51aa66fb8ad31fd62c22352c5a317011a7655485b9167d1a262cf8b888d030b8c167467b8b3e2d1a33cc269167d19ae571856515c9139660e8bd909c9197616c828e8c8f0b34147463f86ba13920c5c18b20862b8a28ec51d047d062e17f89f50cde24ac44a89b312a21fd4620896d0a4a062c60d4235846a2e3229fcf9909a214fc2d38fe10cee2aca19fc53f1585058e337821f13fa13448d8908712be254c62085a715462aac20f88050fb60cfa074c5a7153900ee01d8162803f007c0744255803e0952315c01f1ef500be01d801f005d189e01d801f10dd188e01d801f10d5186600f803b151917de01d8dc881c3007c01d80e0895b007c01d84ac8bdb007c01d8ee6808f00ec02345df8076007c66845d9803e00ec5f145bb803e00ec52e45b58076007c5af45b1803e00ec2dd433f803e0cfa1bcc03b003e0de21e5c01f079515f600f89428af300ec00f85de83ab00ec00f81d48083007c01d80408aef00ec00f8ed08ae700ec00f898682db00ec00f816c834f00ec00f81a68627007c01d83128033007c01d801882a300ec00f81508ab7007c9344555803e00ec90a40f5803e03d229dc03b1a6114a600f872e8a4b007c01d863e89eb00ec00f84f48a3f00ec00f90fe85df00ec17745198076007c2aa44c1803e00ec4bd4425803e00ec21244938076007c7144299803e00ec14c447d80763bfa23cc03b003e3c92238c01f00764272234c03b003e411a228c01f0076425a215c03b003e37ea208c03b1d050fee01d8f8487b700ec00f8a8483cb007c01d81e4872700ec00f8a7486fb007c74d437380763b1a10dc01f043502f600f803b01790d1e01d801f17750cbe00f803b1c6d0ca600f8d96863b00ec42242fd807620f2171c03b10810b6601d883a85ab00ec00f8bca859f00ec00f8868859b007c01d8864859700ec00f8848855f00ec00f885e80ff00ec00f807e8557007c42342a1803e2182031c01f00c50a4e00f885c8523007c41f428f803e3472136cb2f12822caa135c59f04d3168c552425d8de6094665f90a4849b1b6c6674249803e00ec4f38ae3158e2cac5b7882315f9090e00f803b15be2d344ef8ac3164e208c57c423f803e00ec5748b03205227cc5988acd04862e4a11acaeb159e2a1c5cd4211a3d639dc566420f977e416a101c79508de028208ac80f022907ee5808af71022008c58540f9949a2c82058c81f1bcd02be00f803b11c20c1c5e98a190852241c6e281870a7603e403f80b1015e22e44958da107820a4476c41eb96a618845aa41cd81ba450c1fd90d2827b035409e817480e7283450e403b945600ec52585a5146500ee5158a330076290c7a081fa807f0e5c071403d872601cc37a820707fa303201dca3300760734525403b8076309451d859f145500ee355803d007e1b3c0f58a3f0cde32b44af895314561664517803b146e18ac5e181fb8b3e28ea01dc1cd149628ac01f803d0d9e07ac51f8cad12ca23f401d85650b3e165451d862f003602b20f5c1cd0de6292a0e6c5a51455058e1848e0482932bec2cd8afc825b37f4573411380462dea051c6a50942302a04dcf0316e502666dd8b2e803f026453b801f0b4629fa00fcdbd151e30946de8a8f003e1be452d409994ae36f4547801f00f2296a04bc835091a1e5c0db8088812b1cec62a81888113155c00b40778c121f7a03ac5dd18fd01ce103832880d3156441a8de7088a4a2c00b86690a4a39ca02bc6f51965015641084411fda3d2a029c0dd2012080c86940338db21e9a00fc06903d6007c5358a6f14ee20c42d38e0714ad007e120845d0136297c00f835306ea0d7452b8a6314de027477180a2803f026c52f81cd00660904029904512e60f1c1e7841514ce007c531841f041d007e69e8089185a32040ec823d246648a416983c50f92058c00f40538136297c0e6807300ea015403b805300ae00cc73d8099012a23d447888ab1896025c36786d51506318c54b811319820784531821f0491044e039807500aa01dc0298057006639ec9468a47198233cc53140979156220c52f807300ea015403b805300ae00cc73d8099012a025c75c825103c2085410f8a63070a309c19680e70182044c52b80dd14de028e539859914ed026e0e6807300ea015403b805300ae) (q (ReplayFast.packedGroup 6 0x2c5c16482d481c747b407191b083f714b441f41dd8cde30d46b040e380f2038c7158b6f169a20bc34441d9a1161612071c6f703ba048c59c8ad516162e6c10f80e3175207645c98af1200a13845a641dd8dda2dbc3d8839d01c62ea458581d90f563ffc1a9882f0f6a2c8c56a8b391af61ffc57882ff171207743e48b7c83bb21047d288231736077c91041d98e8e052a0c7c2d303b904b60ec823c81c7006c0a540bb8e7a34fa04cce5703f612dc08d80990c3e04b41cb88311aee038c80a8e070b5639d4310877b043e02ec05687c10f86387c022830703ee23444af915f0e961ff420a885f108e2aa205dc099224202ec30b412d845e09b470f812d0236187c6fa881b0f8601141808ffd03f61f343bd818f1b760ccc31084e906c908be09680990236187c1368df510361f0c0228c3d12be23441808ffd03f612dc42485ab031e2814310822f09d219dc10f8be7082a1ff43a5859310721ada136c11b1b7618a20fdc7bf015a1fac34b41eb91660b5208dc11b03d6205c6fa411b8f820e3c37c8287045e1f2402280ad04da0264820811b025a30f446888f30b7207ec685411b871e1f24022826d17aa1f143e080ad096e021408d8a28871f1f240228287045e0c1c3e0826d015a106c3e680990b560d741c78245012644b43f0821f1b0e357c46988f50f8a1d3423f438f81322982143c2870f8a12da143c38f0b5609b43e080ad0f92011420d83cf0132187c2918011225a3f3433b874d1eaa26d44d98d5918e2003c695812d22420e142d782871f2e48cc36d824d20fe07e4645910d13ce2d94052862d0af1148e1c787c1015a1f2402280991fbe001c096438f83d61f0413680ad0f92011420d83cf0f8a1be482080390f8202b404c84b7071e44b47aa89b318e2003c6958522871f0e3c37c8d110efa27b2291c12d0a46448234bc7c51be907ae0f587aa8ca30b34360462981321f0434c4621970607ec5b445ab959607ec563431d863a389225bcb8516d607ee3148621015a1f0400c41eb83d637d430f86ed0f9200420f5c1eb0f9a1f0400c86210f86011437686f90de61efc59f809d16ce3d842d58b51083a180a0f5c1eb0f861f246fa41eb8c3e07ac6fa86ed002107ae13680450dda2e0c0f58b830cee12da0f5c7c1079e2d9404c87bf0df21bcc5c28b431596387c2688f0d1b822f3c2d38391108d02663e68697013209b40e088110f7e1f043e18b65170a288c8df867703f61be43798b43013a02142cc91c903d610748de41fb9022288c8df80450ffe1eb41a981fb15ce003c46886511c2233ac8a246519da60e9468041fb90221f340e087bf170a19dc3e08b730aca1ffc6a39133159634140fd461399d62ab204cc697013202b44018b650ffe2d0c23ace071931026604c865116c9063e23a90ce813321a430f90cf0d2e1f0400c86210f8601145c186130f7e1f0400c8621170a117404c8d17045d026626880190aca18841838099031e2b2a434c6970f860114220822f060e1f0400c862110d22e0c30987bf170a1f0400c88a713c121a634b87ff08eb110c22280170dda33e4071876f08ea328234bcbbd0d7506ce22281b28b1b2d0c90d8b8287ef2ef430583f70ffe1a5c3f4858d01b6019234bcbbd0f6e182c2c184bf18aa498a200cb2710122d3a1fbcbbd0f6e030430587a30d2e0f1c0b785832172436c202840107ee3a6436792070f4e263c62588690b4a2d045938b4f253a2c42434c8eb17ee2b8a34bcbbd0c161e8c2c190db1d321a5c0c444818bba12021b8c37103de314c1db458f980201c21b3c58f1959058e20d8fa482271f1c58a41058542230204dc3df064238f4060869109520d9a00cc09b1592044c5728105165a0da400c410582262b9404d8ac902c62aac1b7801982262b940118b7d10d204143f5809b159200645ba87bf1b1a2de440cc9cd189e02da0b1cffd0209044e5a08105102e2d8c2d38cdd155504160828045015a026c564801916ea1e8c4f5811316fa206459692a302c62b940f7830106d216c240cc45d0f46044c5be8105008a20645b980ad01362b2400c8b751e823b9476d8b7715ca2bfc1ea886f8cde07bc17f83570632262c8a888c50e56011a432d1770aae15647408016820b1f1c082416390ca20645b98ee510de0e741c28b63015a2bfc40c8b7301362b2400c8b751e8221a45bb8163168121be40c8c6916e521ae4178cdc820b20645b9886b15ca04147728b2c820b21ac5728b7910ca2df440c8b73015a20140828f4116ed21ae432801921d22de45be80ad01362b245ba8869016e255c4d4886b17fa2cb2435c01916ea21945be809b159220645b98869016e254460e80ad1e822ddc30b8a4115fe08541c590ac90d3026c564801916ea1b845a046079006181a40cc8691681041604d8ac900322dd43a68d571fae2bfa04dc09b00f22aaa04dcb630b463da45b94019990a00644188b2c8033321400c88170159006622e8c850ffe27ac4328b7d00322b2404d86f310de21ac0828ae510323f3457f48199e7216d440c87f290d72ddc43886f301360064564886516fa210c7e6886b15c921c6642882f1c0121be7e68a0881373214417809a8a071bcc0828e9d133a04343e58861020a3a744ce820b055a0a9c2818449223d140e3798d090a05026e04d8aaa90d711744f58aff1412087c2da401990e2) (ReplayFast.packedGroup 6 0x1f04711450ba19a1dbc00b418d831a499a01bc933134e00da27acc2b0821138e1bb86d9043e1e9c5ed8fca89930f8c52844b79372214c32943a3896e2e6427483a2896f0904188845d214e12dc4628991239a202490990de896f090485384b7171a0c4422e91b909c613243de8b9a89930da41db8991118a254c0f785dd13ee0f7c39583191c7a0c8418183050d2203040ae8577095216145ac43a388ba090c0118b831736178400c84c9118e269c1d18bd089932e340118b9b08ba090c8e98b5907be07bc1b485dd1d1e0c8225bc4b704820c4422e84e91732138c26491b889d311741218023237e2e6a271c45d0f7a437a264cb8d0bba23244ab8e97095215ec2c18b58896f2e340f7836904820c4422e84b71c9e269c27188c513221f5c8e684c889c707bc1b48e3d17f23fe4264cb9900462e6a25bc3df07922e6c3de8b1c8487090c1364445971a011c5ac87af1dda0e441ce8acf13022baa221c44300362e640df87368887110c22280170aae4a2c68144b385f239b206cc0d9181910ee27685e30b9d10ce1bf85590aae405c7b74393a12218420fdc2fb1521079e0df860b00ee20ac2c740af931e2f64625899114e2085c05741c1862e02b402087cd03821fc4188839314c201143a080190f8e05f40569025135a214c4d58929134e25543f8874b0fea108c16483df008e1d0c21982cd1176002402e805f029e06a47f9865508da154c0fd84e305c2079c37990e483cf4344042912703de1a4a004c22f10ee221c81289ab1252268447c89a7118e1fd421182c907be0e94004830302720c6c18c85d3019e079c2854433a0161d4c5cb43a5a04a268447c87f508460b241ef822f059e221c20885d1071e265418281388727010465c8cbb06a602640238041062e0f7c05687cd03820e4c18883a5136a26cc46388d318e240942ee85870b7203047e78eea874b010418b80ad0f9a07046708d208727024c5538afb2066403215fc0ad0f9a070418883b114c20afc65d89b314410c5e5938041165e03f62cf8b2a80830104121882f164e38bc2d38b2a8083006c05682431666010457b80fd15820d5c3a38b311cea21bc1f285f70fa2233c3f681dc84870c5c3a3801b015a03f441787af06a61f141218019100a106c15f8301136613dc13383d1158e279c0f785b0862f3da418b801b015a1d1c0428bfd134e35644aa8e75229a338c49f4317803602b43a3808517fa269c5c680fd159e39d472e40fd862220bc07e80130b550c560d1842311ed0a7e1ef8805134e26d481287d7021617ac360418b9d1e15ca020c7470081053620f85b48083010400d80ad008e2d640498b5316520f7c40289e316ae19bc0a680fd154e062c57d8525083e170c608418b905e004a0a6c04700362d5c0498b53008217a42f580ad16b22ca41ef880513c60c44562926119fe0da43ed827d167a0aac147887b021626d446383932031042e58b80670599010600d80ad008e2d640498b5316520f7c40289e3062240944d389a112aa35646258b1700ce05344178b3d0da6042c0098ac524c20da43a88f530081042e00d80ad204a26b442989a711a6201402389e315f6132427a87e7229e107c1aa80fd021624420a6c0470e8e2d5a023c7cd0ae24aec00d80ad008e20140a68593010a0e945938b31166a19c4259829f158210cc0c586e115ba25644ab885113520c5c04980191a5e360c609857f062a1f721d2cdbb029a164c04292bb008e1ffc2b88ee50876006448591271cea390c7038c37074910ee95d857101261bb489a8ffa874b15c46b3855f0ae2430417f8a1318262b0a0a6c593029a0e92219d2bb008e1ffc66e801b015a201482443a5a576006c0568047100a1ffc1d28e070b590e96296829f062e15c48988d670ae2024c00c855f0cde10cc5528ac306de07bc1d28c7d1ac510ce3378571012600642af84b30b662a6c0f78ef512a222541d2c30104850c5e7a092ba853f4aec00d80ad008e201414f83a50742412214fc0470ffe325a053c0a7067508d60378da6829b053495d4047a576011c0a6c82f19ba3fea05ec1b501fe0492023c5710b2602f46b38235096e00642f2855f008e4aec4178013017a164c14f89a7123e231c21981ef062e2a940a68edb20910c5e29186e10b661864717429f80321794388843b04871f1c0224235817a14b20c5c4b30dc2287205ec0471f7a4aea023d2bb008e20cc70380471b7602f42a484e9157502f625b80190b2615c495d80bd134e062c2af8571112e430417f852c817b164c02392bb1b7612dc00c855f003602b483e8f45053e08d47a0852d0ae218ec4c490c105fe225c44a888d0f4226d44a88bef0102061c2198e752262310405e8d60846b4aec2b8859303173d04898866f1acd011e95d882f1e564aec417818b0b261f342b8801b015a3d0477680931cea08d428e80190cde157c2f280470fb2090c4d384b3062d062e95d801b015a2b6412b8adf0b262ba42b8882f0b5e3d04776809315d639d40c545afa57616ae4178f2a8b271d1c95d452da0b22b7a291c02d005215fa270c7f10f8e41e225bc57121950e5e62588f90fea1fc416485cf0ba2060429a85de871f02a40a98138827704ec44382d486cb07ec32a42878f8e1c42023c66f07be0f9457b8ac105fe0d5c0f7892b008d09b601180e2847b15943179054845f))) (q (ReplayFast.packedGroup 6 0x2bac571874715ce1a8c6f28abb1fce3c545f340258f8e022c04280d510862f543a3817d08ba0024291841f023626d46ac803f011603543e380850e8e2994421802502d7271c5b440259ab200fc3a380090f8e299442187eb02d6167c880802482fb19e45a1416b9ab21b6c3d68a6481ab1f1c04280470e8e394a045c45d0012148c20f811b136631c44da8d59008e00fc3e3808b02d603543e48b5313c62d6c5ac8b5122ba1f543eb8fa51b5a3a242f583e1061613b206ac7c708ba0024291841f0236022c4da8d59007e45343a3845d0012148c20f811b136631c45e8816b011626d46ac80251ab2234c0048523083e00fc5758ae70c7e1a8c6f28aba804b00fc00487c710862f543f780250b4609a406a8d71156105ae3f5803f0f8e43443a3817d02c3435c0a0411b8fd600fc00487c70fe6096c8688747013103565c788431565022e4d98c71008e0024291841f0fd600fc3e387d50fae057c1f0808b0f9242cc5a989e316b62d448ae8e890bd213cc7d2803b0525022e4d98c710fae0f843ea815f078e17745e88867136a35640048523083e022c06a40fd90722b1a045c6cf01161eaa06ac7eb007e1f1c1d890f115d62bb457189cf0cee03947448adf0a1e13441478a311929022e75e808b1d6e04647e080df04b9022e5b38aaf105e1a9201fc009245a03f401f808b0e3a03543748cd5097a2184623883d0475035604587c7010a09b2045c7c9245a046c37480fd007e00244858c67139212f400c802301c61f0c04e8f41188e20f410a818f0476253c4308c0d0eea38ec26d808f0116041c06a8cbd02c205ac1e240d5813202b475080d50e85046e7a087c30236242c507411b823605063e480188237242c004803f02361bb407e83a682371f1c01f802301c6046c3ea89a1189617043768f4101fa00242918fff18c602b4895823f02822cbc56e862518760bfc38582488283107c7e989ef15ce16ec565411b8b82008c07186ed1e8200fc07e80090a4627e42f089ef15ce2b2c17f81ef06ae046c7ff8c63165e02b420f85b0823717047a0802301c627e401f85e115ce03f456581ef0012148c17f8c6112162cba01fcf41007e1ef407187c31e2503f67fb8dbb0de21eac7a087c90ffe03f4943802301c61f1c00c80850e86050410a89a11896046c37887a30d8e1d2c67887c30b8d05063e380e3003202143a1811b0f8603564d388d30012127429180ad0a8e035417f825681fb006491692870012148c37887c712fa205c28380ad0282085449e849d0cf21a8c17f882301f90506801854d0eea1afa097c2451e8244ea06acf09067a459459540098f921f0c004826c804b2e145c18b650cee36da004c00907163eac004812f06661f1c3bd4009804a1adc004812f06661f1c1c880850f9a02b47f2801901aa26d44d98d5918e236bc0be858c81ab046c3e680ad1fca1fc40be83d70b3e180a012c7c70d6e002400c86f31f9a03540be8b85170619dc0568aad16862cbc4f787cd1fca330465d874115ce2b2c1ef8025104e0c5414f88c71ab24264645862c81ab02b400c85e10de63f343e686b71fca002466080d5136631c43518d4b062d03563798cc1015a006431285e11f9a1f3435b8fe50012070427040098f9a04bc00486e923523f7c62382371c1e12f42818cbf01aa05041a28e448013448c3e38019015a1adc2dc8fdf0f9a3f943a189a111f2312c4d388c712aa04bc3768fcd218a1d042b883330762046c3be800915ce27bc5c08acb165e2ab45b28b8507be07bc60a856504ce1d4c3388755074a1a4c7ae822f085617a424b8450801323e462587410bc200245958565072d002635185e107be19741d287b1159a2d9c5c7856500111ec60f787ad9536168c563477d8f9a33c23a1cdaf0fae2b9c1ef8b2e8827267420983c48d6f3d0435b8edb048642f44178e2b0cc91ade4178edb193a2b747a0804083c7011c4178f41193a0104570412f8046038c097804716a220bc7158e7e825f038c0238e52801340941ef8369134235f462588f90ea600242e885cf074a08bc09784f303c60bf234cc04704d91a5e1808135112e3f72344c1a50846119a32ec02900560c82067c0cf063d19560228b208b8f02b45d344ed89e613b432e446186da3c2a1fdc2f70565029e05580a6851b106c1fd8461110e0a4414685c68c9f0e0c2039291251d12de20d8813096e193c27b4653860a0b8a31dc1ef0575109617e842489833714260462d8af21ad2314c0851f7d18661c188cc8bef034404383ae8bc7437406e90ed07060dec1568349119a3f6a2e1c3891f1516e63e380848b6b1f7c4264593906a374c426405785f6015a21cc2ff1b8900665a080190b262dea21bc437087116ce39482908b5f21940de8dd08b5b19bc66285d88b57105419242b785f64a8209dc3c9060223d447988c711c20c6c1dc91a10586060c0548153027505e61e4830106da26d44d989b9118e324447088531a3e0c6c3d383b92342119c14a8465048e055c15b8179117d164e2d28b628a8f269c4d088d318961fd48be45078a8e141a2c7c6d71ae115263378cad058e089201bc5e9006d148e8bd8523105e3f1a291caf90a46337456c8e0715ee1eac37682428a5b39e42c343a59a9632c41ef87511a720c843cf83030ba2173c6be81530a6a0e92291cfc5160114763eb87dd1f02) (q (ReplayFast.packedGroup 6 0x70406440d798be035a0c2c7c10031035e0d3803f02d600fc0d381850a46035c0c5826b0049061606b88171939035e01180e30022069c04c80d7001202b450781851e9206ac4da89b313723564429847f19821b3c37981f72299062e008844a830b004404c8a0f0315035e011801101ae1efc50740d78f7e02b40048045030a00fc3e2801903b6035c7a141db81c600fc00c85e1001201144d98c7118fe2ec41f6418b815a002430e89fd031506ae0568009034e00441a9839b070a187404c818ba28e062a0c2c7bf0309011e0238e54830b06ac0c241c19dda0cc47d041ab873a32e20c2c0ad00221f146fa80230022002402280e3030a13ac023904b1651069e01181a681c31c540708712834f038c0088d55141e091201fc011007e14bc5a1418f801e26ca01fc02300222ab4071804716aa063c01f8b83030a002402286ed18c61ed20c7c01100f22ab201fc011155a038c0238b550d560024022803f030a2b9c04c8817057d061600887e4807f004400480451c56337401f412f927a022e135869c808304d41de40118012011413680110ffe022c7a087471ed201045998b310f5e2b74337839d070a148c18391c680233da4136804700222ca40978ae11e82090a097c01104da011c5628b2910d62a9c1ba8009008a0f3c00d80ad0836278c097874703c6024c5ac8b570a4600647668fd7043e09f44698757134623d44da8729162e069a008c009008a09b400d80ad1e821d1c4178f690f561ebc3678353030a42f41ce861d03162344469895318e223d44da8455191a187c008801907a22694317863517ba19bc5638b2b13ce2cfc5548d33079e069a0c5c009008a148c1838f77120e3aa48114185905e1ebc1368f4100823da4004804515762bac56e81851f7e269c4698d871ead0616004804504da3d040208add15d620bc56f87471e9e3da455d87af06a61eac38e81ab15c619ac68285a713a10096012801b0f820064004804516ca2b1c0118dbb1c2e01e40718b2b15c6384c2b78aa8804b1efc136801b004a2d9201fced315ce003c468402584820ccc5b58b3f107200940e08ae2804b19dc10f8241001201141838333001e0d5c45488d112be3fc45f38d852046421c11181851ffa133c1668aa91176012c6b54009804a20c40c780091c0e1a72004c0251062076c0048e07067d00260c7803f0cf6063c01288310316008c07181db0012148c17f803f0f8e381c0ee8ab3154a19dc36d853f0f82220405641dd8b46063e012883103b6063c004852303160bfc01f87c716ca2e0c5c28acb0cee381c5a18f17155900960c58025007e0c5c13641db84da062c012803f1b760c5a0c7c18b007e09b4020883318f21f2401f826d0316010463786cf00121f1c2918019031e2da4567856503b6449c0428a131719063e00c803f04da062c020818f18de1b3c00d87c70012148c0f28565158e44040ee86f316cd079601f826d0316010463786cf003602b4004852305fe1f1c0ed9127111a2fbc9068617127d076e01f826d031601043798c6e831f063c13680471e5d063e0c5826d007e3ba4020418b804a00240c5826d008e063c56e8b29108a0094735818f831e062c00d80ad007e1f1c00485231dca2b8c5768aeb18de36ec3678abb043e42fc3178140831f062c0c78ee91dca19920c7c7ff004a2cac56e8cdd13b1062e0c5883111ae381c332418b804a05f65978b2b0b3e2c9a091c1db050500960be802508ba022c50780090046038c023881122762d945738e170246184a0bec02508ba022c50787c100321ffc01f80090f8e148c17f802309d2038c4088b65170a2d0c4538acb0b4e3bb48a2408b803609b440280ac804b1a6401187c7004a1a0c0718085011600fc5ad817d0f92300c0c580ad216625b46bc8f6909d5062e07187c913ea0024291801b1c2e13ac2808ae082fb022c012845d007e1f1c004817d015a1a64262417d8116006c72b408b804a1a0c3e380090116008c071808502fa062c5b2818f158e1b547fc8ae3167e07060918602831f062c59f818b00f22aa40be92b0831705f43e3802501160024291818b00f2063c36984d11fea02b420f81f91a522e120c7c18b00f205f41358b42831705f4012808b08ba062c01180e30f8e1a0c042800912d62d0c7bc812304d5062e01180e302fa1f1c0128683010a022c01f8c030012148c36984d103161f0400c8565031e07044af859f22b632b20e0c6d30d060214601895318e2435c4c18a2d1a661c44565830b095617ac0f2418f970a483486b895e8317022c26880250da605f43e3803f18061a0c22e80090a4602b479e841f19ca07e44da8d59241905f601180e301160094341845d007e1f1c0048523003601044178f69015a25ac6e3841f0f5213440fc8aed19ba093a08dc1eb04e9022e01f8b69004a1a0c22e87c70012008c071808b003601044178f69015a2bac66e85631bc5022e3e3803f172e009401180e30e3e2da400485230c422e0c04580ad083e3f5467485a300320f7c55887e115d5022e01180e3007e2da401286830f8e1f0400c8817138e178422240258f4600942e3801b011603565b38b810b3e2d12045c7a3004a404c2e3402584da0024291841f08ba046c4da89b3118e234c6ac8c7101160354012817d05fe352c1aa8c390bba062a0bec7c7010a0024291841f007e) (ReplayFast.packedGroup 6 0x1f3c2ea4483897e02540f28f47038642c432a800f136620d411f81850bb6171c2c38f871d3a06ac71c861f09063aac2ab8e270a0a111233dc4bf216203e441a81e303f21c7433d85c70b9206ac35f928b03ba1db445386ba8d7f078c35f81c10b4e07722e4c6e70b911afe41a8f3322c2155c156835705da1ff233dc4bf012a07947a381c32162195400789b301f20f1c0fc82450cf618bc0ee46bb8a96093a33dc4290e4a1c9c3238a190f9e19ea1ffc1f901d21c741c2839d0f6e06243de85c70b86195407c84290d6e079c1ff81c103860d6429881dc8d6f170c0c487bd0c1620a42c380c10d6e03740c8c191080d1ade32a83c703860eb433286128ca304d4328418b85f6062c624411b8582046a356c4bd0d3d1aa63e186548d4b018c39846a391f243aa34ec36f03811a6617184708d1315740ee467b8ea61c0c2e992890cf30efc1dc8131065d191e3fc9055136615ac47083bb10760ee20d2c1a9034a191a335c7bd0ca919962b281dc867f070c19f826b1ec6093a2e9c7530eaa1c042e981350262191a020c703008211e21dac91b076a13cc2e743b5923624ac1da830d0925192e02286418c32373a31fca490c7b1b9c8d3869e8c63136452443fb8cee0ae488542d78cee1d3c62142898dea0bdc9088791051208141fd428985ae0a22231c38705f63dc4231848e8c5b41d40e146218abe3b247a2435d977e07e41ae824e8c3707740fc8655073a15949424121873e12440b781208c270c047c8420f846e3cb20eac79d03a9000618180008347203c10740ef834603ba2e0c5c10c9518162e087ca8c07170430d45098b82142200cd2230031050e0a18018827f04fc00c4145828a006227ec4fd0031180632080188bff18f400c45fd8c0200622fdc5ff003117de2fe80188bb717ec00c45c38f7600622bec7c500310006000857c866f307419b443986b610e2010c02110c112b67bf84ac82e305c426e40ef8c6203ba062c8350189064603681908b730e246ad458d9012264a2bbd20b03c915be75281dc8ac743640f145478dea496a29fc80b0d1110ee2af843a8a5f202c677452390123b5228ec82d20d5143e01685768a0f405c2e14503903e1812080c82102010bae03782ea8a031b3c90b44eb8eca400a200c40103c505260a481f889d31efc1cb44e1a1be06aa26dc86d0355131681f8654894b479c0d3449d9b7e076a23fd1b30b8d11d624281aa88b33e3c0f244559532171a228d1970485112e6b4824e888f1da47b144458bb6006220ecaf103ca0db459c40039432000c4d94009801214721f6c00910b503b600480ec87af002450043d1801217da1d7c0090e350eb60048bb48757002435443a980121aea1d3c0090dc50e8600486de81f3002407c4255801209521cec00910f90e6e00490e0872f00248d74391801249b21c5c00924b90e16004920086eb00244a4435f8012397a0ebc00903ad0d5e0048fd086ab002478d420d801208321a2c009100d0cfe0048bb2866300248ab43178012364a18ac0091a450afe004921c853f0024762428380120eb213fc009227109d6004902084db00247c1426b80123982005c009001509a600486ac84bb002468a425780120eba127c00915a509260048b86848b00244ff424380122cda11fc009173d08ee00483a8845f00241d541f980122c220f5c009106d07960048ba483c700245a541dd80122db20edc00916b9070e0048aee8383002455a41ab80122e620d3c0091721063e00486fa831709941cf803882d733bc16482cc81d300245dc40e3810e04648ef8588813f00245d28b231726027c56a40d7894a1b12064c565207502b67df8daf16310266407905a812704c4147408b91620b6477b8f5280f300245db8b08808f00248618b0906be2cda022c00921b500fe00491d4806300245d28b9f172208345f54025a24e48f44c888670e2a2b445c78bf915d9008e0048ba5173e212c5c8401b84fe111c91a40138eda005a008c7651ec5002600888d70012242c0084009807e0044004804500261f0401180ad01c620c46dd8e0700361d1c012401b802220c43d580110026008c3e080931062381c6dd80e3015a00fc0048045003617ec012ca6110061f8a00dc013012600444188e070046161c2c180311eea1f147538fe88027006c3268e5700221e8c00985c71ffa006c0b5801b0c9a1e8c00985c700223ff40238523007e167c0124047802231dc68981c28027006c00c803f0012011400985230046038c0d68e468027008c00887eb00361934004804501c6200c418801314c1006e01f8011003620c4008401b808e006c5718ee901d1006e00d80ad00120114136800f11a20c040088e071db61ebc2918353074210a47bb912e808f00fc008847516c900fe59f80110012011401f8b43003609b476d88331dd23b9405685230f5e2a946148adf08520d4c0078fa6807f004437b826a802301e43768c63001201140238011141e298403c90c500f24a1c0088a0f015a008c01f80e280f3008c0718011011602b450780c900f232ec01fc047007e0044004804501321a8c0c78454819300440458a0f008e0024857408b8046038c01f87c10032178440b80470012303c8098c630f5e1be41a9808b0f7e02143ee89a711a611642b29022811700fc715808a808f00fc01180e3008e035c008841d013a))))) (q (q (q (ReplayFast.packedGroup 6 0x21643738cd7038503360a08654816720142ae82450c5e412c32a83750202070c06683c707c61b04442830d1366246c94f85d10b9e1c1449580b3027205dc2ce801703820b4c1c1811706550c361648622819b18bc40282dd019a1f62080c62f07be409416e80cd8d462682049c68303b607742ae85dd0336090c03680e9047e09143e687b70bf6184430787bd0b8e0a2c32a862f0836024c0e183c906020404241843b0e0e24dc47383b88127193c1a640418472076c0ee855d0bba066c12180e9047e09141c281a7073a1edc2fd87210e46171c31784830f7a195420d83b506020c3c18689b30ff21c0c3aa87530ba624cc49b891f11ce03341de8041012503362ae83cd07960a4c28782d510f215fc07780cc8907225c49985cf0e02415420d866a8727197c3c842398bba066c03680e90e3a176c305908b070a078c0f28243047e077411c80450c32070c10682dd0b8e20743e1844d0caa102c85d800f05121d944af824f03561b6c6b842dd8c5e20146be42398e9618fc1f685c7089a42ea0cdc0e904ca076c0cd908b05f201b411c826503b603a40cd860b070a078c036860d0c1214dc0e1823f03ca1c9484582f90516176c41a82450e3a10542208435202e171c32a83931bba0b7400783d5060206ac36786f512be03ec33b8647049e1ad4645910d112e18d42b68578833703a40cd88351d56025221ec5f70bfa01c201cc0391bae01c21c9c0e90aae20d438e876707261e3c373838487ff073402243638042469c1568bc70415020604081c0833703a4036871d06c60e141ce87b707fe07043de86550b86069c41a81dd0aca10f480b84630b82093c0db819b190e0d2c0e18353060221640f788c30632358c1e3818903b510f60e087bd0caa20d42ab85430a9e0bec1c9824f25321fa40e183c710b207bc1b7923e87ff06fc1c4851d0b690fce2cc81da86c70d8c37a809d07e603a4036843d05e608e611c804487e7078c074883500da1c740ee859903b60fcc00b85570a9e1d6c84583f5985e01121f9c045071202f21b1c06d0e3a03a441a83f3202e0d8c00b82f3047202521f9c5570a9e1e3a1b1c08f011a16e40224057906a015a04ac09503810cb641a82f78c024192170c5570bfe19a216ec0e9106a021411f82450e3a1d2c1f686e71ea21e443c7817705f2156423c8071029e1b0216dc6f5106a0bec0db8cb31cd909ee054857e84cb07740e4c59903c505be1ac81c08203157c35285e702620404471893307821c242ea41018abe3ab444b867f0e0e1c14249929a81f7238c4da83bb077204d4098870304e20a3c3fc8633059901b60f1806d014b076c2cc81dc80db03a438e83ff01f601b43738e9d0d5a335c100808721a501b607d806d07fe03a438e80a501f20404104820121163adc08c4101a0360a0c1f983f514a9029611f81ab0cee03ec38e80e903f20ffc036807d03ca1c94393824303c609140b78655079e105c0e486f50a56081c35685191ae6070401c80470202029413d821504ca0bdc038814f03ba1b0429d8fa884f7105c33b8d8511a223544708bef07760ee438182710d7a133c2658698839307e420b81ab049e0d741af86db043e23445f988e1228105be0d5824303c607e480d824f06ba1b6c10f87c3035607e411f85c706aa0fb45f94101882e071c1108273010e0ee419688e306a6234c6c240fb847e1c7407481f907fe01b403e81e50e4a1c9c1218683048a070c10683ad05fe03ec2e38185103a1f0c32a840b082e003c4688101203a078474e81ab06be361412782210dea0a240fa851900e222740a782a08203195412288c311be0eec1dc81310e0e09cc2ad8411074103ee0fc82ff0e4e1a0c122871d083e053440285730b620a640f081c911a63a740d588f717ce055c0fa889b0ab501f612187b70c1606243de85c70b063a5425f88a102de101c2a38bad181a070c12781ab0d9e398a036c3ff01d201f4036806f217101f638e83ff00fa03a407d86a7055a3e1c0ec40fb928e08fc0d58677106a078c0fc8095038207340fd86a70d3e070c12781e10d9e07742688855183d02560ee80818b4e078a03ec3ff097e03a441a871d012a01f42e380d3227e040404080170d361db43c840d3906a0be4179908b00e24a2c0de8666810320d489f810106ae005c176848d0ffa196c8fb407d897e01f40d5883503c607e411f87eb07da034c07d824f0db6087c30b896717de02044db86a105b60b8403882b304f616048e781c307560bfc5f38415091a12240df822e84f720d416e81b7037e07041b18a710caa09ec43280170ef20efe2a1866285c306f430682dd891a199c20a8d1a85b720d417c878d211632bc52a40fb906a07ec37a82fb0a9600e488b82db04c9034e3f584bf106a1a6c06982fb0a96151c88b82dd1b69034e34d81e10fd606ac25f84bd106a07e411f824f0db6087c30b8967115e034c3c8911705ba123424481bd037e429411740d385c20be4125807106a6034c1d5407d897e12f441a86e71d3a3d440db807d0c1a422c2c08547214a0be4908809d092203ec117407d9ea206dc04688350cce19b403e877f05f615044a786c8812b08fc07483ff097e02540f287250e4e07e4122871d078e42c47a3865501f2070c00789b3090619ec3cd86770cfa19fc37f87070e0a06ac24985c9077e171c4728bd3122a) (q (ReplayFast.packedGroup 6 0x66c020804f014206ac12180bf0ffe20742e383ed0202093c088865503ba19dc0f180fb049904460ee81ab0cee28444da8d59022104062e3871d03ca090c08086550dea07740f282431ae6406c10681170d5a048a08bc1dd0282045c08181da82031bd450889b3001e39a40e140bf8032077411f871d01d201b40cd8041009e02840f281ab0cee090c05f81010caa0f3c09485c7030a159409682890dea406c35081c303c20c0442c88c3063e03048698092825b03a4036871d0336010400c804f0142079411f80bf0202195409485c703ba06142b28243079e06ac33b824f025a070c180826b10b21e8446188e70632078435086cf03c620943a5870321761054536412d84ca076c1bd80448253077411f81ab0cee090c1f68805142226d44d98d59001e070c70c824f022309340f1410183ba028411f81ab0cee1f0c2e3826d07da078c0a08f73136a35642cc8ccf0222076a05fc1dd014206ac05f86550f86171c13683ed020213440f141018caa0f1c0ee81e5048608fc08081110247076c0a081178bca0b72088c6cf0d5a078c36d824f1ae6040e77780448203195433b86b501f72fbc4db8f73028102fe05083b1081609940ed80b39f420112050c23f035619dc3db85c707da170c01f87b70b8e090c3de8655083606ac0f181dd0c5e1fe44da8d59199e01143678e98809f1c74074806d0336010400c8385014202cc0e185570f6e171c1f688290fd20f1c11f81a70e461c840d58677048609143de85c30caa106c180804f0c8d02ce41487e90f6e1ef420384570166063c11a40b38aae0e041a483bf0aae096408840a18e3a01041c280e910521fa403687b70032066c05980170ee602fc20384050ab21e543c780a104be09644908199069102fe0d3801903560e143db81e30da6171c1f6823f0cee070c3de86550177170c6cc81dc8167006403680e9070a1edc2e383ed0e3a010441487e9034e06ac0cd823f01660e2c05d80bf045a20a420383810ab211bc1a440bf83c602e43de81c303b619dc32a830122e6077205dc829034e06ac121824f031e08d41fc84070caa27940e140b98da6078a059c0e9070a1edc2e3819b04861ef432a841b0e3a170c02088290fd20f1c0ee856501f6078c7d080438b4e070200cc19b01720e1409686e70e3a03a403681650032023c31e401981720e14096810103fe08143738cd700d61c74074806d0336059404781e5008229243b285c7128e141400c81db008602ec30040438e3a03a4036819b008202e41c286e7025a0594080806b19ae08140ff8a490eca090c0f2808f128e141400c85c7049e070c13581e1047e02cc32a86050836308c22288c30252237c8d04019811e1ab40218117003202fc22283d10c0a0dd41a540198032040c30241178c02065c25184130c090406096871d01d201b40cd80b9070a1b9c0b2808d0246040402081670eca251c09f897d00e2045c0d88d43032104fe38e80e900da066c05c83850dce04b40b2808f04860794080808d0246059c3b289470a0a171c020823f022e350c05986050c02111409f9295003102ce0ed808f0282179405981dc822f023c28286c30326112408b83c4832718143008445027e40dc0ca835083231ab409e41678dce0594047863e82cb1da47b19057002e155c9498792825b02e48c88384822f064c1a840bb81760772080c0b9070a1c7474e871d01d201b40cd80b9070a010408040bb8bca02ea080c947055a1b9c080808f0a0a045c25d84a10c7e01c45e386cb0eca05943c08f950c0a18042224117855a251c08080ff0dce023c93f82130086103c6f0837506460d2a080c6e70ed23d8c5249057234e136486a40ff8dce25f43568e9d055a3e1c038927f0a9a20f472d82310142005c3b485570f2502e6020819b01d21c7441487e904ca076c07f819101d21c742e1806d0336010441487e901721ef40ee85650f6e171c121865508360f1c07d86e7175a0d8c4a340fb83860c0411f8245034e0e74390872301f503fe074871d04ca076c2e1819b008220a43f487bd03ba15943db85c70486195420d823f078e091474a80dd01b622840e18409175a0c0414581a7073a1c8407dc89701f502e604885570ece1e543c782a90dde0282020c0e90082182c01f404181d201042ab819b00da1c741c280b901221d9c37386eb0f26203405040b98172066c13681e5070a171c2ee824300da03a41f6803f0bb607747b989b318e240940228619038502e607480410aae02440cd871d030a20743db928b0ed60e147a587950f1e1b9c37a820300de045c153894d09ba14242a84041833603a438e80410cb2195c01f85db0c16422c1c281e3020203fc05c928a81ff077430f85c104da03fa080c6e71c2a3a7207fc5c7047e06ac1f692a51b561e3c4da86cf249d02ee11f81db0336090c03680b303c9024e0e481da8083066c03680e90e3a08e402080930202171c0c287c3089a42ec3b2876d002e045c14281670a42146c05d86a70dea137c09684a706a20d2402180ff196e095a0b3c2390082024c07481010b8e01b40c28117089a42ec3b6801700e2059c0cf834c85a73ebc177411780de01ac30141018472010404981e503ba076c2ee819b048601b4074823f100a02cc21e810118fe0332080c06d0336090c11f81e501661fac2ae89a1028219541cd86ff07da) (ReplayFast.packedGroup 6 0x7e407f80a0817703ac3de8401028a05a489381990386069c2e3865503561b4c1f680ba82d3051407583450f7a10043ff81990486070c0d380190b8e19541ce890d0602106c12781690d6e170c7b181dd0e9608f20b4c6ef17ae182c74a858302d23dd433684a10eee1b120ccc0eb080205fe92a80eb02fe10020cbc3030ca504d609a90c6832b24340f141938602104424988b507a60a4a0c8c2b90639058e21587530e2503ae07487b70f7a1ee40758145008a058c39d81891b2a05cc07f8e950a8e02846fc83f682c705143dc87bd0b86058c0228e9501b62f5c0c483c701821ef40a29075030606444758b67167e1b745fb4191808a170c2b281450f7a1ee483a8e9501b62f5c0c483c7018216945a48b45162219c430941638486171c0e181dd0caa0e74180816283070db48cb40eb8f6e011408481450082182c3dc88290f7a170c614861d01d6091412181f903c6171c0e1823f0caa07741e4864d04ce18bc4da89b3136e26e48cc88d311c2214c0798f0923420ee423382b902620544139826f034213b43a984cd1d1614f2075c7bd0c3a01148c281450f7a30a43dc80410c16060c39d8eb70312160c1e38d951d2a14b406086cf23ca1b9c5fb8f2915762bac57680eb15b1060e0a287bd1852170c3dc860b0306161c3de8145185220a402080c101b62f5c0c483c718662fdc18d86cf11861e44625874b1b3d060e7678fa515c505fe404918282df332c34a41678f3e17520a7c2490b3e078a0a2c0e91296011209fc36123e504b61ae8bc1048504a61f686cd0355048e0df8076822328d45e88ba8819f1b3c3778a13049d02d6155893a80db238473885e90ada172c14982e304e60f02020c04101d101a62be823e808301a405a81dd03c601042ed85990939010605a83ad06a60eac06782b7037e01a40c28325008207940e1811121621954007895f00da078c41a847f03ba048c84a854b03561294366857d07d9048e05a83ad06a60eac06782b7037e01a40c28325008207940e181112162195400789b3082a20d423f874b04661fe2088c8350bee4464170843680d30eac1d682fb016a033c1a9811103ca03a40df82b7064a31540348040822f1f1c11f4111816a044432a83ad0756033c1a981dd03c603a42cc81bf056e076c03b90b0822302d40ee83ad0756033c03680790386044423f862f0aca003c492895f136610a40d68a190ff209243ff874b212a41c42a581e303561b3c25284d10cde1ae419a859482230bec074913f06ae0c92083c56d026e465207dd27510c903b60079068817f372c2f8894480db03a41d683ab019e0d4c03682fb254200d441a80bf064a06fc3ef87850cda01c40ce85570f06048464f8263020e426a048c1bf00ee024403840c981920772067c07920e605bc0e1406d80da02d603c835b0c5901b6036868300f20eac1d6835303860bfc1ac81c101da11fc17d873b197e1cf439981e5037203ec1d780b50ffe09fc0fd8035019e1c7439d81e501da11fc1a983ad07561a0c03681c300f20bfc1ac8cbf0e7a1ccc17d81c1037203ec1d780b504fe1ffc0fd83c702221f7449884370caa003c4d988d1029e1bd412282410ff238e43a583ed0ea61d5408b8051093a048c53688e3112e3ab433f86c71262085464f834102ee095407981dc82471d5413782730e1a424c2f285f3051e221444f817f044e0d0208bc0ed08fe1cec1a983ad07561a0c03681c300f20bfc1ac8cbf0e7a1ccc0f282fb038206e407d83af016a045c13f41118e7607940e1806d075a0eac03c8359038232fc0dc83530d060bfc076847f0e7a1ccc17d80fb075e02d43ff8931086e195400789b304fe269c4d088df14da04443fc870d112e045e0288689093904460e183ad00f20d640e083ab0ffe07ec01a80cf8c3e1e1205ac14f0382091438e8241022210dc32a800f07aa401c2398eb1136633a44d3818304de09cc13887f3191a231c16682d50e1a21d444c889703ea0dcc05a80ce822306e417d871d090e0c941e38101875233a2076c73b075a01b41ab83ab06a60bec39e881f249902fe17a82b115210246035923080db1c7403c83ab075a0d4c17d86f50e7632fc39e873300da024405f81c304920d6406281c0817f0eac1d682fb00f20d4c839835b018a2b9a048c47f075e0eac1d682fb00f2193413f80bf20e60d6c57883ad037211fc048808f00f20d4c57180ed136631c43ea87d7211e17741e3849d0ec2121c22d90d7028903b66538cf5082a2b6c8588486817f193413f83530386079417f8359038206e405f80ed01f71054214848721621952076c64d075207743fa8ce913660f1c1ea8c710b2e19543ea81db028a17743b040bf8c4a30ec38581dc80db18b440f876b06b61e5c2ab80ec8027207c17d8f9b1bba004a020c83518aa100c1f88bd71b2215648ee846f24ca164a00cc71d01d201b40cd80410032013c05081e5047e06ac33b824503ba02fc30f826503b6078c26880fb0b8e061440e87c30c864a2c2b28655089a0ad43b68101049e1b6c08887010e9e045c35c821506a2039c2ca89251236173c2eb85eb0ca1045e4af800f0166070a088c1e303ba09344af800f008a178c0e141018dea0bc43c840fb83ba06ac0f1861f0142079411f867704860fb44028dab136a35641268d71049e1b3c6b986ad020502fe00c823f01d2))) (q (ReplayFast.packedGroup 6 0x1934030800d0c5a0724014c5710f4e26444a988c5001e00a418987bf0f862c7a030c00d0c5a01f43df9221030a1f0c591802f0aca21644c78156805f01f45b7400d80fa00bc5ca8ba9001a41d45a786dd0f4e26440078141164900be92c802f001a01845de81410c9a41d4607857d010a1f5c4d389a1135a324462588530f4e1b745888b2723fa2d248088473142243d46468755021e0542030d075001a00bc04f8241028201f459c8a03164647fc18083c902f2284427b8c8d0276243c25c8467057a17b445d82e700ba018414a8ef90519027e03e802f001a41d404f8b93159a2cc408e8bd1134e26b44638c9110a61e9c0a08b311636480c48782471a3d047603e82711725027e006802f177a193483a81c90ae2027c13882110f4e35444c8895318e23dfc5fe8def0fae2b04790872e813f01f459c90750282027a03cc07d236100be017800d177a09cc0e4815b0bb620d4022815f064a3aac4d08415191100be0069075005e01f45668b93042204740a08b1a805f2ef40069075039219342b882110f4e26444a98c71118a00a41398def04e21f543eb872f1e4226ba006d259072e059c01787a70dba09cc0069075167e277c59380450aca18bc1ef816f19d2105420f8079071a368a0b7c0850d0a3944292807882cf00bc139800d177a1e9c36e815b02be26846258b3f008a16ac133415f906a1f5c1e381fb008900be139800d20ea2644648815f177a01f463881670dba277c593802f07be39442b141678c9a23146388953039215c4014831302ce394459a808517f9059e01785a503e900be593802f15f1057e139800d177a264463882fb106a056c0aec7d7078e2a44022415b8dde1c74042875d20e1055e3d386dd169902a64c785650c5e2754234400da4b241d400684550151052e04d8b3a815301f45d48ad7076e26444a980b71746047466d405f8b422e2a006d0750392003402f8211015102d658b862308f2108460440a98d5615c44d780019aa217ac3d3899112a63dfc2f48c711bde0a4c48182a111822294147829117a2263c5ec8c4b132e22b448d88c503de2fe400082bb0f3611f46d48cc305aa02a43198f230e69017e03e800d20ea07242b88a0308b22b548fc85770f4e05bc3cd879d0ce219d4339899109520dc44a988c5123639240ad814b00be2ce42308293120635146d2405f80fa030422c87a7131e312c4c888e115aa117405a805e829701f4289850d02bd02d60e4828b03b202ae03e814a80bf01f40ad8a0305420a3c45c88e905b20fa40548c5d07821fcc1618276801b41d40e48571001a017c10887290e561aac3d38991131e266c648895318e2231448d800f1896214c3fd802905420a4414788c11122221405583df0532352c58b84210bc20b5431987350a6a02d47f981af182a04e42eb8565158d02d60f78d4d06320e3c3cf85d681571cac39487a7132231c43fd829312060a8446088a5131e2f646258997115a23144a98ac1000210e4114405f80fa003483a81c90ae2280c22c8ad523f22ce43d3809f1322263c4cc83b112a6231448d8c4b12522c5c02f80b503fe02ac0d4815d0c4a09ba02fc05f0a2a145c28886911f3e1e6c33a86731e3a175444480a905c502d603e87230f8e2e82055c07d0f4e263c6258b171336214c4c8891b118a254c50180b503fe0f7452c8d4d06321a44055815302ae1e7c181816708ce174424b84210c661a020ffc07d162e280c294828f08f23b2c31140b580fa280c0ae80b4801b41d435581c90ae2117410887a7001a26444cb898f12a623144568c4b17b200a413981ff135e08a639587a7132231c43fd872905422304174829312062294148871f131e2f646258997115a23144a981ef0002092c30a8da9042e1f4c16a84110c6611a2006c33308ba41d435581c90ae21e9c4c88997131e254c63888c5115a312c01482730ff61cac39482a1052622944608903135e00060f782bb05d2092c114800d000219d46ba804d0d2109ce03e917082bf24b42e7415d82ba057c19040b5816a17e201dc7150e26073c279803b1e1106862ab81bd034109c62be8084830f10a40c384c084df0b242db8364804f16a401342659b5e0502131c2f3002d06ce1ce82591129004e0d9801284bf1f1c00c425986021aa211ec5f30969032e1f385f50196265211cc3e503e2130a11ac759058908ce6418919100231c46f78719001e246c31787fb04ce0a3c2ec842b05b2126c829423180fa47b2113c07d03f2171c0f28245044d08b63e3865483ab0f544e68429118e0752113c3550b76090a109c07d046206c42238f6304da3c143a589e88407216446189cc83ff10e431d8abc83eb2cac0178afc83cf06c412741a187de06820d8c83505f60e1c0d6844680fb072403e81b101d107266e7803e83731b840f141b183ce01120d6c1b7087e123a0d0c4370919067e25e8142833b2c6c5898be1162105a62b482fc805b157c6ea402b8c5e2cfa014c02d005200ac7cf89ce80fb05a403e803e80670ddc019419b95c643c47b941998bfe1dca0c4c80918962f640bf8d9f191a2c5c291910906720b3c11086b30d621abc27a833682ff20246258bd9162e13020b4c07d1b9d0516279825481ff06bc7f140eb88d60a5c23340bb86c23612050c64d0c4d01f63dc87b701d60d1420080bb0e7606240bf823f00fa) (q (ReplayFast.packedGroup 6 0x2fc4d6855310a6336200dcdef0c0e372c1484015803600041d481c50492054c0b481a90caa097c00a81611365005600081c902a609242e381c5075207740e1801b02d206a432a87c7073a08fc0d382450ae21fd416487f10ea6091c4d389a1118e23e40c081f905fe367444b8233059e159c2b4887505c607a400a831907ce168c1f541818caa077422e81530666177c0c081410bc2331a123c1c50752054c12481a9048e19520b4c1a7017206aa00dc00103ba0ea40e285c70492070c0d38153048a072400d81a90caa1f1c11f839d0496269c4d0895518963ed405b82c90fe207a412787531f8607e417f8d9d112a0b542b381688497054c123c25f04c906a60e285c70386054c00181a9004f3f0c0fc401b82a615c40d5801b04be1f1c1f68c3b0281006e0e181530caa006c38f874d004d08ce23c82cd085e1fca076c00f11a203b43578a7080fb01f4302422980fa1072018c07d0061008e03e8022843b01f41d341ff80fa0e6a0fac07d206907ae03e84e083cb01f490241d980fa13120e7c07d233d071603e8330835f01f418a41a980fa0afa0cdc07d23fd05ee03e826c82f301f4501415980fa07aa0abc07d1615054e03e81e4829701f459c413b80fa2bc2099c07d156d044603e8b9a820b01f45d440eb80fa2d32063c07d0815030e03e8748813701f45c9407f80fa2c8a02ecdab217e26cc0e791fa804f19bc180800f07aa03b44c5895f1366130c6628a41046a3c440f48224803701f433781c303ca091432a8301001e0f544af89b3198a08d478882cf00fe0b5443c88b90036009c3eb83910986269c4d08ef7112e237c82f815307d5009e1ea83010e5600946e585f1134226543a888df02a604ca00dc07d03ca070c32a83d5048a006c01287d70722130c4d380c303e2255425640258e5616ca00dc3d5060217c40638994801b31c468c8bfd0a2e20044c7899b1896214c7ad8d9b0a460b54166892f111e1cb402e8fe30b5206ba000d259177a0034000862d00361efc0128273010a18b43e186d1181e009c4c886490f4d009e638800f0fae203c5874025800218b41398025008a06fc1cf8325016243ec945855720dd00963df813a803701f45cd87bf010a006c59984e117a2269c64880248037110c00d83250e6d006e03e87bf172e2e6c56781c512b6315c71f87c31639000603e82730002003400d826d004e1b443d3899112a631c4669809b15e62cec0078cdb0221026e36887a71322090404d80eb15ba003c0a08b0e81d71b443d3898f1896265c5f7823513221c64337895318e205bc4cd8853029605ec2118789020a03aa0a5c6d10cde331411a85ad00fe0f8c460815918e9026e36887a7131e312c4cb8bef0cde331411a89910e32254c638816f1246054456e81571655009e03e801b04da09cc0068027001a2bac59983df18e2003c6958b1d0f8e2e5a00dd18502961b4404d800104e600340e48c211322254c669857d0da219bc4008c211322254c638816f131e312c4cb8bef198a248c5ec816702f21fec0ab85d902ee18d46d487630fea105417d8835162a2bf41c3801b0b5e123a0bcc16715b6057c83d416f8e561f5c14d868e82cf1b44610898f1896265c5f789911002059c1ec905c82cf31c44008bdd0da219bc66287190bb20cbc7af414b84e600345ce880102962644139800d15d600040e4800f163a1cdc0afc83502bd026e13980610135057e0fd81232161026e1398085001a449c32681c90ae2026c3688d510f4e26444cb898f12a631c45f78c4b1246334c60c878b0fae0a6c397815f15e60c4c5d1415f8da233140cd815706262daa04dc273001a07242b889f715d62e5c0a5809b1321052e0068024813719349248312804f2644012d2490f4d0006139806120ea09cc00690a7039248f44c8895318e223140008ad703de052c91e899112a62e7456b90a7001e2c946698997115a11740a08b7112a607bc77a866f18e23c846f785650ff624ac1488293032e215c45e84ab004e3a32000c27320ea0094006923d132231c4853895319a6266c429898f1896265c5f781c90002057c3378cc5046a026c6388def158e2b046cd90250bb20b3479884c88137003c4628c7112a607bc04d87c7161d057e5998acf07464092089c8350ec61e3c3c8855704c5000691e8991214e265c456898f1896254c66980010cde2fbc662800f022626444a990a719a6263c4918c4b132e2fbc2be81578cde159449583050465000622e800f0ae22b3c58e81ef05760504114800082a330844c78c4b1002042c14783e320b9027e9208070804b09cc006864d039215c40128061013d043e14784ed116249aa04fc085224e429c91e8bf91322272c1898ad0804b021400690a715e62bac5768abb20f2200461091130e6a00944c8898f043a08644a98c7110ce312c851898d0fae301c3f983b306f1003692c810f001a1efc04f410f977a043c00687ff04e6203c0a8845101131bbc3b2864505f61e5c7c4808882a309cc087862d02771f0c0c2813b158e2c545b589cd189e071209dc5650b4a2b0c5a48b110ce2080a08ec21519ed043e006809f84e601864009184801b003492c402986023162006cbbd0392003403080290dba027c31681850f7e1f0c042801118521d7c4d38b11118e308c34388970aca2cfa014c64d005218b204fcbbd0422) (ReplayFast.packedGroup 6 0xfb4018823909860c4c602802303d223cc4af89b307f6058200dc301001e106c47989b30fea3cdc3f985b1097217b415e81ef03e23cc2001c0010b8e00540e181a70392000c3ff8025003607742b2801d0caa022c0fc8097013a01140df8123017e42c403582f905d6123473684370ed2155c43287970e3a37441ce80ce817f422c0df8123216201c445b911d0ec1025e17f86550aca069c0a9815b0016057c11f839d038214c475d888d0fda10c40f881e912e21c5408d84f1180d022e00085c700061ffc012801b003a195400a81c9008a012621a81bf02460e24277401d800207742b2862f002a070c0d38153048a072400788d1003a07e475189070382039c0798123004e093c101809d03aa11f445b85e90bd601c4145828e804f00040e180150092072200ec00102a6070c00a81a7039206c41278203013a0e7412e8045037e048c3b8838901b602f48838dd100e2198400b401b8002171c0e181a702a6006c11f801d049e02dc4a88c1d017e077200ec0010b8e006c00a81c903ba007432a815f0101006e00081a7035619bc2e38003004a054c0e1801b049e07742b282030459006e00081ab0b8e000c08b8025000207742b2862f0dfa069c33781c302a6091432a8301001e0f5447d8895112e257c48a89511342230c47184d5184607c40f4801b0bba1f742e885cf0e5204c409b8493093619e414782c70116078a00dc7ff002a006c2ab83f4804b1ffc00081c3034e054c2be823f004a024412781ef004e02da048c001002a07740e481c31f8607e4066804985fe1bbc17d8153001e10a4468833906762fa410a80e70382062c0918a911f0e4322013c95b18ae308c06640258afa0004066801d800207740e181a702a6003c4af80be803700040a981c30caa0f5418081dd002a069c0e4801d1316093c00d81e30e72169c04881c0803b00040d3866f02a6070c32a800f12be077426a88a90602117412281c90ae21c74394801b049e07bc4e68d491192230c4ab88df112a3bd42b38569003a009448082fd009a086469d402582a6070c32a83d5068e0b540958316803b273446188df03de1ca4395800f11520094197828f117a29b429d82e91dad006e00081a70cde054c0e1800f12be077426a890911a20c043ff8015048a0bec0f184d10d9a1ae43a587ed042a45dc2a9801b03f2241c2d380f501ce07042558cfd0092139a00dc2fb070e405c79390fd069e12240d6801d2135000e00085c703ba006c0e485710002070c12280150c9a069c0a9823f062626cc468801904720e74013862f0aca099c7b982c90e960fb43a980030caa025c12781ef016e130c75d895107ce0c0c18288f909da10aa013c015039215c400081c3048a19340d38153047e0c4c4af8019073a02fc01380cc812f005441a8001038607240af82fb0dde3f0c84a81c11b7207e40618ddb21620a9420a8f0f012d009e0e1815306020f5480384c3134e26840f78897049e261401340bf8252078a00dc0010b8e00040ee80150386006c2be862f017e000c116400b8eba20d417d86ef212a1e5c0d08dd08007070c0a983d5000633a40fc800b03cd02fe0d38153048a056c12780bf0459006e37e800103ba070c0d38153035619bc00d81590caa0504317856502d617a43ea8eb3134e14348c5416b800207740d381c30dfa06ac00d81590caa05042b28153047219bc22e824502d6093c0f78ce31426130c4a883e71896307449188950526099c7ad8235032e177c269905282d700040ee81a703861bf40d5801b02b2045c32a415982a608e433782450602003c1ea900712be26cc26189a71342135411a81e912aa225c46f868d0ace15a40f184b105c622d4238922e803700040d381ab0dfa07740a9872b0e5215f43e3801a822f00540e480f782be011200dc5650c5e19bc0e18153048a195400d830114d217ac7d28757065d02fe0f7800f1a72002c45489b30bd61fd43f98c8d004a18d470682d48037070c0a982450caa0a7c1808d39134e26840f4889711be15ac0c940158002070c00a801b0f7e00641248153030a17840ee8565036626843ee83d50f86076200dc0010492054c00a81850bc2070c3df8019073a09640644015802a00040a9820d038a070c08b81c90002069c2e381c5002a02fc00d8153041a090c12481c3048a15c429783a903ba338427b82c90fe207e432a874b04be2f444d389a9135a2554463892712e2214c3e3823f073a1d4c23c82d5059e23fc459887f025e093c0f786e10d260c64718879f06060c140cb871717fe12544cf80f6825f1b3c654401b82a608341218249038609142b881ab0daa04bc4da89b31372231c63888531bde181c6e587d700360aac34588bd10f60c641908ff3060a21ca097c243075213dc3f886550f8e0fb205fc01502b200040a9820d048607142e382490386069c12283a903ba02fc0978117936631c4007821d022e1952097c1ab03ba0ea412181c50b8e09240a98ca709ee10541aa865504be3fe41278da3071a04ba05fc66f017e26d44d989b91ab231c442984d5003614fc16a84210eb20ae484440bf8cde402c2978ce1059202fc0b582cf1ff22f4426188bb134e26b40f881e905ce3564429854908da134c1be81a5032e15a42f7903a82c30de46d540bf8e521cac38e852f20161fdc3f8816b034a0b543a5828f0036)))) (q (q (ReplayFast.packedGroup 6 0x171c32a800f1366022c015865502a6070c007892511a20c040d585c700c200340748001106a06dc0f181dd0c5e159426885990b2a076c02280e700ee020c17d81210a8d00ae034817b00562e740828af3164a003c4c887a70dae2d3a015c06902f601840bb800d147200ac0bc813b0222052c0cd830101d61b5c3d38991131e23144708e6f1896347c01481e523b2019c0e581370d0100ae51c806902f6003400086830056273c5758add08362b7c36b8c21013226444c7899b0f1217a46388c4b10a60154686402b947201a40bd800d001e26444d98c21005611d2034d18520ea01840748a3904e6023c400800f132230840138475008a0c9436b80ed202e2be2030c00d00d2054c0e185c70caa003c4d98061011705ec121841b04ce0772030c1e3014a0004074800d0386078c0a9800f124a234418081ab0b8e0774317856509a21654030804501ce18340df8cbf01061bd400e90c90d5a0342041c24f013a04941c48e4b03f101a61399075230a01a42ee80e90002200451c83d51a72373c63a81e10c1a1b3c606406b963a1b5c5884069801a03a483a918504e6200451c800f08ea26444d98c2100c200ae8cb84f70dae00aa030c045106a0fd42ab85c11d5500360a0806901d2078c00685db01490036006806902a6070c32a800f0b8e03a40308001011e26cc18082450dce0cb40bd8243083628442d8874b03c240ac362406180d2054c0e18655001e26cc47983d50602171c1228001001a1b9c074864d00c217742ed85fd03b632fc7a8817b048607fc065841b09723cdc27b851f21ea17b47dd4061801a1da403481530386003c46885c700021b9c07480610382020c0fc905700d6005a041cea303b901ae0a981c3001e234400086e70aae17fc0ee8ea303f21b1c37580d70d8a08dc22284d9028620341058c0c80c301a40f1800d000203a403080a480d303a40068001008a373c030c97d0bb601442c38e9d1bd2036c74940578dce0434399856105023a72006c00d007e00346e740559f723d54315401b961e2c740198abe801b03a400d817b001a054c0e185c70356078c121820d00aa1f1c0ee823f00320fb426886770fae269c4d089ad118e35646258853192a093425c87f31eb60ae40e8841f044901560a98243038609142ed86550602106c747816c801b46140a0800c80471b6436b8ac2801b006c0bd80e9000219343418055004e41d413980230dfa26440078b0f163a003458a40558bb6000401cc045006301446f4801d8dea35ca00dc0e90002050400e865502a6070c2e381ab03c6077400784d111a2257c4d9801b049e1b6c6a08068803720d42ed801b0afa07e411f8e391d46187c75581c0803b09cc030801d028241d40138991001e2c942be8022804f1e9c012c0fd08ea16943c3401d81d2176c00086f5008a007475b90b900a2484408140239322265c0078bef163a2c4458a8f070b1e2c7a00ec835008a05cc0fd401b85f61bd402b85db070e006c0df81bd0071006e41a82e1202e123a00ac7330225000e360828f0bd21f52000c001034e070c0a980030f7e0e7402780150486006c3e18655001e234400e8195049d00763e18655048600440fc811d1b09006e00081a7035602e400080030d5200040a98015041a000c3df804f073a070c12c8185034e07240ee85650366258c30989a1095203042c285dd0fb9005600080030f7e08fc00a881d034e070c0a9801b03561f0c0448655049e008c40c401b88ba000400187bf009e0e7411f81c304b200540c287eb034e09140a9864d03920074127800b0036078c0fc88150da626ec4df803107aa003c468895f05ae088c16684270d2e0ce41108410803b09640c281ef0daa199475d401b8002000c3df804f002a20740a982fb0036269c0ae401b8002000c3df81c3073a09640c28665112d002e40e844108c61dac02a4003800600042e380150386069c0a981c9003a1aac00d87ff02f6008c1208fc3004e07e432a82ff0016057c11f839d012207740e085650a6222343f68431085e25c42d38c070dca13c416689688037007400186cf0002171c0e181a702a609140e4806b0486083400d8655004a022c0ee824f03de050431787c700320e745e889a7134225544638c4b11f21a4c6a684810749009612281530b8e090c0fc835505fe009414c8019073a225c0418ce90b220772045c001048a054c0d381c300d6090c106801b0caa39440a0801903ba2f4431789a118961fc43a5812e80d7005400081a70392008c013803181ee1952013c0011f8607e400a8835004e0772011c1b9049d0076001800102d1000e001817b0002054c10682430b8e005432681c3034e09140e48571003a1aac01181f906aa089c17f814d0ae60a6412785b112aa234c37781e9014e009400c823f073a1a34189852511e612640c84025848a054c0ef814c804700041228153034e070c2e38003048608340bd801b0caa008c127825f1ff1008e00081c9002a000c1228153034e070c2e38243041a05ec00d8655003a077432685711ca2006411f839d17a2130c18989a7135226840f488f31366231c4b888f90972084c0e09099028218bc2b282671ee60b243a9814502c5007600081a7000605ec0e18153048609142e3820d003619543e380010356054c1068243002a19340e181a7048a07242b88019047e) (q (ReplayFast.packedGroup 6 0x266c3c485f318e2312c4298bdd09ee284425c885d08c9003e36887a71322254c3378c7102de263c6a887d721460f6439784af051e15d4169400d86220002005c5e90bd60a3c24988b1245d00262168f5e800f18e421687f48003000402080090d56001c11480130386090c19f826b06d61d2c3ae87650ed2093c13a81c10032171c782844914521952003c0070012000402081b10896002c4e1869d0385002e00080410012001c0d8883506a606fc0e491070246027409380bd01b61da400b80710aae0be43ad866d006a4a82003c0090d5600040208007177a08a4121820d07ae0cfc0e1836906d61d743b28769049e09d40e080190b8e3c1420a8100800f0004020800906a63f0c2258bbd02a6070c124836f0382001c0c287bf0f86110428185e1047e006432a83d50fba3e2c4d382d112aa1b3c37380b7034d001e5de8001001201047e1844b03860dbc0e0835300161b9c00386550a0e32ac10787670c6237aa003cbbd000200240208fc30386171c0e2800680172ef42e381c5000200240208fc30896070c1b781c10492054c1a981a704d207bc0d486550a0e42b46558767046e37ac26c87c70d8a08fc3678fb51792092a004c001001a06143df862d0f8603a440e800b0452060c26d826b04860834063824504b208fc00c8655049e0dac33b800f0382257c0f181dd09a2159442c8897111a25444d088e312de2f4400487dd026a117c01c85eb020e00a40d380e10aaa1c3c255849e801703a4006862d0002010400580570896277434e400d808a004c0ee85c70386054c0748001001a09ac0bd8243041a093c01081e307e6007404185db0061007637a87330d5a007435080d1040a434a010c013038600340bd81dd0356171c122815301d219340e481a70ae2078c3698021047e04a4189895e8043004c0d581dd038600340d3824302f6171c116866f08360c047d2857c801b004c0ee800106a601040748021001a02740498835037e441c09180bd024e005c06d855724ea32fc8e8402181d206fc0068835002607742e381c302a6000402083530392069c0248655001e257c0f1809d031e04a405e81270226036c6e84013a0ea03a400089dd03060194006c83505f60004020832503f606fc80b855724ea19b401a9176800b31c471a8f110b590006006862d0002004c0028153048601443b286e709d6292410a80e90f86195400788d11b0a07e4010805480a300140a98013041a00343df8019047e18b412c8185035619dc0ee8565112a268446180090fba0c6c2ee8e8e800b004c5de8051000a011202ac81d0eca00447ce825702e2113c2854005800a373a010c76514921b9c40e84d71f3a05c43b7844c800b00343e180c7103a1efc0008021007208ec002405184e6373c0228bbd0002003440e80130c5a1efc3e180c70072465c51c880f001e2644013403980a200c4144908a802700343168001103e00e4009815303ba07e412c80e900aa1f0c27580890b92195410a873f001e1e04468808b067a03c40e0405584b202040d587bf047e06140f188a7049e1bd402a4013977a00e4006881f0002004c37384eb011217243228cbf0e7e06f43c0808b045e02c494580170aae39643068d6481171d9452486e700a2028a009c0131b9d015617d8325073e031487d4013808a004c5de8001007200343168055185211d40288f330246034c89f81bf00aa1efc921881f030a19dc01190fb091a0f1c0b9807120ee0a8c17690bb1e96195c16f85871bd2085406081c7063623244618bef17b2225435c811f0aca15b42b5853913ce2bf458a84250add004e5de8001001a011417d86f5103e01440094039801a00e404581dd03b616740e080571cad022e0068039177a0d3402bc503071206fc058928a807300343df87c308ba18b40c287eb0116015c0a982450356077412c823f003219542b2867707aa22544d088c30fae1f742f085e9049220540058039137a093c10d81c08117000400684410eca1b9c27590cf0dd6292416882372489015e0068bbd008a00e6220881f0246034c793400d801a0722015c19b04ce00ba002c09d0009003602b800d000200ac0748039013a08ec0228005811606d4002408b92fa1b9c3b48fa3037632fc606807124220a9c40683931bd100e6000802b12fa03a42a3860d0071015e000802b01d2003402280218dce01443568e9d004237ac0b280d1036a43ca006c00101d200340158057008901a665f809e80c3218c7b98bd31629015e02a805700f9001604686e7013a00144a78c46800b1b9c60691750dce3a74002878480570034015806102a6070c2e3806902f6090c10687c7010706ac1228153047e00641f6867717a226a44d08971189603940a38713162e36ac7aa82c109e6171416781970b9901a603081dd012600ac0748001008a01560af8055013a01a203bc6771322263c638886718961f5438985c51b55018600680e90002018413990751b9e461423a919702f619340228109010601dc013408380621824306854680ef0f7c4c8898f133631c44628c4b10a61fec68c8bd10cba2c5c291810b0bd2223c07f828e80c300ac07480611b9e000416d809d008a01a60db88350092048c25980be80c3373c01580e90002011402ac8350092057c0df8123013a42c405f8d070e7e0be407d80168057003401581530386) (ReplayFast.packedGroup 6 0x544668bae802b492400980050f7e021400a81eb163a2ccc63987a6802b00541a680150026006c4c881150f4d006e00a80050f7e004c8938085030a31c4010802d12562894827801b060e203c57b4021800231c404281850706008408a801b9aa23efc0fa4015808a006c00287bf002600548938185004e008c91e880f161e2cc45608af7043e0c1c5958565125623444af8367203d008e4c78bd9132231c400287bf00260054013801b224e02140c290230aca24ac015830700462bda015c00118e2254c0428b1b161e2c7c60c8d2d03c20f1c14140278002037462d837b055a434a00dc0050f7e004c00a8017004e006c3d34027800a1efc0428013002a005c4c88c71147225fc011c80f1f7d00860008b1b161e2c7c40781f68037203c4bf401780a6000200ac005030a49241eb80850f4e35444c885e118e22cbc3148b188027373c00083ff1779001600982310002004c082801500fe05ec002801702ae06bc666852b039e04cc6cf89b511a63a8c01740178c960002009c001004e00540bd800500262e745928b3b079e005c586861d060e313456b8ccd174619dc3108b610a5611ea00bcb3b02f6005c5b085e501321b3c36c802315ad005e00083cf140e1a0c3d98ad70db200cc04c8991132e266c2f485eb18e222b45f788531f7e186455c8b4f009600d400b862b05220fec16b82d4802f0b9414e82528027009c00a817b000a005c30e8013163a2ccc58283cf060e006c5ac85e51e8a188483189a111be05fc3868a14803700045a385a50b7a2ac42958acf015e32d2009c015002e1874013817b000a006c0108037079e004c01c8c21005626844788f451f7e31fc4f18afb16b6114c7dc85eb060e26cc0368e028027000401083cf0d061bf4666801300662af456283071e8a06244d040378002001400a817b004e005c30e801b00422bd401b8ccd1e0e01ac2c6402180022c3c57b8b29060e157c6268e031582333459a401b8002005400b861d004e05ec002803d0036008401c8c210d9e00ac4d08fbf18fe1c742ee86ad1a6a0462010c0010d0633340128c210042265c4e989df139622b466f401b800200f4002801b008214ac8da401b8002005c57a89d7007a005430e802702f60014666801b157e0094588898f189a138c2728c4b0f3a1e7c184830b066e1d6458b8578807b000400a80170c3a05ec0028b0f15ee0c1c6268ac10a5625fa00bc027002a001400b8b1d00022ccc3d98acf004a3d9c5b440238002081c7c680d90699005e0008017004e00540bd80050f6600f402080390046308201cc41b1322263c4cd803918e2312c4298fbf18fe019c7aa800923b23ee428b8a468083009c00a817b13ae3c1c58f801b157e265c03b86d917de1c9c392910d02a1004e20d83cf1322266c01c8c7110a63d147df8c7f13c6004a01bc027002a05ec4eb8b1300362afc2f2855f1322263c64886d918ea354448e8c4b07c20f8c0338b170a46054415780370a2a222c13d8138802f000400286fd004e00540bd86830a0230844c8898f18e2312c033803d162e148c16589771472005c7df805900b61cb201ec015232d00d620c8fb68057312c5ec8d9f1eaa40e43578f0701762c1a013cdcf003b00045de85db0165005e20d8020802b00541188001002a005c0e68078802f02ac00ac015221e000400a801d177900564008017177a373c0008005007a009c4c78c4b006a01843a58041037a0ff406f860d1f82162c25e802b027a005403e4041800220d465f8041097e3d1c034807100560be40fe807c8083000465f92270d4e082484580710b161564043852709fe01f201ac001106a0dfc2198ded197e14dc25f8609244e162c293808709f61a9c80b8327091612240db8262802f00145de8dcf000220d42ed857d006a32fc0209227040212fc52a8f4705f20acc13c80490aae0bdc00b4049906a1d6c0cc8662808300d40188cbf008200ae00084bf097a1a6c01540418002176c353858b0f32021c2ac84fd0b7d00d600085db037a0ff406f81750b163f040cf403184a20002015c087239d003e000839511990016007817b000a044403f81050136052c36887a7131e312c508802b0afa073a002d1850002003c0bd8005171a2cc458d8b6713e6480c01090a70b3640c406a805316ad008661080991322263c4cd803918e2312c4298fbf1eaa004e7dc80078a2e18aa002c00f02f600144fb8b1d166648e45b49249079e308404c80131322263c01c84b718e2312c5ee8fbf04ce1ca41944005801e05ec33786d1184226444cb898f1336254c6388bef1896214c669816f123200c48b38167000a00d400385ad004200e459440318002003c0bd86d11842263c625866f132e2fbc48c899112a631c40b78cd31336214c0188167000a00d400385ad07b231d42ee8fa1153e00e620d8788806b2cac5b283cf083612e405040318002003c0bd86d11842263c625866f132e2fbc4c8895318e205bc6698b15161e366c2d683e318ea17747d091a4801f09cc007880116e24944000800f038a200400e4029839a373a007d259090a003c5b89251001e2dc402f8001003b2dc40e68476801f003c00e40218bea38ca007c6d10f4e26444a98cd302ce1c644c78c4b0cde31c40b7899717de0014138800e803b2c545de904f000207348d24013879e1e9c04c8991131e))) (q (ReplayFast.packedGroup 6 0xc0188005030a09242f0800907ae1efc1ce8019000e0044005c0f9019100160018031006e002412181a70b8e05ec002824f001a00b400583b1001e07e41aa812d03ba363c4da89b311a631c443390a9109e007c45c8013047e00641ce87111f4a17ac2f4830b05260a3c087803b00f611e2009c7c70015003e0018031004a010401e81e3078e00d40f086e10c121f1c2c28019095214ca005c003006200dc006802d001205ec2e38243034e19541e7841b001e07e407c81dd0c5e3e946c7904b209a19c4339867513661cac470800a801f009c006c0310006171c00482430492003400985e10c4a00540fc800f14f1005600180310492004c2f0800d00120014127817b034e00f40f081e3050e1f1c37089a722fe08fa009c1410019001600b80310006004c004817b0b8e001c006800500660d541e383a919d2003e3e3804e801b000c0188009049205ec1218655079e00344d98c710c5231142be400d8006171c1218655083609240bd8ca703b9002600a80e8800f000c01f8003012a000c0188007030a07742b280e90072090c0d587bf047e19dc00c80270f860e8432a89a1079e006c3ee4007800600fc00180070012078c0ee800d0b4e008c0e0400d8006053a003c00303ba024c00186550012171c0d5800d001e090c0bd841b142226d44d98d5918e22384028800703b900360018655001a00242e383ed0092093c007824302f6106c0ee8267136a0114469804706bd003e001800903ba000c0f1800f008500360a08052800f000c0188037079e1a0c37e8049049e078c126879d18fe3efc69b83bb02aa001a004c031000600e400681a702f607742e380550c5e076c2f2804b0f8e0022006c003006200dc0ee85c700aa18bc2b28009076200e40bd82430356069c33785710f8e08fc00c83ed009636ac72085eb0bd226d44d989551ab231c44338129109e007c38a871300c6227445c81d309e6241402e804d0daa00343494055828200260018031006e00e40bd82430356069c33785c70caa106c004824f0daa09f43ed805503820774029862f04ce413482589b513721ca42f58d5901de0a4426a82d480ab000c0188009049e03a43268655007205ec12181a70b8e042402a81dd004e076c79a8031006e000c0ee855d03561b54337817b0b8e08f412187db0caa014437e805703fe412c63f87570c72269c4d489a10596075c8078913061e0df412a84f9095e127a02bc003006200dc0d586d50cde171c11e81dd0fb609f42fa829100ae18e431b82d480af00dc018800303561b5433785c7047a09f42fa828f098e07742ae80510dfa13dc4da89b30af625546ac81d71dea135418783db09f2098202ac0310006090c0d5824f0fb6106c1e781f9025a0d7c7eb88d111a61d5c47088f50f4a3682004c003007e00240744053800600e412186550afa014200dc5dd0035014600180310b8e00641f68a288097000c01885c7047e0fb46bc4039800600fc0748015008900de00182448063000c0a94029805200c2001c00300c9008e01290d300de008c01c400580820f0c01b400380061f0c002400181c60002024cccd0001011e30c800080830dec000403d98b6000201ccd6d000100de8718000806b3e5400040339d6a0002017c9c1000100a606f8000804b0374000400d801a07ca011c209000100761c1800080270e640004005a30a004c00e800500460092002c013000a008e5de8dcf00021b9c66b8544800b008c0018013003a00140bd802917821e9c4cb898f17de312c3e3924304b618bc6644029800219040094023977a00b46e7401d80020e64011401384e6373c000800502f6004c108802917821e9c4c88c7100063e840bd801c805b00042ed8fa080532ef40138dce803b17741434013800200a45de40038006004c00e802d005e000c0a4836111d900be000804700a62f02016c003027e05f200ec01300062ef400e818d004e42ac2cd88ed06ee2b12014c0531b9d00766e78bbd001300740004005800200a45de400384e6373c000800500061b9c015897d00e2037c8698bbc8007004c00182110012045401640098026000c32482110026002404287a71aa226442ee895318e21f5c6c5802f1f7e01cc598402f8012004c04282110f4e264463887d71b16254c6a885dd00e62c6a001c0031b9d00b600980090f4e00b44c8400380020014001822b0dde1d94071876f0d8a01148d38bc48007000c6e7402d810a254c63887d71b1600b41e78b2716622ca43388be0805b2c6c338819c800700040018211177a0076029804480070074009817b001202143d38d511322263c2f5895318e2312c7d987d71b16000c7df9196800705ec5928b0f016a0f8400140099b9e1efc8c280130f7e05ec2be802d042200143558a39005e1e9c4c78c4b001226446388d5101520d0a017c5dd00360112016c0010f7e05ec37e80051ca213a430e802d1342465c0228a3900ea3e82016c0050d56312c5ec8267162a2bf418381868057335c000402187ae02b46d78b2e80373e840004015839a0002002c273008a00040028015005a0092002c0450036005400287bf005600bc23a8021147200048cb8dc3034500be000802d8a56373a015c0010c820052011d103000100860028185005a1d144768149101e10344c88983144a0c1c827401b808a00040148001072a) (q (ReplayFast.packedGroup 2 0x9c0f181f901f2105c000824f025a1b840ee861b0aca085c75d889712c607b447189a7210612ac24983ba8003001c0028765004a1bbc1158001205e1622005c031000600143df839d003208fc0c28009000e09241eb80210bc2269c4aa800d0016000c0188025034e00f400e802f03c2083c3678fb4801b) (ReplayFast.packedGroup 1 0x1803f0002001c373802b01d200a48694001808a00143e18003006200dc00287bf073a00640c280090486069c32a83cf0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455142 : (runProg 6 (evenMask 217) (s2455142,get4 s2455142 0) p2455142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h100 h107 h120 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2455142 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3265,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z880,Z3934,Z880,Z880⟩,Z1522,Z2359⟩,⟨⟨(R u71 Z301 71),Z3427,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z4000,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1627,Z2511⟩,⟨⟨Z512,Z3633,Z512,Z512⟩,⟨(R u57 Z1223 57),Z4069,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1886,Z2703⟩,⟨⟨(R u7 Z700 7),Z3833,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1403,Z4140,Z1403,Z1403⟩,Z2161,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3300,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,Z3950,Z913,Z913⟩,Z1543,Z2383⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3500,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z4018,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z576 u108 108),Z3713,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1295 u58 58),Z4087,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1949 70),Z2759⟩,⟨⟨Z739,Z3873,Z739,Z739⟩,⟨Z1419,Z4160,Z1419,Z1419⟩,(R u44 Z2229 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3321,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,Z3966,Z951,Z951⟩,Z1567,Z2412⟩,⟨⟨Z421,Z3550,Z421,Z421⟩,⟨(R u7 Z1124 7),Z4035,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1741 u100 100),Z2627⟩,⟨⟨Z612,Z3756,Z612,Z612⟩,⟨(R Z1348 u59 59),(R Z4104 u100 100),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1991 71),(R u120 Z2793 120)⟩,⟨⟨Z786,Z3896,Z786,Z786⟩,(R Z1454 u61 61),Z2276,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3378,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z3984,Z998,Z998⟩,Z1601,Z2476⟩,⟨⟨Z468,Z3591,Z468,Z468⟩,⟨Z1163,Z4052,Z1163,Z1163⟩,Z1803,Z2663⟩,⟨⟨(R u70 Z661 70),Z3787,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1382,Z4122,Z1382,Z1382⟩,(R u57 Z2072 57),(R u120 Z2835 120)⟩,⟨⟨Z845,(R Z3916 u100 100),Z845,Z845⟩,Z1496,Z2332,(R u125 Z3194 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3271,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z889,Z3938,Z889,Z889⟩,Z1528,Z2366⟩,⟨⟨(R u71 Z309 71),Z3445,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1056 u69 69),Z4004,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1635,Z2548⟩,⟨⟨Z527,Z3653,Z527,Z527⟩,⟨(R u57 Z1231 57),Z4074,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1903 u69 69),Z2710⟩,⟨⟨(R u7 Z706 7),Z3840,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1407,Z4145,Z1407,Z1407⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z3304 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z924,Z3954,Z924,Z924⟩,Z1547,Z2388⟩,⟨⟨(R u1 Z373 1),Z3509,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),(R Z4022 u107 107),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1693,(R Z2593 u122 122)⟩,⟨⟨Z580,Z3721,Z580,Z580⟩,⟨(R (R Z1317 u89 89) u122 122),Z4091,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1958,Z2770⟩,⟨⟨Z755,Z3877,Z755,Z755⟩,⟨Z1423,Z4167,Z1423,Z1423⟩,(R u44 Z2233 44),Z3096⟩⟩,⟨⟨⟨Z141,Z3328,Z141,Z141⟩,⟨Z972,Z3970,Z972,Z972⟩,Z1572,(R Z2433 u107 107)⟩,⟨⟨Z437,Z3568,Z437,Z437⟩,⟨(R u7 Z1130 7),Z4039,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1745 u100 100),(R Z2643 u113 113)⟩,⟨⟨Z619,Z3763,Z619,Z619⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4108 u100 100),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z2000 71),Z2804⟩,⟨⟨(R u1 Z795 1),Z3904,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1482,Z2281,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3385,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1002,Z3988,Z1002,Z1002⟩,Z1611,Z2485⟩,⟨⟨Z477,Z3603,Z477,Z477⟩,⟨(R Z1187 u56 56),Z4056,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1852,Z2675⟩,⟨⟨(R u70 Z670 70),Z3793,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1386,(R Z4126 u107 107),Z1386,Z1386⟩,(R u57 Z2080 57),(R u120 Z2839 120)⟩,⟨⟨Z854,(R Z3920 u107 107),Z854,Z854⟩,Z1505,Z2337,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3280,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,Z3942,Z896,Z896⟩,Z1532,Z2371⟩,⟨⟨(R u71 Z313 71),Z3470,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z4010,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1639,(R Z2565 u58 58)⟩,⟨⟨(R u44 Z543 44),Z3668,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1269,(R Z4078 u100 100),Z1269,Z1269⟩,(R u6 Z1915 6),Z2719⟩,⟨⟨(R u71 Z721 71),Z3859,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1411,Z4150,Z1411,Z1411⟩,Z2183,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z3308 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z933,Z3958,Z933,Z933⟩,Z1553,Z2395⟩,⟨⟨(R u1 Z383 1),Z3517,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1103 70),Z4026,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1705,Z2607⟩,⟨⟨Z590,Z3735,Z590,Z590⟩,⟨(R Z1321 u122 122),Z4095,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1971 7),(R Z2779 u56 56)⟩,⟨⟨Z769,Z3881,Z769,Z769⟩,Z1428,(R u44 Z2237 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3337,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z976,Z3976,Z976,Z976⟩,Z1581,(R u44 Z2441 44)⟩,⟨⟨Z451,Z3574,Z451,Z451⟩,⟨(R u71 Z1146 71),Z4043,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1754,Z2649⟩,⟨⟨(R u6 Z635 6),Z3775,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4113 u107 107),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2005,Z2819⟩,⟨⟨(R u1 Z806 1),Z3908,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,(R Z2299 u61 61),Z3173⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3408,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1019,(R Z3992 u100 100),Z1019,Z1019⟩,Z1616,(R u57 Z2493 57)⟩,⟨⟨Z484,Z3614,Z484,Z484⟩,⟨(R u120 Z1196 120),Z4061,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1866,Z2682⟩,⟨⟨(R u70 Z677 70),Z3806,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1390,(R Z4131 u107 107),Z1390,Z1390⟩,Z2117,Z2850⟩,⟨⟨Z863,Z3924,Z863,Z863⟩,Z1511,Z2345,(R (R Z3232 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3296,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z3946,Z902,Z902⟩,Z1537,Z2379⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3488,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),Z4014,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1649 1),Z2580⟩,⟨⟨Z558,Z3690,Z558,Z558⟩,⟨(R Z1291 u58 58),Z4082,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1938 70),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3863,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1415,Z4155,Z1415,Z1415⟩,(R u44 Z2225 44),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3317,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,Z3962,Z942,Z942⟩,Z1563,Z2401⟩,⟨⟨(R u65 Z396 65),Z3524,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1116 7),Z4031,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1724,(R Z2618 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3742,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1344 u59 59),Z4100,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1977 7),(R u120 Z2783 120)⟩,⟨⟨Z777,Z3886,Z777,Z777⟩,(R Z1450 u61 61),(R u44 Z2241 44),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3372,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z984,Z3980,Z984,Z984⟩,Z1585,Z2464⟩,⟨⟨Z459,Z3581,Z459,Z459⟩,⟨(R u71 Z1153 71),Z4048,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1784,Z2656⟩,⟨⟨(R u6 Z648 6),Z3782,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1378,Z4117,Z1378,Z1378⟩,(R u120 Z2051 120),Z2824⟩,⟨⟨(R u65 Z821 65),Z3912,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,(R u125 Z2305 125),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3415,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1031,(R Z3996 u107 107),Z1031,Z1031⟩,Z1621,(R u57 Z2502 57)⟩,⟨⟨Z496,Z3620,Z496,Z496⟩,⟨(R u120 Z1204 120),(R Z4065 u100 100),(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R Z1876 u5 5),(R u120 Z2691 120)⟩,⟨⟨(R u7 Z688 7),Z3823,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1394,Z4135,Z1394,Z1394⟩,Z2126,(R u120 Z2891 120)⟩,⟨⟨Z873,Z3928,Z873,Z873⟩,Z1517,Z2355,(R (R Z3237 u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3267,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z882,Z3935,Z882,Z882⟩,Z1523,Z2360⟩,⟨⟨(R u71 Z302 71),Z3434,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z4001,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1629,Z2541⟩,⟨⟨(R Z522 u107 107),Z3635,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u57 Z1225 57),Z4070,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1900 u69 69),Z2704⟩,⟨⟨(R u7 Z701 7),Z3835,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1404,Z4141,Z1404,Z1404⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z3301 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z916,Z3951,Z916,Z916⟩,Z1544,Z2384⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3501,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),Z4019,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1673 65),(R Z2590 u113 113)⟩,⟨⟨(R Z577 u108 108),Z3716,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1306,Z4088,Z1306,Z1306⟩,(R u70 Z1950 70),Z2760⟩,⟨⟨Z745,Z3874,Z745,Z745⟩,⟨Z1420,Z4161,Z1420,Z1420⟩,(R u44 Z2230 44),Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3323,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,Z3967,Z952,Z952⟩,Z1569,Z2416⟩,⟨⟨Z424,Z3563,Z424,Z424⟩,⟨(R u7 Z1126 7),(R Z4036 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1742 u100 100),Z2639⟩,⟨⟨Z613,Z3757,Z613,Z613⟩,⟨Z1354,(R Z4105 u100 100),Z1354,Z1354⟩,(R u71 Z1993 71),(R u120 Z2794 120)⟩,⟨⟨Z787,Z3897,Z787,Z787⟩,(R u125 Z1458 125),Z2277,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3380,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,Z3985,Z999,Z999⟩,Z1608,(R Z2482 u108 108)⟩,⟨⟨Z469,Z3593,Z469,Z469⟩,⟨Z1168,(R Z4053 u107 107),Z1168,Z1168⟩,(R u44 Z1810 44),Z2667⟩,⟨⟨(R u70 Z664 70),Z3789,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1383,(R Z4123 u107 107),Z1383,Z1383⟩,(R u57 Z2074 57),(R u120 Z2836 120)⟩,⟨⟨Z847,Z3917,Z847,Z847⟩,Z1497,Z2334,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3274,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z892,Z3939,Z892,Z892⟩,Z1529,Z2367⟩,⟨⟨(R u71 Z310 71),Z3446,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z4005,Z1057,Z1057⟩,Z1636,Z2554⟩,⟨⟨Z528,Z3654,Z528,Z528⟩,⟨(R u57 Z1232 57),Z4075,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1909 6),Z2712⟩,⟨⟨Z709,Z3841,Z709,Z709⟩,⟨Z1408,Z4146,Z1408,Z1408⟩,(R (R Z2168 u105 105) u122 122),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z3305 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,(R Z3955 u100 100),Z928,Z928⟩,Z1549,Z2390⟩,⟨⟨(R u1 Z376 1),Z3510,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1099 70),Z4023,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1696,Z2594⟩,⟨⟨Z583,Z3722,Z583,Z583⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4092 u107 107),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1962 7),Z2771⟩,⟨⟨Z758,Z3878,Z758,Z758⟩,Z1425,(R u44 Z2234 44),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨Z161,Z3331,Z161,Z161⟩,⟨Z973,Z3973,Z973,Z973⟩,Z1573,(R Z2434 u107 107)⟩,⟨⟨Z440,Z3569,Z440,Z440⟩,⟨(R u71 Z1139 71),Z4040,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1749,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3767,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4110 u100 100),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z2002 71),Z2806⟩,⟨⟨(R u1 Z798 1),Z3905,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1483,Z2283,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3386,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z3989,Z1003,Z1003⟩,Z1612,(R Z2486 u108 108)⟩,⟨⟨Z478,Z3606,Z478,Z478⟩,⟨Z1191,Z4057,Z1191,Z1191⟩,Z1858,Z2677⟩,⟨⟨(R u70 Z673 70),Z3801,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1387,(R Z4127 u107 107),Z1387,Z1387⟩,(R u57 Z2081 57),(R u120 Z2840 120)⟩,⟨⟨Z856,Z3921,Z856,Z856⟩,Z1508,Z2339,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3283,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z3943,Z897,Z897⟩,Z1533,Z2372⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3472,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z4011,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1640,(R Z2566 u58 58)⟩,⟨⟨Z548,Z3670,Z548,Z548⟩,⟨Z1274,Z4079,Z1274,Z1274⟩,(R u6 Z1923 6),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3860,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1412,Z4151,Z1412,Z1412⟩,Z2188,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3309,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z935,(R Z3959 u107 107),Z935,Z935⟩,Z1555,Z2396⟩,⟨⟨(R u1 Z385 1),Z3519,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1105,Z4027,Z1105,Z1105⟩,Z1707,Z2613⟩,⟨⟨Z592,Z3737,Z592,Z592⟩,⟨Z1322,Z4096,Z1322,Z1322⟩,(R u7 Z1973 7),(R u120 Z2780 120)⟩,⟨⟨Z771,Z3882,Z771,Z771⟩,Z1430,(R u44 Z2238 44),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3339,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z977,Z3977,Z977,Z977⟩,Z1582,(R u44 Z2448 44)⟩,⟨⟨Z453,Z3575,Z453,Z453⟩,⟨(R u71 Z1148 71),Z4045,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1760,Z2650⟩,⟨⟨(R u6 Z638 6),Z3776,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1375,Z4114,Z1375,Z1375⟩,Z2011,Z2820⟩,⟨⟨(R u1 Z809 1),Z3909,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1487,(R Z2300 u61 61),Z3178⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3410,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1022,Z3993,Z1022,Z1022⟩,Z1617,(R u57 Z2496 57)⟩,⟨⟨Z490,Z3615,Z490,Z490⟩,⟨(R u120 Z1198 120),Z4062,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1869,(R u120 Z2684 120)⟩,⟨⟨(R u70 Z679 70),Z3811,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1391,Z4132,Z1391,Z1391⟩,(R u44 Z2121 44),Z2858⟩,⟨⟨Z866,Z3925,Z866,Z866⟩,Z1512,Z2346,(R (R Z3233 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3297,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,Z3947,Z903,Z903⟩,Z1538,Z2380⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3491,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),Z4015,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1653 1),Z2583⟩,⟨⟨Z565,Z3701,Z565,Z565⟩,⟨(R Z1292 u58 58),Z4083,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1940 70),(R Z2749 u113 113)⟩,⟨⟨(R u71 Z730 71),Z3864,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1416,Z4156,Z1416,Z1416⟩,(R u44 Z2226 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3318,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z945,Z3963,Z945,Z945⟩,Z1564,Z2404⟩,⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1118 7),Z4032,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,(R Z2619 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3746,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1345 u59 59),Z4101,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1978 7),(R u120 Z2790 120)⟩,⟨⟨Z778,Z3887,Z778,Z778⟩,(R Z1451 u61 61),(R u44 Z2242 44),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3373,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z986,Z3981,Z986,Z986⟩,Z1586,Z2470⟩,⟨⟨Z460,Z3582,Z460,Z460⟩,⟨(R u71 Z1155 71),Z4049,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1794 u100 100) u107 107),Z2657⟩,⟨⟨(R u6 Z650 6),Z3783,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1379,Z4118,Z1379,Z1379⟩,(R Z2059 u100 100),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z824 65),Z3913,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,(R Z2324 u105 105),(R Z3182 u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3417,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1032,Z3997,Z1032,Z1032⟩,Z1623,(R u57 Z2503 57)⟩,⟨⟨Z501,Z3623,Z501,Z501⟩,⟨(R u120 Z1207 120),Z4066,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1879,(R Z2697 u100 100)⟩,⟨⟨(R u7 Z694 7),Z3824,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1395,Z4137,Z1395,Z1395⟩,(R u44 Z2128 44),(R u120 Z2892 120)⟩,⟨⟨Z875,Z3929,Z875,Z875⟩,Z1518,Z2356,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3268,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z884,Z3936,Z884,Z884⟩,Z1525,Z2361⟩,⟨⟨(R u71 Z303 71),Z3441,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1054 u69 69),Z4002,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1630,Z2542⟩,⟨⟨(R Z525 u107 107),Z3641,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u57 Z1226 57),Z4071,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1901 u69 69),Z2706⟩,⟨⟨(R u7 Z703 7),Z3837,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1405,Z4142,Z1405,Z1405⟩,(R (R Z2165 u105 105) u108 108),(R u120 Z2899 120)⟩⟩,⟨⟨⟨Z35,Z3302,Z35,Z35⟩,⟨Z919,Z3952,Z919,Z919⟩,Z1545,Z2385⟩,⟨⟨Z368,Z3505,Z368,Z368⟩,⟨(R u70 Z1093 70),(R Z4020 u100 100),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1679 65),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z578 u108 108),Z3718,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1307,Z4089,Z1307,Z1307⟩,(R u70 Z1951 70),Z2761⟩,⟨⟨Z749,Z3875,Z749,Z749⟩,⟨Z1421,Z4165,Z1421,Z1421⟩,(R u44 Z2231 44),Z3070⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3325,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z955,Z3968,Z955,Z955⟩,Z1570,Z2418⟩,⟨⟨Z431,Z3564,Z431,Z431⟩,⟨(R u7 Z1127 7),Z4037,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1743 u100 100),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z616,Z3759,Z616,Z616⟩,⟨Z1356,(R Z4106 u100 100),Z1356,Z1356⟩,(R u71 Z1994 71),Z2796⟩,⟨⟨Z789,Z3901,Z789,Z789⟩,(R Z1475 u89 89),Z2278,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3382,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,Z3986,Z1000,Z1000⟩,Z1609,(R Z2483 u108 108)⟩,⟨⟨Z472,Z3595,Z472,Z472⟩,⟨Z1174,Z4054,Z1174,Z1174⟩,(R u44 Z1814 44),(R Z2672 u56 56)⟩,⟨⟨(R u70 Z667 70),Z3791,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1384,(R Z4124 u107 107),Z1384,Z1384⟩,(R u57 Z2076 57),(R u120 Z2837 120)⟩,⟨⟨Z849,Z3918,Z849,Z849⟩,Z1499,Z2335,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3276,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z894,Z3940,Z894,Z894⟩,Z1530,Z2368⟩,⟨⟨(R u71 Z311 71),Z3467,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z4006,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1637,(R Z2562 u58 58)⟩,⟨⟨(R u44 Z531 44),Z3661,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 Z1234 57),Z4076,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1912 6),Z2713⟩,⟨⟨(R u71 Z714 71),Z3854,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1409,Z4147,Z1409,Z1409⟩,(R (R Z2169 u108 108) u122 122),(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3306,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z929,(R Z3956 u100 100),Z929,Z929⟩,Z1550,Z2392⟩,⟨⟨(R u1 Z377 1),Z3512,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1100 70),Z4024,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1699,Z2595⟩,⟨⟨Z586,Z3732,Z586,Z586⟩,⟨(R (R Z1319 u89 89) u122 122),Z4093,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1967 7),(R Z2776 u56 56)⟩,⟨⟨Z760,Z3879,Z760,Z760⟩,Z1426,(R u44 Z2235 44),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z163,Z3333,Z163,Z163⟩,⟨Z974,Z3974,Z974,Z974⟩,Z1578,Z2435⟩,⟨⟨Z442,Z3570,Z442,Z442⟩,⟨(R u71 Z1142 71),Z4041,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1751,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z628 u69 69),Z3769,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4111 u100 100),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z2003 71),Z2817⟩,⟨⟨(R u1 Z802 1),Z3906,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1484,Z2287,Z3158⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3388,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z3990,Z1004,Z1004⟩,Z1613,(R Z2487 u108 108)⟩,⟨⟨Z480,Z3610,Z480,Z480⟩,⟨(R u120 Z1193 120),Z4058,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1860,(R u120 Z2678 120)⟩,⟨⟨(R u70 Z674 70),Z3803,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1388,(R Z4129 u107 107),Z1388,Z1388⟩,(R u57 Z2083 57),(R u120 Z2841 120)⟩,⟨⟨Z858,Z3922,Z858,Z858⟩,Z1509,Z2341,Z3220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3289 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3944,Z898,Z898⟩,Z1534,Z2374⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3477,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z4012,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),(R Z2567 u58 58)⟩,⟨⟨Z555,Z3684,Z555,Z555⟩,⟨Z1275,(R Z4080 u107 107),Z1275,Z1275⟩,(R u6 Z1924 6),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z726 71),Z3861,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1413,Z4152,Z1413,Z1413⟩,(R Z2196 u59 59),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z3310 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z937,(R Z3960 u107 107),Z937,Z937⟩,Z1561,Z2398⟩,⟨⟨(R u1 Z386 1),Z3521,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1110,Z4029,Z1110,Z1110⟩,Z1710,(R Z2615 u59 59)⟩,⟨⟨Z596,Z3739,Z596,Z596⟩,⟨Z1330,Z4097,Z1330,Z1330⟩,(R u7 Z1974 7),(R u120 Z2781 120)⟩,⟨⟨Z772,Z3883,Z772,Z772⟩,Z1431,(R u44 Z2239 44),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3341,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,Z3978,Z978,Z978⟩,Z1583,Z2459⟩,⟨⟨Z454,Z3577,Z454,Z454⟩,⟨(R u71 Z1150 71),Z4046,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1763,Z2651⟩,⟨⟨(R u6 Z642 6),Z3778,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1376,Z4115,Z1376,Z1376⟩,(R Z2034 u56 56),Z2821⟩,⟨⟨(R u1 Z811 1),Z3910,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,(R Z2301 u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3412,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1025 u5 5),Z3994,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1618,(R u57 Z2497 57)⟩,⟨⟨Z493,Z3616,Z493,Z493⟩,⟨Z1200,Z4063,Z1200,Z1200⟩,(R Z1874 u5 5),(R u120 Z2686 120)⟩,⟨⟨Z682,Z3816,Z682,Z682⟩,⟨Z1392,Z4133,Z1392,Z1392⟩,Z2122,(R u120 Z2887 120)⟩,⟨⟨Z868,Z3926,Z868,Z868⟩,Z1513,Z2348,(R (R Z3234 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z3298 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z3948,Z905,Z905⟩,Z1540,Z2381⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3495,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1076 6),Z4016,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1659 1),Z2586⟩,⟨⟨Z574,Z3708,Z574,Z574⟩,⟨(R Z1293 u58 58),Z4084,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1944 70),Z2753⟩,⟨⟨(R u71 Z732 71),Z3866,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1417,Z4157,Z1417,Z1417⟩,(R u44 Z2227 44),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3319,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z947,Z3964,Z947,Z947⟩,Z1565,Z2410⟩,⟨⟨(R u65 Z405 65),Z3546,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),Z4033,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1727,(R Z2620 u59 59)⟩,⟨⟨Z607,Z3749,Z607,Z607⟩,⟨(R Z1346 u59 59),(R Z4102 u100 100),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1979,(R u120 Z2791 120)⟩,⟨⟨Z781,Z3888,Z781,Z781⟩,(R Z1452 u61 61),(R u44 Z2243 44),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3375,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z987,Z3982,Z987,Z987⟩,Z1587,Z2471⟩,⟨⟨Z463,Z3585,Z463,Z463⟩,⟨(R u71 Z1156 71),Z4050,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1796 u100 100) u107 107),Z2661⟩,⟨⟨(R u6 Z651 6),Z3784,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1380,Z4120,Z1380,Z1380⟩,(R u57 Z2067 57),(R u120 Z2833 120)⟩,⟨⟨(R u65 Z830 65),Z3914,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1493,Z2329,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3418,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1037,Z3998,Z1037,Z1037⟩,Z1625,(R u57 Z2505 57)⟩,⟨⟨Z503,Z3627,Z503,Z503⟩,⟨Z1210,(R Z4067 u107 107),Z1210,Z1210⟩,Z1883,Z2700⟩,⟨⟨(R u7 Z695 7),Z3825,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1400,Z4138,Z1400,Z1400⟩,(R u44 Z2130 44),(R u120 Z2894 120)⟩,⟨⟨Z876,Z3930,Z876,Z876⟩,Z1519,Z2357,(R Z3262 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3270,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z886,Z3937,Z886,Z886⟩,Z1526,Z2362⟩,⟨⟨(R u71 Z308 71),Z3443,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1055 u69 69),Z4003,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1634,Z2545⟩,⟨⟨(R Z526 u107 107),Z3645,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u57 Z1229 57),Z4072,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1902 u69 69),Z2707⟩,⟨⟨(R u7 Z704 7),Z3839,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1406,Z4144,Z1406,Z1406⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3303,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z921,Z3953,Z921,Z921⟩,Z1546,Z2386⟩,⟨⟨(R u1 Z370 1),Z3508,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z4021,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z579 u108 108),Z3719,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1312,(R Z4090 u100 100),Z1312,Z1312⟩,Z1952,Z2762⟩,⟨⟨Z751,Z3876,Z751,Z751⟩,⟨Z1422,Z4166,Z1422,Z1422⟩,(R u44 Z2232 44),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3327,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z964,Z3969,Z964,Z964⟩,Z1571,(R Z2430 u107 107)⟩,⟨⟨Z433,Z3566,Z433,Z433⟩,⟨(R u7 Z1129 7),(R Z4038 u107 107),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1744,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z618,Z3762,Z618,Z618⟩,⟨Z1365,(R Z4107 u100 100),Z1365,Z1365⟩,(R u71 Z1997 71),Z2797⟩,⟨⟨Z792,Z3903,Z792,Z792⟩,Z1481,Z2280,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3384,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1001,Z3987,Z1001,Z1001⟩,Z1610,(R Z2484 u108 108)⟩,⟨⟨Z474,Z3596,Z474,Z474⟩,⟨(R Z1186 u56 56),Z4055,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1822,(R u120 Z2674 120)⟩,⟨⟨(R u70 Z668 70),Z3792,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1385,(R Z4125 u107 107),Z1385,Z1385⟩,(R u57 Z2078 57),(R u120 Z2838 120)⟩,⟨⟨Z850,(R Z3919 u107 107),Z850,Z850⟩,Z1500,Z2336,Z3204⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3277,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z895,Z3941,Z895,Z895⟩,Z1531,Z2369⟩,⟨⟨(R u71 Z312 71),Z3469,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4009,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1638,(R Z2563 u58 58)⟩,⟨⟨(R u44 Z540 44),Z3663,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1235 57),Z4077,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1914 6),Z2716⟩,⟨⟨(R u71 Z717 71),Z3858,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1410,Z4148,Z1410,Z1410⟩,(R u44 Z2179 44),(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z3307 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z3957,Z931,Z931⟩,Z1552,Z2394⟩,⟨⟨(R u1 Z379 1),Z3515,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1102 70),Z4025,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1701,Z2601⟩,⟨⟨Z587,Z3733,Z587,Z587⟩,⟨(R (R Z1320 u89 89) u122 122),Z4094,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1968 7),(R Z2777 u56 56)⟩,⟨⟨Z761,Z3880,Z761,Z761⟩,Z1427,(R u44 Z2236 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3335,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z975,Z3975,Z975,Z975⟩,Z1579,(R u44 Z2436 44)⟩,⟨⟨Z443,Z3572,Z443,Z443⟩,⟨(R u71 Z1144 71),Z4042,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1752,Z2647⟩,⟨⟨Z633,Z3771,Z633,Z633⟩,⟨(R Z1373 u123 123),(R Z4112 u100 100),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z2004 71),Z2818⟩,⟨⟨(R u1 Z804 1),Z3907,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1485,(R Z2297 u61 61),Z3172⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3390,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1013,(R Z3991 u100 100),Z1013,Z1013⟩,Z1614,(R u57 Z2490 57)⟩,⟨⟨Z481,Z3613,Z481,Z481⟩,⟨Z1194,Z4060,Z1194,Z1194⟩,Z1864,(R u120 Z2680 120)⟩,⟨⟨(R u70 Z676 70),Z3805,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1389,(R Z4130 u107 107),Z1389,Z1389⟩,Z2086,Z2849⟩,⟨⟨Z860,Z3923,Z860,Z860⟩,Z1510,Z2343,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z3295 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,Z3945,Z900,Z900⟩,Z1535,Z2377⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3483,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z4013,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1647 1),Z2579⟩,⟨⟨Z556,Z3689,Z556,Z556⟩,⟨Z1277,Z4081,Z1277,Z1277⟩,(R u6 Z1925 6),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3862,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1414,Z4153,Z1414,Z1414⟩,(R u44 Z2224 44),(R u120 Z2910 120)⟩⟩,⟨⟨⟨Z88,Z3313,Z88,Z88⟩,⟨Z939,Z3961,Z939,Z939⟩,Z1562,Z2399⟩,⟨⟨Z391,Z3522,Z391,Z391⟩,⟨(R u7 Z1113 7),Z4030,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1715,(R Z2616 u59 59)⟩,⟨⟨Z599,Z3741,Z599,Z599⟩,⟨Z1336,Z4099,Z1336,Z1336⟩,(R u7 Z1976 7),(R u120 Z2782 120)⟩,⟨⟨Z775,Z3884,Z775,Z775⟩,Z1442,(R u44 Z2240 44),(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3352,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z982,Z3979,Z982,Z982⟩,Z1584,Z2463⟩,⟨⟨Z457,Z3579,Z457,Z457⟩,⟨(R u71 Z1152 71),Z4047,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1769,Z2655⟩,⟨⟨(R u6 Z644 6),Z3780,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1377,Z4116,Z1377,Z1377⟩,(R u120 Z2045 120),Z2823⟩,⟨⟨Z814,Z3911,Z814,Z814⟩,Z1490,(R Z2302 u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3413,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1027 u5 5),(R Z3995 u107 107),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1620,(R u57 Z2499 57)⟩,⟨⟨Z495,Z3619,Z495,Z495⟩,⟨(R u120 Z1202 120),Z4064,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1875 u5 5),Z2688⟩,⟨⟨Z686,Z3817,Z686,Z686⟩,⟨Z1393,Z4134,Z1393,Z1393⟩,Z2124,(R u120 Z2888 120)⟩,⟨⟨Z870,Z3927,Z870,Z870⟩,Z1516,Z2351,(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z3299 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z3949,Z907,Z907⟩,Z1541,Z2382⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3498,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1077 6),Z4017,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1661,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z575 u108 108),Z3710,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1294 u58 58),Z4085,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1947 70),Z2758⟩,⟨⟨Z735,Z3868,Z735,Z735⟩,⟨Z1418,Z4159,Z1418,Z1418⟩,(R u44 Z2228 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3320,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z949,Z3965,Z949,Z949⟩,Z1566,Z2411⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3548,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1122 7),Z4034,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1736,Z2626⟩,⟨⟨Z610,Z3754,Z610,Z610⟩,⟨(R Z1347 u59 59),(R (R Z4103 u100 100) u107 107),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1988 71),(R u120 Z2792 120)⟩,⟨⟨Z784,Z3889,Z784,Z784⟩,(R Z1453 u61 61),(R u44 Z2245 44),(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3376,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z995,Z3983,Z995,Z995⟩,Z1594,Z2475⟩,⟨⟨Z466,Z3589,Z466,Z466⟩,⟨Z1158,(R Z4051 u100 100),Z1158,Z1158⟩,(R (R Z1797 u100 100) u107 107),Z2662⟩,⟨⟨(R u6 Z653 6),Z3786,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1381,Z4121,Z1381,Z1381⟩,(R u57 Z2070 57),(R u120 Z2834 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3915 u100 100),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1494,Z2330,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3425,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z3999,Z1045,Z1045⟩,Z1626,(R u57 Z2506 57)⟩,⟨⟨Z506,Z3632,Z506,Z506⟩,⟨(R u57 Z1220 57),Z4068,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1884,Z2701⟩,⟨⟨(R u7 Z697 7),Z3830,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1402,Z4139,Z1402,Z1402⟩,(R Z2142 u58 58),(R u120 Z2895 120)⟩,⟨⟨Z878,Z3933,Z878,Z878⟩,Z1520,Z2358,Z3264⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455142 ok2455142)
