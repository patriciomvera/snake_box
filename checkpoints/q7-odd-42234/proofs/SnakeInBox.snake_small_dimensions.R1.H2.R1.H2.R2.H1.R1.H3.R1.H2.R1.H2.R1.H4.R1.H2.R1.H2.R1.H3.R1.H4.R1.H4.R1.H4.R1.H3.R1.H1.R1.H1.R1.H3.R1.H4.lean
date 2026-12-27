import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2458864 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162371) (lf 155653) (lf 155653)) (node (lf 96218610196643) (lf 14630920282) (lf 96218610196643) (lf 96218610196643)) (lf 35738356162593) (lf 139103053766869)) (node (node (lf 9961593105864873607174) (lf 3375413) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (lf 127008023044291) (lf 7181459523)) (node (node (lf 6715326495144419672198) (lf 3506533) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437260579666835849238) (lf 136354072559706) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040730831) (lf 136905372803273)) (node (node (lf 12819112095) (lf 15704342533) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 53332287348761) (lf 1085498367650955440))) (node (node (node (lf 73733) (lf 3293449) (lf 73733) (lf 73733)) (node (lf 31338833174537) (lf 98966247473176) (lf 31338833174537) (lf 31338833174537)) (lf 869299194305118368) (lf 9298167940976408625308)) (node (node (lf 1319057) (lf 3277117) (lf 1319057) (lf 1319057)) (node (lf 16040583343) (lf 126456320278586) (lf 16040583343) (lf 16040583343)) (lf 128107668906183) (lf 13208364209916567371814)) (node (node (lf 88520954929289) (lf 3506547) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339772715033) (lf 138553901154406) (lf 31339772715033) (lf 31339772715033)) (lf 123709085556937) (lf 15772237994)) (node (node (lf 123708011454623) (lf 12080701492) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311925) (lf 136903762043093) (lf 2072789))) (node (node (node (lf 1630343) (lf 3211543) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123400) (lf 100066832859176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042021443) (lf 15101321375)) (node (node (lf 29139004465171) (lf 3408201) (lf 29139004465171) (lf 29139004465171)) (node (lf 8855234388183685070992) (lf 116561655005256) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12175328513094859710530) (lf 57731273498665)) (node (node (lf 50031738707987) (lf 1089543) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297269) (lf 1744981) (lf 62129856929895)) (node (node (lf 11476983971) (lf 15033491552) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697964) (lf 136903761928345) (lf 8389615675))) (node (node (node (lf 9887797121271134814212) (lf 3227941) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 837765199746654370) (lf 105565196386356) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687899719) (lf 123710025179297)) (node (node (lf 47830433718291) (lf 3408215) (lf 47830433718291) (lf 47830433718291)) (node (lf 11363446580124630417428) (lf 131955623329876) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432139) (lf 132506789404901)) (node (node (lf 12684861595) (lf 12885426181) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 12617969311018801217558) (lf 131407411994799)) (node (node (lf 125906229469349) (lf 11275477032) (lf 125906229469349) (lf 125906229469349)) (lf 12953575611) (lf 53332555817045) (lf 15973728446)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227907) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338443943) (lf 15302008932) (lf 127005338443943) (lf 127005338443943)) (lf 4362575905) (lf 123709890928845)) (node (node (lf 1302663) (lf 3506485) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 126456051843126) (lf 3154468903) (lf 3154468903)) (lf 8486466157489704943750) (lf 6778806309)) (node (node (lf 1253401) (lf 3457383) (lf 1253401) (lf 1253401)) (node (lf 104465954168982) (lf 128657893703776) (lf 104465954168982) (lf 104465954168982)) (lf 14966972615) (lf 9150666052579048063176)) (node (node (lf 14966579355) (lf 16643981317) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 53332287332425) (lf 1007715))) (node (node (node (lf 1122437) (lf 3260685) (lf 1122437) (lf 1122437)) (node (lf 89464347790445215167578120) (lf 109961363914776) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 4765294659) (lf 53332690001999)) (node (node (lf 1812111379) (lf 3375425) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446953) (lf 138550948364346) (lf 62126769446953) (lf 62126769446953)) (lf 128107668971721) (lf 131407277777063)) (node (node (lf 119307817394325) (lf 3187075) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737953542169) (lf 136355548954736) (lf 35737953542169) (lf 35737953542169)) (lf 8265082710607389065360) (lf 8389484645)) (node (node (lf 123708011454617) (lf 12483354682) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187757) (lf 123709622509721) (lf 1745077))) (node (node (node (lf 79791760533807327459983364) (lf 3408153) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 116559507521576) (lf 58827831877675) (lf 58827831877675)) (lf 112713432342723) (lf 14967038159)) (node (node (lf 46732801155093) (lf 3244363) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187619) (lf 125357748158536) (lf 3557187619) (lf 3557187619)) (lf 129206375243971) (lf 66527500755017)) (node (node (lf 120409073885339) (lf 1089553) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 12544182333624451366932) (lf 61030076833839)) (node (node (lf 55528088969251) (lf 15436144742) (lf 55528088969251) (lf 55528088969251)) (lf 1564735) (lf 1794139) (lf 2072701))) (node (node (node (lf 1286277) (lf 3227943) (lf 1286277) (lf 1286277)) (node (lf 368683) (lf 119858847760436) (lf 368683) (lf 368683)) (lf 56630687948871) (lf 8302034753247350751392)) (node (node (lf 47832447049751) (lf 3359067) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058197) (lf 123159664394326) (lf 12685058197) (lf 12685058197)) (lf 14832771277) (lf 136905372803303)) (node (node (lf 14832378013) (lf 14227767301) (lf 14832378013) (lf 14832378013)) (lf 34638710399003) (lf 122060287959238) (lf 16040911023)) (node (node (lf 1368103) (lf 12215001142) (lf 1368103) (lf 1368103)) (lf 12953575599) (lf 68725718605909) (lf 8389599297)))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 15704662122) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421873) (lf 139103322218653)) (node (node (lf 1695903) (lf 3424567) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 138550679928886) (lf 11879702695) (lf 11879702695)) (lf 99135164195684672269221896) (lf 13134550210374361710628)) (node (node (lf 84628054144109948558278664) (lf 3244397) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1515577) (lf 126459138850916) (lf 1515577) (lf 1515577)) (lf 1712209) (lf 7449960523)) (node (node (lf 8191210140627843104918) (lf 139271) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026805) (lf 48933972287513) (lf 811059))) (node (node (node (lf 1105927) (lf 3244303) (lf 1105927) (lf 1105927)) (node (lf 101716705222823) (lf 123155503644696) (lf 101716705222823) (lf 101716705222823)) (lf 13356277955) (lf 123710025195735)) (node (node (lf 82814444134824463330082835) (lf 3195205) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106114751783081) (lf 119859653066816) (lf 106114751783081) (lf 106114751783081)) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 7969714099905612644488) (lf 3178881) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119897) (lf 6107603027) (lf 8389484589)) (node (node (lf 1335331) (lf 13422878792) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 123709622493385) (lf 8120901689))) (node (node (node (lf 7379382255801213173892) (lf 3162395) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736874783114616866) (lf 125355600674856) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377215173) (lf 6510338141)) (node (node (lf 99516071190675) (lf 3342673) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691405331) (lf 136352864600136) (lf 3691405331) (lf 3691405331)) (lf 129207314800843) (lf 62129454227529)) (node (node (lf 981871590655615122) (lf 11274616837) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703129) (lf 14832804037) (lf 132507192090799)) (node (node (lf 55528894308389) (lf 16107233392) (lf 55528894308389) (lf 55528894308389)) (lf 35738356211759) (lf 104576584816600607743361050) (lf 8389369917))) (node (node (node (lf 1679533) (lf 3457321) (lf 1679533) (lf 1679533)) (node (lf 368677) (lf 128654940913716) (lf 368677) (lf 368677)) (lf 113812943986883) (lf 1013430876934635680)) (node (node (lf 87421443301523) (lf 3342685) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638441930775) (lf 131955757547606) (lf 34638441930775) (lf 34638441930775)) (lf 5436465223) (lf 136904835915945)) (node (node (lf 8117414157133615939732) (lf 14630469637) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 32439015923739) (lf 122060220711062) (lf 7584210993)) (node (node (lf 56628540153895) (lf 12886089792) (lf 56628540153895) (lf 56628540153895)) (lf 12819325111) (lf 53332555767837) (lf 8121098337)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 16644186232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115557171377) (lf 8265136760400524181660)) (node (node (lf 270353) (lf 3359035) (lf 270353) (lf 270353)) (node (lf 12819226795) (lf 117660227125306) (lf 12819226795) (lf 12819226795)) (lf 114912455614661) (lf 57731273482279)) (node (node (lf 84628054252200188107194376) (lf 3359091) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 66524279136309) (lf 138553766936676) (lf 66524279136309) (lf 66524279136309)) (lf 114912858317001) (lf 131407411765419)) (node (node (lf 87046201075363972919820304) (lf 10201653272) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 33539064504365) (lf 66526963769369) (lf 2040037))) (node (node (node (lf 581639) (lf 3178773) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 131951596797976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 123710025162959)) (node (node (lf 84672462880915) (lf 3211591) (lf 84672462880915) (lf 84672462880915)) (node (lf 132503030833321) (lf 128655746220096) (lf 132503030833321) (lf 132503030833321)) (lf 58829979623499) (lf 1908841)) (node (node (lf 7969822190145161560200) (lf 3309953) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279021593) (lf 5839151171) (lf 8389435469)) (node (node (lf 6644129827) (lf 14362402902) (lf 6644129827) (lf 6644129827)) (lf 139101174472885) (lf 136903762026649) (lf 16711884985))) (node (node (node (lf 630801) (lf 3211553) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 136350717116456) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 106389051217826615441096736)) (node (node (lf 117110136316053) (lf 3473749) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579221) (lf 123159530176596) (lf 31339638579221) (lf 31339638579221)) (lf 5167996997) (lf 57731139051561)) (node (node (lf 4093878293) (lf 12214255621) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 48934106488855) (lf 16175194319)) (node (node (lf 125905424130211) (lf 16912539772) (lf 125905424130211) (lf 125905424130211)) (lf 11732417495893935505438) (lf 122060556427418) (lf 1949918))) (node (node (node (lf 647185) (lf 3195179) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 102266795671606) (lf 11879686309) (lf 11879686309)) (lf 127007486189767) (lf 6778806307)) (node (node (lf 118208171548823) (lf 3514795) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307581975) (lf 125358956118106) (lf 34638307581975) (lf 34638307581975)) (lf 7449862223) (lf 132506789388457)) (node (node (lf 6375596059) (lf 15301640197) (lf 6375596059) (lf 6375596059)) (lf 94905178115550791936065562) (lf 66526426882133) (lf 132507192074417)) (node (node (lf 56628540203047) (lf 14228267092) (lf 56628540203047) (lf 56628540203047)) (lf 12819292319) (lf 123709890977997) (lf 1729450434685173824))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 100616656707747) (lf 15033171985) (lf 100616656707747) (lf 100616656707747)) (lf 4362592305) (lf 121510733455517)) (node (node (lf 1302673) (lf 3391797) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 119858981978166) (lf 3288719403) (lf 3288719403)) (lf 127008023109831) (lf 7181459491)) (node (node (lf 7895918115861830975622) (lf 3539301) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437260579116744491030) (lf 138553095848026) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 13893198023) (lf 136905372803241)) (node (node (lf 14966595743) (lf 15704563818) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 66526426882121) (lf 132507124760752))) (node (node (node (lf 172037) (lf 3178765) (lf 172037) (lf 172037)) (node (lf 57727112224777) (lf 100065759117336) (lf 57727112224777) (lf 57727112224777)) (lf 869299194305052832) (lf 1826911)) (node (node (lf 1450129) (lf 3162431) (lf 1450129) (lf 1450129)) (node (lf 8781505959783715651750) (lf 128655343566906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147913) (lf 13208337187768711561254)) (node (node (lf 101715631349911) (lf 3539315) (lf 101715631349911) (lf 101715631349911)) (node (lf 66524279136297) (lf 131957099724906) (lf 66524279136297) (lf 66524279136297)) (lf 132505178579145) (lf 130857655943338)) (node (node (lf 106113677893785) (lf 12214255623) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810909) (lf 119311441764505) (lf 2072757))) (node (node (node (lf 1122313) (lf 3227927) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 102265856147496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042054213) (lf 14967070935)) (node (node (lf 46732801122323) (lf 3457353) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855301943827497320592) (lf 117661166649416) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410416455883) (lf 66528037642343)) (node (node (lf 10404224882845128286226) (lf 1106053) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288719529) (lf 48933972254741) (lf 62129856897103)) (node (node (lf 93469629776035) (lf 15301640199) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401697948) (lf 9150593986187843240136) (lf 8255266907))) (node (node (node (lf 1286289) (lf 3260709) (lf 1286289) (lf 1286289)) (node (lf 1053937981860438178) (lf 109963242962996) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47834057990211) (lf 123710025113761)) (node (node (lf 47830836387863) (lf 3473751) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363464594523139899412) (lf 136353669906516) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13758980293) (lf 136904835916005)) (node (node (lf 14832345243) (lf 12885991488) (lf 14832345243) (lf 14832345243)) (lf 9150449853405433594024) (lf 12617996333166656798742) (lf 16040943823)) (node (node (lf 6641602578041397330052) (lf 12080021521) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691372719) (lf 68725987057755) (lf 15973728446)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 15435874321) (lf 127005875314855) (lf 127005875314855)) (lf 4362477601) (lf 139103322218709)) (node (node (lf 1433735) (lf 3522869) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 128655075131446) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 7047258181)) (node (node (lf 31338296188951) (lf 3506535) (lf 31338296188951) (lf 31338296188951)) (node (lf 101167352037526) (lf 131956428636256) (lf 101167352037526) (lf 101167352037526)) (lf 16040714439) (lf 9150666052579048063144)) (node (node (lf 12819095703) (lf 16644087928) (lf 12819095703) (lf 12819095703)) (lf 103366643761306) (lf 66526963769429) (lf 1007699))) (node (node (node (lf 1220741) (lf 3326221) (lf 1220741) (lf 1220741)) (node (lf 89464347826474012186542088) (lf 116558433779736) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5033730115) (lf 53332690001951)) (node (node (lf 3422724115) (lf 3408193) (lf 3422724115) (lf 3422724115)) (node (lf 91882494649641645491191824) (lf 109964048269376) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8560262142083443769540) (lf 131407143297191)) (node (node (lf 101715631349897) (lf 3219847) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524816023605) (lf 138554572243056) (lf 66524816023605) (lf 66524816023605)) (lf 8855378520966094717072) (lf 7181475917)) (node (node (lf 7084274890716363292816) (lf 12885426183) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187741) (lf 136903762043081) (lf 1135043460841767092))) (node (node (node (lf 79791760605864921497911300) (lf 3473689) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 117659019165736) (lf 58827831894059) (lf 58827831894059)) (lf 117111478853827) (lf 14967038111)) (node (node (lf 46732801187861) (lf 3260747) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 126457259802696) (lf 3557187603) (lf 3557187603)) (lf 129207314784459) (lf 66527500754985)) (node (node (lf 120409073901723) (lf 1187973) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297257) (lf 12544200348022960848916) (lf 132507192090855)) (node (node (lf 55528894275619) (lf 15704342535) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244535) (lf 67626341195803) (lf 1024123))) (node (node (node (lf 1417349) (lf 3260711) (lf 1417349) (lf 1417349)) (node (lf 3288703013) (lf 123157382692916) (lf 3288703013) (lf 3288703013)) (lf 98530627489893313900199942) (lf 1013431976714764448)) (node (node (lf 84022336846697872777953286) (lf 3391835) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148056213) (lf 125358687682646) (lf 12148056213) (lf 12148056213)) (lf 14832738501) (lf 132506789404873)) (node (node (lf 12684861589) (lf 14228168788) (lf 12684861589) (lf 12684861589)) (lf 33539064487963) (lf 122060287959190) (lf 8855513644349823500462)) (node (node (lf 56627600613411) (lf 12482723857) (lf 56627600613411) (lf 56627600613411)) (lf 12953575583) (lf 51133398294557) (lf 8389533793)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 16107044881) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691421857) (lf 139103053717709)) (node (node (lf 1695919) (lf 3473719) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 105565599039546) (lf 12819243183) (lf 12819243183)) (lf 99135754527523827993837576) (lf 127558718357668)) (node (node (lf 84628054252200188107210772) (lf 3342701) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35737953558581) (lf 128658162139236) (lf 35737953558581) (lf 35737953558581)) (lf 62128917192777) (lf 7449960491)) (node (node (lf 1318945) (lf 1105937) (lf 1318945) (lf 1318945)) (lf 35738222026797) (lf 66526426865689) (lf 679987))) (node (node (node (lf 73735) (lf 3260687) (lf 73735) (lf 73735)) (node (lf 128105521160359) (lf 125354526933016) (lf 128105521160359) (lf 128105521160359)) (lf 13624713411) (lf 123710025195727)) (node (node (lf 10134659219) (lf 3227973) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849705) (lf 123158187999296) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443769480) (lf 127558852591782)) (node (node (lf 7969822190145161576596) (lf 3211649) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953443865) (lf 5704933443) (lf 8389533797)) (node (node (lf 2885984291) (lf 14227767303) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 136904298930389) (lf 66527433523256))) (node (node (node (lf 7379454313395251101828) (lf 3195163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082665643) (lf 126455112319016) (lf 102816082665643) (lf 102816082665643)) (lf 125908377247941) (lf 6510338137)) (node (node (lf 117108257235091) (lf 3375445) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959840803) (lf 138551887888456) (lf 3959840803) (lf 3959840803)) (lf 129207314768067) (lf 62129454227497)) (node (node (lf 1286173) (lf 11275378728) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 121510330671253) (lf 16175194343)) (node (node (lf 55528894341157) (lf 16643981319) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211743) (lf 122610379350219) (lf 16980353213))) (node (node (node (lf 918828892453732484) (lf 3506473) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879686315) (lf 131953475846196) (lf 11879686315) (lf 11879686315)) (lf 118210990497987) (lf 6913040483)) (node (node (lf 100615582834835) (lf 3318163) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772698647) (lf 136353804124246) (lf 31339772698647) (lf 31339772698647)) (lf 6376005711) (lf 128108608430249)) (node (node (lf 1302559) (lf 14630821978) (lf 1302559) (lf 1302559)) (lf 67623924883483) (lf 1777753) (lf 7584211025)) (node (node (lf 30239724199971) (lf 13422362641) (lf 30239724199971) (lf 30239724199971)) (lf 12819325103) (lf 68725718556701) (lf 8121098305)))) (node (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 16912449553) (lf 1384489) (lf 1384489)) (lf 106115557105825) (lf 9298167940976811344028)) (node (node (lf 401425) (lf 3391803) (lf 401425) (lf 401425)) (node (lf 16040452267) (lf 119859250413626) (lf 16040452267) (lf 16040452267)) (lf 128106595147973) (lf 61029942616103)) (node (node (lf 88520954929301) (lf 3391859) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737953558569) (lf 128658296356966) (lf 35737953558569) (lf 35737953558569)) (lf 123709085573321) (lf 15973834954)) (node (node (lf 88521357631641) (lf 11274616839) (lf 88521357631641) (lf 88521357631641)) (lf 33539064504349) (lf 66526426767385) (lf 2040021))) (node (node (node (lf 1122439) (lf 3227925) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 136349643374616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734143692867) (lf 15101321431)) (node (node (lf 1220629) (lf 3227975) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 131954281152576) (lf 132504104607917) (lf 132504104607917)) (lf 58829979639883) (lf 62129454243941)) (node (node (lf 1269787) (lf 3342721) (lf 1269787) (lf 1269787)) (lf 106115288719541) (lf 5839151123) (lf 8389435437)) (node (node (lf 87650737709102135901454371) (lf 14630469639) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472877) (lf 136904298930377) (lf 136904768684216))) (node (node (node (lf 237573) (lf 3277089) (lf 237573) (lf 237573)) (node (lf 129204361715875) (lf 138549740404776) (lf 129204361715875) (lf 129204361715875)) (lf 47833655337027) (lf 123710025212121)) (node (node (lf 7822230220957683957892) (lf 3490133) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93089501971846011145191444) (lf 125358553464916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 630859) (lf 66528037642313)) (node (node (lf 6241361941) (lf 12214902838) (lf 6241361941) (lf 6241361941)) (lf 106115288604825) (lf 12617996333166656897094) (lf 16175194287)) (node (node (lf 99517413499043) (lf 10200743953) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405495) (lf 120960977551514) (lf 1949886))) (node (node (node (lf 253959) (lf 3260715) (lf 253959) (lf 253959)) (node (lf 12685025453) (lf 105565330604086) (lf 12685025453) (lf 12685025453)) (lf 127008023060679) (lf 7181492323)) (node (node (lf 118209782161559) (lf 3375461) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437260579666835947558) (lf 126458467762266) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027448523) (lf 136904835899593)) (node (node (lf 6375596055) (lf 15301910628) (lf 6375596055) (lf 6375596055)) (lf 94905178124557991190806554) (lf 48934106603545) (lf 132507191877809)) (node (node (lf 88858040197222780681601030) (lf 14362001425) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7084410014100092207262) (lf 139103322218715) (lf 1729450434148171840))))) (node (node (node (node (node (lf 548869) (lf 3195139) (lf 548869) (lf 548869)) (node (lf 127004935774371) (lf 15033573472) (lf 127004935774371) (lf 127004935774371)) (lf 4362592289) (lf 139103053766861)) (node (node (lf 1433745) (lf 3424565) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (lf 7896134315035445444742) (lf 1876069)) (node (node (lf 7896026205551489900678) (lf 3359079) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015642742935) (lf 125359358771296) (lf 105015642742935) (lf 105015642742935)) (lf 14966972619) (lf 132506789159081)) (node (node (lf 10671579287) (lf 16107044869) (lf 10671579287) (lf 10671579287)) (lf 104466222637226) (lf 48934106505241) (lf 1085498367650955440))) (node (node (node (lf 303109) (lf 3195149) (lf 303109) (lf 303109)) (node (lf 89462576903014139050622984) (lf 102264782405656) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 869299194036617376) (lf 53332690034775)) (node (node (lf 1712273) (lf 3244351) (lf 1712273) (lf 1712273)) (node (lf 1450033) (lf 131953878499386) (lf 1450033) (lf 1450033)) (lf 128107132035269) (lf 13208364209916567142438)) (node (node (lf 119307817394327) (lf 3252619) (lf 119307817394327) (lf 119307817394327)) (node (lf 66524279136281) (lf 136355146301546) (lf 66524279136281) (lf 66524279136281)) (lf 132506252353741) (lf 7584178277)) (node (node (lf 123705863938201) (lf 12214919222) (lf 123705863938201) (lf 123705863938201)) (lf 95509714830349899919622172) (lf 123709622509769) (lf 1876181))) (node (node (node (lf 40134926082057) (lf 3277079) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 105564391079976) (lf 1400875) (lf 1400875)) (lf 55531042086981) (lf 14967070927)) (node (node (lf 29139004497941) (lf 3490121) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 119860189937736) (lf 3691421747) (lf 3691421747)) (lf 129206509478091) (lf 62129454243913)) (node (node (lf 10404368998033204142098) (lf 139269) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288719513) (lf 12544200349672429731908) (lf 62129856897071)) (node (node (lf 1351717) (lf 15301927012) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 8265118743802991411352) (lf 8255266875))) (node (node (node (lf 1417361) (lf 3162407) (lf 1417361) (lf 1417361)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (lf 56630151012419) (lf 123709622460577)) (node (node (lf 47832447000599) (lf 3490135) (lf 47832447000599) (lf 47832447000599)) (node (lf 11363464596172608667668) (lf 138552693194836) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738507) (lf 128108608659657)) (node (node (lf 10805813397) (lf 13422362629) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433594008) (lf 12617996332616565440534) (lf 16040943791)) (node (node (lf 8412490009117514285188) (lf 12080783412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691372703) (lf 53332555816989) (lf 8389599345)))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 15436226662) (lf 127005338427555) (lf 127005338427555)) (lf 96716463925156082222497824) (lf 123709890928797)) (node (node (lf 1695879) (lf 3359031) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 131953610063926) (lf 7449468967) (lf 7449468967)) (lf 40136939708425) (lf 7047258149)) (node (node (lf 48930482233367) (lf 3539303) (lf 48930482233367) (lf 48930482233367)) (node (lf 855785096552431766) (lf 136354475212896) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040845519) (lf 9150634525732254580904)) (node (node (lf 14966579351) (lf 16912449541) (lf 14966579351) (lf 14966579351)) (lf 104466155389082) (lf 53332287332377) (lf 1007667))) (node (node (node (lf 1351813) (lf 3162383) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678582280) (lf 117657945423896) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5033746499) (lf 52232909938767)) (node (node (lf 1812127763) (lf 3473729) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 116561118134336) (lf 106114751783085) (lf 106114751783085)) (lf 7969930299079227113608) (lf 130857454854342)) (node (node (lf 119307817394313) (lf 3416479) (lf 119307817394313) (lf 119307817394313)) (node (lf 31339638497305) (lf 138555109113976) (lf 31339638497305) (lf 31339638497305)) (lf 8855446076609906966672) (lf 7181475885)) (node (node (lf 8264866511433774596240) (lf 12886007872) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472891) (lf 119311441666201) (lf 2039929))) (node (node (node (lf 110512261243017) (lf 3490073) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831861283) (lf 119858042454056) (lf 58827831861283) (lf 58827831861283)) (lf 117111747322053) (lf 8265145767599913156766)) (node (node (lf 83417800140907063963435012) (lf 3178833) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 128656283091016) (lf 3959873587) (lf 3959873587)) (lf 120410416439491) (lf 57731273269289)) (node (node (lf 120409073868947) (lf 10200743941) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297241) (lf 12544200349672429617172) (lf 16175194347)) (node (node (lf 29140078370853) (lf 15704580202) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244527) (lf 104576584825608357357961290) (lf 1024093))) (node (node (node (lf 1417373) (lf 3375401) (lf 1417373) (lf 1417373)) (node (lf 401453) (lf 125356405981236) (lf 401453) (lf 401453)) (lf 98531217785703672605851654) (lf 1013431976714698912)) (node (node (lf 84023517438318590189256710) (lf 3440987) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 846777897163456660) (lf 126458199326806) (lf 846777897163456660) (lf 846777897163456660)) (lf 990906280989769924) (lf 132506789404841)) (node (node (lf 14832345237) (lf 14362001413) (lf 14832345237) (lf 14832345237)) (lf 33539064422427) (lf 118761685827734) (lf 1974385)) (node (node (lf 30239724216359) (lf 12483436602) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309487) (lf 53332555767885) (lf 8389533761)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 16107315312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691389089) (lf 139103053717661)) (node (node (lf 927837191354318982) (lf 3506487) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040468655) (lf 109963645616186) (lf 16040468655) (lf 16040468655)) (lf 99135754527527676485877768) (lf 1892455)) (node (node (lf 84628054252196339615170568) (lf 3285391) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772813353) (lf 131956697071716) (lf 31339772813353) (lf 31339772813353)) (lf 101553901283135817486237712) (lf 7181459499)) (node (node (lf 53330676293657) (lf 1187975) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026781) (lf 66526963769417) (lf 1666398938913718322))) (node (node (node (lf 188423) (lf 3326223) (lf 188423) (lf 188423)) (node (lf 128104984289445) (lf 126454038577176) (lf 128104984289445) (lf 128104984289445)) (lf 13624729795) (lf 15101321435)) (node (node (lf 10403094675) (lf 3342661) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607919) (lf 125357211287616) (lf 132504104607919) (lf 132504104607919)) (lf 8560262142083443753096) (lf 1071984270166769830)) (node (node (lf 7969822186296669536392) (lf 3244417) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023593) (lf 5704933395) (lf 7584129101)) (node (node (lf 3422855203) (lf 14228185172) (lf 3422855203) (lf 3422855203)) (lf 106115557138605) (lf 123709622493337) (lf 16712016089))) (node (node (node (lf 237585) (lf 3277083) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 128654135607336) (lf 129204227498147) (lf 129204227498147)) (lf 7822338331541218279556) (lf 6510338081)) (node (node (lf 99516339658901) (lf 3391829) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959840787) (lf 117661971955796) (lf 3959840787) (lf 3959840787)) (lf 981897982156300482) (lf 66527500738633)) (node (node (lf 1946378261) (lf 12080021509) (lf 1946378261) (lf 1946378261)) (lf 101716973658265) (lf 990910679573102740) (lf 132507192058063)) (node (node (lf 88255274378863047984037892) (lf 16644104312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148527) (lf 122610379350171) (lf 16980345020))) (node (node (node (lf 253969) (lf 3522857) (lf 253969) (lf 253969)) (node (lf 11611234469) (lf 136351522422836) (lf 11611234469) (lf 11611234469)) (lf 127007083520195) (lf 7181475939)) (node (node (lf 118207768879251) (lf 3408225) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307680279) (lf 138552827412566) (lf 34638307680279) (lf 34638307680279)) (lf 5302214727) (lf 136905372803301)) (node (node (lf 6375612447) (lf 15033171973) (lf 6375612447) (lf 6375612447)) (lf 94905178124558541550665770) (lf 53332287348821) (lf 7584210993)) (node (node (lf 56628003266595) (lf 13422960712) (lf 56628003266595) (lf 56628003266595)) (lf 12819325087) (lf 105181121531399715726917660) (lf 8120967233)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727112241189) (lf 16912621692) (lf 57727112241189) (lf 57727112241189)) (lf 7121298999747529801888) (lf 9298167940976811278492)) (node (node (lf 663569) (lf 3440955) (lf 663569) (lf 663569)) (node (lf 12819226791) (lf 123157785346106) (lf 12819226791) (lf 12819226791)) (lf 119311039013063) (lf 57731273252903)) (node (node (lf 84122774184073) (lf 3424627) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558553) (lf 131956831289446) (lf 35737953558553) (lf 35737953558553)) (lf 132505178595529) (lf 15973834922)) (node (node (lf 106113677910169) (lf 11275395112) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860085) (lf 123709622509781) (lf 2039989))) (node (node (node (lf 1237127) (lf 3277077) (lf 1237127) (lf 1237127)) (node (lf 8560081976655523119240) (lf 138548666662936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530236715075) (lf 123710025162911)) (node (node (lf 29138736029715) (lf 3342663) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607913) (lf 136352327729216) (lf 132504104607913) (lf 132504104607913)) (lf 58829979607107) (lf 66527500755045)) (node (node (lf 50031738724379) (lf 57349) (lf 50031738724379) (lf 50031738724379)) (lf 101717107974313) (lf 6107586627) (lf 13429734147099646853164)) (node (node (lf 11208532131) (lf 14630838362) (lf 11208532131) (lf 11208532131)) (lf 139101174472861) (lf 123709622395033) (lf 8389615723))) (node (node (node (lf 368645) (lf 3424547) (lf 368645) (lf 368645)) (node (lf 129205167055019) (lf 100067638165556) (lf 129205167055019) (lf 129205167055019)) (lf 56629748359235) (lf 123710025212113)) (node (node (lf 1237015) (lf 3539285) (lf 1237015) (lf 1237015)) (node (lf 11363464596172608782372) (lf 126458065109076) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436448837) (lf 66528037642281)) (node (node (lf 10805813403) (lf 12482723845) (lf 10805813403) (lf 10805813403)) (lf 136902151184553) (lf 103366625961301253300994070) (lf 16040943847)) (node (node (lf 99517413531813) (lf 10201735192) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405487) (lf 122060489179290) (lf 1818814))) (node (node (node (lf 385031) (lf 3178801) (lf 385031) (lf 385031)) (node (lf 12684992677) (lf 109963377180726) (lf 12684992677) (lf 12684992677)) (lf 118211393151171) (lf 6913024067)) (node (node (lf 118209782145171) (lf 3391845) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437260579666835947542) (lf 128657491050586) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027448519) (lf 136904835899561)) (node (node (lf 10805829787) (lf 15435874309) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 53332287348809) (lf 132507124957392)) (node (node (lf 88859811120682653817520134) (lf 14362484822) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1581121) (lf 123709890977949) (lf 1729448235124916288))))) (node (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 100617059377319) (lf 15301640209) (lf 100617059377319) (lf 100617059377319)) (lf 35738221944865) (lf 139103053766813)) (node (node (lf 1695889) (lf 3473717) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 125356540198966) (lf 7449485359) (lf 7449485359)) (lf 8486430125394151096454) (lf 6778806341)) (node (node (lf 7896026205551422750854) (lf 3408231) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 104465954168998) (lf 126458870415456) (lf 104465954168998) (lf 104465954168998)) (lf 16040714443) (lf 136904835670185)) (node (node (lf 12819095707) (lf 16107217008) (lf 12819095707) (lf 12819095707)) (lf 104466222637210) (lf 66526426882073) (lf 132506722107568))) (node (node (node (lf 565253) (lf 3244301) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582308) (lf 105563317338136) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 869298094524989600) (lf 53332690034767)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622121) (lf 136351925076026) (lf 35737416622121) (lf 35737416622121)) (lf 128107668906181) (lf 13208364209366475784230)) (node (node (lf 88520954912905) (lf 3449251) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953542185) (lf 138554169589866) (lf 35737953542185) (lf 35737953542185)) (lf 132506252353737) (lf 8389533803)) (node (node (lf 123708011454621) (lf 12482723847) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187765) (lf 136904298930391) (lf 1876149))) (node (node (node (lf 79790579942186610048679940) (lf 3375385) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 25841543503907) (lf 109962437656616) (lf 25841543503907) (lf 25841543503907)) (lf 97926681079912863791333380) (lf 14967070879)) (node (node (lf 46731190542357) (lf 3195211) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 123158724870216) (lf 3959857203) (lf 3959857203)) (lf 120410282221763) (lf 62129454243881)) (node (node (lf 102815008792731) (lf 1187845) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184567) (lf 12544200349672429731860) (lf 61030076833871)) (node (node (lf 29139809902627) (lf 15435874311) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808193998979228) (lf 9150562459341049888920) (lf 8255135803))) (node (node (node (lf 1679505) (lf 3211559) (lf 1679505) (lf 1679505)) (node (lf 3020251173) (lf 117659824472116) (lf 3020251173) (lf 3020251173)) (lf 56630687883331) (lf 1013431976714764496)) (node (node (lf 47832446984211) (lf 3539287) (lf 47832446984211) (lf 47832446984211)) (node (lf 103915996881045) (lf 119861129461846) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 128108608659625)) (node (node (lf 12684894365) (lf 13422862408) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 122609976533143) (lf 16040911055)) (node (node (lf 8412526040113556504708) (lf 12214255633) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12953575607) (lf 51133398294605) (lf 8389599329)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 15704342545) (lf 127005875298467) (lf 127005875298467)) (lf 106115691421881) (lf 139103322218701)) (node (node (lf 1433759) (lf 3408183) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 136351656640566) (lf 11879702699) (lf 11879702699)) (lf 99135754527527676485877828) (lf 57731139018789)) (node (node (lf 48932092846103) (lf 3359083) (lf 48932092846103) (lf 48932092846103)) (node (lf 104465886920854) (lf 138553498501216) (lf 104465886920854) (lf 104465886920854)) (lf 8781650092566125297862) (lf 1925227)) (node (node (lf 14966841503) (lf 16912523388) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 66526426865737) (lf 811091))) (node (node (node (lf 1613957) (lf 3211535) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678565896) (lf 119856968712216) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6644392003) (lf 52232909938719)) (node (node (lf 3422740499) (lf 3547567) (lf 3422740499) (lf 3422740499)) (node (lf 132503030849709) (lf 117660629778496) (lf 132503030849709) (lf 132503030849709)) (lf 8560226109437932765320) (lf 130857454854310)) (node (node (lf 6789122479188201341064) (lf 3383707) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279119913) (lf 5839167571) (lf 8389484621)) (node (node (lf 8265006124671624773776) (lf 13422362631) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100906021045) (lf 136903762043033) (lf 8121032761))) (node (node (node (lf 6198790635083801870468) (lf 3522841) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994520702001000833058) (lf 123156577386536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840344261) (lf 1843297)) (node (node (lf 83418980732527781374738436) (lf 3211601) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405347) (lf 131954818023496) (lf 3691405347) (lf 3691405347)) (lf 129206509461699) (lf 66528037642341)) (node (node (lf 837756402579759250) (lf 10201636888) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703145) (lf 14832836821) (lf 132507192090831)) (node (node (lf 55528357437477) (lf 16107044871) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244511) (lf 104576584825608357357961242) (lf 1024061))) (node (node (node (lf 1679517) (lf 3408169) (lf 1679517) (lf 1679517)) (node (lf 4094009381) (lf 126455917625396) (lf 4094009381) (lf 4094009381)) (lf 98531217821735768159698950) (lf 1013431976446263456)) (node (node (lf 84023517546408279781031942) (lf 3490139) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 128657222615126) (lf 1499191) (lf 1499191)) (lf 1695823) (lf 136904835915977)) (node (node (lf 14832607389) (lf 14362386518) (lf 14832607389) (lf 14832607389)) (lf 34638576115739) (lf 999917878962077846) (lf 7584211025)) (node (node (lf 56628003282983) (lf 12885426193) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309471) (lf 68725987057749) (lf 8389402689)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 8486322024707362447494) (lf 16643981329) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691323553) (lf 9298167940976811344076)) (node (node (lf 139273) (lf 3522871) (lf 139273) (lf 139273)) (node (lf 11745452199) (lf 116560715481146) (lf 11745452199) (lf 11745452199)) (lf 99135754527527676485861384) (lf 57731273482311)) (node (node (lf 84628054252200188107210760) (lf 3482023) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 31339772813337) (lf 136354743648356) (lf 31339772813337) (lf 31339772813337)) (lf 101553901350691461298487312) (lf 109412288176132714901618730)) (node (node (lf 87045020344130017658339344) (lf 10200743943) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311931) (lf 53332287234073) (lf 2072825))) (node (node (node (lf 319495) (lf 3391763) (lf 319495) (lf 319495)) (node (lf 101716705222793) (lf 128653061865496) (lf 101716705222793) (lf 101716705222793)) (lf 111063963566275) (lf 123710025195679)) (node (node (lf 10403111059) (lf 3162439) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766697) (lf 126456722931776) (lf 106114751766697) (lf 106114751766697)) (lf 1663051) (lf 130857387475110)) (node (node (lf 7969822190145161576584) (lf 3277185) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023577) (lf 6107619411) (lf 7584129069)) (node (node (lf 3422871587) (lf 14362001415) (lf 3422871587) (lf 3422871587)) (lf 106115557138589) (lf 119311307448473) (lf 16712016057))) (node (node (node (lf 368657) (lf 3178785) (lf 368657) (lf 368657)) (node (lf 129205167038635) (lf 131952670539816) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172895966150788) (lf 6510321745)) (node (node (lf 117108525703317) (lf 3424597) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 119860995244116) (lf 1482805) (lf 1482805)) (lf 1053955576194228418) (lf 66527500738601)) (node (node (lf 4093878299) (lf 12080685108) (lf 4093878299) (lf 4093878299)) (lf 136901614280873) (lf 1761367) (lf 132507192058031)) (node (node (lf 99517145063587) (lf 16912449543) (lf 99517145063587) (lf 99517145063587)) (lf 34638576148511) (lf 122060556427466) (lf 16040845503))) (node (node (node (lf 385041) (lf 3162411) (lf 385041) (lf 385041)) (node (lf 12684992683) (lf 138550545711156) (lf 12684992683) (lf 12684992683)) (lf 118211393167559) (lf 6778806339)) (node (node (lf 100615985504407) (lf 3440993) (lf 100615985504407) (lf 100615985504407)) (node (lf 30239992635415) (lf 123159932829786) (lf 30239992635415) (lf 30239992635415)) (lf 6375989319) (lf 132506789388489)) (node (node (lf 2080595991) (lf 15033475168) (lf 2080595991) (lf 2080595991)) (lf 94905178124558541550665754) (lf 48934106603593) (lf 132507192074449)) (node (node (lf 56628540137507) (lf 14227767313) (lf 56628540137507) (lf 56628540137507)) (lf 12819292335) (lf 123709890978005) (lf 7584096321)))) (node (node (node (node (lf 1089541) (lf 3227913) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 92369177608216) (lf 57727649128487) (lf 57727649128487)) (lf 869299194305118384) (lf 9298154428528259072156)) (node (node (lf 1187977) (lf 3522875) (lf 1187977) (lf 1187977)) (node (lf 16040452263) (lf 125356808634426) (lf 16040452263) (lf 16040452263)) (lf 128107132035271) (lf 13208364209916567371846)) (node (node (lf 119307280507029) (lf 3473779) (lf 119307280507029) (lf 119307280507029)) (node (lf 66524816023607) (lf 136354877866086) (lf 66524816023607) (lf 66524816023607)) (lf 132506252353743) (lf 130857655943338)) (node (node (lf 123705863954585) (lf 12080021511) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977629) (lf 119311441764553) (lf 2072805))) (node (node (node (lf 1368199) (lf 3162391) (lf 1368199) (lf 1368199)) (node (lf 8560118005452542083208) (lf 98967321215016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734412128323) (lf 15101321423)) (node (node (lf 46730922074131) (lf 3375433) (lf 46730922074131) (lf 46730922074131)) (node (lf 7084346957107568115856) (lf 138551351017536) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12175256455500821782594) (lf 57731273498697)) (node (node (lf 50031738740763) (lf 1105925) (lf 50031738740763) (lf 50031738740763)) (lf 101717107974297) (lf 6107586579) (lf 1957999)) (node (node (lf 11476967587) (lf 15033171975) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 136904298930329) (lf 8389615707))) (node (node (node (lf 630789) (lf 3522851) (lf 630789) (lf 630789)) (node (lf 129205167022243) (lf 102266661453876) (lf 129205167022243) (lf 129205167022243)) (lf 56630151028807) (lf 123710025212065)) (node (node (lf 30238247673875) (lf 3359063) (lf 30238247673875) (lf 30238247673875)) (node (lf 11363464596172608782356) (lf 128657088397396) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 630853) (lf 66527500509225)) (node (node (lf 10537361557) (lf 12483338298) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 12617996333166656897046) (lf 131407411994831)) (node (node (lf 125905692598437) (lf 11274616849) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405471) (lf 1810525) (lf 15973728446))) (node (node (node (lf 647215) (lf 3326257) (lf 647215) (lf 647215)) (node (lf 846773498580123812) (lf 116560447045686) (lf 846773498580123812) (lf 846773498580123812)) (lf 127007486173379) (lf 6913024035)) (node (node (lf 118209782210711) (lf 3457381) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437233557518980268054) (lf 131956025983066) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14966989007) (lf 128108474212521)) (node (node (lf 10805829783) (lf 15436128358) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 66526963769431) (lf 132507124957360)) (node (node (lf 88859811120685952352403462) (lf 14630469649) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4362592317) (lf 121510733455565) (lf 14167657960940944228416))))))
set_option maxRecDepth 524288 in
private def p2458864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x101c4b08347084d07b64b681e9021a042c0bb8945004e0084002893d05ee07c40f6897d177a26245d4896506da2054460846e86db0094011888305b70b845d7424f9032231210fc1e90512087c16d81f1049e1b0436589790f322622127c95902ee093c1b68371021a042c06e8bbe86e711a42ad84f90d3d0b6e10f81770512093c1b6837103d2043408580dd00b6251401280230006000449e897d06e625640ff886710d221ac403880b101e214c4188845028a0204077862d0a6e2efc35c8bcd13122ecc4aa82db1102207446f8bc8979b1ae436e898517971d4c3574bbf804a008c010822f10de20544418bcc86e725f40f4810d021603944b68373117626245dacba912ca1b645d5c79912f122ee35c86df10f72594439c47b0d650dce4b6897d128a009c0128021000a24f41178873103223141b9896508df2eac249808108de20c4205c92511750dce5d48bca843f05dc144824f06e60db41b881e9021a042c06e805d00b625140018001127a087c43d8145176a25645df896d0a6e102c5e7881d11be24645e88081105e201c43c825117a719ec3ca4bd18a6e18b4234855a979f00940118881179b0b6c4aa8bb317971ecc4c44bc586762e9a205c53712b20a240f48945004a008c001893d12fa07fc43288691006202c41880810c5a102c4c48bb312aa0b6c4408883103a205446f88c1178a1bbc5e4c55b178f11643594bbf92b20a240f480dd00ba251401280230006000449e855701de20fc4208843108a200c403880b101e21e4418886b04a202040ff867b0e8e102c4c48bb312aa0b6c4408883103a205448288c1177e2f165d58964977f16ac2b684590d3d2ed60bb8289043e07a4086810b01ca07c45da8bbf13112f0e29885489783167c2b64bbf843e2ef6086810b0f652eee3a98784977316945dbc63b0cdd2ed64b6897d049e0db41b88945004e00940118021000a24f45d48965176e0204418880b117611bc5da8492976f00940118bab176b230440a888305b62ebe3ce89549757009c0108baa974f0ee4213487b843e0a2402e8945000624f4428885310aa200c403880f105e2104433887b010209445d38baf12a92ece1a0830a975f1e745d74bb1884e0ee44c64baf881626225d6c7a31319102e43e885700ba016c4a2840b03321fc41554ba783d204340858027004a008c01082db1102220c40e8815120a23045d380e503e225b44be87b313122ea44b28bab892613c424b4ba988f61bbc3594ba78006000449e80ef03fe11a433d87470d3d093e02e805b000600040a1824f10aa245443d4ba5858e0e7416e4ba391022e864978904973f110c3484b9d8f8614c43ca47198a160a8404a425384a61f6438c8b090f862bdc4e08a0516fe0fcc12987da97370c4c35d8789055207c40e886a116f7089c482892f10d9094e38c8b090f7a2c3c12987d7138228143e18af716fe0a6c1c283ad15661d6c5bd425384a61c6458487c315ee28144e087dd07622d4628385d687630fd41f9809484a71c6458487bd161e1f0c57b8605140a25dc3038073076227045cd8385070e094c0a58b5097371c6458487c315ee28144e083f507e602545bf87bd161e1e7c5828b990e4a2c2a5ccc7590fb12e5e07480e7169d2e5651880c914d52e4e17d86a1171b224c5b7c91712110e0e1c185dc96a32d4404a4b6d87ea192c3f14719940a2db45b7825712ee2e4c5878719076601cc2728b8c8e332e4c58787d516da2dbc38c825d140a27045ca83f5012a14143ec4b9596da2dbc12b8a0512ee13940398163070d2df64118b7c97272dbc5b6825d04be095c50289c112ee1efc57b84d309a2132c00e809500e62e4c0a683f502de0e1a5c9cb6f16da097412f8a05138225dc3df8af709a62dfc00e8b91829a17625c7c3df070d2e365b68b6f0e3209745c68b0f0faa0df43ed4b8d940a27043df8af716fe1f625c5c81711fd2e260e88a4e970f039417e4b8583e20bea5c1c55f0a8e2dd65ba88de96fb1cdc0304b6f96da2df41c18a0513821c6c5b78b6a96fb27045028b7d070e0fd45b5871a97031f5c1c34b7d96da097450289c107022df458787bf15ee17745bfc6470c8a02525becb6d06fa0eb45598b7716f72c2c3cb87f316192de640a888305bd2dde3a687da96eb20744694b618012074c5b04b738c0a01ca5b6c9c1140a2dcc5b683f507192db650289c116da052c5b9cb6b0e392db65b683850e3a061c50289c1054202545b8c5070e412db657b87bf161e1c84502897706fe05841d88073098a2db45b7c1890fb92db650289c1012a1d9438e4b6b8eca1d8c04a4b69905e2096030880710492d9e3a086a096cb1c945844801900200225b1c00916c30184400892910452d7e494880096bb24bc4464b5b903a1184482869e96b3134432285d696af0e9c1c34b5588f615a25a9c443158d2d463e18af70c8a1f6428385dd07061f725a7c1f703f22d360048081100a24ac4174b4b905e02025a4c73316152d1e219871a968b03ec2b64b4384161aca5a0c32b14f52cfe56e86c315c12cf659e8ae90b2a2b0a59ec57f0b062b1a59dca7d0b062a0259ccb3714f60cac52e4b3786320c7c5304b35966a2c5c58f86bb16512cd659a8b110d862c5259ac6bd0d9e2c72599caeb0afe2c12597cb2f16622b542bf8ad89663162c2bc8ae8965f2b8c57985751619) (ReplayFast.packedGroup 6 0x25d43d986c3097f1b244c28bb712c90a2e36587b280ff01fc4a887b30d721b7436586df130a25f40ffc96508f61d4c356407f8326016c4a2800100fe0b14166895512ba050c428880310ae07fc4be81ed12c206641a783a70fe2302421341ff90d207f635e87b280ff0bec446881d110201fc0fe897d03da258410481fe85130af421341ff928e24fc0ff86490c9602520ffc947127e15c424186ab012a0fac3f041fd8f661ae40c986c30d92017c4c2896512c20af45fc8975004a008c17089550fce0d3c5d8407f8f661ae403f897d10f607b60ca8c0712e901fe3d986b9004a008c36186bd130a25e402f8961057a2f3a02fc6c912ca06544ba85a517b50016086810b01ba07b414580e51752017c002878d0f161ae44ac895103d2009c012802317de255417088811112207440c88df11b615244b4807f0ab6116434e86b312f901fe09d86230b9619544b8886b12e9017e4ac895103d20f241868343080a2582002c0dd03da0a2c072895912a207a444580dd03da0a2c072895912a200140f48bef061e255416383f112b9001606e810b021a07b414580e517521ae44ac895103d205dc06e805b128a00940118003000224f45f7895505c2220440e889911be243c48c800503fa25f443288671006201c42b88530286051429b8bc90c5a18940ff819905120e441ba400582ee251c49f805f00b600140018001127a1a6434d86c30f2a261429b8971028a214c42a8807101e219c46581fb00fe0a0414484bf16fe1c5c3ec874d13012ea64ac895103d21ecc445c98906960c2a435c5f70bb1202e40d888a851707b44a881e9021605dc06e805b0006000449e896d10162ea44ac80ef108221145f78807101e2554429886b028605140fd81fd058e1f1c145828917ee2ed25d4c80b12da07b44a8810d0216037417b8bff17522622604c2bd13092ea635c81e90212251c49f801f181225f45d4805112ca1e644bc86d1130a302c4ba819512c2303e1ae8c0d857a0902605c947127e169c35986af0ad6120c3ab863d01293026013802500461e643cd879d0f2e25e44b48955131a1afc1708965111216ac40c856b11b615342f7863b12e9301e3f98985180b18ec601c7530fb130063ad809497ff25445fb8bfe90f7258424889790daa21ea248c6b9004e009401180210d66116423d89650db6261415e8bc712aa0b84441881511821244288878697ff25f435c81e90d661abc23d89650db61d4c4c24bf78d721b0c35e86c9130a25e44b28bf712c22ff615e8bf912ea1f9c3cf898c97f70eec0394bf98a4e1e1a5fbc193032a25d45dbc5a50a4e2eda405c1ed12a207a4086810b02ee037402d8003000224f4405895901de21044228807101e214c4358143028a07ec3e3828b05122fbc4aa82c70f662ed64c48bcd1102207444c837507222ed44b04bf1925a220c1704bef867a0c2a405c96d03da25440f4810d0216037417b87b31312202c38386fd0e061bc44b28979130a25f43398bf117de25d25fac54917e7206446d4bf1804e00940108513092e230440a88fd0d212fbe2d38027004a008434888fd102a230424984590ad92fb62a48beb91fe245c46c4be985c22f9e46d8be591f222225f1c8c117c324b446a480b97c225f45d489650f3a25540138025004600841708883102a23044054be1804e009401187990f3a25e44aa867305c21a445efcb8b110d2f762ce8bdb8c7615aa5e7c2e112aa2f1e1a781e1047521a63d3897890172f1c24944078c8615c210fc6730d2107b60f4810d0216037401380250046087c0f6880b01ca2564434898917662554203878b0f1a0b84444881911b615245e5c79b12d12ef64ae87c11319101e0f4840712ba23161f8830e880f2ecc4aa8407058e220440e8899176a25841c888c506e92ed61a3830a918b0f2418748698d7207a436e86cb130a2f2c4be41ff928a000c49e808103fe20c4421c92510d1202e0f6821f03d2042c0bb80dd00b62514000893d12da0dc44c4882f12b203bc5d98841108621144aa88071016203c429883110d6050c0a282c7179a1f1c440881d11322314040828b06ea0e745d5c797131923160f483711312000c49e807f03fe22ee3608baa905f07a41b8898903e22ed44be43718d9622ec4be41ed843e07a4086810b02ee03740128023004207b40728959177a26245d9895506e208bc437881511060c2c1a3896108131024172440797662f344aa437192b207a402d89450006000449e828506e223140ff8407010220bc403885309f3050c3e3814486e307a44ac84f9050a2ecc4aa805b128a000c000893d118a07fc2038081105e201c4298143058e0dc45e78bd986ea11be40e8898880f2ecc4aa84ef17b625842038bd912ba0b1c2378bcf0f121e2c40e88df120a0dca5eccbd9061d11be2778bdb12c2101c2008bb312aa0b1c5e7892f08dd231602d800110ce201c4298143028a1f1c4624bdb928e24fc1a3830d07ca0f8c04a4bd9928e24fc1f783ed01292f5e3758bd58ea61ad20f6c21f03d20434085817701ba016c0128021000224f40f6895901de21044038853028605143e387b313122ecc4aa8bcd1106205443788c5045d2f361638bbf804a008c17048c583d22ecc4aa82c706e22f3c40e846f09f30f24200830d068e25821b8c2a503260dc2237c2a5032622641ba8371871e)) (q (ReplayFast.packedGroup 6 0x262202ec8fd10dd016e002817701ba016c000893d12da043417780ef1082201c429814300ba043c43c8b5786620cdc5ab895490f3008c01081191092205444188d5179a255443c8b5792c222ee1f3886490f304ec5ab462d8c920da63b387d883db11ec356410f80ba25b406e81ec80bb016c0bb8001127a043417780ef1082201c4298143000a03744c4805d07920da45e18955021e0a0c188830885070094011802102320b9443d8848821f0374086898900ba0f245e189550002016c0bb893d05de03bc420880710a6050c1b4896d004a008c0108573021e0b94441881510de0be41a5895116fe25f445d822b03d20c3a02ec98900b605dc000893d021a0bbc0778841100e214c0a1800501ba0174141831105ea18b44b042f9928e24fc2b5856d06160c240c7850905ef0a7404a42f586522eba141c02300420464424881511062f345d7405d9312016c0bb8001127a043417780ef1082201c4298145028621e44b6800501ba251c49f8573021e01741a3856b0ada0c2c1848509053a0f9404a405d931225b402e800312c21e744aa8bcd058e0e444408883103a205444c891911560dd4206828304a22dfc4be867b173a30744b4410d92da001406e8959021a258417b83c905e20be417a8bf11312243e4878947127e1fc44c287dd0fb6192c3248c0097e3008c0108bf106db0464424881506d92fc64b0802500461e744aa8c1117e221ba608c573182225942c88bca982300940108c110f761e641ae856d12f2254423d822b0d8225f2608c02500421ae43838c1090f724b444142f7800a0374011802110f607a417982f7182e0464424881511060b6c4c48c290c760dc44b285a50ad530a64ba87e7131a009401182e10f462552248c6c90f650dc63d983710d921b544a8897d092225e24b8c9691117222c4b88c1f8c6215aa16dc02500460b6a60cc527182b1c143c34b7f8ae6307c2b98bdd0ada25d423d8c1490f7001443d8b7f183123f649688fc9833008401181191092205446a8027108e207444682fb0f2615244b482c5183121ee06e810f10f6309e0f68988984b1e844c64c2396ba21b2610c8f910992dfe18b832516fe255260fc9690b1a16444ba89650c76306a60ec1ed0f36262260dc47b0add30663d48954821b25b408680dd182f07b44c48bdb8ae61e6c4b4858d17b625d260ac59712c92146494885096ff1e744c441ed8b2616644b48bdd12e904364ac831d000a008c010811901ba04344c687e90fde07b44c4410d8276212440a88d5021a2d5e01380230fea25d431d8bdd12d2222c2a689710bbe1762487c07f12e904363cb8988821724ac429400582760374085800501ca25640868961121e06461f38947127e06444c687bf0f8225c44ae838d0fba0c3c14b8b7e8323251c49f819112ba1f143e3898112e21f6c3ee876516fd13e602d800109f1243e4b0895903262d5c1f3896112b230544878988982b25d44b08959182a1f9c4c64c15827630544aa8c17058e06444ae4c17928e24fc012802305c2220440e89190fe226143ed87dd0e9a1d4c3ad8b7f130225f44b8867b0a6e1e525abc96112b20f9c5ab8958982b0ee419d8420979f0af421243af875e0e1a086c005021a042c0128023179e26243cb898d0f3a255460a83a105c93056444881911b6304e6048bca982308ac4a84c0b96de1a8a604c02700462f225e7cbcf032a25d400280e512b2251c49f83f707f22ff65fe809497ff1d6428f878297fb18fc5cc87f313092f3e00280dd01ca25640ca8b5712e92f26297854897870d041844bb7902e21c25dac795110224bc48c4b6b8ea61dfa5abc947127e1f743ed863f0c82025414f830e83ff251c49f83e107d20fac4ae80950f8a19244c08b6b0fb106461d687dd17021f6a03fc63b0fb9001600283c912da037403f81ff12c206444ac890f868e0c220c8c3c9021a042c09d80dd05ea06421b7c02700461e6c3cb8969131a17bc2a6419183260094011819112e21e74487895483ff25b406e819503db07b44ba407f800a0f244b6810d0216064c0bb813b01ba016c0128023000224f44c48b5712fa10144b0807f12b203bc432884112aa201c429814306de2ed203fc98902ee037417a81ff13120f240c9813b004a008c03f8955176b0b84444881911b606444b8888b12d22f744ba87f1130a2ec63a987da80ff25840c9834f00fe0f241a7842508420af41dc89850fd626325abc10b021a26241458951080a25844c487b30d721b0c35e86c9130a25e45fe89648323251c49f86430bb217742b881910fc610d4272850316d6135a0ccc6c30f6501fe4b083c9032604ec4a3893f00b62514000893d12ea066442b8803105a21440a183d5010218ec2778191084a0ac404a400580fe2624002810d021605dc02d8001127a21ec0778841100e214c0a18b5702892ea61a588ca96af0094011879d12aa0b1c487c2e11112206446d888b1795232e105830a9117009c0118bc290f72ebc0128023058a0b8417d886996ba2202433c3e116ad195640a890683db169c5ed407f92da0014086810b02ee037403f89590caa25f40f681ff83fe2542432c33b0611203e2d285270cdd07fe3d986b90dba1b7c0ff898483db082c0f689610e2f0d0c34dc3e7061919564b686550d330a2c4a846558b9625841a1862d87ce0c222e5c193032a) (q (ReplayFast.packedGroup 6 0x200e05280a310052fee311866c97ef0294051878697b7029405187b310071ae435e86cf10052f362978bcb8192151a5d6c6f3067227824a3ca1d14222eb450c8799128d2ebe22c8439095d2eb65d68bae900728545dd8a0c9003200c4004baf942228742b98bae977b11842ad4baf973a27943d38946975b284450e80a501461ae43938ba892db0294051896d0d722eae36d8ba98f0e28525cec0a301421ecc1888b7386560c644f88b5793d225c61f3842492db284405280a30e4e28543c3857314221ed450c872914121e9c37c89e513c2256619787b292a3032416f49478e52282249ec249049a173c2e6813d028212f425c8b62878710cc271845687830f0c03683c0921f14943c349058686082c12048ff877a2fea461c343060d22663ec87dd07d61c62445cb050b4e2baa441c4eb08ad21d63ab878490e3028405289fd140a169c33748658ea62832429c85315961b6452948538d7e1b0452346078c0e2dca425c3e90eb61f82424c7590a3a1e12420c3e70fb920d61ad81a9026d20be2de866e903711e435648178b061eca40ac5a30ad9204e3a9877c900f1bac357428983520a223c5c3190f651ad614f82408d33080411f44bf84060c2a204c6b90d650dc648b88c286df1b7c3d9436b973a260217ac81d120a1a8a141c74d0fb104365ba855a800b24bc46f400181ba00144c4800101ca25645ab800101ca25640028989021a03744a3893f050625841f387b305ea25d43ee87db0c8218fc04a875b0ed22614361897c85eb0f9c3f889850fb60c243a983430d3225f2141c001000a26240868025004600843f4898d0f4625543d089691812235446d8815103221244448409023107fe230869e800300144c480dd12da00041418331064a0cdc4aa895912c207fc4324283800203740868005131225b417a8bda80bf17ec3ea400192da00144c4810d01ba000402f8959050625841f3890e85070cc417a405f800a2624198810d004a008c01082c505c22204441881d102a223442481190f66043400289890d7203744a3893f00be258448783c907d20fac17d809503d220bc1b8895112ca2fdc23b897d0ece1ad202fc19512ea017c1b74001800225641b5896101ba0a0a1b5c00513120cdc4b6810d01ba0bd6011802105ea04640c9819512ea18ec1b787b30fe61b244c2880f12c9000606e810d000a26244aa8001175a0dac4b0832512da008c010878b02321f9c4ba863b0fca261460184bf12f91e361a78bce897f064c19287b30fca12fa3c5c0270046211c424881d102a226446a87e7121e25d41e483e117ba25744b482cd06ee1f442a645cb869e0a221b5c32512da008c01082f5023206544ba836b06df301c4be436b864a172a17ac849102a23543d987f512ea0bd460385a512fa1b244b242f98102204c41a42f597ba25c2002c10d01ba0014072895905ea1e744aa836b06220ca417c42f581ba000400280e512b20dbc188810d05ea25845bf895d1796207444c879d12aa1e5c1638309131a0f2427cc39d06ed0f6e482892f117d0dbe00280e5021a03741b5c9590f3a25541b58961068e2dfc4ae879b058e25a416d8be718110dae3ce8955004a008c3cd879712d226341b58c0885f325843cb8b7f177900164b6810d01ba001417c85a70b5625d44b287990f3a0dbc4bc895511b20c5c196881712b2254447f8ba912fa1afc10f42f986220be45d78958800b25b408680050b4225a42d38975004a008c010878b12c21e743cb87b906de25544c688d511b6205440c88491112046416d82e5174a064c1c782c512ba10841ed8958800b25b408680dd004a008c27c89610f3a00144aa8959058a1e6c4b482e11112206446d888b06de25d227cc0dd021a25b43cd8969004a008c27c878b804e008c01081950232212440a88d50a9a17bc5d544f992ea1e743cb888b12aa26341b5c8db0742206444482e4821b04341b5436d829a0e320c8c2bd17f103be35c878680b7206c43a4005868e0be2000c0dd004a008c010813b000a016c3c6800101ca25640c8896101de0db44c48337023221244258815102e220c43882e10f6625545fe8c1112a10db609d819112c20bd41b640ef821a00060bb805b09f2214c40388410f16001406e802700460084000893d12da03bc1b58bcd13120c9408c8849102a23542a4896917ba25d43fa8bdb92c207fc4874bcd86d605dc02d84f910a6201c420893d000203bc002836d175f0c5c5d7436d8f1a008c010836c86d725b406e8c2701ba2f6c4b6410f88f615b202dc00501ba016c0728959021a0dac0878988843f009c012821e821f304c4b0810f06620a0e45d8954821f304c4b0813b0046008408c8849102a220c45d8955179a0a0c4ae838f021d304e0118021066e0464424881511aa30243f48c2512d1304635c802500421b2c36f86dd12fa25944c287530d5e07a411282a50f0a149c3fa897497fb251c49f8bef067a081c18487f507f22ff44ba436b81ba001402d80e512b204341b5831105ea25845bf895d1796207448c879d12aa0cb416389510f321e6c185897912d2082c297897d0ce61e52600c6730d3d2fc633986a29797234c6094b9d8e5225e21b5c13b0046008408c8849102a220c3ce895505060e3c1b54b7f87b60c2243cc20b0d5d0dae087895d06d60b6a087c3f1070d04362c3857b1796) (ReplayFast.packedGroup 6 0x235a300c60100ca2eba300c9470f2e019405280a100c6019c30040ef81de28643cb80ef1432019405280a100c6019c4b686018cde18024b6c0ef143227f403180670b42169c31048978f3a2792300c79b0c4103be07789fc8a9f22bc44b40ef932a28542a7806512da17ec30080ef140a27e42c58bbb17cb1fd44f84bbb8fba0f9c4f488df0f6525b650e896d0fce28124b6c995142a019405280a10cde1f642d2874d12da27d25d7c75d0fb11536221854c932b26543f28a1c974f0d6c20e49958a9e17ec3f88a048a9f019405280a100c6019c2a789950cde18625b9c46113db156c34f89e196de238a4cac7a10a9e019405280a100c6019c337861c922f12dc38d487188c2144c247454f80ca018c0338c450c9e153c4fe88710b3a16942d48a190c3e27d44ee8995122e2eb246dc8db17ca0b7a48bc57312131b543d948d597060bf22a7c54f1432019c0318c450b661e5c30f454f94023114032806300ce177c2a7861f11aa1f62482c2fd172e0bea46fc31116e62e9c4f248d593f214dc2b980a1013e237c2de89f5177624141888b7313ca2e9c4f48c5d13e21fcc50a875318662834483890908c224b448b88d511c630e46288560920b27d45dd87b2906320c404048df93f21eb429b85570ae627742e38995120a237c4f84905932a15cc05280a3013e30dc50a8c670d721b0c36e8a0d13c224143ee89e913da03944478897125a22bc46a88e70a8a2ebc2b04c67932a1eca61bc9950ae6319a432c6b910c930ce39f875318c630da4f6c3c907ce0f844f48c3313d931a6230856098cf2fdc632c6b90f65265619b8325066227c44f4899513c9314605d80dd025d21963c286c910c9313e2b987b28fc30f9c3f04c4580c6019c2a7861881df029405180ee97771ae436486db17762832612c0a301420f9c1a38424942331145084065989e287462889fd00ca28643f487e513e228546128311014a028c3c387830d721d343d98a110b061ca44fa86f71411318e3a9874d141a19ec5084c25814a028c0508c2496bf00245af885698c31cfc3c14c5f90160b72032c79b00c9317605180a112e1316e3a08c598cf61a7a62ac2c505b9314e39f87da98a3018c033863b0c861874627c7a100cb019c03180650c76190c30c4c4d8dd21e12624cba111a5311e06482e0982307c4350465583e21e543508655123522464938890978b074416e8bdf173d2eb63cf8a08903b1e5448c881d110223ec5d5c2e10a861a425d4c5930f652e9e05180a106220c7c5d389f0932b028c0508bc480cb019c031899500ca28145d589470f2e311c50c87f114292e0e47288f911292066470892d1235196e29784610886156c5ba854480cb27e44fe865b00ca2e0c40c8a1913e215e446f80a1013e0c4419b813713b9237e05280a30f661ae43f98ba890332eac4fc89fd170628642bc80650c46177c05180a100ce018c46f89dd0c6a2d5c30f87b3175a27940648c4f1872039446d89e910320f9c4448423071e0eb460882de975b1ae405280a301420ee42138423069e1f5c4f0878518992eae4fc89fd170628642bc80650c46177c50287f513e2237c4ee8bab16af028c0508311064a2d5a5d5c0a501461ecc35c87f11751237e2bc852f014a028404f813702620d6c18880bb13c230e4469881d11be156c3d984590d721b7c6244b8380ce018c3cb89958c4218d430f410d821a30e2082c7971431019606e89f913fa14bc31185df014a028c050809f020a27940328a190af2157c62788df0176032440e89dd11a604e42a2831108721ecc35c84b5175627d2032c9f90bbe188c08289e501ba27f4297806513ba15ec0648b8280cb2794050809f00c6252c03280f3069a036c09c406581ba27e44fe852f014a028404f8083132a019c4a589e9020e0b1400b8019016602dc09c831106c20d7c4f089f100ca225440c88e50abe15942bb845913ea12cc37d845709590196042806505fe0bf40f883c9079628344f687db071a1d74131410598a204143ce8a18820b03744fe852f014a028404f8083132a15e42af88df103a234c2a28439175a041409c831106aa31525d6c43913fa15e4629801901e627745d689f508861e9c5044c5786720dba5d6c0a5013e021c4ca84b5095a1ae42448bad0f6531563d989e10d721b7c25a89f498a7028404f8083132a040c083833f0271314606e89fd01761e7450c8579189f14bc5c14c4d8dba2852625c0e50abd312625989f4987b30f416f4c47814a028c622c74d0f05310e2b980a5014216ec33689f50bbe31062218544987f14bc2a24c3d800a220261dc73f0fb130e62978546986f07fc5064c3589ae1772619c0e518630b3417e4c2f88c21a8a616c33b084d30ae29c880098530394613c3cb05f9309621287d70f0530760f886a2911b22344978846982f1f141668794891b15842468114900b24ac4024b6996d20202604c2c505f92dce05180a116e52f6e06282de979303245e449478ae6251c3cb87a30f3e28644f28a0917b627c41958c0903fa2832609c32b058e0e4416e4c11858e27b2604c79714321e7c5048c090d721b3c5ddca15014a028c5dd4c098f4627943cb8a1906561eca603ca0d0ea61e0a5edc9470f3e28243d189e50f2e28642b9880317b5208e411806097b7301c1f38bdb063227a2603c0a3014210945fec3110f65)))) (q (q (ReplayFast.packedGroup 6 0xaaa0cbc099032d033e01180ce83ab00940ea41fb806e07ea235c03908d5111e01c846c804f009c223404980420122023c021008d145e04e85168a2b027428a404b8042012a066c0230199220e017888289130104244448580821212243c041090d014e01d80528a530294294452d814a14b2295c0a50a55036e01580da8583028c16042bf81460afa0d5c0a10355013e01d804e80a300ec02841ad814206b238cc0410e31040601e8100820700f40814217807e085a109c03f0425041e01e810688ab00bc22a42c381460b0a0d7c0a1035d086601f8218842b00fc10a4457805e115a0f3c02d03cd079601681e483c700b40f14ca1814232821e1c02f078533662d3856899af05bc3108071078d33560268136999f120c35b4bd38cda199c0d485c6923724b448d8bd2999b068c2134cc38a1a328e27f8784992b1dfc280878684770f8411d4c8b89a21d7c38d4b3f809a12ca1d8c317170d08ee1d8823b057a2b846458b3f15c5322e36787e519462b6a59fc23b057a2b841d886b906ba1e5c3dd879915ca2b6c3f586d115b216ec560423b967e2b6c3cc8ae3047626d44fc87db0ece1da43ee8c8b012a2b843208cc2967f08ec1d88b3f15c61b3c5d88ae0967f08ec1d889b513f20d746678c9519aa109211dcadd076208ec3cc8ae3167e322e3cc8ae3136a27e43ed875b0eb21f7404a864115b2322c3f383ad15c908ee6668ac107622b6c35e8ae306ba324411d4ccd87621b2435f8ccc99ab1da43b3809503061f72669c799194933460268138992b2b0435c879915b61b4464a4ccf86ba32443cc823b998208ec56a4ccd992e2b8a442c9271109332e0ae8420999306241c34cc78b361eca644c53715a920b6292866c8ccb20b404043b18cca2b8c1d88ac1198e2b6403f8ad50b062ff43328ae307622b046638ad900fe2b542c18c8914fe26d44fc8cc915ca1f9457082bd083e0e9c3c58a6499930eb420f8421056206846588094998f199457189f90c9e1fc43f38ae115ca0af41d68c8b883e0d6c6454cc58c6a1f7265ec6230fb932d632087dc98b3118462c4cb18c7e1f7264fc5370ab532660b686688dfb178c56b466587620d7464f879715ca1bf464c8ae1057a109415e877f06ba26d44fc87990f762b6c3948adf0f0e1d443a78665012a06742e24cad8cca1e1a653c18308491bf63cb8ae50dfa1c0c652cc7b15b5327e1ae83b1136a27e44b5879919322b8438182bd0f76107c21285a70b5e1e741d48ca100a20e3465e824299331e6464c4c878ce62b6a1d8c3b106220d74571835b190e28aa64ec2bd0e0a1dfa643c84d190d20164028008991732942114c8795aa1f7431d8ad90b321eca459c92511650ec66448a7f190e1e9c5328c8b14560c5c1d8884d0f322b8a647c1a30841322e6448a7f190e1e9c53283b10aae1e645718c8b0f1522c649588b0991701344b58b2f19163272643cadb190e323c15e8ca715c1323e6448a7f0762321c515841f074e299418b823b15c621362c387b28477322453f8a2b083e0e9c5328317058a10940c983a9071e03944fc896b0e0e323c3dd8cb50b76010c6508117071a213465e88f9047622546564c8799620af41588ae119822b8c6438c9f19871fc456c4c8b8b7a06a409c8c8b084133063838cbf8b821eea658c96b083e10941d681a915ca2b6465f8707196132fe3f38ae2997b06fc0f34cbb809a04ba65cc1c1070932de02685c1026d32d61628243048207140f482dd10d20bfa659c1c503d208ea645c0b3191532c6026824304821e746584c8f92d6323c3ce8a2b009a090c1208cb1837a079c13e8275070932be3598cad83d20bfa64dc72915bd0ec656a89b513f2326c37f83b099471e7c57246b583ee19fc35043b18fb61f746518649009a0ec415886b49957113c3494ca98a461e1a653c9f912d61ccc57283ad083e108415b87d518e63296650838699471f6c3ee850d0c9618ec1d882b1083e10941d581ac99372b6c56a89b513f21f6c3ee864907620a543ad841f19362b82650c17d02ba06b264fc04d035216f409b4c9d95c62b542b98b2f0b0e28ac026883499332b6c3cb8c9899370eb464cc73315c9325e3cc8ada992b2b84649c2bd0efd324638385ab0f75323e2b985851582323638387ba98fb2b8463e8ae499170e9c1d580da99130d0c183820716fe321e4da89f90fb61f74286818d0129321629b8ad69907149c3c24c818a461e0263fc2970e3922de49488b698fb1ccc56d4c7b8e662b8263cc20b060d31de107830e91ab039446a8c7581ca16142b046158c2a184c0394c738c1e18440394c7180de01c41df4c6f8aea30fa636c3e501ee0c22635c31b059a319e1e582fa98bb246c3ca4b938cf62e4a17bc03f05ed31463ad83f30fb531161598c438eb61e12620c5890a62310261bc1d108861802619c3f90fb9305e149878297d70b1c1628a78876302541d88bba97c70fe45ddc64b0fb92d6e4ea8094932b19cc33a8b1a9033305c40c8c4a80bb0174115482d925220b2422c7951032156a075c08101d620cc48a8844928f0b1c16e48df8622237c62e89e88c0315145f5869080cf1aec221848f17c61512031c0ef0c022834032806300ce1e5c3cd86210f322824339879b13f214bc05280a10cde1f644a385bb18861cfc3a689f511a628543688b5a92db1e6450448d7924e) (ReplayFast.packedGroup 6 0x36ae0d48345084136a60d485b50c1619aa032cda90142029403286709b530284052866e9b4f00e401a8560850b08bc115828505551dc63b882269b4b16a468f4da3931e2be26d0c7a515c1367e3cf8b149b3b03242a44d9b8b4a2d526bac7331ae936660f88cf29b17207c41340ed9b16123a053c0a701d9365e5858d5f8e66357a6cac7331609364e19689509b231e6458a4d8f8a72156a6c6c7331465362e00288be9b131ccc5884d878a5e156a1cdc32d073607344124d8589fa14b26bfc50309ad216e42d85d68bcb17946bf4d83964a19d458b4d818e4a2c926bfc13d0b9d216e0c485da8103065c040885a9afb1e845964d0b807200cc68589ae9af71b940f64bdb9a562d2a1cdc2c707362f6a6bcc2450e3935de270852893cb27940088015002624826bac79914d91bf62f786fc82ef1e6c56c41458f32270a056c177015a05126b9c6730d821a426b8c7a5160935be00989149077004c49340cf9076033a6b6c2bb0f0d325e3cd8c968003008c0108001022935ae3cd89b29ad303ec09a4d678a7602b42af4bd997b2220229ac5350186151a6b2cb6f1055358e2e086ef0f7535863398bc49abf1e645824d5d8e021eea6adc733147135663cc8a32887f199421f8b4a9aaf19d45384d558dd607b221fc823087e20126a9c6f70efd35460e082609a9f236c61c410f8b5a043a6a6c20f090634d26a5c097013608ba143c287051a089a6a4c79f1385351e3cf8b16887f14cc21f85449a8b1bd43bf4d438cea2bba6a0c35f068e288a340c5330d0220da69fc52f0abd34f629788369a770b1c1cd8d3981960b7a69bc183084534d600a8011007d34ce58b8d318e4a2ca2697c74b0d5934b63cf8af89a5717c42f68824839b0b1c0e64d298f3e2c0a434c869131d349e3cb8b0097d303245f48bca96bf2d7c0cb4bcb8b1a2f2a29fc53f101134963d08b029a47282c4e38b688dbf1b7c5644d218b46347e07d856a9a3b1a0468dc53d11d534660f781eb1699345e07d8308839b0e640e682dc9a2b2274476893d06e9344e6898ad90aee2b1a689c5750afa2b02688c50b0909343e288873f0ef934360a08b62907720ec4134d0b8a261252684c6730cea2a843ae8aa294032c14575862515f122d650080150022004c4794009804e002445a4d078ce619d457d875d15f9340e3928b2a8cf319e433b86730072151461c84430186340a682c03909ea340e2238009117934063cb8af499ff1e5c5814cfd8bda11142a248c9898220244644cfb95b22b5c3128ad499f314dc2af4cf799ee0cd41958a3e99ef29141978a6099eb33d4191832f14b933d651f83191481263e1c8898e99e70b3417d4cf1961a178c5804cef8c92192c00a4ced89fe14242594ceb92321ca44924ce999d2290419c8a2299d30c941918a1e99cf2a2c3948a8699cb06240a84ce385360a7c0e14ce1841a1ada66fc25f0e393376282871a98bb1bac35649d98f821ef455149d5808200f42b649d18f7e1ef457e49c993922c8c3948b149363063408149a1936226824e6c18d020d1b7636986dd162d014e04f805293931c9c3998b12938b2a1c4c98a5c938328bc0728a82936326c45748587146126f607e830893731efc3e08a9a936b09cc38e49b18afe166451649ad925215fc4a149a991e6178c49449a58e6629b24d0cb0d15e6160451d499d94d6299c2bf8a749333010401f86b683c706fc0f1499383a22e922e9c5d30e35263e163832703a20b724b9c4d3086d078e13a81e28cb715dc32d401d930e00724a1c96f132524fe4b5893e925f258c497492d92b624b2495c98f125524a64bb8928924f262c493492593062492491c967124524864ab8920923f253c48f491d92fe247248cc97b123124564a9891491f3257c47c48f392e623ca04ac94b012923be4a488ee807700a401d4031928200c2453c01f114d014e0148052809f00a4027405180520142024c0970091011e04b80468097025c025404980660122023c033008d012e019804a812b250c04a4015802a0252009c013012900460088094803b274400e49939372007249fc9b5003924be4d6801c925b269400e492b93b20072494c9c10039249e4ea801c924b273400e492393620072490c9a10039247e4cc801c923b272400e4919938a007248ac99d003923e64d4801c91e726f400e48ef93260072045c08b00390226044801c8083010400e403f807e007201dc03b003900c6018801c914f24fc00e408d811a007201ec03d0039018645380608013229c004487f914e21fa410c8f31041020648a808090232454408480d922a2032431c91510c52026492880890c32494430483b924a20ea40fc925103d231e49588c6914724a44514877925221da41fc929107d20de49388368377249c0dd48eb925a3172058c92d016123a649688ea913724b444d4833925e20ca457c92f11d120a64578828913f22bc44f484f915e213a472c8f911dd217e47c88e48f2b248c3ca485d92421e5241bc91d0f2920ce48c87949057247c3ca41bb90ba06ea414c85f037502c641b80b0810320cc040406190560182413c82700c12046414806080132044004480d901a0022404c809001124f63e2893c978b1b645e24b97806a2e5a5a7c037169d336e1988ba89133010444c4cc186c2330265bc361196d11b61a28c6c81db00d407642ab8136)) (q (ReplayFast.packedGroup 6 0x41a016c01f001e00340058e0f124e396c4bb802d0bbe0b5c4b1806b00d2003c006800b0fe61fa44c3892b0faa0efc7118c51012a0fd465a402d801e00340058e0f124e256c16b801f02120d941628963062600a40168e6112d603242c98e6711e614c466d85470d72234c46e8b5d10160b7c17083ff05f607a410e823f12a5399e005800d001e007c4b1895b06260b1470789271cc225ac3f4892b1cb625dc16b806b00d217ec31a805f071e0efc46d894300fe0dfc2ec4e658f8619ec42e4e6387421e844954e61801e00340058e0f124e007c4b187a11cbf1fa44954e5d8a02025272dc00f001a002c7078927003e1fd44b14e0f803e258c007800d0016383c4bb8e158f2e1fbc495448d8a5e15ec0648df705be220444480051842123246dc0c90af6236c5e64e0f92b6383c4b780e5058a007c4b18313001e003400587970f321e6c495897b12d60e84064857b135230f416f862311122fcc6108bcd0226177c0c9866a9c1f0424007800d0016169c3cd896b1c1e177c3cb892b0bd238544794e0f803e258c005800d001e1e5c49583a112b60b1418980c905be22245f98e0f001e0034005854d12461ccc4c38e518e0239422a6c5910a99396608a888d05fd37b60f88dec9b6b074436c8db49c331c0c70c4e5784261ada72ac0a90285394601780290a4e169425a48a190ba1e545f9880b0a920b8434787b2874b0e9440888a09c9f1b3c3cf897a9c97002c007800d1c231e8449f4dd18f2e24aa5bcc673108926a6007800d0016169c2df85bb12de247c4b384431bed260e07280c916f125263cd893e928300ac0148dd0881716fc6e8401f92b6003c006800b1c22393c205892b1ca20f241f083e907d6025432486450c7e23cc4d4896f0a6e002c006800f1256257c3e082cd0c4625244a0801f19ba260c725898b0f3a1e64490897b073a19d4729c8371a29392e4bb800b001a003c7254e519c221f6a717c54f05fd102e4ad840b001e003400587a30f2e248418c89268817256c7088e4f1c2e25bc31189491282003c006801f00161e8c3cf87970f421f6c490897b124e25ac1e483e107d20fac1628e2f0af2257c04a84ef0c8a18fc66e88f312ee260c3e385e10cea20dc475885d108a23b468a888f17e617942e6839905f61ecc61f84bd09b2209c34e86d50816111a727ce110fb13936393801c9c8314c47204e45882a19aa721c0e90abd38464ad8e1107d6391465a8957001e00340058e43124e25dc3d18e4b8fce24aa5ddc3eb17753916007800d001638441f58e451776250a722c95b1c8a3842723c46118e939162ab800f001a002c721892706320fac01580291c8a253c0ce87dd0c8206344d6812f06b62454723892b0f3e25ec724c6d70f65391e3f389769c8b003c006800b1c86249c1f587dd0b0e0c64007800d001619044bb87b30fe21f9c4c3892b0ea61e7c48e86bd12f5390e1f5800f001a002c3ee86230c82191c325818d030625dc4b78e43123e1e5c3ce879b125624844b589a91c11390e015802906be04ba720c0c91bbd38f61f587dc9c2338f43ad8e11001e002c006801d0f3e24ac3cc87e5124d384671e87651306003c005800d0eb63842717c00f001a002c298852f1c5d38f604a87590ec638f4007800d001600744c1800f001a002c3938e3f8f3e24aa71ec0950ec6260c007800d00161d647084e3b874e0e1271cc7410cf6195271bc295058138d62bc8c389c6716b42b54e31801e003400586750ce624943ae897e9c5f250c32188f29c5b1da404a4e2b840e0f8c1864e2984ba1c72343cbe111d61a1c2a24e2787ce2ec270cc029005a3862712c52709690e260c781890711388e31f8b989c4300ac014819f031604ba70fc7db0fba1d6c3ac8e1d8c82025270dcd691285386615e824298c31d6c3ac8094854b0a942888c609b6b110c5cf82e10f1e36d270bc7db0c9619241f480949ad300ac0148d689c2b18c42ec8ddb183d358637a8d6112f5384e2308c5a987b14bc2bd80c9187a312a708c97b0e4a00726c2c4b11b0a12d2707c79912f538361f087dc9c171ccc00e4d61801e003400586e90e061c0448e89151ac2259a704c5750a5e312c5ba8bca9c0f060c0d74e0583e219f417f80e71011380e2b08e0193c21a8a1edc4610d9a011435183db092910060f880e508c21b340228c7511c6239c5db884f0a9e08b408b8401060137fe38084b4969b119c2348b4c9bfb0bf46fdc54f0f2937e629885e117953676297857b1b3937de297857b0192236c2a44df58a4e12ca6f9c431091137c629386709bdf223c3df88ea9bdb241c3504b7985fa2de44474deb870e09dc1c64de98f220b726f3c3f10709379612987c71539378e3e08253153937865028013002224a25b0c1cb16c1377e1ce85e91bbb0b7c5f385469bb70614080445b8a72116c2b04dd984160d2c11f40bd817a0b2c16f4dd7809a12c25b3c67b16cd37563d089d69ba7004c00a803c9ba306a409c4dcf8e961aba6e6c59b0b0a2bca6e5c5250ce1372629885ce9b8f1e844fb4dc585761e0a128c1a9084106ce0d9826704a1370e3678a509b831ccc6dfc799140d36f63938b249b772fcc42e4db9835219aa4a8c32912a136de3928aee9b6b2f9c2a44db38f2e2caa6d8c63d0c7234d26d7c033006e270c0e8822a81df028405280ef0cd936b66a581d1140d) (q (ReplayFast.packedGroup 6 0x38c43fa89871c4e24ba014c02d005100ae014802b005b256c00f800f001a002c7188095130e399c497402b803e00b42ab800f001a002c4bb8069124e38c43fa802b130e24bc1a2834310820f9c4d887db061e1d6c10a40959c62261c3fa89771c46397470f402b801e003400587f5005501a63cb8028805702544974029801e0034005892b00d2258c3f487ef131625dc01485b30b7625ac015896680530034005800f125601a44b187e9131600a44b389490057003c006800b003e24ac03489630fd2262c081834b122a0d04490834d123e0c44016802b1cd225ec297802f81922fb2014c00b001a003c495806912c61fbc4bb87e913161fb44c3802f00520e8a081c00b001a003c495806912c61fbc4bb87e913161fb44c3879d1242040c1948327129e254c2df894082070034005800f125601a44b187e913161e7449087ef12ee255c4af82c707421e6c4b587ed130e39a44bd8d6113521eea035c5bb1ab901a600f800f001a002c035801d1c62262c1a3879d00d101ae1b289771cce007a034c36512ee007c1f3802d0aae01ac034800b0612255c1e284211b5605fc0814365803e0f9c005800d001e24ac3f387eb1316261c1a38e19060e3394184402d803e003c006800b128600b44bb8e1b130e0d9449587e70fde262c497834707ce25bc63087da86cb002c007800d128600b44bb8e1706ca258a70bc00b001e00344a18e1b130e007c420864b18c2385a70dc02d12ee007c007800d00161fc43fb898b125e0d1c04a402d803e003c006800b005a0074718898b0f2e24ac3f68e7a9ad30cc43d9496f803e0f9407f83089283007c1a585a38e061eea016c07f1c463972015c01f001e003400585730056253c4a089270b46250c6b4834512c61fa43f987f51256261c4bb802d1c95168e007800d001625044938579127e392c49587e90b4624ba4a0c02b129e15cc00f800f001a002c1a6879b1c421eec3cb896b12de24ac2ba8e1b12ee248c4a0870112c61fb400e402b8ae6007c007800d00160424015896b0af616442c9858d1286248c4c589771d0a394473d83fd0c7601fc3ec8e2d0ec63972015c02b0f36262a015c00b001a003c3d0892b0056007c2c387e9128639ee730892e9c3715cc00f800f001a002c2c885771c36253a2d1c02b003e003c006800b0f36249c2c3894f068a39ea015c01f001e003400589770f36249c4d68599129e168c07d834500553a263ae87da9d0f06140814bed8db2110c5f686769d0b1bbc017802908f616ac2584e8388c214dc312855a9d03121c2b843a38a4e37fa062c3a3018a0b92672c7db0fba06346724e7f8a4e1e0a04ac01f07ce210404a818d0611025600f83e710820c1c3ed829f012939f60a785d88b47168c00f4e7b8b6a25026dac29f0e3919de0e88db50f222e7a2d1c5a31ad110f621e86770d21397672e801e9cf3147c3be4e77832a044a4abc01f07e21f6c18387dd053e255a73ac3f10fb539ce29b86250abd388600f85af1ad133960068ce51c41025628680949ce313443a7871a9bb31bc46ec4e6f8a5e1582734c00f001a002c3cf87991256249c7348e6d8fca0072735c7630c8a1f8a734c00f001a002c3cc89270f3e24ac00f87e90fce24bc4bb8e6787ce387a730c3e700fd397e1f887e29cbb0fdc1fc80949c63007c007800d00161fcc3f8892f12ee21041f389570c8218ec3ed829f060e0c3c1a281029c5b007c03487d90fba0a843b583f90a0206ac3374e25853a0852710c29f042938761f387da9c2b0bf45c185609c1f1e8c72f4bfb83262fea4bfc7bd1235255e31f8e1c877f15ec625402d801e003400585930af2253c4a1897f0c76383a00fc02d12ae007c4b1800f001a002c3d1879d077e24aa703c5310bd2151a015c069005600a42d181311c0e15aa6fec6ed0d5d00b600f802d0016003c006897712c637f470a898a9bfb007c4b1802d0fea25da4a5c2c506260f2c3e38dfc86cb1fd44ad402d805a253c00f8963001e003400583651286252c495863b12fe1fb44c38e0f98c21f62672c7671c5925fe2d4802b0052067c07c813092b71e5c4c5494b805a253c005800f001a0d944a185a90c761f643ee82a10f2e249c4ad894b024603e472e866e929716a44a5802b005204c42b7819f0e31256e016894f0016003c006801f12c6388463088f38fe600721b2ce250f2e0d921e3c25d07e60e321b2c2d7003e01ac034800f001a002c49583c712b60d943e087bd0f7e23e449288f30c6a1f643ee87630eca0fd404a495b803e258c4ad8069001e003400583c9079623e43ee83870c6a33921b2c01f12c60e84712800f001a002c016894f0aae16fc1b28361122a383c4b5852f12b60b1418987ed130e35843cc897b03a20b744408b5d10660bec3398e3103d21abc4bf4e259c1e25ac4ad8557005a253c00f89630626003c006800b124e15e471285bd1cc21eca69cc2c506260f4c07482fc873f0e7c69c4e6192ce003c35c86c90db625fc4c387530d5a121472dc63f0fb13896007800d0016249c00f89631c4a25ec727c79f1cbd389616b801f005a253c2ab836506c6383c4b5800f001a002c493857912b6258c18986850f561ecc007800d0016393c36a8987124600bc01487051c49383e00f8963001e003400585411c9624ac3cd83bf8fd2249a1b2c02b0052002c09a813902fe) (ReplayFast.packedGroup 6 0x260c52d40ed8aea14bc35d84610886144c0768bbc98931e643cb8d1c94330a843b5488d8c92065623b856882270c4c2ba82c501ca03240ca8b87111a044a4c1ccc11479252e3cb8b210f322c6470c894b0fb20a844c189990ec61d6450c402d858a14bc07280c90af60c5c5c3888f112a2f84610885f0a8e177c016498392961f6439f83c90f2e36c457a879d14ee1e6c572879916321eb41f583f9031606041fa8abf140a2aa45f58313072231244c18a3c989314bc33985bf0cd619bc2ef8cb715a611842bb86bf08861a7c6248c3e996f19cc2938cb71656296c5cd8e1b976a263a4a5c79b0f2e2b946d88af50a5e1e6458c8673143626343ce8a770f5a188c31f818f0c6a2664581828107d20fdc1f98abf140a2aa45f583130f8e252c1c8879511d6039407480e71016238451e898f128e296c0e58cc1169a2b4c2bb855a9c331e5c3cc8b190fb61f7431f864113321d6c3b28a1893631c94593499980c6004c00a801112551ede03186230f361e5c5728af50a5e2c843cc8b190ce60c1c187834b0f721edc1a68a5b009e28f44d886c1133200645698e178912384e25884b309ce115a6d8cdb100fd377e32487970fb21d646edc7f71655374e3b18759139136c603185a70c7615ac3ec85691b57062c38c4d9980c60fe41fb82f700260054008861512821ee41854d8f8c921f726b0c73315e1354602682429a9b01341204d41853e23fa69acaeb1a462bd247fc06311fd348e394873315de1d345784d1d94322c6268cc0630c9633bc009801112de00fc01e830e9a0b1d943ad89c88cf314bc33c4c3d8d8e38e2200c585080119de2988d048c370b1461e46178c2e01bc30d40698db219da012c02500d1100618d8400969b00e45a64d05858e377a681c0371a3128463648a10810b1d040424ce5858e39021edc58507b530f618b8c3c810302640404cd392fa348a2f2c7c70bc910b62168d0498e71f0c68e4c678a1a3372631c6c51c2531563ae86b6989b0d0c7154c31852e3542051c503014502560df8094984b02dc6ed4c2396361c9c58e4c078e662c7248ec0630026004400a891c943b1e6c669492f80c6004c0088015125d28666818b269037206c3034a15816e3a1a504cd311649181e0318011002a004c3034a0595221e5c54742f780c60bda47fc01311fd020e42788dc80c7020c5048a1900c6281450a87e714392fde16682fe97cb17bc6374bdb87422f361898c54975b0fc41834b7381f60cfc1854a198f3228625abc74517b528560418bac93d3032418b82de820b38bc4864083820a27a40414a0d8afe39ca4f8c1bf03c9200e07d88ba820b2864401810513e127f6101830693f3005c06d49f5879630c246fc3550b6e036466841059432018c50288df0b16041246fc063140a1ecc46f8be493e328744f4c73313fa28524eec74d12db0f843ed48c3858a0bfa44bc3e71185201e3a9880690cb0bfc611822a87630b141d845c79bfe37cc25944878ce61a82077c243048202960de81e6814710d424340838f2e2872032c28d1695018e03189f90106287403285730b6616d42d88a1913ba27d43f487e513e228545ab87b3014a028c432409f863e0c02031c0630106287403285bf1432027c3f28a148143188c3ec409f814a028c60380a501461e0c03180650b7a27d4077846117ee1ae42df8a190a5e15cc05280a1013e1cfc63189ed0d3e188c483890b0cda2f8442f85df0ac21ecc2a380dd062202ec0974063810628740318a190fca2854077854100ca155c2e388970dee27f45044897810628740318a190fca2fdc50a406380ca03bc4ee8083143a029405080630b7619b44fa86230a5e15ec5b9896d13d2312c44b88e092db30944f887ed142a2f34506865b12d92f3605280a30ea6313244bcbe1179a225a5e1c0dd178531860e0838c85cb03241724b9d868631e25a1c7a70e1504163d089f8810f1b9c5a140858d8a19ec4cc4083820a01942b980850106021c3cf87a3141227944018b9c8edf1dbc2474233861e08cc1844b73810a020c04385ef0bd2281431a88b49423160c5b949fd814a028c3948a1081df27f431d80ee983b1b2c66d4bfb91d6223c5c34bed827204dc059810696f312cc6f984b48f131e2460e4b618616389418449d586a6350452e89a98af62f324ccc58516e514fe3998a868a7b14f429f498b8b1e1eca4c3c5270b62199a4bdc2090d5d25de3b483e90fb525be4f4801300220054496496b857a1e1a4b3cabf1552319c548491380c2244c39e46898d1237a248fc9dd00260054008891e92c70b145bc495f858a0c4c17d495b94c629cc53386c508c227b43a08a7092af2bb46cc8a9892a71f1c475494f8852363a4a4c75d0d59002e0058db09283002c6e949158016353247fc00b1a69022e005808a8113002c044403d801600f2046c00b011900fe005803e8c2b002c4ea404180160102303c00b13310e8e005861486cb002c6394287801623fa136c00b0c0d01ce0058072839f16dc09841c989c6135204ac27504c101a6222844116c100ae339802b00d20252081c56109ee157a04acd191696089c136882480d307bc14386a0805b157c5fd81128057073c0e48b628053002c01f803d058a0b1c49688c511f1007e0e582c905c1003e1a1830c801b149c3be400b803e003c006800b005600a44bb8069124e))))) (q (q (q (ReplayFast.packedGroup 6 0x197232fcbfd060d0abe6ba8a750fa60abc53987f30fe229845358ead0fba1f6c32f86410a1a0a544f24ead9aea29d41578a730fe229ac3f98a610f3e29b41f583e913ca18fc3ec87630cbb1c9453842af80c61e7c53687a114ca35d453a8ead14c21fd45358e230bf60d9453485311d1e0f2415787d918061cfc3ad874d14de26544f28a710d7a0fd41fc87c314be297459b82cd11d6223c48382fd0d3e1ecc22c85590ae615a453342af8c8219743eb89e5055e1e0a747c7dd1d1e1f6a756c7d30f3e29b43d08a651aea29d47568a6b0b163abc3ee87db0a1a1d6c3a989e514de060c35e8bfd08413abe6ba8a7507ce0fac1f489e50eb22e6427f87830efa0af435c8e769d5b018c3e98e2306ca0aec32f8eab87d60fa44f2465f8fba197c2114ea98576109a753c6bd1d4b0c943d94e7799ea1eca6efc0630efe1df415d852506ca0a1c3ea4d758f3a39dc5388ddf1aea0a0c5394ea3831602e22e3c5c7046f018c11b804e9aef13ec6bb4e9981e202226efc79d0f2e29dc3cc8a6d1d32377a750c3471d3d3a663ce8e991cee1d345384e9f831a063c1844e9d84e60afa74cce990fb53a6e297853114ce190c5344e99831e1e7473b8a710e361c74282829913c93a5e102823e9d2b0fa431f89e49d27063c35786ad1d23142417b4e8f8a1a19043ad89e49d1b110c2bb852f177a3a1c4704e8b89a61212743cbe10f9a1512742c0630e02149c2dd8d5d0cce0d7c1ae804f1bfe12cc73dc431110539de3ce879714ee1e643948a6c882b10543374e698e5229c2733ca5f059a297272ec4e509ad35d63ce87971aea29da613c313184d394e55d87331569394654f81d1148527164e28a409c9717742eb8163029d39062b48e399c4a15aa718c06d0c4138be5528733153d38b605b814e9c4b018c3ee8dab0fb1388635f86bb159d377e3998a729283018c0088940996f2c1c3f78ab68dfb1bf456c85e915ed312607a80db02712e8e27d84e10a59260e1e185dd0bae058c2758620920b1104482494b9aca316a3dbc207060d1e2606483291ced1dc63cb894b161e2c843cc8b190ce6286c4eb879d14ee1e6c57287710f121f6c3ee873f0a1a1d343ad8623164e32dc4cc8af5031a060c32381890a5e15d458185e10f86196c56989830f6e1e5442e880b17e62f2c61c8c6f0a6a28f405d80cb004a170416e831102651ede3cb8999031206343ce8a77058a0b1c5488aa90f6e0c244eac34b071a070410a49838a5e0e3c1c38aa907220b1c55f88eb10ba10844708bf3068e0d7c4ea8c4b14791e263cb8b0f0f322c64339879d14ee1e6c57287ad07921e2450282c5174638946248abf07c20fa4554899909de1d643ec86230c92191457a8b030a5e15d42f087c71305312671282c5079219cc50d89d7131a0c4c1c88aa907e626643ac87d90c461924322850515ea2c0c6cc87c30e362c9a5d1c79d0f2e29dc3d68799163219cc5878789140a0b141e4879b15ca31245938ddf0fb21cfc1508759133205cc1f5818b07ea061c55f8aa906261f147108af50ad615c42d785ab08b228f456980c90d7e0b7c5d1869e9c430c4c16286731436275c4c6852f0aea36643ca885d0c4a18a4405854f17e62c0c5e6839f05be0bec2ec81cb03a6030c0fc85df087d377e16283c90ce6188c0c78ddf133213bc324864515ea2c0c29785750bc21f0c4c1c79512c6196c2a7846713062b4a6efc623058a0f2450d89d7131a31441f48aa9157e1f141898d9915ea190c58185e10a62394a6ccc52f0aea21143ca846908ce153c4824c498f321e5c58c8673161e1e24141874d031e33744cc8c5107d22afc141818f0e9a0ff41fd888785321c723c4c3c90f2e286c4eb898d0f3a29dc3cd8ae507f20f9c1fb83f113322afc55487590722377c16387d915ea188c32285050a5e2c0c2f087c70f2a20dc44f8d1506ea2c9c12287228ee31e5c4a58b0f0f3a29dc5908b2b18921dc454887891c5a221c1f383f11c41221e3cb8b2112962c3c5958c490ee22a443c48e2d071e38ac6cc879d14ee1f6c3ee873f0ec61edc4cc8215031a32e41848aa9068e221a3c4c34b0f121f6c3ee830706121d8c0c68d408f131e5c3c44e2d8f2e2c844a58b0f165631243b88a911c5a1e261f387889c5b1e643cb8b190f3a29dc52d81d118922c844a58b0f16561dc45488e2b1b321aec3ed87dd0e7e1d8c3db899903d208540c68189090e07041848907071a0c4443d8947155138ae1fb8b9a9b33387c6cc87db0eca32da712c3eb07ea388655f83911551221e1c88abe8ee31e5c3cc8b190f362b943ce8a770ee22bd470f88870eca1f6c1f48788910f1e5c4438cb69c3f192470cc7630fb132de3cb87dd1b1e192c4cc4b9b8eca1f6a3b8c7710fba1f641508763110f26641f587898fee2afa3b8c5750a5e0b1435d86730c4603b4569878908d2119c3b888871126238c4158983189634fc1e482f1147a1f6c660873f0eca1d8c52d899903a22e6c0c182dd157e0e3c1af84208ee3188c0768ad30aea14bc35d8673143626345db8b6f196e312c69f8a3d172e33043508a5b062a07443b84cb78aea286c4c688e111ce2f842a7898307921f6c39f87650ec6121c4cc81730c8e2d3c58185e10a69260e1628a1b13ae263448283b1062a260a3c4c2c513da21142ad873f11c6239c3ed8b6f0a9e0f243c483b11307) (ReplayFast.packedGroup 6 0x2aa47c2ca9f0e522a8a7c1c7331549057e0af814e9f032cf45688af30afa2c3227cc2c709f13dfe5378a6714e2318c5314f7d8e4e2cb27bdc135026e059406d4f7995c214bc5784eb39d66293a7bbca990a5e2a5a7b0cf6115b53dd67b38f738d221ca47b8ca7103a229527b7cb25162e1ca45964f6d8c8a2e627b5c729162d3da658e8461159d3d9e4ca8b130cf62c427b2cdbd16513d8e3d08d1c9ec317bc5824f5f96ca2c126dbcaeb1b6e2bc27aec7ed0fd62aca7adcf5b1eba28ac2c08ad89ebb15d42bd8a309eb72ba456a858d14593d6632285d70a0e1f627abcea516562cb43f88b0e9eab17bc5594d1d939234727a9cb171ea32ca43998b2c88ab139c22a4f4f86220c64185896e9e9b382c48c4f4b80e6132c38d4f49831606141c64f47830a02dc0834f45964217a457d448f88c214bc247824f10b93d0e037807107893d060e8832704550f5e1ea83d716953cfe19884909e7b07bc3a486a09e77139c2758670929719ec4a54f3985623cde1f184249e6b0af437682409e671e0c3be828f04e61be415f4f31987e15142988ae69e5f138421b4e9783ae3a5a12ac2550e4120be293882e9e5b14dc312857f0ab53cae02685bd027114fe29f8a909e531d740f64f2783ba0bb2792c5690ad6120c07c89409e472a343998a909e431b9c3574d0d827a343278fc72915213c761e184ae9e33192c78c4f1b99ce2a4278cc64911fd3c5e3fa8c0515093c267678aee8faf06241c6860d04ee098a107c20f0c92192c3eb87db07ee181a3ebc20f0c921da43eb8d18841f18b442087dd0fb23c441fb83f90ea6083c0088f089e2b03ec1a2830c9e271d6c3ed459f8b3e0652788c3f707f20052787c6f31d7d3c366db8aea9937326c56d4f0b856208e275fc7671d7d21ce10588729e1323cc4974dfd8ea637f2783c0c9152619dc55f4f0589020102781c5930b1e28a2780cd410d653bfe14387d49dfb1ca455a4efb8c9603fc35585709df31ca45884ccf8ea61f7a107c20f00261d9c6674943802a004400989429def1fd44974ef59bc200440098ef38fe20072778caaf0fea2ba2777c7e91641245610889150ae10ede3ac8d40835b0edc0d642c38e662c8213cc241047e09e41614eed8ec61f8a3dbc33d0f6d3bae3948acc9dd31abc108881a9dcf09e41604ee59da62bba3c4c0530b8604d21d2ce0901ca311c30d85ef0be217b43c481d307493b8e35e878a9dc30a441604edf868a2dfa76ec3eb0fb53b6e62887db0eb225022e8c5e90ba10ed61db83b500e53b662d085689daf3b5c513831f14453b5e19b832514f53b563e287c315353b4e3938af09da3263c3398bb49a231abc68886b29d9f1ca4575425b84b6004a766c4130fae19b2765c7690fb50eae3938aee87530eac1d480729d931ca45774ec79d8e29443658b109d8f1af436b8a529d8b2c6436b8a5a80c72c342f08b008017018c005491580c62452009c063002500460318010802b018c00a43a380c60e8a1b2c06306c922660318898850f018c143426d80c609b2027c063009d014603180508e33018c38c407380c601ca761cec116321e5c58b4ec18f3e1e6459642579aea29d43d38b168293018c1c2838704ae052403945d580c60f843ed87d5070a0e1c3ee829b0a1a18342ea801102a13afe23c86b09d7b018c47f8011002a004c02086b09d771d4c40386ad08f20bda75cc0630c0617fc0394c698b0631a275bc27d03cd33be1a48d169077018c00a883a96b7018c322864716b5249e03189270c961924008492780c6192c324801319de249a75ac7db1a820c3a759ca8503e22c1a295c66b0cde13a42954eb198b62e3417e41018ad215c42d681009adf018c00a8d6e9b57018c18586b31b561aba757c72716353ab628385dd080e175c6a6c1631a993a9675287e50fce2c2a752cb0d0fd62ca2664c7e50fd22aea306c18f1991017602e8d728c13018c304860d00e53a6e390871b0536098274ac0630026004400a88f89d1f2a943e38afe93c307c436686a28b470d742d1456388c2161463189e10ac53956281843509a921ce379887299c703f418741d983b2338a716c7690fc535360c28e2c8cbb063c32e4c158dc21aba5fec7051a992cc60268bec94230c9452e465d830e1762157c1a90cdd05e62e885cd02f239520c1cd7514ea060c53b87e90fca1f9c5308a7314d63a3c1f583e91c4627920c1cd7514ea1e7c53682af030619743ec82a1142229cc3a98b9914de279435e83eb03020fe45308a5d0fea0c7c5358c4f0cd528460c1865d0fb20a84157879f14da35d453a87f30fe21b3c5308a6b07ce0fac52e89e50a0219b433381a90ae63a94510465d83061e7c5368d7514ea063c3eb8a110cba29cc3f987f114c23a545354a119aea29d435c86bd1d2629ba32ecd7514ea060c3d08a65031e19741f489e50c7e19245988eae8cbb35d453a81830cba29743d08a6514c22cdc3fa8a6b0c76299c3e9c5790f6519760c783e707ee29844f287f50c7e29aa0c1c79f14da1e845328d7514ea1f743ed86230a1a3a6c39f865d14d61fd42c587f114c229cc3ad874d0ea627944ca8a6f0c96060c35e8a671422298c3e98bfd1d3d1f4e3cf8a6d1aea29d435e87d3057a39da3e9c0630f3e29b46ba8a750d7a108c1438523182a39da32ec7db0fba14343cf8a6d1d1e190453989e50eca)) (q (ReplayFast.packedGroup 6 0xa8e1f482a2a1bf1f6c7b68f88a1bb190c3ec50db87d6191c3ef50d987ea3e2c00a90d7802224fa86ac0f5007912a62548138a1a7030c01245998b32164c56c50d1852e070410c4f0b86322a32478cab7065629ba2facb0f0b3228f2100c2011e15018603088f10be9302618c8c0885872c741618b109a6f063c69b50cf858e20ca866c8d31351432e44782fa9b7316d46dc50559ce2432c3ea85db10b6415480f83bd2009432e2658efea19314bc53f50c787761f52862c0151bc1430e1d483dd084543061a781dd047142fe19c87b2a17b2a641638a66a1772a741638a6aa1731e8c537409d813a025c4fd8461092942de15e834f076a107a85ac35b216706a42134ea3870e3a8c00850b18f4629d21c1c3830e3d05261d48148a15f16644ed4d6f802235ba856c8cd0a2942ae01c80370d4527c613a89f0a1531e8c52d50a7835220ba852c17d02ba06aa851c5270b4a199a850c2c511d5427e2fb8986a13b29446088a86a13711cc0204f039e0628ac2cd8ac0a1332a542c78a96a12f0cd419b8a1ea12b03cc01e50938cfa1a7a848c571094215aa702ca63063229f2468ca65063229fa26ec2f911a2137208bc17b022d145e1ce82c706e905d633f8e04822f05d408b44dd8926125426e8516a11f290c1918a7885471d6c15a82a2a11b2b4c2308af497231d643c14387829a2e446f583870bba3ae47f2816f09ca1882845c66d095219aa41dc011107542262c7836ea10f004c00a80111286160c4914fe58bf23f92834c0a30ae138a63a88e289d0300544a08e80899b133400a4e3180e238c2831d0690b16418a842c73116d1420e00a814b0bb909fe13f8214a10319cc0ff507fa0e62c1283ec67b0d4541ee020803d0add3dc65898f710c0141e654a8a47159629f46358aaa96cb2c145b28b0aa0ef40d43fa90758fe22aea13fc29704fd41ce3948b08a0e32c143f58b149f5f3ebc55c4eeb9dd62b22837c385051e107a836c5770af628a2835cac915b6164451950699582165456c4fff9ffe2a7a4f6c4610aee27b2833ca6503a22922832c3a1178909fe148827ea0c7163c56350618a5e2ef282fc31f0646291282ec4ff0a1a1e0a82dca7316162bc4570903f151a382451c50598fd60072734ce6914d9415e31a8f56a0ab176c1c08720a0a7052c1c650518a12143435b504f8e4a2ad2804d00914b541366628f56a0971c94492503fa07e2b82824c25f0719411e55a90458e522ae2821c6350ccd3d2e3a68f4aa0832c445298ab7131e29ba6c4cd8916393e7e2978f9e9b2b36545854f9f8aea18027cccf5d1f31344e6898ac31f3e2b5281fcb2b0bde2c2a817cbe1187d31ae0f88c6a90e32c8457a8b2b161e21c45694ff99f9640bc52f4cc999923fe2807c323102d37368078dcd0b0e2b0a81ec8ff12820c3281dc0b7007940e633184229e673ccc38e503795da312c51a503596161fcc5595033959e28e45468f6918e940c67ec8af315c615ec51d4fd99fb22b542c38a2aa05f0e84549502d8e9a1f7a5dfcbbf12a9332e0b08cca92af2a645408aaf0796255a815ca7d177a2a22814c2cd1089409e0d18130a04b107c211835b194140868108a7ea0470b3454740b3816600f2810c3cb15593d7e3f88f5e9e473c8c543501f8e360a6c390501d86320cc45114f4d80263d3280dc2b1084940665a48b04a02f06846f8425b84b61c7280ac9c505fa0f2c55a8a4513262982733cbeb1ccd404e19187b2a0230ce4426500f945a160c514500d961a28ec2c68ae2966f2cdc5a08a5ca017129c2528666a013074453b50078eb60ad43c150058022053a801c5f71105400670e875b1a8225041874fff87962ad27fec7971a393fee14c829304fd3fe659587f3157d3fde543831914d9350e6a18aea9feb190c7f487190fb13fce7f68b0f165a3fc63fa8abe9fdf2bd453b8a91076228f27f6cfed157a1fbc5864fed8fce3fae3f48ab29fd3190c2b44fe7831625027f2c5fd00e53f8e572852f15e93f865718af315a215dc7efcae3154e2c945798b1f14ea14bc61f867b058e36ea7bfcf7f14e53f765938ad315ea2c846318b2a9fb70a843ec4fd98b2615e45164fd7961a2ca43fb8abc9fa33f447eaccc916521fb455e4fd395ca2bd45488a77005a28f27e8cabf165a1fcc5954fcf8e4e24927e6c0131f913f2e1ce839714c13f264cc80111e99305e1508c169b2b36545874fc7802a004c7e2c01119d53f0e587857f15e93f064cc80150fce37827dfca87064a28ca7dec2a10e353eee2b885690b5e30927dcc5830af22b024abca8112ae292a7dbcaa714ea0b1c1bb4fb58e4e2ca2000c00112993ece2008a249f1b2b7c56a8a7f15822b745158f8d15c13ec63938aba9f5f2abc5558ab718c62aea7d6c2c707220dda7d5c09307f539467288a5e9f4f16747d34fa9802218527d3c56b0ad2250407e847d00813e9677c8b1a9ebb3d747d1cabb0fde2c2a4f6c52f13d9395e3788e569f43004400e4f9f8b122ba27cecf4d12553e6e0f88b6696832d04547831315792d0659b8b4082bf1c9455240b5816a057a7cccb2b157e1fdc58749d993b22aa43e28b269f2f0b342978c3c9f2b3d945964f93962e1ccc5944f91959a163c56f4f8f956a0e845364f8d81ca158a7c5c3f307ea004a1bfc37f0fa936065948d81162d221e15088869f130fe41fb80129f0f) (q (ReplayFast.packedGroup 6 0x2d40ad89058f3e1c22348c7d922921f720adc0b50df2056c32bcb170fba241442583eb173220ea0adc0b500be418c0ad8221a1c23e5c5cc87dd0fea0fe47888de082b702d4110884b02b62e643ee83eb12dd088605a86b90f462cdc3d9415b8d721e8c3c5818280bf017c87f40b58d723dac59890f10cae056c1108ce70dee02d46348c710d222ccc2bf9073161d339e1108f6b1662195c0ad87a50e1931c657a87e715d131a65488b3b8fce2a12348c6910fce2cea348d013149d08867b58b310cae056c87886b904421bdc63487e90fce1a445978a4f20262a12348cc7115de1a445454c719d9e339c348c691214e417c3e98aac8d2333a481887b284433dac35c8b3121e2195c0ad8c690fce27641108b09153a2c1c5748691150931a68838a911677404c52d42219ed62cc487887e904422adc42585fd0eb238f448e42219ed62cc432b815b0d7208847c88a8b20262952110cf6b1662195c0ad86b90442423c84c87b28443193c7b58b310cae056c38690f10eda276435c87a719ea399c1108ac313162b52110c691167629fc4f389a314fa290429782208bfb212c86d85fc8443118433d882b12fe21141b88b6f11c23cf435187b306e631a4110817b09b91a4633d82cd0d2214bc2bc882b12fe2dbc47087b3064631c452346919492403c5604657a1da1fa47cb415b82b62cc48788f6b0cae1a4459391198fce2c2287bcaa9200b1f9c54e4efd960e1f9c59046918e0a195c7f982bd10963e0435c869115221f643ac8999223e1ecc1888325084a067451e46918df2195c3f390f68caf17dc32b90f50fb21d6c3bb90048caf17dc42587d90eee1d64802415b9ed62cc437c865702b63e1a32bc6f90e0a43c435c8adf16362c9c5778f91159a2c4c29787e908c2110c7cb8e87151623844838c6917e20bcc3d9415b9ed62cc437c8f670e0a43c44ec86b90b923bf458c8af51642263450d90ed15ca441c548911915a6110c29782cd11f6234c24786910a8a152439582710cae01860ad80609dfb3dac59886f90fd23e5c77e8ef8a1ef1ca45824f97908243843ee8f6d07f224ba77ecf6b0fd22cc437c8efd16621be467390f10df20b3476790f10e0a1be47cb852f12fe3db448390f69f2f1ca456d4c7188c231c46344b319ed6276435c8f571fa2452c8978841229e45448799153166245543f28af515ca2a447cb8a5aa2ab2bc45468ae114ae15e48095153954a1f9455450f396461f945934b31a29e1ae487991530fca441c54887b306220c945988a3ca2a72bc45468ae10af21ecc188832514722cc62de81a91661454680590daa29f2c743f28b20a1e719ec87987e515ea2b945488ad30a5e0b34230894aa1e72bc4546912315c23de47b4857911c2241c2b08c710f653dae4ec8b25165a3e5487987a51ed5453618a8a74a1e7453452c90f115e62c7c33d8b2d15c614bc7b590f115e62c7c55386f715a211847b690f3151e0b346b289e0a29b2cb437c8f6aa25f44bc3ec514b816a1e9438451499d5a28626a6c5d71a9a17728a3c2cd02094516072832105fd434e06590d2a28722741bb514187d20fac41d4d3d9a7a2bca89fcaad14c2311c513513d8a0e135a89dcabb151a31ac52b513995de2e1c51b51378fb217ec2eb850714321f727d5c0911f5544d63cf870aa11717ec84587d90ec61d945e985d8a26729b43398a6ea26324bc1e5896ea25f3ab450c807ea0170244047876a9e9b19ec7664ead8a163ab20bec7dd05423d3205ac5f710d6402c845817d016943ae3ee82a121d53d3678883f91e9944b63b18d1ca25740f407b8232a2532c54893c7ed156944960c0818b026d448e7bc910d151944860c387e2a23f0fa41f58998a23b0adc20e511b802a3d360088f4ca2332aa45728af5152214bc1668832816b17dc43585b1016a155288bcae515ea26a453b511589a21d8c38d5113a19e1f6a887d10f163d44462308f4aa1e743843ee83f9107543861fb87dc9e9731ac5c689e09e670fd41c3808884b71d347a590e10e3a096c7998dc5200e0982802c5d90cda2f4e0be815d200917f62fe8bd30bae149428f90f28bfb3f942fe85f905762ffc61a4fdf83020fea28bc7c10a2d31c617986a2920b433c54783c921e21e8435c828318e2177c3d18a75168224142fd8b2e920b2c7c3398af315c614bc55382cd164a1f14475890711c2223c50b89d313123f7c1b98904a21f31ac54750cf87f20fdc7b6883a9d9b1f14867405f8c6a017c2fd82870fb21f742928ecca21b0b34475510b87d23c4a87bc6b90fba1f641f590f6a2130cbc4c9510795ca15e457a5105941602744f9510387e23b6c75a50fd8026005448c50f18c8643f487850fba1f62b22880c01909ad43fe2fd8c70a1fb43748488f6d0fba1d6c7f350fb96222b6c8308aeaa1f32a8454c8a951eee2ef287bc73f0eb624740098011002a250c4919081123143d604880930eb20fec3ef4c35a00a005461a4c719eda1f643ee875b0faa1e8c63885d70cba43ce26684d6a1e3190c86e8f6d0fba1d6c8738e80a1db3db487650ef8eb63fa61fb87da9c7315cc5978fe90c8638e2876c7d90fba1d6c875c3f91331439e321818b030e439c2ee50e994a22ad46358a86a1cf424483450e58c6a17f40d3866ca1c70d6c2124cdf99be022a2e9c74d0ba5438614186450a513d2e03780711e95) (ReplayFast.packedGroup 6 0x348c55a8a8715d60f2c166852f11aa37dc1b0812b14a22b242308f4b05063d9a6fbc31115d614bc46a8a330af603945c3889510be158423085c7159123562dd85bf159228cc23088d49a4725cc1cb8ef91a4619cc3e0890500be14bc6fb835906c2399c475888f120e04ac83c8577091d04ae293882f0cce04ac6ff84b30862400a6fbc31100be37da2e3c5270cde199c0b481ab0122171c3c34df78f8233143ec875b0f3a35d41fd8fcb1cce0604335866f0bbe149c46d906d1bed3be64b98397120a017c77c8d239a461f6277cc5730b761f042df8df70622331414183c91df24086297867311d6223c4838b87091e29f2482cadb0e520a0c56f439792e6017c3dd85730b76169c2df8051072e2a8454b8a9f144a3ddc54a890515261e746ba8cad005e290a482c7bb0b762a542d38a990b7e28940288573120a3e8453c49058d7e118433980e518ea100470188e1148607a447e908b047d0e5e4b98905072d3ade297802f865a00ba656c2bd0482090c0de8eb7195a109a70ac79d1ccd37de51182cd20e9241666282831eda212c482439792e6017c3dd85bf0b4e16ec7d08e1515ba2c4455b8a3515122bb45658397059a0c742218df71ae938563dd85bf0b7615cc327902115b62ad44458a8714662b2429780e5059a3ffc18e84611c2940863dd85bf0b4e16ec81087c10f7616fc2d385bb0ae6331414187d90eb61e746ba83fb1cce3f2c0c390750bb2177c823832911b6348a810caad1456408453f8ac115aa0c7416686bf170e0a0c3ec889315be1cfc5b78c58a0eb19cc5148a2d0a5e35966b2848e9f43331414187d91eda0fdc1fc8d0e93070c4c18b8a2692e71dc47d0907120ea260c5a487eb12e63472845c1c5173d41d67d08f98a0d30b346fd8c6a9d0316ac7408187031641a42ee50138fde411a7d0c7d90eb60a0c7b687dd0ee2343c1f58e7da08e37b63f7907e9a1f004400a8e4b227a01bc2728e7c891f19cc22186bf2102343c2474d4d8ce6110c1614ceb952e2b6c56a867319d52d861ce8bc493631b34528486994ae2a9458e8b1514e62aec434913a8f2703f45b042c39b761512033c2d71ae9017e02f879700be1e6403387930585019e02f879900cd259e18a832d14451a464a080111ef505f66b281fe80cf017c3cd879300be019c83a869080cf35340be8e670f26017c03387071bda2aa45958b1914b62a4453b831503e226c48098abf10d2259a6f6c05f0e0e399c71787c11bda2c5456d8a51150e2bac2978c3d16263f1c8934ded80be1c1c35c87330ce62a943e08c3b1bd9019e3c986b90b923e844c68a1b16562c645728ad315ea019c3278c3b00c13e863c9817d1a9a399c02f86b91f422c5456d8a9f15922a1c5368aeb0f8211841ce852f12962c4c7e38ab506263e646628fab0fb21d941fd81810a5616fc51980e509193e866a687930d72422c3ec417d8f261f640be912d21d505f64e4911502f9386e3998673154a3de452b8a7315761f041638e1a9f131cfc7d083f907ee422c58a8adb153e2b245368aeb0f821184163852f12962c4c3b18f111f12423e0088918a1171cfc3998673154a2bc47bc8acf14e61f0484082c71ac941d684885ab20bf38942b4504d8ce621c27d0c98d14362cac58c8ae515a6018457a4f69a22e28f24b9c8990fba1f644b983eb07d21d8c705c0131f412d5e3938acc8d231f7434887d921ce387c1508e8080c314bc22185772102241c39b873500c121c63998aa515e23de45678f6914722a343e08c75224623822fcce3d002a004c0088e0a8a27132c2fc85d680cf2c3c57a85750a5e19cc5958a1b13ae2634569844308c2144c076887100ce18a431588c1117e23f45d08b9f210209c45ab50138fba1f643b1911e9bdb295c54691231bd9403e56c87eb15c13f1e3ee87d907d20fac3b18fc5802243f27d9c73314ae2a348918abb111e31aa7cbc72916451e4e14187929f0f217c42e4f6b8aee16145154e77837a00fa6a6c79d00bd01865f08c3f00c2152269ac5a7183e15a40518d4c898717e426185d68f27017c3cd879292531fbc55547938f26017c3ec875b0fba3db487887030dea1c0435c89051a6a43b47cb83f91f123c4400887ef125134d639f8d351d9e3d9c4ec8e771df23e1a3c9c05f0f36017c3ec875b1eda43c43ee86f5120a1e4c87683f91f123c447e247938dea1ddc3ad873f1ece276438187010d720fec0c0866f0b7e34d47678e770f263be45218a9514f23ecc5494ef9859a3c6a767cb1b1df22c8273bce770a5e33ac7bb4e7790561e545b7854f03fe41e2675caad158229fc8888a48920b0fac7e3911e816b004400a8cea80bf017c05a82831bc2422c4824de1850637845948b0d0fee2af43ec87dd0ec645026f0c2831d9e37843ec87dd0eca1d8c736c3eb0026004400a8ef312512cce8a0904c816b02d47e88b33209a056c8a04b33a22a017a32bcfd102b64132110c57915c1056e1f483eb223e004c00880151cd902d6141805f816a1e840ad9135016a2ccc37b8657016a1e8402f90f1165e056c35c82211ced3d7e54e8f3d8fea2a4a73bc7a31ced2cce05a87a102b61e7c386415b816a056c38286ff226e38e46c091371d9e37845998b1d0fe22c1a767c7f30fea2c2a6f0d07515652cce4208b3319cf2a3459bc7f115092cce7af8b151dc62cc63d18a7282b7)))) (q (q (ReplayFast.packedGroup 6 0x2b1c4c78cc1149d099e57487ef155d064e16b8fcb058e220480985c681c32ab43f78ad880cb04ac58f826700ca19cc33d8b17164a1e7c07091151665038633d8d5080cb04ac0328b170f3e04ac1338b2d01c2064c7ca42e3856e077c69c4193a22a3582070c2831852099c3b6812b15c62a9c1638af30a5e1f044158b6f10662204469839d07fa193c58f89d313120b5c5e48a8f13d228ec07090a70bbe2b447f085fd08c215dc21d873f0ffa1a9c29a893303ee2012070c1a917922a3c5798fc70cda2b442fe85010ef611848a0842513c20d6c52c406584ce30a40958aa7058e2bcc5718b1f00be01942fd80e1141204462898efe81c317ec6ad839715a2149c33687d508361e1a032c685058e2c7c59687c1073a3d4c5718af30a5e23ac470882b16de20cc423888111a60e5c56890a70a4e28ec81880c91b2636744d482df05c6296422285df0be60c440e2868f00ca0af433680e10486064c021811084cf04ac58f82670f923364614826702562af45798ae300be351c2fd87c9154e0e4432782c7163e285c4c485c91cf62ca46988b251b9a1cfc3b2876300c220ec5688fcd147625444408b5d07ae30cc5474fcd8b7a067c3354e7b8bf60e44163852f1ab60e5c4198ad11102149c4a886670b7a28ea133c12b163e099c33d8b25184f0a0c7e84b3f8b7a149c59f48639046209c400886101860b7c171832703a9099e0958aa718522bcc02f8ae3058e2cb43e0852f0f2a227c2a7883311022af41c88b1f0b923f4473d8bc9151e2d0488783cb179a309c4af81f70a2e13e413381d510c634ec42a80ac9cf72b8c163839112a228ec342898f072e2964568804d0a4e16f47e384b31cf612d27d6c3cf1f593f1e29385bd208536063398b0d157a1fbc7614c29825630a47e3876d1eae1e7c6f08d809f8f35945944d2b819617c42a34cfd99fa1cdc4128d2b1f43032c2a34c2982560b5c55e8b0d1a4604ac5538abd165e2c34571828318510e962ba83a49e7f163c79f4f898f6e3e227a7c9411e9d1e4e00b87928faf063c3eb4f9b8d7e4202363c6c71f35174629885d08c5b1d74744862d0fb2192c7d04fb38eba1f6431f87db031e3e86443860680571b0401543a5862e0e92030c6d100c134563e18d1484b739c412d4ea3829a3a8a7c4c35522553d3e47f8f4e9eeb1a147ba405d8d8201721eec3dd20dd3ce600a8fcc8faf023c3eb4d198c9234620adc15b199100be2c8802e9df3166c79f45d18f7e17422eac3ad0ba93aee3758eba984f0b146134ecf8aee418266fc76519bd3ade3208e3c9d070adc86044f98f8213e2722c3431e71386e31d8da49bef15f4741439b87fa0e6a6e6c6350fb12d0616b8b4088671eb46e641c9886607220fac82510462d2c0fa88009acb3db46b0d1410fb9356e3e28d5185062c92032c373142e274c4c481c5039607440e98a59104a208c15e88011a72119c51d86a30d3e158407180649a730d6c6a84d35819617c471a4d238fee2ca266cc6731d8507d63a281f50d4131ae3cf8a9e98570fe474a4c29825629d458f8b250cf61f141638af30a5e20dc44e88eb111e3b3444088d30722285c4e9898917922d04547839f079634e44af8c271b32039c1ba81f903ee18a43288249087d2f2686787dc96c30f243ee49739ebe2a9a4a5cad90fea2ab2095c7970255241681b8a8891f72b545568a2b07ae29fa46ac787192a14a2438c2df1d9a2202095c799025521a63ec87dd1eda1d6c74045f9950a31ac52745c795662544518453b8a7630aa247c88f076112362df840186c21eea1cdc983063a288204ad01f012a1c821cbc5770a5e19cc6b2412b8ee225cc09585a70ad6389466c412b825625cc02f839708022c441cd884115d62b242308b150d8a2b6c2978a9f0f822a1c166894b1f8e2c4a200c12b0802301a20ac5bf06be1eea200c397108225cc1cb812b00be100424687bb198a1f641f484150a0217e2246c6730b7e21c2200c973072e017c1cdc5bb0f760d7c1ae804f198a226471e83e91c8a1054258851b002a400a1cbc12b225204ac717812b180e0e5c095839b1c4204ac3ce89730c9e17246628f890fb10e6e1cb812b12e6017c82685bf08010e5e0958c0712e616ec1cd839712e616ec095805f08031eec1b083590e6621a21cbc12b072e301a1ebc2cd063a30a21cbc9730b760e5c1cdc12b00be1eec3ce834b1c350e5e0958d6107360c4433987c1072e04ac1eb83571f650f5e29787c11f96399c41988811aea0b7c0648d5a873725cc2dd805f0f750e5e652812b92e6017c1cb8311120a04ac1a38e8506a60d741af8d351cce0e6c54f8a8715d629b45198ac901ca0e74246439b9cce0f5c1cd8a991eee297c5218a25152a41b401743d795da41b4200439b8ce60e6c5618a6716c2292a1cdc6730f82214c297906d106623ac83a88fb110222fc470890720421ce410f89c5220a369c1b9848f07ae291c1cd8a6288032bb45378a53146a3adc565412b872e25cc02f84010b4e15ac69a8527025619bc333816902fe06aa200c4011f4225ca200c973072e2414188805f11aa2a8454f8f77152629e433984010b7e0d641b0812b14be399c5219065152910065498a991542017c5128401152a16ec2e344018af6110c230840118ea290c470835717c22f2452f48d591aa0a0c76748d592e60e5c482831100be) (q (ReplayFast.packedGroup 6 0x1abc10681c120a63af20a6c6b31a821ab2095c6af0a161aca05ac14d0c6a331409583f307ea1e643b88f551eda0a0c7c580b49eab1e643cb814d0c6a1f640958cc5225a0fd41f98f8b002a3f2227ec4fd0cdd3a062bb86009cd71c0c2464d458e0e0d2c3dd4cfd955e29ec51389b18a5e0efa319c51f0c661e1415d84171fca19b2429c85313622b22656c703195a123402849b193622c4250aca150719335e48f8d6f1f8a250c477868f13ca14bc017425b84b62a925b6c35f035233f24f4c881179921a68648a80870f0b144f4425f95ea2b94569852f0d8a05f20a5c25f02960e1c824808884bf023c0488cd6829b0534321812b1c1a1e5c3ce8b6d04be21a47fa87dc96db190c3cb8e4116da43743ee83f307e21c647358e8096db02445b683f51a8a402a12fc09104bd39ae2838e6a9ea30ad43bf4b699302272c5078b689e6725e44e18a0716d13c46020803d0ae13b9618b8c4689a303ec1a684d11a2d3ace1598eab840e09022fcca9d0bf22aca73dc0ff128139ae7dd85dc9cbb28dc3948a329c6338c4560858d145138c62c485971455360625984b109ce14b26b2c5dd1cba17625cdc7991a3928261a58c9093ab032472c44bf81f612fa268c2f706150f1e01e803f061505363d68cb713aa05341f08e7b0f2e2bd47358ee4870736ec5e5414d8f3a27540a687970eda1e643d68cb707c228248858f6d0fba35946ad891d1332188c4628fc5218a17bc32d8e0911de27146c0414d8f3a1e647fe879913aa1eb465b879707c21f741c1814d09a2356c1e38e310c462e6c7558015218a1a3c4a088c50bde004432d8e09007623bc48f835f0b823dea1d2c2c50a5e0efc47088e710f6213c1d2410d8a5e0432755c14d00263e2c6a24ea38df632fa73dcc511eda356c4a14e6b829a39ac6a289429c6305347358d451239231647f8941118a25ba6f5cdeb04c5364e23390929b0328e46288f6d1ab6247a6b2ca7318a23db44f28d5b8c8e354e1fa87dc93ab1e644ea4a0998a23db4504868f0c8e1f724eac79713a9354601c8035006e380a268c383029a26641fa8d44878f0e0c6a38d451f8a0536268814d078d35160a590491a89351e1f98f8b07ea00548474d45811e191c66b8f3299bf0fcc1fa892e99af134c84144d18eca097466f84d30e450e0e3228e6b09a21d8c1c14a0987e643624eaca091f31188618489d5061d0e2e86982dc84bf023c0a585d90bba139466b8e310c420e2c0b68ea304be135c00d826284bf134c12f808894131e5c3d68cb718a21dc47b68d450c8e28226a2cc510fba0a0c7c583f5016934fe2138293084133f62df8bec996f33f465b806514ea1e9c3d18b171ea234ce6b28f6d16b645047894cfd996e019467e4d23848608fc148821899fb29d466cc7a31fe532de0328d74973719143238eab17362792140c90713c1096e3998aa88327312c5c183d681030b347c38c4a80cb019431a8193163e019404086730cf62c941408b170c8e2d6c3cf8f570eca0ad46a9825a8503064c58f8d810103064c5978b0d154e2b8c0328cb7058e2bcc311864516b64504040879f1e260a043e28b9b16490a065948b17050214bc58f89d3142e262442e884517e6217c2348d3f19fa2d2c0748a8f1a6638ac592408196b60a041fe82c715e614bc58f89d30c462cb43e085ef1a7a2174422905711ee2fcc42f84690eb634ac4d48d3f22262a3c80380e90a22020432c4cb783262b8c5868af3154e2af40328b1f1a462d6c55e82c713a6285c4c486230eb6444c5478b41079636643e2861b164932361ae8c8c8327019431a819288031c0c2004cad86ba32b42d14c29956a2544519419380ca064c3cb8c29196e19143238cd9123932de65b8b2099d72e0c1d84c298c8a191c6758c289a632a8c4948e9499d719cc5e48cd987d21f6c3b287991ecd30a63cb8f990c8e19143398bc90eb63c4c1498d45110e3d9a5e4c011002a004c3cc8918941324bc86287ef1331186e4438f12832701940c986450c8e247430d910b14122cce3cb8b208c372c1c55b87ef0ee1064e03281930c361914323877114131e6488d89c912530fa45cd461b8c361914323910b1d29186e16b82c71252186a4e2c35f0b823572494c92906be1e5c31186450c8e442c0088941002a43144a18013133200ec2ba852f0f823dec42285c108c223ba494c6450c8e442c347461b9eb6188c3228647221643144a1891f0d1e186c4b78923868e0f9c81e461b8a5e004c00a80110c36382440c839d0bbe249482a89988d1f004400a868e91df004400a801312451ff63e28d988d1f004c49f45fd8f2e2aa20c9c06503261dc22f9c391058e25444c78a1e8b8f1e6471741939eba064c29cca9d05b71fbc54942678f322a7a0c9c19305ae3f2c3e082c70c461d3432286470fb60f2417b853904ce14bc419879511d6234c440889f11c2145c27c8ecf048a04ec2e385130be61c042e08cc10f760c441a682db174a0b7c39181c50176134c0e187990f8214bc3ca854f106622044e2901505f6037401a80b91d6623bc6cc45f392522b1a2e3c2d71f960b1c4a88f55135114e63a687db0a720fec14987990efe1c0c3808cea8a731d3471590df1e22435a0c9c6230f32064a289ca310fde289a21dc53908ce21120c9c7c1058e0384133852f106623ac440819311c2404c7678ab3160a) (ReplayFast.packedGroup 6 0x524106904b1ab6135c4bb8e0d07c2418441d8011002643145d88ef289af135c3ed8cdf87e6337c41d87f52189135e3b4875320ee20ea0a7c0111aca392c008814f09ad44d65578ab9226a2e1a3e2cae9150a2c245598a31160a0b343e283d7226b19d46fd50df90be1582801c6e10d593eee2cc8a2b0b1628c2719c0f91c6517e62fc8b068a07062c0c38503080d0bf654290df05f9364e0088fba87ab1f24761438b97c221ec1c5854482070b3435a8d930a76040c40081f907aa039c18147458e8a400a897c1c1042544b60f8822ca2570af45fe91279a7206f410c512195020c64533511b951a0c645394fcf802a3f3a13ac27504c518a62348628a00707e42434f2184163c82737c039006a39bc4db41038cca200407381028c5318a46c34fff9ffe2a1a089cb0d15c62bcc55e8a8f14ea044c51d4dc38dba2ca48018b148dbb1b746e18a58a1b3390c5948b150daa2b3a721ce4321b22b4288bcad108862c5a5a9cad916a62c12080c0190201444e54b858b1539437e54e8a8507962aca721c6cf21bd040623981008c5718ac7214f1d97463c721c9c393104944463e28675108944063d189e4a1fb27945f78d6e9f9f00440098fcea13f0074303c7530c0d3afe3cf8fc481d700d40754e8b829202d43b286470c8a190c14e82991f92315439186ef1d15375e3cf8b3482cf059c1e24c3587d20eb41c2829b0fb5273658386c9158d1e267eb8acb0db71b5458845db810228ea0b2c0530c8605242e186470c8a2fb40d7815d02ca01bc0b487890bb644044e646038cea3b322ffc7251d8513368218acb0db62c720a4c4cd029217fc31a909e8bff05242ff874d186a180c3ec4c358bfe1e843cd89291fe5180e32386450f421e6c86445ff8f3605243d08ff31bae180c2ff8ebf109643f43ec87591869430658287e71631423e7e08d329baf05243d0879b1fe6375c8608ebf82921e843cd8ff30c8a191c6998ebf0eb63f0275fc6470c8a05243d0879b1fe634cc3ed83e91f81375e87e81490f421e6c7f986450c8e34cc6288fc0839f01340e74c359c7a30d25e9c20b1d7d140e28185dc96b316dc6eb486b8692013475945f793c636b44ef4149899a1e6c84791110bee18d42d8886b0f422d642eb84cb1fa219ac0a4892917a505261f08148a1d343a454f51118f3643fe3d08f56a1db01345bc50038dae295a66acb1918022c825a0cb41167229d2508d01d14222882281c503086a3592263c35b19a9053e03784c70112053a7c5cb270cea2c6275cc475086d195e5438fff2005134e02784ae899b133432b874d09a61f626bec3e90eca1f7a32bc7a50f36195c58b8b290e6635f232bc4d3099a0a0c3d084cd0f363d5c2fb8b590cad134e3cd86450c8e18d43d090c9099a24a4269443b8cfa10ea269c6350f361e847f944cd9f161e843cd84cd1d72134c7ca4eb99096383486e44d39f163ae42fb84cd1b721e8426987a9229e43b43f28acf14723be453944cd9f163ae42fb85d710d61e843cd84cd1fa13bbe7778ab69d733e2c87e8eb91f161e843cd8ff321823d5a75cc79b1f161e847f990fd09a6017c75c8f56a1fb1e843cd90f19c1a3fca86ec7d90eb238f468750438d861b2456744cda086149428f84d70fb21d6c26681870fb942968059120a08721ac2fb90430cda16d48524eb99d7217fc86e50c1909643027b1c79b0f423d8a876cad314ee3be451e50e78572077412150dd85762352860cf8b0bb21f740c387d90eb2343a7ebc6bd0d922b227c5c7a10c6a191c322879b2192423c3d086350f36442c7f94f638f4a3dba716c01304b23e2c1c24c7fa0ee3f5a269c4d30c5a1e947b184d30ea64372269d0c1175e43043ae864521221d7471684d3090a31fc62a4e2d9c5a0a6474450df8db62b2286cc6d1162d435e59586cf163143063d290c118063d8a869c7690fb1433e5288323150d43063d086450c8e18d43cd90c121933f045ad50c18f3618d43d0909392ee3fca4bdc76912f5424632286470c0d423e3d28f62a1170ae43c04ba7833a2e9a840c6d50dae291a83ac2091e4141be3a98d1ca0db0fdc7654df39be63602832c327143d418632286470029414e0088015007541068208aa0a09719141b44105820a11843c78c74820b11840f8832101ca04144f0447f8dd211fa6d5c6471c791d863b0897a98f3082c1a58dab18f13f8654c8a971eee29e41df8a2499fb33f45564e2d8ec21c8a106cd5b041933861fa9052841b02d410686e918a23db423fc7531d79083605a847f0c86191410686ef19c238b482b801099c3006c00984850ed23382716c47f016a0834371864520ae412a1b6cfe114d9083623f8645016a0834716801107e60db2106c0131f161da41064e2d88fe191405a8e2d20af0fcc7654e2d802a3f1a23fc0b51c5a418423f905706d2004a82bc0b50dc6418405a8e2d20ae412e00a86071f8a00743ae904aa0c302d47168369002138b61f98e2c88ff11fc009905786d202d223fc0b51f8e11fc7e48e2d002911fe3b3847f0d59414e0478dea86db40841b6504d8a1214343564deb9bd60e3281ec0111f8d40de14a82910d5d408614b829b0d5d40563aa8e78a0072bac54383b114653f8656d8cc518513f2e1628dba8d571aac3c04fc9829a0bdc38c86ae9f8f00fc02086b29f7700540098f10998b29b41628a86841b))) (q (ReplayFast.packedGroup 6 0x186c41d8651165a2c9408986350fb21d4c7da4103822618d43a0865f02063ab43ec41038e82044c31a865f2096017c08184c30d1e18cc3fec7c921e51a3e26181910205130e3a081130c6a197c825805f0d1e18cc2618ed302051a3e26181030fd22aba261c741022618d432f904b00be1a3c26186338eb218cc3ef44c3822618d434788410e82197c825805f0986040c3e489d902921f948a791531ef22a3433d9123059a223c47087fd06320c8c1928a7314ae28e41da90b51eb20adc7f247fd82922b842bc81130c6a210454687b3166a1b2c8218a570a36439403982b703be34e451c87c581ca0bfc34e85608d1f197c0818f6d1fa9197e30d81130c6a197c03f85031b25197e081861b0226197c12f8eb70321197e3a081490c36044c31a865f0ffa1f1402f868f15aa250c5768aaf07d645440d08923124a292c36587b321123f648538ac2924b250c08981a107d60af43c68c3314ce28b477c8bf91585248e540912106461e34525468f8e82044c31a87c500be186c32f87fd020605243474863944a0e1c52f468f8f9227643ec87dd0d1e1cfc3b583c90a5e15e44918eb71d2a23fc009891d12de0b34829897f111e2494188832310c524965c387b3123e1b2485388ee92470f24777892f152629ec33d8181059a23ac4478907124a1ebc76b8c59124524965c387b3144e1b24491c82f1555218e6068d6e8f8b197c3e247fd822618d44208165125d1f16089861b0c6a040c3ec87531f623adc00a801100263932347c68f1d6e2ab23a0c61b0cbe1d047b68103022618d47068fd48e83356c08986351c1a24ba32fc7e90205141e3978731104d0dfe1f887dc84bf00540088013124906463f48ab8829f2b7c2bc8aee8207186c0898635020601fc3ec85031b261c642838ff51d5a101c2ee85a907e23092081c14f164e0dfc590865f13b2040c7b681130c6a130c554867b02922b9457a852f220e2cac7e886c30e82210454882cd11d630f412f87b3120e296c28d8319064a2d9c8728a77147a07a4039804d1d05040e0a7865f1552276430d814906fe044c31a805f164e2c8433d8ae515ea14bc88389d7131a286c327899902e6059454882cd11d6223c47089070f8a1db43fe8abf0ff6436c498873f02061b2c3648a5b03222b4a3fec31f07ae1ecc51e86c9033e20bc56947c5a2a23f4232fc14f0c36356c4cc8f6d022618d47068fd08cbb1d643be437f822618d482587d90fba1d4c0ad414f8ca2186c08986350cbe0dfc89b8e23002a004c0a7437f8ca2044c31a87dd0bf6197400a837f1ac9197e32881131b9a18d48258c0300220054009801d0fe624bc7068d0e8cbb044c31a85fb16a23732328c1130c6a1f74323c5fb0cb919161c88d3b10c5190e3ad87d88c37044c31a8dcd05421f722e9c49115a5135e1f4841e841b3f6c03f41138292044c10680b51d121d743ec8e8b21210836106811309ae3d5c491828289af044c6f086450c8e2d6c72587c50ba64152106c1131252186c63f41138292044c32187d90fba0a842818d931d5a3db410683e118fd044e0a4811309ae02d482586510cbe191c6d58c031f31197e00880150026431423f9059133119464bb8ecb0ed20a4c7cc86e90efd135e0898f571fe6135c0b290ef1eda423a26bc1130d62135c7f981491c723d5c3fe892312e6017c65b89d921ee31a477e82cd0ca230d432f87e716720e5c0fe8ad306220c8c1928a5b225628f261acb0f16121ca459cc7a72181194677e8c6921ee1ac47f98f571672197c3f3852f164e29dc33d83191d9a234c3d986cb0d92296c56982bd10923f0488f8c33147a3da43288818986706748714b3995b22c3c5848a6b0a5e19ec1ce83191d9a1ecc44086cb139a2e941c38a4f038a28c415e8d3892e743c4491c6450c8e43223fec1131fe6442c7ab46b198e22bca32fcae30fce2b9226bcff31eae424c8258c031a66191c7e041138292044c0b284d7016a412c836847f0022005400990c5003a1fdc491892e89af044c0b284d710820f9c32290010226135c420864507ce1f6c358876b186a052465b879f166a05946a08e390cbd135e0b28c7f1eda43bc72541658c8e30ca089c79709ae044c3fe8165109643720b2c1130f3e1ff44b984d70292059465b4973a096300c4bb87dd1cda45023fec14902261e7c71c84d70c8a191c3588cb70ffa1e8c0c1910b1e9e3f14490c1fd12391ff626b814902261ac465b879f02cb38e43d18ce702ca1fc458a8a731dc62c720b2ca6b063205923e2c6470c8a418477a46b18c8e19144bb90611076004400990c50fe2427a089c1491c72135c63f87a30226300c65b8b390f3e0d8e0b287f5156e07f455a411398fe1e8c0a48e3909ae188c32286471c96044c7898cb707921e7c7af8b391de2399c7b381650fea2ab44d58961157227bc55b87fd14f5059658381fd1609044e63f86450c8e392c3ad86231cce052471c8ecb053a30540898aad155e2af455c8a93156a14bc59c91110f66116435c86b0822731fc32286471c961d6c765829d182a0f240a48ebb1bfa0d8c4b9816502261fd47788ad90a5e1f1226bc149041a1e7c71c84d719be38341d686450c8e30d471690611f8a20ec4628011123a1e8c771892099bf05241068c7f1de6356c7b68cdf0fb93bce0a4820d18fe19143238c511c9720ec77b90c489af) (q (ReplayFast.packedGroup 6 0x3cd469c88ff033a00fc13e8426807f013401e82bd06b63cd469c8205007e06740398c33084e062c0b5812e807f01c429181e7089e1aac257403d86b6013401e81dd01e61bcc4928e97032a01cc05982bd1e6a34e40eb88ff033a04bc068803f08ea39da0ebc5230eaa1e02059c04d01e61bcc1ad8925016603442ee801108f21e9c3d1861b0d5902ce3d181dd032a01cc079835b009a1bcc74b81d70f4e02cc23a8f9c83af113c2248f9c81671e8c079835b009a1bcc74b87a71f3a02cc02680f30de616dc2de87a71e3a3ae20cac0f30de6075a079c7a301e504a61f5842081e702cc2de85c1007a03cc250849d1eae0af445d8c4501e903ce0598201025207740ca80f3012616f42e087410a1e03d469c82e7185908060ee819501e6024c05985b70b7a170401e835b009a1e9c32387410a1e01c428c824101ea34e42578edf037a0f0a0eec03d06b603540d18cba832b00f4026835b033a04bc04780b30b7a17043a0850f1a7203d417383e5174d03d61ad804d224e0902079c0b30b7a17041ad804d01e60344008864705621d041208d4119023d5a079c0b30b7a17043a0804d06b603d405985bd0b823d5c01fc35b009a439c039835b009a0af42918bfd095e112401f40b3807a0d6c0268135106a02cc26380d1033a1e8c079819501ea077410082eb0402065401e84c7033a01341ad813501b21bcc3d38925002a384a175c49b16f212c46c084e721ce01ca100c03d009a1e8c41a849b007a131c026835b026a03440ca819d01ea010423a8015189a0baa0eec56f08e641ea0ebc1dd056e34e20cac2d71aea1e8c01e804d06b604d406888350e823d5c1ad804d057a14741208d39096606f4238803e81e71e8c01e804d106a03cc24d8cec823f2c0c57c873315fd03ce01e84c7033a01341ad813501a220d402f80f52136013401e84c7033a20d407940f583ae080400940f38ada017e032864c807b1e8c01e805f01f2047c1f4888d128103c6324856881670d6c06a81a319a100f602f80f901ea047c1ad804d016600f423984ad1e5e047c1ad80f119a2068c32340f186b6035408d8972807b00f40eb8201128211dc25684ff032902ce07987070e0a02cc0d48f568167017c07986ff01f21c1408f835b009a334406a8973089202cc0eb8201128219247768d1c80bf0d6c02f80f701e2035408d87a30c2e18cc28d852112820f8c4b94633823e03cc02f87a30c2e0abc1f3863f1f11185e079849b8e0e1d02078c0f30e0e1c1408f835b01e2334202fc7a901e61c1c382811f06b6013402f8bed01e306a4328405f81e63d1c078811f06b60134048808f031606740c68cd101aa18cc24d849f091210d434782af00be420c1d7861680bf017c30b869987721082347c18b09da25ca319c18b12e61c1c38286330166112425685210ca118ce0c58973031a1c1c37f8705003618cc328c7a31ead18d6298852f15cd18ce29084ad110619a2079c0f1023e0134079809101f206743d388df0c66006c70b4633823e0d6c079819d19a203c407b804d05d70bac69140f381e2047c1ad804d0d1e33443288633128211dc67684710a1618d400b80f30432090420b87de8c67047c32880f106b601341588d390482075c103863301ea11cc2b38f108d1f03c408f835b009a036406880d502361a64059868f096211c42398941020e0ac475546998036075c3d38699002618d423b8e128d1f02cc22483b500e60adc34740f1823e0d6c02686f3124a03c44a084790ca212cc068850110f207b408340f18de60d6c0268e97023e03c40c5819d0112334423a80d5096612c42738973876a4474039492584120ac4120492388f21464257450f857a3d5a092caff161639cc578411f86b616f408f85b70b5a04943d389230b960bb40ee8065084e108415883eb07ce25047a387a30c2e05c403985191a3a319c3b184c51c4a143a491c35b024a16f42e083b90e823d5c15e884917fa1e341f582f68e831c147ab468f8cbe090420e83050431197e049808f0562090417b841c8ca30d6c0268cd1096612c40d184e70c8f0ed479380728c670864049808f0c6518d601e810703ae080c11f43c387863a6c3c38d1c8c67122400c81068c371d7c68e45dd81e2067465d45038a0214343374407863607c45bd8c1082b70ca41d085e911b505263cd80b482272abc2bc8aac8223445c5714103955a1fb457040a394f62ad451382cd2269019608980650c6a052405a8fb30f2e300c5cd40658206445408881130c6a040c5d780a302921f643ee87650e9a20ec1fa850300ca2cb453a87a71f2504460819115022618d4081815b080e040c08986350222309a203c283022618d46be8eb70985061e4da877e82b7044c31a810302221db40ad87dc8147044c31a807f041a364c0c58187183e101c2ee85a50145044608986350bf60a0c30d87dd0a06130c3f98111125d140e3238112898700547054397928223fc87e419f8f4e278a0b2c97f2195040e081819f16523db40b2419f82062c940b2876d1efa412c0898635226d0596081861b022618d441d81650a0601fa0b2c1030c6605946998abc82cb18cc081861b1076356c5538165151e0b3432889d902922b8c579852f164a130c58f8b2d12fe223c03281130c6a017c1eb8a3b033e20bc568839704ad18ce081861b107619447ca44c38206) (ReplayFast.packedGroup 6 0x41441d8013002a004402088ff0d721b0c359891c88bf0d943ea445d8026004400a801d020a20ec3d187e513310f1e47f8c551f9d0b9e4a088ff0e2e25bc082883b05520054009801100760af41e386ed0df2247448c845d13ca0d3c11c82e71d4e247a173c34f035242d4173812e88bb0f1c082883b0d72250447f871712de0aa43c543c7857a23fc082883b002600540088041007609041a7835b13ca247c5fc88ef1df22f5448e431b857a3062113c86f120e089c3ba848685a30b1c76841b591fe31542584105802600540088105003a1e5c4cc87331791041600a8013002204142d0845c820b1e6c1e3896f1286004c00a8011008200ec0da88ef0d22017c082892f05a235bc18d90c508be170448f80e500ca11fc45a891d09ce07c4473854f0c032d84180445f802600540088041007606d4477870112050b460da88ef0f3611744a182d11982247a22ec1b511de1c0400980150022010401d89ac85a3004c00a80110f3624fc020803b036a23bc34890c5078e25bc032879d116a15444f241b58f360f1c4b782a9002a004c00888a7006224fc3cc89190886205435c86e90e06247405a8d6f0ce622d42988b830f7e17a430085451a9a1ca439c81b511a60b4412f8ba1115e0a0c4f0862308be117446485cc9707005400980111ba120560098015002224fc3cc891908860f1c4b782a9102a22d42988c1b123a19cc3ce89e5058a1e5c4cc87bf16db17a4161481580260054008804111fe1acc05a4105878e25bc1548013002a0044020803b00ca11fc45a891d102a1e744f282c5020a250c3cd8797127e266429885e90f7e2db44778d4d17912db63cd89ad8b56240a082c79d13ca019445a83c712de004c00a8011008200ec08288ef0d221e6c4e290c5127e247c2a8c5e10c4a3822082c5570f3a27941e3896f08fe247403288b511fe00540098011007618546b7848b020a247c5b6879b0f2e43144cc87990c4a1efc2a88918902b23fc00a8013002200ec30a8d6f078e25bc23f891d03e2019445a82a90d721c0437a88ef123219cc40a894308c214dc5f88e031216039442f891f1bee2db4862481588fe247400a801300221bd448c86730e0223bc03288b505521e5c2d08999127e1efc29885e908860b0c014879d13c918563818c0e8aa3250c4778013002a004449f8531078e25bc16282d70552010401d86850886335c5b690c50bc20b0c32d8675123a097c3748d2e820b07c418a82c501ca04145c188c2878f005400980110aa20d1c1e345518f3615422d0c5a10c29154600980150022154449f46918b7620522a8c94111fe2ecc4f2892f0aa2247c19482a9002a004c008806508fe440c45a88f919ca1dc22a8c015002600441a683c6880f074420344b18e4a097a154c4a50f3612942b98013002a004401d893f0aa2250c2bd891f05521e7434842a98026004400a803b008215cc252893f0aa2250c2ba90c50aee23bc40a801d0af6247c258831106be0d341ac8361125e25bc4f28d6f058a0aa44d686fb0dde246448e81d103e219cc113886f11fa21ec5d545438a860b824d6c4a500260054008893f0aa2250c01d80410ae615dc47789038f32384a40ac7011be915462b9801500263ea2252c013002200542b986151076250c0098015002215e449f84a50f4a1e8479c44a5907615cc00980150022129449f85790aa1129641d8573002600540088041128212942b68ba6894b303441d8573002a004c00884a50c2a26b2252c5730026005400880410076129440a8615210d205629384ac894b15cc00980150022129448f85870aa318544a144a5923a154421c8573002a004c00887a913ca205484386f7094a1c1448c8d6f065e07446b98903101619c40d48029125e398c16e481580260054008804112822052606c83b0026005400880411282303447790870b1e166c49f8815123d303641d8573002600540088041007625042598527218a26b42c58bc1127d12c62b98013002a0044020803b0d72303448e8c1f10761af436486c30961307e60f88ef0ae6004c00a8011008200ec35c87990f36384a60fcc0d123a1afc5e44c1b8026005481e4c0d802223fc009801500821022258c4c31f8a23bc25884b308a2149c49f858b21892e9e00980150022010401d9087135a149c37584b296fb169460d4b7b94ee1f945394b5b8ace06340a64b518b5611ec3778569209a05340c6856c89031ccc58141d9810e120410586e702563c846718fc718ee076473d4b398af6064a4eccb79012233b40d5c6670cde05a40d549c18b7632324dac06515062ac457f8afd0e9a38724b9c06513fd237e312887980ca2a0a43ac79b19351876036861c872b139c5194393872a0e4a3a0c7110b991aae574852f15b11a3e03286168c6b17a432846178c2e18d456a465195f22c0c326c72915f9191e4e08ae68c67381c2a4861b95a6110c58c46178c6a32122eecabf0bd22ab22c0d03710e9046604181188adf081c44b450fa04244ba273c0e50b0239ca250c73516f912760028df680c7018c571449b8dfa2c0c58785e115c911d67188ac70b2228c21e1c3190daa262a175c6f118f108062e485730b8216e45678ae10886178479841dd831a017a0ebc241047e0adc0f34195995601ca079c879010e0f9438c40b395c6018c31a8546807f01341ad8925057a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9c3d78a570fca296c1dc8295083d1ebe8778be28be71a6c2f98a450fd242a22f9c69b1836293c3d7831117f229042f98a570fca42a22f9c1a918ba17cc1f580110a3e1d643c1841118b117ce0d48c5d176620bc5238065149a1e8c52d87bf0842109481687df199e0e9c52a873f0ef6294c521867b055e0b342f985a91495317615a83e9084931660d48421186b0fa4616c3eb1c46004260dc7e721511a6e1888a3f19ea33dc1988a1f1836293c5f787f101f6295c34d884122163c62614ca550e522942613c84108da30965e787da983f3b841834c1998320d9260dca3f0662287c67b8cf506222fe260cc3bb1d51303e3ea841120b9303615a8f3697f306a41f3829508492f8e4208eb717c50a561f388411d6e1f6c31f829500212fbe52787f114ae21041f38e1d0eb207741844671835216f433841b5836a28aa3a0c8e90e812f8e31f801097bf387c7158bd597c600425e9cc67002112660c7805e88ab126422a4bb38c7e2eca5e7c50d00bd2f261e487da85831084213829305812ece32080109757437c42e4ba7803634423a8c74f0ea200425c1c2cd1bf633ca5b8cb710e392dfe3ec87db18a2063c00842e587420b925bac34316fd2d6e5678c4116292cfe3928af8967319ec58443bf94d62ba451889a916ea0efa4f2c64b002125be5178a23146a25bc51b49ad95fe2a3458e8b2312df0b147324943858a0e0a49fc2c51dc919f633e8d1a925f0fac1f48028925b112c255492b9472161c57849218ada2d6c2b4491f88662bcc51d858515a1247651c859315c1246e7dd900c923341340a649039e0628ec571859115a123e60c68bec846b08d4213408d80e6186415b90b481172a341928a3881130224046808b002123ce2f48f3091df1bb464943a987520f7c21148c9835216f426348c5819216440e88315058a311c5ef8068916b0d7c2d787ba914f1d5c3aa801091230a1c210442f88f23172134c7c700ca2b9a0dcc7bf113a23b41bb83750b9a06e421784db04d2343240ac6750ce628dc7d98a3490272a8455b8a8907ae28d23bcca2d14962b0c56a802f15d51b4e57c86d314991dd62938c4484e709cc160433f867e345a38cc7531aa9117631d87de82b316f4026845c819f1bac409401f8396001c00f82dd02b2033a38bc3f707f22f4c00840879e42076410580870e32062c18546998c9619240144691806a00dc46189a28cc30d4434c460786b62f3a2f9c53702f9135675b892909870044258c63f1c310d4e1a987ba88ff2b3c51c8cc114ad10264ed89df142e33044f943c792a20e1c53d439787f20042154c68f106622041548aaf05ce2912154c2d707220b7415485f320cd0d3e5588da314990b9e16b8ab5155a07442978bb5227d0aa66148ada84bf224441b867321d108367d587db0a1a1f720dac443145101066768d80802b2a545618a2915822ce453e40138c760832008c1b51f8a004c00a80111c7e0076014891d002a0044009804104be0f1c00e41b58026004400a825f003a010401481b51239097e01486071239064e02284dc805300a46b7810510761b2c15487b3006300a46b781051076250400a801311fe004419a8031125d00ee3e1891a80630c44191869b125900a611e892f020a20ec23f8013002a00447088065116a08f4497810510760aa400a801311fe004401485e912561fcc12f84c313ca0cac3cf89191bfa2482014c23d125e005400880130062231447c892d04360e5c1c88029020a20ec195894111fe2fbc2a082a900761fa472587f31256130c258863b1286353c46d80bb123e0d247bd8661025d00c61738065116a14c4082883b047a24bc1548013002a004402082ef063e00c447c83fb1c961fcc03f84c31286064c48f8e4f12321ecc35c86d5167e23ba018c23d002a004c00880310052279412fc92f020a20ec00a80130022383a018c23d125e041441d8015002600440188e0f13c900c611e892f020a20ec03288b50026005400880310f7e1f0c12f892a8063041441d823d125e11fc11e892f020a20ec18f82a900260054008804111fe00c448e84090f6500c611e892f020a20ec1738065116a0d3c15480150026004445380310d22097e12f88f300ca1d343ed871d0e360df426a84e50fa91a4618f85310cf620dc3ca885d058623b42a78bf30b9a257c29a87b31dc612e421581f70d920022173c105107608f449782a9002a004c008862305ce24ac3f984c318061e8c48e89e50d2212c600a8013002200a411e892f020a20ec1958c03123a019445a8531007623fc49688c511f21f643e383910962254416e891f038a0d2411f8779047111fe3f48998869f0054009801105ce24ac8808013002a0044173892b07920d3c47c823d125e041441d832b05521c5c48e87b308fe2ec42614717918a00540098011020a20ec15486918f3e3b8c48c44b1910220cc3398ebe869f08f41e4894111fe0c3c89842e7847a24bc08287e9107508f617390c5020a20ec0098015002200ec47f8065116a12c435c847f09860af4120823d06220d3c1ad81c513ca247c0148691127e1e847e046918bc214c45f444b1928223fc38b896f05ce041441d82a90f660c6425845a1857a1bb45b544b193ca1e8c7e0445d8a4e1c1425942e7820a20ec1548015002600444a088ff0e2e25bc173801d08ba279418c87b308ff) (ReplayFast.packedGroup 6 0x38c423a8ad88b871a646a981048a2b24a42788e1f0c960412278c9290fb21f743b183eb0209051e0a3904889872414815855f177a0394514447f9c560fe42614463888e0fd41f984c2888f1f743ed8765176510b67a28adc8807109c62a842085f317bc5e541bb8ec206ea148c9bd13fa0222123c1a90b7a19a20ddc0110ebe206a0cbc30705222f8a092c62508fd00263278557184e100c2db8ae104022ca4327806515fe17843128f570aae3de42bf83fd0212273c4c28009024a3cb4315819701ce13bc5e884f509e2118c58e89770022067476e83eb0eba19845918d6f14e6173416288ed11d220dc46b88f50d0634ac5af86588013100c2e185b715c20804594864f00ca2bfc2f086251eae155c7bc848b0afe273c4c288e110be2f844748c6f0f661ae43d18a73058a14d46eb897703762c8c6b78c730b9a217425c86830cea00220ddc75d1836206a0cbc4030b8616dc57082011652193c0328aff0bc218947ab85571ef2122c2bf81251e5a039c22c819711a61ecc35c87a314e60b146eb8695129222bc57f8985164635bc2e688330d0610b20cbc64f04023d5c59484030b6e2b840cb8d351661065e100864f00ca2bfc20185b715c217846378f57032e11146cf419784022ca42bf864f00ca2bfc31284030b6e2b842f08c6f129e38d409280e70aae3de43158f2d0b863d5c24583fd0212065c42b85150cb223dc3d981bb14e6033401e883914ae22dc365844683772ca42bf8aff0c4a1784637894f024a039c3158f2d1426273c4c282c51bae1a5422388b9117a22c4412880505f2009c0e9824703e619e40dd4857919a317c4674197832e215c42c8c5f916e22c422381fd004d0496327855700ca0492613ca8d07ce309a62ac2931dcd170e1008b2906460c6452b803d14e5100e100864f0aae43fc2e142018f2e3644100879b15c2100c5678b1d18be23844838c5515e23b3c31187990fb22c5439f8f9a9b231e6c5708403159e16242bb8b0b1b622bc262fcbe104021e6c7aa8aff15c22cac2f4853108062b3c2a284431b213156100879b1eaa2bfc5708b2b0bd213442988403159e2c7462a8a8d1b622c2c2c487991aea2c541628d4c98ab36c42038f988f2703ec1a680530f261e747bd4b9b81ba230a140c67b00760a02268cb2b0f7e11fe0328afe880708045cd84d1151a35d4162840306be122c1008b1d021211fc7518315162a19cc0e887970f362cac57087bf0a6227a63ca87cf18bd1346201840786be0f9c18387dd0fb611b42868d408807330455d8a5713d22a342688799162a080458e86c10ce60f24201879d0fb629cc39f840689a336cc52b8201163a27a454681f115761e7453983a112be223c43d84d1179927a64f4834d18aa347e5d683f10fba1f6c320863f1a8131567ae8db297372bfc3cd8f5496b7173c2e6815508562d8a4f4cd7514ae2a943cc8b1500ca2bfc6d987c11576080458e82d10a6228720d7c309026e04d489280d7035d08061008db2922b0b140e8883313d108063e4820117363d722adcfb31a3908066f08a8d122a019457f87bf0f922bc429b835f0f36347c3cc8ae1161641c481f857504021e743dd8a730dde1bc41628acf16b6295c22188dd062a0744161880b0f9e37a2100c79b15c224545788d1f161615d40328aff0c4a1f2481f879920e237843df85370402234c00288af0ab6173422c84b71a3a1d744948c550e461ab40e08e569bc31f243cc8d1d1d123ecc1f38f9897373ecc5cd4d1f8b7e0d7c20a81a90dde1bc44bb8eb700a62f8c5f64b4587c2108248ac7970f3218b468e44d183a23642182c34d0b5e347c5a28305137a3782182c5af168a120c68f818f09a104ae7e4812b209a0c1448a4de19e0a159c63b4dd9831e3f225f3cbe7135137461b086f10f752e9e0e28dd883af2e9c0eb4dcd83ce01c446a439b8736288c52e832914f5237e54288df150136ee07b88ca8b8b168c65685c49b5701943cb83b29ab71f741b490d313a30fd400843b393a2356c59340b787e20dfc3ed850d20161dac75a829b1bce0e341d980b702a1085e14e82169b4718ec3ec4d93858a2fa26c0ca97144a2a54521802f153d35ce0c0852a86670ccc513906514410cce199832d06522912199ca61066628fa6b7caff0f862c8a6b2c6491731356e3e18b029aaf2ab45138a611e0e2ac26aac7630eca004261ecae114922b7c56e8c3d14fd260e6fc85311b750e6e1cd898314c1319e7448baf031e319c02f4d338c460a0a691c2c710b9346e2308e0117793466307828698db31b40084d1187962e0a687c37f069a0fc4184818d1db533ce57c853115b533a65158531145d339e038806d0c32431a671cf67110a23aa66fcad70f8e32da66bcaeb1532299c5578a4b05a22bb265bcadb152e292456e8a6505a22ab23bcc77914cd0b9e5308a45155e2a4c16382e69957388c64090ef072d321652182c7147d02e605c808886db31641b68675157228dc4a88ade99033c4c63ccbb30fb9218e53c8863152d028e0518a9298b3355c5364c1b8fb6063c3ec46438022017c32142a994da2a7c16382a888470fac21148859daa2a8c3e38afc84bf399c442825f20812486286892097df1f742f9c3eb00210a5618885f3143e33a484b8325148a0a545278bef0fe2295c420910b07ce346214ac5f3212e2914674869b0622)) (q (ReplayFast.packedGroup 6 0x2d846068a9900612e9e8608b638fce41ca5b0c3e703522d7e3ed8bcf10812d562bc87a919352a862de8df080cf019c54e4a9f9a26185c161885d0886217c30d4a9d85b2297c5218c291cd20cbc7b78315080e3c6a4ccc72903a2110c7408aee8c37280487d42d99486297c68e8f8b1632296c4cc8a7720120c541978f1b1ede36ac4e28ad30f361b64572861b173e24045c58bf305b20c143b842d995ca2bd47f185770a920b64415499994b6266478d83230f3a3dba1f1c3e307ca00424cccd1d0622297c52183e7117611b4183833f13322a663ac87da933335044cc87df18ba401c33181dc94872a6452d8a43157d2a666148a99156a0cd41938256953330a43948ab914870cd41938a4294bf2a6472e8a5f18512a6652d8a3d14bf0cb419c8a439aea3dba512cbb30fbd25763a9877d09fe300a4a4c6391199250e1918e4892431d4c4b641859242061400b4921a07606140a848cd8b3a120c2b444238342108a462c2af200e2eca45ec74d0fb61f6438d8505125d22c63a58dcf030e30c2450c6bd0fa51aee0d486068bfb18ec72045c7925e1a643ee41ed83da11ec4908b54891b35b430443a58c5a319a172c3470f750b6e282849884cf17f42e3825b91620b6c12d86e90919096e12d82db0dd21e6c54b86bb0f3a168c52f87bb0f32290c728835f068e2a7c5128a79127e23144448a9517e62d444d48a9884b71e6c54b86bb12ba27ac13385bb0b8216ac54e8a2515323ddc3ce8a5f1796234c5ae8799153e096c1d282c5062e2e1c3118b6084cf15cc3cd8a9505ca16bc7bb82670f2e256416d86e90f362a5c35d84430f3a297c12d82c505863424431cbb11d26300a172c79715521e6c54b86bb05b6289402888a10f3a169c52f8a991eee26a446e880b0f3236046568a931ff20b945d388629143289454a857311422a4c3cd8a9705b61ba43ce8a5f01921e5c55488bd11b22e2c3cc8a9f0e522a8c3a58c9314860cb403448bd8f362a5c35d854d04cd228645e8a9c8d771aec45040838a92020c08a46bb8f2e2aa42f4806515350b6e3cc82da8b0b16bc35d42db8f360b6a071c63b17ba389476c40bd8d8223f439c843d017903162c284610a6e2304470856117a2038c26e40bd90f61cec06280bd16c522f63f785fc85b72a5c05a8a9b0a622a8454f8673117a1dc42f482db144a096c3998aa5138a1c0424642db8f2e25646ba88cd153236c454e894305b523363cb89591aea096c7e589a8917b22f47178770917b2a5454b8a9f117a16242bb8a9d1b622a6245ec0b515362a5c3cb8aa90bd2256454a84430a62151439488d31546001445782830e9a188c3ed85cd21f212dc7de894891431e6c54b415f8f461e7c3d0879714be2a7c54b8aa702be2a4c19588a100262a645af85791c921fcc5218aa50a4e2e72450c15f0f3e2a7c3cb8aa70f422a5c3d188a105de22f2450cbb30fba297c549832b14f20fec73383c303022a543f98aa5105e23320afcaa30f3e2a7c450815e984f06a41a2842491431e5c4508aa6973b1c146224b738dee1df25afca951532160c5498a5f06562d6c5af820d0fe62a946408c030f261d4c3208a4305ee392460a8a9e96bf41b45d9836918561f725adca97152a2a84598c6c9131512c64ac84b1110b01944424959955201944dc44b192b212c44de8aa50fe62a4a258c70f1d6e12c24deccab0e9a2ddc4438c1b07f525663cb8aa6929f2dcc6d28207001506b615e83e71176233c3c6817f03592526324864b1d29233e1f38343083d22863d18cab1cce29e452f806515361e843cf8a97153e233c51289491daa228484c8579214e18ec54c494995461d3472d8c1b1a6122860d48531063219d472488a10786290c05d8a9506b63caa467c7a1152e32ac53c87a314be0c647338109119b289406485930a8232ac53c8c8107922334311863b153233ac7f048cd80ca2a6c2988c030fb22a843a68885154619ec4508c6a917b2a4c12d8aa711621fcc55248b185b622c453c425b85b629e43cb8799153e096c458d0ef17661f743ec83f90eb23a5229cc34717c60f9c7f4829f060d0b6e45888bd154e2a7453c82db0a721ee642083e70fb63a845e742db8f720f9c16d47b98f322a7c6c788cd06121ee42b5864b1d69233607f8e9521de3e0a45ed005116122de37380f3173922c654e8a7915521e843cf87970f462a5c54f8aa714be162c45888b714861b5c4ac48b7954a2aa454e8797154e3cf411ed0ef1c3a0d0c1f388410eb20c240c6823c876f387423683b7112d22c65548a9d0f2e1fc455342e18596030c170447f88fe38ac63c44b1896234c2246c2ef1526019454d879715521efc3f78a9d1b622a6429b879d0f321e6c6ba8e671ff22a7c54b815b144a123452189150ce619d45508fb315451e4e60186ed176208346ec41198232151a0fad0ab03e919160118b5a86670b1c32242a986660aa2173c33305cd1aee1828792816f019405b42278d76089a0bac79102e9130e2ab84c281672cbc059485983124292107c2ef041d215e33c8f5685cb0ca417246298aea18a2402c60b130d1d1635d874481fb1d7438d40db80ca341a044c0fd0111034e069808881a3034404440198032036a0a8c01902a1005e00b8150820f005c0834761949a17a4524475f80762c8a33cce2b17c519a61008a388cc32ac42988aac88eb) (q (ReplayFast.packedGroup 6 0x1ac7b7825b080e3b1c0b28e69174e27245ff8483176600740d0845b0cde1e1c386882f0b6239742cbccdb1935116e3e4806b1ede2e9c4e4825b080e120c5ff801d07d63b1c01885271dd6205c22d4483a00e1d6c293870d0efd101e3e4806b1ede01943288ba70f96096c7b389c9057a101c1f490071096149429386230c76198c8618eeb1e1239143038f850b0614dc78d80811cb9101e4e487c900d63dbc5d382bd17fe096c00e81a107d630cc2128e5d0622101c2938eeb0b3616e43d9445b80fe3c22203c7c913920af40358f6f174e2ffc00e81a107d610941888bb304b6116c627866e82cb1f240358f6f174e27240b28c29057a101c1f483eb17fe0072203c2bd0f1a42dc0d08525200e2e4400e41658f9201ac7b78ba71392120c3e4806b1ede096c10d8ec700622e9c3e5840702ca0b347c283e100fe3c245aa87b282cb096c58881f11626086c76387c9006201943288f6702ca3c2429b88eb111e241c17f86a30ab21eca0b2c1f10b2e23ac0b289070792304439f845c8b2f18ec03287bd19e5101e3e4806b1ede096c10d8ec7006201943288ba70f963d9c3948b1b03e2101c2cb88eb0a6214dc64d8f090c761ef65ee859d01ba15a417f84591816224a2cbc25b0e522c6c0f8821b1d8e1f240188f67111e241c17f8b8518222fc43d983c90e7e156422e8f08880f096c3948b1b0f9201ac7b7821b00622e9c1668f8507c201fc78487a91142326a035c79b0f9a096c7b389c90f92326c05a86510a6201ac4e281b71dd61ca42218b1b0d7e101c83f85891d0e23843ce8df71ee23c2438188b4880f2c6c35f8443138a0d7c2988e6b00a6102c05d854b11b22e2c3ce8f7480d701ac72e4105a21635945dd810480d7326c3e4825b016a194429887cf0f961f344e4806b20fe1e7473485971796099c46988dd12da31441f08e0d115e202c2868cbd0b9e0e1c008813b1e360634310406b880e096c2b88c9b0f9202d432885310f9e1f2c7b389c905ae0dbc78d834700d63bac656802f18510dbe1628bb5070d096e4e4875313921f241b78f6f0dd21df43de907f04b6356c27f8b7e8f7b27243e4836f1ede1ba43bf903709391d5e628849d97661f621b7c6db13921d4c24e89c90fce41fc1b7877c8e83190448c449d8f92272435c86ed0dd600c4775849d0f921ecc5d385730b06166c5d98f091e4a397224ec3e913921d5c3758eeb0f921bb401886b90e82117440b8f0884b71e7412d849d1cd110be3aa842e8e831f245d346db8fd2411a30dc8830ccd16e67eb86da8b2f1f24327849d174e3dba24ec9c90f921274374879b193602d432889c9093a1ba47b387011dd61f2430d803118520e741638589178a33940db8e5c893b1fbc82387c90c3600c416b864f093a397403286510b72165c775449d8f9200c461489c9116a3c243e480650ca212744ae8a430ea63b7230dc9c90e060b1c3e48367110a019432885e30fde411c15e8c93192a442c3cd8753003a326c7b383eb0a620e0c6198e5c8b2f165c67288748b7327244e2879b1cba326c2c68ce4893b41fc2f18e69073a0b1c4e48e7d093a3bac4e2879b1cba236c64d449d858e16e439489931636127444045b98a6e2c4c5888df7007623822b8c9c90b721ba42b88a5e8b732c4c3de89c90f923d9c0db8e5d0f36326c05a865119e617a43ce8e69019214e4662883311a6381c2a5857320d610e42d18527009e37fa241c7af1e35116e35c896b1d8d0d66064811886671d4c43141b78f5a27240db833308020d62203c79d1cd10cce1a681b713921004199435998521f240188f6f16222c4c4e48f1b153a07c41af8359156a3314032879b19e605941e487ef0fba3c4c5d98b04836f2c447b38b130e5e1cc43de8a0713861f242b985bf0b5e16e42e0907f1ec23c2464d80b51dd6120c29784610ca2186c54f810d11c2238c0558be111d22dbc5f285cd0c8a1c440db86a686670ccc35c8cbf10a50cce3cd8c9b0f9202d432885e919e62c447b38c2900622c4c3de8b6103d207ac19985730b7e16bc2e08a010c363c2477588e10e8227b2199cbad04ce27243cd80b519e62c447b38c9b16261cbc3988a0712f2270c203879d0f762ad4734870106160b1c7668eeb01ba03ec4bf88811e122384199857708b52d864e4879b016a33cc5888f6716262d84203879d0f762ad473487011a1e3bac13387ef058e2c144bf8db1120e30bc7844b618ae616fc2d785c114023c2468d8eea953b1f247b7879b016a33cc5888f67185200c45898f1b03e22a742b985bf0b5e17045008f091dd6214c68d4a9d8f3a1eec66286b912fe059448383c918a64272241c06514010dbe2418f090f92272452f85711ede149c7758583192600c41b78c2894bf229c73c8a428ae3120c4e4879d082a1e6c7348e5d1936297c77589c11d0a01ac29385710f0e096c20c860c94bf326c4e4879d1cd2122c65685711242096a2b8c7c900623c241ce82c70f9a236a241c9c90ae2120c5218a5f12330fac66745719392297c48c857094bf18e431e8a429233272448c818d0c72290a48cc9c9202a272448c8a43914e3d4400e49199392062c66742d986920b62465c56d0ad203e448c42d981f6232a033c7310e523cca018ca9d05b230a40338f6f06463c6c5218a5f1006297c16c8c2900ce3dbc1918f1b14860c442368d1d07ce) (ReplayFast.packedGroup 6 0x19432780610f2e07fc339804717c20a0410f8a7f15062a4422188f2843f193c2b985a70b6616fc2dd8045079200b4133806103fe011c339868f00ca0b3418e821f19c50a065628a7d0f8e4432023c7970eda1a3c032888f1182238448384c30c460a0c2dc8047145229f41d88d74808f369c261867308c21afc2b080c5220a0dcc323817b1062137440f8f1f08c20b341408c75008d07fe3cb82670d1e01945658afb15ba28d4544842d0f8e110c16682c303fe3d9c470821f8506188c26140618b4e01141e485b30b7616fc2b9806500c22b2c56e8a351512110c0ff888f07621e7453741ff95ba2f847988d9d217210b2030c0650b4e16fc2dd85b30d1e00b413381ff0ae6193c71086730a72130c31183ab059a170c47e88eb043e26e43e387d913fe2b1456b873f00c1170e016826700ca15cc2d385b30b7e16ec34781ff1c4214e41d582cd0986188c33980450792223c4608907220a0dcc2e1896515822b1451487c70c5e03941d8885d17560c0c5318bf308ce1e8c5a780bf0c65170e61d8f9a875729fc53e8a83088611843e385c31182241c1d545c38ce623ac3998e670ac71e8c54845398ce616cc2dd857311c60dc45b7831d14fe29f4221846107571dbc7cd431d91ce153c470802d04ce169c2d9868f0b7e019416688eb19c61f1c26a8a2f07ae2ac20ffce8f163a2a340ff8673059a3e1a146c7591ff900b6016804507e62ecc3ec83f5002214041f883c90b4e16cc2df87970f3a3f4a016c04507ea0fcc0088bb30fb21d6423183f1036e169c2d9868f0b7616fc016890b10be07fc1d581ff0b863aba0ffd03315e100b602283f507e600445d987d90eb214041f88463036e0f242dd85bf0b66169c0ff8af115c228e4546802d0f3a3dfa0ffc5a708c60eac2dd81b70b4e01141f083f507e600445d987d90eb2118c7d785b30b7e1a3c1e483f10e7e0a343938b1b146e16e454586c511ce0c740ff854f0f2244e2146c5bb08c62d5a022c5a70b6616ec2df8573088e011414681b70fb60a9c3ee900b176618fc14d84f30f3a1f7431187710d1e130c4708be110be3e340328c230a7226b44b789a90bd2191c57e8563158913ce50a8eb4851b111c146863509e5192656e8ce5146918d63b68799139117164b38a21064229722e1c7270b732b3451b8e47151513ce146876d04ce011422385a70b661a3c2dd857300ca096c27987971fba2c9c5818ad3120e242c01d846110be0b1c166856114ee2f0c548453994e219ec4ad44f384b62cca1edc7951756153c22c8cae851b0a341ed825b16390f6e2dd8acf0b662b842238b23008a19ec3cc8b150d7e1f6c3ee873f0c4627b2146c4470f2e0a3459383418f3201aa146cbb104ce01142dd85bf0b66169c2b98065051a2bec6ba8a3515ba1e5c59082d7058e3394173832d156e294c3cc85c485cf2c8456e815b14690a36022867b0b4e16cc2df85bb088e36ac14683410436099c2d385b30d1e16fc3ce87991aea14e417382d105510d063cb8267008a16ec2df80510b4e16cc347857300ca0d041ed87031d6631e21edc79714b6292450f87611aea3b34866434186220d041a3834b1aae28fc52d8c85149a29240ad8a1e851b19ec34785731c2a1a5442e885f197a130a022c4470b4e16ec561804505190dae0f88d10854f314463c428d8b4e340212dcecb18f108de2d385bb158601163cc8044836f356c82b8bb2832727443ee406b8f92045c7b781931dd608dc72e85c104b606dc4e487011b5601ac8238f6700ca1e6c32884010f76326c6ba853118520d341d089151e3508de08481931dd627243e481171ede1c04035904704b61fbc83f85270b7636c43c387bb046e2762117d05f17b907be7198010826b425409a41eb88e624b20c9c7c9008a3dbc08bc06b0db50316351828d0d3d02f66288d650b8501160228f0900d6411c3f78db120fd01163e480450ca2096c0a440458f92011478d816508c236ac12d8f670a6e031461489e1017a241a062c22f20fe14dc3e480451e3605942308dab04b63d9c4e48e6b1cba31d447080bd8f3a428473440459aea01ac8238ded008a0d2c4e4864900d6411c3e48e6b00ca3974328879b0652326c6728d1f04cd011632481651b56122c12d8f6713921db43e48c290062214c08b803703de07ac0c98e5d008a02f4503822f20fe01943288537018a23ac163826718a20a965d9837e845f01ac80940bd808a01ac82383a102ca118412d8f6706d6272439481d1141e02f443788c1120e08bc24a82a503fd064e12d8557036e1e6c12d848b10a630a47b387c9193602d430b86351331045e12d848b10a60b5c324816508c23d9c351890711fa16e408b8e5d0f3606dc64d84431ee5045e12d848b10a61f240188c2902ca11847b386a3121a016c6d782d70bee242c1278c2100d6411c4e4876d008a0f6c08b822d09e60a9c3f781928c9315dc43a45b982ca118412d848b10a63d9c351890b10be3b3c43a4483925e1f7222dc64913c9101e304898682cb096c7d2406b84b627243e4806b1ede2e9c20380311d8e116c15d82b51766059477584831cba165c4c58c9a8b2f18246dc448382ca3bac3e4806b1ede096c2038ec70062331a0b2c7c900d63dbc5d389c908b60ad45d982bb04b6101c76381651cd2149c8538e5d0906199c3048596890716c42cb445b8f92)))) (q (q (ReplayFast.packedGroup 6 0x11c80780e105061d3428a8edd19ba017a023c799073a0054035887b058e011c28a85af17be0f1c2894047858e0e74223879917c201943e48015093601ac1c5857311360b5c7988b530fd6011c141874d051b1f6c1e4818f0a2e017c122828c871700542b98be105ae17042d5868f0a8e2e5406487eb0a2628e44cb8a330e9a1c041c58e1d192612fa27bd04d1bb113d657887eb15d112fe16b85c514820c5c50f4447888e27dc25f879b142d13ce00a8a02897f016402a807700f2015c03a84bf1e66111c4fb87c1058e01e403b807500b2015402b87e90fce1f944b989ef1406284c75b84dd16d219d4475853713f6004c6b2894117b9137675b875112521272261c733142512fe223844f8f4a27da223c7c1073a0b1c223844f142e1fa43f387e512e627bc5018a130a6223ac26184bf140e14c44758a13132201e403b807500b2251402a805717c21bdc37089f319a6163c33e803b0cfe14d439e88091221130e43d86870f621a2225fc07900ee01d402c805500ae3adc52f8cd3117a11ae01d8b68889f111c5f082d7089e27fc298801514061fac17c87ef008e276c4f789c513e631046df444f8b9225ca223c5e912e510b650388b7141510ae03289ba87df0ad40d48c1708490fb6038806d0c3d0f6e17681e58f4e07920a5ce711c5200441ef860d02950f5e42d805f0bad0efe23584f509ee17320bcc811104e2154404842b02f109f613e816b00e50d4e2dd83528757011c585437395fa17a456f436d8a42113c25a436b877e2b621a7c4c509d90c761c283ef07da0042173cd87205e2382150cae9150a2bdc53582a114610aa63ed82a79d261f62150c537062e0b145fd428d8a0a1c8a140c39d070d09ee3e4811f8f32047a134c74b0e39097e1f383450352309c210827b183d08de4bb8c78843f3f4400a8f5c83ff408474e8780821f043c2d6847b1af61b9407c85690a1a3c020dacbb30325011e57f86691bf229ca022c4bf129d00563cc8014805b18ec2b484fd0a5500560228015005a011c3a987690ece096c5d981030021011e00a8771008e34145d940478ee2011400a802d0fba0a8402381031ba60042081c0911ae5011e141806a808b00540228bb30eca1d6c7fe4045802a01140168c8d00ca1e6c3cb87dd1d6e226415080110a36140c33382af034e013c30f84eb0959011602281b708c6011a022c797002a01148378045008f01ac3b840459aea099c1638db10f361a3c3ce80150fba0a84022802d00ca11fc7d9874d07f61dc40c089b91ff219ac2ef81b519820e6c023867303fe1ccc08188db0cd106d639981b483730a847f3415b8c761d6c3ac8777002219bc071c18100fd00563ce8014808f2adc3f68b1c802b038c133804500ca011c0ad80850f361e5c6ba8db10ee21f6c3ec868f073a26e41e4862317660fa400a821f0ce6271c4be8a0b15f610b45768ab703720b9c660825e843f0fa403289b904ce1a3c022883711d620cc476888f1102087c66f834f0bd2173425b8fbd00d5087e1ce8707198223ec39983c70eea19a20ffca8115aa335c1b78cc11459005603289b904ce0e743478045005a07fc33988eb111e005410f8a8115aa335c399836f0cd210045164015a0f22aac00a87331cd6080210fc267137219cc691885f177a3b3c7b58cdf1cd631ea0ffc9c712fa282c57d8acb15ba10b457684430aee0b0c61f88d7037106d655d8a5705a22c720adc0e3010a399a071c7db0fb20fcc5d940859cb6306c7f48010808f1f6c3cb87d91d261ba42ad4045808a111c04287ad0ae23b0a022c08500ca2be4023879d14da00b41e483e107d20f9c1f58e6717662a1c00884f101c6140c2858767008a06a42b48f671466087c57540e3810a028e1f4849c810b028c04283f717661f64051808507ee0fe4008847f0519021665887db01461f740428641069a350418340859466028c23f8b13005a01143ee807f04b6188c5d98aeb162243bc58a808515923514051847f1ece038c0328af9008e1e743cd82a881c70fc468f837f0fb601fc1a68641176618fc14d84f28147028c07182a70eae1d646a340e381461e5c58c879d198a2ad40328af9008e29b40168db1192e01141068aeb0bd2056c519840101c61ba45d88dd91805038e5288fff04ce1e5c58c8f8f14da2ad45438313198a25e44e18a0700ca2be4588825f06d63d9c69981b8814744a43d68ec2808f36ac3e38463096101160328af919e614dc0718aea805b1e740238045005a0fdc1fc8bb300c30da4008402d808e3ecc6d5802d04ce01142dd85bf0b66169c2b98e670f321e5c6ba87b5036a07fc0308a33102a028a030c31700c1087e18b8bfa83ff011c7d985a7046e2bd20dacdab0d1e01943d68a7f14fa2a0c5458a87140a110c33a8b6c8147011c7d98dab0b4e16cc34785bb0b7e15cc0328a2f145628cc0da82c30bd21e5c51e40619cce0f2434780e5170e0f6c447889518b221ec42f8c4b0ac2188c22c8369029a0fac051839106d9011e01682670b4e16cc34785bb0b7e15cc327804715862b545168aed04d21e7453380c900c21e6444540618ce6110c5fa8d22808f011c23f83410ee1011e3cc85a7005a099c2d9868f0b7616fc032804715922c445438a3308c20b3463a88e111ce338c2a783d709aa2ad2023c5a7005a099c02283c90b661a3c2dd85bf0ae6) (ReplayFast.packedGroup 6 0x115637087e71406149c3f489ef0ea61d042c0881a888f061c4f18067142e0cbc22386b900ae01e402c807700aa01d40a58b690f3e1e84799840d1b5a27dc0e88675142621bc37588fd173e27ca223c32f00ae01e402c807700aa01d40a58b690f3e1e8479989f703a21b5c33a8d4b10de23f45cf8e4913e615cc2bc81ed13f5103603c807700ea016402a80570e4a3cca033c06706fb1e5c50d406780ae01e402c807700aa01d40a5806716d10c9e3f784f280cf01e403b807500b201543cc8066833f1fa40cf42778f5214e206cc58f0b360362134c7530145061e0a58187033f1e8c50d41878f4e01aa0a5c187033e052a114c58b044b1ea44fb41ff8f4e281a0cfca1b033e27bc3f4879d142d067e3ce8a170fce15c20a5c187143601e403b807500b2015402b814b1426067c0f1c7331e65067e0a584c31425052e0f18187033e086c3a582690452089450386930f4a305469790210e362d1c0e084e308aa39543c081ff02960aec130422593c61d2c0c38a1b033e373c0f48225064e27bc1d08276864f061c50d819f1b9e07a4112886f088e24844f54277976e22b404d8099064e2f24206422984d209dc0cf8dcf18620df45d8422583a2026c04b822504520c9c197832d0db227bc50b89db138a27ca0f1c21b00f201dc03a805900aa015c0f185a71e66168c0c3855a8b4f086c0f184c30b4709a450944c3830e286c3f28799142d061e0c38a13098627bc3f987f709e6285a261c18714261e5c50b87f10ae10afe19787a313c5061e0cf821b02c71d2c38e871b0efe1df40c3828f09f6138415f8011050e01cc3ea8163171e22c20cfc07900ee01d402c805500ae067c79985b9142e130c3d187a113c627dc19790890b4e27cc3758a128987015c02c807500ee01e402a819f1e66286c2d186eb0985168e50d85bf13c61ea44fb805700b201d403b807900aa067c79985b9142e1ae44f9858f0f660cd43f385a28b7f015c02c807500ee01e402a819f1e6616e450b86b9065e36b4437837913d6169c3f48a1313ba27ba2dcc6e90f2e156c50945b3813602641e5840c8b4f1fcc3f885a393de15c626d8a028ab71ccc50d453993f615e44fb40d993ee03644ed419f8dca27cc37186b9033e285c19787b30b1e113a29ac351216514ae15b807284870d7415e87030c2a1e7412181bd1b99145e27d81c88a0316c46f844fd85ae0cbc34d8319150a29ec35d901c87170af4613437987161f240e38fd1038e059c1c58379165236f400ec929003913e631d8d7d09f1136e3ae80a286f3059c26d8379003b028c75b8763003913e670f84df9d6e00421bcc1c706f21ff226dc1c706f21f2449490f282df05bc280866c86f3071c1ce8727130a273c0328aff058e1c3c22387c10f921cbc68e837911d614c46d0445398ba2eca1bcc7c10d061cc41bc422f8c761674117428d851a274a0e6c67315d5071e0b3806507160b1c0e381cd0ea6136c58f845312fe019458087590a622b8c5ee81b900fd136e0e687590eb600443a981c702ce01941c582c70fd213e40dc83eb156e136c4bf8bdd09bd13e60e681670eb631e226fc3730a6e2aba229c4531601136e55b866112fd0dce58087e915610a363f489aa839b071c0b3838b0f820b1c1b38da3010a028c0e641df8fbe24bc5ff851f0576105c304866c8147028c3ed41cd80ca077c3f48ab1155e14dc4bf88eb156e19d45d881cd1569077e0328b0115e614dc4bf88eb163e19d45d88b17039b1f64106818f05ee30520e3c38b073a0b1c0e681910e9a1f0444d81c68323064459241cd839a077c03542458e82297a0efc4dd02cd073634281670eda01941c5844711d221ec5f087c1073a1e9426e87af06e62c9457e898115162b7c18c85311a760e1c5d28a3704e206a448984df09b615142e68f910c4620ba0b3c38b11361f041ce82c71d4a0a340b38b090e9a071e38e824517920dd20b3c87b073a0b1c1c5828d161a059c527832f174a071c0e684fd160a25d44df80650a26111c3e0872f06f223ac29887a515b1059e1c5828d09fa2c143e48ff31d4a1be415e816707d60fa464a90c482cf1f241c58ff31d4a13f41468b0510f62c340b3839d058e0b5c0ef82df08a30af437c8c93192a11443ad90c515b230cc5ca41df863208f46344167873a1f2416b8367038a251c197831906621a6c6348a31057a077c1f388cf02ce181a146c38b00ca144c3f3898913a61f247f98ea5088e226c163828d164a1cbc29584ef15320f2428b84f9049604f409f908488a72bcc2298b1e8a5745043ee8bb1163e1f6c3ad892715e6114e29b897e851b0e2c3f387c91fe60a3475244518df20af43498c950f0e114c228852886f3226c639871506f113f6032838b09fa144e58087e715ed13f627e868507161f247f985130fce01ac146c74d0fb6226c3a6838b2282359414645138f920e2c7f984fd10f62c348848a4f057a25d44df8685088e226c3e0839d058e01ac39d87390e9a3874649878318d21c143768d7706322c1c38f8ba50cfa09140e583799a1a0de227ec38b1d490f1e57b87eb15fd0eae7d18733156a1fbc582428d851a1f621c5c79b008f011c0328799113621ec5f082d7002a01ac1c583ab0e9a1f6c1e48d790a2d0eae838873307550e2e00a900f01c22b6c3a685a31c3a292453f83151325011e3cc801500d6)) (q (ReplayFast.packedGroup 6 0x27dc0f58cd30d72026c13b8a1b0fd227bc40b89fb0c7616740ad81de84ef025c4f9805700b201d403b807900aa01744ef81ff0df2094679982299b8e019e2c7806683ff07ac04b87ad1426061c38441eb80ba277c3768a130fe2280c0f587671cb5078e28f8010812f01744ef81e31416025c5018f0f03d6201c50941eb8fe627bc4bb84de83c701e403b807500b2015402b8097140606d450987f3030e27bc79981e3125211520f1c0a31d6e01e403b807500b2015402b80110ec611520dac9730016279c04d805d13be01e403b807500b2015402b87050a4e03fc62289eb17660c6c4f7819f0fd2278c50d8391100a26f42d989f716d222a42988f4c812f25cc04d805d13be1fd43f887e713de284c50d87a30f42036404b89e281ff1d5c62887590369036615e80d881e701341ad81a911922fb40c6818b0b2e0adc61940d986b62ff2022c35b04a1002e022800b13de1fcc6558a1281331e8450d40459406078c005c04513c6026c02e89df0016280c3f887e71426286c4b982bd0f420afc04bc09913b5021e3f3814a8017002c04d87b300ba277c043809701b20c6c5094097801601744ef8343013627cc02880891416082c79a8a1301b21eca043c00b012e026c02e89df010e27cc0448a0b0dce03cc3d9838b01b2284a044c09b0921021e0d483430b7a1bfc464804d19a20b8c07b836d00e605ac0b6865f0022146c67682468017002c4fd80970af2113a005c00b14061fc4509910b08b62102005c07500ee015c03c805500b2025c02e89df0686021c66983e700ba277c4fe804513c60c241838cef011203fc103800b13b6004423e85690b4a3be44f9409780ae016403a807700f20154799805d13be0d0c0ff8a0304520f9c0f58a1304ee27ec2c385790b06276c4fb89f30e66286c305809684ef01744ef8cef06120c1c4fe89db01fe081c00585931f4e27da0f5c57300ba277c1a1838b13b6164c2cd858713ee27cc4fd87050a4e07ac148422980ae016403a807700f20154799809b00ba08a44ef41ff80ba277c04d81ff04531ecc0fe86b901b21b545058a1313e61c5c5d841ff80ba277c2bf85950b1627ec4f989f7215e03ec6778bc11a4214241f141198c4a25ca022c0450231019e04d8908808b07fc022809b0f66067c36789ef0f5e284a022c04500ce276a022c27700ba277c19e80450452280a1acc20b1bf9078e3fa89ee8137078c4f7809b0fea280a0f1c09b1406078c3f88a12857f0f9c42087db186614345e78d411e29078e04d805d13be0af40f189e306620c644ed89e710820f9c88587db1866089622d8bce83c7026c08cca030f461f9c50d409b862201744ef809b13ce0c64192831f13c6276c4f781a9023205fe15e86bb0a6a0ed40bac52518ba0fac5c880108233284c03c807700ea016402a80570f46286c3d381e281370c4404d89db06620cdc4f189ef0f5e284c02e89df00f201dc03a805900aa015c33c83e716d204640cb88ce82330ee422340d980ba277c36786c30859026e18880d913c60cac04d40d9833e026e5fc89ee812f06a403c807700ea016402a80570a02284c3d28f330f42156a033c5930449017604d8a1b0232285c15f809b14361e844fb805d1406046450b858b00ea01dc02b807900aa0164033828b19a5017604d8a1b06b2284c3d089f700ea01dc02b807900aa01640338cd30232285c365821b012e1e8c655879f13c6279c67a8f330bee07c416281d110de1ecc02e887b0a85026e1ac8a1300ea01dc02b807900aa01640338cd30232285c36587e90fce27bc50180d913c60cbc3d9817f13b6046450b80d913c60cbc3f38a030fd227bc1ac8a1300ea01dc02b807900aa01640338cd30d9626444a2840d068a279c0f882c5013621bc43681c717422d744f588c305f60f841ec807f114a27ec0ba85590d4510362b98119142e1f9c50187e913de06a41ac8a13043631745d990a7055e27cc029851f0b0604dc25280f913f5036608c8a170fce280c3f489ef06b2284c03a807700ae01e402a805900ce334c36587af13ce0c8c3d9817f13b60d4406c417f942e166c2c3859313e627ec4fb852717ba18ec2cf8bb9109605fc25240d98232285c10d835914261fa44f787e714061ebc4f3832300ea01dc02b807900aa01640338cd30d961ecc2b981a918ba2ecc85389f300a6036409c43598232285c1ac87e514350d663d1835900ea01dc02b807900aa01640338cd30232285c36589e3065e1fcc0c389ef081a283c3d084f913ee1f4c4fd43598232285c3f88a028133025c04c89f70a6217842c68358823304641be44558e4a2da208cc11908173704509411980ea01dc02b807900aa01640338cd30436025c04c832713de1e646ba879d0f363ccc4fb80b503a21b044ff85310bd2102c4f989c513b60cb406485f7023221bc2b9887b1aba24fc1a389e6881701d403b805700f2015402c806719a619cc36081d10436122c221802f173e30dc02989db120216241af8bf31406152c05d840a813701d403b805700f2015402c806719a6026c04b831522590bd628a806a813b27ec04e846105ea22fa223c7271435061e3f2814b8f3e286a033c05700f2016403b805500ea052c5b4818713c6019c50b844714361ca450387a513ee015c03c805900ee015403a814b16d21ca4503832f0e4e284c22a908913e5) (q (ReplayFast.packedGroup 6 0x1fcc4df89ab0c7601fc3ec81a90a0624ba0c3c9cf0d8601dc4db87f1137e18ec70d89a3030e1ecc3f287f30b1e275c4d58da91365061e18889cf0d8601dc4db803700720c6418f899f1356056c4d382cd030e316c35289cb0e7e067e70f892f0fb5061e4e78077136e00dc01a890d0a9e0c0c1e481638fe201fc4df415b874e38341ee845a8297149c5b9412f8c7a3f3204bc3390646025a04ec7a313ad025e4cb833f134501e63ce899e80ef01944dd8537006a00e403b80a50aca23845f08015137e027403c89c30d7e1b044d7899b0f2e1e743cd8cc113ae267c4d982f9132d01e63cc807793a6025c4eb809d0d7a270c365899b0d9226bc36189cf00ca26ec03c80770aae15e473785e911c22f8461f84390d2607844cf87e913520de44d58997134e324c15e83e101b21d646198d40812f025c04e41198ce6051204ec065137614dc01b8035007202744e980a50aca238c5b78bf1028902963128015137d027603289bb0a6e02744d985791aa219ec33989cb1386029408c879f13ad04663d687e5051a13744e740a5937e1e7c3f389d6813b02744df87e71ba902766ea87ad0fca0a344e780a5135e0c6c04e899b2022265a052c7e5139e1eb41468065137614dc2c18d510cf613744e5409d8b6a149c46240978d7a352203cc03700721ae403c89d3013a270c5f8890b10be025c4e78701014a26ba04bc09d138601e404b89d2813b01e44e986b9006e00e437a86fb139e26bc08c89bf0afa027445f8ba1000a1a8c3c78da6823301e400a89d2814b026c6b5409d935e15f4685409b8aae15dc73740898112273c4e180978e661e5c4eb4089938619cc35c87010e0626bc4cd81d1173e35aa03cc6b90aae00dc01a80390f5a01944dd8537011215cc2c185790afe161c4d789b3137e265c03c89c317e2242c42f85650c46025c2938805055e026614689d6812f1eb434a89cf0e161fcc4d581a906b603cc2cb82b712e101e603c80898112267c03289bb0a6e1ae401b8033006a00e46d38e030f66238c339832f06e22dbc4e1899b0d4a1be437f89cf135e1dcc24a4089811215e43d489b2811301944dd85370d7200dc01a80391c0619cc043c7a7138501e62bc80778f4a26ca03aca7f0af22a02033c9b90f8e2c0a029cfb91586163c56a402f80ee019c3a5871b00a61f54272802f191609b42fd85291b8900be3a5871b00a61f54272879700ce23bc52c871d15a20f543d18a750f422b8c6938e550a621adc01781c1052e28ec109846d1076133c27d90951b8a3b7c618405380ce1d2c38d88ef00a61e5c52c871d15a20f543d18a750f422b8c1d6828707760ef46188075099213142708d270f0614c435b82b50832106c017848504c2004451d89f901f204ba03bc797117a2c7a033c74b00cd01d6302905480cf1bac649816280bb1bc43ae82a880b31e74534405788b63c9202ac0150f9238343ee87d9043e012e1fa87590c85008600580211b16012a005c00b142e0df403a807700ae01e402a805900ce334c0058a1700ba277c1938dc113de284c0438a0312e61e743cc81050bc6278c79989fb0f3608f408c89f713ce3a347048408810f002c00a8a1680cf002c50b837d0016285c02e89df0de20ccc005840b142d002e02e89df00f201dc03a805900aa015c00580871e66019c35c86bd0d9e282c509808914061fd44f7875318062ec415e8c1b19860bda044c05700b201d403b807900aa021c79980670daa27cc3678a130a4e1ae43be805700b201d403b807900aa021c79980670d9e284c35e87531415019e04c8097011227cc0338a130fe2280c3f989ef0fca286c005805d13be027404d89db06b606a405284210252146c17b40a580ca19c4308808c8137025c4fb809b175102760338a1301321fc450187e51436183c3ea4099812e27dc04489f300ce284c3f88a030fe627bc3f28a1b01360a1c290860f0ce22ea44ed409780ce0262044c06714261f9450d805700b201d403b807900aa021c128406780ae016403a807700f201540438f3300ce27bc3fa87e91406286c044805d13be01e403b807500b2015402b87050a4e31145d98c03036a334a033c05700b201d403b807900aa021c799800b00ba277c15e8065012e280c3f381df143627dc67387a300ce278c4f98cdb0e0a276c0528d38812f002c04b829d1859025e02e89df063627cc02b805900ea01dc03c8055010e3ccc00581e917621aec03f8cd3086619cc04e4089845227ca043c087030e284a043c44f00ba277c04b82bd010e1be40058089141608243a9874103c61e12044c05d13be025c043831b13e6163c044409793de1fa40a5400b812e27cc0f589f700ce281c0058087810e280a005c1eb13ee25cc298809713e6019c50381871426163c0ad800b13ce026c02e89df00f201dc03a805900aa015c07f89eb059a07fc4f7819f13c60e443c985b3137a334c23588aa83ff01744ef82bd0f3e2f1c50d89e319ca276c0d4835b0d76317464a85f283d71e940f5409994261f9404c41eb812e27cc02b805900ea01dc03c80551e661b5404d81df14061e8450d881713f616740ef8a030fd227bc31d88990ad1056e04b89f300ba277c03c807700ea016402a805703fe1be4799806713ee056c50181df8fce02620adc09713e6015c02c807500ee01e402a805d13be07fc37c8f3300ce) (ReplayFast.packedGroup 6 0x16e31c863d0021014601e8294806f06a4550403380a2274c01989d70fca273c01989d7006e26ac02889d300b6271c3f38269137d015e31d88cd0073212c00840338f4200ca01bc3fd006601443d08098806b11b44538ee8806726cc02889d30066266c01b89a3064600d484489ae806b01dc4db805b138e01f401a899f010e26cc02889d30b1600cc4cd80371286268a01bc077136e00d44cf805b138e00dc4d780391386015c37589cf0e66027202bc05b138e00e403d89c2807311ec6bd86e50ece1acc77d814c806f01dc4db8033133600d44cf803700a2274c04b833507ce26aa01bc9b30066266c028908913a500d6019899b00ee26dc02889d300b6271c1978035041e1a4201ac033133601444e9832f00ee26dc4d9805b138e42244d7807d0066266c02889d3065e26cc84489af111e2f8403b89b700ca26ec02d89c70b1637e47248997021e270a019c077136e26cc02889d300b6271c01b8033006a00e44cf8057137e162c04189af10e601e44d18997203a027a041c08900ae26fc03b89b700b6271c02889d30106273c3a986d5138641d422d87d88113015c4df89b300a2274c2c58039133e01dc4db805b138e336c4cb82d90f16268a041c0510fe2274a02bc077136e016c4e380570dda1b9c4e789c30e4a18b44e54057936601dc4db8039133e016c4e3863b1b3626bc02889d300ae265c198808280af16a44bd8056810701444e9858f00ca26ec298805b138e00cc01a80c901060454221884713862d7434881d907f204aa03ec9bf0c76366a03dcf2913961e8c39489d680f31bcc23d85ad119500e603b89b700b6271c01c86f31e52272c3d389c30e4a1c644e74039936601e403289bb0a6201444e98033007226bc2c7807b0a8a23641b884930daa021a03cc06500fa26ea03bc065137626cc02889d30aae15e473788e117c201e44d18077064a0c7c18c8323132e26ac4cf899b007a26bc03d8c3f00fb17a404e407b8886021a03bc55700a2274c2bc8e6f11ce153c02d89c7006e00d4180807707922ec476589cf17661fc44df407980a2274c03d89bf00f226ac3f98cab139d01e602d8079138d01ee02889d300b6271c3fa87f11356389c4e7407987ce08da03bc55700a2274c2bc8e6f11ce153c01b80350c0101a63d7825e80a300d401c8069136e01440028015137e1e6c4d9852f0aea01da028c05b138e01444d786ef00d226dc0198035108e01e44d5807b13820d4c2dd879b082a266c4cf82e51366265c4b380c90af6045203dc0791356234c02d89c700a226bc4df80650f3a26ec4cf879b136637e44cb835f1ac501e603489b7006e00d403c89a3002a26fc3ce899f058a0c4c17f889510be01ec2ba8d6a80f700d4739842a80f300544df8d750f3626cc43688d300d226dc02d89c7006e00cc3cc89c305d61e5c4cd89d71e821a2c5f240518f3601a44db8033007226cc2bb8051132e1e644e1844300f226fc04d88e306e2124c36c86d1133639ac4e7407993661e644e1844300d226dc2bb852f006a00e43cb89d717ca234c00280778aba029421540518f3201dc188848b02120144034805b138e1e744cf8329065a0c5c4d5899b13461bc410581d680ef051403489b7136615dc2978033006a110c04180c900f101a602d89c70f3201a43cb805d02ca275a034c99b00b6271c5a889af0f32270c36c8077132e1e744cf832d1b5e21bc47e879b13661644064806880ef016c4e38b51135e1e644e18037006600d418285af0f3a268c4cf82c51ba2266c18a86d903a2219202dc07b00ee26dc34a805b0f3626cc05a89bb0a62022403e89c30d7e1b044d7899b141233042d58c8d19220d5c3cb8d7513460e6c34889d7058a37ba04fc2c513a9022608c807a80b701ec08c807b00ee26dc01b80332156241c48688fd00b601f44e1809f02b6266c0448daf1e820cb44d588b5132d056e04f90ab00fa270c486854f1216093c03d8077136e00cc01c815b0f3632444d989af0886124c3cb857313ae1eec3998703139d056e188834b0d21027e6ba807a80fb1e6403dc9d300ee26dc01b803902c61db40da8997013e0ff40cf89cb0cf6077c0f189a300f6266c1ad807d11262dbc35386a30e7e1ae4649407d934601dc4db8037006a1a4417f899f059a056c4d3407b80fa00dc019807b006a1b2c855890d00b6153c116822b04d60aac43e88a306020bfc16683d883c70d141f38d1683bf01dc4db81df13360c8c19789a31006267a0efc077136e067c0ef89a30632267c3d187a700d6275a0efc0fb03be210204fc9ab13a608244d581b5132e274c0b18077136e00dc01a80390c76386c07f89a3134e0f2c04f889316de07fa0dac9d303c626ac3fa89bf00ee26dc03f89d302c601dc4db83c9036a268c1fc83f708b62e6400841b593a6078c4d581b504131fd44df41b5806a274c0b181b5006e0c044498b6f03c601dc4db80390c7603fc0ffc7d9137a1cfc4e5867b0d4d078e03b89b702c6078c3ee81eba216116a0f1c16300ee26dc6b2892e833f1d340cf41b582120c9419883370672268c4cf89ab1336061e3d781ac82c701dc4db89cf030e265c3f989ab02c61b0c03b89b7006a00e41e483e7125e0f844d18e1f134e0c944e582cd1d61061e4e78077136e061c4d785ad036907863ec87db110e116a0efcc4d08b506d603b89b70fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x268459781c9167a113403980d702a6112c0e3857f0ae6293c3d28b05009a09ec4ce81e5033601f40e783490269073e10c90d11b69066e06b819b1d32073a0f2c1e90afe378c4ba81b1040a080c5838a850d7a19cc16283190e761ce409581e50f2a20ac2a78b6f05fe15645f841c9838e15fc527826b1f861eb459787a5022e071c2bf826b167a1eb459787a503920ab63828d948393019403887ad13422cf40268b2f0ae6072472a8b590a2e12ca0e4c0710ae62cf43d68b2f134201340e4844b1b0a09563a6871a83931eb44d08b2f04aa034c2b98b3d0f5a2cbc4d081c70afe05a413582ad00ca01c42aa871b057e07247ab42bf934201342b9874d1be50ab63d2871b0e9e3652135c7ad0f422cba0b4c7ad13422cbc0b4835b0f4209aa0e4c6f3009a090c3a5871b039239545ac426b8f5a3fca0b4c7ad13422cf402681c70afe2cbc2b9816904d60e8c0398fc3089a13a425a86ff0e0a4062135c7ad165e01943d0826a82d3035c0b48cd084f71eb43d48b2e848711e428e84b2838f1eb459787a118e104b61a48cd0820b1e9c57c40db8f46120202cccff04f60164558879705822c0a02cc79d14d21e5c581876d07fa016451780db15ce041457e89b513ba1d3413387db038e0f2424741058f322be43cb812c81b71e5c581879915f214543264059820a1e6457c89c5158a1e6c56b8443002a1e5c24d8059149a1e7453481d104862bdc5738f9f0ce6036c57d82a98dd20aa2121c79900b21b4c57f8a4d15f21ae4360833315f504b63948b02823f162461b40598f5a349c3cd8059002a126a02cc0590f362b5a02cc0590f320b645178cc1023e0ab4581836105ae0afc55883c70e06100412182bd025a109421383e11e86235215fc2ad16060afc08fc79705b228bc735811e85b30b646ba42db80ba01aa16cc2d90b1a005457b42d98f2e2c0c16c82db071e0e74133835d16061e6457c806b0e662bfc38182bd1926107c1ef875085b71e5c58182d905c60c5c1fe879905b62be2171c79716060b641ae80c90f322be42a082e31bba0b7c30b888917e615346488ac485c70ff43cc8af9058a0b6e394873313690b6655882c1802a0afe3f78af6855b1eb46934221829a0882155c3f10fb614348779103031a062431042a38fb60b6c38d42998e4e2c0a148c093011e017a147c3691ac107ee5d78e89228203f628280fc82b7056c42181fa851b1bac0064277945e18945184273831e3a4211bc237098109b65628625158d09ae038861c841308241bb4251802a3e62092c12515e1093e57c8395150d08de4638162845b0fdc1cb422b964a29c418c8a8a8453027c41942218e621cbc0954217961a2bcc31280651601084e67a8a59229a2a3a107c81315d907366438adc82f30734576403382ca04aa005c033001605e2105c03300161912104c00b072507fe00584a0803f002c00f41f58016141a075c00b01d50796019853a83bf002c0fa41db8066002c68641d9801600cc6cc41d7806614f2012c03300160092015c00b006600aa0e1c00b169906f6019800b087d06ee019880c836b002c0198d14833f00cc4044165806620020b1c03300162d2a0adc033001620c20a6c00b006619920a2c00b102104be00588248257002c41141278016340a090c033001624f208ec00b172d046e84086df14a1029658b8b1f0ce6029208cc5bd09a502960528b1e821f2a1453d87ef0f2e2a42052caa7157a29648348a8e813f408c553407d8de606ea01cc065007101de2d680768073027c01c87a3035216b43d4803d06a201f41f6807705822ee429083b480cf019c4ac403980720ed404f87a30b5a0d44174812b0266029409c888d08263c4c00840a58b5a148c4468011021e0ad4090856d0946310a01cc7a3013e16b41a8811b05da029423b8039024e04742b581330c96043e62e801080731eb47ab8039026e067400882b509ad00e607c8567007102961a8811b05da0294038809f0f5216b401e810f0ad215b408e812f02321e9c70982c10dd6108410b81c30532116a097c4491e5e12b208dc0a500e200f40f281bf037a046c3d1809f025e116a099c7ad1ead04be3d682a31ead04ae0ce80f90265046e3d1809f1c661eb47ab81019aca00e2052c09f014a0d44080845b07d2046c0d18073055a107a08dc45b07d20d4421041018b5a1ea401e83510ad238cc080856b08ee00443d3884b07d2115c29684b5024210741568e370fc5029604f85ad007a1eb408d819d025615a40528477007104ae0d1807306a2116c15684d6814b029423d8b42821f043c176411b813e16b41a8811b08e611dc2518119026e04e407c80d5002201cc15681db1ff6107208dc7a3013e16b41a887ad1eae15a462e845a8233034486a8132821f046c2b640a58b5a15a204fc7a300a102260328351074e219c1f080891996107c0ce82bb02a2005c06883da813b0a3c139409795ae189456c4089874e2d12041c08914b501461a8803d00a21ea43d380970106026488387e50137088457840998f5a1ecc36e8a571c922c5204bc7ad165e43043d98e491d8a02263f38a4e810f2bd43e98ae480a30144191856300a20c8c59d805106461e8c5488351010d020e0d48082810f06a43f28a8d0107114c853407d83520d44335812f0ce218e42908011076a34fa03dc63b0cd501de29382af07de) (ReplayFast.packedGroup 6 0x17bc3df80510a62050c05e800114ba299c4d888e111d217342a08f5b17c2151426c8547018e02fc4aa804b226629b44758081059e1cec0054001828615047ad80bd0096014403280590f7e14c402385ef019237e446988dd17420014457884f101624142e787ef19fa051c25f8ce50002099c4b68e0d0e7e2f3c0b98153136204343148d671482119c0938799150e1b04243415395020b141c38383071e19ec69b838915de1d3404e414780ca01640a180471bf2234c00280bd0f32051c1278aea828f019402c8143008e37e4469800500a2150405e85ef0f7e1fbc67e835d0a62012c7ad89050f9219cc399838320b62fac15e806112da0f846538bce828702f4025805100ca01643df8531008e15043e48a23146a288416281430f3228cc0a386730e0e23ac47087330fde416c67e82bd06ba2124030892f194e017a0a1ca2d009602f42a08f5b00a2019402c87bf008e17bc03280590a62288c51a894d1442287c25f8d5900570b1421d867312c60744475879510660b0c234886f11c2241c40588d3088a18ac1708d2b0055012e3cc8143017a012a0a1c79d0f3205540a1854102a6014405e806500b214c402385ef0f921ba4377905b0ef214fc6c68e09134905563cc82da82a71e6417a80b9008e1e643f78e528287050c0238bb102a5050e02381430dd2054a0a1c79909ee2ebc035404b809601aa05ec0bd0f721e640a183aa82a71fac100414380d6047e141810f8e9a0a8a069c7dd1d3e309205ec79917be01aa05ac6d9023d02a605481550285017619081d11b25011e3cc80472031012e02e80d2808f011c02585ab0e02378c2a087991aea07b458280b5160e19cc02c8531017a28c40878a85058a0dbc41983a111022acc49f8c8d1711043e023804b0b5622348778bd4817b1c042d581ed160e1e645828d75138a2acc05e8a85069a1eea05ec3a10ce6378c48a8401149d012e02387011bc6150402886ab017a02d458386fd0f3a1e646ba8b050ce6012c2e089c519821eec5598a4f069a0e8448a8a8480972c1c3398ae90a821aac518836b13522a145f9804b1a46099a05ec0470e020cca023cd970f322c140878047158e14543a682a90179043e3cc907e817b150405a8b070dfa054a023c54115661e745358d5f1616011c5188475172a0ca41d0854100ca016437e853119ca377413382c5021e0dfc1f88bb10555011e3cc85410f3a29ac6af8b0b008e019437e8ac7160a054c05c8b06808f02e42d78b070802161405e82670bf2011c447415395d2014432d414788ea28a45158a3319d228c409ac5e11a9904c63cb809682472b94587849b188103f60a690ac81a71d7435780c38e3a0a5c897404b802a0aac0254097812e1dc405cc6e90665025e5958097157e02e4590879916321c9459384f11d1203f488f40b98d2a1dc204bc0151bb62c3a041c1610309015606180cb0065012e3ee804b0fb101463e4862300a2015410f828306810156311805509ea300c57680618fba1f643ac892e80ab188c3ee80510c46015413383e711be0b341f483eb00220f24278806500b2189458485370f92019c0308b070cf625fc41988e1120e234c041826d017227143cd80970dfa3d6c3ce8b95187102e633d806516161b1c5278cc10f3a0a82041c4f11612019402c853708c2318c63a8b990cd1018631183e907d60182028c7c90c46085c75286b11fe6006c3f3806515ee378c05c82771806188c4208c6900ca2bdc29b884b00363bf4041812306320c8c535829500a21e9c15e8ac71402035c230867300221d643ef83e121ee0b34069812d9756241c1798bf08247188c42580830f65035e1f58c3281073bf436580d7010624bc0088117857a30ca06bcefd0d7227343658849057a020a05cc5370fce37943e480b918d20f9c7068ccf205a035c87b8efd1612045c53590bb1d9a0cc41ce828b11020b7c16e808303fa07142288b04822f04240d680830d9642fa05cc109064a02e416682c521ee29ac4338921074e328477e85cb0516020a05cc0e5064a212c05c80d707920fac5c38011112a1d6442f85610f66116435c86970d5a2c1a06bcccf205a2ce477e40b981ca0c945fd88eb17560f244478ccf05fe1ecc34e8efc80fb2aec18f8a8c80371eb459781c70afe35c40e3857f00362c2c3d68b2f0e6601f200dc7ad165e1e8400d87ad038e15fc59e8b2f0f4a086c7e181171fe61d3438e8e1d017222f458340b98dd6143c403401b8f5a2cbc3d2801b0f4202e2069c5371bca23aa05cc1171f85006e3d68b2f003601f63d08fc2803707240e3857f0ae62cf43d68b2f149e05a43d28b051342013413d899d00fa155406b80730172006c58386f3096a148c5a4401b8f4a2c1400d8519069d006e34a801b091204c45ac40b98aaa035c0398de30f4a2c1402681e701a6132421b8eb908b211c458383d70d7a19cc57b85370172048c0f48bf1120e23ac1628a85040e004423680f7035d048e05c87c9009a0ab411f40b986b63faa03ec1c9038e15fc2b98b3d0f5a2cbc527816904f62684226844b00e6035c03e80b90f9201343d68123204e3fca091c7c90f5a048c0d18ff2824704b46688f47020e0d6c0b8818b028e0f0205cc0d70f921e94582804d0f5a079c05c812319a20d6c7f94123809a048c11f81318e661c1458540b98262057405c407d8f5a)) (q (ReplayFast.packedGroup 6 0x372a0d6c05916021b54305898b15ad069e4168efe82c701645808af90daa058a0cdc0a300b22c040cd86c90325066e69481638146058c0c9c75315f5058e0b180a300b22c043d9858315ce18ec3ac848282ff0a1c448841f034e14aa046c60b0c220d9430783bb011905e63928d2c81b7036c57f817904d22bea0bcc0db15fe0164580816902c605e43ad8759176624bc00881a10f1a293436587b30ae619bc292877b076a108a0bcc0db15fe0164580816902c605e41f583e902fe2ecc0c982bd082e293433786cb189d064e06d8aff07d605fc3c1417981b62bfc02c8b0102d2058c512845d056a2b9c0bc8193109a28ba0c9c351035231720bfc51f0a4a00441da884b07d20ad481c41798d72036c3bf8afe82e325dc75b80a3020b1d9c00840db81b604120b4c7a31605058e0b481630622016458087e506e62bfc3d78a83064a0c8c5178a4d035205fa0b1c16314d105a602c851282c70164289805916020cc4517831915060cbc526832b156206a40a2ce4517c5050e07381c2824321dc0ff411f8fba2e64116410b87e21d645e781dd0312042a088c0651a5103f64708be110f626a43e88386819b1e6c53f80b3800204c2031c0b52282018c5928e1f0ec6064a031c065160202d41f08aa707ce027c8a083c9131203f43b68d6515e6085c29b811f00c61e845968cf101661f3c0da40b380ca2c0429b83e1154e1f1c1f3809f106d018e0328b0115e614dc05a83e7042e0f8455387c7013e2a3c8a084ef07922c344c48ae300c62cbc475879510ba20dc42282c311c223940da84290abe18ac0a185e50242039c0598839107a05340b2814503e609bc41440b3816a0f9c5478af3165e01945808537042e0f8404f8aa70f8e23ac470855f01ce2c3442e88e50bca2fcc05983c91312018c41b81b510320ff408880cd126e0e743fc411f8e1e19ec6c18b1f051e1b8427b4111965e018c5718b0115e614dc10b87c7161a2624475885d106e20644708bf311ca06d42af80b30286179407381450732033207ecb291d4a17fa05acff30f4202a60328c7f1fe62c3403180b5018e085c59780a907920fc41fa83f30022047c3d1806516022c943e18a8f15c614c455e8a7516820b140b18c0309fe142407e8d8311d60b0c447811105f607a45eb411f818e047a0b1cb1f15e62b8c29887f713121f0c33d815d03b234f442288f5080a0f441e988ed08c211a432c814d028642b2054c0b518fe2ec40638b2f042e0d9c03280631fe62c343ed87dd0e9a1d645e781dd02e606241d780a902171f5c630830e815329d458f87db0e9a2c9433d806516021f0c5798ae30a622af45478b41058a05c469e884507fe0f4447684691a9e058c6e4810b015102d663f8fed157a2a9c05a817919b229d41c8819b00162c940d681690cf62c7a0b4c0b519b22af45538a7507222a3c1e5809f00ca2c043e38ae30a62018c5868989164a08a43ca883711a6227c0b441ad964a2a9c55e8a8f0796027c0328b0115c614c40318b0d1312300c311864b1d8606d475d88d718822b420cdc19b00ca2c0455387c715c614c404f8837042e2bcc55e8a8f0796018c5868989168229d41c881d9163e06d46338b248337047c7608d8283270a8c3ec4179954e2af405a8a8f0796027c0328b010f8e31fc7f98b0d0f462d040b8cbb1163e32f45478ae313121f743ed8f130d321d345798b250cf6076205acc7f21de02d46b28bd4816b3fb405a8ec281fb1d4c370877c816b01945808ae30a62018c63f8ff3161a1a1407e83a518062ec41ac8d83045a296427f80cf15a202d485840fd954e05c40328b010f8e2cbc0318ae315e614dc10b8c7f157a2c3458f865b0ce6064c47685cd096e03f412a8b2481fb1f1c47685cd11ee05e40a183cf097603f20c9c06516021f1c29b8ff3106e0b1c85841798f8e262447681b5028637242e682d3097a1cb40ed41719fe62af41c890b081fb1fdc20283cd01fa19620b4c5310f860ddc1ba81b5027a04fc0a082490496093431386530379059e23d8bd682bb2b8c298803a82ab07e41e882fa80f716a40d4807a82a70fa41f5801108222e420a3c5270b62401c5d984070cde0aec0d08bff0021050e25c85e70b9902fe1ad8ccc817b24342b5854f1735017653880c9146d000600a80008097004431c81aa808f006486a4005827a03340dd883c80031e743cc80bf1aea000405e806500b2011c025805d000a2c543938b130a2a050a002c7bf0a6217bc3998a8d159e0b14002405d80ba000405f87c90b56323412841438fde2ad202ecd75017e41c405e806500b214c402385ef0e662a341008a5700ba28e2025c0bf0096362205fc0bf0001031e6288d6508b6064a05fc06b00171d340f040058b123532000c0470fd61e6400080bd0096019402c87bf0a62011c2f78201000a002c5408aeb14ce05e455782c5106627144698c411585002e002800104021e6405e804b00a2019402c87bf008e17bc2ba8d75001602fc6fb865b11c22ad40b3826713ba01aa05fc7bf0a6217bc5448b11058a310422188d3058622bc4ca85cd0e9a245a005c00b1596271455b400b8aea019402c8531017e33044e28a45156a29ec4b0800a817f019402c8531159229f44b28aab0056291c38182bd01ae01846618642805715d4005c315005500163f7804680031e640328059008e) (q (ReplayFast.packedGroup 6 0x1272005c2830016043a047c0931cea0dfc047813081270fc41878093042200041f8837f17622ecc7ab409387e20c3c0328093038202ca049c08f01060fc4187821501c23472047c08f01260fc40328e751d6a0a6c0ba4131831a2ecc112410b80023dba070c3f106120c3c1018231046603fc07087d708b6042c651805e81c3020c72f875900d643aa059c0b302c20e32041c0010262379c1f88083061e0a5c65c817701fe03840a44177800204c46f383f101060c3c65c829704c606bc0bb818904fd05de09883f101060c3c6f3829702ee00443b3802882ef0fc4041830f026232e40c2413187e2020c187813103820a5c1c08dea8263020c0bb813107e20c3c3548e748263020c09883f102ee08cc1c6830f00ca2164059821501263ad20bbc0010262020c0bb818996ea3f420bbc13107e20e34041830f02ee062442c8eb483130fc4041830f02ee31dc1088011030b1f5c1bf417787e201940488093016608543b3904d1cbd04c60418131018e03fc1f8830f02ee052414f82911cbd05de1f8838d00ca02cc0b0c18906fd052610a875320061b8472f85090fae3af2098c00101fe03865ba8ff281070fc403280e101060e12070c0e107e20194098829b1ce904c66f5826300da0612070c3f100ca04c412c80e082633d2405940e1854a03841bf411180023d92070c18d08b62f3c73a40b3870a04441c6406780ce01941d940678002019402c87bf00ce02cc6aa8b2d0e9a13440708eb70fe2094a070c00101661d347e840b38fb20194033871d04ba2ecc059800100b21efc59680671fe2094a059c06512da019a014c001144a3d5a006c0011fe6000459682ef147a2afc19b8359164202cc382852701c200345ce8759005103861fc8cb481731d6c008400d9522003422e8e790459003655f8a3d066e0034059caf50b0e174a019c00113122a9c5928141027a00ca04bc2cd1bf627d2000c79d038602e40004015836a06b2000c14901660054327879b14ca00040b087990f2e0bd404b400181c2099c1638add0002122c0e4861715aa344c67d8bbd11c223ac3cc81cc802b00540bb40cd88761784339819b11d621740ec82c301d20bcc48388e5088a1d145b382370b9900063cd800101662b02000c161002a0004066834701a70f9c06987dd038e0c1c14f845a80031e6c3cc81e102c207940988b510ee204040008ca483cb05841af8cbe82631a3c3ce801502623d6c07082670002014456a8a2b14ca073c62541e18e021e5c04b800118f9073e1bc88e08393038413387c70379071e3ec8fe908b5070e3cb8097000228720dfc4610a6e21120b0c79b0f2e025c0008160837b019402c41778f2e025c0008176835f06fc13a419f846a100a070c131068200543cd8797012e0004070879915b61ccc4ee8ae081c31e5c04b80010f3603820cdc5371f0e157a0b0c01501c1045e163813f106e450a046c267154d00ce25e84b90065016602c8b01011a066c55840db8596067a046c11715f6023457b805916021fc40d78aff0036036c0d68bb10ea62a0c1f5805f0a1206ec8018161149906ee15e86ed198506d64bb845a835b25dc1b48bee83570eb41f08e0d0fb62f3c0c48b8082d3387c49485c6822f045c0d58d24822f06b457c8059160205a4534808d15ee2b5c2c587f1035e3b8c0fe8aff15060cbc19883e7149a28bc08b8b5e835f023457b805916021fc40808afe835b34a40d5c059011a144a0b4c059011a05a2080c1eb1c7a04020b4c51302d105864a18af88223058400b40db811a04440d58ab107ce3a245d880db15f906ae02c8b01033702343fa8af6822301642898b02811b0164580808d15621fcc08841938a4e16940d5411182222a0c6558afe82c71cb4395812a82230444534808d1562016458087e902d1044602c8b01011a2ac41778aff02c604443f48b0301fe064c2bc85930b1e2b9c5178ac500fe004c7ef882e832704446018afb00b22c047718d2c82c701640468ad70f420dcc58140cf8a4e033a088c16302221f6a0bac31d0107020c1c6416382c605d20bcc7a10c2d05d602c8b01011a2ac43f98afe82c72ecc149811102c639fc562416380b22c040888bb30c762b9c0b18af907ee2a0c0468ab1063e1b5440b4163811a2ac41fb8a8307e62a6c14e8293182a221c57d8afd0cf6058c56284611e96293437c877e82c7149c37b878482232ecc3ad876515fe2bf414c80db82f22bfa046c0db011a2bfc0518bb30eca2bf43938111167d036e051808d00b22c0457f87e5160638f46aa817915f90236051805916020234562831b149a036c365819281b7016458080db14d20234562831b149a0cbc29387b30ae6051c4628ad70b2628ba046c0591602066c0b18b030376023452681750c16422456b417583362be404681b500b2122c3868163160606ec58086d50faa3bfc2928787083606ba046c1b515f6016458080db14d2023435d8ef9145d02360cd8163160606d457d808d0faa3bfc15e81ad081e05d2046c0db14d20164580860b011a2b5c79f8a2e835b066c0b18b0303762be420981ad0fa906ee06d8a6900b22c0418c832f06622a0c5268a2f071606a404683e3181e069a0dac0a301b629a402c8b01114e06d418c832f06622a0c5268a2f07ca0e2a0dac0a3114e06840cd8163160601645808af90daa06b477f81af989e) (ReplayFast.packedGroup 6 0x574114811701d620dc5c189071102032c44e81f903ee2f341ba82710e263b0c395868d004604ac34f84650299034606882e5000103467b180af030a1e7c0f681890a6202340f28391110a07640a48251122902be3d387a30215016609d80588153075443081f4804f1b8412240018002009c05440a1842e07040da81ff037d018609e813f0441009e00081e1014202bc05a81bd02921e940c4853103d63b0c2f1872f04ae05d433d87c303ce01840808623036a06bc0688845087620cc23088d3004e34ac45981f481a306bc16140af80020524761811101571b8419940a982223b0a052c1f12289028600080a103b20b1412b40a1800205243d380a1030a0b1c047808c814300041ea401782a2005c06840338bc21732007c675049a072c0fb882880031a1408580010f420622000c1e1037a1f0c342825d03d615042988001035e08d42c4811f0202031c6b281c1001e1f643ed8c1b08b60bdc14981670efe1c14052400f9aca1d6c22d81ee800307ac0de85e10d0a14c40f087c302160974396872b0cea079c000873f0eb61d4c3ac800f02ea00440da864b023e040406387dd03b20794046809f079223ac1618795106e3534483868b0882227c4768c010d6a0efc0ed8209117100060508541000206d408080a8800307ac0de85e10a621f0c396872b0cea079c2ab87db0fb2306c148801109fe1df435c87a3030a063c0ba865b03821c140f6802b0002076417783f10119003e0f581bd0bc215d434281e10f860974396872b0cea155c10b81e70e7e1d6c3a9875902ea00440b9803311c2241c0078c9f015e2f440f684670d82049c3504033837a14dc0f087c303ce2f8447488eb05de30e42a28dc9011a02ac105813b03623382007c68504ba07ac0de85e10aea150429b81e10f86042c39686750aae085c007868b187e0b0c46988af0b9a372401982a9015100ce04682d30065003e3a98175037a07ac2ba8557042e238464f84670a6e157c06e8bd1120e1d6439f85410cea079c35081e9023a0764116800f015100060de8557042e238464f846717a21f0c33a81eb0bc202bc48381e700021cfc5e786a102e6049a000c0010fb5063e0f581bd0bc2300c5d887530522063c008842f09fe07043be82bb0dda07b2177c7c311d20bbc25e85cc85cf119c22082e685df23a44758dc905a6076a12ec1e103921c940a4411f84ba047a175ca110d76084a174c5a9005905ee2de82ae82b707c48a3907c81d70b1c43840c5801601aa032c06304aa32ac032400782f61a8c062815b000e03aa0cbc33b032d000e164800285cb32ac3c942a982020aa2171c5c90c3d0b862e48618802f172400b41518b92054202cc5d900b10b6e302805885b318dc02c42cf8c620162165c5fb00b10b06265805881671db4098401f8d7e02ca001c003003d03ce2db80f2857f1aac1b542bb8db230da091c5c90245050e0748142810f021c0e140358dd600d2156c34518d9015678b81d88047008c02a42ab865613f208cc1190955040e0c78102807f1bcc01f42a981fe06aa121c6eb04850a962cd8c56854717d40e142a18ea6305203ec07d039101d603a81d8849f093c10c429d923a072214dcb7b03090a667e181c2852f27340f54295a24206d2089c11303c90a3e86081488507444c046427f9dde05d213dd0d7038509e688381c284ef31a40ec4275a1ee0232137cefd02e909b68a9808c84d7453c0ba426798e206d2131d0f303c1096670281c082f33fdc0a4410591a2062207bcec5038502de34d81ec80cb03dc4788abb0d8629841988a2700c633dc12a83110f62332423f806500b2386c0428ab9016e22140af8179155e1cfc33d82c702fa20ac42e8aab16de217c0268b6703d204141fb90e1061a188c06e8cf8820b2aec13c86ff209d03de031825501ee0214836810481ef0c4412a8cf714c20cc46dd8a2680c733dc12a82590656018c55b83590461018e12c832b1566095407b8aab0b2a08c4877806500b2002c08f845b1572188c55787c30cf6118429b8063108a2f3c1638e7515250976877845a840f175c02c40f799ee03dc382823081ef03dc12e823081ef33dc12a80f7040e096403188fe81ef09641958331144e0c4412a8cf7061608c443580f71282097628e865c84b329843fa8a6a80c709541958331144e03dc0488311045a0c22000c00100c502a600080a8816b000405a415d80020572115c001045509560008b408427000410942538002370a10bc001042d08a6000822883f700040fd409f8002027a0c8c001032109460008d82849f000442b424b80024362124c001123d08de0008902846b000448d42338002390a118c00118fd0896000910e843f00048a0421980023f4210ac0011ea508460008fb6840b0004818420380023f52100c0011ead07fe0008f8083e7000475241ed800229620f5c0011619079e000898883cb000455e41e180022c920ecc001151d07260008b28838f00043d541c380022cb20e0c00115a106d60008af2835f0004597418980022b8a0c2c00114e905de0008a3a82eb000458f416180021c220a4c001162d04c60008b34815f33e429b80af1ace217447285ce814b0004052412d80023fca087c70521d90386382804d0b7a2de2059c6730a6e205c2c1846111d604b2049c001151e2bcc2ed8aa68017002c3a68b77110e)))) (q (q (ReplayFast.packedGroup 6 0x12bc49181b5042e06bc22c8011021a067405d8cbb03ba06b2037c0330c26041416d853100de03d412a82130196028c05b81eb0392001c0c282c503ce05d407c8071011a1f1c3cf816902f202cc0da8217035e19cc0cd896305e211a406640718baa0952019c7a104aa1f541d6807100de084c06580a3009a0c4401984e3025603e404a87211d3643444fc823f0472129c20d8cd0825703d410980cb009a0c44379812b000100ce082813701ea09543ea83ad011a084c06580a3016e07ac02684ed096e04e43798079095e06d410b81af08b214bc6c388e111d204ec16087c7006504ee3e4800701ea0614162822b22223b0a09cc13709da041407a82550faa0eb404682130196028c05b818502ea000425b81eb0f920b0476187c70a6217843398d2311ca17340b48216826f095410980cb014602dc5d185190f4204dc0ce8011203e03e209bc0a304aa084c06580b7174603d40388311026e00043ea83ad00e201bc02680950e423a6c86889f9095208fa09bc2550426032c05180b717461f541d6804d06221bcc07c812b812a1c84618823e816f02dc68c86710a420a1a051c12b01ea032c12a8311026e05d405183e10baa0eb4647413784aa03d40fd8000814706f407a808d0f8e04ac3d081050392028c0f585e10382162429887c9000e06141628d4d1d85028e0de82550f42041429880f50382001c0c282c50196084c3cf80b702e205e411983ad1a3205d4339808d00f6028c3e381b50e7e05f2095c0f50002095407a81c3024f00740f940f981ea000201fc03f1939011e00c804681eb001c18c81828197001c50880cb0309011e2d6804d01de03d409c8011008e05ac32f40f581f203be2d684c68033013437f851b0b7a33446768c98800f095410981d91422001c00c8a8d01730af437c80d700870af46498c9501710066003879f02760762003c1d91422095402180070426006405bd0b5056e117a00cc0191e45010e0ec81270033001c0ec81791422084c12a8311057a002c06b822b017e107c1f480110eb23c7c0de90b30faa1e843c184e905c1001e0ec817914ba084c0038043151a1bb45448019150a0aac12a892f0a3e054a00cca890032096412a864f026e06f43d08101020a0a5446f85e10cb5010e0ec8b37000e00643b680f502c1001e0ec8179016e010c88d8f2303b209541d68e6714f2001c68c8b36800f006412c81d9000e163c0954007827a2a24339801904b2076436a8007052a03bc59b40079512006412c81d914ba0cc4109821b08c2052c475817d108a2eac4838743000d052e2ab87a110d104f63e3887881df0764508807b04a9010e0bc80b7151219cc00c825903b21b5412a821306220af409e896b050e0eec28885250efe03bc542873f008616543d081050886125c46088bf11fa2e845cf8cb30d4104f61098255057a076452e813705563254497413795221f9c0ec40b78426095407a8a85016e0af45b540f582e2095205bc0b703b1036609b88f90cd5011e4fc8046807f036438282bd053e03d43aa803e80330764508821304aa006415e870501b2035c4248d41192500660ec8019142104ae3d08a7e80330064093c0b715090066109825503b204ac1888127003214840bf911b02771f94548412b9422049c00c821304aa06a4188901b009a16f441a81a902f6063402d8bec803316f41888213009a09540d48139106a062c5f6812b027a12b400c863900b60bdc1588f3b027504f610982550622148428d801105620bdc09dc241047209f40cf40198b7a013412384b3095a05b42a986ff0032220a095c213009a16f41888255035220d40c58bed08ee159c00882f70562090424f866e824f2844109825505d6429c0ac827301b102de0c187f11e15016616b832f016d00060008058823b0b2c1034119845a01fa08bc7dd010a1d6411640d180e201b417140238966142c5bc4001800232ac011406180021ebc011c06100463b0412e40ad8df20af40d0890f075101860888023804603fc00040239ec606240ec800103c2079c442808d013e008c02c80ad0216070c0de80270bd214c40ba867b02ba20cc42e89071102239403080d1057a1e9c5ff8185043e0a0435d817681a306240de853103da07c432a86a70d721b3422c81c10a4e052c08c90070eb210e45d980110586429c0d08bb9040901863a387490e2201842e840cb862e05da057c4351afd02b6011800100b2027c04688851ec606240ec81e1012e052412881bd015e14c405640af87923202056c795113e1cb439587c90eda0ff432781e7015a0dec1ba8157025e24cc3ff40ad8f2a153c4158b6f0e261e8c0808171030a06d40ba8f9b076207040bb80a98a4e16f446240978f923b02011c02300b309740888ec0804702bc12a8185011a07947b1818903c2008c08581c3037a14c41bc888f0e621a141c881d90796079c4af81e9054205d4112867b03ee3b340758881019602a45ed4023811a07940578185072209540ec83cb013e22147b18189000207843e480d105961e7c76182510e561cb402c8023039609345ec8bcc80b30614046818905be03ac440852f08de06d410882cf00b1008e046818507220f2c0f380cb004604ac340853310a2227404b80ad042103463e4808d03ca02bc0c2839104aa07641e5809f110a3d8c0c481e103ce14c406881750cf6) (q (ReplayFast.packedGroup 6 0x1f0c16281af0066024a04bc2d9012d027e0298024805f00bc00040858f3e004c0428015000200540ec8149014e05d43398131008206d40f381c9002602fc0de80b70f4206ac29b81eb042e06bc0c4808d013e1cd42f087c720520b9c049822911d6066c234803d11a6241c07480e7030a1cdc06c81de817f00540ba81b5039207043d08189016e07ac10b80ec814f00540538000815f14c409a40218d7a2c1c54480211469010602080998202004a012c7890f65008606482c510ba1e541c18bf31842202c2f685f10a9224fc0e980250042037c08a40978026068416581a680eb00540004041802a004c05a8000802b1e8c004c79f0026060c004805900ea0054730825f0f42081404c40158082004c00a807507ce1f6c80588410012060c5e781e30f42016411a8098802b004c0c1800900b205c400a40758306002402c82530026025c0b880b700ea2c545468a5716462c7416281f100f639243d0809a80f701fc6d183c90e7e2e4a03ac013012e05c405b8009030606f405787a100f61a3c03a82c5029e1f0c61e85791e1902be04b80b7002605c403f863b1b4601ec44c8a190ae603c204bc1830012016412980af017e025a020c183001201641298040817f060c00480590026005600a801b013102ee00981ad12ee1d7460d80c320a20042004c0130012021603c856f17c501e6009834301a500260038085001204c405d87a100f21eca05dc085000e002409880af96161e84570858b0f65010600980b5016e02fa004c183010a2a341628b15000e004c0de8171002a06b40538b0b003604945788b230a6e1f0c33a88450336116407287b314721ae4125804d00120102042c7a1015e025c03d85730bfa021205bc4d50025025e3f88096816b387c494845b17dd025e0038013160e025c0b48b64815f001c0098171002a1fc404b40a7802606b44bb875d18362f4a04bc01b012e2c12051cae10b1e2b3a03cc01315c20a742c78078812b0b2c06582cf019a199c27080ae810b004c02980b7040901ee09880d680f302dc56740718a623222009c79f0025012e3af8b1c8027004c05a80130f4201c402581af023e08c2025c7a30026018c025836280e3004c038800b046101c600981bd0f4201c4298894a80e31e8c0c187a1002601e407c82c5035e155c0de80f50f86166406d80711ece018c4758833106e223c440889d177e252c2c5839f160a08c40b180c7107e0a0c17e83910146029c075407980e21e8c009806306c501c63d18013030606f43d0804b01ea08d40d780db20c603e43e1807900e214c42c58b05149e19d481a8915018e0e44141407180261e844a5404b8f46004c03182311762300c63284f68027004c025847f0001012e0de87a100260624298814903ca079c3d1818303b2001c162804b0e1e002c7d98463039205d4046807b012a19cc419883707960e44440889d128e0dd41cf81210365012e00080138f46060c3d08065002632ac04281310f66012c05d40138f42004c2b980710016040a038c0130ae617f40388013020a22143d18e671ece15cc0c180650f42014c34782050176149c475888f1c46043c65b857912ad04162b987a101fe040e2fe80bb822604142bc87f315e1004e03887a303060194009800b020502460e68953152d004e03887a303060194048863b00fe368c00980bb041a0fec50c81810f66203c3c440bb812201c43d1818300ca031c081409180e23d9c3d1818300ca1e84347810701fe399c44288eb01761ecc35c8ec70f1201342de8527188a008c0878a2501220fea083c065020704c43d9407184b606dc7d580710ae6041c31d8da3002630140dc83fb16fa040a083c0710f4606dc0838579037a14c47d9888502be060c3d0811300ea2bac6a18391122a292c1728db6820f15cc2fe87a1155a014c067810c80e304747d981b702be1e8c0c1806500e20b94067811b0f6501c60c1806500e22ad455d80978d9e1eca038c18300ca041c0c181bd0a62025c3928070812f025c44087b30d1a304a08ec7a115b62ab40db87a3030601940868e4905ca292208cc63f176608b43db404b8ae61e8403f8e1b0232004c1fc82370a36012a086c7f315c1041e55a87f31629041657087f315590216042825b0ece08b207cca7f0b162a1207acadf0b162c22077c6cb149d036e556858b1565036629885eb1f41035e00387b2819b0b3c2b440cb859e047205fc01b0f6502ee447865703fa083a059c2c901b5028e3e3813f1f5902860058000812f2a943018b22812b1d145c6815480cb0cac032407b8f8e12c2038cd1d0d9e1fc43f98b6515721e8c0c1807103521ecc003814500b101c66b48a3680670af400580d700861be438286ed04a205d40508bff043e1aea003c255000e03d40058060800f032c10982550622028c0038033040201b60de804d035216f4668806d01b22fb40b682e30c821484157406d8b7a06a4668806d00f500ce3d2803280db05b4037403381ea0854003c25500660a1c3ea87a100e200cc12a82130196028c00380f5030a0b141888287016e06f417080bf00da068c0b682b1025210846688cbb00220f842b985ad01ba041c0468261036a085c3e38b7104a2066a038c0f5012d01be2d6804d189203ba019c0f504aa084c06580a3016e013418880330bbe184c27484eb020a01bc3798079124a) (ReplayFast.packedGroup 6 0xa6a076c0090bb903a60078d4c81cf002414c40df80123fba06dc00904fd0366004827a81af002413c40cd801209da065c00904e9030e004826e8183002413640bf801209aa05dc00904cd02de0048262816b002410c40b380120852058c0090259029e0048200813f003c6e44099801e217204bc00f1065025600788ea8127003c422409180122632046c009164d02160048a90810300240e1407980122afa03bc00914ed01d60048a3c80b70024572405780122caa02ac0091641013e0048b0e80930024569403780122bd2019c009078900960048b188047002452d401180122aa2001c00900062c6400887e5162900460048003018a2c62001c0090022013c004800302660024001812d03fa040400d40038012000c10c8003004a00440c180550d7a008c01b80330c7616745ee85691c1a037422c8049111e241c5f88c0103d21cfc3f288970fbe2a341e48c0880930de47c14033806e008c0018025002201540fe87e515e224ac2c181a900662b3a01bc023006e13e40354037801e008c00180110306015433981bd03fa1f9452b8af11256074429b825f151a0b144f440238012000c012801100aa008c02d80090d7a2bd440b8ad303fa161c51e81a90067051407940238012060c0158b2b037a296c8048033004500ae00482c7058a2aa4548847f011d008e00780090ce61c944758b2708fe2a440f882268007002c0358003004a004402a802b045e002457a81fd0ae6160c2c38ad3147a149c382804d173a008c3c28bb30572101a015c009037a00ac019c53700e900ae004800f14b62afc0c182d101fe2aa2001c00b00d60024008818300aa000c18d8ad303fa3be42b9802b147a2bd40d486bb0c7600cc33740038012002c59383fd0eda0094008818300aa1af43278a5b2012000c437890703fa15cc3fd89391276208443f803715ea18ec5ee80c70ad20374554845902b63354548873f0fc100de00483fd0eda160c2c38ad3009228f4142803704ca1822001c00900162c9c4c683fd0eda015435e81bd0c9e150447e887b0e5a1cac0a38ad3087a07f477c85830ff6000c57a8931126624d45ee80c702ca04bc05981d701ba2aa40a080c101610156004804f9642301c00480c5164100ae004858306362b4a008c00900222c6414787e902e22ad2008c009002200ac005820080573ecc008c0090022080409685a100550056004800f0a6e3e2c5878015147900ae0088b6300120044100812d14b6040400482991c910046008802b009e05c4101404f8dda0cca015c0110fca1fa40c180251f2e411407f81bd0e82013c08d87b30056015c764402b8a6e160c5238acd152a19d401540118012015468e8011004901560048183004a03dc68e800914b603fc5548077157e033c4c78ad31102205c5ae8af5054a2f7451e80dd01f627d402a407780121d4c0278ad3102e2bd44a4911f08b901d61178af48023002437687530efe0a343be82b315a6147c51286d5102e00440c58bdd15e9013e375804f0a4e1232027c6eb0b6200dc80b804f114e090c64182b500210106004804080cf05bc3b540618012093c68e405b89f23472020c4db1a3900ce28f892e80573b344408992804b00240e340218012042a007c06700131e7c3d187a1001202dc007401397ce311a007c0750026002426e80010012003c01280210306016400480970042004c3d986b91d8e229c6ef40258596004c2b98095040a00dc029400f80120084009818300b200ac0078a49013205c40128a4a805700840c180590012004c56d809902e22bac012c579005d003e010818300b20024009802b001e02640b8814f005d003e16286d70042016400480130f8619d4012896901320aa40b8868f15aa057c56e80910f2a07c40078655111e241c46186a30e92050a015c021030601640048033005632ac545403380261ebc53f402b8f861b5c00487b30b2600cc07f802a806732ac511402b8012004c0d48e490ae600ac0198a7f068a303460c80370cd6016c0294033804a163c2bc8e67058e2a5485e834500ed00ae00981a914ba29941a2858f183200dc53140158c4a0202004c7a30f421e7c0048189030a07ac01081ed002a07640f38013029206f42f08531006602ec05a81ab02ea06d410b808d0f8e00aa019c00100131e7c0048015000e00840098033003600bc0d68bb10ea60fac02f850918ca1ab2019c0990011009629881d10dae19d440e87b2802b1e8c3cf8015023e009400d8013002a00841f3818317620164017cec70f650096009802f002b1e7c00a802103da05243d1818503a20004009884107ce1f6c28681bd03d600840f68e2b0f4202d4156868f031206ac0bb85e1011a0cb41638be880431e7c3d18025010a004c010831b0082001c01987a102e2027c030403389ba004a012c085195600860098085008201e43d18021036a2ba45758a8114ce06f415487a100160b144428ad51a86260c1e18a2d007e2b0a010c08500f2004c02080070066006c0108025035a2ec40dd84988043021403c81bd0016004c154888503061e8402080330036001c29b82bd0436122c3828ca910920a1c04980a7004225dc0d68d37002100867b38020814f2c1456d8a870aa228ca010c7b303fa008456e4093807e004a019c08500f206f400585370082004c10b81e104a206140ec82a90f42))) (q (ReplayFast.packedGroup 6 0xa2a015c013005201d4010802300360064015802d854a0122015c075001a00dc2c3802e8053002400980550042008c00d801900f2002c046867b002206f4014808501ea14c4003805a805300940038e1b01ae07f2010c01b0026006402a8029001201d401286bd00560034010402b804a1af403a884d006d00a600087a70036004c02a80290092001c086402980020d5429387050b7a05640268b9d096a10c48738bb3080e186a00ec119022d006e05880198026015400c802900461b2c00e8075109a006a014c00100aa007403a87a706363f5c010ccc70091007600080510f52040404340198026015400c8049009e1654248401b820200da00cc00900aa006408181fd00490066000803d0072008c0f186cb01ce1eca009c0090189003631d804280131e9c00040078f520002001c2d70003000405a8003000202040888003001200740404003801205c4000800d00ee015402b86c30026001c02c8002800f0004006801300ae01543618019000e000e00187a501ae1eca00cc00d002600dc000805700aa1b0c03b8009068600a40d4807506622132009c0090002003403b805700aa1b0c31d84f9016e006400380850f6615cc00980230d8e07c405e40138002003402b80550d86006400380090f66000c00980750b26042a009c001035216a4009802c8033398400440138f4a004a006c009000202fc00c800101e21f9451c8331000606f4006801b0182009c0108a8d15e20b1407285370f4a2b842f480fd1352336c2b088d30d2e025a00dc33119ca368200cc0010fca06f405f80f10012006457885370036016452b825f151a0b14015801d009500ae0f8800101e21b2c3f28af1111e241c46187b30ab241f400e8b22803700043f28019001206a41ad8029000e000c00d803306b61e940364029800203cc1f3802712e2391421082b700522ecc0154019800202fc3f280091c3613e40108007151a399c05b801914ae1b2c0f8807a803300040048e1b000e000c3f2835b0f4a00640368033899a1eca015c0670065009e33c808e80430f8403f401386b606a4009401b8f4a026a00cc001001a0d6c0d480a300271bfc023806e801b1e9414e4009814e0006004800b030600340328000801b003400487af000d0036004800b001a018c000400d8012001c18880d28013028400d80090ea6008437082a704b50026004801b0026060c00581bd0042006403c8037011a00ac02a85370cf600ec0688097111e012444085270f4a035c02d828b00462e745d9802700ea00344a883ff01bd009e3d286f70a4e16f4026882f0cce0db40d28104803300240098183001606f401080af00e2006408e8205007e020c3f4819101da2ab45578a7b144e19ec4d482c517e6026200cc0090026009c00d80ff003616f42938019015e00240098053021e18fc87a4019815e002400d80130042014c00c802680a71fa406d811305162912013c7e901b62abc0688aaa8013006c31d8c030306004c01380790036031c00883910056002c046863b037a008402a867b00a6016c2988ecd01d62cc444080c900920b7403a86f7214620bc0e28009034a0652029c22f0035009e00d80c70c76004c0c181bd004e08bc01f82370087149c0c980e3023500fe3f48aad152633945134027803618ec2d48e40803702c4009c0a10202017c0c1801b002600dc042802704d20152013c1bd0a6e00ac005808d0076223c0688049063602a401180a500e9004e00d8021004e006c080805f0306002c0de80af007e010c102805315da2b745448a3514a617a416280c901ca336c009821d04463962029c20500e2014c33d805d01260b141458073013229240648bf30bd238d2049ca7f14463074520405d8516292a029cadf146e307452a404380862b7452980a921122b2a021c0a900a6041c3d9403f815e006c080805f0306002c0de80210636010c029805100ba00fc3248b5a80a330d435d40438df202b4021403f9cce00fc29b8ac31df228b201fc2490076223c47087b30d922b0c53e87c51451006e080805f0306002c0de8021003602bc0388051006e016c042808d009e0b142f086251c1201d401f80ab00a900fe01b86250cf60a2c0498023007e03da028c1010036060c0de802101721d4c490900308b202ec02880cb039e327a05cc101015e017c05c801b0f6603843f380ee817300840de800b223202e4061823b0bd21f9c0668051057d030e00d87e7018602ec06580cd00a228c433d85371031017656f8a370b262a8c56f805d0ced03863f38b0680bf002c0008e27015e04040c1802100be015406b828b047a008a02fc7af00bd01ce51a828b143d017e1f3800b011e06f400d80730dee1ecc3f380c301961b2c56c8a4f19ca0af45188c331092017c420407380361ecc3f3829680331bdc29385bd01c2056402683490a160db48458073034a006208ec0550fd22ada08dc63d0b4a19ba08ac03701a20122086cb3100b5042e3d2805a814b0b1405240e18a4e0382043c0230d96021a083c6cb0d92291a068c6c9102d02be3d280218006002c010400f801e02ba004c00901a101b6004806c820b0024171410380120a8a00fc00f003d023e004808e810700240414029801200a2006c009001903e6004812281ef002484640878012021a07ac00f20d100c6004803081e7002412740f18012) (q (ReplayFast.packedGroup 5 0x284000c0010016001400180ff0162000c49080068017002400640078012000409880c50002009435e8054800300240008003001a01d4012800700b6164c00580b5014e05c40138055003207f2005c001001a01d4003805b0b26000c005808f00321eca006c06b001a002c05a400d80d6002c093400580120362000c005000202d2002c00301fe02c4000c0010f4e000c002800d00020d441d381bd10ce0f8471d89f1013a0bb420e80d5033a005a006c001000600141d383e1008a029a002c0050002022400140058002000c1a883a70512000415e83a710ce0f84812400380021e9c00180b5001a007c0068003001e0014017800d0006003c0628004801f000c05a8001003a02c4001c0010f4e00340078003002600540628022800700043d380010212003c0de800d004202440088025003622ec034800701ba03ec027805b00e2035c01b85e1141a18944708be101f215140248441014e00d4001800b1ecd0086007800d005201a4010802d0e66433a014c0a70043003c006801f801600c2007c0010f4e003400780211f7e006439980c50115003e00087a70002003c01e8021037a00a40088025010a012416680a7005600dc00f804100a900a600780290082029a014c001007a003c0038021005206f2007c001007a001c01081bd0016168402887a720c601ac008802500b601540428049009e0b34007402180021e9c0008021030e0182010c3b70042029a017c07d0e6644a2016ca8d0646295a011c73314720ce452b401b80460c8c0424019810a0c9403a401580460ce403a400580f20c7c042400380062f8447480951c6a027c16a82d30009004e528833914650036009802d006e003405a80a7003201242c1800900290066000801900ea161c3d3801581b21eca006c001002600b401b800d0022005402487a70035005600a80cf0161005600087531c4e021401c80750b0e0a3403a80e5001606f4027801509ce0a8447381e90a9e2fda016c00d005a02d40b880a6805b00343a981011b4602c200dc58312120092009c0010f4e01ac006800b1f6607ca006c01b005a004c01b800d00ea161c02b819900a9004e00d802d00ea0034009805700aa1b0c1178ba900b500b6009800d0036015405a80190056045200dc0010f4e006a015c1a905d1006e0068203001a04c4003801b005608dc3d9402b803600340038013037a0084014c7e5162a2c745528ae1151a2b3c05185e90a620b340744021800206a41a883e7032e25c200dc01300321f940068131000e0a743d94019800200e401e80688027029c006c01300aa006400d8021004600a403a802b005a008c00687a5040a) (ReplayFast.packedGroup 0 0x6000400480b28007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458864 : (runProg 6 (evenMask 217) (s2458864,get4 s2458864 0) p2458864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h54 h58 h59 h64 h122 h127 h188
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458864 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z925,Z3998,Z925,Z925⟩,Z1595,Z2361⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3563,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1110,Z4067,Z1110,Z1110⟩,Z1786,(R u57 Z2505 57)⟩,⟨⟨Z521,Z3782,Z521,Z521⟩,⟨(R Z1347 u59 59),Z4137,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1994 71),Z2690⟩,⟨⟨(R u71 Z720 71),Z3929,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,Z2230,(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3357,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z959,Z4016,Z959,Z959⟩,(R Z1636 u128 128),Z2381⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3602,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1156 71),Z4084,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1833,(R Z2616 u59 59)⟩,⟨⟨Z558,Z3840,Z558,Z558⟩,⟨Z1383,Z4156,Z1383,Z1383⟩,Z2048,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z775,Z3948,Z775,Z775⟩,Z1494,Z2252,(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3424,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,Z4033,Z1002,Z1002⟩,Z1701,(R u127 Z2418 127)⟩,⟨⟨Z427,Z3653,Z427,Z427⟩,⟨Z1212,Z4102,Z1212,Z1212⟩,(R Z1875 u5 5),Z2651⟩,⟨⟨Z599,Z3897,Z599,Z599⟩,Z1405,Z2117,Z2807⟩,⟨⟨(R u65 Z830 65),Z3964,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1529,Z2269,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3491,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1051 u69 69),Z4050,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1754,Z2468⟩,⟨⟨Z478,Z3718,Z478,Z478⟩,⟨(R Z1293 u58 58),Z4119,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1935 70),Z2674⟩,⟨⟨(R u70 Z667 70),Z3913,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R Z2194 u59 59),Z2845⟩,⟨⟨Z886,Z3982,Z886,Z886⟩,(R u127 Z1564 127),Z2330,(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3321,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z931,Z4002,Z931,Z931⟩,(R u64 Z1603 64),Z2366⟩,⟨⟨(R u71 Z308 71),Z3569,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1122 7),Z4071,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1798,(R u54 Z2548 54)⟩,⟨⟨Z527,Z3789,Z527,Z527⟩,⟨(R (R Z1371 u89 89) u123 123),Z4142,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z2002 71),Z2694⟩,⟨⟨(R u71 Z727 71),Z3933,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),Z2234,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3376,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z974,Z4020,Z974,Z974⟩,(R u1 Z1644 1),Z2387⟩,⟨⟨(R u1 Z373 1),Z3614,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1181,Z4088,Z1181,Z1181⟩,Z1842,Z2627⟩,⟨⟨Z566,Z3866,Z566,Z566⟩,⟨Z1387,Z4162,Z1387,Z1387⟩,Z2059,(R u54 Z2758 54)⟩,⟨⟨Z784,Z3952,Z784,Z784⟩,Z1509,Z2256,(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨Z163,Z3433,Z163,Z163⟩,⟨Z1013,Z4037,Z1013,Z1013⟩,Z1720,(R u127 Z2425 127)⟩,⟨⟨Z437,Z3665,Z437,Z437⟩,⟨(R u57 Z1225 57),Z4106,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1884,Z2655⟩,⟨⟨Z616,Z3901,Z616,Z616⟩,Z1409,(R Z2141 u58 58),Z2819⟩,⟨⟨Z849,Z3968,Z849,Z849⟩,Z1534,Z2276,Z3158⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3501,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4054,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1763,Z2483⟩,⟨⟨Z493,Z3733,Z493,Z493⟩,⟨(R u122 Z1314 122),Z4124,(R u122 Z1314 122),(R u122 Z1314 122)⟩,(R u70 Z1946 70),Z2678⟩,⟨⟨(R u70 Z674 70),Z3917,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1431,(R (R Z2217 u105 105) u123 123),(R u127 Z2850 127)⟩,⟨⟨Z898,Z3986,Z898,Z898⟩,(R u127 Z1569 127),Z2335,(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,Z4006,Z942,Z942⟩,Z1615,Z2371⟩,⟨⟨(R u71 Z312 71),Z3575,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1142 71),Z4075,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1821,(R Z2565 u58 58)⟩,⟨⟨Z549,Z3813,Z549,Z549⟩,⟨Z1375,Z4147,Z1375,Z1375⟩,Z2011,(R u54 Z2703 54)⟩,⟨⟨Z735,Z3939,Z735,Z735⟩,Z1482,Z2238,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z88,Z3385,Z88,Z88⟩,⟨Z982,Z4024,Z982,Z982⟩,(R u65 Z1670 65),Z2409⟩,⟨⟨Z391,Z3633,Z391,Z391⟩,⟨Z1194,Z4093,Z1194,Z1194⟩,Z1849,(R Z2643 u113 113)⟩,⟨⟨Z575,Z3887,Z575,Z575⟩,Z1391,(R u57 Z2070 57),(R u54 Z2762 54)⟩,⟨⟨Z792,Z3956,Z792,Z792⟩,Z1516,Z2260,(R u64 Z3071 64)⟩⟩,⟨⟨⟨Z189,Z3441,Z189,Z189⟩,⟨(R Z1027 u5 5),Z4041,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1733,(R u64 Z2438 64)⟩,⟨⟨Z450,Z3696,Z450,Z450⟩,⟨(R u57 Z1232 57),Z4110,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1892,Z2659⟩,⟨⟨(R Z628 u69 69),Z3905,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1413,(R u122 Z2160 122),Z2836⟩,⟨⟨Z860,Z3972,Z860,Z860⟩,Z1539,Z2301,(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3512,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4058,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1773,(R Z2487 u128 128)⟩,⟨⟨Z501,Z3749,Z501,Z501⟩,⟨Z1328,Z4128,Z1328,Z1328⟩,(R u7 Z1965 7),Z2682⟩,⟨⟨Z682,Z3921,Z682,Z682⟩,Z1445,(R (R Z2222 u105 105) u123 123),(R u54 Z2863 54)⟩,⟨⟨Z907,Z3990,Z907,Z907⟩,(R u127 Z1573 127),Z2342,(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,Z4010,Z950,Z950⟩,Z1624,Z2377⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3589,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1150 71),Z4080,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1826,Z2598⟩,⟨⟨Z553,Z3833,Z553,Z553⟩,⟨Z1379,Z4151,Z1379,Z1379⟩,Z2038,Z2742⟩,⟨⟨Z763,Z3944,Z763,Z763⟩,Z1486,Z2242,(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3412,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z4028,Z998,Z998⟩,Z1693,Z2413⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3644,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1202,Z4097,Z1202,Z1202⟩,Z1860,Z2647⟩,⟨⟨Z579,Z3891,Z579,Z579⟩,Z1395,(R u57 Z2078 57),(R u54 Z2770 54)⟩,⟨⟨(R u1 Z811 1),Z3960,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1520,Z2265,(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3470,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,Z4045,Z1041,Z1041⟩,Z1746,Z2457⟩,⟨⟨Z463,Z3712,Z463,Z463⟩,⟨Z1272,Z4115,Z1272,Z1272⟩,(R u6 Z1912 6),Z2663⟩,⟨⟨(R u6 Z650 6),Z3909,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,Z2179,(R u127 Z2840 127)⟩,⟨⟨Z875,Z3976,Z875,Z875⟩,(R Z1558 u63 63),(R (R Z2325 u105 105) u125 125),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3519,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1095 70),Z4063,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1778,(R u57 Z2497 57)⟩,⟨⟨Z507,Z3763,Z507,Z507⟩,⟨Z1339,Z4133,Z1339,Z1339⟩,(R u7 Z1978 7),Z2686⟩,⟨⟨(R u7 Z701 7),Z3925,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1453,Z2226,Z2892⟩,⟨⟨Z916,Z3994,Z916,Z916⟩,(R u127 Z1579 127),Z2357,(R u64 (R Z3286 u63 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,Z3999,Z926,Z926⟩,(R u64 Z1596 64),Z2362⟩,⟨⟨(R u71 Z301 71),Z3564,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1113 7),Z4068,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1789,(R u57 Z2506 57)⟩,⟨⟨Z522,Z3783,Z522,Z522⟩,⟨(R Z1348 u59 59),Z4138,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1997 71),Z2691⟩,⟨⟨(R u71 Z721 71),Z3930,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,Z2231,(R (R Z2909 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3372,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z967,Z4017,Z967,Z967⟩,(R Z1637 u128 128),Z2382⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3606,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1158,Z4085,Z1158,Z1158⟩,Z1835,(R Z2618 u59 59)⟩,⟨⟨Z559,Z3841,Z559,Z559⟩,⟨Z1384,Z4158,Z1384,Z1384⟩,Z2049,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z777,Z3949,Z777,Z777⟩,Z1500,Z2253,(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨Z141,Z3425,Z141,Z141⟩,⟨Z1003,Z4034,Z1003,Z1003⟩,Z1707,(R u127 Z2420 127)⟩,⟨⟨Z431,Z3656,Z431,Z431⟩,⟨Z1213,Z4103,Z1213,Z1213⟩,Z1880,Z2652⟩,⟨⟨(R Z601 u5 5),Z3898,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1406,Z2132,Z2812⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3965,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1530,Z2270,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3493,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1053 u69 69),Z4051,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1757,Z2470⟩,⟨⟨Z481,Z3721,Z481,Z481⟩,⟨(R Z1294 u58 58),Z4120,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1938 70),Z2675⟩,⟨⟨(R u70 Z668 70),Z3914,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1423,(R Z2195 u59 59),(R u127 Z2846 127)⟩,⟨⟨Z892,Z3983,Z892,Z892⟩,Z1565,Z2332,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z4003,Z933,Z933⟩,(R u64 Z1607 64),Z2367⟩,⟨⟨(R u71 Z309 71),Z3570,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1127 7),Z4072,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,(R u54 Z2553 54)⟩,⟨⟨Z533,Z3791,Z533,Z533⟩,⟨(R (R Z1372 u89 89) u123 123),Z4143,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z2003 71),Z2695⟩,⟨⟨(R u71 Z729 71),Z3934,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1479 u89 89) u125 125),Z2235,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3380,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z975,Z4021,Z975,Z975⟩,(R u1 Z1647 1),Z2389⟩,⟨⟨(R u1 Z376 1),Z3615,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1187,Z4090,Z1187,Z1187⟩,Z1846,Z2639⟩,⟨⟨Z570,Z3868,Z570,Z570⟩,⟨Z1388,Z4163,Z1388,Z1388⟩,Z2060,(R u54 Z2759 54)⟩,⟨⟨Z786,Z3953,Z786,Z786⟩,Z1510,Z2257,(R u122 Z2998 122)⟩⟩,⟨⟨⟨Z164,Z3436,Z164,Z164⟩,⟨Z1019,Z4038,Z1019,Z1019⟩,Z1721,(R u127 Z2427 127)⟩,⟨⟨Z440,Z3666,Z440,Z440⟩,⟨(R u57 Z1226 57),Z4107,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1886,Z2656⟩,⟨⟨Z622,Z3902,Z622,Z622⟩,Z1410,(R Z2142 u58 58),Z2833⟩,⟨⟨Z854,Z3969,Z854,Z854⟩,Z1535,Z2292,(R u64 (R u54 Z3160 54) 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3503,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1069 6),Z4055,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1768,(R Z2484 u128 128)⟩,⟨⟨Z495,Z3735,Z495,Z495⟩,⟨(R u122 Z1315 122),Z4125,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u70 Z1949 70),Z2679⟩,⟨⟨(R u70 Z676 70),Z3918,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1434,(R (R Z2219 u105 105) u123 123),Z2855⟩,⟨⟨Z902,Z3987,Z902,Z902⟩,(R u127 Z1570 127),Z2336,(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,Z4007,Z945,Z945⟩,Z1616,Z2372⟩,⟨⟨(R u71 Z313 71),Z3577,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1144 71),Z4077,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1823,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨Z550,Z3817,Z550,Z550⟩,⟨Z1376,Z4148,Z1376,Z1376⟩,Z2028,(R u54 Z2704 54)⟩,⟨⟨Z739,Z3941,Z739,Z739⟩,Z1483,Z2239,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3386,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,Z4025,Z986,Z986⟩,(R u65 Z1673 65),Z2410⟩,⟨⟨(R u65 Z396 65),Z3635,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1196,Z4094,Z1196,Z1196⟩,Z1850,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z576,Z3888,Z576,Z576⟩,Z1392,(R u57 Z2072 57),(R u54 Z2764 54)⟩,⟨⟨(R u1 Z798 1),Z3957,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,Z2261,(R (R (R Z3076 u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨Z190,Z3443,Z190,Z190⟩,⟨Z1032,Z4042,Z1032,Z1032⟩,Z1736,(R u64 Z2441 64)⟩,⟨⟨Z451,Z3707,Z451,Z451⟩,⟨(R u57 Z1234 57),Z4111,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1895,Z2660⟩,⟨⟨Z633,Z3906,Z633,Z633⟩,Z1414,Z2161,(R u127 Z2837 127)⟩,⟨⟨Z863,Z3973,Z863,Z863⟩,Z1540,Z2304,(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3514,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1086 70),Z4059,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1774,(R u57 Z2490 57)⟩,⟨⟨Z503,Z3756,Z503,Z503⟩,⟨Z1330,Z4129,Z1330,Z1330⟩,(R u7 Z1967 7),Z2683⟩,⟨⟨Z686,Z3922,Z686,Z686⟩,Z1448,Z2223,(R u64 Z2867 64)⟩,⟨⟨Z909,Z3991,Z909,Z909⟩,(R u127 Z1575 127),Z2348,(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3339,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z4011,Z951,Z951⟩,Z1627,Z2378⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3591,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1152 71),Z4081,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1828,Z2601⟩,⟨⟨Z554,Z3835,Z554,Z554⟩,⟨Z1380,Z4153,Z1380,Z1380⟩,Z2042,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z766,Z3945,Z766,Z766⟩,Z1487,Z2243,(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3415,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,Z4029,Z999,Z999⟩,Z1695,(R u127 Z2414 127)⟩,⟨⟨Z421,Z3645,Z421,Z421⟩,⟨Z1204,Z4098,Z1204,Z1204⟩,Z1866,Z2648⟩,⟨⟨Z580,Z3892,Z580,Z580⟩,Z1402,(R u57 Z2080 57),(R u54 Z2771 54)⟩,⟨⟨Z814,Z3961,Z814,Z814⟩,Z1522,Z2266,(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3472,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1043,Z4046,Z1043,Z1043⟩,Z1748,Z2462⟩,⟨⟨Z472,Z3713,Z472,Z472⟩,⟨Z1290,Z4116,Z1290,Z1290⟩,(R u54 (R u6 Z1915 6) 54),Z2664⟩,⟨⟨(R u6 Z651 6),Z3910,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1418,(R Z2191 u59 59),(R u127 Z2841 127)⟩,⟨⟨Z876,Z3979,Z876,Z876⟩,Z1561,(R (R Z2327 u105 105) u125 125),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3522,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1097 70),Z4064,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1780,(R u57 Z2499 57)⟩,⟨⟨Z510,Z3775,Z510,Z510⟩,⟨(R Z1344 u59 59),Z4134,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1988 71),Z2687⟩,⟨⟨(R u7 Z704 7),Z3926,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1454,Z2227,Z2895⟩,⟨⟨Z919,Z3995,Z919,Z919⟩,Z1581,Z2358,(R u64 (R Z3288 u63 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3319,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z928,Z4000,Z928,Z928⟩,(R u64 Z1597 64),Z2363⟩,⟨⟨(R u71 Z302 71),Z3566,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1116 7),Z4069,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1794,Z2541⟩,⟨⟨Z525,Z3784,Z525,Z525⟩,⟨Z1365,Z4140,Z1365,Z1365⟩,(R u71 Z1999 71),Z2692⟩,⟨⟨(R u71 Z723 71),Z3931,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1476 u89 89) u125 125),Z2232,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3373,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z972,Z4018,Z972,Z972⟩,(R Z1638 u128 128),Z2383⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3609,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1163,Z4086,Z1163,Z1163⟩,Z1837,(R Z2619 u59 59)⟩,⟨⟨Z560,Z3854,Z560,Z560⟩,⟨Z1385,Z4159,Z1385,Z1385⟩,Z2051,(R u54 Z2754 54)⟩,⟨⟨Z778,Z3950,Z778,Z778⟩,Z1505,Z2254,(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨Z161,Z3427,Z161,Z161⟩,⟨Z1004,Z4035,Z1004,Z1004⟩,Z1710,(R u127 Z2422 127)⟩,⟨⟨Z433,Z3658,Z433,Z433⟩,⟨(R u57 Z1220 57),Z4104,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1881,Z2653⟩,⟨⟨(R Z602 u5 5),Z3899,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1407,(R Z2138 u58 58),Z2813⟩,⟨⟨Z845,Z3966,Z845,Z845⟩,Z1532,Z2271,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3498,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1057,Z4052,Z1057,Z1057⟩,Z1758,Z2479⟩,⟨⟨Z484,Z3722,Z484,Z484⟩,⟨(R Z1295 u58 58),Z4121,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1940 70),Z2676⟩,⟨⟨(R u70 Z670 70),Z3915,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1424,(R Z2196 u59 59),(R u127 Z2847 127)⟩,⟨⟨Z894,Z3984,Z894,Z894⟩,Z1566,Z2333,(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z4004,Z937,Z937⟩,Z1608,Z2368⟩,⟨⟨(R u71 Z310 71),Z3572,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1129 7),Z4073,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1803,(R u54 Z2554 54)⟩,⟨⟨Z534,Z3792,Z534,Z534⟩,⟨(R Z1373 u123 123),Z4144,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z2004 71),Z2697⟩,⟨⟨(R u71 Z730 71),Z3935,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1480 u89 89) u125 125),Z2236,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3382,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z976,Z4022,Z976,Z976⟩,(R u1 Z1653 1),Z2393⟩,⟨⟨(R u1 Z379 1),Z3617,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1191,Z4091,Z1191,Z1191⟩,Z1847,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z571,Z3875,Z571,Z571⟩,⟨Z1389,Z4165,Z1389,Z1389⟩,Z2061,(R u54 Z2760 54)⟩,⟨⟨Z787,Z3954,Z787,Z787⟩,Z1511,Z2258,Z3052⟩⟩,⟨⟨⟨Z187,Z3437,Z187,Z187⟩,⟨Z1022,Z4039,Z1022,Z1022⟩,Z1730,Z2430⟩,⟨⟨Z442,Z3689,Z442,Z442⟩,⟨(R u57 Z1229 57),Z4108,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1889,Z2657⟩,⟨⟨Z625,Z3903,Z625,Z625⟩,Z1411,(R Z2143 u58 58),(R u127 Z2834 127)⟩,⟨⟨Z856,Z3970,Z856,Z856⟩,Z1536,Z2297,(R u64 (R u54 Z3172 54) 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3508,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4056,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1769,(R Z2485 u128 128)⟩,⟨⟨Z496,Z3737,Z496,Z496⟩,⟨(R Z1316 u89 89),Z4126,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R Z1952 u118 118),Z2680⟩,⟨⟨(R u70 Z677 70),Z3919,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1436,(R (R Z2220 u105 105) u123 123),Z2859⟩,⟨⟨Z903,Z3988,Z903,Z903⟩,Z1571,Z2340,(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3331,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,Z4008,Z947,Z947⟩,Z1619,Z2374⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3578,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1146 71),Z4078,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1824,Z2594⟩,⟨⟨Z551,Z3823,Z551,Z551⟩,⟨Z1377,Z4149,Z1377,Z1377⟩,Z2034,(R u54 Z2707 54)⟩,⟨⟨Z758,Z3942,Z758,Z758⟩,Z1484,Z2240,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3390,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z990,Z4026,Z990,Z990⟩,(R u65 Z1679 65),(R u127 Z2411 127)⟩,⟨⟨(R u65 Z399 65),Z3641,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1198,Z4095,Z1198,Z1198⟩,Z1851,(R Z2645 u123 123)⟩,⟨⟨Z577,Z3889,Z577,Z577⟩,Z1393,(R u57 Z2074 57),(R u54 Z2765 54)⟩,⟨⟨(R u1 Z800 1),Z3958,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1518,Z2262,(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3446,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,Z4043,Z1037,Z1037⟩,Z1741,(R u64 Z2445 64)⟩,⟨⟨Z459,Z3708,Z459,Z459⟩,⟨(R u57 Z1235 57),Z4113,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1900 u69 69),Z2661⟩,⟨⟨(R u6 Z638 6),Z3907,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1415,(R Z2165 u105 105),Z2838⟩,⟨⟨Z868,Z3974,Z868,Z868⟩,Z1545,Z2306,(R (R (R Z3208 u118 118) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3515,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1089 70),Z4060,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1775,(R u57 Z2493 57)⟩,⟨⟨Z504,Z3759,Z504,Z504⟩,⟨Z1334,Z4130,Z1334,Z1334⟩,(R u7 Z1971 7),Z2684⟩,⟨⟨(R u7 Z695 7),Z3923,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1450,Z2224,(R u64 Z2868 64)⟩,⟨⟨Z911,Z3992,Z911,Z911⟩,(R u127 Z1576 127),Z2353,(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3341,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z955,Z4012,Z955,Z955⟩,Z1634,Z2379⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3593,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1153 71),Z4082,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1830,Z2604⟩,⟨⟨Z555,Z3837,Z555,Z555⟩,⟨Z1381,Z4154,Z1381,Z1381⟩,Z2043,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z771,Z3946,Z771,Z771⟩,Z1488,Z2250,(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3417,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1000,Z4030,Z1000,Z1000⟩,Z1696,Z2415⟩,⟨⟨Z424,Z3651,Z424,Z424⟩,⟨Z1207,Z4099,Z1207,Z1207⟩,Z1869,Z2649⟩,⟨⟨Z590,Z3895,Z590,Z590⟩,Z1403,(R u57 Z2081 57),(R u54 Z2776 54)⟩,⟨⟨(R u65 Z821 65),Z3962,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1523,Z2267,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3481,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1045,Z4048,Z1045,Z1045⟩,Z1749,Z2463⟩,⟨⟨Z474,Z3715,Z474,Z474⟩,⟨(R Z1291 u58 58),Z4117,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1918 6),Z2665⟩,⟨⟨(R u70 Z661 70),Z3911,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1419,Z2192,(R u127 Z2843 127)⟩,⟨⟨Z882,Z3980,Z882,Z882⟩,Z1562,(R (R Z2328 u105 105) u125 125),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3545,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1100 70),Z4065,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1783,(R u57 Z2502 57)⟩,⟨⟨Z516,Z3776,Z516,Z516⟩,⟨(R Z1345 u59 59),Z4135,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1991 71),Z2688⟩,⟨⟨(R u71 Z714 71),Z3927,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,Z2228,(R (R Z2906 u118 118) u128 128)⟩,⟨⟨Z922,Z3996,Z922,Z922⟩,Z1587,Z2359,(R u64 (R Z3289 u63 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3320,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z929,Z4001,Z929,Z929⟩,Z1601,Z2365⟩,⟨⟨(R u71 Z303 71),Z3568,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1120 7),Z4070,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1795,(R u54 Z2547 54)⟩,⟨⟨Z526,Z3786,Z526,Z526⟩,⟨(R (R Z1370 u89 89) u123 123),Z4141,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z2000 71),Z2693⟩,⟨⟨(R u71 Z726 71),Z3932,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1477 u89 89) u125 125),Z2233,(R (R Z2911 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3375,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z973,Z4019,Z973,Z973⟩,(R Z1639 u128 128),Z2384⟩,⟨⟨(R u1 Z370 1),Z3613,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1168,Z4087,Z1168,Z1168⟩,Z1839,(R Z2620 u59 59)⟩,⟨⟨Z564,Z3861,Z564,Z564⟩,⟨Z1386,Z4160,Z1386,Z1386⟩,Z2054,(R u54 Z2755 54)⟩,⟨⟨Z781,Z3951,Z781,Z781⟩,Z1508,Z2255,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨Z162,Z3432,Z162,Z162⟩,⟨Z1005,Z4036,Z1005,Z1005⟩,Z1716,(R u127 Z2424 127)⟩,⟨⟨Z434,Z3663,Z434,Z434⟩,⟨(R u57 Z1223 57),Z4105,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1883,Z2654⟩,⟨⟨Z609,Z3900,Z609,Z609⟩,Z1408,(R Z2140 u58 58),Z2818⟩,⟨⟨Z847,Z3967,Z847,Z847⟩,Z1533,Z2273,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3500,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1063 6),Z4053,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1760,(R Z2482 u128 128)⟩,⟨⟨Z490,Z3724,Z490,Z490⟩,⟨Z1312,Z4123,Z1312,Z1312⟩,(R u70 Z1944 70),Z2677⟩,⟨⟨(R u70 Z673 70),Z3916,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,Z2214,(R u127 Z2849 127)⟩,⟨⟨Z896,Z3985,Z896,Z896⟩,(R u127 Z1567 127),Z2334,(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3324,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z939,Z4005,Z939,Z939⟩,Z1614,Z2369⟩,⟨⟨(R u71 Z311 71),Z3574,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1139 71),Z4074,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1820,Z2557⟩,⟨⟨Z537,Z3801,Z537,Z537⟩,⟨(R (R Z1374 u89 89) u123 123),Z4145,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2005,Z2700⟩,⟨⟨(R u71 Z732 71),Z3936,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,Z2237,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3384,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z977,Z4023,Z977,Z977⟩,(R u1 Z1659 1),Z2395⟩,⟨⟨(R u1 Z382 1),Z3620,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1193,Z4092,Z1193,Z1193⟩,Z1848,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z574,Z3881,Z574,Z574⟩,Z1390,(R u57 Z2067 57),(R u54 Z2761 54)⟩,⟨⟨Z789,Z3955,Z789,Z789⟩,Z1514,Z2259,(R u64 Z3070 64)⟩⟩,⟨⟨⟨Z188,Z3439,Z188,Z188⟩,⟨(R Z1025 u5 5),Z4040,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1731,Z2435⟩,⟨⟨Z443,Z3690,Z443,Z443⟩,⟨(R u57 Z1231 57),Z4109,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1890,Z2658⟩,⟨⟨(R Z627 u69 69),Z3904,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1412,(R u122 Z2155 122),Z2835⟩,⟨⟨Z858,Z3971,Z858,Z858⟩,Z1537,Z2299,(R u64 (R u54 Z3173 54) 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3509,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1074 6),Z4057,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1772,(R Z2486 u128 128)⟩,⟨⟨Z500,Z3739,Z500,Z500⟩,⟨Z1322,Z4127,Z1322,Z1322⟩,Z1958,Z2681⟩,⟨⟨(R u70 Z679 70),Z3920,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1440,(R Z2221 u123 123),(R u54 Z2862 54)⟩,⟨⟨Z905,Z3989,Z905,Z905⟩,Z1572,Z2341,(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3335,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z949,Z4009,Z949,Z949⟩,Z1621,Z2376⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3579,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1148 71),Z4079,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1825,Z2597⟩,⟨⟨Z552,Z3830,Z552,Z552⟩,⟨Z1378,Z4150,Z1378,Z1378⟩,Z2035,Z2726⟩,⟨⟨Z760,Z3943,Z760,Z760⟩,Z1485,Z2241,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3403,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z994,Z4027,Z994,Z994⟩,(R (R Z1687 u105 105) u113 113),Z2412⟩,⟨⟨(R u65 Z405 65),Z3642,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1200,Z4096,Z1200,Z1200⟩,Z1852,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z578,Z3890,Z578,Z578⟩,Z1394,(R u57 Z2076 57),(R u54 Z2766 54)⟩,⟨⟨(R u1 Z806 1),Z3959,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1519,Z2264,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3469,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1039,Z4044,Z1039,Z1039⟩,Z1744,(R u64 Z2449 64)⟩,⟨⟨Z460,Z3710,Z460,Z460⟩,⟨Z1269,Z4114,Z1269,Z1269⟩,(R Z1901 u69 69),Z2662⟩,⟨⟨(R u6 Z641 6),Z3908,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1416,Z2170,Z2839⟩,⟨⟨Z873,Z3975,Z873,Z873⟩,Z1546,(R (R Z2323 u105 105) u125 125),(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3517,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1091 70),Z4061,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1777,(R u57 Z2496 57)⟩,⟨⟨Z506,Z3760,Z506,Z506⟩,⟨Z1336,Z4132,Z1336,Z1336⟩,(R u7 Z1976 7),Z2685⟩,⟨⟨(R u7 Z697 7),Z3924,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1451,Z2225,Z2891⟩,⟨⟨Z913,Z3993,Z913,Z913⟩,(R u127 Z1578 127),Z2356,(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3353,Z35,Z35⟩,⟨Z958,Z4015,Z958,Z958⟩,(R Z1635 u128 128),Z2380⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3596,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1155 71),Z4083,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1831,(R Z2615 u59 59)⟩,⟨⟨Z557,Z3839,Z557,Z557⟩,⟨Z1382,Z4155,Z1382,Z1382⟩,Z2045,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z772,Z3947,Z772,Z772⟩,Z1493,Z2251,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3422,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1001,Z4032,Z1001,Z1001⟩,Z1698,(R u127 Z2416 127)⟩,⟨⟨Z425,Z3652,Z425,Z425⟩,⟨Z1210,Z4100,Z1210,Z1210⟩,(R Z1874 u5 5),Z2650⟩,⟨⟨Z596,Z3896,Z596,Z596⟩,Z1404,(R u57 Z2083 57),Z2806⟩,⟨⟨(R u65 Z824 65),Z3963,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,Z2268,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3486,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1048,Z4049,Z1048,Z1048⟩,Z1752,Z2465⟩,⟨⟨Z477,Z3716,Z477,Z477⟩,⟨(R Z1292 u58 58),Z4118,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u54 (R u6 Z1924 6) 54),Z2667⟩,⟨⟨(R u70 Z664 70),Z3912,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,(R Z2193 u59 59),Z2844⟩,⟨⟨Z884,Z3981,Z884,Z884⟩,Z1563,Z2329,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3551,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1105 u118 118),Z4066,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1784,(R u57 Z2503 57)⟩,⟨⟨Z519,Z3780,Z519,Z519⟩,⟨(R Z1346 u59 59),Z4136,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1993 71),Z2689⟩,⟨⟨(R u71 Z717 71),Z3928,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,Z2229,(R (R Z2907 u118 118) u128 128)⟩,⟨⟨Z924,Z3997,Z924,Z924⟩,(R u64 Z1591 64),Z2360,(R u64 Z3290 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458864 ok2458864)
