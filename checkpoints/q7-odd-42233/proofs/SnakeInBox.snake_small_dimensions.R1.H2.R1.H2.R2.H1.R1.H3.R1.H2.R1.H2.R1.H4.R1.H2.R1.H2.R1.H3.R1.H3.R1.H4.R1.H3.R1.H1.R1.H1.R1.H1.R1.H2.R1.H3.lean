import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1821655 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 4094074909) (lf 7449927727) (lf 141841429446674)) (node (lf 50031738707987) (lf 127008023109831) (lf 3244303) (lf 50031738707987)) (node (lf 100616656707747) (lf 6107586579) (lf 3359083) (lf 100616656707747)) (node (lf 3691405331) (lf 1892547) (lf 1638472) (lf 3691405331))) (node (node (lf 13691617436) (lf 34638576148527) (lf 1007735) (lf 13691617436)) (node (lf 12684861595) (lf 8560262142083443753096) (lf 3473717) (lf 12684861595)) (node (lf 8560118009301034123400) (lf 5973286937) (lf 3252619) (lf 8560118009301034123400)) (node (lf 93696104703966975552176150) (lf 13208400242012120989734) (lf 128658162139236) (lf 93696104703966975552176150))) (node (node (lf 99516071190675) (lf 4765294659) (lf 1007707) (lf 99516071190675)) (node (lf 12819095707) (lf 14027432139) (lf 3342661) (lf 12819095707)) (node (lf 4094009381) (lf 761947) (lf 1245208) (lf 4094009381)) (node (lf 3825541145) (lf 15638257865) (lf 3825541145) (lf 3825541145))) (node (node (lf 819742003801809042) (lf 125907840344261) (lf 3187075) (lf 819742003801809042)) (node (lf 55528088969251) (lf 14966972619) (lf 3318163) (lf 55528088969251)) (node (lf 16040452267) (lf 14967070879) (lf 119858847760436) (lf 16040452267)) (node (lf 94905178124557991190806554) (lf 7315742797) (lf 94905178124557991190806554) (lf 94905178124557991190806554)))) (node (node (node (lf 13020446866) (lf 103916399665325) (lf 16040911055) (lf 13020446866)) (node (lf 120407194820755) (lf 1646665) (lf 3227927) (lf 120407194820755)) (node (lf 100617059360931) (lf 103367511432038939215151174) (lf 3408241) (lf 100617059360931)) (node (lf 93091568025198314593337380) (lf 1053968771944300706) (lf 128656283091016) (lf 93091568025198314593337380))) (node (node (lf 1695919) (lf 12819325111) (lf 13651140118578578735154) (lf 1695919)) (node (lf 12684861589) (lf 58829979607107) (lf 3359035) (lf 12684861589)) (node (lf 58827831894059) (lf 14564384921) (lf 3375485) (lf 58827831894059)) (node (lf 104465954168982) (lf 1908841) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 1237015) (lf 5570617411) (lf 8255135803) (lf 1237015)) (node (lf 14966841503) (lf 14832771277) (lf 3424585) (lf 14966841503)) (node (lf 12685025453) (lf 14832730268) (lf 98967321215016) (lf 12685025453)) (node (lf 101717107875993) (lf 15638241449) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 84628054252200188107210760) (lf 56630151028807) (lf 3326211) (lf 84628054252200188107210760)) (node (lf 55528894341157) (lf 8781650092566125297862) (lf 3473761) (lf 55528894341157)) (node (lf 1450033) (lf 6376104017) (lf 102266795671606) (lf 1450033)) (node (lf 104466222637210) (lf 7315693645) (lf 104466222637210) (lf 104466222637210)))) (node (node (node (lf 110512261243017) (lf 103916332482716) (lf 7047094321) (lf 110512261243017)) (node (lf 981871590655615122) (lf 128107668906183) (lf 3522845) (lf 981871590655615122)) (node (lf 1035927981531652258) (lf 122060287959238) (lf 3506545) (lf 1035927981531652258)) (node (lf 103366442524836) (lf 13134604257418583777316) (lf 1884262) (lf 103366442524836))) (node (node (lf 3422724115) (lf 12819292319) (lf 7986798679) (lf 3422724115)) (node (lf 2214846491) (lf 129207314800843) (lf 3375425) (lf 2214846491)) (node (lf 129204361732267) (lf 52232909905995) (lf 3473789) (lf 129204361732267)) (node (lf 1515577) (lf 7047274569) (lf 1515577) (lf 1515577))) (node (node (lf 47832447049751) (lf 1630403) (lf 1711434935858593852) (lf 47832447049751)) (node (lf 270365) (lf 5436465223) (lf 3359063) (lf 270365)) (node (lf 3288719403) (lf 6376087583) (lf 119858042454056) (lf 3288719403)) (node (lf 12416622761) (lf 61030076604459) (lf 12416622761) (lf 12416622761))) (node (node (lf 6789122479188201341064) (lf 12027664488512367419458) (lf 3383707) (lf 6789122479188201341064)) (node (lf 125906229469349) (lf 5436448841) (lf 3375461) (lf 125906229469349)) (node (lf 401449) (lf 1585318752055590944) (lf 119858981978166) (lf 401449)) (node (lf 1548349) (lf 7315693645) (lf 1548349) (lf 1548349)))) (node (node (node (lf 147339658756124) (lf 4228341807) (lf 1657385142991847472) (lf 147339658756124)) (node (lf 6241624093) (lf 8560262142083443769540) (lf 3162411) (lf 6241624093)) (node (lf 6789194545579406164104) (lf 1777753) (lf 3424627) (lf 6789194545579406164104)) (node (lf 31339772796967) (lf 61029808136231) (lf 126458199326806) (lf 31339772796967))) (node (node (lf 84672462880915) (lf 1441185969646010400) (lf 1908921) (lf 84672462880915)) (node (lf 6375858207) (lf 5167996997) (lf 3506497) (lf 6375858207)) (node (lf 1053944579064422562) (lf 122060556427418) (lf 92369177608216) (lf 1053944579064422562)) (node (lf 3825655849) (lf 7047258153) (lf 3825655849) (lf 3825655849))) (node (node (lf 118209782161559) (lf 55530236715075) (lf 1958079) (lf 118209782161559)) (node (lf 11476967587) (lf 7449862223) (lf 3211609) (lf 11476967587)) (node (lf 11879702695) (lf 122610245099727) (lf 100067638165556) (lf 11879702695)) (node (lf 1531963) (lf 1071986469458493610) (lf 1531963) (lf 1531963))) (node (node (lf 7969822190145161560200) (lf 118211393167559) (lf 3293453) (lf 7969822190145161560200)) (node (lf 1368103) (lf 6107619411) (lf 3359079) (lf 1368103)) (node (lf 3959857203) (lf 1925349) (lf 1523770) (lf 3959857203)) (node (lf 4094124085) (lf 1957999) (lf 4094124085) (lf 4094124085))))) (node (node (node (node (lf 1335443) (lf 499765) (lf 16040943847) (lf 1335443)) (node (lf 10404369013426501148690) (lf 963883583378350274) (lf 3178773) (lf 10404369013426501148690)) (node (lf 100617059377319) (lf 12470404365078690807826) (lf 3391851) (lf 100617059377319)) (node (lf 3959840803) (lf 1892515) (lf 119860189937736) (lf 3959840803))) (node (node (lf 148439304618014) (lf 34638576148511) (lf 1007699) (lf 148439304618014)) (node (lf 14832345243) (lf 1663051) (lf 3522869) (lf 14832345243)) (node (lf 8560118009301034107016) (lf 1549287205854838808) (lf 3449251) (lf 8560118009301034107016)) (node (lf 93696104730989123407757334) (lf 15638257863) (lf 128658296356966) (lf 93696104730989123407757334))) (node (node (lf 99516339626131) (lf 5033730115) (lf 1007675) (lf 99516339626131)) (node (lf 14966579355) (lf 13758980293) (lf 3211591) (lf 14966579355)) (node (lf 11611234469) (lf 6241869853) (lf 119856968712216) (lf 11611234469)) (node (lf 101717107974313) (lf 15638257833) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 963857191877664914) (lf 125358017388738) (lf 3195139) (lf 963857191877664914)) (node (lf 55528894275619) (lf 16040714443) (lf 3375457) (lf 55528894275619)) (node (lf 12819226791) (lf 14967038159) (lf 125356405981236) (lf 12819226791)) (node (lf 105016045559963) (lf 7315742765) (lf 105016045559963) (lf 105016045559963)))) (node (node (node (lf 1122313) (lf 103916399665309) (lf 16040911023) (lf 1122313)) (node (lf 120409073901723) (lf 57729259986953) (lf 3408153) (lf 120409073901723)) (node (lf 127005875298467) (lf 103367511432038939215151126) (lf 3441009) (lf 127005875298467)) (node (lf 93091568025198314593337364) (lf 1876069) (lf 1753174) (lf 93091568025198314593337364))) (node (node (lf 13825851550) (lf 12819325103) (lf 958565) (lf 13825851550)) (node (lf 14832345237) (lf 12175256455500821782594) (lf 3391803) (lf 14832345237)) (node (lf 58827831861283) (lf 14564270233) (lf 3391869) (lf 58827831861283)) (node (lf 101167352037526) (lf 7047274597) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 47830836387863) (lf 13624713411) (lf 1711434936395595868) (lf 47830836387863)) (node (lf 2214846489) (lf 15906513101) (lf 3162443) (lf 2214846489)) (node (lf 12684992677) (lf 1826911) (lf 100066832859176) (lf 12684992677)) (node (lf 12416639145) (lf 15638012073) (lf 12416639145) (lf 12416639145))) (node (node (lf 84628054252200188107194376) (lf 56630687899719) (lf 3449251) (lf 84628054252200188107194376)) (node (lf 10773348923201055662114) (lf 1712209) (lf 3490145) (lf 10773348923201055662114)) (node (lf 3288719401) (lf 6376103969) (lf 109963377180726) (lf 3288719401)) (node (lf 855787295844155546) (lf 7315693613) (lf 855787295844155546) (lf 855787295844155546)))) (node (node (node (lf 11275534473) (lf 103915929829532) (lf 1657385143260479568) (lf 11275534473)) (node (lf 1946378261) (lf 119310502125705) (lf 3408159) (lf 1946378261)) (node (lf 1384489) (lf 122060287959190) (lf 3539313) (lf 1384489)) (node (lf 103366442524820) (lf 15638241445) (lf 1917034) (lf 103366442524820))) (node (node (lf 10134659219) (lf 860289795624386718) (lf 7986798647) (lf 10134659219)) (node (lf 2214846487) (lf 129207314768067) (lf 3408193) (lf 2214846487)) (node (lf 129205167055019) (lf 104576584825608357357961290) (lf 3506557) (lf 129205167055019)) (node (lf 3825655861) (lf 7047274537) (lf 3825655861) (lf 3825655861))) (node (node (lf 10256777031044749778962) (lf 1663171) (lf 14020074998952721350716) (lf 10256777031044749778962)) (node (lf 270361) (lf 5302214727) (lf 3408215) (lf 270361)) (node (lf 3288719399) (lf 6376054863) (lf 125355600674856) (lf 3288719399)) (node (lf 12416622745) (lf 13355992209000642732106) (lf 12416622745) (lf 12416622745))) (node (node (lf 7969822190145161576596) (lf 12027736546106405347394) (lf 3211529) (lf 7969822190145161576596)) (node (lf 1026915284316102818) (lf 663629) (lf 3391845) (lf 1026915284316102818)) (node (lf 11879694508) (lf 1585318751787155488) (lf 125356540198966) (lf 11879694508)) (node (lf 4094124085) (lf 130307833233612) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 1417373) (lf 4228341791) (lf 1657384043480219696) (lf 1417373)) (node (lf 85837127663781805736280084) (lf 8560226109437932765320) (lf 3195179) (lf 85837127663781805736280084)) (node (lf 8560118009301034123428) (lf 5973401673) (lf 3473779) (lf 8560118009301034123428)) (node (lf 34638307680295) (lf 13208400242012188368966) (lf 125358956118106) (lf 34638307680295))) (node (node (lf 29138736029715) (lf 1441185969645944864) (lf 1777849) (lf 29138736029715)) (node (lf 86441664369572614550798358) (lf 5436448837) (lf 3522881) (lf 86441664369572614550798358)) (node (lf 3288703019) (lf 120960977551514) (lf 98966247473176) (lf 3288703019)) (node (lf 3825655833) (lf 57731139051561) (lf 3825655833) (lf 3825655833))) (node (node (lf 100615985488019) (lf 55530505150531) (lf 1827007) (lf 100615985488019)) (node (lf 1351843) (lf 14027448523) (lf 3359067) (lf 1351843)) (node (lf 12819243183) (lf 14967070935) (lf 102266661453876) (lf 12819243183)) (node (lf 94905178124558541550665770) (lf 1941613) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 1269787) (lf 127007486189767) (lf 3326221) (lf 1269787)) (node (lf 56628540153895) (lf 5839151171) (lf 3408231) (lf 56628540153895)) (node (lf 3557187603) (lf 1876163) (lf 119859250413626) (lf 3557187603)) (node (lf 4094124077) (lf 7449960551) (lf 4094124077) (lf 4094124077))))) (node (node (node (node (lf 1597587) (lf 499757) (lf 16040943823) (lf 1597587)) (node (lf 120407060603027) (lf 1035941177416278210) (lf 3195157) (lf 120407060603027)) (node (lf 127005338443943) (lf 1761367) (lf 3457387) (lf 127005338443943)) (node (lf 3959840787) (lf 1925315) (lf 125357748158536) (lf 3959840787))) (node (node (lf 1433759) (lf 105015911309487) (lf 1007667) (lf 1433759)) (node (lf 10805813397) (lf 58829979623499) (lf 3359031) (lf 10805813397)) (node (lf 1400875) (lf 14564384969) (lf 3187075) (lf 1400875)) (node (lf 105015777091751) (lf 15503777959) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 85772108734610) (lf 5570601027) (lf 8255266907) (lf 85772108734610)) (node (lf 12819095703) (lf 14832738507) (lf 3227975) (lf 12819095703)) (node (lf 12684992683) (lf 761933) (lf 125354526933016) (lf 12684992683)) (node (lf 101717107974297) (lf 128108608430249) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 963870386419859607) (lf 1630279) (lf 3219847) (lf 963870386419859607)) (node (lf 55528357437477) (lf 14966972615) (lf 3408225) (lf 55528357437477)) (node (lf 16040452263) (lf 14967038111) (lf 126455917625396) (lf 16040452263)) (node (lf 105015911211163) (lf 7315742821) (lf 105015911211163) (lf 105015911211163)))) (node (node (node (lf 40134926082057) (lf 103916332548268) (lf 1076488969238724782) (lf 40134926082057)) (node (lf 120409073868947) (lf 99135754527527676485877768) (lf 3424537) (lf 120409073868947)) (node (lf 127005875364007) (lf 103367511405016791359471638) (lf 3457393) (lf 127005875364007)) (node (lf 103916265447573) (lf 59930162274341) (lf 1785946) (lf 103916265447573))) (node (node (lf 1543675923) (lf 12819325087) (lf 958517) (lf 1543675923)) (node (lf 14832607389) (lf 120410416455883) (lf 3522875) (lf 14832607389)) (node (lf 10994520702001000833058) (lf 119311374549144) (lf 3416479) (lf 10994520702001000833058)) (node (lf 855785096552431766) (lf 57731273498697) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 47832447000599) (lf 1614019) (lf 1711434936395595836) (lf 47832447000599)) (node (lf 2214846489) (lf 14832738501) (lf 3457357) (lf 2214846489)) (node (lf 15906218149) (lf 6376087639) (lf 109962437656616) (lf 15906218149)) (node (lf 12416639129) (lf 1049465172316979368) (lf 12416639129) (lf 12416639129))) (node (node (lf 101715094462601) (lf 56630687883331) (lf 3482023) (lf 101715094462601)) (node (lf 125906229436579) (lf 5436465225) (lf 3514795) (lf 125906229436579)) (node (lf 401455) (lf 1585318752055656528) (lf 1490998) (lf 401455)) (node (lf 103366643761306) (lf 893005) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 13423018121) (lf 1564735) (lf 1657385143260479536) (lf 13423018121)) (node (lf 6241394717) (lf 128106595147913) (lf 3309861) (lf 6241394717)) (node (lf 89464347826477860678582280) (lf 118761685827734) (lf 3359091) (lf 89464347826477860678582280)) (node (lf 101167217803412) (lf 1062977070777794724) (lf 119861129461846) (lf 101167217803412))) (node (node (lf 10403094675) (lf 4228259873) (lf 7986667575) (lf 10403094675)) (node (lf 4228128799) (lf 981897982156300482) (lf 3440961) (lf 4228128799)) (node (lf 129205167022243) (lf 104576584825608357357961242) (lf 3539325) (lf 129205167022243)) (node (lf 31339772813353) (lf 57731273269289) (lf 31339772813353) (lf 31339772813353))) (node (node (lf 10256777044239291965458) (lf 1613893) (lf 1711431637323710524) (lf 10256777044239291965458)) (node (lf 10805821596) (lf 7449731147) (lf 3424599) (lf 10805821596)) (node (lf 4228243495) (lf 6376054815) (lf 126455112319016) (lf 4228243495)) (node (lf 12416524441) (lf 13355992209000642732074) (lf 12416524441) (lf 12416524441))) (node (node (lf 7969822186296669536392) (lf 118210990497987) (lf 3178765) (lf 7969822186296669536392)) (node (lf 1026919682362613922) (lf 663625) (lf 3424613) (lf 1026919682362613922)) (node (lf 11879694504) (lf 1585317652275527712) (lf 126456051843126) (lf 11879694504)) (node (lf 499771) (lf 130307833233580) (lf 499771) (lf 499771)))) (node (node (node (lf 1679517) (lf 4228309039) (lf 974965) (lf 1679517)) (node (lf 10805813403) (lf 8560262138234951729288) (lf 3375413) (lf 10805813403)) (node (lf 8560081976655523119240) (lf 5973401625) (lf 3506547) (lf 8560081976655523119240)) (node (lf 93696104730989123407855654) (lf 13208400242012188368934) (lf 128657491050586) (lf 93696104730989123407855654))) (node (node (lf 29139004497941) (lf 1441185969377509408) (lf 15571026104) (lf 29139004497941)) (node (lf 12819112095) (lf 6241755205) (lf 3547567) (lf 12819112095)) (node (lf 3020251173) (lf 122060489179290) (lf 100065759117336) (lf 3020251173)) (node (lf 3825639465) (lf 7047028777) (lf 3825639465) (lf 3825639465))) (node (node (lf 118209782145171) (lf 55530505183301) (lf 15973728446) (lf 118209782145171)) (node (lf 1368227) (lf 14966989007) (lf 3391835) (lf 1368227)) (node (lf 11745452199) (lf 122610245099679) (lf 109963242962996) (lf 11745452199)) (node (lf 94905178124558541550665754) (lf 7315742821) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 50031738724379) (lf 127008023060679) (lf 3162383) (lf 50031738724379)) (node (lf 56628540137507) (lf 5839151123) (lf 3424615) (lf 56628540137507)) (node (lf 3959873587) (lf 1876131) (lf 125356808634426) (lf 3959873587)) (node (lf 4094124061) (lf 7449960527) (lf 4094124061) (lf 4094124061))))) (node (node (node (node (lf 1597603) (lf 4094074909) (lf 16040943791) (lf 1597603)) (node (lf 120409073885339) (lf 1035945575865442498) (lf 3211543) (lf 120409073885339)) (node (lf 127005875314855) (lf 52232641470535) (lf 3375473) (lf 127005875314855)) (node (lf 1482805) (lf 1925283) (lf 126457259802696) (lf 1482805))) (node (node (lf 1695903) (lf 105015911309471) (lf 679987) (lf 1695903)) (node (lf 12684894365) (lf 58829979639883) (lf 3424567) (lf 12684894365)) (node (lf 58827831877675) (lf 119311441666201) (lf 3219847) (lf 58827831877675)) (node (lf 104465954168998) (lf 1071984270166769830) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 98966516703378) (lf 5033746499) (lf 8255266875) (lf 98966516703378)) (node (lf 14966579351) (lf 14027432133) (lf 3342663) (lf 14966579351)) (node (lf 11879686309) (lf 761885) (lf 128653061865496) (lf 11879686309)) (node (lf 12416639157) (lf 15638241481) (lf 12416639157) (lf 12416639157))) (node (node (lf 1253401) (lf 47833655337027) (lf 3227907) (lf 1253401)) (node (lf 55528894308389) (lf 16040714439) (lf 3440993) (lf 55528894308389)) (node (lf 16040583343) (lf 1004422578034032798) (lf 128654940913716) (lf 16040583343)) (node (lf 104466222637226) (lf 893029) (lf 104466222637226) (lf 104466222637226)))) (node (node (node (lf 145140367032329) (lf 103916332548252) (lf 7449747505) (lf 145140367032329)) (node (lf 837756402579759250) (lf 99135754527527676485861384) (lf 3195163) (lf 837756402579759250)) (node (lf 1035923583082487970) (lf 122610110881991) (lf 3482023) (lf 1035923583082487970)) (node (lf 103915996881045) (lf 13134604257418583777348) (lf 1867876) (lf 103915996881045))) (node (node (lf 1812111379) (lf 12819292335) (lf 7852564533) (lf 1812111379)) (node (lf 1302559) (lf 120410416439491) (lf 3350935) (lf 1302559)) (node (lf 10994736874783114616866) (lf 1794139) (lf 3441021) (lf 10994736874783114616866)) (node (lf 104465886920854) (lf 57731273498665) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 47832446984211) (lf 13624729795) (lf 1711434936395464764) (lf 47832446984211)) (node (lf 270367) (lf 15906611405) (lf 3342675) (lf 270367)) (node (lf 8707709976289488486564) (lf 6376087631) (lf 1376296) (lf 8707709976289488486564)) (node (lf 101716973658265) (lf 1925227) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 119307280507017) (lf 56630687948871) (lf 3547567) (lf 119307280507017)) (node (lf 99517413531813) (lf 663631) (lf 3539297) (lf 99517413531813)) (node (lf 401453) (lf 1585318752055656480) (lf 117659958689846) (lf 401453)) (node (lf 104466155389082) (lf 892973) (lf 104466155389082) (lf 104466155389082)))) (node (node (node (lf 13423149193) (lf 4228341815) (lf 1657385143260282928) (lf 13423149193)) (node (lf 6241361941) (lf 119310502109321) (lf 3424553) (lf 6241361941)) (node (lf 89464347826477860678565896) (lf 122060220711062) (lf 3391859) (lf 89464347826477860678565896)) (node (lf 103366241058964) (lf 1892455) (lf 125358687682646) (lf 103366241058964))) (node (node (lf 10403111059) (lf 1441185969646010416) (lf 1908953) (lf 10403111059)) (node (lf 6375596055) (lf 1053955576194228418) (lf 3473729) (lf 6375596055)) (node (lf 1053937981860438178) (lf 122060556427466) (lf 3383707) (lf 1053937981860438178)) (node (lf 31339772813337) (lf 7047258185) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 118207768879251) (lf 42336097181763) (lf 1958111) (lf 118207768879251)) (node (lf 2885984291) (lf 6375989319) (lf 3490135) (lf 2885984291)) (node (lf 11879702699) (lf 52232909938719) (lf 128654135607336) (lf 11879702699)) (node (lf 833265998702641304) (lf 13355992207901063725098) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 7969822190145161576584) (lf 127007083520195) (lf 3195149) (lf 7969822190145161576584)) (node (lf 1026919682631049378) (lf 14027440332) (lf 3457381) (lf 1026919682631049378)) (node (lf 3691421747) (lf 1892581) (lf 128655075131446) (lf 3691421747)) (node (lf 33539064504349) (lf 130307430383788) (lf 33539064504349) (lf 33539064504349)))) (node (node (node (lf 1679533) (lf 4228309023) (lf 1007733) (lf 1679533)) (node (lf 10537361557) (lf 8560262142083443769480) (lf 3424565) (lf 10537361557)) (node (lf 8560118005452542083208) (lf 48934106505241) (lf 3539315) (lf 8560118005452542083208)) (node (lf 93696104730989123407855638) (lf 13208400238713586106406) (lf 126459138850916) (lf 93696104730989123407855638))) (node (node (lf 1243008891927830546) (lf 1441184869865881632) (lf 1007723) (lf 1243008891927830546)) (node (lf 10671579287) (lf 100344827939109294114947140) (lf 3178821) (lf 10671579287)) (node (lf 3288703013) (lf 1810525) (lf 109961363914776) (lf 3288703013)) (node (lf 3825639449) (lf 15638257893) (lf 3825639449) (lf 3825639449))) (node (node (lf 118209782210711) (lf 1459208065542299714) (lf 3162371) (lf 118209782210711)) (node (lf 1351717) (lf 13893198023) (lf 3490139) (lf 1351717)) (node (lf 12819226795) (lf 14967070927) (lf 1474612) (lf 12819226795)) (node (lf 94905178124558541550600218) (lf 893035) (lf 94905178124558541550600218) (lf 94905178124558541550600218))) (node (node (lf 50031738740763) (lf 118211393151171) (lf 3211535) (lf 50031738740763)) (node (lf 56628540203047) (lf 6107586627) (lf 3457383) (lf 56628540203047)) (node (lf 3691405347) (lf 1925351) (lf 128655343566906) (lf 3691405347)) (node (lf 4094074925) (lf 7449927759) (lf 4094074925) (lf 4094074925))))))
set_option maxRecDepth 524288 in
private def p1821655 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbec184468b86821744306836c8987130c138451586561452305c0590652182a2d6c3250b5919ae0f9866a8187030c19b468986861a221f0c1f30cc9025618d82f50bfe02541b942f185e20f84209468980fa0cd2061c0c30675042608481a68a0318141b941f782f207dc280468783ea034c11c40b981720d4c2d346858a6613ac1b7468385da0dca340c3290ce919fe27f8468864f0c9c13e83148cfb0a04015467b864a0a8233cc1f3019e08e2147c00d051d0fa61f482f3082519de18084668ceb0164189467380b206a226ec17109b919c617a85888cdf13442ff466d86361602335c171037a08da2cbc597069a166a250c1710941131e00084c085a71224240427385a609cc00084c68cd316341a6858a8a1f07cc287413182620f62172c2dd05ca0a7a333c21703ea08da302c2f305de11da2f5c443087e15fa032c0c700c9171e06983708af70b94143453786821672296c3fb07a5149e1f2838e8a4b036c0c845238a46152c0dd85388a4707040dc853c8a430f7c1f385a08a3f150c02685708a3b01740d4451b8882110c2bd451983f2110c1f385190bb2113228cc0e70b8d145e0ca8193029603ca28ac3c10879143e0bc81bd01ce0622276c217037208da26fc3c70879128621984a089bb034c0e0823e894305f410b81b901f606742528236875f0ebc25044af887e17aa00cc4af00310006257800088cf148423344898a42122224dc5270935121629384848933149424c44918a46124226dc52d0a2d135e29684dc895714b4255447b8a6e11ea25ec53709b5026e25e809a895b12f425644cf89da137a266c4ed09ad0afe28782be8853147c21444938a3a10a2248c519085111ee28a842888d3146c2144303899e0c0a15fc4cd057d02ee24980ba8137124404d401988f60062000c4690001119e2338000866310fc198446b87ce11aa250c42f09410b6621882d88b6310ac2d844e1885a1382103c42d040d0c3621a830c8bd710ac2f545d1885a17422f4c3af0c09171e21685c6884f10fc2e2413b878e180a096c13b0259068e0d1819f01f2109c2f483a68ccb034c0df82388cc702b41a48213803e084a330c5fb0a8114162878504893f148c24f45038a5a140a32fc3770b1d19761ef847d86f2164a011c47d0045081e1a38207089d138601e8207031511e600c84e108f1196e1ef844c8cb30d042c6465782d2048a286c50d0a1e13a232ac3790b1d194e1e4843c89eb148c27a839088c7118c0004651806a027c023464f888219361a0844a8c9701342a04649865610f207ec43301fa0e72323c3df0b2519161a583108c1f0d6c22e411982d203e408c44f98c1e13e2321c3cb0c0519061e5843c8c7f0be42c6463d882a11341fac52b0a110fce1f9801f07e918ee08381a689fb148c27e839c8c730ee42fc431f821606ba186c04d063e0c3231bc2f507f60ec41ef8412815306540c880a9008918d60fa857e8c6706e40be82170339145e28b84288c630d94317c363005518b6117802a8c5705e40bb85688943039c25086048c53031418b447d8a4a11f2250c4a10311189e0bb85b28c4b10fc1f2844a883705c420d462387560e3a235c42b076e112c23583908c43148c27a448d8a46123230fc1770c3606cc30f44c98a46132230fc52f094e067a25dc005006e12ea30ec619096d17fe18d85fe8c37080c216844e8c33143c286461787ba0e42240c481004513ae27684ea8c2b10fc1ef844a8b87170c1ea461381a617ec268836e8ba3110c0fc844e89c7110c2e844d189a2138a308c1510a51183e29b85068c1b14ac272460b839a01da304c3fb0735181e0bb81888c0b10bc07383908c070c9421e460181f60e722ffc2f506d9129e29184a68bfb148c27e4389800600141c445fb886a17ea08ac171022917ee026830a8bf305c420a45f7839606aa25dc2b7067911be23784ba88d711ac27a45f5838e06422f9c2f5082517c617a841a8bdf09741c745ed85f6117a2f5c3e50899118e293846288ef11dc01145e984ca0c322f3c177033d140601e818a88eb03e41ce446188ea006222fc46108bd132e1358308858712841c8424b8a4a132a107c24b0586098a106c20f00360832238c1070241114e229854d07721612229c3bd076e154a198c4530a5211c4280851507a60cc421445e5881200aa2f1c34d06dd135629184d489a314dc26844f182a213c22f0c26b0735177e0fc81dc8bbb02340f744978a46125a2edc44f0bb311ac24f45d7845207a2279c163005512c629684f2894b129429b84b08bab0f2c2e6448f8a4e123a2e9c1c7035117460fa844e893b10a424e85370a29173e1ac82b1067914ae296852a894711bc25145cd83a210f2250c46d0941172e1ad83168b930d0422744a988e212a216cc26f06120b641cd44c58a4213122e3c17903f206220a8c53709f104b60a8812c8b8b0f941e945c38a52170629b85008b5f10b42d745bf845a08ac015404f80a2013c2de44ff8a1e13fa2dec0fd01fe16a62d480008b7708b41b2845c89ef023419c446d88da13da2d9c04d033d11fe00080e90b6511de23f84658032119423b45b987f60e7222fc45f000116de1c28387001116d600085b38032117c29284748b630f9c2d7c203089916b613e83108b5710c41cd45a98046118c293847e8b4f11fc011446b88d614ba2d2c0590629) (ReplayFast.packedGroup 6 0x1b023adc1c7032a036c28b46b18a9e157c1f386b08eb316443abc4310b151d56336858a8c6703ec31942858e9a183c17382848ab707d4101855a8c6b113c22583df0c691d4e1ef84148ea300dc00441c3838606423a7c54109ba153a383c5910b161c1c2c046f1842e15b222ac455089e110c37846fb80660022315c62b0df51d361ad83108e970f7c2bb46bf87f61afa256c44303ea12b42e847378e961cdc225474b8ba21d2630a85668e8f070c0ca463787ea18da256c4ad03b51d1601c80088afb138c2be47438416065a3a0c02b05c20cea39fc65b0b251cf6216855e83bb05e40ee473b862e0c44194869a8e670c4c39983108e731b8c0d5473787be15fa39ac02904651cce02e814f84fe002207ac0f5029d1cc607d85b88e5f0d7c19b408f806a023a396c38f08da15e429886e48c2f007400f82108bbf10e4292450f8856185a047c09f011d01de0bc85de80eb143c27c8636808f01d403b80a5008d16660e881908aeb10ac2c742238b160c742a04221844210d42198598844315bc2188574819b088411185a6816f03341b780b700d1100e201845c8537015c18b420f841e0a6a335c6bd0cd51c0e086870283bb07e41dd81ad895a0772081c631020606b2395c3c50e2518be39083650c5d0276015827f01391ca6118805b035d1c4e20487128c5f18bc39047038e061a62364c2310d911c9e10182388e4b0894113802a8e47017434c472180ba0c5a38fc1710c7907860e181e08e3b043433e831680ab00b402a471b882208fa38cc1f50d0e12cc29585c88b6b048408f814702e512760e186cc803702a4022801b01e507f6086822f034d0276318831680e301c404e80d483f708a422e41e1820e06aa0efc1cd0396004a0c2c22f0e01060e0f081df030606140fe81fb0b69097e12f842f09390a9615284768e2f12bc1f285c2827f050409f4715885610b42b145c9865e146c2e4471384f60e9a388c2f9069a132a0e4c1c90ce500ee216803b03151c3e05682108e1b1af4372470b87820a6c14c832b00251c261fa84128147028c36d42ed8456079c0b0845c84d309a4176828c8e0f0c6c2654487890a121a382c0ab03251c0e02e81ae8e03102c22e46db817e1b6a37fc3df0acd0816102816f046d03160628038863f022418f80088dfb0c9412746fb8ab605f42ac46f9858a0ada37bc6a708951bd619e83370146023a379c01b06911bc61f3857c8db700dc04746d18ab214ec2ad81bb042e1a1a2b2c6d10ac919fe1d5839a85b703e40b4811a85930b0419e833701460b241a442c185b60b0417b42cd841e0cf419b80a3059a0d22304c4450cfe1822366c103034d098e14e829f058e098a0adc15b024118b6118862c82cb059401546a98cb2112a352c3e70d49189e21786a8836f06dc31346258756189234ac42f0d291aa60de86a88cef0f9c33b46cb88561b6a2f0c4310bc10546218815089eb10bc27a45278856149a313c4350c4d1ac60de86ca8d070c6c34140e5885a0392344c42b0d61189621586cc84e711243444247848e09ca1ddc443077516ae21586248a1f0ec42d5425f885e143a121c24304bd093e16f824e8d3700dc34d4063806e018a377c1cd0d1d03b600180ed01511bb621682030c0f06cc30346eb8452069a357c0a90dc6000c36046ad888607e435744ed83ea13b21ddc42d03f2113206cc0d901e50e3608081a6851f0854356836e822f0eec00681c101a605c417a837309ce13a424b84c90c32045c147838d0be11ba621583e5095e0e440f880df0321093e12782848d9f05b436746e787de05bc20a46e5888607d422646e3832a00cc05446e184a20a1236fc08d03d91b6e1f386db071d1b7635e82388677023419d46db88da0ebe298844a836b06d41d7428784a20a1a161c3bb01ce0b0c28746c183561b040d446d98322082e104820b00411b5e1e185cc82a305441cd46d5865a004c14d4677885618f22f7c2ff0ced1466215851887e310ac1f885ee8da70dec1be80088da30fec2b346cf82de11da0f5c0ad014607aa352c1b50d4905260a48172823b05a408e46cd87ce0e42072c20308a9038607280e10b69018e05f80628d9707cc0bc83ae8d93017c0d746c785f20d34185442587861092362c40506be1172361c15b02e51b060b1810e8d7f10b40b882030c791af629584b282ab05540a98236834710d425384d503451aee0b886b985ea106209fc13f046d1ade259852b0c351ad6099822b03dd014621a81770366087c028819e8d670f0c21e468386a61a0a358c3e708a91abe21685d908990b560ae813685570b5412182aa8d5b0d2c22e4679843619e22ffc34d0bfd1aae30c85f089db05c427645ab84d616aa354c0e7077205c427a84b5046d16ce21a85b28d4f11ec29444cb8862132a2d5c3fb0b5516a6074839084df09b413785a8828b07a40a281ee8d4b05dc10183ae894307d425046a38856039c27a46a18c721a7e2588508857308a40f3425f8572097a349c693071d11fe071847e8d3b071c0d3469b817e018234cc38109c30e0c0044425820e072c08f4207840e1094270412f807605ec0c540d781ae04f4097469787ce104a199c529097a0cca256c4ad0a691a561dc80e70c2d1a4e23684688d230704069823c8d1b18341ba426784ce1a3204bc0d1012e0dba347c32b09bd17662ec818a8d1b)) (q (ReplayFast.packedGroup 6 0x1d9c03a84bb0b2614bc29885330a6a0f7c1fd8621093e1414275846f0a5a170c0958129024e11fc25f824303ee188c2c785a98dde09120fbc2230a8206fc06981f70cf214021f5c3eb0b51192e22186768c93076438c41178642045a0dac003036918d611787028bdb0ecc2f6463388561cb2038c08f00e1060e2218182818b023406244ad82f212b230bc5eb0c6916ce1d585b2814f0eac053442f887e1d82161c42f0585180621986008c07007c3a045ed88661cc20bdc43f0e2d00ee0bd803a8bbf196c27b4519886618ca252c44300ed0f8618d871082ab10040aa839c87af0ffc2d342d186261bf418b40ef8b161504077856c85230ca421e41b78ada162c2af854107c212940db40a18c96162a000c0a10522000421d873480030a44000832506260c4413c837907ae1b4a084c3b107661532050c2d10522042421e8329014112ee2c986370e7d0b462bc82910002042421e83290a82164418c82d0895f162c111866088ff0bf42f642918b220a44000846186f201d2226c32b07990a4614885788607074c347429180020a4418181c70d1e0282181c2910002113426f81cd04460c0a226c00106320cac181c2d10a8105062af873d03ea164c3b381410a510b461bc855f037e034c0bc873d03ea110c2c984610ece0f7c1fd85c30252049c25984e50a621ab433c8505007a0b4430283748523091400040a98a4e1172050c0a101520ce2122c4a1025e07e60ea868e825f1bc42b685410376162c2b685410d0e1294077c17d037612ea021c58f0abe14642a740018002010c0e381d1095e1642021c58f00860004084843d06560ca418c85750b22162c03a83ab02321de2054c33d0de60b1438787050691010e00085750af216442a0844303ea0f9c226852f0a6a188423786250e9e037c09781c30e8e02a430b8043069203ba097c6f1060615b2000c0010b2202e62bc858f0abe1ac422185b10396075429a86f105221502000c1090172180c39a83290b22000421080150b1e157c358858107ce0eac2d8852f0a6213d430c80df0cae17c2000c0b9060a15d419785790b1e157c0fa844307ce0eac2d8817903f214bc2a08621093e12440df812f0c4a0e3c122800081731d642c88307021215d42bc858f0b16157c35881f5075616c40bc85b307ee14bc29985350c92188424f849109d611bc11185410c4a0bec17e81bf0cca07dc06980e901c6118c33c860501720dca0fcc1090652192439a40a1808a064c0ca8617014103be19c8045032a064c3ad80ef03f1011601a809f00890f360ea843c860706ec343429188de0f82135c46f0e9d06d602e86c0821304242c841ad8c8e0c0a084c109078e177c03a8379021100060718000821309ac08481ad0b1e0f2c1f385790abe153c0da856c835b163c084826b0e2a0ea42bc844307ce18ac2af856d0b0216c40d981ad0a5e1cb427a86ad005e024c12c825d08fd042613583cd0bbe0a44192805d00be0c4413c82750056002421c822f02110f361e687098b1e0f2c358c6b10af10f361d483cd03960fde2c787550e2a162c08cc1190af10e4e19c8337049e1cea167c2cf07ed09ae1358393079212be250857880eb164c2c080750b150e4e13583c9038e0e4a135c26b095e0f2c2efc4370e6912be1e6832505220c44051827904ea10e43848387095e177a384c6fb0a2d1b96384844a8607110c181854e84d715e42c786e507961d540e88575075209aa372c6e50a4217ac2ba83a90ef7164c2a783fb06051b961d48779079615e42c7875503a215d4135c58b023310c42c082f507ce09ac372852f0a62188426485fd0c321894146839f0be2037c00581188ef315e439b84a18a9e12842b644cd899a124a39ac73506251cde0e383870eb61b041c286fa8e6b0c4412780a3866e028c19e467783ea17e41fa84508b83170428341ad82fa110c0fa86e5042e06b22d9c16d080219da2d5c0f10e8d143e2c7850f0b21149e01387348a1f0fec2e240a18296028401044bb842e16ca257c617056d1036013802508191186281852b0bd61cdc168c33f0b22164c19b83df05a10f5e01b84bb067a0b1419c42d1854614b2155c6110739092e2be83e70895077622181dc842308b43b9800883f302841084099896214ac2818098836b05f40fc81b48283111c1684099887e16ac29384af07ca143c15e81f1013205040f38461024a092c1ea82ab07ad1dd6379820a8ebb15e42c7859307ca1b92374c44d060f110c2bc415380ae0022053c4ff0c3210041ce81530829029605280a70325057e0af81e885a305e423d40c58ee60314015414385a20e6a06cc14301b10b5e258852b0dd1092616b8307049209c2213c5030a5616ac3ba84268e3f012403446718ce2104a181c1f50e3d0006000830285230c5c148831287270dec1be83930eba065230fc43f0c3d1dde15b833a855f0abc397420b811a082c27b4775867e0a8c19b4773811a13dc0f4833d015a0b141a447718e421b4a157c2af00111dbe157802a8de7007c379420b867a0b14105876d83d207b40af81368ed700ac045833c8e870bd42c040fb8a9e03ec2b647418e86050c3a047698d4614ba3b3c5eb0e7d0d761ac835d00551d961fd85928ec7157c073854e8e83082c0f3465b86c2023435a87408b8710fc1ef85c30cb51d86101865a8ebf04d40f7475d8df6) (q (ReplayFast.packedGroup 6 0x5b42ba81cb020202e41c6818f00be00ac2908591055e1ccc19f86f3086e05cc09180df0b1e0eac1c8805108da10841d7405187560e44278805082db002c1ad800106fa082c1bc800b06b600041c986f3044e04dc369816d0cc61b7a128c35b0e9a052c189827f02a5089e1ad822b0ee61b4a105c37d06b608a43b9820a814301640e680a10ce5057e0af81ec844b094c128814e82db0df411286d2823304640e381b50d5e036c004837b0eb60364022816c829f1cec19e4101853e072c2fb831705a206a4080833d044e13cc046814e853f072c0c7835c853b1604190854082970c44189824f02950a1e14f829d058e0bda137c1d3052109b61e5826383aa0a42130c541037615b2126c3c903a207da0b4c1690abd08f60e58640821304242aa83bd0b0d089600587750725082e1bd800884130cf437c8338840f168c2b382870aad07e614e824d04c5063e11286cc82d306cc2f3414b8d360cf208cc681039a19cc1ac87248173072c1c2838700121474046805d044e173c050c4f303550266194868100b20d64370831480eb1764227400b8016162a032c0f10b31002e03a814b01720cbc290800b0b22163c2c9854f07560fec08c86390ada14241148098801f167c2a985a1076605c421f83fb0c79002e00781d1029601d405c85210b22163c2c9806508620eac1fd83cb0baa0b5c18c832b091613ec28485410b72014420a80d301f215b40b48121014206ec005418d8302119a0b6c18f03d9052e05c807504dd046e06c80f302961b7a03ac37900ea05b40c6811a82db01d4007837901e216442c9856d0cba153c1fd816c82370df41bd80b9001e1b4c08d81f903a600e400f86f3067613dc17082b683f30df41bd80b9032a064436c843d00820824196820b04c215ec1ca82cb0da9046e046859903a20824105835f06c2116c01581ef02ae057408d418d878e019203ac0b9001e0de40e382290dd6174c1bd837d0da61bec046860305aa07ba032c0750b2100e6105808d00ca1db40c6803883b30104004416d876617b427c85f8801f003c2c5415187621ae207dc145026d03ae10e816d047902be17a86cf083101460e584750dd5003e02880b90b22003c25a850b0a5e03ac05740e58eaa16043a185f10d9e033c1aa8372815f02bc2a783b30cba17e2057c55f0e7a080c2178593015e08441d8858103f2150433282150d8a0542057c65d015e150420981f90e8502be069855f037e1cf432e80e5085e1b9c393841508260d1c2c9821502da181410886c5015e00aa007c0510b22003c075c3fb08f9003e05c8051001e1642027c1f90a8100ee0f28540801f157c0ec832f0e7a1974007835306aa00ec1d983b10a9e16040fc82cf0a8206fc069804f0822020c04dc347068a1b3a041c68d01c9013e101823f096612dc295861901ca0da420b403b86aa0d4c101849f00761504041854f037a05c42fc804f0a120dac29580e4810707e4230403b81d6080c0df80d30076013c0b686cf0b4e0d1c103803d091e14d4041809a809f105430e823e801f080c00783b30762153c2c082cf03f215040df80d304da14cc29a84eb08de1c6c1b9400f8cba080c2fe84310bc21604007854f0bf2144c237839d0e9e1bbc07d400f8bfa17842c08203059e013c00780d1068e0dbc272852b04db10bc23e4151815600aa027c5fd09aa10c40b783ef0dce18f4283842302a20e7418582d904da03e4024804f0565003e101800f07da03aa167c3190446075426f40eb85e60d1420983f501c9003e0898581091a0e2c232847908e6125400780eb0ada08a437781cb0a8206a40df80d30e3d03ae2fe849f0c0e03f407542b38bee15b2143c6a10bd1002e005806880a3157c38a805084df03142df80ab005608462db808d0d6902ae045875f004a0d84055821083cb0cac1e583cc81570acc3b54051817216442c7820300a210fc2c980c5015614bc344833f0bbe16da055c0b90b22014421f859308460eac1f384d50d4602ac2a740c586be1b1415884050e5e0cf437982cf03ca0f62055c0b90b7e02ac22e8773080e00ac04583850ebe0022055c34b06c21c1c0e783cb0ada1134257405187560f9c101858b086216c42d9852f0c4217f435186250a9e038c028856d0452072c37580f9073a16e41fc859303f61b141b081ce80a317f4253817700a2124417d82fd04de119c1cd83ff0901001e012808b06720cf416286630de60d240f680ab018a0a1c15b8007026d0a1e1598135001109161e485cc83ef03c41be81118246047c0ac81108173164405c8578839f072c22d86cd00550506069868481d305f426685fa817302e4074855e82330eac31c84f90c0103a6000836106be00ac074858f06f207d42c5843100ea164c2d4824507f608bc24e869d0a9e1d3c07c83b309fa12d2074c1f500020d841af802b071610ac1f383ab0dd214bc29886210bfa186431280df01d2046411781f682330eac215858b025e12840a081cf0eaa04620fbc49d0e6d050609784a106561752074c4430b1610c403a85930ef60fec3a9839d03a20f2c16d40b98b221d5c000857906be0d2c0c3814101d20de405c858f0d620f9c1d583f70c661c24195801104aa0a1c14e40e983ea0d2c32a8443085a16c41f383ab0b6614bc299853509ea127c275846f01d207da0a0c58b030e07d4221842d0282) (ReplayFast.packedGroup 6 0xf9c27a40c388b6040a05ac74306d902ce06380ad803a0d9a054c65908a902860b582190d21023e10181710d6e08da044c56907761562042c0b50166067a03ac407015901c630c82eb08350076000837f0039010e0218578803b00041bb801c804315e42b6854f03ea13b435e8450803b000403a8021003a01c429083f90b5a00e4054800100ea008400e80710a4216b4042401d814211640108039000201d404480270702007418f8208811301d416482cd011e008401380390002030c104808909c1030e1e0827705320cac097408f81420fe429080210072023c054c33f01860a8c062408587f200e42f585750b1e1d0c04285808143008403a8071804e045c0004021807200040388021015200aa010c157007200040388075046600841e0802b02720b3416480a0804300e403881570466116400080750702023c19f83830041023e2908575007217ac2c787430b020394042c3b70dc900861f9803906720cdc047802b00120ab40428021020a1d6c10680f4820b00e400083c3020903d60ba80f481cb1d5429085750bd6162c2c9858f0b02185c1fe83b70a6214cc29586cb0c3213ac046825d01a203920abc00100e201d42f2845c818b164c2bc858f0e86160422383b7018a171203bc4ab00ed021e04386008153009c054414f82d215b2090c4010241041622e823101f60414397414b808206520a2c16f07c61052090c0ff073903ee083872a811715fc10b857680e300041bf807500e200042d6802500721c041c0822f042a00a400e8209062601ec0478437065210ec00a83770706022c28b85750eba14a429a84a908de15e425286d080e300041bf8029000201d4380803907020ddc290822f003a08240388579025e163c080814a80e30094014840b0e0208bc07d8121002e10e4038812e815f0bc405740958582083a03ac35f06c200ac03a837f000101d61ad835f000201d404a814f00720d840a280e1020204be0978578828b164c0a28578829f03ec22941378d3e17c204ac03900020d841af835b0696162c2c98579028a01d404a866d0202088a04ac0e1088e163c1ee809481c3071c0fe40958ada02542c08101025d02560be858b086a163c14482f501f6153c20d850b0a2213542758267012a15d4310849107220e3c17e813701c105161bb855f0b1e0f740a285810296073c0fe81b10085052e2af81f30de2189c0db81e50a9d051614482c30a9e03ee1e180fa82370f1408d4139820e1c4a041c0d3010504de15e82bb06d9049606786ce818b170420940a986b600a414080a90e420312090c38108ba08cc054816305060e9a082c45d020a08bc083802b05be0e9a082c233015203ee205810501f60e9a051c5f10ab9007605182b70412007436d411b820a0e9a08cc0d10471045e22e80c107020822054c409015103ee1c0828281eb04e407a40c5818a1bd206ac1070b6903163b784e0815b08bc22e40ab837a14e2005c2030015027621f86be81371884312408d85ea1394284868306e60dd42f883550135022e293823309e6056a043c4f90d75006e00d85168073000401c8361045a100c1c1808b045a031201cc001007208a404e8005011a02ac0f4835f005607f410881c7015900e600080fb06960d7c01c83c3077e0f041c180d5000a0234015811b02be084421c80ad032a01042a785810b1e045c2a0403981f60d7c1ad800107060354002808d0056057c205822b042207c42ee814502ae057405683a706ee0a0c04381010072164c2a7858f0e9e0ee416b84b28203074c28a408783a2021a06ac00107020022052c0a501a903ee00086990157000406d8003011a13dc015833d05620ab405540db84561c02056c0ad0cc61dda036c37704fa0c940fc8315087a01b400940c5804a02e607d81ee815b007410940ab8de60d2409b80ad0dbd028613d870a813b1a6400040998ac605dc2b94087887a0a4c0904079839618ea03ac377000101860e5818e80bf01140f64051876617e2007c1490245002e0bb81b300e9001e0ea86528003002c1ad8001000e0c943a6831304ca09e413a82c900a200ac11582110c1e1dcc1fc816502c200241be82ed03de15d4166852103e2021c06a805f00c209b404c83a9052a10e403c8651001e02742aa85a30c72109c284409d8ada10cc33f84fb05ae164a007c521001d026621e806d0541017e19280a1047a1bac00984390cf5001e005835b000205b4003805100be03141c4809d013209bc03082250b960b4400482e7067a036c30781e3008a065a04cc00b06b60004003805100be0e4c379802902e605b40628389013a02642b6858f0abe1644352854e813b05b4005835b0002017c06280070ada0e4c19f84370e9a052c128809d049e09fc0e98525067a078c142409d81560d6c3a6831304fe01241428215013902ae2198590813b164c30f855e813300a41ad826302960054030809d001210ec06e812080bf002c1ad800100a2001c1c9816d005608ac108860f0a4215b42c783f902c216440f5843307560d24162814f04ca0e6c27d85fd0a16109c3384051804e16ec11680ab0819001e005835b000205b40fd83f900a20464003805f018a0b8c290858f0abe0cdc331820704060ae4092817a80bf0d6c0fd81650dc21bac21d874c800f009c003405180160d6c0008099002a07ec1fc82290ee6)))) (q (q (ReplayFast.packedGroup 6 0x1674081812d03aa074c2ab85670a6e019c045808e820703a40818547003a14dc0d641038a8e00740ca837702c205cc2c440b58c36024429b406781d2040c1a0861b00ce0fe40c78381023a0e9c06e80b50c62042c2a040b58a6613ac06d822b02ba0d2c0f78751062a0c6419280b4823b0fe40c785bb01d2040c1a0861b0a621864033801d050209f401580db0c6a0c3c1bb83a5087a148408e805d08a603cc2c9411d8a8a14fc00a81d708d60edc2f880df0239040e033801d01d2159429d86ff00ba015c2a4805b02c61422033c341003a03a403381ab035a0f7c0d2856501a6040c0dac4e502c714ac0b1410382060dbc192827d0c8906960748341035a10b40d28614835b159c30d81a5837e06920d5c319064206aa0d2c5330a6a13ac23781a48357063c1fc8581032a09f4036811b062106961fc820301a61c9c11f8215081e11741a58370831f00740c740f38a9e02fe0d280bf0682166c0798560834b1c540b880bf0297052c30a418f832a0efc0c783c30752065e2a7852101d2058c29886190e86106a0cac7650b2105ce2d0853702e616720c7c59307820fec2c8409f89ca02d2001c09f000502761ef809c831310041eb417d8cd60242084c109004d05b61a082f90ded02fe2c2854d02da1572002c6dd089d000e00280bf000500163a880bf000905d60e6851480670be401940478652011a0b9c07f0c1a03ea0b6c7690b5d058619285d500260f040b0410587020e0c37d40cd82fa119c2318481019a0412046c31b0119028e11080a2808f04b402340a9802202a2099c42d0265059e008873e811f06f4047400b885a002a04ec3b30139058e00886a882b70eac1f5412187560482048c42d085d001600280908007000c04840f7825a056c1bb80f6804f00442c885790eca06b2007c00f06ca0d8c2798114801f003c01381158a3a1b4a076c1c10229009e11884f2801f003c13c8770801f00a40b180ed001e1b8c0788377021d003e0b180150052009c07683130e3a1b040788191086e003a0b1c13900b208bc3188329062501d60148025015a01d20afc3410bfd052e1fa85f08287160c29f856b068200ce18e80328043146c0104137869a163209ac0110b1a15e43248540808f01640e68017036a02f40234057864e015c34c41338bb60622096c1cd0265006625f84c10932008c22f8019025a0d441808272822f045c2b740f78786072c3218383002a1094238814701ed04ce19485a507460a42098c1cb0d6503a600e80e881e70ef40b883dd026e1a52074c0f301d21672079c4450b2503a6222858c818b16c4062852e815703a4055853a81d306fc0e0854881b311040b940c98792098c12681d102e9031e15382a48183163c2bc854f02c6157a051c0110af2162c074856c80b705c42ae83bd014500ce1a68612802300cc0084041877a1aea019c3770ae90046008854f0b22016c2c980330ada17b42fe850b02e216441d987650ea6164a019c0110a9e05c42c883b300b61d940008593083a1cf432c81c707be1d4c325850b0af217f437580f90b7100462ba8011025e0c640e585910002016c2c9841d083e1cf432c80f10b560f7c0e186d303e2010401984510a821ce42e9852f0a6614d406980f9042a17f4275846f0b720dd4208823a80231cf41e481d103ee03040e883c903ee15b4000841f0c86162c03281f10022150407881d10792163432982970cb20e5406383db09a614ac22840c181e2074400a814b0da5017e2a080d30e9e12e400e84eb0b1a19642f1405d8786098a02dc3790ae901161d583ff0286104a01ac46304b6119200fc3190531002600f837f0011007e014813303ce059c01a8197070e03cc02e8385003e04c401c82b4806b01140af40098012017c0c84009838e030406c8135032e0e1400486fb006a07a40c7802b019205b402d40c183ce07b4060869b0056063e1b1843b0625061633783e0824310cc09041758c8600520a6c5810b1a162c07387550bfe134426541038a76157407dc2f500ed03561a083330c9d01760a680f280b70324314403782ea0ea402d8037020e03ec0e586b301aa06ac0378014806f016c0ba83a9070213841bb805d07060dfc00e84530e2600dc11481a50a2a10f418c86590aea040c1dc854e8207165c0814037803a0ea422e834b02f60c64195843b035215d432c80370172153c1dc810282f710f40ef82e480b705d41d4838109c20ddc01587290462016c08383a50352114c21d81df050d05d60148025030a18d4056411b86c60d9413e811b005504e60e28672821b08bc11881390055017602e810d0d9206bc117867d0c5d04361d2810d0c5d05ce17a83410dc905be0c3871503e606243b1858e82db0c4c19286e082d70dfc2c84169838e064a0b2c31d0c25032e2a3859d0aee0c7417c861280bf064c06c805e81770b94143407f88560f9c327407781a60c841ba405187f60142025c44900fe032c10d8357009601dc05d416382f2097a0b0c27d03f1042e14d86988037042c00d40bd83a6182c33980bd0149056e39181e082af1c34333412f8396194a08bc34d003a15c208ac17107620bd400680d306ea139c27484970992186408a828d07320542082c12903b5040e2a281410af9006e28b8033003503d600e80e78c7e162a072c51f0b29031e0268435063a1b1a062c0e70772) (ReplayFast.packedGroup 6 0xec4124402f886605dc22083010921008e0118301005d008e0d9804d0046171c06982f305de00c2011c023007d013621980d101260dc411f833505de103c20882ff0b7a0e72011c483090a008c26c8189009a0bbc1918371046a0542016c55f0366053c037802d0cca00fc24380528083021410f8004804b00e42c684410cb20044001856d01ce162c21a80250abe05dc353861a804b00e40738659012a000c2b6858b02ca15042c6844100220e1c0e9802503e2113c29784d5070a0764028851703ca0102028c68f00830dfc38340258072039c32c8095000615b42c581650a82074c1c38193070a076200fc52b00e5000e01c858d0882007c114865900a214d42378025060a01042af80ad00061d3a020c54f018a080c2c7806b0e9d009601c865900a20094114801f0a9e1634220838700ea0104087869d06f2157c062858e80a3163422080110c36113c001855e808302542c5803901ce19642c68441003e14a42998535097a13ac23783350bfe01ec2c085d702ea0182012c01f0a9e00e411486590082025401c80e70b261634220801107be019c29885290c3212f402883350b2201ec0128383017101062c9801f0a9e00e42c684410022004c1ef80670a62186402080510b0201b42c8406183e21d3a024c54f0b0203b42a0401f80ca163c1f380390b1a11040088659089614bc299862109aa17f427580390cb201942c783e70396004411480790b220eac3118255003e10c42c586430392160407d8540803f072c11481a9009201e42c886eb01f2018401c858d073a0e7c1fc826503f60d2c31880b3029a162c16e83cb003e1b1a032c0390b1a11040e58011025e019418c8659089e14bc26a8229014e01e40d4858b0b22012421886c680cb07c410180650abd01b61e080f700d900c636781b3047e03ac0ff8476805b00c40164097812e1402058c0ff043a0672056c55f0272162a016c02d033d01a600982ab00d1006e192827d0622115c08d400f81c218c405681c701ee174c34e800f003502b631682810e460c5a053c22903960452017c02f0669028621983ab09f614241cd80fd008a118c261409b88660eac26d84690c12124c34984fb0a1214140538241099e03f40228145003102661bb816080c70e14031400383e207d40b485790452175c00185d280b70f0c01b805a812b162c046c34d011700742c64029801a028416980288113038c2638242803311141fd852d07aa0fa420a8019048501ae3778329025e011a02ac0f10792074408f812302b20ddc0a485f5022100a606981c10052015403540838252049c06340818026021a03fc50d0be501ce008864e80e30044248406f84020462034c5210895018e0ec815300e5017e0bf818c80af007432c852b0ba10136177834f06d900ae03f809b0a5d00a606981c100d1004e02b858b031e06540378013006e00741448057072e0fe4074801101ea19640f28223005600a41a685430376013201bc10d00f1004e037819501d2004c2ab83df003a15441a68341006e152c0ba8539063a034c0da836e806f0d041ef8435006614e40808549085a05dc0b640138c8e004c01b819500de040403180e9003a06541bb805e80c703a406281010abd017e38a859b013215cc21a816c809b007418e804d01a600cc2ce86150a5e14cc0d184eb051d00de009806f0512015c0ca80e9003a196411180f500220e5c01581370053032c0b283df0112150a012c029004a02b406d402b8aee045c29e81410c29004e0378195031e0fe40ba801300be08a4117823100560ddc13d80370a4200443ae809508b614c403882e880bf065403783f9031e05d4009805708ba0ddc1c18081020a02cc3ad817b063200a402b80630172156c02f4081835e06a41d2843b017501be02b858b0106065402b806f003a0e5c07480810b1215ac2c183df00221d54044c34d086a193c0b680d50a5e06040bf84d5048e0c22040c3f9032a0074037818f010602042c683410bfe0224272841d086a14ac3a5864e81130c6c00e80e9069a0d042ff84e709ca135429584d706160c2405a807f066a0124132807b074e0ddc1c080dd0ac607643a24081810600740378057031e050c074808900220cb432c80b5087a1d240e880808113007429984eb02be14bc26a848d0a5616742b8854301ca0c6c1ef830d0376034c034828b0119020e02b80f480df063c0ca805700b60074040405b8262041c02d832d00de17da040c5810b261964008854f02e20ef41ef814a80cf0f7c326405b884a041c0e58471034e051c3614057832a0ddc0c78057052210f4192801d00b6157c2c986590a82163c2c083b705ae139407d405b8cb214840414057832a0ddc02d801d0cb2015c0ca83f90a42019c040855f01070a742a087430105020608d85ac80cf03a402b801d00b614840458195031e0fe400981d7006e03cc13e8325017616b202dc19506ee074400e8057032a0584229819680af022c1ef801d03a607540ca8057025a0ff40d880e900ce15e42ad808900b615442a6854b0a920d0417a842d012212b40ee800502ae14c429483d1025602c4040807d0d9e12a40668257057d016e1ef817102fa08dc30e805a80cf022c1ef801d03a607540ca805701d2019c2c1855106ee0ef405f40898af2085c2a580890ad605c429883bd0d55022e0ca80e9003a)) (q (ReplayFast.packedGroup 6 0x9c1bc8042801b00240018579001e00042c680e7089200342c585910cd210c400a85810dde079406040158b2200042c68659030900360078001002600340e58015025e008419640158b16000c2bc801303e6088c00780010b1a11240738179002202342c885410b1e10c406981bf009610a423484910756128c237846d09fe139c0c5815502b6025a006c541001a153a007c58b011a00543a18755001e004a00ac08b065e19640ba8223065e0f0400980030af219a42a081f301a60dbc277803704d5004e004855e801f000c2bc801d0d161632006c0030af207cc26e805709650026004800d03a6004c195843d075207940078003004d004e00480010cb20024000800d002609bc00b4013801200541d4800f0026003400c8047005e15b200cc0090002005a00ac3a90792003c00480010b1a0044009852101b21602006c00f002a00742c680090026006407480030af2007c1a783510046163c1a185910b02164c1d683dd015e170400640238012003c00c8015002616442c087430b2615042c78077075a0f7403f401f80320054007801d053a16342908659003e027a00ac023003200541be80548047006400780090006042200cc02300321632011c0090001006600c81c7065e008200cc32f001e03a40048003003207442ea86430a820c64073866901450066291832f0031003e004800f0002008c012c2610031008e01180030af20024000858d0892004400783790cb2092c2a085810e8614cc27580768047071c0048001001e008600880030af219640fa84e30a6a11bc01086430e9d008600880030af2138c29984eb0a82034c111809506dd003e00e81d30012000c007868f03ca19642c783e70e6e0082007c3cf001d005e2c886690299003e00880030af200742c68449001219642c8858103ea138c29785310a5214cc31084d50c3212a427583e10b1609bc1948005075209143a1858f0c4a16cc34b83e70d960fc41fc83ff0be20964007837106960d4422e85a70d9e085424d807d01ae060a007c0d1024900361ea808307a50026004858b001a008c1e18017004a02f4007402580460f0c1df8003003a16341a0858f07ce0082011c0030af209bc01180110a821bc4130801d0c921632011c26f001d006600185790de204d2006c1010132162c004c0030af20c14008801d0b1a19640fa84e30a5e14cc29a84a709d611bc2ff858102021d3c02d80ee800f00740238032800b0c1400185790022153c00085810cb20ed4271852f0a6614d424684a7099213ac23785190ada011c2a0829d0382003413480b70051000e00280230b2200242c980390b1a039c008802b0716000c11080e90ada148400983ab0cd219640038025003e035404d86cb00d214c429484b30a120a9c154817f0336066407f8505097a081400c4025851200ac1c580248057008c2c8858f000a0074334858b0012164c07380110b1a03a4001856d0cb200ac0a68165009e153a002c0390b1a004401880050b1e008c2c880090b2600e42c68011060a03a4001856d0026148401283ab05120c942ea855f02ee026c17f8301014212c4281862307220224287402580121484009858f0046164401c858d002216041d680d8800f00440334005800e00140124033853a19640248590800f001401c80110046002407480030192164c2c8855f0b02080c32c8637089d001600380390b1a0044011800901d2000c2b6813b036200cc06485930b22157c2a0843302ee080c32c81670266002c06980130a6600f400285c307be13ac10f821d027a0cc430285c6806700e42c680110063008c00480e9000615b42c985910a9e00ae03386110bd9001e0158329000e008c00483030b2616442a7809d0abd00be2c8854f010e1602015c329000e00962a78581004616441da8009000602042b640238012164c01c858d002203a4001856d0046196400983df00ce036429885810c3217e42a7801b01ce162c04a81650075008e001856d004a157c0bb80230a9e00242c980910a52197c0048039002203a4001856d076e160400d80e70b1610d423d40258046153c00485930072163400880e9000615b436b83770632163c1db80670b0214bc00d810109aa039c2c580950cc1008e01c858d000615b4011855f077a0ee42c0858f0606150404c86590066162a011c1130012164c07480030ada061c32f83e50ec61bb424f852f0b5d00260b5802f03e2008c01280390b1a0de42c7802b01be06442cc81d3001100be01180250072163422086590022000c2b6844f0a6218641bf83790b22163c1f383ab005e06c40dc82610a9e0ca413685810be60fe42dd8387014a018a017c00306fe0de42c785910ada10cc01c858d08821964008844f0a62186429785fd07ce0114310862300560eac090802f02fe0604018821f033612041cf824100bd00c6227853508de001409f80cf01a200d42d3402f8072163422086590022113c29984eb0a62186429785fd094e009418280030ada10cc05883790082163c1f383ab0922011417f8301090216f424484c5073e068413880fb00a5008e01283050072163422086590022000c2b6855f02ee186c10181b3001614bc29885290a6614d425385fd0c3212f4275846f06fe164421980b1008200b410a802306960d3c22e848107f21314017849105fe17bc2de80fd0742) (q (ReplayFast.packedGroup 3 0x15b42198305001219642ad80a90de2157c29785350366002c253846f0cf200b2007c591001e001c00e805d00490036006800f803a1634003856d000615e410b844900120d042af808f0a9d003600880030af200742c68449060a0024003862b0ada006c2ad83410b9214bc29a849f094e11bc37885910abe10cc0d9818b008200b2003c00d0012000c2bc80070abe16440bc81f3025a03dc055874f096a127c1bb816e800f00242af800f05ea00340038015003a000c2bc85410cb2015c2728076802b072c02c8329018619d2003c00f05120e5c003800c801f0e5c0068581064a08f42a783b30012157c2a781bd0006) (ReplayFast.packedGroup 2 0x2000c003856d001610d400e858d05f20024315800500e1002e0018579003a163400981f30a5e10b42e440018002162a002c003060d0006002800b001e0e5c00080070792098c0124005801e0e5c00680048017000c2bc800f072e00042c68449000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1821655 : (runProg 5 (evenMask 217) (s1821655,get4 s1821655 0) p1821655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h42 h60 h63 h106 h113 h122 h123 h125 h128
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have u127 := (R (R (R Z4122 u42 42) u63 63) u106 106)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u32 := (R (R (R Z4091 u42 42) u96 96) u106 106)
  have u48 := (R (R (R Z4115 u42 42) u106 106) u112 112)
  have u56 := (R (R (R Z4119 u42 42) u106 106) u120 120)
  have u62 := (R (R (R Z4121 u42 42) u106 106) u126 126)
  have good : Claims4 f s1821655 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u32 Z1493 32),(R u56 Z2813 56),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z599,Z1789,Z3385,Z599⟩,⟨Z926,(R u57 Z2083 57),Z3801,Z926⟩,⟨(R u57 Z1232 57),(R u121 (R u113 Z2528 113) 121),(R (R Z4102 u42 42) u106 106),(R u57 Z1232 57)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1545,(R u57 Z2919 57),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z667 70),Z1851,Z3568,(R u70 Z667 70)⟩,⟨Z1002,(R u48 Z2241 48),Z3854,Z1002⟩,⟨Z1346,(R Z2620 u49 49),Z4148,Z1346⟩⟩,⟨⟨Z450,(R u1 Z1644 1),(R u62 (R u57 Z3111 57) 62),Z450⟩,⟨(R u71 Z726 71),(R u70 Z1935 70),Z3641,(R u71 Z726 71)⟩,⟨(R u6 Z1074 6),(R u62 (R u48 Z2332 48) 62),(R (R Z4021 u42 42) u106 106),(R u6 Z1074 6)⟩,⟨(R u32 Z1392 32),(R u124 Z2681 124),(R u32 Z1392 32),(R u32 Z1392 32)⟩⟩,⟨⟨(R Z521 u67 67),Z1731,Z3318,(R Z521 u67 67)⟩,⟨Z849,(R u71 Z1999 71),Z3756,Z849⟩,⟨(R u71 Z1152 71),(R u127 Z2424 127),Z4054,(R u71 Z1152 71)⟩,⟨Z1454,(R u56 Z2756 56),Z1454,Z1454⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1512,(R u127 Z2849 127),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z619,Z1799,Z3425,Z619⟩,⟨Z935,Z2191,Z3827,Z935⟩,⟨Z1291,(R u113 Z2537 113),Z4108,Z1291⟩⟩,⟨⟨(R u71 Z313 71),(R u127 Z1573 127),(R u57 (R Z2929 u49 49) 57),(R u71 Z313 71)⟩,⟨(R u70 Z676 70),Z1869,Z3589,(R u70 Z676 70)⟩,⟨Z1019,(R u124 Z2259 124),Z3873,Z1019⟩,⟨(R (R Z1371 u89 89) u123 123),Z2647,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z474,(R u1 Z1655 1),(R u57 Z3124 57),Z474⟩,⟨(R u71 Z732 71),(R u70 Z1946 70),Z3654,(R u71 Z732 71)⟩,⟨(R u70 Z1097 70),(R (R (R Z2381 u106 106) u112 112) u126 126),Z4032,(R u70 Z1097 70)⟩,⟨Z1409,(R u124 Z2688 124),Z1409,Z1409⟩⟩,⟨⟨Z552,Z1752,Z3327,Z552⟩,⟨Z863,Z2005,Z3761,Z863⟩,⟨Z1163,(R u48 Z2437 48),Z4063,Z1163⟩,⟨(R (R Z1477 u89 89) u125 125),(R u56 Z2765 56),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1531 u96 96) u126 126),(R u56 Z2878 56),Z187⟩,⟨(R Z628 u69 69),Z1833,Z3458,(R Z628 u69 69)⟩,⟨(R Z950 u67 67),(R (R Z2217 u105 105) u123 123),Z3831,(R Z950 u67 67)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z2563 u49 49),(R (R Z4117 u42 42) u106 106),(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z376 1),(R u127 Z1579 127),(R u57 Z3013 57),(R u1 Z376 1)⟩,⟨(R u7 Z688 7),Z1892,Z3614,(R u7 Z688 7)⟩,⟨Z1034,Z2287,Z3877,Z1034⟩,⟨Z1375,(R u56 Z2653 56),Z1375,Z1375⟩⟩,⟨⟨Z493,(R u113 (R u65 Z1682 65) 113),(R (R u62 Z3182 62) u64 64),Z493⟩,⟨(R u48 (R u32 Z755 32) 48),(R u7 Z1965 7),Z3716,(R u48 (R u32 Z755 32) 48)⟩,⟨(R u7 Z1113 7),(R u48 Z2386 48),Z4039,(R u7 Z1113 7)⟩,⟨(R u124 Z1416 124),Z2716,(R u124 Z1416 124),(R u124 Z1416 124)⟩⟩,⟨⟨Z574,(R Z1768 u3 3),Z3341,Z574⟩,⟨Z886,(R u56 Z2023 56),Z3775,Z886⟩,⟨(R u56 (R u32 Z1181 32) 56),(R (R u48 Z2459 48) u64 64),Z4068,(R u56 (R u32 Z1181 32) 56)⟩,⟨Z1481,(R u62 Z2770 62),Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u32 Z1536 32),(R (R u56 Z2884 56) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z653 6),Z1846,Z3517,(R u6 Z653 6)⟩,⟨Z998,Z2223,Z3837,Z998⟩,⟨Z1324,Z2613,Z4126,Z1324⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R u32 Z1610 32) u64 64),(R u128 (R u124 Z3096 124) 128),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z706 7),(R u6 Z1912 6),Z3618,(R u7 Z706 7)⟩,⟨(R Z1056 u69 69),(R (R Z2325 u105 105) u125 125),Z4015,(R Z1056 u69 69)⟩,⟨(R u32 Z1380 32),(R u56 Z2660 56),(R u32 Z1380 32),(R u32 Z1380 32)⟩⟩,⟨⟨Z510,Z1696,(R u128 (R u127 Z3246 127) 128),Z510⟩,⟨(R u65 Z824 65),(R u7 Z1978 7),Z3726,(R u65 Z824 65)⟩,⟨(R u71 Z1142 71),Z2419,Z4048,(R u71 Z1142 71)⟩,⟨Z1428,(R Z2750 u125 125),Z1428,Z1428⟩⟩,⟨⟨Z579,Z1777,Z3378,Z579⟩,⟨Z898,(R u57 Z2076 57),Z3784,Z898⟩,⟨(R u57 Z1223 57),(R u121 (R u113 Z2519 113) 121),(R (R Z4079 u42 42) u106 106),(R u57 Z1223 57)⟩,⟨(R u62 Z1488 62),Z2806,(R u62 Z1488 62),(R u62 Z1488 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u62 (R u32 Z1494 32) 62),(R u127 Z2843 127),(R u65 Z31 65)⟩,⟨(R Z606 u5 5),(R Z1794 u67 67),Z3412,(R Z606 u5 5)⟩,⟨Z929,(R Z2086 u42 42),Z3803,Z929⟩,⟨(R u57 Z1234 57),(R u121 (R u113 Z2529 113) 121),Z4104,(R u57 Z1234 57)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1546,(R u57 Z2924 57),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z668 70),Z1852,Z3570,(R u70 Z668 70)⟩,⟨Z1003,(R (R Z2247 u42 42) u60 60),Z3861,Z1003⟩,⟨Z1347,(R u113 Z2623 113),Z4153,Z1347⟩⟩,⟨⟨Z453,(R u1 Z1647 1),(R u62 (R u57 Z3112 57) 62),Z453⟩,⟨(R u71 Z727 71),(R u70 Z1938 70),Z3644,(R u71 Z727 71)⟩,⟨(R u70 Z1089 70),(R u48 Z2333 48),Z4023,(R u70 Z1089 70)⟩,⟨Z1403,(R u124 Z2682 124),Z1403,Z1403⟩⟩,⟨⟨(R Z522 u67 67),(R (R Z1744 u66 66) u106 106),Z3319,(R Z522 u67 67)⟩,⟨Z854,(R u71 Z2000 71),Z3758,Z854⟩,⟨(R u71 Z1153 71),(R u127 Z2425 127),Z4056,(R u71 Z1153 71)⟩,⟨Z1457,(R u56 Z2757 56),Z1457,Z1457⟩⟩⟩,⟨⟨⟨Z141,Z1513,(R u127 Z2850 127),Z141⟩,⟨Z622,Z1809,Z3433,Z622⟩,⟨Z939,Z2193,Z3828,Z939⟩,⟨Z1292,Z2541,(R (R Z4113 u42 42) u106 106),Z1292⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u127 Z1575 127),(R u62 (R u57 Z2951 57) 62),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z677 70),(R Z1874 u5 5),Z3591,(R u70 Z677 70)⟩,⟨Z1022,(R u124 Z2269 124),Z3874,Z1022⟩,⟨(R (R Z1372 u89 89) u123 123),(R u56 Z2648 56),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z481,(R u65 Z1673 65),(R (R u62 Z3179 62) u64 64),Z481⟩,⟨(R u32 Z745 32),(R u70 Z1947 70),Z3661,(R u32 Z745 32)⟩,⟨(R u70 Z1100 70),Z2382,Z4033,(R u70 Z1100 70)⟩,⟨(R u124 Z1410 124),(R u124 Z2693 124),(R u124 Z1410 124),(R u124 Z1410 124)⟩⟩,⟨⟨Z553,Z1754,Z3333,Z553⟩,⟨(R Z868 u2 2),Z2011,Z3762,(R Z868 u2 2)⟩,⟨(R u32 Z1168 32),(R u48 Z2439 48),Z4065,(R u32 Z1168 32)⟩,⟨(R Z1478 u125 125),(R u56 Z2766 56),(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1533 u96 96) u126 126),(R (R u56 Z2880 56) u64 64),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z638 6),Z1834,Z3462,(R u6 Z638 6)⟩,⟨Z951,(R (R Z2219 u105 105) u123 123),Z3832,Z951⟩,⟨(R (R Z1318 u89 89) u122 122),(R u113 Z2571 113),(R (R Z4118 u42 42) u106 106),(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1581 u96 96),(R u57 Z3014 57),(R u65 Z396 65)⟩,⟨(R u7 Z691 7),Z1895,Z3615,(R u7 Z691 7)⟩,⟨Z1045,Z2297,Z3878,Z1045⟩,⟨(R u32 Z1376 32),(R u56 Z2654 56),(R u32 Z1376 32),(R u32 Z1376 32)⟩⟩,⟨⟨(R Z496 u3 3),(R u113 (R u65 Z1685 65) 113),(R u62 Z3183 62),(R Z496 u3 3)⟩,⟨(R u48 (R u32 Z758 32) 48),(R u7 Z1971 7),Z3718,(R u48 (R u32 Z758 32) 48)⟩,⟨(R u7 Z1116 7),(R u48 Z2387 48),Z4041,(R u7 Z1116 7)⟩,⟨(R u124 Z1417 124),(R Z2721 u49 49),(R u124 Z1417 124),(R u124 Z1417 124)⟩⟩,⟨⟨Z576,(R Z1769 u3 3),Z3352,Z576⟩,⟨(R Z894 u66 66),(R u56 (R u48 Z2025 48) 56),Z3776,(R Z894 u66 66)⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),(R (R u48 Z2460 48) u64 64),Z4070,(R (R (R Z1213 u72 72) u96 96) u120 120)⟩,⟨(R u32 Z1482 32),(R (R Z2800 u120 120) u126 126),(R u32 Z1482 32),(R u32 Z1482 32)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u32 Z1537 32),(R (R u56 Z2885 56) u64 64),(R u70 Z277 70)⟩,⟨Z656,Z1848,Z3519,Z656⟩,⟨Z999,(R u48 Z2228 48),Z3839,Z999⟩,⟨Z1333,(R Z2615 u49 49),Z4133,Z1333⟩⟩,⟨⟨Z424,(R (R u32 Z1611 32) u64 64),(R u128 (R u124 Z3097 124) 128),Z424⟩,⟨Z709,(R u6 Z1918 6),Z3619,Z709⟩,⟨(R u6 Z1060 6),(R (R Z2327 u105 105) u125 125),Z4016,(R u6 Z1060 6)⟩,⟨(R u32 Z1381 32),Z2663,(R u32 Z1381 32),(R u32 Z1381 32)⟩⟩,⟨⟨Z512,Z1699,(R u128 (R u127 Z3247 127) 128),Z512⟩,⟨(R u113 (R u65 Z828 65) 113),(R u71 Z1988 71),Z3733,(R u113 (R u65 Z828 65) 113)⟩,⟨(R u71 Z1144 71),(R u127 Z2420 127),Z4049,(R u71 Z1144 71)⟩,⟨Z1450,Z2753,Z1450,Z1450⟩⟩,⟨⟨Z580,Z1778,Z3380,Z580⟩,⟨Z907,(R u57 Z2078 57),Z3786,Z907⟩,⟨(R u57 Z1226 57),(R u121 (R u113 Z2522 113) 121),Z4081,(R u57 Z1226 57)⟩,⟨(R u62 Z1490 62),(R u56 Z2807 56),(R u62 Z1490 62),(R u62 Z1490 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u62 (R u32 Z1496 32) 62),(R u127 Z2846 127),(R u65 Z32 65)⟩,⟨Z613,(R Z1795 u67 67),Z3413,Z613⟩,⟨Z931,Z2170,Z3806,Z931⟩,⟨(R u57 Z1235 57),(R u121 (R u113 Z2531 113) 121),Z4106,(R u57 Z1235 57)⟩⟩,⟨⟨(R u71 Z311 71),Z1571,(R u57 Z2925 57),(R u71 Z311 71)⟩,⟨(R u70 Z670 70),Z1860,Z3572,(R u70 Z670 70)⟩,⟨Z1004,(R u124 Z2257 124),Z3866,Z1004⟩,⟨Z1353,(R u113 Z2636 113),Z1353,Z1353⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),(R u1 Z1649 1),(R u57 Z3122 57),(R (R Z469 u66 66) u106 106)⟩,⟨(R u71 Z729 71),(R u70 Z1940 70),Z3645,(R u71 Z729 71)⟩,⟨(R u70 Z1091 70),(R u62 (R u48 Z2343 48) 62),Z4025,(R u70 Z1091 70)⟩,⟨Z1404,Z2683,Z1404,Z1404⟩⟩,⟨⟨(R Z525 u67 67),Z1746,Z3320,(R Z525 u67 67)⟩,⟨Z858,(R u71 Z2002 71),Z3759,Z858⟩,⟨(R u71 Z1155 71),(R u127 Z2427 127),Z4057,(R u71 Z1155 71)⟩,⟨Z1468,(R u62 Z2758 62),Z1468,Z1468⟩⟩⟩,⟨⟨⟨Z161,(R (R Z1529 u96 96) u126 126),(R Z2855 u120 120),Z161⟩,⟨Z625,Z1824,Z3434,Z625⟩,⟨Z942,Z2194,Z3829,Z942⟩,⟨Z1307,Z2560,(R (R Z4114 u42 42) u106 106),Z1307⟩⟩,⟨⟨(R u1 Z370 1),(R u127 Z1576 127),(R u62 (R u57 Z2953 57) 62),(R u1 Z370 1)⟩,⟨(R u70 Z679 70),Z1880,Z3596,(R u70 Z679 70)⟩,⟨(R Z1025 u5 5),(R (R Z2271 u106 106) u112 112),Z3875,(R Z1025 u5 5)⟩,⟨(R Z1373 u123 123),Z2650,(R Z1373 u123 123),(R Z1373 u123 123)⟩⟩,⟨⟨Z484,(R u113 (R u65 Z1676 65) 113),(R (R u62 Z3180 62) u64 64),Z484⟩,⟨(R u48 Z746 48),(R u70 Z1949 70),Z3675,(R u48 Z746 48)⟩,⟨(R u70 Z1102 70),(R u48 Z2383 48),Z4036,(R u70 Z1102 70)⟩,⟨(R u124 Z1411 124),(R Z2696 u120 120),(R u124 Z1411 124),(R u124 Z1411 124)⟩⟩,⟨⟨Z561,Z1760,Z3335,Z561⟩,⟨Z880,(R u48 Z2016 48),Z3763,Z880⟩,⟨(R u56 (R u32 Z1172 32) 56),(R (R u48 Z2456 48) u64 64),(R (R Z4066 u42 42) u106 106),(R u56 (R u32 Z1172 32) 56)⟩,⟨(R (R Z1479 u89 89) u125 125),(R u62 (R u56 Z2767 56) 62),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1534,(R (R u56 Z2881 56) u64 64),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z648 6),Z1835,Z3495,(R u6 Z648 6)⟩,⟨Z976,(R (R Z2220 u105 105) u123 123),Z3833,Z976⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z2593 u122 122),Z4123,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z399 65),(R u32 Z1595 32),(R u57 Z3015 57),(R u65 Z399 65)⟩,⟨(R u7 Z694 7),(R Z1900 u69 69),Z3616,(R u7 Z694 7)⟩,⟨Z1048,Z2299,Z3879,Z1048⟩,⟨Z1377,Z2657,Z1377,Z1377⟩⟩,⟨⟨(R Z500 u3 3),Z1693,(R (R u62 Z3184 62) u64 64),(R Z500 u3 3)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u7 Z1974 7),Z3719,(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨(R u7 Z1127 7),(R u48 Z2389 48),Z4042,(R u7 Z1127 7)⟩,⟨(R u124 Z1421 124),(R Z2722 u49 49),(R u124 Z1421 124),(R u124 Z1421 124)⟩⟩,⟨⟨Z577,Z1774,Z3372,Z577⟩,⟨(R Z895 u66 66),(R u56 (R u48 Z2028 48) 56),Z3778,(R Z895 u66 66)⟩,⟨(R (R (R Z1214 u72 72) u96 96) u120 120),(R (R u48 Z2461 48) u64 64),Z4071,(R (R (R Z1214 u72 72) u96 96) u120 120)⟩,⟨(R u62 (R u32 Z1485 32) 62),(R (R Z2801 u120 120) u126 126),(R u62 (R u32 Z1485 32) 62),(R u62 (R u32 Z1485 32) 62)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u32 Z1539 32),(R u57 Z2914 57),(R u70 Z278 70)⟩,⟨(R u70 Z661 70),Z1849,Z3563,(R u70 Z661 70)⟩,⟨Z1000,(R u48 Z2230 48),Z3840,Z1000⟩,⟨Z1344,(R Z2616 u49 49),Z4135,Z1344⟩⟩,⟨⟨Z433,(R (R u32 Z1612 32) u64 64),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z433⟩,⟨(R u71 Z720 71),(R u6 Z1923 6),Z3620,(R u71 Z720 71)⟩,⟨(R u6 Z1063 6),(R (R Z2328 u105 105) u125 125),Z4017,(R u6 Z1063 6)⟩,⟨(R u32 Z1386 32),(R u56 Z2666 56),(R u32 Z1386 32),(R u32 Z1386 32)⟩⟩,⟨⟨Z516,Z1705,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z516⟩,⟨(R u113 (R u65 Z834 65) 113),(R u71 Z1993 71),Z3735,(R u113 (R u65 Z834 65) 113)⟩,⟨(R u71 Z1148 71),Z2421,Z4051,(R u71 Z1148 71)⟩,⟨Z1451,(R u56 Z2754 56),Z1451,Z1451⟩⟩,⟨⟨Z590,Z1780,Z3382,Z590⟩,⟨Z913,(R u57 Z2080 57),Z3787,Z913⟩,⟨(R u57 Z1229 57),(R u121 (R u113 Z2523 113) 121),Z4083,(R u57 Z1229 57)⟩,⟨(R u62 Z1491 62),(R u56 Z2809 56),(R u62 Z1491 62),(R u62 Z1491 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u62 Z1500 62),(R u127 Z2847 127),(R u65 Z33 65)⟩,⟨Z616,(R Z1798 u67 67),Z3424,Z616⟩,⟨Z933,Z2181,Z3826,Z933⟩,⟨Z1269,(R u121 (R u113 Z2532 113) 121),Z4107,Z1269⟩⟩,⟨⟨(R u71 Z312 71),Z1572,(R u57 Z2928 57),(R u71 Z312 71)⟩,⟨(R u70 Z673 70),Z1866,Z3575,(R u70 Z673 70)⟩,⟨Z1013,Z2258,Z3868,Z1013⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z2645 u123 123),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R (R Z472 u66 66) u106 106),(R u1 Z1653 1),(R u57 Z3123 57),(R (R Z472 u66 66) u106 106)⟩,⟨(R u71 Z730 71),(R u70 Z1944 70),Z3651,(R u71 Z730 71)⟩,⟨(R u70 Z1095 70),(R u62 (R u48 Z2345 48) 62),Z4027,(R u70 Z1095 70)⟩,⟨(R u124 Z1405 124),(R u124 Z2687 124),(R u124 Z1405 124),(R u124 Z1405 124)⟩⟩,⟨⟨Z527,Z1748,Z3321,Z527⟩,⟨Z860,(R u71 Z2003 71),Z3760,Z860⟩,⟨(R u71 Z1156 71),(R Z2430 u112 112),Z4058,(R u71 Z1156 71)⟩,⟨(R (R Z1476 u89 89) u125 125),(R u62 (R u56 Z2764 56) 62),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z1530 u96 96) u126 126),(R u56 Z2869 56),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z627 u69 69),Z1825,Z3443,(R Z627 u69 69)⟩,⟨(R Z947 u67 67),Z2201,Z3830,(R Z947 u67 67)⟩,⟨Z1312,(R Z2562 u49 49),(R (R Z4116 u42 42) u106 106),Z1312⟩⟩,⟨⟨(R u1 Z373 1),(R u127 Z1578 127),(R u57 Z2955 57),(R u1 Z373 1)⟩,⟨Z686,Z1889,Z3613,Z686⟩,⟨(R Z1027 u5 5),Z2276,Z3876,(R Z1027 u5 5)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2651,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z490,(R u65 Z1679 65),(R (R u62 Z3181 62) u64 64),Z490⟩,⟨(R u48 (R u32 Z749 32) 48),(R u70 Z1951 70),Z3706,(R u48 (R u32 Z749 32) 48)⟩,⟨Z1105,(R u48 Z2384 48),(R (R Z4037 u42 42) u106 106),Z1105⟩,⟨Z1415,Z2700,Z1415,Z1415⟩⟩,⟨⟨Z562,Z1763,Z3339,Z562⟩,⟨Z882,(R u56 (R u48 Z2019 48) 56),Z3764,Z882⟩,⟨(R u56 (R u32 Z1178 32) 56),(R (R u48 Z2458 48) u64 64),Z4067,(R u56 (R u32 Z1178 32) 56)⟩,⟨(R (R Z1480 u89 89) u125 125),(R u62 (R u56 Z2768 56) 62),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u32 Z1535 32),(R (R u56 Z2883 56) u64 64),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z651 6),Z1840,Z3510,(R u6 Z651 6)⟩,⟨Z977,(R (R Z2222 u105 105) u123 123),Z3835,Z977⟩,⟨(R (R Z1320 u89 89) u122 122),Z2594,Z4125,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z405 65),(R (R u32 Z1609 32) u64 64),(R u128 (R u124 Z3095 124) 128),(R u65 Z405 65)⟩,⟨(R u7 Z704 7),(R Z1901 u69 69),Z3617,(R u7 Z704 7)⟩,⟨(R Z1053 u69 69),(R (R Z2323 u105 105) u125 125),Z3881,(R Z1053 u69 69)⟩,⟨Z1378,(R u56 Z2659 56),Z1378,Z1378⟩⟩,⟨⟨Z504,Z1694,(R u128 (R u127 Z3245 127) 128),Z504⟩,⟨(R u1 Z798 1),(R u7 Z1976 7),Z3722,(R u1 Z798 1)⟩,⟨(R u71 Z1139 71),Z2395,Z4043,(R u71 Z1139 71)⟩,⟨(R Z1422 u96 96),(R Z2725 u49 49),(R Z1422 u96 96),(R Z1422 u96 96)⟩⟩,⟨⟨Z578,Z1775,Z3373,Z578⟩,⟨(R Z896 u66 66),(R (R (R Z2061 u72 72) u112 112) u120 120),Z3780,(R Z896 u66 66)⟩,⟨(R u57 Z1220 57),(R u121 (R u113 Z2516 113) 121),Z4072,(R u57 Z1220 57)⟩,⟨Z1487,(R (R Z2805 u120 120) u126 126),Z1487,Z1487⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u32 Z1540 32),(R u57 Z2915 57),(R u70 Z279 70)⟩,⟨(R u70 Z664 70),Z1850,Z3566,(R u70 Z664 70)⟩,⟨Z1001,Z2232,Z3841,Z1001⟩,⟨Z1345,(R Z2618 u49 49),Z4147,Z1345⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R (R u32 Z1613 32) u64 64),(R u62 (R u57 Z3110 57) 62),(R (R Z443 u2 2) u42 42)⟩,⟨(R u71 Z723 71),Z1926,Z3632,(R u71 Z723 71)⟩,⟨(R u6 Z1069 6),Z2329,Z4020,(R u6 Z1069 6)⟩,⟨(R u32 Z1387 32),(R u124 Z2675 124),(R u32 Z1387 32),(R u32 Z1387 32)⟩⟩,⟨⟨Z519,(R (R Z1715 u2 2) u42 42),Z3317,Z519⟩,⟨Z845,(R u71 Z1997 71),Z3739,Z845⟩,⟨(R u71 Z1150 71),(R u127 Z2422 127),(R (R Z4052 u42 42) u106 106),(R u71 Z1150 71)⟩,⟨Z1452,(R u62 (R u56 Z2755 56) 62),Z1452,Z1452⟩⟩,⟨⟨Z596,Z1783,Z3384,Z596⟩,⟨Z916,(R u57 Z2081 57),Z3789,Z916⟩,⟨(R u57 Z1231 57),(R u121 (R u113 Z2525 113) 121),Z4085,(R u57 Z1231 57)⟩,⟨(R u32 Z1492 32),(R u56 Z2812 56),(R u32 Z1492 32),(R u32 Z1492 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1821655 ok1821655)
