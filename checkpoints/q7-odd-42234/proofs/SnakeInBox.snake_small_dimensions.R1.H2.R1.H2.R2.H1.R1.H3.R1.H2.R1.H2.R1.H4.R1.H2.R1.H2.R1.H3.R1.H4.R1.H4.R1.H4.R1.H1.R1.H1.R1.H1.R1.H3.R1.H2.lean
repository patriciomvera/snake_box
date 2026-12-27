import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2472616 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 9298240007368015970476) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 12214919222) (lf 125906229469349) (lf 125906229469349)) (lf 68723570810909) (lf 4280059003001081724948)) (node (node (lf 1433759) (lf 811059) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 102264782405656) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744825) (lf 122060489179290)) (node (node (lf 100615985488019) (lf 141304224686273) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849709) (lf 131953878499386) (lf 132503030849709) (lf 132503030849709)) (lf 127008023060679) (lf 1876069)) (node (node (lf 12684894365) (lf 3342663) (lf 12684894365) (lf 12684894365)) (node (lf 35737953558569) (lf 16644915306) (lf 35737953558569) (lf 35737953558569)) (lf 7315497029) (lf 132506789388489))) (node (node (node (lf 73733) (lf 110620845065368920025317422) (lf 73733) (lf 73733)) (node (lf 88859811084653856798556166) (lf 15301927012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139101174472861) (lf 396364601467912214)) (node (node (lf 3422724115) (lf 17249018089) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 105564391079976) (lf 1417261) (lf 1417261)) (lf 1597507) (lf 121510733455565)) (node (node (lf 101715094462613) (lf 3293449) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959873587) (lf 119860189937736) (lf 3959873587) (lf 3959873587)) (lf 57730333745221) (lf 127558718357668)) (node (node (lf 12819112095) (lf 3219847) (lf 12819112095) (lf 12819112095)) (lf 101717107875993) (lf 7449747535) (lf 61030211084387))) (node (node (node (lf 1122313) (lf 508967238280806448) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 12080783412) (lf 26940786663461) (lf 26940786663461)) (lf 4362592311) (lf 48934106505241)) (node (node (lf 83418980732527781374738436) (lf 1007707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488486564) (lf 116560312827956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926681079912863791333380) (lf 6510338135)) (node (node (lf 1269787) (lf 3277077) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 138552693194836) (lf 103916265447589) (lf 103916265447589)) (lf 128107668906181) (lf 131407277777063)) (node (node (lf 106113677910173) (lf 12885991488) (lf 106113677910173) (lf 106113677910173)) (lf 9150418326558640242840) (lf 1712209) (lf 59930565189709))) (node (node (node (lf 1286277) (lf 132506789224625) (lf 1286277) (lf 1286277)) (node (lf 128104984289447) (lf 1187936) (lf 128104984289447) (lf 128104984289447)) (lf 864796144299327662) (lf 1117012018962530456)) (node (node (lf 30238247673875) (lf 139104127525053) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 12214599734) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 53332690051153)) (node (node (lf 981886983952629915) (lf 3178801) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 279253966913847318) (lf 15301640288) (lf 279253966913847318) (lf 279253966913847318)) (lf 129206509478091) (lf 62129454227529)) (node (node (lf 1351717) (lf 15704563818) (lf 1351717) (lf 1351717)) (lf 1548349) (lf 5839167571) (lf 132507057873069)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129856929895) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526037914533249156) (lf 12886007872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557187757) (lf 119311307415701)) (node (node (lf 1187857) (lf 8389566549) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 117657945423896) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171377) (lf 51133398294605)) (node (node (lf 7896026205551489900678) (lf 141304157569216) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106114751766697) (lf 116561118134336) (lf 106114751766697) (lf 106114751766697)) (lf 7896134315035445444742) (lf 4280131071041755430980)) (node (node (lf 14832607389) (lf 3211601) (lf 14832607389) (lf 14832607389)) (node (lf 35737953542169) (lf 16913465468) (lf 35737953542169) (lf 35737953542169)) (lf 14832738507) (lf 128108474212521))) (node (node (node (lf 1122437) (lf 132507192058063) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 15704580202) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808194401697964) (lf 14967054551)) (node (node (lf 3025491222364862709779) (lf 16712016057) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4094009381) (lf 119858042454056) (lf 4094009381) (lf 4094009381)) (lf 13356277955) (lf 139103053766813)) (node (node (lf 88520954912905) (lf 3244301) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840787) (lf 128656283091016) (lf 3959840787) (lf 3959840787)) (lf 3837319128084159971336) (lf 61029942616163)) (node (node (lf 14966579355) (lf 1187973) (lf 14966579355) (lf 14966579355)) (lf 106115288703129) (lf 7449862223) (lf 131407546245291))) (node (node (node (lf 79791760605864921497911300) (lf 132507192107185) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 12483436602) (lf 57728185999399) (lf 57728185999399)) (lf 4228341807) (lf 119311441764553)) (node (node (lf 117108257235091) (lf 8255135803) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449485359) (lf 125356405981236) (lf 7449485359) (lf 7449485359)) (lf 117111747289283) (lf 6376087639)) (node (node (lf 87421711769747) (lf 3277079) (lf 87421711769747) (lf 87421711769747)) (node (lf 103366442524836) (lf 126458199326806) (lf 103366442524836) (lf 103366442524836)) (lf 7969930299079227113608) (lf 16040911047)) (node (node (lf 864779649745649808) (lf 14228168788) (lf 864779649745649808) (lf 864779649745649808)) (lf 4501284810151336230938) (lf 62128917192781) (lf 68727060930661))) (node (node (node (lf 918828892453732484) (lf 8892402629997261095088) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 15436226662) (lf 128104984289445) (lf 128104984289445)) (lf 860289795624386718) (lf 4501428942933745877066)) (node (node (lf 47832447000599) (lf 139104060407996) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 131953610063926) (lf 1450033) (lf 1450033)) (lf 47834058006599) (lf 436900847076114464)) (node (node (lf 4093878299) (lf 3178809) (lf 4093878299) (lf 4093878299)) (node (lf 101717107859607) (lf 2031712) (lf 101717107859607) (lf 101717107859607)) (lf 120410416439491) (lf 13282160193960214593576)) (node (node (lf 55528357437477) (lf 2031749) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311931) (lf 6107619411) (lf 139104127639757)))) (node (node (node (node (lf 1204359) (lf 62129856897071) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 14228185172) (lf 30239321546787) (lf 30239321546787)) (lf 103916399665309) (lf 118761551593620)) (node (node (lf 663569) (lf 7852433461) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 126454038577176) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728417) (lf 53332555767885)) (node (node (lf 18143619768329) (lf 3195139) (lf 18143619768329) (lf 18143619768329)) (node (lf 7084346957107568115856) (lf 125357211287616) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8486466157489704943750) (lf 4280131069392286416932)) (node (node (lf 4228128799) (lf 3260777) (lf 4228128799) (lf 4228128799)) (lf 11511056563710617518104) (lf 15906513101) (lf 136904835670185))) (node (node (node (lf 73735) (lf 1080995317913796814) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 2031751) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808193998979228) (lf 14430036119)) (node (node (lf 84672462880915) (lf 141303956054201) (lf 84672462880915) (lf 84672462880915)) (node (lf 12684992683) (lf 128654135607336) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 995415378645057692)) (node (node (lf 119309428007061) (lf 3162383) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538930286629) (lf 117661971955796) (lf 33538930286629) (lf 33538930286629)) (lf 128106595147973) (lf 61029808365607)) (node (node (lf 8191210140627843104918) (lf 11275378728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280857) (lf 16040730831) (lf 130857723322538))) (node (node (node (lf 7379454313395251101828) (lf 141303419363537) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837174991453258285064) (lf 13422960712) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 96111964126363120197550110) (lf 119311441666201)) (node (node (lf 99516339658901) (lf 563017031416119388) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 16644472884) (lf 7449600047) (lf 7449600047)) (lf 125907840344261) (lf 6376054815)) (node (node (lf 120407060603027) (lf 3211553) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163456660) (lf 138552827412566) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262142083443753096) (lf 1071984270166769830)) (node (node (lf 2617548835) (lf 14630821978) (lf 2617548835) (lf 2617548835)) (lf 105016045559963) (lf 114912858317001) (lf 68727060930605))) (node (node (node (lf 647199) (lf 1007733) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 16107315312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 292768064666533920) (lf 122610379350171)) (node (node (lf 84022336846697872777953286) (lf 8188182622) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695672361) (lf 109963645616186) (lf 62125695672361) (lf 62125695672361)) (lf 56630687948871) (lf 7181475939)) (node (node (lf 6241394717) (lf 3309885) (lf 6241394717) (lf 6241394717)) (node (lf 12819292327) (lf 131956697071716) (lf 12819292327) (lf 12819292327)) (lf 981897982156300482) (lf 128108608659625)) (node (node (lf 95119098552483) (lf 1187975) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860077) (lf 6107586579) (lf 132507057823917)))) (node (node (node (node (lf 1597587) (lf 7449960527) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 14630838362) (lf 56628540153895) (lf 56628540153895)) (lf 106115557138605) (lf 48934106587207)) (node (node (lf 1712273) (lf 1892567) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 138548666662936) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545760) (lf 68725987057693)) (node (node (lf 3246879176145877778440) (lf 3350935) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 3691421747) (lf 16644571200) (lf 3691421747) (lf 3691421747)) (lf 57729259987013) (lf 128108474179749)) (node (node (lf 6375596055) (lf 3285391) (lf 6375596055) (lf 6375596055)) (lf 136901614297269) (lf 8707854109071898132676) (lf 9150634525732254580904))) (node (node (node (lf 1122439) (lf 1076488969238724782) (lf 1122439) (lf 1122439)) (node (lf 8486322021408760414342) (lf 10201735192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356244511) (lf 48934106603593)) (node (node (lf 29139004497941) (lf 8389615723) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 100067638165556) (lf 15906250925) (lf 15906250925)) (lf 46734412161093) (lf 1826911)) (node (node (lf 7969822190145161576596) (lf 3293455) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4279914871868140961812) (lf 126458065109076) (lf 4279914871868140961812) (lf 4279914871868140961812)) (lf 119310502125705) (lf 468430992672604198)) (node (node (lf 53328528777241) (lf 12214902838) (lf 53328528777241) (lf 53328528777241)) (lf 136901614182553) (lf 14966972615) (lf 1941613))) (node (node (node (lf 9887797121271134814212) (lf 141303419347121) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 14362484822) (lf 101716168335525) (lf 101716168335525)) (lf 106115691372719) (lf 136903762026649)) (node (node (lf 6641530511650192507012) (lf 563013732344234044) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 109963377180726) (lf 16040468655) (lf 16040468655)) (lf 8412634141899923931268) (lf 122610177982622)) (node (node (lf 120409073901723) (lf 3227943) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772698647) (lf 128657491050586) (lf 31339772698647) (lf 31339772698647)) (lf 58829979607107) (lf 57731273498665)) (node (node (lf 11208532131) (lf 15301910628) (lf 11208532131) (lf 11208532131)) (lf 104466222637210) (lf 941365585509941392) (lf 110016824881924623227781164))) (node (node (node (lf 1695889) (lf 1007715) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 16912621692) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691421881) (lf 999920078253801626)) (node (node (lf 118207768879251) (lf 7382745150) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494649641645491191824) (lf 12483035194) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 118210990497987) (lf 6913024067)) (node (node (lf 10537361557) (lf 3195205) (lf 10537361557) (lf 10537361557)) (node (lf 1515577) (lf 131956831289446) (lf 1515577) (lf 1515577)) (lf 1679437) (lf 136904835915977)) (node (node (lf 125905692565667) (lf 11275395112) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311925) (lf 4280059004650550607940) (lf 139104127590573))))) (node (node (node (node (node (lf 286739) (lf 9298226494919463764140) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 12482723847) (lf 125906229502117) (lf 125906229502117)) (lf 95507501207548606221221916) (lf 4280059004650550493204)) (node (node (lf 1695903) (lf 679987) (lf 1695903) (lf 1695903)) (node (lf 10994736881380318609451) (lf 105563317338136) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691323553) (lf 1810525)) (node (node (lf 118208171532435) (lf 141303956250817) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783081) (lf 16644522042) (lf 106114751783081) (lf 106114751783081)) (lf 118211393151171) (lf 59930430971973)) (node (node (lf 14832378013) (lf 3162443) (lf 14832378013) (lf 14832378013)) (node (lf 35737953558553) (lf 138554169589866) (lf 35737953558553) (lf 35737953558553)) (lf 7315628109) (lf 132506789388457))) (node (node (node (lf 172037) (lf 132507192090855) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 15435874311) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971885) (lf 423386749323493398)) (node (node (lf 5570207763) (lf 17249018073) (lf 5570207763) (lf 5570207763)) (node (lf 4094009387) (lf 109962437656616) (lf 4094009387) (lf 4094009387)) (lf 4765294659) (lf 139103053766869)) (node (node (lf 119307280507029) (lf 3326217) (lf 119307280507029) (lf 119307280507029)) (node (lf 3691405347) (lf 13422559304) (lf 3691405347) (lf 3691405347)) (lf 3837319128084159971396) (lf 129757741613220)) (node (node (lf 14966595743) (lf 1089543) (lf 14966595743) (lf 14966595743)) (lf 136901614297257) (lf 5302214727) (lf 61030211084331))) (node (node (node (lf 40134926082057) (lf 508967238012370992) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174565) (lf 12214255633) (lf 31338833174565) (lf 31338833174565)) (lf 4362592303) (lf 53332287332425)) (node (node (lf 83418980840616371454885892) (lf 1007675) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 117659824472116) (lf 1433647) (lf 1433647)) (lf 112713432342723) (lf 53332690001951)) (node (node (lf 10404224882845128286226) (lf 3162391) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447573) (lf 119861129461846) (lf 103916265447573) (lf 103916265447573)) (lf 128106595131529) (lf 15638257863)) (node (node (lf 106113677910169) (lf 13422362629) (lf 106113677910169) (lf 106113677910169)) (lf 9150449853405433495704) (lf 53331750412361) (lf 59930565189677))) (node (node (node (lf 1417373) (lf 141303419117745) (lf 1417373) (lf 1417373)) (node (lf 101716168335497) (lf 15301640209) (lf 101716168335497) (lf 101716168335497)) (lf 864796144299327646) (lf 1117012018962432152)) (node (node (lf 47830433718291) (lf 140754468831452) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 125356540198966) (lf 16040452263) (lf 16040452263)) (lf 43435608825923) (lf 53332690051105)) (node (node (lf 981886983818403986) (lf 3211569) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 279253416822489110) (lf 15435874400) (lf 279253416822489110) (lf 279253416822489110)) (lf 120410282221763) (lf 62129454227497)) (node (node (lf 29139809902627) (lf 16107044869) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026805) (lf 6107603027) (lf 139104127639781)))) (node (node (node (node (lf 1204357) (lf 7584211051) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 13422362631) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557187741) (lf 121510330671253)) (node (node (lf 139273) (lf 8389566517) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 119856968712216) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728441) (lf 68725718605909)) (node (node (lf 7896026205551422750854) (lf 141303889133760) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030833321) (lf 117660629778496) (lf 132503030833321) (lf 132503030833321)) (lf 8486430125394151096454) (lf 4280131071041755430948)) (node (node (lf 8117414157133615939732) (lf 3342673) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339638497305) (lf 15906480331) (lf 136905372803273))) (node (node (node (lf 1220741) (lf 132507192058031) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 16107044871) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808194401697948) (lf 14967038151)) (node (node (lf 10134659219) (lf 16711884985) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 11275075624) (lf 7315365933) (lf 7315365933)) (lf 13624713411) (lf 139103053717709)) (node (node (lf 101715631349909) (lf 3260685) (lf 101715631349909) (lf 101715631349909)) (node (lf 92484965266054652776169490) (lf 131954818023496) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 3837319128084159954952) (lf 61029942616135)) (node (node (lf 12819095703) (lf 10200743941) (lf 12819095703) (lf 12819095703)) (lf 136902151184565) (lf 14027448523) (lf 130307900137643))) (node (node (node (lf 110512261243017) (lf 141303419363561) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833158153) (lf 12885426193) (lf 31338833158153) (lf 31338833158153)) (lf 4228341791) (lf 136903762043093)) (node (node (lf 99516339626131) (lf 2072701) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 126455917625396) (lf 7449468971) (lf 7449468971)) (lf 125907840311491) (lf 6376087631)) (node (node (lf 102815008792731) (lf 3162395) (lf 102815008792731) (lf 102815008792731)) (node (lf 103366442524820) (lf 128657222615126) (lf 103366442524820) (lf 103366442524820)) (lf 8560226109437932765320) (lf 16040911015)) (node (node (lf 864779649745617040) (lf 14362001413) (lf 864779649745617040) (lf 864779649745617040)) (lf 4501275802401721630746) (lf 62128917192777) (lf 62129722662989))) (node (node (node (lf 253969) (lf 9445818464107209818288) (lf 253969) (lf 253969)) (node (lf 101716168319113) (lf 15704342545) (lf 101716168319113) (lf 101716168319113)) (lf 1581121) (lf 4501428942933745877018)) (node (node (lf 47830836371475) (lf 1153060608667254972) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737416622121) (lf 16644489270) (lf 35737416622121) (lf 35737416622121)) (lf 56630151028807) (lf 436900846807679008)) (node (node (lf 6241361947) (lf 3211577) (lf 6241361947) (lf 6241361947)) (node (lf 12416639143) (lf 16912449632) (lf 12416639143) (lf 12416639143)) (lf 129206509461699) (lf 132506789404901)) (node (node (lf 55528894308389) (lf 16912449541) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504365) (lf 5839151171) (lf 139104127639725)))) (node (node (node (node (lf 1335431) (lf 7584211023) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 14362001415) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021045) (lf 120960574849172)) (node (node (lf 1187977) (lf 2040039) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 128653061865496) (lf 129205167055019) (lf 129205167055019)) (lf 141300197630113) (lf 68725987057749)) (node (node (lf 18143619751945) (lf 3219847) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855234388183685070992) (lf 126456722931776) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1646665) (lf 4280131071041755185188)) (node (node (lf 6375612447) (lf 3195245) (lf 6375612447) (lf 6375612447)) (lf 106115288719541) (lf 14832738501) (lf 9150666052579048063176))) (node (node (node (lf 188423) (lf 1080995317913796782) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 16912449543) (lf 127005875298467) (lf 127005875298467)) (lf 1564735) (lf 999917878962077846)) (node (node (lf 1220629) (lf 136904835801273) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 131952670539816) (lf 15906218155) (lf 15906218155)) (lf 55530236715075) (lf 1135028616763703452)) (node (node (lf 119307817394313) (lf 3211535) (lf 119307817394313) (lf 119307817394313)) (node (lf 33538930286613) (lf 119860995244116) (lf 33538930286613) (lf 33538930286613)) (lf 119311039013063) (lf 61029808136231)) (node (node (lf 1318945) (lf 12080021509) (lf 1318945) (lf 1318945)) (lf 106115288604825) (lf 13893198023) (lf 1071986469458493610))) (node (node (node (lf 237585) (lf 141303419347177) (lf 237585) (lf 237585)) (node (lf 3837174995301750325256) (lf 14227767313) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691405495) (lf 136903762043033)) (node (node (lf 117108525703317) (lf 563017031416119356) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 138550545711156) (lf 11879702699) (lf 11879702699)) (lf 125908377215173) (lf 122610245099727)) (node (node (lf 120409073885339) (lf 3277089) (lf 120409073885339) (lf 120409073885339)) (node (lf 1499191) (lf 14630518874) (lf 1499191) (lf 1499191)) (lf 1663051) (lf 1908841)) (node (node (lf 6644080675) (lf 786437) (lf 6644080675) (lf 6644080675)) (lf 103916399583387) (lf 132505178595533) (lf 68726792429645))) (node (node (node (lf 9961593105864873607174) (lf 958563) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 2031633) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 292768064666468384) (lf 121510733373595)) (node (node (lf 84023517438318590189256710) (lf 8188182590) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446953) (lf 116560715481146) (lf 62126769446953) (lf 62126769446953)) (lf 98530627489893313900199942) (lf 6778806339)) (node (node (lf 4093878293) (lf 3277119) (lf 4093878293) (lf 4093878293)) (node (lf 12819292311) (lf 16644866148) (lf 12819292311) (lf 12819292311)) (lf 1053955576194228418) (lf 136905372803303)) (node (node (lf 99517145063587) (lf 10200743943) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860061) (lf 1744981) (lf 139104396091597)))) (node (node (node (node (lf 1597603) (lf 7449960495) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 786439) (lf 56628540137507) (lf 56628540137507)) (lf 106115557138589) (lf 52232641470487)) (node (node (lf 1204243) (lf 1892535) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 98967321215016) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595480224) (lf 68725718556749)) (node (node (lf 3246879176145877762056) (lf 3178761) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 3959857203) (lf 138551351017536) (lf 3959857203) (lf 3959857203)) (lf 48933703852103) (lf 130307497435301)) (node (node (lf 6375858207) (lf 3309935) (lf 6375858207) (lf 6375858207)) (lf 106115288719529) (lf 1695823) (lf 9150666052579047833768))) (node (node (node (lf 1237127) (lf 1974385) (lf 1237127) (lf 1237127)) (node (lf 8486322024707362447494) (lf 11274616849) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 4362592315) (lf 48934106603545)) (node (node (lf 46731190542357) (lf 8389615707) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 102266661453876) (lf 12684992677) (lf 12684992677)) (lf 55530505183301) (lf 53332690034775)) (node (node (lf 7969822186296669536392) (lf 3326223) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4279896855820162596884) (lf 128657088397396) (lf 4279896855820162596884) (lf 4279896855820162596884)) (lf 119311039013061) (lf 495453140528185382)) (node (node (lf 53330676293661) (lf 12482723845) (lf 53330676293661) (lf 53330676293661)) (lf 7084382990303170461848) (lf 16040714439) (lf 62129722712165))) (node (node (node (lf 1286289) (lf 132507057660081) (lf 1286289) (lf 1286289)) (node (lf 92919941079177) (lf 14630469649) (lf 92919941079177) (lf 92919941079177)) (lf 106115691372703) (lf 136903761928345)) (node (node (lf 7822122132367603810436) (lf 141304224653533) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 116560447045686) (lf 11745452199) (lf 11745452199)) (lf 8412670170696942895236) (lf 122610177917086)) (node (node (lf 120409073868947) (lf 3309863) (lf 120409073868947) (lf 120409073868947)) (node (lf 279253966913945638) (lf 131956025983066) (lf 279253966913945638) (lf 279253966913945638)) (lf 12175328513094859710530) (lf 62129454243913)) (node (node (lf 11476967587) (lf 15435874309) (lf 11476967587) (lf 11476967587)) (lf 855787295844155546) (lf 1080978823360118928) (lf 132507057873125))) (node (node (node (lf 1302663) (lf 1007699) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 92369177608216) (lf 1400875) (lf 1400875)) (lf 106115691421873) (lf 122060556427418)) (node (node (lf 100615985504407) (lf 67077592039486) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494649641645356941328) (lf 125356808634426) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 127007083520195) (lf 6913024035)) (node (node (lf 12684861595) (lf 3227973) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558581) (lf 16644882534) (lf 35737953558581) (lf 35737953558581)) (lf 5436448837) (lf 136904835915945)) (node (node (lf 125906229436579) (lf 12080021511) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311917) (lf 3394597273064513765396) (lf 9298240007368016167116))))) (node (node (node (node (node (lf 548883) (lf 9298240007367613317292) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 12483354682) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 95509714830349899919622172) (lf 121510599237829)) (node (node (lf 1695919) (lf 549502932790951986) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 109961363914776) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744817) (lf 53332555817045)) (node (node (lf 6715326495144419672198) (lf 141304157634800) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849705) (lf 138550948364346) (lf 132503030849705) (lf 132503030849705)) (lf 127007486173379) (lf 59930430971941)) (node (node (lf 12684861589) (lf 3342667) (lf 12684861589) (lf 12684861589)) (node (lf 31339772715033) (lf 16644964464) (lf 31339772715033) (lf 31339772715033)) (lf 14027432139) (lf 136904835899593))) (node (node (node (lf 303109) (lf 132507192090831) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 15436144742) (lf 100616656707747) (lf 100616656707747)) (lf 139100905971869) (lf 423386199232135190)) (node (node (lf 1812127763) (lf 17249018041) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 116559507521576) (lf 3288703013) (lf 3288703013)) (lf 6644342851) (lf 121510733455517)) (node (node (lf 119307817394327) (lf 3178765) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691405331) (lf 125357748158536) (lf 3691405331) (lf 3691405331)) (lf 3246987285079943315464) (lf 1062977070777794724)) (node (node (lf 10671579287) (lf 1187845) (lf 10671579287) (lf 10671579287)) (lf 136901614297241) (lf 6375989323) (lf 59930565173291))) (node (node (node (lf 79790579942186610048679940) (lf 508966138500743216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 12215001142) (lf 26940786663433) (lf 26940786663433)) (lf 4362592287) (lf 53332287332377)) (node (node (lf 86321931657363) (lf 8255266907) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 119858847760436) (lf 3288719399) (lf 3288719399)) (lf 117111478853827) (lf 6510338127)) (node (node (lf 10404368998033204142098) (lf 3211543) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101716973625493) (lf 14362083414) (lf 101716973625493) (lf 101716973625493)) (lf 119311039013001) (lf 15638257831)) (node (node (lf 106113677893785) (lf 13422862408) (lf 106113677893785) (lf 106113677893785)) (lf 1531963) (lf 62128917192783) (lf 68726792478797))) (node (node (node (lf 1679517) (lf 9445818464107210014928) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 15302008932) (lf 128105521160359) (lf 128105521160359)) (lf 864796144299262110) (lf 1117012018828214424)) (node (node (lf 30238650343447) (lf 140754468831420) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 126456051843126) (lf 16040583343) (lf 16040583343)) (lf 47833655337027) (lf 436900847076180048)) (node (node (lf 1286173) (lf 3309873) (lf 1286173) (lf 1286173)) (node (lf 105015777091735) (lf 15704342624) (lf 105015777091735) (lf 105015777091735)) (lf 129206375243971) (lf 57731139051561)) (node (node (lf 55528894275619) (lf 16107217008) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026797) (lf 5704933443) (lf 130307900350669)))) (node (node (node (node (lf 1335429) (lf 7584211047) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 13422878792) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139101174472891) (lf 120960776315076)) (node (node (lf 270353) (lf 7852564565) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 10201333784) (lf 129205167038635) (lf 129205167038635)) (lf 106115557105825) (lf 68725718605901)) (node (node (lf 1253401) (lf 3162371) (lf 1253401) (lf 1253401)) (node (lf 132504104607917) (lf 119859653066816) (lf 132504104607917) (lf 132504104607917)) (lf 8486466154191170060422) (lf 3984965149814424109092)) (node (node (lf 1302559) (lf 3277149) (lf 1302559) (lf 1302559)) (lf 35737953443865) (lf 14027432133) (lf 136905372803241))) (node (node (node (lf 1351813) (lf 131407411994831) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 16107233392) (lf 127005875314855) (lf 127005875314855)) (lf 9298023808194401632412) (lf 122609976533143)) (node (node (lf 10403094675) (lf 141303956185305) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 125355600674856) (lf 11879686315) (lf 11879686315)) (lf 13624729795) (lf 139103053717661)) (node (node (lf 119307817394325) (lf 3293453) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482805) (lf 16644636744) (lf 1482805) (lf 1482805)) (lf 114912455614661) (lf 57731273252903)) (node (node (lf 14966579351) (lf 10201636888) (lf 14966579351) (lf 14966579351)) (lf 101716973658265) (lf 14027448519) (lf 131407411765419))) (node (node (node (lf 6198790635083801870468) (lf 132507192074449) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728185999397) (lf 12886089792) (lf 57728185999397) (lf 57728185999397)) (lf 4228309039) (lf 119311441764505)) (node (node (lf 117108525670547) (lf 68727329366109) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 128654940913716) (lf 4228243495) (lf 4228243495)) (lf 125908377182403) (lf 6376087583)) (node (node (lf 120407194837147) (lf 3277083) (lf 120407194837147) (lf 120407194837147)) (node (lf 101167217803412) (lf 131955757547606) (lf 101167217803412) (lf 101167217803412)) (lf 8560262138234951729288) (lf 131407143297191)) (node (node (lf 864779649611399312) (lf 14362386518) (lf 864779649611399312) (lf 864779649611399312)) (lf 4501284809600976371738) (lf 101553310987325458780586000) (lf 62129722662957))) (node (node (node (lf 385041) (lf 9445818464106941382832) (lf 385041) (lf 385041)) (node (lf 128105521225897) (lf 15704662122) (lf 128105521225897) (lf 128105521225897)) (lf 35738356260897) (lf 4501419935184131276826)) (node (node (lf 47832446984211) (lf 8255168575) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695688745) (lf 138550679928886) (lf 62125695688745) (lf 62125695688745)) (lf 56630687899719) (lf 436899747296051232)) (node (node (lf 2214830101) (lf 3277113) (lf 2214830101) (lf 2214830101)) (node (lf 12416639127) (lf 126459138850916) (lf 12416639127) (lf 12416639127)) (lf 129207314800843) (lf 136904835916005)) (node (node (lf 55528894341157) (lf 16912523388) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504349) (lf 5839151123) (lf 139104396091621)))) (node (node (node (node (lf 1597575) (lf 7584210991) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 14362402902) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021037) (lf 990910679573102740)) (node (node (lf 1319057) (lf 2040023) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 131951596797976) (lf 129205167022243) (lf 129205167022243)) (lf 7121298999747529801888) (lf 53332555767837)) (node (node (lf 3246879176145877778452) (lf 3227907) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 8855301943827497320592) (lf 128655746220096) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 44535120453701) (lf 130307766132933)) (node (node (lf 6375596059) (lf 3309933) (lf 6375596059) (lf 6375596059)) (lf 101717107974313) (lf 15906480325) (lf 9150666052579048063144))) (node (node (node (lf 319495) (lf 1080995317913600174) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 16912539772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356244535) (lf 1777753)) (node (node (lf 29138736029715) (lf 1153058409375531192) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 16644374568) (lf 11879686309) (lf 11879686309)) (lf 46734412128323) (lf 1135028616763637916)) (node (node (lf 6789122479188201341064) (lf 3244303) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2213861519564692815892) (lf 14227865684) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 128107132035271) (lf 495453140528414790)) (node (node (lf 53328528793625) (lf 12080685108) (lf 53328528793625) (lf 53328528793625)) (lf 136902151184553) (lf 14966972619) (lf 129758144315562))) (node (node (node (lf 368657) (lf 132507057856689) (lf 368657) (lf 368657)) (node (lf 3837174995301750308872) (lf 14228267092) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691405487) (lf 136903762026697)) (node (node (lf 117110136316053) (lf 563017031415988284) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 102266795671606) (lf 11879702695) (lf 11879702695)) (lf 125908377247941) (lf 122610245099679)) (node (node (lf 102815008776339) (lf 3178789) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638441930791) (lf 125358956118106) (lf 34638441930791) (lf 34638441930791)) (lf 58829979623499) (lf 62129454243941)) (node (node (lf 3422871587) (lf 1089632) (lf 3422871587) (lf 3422871587)) (lf 105015911211163) (lf 132505178595529) (lf 68726792429613))) (node (node (node (lf 1302673) (lf 958547) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 2031761) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 292768064398032928) (lf 122610245001371)) (node (node (lf 87421443301523) (lf 8188051518) (lf 87421443301523) (lf 87421443301523)) (node (lf 91880723694654925561987088) (lf 117660227125306) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 98531217785703672605851654) (lf 6778806307)) (node (node (lf 6241624093) (lf 3350935) (lf 6241624093) (lf 6241624093)) (node (lf 12282290327) (lf 138553766936676) (lf 12282290327) (lf 12282290327)) (lf 1053962173398221003) (lf 132506789404873)) (node (node (lf 125905424130211) (lf 10201653272) (lf 125905424130211) (lf 125905424130211)) (lf 35738221977645) (lf 46734814781461) (lf 139104396091565)))) (node (node (node (node (lf 873787397950718084) (lf 7449927759) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540203047) (lf 1106016) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472885) (lf 423386749323591750)) (node (node (lf 1543675923) (lf 1761463) (lf 1543675923) (lf 1543675923)) (node (lf 1053944578930204834) (lf 100066832859176) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933327044768) (lf 68725718556701)) (node (node (lf 88520954929301) (lf 3211529) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187619) (lf 116561655005256) (lf 3557187619) (lf 3557187619)) (lf 48933703852101) (lf 129757943210180)) (node (node (lf 10805829787) (lf 3252619) (lf 10805829787) (lf 10805829787)) (lf 106115288719513) (lf 5436465223) (lf 9150666052578913616040))) (node (node (node (lf 1368199) (lf 508967238281003088) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 11275477032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356211759) (lf 53332287348809)) (node (node (lf 46732801155093) (lf 8389615675) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 105565196386356) (lf 15906218149) (lf 15906218149)) (lf 55531042054213) (lf 6510338139)) (node (node (lf 7969822190145161576584) (lf 3195157) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4279914870218672078868) (lf 131955623329876) (lf 4279914870218672078868) (lf 4279914870218672078868)) (lf 128107132035269) (lf 495452590436827174)) (node (node (lf 53330676293657) (lf 12483338298) (lf 53330676293657) (lf 53330676293657)) (lf 9150449853405433594024) (lf 16040845519) (lf 68727060930667))) (node (node (node (lf 1417361) (lf 141303419314385) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 14630920282) (lf 128104447402149) (lf 128104447402149)) (lf 105015911309487) (lf 1117012018962530504)) (node (node (lf 7822230220957683957892) (lf 141304224653501) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 117659958689846) (lf 12819226795) (lf 12819226795)) (lf 8412670172895966150788) (lf 122609909481630)) (node (node (lf 837756402579759250) (lf 3162411) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 279253966913945622) (lf 16644784218) (lf 279253966913945622) (lf 279253966913945622)) (lf 113813212455107) (lf 62129454243881)) (node (node (lf 11476983971) (lf 15436128358) (lf 11476983971) (lf 11476983971)) (lf 103366643761306) (lf 1080978823360086160) (lf 139104396091627))) (node (node (node (lf 1433735) (lf 1007667) (lf 1433735) (lf 1433735)) (node (lf 58827026554915) (lf 98966247473176) (lf 58827026554915) (lf 58827026554915)) (lf 141300197744829) (lf 999920078253801626)) (node (node (lf 118208171548823) (lf 141304224751857) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318524526761) (lf 126456320278586) (lf 97318524526761) (lf 97318524526761)) (lf 118211393167559) (lf 7181459523)) (node (node (lf 14832345243) (lf 3342661) (lf 14832345243) (lf 14832345243)) (node (lf 31339772813353) (lf 138553901154406) (lf 31339772813353) (lf 31339772813353)) (lf 7315529805) (lf 128108608430249)) (node (node (lf 99517413531813) (lf 12080701492) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311901) (lf 4280059004650550607892) (lf 9298240007368016167084))))) (node (node (node (node (node (lf 548899) (lf 1957999) (lf 548899) (lf 548899)) (node (lf 8412490009117514285188) (lf 12885426183) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557187765) (lf 121510599237781)) (node (node (lf 927837191354318982) (lf 8389566565) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 116558433779736) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744801) (lf 68725987057755)) (node (node (lf 7895918115861830975622) (lf 141304157634752) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607919) (lf 109964048269376) (lf 132504104607919) (lf 132504104607919)) (lf 127008023044291) (lf 59930162274341)) (node (node (lf 14832345237) (lf 3178833) (lf 14832345237) (lf 14832345237)) (node (lf 35737953542185) (lf 138554572243056) (lf 35737953542185) (lf 35737953542185)) (lf 13758980293) (lf 136904835899561))) (node (node (node (lf 565253) (lf 132507192090799) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 15704342535) (lf 127004935774371) (lf 127004935774371)) (lf 7084401006900703232156) (lf 122610110881991)) (node (node (lf 5570224147) (lf 16712016089) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 117659019165736) (lf 7315267629) (lf 7315267629)) (lf 6644392003) (lf 139103053766861)) (node (node (lf 101715094462601) (lf 3195149) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840803) (lf 126457259802696) (lf 3959840803) (lf 3959840803)) (lf 3837319124235667931144) (lf 1892455)) (node (node (lf 12819095707) (lf 1089553) (lf 12819095707) (lf 12819095707)) (lf 106115288703145) (lf 6375989319) (lf 131407546245323))) (node (node (node (lf 79791760533807327459983364) (lf 141303419363565) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128487) (lf 12482723857) (lf 57727649128487) (lf 57727649128487)) (lf 4228341815) (lf 53332287234073)) (node (node (lf 99516071190675) (lf 8255266875) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 12080382004) (lf 4228259887) (lf 4228259887)) (lf 125907571876035) (lf 6510338079)) (node (node (lf 10404369013426501156891) (lf 3227927) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103915996881045) (lf 125358687682646) (lf 103915996881045) (lf 103915996881045)) (lf 8560262142083443769540) (lf 128108608413863)) (node (node (lf 725166411895472272) (lf 14227767301) (lf 725166411895472272) (lf 725166411895472272)) (lf 4501284810151336230954) (lf 53331750395977) (lf 68726792478765))) (node (node (node (lf 1679533) (lf 9445818464107210014896) (lf 1679533) (lf 1679533)) (node (lf 97318121808009) (lf 15435874321) (lf 97318121808009) (lf 97318121808009)) (lf 864796144030826654) (lf 1794139)) (node (node (lf 47830836387863) (lf 140754468700348) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 128655075131446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56629748359235) (lf 436900847076180000)) (node (node (lf 2214830107) (lf 3162419) (lf 2214830107) (lf 2214830107)) (node (lf 12819308727) (lf 16107044960) (lf 12819308727) (lf 12819308727)) (lf 129207314784459) (lf 62129453998121)) (node (node (lf 29140078370853) (lf 2031621) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026781) (lf 5704933395) (lf 130307900350637)))) (node (node (node (node (lf 1597573) (lf 62129856897103) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 14227767303) (lf 1368103) (lf 1368103)) (lf 103916399665325) (lf 120960776315028)) (node (node (lf 401425) (lf 7852564533) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 125354526933016) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728433) (lf 68725718605853)) (node (node (lf 18143619768341) (lf 3187075) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607913) (lf 12885688384) (lf 132504104607913) (lf 132504104607913)) (lf 8486466157489772093574) (lf 4280113054993776934948)) (node (node (lf 2214846487) (lf 3318163) (lf 2214846487) (lf 2214846487)) (lf 11511025036863824265240) (lf 14832771277) (lf 132506789159081))) (node (node (node (lf 1613957) (lf 131407411994799) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 2031623) (lf 100617059360931) (lf 100617059360931)) (lf 9298010295745849426076) (lf 14967038103)) (node (node (lf 10403111059) (lf 141303956185273) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 126455112319016) (lf 11611234469) (lf 11611234469)) (lf 111063963566275) (lf 1135028616763703500)) (node (node (lf 101715094446217) (lf 3326221) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538930286643) (lf 138551887888456) (lf 33538930286643) (lf 33538930286643)) (lf 119310502125765) (lf 61029808365639)) (node (node (lf 14966841503) (lf 11274616837) (lf 14966841503) (lf 14966841503)) (lf 136901614280873) (lf 14966989007) (lf 130857723322570))) (node (node (node (lf 7379382255801213173892) (lf 132507192074417) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174995301750325284) (lf 13422362641) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 4228309023) (lf 136903762043081)) (node (node (lf 117110136283283) (lf 68726792364093) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 131953475846196) (lf 7449468967) (lf 7449468967)) (lf 117111747322053) (lf 6376054863)) (node (node (lf 102814874558611) (lf 3178785) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366241058964) (lf 16644751446) (lf 103366241058964) (lf 103366241058964)) (lf 8560262142083443769480) (lf 15503777959)) (node (node (lf 1335331) (lf 14630469637) (lf 1335331) (lf 1335331)) (lf 105016045559979) (lf 101553901283135817486237712) (lf 68727060930637))) (node (node (node (lf 647185) (lf 9445818463007429755056) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 16107044881) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 292768064666533936) (lf 122610379350219)) (node (node (lf 47832447049751) (lf 7449862207) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416605737) (lf 105565599039546) (lf 35737416605737) (lf 35737416605737)) (lf 56630687883331) (lf 6913040483)) (node (node (lf 4093911069) (lf 3277117) (lf 4093911069) (lf 4093911069)) (node (lf 105015642742935) (lf 128658162139236) (lf 105015642742935) (lf 105015642742935)) (lf 129207314768067) (lf 128108608659657)) (node (node (lf 88255274378863047984037892) (lf 1187847) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860085) (lf 6107586627) (lf 132507057823949)))) (node (node (node (node (lf 1335443) (lf 7449960551) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 14630469639) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021021) (lf 1761367)) (node (node (lf 1450129) (lf 2039991) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 16644243480) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595545776) (lf 68725987057741)) (node (node (lf 3246879172297385738248) (lf 3326211) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 8855301943827497287824) (lf 131954281152576) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 48933166964805) (lf 130307766132901)) (node (node (lf 4228112407) (lf 3342701) (lf 4228112407) (lf 4228112407)) (lf 101717107974297) (lf 15906611405) (lf 8855486620552901755048))) (node (node (node (lf 581639) (lf 1080995317645164718) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 10200743953) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356244527) (lf 53332287348821)) (node (node (lf 46732801122323) (lf 1024123) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 138549740404776) (lf 12685025453) (lf 12685025453)) (lf 55531042021443) (lf 1135028616360984732)) (node (node (lf 7969714099905612644488) (lf 3260687) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4279914871868140961828) (lf 125358553464916) (lf 4279914871868140961828) (lf 4279914871868140961828)) (lf 128107668906183) (lf 495453140528414758)) (node (node (lf 53330676293663) (lf 12214255621) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184537) (lf 16040714443) (lf 130857655943338))) (node (node (node (lf 630801) (lf 141303419347153) (lf 630801) (lf 630801)) (node (lf 97318121824421) (lf 14362001425) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405471) (lf 119311307448473)) (node (node (lf 117110136348821) (lf 563017030879117372) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 105565330604086) (lf 12819243183) (lf 12819243183)) (lf 7822338331541218279556) (lf 122610177982670)) (node (node (lf 120407194820755) (lf 3162407) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638441930775) (lf 126458467762266) (lf 34638441930775) (lf 34638441930775)) (lf 58829979639883) (lf 57731273498697)) (node (node (lf 3615787041520735256611) (lf 15301640197) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 104466222637226) (lf 132505178579145) (lf 110016824868412175078228012))) (node (node (node (lf 1433745) (lf 958515) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 16912449553) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 292766964886405152) (lf 122060556427466)) (node (node (lf 100615582834835) (lf 67077592039486) (lf 100615582834835) (lf 100615582834835)) (node (lf 91882494582086001678942224) (lf 119859250413626) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 113812943986883) (lf 7181492323)) (node (node (lf 10805813403) (lf 3178821) (lf 10805813403) (lf 10805813403)) (node (lf 855785096552431766) (lf 128658296356966) (lf 855785096552431766) (lf 855785096552431766)) (lf 1053962173263995074) (lf 132506789404841)) (node (node (lf 99517413499043) (lf 11274616839) (lf 99517413499043) (lf 99517413499043)) (lf 35738221977629) (lf 51132995510293) (lf 139104127590605)))) (node (node (node (node (lf 1089541) (lf 7449927727) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 15301640199) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139101174472877) (lf 423386749323591702)) (node (node (lf 1812111379) (lf 136354878636214) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064422562) (lf 102265856147496) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602263833815416992) (lf 105180088500219139439820828)) (node (node (lf 84122774184073) (lf 3227913) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187603) (lf 117661166649416) (lf 3557187603) (lf 3557187603)) (lf 57729796874309) (lf 129757943210148)) (node (node (lf 10805829783) (lf 3187075) (lf 10805829783) (lf 10805829783)) (lf 136902151184567) (lf 6376005711) (lf 1925227))) (node (node (node (lf 1630343) (lf 508967238281003056) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 12080021521) (lf 1384489) (lf 1384489)) (lf 35738356211743) (lf 53332287348761)) (node (node (lf 46732801187861) (lf 1007723) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 109963242962996) (lf 15906349229) (lf 15906349229)) (lf 55531042086981) (lf 53332690001999)) (node (node (lf 7969822190145161560200) (lf 3227925) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4279914871868140847124) (lf 16644735060) (lf 4279914871868140847124) (lf 4279914871868140847124)) (lf 114912455598217) (lf 16040927463)) (node (node (lf 87045020344130017658339344) (lf 12885426181) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9150449853405433594008) (lf 8781650092566125297862) (lf 68726792478821))) (node (node (node (lf 1679505) (lf 141303419314353) (lf 1679505) (lf 1679505)) (node (lf 97318121824393) (lf 786449) (lf 97318121824393) (lf 97318121824393)) (lf 105015911309471) (lf 977398781112287384)) (node (node (lf 1237015) (lf 141304224522429) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 119858981978166) (lf 16040452267) (lf 16040452267)) (lf 8412670172896167501956) (lf 53332690051161)) (node (node (lf 981871590655615122) (lf 3309867) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 252231819058266134) (lf 138553095848026) (lf 252231819058266134) (lf 252231819058266134)) (lf 120410416455883) (lf 57731273269289)) (node (node (lf 93469629776035) (lf 15704342533) (lf 93469629776035) (lf 93469629776035)) (lf 104466155389082) (lf 1080978823225868432) (lf 132507057873101))) (node (node (node (lf 1695879) (lf 811091) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 100065759117336) (lf 58827831894059) (lf 58827831894059)) (lf 106115691389105) (lf 120960977551514)) (node (node (lf 118209782161559) (lf 141304224751809) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783085) (lf 128655343566906) (lf 106114751783085) (lf 106114751783085)) (lf 127007486189767) (lf 7181459491)) (node (node (lf 10805813397) (lf 3211591) (lf 10805813397) (lf 10805813397)) (node (lf 31339772813337) (lf 131957099724906) (lf 31339772813337) (lf 31339772813337)) (lf 6241755205) (lf 136905372803301)) (node (node (lf 125905692598437) (lf 12214255623) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810925) (lf 4280040988602572242964) (lf 8855504637150434525356))))))
set_option maxRecDepth 524288 in
private def p2472616 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x88c13a4c49918623d2619c7b90e39309640388f09843111c6394c0d857601a24b9c44111e51c4e4b989ab134a007c4f38713184a303444b89b7118622dc46088bf137627ac4e789df184226cc1bd89bf081a239c47286a917613096389887d10e2279c4b989ab004a008c60688c3116e22fc4dd89eb13be3094610c9a5003e0ec420988e711ca0d2c0c38bb0981b1c4c4f38c21137e274c44b8895112626dc4e589db116e110436089eb11fa278c40688f88e271c4c4f38897112a26dc4e5835719651c4e4f3897313561c4c4d98c49186621dc448888f138e275c32c8c9b116a225c44987850f0e26dc4ed89c3181a26ba64dc97313560e941db83b9136e26fc4d7889313b6321e10c8c8588820d6a624c9e70e2626cc624888b13d623fc4e989bf112a32b44e54c4993ce30ce643871318653036012802104321d7c128471392e626ac6428713196a326c6068c49196e274a65cc44118e5303643983b1116a225c4498c0d0ea626dc4ed89c7111a275c3c38785135e270c10c84ed0e71326e1d88635116a30344e38639193532d63898c8512e626ac65a8659138e274c44489eb11fe32de4df8cad8d8232b447a4cb593a63214389897313560ec44498c0d13b6271c360888913d623f464489e2989325cc4d58659138e31244e94713990a25cc4d58713190a274c4b989ab076218d431b8c0d138d32ce63989d28e270ec46598c0d0e2532ce32c87129963110447a4c0d934a007c06a8c0d069632be15d834c995b11046434c9b911a270c3c289d692e7326c4f3445180e6114449b899912e532ae1008ca98f061c7a653c6c9194b10ec47a4ca38fea108c4724ca189da1cd264fc2010f061f6c38f45a18b3e1682617c3a7185d319e013802318cd3276203834892770e9c1878494923301cc48c893a993732140748c8699330fbc1e44c978bd21aec3354c95886631ca608c88b1821324e21988f49893009c01185fb004a008c341869313d6239c1f0841d1891324620988e8991f1fbc0344c8d883a239a645c81d11e1322640688f0990f225c4db4c85912a272a641c6c111f1308e013802518453206269871c98ff1fcc4374c7d8fe631a263dc80d18f31bbc39a4c7789da31d637787388e27310c4e3470d8e1a21cc3894c738d8223d2638c81f11e531be170808698db138439a45a18b4223c2635c6b911e131a63fa806898cf1a4c2fd4c33986626ca632c80d11e5318e269872098c3205c39e4c5f899e183262ec32106b5252e4cf894a98b71ae447a4c598046008408d4c57835e119a301c8f50b5223ca2fdc5fb10ea180a62ac40d07b1314e2ae84ae98a30f8419a4c4f902623c2626c30f0939312e20983d898930cd44d94c47868e1c8a622c6c911e9310e0138023187d310626a8068987f17842ff4c3d87d2235261dc6d30ada1a0261cc4c90c1930de3fc8068986b1aac4714c33804a008c18c833a98631af447a4c2f861e127a616c56f0d0130ae1da830f04ed30a620f8068984323fc6104c27804a008c19d4c25867626ca611c6ef0e1d308645b89ea92b326744ac433f91220cea19ac33510ee0cfa60fc781183b134c2a84c1b8fc6239260cc4f10c3a16a439a4c1789c2187260ac41d093d304e20e88e498230c6c1f78336981f0c641be833a981b183c308834b0312302e2c980689813223425e870e980f1bbc3854c05883201a2601c5e311092fbe2c48bee98031c8438f85950fe201a25ffc7210e3e165426b4bf98b762fe25fec2950f6d2fee3df8ba897f30b940434ba991162ea25fbc58b056601a25fac80916c52fce2c5867e97e3086439b4bef8b16238a5f6c28507b52f1e5e388bf16c92fae3dd870897d303bc0768be7843608745d0cba100112f2e1ea8680979302cc2fe4bc7916e2dac5e48bcb05260a541468a61143a27544608bc716a615bc2b68567003a021c034815b0d522f8a5f2c0b306752f8e1ec8be1835e19ea5efc15b0cf52f7622b83d897b703a41ae4bd984320d6a5ebc0e90c3d2f265e58293051a298450e89d5179222dc4608b6b16a605640a98087176201a43d786a70b7a19da5e9c5970f5d2f265e5828d179229844ea867f116e2dac5e986a900d12f56391871d0f0e08125dbc00903da2eda5e9c6a70cfd2f463538068979f105c5d84bcb979629844ea88b716d62f3c1ee8bc7916e2dac20b8bc6979f1ed45d8841707b92f2e53089d5179605ec45b8bc716d62ec43da4bcd8f621edc15f858b00d12f2e53089d5179a056c0a78b5307ae22ec5e58b6b17621ec25e6c9d5143a29841eb81a717961ec43db858b179a00745e481530ada01a404382bd05c2077a5e6c56f17912f2e0d38a61143a275417280870b6e1ed445b88c116d62d4c0a98bb0979323045a94bc794c2275445b88c116d62d4c20a856700d12f164998bc380b2244e48989269783202439b4bbf921e02dc486c90d00112ef62b787b4977702fc5dcc009176f0164486899f12492ed615983d69767187427084ae97631fac3f48068975f101c1ec4bad888e23ca5d5c7c917530fe44694ba7897a2c8a5d2c4f7174715a42574ba180e624444d08932973f24cc0394b9d864222125cdc4ab0f5d2e661d0813c972f033c3084b9583e60d325c9c0d50c212e461008720971f2dcc5bd875517092e3659f8b4f0c6e2da25c5c02b015a05e40ae807500d1) (ReplayFast.packedGroup 6 0x22dc53288870132025c70d8da310d1386e40388b714ca221c04c80971b4622844354c1d85e62112088c89314d220344498a691c22387452884ed0d06356c5308e1b0c2e30740884e1d9c22224c5348a791ab6386c70e8617183a385c53286ef0f9238846e084b10e1138864498a690dde38446ad8e1b0c2e1cd460eca690ea61d6c1d2cde514a104464f78095012602244d2873b0e6a21fc37c86ef14ca3074528863d0b9635bc08886210d7e28e406f8be9074a04f26e0c099012613842768dc09c3f1d543844e1d90e6221c5328c1d14a237ae2768dea9c37356c708889314d2195452884ed0eb6386c43f880d0e69386e4498a691ab61954528875b1c2213b453085cb0cb228e431a8683022314a431081110dd9386638e85e10c6e355a70bc6551839385644488d09c271b0469c43a5874a2912708cd7f14b1383e0de84709c1b230c5d64e0b8b96190c25e85229c131efc4684e07916e3682702c6ef0eb2362a701c8bf11e537fe1f18d6a9bef0ecc24a4df5901229b2699cd3314e9379604c809313e201e42a78551098a14426c3c099012e201c40b886b0fba29b26afc099012e01dc03c8d871abe21ba6acc7530f1a3562699cdf51bee37946ff8a609a1f025c04a84331a1e34cc24e4e018132025c403886b1b0a1f74534881714d937fe52e8a651bfe38045264d0f812e02546874e01982a290444788c1112e22544498a4514b229a418c85e91ac137fe52e86bd118223d46fec4411a2d37ee1798d109bef37dc6914df98eaa31ea6fbcdf514c223fc6fb8a4c9abb201c6ae4df794ba230465c8d169adf18f46b74df580b6017c35a4de580b6017c6f286b49be7201c4794deb8eb61cd260ec785183937966f28a749b0711046c14c1d8132024c60e4ddf901a377a6f2cde51bd629b46f18a7114ba225452c8df18d9234e26accd590e6d37be2768ded8b96148a6f5c07700ba26a403c805f0fc61ec43d78571003612ac14b871d17aa104c6f4c8a111c9379e44988369bcb201c52e8ddf14c1378e3f68099012e23f46f0c77f10dd377e35e8ddd918223c26edc6bd11e1376610087710e41375e21d88f29bab22346a24c15812e02541d58c149ba71bc43854dd18ee21c726e7c35d17d20d6a49ac93500e5373621988fa9b971dac38e4dc98bd2187a6e3c81711e1371622388f49b8717a435d861e9a4b00640ad8d249b8315245284cdf9172337a6dfc09501260ec432c8da89b7b07843854dbb917623526dcc8bb11a133a645e8ce8987b22f461e4db783d609426dac21906bd36ce6bf8db180f201d436e4daf808609426d2c8b70132025c6d24dad8f9223426d5c8370f5d36a606a813e9b4f22dc04b8095192612726d2c86f1b471ee44684da187f2367e44588d49b3b240c6cdcd771499366604a809301fe0e9409e4d979012365637b87349b270c6419b4d91819e0d3a236c46d0dcd363e1de80d50785363644781eb180d34366868a4c9b1707ac3874d0d812e025447c88f10866230c6864d8991e223e4461843307b229226c3c099012e21b446d88689b0b026404b88fd0ee621b26c1c89d148934e645f8d3898db31b42a44d81917e23c26bfc89514e935f63dc87089af7026404985010ef2193c2a74d798c8a35de0de86e69aeb02f419d4d738ea61e143c88a65147a1bbc5f84d718c8635be2e586e49adb0c644424d6b911a35a60f583369acf0bcc2374d65897a1c326b1c1eb0e19358637788849abf1f7441c4d5d90161ebc5364d5b80be016c35b4d59843228f26abc4b10bf135562f08ce49aa707ac19d4d518c7234b26a7c2f304a5339e448863719cd35362f0861e9a9318ec6a44d4b816634b26a4c89119cd351e179883e9a8b12f42fc4d43900e21a26a0c3e1066d34fe3df870a9a7b17842fc4d3b8d0634b269cc80b11e134de35186769a6b1bc43dd870a9a670e7c5224d31948a32e45264d2f8d262342696c5e10bf934ae1908d298bc22212693c6830bf934962b986809a47225452c4d21887631ca68fc8170e6934764498a689a371b044784d05910e341268cc5e10d2617f268bc8971489345604b809500ee01d424e8d13912e11a2688c5cb1089343e21984471a1b126c2068a489a17205c39b4d0591723412684c4bb0e11341e2f5890c9a0b1efc4694d038bca179c5dc4d0191fa238a488c9a112212f165e2807299ff03a41af4cfd8b9620f267dc31906b933e645f8cf7902e25ca67ac0b9067133ce05e8c3e99e30f8c2384cef8d0a17e2492c92500b133b60f58c0899d70f8446a4ce987de2352673c5e1121f02f42fe490d921e2432672c4ed0c39338e1fc88d499c302f419c4cdf8f7a23424cdc4bd0e11208603988211272263c4cd4cdd8de2336e3df87089307267c4c1442b8956161c26e44298856018c2144c359202336461487f31869336647388e50d5a31f266bc6ef0de22dec4118b8099ab22dc46a4cd3873608b413b4c29884230a2668c5910b1a1c72667cbef0ae133362c984d69997164c26e4cc9968e1d545a44cc3997e1fdc3fc8cc2998f1d4c016802f138a1d9439089d8998b32fc3fa87f319872f440348cc18842239a65fc8e311ca107c5e84cbd997a2c9c3b28aae997b1d5c3ac8aa29977067c0d5849a97a31aa45e84cb78b6e16ac4364cb5883a0d2a634c1830b2e31a2659c30f092d32b617182769937)) (q (ReplayFast.packedGroup 6 0x36a06ec02b01b90c4e04b83128623025c1884317812e0c5a0e5c0950395013601c804c839b02540e6404f8072013a0e3c095038d2fe601f8bf8820b00ec08241078076041a084c03b021108ee01e823a846b00f411a410b8076042a26bc02f09ad0c5604b8314841b00b410641c9812a072211cc03d047108f601e823c846f00f411b44dd805e137226cc02f09b1137e01784de841700b41054207805a081a104c02d0411081601682049d0b02547424eaf80563aba6fec5871bf910ae017842a9e2f07cc0fe82989e2b0ab418a4f138fca1c7a788c1bd071211c2787c1890d6e019c2184c7b98f62cfa77ec9011df93c36025813c9e1722dc64a4f098ada19da783c56d0f693c062e8854898f731ec52a843313920ed444a8b311e020c3c4818efd16822cd4782c8b718e53c067808b349e0710cc4794f01967a31ec21988931672203444a8c8316613afe2768ebe9dff1f744724efd881a31a424f4efb838a127a77cc5bd0b5e21b277bc8670b6221ba77ac80d19f93bce2b6882d0f5d3bc65eb8a869ddf15b42df4ee188663a1e45b88f298f73a1c58e8ee118f61d4c52a89c90eb61d5c59e8b3f166e0c3c1da8903092e102c20480690ffa33444374eed809604fa775c6c911e13b267648b349dd31eac33f4ee783fe1c7a764ce21166124ce0bb8498924f22dc766881900e624cc4d089271d921f1c3e280589dcb13443924ee38fca1ebc2c3871c9dc32ce44498b3e9dbf05f41ec4edd83520f62634c8e518d2239a76dc7df0fc201a276cc7b9107d3b5e14683d6926324c40394ed58ac21eba769c2b3053131ee63d8b3e9da3164c3914d9589da3652767c1b30dd93b3634c8ecb88022352764c8d311a210041ff869700b13b1e16882cf06b53b162278ec38d8e23d205cc0b908020ce2760c1db07ad24b602c898f12593afe3648eb98bd21872754c8b91d4f1ef44694e978d0e2cca63dca5513920ed444a8ea91d722d0463d8ea7167a0c3c24b840b081201a41878b311d7a201c74b4ebd90ce16444364ea7912a2cc44e48a55076a3aa475c8b4111263a9c59c4ebb8346127263dc89516623a1c58e87870ef61e3459b8b39167a13b463d4ea1863203a47504eb9881a2394473849709320ae42cb818300d13ac635e8d389d271f2441e4e8d916e234a743ce87076a2cfa488c9110011244e17a80591226258a4bdc99d12f53a2e14983d69d0f3a347588eb91d0e0c3c59e8b3f14aa224c59c8e9316693a1e7438eb90f123ac452a89c9092e1274205840900d2134438e87211d0a071c3f281f507be020414c4e879d0e2cfa4bcc989134225e2743ceb91d623a1c7468a1114aa2724449879116722cd4745830f167a3a4e4068e211682103474984989d17125c24e84070816102474281c707be02047568e8b04e13ae67588eb5167d3ade20688e49d6b1e44759c65b11693ac67548b3e9d5f02b40bc80dc9d5b076c1054eab809604d2754ce8d1126240c47f8b39167a2d04753cea316693a960ee83d69d4720347104ea186fe0d7a74fc04b0cb604f274ec8bb0d0e234274dc0e9150d3a6615783d69d2f388459a4e9584361bec39b4e939d0a0f62748c29507ad3a3e20384989d1b3a2459f4e8b83ba08f2744c89516613a1e44b8b3e9d0b06740bb81c69d0715ac2574e818bd22cca73fc201193939f6268871c991f0f7c1eb817b17991ff63f88c8e8ff71fec03387fc9cf71bbc40687369cf31d8c6a34e778642111c1e44e75975a23cc739c43b15ad39c603280630ffd39be35188e71cdb19ec33b82bf02f62fbc034446390ea399a230c46301021182735c44f1cd31b4447a4e6781d219043104e6595562d9c57c82f3087611ba731c5090b5a16ec4344e6185be0a6272fc6ad0d5601a272ec6bf0dd6167430e4e5b80ca019c2134e598b9620243ad8e578f7a20f272ac6371a79394e1a68349030a036a728c6f71109393e57f83e916292ffe5ff802f0e4139362c885d893371bbc4cd4e4b8dee1cda724c1f50e3d391e44685f89c8b0c845ec4e438086149a637c03d18dd390646488849c7f00ac01786109c7b190c2f18d449c771dfc3924e39856e109a71bc31b06322b5271ac891111e2cda719c64b0c1d38c62f488849c5f1bbc3788b769c5b05ec33f4e2783d61c2a498c99f1261384618d88849bfb12ac2b94da78056061463e4da589da367635d861c9b3702cc08b4d89805600bc3094d5f822229d26adc07301e224dc4cc89489a1b0c6c19b43a584321cea088ce111126044453083a51ab601dc03c88371a1a237c46d889314d20e94538880d1a66298470886c11b1219cc3d74d0d912629a41d28a71101a04445308e110d823434708889314d229841d286c114e220346fe88f89ab729c45348a6d101222fc68d48b391fe305452043a59a6604443518a5511fa38445308637112629a46af86c10f1635545284111822229c46ad8a6114f238444498a690d060e9431a86591472367445988ad0d82369c6cd4d9d94f21b046ce8099012e21bc6d28e27110e2992715c31917b50e960888a710d0638444498d5b14c20e943bf8a6914f2026404b8e2710d238a64038e209c4f1f6c5368e1b902e38821d2ca790c2e29941d28a690dde389452884ed1c361cd2712c78b1bc9388e45c8e089c4322dc68d4e1d916e23421d2ca690ea61d5c1d24e1b900e) (ReplayFast.packedGroup 6 0x28c418d8b0f1f1a2d947d3c6f111093e367d186ad0d56063e5d88c2911c902960528433031d29765b08b470d762d5227aca5d002a0044009896680131304004897c831f3e047c288f482cf3e0447a40a59f1a3e0427a8af515e62be431b8af70bc63e143428a471406187430f86e50dce23d4478859d031e0b44495894d0cd6063c0528167028513d64618f8109ea3e927cbc6ef0dea3e5a7d2cdc51f43225c55c44f59f0213d47d04fa391c6239c2108bb09f4337147cfc89715b513d67c084f51f39251e4a389349f3b37147cac89715c513d67c08f9509ea37147c5c897153913d67c084f51f163e6e44b8dc515b93e2e31b8f9a89eb3e047c584f51f373714708c89715c113d62f186850c3a187c37287130b3a178c70886f50de61bbc01b85f91a5a12f405b84f49c23178c7084f99837e245c4a94f97806e168c27ac4f5001226027c5c1eb14ae284c5a28a310d0a2c2c6e288f515ba112c224839f1f153e567c08f939b8a3e4644b8ade9f1f1a4425f85f89f1b2e347c08f85167e2da455a8b7316ba2b445818a3116320c6c0f58a73145e3d847c68379073a35d454b494f929e06fa7c6ca310d0a07ac47a844b08923e2e7c5838b0bc61a1437286e70b4224ac4a981bf02ce19aa7c5c6e7036612647c4c3e11a193e1e7c28e7294630f8c5184f859186230457b4f83918639ca7c0cf7f16a61b245a24f7f8d7a1b045a14f7d850e1eca7bdcb690d0e2d727bcc5af0b72153a7bbc43507d211ba7bacaa10ec62c5a7b9c295191d17162e485c517893dc629d854110d13dbe06b841b06953db607486229ed72b9c3df8ae29ed3068c0e34f678ffa01a47b2c4d50e453d8e16f82e303bd3d865758dc516053d7e14a8edb0f613d7676d87ae9eb702142da87b7144a0a5a7acc8bd11722bfa7abc5b90b6a12ba7aac1ad02113d4e57f8dc515cd3d2e2d785dc9a171bdc6854e739ce63d2a7a8c43b088e2b5a739c8f51b8a39ca7a7cdc515d234e45734f4d8352057266dce2f19b53d2e5778cb115a93d264d089911e8f1bc43844f359e6a2dfc3df8b709e8b16f441b8f4381021b7236cc02d00560d3236bc6d901061b5a7a0c07f00f61b7279fc84b10a61eba79ec1ad020d3cee5b48a970c8e2cb25facbf516c93ce63b18b72809f024c0274f379e6e2a741c18a7a9e6f0e341c08a7e9e6b1ef43e48b6e9e6727a453a8068942b3cc450a8f3311a136e630881870c1936ce6d986a11b713cce46983ef158e1a1c5624f31917622f457b4f2f86260ae4796c2ad0f613cae25584c91e45315600b8c549e532da45a7863f152d3c9e032815c9e471ebc51288049e2b1c8c510c1db14413ab60f58c109b7319bc3528a2500d131560678a35869a0d2c15d8206942b28546dc8af694630c6c1c38d68945b10d41c0846e945315bc2574a258f5e0acc3db4a21855e081250ec321086a0e045ec4a19973613542b887ae942b2be43438af6942318fc5eb41e983d2301a4cdc88d1335282631b8f22940b18e46aa401d93ca0072500c9cd141127f64e48a0493f3270450049f5937227f24f6c9ed13f127c64ea89f493a327a44f849a193c226824cfc9c5133d26764da899c933326b44cc499393ba264a4c8c9d91321263e4d8898e92eb26f44ba496793a2259a506c45318a925764d4895c807300a401c4087805a3ab2028c2d31e29013e0148050809b00a402640498052013a018c08b006101160458044808f022c02440318062011a022c031008901260188048802b005404340138026021a008c011010d0076516801c9413285400e4a0594220072500ca09003927f6500801c93f328d400e49f5943a00724f8ca3100392686514801c933f283400e499d93fa00724ccc9f50039264e512801c9323288400e498f93f200724baca050039259e50c801c92bb27c400e407d80fa007203dc07b003900fe01f801c807b00f400e40398072007203fc07f003900ee01d801c80b325d402c400992ea0022491c975124501ce4c780729243263c490492b933224aa48bc999122d255e4cc8990922b267448a4947933a251a49fc99d127d247e4ce891e928726844c9493d934224f2195c99f065524e64cf895c926f267c4ab492f933e250a195c967065501ce49c8072925724dc0394059925e0162494c92900b1245e49580588013245c0044915922a0022792c59700d1266e3ab899a9e47222468c4be980662fa25f3c03517cd31a604a8c689cc700fc7314cc5920233125d5c88717552fee45c8bfa8173222c05c4f2191163b32712c6551c493c7e4618c2098c31bdc6304eb587723ad273dc7551cf53a7e1dc8e9e9e3b222c6744d8d8eb23632079c03301e50be604782f885ef023c17b42fb811e0bea0dfc08d037d030601180c08187008c06142f5811e0bd20f7c02503dd03c601980f0844300d4110421f806a087a279c03709e513d601b84f48983009c26045cd81221732023c021008d011601080448b9f02442e74049804201225d4c8b717513ab61578eac9e3723fc75b4f198756327278ac0971e2939fe1d38e7e982b23fc60a4e4d813239326ccc6531b3133360178ccc999700bc66545dd81321772288c03f0a21142601f85088a1b00fc286450f807e143a285c03f0a15136e01784da80a300e402845df8132177a2ecc0990bb1176e04c85da81b300ac06c40db8056))) (q (q (ReplayFast.packedGroup 6 0x10ec58c49dd8b421b924d8c9b113ba0df41c3838b13c227943608d992042406480d8ff1197d279671d89b113ca0df480d901f1fe2380280fc8e511c6107c817501b86fa07ac80c49e587160df44f288f10d82366480c81eb1fe1405e4708bd10572125a6ccca451472366452c4ff18f72409480d870b0de240b45d88fd293cb2394471841f02222f44005800d001e225468d8a0093c3225c56b49dd9362409c4ee89e513c21b048118d23204240946628bb1206e202c44a8b4a93c3278471dcd0f11e9278671d89e09f1306cc3734e3b91ea10cc6e2902a93cb409c1e2901f136227744f08d0d07c20f8c80b88e693c33e2447249dd83c207ac4f08e0111ca238c20f811117a200bc4ec87251c761db44f2880d13b927860f583c520661ae480f89e11fe1407e02d805d0222109c47349e193c2407c3fc8bd11cd9407e4f08e6d0d5231f48144ff183d607841e288e511c61aa4213901f16223fc438f5035901a2c4a80fc8ef0d82239415b83e103d6201c80f90351ace40de44a8b4ca06b1dfc4335033878a40c644b8e729fe32c447f8877f101a2c5a700c9e12062299470087e314e2202c53649e193b21f8c3f689e110162792818d02519863314814cbb116e2202c5b7502791e21b0481488f31c1a10cc8138d0f204640ae18d8d0d06760f8405e88e72056125c15c902f97a240b644b89b8a0570edc1cf8a7ea05326c40f588f31c1a409c6879019912e4062813c8971ce940963548cc0a0472394471841f02222f44810c8951399407e44a8b46a03b0fac0f38d0ca0371d8c3ac901b198a224c4ee501b91262de280ccae31372330a80bc7b90d5227045e88bb118fa1fe458a8b1716221bc40f587630e1526c64d890158d82404e44a8aa69fd30a2c3d849b191e23fa44d88a3d198a2acc405818f1561404618d83ed1f5b02fc19c4b8b918602947d68b8b1711403e00a8011007940363ed8e6e9f6f1f9c3914fb3808614aa737c76b0e3d2e2e59f86a31b123ecc5c5838714ea2c647db8cc3198a2dcc5c281eb1e7234d25c5cfb30d46239c47182bf07c236241e2900f0d7239bc33d867700be01e45c5900d0c2629943f18dfca01f3ecc35188e707c2238c6c488f508762c64806900f19861f8c3f68a6d1a7229c2807c6a31b1229947c68cc516de34e45b8500d83d63432800cd3917093ece3518d89147a39b435c88f508762a847c68cc51f662ac27d6c0a520023eb4805c6c1112a2d42804c89516a2401e78f8fa8a003400455290070d823a22736c8e71cda238a803c9c914aa401c59b8cc3194a2c22803c9c914aa07ac5188b09198a2cf43b18d351676063e7d186a70d52063a802cbb111c940061e28e2d112a4002716c6a311ce238c15f8d891cde38b43f187f700d205ec0c2867f0c26400e2da8dfca0031a8c47388e3057e0f1402d8a59084e343c6394e2d8d46239c47182bf1b1239bc716818500d22fbc33f80ad1e9938b615f86a31b12183c30986550b2a136403484ab1c593f5e6a28abe814b02947eb8b689fff202c7064ffd961e28745704ffb8eda1dfc7f3cb63101a2d9a052cfe701493fe634a8691178517d643f85f50e1d3f9e7f38ff49fef20347064d53817a354a7fac8c3078a225444e8f609fe71a142f1890e9fe32c443b68b129fdf172c32386e49fdb03fc09c490f8c8a243a7f5c5f112293fa66528aa09fcf1af444a8b5c9fcb172c405883c9fc7299c5118bc49fc3145c28a86e49fbf1af45ae4fdd8c9a18322e3c5c70dc93f6e390871d057a08127ecccd10bb13f5e44a80a49f3b1af46444ccf8fc6333c72f88e29f3708646854ccf8ff2239415d82b10e461ec43da84cd0b6e333a052c8c31f0202947ce8f9b1b8a2bb47e6c89717113ea644b8aec9f37230c7c08f9b1f523f444618fcd1fab371c5c04fcd91860f147e68b7a9f9f17043724fcd91363d827d4cb5d16d223c47e688071b8e3ea45c04fcd91e2201c7d48b7b0ed63f343428b850ede202c5948d7116fd3f3659d8d3916793ea63f187af11c623945f78fce9f373e044618f9b1f02230c7d48fd11f02230c7e68dc71b8a3f4e44b8ae69fa31f8c47188e50e3a164c7e7c1890d613f367c088c3112637147e5c89715c93ea63c28fc31f513f262f0861c9f873f0c59a863916453f0e31b863d16393ea63b6877f1f522d6c6448b569f531db43bf8fa916ce32245b14fa98bd21e143bf8fa90c3a13b46448b2a9f531db43bf8b391f862de43428d709f3b3e044618f9d1f523eb27e3c77f0e3d3ea67c08fa89f8b0bcc1c3846e9f871db43c28b269f830edc45a4fbf86fa2f627ddc44706b93e765c48f811f393ee626684ae9f3b230c1e288f5087623c47b08b191f6e205c7a9c89b16f502967c088c3014a3e745b940a5878a02947a98b89169e2b444618fb91f762d727dec44b08922f127ddc31b1c613ee655a8a3116321bc47dbc9e914ea3e345c04f539f02230c7a98f9a9f27225c56e4f5391863d4c7c94fad912e37145764fa9912e230c47a8dc511e23eb440b889315c93d4e2f488c31f52230c7a98c731f6b111c7d04fb39a722aca7a9c8c31ea631ca7d8c911128a03c27a9c31b0bd2230c44286ef1ea6224c5be4faf8b9614a27d6c4471ea23eb45734f538de2230c44b83c5088e3e1c7a98fad937229147c64fab812202343754fa996d627545308aab158e) (ReplayFast.packedGroup 6 0x41245cf501f967e1b0436286c717122bac5a7844706fa38347f883e3203e2c62834c7e30e4533d618d83ed19e94126487904906750916122873aa0cf029480b88c311e223d421d8b8920bf2c644808b85101a3d4a49ec091011a1bb22e1c44b08922e7a05cc5c309d214a2052c0b9014a22dc49e905e83d31f540f44fbb86423eea832c43b139d24f649e8fa4a0bf02e456850578cae41527c8c5850bb1273e1f48e0e931b290400880150026267249ed03d158d02e605c80a5139e24f41be898d127a0df405c80a520ae1afc7c85057814a02e482b4e978d263a5a82bcf7b1e3924f605c80a5127a273e55586bf155124f605c80a5127a415c5b489cf166a0c6c1f78339016622dc78e86831c66059a4e7cb530d163c7249ec0b9014a22dc82f86bf14b6285c4e7893ca0bf417c35f9064929f3eac4ee86e7126205b44a75065888e3e4282fcb5d0d7f1a1c78e45258b8613a4292419583361afc5cf416b8dde1d6438740b9832a199c05288b701722aac82b816b06fa26320b5ca5f13a60c6c1f78f1d11a6160c80e869f02d60f2282bc447131b2b8444b8b688d3f1a7c48b898c8173029445b80b920ae417c47a50638026263a82fc6c1154e225455a5057916e415c1be904111e9416e00989d0a0831b048209059a02e2baa82bc6671e423974613c8f500030c6c3608001184e413c2e3cf210636171c019835d13fd0006360904d0002413e44a8a5680033c7436383ef203a1a5c790831b0b8e245c000894d028a0f2272eca7311ea279c72e504d913a272a72eca2f0b8d283e5078a53138e24f679088f50b8f1b143638f1d0d2e40745e1904f173d02e622380b9153a225c55a424d8d2e171a053c6230c3a029c07840b9832a029445b80b9049a24f4223838b20ba0de444b8a7f0cb2410445a889315ca1b04223838b14fe1964224844b07de3c7446986830f7218344788a43136e201c493880d15ce2ba43d78b9b0efe1e2c2b384d892a32f0c82f8b9e927b111c7cf424d814a22dc0ca893d0499250640b8b7a927b18d459f844715d6405c5398a2f13ce112422583ef1e3a3c8446986830d2e22745a7863d165a41545b987d517862e7c49ccc8b1ea5093605288b7032a02e4125c8b7088e2bac80b843b0892112c18d83ef1e3a3c8446986830d2e0e2c54b8a73145e279c59f824b0cae2cb4126893d1786415c3d2c1e7067909364a88b9f037e170c375424b871629cc51789e7113a2d3c12581eb0faa0cf45e1891712a22e7c4a081bf018217b472e424b967e29cc51789e716e6416c82a80b30c1a2cb419e84b1049a079c1258bc30a56170c5cf40b989c6111c05c83cb912e290a05cc4470cce1e9482e83ef063602e480e8d0d184e11242258f1d0d2e41341e58c2701721a5c49289310d8a24e40f1905905011e9633387a4a0c3192c32c8a88a0bf1b144ee85a10d2e3e6437547a587de34340f1831b06724074613844908963c7479088d30d2e413449289171272250406080a3110a0f2c3d28280a0bb225c4ff44e386360fbc78e8f210d061a5c19c80b309c618d482dc60f167d416649388f089c729cc18d8c27203a245c4a083ef067202cc5e18ead0892112c59f8a2f16e62e7c362860f0c2612c42698b2d0b86415c05a804320a6138c2925057967e030454b80a3013a193430f8b4ea0ab134c30650539a1a40740f18bb8a0a31334306504d8636407419c8917013e25340a2504583221b9a0cac0a5116e41147da904d11ea0c6c1f7819507914136826904f91e60c6c1f782cb078d41365b48aab1436274c52f904d06fa3842826c60312623c7434d869d203a2492825c0bf067941260f19026a08f179c05b85fca08b029422390391f6a3842821c6cf1915410644a8f92a07f1b0444e8aa6a0732da47dac6931e39277636289dc859f24c41678b9e814b02945638ad11f6a230c81c503d8d822254561503b959e20345655039912a31cc561502d91ce23943fc8bd0859f249425a8910814b02941678b6b11862aac8168b0f08760f8c1c38b69146234345b081e111e63fec38f87e30fda224c5fa8b66a05f205c5b2502d94c227546618b6103d6331465f818f16ce1ee45b287631ba540265b3880b16c90b3e1679008a05710ec4d850299ff2243c813c5e50bce2442811c1dd052d40268048b889717230c63942cf9716029446182cea033247c109803104a126c61f18f10859f26c41678ab493cb1b046a642cf859e0de44d8837d070e2c644f28aeb11ea405e3608d9893cb10cc4f288f114ea27a48128cc5197e2e145d8880b1701279653a89e90d7239b480b8cbe859f26c44f282cf15693cce045808f04a90b3e16784330896111c2248a7513d2406481188f11e66204c6628b849e6740645398a2f12623ccc575502395d629cc51786c512623cce5398a7513d2279c18d9011203a343419d892507c202f42bc8a97073a126424b81c51e660ae465f501f94ea27a444c8cc516f620345c242cfa03223d44798c730d8a1b1c167501b897a1d942fc887f18110b3e5a78a73145e0c6c19d80b7017a251c71d42c985920b3c127501983d627a453a8cc316e527964d889e5163112d62f284b50bf127964d889e50d8e1b14360843b11e638041f18f111fe30c6c19c80b7145e29cc4a3c35d1d8e251c0794e3b913a2baa700caeb1b3322745a749e591ea)) (q (ReplayFast.packedGroup 6 0x3b4a856c2010e3d42ae3b18f469a6b223c69a50a991020cda853c8bd178e2be2852ca61002600444f850a38dea0c744424bb783ca2eda83cc88707fe1f5446945cd8dde1d544068735116e203447885a7214a00dc47990a303361d5437787c9110e41e441e89311232261c4c087090b4e128c2bd84f30d821732852c80d0eaa1bbc3e48887107a145438450a3859a39ea850c3a9193904160d28104a13f066c5cf509d86ba0b341af509b8bd6139431040b5816a0c7c19c4c418c1e18440c48c40980b3dbc60250998f12425e025854c97831bdc5e05095899e283a849c013002a00ea365c6cb191542460f584bd02d5423e26a8dca97cb12c45f2508d8bc619aa845c0ab01b14226186886aa10f203483c5085856e0c4a7f6c39d1fd9420e1c48ce0a10314c425484d8a0ff111c6324d1f8dee347a7d2c6411f4934d60f58d34a0fb230c6e28ae2a0f723c469c880d16ed41e6048808f108530de3fb8c369e673ccc0f58a62a0e700dc0198620a0db24c448d8030a0d7095412882c505f1412e18d83ed2095358e25f87cb1ac52fae3788bea8d131a242fc5061870e2c6281ec7b911d1112605e85fe814b02940008ac720c2112481e890320d53e96276873510fe18724fdc38d20c911268368001118628fc4fd89b3158e2b3c7d286c70d8a11248399077902a23ca224c6c50d8e230c51f89fb13661124839c93120e641d449286970f9e234283ac69907e623527d2c0011f4a4182839c3f120e31f444694fa591863e92087cd4d021e34b2837c25304a20a9417c506d80022b1c0528ad320c223fc81e906ba03a2af2833c38d037a11d2830c00115a1417e37d82130e6d3f7e3f1876f1fbe1ec282ec60d20b312ac826c58709b141264d78612a07f10ec70750158ede3202809c6830c1d3c8627685229da3247c4944cf59da233d2732c5c90b0220f267ac7230e3e212c3c08b9b09ad31662f185f8984f13941f54c1189a6283a5f2c0b30c25283e324860c927307845f246df8c9a183a125c6a30c1d0006052824b00022aac36f8b6b1272240c58788c3070e0fbc46987b9146230445b081e11f8d24e600080a504961b7c5b588c316ce24e4479880b16ca201c1f788c311a61ee43e48b610f623fec7ef4939849600042238e108dbf2aac1e288ff11fa2c3c1f183871cc90006000824b11861b7c49c493d8b0e19fa49ccc7320251b7e1258001088e3e2a000c9390496000436f8fb511863e7c1be8a0e8f4b1c7c391878509ad1b8e1c58ce08dbf111c78e86931f3d000649c824b1186000479086bd0d821e94613838706fa24f22e3c4d30c210fae2f5861c8003092c49c80a500024052165c8951f01000635e890311861b7c1f582cb0b8e0df400045c7918640fc47942cb8d82230c4f18a6f169a0b2c44e837d0b8d0fae3609061088e1b8c1f58f1c8dc727fc44e8a1287d7111c36086990dc61b141f585c28dc7290c44e8a568dbf1af4461838b00023c74223838b0d8a1a5c36f86e318b20f2c82e8cf50b85405612590150149171604885c4a02b230c6e288f11206405481fc80d1f950fae34186970c1e40fc05983eb178540fe82689b69f97224c7e55033912a284a80ac8c31b8a3f1644b8ae89273092c0528939156e40547e2500b827604f40bf81c89f8b23fc80e8aa09273092c05289391f8a2c6c805901d887631227e2d00b12062e1c4618dc511e22bb4406889b16f924e647f88fd12713c8646190329cbb25fc27949399e4224e43608e5d112a2c2a49cc8c3078a23d44788e73087624e2790c8c3162e10ec639903699eb0e2c67a901d1785397621d83e31f891e9644b8f5087d70c6c1f587a492a7195482a4939901a226c58942a392a619da125c2a3049640e459f44e38fb61c72125c2a31e3a2ad415184e306fa2da482c88c311ea2bac1f786830d2e1a6444e8b4f049618d431e8b2d20aa2dcc5398a2f13ce230c46987d5178624e42e1424b85462ad4271837d16d2230c82c88f50be6092a271cb6909c63ed459f44e396d22ad44618f210be6230c2718e5ca02f1c8c7f8ca210f693f7e510871e9ec31dac3f6871e93ef2e043788b7282e318f42e58d6f02e21baa151cb69118602941e282a311ea23c421d8b8920be3d824a9c1a90cfd06fe0df892b12a526be0bc80ad01b10a8e15188c3063602941e286c1156a2e245a789f711e626bc4d88b1912022e14406889916f526be35e8b5d0d822d3c35c9059152e0df432689ae93ef111c82c49af8d463624306860f0cf619dc0598179015a057425585870672020c03a83e10ae62ec4474493d95ae227458542cb95d222745a642a396d202941518fdf05950a8e052893d05460b2a1e4c7e311d10b2e46188f111ea10ec6e28b8920be2baa151c68306361ae47f88aa50cf605044fb89af14761b1436388c3202e23cc1e683c905460b2c7fc8b9ea02f111c81f8a9c9fe33fc459f838b0dbe1b8c05e90170116046a80bc38b0d8a1b1c4618b8913ce28bc82488f313622c644808b85102a405c5cf5049945e279c1c586c50b86405e80e8ff89fe32cfc80b8a730d821b143638b8913ce28bc575844706fa38347f883e307d62c647fc8901173e20545c2501f87c60f2249ec8c3014a0f148338f61156a407c59f838b0d8a1b1c18d8645017a24f45c489e7145e2bac2238e0d13622c644808b85102a) (ReplayFast.packedGroup 6 0x20bc8854ca79192329a6ddc1a5020d0cfe3b2833e9b3b0fd40f683349463223c5184c458b9a00724e6c23705c627324f4c499092a217c48249d58bd2275219fc1eb067e220460449d58d92187a08ac1bd022927064608c44937b17a46ce400b8016225c4f449b98d2634f24dac6931c0d26b62f08620934f19dc0c9c5bd0f5d06460c8819311e91b661f788d2858b0bcc3ae883e83a30e541a6402f859a00ba030c1d503a20cda017c2c508dd00b6376859f0b9d00ae455834c803f03a41b0400f88260d3a005c02f138226e4220800b003e26d41bc86d8801b22243458dba8017007c4da802f138200ac007800d001600b44f4834d069e27541d883e11c1e2662014c5e30d1617f200fc01f137200bc4e084411c7d007e0178061137a00ac00f89ad005226e418c89c106f611041ae80df134e04d24dec8ab13793fce1798fad8b96210a71fc9b9003e26b418c802f13820dec030802b00520d7406f89a7026d27261fa81e7066d0a961fa8337054a11ba4d3c1b3039206840ce802f138226e41bd800f001a002c23889a707c227226c4c8c10d7a32c269dc64d0c2133c614983de99c318b42a44cc78b4e1cd24e6c2db0f6127261ec8974938b0b94233443f86320dec21f80ef06b926a644883f71f591b3e36784e90c39269e1bd843519e1268e4058e02887b04ec09f8195833e042a051c4b71229007e007800d001627444dc8319005e27041bd800f001a002c05189ed0172007c4fe40b987f2222c670401f937200bc4e080b9087e10f4005800d001e028c4f683f9111627541bd8e3f1a7618d432a89cd138a03a418c89a71346007c05a833706be426c0e88911032a2e7c2748f6c817300bc4e0800b001a003c05189ed07f227540de89b906f611c2051c00f001a002c89089d51372003c006800b0c7e03a405189fd1fe6370c4b340a3937203a431f802f138206f41bd80bd022900be005800d001e028c4f689e9137200bc01580b921fa266430889d5001e00340059129139102e64ea80b92041253e05e833e817318d405c89ad0cb2196c89289c881731b04007800d001603a489389fd1fe637244b340a3801a002c00789a913d226e44a789fd1b120034005800f005a3c644ce8e3f0cb226641bf89d50c9627343608655138a18d418c8683220a263c66380430d8203a44d389a3003e045c884835f213a02e430f909b014608445d05105801e003400583b5220a35bc00e494f93d2253c44a89cd0c6e27524a7c94f13a944ae10c8ea0929f0034005800f13d2253c4cc89b922534484893c6c121bd253e006800b001e00b44d489e91e32267444588b7137211ac4d1810d13aa1a4c8938653139a17843608ec518e611344a785fca24f43f44f4512392061e2c45a51058f1a441288fc81912614466227835d033223d2838c3ff20e1442622780e506b93fce017802b0d46184a659c901196526a64d489bc89cb13945d049bd801e003400589d09353002c006800f221227b44dc9119133a27544d489bd06fe447c50089d913fa34ee3258e3e93b322447f949bd9372002c006800f221227b44d49119133a26f44618321135a408487e85e90cb2272444889d8935326e4005800d001e44244f69119133a23fc4de88c3064226a44b38e2d1392224469d837f135a408487e85e113b134ee005800d001e44244f688ff137227544d489671c5a272488c899d137a448c69d80bd135a408432d9125a24a27124ecc02f001e0034005802d1126229c39089931ac22762892c6c1001e00340058893140a264a891c00d0016003c4dc90fd1332447c890c8951401447e4de911d888e0c845ed50fd805600a400583b7112a04fc09d81c3021534ee81089d5001a002c0079119133a224419090fd11fe4474006800b001e44644ce88911a76239a88bc69b11a144264de800f001a002c4ea9117133a442478e5117801e0034005911713a111e61a68479069d447631b9020a08b1b0c822496f81de187a201c91712de100a69ac7631a69445e015802d222d446e20683d6a23300ac016841d069d445e1d5834ca22b101c1eb511385b20c4a225c8c308963b0a888c17502e634b2627c6cf189d443e114845906ed44363d583daa2170a4c3d85109801e003400586830d2636244fe4dd79186375a882c029005a4412883c1af03520f6a882c30f04f1440e1c28e448ef71dec7fb8992a2030bcc83350ff8de61bd4486433f83d60cfa87ec3e1067143ee45b8daca1f3020c28550f7901a20fa87ac3f9067135a61fc8d68a1e70bcc51650f189da365a877c5e121db18ec5eb50eb827e04ec0cf81c8a1d31f743d750e7837a1bb2872c75721c71bbc65050e18d2630f25dcc4bf096e2ee286fc63721bb17845eb50db8aa619a286cc5b50cfd435e1c18bdaa1ab068c0e450d38d823e0a792c34b0692239447380d1057a3c9246cc7d507f623626e9c1ed1ba543463f387e500d1433e1d890cd81aa0d2a865c78b0aa143262768e66a18f13bc2788ba0a18b108c2128068981723944718423084a302a606c8e511c61c7c0c48c0ca18713b4860c75f0e71118e2768462a17f105420b8e5f00d2165447150bd9c5a1a8c47388e3082a105c2ca8068a177054c33f44498bc218ec22450b98952144285bc3f9066d42d60be83dca1670f641ef82b1086142c61ec82b107bd42be1ec83dd05ba)))) (q (q (q (ReplayFast.packedGroup 6 0x241c4568773115e1e2c5348a510dde08646ac881d103e11044f78095012602244d28c8506c21ce4191832501be139c09e89151472039449a4d598ee63564534480380ba29e445b8939147a2914220846b100629b46ae8a7111e6026404b8807102e21a44358a690ee6241a6aec80b1cf1200e03a807700f229845228a791b1213d402e88b7127228f44018a711abe39e44038d5d0f6215bc02d8cb112bb1ae433d4803948a29e402e88b7088211ac04c80971be621a443588a1120d017653c870100ba017c402880314ea291449c87b9175229045308441116e37cc03a807700f2221c6c484f508d6119c3808099012e017c088895d10da1dcc3c58a6914a2266c52a91df09b24786453860c92bb01d403b807914c21ee46c484f5116e257446983e107d23a44524495da3be22944ae51df822215bc8eac677112a36c24aeca6112ba315451a8a55112a02cc5048a589273291404b809300ee47545388a750f1a24e452083af04ee4774449823c9273110449c51dd812e024c13c81d904ed476e13c827703b2082a02dc07500b6476c00b829502b9476e03b805d12ba056c14b51d9895a142a8ebc7dd11c524e608880970126223c1bd83192292475c8ec820f14aa296413989391c65476604b809306f60c648a48bdb041e28e41dc8276a3af025c049837b06324524107827304ee07841dc8d7514714756522844114c2474453a889523a7320c52c51d1901a473e53491cd912629d28e5c23d04dd47261fc831906713cae2668f2aa38f20dc3d851c591ea065c30f51c391120ff48e0c69d11a912e6444869b097217e28c6c895112e46328dfc8b711e946f604a809300b604fc09e80ab01b946ee4448d3ca373225c23351b781ce1b4430f51b583f60d3a8d9c4b10e3946c645e83e911a546be06d834e8b3f167c2d4883ca35b202c6eb51ab88822f6a8d4c56f0ced469e0f08334a34b24046464d338d4634ca8d1c15b07b946864c485ce9c2b1ef470a519f911234ba8cec7b91335466e4cd8a50a3331f243844cdb910e336a8cbc44111f146563ad8cfca3271a4c70e519182b619fa8c7cea50469463604a809300ea462e09f813d0156042a8c4c0d50c1d461e2a790b90aa1256e53c85cd14e1087e039895b043d46163f284cb0f5e16ec257518387260d2a8c0c30f10cd45463b89150a2ff10845d8517d88260f5a826cb9b209945ee0c38ccd0032036a8bcc2950f6945c61a68349030a45c28bbc34922eb103c2088068a2e70d341a4871f0e4206142ca9171857e01a28b7c2c720ed45b61ec83df03120ac4034516b875e0ec402651698cbe01342a5516785ca11a40418834a2cb192c30651638b2e06240344feb8bde3faa8b0c41511c9457e47388e3082e31f28aecbb1084a239a8adc6130e360d3a8acd0a90e1d342644387d31a1107a644381e8a2af240c8ab8499038201a28abc903061a125a8aaca450026004400a89f4a28306248a082b11799454e480830f10dd45463bb8804a29f033c06b815ea1b3436433d514d8c6e45124ccca39002600540088998a2970c644478d60a2930c641bd835aa28f172434890fca28b06ec34a86e6a287061406c50a990e642a28a0c1111cbd44fe54d8acb15722af450e8aba9c8b2d247228af49817150466643eb89460faa005c00b181542f600590bca17f002c85f4c0580163012862c00b2189424e0059092986f002c61b50d180164342802c00b20093e360058f8c981b002c6064c4180163102736c00b1cd940b6005902c831f002c0c74cbf801632fa807c00b201d3d9e0058f669f47002c7d14ccf8016333a7afc00b1ebd3dce0058f7280fb002c03e4f4180163d027aec00b1eb936ce0058db280f7002c03d403b801600ea03fc00b00fd00f6005803c807f002c01f4c69801631a277ec00b1df9397e0058e5e8ffb002c3fe4c8f8016323a76dc00b1db5394e0058e5299b3002c66c4c7d801631f261ac00b1869330e0058cc29853002c6144cc5801633125e8c00b17a12fde0058bf69803002c6004bd580162f52034c00b00d12f360058bcc9763002c5d84bcf80162f3a6cec0bd037a426c6ce811b20522474023513d89da37e289dc59509b136962f48da4a1e31d6c8784eeb91823baa89cc657026d23de46086bd11ed44de2c38570a26b05ec0ae5133853e0b02898c1870d62182c3038548a25f0abc14b4f259e4a23fc4e85125855e0d3a792c00b224a107403e912f1e4a0e9c18982b911c93c96897841d191a002c4ae834906960ad40c38e5f1e4a036a897c41d11ce002c20e912f12ba44c4802912511ca30dc2cb87ff057a0d22898c41d226244bc24f5131883a060c4735125a24a44be1d589d0a25b060c0e3512982fa057a892c901083a4494187830d11ca1fb41038348a24b002c480841d18d2127a84fc59f213d1dee3bd89d0a243061c888c34b069e0ebc103477b801600f444b89f512ba2ec421287dd003a1fac3f1807b00fa00e4888846713f20c54220912106960d240bc8207189609dc3bd8974a24300741d883af1332263c179906713e1444621289d1075623fc4739109830e0d2a882c481189543f636086e4976f12fc25b8bb68593085c1648736a13b17842ff81eb213612dc19d833511020c7c888870b122a0aac494509b83ca0c7419d502187360dda19fc0bd067d38fe3c688b49c1f) (ReplayFast.packedGroup 6 0x16c5288789012e024c03b827723ba08f26acc4d30c25305602e8a6500b629446ac8a4d14ea30543c28a79112a286452c4d83888e31726accd5914e935fe1078c5c943302243dc805b14a20174532871d1432134c52a4d599a66291444a8a5914c237ec4498a7914d21b042208d5911f1348e70b8a550c6e348a699c89714e929b63dc8fb31bea20fa50cc05d14ca298404488890d261ee470c4527802e07ec729405f86f6364a02dc52714f229d402f919b116e025c04c805d14ca1dfc434880714c2016c5268e2111e6360c52c452780ba299402f8de314e9148e22082458432452202fc05f1432016c2938d3311c6242c4498a7114d21d6c122805b1432149c02f8d3311c6242c53085cb0962148c530863d1a45149e53891d114f222dc53a852711e1017e122805f0a26135c2558a6114aa190c53885cb00ee01d403c8a6d09ea29d408891d494db1af434286e4943329d47d98a6d0f7229848f28a7080b729d402d919b1f6629b444a8d7f14b1016e53a805d14ca026404b805b0efe240c437405b94ea0444538805b14da28648f68a7894331ef4044405b848a29d46f0805f0a26135c03c8077239a20dc088805d14ca01e444a87b1143236c402d51ed91fe238a6f0cde114ea29843dc919b1f6629c453691e58b96224c534875b23c937861228a7500ee01e46f0890311fe29c453c80890f7a29b46f38b9a9bc3298453a8de114e2172c02e8a65048a133452a86430962224c534875b0a47148c2768d229bc301745328099012e37828f5c41d23d3240447251e78d7a1a1c3724245848a29d28f2ca71101220f2122c2451a4535fe5388e1314c10916530805d14ca091438e919b14e23ecc7098a6c848b017453287531afe296453a877f0f0e1db45388a3d14d213b453085cb0c7a203442182450a51478e06a86129f67017453287b90fc63eca8e9c01701b1466e02e8a650f721fb47d95165912235d27d9c08914f138ce00c815c9bf7298444b8895148a29646e0c8b719710226530808914aa36fe44491929a631cbc7104d1d917a234236cc8bd0db1343e1f490f2811322dc04443a3899a184a044c05d14ca29d404480770f0e473404b8093074609dc8ee889704790e8e1da83a3149a29142938cb0983b1b146454be581aa29061d6834c8db3222c36c41e3874e0d22044ca75147a02240f18d1c8a4f29843608d22874b11048a441e380ba29943af8a751c2e2942044ca75147a022468e864b14b2298402e8a651c2e294460e8a390c8e010c2768d0f00ba299470b8a510c9629642768099012e1dfc0f18a4d1206225c4368a45100e0e920f1c05d14ca385c5288c1d14720444530838d037a13b4323804302362f94293408994c201745328a3d0112224c53481e314e21dfc44a88b514b2240c44b88b71a61078e530805d14ca385c5288c1d1472191c02181110b963ecc29484b11b82459452c4089947a307451c805d14ca385c528807700ea01e41bc8a410efe1db45388a691b7e29341d5839f131a291410c831914c2172c323804304a609441af8fb30a520bb40f184a309d602226dfcdfb14c1290651e8c1d148229c45308893112a29a47518a58948301745328099012e01dc03c8a41149a240c449886f10da1f6c41c4a4194c20de451e805d14ca385c5288a39008606f45d48a4107322914530805d14ca385c52886470222046c08c80b301d238cc52c4c1d80ba299403b807500f236fc32c898d183a29c43bf8fc1175229327e0c9031f81307632c805d14ca385c5288a610b96307452683b723193ebe0ed82069c4b195c3074de581660d426a7c2950f6127be00b80dc934b0eb432b80d51dd90b1e2388477058e0bda4adc31906bd03960218d4e80b7016c33d408993de02244d280e501c22e8202ec05d14e922ce1d490cc80bb0174526895b110e223c4598a7892b7224c4ad4d53992a1272687cfaf14e1256e6a98a511a1e29545308a69112a2964360863d09da256c32c8a39112e3db4522495b9aa61c0402e8a4d1a1e29544ad889514b201e403a86dd0dde044404b809500ee017c44b8a450c1a1364255867709ea23042f4914b110a290419083ab1492101c24f4d73803203624adc05d149a23fc481895a9aa7343c52a889314d2354c538880d112e291444a8a690caa35cc6f24d53912a3892687cd1d111a0174526807700ea01e48e98a79182a26346878379073e0ed41db8d529a1f017452691d314f223fc687919b012e025424f840d1492477e46188f29a2b127c2068d14a3a7466c446805d149a01dc03a80790b9a29c448191d306f20eac1cf83b5076e26346a9ca45147a28e418c8d52a3a722dc04b80951e0612728cdc05d149a026404b8807101a29c4481886b10da1ee43c5919aa39f0a9c15584769db32474018405d80ba29d26c3c6ef0e6d017644b805c9b0b08340ef49e58c6e279249cc1d9040d200e44780a480bb291449c8a3d100635ec534805d14e935ee3778d5f8eb22fc202ec803148a24e451e844100ba29843b28a511af6474a02ec80300ba29142208d851abe29c26c2cd851046380c5364d5f927228f4179880300ba357c5228381088211bc1f08ed911d135664068a7111fa361a401d1cf00ba20345388d8711fa29d202eca45127228f41c0844108d6026404b8a79116e017440187c914e237cc434886b0ea6)) (q (ReplayFast.packedGroup 6 0x330e02d8cc29853016c6144cc580b633125e8c05b17a12fde02d8bf69803016c600404d80b60132024c05b00912fe602d8bf880d3016c0344bcd80b62f325d8c05b17612f3e02d8bcea4df0aac201512987ba0f5c0d39128a4db17942f38be6a4d71dd441484ff0ea149a602d807500220054009803f0ea1499e3ee87b2a4cb016c35286a100d1498e0c090cca4c30e5c924c0d5249134fe3788d3ea4bf0aec10540b5871202d292ec05b218a239492dc2bd069d416e02d801520b549664888bc3063a272292bc7bf1335495602d8e5f1001494e02d8201215a1c842ca9170a4a3110458b524f95c208645b1524d90e23192925c88b000145d602d9174a493016c866834d180a0aec923c1890859491615f82bd06a1490e06883a90695490634988d4a47f016c5d887b0a47b016c20b841507a201a45e885670cf9418e02d801520c548ee02d90c50fda39f291cc17d21353b760d78edca46f1d643778d8b911e362a91ac019002e1374033820aa46718f467252318d4219fa917c87b245b1b045eb522b916e23045af5225916e2e1a911c05b22ba487491287e311c22ec43f5817d030e488c1ee8295222248a64608b5ca44f1ed43d782df052d489647284132447457490e8f84a443016c0098011002a25d290fc2dd052d487602d86a70d524314802515d80b64574471521b80b623fc0c7521780b61fb473e8c0ca4270ed471f8acf11262b2c40688951586484c55f8791242e22d290cc05b09a6415438e87211b72165c15e8068a42738fc56784ed101a1d6c9098734a42f23fc56392159c422b4a909ce3f159e21e4908cac7241f1b0464450c18432430271fc3b5120638fa906c5b3095a15c2905c01b0ad60a6284dc1a5213548260d79207834e19ea902c15307b9480e40b8acc92ab1e3c70a4937926e2552330c04b0cc1040e081807aa40306ac0584fcf9f9e21b28ffc6831c3947f61dc8eec9f2316ac7c851fb93362afa8fcc44706420d8a8fbc0f500f547d60528abaa3e722dc65851f18b9a2b3a087c10f0dcd47be32185f8a3cb089c13a51dd888e23ea8ecc69314d1475615d83d6a3a313b48e6c81718f146f645b8c92a357205c6bd519b8c7233928ccc68b1c39463635c8d38a30b22dc478512f8952332a887cabb06422ae2869c5890ae5431e31b86bb0dc942ae57d81eb153d428e03186b6a13f2c043e48afaa13702bc0ae5093870610d44e74e0b8ec2382a847c7570eaa2caa83ac05b0022424a70fc6ef1c3d3a5e74b8b350d162d4a838c0f901ba04fa823d01b0d0219dc0be90238b1e1ada80dc5ab0b0a176a6f6c6370eaa13b425e8deca02310ac340867702fa164c35b4115817a0e2408a41cb8392072c0bf804b0275403e0c284309fc717848a54fb397ae2a627cbc8c922953e0e3778d289eb718dc6aa4f4f9b1a2ada73bc37f17b539d602d8013002a00444f64e2b8a2238662a6854f0b1a137270bc04b04f1385602582769bf70b8c03ac05b00e937d611f80a4929f0e2c4a74de38f7642aa6f0c46b21a5000619680009ba70e0c8d54cdb8f3e336a538c37f1c5520ce3e18a709063016c0bc80688d6720c404288328d5f1abc03286b292a322dc4a84dc58ec233f26ddc7c9107d36c645c8e14976f221c8cc4025804a2eda6c9c037218d043e31d810e99eb1f6c67a4d75911a406a6b1c8bf1b8d34ce4618f4e8abb15748c24449912211220dfc08d037d348e4ed8fe29a2f0f147c14d15918639d205cc389017131be445907093930e1c4e44c3f911e428a60ac8bd20e9236644388d894f31fbc8474a758ec6358a538c88f1ba517d644685f4921f224448745258c7a1492371c8910dc5129e2538f9694db16f47ad41e98eb207a2534c8871c45299640b8e02805322240144a61911e426a52cc091213d1b2e46086ca94ab22448234a5191224042526c8c31b8929264618e76948b0e6c8874a3d85b6408a51cc5b323b104460ed912e820b02bc08240998a9a16b42a8409780b6004c0088015132502563e491b08127016c0098011002a27e2044c0af1b7501e606480b080ef016c63740758026403a02ecb4113ca2d4202dc05b14a2017453280750f0a29d203aca75112e29d4522808914f2025c60a805b14a201745328e171bc629c404a81e10e3e01d451c865b237a0ee451e82f3112629a43ae8a6c80eb01745328a45012a078439084b1022201e403b8075182a263402d8a511c2e295444880bd0126193c61f8a58812701745328a45012a0784390805b14a201e404c80930a9e225444990b8812b01e403b8075182a263402e8a6500b6294470b8a5511220c6404b837b012a024c19d8d75016628e432d813701be11041ae411194c20174532805b1a462942044c09700f201dc03a8c15131a0174532808911160fe43dc871f03c234cc02f8a44812f01e403b8075182a263453a8097022228e41bf8d168223025c1bc805b14a229d432d918c812f01e403b8075182a263402e8a6500b6294453a8e1714aa22443c28a4d012e0e7c1db8a4514720c640888a7901121ee438f81e11ae9044603c807700ea30544c68a75149a364c02e8a6500b6294470b8a551122044447f8a19149230540524a19881a239a04bca75149a025c04a8a1914f223fc68a4a1980ba299402d8a51112a29643c28a189b2729d444b8a75149a0ed4449805d14ca) (ReplayFast.packedGroup 6 0x45e49bb85410a861e44267860f00d203640fb936b26dd4dde3a99375a6e24d7a9b9c3af25254d7e597935f170d4dc645b907b23994d5e1d78348a39b2de45bf8b71169a4d5c8e6536d8e821d1c44990d907a223a40a983d50036005c21984b10cee157c2b684d900d222542a085430f22183c06c81f726de4d9c9b5d36d26d54dbe5ba8b7d156e48dc569536d916e41ea9b5cb7916fe4da640b88f8a6cf120c9b1936596a21b045b55363a6aa173499ed33d168d4d565b186c11691120e5a686c116cd0366042808305820c5c23f848308a63c648c580d88e8f1d04042801b0e8e1e1438c876d0f0e135c2c39354a6c3384c5bb535f96a22e0c8788b7ca6bb2d349add3570c394d665bc8d0b16fd4d5e5bc84ed16554d5633f83d526a7225c9a6c23b03bd1d1e3a0801b09ba10ac26d80670b1a14c43bc8791269a1d1a717ce2f16de1bdc5b6534d8d7210cc33f83d5269a08346488897237e4d465c38b7516fa2adc576934f843239ea9a6c08526354d265c38b8316ea2d043dd9308a637077c1b8823a9b772e0c6858b7c8e83020c6dd87190e82436426984d507aa0f440a981df00d21d14944931b05820c243cd47418e8216d48bc9345a6824cfa998d0ef15311d066dd93310e8214c429e876f0e8e15b499fcb89170a2e0459f8db116d11d1e8bc86b30b7d1d0699f87190036135c3a3858722f219f435983d50e82077a99fc719010a006c44e86770cf622642af83d509ae077c3c4823a9b7743641ea83d1268a157c0a98069269215b447484b10ea636ec99f8b88a6972d3c3608b68a67f3cd42198753237e1d140ef81e1267e2d3a9a4c0850106226444e879508ce07c49a3c30905814d1686c83d111d219dc9a28b889b771e540f882c105d236ea9a2c6b923794d0e4058e20a68323a4471840d12154cfe386933d8d822d8299dc69316c14ce61a4834f075a036a99bc74503bd4cd64438889166d4cce9999335150e18fc59a53358c6e18ec5465333968a2cc43228a889b631a4c6d85331a662157c94153318cfa0f44474532f95b22ba45738ae51cb22b823a3c7190036135c2c3858d0cfa16fc1ea850d0e8e077a996ca71169d36ee5bd8b8116e62e145c488091b754cae20b8068a65314ec993c58d09ad4c960a9818507b92f9e5f3835aa647004482d4c45988a2642990c0690ace3d7298fc7b10fbe3b6c902d17524094c760d581a507bd4c6e1708466a6330694057810aa62f2df43458b56a62b0194033842ea627222c05253118f023202987c201074e0d42986c30f0eee09da985cbd1083e1aa4506845302b2125c24d839d038d4c264468708a60f43646fe867ea60b1a8c81688e30fc630dc0bd81852607436433f8dfd0c254c06435886505a60ab43c18310a5ff34f42fc85e316854bf6261854b0b0a12ba97dc069048224da8f2c1f323c94be62c49178a5ef164c12052f58c9a4622979c64d25da035430785931cbe4314978c1fd06a105b60b681bea5df1f2474e52ed81aa34ea975c2e104694ba6215854aa5cf1dbc90c52e583520f7c76e82b105314b8e36c8afca5c3192490c52df91ce108461b52dd809209ba96dc6111b72036296cc6130246183296bc30304dd4b562b787aea5a71ef436c45078a0e00fa968c45307b14b3e3b881f517fd4b3616b886a9cf31eec73c52cb8b7a06bc1728012a59321b443282b906214b1e2b79226a58b1ef46a352c3802200fa960c0150022004c500503d8d0640f295fc59700d14af60c380da862b09dc13a82b506294aee26a860ca57344ec30952b7987a2bd295ac2b506254ace2d68508a563198c30752af840645c439152ad89fa18ca955c827060a21a2954c2d506253b7e2cb88ff1dbe126c24b8183076e01a41598e8507b53b7e2cb82b91dbe01a2953c3b5092e1264184818300d1447e40d911ea54b1ddc8a9493781a20d2a336c68b0cd90a9642f88530581090620d841900d107be33d867702a6159c034402f87f200bc237888b066e0a941208221126e07ba398c8b708821cc44794dcf910a1be46e752a38bd22842950c4151dad4a7e1ca9170a53b231c4628af6a51f3364947929b91ca238c35590c4a18f1a148635299883a0d244728c8d057a165c3ff529783ea1c8294ac8ff1f194a4e0f98348a523239c471928f8fe64312946c3e1207d4a2e7068af485230a440095289846608943cd528787ba069c0af528588161024034528391d24a0620b927f882a01a293ec8e711c6105c61b4f65986e3d9293dc3491b1e0d3a93cc4ed0d922c8293bc15f00d2069c20a927585120f5a939c88711162b22938c825104e00428bfcb690d0a2d7202dc05b22fd455e02d9156a283016c8a0516380b6458a8b5c05b22d545b602d916ca2e3016c8b8517780b645da8b4c05b22d1457e02d915ea2e7016c8b9400b80b6002a85ec05b217942fe02d90be980b016c60250c580b6431261bc05b186d434602d90d0a00b016c8024f8d80b63e32606c05b1819310602d8c409cdb016c736502d80b640b2716c05b1c59063e02d818e997f016c65f4f6780b63d9a7d1c05b1f45333e02d8cce9ebf016c7af4f7380b63dca7aec05b1eb9004e02d80128023016c008401580b6005277ec05b1df9397e02d8e5e8ffb016c3fe4c8f80b6323a76dc05b1db5369e02d8da699b3016c66c4c7d80b631f261ac05b1869))) (q (q (ReplayFast.packedGroup 6 0x19da017c061005d4c6e9f8931b28354b4e5818b8125a62e22a25c2411b2151261c98c0506914e3e5c08b2d16f64e3c5a74e4396522ac45bb8b4b1c862a4aa17cb8315da2df47cd8ab6a7d34fa45a0889115a54fa644588891581394672893e91585394671b800115fe4e7c7288afca7d32aec55c8acd15824fa4565541ba85e5124a0d5435970250d45c44f219e422d3aa24c433112e226c9c054478bbe16faa22c5870956135a969cb8525a62b42a21cafd101a2c026facb051bea2ada722cadd1c8a2a9aa20cb6716c62d9457093ff155550fe120834ea37718dc34991baa87b0b04034543b95ea492c561543995a650de4d88a98a86b2cb45b48b7b1cb22e12a19c0cb0161390e2768e42a8632c2c5838b1321e22c5aa17c0831bfa47b280fc31b203d4dd635c87530dba3d042de85af098a13240348893114242249ba542d81b24c1c0ad94290cee0f44474938aa1870864861542b920e21ac3c954299bfa12ac03f541b88d2506c35c8f591925507e0529273a4e6507a855d0ab1575509e1c99414a84b4f4c0525203a4062b2a8e8cb7317022cb45a791d116f5508e1c98a34a843205c47d541f96ea223c569541d96021b6456753f1a41211949f8941b810a37f433b54199606505e36c8ad0a82b4f4c9df54139706205c5be5411a81a21ac4568906a81f0eb41a5540d8a7a16342ec540b84120b02a04cb7b167e2cb46aa8b4ea80f22747a0540580220072a01c643168950064d089910f7e3d229ffc21917814ff6575837b163133ee67d8aeaa7f71ae49f68c929e4f19fc00a80111e4e13729a4cb7517061bc49a453f996c64fde5028b44a7eb240443553f3a26a23a29f8c461010a4faa9f7c88d16e54fb646188bf15fd4ea605693a8a7d7227436e4f599eb22c144638b82a7d30c849f3c5e11ca14f960578105275204fa9f1cf3511a54f862e68b84a7bf14f42c684dea7bb1634435429b80ca019c21640d981b2482400993b505354f6e38c93c8a7b307dc16053d78f1621ac2c684d885370a6c06c930707a223a46fe938b0ced0a6e06c920900260b7403b829b0e32077a9eacb7915662ba454a912b16994f4e5c493d191162b42313c6270a114f3e447870ea7973cd49e58b749b0b202c5d6429ba76a020414d801b002e4c1c0ae93a900ca4e9c26c429b81b2006c14d8d850e324f240098159035e19e46fe8567052a135c3d8876f0f0220da9e4c2e1278f0a3c0ef4d858536036400d843309ba10ac26d806722f219dc0d7801300ee0a3c9e393c90f224f346488d84a79b1ae49c953cb97061eec5c353c9a2f24e0a9e3c28f0d721df40ef820d19224e4a6f1cb73156a378c5c053c59c5e1c3c9e1cb6d14ca2dba9e0cb791bc62dda9c2cb3b15b62cdc59e8b39154a202c6bd429b81b24e1438c829b1bfa4ed400981af276a481c00953bf814a2c0a9ded3b7277722dc4618b04a76f23d44798483101a4d529dac2e505ba1ec214dc29b276e06bc9da53b991122cfa9dbc679029a4ed6009807705ba077a9c2c01b09ba10ac032829aa66b4cd45ba888d16810a6e14d91ed835e069c33c429b802e4e1206cc0d923da0a6c2a08083002e43649d4860e90074ecc5828b7510062b4a9d9d273014a4ec657d8afd0b9a2c029d7d3a301ae07dc03453a982f2057214dc08301b20214234846523da005c9d4871909aa4e8c9d2889b275e1b4c2da85bd0f5e4eb486c837102ba018c14d53ad8ea61dfc9d653af9e12020c04284691136005c86c815d112e2274031829b06e14eb63c3935f272e222c0528af115ea2bf49c78afea72f4e5c56753ab965a2d3c31e8b68a753020c06c801b002e1364032815d21b14e9e2a0860e99330c6c64c539795962b0c56690f1157d47b606c80850106006c9cb871923da157c2b687a509ae1e049d38464907f1ef441f539d827604f40bf80dca7372cf42f08b4ca7332cec37b8b38a6db493c55551eda72e1c6406c80850106006c00b846908ca4e749b687a500ca057433e86b90da616f43d791ed0f0a1dfc8de935ea6db03649cb8083010a11a4232871908664e649b685bd0f5e4e6c26893a7a67e4e9661488e8a74709049d0c39306914e7e57a85e115e54e6e00d84d725124e6a9b6c0830036005c33e815d00ca05ec26b85310a7a16fc40388e926d94e7638c808500363bcc3b7823309ae4e6e0ef806705354e6604180d9010a11949cb801b002e10cc3c08cc509ae0194033815d0cfa1ae42de932127254cee99d8b36a72f0364041842b002e006c26e8065270b057433f531b91d211f447140d9810a036486c83d5270a1c643c1876b26354e1606c801b270a1e2c26c85870cee1ae48bc90d907a223a49ca538da6de4e349c8539588664e4e9c488f4a71b38bc939938ca7232dbc5a38b6d164a4e3e2768d1ea71b1c3c66d8acd03d62ac29c2d0d907a223a49c285b522f24e2e9c486b919254e2645b88bf17054e1e240847f10d534fe5c08b731712221c69f538581b2006c33b855f0ada13643ba938388664e065c08a6516f54dfe479894192822e029becb6f102e2db29bdc1df26ef083c9bb5379900e4db29bbcb811a162dea9b6ce8717114dae1888741920e21aa1b8c1df06e2227a06cc0850e8243641ea889301b21c643a3c78726a503663a08747112643641e888e902a60f5400b843309624db435c86d30b6a) (ReplayFast.packedGroup 6 0x19bc3d785bd106d302e3028c0aa77b344c1b293b50e32036421984b1240e134c30586050d4650b4230946508d206ac23c94150ee21e0c2858633277950b63a9942d282a1dc43c19485913a4eac5968b7b170a2d3c6f78b68a8ff388457a52078e32164c6668c0b0a621dbc3c48781240e11a40d594758c66227a903d2212746508c4859206a8bb2c0c78e8ad0a40f487435b4c99803215bc64c4d13a40e517444a81af1a25330e47f8cc2a8bb10cc9c09207035e226436e889b28c9481e06c945d240d519e5798001158151661a78349072e036aa13cb3f1a7a2d3aa11c18703120d3a903c3650e3203642c98683240e134c352860b0c0a1a8ca2c94230eda509c230946508f2142ca3393aca84f1db438c8433284e51d4a3bd47716fa49345c3547791162b3c9268acaa8eb1e1c0528aff160a337c5805427a892509aa11c6a30c16134c38c859328ea1e6ca3b942308c151960419464a8ef074496954758d46182c38c87711136118423c9414a8b30d943b5877f270550b61b3834ca8474c3c969531b95ea03a4540530f84824c3a903c3650e3203642c98433199a302c3d285310ede1e0499f86a928ce481a910cb3f08fb11f49df5207a7da4eda49ec1df00f911f64488ad086e30e5c1a6436581b224f41b881af0cde50b41b28b9b08cb16f400a4365927a03641b8866f285a06bc23e92651e0e1a8c305867128ea164c26c8543240e1b7423484651e823bcc2de87b301620444156836506de512c1378802a40f06bc783878b0f1e516c234846528464efa23ecccb003629b400a4371a8ea24f406c85932102481c29e931b0c161a8c262837108fa48829d9c0a527662c12910d265244251da966cb7316f61bbc5db522181060204a3f94591fd1422615887b49e0f0a2c783801288fb10cc44d93bc86e34994351878b0eea1e3c44f945b08fa209c412837108b64884009942301490dc6a2d92cd28fe0a2c1b881f7277d11f67778fe928fe4b3422c9089270e488423e834b014951fe0d5947ea90700444e8548187de0fa455e547f834e51f6058807aa8f73cdc58c547995f630f45885475927a0364a3a81af0cde50b444e8468a8eb24f406c8593210251d42a0889d0c6606aca3bd3b508d151d62c984df20b21a943029462a8e7516ca38d3cb1be723445c4493d8866036449e86a3279a37ca966c465120e382617292cc9be7036449e86a30c16164c3418df328e21e447049427075651a6120834aa84f225c2304e09a4e63d640528aff15f638245824df3a8d203642c99081127a1a9430294670d463d64305843328b651c46f993b716061df40529473048251d4a13834aa8e751542324df3927a51c429e80d90d4651a4932860b0f1e37cca37947328eb515423454738b2609048c14df38866241c6f9547181b2481e2c99059240e13626f9cf591be621ac15a82b706160d3ca37d45b277d51a606c80851bfa481ca34546d92064222a34c0d9127a0214a068dfd0b264204352860528ce1a8c25884d928d21e2c3bc8f5928d710cc9db546981023d643a9945b28d21184a358e2f0efa2c0c34080a502ba512c69fc1e11a7d51ae3a98433176e1dd49c0546985ae0b942198459120e21ac44d93b6a8cf518c44e86331bfa06aca32c08508d1518e319909b0d0151865828aed16362df450e8ab6a8bf4f2c7ac88d0a803005400980112801517600c84ab1931516e5b988871711515604181a71bfa1a029fdce2f176f2dcc5c48bb7170924f606c842b1996006449e93fb0d01344e36e80851a254f0655793c116d94c6e665842b240f006464cc681127b05f40d3815c81b310cc06c931b193224f438c93b528aa481c266920928b65134a2f545ba76a2f7c0f7867b00fe0a341e887b10582213ca2cc73f106d51561e48415082e0f3c03485870f69481e98d893d276a326406c8433240e06bca269455098e517aa2ad207035e4c6c9da8433288a1ebc2de945d1ce9481e98d893d276a1c6464c80d923522f7c33b920700fe159c3d2905a9e1345d41a7493d993224f4784920919325164a2a944d26360364219945b098a517e4f6945d916e316aa2dd0590cfe0f543da5459a412326498d80d923522f7c0f7867b051a0f4447487b100fa01fc73a944f8866501e4038e869e13326498d80d9086610ac8f691910cee3c243d785bd002a501c3da83cf11d1501e4038e8713d93c9e3c58779106d3c261728b9b00f9326698d8f27276a501c90484d528b23c9ca0384cd01b2482498d93b50e32135464c8a6d0022488421989ed117a316a64cd3b5086619ec33b8f09028205742b6897502f623a44f688bd08ca11a4a248c991319501e98d8f27276a0364a0381af14da005482684d1289e39d4a2cd3a508c9513e0d792210d7210cc45e88f4a80f4c6c79393b501b246a48268785240e2744784cf0900214136a22944f09ad3c9ea2a80d926363c9c9049457280e004486c85bd27524e9c8265407a8aa036498d8f27241211a4a2c84c5280d516682c867f02ba018c913504da09a1ebaa2bc6770cf641649d493a6a8ab4ed498d54539606514680e8b18a7c32dcc5c493e116f53c9e21591ed285a3c9c53686769e4f10ac793544f80ce489aa16c2e50f5d4c6ea16931a927b23a41e88415082e24f403452c5902e4b12a26c0110b6a4642a0dd19113a14fc65ef8061a852)) (q (ReplayFast.packedGroup 6 0x522463954a9888e2b6a1b2c365279a526435c94a7998a514aa52c1a92751528644d8799072a074412e8376a8f32dcc5c08cdb17113cf65818c55949a2baa1b2c36501b252842a0853d0eea1e3ca3c94a5099e3cf462a946f24c2462279ed45b1606522c1c980a498ab2274a378c551e823cf41bb81d9069a182c06b8f4d260d529666584dd085619fc03280671e9a426c0d48017113a1b7404285bd046e4dac1bb839328dd528635c875329421ddc8e8889d28f15286a50889b0f31528e5b48a970c8a2cfaa50cb0315d6111c9c9549f960a111c576436586ca52543ba878f293e51e20cac13f18aa065409d549fa92a4044267946f04820e4c704860b069552765978b7d19422d42a4dcb73170233745c454998cee3824215549795f610ec5884365a022516c5c493ed06ca3822a4ad05909b2164c33b5491960a10ec58d548f902e375aa45cb03163210ec9c0548995fe10ec58a547996062bac2239380a79b1a8c665537f80220572727c24111663a1424d43738ea62e24258837286cb1a0c1b24e098cee515c0418dfc90c3336c5c043739702336c5b94365a8f223545348e4e81b303642c9836506e64dfc255846528aa218438c84c7099a1dfc3b688971c12018c9e684671e361adaa05c8f327d74fac406880b16ed4fae5bc881716fd4f3634193cd07c245d420a93e92712225446a935ea6eb35c4583486186ca4dfc2329455095212ac00d801906e603642c9868327d61a943519265098a225c43085df2816005444a846711261acc9ba85bea8174e249e588930f2e502c0fe927311a222549af540b88664f349c983d10d721a02430c36506e64dfc06c93eb112e4994305846528aa006c3c6940b08ce1024430820928e70eac1a5486181b24fac932836506e64dfc44b846528aa12ac254940b08ce225435186a5003600649ba8860a8172284a4453eb86ca4dfc23284ab06e603642c98e0900c61adc6f4c4151bd138262198bd11c1201a29bfc37306ca03642c9847926fe4fac38c876d0f4a481c93253eba6fe03642c9837308f20d9426e84d924ca1de4903537f81b2164c1b9847908664dfc38c876d0f4a1a8c9c493db912a4eda9bfc0d90b260dcc23c83650d0612c426e84d90c161a8c3c8877926fe45d4454834aa6ff4f2c939938911a24dba23cc77f0f1613621b9c36501b210cc23c84ab08ca0dcc38c937f17a2105481693db1216121416083d50d021ae447a88bf17014f6e23c836508ca0dcc219876b27014dfe23c8373099a0d9423284ab01b2164c9bf53cd85ba0b5c160537f88661adc704c153279a1a02430c68107aa0f4416088611c113c1e3408d3f82fa1ada1b9c36508f2119406c868306e634fc351947288cb12ac3da93b517360f5434081af08c934fe1b984b10ea62fae59f93ef16e62e045f58b84976f2dcc5c086f1176d0dce23c84ab06ca03641b992650a8603641b98d3f0d464e24219937e9a7f03641b986a306ca11e4255926528aa10cc3a9889b1e0e102418693cd0d020f5469f82c09e0f241ca44846686e711e4255836501b23c1c5e883730a870a343da43739e0e0d9406c8bd10d52164c26f878f0eea150c2a0847909521a0ca2a8cc5082a4f6ca4584670032117c0e4836706e604f406d834b167e2d3c5b48ad119ce2a5a9edc45d16e62e0455a8b7b23562baa783cf072021382615282c11c12213c9a1c5bf00293c1e23c81af27164ed45cd8825002911e61b280d90b261a0c23c860b0d46499478390f926861c643b892071e124faa9a1c0d908f2164c78390f906ca13643be92650866481c9c050f98f061e3c26c4f0781b211e4351926506ca43e49ed845508ae5244269879b11324d0c7798f0729054d0e5c08b85169e2da49a18b88a7b743e406c847924ca0d942c9940b2922134c3cd8899291e4f6ca49c46728ab06bca2a53db810a02049ed86dd1a4a01f2a48c0d906ca11e493286830d4643e43ca9473291f0a3439f87b0a8e74e24a39540ba816134ca46c89b0f35502e44d8794a1f3036423c926506ca10cca0587190ed643e4204830d05820a349c050f981b211e4351836528161dac26992651816241ca44948d113a522c87c8466a9130214a068e08a817036423c92650c160d942c9843309b21dd4a47845508ae1024186948927020a34783940a820b0414319548f81b2164c26c87750a7a420423c92650d46302c1b289071c12522ca46c89f0866117c9c0828d1e0e1ec493889d0a917227423381ab035e18caa44cf09055e07dca43c3dd28ef056c4e853eba7a62e045c28cdf171111e606c8c0b06ca1d4c6658ccd0e3214c43b787890f0211e2903d3b5051a1ec43da8d138ada20da23ccccb0b26481c68993b5285a11e49f5856d17961ed29f5d3b5113e18cc9dec1ab20e911e6229831706e611e435b8f0f02a6061c1ee80b1052a2742689cd13247b2e0455a8b7b170a4ffc57552078b26508c8bb86b7001612044854d1388a6242c99f8c9997a21054816447997a248f414682c086cb03642c9843306ca1c6468993b51932302c903877f0eda1e1c3c287a5009e182c351889708c211a40d581a1112a11e409b912b28ee0292895cad5153e2aec57e8af522562a0264cc01b193229b40d78014a40f036468993b5240e4ef40d78db308d216f49f5520781b2344c1b293b5199a1dbc3c09207285b) (ReplayFast.packedGroup 6 0x538c33a80b12a4201a4a7f80c502fe0f044f45521850e547e17f82c0aa3b24f44e840af86ca02bc44f54b181060204a5888372a373cbc24d81a30cf5544e2238c5aa9e70d943c4948529e502be2688dfb0a62150438c867b0c6602bc01d893d852224f2a42c89b2a2612c43a99484832715b40c95035a06a2c5aa8cd4b12751545e034828705fa0b02a8ac3950691544e1b2871909a61e24268951327464882a89c89d29f74d2ca2954f7a88a0a8ca7b51c784825052214c429238e1ae479e51c787c219ec0a08b0314922baa33ed44509ae41343d787b529c6019400b867d010620da6fdc08329621b5433d4429913610a41b2871901b253ec3cd839b238e4c54a89889d1bf615b43d792dd9e8a19da6fdd2dd1bf5544e0418081296220dc33d87b1035a0ac451e8376a9f7134c3c484d1277209049df52dd873600441148a45060603dc96e51c7848207442c394b89bf724f414882b129f524f63d88dfb127a20da214c89b08520a6c1b287192a26135c3cd81d129720614067856d085a0ac4a6c91c6aa27134c9dc8b0317122da459f88bd0d2633aa4dccb0916362c3c4dc8b0a877f01241df826eaa232d2c5eb8a92854f210c153883caa1f2d3c59f863b152d54360a68068aa172bd4a7c8f1caa130fe45775507a4b22e7a499c17b126554161de8134aa072b646728ae4aa032ce45988b3524662c72a7fc0cb287d53f6031815129f701f414b53b9a7722e22a7ccb450d262cc2a7bd445209a538c00954f5892e126c1d98e84a9e72c0c55a8b7b163253be50e8aeaa96b53bc56d4df586422baa1b2cdf5279a0d94a5a8083054637f42b394f0a9d7223c19c54d5843a03b46c954b5a9d637d49e6836529aa1e4ca5a84cf29e3238c9d2890a815702ac01d54b5a79a52d2a77c43516115356a758df5279a3bcca6a945729db226436e54eb9bea4f34a4c86b906ca53ac9f694b2a9d737d49e694990d720d94a74c89b1949539e3498b62a9cb0e9c1a6467d82ba0a442de867ca95f2cdca578b40a977538c2b394cb0f620a1ca5d54e38f5e0b7c3da54e1949a2ba2a6fd4db101a2ba4a6eca4d1601536e57e8a4d15c931160088e75012e004c62254d9850e01f411181de99e72d445a08ad319e62a62a6bcb05170e2d445be8b6b1186483a89cd13902760ecc0e454b1810220dca6054a18cee15b430794572962427e04088369beb0d94a508df5213e12c43a992cca24b0a1c3d850ab82ae01ea84fc77d1de6535482c84d9292a1ebc9188065105e06a49bf4df5a9420d94258879529aa427c30592650f2a1d4c6fa873f0f620ac4892509fa9420d943ce87950a82535444c84cf09621d4ca6b8df50c1e033c06b873f1e823fa40344df5a8b637d40528afb2156427c38654d7a9420d943ce87950a825354267860f0e7e52c2a6acef31996137421580670f6a0a8c1489226a9a707f41a454d195c6173457454c98b9a2c5aa5fd3fd15a152ce9f588f0a95f2cf42e68b38a9430d942588753176d38267049307294a183aa3ac5b71bf950469a58f3c994b34cc581436581b232949e6836521f21e3c032858709b6525433f94b911d230d435c8f4d015e396ca508d1716050d961b294b70a8232949e691d7198a23a44259411099e092c8628185084e0ac491f546f96e6223c5684f7d95de110456a4ca586ca036465294af0b26302c66592652102136487c830d0eea51bc1208f7d2966212c24d8cbb092e068c1c99474a96751bc7f4807b2896520e15787b09efb164c1208ccb24ca0c341b280d91efa212c24d8497075244b27bec593199649943058fe91efa15b4a4187b09efb3df43d98111287d52be652836529660a8c2b3842b20b243e42a094af109e1eb4a37860f01ae033c120806927b201eaa57c36529660a8c82c85410ace43e4215860f28de035c06794aea9670d94a5f90f90f1e0194033858729665252a5fc36529920d94a5b8541297e5042a5ec60f297215b4a6594bca9070a1ca4154cb85221ec2a08c42b0f5d32961b28ca50b26332c305926509b243e429e877529960204a0894d10ce61eb4a3794d300f602c451a810101ea0f0aa69c1f703be0d341b5823aa9a3533403d81570d02533e0d680b0a99b0a2c3da5411920e5042a65c907282253264139271104a531600989d0a8233cb44354ca586ca329487c878f00ca019c2c384db292a19fca5c82a31e9a005c93887b3052e183c0428305282153060a68157295f52bc0344ca586ca52dc3ba85310a823294a6082a30856183ca6294c78daa227aa62c67b02f2426ca3a54c186ca53044139271104a416aa60c365296e32942a094c1297f133c30794b90ada52faa60cb89116e10ac33b86b91ce532961b294b70eea1504a2d8753296a133c30794b9113a530465288070f5a531c9df80cf1e82035ca628068a98f133ca2d87530cf620c4056807b277e53160fb81df041e2dcc6c38b7aa9872c2c58793bb1a353296a2d94b10d7232949df54c186ca52dc2a0889d296a183ca5c856d0dba515aa5fc7b1052252f6a5d8287264552ee0348297019a01f2652c0d7019e01a47f489f912ea4eec65254b98cee529433f54b7a0b21e6441187aea96b1374215806500ce19dca59c67f1e9a005c91354b18cf6515c41880ad295f3fa403d54ada7520d3a887cb5116fa33945974e379c6e443aa55cb4b16ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed4a1793c528be3d44a3f467d815e19f4a4f88a12609527e33e80af0f0a3334962c8a111c519f605787850f0e1db43bf87190ea619f4962860b2626225c44a9210a87b2c145be8b871fee2bb2a1dd24b159e2b2c7fb8ab8a42348445828b7d170e527c92680a4a42350ec9088af1153e2bf45808ad509da0864406873aa75b4fac68a531391520d32962c67d09aa02bc3c287870eda1dfca1e92c526264eb4a9a860ea627225c98986590c9644ac052887124222dac5be8b87241e2d42908c0a510e250ec9258acf24222b2a989c8970c1e2254989551995362fc455c53138c5e546433d86b9009e1b740d181ad26260edc09e5313a2564f540528871262632245be5313a256029443893d51116322456552c5a87a19f426a80af0f0e1db43bf8753262654c4a1792c524962b2c54d8abd143a2ae2a9ad4b9260e37f4a99c08327514eb63c2876d0c964eb2a98c897015d4b1654f8afd16022bbc9628afea627225444b95310cb244ac89fd13f26265182a98c8970c5e183ca8c867b0d7254bc58d8aed277632c2a97c8b71ce550f633e84d5015e1c64a1e83ab04820d22a95c38517b550f633e80af0eda1dfca1e8dab054654ba6d5d4e30c5e36aaa1ec0af0e321dfc3b6867d09aa54ac44a943caa5f4c1c9d488a70c1d54ae2b688a7112a22a4307834901ae5464216867b05623d143d8467d815e1e143b6877f0e321e94666867d2a5554b63b68785275954ae7ac8785288a33343c3876d0e3254b4a958785288a1c641d594b9069954b67ac87870eda0a6ca94952ba7d2225444b8e50aa5352e41a7552796da2abc5898a31159554965598b17143a2ba2a8ecaad1622287457153d5a7aa2b3a9ffcb2927fe2a8aa7cc5e10c6e391aa01cfc3163e500c598447d88fa2ce2a73d4f916a13ff650e8ada99773ff4555450b970e1a4c5b3447da9ce2df21b2c34f06920ec406d40af86ca1c64057850b0d4633343b787890f022cfc23e8b8516f620345818593001632ec485450b815e0d94285876b0ede2cb45c28b690b961a0c44c8b69275643f45a7450b815e164c34183650e32142c3c08783199a182c5818b7b156a230ca8e93d3287e2c6421d95212a472274a77552196d231cc5a7551d97120294a1f8d329e432c145a88b1b16d6302e4618d208a1702bc60585930d060d9438c80d909621d4c5818b7b170a2034a8e8ccd0f362cb4352860b24ca2da42e58f210a164f4c98781d11a29142e482879b17122c0c3418c3d16320c2428583e119a93c8659693ab1e4154765bd8b85101a2e24581871909a61e249dc93bf187a2c6465dd3a31bf5142ea5884970766071c7b480831976142c319551b916e542646a9481157636845774def96fa2d445c38b6b1bde2cbaa7fd4812a122aeaa29cb3f16d239545a74d33987a2c62057c365015e238c4748d330ed61dc448593a5083a13549104d33a8a60d9405788e91a662c0c5c08b7b102e53fc26a8c292a2f375c58c54ff97025114a7f9513998a522aa7fcb85231a19da635d3eb18d619daa29d45306ca1dac05788e312164e942c394fd8e7e1ebaa29c365015e23a469994530f0619f426a94f0a9ef2c0c5bd8b851632530e4068dd6a90b230c80e903511e1514e47188e91a661c643cd8cc510963cfc3d8944505623d9c0bd867b0d72514a699c4d30f1213448629220815f52141b28d330f061dac0578753291b2e0455a8b7b1f362baaa42c89d06ca34cc3b58783015e1c64a4684d5290a522aa46c3651a661dac3c0944ba69650269d59408a62b23d4a448817289534ce05793151eb22c0c6998b80a8932eb45754d858482078a699cb851b0a2baa214cd3308522bfa91ec78924794c5644e80af06ca1c6406c94c3291a1dc498a84d5287a51249695315a7d63d64a2284d700ca522c98a909b18d619e298ac39b288a408413094b9120a074498a8496a98f2c040008acea98b2bfc0008acca91b5234a61c0af06ca52f6269933ea8ff2c1457c869315e5512e57e843b162550f69f5904ca4e306b40d28678a38f537c47844299a722c02057c3650e3202bc21484d50c5e471c93887b12996530c33d862f0dba49c43d88629297949c641392712989471ea258365085218bc26a80af0ed61e0c38c80d9281a51fc8e394c1298d471e151884f109650f433d81a3238e126aa1ed1c7287951fe3c1876b010208ec151890728fe1eb4a7b94c7a98e19eaa7bc15703be01eaa61d4fd1ece0a1c9bf544b86ca10a431784d5015e1e0c38c889d281a512ca42d3a32829512e483944b28ff4c043d8544b900e4136a618dd7160a51fc57c442986ca02bc3c09445209a1ebc3da882505460a42057c3650e3210a4a4280af0ede1dc477994f709aa545c77994ff0e7e532ca0a944b287e035c0ae897513da27d433d88bd2a25545e1b287190852521405787711de603643b794f709aa53fc482873f01025304a8d54ffa4f65052a1ed4c1029a1eb4a1e49a79bf62c0a057d48508520d9438c80af0f3619f426a862f134d53ce5818b7b170a3fdc57554b193d209b424d4dfb9c1a2baa4d3c9a71bf652c436e54bb81a6183aa58d51d0c52004430794e3019a52ec03487ad05b20b026fdc9a70cf6547400881512a2d269e6fd889e815f02bc317c56d134d02be06c83650e3210a4a42878929e6241426894b1015e1b74317951d0022) (ReplayFast.packedGroup 6 0x4ddc9e3553d8d7254f2aa1d4e526ee525a944d40d2a8d494605791f31b16041c06c93410e3249443c4947d29ca1ae4801867f0546054c03484d525124f1ca9ec6d328114a269448223113e1b4c03a54e58cee19ec2c394bd82a601a2a3ed3d305123aa61eb83e11d514946a5e879a9d532e045c28ea9171147ce05793f12006506a6c5c0af01b2362c7798e0f23e64cdc928829500264f5e0ac83dea66f1dd43bb94b6a4a3362c8f992510efa4164a7e52519b1647cc05780d90f3a15046f1873f28361ec42c3842b0cea0a34034860f030a0f628f9cd8b015e03648f9873f1ee547ce057876b2682362c0578e0f11363bcc06c92512836161c33a83d907be0ac4034840b030a47cc0d6947ca3e71ae48aa8e7523e6024a928c0af1bc72f7c4e84d8b815e041c3a992511bc61dd43bb905909b24c1c8c88067041a362c9eb88e907a64cda9ebd2510ea6041c66ec4b1170249cc5c48cdd16e54d161be8cfe9b1712c44ce89911342263c3788d8a9bc74944057810701b24d14983815b13a2378c3be949520031ae48008b809bc74c1c0a984b10f3a133c034828907ae10549398de317094d169a280ae84634f1c1188012a4a302bc38c93d7260e13540ac815b02a601a43a2949724a152c620a88e8a92f0a240ef525180fe49429ebc0af0ed64d12928c745278e2742907cb7f241e2d927b4cab5167e2dcc56881eb20c24fbc8ac425d84ba0b9a74cd25115d1395e589844115c9142e2858b3c85370a541ef4107815e036414d81070b26182c9328261a2ea3a647844107820e229c08388930536183c06780af020e098464880d91cae525444a8f41020e02bc14d8c9104c2462406c860f1cae525435c905922f254c406b8f6909b2019c15186dd010a16f49eb53c395c62c4422093c2a7af1e3445088a927ae3a3c1884e57819e035c13084cf0f1645d403492752691098638c84d5115245da083c0af0536041c2a0860904c2416426c94952322019c2c68e5713a20a8c64895430cc61cfc36e80852856525c0f98a40a92f4dac3ce542b880e22ca72bc7992a7a395c0f989d09caf1e64a7281d12a7509b658887bf1629098638c84d51e11041e0578c910536036425887530c1e035c067810704c209b472b8777296e5006a2d87532935395e14d860f01ae462406c80af1922041c1308753019e09b4a4a8f690d72416415184d92462395c03f94ec9caf1e7444d81f3044e45e40ef890527120f4c57594b11c9f23d4404c441163109b6a2d84b1099e45d403483d707b20a24146828502b227b403f940084c3035c38c84d50ed61dc444d917722ea01a46c7890507ae0f641568e4e820f0a6c30780cf13a202bc14d80d91922462430780d7019e525c72b85870cee48c474284cf00921e64151858d101207cc72991790da616f4083826112760d24136942a84c31e642038343285609841bb953aa92f202438c84d51ece45d49b183d6901320243c984cf1caf27448ba927500d120263a984d309aa45d403483d7051a0a244cf89ed13e2264c00e89a10b96202472b4e5383e6004c1478223060a0f5c1a1826e853702bc06c829b0b26332c66691750e321e141eb83d9069e056ca4b429b815e036414d8e530a82550c453865caa8718a433b54a1869e04c41a44e53815e036414d9191192212c43a98e5309ba136c03295430f161e443bc934922f255342038e2f27964cd438494a0aa9b0f5c0ed8364aa971a4c59d54a1a7962db45b88aad162252845b755439ca6136c05780d90536464464895430eea27448bc933eaa932dec5c48b4f1702386c5b4554780264f1c7b182d510d55516009822f278d550e72980d9015e0a6c3a984b1192246444e8917928f155065a48aa7169646ac56e553f967246be5528b3b23562b6a729c0af01b20a6c8c88719235e1e1c3c287a51e32013c03288970cee0a8c44a88a921aa462c729553995b6222457654a19012351a8d7c719015e036414d8c91235e39bca7e933ea78f4f1c00951af8e3202bc06c829b23223244a5087810f06135c03280670b1a46bca9f944b0cee1b4ca9c88391ec601f2a9cc90726024dac435953900f954fe8c8953da2f22742a9dcaeb163211049c051af880e42848d7553985aa077aa50c0af1922036414d9191294250d4a9bd17900fe54a2a98d3eb271223c2a94c7af29c620daa50c71909a245d478483d707b2525e41893638512274214dc587085645d438c83d707b23c240ad8831051a0a24a1440af815e19f414d93cd258949c6a4b93c2853702bc449829a90070294a6294c715f62a7c69a8aba820f49c4083429b815e0a6c33e936310053d0e0428f42a6c71e2c82c936308f1527e190952aa6e34134a558e73102e4d52401c0af053619f4401905909b24d8e2c9949ea39b4d7c8e6936326e1527e45393c5a972183a9a4c07d00fe01ec6224803815e1e4433e8803015e0a6c9a4860b27674994989c8a926260aec1a553b18b9a2bea9a4c5410536183ca9a829b099e02bc2a0860f01ae01a4067867d294222547a08f451fd10a6e33e80af266a136c3c587910ef24ecc057867d09b61de43c8878b09ba332c3a984b100ce10ac14d889707564f141a4820703b61ed49a493b11c5e4f2c99a870928bf2b8c22393c2a78b4eec99a83e11b564f2c469942e8537019c14d8897266a54a40f0820703b6)) (q (ReplayFast.packedGroup 6 0x834338859301b245b4057426585120f7a106c20d09560994962863b0ced50c65828b5115da34ac5a0541b8cb246229a9ce2f26a54fce36986d500294deea188b148c770834255863b043e4dec13253e395c21a4c56d53c7aa962d929bdc6b913393da620383ab1ed14d4e38493909ed30f5c16984969e9b2ca45588acd16760cfc5494e098e32132c680d28506e601a231dc20d095618ec132878b0efe00646808265114e099410684ab043e18ec3bf8e089a03137c0328f4d0cfd18ee1328d010c75337674284988c7709943bf878b0c76137c033820d09560a8c7b488950f1a1b7404288a119b93da613287730f161dfc10684ab043e18ec3c6801b09be019c10384b10ea63c6444a938c8c770834255867f02a6132403482650546087c06c84b1112a1dcc3c6878b0efe1d4c36e938d22ea22847b446398c7218ec5425315966e34a45a34265841a12ac1328676a26b090489a834f069205341d480daa26b44d4a5643019a0a2dca132c20d0956006418082650cfe0a8c9f9527f97ae2a3267fcadb19fe2a1a132c4b101b2083418084ab043e500400d8019095619fc7a68063053a05dc15191350d72131c266927f29d23d6435c86b30f3654f400a836b0606125413282e6a4ff1334263801b003212ac33f8f4d00c60a740bb82a3226a1ae43b5953d002a08e611c8f5906d74c5447842398f061dac183849b092a212c173836b047119765028b4e86030834255867f02a60c049bd821f26a6130c32e8b8116e62cb45c28b690f76202c6e2465d841a4d4c26184ab0cfe054c180937b24fe324415193c70eee23a432e808529d919760a9840d21aa013c00c80dd002a1b4c32e889b263204dca3d8b73165a2cfc55a8ad1067e2a5a9eecac103d62a9293fc8e9099249fa9e3c20d0956087c35c9393a7022e029a9c20d095619fc0a9935306014e066b18b7aa6f7132c9a9d27f11d10c0610684ab043e0c04800527588120dca8f9c8f50e8e34e474c4373850a547a180c20d0956087c151867f06020dcc3b587418ea61d02404c80915d51d06a2d84b129350dce0a983730e82241c94284c3099247cc3cc525784520b9a3a0c4cb250a241a1b9c74106e547ce4838c7b17122e045968b7b24ae2dca12ec28504ba0b02859c1eb15691d0638c84c7099a132ca9e8069002a0a141524301841a12ac10f867f02a60a8c35c80d921660c043a0840711362c6457584412725337600a83111e911d061eb8cdd05a61d0266ec01b23e60a62180c20d09560a8c3a9867f043e0c0466e525185a60f5a8f9cf69002942ce10684ab0cfe0a8c10f830106e53da67a482ad07ad3d262d785bd10d51d1e58a8cb115cd1d0614282df27ba01a2180d38902a61ae426384cd0ed6132c034953d002a0c04a068c2510d5087e151862f29c60052106c21f015e1d047a4820d0cee19ec9f894e51bfa0f4c44982bb010a1d1ca4a879126a5083610f92c504193b5e5bb8b291696362e9f58ca0927b24f459d420d843e1d0444986b9041a54c249ecae7169643bc549420d8e8202bc083821f1e9224f4801867f02a60a8c25887530efe1e2c3c6877308f2019c2c68431041a3b5c4819546927b400c6c5893c9e931d0410f80af020e03644748f4927e249d4a724f498d723da44cec8932a6124f6801919109621d4c4d0899d13da007444587bd1e9246443a9876d0f0e24f27b4d003054612c43a9877f0f161e343b98d8b07ae0a3c0098ed78da64e326c5c7730f1a46443a989a1127b264c4c788971f3627d23a0c21f015e1d0476b8bdf0cee19ec0f7815907a60aec2c384790ada02bc6c582311279362e2c384790ada01f46c587b09daf087c9628741015e217c76b80d9015e041c2c386750856416494285410c1e3c9e0c290b29daf0364057821f020e1e1442f94450b0e19d41ef9285051a229c859818518811d0605780d911d21d0476b81ee9b1720dc793876d20b11d063a080d9015e3a4410f8f691b16464444993489ed31d0406c80af043e1db46c58daa8e8303640578e9111d2087c3bf80af0f1641648c889910f1a263c3b989930962041c9398e051339087e10f80af01b21d048f9821f015e03647488741015e03647b451f390be161c85fc85f0cea0a6c1ef828d052601a40c289d1299e51327b4cd8b28353d8ea948d8b8cea0f625fdc1850161217e33f83d30f691d0610f80af03de0a3433d81590cee15b406c83d717be0aec4e88f731ec6004a2cdd49713a1087e9288d8b23e6073c3a080af01b21d4c5fd90030cfe0a8c9bd8f69047e1e3c26d88e9186a42fc1e9884b10be4f1c009859b145e29cc5c08b1916f64e0422184450882087c68553c784460b9a7b4d37b015e2fec801867f02a6362c3a081070ea61e6447484b107c210542068069099e3da29bdc7411b160dca5fdc0af23e61d0408380d929ca0a241eb841508122b445c08b8916322fec5b9536fa78621849b753779ac62e02928c0af01b2041c6c5874123e64944801867f02a61e4c9a0927327122e249f183e107ae0a2403484cf267d4946a72828907ae10549f047419b1602bc3a9871923e649443c0874111d2105420b8f67288a19fc1e9937a8e83362c38c91f324a21e0405780d90ea6550c801867f05464ddc14483d7056e10249e3889f2a8a16bc2de8740a78f1b4ca0689072a8d4dde0a98f672a7a) (ReplayFast.packedGroup 6 0x10549ef908101b223944258d24a267041c1328f078ef2404233ecb1907f22b42132c20d1e0e041c132867d098e1de489986a909561a0484d88950b26502465f8787003205740408317003606740418bd10e3254a414f82c1218a037402788a7112e04dc9d6912aa267099433e84c7020e512c10685930e32099433e801b0956131c7838bd100321aa43bc868102ba020c0409133033a426c254810728c62274332905b01ba4b12899ccc518521e6ca94830922654b168e6878329ed47360279504a0b74314a504f0784ca19f425581070ef208342c98f069a7f2a9c5a48b4b15ba08647254d339a662c0a692d2c507ad34063bc820d0b2651147834265820e1de4106859304ca1e14a22868102fa01a469f8415114240b229ed17506c909968e68719020e1de4106859301b24d0c5e886a9082a40b44858d0126ce14c429e91d10d66416c2638d2504c94d9ea2284d70bbe150c25486b30d0216fc0ac8014a68708342c980d9268601a40a9916ca0b752b42df4265a0b60564132807aa687041c10685932145473638c81070ef208342c98781288a135c254868102fa056403491cd082a40b442e884b258a0a928e6c107041a164c3c094450ef23c1a87ccaa504322b6a23cc1fd0699041e87c8779041a041c44a84790d461a943a99343015e006425584c50d020574041952923994d0e87c820d020e225423c86a301b252dc944d3890a1b4d9ca594107a1f2083423c86a324ca1de42c9868301b21d4c3c284cd0bbe02bc08391d1271242c40ad867302b222549af93970a1a222c14294ce8a1b1acc28685bf0026025c96093eb251111e687c8779041a164c3bf889508f200643c5878d20b21a8c932860b0d4a036425887530d024d0c9c4936f02ba020c040940d107251b444b9370a6df09849c65343a1f21dfc3c590590ef21a041068593112a11e4351926501b22e6c5de94e30a86201c412884f056200540ce931320994a264cf8d95134143e610686a301b212c43a990f925121e4c26280af296e4fea944d0f9041a1a8c93286050ef21a0c06c84b10ea6134c26680af020e4f4c8e8947d2162056c00e89a126c64eac66f8deea3a352b42a150f9841a499435286050ef2164c06c91d12512420444e90f90956131434094630a861e640ac953b06164a14a7a83d710ba212c962c285268543e68e88779041a18142c99289113a1a8c93280d909621d4c057810721f245b40ad867326c6150c14483d7250a4dba944d1d1041a1a8c93286050ef2164c06c87190f061334057889d258a1a040ad815926c60a240ef947b0476241c0429288a6c700fc01d8632a58b19cc8b651d1841a1a8ca2992650c161a0c3a9936328f213143cc91d109562ef42a182af258a07449a5952f171151e610686a328a603642588753015e51e4a5bd265051a52da9b1c20d28a649943bc80d90ea64d8c25584c50d021e648e8830d177a3cfc15894f4a6c70834932859301b202bc94283d907ae056c9b15453841a1a8c34180d9099a02bc08393d328a652dc9c48b89299f33ac1eb54b7a4ca1ed4a56c673216151ee18692850581514e26692650b260a24a3b916ca8131dfc3c584de8ef308e444a8778a8032cf45678891298d3b5e5598b7915d208649ac4bed970e221c5b8499da50a0f6a3bccbed04720834338859301b226745e886a31e863b5c26f87910ef250b485888031142002a401c80327e738d4560888d159132fe47f8cbe9daf08347a18bed04721ae43b6942d27d63b5c9f688f09daf08344ce94ad17a126765f68239041a1ae42c993f31e863b5c26f8779285a267276bc23911263b5a989c49b115e125276bc20d24ca4c4c26293f317da1a0c3a98f45280238bc9af8ed714d24e42989c20d0ce203649895401841a19bc5cd87b3051a02ba9f9cbed0472083433786b90eda3d143d7899ca62742c40574bed8472225410682390efe164c3c584df0d464994305878d0ee612c43a98bed26264e325f6c20d04721dfc2c9878b09be1a8c93284790cde03645cd8bbd03263cfc403884f051a0ac436e81a310c3126c826463b95e22a8c5938ad9143a2c1a14ecb6b15f230f45874239a8f6083431d8239296e1ae434184b10ea62fac2638b69167e2e146b88b2c847351ec06c820d0ce208e45e8863b053a4fcc43093ed296e1ae42c9940109be1dd45f65401a8f60364106867104722f4431d829d27e621849f686b90ed62fb6662836a90c310545f6429d841a08e45e894b728f619c434180d909620a74a749452853b1dac662948b082a0f6211cd4b728f64cfca3d84b128022184a3d863b27e608342c994b70d6e06240c18063003619c435c80d90ed60f6414e823890c308342c994b728f618ec35c84b10ea62e24a0484df16e61dd44305409898e1daca0454b7a8f60834351863b099a1d02a56c67101b242c2180c301171151ee31d801b041a19bc35c859317362ef40c994e3100e4fcca3d94ad244e044403182b10d6e52dca9494cf29db53a4a13cb8d0d0612c4a1354e9a7de2cfaa67cc1b0ee2242c91093a31e7952de79f88e4a95b1ae41468bd1293746145c4547b8c7608343378193173651ec39f9528a8f718ec106866f29c6064c00a86a3177a499415782ad05620a3426284cd0c16068c35c868301b23cfca5b849b258a2e240e8952ea58b2e24a2d951a8c77))) (q (q (ReplayFast.packedGroup 6 0xaec3f181fb218a159c913550584ba42fca8293ed296654fe44e934aaa7b080ca8fcbd111d1541685f93eb04ba269aa7bcb011c1a2ba212ecd0104ba30dc20b81530fc62dec5c083d929eb10cc53250bf9a02518c3f6825d217e53d4391820303f62f4491383c90ace4312a7acd010fda0974a8950bf9a021fb412e8cc528c6522c3f68723217e238c81682bb17a1533e2b7933723523a9e340817d21a13406a678d011d4e22745bd8b85101a4eec9a588f0a9db4d2ca5954cf96f634045c2880d1d4e269aa5bc657172552b607b803a8e2f1c5c3f29170a91b1be439a51ffa86a49948244d019a021f6c3c087831d4e518c8ff8723040607ec91385670ade01a49c68b3f16f62ad45968b0313a2054406580b101be523444e80f7169e543c27689aca91b037c5bd8aeb113e0c8410c80f9152e0e141af538d81ae4e32a3ec219088e0df462e54638e2a041a8ffcea70f065052753c25d0e2e3a9c3f290d128c647faa3cc2f321ed51b694292d0a8c7054c8ba942328c547fe12e8ea721a21f9c3f293d302a61ee45c48ad123fe51b494281ef0cfe1eac2b6899d220e1154991546d97522c62a31c67f0f560f72a26d383244a22dc5be8aed1636512e4069196a70723d44788e99101a395a753d44b1d4e227491ecb81170a4d2c69c4ea7a8961d4c91e8ea7289609743cd8e7f270620042c585970cee1ae49c491f2a707103c159938307ad428e33886290c193a9ea25825d1d4e4e24851944d176b10245da545399fa2daaa26c8010b16165c6354ea7a8964f4c9c48b8517122e0433e8ea6a89709743a987db0f061e043f887fd289a054ca1a948d113a512aa26c6b91fab4e247ea5435a4ca19eaa13d3fb165d50362768ce50e72178487c53fb963a1a4c5914ba5a89a2f7a12ec0af04ba2e943918f63193242fc99b91d117a20f2420b80690ace4644a9b51d18576481c8e883c8a17f1e0c4258a210f61326664c88e2974b340412e80af0e4642fc12e80af0e463d8c680879b14424d045e882bb03f240b48d1890b174a274289ac45f08ba004a85fc1ff17a24d025d2ca21040a0aec8d18ba50e82115c22a80149ec732441018bd08e83081415d8a2107ad0976057825d0e8244d485f819327f63d8aa04d17507b14fee9da81af264544d68bc82951d52159c2b687b103f201a441b8153276a0a6a85fd337226a27427b1c1932a5215bc3378567217e3d8a89ac15b24422f7c3409207276a159c2b68069226a004299bc56f095e1ebc2dd95289d5345e414a81df0ada1ec417188368e8309749c493371d5202bc39181fb04064e2412e8b8517122e043de8b890e8227449b7926527724d9a9c7c4e104194e3693286128e83056c3a08bdea6e313e42574ea99d521e2412e9434a6df19ec33b81530ac601a29b3c68311a14d0e2708d96a66f1ae4a59522182b62f7c85883d90d0249940c485890d6d3aa612e8ea921474fac9c48f029d530d0412e8a2127a63aa25d2cba500fd0d06057872284bb428c88591330f0602bc910932302b206bc0d686d5053608dc12e83d906821c8a12ec1af0e46288412e820486830d041bb889ea58b0ea497d5221a146442c8998783015e4c8c0ac92210e46080c0fd867b0d0249942b3856f22da1adc4e89135835644d2910d13322164c8c391815914421ed4910856703de2884910806903120f72910c2bb07b944d60c380b0a217209c8854e8ba76a3a2a899c56d104a1eba680c7810ea634049c74fd59faa2dea851cd012a914206306861301aa198a783c81f1261382610187229bd342c493242f99262258417c4d2585764992680c7830ea62dec55a8b811f3638ea5f5c56900292ede03390a290c32aac5b28f9b15c11de636089f08e831a042c491750b370f641ee82dd05310dce5328b8084cb0aec218425d85760f6a106cb7b1a3e2e02104c3ab146902be0838893015d036600a81590d0102be083820d01b21a8c05794e91132509a057c20d01b21a8c0838209015e1de425586810032164c38c876b0ee2488400591351215082610680d90d462f44083859309621d4c104842b09be150c3ba8bea8413083406c8bd1082a1a8c35481070ef2164c3b5876f205a177ca2284d712161a042548e0902b2005439f85be81b3041c3bc820d0b26036412e8209015e0064255868102fa0574034819d11321d045cd8bbd266e201c15882ad120a2182104c20d01b2099493294ad04ca083412e9265096208243a98543176d082613287790d020564083820d0b260974840889901b2499430582610d061dd43bb94952756006c44d8209062e4a141868373002a20a42df85c110ba126c0d986ed16d10c5e5c4829f96d22c645a78dc115d50996783825d841a036412e9265099a02bca56820d04ba041c26680af24ca1c643bc868102b61d142cd425d820e1dbc6804107a266097465f8779020e08342c9826509be13743c8940908561a043548bd10036006425887531a4a057404180812a520c5c14f8803218a225c16081e124e237a4446953e9bd349c4717870e9a4b083412e91331bd22f4212ec10704ca10ac10685930ef244cc354825d2102137c2a0946329d909760838265085608342c984dd0ef244cc3408bd127be420406c84150a86056469287950d6616fc00a82fd04b934960838265085608342c984dd0ef244cc340815917a2) (ReplayFast.packedGroup 6 0x2dcc5bd8a73145e279ca2d87531bc62b445b486ef0d8a1b1caa588b720f247044928931233b207c6c382cd11e5340e2fd85f9017e340a6f1cb3f0bea1e3c596825d16e62dec8ce85f50f1e2cb412e8b73167e2e245bd86ef28b61d4caa5899b0faa378a39cc7e10e713c1e45b86c50d8e3054aaf89251e0e23caa3bc28d2346548c4e84de38d7227a45b486c50d8e378c2b394770d01559620794d287e31f541f88e8caa874164309553f91a21b64a3f54cba266532c0094de583c23792963c01b258d532e41394caaa4707c414582c0aa27011429554878ade28929b5c0c714814cae57e92d5987a2c4a902c56722f148062b39145830e01a27a4d22124020042777c7790ace1ed24f4c56f2266442c06c479982a61a023bcd20500d11ce6207830b051a07f416045f58e7217d43fa8bd10fba214c8af95128e732e2412e8ab516e61de42fa87b9156a09745b98b7b0f321f8476d89e9274e1ce24f4c25d28b62e243dc95428beb2dec2fa8b81102e22fc4f488f0977745143728bc30b3a2624abc49e984ba2dec2fa8b81102e2dcc4f48ab48beb17d4662825d0f322dec2fa8eef163255f412e87990bea02bcab28f4915a22eec96a932b035e11748999322977717d412e8799015e55947a48ad125aa2eec99552d5956a2c645bd8aeb101209127a4d0c52ac223945e8884b051a3fa45de94869ddf331435c934b015e55d455a8b191dde548c5814eefaaa2105414691a313a23a447f48bbb07ba05644e245f5956a09745b98b890bea1de63bc8b8116f6205c4f4cd7b2a7e2baa3bccb7b1702205c8c247399b1a2b422fac25d28b61ce49df89e904ba1e64a2d8739156a2dcc56881eb0bea1de45c488b72add27a612e879928b61ce455a8b7315a207ac2fa8b89015e2c6433e8a3113d22c0c44e8c3f1e863bbc36e81af02b23b748589265086206143094eef920e15b441285d51e921ecc156936a987f2eec9108bcb104a209c9918159216250d25e5cf7325aa27425ddc45f08ba4c8c2b6882517961eca3bcc779171202bc35c80a526962c0c777889d17764a14aad8e912afd2eee568867d13d117d639c8ad1171222dc12e945b015e2dcc5bd8ab514e6279c3cc8753167e17d45dd8b69014a1a4c5819581042e3c0cabf8b4f171a17844f2861d14aa30fc47a81971b2555feaba89d12a0f056c9108c3b07be1b5414980109777097455a8b7315a207ac5c4945b16f61d4c33e906103d227a444e8b3f17121bbc5398a2f13ce2d3c2f0954b116e1bbc8ac8c3f110a0cd425b831f177517d659f8b8928b602bc5b986ef156a1d4c35c8b69014a4d2caa586c50d8e2c0caba8eef0bea556c91089d11e0745e47488567250917d656881eb14e628bc4f38b190cfa418478185f506693c0e0f588b70dde45644428335042e12dc18f80bf2a0d27a658c805f15d51ce65c4825d015e2dcc5bd8ab50f323c0c3bc94b70e722c0cabf89e8ab072074278873493d32e2480e8b19048222dc47a8a4d08662bac1c98f6f13d20d2c0e3819f275e020411b8376aaff1ae49a586492aea283c3089265019e4d8c14581f71fd2077c413889d04751ce63bc88b72ace10cc47a87792ace1ce44038825104e35ec991845f15d53c0e5c4825d28b602bc5b98b7b156a1e643a98b3f1e0655fc58195832b09561e5268e3aab0b22dc64581e90dde2da4aa588b714e628bc4f3955f11e9560e5bd825d16e62ad4a2d8b89167e1e643778f0316d207a4057957f16061d4caa58a73145e279c36286c7042e2e7c60a8bc2aaff101cabf95812ace2ebc1eb856728ee05641499133002956068de8b88aaff1ae49a595751dde556cab38baf0ace51daaadc45508ae4c8a777c8250baa13f47774f03956a2c64781955b2afb4074581555b971222dc8de956700ce159c2eb8c25120e556aabdc45f08ba4c8aabccb9f0b9e06dc3744f03971202bc35c95790ace175c2cc8683269655d43408f0328ef45e4a3b55798d722e240f48b3f015e1bbc3a98b6926961a4c36286c72aea552c6f18f03987a2c0a6f1cb89116e559c7818a73145e279c403881f173e2f0c0b280690d6e3fa46f15577a4ca07ba9ecc28b27b155d62b79370a74f49949c680d7274d55be47a84332add55ce9c68068aae300c412a556f8ef255b69429558aacf45d4aac47798fbe159c2eb84cf0d42166223ac08d011e11d239cc6b922ea559c8d48bdf03de283c7f487790e71559e932828d2ace1ecaab5d2810fba23a2831c01120c555a62ce8734aacf19cc1ee55658fba159c2eb86a70b31558e2eb8598a6575564950932aaac34314474472f8e5e1872aafcc151f7955764c385ceaab74dac43582d30f6555661ec83d702a6554aaabc7d507f63a32aaac8b70d8a1b1c5cf8bc30d320ff446a4217842e207c6c35553851a01a239cc28d1fd22ef45004035806e00d439c555197a207baaa7c5670b31470620091c09afb1d4c2588d7d020d55361578faeaa9712fc3e98708aa930fdc2385547817e0fdc19a5543967e464c5b4551789f200fa957c067255d54162b393a4a17f033c3094d01aa86551a12ecd0128c642fc12e95050fc61c8c5bd8b8516062034aa481f503fe489c5e88567274a545aaa4cb030fc6552caa480a515a2288444887b5167e159c35193a4aa97545c581495d92ba23c2aa4c41d2a8f080c5e883c8aa87)) (q (ReplayFast.packedGroup 6 0x407c9818ce126962d3ca3b87e917624c2431a8657167e178430e8dfb09de13c4581815328da2bac6a68be91cf54c26981901f16f61bbc67094771762071435487eb0f722d3c12e80030f2a1e4c9a58b85101a0ecc0258753027e04f447880d310f6230c59f8b8d0c3a2c0c98484e103de12c42a485af29cb06b436e547784ba000c3ca901f26962dec5c2880d015e37ec5819341213710345e88309266e51da6fdc8c311e1338612e80030f2a1e4c80f93030766012c3288ce104ba000c3c9865116f61e5480f93030766012c4d380af1bf6426c001825d0f2a1e4c80f89a726062dec0578dfb11d131b680d8c6c9bf755d43288b85101a0ecc02586a30d4e2f4461483092a4651dc4e88b0301f204ec09e8eaf038630ec0088a451bf533863f48bb10d52071409f813d01a605e4670509b881a30a421085670cfe52e484d813a99c330ec2ed867f0cf610ac67054cb91d2407a981d30317022dec6b18a652696227440454c18cae1832981d01f00062dec5c28b192606242c97b8bcf294d4bde40692f6a94f4a04a45c6a711c54c0e001901f12164b645d886a911cd4b66472901ea5af242c4734c6d8ea61bbc4068d7d18d936f65d888e885fb1fac02882fd247e1ed42db8836934f407c12e80030f2a1d4c5bd8b85101a4b5c20e83a7243a23a46de8c9d2a2a269a6dec7b91b794b5e12e80030f2a2dec5c2880d203e1d4c58c92d725b2104c97bcdd716054b665c28b810f762dec6de9515101229926decb7b0dde36f296bc90b21493ba60a98ee90ef148761d3841d29a62f42892c8e9281e03445d850a5a43a457281cc1fd00d1407e001825d27c1041e68280d5296e041c9324fd58b9a2d9a783d2ed1a0a4bdc4594e5384464b5a700c08704dd378e14a81de9b8f05fc0c0834a9b4f2cf42e68b409b0b2d342e68b509a132404475849f038a31f2682c6572311041e922810699f71f7c9024c3f840e076c7774bcb82a619fc2da955b07b127a66948b4e909b0b741ec484b8d4633648eb88e318fa369c0bd93028cbb078460445f5802a4292239d28508aa126a140c01701b501e61d381fd04dd000e0018b7b17020bdc03c8281186a1a8c00185f50f1e097433b8e6d20b2214ca4586a30cf6184c05688e90c1a19dc6488159082a4a041e889af26de157c96c813113a24c8ca9d822306ed0bde35c8d62850317d43c7807900062cfc5c08b2d16f6299414082a5a6961972140c89d198a202213dcd6316dd09365938d631651000e03c800304f60934a53427b8bea000c03c94a713d25542126c7dd015e0934ab5806500ce553c4269320849b2f44337854280074d2c5bd80790d721f742fa8003235219ec33b85670ada475c42594c129964c8c4e88151224a01a2001c6b90d4e2f444f48b030006477c219843b088e2c641268aea80071ae45e889e91606230c5b486c70d8a0a843538a73145e1f7411f883b100e23bc40f8fe9125601cc4a6895f12ca0bdc6628b1913d22c0c150879f0cce09ec568831b07c60f1c140800307c6407c23981bb028909ee4f48b030cce431465181fd198a54541528b1915d609ec1438321079a0f1c0a083e718761a040a293230ade026c03d49e986161f744f4841528ed186e57c831b158d14a658f86c116450936614839b1965066e351860c80f3066c03c8fd48373371c5944079833609742fa878f0ea62dec5b98b2d171201e4581861b169e4eac27688b711ea4074526843316322bac2948622814f1a0c93282a109da22dc64588f111ea2934225881f1256252412686e7014e06e47de461b80f22c0c0cd958680f32e2445b861b033617d43c7825d11e223d440384331796056c910950721623d0c9328ba5187e06b403c86630c192f2e7b98bcb13a21f8476d856f24ca42ea294cc7501be083c810408b8122022c52b84ed0a5130fe083905921763b6a30dc19b04ba17d43c78b7b16e62e2459f88b70c362b4447888f5100e30fc81c8b02987f10cc59f8b2d16d2190c4cd8d550f722d3ca838bca8c372cfc3c78b2d187e2c0c30d8d55149a380230dc78f0c362cb261fcb89116e1e3c59688f111ea201c21995670fbe186c5e58d552a0e2d3a30dc64316d10efe1f8955e833709742fa878f0ea62dcc5968b89077e2e0430d8b3f187e2b4445b8b8110662dec40b86ef165a29cc51789e7041a342c47985a7059a066c4988d05080234244924c3f96f6205c5968c3f160636547068e00987f2dec40b8b89116e2cb435c8d9511e62d3c2199221187e4994a1a936f29ca19dc309815913a24bb441880490abe394a61fc067081e07f46c295151011186e5c08b73171212f466d43bf971209745b98b7b0dde1ae4a2d85f51bc655bc56883bf1606186c9329435235219dc2b38069029a05444e894cb0f721b6230dcb7b05422da45818a73145e279ca2e86971e0d0efe5688b89116e1ae43c795770fc20c2c0578c3f13d251dc57583e108120aec18c8b1910124ff467d88850c360ce48a48b4f0166083c69d83beaadf378c35c85f50f1e0974ab79265235219dca4a85672ae555be2fa86b91bc655bc5818b8904ba2dcc5bd945b05422da4abc957f8d2e1f4c70e557994e628bc4f38f06aadf1ce4abb4de39bc62c0c59f8b890bea1e3c596825d16e62dec5398a2f13ce516c3a98b690dde552c4cd87d51e0d378e59f8b8904ba) (ReplayFast.packedGroup 6 0x1dfc3c58035165e2dd455b86ef112a2d44276889728ad029e8038b6a806b000c01a8895014e4eec3c6877f0f162f2c602caf515f21b048184bcb809e507c44b819513f62f2c5838529203927ee5a28aa7161627ec5444bcb9ea22f2c54e8aa114f60c8479b8bda97973d44a4e86412a0654ac56b8c0b15c1065606a83b10cb20652053c003006a22543c6877f014e2bec5568b47283e225c9d98ae3151e289e223949e814f000c3c58895014e2c8c5788b1f112e3c7c56c40a78dde000c3c680a715ea13b454f889721822b52053c0031206289c01a878d0efe507c1d588972766440c0538a9d1e3e2aaa053c4ed0dde564432090c1136e290c4ff8ae10d82029c33d8bcb0cee3a140d38567180a1262a81c88306422b843609502ab232a3478f8a7ea767035432c93b3231153e671b88849ad72a9c5858ac3070e0c6c6b5549d9506287453f4de5875609046f25103954e2b748818a889bcb12f46048de50bfd197632e8348a8bf076401e53fb960e4fec61e540d982a0fa421d8c73256e2cc260acb092b1a2c2a01ac0030f16517ca0d89c7112e00d24e3caf515e62bc4ac68af8806b1e2c01a8529149a2b6201ac78d0efe4cd43778bc50f16500c3a989c729ce00d25e2caab168a430c57049c78d82503201acc1507e238743e98035004e272ca7c89c6806b112c01a8a9d1e3e2a9a01ac6ef006a085ca4e84ed09d6295c5e2558fa8fe546aa4ec03521821cd4521881d1789517e001877f0f162c9459b8b610c86506c99e8c6ca8372254001504da956205c8264a278006289c9a9c89526aa390e44b94da944f000c3bf8e2f0f161d4c5139413112a5272513c75300061e2c3bf878d26a6517c7ac88950372563c57f89df144e29ac5a58b650c7a1b0464580a7283e506c5a5863d14d6289c4ef88871c8612ec1df8c72ab1f000c3c58f59112a563c0dcc5290371563e3a980030efe1e34a2f8895102e225c8718d3ea8bf2bec44b945ea6a7000c3bf935316da2d8c5bb8b3923b22df29a9c0030f164d4c5a08b2f16d6190c44a93651aaa2d429a9c75300061dfc3c5889526a5440e2239102a6a7562c9a98b29164a4fec5345353a8064d4c5a3933d1aa94d4e25e935316962d94ac6c6c114094d4e99a87bf26a5562e59a8b312b023882ac4d5852b0e34faa54d4a915e55616717958519422a8c5948f9b15b15616ac2881709da2ac48608ae6ab0f205c5a55585902e2ca2ac0c8171675487690e8c8ca9171fdca45557997d231d2abac37d15a148e633b92390d0155be2db8572988f311c4745525aa4a2de20e8c20103a155ae04180190ad20574340555f879219ec15d817b00d1556e0fe95149d4f46a45db8ea6a84f0abc5de4ea78ade46a475392c69c4b07fc7db450b8a16509ca73847d21e23892a41c6a524ca4344a418fb6aa7715b45124f238ada3c8aa83c4ef17d110b65e682b1085953be0d081ab027951a61d394689a3b2de45b68afd08fa1f2468e4bd38ace2f4aa65c30909294b8e9718acaa94f53bc5bd537f833a05dc9bf5499967243e467f5457a1822bb29d3c7b102221c8a9c6cbd10fea458297bd1d917014b6676d9132a56f22f4920510d94ce022c5275029802600544c8501f98da2c926f4c6711bd138969e38b8298db2db459b8d55168d30ee57e8af515e24e7c6724bf7876612725e5d4570cf64ea4309421f8ade087a4d3c06327192576068940e8dc32d44a7392b71615097607c803a841b034c712400384ba2dcc80f825d041a53a435180030f26223c5bd8ad10dc21e54485841d11d239c45c086a31ac6299435c934b086619dc5078bf722fa52623cac6a311ce238c20990c50b2a162c384d4b90c251b86351915d121610744748bb10fd64e9a106c25d16e6000c5c286e1170222fc6368a97134e2b445bd901f04ba1e4c289875316d208343848b3f12ba4d2ca3b47099ac62da43dd88bf101a29cc51789e7180e20cc73d88f3107a0794166902914b108365c08b7b0d061a8c59f80bd0c8a358c3608b810f762dec37786c50bfa1c2c2f28a2f13ce0794813897f09e60832370cb7b00062e144068c6d152e269c568901f04ba1e4c3a98b690f2a2ec43f586a925b2016c3708b3f0e122c0c461950712bb2034324860f135e2572384c6a9179607ba370c1650f7220345398a2f18762c0c37085e70dde1c22370cdfb107a1b844874c3b8c8a054c0f792d10d722bac61d90dd169d30ee61d867f2ab6443296ccb8512162c6497b8bb10d5233865e788e68e13301c01287088f2b1e54670901f0006532c614909b8ace36aa670c003170a2dec80f890b16324b64a5392f68f2b02bc5bd8003170a203480f825d0f2a338484d8b031c1a2bac44e9507a69637ea670c003170a2dec80f890b1632338497b538f924625f22d8d01b0bb616c43d75303851a468a670c6a725022392636d01f04ba000c3c9879500964c0c1d98b7b170a20346708b8128ee1ae49a58651271e22745758a651c1a10cc581840d29da31b433b54ed97a2236c1848496a8ef22fca59538fa8ee02bc0018ce117022dec12e87950f26012c3a986511ac61ae433b901b271e1522a3bc003170a33845c088bf16f609743ca8793203e4c0c1d986a717a230a418494ed0f76012c3a98c0703c20b04137889d26130b6c0ee823c99c32dec0018b85101a29cc4f3825d0f26)))) (q (q (q (ReplayFast.packedGroup 6 0x225c44a80a7298a536657a94cf960a2b546958af8a98b4cd414e93352986305475a90dda7f62bb45a8936521ba2a629fdd3fb187a3c7c58553fb95ba378456b4c15a66a4b54a6193bb182a2dd43779430982b4fec8708c14a9872d0461e8b08814f4cd405392d595fa4b545be40a7a66a0a74053865b13f652de57a8b05292b2b54695cdc115dd27ee99a949513f62dd45768b510dde4eec69549fb916e3d4463989faa92b2cc46058b08814f271c99a9495014e2d42a4ac8b7281b50349fd479795b2563456e42098d064cd444b879704120eac1da83b7293a46ac44a935aa3572d845558b6523562b82104c03504120c3c98ad12b292a1ada895c5972255082601a88950f2e38bc7ac88970d064cd41048e37293a5104ac48cbd2629082601a87971f5e1adc2cb85890b1e1a04432886f05b220e404193a902ba005c1044797806a1e5c18783b5285e52560c48183093d50be76d86b72257163c4374797912a00d43cb8683225651041db942ea6a74d4c5a85441916a196ca17d35b277b2cd49bfd21d158d4d6e926941f273e2aec4878a80a6a738dc97dcb750dde4eec694524da83e2bca895c797006a225c027924d076e507c895524d912e2edc45a865f249a1adc96c93210b12209c340923926fe3abc09a524d838a06240c38499093e04d4a32830727791e5e01a8897176e0eac44a88b520221e5c32d804d1f5e3b6c35b92d9258e175c288854a9f5f106c88447978c6a22541d58bb70d064cd4027865f25f601943ef858925b2489ca7187b50d0248e400b937f1f5e0d9409a83e101661e5c66a8b7c8f2f4cd43cb924d17894ade3af8aac978b2d8459186ef178949366968af5256e2d42887d365221d1e5e66a8b40806b000c01a87971c5a1a8c456860f0cf618340bc80af176254d28fdcacb158247ec564521d968a35245465211aa4a2c027f9c6a717a2431415e88e48f2f00d40018797112a330c3bf87870f0a1d4c90894011fe62ce4565889129393fce406921d153e2bc457c8ff315dd4876052921d15862244598521d91863224360924d08762c3a908c8a123eb40b4a4590c48f2f000c44a8796a0fb127ca3281a100ed1e5e9ad9211006a000c3a987970f221e349978e37190614a483e8afa8a5314a4a204c8396022de459e8b7111861bbc44694948f2f4d6c908803500061e5c3c5935328364874a4e91f52436320a9a9d42f16f11e5e90880350f2e4d4c6628bca831f20ec65f88ff031e1ee49f58dc4a93f2b0cac68abe8a5320ec65f88ff031e1ee49f585291b8a438c5a2452995e214a46fd549d814a2bf28fad21d23ea0294a628d35153d52566948b4ca85f484401a800326a61e2c5808b71159e2acc6c68a310f7232fc58b5353a4224d4ca0dcafb159238d40005353a43a02944e3521d911e22345605211806a000c3a9935b26a648443c8941b243a4cbe57e8b6315ca3c7c5a4521da85e4874a4a5211a6b6000c01a9271265e2bf457288c3088e48429a9c003006a49c45bc932f0f22506c9a95495a8824e4290ec8ff243950bea17921b28822bec99e945791863222a20c80d28ae203468a542fa4e24d4e5959271167a4d4c5a6532f800600d49388753265e4d6ca4e9405112a320aa02d27111fe0eac94c53ff95ea2be47098afe9abb1eec6ae532f800600d4938941b24364cbc44b8c8399062bec54f934f15a9320e64193db96c22aac9a78ae09907530c58590351ea2320a997cb0109065212938c8fd19462f4494841b988fa3c7201ac1b915fa4d6c5728447006a2df445e9211a7b6000a881c37d071629fa0dcd41b0006440c3c38785037200d43a98897242149162198a70a3970b8411e509f901a2e1a689c80d16e11c5e043828700a2472a285c083213d11e62cb88048373000c0dc80350f0a225438b875326b61e1c76b93eb285e11e4a20932f1cb24ffa23ccb4b1c422d920dcc00324e21e4428580350ea611e47ac88951c5e4e449f581b91942361223cc003075e1e4401a847920b25254057867709922014305924488f3000c3c88895075e00d44d3940508f24d240f99373114e18343509265048245c4a6c94cd1a2610b223cd0bf019e11e49325405945255ac287539baa3a2bea938c50b000600d43cb865526b64e6c3fd80af134e52dc30686a124ca49c41d5824111420d2415a8497093e06840e35271a4e24fac9a885cd29ed4e6e01a879700064e6c05784cf100a0af44549170a73700d4a0d80030f2e1954a5b860d0c2201343509265019e22a49cd834922e20ac42d893370f6a15242b68510a7370af40fb933726914d6e44b8002a55f004ca02450b80062254285520f84823b266e384988a174abc00191030f0a00d49af92af0006440c3c280351eb24d6c90793eb0a162224764450b8a16337a907d20f16954d6ea018b4d2736120c9ad52af8006225488180350e2f000c44b87870f0a013ca3188a9114e533c95787170e4607ec913856d0ace527c034808100fa371c065815123160424058549f906e4e9a881d41b220552765bf8ab31f362ba2a2bcaf521c62bc26f7cb6b16a218dc59784bd1bdd440e881803527672e1c9b293bb191140a60089028a20700d4001910327634ec4580535389062812803c897200d440e44b900720fb4cf483e50078b9a120ca704035800600d49a94bcbaa4e2bf201ac0030f1a) (ReplayFast.packedGroup 6 0x39b2679caf315f22bd49cf8a8115aa1b048764bdba7e60292538cb3516122b044d88a86918f4fcc4638adb15ae2ae453f83e32105231e9f98cf317b6231c5858a7115052f6e5618bdb14f9231e71788c707c6420c54448c79cee2a4c4638d2899e72cc46798ac0a6b7522c3f68c0ca6a72c4c5888b0b162a231c7c14e9b9d362cc2053c895014d4cae995875f0eb62aca995cb2b0eba2a8a945c29d040209e413a8303047941fe5798b3916622a1c56d90f901d247e2053c0a729ae029c83f8b49169a4a2c7c94cdf99be2d2a945c80d251541fe44b80a720fe491c57c507f814e4cac053907ea2e70804a8a4ef19662341e9998ef0981717b4683429d83f645ca0ccd24716cd029e01a80a70332302c1d5829d1f5e1ff435b932f8b261c72605c89718153c8681d8e209b9f08644ad4cf394e22a1a605cdcf160a2df4679909f181533ce6e78b5116822dac31b93e90332029c01a93bb1e421f6c370871d1fe212c46794f2196fa4fa45c186f72861373e6e78f2125f72be49238af49e434fa47908dcf25f64cae9238b62a5f7373c83fc8b7248e2b8483f8b66a48f1b04a6f8e20a3fb196c8fe52399f622bfa6e7c199014e00d48848dcf265d44263ed871d0dc23fc4870910915022bcc57c947f273e243c55d5109a7d20292870c9031c7e0c3c29d886ea09b2cd478f8ada9fe3196c7e04dcf9b9e2be457a8e1b15fd3ec63608d629e43539c6748ac29b9f00d4053819912064fa46e783b71f82196c65b830f014932de98a86770cf6511465b871d1fb21ff4436893305ca20e26e7d3e9014a32ee481830f076a4c5433b867b196e3a146fe849f0e3a05ec3fe46e1a1c20e7e3ed871d0e3e51147f841999e42066459c847d11124caa0ccc39f280606645798af915ea2bc43608d54833300d40cc8897014e1b8465d89fb875e494a370c897248e3ec230dc7db0e3a1c7ca22820303f6489a2afc0c70695066644b819927d23a9c45b8e371f6248e44e98a1b14be2d145878ac715c22d9c2f0843b06f6313c6e74199873e3a9c05380350abe0d4c9f488b728065204926810d0dc227ec4e98a1b168a186c5638b23209a1f6c0cc871ea09b22dc82649fba7d248e2370d3e913f62cd22afc8b70dc2157c57c46e1a7d202947d886e121c31f6c38e871f288a07fc0fa92269f6322dc59a8b31296a31ca0ccc1e109da1784442833d1aaa188437c86fb016e06647d84d1d84022902602d4451493538c08887b4873f22dc1cf8c048abf2bd43608e72873f157c8848d1d0762225c1cf8141248e2c3c57083e91491347644b8d1c873f0e7c33d4d1da21222248709247168a2c3c68e8ae0a48f22243498c3d16163c7c56b5109916e34865798b3516623484584455fa7d23a9c052855f12123ad4884889721c238dc91c92469d4f4fa4ac7455fa7d2029c01a80a5249a196c1dc804b1d6a225c2af86e10fb63a9c899871f0a2207fc2a7885110c61ec451e89548dc338dc9f488b72a121b849f393c68abf2cd4598855f298549369f4910921c248e430d9247a9022c3c8418ac6a4731a4ca8d50e1951a43845415109966a2c24560902b150d435e68e8a8ca00f52d456d8b09150e0e0c59a8b09139e2a1a7eac42b0a8e12b42d98510867f0e2c19f4d1d886a3472756c37b06fe2a0a68ec32121ad0ce61c48338873f1a045db8589248e442435b40a7814e0e7c689cb6b16c23f545b1439f814e4cd41cf8d1d16f9302e9b28dfa873f029c44a93b3014e4ec48038d131c422d1a053c0a71d5a2be45b5839f161e0fa444b867b15c2050452449fb981627ea756c8951d59429e15d80689d5b0e7c790839f1d5a51fc3498c0b9612302ca734ead873e4cd444b93fb1aa7525457a455f8d264f8c6e08b08873f029c99a829d0abe0de41da839f076e52746a98b6b16c22be45638ead1555354e44a924d266a4d4c349935a8abf029c14e9335112a157c5b58b61166a2d8c8538b450c363e0a2afc0a7112a00d448188b50c6a0a7499a855f16fa11f4a4e8b4926aa0c3c7148fce8abf00d448188b5014e0a7499a88970cf619dc71b855f29ce48e432d8e851aa64bec5a05239a66a48e4a1b455f920622d42af94410cb60c3c7428cb7093e12740bd81a7085e01dc15d82708abf4cd42af943796ea1bbc78ed3bb2861157e2af949f1e3a271a2afc55f1581354e45b8693249a0c3c6a952398d264934ac5830f0ace15b42ec886f0f4e21b22afd335168233a4579429d920600d41d58895116a19ec33b9239053a09042b3858b0b0a157a91cc65f21ba0d2c12085670b16175c2afc55f10ca21bc16c8838a1bb02b40bc80da982b22dc1d58ceb053b0d2c09693a9034e1262053c0a712061a0c99a829d112a3052818c88325a9305605389030d06305444b94b726664cd486e89fa982b029c4819437206230541d883b9283d30560538903176e1a0c01a8897202248e4a0f8c150096432c2a685d510c6144413c801b041548e65db9247006a0d2c1a481870d6e165c2c4858f24721a049d4808301020674088813d0f6a20e44348267062150dea1b903195ea1b049dd9030a86f1a0c44b94e0a5ab2f241a549fba9862bca104cb1b292250da053c683006a08240538895112e536499a92d5298a27ec14e54c587724ccca6249fba83e0ec44fd54e1a66a530c31a8c150cb64372053c8b50c6a)) (q (ReplayFast.packedGroup 6 0x21e409388730dde348473686b9209a3ed4370504d90f23aee84f88f09d4f203454a4e6d8d72322459e4d21865a34843c58e6c9a431ae41968d210efe39b610480a49a43500c80f420992060ed41878ef90dba06bc75d41278dde21e435c832d024e2bec1048c89160108269ad8ea71609049e7a186f70dde21cc19681271e8a029410494d9168e2d2c5a887870fc64f8c08887b08413049c43c86b9112e3d4410486e199122d9a104c87918e5049e37b86ef10e621e4196820926b638bca0d88970f1a049a104c32d1a4202943c6820926a639b43708b831f6a2d92736cb75281a2d82104c32d249a0822726ccc3243638ba673c86d1c9a219a237c46f16722d248268afc98774074589446fa75a1ae42378c3b19ce2bd4a2b8b4c99cf30ec67394b5243639b2a5acb0115f220347108b0499cf339c826c8912099339e61d86b915e6515c59e4c3b998a1ae46738af5273e2bcc57c947f0c6e243c5408c3b278f0edc32d912299cf3314673832d27d24134a858b50a09b0c6c71a4ce79662225c8264a7180220054538446fa75a1ae42378ce716022bbc44b93b3901a465c56a5211912e4842673d3ad08de339a9a9c65b00961e447bc86dd035a068c74f4f8380220054009899e99cf1ae4a424a71802627f2237d3ad29ae1ae4196846f15ea2c145798af911fa18dc6738a8114e230ea673caf915e62bd447e8ce70d06475c7364e35918634a2538d35b0f16225c09393b288df4eb453888910636535c35c832d1e8602943c68e35296a23f49ad88971d6a3d4409393c726a64fb447188e707c631f40bd867f0b6a20e4726886d05d211bc1bd8add1f062b8aa5ad01d163538d6448832d04124d6c05288970f1a049c9f68e72841308245b54d6b87c635aa538d4d716824d6c5988e3514e14d6e47e877f26b538d647e832d1c6a2cdc052878d1d6a225c58e81272b024392538c32d112e52d453854df8b22176aa6bc8cb065a3a9c445831b117a535c69494d99196539c61e8b0aa9af1ae480e8b08a98b17ac44254c3861207fc70b54b789a201a2897c54f225e1542a18cb6917121a4c1f78879112223529d6c035167e2c0ca1893ac98ff175c63f549f912202fc34a85fca8632deca18934b28ad52764488f8f180e2f0c7fc80bf0bf9301e3e681ed180d50c65b48fb5171233145c253e59712029c5b94d9d912236725ddc03717754276448909c877f221c1df49279036249a89cc04b2271058e00b81629dbf06bc76f48e191c23c6a90bc781242d48ee3c0923aa487106c92152f3875a4bca336c5e30cd949de41d9430999f4c146674be786ba03bc0768be69b3b0e246ce4bbb9f562eea84ecc432139438e3b090e29bcb22346f24d039122340a7c1c88d1f053ba677480689e93056c7a451398cae44e2818c8772061058e93b816285f3458ca76408f811e0be2972c1a527c9311600a8c449dbf020497248e191c23b7a92ec06724b945664479158a28f18dc8a343f1910e0fc27b4c4551ed152564439556842f1d6410b5491910e552a8e0c88b23813e3e4468f8ea8f7019ca3d426180ce0982a40c60b2a694b3e00d92cea8832304618466d917619b208ac645022950de4449198a45f18fc9174de1878a37827e8cccf1fa1412e448904a841b1a941064079861201e2a18c72727d549562cb92549b4b18f46d253ff872632d2313c5b90c4d482e042920aa2f7182c8bd5137895644da8b1c2bf22c5385e1d98e16a7f7399426053e7811a023c23b53e38fc61c7a9d6c035275a2c0a9e6c443103e23e29d6c03516324d2c80e4c058fda238a463c7db226500d644a8034814f1f8c38e8c050e3d00d605380352436231c9d688971cee2bf457c8af515de2b54406908ea75b2c0458b923989064072847c6c1232d39de4618e768e2f1f8c680871e85fb0bf43f1871d0e3e13440ff8bd12abd0bf61dc865b112e012c75a921b1faa1a9c3548bd111be236c17e95230b621c5c2a8842b0f693f5632d867720363f52772c8dd1dca431283ecac714fa449c55c505ba79a2d9a736cafd15f248e457a4e518b161ffa01ac0a7006a23fc4638897275933ce101871e99072a4453f8a8f0eaa541c6c348038eba3e6a01ac897006914a63ae8d0a806b029c73680a7006a1a9c3548529186e3032294c0a70d4e231c01a8cf30a520ec47f9905b116914a69f693f30a52225483e8e508a53200c75a889527d6345471b8c8315fa2bec847852899e7029c4638cf3280a4eb644a93ad27fe2c02679c0a7006a33cc83e889527e64fb4728507d97a232fc15c82bd0d4e30a41da94ed20fa09c29e6cb3d169a2a54574848321bd33ce9f688c7112a33ca8efc7bb1b8933ce6798e779ea24eda463c0a7006a23f4463935b112e049e3ee88fd11ca475c5e882b1177a4f1c44a82b71dee1444433882705764f3473b8eb50cb608ec45a854d024e04bc3da81df0ce602c401c4e7791fa475c3ee88e517a2225415b8cc519e63d44433880723bd231e44b80a724e223f401a88c71cee4f1c9ad889527674fcc7178e3727da4ecc5798d2915e94f1e35386a917a231f447282b717b54ece9f98eb50149420e8d58b62918f22544634bdb90de3bdc2ec48c7814e49c471b8cc511fa00d46798f5126b6331493888fd1cee1aa45e88c7d11ca0adc15d8bdb10ce3bdc41c82e304e20de44634e7791fa) (ReplayFast.packedGroup 6 0x1bbc3aa8c19047e41cc39a88971f5618dc6ce8c8294d749dc3608d4d1a7229aa6a6c6371a9a1bbc3aa873509de361c2f08c19184623c45f488bf1fa5278e3708fa916ce120c4f18b7885fb1e449a982fc93c718dc53789e30bc2403e30e84f109de2f9c7e24fa98dc22cc459c8b35167a20343608f1d16112f9e18c844106f62f9a78ed1971f3d39b654493331b390176370805d18432b2c56491f115a501763708035078a344c6108b5116fa2d044f58a7716ea2e1c9b285e10c6e187427884ef00ba39ec5f48897117939362b780d89843344ca5786931842381c5884c218d2630847038b1298433ea46c246e1806a1b8447e938d22bd1b8691d8f1d27e600d43708b7d16822dd499d93890ada3084341867f02a64b62610d36514ee27ac58d8b6b16a2225c7368aec8dc322dc72688b727e6308497d85e1006a0f143708b630dde49fa370c8b70d261b847d4c6370d2622dc9cf904518e53c7644b8f1d15722b0c5638abd1b822b4a78ec0351f521b740d481ad035e225c0c686b927e64b545a88b6b16fa2d0458d89eb14ee2dd43778f1d15da4e24736829b0d060a8c2b78f411dba42c480780b0a5ab22dc72688b727e6308497d88b725aa17841e286ef24fe4e7e45b89b52086281c5258c731c420b447f184509f533ea491dcac3158e2af45698dc11f413ea69f9803524762d445b58b7d16822c6c5ba9365267621f49c48fa90c6e178453b89eb088239b43418bdf235227b40e7939986f610fc8a4835d29aa1872736c4410c6e178452a843f2292187410e8e6ca6772df437788971e3948ee45b8e4d184222dc9f9923b25f72c4499d8da0a47722dc91d92d5962611f46d0523b8bc21bbc91d927fa48e3842926c8f511e210cc4038f72a48f22dc6b6523b916e26d47f189e09843225c610520f9c0e2d423ccc56d0f324b628b4d3891b41455ea09936511e13c765a88b4115da3c3e18c8d289c9b539c6d08b0a9c6b39d404985f5258237048aa4d218102056433d86810b123c3c5db86b707ba061c7a48c3b0ae6006c14c4c3b8ade0a5403d4c219662305659a8b091682370456d49cd9b0a2d1a45ed4d115d91cbe1c08c84854b1e1c8564127a9922c4201ac035167e2d3c5bd8b03171a17849a588c3024e1cbc4784127806a2d3c581812715a222f49a5800316d20a944618b3f16f629345758393053a279450288f111ea3ec406f8b2d101a10cc5c08377170a1f6c4e389cc854b230c59f8b8d16f62dcc1528b89198a261e6448b84854b2d3c2f088c320862da45178a730d26173415288f10896207c49889870c3a43f439594910b9d2f161d39252938f1e2492948bd806a53ea30dc43b2a410b563f6871f247654f20dcc201053a066613c827505aa08f201ac0350d72390c61d81270372066472680350d721bbc37b88bd16ea2e0c82683ab0c3522f60938c3b033222f444b92fb006a3d147268f430dee21cc4e38bc529ce2d2c70e87b9032654a49d38b9b0f62159c08887a4978b00d435c92471841271e01a86b91a4122f60938c3b033206e43778879006a1ae44e388971179271e57a8af9182a2bea45ec127187606640dc88bd0dde21fc4398879138e00d435c890307561dfc45a8635178a30865268ae0978b1a4ca1883e125a9271e5a38ae318422d8245ec6ef075600d49cc8b370c371f6c463877f0e3a1b7430d84d1035e09048ab41b98332393401a8abb15862b1c71a8f2115a5066601a86b91c8649349d689c7033252d457a4199912e4eb44e380350d72066484f8dfa833300d435c81b9006a271c35c88bd191206624e3c035178a271c764c89715a9305648183ab0efe22d47d88e2111ea2bfc40384330fb6186c60a853b0e39271e57a8af315f218dc9cf86b9138e4f1c5eb8a80978b225c01a86b903724eb401a940d0dba16bc2de8f4308d2305499a8bc51e3930563bf8903075621943f7920f0ff92f16a0680351e8611a436e85bd0b5e16e4a02890307561ae45e2877f041222d477c8865061a1fbc9628ec8978b501444488bd0bc230543c6878b178a2e743cb4c15a80a2224a0680351e8611a436e85b50b7a16bc2dc890307561ae410488b51df221941868ec9278e4b145e285970d26305433f4ec98c6a45a493f859507c23b24034540da80a240c9d683ab006a06bc0d18897093212741f0841b04821064a259335281a2d44a738cd4a81b4cd4a068f1ca8af4f1c54c544b8efe1ff438e84d1288a164c151540d861e00d435c940d0ea61e2c42793212b09503648188b50c6a222493f93c7281a2f1293fc5e1286249fc5705431911250363498cd4a80b4eb444b8b41117a00d435c94a911e94eb6661921b2809493601a86b9157638d4a2b8ace9c6b33149f480a50f1a082261dc0350d7238d461d8afc9c6b049c71a8abb112e2bbc01a86b915aa4934a258b00a49b00d435c92712a5e2c12884ca8f17ae2b8a71ac035112e1ae468b4127824e2c0c5bd8b3f275a38d437786f716e62e048848f4328621f8c66281932a5250b4a824e35824e2c0c18d8b3f169e224471a5109824e53ea736c21b1b253486377887919122dc2398c731190911be5028af08373293456e4127a75a1ae4237812715fa06e47268c3a8373049c57e81b916f91b866d08b12824f21e435c832d0dde1bdc0938e4d0dc22bec57f88f1101a2c043bf91088dc3))) (q (q (ReplayFast.packedGroup 6 0x95402f82fd1636205c81a8b15022a301a17ec05f0c6e0bf436088b7136a32c47d042fd806a01740048255100e017c2f0909f26ca1dfca098ee3180e1f6c463910b0e3e2e6c3d88e7509ae288444b8d2115da4d4c7d94255900e4d6c9f587e304aa1ebc3d89445051a0a545ea42558fc61e149f1871d09a247440f3d2812a3d072e8588298822b12c48dd40a9a6ca465a004c05f0bc2017401a8009157a2c3c448863701520454550875d162e4d6c58d89b90962301c58a88970dee22e46b68ad6822b1d4c587958d161e18dc2f08b07022a196c1dc93530d82279430e8d6301be138458a81e71d3e231c9ad8d210395045658785e115061b0487689e081532c3c31b8a4b137e2af42f086c113ca48cc30e84e101522a8482f889715ae0c641be80ef043203b41ad844d1b2502a6583878501be2c3c31b889101522a0c0f3865b26b6426425889b8815303a44f0400980be178402e89b31076002456386370d822794919861d01be2afc2708785022a1d740548a9a822b20ec08a8a9b112e2ae4a8c8147870208644408c84822b178456386c124662afc3c286370c3a13844f280df0153079c44b907c8013017c2f08035112200245e380a90df23062004c9b300121d7402f88910bc218dc621811514761b0430e84f109de2f9c7c5411580be178431b89b300121d6c3a9883b00ba051c08a86c113ca187406f84e11906079e1dc804b0cb63a7c84c854f0396134404185da828f017c31b89b300121d6c3ae805d0e02045461180bd071206f46a4844902361a4468186c107d504562f0863706320dec3608c850e5a1872004c00904aa02a652f89d3006a2f1c44b8ae120862f9a004c05f13660174054958d0e0200242f0863720e62244621949f04aa04547c5814707960e1c179905f0d220bf40f38bbf0bfd0956277948c83cf246c492803103ce095217ec70113ae130453a897d063e272402c41479f16417c3e641158bc218dc4488c4306320dec74a8c87063228ec2fb40098bc218dc8398891188602f41c481bd1a920454224811b0d22038c4eb958d1a06417c00440a980be563444b805d00be17844d9883b112218dc621803519da1cc41dc8787078a02a456c82fd0096196c4f28ae701be342c74f81cb041e020418a40a98bc218dc83988911886527c3808667063210fc74a8be90d061a4405485ff0166051c88685f78d8211049cc41478772012c9a9865b0cf64c6409d40a99d2a17844eb85f7098200244bb80ed0152252c0a34be99d2a1f362f0863720e6224462187010bf229544eb8be88e6324243e68eb5112e1cc456c4ced847e18dc3808ced017a0e240de8d490892046c34889d72b1a340e023938f098133b644886371886178451b86c10c3a13c42778be71847225c53f4be9921a25dc9fd4a758e02002482f8e951f15275e27784a50e6926ce02e8a7500be178402e889113ae017c44885e100ba18dc6218be913661f325f4c89111960fe434991bb09622fa4603922511a9301e3bf84e297d3232c8b44a75958e2b3c9ad921493af2d9c9ad8b6b1c221cc618c837b0e62491a4d9d35b14de120c80747cd94ee4d9430e889709e213bc5f38aec8f97225c82d405f80ba2ce402f880d16122cd43608f1c8dc31a6437344a3a05a522c940405f95822c2459e935b27d22cf49ad8b4107f21dfc25195810fb61c7c0f0805f1f3d128e59a8b3d26b605ae7108b4080bb1b8402e8acb15862b045638ac9159e178431b86c10c3a13bc27889b3147e279473d8be91f4101767d4805d16222d8499e8b470c6e178453189d716da187427884ef17ce3e52075c43311f102d63aa86370d82178430e84ef09e2301c53a949d293e279410b905f12522e7c075891480bb01745858b130dc22c5c7d48b0f0c6e1b042f0861d09de13c452589bf13ca39ec5f489e080bb3ea4370805d27e6128c4e58a5714262d245a28b4d0dde1d54406816b1b8a1ee43e587cd19da190c25e85cb0eaa1bbc6048e0b0a5607942738d030d061a547fc88e9124a24741f0890d016a01120b5c6e109463ea402e93f302d5278e2b3920513c529ae3c8804b0cb644bc7ea49e3a32228020b5cb4d169220343aa8a1314ae272c60389e3154e0e1c0f582f314ea417c0b58255096e551c5e18925123a2434018831f22c9278e5a48b4d1cf6083c58f823f0f22278c02583b926a609d413b8fd5056a2f424f1cb451426295c4e58e6c89473ea402e93f313c629ac5b1863718462abc1c38763094612f40f591591aea35941f0903c89472abc360914d0c6e299c51189db0ec60bcc0f583870bc229d484e82550c3a02dc05e80311236247487f925909464f3a611cb630d8218dc51189db27e608fc61185cb0ec212f42f084490bfe14ac61380b7008a246c87f890d03ca3022611cb63164e1e4411f86c10c6e299c51189db0bc236744f2861d1522037c270804b0772196c70c8019273929ae7d493f3006a29ac5e386ef0bc2306644283191c2129ae4f18fa927e629ac3608f5b0eaa308c60c8a3b070e3cca60cc6370bc21b0430e84ef09e22f9c7c5838705e607ac2f087550c6e41cc53a909d293a095405e8ed894d73ea44f193f314d618dc3aa86ef0bc2308c8868c191bda27946fc8e7b09de2fa4641c89715b129ae7d489e30dc20174289875527e6308c53582fd0d82279440685e10c6e) (ReplayFast.packedGroup 6 0x39d42b681930d01002606c800916962d24585889704a91196100935684ab33e456e400981b22c2c004803504aa2d44232889715ba2d245a38b31168a284c52b89cb13ae36fa051c8850bf20c9419180a293af22243e987d5088222dc4798cb1103e5552232c0d9006a002412a8b51116e2c2c44b8add08824edc3bf88c7180e1f6c4be8be913721c7c960815905fa28041e78be7068a2fca17ec4cb08ca559a12ad27103ce275c0f39271177d036600482fd24e2036412a816b96722cd4ac0816a84ab095400482fd24e24cd406c89df146b2db45bb8b7d08fa388a4efc00905fa49c406c9389112e095441d89df161e2d9467b8ae093bf4e244ef919f27122c6c65c8aec93bf18dc51a89df16ca1efc5b549df946a17845d287bf0fa61f5434986c1162a277c50293cd177618725d2d38922ad28d65b08b7526fa388217ec0d904aa0bf46898779a7124fac68d42fd85fa00d400484130ef2005c3548bd103ee0d923bcc25505fa002401a841326e6225c5d280d9002e3244738836503b645f429ec4330ef10bf612a853d1a26225c17e47798d8228d239ccb6116ce2d946ae8aaa8a7b00d4004841301b214f40ad91a30b3642bc15789e311c914f601a80090826036412a8779112e4e1429e815306ca081c15e8c9111ca1a0c9e1888d174a18dc4528738974b2d8c9ed8b66946b4fac47c453d8b360f7403380632a9a14f23bcc03508264d5c0fe8bd11366166c64885950b16056433b8a751e81036601a80090ef203644bec29517d24c7c412801302b20f7467d91748e73352c51a40d980121de49388255006a225c5f4873901b2056c5d289f901062f9c5f980cb12fa22945e988a926060f64188942f241125f65f48ba50106056c5f38bf3019602cc999933522ee019c2b393212322201c3418d2d17f5036639c803500121de45f4889724e2095499a8bd50ade2f8415180830d062edc06c820706223b74a1191752642164c4038a290a1e1e2ca1788a5146a02cc4be8bfb96722cdc56d8d7b154925f6696863716c62d845708d7b15551ce601a80090ef22fa444b927104aa4cd41d7873912fa056c5d2808317ce0f3c9998bf326ae45dc05987df0ace217c3418d2d18292e960ad846700222e941ec916322650f3e0ad808317ce2fcc1a391a31dba0f3a5f9c15b01623d547a44be7818e03d4058497d806a00243bc8be9112e49c45ea8be710f6178459a897d16112fa64138293263d2f9e2b780090ef200d45f080830546036435c8edd22ea164c51484e10a1e4d4c999861c81532c6c0548aec97c3005423392d900ca559a5eac07d00fe01ec71a4bd382b645d41a1856701623d5434049f9aa9a081c15d91a292ef104c4bb9303254201f403d91b88ef3095401a800913f20a543bc8ea903be2f4c44b823b05c20b8c6474bd3806a4d5c207841122c62f347a281ee8ef300d4004825513f22efc99a829503e607dc44b8c3f0ef21ee423c858b17fa3d1433c8159138a3a441f08e8d26a12efe14a8017082645f49b983dd02a62ec41b29207187d27e601a8009112e275c5ea8bbf06920d3c1d890dd07ba0f64146829308ce27e4041807b241220dc0658bd300d12efe8ba840f0ace27e49a4815b177e1a040c9952897ab00d45ea82072a9a0af415d920707ad2f5601a83af03fa27e49a4815b177e3bbc1e781930dba54a476e856722e92efe402847917e50f3e0ad81ef24421a041e78567228a0d2a4fcc56f13f2201423c859523520a8c53acf570db927e62b78dab266e538ca16901093af104c85289d713c722941a449d793ae081c15e92072541275e0fe897797a232443f48ee891731fbc73e443f80ca018c4004255806a002412a843f11721dfc44b89b912ee006c0fd8c0100ca508c20881530ef20f641478467010615cc8f6497793724e244bb89b29373018c1018c00936745d403481530b3525de3f7897692fb32e456d49778e3a161c2658593232227d44f88cb913f122e621f80350012095444b88b9161e2b84220897691734e2436091f2887f00d40048255112e10fc3bf88c7180e1f6c885871f03f6080c45c956722ea01a423284671dba01ec0658f489173159c2658593232227b44fc89f11b8227d221fc009006a1cc412a8897087e1f34ab38433110225dc45c8b09167a2a948808a8692ef2f1c9db48b98bc218dc45c922d152122e645c8b171d462c6a45cc6370bc21b048478bd71d4d22061d8872c8f9b1f942b394e32a5236aca16855d0d02056ca9b47318f0e27ea396d17522ee0d2c10180d100d117de3c28eb289e30ec4759443f95c20bf6360944c84ab47d420981e7112e095446d86a70d522f447b1836522ee056c8d188af18960a14a49872484ab104c6488c370fee1fe40a98779189642bc1478be108cd079e3f18f6300bb1c8c057871e801300245618b0b00ba539c907405d801201745858b49006a4d6c0f3844104aa29945a542558fc6095464c88df17a20a342a192070ce60f6a12ac7e30792087c4f1928083cf00247c941158eb63eb202fc44314c9002602e800915962c4c01a805f022a2df423e8e06822b201c9ad93eb0fc61ebc3d88567051a079a02fcb63211e3f2a004c05d006a002412a805f100e20347fd881716ce2d943ed88c70e3e442c3d787b10bea0abc0ac8c3b2642348476e81ad17f5017e01a805d0012)) (q (ReplayFast.packedGroup 6 0x23a42cc928081d71fdc47440d995423e6c58a40b58b2a137a004c0b516922cc4004803501b22d1c0758903198a2d440c78ac31e32101c1d58f690696064c5a585290f7e0f744cd90dd278e2c7a0c9cf1912fa08244fc8a012a9a081c3f08bbc831f02d45a2800901d633145a880d9168e2cc40c791d91695063e05a8b45001203ac6628b51116e20ec5a480d9168e284c2358035112e2b741048aa703d61d640f4837d0432093c6c382171d8a207404740eb816a03645a38b451692002401a8b4d1b0a332447f921b197e103450c818f16961a9c5e88b1f05724c2c56e8f9b154e0ed49538eb5093e115c89640d9816a002401a8cc301b23c6420383ab03f6080c075877f112e240c7b481930b3626cc0ad87ef1402132c38e4193840607ec4638c070fb64b0417e83cf00f503ae05a8009006a03646618b5116622224a738b4d19be330c5a888b70f9a51acab340d9816a00246618b51116e2cc444494e7169200d406c877f01d6561c5df88d507c223cc21983d707b228840a98c0081d71dfc4638c070fb6272c885871f073e4b0451088b908ae05644ce40d999862d444448b4d19be330c5a888b70f9a51acab640b581d600241d58035080e0d2c05980d9016a331499a819316722d8c23e86371a59064e0758009006a101c78c80b5198a03640c98c7b166a2d04aa688b7192a0f5a0c9c0eb00120eac01a8407069602d44818f691e3203640c98b610dde07c42948b6507ba205c86e90e5278e2c8a0f8c0d916c200d42f0800901d63c6405a897d03e20be41038cbd28062c8c0338de4832703ac00483ab006a101c1a580b3016a240c7b48f1901b2331499a8637081214a41ee90dd278e064a294cf172a99102631b83ab080e0d2c0598cc5266a0be40c9cd1916ea064c59742f98756101c1a58f19278e43741ee82092a99064e37787570cb903ae06c8009016a331499a8409146a102400480b5198a036401a889701d631ec8d78b3681d74e2471793350bc203ac5638d6d15c103ae07582f90d82281429493c71c42205c0c94409801202d4662883b0f3e225c29e877884133314481830f0f1a0ed410493150f3207bc33d806700c61f842048159221621bc24f80750bb225540e347799446299c59c8b6315962df423e8ae50c6e22dc18c89e513ba38847628c7306ae3b1c410453d816a225c06c8009006a14f463d8ac1166e2a9456d837d06321de49e394988ef32b6c37790c3163914f605a889701b20024662883b08d600d429e8ac714362d845b58ae10dde0c640f88aab26da07ac3ac837d042e07a4127835b2b06113c04741f1998a240c187878d076a082498a8bdf235227c40f7829503e21f84a3d453d816a225c06c8009198a00d407582f90d82281448185290f161a4c31b8e21100e3f3c186932100ca3c2cab645298f2e2afc45b8fe285f318dc57186c121be2a3c9e3901e81d718dc4ef40b5816a00241d58035080e0d2c05980d9275a05ac44b80ea82d752bc6898637266a11f469640eb81b2002405a93ad295e344c31b83ab006a101c1a580b3266a346400480b5275a0364a578035080e3c645ba9365170e2bb484f87551bde4cc40b5954d01d60f5a126c8e1143102d606c824d05f24f2c68994af016a4e248cf42f9849a0364004803511fe32fc2068a19204a2f4415c930b0a522d8c5b08b6717ea420c87183b505f22c8c24f84571d6a071a294c009006a093447f8a190a7a2382126c0d90012486c68994af016a225c1268b6d16f209563e48dbe849b22dca688ea316e23f8c56740b581b252bc68993f316fa2b4c5ba89eb26ca29dc5198b87213e3d6c5978897117a43bc54c80b5156e05ae9a9904714d5036600480351986036478c8407075607ec101816b0efe225c4818f69049a166c4d9815b0fde334438e8865099601fc41c424d8efe22d410181fb118e301c3ed82fd26522194403824d1c4227c41e785f4849b27b41e78e7482d7002406c83ab006a101c1a58f19040639fc661816b049a1de459c424d8012330c01a80d91cfe3c6410183ab080e0d2c0b58ba5016609545048b6716ca2aac44b924f0a5105ae20387cd2ab201a4418843308ae11540c3816b1cea3c142fa416b8ada19fa06cc00901b2330c01a89d7177e05ac44b877f049a2d8c5638aab26da2b841be895b10c203a43af8a8d1fe22c8a126d389112e4fa431b89df049a276c5118a6715962ddc5728e211cd6249a126c8970c6e277c5dd824d278e18dc2f086c11f625442126c5e10d8248cc1264bbf8012240c3bf8cc3061e0ed41048cbb1fe232da5ddc8971c362b9a4efc5e126ca2bb488790ed28ad275e3bf8cc3118e301c3ed84b122161c7c4e5839f144222e426392852346277c5dd91bb14e2275c4fe4bbb8bea275c4f849df9cea27b44ebc4571e05272e481877f061e43847ec886e83272a4c86f8ae681b30364004803504aa064c63d8779967a2cec552875d1a16225c87c425596c64d845bc41938012330c06c938927d21de45638b651c221bdc78740d9801200d43e69285198603645be88b7276e10ccaac40d9801200d43e692852ab210cc9db88b70012330c9b2909f11e20024661889715da427c5c3819301b22ada0c9c87904321d7439b40d98012330c9b280350f0e036486887e5081603acaac40d98e3e07fc3e6928500d25564745815308ae) (ReplayFast.packedGroup 6 0x9dc181848f091a3ad409a8eed0ca210dc2489075113e03dc01d84f725f9124632880fb113d10de1d9834b0096049413b848d026a26942478eb506060c3c1a681f328d232d4248907501ea10dc01d449189fe1d441bac82d267d04961d9834d03e60d2c2039469196a494c0258257024a47f409a8eed06ea1244115874b0e9e4bf48ac906708d201d424e85d1120a152c2ca8f7089230ecc1a681f31f5904961d9834d04ae07cc1a5841b0832101ca348cb524a6012c0e184911d6a049409d91390ca218c43308229113d198603a85d10cc2152c2dd8ebd27c119862158595244e21bc99f463180960ecca34834d03e6095c0e1834b0922049409d8651083644e49298eb50832101c51e822b0e961d3c03a8bcd1d7a19842e890010b7d049602581250c6208ac3a780750ba2153a318c375047a02141718ebd073e18c4288801902153eb61d9834b0832101c51e841b196a012c8fe89a5026a0dd411e82e3179a3eb459f51598766012c01d945f1d56123413b506781ea070c755443789f64bf2175c2eb086e419a8a2c76f0e3942f64d380d700ca42f486288b10695450e1d58f6ea25f1e1432a9218a22f035c1d8865924c604fa887c31105a60b5c1eb50e1a1c61c7404282d921c22192871c71d1dee21bc870c53b1fb1435e47e800aa1a702cc2fd50b9883a23fc472509d91060c9419186210d86364a84cc34b22ee035c15e8068a12f336442388e8a11f1a2c6a45083a1a21c8c10181fb244e1624034507da84e4b1a839c11f0c65417e44c8b8ea0b71dc43b050499fc62cfa1c1c383152d3cb63f08f2d10cd411e00a92aea08b1dc4856503d83fe3002816c7c50f8e24a24d0c0150022004c4d050258f9e445a5fbc1c317ed404e3c085d89a1f2d045798adb167a343c5524365a8460d927d6cfad16e507c60ac81f094271fc443448119022284a808ce17201f076411e5007872a494a7fdc2af0531361e0a98c36942708746c349ad806e00cc4d68a129fe32e1479ccf3915690b065c282c116593f8e59684bd16e52e9e59a8ba716c11986215901b1faa19842a3496f980207fc03446c38d8625ba7ead01b25d1356e0198d5a86831f8c1a093e29fa7125c24e928504820afc0c0842e9f6f401c5a04fad96d24bdc5c44d6b9ad62b0a7bacf7516213eae21991009f5313847e44d758efa35d27d2cb63166a4fdc591412b893604ac24b4fa1a25a126a7cfcb891bca23422d9c5b30d013e5632b90969f271dd40014f8b860a495a7b4d51d16d93d8ea86943482bb01a4726815c9e9b458c92d4f418a22151a799c789252d3c9e5688b030db22e2278ec1ff04e13c5e3b789f48b6716cc25681f09e1b0ecc7864f0fa98239b246bc3e111ad3c2e29b8fb89e0b3c9c1ec457f8afe15ec3724f0389f612ba777c04d0a953ba6245849123153b661be8aea9d8f201c8724eb3965e2d4463b8b749d53310cabb4ea784063eda736d0490cf5393635187eb296138d684086831add1be637c94c49c47424c5754e1b861607f413c4d438b82350a70ac04f026938460fc871e9c1730dc03488e905761c7a6fcc30b04f20af44344cbf997e2dda3b0c3ad24a5055e0ab81f085831d845b942598612125412c82c09bef1c540574def819e3572604cc09002937b60e18df69bcb2e045b987bf1711367694283d69b0b00e401f839e9aeb08ac3a84d5d9e12103c15783dc9aab34848c54d4da1720e7a6a5c0b3202534860e4817f0306183a68bc6ef218132fe5a58cbf1651340e37790c299ff03243084cfb95c2435c57c4cf9910e2d1a67bc75b1f4933b65828b1b28722daa66fc3af2ac933465898b0b160e2a848618ad6999342f40cd47958d461e5447390bd2286184a65fd0c3156132f686184ed10fe399a5ffcbff1fb6081403384d6997720bc3db45db8b1e176a65bcbef2321326604081ca990f55341ee4c859636110457641cb83960f7a641ccff1661310e14687e10f6130fe3a6886898470a241ee4c19909a3d2241ac2e5106930564498008981314145d14bfb91fe28625fac08501062fac33b4bf3921e2a225f4c791077238525f3c9f915312f861f08e8c88df2bd457e846f15e52f4e65e8bd316492f567a68b6e97a74adc5b64bbf8526323a5ddc311055a0adc1eb4ba5857a082a538c7db221529ae5ef828f050a4dbc03e4a6794e24b047c18d55012d11ce57d8afd1602173458242ff85fe11ca51ac17f093d282614690d10f6928064fa871d0b1601a24e6c9cd169127e65488a950b9a2a3a093c127162527d639082bd0e3922f645e8ae493e327ac0ac9221053601ea4f5c081010639324efc203069d275e9dd91c6933f019403188049327560459c4747933e263c4d089930e8e27d24e5c37f22c9253e11e8276849b23fc12648e1845209da204cb7d16ea1bbc204484d909a0f72430cb7d15a62c6c55b852315d920862c787cd90de219416c83108ef32d8c555875f10c1036658980d915ad1d1e40b86f70ebe2fc232ecad715062a845888abd0a7b0c644a744df99622b8223ec7bf159910263ab8c08879f0f3c72b88f481730c6405c43cf9ac61d1a1cfc54f0a9a16342ed4315953e2bec6bd8ad485fb0bf468b8aee85fb536c17e8d1727650bf668b8b0085f301d418a4009912a0022104d32b16f22abc3b38b2683e31a04869867a83270dec1c08a9a831f)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x14dc13b8761080e28f41ba87b3267d0dd602581250efa0ecc8dc84c3018e419c00880f90cb609a432b83748ec30ecc2af84c28a6f12341a544c38332095c03481250766012c3be91e501f2196c261853709f62742261c4c313a114de09283b300961df48f280f90cb6274407c804b024a1df432b8dd91faa3c0a134c19904ae01a409283b300961df48f28be91f5a031c79284fb0986152a12bc1250efa253a092c19901f2194432b865b0766012c07b841d0ec204943c485410a6e095c21b8069018e04b40fe807906de4744a8a91ca84af0ecc65a8003083a0ecc09682570606125417282dd1f0248fc5ce4257818e0dbc792812d29d2000c20e83b304ae09a40018f81010620dc5ce8bb10aca1eba5ced477170109a6063836f025a019c20e86350766057ca508269092a02cc20e846918f6166c2488d272249095ea2c8269092a116c6298014824b03dc20e819901f2194432b865b01ea0ecc025812506120c0c0348fad018e0dbc7928b9d2942095c44f845b06ed049607b83b3196a066470b81fd00d207cc1d9804b04ee03dc20e80f9018e04b4a2f8631024a2e725f4c41d0b1e16444744761883a066407c865707660c3c3c78cc518fa34248a9858f0d6103de1d987610166012c8ac80f90cae196c07b878f000644e25cec4c3002a13dc8b440f78ec202cc07b49a5967e2d3c8bf8d2c8ec303e432886570cb618d45a793b9167e2e2468c8b68824b095c092823c89271e243b0419981ea0ecc06881c51d55049622d8dec82470ecc025901104ed03fe1d9804b1c3601a41d9804b061e175c4aa854b098600f207cc0f50766012c09d91fd1e1a02cc06a80c7038603e407f8493024a26940cc8be9024600240018b9c97d3066424980f51e1a070c02583b3027603543be905b2372005470c412382462e768c3854d073e163470d8068833303d402583b30276031c07f8f0d0386124c09289a501f2035405991fd007e13ec2568b9d0332048e3c88122833303d4786804b076604ec06391fd01aa03e407f8493038604944d2803f09f612b45ce8015148a06cc8c38199251617040fe80690bae3e044e68d13295e18dc3754b9d8012000c33b9023230d269631984f926c5124e07f80f5255a2e7407c804b076603d409d80c701aa47f42498009000626945f4830900d217442a884d127c12fa65ce80f500960ecc09d80d50012000c06391fd04ee385c0ec803d03fa13dc97e8068973b47f4025877d09fe153c2e88069129f07f41848e168927021407a8f0d03860ecc0258b9d0f22225c75a8ee909264dcc4a74b9d81f203d402583b3027603540598122934b0ecc025830f0baa09dc70b854f03b213dc01e412396d22e349dc8b9c81ff03e402580ff1ef216e42d787530f121e3c3be87910a9212c496640ff81ea3c340e1804b076604ec06386dd024a545c02583b301ea3c340e181250dba47f407f8122824b07cc72980128247012c1d980f50276031c06a8899113a048c3c889d082474a2c70c40ff8dba006c00a8a451132225436d800303324bf481c40f981f203d402583b30276031c06a91fd06de3c9478681c309ee0054522830309f213ec07f807717d2227a07fc0f51e1a012c1d9813b018e03548fe836f1e4a070c27b8015148a0c0c27c84fb083a04ac47f889e81f3012c1d980f50276031c06a91fd06de3c9420e80f900d207f499c40f9898615342a4878f0ba2537c2c788e881eb0ecc025812301ea04943c487910006269478380f923fa326c20e836f007613e465a8349023a07f41348069092a130c07f8e2b0a913c0647285970d6103fe4d280fd01f203d409287910006048c8fe815f01fe0ecc0258f0106060b84137807903e601a401d84c30aca4dc2780d07508d213f420383dd051a0a54034803b09863c028fec3b301a247c60e28eec9c574f7c25785850b5615d25e0cb8516f62f045c04c9b824a1e243c880f50f1e4f824d2c123134a03543088d050b2651a24d2c0f5024a1e4400180df13492e763308b3e934b2e34470c8e116d1198624886610bf923865ae8dc3169d12462f185e116850dbe0f9841d2671049607a81230766012c092808301fa03ec0e1928b134a0dbc00d8e2a86df048c1d9812503863bb406880b3134a03f407a80fb00964a2c0419187034a06ac055836f033215340fe8347095a01a449d858f0b220f6452488e91c5e3d6499a88bd295e344c4e686370bc234b45ce947e824b03dc07a81230766012c06a80c701a2047409280ab06de153427b84f920ea042c18188e0824b006c0f9829d1936004c09284fd1c310dbe05584c3048201a4184836e81eb048c1d9804b0efa46e407a907509fe1244063889b1132042a07ac77d0766012c8f2812301ea06ac0e1807b1dda13ec068854f0a9a16348e8c241299601a28dcc22b060609da8d7c4ff22d317442a54ebda61e13446ec41239d7a1df409180f6a2732e1459f8b5d17122dcc5b487c91176467a75ec04b0766048c8ac865b22723af41a8841d27c145660e88789251544e6187878f1d7a385a7d6c3b319693af610081230cb60ecc65a93e10f1e03da330ce970d0a2d7a1b7c63104ee12541b7823c8c630214040830304ee01dc24a44918766012c776854f0a9a07142c6843784824bc403441258076042c0f9822504e903de1d9804b06960d34a3481f3024a) (ReplayFast.packedGroup 6 0x5400889fd1126002427a80750c9e26343bf89fb14ce39d434588890bc60be46ab4a678efe23f43f6871d09ae163403387cc8c9f004c00a80111126002427a89fd0c9e1a0c34589ed11fa3012327c013002a00444fe8893001213d42f1877f05f2193c4f687ed112246cc2fc464f9126002427a88bb00ea3684049407580ea005400980110072194c831889722aa224c327878b0efe3e0c4c88a67112a4b02533c0970ea6086463b464f80ea005400980110072194c327898d0756224c04b8897112a4b046158f8314ce0c3468b800924ca3dbc36e80690cee159c3a34d179f060be475f84f4985701d400a8013002200e4329864f131a225496083ab120622d4449889722aa4f1c32a85f5133227f400484911efe43b2533c075002a004c00880390ca6225496089031126025c831889722aa1d7c276821918ea3e6c39d90291342201c3ed88668ca71e34615464f85f2345c60a84f50c9e194c96086c91126299a677ccef0be9194e3278f83002600540088d1713fa418c196803920ea36144c8833f13320edc329939c9b0b004c00a8d848c9f345c60a84f50026005400889fd278e17d436d89990d0a3524960864f26c5345e8318013002a004401f80391126225461a8097258239d44458d171f061e2c32a854d225e12c470289909a2f225c8aa890309da32f44cc83b70cb222d468b877f205136163bf8bfe85f33c946c2899905f2411c991889525824f1c8f28f829e4b004400980150c6a4c8c8fe8895258236144cc82f9208e00fc01c8f2507620ee44c690630bea18f47c1878b0a9a12c42698991264648dc44980969e4b361480589989b0b4c8c44a9206988b26341cfc88b06f6472217cc2f91f0647a499142f990760be4991863500260054008803f007222a41cf42f990764c8c8fe801500260044449912f1322361417c87910126418c62288ff1e4a3e344c68d3513410be600a801300224c8c8fe912f1322224c04b883b08d60be48318897269e45526c2c635002600540088d8485f30054009801100721e4417c52078bea18fc960500b8c6a00540098011007241d480551fd8026005400889fd23fa4b0431b85f4a3fb225499151e9912a4b048f2c63d0be94746031828d247d3bfe4808efe9d033a045b54f519ea22daa431c65900963ad41dc8d55010602048c3886312aa403e80782789ea33d445a851698d0a3fba8acc0bb0bf93a3e2198e8ea2731af46b85125a56a1252873c0d722b5422620e87ed23d1419e2c9834f2846182c35850398b76153a336c647207116968b181890e46164c255908900d1027e1d39564800b22ec002809f0cda42342d2855aa0b7377c57250398b96439a811c6c9191140462c986b49fab201c8c24fad8d7a2d7a7becd77150d3d467a88a989ed727045a94cfb99f62c3a7a8cb1b1ea22bb27accb4516a21a1c5a14f51a6ca3ba69178cb09d7b1d2c5a84ebb95b636245994e8196362bb46c48b5e9cfb23f48af841311ca31f4a11817d190d394e5a3888d166138ae25e92fe938b0f741eb81a71389334e21983d71c35124666984911661386e7a88f7c9c333dac5764d2796aa2d7c3df8b5899ff2b7c2208b0c99a712447404ca59f0223c264dca89168a35dc5854c5d9ea23172629c085062130fe0a4943297f348ac75d4be9a2ea133c9764b9da5020f624a7c94f15c1274668a8f7d11e5253e55c8a7f15ae40ac56a4761917e23045ac474da9a601a23a5c0e90c7e370a29bc65919fd14ce3dc8e1e89d7080c03444e78fda4c42261c4e709d62e8223dd17f167d0dd65b38b6316a6230464442579d2e2d7c5b58685168108b68b1929a8417133c30a419995ea2b5455d8ea11501059ea6194b6807b012c1d991b902ce195c328803c82cf153ca7784fb258500f612b804b076646e407a803d024a01d40e181670612385c15d849e82cf03d401e804b076646e4092807508ae0a5c0d381af045a095c75a80ff0e9e1d2c7ea87b70331049613b82750612082a01ed4c31136012c1d991b9007a49a422b8166807b530c44d804b04d2095c07f83b3237220d41ba854b09621344034803d04ee11ec0b38c1b08ae31ec73a85f523764b0201ec075024a00f21bac89b0766012c3a68bf904ee115c184816784ae3ad4025826901fe0ecc8dc8469038606ac0d781a7026a01ec062806909a2451450090d10b2e19e40b3425781fe012c1d991b901ea12142438cd304ee385c03a94ef0356115c0d781a70cb6195c32881350222241412b820b04b20494a2f826989f6131c2a5425980d230dc73e425780ce018c0ff80dd003248d42a5874d247e15cc0ccc68102cf3e0465240ff80960ecc8dc80f5061e4c3470b822700ea070c07f819900c60af415782bb03fe096424f94ef0356115c48086570ca204d406e923502ce1d342998df882cf1adc2a5885108661ec49048f5902cd066602580f5061e0ecc9868e17044e03fc0e1806904160494a2f84fb098e152c0cc8bf7093e06ac0c281348333215c8a241258766031483340ff80ca019c2eb820b09a21ff461f854a81eb0ecc02580f5033204943be91b923ca095c0348269061e4c3470b837500ea070c09a80c701fe13eca2f43758bae46bc414859510d109a607c86570cb609a40cc825700d203d4092804b07661df48dc84c3018e419c0088ebd1d5613fc8d78fd50b2a)) (q (ReplayFast.packedGroup 6 0x22647464e058eee0c3c138450780fa101c03f85950b2e162c03d84af1c0a141c44d889329723a3203ec3a706960d2406781f31d3601ee03d807c9d3701fc2ca83a7219a162c78185970c1a0d2c067834903e612bc2838e9a9e4b03a44ea4e9b9126198a03fc3a71ede09043a6407d80fe01f40494e8d96ba2bac5818b4f1ceb1b245264e05874e0d2ca3491630b2a184a4aec065218a25726f7c8230fbe21a42c287ae9b23053433f4d8581ae184a6a6c081052e4a1422b849a9a2f1e3432c88970092403c13b4cef905620a40494c9b9f023e1a63bca89154e2c7c598833f168d31361568312988b006c0338595244d30ae1cc80d8980b076411a4a6793820d5c4ea49fda4ca34124fdc3952aca397c64849eda86e2c22384d2650e110b4647882d111e9278e1d98c4c93331e2464049678d921872458c7e3115f238c38e859318191cee5958a951d6a2aca232c6c91409036e44286ef273503668848b4680a3104c39d88ff11fa014400b801901b21c9c23289e301b6033c44a834b22220e648b588af1162019c3088def09b205546a68739810a119a06dc46513c610cc39d80d90e4e25dc47e88ff0bea036a2cdc4bd15090d9647c836511e9036e44b88951332036a232c0d90e4e25dc0288019002e1cec47e88ff0bea104c2328739009a22544b3884d07b2166c1e487e3112e228445184670e3a020c6a68ccc92cf1cec2098051015a259a2cdc41307ba166c03189ec81b3225406c49ed80ce0acc3588c9081b303644498b4881b72d0c5a28f8126662cc43428c9a81b3036439c80da932310cc4e0473980a21cec20980cf1b220d2c10188b11cbe183a06dc4130bea25dc4c8834b21ba0f64219873881b31cec4bb805111fa23fc2fa841301b2278c21980da92ef014400c80170e7623fc60a897517be464485f89772005278e02880170826312c05682612221036e7c080db0e73225c7b589c115162ccc8938ade81b7006400b80cf1b220d2c88883af0732019c15e82af1aba27140aa8467010a15c43d9873901b6384c5ad8a9525462ba206dca9316b24a8c57340518e7623f42fa841300a2036c06c8991069643741ec889708663054449889513322d145a18d8915b926667c0933306ea26645998adb1d3627524ccc99913822b7a4ccd12713822a2a3ffc7ff15212646452873a8fff2d2459c8ae5224e2d8a1b2c8c1101a2d6a06dc36501b632443fc87e30826014439d85f521ba166c452852686cb104c4b3873a80a3036c648873b0826014461b87f701ae426400788b10e361852028c36501b632444c880510e76324447e89990ffe26862ca860c93332ec4456c0d70c1d0b6e06b8bb080a31cec47e88ff00a217d420988b1115a19541a490990092076caa687e905320b6c13b49918e76036c648841322fa0f740d388a5069642648a78595131f228c0cd498d8c1a183c2ca883086cb036c648873b0826019c452909881b71cec2fa841311b625d489480db1cbe0abc4f140db86ca076c15780db030e259e452834a81b7036c034834b2222164c457871c8e77104c47389670e7625d63518c1492cf104c47288e70b2e15fc00b8747200a01a485780ad24b91d1e03191208e77104c47288e70b2e15fc89482b31cbe01a41b2818703b644422fac413076243341a4834b182a034406385a7055e01a42fa88e50b2e239a2fac41307620d2c0638349219a305406885a703b617d4157806911fe225c44a8f810c9e020414c8bb10aca1ebc40388f111f2230467f464f82be213423383d88beb01fc03e807b0021169e20985a681b323f447f8413161e03641d890cd182a2c3435e88c10be9036647f80d90c9e2c322d3d28722f9036620988ff161e23f458b8a830b4e1a8c64880d9075e225484c87e90b2a224c306865526f5036620988ff161e23f458b8a830b4e1a8c6488f75112a036485e86551762224c9bd40d98d46324447f84130496066c06b8595112642645d8839901b1193e47f8b0f0d7a230447f88fd0beb23c444990348b4f2c4460a8b09161a1a1444686450d7a178c8b48b070dca17042fc85fd096202cc1a5916b115e22c42a8457f882623944738c1b186e1fe40be942303f6166a27acb1f150a2c748768ad882bb221c97741478d7a407204bc7c707fe3a32049c011264501d62bf85f880c3322c40e85a70e7500e63f19016802b178c4874011802217d2009c8c1204500460098011002a00e400e8893012e20344498097112a4b0436086dd0e4e23c400a8013002222dc46088bf118627b44b389a112ea00243518e4d03dd00fe35c8a4c807322540098015002200fc01c81471f0617d43c580750126225c8aa92c10dba13d432a854d08ce133c32789670e8e057403047478d46370473a415d802219ec307817901664ea40ae9567188a39d2327c5f500ea024c44b8d8922a913d62fa80750126225c8aa88930012362427a42f98f16224c431414780ea225c00a8013002200e4327889505f2266432c8147131e0ee46aa4147912a4b04449809709da225c8aa80750126051c86042f9912a4b04327889722aa0be400a8013002203a43a389ed11fa212c4ea84f48e8f01d4049889722aa37042fa464f982a13d400a80130022193c4c889fd111a12f417c85e319dd193e28988930efe193c4c689fb14ce301c44b8015002600443a34a678026) (ReplayFast.packedGroup 6 0x15da666c719040608043f68b9b104a333438b9137149133362098c912af60f642c98f7e973742243f68ee317361ebcab08ccd17a244dc04285d519eb0c44434472f963221dc57582190e5d0dce84487ed1cde42f486b800b16f63b94404912911d233d41b95129a1121fb485e90d71dca20247378b7b218a161c89493e306e53b9615290bd229e1fb486b800b09621e047728349069e23a41cb80b30d06528c2fd514f8fda42f4a22871f22531fb485e90d7001639bc5bd8b6900063cfc5ae8365170142f63f68722a14b034484cc3970695420e83388e89ffb15fc3f1915d1836002c0c490829f8f032c03d4fb78ff233ca296c52d264d3eae86e834a9a1f2f5c56d42a5967e224c1528b3e873316f436e42a580122ccc59c82a507322cea249cf8111f50e6659a83658d7a358a152c2a506ca4cd49f488930e624262152c36527d242f41cc8241161245d45799335054a2a9444988971ffa2ce2152c2a504024a7c2498fb6990713ac1a4439986ca4cd49f48399040242f41018069126e2a1c55288931672225c87c8adb070a225443b8c82926f0ec449b439986ca4cd41cc87a58fb63f1a1cccb3d0f4a0e6457947a5966a0d9499a93e9217a3c6444091771e122c2454390dd075e0f647d58aa487330d949f4834907320eac58483c5075e343a1b2c365217a16949f990c5214a45743d29004a2430ebc1a547a5830e1e92683c3ab1f5d1e9644a8b3516664fcc43a8b310d760d2c1cc83b11a0e2b6a2d2c7e31836238c0c48069057616943d24365912623f459e887100122ce4599880d06ca23c285ec89300122ccc44a8b310d9242f443a9500a2131fa447190ed97de42fe2c98038a17b42f43f488930012019c0328871107a4fcc02890b9112a225c7c08e72a17b4cd43f290bd09a21e1438e50bda66a4fa43f282a51126426658e8aa5167221cc44a8897166213b48608adaa0eb1af4334411b90e6328208cd1370b6e1ec2061c119023602740615019904a209c0494d5f8eb224a480c8bb8907b1e1412c480f8eaa203cab4883c84431bbc37a8220909327045a6473981061ce20d3c7db0fba1ee440388270f522094411884710921e9c04981a7034241d484c944f16ea2df46af90bd15a62df45ba81a1093e363455b83b51711357e3778aed07ba11846178d5f156d42f61ee8460a133117c2198807277623ca83ac8070866458c8f6922b11e5418e12b88d0a0b70f844698b88a08f1ec42db87b4a0531ec43db858b0ae1408e44a9332a01f164c3084cf188ba33c2805c0d30312183a7bed28111fa1aac8af4ef18cb20ec406a813a97e736ac2c38e0b20b10d9635e8b34802b225460a86af1de223f480580510d063e0424883652666403c00a8b091efa2cd200acf81204648745f98eeb138200541a9844120c500564878015152a226c4068a90a01f4ccc53e8ac71aee2af275dc3dd07ae069c23345db8bb6461a1b2c89706c9137e5a98f5b16410d9660a900b1d7630543578ef111fa402c26f836515d22b7c449905a86cb30548058ef10d5e23f47c0900f161a11041b2889316ad403e60a868320163bc435788fd0922137c7c0900f0c6e187c37380df03663a7c6c49375162d403e6c48b0a89bf3e045a98b0f1182137a778cc150d5e0144341900f112a3bc4814937f1d6a224c7d250299de2305434186af00a2402c8078895112e411c00a8c150d5e0144831902916862b0c4ec8a88a053305486f9028a0c72c2c56b90df1505411e7788c152016403c44a88971d6a224ca01904716162c1c5868ebf1625411e82387971f95411e6c48b21168628145ab4ef1982a403c44a8491112e2b6c7788eb51126540275dcb091d762cd200acadf1572005453f50299b122a2a738ce7111c9408e5628b53121e2a2a80bc4911109403e60a82caa017305435783b5081a3c6c47f8597254e224c35884330306127c187900b05960d92805cb6328822d5a7c3c6a500113e0e1ec8bb51eff05f40344f75819a01ea6a4c009167235243418bfb262d272e18c89ca97bf46a45ef807a97f32fe45be4f498922500c7d286612a0130ee6e381c694e30a541ee48c7918e1f6c5388c430f5e1ec4049932118762f7caa881871e913cce2698f329a6734cc5c44b9789b22e5c03d4f6b969e2a5c3208b2c9d37528c31a92e71e75342638f871d040613540344c3f8ac2024a4d2c77124a5257635e8b22905f2d8435e8b548ef7115c1eb4529905a20bc04942dda43e0b741b7c457012501e603c852906de25745d84529883a0e9c187890118fa30bc0c18d0886df0e9c20e834b0ef6236c1d3807901ea224c20e807d01a2031c1b78c3711320d2415e8e51134a42bc29490010ced14a62d3815f010214a24d2d40329d202cca5c89a48ef70e9c0f182012531078e20e81e280f310741d380790ef632d41a480cb04022ec463e92988ef710741d3834b00f201f495e8c8c80f3226444d8893187e1df4024877111b6240420e807d074e1d141a58743069201e405990dd03e63a6c33f867b0b1610ac7288f430b6a3d540348a290ef530fe46d89011126107403e83a7113622641a58bc5069202cc86e82bd03e63a6c33f867b0b1639447a185b51eaa01a42b7877b812630fc3bd4e9ba9d2543c4d2450790162e1203ec07f0b2a165c85f858b074e01f4203850703e60d3444994b91136))) (q (q (ReplayFast.packedGroup 6 0x124444b88930aee0f6442684330126115c3b0872e9123224c56583191f951cbe44a8f81112e224c47d872f102e2c4c7e58b631b122d5a397cae7162a2d946c48b588aef38bc005853fa7da53e229dc4472841036e005801527da4484a7c40b5912a12447c08893112e061c0c1817d22c61a0c25880b5199614ec29f8019003622d43a3857701b6005464d457780164f1c999857681b7002c1dd8137021606ac8b693ed01b5122647e88e311ca06244498897112a12242c9806918524a0415882b71c36219c77b88070e5e212c7c091370f6a4fb447d472f8b260024358448991fa238c472889100ce15e489586a70d56163c4328489112e42e40288e1b100e23f447188950d4e1cba244c8fd10ca201c44a84911f020f84341859b14823c6c244830f091a22d47c2889314a23f2c8ee8afc94a3225c5288ac9155a2beca3e8ae294a318d444b800b112a23eca5485f90bfa26b401384b7016638545618aa714ae2bd456e837d14a229548294e158c6a22547e4861f09c2037c68793c71ddd343e70a865e948306243e68015084d224647e88e311ca06240348c2925020adc44848b996921b245ab40db9c6e036c5e5489191fa219c40388971c3622542e2872f9f023e1447d45c5912623f442580088b371fb43bf88fd115d15de2bb85f91a1e2cc22bbc00b0bf22a1a23dd0e30aee1c7a23bc413001e0f7405681790b4d10e63c088b887cb2ac43df8aac86e7165c8b18f8285ab494418942a58b362a1a005c2a511221cbc9dc8ad106e6002c20e93a10e5e4ee41b994e907ca1fdc391872f29d24ee41f287f705aa0a944488ad1001610741b98df721050f9639793b9054a2244568800b083a0dcca74943f06920ea486e82eb08720f92175c7e320d20d0484142d5854a0b5439794e927722244568837305d6002a21cd1050afd0f9616a872f1702202c5758e8116050bae9f18b81083a1c7c3fb8c370ff24e8c5758349287e508c96288e7090243746258fff1605002e1b9872f054a224456893b929d20b541758425186e002a175c2a511221cbc5688a4105aa20eca7493b91ca611ec58c837316d228bc4f3951506922ad41bc839705e62a5ca5181bd1d7a2c0c880847705d610e41f283e70b8a1bb275ec90b0afd290616a883b0e5e53a49dc82a511222b4472983731d7a30dc5208ee5a1061c8a520c2a50e5e2bac58c889115a24ee42098b03218a0f8416a94e906e620ec729847b1d7a30dc5b4872309621344596866d152e29048798ab494830a943978b690c860b5441d94e9277222445688e5308f60dcc8698a40801720ec391890b00153af639782a505aa20ec9dc889115a20dcc212942325ad39c658c8d8916d1394e48591f486e7394c39794e9054a22445688b6927720b5443a88711ce2202c1b94e718e5e0a945b48e5311222b449dc94e910ea21c4738837397021f8c680837314913a062238e029ce31cbc7298b0310e239c49a5889d289139c669c82d49ca71cbca7482a511222b440fd820316d24ee443a88710826394c3f187f7215e26cc0a08b5d08f61af43354e53854a1cbca7493b911222b441018c9117a22d745b488710d7a394c6498c4a9ca71cbc1528b69277222445688c9117a22d7435e868310ea21c45cdc1410cd51cbe39782a5111a2e6c58893f3266a014457d8b61112600240a38b549a0f3c044734cfb884a39c25cdc72f27e64cd45cd8c0d91fe10747d18d0720092e6e39793f3266a23fc1d582d510764a62397c8950e5e224c15288911586002456286c905aa2b2c4388c888b4b44242d2487390e6430a397c2d510760a94444872f112a224c5a88b7d0012427c7758b5e8e5f225439747cba0123832397c8970f961cbc1d8841d0696034461b90b8946b1e1451a472f80a2386c3974a359f6e20f421289368f97014443887cb146a386c6398cfa946b014447f8cc31ffa3e0416a883b08511f2e56e805115ea111c397c2d5107621c444993b689e306bc36e42d585aa2d9c16a8b8509e2305435e8b5a89e30b545c284f1112a1f2a278c2d5054a22245c38891159e2e140288b0109e223fc80e8b1689e30a9444882d5159e2e141d8888d16e221d444a85f72806224c9ae42d5854a223416a8b73266a4fcc47e8b610e5e1e2c44a8e53146a13c45474a35911a2dcc44b8ae324e21d2c5aa4821883a31f442a8a3506951cbe152888d16c22c94321933527e62dcc9388893112a20bc63642d585aa1cbc15288891712224c0048b5f16d62084a9c8b9b112a4f1c6064cf58e962a62606cebd15312e6e152888910422e2444980091d01208615288891f991cbe1528889165e2e244498b7d001222545a88f8114090b5616a82a511222b443bf88fd0fda238c472872f265e30a2397c7ed11fa2394471877f0e5e1054940801510411cbe3f688fd0efe396c6064577a1c20ad418842d58fda0b543bf90d70e390b563f682d50aee372c5bd45778e4e0b5439787ed0e3a000c2bb472f96d221d44388ffd09c61dac0018f3f06e72d7423d855320e90b561b9820304021c643978b7b05aa208c5cd42d58fda4224101871904022c6416a889b15d63b945e895610b1a2264151867719de3d0c67a4ee596d233366c48b5c8e5f1fb484483730406080455a87270e5e33342bb8bd1113a324401a457797022da41b28b5c85ab161ca2284ab05aa) (ReplayFast.packedGroup 6 0x13942e286ef01b6002c5998e4115e5036e17786ef1c6e13942e2833f15be2b5455c88c901b50cfe05a878b112a13943c6833f15462a9c8648a7a867f02d43c588951c6e086419f8b1f157e4d14542433f912a0bbc377833f21862b0a19fc0b50ee61e2c44a82ef0dde1e343a981eb06fa0cfc5408a31186a334219fc2191b5d0bbe05a878b0ee61e342cd8aad164a2db45718a8f112a32f45a342a5870e02d43b9889705de17cc00584e50b8a1e2c47e833f054a22541db8f81280613d4471868309ba04047eb42a58b3602d43c687730f160e1c2f988970b8a14f417788fd054a1a0c3428fa30ef22c8a19fc387112e17142cd882f067d0a962cd80b50f1613941c3878d0be6225c2e2853d2046002c2fc8ba7054a1af419f4387816a0bbc47e853e854b17cc25e82a5070e2c8227ac7f310aa30a4634849e870f276455f42ef8be6171405a878b09ea2c1c59082ef150a408c591895d0d0a35da177c10d016a1e2c2e284f5164223043b98b270b362c945838a4f0f1a2a8c4e185f309ca1d4c41d8b2312ba1a142bb8e7d157e22540f58b1f2806391c821914d097e0bbc2e790c685df0e1c4c4898b1786248c17795708aef2c1c80e8af089eb17142bb80510cba13d47c28895168631cc5a9465d8aee19742e280b50ee622547c093f90c7717cc005863a8cbb166c588859b00a22bec2e28b55028e2d822bbc8950aed18ee3428e3c8aef171405a87730f1a166c2bb85f300162d545548b5721222b122bbc0b50ee617cc27285c50f16166c47e857722be500c7c0868318da17cca01800b1a8915de05a87730be613943c6859b0aee1b24a0d919b15962c4c5578a3115f918e65548adf16ae2c342918ac48a7f0eac20e882111c913962e284e5112a1242272c897186a216c2e280b50f161dcc3c6846f112a12365858add154e2d2450e8af488df21fc2f48b2115522b7c8618b5685bf2b742f48ade8203036461a859b016a1dcc3c585c50632036408082df0f1a1d4c23742df9f0a111c16f446f863211bc5528fbf167111bea018319221a3e9423789ad06fa2f64722835b06ba276c59386c30d9e187410a821101da1392244c48d038640649fa41018b8a02d43b9859b1e361f74080446f95462a9c6728aae867f036405a878b0ee6166c5928b6d112a30d45a38a05166d036644a80b50f161dcc3c680d910b618ec06c885b016a1dcc3c6859b0c72036442d80b50f1a122406c885b016a1dcc3c6859b1796036442d80b50f1a0cfc56b8ab9153a28c456a433f816a1e342e280d910b613b437790c115522a7c54d85e91f2d036605a87730b8a1e2c2489501016a1e2c2e2800b01b204343b9878d0b360cfc50589c3164a2afc5518a4f160e2b64593831906fa48dc25f81eb139226a419d80b71abd0cfe05a878b28061dcc2cd901f11fa0cfc8af8683016a1e2ca0185c5001638aa19fc0b50ee61e2c3c6859b08de0cfc29f8639179628146b58b0a8c733da457d457789122d1a29fc57716490cfe29f8b3681b302d43c687730f16166c47e80d910b6386c42d8f8511fa336447d872f100e45048eb40d9892214f43ff80d922be1e5c341833f0c722c745438aa5197a2ce231cc65d1b124dfa06cc7ff01b218e483f40d981b20cfc71b87ff17ae29f45438a8114f62a0c7568dfe867f2ae454e8adb14fe0cfc56c453d8a7a2b7a42dc8fd1efa336229ecb5515522b14545853d166514fe5608b090a7e2a92425c6bd14991ffe63b8ac28f2f2d8459b8b4715c6437c54747478106020441c4577957e2bc45518a31160d14fe5188af289132b0c2448aa689eb2c3421d8af689132bd45188b0a88ff2aac6398aa6816b122463e88fd016a239c210929122be1f742cd889727da386c23f884b0e5d11fe44b8e37112638bc9f688950016002480b40b1816201ea16fcabb15f6452c57e40db911e221205ac48918fa061c3fa8e5f17a21f748b18895016a225c00a82df0922002c2cd8893224238bca7c40b58b3612243ee87f517a222547c08e5f092202d442d8c7d030e060c0be91630f7223f4449889701b60d2c8b583ab11560c44042918709e9036e7c0847f1c5e12443b080da88ff38dc887884d07b20f74219847f08ae0a6445a80171122042c687865b26d224f226ecae50f2e2b821ddcd8d155104063b08e2f01b500ee080803a85bf4a7457f88c916b1036e0058884816b122463e81870fea397c5e8859b22c61fcc3dc8893112e22547c08491016a036c3a389370696448427a801b009a22ac26e90ca81b723f405a886d09121fd472f8bd1112a12442cd87dd112e224c63e818302fa458c3f987b901b60b7c5208577010a16ec1ec83dd0e720a6424f801b115613742a342df9126225c1dd883905ca0b7c426849b19a64fb439740db8922166c717800b0a7d02d624487f51cbe2f4444a84910b361f747c088931c5e225c0058c7d030e060c0be91630fe61ee447e80b501b6176427a83bb0a7f005429f43bb912e0eec24f87fe8777224c44a91fb1f02225c1dd83b70fff1ce48b693ed1c361cba1ddc379112a225c4498c7707762f5424d843328ca4da4288cd49152113d6a018051126e0d2c890907f18561ffc4cd84f481b712243fa8e5f17a22254248859b0fba224c717889718fa061c0be91630baa036c5208747126e0d2c00d804d115614442a64a41912a)) (q (ReplayFast.packedGroup 6 0x2cac4498b7905562e1c0cd8b5b112a04945a642ab8cb20aac059861085570aac1278acf1116225c5748ab306fa01840278537063219641b88419076e10f21b8c0d306e110f687a8b1686e3225c4498b79049e2b3c1558371111601849958ae915662b3c76b90d10e46078460744199a7610f21b8c89715d2224c5bc8ab300c22cac5b888951a062d32155c89715d2093c567865911262de43068db90d060dc45b8889508320aac5c34419969a066c5ad85e91182452a155c8cb244a0aaa1b8c78713ea4afc38e42ab849e2b3c445801d19c62c5a127c65901aa184403088970216093c06a83b10cb22f94866848d03fa01ec264900b00d1093e32c8017003214dc9b591890402164c5cb410b81aa0ec40279117021622540ca84d5219a429c1a6410b9de20ec432c8da9033e14dc976810a841b36945ad416d81aa0dc2092cda516cd00760928bed170e224c5bc8b710dde018459587570cb222545b38897169a32845748639100e03e429b860d0c22007406a914b159d007634185e916b64994a43801d1b463fa207cd05901f104964498b7916e21bbc0308b2b0eae23fc44a8f8d1b162d32083c0af1e5644ea07ccf2b22761eba030cfc5020e03e45ad8893001204945678319041a01844619225067e2c045d88f1a824b0edc4fe80d508320d2a030c353020e0edc44980f916b600248978b710a262de40868a6f14560cb40308ab30e76012c3c888950b8a23fc5b38483276e2d345c38e21238e10cc403924d177e08f4092406184320df43ac864f042e018488c906c81f3041c1db846b0cb6144c4498b79021a28ac44b8ae901f20c64460816d0e7617dc45a837d16e21d4c44786ef03d6389c04782ab066d05b6083810d11262de444b8ae901f22304333846b145623fc5c38b6711161af4343866116e244bc44a8b3d0bea05b45a6408f8eb208641279119042e0184047466191262de4377810711fe2e1c44b8ae901f2222c4608319112a38c45a6464f84320df43ac8db68abf303494c40f9820e22545a686c911822b3c44b8ae90cce11ac4498b79021a28ac07c8a35225e2e1c0058b3d1d2e17d45b3816d8c6e03bc82186610dce0b440b640f9820e0edc32d8895169a1b2444b8ae911262de456780f9156608645b8875926b230345c38a4d2762101c92186670c9e55342af840707ba1dec0af464fa14253722facb67169a279459e4107820e3ad42fa88cb1211041e559889316f2225c5748219162e1e542fa8e99020e1e148a48acf110244bc268800b167a002438e8b5b0f724662083c8971d3217d446592251566224c5bc8ae9162e1e545b88bed10422b3c1d88855020e2d6c4e089cd10b6369c44883e106960d2449b80c72a9a193c0408eba91231a2c46a485b97d2433242ac5f51196196c48488b490430e0418c8d688f2b224c9084107820e00222fad037170e224c2fa8acf0f2a00245ad86170906230444b93828beb185c58b85f524722c023cac8970f291ffe3cb8415179e397c471479791ce1ab48024795962e2ba41bd8319225e2dc432d8e9913822d6c125854d01660f84a754779884a0d2a2a6c65902421a8c12580d31b791406280854c8ee7120c7748b4c8ec74994306860f260e133c4184761a05e2d8a397c78d076a38fc481830f0caa345c0428ce68e1f0ebc32c80d52312503c692834c8cbb33e45a84639a7d638822e2c12111262254944459b888e46fa2bbccef0ea114fe2208abc8a7b2b843608adc82af055c340942925b5055e00c808302ad13d624f8497034244b2272c9a3295504860908c14891b0ebc5ca4121824238b4246898e89bb061415d8347084d12360908e2d2902228c12541218d4602d45fd8121162e2c5458788951c262c2a090c89502422d9405a833f16961b042464121912a0482246c8932965048605a812109061a8c5fd8387867e0bbe44b91f282430bbc45186a317f625dc05a833f0c1a092c258930702a6056c0ac89af03920e1c449848d0242225c26e8e9f20b231aa26ed3c3111e1eec70f93c08243092c4bb86a30c1a4c1c4d7811f024205645fd81530392225c44a918a891b202c05a8ac91cf22a6c44a848d272d0cfe3b0938927da02d460a8bc7067e192c32c8655112622fc5bf8a9316962ddc59493eb0d8233da19fc76127124fb44ba8bfb00a2305405a860d049612c4983815302b605644d781c9070e0cfc44a8893117e2dfc5b78b4b16ee44f4594848d9d3e225c085433f867e21e443888bf16fe2dbc55881eb0ec61c3a1c3c4d5186e4a0a19fc8bf15990bbe4ba8c151992239c32c9281196e1e52152d27d1cbe1fe48b040db80160294a0080db15e244e457b4127957a40ec4b94101824e2c6a06dc00b28cd03660a583de816b225c1528101016a1e342cd878b009e036c44a819501b21dcc42d85c5091a1b2431c410182020bba152c2ef054a02d43c5878d0b36225461a8b37163a2a9456d8d0316610bbe15280b50ee62ce461a8895054a02d43b98b3901b617143c5878d009e166c0ca88b901b1036e17780b50ee623f406d82a5251e2ce2177c0db11fa4a3c080c2a5016a1e2c3c6859b166e2c745528adb0dde430c74440db854a02d43c587730f1a1d4c17780db10b62c745528b39150e2b049ee90f9071636ba06dc4e50b8a02d43b980db15962b9444a88b90201036e71b82ef054a) (ReplayFast.packedGroup 6 0xec0a480b090ab414406448498f7a3f9228dc5150a3617e2408c6c11c85028e44680a2901f222c85b47a9911643d232dd3c710c5177e44589268abf02d42af45bf91160cda29dc63f0dd50b56377880e859722fc29d42c58be6408a122c35318b9025e4458096841b2224812420982aa32620e0c8231eb9056e3aa8810819f486c090407b819e01ea0a7c14f00f505260a4807a82ab055403d40c5818a01ea064c0c900f5031e063807a81bb056c03d40ad815a01ea04dc09b00f5006600c80dc82bf00640af4017802e057a0bbc04b1731036e7d68bf88197225401587db01962d9c5a98b6300262d12065c7db0fc600ac32d80cb0f72036c093cb5b16ae3a8c5a140db9d3a222c5678acb00262b0a05cc8f1290a510a008c897002101860308a9480231f8c008802b245623d401582ca802302e43f1802b01961f9c86887e50fb610cc0938209041a036c9428e9105aa3f6c5ff94450952004412288a5092900462ef825700161ee40bb81c1133a0a4c3d480110b7e1ae470e8b8716822cbc6b88b6a848b1f9c3f287db250a3a4424d8fdb0626444c16994450f6d08361048127086602e4065802b0fce43443f287e30fb6036c94282d5262605dc1ec40db8016095c05280db15f108263c284330172032c01587e30fb6225442490d10fca4a1474883d91fb6053c1064127a25e1f6c86880cb005605943f187b90412049c5c38b7d213e514c5974127841248ac0938acf20762afc67e8ac6824f222c1228aab024e2aca122c88b041209145ad8e9d16cd0916445812716a6286c4e98a5f16c62b84226844f11a21a341228bc30d962e7a122c2f121ed049e468868716ae3a8c44a8b4281731f8c3dc87db0056032c05c8209024e321429f888b1d32395c67f82c51d3a2c3a093d22b10c203340938b79159e2acc1228ae8824f049c54e947915c9049e5d48126819b40d447940b98fb61f8c065802b0f7244bc05c80cd190a215472b453f8a7e2ae242accff13da0b164068441058a2a72066c7db0fc6032c89780b9005648ac3dc80cc81732e1c0308acf152a2ba458b80b916790b9e14982e690433cdc5418aa1070a2b5a065c89701951cee3648add0b37110458540cd98ca002c5be8b39262e3872065c0cb0fca166c44087e322ea22547a8802b245643443dc80cd07b205f4873800b20c5033621987e3112a1f6c06640cb8b361f9444091750fc600ac3f390d122860eac78c800b0a4e0d2c38d80b3019620c403d83dd07b21eac16e8895095e3e0427b8f488cb72e1c5a88b7d00262d7a2cdc7e3005648ac86887db112a225c2cd9163030e0d2c1d58e1b10421cec479880d1171166e01587e721a21f943f187db0f72166c8b8871b1b0a1cc444b88952456002c248865b258a3e0412b933311a22bb47d98b5090933e0491591c68cb7225c9158e1b28c2196c410c8950cc11cee44b91c68b37225c44a83ab0b35196e005865b15fa46c4589466190922d6a32dc80d13a1166e3f187db1c360336015922b276d00ae86880cd0b36196c0048f87134e035c38d802b0c1d196e449859b8b36226c3f18b890b3622743ed865a8b371f6c2e2859b29e5196e5bd873b1709166e2e288992821033642a87e30cc220842e2889b21a2033420c864d2696166a066c5c50fc64f4c9df87e71042499433085c50fca1f8c8a880cd03ea089c44c872103be134c3d58663278903363f385c51042196c932866121a201ec06686130c1e134c42dc8990cc521564498660904319843f187b910aa20844498b8890ab2b4c5638dbf158120863f1800b0b8a4eec3dc953e8cc31f8c3ed85c50f721984a0e8b868e772da47518b4e8cc319843f185c50f72002479346618fce171493287e30fb619844a988950e764d945be909f16a22cbc8268dea8e7717143dc92e30b8a1f8c9dd873b0f2b2be47518af48e7720344788e0d112a225c29e46618f723c9a0a8c15100f5196e2b784cd0e11166e5c48b030b362baa2e2c65b0b8a305232dc7b90cb617145b48dbf167d17de3d591bd07bd17162e290d102a61f9c2fb465b8fc62e222fbd2650cfe43643d583df07ba4c940d78c410c521b722e2d0d102a6171453881890cf517168688153185a1f9c3f18bdf0b8a01ec8b18187183117d63a8889e8b8b2f7c2b6868102fa056c034855d00f5169e30589df24c914de32b9218891b23a439283e1234d10f60c38e5f0d46033c15785a686e31af484642b9883a323447281871fe60af45d8859724aa1ac2155c5970932125c0c182b900d1093e20e807911c90836263807a824b1dc403c90ac820f0cfc91185a480c3224c083800916b62cf40308b2b16f2119481b410791262de41278acf055604945ad810728c62dc4377888f1af9041e32c889715d2224c5bc824f159e007458b8e99020e24248a488b504320ee455941078cb204945ad84190556018444981210d462ec45f9401d91262de40308b2b112a2d345b3820d05560dc49128659020e007426684d5112a120c449824f159e2e1c445841900d210f48689530887b017470882bb03fe0abc03d91a3298d106606986a50c1d041e44a8b4d06e20aac0308b2b11262de40928b5b015e518c5b887fb1d8e041a092c895169a224c5bc8061024a2caa1b8c3b70cb20184595889316f223fc44a8f8d116a2d345bf93eb0ea63652155c65900c2)))) (q (q (q (ReplayFast.packedGroup 6 0x222462348918c26222626a95608f2b397c1018795069d1efe26687228f2b397c10186ad186e182c391453f854a14fc72f86a311b6080c772453f9922439c61b419395a2007e4498a9b15722b2c10c8a7d157a064c44a853f003e2b0a04ac887012916967fe85a48d9b440c53e8385157119ae573847d912622545728add102e11667108ae084db232c6f2824304da225422c86cd112e370470c43e5888a3b0a13dc3972199090e4658de511221efc12188891196379413d88fd0c96116432c80490cd61e5423e8f35197a3a841f2898f841e194a47ec8cb1bca23f44658de51e6a225c70c8e3f07ca090c44487bf12ba38bc86142438f2a11f44658de504f63cd43df93c70caa225444b866b1c7e116470c83e5048603a46e7479584f6232c6f28f3507561e5444489838caa448a3cacf351196379413d889508b2144c464866b0c821e52464c897062a1e3408547959e6a232c6f2827b112a11644c187bf0f7233943ca85e90cd6349c18a8659015e2e4a3cac7bf1196379444a845909da260c3ca8f6d1c311e56465879484f723244658de512ba002469385e30d16260c3df8f350d9a263c3c588890c86375413d498f919637944ae80091a4e23244c18f3512060cfc3dc88f1100e21942e091e70c6a191445a83b70cd5260e4c186cc93170c640f5808e9307232c6f286c111f925e6064813a92ef13e42628f9492e71a3c76547bf8f7e257646588931bc9254e0ac8bae929718f475c493d8d06381a49bccef00ee1d42493c72f1829248e36a86d3012520e64338ef710711efe5b687bf16ed23f644a845891b307cc70248b98b1e1762368ccef10d11b363668b608487090c6f246cd8f7e2d9222dc6d1238911665a587bf168d090e22c824311721b349e593c7112622544448897021623240048d270d16224c00494030922002c2fc84bd08b5116612183e508b211f2464cb3b0f7e2cda444cb290f7e2c9222dca5d203d090e55b824315a611661be888884872adc45c86cd27961e546f293c70216224c5e98b41112a090a204c45908b6024a121cb7d165e3acc12184089173232455b88b9163523261f288c911722c42464c3e50f7e2c5445cc3811111224644b8e1888fb11f456446cd8d9a222670c8795912e3792366c6cd156e0e1454c46cd87ca0e14335ca930f7e2a3a30cc1f7069d13662c984d88a9b322c40e8cc688cb1dc40014427800a2c0a0ccc777061e02e67c8886881471b3422288f4806b07641024005912602e4002800915ee2bf444a801315e9001601a80b900122bdc58080b511924eec002889711b1001605c800915ee2bcc05a8b050d1600d446485e315022be4322890f000a2aea01ac897006a2bbc57c80b915aa00246c48af6806b028c01a889715aa2bf4578889515ea13b405c8af300122bdc2f18e671501039634291388173225c05c80a315fa0664580842708ca44bc5778a9f15aa0e043ae821915e2042c0728a8088cb06643ca442795fa02e454f8ad503322c0455d85230cd62bba0ccc1991576028c57e80b9153e2b5444a912f15ea2bc40858cbd15010666051877f15fa02e454f8ad50432066444a8af5062a2a0465e912f15e10c5632c8fc083332b545778e1b229102e645c889701720ee454083b515de2b543658af88173225c0cc889515ea02e405a8903299d02e644a8af515f2225c56a861716022bf42a68aef01721b2c5404199814644bc44b8ad50f0e2bf445a88950e62196457a8af915020124365819915de083c2a68653160108b63cb822d22b9028e57c889715aa225457a8afb062a02d4582888727762bf405186c1084e2bc42328a9f0eb208644488c750c7e186454088891ce5224657e8ad515ea1b0405a93bb042e224446cd3c71ce5224610c8af51376291c540931b070a42741af44658caa2b5457a80b5160a38fc6954427912a2bd4360889715aa0c5405a93bb15fa2bec4dd8a470eae13b431e8c8b0c46309cabc431595fa2c049d8880d160a119457b889715f2033c5778afd15aa0c54213889515022bd4365d22f1971119657c88c115fa3e7458040a39d92119454080091f0a2bcc57b8afb15f21a1435e864515fa178c37789bb148e280c76286cb05a2028c49a4465912a2bd47648afd15e6002457b86c9001611945778f851961119657b85e31f0a222457884651171222657d86ef076e4f1c9d88b0511fe157c44b94f8806b2bf43ca877f278e3f0444a8af10cb22bd401a8f81140a2bca3cacb0115fa19ae44a854c8b9f292402e454d95ea1e545828013019e2bda05ccaf9084e02e457b442795fa00242e7866b084e2c1457c8897112a354a213c65908320ee4090854d0d46066c12593c51762137421380af056e4f8c13c804b20b119ae32c80cf1c7e2c1458088950f29173e387800881733e1435e80b880e31a8ca7840058be6224c0048af7016a1e2c0028070828713044bc85ce80e32bec58288890bc62be434385f9096222ec61988d0800b02d458288890bc62be434385f9005217cc45d89bb148e22447c784b715de29a48e188d9124a252c4c185e3117619ac3348005028601c42ad48c995f21aec45cc89515e92246579800b1126002457b8f3108d61a2c2f1832d1376291c46a88d10fa649bc0b985fc911f1114734488da1a23422431c07d2159218610184d1258905267098b688077) (ReplayFast.packedGroup 6 0x30a43c18589217d01b605a8b2d016a20ec662806d12023e3459f85e3097a002c5b4917f23dd01be61489010fba02d42eb921716e601bc55a878f22a501be0f5806f016a24047c6840d16060c6c1f0800b01162d3c19b8ed91852175c05a840d16060c6c1f089011f1a2cfc00587dd0dc60cf454b80b30ca212247f6408b816a2c0c461831b167e002c30b89e8810f1e3c8c0406f920202d466b86ef0de22dec5c087750fba46042c2406d96b602d45ae406b8db2001202bc0051c1a14f44784055891e09dc13c822724bd011e0438ba50f61008602980211da2011a029c08d146e294c5398659011628ec527805314de38fc52588970772290c1bd8a3e80a7293c53b806b00da0154037805300ae2cf46918a730b9a11d40484a579a9623521bdca4f14ee0fe41bd4a4f94a629cc05a8a6f00d601b402a806f00a6015c59e8d2301221d5423ac75b14c644bc527409180d601b402a806f00a6015c59e90871a4502365c98a57011a024423a8a5e94a729cc59e800914b62e4c5298b8714ad2e4e44a8a72970f02448638a5e86f70dec9f34b7f82a619ea5bccc2911c92dde3ca861309aa43141a74955861e25525b8c783178925561d9895496df103450c837311c92d9e3c4921896b3053c03449c7872a271a582c8bf11e914ee10083ca8117022c53943cb883a4e82045c06b00da0154037805300ae2cf4691808b14ee02d4537875d210d022e44a8a57011629bc035806d00aa01bc0298057167a348c7518a5e84a71d7c129408b8796292c29d8a4f160a0f2c525853b149e01ac036805500de014c02b8b3d1a461d7c045453b811a02449e3889514be28dc52b84758d8214ea045c89501150f2e23a8381079511d623a88970882290a5a0c4c50c192cf64498a72966309b44684b298fb6270a558d3e303ce3edc3f1871d14922ac42c394451cbe55820f3c1e71a012c9635e86e88b0b208c3ee87b10f5e219c4328f2d05a616141888b1d98523bfa582ca5f0c7a413a57fd16f05e900b601686e695fb115c9eb4afb874e327257bc02b107a3202387c15313590ee61dc80d5219a4624387861120164042579c7ff1c592aee4d789ac955b2aec55690b316e52bc651789e717412a7626a8bda8d9b0cb43668a9d06fe29ea577c7772301176e3c8804b024602142ed4ae5a4ca1a9481e4ad581ba0f72567cabb0e392b36305860511f92b069f890030cfd2aee3b58002956f05645ee4aad8eee000a551c56f1e064cda523c64925da283c3088db9009a01ec03484f9155922f612e80b0870f0e1c02e485f85461b7433b48018e3a27d4400483d8ede000a417c79523c51cee67088e28e2f159c3f486a710bd19860c481851b2215bc058464b819218422afc01b1529139635188e88327001405284e5032604849cb888b26bd13960028cc3112e0bbea1d943c85730aec0c280688327017444b819305722424351824b09ba23a215cc05d1492225c0c98893112a159c71682ef24ca183c15c883128690bbe00281ff040644fa0c9c64b114638b402e8a4920fa196400285671ea20ae41c3924b0326080c0fd82ee870f07d40ff82ef80d20544a1a42b980ba29242b68f430222379c3d8416b904e1ec41439320823305ac0088c151126225ca268d13105e046435e8fad0b9a2d5a01fc03f000905ae00882b9112a291c4498897001252bc68989cd09223e0431b82ef00c205ac0599473080e471a0b5c9cd1f0232240b542ef9f0227345eb88bc85730eac47f855e80233054008889513a20cfc652411996b61af45b340cd80c22cf45ad908f1699004660a80cd02321e141d5829d1126004438f871d040613442638241154601a208cc8930f0a041e0088118819b225c0668785182a041c08c88930195033660a8895112e03344e8833f057223cc39d8cfe857303341c34107867e22547c091f2819b225c44980110f0a1c7c38e820303f60ae42688069098e1ce40669175029e0f62066c107001248ac005800528c2386c0668e9718790ae600491372a51046638f871d144213442638a94820f225460a8f810f0a0ae408c833f020e0bba08cd3e30fc6288438e81190f69041e2728c150f0a23fc12688b1020e225421989d10925139615c800b014a001215cc78500a20ae438b812085731e147db883d084a0ae41a49423114a239a15cc7851f6e20f421282b9112e1e140288ab1112a139215cc3ab11fe0ae41a544e5800a386c46184e50cc12ac69f187e314921c7489b84d1098e02140888a9493fb0ec400489fd01aa32bc8664aad8b1e1522552c0d511f92a8e7e39472953f3a2c41b4a9ba49650f254ac7b10f6a16dc2b84a818eba210a52ec3d714a3117c22e8092948f30549154a418b2a431251ac60d09623d1a518cf812465280e07380e3174127b62dc875093c301845ad8b67169a1d2c57441378cb23484064813693bf113c4e049d3961a1a1c58d49d191264faa4e4d09f16f91f2e3e58ae08edb1db438e49c390461ec24ddcfc7016126b64d6884d0cf619fc2da8092935b05645f14773962e01845b3889715d222543b948fd869a080c620834a85fb27841a988fd016a014417e48fd80122c6c45b88fd270526a627686411ed923f61e78e7311ea493421995670ace1f7c350867f043e0372444c8890f2b397c21187949113222461b889181ae10948ad48899122)) (q (ReplayFast.packedGroup 6 0x499422c885f0cee1ebc384867514d911660e781a7076a4c84449800924ca052c16f8005088e066c82c8a2b134e034ca0f91ff129e1ae48df8cec876b1f8451287b11f220ab443588a110d10b7e44980091d52310c6d9932102a619fc4d681851455073e44982df039e2d8c5918b610ec2439216fc1a7112a224c004814b112e2d245a58b47163e561c3ab8d3f1c060b7c2cd41cf8336224c0e78b7d16ea2cbca098b830eae36520e7c6c111260cfc0d38009112e073c1da8bd2839f1b04449833f034e002444b81cf076b0f3c16fc78d1c7e249c1da830f062a345c0248cac839f22544499391039e00143608893067e225c1e7888704da1b044498e2f067e052c44a88f10e1632fc0f08fb11e322abc0f59202839f3c7c0a541a78336225444989cd1a26069c31c935e834f066c4498d13112a2734004814b039e069c32c8be70d9604040f78f1f08e507be44a889300120b7c0338567246207bc6d5885f1e8a16e42ca8bfd0c262e8c05642df912a224cab6845508ae024c791856d25b9073e36088930012052c44b86a11e3e0014a26956d086623e447a88b71391069e0cd88951126002430680f920b24b720cdc893001202d409086a315e6228c0cd90591b5619fc3f5898c8297225c7e5814b15da02d4574880d034e00140e780cf1a29073e44b889515ba2b7c36481a7000a052c57680b511261b8a0d3c89702962bb405a8ae9112a2b747e581cf034e0b7620b89750e1d073e44b814b15da02d457488951f960b740e780b5112604844ba8bb11b550b7644b814b15da02d45748fcb112a224c0e780090242159c162ce4d00d1073e56e81a780262b7a0a5c897112a22dc570853d039e2b7c16f868721b6225c57088950e562ba43358add029638a47ae414b88fa225c162872b15d2116433585f7000a03641498093052a0a3457081cf15be1a1c5718887116e052c46a83e107b20b7456b83f91572035c88840d98f6a1edc76d81a701b240622fbc89715c2073c56f868708b22b8c44382c50e562ba433588950a7a224c61e8ad70bee253e3978e3f076a0c3c41386551a2d17de05291431faa3d720e7c89715c2225456e8e290bee225c22c8ae3110e0b143958ae90cd6225429e88930f621ebc2b3856f039e01a47f482af05620a34002894f069e0294397952e929f001403d80c9014a1cbc4a741cf80a600cc44b82c50e562ba422c866b0bee1ebc2b787b108fa3f2c57186ef110e22dc44a8add136e05943528a1f000a26143e987d5124a288c0e78c0b1456035ca7c4a2b8c26183c32a905894471a94031829702a23d0c33d4a1f9d520a54a728f75067917de23e8897058a1cac574866b112a14f43dc8edb0d4a217c3d38985000a054c2fb4985912e116457188870e562ba4162889323622b5c3979143014911f644b82c50e562ba422c866b104a11f489992d92a7615b43ef86a50cfe19dc4188153131a184c53686550ceb006c89d447d912e1cac57484590cd62094571888715c22b7c343847d0f5e1ee470e447d912e2b8456f8687112a0b7c29e88b721b5116644b889515c21cac57482c515ba3f2c449912f15b218f423e8ae701961164899867488b3224c44b847d15ce032c3958ae9058a44bc56c877f15c2225456e8fcb1fb2287c22c8731130a33cc06b86a522861f34451860e943f18f433acebf15bd116644b8ab911160b143958ae908fa2b9c60384cd1126032c3d2877f08b22b9493280a51442384415d8ad50009116644b82c50e562ba423e8ae7180e133426a889301961e9444a885f070e288422c87b0870f0e1c0ff81f529ca19d40348f75016111f644b847c930b1dfc440c7fd1a111cae44b889515ba3f2c7518ae08ab701eca4084ef912e3aec9e483d6858b225c44a8add1f96224c0048adf058a004c57442c580a600cc44b88951126002456e8adf0d922b6c24888b71f960b1455c855b15c61cac8218ae11f6a23d416884ef08b611422adc8971126002456d8adf0d16002c44b889515ba2b7c3648fcb1ac62b9c60384b11caa2b82162c897143e2b6444a889300122b7456f86c915b61a2c00582c515ae30f4002872b0ab62b8c21c888114fe35e4570472b8c6e2b822adcfcb112e0b1456b88951126002456d8adf09222b74277c053006622dc82186c91dd6358c16880a3123226147e486ef0d921a2c45b872b09de52442ad8668858b225c50f8ad9112a224c0048add15be1b2456d868b00164f1c53f8ae1058a043a50fc897112a2b74449800915be1b2456d8a051f95286e3af8ca088b3225c44a8add100e116250bcac91622381c5ba4a0b880e1dea503c635171a462479449ffa8b63e7a4f9c1a9073121ee6fa8b028dc7230c8e3463f838603f409c4585810a51948924565818e0d2a25ec2d31899122620e92431b790dee45f89a3090623d2019c033145d00de4808a790ed630a45ed88eb061a397a019c0331126288a019ca2f20660dec50b85e9006600dc31286bb143511d625884e286f728bc50d86c10e4e002401980370c4a188c43d863d0c7e282c4f9889713fe0dec9e380cf145644bc51985cd143d0dee6588a06867b054405840918ea61c745c7408b852a0a340aa814b0aca01a2037c0810106297475d406d8fba02d44808c1315a2022c036806f11c902360a0908c81171f744808c13016a2dcc4718c1b1162) (ReplayFast.packedGroup 6 0x64c17e4121829603a4449801f00d6033c4fe889700ae208422086cb26da0d82080cd13020204844e64057912a224c004801f0caa00fc05480cf01b201ac3c883af116a242402b8f8724ca4b6476d8cdf29a607f421682b1069a21445de860b1e81015e44a88930012007c32a8791019e0ebc45a806b007e02a406c8909112e27f47a888b70c1a183c26280d700f601a476d897d00ae3fa206cc6a32ac20b6c12540cf80d622544498009003e1954054803f112e033c05a8136819f033c03588951126002400f912f0296036468989090202273475a81218d962f9a06cc14b1126225c44a8009003e44bc03580cf01b249cc3c8803f0cb63d440908b0f1616064c52680051c520b7a090c3f9029622dc32a8a57073d03663c88ac3158e308455e865b0d9629f2067c06b1126002400f912f112e033c34186a3142e03649a88101184222dc5d5877281b322544498009019e499401f801f225e1a8ca0f8005051a3e1c03588971db6310c06c910b177a201c80c89c50cde19cc11d931d04ca27c4a4b8433016203247438f50819f01ac44a88930012007c32a80a9007e44bc0a58897019e048409bc1371cee001209bc89300120b741624121939a344c9a88dc10201033e4498009003e1954307806b007e44bc05a941f000a0b7c80c815924123c12035c8930012007c32a80a9007e44bc067806b0242507c0029285026e183c0f789ad135e1e2c18a4137807e224c004801f0caa02a403580cf225e0484a0f8005250a2adcaac8455012615b42198f8724ca4b64a9d85431842201c3dc8e8716fa3d3c5ba412180d6033c44a88930012007c32a80a9007e44bc0a58897129e484c4e68d130d82048493283090bb62f9c5268005250a4914aac4121819e224c44a8009003e44bc01f894f139a344c360889703de275a035c8930012007c32a80a900fe01aa054c6a118bd01ae0678893112a002400f912f0caa0eac89189cd1a261b0401f889713ae224c00486550756448c067912f080e3c640f794732a9a499430583dd057a07dc55180dc807f224c004801f0caa00fc090806b003e224c0908895001244bc054826d0caa1d8c19f814b112e04dc3418195075e235ca694195879e4d5499e819323563704aa041379126002432a876300ce18343079307098a52040569175051207dc2774121912a224c004801f225e02a401f878b0caa1d8c090833f112e49cc09b865b278e0294213819503361a0c19e860c833749cc59841958f16224c0048655112e02142ea873904762eec85881950a8e131406e828923aa525a0cac5d509ee16ec06e8869057a525a09bc01f007e1e2c44980090caa1d8c0318067024244bc09b830d120638fc026941f000a4a1455b81c705fe024c2ea903910d904de09088930012007c8979273015209b419f8655026d064e58786c1161504de46888d30d060f84a7f8abb0c1d02a6090833f112a224c8ab406b8756448a01fc121067e22544498009003e44bc286401f912a224c004803f015204840cd801f0f721fc415f82b3057a4d7c0358349069e22a41d589f5099a156a035c89511264e5c03589d1026d007e0cd80a9024200fc44a889300ba080c15782bb003e1c743bf89d12a5a4d7c09bcee107ad007e0ca819b007e01740ff804f057607e415782b50406019c0548121112a224c00488971bee1334302860b003e0f740588005026e2f6c45281931eaa055c0844193912a225c8fb83151aa904de54d9396803f065444a88930012182c302803f099a37dc0cd805d03fe013c0fc82b50406019c0548121112e4c6485580dd000a029400f8137076e04ea00fc19317b6240c7a8888b003d06560cd803f00ba07e415a820303fe02a409088930012225c0ca8df7260e133405680dd0c1e001445190e305dd066e0548121007e224c004889724ca066c0d3805d032a37dc98384d5099a01a4418815102a6053430781f5000a228c45582ef21c211ec2348932834f00fc054819b112a224c004926502421ee40d3930709aa263403488a3115619640a981cf067b37f442f41cf829600142238897067e2254449946512663d4436c920311e5069e01f80a903362254449800924ca0cfc309860d1146229c45586590e4239b44d786b91e8619fc86c80930b1615cc0d781a30572006c0e5849906d5066e449800924ca066c0d3867f260e162cab941a7912a224c0049265131a229c455829d034e269c3098a01015a217c7ab8676834f135438d91708337224c004805d03f606546fb9307099a05446844195a3c21c72054c03f112a224c004802b00ba02a4932821f0c5e217c2b38069032a035c0fd833d02a25394a1a4195912a224c004803f005602a4932862f10be159c10f805d070e01a444b8a21040a1ec40ca80051186015e4038056832b55dc0a984f1053502a601f802b00ba052c15781f905761ec45de880715aa116201fc8951126002444b819b034e073c1da88250a1e00fc03387e10bb202a442f85430f6a53340028a4926120ac41568473009e507c0ca834f22f628a403d44738f1a21bc45282708153069c0e783b52032201c0cd8895112e1eb4239815915fa0f7c2198e87015111ce1da8807029611667068004807f069c0e783b52032224c004814b24ca0a8c2b387ad145601a47b19325007d0ed60e781a7112a224c00482df076a))) (q (q (ReplayFast.packedGroup 6 0x1892093c05102960dfc074801d019603dc0048015112a3e0444b88931ac61d2c5b28dc90c822c8c8978d13129e4db44ad401d81ee17a400488951f02052c4498b631422224c5b180f70d0e276c06585f300a2222c0048015245622547c0814b15220464593912f278e2db487d801c82330c64445863d1c6217a461386cf1b861b0c076888b063231cc1688357026e24fc0cd81d321520cec20080c08197014444580f70bd2052c18c8009002a48ac44a8f811126095c0658fc30232276c5b18b39164e38c452a949f1a7a12e42528c731cd60b443678dc3026e348c1ab819b07fe074c19b41199f0217a4a808fc31f4a041e52a90430632222c37c8e3118ce1bec0cd8e6b019b0b4409b40cb8012005412b8051111603dc0a58319065a48ac44a8f811126032c3c593c7277a1afc00285111ac638c437780cd21be2cdc59d8c7b020d033644a93330012005412b8a8715262a3c23a8d3c8197002400a825700a2222c9158895019a36b400a800904ae014444588951f02224c08c8b6316722db431b87852a62032c8d98d3c823301440048895019a004c07bc14b0012005491588951f02224c5a98b5701ee2ccc86f8a8b02324f1c6448b5a8233137c5ab40f7802a00245af889316ae2d4c0288895029603dc590812702322d543bf83151516012465e8ea1131e2aa208cc00911262d5c07b8b2116a600545af8895024e0144915814b112e1bbc3ab914b1942201c397846e81ef014400a800916be224c5ab846b2456052c44b8655225e2d542e68b5b278e38fc3668aa920f21142028c89500123e040a5889300a22b141d580f70232260c5ab8b531642232431e84ed1eda2a2a08cc00900a2224c5a988951f02124459986370a1a00240288b33112a03dc7c0814b278e43bc54540f7802a00245af889316a622540934051802a052c4498051048604644e480f71fce1d2c030824d101a196454840f780a2090c00a88930bd2002444a8f81029603dc5eb8893112a0054028824301ee002412b800b023217a4030880d16c62ce42fe80b328e6101c4084119802a00249158895194903dea01933301ee0462126c0150756224c12689f915221cc4234424da31250ac06a900f2491090e0048015245622547c0824d048623c2126c015049a4f1c1dd814a8487002400a824d0756448c32a8257001648ac6758493100e09341d591230caa240c4498349048613c4a1b87b9010e55343d844f1849a0eac8918655278e052c59a874b150d090e12194371325124e12683ab0f16240c21c89b9048201a46e3899109310eee67a8b6a849b002400a922b112a3e0412688f1001222547c0814b112e224c3b08b2316c626a47d28a8d129e042a126c9030756002400a922b112a3e0444b8893049a2df459386870c7a1b9c63994db03663a3a126c9030756002400a922b112a3e040a5824d165e1a1c3a58f1f18e62a140028433067f50ac203849928063e22126c5e90012225451840518bd2002444a8f810296224c5638acb00a2124c9e3874b14f9014600a8ad311263c845634015816a22540048f810296224c126833f11822d5c5ad8015252a143a00ac0b5001209344608b5b1f0a0144562889511262d5c19f8f810296143c47f8a191e3613c400a87b907762d52287c80d232e2c32126c0b5112a00247c08897112609349c1450d96ae339459044f7868e0d0c13c44ef912e22540048f8111264e0a249d233157d093627788ff016a002444a88971126124c40389d1252a3e8c27b8015081a014412691d108aa341c81d83130306278424f880d076e14445a444f7912a00247c0814b149a0012278cfd10f0e1692277c8ff029610cc2238b6f0009124e44a80090925130e26186ab1cbe30a43fc88e489874b7c4714195832a00fa23dc121007d11ce0fb949688d344bc44980092456052c44a889708d211ec239447d89aa4a1223dc46f0d9249e45908e67151511ce897823f0296225444b889311e220345a6806116564f540748385008619046cd88fc88d32acc5538aa900262aba029c05315e111660298f98806700cc0298a0288a300cc4c5408f8066023a216c03300a61142201c03300a6130a1e7c03300a62ee21dfc05320590ed60298d5a875f014c489438780a600cc1df436b80a6100a1b0c0530066555219ec03321fd0bfe0198053223d0bf6029926e85df014c93642df80663faa012c03300a6009216ec03314b10b6e0298d92859f00cc81342c580a63fe2159c03300a6170a132c05300663ef2125c0530d3d08ee019805312a106fe01981be83df00cc02982ce839f00cc0298946834f00cc488419b806624520cac033121905ae0198053173d04de0198053126904860298033126104060198053123103660198053125501ce019805300e5033e02989168153014c496405980a60162035c0531251015e0298bc2807f014c492401f80a600cc2ef4009912a224c004814b112e007c8978655007e02a403580cf13fa036402b810102421a0c306860f098a035c03d80691db60a2c0fb816b269904864498895003e01ac06781370296002489789fd0caa00fc05480d90202225c02b8f5102422d245a3865d032a2a9a090c893112a007c03580cf026e052c004912f13fa195401f80a901b2040402b88971ea204845478a9114f6221c0cacd7b187a201c16f8004826f) (ReplayFast.packedGroup 6 0x20c0f881af1bd20a8c2b9806502b20f7c10481dd260e3b740d686d50c26183409b88070296474c098865706ee142444f810b0ea1052e1f0810302b2254c62580d506864e24a2d8377113e3d444ae88d2826f1ae46c08b808217042c3bb9000824f141c5c0410b82b24c1c1f081030f3a0074568861301662ab419a410382b2020c0048103021642c41ef9265286a0a8c0d681190ae608242c581db00b904660ac83d92162159c14d866100d1042e08585c5177a087c14692648217006c004810302b23262083c01b0102499414c82a30c26441c2b19281030a4a14218410382b206bca1a8107023227d400181af02b250d4083811913ea1194308845f08ae19ec08181ab0342226478b91cd021504660ac81af286a06ac6fb9455099a171470880b08217181478b8662820f056422f8457035e19eca1a81030c0e182c4fa80030ede041c232804f077a53ba083c159286a19ec30589f50c0e1a948e981570e7e520a081c6a11aba080c8bb8d8f0c16119439040f78cee0a8c2cc80930ba23d2a06dc3c50826105407b80db040a119425188dd11be4a0438b871d1582132c06e40db9606104c56880f70946237494081f5156a036c08185870e3a226c0014103a502128c46e92051702040c46f867682071ae444d938081d7037433f40db9606128c19680eb0016040c94088dd09aa2b3c06d410380161a8c04783c9186e1fb408340eb9606128c075805d068230dc3f6811881ef128c46e805c81d72bac18c832d047e00740f08d41065a2c0c11f810b144203ac5bd80f7170a270c6628899170220249a58b0481d72bac10c80eb198a0e9458c40eb95d60864581832d047e042c4748b69144203ac10282a10d06139459f81e10632007446589e7170a148c3ae810304a20cdc19d916505da05cc2028971124202a401885c90c8635c437686c70d8a06fa07bc83b047e2c0c19681270216036c07b410b9442128c3fb87f911ba042c1024127894601741a08c370233236c083d00116fd03de5758319065a08fc00e8b0303c2288407b8337067605cc083810301d707e40858bd101d5040e58184a303c203dc41d823f065a081415087f909ca2cfc5b4890b08d6040a083c32d047e28844658b0313ce0bc4179840512e202a45b48579020e042e0fc94bd07b9041e196823f040a1fe42728b3f228e22645a7410395d60c64196823f003a232c4f38337067605cc2028971015217248a38b4f11322dec4068a8081ef0cb411f801d07c2103458c88091acd036e00593d30d464d02047c00b09ca4f4a030c103016101463e387c5007d00ce5a789e7152e3ca401988e08053256409b401d956a55d45754015952e2264996401183f64282002c14b001200549158005002200745b58cb91635007644a80091f0200549158005029600740288011002a0014004922b112a3e040a5889301b62c3458989d300c2002c5848637020e00a455e80b3076233ac1a540618012001400a80db11262c4c58689bf00a20434008922b112a3e040a588970be6018455e8319023213bc583883b225e0be45888aa103d60df404740db802237040a5406180a2196400a8009112e462486780d507720624308810b099e1ad2028c897000a225400a8f5100a2225c0028895002a3d44008814b1506370454640518022052c004800500c2005491588951f020142030cb531b822c32028c74b003b32c45874011802a0014004922b112a3e040a58cb11615001600883b7021a225400a801d16a22d140048f5911262d249158f810296293447a8d6311e200142198b4b100e20340308903278e0cfc561888b19d6323c1468bbf07b2126449981c31eba30fc0344011912a005400e800924563e040a5805115860eac0088903149a23d40028433080e33741ec4011912a2a2400a8b4500123d644498f81169a27347f78731163e44bc0084051803a2254544814b06fe014444a8009003a2d0c5a2801516a21afc0028893169248ac7c0889711ea358c47884331696201c406924d177e2d3411e89030f16036c71f8653061e151443640db803a22544498b49001200549158b51168a3e04478880d169a2d0c0a586bf000a201c47a84331ac62d2c6478319065a11ac5538a210f4a2d1c065c1eb011f16fc1ff808e80a32254004801d16862d1400a8b5102961afc0028a89065a3d644498b4924563e0458f8fef169a358c4788b4b100e493462180511c7e081455387a50086193c5a34051912a002400e8b45002a052c9158f8111262d247ac8a89163e23c44038d6316963fbc5a6864706fe228c453865f129e3f3c55382e90432010c129401d802a00745b580f70012224c0288b2f01962a649e380da819700545b5874b029501465b58da516f9007607b80510012005491588951f02052c0658127003a17cc32a8659150a2a344d58118803b002400a922b003a03dc2f490430296014418c88951f02222c37c81d30e2603bc07682d1026e066c37d888483a7014444a80091f0200740a580f71ac6032c44981d306fa090c5b28aab129e0dd2121c88b0bd2052c18c8009002a48ac44285e9112a00247c08d310c49074e028889500123e0400e814b063203dc2f481d306be18943998e2083a7014400e814b063203dc0658015112e224c0e987011a2638fc9b6835e83a722540048f810bd22d848978b2309da)) (q (ReplayFast.packedGroup 6 0x1459681f127a2002c0dc8753156a1d9c3af8b8516f629e44dc81ad258a241c0fcc7cd17b6314c2ec41ad801606e43a98005165a2ad43b38b8503e24f443af8b7b137207e453c8069009e2bac38d87db134e4bb45c08b5d169e15642ab81ad160650ac3968379101208420d6c00b27a24bb45a780d50c26060c5758215086a06b458c4215a7a2002c06a887704220de4124813501be0d8a108c87706b60d74108821501da03bc02941f9965a2ad43af8b7b00161d9c5c28a7927a2035457588771e120d34581837907522c6421a83e906b6091c51641b9800a2bac0f893d10ea6002c54b81b9156a08bc59687670ebe2e145bd8a79137201a406b81f9069a50fc1e141f9a7a2002c53c89b900d2035c0fc885b0c1d07e600581fb03f2133453c89b900d2035c932817d016222640848e8d035650220fcc85b03f108be3a9800b10ea06843248635169e4d2c5eb41b983e200149e887530016080463181f1000a4f443a9800b009206e44318899000a0c5a0dcc005165a07c43a98b7b0eb64f440dc83a71632002c1008b8500ee08247848b0315d610d41bc8f7705d235fc139421f9632002c5c2807727a208247848e231605082600580d7180101de26a807683f3002c6dc888083e300145c441df81aa0e5c32688fc83a71e0c80341cb89d64e8a0d6c06300ca002c30892c50cc5068690c800a8327035c70480688207002c2a9810282eb137439141378016040e3ca810300161e5409b417389a6266401c414b90ea168c30e4137986e2244005413181a6062a093c0791e71046600580d51a0a184c1a7940f22760af400d82068207002cab084d500161e5430980d71a121c8c10181fb068e01a403d88eb0b323ee442e85350b5a177207bc8bf101a167c47840af917e20348b7883e8113274409340778fde1c92004c10300121ae407b80eb260e037403b9175080e0f4c26a84cf0b2a163405780890232077c44e889b03e63d0c1cc8907259205d2044c077080e1ae408c810301d603dc98380dd03b2083c03b91750b2a02bc203858d099e13541e88009113a08bc11282332a8a2eec5e98dbb0b7a21a40b98d1280ef040c07580f7260e037403b834903b2068203bc10301d603dc98380dd026204dc04480770296054c0048395035a0f5c44d8289051e000c03483110126135426785950b1a16f40c941ad86ce01da0d0c10301d603dc98380dd026204dc044807702960d2c1a48377113618240fd81f703e64b2c22e913500060c444c687630b5e064e43481759a264d7c0b9c6391399052e22983931d4a0dda03bc10301d603dc98380dd02a61ae49c4800900ee052c0ab817304620d3c04285bd0b7218240ba87511926463a0bac2390e8a525c4c6417383b207dc0ed806907ae16549658455015e27b4049415783e62bea0a5c131113d01de08180eb01ee4c1c06e813102a6055c14783d7138a02140048077113e4f240fb8069099e1654284814a82af002404984671d7616f42dc8ea5051201a42ca889f029702bc3a84137a856035413d834f1e86076c75d41319246040c07580f7260e0374147938b07ad03de93286a10ce2103c07b40eb8206002409881370da616f42d785b5029603ac93286a10ce203de6ae8c2300f503ae042810321b2184c84080eb01aa055c0b980030eea1d143fd80f708e620c20b9c54b009a07cc1a4951504c617d20abc1fb02ad052e09b85b50b5e1b4c00481030262103c8ba840724ca48c42cc89070c26420407583d3068e077c0a587fb02af20f4390414b8b5e16f40428f931df2152c12f92c8826f00240498137214618a4426860d081e499209bc0090db904c62dc862b1e86024a081c13102061ae408c813102061ae400d9389001204dc04989231eae16f42dc889f099226cc03f82350ea208e46498bb4826f101c22a884d07ae054c14280690992428c7a1413182061ae444d9392821705d412541038012040c085814b24ca19cc098813682974dbc5fa840f012629ac52e41378d0604da085c10b0cee1a0c9328131026f4e244ff4131899a27d47dc87430005042e081800917d615a43398563095a37f4535917507ae115417282d70866184c306938902162264507890700061764436940a8217035444f82e505c21d4421993890cc635d47c988f511e60dec23f8193090640248808a9282070024a1a8681081e21345f540098102056408180090036042c0a58131039606bc0d5845f0cf650d42d986830d461a849c48d5d0c0e0354002863328b62cc47a841318296002400d815902621a8c76f867a8263052c004801b02b2020409881af039504c60ac814b026e22549c4810b020649cc33d8683112e04c209bc14b2712042c08192730012006c0ac8081120e04dc491867b286a1a0c44c8747000605cc1ee8ed3055a055a0b9c14b026e040c08581590102248c33d86831132000c3a39435120e4e2493982b7057e055e4339470829700244f5856f054649941468543057e441a09bc00900360564040813708be072a09bd3890216040c93980090036056404081cb035e19ec341813196624d9464288f482332e2440491be8217002400d81590102115c0e58457001205642b782a324624994146899c8013056408c867b0d4650d4858845702160a340379163086600249bc87b08233042c0d781ad1bd20464151410b8012) (ReplayFast.packedGroup 6 0x4d2c5a7800b01aa0ea41a687191c690526093800b0cb219349a58657002a154c09b8149048e092403cc41d00f223a2124c015024e002c32c864d0cae4d2c2a981370292091c3bb890b0492239a123c00b0f3a4a3c429889b04c505262a98137001603543558e5f218a05243ce8c351632078c13d8aea82930eb49784127824e154c09b8148839301ec3074127800a0054a2d876f165a1dc455a8127152e010c74d889b11322bac5a7838501d2366c00588fd0c1e18441e185930e3250fa093c005002a516c3b58b850aa6002c06a8aa507522c648c486110e7e164c38c87151e121ebc58191ad170103ae46d94bb1761005600580051132226c5a78aeb002a4f4ca2d80eb04a64d2c09388b30752458c566871c824f21d454b8e9b17ad03ae002889b15d622645a7855310e203ac58c8809048d03ae002801528b64f4c09388990016072413980eb050a134c266807b25610a16005871d13ea439c03440eb800a22645a7889b15d62a5c074801527a6516c74d85530016019426a888d0c262384a5c80eb0ced09ce005824109aa1c841a386128393002c06a88b30343184c26a8240802b049c002889b15d622642a9800b029200541298c3509862e1411981a103921c7447484d5185107260058c370fc6237406981c51702062c7ff81c9160506865a7887503422a5a129c0051632226c575889903c72d3c4388cb916d100560028553029204dc568889b15d622645a7800b0d061ab472f8c3713ea2da411990150e3e18143058b2d03fe35bc0278b85186a20241de90eb00290526002889b15d62264005946f02921aac35190c516ba2da40f18d891631078e5758b4f001622cc54b8f2901d223820a4c00528de226c5758899169e154c00588750292078c54b8233140e2f5a123ccb113821ae433b8b5c83c7002c06a81191482184a0a4d46f11d2324420e8246824f001444d8aeb1132049c0a4946f04a6078c005929b0aa6035411982630016397c46f861884c721c44748c91083a39ca129c00528de006c005825301aa098c68292b884c7002c7a68e5e84a70014127caeb03c72a5c5a78553001621d411981a19e522f5a0a4c127000a22640a487e30fda48f20a4c553024e001444c889b00161c7470884d51cbe01a4474928102f619fc7464127824e001444c8b4f1136002c9e9945b03f60a7439084d309aa2cb40a480d507523c2458c8b031bc22da20a4c37903f6001455a889b15d622645a78a971d360f0c07480431b3650fa093c89b113200140938b8927a6516c5e2829e824f001444d8899169e002c093946f03e62f9454b81e3000a2bac43b8dd31631049e0028899169e07d49f18f61170205245c24103824e068408187e30fda002c0028b851702154c1198d388393002c0bc83a3029d040e0d08753024e22bc0028103001606841298b690d462d7472f81270ea6320438f8b2d03fe2ad43b38b85186a093a081c00b0ea6049c0d082531cbe384400288df0d5a040c5688c810e3e1c7459681ff055e1334302860b156a013c1ee83d70ebe1d9c0aa843316f62e1444d8c3515d60ef40e4813f0029094e09381a10ea6002c12988e92502097e26a871c84a7049c0d087530aa6094c52493e284a7002c0d0800511d2049c3a9871d09aa382c614817b260e2d745b48005049f2c64126c0050499040e09381030341049e0938243800a51ba117c74b152d049e0d08005045e2dcc2a9800b024e2c641218ab51e721d643b28b8516f62cb4125824f0d061a8c72f934b04a655f45ae90c50aa621d44388b9b0016308c6ae82579e0601ea129c22f03420014005824f2696049c5b482431e722e14351855316e62ad43b28b2d0496431458c8b4f10e2419caa6901d160632548be424f8342002c2a9800504863ce45c28b73156a1d94596824b218a1d645bd812716321d4c129824f00161fd463e80d7069e24e484b800b0ea214bc3074253800a3ce45c2800b04a6361463e42538016093e2728c9116ba2da4126c1471605092e35587f3099e558a121c1a1000a049c11782430493104c123cb03163210ec5a7887118e62da2121c005024e2c641178b4f16e6002c1218235169e068454b8247165a1d5c5bd889b15d61b2c5b442478aa6002c1238b690d962bac1ca94d30696397c06b860918fa558c03442478016091c5b486cb15d60e54a698e5f11d1091e00587f518fa397c4564243800a2c6443b8b8f11362bac1218dd3152d090e005823581aa503a093c1a1000a08bc093823516b9049e20e8005001613946628b85024e2e3a11ac00b000a10745a786670d9208d479c8b8511662a5c0058901083a2d3c43a8f2917ae2bac9ff839301ae08e663e88eb1cbe0c3427a42358016001411a8b4f01ea2a5c11c8901171e3ca444d88e101d22baa11cc0050016093c61a8b8e846b30d4160422f800a08bc00581a1170a154c4388233113a30d47278aea84672da435c86bd1a6e2d72117c0051076417a0d0c1a1035b0014a2d41a183e21d4c00293d1035a401c00281ad156a0684596875f1ea506860028ab5035a07c49e887530016068406b8c810ffa2e143ae8f528343001400581f10ea6068432b8a970c924d2c31a84d3035a184c38e868316d24f448b19183042b35dc58c41b9a2c60d3a0d6c1f1000a4f443a9800b037208440d686570341084606a8d1c835b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c80a86a306823bcc0f380e300664e942ee84d52a9d038e00293d30fc64054667890b0ed63d844118b290f5e28841578f911cbe4aac07181108067139c01940e3801623a49408a792681000e00181031605000e333800310ea21c407380e31711039e001887510e2039a081c89b18a9039e07386830cd1039e3f1800b26820f2453c928081c73dec33440af888e023e1c28bd880bb474c309403798524d1a019c7ed006d00ae35c86791f01000e0028002802b02a44ca87d68013441c36d4003802a2dec0018b5d0aa60024019805c80130024a3793d300062d7400a8b7b0fc600aa019c807102e1ebc5c0402b97020d945b4400980062d74005800928b6023c5c28b690d7a30d458c802b082655f2015c00316ba002c004945b011e2e145b48c35005600cc00583952ab60d2c72f80d718fa23a2019c0331631023e00a8b7b101a000c5ae805d90e2376c5b440339b122baa015cab50012516c0018b5d001600ac44e8b4f0d9200cc34186ab218a2da413d8a971e52085444e800b0012516c35590c504f63ca40018b5d169e1b242a9887527fe4ebc3058bb300f500ce0018b5d169e0024a2d801516f6002c0198c3500262e12019c00928b600545bd810300162c640198b85101a351c3dc890b253500ce58c800316ba2d3c364800916e6516c00a8b7b00164a3c503814b042e0174109808f11ba1f7408c8b810ab200ca047c00928b621c4648861b160501760018b5d0d920024a2d801516f6040c2a9800b10ea33946858b2d1702092c3ee956080570024a2d800316ba002c575802b170a30d4738402b956a2bac00a8b7b0432002473d8b72801301745758009001600ac0fd808f165a134c50781490c25023e02e8aeb0056080455a801516f6002410c808f152e0e140f081031b5d023e00588751a0a462459686350c9a2d3c9a58ce4805701745758009002a2dec005808f09a6135459680af01aa50fc7848b19160600ac36f8b4e815f2a5c005808f09a62cb426a80030aa604dc5c48f7b16d2017408180af01c62e1407380d7111a21245c040e7a87e19b458c40e396d22e2441d8209287e087a057c00b011e13342698b2d09aa000c2a9813717123dec5b4805d15d62d7400a8b7b02061c5435e8fef170a1e0c55a82191a1636245c08b190f5e50fc120884f01ae01ec9ec8068811f000c2a9813717122da402e8aeb00122d7400a8b7b0016184c06a80d7152e1c8c3fe90d1170a2e040478e591659023e0058a0f0e962d3a02ec0150006154c09b800900ba023c005816d152e2e245ae8b7b13ce040c43a86130c1a035c31a889d0e462d3c84087fd21a2271c5c28b8113aa259c0578ab51a16039c071821305b5023e0058b6916ba2dec2698b2d1b4a366202ec00316ba00545bd800b040608040fd808f09a61354266805d0372013c03494ad072e09ec0c08134811f023c00581fb0012154c309860d037201ec785871c811f002c0fd80090aa621d438d86130c1a227403d8635169e4d2c093405d965a22745a78f6b1d7d00262a9813700060024047805d0012000c5ae801516f6002c0fd8b6902362cb40dc861103c619346d28b4e83c7227433141b98016000c5ae855310ea035403d8f3b1f7222742708967169d046e00581fb04060804004855310ea291c5a7934b0236035403d8f29024f305c7dc411b8016080c10081fb0012291c9a58b4f16d21a0c00586110c6a000c5ae855310ea21c408d80df137a13847dc8b9b0161046e0018dc316b90176004800316ba00540058aeb00ba2cb408d8127040607ec5238b69169e05243088657045d05265a78553001621d406a807b152e3ca47dc80e909c21882093cb7b02362ad410c81030016049c06b872321a21ff45e0412783721c8a08dc78917210176575801516f6002c43a805d09da21cc55a82111cce2a5a02ecaeb0012154c09b8003169e017408d8553002a002400592ed152e2ad409b800316f6049c0f0808fa846023a093c04304320e1408182508237002c10083a7069a035c047c7230b2e1ad202ecb6915d62c640018ccc8013002c26984d5099a182c596800928463c24a1f834f00d22c0c8b182b1000600545bd8103152a2e0402e8aeb113a2d3c40b811a80bb2c6421a8a648057002c2318a1d152e084455a400980162b341bc84cd0c16135400a8b7b10ee080c10081fb00d22ad40be80b101be0db46da8aea800700540058003011e4f4ca2d80090d4a49943508203005601743fe91630b4e200202ecd09001500ae015805c8013023ca2d93d3002a000c0058b7b0aa619dc35c800926ee00ac2e740098cee42ec4468008811f002c00a855310e21a8c33b86b9011e51bc0938c9121762ec463e94b2824f002c047946f0aa61a8c33b86b91606049c474841d28a1049e00586a30aa619dc35c801516f621c409387dd130d049e00586a30aa619dc35c80152725023e2a9800b0d4619dc35c867f002a000c4388137024e184c26a808f0fc61fb4a59408f80161a8c047817b1c15049e351867f297205e406d8c3709c90056002812728de00543b593d30292154c0058871011208cc4784149800a0054093946f27a6154c3f194fc824f224c44c81270292226c12741278292049c00a945b0ede198a0a4c12700161964326865702920054a2d876b170a226c575824703c62c62123cb69165a) (ReplayFast.packedGroup 6 0x69c48e419f96820a720bfc39718964374007402f87f2452418c802e81170a4c146808b012615849058b5882f311541b741498fa6015a09ac3930812125461d819f01020ddc44d81a2820f30e40e440fb8cae06040a481c301f501761d980c5026900d60bc876f190200d402e90d10fc6134c6ec92190caa1ee408341798ede320402e87db09a63c0c3d3817e820f2bdc9158f331eea0a7c6ac405d806a3ccc2698dd90ede486432b86551e2e32043dc810724aa35644d7817900ba3dd412c938927a6095c82d83d884af1dbc90c84d3006a376478b8c81020e49546ac8f3300ba3dd412c8a0125c2195c4d7802b272901760bc876f2432195c26980351bb2320478b810724aa35644d78f331e0635cc0bf805d1cc216dc41a83da82f305e401a84d31bb23ccc3b78c811e2e041c92a8d592432195c4d7865525c21ee444d916702fe3dd40348a0104b248c401593d316062854151417f806a1dbc269872109f6095c12d875082f31dbc90c865709a600d46ec8c811e2e041c92a8d59135e1954970889b02f201a450092311d1905e601a876f1902134c78b810724aa356479992190caa1c8421f805d1eea05fc4738257121609ac1338494820f1dbc90c865525c232043fe805d113609a4083817907b23a320bcc17d02f23562083c76f19021fb490c8655113600d43fe84d31bb23ccc9708f170f722b947878d590d723d0c7ba8c09020e2c0ca0b82a3949a2bb2134c76f19021fb49c4889b0ffa29e401a8f3309a6376490c86570caa3c5c39087b9053e35647ba84fb1e0609a449b8575035e3c3a134d465241609a214fd3d30d0637ca02ec18522c6356201ac76f2432195c32a84d30e42320401a87ed14f21ff402e81fb03b65054134c2690c26458c85a4269935e0ae41ee405d91361dbc64080350fb61ff490c865525c2134c7ed80d7134e184c8b1817d215e3a3201ac89b0ede4b8490c8655190200d461b84d31e2e397c30987e30fee195c02682570e420174485927d260a3a3202ec0d7078228840bf82b9135e397c1ee85850ae600ac21440358ede486432b804d04ae195497084d31e2e1c84640803503f6017444687e5120a035c3099163030605f41a580b104d20a7c44d84bd07863534084426986d24bac954849b0785095e269876f190209a478185ab29bd01763b784d30e4207ec78b8c8124aa10fc3098a0104ad00d63b792190cae01342698f170e42320401a8fdb1442006c14f9255087e017214fc76f243219542698c8115ee0a7c3a884ff20510a7e41694df0e92152a14ec60d0c1e133c7ba806885332ddc3048722851f0c3c6f7807e850b00145754275897a0f6a139c4d5250a3a42131c4d5105d094e00588d280e701cc4b2424f8c2602cc2464249a6ce1852123c97d17bd08de1d98efa845f125442c8498816b4fac05a894084531a5c3e28e1c843f1114532409d813a0d7200cc01904b9085635e9184842705fc0e6415582aa0f62104c0a305a205aa0f3c2251bc5078e2d081212ab907760df86ea83731d5463c8e9505aa069c72e41a383b208da0b9d085093104ee255871c816f02dc05f819482533e443d9411d86b231d2075c41d1f1a4a5461a811d01d64d0472f828d254211dc240843d196903ae7c687e317621fa47b780d700fe1204007954d22f901c694a8c3500e2103408e922901d50476351870f1b7901c694a8c3500e23e14075cb69170a2dec7ce8b5c80e34a540388c350d4603ac47487b916d22e145968ef516f503ae7c688df00b630a461a909a80e34a5461a875300e20b02004cf8d252a193407580090276397c35586a311be04a408e81b9277d04a6146854323a22a542b58899153d00267c6864d01d64a540949341081a397c35586a303460a3400480c904ba0f5c2438139890204e2004c64d098a13e40b98d3b0b6200248398548825319340949295160506e694a946f00061e6c038413b9f1a03ac94a88e90c1a4d04614811d09aa109ca3780a4823b0ecc7c69295023a23a4306860f091e30a426484d50b0e03243da8a4903ba09c444c8792823b0ecc0dc8f8d252a1ab472f86ab0346237c184813b0c1603240b981e301261b6c9da94e32996483408e863283c703f46f681af0c66039e44c80e682e7140c741413b86120ecc69d863f02c222f426684ab113a1ed452488990f264c241384129878a06e409483b3009606045d8813b1b7a4254614413b8d56068c2d881731a7604ec262825c82e7032427c913082534a547c680a528de30443f1817309a64b9c3568e5f0346237c391901b0c22192c07382b5144215ac2a4923f025e04a441b93b509290606069818083731a8c20c93c51b7a159c6144071a52a1f8c9f1871d09aa13346148071152a0f241578e5e834b1ab463e41638d56397c351928102c6308a0d1c6ab1cbe1a8c145855e833b1e3c2eb855083030ecc8f84177847a4c2441387b0827b06740d2813c8293012c1d08149012608a40a58069099e15442c7860c81f703ec0bb414980960e840a48069013213140a58225295a25e20a5c275056a09da0a4c4cf0ba2154209bcf7929ca1b740d1813c824f111c5ec411b910e55fa08cc81302d5040e226907681cf12b4281952881c7061c3bc4003999e1f8c00187952ac20f2426a8a79083a1db4485400381ce333c07188ff16d22d7435e800281cf)) (q (ReplayFast.packedGroup 6 0x516480840d0cb24a9447588291171033e380847b08ea101445f85c509861f0c3e086f1086210643dc864703761af436386c50cda0e9433082c502d609fc44285e7078e033c4a6814507990f1e1f683c6858b0b1402b865b20960794167466d880a47ac207843b0c7219ae44c8508837706ec333c89b0a2119962b685670125198e4ec83a28cc310ec207865f9202197647288e30ade30a232dc0bf0e0211d43008707209519664808aee8cab079410d81d6837706ec2024653917e300a323c31b074a191c8f580051bae103a327c69522b1192e207831b074a10c447290c511c6051c2b74647878a18be44d850688f71c042e284c3075630d423d4195832a19a2252c8bf1f4d11ee38084c3075610142e287b9081e11ec2528427087618bc31c4641881e109c31fc43b0c7b101431cca6506d918be20784270876101445f8431113218ae63983b88c531694a5281a28c0f400c6fe95330b451746207857511d21014309860f0ba208cc213843b16091746801858720b251d42d195611ee205ec71c44a58aea23a41f08701086210146489281082e17441d186070772182c30d86290c26183c82c84c90b4a068c86a862702b2037444d9319094a1ddc11385768c5302cc44d8625874a0a14287831929d5186e20286199f620db2305c65718bd181e2ba87010c9a14fc30690590466181644c81ba8ba3103c2e885f7894617d644e85df886210141dc85db9f62176644d836c8ba30e9478884308b9b104c13d447b8b9a10c435e84050ba206ee6b1836c836f06ec0db847a8ba3173c47b84308b9b101400288bf0b9a173e44d84a28b9b30c4218448d874a226c24645c9863610ec45f88f90f460f1a2e3c5071109171620283fb0f760cea2e1c4050f7a0fea2ddc1a901250e061428381086916e61d5800b077210c43428e5485f72bfc17d45b78d76252a1b7c69906dd0d0e6a783428b6b018c50445b38cce1ac200bc667002d057e333815e8b5b199c35745718cce15c20b0c66702c1169e33386d6834719fc0d145a58cee068a2d1c67b0345037606e81a282a305440d145a18cde068a2b4c5690345167e35081a28b371a940d145858d52068a2bdc673034505360a681a282a7054c0d1415982b2068a2bac6a30345158e2b181a28adf1a9c0d1456d8daa068a2b5c56d0345159e36981a28abf15bc0d1455b8ace068a2acc8cb067e2eaa2abc88b11960cfc766448b9076091a104c8c1041101562458054807b1df401e438782360e1a147c78f051d0f3e44e83b685af1e0c4b741438f2a0b5a05bc57b028500de03380368047008c05b406f8ef601ba051c8c10145059e3c4816681ff1df407f4027804e0f3a2aac0671ab90ab61cb82ac8303195c0c040038006002a155d1630555151e2c38c448a8b1e24a614437874e10da045c295011514fe35590948a7b1f9c679452d895214b229ac681034514be98884d30cae36e43fe44e587f60db421a875d09c90d064348865060e0f4212ec25d068114465268284800b00144a0450f800a52fa00ec005003914360028ff08a1300149a54233800a08ca180c0050601141e002887a80a700140294503800a3cf2048c005012113fe00289f689f3001469944f5800a526a160c005058113c60028f6a89df001474d44eb800a528a272c0051781137e002941889bb001482444d9800a3f8a261c0051bc912e600293e4895b0014a5344ab800a27a2252c0052399128e00288088927001433e4491800a4202246c00527f9120e00293e088ff00149694477800a509223ac00527dd11ce002945c88df001493d446d800a4f4a234c005277d119600293aa88c700149a0445d800a4182228c0051e7510fe0028f28887b001466b43c3800a0f0a21ac005156910c60028b68883300144f3440f800a2c62204c005121510160028b80878300141e043fb800a2e121fcc00512090f460028906877b001459643bb800a198a1dcc005169d0ede0028b8c8763001433243ab800a2cfa1d2c00515a10e8e0028a968743001444f4375800a1e6a19dc00516e5091e0028b8e835f00141ba8b6917122cfc349846b067e002c1c186b90d7a068c0d78807203234cc77089f0835f0cfc1ba8383000a2da435e81a30d720dd45c48b3f0d26279c19f800b1b4230f446a8ad1084e0fec123897d118e2edc5b9811b06c20b0c19d809313e205644f581ae870700146588e3a86eb00145b48b89167e0cfc0058b8d26960dd21bec3e505a204821bdc2d107690dd634988f508da23521b7c1bb0dcd072603d81c886db00145bd41c98392136430843698c1e184c324913a86bf0014575838316310d7694283d886871ec404587ae8683031405841af835e06ac340920101610cfe45b81f08677248c3cc4335852611747c54317882614fa0b9c17309390c560ed8ffa825b04b461d42f98ebe342a179c59713410bc614683dc85db3b5403440db8d7a068c00286b901b623a46c3867a832b15642aa8194833f397c0cf42e19d161ed43d88ebb0b6e297216bc61316ee135438d956085ab015c8d042b78fb61ec498887af1f224c0204ec0a101390ab686290a50e990a8e1cb90c5214a320a14fc6490b8d0a76474826b87ae0a3472f426983ca066a05cc0b90f5d099e32b819e84b7101c1a7834b074e081a12bc41d1dfd058e3568162834700145ae4045808a) (ReplayFast.packedGroup 6 0x1ee41d5800f074a0c6c1c480bd084e0fac0f083ed18a223a223dc58507990fae1d283ab07d60e8a1f6c683121d0fae218890f0d0632a423143c781ba068a007c0b709d60eac00b81f10022103c441887706761ee48228201000a003c1d6cdd7084d003e648800f0d062f221cec31706fb104c1a583490547437422240b7816e22741dc8431016e176c202426384c60a8a05bc0b707560044207887d002e0cec3dc82850a0e0c641d2821101aa0c5c0f885c326220f441ce92ed06f90e7626a8f090e320e5e10181f886fb10c413eccb9077102de05b85f3076e22641b6801104fa101205bc011080a02dc44c837b86da09f613e8a6482bf15fc3258426825f22742518e86816f04bc0af83a5002e00440f885090772220c43b833b08621ee41928c91016e0dbe34190fc864b1424191c40f0643407421340b78c3a1674648857f0d0610242fc851b10760fac05b415f8a1221f418c828511e2226c002405980b2265c3ec412f8a120ee4008840f0862101420c836f00a221f42028e2110320df2008c01706760c8c0978011084e141c0af81f107560f3c218869306420ca4086887d0896277444e81a1910621f41dc850906f6187a0afc507084e0c6c1d2839d075610c420e93ff07960a8c05981fb0aca22741dc83b702be158c2b7862882bf21dc3428d2c80230c8c00b833b0f7217d41428319074a428420383a900221cb42b2806502be23a404083c70889057e2fa828506320e9400b833b06460ea42038e7f0f7200442b2872d09961c7421a840503e20b3c2e1412f825e005c19d832302be109c283831b073a0e9486680d50341057e191942b074a0c642fa8284825f0c8c00b833b0f7204bc2ba859f064a50ac1d2815f06320a12192c4270a0e498418d83a4825f0c8c441801706761ee409784270a0e0c6c1ce83a51ede2a943ca81df0c6a195c0f88d09077214241de85c30ed633941b6412f8d060c8c441887d080a1064a1583a506320c7418f8285113a14241928a0d03e21f1c0974325864650ac1d28319050a22742848683110621f45cd43238f72005c19d85f50a0e0a1418c83a506460e5c3ca81f10b860fb41d18431064a0eb21f6c59f0b3601a4101947b05123c243df807a872f0c8c00b833b0bea141c1428319074a39fc21a83a3080a1ee40ed8c9103e2170c1cb83ed0d72168c16781531a110fb6202888317ae18141dc43ad8e960ee21cbc017067617d414281db08620e8c44186bd17ae0c941dc42cf8ea61dac1674323875617d41428319074a141c1d6840707460c8c16283258862226400280ce86470eac2188319074a101400b832506460e8c19d82c511320db46b186b90d8e1b1453285a3089a0e5a1d6c5f5050a005c19d850706320e9473f8435080e10c420287b9075a07c48f583fb07da11d644c84679c260ee21f6c3fb080a200c1b643ad8756005c18c83a5064a0c8c1d1833b0862101446585ad058a22641b68d630d8e1b145328433089a0f641cbc05321ba12848da80dc858b0ee428490ee855b0db413fc89d03fb14246b1419587263dbc0e584d50c1a4c440ca41db8c6a13ac82a8450836f26bc309860f09a6065644e83ba82bf114c2cf859b250a51b403483d7055e0a243df80dc825f06540f8887710fa25ca080cd3907f5033e43e8dda802f1ee438084c30b8a033c213801712023ada00bc101019e11ec202870109861f0c3e084310f72076c00b832d14ca06dc1b640178f7210143e087c30e02130c2e2847b019e04040ed840f0be6220c2138475074a3244341815f002e003c059812f09d617f2097c00f01661ee464886830826220c2f98701072e0eb4a50812f050a10d4191832503fa006c665870108ea17cc2fe8601076e13643818f9b06da1dd428041fd8862106406384a1034e22fc701881b0589005e21383a5082617cc3808405117e0d140408445002e0e5c1b3827e802f005c0be840f08620a140fe80691b1215ba0fec40f04c207f423382c30559005e0be801703ee0f362b78068855b0a14192832302fa1c042f984310832081c03385b3079a03720afc0cf084e1c0426187b91922104c20287c10f8611ec08081db0be60d241a580e30102111486e82ad07da01a42b7815f002e031a222c3dd109a0c521f6c285064a0c8c1a58349081e22fc2188419055e07dc75d80c705860f3625081a705890b3e7cd836c858b0f94301816a855b104c34185f3079e40c2040c081062a01ba0edc4270e02101421984a3058a0b3c1d28c9108260e5c8be8c4b02fa0d241a5954d062a076c1568081015a0f1e0af856e859f103c2f98883086210641e7844508860b3c090949f007d0b3e45f88190d8a23c2162c4330be6220c213870108ea10c41d184eb04fe0e9405e831d063e243c34a80270bfd09fe209917d189643741a5834f072a5532080c701098611ec23a84050b8a1bc43dc8653078e17841dc827f020109f644e84a2820311ec1e385e1077204040ebc89d0509040623d83c7058a00141b68405117e10c408086c511f5040645f843102021b1c47d410188320bbc2f085e50de2318468587570e0a13cc4bf8981059e040413e81d6878f1c0423d8475094a1012162c70108f611d420288bf0de22264255427f913a197c25141b7881e0e9445f841911e6180c0dd881b036e00fc2469548837722fc1f282ff11e5))) (q (q (ReplayFast.packedGroup 6 0x49e1b684310e3a13540ed843508ee34247b78379024e0e4c14241db86da22fc20c82d702ca015c5328c1d05650756213843111320ee478f817e83a7383414240c1802207c42e1800f002e0cec00387b9018222640ddc76b016e29e4942803511360a14061830f05ae3924731814f1eea0f64058843308ae037c2bb820f06c5030e01a8a790ed602dc44d92851cde030c22b845519de30142bb92b31cc6121443240c38ed639bc76080b70e820f640a78d08818300440f885c3001e005c19d8431080a0db400281bb01820db43dc81d5086a074c06141d586da1ee43c180b71c92037445f88f114ca1ae421985a307b2167c94241d38ebe1bdc5f881d683770db41b28430816f133438e4011801e005c19d8405117e1ee4008840d054a23a44808575011202da067c36d07f6101421a880303ad02de6ed84308023005c202800f00220db419d803307f6109c44d8fff05090046008800f002e0cec20287b9019e197448088e907f6107461484d50c2602dc1d1860b1fba0ef487883b8816f101408680b6819f10c435e84050e4e003c45f8c35296503067d883b8816f26bc17b85a28023003c008840481430d942ba40598ee23b9a008c4310aea1af461a8100801f1014218840f00b200441d1800f03e2005c19d84050f7200d405082a5113610247b08a790ed64a0438e88e9099a397c44c82b5055e3aec04083d71cc6021449b40a181420e942078431084e0f8c05b85750d7a172205bc40f084e028421d88bf08621ee447188e90812396c7b082b90dbe18aa050c0d50285004600781f1002e0cec20287b900220e9418b87952536109c20480a106da29e4ab040a1a91e103a008c40f086200442fb8f108023003c0f880b7084e101400b833b0022103c21881bd0832028412740b7881e010e81584308023103c218883b08120a948158426801f103c00b833b0be6001c218840508321ee446585c30f8e1f141e8800f0d062334467869900d624fc008810d037a076c06083a5016e033c1b68a650946074c21a804301874c441de40c1821a103c2028389018202cc307861309a60eec19b81e11cde0dea060c339081d00462078405067610c41d18011074a030402cc05906d9030698888cb07a2103c2f98a790ed639bc38e8bdb099a0ad40fc81f5013603041cf817e801f170c20780170676001c3dc800f0746004470383a480b329946b184412081004698883bd11960f442078405042202dc21a836d000a1d7c37b8ca10772077c14284a307022f62007c4050b86005c19d88bf0f72004402c800e80871f1c3e2806b127e010c06140cf821a103c1af838d03a610d202cc8cb07a202dc1b6805914c902de01a904504bd01662078431037a1b9c05d84a2802304349888450801f0e942498d9e800f005c19d84050f72004405b83a3000e033c007805908a2076c3ca81f12622170a02cc40f086206f443b833b0832016421d8443084e0c5c05081f10f8e06f41b086e680b3103c21881bd10ee21f419d841900b2109c18b80a103e21f1c46a83fd037600fa02cc3c50a0e29942ec400f816e0e8c008840f001e10d400b84310832160c0ea842708760e340de91cf2202273c23883e700b1075600b833b0b06033c0038011001e21f4218840508321ee418b81f107a2170c3e38699007e07541b6803504bf39bc53c876b072d07562078a65043e128c2218121208606de44e83b8819f005c19d8007086202dc20283a506320a14067868303aa0db46b186b90d7a06dc2d141d5874a0c640bfc89b0509033e20284310022103c05b83a3037a001c0078877014a109c05083a506320a140268435002e0cec06785c102fe07c4152889b08120db441d81d50c6a307c228424f87ea0fdc02c41d5871a06f453284430dce473c16e89430fb105fe1d2815f9c0e103a067c3a3081e10c40de84310dd202ee44e850881431ee42bc857d0b061f140f8928111d22c942ba4007816e0e8c008840f001e10d41c68431037a21dc00b83ab09d6001c1d280a5017a473c05085830b0217ea050c0a1107610c420789b51106106402c8695121d0286218840f136a07c421388830f720fb423140078022005c19d87b9000e170c204815f03e1001e00b833b016e13ac1d58431110621dc3dc80070ed61c7425880a1049e07c2050c88310ee17e43418c910c5d001e202836d14ca00141b68017067605fc101832d016e13ac1d5800f086a004420784310746101420c87b9086610ec21380a1000e07c2050cc91189605f406783cc800f110421d888310ee1f14349824f0bfa02ec0508051077e0cac4bd800703aa0be4260417f802e0cec05b84eb07560044218888310ee10143dc8e6f06da29940bf81f1049e12c4391417f881e10ec21384a3086605fc1ce424f8d2617e2007c0b70022103c4418877002e0cec21887b9001e170c3c1824f075613ac4da8693074a08046ab8724849f005c19d800f0b861ee465580170676003c2e18783002208fc20780b7074610143dc83a509260e2465481ff049e097c034424f8f8a1f1c3de8431074606f420c816501522594163400f816e004400b833b0f7207c4007824f084e141c18d83a504021e54a8a829925764312127c40f054a0c5c20487830e3e0e8c1d283890f0607fc72f88e925021354127400f802e07c4008840f086202dc1d188830676) (ReplayFast.packedGroup 6 0x312085c42f02050316287846b003a08fc14282ab04860cec1d280470772016c21782c1063210643dc816b018a042c44285eb0bda069c0f2870a8217043423584ff176205940df84310a12119437540c5808e0ef41fd85cb0861016e16083bd07f610643dc833f03e2016c83c8e1d11a60cc4200870d1aca12ec08580571c4234444b1881505e9016e0f8833f07f6106402d868d0d1e41e4469803f06621c34062870b01da0cf2062c057018a205440989df02d50316749851d13a9016e0f8833f11a1011e1fd83a505560cec1218285003a143c218804706fe10bc02d8405011213fc6b68eb10f7203141d586570aea28d2062c513083217842f385e5077222640dc836c80b7143c00e82850556011c1fd83791762016c0c585850189062e21784310d7a32241b6889903160ee2062c181038a012c06284710ca2110c1ce92e50c5a168a238c4270862114678f83b886ff143c00e82850556011c1fd837f085f22fc46188c1080a109c5d8805b07ef07142c280c486ff0074155848b113214241dc8431050a143c0c5cd3918e610141ab8bb113ca06041d540478862012c3dc8379067e07c43fd84830efa22641dc8509233e0eac32b88f11e3e31cc403842708663dcc0238279061220142c885950aa103160a98a71031603142af81a286071ee45f042bf8ffa0714205822e80331944025844308ce04fc0498019030a18c2155c3f7050a00742878379074a0dfc15587ed0ffa11b40f883a30f7212140e2830f0f722f8424a42ab850a0e941bf83a307ee1ee400e850f06f211c41fc82ab0386071404990d1060607c4236833f11a611fc1f08179092d0aae23883f9086207c4236833f07f60a141d283f70f7200742878379057e0c0c049848d055612642178447084e102c94290d10b16101469c8e9d0d721142217c431134623d420286b90d7a43440a685a2857f10c419f849f093a458c15f843302f223d421786b90d7a05ec2d1448d8f7212160bc86d9084d11c63f184710866101445f808911e511c63f184050a1e0a141d2837f074630dc0e2808908420fec1bc84990862236c06d446781fa110a06dc8bf1ffe23c406d84268887194478643f787ee1ee4142801d0a1e10c41fd83a506fe0e8c22183bd0f1214dc1d584710fc61014044846705d3012c042889909fa1944091854f05d2170442044718f7236fc0f8444387ee10c43dc850f06f2110c86887e308da07c41fc847088ef32241b644719c3a1a0c343856b06c6068ca328932888710c41fb83fb050a0e941bf850f06f21014044844303e239641b6866b1a71114621982ab0b49110e1fd85cb07461ee461b87f7038a110a0eec3b908ca1b0c0ee44439346210417483ea8857108411b43f78fda1ff43f787db080a0074287830f050a0cfc1bc83a506fe0e8c0e283eb07eb04bc1f6c8990c710fae2198447092a4a1421343e78ad61eba17dc1530b4501ce36386c511da23bc42182a722de01cc17d413182a604c21e6c55b0b490f0e403923e877f108412c439f81fa070ca77813d0ada06c200cc9ef00310e76328813f1d5e068c215901b0a910b8e4aa878f061e0b8c091882901fd0e5e3c7830f010a1754368812286f7057419d436382a6068a02ec04b098e01740b34361842a10c21a2c40911cd0d0620281fd06d90ce618a8337880a0cae00783fa862f1e2429b43158c922d9a185c17907b10c1606e85a285f328141d542f794360ef216ec3190ca50b1e2268120811f023c1d142b386fe0e8a156c4ad081d0a8e2188d79081d0a6677b8fd8851338c41dc427fa6221e0c1878a9d0e39093e849828484570d2c1a78201078507e644c83b8802322641db400f88ce10c2003c011001e101400388990756002c45f83b90a12178447887a11109077e263825900bb071402e412f8c5610c201bc4a31c05005e3b8882b04560c143a888690a5a1c72008c00f000e005c3dc8011049e00dc002840506da07f419d81f900a204bc0f8413b8f063922028c12708120bdc3c18e4900a2054c06e813b0e3a0b5c2c985a480a31e0c2d185350b0a15bc09d85732ade01a42d5830b142500de3dc80170676001c007801103f2093c202836d0756002c0fe8051081a077c47486b30b0a15bc03481ff24ea00dc332828929ea097e8b6871f0e46056406e857b0f1212a4a23809280a3005c19d800f002210141d5836d03fa093c73f83a5086207c40eb88bf0832299460e8ec5089a04848e08050849f001421381d3055a10120fcc40506da1bdc1d5800b0ca50046002836d080a22fc00881fd113a128c4794127a4fa23942b79280802310141b6827f086a10141b682850432342c008836d086a1d7c1de875d07f61d4c14280070c7a11342278433001e0eac0058405117e10c420c87b9024e0e940ef81f10d2607e42008d9e83f322fc0288c1d0241077e37b86530cbd049e2358427080a003c1d58017067610643dc832d080e049c0ef91b5069e080c88a83d921120c5473081f106821f142eb806902ca054c17e800c83bf0d1438f4127884e101c0078017067632741a582a308721cb2060ca65080900462028005117e00445d6828480231014003800f00160eac1b686f7117e2274255400f800e005c19d8431080a1ee4007801103e2170c3e387c50182109c0ea836d024e1d4c3c18619086a0ee40edcf9b03ad)) (q (ReplayFast.packedGroup 6 0xdfc44c850f0a121df40b2806500960fec02a8dbd073b34e4202437f8356007402d80150862012c1fd836d06fe1ae435e85090ca2169480d85870ab615442a484050ea64d0a1bfc1ab008e118c281433d949a109a153d3091c0106fe328804b20e2110a0d5c01508620fec355856f0b1e164c46086bd08ee10c435e83ab00b60074025877d1132152c0df83b882cb143c00e805b002a10c4025828506f2059434186ab0b26002c1d582a70efa22648dc91af07720edc0498d2d038602cc75581ab09321034198cf1f084d0a9e0b2856f06da10c46ef83fa837f0edc7d44165808e238a00ac0150861028611b855b244e068c2d281a902c900560df83fb008e016c142850f002a0eac0508463054e23a46148303080a00242ad87af034627cc2d243039ffe109a153c1bf008e02842318427022b212c14240a1837e00541d583fb077a172c02d850f0d0615d435e8d39080a00241dc846521f900561fd8015037e0ef4023801d01ca02842c2856f00d20454202808923be016419d41158a1e011c14283bd01ca15bc2c28069046e087421381151c190876146854302f215ec4ce4115850a0ef4072856f0b0a01a440391d1084e19ac52640a1802a06fc023801d0a1e02840df83fb077a0a14202808923be036c19d40a18be6118c11b85dd11d230a420f855b0b32489c2a392cf09b500560df83bd07f6011c287836d08620bcc213840d0142002c1d5801508c501162b58178802b232c1d2841900b60434142801d047e143c235868305ea20343ad85cb054e04541818643043a295474a80bf002a399425a80450a550c0e406919485eb20343ad879f000e33f2050c36d008e143c03888e90142101210ec643101a1d6c52a85fd10fe35c4363821c85e70db40adcff7050900561d7815b002909e672c8430843b3a5439b8735043a100a0fac1f504d3089c6f141bf867e0fec14283a500b6143c21881bf04d21b1c3628279020605aa13cc3a503e210c419f83fb08320bcc34c869704f10bce1d281f1086211b419f83fb083223443e787d10567155c02b42ab9c1e353c3d7856b0abe156c0bc8093250a0552134c3fb077a10c42e581f1067e10642ab86e90d2e09a413ccc6f00ad09a61fd8431067e04660818ec5023223c20dfc43103e2155c21881f107f6043423582690d8e1b140df8815089a3a1a134c431067e0fec086846b0493040c76288f1102606fa11bc82d07cd03fe11b87ae810703fc041839684771ebc62182378ab601a20d9c0b71c920c12099c2e3010d03be4788d430dc9011e218850f003a016c02381a503e21ee4077811f9b7e0eaa077c50f003a016c02381a5023e10c40f8837905560c3c148828501de1f7c76d81c501a60fac8df86b90d7a166c2d290590c2903be287801d00b6011c0d280ef03e20de4155830f05220ef41d2833f0676090c3dc8285080a13fc099804083171134227823a826709a47a3404188620ef418c841906f20ee428484650c361ddc4428711184e17b4020411f886203bc287801d00b6011c0d281f106f20aac1878291077a0a141d2831908320cfc19d82430f72047c4298dbf075619341dc8509026613fc44285eb0bda1c44020c1e103ca09e48df81a700821134227852502d504ce1bc87df1db607141f5812e823f10c4287801d00b6011c0d281f1074a0c3c1428379023e1f7c76d81c5046e102c0bd83eb22c6109c8df86bf0d72168a08fc0ef0a1e007402d8047034a07c41bc82ab061e0cec202811f13c63f4c099806723b61d4c3bb8cda823f0aac20284310a1e007402d8047034a07c419d843323b20eac3268509237d03be1bc850f003a016c1558047050a0e94187829101de10c41de833b097606940f88419067e043423581b3023e092476d840504d220cc0c585151fc23b14375869908b109a63ab810a849301940e2822f87d623d208fc2ab06f2007402d80470a1e0c3c14884dd036609244298857108e10c425883bd06761ae435e889906da1d5c08f84e11472062c76d859b0b49047e32686331b720bcc69d8069023e37e20d9c50907720de4287801d00b60aac0238285074a0c64187829101de10c41de833b096612ec0d281f108320cfc12187b9045e06cc0e286e10dd63b6c28f840509fe20cc442806b0bda09a4385422f8a1e016c023801d034a0de40f88509056646f411742b38a1e007402d82ab008e06940f8824306050926287801d00b60aac02381a503e2090c3dc8be106f2143c00e805b008e0c3c0d2833f092e08dc2198edb07ea10120d2c30f18fa240421540ef80b6011c25882ab06f20074287830f0522137423280ef03e20cfc31a82430f72069476d80d304910a46025878f23b60af413c41a5877a119429085170317101468f810b91320db2077c1a51fb9016e14282b30749011e15587b907f6011c1de82c100b6022467e843080b7042c02d82ab008e0b041de83fb06761ee4142801d047e143c21880ef07f60e9420c846b0b96190c42283ab00120cfc0f890790236155c1d7410b80b60aac0c58047077a0fec287801d050a0aac02d84310b960b0408687b9047e10bc0858cfd1d8a204c04481210012246c26e951283172264241416581260a4465d40ef82160cfc08140c581de03b4029405b8a1e11ac00e823f050a0aac121833b074a011c1dc805b085e0fec0858c4f1cd6) (ReplayFast.packedGroup 6 0x4bcc207843105870ee46f084268507104c86642718702103a066c3530012107406688e8845f374402c84d51cbe4e920f2c4051b2e0db20eac0691cbe183c0c288e881fb03f414240b5886202d435e81d4816b22fc3cf80b511e1075621883fb0ade0db47d88d3907721ae42d2858b08c6109c7ff81d6822b30d41fd86ab022a07542028d390a1208cc2c38fdc83ab019c0328dbd1762103405041158d5601940ea84051b7a1034213889b0229075661a83fb0d5607547ee8587046634e20eacc35065504f609e836c8387131478141bf8ad616920ddc407069e0d2c1d38c86833736fc218416784de09c43c7804882cb4a4c03d4145949218a41a8411d8ab61ed2066c37900fa433421a83850745016e1a18bae808f1324187877710d222642eb858f0921010620382371c1e05e4049815907b100f60a981b31ebe037200ec80707f6022440682ab06d90026287801d00b6011c004830f007a0ee4218804108ca020c3c7895502460db4111817701333ec42024041807a142400e850f00120c3c023805b0082020c3c78955024604cc1118901067e23c40bb8004808300f4284850f00120104403809900da13d204cc041100e00f42848d81080901061de8099007a14241dc8009008e0a1400e850f023a1014020836d000a13b40a28622808322fc0038431061e0e9418c865908da07c48cf83ab00820cec0dd81d480830ee418c88bf0862106444285ed0a120ef4613804102ca188c27485190e1607940cd8ec5019905961ab8c72823b0024023801d0a1e06fc2878009077a00f428483b9008e016c142801d09da059c3a98783067604743114099807a1424004804700b60074287816508ca02620b2c08305c625541b693091ac61ec42024099801200740e181650f0602620b2c879007a142461240998012143c023801d061e21a47c88165077a21fc01e850901320ee414287af080a1bfc37e861f0d9e03142d281a3058616bc2dd41c38012011c00e850f067613fc377843d037f0db40ccc1990f5d059634180470a1e21e401e850908620074004830f01dd05161ac873c813300742878009008e016c04c81f1120204cc287801d001202640f8806d061e0de40a28efd02c9051601e85090a1e00740238009013207c40368405118a0a1432c8145100e03f68ee8426813300f400e850f00120c3c142804700b6026407e80830f1e2554091836d04461bdc0bb840481fb0ee42328a6681330a141d28319007a222c45d8288807b143c00e805b008e002401e809911320db403681f1067e0e9420c8285086203f40b387830676307408d855703563b140b5907900ad06ce2af87ae8357113463840a9867e07c420c89730dde046c05487d503da1c2a054c3190dde221435f80a900d6376c4af82df103e0a0c32a4167861e059c43440fd80da10c44039019104a38340e180fd084e05e40d581b102b21af427a41ab8d7213d20b3c30f1f22059c03285d30356109c70688071eb906ae18781791eba40644288bf682cf3e445ed88510f5d026644c8285000a026412c4165884e10c4004850f03e22404202836d050a011c32e813d8d7a0b2a04cc0090a1e0074187837901323bf40f84099800a0db40048007080a00f41de83a5008e0a1400e809906761e0c21880990676222c10a8d630d723874341869303660eaa04cc8bf0eae392c1aa88f2807b00742878009061e011c02d828506f2020c3c782e312aa021c01e84310246385c43493090446472c48083970bae11b40f8801924be1ec40038005042a383421383db01ba25dc8c983aa80331e3c2a2852f00d2071400c403d8386119a00ac37b07f5002600481f1007a022400a848311320ee47108430802b00f4202800903e20fec00e801506720eac6d8843080ab0ba400c403d801207c400e8015008e015401e878919020eac3498430807b00f4004866b0905015600481f107f611b402a90fb0675015601e8009002a011c02d801d0a1e19ac3c48c810a8a07c41fd846d067e012c1d2837906da2034674842711e610cc21883f90a121af43288055038a059c0348099026f156ca9440558932102c0df403d80120fec19f803d113211da01ec00903e20fec236805b003a005402580470a1e0de4218803d0cae0c5c19d84830f921df48dc81371c3a1a0c34382370b4604f4049403d88620ee400481f108da0cfc1d283ab076e178434985fd06662352004c50f008e015461488e90356016c00e80150096143c1bc803d1cbe0c2400482af054e1df470b40098a1e007402d8015007a06040d5833b00aa0a141bc81650386002437784ff247e14a41b640098a1e016c218803d0aea1af446081ab04860a141d2831905120fec44c800920f5059621885750d7a230472f8309045d00f60d5850f00aa30a400e805b008e005402583fb050a0de40b2858500d20c2401e8899037e0db4153880d11ca121c88d82599c1a109a01ec50f003a01542c28069061206ac614805b008e005402583fb06f214241ce9523007a140c1538187a08e087201ec04b0efa46e411b85b1012600f46f641658862230435e85b3191207140c3836d1dda3aac44c863502c906ae28780551852007402d8047002a10c41bc854500d207144748585030e3bb475586350ca2059606f8dc3077101560338065002a00741bf877d04b2016c00a81ab003a)))) (q (q (q (ReplayFast.packedGroup 6 0x76e39d85850ade4a0480241d58fc61ec43d78a21288a41a20c7d1d100ca161439d416da2ba16142b790c52009058e0b18341080a022401bc89d006d058e21883fb08ea10120a6c41311c9049e93e81270b0a30da07fc01306d903c67fb836c80a30eac1dc85e12666014204dc5e3097e1a22032cbb101fd016614a815480a346dc1d1402b85024374857401b8056006c02887e3199e4c4420440518056006c01a840f000a0eb4015801b054a139c204401b8862103c02c8427028e006c2078059084e00ac0288ccf08121f8c2ba814d0792396c03284cd013603c444e82ad086903c63f1878305ae4f8c72481511492168c7c892ab0cc901660288431081e03c402c80ad913a09aa02cc43100a203c40158ccf081201640564051881e0144213863f1132103c02884270876101445f812e80a310141de843100560a9420487ed00b20db41b2802b06da01bc2028051086a1d7c0ed406f83fa101202cc02b0ed61fb405b8f6114f200d400d889b250223a472f816300b20ad415788990e8201bc7318739126d05363b587ed016e3d8453c80350aea23a470582bb049605ec0ea89c31046168c3138a3d0ea102b61dc816d077900ae0c7840f084e10c4461843b186200ac131840f031e109c21d88c318b615d450784c50c92183c0c6853f0b464ea40568831029a375c14583c284c7103c0c7809a8353157c0e1418f805610c40c7853f250206a43ff80f10812230435e87dd039b23d4219829c835300ac0c78431081e10140d486bd117e0e0a0d4c649003615d40d48262831f00ac28482b101e2169c3ff84090fba03c4460801b11ea493421984a3053a4a84940841711be099c0cf84cf0bae07340c7861284c7283c131860e8353195c305860f2502034c0d440f18aea1ffc20487dd11d20b2c940402b81e200ac20784270087051c218402b81e200ac00d82df0746103c1d28043084d0b7e2ba86df1fba09f682c862881e303c4218802b113a103c135cd89050903c6015801b0aea07042b6866501e21ae420288bf11e223d42e7800481e315d43ff8293081203c43ee855b2505070613e85a30b4a19344d79542805700ac192409b884e142480e402b805607042ba8e5f082a026c219826a838300ac2ba88c1081e0ee4218850903a2186a015c02b05621f7447483e12502105c16583bd07720cec21882df0166184c82c81c102d90b7e1dc843100360ef4312889b02d90b2e2ad81a3007b00f40ac90188563103c1dc84050862142430d88bf03a332c40bf4185844e1d420b0c153037a184c30680d3077500ae20482cb005615d472f86ad02c21e5c15888c107860742015c2cb08120cdc3cb88e3176206140bd861320b200ac19142cb88121ffc19b42c382a630da141c61320b2068a0c7c8e9082e4a044d78609211633c40c785610126117c0d8427da0ba169213dcdbd14e2018c0cf4263935e06f2125c18502f606f4309422d9e4a0ee20c6c18d0c1d082e40381d19dd623c435e8b44837b068c80185a28353239c19088e8831b18a4303860c82c3058458a8b0b1be22c5a0b0c16116962d348d68af482c31b244e0901d291237c4580409ba88227045a2401b8136103c00d822d02c20f8420988df084e10ec46184310c5610c497a903f074505860b0827b0746103c21881bd003608b420487dd11d21a0c2ba86bd113a06a200dc01b0862103c0b08e5f084609ec1d181bd0aea1a0c35e818d035310fc373418d803615d4218889902eb10141b2836c80cb05d4309401b880a058400d80d50b9a09ec13186df218a0ee42848101084e103c3f98ca70ba1006e04d840f08620e8c0c68345074610c4207809b031a0194207816111d21fd463e80d7069e0d2c1ca82072a9a006c1b483b90a12407421383dd22fa26440a9418d87c2104c81f842682c305840a18409045905b66d2836c82c3050c142840f0fba10c40b6816101aa10c464886df058505b60a184310fba0a14207809b0746058464888e9251a109a0b0cd890ae9050e2188405117e0a14207827d081e0a1422083ed080901963f687952ac2050c474806500ce0d1c7b340f1a032499a04dc283081e07441bc820b01be092c0b680d50b9a09ec15d84271cbe1b7c1dc809b12720ddc2198b8b0861026e12580d5050609ec0b682bb1cbe1b7c1dc8425218a1734086840f03a2082c06f8353065a08fc68281f3071e184c4b484c9125e026c05880f1031a05840d4424b881e0a0c1bc83a3071a10d416f824b218a01a406b834a84970a0c20783a3071a10d416f8e5f049623a40328c7d0689092e2098427081e092c461843b0a7e04ba125c40f0876092c17483b884970a0c20781d1138206a20e8c26307460e3421a81d1040245cc06b8f652189082e20782830596092c21a838d074605b406a827b0cae0aec8628e5f0415092e165828306f20b7c72f8d051136227419c83b901ae01a421f89d506a210243f9824b13f6156c320435191ce2fbc209862886730d2c30984cf21890b2e14182cb036d0cce2b1807a864331f420442e9913a0a0a16fc4232ab50b2e20782830c2e06a436489d509e2173419041a98c2e103c1bc81a901aa0e8c1c6843501aa15d41dd849120b218a40d19565131a32420d4c5750c2e0de41a586130826431482c85950346169447181a908120e643d785d085070de41af828304e2) (ReplayFast.packedGroup 6 0x2274099402580aa2264092813f010e1fd4000830f0f1e240463f8c29004a11ec473408780020c3c3c7890118fe30a4043883911d61d1c1728fa0827f0004187878f120231fc58e41259132038408bc24306760ef426e8007080a0db43ab8f4681c301540368000804b0e941d586630861008605e890f0d221a542ff89cb03da009401080e1022d03de00089010cba1fd463e847b198101e60bc849a80ab00041fd805500f214ec0928e7f016901e602a8271000e022407b8079048e0754093c43107f633f41de407981ee09c42028055020210c400086bd0aea01e207bc271000201540448007067610c41d383fb1b8a0ef407a837d1132227405ac2f3084d015644e80f704e20224202800708620e941fd8001027e22641b686b3034e0ef43c48127076602d42a28069038a0152093c28507f60c0c21883ab074627641fd918d024d069e20282f507f504fe07b843107f60a141388089080a04fc2ba80da827f0fec758840481ef22741fd833b04e20224202843101ee0eac8ef824309fe22fc0038617074a1064142889906da35b42f385e5037103de44e824304e213fc20288bf0c2e0e941fd828511320db41238d6d0382144c07b8575027d03de003840506da03dc20c81e50be217bc2798d0b12fe086c0d341c188620d942ba83fb231a0702144c00b08d1073620681cc85034d3c1b64271913a0a1444c83fb06da10c46ef818704df3fdc213413f800214fc614833b04860fec50788e9096214ca068c3a9038a034409f425f84e200020d8c575030e000403881b103bf22641dd41bf80020ea439687f70ade118a032c1df0fc6087444d825f00021f8c44d83c9113a30a420f84210ab60194a94850b073206fa10ec7e30002076c23d856f043900e62ba8001040e0f2461484d50ab600e2109c7e30ede3f7c8a293e3105a13442638a210ae21ed20efc0010a8a1e240258e490e3a077c26394ac823b022c000839b113604743c493e303fe11ec109411d8fc6000432e8049023a0f2412fc47b0b0a15bc712944509ae1ebca94850b0b7a38cc29a411d800230a420f848f023a156c51e8a4904dd08be000841d0afe0df424083d921ba054c1308c3708f6118a10ec21d0ad616d2109c3bf0791081e3f18001133208bc03841278426049c0ff847a824f000409382070f12084c46d847b0ade39241849275047a097c2408f1c8427000420685a3058623a2103c3b10426236c2b7872309ae511425481050a69031eaa680c7040e019c3da85b30abd09f6000841d01ae15d46de41fd8002114c88d408b8002114c50692a122360a4c045815902a6024c5d880690f5e16f40fe4271941a26bc0008a0d08a6103474892a11cbe226c6de861300e213140a742379762000423182370ade0874034426b800210341fb42678cca0912131c001081a05b40ed85850ade01a414692a107ba12047d5424d8aea076a122c1bf0b46056404940e781ce12ba109c5a50b4628e4082418783b600042c2856f176201a4146818683b7000420688e91b7a0d8c2b587ab02f2446a0eac0010a7e01fa0a3c4290d7a051a0d8c60d02c709f430741478f962be2092c1250001050e69c89a30d7210cc2d28bb51ca102ee30b8685192e0ee2055cd510779028e1b686f70511026e1ca89a480374a44209814d18fa508c0be84448003006c0b18143000202ac05d840f079e10c41d5800b01360cec46086bd028e109c3ee88f111ea201c21981b103a9026e218883b0c761a1446086bd01460b44372809b03c507561a18b9c836310e4771878303a902ee055801b079e0004218840f049a000400d83ab0bc610c434286bd0156002c20985fd054602cc84c83a28157000420780a784d610c2000c14302c6006c00580ab0002098c05d8469113a098c3ee87831c92029c9f1871d087229240ff84c705ae15ac2c2815111d2084c15c811180761b72000c1430156058c00d800b036202ec1d28009081e109c1f180010f064f8c0f08d0c802f2ca400b811081771f747fe8ab10f023cfc2ad94452ac23a9c0ed40ab82c6050c055840f04c6109c21d80bb189102ae25180ab0362312421341b182c6050c3ee82670286058c3ee803d036209149da8c56848b4a041ed828d03b623a2055c28501560e9418c80090676006c1d584310832050c0b1800b0d72142436286c7050e22641b686ef0362109c461824483631f7401e928105e2084a055c4a302c6050c0d88427118602ac1bc8271050223d4143c6b903f90a063ee90c52ac216143a640ab82c6050c0d884271186128c47a8163028606c421388c3067602ac1b686ef0a0e0a1400d83ab0862106400586c50d8e091644282ef0489098e3ee803d04c6099e2b782ca84c733c494083d907ba117c146809300d215ac2c28362842707f42d181db8b0a01a20d8c7dd007a104c64883dd0b0a15bcaa940ab82c6050c3ee8823046e43a40d987b10ab64314ab085850b4215ec032823b05160abc1438461069e024c06380ab042606c203ac69100e9050e2fa8142831f4a44651847a82c7063c1318ddd031e103c1d681630812076a131c18f0862103c0b186b90d7a375c21381fd04c6161417d4263a502058c204900483fb15bc1e641d1913600220c7c40902c6201c0c781fd03a1063e46088c3031e109a0e8c3fb101a0db40e8840e83fb0fec406866b06d9)) (q (ReplayFast.packedGroup 6 0x6c44480130036000420e8003004a00ac07b857507f614344748285000e101440588b3024e0e8c0a18025086a15d4213818d144e19241dc402b880a10c435e810101c2006e0008013083a006c01583c9006611ec10182ea8067002c1d58003050a10c4009801b000200ac03683fb01ca0ef435e85e3083a0f2434187e305d607840fd8203006613ac1db83a9258a15942c4859301cd00ce0128435000217e42fe86e7096202cc8a28091196a0db41bc83a904320e8c08982508057000c14284050056109c01980f71ffe0fea019c02b0006051c00d80012112004a015c40500360eac21880130afe01940158141006606fc1174033917e1a141b8402b8002107462584450902327200dc3ab0006002c19d801b0056141c21388c3006635841b688990a12000c01585028067000403683fb050a17841dc889901e100ae00d8013004a0004015816d03b6098c46d847b0b0a0ea485081f7018e32d2015c0130002006c1d584310016009434285e3005602cc2fe84eb0912490c8508bb10b664be4063402b80021af446083ab0d0a02340dd401b89fe1014003833b00060a14009801b07f60c0c012850d0016000420e870b03c242841a4834f21ba312c2408cfb0056053200dc8bf0756000c005801301ee006c2f185c68037000412b89010035004e009843100060a1402a80330fc600e435e8087067900ce02a80130862000c142840500660fec0448d3901b61af42ba40338002019407b8033027a109a02ac013074a000c14280250002090c19d805500da3e341fd827108d20ee4284840d049a23042f4810300ba021c5d887eb11b601c431a843f08ca067c13d80d3038a3a4498c813880e31bcc37a8070810f093446081cd000101c61dc88c1189e031202ec24d118235b202ac3a5004a10d419d8013080a038402a401380260edc000805d00e2004c1db800b004a022c234407180260edc000807100bb01b41384013810e0eac21880250002028c036827107f60ee402e80e5077a004c109836c8147002c0128469080a021c032832b010e022e44c8025019e019600089010fda0192043c33b0756002c1d28431004a10d40018285000201c4036827107f60ee42848469224e0e8c043826b046e0a02043c5e106321a140728a55024a3ae2038c3ab00160e940018285004a101427f807105ba03da038c405086a0cec02acd3507f5000e000800300aa0e4c03880011202063c8d291eb01c6165c2d940718002107448088b31ede08e202ac003000230d4001805501ee22743f680711b9612c42dc40718006015407b800b113a0e9400089010fda0194213831b00e210149f680a280e3000448080251836475c8768c2880cb3adc0004055874a0cec001800100da001c0128435113636341b64003800610141fd889d001d000e001805500020f2c10193ff016610741e488890d0611ec00583ab0bc622741db85fc800706dc00180cd0809000e02a802507f609c41dc805d00ca11a400180fe80cb230402a87e300022834105834280bb009410e80390511015602a802500020f2caa681fd084e230c1fd889b06da20340db8d1b0861015619d8025086a0fec1d28055077209c402e4055874a0cec012843507f6015402ecd350809015630b824300aa226c0384055804a11a404588c1000228340a0843100aa02ec1d54055800210342298e912542097c32b819e804b000402e80250fda1e0c8a98901061e04cc63f8b78804b000402e806d09fe019404380ed06da0a1401283b90756017400089010a1201544038aef034a43bc1d14055804a142402e800100da101445f890100a903b6012805d000201b420288bf1202205c284805581fa006c02a408786761764000839b004a0ee402e806d080a22fc1878901102e43941de85090f1e31fc6148dcd19650196070805d81da045c1d580870e0200941dc83fb0002232c3f184310a1201941b6877111363744724828513ca43bc06f83a300ba0ef425c80e5030d01960438001004a142421887e3022e0eac1dc8065050a27948778a0501be0e8c1de87891c92017438e4065810e009408b83b907f6004c3f180650239045e0438025040e0cda043c08706da0094037802507720fec043836d101a142400981871bf6109a02ac00b050a01541d2407186da0ee400083bd00e20eac08ac4310a123d6a043c89b010e03b62028025065503362188e1307f5021e043877d050a10c400080ed019a0ecc02581150cae06045d880690b62052c3a7854e819b00941dc8001087e0e8c07481170aea09340668fbb084d045e01289d5077103b60438513050a0094284843106760ee4000800b07560edc2f089e521de187407683a301ea0e9418c8117024b10644608685110a23042538668810f009428483fb073a0a1421880250772021c092813f049a0cc209fc10d08620fec1de85cb004a14241dc800108d617a44608c4f027e05c40ee40c5818a275209fc8c10205049621883fb077a00941dc83ab01ca045e0c38330810f0a1401283b9074603a404384650862370c0d84087886200941dc89e50755015645f83b9063234a41d5402580020154480830f022e00943f687831162454c09981251132021a099c00112021fb414c41178002240420e8c69185d038661a8000804b000402a8c3511320384012800100aa24040d28117024b) (ReplayFast.packedGroup 6 0xe1d2833b018a000c207801f0ab20fea00fc0210676000c00f809d081e226428480e302fd02761b680c5081e10c41d28419013a142400a40cf8106009409c90b107b201a40c482450346157c2b58110813b103c218836d018a124c1d28ba90c2e00ac21380c50832001c38280150d721af404180250b4614d42cd856b0b7e01a418c90b114a20a1200fc003018a103c21883a50676106400f8509002a0db41dc84310b9e039200fc4310006226400f402b8286031418d8dd7087640742d489b10f52410404e81ce803f031420783a5067604741b6802b003e02460038ba8803f0e9420780c50832005435c86bd004a24f42d14015828605249e6808b02d5000e01080910a12000c00f81170582199c2138337022e14242188015019a036c0918433019d005600a80c4819f201c647801d03521eac1b983c6811703f408d82b2803f008404883a50116142406d811d0042031421883b90cce109c1d280cf011a101420c801f01d6177c142408b877210c419d811d06da02640c384270772142421880c50832023406684330aae022a0c3c5090862031420c81198292042e1c380cc800702441d2833b0006045c2848431018a0fec07e84190236155c02b811902fd000e04883b90a1210c419d8021023a000c3338427018a0cec08d83a5023a00841dc80cf011a101441984190aae00fc0c3817e819f03143dc8007005a208c34385e901531ebc2a980ce80070e94062836d0056000c04c808d9c3a3a74341808c800703143e987d5000e10642ab803f01520a14001814901d60482054c55708a6022e41d808b1b4a062a048c0911132045a048c021067602a408e80910215063617f8121089a034a0c3c0ed003e036c06986c5058d024621883a501221014062841901fa046c2ab80570292358c53286c7113a05ac226828481230e940628091030e3a7405d40918eae031420c8091084e02ec06284191076155c0c5c0a30d7a1a1c3e987d5029204f416a816b02021ba2048c7d30faa02440518149089609940b5881f01a5061e26f80c481530474010833b0152042a001c0030355060600182488233000c08c40ef800603ba097c003025d000600081ae82e3000c0f1416d8006094a081c00302050556000899e829b0004180414b80062cc20a4c0031839051e001845a8287000c1f241418006223a07cc00101f104fe00084f8827b000c168413980023c12099c0030419049e0018d9e824b000423c41238006493208ec0010359045e00084828227000423641018006064207fc00318dd03f6001907881ef000c84640f18006410a076c0031d8903ae0018e6a81cf000c44240e5800631ca071c003196103860018cb881b7000c47840d3800623ca067c0030cd1033600188f4819700041fc40c780020f42062c00103e102fe00086b68153000421883a503e2106439380a9080a0014419811b0aae015c6b186c50d8e05ac70182cd1a1502a621883a5005602ec00084310f3e02a40eb40bb811600940bc856700d900ae00080030dde0e940f88419084e0fbc2a6802b089605ac469855701471f540a4409180060fbc34c8d9e811b009404580450345022e041802506b9021e041802528d9020e2cf87df059501e635c853480e300941ec884d02f21994036c56b0a6901ae332853480cb0aa4385405d90ca01567c887ae80671ec4796886705a60c42016c7b900aa09b2013c155012500860008003067607c401083fb0f920eac0d68d2f08610086013802d06da11ac010800906a60eac1d283cf006600f644e80088067000400181f1086214241dc85e120863ed447a82d108b610b2016c1d1004300040f883ab08621a4c1d2802102bd009e000840f086207c41d289b50755008e0008003086249040f84021800210c41d58021077a190c0f88693074a0cec20c81ad005a0db43ab899b0066185c44e8285063237542f385e50046009a016c3ab0042137444c800103e210c48dd83b88043000400183a50756008427583b700a611ac0f884310d260cec41d81ad11320db41e78285005a10d418782e3007a012c1d982a70f622cc2016c00301950086000805d06da144c23581f108621a4c1d2833b083220ec01684350f1e0c3c032828500420e8c171803d009625541d981231c2e21a48ed82232396497c2e08ecf29950086000833b086206b405e8021004f000400181f108621a4c6cf83ff0072009c19d40658002000c0d681f106760e94218805d0d26019444e83b90bc2467c38185f880cb00040d6833b113a00ca016c0030dde1a4c0f481eb0eb2524401c806b00ae247c4b1898905922774835802d02d606d4018405d874a017421a889b050a01941d188990589019644d803d01050176000846b03e20cec0f5889b050a0c6401c85bf07fe2264000800303e210c420c8509077217848938f8f031623d202ac8230555014e18c81d6804702f405f87d50fa6015c01189450436256c1ad819701e500f618783b30521009e53085e7004e17ea01cc003238100ce00183b90bc20db4377904308b600ac25585e108320c6418e831f05b6014c31084b708920ed2015c003233900960a98edb0079006e2d2855f0609004e205807880070cfc000c0130036009444484310002142435e8287046609f42ba95610abe0da2000c0130036000401280eb084e000c28840258026))) (q (q (ReplayFast.packedGroup 6 0x34c2198015002e0eaa00ac01107f60db40628031077a0dd472c8405002a0dcc38f871d144213546ce40158c9a3f74139801480630e9400880c502260a7c26990570d06049c1f0812b097a38741ed87b90b860d0c39182b52225008600883fb06da203421880c5004200ae71083b88043031420c83a500220fec218836d00420eac44e8285002f005c0768103029205aa010c01107f610c41b68003062a0ef43ad85cb047e203423580db00e6034a00cc4330199005e07f81330072015a00ac8550dbd004600881d1002e004408980c5074a10c41dc8509002a0e8c21f838b071210d4207801900420eac05e8d1880431e0c187836d077210c40628fb11c42101440387db262202e200cc3a500220db4004811300320082013c4ed0c4631d406680df041e10cc810401986760e242078419018a04640154015802e0ee4218836d074a03140088113002a006422e8493018e10d402e80228033005400b850907720db400880090226009c1de8465003210d4052875f006210140028d948063109c02a82f8803310c430d8019010a0eaa013c015002e10c41b680c5002200241bc8113004e02942138453057e4c441d583b700de1a4c02940278a2611ac380810d06a620ec11f831712aa0e441d583b7041e25b44ab87691a1602142024015821a005c28483b908620db41d28419018a0044004802106761bbc00a83bd0eae13b430d8ca1100e009c018845d081e10d42db901d084e0cd40088009019a048c21980ce806310c4008800906a6044c2358391047e02942138da5010d009e045896a802b0cec28483b908620e9420c80c5004e005420740278676008421883a5018a00440048113004e0294015c42701321bbc04386870bd2335419780e6803314bc0588783061e1f6c27180b70e3e04ec26a94ad019207fc16b8a45052e00ec80c81290031009e3c780fa80331f6c80c8868802f00f4008c0c5074a10c400b868702be005c01383ab0032000c0898011006200aa008c0270756005c21880c5000600643b58113061e00ac3ed8011017500ae06280072331009e2188017018a1a1c1d280030032057c21880c50226009c018802a804f00d421880c502260c3c013802b800e3a7200bc431074a031401583ab0d26005c0af402380460eaa00bc0c5086200ac1d580030032005c01880ee802f031421883ab0006005c077402b88620e94062800300321dac024840f0056109c44d82850632203c0f0900d0e4203f46004049800600640898061014a00c4024842680c3000c01a8a79061e0b5c44d80270b360a1444c8509149a0584213404b904600ca024c0351132030c3fe859b02c100c65948a212019005e41187db0556005c80640278ed6208c08840198006044c0248019014a03141d2843107561a4c0af83ab08620314213803101de109c3ed8431018a1a4c1b6805300c2012c1dc812f004e3882030c5e30d7a036c40380a880970094025840b250a08ec2ad882700d5012e025809080a70524235835300f21af4066813d085a04043734031875610c41db86450c8618dc029889d050a0ef43c080c5086a0db407780ed02920864235869310762f644ad844d0242036448d8961129200c4079906f0bce049c1f080610d7a036c39480e680c3025c025c061060e199200cc049018a0e9421883ab003226d42074019875610c406283a50006006402580eb01df001c6df40eb861e10c406287830fb6021414283190176025c284812f01b6009e2198807004d02ee35e869301dd025e3ed809107c24a142df82cb03c2164c3924091804a018453885670cca05dc0bc882705cd02163ed830f086203143498783113a1424077404b88620314349847280330c3c1d584310f0618d41db864309d60ef41d989551c2e012c1e781d9047a021400c84d1033901e63ed8453004a009c1ef88070f5a01e406d4027804a0a6c3d887af047606cc149856b0816009a030c0250a6a15ac18540498006044c1d2843106da012421a80a5084e018420780c70a460a1444e83b901320ee421887db26220adc1de8465104a209c2768a51137a009414d80ce80c3044c00183a500920294213836d086201841dc850900aa0262030c42706da10c40308405086203141d284190226025c0eb4061800602ec35e80558fb6036c09c80cc80930db42188049081e031c015842700aa0ee402ec0990fb6266402e83a080ab031c20780c5062a02443c187db09c602dc26a8060805710ec072802a80930db4218805500920ee404c80eb0741012602a836d086210640628315113a0a140248405012f0524076818d0aae08a404b4055861e1e0c1b68431018a053c1dc8fb11c42101440387db10d2266402a414f884e03140a780070db1053e3c187db09c6392405b84d51fea0b5c35c86bd0b3605442d141438b3601a209cc1230866201c6218343040a3d9c20583d880bb1e0c3ed84e30e3e017472480b709aa07fc80c80691eea00ea030c7830fb6017416b8e492032053c7ba806082231f6c05c40fd82a6166c0de40e38b36167c0344049861e1e0c3ed84e301c6392405b84d502ee4a1416b814f04ba0f64024848104ed025e04b803e8163114c1cd8783057e392405b94ad019202c438e814f09aa0b5a075c7830fb6138c72480b709aa0b5c0a7946c81c71f6c13f409d98860bb200fc45307ad) (ReplayFast.packedGroup 6 0xee42328026814b03fc07a80a4832321341ec8c570b45058e06b87fd02c504d644d80eb02c21f94868811102a604d4426819080971dac0d287db018e012a09bc55b0fca04dc8bc85350aba03720d6c111035906ce2cf85630b4906b61ec83d702a6554a019c7db22160694012803304ce199429a8589022101de0758783035a01dc3fe80d70261057e0128083018e0adc0af845f203106c6012807125a20e820cec03d074103b6076861281bf10cc07240bb81be09a204fc0ef01b2055c05e809f0b3e041c0b286090ac616640e180ba832b01f40204191848a068c62b855b02bd05660ac877524d615dc11884fb01b90606621805b1a9e05e40cc80d7013901e60ce8078825f007c1d040498106009408883dd07b255340978367009105fe0418025022221341ee8267051a050a02cc0ef02fe115c02c401f81de007caa6818081931154149819480370344064819101f6006c06b81651dba01a42648a74813f027c0cc41af9d0a0402076c59f0b3604c407680688137054407182828007026c00141ad9956000a020c0410005064e0c9800280b7016c001416582ca000a0d5c22b0005069e97a8002825b04b400141a5993e000a0cfc2350005041e0838002833b0a3c001419984b6000a0abc1570005065e1088002832b44540014191aab6000a0c7d183000506368da800283171cb4001418996e2000a0c3cafb000506069d0800282ff282c0014177975e000a0b9c53d0005059e446800280f701ec00141639a12000a03ec07d000505868228002813f027c00140f581ea000a0afd409000505462aa8002829f3c1c001400980120daa0a2d565000504ee2488002827309840014135a846000a099d42b000504c67848002825f11bc001412b8482000a094c8b30005049e96280028233149c001411380120bf2088d175000504367b78002820b39fc00141039bb2000a080c93b000503fe1c9800281af035c00140d581aa000a07dc34b000503ce208800281df101c00140ed8406000a075c2010005037e0f9800281b30e9c00140d1872a000a067c3a9000500ce0638025221600cc17086650f5a14d2066c00301aa195c68286110b36167c26280691e1207dc06e85548193000c0f981e681870e84038c003080e01c2031c0030396018c962407f905a15ac5124067800601f4033807e808f000c04481c9008e201c10a80bd0b3e041a05ec07f0005011e001807d008e01fa05dc0030b1e163424840b99376000a035c00300de0c3c3bb807d00fe000c2eb84cf10d2201c10a859f00d502de08e814a80df000c11388d880671ebc3d880330ab615ac809930080ab000c3ed805508363ebc1a5806f1f8d00be0018edb005d02c60018f6f04824e8c034834b2a9a0c3415e81f7026a01ec823856902961a0c31440a9800601fc2cf80a50776058c24840a5800601fc2cf830f0f1e133c309860d014a0d1c27b81670a72089403d8563095d0296001807f0b3e133c30981650ac618a2029c003258a018c02940a18006013c01d864d23124bb4921839f0d06167c82c80690296406451240978006193403f91890b264bb2048c1510379022e001877117890226001876b1789021e001863501a213ba042c00314f209043b5806100d2035c2cd834b0c1e0ea40ef40798006208c03e819880cf019c2cf80a080e7000c3b7914510c21c7a030c9b9000500f601e806080df000c2af814480d71664199861280ab000c02a81ca80c3000c1c98f6f0ffa072c26a859f2622124202ec00300d202fc29e8ea70b4614c42a0810480ab019c868855b244d014e0018241190501261a48002807b000c01d83931ede1ff40e5859f032900ee00183a90c9a2a9201cc0030b3e00be2ad862914920d32010c69d07e6335200ec59f2129004600180d525ea166c2cf843680130cb4001c00300720022001c03900221c04001840f074a031400e872702260a14251802e802300441fd80c50006103c01083a48073226c00e4031877a369421840218ab20cea00ec01100060fec1b6880d003a128c069401d86da227400883fb101a005e218802b0189000e001800911360db4218801107f60314406802b007a000a00ad4370755000e21880c500060eac349801500220fec1d2846b007614241db889b050a0b1401c81810dcd000e21880c500760ee47108431006200441fd8003002a00d41de803b0772384c2028509022611a4403889b050a012400b83bb1ade03143418687003a00843f3898d14e101262059285179a434426a8f148077226400a4031886200540628899077238840088003002a226428484310772226c1428a4d084e00d43b883bd07f6201c04481f51dc64a1400b83bb1ade008604480c50d061a1c3079051003a3dd486840178022293421383fb1ade022406286830d0e007486881c502610056218801107f603141b6880d0056044c008802108d20fec1b6880d019610c41d280c5002a005c1d5869303ae0d4c1e0812701a60f842198499092e3a1413a4017802a044c008802108d20fec1b6880d0196000c21880c5113a0f040698433002e0ef41ba8e59080a00c40b98e8505360f6423e8fda80632efc14982d907be3a1424e4017874a0314008829f09a626bc5078683024e0f841ed84bd092d00560898011004211a41fd836d101a000c0658431074a1064062889d050a)) (q (ReplayFast.packedGroup 6 0x31400083ab08621a4c005883b00220ee428483b70bc204f40a38fc921fa01d428d817080030034218840f000a0a146c48001000e29e43b5806100d2058c2cd8613099a006c048824b0319006e00680010096001a006c001000e00d43b5816314f204ac0c7828500c201a4044804f010e021400683a3002208b2006c285026600ec2138e7507710026251800901ba0642004c0c5022246fc35c81b30609001e00383a3000210c400282850012103c36581f8801300141428431000e0e8c00883b90e960314008846b086200341e2833b023a0004016808d080a13fc00c843500360ef43b2811b018a106419d811d1c3a053434c80650011006e0628419000200340088019023a10c4016808d080a11ac1e2833b023638740a686830d320024150801b00d2035c07e8612803700043ba8007009a03bc26785d7235e152c0bc874f07b20f5caa68158803301f404f400d801a10d42138007074600141428385002244741dc401191320002006c0c50862109c00383a3001a103c002835f20c90036062800108620364037806b11320eec0234007800e10c4207800111320ee444d8020800f00141428133084e10c44258007000a0a1409984270862047401c4007818a00040028431023a01e40038e9d086204cc142842700221142002c89b000300142078023003e10c40008174800b031400f80050036008c00f8019018a106423583ab0d16178c00583c50862009c35e83bd0c8601d46df800d0dce05bc0894023818a007c0028019003e0db401183b90fb64c4401840238046103c00f889d014d00ce6c484308047031400f8005003600643ed9311003e10c435e8023100e036a011c7af00b63e440bc9387021a027200dc0c5003e006c00583ab0d1604fc062801f000a0db400c801f003600cc0138022800b00141b04033803e109c21886bd1fe9009e06283ab0d16002c3c0843902e6138c09384b109d6316200dc0c500360d8400f401b800a006c20784270086007a00dc0190fb64c4400f836d0036008e01883b88037109c00c889d00760a1400d83a2803f007c011840f000200fa012c11107b2054c86e813900d1008e00f803f004603bc0d8401f8046007c1dc801906da01dc21a8025004e101437b82f70f02134c0b180ec804f0064011801f033a057c1d040258032007c0ce8026804703142138025081e00cc00583e9004500ce2138025081e375c0128019004f201c00280c7056d00960138025007d009e01280050032109c01e81d2804b0094403801f002d009601280190fb6007c3d783a10ab603fc02a80630231009600c819d003f006400f80250066001401b8404804b007c20784270c7e007c207842700320694013401f803e0094038803e804b007c012803f800e10c4017c11f01890096213889d050a383400c87db031210d440387af0ab6109c44e8285088e141c1b6808f019e014a00fc019031210d41b6803d00760a141d182190036109c0618405000a392c167875f25c20ef200dc019031210d41c2836d0432360a00cc02f003600641b683b91dd6047419d801f081d00860708284803f0314a4a881d103e008470e8cd507fa007a010c0c508321a3c346805707721b24104401f818a10641dc80a3028205aa00dc36d003200bc00d840f000210141dc814101e2007c02f816a803f03141d5811d003e052c06284190d361a7402b401f818a103ca4a833a803703140108019081e0db419d801b086a01240f48217007e10c200dc019004200bc1dc80250746103c19d84310d960a1406881450102007c0418143003502061dc836d0d06026400dc0830222006a012c0d5019a10c404d80250c3500fe1b68405043e0314202836d023a052c06284190d321a5c02b816b0d8a358a017c019081e10c40568019081e008444e84a30c7a05fc00040218032103c213863f00420002013c435113a12b2010c427081e10c421d8021005e2274013402f818a0e8c207824f084d0086213840f086210ec010802781ca0ee2010c11d034e1a0c09f4019818a106400c846b067610c434386bd003e00841e28027075636fc08d800d0faa00240b480f6804f10c435e80db100e060435e8edb0fc2035c091819880430064218836d018a085421386bd103a0cec06284190215007e0628a69080900660628431004200641d58693003e0094038817701be0ee200fc0b701890066010833b06da007c1428019086a1d640138f9b0809009e0bf812e8033008407780d902ae061c05e80fb0b3e020c0838165010204b40d981010d72006200fc13301de114c96881af003d00861b68427004e0a1401784310756111c225814901a6207c09080c50676046c06284190676047401083f1007d00be0138507050a109c218811d06da00bc21a80af074600e622880c5019e053c050402f804e109c142844706da030406c80bd0fbe00e2013c0c50832109c218836d06761bbc08e8353004e0eac349802f086a07a444e83b9076e14242f080e701e2112c09e8329064e07bc32781a0805f009c1d5836d005e0ef444e8115077100be062843107561a4c08e80f5079e0e8c44e83b90a12043a013c0c501fe10c408e836d021a009c04b889d0772186c01780b0812f03fc0868129113a04ac1dc861b005f167c017402781fe0294013889d0151009e19d83bd0eae0d4c21880972082) (ReplayFast.packedGroup 5 0x7113200140078405000e226c14280090002103c1dc80e1086100060628007001a000407780090772005c14280030d92004400583ab0d1643bc1d180cf031603ec3f280b300e602aa008c0070006005c1428009077200340008133074613bc7924003800e031400b8009001a03bc00080410f721f9486887e7086206b40a9812708ae05e453881090ad602e42828fb9023d000600380050002031400183bd067610c412a85cb075622641dc84651c42201c07c836f0275000e00880c5000a0064003800d1132226c0d480cd07720a141d18003003a103a001c0070002003400180ef0192010402c80cb02aa14a404981c71e5e01fc2b5849b024a1edc1ea81a2801b002400383b9084e226c1428f1f0861002644c80068007001c062800d00121dc40b080eb1e26022c8688003026a04c406b80148007001c00480030116103c1428033000e0314004808b081e109c1f4800d02da001c0b090d10116040c0018771006a065c26680d70b3606ac307889902f6168c0d18f550c4e1e9c0c280b880130024008c0110675002600280c50676002400940179136001a004c007018a005c44d81950946501c0038009002e22641dc8195081e226c142801b074600763658430803703540cf809b01e60f4c5e64017802e0014062801980260cea00bc0c5000a109c19d801700ce001a009c3ab04aa10c2004c0190026001c44d80bb00120eac062800d0335002600381a900f60374004815101c5004e00280c50032103c009833a8033001c0628899001a006c00c811f0861006e003889b050a226407a823f084e019c2838e0d000a0ee41d585e1074603a419d811d102a204c07391f900a200a4110400d800a031400387b90f92058419d4007800a0034003836d094620340694017812a103a009c095084d0046218800502ba0312006c0c5000a0db4006880d06c1003600280c506da00341de801104f21012008c0c5000a0db4008800500020db400d8007022e00341ba8173101a005c00e80c9019619941338313026e02fc0c1817d00da004a00ec0b50009005e0b3859b002e0324133401b800200141b68117020a109c003815a80230ee47518430801b0014062836d101a10c410a80c5000a10c41b6880d001a006c008802a8037000406285c3005d00460028001022e0034003836d101a004400b80c90cca099c09b805d02fa00940228534802f096414240118002045c1b680cf002203240c58665026d0046002826f0509003600280c5000e0a14218836d101a00ac000811709a60db418a801d0c920a7c21a81931b72086486884e4800f00141b6880d113a005a002c3fb0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472616 : (runProg 6 (evenMask 217) (s2472616,get4 s2472616 0) p2472616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  intro h60 h63 h64 h112 h122 h123 h181
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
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
  have u127 := (R u63 Z3211 63)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2472616 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2803,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z886,Z3950,Z886,Z886⟩,Z1500,(R Z2142 u170 170)⟩,⟨⟨(R u71 Z311 71),(R u57 Z2927 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z4018,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1620,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z512,Z3305,Z512,Z512⟩,⟨Z1193,Z4086,Z1193,Z1193⟩,Z1780,Z2541⟩,⟨⟨(R u70 Z673 70),Z3651,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1380,(R Z4159 u60 60),Z1380,Z1380⟩,(R u6 Z1924 6),Z2685⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2829,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z921,Z3966,Z921,Z921⟩,Z1523,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R u1 Z376 1),(R u123 Z3083 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z4035,Z1057,Z1057⟩,Z1640,Z2360⟩,⟨⟨Z556,Z3357,Z556,Z556⟩,⟨(R u57 Z1229 57),Z4104,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1813,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z720 71),Z3868,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1409,(R u7 Z1968 7),Z2701⟩⟩,⟨⟨⟨Z141,(R (R Z2883 u64 64) u184 184),Z141,Z141⟩,⟨Z952,Z3984,Z952,Z952⟩,(R u63 Z1541 63),Z2232⟩,⟨⟨Z443,(R u63 (R u57 Z3117 57) 63),Z443,Z443⟩,⟨Z1105,Z4052,Z1105,Z1105⟩,Z1716,(R u63 Z2388 63)⟩,⟨⟨Z580,Z3417,Z580,Z580⟩,⟨Z1306,Z4121,Z1306,Z1306⟩,Z1839,Z2627⟩,⟨⟨Z768,Z3914,Z768,Z768⟩,Z1425,Z2011,Z2759⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2904,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z984,(R Z4000 u112 112),Z984,Z984⟩,(R Z1582 u127 127),(R Z2272 u112 112)⟩,⟨⟨Z477,Z3204,Z477,Z477⟩,⟨(R u71 Z1153 71),(R Z4069 u112 112),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,Z2437⟩,⟨⟨(R Z630 u69 69),Z3545,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1347 u59 59) u155 155),(R Z4140 u112 112),(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1881,Z2659⟩,⟨⟨Z845,Z3930,Z845,Z845⟩,Z1481,(R u57 Z2067 57),Z2783⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2807,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z895,Z3954,Z895,Z895⟩,Z1509,Z2158⟩,⟨⟨Z315,(R u57 Z2952 57),Z315,Z315⟩,⟨Z1035,Z4022,Z1035,Z1035⟩,Z1624,Z2334⟩,⟨⟨Z525,(R (R Z3314 u112 112) u127 127),Z525,Z525⟩,⟨Z1200,Z4091,Z1200,Z1200⟩,Z1794,(R Z2562 u178 178)⟩,⟨⟨(R u70 Z679 70),Z3690,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1387,(R Z4165 u60 60),Z1387,Z1387⟩,(R u70 Z1940 70),Z2689⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2838,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z929,Z3970,Z929,Z929⟩,Z1529,(R u123 Z2202 123)⟩,⟨⟨(R Z391 u137 137),(R u123 Z3087 123),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1074 6),Z4039,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1670 65),Z2365⟩,⟨⟨Z564,Z3375,Z564,Z564⟩,⟨(R u57 Z1235 57),Z4108,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1824 u164 164),Z2595⟩,⟨⟨(R u71 Z727 71),Z3902,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1413,(R u7 Z1978 7),Z2730⟩⟩,⟨⟨⟨Z164,Z2889,Z164,Z164⟩,⟨Z960,Z3988,Z960,Z960⟩,(R u63 Z1549 63),Z2251⟩,⟨⟨Z451,(R u57 Z3124 57),Z451,Z451⟩,⟨(R u7 Z1120 7),Z4056,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1724,(R u63 Z2394 63)⟩,⟨⟨Z607,Z3427,Z607,Z607⟩,⟨(R (R Z1317 u89 89) u122 122),Z4126,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1847,(R u123 Z2637 123)⟩,⟨⟨(R Z789 u112 112),Z3918,(R Z789 u112 112),(R Z789 u112 112)⟩,(R Z1451 u157 157),Z2025,Z2764⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2908,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z4004,Z990,Z990⟩,(R Z1586 u127 127),(R Z2297 u173 173)⟩,⟨⟨Z484,(R (R Z3209 u122 122) u125 125),Z484,Z484⟩,⟨Z1163,Z4073,Z1163,Z1163⟩,Z1751,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u6 Z641 6),Z3581,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1356,(R (R Z4144 u60 60) u112 112),Z1356,Z1356⟩,Z1889,(R Z2673 u60 60)⟩,⟨⟨Z858,(R Z3934 u60 60),Z858,Z858⟩,Z1485,(R u57 Z2076 57),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,Z3958,Z900,Z900⟩,Z1513,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2956 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z4026,Z1043,Z1043⟩,Z1629,Z2340⟩,⟨⟨Z532,Z3319,Z532,Z532⟩,⟨Z1210,Z4095,Z1210,Z1210⟩,Z1798,(R Z2566 u178 178)⟩,⟨⟨(R u7 Z694 7),Z3797,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1400 u60 60),(R u70 Z1947 70),Z2693⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2853 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,(R Z3974 u60 60),Z937,Z937⟩,Z1533,(R u123 Z2216 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3097,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1091 70),Z4043,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,(R Z2377 u112 112)⟩,⟨⟨Z569,Z3382,Z569,Z569⟩,⟨Z1280,Z4113,Z1280,Z1280⟩,Z1828,Z2607⟩,⟨⟨Z735,Z3906,Z735,Z735⟩,Z1417,(R u71 Z1994 71),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨Z190,Z2893,Z190,Z190⟩,⟨(R Z975 u148 148),Z3992,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1555,Z2258⟩,⟨⟨Z459,(R (R Z3179 u64 64) u190 190),Z459,Z459⟩,⟨(R u7 Z1130 7),(R Z4060 u60 60),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1731,(R u63 Z2401 63)⟩,⟨⟨Z613,Z3470,Z613,Z613⟩,⟨(R Z1321 u122 122),Z4130,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1851,(R Z2643 u113 113)⟩,⟨⟨(R u1 Z795 1),Z3922,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1457,Z2038,Z2768⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u57 Z2915 57),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z4008,Z999,Z999⟩,(R (R Z1610 u64 64) u160 160),Z2306⟩,⟨⟨Z495,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z495,Z495⟩,⟨Z1176,Z4078,Z1176,Z1176⟩,Z1763,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z648 6),Z3603,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u123 Z1366 123),Z4149,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R Z1900 u69 69),Z2677⟩,⟨⟨Z872,Z3942,Z872,Z872⟩,Z1490,(R u57 Z2083 57),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u63 Z2820 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z3962,Z907,Z907⟩,Z1518,Z2172⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u123 (R u121 Z3039 121) 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z4030,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1636,Z2345⟩,⟨⟨(R Z552 u140 140),Z3328,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u57 Z1220 57),(R Z4099 u60 60),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1802,Z2583⟩,⟨⟨(R u7 Z704 7),Z3823,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1405,Z1952,Z2697⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2858 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z948,Z3980,Z948,Z948⟩,Z1537,Z2225⟩,⟨⟨Z433,(R u57 Z3110 57),Z433,Z433⟩,⟨(R u70 Z1099 70),Z4048,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1704,Z2382⟩,⟨⟨Z576,Z3388,Z576,Z576⟩,⟨(R Z1292 u154 154),Z4117,(R Z1292 u154 154),(R Z1292 u154 154)⟩,Z1834,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z752,Z3910,Z752,Z752⟩,Z1421,(R u71 Z2002 71),Z2753⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2900,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z3996,Z979,Z979⟩,Z1565,Z2265⟩,⟨⟨Z468,(R (R Z3184 u64 64) u190 190),Z468,Z468⟩,⟨(R u71 Z1146 71),Z4065,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1742,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z622,Z3501,Z622,Z622⟩,⟨Z1330,Z4135,Z1330,Z1330⟩,Z1869,Z2651⟩,⟨⟨(R u65 Z821 65),Z3926,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1477 u89 89) u125 125),(R Z2059 u112 112),Z2779⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u57 Z2923 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z4012,Z1003,Z1003⟩,Z1614,(R Z2324 u105 105)⟩,⟨⟨Z504,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z504,Z504⟩,⟨Z1187,(R Z4082 u112 112),Z1187,Z1187⟩,Z1774,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z664 70),Z3633,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1375,Z4154,Z1375,Z1375⟩,Z1905,Z2681⟩,⟨⟨Z878,Z3946,Z878,Z878⟩,Z1494,(R Z2138 u170 170),Z2797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2804,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z889,Z3951,Z889,Z889⟩,Z1502,(R Z2143 u170 170)⟩,⟨⟨(R u71 Z312 71),(R u57 Z2928 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1028 u5 5),Z4019,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1621,Z2329⟩,⟨⟨Z513,Z3308,Z513,Z513⟩,⟨Z1194,(R Z4087 u60 60),Z1194,Z1194⟩,Z1783,Z2553⟩,⟨⟨(R u70 Z674 70),Z3661,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1381,Z4160,Z1381,Z1381⟩,(R u6 Z1925 6),Z2686⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2833,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z3967,Z925,Z925⟩,Z1525,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u1 Z377 1),(R u123 Z3084 123),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1065 6),Z4036,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1644 1),Z2361⟩,⟨⟨Z557,Z3359,Z557,Z557⟩,⟨(R u57 Z1231 57),(R Z4105 u112 112),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1820 u164 164),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z721 71),Z3897,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1410,(R u7 Z1971 7),Z2704⟩⟩,⟨⟨⟨Z161,(R (R Z2884 u64 64) u184 184),Z161,Z161⟩,⟨Z953,Z3985,Z953,Z953⟩,(R u63 Z1543 63),Z2234⟩,⟨⟨Z446,(R u63 (R u57 Z3118 57) 63),Z446,Z446⟩,⟨Z1110,Z4053,Z1110,Z1110⟩,Z1720,Z2389⟩,⟨⟨(R Z601 u5 5),Z3422,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1307,Z4123,Z1307,Z1307⟩,Z1841,(R u123 Z2628 123)⟩,⟨⟨Z771,Z3915,Z771,Z771⟩,Z1426,Z2016,Z2760⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2905,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z985,Z4001,Z985,Z985⟩,(R Z1583 u127 127),(R Z2274 u112 112)⟩,⟨⟨Z478,(R (R Z3205 u122 122) u125 125),Z478,Z478⟩,⟨(R u71 Z1155 71),Z4070,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1747,Z2439⟩,⟨⟨(R Z631 u69 69),Z3546,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1348 u59 59) u155 155),(R Z4141 u112 112),(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,Z1883,Z2660⟩,⟨⟨Z847,Z3931,Z847,Z847⟩,Z1482,(R u57 Z2070 57),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z2808 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,Z3955,Z896,Z896⟩,Z1510,Z2161⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z2953 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z4023,Z1037,Z1037⟩,Z1626,Z2335⟩,⟨⟨Z526,(R (R Z3315 u112 112) u127 127),Z526,Z526⟩,⟨Z1202,Z4092,Z1202,Z1202⟩,Z1795,(R Z2563 u178 178)⟩,⟨⟨Z682,Z3696,Z682,Z682⟩,Z1389,(R u70 Z1941 70),Z2690⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2839,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z3971,Z931,Z931⟩,Z1530,(R u123 Z2213 123)⟩,⟨⟨(R u65 Z396 65),(R u123 Z3088 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),(R Z4040 u112 112),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1673 65),Z2372⟩,⟨⟨Z565,Z3376,Z565,Z565⟩,⟨Z1237,Z4109,Z1237,Z1237⟩,(R Z1825 u164 164),Z2600⟩,⟨⟨(R u71 Z729 71),Z3903,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1414,(R u71 Z1988 71),Z2736⟩⟩,⟨⟨⟨Z187,Z2890,Z187,Z187⟩,⟨Z965,Z3989,Z965,Z965⟩,(R u63 Z1550 63),Z2252⟩,⟨⟨Z453,Z3158,Z453,Z453⟩,⟨(R u7 Z1126 7),Z4057,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1725,(R u63 Z2396 63)⟩,⟨⟨Z609,Z3441,Z609,Z609⟩,⟨(R (R Z1318 u89 89) u122 122),Z4127,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1848,(R u123 Z2638 123)⟩,⟨⟨(R Z790 u112 112),Z3919,(R Z790 u112 112),(R Z790 u112 112)⟩,(R Z1453 u157 157),Z2028,Z2765⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2909,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z991,Z4005,Z991,Z991⟩,Z1587,(R Z2299 u173 173)⟩,⟨⟨Z487,(R Z3210 u122 122),Z487,Z487⟩,⟨Z1168,(R Z4074 u60 60),Z1168,Z1168⟩,Z1752,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u6 Z642 6),Z3582,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u123 Z1357 123),(R Z4145 u112 112),(R u123 Z1357 123),(R u123 Z1357 123)⟩,Z1890,Z2674⟩,⟨⟨Z860,Z3935,Z860,Z860⟩,Z1486,(R u57 Z2078 57),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z2814 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z3959,Z902,Z902⟩,Z1514,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u123 (R u121 Z3027 121) 123),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z4027,Z1045,Z1045⟩,Z1633,Z2341⟩,⟨⟨Z538,Z3320,Z538,Z538⟩,⟨Z1212,Z4096,Z1212,Z1212⟩,Z1799,(R Z2567 u178 178)⟩,⟨⟨(R u7 Z695 7),Z3811,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1402,(R u70 Z1949 70),Z2694⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2854 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z939,Z3975,Z939,Z939⟩,Z1534,(R Z2218 u105 105)⟩,⟨⟨Z421,Z3098,Z421,Z421⟩,⟨(R u70 Z1093 70),Z4044,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1696,(R Z2378 u112 112)⟩,⟨⟨Z571,Z3384,Z571,Z571⟩,⟨Z1281,Z4114,Z1281,Z1281⟩,Z1830,Z2613⟩,⟨⟨Z739,Z3907,Z739,Z739⟩,Z1418,(R u71 Z1997 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2896,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z976 u148 148),Z3993,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1561,Z2259⟩,⟨⟨Z460,(R (R Z3180 u64 64) u190 190),Z460,Z460⟩,⟨(R u71 Z1139 71),Z4061,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1733,Z2419⟩,⟨⟨Z616,Z3472,Z616,Z616⟩,⟨Z1322,(R Z4132 u112 112),Z1322,Z1322⟩,Z1852,Z2647⟩,⟨⟨(R u1 Z802 1),(R Z3923 u112 112),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1462,Z2040,Z2770⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z2916 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,(R Z4009 u60 60),Z1000,Z1000⟩,(R (R Z1611 u64 64) u160 160),Z2311⟩,⟨⟨Z496,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z496,Z496⟩,⟨Z1181,Z4079,Z1181,Z1181⟩,Z1768,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z650 6),Z3610,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u123 Z1367 123),(R Z4150 u60 60),(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R Z1901 u69 69),Z2678⟩,⟨⟨Z873,Z3943,Z873,Z873⟩,Z1491,Z2117,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u63 Z2821 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,(R Z3963 u112 112),Z913,Z913⟩,Z1519,Z2183⟩,⟨⟨Z368,(R u123 (R u121 Z3040 121) 123),Z368,Z368⟩,⟨(R Z1054 u69 69),Z4032,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1637,Z2346⟩,⟨⟨(R Z553 u140 140),Z3351,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u57 Z1223 57),Z4100,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1804,Z2586⟩,⟨⟨(R u7 Z706 7),Z3824,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1406,Z1958,Z2698⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z949,Z3981,Z949,Z949⟩,(R u63 Z1538 63),Z2227⟩,⟨⟨Z434,(R u57 Z3111 57),Z434,Z434⟩,⟨(R u70 Z1100 70),Z4049,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1705,Z2383⟩,⟨⟨Z577,Z3390,Z577,Z577⟩,⟨(R Z1293 u154 154),Z4118,(R Z1293 u154 154),(R Z1293 u154 154)⟩,Z1836,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z755,Z3911,Z755,Z755⟩,Z1422,(R u71 Z2003 71),Z2754⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2901,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z980,Z3997,Z980,Z980⟩,Z1566,Z2269⟩,⟨⟨Z469,Z3198,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4066,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1743,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z625,Z3505,Z625,Z625⟩,⟨(R (R Z1344 u59 59) u155 155),Z4136,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R Z1875 u5 5),Z2653⟩,⟨⟨(R u65 Z824 65),Z3927,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1478 u125 125),(R Z2061 u112 112),Z2780⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u57 Z2924 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z4015,Z1004,Z1004⟩,Z1615,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z506,(R (R u63 (R Z3237 u59 59) 63) u191 191),Z506,Z506⟩,⟨Z1189,Z4083,Z1189,Z1189⟩,Z1775,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z667 70),Z3635,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1376,(R Z4155 u60 60),Z1376,Z1376⟩,(R u6 Z1918 6),Z2682⟩,⟨⟨Z880,Z3947,Z880,Z880⟩,Z1496,(R Z2139 u170 170),Z2800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2805,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z892,Z3952,Z892,Z892⟩,Z1505,Z2154⟩,⟨⟨(R u71 Z313 71),(R (R (R u57 Z2929 57) u59 59) u185 185),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z4020,Z1032,Z1032⟩,Z1622,Z2330⟩,⟨⟨Z521,(R (R Z3311 u112 112) u127 127),Z521,Z521⟩,⟨Z1196,Z4088,Z1196,Z1196⟩,Z1784,Z2554⟩,⟨⟨(R u70 Z676 70),Z3670,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1383,(R Z4162 u60 60),Z1383,Z1383⟩,(R u70 Z1935 70),Z2687⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2835,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,Z3968,Z926,Z926⟩,Z1526,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u1 Z379 1),(R u123 Z3085 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z4037,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1650 1),Z2362⟩,⟨⟨Z560,Z3372,Z560,Z560⟩,⟨(R u57 Z1232 57),Z4106,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1821 u164 164),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3900,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1411,(R u7 Z1973 7),Z2707⟩⟩,⟨⟨⟨Z162,(R (R Z2885 u64 64) u184 184),Z162,Z162⟩,⟨Z957,Z3986,Z957,Z957⟩,(R u63 Z1544 63),Z2236⟩,⟨⟨Z448,(R u57 Z3122 57),Z448,Z448⟩,⟨(R u7 Z1116 7),Z4054,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1721,(R u63 Z2390 63)⟩,⟨⟨(R Z602 u5 5),Z3424,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1309,(R Z4124 u112 112),Z1309,Z1309⟩,Z1843,(R u123 Z2629 123)⟩,⟨⟨Z777,Z3916,Z777,Z777⟩,Z1428,Z2019,Z2761⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2906,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z4002,Z986,Z986⟩,(R Z1584 u127 127),(R Z2275 u112 112)⟩,⟨⟨Z480,(R (R Z3206 u122 122) u125 125),Z480,Z480⟩,⟨(R u71 Z1156 71),Z4071,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1748,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z633,Z3550,Z633,Z633⟩,⟨Z1354,(R Z4142 u112 112),Z1354,Z1354⟩,Z1884,Z2663⟩,⟨⟨Z854,Z3932,Z854,Z854⟩,Z1483,(R u57 Z2072 57),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z2811 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z3956,Z897,Z897⟩,Z1511,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z2954 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,(R Z4024 u112 112),Z1039,Z1039⟩,Z1627,Z2337⟩,⟨⟨Z527,Z3317,Z527,Z527⟩,⟨Z1204,Z4093,Z1204,Z1204⟩,Z1796,(R Z2564 u178 178)⟩,⟨⟨Z686,Z3746,Z686,Z686⟩,Z1392,(R u70 Z1944 70),Z2691⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2844,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z933,Z3972,Z933,Z933⟩,Z1531,Z2214⟩,⟨⟨(R u65 Z399 65),Z3095,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z4041,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1679 65),Z2374⟩,⟨⟨Z566,Z3378,Z566,Z566⟩,⟨Z1269,(R Z4110 u60 60),Z1269,Z1269⟩,Z1826,Z2604⟩,⟨⟨(R u71 Z730 71),Z3904,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1415,(R u71 Z1991 71),Z2742⟩⟩,⟨⟨⟨Z188,Z2891,Z188,Z188⟩,⟨Z966,Z3990,Z966,Z966⟩,(R u63 Z1552 63),Z2253⟩,⟨⟨Z454,Z3175,Z454,Z454⟩,⟨(R u7 Z1127 7),Z4058,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1727,(R u63 Z2398 63)⟩,⟨⟨Z610,Z3446,Z610,Z610⟩,⟨(R (R Z1319 u89 89) u122 122),Z4128,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1849,Z2639⟩,⟨⟨(R Z791 u112 112),Z3920,(R Z791 u112 112),(R Z791 u112 112)⟩,(R Z1454 u157 157),Z2033,Z2766⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2910,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z995,Z4006,Z995,Z995⟩,Z1590,(R Z2301 u173 173)⟩,⟨⟨Z490,(R u63 Z3227 63),Z490,Z490⟩,⟨Z1170,Z4075,Z1170,Z1170⟩,Z1754,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u6 Z644 6),Z3585,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u123 Z1358 123),Z4147,(R u123 Z1358 123),(R u123 Z1358 123)⟩,Z1892,Z2675⟩,⟨⟨Z863,Z3936,Z863,Z863⟩,Z1487,(R u57 Z2080 57),Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z2815 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,Z3960,Z903,Z903⟩,Z1516,(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u123 (R u121 Z3028 121) 123),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z4028,Z1048,Z1048⟩,Z1634,Z2342⟩,⟨⟨(R Z550 u140 140),Z3321,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1213,Z4097,Z1213,Z1213⟩,Z1800,Z2579⟩,⟨⟨(R u7 Z701 7),Z3816,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1403,(R u70 Z1950 70),Z2695⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2856 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,Z3976,Z945,Z945⟩,Z1535,Z2223⟩,⟨⟨Z424,(R Z3104 u122 122),Z424,Z424⟩,⟨(R u70 Z1095 70),(R Z4045 u60 60),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1698,(R Z2379 u112 112)⟩,⟨⟨Z574,Z3385,Z574,Z574⟩,⟨(R Z1290 u154 154),(R Z4115 u112 112),(R Z1290 u154 154),(R Z1290 u154 154)⟩,Z1831,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z746,Z3908,Z746,Z746⟩,Z1419,(R u71 Z1999 71),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2898,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z977 u148 148),Z3994,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1562,Z2263⟩,⟨⟨Z463,(R (R Z3181 u64 64) u190 190),Z463,Z463⟩,⟨(R u71 Z1142 71),Z4063,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1736,Z2421⟩,⟨⟨Z618,Z3488,Z618,Z618⟩,⟨Z1327,Z4133,Z1327,Z1327⟩,Z1860,Z2648⟩,⟨⟨(R u1 Z806 1),(R Z3924 u112 112),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1468,Z2043,Z2771⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u57 Z2917 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,(R Z4010 u60 60),Z1001,Z1001⟩,(R (R Z1612 u64 64) u160 160),Z2317⟩,⟨⟨Z501,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z501,Z501⟩,⟨Z1184,Z4080,Z1184,Z1184⟩,Z1769,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z653 6),Z3613,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u123 Z1368 123),Z4151,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R Z1902 u69 69),Z2679⟩,⟨⟨Z875,Z3944,Z875,Z875⟩,Z1492,Z2126,Z2794⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u63 Z2823 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z916,(R Z3964 u112 112),Z916,Z916⟩,Z1520,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R u1 Z370 1),(R u123 (R u121 Z3041 121) 123),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1055 u69 69),Z4033,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1638,Z2348⟩,⟨⟨Z554,Z3352,Z554,Z554⟩,⟨(R u57 Z1225 57),Z4102,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1810,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3854,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1407,(R u7 Z1965 7),Z2699⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2880 u64 64) u184 184),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z950,Z3982,Z950,Z950⟩,Z1539,Z2228⟩,⟨⟨Z437,(R u57 Z3112 57),Z437,Z437⟩,⟨(R u70 Z1102 70),Z4050,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1707,(R u63 Z2385 63)⟩,⟨⟨Z578,Z3413,Z578,Z578⟩,⟨(R Z1294 u154 154),Z4119,(R Z1294 u154 154),(R Z1294 u154 154)⟩,Z1837,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z758,Z3912,Z758,Z758⟩,Z1423,(R u71 Z2004 71),Z2755⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2902,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z3998,Z981,Z981⟩,Z1571,(R Z2270 u112 112)⟩,⟨⟨Z472,Z3199,Z472,Z472⟩,⟨(R u71 Z1150 71),Z4067,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1744,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨(R Z627 u69 69),Z3517,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1345 u59 59) u155 155),(R Z4137 u60 60),(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,Z1879,Z2654⟩,⟨⟨(R u65 Z830 65),Z3928,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1479 u89 89) u125 125),(R Z2062 u112 112),Z2781⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u57 Z2925 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1017,Z4016,Z1017,Z1017⟩,Z1617,(R Z2326 u125 125)⟩,⟨⟨Z507,Z3301,Z507,Z507⟩,⟨Z1190,Z4084,Z1190,Z1190⟩,Z1777,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z668 70),Z3641,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1377,Z4156,Z1377,Z1377⟩,(R u6 Z1921 6),Z2683⟩,⟨⟨Z882,Z3948,Z882,Z882⟩,Z1497,(R Z2140 u170 170),Z2801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2806,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z894,Z3953,Z894,Z894⟩,Z1508,Z2156⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z2951 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z4021,Z1034,Z1034⟩,Z1623,Z2332⟩,⟨⟨Z522,(R (R Z3313 u112 112) u127 127),Z522,Z522⟩,⟨Z1198,Z4090,Z1198,Z1198⟩,Z1786,Z2560⟩,⟨⟨(R u70 Z677 70),Z3689,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1386,Z4163,Z1386,Z1386⟩,(R u70 Z1938 70),Z2688⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2836,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z3969,Z928,Z928⟩,Z1528,Z2201⟩,⟨⟨(R u1 Z383 1),(R u123 Z3086 123),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z4038,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1659 1),Z2363⟩,⟨⟨Z561,Z3373,Z561,Z561⟩,⟨(R u57 Z1234 57),Z4107,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1823 u164 164),Z2594⟩,⟨⟨(R u71 Z726 71),Z3901,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1412,(R u7 Z1976 7),Z2729⟩⟩,⟨⟨⟨Z163,Z2887,Z163,Z163⟩,⟨Z958,Z3987,Z958,Z958⟩,(R u63 Z1547 63),Z2241⟩,⟨⟨Z450,(R u57 Z3123 57),Z450,Z450⟩,⟨(R u7 Z1118 7),(R Z4055 u112 112),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1722,(R u63 Z2392 63)⟩,⟨⟨(R Z604 u5 5),Z3425,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1312,Z4125,Z1312,Z1312⟩,Z1846,Z2630⟩,⟨⟨(R Z787 u112 112),Z3917,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1450 u157 157),Z2022,Z2762⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2907,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z989,Z4003,Z989,Z989⟩,(R Z1585 u127 127),Z2276⟩,⟨⟨Z481,(R (R Z3207 u122 122) u125 125),Z481,Z481⟩,⟨Z1158,Z4072,Z1158,Z1158⟩,Z1749,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u6 Z635 6),Z3553,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u123 Z1355 123),(R Z4143 u112 112),(R u123 Z1355 123),(R u123 Z1355 123)⟩,Z1886,Z2666⟩,⟨⟨Z856,(R Z3933 u60 60),Z856,Z856⟩,Z1484,(R u57 Z2074 57),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2812,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3957,Z898,Z898⟩,Z1512,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2955 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z4025,Z1041,Z1041⟩,Z1628,Z2339⟩,⟨⟨Z528,Z3318,Z528,Z528⟩,⟨Z1207,(R Z4094 u112 112),Z1207,Z1207⟩,Z1797,(R Z2565 u178 178)⟩,⟨⟨(R u7 Z691 7),Z3756,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1399 u60 60),(R u70 Z1946 70),Z2692⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2845,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,(R Z3973 u60 60),Z935,Z935⟩,Z1532,(R u123 Z2215 123)⟩,⟨⟨(R u65 Z405 65),Z3096,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4042,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1687 u105 105) u113 113),(R Z2376 u112 112)⟩,⟨⟨Z567,Z3380,Z567,Z567⟩,⟨Z1270,Z4111,Z1270,Z1270⟩,Z1827,Z2606⟩,⟨⟨(R u71 Z732 71),Z3905,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1416,(R u71 Z1993 71),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z189,Z2892,Z189,Z189⟩,⟨(R Z973 u148 148),Z3991,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u63 Z1553 63),Z2257⟩,⟨⟨Z457,Z3178,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4059,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1730,(R u63 Z2399 63)⟩,⟨⟨Z612,Z3469,Z612,Z612⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4129 u60 60),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1850,(R u123 Z2640 123)⟩,⟨⟨Z792,Z3921,Z792,Z792⟩,Z1456,Z2034,Z2767⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2911,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z4007,Z998,Z998⟩,(R (R Z1609 u64 64) u160 160),Z2304⟩,⟨⟨Z493,(R u63 Z3231 63),Z493,Z493⟩,⟨Z1174,Z4077,Z1174,Z1174⟩,Z1760,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z647 6),Z3602,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1365,Z4148,Z1365,Z1365⟩,Z1895,Z2676⟩,⟨⟨Z868,Z3940,Z868,Z868⟩,Z1488,(R u57 Z2081 57),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z2817 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z3961,Z905,Z905⟩,Z1517,Z2170⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u123 (R u121 Z3029 121) 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),(R Z4029 u60 60),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1635,Z2343⟩,⟨⟨(R Z551 u140 140),Z3327,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1214,Z4098,Z1214,Z1214⟩,Z1801,Z2580⟩,⟨⟨(R u7 Z703 7),Z3817,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1404,(R u70 Z1951 70),Z2696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2857 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z3979,Z947,Z947⟩,Z1536,Z2224⟩,⟨⟨Z431,(R u63 (R u57 Z3106 57) 63),Z431,Z431⟩,⟨(R u70 Z1097 70),Z4046,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1701,(R Z2381 u112 112)⟩,⟨⟨Z575,Z3386,Z575,Z575⟩,⟨(R Z1291 u154 154),Z4116,(R Z1291 u154 154),(R Z1291 u154 154)⟩,Z1833,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z749,Z3909,Z749,Z749⟩,Z1420,(R u71 Z2000 71),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2899,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z978,Z3995,Z978,Z978⟩,Z1563,Z2264⟩,⟨⟨Z466,(R (R Z3182 u64 64) u190 190),Z466,Z466⟩,⟨(R u71 Z1144 71),Z4064,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1741,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z619,Z3498,Z619,Z619⟩,⟨Z1328,Z4134,Z1328,Z1328⟩,Z1866,Z2650⟩,⟨⟨(R Z814 u145 145),Z3925,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1476 u89 89) u125 125),Z2049,Z2778⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u57 Z2918 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z4011,Z1002,Z1002⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z503,(R (R (R u63 Z3235 63) u64 64) u191 191),Z503,Z503⟩,⟨Z1186,Z4081,Z1186,Z1186⟩,Z1773,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z661 70),Z3632,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1369 u89 89),Z4153,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R Z1903 u69 69),Z2680⟩,⟨⟨Z876,Z3945,Z876,Z876⟩,Z1493,Z2135,Z2796⟩⟩⟩,⟨⟨⟨⟨Z35,(R u63 Z2824 63),Z35,Z35⟩,⟨Z919,Z3965,Z919,Z919⟩,Z1522,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R u1 Z373 1),(R (R u123 Z3050 123) u127 127),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1056 u69 69),Z4034,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1639,Z2351⟩,⟨⟨Z555,Z3353,Z555,Z555⟩,⟨(R u57 Z1226 57),Z4103,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1811,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3866,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1408,(R u7 Z1967 7),Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2881 u64 64) u184 184),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z3983,Z951,Z951⟩,Z1540,Z2230⟩,⟨⟨Z440,(R u63 (R u57 Z3116 57) 63),Z440,Z440⟩,⟨(R u70 Z1103 70),Z4051,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1710,Z2387⟩,⟨⟨Z579,Z3415,Z579,Z579⟩,⟨(R Z1295 u154 154),(R Z4120 u60 60),(R Z1295 u154 154),(R Z1295 u154 154)⟩,Z1838,(R u123 Z2625 123)⟩,⟨⟨Z760,Z3913,Z760,Z760⟩,Z1424,Z2005,Z2758⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2903,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z983,(R Z3999 u112 112),Z983,Z983⟩,Z1572,(R Z2271 u112 112)⟩,⟨⟨Z474,Z3200,Z474,Z474⟩,⟨(R u71 Z1152 71),Z4068,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1745,Z2436⟩,⟨⟨(R Z628 u69 69),Z3524,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4138,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,Z1880,Z2657⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3929,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1480 u89 89) u125 125),(R Z2063 u112 112),Z2782⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u57 Z2926 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z4017,Z1019,Z1019⟩,Z1618,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z510,Z3303,Z510,Z510⟩,⟨Z1191,Z4085,Z1191,Z1191⟩,Z1778,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z670 70),Z3644,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1378,Z4158,Z1378,Z1378⟩,(R u6 Z1923 6),Z2684⟩,⟨⟨Z884,Z3949,Z884,Z884⟩,Z1499,(R Z2141 u170 170),Z2802⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472616 ok2472616)
