import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2455908 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 9298240007368016167084) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 3342667) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557187757) (lf 15034171488) (lf 106115557187757) (lf 106115557187757)) (lf 990909030104334484)) (node (node (lf 1695903) (lf 13872528070709319761976) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 3506559) (lf 102816082649251) (lf 102816082649251)) (lf 106115557171377) (lf 9150562459341049888920)) (node (node (lf 14429708439) (lf 141304359002353) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607919) (lf 16912449543) (lf 132504104607919) (lf 132504104607919)) (lf 44535120437257) (lf 140202833862863)) (node (node (lf 2214846487) (lf 3490073) (lf 2214846487) (lf 2214846487)) (node (lf 66524816023577) (lf 139649252048936) (lf 66524816023577) (lf 66524816023577)) (lf 7449862223) (lf 15973531814))) (node (node (node (lf 303109) (lf 132507192090831) (lf 303109) (lf 303109)) (node (lf 1324083581831888902) (lf 3408225) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 9298023808194401697964) (lf 138553766936676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 999917878962176150)) (node (node (lf 1234000593027235859) (lf 141304224653501) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 4094009381) (lf 13422862408) (lf 4094009381) (lf 4094009381)) (lf 14161584323) (lf 990912328639266970)) (node (node (lf 101715094446217) (lf 141303956250817) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550824099) (lf 14227767313) (lf 12550824099) (lf 12550824099)) (lf 972891882211819716) (lf 53332690018337)) (node (node (lf 14966579351) (lf 3309863) (lf 14966579351) (lf 14966579351)) (node (lf 101716973658265) (lf 116560715481146) (lf 101716973658265) (lf 101716973658265)) (lf 53331750395977) (lf 13355938164705535279146))) (node (node (node (lf 79791760533807327459983364) (lf 62129856946281) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 3309933) (lf 26940786647049) (lf 26940786647049)) (lf 106115691405471) (lf 66526963769429)) (node (node (lf 46731190542357) (lf 141304358887647) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 17046683653) (lf 3288719399) (lf 3288719399)) (lf 97926681115943859833552900) (lf 121510733455565)) (node (node (lf 120407060603027) (lf 3416479) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973625493) (lf 16912449553) (lf 101716973625493) (lf 101716973625493)) (lf 129206509461699) (lf 123709890961617)) (node (node (lf 123705863954589) (lf 3473717) (lf 123705863954589) (lf 123705863954589)) (node (lf 105016045559963) (lf 128655746220096) (lf 105016045559963) (lf 105016045559963)) (lf 8855446076609906933904) (lf 68726792478821))) (node (node (node (lf 1417373) (lf 132507057660081) (lf 1417373) (lf 1417373)) (node (lf 792726454291169416) (lf 3506553) (lf 792726454291169416) (lf 792726454291169416)) (lf 35738356260913) (lf 136903762043081)) (node (node (lf 7822230218758660702340) (lf 70927023808577) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452263) (lf 14227767303) (lf 16040452263) (lf 16040452263)) (lf 47833655337027) (lf 9298154428528259072156)) (node (node (lf 4093878293) (lf 3244303) (lf 4093878293) (lf 4093878293)) (node (lf 12013854871) (lf 136349643374616) (lf 12013854871) (lf 12013854871)) (lf 13758980293) (lf 1603340847951945796)) (node (node (lf 11208532131) (lf 3506497) (lf 11208532131) (lf 11208532131)) (node (lf 35738222026781) (lf 14631469140) (lf 35738222026781) (lf 35738222026781)) (lf 1531272257522401300) (lf 139104396091627)))) (node (node (node (node (lf 1335429) (lf 9298240007367613317292) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 3342673) (lf 125906229436579) (lf 125906229436579)) (node (lf 103916399665309) (lf 16644784248) (lf 103916399665309) (lf 103916399665309)) (lf 5839052823)) (node (node (lf 139273) (lf 140754200232120) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 1106053) (lf 837765199746654370) (lf 837765199746654370)) (lf 7121298999747529801888) (lf 122610379350219)) (node (node (lf 84628054144109948558278664) (lf 141304358969569) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132504104607913) (lf 10200743953) (lf 132504104607913) (lf 132504104607913)) (lf 99135754527523827993837576) (lf 122610245099679)) (node (node (lf 6375596059) (lf 3244315) (lf 6375596059) (lf 6375596059)) (node (lf 12416622761) (lf 116560312827956) (lf 12416622761) (lf 12416622761)) (lf 14966989007) (lf 66527500738633))) (node (node (node (lf 1351813) (lf 16175194287) (lf 1351813) (lf 1351813)) (node (lf 11745435815) (lf 3514795) (lf 11745435815) (lf 11745435815)) (node (lf 9298023808193998979228) (lf 138554169589866) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1777753)) (node (node (lf 14161191059) (lf 140754468831420) (lf 14161191059) (lf 14161191059)) (node (lf 11879686315) (lf 1785861) (lf 11879686315) (lf 11879686315)) (lf 945866985711370435) (lf 68725987057749)) (node (node (lf 7969714099905612644488) (lf 9482770506747171700928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1387141674337476644) (lf 1785873) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 972891882211819656) (lf 106390194929471084095537184)) (node (node (lf 35736342749209) (lf 3506473) (lf 35736342749209) (lf 35736342749209)) (node (lf 136902151184553) (lf 125356808634426) (lf 136902151184553) (lf 136902151184553)) (lf 101553901283135817486237712) (lf 131407546245291))) (node (node (node (lf 7379382255801213173892) (lf 111225898279995991999184976) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89462576903014139050622984) (lf 3375473) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17114341567) (lf 66526426865689)) (node (node (lf 83418980840616371454885892) (lf 140754603065566) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468971) (lf 10200743943) (lf 7449468971) (lf 7449468971)) (lf 125907840311491) (lf 139103053766813)) (node (node (lf 120409073901723) (lf 3547567) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571348) (lf 92369177608216) (lf 846777897163571348) (lf 846777897163571348)) (lf 1053955576194228418) (lf 141302345441489)) (node (node (lf 106113677893785) (lf 3277113) (lf 106113677893785) (lf 106113677893785)) (node (lf 105015911276715) (lf 139650862661696) (lf 105015911276715) (lf 105015911276715)) (lf 14295916739) (lf 68726792478765))) (node (node (node (lf 253969) (lf 9445818464107209818288) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 3375485) (lf 1400875) (lf 1400875)) (lf 96716463925156082222497824) (lf 136904298930389)) (node (node (lf 47830433718291) (lf 70926889590897) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416622121) (lf 1785863) (lf 35737416622121) (lf 35737416622121)) (lf 113812943986883) (lf 69825498701911)) (node (node (lf 10537361557) (lf 3391763) (lf 10537361557) (lf 10537361557)) (node (lf 101167016493206) (lf 102265856147496) (lf 101167016493206) (lf 101167016493206)) (lf 14832771277) (lf 13134568226422339960868)) (node (node (lf 12013854883) (lf 3178821) (lf 12013854883) (lf 12013854883)) (node (lf 68723570860085) (lf 131955623329876) (lf 68723570860085) (lf 68723570860085)) (lf 119311307530389) (lf 130307900350669)))) (node (node (node (node (lf 1597575) (lf 62129856929839) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 3473749) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557138605) (lf 128657893703776) (lf 106115557138605) (lf 106115557138605)) (lf 122610110881991)) (node (node (lf 1187977) (lf 68726792364093) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 10201636888) (lf 1417261) (lf 1417261)) (lf 9445602264933327044768) (lf 121510733373595)) (node (node (lf 84628054252200188107194376) (lf 141304358772929) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8855301943827497287824) (lf 12080021521) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119310502125765) (lf 140202699579551)) (node (node (lf 10805829787) (lf 3277089) (lf 10805829787) (lf 10805829787)) (node (lf 12953526425) (lf 125356405981236) (lf 12953526425) (lf 12953526425)) (lf 16040714443) (lf 66528037642281))) (node (node (node (lf 319495) (lf 16040943823) (lf 319495) (lf 319495)) (node (lf 11745419427) (lf 3424613) (lf 11745419427) (lf 11745419427)) (node (lf 69823350956091) (lf 139654083887216) (lf 69823350956091) (lf 69823350956091)) (lf 48934106603545)) (node (node (lf 12013756563) (lf 2089087) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 15301910628) (lf 11879686309) (lf 11879686309)) (lf 46734412128323) (lf 68725718556749)) (node (node (lf 7969822190145161560200) (lf 9482761497348356702400) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608667668) (lf 15301640209) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1486246156249423938) (lf 123710025212121)) (node (node (lf 53328528777241) (lf 3309867) (lf 53328528777241) (lf 53328528777241)) (node (lf 1531963) (lf 138550948364346) (lf 1531963) (lf 1531963)) (lf 132506252353743) (lf 1071986469458493610))) (node (node (node (lf 630801) (lf 111225898279995991730552880) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582280) (lf 3482023) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12819325087) (lf 66526426767385)) (node (node (lf 117108525670547) (lf 140203706269886) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 12080021511) (lf 11879702699) (lf 11879702699)) (lf 125908377215173) (lf 139103322218701)) (node (node (lf 981886983952629915) (lf 3178765) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819308723) (lf 109961363914776) (lf 12819308723) (lf 12819308723)) (lf 5167996997) (lf 8302034753247350751392)) (node (node (lf 7084274890716363292816) (lf 3522875) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 855787295844221098) (lf 123158724870216) (lf 855787295844221098) (lf 855787295844221098)) (lf 14430134419) (lf 68727060930637))) (node (node (node (lf 9961593105864873607174) (lf 1720498) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994520702001000833058) (lf 3473789) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 96718788228421268019740704) (lf 136903762026649)) (node (node (lf 10256777031044682629126) (lf 70926889525313) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 62125695672361) (lf 15301640199) (lf 62125695672361) (lf 62125695672361)) (lf 14430052551) (lf 12913288357382309134366)) (node (node (lf 12684894365) (lf 3277077) (lf 12684894365) (lf 12684894365)) (node (lf 35737953542185) (lf 117659019165736) (lf 35737953542185) (lf 35737953542185)) (lf 15906611405) (lf 15369535652)) (node (node (lf 29139809902627) (lf 3342663) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738221977629) (lf 14631485526) (lf 35738221977629) (lf 35738221977629)) (lf 121510599237829) (lf 139104396091621)))) (node (node (node (node (lf 873787397950718084) (lf 69826438324271) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 3277149) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139101174472861) (lf 139653010145376) (lf 139101174472861) (lf 139101174472861)) (lf 122609976631447)) (node (node (lf 1204243) (lf 14020102025498287898684) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 12482723845) (lf 7315234859) (lf 7315234859)) (lf 5033730115) (lf 120410684874907)) (node (node (lf 119307817394327) (lf 141304224686305) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170899) (lf 12885426193) (lf 12148170899) (lf 12148170899)) (lf 119310502125705) (lf 9371950412022486253726)) (node (node (lf 10671579287) (lf 3309861) (lf 10671579287) (lf 10671579287)) (node (lf 16711622809) (lf 138550545711156) (lf 16711622809) (lf 16711622809)) (lf 8781650092566125297862) (lf 61030211084331))) (node (node (node (lf 1368199) (lf 17114718415) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 3359083) (lf 26940786663461) (lf 26940786663461)) (lf 69823216705567) (lf 66526426882121)) (node (node (lf 29138736029715) (lf 8523735103) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 16643981317) (lf 15906218149) (lf 15906218149)) (lf 55530505183301) (lf 123709890978005)) (node (node (lf 1270031589472165906) (lf 3219847) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 103915996995733) (lf 16107044881) (lf 103915996995733) (lf 103915996995733)) (lf 120410282221763) (lf 123710025179297)) (node (node (lf 87046200935750735069642768) (lf 3309873) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1414164371881811994) (lf 117660629778496) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 132506252353737) (lf 62129722712165))) (node (node (node (lf 1679505) (lf 141303419363537) (lf 1679505) (lf 1679505)) (node (lf 101716705222821) (lf 3408249) (lf 101716705222821) (lf 101716705222821)) (lf 17114325167) (lf 119311441764505)) (node (node (lf 117110136316053) (lf 70927023841377) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 12885426183) (lf 11745452199) (lf 11745452199)) (lf 8412670170696942895236) (lf 9298167940976811344076)) (node (node (lf 6241361947) (lf 3293453) (lf 6241361947) (lf 6241361947)) (node (lf 12819308695) (lf 123155503644696) (lf 12819308695) (lf 12819308695)) (lf 6241755205) (lf 9445746396616225063072)) (node (node (lf 1335331) (lf 3375425) (lf 1335331) (lf 1335331)) (node (lf 855786745484361882) (lf 136352864600136) (lf 855786745484361882) (lf 855786745484361882)) (lf 1744981) (lf 110016382146554406048989228))) (node (node (node (lf 1302663) (lf 2039929) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 3383707) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744829) (lf 136903761928345)) (node (node (lf 118208171548823) (lf 70926620958785) (lf 118208171548823) (lf 118208171548823)) (node (lf 91882494649641645491191824) (lf 16107044871) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 14430101703) (lf 123710025195679)) (node (node (lf 14832607389) (lf 3277079) (lf 14832607389) (lf 14832607389)) (node (lf 66524279119913) (lf 128654135607336) (lf 66524279119913) (lf 66524279119913)) (lf 5436465223) (lf 1949894)) (node (node (lf 55528357437477) (lf 3490121) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570810925) (lf 131955757547606) (lf 68723570810925) (lf 68723570810925)) (lf 990910679573217476) (lf 139104396091565))))) (node (node (node (node (node (lf 548899) (lf 8855504637150434525356) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 3440975) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557187741) (lf 15302606948) (lf 106115557187741) (lf 106115557187741)) (lf 990910679573102740)) (node (node (lf 1695919) (lf 141303956054201) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 3539327) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728441) (lf 9150593986187843141784)) (node (node (lf 7895918115861830975622) (lf 141304359002337) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766697) (lf 16912539772) (lf 106114751766697) (lf 106114751766697)) (lf 48933703852041) (lf 140202833862815)) (node (node (lf 6375612447) (lf 3522841) (lf 6375612447) (lf 6375612447)) (node (lf 66524279021593) (lf 102266661453876) (lf 66524279021593) (lf 66524279021593)) (lf 100949364644900102929465414) (lf 66528037642341))) (node (node (node (lf 565253) (lf 132507192090799) (lf 565253) (lf 565253)) (node (lf 96218610196643) (lf 3440993) (lf 96218610196643) (lf 96218610196643)) (node (lf 9298023808194401697948) (lf 139653278580836) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 972895731106496662)) (node (node (lf 10134659219) (lf 141304224522429) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 14228168788) (lf 7315234853) (lf 7315234853)) (lf 13624729795) (lf 999919527894007962)) (node (node (lf 119307280490633) (lf 141303956119745) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550824083) (lf 14228267092) (lf 12550824083) (lf 12550824083)) (lf 7969930299079227113608) (lf 53332555735073)) (node (node (lf 14966841503) (lf 3408169) (lf 14966841503) (lf 14966841503)) (node (lf 136901614280873) (lf 117660227125306) (lf 136901614280873) (lf 136901614280873)) (lf 62127843418185) (lf 13355938164705535279146))) (node (node (node (lf 79791760605864921497911300) (lf 70926084202605) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128485) (lf 3342701) (lf 57727649128485) (lf 57727649128485)) (lf 140200686117051) (lf 53332287332377)) (node (node (lf 46732801155093) (lf 141304358887615) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 17046741118) (lf 4228259887) (lf 4228259887)) (lf 117111478853827) (lf 139103053766869)) (node (node (lf 120409073885339) (lf 3449251) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996881045) (lf 16912621692) (lf 103915996881045) (lf 103915996881045)) (lf 129207314800843) (lf 141302345474265)) (node (node (lf 106113677910169) (lf 3506485) (lf 106113677910169) (lf 106113677910169)) (node (lf 103916399648939) (lf 131954281152576) (lf 103916399648939) (lf 103916399648939)) (lf 8855446076609772716176) (lf 59930565189709))) (node (node (node (lf 1679517) (lf 1153054011731837136) (lf 1679517) (lf 1679517)) (node (lf 828755251310133384) (lf 3539321) (lf 828755251310133384) (lf 828755251310133384)) (lf 35738222010417) (lf 119311441666201)) (node (node (lf 7822230220957683957892) (lf 70927023743073) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 14228185172) (lf 16040583343) (lf 16040583343)) (lf 47834058006599) (lf 9298167940976408625308)) (node (node (lf 6241361941) (lf 3260687) (lf 6241361941) (lf 6241361941)) (node (lf 12819161239) (lf 138548666662936) (lf 12819161239) (lf 12819161239)) (lf 14832738507) (lf 1603340847951945764)) (node (node (lf 11476967587) (lf 3522881) (lf 11476967587) (lf 11476967587)) (node (lf 68723839311931) (lf 123159530176596) (lf 68723839311931) (lf 68723839311931)) (lf 12544200349672429617172) (lf 132507057873101)))) (node (node (node (node (lf 1597573) (lf 1957999) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 3375445) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021045) (lf 16913219708) (lf 139100906021045) (lf 139100906021045)) (lf 12617996333166656798742)) (node (node (lf 270353) (lf 16711876792) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 1187845) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545776) (lf 122610379350171)) (node (node (lf 84628054252200188107210772) (lf 141304358969537) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 7084346957107568115856) (lf 10201735192) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 99135754527527676485877768) (lf 140202699612367)) (node (node (lf 4228112407) (lf 3277083) (lf 4228112407) (lf 4228112407)) (node (lf 12416622745) (lf 117659824472116) (lf 12416622745) (lf 12416622745)) (lf 16040730831) (lf 66527500738601))) (node (node (node (lf 1613957) (lf 140203907735759) (lf 1613957) (lf 1613957)) (node (lf 11745435815) (lf 3539297) (lf 11745435815) (lf 11745435815)) (node (lf 1564735) (lf 139653681234026) (lf 1564735) (lf 1564735)) (lf 53332287348821)) (node (node (lf 10403111059) (lf 140754468700348) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 1785989) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 53332555767837)) (node (node (lf 7969822190145161576596) (lf 9482770506747171569856) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1387141674337476628) (lf 1786001) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 972891882211803272) (lf 106390194929471084095471648)) (node (node (lf 53328528793625) (lf 3522857) (lf 53328528793625) (lf 53328528793625)) (node (lf 136902151184537) (lf 128655343566906) (lf 136902151184537) (lf 136902151184537)) (lf 101553901350691461298487312) (lf 130307900137643))) (node (node (node (lf 7379454313395251101828) (lf 111225898279995991999184944) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678582308) (lf 3408241) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117039) (lf 66526963769417)) (node (node (lf 99516071190675) (lf 140754603065534) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 10201653272) (lf 4228243495) (lf 4228243495)) (lf 125908377182403) (lf 123709890928845)) (node (node (lf 120409073868947) (lf 3383707) (lf 120409073868947) (lf 120409073868947)) (node (lf 828761849185206420) (lf 98966247473176) (lf 828761849185206420) (lf 828761849185206420)) (lf 1053962173398221003) (lf 123709622460577)) (node (node (lf 123705863938201) (lf 3359035) (lf 123705863938201) (lf 123705863938201)) (node (lf 105015911276699) (lf 116561655005256) (lf 105015911276699) (lf 105015911276699)) (lf 14295916691) (lf 68727060930661))) (node (node (node (lf 385041) (lf 1153054011731607728) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 3391869) (lf 58827831877675) (lf 58827831877675)) (lf 96718788228421268288241712) (lf 123709622493337)) (node (node (lf 47830836387863) (lf 70926889590881) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695688745) (lf 1785991) (lf 62125695688745) (lf 62125695688745)) (lf 13490512067) (lf 53332690001951)) (node (node (lf 12684861595) (lf 3424531) (lf 12684861595) (lf 12684861595)) (node (lf 104465954029718) (lf 105564391079976) (lf 104465954029718) (lf 104465954029718)) (lf 15906513101) (lf 130307497435301)) (node (node (lf 12013887651) (lf 3227973) (lf 12013887651) (lf 12013887651)) (node (lf 68723570860077) (lf 136353669906516) (lf 68723570860077) (lf 68723570860077)) (lf 121510330785989) (lf 130307900350637)))) (node (node (node (node (lf 1335443) (lf 69826572574799) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 3490133) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557138589) (lf 131956428636256) (lf 106115557138589) (lf 106115557138589)) (lf 122610110881943)) (node (node (lf 1319057) (lf 1711438235534458972) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 11274616837) (lf 3288703019) (lf 3288703019)) (lf 9445602263833815416992) (lf 122610245066955)) (node (node (lf 84122774184073) (lf 141304224751857) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482931) (lf 12080783412) (lf 1482931) (lf 1482931)) (lf 110514274869385) (lf 8265145767599913156766)) (node (node (lf 10805829783) (lf 3293473) (lf 10805829783) (lf 10805829783)) (node (lf 16711688377) (lf 128654940913716) (lf 16711688377) (lf 16711688377)) (lf 14966972615) (lf 62129453998121))) (node (node (node (lf 581639) (lf 16040943791) (lf 581639) (lf 581639)) (node (lf 1368227) (lf 3457381) (lf 1368227) (lf 1368227)) (node (lf 69823350956079) (lf 138555109113976) (lf 69823350956079) (lf 69823350956079)) (lf 53332287348809)) (node (node (lf 14161240211) (lf 8658083951) (lf 14161240211) (lf 14161240211)) (node (lf 12685025453) (lf 15704342533) (lf 12685025453) (lf 12685025453)) (lf 55530505150531) (lf 68725718556701)) (node (node (lf 1269787) (lf 3162371) (lf 1269787) (lf 1269787)) (node (lf 103916265447603) (lf 15302008932) (lf 103916265447603) (lf 103916265447603)) (lf 113813212455107) (lf 141302345490653)) (node (node (lf 53330676293661) (lf 3457325) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638710399019) (lf 139650460008506) (lf 34638710399019) (lf 34638710399019)) (lf 123709085556937) (lf 129758144315562))) (node (node (node (lf 9887797121271134814212) (lf 111225898279994892218925104) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678565896) (lf 3506545) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 17114325179) (lf 123709622509781)) (node (node (lf 117110136283283) (lf 2105473) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 12080701492) (lf 11879702695) (lf 11879702695)) (lf 125908377247941) (lf 139103322218653)) (node (node (lf 1286173) (lf 3195149) (lf 1286173) (lf 1286173)) (node (lf 12416606375) (lf 116558433779736) (lf 12416606375) (lf 12416606375)) (lf 6241755211) (lf 9445746397716005191840)) (node (node (lf 8264866511433774596240) (lf 3277117) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 855787295844221082) (lf 125357748158536) (lf 855787295844221082) (lf 855787295844221082)) (lf 14698569923) (lf 68727060930605))) (node (node (node (lf 1302673) (lf 1040505) (lf 1302673) (lf 1302673)) (node (lf 10994736874783114616866) (lf 3506557) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 96718788228420168508112928) (lf 136904298930377)) (node (node (lf 10268893331) (lf 70926889394241) (lf 10268893331) (lf 10268893331)) (node (lf 62126769446957) (lf 15301927012) (lf 62126769446957) (lf 62126769446957)) (lf 118211393151171) (lf 123710025195735)) (node (node (lf 14832378013) (lf 3162391) (lf 14832378013) (lf 14832378013)) (node (lf 35737953542169) (lf 14631108648) (lf 35737953542169) (lf 35737953542169)) (lf 8707854109071898132676) (lf 129757741613220)) (node (node (lf 55528088969251) (lf 3408201) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723839311925) (lf 123159664394326) (lf 68723839311925) (lf 68723839311925)) (lf 121510599237781) (lf 132507057823949)))) (node (node (node (node (lf 1089541) (lf 13503584176538449985582) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 3318163) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100905971885) (lf 128658162139236) (lf 139100905971885) (lf 139100905971885)) (lf 118211661586583)) (node (node (lf 1543675923) (lf 1711436585126035516) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 12483338298) (lf 3288703013) (lf 3288703013)) (lf 1450199766641705027) (lf 999920078253867210)) (node (node (lf 119307280507017) (lf 141304224686273) (lf 119307280507017) (lf 119307280507017)) (node (lf 1532083) (lf 12886089792) (lf 1532083) (lf 1532083)) (lf 119311039013061) (lf 1843297)) (node (node (lf 12819095707) (lf 3162407) (lf 12819095707) (lf 12819095707)) (node (lf 106115288703145) (lf 139650057355316) (lf 106115288703145) (lf 106115288703145)) (lf 1712209) (lf 59930564976683))) (node (node (node (lf 1630343) (lf 17114718383) (lf 1630343) (lf 1630343)) (node (lf 57728185999399) (lf 3391851) (lf 57728185999399) (lf 57728185999399)) (lf 11732696719070832476190) (lf 48934106505241)) (node (node (lf 46730922074131) (lf 8523604031) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 16644087928) (lf 15906349229) (lf 15906349229)) (lf 55531042054213) (lf 123709890977997)) (node (node (lf 102815008792731) (lf 3227907) (lf 102815008792731) (lf 102815008792731)) (node (lf 99517816152213) (lf 16107315312) (lf 99517816152213) (lf 99517816152213)) (lf 129206375243971) (lf 141302345490641)) (node (node (lf 87046201075363972919820304) (lf 3375413) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1414163272302936090) (lf 14631305280) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 8265082710607389065360) (lf 68727060930667))) (node (node (node (lf 1286277) (lf 141303419363505) (lf 1286277) (lf 1286277)) (node (lf 101716168319113) (lf 3424633) (lf 101716168319113) (lf 101716168319113)) (lf 17114325151) (lf 123709622509769)) (node (node (lf 117110136348821) (lf 70927023841345) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 12886007872) (lf 12819226795) (lf 12819226795)) (lf 8412670172895966150788) (lf 8265136760400524181660)) (node (node (lf 2214830101) (lf 3326221) (lf 2214830101) (lf 2214830101)) (node (lf 12416508055) (lf 125354526933016) (lf 12416508055) (lf 12416508055)) (lf 7315497029) (lf 1876069)) (node (node (lf 2617548835) (lf 3408193) (lf 2617548835) (lf 2617548835)) (node (lf 1548349) (lf 138551887888456) (lf 1548349) (lf 1548349)) (lf 51132995510293) (lf 110016824868412175078228012))) (node (node (node (lf 1433735) (lf 8658034793) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 3408255) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744825) (lf 9150593986187843240136)) (node (node (lf 14429659287) (lf 70926084087873) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849709) (lf 16107233392) (lf 132503030849709) (lf 132503030849709)) (lf 7896134315035445444742) (lf 123710025162959)) (node (node (lf 8117414157133615939732) (lf 3408153) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279119897) (lf 131952670539816) (lf 66524279119897) (lf 66524279119897)) (lf 6376005711) (lf 1949862)) (node (node (lf 55528894308389) (lf 3539273) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570810909) (lf 136353804124246) (lf 68723570810909) (lf 68723570810909)) (lf 8117540287063797563540) (lf 139104127590605))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9298240007368015970476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 3539279) (lf 99517413499043) (lf 99517413499043)) (node (lf 139101174472891) (lf 15705260138) (lf 139101174472891) (lf 139101174472891)) (lf 1761367)) (node (node (lf 927837191354318982) (lf 17181909208) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 3309953) (lf 129205167055019) (lf 129205167055019)) (lf 106115557105825) (lf 9150593986187708924056)) (node (node (lf 1253401) (lf 141304359002305) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 17046683655) (lf 132503030833321) (lf 132503030833321)) (lf 99135754527527676485877828) (lf 122610245099727)) (node (node (lf 2080595991) (lf 3162395) (lf 2080595991) (lf 2080595991)) (node (lf 11511308769138242289688) (lf 105565196386356) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 14027448523) (lf 62129454227529))) (node (node (node (lf 1122437) (lf 17114734831) (lf 1122437) (lf 1122437)) (node (lf 11342766243) (lf 3473761) (lf 11342766243) (lf 11342766243)) (node (lf 9298023808194401632412) (lf 131957099724906) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 999917878962077846)) (node (node (lf 10403094675) (lf 139104127525053) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 14362001413) (lf 7315365933) (lf 7315365933)) (lf 14161600707) (lf 1810525)) (node (node (lf 119309428007061) (lf 141303419248833) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482805) (lf 14362001425) (lf 1482805) (lf 1482805)) (lf 936859236700815496) (lf 70925010214945)) (node (node (lf 8191210140627843104918) (lf 3424553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614280857) (lf 14631256122) (lf 136901614280857) (lf 136901614280857)) (lf 62128917192781) (lf 1630363545428901930))) (node (node (node (lf 110512261243017) (lf 62129856946257) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112224777) (lf 3211631) (lf 57727112224777) (lf 57727112224777)) (lf 12953575599) (lf 66526426865737)) (node (node (lf 46732801187861) (lf 141304358756543) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 1187847) (lf 7449485359) (lf 7449485359)) (lf 125907571876035) (lf 121510733455517)) (node (node (lf 102815008776339) (lf 3482023) (lf 102815008776339) (lf 102815008776339)) (node (lf 6936804533563976614036) (lf 17046683665) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 129207314768067) (lf 141302345474257)) (node (node (lf 123705863954585) (lf 3522869) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399648923) (lf 136352327729216) (lf 103916399648923) (lf 103916399648923)) (lf 14430150867) (lf 59930565189677))) (node (node (node (lf 1679533) (lf 1153054011731837104) (lf 1679533) (lf 1679533)) (node (lf 828759099802173576) (lf 3187075) (lf 828759099802173576) (lf 828759099802173576)) (lf 70922862567457) (lf 136903762043033)) (node (node (lf 7822230220957885309060) (lf 70927023743041) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781505959783715651750) (lf 14362001415) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12027664485213765386246) (lf 1826911)) (node (node (lf 6241624093) (lf 3293455) (lf 6241624093) (lf 6241624093)) (node (lf 104465954128038) (lf 139648178307096) (lf 104465954128038) (lf 104465954128038)) (lf 15906480331) (lf 1603338648727093284)) (node (node (lf 12013838499) (lf 3547567) (lf 12013838499) (lf 12013838499)) (node (lf 33539064504365) (lf 125358553464916) (lf 33539064504365) (lf 33539064504365)) (lf 121510599237843) (lf 132507057873069)))) (node (node (node (node (lf 1204359) (lf 69826572574827) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 3391829) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021037) (lf 17047437438) (lf 139100906021037) (lf 139100906021037)) (lf 119311441748167)) (node (node (lf 401425) (lf 140754200232120) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 1089553) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595545760) (lf 121510733439179)) (node (node (lf 84628054252196339615170568) (lf 141304358904033) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8855234388183685070992) (lf 11274616849) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 99135754527527676485861384) (lf 140202699612319)) (node (node (lf 6375596055) (lf 3211553) (lf 6375596055) (lf 6375596055)) (node (lf 16711622837) (lf 14631206964) (lf 16711622837) (lf 16711622837)) (lf 13893198023) (lf 57731139051561))) (node (node (node (lf 73735) (lf 140203907735727) (lf 73735) (lf 73735)) (node (lf 1384615) (lf 3375461) (lf 1384615) (lf 1384615)) (node (lf 35738356244527) (lf 136355548954736) (lf 35738356244527) (lf 35738356244527)) (lf 48934106603593)) (node (node (lf 12013723795) (lf 139104060407996) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 15033475168) (lf 12684992683) (lf 12684992683)) (lf 46734143692867) (lf 68725987057741)) (node (node (lf 7969822186296669536392) (lf 9482770506746634698944) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1387139475112755220) (lf 15033171985) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1663051) (lf 106390194929471083827036192)) (node (node (lf 53330676293663) (lf 3162411) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614182553) (lf 131953878499386) (lf 136901614182553) (lf 136901614182553)) (lf 123709085573321) (lf 130857723322570))) (node (node (node (lf 237585) (lf 111225344864161882050265136) (lf 237585) (lf 237585)) (node (lf 89464347790445215167578120) (lf 3441009) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200686117023) (lf 53332287234073)) (node (node (lf 117108257235091) (lf 140754602934462) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 11274616839) (lf 7449468967) (lf 7449468967)) (lf 117111747322053) (lf 139103322218709)) (node (node (lf 837756402579759250) (lf 3211529) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846776247694688404) (lf 102264782405656) (lf 846776247694688404) (lf 846776247694688404)) (lf 1679437) (lf 141302345441441)) (node (node (lf 123708011454621) (lf 3391803) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015911211163) (lf 117661166649416) (lf 105015911211163) (lf 105015911211163)) (lf 14698602707) (lf 62129722662989))) (node (node (node (lf 647185) (lf 1153054011597390000) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 3416479) (lf 58827831894059) (lf 58827831894059)) (lf 96718788228421268288241696) (lf 136903762026697)) (node (node (lf 47830836371475) (lf 70926889590849) (lf 47830836371475) (lf 47830836371475)) (node (lf 62126769446959) (lf 15033171975) (lf 62126769446959) (lf 62126769446959)) (lf 118211393167559) (lf 69825498701903)) (node (node (lf 14832345243) (lf 3178773) (lf 14832345243) (lf 14832345243)) (node (lf 104465551376534) (lf 109962437656616) (lf 104465551376534) (lf 104465551376534)) (lf 14832738501) (lf 15839568068)) (node (node (lf 801734203301724323) (lf 3342661) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 68723570860061) (lf 138552693194836) (lf 68723570860061) (lf 68723570860061)) (lf 121510330785941) (lf 139104127639757)))) (node (node (node (node (lf 1597587) (lf 69826572574767) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 3539285) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139101174472885) (lf 136354475212896) (lf 139101174472885) (lf 139101174472885)) (lf 119311441649815)) (node (node (lf 1450129) (lf 1711438235534458940) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 11275378728) (lf 3020251173) (lf 3020251173)) (lf 1597507) (lf 122610245066907)) (node (node (lf 101715094462613) (lf 141304224751841) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550840499) (lf 12482723857) (lf 12550840499) (lf 12550840499)) (lf 119311039013063) (lf 9371954918371161129118)) (node (node (lf 12819112095) (lf 3359011) (lf 12819112095) (lf 12819112095)) (node (lf 12416524441) (lf 131953475846196) (lf 12416524441) (lf 12416524441)) (lf 16040714439) (lf 66527500509225))) (node (node (node (lf 1122439) (lf 140203773485263) (lf 1122439) (lf 1122439)) (node (lf 1433767) (lf 3506533) (lf 1433767) (lf 1433767)) (node (lf 69823350956063) (lf 139654620758136) (lf 69823350956063) (lf 69823350956063)) (lf 66526963769431)) (node (node (lf 7748434236364146507923) (lf 8658083935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906250925) (lf 15704563818) (lf 15906250925) (lf 15906250925)) (lf 55531042021443) (lf 12839366271999003951132)) (node (node (lf 32437539397651) (lf 3187075) (lf 32437539397651) (lf 32437539397651)) (node (lf 101716973740197) (lf 15704342545) (lf 101716973740197) (lf 101716973740197)) (lf 120410416455883) (lf 123710025179345)) (node (node (lf 53330676293657) (lf 3178801) (lf 53330676293657) (lf 53330676293657)) (node (lf 11584834534455803985946) (lf 109964048269376) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132505178579145) (lf 130857655943338))) (node (node (node (lf 1286289) (lf 141303419363565) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 3539313) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866543) (lf 119311441764553)) (node (node (lf 99516339658901) (lf 70927023841401) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 12482723847) (lf 12819243183) (lf 12819243183)) (lf 7822338331541218279556) (lf 139103053717709)) (node (node (lf 2214830107) (lf 3244301) (lf 2214830107) (lf 2214830107)) (node (lf 12416606359) (lf 117657945423896) (lf 12416606359) (lf 12416606359)) (lf 5436448837) (lf 9445746397716005126304)) (node (node (lf 8265006124671624773776) (lf 3244351) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 855787295844155546) (lf 128656283091016) (lf 855787295844155546) (lf 855787295844155546)) (lf 14698569875) (lf 68726792429645))) (node (node (node (lf 1433745) (lf 991319) (lf 1433745) (lf 1433745)) (node (lf 96218878664867) (lf 3539325) (lf 96218878664867) (lf 96218878664867)) (lf 106115691421881) (lf 123709622395033)) (node (node (lf 118207768879251) (lf 70926621089889) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446953) (lf 15704342535) (lf 62126769446953) (lf 62126769446953)) (lf 13893165251) (lf 123710025195727)) (node (node (lf 12684861589) (lf 3211543) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023605) (lf 123156577386536) (lf 66524816023605) (lf 66524816023605)) (lf 1695823) (lf 129757741613220)) (node (node (lf 55528894275619) (lf 3424585) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723839311917) (lf 125358687682646) (lf 68723839311917) (lf 68723839311917)) (lf 119311307415701) (lf 132507057823917)))) (node (node (node (node (lf 73733) (lf 16175194347) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 3342687) (lf 1368103) (lf 1368103)) (node (lf 139100905971869) (lf 131956697071716) (lf 139100905971869) (lf 139100905971869)) (lf 122609976533143)) (node (node (lf 1812111379) (lf 14020102025498287898684) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 12885426181) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 999920078253867162)) (node (node (lf 119309428007063) (lf 141304224555201) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466531) (lf 13422362641) (lf 1466531) (lf 1466531)) (lf 114912455598217) (lf 53332690051153)) (node (node (lf 14966579355) (lf 3211559) (lf 14966579355) (lf 14966579355)) (node (lf 106115288703129) (lf 105565599039546) (lf 106115288703129) (lf 106115288703129)) (lf 53331750412361) (lf 1630363545496281162))) (node (node (node (lf 1122313) (lf 9372026984762365821102) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 3441003) (lf 57727112241161) (lf 57727112241161)) (lf 12953575611) (lf 66526426882073)) (node (node (lf 46732801122323) (lf 69826438225983) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 16912449541) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042086981) (lf 139103322218715)) (node (node (lf 120407194837147) (lf 3252619) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447589) (lf 16643981329) (lf 103916265447589) (lf 103916265447589)) (lf 129207314784459) (lf 123710025113761)) (node (node (lf 88521357631641) (lf 3391797) (lf 88521357631641) (lf 88521357631641)) (node (lf 1414164371814563866) (lf 123158187999296) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8855378520966094717072) (lf 62129722712141))) (node (node (node (lf 1417349) (lf 141303419347153) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 3449251) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588751483038) (lf 136904298930391)) (node (node (lf 6641530511650192507012) (lf 70927023808625) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 13422362631) (lf 16040452267) (lf 16040452267)) (lf 8412670172896167501956) (lf 9298167940976811344028)) (node (node (lf 4093911069) (lf 3162383) (lf 4093911069) (lf 4093911069)) (node (lf 12819259559) (lf 128653061865496) (lf 12819259559) (lf 12819259559)) (lf 7315628109) (lf 59930430971973)) (node (node (lf 2885984291) (lf 3440961) (lf 2885984291) (lf 2885984291)) (node (lf 35738222026805) (lf 139651399532616) (lf 35738222026805) (lf 35738222026805)) (lf 1531274456747122756) (lf 110016824881924623227781164))) (node (node (node (lf 1695879) (lf 8658034777) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 3441023) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744817) (lf 8265118743802991411352)) (node (node (lf 10671546515) (lf 116061638510497148122693696) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 16643981319) (lf 106114751783081) (lf 106114751783081)) (lf 1646665) (lf 140202833862871)) (node (node (lf 1302559) (lf 3424537) (lf 1302559) (lf 1302559)) (node (lf 35737953443865) (lf 136350717116456) (lf 35737953443865) (lf 35737953443865)) (lf 6375989319) (lf 1622182)) (node (node (lf 55528894341157) (lf 3162443) (lf 55528894341157) (lf 55528894341157)) (node (lf 95509714816837451367415836) (lf 138552827412566) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 990910679573217428) (lf 139104127590573))))) (node (node (node (node (node (lf 1204357) (lf 9298226494919463764140) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 3211601) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916399665325) (lf 16107913328) (lf 103916399665325) (lf 103916399665325)) (lf 6376054807)) (node (node (lf 1187857) (lf 17181909176) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 1089543) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728417) (lf 122610379350227)) (node (node (lf 48930482233365) (lf 141304358969585) (lf 48930482233365) (lf 48930482233365)) (node (lf 132504104607917) (lf 17046757502) (lf 132504104607917) (lf 132504104607917)) (lf 99135164195684672269221896) (lf 140202699612375)) (node (node (lf 4228112411) (lf 3195163) (lf 4228112411) (lf 4228112411)) (node (lf 12953526453) (lf 109963242962996) (lf 12953526453) (lf 12953526453)) (lf 14027448519) (lf 62129454227497))) (node (node (node (lf 1220741) (lf 16175194319) (lf 1220741) (lf 1220741)) (node (lf 11342766243) (lf 3490145) (lf 11342766243) (lf 11342766243)) (node (lf 9298010295745849426076) (lf 136355146301546) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 999917328870719638)) (node (node (lf 12013707411) (lf 140754468831452) (lf 12013707411) (lf 12013707411)) (node (lf 90673421238059478307651620) (lf 14362386518) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14161633475) (lf 53332555767885)) (node (node (lf 6789122479188201341064) (lf 9482770506747171700960) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661720085) (lf 14362484822) (lf 33538661720085) (lf 33538661720085)) (lf 972888033719779464) (lf 106390194929471084095537232)) (node (node (lf 1318945) (lf 3457321) (lf 1318945) (lf 1318945)) (node (lf 106115288604825) (lf 123157785346106) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192777) (lf 131407546245323))) (node (node (node (lf 6198790635083801870468) (lf 62129856946225) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128457) (lf 3285391) (lf 57727649128457) (lf 57727649128457)) (lf 12953575583) (lf 48933972287513)) (node (node (lf 83418980732527781374738436) (lf 140203773386943) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243499) (lf 1187975) (lf 4228243499) (lf 4228243499)) (lf 117111747289283) (lf 139103053766861)) (node (node (lf 120407194820755) (lf 3514795) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571364) (lf 17046839422) (lf 846777897163571364) (lf 846777897163571364)) (lf 981897982156300482) (lf 141302345474209)) (node (node (lf 123708011454623) (lf 3227961) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399583387) (lf 138551351017536) (lf 103916399583387) (lf 103916399583387)) (lf 14698586323) (lf 68726792478797))) (node (node (node (lf 918828892453732484) (lf 1085498367919390896) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 828759099802157192) (lf 3219847) (lf 828759099802157192) (lf 828759099802157192)) (lf 70922862469153) (lf 123709622493385)) (node (node (lf 1237015) (lf 70927023611969) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 14362402902) (lf 1450033) (lf 1450033)) (lf 12027664488512300269574) (lf 53332690001999)) (node (node (lf 10805813403) (lf 3326223) (lf 10805813403) (lf 10805813403)) (node (lf 104465954128022) (lf 98967321215016) (lf 104465954128022) (lf 104465954128022)) (lf 14027432133) (lf 1603340847750348836)) (node (node (lf 11476983971) (lf 3490115) (lf 11476983971) (lf 11476983971)) (node (lf 33539064504349) (lf 128657088397396) (lf 33539064504349) (lf 33539064504349)) (lf 119311307530437) (lf 139104127639781)))) (node (node (node (node (lf 1335431) (lf 62129856929871) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 3424597) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100906021021) (lf 125359358771296) (lf 139100906021021) (lf 139100906021021)) (lf 119311441748119)) (node (node (lf 663569) (lf 2072701) (lf 663569) (lf 663569)) (node (lf 1053944579064422562) (lf 1187973) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595480224) (lf 121510733439131)) (node (node (lf 84628054252200188107210760) (lf 141304358904001) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8855301943827497320592) (lf 11275477032) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 114912455614661) (lf 140202699579599)) (node (node (lf 6375858207) (lf 3244321) (lf 6375858207) (lf 6375858207)) (node (lf 12953526441) (lf 123157382692916) (lf 12953526441) (lf 12953526441)) (lf 14966972619) (lf 66528037642313))) (node (node (node (lf 188423) (lf 17114718443) (lf 188423) (lf 188423)) (node (lf 11745419427) (lf 3391845) (lf 11745419427) (lf 11745419427)) (node (lf 35738356244511) (lf 138554572243056) (lf 35738356244511) (lf 35738356244511)) (lf 66526426882133)) (node (node (lf 14161207443) (lf 1153060608667254972) (lf 14161207443) (lf 14161207443)) (node (lf 15906218155) (lf 15301640197) (lf 15906218155) (lf 15906218155)) (lf 55530236715075) (lf 68725987057693)) (node (node (lf 7969822190145161576584) (lf 9482770504547611443392) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1387141674136010772) (lf 15033573472) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 1486230763086635074) (lf 106390194929469984315408416)) (node (node (lf 35736342732825) (lf 3195179) (lf 35736342732825) (lf 35736342732825)) (node (lf 9150449853405299277976) (lf 136351925076026) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 132505178595529) (lf 130857723322538))) (node (node (node (lf 368657) (lf 111225898279995991998988336) (lf 368657) (lf 368657)) (node (lf 89464347826474012186542088) (lf 3457393) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12819325103) (lf 66526963769369)) (node (node (lf 99516339626131) (lf 1153061708313116862) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 11275395112) (lf 7449600047) (lf 7449600047)) (lf 125907840344261) (lf 123709890928797)) (node (node (lf 981871590655615122) (lf 3227913) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 105563317338136) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448843) (lf 9445746397716005191888)) (node (node (lf 123708011454617) (lf 3440955) (lf 123708011454617) (lf 123708011454617)) (node (lf 102816351084699) (lf 14631370824) (lf 102816351084699) (lf 102816351084699)) (lf 14430134467) (lf 62129722662957))) (node (node (node (lf 385055) (lf 1728691) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 3441021) (lf 58827831861283) (lf 58827831861283)) (lf 96718788228421268288176160) (lf 119311307448473)) (node (node (lf 10256524826167014998022) (lf 70926889525345) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35737416605737) (lf 15033491552) (lf 35737416605737) (lf 35737416605737)) (lf 13893181639) (lf 69825498701855)) (node (node (lf 10805813397) (lf 3227925) (lf 10805813397) (lf 10805813397)) (node (lf 1515577) (lf 116559507521576) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 15839568036)) (node (node (lf 1351717) (lf 3211591) (lf 1351717) (lf 1351717)) (node (lf 35738221977645) (lf 139652204838996) (lf 35738221977645) (lf 35738221977645)) (lf 117112149942421) (lf 139104127639725)))) (node (node (node (node (lf 1597603) (lf 69826438324303) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 3424599) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139101174472877) (lf 138553498501216) (lf 139101174472877) (lf 139101174472877)) (lf 122609976631495)) (node (node (lf 1712273) (lf 1711438235534327868) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 12080685108) (lf 4094009387) (lf 4094009387)) (lf 4765294659) (lf 122610245001371)) (node (node (lf 119307280507029) (lf 141304224751809) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148170915) (lf 12483436602) (lf 12148170915) (lf 12148170915)) (lf 114912455614601) (lf 9371954918370892693662)) (node (node (lf 14966595743) (lf 3391779) (lf 14966595743) (lf 14966595743)) (node (lf 16711622825) (lf 136351522422836) (lf 16711622825) (lf 16711622825)) (lf 16040845519) (lf 1925227))) (node (node (node (lf 1237127) (lf 140203773485231) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 3539301) (lf 1384489) (lf 1384489)) (node (lf 69823216705583) (lf 139654889193596) (lf 69823216705583) (lf 69823216705583)) (lf 53332287348761)) (node (node (lf 1220629) (lf 8523735135) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 16107217008) (lf 12684992677) (lf 12684992677)) (lf 46734412161093) (lf 12839492372788570325020)) (node (node (lf 32437673615379) (lf 3195139) (lf 32437673615379) (lf 32437673615379)) (node (lf 103915996995749) (lf 15704662122) (lf 103915996995749) (lf 103915996995749)) (lf 129206509478091) (lf 141302345490649)) (node (node (lf 87045020344130017658339344) (lf 3211569) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1414164371881812010) (lf 116561118134336) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 132506252353741) (lf 1941613))) (node (node (node (lf 1417361) (lf 132507192107217) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 3252619) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866527) (lf 136903762043093)) (node (node (lf 117108525703317) (lf 70927023841393) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 12483354682) (lf 16040468655) (lf 16040468655)) (lf 8412634141899923931268) (lf 139103053717661)) (node (node (lf 4093878299) (lf 3260685) (lf 4093878299) (lf 4093878299)) (node (lf 12819308711) (lf 14630977560) (lf 12819308711) (lf 12819308711)) (lf 6241787981) (lf 9445746397715736690848)) (node (node (lf 8265006124671624741008) (lf 3350935) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 846779546229620890) (lf 131954818023496) (lf 846779546229620890) (lf 846779546229620890)) (lf 8043744303020015894674) (lf 68726792429613))) (node (node (node (lf 1695889) (lf 1040471) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 3359103) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421857) (lf 136904298930329)) (node (node (lf 10671562903) (lf 70926621089857) (lf 10671562903) (lf 10671562903)) (node (lf 91882494582086001678942224) (lf 15704580202) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14430036163) (lf 140202833862875)) (node (node (lf 14832345237) (lf 3227927) (lf 14832345237) (lf 14832345237)) (node (lf 31339638497305) (lf 125355600674856) (lf 31339638497305) (lf 31339638497305)) (lf 5436465227) (lf 16040648871)) (node (node (lf 29140078370853) (lf 3457353) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311901) (lf 128657222615126) (lf 68723839311901) (lf 68723839311901)) (lf 121510330671253) (lf 139104396091597)))) (node (node (node (node (lf 172037) (lf 140203907735787) (lf 172037) (lf 172037)) (node (lf 1324083581899038726) (lf 3375457) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 7084401006900703232156) (lf 136354743648356) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 999917878962176198)) (node (node (lf 1812127763) (lf 141304224653533) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 12885991488) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 999920078253801626)) (node (node (lf 88520954912905) (lf 141303956250849) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466515) (lf 13422960712) (lf 1466515) (lf 1466515)) (lf 119310502109321) (lf 53332690051105)) (node (node (lf 12819095703) (lf 3227943) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184565) (lf 109963645616186) (lf 136902151184565) (lf 136902151184565)) (lf 62128917192783) (lf 1630363545496281130))) (node (node (node (lf 40134926082057) (lf 1974385) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061861) (lf 3457387) (lf 31339370061861) (lf 31339370061861)) (lf 106115691405487) (lf 53332287332425)) (node (node (lf 29139004497941) (lf 14093889002892771967038) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 16912523388) (lf 3288719403) (lf 3288719403)) (lf 97926090784102505085681668) (lf 123709890977949)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447573) (lf 16644186232) (lf 103916265447573) (lf 103916265447573)) (lf 120410416439491) (lf 141302345490593)) (node (node (lf 106113677910173) (lf 3424565) (lf 106113677910173) (lf 106113677910173)) (node (lf 105016045559979) (lf 125357211287616) (lf 105016045559979) (lf 105016045559979)) (lf 8855446076609906966672) (lf 62129722712109))) (node (node (node (lf 1679493) (lf 141303419347121) (lf 1679493) (lf 1679493)) (node (lf 828759099802173604) (lf 3473785) (lf 828759099802173604) (lf 828759099802173604)) (lf 1581121) (lf 123709622509721)) (node (node (lf 7822122132367603810436) (lf 70927023808609) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 13422878792) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 9298167940976811278492)) (node (node (lf 6241394717) (lf 3211535) (lf 6241394717) (lf 6241394717)) (node (lf 12819259543) (lf 131951596797976) (lf 12819259543) (lf 12819259543)) (lf 14027432139) (lf 59930162274341)) (node (node (lf 1306066984232058915) (lf 3473729) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 35738222026797) (lf 117661971955796) (lf 35738222026797) (lf 35738222026797)) (lf 1531274456747122708) (lf 132507057873125))) (node (node (node (lf 1433759) (lf 8658034745) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 3473791) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744801) (lf 9150593986187843240088)) (node (node (lf 14429642899) (lf 141304359002361) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849705) (lf 16644104312) (lf 132503030849705) (lf 132503030849705)) (lf 57729796874309) (lf 123710025162911)) (node (node (lf 2214846491) (lf 3473689) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023593) (lf 138549740404776) (lf 66524816023593) (lf 66524816023593)) (lf 7449731143) (lf 15973531814)) (node (node (lf 88255274378863047984037892) (lf 3195211) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557187765) (lf 139652339056726) (lf 106115557187765) (lf 106115557187765)) (lf 972894631594852500) (lf 9298240007368016167116))))))
set_option maxRecDepth 524288 in
private def p2455908 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x38be43884a71c1e1a344534e2d83f6389c715cce50ec538a64728431117d389e06181fb06ee0cb24feca6513f9108e24f856109b510862118061084138962e3869c9a63246c7118cff0fee34c2711c8ab11521b5c6c84e21871e387e116826499ff106467f4e1d8ad6159c3b64e1b8b9a17143704e199052385e118877a9c2b0e3c1b24e119c22384e36887fb114d384669d88a711521b4c67f4e0f991a151a6e5c4f91b9538362b880670da6201a705c56d09a938262e784f70ef2189c414882702020212703cc0f0cba2fd2702ce0517a219745e64e058cc219cc5f94e038ada136a6f4cde91c062db43c38bd29c071e4c3c28b769c0320a44354dd99c022b3c6ec4e019c021e4c57d8dd89c032b7c6ec4dff80ae016404b880710d937f65ee878d184537a66f48c1c9be737bc3fd87fd1be537ee59d88e3168d37e6014802b15421e346fbc771156137d66f787f90fee37ce63980671be310644554def914e22a420b8c729bdb0ddc01f81109bd72ffc32b8bee9bd32f5c3c68b7a9bcf1734351869b0c4e02ac364814c98e71b246394de5889620b44674de3905616bc4354de1889223326efc6750ead377620a83489bb713bc3bc4dd99072021268dc6591a35358e0b985711ac5375e184848a9bab13143b84dd385fe21aa6e8c86d05ae218a6e7c30304cd3736112836893ef29444fb4dcb904e1de26e4c7b70ed9371e11983689b8b137c3c04dc3856e019a6e0c21d049936fe1d288869b7b08741b44dbb903e324a50bca5d142d36e61d288889b6f0bd41294da7928228342f04967804600743c78da6927f01c449f89669b6b0fa41dc4db38b4e1cb26b4c5cd1ad136c61b788869aeb35d42f14daf941a29b45104dad86de222a6d5c9c3128e284c2f04da9862621c26d3c5a70a19369627886229b47052c1ec4da18fe6019a6cfc41511553676531824f135725244d549a594ba26926cdca77145936661c6888a9b2f363444b4d9599ea32d26c9c4d10ed936463fb8d629b1f112468a4d8d989226fa6c5c31b07a536266248a0e9a9f10f46a74d87845a1dea6c2c31b08a60f4a6c1c7651b0335944d14d7f8e1e351a6bec4f10ef135ee1168cfa943f29dc50f4d799ad625ea6bbc2df010935d6507872f1ae7250c5114d71871a22226b7cd6b13b535b61cf88889ad729b44de4d698de618826b3c9f31acb29b45174d638ff2019a6b0ca611abf28a44c04d5d899a17e26adc94314b5261653289849ab3296c52e89dc9aaf0c541e94d558dfa23324c3ca67130d354e18d840507a5354620583d29a9f0c6c1b34d4d8cd222126a5c38d110d269e4d3846b128a277a6a4c7011a8f20e44644d4589a6019a6a1c313071a0d9a6a0c3e3112d34fe4a289a69a7b1c142a186a29a771ff40334d398752221a69bc38f06d534d641288ca9a6713dc3134d318daa229a697ca591a5b29b45354d2b8cba34a649188849a4f195c4444d2589ee30fa691c6571109348648488849a3f195c4454d1d873e221a68dc5c50c453466330888498b3110c62c4d178dca188268ac313070e0d9a689c90f0921344638486269a1f202c3bd4d0d8ca61882683c5c71a0d342e2a286a29a13245c4434d078d721a724e2c949138934161d48d0386120992680c825119133fe20b806699fb29b44de832c99f70c4c1c4836899f3251c5094cf7922e222267ac5e119e728cc5288a1099e30cb4677ca1319db28a44e14ceb93e633a65368a0c99cf0e8c4454ce598f6270253bca7914ed338e52d8a5d14993386383862699bf27dc5288a5e99bb0c7c18e8018933f295c4cf4cdb922e272e1c988869297252c4e54cd9904a1dfa66bc905114d3356010801f0659334e1c98888998f13c46634cd189a214aa4afc9f9135124e6038893912bd27e64a389f8999f1f9c4544ccd8cda221249cc939130e04e2665c39f199324844434cc78b8a19543114cc5904a21aa642cc851379330e20a849299830c4c1c68368997f197465ec91f110932ee278877c99730fa41944cb78ada019a65ac4bb0ec932ce4848cb18cee2222657c0d30bf932b62088066991b158c6464cab8b8a195c3104ca9857e09c2653c9fd14ca27a2652c7710ede15bc3fa806699471dc43b7856f09a932562ca8c94994320ec2ca8084993f0a1c3da4c9d8f721e7a64dc81d0f6932663e0879c992f29a451cca791471325617180849927241c4644c9187e6236c44a4c8f8aca0abc0334c8d8aca229a645c86f078a1a72644c82b12022322643ca2f190b29b452c4c8396b2030c5c74c4d989a0012640c0b70bbd31fe22b871111a131f60a5869c98f725145194c798c52187c61c4c77928228342ef4c61800a07f46304c758baa174c00c4c738d8e019a638c40f18b931be1908323003131b63d787b5057615940334c6b92be31a602989539272254a633c933000931962a287b298c70014630c053126629944a84c5f91fe232a62ec7ef0fda019a62dc5430e161a6a62cc31507fe0f4a62bc7cb18ab0fcc44a4c5389e2187a628c4bb17a113a62748c4f8a7e12a2626c071126e299c4af4c4b92be01c2624c94314dd311e24f87ac988b089c3be4c4381f6188a620c4f1187f08b43be4c3d84020d2a61dc0d90bfd18e631c8bf30c962f3231cc6350c722f4261ccc3918762f7c31a8be2987719043178bf298732fac5fd862b1829) (ReplayFast.packedGroup 6 0x2cbc74f8b2307b610545a187c10d521d8444d8c49989228c2499c095012621dc5a3844912161242270cec313022cfc4998941149627cc4ed897b03de2cdc75d8b3b0f723aa458781fb05ea13845898b1f0ce619e45978b0b11f606d41be84731d6b0f6c752c38d1d6918262d3884889c307e40f982f50c523b14597865d0cd219dc5938b23161612ec01f85090a1a138430485a31d4a0df40864ec591f6169c4294ebb93022cfc3ad8ea1164e1994585865d165e06d432b8b230cc22c7c74b8ec3126625044f9897b03de18a47548b0f03f607e40f9803f06fa2c4c2868111071a168475d4ea9812a02447544ec393022cfc0f7875b012a02447628b3b1d422c9c3308b1f0f1a3b0a762c09501221e1c761cb0f1d530e5c13349818c5224cc4a08a5913022c6c0f78e878eb621cc43a8b47164e3a1c73688811d3b1e0c7544e6d86de0dfc7368b0e9d0f23dc47c8b3b165e209437e8e7591a62322736c095012208b412e498183de02540498875164e260458781fb0f162c4c4398b470892363c1c3849101f6234c58583831101260604a8091045a0e3c12e49339d3a2cfc43a8932847308e423544e1895e138428449738eb62cdc04b80950126016402b8b43100e25b446988eb11da23544748b2f16362d1c59d87550922231c434493d91da25b2499ce87161e07ec5898b271cda0e2c5938e6d1d3a2cfc7438b0f03f629ac51781ef166e24f4591893316861f047278b1f0cb62cbc35488eb112524ce0f78a2f1d0e2c3c0fd81f903e63a745938e6d127a2c8c5858b3f0f162c4c5068b370c5201dc02c8055151e25cc19f80df002a026405480a50a9224cc597865b163e393c25d87b70f72177459d86a5123222ba499ceb7158a2a2c0438ec314b6250c5118981096a0014499893512a2014c35581b116561a8c37287071cea1ca24c0c7610bba1edc35288ac92e728bc74e8e87161e07bc0fd8b271cda24f4591898112e62cba757c5cd1655260659f8b370cb62c7c72787b9167624647554973966e28bc74e8b3f1d0e2c3c3c581ef03f607e45938e6d127a2c8c75b8b0b06de2c4c3148ac51516021c7618a5b14c2250c4a389dd13023b141ed84151d5e102c58d80bb01822c5c0da88f900a611b42398951085e090449a810f12e603c2762c313069924f65858b27161e2cfc3c58b130c52176432a8653163e2cbc7618a5b14c2250c4a389dd1446260449e49778d4a12ac300496d8f82225249ec03f06de2c4c5628a8b010e0e1c1898b1b036a23e4088810f016e026c1a683db08da11cc0c582e901e225cc4bb8935127a25b44b080c900e2058c2ce872e9d870dbc44088f9070e2c6a736ce87161e3a7459f81fb162629ac51781ef166e39b45a187c11d86194c59788eb112a0f6c75a4ec39d862c8c74f8e4f07b62c7c44d865b0d522cba761c6630cb22c7c7278b229cdb28343148e6d1616198c32c8b1f164612ec76180b70bc13b0e04980911d8303ec0934e6d9d0e2c3c74e8b3f0f1607ec5898a2f141a07bc3148b371cda194c5978eb51d5e3afe05b8ebd86260d2a75ac313068d3abe1ed84151d5e2c6a736c1050f1607ec58981f303f207bc3148b231d3e0f6c20a8b1b1d6e3aec7578eb5165e2cec32d8e6c9d772b1c54780b71d4a0d2c24a8eb9862e0c6400c4eb78f8612f43b04eb58f1618a404b80931d5e2cbc48c865b163e12ec2f186a51d6738f43aa4eaf870606d447c888114b629844a1894713ba2604239824102213a7e02a8a8f068e0d3c18c80de9d3b3a1c58781fb162628bc50681ef1d3a0e343148eaf164619b458f878d1d3d3ac648988869d3f2cdc3b087b70f821ee45a18b3b1cf63a7a757c3130bc23ab605b834a9d57025c04a87b70f7238e2754ce8516753a767438b0f03f62c4c0f981f9141a07bc3148ac51516021c02a8a8f1d3a2c7c33686730cf22c8c5978b0b097a12d475285df0d56014c4a889351266001404c80df06263a9e1c6834a9d4b2b145458087017603046314e9d9d2e2c9c3ad8e9d1d472cec750c8771d0a2d1a74fc913114d3a767438b0f09762c8c74b875f03f62c4c53581ef0eb6016402b883f100619a4597867100e62b1c1c6831306960d1c2f980d307b6040c6a18e9d168623bc44a4e9d80ea01cc205841508ba3a6e47f88a69d3323bc5a186c3114d3a5e3308657163e12ec5914e95812e02543db87c110da246c5a14e938f721e0c3b04e91835e02fc085493794ce24da747c09701223a3627885249d1706d42394e89836631ae63580709d0f07bc04a8091045a0982742c097012a016402b88251cde201c4334e8385420a6c2394e819ce6229a73fc3a304cd39f604a809306ea38cc58d4e7b8d862caa73cc0bf065539de06185e09ceb237c5a34e738d7a2caa738c37507ba0ca2737c097012a24046624e6d963e1ee47274e6b8e0e2caa734cb47167620944344e6792a2014a732c4491195398e71a8b3e9cc307ec65a4e5f912e39765378943137e0caa72dc6631c753966221848e9caf08b470a4e558f0a3932729c6290cf22c2c728c0c30bbd393e3c48e4d89761d82725c875167d392644a83f31c8f2c6c722c9111c69390e3c280c31c8333d43b04c67926a319a71fc6f31c7538f63798b2a9c7721d45934e3990da2cea71bc783167538d64398b469c6711242484e3181860caa69ec5cd1a79)) (q (ReplayFast.packedGroup 6 0x94c42985030bb93bb604980911dcf03ec1c8812e8dc303ec5854687824a016402a86e30de61b82092cb271d92016402a81250dc61bdc37041259dce2c9c77681251c961a943438ee591fe221a343c3990d0d251e762894714a53b8602b8a8f03ca084a343cb23164e2c2c33e8ee506de394c0618a13128e270c195839306363b82092c68710e10476092811d01693bce14e888701860eac5854ef181863bbe1c68b129dcf2c9c3988ee69ddb2c9c773cee71c9535ce6b98a5a9dcf3b8c7734eeb83f61d92774c2f504a13b9e03b807300b2015438b86e311fe2212772ced516253b8e39988849dc32c6c1ee8b168d0f1a1c5954ed590ea0e3459f4ed380e60154767c0b3029d38be03b807500ae232c45487af077e0a240f58e2f0f593b3604b8095103e1f844344ec785ea212a755c629012e024c48486730eaa2c7c3528e969d4723bc4494e9d8dee1d5274bc4bb0bb913fe4538b42853b3a5c27f867916162cdc7648e9d11a623fc5a187c105393a7674b84ff0cda2c8c3398b2f09c22cdc3ad862900b2015c75587631466251450885df0d4a1aa45a188a71d42200a74cc095012239a274bc75b012a02447508b3b0f0e2c3c734c3971c3d366e2ea814c89ff13fc58f4a1f8d861a6a4decd9b0ec524d61e2814c89ff2cdc31484e1126a2c8c3ad805900ae13fc76e8b3b10063b2459b87b90ce22c2c33489bd053a23fc73d88a6937b2cbc4698e99165525ce1cb8368926b12ec2f08a11128a28cc7668766858b138459b8629016e0b145858935168625cc59189bd0cf22c7c25d85e11422251451987670f722cec4898eaa937b2cfc27082c5161625cc59180b70c52392c5938663163e1e2425d8d94926b1f0449a8b2312e719c432c89519c762cfa49ac629126a2cfc4a88b2f0cea3b3c58f49518c5223ac354889314de250e4a18a0f0bbd24d63148ec70cf22cbc58f86a909763b52162c0b709c21d6c3148097012a016402b8055151e04144b989bd143e2d0c4038e69167e3b1c5978e9d053a0b144368b3b0f0a1e1c58f8b0f0cda0394231c3a3110d0b1627082c5164e3b1c59784630d522c8c3368b1f09ff1e1476e8b3a88c70b145938ec7165e18a44498a6b14de25044a18a21141e28c43b385df164619b458f878509fe2cec39389070dd22d1a162cec7165e18a432b8e9716461d9c3548ed2853b2cdc2708ec7165e2d0c3ad86290ec628bc5188941128625ec5108a4b14de25b444981650d521ab4591866d0cae2c7c5938ee11d462b1454580870b4e3aec42482c5053a203c4068053168e25444858935163625740da846300e2042c0c6872c9dc32d0c59b8ac51516021c76e8b3b0b4e3aec42482c5053a202c407880d00a62d1c4a889351192257437280711dbf06ac3964edd8eb63a8274ecb43012a234c4778dff167539a65a1805900ae1d6c4038097012a3a7446988d511d239a274ece9d1c693b6e04a809106de387a74ec75b1d3a02540498763145e250452c888106de0e0458d8ed98892122250fc9bd12e613843ad8629143e3b6c59f8ed911a624144808b1b16760e043c18881190f321c3b14ed98eb625cc50f805900ae3b6276dc05900ae23fc76cc8a91d0a200a50fca1f16553b5e11987809da308cc3be4a1f89c204144b989bd143e3b4405b862900ee01cc02c8055151e22ac35285f31646037c00a80a9014a152435187171c6a2cfc74b8ed58ece3b4e67985e29da32cac74ac6bd115538e60da8db2943f2cac4b9875b00b2015c50f86bd1232200c4564a1f91a62cdc5a38973020a1d6c314807700ea016402b8055151e2cbc71a8b3f1226245c59d88031636203445681b50d4a17cc07280df002600540548319014a0a2c2a483d70d462c5c3728729143e38a24dec973166e1edc3e087b916862cec4de8b471c72244c747c873167d3a1e2a486a29c7325cc3db8b370f8222a45a149bd920222a24b9c0b7166e18a471c8b3f12e61edc3e087b916862cec4de83431da629644a08a0d10e62d1c74386a50be6177c5914e879202229a4dec9731c722cfc1ed8105016e13843ad862900ae01545478b1301ba0dec0098331043226f44a08a59166e1ee459d8e951d0d25ce71c8b3f07b6041405b84e10c5201545478973162603941bd85f5066227044a28a330ec61e2458f8e8f1c7525ce1ed8343067e3b443b18a2f146225044a18a5914de3b4c4b98b430d4a226a769c4151d0f3a1c58d4ed1812a02443c58267161d3b3e72784bb19e938e608280b709c218a403b805900aa2a3c71c8b270cae3a5c59180df002a02a405285491d9e1d9c51989451422178c35286a116553b3e59b8ecd812e02543db87c10f723b3c5a14e3987b62cdc04b80951c723b343db87b91d9f2cec4f1c91310d925264a489e29d9b0f6c71c81051d9613847668763146625144e0888707b602dc1b7833f06622c4a766c75b1d4601545478785163e19b4072833f110d3b2e47f8ec990ee2d1a71cc0b709c22cdc3ad862900b2015c5a188070f823b1c5978ec3164619b458f8e3914de250c51887630f0a3a8a71cc097012a25b446988ef1c713b0e3548ec30bbd3b1e31486730cd22c7c59184bb19ea1d9a761cd8911353aee2d388ef10a513864c08b3f03de2cdc04a80911d86138458d8ebb162607ec58783a904cd3aee1cf8933164e197433286571d2e) (ReplayFast.packedGroup 6 0x284e2818b37024a015c02c88871ca62cec4028ea111922cac5a1812500ae01545478ac700b23b5459186e30ce63aac599876d0ede13545098017093a084c779c2570ef93aae3398b1f1ea633cc7554ed58d4a19a42f8866d165e1db458f88ef16663d0c6248f52946329745184ea19d923dda729cf77012e025443588251d91140e7bb850313c63a82281cf771d963ddc4438ed50a05284e19a820918ea21c2281c6a5024a3ddc59586bd165e1b0c59185031666221c1b78b3b0c52181403a807716263bcc45487b71f0a2c2c33e80c31ca6284c51489c31f0e1dc4288877d0ef220f41ab88cc9f0f07bc1964f858c52015c5478ac700ee19e41d583ad163e2c6c587879305ea3b145268a5d141e177425587710426005c0f084fb0ef93bce1b78b2b0d862c8c35283db114a1db43b784ab03de17745098a2913860ca2281c88706de2cec59b875b09c20a743dc838d1626030c7798b0b163619e41d688fb163e2c3c6f482f50a053dde5958125164e17347bb8b2b164e17340928f7b10e125f652e897c9ef73dec66e84a30d453e0e48588889f03248444249f594ba27d27a4c6551e913dce59786b916453dbe04b80950f6e21b2637c8710f5a1ebc2a281eb18dd296e52d8b3b16561734438812518ef2094468835d0ef5296e59585cd0d4a3dbc3148c770d721b0c32c8655165e2d0c5858b1f11d61e3c7c08b371e8629bc52e8a5b11020dec7b94f819c6a2cac63b86c30d7220fc43c8125105e3dc4468844912613dfe03980551ef131de59585cd024a31dc07d862709ee3df666e887099bf337c2824cdd951e2b1c66e4f7b80e6015418d8f79863e053263bcb2b18ee1af47b788790b9a049434284f11eef189c4388f7586c21df263bcb231ede18a459585cd00aa01643528b430dc6196c32f8b1f161631dc7b9cda9162531de3c788e906f6030c4408c7714b13dc641788c89edf049459585cd0c4203fc30f8a8f158e13dc00c8f6d863a21c27b5c4bb0bc53da65478ac71d7221c21d3c3a709113d9e05583d29a0324046804a338c6628ca7b2c097012a1edc3e08867103a2cda7b1c65111013d8643a8877167e24245a34f5f87e6225a668c09701223342527ca51149d3d762d3850498df31bc1444f5b863221c24f1c7f1012e02544f14f598b8a187a7abc20f0ee133b65098ced06553d5625585dc9ea720944178b3b166e13843c28f2c99870254049839f1985175e00980170bad3c3e4258f0f08d5260659b87b913021d8a4b0c96100e13d464128449119d35ce0da88f90e5235cc4404edb87063b6c5874f4f8f1e39bc59d4f4d920a3782513ca29144d3d262e28c529cd7114c7354f438f76224a7a0c01502963a1a79fc5c71e6f0c6c4384f3583de1dc2796c7b90ec53cae64b879e9cd739ac18d83d31e921a3c4384f2990de151463283cf0d453c96265876c9cd70c6c4518e6b12122cfc438805900aa386c71d4e6b9146016402a86e30dbe25062e388708bcb209449841258d4a01cc56386e5024a39ac5938f251e523cd459d8f37167e3d0458d8f2b071a0c4c7a28b0b0bca1ccc4628b2f1a8618dc7a181031442034c4a0834914d63cfa2f2cf2b06263cdc59f81251ae217944384f2b9e823c94795805700aa10a47968b171b0a0c6c3458f499da621c2796cf2b16863d0458d8f37167e049479a8b3b1e5239ac59386e50d4a3504535894114423cb47a487270e52169c0da8b1f16163d2e3368f469e9318a431b8b0b1e8f0e644454f45812602441d286711e293d0e04980910e4e1ca42d381b5163e2c2c33683a51e293d067928f371e7a2cfa79fc3db1e523cac5a186a5112d3cf64858095012611241c984909e7738845874f3987d2225a79bce6b1c753cd67928e6b164e3cd44838e4a9e6b3c94799c097012a3312798c94114d6224a797cb37103e21a2794cf2b168604947948b3f11d63cb67938b2e9e53234c7958b431cd62c9c0928f29111219a459788f312662c6a794cf2b168604947948669165e23cc1c98b1a9e5739ac092807700e61b0c36687129e53234c4424f278d722caa792ce6b024a01dc03987170d721c6278ac0d9026139ae7358f15168e049437286a510e62cfc32b8eff163e3c5c5858ee316862d1c59788d90c9a3c6c442888b12420e3458d8b13036a3c8e1f98f218e523c7e44b8f1d9a5a288278dc88511163c661c9892c9e2f024c04880fb073204ba78ac12500ee01cc36186cd0e293c4e04a8093120a38ca788c8f50b4e192c3934f0f87b61edc4544f03816e3c0a4a3c947144d3c2e2158f0b10953c362158f0b9016232a784c0d306993c1e049809106de0e0458580fb0cb204ba782c0fb1a353c0e25585fe941b07ec3b146878956148a092c05900aa049434386fd0e0e1b6a343c687024a2c8c5a38a0d1676025c04a8873167e244c77f8885110e21b474c8b1f0cca0e343db87f1161e2c2c5898b330f1a38b2517c097012a244c4354a0d80b2015451786db024a17345978b4716461b943528a0d163e3bfc7474a0d91c618fc71e8a21128228344398b3f0bba12ac25d8b3310e23a643b883131dc13c063db87609dff025c0488efd89e219842944efb8cc2222a77cc6431def06d43944ef581860cb271ec63f1467169c3934a2f9c7a04924a2c1fb0652339465a450389761da45178a33128225144d18a4b1422))) (q (q (ReplayFast.packedGroup 6 0x6201dc03b003100e601c8018806b00d400c407d80fa006201bc0370031014e4eb805280e3286c03849939436264a4abca4712ad24ee523893a800b295c00249af94ae271a4b7ca5712dd253e52b894e935b299c4ff499b94ce26ba4cbca6513592656532899a92b729744ad41df94da077a050ca6d0141260e53689cc92c729e44b1496b93ca27424b4c9e51305126e514849a854f29441534583940a160a4b2ca030b05126e4f3849a854f26cc15341df932e077a4b1c99503bd02864b480a092b725ac050407192ca01c24abc96300e1014e4ad805292ab2554029493b92ae014a002c93b000925163c6894494271f2c5094e09802238226b1c0931ac53f2601d8fc89e8317547a04df5923637d2748c3731d2137fe04a8dfe9c5f23fc7174fc780763f1a7dac31d1fad39f61c88fb49aa30c546a84de5921e3792650c36f1cf9259e325896689cf00ec65042f9811a0be217bc08d05ed06de04581b68377022c0dd41b9811606e2063c01f018d032600f80c883ff00840ff40f1805e03c210fc031043d0886018822089cb00cc27344c18066139225fc023097d010601184c0803b007402045ab811e16aa2d4c08f0b51010e00e80429ff30aac7fc4ffd922e3ff281ac0952069330e48b8cc29f5f025c7d74f178cca3c5a766c9011d99382e0158e0a9c0700ac70145c1812e170227dc03b09f5136601584d8809700d402545c3812e170a2ddc0970b7516fe04b85be8b7b025c2de40dd804e0372070c02701c1037e01380de81c7009c071430d812a0c32185c09506150c4604a831083a3024c0e841d78126075a023c035008d012601a804899530a4c65441d38126074a64ac03b1929040e01b810289ab00ac26a40e5804e0392187c095061d086e014821a83ab024c0ea44db8056136a26bc02b09ad137601584dc843300a410c42158052085210bc029042d084e01482129fd3024c7f44ffb804e3fea7cac5611f29108e0158422a06b0aa41875033836a0dcc236503182f21b8c817c065085140b62a1869aa05713e43c050298eaa1d3c0e78680a04f150c3d650258b2e1624435502390ca162c43650218a8620c43d64a3f94a228fa80fc21d09be1df280ec7ab0d41406e19489bf94ba26fa51dca6d147540660b3848ca02f161c3bc4a6b94d6296280ac19d07a5404e2db87549ac722a46b188aaa0231f8c3f28066a01f09fc1e8495d92ba01c2806c2af0515402e0d3872e892f142c28684970981402635783fb112d401e0f183d092b3014c50d8958a00b1eec44a474b8e9621b27f1cfe31091400e0e6848e926f24dc00250018d4a1a6a4a9c05312a626da4f5ca5713d53ffe05b832a9ffb10144544ffb814a05a40714ff983c608627fbc1e903ce0f427fac4df0ef129ae5368a6b11293fce41788d09fe3202c4684fef850e0f427b3c3231ecd3fb638388d09fd717344384fe98322059c0e94fe786363f6a7f2c84b1fc722547f0cd2d14953f7e267876c9fbb0f641e8816b18d936863f387ae90031fd46d047ff8ffe01944004fdb845a0d927ecc7871d8d3f5e119836c9fab018c03088029fa7171c36188ab1c4a3f4634d82bb02d632340334fcf89de1df27e6c19f034632aa7e5c2f5086211aa767c31b10e20f441eb84511d9d3f2627d85870b2a219a7e3c45119293f1636b86d500cd3f0e36886d300cd3f06241847906c93efe0318065083d3ef60d1845c9f77241c4424fb98c5617727dbc34b068e05d406f4fb5888e03dc1b34fb397560f8c5e04ca399463ec601587709f5f15ac2dd4fad91e63d7a7d4cfa9145e241c4128d01110a232c38886110efe35de01c8d769f5720b422a88ca9f531c3c6444fa7804e00ac2ff4fa587ba2eea7d1caeb01093e8622d88cc9f3f0acc20f4f9d8b8a195c2fe4a2f904a28ba7cdcaff01093e6634e869f094e15227cbc16b0d412576532895c9f2b127c2a44f93981219b45e74f91804e05d46c84f8f804e00ac3004f8d91a2232422189309f17140c59f897990ea3dda077c07101de258c52389789f130dbc7894f878bba33cc3b24f7b88a60db2765c3cb029933ae67585dc9d7323fc4644ea18f82224a735c2f510a531be1a087708a07140c0928c6f1cd63a8263aca8f158e3ae2637cc6f1d96140c5958f77024a015402c86e30b8e21c47bd8c750cda222c7c38ec898eb1814563807709f631d43bc4f7b80ae01642a286a31efe0f3c7948c9b101131be2818b2b1eee01d402b8a8f158e3dec5a187e70ede31bc63ac82f1d9131be3bd8c7518dd3dee2818ecb16563ddc092805500b2223c37185c710e221dc5a3882f1ef61de27c3cb2b0a06015402c8ecb0dc6171c4388125105e0d444684f858cda3342765c5031eee04947658ec89ee31f2c25d8f3191263b566c485dc941f29745074ecb92123dc2755c8491e62292a735c8ff1ee1140e2818f77110a3aac59b85031d962d0c59d87bb1eee2cac35288d31daa2c8c35c8b2f11160dbc7648e6b12162c5c58d83e3113229ac53689db1d320e645878b0b05ea3a2a76ac5031d9601647bb80550bb23d843714c7583c231d2765cf771d962212509c8ef0f0a394c44945039eee284c2818eab920e3b22281c05500b2140c50987430dc619b458f85f111a62d0c59b80570d4a2cec4028ea10f761db4735890b16662c5c58d84e10f0a3504729cc490ec5) (ReplayFast.packedGroup 6 0x45a607d83671a360dac18e831f0bf2127401c51678cae19c45aa516589a21dd28b1c0fb025945864e18d5f0219457e26885f8a2bb0ca4869915b83e2318a8acc4cb0bf1455e062832ea2ab173433290e4a2a702f42ef44b192ba12c46255151972620345ca514f818204428a6c6a507b622aa8a5c8ab11521ff463944b19cce12c449b49ad8a5e26b462551499826203460840f1a1fe43ba04fc09f01e11c8e4e18d5f19f227044fb80c30c8600fc25d8e971bda1c8c286514789561dc28a2c77909ee328a8a1c95d189625840028e6721fe12c28a0c1e70511345e0738d16a27f447462e8deea27b0f7488a513b99da177a89cc665215d44de18e831f140944d607d8da4a267173489882330c4e1c148864da58cc63692898c23309f24432897c089011a094a896c95d1896399c87f84bd0bc512c625885dca25712ac3b9512996163c5c59351278c56177a892c4bb0ed1448e55887e70fe22ad44068ab6a24330744068c1aa23f2f044068bc2a23b1b246f8511b954e2a44881c3ab2205090e4248243109d446633c8884a22f212c42482eb20f5445606190331ade0caa13ec27d0f5d444e1ee81ad08d944461f3910f818a0caa886c011001a00e2885c7eb0ee5442601f850c927307ec3b442c9859224e27e8c8ab114e3f4434e4fd398ba22a27cbc6c31156229c15d85c71f1e3f4c7cb87e70ff6019c0b581750d42180482bc58f1f293e5e36188ab114e0aec2e38f8f1fa63e5c0ba8067191a1a8405290569f2f0aec2e386c31f1e17f4300866d0ade135c033849f1f2d441e15b8212a20b20743bc51038cca2222880c4ab0bc143fe35586a718d143f61bc90d299df33bc2f150fb8976283c2ee50f9818633c487750f78d4e437a87ac78d196943ce2d3864d0e4d43c607d812aa1df190c72850ed81862d22875c0fb198d43a62d3880d10913c0e6b28d6b0eca3c0c19650e78b8a1964872c0fb0c41438e05b83dd0655438632c85f8a1bf168439350dd8956436e3b8876d0572084a86cce1d0b75435e17a846aa1ab03ec1b350d387ca43460fb832883b7094c12881db0441433e17a8ac69c1f1f9c7078fc5114d43361c98bb4a19730942d38bd49c1f1ff445482b7055a1dcc3d787b30996164470750c989563cd2863c1790db543168628be30c5a2f42862c62b0c662f2a861c2f506e211aa860c139018e25bc4c450bf8b2a13ea85ec2f51d8942ee2e484cb095142e62c385baa16f0bac42850b5887210dc63550b392a60be2153c1f907be0bbc13582a6a16319c4857c399111142b60738366a15719c485150a98b4e142a853c08f01161cb2852d0930dae1b5462e8cff11513e8e5958fa2a1470eac44450a190ee2e2a84fcbef213b21dc5ef509b90ee2fc284ccc23212f21dc5fa42a78f8a0a9a84ac399110d424e45388ab08323172848cc8d095215bc2b688a6a11f1a9c25e85dca11b20bc5fb508ba1160dfc1ba8b66a1172dac1bc8b84a1130f7456d5087981a30043748bf0a10b09e43d850838e1e1c4400850818b12164c294507f96d61e1c5e1507d850e3f7283dc5a50b3e31aa83cc51b10cd41de06d8413069141d60ce814ea0e70e0c01f8252a0e3308c3c58b80a0df134c3b9506d85ba0b840f6506b84621e02834c28720221eba833d0110f594196041858f20c71ed45658288a0c300ec01b8622a0bf16242e0505d836a1caa82dd05520b330ac3e08c22a0af06740a650558ec2308a162c2c5166540fe81f8c250f8230727d8c0291f61414e2d3803f0a15414603f8716a09f00a4013834aa09b01f403c8716a097172443850498342040a823d0472092192c3288b58a0932f443278b50a08f30545b0864d17b14116261852298af3b0c62b50438f0e1e4460f5041862e21c2025c091009540fe3dd87cb183540f63e58c029d873b0c5f9863d16b13fe67fc8ba4a07717fc0bb85f8a0730c6481bc5cb10e12bbe09286c115dd40d607f83669ff322541f48b8c9faf0aa43d74ec38c6a193c5aa4e11945218d452e44c7893e131c57d4aeb80260c645754d539e72224c3e58b9098af30545fd863716c12c1e1f487cb15e6363444a4b03806e00e41b54aff807600e43c04afb8f5a2b2c4044abf83c62afa57bc39916952bce0fd8cb895df1a243628acb00cd2bae0698ae786960d2415b821495c7171c2a2853d0d122b7e26b85f895b70dc456bc1fb06512b4e2a284a8959f19b44454acb8f5a0abc3da4ac7836a0df42394abf8556084a547c62b1d852a2648e8e1093031e0c4c04a7991e2315a00ccab7003129765538a5c94af2a8c52b4a51953e2942523cabf148d28a65568a2894372aec50d4a0595862812501cab5140527fe55089fe93cf2a5c4f349e5952227924ebcab113ad274654a89d0939b2a6c4e649c79556271a536c43d1aa50216547808493672a3c4d94035804a00d2533c0291ff129961689034809700940254047804a011a024c02500910076044801c80870224021401d805a0072021c02d00850216544808480230044042400f801e0212006c00d0109006657d801894bb2b9c00c4a5795c60062528cadb0031291e581801894532bbc00c4a1b95fe0062502cb070031280e57b801893ff2b7c00c49e795a600624f2cacb0031275e579801893a32b3c00c49cd95ae00624e3caeb003126ce563801880f701ec00c407980f2)) (q (ReplayFast.packedGroup 6 0x3b2c95b52d78056009402f8527238214aa96ac1b51ca236bc39452cd83f62742964c313152d4abe36189c69d974abc003800900163b2c52392c911fe21bc02d805f259a232c2cb883b010a1c3436d8fa70cda13ec44392d386a61df2968c70d138d4b36003800900163b2c52392c903464b34967c45901094b360058009000e4b2e38589c6a59323fc75c88cd05c620e4963c45b01094af641c80849d974abc3528aad154e21bc02d800b0012017c003888f0dbe1b8c7d3866d0c5219c455089e51f622ac476586e50dd22b0c95e801911de1f2c2d38785112629c45398a4f144e2124397880b036a23244858a50a57b241c95e52c587e61cbc78e889ca587110c48588cc9d972ab495786a500b6017c44786df10de1b8c7d3866d1f622a9c95b8aa1154e21bc02d800b000e4b0c3bc84fb01021c2c2c688d11d961a8a961c00b0012001c4178825207e006447792bfa3f628ca95ec86f0016017c6498dbb119a20b44158549010a066c35152af955a2a9c437800b0012001c7c78aa30c564abc52392bd257e2942960c4bb1f0d4afe1c9888712164ada95ec31b15360024003800b0626279c55186a911e635045378a0f0bba43bc54883991f622ac425d91c913fd4aee25e84b518c54ae63db87cb0ee62ac2957caa7255e4ade43b8ac2a56b20c483152b38b1e1a82958c027004a070c07b8126a55f017402d88ff11560c4c18d89cb083d4ab643786571f4d4aae38389c6a553065c0ea52a783aa049a952c65324314a8e0fe8762a5431fac3f48066a53f0e9494ec0d906914a6e0318061100d4a6620d841d00cd32de45488a70836107465b4dc39152229c3b781791b854a5e7cb86c31156229c206840f0ade019a94ac6311ced4a4e0a186a0a52318c40618ced0bc14a3e2dc8528a51b18c4728528b87a60ab41ec52898bfe2fba943cd5707ae0b6c8065285841e1dba941c2f50f222142940c1fb24ed49fe43880a7064200ea93ec787101a1d8493dcfd924f3359452543f787ee06bc239527794621d8a571c5c7246a1ae48c9869d15c61a8293ac45307a112fe2a884be94532cbc007800d145131860fa8c60a4e70fe43eb8894a4e30e341b25267806631a4933526f8e1e49b641c88d0a4d7242c881526992223552933c57d24cb063c6255263845a0e5c131526181720caa92fc3f306e6406a92ec921139535162fe85ff02f23512656d0771959496e0078011006d49660e78130a4af13543ba5255903a1dea929c1ef19714946013802b0c05493e3348cd2a49b134c3b64aab8d7a2cac555524b811e02242868b1c95572aac7e15249839e0e44098524781460372642cc8506550a560ee829504e549163c18b76a487248c855524185660c3291fc7cb109143c60e790f092d725ac53a50f1872243c291ec3731c6148ee48a8884a4730aec20f5237893a135a91ac5c70d7217f2919c7871e5948c635e8aaaa45f1b4c4554f2d83f63cb2916c3771de948ae3398884882f424c3698416a4531bfc37d910ca44f00b40188af103f6093a912c0c31bd9488e047808d10a1488604980971eee1d5269dc7fb1a75487689781fb166106ee0c081baa4274874909521f804e00ac55186cd0c0548760498097024a1d6290dc6cd243317142fe5217839e197c77352159496212220bd0931fa6105c7e152138126025c3ab5211954e2c9c6f98bf0a41f094c12782c105f128260298a08a2af0f9c8ab520d86f20dc45e250d787ba435a905c5c522bd48268448c02a40f1edc45652058cce1ae42e3915ea4070df48c351ffa3fe480c73386ad0fa2224a901c6af07da225a8cac31d2329470e2d3864d21e6437c39686af238548061788852a3ff0fac8fec7d3112947ee78e8892a3f30df40da8470a3ef17e48fac49f0ac2135a8f9d1930c0145f6218917ca3e345bc79c51ef89a21dc28f6c949145547ae2cf85a5035a10b463551e98b4a156c424512b83de44aa8f3c1b302c61ca28f2c4d123c1478e05b8600a3c3171432a85f893d725544f58496a3bf19642fe51dd8b8e1b0c2fe519da33a06e28edc7d1109147662d38b6ca3af363479c51d586ee38c28e9c5c50b8e421a8e8c2f10fa6212a8e7c64d0a09473679c8f1d0e4d472e047907aa27b0dcc89e44e5807e13928e4c67911151396884850b095a13928e3c31f063a2942629c66118a5471621890c387ba430a8e1c1ab18d547062c385bea37f0f6c19551bd8cda457a8ddcf9d232638928d0d1a10d3546e63ef876ca36f25bc06351b58ee646ce55f87b2a36313dc50d51af8baa46b618f8870a3571fc43b751a98862469e1ee90328b47168c3de8848a34b1e4c88451a3a3261a828d0c19d0d41467e0db919d92ae26428cdc72d0aae1ca28ccc2350f01465e073810ca32b08bc1b2519382d2029406e50a99306276a164c033005a42a456e418986560ee41db80bd03120b228c8c7e7115907c60f8832c9cf30f9c73c518f92fa288a8c6c2690f5d462e1f5889505320eda85bc815216d46262ce84e30a15461e218917ea30b03440bd51838abe16ea8c0c5cd226945fe1f1917d836a11b28bdcb13001a004400789e6a2f31aa45f0517787224352283c59d09c6141a8bac3b9065626fc4e746b58d6a24ec50c5173801e27428b8c00f143545be5398a270e51437e35690dea2d319648b4516d989222528b5c59d0e59) (ReplayFast.packedGroup 6 0x3e3c551911114c6252452f8a4f25924bfc9558019150e017402d801b153e107c45687b71092212c17682f32396444e2179112a1fb48c4556930b263229646b580070016002418d8a9b0626279c4378f8f154644449758a912592017402d931b083e481c87e531ba5924aa64828e64a1fb48c4556930b2632298c4a48a5f149e29646b580070016002418d8a9b0626279c97f92ab00322b5c50d8a8700362a7c953839513a20bd486b90fd10a610b421791caa54f48c402d8027004a4a9c09392a911a14a9e918805b004e009422d835f254d4bae4378f8f154648c4556930b263229646b5800b0012001c56b8a1b0626279c18d8a9b25920dec061832b07ba4c5c528523186260c6c964805d00b648c497588ab262e107a975d2c912064bac5615319801600240038ad714364bfc98c5231a4624b22987c47102ba11aa983c90311914b9e0ad85dea55f4abc96444618016002400392ab00322a34543801b05e61184887907a87870f0c14452c9801600240038a4725924b9a981c6f711994b260058009000e2b5c50d92ab003223a497f886f26062ab498992c914de356c44088730c524c1c43a8ac31522297437e90e4a5934c3c0058009000e2b5c50d92ab003223a444a83e925914c0e987800b0012001c56b8a1b2556006447492ff26164c0c4498a6f1ab64c669898880a62f002c004800715ae286c4398875158629744828f4d08921c4438788cb1076021298ac91d11554c1e0058009000e2b5c50d886f0056009c3148649260d4c4e004800700160c4c4f38ad714360de454a837b15224c34528836f10e621d45618a5d089208b407d836aa62308a4222836aa5ff002c00480072556006456b8a1b0f064bfa987c00b0012001c9558019257300ac01492b8a61b002c004800715ae286c1ba92c8a617002c004800715ae286c437802b004e18a43209306a613150c04253078bfe295a982c2850f5d4c0e43792ad8016002400386a50d523e3c52b52aba55a002c004800715ae286c439887515862974412930325562342981c0070016002456b8a1b10ea29744398ac310de231422c845b06be189c27c8084a60320746be52ff9f622ac2967c6b9138d4ab60058009000e2b5c50d92ad259721cc56152ada55a116c96780070016002441592cb11914ab6003800b00124ab297ec4491a694b46012802925a14bee2dc852a99131c0464452f9905a20ac97bc70301094bd696688c8a5e721d450d52f190ea2a9a975c00b0012001c56b92e990e6286a957c86f0056009c0058009000e4abc30052d18612099a966c82d10560212956c8cb119a20b441592d10109453632e9123924635b256bcad7259132ce3bd82d306152b5e6598ad71522345e3328f4695af32cc9568aa3259a2b5c3308aa11f6212ec5584ad7800e00240058ad7148e453448a89131a2e4b5c4ff4d17a59a001c004800b15ae291c8a68915155a32cc9568aa30c86245c54f81b501860dcc97488ff1586244c00c88d3005212ec2d38ab11a2e1dbc52987b722462122966c02b005237dc65992ad1546001c004800b15ae291c8a68913122a245c54f837301864b3455092e9155a4bac44192ef13a21c8e0fd872306594bbe02e802500524bb6131826705a60c3a975ccb3255a2a8c003800900162b5c523914d122a2ab432180c3122e2a7c0da88d3122600641b992cd1542169c6ba86a525d2345c51a89c306560f6c78088ac9a2f21bc6af8a270216345c39652e9801600240038ad7148e45344898019122a32cc7d88ab10f0a27fc966c66125ad4536003800900162b5c5238cb3255a2a8c7d88885110e2ac431486610cca0dbc55089e50976030c8a692cd072e2a528a6ca35146e33e44e2832b229a178a972c3ad11114b8694089d0a5b7232c388870f089602128b1c027004a458a56bccb3255a2a8c192800b0012001c7d88ab115ae0dbc44588870c521984332865d11a62a844f28aad09760dcc06186a914a2178c18d8921141e2a6c00c8a6f1aa52b5e659802b004a2b5c765c66109e2149a56bcfb1156232cc9568aa3154212ec56b89c1138631ec67c8ecb25b62a541cb888b0c5219742f186a915594b6e7d88ab119664ab455192cd954212ec0fd8df90ec93b2e5508fb1156232cc9568aa30016002400380c31522199444583ab075a2a7c4e883f312892b5e7d88ab119664ab4551800b0012001c76580c31522199444583ab075a2a7c4e883f315ad3b2e7d88ab119664ab455184bb004a002c004800700520cac19683f303f6294454a8d2b0752099c55682e706121aa431f80190bc61f2c3c28a11149e3aea659c00b0012001c5538ecb25b6291c97092e515460c4c4f38cb313ca18c40618fb115624ba455b891f110a221c3398aa109764a442f083f3142a29444e283a9259a0cb2974c009000e002c18989e71d964b945518cb313ca030c96d8a4725c22a9c3e592e925220cac25d89bf13fe29bc339888511a622528b0d16106594ba6003800b00124b6c523831313ce0fa4973c31b139932ce1cc8ecb154e32cc95b52e590de19a47d352e1a5920dbc76592e115224b8e33b888aa5c3001c004800b1d960dcc1bb8a51152a4b7e4918d38a5b73b2c48a92db110d4b7625d8e40a5b73b2c48a92db11560ccc02e805b06360e4c20f52dba4623b2a96cc131025a064c0ea4ecb954e)))) (q (q (q (ReplayFast.packedGroup 6 0x4cdc95c8f3912da2adc4e68a03120e207c99cc45311954cde0da8a7314ea289c4a490330e521cbc21585a72712241c55b53178cd22424444442f8012001c005842f262e4b3c99c53178016002400392f1143510be00580070012286c9cc89e5153e2ab42178009000e002c82789e708c23ec4558835106ce0da42159317148e0fcc81989dd1ab622043c5822d152910be556800b000e00249cc89e5209e279c54f84611f622ac40128029085e10ac1b19317148e0fcc81989dd1ab622043c59336885f001c0058009209e4e6443a8a5d020227949cd842f26914e7648088cc885f0024003800b13ce2a7c02e805b111e10a421789c6a73711847d88ab106a222043c58fdb152910be1f985c5155a3ec45588351001600240038a5914c634b44a4896d2066280c9cd89cd07a20a1404285430e0a10bc7af539b80b6001c1d884311a82053456186a50e0e38929ccd3990cb24bc208cc35100b604640ea819506cd4e6600480070016016c0138025026204b49288193259e0752958ccd3122e4c923a3c05b004e00948588671026204b492881930e8e4c9448b81d488c30dbc0058009000e118455d904f13ce4ac44f2837727154ac69588ac308c22aec1b7800b0012001c43b8a5d271b19948b152b18012001c005836f08c22aec82789e725622a7c1b8938ba70e2a52958c36f08c22aec224890b271a4ac49c5538d86de112400480070016413c4f389e506ee4e3454a53979216221a9cac59701094e4e25d93918d5217729c7c877154d4e361a8836f1fb54e2e6fb88caa7131b94466504f86a2413a9c3c0250052498a230c36f004a00a42309385952a08b41315231a6fa48c29c1ca9506a221cc56184491fb54e0622492caa6ff1a6c2cb87aca6fb20d438588d0a6f70b54187537987224dde07d8d4ea6eb03ec32f8d68a58f1164963537391a60d440058009000e23dc46e88f514a22b0c5568f4d08924bdc38186fd11960b841b2836d0722040a9b8c07f02054dbe0da80c302154db608c81030cba074a9b5c2f507e63f929b4c351004e00a4753536785ea11ac9b2c89526c734b44ed536186a21e041b6861b25e14d7e48188caa6bb0f6c54f805d00b610ac229845908b611b42128085036a32245564239864a298c4a48a591ad62a7c0058009000e274443c821d26ba10ac11c535d86a20d941b680fb075d08e62298a9b07ba08e4738535b921e39929acc3db065111861a8836f06f211829abd33311254d562bc85aaa6a71f2c72752b9a57222729a8c88515754d3e1a8802700524d06205834c8d2f0f6c1a8800b0012001c44e932d12da1edc55b8a03138e207c468870d0e16021499e82850d2e1ec297bc70125ed4bd60058009000e19243178a9114ba4d0437e92f4a69b244c442534b85ea169c42850d187de434214dc29b08d54d269868a46a68f23cc3548f38a68b0a141ec534391f623e455b8fa9157525d66348974a683197c0138025038a03e4094533f93b634b47af533d850a11541ec533b87e6236c235515b83ee456a887c3f1221d4ce601580270ca617142fd533784c62a5299ac3f301861aa4321913aa6672ab4955c00b0012001c95589c6a6631b9c8b5532f8cae4b6a676c0c30c6233b4728532d91e21f2c44e4f6b8c8e3daa995c65d24754ca61ed88a8a64f07ec715832c8e47030c391532580b600ac013805f0bfe49442e386dea64748d44e352c98cee4b22990c92111194c7e0fd90f49cbb397444a531d901a327298dc81712b947f61fc91fc8aaf12e42ab8504a63300ac01285b90cb614aa98bc00b0012001c986531394ae4c364e3802b004e4c2e36192ff8b8e18024e9c93b13a5375e48d8dd6a5d700ac01292fb1bf1487e003800b0012295c335921ea5b717147d352c98756496295ec00b0012001c32e86770ce62a9c4f28aa1255f12ec9485259804e009492c52ad8cee4962955c00b0012001c35492ad0b8e295a953c4990a5d48c61428084a40f241496d51eb8b8e271a7c7c043021937de41d92bc95af0d440138029082a0d32230d04f152d10be0058009000e1a9434d89c686a3002c004800715ae286c955801906a223dc9038a5086a300ac0148df7001600240038ad7143648c4556930b263229646b5831b15360c4c4f39207153e39c41ee930d06a2298c4a48a5f149e4bfc955801910de2a1c00d81fd23d60bb47c788490b4e27fc953846d085e11848e58a571cf23e9c3378a90a54f2a34543801b036606b483d4f8f8012001c005831313ce2b5c50d9231155a4c2c98c8a591ad60c6c54d9207153e39c47c786a519d21d7c95785dd154547ae004800700160c4c4f3831b1536481c54f83dd261a0d449188aad26164c64531894914be293c97f92ab00322a34543801b08e6214423581b323d5481e98b92c8a2230b5c18650fd8b1a02121a8d31310163e3c3529231155a4c2c98c8a631292001c005800906362a6c18989e725924bfc56b8a1b10e64c5c5618a9f07ba0d444f290331ae610ac87e4351800e002c0048ad7143621d452e887315864b2498b8f8f0d4a48c4556930b2632298451392ab003221bc07d9135254e2a841a88f1121fb1b944684f8f800e002c00492c915ae286c9758a9110e621d49899317158629747c780fb101643f27c7d231155a4c2c98c8a591ad6001c005800906362a6c18989e710de) (ReplayFast.packedGroup 6 0x2ac444088750f061e2452e8873156e27fc2788cd915852a1e0618fb115622a3401580250016002400d80071ad60cb488781f51b4e12f425d84b518d227fc543894d14ba010c27881110a4e06d432d8aac950f2a34543801b1cce31a4633894d01d23e3a96bc3ef03fa0cc2964c101257b1c24310526985de07e4125525987ba2a5c1a88027005237de1ed834c823304041b6408587f602fc198405f80be0d440058009000e49640428ac308920d9c9cb8a1b273629646968119119623340d08df682333ec4558800b0012001c487891100321f2c9ab4085801600240038085270e4ba2042d2591f622ac4042805f08c20d4402e800b0012001c4e892bd003221cc55d904f13ce2c1c4e6843d1a9e0d9411a830d0232248c93492d6a57b021402f800b0012001c974932124d319849c7525980be002c0048007148e3bac5618d0925d13bae1a884491e9a3bac0d083669dd70d442248f4d120a0d9446582e127293b9622492689cc319ac92c4ab5955a3ec45588009000e002c82789e709764e1c4e881fb156a28d451b8cf9138a177435286a9148e245c9ac88aa956b3ec498f8ab0868b3ec45588009000e002c82789e715424b2449189e5249e2a8c25d80c319ea002c0038009209e279c491924f15463ec4558931f27150216550805f010a2aec66483448d2f1aa47b84345800e0024005805f1a12291c82789e71f622ac49c389d108c2006458389cd1a9e10f402e835106ca08d4186811912462ab40fd93331425046602d8007111a12440c9936c810b017c9c18085209e2a5a042caa1023211847d88ab10f12220452f8d3f14b2359402f81fb068a1d8c7d88ab103f62a843c483510016002400387b70d2e2ad43e08a4712364e041b38365043a08d412582e7204612440c980848d2f001c00580091f622ac455084bb14ae1e24550800b103a44143bd821d0496093c173803f1f922a4432c9162868b3ec47758ab082333ec4558800b0012001c00c811914ae0d143e59348895f12bc3b24345801600240038fb115621e24230888114b235948278a0d13cd04662308fb115621e244408a591aca017c7278fb11562002c00480070f96291c56b8e6113cd017e1a880270052017c5508ee52579017e54f800b0012001c08c8a1b068a006497789d108c23ec455887831102297c5278a6312924cb456192f100160024003801905ea00ac012805f09e21494293859b0cb6198c9418aad0b7e279440591f90b1210be21588d0868b0d1454d8a9f0012001c005904f13ce0f7408c8a1b1f622ac42178aa308c20d4477289ff0d2e4bdc9cd836706ca29646b5908906562a54061822925b22a4297bc009000e002c08c8a1b258e4b2a34bc00b0012001c08c8a1b005600942d7852509da4bc21a2c3510056009c012800b0012001c0148697068a279c9b78a5d1dca27fc98c8aad25ee4e142d784ed0a494bde0058009000e046450d842f15462a7c230835127360d9c5308d5f25ed4e16228844f01093b960058009000e046450d842f154611847d88ab1004a00a43c4888114b235947729384a6df002c004800702324bca99cc0e71b791a5e1a88697265a2b0c229890106ce232c46681a125994cb6004800700160464974530d8b62218a97bc00b0012001c07380fb26de2792970c1b502151a5e0058009000e046450d869725951d1e3e08ab48d2f001c004800b148e046450d8fb1156210bc5518a9f08a61d1c9cd8aad14b21aa46968696a5b303dc0424747921a1d1a95ec34b152d3b967d88e61156104660058009000e04645568ee5148e4ae648a88869dcb04645568009000e002c82789e7153e3ec455892b9123e00649778ee50f0e274295cc461153e10bc5518119155a0024003800b209e279c1f990fd9f622ac495e888c9dcb3ec4558800b0012001c3e58a7914de4e1c970474786a2114c4658365119a0b8497b41198012001c005904f13ce3ec4558842f15462a7c01380250e361d1c56190fd15224e34791867902322a9c5508127097603dc7728a4707e61aa47dc8a0f14de4cb479c8ab7139a241c9669338a1fb1d1c561871b0012001c005904f13ce10bc5518a9f08c20d4408290fd06ce4cd452388ff2572222446686130cf94ae644486612092233287ec42b08a644f454d47478e8e221a791c05b004e009496c4747a71e002c00480070e8e291c4898019209e279c2178aa3153e11841a8938d13ca030c0da8f23144628ac4be89490216039c1b3842b08e20bd49c54f23953e002c0038009271a27940da8747148e244c00c802b004a4ae487e8f230e5943f61a880070012002c3a38a47085e2a8c4e385cd0d4a2a7c9c689e5036a413c4f380c312261184372871d0d3a1a6c986897f13be042c8d480e7139a0d9c3138149089e43f2986c00b000e00249c689e500323ec455889f71116198455092ef09761e1488489d0a57300ac012800b0012001c3978f238b36169c4ff86610a551d1e00480070016413c4f3842f15462a7c230887714ba4e3499a89e4885f2a7c0058009000e413c4f3842f265e1d1c55389e525722b0c4439337155a06d4374930d1226291c9998f22a66f19a4445530d80160024003842f2572221c38d930d12594ae60058007001210bc3a389e5209e279c54f931726922ab47d88ab100160024003888f07e64ccc992866d1542)) (q (ReplayFast.packedGroup 6 0x29745288ee515851186491924e8037006c314802b004e00940058009000e11842bc8a1b0c8a1924320862f13fe2a445568a5d01f604a427886250e7a148a2bcc01b0c52222c230801b00160024003839913ca191c31889ff1d962972230c01b0c52002c004800714ae4944967805e848f017c0058009000e24949278a1b0c7a2a441c88e6080bf00a43149324805318a4928800b0012001c36692db1c222a9c02f8029157508e68eb8cb880bf18a40058009000e38449588aba805318a4556863715220e64791401b80160024003805f00362a441cc8a1b00524b2a02dc833260900a6003800b00123ec4558805f00362a441c589e7072a27440fd8391153e0e6450d84610f16220452c8d6b1ce22734696835100ba016c2298029156e209469a88d11202291c21483f324ea361483a819d04721d1c44a423988a648c2014c007001600247d88ab100be006c548838b13ce0e544e881fb07222a7c1cc8a1b08c21e2c4408a5f1a7e0bd4125823925e1006e02f84611f622ac40058009000e091c54b838d070e0e2450d8a9f13a21e2c4408a631292006c9a78a9b24b215e40da8aad0b5624f456180291206006417a87b908d6280c2158a09905e232a49ec05f048e2a5c0058009000e0e3497445ab80be091c54b800b0012001c1c68a1b2596017c1238a97070e2a7c2bc81b5155a006c9a78a9b24b211840058009000e0e3450d8fb115620e244e8878b1102298c4a48a5f149e00a4481801905ea3f64786846a8af3017c1238a97070e2a7c00d934f15364964230800b0012001c1c68a1b1f622ac41c489d10f162204531894908da11cc21882f515862adc014c01b048e2a5c1a8802700520d34230800b0012001c02f838d14363ec4558838913a21e2c4408a6312920e1c412935d077f2404465401b848e2a5c1a88027005237dc00380090016291c678846100be091c54b838d14363ec4558838913a21e2c4408a631292297c4fb8a591a5a0e1c54f8a8d003624f450183bf0af20fdc56388950f961f543af85ab18d22a84503803f22124d5428445ab80be091c54b8389070e3ec4558805d0f6e1f2c55b881d19664baa2bcc00b0012001c523805f048e2a5c1c38a9f08c20e3450d8fb115620e244e8878b11022964696893d14060b9c17a8ab7103a22543db857925d627fa2bcc00b0012001c523805f048e2a5c1c38a9f08c20e3450d8fb115620e244e8878b11020bd41df824114be27dc3af91090a1215e42d58df914ad16ae7d88ab10faa33c4230800b0012001c02f8247152e0e3450d838913a21e2c4408a591a5a2a3400d889725561acc50485aa9bf3002c004800706a247ac43843bf801600240038a4700be091c54b8387153e11841c68a1b1f622ac41c489d10f16220452c8d2d127a280c52f8d3f06a2017402d8027005222543db87cb156e20746fc82e725d62a8401f824f043a0d3421288710f5e0efc9b052eb88c2002c004800700be091c54b838d14363ec4558838913a21e2c4408a61144e0e1c54f88670b3616e455681b525561cba6fccfb115621e2c977824a99e311840058009000e017c1238a97071a286c7d88ab1071227443c5888114b234b41c38a9f19e2291c3eb83f5112933c60058009000e017c1238a97071227441c38a9f05de11841c68a1b1f622ac43c5888114c6252452f934f153649641538ac708d6280c556842b08622b0c417935e848f001c0058009048e295c0828cf11bf24d227d3c1990205394642b87549bf3117c192805f1ca237e45378c549bf3017c192845f1ca23ec45588461001600240038d5b265a2adc6fc8a1b110221d43c48a5d13fe171432a8fa69bf3223c7d88ab100160024003938713a24a046fc866d25d64c92996cd5b08c23ec4558800b0012001c7c78abb270e2744984c78725013e3e3c188809ca3223c7d88ab10016002400387b70f961f0455b8a03103a361c40e805d00160ebc99791050ef608d418588671f9214542dc932499e3001c00580091f622ac402f846114a20e4c1c78a1b13a21e2c0fd888114b235ac194800b0012001c1238a57001600240038a5119e2001c0058009269133c6230800b0012001c02f839314363ec4558838f13a21e2c4408a591ad635940fd8af3139a10f43b18007001600247d88ab115e627341ed83510f6e1f2c3e08ab714060f4c1e8881d050a1eb44e381492611091e7d88ab100be11840058009000e091c5288393071e286c4e8878b150f220452c8d6b1c4d091e0618fb115620c94082805f08c200ac012800b0012001c22f824707de4b5c4e08d6b149e34fc4ed8a591f1e27441d782ef158e33f455689ff0ce614ac2cd85b9265a0062123c0c31f622ac42308a8703f633c406182470bc133f625d8cf5263d091e23080c31f622ac454381fb19fa276c4bd845f00be0c940828237075e002c0048007097627fc19689c118f63944352934d0ce6220c5569333036a291c08888ab114e0f6c3db8473048e1d8a9a6c0c31f622ac42308a8703f6117c02f8325020a08dc1d7800b000e002425d89ff19fa292c4d1802b004a14ac2cd932d156e16e45569335269a291a996cfb1156207ec23082f50f0e214412592f790164bbe10e877a9d9700ac0128ecaa5b324549154a8788c22a547c78a5914c2357c5434f8f80160024003805f072e286c11684611f62) (ReplayFast.packedGroup 6 0xc5c1a583470ede1dc40ba856f25eb0aec03352f387460e9402352f191e23f92726c7b91c994ba62e292e8a5d7175438481470d394ba632b85f8a5b71c1c2a352d18ae205e403352cf862a4a72966c8ef160d4b2e95b86d31bee33c4963c40d11514ade45588a7081e33c2959c94d083a22aa958ca310ec94aae2dc86670e9d4a86115877a82bb437c39387290b3a0574635529989d61df294bc71124ff11344665265920a496e41d92598896232a928c90b1a71493e9188bc711c230da918c8d511da2f22914c319062e2bfc18a9063243f128c3bc52078b7224943ac51eb804600843b451698ef645a43bc51d7903a44143bd916989d608cc01d516380a6290c3ec514b81a6036c0a7513f8b8e4acc7125133815e4122898cb0b001e004400689e4836706cc3558728a23721bc1b28369033e040a886c0a901c143f60ba80dca14b2fe45d18bf3177223ec861509380ae01542248453083d41f63508fa2a0eb0d2c0548d909587240c56150699f1623dc3278381036a3e3c531894920cf11b41ed88ac9c6f39bc71b506185e631aa65bc07500e601dc2e38fa2800f001c65b504f800e4a5a656c007195941360039298a023001c9144fdd800e496a69dc0071a753f4e00392a09fa3001c7e94fc5800e42926e1c0071b8535160038d449f87001c93f4fb7800e3f427d8c00722953d4600391689e47001c89f4def800e37ba786c00722613bae003910c9dcb001c8994ecb800e424a707c0071c1d3a7600390689cc3001c83e407b800e01ea711c00720993846003906695df001c5774079800e01e201bc007006d2c0e0038b0280fb001c03e4039800e00e2706c00720c100ee003803a95ff001c57f4d63800e358a6fcc0071f89200600388009bef001c7e14df5800e3f726f9c007202136460038fb69a63001c7114cff800e3832678c0071b2132ce0038d30994b001c6f94a89800e2a22647c00719fd31ce0038df498e3001c6394c6d800e323a631c0071949019e003806698bb001c636494d800e3172078c00718e1010e06181b525ae0444078894d008531863838fa295af3e8c561c09701263a7255dc86f0d4204943514ab782f205b41ea4ab5800e00e401d877c956315bc26b4aad8cde0372553c5610a8d0f0e15683c295470acc1874aa182d6053254fc6cd153724644534a9785560a2254ac41502e622aa548c17303a52a360b6814e927b15ec93245ab8b56001c01c803b113b20bc3c045ab882e286c4398a04897b0d241a683a30429105e003803700723302013c007004d0d46374872680bf240c453405d87e62272014c4bd096a3182013c91d082d00960fc81f318c5006e1c7843d1fcd002e0fa832c8013112469b400780be4adc012801b11a6002c004800700522ab40138a1b26e623e455b92fd14a1009e0148aad004e006c469805d270e272c54f88fb156e209446592c708b20c2c6f14029804e006c469802924562aea014c0250036234c0058009000e4dcc1a88ab714a23d342248028804f00940058009000e4c4c550805f00160024003802725e50d4600d802526e62adc46988e111f22b0c5568c89258e4e74014d2f91195009e00d88d3004e425454840278012001c005936913ce3ec4558802901864e1c67e89d0804b006c0058009000e291c1a88a9f11da23cc55d8aad004a19a43398aa30b562a82012c009000e002c00d8a4706a22a7c4798aad004e009455085ab2646295a2d5c00b0012001c00d8a4706a22a7c4768abb0b560e5c4e8838d13ce0e644f280291f622ac4015c0c319f9009600d80070012002c5238351153e23cc55688f1156e00ac01292fa8b57006c00380090016291c1a88a9f11e62ab44768abb209e279c49e837306e22a4454a86770b5524f600480070016006c5238351153e23b455d904f13ce234c4798aad11b62b0c1f9931721fa2a8a2bcc67326410d4600380090016017c979801b068b234c4e5405f8036234c0058009000e297402f8aad06a22adc2bc8a4711d623cc46c8abb14a22b0c1c98449068a4b344654579800e002c0048a5d00be2ab400d8579153e239c9a18ac28af3001c005800914ba0d4455b805f155a006c2bc8a1b11be2b0c7a68711259a481a2bcc009000e002c56b89e714ba0d4455b805f0052006c469932f07262a8c68c911b25a22a8455a837713a10d4602f8aad0036002c004800711ea23bc47d88e31576291c5288ac307263baa02fc009000e002c00d88d300be00642bc801b0016002400388e926e6291a1a2c351088e04041b3405f8016001c004834514364b2c004800b000e017c528801b11a61bf47a843458016001c004805f14a200a498c83930689017e00d88d31f622ac40058009000e017c52388ed15764cbc32e9319154635c455089e707e616ac4e8874786e225122d5c01b11a60e5c446405f8036234c02f8ac311c215e655d82478cba221202fc01b11a6355464492c68053006c469800b0012001c31480291522017c50d824714ba458c1c88a9f11da23dc47c88e1148e2adc5568ac325ea487a123c00b0012001c02f8a1b00522a4400d86050c5e384452b921f148e23b44748a51048e2ada02fc029152218a400d88d3215d00a60058009000e00a455186310c8e192452e89ff1d962aea014c6290036234c9a880070012002c0148a4700be006c31e88ed11aa))) (q (q (ReplayFast.packedGroup 6 0x44a45938eff163e193474c8b0f007e0df40da88e70eb6015c9dc80e7021e25f44ee8eaf1e6e2c5c9d591a922fa0d6c1198b1307b608541a353b9807e0b34597807500e601dc6a1836d22f608740fd8723049e2c8c4d185c50cae3c0a9dbc21b03d93abe7578b26a7670dcc99a4ed3863601cc2e385cb0b923b4c4d983d903ce0d941b6839902054eae1668b2f11ce117c458807500e62c5c22e91a9162649c61899270a6a7173479b52138f963d9459d4f618f8225b43b183db03de0d1a793c1e1042938fe3e78e6695af3bfc5934a2f8baa174c4d94a078ba221c238cc7e1114d0b365038b2301263c9c04b82cd163e199c3a892131c7e2cfc484807700e63bfc38c85c7012214ac2618f7c859b0b3471f8b3e933702dc19580d91625254e4a982f6859b4ecc7b08b172756484c4848b470862024c7938097140e2c8c33487510dca247c59d8a2f16860f8c56b8e9922522c3c9a9803f0f260bd423589dd13b627644d2898314ee094412988bf059a20340ed83b7133a266c14a4f61a4264edc7b08b26a76f281c59193b58b8a3cda7ffcfff1f3938fe71f8a071646194c71d53b39ec2484a9d8c31510e14ebe03b80590b8e172c2e48547193e26ca263c4cb098d4eae9098b1b12222d1c4918e8ea443004c0a65213940e2c8c90986690ca6254256bcf27140e2c8c5178b4300ea01cc03b88d3242619a459f88d515ae2d1a793ca071e4e2c8a503d221168e281c74753a78d6212dc2ee4e3f80ea01cc03b88751eee38fa503ca07020a19dc9098f6122514e86049809100aa04c409780a301c5488650392211ec24e82830c2ed20c14e86593865f012e024c5938f770dfa1d42910ca072426488433b8e4aa73702dc093535f92d20432503ca0700ea01cc03b939b27422d1c43a935f167d4e8643b8a06a7373d84503535386fa41ce74c8b0e9e77030c1984eb3812a02443c88f3a98fb175463e4e9f8f2636de01f837d1b6d281e04b809300ea01cc03b8b271eee281c59f865d2735392653e8a7b141e34b42ee8e45912632162558dc8940f2c2c6428b33140e0e0458d8e351222488271fce3f1f45281e593807500e601dc50386491d66234c7bb8b27012e024c3a8865b163e1e244408a591aca38d45178b43121a4d4c59d4c859eee2c9c04b809300ea01cc03b8e49163e2c2c2ec8e451d3e01cc03a80771d662c9c7d185cd11a619245178b4300ea01cc03b8873168e24344888b3b163636a43c7917b1102030c1f98c849c8b3ddc5938097012601d4039807720e639145858649164e17649d393ab27414eb60f7824ea75728bc5a1805700aa21cc5a386fd121a244459d84250f76114c7f98b36a743234c1ed8a2f1686015c02a889510e629bc5a38d5b121a24444408b3b08521e449d04e459616192459385d91c8a0f6c75993a711a61edc5178b4300ae016444a887314de2d1c6ad890d11022cec4028791105e4e7a9d3cb0b06de0dec1c1838116262c3c58d820f08f20c4c81a8d909d673ddc593809701263aca722cf77164e025c049807500e601dc7229073940e1d52722ce451676243471a4e459eee2c9c04b809300ea01cc03b8e45163e392632d939a9c8b2c2c3db8a2f11a6176474f8649164e2d0c03a807300ee1e3c4408a591a5a3914724917a9eff02c47bf8e47864226ca722cb0b0c921e3c46985d91d3e220452c8d2d145e2d0c02a8e471c8a2c6c8398871062a2c5c9ccc3e3112941ce43785d101be0d32723c6490f1e234c4408a5f1a7e07bc1078b0f20e60bd47234e9f96160dbc1bd838316262c3c1078e9ea6c30fd42354f0b8af616044244a2f945e24549cc8b3e9de3151434d4a2f945e4d8459f4e8185121ed2739cf0b08d52b0e17a8472945f3a0473992130c52197433486730cee2c2c9d38ac311560f6c58f8a2f16764eac7788b330666221a778ca2f16762c8c3db875b09761e143b08a351de233e474c83130bc221c405b85d715cd4eae5918b1f0f6e01d4039807722f6030c9d58b3309761e1472053ab964601dc03a807322f62c9c443836f27561dc42559290a7571dac74c90db1dc2175c4384333867a0ccc3b88ca32753128443853a7a42619749d2cec9164d4e8e1bb92909de328d467c8ef10bc14d8671a8e7300ea01cc03b9360a7434a145874e3f812e024c71f8750a73f361c587539b940e1d429ccc9031c694e56439836f16363c4c5a3538f8696028c6c8538d83561ca29c5c90311554e2604b809109a214927b9c14b07ad2cae5958f770c6a18bc7b953878f821d8a9c2c7cb1675281e3798fa28b53281c2d453698f964da43b053838d523cc63dd8f30a7034d8c23653738d523d0a726c7851c994dbe0a586a0a6db169c25d884924f21d82797c097012a1edc3e08f2ea6d331ec53888929cb302540498e58a6c32b0c7d1535f8a062b5a910cb270dfa48829aec4910886109a9acc877164d32de3548cb716454d5e04a8091045a0e5413253558126024403a807300ee04bc09483a1016e45ec9a8c3f31cb94d3e18d904b10e2172c4d9534d81b217f29a4c22704c14d0e3f484c90f5a1654254533386122192997c419129938ae3c681fb1c564222996c397110d4c96205831507a14c8e3dc879ca63305dc7059313802a037a982d0a9076d4bf614387b2a5eb0d2c1a3817525e94bee18a8347080f101c2048066a5f3) (ReplayFast.packedGroup 6 0x1d4039807705da2cfc32782f3166e1a1c9e98233045a2c3c3c582c522f61c9463d8a5f278e220459d88d319891c960fd8adf168e025c04a8f2d0ec62cec3db857d904a219a162c75b058a40e44d942c58b92130c16242f395be2d1c417818f163e0bcc270c4eb0ef10bce56f8b47105e063c58f807700b2337443885c70b96151c4d987b503ce1a1a176c18f163e1d6c7c58adf168e025c048807500ae01642bd866d110a14ac29488ff09862024176882f0f5e1dec8a093af1f8617f2176c18f163e19b404b80910a56130c7c5807500e601dc7ca8fa30b8e1a847bf8870831f063c2be872516760bb459f82f31636138483942c58bf20b14300455789761aa49b444e1859a2cbc47d81b50b4e19340438a8b06fa00fc17a875f04a226a469f89a51abe27e44ef8a4d022244242858ac723f2214c428816109720a94167926685e70bb459f8adf1e7a2d1a176c2cd165e1c9459d85a70afa2b7c5a388f510360bb458d8f89120a3d8c52f8a4f05e621244058e6485e72b7c5a389050f72138459b42ed95be2d1c40d82cd165e1c9459d88f50b4e15f43268f8b036a0e047b18a6114c6289c4a4872d0dca0bb43db87b9166e20bc468842b20cd0bb61668b2f0e4a2cec47a85a7036a19342be83811ec62984513872d0dca2b7c5a3881b14be293c424880b11a210ac42982ed1cd62c3c3978a63129227dc3ad805700b208b43c084df20d2155c179880290371c9459d8b430f960b3459788f50b4e15f43268edb1ec6297c52789f71092202c3bc84df0a1600fc9cf472595be2d1c412939f0afa1c944698adf168e15ec59f890f16360e047b18a611abe297c69f8a591a5a33a41668b2f036a24045a188250c9a063c01f9269021e0444127809b03f62c4c40d8b23132a35047508b17166e0c549d78870932b0b34597808715161ab4357893b12e2032240dc2cd165e19349c9472595be3ccc5a3457d95be2d1c3c48785167e2cec2bdc9071e650bce4298b470f2e0b345978087151606d4179872d0e5e1b9478588d1103610ac52293ab08d913862248a0889072b7c5a387b7242638bc5a1443b859a2cbc46988ef09fd063e1668b2f279a2c7c326875b1f162b7c5a38059031e2cfc79e8e9916362c3c0da878d06fa00fc977880b104a20bc59d8b370b4e23ec17a8851149a28c44be89a51c9a04441298b23016e1384773418fa79a2c7c10e8f8b15be2d1c08282cd165e01d4039805500ee1e249e9818f08762c6c241886f0626337418d831f22f62c5c06e87230af62c8c4e085fd0c0231ec7a9849d0f01120e56f8b4708762c6c22493cd163e063c01f93d30f120b34597864d043a0db4073848312f627cc52c810f278e22043928b3b0a1620946e24483831e01dc03a807308762c6c10e8adf168e11241b2838722f607ec9e993cd163e1e247c581051aca35ac2bd8b170afa120c2028d3516864e143b1457d95be2d1c224836d00e601547b3457b83f62b7c5a38af306522d0c1ed8905115510ee9e68b1f031e00fc56f8b4727a61e241668b2f0c9a08747c581b511f23d8c52c8a6114c635ac6af8949021e039c21d836d0856114c2368471162e0f6c1f182f516862cec48088aa887701d4039807706260c6c8bd9089162d063e10e875b012a024402b8b0f031e0c4c18e821904c1063e587821d15be2d1c0c78b1b043f112470a418f80ee01d40398b0f27aa45ec56f8b4727a64f3458f8789059a2cbc326821d158a021c54581b511f23d8c52c8a5f14c2298c6b28d6b149e27dc6af8a2712924f5c1b680e7021e3a449ec82cb043e26744d08995133e26d44ea93db031e10ec03883dd1ce216042be857b08e63a0c28282f723d231a29edc789059a2cbc0438a8b0e5a466c280895503fa1d929eccadf168e4f5c1668b2f036a04140398055234e11b458b83db1ecf0f4c7b3814f26a6040a9ebc2cd165e10ac22991a7162d4f5610e809501220e2413253d386de0e0c1c0837b161e2c6c589844906263f6a9e6c21d0d0f4f3459f8edb059a2cbc56f8b471d1e2cec9e68b3f278e29646b293cf15be2d1c7478b3b012e02443c0882f166e26043438e92a79f13c471d53cd95be2d1c7478b3b059a2cbc03a807300ee3cf474c8b1b161e1dec3be88fb05ea1e1c405882f09d62cdc66e87b91096293452a8a31129247e42158365071a3cb48bd53c78c9e23d47c74eaf895614aa747c8250ef52b7e74793cd278e2c8c7578b1b279e4f4c43b8ade9dcf180c2fe85c909ad2b7e02c875b0a062b7c049809100aa2c9c7ce8ee701b94f4e7578b1b279e4f461cf888aa79f4f1c59193598cae4d6256fc0150b962b7a9e5c01501b94f1e1668b2f278e2d0c46c92130d52224c5378a0f27962c7c9e6ceff26b14f2e1668b2f279318fc74b53c79d5e336c58d53c596464f0e3548892a78314a424e84da8ebf1e3401f837d036a0bd42d3872d144628944d289f5149e094c884875f1d894efe338888aa77b0a7c1528472a7770b3459786410c9e192c5918b0b21d62c7a8b5c6ed22d54eae0b28c689d5f3abc9ac93ab167e3a6477f8b0f0f1a2c7a9d5c78b0f122c3c6208b1e9d5f117c458807500e621cc43b8b3f1f162c9c8948f17275611747578f36a77325ec0884f179e2e0b3459788e700ea01cc02a807706360c7c1898b1722f60374218913d1f3a2c8a9d5c2cd165e)) (q (ReplayFast.packedGroup 6 0x3d1a21dc3ab1115063e48590aa822f01d4039807715be2d1c0c78b0b022e13fc21d8907167626547a2917b0c6a29bc4c0811715be2d1c21d88ff1686234c4838b3b0d2e063c5858e2f875a222a31ac07700ea01cc0c78b0b022e26547a2917b15be2d1c21d890b0c6a2c6a4cacadf168e045c21d88ff1686234c4838b3b0d2e063c58589951bff0e94445499595be2d1c08b843b11fe2d0c1668b2f16461aa4469890716761a5c4858b1b09fe063c585807500e601dc8bd93a100ba0eb45378981a6122c3a21dc11715be2d1c2bd8117031e2c2c858898116862cec08b85030eb6015c02c880908761a5c03b807500e626548bd84ff031e2c2c1668b2f16464e8435483ab075a2c6c587805d03f61e1c7294697822e063c58582cd165e18a4338867916461a5c58f4981822e2b7c5a38981132a015c56f8b47022e140c45380590eb6200c4559093141134be1d68886932b045c0c78dbf161513fe08b85030f6e34bc4ca84fe9a5f045c56f8b4711fe241c9c28b4299c31e3496e46878756221a31ac8ff120e2d0c53c8b3a822f063c5858adf168e2cfc08b8875164e03ec31a886f19ba13dc31388c10ef118d60c78b0b167e21d459380fb27762b7c5a381170d0e241458d8901167618d4469807500e601dc670836f07160e54440917b161e296452f81fb05ea35ac69f8e7104962c5c10e8f7a99c3063c5858b3f10ea2c9c07d811715be2d1c0498091025e0d9c46187790c1a21c2643c1e30429274e20588ac87fb274c1fe4687822e063c58582cd0d0e20fc4988391022e0b34343883f12622cfc0c78b0b190e21d49bb8b26990f321c08b82cd0d0e20fc4988adf168e0254049805700aa109c76c4c87822e0b34343883f12622cfc0c78b0b15be2d1c43a8b2701f6363a595c66f0bf929ae06c86008d0f2cec3438b429337296440dcd6b06511a1e56f8b47022e243c58d863511a62cfc0c78b0b0eb63d9443a8b2726ae4eec7429105161e13dc1bf8cdd110234bc40d4635967e063c585878b073b4d5c5874117967e2b7c5a381170f0638dc3434117967e063c5858adf168e025404981171686266c31a839d1c6518d60c78b0b0c6a0b3459788eb132a2c6c6438b0f06fe220452c8d2d06260e2c5354635859a2cbc31486410c6a2cac5918b2701b2486240dc893103621c2650c5cd19c1321e0c78b0b07420c4c0c78b0b10ea2c9c11680fb06d129ae0c78b0b059a2cbc44a889307b61aa494e8b2293370b345978b4311d6265456f8b4700ea01cc03b917b1942266c58d83f314d60b3459788eb148a2c3c0c78b0b110221d43148b2701f64d52522c3f325022756537889493372b7c5a3818f16160e44176c0950126015c02a935d0925045e59f82ed163e291408b8b0f13362c8c4ea818f16162b7c5a383911e25275603b807500e645ec4ea8b3b059a2cbc47a8adf168e32843208f8f14b235947968b371ad62c6c8448b1708a628224cdc07700ea01cc522917b022e2c3c1668b2f13aa2cec7c5818f1616015c02a866f114e22ac3db899b0c6a2c9c2e28f371dda107a08bc18f16160e545228c87022e2b7c5a38f131f16015c02a88ab2126107c18d934f044a0d9208bc18f161601549d080e3022e029c662c22d06d1321e0c78b0b0126321a65bc0ab0d3929164ea8b3b15be2d1c7c582f3114e22ac58d87b707b6291465b8b0e945f28bc7d14cb7831e2c2c1d08095012232dc1a18266996f024c0c78b0b0742321e0488e5b026129161668b2f11ea063c5858adf168e0dfc522888110ea190459390eb1645291617a8a5f14c6293c4a48e7285db0b345978b3f13aa2cec47a8adf168e3e2c2d3864b114e1edc1768b0f13362c4c1798b1b06fe39ac6718f8e93370b3459788f515be2d1c65081fb190e3e3a176cadf168e1d6c7c58b3f11560f6c02b89d500b2229c40187b7059a2cbc3258b3b0b4e23d40c78b0b00ea01cc02a8077148a2c8c65b917b19423e3c52c8a5f1aca35ac527884910161d8425582ed083e4ebc4cd8600996f2914591818f1616024c04883a101b204c432c8e3a948b27547c588a70f6e0b34597864b1676169c47a84bb148a28d46b289f91496141442484df18eb202c3bc4a459f16229c3db8e4e93ab2b7c7378b468d0f1a1c59d499595be2d1c3e58f2f167526067d48b271d9a3b7240dc2cd196e2cba17bc46d08e60b0c17b47258886232a343cadf168e1d6c04b809510d6207c6ff448387b63962162c01305890bce4828d9e85db2b7c9548b46858b07846c8429d8ba2173c4d9418f853a2cfc162818f163e2b7c5a381050eb60b34597809701223b6c3928825105e2cec1768b36853b3a640c78b1f058a2b7c5a38483105e0a7405b82f316261d6c343823306260e345734483831e2c7c1798b131d322b7c5a3877909d631d43bd875b00ae015479e823322d20e3410a8ae7110e0d1c0548fc311fe1092179c81b167e41cc56f8b4705e620bc40d8b3f0af62cec24182c516461e1c716481b95be2d1c179882f058a063c58f81050eb621e4392c2cd012e024402c87791afa13ac33f84db0a550bce1628b230186063c58f8adf168e1d6c1668b2f012e024459b829d167e0dec7428b3b05db1e0c9e387b914b235943b089811d5d0a763ad80970122016477f8b27053a4f0429542c5831e2c7c7c58adf168e0b345978097012a) (ReplayFast.packedGroup 6 0x29bc5078d1310e118d619f82ed130215ec59182cd165e1aa44758641145e29bc5078d5b0c6a32041b781171666024c048834b041e2c3c1c18ec11615344e08b8b33053a177c1048eac945f15ec59182cd27862cba31ac2cd165e19044758095012622044398b47070e3acc2248d1316750cfe176857b16460b3459786a9022e2ccc04b8091163623cc5178dfb14de283c6ad833f167e19044408875164e17742558f57161e1e547468b1e867f0bb42bd82cd165e2c8c3548981163623cc5178dfb14de283c5398a2714ea252419f811716660824241c07500e601dc241433f8c6a2c3c58d8b23059a2cbc5628087151638dc1ed8871067e0d2c1d28b0b0c8606d456385df0bba1cbc394846d05d20bbc060855518d224f219fcb23059a2cbc02a80b7067e02a42ef80df0c7e472458f4e3796460b345978347069a0e9405b8b0b0c86177a6fdc2cd165e2c6c479857b278928be1668b2f163623cc17689810af62c8c35488931636045c5998a2f167e0dfc56bcb0f041e39b2517ca6f141e0dbc58d811716660b34597807500e601dc31a8b0f06fa44a431585df016e0d2c1048483945e21c2176c48305d9254604a80911c41120e03b807500e645ec04a809109062cfc1bc8375161e388458d448380ee01d4039917b0af62c8c1668b2f0d52120c58590ef06e6283c58d8a6f1bf5120e03b807500e645ec4a88b1b06e241ca176c07700ea01cc8bd857b16460b3459786a91c6e2cfc56b8b1705da43bc585848314de26fc4a88b1b07e60ca40f78e5907324e8272cc117166618a4741495187564e844998665164d120e2bd8b23059a2cbc3548e651ca6224c44d8b1b168e234c24142ed80ee01d4039917b0af62c8c1668b2f0d52223c50a8a0f138a29bc7328e5316362d1c4a8890b161e396417683db075647545854e5391b2224a6fdc57b16460b3459786a91e7a49746fd889295af38dc59f807700ea01cc8bd857b16460b3459786a907d2226c5378a0f137e0b345978e530c7e18ac56b8b1e9ca732e40f782cd165e1aa408b8e83166538de03b807500e645ec2bd8b23059a2cbc3548117166623ac3208e37162e38cc5378a0f137e17748648cb89c6f15ec59182cd165e1904475807700ea01cc8bd86a9022e2ccc4498a6f141e21d44398b2721de17745a38b0b0956114c9ab80fb1f6a436a4c0ce3700ee01d40398981167e0c4c8bd8e53161615ec59182cd165e190447586a9111e045c599805700aa0ec41f48e33084e29bc50789bf1cfe0ca40f78e83a28e177273fc07700ea01cc8bd80950126024402a836f06ea2c6c18f848901c60d7c0934e539ca60c4c5894e538af62c8c1668b2f11d60dec0618e3719df0fa472e4981863e0c4c4c04a5b859a2cbc46988f31a3a2c6a4c0c981059a2cbc2bd8b230d52045c599807500e601dc8bd8ee114b62c2c32180c30ee212ac6778981161e296c585857b164601dc03a807322f6394c8ea4e6f941e43ba52dc07700ea01cc8bd857b16460b3459786a9111e39bc58d8e6514de283c4df8a5a9cdf015407180950126024402b83ab024e0d7c18d842709113996479805c94b715ec02a80e313022c3c591810500ee01d4039917b059a2cbc354888f158a02540498091010e015c02a8a8b19ba0e6418d9129092a049c8e48b17084e18ac2ef835f163e0fa48a980c509124e9c8ae8371163526062bd8b23059a2cbc3548055012a024c048807500e601dc31a917b01c6296c58d83a91a72099c13288d303de224c53789bf1302030c1978e5387d238de18d8b1694b701dc03a80730c6a45ec2bd8b23059a2cbc47983f318aa29bc4df8a5b06de0eb499a8b0a94b70254049809104ce09940f7832f018626065858361024d254631a890b07520bb231ac117166602540488e368af715ec08b8b330c6a394c4a88015099617247ab8981167e38ec02a8a5b0bf2180432c80dc9303140c974898092a3394c31a857b045a254266fc0a710e1254672d89b3163e045c599888f059a2cbc04a809100ae01dc02c82650ef61df41b7882f104a137c27d8b3b100a181447785a70eda3ddc2558951167e192c3c78cdf110125464a888c11a45396e08b8b33012a024410193489c8f0c8c7234e53968e15ec4398e99167d38de1078e7e9c670fa444a4981822e2ccc03b85031302180426589b31c5f13ec6224981822e2ccc02a89810ce217d47ab80dc930301544458ce7075a03724a8cf9d014632aa34bc6711c5d18d608b8b331f0a4e2427889508af7045c5998b0f0d2e15ec59f8795163e4f3c9c4457b961e1a5c08b8b331f0a2c7c3c98b3b0af62d1c9ac888b073218d234bc697167e045c599898110e2337418e831315bf132c86d49818b8a38ea34bcb0f1302195c593811716663e1458f84ff16163b242bd8f3d16762c6c1be8696932b02dc6af8110930326044454697859a2cbc2d388ef0c9a00fc0438a8b0d2d26061b782cd165e045c5998f85163e2c3c27f8b0b0c9a00fc0438a8b0c6a2cec47785a707262c6c34bc1b505ea39ac5268a5314aa26944fa8a271292094412991090a161cbc396847308e20fdc16582a10ab2499a31acfbb0c6a3e0458d4635968e3bbc58582cd165e06d446c836f022e2ccc7c28b1f0c9a2c3c01f850319220fcc5378a7512fa2524088917d08da02dc58b842b0bfa3e7476944ff8ce2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc19b917b059a4ecc597409181222cfc58d8393126524d620288aa92672c6c0488b3f00b224cc58f47bd8d5243e2325c7bd1c75024658d809112a22c3a048c0911686015e17687b7066e08dc08b8b3300ae1dbc10981e110ea192c593409380b22c7c08b8d931665024603b807500e60cdc8bd83791636016458f811716660b345978935167623d43c88e35120a02442688cd11cf61dc431488ab03de22041ed899a812301dc03a8073066e45ec1bc82cd165e24d459d88f51c6a24143c88b230c82220452c8d6b12f222ac1ed832b23aa02dc5858e3b066e016458f80970126024433193a10a5204a423a861d119924d604b80951302246c43649339df624cc59347bd8c0a3ddc02c8b1f022e4794599464b80b232ec58f457d816e0d221e4c6a91f710cde189807500e601dc19b8b27067f3fac7d1429d80b22c7c27888711da20a7219bce4b0626045c5998059163e3e141c691c909060bce00982091b2104964be89a5021e4ce41274059866e2cfc17989811d06241c5a3850307922c6c09284fd00b221dc593912906663c5c438433785e6260404b80950afa38d2199c4a10b8a1352179c1171666049419f84cb06660f2427e805700aa0cdc73d88ad0ede0bcc4388f6903ca107c19189b285e7171417943cf864221c219bc3c9059a0cdc4968125067e0f3c3258b3f0bce2212325c1171666320419f43cf866e38d219fc12500b213f426a849f0942005419b833307922cec03a807300ee3e8c19f8b371d1a2d0c1e7887100e6015449a8aba879f0b3445688a90a0624ba19fc07300ea01dc092833300b213f426a849f1f46128400b80570f660a2443883cf15750cde1998337166e049427e807500ae01dc02c882f188e1eb43d784d50a8e171c7428870866f0ccc59d8e8d1686330c59f833712f222b219bcb3b06663a345a18cc3167e1e3c58987bd0f7e0b34597864b0792169c71d83db059a2cbc58d88fb158a021c545833f14be298c5278949066e2c3c17a928306fe11cc408880f035a3a2219bc1171666396c14e83369987140c74d4b1396763a345a18b1316763a345a1833312f222b41e48e3b022e2ccc2e28337866e1dba199c2cd165e0f2458d8b3b11f6169c09284ab00ae0164370880506662cfc325878f1c8e38ec19f8f0714be330c4fb880b1cc5391e59f87b71627049402c84fd09aa12743c782cd165e0f2458d88fb0b4e396452f8a4f18ea2122199c6e100ae0164402812509fa01d403b833311fe20f458986e100ae0164402833311fe391c2e293a49c8f045c5998c81824a132c7be43338a06015c02c86e1100a045c599812507920154442888711560ccc26585e710e23da4723841e8667049403b86e11f2a045c59983c909fa01d4039805700aa016426a83330942107c43883c520f92c4e26a849d0ef10f2609284fd00ae01645898e7f0792135464089810dc2201448b8d2327493a363dd82ec9d0b07ac4d9832305113206092805909fa0f2426a811716662c4c3b78c8119ba3a12640c1171666140c02a89b30412320432b8f9d11160eac06e4e85824a016427e83c9206e13521e4c11716662c4c0928095012601d402b8017093e3a147468e911242245c59d8b4305da1eec59b87b305120f0c18a83c90ede084c1d484889d0b049424e8e7f00ea01dc4c086e11d093a469d481249d1b005c08b8b331626015c443876f073e34e41094e85907a1de2741c097012a21b273fcf3d162539b64858d1c9ccb17144384b13967e2c4c5a18e35059a2cbc325812509563d3c7c4897919ae26046618b3b1016169c47a888114be27dc731cff50a09330e1668b2f0c961edc4c08b3b0b4e23d44248ce311012c4e59f82ed1cc62c4c59d890f1edd2c4e17687b7024a1eec59b807700b221d45938449105e23443d68c4725b515ee3e38c6a824b2c4c593811716660b34597805700b21db43db89810dc22cec59b880519862cfc47a878f1cca3d5c2bd8b0f14be293c0924e65822e2ccc3b689811676330c59f878f059a2cbc47a85a700ae016437088050f6e1dc472c8a5f149e2124405877b03c2361c86d4e598f1e0b3459788f50c960cfc9ca888099872c4c5938cc31d32015c02c811716661db44c086e1100a1dc403a807721b63b840f0877d0ef620f447f88711c6f18344424cc380ae016408b8b330eda2604370880516761edc3b881ef16262c9c1668b2f1eae330c5878b1b0f260bd47628a4d134a344c5858dfb8cca37fa689c03f06fa094a589c4fd022e2ccc166805700b218143b689810dc220147258d131d9223fc58988851b7e19f2689c4fd0c0a045c59987711c96320474c90da990301dc00b81e109f61df2589c05700b2045c599876d13021b84402850311fe22ac3b882f30bf218043388871014e0cec87e42f380ee172c2e484fb136607843be4125859a2cbc2d388491cd618d44058b1b168e0bcc482812511911b8608b8b330f6e1f9c3704ad78636114c1b24a5b862603ec1c58368945f004c06e4981822e2ccc3db87f10dc30bb45a1457b859a2cbc47a864b067e2c6c4408873168e4f4c3708d8e867f220408b8b3306ea0dfc56b8b12866f015c02a8871066e3cdc20f42ed8af62c9c725857b164e0cfc176839f126518d63c990e88af715ec59182cd165e18d459f82ed067e0e7c77d8b1f0c7e26043548a5b145e) (ReplayFast.packedGroup 6 0x3b92765c0551d95383e02a8e0e9d3b015474e4e6180aa3982708c0551c21003e02a800e801b0154006401180aa0042841c055210537e602a8df8900301544004fc780aa3f1a6fac0551be937ce02a8df29f2301547c84e0980aa3822698c0551a6133fe02a8cfe99e301546784dd980aa3762659c0551965329602a8ca4951301545444c8f80aa323a639c05518e531c602a8c7089cf01542734c6d80aa31b2631c05518c5011e02a8046809301540244c9580aa3252033c05500cd317602a8c5c929b01544a640f180aa03c28c4c3d707a22a360cd8a8ca30f209c8c1c4ef0efd45fe4128e8f0ef213bc03b517d80aa1b143608066a2e7171432c85fea2e303640b88173253a21bc2fe4cad87160364656515d856e08628a2c05504ba32ec024514180aa4134454912985720d3287bc055002245c27cdc0550e161c347cd50eb91962ccc1b650e980aa37e440250d18ade15c4300509380aa083c94287710ade4bd23abc7530eae15a42de507d923e3462203c055080d32b602a929d069632b415b907b82f21092839c2bb05720d3a834cabb26c64e62833c6a91d41419602a85250a4219e4023503d80aa25343d7503780aa174c0338c710a721a6a728c8551ca140d646c93c2a02b01540089172967f01541b4877d167e1dea7e1c7bb1e863f844244fa78b9a1a8c650869b1f1705b47414f899f1223a44758c129f1330544778c2c9f0b23a44768bc29eff068c80a4f7d80aa1b2c36780669eef1b043504f6f8f661eb416e82889ed30154007800d002227327b3c2db05113d9602a86c70d9241347e84f5d80aa4acc4534f53a49e30ca7a8cb9d11c22eba7a7c05509a2457c3b68771207615c415c80669e8b0ea49904f3d8b1a128c2a34f33802e15041454f2f80aa14f403386bf027a1a72796c0ff06d93c5e101906c9e2720ec4684e8383323a0a785c1a303361a72783c14307ad3bfe13f87ae9ddf13b430f4eed846601f2775c45b08b245ea770c1cf0ead3b7617382649db720ac4644ed983461d526fbc05510ca218c18385b71bee323c4574ed3833e02d2767c58523053b363168f709d93051c7da80789d830aa41854eb384d21e7a757c22704c53ab632e861e9d5308d43bd49ad91de1aa47508a71147e327464c8a4f14de28c43e093691d6e212442584b50b3e0afc4d64ea38a86151427d4e9b8ac6152274ccba903f62da2748c6a30d3605b40a64e8d80c21b8a744cbad0f962ea2742c0c319dd3a0e055814c9cff01544668b3f119139ee81e8c069cc71e1425d863f1eb9396e02a800d1fb939668bc8c009c97144c28b85729c8f38ec351869b02da15a43714e3b8b0a157c2df4e3588461a8c34d8ddb82da15b43714da78c864b526bbc22906c935ce061837325c133760ba842899a342246b790d6998711645a34c818e1e311e41a88c8968f20dc4654b4380aa003c008800d148d2cfe0cf8c9496771c2c5f84b3783f643e2599c2e100e92cbe080862080eb015403a4b27a2f23a8a2abc8ef0aad1c8e1bb8722961f1ee458749b38c9e26ca591c7c525451b7618f90348db31b6403186dc89cb191c2724b1f8f0a4db258dc8ef23fd2c5e3e592f08aaf1e142ab47238f1a1c8a012c02100492c4e478936a805300840144b0f91ca49f2299c53326852c2e4739202958b239c8be4abb91e6461a54bc8f322fd2a2e045919e93c735f48a249b3870235ca4cdc633266126061b890d092f31fcc926493d91ee4a0a499c5c51ea11b8647391a88c9718fc87b45078c664622281c6330a0d12fe2cb90648907023c49e43c391b63d7a1cec38f26210cfe329921a866f126425f4185863649d204fc185013d0bb616c914083d707ac1e142cd83c62a5a14ec055001e00340088a50848b376c08b418b81563e9a08bc055001a00440078afe812f08b45be409187320e545b8887516f9021e06680b480ef01546bb4075801e3baa039cc3700b321dc5fe405784261dca02ac09100ee01d4039833722f601541ba8373167e25e45854055812201dc03a807300aa2cfc28189791616015c5a38059164e3c5c19f40599d92015e02a8b3f00ae2d0c47f82cd165e024408b8b3300ae2d0c02a8b3f13c62cec47d807700ea01cc19b917b00b22c7c7c28b2312f22c2c0618503010e221c455839707b62c3c198809585ea35ac14e405580aa192c591405580ae2d0c04b809500aa2cec4c0886d120238d202ac2cd165e190404888f900ee01d4039833722f6021c02c8b1f00aa0ca46b58a5910ea2204593879118822c3a02ac09100ee01d4039833722f60f7458b831b07b6062c02a824503c621d47678feb164d0916048807700ea01cc19b917b07ba2c5c18d8482810f07bc1228086853b276c563424580ee01d4039833722f6045c5998059163e1dc42688b2309560b3459789c319f2062c59f89791616190c73b418b822e2ccc02c8b1f0ee2131466e818a810f045c5998059163e07bc3b884c519ba1344591876f0dc22cdc4c08b3b09561edc0438b3f031721d414e8b26810f01dc03a8073066e45ec048910f059a2cbc47d81ef158a021c54589791d522c2c5878643036a030c86882f51b4e25ec4ed8a4b021604448fc818b048a445c735881120f5024e4b48a1480af0bb43db8093164624cc5858979167e015c1ce497980b22c7c4a8c399239124ce048807700ea)) (q (ReplayFast.packedGroup 6 0xc4c43c80e70342066468088cd11a235445fc88d31206202c5d188710f220bd462b8bf324fa22040da93e317be297c5308a63085a293c6af8949127a212c08593bd0182472a523c45b1a2a06847a64411939a116c43a89e503920c4c5238bb91a2a0e1c0d080fd03260d94119803714a20f6c20883ff1bb22fe44748d8e9bb3209448788ce9b1f21d45aa8b71070621e45fc938b0f2212444888c57110229646968895200a1edc5fb8bf1167715147b74a51891a1224487938b05620d1a523c875139a116c4f28b71062629445238a5b8e1a2fc2528c8ed10ea202c412908d17f21e443dd82f51fca212c1ed83e314962e8c51d8eb307a1291e4e68a0388b623424f2c31307123f6a4e6c1c910ea296c6c7926d0856114c22c8b3b139a2d545528b2515ca2ee45d193f5070215d441c87011cea4c1c5fe89e5274e13bc5e693d71ec527961f18a5914c634b44c189491a824e648c583b708d611b40af855d057e06a463549cd967649b422c845314b6363c0e486fd1af64fbc787874d0c4a189c32d85d115fe27444f28a51139a202c41788251bb2291c501801907c61eec978c2f525e1291e78786250c520e045234f0f89ee13e4006803a948f10ac3a686270ba22bfc4e88a47101620944618dd9003223dc17a888114be298c52789491e1d4fbe119800f107240aa67dc17103a12cee936845908a610ac52d8d8f039221d49f88cfb16aa2ee45f983811af62dc49f18bf927de20944648b3b27eb0044006800f14b94fbe1c08875174610ac46188c51a022ff41f18a9713b62fc469689831a820ee435286a90266045c89f8bde99f749b422c8a5b19f6230c462811709f21d3431385d11dda1e0267dc87514b6363c936845927e210ac0e4831327de0da467d836f27ea232464a8839104a1d34514800d053a4054007913127c600629fad26d08b231863878c60a7e3234c9f693f111921c3c8418a2927e723e414e53f1992a20e4412874d1452003400788f500314fbe6bf8076a7db2ee447c8bf2a4db0c4c52d836d10ea49b411a80750e1e2cea936c31314b60db411a926d00e94fae11a8f0d0c4d4fa63ca8dcb048a2f329f1c64f0f221ce496a53d582ee037a187c26504c60ac41874a5b94b64f1c9f1878109f218749ea53e780ce134c2fc53e580c605bc2de8750a7c7296c07f8363046a49bc7ee53e19b22037c9efc061042935861c1803f1102358408653dd92d229d26cec383007e367444053db846a09129ecc2b106194f5e18987890f2a2fd45b8838921254f569798e5aa78b0d8c3bf4a5b8392040c0578da88cf70c2c7e441c986260e2c0e4867b14b603dc9e393cd1fba4f1403e82330ef54f0e9e18bdea7a707bc1a553cf84120d2a9e2ca5b01ee19ec189838b03924f347ee84f527894f3611a845906c94f160e48a5b01ee4f149e3c8391076396a9e2c1c914b603dc07d878106c608d433d8fdd11a221d459d53c3a4fa21c29d7c93111913566025812e94b707241c5831306d219ec119803906ce116c9d580768e9b420c2e786268e733564440467b87160c4c079836906ce072422d807708b2032c43a8879045a20e452d8da924fa0914025874d025a049c46487390cf51d36025812d024e1d3433d4a5b8ba23c34387862683934ebc1c5831310e621d45ff90d514b603ec11a822d04664f0401c85d1019644d405a804b0336049c772845d039205429e0c873046a21d45ff80fb09ee173c31381a327754ebe1c5831310e621d49d78bff21aa296c07d823508a24eee7728c0ca75f0e2c189845315ae0d9c07b80f3046a08cc03a8037275713d49d3c8390ef14e9622988d09e5f1be479753a185fe219a9cfc1e903ca09829cac319062e28129c5c2d306194e262b889172712123c24581730756019c15783d507a23fa40c883230d7a053a9c4c571056a019c0b68ab707a60b44190830d0fc20a2a98dc81926354e161c88d4ea6ef104c2088066a6d74dac34e536d8b8e38949b5c69b028614f4033535d8f6a2b2c176535988d64d5e6b78328a6ab0e641cb8046a69f195c7ac500f881a403a9a4c6cd27154d0e4818d54a67319b499ac39711154cc63368fbaa65f22a445386d520994c46116800901ee30fc2738d86a5f748cc6728af2a5f30ab414652f5863e0c7408b878109ea2972979c4591e254b5647d92d4a5df080c3b852e1922e3f1296dc7e90ef21dec79e81e70f694b5617a91f8a5a308041a352cb9156229c3fb904ca56f1dec85f877ca5671edc30452a98506003a951c6cd00bd49a641d88caa0df49a420d841d20dd49a6437834d24d217b4941cd3b115949f62e285c717e149d61eb819b029d49a643780db0699499e201840100cd4936456921b881e103403351e59156229c2078d3aa0df019c69d906e9e5724648f242a192da1f04795429b85420a6a7b3c8cb119a0b742cb800c879b0f347b340f58b72196c311852901ea011a90cc0cd1655015602a932ea4270154968520380aa4bca8ffc05525e947a602a92faa3cb015496551a980aa4ada8cfc05525f1009e02a8026800f0154003504f80aa413a826c0552099404602a90109fbb01547ee4d3b80aa34ea7e9c0551fa53f4602a8fd09f8b01547e24dc380aa370a6a2c0551a893ede02a8fb69f6301547d84f9780aa3e5a791c0551e4537be02a8dee9e1b01547864ee580aa) (ReplayFast.packedGroup 6 0x42c0d3846709222f2214dcf490caa1624822415790e621d45ff809f0202055c6188d8f0ef5055e439887517fe027c07d8b65020221f443d8071173623d447b88e918322f2461b833f17de030c0ab8c2319fa03245ee8c2b09e239d43c0415791a621cc6528c0c81931ee4716409f90e621d45ff809f226e13dc313877d226e13dc18e88d306a60d7411a9011183223e447a88eb179230c461b9091191e358c246409f846e21cc43a8bff00e221e404f80c902ae2f241d788f906d2306411a8233202234cc502415790e621d45ff829b04663ed42238445001e13e40ab8626853721cc04f887517fe281427b862705360db411a9011183223d46188dcb0701072625584cb03910a6e43a887317fe13dc0ec87788393308c0fd8d83049d0326439887517fe44d402580c907220d9c1b493c127ad03264698bc9249e23dc47c8c311832197c310862302521bec37f84f703961cf45028cf11f6a003c064815185aa21a204fc23710e621d45ff8013016a027c89a804b03922f2447c8c190cbe4dd431086230252067478781cb046a05442278f2c83930e4414d8368813f004c11b88d310e621d45ff8071013e10447968369033610f423a8445001a3c3c72786fb0e0a30640a888eb02da0722208c87310ea2ffc20893eb028e30322fdc1ef0b3b328c6114411846a004c469819d2022003460c85890b2e23d44758c31186e10446788862882305b40b588aa853708d446983671a9e066c77293eb02a240440b6816b183223ac0e4c8ab186d027e43c8bc9075e23e41b383691832066c11a901127d501c64398875039210445b28bff00e21b9404f926d0536137c27c86110c3a13c46bd8bdd17021e5401f83830b3a4fc45e485fb18321bcc4398c0c8bf7194447c81b513663d8c3528a5f14c227dc6af8509022212ac05b85db0bf62fba2cec61d1af62e041c184f117ba00fc3ca865109ee49b43088e0d06260db468a823520222f247868c1911f206d40ce8f63016a2654530429b90e6104443a8bff013e01c4189829b0b3a2814796823512ea0d04006459d80e216740d08873082221d45ff87150df600444d0c2350ef91c56038887510e610445ff859d03420c4c4d08feb0e292686439887517fe25d63828c0c8b3b21cc208887517fe0a6c038831306da08d43bc8597070300441a0c70918190a6e439841110ea2ffc03881a305360d8c11a93ba853721cc2088071013e1dfc0ecc1a30b2e0b8c00680111409027e0388873082221d45ff8233013e35ec4f2861d02af03243c0409f90e61044119807110ea2ffc0e48b6506262e0404f815717ba194401f8ed109be13e4308861d0c2e0db41b481a3001e0b6c0f681ef04120d0461181d9146a27e428484ab09764a220ecc765196a12ac944415790e6104443a8bff09e23b42064c59703460b8c007409f8f2a3b442788bdc80e321cc208887517fe0724759938b09f213c45ee93f927f62e043ca841110e621d45ff938b09e22f740e48b651d6613e49fc93fb170200fc11981d927e22f241c0865109be36f42158b4515820c4c4408a5914be298c4c18d3f13ee252406485090a160a6c073855527fa05f42288bb300e207b413483bd076e027c0ab897480e319444408a5f1a7e00fc0ec8873160a2d1443a8bff03de08246ce825318460b0411084bb13422fbc0388d0d0b3a30629fecc950ef54fee11983891af608040cf8e5b05aa4512064c3810ca22204531894914c2357c52f89f71a7e2c145a28ac117fe0c9401f8d610a12142c08780b7095615540d781b518320a6c733893b12e2032405d8bef24fa194c2ff40c998ce12b4064429b85360bbc12953f990e6104443a8bff271613dc50293a78ba236a28a7c1af229d4e2e7598873082221d45ff8e4f1da228142e7862706c61df2727c0ff0ba2189a6deceb310e610441898dbd17020e241168b3e9b7b21cc208887517fe3acc9c5887f10fa21ec46981c916ca0c4c72793a709be13e427b84f117ba00fc9f88bc911f223dc60c8c310fe21db43b784ab03de08241088509140a2aac4fd80ff115e26ac19e8dbd049d4e9e9d38da89c9f21cc208887517fe0c4c7278871274f17449d34e4f882221cc611887517fe3acc9c5887d10f6234c0e48b6509f2393c5f793f90d9a306447c8bc927e3111c9f853f990ea104443981c916ca234c43d887d17fe3acc9c58c231c9e2fbc93e8fb71819393e439887517fe13c45ee803f09be12ec28489f31aca33a472785dd0f6e4fde35288a69a1b49f468653f180ee0c4c1c384451cb60da29c5c313186e493c4748387088e1114618938b09f24f8e0078f0ea7174e2c31383690ba2173c9ebc23314094e2e1b18d8f0f013ace439841110ea2ffc1898eb3271621c407f93a78b9e3b44502538b9f6a189c936c5d10b9e2812759c31309ee3acc7da8a0714093ace189861b10e139d641988311cb5363e41388291cb529465e488f7186127364358863056a0c2a208c313139a116c208810106da1c444688a478e22040422d807f1f6a1ddc3a686270ba201e233fc82511a110464e6845b03920c4c43a89e5008e2dc42088bfd148e2ee4528836d14b62d541c188791a0223344688bf911a6240c40587770f22315c5f98871110249f452f867f149e24f42cd85a70a522f32528ca4717722d5422d89e516e20e0c5728aa502fa))) (q (q (ReplayFast.packedGroup 6 0x4c07f831f0a82331c2ce8bdd17021e3c1bc815709be3c3c73e844716ca0db43288f63007e087452f8d9d13ee07ec0ef850882af01c44398b9b17020de4618887517fe03fc6638bdd0f1e176404f8b451582393c68d86230dca2d9431486531ec600fc60c8a5914be29842d38d6b13ee289c286872d0e4e12ac0d886a50ab2055c8f1832c81cb02842ec88731862027c5a2807117362b0443a8bff01ca2d941bd8871063644dc5d984f70302072466386230c4e05845ee86290ca61b94116878f1ec630645c08a5914be29842d3803f1b3a35ac4fb8a270a1a39e4393855902ad072643a887317fe44dc27b8f74830321d44398bff10e244dc27b821d0ef9058643a887317fe21c40b0913682af07dc0fd89ea81cb03ec68d8391030102864398c31013e01c45cd887517fe0284072913709ee07245b280fb226a0e44311862717ba18a432f86e502ae1e3c60c8b810096169c1bc81271102069c5308a270e5907264398bef013e01c45cd837b018619240e48b810f22220452c81f199d235ac2f08e271dea12ac79a8c22839321cc43a8bff1a4a44da072c87310ea03845ff40a190e630c443a8bff01ca3064050831f01c33fac60640a1816e21cc5f7809f10ea2ffc03880e101c603ec89a839102a62f743c785a70142189c0c0c4f7226e371c50240a190e621d45ff80fb270a2ecc082864108be2c145a2807117362b04372815717020de44408a5914c233a46b58a270bbe17840f890d30c961cb487f84ad1cce263463381b7030205fc0504157872203ec1168cc51a6e0c7489b81d901eb13dc3c040e590e621d45ff807101ca038407d91350cbe485c310862300961bec37f839d27c503967fd841101ca05dc60686f30d39027e439887517fe01c4469809f039203d461888f511ee30645e48157002603fc18f84110b3a0394030816f02ea1504186848f088e003478786fb1c9d150618f8235088a3cb20abc0e101c603ec89a865f039e018c0bb86210eb21bec2de40f58392027c43e88d310e621d45ff807102ae30dc92788eb183203d407080e3226a0e440e7921702ea124c184804a81eb02dc009801501fe0c7c20880e500c216742a084f101e916761c78cc48a832f745f78b9b1702084c67e859c88eb10f41e94411863e03fc89a8391242e3314025415790e607245f7809f016e21fc43e8071173621d45ff81570d4a05dc2ef80e301ca285400a80ff063e44d44e2832d03de328c61181fb17020e54662415790e607245f7809f016e21fc43e887b11a601c45cd887517fe055c5c08475115e0f6c0ba832b01c603944e089c3002644d463d8cf917ba4c7c2f081dfa1ba308a0abc8730392027c469887517fe01c411681df02ae10441ca80e502ea22aa0e4c09f016e21fc43d88d300e221cc5cd887517fe07245e4924f11ee23e46188c190ca61b3479585f9176612ac1ee832b138231ec2a088af0f6e1fc482a45419f22229a0e4c8730392306447a88eb186232cc61b44758f6e1fc49938c2288cf08b41c78466839321cc43a8bff039203ec89a8d1b0722485c27b804b226e33120e4c87510e62ffc329809f11a601c40e4822d071e058489b84111cae0da4009819f088a0374007816f02ee1bec3a94411a26e0da407f8a04839321cc038887517fe027c43f887d10f6072441f8b8111a610445ee8b652326194c05b8b9b1b9611d43be877b09be150440e8c370e2a1cf42fc90db0ee2081c7be473d984641649934715903a00fc05b84ab0bee14244f989fb1aca35ac4b4905b065a37b40f781a70ede215c3ac4541807e1c6c22f888f0d9a29b447e85f917662a1425589930a1227cc4fd8d6b12d239e46f681bb8376043223ac235046601d48088b2e839321cc5b2807110ea2ffc469809f08222f745c0803f0ca602dc43f887d10f62e6c61888e9186e3f1436685f9095611d410e8235046607248088a0501fe188223ac77d0ef6137c27c84f70a1220f489b89fb088a25a4232d19706d910462788cc71e92040437d89a11cb5027e439887517fe027c5c0822d0822119423a8c3711d623a460c8c310ca60c2471090f11976012223ac465067e306447a8cb31861119e59f8e5688cb2f2492788f9067e3062208c873013e2e04116887f00e22e6c43a8bff17de077c89b8157140a03fc05a8f2d198a04cc2158395071e2d945e4924f018623dc47c8c3118323cac5d983dd22e9055e439913717de08b443a8bff1976055c611835d8406328a0abc87310ea2ffc1168cbb17ba21fc43e88d300e22e6c25d835d01ce03ec0808b650186178450a8969138a042c19581a707b611945e4838f1cae124c22283091cb630c427c81570f010d76439887f10fa01c45cd8cc51f6a0e541c78b651792030c2f08a15138a3b446c3832b1f8e0f745d941df90e608b443a8bff02c313dc3be4157897603ec0808e7516ca30ac0618cf51c99027e43f887d10f601c44398b9b10ea2ffc11b809f01ce03ec08080ff16ca011c0ab821d06c60d6c11a823300ea3c34502816118462b7c5f780c306ba077a1c0c8e918610d7625584c50bc22f7450a803f26bd077e43984a90a7e30320b0c495160a2d1456081fb06ba35946b587650ec60ca419684ab0ab60a940b080b90952399c2a08c671856077c79b826f17650d76469897b1346093c125803f05ce2f7414d8bef0186) (ReplayFast.packedGroup 6 0x58408e8875063e297461f849d045a3a3c5fc887b179a1e3c18d8ba317be49f4004887902fa116c39e8b5506f63d8c52c8a5f14c235946b58a3b149e289c73c829711a21b943818bf30d0643cc35285f8852f12743c7887515ca2c94552880b211a168c43f8bf51e4a1dc43db81ef0f3e1e744248329052e21f243fc7b9193a4c8c591884910fb09b42bb8c6a90f713ac61f473d872a167238ac62908b220ec7898781119613ac24e86390e6617e21bac701260d07de04f8091023a21d49e1411d845a0dd4050811d27de116441d8fb503ee1e0208ec22d06ea028408c84591e1e1dfc22c8f0f023a20e40d788c70022189c2e28a5686eb08b418f831d03be1e0441d831d063e08b43c081af19421d344e34161845a027c03888751716058418f831d13ce13dc3c0883b035e1d320b0c07110ea2e2c0488e651711024604f887500e202445c58375045a02840b093ef1076361a1bac071012221d45c5831f063a34944f34091813e21d4048836f06ea0dec38a8bb926222d5238ac22d0e2a2d3c07d8369187e13dc8e34715845a112470a86dd063a30fc27b8b0289e70044279874c8123027c43a822d012231041ce8d8710764fd422d871506da3ed418f8c3f09d6297238ac09f10ea0244620822d073a361c41d93f508b620945fc908d0012039c0d080f701fa2d54061877d09d6297418e8e1517721cf45fe8e7f0186192443a890317e635cc38a897b17ea33a410191470bc11e263dd8e5c8e7b1eec9a847158c9235cc9d98d5f17fa29844808f8f17f1191622d80fd06d90e7641c91828123176404f887510f202444698009073a232c116883b035e0db47da836b10de0c7c1ca88cd1aaa420c3428e0c873b08b422c844908b64fbc787811d1d1e1e0441c801106830a7447b80188013234c00484590892116c9f68d4927e9002646980091a6a2fe2004c8d3045a23a447b88f517fa2ee45f98f4d0012232c38193c6812308b404f887506822f34322839d17721c54048845b06da066407b8b5501863a3c43d4091868221d45e68715045a08dc04f873d06da0d949e38091020600543c4487b97f21e3c4408a591ad60cac1ed83dd1b0a2e8a3c4c77f09f6164c468473d90ea08b404f845927ea20e43bd471590ea0e745dc8645045a027c18f831d063629745d183dd1d1e2fe43c7888114b235ac19580c316aa0e542ce871508b24bd441c80108e2b08b41b585fba78e1dea2cec45b0a8303dc1b544118a8a1eb21cec22d013e21d4004801b17461dec412908d278e2fe40d080f71e9a2d545fe80c30f7633ba1a0c09f02c208b418e80a127de116441d878106da07de30e8f1282c3058418f81f1987e077e27b803a835f04049e34161845a027c050811908b23c3c3be411d9c9e1c3c006411981420db479693c701ea00da072c6490c8a2d42050c45b0231027e439887517fe027c2e68c0c813f21cc43a8bff013e02840808161046a3c3403a89750c3d03861f9846c814321cc43a8bff013e188c27b913701c1027e0388873173602845e48375013e21d45ff88790c52039427b84f10c2a44dc5ee81af17021e544408a591ad607c411a82331e1a28140fb8367075e196408e814503bd07de27b91370392066c5d990e3016907c63148b9b17920dd42788bdd17021e544408a591ad613dc89b861510f20da41b683af039219640efcbb3211217ec73841af90e621d45ff80e509e22f7427b91370c2a18a40388b9b01422f241ba809f168a2b0411b822d198a0db41ca842b16ca07245d983dd03be11ac8d3846d183206bc3298bef01860cac4dd89c31ad6252c67c8a59076e17844408293057e12dc3c7895283bf0f741ba887313ba276c4df89831ce20cac1dc83b703de02dc0998269016a07b450241c989f23f1c2278451022d03960388873173602845e4809f10ea2ffc07280e701f6184c5b281df0c520dd443a887317fe07245ee8795007e22046b08a610186357c5f7810f0ca606d460c41c98c520dd4439887517fe3d2432d8bef1832030c6b981f112f50396314807110e62e6c0508bc906ea027c43a8bff01ca308c0e48bdd0cc6331c5b28bef187e2e048388a86839321cc0728c230c5207240efcc3f170107260388873173602845e48375013e1e244408a591ad6359443a8bff10f208dc0fd908903ee32d45d9821d17de0c6c68d83af06d1039643a887317fe189c372862900e22e6c0508bc906ea027c5828b4515821d6c61f8b8101ca44d468d865f17ba2fbc60c87951102296452f8a611ad6293c5138981221e192c7338959148207246188dcb0ef20d040eccb330ef90726325879505ea169c7888ec5127a1cb435487db101e20440d6895c81cb21cc43a8bff0c4e01c405088790efa3b443bc8235045a40440ec83af0dba281486d84c509961a12050c09f10e621d45ff80a101ca072411a81de83ef01c44398b9b03f60de443a8bff1102367452c8b651aca03ec68d8cb517dd077e6e5807502020d0431341c9813e0284072877c83030404223836c81cb21cc43a8bff09f213dc89b81571cae2e04072836d1e5a04047ee8e191409055e27c8447088a4f8a072c87310ea2ffc2788bdd0f2a01c45cd837909ee44dc26f821d046a3c3473e8b650ca23d8c01f8d9d14be07bc0fd89f71846451c28440a1813e01c44398b9b10ea2ffc61880a101ca)) (q (ReplayFast.packedGroup 6 0x3cd660c8bef0c562ffa788c8ef18313c1e61888db17853bc67788bfe9ddf3bbc6164ef198320f245f74eef984e2fac9c18c149dd72fec3748c149dc31ba46074ed58d52303a761c347069a0e8406f4e9397f62fd45fc8e9317ed3ace47888ef17793abe7578eb316a618dc5f14eb38c5618c45ac4eaf97e62f7c3218b549ce33e246178c3311ea305a6efc009186536f60048b969b3b103c0334d838ace13526b1c00921ed358618a91929aab019c29e8e109a93101c7834d25833e06641ec4d1b80c601942134d0d8b8e303267ec1fb06e2093a67ac9251dc1338e2e98ef099af083c1cd834e951324749178a88835706ac394818d021d32ee2b3856d0eb12a16222849094c7106c3fc88a894b70c549a04a1d8b8e44fc7ca86a093a3002461a49b38d86171c7d888a70fce34ec0b58175227e1a847ca8600934348c45e288db186925d61008eae927b16e46ef47db90e20c5c18c803a8e2b082465146f183c21dba211c4ab1ead0a0e105834e82c324fc50e86f082bf108c292409f8e221c3c03a407189763b52004c875013e05840af882500121dec3bc82350b262682004c875001205845b8809f02be2094468845908b64fd49f4807117164e945d18d0117fa0fa4464890f177210ac486897506f209143bc863909ea220452c8a631a5a252462a846b0f6e0b9c7e4415f90ea027c0b0897500122dc40388b8b06f22fe43c889b3150a057c46893a508561164224845b214a27746ad8881048a18e20afca851366058443a8bf90012027c03888790e2a1edc0af8bf50f961ee45fe8bf70f5e1eb42c787db0e264fd42a2823508b24994141807b063e0db41b280f3075d1f6e0b0887514b6027a0afc7150f6e21d40b089b317f2027c0af8bfd0f762fdc3d6858f0ef608d452d807482bf1d6c4d9815f0ef608d411989d10489057e44787150f6e1b9443a8161150a2fcc0048b7117f21e4404f897500e22e2c1bc8ae5164a2a945e686390b4e220452c8a6114c635ac51389491e221cb4352815f0aba335c4568bb907b60bd449e8981035a11ac7338053059e290c4ae880f0fb51c564d98ea902c221d40388b8b00122dc45fc879106f2027c4ba871517fa338c4408a591aca28345fa8cbb149a2a145f989b319ea49f467e8bcd048a1c342eb89d099eb058443a8071171600245b88bf90f220de404f89750e2a2ff4671888114b235945068bf5197629345428bf3136633d45e68cfd8b4e39ac5dc8905242133d6438831f22d12a1e18f831d15691c5665d8a6f10ea058404f897500e22e2c38a8a8699c721d40388161171600245b88629150a21e461c863924fa3d3c5fa81fb06f22fe43c88763146e271419680b723ba2fc265dca8510ea00240b08b7117f21e4404f897500e22e2c1bc88791462356c44086290c7230e493e8f4f141a2fd2543ce33112a2e8c1ed8bf106363dfc38593f48e2b223c54289b310ea00240b08b7117f21e4404f897500e22e2c1bc8879010601fc11a84590e26232c4988715110229646968e33112a2e8c1ed831b15ae36141b683910296040a38ac459046a21e47618c39072249f49e69195063e1c5457f4a85936621d4004816116e22fe404f897500e22e2c4f58a850e023aa49fa4a85919223449d29307122210ac5d18bfd1772430c1f489db1a5a260c62a9005076e1edc8c68bf693d7116c38188d0936721d4004816116e22fe43c880711716027c4058839107642349fa845b136623344f5890312222ff45dc8a5d8f762c4a4f5c16110ea2fe44d9809f107620e49fa817d211a202c0048b710f2225d40388b8b06f22b945928aa510f22fcc4f58f4d17fa1eec52e88810c523b0c61c8e7d24fa18e418d8f4f17464bec5fa4a5d94b2297c6968a4f201247f488b49eb813e21d40b0883b10724fd422d8bf9211a202c0048b7112ea01c45c5837910f22ee449e89c717ea27444f3c31d04663ed41b280f7075d27460b0800900e221d486d8bf1098a46bc03c49c7a4661ee493d49b3813e21d40b0883b1072268652d93f4927b2fcc3c88bcd0c72169c4408ce3127926560ce831b07b23dfc156828a932709a418d83d892eb234c4ba8839107620949fa8bf908b623d4466870317e525d646988cb11921164224845b27da1c049fa474da6c6430a0b0c009013e01c40b0434196c630bc8298c1682c30584388870f06822314460811702331c44387874d046a046418e81df0f01046611a836d02321874835474d863e003411a8f2c868305843878711068203fc18f800d08b243aa1a0c1610e1e1c441a08739919613ce22c81168683058438387111076420c9f789c682c313cc1a088c9104a0582279c0131c9e13cc22c845b1e1d13ce727831f11a21ddc79643418682234478981af1f6a077c313874d10de00e41b6434188b2116c46193ef1e1e045c03e93c509e505861a08d7f1bc223344648161211610ac229845908b63bac0d78c951ed24fbc006829d0c4a274400c90d70c521e4439c434191a635fc6f088cd1192058422c845b104a4fbc006834092a70fa4719896b077123f618e8078918f335c45584191a7521fe07d839106d50efe41683be90fb02dc1958d790215168e1f49004852f195477741f784520db20b0c45908b6004208ec5ff20760372048c22906d5002604f822d187e0024273877a801307dc18e809f0122) (ReplayFast.packedGroup 6 0x54065ba8bbd161e3042828c08320a153fe2e3948b0bf953f68fa948aa9f708d41b254f98b8e522c50e8f9529ef020485254f583ca21c2a79cc490ec14e2e3158f86962f0bd458b527d9d6649f2862d0c5179a4e2c5ef54f1a9622ff2a77cc2f0d52304aa76c34d068e0e9406f54eb90de1a848d08f78a6072424981544b8836512aa74c89728662ecc5c183c31739539e44b9433174e2e0c7d68b9ca9cb50cca5d8b82a9c7225c4498fb30f762eb46a08bc2a8970c4c6d485d5289553862e686f30d35537e5438870822b0d9408a836ca9bb2e7c2188bb4a9b701d472d836aa9b31eec42554b98baa52e2a6bc0ab006d53564fc8a529a23173468854d397622e9c3548ba0a99b0684a664eeb9dd630d2a68cbb3186e2f24a009398a99f066431354cd83321a7aa65c6f90d3e06443aa54c982ce3de29bfc54326fd531e1898389068d53162a186f50d35530e599836aa9832a8435054b990de0db403a94b9007152fe428829f109152f65a98b6f219e2eda31ecbe3171e39dc5ac462f8c5e2fec5f5863116c118be3178bdf0c7a2d4a163c3bb07720b1c139539197124e445c754bb87e62e7280cc16b203152e6437822f06d952de4758b42a96b21bc836927aa967429c59654b197e61aa45ef5197a32e2ddaa57c8c1295b045c8358afea957028c01b54a98dee4f0aa4bc6f9292d529e1cd834aa94b1eb416e87b2a947088c0f654a1a91a01eaa4fcbad1e722e5213cc83704f21ebaa4ec14700f123f618f88fca9371f2c7195499905e4a22a4bc69f0ea206440a6549591a2524434d549384160d1a7acc6f31eb152462c88f94876b260c1da548f8c46028c706548da5521ebaa44c13d028e5224033548b8d36520c350548984fa01e2a43d0a50699521643b8bf6a90706748525481846a0db2a3fcc1516c2190c5f5547d975e307c6138bd916fa30cc5e28b970f8238aaa3dc6531ad151e65d48431177d51de8fa84d70ada1a6aa3acbb108622f1aa39cbab08622f02a38c1fb173151be1808868a8db00340a6421580260852a35d431112e3a847d95469873e0d22a33c27f0f65508e0d19422a8cb21c419183211c19518ea318c17186623e45e35463a8c62f144798c14a8c723ac4768bbca83b0c54a0e5461833e396aa2fc017284a12fc0d18010a8bb21dc5d15437a86650daa2dc90b1ad951665d78f39172d50962e99424a8af21c4820831900f1509600a85452849329648b8ca4a8ab5154a2b8c1311ca2ef2a2bc8e311ce2f0aa2acc19186223ec5e45453985a238c60a545191c223745e154038d7e019a917d44f2806224a783cf07245d513e79c944d972a3d0c5c9544b869a0d1c1c580dea89305dc0bc834ca88f0e2475e4cd7a6ee335aa22cf790d4518be324862f16a9510e4828ca4a883305461688fb178950fe5f48be311f62edaa1ed43d1f0b3e1461688f1178950f65e38c3311ee30baa1dc38b1d794f8e18993e2a8730fa4a1bcf3912d60edaa1ad04100f150ce1f483e3170950c65d48d41177d50be9bb834882a30b8c0a8542d925a35c2a15d42b182e239c5e3542b91b623645de542980123e6aa13c31d063e01f2a12d41f0d45508e040819b1f2a1a8a669c91719a5508618392d0a83f05b40cd814ca83b101c1a6541b80ee22729ebc5cd27ad40b62ea902d00195066006803b1139502e63e940aa82f00342c7936f8baa4dba2d1cbaf184e30cc61685a3172d3c2618c8f08a82b2ecc61b8b9b280238caa09c83d022d5046a028bee87030e0461b8c3311ba30ba8a8d1511735503e2b0849f09a95036741869ea8174fec34d54099bbe00244a9c953184e1eec616540787722eba15ec0d301a2108415e80669e0f3c1c8ba88f1179150165ee862d17fd500e5d587bb1759500661587bb18614ffe1ee83b8825304a41ac8130a7f73e5424f807ca7f300245d78bc5182a2d849f7c3b921522b1274cce9917054fb65e98c1b16ee303c31a8c1c9acf359c88453e98b8e1a7c85285fca7c70e1c57353d78e0a3c3c72d8622a78f2ebc6778b96a7871bcc94453c1893a13ea4a9c009175e254c5cb4eb39d662f0c4798c12a7770e841a453af842e0af2711ce0d1c454e2e31f8bf29ac700346b153858b9a4a229c1c8df18254d7e1898ddca6a330c460c88f518694d0638593278d364c462e985d500f94bd66118bef17ba30dc618855718314b4648d8868a51300249448c3487030e0461a88d71859429605290a4a51321dc5fd527d985e2f1c47d8c169ddf30e47388eef186549ee2e985d500f549b67888c37185e238c60b524fa07e2252918c06300ca1092917cc37185e23945e3438191aa0e02908c61109f5478e0d1819b1c49465e17a8bbea22f40fc88b8c20a32b0a040f6518388aa115c007517591ae3c1a88bcc290f7230ba875c2e305b61eba871c1a303361a7a86bc45b08b2003a852c169029918e631c8bd917f618cc60a50539f1e30d48298c36a12330cc43a8bfc81c704b4097816f01c542365d68bc3172a304c89e8b5ea11711249d750838b9a187a838cc8f115941561c38346a0a723ac60c4ed59daa2f927fdc70b0d3d3e3e7fd8f8f18653fee46a88df182d3d4e4d08f529fbb422c4404f8f91b230527c4c3a325a13dd61d183469ed330dc5fe86e9182d3b867708bf49ec730c45fc86e918253c467888c3111b2304a788c8d71e21)))) (q (q (q (ReplayFast.packedGroup 6 0x234229fc081002a14fc0a686a2ac570adcb14c16b00cd568ead195c8ac4f24144645625ab5a588e29e87acac4331c4451820b298d587e5e183dd172958762ca8591095201f2b0dc91124fd409e41a9026ac330aac63255978a8a338cacb8b3aa2171b148be8fd322160aac3d756178a862b2ab0ad08b11a1584e2a18afaac2331741568424ac1f0e6c100834ea85f0e6ca17560d871e23f41b2560b80c615c46cd5609920234c2b03c45700f256d62ea95b4ac0b08448be9564ac07158c351551b903e1f7ca8d4cad862632b2712ce2525fe066c8525563aac63892a8dd0eb0f5e0b343b944119f3620b422a84112a365806191868aaaa7150cab4955318b5573e2a195ceab132404ac455699be655a2affc45921ed57f634185feaac7429497f506797be2fcc8338bfc93af003c00889d68d171a2cab155fb802a1522afcd2ff15ce0d2c102917cabef541c6144e87a8da004474355f588b2232aaf9cbbf27322ea2af8d46b29a63b54a8387c127322edc8338bbc839b07343aa55ef88aa398403d55eda8662252ac4c81f119154962a29524aaeb0184aba556f97b65624ab755eb8e0e2322569c5d315a557a65fe94f1177235045d155e7977a35045d343cd918a0f3435155e581ae2caa014c0bd0051578e36185c71156229c205904d0ade1594af0d48b25fd577e67490eeabbb253436495db81e222aaaecd1930bf9575e8c98a1c8c9f0f6c45746498c9e19245f155d584fe3dcaae9c14b00f9574633785f89657171c595501d828640746a453bb915a4eec06a894c8a4716fc2914f659eca3d72ae7cacb26d905be0b7817106914d36337934ca91b37cca4655cd86420f5a7c8c2db07a5366e34d8d9b0d3d34c63618d310e32229c6788f9102d6287497f55cb89be188a514c011145142166f98823210957262e385f89baf10ac2188dd71789571e5e686e917a14a4e047808b0e5d375e647838f1bad104673085c70822286c3f28df30a8a45f49494c49a4ce56aa591cb23189249caae2c6ad0faa224aae1cb9307d22eaaae0c07d0a9156fe4498e3329a55236ab4948d001d2cee00b8b3aa91b208ca4655bd8a8a2b2aab7cb9f1a822ed2769c3232ade3b4c00655bb9a9214f43d94d49862a352403355b986fa2b12adbc1492516562a208ce610822286a730c3211cc156d6191956eab67114422790f6a6db45f49b655b18fc614f42da84cd0d8215caad7c08b011a11c280ac00d20293676ad5900f1b3956b682688acab570f4c1e8814304fe019aad4cc7126d5569e29e8572a6c30bbc9b055678b8e199cab34c878556321a328cf6110de19427b0cd651a5a3d8249ec1cf127956960c8816703a1568e97f866f23254aae35c92aaab4307ec9c34651947634b47509571193103960728b530ca22f2aacfd3f106cd56769ba8b74ab37034c97f5599ab3208446389190ab330adc3f38209209a14f47b74c25984a30448658848ab2f1a8c0b68fd2a5e30f8c9784c3b8cde30eaac8c0d5069d30ee2e38c3aa3e7562c8be91f2aaeb171c06d9574831b0634ac8559587d20edaac9c37907062d2aac8c183021d563e9338474ab1b100415783d088eb0c6c23a558ba2fa3892ac4d58317b5561e2a4936eab0b050c214558397961aa45e855818e163b6aabfc3cb0a7e1a8aabec40d18e155ee228844f001d55e619083d905ca05240074f7386463dcaabbc9d3042231c2abad17d0c0155ce2e9869d0d36050c29c8066aae31a94296869aaadf052c63e928b07a61a8c8be940302f2158c37144e989d201f287bc00d21ed55b643783d8aad72adc37154038d76500aab4c54310421eb2ab3c6b90bf155962fc860101b21a0aab1d28b22f926d64ae89b505f1558629f80109d1b0194746555f9aae0f5c16d828aaabb0adc214555b873e2b9a9f6ca6f14e228c4527876127d955662e9801102921a8aaabcbc507e62e5aaaac6e917bd554e0b686a2aaa321bc347928aaa9f2f8c2d38bcaaa9b101c18a94ecaa4f082c1a5541da83a0c5415595268c4b00ec01b8624aa972fcc5c7929116b1306e5bb8bd31836303aaa4cb7b185e30745d68b9516be07ec1bb8238aa8f499c1ea554596de2f9c5f28bb7138e2e226f7c9171bdd4e0e46e9382aa8723d45e1554190764662a9fd28114dd54f61cc9502aa6354c45cc552da22e54b4617553b873e0d1aa9cc7050e120042a9bc597107954d637a86f9002154ce60788ef183954c65ed8bed16fe308460b872316c554b66148bdb17da3084a968c16aa0f541c608548787a20b44245542ba85630dc60c88f317915146550948694a30ebc1b348e191c230d461688e517892386a288a5091bf237c61a8bc511ce305246fd53111c2237c5de5531983223e45e4552f8f7254b64068b1eaa572e240fd8b6eaa532e4c5f38bc1182235cc5ae5527880e0f42a92c5d323424dfca528010aa470f3ca05552191de0062a8fc3810dee39c27f7c3211fdd54761e387b2aa170c84a85551b8e1a0c8c0a5933d282d51be416890f28dd54660a483d8aa2f0c8c43855158b26165c3c0519586424654118800eaa2721c4a88c3212a1d51c6a388b7eaa1f01ec03e8079282553bea778be8aa1b0fcc802422390de088aa85c28707b154265df87c11781088e00782232329541e3548be6aa0b052437c869ea32b46540074c1b8c6a306aa81d4cd0205) (ReplayFast.packedGroup 6 0x4cf2b7ac1492a1601fc38696072de71514aac54c9906e0a14a6485450f695bc6746966899bb0c8c7bf928b19ba02d2b77c07f02921a74351856320623a3437183d702ee3b4cb778549002e0a2ab77c545050e01e2722c67311150f263548ce91a5a39141e456dd921e5bbcac08f9b2bfe5b72b77c90f119a5604aff516f836a45bab6fc4592dbd02461ca8090ac931af448a9648addb0ea444656eb98461f9c615474b87521d2c7a256e9979248f45b24dd1923e16e46e856e7977e48f45ad56e58fce5b5416687ae9f5f21ac7d78864968f112c5a35321875619e499056e3a51a2d92b70c3930892536a52bc00d0022295ab6fc9072dbb20b446549ff801a004400789fe94af003c52b56db9ade4222b59d6b317fd5b4e1ee923d21122d22b0dc2b310d158364898d2eac0b19e47dd55ef8ad616faaf5d1cb0e59544606286ab0bbd543661996c3183d50de19294368ebf19343af511b8b9a446a9ebc3232a214716478950c9ffb1c249eb411988b204624cac1a3132922964528ffca1d723948e24645863e1912796c31f1e59383e4d98e0e9c2720bcaf58a091afe232438890ea94c724645318aab25952a2648e8a891c26323a875c0770f02045c16d87b521d6159479e404386e6010a0c4c58103110576853815ca7db37a49f651c391de470aa25c06128951d2e492874aa03b407403355e58b8e5812769c14b1da5525ea829496a22b0dcc88a4523806a148a31eceaf0c79534678394d0a0d32364834475f91f61d7aad1c6692475557e31596d2a90f1b0cad149b5811a26d221fc43f290d4f9618a955e823320ec08c499580fe26529c4c17727c903263c380c8914b22949c4463591c618d28a0c06522814a1e18a9286aaa71c2caa955c9888e5832274d31109d15076032941ca9f317dca7c54b98ba652e2015c647005513b600b835c853713b414d4d738c8635ca7d3c7071f4d37de4928df69dcb08d477255438d8a5792842c0612109532641b95eea84b1c0cb0d54218ff250827acc6531eb1505ea0b8c7ca43350946714f89862e3e22878c5cb243143a632f90f09eef15c487440878b96021a54ac5c71eed11fe23f8a949e1b08d478653078dee4c1a9e7c6c32b9123e647c9542a6bf0e1c9af5175916245d2908c59324214c6618b93ce9e67020c79952a78aa24a9a899c5f7263106460c894c88c3318648994aa7893e2a9a909c2bb24255b6687787270e5e1bac0db56d78116023423956d58fce1dbab69c0c50d5644eab68c6eb035a1ca2b67c45b1d0d5b363f888a6ad97027416356c9a9ba2f445da8b87227a2d42b63cbd1176a2e1c3708b50ad8b150c2de56c38fce5a7e3b6969f0edd5b063f395990edd5afe2e98ca2ad7b10c4b4156bbad7622b40b5841ead771594401567f977a2f04b5b8bb4a11b10c484656778cca222aa65c6bd2cee3a5445382bb29963efcb3f841e99db33b45cd56b9983a2e545af8bd70e462deab3ed67d18455ade3dc8b1ead6b21b481185baad672ee44738bf2accf599c5ca5683ad062e2ab58cbe311b22fbab57cd4126c62aea312c5cd0c421f7c438876f015a0794312568f97de2f245cd968f186d5ab64918d1cad5715943b6519f8412467ab54c56d0ed95a9e79c8d8925194b9633b92e49cef19dc6dc4631818618c450789bf1cee432419856a58cee3d1ab51d40f23655a864d58a54ad3f503cb4ed4a5059a1ecab4dc3a523915a661d691c8a147248c33b90a28e970c24132826703c2457410c849305721d2ab4bcbe517122fa45838b6e95870f741b781b501860cac6b5839713b62b0c5bf56958dd6312ab46cbc92d1a2e6ab15d69106920d2c918962aad270adc033511b862617542e9911b2ca63642b48c0a502d2037ab47cc192d1b4ecc5b2568b86ee2d92b44c5710ad221b2b41cba317be2fcc5dc968316a9599e5c288fb171d587e5bd8bad172a2f0cb0f83712ccd5a1e5c887b917255a165c88b671fb22e12846d08d17d15a0e47d913cad0300542ea96370d4559fe0b581711f321a7c2c28754a9973a5435e911d191e32342b594cb1b3559f65cd8bdd17021c8c5b2567b977e2ea45c88c2317ca303c5ad9679886244f26bac5a7018606d46ba4f23922e3c8ab3bc9150d7a3a54453904d0aca15aca65960aab4f569cad65675a1c6366ab39d2790ec559c6a6a850aacdf3e2c1b5566d97622fb461b8c1716c62f1c5cc966ba8ea44f2b34c571101133b65f78bff19da2d92b33cbf917d233b45af566580f201f403d8e86aa4f566c18c80d32a4e45f2291c03b00fa148ab31c5c70d7219a42fc566182da3de2179c31705e5597ea558ae6acbb12ec5ee565b85620acc1a6565991e24e62b2bc6732245275e00689d6acab242c6f04ebf83de3afa857c677215d365625d8349068e02dc0f78d94aca7078401c565190ee2dc2b27d25f14dd59360f79386ac9714d46cd56498fce229ab23c2b1056e123a7dbc5c70d863eda47cc8f711f2304aaa1d54317793e2e34d8f8b0d455916a4e869c80530314014564394722922affc44b089a43da4f5d61513d657fc46856418ffa081c3b9563f84221dcab1ecbb7170a3bd45a7563b96de2dd45b38b6b1ae62d22b1ccba717422e0c5ce8d73169958de2c88548ac6b34ec4568773056e107ab19c6c32ac558c66098be917862e546b98b5eac5f3f54456562d88b2)) (q (ReplayFast.packedGroup 6 0x55b41e8869907fe499c2008e4b04360ea41324c8b84460a8434789350ffe13a42e98c7d0b8213ecb84493589d2174c63e868f2a1e21bc9b893268d1f13a411182a118fa5d8cb8d85d3156913a663e869b09d2544c2e1c4a32ee113a61118c7d19c64dac2008fef15690a8648b893484474d4c64580830102088c15084ef048a162cbcb85c32b6a13a400b8c451c064192274d3111c6a13a22e1d78d2f2d0a8664582232f2e56a42e195b525ea425c15084f500764f5c438868f07a60f64818955183ce49c2150c2230b8656a4a2a92f52a5a445c352889314e2293cada808301020a842e995611c6a12a2150d3d700fa21c4622868f1bd20f4c1ec83db04d2079c3c0880b054230922e1d5a9010602043638c7109ba5544438832106464f5cb0e84f52ac2170aad4d0212b525bc2bcbcc8b2f2e5e6604180810ba6558434d5797991631f4bcac07d2f2708cc276579197de2f745cd8b8116ca00ac611553d84663b5c7da83650b2254f2a5ccc7d1062338c730807c9917322ca5c578fab6a5d8c02d978b8022003c0ecc03b03b15dc63be877905c220f2b84d3d72a1e13644389709107a55b4bb894b502861a641e885732d255c6e7308833001d07660ec94acad735ae46094c8baf1a322a8a4c80d17cd36768a48c1899173f9c1118c7d1916367443785d32a1e546441e9771296a0f442069325043554663bd823103ce546408b5371a2d208cc9b857098f0252b40f39518a6e33ed41b2883d07324dc2ad4c6c7243631c4364894d04fe5c6aa8ec88b0a3209926cec8710d361a74b8493d69917322c4378d9d0fda14f4456951d0d3d322e43895a919161fbc4564fe7872e3f9abbfd67f176d5ca64a68f28ae13128c0a496a38efa2ccc3bc4223a6a6088c49695b52e1213b4b5182332efd5c2611194b9925a5a8c88c94b8aa9b5534104950ea97356d4a5c916900fe5d8c41e56bf89d6131456956a3910a577684a867ca64f13ecbc58ca28447088c040808309da55dcaee84ef048a162c993978d20ca31f4267977f24363fda993d727044e4c9aaeed78d282555de2c8858d0ef1504e63e869b0ba6594cb5f44ed8ef616543be422389da088caee957728255776aee8c712eca554426293d710e15776b5581431a761db4b5188aca82757743f396d52e52228c55f97090f65088eb9397292d5605240a194131a76088ca91876cae531f9c8c8876d2d47133c90d44ed89da5e34b9495772d455e3663895511e6d5ca663e96ab028634ec3b7876d2e524f04bc5d6530ef95aae34f8f990ac25aaab51c7e72daa5a8c3b644ed89da5c9c63e978b2ae61ff4b94578b89f600e43be578991e229345378ec71e862de2bc3c45708aa3deabc2c91f25c935de1cb8d76af071634290558580ca1aec9b55579864255e41e883d905665612111c07f010649ec1018222af035c44b8f577f89d2131403e577d8df25d8a6d1c3231b45295e37a86f914ad1d2e48f874b25ca01228bdcbed18422f6c5cc8b7f00562d8a52bd131202a275c4ff8a57005645eabbdc30b05520acc1e8577985720862bbbd4032ae555b6bb8956d0d395dd603f808305ba2ccc1ec83d104c2050caae5773802e436abb8cc7d050209dcab9807aa97356d479b810329715dbe13f8fd30f655db648a95dcaed701241335769aeca1db42b28066aecf500c9b557658ee20ae43b65763aa0a0524ada950b00f1541603f80812de5532648a86bd1d2a532449a840f243615ac64687550e9e541433b81d0aec3110c46656ef81025bbabafcd53293d5d76061832eaeb72acc57a8b3518d55d665578af1166231aababc57110095d5601d80370c4d5d4e1d48cc8aea3020403f814900f2556414585632a8d229648b88a512695d3e17f822904c95d3626290da9f233e441eb574b90da218c16b830aae93244ca6491a90d9233c2ba3c7c117255d160808e5aae87225c44a95f70f823b52ba0c91326595cfeb9f8bcb0c862d42b9fc63f0c9a2d4ab9ec3ad2ced5cee29485270ace16fab9ccba717c62ef45ac8b8f07ba48f2b9bcac516955b26b648b9eae6b303c6098bd11c9a3042325c3dd0c7e2774511911308d6192c0d99060ae672e7c9a58b68ae6301d4187567d97de59f460c572f85160f5274dc6a31d361a72b96cc2917322f1c61789c716fd170e34d85990d8e170aaa2d54517d13ff63828709001e3ff26bbc31b089e35dab95c7b91fb159fe5e1967f177d5a1eb438b949af335e46b957298eda22b4264921aae4f1b246388d3b2e4b08343b75723856e086ab90c2d704c95c7e15d84289b9b03ec6e655ddabba5322b8ec03700720da2b8dd70928cd5c665c08b3716c95c5e4429715875619f2b89c3ab23915bd69b18ac6abab114407e8d42a03b4cf400791832de9105e205901d2baa105a80ecc7113a61fb480e56078e1a581ab88c0632e2155363b787710ade5534b88c06110095c3e030821118c55c361d19092ae170c5420391e90692084406a80669a931fa46a455778fce55dc3b757098d220f52b83d0c512a23abab82c6e70dd624fc50092a70f393dee03a8e5b06363dea1e6c7b526220f32b81d28b05155c061f990ceadff169c8308850adfb25445ee56fb90ee2d92b7cc70d08ae2332b7bc6af0d5a4182abec1ad0e5925ce18d89728087283c4be89bf00855326453957d11514cf6a6483230296) (ReplayFast.packedGroup 6 0x3dce11683970ef62ad4769877d192a128c1b58f731f153e669f08ae69ee7221c39b888a9ecf20cc3da45fb8d2a17ec040870d08ae0524b7c92c31fe64c0c47f8f6706420f4c1ec95511f313d9e0a484570e1a01fc0409607292e174c18a869d1f323a34b974da3904a045a2fdc6952a7a541418d84530bf6542c00a814b1ee6368c1e9870b1ece3dec47f93cd267a0e3481845fb88a63ed411985faaa171a54a85955d8e163decaa6c83b1d5154f634a890b08864b0c934870b1ef541ae00b800f09f620ec835551d87465472a8cc321001e460c41d951889c320ec270807aaa5b05bc0ea4f738d2a545c00985d5029631f400686a31072150c29a8eb91ee5545e22a8f12aa272f8ca5e8be8aa171a5455a93ab156e3c4c00855058d2a4c0c37b89091a8e5e1a818d02f2062561aa64cb5916a254bc5ae473b991a4dba34ac73b24ba1a52a5cc07f00f20c8ca4b54b5ae2a221a70cce19001d36be6d78a3289bb15b426e4d558b4e3aaa39dc0390d2a4ff439d8e19001e068c0d08fb499bb1edc3b7473b80721a549fe97491da64ec4a5a881d220a24d46aa81430e761be466e473b956e1cec08b54b580721a544ca93fd156e52d455a800d1dc6368aa5ad3fd002a00446c5882905a6247c39a886aa82730c4611878517b91a56a0980391e6e21bc34a94b5297201fc0d183d92a16079c41e877aa973003c1408ab707b152d67698f369b171c5c0ef96a299bb068c66e8ab50a8a46848188d8a99bb06840d18cdca92f5c0c1ec473b90660a143da8da30a8a00ea169c2d705a61dea39ac7350e762212771c2d905ba1dea398c7311dc5504e01c93fd8b26165c3bc53ed90ee30da7a0d72d184100e67a0979300714f5e60e8b5f16f600ac5eb5149a2922fa2756c4f91d593d0601c93111e6d16ce5f796e317fd096eb738be4807300e412d891f0b663d0400b8e19001e052474d85cd110a19cc8cac4fb1da13d0601c825b0b663b4c1118ab52eee15cc7a09559094646527a0c91f05f63d047005195a32a5a8c0a4831b08a20f4a8cac25b1da600e42d982230ae62ad4bbb891f0566484c4368f418e8222122d9c91f103a441449a97672eee17342d9493584fe1f943d7425b80723d0449a801727ae173412d89232ee216ce442867309f5096e49a83211e82096c2d9919500fe052441e83d703ce1dea2d9c32103c2078c3bd83cb07a1096e9eb80390b9a24d400b8f412ee213ec339888b002653249f6825b080e102419e92030d7616cc8ca94971f2a14aa12dc0172ee213ec009825b2e46465403f883d22d1096e19082270ef620f416b906d0796096cbba53ed807219cc00b801329925534bc0876f0eda081caae850f280605c43a853d7879e24d67a089351e6d4dc65eb880d17a949ee8908c229e8300e47a094c92af649ea9b5c50f0ea149eebb1971a9e8300e4a648ed32b0a5d9c93d977d08823d0293dcab72b6a5e3c55a87eb0a8a00444198afa9e8300e4a648ed32b0a4ec4bb3806106363d0455b978f2e3e56aa7a0c4512ef9088e0a58f4118f900e6111979300713e668188f99205f018c817422384463b4c01c88272aee1de435184f52ba500e601c901788a22ada7b9ce8d0dc60a2c0bc8f728543150c150500790ee53c2150c831193d088e1509793044509ee13d869e9fef16442c68ed684f70c843638c71243609ec1eb42a18072088c98882a110e255fc03e4f41ac063d02111c0392af6088a776c51904c1088e01c8223189f110455b49358ba61754a874223844600e455b89352ee2313c769c5d31c97175455a4c4f82924ec4b7786a309464f5a49ac1492a0a01e42ea8934956f5a8c03b93fc926b4ec434e86a32062158c2a286e3156a05dc19185c39f223b4a111c0392af6088a1e5c2e31079088e11182a18baa545a111cab50ba621c42b983cb0d921a8cb9485c28073088cba495b50072209c276877909ea3bb201cd25d2e9200e41908e192a32003c40e814925160f4c1ec81e70542018c0bc8f98854349c42144039ae9256d41508ab50ba615cc01c84a32ab21a8c41481430ef61b8c16985710ad2219a2b9c69b0d3a0524b5184e9894600ea150d5b52ec65e3c40e8df3022e2bfc0a1927b1a1500e6ba48e8d0efa1de401c88291666174c1458149276240c41ea4223a6a6088c27495b5054215cc55b95a9189e13b400b8e0309d23fdc11392670ad224d4645c4ef20c924d6936893525e9313e988950f1c6a312627a8c4e956f020c74684ed156e5d5c3b7876d03c215b4145956a956f20c4730877909ea2bfa2b9c22309d256d42b98ab70642005cbb8937109f52ade2b9822309d256d41508e8d2eae2adc352950f2ea2174c00893b1222e49b4bb884eb25ea5214a9690971d421a3c5378a31043231246f493ed270e12eca954c49875208ac17e825e956f1dbc3b69771093a15b49eb803b24ce401a2b9c2a1044613a42b996f12f1d15ce274978f0fd23f4c6248143156e21bc3d586a289d32294200c9171a710a861118c7d080252e4bcc950f27ae13a4abb82a109de54f2150c2a10ffe13642b94935aa5a425c88b83db2e864fb434784bb21391a3e43b8bcc8ae713b47fb92670ae6162c80b44e9af3231f427695772ca63fdca098771099e499a200c223054231f4274886f0ba61a3ca8789350ffe322cbb895190eee20f416b94b505ba))) (q (q (ReplayFast.packedGroup 6 0xd46aa478f8f1e2f4a612c6390d861b048be803515421a2c2e388d108f627fc6129063195a11648cb8116984b171c55089ff281230924ffc08113fd50264688459045a045c2c6877e984b2a84468868b006a171c7c586a3283e066c85280b1198a0e54afe447b91a210ac46488d3006a171c3ff95b71262113423c847b08fa530c08b8c2528123a447fb807ca813004c57591d8984b55dc2e386a31d2204cca9394088c732a8434585c70d3647d471288d1104a1a2c55080350c72171c34d91f52aca3094ab9880b28fa5a060048bd9185a3f763c28c1e9c5f38bc03c4c258b8e1a6c8fa869d006a34047db89052c66234cb5d808113fe01942a4880b094630fc6128009184e30b43dc8c1e984b37a42918c251fba309c60f8b7d178a271c5cb4c2594b2297c6b28a4f184958d601a9614ac27005c0f296370aca1dcab00c5c70d3a5594ab1813d2c6957ce2e3869b010601fc7ca9562995b32b406995fcabcb202c6aac0091aa956de41d8f131192112c4984fb3a22e34b451d95b7249e3ecc64c95f2ab6f30bc6149323184156d64818fb6aae73894468547da22e39c40048bd9182a30b46198baf172e169c95fc3e91fc52a86550870d0e162094835cea9022d418e00496dd28f92a8601a86f70dca231455086a50d86547c95f48c58e161c3483588c50996418a550c0350dee1c34385868b0b8e418cb518ab7002a5c0c818849d09ce232c169948b0d4255943bd930b029a2a84115893102ce148c244836f0012309c60f8c3316fa2ebc97d8b96aabb28cc3dd91faa57f445c0048bd917f6305461692bf1865550601a9428a9b71c2c3868116a9873124008548188aa580403d432186422ad2a26c4cb22630f3c89888708d171a2c9d753f5aaee1a6a9d7d517274a114c18d88392b6e3dea8f8c5c7079e1db4bb288711eee55cc898c32315690e9e0e183a69aab445c7388bd9182a30b460f8c330f0a355283fcc27183e1f0461948c58dee1c3438580352eca1dc483196a32bca084cb8184e725411a2e386955c8a470024616411d90ea4fd201ac11d006a1c1c7a44035823a171c5678035105e21c41a9877a806b04745678523006a20e41ce835711a100d6291811d0b8e19b4442933112122b3c34584c31d3600d40a392f3001900d633685c71eda00d2291c11d0cda221447f93310a462424a61870b11893f360f4877a918b19b42e38acf1e9e2214469868b29f217f435284ab0dca0dbc99c8d99073255244628bc7177e41fc9b448c5aa92445c4628b7f185230845d88b991c1b42246729232918b48bc5378a751462252446283e31c1a0bd4239961316b606d46074e0d96ea2dc45a48b67036a18dc8f848c597523a643b3468b8cda171c2fc86c10b7e4d542954523823a19b444289092662171c1e791310d16148c41c93a48a47171c11180358a46130c01a803b2e75148e2e385f90d82148c2df84eb0a411a2e89885c7079e047433688850e161c3446288c1022e1384191814b0d1628742fc411d8b8e04743838cab269e13e427b8e0d25a63fcc7e68ab6a5a73e2c2a48e9b00c63a0a706c707269e13dc27c86570b8e0f3c89882231c1944c62e38871105e0f3c99e83232dde2bfcb8196f2a0c71c2c386953ca02b08ac3bf49ff91a2066c74d921f0d45275e27d8778898f241c443428f904a324a02ecde92f1228c46128a4b1a5a0174a26411d8b8e3db408e882f235e3cdc57f854520c62b2c66196df22fa23fc26395e0823b171c7b693af072e0e3408e91af15be2ad208ed3af0b8e04748fa8f3f051e1c2c38693c113ae018c3608a9529fe51b444195c093af135caa09702851f5bdc9698870823b0e341cb83990b8e3db4a61966329b60474441957f2b820a3c372870d2e060034898829d145240544ff89d71b465c8a147d5c12afe171c8f988cd00ca0184b67411d8b8e3db410b93cf0bf217fc08e86c123260c7c051828f0e161c3400682bd88b25202147c0152986171c74d96810106324c14783110ffe0af2a6dc38d0732114c18d94db110655fcb7c95c11ef5536e2e393cf0bf2047434595b4a75f171c7b693bf00924ebc6d491af156a221c26590db2e125c529d7c5c71eda4ebc8fa888b0be246849a093c12d454ebe2e393bf1e6e01249d7870b0e1a221c46288c11d52536ab91c75f0031570622c9268a75f171c7b694c325e6221c47f89070ffe5c841888da9084247cc8ecc28f275d465eae08e90984b37a4612884910965a148cb923323b22dd2b90c22d061d5706ab08ff72b8133465e38b7f18422ec46688b98ae3f07ec1ee9358ae370dc45a45715a3e6083413382b50ee947ce2e391f2ae131c2c38688c529b608a41b58365063e4122b81c70b0e1a0042b7bc49d28ed5bbe38588352b9d5b8e2d38a211496266c396872f1d761bacb7b56138f0e4da2b03d73116665c82b01c0cd0bfd37fe3388dfeab5719b467355a9a3ea1ed2ac3d04f279d56162e386c32bc622ac82790fd0c01530e48594c32aff1c2c6a354c39216496cab6818f001a530a90acd650b4e4852a61d56d1216595422483930e0e232c82494c2aadb242c386927eaad720cc95055519062584aa9ec4fb2d45542e65190db0426019426a5505845a0e5ca65cb3f1fb54f8648a94ca94bb2e745d68b6917562ec452e8b82a5872e7c5d6879316d140c6abb84a32d45) (ReplayFast.packedGroup 6 0x1ae462d85ad006a358c0cd8ff28b5b01fc41b85ad192d309615d82b91e1107460e88c248f171e2c5bd41d1823e3e2c57781d09f9b2dfc3e58b7a95df1c2c386800d106e11ec2e3887115de029c7e685fc9d172e9c5a68e8b17393f3628887789f173e2c612c11f0b8e30947f98c5b23c62ada7c5c47b023e07442618aff905e536c4d9ce1715fd074608f81d1184a26ca7bcd213225138963379602994f02042a18e909367074408f85c718b6338c34e89b32aea566c64b8e25286a558a64bc07f267a05324d9c47b03a2325a4a9cc9708f5074601a81d1023e50a441b8aee8b5b018c0308afb10121514a5041f788b207da0e8c11f105e536c0e8811f105e171c97f88712916029c2a28fcd00f507460e8870d0e16047c99e901d2e0601d4a0c41d18e1a1c2c08f85c70d864c2c7bc948b0a8a07421e3c0a715690746438882f014e2ad40b3ce17022d047e23d80350b8e047c46981672a3e39c435c86670d361d3c2d68f952acd059e4d9928a823f11ec2e383c70d721bdc3338d070d36254c7ca80810b5a16343a787510a5224440b381d1023e48d24a9c3c72ace11ea1e3c3c70c73171c6d443c7878e329c23d80350b8e254c26884c30012309c6168c1f172e18e42d18a6f146248ccadb9615012e20e487b92d3284623f41b64639806a0f1c0048baf172e30544a994f9194e11ec2e386c30d3a18e434d8b2b02662f14a488b6107ba10bc7ac4953994e11ec4a98c972eca45f24a9c0350012307c5cb8c27185a254c36183c70b4629bc518923316fa29c451f9117194e171cadb9615012e202c41c879d21ee14b422d8f8b119a34dc4984ff18b1a128c74d4953878e329c23d80350b8e1a6c34e852d0266521c88b8009184e2e5c6198baf12a60fa42158ff1283d3e36031853900f2053264bc5c72ba2442a1e3cca723e2329c01a8009184e307c1e38c970b8e1b0ca9143c7806a00246138c1f1f1a329c64b847b18760f1a7c6cca71f1a47c623d84d123e13e3665380350012309c60f9443192f00d46198c2d0b8e545c7c6880b107243dc0a4869d0d461a942968f43192e3262a21c47b0b8e1b0c34e94870d365106a4893a4a83f1e7464b924e9f3730bc5ca83e91759329e00480352a9a3e6a19bc337194e4a9a945c6c32bc6229c455928b0576200a2aac5590aaa1c9aa0dc4eb0951505e7df88aca75f018c2668aaca5d72e4c5ca900517312ab62e385f9155a4bfa945c5c7099a1594a4386a0a473338c34d869d0a7a04f46f99488a217171c34e919325fd42a64828fc48acf47d426b87b10ace42a2550caa10f6142a61688866a0c70e2c1b34fb782ea23127bcc6c30e1a171c99e9417079e5c0c55a4f59972e501c8549032878f171c361869b0d3a050c1e393a508a64c94a489193261538be2298e2e9c9f0c1410582669c5f0c6c9d2928b105a20ac712c1491ef531fe025812698db243cbb048f9840e1dba0c8c191024d231669d8067115a1a2e15b876e878f0f1c63688ac8c7324147db4625a96e28a21d0c3a1212515ce7ea923889e723e4a20447b8c721c1c23d8ff309e6486434588c50ae6546c2f88624918b18e423d8e130d16171caa9890d0e0e3fcc2799219105e51dc46286c522fa1b046f985bb0f5e2a861548866918b38947f9468b8c7211ec38385730d7230922b9cff30b8e316c34e819b156d13ce41787072a2e573c63f811688f718e438385c708f620947f68dcb13fe2ada23dc47b0c721c1c2e384f30ae61a2c8be86c3195a5d947c585f10c411a2e2e388710d361a74a4896130162558c0ef94ce8ae7171c4388707079e0c8cbaa84cb23e113ce31c868b0e0e13cc2b986c32c6915ce7f685c70e0e1a6c34e95f3033655dc08b44f38d16231223dc6390e0e171c23d882513fe18e42b9847b104a3fb455086c10b8e13cc6aac707010613e47279196954311ec2b98639104a3fb438385c70d3647d471245738c721c1c9d7447b8ae61b0c01a86390d1611ec35295e48ae711ec2b986390e0e171c34d869d23ea558c97581991a22188427b803b0cb258dc03285c710e20c5c8f9447b8ae618e434587070b8e3fb44ff8aa1275651dc712963308f645f2550c5c70e0e27fc3458035022e56dc36195f28ae718e43458707006a171c462880b1072088c2b986a50d8635522b9c69d0ae60524a8c48c58e0e545c01a85c718fe3e3408b86c327e91a2e38385c728f6341c7ac80ab033213e427b84e700764b4c8c18fec8c73171c31c868b0d721bdc6838c5b19c63fcc0cd84fb28351a2e31c882f1542231434586c522163094ab48c77a7821de2345c6390d1623147f99219105e171c62d89d6954318e4417868b0b8e2a847f9921928ee31dcaa989d698ef3fcc7128c25905e23247f9803522fa1b0cb0b95b71262113408b4aa18c7220bc75494da8c73171c550863910e231dc61286b92b6a32b434d4c25984a18e42e3887115421a2c656869b0d461b148be8f792eca132c47e4cadaaee3e543b697112ed1309631c8aa10d1600d42e386c328861a6cb0095771f2918e6550868b006a171c31c86b91a0e56d434d852d23ea389446688d111a62434488880b1072445c7d995631496051c6128de9001230b45be8ec71789309671784a3187d18e655080350b8e18e435286c3184a5bdc3bc880b104a3552612c6390d861a94612880b104a)) (q (ReplayFast.packedGroup 6 0x54a416487a309c65444b434707844e13b2373c689185a1e2c60e4689a08649145be467f982a309c5ec96b7183d138e911867f17ea2abc5e985a72dfe1b9c27189648cff19fc5ea87b90f4119fe91189670976398cb7f84e31d25189641c8d6288f711ec7ee8bd88ae72f6425d8c1e8a3b2f8c6288c0e89c3137c731447b8f061e3a213cb9f1c9a2ea2208cc63041a019a0afce3b02bd0e760ec92f2857b56bc8308c6907be11aa14ec0150f020a5e2e984a31d210a06b70829c83b31c2c386954d001e5c0c00681d881df00bc077427d891612449339377057605c42134279910a1dfc7d785151c0109d635494e683ef00245d7414d80122faa08fc7b91c9a0bd408ed2791d8902ae6088c0f171e48cc5ba4087aa9e2fa203dc8ab0ae6229a01dd73517c500d623d811f006a1bdc48692aa806b047c043881f00f6280c043803508f6047c03d80ab0076207c8be86c51be6053413e95bd0b8e43dc0069755023905362d78543154100ee2e3808718b600d4055807b023e207c91c90f7205a338c0078e5b0076328408e40ab810e01ec03f8083156e3fca03dc035010e01eca14811f121e2d1a03dc0352852021c08f814d0b8e02ac23d8087208207dc2618aef00f507de2e3904108f6566c27040ab810e047caa080ab029b45f434490848157047cb0480ab084211ec0a684c30e1a021c13c81d704ea07dc57f427588f6047cad8827484f343c4aa1948d00f5053601a811f010e05348be8689210a50a20a6c0352852047c23d80872b62053413acdf304f2019a0fbc1412309053604380ab023e207c2e38601291603442a289b2815700d408f808700121042043c11f01562094043811f2c1200d433f946282531894b6e40ab823e582401a808728c61c2c38696dd015620b431240ab8e1a1c2c08f9609006a518c46996dd1196112c3124087810e02ac08f81290d8a45f4360814d0bee07dc1898f792cb6209408f847b0b8e58b44688867284616bc743414d825245f43628087023e0534400963e829b0a0404381290156047c41283130d821b1408f847b0b8e58b4468845b1d0e0534069839d0c720d5cafc414d8d8a171c29f85af18761b048be8e91029a59947f88275040a14942f99447008d0a06094917d015607de717811e83a30ac44334129810e02ac09481d129f2171c34e847b269a1a6c7ca829703161634a4884d11dae35ec1ce949506260d5c57341d18b8e02ac34d94410253047c41280ab2ae602ac2e393f50b8e1a740a488d108aa045a043c0ab08f6047cb0485c703a2134426680871bca243c09481f70d361a8c362917d060e378ca369423119907de48794911f2a16bc6f18863060e201a094cc6d023d021e08f8825050200d408f9609015607dc35280870e0e2342043c1d103ee17c4362828129f211ec26684c30156171c468942303aa11640948e870a261474a1385990d220e748cb8363010d07de0e88281023e582423d80350156171c34d869d1f2a04cc14b81f7292a10ac8488009057a30520fbc47b03a20a04a7c8b2a83a302ac08f85c703ee0a040e8890f0cfe20ac4a986c50d8249fc7434953823e171c34e8dd90336558a33fc11f0b6b243c46441d18156047c33f828103a21a942da8035023e5824383c42b001230545cb8baf18662f145b0945926c6469a31cc22d073916d623d866f03a21b04362828103ee02ac08f85c70b6a3a1c22d867e8b6b16bc27785208b5b066c17dcff10d450af65e295571eb22d82140c0ab023e31b408f80ab050238bc8be428183ee02ac08f96090b8e1a6c34e81492ac20a04b1b859100ca40bc007828b03090a0605593a484eb16bcbc141f7823e02ac416962c83a3254c055c47b023e0744385870d001a09d44169057015607dc2668a1d26de53fc0a0806705f6309483c40ab83a21c2c386800d04ea02ac0fbc11f22fa0bec23d882d08b208d43bf82e50a1e0abc43340ab823e1c2c38681d1001a20b4528870b0e1a0744006847b04ea287405580b1006a43c40fb427583a20a0413a83192b36034c8be8f792c7d09d601a87070b8e11ec0e882811c4a315c08f870b0e1a0034416801500261b94b0482750d4a1b148be948110020bec2d6886684eb047c23d882d002a004c2e3827525fe0344a4588010a921dd403285b52742084a140c11f0e161c340e8800d105a11ec2e382810632566c069917d0bfe3de417d8235057a3362140c11f0e161c340e8800d105a294414045ad8b36002460a8b97175e47346194281823e1c2c38681d1001a0a048be82fb00260054416847b006a171c712831f08b207dc9e6823519b252ac1d782e50bfe299c77641f788b207da15ec51510cd0a060e8870b0e1a003497f80a3014e0af213ac015023e582423d814b26de0c8c22a83d30a9216d42b2946f205d074631c8035285211ec0e884c3023e20b403d828122fa0bec13a8459045e0b92140c11f105a29440e8847b098601ec383828120921164117831d06d90a060e8847b098601ec82b866f29fe047c416870b2c121154140822f2af1074601a94290b8e11ec08f81d10d1216b2528c90f24b107de0fb8a50906f2c4490e8b0c8b5b506c747823100f50746385847b0b8e2ab49d792ff02d21a842a484a3023e20b43bc411f83a21bdc23d8d070cce047c0529234823f047c0e886f71a0e11ec90295b50b8e) (q (ReplayFast.packedGroup 6 0x2fac0c28c330d5203b45d7801d03b23fcc4178e1309f213c421595ff17b22f14498863f1a820f8c5378a69141e252c1db82690f5e1f7c74b8c1e81e700742e680f301da06cc7d38535010235520d9c01d09f203ca0c2c0ed003a06140d9854309f23e9a0d9c18501da002460a801d073a076487b9589185a00d45f585cd1fe620bc0cf8f0b085e328431086a50eb6137c27886290ae62f646758e62830b03b400e81d909c603ce004801d073a076487b829d1fda04045238ca11f6a19148d840ed806a00245f58c15003a0e740ec8453274a233440580ed186606cc3548c2701e620ac2ca8c2d126232849b987bb01f629bc5388b61141e28fc3cf8269030a0ffc8778b9681e707641ce801d0012305407681b301e503b622993a5006a2fac2e680ed178a176c2c885950d361a8c65086a518e2039c07d8b612d2250742ce45db86364e9487b8a47014116765cb8d732bbe25ea291c0810b9a13e46aa85351f4d138e04085cd09f2355429a8de689c319245a9864116b10f3674683b5acd22cea14ec5cd033e066c17d8ca0844706bc5238ca11f6a3cb40ef40f3803a07641ce85cd04460ed47f68035053a03cc0a48e9b0d3a005c7469750876b115c8c180112ea903ce72d84e7194100761ce81d9003a03cc0048c151fe620bc46484e10a864084b0b842d0f6a30b4176878109be13bc5ec908b0a861ed4134842b175e00d45f59627085e0f3444f8bc51cc62e5c7fd89f307ba04cc1da44e1803a07641ce827a885f5b9460f442d8a86326cb0b82ed0ef50f3641a88d12432509c2a188350102585c3da91af18e20b3415ed4511ff50a865f18bb71712469c5a9427b9fe620bc22d81168367114c9be97631ef503ce0ec801d073a3fcc41784571192045c2a182a12c2e0f3200ec035073a076400e80f3001230545f58bfb184e30cc354827b175e06cc6168eef26e612ac5378a312c2a20e487b82bd172e5a9c5b08e7d07220c742ce8097045a48cc86d8c1e884f1db465687712eca5d5c10483e59da61a6a13dc1d901e6110c1ce88d1119a20e413d42bd889200d41c38137054f446c6d4427b9ef6112418d81490312525c1198fc0800b319c0028e67131209ac1f28139077506ce41285b481e707641ce8035187200740048c15178a30cc5f586a9053a09ec0798baf1a8229bc50785dd0956116c87b88392c2a06cc22d917f0ae509ee0ec801d053a10ac01a8c3900122fec60a8bc517d630cc354839d04f62884b688c27167a2bf455c8b971ebe29bc5348a0f129654448a980f3175e116caca90f704da09bc135857522850a7646885e5119903ce0ec80f3104a4e9213dcc33006a2fac3548ce91a5a177c7af88971126350405b8b9707b641fc5d78315069a062410490f703b74c4443841b39b521dc41049310834f234422d870728124d020c4c14908ae0f4a089c2091da503ce00e893103b223241ce96f90c4903b6482976080870aac145401d83b2007448288cd1a8e0024aff401d83b23404291804303b200d461c839d001230545f58bfb184e2f145d7801d09c62e5c13d83dd16fa4834aaf811301da43dc41c842f048a430c5ec89db13be169c3c98983149e0edc7358799269503b65cb8b7d241a46bc5e2845b11a2202c4f380ed0f2603cc5ec411387ba10b41369305218503ceba68a1a81db05f417a83dd15fa2ae407689dd13be26fc52790d323962142076c17d05ea2bf455c8473158e069c5b080f71f6a069450d813d206e34ec14891cb10a229344df80c1865200960f7876e803b00d45f58baf178a305459e8afd157207641ce8c1f01e62e5c089868916fa062487b8575107255fc2178025003a0dbc060841d209a228cb2540c190720c4c01a8beb1b2a2f642778ed7262236a2012c7b9102209b47639643193900763dc82f5004a03b46258961129e267c0d989dd13be28c450789a5054e39340ed8c6921fe007406085de83674c3c15e418985ea1ee422d88d110163b1c5258a551476252464e813716c24b541d98ac6826f0c4c21340eda11e33cc75b40258dd606b423889dd13c228c45138eb70ec21d8cb6881b3096a176c012813701da256a089c9e508b6044a079cbaf178a00d45f58c15073a07647068b7d012e06241b7837316c21cf487b88390c720a745ec94271c9a331451a80f3006e27e42708ed683132f141ee8c152abe2bf455c822d031243dc0be845b0e7a23445b0880b036a44f491e842d1382270c51f8d5f144e32746b9826b0c0e57aa0c4cbc507ba305459e8afd157215d441c8639085e2f64b5b8e4d145a28dc518894b138a0624325427b987e361c2ca827b09cd138e8d78043073a36a42e984e3262201e46b144e3862600d4119820903da512c146447b987e08b46c3873d09cd044e6bd81131cb5109e07b9062822755fc68080351af658840899799040201f49888cb682270c4c6bd822d288e531c1c4938f02262a8c12e427bae4e5aac09e8d3b282e23120a6c4271755010e0ec8d01006a0e749d284530636202c41c88cd1ef605f40a48d511b0a0f64a4b921b114209a40f181e71f6a09ec2a6856115ae039c07b877306de0ebc29182370a5a30e40a684fd00122ae459e8c1517d6309c5e28c1f172e2d843dc8043147a1e8a0a6c14d0cfe30e423d814d2cfe220452c8a5f14c2356c6b28ce91476293c4fb8d5f0076) (ReplayFast.packedGroup 6 0x171c36184bf23ba4c2c33691f5235e4684a6044bf97362ecc38d860517920f7429a8bef1f2e1b0c2e3930b122622b44389137063a132c24f94eb23421a6c7ea84bf0e2d14d65e48b651af25ba2291c315069247a406d82b900cd13ce2fd8c0c89cf0fcc17a88f1267e11aa213c8f308be0c94a74839d80322e9217dc65725d247d4a7f42df83d221bc276877b10661e9c8d0800e857b3f4c3b9821104123dbc2b18066853b586459d4281a7064d4213dc0190e0a1844bb8422380321c142789770828f2fbcb2e8c2281db15cc5f5403597622eb44788b9c803300d400c86f712122324abf930309ce2ccc64a877c80bb4e649788a6f16f22ddc5b68a311c9900d601a800900ba03b45d78019106a4c1c61986f7010623244698911178a051c53a894911a22434616842b0446361cb0b8b7d2806430c1408b9680bb006401a86f700b906e60ba961083131f947eb886482ab08443b74147a7321edc81340ed8a8620d400c86f7193e4c44bb386a32b7a574a02ecff308b209ea01ac0352afe00246138019120630cc4868c2d0f7624445e288d3006a15d459e8afd0dee1c6c41c88d10856114c5d783e3273229a453a894b129203b45be82f508d611bc1be83b9076e09b402e40ed9072361a02ec17f02aa467201ac009073a43dc273839d001243dc00c86f7006a017414e8199028e32847da81de806b002400c8911178a240c6198c27121a30b43dd803511a606245d7939914ea25245388a3f149e29bc4df83e317d60e7487b817d167a2ae437b871b13d6202c0768b7d05ea3f6442782bd241a443c91e898108e606e44c6879d0a9e31a215ec009183e116c01a8beb0032240c619890d185a234c61386f7172e36a409b91af195a109c769862f09563ed479886a52a0503b622d822d0e7a27940768b60831300246138019120630cc4868c2d0f76234c1ce90f70dee052422b818914e228fc468880b13261e7a147c45311990a060408da9062646bc98882091fee0af20c4c14900321bdc8028f4307b61a940c4886f0d3909e6104876e825320ec46440eda47a2e5a02ec5cd00321bdc34e82fb0e86187a00ed4331705006600e88d300320174abf80ed02521c34ab6828f24f904a60068011001e28a46d19521168503b6469925b24d220ec16f82d504f249f202ec019003a234c738946309ce0764ac081288033007446984e700ba55fcae08da3001a00440078a29003223ec140405d80ba03b47a6405d803a234c27384f32b02076402e44e78e1a3e820ecc82d2be903b6386870b003a4994b8190f7001a003c51488f518e6006202ed0f727e628a200ec1d9073a0174417801d0ef209ec2778522803b00740ec803500ba0a3c07685fb073a088a188d6971741088e7f9827b08b6150c810960b2aa101760ec801d006a0a3c07685fb00ba32b418885cd10e21a6c35182232cc10c4601a801d01da01740ec828f195a17ec1ce83112caa5c1c4a891af22d220e4273822308b621bc76995051f6a08cca66927106ca1a9474697572c3e1db42558535176e2f1c7988bc08a6b14d4a738a6f14ea283c4a485dd0c7a4e441f994bc8a6b2fb460b8bb116c62b0c5cc44e7848a139cb51431180ba076400e828f0622148e01a93ab09da328c271d1af2ca50c4601a805d073a01f411185d30baa4c9a111c03501da017465681d90d361a8c7469757027a5aa4033407d802254f202ec1d900fa01742e6829d044627fa02ec07d03b23e8400e807d2ada03b401a85fb120e445c188880b118601744378ed32a0a08cc7da927106ca039c07b95451e820dbc75795f114de29c44be89bf149e58eca9496312c725a1497d94332dcd017618888c300ba03b400e890700fa00d42fd81d91c6a391c04084e30a464b4c7648e9a8a4713aca82906489c723f443d84eb20c90c4603e81d91405017603e808100ba174c2ea919500f1045ea2494ec80bb045c461801d120e01f4ab6808101da00d42fd839d03b238d402e86a50d3a468418881b3894613ea02ec03501da076471a880b218a445c00e807d2ada02042fd839d034e59fc0d983111d361a8c34e852d0a723ecc371897b02e6069407380f70cfa01746d4963080bb445c3be8d99045a01747a043118ffe06640a3813d1a863ed4210807909523e340338c3f062106ce00e807d2ada202c01a80ed0bf6445c0d3967f03b21ddc17d927103320dac1cc83972a920174a9841a797da2fa45f28087034e2f2a08bc07d010207644ff85d313ad01f601a801d0bf60e740d984e3118601f4291811689c706cc0ec8d47156d01f60d9839d118609141ce81b3118601f42e985d52f2a045a0d3c7851d5501f601a801d073a03b40ec8e352986241c72385fb0366242c46184e31dae069c2c694270b3201f429a86910dc605dc9e280b48b1b003474d858d1d21069e3ff80350bf61a7434d858d00fa14d40a08067034e36a42108311862247622c6c00d1f1a1522271c035003a17ec076839d03b238d4a6184fb0b1a46bc74841b3873a07644688185907203ce006978a81db076400e88ff119a116c076801d03b223fc6a3839d00ea1df2076c01d03b223fc4668eb908b6139a00ec01d03b20614079839d001203b427190f7036632840cf8ff289c7173401a8081106a150c69e8c5b194e0504371960b0f5910be0618e5e836703cc0048c15006a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x31ce3148c7318322f245c08c231bfa30dc5b28bdd18560df40da803f1ec24ee2639c657213221dc5f98bb916e2459c5fe8bf717460df43e0906898db540c8718d4298b70e343098d990cae131c628cc3917e130ee1899504987321dc6064613871a3ac46cc8a810c82184c332969b1b5230762e98ed3168708cc95b461395020e3475886410bf6131c1898d990d4a0034665962b22362d0c61c8c1d0c261c24772836898732a04352838d06263ac432085fb199658ac88d869c984b2b9c0518f98983b0c4c1c690511f7a49c46a182332cbe00548244b43998a1a7435086130b1e1e2a57fd10509ee2bfa59dc5d30baa2ad411392b680f3171c9fd8e2300f2502c9f44b2b8032300257fc7db22092bbe5f1851d119e177256bcbe51d422f9a561c5fb18012a8e8628bfd17ea52c45ef8bcd00e257a2541d42b028e2f245d98ef11b12350203ec0b700f92a0648f8d4a94cf2e7446d8bb094bf416461b4a339806302c3e08c04884b2f6c25d8c2080fb300c5f08b7319c22f3a006c00d071a467a006c00d002a352c48f84251b320e34189950514661de43bd916909ee127427a82350cfa012c3b6807d14be2002519cd4b123e003442a8a32884b352c006970f12f2132c2e480670eda40ec06d88830c02484c1898348867b2d545f98ef7177100360068d4a83af0b4c700400d95462ad418c970d2e1e332c489891f10e240e405480af001a2004033876d099e0c646cc838d0cfa0d2419e95d50849003648f8913156a40e418c88710baa19045518907210e02bc05488d32e1a332c031800d0ef2299c556880b10aa1db41c695d51a865c1c26a834908565a6c1ed8c0d117e2a045418a2712921ca40598e49176e06d45a940b396c62dfc5e395b91761003648f8913156a40e418c88710baa2a8c05980af01525c346658ac3001a1ddc19e81d71d4d0cf61d2969b2a5a31fa0ebc6d903ae05ec19e888b27b619f2561c91f12262ad418c88710baa2a8c483970d1996020427d969b1b325754288876d0f6e303443b8bfd16aa2ee45f98b7117460df48344aaf81060c2a006c77b09da20a40064aad8ef2209cb514aa3a74e2ad244cc3e311312a8637f865d0c412966049811094671db44148827250a5c3c26284c90022012c0338d99071a0c4c0b78a591466382408081a31a85296607b8a5894cf1de44128a6194a2306252fc0f7037a296606a812694a321dc5f94a339e4a131433e4a2990ee30624f4c9e913da2574029857f297d286e67794bb1cb9280e32b933493ff1a9497449eba926019a4cfd1dd0d86468a4c4cf1d146500f601e89d093031f3471f403d89fa051c5f78c23141e27ac01e89811832267c0fd8988933f283c6118bef09fa051c4f5803d130230645188cb51bfa26265c085e10bba030c3548b652c1a30da4c0c03d09fa0c944c08bc90e96428cbc8403d93d613f40a38c23146230c4a09803d1832262461b87cb0ec100f65188bef13ea169c2868cb5007a07bc0fd9263170126265188bef184639346158915004e2f244cf90af131127ae27e8a3113fe280ca0989eb186d280e5f7864716ca18fc4d98c1893ff2fbc3238b650c7e30644c090a3179127ae31484fd028e308c61887cb1272279e99a8b8093672454857499f801230d41ee8930932722ac3f78aaa9303260427e8bef1846117c51889892f0a2e040fd8dfd196926264df96e893030fcc1ee8c371e562eca071c0fb01c5259e47c806692cb0844033432186460c824b0c5ff0a56172c42c916892b713443368603016e1dc40f7833092a707ec3c387cb24ed253e4df923d17dd24c62798bb2921b37b417780bf18d1233eb9f8bd10c8e2d62451c8a9114e1034555488198ce0fc4733487da4264cba403c0b715cd1f96445822d198a046c18747a38976359467491250f433afc2f0478faaee15223c5c1a10ded1e0e2f08bee8e7b0994131830304311c4e6c38c3f088e3252292c4eb098a1492386c0671a763f7a385c86f09511bde38980190e2d1b6e2b886da8d1319042ef467f84020c5c20a8ec28c9308ac17e82648c8b002460446419cb2302a141d3770506019a31ec0190e26233a31bc669110a234c4918c55179118be6118bef028e501472045db8bb619b426891ef207608242f245db8bb636622f2c5c90b9628122edc38d181a179431b86690bb237ac31788870bb624b231bd57501b6018c827904d11060d22317c39f20ee17969ca84cb0bc918961cf90768bb7181406d85db0eda1dbc2658209272a28142e59285199601841c6834902d602d407e953d1b1e020c33d87788bb7176c3b585e5aaea30322edc0630ee2132c9ca838d23fd04c606d83a50ce245c4098459d86160b4416a83d08b1b16643b6808305ae163443145998eda408c436858d8a3643622bac415122e22a203ad45700e912fe48a88a9114e1b44826410b8216039c5cd8bb31a122f241ee8b6517de5ba46b589db1d622f241b981b50e3630c4a2a911508e610ac17a836b045a2e02085cb9b176634245e483dd16ca0dcc0da853517de3e5c36185c711a6244c61884bf237a2f7432685a70aea180488580b70dca042c8c7872c8aeb132c2a7d13710e112fe5cd8bb31a122f241ee853517de1b0c25f8bff1bd64ba4a7f8acf23e912fe5cd8bb317920f745b28373036a18dc43e8bc917362ecc1ee853517de) (ReplayFast.packedGroup 6 0x1b3415d805e99c3018413f903c99b31fac77f4cb787460042657c0191815329e0d081030c3232ba650cbef0d5230da64bc31321250cf67d7833d139931ce30e81a12d4531b65a1913918b72f742ec871b2d921a545e74b4380322f3a57fc7bf24012bbe189839f24e234541198c2495d712ec3c686430b4e359c72648bd8b4e1e1c3af910913f627d44a48a4d25aa22f49a54ad797c230042ab8c0a954713c477e8d7d0b165dc2541c0470a5528a661f84f7045a13b46c38f2d156a0c747da8f172e89275649186732dd924d62e484cb0c02484c3b9489987564efa2f1c0191776301c602881f26b511be594801916890f8693b89d484af1de427b8d7d13c6078412b950a87bf19a491a433d8b76019418542159d423012092cbc9016700645dd4075803228ca038c38d00232a0466584c71d6201c403a8011210e302c6fd8c0d16ae2eec2378ba48023332c0068a810c26222c2638eb1002201d4092888711a608546fd8661009224d454180b314be2f246118c3716ca2f740a38bb3113229bc5188a0f0ece3afc7b540b3842a2a0c6658613098e3ac444388d30022003403a8a81111601c40928dfb0cc2012449a85cd0dca1bbc3768a29178e30845b18bdb084a30a4a3a81b5116e0c4c1ef83e1142a0cf44a480b287c318a474b433d942a252419e43dfac562ec45ed8b01168218a41ed83df189609b41a480b70bc6282c51c87a50a5a1a8a1efcbb1178e0f7c1f08b63036a2af45a0862918d21684274872e94533ac403a82151506332c30984c7110e234c008800d1502222c0928dfb0cc2012449a862928d629bc5078a29177e3a5c5da4a29801a3ac40088ccb0c26221c4698075042a2a0ca358a6f141e131c540888b024a37ec3308049126a18a45148b9f1d2e2ea2541c5cd15fd28a675880751996003454086131116131c0088125110e234c10a8dfb0cc2012449a86291a8229bc507846f16b63a5c5a8446f801a3ac4008888711a6184c6a08a75129229bc50783e30862332c26380751502222c0928dfb0cc2012449a8629036a2c2c23782e71c3e2db474b8b76926b2edc5f78bed17422d4c6a0843107c65abc0da8a7506fa25245b7833d88de08b476e42159996003454086131116131c758801100e201d409282152aaa2fba10ac4c700ea3ac454080711ed2332c006861311160044092888711a60854b4d8a830dd22a8a10aceb1098e2a040388f6919960034309888b002201d4092888711a60cf43748bc9176635045378a0f04290cf6540888b00223ac426380711ed2332c006861300ea049444388d317fe2ee45d18b552d5e0df461d8b70842b332c309888b1d62004403880750dca18a42ef80b706263af488d962b06920adc83d869c824b221c4698c19182e579c5378a51141e37ec3308aee80eb01c4008888711a63ac4263888b0c262a0400683150bf6421c6fd8661067a28cc605889314de28c45078be1179e300c5ab8f6b097602dc9e9876680e300347588011110e234c44586290c262a04665812500e22f8c5db8bed17be37ec5a981b50e5228846968d4115ae0cf45d04071824a0034758888711a6222c31486131502332c49a8075181e381410a80712bcd08565408011158501d6665800d1502184c44584c71d62221c4698011024a24d4314807517922ffc6fd8b65036a1ca45108d2d1a8224c203acccb001a2a04309888b1d62221c4698011024a24d43148a2919d2283c5108a6f0e4e394c2cd87b7042a57a4a359105103a13dc27c860d10ce1dec1698074842b332c0068a810c26222c758888711a600440928935141e29bc44b83db0c520c542fd8349042a28cc19ed1050c1a4ec210aca0f14de33a45108bf5067a419c06a80cb042a2fda514cccb001a2a04309888b1d62221c4698011024a24d43148a2917ea2bac18a85fb0bba1a2425d80b7179a0d24b4d83db1e3e0cf2575d5e914e6289c551969b067928a6665800d1502184c4458eb1110e234c0088125126a18a46fd86610bba28a42fd8bcf0976300a514ca2909762ed45a8916f2add28a65df8b5b22de50c249ac629182e2f1c6108bfd1bf619845b18bdb036a1ca4274d0fb1445049675884c727da0494b4d8605001a3ac400884c70c262a04665887709e62a0a10ad105103a3a742748e10824b131c5408a291996131c09288771791049630984c71d62222c314888711a64fb40928729036a5bea092c3131502181444580110cfa003444388d30c52131c3098a231442283c6968d4110ee308c5f78bb31d42177c61580b7103a475c49a8ebd2a0a0852008cc3b150200446008ccb001a2a04309888b098e221c46993bf159e195c0088313210e18a45758bf517722dc48b38bcd067a0df401f81b50f1a0492575cccb00222eec0068a810c26222c263888711a64efc56786570022421c314887706262e046fe8b6517ba0df40da803f0e520496511897d024a3afc088401191164efc540800d18b631cc41388291686005c008831315d6195c57385f318d92d0e567865715d62d0c55a4c738b8e2bac6399041156931ce2e386570ef2127427a957518e61bdc4a08315288931ce5758657062631b42f995f898b7222c32b8acf18b6275e90f957713ad316e006888b277e221c4698eb1098e2a04665881d159e47d42e383132bf202dc9d88c728c270c4c309894118b5)) (q (ReplayFast.packedGroup 6 0x543a02ac39b00aa08ac2b785650ad615c42a5833b082a0d1c94e8201156a1724a0d84a9009213d40ef864901e6335cab28dcf922e347266bc91d038e3b6424647ff901a30b219dc055045615bc2b8854b1eae0e6c19d8227040207b44f587ff0f531ea43bd49eb8612097a2a5c0d30b961802291d3f113c90cee55a8055209508ae1cd907726ee27aa02ac39b062e0c6455a80550456152c265856f25360a0c06c833b0a45152e115805506320c5c55a886f07363d5c3ff83090a9615942b8941b0c02036419d976a8a9708ac02a8f570ffe0c2494d8319062e2ad4437839b26ee0a0c03380d91c9e0124275941b0ef240c442a8cd68457015418c8317156a21bc1cd8cb31a123bbc7ab8fd50a96200c14182b901b208aa2a5c86f0aca15c4a0d8dce8457200c181826704be012411584eb28361de4abb883d0032152a777c39b099615bc7ea880305060ae406c85229b9f0c6418b886f156a367c254891d03be559266bc493032a09f2166c8931815015602a833b062e21bc06d80d901a60e6c55a8523059a019c1818267009213aca0d8b338f4e1de2291c56f0986019c0248dce859b55ac4378565245212a4a0d87770092098a02ac5232ad6015486882cc8a4721bc2e585c9294e080455a42cd873641cc66b942f101220749144055873641cc3f3894d00aa1fb46fc8ddd069e583c291886f06322ad4166860109861274ad4877d1062095459981bf1ddb05ec0cd84888d07180c30085c50d053b9e4498c369c23207403187e310ce157c7084ee58d4a224a76ed2670882123a764c22d24a93b0e672931e9d7f19dc65e4ebd9052209c07946818eaa1d4c2dc86809d6f40443134caf995e30da758d1171ff134f669e85430e0a173434d816d106240845659569129a59a2753cbff00322fc2749c90b13953a466c380191c8e301a743cc210f0e2dfa72dc019180d391e601878716e5390600c8c089c7f244492d4e3b8e1e1c44278901501e50aa6154830c9c5f47d434d91a10dee4dfc2b795509ac3522c6b086a09c4b0e2c86a4e23a7fa31ca31cc45908b618e40794e1385da1ed2706cd87145208b461f8c95033e0da427b88fc98c31c446304c6fa66a4cb4458822d187e361ca8284ed10de0c7c18e91c718de127425188552eca2eec702889f280624b2702c69b23421cdc6c54dc3a2fa5782637d1c70eda127461f4c478d9a22aa451c0f30e02311a369c8a31a761b4c20788aa98731e4c69f89f71dd2407c2844ac3959e134466692030a561d14637860294cb1f9c453876d14b715b46e14a07872e2de2421c843108e11ca4e9c45b01e5105e45586d31fa1096e19283dd0652096cb69952a855f2eec9048b72855712ec5a84137826e0c5450381e717e20abc47f8c3903cf04dc00a8013055e23fc34a85c71bca31f49b7959b082e415a09bc2af122623fc09b831508160aac4e981e714b60e341a480df2d223f541eb8287156a17ec43885cf18a1296e52d82ab13a61ff43f3840b03ce04dcb4893e5071a0bca52dc40b062a0b661c6834883cf0aac4e982af0816079c69d87fb01b6148c52d88830ed6180a0f3cac30556274c1578913062a102c7068a6503ce0b6470280671006036c14384bc9c0b04dc2b7856b279e381454142d9855e274c48982d9100615bc97485f90b924ada16cc94d0fda036c77341e7862a102c16c81e7201a12f406d894c94cb0abc489891714ca04dc18a840b110619b41a385230092078c64387ed05160b641324e0d855e0aac4e9891311fe245418a840b264a0f5c0cd838d0692148c8a587ed0aca15bc2e3869b25d2355e82887172a6e164c3bc4ac38556274c2058065071a148a155c2af11fe04dc18a840b113e37948c48ac31bf20aac1a685ed10e12b0e08b81e305562ad46ab8ac327521db26abc0df00ce5aa425e42af881622ac6ab82af0032379636186949aaf102c45488ab0ae2350418a801315863f440339287014a4502561c06102ee12f2157c40b115222ac2b88d41062a46241578df900ce045c0bb81e3097904de18a840b074a4b3c1a383490bf603540658e0d0556019c09b88a90ae222aa09bc8ff08160e9496785fb181a0c5420583a5069203541a392cf0bf6032c70682ab00ce078cb8e891511fe37ec84388d3158637946438d77051625349dd853b0f5a202c09b8d57151b10ac45f4137951a04dc0a74e0d862a102c7064de5862a102c1d28349019603546f2834695870e942058315068e0d2406580d515863796b8582091a765c74264876c958724541d2840b259e2b0c20583a512264b3c2fd8c0714fa283c1d2840b259e17ec18a83491bf602dc6f28be1224e2fc26f2cde514fe293c53e8a3111a60c5420583a50692035496785fb0d4a300c4e987b7129a2f846028e4d101a2f3c7ec969916e5379648b8de51775383693a93249c0b0c5420583a31f12524c1a4852301a6036c3f69287029e01fc0cd828b2649379648b8de50b8e4ec2700c65709e23d246f3d0812e7537962fd8bba9a830c5420588a91156333c69d87fd02da512410493e4894b4adc252877c9903242c5a38c81252e35026d1cd13225644226cac1b50c9a1cba6c7c41b115115562aa85dc9af31f9c8da49939326228a6b3c7ed2c45264e07889929ac711241b54d5b8cda3e026aac673251d1c6636687189a8300647d14d07a692) (ReplayFast.packedGroup 6 0x2a9a83dc20f250a34ec4509590a0ef175c8204d83922a12fc6c1841d1a7541d645390c7115116362c6906785620c2a831cfd71e6d350618b8ccf86322ad215ec0d507160d22003cd410fce3d74667800702f20af26c1c8a911561ff455540cf819e2ad20aac7fd02a9143e2878d828e071c043815059932a1bda7dbc21d206d3dbe3c9934a9bd70e949714db78b2e1bda4b2c965068d269e46b879306fa0bd41f18431134e36da6d0c52509d616fc2c5877899bf1f7c3b74a05891a124c16a830c8d171f9c66788a702f21a2c03349eb957e1eba4b3c7b32d3a2afc90d86d92321217e3f688a7191a15b46bc485b802e129c7b747038e0603ca1d3c593034203ca1cdc39b226e0e9c1cb89d0874f08b4a65439b845a0e9c1c4831307350e9e116877d09ee4a24116877b1d7a1df42758017074e217c2288bb317362f747649741265a0e5c4458c3714be234c42d95ed1c3e29bc02486710079217e5cd822d0efa13dc3bd8ebd0a822d9494485e52e824cb448f968e8a830e542a043a7845a0c241c7873d088e27ac024915d074d18de00b92b68bcb18dc0829741265a4ce41cb8c3711a6248448f8049179230641f981b50bca308c7648e1f18560b9c4b6936308e51796996891f12422f24ba085d9072e222c6f586570c52041499c804911a618dc2f2826710be1dba2f2cc19036a30dc1f9933917ba080c4b386af0d5a17924b3cc19112e29bc53989bf144e1ca44b390868bcb179460c81b5186e0fcc5a28b05158230344b389c31ad626fc51389db14de266c819847305863cdc5d991131c6625749de8e6692cf07bc2e38cb91e6e2eca31bc37b06e630d4ba98bc88bdf18dc6d08bdd17661d6c3cb85d9110a234c99a8b810bde1edcb7587df1fa61fac61b8c3120760fa47198793095629bc4df89f512ce17f47be8c19125a169c5028b650c9a44224b3c0b701ae5a2c19545efa66a0c943b684d30bde30dc82786c323ba3edc8c845ef8ede07bc99a8b81110a234c31b8bb30bb217bc5b28a0517920dc411c86a50bfa035c06689668bdf2ecc3b781ef266a2e0444288d30c6e0ddc11c86a50bfa17bc0308cdf12cd3c6648f892318623a7c5e445ef8ede1db419285ef042536863368f4e8c6f179431b82030ee2179c99a46379766171c1928b811b4230dc1f4904f0f6e1f7c78c877103de18dc53789bf06520dbc1bb888b0ce22d9231bcc37112a18dc9364f198fbe30c43db8b810b8e179426885e717ba22144458f190f26248c5e48b1310164b6a827c76d0ede5a7455f9049954e16443d74da18fce5b543b6969d157e2a9c2c88da0a07b308c1cb83251a1a0f3c43890db0646132c55a4f19907e22144478f18a06f13b43be92b727825dca816c821104603ca2f7c5ef1ed940ae6528c0ca04f52d4442501f80263b448b48595107940767eb8870a02324544534193832a064c1b6500d872e221c44589378ce624b2259c937096631a27fdc31507ad3fc6a018c089fdb1ebc2c887b29fcf20c48154fdf862a21c42e28fd719f65a4416c4fdd8f5e1ed42b285469faf17442e78ab49f8323244658fab034603ca79dc3f31e753ece22793449f4f13e49fe934e940b22645f749678bf245642698fd312ce28127d1c3ab19ed3e8641f871b179251549a542a7871a0a9a7c5c081010611726d1c2f50f2639ac3db8da28217042c99c8bee82170e5c2ec8f8b25b2306460686952392042a7c5c3a3110e3e2cad58bee9f170e8c2ec8917026e3d66008969b062635ec4f2822d271e067c105845d26f60b8ca8e877e8c5f30c46118c2b0f7218ba737cc071aef2b5c60147e588563f9a36cc5fb0db204dc5c685fb18023e2c6bb85fb0db24cb44898f590d4a1f946038b57177639bc5e78f3d8cc24cd2737cf691cde288a6bbc5fb0db24cb447f88d31eb204dc35287e517c2421c7c647e58bf61b6499689131eb20c6c6bb83ad0fc9158e2b18f3c9f333f544544f8d971a2eec6008da716ad3e266bf8f889f1717ec5f04f89919a49a438880f29ed323ec7b44f7b972a2d2c5c79667170a3da45c34f7998322f24a2a8c311ed3169c6ca4f598bf6100436c4eef87a656340b6806681a319a477785fd22b2034455a4f41880a0f42796cce318fa2ad278fc7710ede15bc8ff416f82de074a685c5d31a1533ee14395cc839b24940e6444b889a112c079447788ee33ea78bc30f00fe581a172c5cb0b922ad426892ee846303cc11892a910660b92784c4f71dff187c37d8ef78c4631cc30f4eef9efa4f9a776c76f0eda084426980669db32d944068b5c89c31384a3f4e81a7fa5a8a727c86f20e922764178e13113903960728b6117d6191c5ec4ddd810620c47404b338aca3cf4599467f88f227922d5c8310ef1110622083d08a4720c441980f2837f4d7c0df8dcf00aa0354065867f0a45152e0ef87792c3a5dc2291c3130a4621c4988864487372cfc4f241bf882a0e6c0df854b0b55335e3bd84ed107916ae9af81bf00aa4f546cf454b863237741a380cf0572019c2b88d9e837f246c02a854b037e16ac6d4489f8c4e188427886848b570e6c43785d1212637747ea80de837f227c20a839b129a06fc0678313068e21c410085cf0b5506feab5894d082a0e6c1a783492c1e0c5418c85ab03be0cec3be81bf04aa3bb22a5c9051b9e4a2219dc0f320624ad2115c3170632))) (q (q (ReplayFast.packedGroup 6 0x378c7eb82330cba185c2e285cd0b9e32fc9958ed109da1dec30d880b1f6a2adc0e482e3079606545ab8d6f08562eec71b8f071db65e441888de9003a0fcc0618a1b247a3a246b58c0716e62c5e4ed90ea803b2e5400e8b67162e2e4276dc42b1c6e3c1c651904f03de1edc3f490d90d4a3b9453789bf171a3cec11c8ba09c6f3c1c6178b9916fe33445d882f519460f740f793589bc721bca824d6f9a622d3cb8d8b4a9a6334c41bb837316d534c65c2837d16cd3406b5b8c028e1f1c3c76d4ced985e2f1c5b18c171ed22f6a30bcfd710de33b47c4926f0c2e3c4c07982330141185e2e885cf0c2e1c44a5743d982760f62676cfd719da230c67fd0d709f23b5a676cfd71afe435a644cfd71c6e311262dcb9522262e424b3c5cd1801127e62d8bca866b1f9c489932b2daa127c4b186570b8a222c438833503ca0f1c19091dd209d258e3f3876d2daa5b0ca0781372365127e3f3876d2daa132c264849f2d8604dc4b34913880230fc11684f90ef65cf42788049000a0e5c78b409f813e54da13acbc7176e2ef4a1582748a6b07645e441b385b646640d98f668a372d343268ba688331b44647425986024b4211ec90d1895075e5c48bb717c62dbc5d08b5301fb42246b786e0800b244c28d8cf101fa46a496588ab0832221467f81d70cc248ac33c80051162427c43b8b8b17462fcc5aa96b32cf22ee20ecc87717710016ba0891301fa4b2c443851b19e222ac20c888503ae19e4915866119fe18a41b783db2352054c3fc87e10f6e096400281d90616378a002cac1160a2d145cd8c2318322ffc6158bb316ca2f245c08bef19da5ba40fd85352746253c06181b50ab226ec4e180e901d612d44e780051abe38b41378111047a258a0ebccff12262214443974101fa4b2c0eb839904b2244c680867d2f220efe64483bf03b2274a680c2590cba3ea4b3e41d799fe244c443836f110a5d0428d8cf101fa22ac20c83db259646a43db8259116234040eb865d14b619948959129224e34c45a78b850e462eda698d1270f1a44dc6988b88a26f239c25d8761146e27144a48c7f20665b4c5a6512b9796433447396c883af244c44383991226221c07e88ab07b64b2cba0851b04b233fc678841923521edc0eb8c0306de1a3c89b912a83af33fc489888503ae19f289bca57171a2514698ce2b1741340667f8913110e0dbc44297410a3633c407e88ab02d610641ed92cb23521fdc3f0825929ba51e484a8d010cba34c4895cb4916de2dc49578b669a63295c2188b83128a2e8252bcb4f170a00ac5db41d79226425467f97410a3603f496591a90fc209649f08a570e6a075a680c67d1ba61734350869d0b1e1524384903099ff244c44297410a3633c407e88ab08324b2c8d487b704b234c432b866d19fe34026e9cbbb08622e92680d741122603f4443851b19e222ac20c88850cd219b4698836f0f6e09646018d3116e634c49658b8d1a6222ac1ed91a903f62e941948d0113822ed463d878d0ec534067158bdd03b2209468093fd067933feb288b8d212e21dc5d18bb91c562f3263fcb8f17065cdc5c240b5816a2ad2636cebd1ba603ca1dfc3bf0e064e7207ec913110e0e4cba080fd0a361fe4169830a81fb244c443839701f920b646581a311911b6607986f7105a324a07ec51b0fc21fe49098cf102da244c4438c7f212a272c36c836f110a37e412c8cff0d4a31b433e80fd1bc707644128d011bc603cc0d188ca81fb0dbc5309098806f03f401b4a6194c2427c895912710ee2e2c59b8b54a2575c645cd4c6d8ff237e463882590fc233fc3db89131f5231b263fc31b07a611441ab8ebd0ef531b6330967d14b631b463f9129977e239cb3d4c7facfa31fc893cb6b16ce2da45a48b6f0862239c89e4c6d976a2f2c4738c6c98ff2e343c681fb0ec628dc4e2963d04b62e9252dc6610c0a2e3c5ba8bd11c0e2ef47158ba68db3244c6a5456998fe19f228dc913114e22a40bc8887110a146c03382b310da1d04b5a866d0a2a41d43be835310e23b44769451b9226221c0bc80652d121b4436a856909025d2c36c8463083d096648987f10a36221c45388a902f20acc24080670ada15a43ba82592e95166652d88a68a371fc4489886d110a229c45487412d1205e4b5a80670a360adc3ba458d8b3216343b751158cc213c462985971ded4356485872495ef1e1c3dc8ec7149628ec64e8269149a002452a89491462271c3ad8b97170644542158b8d15ee12ac5874af786361e5c17a88b1046e1a54b3183d101560f6c43b8ac717162d2c57b90d4a22b1e1c3dc8ec70012271c5cb8a4b14764c8c2968a53144e292453b845f116220fc45f86e510ee2e2c5c686950b9a455434d86b91e921a947bd5113970e39345c4510f839e249424950fb80322dca87bcb790f822dda777c57124263bba878cdb7119535660e792071ab12a161808a849103073c33a87588017002c96b888106610aae1558b52a1b33ef422e8751010216f24a3c9471ed1434620a90c7923a22ba36dc8ab0db622a27ccc41d1f31424e8498c22897f3d7420b9213097d424e00c8c0290bf2e2c5c686e900322e6a345c85f0d15424623180490cfa248c845c3a3041e4a1413382b52115423e44588870cba24b2845c20f25d9162e3308efd09e235f42c5973a8e2b005c38a50858992019a840d69d2aee) (ReplayFast.packedGroup 6 0x32dc231867f1259042e5f78c1917fe2a3c61b407b8746339c2318cb700321a5403c8065041601ec18c8f7526ee0acc4968267016319cc024407b8416018403280191b22037c0f3828329d61d0c496407980f201ec63880b10216106c08b8da88163081403d86c70d7a1b24638800500f2006434a87fd0eda23e4b938ed3008e21c405893fd02265dc42c5849d1c1502c676980190162127429f977081633b4c3c78ab501621a8a089d05127fa03ccbb8849d11f9042e38b820500f61af435280790226088c00280190d2a144ca2a933517de2f2460c8b6502162f745cd81470c5235d2111c1130e2e01ec35e820500320014a2a80790d2a59ec289822317562e844b98f3d28b9088e11181130e2e01ec35e820500320014a2a80790d2a59ec28986a50aca254c79e896712e62f2c0438b5317c60a848f68d9492e72034b6496b71c9a3394b9c496798222d745f3913d1725254e43b96828447001403c871700f61af400c9455223e5dfc11185348acb5154215947308620e5c7ed880d238e21ecbbf4513a8aa2f0c618908d1759044e38b807b0d7a081400c800528aa01e434a967b0d4a35bc53085650226075c28996b88e2f081403d86c70d7a31c46f78917191e0ad41c983398926122c0ca8a90840b336c19c411790de174c2ea8117040a2ad219cc07b0d7a25443648c710d4a001403c80190d2a345c19c87fd0eda3074705849d2ee24ff429f4339a18a0ce484f9485218a0ce4a2a909910ee2f345f9952f17f10ce65f78c2b18622f746118e4d19e63a5a03dc33900f201ec4a88d170732001400c869510de174c2ea8ab504660da41b280f70e2e3fdc7c59515122e4474b3a471789f60f2ca56433990e20c4c03c8f6d00f60e6400c8695235e3424443888b06721a6c9fe8e048673001419c81e68c332f2460c8b81217a2f722b2c005044717341118c5282272fbc61581131861144e0eb96c9119e532425d9501224e22f452b435d845a1dfa19cc565282d01ee8d7807a822730645b28bdd18462bac5c0407b99b601e419c80190d2a01ec1ae8d3b29d62314456876f10e2044c7df435d80f60ce42899793000a01e419c807b0a26005c1ae804700c618642df87171fd63bf40f28ca28e2f0ce403d85132a061c5cb55813d156e3ed238bc339000a01e403d8513002e1864993801920a2407a30cd4e1122a48ac9934513956a3b4c35091a10d3605ac74093fd1f6213dc289435d800a01e400c891306ba3b4c35091a10d3605ac9fe8fb10a27245437b435d802e0d741018707044e3114977877b0a2620f4153c2d304c101ee00280790672006434a82a700f6245438b8fd5115a05ac34f86a10c3217342e99051156a3ef47da4717803201e434a8005054e01ec48a833929d63fac43895030e2e174c55a8fb521c61172153c079054d17062e0905f0102366a38bc01900fe41446cd441f874630f219cc005003201e40f38339115a1a546f782a71f7d0ce600280190aca079e0f3921f0f1d0c8e27b877883cf164441e963700fe40c203cc0050032171c36180791f2e24540f393cf25d24c2c338866d29160c8c45683391a761ff406d91f320a254dc4eb43398d86171c03c81e72616522c19188ad0aca4f3c33880050672464c20f8966867300140f380790d860c8c45685c72616522c2b2880305723a92191c1e7279e19c42e3807926163e5c48b800511420c8c3ba8717067221c238bc6c30b8e522c8c989671f7e107e89f95fa864705d415b8343083d079e03c86c329f228748ee8f9d0cda079c36185c700f253e48ee866d23ea1a6c7cb89151f3a0a2e8d093fd0ded07a67ce81d883cf1b0c2e384cb09a64adc462887103d203760a08ab480f31cec48a81e70d86171c00c80790cae19c44a9930b2216464c828913f0e2e3c2c19180dd21fa01841ea83cf05150c8e36180130645259e06e90fd2c5d254e39d80790cda195c48a86c30b8e001400c8a1d028605244a991f51aae1a6a03cc6c30b8e17e450e81490e7624540a58019079e502c03c849d1d01254e2698d3b24990c8e2e3801902960c8c63e913f20a21c5c78594968e7700646f285fb2b0e22ac338921b0e76561208ec79305ea1ee408e9232927f47946fc87fd258d17460fd863f258113966188c3717ba308c31f8f7081c70074b9e801d009619942e285d10732038a112ca7912a629ba00ec5cd003a300430b85cd181a17342e28be10b9a171476d8b8d2e7e089400e8c0716ae2f3c47184e50d4a190448b8ecb1156229c6028c8f101a1fec68044e58b9a2f3c603860503622dcc25bc3a912cd06c647185a721de33a4510872f03621c9c37686ef142227dc5278b2915d22aa43c99109096e24fc4f884e4927f014c49f8815297d259e7eb8c45093f183444542258b9a2e3476d801d0c2e51542e285cd1fae259cb9f849f181a38dc6018f1317c212ec5dd8b570186178450a8969129235cc37080e7174a08944b94e378b9a17144b38ee517c238dc6054f13a8aa127c6018be116ae00ac5b94ee58b8a173c19a8ca30c2e3b6c2e885cf1fae594c3be877b09da186c1e58fb492cf00744b34edb803a17142e6925d18022f840028edb181536266c490ee9db72e3471bcbbb27662d5a668cba1169a2e7c5b4802b1751286eb9f90ef0bba0aac5ad401d9a5600723abccd1185d07260ca8756803b)) (q (ReplayFast.packedGroup 6 0x17be35487b70fce00e400c80a70fbe49b4adf973d0e2e5a6434787eb0fce2cec5398a2700321f7c053926d007238f43729597045a4ada28dc01924da2e545cd8b99172e2e3c5c4973d2d3240d43548b8b10be26245c3440789da3c5a16fc51b173d059e10194a2814f003c05381670b9a3db20b3c019251105062e385450996370a053c019001e1faca0180a7156a4f0c67140a78fd6500c2ea8fd302821a74a54800f8fd6500c01c8fd30fce003c00a85d502821a74a6286f30df23d6ca9e88712456029c491873f084205ea007c7eb2806003c55a8ce30a8a54d47718f66801f003c3f5940300723f4c09e82df10e21a64203883126ba13b2007c7eb28063f4c0b385cd0a661a7c2a187a713ae1dec3bc8e170ce60784007877103824daa299c6f90dea1a4c203c0f325523d9a0b3c7eb28061a84a628f2f0f4e059a0edc5ef173500e601c84070bf500e601c94a90fce1f7c00c838100721b940ed8fd302861fa43db8533080e00246168c15172e30d45f590350d5229cc5138e3d17b2563c5e293b316c2170e8c09288880f3f4c0a187eb080d14ce3f38dde880f171c8be86a10a8a44c201ccfd3028600643f5958b0072101c67d8179270a1a72203cfd30286342c19087eb0fce3cb42998ab5242605dc2ea85c283b73f4c0a187eb0fd2101c6228cfb0f56076c3518d0b1c95076e7e981430fd2101c67d83151f223dfc0ed80f2988b3524add41db862a076a299cf2d2622150c351816d0296019c2998ab4987b03cc418824497af15c4246848b02e60ad40334b7b8e362bae72d8f6295972b2c44e41bf882a06fc4544a9180964ab2547c7530eb21c042de4a6181b250ea50ec3ab1f0527c672d8c30881b25cc20680f11bf2229a4b9c8ab0dae3f424b3ccf312711e3e33888888e2f396c2b2443b8cca10ea36ecd97065119fe19a80788acb00246168c3110ee2fe468b85648c3b1b7430e45658e2e30c443b8bf90cfe002461685650f1e00744a988f902021144550851291f32adc27693fd11f1254e0ab84470efa3a0447cc36327d51e3e618831310ee2fe47f58c068acb30c443b8bf9001230b447c85650626350c30788708913104c2444565986221dc5fc8009185a23e432e8c130f1e1c5c5f4867f17ae2d7c3238b95003a259c06185650ef22dec768877d007e0ddc86d82350956178450a8969138a04346f691d501ce06d43138bc32a6e0e4c6a783351f3523e63c78c3110ee2fe433f8009185a366400e861f1c46188a3c7c009185a23e46cc8b5f0f1e30c443b8bf90cfe0024616801d12a6259e0048c2d186221dc5fc867f003a2e5438b8be904564f5a4a9c87717f228a47b690da91f330c443b8bf909ee1c5c5f4867f001230b432e861518263ed46a18b950aca542c9eb478f986221dc5fc84f70e2e19fc0048c2d095613645148ca303de1e3c30a8fb51a86542a3c7c71717d219fc5eb8647001230b44458d9906de2e540618dab1de91da60fd83771e06268c127461d83be18747da4717986221dc5fc85c5235a1c5a39ec1a3156d1c5e618887717f217140048c2d0cae3e9c77b8f6d03bd19fe72d867f18611c1e2e281128d2b0fcc7d68d8d15b519fe0048c2d10ee2fe431bc4f11da23f5c0894565ae7a0e5c1928be90e362d7c2b28d09185e49b4a778f3d0092301c34a8f9b293e29bc4df975d0b5b07bc9314565864a1c6c28985fb180d152e51d8d2d0f823d84750879d062a1a9429694ea8a7f0064469926d1e0e19a4b76447d8d7219a4379973d19ce46ea20fc6571a46222c1d6c3a912590c7e03d807900321a5c99a866d0cd2012414b8cb708c60e8c182892c863345b43b443059c3e11f44f242d78c6e1cf214bc07b05071a5c111d3350cda012432b822284333af43bf4205aef2086403296b483e30e5c10241e784ca098c31b83050431028e5e48b9b14be315203dcd87014601ec00c869503ce20a40f88ebc81f3173433280f9257907c600c822d1bc6150461f8fbd0b59079e051807b075a01e400c88872d4a24b2051c07b2e7a028a089d1151af9028e03d971300f65d4c85180190d2a08b431b81e7022613b46c5822d02261df414b92b680f7028cba9807b03e21734115c3971df63db40248205a4c6081470f41f180f607c40248223872e08b49318e1f0c6e0816158821883e3006403c81f111a648aca1541f180f201ec10280a300321a540f8820b8ce632f20f8d66d03e2427c43b8bf317724ecc5c5420580324cd4339968e83e321dc5aa41178976191c72140a38146044e18f95048147028c08b80170226006434a8f7303cf361c040807f1079045e00b81f08227028c61f84eb01bf19f499a40a380322ad43838227188a1dec41e83cb00fe037c27880a281bf006438382270ef620f416b8049273e5412051c1031f6901ee00c8cb719ce0e8c03d811301464ff413d97710cfa146427589751569028e03d80a30032081434f93d5022e174c35140a3996e00640f380a300c6037c08b420580f632dc00c9691022e028c00c807b2d22045c2e980170226339c65b80791c6a506c2a5867c822f32dc115841f1569044e1d18ce708c632dc39b86730e8619740248b3b12ea2ad434d80a3803214e40f3407b8746339c23180190d2a01e42ea831900f61cdc3a189232c561a7203dc319002601ec08984bd014635ea089c0790032) (ReplayFast.packedGroup 6 0x3cec7408ba30cba4cac67980e3174a1bcc6b48ead1a562a1c07f810104663864a82877b2586202c73a8a5c9ea321dc5d94f3b8ce62e9400c8bb328ba3cbe27885cd0de6187a796c0791749161e29585270b0e3ca6af78d929e47241c9964f179ed22e7a43ec97310fa3d7271ac8f311f638d2789c6791f4538d671a8bb09e17172c5d24f09aa4a537a780cb9f17062ec41f98297175a169c3c28fe31dcb202c6c3429780122ebc3ad8ba51d920a5a72ac1cf072212420fbc4f90c3d05365d2814d0d4a3b920a6c6a5174a05345d885d9107e3d9472a87b72a4a13642e0891503ed39565cf8e5517513b965cf8ba90f0a12ec7808b9f029a2ea43c284bb2a4a1d9474c8b3b02151706ad695a700c614f42e041f98f0a1f3c0fc91249d6f19846cc4e85a0de08240a74037846600da740c8771c6d392e377938c998712ec94a47ab92061eac6618e438e06233271bc39d1765299e22f8a671ea2239471ac005175912ce3b1876103ea12ca712cfd31dd925ae719896b2b29388e069860080ab01549424e17937e48f2702cb03019937be32f90e49bcb4c5c6efc6570ded37760a7887094b329642ef4dd7982e169c617464b91f6192a6e6c6332dc5370e47d96fe80bb23c402e4d97a6723d62344c5d90d11096e22f825a917b238c45e482391f65cca250c14f09410cee00b833a885b207421645679046159a6c8c8f32589363646c96ae9b173f5c75b40d1829e03426c4c5c71b85139e1b884e69af700146eb47a9829e1ea2565c82f159535864378d609aeb0dcc79d499f8b8e267a60ec5cd18392cee2e68b3a9aaf0c746e64d49828a52e2680c8fb1edd1d467eb948e862f0c5c3a842bd86260af2679c5cf1e11174e2e994c299cb5db403c4c498ba63122667c5c7223531f67948320988b0c6c7d94b5f862638925a3c82f0f592c0e2e49158850321e41404ab5ac9201e243dc87b150d172e7918078829f17240a740d381a62ad209fc13f156905160a28ab481ff03fc55a40cd819a2ad2065c0cb1569052e0a58ab4815b02b455a40a981522ad20a7c5cb156902960528ab4815f02bc55a409981322ad200ac015029d004e009814e8207004c08144b79a2e30ec25b83931c1a08aa307cda910de3f5c6e380090c1e222c7204a6996be2d3c5a490c31699275e06b86cf09a2180a4d7cc071816235c606498fa07a076a4c4c2431819233eb9f88cf17c51286a8584a121b5261e4858b471192233441a844d01e523f67f08eba9147305c5e381b516c51eae661845b11451ea636780d08ea308240f6473fa072412c55a45d58ea2220c3aa45c3980e2dcc6068b57174a2eec4d38bce848700e41898da90baa174c55a820904661ea40f641419942306207ccfeb2082333a01cc0f90b8e1fac01c8141021746bc7b68ab481f300643f387df014e49b401c87b7001203e40858c33175e30545cb8beb16c20fa49d986a901865a9c72e8bc517f60ddc5be81df8e2628a2085c0f900321f9c3ef80a724da00e43f5810b235e090c039966d0b9a254c1c98f6d1606077cacb87092d45090e3db87df0fce006401c80a701f249b428c824329a62e845c18b4d1b12224a121c7b7003200e43f387df014e49b407c85c30d1e146421b824314dd10de71990351711090e50787b7003200e43f387df014e49b407c85c30d1e21dc2b280470a323f4c0a98a7114d229cc527894b144e090c5a58b0915922d4c5aa84370b162d42121ca0f0f6e006401c87e70fbe029c93680f90b861a3c43b851904862e245c586a90c8617342ee8f6d21b9090e53a894914e2293c4df8a0f00321f7c05385c30fce49b42b287b7007203e428c91af008e0fa43498b6f213e544c1bb85cd0b160e4c4a98cb91eda021c581824310160c8a349c6a921dd1a3e5d98bef16ca2e045cd83771d09170e3f38039014e00643ef80f90fd6042cab580f3075a170c33e85cd1fd61c24acb88fc875b222c1d688848b8700643ef87e70fd600e4085956b01e65afc11695c9201914665d38b8f182e2d645f18e3307d2030c5378cef137e0dbc1bb975d11162dd40f78e0d187e498c28c867c81f3002400c87e70fbe029c0de80f91832305428dc8771a2e2fca0dec019037a0c3e88c8231ae2624b20dec0190b8503e6187800900321f9c3ef80a724da00e43db80f9186630b461a8baf172e2fac5be8bd90d521e4c31f851a81f30c3c3f387df014e00e43f58fd30f6e03e40858ab701e63b8c1698f6704621514a85410b8a8620c470984ec81f31c5c0258019037a03e4039868f17662e6c1f4839901ee4e6c085468fa4da01cc862887729e22e8c5c58b71179a1e4c28dc5a71d5622dc8e6430f801200643f387df014e1edc28d830f186e30ccb9e80588bdf150c6ee430f8fce08dc08280190fbe029c93680391fa6054c3db95bf14de29cc50789bf144e0c3c6188c35176630646508bef266a5cf469796990c522ffc778892d17ba12ac22f85a70ee25b640f7898f197226bc1c2430f814e0c3c60a973d14a10c3e00c830f17d65cf484f430f8f6e1f9c01c8019014e1f7c93695bf14e6289c534894b14e2293c5378a0f046e04147e981530bde30b457e8b3d175e10dc5ec96bf008a0e5404b956b187a572418744378d5218fc2d38e3d22a61cbc37786ed0d1e205421b884f057e5652347cc4b1516261c218813927fd)))) (q (q (q (ReplayFast.packedGroup 6 0xb7e6e28d1717560b7c6f18ba7987608aa16fcb9f17562ea41ce8bb3174e0b7c5b44bab806a2eac5d896c31e592eae0ea8dc517064b0c5cf8bad174e169c1ce8bb311c605345d28c1d121a2eac4068fc297070e5c7064ad591a6299c4e58b9c95333074486c24302160a743b7474b83aa00d45c18cd10cee345c8578d291e2917bea828f592d4a0c74189804903e10b7e0ea8bad0f0e238c01a8ba1029a12ec2d3863f0bba284467489f7144244241a88f75169908f677d858b0752011a0eac23d05be2e7465e81d5169a08f47a342df9f0208f616f8679169a19cc11e42df85be19945d19095120e3d422d6c921204d16861d58cc885bf00145d88035174205345a6804905be2a0432e8b8317464a3450a89c50b4233443a58b9d0b5a35d22d0c2df15022e0c0a68b4d006a2e8432e8ba3251a283c5378a15138a00145d8925d173a53946ba889b084f07bc66e42df847a2d3214bc2570ef508f60ea925d173907565d38005176200d45d0807127662e0a01ac14d15322c5456a8f73170613fc5a685ef173a0dcc14b8b69006a00145d894e514c22e9c71a81b5084e29bc5398a7512fa289c4a48e8b20660ba40ea86290cda1cbc3948b9f0b42243424141d58bde2e7414b8b6909fe2d347b98b8306e600d45308ba71c6a00145d894e5029a109c53a89491d160ba48198a73144e29bc4be81b5008e075454c8b1515aa3eec5d9843510ba2e7c16f8d9522d6168411e485d910a13446c9885d0a5529863348cbc806b075427f8b4d1ee62e0c2f78b9d06e605345308ba70cd23484ad18bb317620f0ca728a6f137e00d4083c4d112b65d947be4035852e2da42f78b9d175a0bd40ea8a61174e568c01a84ff169a3dcc5c18373176253940a686691a422ecc1e18a75129211cc53789bf14e22e7c61c8107065529865d684ff052e011c5b481d50bde2e745a6814d0e363e445cf82df080f3da461c8a24852f17bc27f8297000a4ce41168d87072e012420342978bde2e7427f8b4d1ee62e0c0a68bb113022e9c71a81b5084e29cc51393350c52195c3948ba30dd238da0eac1d5052e26063349334852f17bc7b9898103aa2e745d38e3526722ec45d48f01052e3a224c0c1d5072e07545018ba314c2221a0eacb69175213fc7b98ba50b8e260453a8a2b03aa001403c8bad02163c2c2a2899e93033dcc74c84ff16d22ea45a68b830bde2e744c08bb12c9e0752785c5ef173a13fc5a6814d0cd219b478b8ba683ab17bc5ce8f73170605345d881d50786109c5d68bb3174e19a47dd4981935613fc5a685ef173a00145d68e9f173e19b4666923b11fe26045d945ef9e1617bc5d8925d175a3e0c2308ba711de13fc5a68f73029a2da40238f91173e4b0c16f803f0b4e0e4c7498d1f17662e8c81b83510466288c86d89f51f3712ac2864f918cda161e26885869f073e0c92e8bac9f073e0c2f7c3a91116494432b85ee9f072ea45d88b691f06235c71b4f838f0e3dcc5c18bb10f9605347bfd53f11253c565c18ba9175a2e8c5b48b9d03aa298647f8f5083ab08945d841318ede3bb410882090f5104b61c68acf06261a5c33890b101b2298494f804b025a0adc0988f1501ee019c24381d5122a48c27b9cdff1b323dbe32b83fd1bbf053c6d443fd871a0c4c1198f6e829b05345d083fd0cd236646ef4f6f86ca3304081c19f02053d2e1898e649bbf05345d083fd0cd24cd45b48ddf029a2e84ad183fc9bbf05345d083fd08c22ec43348cbd17062e745d686a5044a2ea45818ba514bb171c085463b8c7630e21fec3fd175a2e94309814d17421a946e286571f3a4ba468b91bb1ffa08d492a94f88bdf51745d943fd974e05345d086a5073a2ecc52e83fd0d5a2ec45d285c700f23d2c3f78f6d29be17bc671854529fe46846ef4f4b829a2e845d3839d176629741fe86ad17622e942e3807913d321c435289e89b870cd481b4a5d829a2e8435281530d5e2ec45d285c700f2253478449e9aa4a2a1a411c7931cd50ff61fe8b9d029a2e841c98d1f28b90a2e0858ce30a8a0a2a1fec14d17420ff45cf882313024ce45b44981907e08dc0238e0128b9208e0a68f4b174114160f0821287fb05345d084ff0a0a05345d08f73174e13f45a682df14ba169c27e88e3107e2a6458a8ad516d24b0c4118e6b007e20541fe8a2b13f6370c285898113d2125a1fec37d007e0bd40da8969135625240888e9f158e4ef4193889107f914160a68ba1174e169c27e88e3107e1a945268a5313ea289c7bf8f6f169a06d439686e50dd22e945d1865725d246ec9a784ab19ce137c96185049eff13f45d382df0c663dd668b8ba29ee713f441f8ba710262974961882314a6289c7b986291e8e0b7a7b9c8e310ee45ac5d181b51a2e2d327b7cd1728b92976501945c829b2a6458a8ad50bb2297438d86a70d561aa4a698ba5000a006403c85cb175a2ecca2a8b9d1ec62e7c31f85a72d862ea40a68a351aca289c525878510ee2e8c6e1898122d6204c0da88232e7a2d326e1c6ef2af926063c285a720c2370c429881512ba26027b1c019176651747adc5cd02253d6643d95049d032a1ca824dc59d022e8a52ecba714ba371432e8d989e7735044384dc5974629745d38dc51a9530e61be803f1a7e30e48648e9e9b8b24247a840e984a2142410e8dc4817703a405d80938bc2024c0864a5d974e) (ReplayFast.packedGroup 6 0x1e3401f8f030ed225ec4d18a21043a094c92a82c11782057459186af0d5a42ca0aec64d0dba0fe40d589b50dda0572294ccc709e214a41ad88590efd295e68c8d2314ad08ae68b8c6f1bc608aa4a0c9410bf524d67718ec110cd1fee86d87710eda078442a877a85b30c4c16c46d7926a35022fbcdf908361b5c6fc8d3b042217dc1a68d410eaf132c3b945f79bf2084436b8d3b0bee1dca365c3151d0a21c202bc0650ff6015a1aac5fb0069016e2e296a50cba2f4c691805b0e661b2c3678cab269e491c91b85fe80b7197499a92e906aa127495296a517a6135c0318a2f295617145508f0f1a46245448483c7156247d4491805b0a2f2eb45cd405ba5d212ac48a892311a6145c5c28b9517222d9c5cc8437161e00d402d8b928a2f248c6b785c515424a9405b8923122a234c786836d0856113c64a82db0eae00d43d8851719dd0d562e2865d0c46222c1aa8870975b30dc5e48c23175a30c23a8d3cb145e1d425e9c65d19e635047324bad844a2e025d0d50b29ea328a0e4c08103911c0e41d8702973f0f6c1f483d1006920b617194608e731f2cb2c44559196232422a870286eb0dd4416873894af295c5da474d91e21d348e240a990e22b9c72780a927be4c4a484cb9f1212116422d87031a8e03ca345ce1d0b79001e003868a973f24249348e42886f2e541d88b9f086e36f25cfcb9114de283c5cf862900122e5c32b86610cba2e245c39393171d2e7e6de8a7512920ec45ca8b671a2e2e7c69494e5170a35bc7e54b9f91623c6a5b6c815102622dc8e1443797221f2c01a95ed1aa60e4c3528d2b171e10dc5c68acf05f52da65978035116201cc84b90a10f9638cc43b8a6f26122dc2597c8b10ac92b569388ea5055a0bb2533c31b1e6e016c0a792fd050e3fdcabd80f31a4a3ed20f3c071072e08b40f349ff8dca4d3a487cd651a5a1d8444984ab13fd1e3e5e98b6d176a29145c3462d8dfe2cba2d7d381112d136e00c8c04832f249418485b910d901d64478e37032e18b427b8a87207e01d47868bad06d901d60cb81011f6a3f5c81f888f09b601c45508b69174201d401a93531465065e3168157111e13e448780f308b611442d7819709fa40fc533822d04663f5c56a8ba1067a1e3c4954ad582023652533c5af0ef5243e447844f207e243c5d08cbf173d243e81f888f001241fc3c7c07103aa01d45b4474f8df61bfc079462d8ef216be447903f104a297c2d7887320fd16be81f8ebd0b5e2b54080819709fa345c0388edb14ce2da45508ba100ea00d418d845106ce0db41c987772a12188c9d986570f1d16be4478e35207d145e447903f123e2e7a0cbc4db207e065c413862d0b5e13bc3db890f0a2e01c43a7892112a22da45d0950914ce011c9d985290cda1e3a0cbc62d1a422b5481f888f032e13ac744474f9aaa32ec02340779d7a01dc3bf41978c5a1d3c0cb4cbb923e44623a7c95109b7223c5cf41978c5a223c0cb8b9f1a422e8481f888f00e22da403a803509b628cc2e383cf0296416474d44db80ea00d44478dc4832f145c023903f0f6e223c2dc874f001241fc6e88673123e2984079852b032e32ec26d474fa07e145c023888f173e16e4339891f14c214ac701874e9d131de471ac8251c69348681f84f11da23a240808d209d13223c2788ed11fae188c3308b9e8a2f223c3db903f033e0e5c5cf419f845a461c43d8fdb198a067c0798ebd05aa5d3c80a851710cd340e0248d0287071c2438280f280eb223c03a8e891d16542474c8a67207e2484447838307d2297c46c887715aa348c3c7842f8d5210ba74cd03f1242223c8818e3795aa38dc71a4e8b911e28cc447801914be21dc56a8e8b0f1e4ecc68b8a669d17223c52f8e8910ee2b541c183e90cae222c1cc8a670dc236344ee86a5137e3ffa744c88f1c6e297c43b8ad51466280c03d4e37911e01d271ac87714bd33464928ebd261a33426e2c5fb146536564478aa1173d348675e832301fd334675e80f3060221925d6c4f7175713e40808e1901fd2ea61ca80fb187e33145d2c4f7150d2e865d08c0e8f831f243e0975897431f04608438387062e7a56acbf70f822fd21c1c38306de004488b4383870643dc56a836f222e2da41bc8cc920fd1e3e5f387c117c918b65ea87c117a50e0e56a838306de445c6108b7f17422e64a38837920fe4c84490804b17b61e3c3c68bed084a32d451a8cf922062fb41b78bfd0c5a17742f080b7255a190443b8019186d2e861b7911700222e7e004907e888b111422380f2969b0c4cacf4ad586de445c5a68b7f178e0dfc1b88ad4969b0dbc88b90f7173e2d345df4b9fa1ee0dbc88b87c117822d361bf837120fe00445b44383969a43dc533837d2a122d3487b8a67070641fc88b8b9d924236c25b4d74717212d361b7911716fe2d8c1bb838315ab2e64008907e94cf2d743e08b5a921f16bc4314725921e2094392474b8e960664009474ba9ae066400a41f78ca607da38cc9190e311c0659f83648897197c621439da4aa062417642df91921c042254035806a3d8c5d2414d8792288201ac1d5175a00d45d0814d173e0e745d98dc51a2e2d3432382df0cba4cd45b4874b1a562b549958d99173a2ec461c8a7129d11d2e5cf81d5175a2ea43c28035174212ec6e282df0cba4cd41ce8bb3029a34a45ce8a6726d22ec448a8d710e95)) (q (ReplayFast.packedGroup 6 0x12dc405880d14b630a447e88b11db20fe48a481d722a21c6c43b8bf70646030c54e911f16f20ddc1aa8075047a278c3bd81e12a150d56677835518090fe645881d722a23b6438d880d14b630a447e8aa116f2011c5ae911724f61e1c0fd83e107f22acc5ea8b6d8cda3c6a559c80d166a2acc57a8b6c96bb22c48a8880d16f20ddc52d8c290e3623f459a8ab315ea204c40a880b0ef23e4426f877b26e2432c10e864d0f2600fc28589f313f634b44d5900923fa09448e188470dde224c356975a954322c476c8a9d223e1c6c4068a5b185223f41d48a0311162b3c5fb86290092432c1a886a50ea230120ebc8b11db22a7488f880d10162a840eb8b79180a0c7c7ab8779041e127402a8ca295432a7488f839f11162034330948483af08dc4588ed9153a447c1cf888b101a296c6148b3515662bd4409881526e21e4c01f8aa113e627dc4fa8d2d149a0bc451291c30dd230145fb8d1f03ad0bc63c982f10fa63aea0ebc71b101a296c61488fd2bee075c33e4aa1901a432c9b888b11db22a7488f839f111618a44058ff50a152a7638d8a5b1162117c4968a9d1a96454254ec80d153a2de44588a5b0e36117c4968c2911fa0894b8093b3224227744ef9149110a33344d289f5149e18a49b890cb1b452a764588a5b0e36117c496880d046e281c4434a5b80f2295e52b8c068f43359467487a10ec9295e4068c04936b37e490982b50671047e6028bcf16e6300c5dd811f17c1264e03c8c0c91fb23bc46b8c11121230aa414c66922451e3e5b98bbb10521e3c601811d171920a66108bdb023a2e62403c8fd1e85136e26d8c2a8c5f2f746158c311a56016c5f78e4d18f612266068a710bf653421dac3b52f2218bc189838d07fa201a1dac4610cd22eb46cc915085571ab435785a7146a35945138a4b15fe31a4b4a91c2834f24544c9416f8032032433286291eb601e49368b83091205bc0eb8a6f14e2283c4fa8a4f136a0ed438b416f819206c432b81d714e6289c5388a4f14de27d4507865d0912223c33286610c521c5c0d3827b0bf61db465697652e225d5c0b7869f21b63a0c7da90e3244105be1c6816f211d069e949888f25ea37a403a8c1b059220a41558e4b14ae45240d34a5789762f5440689ac936b12ac38b8829905226d42ee8bca936b26d42ee8b6e936b169c3c9863522122d92414cb7921962f548d28b5c876b223c3db87bb222e2de48658bd516ba00fc3c98f9b0ed9075e32b85fb006a197444786650cc2225c44983db0f6e075ca71944f222e05bc16c91330ed9075e32b85fb0b9a0ed20d8c0c90cae2f8460388291e86075c6028a23036120a63308bcf181a301c32b8be116e612245388a73149e289c0d88c050c271eec31a41d78c52301c3308bcf16e61e4c24485a70cca2d5c01f89f50a1a12ac32e888f0cae39bc0648dc9112506c606486650cc22d5c314848916e6301c5e787930b4e06c467591088363122406486650cba19845ab8629180e2f3c7b48bbb111e195c7378c0d16e6181425581d703622e320ebc3930192195c33282f31fae1db479b87b7112618a43308657019212245378a0f17c219945ab8613071a0c4c2ef85dd016e12ac16c834b03de075c2e146159ef22f72309d0ef17190ed632e86570c2a042c746890d0769122632e86570c0a304c24487cb0f76381c6088c010a3317342fd890c8913197432b80c9112629bc4df8b750cca2d645f18c010bf600d44608b8f19060fa41bb832a83af1db42098fd28193223c32b865d0cca19843529583028239642fd8035136a184c93694ef1052541c3dd880d03ae2f8c5ac8b750f264bc45de816f171e14640648ed482df0e4c0b7808102022d320b7c313072605bc244844529f603ca244c313072617ec2e680830e0a13e4313938f27b212249e285910d3e5a44741841305b112261c985fb15de1224656940c9053197432b8e590d4a18562e6861510660e0c671810a8c2b17343bd83230ef208cc30896451e19184e32e86571cb21734352861324aa207488286110c2a48e49f546138cba195c72c86130cc219944da85fb006a560c414877b0646075c1198be316b22dd45c7950b06ee0fa44a28ed49053195c32e86610cca20a432b865d1cb201d43098665136a17ec0eb925d14b520a64da8e5910520e0c70486130b9a2e824dace590b9a1da20ebc65d0cae39642e686610cca1da40eb86570cba3964460c5cd1b51075e3548b6f16a6223c0a088d91cb217ec01a95831712075c1f48377121a541c4608565010e45243c987bb1fc5230692e8bb70dc241a44ee87b7137e0c46929876e83af1aa45b78b5317120ddc44786410bf6236476a831124ba075a42cc81d0f5d1da65c18ba68ea30e5c6f18887045a24b4324828b19ad1cc640693228daf094ca1e40ad8cae223c05686570b8a188436b84cb09a6221439885fd078e21c2398c7310dbe24b4030971118c223043b792a104251b5e2e286570c4217e481d87310dbe15c43b640ad8b8a02b42ff903b279652aa056c4cb015a39921a7c2c1042235142ff834909963502160c34b0dae0d3a092c6e90249094e4478f0712123aca000c0c700025b2a115d1090a1612ac26f903b0ea217fa0aec325116214d41158b6b03f6345c0238d6f169e2b6454e8b19107e00145e38a5711a6247c5de87bd176e195c4458529176a) (ReplayFast.packedGroup 6 0x2ac1ab80ef036e30ac7498bc0836f23bc447880b1022203c31782cd160a2d145e481411dce2fbc79a8a6f14e63cc45078a17144e12ac2ef845b0bf6182c3758957132200dc2cd872f02b606dc082868f1b3214543bc40378726419464584eb088a2a1ca7d836506ce00dc079460b87261c9c2cd90651916137c27584450c162a1c856445b91de116a166c8ef059918be477888f0cda3c6c166c0190599116e40582cd981a2eec86a890b1cda00d46669119171a39645f096a716ad03be0eb80ef05990e9e08e877a81df117c1ab888f0156075c0778019125a33344428d4b0cf25a3a077c1d7181a02ac40580ef08b2116c12240ef8156202c1ab803b06aa2344372895111e2117c40587790ef63aa412284df09d60e9c119817d150e02646a1899510e253940a78e591d5e539c6028a6f14e629d4408880f137e285c51389492e72182c85390cf01dd0d5e0eb880b0a0218bc1ab8c0a8f1f18e44f2462f83ae185e6068501803201e461b411d8cda3d3c268814f03c21dc2059cbcd17fa2f7c7b88bf4815704744058357101600ec05580b31b0e431408e801906aa49f43208617182e30445de8bd117c62dd43dd8f431e620bd43c98a6f14e212ac28e89a5149e208c3b8877b0a0207bc6e046178c82185c5e08bb9176a2f1c092955c8c2f2f3c602864116e60bd43c98c0b0c2b1eec40340b3823a00645e7811d0032300408e84ff003202cc30a8b56816702ac059811c86af3ae462f88ff08b2068c44380f306ae164c3bf46159016361c00c8b7306aa19342d3880b007e0df421d44db86fa00fc3c981b50c9a169c6af89f9144e04448848f69093f02dc4bb443b8f261de426d877a823b02ac0eb8bc917ba367421d8ee5170213fc5b2803f06fa047424f8d4a823b0d540eb8bdd17021e4c01d8bff0c66169c615880b22a204746118779206e136e26f821d1085127e4c9892c8877075c4c9843b015600ec1d6892d2bb910ee6ce81d717ba02ac01d83551702303403c92f517fe18cc5e48ca1125a101c84a8b64815700ec1aa81d71016117c05590c51dca10ec6158b051b3a2fbc5c08bff1022203c24f8bdd0b4e1e4c8158779194249b461b83c909be3d0c4f98a2114de142c71e872f141e00fc37592e71515127e0eb803b015610ec4c992f48877242cb8b939681573b94055435b863e3032055c3930155095e3b881e121b502ae405889901561de426f835503ae34244459397195a49b461b862918562c145608b4517ba36745b28b812802204440785a70f2600fc28589f313ee27d46968a25149a2bfc8e18c0d0dca474c80088928157075c0558e9316c902ae12b81d701560b3687d8b8084af075c5a18bdc815737a41aa81d7101600fc0558257059a30ac6ce8b9b0b4e19346e7839f24da30dc3bc84df0a1627cc1898f60859b0064155ce6d1719095e6118e6d172102ae0eb909319b63a4c0558d9c82c32cac6ce40ab9bd200ec1aa81d708de32bc0fd8377101623bc966803521aa30ac5828ac117fe204440792330556284a01dc03b072600ec77d80ab1246197444640ab9a3e00ec68480ab03ae4e5c97a40ab807610ec405803b01561de426f8d2b1afa0c8c1aa81d702c2348c68f88d312160e7c1d48bdd1b3a2d945c0864d0b4e1e4c01f850b181a27cc696941503070c844a04161901600ec055877b1a5635f4302835503ae233c12b939718562c145a2926d17ba367461b814117de204440785a71e8629cc5138e3d0e5e060c0b04257873e095a055c77b122e34246e78d2304ad00ee405803b01560a5e19194de8157127c3bc403b8c2a185c1ad880b0c5e0a5c3178615121223f400c835b0c8249f468b84db06aa202c88b82cd01561e3c62d895f0076286c3ed495fa4fa33a45078a2114de224c67647db919e2fb45a98bb72a9e06d46c8478f9c76314a055cd1711fa185400c890924fa0d6c3179117059a136c1aa880b008e3a44055878f09e219846f38c52859b190463d8a71059918be40583230fb61de21adc61510161de43bd835b19561c44786435b90160d6c3bd461591fa345c26d880b06aa075c5b286150c5e1de43bd895f06b632aa4afc6ff1e1918be4058d7d10160c8c317877913c61dec0f082571fae1f6a317c35503ae136c47e8d1716ca1854317927a8c2b3c1c61b892d1a32348c0a08f431e3a185247ec80b11fa23fc75c8c5f1afe1cf247ec1d71325211e06192dc9087142c4af8ee8908324b444244db83ae136a1efd1c518090d564f881d79162159440694851a2e20340eb8c1106aa366432e948486ab0f7c8a4880d03ae30444588ed914b630a447e8813102a454460285fb006a570c1aa911f0fa3248c4e5435581860dcc91e8cef1ad6276c1aa43df901a075c60886691116281c4068a5b185222c40eb8c1108c2447c3e8915107be139ca39831b1282295a3e8c80d03ae30441fcc6691b310f7e40681d7182219a4445838d0d4a20340eb8c1107be295a0d4c435035203821efd6632bae0f7a1aac8470fa21f4c42183f703525d6a0ebc8b11db2203452d8c2911fa1c6c54e911f03ae45441aa8a23144227d469683f9108238cc44a8c05006a0f6c1c993531a9e062c23a4841901a296c614880b0f6e01d442288410eda1de46c984ab09be473c9b843f9985257dc60285fb245d0d5640688b11db22a7488f887717ee))) (q (q (ReplayFast.packedGroup 6 0x2f745c080e9186e24540d38027097e00d45e48b9b03f642244e08d3f1d3e26cc5b240e9907e03a41298d2b107e03a412987cb0eb60eb45ee8b810f26012c0dc867724860eac0a39411255a02dc891878312ce2e6a0dcc3ad107e1d6c05581b92f2219a45718c0c837320fc07482530eb620a405440e98f961d6c23f83f901d206e434780a9871a0c4c1fe80a8837320fc3ad888f075a2f745c087930f9611fc1fc80ab028e00d48518bc9175a0f8c9788b9b0632202c0f78ea5037250ea074d6a5075a051c5f7803517ba2e043c98b650d1e00fc323914d17920bd4b2c92f106fa29bc40589a513ea03a21fcc669107e223c3ad8461175a0fe223fc47f09e6598c606447f89e620fc447847f01560a1c0a78f3688ff0eb4055875b08fa47d4ad488310f6603cc558856f10120ad42e493b117362eb449181c71db911f63ad8285106656a222dc19b0025108e18a873f050e317467d43ad8ce6108c1d688848847082c339923b084634a45d644238ce60fe21d6c673075a0fe66cc8b9a875b248c5e4820b015619cc91d8c3712a226245b2876d1b261dbc2558bef03de35d44e18c0d19f23d6c94a8bfe857f1ebc3d985910a8d08f68178106844f302c5dd8b730f962c4a083d01707a102b603c8951179d02ae4c98337173602ac5388a4f14de283c6158c31007630dc3dd823d015a2ffc0838bef057e00f411392df17920fcc1cb888b0cee2d941b98630844f13f45ff8b9b170240dc1138257214612ac94a8b64857f08f45ee835b020e0cdc5cd8c37015629bc5e483f3054f253cb7e8b64820f08f419b8b9b015629bc4df8669054e2f7499a8c370cd234a45e483f317022eb41b88106854f08f43348d29186230ac055823d0cd230dc3dd8a71149e00ec4f38227844e30c2056c23d185630c461b87bb066e02ac5388a4f00760afc3838bdd00b65a940248d2b015a2e04113c793084502b623e80ad044e080c1538cd686b7248c91542bf847a30dc19b80ab14de30345f78b9b137e17ec01a83e92d4a34acb74423d985630c461b87bb066e2e6c0558a73144e29c451f8a4f14de283c01d8c1924da08f45ee847f0b4e1e4c4278b81075a0d6c5f781411c7a0afc33283a7803a1da215fcc19168a2c145ff8ef1210e17ecb828035057e0b0c4b5435b847a00ec0558a71149e30ac6188c370f762f7423f87931702306493685a7109e0b9c34b80491cd108f611e8b81074e08c41ad43a7847a2e0419b8b9b015629bc50781412d323cf42d9423d866e2e6c6158c31015629bc5078a312466308c118814117de306461b823d179224b49d9911916c908f6b89823d0b6508c6666823108b50cde0558a73144e29c451f8a4f14de25f45188c2b186200ec1d38b8107f2308c3dc93230f0e264c61b8423270e416c1cf8489183249b423f94d910922f74120823f0b3e14042ec83368a03306461b8b45160a2fbc0a089ad111618a433c81ab16c9122641491230ce6051a1fcc03b185602ac5388a4f074e2e041fc8bdd132630c43c98c370f76108cb56847f986230649368608884730c45e48f071d8d0fe6b4d83f90cda2b0c4c9845a87f330341c68f5b0a0201e41d380ab14de283c72288871de224b4255876d2eca0ed6402856b006d0e9e1d1835b19ce467c6068079015629bc1da83a70a02283c24484231de10ed633486730cee197484843a78cca3f5c3b440ab81562fbc1d38669247602ac5f783a70cd230ac6188c37076a2e6c8e28d2917910ed60558bef07f20e9e0558bef1832264c93683b516ca0e9c22d847f09122f746188b810f26169c01f864d007630ac61b87bb0c1229344fa850b09be14342558bef195a1dc43b6976521760824bab814f1c4512261d1888700aa24b223fc0ab17de264c1da83a7185630c461b87bb24da505444986a5181a171c656944d10e23584300445b999a2b3c49683a9008e3e421d3c3b516ca30ac61880ab132630dc3dd926d18322fbc5a28ac10076308c7508c0d0d4a1abc35685c7063e2e043c383a717ba19b42fc84ab0ec228b46b28a391496326464e91d129b221247ec895900a6167c5e489b1140214bc0018ca907624f44a0a43a78f0e171c3dd83a70c1229345258a3124661d845cd84ab073e55d42a543b5807630c44c98c3718561eec1da8b8108b62f743c9847f07560e945e48b13173511fe05593bf17dd116e055899317de333444c892c876b02ac34b8bee8243134468f812122e5074e48b839f082a122c249819508fe074a1d3cbc90f263e841aac4db14a50d1626d89e0815702ac60642cd8bba06de255876c815702ac60c8c2b186201e4280926d26e502ae055861682c3191c42340ab815603be1a282528157223c2ec8c0d0bf65344b569414807702ac3e880ab1212075c1ab888f185600ec1aa880b179203bc5cd96a51b322d9431486690ce62f746c38b810f260ed461c848881df24245e4888f238a0fcc5378a7101de13f48068bad2dfa0e9c4a78b6481df24245e48bff17ba03bc33484ff266a2d945d6863b170103be4848bdd282200f46c396a5170230e45b240ab8076075c7538161101602ac1ab888f01de4034116887b1cae1dfc277844482c302ac0778639072e21ec7ed40ef86ae02ac07782cd036e0582166c88f06aa075c40587b728021eec88b8bc10ef21db44858511110906de0eb83550076) (ReplayFast.packedGroup 6 0xddc01f8c190c662d145608b05179250ac0da83f318aa29bc5398a7512fa289c4a4810f1336038456380eb05860bbc4ae8e670c0e437a0eac1830156001461b8c2b1702051c5b2837717ba00fc0538c1901362ffc3198b4515822c144d189a91a7e34b46af8a2713be49745e4942b036a0fcc62a810f2012266c0708ac70f8e1f2407582c318d506de0c180ab000a30dc6158b81028e2d941bb832517ba00fc0538c1901362ffc5a28ac1160a06dc53a89fb12f21db481b876f0956132c10e81e103de140c109824905220ac4b5a8fc911a624845569009179205f462a82e90af506de4e281830156001461b8b81028e2d941bb832501361db481b876f03c207bc2508cb9289a07520c1cb81028e2d941bb832517ba00fc0538c1901362ffc31981830a0230dc00292e10fce30c45e49455036e06d44fd8969135625240888e9f064e433a280c1831702051c5b28377064a2f7401f809b0a961edc0db89f313f635ac4d5850118621e4c81b876f043a4eb20dbc14716ca029c60c8bdd01362ffc3198b810b2230c43c985a7036e44222a5c183064a2e045ee814716ca029c04d8bff0a9627e42c087df0b23337c55f88588b0330643198c310f26169c6069109048606da2a5c88f03060c945ee80a718322e0452989c30a0230c49368793181a1824121880b13d61dba280c1831702051c5b28377064a1f7c66f91b903de2afc26584d31972075479f82be83072e040a38b6506ee2f7401f809b17fe029c6118dfd03f614040c1854b1352093c2b5c21d24a9152e5ee809b17fe2e04053814716ca308c6fe81fb0a02060c2a5803f183218cc4fc850b0b3615ac3db881d24ba24d43d7456b97ba2e046fe814716ca026c5ff80a7184607ec2808183170207ec0a38b6506ee2f7401f9255043a093c4d18d651419152e26f9104830730dc1bb803f183218cc61885a7259a303401a854713f2143428584ab09be2b4c0c145478f9607ec51a876286ab2f7460c8b8117920d5430c4501983200149708c3117923a7c3af84d993520fe68e984da828f026c05384ff028e0fe42d0848997de2ffc5ee8c19186202ac0dc8c37028213941e48a211c7a421c23fc5fb15310fe60a388d30d0d0eb60dc926c828f029c0a3818d831a50aa0a3c0a718322f7427f8bc9075a30c42d380ab01360e645ff863317020fe461b89631846051c3528c0d0bf612243db952509b211fa244cc230f262fbc7358a4d149600f43d18b9a88ff2fbc5ee8b81115a17041ed87471735051e27f8bc9075a02ac5c080a718322f7404d8bff07320fe461b8c310f262fbc61181471f7230345088a150bf6293c4fb89c5006a18646808e6321121edc40584df17361ebc76b91992c4a0c4c6438ad515ce517c06543f9911e24b444343ad814e001461b814100e22e6c1f983ad14de225a1d6cb9b01362f740538a0f007a3bc4255834f84ae40da165c0d9069d026e68b809a831b0014a2a409b813606340dcc5cb181906360dc80a70282026c5f78b8124ba49b40c68c3716ca0c941bb80c3003a3cdc0fcc03503e70fa472f418d97362304606409b8372029c5c0809b000a30dc60c8bef00e25a3204dcb6517920df460c81b517de2f7401f864d168a2b045828c3101561e4c2d38319066a308c0a3875f221227cc4fd89f51aca33a44b489ab129229340fc914f021e04440c68ee91d3e4b547d0809b059607cc2c0914286330bd43c98c190c9a30dc0a089470f96101c61141b997022f745b2803f014e306432686570b8a06e4311934f01ce04043728319179206d4087897d14462ab460c8c3128aa36ca18cd34f0b8a195c31181011f0202ac73a8ed7233203fca9c8c0c83b73ce45cd410f836a0df408741b98b8a13dc2a740bb8cae3e02053c0a7186229840538c31123e22145c083ad17ba19dc5b2803f0cba2ffc3148bef014e30c40028c37168a2b04582807117365e441bb90370632095c50a8a0f095625a44e28a6f017649741198bc92a160fcc8a78d75092a07bc8ad876f0d6203a63db889a814f0eb45ee8b8101d2308c0dc89231792076c314865d0cd219dc44187370e862fbc5b28c3914220c6405382f30eda503c1f28c0c86332ffc5cd9037252a12ac12b41db8372248c5e4883f015603a46118007186e0eb45ee8b810f26076c00b831917360fe423f87b70fd2135412b8d0f162511fe1fc81db107e02ac0748c23075a11fc97e940f0ed911fe1fc883f015603a461183ad2d3d0fe641f80ab01d20c645cd8c23131e222a18cc1db01d2308c053827883b720fc05580e91846076c0538131181a17ec3b78ed3053a3cea053c83f015603a461180a71819076e5c081b912462f2417a88d3107e02ac0748c23000e30dc1d68bdd0f262e6c1f981db0f6e3f4c3f587a92a16436c7f2849d18e9076eb52883f015603a46118007186e06e44918bc917360fcc5c08371075a2f745b281db0ee607bc78c881b1345076e5b280e91846076c279814f2899076e255883f015603a46118007186e06e44918bc917360fcc5c0837111a60eb40ed8bef281e030c9488e5f17fe303435294e083b720fc05580e903b6308a11ecf370636412c0a78287057e3fb411e41b99a9a091c1d690af01d2308c4e58bc917fe2f745f78b650c8e2e046a5903718722e6c12b8a1109564a52003c915000d03a641f80ab075a)) (q (ReplayFast.packedGroup 6 0x124496830304ce07bc50941c18d4a00641ef83b5186e0d540428397265a4cd43a181c10156090c942876d0be212820e0c019083a2ecc042932d11a60e5c61b925d001a2e6c0e08239099e29bc0f7973d277e283c8a38ef0899f2d9404283250bca5a3a20ecf3f0bf50ff6ba9808487bf00641fe8b9b083a0dbc1ef8243001230d4055888710aa361a1efc01907fa2e6c20e836f0d4a1dbc1068c71280645f461b84a107be30d2250c01917de1dbc0f78b9b0eda17ec44384ab006a234c1f481c114de283c4df8ef12eba5cf45b2441d810a2e041bc8c3487fb00641ef8c35187602121efc87906a90ed600c9727010a27421aac01913a10c9e1898387199e21c218cd1a10dee1a6a177c76d2eca2012174ce850bee29aa161c99903fd0afeaed88a6851f28244ca828e83b703ec1b68fb5046a03cc32f8fd70c5907060ed8bb2837b0adc0ba8066836f1dbc14e8a5c8307171c00c887103ca0f1c8ee8840815b02b401bd657006d029e7cc86da806f0e7c44586791df6029c04d80371062057e2228aee806f0e7c44587790a22145401b40a78136373c1cf97130626347402380a703061b941fe8aef27c6309422284792d22330427783471e4e057c746869e830702140eb926d030629ec02c8d2d222e401c4494183810a22fc2158aee814f026cb898eaf222e49b43208c0b213e224c5378a0f0bbe02dc1fe955a8137051c0c180a702aa0c4c1cf8f1f0422026c1da876c8307029c0aa8951008e051c04281830bf62a8c1ad803524da01cc5978877213e2e2c5b88b5517ee0fa41bb80c30f11060e0aa8951008e0214551909a82ab0554053863700e505560a3817b010a05542fd80392e263d6c01a876f0eda07bc2558877213e2e2c5b88b5513960fa41bb89230f7a552a0bdc313073e3c7c10896ad1116026c3b680370a2a16acaf7409b873e467c26784c526ee026c0334155810a18dc84d41478c6e25440a38d6f014e05540bd85fb18162e345f88c0717762f841f983df14de18c45ab417b810a00d40398b2f03b210c443b8b8b16e21d345fb4155828e254405381550bf600e448684210ede1db48868ed3157e081cb4e84cf1da21ebc03386990d1a1444419817b1e36070461e4155a13602120a3c0a70159033e1218279054d02b66a589371b31029e05380cf01e2051c0aa84fd0159055696c80470b15051e04280cf213503c6b6a87e7157e1db482487b2819f029c0428ca5156a17ec7ad8035165e0764218887712a25a0a053c137014e5b0403c40a782aa1c3420e80a70ee213146a0834d019e5a6c0238d830b1641da053c1550e1a018cb4d8047014e360c6d040a782aa0824386841d0137033c16c4085813603c405581830ede06f404281372b323032042cb8101e2021404d80ab037a299448b80a7028e06da0dec09b010a03c405581830ede07bc3b684c5099e029c0a38b81186e49b40a082c317362afc0de8b6506ee08e401a85fb057d06f60de8c0c8587021404d81830eda13143b78d4104123034153ced310e1060e04d80f1131202aa0a3c2310fce364a078c09b01e200345cd40f181e249745e440f1800a30dc04d808509fa029c60c83f3014605047d682a714dd028e567866d26aa217204dcb811846026c5cd80a71832051c5e480f1000a30dc05181410d29028e04d8b9b028e2f240788005186e0fcc053942b17020dc40428c2303f619b45678ccd0306297c0518a6f146226fc3b38331095602dc9aa89608307343404280f1220a13ac2a740f1810a0b0c56780f110e2537c1a9929881e30b0c0c180ab028e029ca2a8c311792021404d8b9b184630645c0886f029e25441198b6509da03c401a83dd012a4222078c28714ce03c408342c3828e029c04d8b81010a06de4a8945518622f245cd8c1916ca30342fd803507ba253c4ee90ce8307051c04d8516828f02145c08c2301362e6c053814726423c4c44c8c31186e49b40a087870f963dfa0a3cb811846026c5cd81fb010a029c60c8b6506ee051c0028d5b186e1ef45f7414796ca06e46188b8101362e6c1bb8c23010a029c61b926d160e00d4279866d014e3c6a04dc0851d6e0214b4d838d159e02a2042c0a71702026c0a380851736060c0db8dfd073e00440ea867d0912234c6b641d5873e00440558c1917ba30c42d38c2325c230dc93687cb181a171c43893b11a8215140ea8e2f2aea53aa0eac6a50d823aac4058afa836f0e7c006888b0156075433e4183810a2e6c0a38b65014e2f745c08bc9030606dc0068c3101560c640eac5db1c4906de0538183285630dc5e480851736051c5b28bdd18322e046118dfd036e01c4618875f0f96474c1aa41b798322fbc0a0807109c9060e5e480851736051c5b280a718322f7404d8b81000a04dc61880ab0306308c3af908701522f745c08c1918622f24611875f0dca1e4c8e986c306aa1a6c3db91f50b81060e00280ab010a2e6c09b87e701d6176c77640eb800a5b0c055408597022f740a38b65007e029c60c809b17fe18cc1928377010a2fbcbc880c301d62f240da8a59181a05042fd96c300f103ae81585ad24da1222042cb81028e2d941bb8bdd014e026c5ff8183015630ac0028c37036e308c6fe807503f6568451b89c5010a03aa0dbc183015600140a38b6517ba029c04d8bff03aa06dc3db880102a603ae92e8c371702) (q (ReplayFast.packedGroup 6 0x54cc3e58c06846307d40318d2d003208c40428c2318621f2c71985ef1e2108c600c839b010907d6118801900c607d413a80c91ad60fa444782890cd219b4338804916ca006404281c10bca1d42144c08517de050433b92df2dd109d60318231003202140e081f51ad634b41f4888f11363ce43db88d304ea2fbc6978d392dd109d646980190cd219b42e384e50a7e50ac300830909a65ad2129d3fd0e7908c60318c0d03ea34b41f4888f121208c441f8e9304a638cc44b87b70c821db4139c4cb0bce537a118c23124ba301a118c909180e241c443836f18022eec6b58cb903de34b44798cdd1c6507d66b58d2d110a222c469836f1c66109c65c41e9980e23bc600406f891e0c34888808300fe18f2031c27500c61184037827500c619a40638d6b1a5a0fa412988970d4a36b41f4832b016e07a2037c06314c209d2031c231018e018c92e8bbc80c734b446c8e330f6e018c012823100c634b41f488d9112e1a9413a80c71ad60ca419780b700de0c942e385fd0ce249746378d6e80df49745dd40638462031c031925d177d018e69688d91c6601d43cb83e9112e1574804823104ea031c188927300c62aa45dd8959127624844d8897100de07bc0fd854f16e501be2ec89831ad60fa4194832f00020ddc9968b7280c734b446c8e3300ea0fa444b86a50f6e08c413a8d6b0762171ca92806f065e02dc3008f9d0bfa19b426b91f50ace51dc031806506322a548d0859724420a24ad4406f9a5a236471987b707d2225c352952504ea171c93987970aba40241888983004207d44ac893b1362262c1638f6d013204e4037843904e65652118cd2d0462077438b42319a5a223c458926d1c661edc1f48275018e0ec41188bc3177e2eec80281b7178108c669683e9111e22c493688970d4a38cc3db827509ba08c46018503249d08c644788b104ea08c444c80490e2e09d41f48d6b1a5a223c458926d1c661edc3b781ef06520dbc68f888b065e007c11888970d5e0ec4352855d0bb20c444c1900523fa2c6c49d899712e200041bb8559180a1d445bc45598eda132c95b85e7045a24345b944dd9a5a38cc3db8d6b07d2303c3b7876d113207bc2658b5906520ddc7408b7484eb22c46b58d2d07d2223c19283b104ea13742ac855b0af6303c92e8c1324da40147198c110f6e1db43b781ef2d3a0cbca079713190515ee35488d91e71156e26e8275116234b40ee857b124234b445884dd03ba156c2bdc88f29de49b479c455b9ad634b43ad84dd04ea0e7446c88872ea60dbc5798b74873b0fa444783b11c665d0c3db881d0739156626e8275116234b41f4888f07625ac471987b70ab21d6c0ee974317d22074490839d873a1eba2accd2d07d2225c71987b71ad62f943b781ef06520dbc44580c9213d14565a9829506ee2dba26ec7d104eb031c4588d6b1a5a33a41f4888f064a0ec413a8bb70a2a07745e1891f0ab222341b7832b15e6030c5b584dd169d1566339865d0cee2ed45dc8cc3169d14565db8d6b1a5a0fa41d88bbf0a2a094c5e18e33200a1edc5e0876d0ede07bcb4e8329281e0dbc7224515923e221c75f836f1c622d3a14ac3e9065632e41928af321da54aa0eec8d72935031e4c18d2d192210c43db959504d2031c0ee875b10b201d20ffcd6b055d0776063883f1a5a0f0c4c184311b6a0564648855d0f6e236c8c583111ad6077466a8cb912b207bc52087d90f2e1dbc03a41dd818e34b464887b708be0c941b7837103ba07fc5b793bf1add07fe6968c910f6e031c0ee837306de0a54b3b9699277e07fc5f2429596a64cd443b916683bb0dcc1b78d2d268e077414a8b590587247c9964295af0a303c4a88e0d03ff30fc6c3876d093a42fa0eec37108be0c946b78ebf16e9031e69683c3130610c46da815919221574aca88db2316117c45883111ad60fa419282c3003e02744ac89551cce26c44b7898503ba07fc194836f06e20dcc063934710ee0a545b98d6f2b3a2dc214ac29529622d54267c67726690a56064888a83ff0f0c0ac8b2f238a0a54037813883bb34b464883c30aba260c2188db502b2236c8c5831107d235acaca82c3003e25544b789591332027405b86a50f6e22c42ec8f9d018e0dcc65c81ef03ba07fc844876f212d07fe0ff87cb0ac90b0e195832f06e200840ee871712b229e4161431188de145458c84cf1642002459e8d6b1a5a0fa464883c30f6e1a941888b0d0ab202dc19583730d2e2c222accf9d0a010c46844837106222cc228ac009167a497428a454f9e8a0ea418486710cda5daa28ac009167a133c5908d2d0a2a2ce22a5c8ef11ae145e5a28909165914561f48461165a23bc7198897200a2ca43db86a5166a140e2e38f088a0321dc59244e5816e009419744cf9a5a139479c84cf167a235423744cf9a5a139479c8d6b08de0f0c46c8b19165a133c06190a3161113966b586a9165a002459e84cf01865a9458444dda5ca5e1485188d30e2e1f2caf644cf87d20cac1b784cf25c62c22267c3e906ee48f458692df1631128600c8ae887bf156c2ac889a876b24747e243559fae44d20e0c019010a07041cd81c10032021418f8355003202141cb81c10bf64cd4ab5822d1bc63d64443874329be1df426e84f70ba6517c2a0867c86ab070400c808518620e5c61186a50d8645f435c84ff267230dc60c888717ba) (ReplayFast.packedGroup 6 0x2fbc061837309e62ecc6778c85252104e69968084815700f448a800514ca02aa068c03d0bde021202acc0d001f00f4334805518460344007813881a3021401e86b901a21dba09cccbd01550346101820d01a1015601e96630b8e1ae433480850eb60c7c8fa94c529fe468423e80f2807b00f499a8084807b021401e867116ca04e45cd85e5010a0e5c04280ab2ad600f4336867100aa0124b90413980aa021401e866d0ce201241d18cb708c625d4055892d029e55ac09b8871181a35040e0816280ab021401e866d0cae0ff40a08b9b00aa04e20a0c085075200f433686710092195c1928141045a0b5a0a0c141007a0ff405580850cda195c4c4876d0ede132c12a92b6828300f404283a90cda19c40248e1e8273504c0ea412b80e224b4231403d807a03ae7ac8084807b03ac332803d0b420eb424440eb807a06e40248085007a2fbc61b80eb025630ec5cd40eb986e2f7460c8085184603ac2ab8c3081d70ea449083091a0a118c13381e1040900f60cf818d179204e4332803d14de03ac61b81411ebd03ae0428005015630340e08b3b051500f65ee8085007a04ac61b84f301d504e609c867c833f2e6c6068085038217ec0388337167655ac4388d4102c715148d0833a8273021419283a68257223c0958139072e38349968163125a065e61f8d871bc605f6a6f8855093a1db20b1d25d091104e6447866d0cc219e45f7814117fe2d94b5389308257234c996409d8cb63cba000c1ff04622744004813903fe0e6c6168d2d046202744d08e330f6e000475e812b1b0e2df209cc0011a5a07fc118809d134238cc1f488970aba260c5e2843105460c440108db502b224ec4c58d6b02fa058c5b0837324c204e20b1c0011a5a07fc118809d134238cc3db812b16fa2ea4944409d8012058c447823103fe061c829839b001230b404e800103de08dc0fd8c1f251203ec874865f072235640bb8c62830f07fc1cd8009185a00040f78d2d1c661edc0c34163800207fc1cd8c2d03de058a04ec39b046215940048d2d03fe223c04e8f8f1c6600043db81ef030f04ac0b1cb7d01d30e3c074412b83de07ec3b78c1e813b00040f7823103fe35ac1f4800916c202740fd837723aa307c1958beb016e4a24952876f0d9e200204ec1ff00120274447832507622df4492838f030d0276004800103de07fc6b583e916c202745f580c323aa0cac5be836f01d30c24116825e813b07fc00081ef013a2df40fd8c1f033e16c449280e920461dd418384d31efa0734033409d924a0c241c78267204a01249558c08800308c40ff8d6b07d2223c19283b106520cbc1b784270002234c4d090530012065c04e8b6101860ddc5f58b7d0612061c81190250b6203a63fa88011efa073204ec197046207fc1f48d6b06520cbc05b84270002002444790531342234c1b781cf02c604ac8748a8501ee03cc13e85b11a5a027418380e9033e3fc481440e98b6224f444085970d4a03a4431427d8b6219ac9248cf50096164c2688520832f07fc11883e91ad60ca419780b7084e00040048c1f111e414c4d088d306de065c5be837716c2073c542812b01ee09f4079412b824e04ac33a804a84fb07fc1188d6b07d2223c000905313420ca42138009183e065c5be837716c2234c1b785b1013a0c1c7f881cf0eaa067e37a8c08813b073c04e910e832f08c40ff83e91ad60ca419784270002002444790530e362684469801f06de0c444c18d2d1aca0c941d8830902c62d8406180bf030e16c4811886b0f6e09f4410889b0ece10ac61383df2b2a09ac35a418786121114248827d038e065c07980492e9d058e0ff823100022684213830907d235ac194888f20a6234c1b7848b039e443c222809d8b62408c435902524263942000c00903fe34b41f48e331ad60cbc00087b7084e0ca41b7809d178a0dec5b080c306ee2fac5be80971b26340a04ec23103fe30d457e8311073634b41f488971c6615746b5832f003e00043ad8163030e458c73387b7084e0ca41b7898308620dc4aca8db516fa09bc04e809718ce067c7068495256d0dee11881ff186a34b41f488971ad60cbc3528427016e0ca41b78bc5251243a460a8dcb0af611144998bea830f35ac1f48d2d112e08c40ff81870d525d740048c09182a2d849ba9288830f35ac1f4832f130634b47198299077602748c58187112e058c194843906f64302245c309124a395221ccd6b07d2260c696918b0856225c352832906de08c40ff8beb08722d8449992888873109c6968e3303fe1f246138d6b07d20ca41bb8ec916f900066968e3300ea1e5c6b583e9065e225c0b1855d084e007c194823103fe0c444c18d6500124a2460f8ec9260249cc5be8bd9127625641bb878d12e226c465a8000884f0e6c1188564873734b41f481ff0462223c41f8381112e1a9471987b7064a0ec41c08009251230242d185cd1e110c66488882f051109f62458d1b04f90b7e57e8ab918990a2616f88ca8463006432281ff861a0a24484823103d249741448f23046207d40ff430d851207d46968e3300ea08c44c182750f6e0fa444b86a51cf60b1e4848907266236ec40f88cb0856068caca82690f6256a42c792e90db10a261188063181909d61188063181a08c40fa89831a5a0fa444789090c82226c79c87b700ea234c13a881f119610ac8c6959484eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x364c3db81d1167213bc06881ef011a023c3c882b9134a2934429826791d223dc47a826716810ae60468089225e09341b7837f043a2c64222836483a313c459284eb01a208dc0048b3d001a028c156877b04ae07843b5850f03a2084a156c82504350a2e2e38b2881a30344055427d80da01ac0348051009a013cbac921d1b0248ca133cb1915122cb2068c0d11682021412fc0791651034604280d11622013c036805100d60134034975b0112022c084813916320814118825f165a099c13e89212206348c68c8b091642233c06186a902224f74449427d810a04e458c8205011a023c59c803b109e292c188819f833e2c52133cb2510ee11ba12fc04f00da0144035804d00d20214bad8109046204e458c8205011a023c0dc8b390076213c5268a31141e48cc59887712146118469584ab16122c8494a8b24846304e458c820506ee2c2468b8b250462428c5964231842e2c840c7821b90ee2d1210bc62b0d5247ec94942058a962ce45ce854b167206e459688d908dd06e6044808b2146082c5308b09163a2c840618647022225ec1888b150bf62ca209cc3f306e204e40bdc8f311b6145a09cd3652dad0426036806b00d2014402687b70ede1f02068c08500122cf40dc80d106960d341b7839f07b62c64b6b89df149e05ea068c009167a06e40688b09021218a49e8808500e22ce409c8a5512922c641be8eb52dad06e60c18b390a962d040dc8b1911ca23ec28b41b9882a54ea0c1c0051502332c5a08b2d11e62c62084c009167a0214084817b827201c459c4139809e01b4028806b009a01a4bad883f007604e2084c0d1161202dc0048b3d0112022c526897d022204241b7837d01ce0d1c58c8d1508f2221a09cc08d011e213c3db87b90ede2cc2068c08500122cf4027806d00a201ac02680692eb6023404783a5239203640088347163a2c8459c803b07b61e4c09c8b41082a2c640688851149a28c47268f1f1661034646988fb01a104e604787bb1fc6234c47780d19cee2cb2042c237010a2d0409c80d1030606e4055808d011e0e7c73680712d5a222c59c862903aa288c51289f5149e214c3db87cb166205ec3b681eb8956492a0eac629165a2d14a5992930dd2032459241b983aa06e459e41d58f221e5459c8b1d260221d4592418381562c64042813901a22d04046806d00d601a4028804d011e013c0388b390372060cbac87cb10a6292c6968739162a2ca418a89408307060c09c41b9827201c459c87871662060e18980cf16510556458846e81a32d040688b190dae23b44798b3d15022cb2068c8d31a3a2cf447588d501a104e60428b41011a01b4035806900a20134047804f03062ce409c97590f961e1c0aa885311ae23bc06886d682ab02145a08b1103062ce4027805100d201ac036804d02725d643c387cb02a904e609c876f04862ca20c1c1390306337c598418383062c4440e80851682495410e816303aa2c641f981b883ab02145a09255043a058c4d18311162a0c6c21e847500122cf44a083931242353c0e0d0190e9506e669f89df011a022c1b896d708d2234c46d842b11962d120c1c18303723b8c0f541b9855a49541768009167a067e4a08b28830720745888085168201b4035806900a2013402781412eb2067c0c181b90ad6058a0dcc3db011a022c4d18d3f0622277c58a8df518ba10ac2018b1906e211a20cfc04f00a201a4035806d009a0504bac80851682441492a8c9b094608741908163162a00044d14183809e0144034806b00da01340a09759103a2c440428b4124aa08740b189a306222c541eb87af1be6050c594416383f602340448249049a0dc41bc83770f1a2c6459e8b0926422c7209ccb11046e01b4035806900a201340278abf02725d6410b821b03c20ae40b188591671058e0428b41011a023c3e587870ef6202c4268155a502293209cc237157e07bc0428b4116220234045813916320fcc1b881410dae4d5c23941418fbe216209cc237157e04e40a091b9167105065888237157e04e40428b41011a023c0048b3d21b61db412b81e50f6e1dec276880b105e20cc01e80f311ae213c5258d2d03fe225458a83db088104e63b5885900122cf411b8b29003231943d9810b0b8e0554a07408582722cc453281411632245c48280851679050622f823702722cc4055800794ca1f9cb6a8005000e23fc0b180f1157e05046328183028e258a0b1c7e70eda5b5409b96c1210105063f396d501e22afc63284e30fce1db43be85111b8504e60a08b3902c604e458c88f711f6239428b8b3c8273058c0a08b3902722cf447a88dd01a1058e0048b3d02722c640b1836f06e20df44458b11161219e41898871183a2ca20b1c009167a04e458c814116721e1c046808b033e04dc58a816308e210c42374163811a02244ee89df134a293c0b1419f80122cf409c8b1902822ce43c3875b046e02340478b11106e268c69f89a51ad6277c52690892dae214c9118b1507b61edc4058ce1115a1de43d68c710ac5058e91192f704a1050600280aa8273172c59440eb922a105a068cb4506322cb2055c009167902164398b4480ab274401ec0eb007a021402a80d1015604e41cb891f1246423c0a08b9b19ce37ac8484141807a02140a084cf16c9050601e813912462f2406880ab186e0fcc02a8085123e0e5c8478bff11a6) (ReplayFast.packedGroup 6 0x2b9443b8112805f0e944458dbf1bd600341d0908b1eae4a14107907b062a048ca07856f20e60234496889d100900b6018802d005e00cc09d8af1018e346456e8d17159204fc56c8145159a1e341be815515c2191c25d850913f625a44d5810f1dd22bb465f8af882ab031c69141459a2e031c6448768827f031c69c8d171592031c68c8add02762bc4566813f0cba195c5768ae10e462b444608ae8827f031c68c8add02762bc43c68d17159235b45688377244e268c6b283931a4e4c7c57040c79a2e031c0028af902762bc45748f5b15ba1e142e6891715b204fc576802d005e2b2432682c913f625a408787691599031e09f8aed02762bc406386570cca19845648add16022b842ab8af9124201c456c93b315a1031e580814515f2031c99a8acc818f04ec5788ae9018e1e347ad8adc818f241c582892115b2234c09d8af100e22b4457485cd006200b467e8a45134601d4063881d006a0c8ca324145907e04fc0a28ad912163c6a0a2c83f027e117c250892c827f247c48a89230cba2be45808ad9266a2b3409d8af1044a3664568413b827618dc5c1838d07262b740718acd15a22b6409f8883028a2bb448f89150c5a33cc77f8af9160223e47868a870f261dec1b6880b1cea2c4c3dd8af4828b04ec09f888307262b641c68ad11a2e2b245c18acd0c6e038c56e802d005e1934087897b12fe30e457c8dcb000a3bdc58084f703fe2a1c01a894115d104fe09d839315b20e345688d1715922e0c566863715ba00bc4428d230c5219745708aed1ae625fc61c93b315f20014580413b82762b440068d1f15d217ec2e6888b0cba24340b78079160104ee68f8ae90bf61734445865d15da59dc5648ae1110e234c0618b83121a2b3403c837716021aa40fc413987fe0c54bb0843f18c104ae37d8dee823b0e546ab411389422c12088cf8b08ba0b8c0d9410990be2e3a068c28704fe051409d853b00cd02ae0408106811f301c0028c08811b1dc424e8ca2811720bc6c3404d88de14040048b3d009a2c340458b2d0cba4cd2045c04d161a002459e808b096e2c62045c08b009a2c340048b3d266a117c38d8b4108de22c40048b3d009a2c34332865716122c8409593b31621022e2378501009a2c340048913167902263788fd6810b0b948af406d841e0d1c6ea8d4080d704fc033406990f6119a028c313082a4152027c0c30c8e37b2026c06d00d601a4028804d009e0214bad80d102222c440448b1900122cf40458005168205ec1f981392dae04244ee81ef2035022e0428009167a2ce40b1808500122cf40448b1902222c44027806d00a201ac02680692eb61eec09c40898156044458880d1011621bc027806d00a201ac0268069010a5d6c046808f01122c2408e925d167200ec13e8155164a34ac0898b2d163a067c326912f03de1dc43b784ab0f6e492ca6a884c82ab272c485821a823b497411b8089008e2ce43c98787163a2cc41ad8f910571022604283ab2e262c746648b3900761e4c0888b1101a2013c036805100d6013403480852eb608dc046808904fa222c0cf86651f6e0942088c3130115034604580d10116044459e804f00da0144035804d00d20214bad83711632047448b892116822ce43dd8230823b022c0888db1167904461bc80d186262c42045c0ab010a013c028806900d601b4026811d2eb203440f7975b0112022c0aa815f0f0e1e3459c8b1d041600145968b410f8206e44bd81d1110a346488c8ccd0c522c945848b210222085c061818283a300145a0892100e22c6409c8b10837300145a08ce91a5a06e4469892100e2225458c83f3162106e60028b411a3244646668b2516122c8410b86930307060c588415f809e01b4028806b009a01a4bad808d011e44bc4d189a51aca29349c38b41000a2ce401d87b9109905561b7804f00a201a4035806d009a0474bac80d103de0214bad888702aa268c6b2815f270e058e12f8b4082bf0dbc11b87870f1a2ce458e8011124247246b7415586de013c028806900d601b4026811d2eb205543c3823b1672058c0088b1082ab03440f7808d0112093410e836f111618a444388d3009e0144034806b00da013408e975901a207bc042975b046e0224047877d0ef613b426f880b02aa142c58e8acf23922c241bb837d1622057c58c4155811a023c4f989f51aca29349c388511682001459c411d81a207bc042808d0112023c08e8b1d00122cf40aa8b3900761e4c0cf912f049a0dbc10e888711161df4469862909be59c4911419f811a023c4d489a513f22934428884d11a61edc442876d0c5207aa0aac009167a00140068b41162205ec0ea815503723afc5308cbf16322c245908b2507e618c44ee96d682ab002459e81d501a207bc0aa800d162204740cf81d083ab0034588836f06e2221c4908b1883a305540068b11000a2d040bd8b1d046e0234044808b0492087481b81d10c52075432b866514462c84584897d244907460068b11000a2d047c08b1907e64d5cb6b419f968a00145a089a300c6067a0bdc20502f62c6208ec0d103a2047413380aa8517591c10942678ef20ab431b8b24823b07bc11b8267167a1df408e82b884cf2ce43c88267011a02243be8779043a202c12696a12445074611b81d1051602ac15cc15501350a2e0e8808509a2364cbb28f7705722cf414591bc8573)) (q (ReplayFast.packedGroup 6 0x14ac29387e9238104c6036803d121230040178bcf17c209cc47f8c0b11a63bec5f883c9026200bc5e7806d007a242460080f1171a5a6c5ab8be104e623fc32080d916e6241c60388d313b6288496a8ef908561b947f94131805e2f3c77d8bf100da00f44848c0101e22e34b4d8b5717c2190c13988ff0c8203645b98907180e302c4698c0507923d0c4ed8a6f219e283c1ed83130afa1a2206cc0f1171a00bc5e7806d007a09cc483845f19ce083c845851f0ee100be036803d121230040788b8d005e03645ab864d09fa01241398907180e169c22f908b16e600fc1be8c39087625fc461810f01ce350a017c4fd01e22e34139806d007a241c6038909180223fc22f8be10c8218fc0178b730262101c5ab413184e601b401e8907180e117c47f80f1171a13f40178b7305ea234c60589090c8230043c98615180a04c43b6940f168d04c61d287eb0fd22ccc417877b2e16384a017d08b005e0122078c06d007a2424600827311fe302c0788bf11a2e2d5c09893b317c104c6036803d1212345c5ab8273120e301c60088ff1816234c2e28657266a2dcc02397011f22278426d8bce81e303c45f0813109a211f2098c0f117c209cc036803d120e301c4848c0111fe302c469876d0ee213fc3db81ef16ae31541b981b514de29d44df894919725c0407080350fca2dca078c60504e601b401e88ff18160c944848c0111a61aa47af8a6f141e4ecc7dc8b570956254423d834e80db01b468b909a80db09cc45880f108e6247c603813117c2302c0368b7316ae026c5e78647187229c424187b7192208f2241c273116203c4239891f180e04c45f08c0b00da2dcc5ab809b179e191c61c89c10ede07bc6ba823d971a366432e909a826309cc239891f180e01b40788c0b1162117c244876f1b2604c40f785c3090608f43dd8c0489131edc241c4730cd2222c0368b7304e6247c6038b5706fa011c0788c0b071a2e341f98c9114de29d44df894921d600d479b83a109a2256c3a2852a88e701b407888b108be09cc4968473001a028c3fd847d899611e61d094de88e72d5c600845f04e603c4458892d17c2302c9d9845d80e22e32036c45f00da11cc5c6845d009201c4845445d88e62e3422e806d08be00ba239c4732e7a426a239c45d17c203c460588b108be09cc5ab93b31802247c1cb908f213511761cb8d1f213501b60368b8d2d322d5c0788c0b072e4ce47228be127663002036d69916ae03c460588b104e6234c1d18ce72b56391477d806d0c523004320908707b606d479040f1a136117c07881371ba609cc48a800510f2023c458891316e611745e78473066a00ea239cc011a0229544a492d508e3345c5ab445d922600140a385c50bee46f2078c8b108be426c0788913000a04840a340f1a136244c0788b73171a09cc48a8c0110f2023c5e780e31a0229544a490eb1e6e00d2078c00501e200ea147c0052a0a361c61f822d063616541b596c3079509ce139803d2136352c89c8b57265a09cc1478c0b000a117401e89cb177621e404788e5171a007479b932b1a4600d46e98c01227a2f82147d32d04e600f44e58bbb11b60a3c23881b1110911c6139846f97e211a643b803c851f09cc01e90951a962d5c5c6828f180232fc84d428f84e600f44e58bbb27662f84691909a84e709cc4668d47063109ce443836f27fa094c442890913962eec9968d4b212a2e345ab88cb1f1236dc5f8878b1f6a0a3c86d8035095609cc1ee929117c1119e6028c01180e07a401d87930f76182222ecccd01350abe3c987b9242a48ca04acbbb07ba23ec5b98095055d1166385832080df11245eb838f00dd11062c7859315950a069a8828128a510fe64790c6887335f47a48cc7104e31ca213c9172155105e02989ec82070c74081440393fa4a9a06cc671074a03620e9c9172156074a090ca03000a4b647c88121008d0b2e2e291de856b090c3b741d383a6367c15a8df881b303641659319029d0ff6783890924f90f7e41887b487af2d545dc8e3917990b4e73482d32e4104a637b812901e50eee01a84310dc229a21d6c6030bfe37e4b20814e824304847c843a78dca287c60443a1829e171411984a486ff5d2cb5a8aaf0b750dee3109389248d0de65e6879317f10b061078ce707463d5c2fa82c0866f0e2464b431988b2274a188cdcb1d7a41aa16fc4cd23c101062a88040859300ec16442d780ea224a164c7ff184d0ae6619896d183d0ab67208eea85531b546fc8c8f0ffa22a213ec39f13aa15e405641b383660542133c18302a1013602682de805b013401684b280170134016800a84bf0134016915a84a300b402692ba849b00b4026864a849301340168dcc805301340168028847700b4026931a8463013401689ac843700b42414217805a01348e14205809a43fa0ffc04d005a44b20f5c04d005a42d20eac02d15150746016804d096106e601691ca836700b4633419f805a01346254183809a00b44ae417b809a24ea0b1c04d12b1014e026805282bf01344aa4155809a31a20a8c04d1ccd04965de8125177105164a48c7e827f247c658413ba70e30845f684250ec9048e43481510615040e1b4810306c9044e0ce8db6814f006420a8905014d031e6a080c68063105450280311b1d031e065834880670b44154403189260ad4502402d805a002457e402d805a) (ReplayFast.packedGroup 6 0x2ee01e808b17c2036460380bb2135079e46c95c4826300f443c80d9011e302c46c802f1806301c0458be100da2dcc5dd80eb171a07ec1b883f30262301451984ff12da29140238a6f0f1a28c44df8bcf1f261d9c1988885095602dc4b0413190f2036404780eb007a301c0458be102624c0484d413180da2dcc5dd8b8d005e300c60588d9179e1e3452287b714cd03ae06c8071180d03660458be10e3601b45b9802f180620fc06c8c0b01d62eec4968225199a04c45c640eb805e300c06c8c0b0f9600f4471806d1c8e2dcc0f38b8d01d654fc7fc40eb81b220fc0458be10e362db40368b73005e300c0f38b8d007a03646058e4701162f8438d8bcf0b4e03ac10a814f1bba44c41248b570a8e00fc32689f90a16442426f84ab08b214ec11e909a8493022c44c8be0842b00f40458be1079e171484d41e781162f841cf8acf02632f3c01e80d91816022c5f0909b005e300c3e588e300da391c5b98aa91bfe2d5c4878130829b204c0cf41318c9a00fc2d388e313e62884525850b0c120bc485b84df0afe27fc10b40eb805e300c3e588e300da391c41f871b16e6119c43b8a4b121e2fc206cc83f01162f8401e80d9122e4b84602803b01d635b432b909a81d700f4471808b17c201b45b9802f18062e341578ccd179d036601e88e3005e01b40458be1177603ac06c83b1026e04b418d813714ce37743f78233050e4eda096c83f00da2dcc0178c03180a00ec57b411785ea1c6c3af84d91a2503ae0368b7306fa0dc45ab8dff1719036601e8dd3006a01b45b98bbb05ea238c0178c0301b25c7c5c640d981162f8438d806d16e600bc601812d071a2d5c56792d5179e27841fc875e8063001448b839f082a00c47ae81730db5022e237808b181600f446c80d907263324605806d0261036638d85d908de022c6058d1716ae190c01e88d90c8201b40758b8d071a00440d8942c811711bc01e808b1bf60e3443c808f01b234245dd40d996ae01b45b9802f1806036475b8bce81b3190c25d88bc811711bc5c6808b0c6e2f3a045c06d16e600bc601872308e101b60368bcf011600f41cb814c8117092408b406d83ce2eec43c8117011e09cc60088fb000a03645f0806d0d4a00bc60182d511fe022c10a803b163d0b5627e802f08de5cf40248c3b03e3378c7b681f084e7045c484923b0cba11ba124c8ff2659079e200811781b22f84036802f1806302c32081e7180e1f2c12489d52d5a428c5e78b8d022e2d5a124cc0b01b201b43208909007a09245c68ce70192426a124cbbb01b201b432084cf03ce301c0178c031816036453c8a6f137e0fcc5f0923d16ad079e06c806d0c822424605802f2f0a4cd406486730092079a06cc0d90d2e2d5a10ac02f18061edc3e588a71815036606c8105005e118c11140d9820a03645c683a32b56012465b89e5060a387c16a972081b300bc0828325044501b69968215171a03645f088d300da00144908907123e302c5dd803d18020f0c5398a270d2e2d5c0da8397266a347c31490870e5101b606c8be100da302c50188ff08dd01b606c8be100da2604600406d81b22f840368a73144e1a5c5ab8c0711a61c6c1398bbb0752242c1248d1f210e43ca139c0d917c201b45398a270d2e2d5c6038f6926722f3a124c8791f26222a11ec5c50cae4ba481d86de842b03645f083a31a3e32dc1d180d917c24cdc5f88463042a302c47f8468842b301c06c8be12b562f3c60085a70c66118c469802f18061f2c10a8bbb121600f41a88f1d1ca50856603802f18061f2c44780d917c21a5c5ab8c012b562f3c3c2846311a62aa422f81b5125a09240458d2d0429036613980d916ae10ec1a78c0b0792301c4908bbb120e00f465b8b8d078629bc507823d180200bc9e48c02879303645ab83c908775a645e743c9847a0d3c2ec802f1aed0d3e11e8c0101b22d5c0178c0310f2023cb4c8bcf0c7e12ec13988d311fe5cf45f885dd210e36ba139c0d91a5e2d5a11ec0d9099e2d5a06cc0d9171a0e8c1398c0b047a4ae4600423d81b22e341398c0b026e21e4047823d074600bc60184631b9e23fc5dd834f1b2e2f3a1a7c4e91ed109ce06c8b8d04e62f3c3c780d9171a09cc5e78ce70cc211ba139c0d9171a09cc65b8c0684e7223c41f827303d224244d74273805e300c139888f0bb22b5c0178c030cba3b345f8427381b2339c5c6423d8c52339a06cc0d90c524cd2075c0c31776250c53783c3007a24247d68c0081b3030c0178c0310f208f45e78f6b142228546748c7b138a28841398bbb06e60364605808f1c9a3da46028c01237e03aa139c02f1806030c11e8bcf1ed6100406c8c0a847b08f46058401047a302c19281051e7a4cb447f8915210e234c7c6423d8186177c06cca0f14de01b4ba98bbb07863c8c01e406d911e00bc6018c070f96224c4698d3907f900be139802f1776242c01e806d075203640a6cefb213503660368b8301b101b6139802f1776242c490806d0136036448b8c0b11a60e4c098c1b111150366139802f1776242c491908717e2245c036864117c230044908c071816234c5e7814d1c7901b6139802f1776242c036865708dd01b60178bbb0726222a017c27310f201b401e8909120e03c45c6802f179e5a6c06c804702623e4c2c3413181e22e341c68130841f5d943b6852b041e3874402420f8eda))) (q (q (ReplayFast.packedGroup 6 0x37fc0368b73005e300c00a8c07044a2e3417a800300fa1f2c48481e90026300443c8b5701b2202c0758ec51f26044c1ed83e3006a3f7c06d8a3718f6252453891f9112610ac35288d1194e350a089d6f51129036e18a904b07b61d8c0f7834d01b6034c211845b1fdd03ae17a8a4b14aa34b44a4873923f200d421583151cc21cfa06cc2f525e23b1c7f2803514aa0f6c18a8949209647e421583d307a23fbc052827f097901f600a8c07005e300c3e58003121207a4009806d16e6301401d807d171a03645dd92f11d8e00d452583150259036603e8b8d002a00ec6028c07005e300c3e58003121207a44478013180201b45b9945b0c5203645f08641164e5adc1188a6f14e229cc5e78a3112fa293c5138679270e53645ab823f048206aa06cc00300fa2e34047803528b60e7c485802f1806301400a803b180e1f2c48481e9002630040368b7310f22aa48558f931a4e2d5c2d38467007e2fc47f18eab149a292c1f683eb0d5a28c44fa8a3b02a21d8428384030f39023e1cf890b12123164bb081390226435203ec01500763014603802f18061f2c001890903d2223c0098c0100da2dcc1929233044e0abc5168c7b12162f3c51c8a71193a3ac48028b2705ae09a422183db173e19b485586a507aa21bcaec40158026000c4848c0100da2dcc0178c03000a302c0388b8d002a2eec479807d1466291203ec06d16e601c45c68015177600bc60180051816000c48380131212300440f8dbb00fa00d47d58fc10b12273203ec37111e607ec5798239148a26ec35291790f6e252c1634015800620fc22f85e300e22e340368b73002a2d5c1bb802f180607ec0028c0b0006004cad08a37138a32e43928034802b000c935802f18064c845e78003031e2f8425d8909000a19040368b7300e22e340fd801318024e2c5f8401380da00bc7238c0708ba00bc0368e47180e000c5b98c030f1a2f3cb028b57098e0dbc998890910f2023c3208be1166e3002001c06d005e02ec60080031c8e03ac6034003800600d405d8c01007a01b45b9802f180621e40098c07011e247c60580d9002a2eec6e983e300fa2e340fd8a4506e24d643db807505ce05a203ec01300fa301a06cc879011e302c01e88db1776005605d8c011a5611ba009c003006a02ec600803d10ee2fc432e8013171a04c46058cd31f4a0052009c03d10ee2fc468b8b570176300432e8013000600d40368b73229a35c47528eb7177624540f78bcf134e302a009c0bb180200f400980d9229a426a06cc0d9181602ec6008013124601b45b9802f18062e340988c07026e270463d813f17c24c7c9158bce827f02ec5308c00826f03646058131180e000c01a806d16e600bc60181fb00260f6c05d8c0119720cbc1b78377016e15e45488b568263000c01a803d00da2dcc0178c031c8e048e3e5953f03b9036600983db017630040368b73005e300c43c808f082a009c5c68c0503f648cc51b89c506520dbc1bb8cf70cee2d5a009c3db0006004c00ac003007a374c5dd8035017630040368b73005e300c43c888f011e001448a89b305ea23945ab837d08d627744ef89bf149e42245c684bf180a0d5cb95401388422eec01e8c0b11b6000c6e980bb180201b45b9802f18062a0460380ab06fa00545ab40038176300401e806d16e600bc60180d91816000c0098b8d026204dc5dd88db044a301c48f80eb148a1edc09f8451089e40b407985b12c36048a09fc0d9181600f409b8bbb11b6000c0368b73005e300c05d8c0100262e341128c07123e03ac52287b7026205a418d82b32ef610a40b58c44826f04c41ed806d16e600bc6018013171a07ec06c8c0b026e301c4d78e470f960f8209bc13124ce02ec6008013171a000c09b848100da15e45e78b73005e300c09f846116ae00ac5f041378fc6248c0b441318176300409b80eb123e01b45b9802f1806004c5c681fb00060364605803d02622eec46d837107e629143db81a708561144227902d01e616c443482e708d62774857925f16ad069e18d891f07a209fc2ce8169903a219209bc013171a036460580bb180201b45b9802f1806301c1128bbb124604c61c98d4f087a070423a4013871a004a055c7cb26cd01f605d8a811801004e05d8c01266e00bc03680bb18020c540098ae72082175c32e888a802700bc036801308120d0c00a93131c9e44c200ac0bb2d4a3002009c31506920d1c6438ffb01565a440b48013002a032a001c0d901763004036802f1466000c5c6831502622eec1cf83ff1052448c1a4827d0c5201f2098c003171a0c540178c03180a03645198c0b0176300401e806d16e6236c5408c070076391c7ec8a4b025b0e347b0400381b200bc5198c05181602ec600803d00da2dcc6018003180e03acad08c7b14e204b46488bba825b00bc60180d9181601b45b980bb1802000c60380eb2b4228dc4e2806d16e600bc60181fb14c22f84851922d16ad03ae0368b73005e300c3c6820b179d000e0178c0301b2302c1d8803d00da2dcc5548e4711ae20349198b23145a31ec6b28a3914e2292c64e87311e864014a6c923f0aa60fec175857702a2265c4fe8271000614ba06cc3b10176300401e806d10f2023c09b81a701b22eec21e88a481b3239409640bb807a01b45b9802f1806036401a80eb171a02ec43b8bbb17e203f423840d98262) (ReplayFast.packedGroup 6 0x3cfc01a40a782263b8201cc131007a042401b80db001e01bc0c38a4b10ee2fcc1c98acf1992571c3098aea806f003c3728987210e00f401b85c7024a090c15a80a7053a537a01bc6e5001e261c843803d00de17ec01a8037124201c440e910524aa04240c482ed0282326c770839d0a8a150c53784fb137e4c84ba981310a2a21dc7138b54806f1b940078987210e17ec01b813700721dbc3b6969d281e01a404d4137801e1b944c3803d00de421c2fd8037111e03845b480cf9bc6042a01bcaeb0dca003c4c390870bf600f4447839f026e35040678ee10f9600dc20993770a7a04e46cd8081299a2d3209cc6e5001e261c843888f026e35040678aeb007a3b843e5803726ee14f41538871073e17ecb7890212d3a1ecc7278e7d255104de2fd80e11a16338c1218ddb0ed9049645890870b8e21c4189806f001e049492e888f05062da2092c8b1210e1b942fd936d0b8e09fc898854507be3d9caac411395d61f2c458908700de1b9406d831f0262044c01a85fb0b8e4ec40849233145a31ec51c8a710e6255c4449411387622bac4589087063e04c43c3803b01b61f2c007806f111e1b9443b8bf307262da437786510462292c84f8635159e571a01bc00f111e1b940898019007a3b84575800f073e01bc37280db063e00ec01b81311bd2571c3288a4b0c6a2942089c01900e217ec1cf80e11a820d1c43882a70402078401b84a481c30f34671400f801e004a06cc0bd018a06ca007c125003200f420e80350862003c447892d00de1b9406c813101c2036c038842d103a49540848ea9046603cc769923910ee1a945f994370d2a09a40a08ee081c303640988125003200f420e80350862003c447892d00de01c40848137061a0dc427f89db10ee2fcc54b8b5481b30064007888f125a378c764822d063e1dec0be877c801f1b9406c800f01b636ec84380e1083a00d2070c00f01b6036409286e51b7600f4218908700de352c084830d13b64cb4098837110ee038499d8bf305ce1c7c34a816900723b82007d32d02621e5c06c81251a9604e48588887110a35bc33681090026006400795c7027e051c08991670b1a40dc3db835320d2250401a414780322944007413f80de3b8403a878d148904e66a5932d002604de098812500de00642fd803d006a53942188877213e2a945f98b8b296215ec37786ed061a0dc40fc85af286e29bc4ed936102b602f4390826d04de283c0e840d980fa0362098cb7502262dc206cc125025200d41f180d900de00f4443836f273229d443b894917e642546a58397077631fa096c243036d04a620e8012823f0064528803c81b730440898bf681b31b943db80db18261eec3e58c11181e221c442876f0eda036408f8019036e5a74a0781470a223bca08fc6e50251036e3db81250dca2dec3dd87cb02262fdc5fa80db110e1dbc3b6836f023e04a684388c92d3a20d4553411f806a223c00c81b7007a5a74a58940f061e36345aa41138dd203ae03e803c81b71b945fb80d9814e421c46688c908ae20d409440a78bf6171c63e8870812b2fcc047c07d08d101be037808f116a00f2047c06f00fb0064009406f911e0ab482988eb165501b62d3860929aa1432018c5c50cb2537c27b8c42805f098c1588264802b1914009c02f180601b45b98003121230040098015180e01f460588ff00622eec47d82f500de30141ab87b9138e212c5c68a551f322524047811f0db60f6c5638b570cf236e2047c07d181601bc6028015180e00bc601806d16e600c45dd80031212300447d8357138e2e3447f8d7121623dba037c015180e01b401880031212300403e8c0b11fe00bc037887d081a2e3401a809521622d5a037c003121201f460588ff00de22ac36d8177011e0b645c6408f80fa302c00188ff00de22ac48486db02da22a43db8015180e01b45b9803117760bd460088fb002600bc60181fb06e2023c1ee8d85006901be00a8c0700da2dcc0188bbb05ea000c4848c0111f601f460588ff002600bc60183db00de1edc3f6904d171a07ec1b8808fa4ee27745268e7280df000c484807d181623fc04790748063000c03e8c0b11fe00c4765806f2426323c047cc8d168d01be0018031190201f460588ff1d9642a400a890911521b6c3f7817300dd00c60368b73005e300c001801500fa302c0188b8d03f6242447f8c07180a48cc51b89c5011e109c5ab837706520f6c45488ab072626d2047c00300fa302c47f8015121200bc04783db11523f5436d408f805e300c00a8c0700da000c03e8c0b00622e345b98c05246628dc4e281fb06520dbc6844031921215d40e98031014d01f600180d90556000c484888f011e19045f0807d01b232045f8801503d2301c0178c0301b600d4b538ecd16ae2f3c33c8a1c81b701f400180db01b1023e03e800301b2242c00a8c07121230040368b73005e300c8558b57011e2e341bb92cd006a036e41790d4811f261c485839f28b6023c504844d0882379206cc015180e01b45b98bbb05ea00bc60187cb000624240f4888f0026300455480d917c219045938a7114e629d45278a2712923b1c73585a501d6036c5ab40eb86fa3be408983f723f20fd40aa82cf0435036e001890918020054603802f180603645f08557179e01b45b98bbb044a5a6c5c640d980da2dcc0178c03177600546038225171a)) (q (ReplayFast.packedGroup 6 0x38446780c90d52177c50d80c3019e034c5a74117970e030c5a8410f81e2032401e88d9111e176435480e101c6043c0d881171e6e5d7c01a4117911e034c420410f8bb217ec01a922f08fe5d7a078c3971df6038c077cd170ed103863308f1a8193032431b80948193004c0648d17023d032600980c9171e0c9c07040c981c249745958c1316b203845e885d9007a037c5ba802b10ee303c0648bf281bf12dc06f40e18bb203bc07888cf1906004c2fd9739138633e4070851d0bc103c603e811281c303bc0708c1301e2043c089c51b0079043e483909481e303bc0708c130bb2233c07880770cfa3eea078c5d900b2223ca158b8f177a2d641b98c830bb200d4b9c8cef13861edc67c91010ed903be03e803d0026230452840e1977a2f442ec8b8f01c2303c28e878514f21f2ca7940e1971e2ef441f85d9111e03c400c85fb007a24b401a88870736276c875839716e903260648b8316e903265e885d9119e2d6441f823701a62ef461c8a71165603bc447892d110a352c0d880c90bf6539a069c0ef07263a4c44581b10a3205ba067cb4916a223ec22f883f09ce29a400589df066a029e527803b1a0102769e58ab08007002c04e80a7019e2424069800308be245400286bd00f23a548088fbf129a05ac0b880e1021e1d54b62869e821f14cc76940e18d42151408540d39212245425f80d281b7242484f40d380f2000a067c00b1212245406740a78016245448480a7019f1cec00140a78016027448480a70b96000a063c9091a56427a053c0a7122a2ed45a780c7156a01e47cb8e95177e3d945db83db170a030c2f78d6f16d63b0c19540c79212000a053c9090006245433b8889075639dc00286bd00f2339474a90111f7e25340e587530eb21bd42de409da5b2002e063800a80b317ec0094039814a000a00ec07d013a000a006c5fb014a02b45b4400b80fa000c5ed807d00162fb40068c21186e00e45cc80a516fe51c43c6801d185204ec51b89c500b2345c9168b62803b00346108bdb00fa002c0528b7f0f1a00e4a3885fb006a2e645f68425186e00745e3947507ba422495889c1139e277463d83b721d624e41348c2f0f6e216200ec01d124601f4006800b014a00e4857917a803b002c03e800d014a00e461b801d2a6102962fd839700f6033c11688871d9217bcab580e1067624b40d082531a6d00e603e8c3711820162005c0a70072011c0068c2116fe002c3c68bdb01a619b4666807d186e2b3c294805880e708ec0a8403981a6029c0068cb70445002e0698a61182e029c5b1800d18422af411b804724ba01c45e388a3173234c4a3880730cae17146918d1f0a522f6c3268039095e1d9425584b90bfe40ec05b93cb145e37b404c897b1ad6002a01cc0a716c6034c5308c1700e6195c68f8237008e348c2948bdb0c9a00fc2e2807117320034610807d186e49745e380fd17620c6c51a8a371abe26ac052803901ce0874310825306d9034e0398657266a01cc053804701a6036c084ce011e921cd477e40db978e30bc0068e8716fe195c0538b63184201f45ed805b182e24b408b8d7128e1034e07580728177410406940a780fa30dc00ecd1700b1003603e8c3700b2036c92e80c701b6003468b801d16c62e6465f8c1700fa50ac05d80a70cae4b2418840a7978e01f461b80a717d902ee06d8cbf182e01f405d40db9706042403e80db0cca59dc44283ab1259036e61780c717b62dfc3c980db17da042460b863f1bae01f49368b63007e043c52789f70682143426f84ab0ef21db440592b2821f30bc06d810916fe2d8c0878c0b0b9a17ec4868125195a1a940894125818e2f6c61780db0212302c2fd85cd14222dfc5b1810f17da305c31f890d195a044c74697570599044e1c9888b0b9a243413d869a821f031c5ed8bed182e18fc03e8c37178e30e420389df0c824b542fd94748213036c5f68c2f018e2f6cb52865d16c6191c6958bc7266a2dfc61c897f1b322d8c0638bdb0cba33cc651933516fe00fc445836f17da191c5cc801d2a16030c31681e503c223e423240db81b603ae1c98d1e81b7195c03e88410b8a3db4691865701b61ccc7ce8b03078e377206dcd1f19560e5c1c68adf01fd031e0398f5b1815029e2fd966b006901ce03e8072814b00fc0874077920e209444280a519261c3c388861100ed02964838d3480df4904246403996fe2e64a388377049d00de3f996a8801f223c372800f006e00e408980a700fa421c2fd8cad00de04241cf8d1d233e222c06d809b0cfa031c3b682ef2e2215c434f8e83014a3a0c6248b4c818f0e7c445867d018e3a342b69377057a019a063d19f07c9029605280c7090e15a206dccad0bf64a14b868f572e22350426486e329d501be01c807d210e17ec05380370226223c656800f0dca0e4c037822d1bc61c4cb37406f801e01f401e806f0072421c2fd8035030e292c053803701b6044c57587bb0262026c43b95c70c6a2fca053c113014e03aa089d25d001d00e60078039073e332401c800f0dca01f4843803d23a6029c9d881131a82132caba97652ed23622089d3b1073e222c6ff86251dda044c2f985f52ed21a7c0c590a501022d32089c39f28d20d2c909876b25fd029e01b80a68073004c0078039075200dcba9831f1116171c01b888f0dca32b434d86c10be20bba01cc0190072) (ReplayFast.packedGroup 6 0x740948035176e2dbc0098b89121200f403189db21d62fa465f909e80270074001800d16de04a401a8bb707c6242401e8431111e036c03e96a516a60df40388be901560bd45f2846b13b634b4802801317cd036e00e8003001a036a00eca611302242401e88770cd236644848565003a19a45b885c519e6537a00ec129006a000c07c83e3121200f421881b3021e007417a8b872d4a35bc5a5846b134e276c0f78d2d19ba4e6207cc0150366242429a86690d722c0c2e396a50de603e48dd41b3802a04a408786690b8e48d435c94fd2cc5043e567838d0146000c447890902522b3c08793550211010e0f180428363242400188db007906be0988184835b1b1400a41ab826224b20a5c14b0029069e2e3801483433cfc00a418f96e22f346808bf8831706b421a846c830f00d45d74185807a30d20bec1550b5105de9f5836c82e70e2c189904d057a25920b7d26518c105b61168fe7088a395c69b8a87020239d407a4169920a0aa448288c682b716948ed414789f208620a2c38706260d920a0c449120a358c0d080a8827f0b8c0d1859701e503464929013087d00e64928039191e1b442db87f70eaa12144344039924a00e46fb8cf110c2400a01cc925007222bc0e68cf080d70a1413f80d101e614dc799806a82771f540aa413992220a2471f9425030904de48184550e062332078d1e701e104c600c8014825f13c4092cfd70c4d028e08b80a310f621c208bc0a31b5213443b890db03ca21c4051c2e509a25d943b881170a0a171409280a31d1e4a22092c12505ca171c0978047026219b4322413189a25d941d686031efa083a097c12505ca1344bb28771022e14143bd85c51b2613fc337860329323dda092c2e509a25d943b881170a0a1dec7e7886f1b2617a4097812501ae04547e98319079504964378d9305ca1344bb28771022e14143bd85e9025e04942f68fcf0b8a171c0a78047145e14ac0ba8f290262568c98a83ae82635c444178c50825f1344400885701ae2a0a092c70109a25d943b8822d0466377c282411f86c62cfa08cc4f11fae040407f84c5206212a208bc4d1029e08243b84111903a219a078c1b90e5902b626982e8815343c46f040a59c82237a04dc8951c822682046c65b09e23b446798fd701fe188a042c4d10cce16e402e852b041a011a02ec4d10cce16e47be8085150500e6a108aaa803b07d458b400d801a00744698247001a242401e801d11b614d43e8800c802711fc009401d803a00e4b56800c803b00e4078809b01522fe45dc8013015a026c01c801d001a242401e85d9111e17ec0528035011a37a403a81d700b902a6006890908d10236025838d121204440548677011904461898111054e08cc93840ad807200346f580390bb2004c1c682f306260a9a04dc03915020032046c1c501ee04ba01cc0130072003448f932d015a023400e85d90bf632f444380350cba1f441b7809b29ca01d4af68a6f146226fc08b8b9116ce2e1c25d878d0ec1045e2ec82952dcd00e6046801d001a242401e85d9111e00e400985fb16d2197407186f3210613dc0854039811a003448485d9111e00e2056d6a50019026e40e9255220a06241768ea319350236009800d121200f443b80ad0bb217ec00e96a50fa253940468cbd197e18a481b8b8b16aa2dc412b80c323aa12ac6d5408d8bb2223c00e847f195a17ec0068909007a02b45978c1d2d4a00d4a72809b13b602cc32e8d690de6420c679908f1d5a023407f868b040e500c34f95a50ba902ce43b8535171643ac5b840ad8bb2007423f800d111e2cec1618cad265a4cd43a187370d35026e2ec888f1a5a09d4975401d8bb200344848673003a32f499a809a803b0034105800d003a223c2ec800d121219cc05680b3022e00f48ba9335021d045e44785d9001a242433980ad016600f44ea810f11ae1c5a087cb69007902b667380ac80fb19cc4848ce720fa02b2006c07d0019032608c8c60814320e441d81af063203cc7da8a471fae02845d2862681170e34307407b8632016667f84f91fae4f14313400d80f6043c06486a9007a003492e88d90bb2047c68b8d6f0c6e045c02c86e51c12022c65185fb03de00d4a7394e50472051453a4117823e345c08780c90d5200f4006925d11b21764071973f024a29bc50785df1436045c74b8b90824b3cdca734059823e345c006807b021e0324354803d24ba23642ec83111b9618dc03f81012e7e392409284ab0bba283c537805929cd04963fd90db067a3ed44058a8c823f003403d810f01921aa401e925d10ee23642ec800f0a6a2e2c5b883c31b4e1a545378b552132283c4a890950ff643147aa407b801a17649968ec9032e01ec00940ef9bc603ba087c0710019033e3c685d08167176402c400d8bb2032401e88d9019e043c44780b3125a221484a800d0cf902ce44785d9019200f446c80cf021e02cc006c09b001a004a059c0c9019e003c1c9888b0c5202ca087c88f072e222c1168887125a1c4c70a836b10f613b406f80f70236192407940b38aca00f446c888f0bb21aa443b80b3179a38f45118a21141e34b42ee8c851ca503c64608012819f033c06488c10115033e064803d11b21aa42ec888f01e2043c5378a73141e289c68b80e1119e004c2fd8035165e177c08b8e3d1176033c21b80d31ef5033e68b85d9111e)))) (q (q (q (ReplayFast.packedGroup 6 0xd600186848033000c5f5401180062e5a007c00316c100360018c1e801704046e34007800604c49444005807e483a001c0150006001c6ff83270009001e002803b10f206bc00a800311824272001c00f000e000c00680c70009001e0028cdb0262003c005800d213e003c00384fd000a0044b9e80de80230044007800b001a2fa45c48131007a001c0028129006a2dbc3c9812301a62f92008d25d0009003e002925d000a00542e5800b0032003c2308f10801f003c141800524ba004203bcb2f035d01be037849080e3105c24b4013ace61822008c00519b60044007812910f22da40d74011800a0044009405b82de3d32008c131001e223c00384fd000a195c7c0805b025200d401e8f110022159421b8d1700e22d646078b7506ee2c1a038c03d001e04a401a800709fa001432b8f8100b63c4444780111a2e10dc00089f31bd215942d3807102462d6c32685c50cae001c01f822a80e3001c2d38129006a00045258a2109fa37a44478a9316922ddc91f8fcd102a22dc45c881312d6214c14982168023001432b8f81083d003e00280eb000a0044485803d0fa22944002800709fa1f4444c801111a6245c005890b007a0e4c44586290742003c4908049025200d40478b8b17f200042d38a4b239a1a945f8890d0ea22fdc30996508023272c0024007800a001c0088bcb00770034009ccdb001500460988007000a0e4c684800b001a18dc84f4007800e04c400880051ab600141ad8d19122e0382008c131007a00146ad81290146333456788d3122e0ea41cf8b68800f023c5e68d1f000a117c86640058022001c01d80050c6e038c006800b002a01e40858d3d09ee5a8c0808d108023001c0028637001a01ec0054005800e001401d8011002604a401a807100ee2e24a1f8bb707ba345c077863716a65cfc6b794bd16de2f2c04389dd13be26944df89f5149e368c12d40778262004c0038657000a210400380051a2e028402381090cae005401d812900f2267c9e7812d23e901c60028565000a396a003c13100ee427c03b8071000a00ec094800d001602ac1cc87170262001c11693351b0e022c0f8811b187e0dac2ca84fb04a60f2c90c801481174cd41168399000a0a3c276811b01ee581a003c03d000a00ec0088129006a076443b80b316e22f3404589df000e029a055c0770262001401d8013025200d401e851303b221dcb5e407180ee254400a8019007a4274006800b00f23d64003807080ef01dc050d3390d2e01241cb800505a501de002803b0022004c0948131007a063403b84ff074211a45c58b55179a2ee45b88bf9068a0eea045cb8b17722dc45fa96db21d501c6094803b007a0044038803480ef04c401e803b002204a401a8951022e01c62348b8b16aa2ee45b880fd17e900160988013031a00f4002800b001a00ec094803500e22e245db909f000210c468b89db054101c601e8071000a002c01d8011025200d427f80471ade01dc69186571a3e14a4050808b170a2d2c6c680150d4a0bea045c03b00e200f409480350022001400584ff00ee028432b8d23008e347c29485c5002600044ed96c7011605745df408b8002276c370808b1691028669185c50ff6025626594de81172d6c7158695002a1edc4f4807480ef21dc29a8b8b16e22d5400089db161501c601e80050016003401d887701de4cb45ef81970505018e3618014807701f443c81af071a00ec0318014807722c4045808f00e200145fc8bb90022004c09480352d3637fc03b8a4914ee0254b6180790076421c71440958022023c0388bb9011601dc525969b002637fc8628bdf000a2dc41bc8bcd071a2fd425d87a080ef00145b8969b06f22f340948dff17f20bd40c78ec5101600ec3db96c30f5e36a464380771d4a41dc6b3904c811701c409483a308c623fc6cb8015167636a2038c08f0022004c09480350016003404a808b179a2f7c5dc800f1bfe01c447983e316aa2fe432683d7144228ac69689490e72433c5fa82c116e1022e03880131a96022c49640959d6e002c006808f00262f7c6668071035501de6f183132d360e94094896315ce0354065894d094e216cb4e841b1d49018e6678da88023004c04a80b1015604140088013171e2dd45de8063182604a401a8077007a43ac4ee89db137e000484497390016303c090807b8cfe005203bc0c9014201ec4684011871a0042031c129006a004c5de8005001600345f1806300ee00f4218818d00e22e3c0008a7b01b622fc3728e09269e2eac65540db800a002c0068be30b8a202c14b4011802604c401e8a510252004c5de80ab01622dd408280111df62f4468f8be3119e00340058005182630e44e0973905e60c4c80e40118026303c0948035177a04c401e8431031a02ac0588b7506fa00445c783dd03f64d6417a8c13000a002c68f800d17c500460098011182602ac0828eb7181e04c401e80b116ea2ef41898f4b0a3a2c3c6088feb1b523f5c2e78e4f058a321c7f39271198220b47ee40b181de018a055c1310026044c5ac407d91820052031c013012900767b280148027000c447800d002606c41fe8a61176d004e001800d1212007400980631712339c32e909e80c7004c001800d003a2edc03184cf16a5018e0018129006a242401e806313b60f8c218810506e611ac1739335016239a2009c003001a) (ReplayFast.packedGroup 6 0x63605192850319092e05081b5014e004408b83731e4216bc72f86ef0dda10cc05f8266842304146c980d2831b1dbc4bc818c83830fbc1f8805282e7018c45640c984720322057c1e10406031c05740ad815a05ca0cfc3a11e6d0636108837e826b22a4114921a80a7014c52187dc819718a40b780d32416032a07cc52d0481032611480668177102c9928d512d220d241a68389190d008e0e081090046061c039c1c91e6d01362ec80ab02de18fc89a803c80471d6c05d808b0382061412881290f8a1f0c05587b700461b940e586ef0dda07240bf8011049601345188a0f137e0a3a026c0110392022c05389cf147a01341db827307ce01ca026c01103920ec42ec80ab0116029c136826f033e08140aa8153018a0f9c07c8133026a08fc04d804d0452125403385492c6e161427c9421031a032489d4273877a1e94099852d013505fe18982648047022c3ad812904a2070405d8023002205f603e81088047061401182730212202c3e287c30f7202ac3db827502fa0a0c48d827d016207ec0bf8a2d21ea35f401e417f92960edc71383db001e22bc352825882fb206440b880b014e26ec4e1894b144e0edc1de88b307b60f741f380a102aa246c13e819f115e02c40bf86a50e56033c0be4273804606143db810904ea07240c282730d4a0a045168a0b13760a3e141828901d22ea489a80b121ea00f2144c75b0bb2003c0b780c30bc2389c0968c4101610a0653b894b117e0edc469864e84e702ac12c800f21de282c53b894b117e234c13942758f6e092e21880a11236088645488a70452323a011c185004610c4050891b076609bc13680ab0f6e0424074822127ee0962110c431014217643e287b90156029c3db800f02de030cbae89c113860a0469f8cf9040a178413a899d136e1d74058822105f20ddc125402384de1e643e287c301561edc084802307b60f74050891b01d222bc352828104b2003c7138ef501620dbc184833884b32ea405880cf010a00f2011c1090762029c12c813301f2273c51889bf0506117c07481c922ae0ca4bae832f02f6003c05e89c9226a008c1c2803d0f1a1d9212cc109030a096414180e906525d74197836f001e02dc00f80fb092a2a1c1b482331fae02d2141c0ab014a028489e9089001e2ea40584259815626ec53b88bf11a6029414086a5115e07246478015047e163c2af82271d7a09640794281938633e487781c9001e2ea489a80b1019e00f2074c1ef03f603a4058427d92364cca13dc377001d09d648d8d7b0452229a139d329076d09960e580f7839221c205dc75b0252094400c8cb30eb604a400c81c104a21edc12b818500c622b40d3875b01ee05d4131819d0bf2099411f8e830176096a138c98301f102ee32c8627232613dc05d42658b1e099475e86f701e618448cc4265844e0422131c241290600520ced0571f2a53dc11f40f7830a02840c3843100c622b41ed81a70c0217f41318241002a04cc0ce8ebd02121964308800f01ee0d741be80b084c7415c2b091f5292208fcad6907902d63e7a12fc66f1ab9096e43b803a84af4ed408440c98022036c6c380b080b30c6441c80c900b1094604580770f720032081d2f903d902be08180af06d1076604587bb00ed02162788ed106a9017602e81d91002364a02ec08500ba1fd48b24249905616d2123c2330e01051e1168146835323940d4418b91b6062a08fc359023d04de229813683c71bec0f1424380c25dba00ac6a10029090634d8014847f1a7400a423da93a005206ec0dd002908ee360801484731b2400a42318d22005209ec13d0029050e0a180148293052400a422b8a720052114c6c70029089e384801484471be400a421b8dea005210cc6f30029085635f8014841f1af400a420b8d760052100c6b9002907e62a1801483ef1c1400a41f58a8a00520f8c53d002907a676980148393173400a402da3d600b20d4c80d15ed048e3c3812281531124054418b86e606a20adc8e70315047e1af811e81b323bc0ad401f803e03620d1c1a303910086010825e8047008c128400b863a002a083c31b020d078e2e281f683b319bc4eb409f85c2027a035c28700d5075e36a82de8083126402041d392060dd20e8c901077d06560ca8476808b3af46c3402f808a00ba09fc69f002904761c1801481eb08b4662836b150e13dc07a813f0c4d026e3518014805f08b443d8e1f005e4dec7ed409181f604747eb8def08961d3c114809101360b6c1718a8709461ed204dc0fb072a0da2001c0030135029600180a4839b000c37341cb80060ab20e2c003074d07060018e40836f000c15c41b380061a0a0d8c003113d0136001804c8357000c470419780061a020c7c0032d0106360018c7881cb000c072416f800613820aec003278d03b600180ec825b000c2b94129800641fa090c0032a19046e00195b2822f000caab4113800650f2087c00311bd042e00183808213000c94440fd8006414a07cc003280d03de00193f881df000c14040eb80063e12071c00328c503860018e70812f000c04b40df80063d4a06dc00324190356001904281a7000c82340cb8006315a063c003075d02ce00189288163000c5be40ab80063052053c003157102860018bc4811f000c497408b8006309a043c003124d01ee001892a80f3000c619403d80062f6201dc00317f5)) (q (ReplayFast.packedGroup 6 0x1e402980430046076c80e82331dae0d9441e82dd00c9015eba2836680a7001c01081d900f2010c12883cb00a61e049e28ed72332362a029c7b709ee2a1c3bd808910e1010e18c9342806f052c11f400780ae04a40608043040e07a406087b7004200dc06582230f6e008401b800700ae04a406080cb01021db47ca824080871edc010803700ae04a406080cb0102017403f804300a61db47ca8007017a3b44111813f027a421411e40bd81023e543bb849d150e034422880bd07a90346111813f027a3a0c0cd836c80a7032c03f80811b0e0c2c43288670b7216dc3a4876d00a60ccc31640cb9d7a361c75480f30b62419c43340c180ae337409440bd83320db202ec05702521edc3b78057025200dc01087b7056e017406080bd0ed9030601b805702520adc03f8043018236a410481e88183020421084290636032a02ec05d011a372c18886ff01821db2065c11b07b1030608080c109aa0ccc69940c1a46240bc264811b0e2a352205ecebd1b0e1de47548245278213d433d405d80ba3c9423c40a581b6251401e809f811a042202bc7b7000e2a6c01040078042015c10c800680af06bc12d802100ae083c0944061802e13dc7eb84a880af015c107802080af015c01087b700c200e2032c31702ce031a030c06500c2386c18881010c5a189c3a187410cb613dc4368e0b05621dd202bc2010041014e63b876c806f00dc00c802104021edc01080a5006e00640298021124a1d543a985b10ca6015a01bc053004224942ec8037013e02f43aa85b70b621114247848d060e0c041c8806701e6065c080813d034902f63db8021014b071c668409f806e008449287b7013e334422281c7091e0c1c01cc20b042a019a01bc0390042106409487b7006d00e605285d900a6008449287b7007202341888447038e040451487551a2a3ed470485b70516495a01cc05300421edc09480d1038e073c0ca8ebd0071029602980570492042204fc0210b6224943db882710c500de0bc876f006e5a4a02bc44500a6376408440538f6e00841118cd0809b16c410d8754804b0f4c437823e804724741104021835e008c00687b70042004402682790049013601083130021009680e80ca804322c4010818700e60422010c8b10f6e008406080a480430c9409a8023001a009400c88b10156022c05387b70212059401086a50d52157435580790392014c45688a7107e3db4a6f808f191e132402b4021916204d401281090392008c006808b0f6e00843b6809f10e100864588109039200340b280b1003202ac053883f0622013408082271c12188431381b1150e198c26f8e7d007a028406d843107ba44ec06280bd02e6014c7d686dd287229cc010879b095a126a0b9c00d0f6e153426a876c82cb0c94148829f05461f2415287bf00f201dc8d583110426141408081e5048e3ed40c0836f08564d64050409f821221bc543849d06465dc43be809f01020d849f5415fa03a21c4768861b1f6904d6011800d11621edc09a81d900f21db40af808f0b31057e4588023001a077c084415983d209020abc22d19ad04d645881350212054e389822d0622040469b413580461edc0128d87001a4a140088019104e029405088b1015604d40c3811b1452042209ac431227a21dc0078ba90075041609a91e48183234c11080fc816b050c0334025804600343db8025018201e40ec876f116202d40f281e1021213b40c08e18816b22c40848f250eda0c4411e814f062203fc543807f016a17d408e8620819722c408440c1804a1edc060840502e503060128023001a1edc03181a7115a323c269860104c608aca6f40ad82120e4478290e702ae187204cc5c521c1009604c800f004a01e4011800d11621edc056893f011e25e490d876d115a17aca2640ad80c602b445887b7114e22b40478fbf235606f4165825a8133009403c8023001a22c43db8099002217dc997808f12f256b204cc0990342061a04cc08b0046003401280790132030403b80a1015602943db86e108620f7443b89db13b200ec4c18a770b8a0edc4bc87990eda372c45f84cb0a920712060c0a1015622c441f808f127e061c37089e1144e3da4051803c8133009403c88b10f6e1a9404c808f114d02660508023004a026400883730aba02ac0da8079014a003405387b7107e0704060805305464d5c9de40c181421a940558159115a03044bc921a818300440c386e1086209c44ed40998aba01e405088b1001a02ac3db86cb030e10c4997808f04ce02640ac816527dd026641f80a701320a940294099814210c400680a7107e099c0298ac505324c12012c023001a22c4055808b014e1edc44781d90f921f1c03d80250d4a22443578151013203040c680108183041406580a10156069c052837302a602dc30084d1007a03040da89c31ad6289c4ed916b031640cc219818282a702841b980ab065635ac4ed8abb1e6e061a04cc00d001e364c458888f00f625e43b7876d2d6a132c158837f00ce095406b82cb256d009604587c70f92076405280a1004600342ec80ab014e1edc108824b0022045c7d68a6f137e009405889790ede10443b681ef0406054c265832f013246dc0af402581b6009436e424b9162223c03d818c842322c4447807b01161f1c3e481d9014a008c00680ab0f6e08440c6824a84cf02841be83370161) (ReplayFast.packedGroup 6 0x13652a894900b201340c340599c5243ac02c4053804a0154004808b0592005c00c807701560284087800d2d6e00f40298a7f149e5cac048c0b1011331040844053801201dc00b80190116009408780ab00aa0b2400696b7007a028443b803b00a6061c2188e29039244d4007913d00b305fc008405380120094055807700aa022c43b803b021e0b2400b8019001a5adc01e83b10636310402c805304ca22fa026d1e5020a08e469d4025811200240c38009004a246410796cd001a0284531801107ba005c00c804d014a02c2044cf2b004901361078919114e013442b8d86809b246410788ab114e33c40b8804d0eaa088c6364025813e009203ec4f11da24072017c0a106e6036c007802f0161016638b80090142022c00681a90161014e00b842b062a02ea012c02500a6005c02c96c280a700240c280a1004a0424029842b086202240c34053821200240068017003202840128053030e01f40488010816b061c00883dd0e8e02c2048c3dd041e072410c823f02664ffc4e789bf211248f40588091001d01f60848025041e0724063821900fa410411f81f501ba2532029c02500a60422041c86f01062a1a03ec20f00fa031a029c21900a5022618d900f155608640e480c7047e07c405a4053841e02246708052811320cc41880f3029204fc0f887a7249901fe4a6808880a7083c02981f103ea486c0338037028633ea03ec1f12b59014e64f805280b31f9c03f820f00b202f40f8921a804b0094004808a804b015401280cd0aca06ac406810900120284003803d030e040c05887931d8e29544a490eb00fa0042081cd8714520b8c0ab40cd802e063c2b28009000e061400c8109025a00341648761145a28e40669322804b0424012810281334074514823301323ed2081c009030a005c00c80770116001c084818f025a00343b08a2d14721cc4066c52d018f086410781c90481009610c820f0392009411f83c102864a0a012c6d3041e072401288ad047e0f1443840bb96be02ea04cc36501f6031a012cd3b1142050c012403783d200da00bc1310132005c0d58719021d02660988017021e06ac54f8017021e06ac67886cd002e234c0bd8c46802f04c408180170132045470780cd011d045608181090012061400b80ab02960044050809900c605940668659011e003c45583730235040e04c80d78146067a066c7f11e4a46ac4bc80a300c6069c45688c5056e05ec0b5812910b2207411f921105da1dfa04cc131013102be17f8fae8133069c04c81090caa02bc031816510e22a1c0fa8124815f069c00b80af0132042400b86550296018c06691e102ce17f2066c66f04be17f490d80d70299032e0a183d2815f018c20680af011d02660d3805504ae04240a580170bb2223c03180cb0dca02640698009001e029c0508011001a061c0558373036a0f7437089dd13c226fc5138e79065207f4066409980c60b2c0af8098819b1ca48cd811e8197060411f82410cb2464c8fa81b2815f1f84456921b013b07c400a809581960524816405f813a25340ba8972802f052c36680cd03a24d2409b8d0700be074c48187ab02b23efc033880302ea05c404a80170cce13441d64017829e005c4378fbf151e19ac057906d0466040a04ac0950c01033608481790d9a194c2e285f918861274543862d025603cc19f80cd045e2adc08a41798212052c0bc402f872a00ba0acc5c50ca61bf40ac4181834e47dc1204167a326059a04ecfd5013905ee0d3817502d6059c3004179834e1b3419f8219232608fa0b2c1a702ca17f20b9cff707bd059e00a9057047d0536455814d115905960d38263033a17e20afd1f504c5046e0c383db00ee0b242188ac513b627644c18a77023638a20acc6211cfe187a0a6ccf1011d052e00481310626052c732803a829721dc0c2413d8eda5c942698df920e104d61d981868253019c6fc85fd02ea22b208dc063034e0f6c38d88b10dca1ba4120823f023604cc0478415191e1584300919301320ee45d141258986506a08fc6b702f6286208dc8a711560aec120823f191a58a2068c1f90481032e0a180cb1d3a052a065c1f50f59030613f9467189e08c4aa340bda94a4bf407981e90446090203fc1f904864bf403f4093902a0532044c7ad03e2019a041c1f5002902060338143047d01fe01c81e900cb07e410d824080bb07c41204023826203ba010c1310215001e3db8021000e09440ec80790046006495186cd115a01740f185c500ca01fa02ec0a3010202c404b84ed00b902064568237034e01fea6f8da91eda441c3ab40659b0e0f2c514405d987e4f043b64059841e22b2011c13100460422029c20f02b1008e01184f9187e008401184f90df6014c32d81c90c3d014e0588021000e09440ec8079004613e437d85d90f6e00f4029820f00b212ac02e801100fe039c07d800f007e019406180e5012501fe37d805680cb0df41bb80a121a2004202ec31302bd016601e80b10bb21edc3b981ef00ae039c07d800f007e039402c80110626082480e405986ee030c8b040579f6a0492029c0070042008c27c808300b2335c768811f1b15008e029802309ee2a1c0af4043a9f6015a011c0070042076403c8043030a01dc3db8c3f0162008c050805d10de0c4c18d844b0022061c00790eb07ba385c4ee405d8f6e0084003825103b2))) (q (q (ReplayFast.packedGroup 6 0x4c4008800b01fa01e405586a9001a007c16b8a6f141e26fc08482590511004e0098049045a01142238540804f0fec35980c51cbd00760a18df30129005e09880170212197c07d801c803f20743bc925509d608cc54381e910e1007610c81c90c41005e0988109001200640078017260200f4008800d1d92007a00bc009000e002400780190022042400e837306ee028400b80b0803b002c046803d0022030c006801d01be005c00fc02b01610076005807900e6057200bc92506120e3c023804480270c24710400b801604c40be400b8012007403b80130162029c00b8011004e1d6c00f85d902d204240c280ad0146027c2e2800f01a600f405580ef00163cdc1bb87930b4e00fc003808b0592061c424806d149a292c4df8a3b1cf2434c3ce80410aa2105a00fc0090032009c008801d00ee004c0588017026204240c2803526f203ec0c38057015603bc005800701160b2402d803d0c7e18d45268a4b14a6283c51d8a270f3a1e7c296826f04d603dc0e48a87092a13dc030862709561b942f08053003d00d600480190022003c061801301620ddc013801d00ee04240c28059015605bc00580070116016c01a803d0f26169c31a803f149a25f44fa810d0a16072407395ca80b7042400e8d7d09e25dc47688597023204ba02cc09f004f0024013800f003a004c00b8059120a04e402d92650722112405481c300dd01660048027001e0034008801d00ee004c0588017021206141c880fb00b202ac077800b01160b24157803d06aa3694119886f06d101660048027001e042402bc013002e014690b80850095009e004802700320044006801301620ddc09881090b8a06140fd801d039a01dc02880ab01de002c164800701160abc50689bd007a28b451b8f49147227143728f370f3e0ca409a88be80a3007400b813900be0422013c0090022004c058800d003a07347168007004e0074098800b021100c63c68439007900964db920e8027005c0098109027201aa00ec017123600c2009c01d0026005c02d816d020500760a9801680270024006801700ee00940558057003a0614077805102da310416481ef000e063c009803c80af016c00b40258012003400b816d1882017c5d48025000e063c01e8019001e05840084047838e111c248403184421fe467880c91be1009600b891d037d007600581030012061400582c9011603bc0558077001a007400c96b7188200f200ec009001a002c11b818501160b2400380ef015601dc00b85c5012e0e3c6208ba9003603d401e818f0092004c30481ef149a292c12e8a3114760c0c17e87610f3a0a34255852d00c22a1c0f680fe8017002400b888f003a1d6c05e8063004a0e440058120804b007403187e70392537c27b81f5014a5294262811d004900760608009002200c40048019016200340fd81cd0c0a02ac00b801d072203ec9bc800b007a04b4025863f019e43d43528a35039233e44a985e122ee02dc0c8808280170d540058058803b002400c81fb0f2e03bc0c280ab00ee029c007816f1c5a030c1bb87231dea43e43e687cf003a27044dd89c3138a1aac1028151030e31ec5278a7719f2289c4f789fd0eca12d42608531008e1bbc376871d216e07fa023c047117e07ac2cf8582808f211476f80928063030407780090022005c2e28031008e21c4a6f84f70196031c3be89530dca0d8402b40cb89ee19540eb829b0b7e4112063c0b1001e0ddc00681fb039a02ac03b803d01a6169c01f877d043a093c4d189a91aca35ac5138765065a127c39340c182da005a035c017071e3d3402d822d0281009e013801680c7018c00b806b2322323c26981f11af102f600b8405087a3fbc83140bb818207e4121406b8fce04f400b400b8016148a00ec017080a10f4536831b1fde403c7a0828500d605240a181e901e6253403387ad0b2e007205ac1c9023a034411f814901e502960e481f509ee12a204fca89002d017e32985c50c5a0cfc3668017076a078c22280f3046a051443f805f03ae331c21f8fd5248d017e00b81e3088a194c2e2862d01e608d443f81450d9a17e419f891d00be229a047c1e30ca617147a4837a802f04c400b40559d9202c200bc017009b013408440538d4e1552026c1c901ee0c445438227020234ca01dc0b1188203b2012c0350c3d0076114805c802f009401d808f14ca014c53e89bf0012007400680170032009401d808f0212013400880a100aa061c218828280a7002401d805300ee0284012808f00aa027c71480a4813f007401d8009001a0094050808f021e005c04f802500120154050803b011e10c4052c04d030d027e05581cb039200640268011030e44f40078ba9226a02d401e40538012003400e8053002201fe05080db06e602c40078ba90211014e02a8009002222dc01d800900ee0154409880b0142014c2158431030e0c6c670807f081e032a029c053021101662788ed706a9014e00b8009003201dc01280ab0142029c01d808f021e01340e48187227a0a0c00789bf226a093401e404d857e08e4114921b1fa1007601d8025011e007201dc02500aa0024164800700ee02ac050810f00a600ec53f8a4f0212040c05882f500b100ee029802500aa0024164800700ee02ac050808f021e21dc01d810301620bd402680599a02213c01e859b010a01f40238525150d) (ReplayFast.packedGroup 6 0x2d401b8cd9040e41b2002c0130272042400980050012006c01881df0015006e0128009030a0014009836f0022005c32985c503c618b4222804301e60c6c11a818710fe00b2009c131021200240c2801301560094011800500ee004400e845f03be02c40148377010a4de4056803d030e00642d3863f0f2600042bd86a91442292c53791cd0e5e42dc50786ef0dda54440ea4013826204240048185003a009403b800d0f96005c0558023000a00442e28013007a063c2d380ad005202c400d816d030e0b2495f4013800a00246209135001700a4058400582620024008801d004a061402b80050212002c0ef80310162003c013802b0032030c00981d901160b2472e83db087a0c6c007801d011a072410c803d01ca008423a803f12f6052408680e702ed009e00480050212002c018800f03be02c438d802500ae01dc00880a7003a117c0c3800112f600cc00c8027018607cc0ae86b10fa602340aa803d01ca263401f81bb009d00ce0028109001600c4019400b8212001401280570012061403b8011003a005c00680ad0ca617140f187cb0c5a1114079802d030e006c05881cd03f628341f08a2d18f60f6c51c8a7111261a940058269050a4c74045402d846a003403b801d024607740588a6f02da01a41c782fd228a28c4045818f2c9900ae0e482010ca600cc1e7802a803f072410c8039005a0202002c02500ae002403b8011003a02ac00280450212077c01a818726f2003c06b8019003e10ba01ac10903be02ac00e800107d2288401a80190d5210bc0f9800f016e0e4407d8085007a012c2d3863f2016049a01ac01d0002292c51089f30212077c058875b0156061405385d9015a028c00780d3007a00ec2d38793007e0bc485b803501b201c201ac8b71026085a019c219004a080404792a48063077c0284013887a0c6c009803904163bbc05d40138432072411f8143016a00b40328012805b072402e402b9c0a0b2a014d59304f60042012c131009900866968a3b11261e7435280f88027499c0338277020d002e1ea91932549001e0988005801202ac008800d003a029c00b818500a600140508117000e01dc3e58a79044a29bc5398a75016226fc513894902b6042472e83291752171405b81fd001e06d481980bf117610cc0dc80f120ba18a435285fc800f001401a8009003a045c0508053030a02ac008800d002e002c0848013000e31545378a75137e252456d80b11752003c55d8187087200a2009d2550062025a005c109107e001401a8009003a045c050805301560044006800b13b6004c11b8ec91752001c045800f18aa397459181b5017229bc05f82f7146200b44db40138142003400e80b100422912005c00d1a5a002c04580a1003a4c0400987b7148a0152009c81d005500160848005002600560e68c41031d004e004801d001a001403b87cb008a014c05580110026061c00a80b103f60f8400fc3db087a0c6c9bc847507a23fa4019848e802b003405580530026006c0c34013803a01dc3e5818500024b3452580b102da3104164860900790016004800d002e00140098031016100160298009030a02ac008800d003a029c00b8015000e022c591801f01d24e1c1f08a3718f60fec4d58a7103ce058c4dc8439007a20fc22f800900264de40588005001d007e02980090022003400e818707d2009200ac017002a0024006930100a6004400e818707d2007c012c0e907c1007e004801d0022061c00089a3007a005c006883f08be014c05587d7003e02c40fd80ad001e0104012401f8612007a005c00b036d0166005811280af002c0854053801603f2023c00b016501160058086806b002c03d401d801601e200ac5c5002a007462781f70069010600580790022061c1f480a70076010444a815d07c229bc05c81fd146200b2020c7d7027500ee1f486af017e397a00ac03b003a499caa383d304fe0c8403381f5035a005201dc23b0fc6027201ac1f9013500be1008602804b00fc012402b90c63b3c3d64029845a00a475e8147015e03ca014c31b02920404113845103260692010c7b700ea20743d7818910ca0b44185401f8f6e01d4088881d1c2242e43bc401380d2004a00bc131001600240068079002e01dc00f80190156155c01e802101120732010c00b001201e40068011002e01dc3e5801f01c2006405586a90056224a00fc00b001201e400b801f021604e4075401f804200240088017003e07340c7822d005e21ec620821f0211007e01081310016007c014402b94de28c40154029801600240068079002e01dc3e58011014200bc53c80ed29e500860058017004204c400b800900ee00a40c780d5012100a60058009001a01e400b80770f96006400880350142045c53c83e114de28c44df876100520caa01ac00b003f00240068011002e01dc00f8a6f146201e43e5802b801a0424506803b0ec1007e0c2800b00f21f2c0ee8895030e0f6c21e831b0056007c1e88a2d011609a451c931c8057002c03c801b003e02c4ad0808a803f3cdc0f48fef050e05ccabd4017803e04c400580090142005c05580790022006407186a91ebe29bc507802b007a03b431f85dc8057002c05080ab00f200649d9800f010a042200fc0170012006400f80ed001a002c055803d0c7e01e43548011002602c40fd878d1f0d007e00480170032)) (q (ReplayFast.packedGroup 3 0xbd400081870006276c99d842b00190006012800900ee00140508011003a000458b400b804a0014458804700120284008801d045a2ea46c38c3f1452040c0058c41001e148c2158253030e01240cd800113b62a5c99d80ab05ce068c130860d041a00e411f400d800a0c6c04c40038636001400480a10022007401280591a5a004c7af801900061aa40554007804a002403b801d000a045c050801100b2005c003800d0ca61f2c53c8e5d14de02dc5188761095600ba005cd87187e3f1c5144003803a001408b80a10022009402c80031ebe076435282190392002c0fa82408027004400e8001276a061a005c219003e) (q (ReplayFast.packedGroup 1 0x1fc00481af116204240048025000601dc003800b01621e4c000803d030e0c6c03e4007804a0052001c025001201dc00e800501420044003800b0162) (ReplayFast.packedGroup 0 0x4c408481c91b5204c40048011000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455908 : (runProg 6 (evenMask 217) (s2455908,get4 s2455908 0) p2455908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h45 h58 h59 h91 h113 h115 h116 h122 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2455908 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2801,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z3670,Z873,Z873⟩,⟨Z1509,(R Z4132 u45 45),Z1509,Z1509⟩,(R Z2168 u122 122)⟩,⟨⟨(R u71 Z312 71),(R Z3078 u58 58),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z3885,Z1041,Z1041⟩,Z1624,Z2273⟩,⟨⟨(R u91 Z519 91),Z3292,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1198,Z3975,Z1198,Z1198⟩,Z1812,Z2416⟩,⟨⟨(R u7 Z691 7),Z3437,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1394,Z4047,Z1394,Z1394⟩,(R u7 Z1978 7),(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2835,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z924 u27 27) u51 51),Z3759,(R (R Z924 u27 27) u51 51),(R (R Z924 u27 27) u51 51)⟩,⟨Z1529,Z4151,Z1529,Z1529⟩,(R Z2219 u123 123)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3199,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1074 6),Z3916,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1675 65),(R Z2327 u125 125)⟩,⟨⟨Z567,Z3308,Z567,Z567⟩,⟨(R u121 Z1260 121),Z3993,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1846 u116 116),Z2442⟩,⟨⟨(R u71 Z730 71),Z3505,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1415,Z4079,Z1415,Z1415⟩,Z2022,(R Z2723 u49 49)⟩⟩,⟨⟨⟨Z163,Z2860,Z163,Z163⟩,⟨Z963,Z3816,Z963,Z963⟩,Z1563,Z2235⟩,⟨⟨Z434,Z3245,Z434,Z434⟩,⟨(R u7 Z1116 7),Z3937,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1718,Z2360⟩,⟨⟨Z613,Z3331,Z613,Z613⟩,⟨Z1309,Z4011,Z1309,Z1309⟩,Z1890,Z2472⟩,⟨⟨Z769,Z3568,Z769,Z769⟩,⟨Z1457,Z4097,Z1457,Z1457⟩,Z2062,Z2758⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2901,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1000 u116 116),Z3863,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1589,Z2257⟩,⟨⟨Z471,Z3271,Z471,Z471⟩,⟨(R u71 Z1155 71),Z3957,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1748,Z2380⟩,⟨⟨(R u6 Z650 6),Z3385,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1362 91),Z4029,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u70 Z1938 70),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u65 Z821 65),Z3618,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1484,(R Z4114 u45 45),Z1484,Z1484⟩,(R (R Z2141 u41 41) u58 58),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2805,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3696,Z880,Z880⟩,⟨Z1513,(R Z4137 u45 45),Z1513,Z1513⟩,(R u59 Z2190 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3101 u122 122) u123 123),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z3898,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1634,Z2304⟩,⟨⟨Z549,Z3296,Z549,Z549⟩,⟨Z1207,Z3979,Z1207,Z1207⟩,Z1823,Z2421⟩,⟨⟨(R u7 Z701 7),Z3445,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u91 Z1403 91),Z4052,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u71 Z1993 71),Z2661⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u115 Z2839 115),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z929 91),Z3763,(R u91 Z929 91),(R u91 Z929 91)⟩,⟨Z1533,Z4160,Z1533,Z1533⟩,Z2223⟩,⟨⟨(R u65 Z403 65),(R (R Z3206 u122 122) u125 125),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1086 70),(R Z3921 u45 45),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1687 u113 113),Z2341⟩,⟨⟨Z575,Z3312,Z575,Z575⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z3997 u45 45),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R Z1850 u116 116),Z2458⟩,⟨⟨Z745,Z3514,Z745,Z745⟩,⟨Z1419,Z4083,Z1419,Z1419⟩,Z2034,Z2730⟩⟩,⟨⟨⟨Z189,Z2880,Z189,Z189⟩,⟨Z972,Z3826,Z972,Z972⟩,(R u91 Z1567 91),Z2239⟩,⟨⟨Z446,(R (R Z3258 u123 123) u125 125),Z446,Z446⟩,⟨(R u7 Z1126 7),Z3943,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1725,Z2365⟩,⟨⟨Z622,Z3339,Z622,Z622⟩,⟨(R Z1318 u122 122),Z4015,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1901 u69 69),Z2478⟩,⟨⟨Z777,Z3585,Z777,Z777⟩,⟨Z1465,Z4101,Z1465,Z1465⟩,(R u121 Z2098 121),Z2762⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2909,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z3873,Z1004,Z1004⟩,Z1608,Z2261⟩,⟨⟨Z478,Z3275,Z478,Z478⟩,⟨Z1168,(R Z3961 u45 45),Z1168,Z1168⟩,Z1773,Z2388⟩,⟨⟨(R u70 Z664 70),Z3403,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4034,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u70 Z1946 70),(R Z2567 u58 58)⟩,⟨⟨(R u65 Z832 65),Z3632,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1488,Z4119,Z1488,Z1488⟩,Z2147,Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2810,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z3712,Z889,Z889⟩,⟨Z1518,Z4142,Z1518,Z1518⟩,Z2201⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3178,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z3904,Z1057,Z1057⟩,Z1638,Z2311⟩,⟨⟨Z553,Z3300,Z553,Z553⟩,⟨Z1214,Z3983,Z1214,Z1214⟩,Z1827,Z2427⟩,⟨⟨(R u71 Z714 71),Z3472,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u91 Z1407 91),Z4056,(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u71 Z2000 71),Z2665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u115 Z2844 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u115 Z937 115),Z3778,(R u115 Z937 115),(R u115 Z937 115)⟩,⟨Z1538,Z4164,Z1538,Z1538⟩,Z2227⟩,⟨⟨(R u65 Z411 65),Z3211,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),Z3926,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1698,Z2346⟩,⟨⟨Z579,Z3316,Z579,Z579⟩,⟨(R Z1295 u58 58),Z4001,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R (R Z1877 u5 5) u45 45),Z2462⟩,⟨⟨Z752,Z3524,Z752,Z752⟩,⟨Z1428,Z4088,Z1428,Z1428⟩,Z2045,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2884,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z976,Z3830,Z976,Z976⟩,(R u91 Z1572 91),Z2243⟩,⟨⟨Z454,(R (R Z3263 u123 123) u125 125),Z454,Z454⟩,⟨(R u71 Z1139 71),Z3947,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1733,Z2369⟩,⟨⟨(R Z630 u69 69),Z3372,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u91 Z1349 91),Z4020,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u6 Z1912 6),Z2483⟩,⟨⟨Z786,Z3596,Z786,Z786⟩,⟨(R Z1476 u125 125),Z4105,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2106 121),Z2767⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1025 u5 5),Z3877,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1612,Z2265⟩,⟨⟨(R Z500 u27 27),Z3279,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1176,Z3965,Z1176,Z1176⟩,(R u115 Z1780 115),(R Z2408 u45 45)⟩,⟨⟨(R u70 Z673 70),Z3417,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1386,Z4038,Z1386,Z1386⟩,(R u70 Z1951 70),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z847,Z3651,Z847,Z847⟩,⟨Z1493,(R Z4123 u45 45),Z1493,Z1493⟩,Z2154,Z2790⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2821,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,Z3746,Z896,Z896⟩,⟨Z1523,Z4146,Z1523,Z1523⟩,Z2209⟩,⟨⟨Z368,(R Z3182 u61 61),Z368,Z368⟩,⟨(R u6 Z1067 6),Z3911,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1647 1),Z2320⟩,⟨⟨Z560,Z3304,Z560,Z560⟩,⟨(R u121 Z1252 121),Z3989,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1834,Z2434⟩,⟨⟨(R u71 Z723 71),Z3495,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u91 Z1411 91),Z4061,(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2005,Z2704⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u115 Z2849 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z3801,Z952,Z952⟩,Z1550,Z2231⟩,⟨⟨Z424,(R u59 Z3229 59),Z424,Z424⟩,⟨(R u70 Z1102 70),Z3933,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1705,Z2356⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3320,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1301,Z4007,Z1301,Z1301⟩,Z1883,Z2468⟩,⟨⟨Z761,Z3550,Z761,Z761⟩,⟨(R (R Z1451 u25 25) u61 61),Z4092,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2054,Z2754⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2893,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z988,Z3859,Z988,Z988⟩,(R u91 Z1578 91),Z2253⟩,⟨⟨Z463,Z3267,Z463,Z463⟩,⟨(R u71 Z1148 71),Z3953,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1743,Z2376⟩,⟨⟨(R u6 Z642 6),Z3378,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u91 Z1354 91),Z4024,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u6 Z1923 6),Z2487⟩,⟨⟨Z792,Z3614,Z792,Z792⟩,⟨(R Z1480 u125 125),Z4110,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2117,Z2776⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3052,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z3881,Z1034,Z1034⟩,Z1617,Z2269⟩,⟨⟨Z507,Z3283,Z507,Z507⟩,⟨Z1187,Z3971,Z1187,Z1187⟩,(R u115 Z1789 115),Z2412⟩,⟨⟨(R u70 Z679 70),Z3427,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1390,Z4043,Z1390,Z1390⟩,(R u7 Z1965 7),(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123)⟩,⟨⟨Z858,Z3658,Z858,Z858⟩,⟨Z1499,Z4128,Z1499,Z1499⟩,(R Z2164 u122 122),Z2794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2802,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,Z3683,Z875,Z875⟩,⟨Z1510,(R Z4133 u45 45),Z1510,Z1510⟩,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z313 71),Z3097,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z3886,Z1043,Z1043⟩,Z1626,Z2274⟩,⟨⟨Z522,Z3293,Z522,Z522⟩,⟨Z1200,Z3976,Z1200,Z1200⟩,Z1817,Z2418⟩,⟨⟨(R u7 Z695 7),Z3439,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1395,Z4049,Z1395,Z1395⟩,Z1979,Z2658⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2836,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z925,Z3760,Z925,Z925⟩,⟨Z1530,Z4152,Z1530,Z1530⟩,(R Z2220 u123 123)⟩,⟨⟨(R u65 Z396 65),Z3200,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z3918,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1679 65),(R Z2328 u125 125)⟩,⟨⟨Z568,Z3309,Z568,Z568⟩,⟨(R u121 Z1261 121),Z3994,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1847,Z2450⟩,⟨⟨(R u71 Z732 71),Z3509,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1416,Z4080,Z1416,Z1416⟩,Z2023,(R Z2724 u61 61)⟩⟩,⟨⟨⟨Z164,Z2861,Z164,Z164⟩,⟨Z964,Z3817,Z964,Z964⟩,Z1564,Z2236⟩,⟨⟨Z437,Z3246,Z437,Z437⟩,⟨(R u7 Z1118 7),Z3938,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1721,Z2361⟩,⟨⟨Z616,Z3333,Z616,Z616⟩,⟨Z1312,Z4012,Z1312,Z1312⟩,Z1892,Z2473⟩,⟨⟨Z771,Z3569,Z771,Z771⟩,⟨Z1459,Z4098,Z1459,Z1459⟩,Z2063,Z2759⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2906 u116 116),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1001 u116 116),Z3864,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1598,Z2258⟩,⟨⟨Z472,Z3272,Z472,Z472⟩,⟨(R u71 Z1156 71),Z3958,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1751,Z2381⟩,⟨⟨(R u6 Z651 6),Z3386,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1365 91),Z4030,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u70 Z1940 70),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u65 Z824 65),Z3619,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1485,Z4115,Z1485,Z1485⟩,(R Z2143 u58 58),Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2806,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z3707,Z882,Z882⟩,⟨Z1514,(R Z4138 u45 45),Z1514,Z1514⟩,(R Z2192 u41 41)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z3900,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1635,Z2306⟩,⟨⟨Z550,Z3297,Z550,Z550⟩,⟨Z1210,Z3980,Z1210,Z1210⟩,Z1824,Z2422⟩,⟨⟨(R u7 Z703 7),Z3446,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u91 Z1404 91),Z4053,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u71 Z1994 71),Z2662⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2840,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u115 Z931 115),Z3764,(R u115 Z931 115),(R u115 Z931 115)⟩,⟨Z1534,Z4161,Z1534,Z1534⟩,Z2224⟩,⟨⟨(R u65 Z405 65),(R (R Z3207 u122 122) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),(R Z3922 u45 45),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,Z2342⟩,⟨⟨Z576,Z3313,Z576,Z576⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z3998 u45 45),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R Z1851 u116 116),Z2459⟩,⟨⟨Z746,Z3515,Z746,Z746⟩,⟨Z1420,Z4085,Z1420,Z1420⟩,Z2035,Z2736⟩⟩,⟨⟨⟨Z190,Z2881,Z190,Z190⟩,⟨Z973,Z3827,Z973,Z973⟩,Z1569,Z2240⟩,⟨⟨Z450,(R (R Z3259 u123 123) u125 125),Z450,Z450⟩,⟨(R u7 Z1127 7),Z3944,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1727,Z2366⟩,⟨⟨Z625,Z3341,Z625,Z625⟩,⟨(R Z1319 u122 122),Z4016,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1902 u69 69),Z2479⟩,⟨⟨Z778,Z3589,Z778,Z778⟩,⟨Z1466,Z4102,Z1466,Z1466⟩,(R u121 Z2100 121),Z2764⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z2910 u116 116),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1013,Z3874,Z1013,Z1013⟩,Z1609,Z2262⟩,⟨⟨Z481,Z3276,Z481,Z481⟩,⟨Z1170,(R Z3962 u45 45),Z1170,Z1170⟩,(R u115 Z1775 115),Z2389⟩,⟨⟨(R u70 Z667 70),Z3405,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4035,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u70 Z1947 70),Z2586⟩,⟨⟨(R u65 Z835 65),Z3635,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1490,Z4120,Z1490,Z1490⟩,Z2148,Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2814,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z3713,Z892,Z892⟩,⟨Z1519,Z4143,Z1519,Z1519⟩,Z2203⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3179 u58 58) u61 61),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z3905,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1639,Z2313⟩,⟨⟨Z555,Z3301,Z555,Z555⟩,⟨(R u121 (R u91 Z1246 91) 121),Z3984,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1829,Z2430⟩,⟨⟨(R u71 Z717 71),Z3473,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u91 Z1408 91),Z4058,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u71 Z2002 71),Z2666⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u115 Z2845 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u115 (R u91 Z939 91) 115),Z3780,(R u115 (R u91 Z939 91) 115),(R u115 (R u91 Z939 91) 115)⟩,⟨Z1543,Z4165,Z1543,Z1543⟩,Z2228⟩,⟨⟨(R u65 Z412 65),(R u59 Z3216 59),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1097 70),Z3929,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1699,Z2348⟩,⟨⟨Z580,Z3317,Z580,Z580⟩,⟨Z1296,Z4002,Z1296,Z1296⟩,Z1879,Z2464⟩,⟨⟨Z755,Z3531,Z755,Z755⟩,⟨Z1430,Z4089,Z1430,Z1430⟩,Z2048,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2885,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z977,Z3831,Z977,Z977⟩,(R u91 Z1573 91),Z2250⟩,⟨⟨Z457,Z3264,Z457,Z457⟩,⟨(R u71 Z1142 71),Z3948,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1736,Z2371⟩,⟨⟨Z633,Z3373,Z633,Z633⟩,⟨(R u91 Z1350 91),Z4021,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u6 Z1914 6),Z2484⟩,⟨⟨Z787,Z3602,Z787,Z787⟩,⟨(R Z1477 u125 125),Z4106,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2107 121),Z2768⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u59 (R u57 Z3000 57) 59),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1027 u5 5),Z3878,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1613,Z2266⟩,⟨⟨(R u91 Z503 91),Z3280,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1178,Z3966,Z1178,Z1178⟩,Z1783,Z2409⟩,⟨⟨(R u70 Z674 70),Z3422,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1387,(R Z4039 u45 45),Z1387,Z1387⟩,Z1952,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z849,Z3653,Z849,Z849⟩,⟨Z1494,Z4124,Z1494,Z1494⟩,Z2156,Z2791⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2832 u51 51),Z35,Z35⟩,⟨Z897,Z3756,Z897,Z897⟩,⟨Z1525,Z4148,Z1525,Z1525⟩,Z2211⟩,⟨⟨(R u1 Z370 1),(R (R Z3183 u58 58) u61 61),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z3912,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1661 u41 41) u49 49),(R Z2323 u125 125)⟩,⟨⟨Z562,Z3305,Z562,Z562⟩,⟨(R u121 (R u91 Z1255 91) 121),Z3990,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1836,Z2435⟩,⟨⟨(R u71 Z726 71),Z3498,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1412,Z4062,Z1412,Z1412⟩,Z2011,Z2710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u115 Z2850 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z960,Z3803,Z960,Z960⟩,(R Z1560 u27 27),Z2232⟩,⟨⟨Z425,(R u59 Z3230 59),Z425,Z425⟩,⟨(R u70 Z1103 70),Z3934,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1707,Z2357⟩,⟨⟨Z609,Z3321,Z609,Z609⟩,⟨Z1303,Z4008,Z1303,Z1303⟩,Z1884,Z2469⟩,⟨⟨Z763,Z3563,Z763,Z763⟩,⟨(R (R Z1453 u25 25) u61 61),(R Z4093 u45 45),(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2059,Z2755⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2894,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z991,Z3860,Z991,Z991⟩,(R u91 Z1579 91),Z2254⟩,⟨⟨Z466,Z3268,Z466,Z466⟩,⟨(R u71 Z1150 71),Z3954,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1744,Z2377⟩,⟨⟨(R u6 Z644 6),Z3380,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u91 Z1356 91),Z4025,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u6 Z1924 6),Z2541⟩,⟨⟨(R u1 Z795 1),Z3615,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1481,Z4111,Z1481,Z1481⟩,Z2135,Z2778⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u59 Z3057 59),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z3882,Z1035,Z1035⟩,Z1620,Z2270⟩,⟨⟨(R u91 Z510 91),Z3284,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1193,Z3972,Z1193,Z1193⟩,Z1794,Z2413⟩,⟨⟨Z682,Z3433,Z682,Z682⟩,⟨Z1391,Z4044,Z1391,Z1391⟩,(R u7 Z1967 7),(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123)⟩,⟨⟨Z860,Z3660,Z860,Z860⟩,⟨Z1500,Z4129,Z1500,Z1500⟩,Z2165,Z2796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2803,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z3688,Z876,Z876⟩,⟨Z1511,(R Z4135 u45 45),Z1511,Z1511⟩,Z2170⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z3891,Z1045,Z1045⟩,Z1627,Z2275⟩,⟨⟨Z527,Z3294,Z527,Z527⟩,⟨Z1202,Z3977,Z1202,Z1202⟩,Z1820,Z2419⟩,⟨⟨(R u7 Z697 7),Z3441,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1400 u27 27),Z4050,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u71 Z1988 71),Z2659⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u115 Z2837 115),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z926 91),Z3761,(R u91 Z926 91),(R u91 Z926 91)⟩,⟨Z1531,Z4158,Z1531,Z1531⟩,(R Z2221 u123 123)⟩,⟨⟨(R u65 Z399 65),Z3204,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z3919,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1681 65),Z2329⟩,⟨⟨Z569,Z3310,Z569,Z569⟩,⟨Z1269,Z3995,Z1269,Z1269⟩,(R Z1848 u116 116),Z2455⟩,⟨⟨Z735,Z3510,Z735,Z735⟩,⟨Z1417,(R Z4081 u45 45),Z1417,Z1417⟩,Z2025,(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨Z187,Z2862,Z187,Z187⟩,⟨Z967,Z3820,Z967,Z967⟩,(R u91 Z1565 91),Z2237⟩,⟨⟨Z440,Z3247,Z440,Z440⟩,⟨(R u7 Z1120 7),Z3940,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1722,Z2362⟩,⟨⟨Z618,Z3335,Z618,Z618⟩,⟨Z1316,Z4013,Z1316,Z1316⟩,Z1895,Z2475⟩,⟨⟨Z772,Z3570,Z772,Z772⟩,⟨Z1460,Z4099,Z1460,Z1460⟩,(R u121 Z2093 121),Z2760⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2907 u116 116),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1002 u116 116),Z3866,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1603,Z2259⟩,⟨⟨Z473,Z3273,Z473,Z473⟩,⟨Z1158,Z3959,Z1158,Z1158⟩,(R Z1770 u51 51),Z2382⟩,⟨⟨(R u6 Z653 6),Z3388,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R u91 Z1370 91) u123 123),Z4031,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u70 Z1941 70),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u65 Z826 65),Z3620,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1486,Z4116,Z1486,Z1486⟩,Z2144,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2808,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z3708,Z884,Z884⟩,⟨Z1516,(R Z4139 u45 45),Z1516,Z1516⟩,Z2198⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3103 u116 116) u123 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z3901,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1636,Z2307⟩,⟨⟨Z551,Z3298,Z551,Z551⟩,⟨Z1212,Z3981,Z1212,Z1212⟩,Z1825,Z2424⟩,⟨⟨(R u7 Z704 7),Z3470,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u91 Z1405 91),(R Z4054 u45 45),(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u71 Z1997 71),Z2663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u115 (R u91 Z933 91) 115),Z3775,(R u115 (R u91 Z933 91) 115),(R u115 (R u91 Z933 91) 115)⟩,⟨Z1536,Z4162,Z1536,Z1536⟩,Z2225⟩,⟨⟨(R u65 Z408 65),(R (R Z3209 u122 122) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z3924,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1695,Z2343⟩,⟨⟨Z577,Z3314,Z577,Z577⟩,⟨(R (R Z1293 u25 25) u58 58),Z3999,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1852,Z2460⟩,⟨⟨Z749,Z3517,Z749,Z749⟩,⟨Z1421,Z4086,Z1421,Z1421⟩,Z2042,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2882,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z974,Z3828,Z974,Z974⟩,Z1570,Z2241⟩,⟨⟨Z451,(R (R Z3260 u123 123) u125 125),Z451,Z451⟩,⟨(R u7 Z1129 7),Z3945,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1730,Z2367⟩,⟨⟨(R Z627 u69 69),Z3352,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1320 u122 122),Z4018,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1905,Z2480⟩,⟨⟨Z781,Z3591,Z781,Z781⟩,⟨Z1468,Z4103,Z1468,Z1468⟩,(R u121 Z2102 121),Z2765⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z2911 u116 116),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,Z3875,Z1019,Z1019⟩,Z1610,Z2263⟩,⟨⟨Z487,Z3277,Z487,Z487⟩,⟨Z1172,Z3963,Z1172,Z1172⟩,Z1777,Z2390⟩,⟨⟨(R u70 Z668 70),Z3412,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4036,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u70 Z1949 70),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R Z840 u113 113),Z3641,(R Z840 u113 113),(R Z840 u113 113)⟩,⟨Z1491,Z4121,Z1491,Z1491⟩,Z2150,Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2815,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z3715,Z894,Z894⟩,⟨Z1520,Z4144,Z1520,Z1520⟩,Z2205⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3180 u58 58) u61 61),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z3906,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1640,Z2315⟩,⟨⟨Z556,Z3302,Z556,Z556⟩,⟨(R u121 Z1249 121),Z3987,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1830,Z2432⟩,⟨⟨(R u71 Z720 71),Z3477,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u91 Z1409 91),Z4059,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u71 Z2003 71),Z2667⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2846,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u115 (R u91 Z942 91) 115),Z3782,(R u115 (R u91 Z942 91) 115),(R u115 (R u91 Z942 91) 115)⟩,⟨Z1544,Z4166,Z1544,Z1544⟩,Z2229⟩,⟨⟨Z417,(R u59 Z3217 59),Z417,Z417⟩,⟨(R u70 Z1099 70),Z3930,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1701,(R Z2351 u45 45)⟩,⟨⟨Z586,Z3318,Z586,Z586⟩,⟨Z1297,Z4005,Z1297,Z1297⟩,Z1880,Z2466⟩,⟨⟨Z758,Z3545,Z758,Z758⟩,⟨(R Z1449 u25 25),Z4090,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2049,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2887,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,Z3832,Z978,Z978⟩,Z1575,Z2251⟩,⟨⟨Z459,Z3265,Z459,Z459⟩,⟨(R u71 Z1144 71),Z3951,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1741,Z2372⟩,⟨⟨(R u6 Z635 6),Z3375,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 Z1351 91),Z4022,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u6 Z1918 6),Z2485⟩,⟨⟨Z789,Z3609,Z789,Z789⟩,⟨(R Z1478 u125 125),Z4108,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2109 121),Z2770⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u59 (R u57 Z3002 57) 59),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1031,Z3879,Z1031,Z1031⟩,Z1614,Z2267⟩,⟨⟨Z504,Z3281,Z504,Z504⟩,⟨Z1181,Z3969,Z1181,Z1181⟩,(R u115 Z1784 115),Z2410⟩,⟨⟨(R u70 Z676 70),Z3424,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1388,Z4040,Z1388,Z1388⟩,Z1958,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z854,Z3654,Z854,Z854⟩,⟨Z1496,Z4125,Z1496,Z1496⟩,Z2158,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u115 Z2833 115),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3757,Z898,Z898⟩,⟨Z1526,Z4149,Z1526,Z1526⟩,Z2214⟩,⟨⟨(R u1 Z373 1),(R Z3184 u58 58),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z3913,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),(R Z2325 u125 125)⟩,⟨⟨Z563,Z3306,Z563,Z563⟩,⟨(R u121 (R u91 Z1257 91) 121),Z3991,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1838,Z2437⟩,⟨⟨(R u71 Z727 71),Z3500,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1413,Z4077,Z1413,Z1413⟩,Z2016,(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨Z141,Z2856,Z141,Z141⟩,⟨Z961,Z3805,Z961,Z961⟩,(R u91 Z1561 91),Z2233⟩,⟨⟨Z431,Z3231,Z431,Z431⟩,⟨Z1105,Z3935,Z1105,Z1105⟩,Z1710,Z2358⟩,⟨⟨Z610,Z3322,Z610,Z610⟩,⟨Z1306,Z4009,Z1306,Z1306⟩,Z1886,Z2470⟩,⟨⟨Z766,Z3564,Z766,Z766⟩,⟨(R (R Z1454 u25 25) u61 61),Z4094,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2060,Z2756⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2899,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z3861,Z998,Z998⟩,Z1584,Z2255⟩,⟨⟨Z468,Z3269,Z468,Z468⟩,⟨(R u71 Z1152 71),Z3955,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1745,Z2378⟩,⟨⟨(R u6 Z647 6),Z3382,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u91 Z1359 91),Z4027,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u6 Z1925 6),Z2553⟩,⟨⟨(R u1 Z798 1),Z3616,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1482,Z4112,Z1482,Z1482⟩,(R (R Z2138 u41 41) u58 58),Z2779⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u59 Z3058 59),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z3883,Z1037,Z1037⟩,Z1622,Z2271⟩,⟨⟨(R u91 Z512 91),Z3288,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1194,Z3973,Z1194,Z1194⟩,Z1799,Z2414⟩,⟨⟨Z686,Z3434,Z686,Z686⟩,⟨Z1392,Z4045,Z1392,Z1392⟩,(R u7 Z1976 7),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123)⟩,⟨⟨Z863,Z3661,Z863,Z863⟩,⟨Z1506,Z4130,Z1506,Z1506⟩,(R Z2166 u122 122),Z2797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2804,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3690,Z878,Z878⟩,⟨Z1512,(R Z4136 u45 45),Z1512,Z1512⟩,(R u59 Z2189 59)⟩,⟨⟨Z315,(R (R (R Z3100 u116 116) u122 122) u123 123),Z315,Z315⟩,⟨Z1048,Z3897,Z1048,Z1048⟩,Z1629,Z2303⟩,⟨⟨Z540,Z3295,Z540,Z540⟩,⟨Z1204,Z3978,Z1204,Z1204⟩,Z1821,Z2420⟩,⟨⟨(R u7 Z700 7),Z3443,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u91 Z1402 91),Z4051,(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u71 Z1991 71),Z2660⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u115 Z2838 115),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u115 Z928 115),Z3762,(R u115 Z928 115),(R u115 Z928 115)⟩,⟨Z1532,Z4159,Z1532,Z1532⟩,(R Z2222 u123 123)⟩,⟨⟨(R u65 Z402 65),(R (R Z3205 u122 122) u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1079,Z3920,Z1079,Z1079⟩,(R u65 Z1684 65),Z2340⟩,⟨⟨Z574,Z3311,Z574,Z574⟩,⟨Z1286,Z3996,Z1286,Z1286⟩,(R Z1849 u116 116),Z2456⟩,⟨⟨Z739,Z3512,Z739,Z739⟩,⟨Z1418,Z4082,Z1418,Z1418⟩,Z2028,Z2729⟩⟩,⟨⟨⟨Z188,Z2863,Z188,Z188⟩,⟨Z970,Z3823,Z970,Z970⟩,(R u91 Z1566 91),Z2238⟩,⟨⟨Z443,Z3257,Z443,Z443⟩,⟨(R u7 Z1124 7),Z3942,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1724,Z2363⟩,⟨⟨Z619,Z3337,Z619,Z619⟩,⟨(R Z1317 u122 122),Z4014,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1900 u69 69),Z2477⟩,⟨⟨Z775,Z3583,Z775,Z775⟩,⟨Z1462,Z4100,Z1462,Z1462⟩,(R u121 Z2096 121),Z2761⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z2908 u116 116),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1003 u116 116),Z3868,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1607,Z2260⟩,⟨⟨Z474,Z3274,Z474,Z474⟩,⟨Z1163,Z3960,Z1163,Z1163⟩,(R Z1772 u51 51),Z2387⟩,⟨⟨(R u70 Z661 70),Z3390,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4032,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u70 Z1944 70),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u65 Z830 65),Z3629,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1487,Z4118,Z1487,Z1487⟩,Z2145,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2809,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z3710,Z886,Z886⟩,⟨Z1517,Z4140,Z1517,Z1517⟩,Z2200⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3158,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1056 u69 69),Z3902,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1637,Z2309⟩,⟨⟨Z552,Z3299,Z552,Z552⟩,⟨Z1213,Z3982,Z1213,Z1213⟩,Z1826,Z2425⟩,⟨⟨(R u7 Z706 7),Z3471,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u91 Z1406 91),Z4055,(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u71 Z1999 71),Z2664⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u115 Z2843 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z935 91),Z3776,(R u91 Z935 91),(R u91 Z935 91)⟩,⟨Z1537,Z4163,Z1537,Z1537⟩,Z2226⟩,⟨⟨(R u65 Z409 65),(R Z3210 u122 122),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1093 70),Z3925,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1696,Z2345⟩,⟨⟨Z578,Z3315,Z578,Z578⟩,⟨(R (R Z1294 u25 25) u58 58),Z4000,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R (R Z1874 u5 5) u45 45),Z2461⟩,⟨⟨Z751,Z3519,Z751,Z751⟩,⟨Z1427,Z4087,Z1427,Z1427⟩,Z2043,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2883,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z975,Z3829,Z975,Z975⟩,(R u91 Z1571 91),Z2242⟩,⟨⟨Z453,(R Z3262 u123 123),Z453,Z453⟩,⟨(R u7 Z1130 7),Z3946,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1731,Z2368⟩,⟨⟨(R Z628 u69 69),Z3353,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),Z4019,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1909 6),Z2482⟩,⟨⟨Z784,Z3593,Z784,Z784⟩,⟨Z1471,(R Z4104 u45 45),Z1471,Z1471⟩,(R u121 Z2104 121),Z2766⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 Z2944 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z3876,Z1022,Z1022⟩,Z1611,Z2264⟩,⟨⟨(R Z495 u27 27),Z3278,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1174,Z3964,Z1174,Z1174⟩,(R u115 Z1778 115),Z2392⟩,⟨⟨(R u70 Z670 70),Z3415,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1375,Z4037,Z1375,Z1375⟩,(R u70 Z1950 70),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z845,Z3644,Z845,Z845⟩,⟨Z1492,Z4122,Z1492,Z1492⟩,Z2152,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2820,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z3719,Z895,Z895⟩,⟨Z1522,Z4145,Z1522,Z1522⟩,Z2207⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3181 u58 58) u61 61),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z3908,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1644 1),Z2317⟩,⟨⟨Z557,Z3303,Z557,Z557⟩,⟨(R u121 Z1251 121),Z3988,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1832,Z2433⟩,⟨⟨(R u71 Z721 71),Z3479,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u91 Z1410 91),Z4060,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u71 Z2004 71),Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2847,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,Z3783,Z951,Z951⟩,⟨Z1549,Z4167,Z1549,Z1549⟩,Z2230⟩,⟨⟨Z421,(R u59 Z3228 59),Z421,Z421⟩,⟨(R u70 Z1100 70),Z3932,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1704,(R Z2354 u45 45)⟩,⟨⟨Z592,Z3319,Z592,Z592⟩,⟨Z1300,Z4006,Z1300,Z1300⟩,Z1881,Z2467⟩,⟨⟨Z760,Z3546,Z760,Z760⟩,⟨(R (R Z1450 u25 25) u61 61),Z4091,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2051,Z2753⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2888,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,Z3854,Z979,Z979⟩,Z1576,Z2252⟩,⟨⟨Z460,Z3266,Z460,Z460⟩,⟨(R u71 Z1146 71),Z3952,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1742,Z2374⟩,⟨⟨(R u6 Z641 6),Z3376,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u91 Z1353 91),(R Z4023 u45 45),(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u6 Z1920 6),Z2486⟩,⟨⟨Z790,Z3613,Z790,Z790⟩,⟨(R Z1479 u125 125),Z4109,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2112,Z2771⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u59 (R u57 Z3011 57) 59),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z3880,Z1032,Z1032⟩,Z1616,Z2268⟩,⟨⟨(R u91 Z506 91),Z3282,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1186,Z3970,Z1186,Z1186⟩,(R u115 Z1786 115),Z2411⟩,⟨⟨(R u70 Z677 70),Z3425,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1389,Z4041,Z1389,Z1389⟩,(R u7 Z1962 7),(R u115 Z2639 115)⟩,⟨⟨Z856,Z3656,Z856,Z856⟩,⟨Z1497,Z4127,Z1497,Z1497⟩,Z2161,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2834,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z923 u27 27) u51 51),Z3758,(R (R Z923 u27 27) u51 51),(R (R Z923 u27 27) u51 51)⟩,⟨Z1528,Z4150,Z1528,Z1528⟩,(R Z2217 u123 123)⟩,⟨⟨(R u1 Z379 1),Z3198,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z3914,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),(R Z2326 u125 125)⟩,⟨⟨Z564,Z3307,Z564,Z564⟩,⟨(R u121 (R u91 Z1258 91) 121),Z3992,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1840,Z2439⟩,⟨⟨(R u71 Z729 71),Z3501,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1414,Z4078,Z1414,Z1414⟩,Z2019,(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨Z161,Z2859,Z161,Z161⟩,⟨Z962,Z3806,Z962,Z962⟩,Z1562,Z2234⟩,⟨⟨Z433,(R Z3235 u61 61),Z433,Z433⟩,⟨(R u7 Z1113 7),Z3936,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1715,Z2359⟩,⟨⟨Z612,Z3328,Z612,Z612⟩,⟨Z1307,Z4010,Z1307,Z1307⟩,Z1889,Z2471⟩,⟨⟨Z768,Z3566,Z768,Z768⟩,⟨Z1456,Z4095,Z1456,Z1456⟩,Z2061,Z2757⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2900,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z999 u116 116),Z3862,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1587,Z2256⟩,⟨⟨Z469,Z3270,Z469,Z469⟩,⟨(R u71 Z1153 71),Z3956,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,Z2379⟩,⟨⟨(R u6 Z648 6),Z3384,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 Z1360 91),Z4028,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u70 Z1935 70),Z2560⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3617,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1483,Z4113,Z1483,Z1483⟩,(R (R Z2140 u41 41) u58 58),Z2780⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u59 Z3059 59),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z3884,Z1039,Z1039⟩,Z1623,Z2272⟩,⟨⟨(R u91 Z516 91),Z3291,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1196,Z3974,Z1196,Z1196⟩,Z1811,Z2415⟩,⟨⟨(R u7 Z688 7),Z3436,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1393,Z4046,Z1393,Z1393⟩,(R u7 Z1977 7),(R (R (R u115 Z2645 115) u116 116) u123 123)⟩,⟨⟨Z868,Z3663,Z868,Z868⟩,⟨Z1508,Z4131,Z1508,Z1508⟩,(R Z2167 u122 122),Z2800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455908 ok2455908)
