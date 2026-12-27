import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 132507192107217) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 3449251) (lf 6644097059) (lf 6644097059)) (lf 69823350956091) (lf 118761685827734)) (node (node (lf 647199) (lf 141304358772929) (lf 647199) (lf 647199)) (node (lf 128104447385737) (lf 12214919222) (lf 128104447385737) (lf 128104447385737)) (lf 9445602263833815416992) (lf 1008927827197264028)) (node (node (lf 118209782145171) (lf 3178789) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450033) (lf 119856968712216) (lf 1450033) (lf 1450033)) (lf 119311039013063) (lf 9445746397716005191840)) (node (node (lf 85837127663781805736280084) (lf 3260747) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953558553) (lf 131954281152576) (lf 35737953558553) (lf 35737953558553)) (lf 13893198023) (lf 132506789159081))) (node (node (node (lf 873787397950718084) (lf 9445818464107209818288) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 3539327) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405487) (lf 12691900403601495359512)) (node (node (lf 663569) (lf 3449251) (lf 663569) (lf 663569)) (node (lf 11745452195) (lf 15436144742) (lf 11745452195) (lf 11745452195)) (lf 55530236715075) (lf 69825364418639)) (node (node (lf 84628054252196339615170568) (lf 3309867) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106114751766697) (lf 11275108392) (lf 106114751766697) (lf 106114751766697)) (lf 1663051) (lf 13134568226422340206628)) (node (node (lf 6375612447) (lf 3342681) (lf 6375612447) (lf 6375612447)) (node (lf 106115288719513) (lf 126458199326806) (lf 106115288719513) (lf 106115288719513)) (lf 101553310987325458780586000) (lf 62129722662989))) (node (node (node (lf 1368199) (lf 8523849851) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 12483338298) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751548590) (lf 51133398278171)) (node (node (lf 10403094675) (lf 3244303) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 12215001142) (lf 11879686315) (lf 11879686315)) (lf 56630687883331) (lf 140202699612319)) (node (node (lf 1269787) (lf 3473719) (lf 1269787) (lf 1269787)) (node (lf 31339638579237) (lf 983092) (lf 31339638579237) (lf 31339638579237)) (lf 6241755211) (lf 131407277777063)) (node (node (lf 14966841503) (lf 3342691) (lf 14966841503) (lf 14966841503)) (node (lf 105015911211163) (lf 15033401440) (lf 105015911211163) (lf 105015911211163)) (lf 8855446076609772716176) (lf 69826438291535))) (node (node (node (lf 9887797121271134814212) (lf 1720444884832075838) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727649128487) (lf 16107217008) (lf 57727649128487) (lf 57727649128487)) (lf 141300197744829) (lf 1810525)) (node (node (lf 30238650343447) (lf 3408153) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243499) (lf 15436226662) (lf 4228243499) (lf 4228243499)) (lf 8486466154191170060422) (lf 12986944728738600517664)) (node (node (lf 120407194820755) (lf 3440961) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579666835947542) (lf 109963645616186) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15906480325) (lf 66527500755017)) (node (node (lf 123705863954585) (lf 3162479) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311925) (lf 17046683772) (lf 68723839311925) (lf 68723839311925)) (lf 52232775721043) (lf 17114718415)))) (node (node (node (node (lf 548883) (lf 141303419363537) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 3391869) (lf 11476967587) (lf 11476967587)) (lf 69823350956079) (lf 53332287348809)) (node (node (lf 1433745) (lf 141304291655872) (lf 1433745) (lf 1433745)) (node (lf 8560118005452542083208) (lf 12886007872) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570601027) (lf 69825498701915)) (node (node (lf 7896026205551489900678) (lf 3162407) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62126769446957) (lf 131951596797976) (lf 62126769446957) (lf 62126769446957)) (lf 128106595147913) (lf 6913040483)) (node (node (lf 14832345243) (lf 3342673) (lf 14832345243) (lf 14832345243)) (node (lf 35737953542185) (lf 117661166649416) (lf 35737953542185) (lf 35737953542185)) (lf 16040714439) (lf 131957033337000))) (node (node (node (lf 303109) (lf 1007699) (lf 303109) (lf 303109)) (node (lf 94569275629700) (lf 139269) (lf 94569275629700) (lf 94569275629700)) (lf 106115691372703) (lf 14564384921)) (node (node (lf 1712273) (lf 3178761) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 1106040) (lf 1417261) (lf 1417261)) (lf 11953940561512599404548) (lf 123710025195727)) (node (node (lf 101715094462613) (lf 3244337) (lf 101715094462613) (lf 101715094462613)) (node (lf 7084346957107568115856) (lf 11275305000) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 113813212455107) (lf 1892455)) (node (node (lf 4228112407) (lf 3178845) (lf 4228112407) (lf 4228112407)) (node (lf 105565532897432) (lf 139652339056726) (lf 105565532897432) (lf 105565532897432)) (lf 123709085573325) (lf 68726792429645))) (node (node (node (lf 79791760533807327459983364) (lf 8523833403) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 13422862408) (lf 127005338443943) (lf 127005338443943)) (lf 9371806279240076607646) (lf 104576584825608357357895706)) (node (node (lf 29138736029715) (lf 3391763) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 12886089792) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 8265145767599913156766)) (node (node (lf 50031738724379) (lf 3211577) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538930286613) (lf 105565330604086) (lf 33538930286613) (lf 33538930286613)) (lf 7315529805) (lf 1071984270166769830)) (node (node (lf 35736342749209) (lf 3457381) (lf 35736342749209) (lf 35736342749209)) (node (lf 103366643761306) (lf 983140) (lf 103366643761306) (lf 103366643761306)) (lf 6107586627) (lf 16175194343))) (node (node (node (lf 1286277) (lf 141304358887647) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678582308) (lf 1089660) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197744801) (lf 68725718605901)) (node (node (lf 47832447049751) (lf 3244315) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449600047) (lf 1187960) (lf 7449600047) (lf 7449600047)) (lf 48933166964805) (lf 141302345490653)) (node (node (lf 981871590655615122) (lf 3195205) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642742935) (lf 12483067962) (lf 105015642742935) (lf 105015642742935)) (lf 5436465227) (lf 62129454227497)) (node (node (lf 123708011454621) (lf 3375473) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810909) (lf 48934106488855) (lf 9372026984762097385646)))) (node (node (node (node (lf 1335429) (lf 141303419347121) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 3506557) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705583) (lf 48934106505241)) (node (node (lf 1695879) (lf 3195139) (lf 1695879) (lf 1695879)) (node (lf 1342097980676988962) (lf 14362402902) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6644359235) (lf 53332690001951)) (node (node (lf 13745439023113) (lf 3326247) (lf 13745439023113) (lf 13745439023113)) (node (lf 91882494649641645491191824) (lf 11274715176) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128106595131529) (lf 6913024035)) (node (node (lf 12684861589) (lf 3342675) (lf 12684861589) (lf 12684861589)) (node (lf 66524279119913) (lf 126457259802696) (lf 66524279119913) (lf 66524279119913)) (lf 53331750412365) (lf 16040681643))) (node (node (node (lf 1351813) (lf 679987) (lf 1351813) (lf 1351813)) (node (lf 30239724216359) (lf 10201636888) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309487) (lf 15101272265)) (node (node (lf 3422724115) (lf 3178765) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 17046757502) (lf 7315234859) (lf 7315234859)) (lf 13758963909) (lf 140202833862871)) (node (node (lf 88520954912905) (lf 3391797) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959857203) (lf 12885426228) (lf 3959857203) (lf 3959857203)) (lf 120410416439491) (lf 61029942616103)) (node (node (lf 10805829783) (lf 3375457) (lf 10805829783) (lf 10805829783)) (node (lf 34638576115739) (lf 131956025983066) (lf 34638576115739) (lf 34638576115739)) (lf 132506252353743) (lf 16175177901))) (node (node (node (lf 7379382255801213173892) (lf 1711436586065690684) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875298467) (lf 14630821978) (lf 127005875298467) (lf 127005875298467)) (lf 35738356228129) (lf 122610379350171)) (node (node (lf 86321931657363) (lf 3195157) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 14362484822) (lf 15906218149) (lf 15906218149)) (lf 127007486189767) (lf 9371950412022486253726)) (node (node (lf 10404368998033204142098) (lf 3440955) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363446580124630417428) (lf 123157516910646) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432139) (lf 1908841)) (node (node (lf 53328528777241) (lf 3424615) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311931) (lf 15436021862) (lf 68723839311931) (lf 68723839311931)) (lf 1777861) (lf 140203907735783))) (node (node (node (lf 1679517) (lf 140754603065566) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 1187975) (lf 128104447402149) (lf 128104447402149)) (lf 141300197728417) (lf 12839366271999406604316)) (node (node (lf 87421443301523) (lf 3178785) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 17046839422) (lf 16040468655) (lf 16040468655)) (lf 57730333745161) (lf 123710025113761)) (node (node (lf 4093878299) (lf 3227975) (lf 4093878299) (lf 4093878299)) (node (lf 855785096552431766) (lf 12483264570) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731147) (lf 66528037642313)) (node (node (lf 8265006124671624773776) (lf 3482023) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105565801365660) (lf 12617996333166656897094) (lf 62129856913457)))) (node (node (node (node (lf 1597575) (lf 141303419117745) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 3408255) (lf 55528357437477) (lf 55528357437477)) (lf 96111964126363120197550110) (lf 66526963769369)) (node (node (lf 927837191354318982) (lf 3285391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 15033491552) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 69825364451415)) (node (node (lf 48932092846103) (lf 3162411) (lf 48932092846103) (lf 48932092846103)) (node (lf 132503030849709) (lf 109962437656616) (lf 132503030849709) (lf 132503030849709)) (lf 8560226109437932765320) (lf 59930162520101)) (node (node (lf 1302559) (lf 3473751) (lf 1302559) (lf 1302559)) (node (lf 66524816023577) (lf 139651399532616) (lf 66524816023577) (lf 66524816023577)) (lf 53331750395977) (lf 15839346858))) (node (node (node (lf 319495) (lf 8121024568) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 1089588) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866527) (lf 1008925627905540248)) (node (node (lf 3422773267) (lf 3293453) (lf 3422773267) (lf 3422773267)) (node (lf 4094009381) (lf 11275477032) (lf 4094009381) (lf 4094009381)) (lf 56629748359235) (lf 122610245099727)) (node (node (lf 7969822190145161576596) (lf 3522869) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3691405347) (lf 15033172020) (lf 3691405347) (lf 3691405347)) (lf 981897982156300482) (lf 13208337187768711561254)) (node (node (lf 12819095707) (lf 3490145) (lf 12819095707) (lf 12819095707)) (node (lf 94905178124557991190806554) (lf 15033204832) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 132506252353737) (lf 62129856897103))) (node (node (node (lf 630801) (lf 2089087) (lf 630801) (lf 630801)) (node (lf 8486322024707295297670) (lf 1089636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11806208975238779502624) (lf 122060556427418)) (node (node (lf 702645114753925252) (lf 3211543) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3288719403) (lf 15033573472) (lf 3288719403) (lf 3288719403)) (lf 127008023044291) (lf 53332690051105)) (node (node (lf 102814874558611) (lf 3309887) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638441930775) (lf 12214796342) (lf 34638441930775) (lf 34638441930775)) (lf 14027432133) (lf 57731273498665)) (node (node (lf 87046200935750735069642768) (lf 3211625) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 68723570860077) (lf 16107143280) (lf 68723570860077) (lf 68723570860077)) (lf 1810581) (lf 140203907735727))) (node (node (node (lf 385041) (lf 1153061708313116862) (lf 385041) (lf 385041)) (node (lf 128105521160359) (lf 11275395112) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595545776) (lf 14832853197)) (node (node (lf 118208171548823) (lf 3359011) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 102264782405656) (lf 12819226791) (lf 12819226791)) (lf 99135754527527676485861384) (lf 123709622460577)) (node (node (lf 6241394717) (lf 3424585) (lf 6241394717) (lf 6241394717)) (node (lf 31339772813353) (lf 119859653066816) (lf 31339772813353) (lf 31339772813353)) (lf 14027448523) (lf 108807456308923179341512744)) (node (node (lf 2885984291) (lf 3473779) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 12617996332616565440534) (lf 13577312605488242360368))))) (node (node (node (node (node (lf 155655) (lf 132507192107185) (lf 155655) (lf 155655)) (node (lf 6644129827) (lf 3187075) (lf 6644129827) (lf 6644129827)) (lf 35738356211759) (lf 999917878962077846)) (node (node (lf 647215) (lf 141303419248833) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 12482723847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1597507) (lf 1826911)) (node (node (lf 118209782210711) (lf 3195173) (lf 118209782210711) (lf 118209782210711)) (node (lf 62125695688745) (lf 123155503644696) (lf 62125695688745) (lf 62125695688745)) (lf 128107132035271) (lf 9445746397716005126304)) (node (node (lf 10805813403) (lf 3342667) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023607) (lf 12885884992) (lf 66524816023607) (lf 66524816023607)) (lf 14966972619) (lf 131957033582792))) (node (node (node (lf 1089541) (lf 9445818464106941382832) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 57349) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405471) (lf 12691900407449987383320)) (node (node (lf 1187977) (lf 3482023) (lf 1187977) (lf 1187977)) (node (lf 12550791339) (lf 16107044871) (lf 12550791339) (lf 12550791339)) (lf 55530505150531) (lf 69825364418591)) (node (node (lf 84628054252200188107194376) (lf 3522861) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132503030833321) (lf 126455112319016) (lf 132503030833321) (lf 132503030833321)) (lf 50033081294923) (lf 13134550210374361710628)) (node (node (lf 2080595991) (lf 3359067) (lf 2080595991) (lf 2080595991)) (node (lf 101717107875993) (lf 131955757547606) (lf 101717107875993) (lf 101717107875993)) (lf 101553901283135817486237712) (lf 62129722662957))) (node (node (node (lf 1630343) (lf 8389615707) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 12885426181) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588751548574) (lf 52232909905947)) (node (node (lf 10403111059) (lf 3260687) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 12482723857) (lf 11611234469) (lf 11611234469)) (lf 56630687948871) (lf 140202699579599)) (node (node (lf 32437673631771) (lf 3506487) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661834789) (lf 1015860) (lf 33538661834789) (lf 33538661834789)) (lf 7315497035) (lf 131407143297191)) (node (node (lf 8191210140627843104918) (lf 3375461) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 104466222637226) (lf 139653010145376) (lf 104466222637226) (lf 104466222637226)) (lf 6107619411) (lf 69826438291503))) (node (node (node (lf 1286289) (lf 1720444884831944766) (lf 1286289) (lf 1286289)) (node (lf 31339370061861) (lf 983045) (lf 31339370061861) (lf 31339370061861)) (lf 106115691389089) (lf 53332555817037)) (node (node (lf 47830836387863) (lf 3490073) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468971) (lf 16107044881) (lf 7449468971) (lf 7449468971)) (lf 8486466157489704943750) (lf 12986944728738600452128)) (node (node (lf 120409073901723) (lf 3522881) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437233557518980268054) (lf 117660227125306) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906611405) (lf 66527500754985)) (node (node (lf 123708011454623) (lf 3285391) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311917) (lf 48934106587207) (lf 17114718383)))) (node (node (node (node (lf 548899) (lf 141303419347177) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 3416479) (lf 11476983971) (lf 11476983971)) (lf 69823350956063) (lf 66526963769431)) (node (node (lf 1695889) (lf 141303352131776) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123400) (lf 13422362631) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644342851) (lf 53332690034719)) (node (node (lf 7896026205551422750854) (lf 3211559) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62126769446953) (lf 10201530392) (lf 62126769446953) (lf 62126769446953)) (lf 128107132035269) (lf 6778806339)) (node (node (lf 10805813397) (lf 3162451) (lf 10805813397) (lf 10805813397)) (node (lf 35737953542169) (lf 119860189937736) (lf 35737953542169) (lf 35737953542169)) (lf 16040845519) (lf 16040960203))) (node (node (node (lf 565253) (lf 1007667) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 1089553) (lf 1368103) (lf 1368103)) (lf 140200686117047) (lf 123709622509769)) (node (node (lf 1204243) (lf 3211529) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 1015815) (lf 3288703019) (lf 3288703019)) (lf 112713432342723) (lf 140202833862875)) (node (node (lf 88520954929289) (lf 3309873) (lf 88520954929289) (lf 88520954929289)) (node (lf 8855234388183685070992) (lf 139649252048936) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13893214411) (lf 61029942616163)) (node (node (lf 6375596055) (lf 3277149) (lf 6375596055) (lf 6375596055)) (node (lf 105565532782744) (lf 123159932829786) (lf 105565532782744) (lf 105565532782744)) (lf 132505178595533) (lf 68726792429613))) (node (node (node (lf 79791760605864921497911300) (lf 8255135803) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875314855) (lf 14362001413) (lf 127005875314855) (lf 127005875314855)) (lf 1581121) (lf 104576584816600607743361050)) (node (node (lf 29139004465171) (lf 3473683) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685025453) (lf 13422362641) (lf 12685025453) (lf 12685025453)) (lf 118210990497987) (lf 9371954918371161194654)) (node (node (lf 50031738740763) (lf 3277113) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638464533) (lf 109963377180726) (lf 31339638464533) (lf 31339638464533)) (lf 6241755205) (lf 127558852591782)) (node (node (lf 53328528793625) (lf 3539301) (lf 53328528793625) (lf 53328528793625)) (node (lf 104466155389082) (lf 1015908) (lf 104466155389082) (lf 104466155389082)) (lf 6107586579) (lf 17114734831))) (node (node (node (lf 1417349) (lf 141304358887615) (lf 1417349) (lf 1417349)) (node (lf 89464347826474012186542088) (lf 17046683653) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197728441) (lf 68725718605853)) (node (node (lf 84022336846697872777953286) (lf 3277083) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702699) (lf 1015825) (lf 11879702699) (lf 11879702699)) (lf 48933703852103) (lf 123710025179345)) (node (node (lf 1286173) (lf 3227973) (lf 1286173) (lf 1286173)) (node (lf 104465954168998) (lf 126456320278586) (lf 104465954168998) (lf 104465954168998)) (lf 5436465223) (lf 66527500738633)) (node (node (lf 123708011454617) (lf 3408241) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187757) (lf 52232641470535) (lf 1974385)))) (node (node (node (node (lf 1597573) (lf 132507057660081) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 3539325) (lf 29140078338083) (lf 29140078338083)) (lf 69823216705567) (lf 66526426882073)) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 1342104577880981547) (lf 14630469639) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 6644392003) (lf 69825498701903)) (node (node (lf 31337759301653) (lf 3375401) (lf 31337759301653) (lf 31337759301653)) (node (lf 91882494649641645356941328) (lf 100066832859176) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 128107668971721) (lf 13060754226330580041762)) (node (node (lf 14832345237) (lf 3359063) (lf 14832345237) (lf 14832345237)) (node (lf 66524279119897) (lf 131954818023496) (lf 66524279119897) (lf 66524279119897)) (lf 53331750412361) (lf 15973843146))) (node (node (node (lf 1613957) (lf 1666398938913718322) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 11274616837) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309471) (lf 15101272217)) (node (node (lf 5570207763) (lf 3195149) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 10200743953) (lf 3288703013) (lf 3288703013)) (lf 918844288368394372) (lf 123710025162911)) (node (node (lf 101715094446217) (lf 3424565) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557187619) (lf 13422362676) (lf 3557187619) (lf 3557187619)) (lf 13893198019) (lf 61029808365607)) (node (node (lf 12819112095) (lf 3408225) (lf 12819112095) (lf 12819112095)) (node (lf 94905178124558541550665770) (lf 14630715482) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 123709085556937) (lf 131957301805228))) (node (node (node (lf 7379454313395251101828) (lf 1711436586065559612) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875364007) (lf 15033171973) (lf 127005875364007) (lf 127005875364007)) (lf 96716463925156082222497824) (lf 121510733373595)) (node (node (lf 10268876947) (lf 3227925) (lf 10268876947) (lf 10268876947)) (node (lf 15906349229) (lf 14630469649) (lf 15906349229) (lf 15906349229)) (lf 127008023060679) (lf 1843297)) (node (node (lf 87421711769747) (lf 3522875) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464594523139899412) (lf 12214632502) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13758980293) (lf 62129454243941)) (node (node (lf 53330676293661) (lf 3457383) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064504365) (lf 15436054630) (lf 33539064504365) (lf 33539064504365)) (lf 1777813) (lf 132507192058063))) (node (node (node (lf 1679533) (lf 140754603065534) (lf 1679533) (lf 1679533)) (node (lf 97318121824393) (lf 10200743943) (lf 97318121824393) (lf 97318121824393)) (lf 141300197695649) (lf 15101305051)) (node (node (lf 100615582834835) (lf 3211553) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 92369177608216) (lf 11745452199) (lf 11745452199)) (lf 99135754527527676485877828) (lf 141302345490593)) (node (node (lf 6241361947) (lf 3342663) (lf 6241361947) (lf 6241361947)) (node (lf 104465886920854) (lf 139650460008506) (lf 104465886920854) (lf 104465886920854)) (lf 6375989319) (lf 66528037642281)) (node (node (lf 8265006124671624741008) (lf 3359091) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 864795044787617948) (lf 12617996333166656897046) (lf 62129722695729)))) (node (node (node (node (lf 1335443) (lf 9445818464107210014928) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 3441023) (lf 55528894308389) (lf 55528894308389)) (lf 96114251527134608856825886) (lf 66526426767385)) (node (node (lf 139273) (lf 3293443) (lf 139273) (lf 139273)) (node (lf 11611234467) (lf 819207) (lf 11611234467) (lf 11611234467)) (lf 111063963566275) (lf 52232909938719)) (node (node (lf 31338296188949) (lf 3195179) (lf 31338296188949) (lf 31338296188949)) (node (lf 106114751783081) (lf 117659019165736) (lf 106114751783081) (lf 106114751783081)) (lf 8560262138234951729288) (lf 59930430971941)) (node (node (lf 2214846491) (lf 3490135) (lf 2214846491) (lf 2214846491)) (node (lf 66524279021593) (lf 119861129461846) (lf 66524279021593) (lf 66524279021593)) (lf 62127843418185) (lf 15973564586))) (node (node (node (lf 581639) (lf 8120893496) (lf 581639) (lf 581639)) (node (lf 88858040197222780681601030) (lf 12214255621) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551833775) (lf 1794139)) (node (node (lf 5570256915) (lf 3326221) (lf 5570256915) (lf 5570256915)) (node (lf 7315234853) (lf 426001) (lf 7315234853) (lf 7315234853)) (lf 47834058006599) (lf 140202699612375)) (node (node (lf 7969822186296669536392) (lf 3359031) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840803) (lf 819252) (lf 3959840803) (lf 3959840803)) (lf 1679437) (lf 13208364209916567142438)) (node (node (lf 14966579355) (lf 3514795) (lf 14966579355) (lf 14966579355)) (node (lf 105016045559979) (lf 126458870415456) (lf 105016045559979) (lf 105016045559979)) (lf 8265082710607389065360) (lf 62129856897071))) (node (node (node (lf 368669) (lf 69827243532351) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 15435874309) (lf 1384489) (lf 1384489)) (lf 11806208975238511067168) (lf 999920078253801626)) (node (node (lf 1237015) (lf 3227927) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 819217) (lf 3288719399) (lf 3288719399)) (lf 127008023109831) (lf 53332690018337)) (node (node (lf 120407060603027) (lf 3350935) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772698647) (lf 12214829110) (lf 31339772698647) (lf 31339772698647)) (lf 14832771277) (lf 66528037642343)) (node (node (lf 88521357631641) (lf 3178861) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570860061) (lf 139654083887216) (lf 68723570860061) (lf 68723570860061)) (lf 1613973) (lf 17114718439))) (node (node (node (lf 647185) (lf 140203706269886) (lf 647185) (lf 647185)) (node (lf 128104447402121) (lf 425991) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933595545760) (lf 14832853149)) (node (node (lf 118209782161559) (lf 3391779) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452263) (lf 105563317338136) (lf 16040452263) (lf 16040452263)) (lf 114912455614661) (lf 141302345441441)) (node (node (lf 4093878293) (lf 3457353) (lf 4093878293) (lf 4093878293)) (node (lf 31339772813337) (lf 123158187999296) (lf 31339772813337) (lf 31339772813337)) (lf 14027448519) (lf 132506789404873)) (node (node (lf 6644080675) (lf 3506547) (lf 6644080675) (lf 6644080675)) (lf 35738356244535) (lf 122609976533143) (lf 13577312604388730732592))))) (node (node (node (node (node (lf 286727) (lf 141303419363561) (lf 286727) (lf 286727)) (node (lf 87650737709102135901454371) (lf 3219847) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738356211743) (lf 122060220711062)) (node (node (lf 9961593105864873607174) (lf 141304291786976) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 12483354682) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4765294659) (lf 53332690034775)) (node (node (lf 6715326495144419672198) (lf 3227941) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446959) (lf 10201366552) (lf 62126769446959) (lf 62126769446959)) (lf 114912455614601) (lf 9445746397715736690848)) (node (node (lf 10537361557) (lf 3178833) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136297) (lf 12885917760) (lf 66524279136297) (lf 66524279136297)) (lf 16040714443) (lf 131957033582760))) (node (node (node (lf 73733) (lf 9445818463007429755056) (lf 73733) (lf 73733)) (node (lf 92370051022980) (lf 1089543) (lf 92370051022980) (lf 92370051022980)) (lf 140200686117051) (lf 15101272279)) (node (node (lf 1319057) (lf 3547567) (lf 1319057) (lf 1319057)) (node (lf 12550758563) (lf 16107233392) (lf 12550758563) (lf 12550758563)) (lf 55530505183301) (lf 105784551419033653416149022)) (node (node (lf 88520954929301) (lf 3178801) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607917) (lf 131952670539816) (lf 132504104607917) (lf 132504104607917)) (lf 50032947060803) (lf 13134568224772871192612)) (node (node (lf 4228112411) (lf 3391835) (lf 4228112411) (lf 4228112411)) (node (lf 106115288604825) (lf 14362280022) (lf 106115288604825) (lf 106115288604825)) (lf 101553901350691461298487312) (lf 68727060930637))) (node (node (node (lf 40134926082057) (lf 8389615675) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 12885991488) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588751483038) (lf 104576584825608357357961290)) (node (node (lf 84672462880915) (lf 3293455) (lf 84672462880915) (lf 84672462880915)) (node (lf 12684992683) (lf 12483436602) (lf 12684992683) (lf 12684992683)) (lf 98530627489893313900199942) (lf 140202699579551)) (node (node (lf 50029859676187) (lf 3522871) (lf 50029859676187) (lf 50029859676187)) (node (lf 33538661834773) (lf 17046683700) (lf 33538661834773) (lf 33538661834773)) (lf 5436448837) (lf 130857454854342)) (node (node (lf 1318945) (lf 3391845) (lf 1318945) (lf 1318945)) (node (lf 104466222637210) (lf 15435874404) (lf 104466222637210) (lf 104466222637210)) (lf 5839151171) (lf 13503521126143398363182))) (node (node (node (lf 1417361) (lf 1720444884026638398) (lf 1417361) (lf 1417361)) (node (lf 57727649128485) (lf 1089656) (lf 57727649128485) (lf 57727649128485)) (lf 141300197744825) (lf 68725987057755)) (node (node (lf 47832447000599) (lf 3162395) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243495) (lf 16107315312) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 12986944728738332016672)) (node (node (lf 120409073868947) (lf 3547567) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579666835849238) (lf 119859250413626) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8707854109071898132676) (lf 66528037642341)) (node (node (lf 106113677893785) (lf 3309935) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 52232775721031) (lf 140203773452495)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057856721) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 93469629776035) (lf 3441021) (lf 93469629776035) (lf 93469629776035)) (lf 34638576148511) (lf 53332287348761)) (node (node (lf 1302663) (lf 3162371) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034107016) (lf 13422878792) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033746499) (lf 53332690001999)) (node (node (lf 1253401) (lf 3227943) (lf 1253401) (lf 1253401)) (node (lf 91880723694654925561987088) (lf 10201563160) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 114912455598217) (lf 6778806307)) (node (node (lf 12684894365) (lf 3227987) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023605) (lf 123158724870216) (lf 66524816023605) (lf 66524816023605)) (lf 8781650092566125297862) (lf 16040960171))) (node (node (node (lf 1122437) (lf 811091) (lf 1122437) (lf 1122437)) (node (lf 30239321546787) (lf 1187973) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117039) (lf 123709622509721)) (node (node (lf 1543675923) (lf 3227913) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 1106044) (lf 3020251173) (lf 3020251173)) (lf 13490495683) (lf 123710025195679)) (node (node (lf 101715631349911) (lf 3326257) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855301943827497320592) (lf 12214255668) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 13758980291) (lf 57731273482311)) (node (node (lf 6375858207) (lf 3318163) (lf 6375858207) (lf 6375858207)) (node (lf 1531963) (lf 14630551642) (lf 1531963) (lf 1531963)) (lf 123709085573321) (lf 13429734148748914294828))) (node (node (node (lf 110512261243017) (lf 68726792364093) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059360931) (lf 14362386518) (lf 100617059360931) (lf 100617059360931)) (lf 35738356260921) (lf 104576584825607806998102042)) (node (node (lf 29139004497941) (lf 3490067) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 13422960712) (lf 15906250925) (lf 15906250925)) (lf 127007083520195) (lf 9371954918371161129118)) (node (node (lf 50031738707987) (lf 3359035) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782372) (lf 117659958689846) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315497029) (lf 1071984270166769830)) (node (node (lf 53330676293663) (lf 3359079) (lf 53330676293663) (lf 53330676293663)) (node (lf 1548349) (lf 17046683748) (lf 1548349) (lf 1548349)) (lf 12470404365078690807826) (lf 16175194319))) (node (node (node (lf 1679493) (lf 141304358756543) (lf 1679493) (lf 1679493)) (node (lf 89464347826477860678565896) (lf 17046741118) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115557105825) (lf 68725987057741)) (node (node (lf 84023517438318590189256710) (lf 3490077) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702695) (lf 1187964) (lf 11879702695) (lf 11879702695)) (lf 57729796874311) (lf 141302345490649)) (node (node (lf 2214830107) (lf 3342661) (lf 2214830107) (lf 2214830107)) (node (lf 104465954168982) (lf 131953878499386) (lf 104465954168982) (lf 104465954168982)) (lf 6376005711) (lf 66527500738601)) (node (node (lf 7084274890716363292816) (lf 3441009) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187741) (lf 52232641470487) (lf 62129856946281)))) (node (node (node (node (lf 1204359) (lf 141303419314385) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 3359103) (lf 55528894275619) (lf 55528894275619)) (lf 69823216672815) (lf 66526963769417)) (node (node (lf 1695903) (lf 3227907) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 14630838362) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 69825498701855)) (node (node (lf 18143619768329) (lf 3408169) (lf 18143619768329) (lf 18143619768329)) (node (lf 97318524526761) (lf 102265856147496) (lf 97318524526761) (lf 97318524526761)) (lf 8560262142083443769540) (lf 59930430972003)) (node (node (lf 14832607389) (lf 3408215) (lf 14832607389) (lf 14832607389)) (node (lf 35737953443865) (lf 13422755912) (lf 35737953443865) (lf 35737953443865)) (lf 62127843434569) (lf 15973843114))) (node (node (node (lf 73735) (lf 66527500640313) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 11275378728) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866551) (lf 14564270233)) (node (node (lf 1812127763) (lf 3244301) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 10201735192) (lf 4094042157) (lf 4094042157)) (lf 1630279) (lf 140202833862863)) (node (node (lf 6789122479188201341064) (lf 3473717) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 14362001460) (lf 3557187603) (lf 3557187603)) (lf 14698537163) (lf 13208364209916567371846)) (node (node (lf 14966595743) (lf 3440993) (lf 14966595743) (lf 14966595743)) (node (lf 94905178124558541550665754) (lf 14630748250) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 132505178579145) (lf 1957999))) (node (node (node (lf 237585) (lf 14020088513050138345532) (lf 237585) (lf 237585)) (node (lf 6715398561535624495238) (lf 15033475168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11806208975238779568176) (lf 122610245001371)) (node (node (lf 10537312403) (lf 3277077) (lf 10537312403) (lf 10537312403)) (node (lf 8707709976289488486564) (lf 14630920282) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393151171) (lf 53332690051161)) (node (node (lf 102815008792731) (lf 3162431) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608667668) (lf 126456051843126) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738507) (lf 66527500755045)) (node (node (lf 53330676293657) (lf 3506535) (lf 53330676293657) (lf 53330676293657)) (node (lf 33539064504349) (lf 139653412798566) (lf 33539064504349) (lf 33539064504349)) (lf 1810629) (lf 132507192058031))) (node (node (node (lf 918828892453732484) (lf 140754602934462) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289447) (lf 10201653272) (lf 128104984289447) (lf 128104984289447)) (lf 141300197630113) (lf 123709890977997)) (node (node (lf 118207768879251) (lf 3277089) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 10200973336) (lf 12819226795) (lf 12819226795)) (lf 99135754527523827993837576) (lf 141302345474257)) (node (node (lf 2214830101) (lf 3375433) (lf 2214830101) (lf 2214830101)) (node (lf 1515577) (lf 109964048269376) (lf 1515577) (lf 1515577)) (lf 7449731143) (lf 62129453998121)) (node (node (lf 1335331) (lf 3391859) (lf 1335331) (lf 1335331)) (lf 103916332482716) (lf 12617969311018801217558) (lf 13577312605488510992464)))) (node (node (node (node (lf 1597587) (lf 9445818464107210014896) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 3473791) (lf 55528894341157) (lf 55528894341157)) (lf 96114251522628260181950494) (lf 12691792317210438467608)) (node (node (lf 270353) (lf 3326211) (lf 270353) (lf 270353)) (node (lf 12550774955) (lf 1106020) (lf 12550774955) (lf 12550774955)) (lf 1613893) (lf 69825364451407)) (node (node (lf 48930482233365) (lf 3244331) (lf 48930482233365) (lf 48930482233365)) (node (lf 132503030849705) (lf 119858042454056) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443769480) (lf 59930162274341)) (node (node (lf 2214846487) (lf 3178841) (lf 2214846487) (lf 2214846487)) (node (lf 94300641436780481776779288) (lf 123159664394326) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 62128917192781) (lf 1941613))) (node (node (node (lf 1122439) (lf 66527433523256) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 12214902838) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551833759) (lf 52233044189267)) (node (node (lf 82814444134824463330082835) (lf 3162383) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315365933) (lf 1187892) (lf 7315365933) (lf 7315365933)) (lf 56630151028807) (lf 122610245099679)) (node (node (lf 7969822190145161576584) (lf 3408183) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840787) (lf 15435874356) (lf 3959840787) (lf 3959840787)) (lf 5436448843) (lf 13208364209366475784230)) (node (node (lf 12819095703) (lf 3195235) (lf 12819095703) (lf 12819095703)) (node (lf 105016045559963) (lf 131956428636256) (lf 105016045559963) (lf 105016045559963)) (lf 8855378520966094717072) (lf 69826572574799))) (node (node (node (lf 630813) (lf 69826438225983) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 15436128358) (lf 26940786663461) (lf 26940786663461)) (lf 11806208974138999439392) (lf 120960977551514)) (node (node (lf 30238247673875) (lf 3277079) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228259887) (lf 1187940) (lf 4228259887) (lf 4228259887)) (lf 7896134315035445444742) (lf 53332555800609)) (node (node (lf 120409073885339) (lf 3375425) (lf 120409073885339) (lf 120409073885339)) (node (lf 93694038668630720082395158) (lf 139650191573046) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15906513101) (lf 62129454243913)) (node (node (lf 123705863954589) (lf 3309933) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738221977645) (lf 1015928) (lf 35738221977645) (lf 35738221977645)) (lf 120960776175764) (lf 16040911055))) (node (node (node (lf 253959) (lf 141304358904033) (lf 253959) (lf 253959)) (node (lf 101716168319113) (lf 1105972) (lf 101716168319113) (lf 101716168319113)) (lf 9445602264933595480224) (lf 15101305037)) (node (node (lf 100615985488019) (lf 3424547) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 109961363914776) (lf 16040583343) (lf 16040583343)) (lf 128106595147973) (lf 9445746397716005191888)) (node (node (lf 6241361941) (lf 3162443) (lf 6241361941) (lf 6241361941)) (node (lf 66524279136309) (lf 12885721152) (lf 66524279136309) (lf 66524279136309)) (lf 14966989007) (lf 132506789404841)) (node (node (lf 2886000675) (lf 3539315) (lf 2886000675) (lf 2886000675)) (lf 35738356244527) (lf 122060287959238) (lf 132507192107241))))) (node (node (node (node (node (lf 286739) (lf 132507192074449) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 3375485) (lf 11208532131) (lf 11208532131)) (lf 69823350956087) (lf 1777753)) (node (node (lf 1302673) (lf 141304291786944) (lf 1302673) (lf 1302673)) (node (lf 8560081976655523119240) (lf 12885426183) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033730115) (lf 53332690034767)) (node (node (lf 7895918115861830975622) (lf 3309861) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 126454038577176) (lf 35737416605737) (lf 35737416605737)) (lf 128107668906183) (lf 9445746396616225063072)) (node (node (lf 12684861595) (lf 3211601) (lf 12684861595) (lf 12684861595)) (node (lf 66524279136281) (lf 139650862661696) (lf 66524279136281) (lf 66524279136281)) (lf 14966972615) (lf 128108541313192))) (node (node (node (lf 172037) (lf 1007715) (lf 172037) (lf 172037)) (node (lf 94569074278532) (lf 1106053) (lf 94569074278532) (lf 94569074278532)) (lf 106115691372719) (lf 14564384969)) (node (node (lf 1450129) (lf 3383707) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 983047) (lf 837765199746654370) (lf 837765199746654370)) (lf 11953832472922519257092) (lf 123710025195735)) (node (node (lf 84122774184073) (lf 3211569) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607913) (lf 11275272232) (lf 132504104607913) (lf 132504104607913)) (lf 1486230763086635074) (lf 13134568226422339960868)) (node (node (lf 6375596059) (lf 3490139) (lf 6375596059) (lf 6375596059)) (node (lf 105565532897448) (lf 14362312790) (lf 105565532897448) (lf 105565532897448)) (lf 114912858317001) (lf 68727060930605))) (node (node (node (lf 79790579942186610048679940) (lf 8523833435) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 13422362629) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588483047582) (lf 104576584825608357357961242)) (node (node (lf 1220629) (lf 3326223) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 12885426193) (lf 15906218155) (lf 15906218155)) (lf 98531217785703672605851654) (lf 9371954918371161194702)) (node (node (lf 50029725442067) (lf 3178809) (lf 50029725442067) (lf 50029725442067)) (node (lf 33538930286629) (lf 102266795671606) (lf 33538930286629) (lf 33538930286629)) (lf 6241787981) (lf 130857454854310)) (node (node (lf 53328528793629) (lf 3424613) (lf 53328528793629) (lf 53328528793629)) (node (lf 855787295844155546) (lf 16107044964) (lf 855787295844155546) (lf 855787295844155546)) (lf 5839151123) (lf 13503584176538181550126))) (node (node (node (lf 1679505) (lf 14093884496544365527102) (lf 1679505) (lf 1679505)) (node (lf 89462576903014139050622984) (lf 1015813) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197744817) (lf 53332555816989)) (node (node (lf 47832446984211) (lf 3195163) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449468967) (lf 983057) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 12986944727638820388896)) (node (node (lf 837756402579759250) (lf 3178821) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579116744491030) (lf 123157785346106) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1695823) (lf 62129454227529)) (node (node (lf 123705863938201) (lf 3342703) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810925) (lf 52232775720983) (lf 140203773452463)))) (node (node (node (node (lf 1204357) (lf 141303419347153) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 3473789) (lf 1351717) (lf 1351717)) (lf 69823216705591) (lf 66526426882121)) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 14362001415) (lf 1400875) (lf 1400875)) (lf 5570617411) (lf 69825498701911)) (node (node (lf 18143619768341) (lf 3309863) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494582086001678942224) (lf 139648178307096) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107668906181) (lf 6913024067)) (node (node (lf 14832378013) (lf 3277139) (lf 14832378013) (lf 14832378013)) (node (lf 31339638497305) (lf 13422592072) (lf 31339638497305) (lf 31339638497305)) (lf 1712209) (lf 15906463915))) (node (node (node (lf 1220741) (lf 811059) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 10200743941) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117023) (lf 119311441666201)) (node (node (lf 1812111379) (lf 3293449) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 17046683655) (lf 4094009387) (lf 4094009387)) (lf 13758931139) (lf 123710025162959)) (node (node (lf 119307817394327) (lf 3375413) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691421747) (lf 12482723892) (lf 3691421747) (lf 3691421747)) (lf 14698520779) (lf 61029942616135)) (node (node (lf 10805829787) (lf 3342687) (lf 10805829787) (lf 10805829787)) (node (lf 33539064487963) (lf 126458467762266) (lf 33539064487963) (lf 33539064487963)) (lf 132505178595529) (lf 16175177933))) (node (node (node (lf 6198790635083801870468) (lf 1711436586065690716) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427555) (lf 14630469637) (lf 127005338427555) (lf 127005338427555)) (lf 35738356260913) (lf 122610379350219)) (node (node (lf 10182728842672787832836) (lf 3178773) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12684992677) (lf 14362001425) (lf 12684992677) (lf 12684992677)) (lf 118211393167559) (lf 9371954918370892693662)) (node (node (lf 10404224882845128286226) (lf 3391803) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782356) (lf 119858981978166) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315628109) (lf 130857387475110)) (node (node (lf 35736342732825) (lf 3408231) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738222026805) (lf 131956831289446) (lf 35738222026805) (lf 35738222026805)) (lf 1810649) (lf 16175194287))) (node (node (node (lf 1417373) (lf 140203773386943) (lf 1417373) (lf 1417373)) (node (lf 101716168335525) (lf 139271) (lf 101716168335525) (lf 101716168335525)) (lf 141300197728433) (lf 68725987057693)) (node (node (lf 84023517546408279848181766) (lf 3522845) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819243183) (lf 17046683665) (lf 12819243183) (lf 12819243183)) (lf 48933703852101) (lf 141302345490641)) (node (node (lf 1946378261) (lf 3211591) (lf 1946378261) (lf 1946378261)) (node (lf 101167352037526) (lf 12483231802) (lf 101167352037526) (lf 101167352037526)) (lf 7449747535) (lf 57731139051561)) (node (node (lf 8264866511433774596240) (lf 3457393) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105565801365676) (lf 47834326425623) (lf 62129856913489)))) (node (node (node (node (lf 1335431) (lf 141303419314353) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 3383707) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672799) (lf 53332287234073)) (node (node (lf 1695919) (lf 3260675) (lf 1695919) (lf 1695919)) (node (lf 11745468587) (lf 15033171975) (lf 11745468587) (lf 11745468587)) (lf 13624713411) (lf 52232909938767)) (node (node (lf 48930482233367) (lf 3457321) (lf 48930482233367) (lf 48930482233367)) (node (lf 106114751783085) (lf 105564391079976) (lf 106114751783085) (lf 106114751783085)) (lf 7969930299079227113608) (lf 57731139264549)) (node (node (lf 8117414157133615939732) (lf 3424599) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023593) (lf 13422788680) (lf 66524816023593) (lf 66524816023593)) (lf 62128917192783) (lf 130857723052202))) (node (node (node (lf 188423) (lf 8121024600) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 425989) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866543) (lf 123709622395033)) (node (node (lf 5570224147) (lf 3260685) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 11274616849) (lf 7315267629) (lf 7315267629)) (lf 47833655337027) (lf 140202833862815)) (node (node (lf 7969714099905612644488) (lf 3506485) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959873587) (lf 14630469684) (lf 3959873587) (lf 3959873587)) (lf 14698504387) (lf 13208364209916567371814)) (node (node (lf 10671579287) (lf 3473761) (lf 10671579287) (lf 10671579287)) (node (lf 94905178115550791936065562) (lf 139652607492186) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 132506252353741) (lf 69826572574823))) (node (node (node (lf 368657) (lf 1711436585126035516) (lf 368657) (lf 368657)) (node (lf 8486285992611741450374) (lf 819205) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11806208975238779568160) (lf 122060556427466)) (node (node (lf 10537345173) (lf 3162391) (lf 10537345173) (lf 10537345173)) (node (lf 1433647) (lf 15033171985) (lf 1433647) (lf 1433647)) (lf 127007486173379) (lf 53332690051153)) (node (node (lf 120407194837147) (lf 3277119) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499191) (lf 131953610063926) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 57731273498697)) (node (node (lf 87045020344130017658339344) (lf 3539303) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 68723570860085) (lf 16107110512) (lf 68723570860085) (lf 68723570860085)) (lf 14832672917) (lf 140203907735759))) (node (node (node (lf 253969) (lf 1153061708313116862) (lf 253969) (lf 253969)) (node (lf 101716168335497) (lf 11274616839) (lf 101716168335497) (lf 101716168335497)) (lf 7121298999747529801888) (lf 123709890977949)) (node (node (lf 100615985504407) (lf 3293473) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 100065759117336) (lf 16040452267) (lf 16040452267)) (lf 99135754527527676485877768) (lf 123709890896033)) (node (node (lf 4093911069) (lf 3408201) (lf 4093911069) (lf 4093911069)) (node (lf 35737953558581) (lf 117660629778496) (lf 35737953558581) (lf 35737953558581)) (lf 7449862223) (lf 66527500509225)) (node (node (lf 2617548835) (lf 3424627) (lf 2617548835) (lf 2617548835)) (lf 105565801250972) (lf 12617996333166656798742) (lf 13577312605488510992432)))) (node (node (node (node (lf 1597603) (lf 8892402629997261095088) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 3506559) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691405495) (lf 12691900407449987498008)) (node (node (lf 401425) (lf 3350935) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 15435874311) (lf 102816082649251) (lf 102816082649251)) (lf 42336097181763) (lf 69825364451359)) (node (node (lf 48932092846101) (lf 3260715) (lf 48932092846101) (lf 48932092846101)) (node (lf 132504104607919) (lf 123156577386536) (lf 132504104607919) (lf 132504104607919)) (lf 8560262142083443753096) (lf 13134568226422340206660)) (node (node (lf 4228128799) (lf 3227993) (lf 4228128799) (lf 4228128799)) (node (lf 106115288719529) (lf 14362116182) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192777) (lf 68727060930661))) (node (node (node (lf 1237127) (lf 66527433523256) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 12482723845) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7084410014100092207262) (lf 52233044189211)) (node (node (lf 10134659219) (lf 3211535) (lf 10134659219) (lf 10134659219)) (node (lf 90673421238059478307651620) (lf 12214255633) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630687899719) (lf 140202699612367)) (node (node (lf 7969822190145161560200) (lf 3424567) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538930286643) (lf 16107044916) (lf 33538930286643) (lf 33538930286643)) (lf 5167996997) (lf 131407277777095)) (node (node (lf 14966579351) (lf 3309923) (lf 14966579351) (lf 14966579351)) (node (lf 103916399583387) (lf 15033368672) (lf 103916399583387) (lf 103916399583387)) (lf 8855446076609906966672) (lf 69826572574767))) (node (node (node (lf 630829) (lf 1720444884832075870) (lf 630829) (lf 630829)) (node (lf 31339370061863) (lf 16107044869) (lf 31339370061863) (lf 31339370061863)) (lf 106115691421873) (lf 122060489179290)) (node (node (lf 47830433718291) (lf 3293463) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449485359) (lf 15435874321) (lf 7449485359) (lf 7449485359)) (lf 8486430125394151096454) (lf 12986944728738600517712)) (node (node (lf 102815008776339) (lf 3408193) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579666835947558) (lf 105565599039546) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14832738501) (lf 62129454243881)) (node (node (lf 106113677910169) (lf 3342701) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221977629) (lf 17046683768) (lf 35738221977629) (lf 35738221977629)) (lf 1761367) (lf 16040911023))) (node (node (node (lf 385055) (lf 141304358904001) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 12214255623) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933327044768) (lf 15101304989)) (node (node (lf 118208171532435) (lf 3522851) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651750) (lf 117657945423896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 110514274869385) (lf 8302034753247350751392)) (node (node (lf 6241624093) (lf 3195211) (lf 6241624093) (lf 6241624093)) (node (lf 35737953558569) (lf 126456722931776) (lf 35737953558569) (lf 35737953558569)) (lf 16040730831) (lf 128108608430249)) (node (node (lf 3422871587) (lf 3252619) (lf 3422871587) (lf 3422871587)) (lf 35738356244511) (lf 122060287959190) (lf 141303419363565))))))
set_option maxRecDepth 524288 in
private def p2314786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x214a6bec21b06a9264e4c988a713621b826bdc7db10e535e628f8acc9aef03942f94d758f6a1cd26a4c0a701460dd41c38d489ae71d5441e4d7184a21d3a6b7c2510e95258e05380a30ea21db41468ab8914b22944b14d6d8d1e217a6b5c33706c1302660489c69ad3167c3fa4d678b3e1fea6b2c755106d358e1ba883a9ac3129438f4d5f8b8a223a6aec0e51ab70fec1b04891940a2242615cc2b0109356615c82b308b9306e25f859f0fea27a450b8c1a9aaf0cbc1b04d45814e02941c6837d1a8a2b226aac0cd069d354e1e784569aa30e3419883cf0699353e3bf8acc9a9b1dfc3a24d4b84960dca458c8b100c13526145824b1581309e3bf839b1571223e4478c269a8f12fc2f84d459582350e215847e9a830f8442949e5810a1f1446289ad13c934fe05d815087e3280c4be43ef87e201bc1f74d3d8e121f245e84d3b9082214c50388a7142a305a69cc39f1a6f092c1454d358faa34ce12787469a630e7c1b54d0d89b63432697c7d5104534b60d881bd08f921e621687d910f134ae3eb85af104534a621588749a4f0e94692c1eb0279348e31b87049a0713443a249319a0624c2690c6290c01347e3e487449a3b1dec3a34d1b845609aa68cc84710c5345e1c6883a9a2b211c67f4d13899e1802688c24306dd343e3a8874a92f727c44bd4d0d8fa61d12685c40f199d342611587469a0f213c682cc77140d340e50589149a03285c4e14cff880e218a67ecc650be133ee500899699f3285c4c949c998ba270a451c9c910c2228c50e4cf7810a106446189e312ad33d625f873499e71e74678c28f0f29046608c8a63146e33be1c9883a996f235c50188f0935f15b465b48c7935e227e042889f118d33b61eb83b499d7170c3428646999b125426f4119999a292c08c8a6299d31d8c41c411981b6186c523811918c2134c52d88390eaa295a673c7c110bd339666f885299c7134c3004c6f805600a46374ce1873220ea66fcc09126533763db8cdb8e121cd266cc7090e71335e38487b70ea61cda66ac41f06d9334e125874699a310d41e24ccf8d1e218a666c61314c5332e4af845c99931b0c3f28870998f134c3a24cc590be330e63b89b0998300a4013802502460d54470ccb511c132fe17c8098997b12d439a4cbb996a257a65cc6930dca32de2b7885e996b282c4984cb38ec220f2658c6a70bfd271650589c491c726ec4714caf8d6221d2656c4d30c0532ae49d8a1712b932a649288e59406239264dc6831935329e0e08446994b218c2bb8860917f02140a888bf11cf28144734ca38f3e1d4c62d4ca1993624ba64fc5f10aea217a64ec7bd10bd326e4538a1510c53266193847e992f1ad464ac7e110e1324e1e88852922f228c48b4c91906624bc50b89f2991f1ae429a865e991b1a0c42f4c8b8eb620f2644ca0b1411321e125836e990b1a0c4314c838d0617fa640c6250d6217fa63fc7cb10e131f629b865e98f719cc32c4939914a24e263ccc4b126931de50b8a1498eb1aec302489991320542639c66510a531c625e873498df1c24391490d93fe2432636c7c90e8d31ae1d9894d914e2532634c029004e0d42633c4d318c131964cb8a011435318e269874a92e327fc4b84893810a224c45f46978b861a5c26185f09127224c48d829098c3189c300491f910218ac3588704913323ac44c891f0521317e19883d70699317650b89cc98b71c2439048a1865e285450d88a7114224bc4ae893f069e115c087836098ab162462a4c59854a1e6a62bc7c90f35315617e809898a7155c32e4c4781d2039c60749d393e2274a616cc2d178130be21c86c510f530b66168c2f05460a9414e8ad915322954420884317862eac29b85350a5e008404c8075188e059421c8195078931461e281c10cb1311e6168c2f05460a9456c8a9914aa21044218bc3175614dc6238021189f059432c4c4d88460f12625c8a3139130de0728360986b08d41af4c2d986e30d461782a3053a2b6454c8a551782210c5d5816302ba311c61680750cae31262b18792986b312432f8c34989330bc1518c3515b22a6461b8c478d821afc04c4c458eca31061c6883898731f2c4394c2f95322b646178bc3188230b43cd8c391782210c5d585350132310e21b83ca988330bc5e18c3908720f2a61ccad91532295461c8187186a058c61d8c2d186d30ee3ca879b05a6155c03a4c3995b22a6461a8163078630e43cd8535178202644208c3a987f18bc3004c3d85f2083261dc437178530e60dc8ad915320bf404c87e1186f30bc5e14c35975630ce4218bc098630e346004c2f90822f02616c7e30fc20262615c8bf18530184459c8931165309e446800c984b14dc3cc4c23801a01844468a031161308650b893a983f1d943904c1d917a280c4c24c1b939a1cd260cc5350d7e195a60bc40f10c130563cf8c1387c22142608c4d30bf9303e11b8239181b00340428891140a22fa605c8bf010930264508a0c980f125c3c94c05874604f2601c0fb0c0130063ad883897ff092c3a54bfd8eca20e25fdc38310752fe63ad883697ef2cf43ad8b3e97eb0e345a44bf396922fc61cb8b1297df2fbc5ce861517112fbe305860f17192fb65a5860f16992fae5f48b49071a2cb25f4c37d07062cc25f3cbe517922f443a98bd697cb2f945e2875b178d2f963aa8765179d2f8e5cf860b1771) (q (ReplayFast.packedGroup 6 0x249a4b5c9ff12d539a616e82db06bd399e15183c29aef20c46bb4969940a25a2732c209044d398e50a87f69cc3210c332884e9413282c50488509cbf1f6c43d4e5d846e1c4439b4e5b8b661bfa60ec5a3183a021272cc2a50785395e1be88389cab1aec43d4e53835e060c0f74e518f3e21426e0c79f1c9527366e089cc9c9f14cc24d4e4d910616e44114e4b8fee39264288e47991227aa722c3cb0786061c61d4e438e421c9c38584a69c83092c1b54e3f866e103c1da444388022d22220c4430126110271ec761106d05de50689b50cde214c0bb86e09c77105c71cc6a310c538de415882f1bf6218271ac43318a91a3634686e50ad617c2719c46b08c20daa718c755107138be2148e2d81ee0db2715c55d0b7538a61bf833707f60d7a4fac9f5106532fe0208cbe9c4f1f6421b88729c4b0c743ec88229c4710f443a4e2186620cbc5a34e1f887a1b1443a4d838436360c6804e1d9552026270cc1bd0c0922f650188bc9b0731e41a649c98e6a272438f4d799066360c2f840639af2018c6fa86731c322ba270dc87b10e210944454e1995b2385e30588369af32b7457485d50b9e35e24f0ca0313c1385604280eb1186278c46e4e1386620d32708c43506e535b64208d6c9c1f21044274e0d8ea61c7a705c767109e38266048720938f28044e34df59bea2ba26fdcdfb1439381e2038e01865e35041bb8dfc9b3f1c243ac8d9e9bff21043cf8cdd1b92213a6fbca0d12f328044bc4df595a2229c05380a31c0237fc6fa88370ea2368c6fb8ac915c234e455c8777159a38163138c109c0719cc0314dff80c6229c30385ff01f62ad430c867315b137d66fa8dff15c138065608dbd1c0237d603188a70ce62b646fa883a9c032b845608dbd1bff37dc41c4dfd941a24fc1b0494592ca25126fdc9d30e6937e643e8c7e9bef1d5456e4df58c0e18546088acc9be72ad407d8ac09be30fe423e4def803a136408286049bcb181c41b4d978f6a1e526c7cac11b7a20e26a7c82b10c1274625f85f10e6a26664e98998932f18246cb406395d22bb445380a90b9e029403180670d021c1456e866115aa210c6f28ded15ca1e7c4278a0d1402274405380a30eca265c5688da31b7a2b2456088811b1e2bc42fe8ab5096a0e6c41b8cdd1572186c5708d4f1a71265e56e85cf00c6019c34088a7015202943828de51bda2b943b28aed0cc22b54421879f109e2834500899706ea028c2e188370c1e184c5668ab5027a04fc06d85d70a2e2af425a838d0bf22b2434c888115e137b64418ac915d237ae1c68abc9bcb2ba46f28751114e02a42e780a500c6019c340870515aa2bb44218add014619846bc876b17fa1d542eb8acd15ca2b8428e887d096a134c5788ad10d32170c6f4884f141a28044cb85f10bf2184c06d8137156937a605480a70f3a379e3e4881e9bcb20e45744de3848a1d1a6f0c04504d536266de8d891581377e30d883e9bbb27c44f74ddb880221826c2c0e5070235dc2038d8506c1230646080849bb31f2c43b4dd78c0e20ea4beca0312fa149a6eac7db10e1374e3a888369ba31ed44104d498736352455c49b9937626e26d7c2a5079536ae3e5888a914f2ba44538abc9a8b21141eb88529927036c2f948a799262b246d58ad1114e2b946d780a7014637341ba837d072235145608ab90dd22b6430588370ea21d6c69c8ae09927229c5728abd071a373261cc8451925229e6d788a715d221fc56486e915b236ac5688ce1156a182c05280a31ac6173c2ec813e914f36bc6d58ad10cc2229c5648ae90f9630e26e7c83b07322ad261cc0a9014e30e44114db5886a21ca61cc751106e20e43078397159a1e0455c4ac58c2620ea453cc3915822bb405480a7014a01940318abd1b6a21bc2128821158a0fd43ce884507ae120445388549b6b30e45608aed014e029423f847d079a36d4453c8a715d136d605480a71ba2215a453c375140e229c6da8ad510761aac3058ad8987310ac61c4db59086170c6da8dce9ba31e743e588209b9f27cc419832f157936d63e583750152029c41187511b6a2b346dcc60f107936d63bd8ae10e122b726d7cdab0116021c36786730da136ae5748daf1b6a2b046d58aed15e21a0c3308dbd1b722b946e6cbfd15b936e66dc8dcb8ea220e26dcc8410152029c6dc4dc998ba281a6e3c8530436284c6e2c939069936be6d78ae89b871fd450aca151b83285c4f44daf9b561ba456c8db5158222246de8daf107620e430c8ab5074a2ae46dfc76d15b936be6da8ac11b7a20ec30c8615156a36bc5664dbd86fa2af26ddcd0510a536e641288230f3a1ed46dbc84f1a0a217a6dacae90b9e175456e8abd1b1220e46bcc0a901461d443b58d789b671b844298db1991226ca6d7c62701520294051813d027e17ec6d6c5d70a2d36ae358806300ce1aec3404da98c2a369e3b888369b4b0cbc1a64d75896a35d26d1c0a501460dd41c1839915822ad407d86290279368607d8d2099c318646704d018436316a49dcd011275367e10d87229b3b1d9441b4d9b84ba1fda6ccc79d0e3d365e2cf86de9b2b0d7c50d893f940224fa6c9ca1b1b2328044e84d8f814a028c6c6c0fb074204f26c4c0a501460dd41c98d889b171ed43c94d89956a361e07d813c9b0b266c4dd89429b07265450589f49b0302940518375073204f455a4d7f879a) (ReplayFast.packedGroup 6 0x2e52771c4b10a2d3b862568516951b33745464edf837e042a76ec7690ee62f2276dc0a300a13b6676c8b1307022bca76cc39506fe2bda76bca6515d201d2765cb2716de2d045408bc89ccb2ee430c8b049b072ee43328bac99bb2a945ce861316052976453867914b92ac6080836c955b210c4228b6495530b043ca4aa58c16186457f4aa193ee182c4ff4a9d892e12bc53a4a99908a35144278a958f3e2cea548c7470e9e141c3c44a8d977e2e943068b0a951300bc01985dc950b2ce459a860b16812a061eb88450f3e298466f885094fb197453a807102cd29e602180410e9d17be2f7836294eb1e4c50b87b294e32d644fa820b06d529a63b9883894c3086c62f4a5d8c9e19ec50b807494a3067445e4a4186620e2410d834c944f14dc24d4a178f260b1c3cd4a0b866e0fec1bf823506be32ac22a4a058432316a4f7c6e313de1fea501c7591b0528063a98cdc8043298401049ff949a27fa4feca4513f927ee51e89fa93f329a44fc49f794aa27da4faca6513e927ce53689f293c729244f149c1947227024dfca31137d26f652e89bc937729644dd49ad946a26b24d3ca41134d269652889a4813328b404c495b945a256a01ec02d0079026e0188e6480a70bac7654051805a014a027c02d009d012e0168050806b026c01a40478136011a024c09b009500d601a8048808f00d4023404b806a012a04cca270131006600c8098802f005c04c4015802a0262010caa5004127fe548802093fb2a2401049fb950200824fccaad004127de54c802093eb2aa401049f3956200824f1ca8d0041270653e8020937f29d401049bd954200824ddca9d004126b653c8020934f2a1401049a5952a00824adca710041023e0478020811b0234010404380860082020c041004100f601e802081230244010403f807e0082030c95b00c100364ad800c925b256c496491192b62442042c9ad0109226e4d6889a91ef26b447b48df935a237a457c9ad115d22de4f188b6913b278c44e489793c6225a4c0c9e3130123b64ff88ec912b27fc44a499f93fe267a482c9ff1209236e4ff88da91a727fc46948ad93fe22b2389ca050e2525fe502897e9237281448d4903940a240a468ca0511a123e650188f892ab280c4aa491994062462484ca031211235e50188d6931728044c548cd940223324d1ca0b13e908165058204817b282c05e499b941626924a7ca0b129d248e50b89229193285c4644965942e268a15fc965057d232e4b288ca830325940c0495392ca254a462c9bb1189230e4dd88c2932326ec4d3498f9376266a419c9fd106526364fd8832931727dc419492393e620ca47fc9f910651c4e4de871291fb270438948fb937e1c4a2e6c98f0b9923e64c585cc91df26442e648ed931a173215fc923057d081647d8204919b23f410248cb91fe0812464c8f9040906064778180918b23b40c040bd919202f2461c8cd017922ee46580bc810b231404248b791860212030c8bb00c122d645a8060913b22dc030400d913a003244dc89b0019225e44b800c912b22540064dff8ea637fa450c37b11413b563078e3c9c171e7c70549c98e122722623c037188d303e01c8c0e9bdf00646f7488d80522232685c8491a1538d60218e349c5f0e847174d018eb2340243cc87f10f13b4e1be883a9da3182c68b40ed806e03b2188c09f06210c3e04f830e8627027c18941d7813a075a0ecc09d03b1033e01380ce982f212460b430d813e0c3210fc029043d0886014822081d700dc07540ef806e03ba11ec039047908ee01c823a847f00e411f44c580761312263c03b098d129e01584a6895300ac25445a181421682024c0250091011e01280468b4b02842d245a38142168a025c02500953b3e4208c129d9b21044304e6585863992765c0a71d9538ae0548e2a999b010c66644e38086138a26ec04309b9138602184e089bf010c26f4053807a014a2e0c0a90b8116ee05485ba8b7f02a42df45bd815216f206cc02f01b10cae053832a8653029c19441ed814a07b20f9c0a503e5013e01e804e80a300f402841ef814a07ba62ac04318a9041601f8104820f00fc0834109807e042212ac04104a9042e01f810a865b029c1964229806208a20f8c0a503e10966020825884af010412b44b3806612ca113c031044d089601882249ca70294729488d8e121c3c388800d0442223450189009d970b041964ec983aa0e2c22b4ec780e60fda762c04d02793b0e26d874e9d831d5472b4ebf8a6a1e4a75ec1e509013aee2c5857d10453ae640e857f10493ade27387f49d6b1dac41b4eb38c1e20ea758c5350cad3abe29a87dd0f253ab6026851c9d5714d42c64ea98eaa39e2753c37b186d330e6b68cc30dc93a9634186fe9d47013409f4ea1869a24ce50089329d3f186441d4e9d830611ea74dc61510753a663098cee9d2f06ec1e24e958f5e1ec403a48bd917a0212749c52b0f253a4627b84f9090a12a2747c66f1d1b0fa44294e8b85d20b9c1af4e89882e3a1e34a88629d0b03341f4834e9d0705f41a74e818b021e4a45cc061135a22e273fc60f106d39f634c8e7b8b8617c273cc615106d39de40e855d104527c62cf8dc31ad927be4f789f1136d39d664489949c9339243fa4e7390822142738c6a70bf939be2698d4c9cdb186441b489191220032735c375107122ce18680611166))) (q (ReplayFast.packedGroup 6 0x24cc6348e131ed60d3c53082111172227446a88ed1792186406780090166262c41c876311f523b65308d3e91c7033c58580b3015a18a42f98ba4915f2b9c7c28ada806b0cc401a88af004e0094531811918d21864090c93711c60482457c035115e3a7c553423f9fb608fa457c03514360f5c6a28e8f0822104c1d688af021a19b442886190daa2a34772885f0f6a2f2476587ab17ae30a46058ce71f862f42457c63b115e24d448b892f12a20f5c4288d450cda1984747883b11da23f4488c7ab179123f650d885f0f6a25443ce84010822103c209863b066222744758795051e0edc0a88fdd0176248a476c41108260cc41eb86830d26302c61482b11f620eda457c9511a8a19b4747841108260cc41eb8e131ed63f6c108823f91723f441db4035806a08fc5858f85160900d6457803504ce298a457caa704cf182c41d4035943635b43da868f1a8a19b41eb88511d1e100420884130c760eb4457860b0c122f24765821b14c21eac49a8c29122e22ac4938c0b006a0c44673826d04ce2f443a88d08915f1a3c4a884010822104c1988fd51fa630a47b582b1125e0edc67c815109e3171c05a85f2847f08fc5d28f85173d08fe200840f07f213c411f8a871ede29fa278ca431ede28ea11fca1b12a2351433683d710a23a3c20884130c760cc44768fd70daa217c11f83b7056230a445c8c0b124227743de82910f5a080c6488a60847f217c2008411081e104c19883d71fb624d4497891712463f7410b87ab056e3f7c0a8800700123f8467388fb11fa22bc488823f09e13f8604288c111f622b439984f09fbf23a447588ad121a22dc67384f1040208fa7eecc29117222744858927181627744758ce70f7a054418887ad000e086c38a823f04d13f6e1988f6b069e227405788eb02a13f5e2078fdb082610442008e8f07ae21446a2866d1fae3f4c61487ab1a7f20ec5e448ed9a8a19b41eb88511d1e103c4768d3f1fb72d647c28b5291db286c4a88d450cda0f5c4288e8f08220cc436a88ed076e0ac445c889d12420a447ecc00700161732476c411081e104c05d815111d223ac456890d11da22dc44e800b19ce085c7b582b7047e24d448b84f184d2099c27880349a7f2544200841108260cc47ea8fd71fa630a41588d3f076d3f4e50d89b511e63f4c6054fd78d063dea7eaca1b136a23ac47288b711e21a4c7e9c9af03ae1b927e8c921052131ae7b582b118d624ba6cbc28f1b2d3f3e0fc82209f9b274c47f4c9f8d42327a7e5c6a119fa339a7e4cf6d16353f1e14883b68adf1b8442f86df038a15bc23d847f117a0b2c47883f502d6075a7d6c6931f593f1659f87b716793f0e3bd8cc69f83134c3a74fbf8e1a1c2c4484fbd84160a9a7a1c4131e853eee49e8a1906c2218c641c0db19053ee65c383fb16b93ede49189c30e413ed6625872099c718bc6714fb38a6a1e6a7d8c1410cb13ebe16f82e704d1122e24589a29e830d847458f4101d93eb64d786de9f571edc5bf4fa98b3a1b8a7d3cf4d1e7a1b827d2c7f70fea0c0c7894fa385361e527d0c1b508f93e7e00c801500813e761a7816f07693e6e473891b05220edc05781509f330c043fd44f9808a13e27cbc21b0e4d22fe17188be9f2b134c3bd8d1e9f270e447b5c3311ed53e467c58b429f1f172c44a4f8d872e20e27c5cb291f132f745e58f8787223e163b688389f0703ec6334f819e5620e27bfcadf153e30aa7bec777171d3dee3148f7981f617fa7bbc5c9134508be119822f181916662cc86de9eeb354413284549ee738146338cc70b1606fc366430b861611527b8c39110713dbe1d08f6d81f60db27b5c3d31ed3085c1a64f678b9617240a58c0c9ecb319442f4f63914a28827b0c93f1e453d7e20783609ebb268c7adca1910bd3d662bd85ba9eaf104c2088c2a9eab033c44b88d49ea7036c1b64f51829a308a7a7c8d311693d36050809d0dc9260647589810a4d3d2e5dc8b9f0d0a2eb256acad50032005400b89a494170c2c505497d92fa259a7a4c33113453cd679a814e9e8f21244258bb69e8b1c442634f43882238527a0c8db11813cfe4d18a18996f06740a4814d03ae32dc0754f3d83ae227447a4f3b966e1a1459a4f3991e6075a799c70b1e653cde47881d6994310046508a409e6b239c6054f338e1a3032798c5c30be53cbe41d8f2d9e5a0e5c1c68b109e5b2c5c1c88b309e573cac1c2839116593cae588837d16253ca61c8883a94830f3c5204f279092211c5b24f259e4a3c9c5d5869917393c9e344868f17353c965e18ba90d0a2eda791c33706bd3c8614b87969e3f2efc3328bb29e3b1b0c36280189e3715f42c3851c9e330fec1e884549e2f0a947224f158c162c6a789c59d0b2e30aa788cd6517413c3e58f861516313c365e18665176d3c2e5e6876d165507be0da81ee9e130bdc17d820c9e0f093c3a74f05854a3a543ca4f039d2a1e4a780c0970b061e6c50b82a69dff1dec3a24efd8b0e160c24d4efb808600fc3004109837e042277ccaf91dde2bda77bc1d50dc53bc62c384e28887110c7784ef58802103c5a4444390c63bbc2214ef38376059a778cb5f19fe2d1a777c40f10c53bb62c587e90d97024c36746c78d9602543634eeb812202343674ee9900a202c3c94ee7908a21045b94ee59dca3b9c30a861b16053b9e5c6861915f93b965df8b0b0c2e) (q (ReplayFast.packedGroup 6 0x2bcc7f188370c162c6c7bd8f6d0d7a1ae42138019002a3f9600b89ac9fc70ac47f280cf06a607e47f14fe5800e02bc1a98fe38e3608827efcb271faf3cac1c98fd715e522fe5198ab706620f5c45788bf10c6286c50c89331912253c709834f1a8a0ed41d982ad03f202bc33688b9113a24844758fdf02a122fe4578a77156e0cc41eb86950d263f8c5068a071266253463b834f076a0ecc43080af117d3f8e6a286d510762c9a660c33107ae0eb47738cc106f20e441c7859110c6286c50c8933129e0ed41d98c8906620f5c1d68ee71a8a3a3c428866d05623f865318ae7116a234c5e4821b06a602bc0674fdb95d23dec7b686bd0d72109c70e4f9d802e27d22c8cb590b222c2a660c899115f0cc41eb8f9c913318ec19883d7198222644574f4f8c3233ba457c63b06620f5c6a288510cda31ac4578fdb1a8a3d3c36a8a631da628ea660c63b06620f5c6608899941a281c499894d18ee384c7b5834f076a0ecc4308863042202bc17186951131330631d833107ae3514428866d18d622bc6608fdb90c6286c50c8933129e31a470983b5076622c41088fdb12323f7e03f8290998335141eb86830d1e1b5436c8f4f1982292c7bd8a2e9e9f351436a8f4f10762a9a7cece8f141a281c499894d1f393d3e349869506620f5c6a288510cda31ac61488b9181627747a7886114362864499894f1fb60ed27a7c33107ae0b8c3df83b30f5a25444998a6098d70cc46354d099e9e033a3f7c3ad1f223b9c68487ef164d3dbe50889b90dc116663368598997307e415682908fdf103c58983f91faa0dd41c98af31f66103c5898af31fae100458b8a77156e104420983f9075a1a345068a07142233ec63b89b9106e217c2b7866d0cde3db458d84ed89da32e42ba81d70bee17c447885c711ae03aa276c4010822103c20988b7113e23d44c481d70dca1fbc2d184ed0bee17c405b8f428d1b2c4c5798fd714ee28cc55b833107ae351474788510cda3f7c42f8a1b143e24cc67d89b91eda2c6c34688d118520aec7b7468d91b223cc60581d70d193f7e7478b1315e63f5c53b8a33156e3db458d8fd318521eac5904fd391b23f4c6058cfb0aea3f762fb85f1016e03aa7ebc6830d1e3dec58d4fd5881e2c4c20083f91fa33a7c58b8af3074220ec7d9c60b1f913dbe1a98f6f019d3e6e60488509edf02b42e385f2847f30a411f8c0a8d1b1b94346856b0b8e03ac2fb4d099f220eb47738035071e0e441ba84010822103c20983f906620f5c5318a6515d22a9c5738b5917062c2c2c88d091f3628345038a11138e24cc4a68c771372217c3da8a710cc219e433d8f6d1f6601d45d2805d0c122e547b7889f12da26245e4821b06a605d437185a31dba1e7c7214fb3871e0e4458584011706103c5ac83750822104c1fc83ad1fa23f52538c60716b22ba47b68ba50c122e545e4821b06a6031c2ee84ad1c5e0db41b580f314e227d41268fb3002d3f562c88ae7154e2ba45328a630cf219ec7b68075174a0aa43048c29172a3dbc6054fd18a76017c1c8840f16b20e3c5858591126610045c18ae7154e2ba453283750822104c1fc863b06620eb433d80751eda2e943048b951ede23ec1a9821b14853dbe42f87bd17ae1ec47b748fb916e23ec46a8007019d3ec619288249f37103c5ac8b0b0b2210045c18ae7154e298c208841307f20cc41eb83ad1a8a3a3c428866d0f3a3db45d28609172a2f2410d87ab0f3e30a444e88b117ae302c46a89191ede286c50c8933129e0d4c0678007015e3f1a7b7c85f19ce1ed45e8877b103a1d1c3ca82ed064a09441534d099f220eb477380350722103c5ac838f161616442008b8315ce2a9c53183750822104c1fc833107ae224c4e3893319f624445038a1118ee26e42b786610cda19bc60e8d091e730e441c78b0b06ea3db45218ba504360d4c06385dd093a0db439280db105a17ca488c3ad1dce0dd41c8838f112633ec499840f16b22c2c2c884010822104c1fc833107ae351474788510cda30744d88c771222217a684c635172a34244688c2911c634fe10b83529a1323cc60581d71923164c3724c1d87220e3c5858ae7154e298c1ba8f6d174a290c10d87ab06a630a444e88f3181623540eb80cf0b8e1a32521c391179124461d68ee707ae21446a2866d1d1e224c67d8933081e2d64585859115ce2a9c531841108260fe41988f6d174a2f2410d87ab06a630a444e8c0b11aa15d406780ad0bed224e2078b59161616445738aa714c61004208841307ae28340bb8fd31a8a2144336891118511646341868f1ef62e9211fc6931f5a26bc3368f3d0dc900d6207803515ce2afc41d88390c16186430a8763159e2acc5658f8315bd00d61eb8331006a2834499834f1c2608445308f6b142226e45038c77129a104420784130c7623b45e488390c16186430a823f0ec61dcc02e866f02ea05bc1db85910c2a224c37189af1839224e349889291fb03ec09d423f881e20e430586190c2a1d8c11f859194e629fc5478a8b1f062a7a11fc3d7141a24cc709821106620d3c7b58c69142226e45038c77129a104420985910cda08fa2c8c619080210442098591185223cc60581d70d2626bc37145918c321004208841306620f5c47e88fb0b221b8c7cd8f3891fb1044209833107ae1a4c47dcf9b181500d619883d71a8a3a3c33688af006a) (ReplayFast.packedGroup 6 0x3e2c01a837916b20e3c585837515ce2a9c5318bbf109216444498bb31e3e3f9c6a283f9082610445038f6d18ee2e9442f85c31e662f22449c4ed164e3e2c01a8bbf071e0f5c42483311126286c50c89331912253c6a28e8f0cda22bc7fd8fe1076922be276856f1f162224593803506f20e3c5858375112628646448d450cc22efc336884907ae21447478a1b12662b9c531888506620fe44888a711792086c69e87ab06a6268c45a80b31133234c06748938c7613b45938f8b0ade222401a8379177e0e3c2c88b5916160dd45738aa7110a1fac22583d710920cc4431885f07f2104c20887b5112635145068a07142224cc4a689b9113229c433c867b1eda3b5c5d282a90c122f2410d8353115e22f447d898500ba05d42d186e2915f0c9442f87b510c60fe45748a65135e1b8c0e28e9508ee0b143ca48999092218c208841315ce2a9c1988f371f5a1b841a98ff7117a084410b891b11e2075c0b68fc6912713b45938f8b0ade222401a8379177e0e3c2c8884910be1ed443183f916b22c2c1ba888507ae0cc4330866d0cde3f6c5d288930c122e5444c8a0d126629c244ccbc915ce2a9c5748a6514c62124428879d0f5630a47fb856719ce2f443bd87470f2a082c1298e2f1f3d224e276856f1f162224593803506f22d641c78b0b06ea19847ed8ba5177e19bc33688490b22218c208841307f2217c5738aa714c6112c1eb83311222224c7e98a11138e24cc67d88d1185226e410b8c1d06a6238c79c4035977e2c9c01a8f1f1a8a28344998a61179113b62768b1f0d1b0e4445f44ed91320e4c1c88af314ee2adc79583750ade3e2c44287eb1112112c1eb88491fae13b458e86651fce35141fc8a0d140e28447b68933129a31dc4dc8b1b0c1622ba276c39114662adc1be83931e560dd41eb8849066213b450d8a19126632244a78d451d1e2144336868d1ff60ed41d988b511a624147f1468d95e621241fc841308223db478a868c89db0e447eb839315e629dc55b837d1e560dd43f583d71092218c1fc84ed1a8a28345038a11126625344dc8fb3115f2124431841108260cc47d686df106e1b8479b8ff7117a0d4c48188f1130a075c02d805d02da168c1db876b1f9d13b642488630822104c1fc885f15e629dc55b866d0cde3db458d860b0d1a28345088cfb137213b441b48999f160f5c4248899143628644998c8918be20e4428871b16423e2c44c8a191912351433280351e9922667c5889910923f54667886110c62c6c341883b1e9e20e43038f0f0daa2bcc7bc8e051a8a2c4c5918a0d0e623d8244ccf8b1fde1a247f68035909200d44578849006a22627f7cf8510923bbc7f7501b879e3b227bac3cf1ee94066304859f132e05e43725017881e30da2a0c6470a82193280ac4c70bf1404e3b28b20a02306ec32e500f83ae23d645b88f4a01b094c3a7500b9ef22c1a804c5210f25401e126836aa00b1d145d05003830a030406c50018c4e17fa741c33107aa3a0a7fec54f1851355619883d51aa93fd667883b68adf0eb47c88ee70ade2d147fa8b39166e19945888b411ffa28646448c3916623d1441b8839150a186430a83751e562bd45998fd11ef603ec630842708523ffe2c387ee9ffb2ce459b868910c610041fc8eef165a2d047a28ffd073620e27fecb3116822bd441b83a11fa13fee1ec885105620eca7fbc4130822302a502c7ab14093d7e19b8f5e9feb15bc59c8b1116823fdc7fa8af49fef2d045888f451f1a20dc41c8b31150a0dd47fb8f2a9ff3109c3f74ff79fa23dec21384290d721fba7fac39b1d3d3fce06a81969fa33db45424f458eda2cea799ca0d140e25943238645029a0ec42b88f3313153d0e2a885ba9e1b0f440ea84568fdf2af400a8019002e27022b7cf910fde15bc5958fe916563c346a28a0d126629845e648e18c162ea22b7c7ef075a3e4477388e11e862c7c58e86651fce35141fc8413081e10442008a0714222c4c63b89b9164e2c5c58f8b1d0d1229dc55b837507262bcc7d9856e9e8723843f78f9107223d0c5df83ad1dce3f9c5d94f4391c20e445df88e106ea0e241bc8391071e3e443f785910822104c1fc8331075a3b9c5d98f1f14c62a9c5738b5917062c2c6a28a0d140e284467d896518ee26e442f856f1eda2e942e186091316191432385710926053460588c11e8622444b88f450bf123863f78f91075a3b9c4708b1f163a3f9c1fc840f08022c4c5938fd1163d238647087ef075a3e447738ff31fce2ecc7a6c83b1072182c30a87510ec62e6c5c58f73175d3cde7a68fad0dc222f40ba8f369fe7103c7f686651a8a28344998a611fde2f227f8c5210f353fbe41d88390c16186430a8763160a2d4c5cf8b8f1f062f127f6cbb31fd73e145d64fe78cca1a246a28d0510c51fbe3f78b2b1fce3fa61c88bde816b068c05a81509fcf1fbc5958bdf1fbf3e145e6493185c20a423f7c7ef12622c7a635c33107ae3514428854f18d633040b9817d076a0d3c4998950926323841c88bbe91c322fc5df412386620f5c6a288510a9e24c4660817902fa3a144708122998319c444e89aa9263085c7b582b7126209b245fcf8517711fbe31d83311f220f5c1d68ee70fde330455b8a33117e3f7c4318a1b143224cc644894f1a8a3a3c42883b5076619b415888b511a624145938fe386ea2ae47968f2b0726)))) (q (q (ReplayFast.packedGroup 6 0x3e24200840f07f2080c2b7888304da124e44188a7080210443f5810d071e013c249826b14c231ac5e44493821a220c45383d7109216e44718a0d1436351442886610f3a1bf43838a890d0607a40f1885f0f6a208418f832500ea12c477185dd0b0e005406c426d89261dd47c2889284d70e3c1eb8849066224d44978939122e25345098d4510a2153c6358a6315ce2e545e4804504361dbc3d5826b04da3f5c4928927123230a40b98fff076d31ae7c28a43a0422e3a471c38f126629845e4883910761d443b186130a3a2f142698b9e91272d648138b0a8eeb0dd41c8847b03d62c2a311c61b0c222e92028c1eb074211fc16583f5032a0644383813f0b72014227cc5b70e0d127e0f583a1027d124e5be8b53204e2c121e9c0bf01b10c2e1928820840715bc7f68123164a0c2c5938a7714662adc1eb884906621b4c1018863205a329434183d3141a281c499894d07660ed40a081a7118224142498f2b07262bcc7bd8b1b0d3231ec58e449397fa0d340fc82ad0441080e1eb8331143628644998c89129e35144288f6107660ed43d2879f02e6227445c8cc111aa241c320898b040608841a68353072640f2185c401162e103c5898b25164e127c27c885d0d06100458b840f16262c941eb884909260e4c5798f7916361a6458e81eb164a19cc37f858f061621445078ddd20261fd2185c30b164913e6303883b07262bcc31b84f883f707ec110449f964e2c94249839315e60dd42008b17081e2c4c208841307f229dc5198ab710921b4c1d6849f141a281c4e38c7710be1ef444f89a109f213945908765106e18743ba8623163a170c79946238ce6188a3bacb2516421e7c53b8ab71092217c3de8ff712d2100458b840f16260fe451983ad0cc2188c58e90430cd208747214623964a217c3db8b230f6a28d455c8e2f06da0dac079825104a6224c29a8f9e89f33b6c58c8f750ee239fc58d449f87a62c92249cbfd16410f4e1eb884910a20c2e3cf8b2084231c3c4c541239fda15bc18584931fc60f4c10888e3024508467f184f882473f8c0918ae7154e0f5c42483310c4628345038933129a31dc62f834f076a40b46528211034e127c60546239fc631ac091c4f911c6048a27cc6990c4a2e92091c3d70662048c506893318be0d3c108862509f21a845d241239092181c5738a630da618c43198b9516161dd4022812287a7124c7f186831d960f4c1c7837916162d6452186990c45290e2498fe30d060f5c42483311766290c503894d076a050463d4c6b95ce298c42486d318d53b2e2498fe30d06103c5ac83d3071e2c2c7bc8ba50d32124c7f1838f1616290c5078ddd08022e0c0f5885d0d062ecc33986ff0b1e2f2476e8df78f3e1fd2521c3d7109221444cfc79f1791188e7bc8ba487a7124c7f183ad1d950c2e7f6856f06160f4c303899f1fc6188c471c38f0c662c2a27cc41108262b9c55388491fee127e4608ae7154e298c30383d70c6218cc5ca8b0b0eea032447188950f4a166c24f88511bee13e24cfcf2917ad24462a78713917224421e9cfed07ae21242b7849307a6218c50c8c8910a21e7c521862287a7188c1ba8391071e2c2c0f58b0b081e2d641fc836d01f62e945738aa715d2298c1eb884906621b4c5e48edd04361e7c4288a0d140e271c4998c771f2e0f4c1a9849d1766031c33985dc8c470eb45348eca89272f5c1c88f85178d0f4e2e184110826212442f87b70f7a23044cf83d3018e04fc09c805101b6139431185f3132a32246a28f6120850f4e7fb83d710920cc41e983530422086c8218d45141a281c4c589650e26124c32250438cd219ac7ab5041940e2594322503f92a6284a7fac1731fe940f60a68149019d40ee1828454a07307ac38048c789fa125425946a5918e1a9281bc4990b02137281ac7711cfd3fb67f68b28a0671acc3578f9ea063312c47f502f8142027c3fc502d90921044815c7bf10c1409e0f583a108f5229e81380a50152229c3834f8d872240827bac1eb0c5a3632185d01d1eea2f5c1858b829eeb4074534901d10922e042008f8d10c6286c51089331ee940a629c8a74a04f02940548704a04b09b413582db0621408e3168f78a0431ddc41c430b90921004185901f9ec6218a80ec39107122e0a185c3cf061540465208bac9eeb22947ba4fff83fa0a427fcc30108ed3fbe3158c109eeb2f5c7ba8b809fdb2f745ec8fe3872229a27f0c609097e3f7e39a882d0be13f6e7b08fcf116219b43d2884e9f9f19bc1ed88529ec30f647a2c7a710a1366e66b879f1b36316a2b7cf610ade22247a28b41162220e441b83751e560e6c7e74fd786220adc1ec885093cf279c3e24f4596823d145884d639ac60db27eac4291ff13f4e3178f789fa3125c2a984b29f9f2bd45428fd11ef603ec21484271ffe34827b0c0351ec13f1e6d886e29ec32cac7b08bde9f673dbc6a24f6187223f7a7a6c8ad11693c4e0ea80ce8a9b16742a687f4896f12dc78948f591ea076279cc933069d3cde66f8d449e2b337c1a74dfb8f8212f46fd8ce69e2717142f84f0f99123eea76bcf7b159d34fe7bd8b56983b35146d886de94fb02847894a719172086c488c9dd0f5923ee3d484a6898f25bc26244918922131a471c38f1aaa3dac61448bf8802218a457c57b0b7d0f4e19883d31a7d224e53e84eda022195a01ac4ed164e) (q (ReplayFast.packedGroup 6 0xf0c04c887a934b18b4017802d03c203e409b47f3801e004c0088a8913fe008c53686b1209629144fc83e1114228c43168a3d065e0ddc5168a251086269465885fd01b603e41b0893d127e32244b084551456215c3f9887118aa32ba3f9c0130022003c43e89f500421fcc41c4a2ba096291451e9075210d289651e904b148a003c008801313f222845188a8913fe18b40118a6d1902036c8398e008047412c522800f0022004c4fc83e1114228c454489ff0c5a28f4197837714562894017802d080e2104011836101b604dc0e2845712c225744998c77069e218465281ab015a3d02011c84107c228ac5128023127a24fc6448cb512c2286c7679053069a424422b886310c2329415d854f02f20b7c0d08c2aa1330bcc3ca50978c5a17fa84ac90d0479424e17e844698870a8c621509187c21152847c32f06ee10140748360a11b1ad4845c87d10e112ee35084bb0be142260e281369aa70ddc1fd8d5281330bdc04c5081947a412c52283771075413e019802d0f02413a544ca3d114228c4197904b148a0ddc0098011001e18cc4fc83e11512198433989a51086170c4fa8a591a822834499898b069a1c5c41c48a18026004400789f5210229544508661211629343099088a11700cc01786250bb91a964318ca50d4922868408a550026004400789f5006600bc45089a50ce617743038cee9143420452a80130022003c4fa88a12112412c5228a3d080e29b4007801300220fec4d383f9021a01ac034861313fe320448b83f7078942268258a45147a421e0078013002242165fd89f4a1070a8c1e548a1a10a22848418a6c9143004c008800f147a412c522884719fe22841f089f8a10b420452a8a3d00260044007832f209629141bb908314da211c34c89ff0c4a27e47879052a107420452a8a3d00260044007904b148a27e44218e0101b6039464089fea103004c008800f1e9e27d2825d04b14c941fe78a8850a097412c51c507d84aa1d3a825ca3d00260044007904b135a29643b68e568357105c1b081ab10c541ee3d48f970a96213a835c0af029d3d161f38f4481c3105c070836091c70e94471504b947a00cc01680130022003c018906b064e412c52a907b13c61e042dc82871c9a146417d874304b1412e83580130022003c76986150c32278c5188781209541ae1be80130022003c8358020a0f729641be90798ed620e2825c3a5209541de3848d78a0eb181c839c033005e41c633085dc91c700bc01688e29aff35fc1e2506f88c61c02836c0e90be541ae5fe8a58a0d31b0432b506782c619627edc8451fb5419642484131d0d418e31785fea0c31ed4432505f86360bfa82ec685132d416e123842706e13a2e20a8e8b10c141661518794a0af101c1af4ddb9092376a82ac83b13e9414e4208d40a0a307ac23f504b805a00c4825504f8b72147a826c1c103760f1a825c32705194126385870d111d411e017802d11f904860908350a08b04fc09d81b103e122be28d88af0a3d02663f08098845f1ce4071822ea087248c503503d8b061972818c7e310e5409e0da81f0a0430e6c41d499993321ce27ffc4c1098630327f6c94510653f5e0ae865c9f1312542714f33878a0b141e54a0b87a2282a75bc1af0dfd37fe1f083890436366a6fec407065e37f47674d9b938e24cc3908c6f905e0d324e6c1b503d9272621a83c292e714fc253496fa0621c7a476c845185a2d9a36bcad9002e00544fb44858e1a0ccc4c5444f87ce1eac428421f90821e7c38487530f6e087c430885f035a27342428735139237fc4e78d910056152c4e28c8913da316c428902f0fea1fdc0bf82b9117222c44d7844f125622f418682631c622a9a242c7b71082087c43089cd10be1d4c384879f1d6e15cc36b89ed13d6271c6448c5b0e3e31bc4278851090a152c0bf82b911da25cc4b784c50bca3e224b9c54b12d2129a476c03b11d91b5e42087b7043e217c2b98eb7007621844e681ad0ea61c243cf902f0fea22f444f898512e6366c38f8c4b141e213c2a386d70b41366e2b984850a8a131434785a0843f1edc3a9870910821e7c50d8a19143a271c6c88c891bba316c38f8c6f19ae366c4278851205e1fdc15c81f70a960b6c0bf8c291172249c483830d1d9e087a75bc7b70ea61c24420879f1e66217c50d8a1d138e377475b871e9e671edc3a987090f3e3ccc81789ed138e1c7c2748f89906e2b9a799c7b70ea61e7c7c487f51e6613ac41b8a629f1300ec3db87530e1221043cf89ed13d627a44e38c8918ee316c38f8c6f109e214443082b9094a05fc4e688ed985223b2799c03b0f6e1d4c38488410f3e1fd43fb859b09ce1c7c4e18c4b18ee283c430884f10a22734476817f056a30a24e6c7b70ea61e7c17282dd19ae27343fb4ecb8d861f9443d4c6b910232ba48bc1b7020923b62b98893835a302a3bac36105ca0d8a249c0c9066a0d3a135c04d0a3501467c482030ade014444987eb04d509b600b8019007d0146101856f075a09b41f78883081e0fe445384931f0e01445ac4493840615bc1d6826d07de220c453840f07f22d4c028c49300a21dd2249c3ad1f1209b41f78203092615ba471c1eb027d1a7634e8ce684db3e2410187eb0ade09b413588938c661dd65858f87160909ae303840108220e3c318826b11d909b6200826d203a2e0c7c28b7c84db) (ReplayFast.packedGroup 6 0x6a42f95123a20220da890c38306c93c0e1828f029beb02a40528ad11bea1ac437f511f8d0621c288cc5212231447607186a30be5446e1cf8e40993f33e463b8c9ea2331e743c95117908a0f44428511587c611522b6c56d0aee1fd2889c407186d444629b86569be702a405286ff0d4e018c5684d81870636041cc8df315a1443e15b845484f30dcc13c836ca21b05941e4510b930e168a69cc79f1a721c7a884cd910e69441e4e98a1d1ad937b682584569bd3059432e4dbf9b26218269ccc4b141e213a576c331071e280a55ec9a3127a30da4adc5c31e7e42a2031c0a51bda2b844ad86130c16183c55a8ad9159a2b740318d390ea21d9441a8dbf15ca2ae48238ac915da21046f4910701b644245608dfd1579442605380a304960e8c1455107814a028c0448087011604f409b83a3018e1fbc560832f07c241fa882c4150f7e219225dccf918ee12ec3de882910bd440e06385dca1ff04fc09e80bf0215256e4ad8acd21fe44063b58adca1ff37b469c8ae092b737b4570895b0ea234e24adcded15c2177c05480a30a3a147c24a883b014e02940518089010e022c1ba8d49156a04f409f80bf0216256c12887ef05160e4455c4ded9bda2b7287ec723105e0d4269cc5df014e02940518089010e022c41c883706ea184c3078ab5159a04fc09e80d30fde042c1c6839115922ae43bf8d38a1f714747c4851ea1f3138c24c8792a1ef220c87b490f921e08ea6f6c755107220dc3058ad9114e37b487bcae5043e2bb287ac327103917be41885eea0ab0dbc82a836ca1e70a943cc4c3d8f160b4461e8a58a1e310dc877c7e310f543b616e902a845f317467c8fdf0be217dc3e0882d0b8a171c1174fdf98ba33e47ef50eb8e321eb24e8c61113a143a635e81610cb1439e3ef87e316aa087c5ae50e58ac6065403a4f8f8b923e3a871cc671c0a06fc35790d10faa3f0a79ac64d0c8a06940b98f34a1c3271c4998c6f0e45437e2dc86310df943763be90db84921d1a86cc7a91ac1435e2178874a1ab1f9c869c42d10e543465608017002a00644fd5077a0ee214c867c6d5107541de50988a510761b6c22b504f90c232940d082df1815411e2dc88830e0d00ae01580290e4d40f638c8c6ea06740f432c4f9f956a005c00c8015137d3c5e19790769e0b0cbc1bb835e9e070c24615400f801e40ca136c00f04d93bee0078f9e9dd7003c7824e95801e3c5a047c00f011d39160078eea9877003c7814a5d801e2972046c00f011900fe007803e8123003c0484041801e010253cc00f1df5010e007804294cb003c53c4a59801e391252ac00f1d2901d600780749473003c61d4a358ac212ca518c8470d32217a516c77f0e9523f631a813691c7154c29c48938f6a1d3a018c2c3054d00be2b68892805b1a3c36f4023873e107c7204013842a0ccc1a84011873e0dc2007ca39006228b453283750c0e008c017802d00260044007838d07220e4c4fe8a35146223f44714a2d94ca003c0088013006229647c28a35145a29265fe8020945b28b4303802300260044007904f1492183c30d89ff14620e8c8234a2d8046004c008800f14aa27d455086191462411c07d83a114593cde79b8c5ea0b31f7c82c50cd8f921e4a865c1b7020d43264008702a18f1df466950c587ba08741aa50c3897e170c34285f0a1831af485fc4df0c0942f6355908aa1770f3c1988a02a173040c1b950b787d203341aa50b58d42339a859c21f004142c62158c6aa15f173c32c5047a08e008a855c5c32155411e3149046a15b12843858722a1571a642f948a99152011a854c8470d32218a018c013001e004401889f4a14b170c34285f2806320ec0098011001e27d452c80311aca26f2018c3750026004400789f513820e4451a8023005a00c485250a78a6a1f343c950a58496374c14450a381f618b430050a1a1320a0a84fc6570b161e4a0d0c19f0342218a84ec7db0e9d426e1b48604a1330bbc196508984ae0bec84c508790f6201443a50858742420607d8cd4a0eb03ec3168cb0a0e710d443d505585f2095a825cc8912bd409e1d081eb08ed3da642288509c03095c1b94a4d90fe2932657c1e30dfd2936215887291c7181c0098011001e2934550861311c628c2544c90b047529161728a4494db07fc0fb834c948b0b6c22a4a3d815a308a450c7cb10f5008e0118a388e9b167c3fc409981b64222035c3dd1ed101a61ee834d05661152019c2490e99008e0078013002200cc526802314aa27d430590808067412c5228a3d06ee004c008800f0132412c4508a31004600cc07c8069005e00b40354a2d80d200bc016862900d704dc81385fe8067008c4508a312096291451e8069006600bc01680130022003c0f8806b14da101c31485dd026e27e433080db10823802036c77d0e8d01ae4508a31004601ac35d8069006600bc03686290d021772515cf4d008d289645a89a5920a08823f9c5730e690266303905480d7412c011806903e228f4522806b0026004400789f907ee02643f9860721091fce8258a4507c2008c52a88a1146228f41978377005e00b40098011001e04dc06d89f506c224f449f8c89196a25841a6845717f620e436e88570e362962011c06b00d2412c1fb802314da003c0098011151227fc35888a1146226943f98099a096291451e80130022003c1fc83fb134e))) (q (q (ReplayFast.packedGroup 6 0x3de48c5cb33230f183c59a50a1a28610ac598843b087a1fbc21a8b2f230e2cfc5a18b41167a2fdc8c989cf1802462c41b83751e5a0e643038af51ef22cd43078b330b5a013459d87090f3e445c50689c719461c7c107849d0a2e12d42c485810e7208ac50b90a0a3272cfc6448a95952a445a8a1d14316590c261f1830908a9450e8a188711682461c59f9199167a464c4388b41110210bc21687ef232a20dc3a887710e8a1344599519996821d6c600883717d222042169194a2870bf48a19198a33707ac38251999682461c59f919397d22ff459d51878f962d0c5a0887110fa21fc8c99195230e10f4596919797d220ea8c3cb4310e221f443f9193230e1fba8cacb391682181c30c8a850c2a17fc57a85fd166603e426787eea3272cc459c83f9168210ec21b8b2d165e2fa419b9193127a0d8441d80db0c0e17fc542519387a22114644894f18720ed43308665028245ca8c3c87110fe2cc443e8b391682461c8c98b2d232a465c599861517f5465e5a084cf150a2fea8cacb410ea21d148c85193968246348c8cb3d231f1d5459d518d8ea22d043a28cd309a22c443bb8b32a0d7192c32281a720d5461e438887f166221f48c38b2d23172d0441c88370732181c5428f7915e94626330866518322cda8c3c87110fe2d048c2cbe91071460e3eb8870a3032d043a8875522ae2cf28bfc781104945f6217842d0fdd45ee35786b30fdd45e607f808ca2ef06f4062517583c21c128b9c659166d45c62bc8f42a2df286460b516d881e0cdc1b340f181e202326dbc8411b6d45ae3ef87e30f9e2cf45a29169843e2cfa8b3c1bf03820db28b2c2c106511bc603186f103d229544105163848e34c28b0c0b9029d457e6ed8d05222d457607f81610189456e1298746a2b31bf438085ad03661fba8abc1c10e8e1d148aac587197d454e6698b2ca2a31a8c43181a90bf130f603185370a5e05740b28075187a023a8a7d117229b341445f514b98ee2594431885f0c8a0ba42b889e4a293093c10651478f922cfa8a2c7cd0fdd450e21787e10fdd450659783371659356e1bb8d5aa27f410c427513d837a10fa89dc65f0cae06240b3513996da1e7c5b451378186059a89ac06310ea4374438513387020fec786513180c600541364e0d8e123832897c5790aa216fa896c24706d544ae0f881f30316013409d512980c60a8c52c5127853a444e0c883f6a20310ec8184c958d86325287bc4cf0bf927e60318017003200544fc50dd837a3152865c04d051942ee026828aa0b70bec6c45029820617fa6c4c0631b11408603186c51e3a005c00a90d1008200fc1b9412384b6048a101c8590405403e1c091129fff018c0c28074847f210411f405184b60142091c859024532864248ca09ff700ec7ff4fe7908a3fea7e7c8451fcd00d642c80349bfb0ddc6fe4fbd813a403a7bfca5b1efd22fe42488be9ec30e2485d406b871201aa780c8451f9d3bee4228f609ddf184c8104ee18b163c0256ec84515b928163ac8a049d4f1f5486e402f814200ba34ec8470d3938fe4248eee9c07212471f4df5873e416a4b9c48712e5229e1798fbc841316044534031841200c248bc0c3122d37ce28d857b0a3d37ae0318017002a00644de4dcd80c6005c00a801913f9340e6818da49b7b030c8654da580c6005400c801714c9368e593824b17a1363e06980c4997f018c65f4d89802e3bea6c0c40f1e4535ae1f08d4f86ee36926a4c6890cca1b7a68ec43506d5345642283d720fd32463498ce695bb0f5c428406380c62b72574c2a50f292b66121836a95a30fec6b54ac98caa0f1216ec45708ba0b741874ab98f9621fc55ac42510e5258e30c8d6481530cbc1b140a38856446a045c70d03ee1c82044c42b1a61021e3e88d1c80cb1f0c76682e5184d018e0458089010e1fbc574806315b23d3c55a8065106e20e4303860b1b122b42032cae901522b2403287510eda2ae41d280a312c52bc61978ea695cb36ec43042b5856a0c3a570c693192102a60548af10ea22ba43b687550eca2ae45708ae50f92334a051c0a3044d309e384873695e32ba40318ad9107220dc303860b1b012b061cb8f848f471e8c45849d786fe101c3848759046a1cdc4eb89d3128a28746a79056814f19945608d051c1d028e05380a3051a081c1454acd851a0a2c103822695831a2468a48a78932137a054cac100c62b6405480a315d20e0c41c883b0ea21d543b586070c162b84566851d09a62b42052c38317f9019e31485fe80c72ba40528e030152018c56686310dfe229c05180870116363c5788df30da22b740338da31b7a2b2456090f71eea2b8455a8c271a91019e0318acd0c62380c05280a90dfe363c045808715e237cc3688add00ce134c7188ae080cf229c6e68ae500c62b343188e030152363c0458af11be6028c0338ee10a3a14e47744d8f8152018c5668631114e028c4408ac91bd6363c6e5851e9b1f229c43e80a51c0602a40318acd0c621bfc35588690116019c256902880c7018c5788df5114e2ba443e903515c9018e5748d8f00c62b446d191011071373e197834e80c7363c031860f0c66373a891c5c30d32351a6facad10c4a37d26c7c8a701462b244418ae915ca1dc4891861b0c1e2ad45688f751b1d448e4538ac915d2220c6d38ae4914f229c303863115d2448c566512590c6) (ReplayFast.packedGroup 6 0x18c8e186c50d8600528e1c0630d8a1b0c00b8f1d13e947065ed8407170146fe1c18838a37b1c04382855b0b7946ee8259116a373234447950c98ffe43227f2c06300323f9286ec06306de1d2c86e87469c8f391c3fa51b78b0a46d632f8c750cae46ce0c49136a36310dc1e182f710f53a5e0e08e96a35f018c33e867f00e946b63048d46a35721948d4cd93184d469e33c865c9b0b20ac414868f1b0946968d18be110862eda8d1c841108e2ed28d0cbd910822f6a8cfc7990f260bdc15349a780c6005c00a8019134d46662c084990a714636031852f00ea19dc0ab865898c71dfc631517b82020dca8acc01d020d451e3f3887aa26f06dc89b51458e02203c37f4fd585fa1cb617a879488cf0a743ca402d968200b4303846710721d443968af50c32184c30d914516722cd4599915905fa2cec663875516791cb65a0802d08ce20e4303872d1faa2ccc30a87710ec21ddc3078b39167e2cf45888b351d4e45627eac72d168200b423388390ea2181c7ea9147232145663f7917b037a17fa8a3c063198e304467182fd0382451a7eac72d168200b423388390ea2181c5428b3b17fa3e143aa8b3f16222cf42dc804d1d4e147c3f785db037a06cc09b472d968200b423388390ea2181c3968b331faa43dc54285ad16763e143aa8b11167a0134268851c9fab2d04016846710721cb459987510c0e162c78d9157009a2cf43b18b108e5b1d443b887610c1e2cfc59e8d0d1669119e3968b411faa025404b914515ea119c223919f00c63f5404a80970e5a119c2238b411e5a451457a83750c0e2d14689804d150a16b459d8b43231a45642688b3d043e2cfc3c0851f0bb612c409f813b03ce0da403a832305154566396851d0a2e1e042ea888722b146362c585870b063c6c771878114e9119e5a08fd5228a2bd404a83750c0e1cb45a291991e5646348d08b33009a133c2fe8f1b0f02119a8d0cb41228a2bd43038615167207ac35785fd16762d0c26d857b167a1c1410f8883167d46665a08fd5228a2bd48cc919f966618543078b39166a46763578f7aa333107c5978b411faa451457a83750c0e1cb45a283f91a262cd454281eb0b5a2cec5a191990b0e467c1b4919ca3331c1437f88830cc219cc59f91991531467e3968b4510920fe434186a90b16218c59b874f1432170c59e8c8913361c2410f895b167e411c3308853075e191a8cec5ad03d604e409e836f01a6176c2ec804d0a2a1bfc82387851dfa09440484d1381f6344a8a2c6070c32184c30d8b39166a2ccc35790f69fab2d047ea83750c0e2d048a281c1037a06cc2ff813d166a183c599804d1e5a38bc795514586ea1cb45a28b410fde32fc1779145084e0dbc79680fb166a183c599804d21760a2c233c467167d451617782f505fa0dd43038b410e5a2d145968f2b17d210848a290bb1666185459c888303d612048ce919f050a4684383880d0f294686031867f1471467e0318281059e43d411390e507ea007c06b8a350bb94676141813f059e035c1fa50bb8f0242ea8c6c60716822cd4542860f03d62ccc8c3c04d21fd45165a08b3f228a119c599918d230d119e3bf8466a31b018c5a08be906ea181c5998615167207ac3c1874f09b245cc53c820d04460a0409e813f0bf6035c2ec80750dfe15442ae8792a2e7034c07a8138a28b1d1c233cb3d1676087c5a1402d80c62d0441b883b0ea200b459a846705fa451459f8bf70ee61dc45888b3309a61d2c1258b2d070e2bd467187dd037a451e07a826ca28b119c17e802d166a2d0441b883b228a2d040e081bd0bfe45cc57a862f228d45ce1cc8387166210a45964467a2e6119c59e4fd595ea0e641c38b311faa2cb28b9c02d166a2d0441b8751198e451e599876b1675324e1c38b2c805b2d0441b802d08ce324c8a38b3ca2a707040dc8658805b2d0441d8837228600b43ce91731672464c2ef83750ea22d043968b4507f2455c3a3874522a6220c5a18841231a2cb47958387064e2bd44118e4d03d615ec26e8481197e12641e681b90cbe21448cccb37140e31dc854518d8ea21d1c214918d197d454e5f491531e5945ce016879d168220dc3a88467167a455c3a3874516861cb45a283f9168221046678a1919122cec7078e610ed6198459b8b330cb213440dc8cbe88cf46245a0402d968220dc41d91430ea2119c8cc8b392326163c5a091570e8e1d1417c857b0fde00b42148cd31e5900b60dc872d168a1a3c5a08b2d17d2108c5978b431c7e287c4dc802d1a9219848b951998ea216e459987610eee2cf45888cd3165a2fa48cac88321e9119e5a0883b106e1d4440d881f08ce2fa47968b2d19a6464e59e91899aca2cea8a1cb4121432cfc649c76516751cb65a090a122861b0c35a8a8510de1cb46e991568e5b42848a1858310de1e4c3ce8a170f361b0c59a86bf166e170c5a086b5150a1a0c3968b2d086a10ac59788a716622d0c88b883b141a0dd467d8c9306dd1cb659e90a12286160c43787930f3a1b0c59a86bf166e170c5a086b5150a2ce4341917d17d21094597833710962d0c8c48e61227e283467d85f10e5a20da8c0cbe7106d45f641d8b40a28742844378b41228645f45968be91072460459d4901921224028a1c43d08761fba850d143087a10ac21d87ef21421f948c68b31168220dc41c86071e5a0e646698af50efe)) (q (ReplayFast.packedGroup 6 0x29e2837cfd120dd4b0e8a98463154a3f54536928710de1aec35f86ab180e4b244fa4aa5a2a6118c9439111189e240432b89bb053a3f44287850b154a1e54021803f0c06023c04887511f3a4ad437f86fd08d220144434aa5a50e118c6279111011e02448a989f90a1e142c480829d00de1d4421a84252222023c8a980910082010c84e8deb0e1200fc301803d07f212743ca886b0f961bf401086d703e21e7c2ed802d11fa1c7c7ce8aa5258941be3cc83c10cb9391600a92c29a4b3ac400a44639faa4a1c8a992cb0ba200b469284631dc20052692c449088a195c29a8cbf134e44c4910836f073e41bc01a44639faa4a1c8a992cb088a1d44966850f0a22142c25692af012200fc722920908c63e7441b86131a4a26fa966cfd10cba059c037919ea5973f5494391530ea2306465f8019002a44c40218c750ba200b47ce927125961aac95a52cb8ea244ec32c8fd102ce142c0c186ff154220f2964c019002a1d4495a529f97922f7c5ee929f17a14b1e5a9838716094b164e29272a58702444fa88370c1e185490486a70dad29b600a85831bd10976536825ca5832f7c9588838a57f0cc4923528d96de2f7c9468b26a0df119483752bd96de2d0419883b4a5770cc41e783b4a573025c21f52b7911220843c152b5954220da959c62525594ac65ae837d16894abe35c8019002a29e2956c5ff0bfa44c408084d500854aa627e92a8a55713f42568c610202023a375c6eb0dda2082954c49509b94a9e0618106a54b283c41b911717052fd65f48b5906ee2e0a5f4cbe917e94a1649f88391aae2d62231c46508c533b6060928492a733b44a98832a547030c0839285027d118e2318706a5432f445ef929f843e2f5a94ec9c70e3d4a6e5be83e116754a1e94391531faa005a94cc1e900e94a5e17c829f853e083294ac4370872005a949d1ed10714a4658d8ac116ed4a3e773884916e14a360918b40a517253c67652899106208232dc1c10372196a943c5350f26487432b5285830a059a941cbef172a2e943048bbea5030cc4676527f885647ea93ec50f09fa17f293dc3291112208293ccbe1174e1a3c5e05277974a1a3c5df527597c62f22470cbc311c22f7a939c93d106e2d645858af1174949c61ba837d06de4342937ce0f0fea151e2a38cc0a4db303c1af50b3a16626ea935c0750a5e30ea934c1bd036e0f2a933c1b70186042a932c07100e60fd2931c883233532ce1c98cb2a443005c91044f9910613e2930c31b24bf109c23f525d864e1df4145525b8f9a1f3c8984d238b72348a92cc5c30d0a182c2f8525781fe181292ac7db198d494e2fe85ff09b603e48984a2b83a607545155119a23219127a8c1491ea148062699200a4a30be412a524f9c0a319c36286c32261493643f8872a49703cc1d55249887a1adc43d517b84a60dcc8bd85fb1e0d0da61b4874ea48f0f5c56e9245a07e0ed2805c6070c32402a921c0fb07420dc287bc62721ed49061238372a47f091c1b8523d86360a0a8e9c7e523a548ee1258c62a47310f407b837080db1f4403652378a6e1e4a8bdd0b906e645ec8fe922d007d42e621e90b8a46b0f8422b523387463b6c09b5223a43a488a918c10308520dca917c9b90dc948b626c874ea457107c1e2522984960e7c3be9227a1ba446a912c2ef1041488e0e0858b05fa488600a801913e5487e0df9218a43b162c0e082fd002d486e1b7874f24331f7c3ee9130a42f1f4c3ea9130a42b163c4115213920a22d2908c6c502061d0c302520f8a6e467a906c4d909b60054021520b831a07b2904c019002a005c4ff51e98fae416a786c3d11e1a47a44af432d85160a24164832ca40f1f8443d418b80e2062c2de86fea40b322473052038e8e094c68152018efe1d228ffc43b06d547f63f287e7226147ee4458870a3f33b6c09e518d8d5a46328fbc7cf063a207a8fac3a503d604e2662ccc50dc547ce176832aa3e30e8466a504f885e21ca51ec81710160b52480c6590cae0574297807484bb0f845228455069a01a412e823d12020882399c841080e1ccc3878a3c9ffb0f844208961141a286c84884571d9e350415b904f02f23ff28f7ca17114d32ee22a8cbb069947b68f68afb07062bda8f6c399070e2d224e6c707139a1bf251ec3e106ee0cbc4308a1b14322884499893f191222941af83611a82304c034834f14da05f42a78a3ca3d719fc52a51e9991231ca8f3c2a1002d479640a8700a3c70fb41f58074a3c30a9410651df883e0daa4f2c861194a2792887c2bd221d47763e687cf0029476e3c9879905ee1f347f24c738c762ab463951d9a3b22c843b18bc4a3b31d543b68b22a1cb2f2c3b68b2880c7018c872400f80c6003a136c06304d93bae0318eea9d2b018c74a4c3b80c630ea00bc063002d005603180148033018c00c4f1d80c63c7271ac0631c6929660318a5894ab018c52a404f80c6013a025c063009531560318c5480eb018c03a4a3980c628e28ebc06307860f1414e815d00e947563bd87d323a713443a451d180c6362400a8019002e010c3a451cf8e121d5438f4d878746361a8e6c0630cf619e403a51cb86d604b41b94143916a050c46051c9859e089a8d8cc810d621894080810310f617f42c4913123620bdc1e5818702d1471e1d18f6ca38b0e2c2494f9d80c600647ce4e1d80c61afc3608e1ca387) (ReplayFast.packedGroup 6 0x118c3a884730d52469c3c187850a2242cc94f93270f2a0bec41c837506d645ac1be8b5316b6439c5ab532785e60bac04d92ab9cd60a0a954c79305ee1e628d3c105141211cc35386a9255226fc8d392ab002a005c4d3922104062702955c7df0f2a0bcc3a74473937e0414504867308c61d4497992f90cae1964287850b110e14d429786ff030607ac2398075226e4bc41b682970f2a1f7c94f883922d6401e1be839315ed3bb65b48c1716a5282633986ab18324bcc32b86590a1e142c29786ff035e060c9788869a63e01d2082c9bf0ea221a48d387830a22282499381050d7a06fc0da929f0bb623f40f7ca8d106d04164df8869234e282499381051dda3afc3674105937e21a48d387830a1e13f4504932709624a7c44284630ea21ae48598601020a01d414b879505f64a8441c808f255603d40f74105937e21a48d3878309fa143c5049327110a4a7c30086b92166118c3a88105020203d441c929306ea0c6c23c818d08fd04164df8869234e1e0c27e850f14124c9c94f86010bb61ae485984630ea2023c9848f0904fe401c0828ea303ca4cbe5f58838a65b088c14150b3802a27e46f5801721664882991c2972646023a8b5cb4322d62cea993ca09137e21a48d387830a1613f4288850f08c61d4496f92dd0d82176c993932b1c394c9e98f9326a6570054994c01725694c9e36087e326121e4c3ca8873011e089c32a88a705d6222c06282831a620e94084532595ba2d02991c241041941be5a9906f16754c5e5ab8b3f20df0df41a74c8ba612023a504c9bf10d2469c3c184fd0a22143c23187510962282494f85d50bb617f432b86590a6a41bc64591371ba644e454652a18446083289cc8fd02760e940f8506f81261fa49854c8b910a055c0c3815b03064bf498b810b011e23f49848a8d05e211f48378bdd17b22f4c8f68c8aa0df41bc41b92a094131754504485790ae214c4229138a6432db46a28b3ea63f1f8c98ec2970f294c6e0b0808ca5932dbc5e48bdd17a24b245eb4a0990d2469c4df87830a1e13f496e850b25be12c428884630ea2195c32c85db10f621d43da87e30f22222c98b81af036e055c0b088fd00ea0234546832104460b5410683cd045620dc5b78bc917ba2f445eb8845184e1e7c50489cea6331e7c56e53179a4a4bf486887ef002e3e745508ed2a34f1dfc7578fd109664bcc3c991a700e21f7c0dd92f090d326fc3c4878509fa118c98c93171d5e35ec3608869213a1e541798da4a63326fc3c284631cbe4c5e2b7928d162a2cbc7f18b6ca5fb4a9c97e531598122b72953c24706d60dcc1d192a6a6271f9c124874ea6232d4c10f8b56a533087c5c041ef86ea07bc8f6831b08fd472e56e8b3893af2d7c2038b46937f17544eb91cb0ea226fc276852f1fa24b8c2879299259b078c82352998ade4c424dfd1cb0ea24a643e791dd0f9a496c00b89a7008600f496685d10f0231842b789bf24114a664eb91cb0ea21e4c2978fd125c617442859311253215ba988cb6f162a4c3e7b88b2ea61b0f5c1db52999106411c1859298a613479c3ca49d78baa275a8cfc29b0f31275e4eb92e30f0201c4039855325e61974779801b233d275e8e584630ea24334285877b13ae176c9828805261a1ab4984530d8ea24be4984530589da14bc049930b0cb206fc35680c5260a49ea985c15702c24c1403a49d7a6161ed43e791dd0f9a416c92d9221002e3f946f58dcd13760dcc4eb90d0a6171e4c3ca85350a5e479c2ed83ef25de023c1758297104201d4444815b0cb21bcc0cb524b86e60dac925803ea61315bc5b793079e5a20e2981c65726061972866cfd1219a1e1a8e5c5d523954bbe00a8fe51f3a1fbc926cf871375472e3e58463249a472c23193070a1e13f496e850b25de1e0428887cb0ea21e4c84386c10caa176c1f783a7261643fc0cb810924d603147d1930913814c2e1d381c503e604ec06d8f8116de2c9c5ac8b8316820fec1bf8d53250a2582982cfa30119472e2319305260e143c28592ef0f0230643e58a4d210e21cc3608ee90f2a19542ed83ef239649ac7d18297211200541368372a39701bc0cb88a7239607ca984c9ad13763e1c4fa53078f963f443c9514187f62d6a710ce2122814c163bd8d7b1fa23ba2981c1bb19d917be62e8c210bde1ce2980caff0c1e2bf297fc25306e54bf600a826d1b120dca803c6b90d7a18045589131200e29e297dcb610c2a2d9a97cc50f0a161bf2658c62519614bde5b4840116f94bd60b08014a5e73f44259855f0cad4bc600a8166a5df1aac43e86730df94bb61fd8b7ca5d70bd417782d4a5d32d4c1be8b3aa5cf0a743cc52e59b1e00f2971c78109654b865d38b4316b62bc458652df8d7e1f8475552dd8d7617f296dc3c10cbd4b660de9130a59f211496592cf1a894b5e5b78d45168133a61c28ce8954b007429b8aa4a5ab19dc03a52d3940e31dc41b886117bd4b0e04a92c2a5a30834047519b9102466a231c5d508c54b3e81f83b2a5970f5c1e88b30a59321143848d389db33cb476c8b82a58b2da461c8b7ca44b0bf491252c3812e1122943cbc10c162e9a552caa50cbd41be41b8bc8954b06240dc816688c74b0c8a98463154a3f5453692870ea241bc2878511095a024496289ff0d9e26fe01f80911f3a20dc41c861306ea26fc09e87ef03d60e346e652c594da))))) (q (q (q (ReplayFast.packedGroup 6 0x1d443c393f5024e4c1c9fb856f162a478c7c0841f23ad4b9643183f925c94fde3a88127260e15bc41b88391f020e449dd8a8526e7421459752e5a7ea43e68f191d6824f04143c387510b7218c43398131267a177435386ad024e1f3c9959372824f43e498487930a2e14dc32a804f024e4b929fac7af0a5e16d425886790ac94fce04e809f08b520161fc91d6826318c43398c7b21be479499e9111101620144418183035e041409881ed2612177406980428ad715ac39a53f19e023d5a9f7c9850b454fb68f18e66a7d729544fd53e98f9e0c7c21086f108f94f9e3da8466a7cb1ebc08293de87c71eac1f18e72a7c717f42ff84cf09960404984937c846708cc3e18c26a7c3153c38f53df8f5e14bc33a8564a74f32244e287a9239e152c70751158a5e15926ccc307222913163a8849d1b32041214cc29908624e9a247c48f09894f7644181eb1a454f6e0d7818303d94f662dc862b0df94f5e4b684a6a7ab19cc86f413198f616e4318867321be479440581af030604140f68517026217729e3d3c725054f4e3078bf8a7a303cc01f53cf8e1e1cd29e6c6050a0e17fa9e5c6a7278d4f260c4865ea78f181c2fe8f790bfe082477286570cbe19dc89b53c596720df45a853c396660df45a553c1913e262427a53bf9faa4e7a488c17d12214ef61eb833107654eee1c8839b15e913d627a84f70a8a16929dcc14125794ede1eb8d3aa76b478c91553b3a3c619743c783c8a7630fac16383c297e72fcc5ef53afa39a196273ace751a8129b65368c4ea75b1afc8c153ab8fae20829d4c4330862005a9d3c3cb05fe058c00b53a59faa07049cf4d079a0e21829d1c4cb09354dae0b2936b189d11c637e84710dfd144e38185130e014e869418836a6e7005c00a93730fdd4e7e00a8f9ca73b005c00c80152412183c4f1539ba5aa24029cccfd51ccd4b5633a92d4a72f18b493153959faa4e429c9c2090c094e463e79128a17f006489890bea71f0f9c429538d8f8622f2188c8bd124a0c429c5c89512394e26316938783d647924fdc30b00e926f64fd89bd13ea33a44d653858032058c32f4def8bfa18b46f74d9f97a22c9c5e48d9f16814e0e5c183e116813bd677a8fb8a7031bdc23e537f8e1233d28a0d14116e14df6021803f0c054dee19291e305a937fe6ff8a0c820b175408253798ca24dae1e5829d23994cae35486ad00314c161e182eb08f14bb61fb83c2a34f0e7c8d38d30a5c70c9c1cf8476a3cb479437f51db87560db2082c105092e118a878d2ed16d13f8e989878897e72d642038b8295932df467f8b528afb091c17f450f84362c9a1c2cbf307060e1458b450b8afa162c410446389da427c9548018820b041423187510a1e142c968855321e1142e7f1850b0f0613f423181050a1e4da43a8909f159237a49b586ab26552b2623181051592143a285c10523b6142c971855325a1142e8ed8463020a143c9b48fe30ea21e1c2859304a6d343cc32a8daea60b4b442a993050f962fa43ca9379053a0fb403a5305a5a219541e5829d05461e4403a83ed03224de49828a6ca3b7041423187511cb2476c97185531bd24da28edc10508c61d448ed855323ad43c696886551b5e0f2c14e82a300ea06449b490f114d94da64fa89c1008220e28edcde909da476c4fa8f7113814b469b4865ca1e306fc0624be98d8205946218a6c8a1f3f8c08284630cae196448085530a6a0a7497988c70a1e4dec97183c3053a058c62783eb059e4b440b190f125ba005c7ce8deb0fde4bf40108be918014dee0828901053a19640b186570a6a118c3a883c3189e0fac16793791d2a3c2400b5379a60e27d29bbc24105fd433661080a8808300fc020837506fa0dc44fd4fe3820a118c7579059219a3f8c152801726eb058c1e550cd8ef643327f1c10520b23abc3a88fe30efe3f446f484ed13ea2704020803f24e220e27f1c10520b21d447f1937502ca29b40df85db01894dd64fa89c126e73dc44d64fe3989e27d44e080211fc626b29b8c5870b161d3a9b7c299041909c613882fea38347045ab536796fe101c5aa50cd8efa4332995c9f5007e023c048808d26ce31d4995429f853e005a9b6cb910c1e2e82935c7cb24d54dae3c992a90fd14da61df87988d97025c3655367811e024404690b2a6cb087c5b4536384a60daa9b0c21b1e6d4d7e5e28b2316fe290459e514da29a30e29aecee710a64b2c5b98b2f20a62d7a714c2351c514d6e42992cb165e35045af5331a5964cc4597535981ee44c29abc6a70cad4d56341870082530dac0948372a6034c04311861317114d4e5b0840116e94d466c4913106e14d3e56e8b3ca69b2db41018b3e9f733ee45b9534b96d610045bf5277a4ee2f7a9a4c6ad0cb24c2c0d78805100e1c0a9a3c40720ed427e29a909ea68b479c1065343807e01040085341968a0e345c34fab9f562e0299fc2cb07e94cf629a86a90cad4b463ca905b25a21fa299dc3b3267306940a8533780960ea414142b78ff20adc3fa4931876e24c41da533582ae01d2986c84526194cce00a815b10d14cc61f08b5ea64f31a451b4e9d830e3a728d3c27508ed45ae0f2813694172dbc5938bd117ae2e0c5058b589d6f11e423e83a51ca5282619b8b58937f36947838a6488e702fc01f4105820a19cc23986ad25e61964287850b1d6d11ce4df81051412) (q (ReplayFast.packedGroup 6 0x1e043a8867304fe490c8ee92471436364441b88390c0e183c9b693010bba2cd438480d301ae0e3452a80751aea2ddc9a48130a48f1e043a8924724ae20da8eec6730d4e18948ee52578ce6181c3078ba726ae082473852478f0219cc921827f0ea2210442f88630f6a0fe46f288c4a48704147e88fd714a93aae03381270f021d445cb8eab16c22ccc92392431432322441b883920f62b7430392831dca0e349e186bd0f3a03ec5ba925b1bea4aba921cb611082218c71f83f926a62d2c41b907b073e4a0c77286b90d7a4d441239242a48f1e045998b6110822e443848acb148e1d4431d86d30ce64cf49238a1b1432271c6c88c89274e131441b883915ba3514972931d0c0e0e4c3ce8cc10d4e1ab42ee8afd02d64e7492d80d31aea023a923c78116c2217c4318e3f0f6a0fe49a986d516953aae09387810ea23aac599883710724a0c7728375071a4f0c07d8cd516e9449e9418f6d1dc93aae3c0875104fe20e4599838d27862dd46cbc41f21f11be6193888323c611f437c81e927d523162ee91d714b2478c89346d5873e0c9c3c0827f110611fc23c81e903c607ac03a93eb00960b3c2d88283048e36222f6c21512610a8697293f084ff16dc9f2406784fe2f744208bc917a21c2434181271682019c5b783310bda47349d791110cae0504297853500ea055c0ad939f13ea1f3c18e82a126ee496c1fc879d248d17b65b78b4110822f245e88709024e1e045ca8ae7154e298c3418751055201bc3d883231d5604145df86930d2a17b450689c71b2243646ba88c50cde1b5496948c5940e2534506893314222efc34a869324ee0aa419883d710822f445738aa714c61a0c6cb92d3250a2d642c88f7b1d0a03340e8804b06ea0d4c462820f02820a0c32f8c8f048e090c6c4820924ae27d2942c33107ae21042078d3b1c064ef43e1816f010a0d4c4908cb89b2f2efc1eb8841172a185c2c8840f1a76365c9de45ed8d262d045b7833110822b9c5538a630d064b5c330866d0cb24fc49b4814125162862033cb4117ba21045738aa714c61a0c3c0875127ee1ec419192db1c0244345ac83eb059e0cbc5c18bf317ea3ff4942893f1316036c2f68f05174a08ac0339336a5a722c47ab88bd0f864b4a9bdc66d0f52383a172cc2705ca21829b4c8410d261a5478093f111624e34430510d853a443465089f4a63b1d4441b86070bba41ec32c91e52006078467652e58f560f6473951dda6ae08242fe427fa3ba29543d8880d101609fc34181270f021d448e693af03061c0c83d51dda3ba04143418751239a4ebc32b852f1ffe37942ee527b889e22c292dd0a724b6005a907c01f241d496e3e793089aeb14dc24d8d7518754776341827f1d56049c3c0875120f545de5b38d45167141ee41b8839278e4f0c30a93c49d5701bc039867318f644449a4816723ba4c746924ca184460a6c16a49fd874a07ac24049f78a6e285a402d37d01ea17fa13fc68304fe1ec49fb427f8d06049c3c0875104fe2e3c40289c19cf22ee2402d3f700e638043399349189e4cf440289ba920314bc879427f824e1e043a8827f12022e4473c8bba92031a0c9fb829d00e6240411192a126f63282480c68327ee0c8c14e80731c0224040b2936b221a197c1f582cf0a6a22242dd8821244a4774755843301a6096499b490193ee39e44f1427f8d0638043a8867318f64cf4627890102c620144e08131188227f2098c673267a20144e08323053a0414098875111060fac9bd827f090211e40f5841f200e20e2755d36b22ee0052700c537214e4e549c24ca184862bb65f58e30900b4e5400b41318b6e4f7a093c12719422dbc5ee88050f3a2f243c387b114aa04c42b78b6f229e2e0c5938bd125aa07a4823863716162d041eb8aec82632dbc34181310add32860938bdd100a1e745938bc917a21ec452a87af239a2d049d98d0119422e0a6cfc19f0dc5168e4c385a2994330247674805824e2f744208105164e2f243c38b4104363aac6508d9f16de15bc1eb83310c6219cc40285dd1436031c49983529b3f32843c38127164e2f245a0821b1d564fd45ee884117a21c245738a6309ca1d44a0391e3177e4b9450d8a19138e32246cf8a051d1e41ec030896d094e12244c5832f23ae107c5ac4ca18f0e049c5938bc91682086c7558bdd17064e0c80e8ca128022dbca03925b25b61b2c93d86cf038206fc9b48e00a4f7222429a87cd0b5e142c3cb82c124f54b6e96d936b246e1f343e7939f02c63ccc9d752379d2a48dc4fa52db886610c49cf85350f9a4b6c3cb525b8c4e496c35e86b927c5501e3398131267a1ab49f1d395273d3aae9fa8b4117ba04145938683026215bc93b8b6f0c4e3aac92d8b5906f24f8c8f193fd1cb2501a9f1cb412706500292dd3cd0206496c9f15407a74627d4a02c16526d6323c1e586bd05460052402c863100a01445b748058b724f948f1880510c5500e8798e590a5e478aa00cb8315ce2a9c5318b5917e6353c4998ffca7ff1f042618734a7fb1084211939e9d571f342d784cf1d554fee2198431273d168e60585a3039a1b8a1f1ca0518120f8a093c12716421d447b88b3aa7ef473448053a38a6e4e8a093c78727ea1d4409387b11016203452a91cd27ee15bc8e6875127f64ecc98353fb965e4fe67c38b14a76705749d953f78c621c1c0f49306824f) (ReplayFast.packedGroup 6 0x19cc3188d3f106e20e41ba818510be286c4e38d91098a309c2ee822b167e4cf41c9837d16122d5c0698e2f06de34c4213826c830b0dd431886730f6a061499e86a70d5a26ac3098b0903d6013409e90ff22623916213824706360bfc04d82829a7f210410f87090ea21a0c41b8839030a0a6469f89ab0bca178439a89cf13462cfc1988e3716da0fe487c42998c6219cc25885b30bba1bfc63d81eb200506161ba86310ce61ed499e911118f6195c2978d3f1356184c58481eb009a04fc09e81851ffe06dc8988473226e499c1908241053134fe59f839306fa34fc5844d7586fa355a647c067253e1d446478d75178e2df46188b3a9aeb35d45c28b431c030e347184ddf859e4e626bac21f1702310459f4c8f967a31045bf4c79871a2bd253cd111264642ca4d5cba3043e2e9a27aceb70789019e0338bdf0ea226ac3c08b9909ea39e45e14a6d8166033a4e0c8211e861e5a27ac9ab00ce13d43c08b990d4e2ea45ef860f1ba526ae0338b2b179a2f7c7c38b4489eb019c5ef875109ea2f0c4d587811cf22e624d5c06709ea27042b78b7289eb019c4d58bdf110619cc9ea8b99168a29b427a8b0e94db1d441c98dde9383019c4d58a6d189e270488891e313e61ebc4804a6d80ce26ac8e683eb0f620a7470083c90ca605948cf89f29383313c88889f3054a39641e481b902ba295492d49ab80ce2f7c462c7510df34d0441c46f1853a0f22375c2eb10411b5e3918c791a9d1b560e08fa08d970cc44914623863e1f3c37844f58c664e1a221c0190dad0a7e52a87cf1e41068e1cf8ad915624d0a098c3cf071a1152093cb6306622cd2088cb6706622ce2033c067024e1e043a8813114c62a9c5738bd117922e545ee8709108237ec0888bbf053e2dbc2218ba5250612fc3118a1b1432271c67d8d911912253c27a90d91fc217dc9728f010f8630a45a08c0b03464a02311c4bf10821c246fd8ae7154e298c43188bf1c7e0fe427a8b8316b226544e791270bed110e098829f16de04445df8751024e1e045ca806717ba21045e88bc90e1237ec5738aa714c618ec2ef84430c46286c50c89c71912253c27a90d925ca3c0445c889d12422d04475833125024ef44c580bb02a2173403f800b0521188e5df87510f022e544208bd10e1237ec5738aa714c6218c45f8e3f07f22e0c5ac839f15623db477284f51366273c2cc82a1141a271c56c89f50a6e3ba432e8e9d098a35d227ac9c519124364150444396de210433091cd0cf645345c184431432322496b44438f62217c4318e3f0f6a0fe45ac8fa3073e2ac44fa853718750a7e0988111177e1d440938781172a019c5ee884117a22f243848dfb15ce2a9c5318443143628644e38cfb1b22322426290d9248e13d414f8ba525063f848d684b716821f0c2e38e8f089e22d44588895117a07d40cc89f514da1b2c627429f8ea204c45e88bc90e12110c50d8d91138e1314923829f280a27d492b827e853f049c0988bdd1082110c50c8c890ea22f445e48709143636444e384c5248e13d414f87cd0f9e4e7c0e09066853f049c0988bdd1082110c50c8c890ea22f445e48709143636444e384c5248e13d40888781172a0a7c4fa8165189e43a46f48c8f1c8a14bc2dd93fd063a2e0c95b8b410f3a3b3a27ac661239a214c3d88323079a4432221c11102622f744208067024e1e0442f88630f6a0fe413f816526d6501479986cb239a29b49218de9037e14bc6c78639118909fe74a923713ea1ec452a8537239a3f5a088c751024e1e040988b9500ce2f744208bd117921c248ee8ba502222dbc13f8a1b1432271c6c88c89129e436467a87b516de1b4c5738a630c762d041eb833125ae113c56e8cc10f3a3fd213fc85f10c622fc71f87b507f22e0c36a8b588223049c3c08131172a2f448ee8ba5097e19cc99e827f0ea2019c5ee884117921c246fd8ae714c6490c0888a1b19f6364466c8cf5248e1ed422184b70bee036c6238b5927f609e2221c6070c46177458580d301ae3bac046808f1f3904465a084bf0ce61b4c5ee88410e1237ec5738aa704b61fac42f88630f6a1f0c1fc88c50c0e18cc37c8b0b17064e0c5f9838b081622dc44f808513562624495844312be25dc4ca84f51a8e17dc08a811110620b743d5907e88871b4c5ee88410c76271464490d91a823b3c338879d02d64b6c37580748263049c3c0875102622e3c4e08b8f178a477476a8b9e8263049c3c087510c763aac0988443143628644e38d91191220dc303860f0c2a4a1497d92831dca2f045dd8a5315ae4b949d38709098a41ec8bb8b390d7a19846608add0bba05ac3ce80d31aea496c53c52858ea220dc303867323ba4db49808ba716c61c242628b35263a177456e86ad2606034c3ce925b0a6e27fa893ccd901b608ac0084443888604c4947806710c60fe475581270f021d4441b861525f63b9445f8e3f16f62d441d29126888704c494780671d56049c3a88673088620da77ccb2f117e2cc2375c3230dd5110e43183f910be1ed43c0860f0c36110c5b188bf1c7e2ddc36a8bec88874f2c3538ef92712110a098ceab024e1e043a88131106e20e430a92831dca0dd459c838d06fa2dec8408b50a4af36bc3fe816324b50a7e1528c591dd61e5429a806f0f3a4fdc62d86bd041e32fc14f52478a6e35d40ae867b0cb904c67558067024e))) (q (ReplayFast.packedGroup 6 0x322465a894f18721984231923d147a1b044368e1d24b604bc593924394822d02097c8151016041488a878107de04ba51ec659028228f495e523d8d76395432c83f9277148de1fc8876a2ef0e445305127802e00644dd510d8d76443485993cd275a421c3ec92d8a21b1aec85993ad210e1f6483390bea1d310ec43950678d7606f40dc880d0cbd28f61fc9086901b4f349c9427180ce1f2c138880b101a295451e90670d5619dc869c1e90e05419e033906721661d4443886bf21a641ea85ec3a508fd41ee00a801926513da621b8e95011d28f613880670f96202c859875110e21aac9d08781260d119e9658f6884e309c488680670f9609c443f906724b6449c2338463183221c43558a3d0f023f9443f90d29fcb00543f7924d1fc928f6033887f0f961e1c8bb83271041119e033887f224e1f2c833925b0ce619ec9f591770f0216bc52e90671a5221dc2168aa5217909c603387cb0ea209c4859846721d21e0451e846310e21b043558be924b64ad251ec7cb0ce6473433c917706462082233c06704e2119c51e84630d82496c35586bf0f9642cc082907b0f024bbc92d822507de118c0479237248649aa91bc3ef0f964bac439507b8ea24e8251ec7cb14b9119e0338c7f04e3019c3a8887d247a48dc233412f811e09c403a815b01aa17740cb8639025e0312138c817147a0a5c13844678ea2119c91e806710fa41ea654c15119520c3a923d3f5011e28f403a924382b603542ee81970c6a07ca51ec297147948f63c090e888cf019c43e875121d21e0423392378d764e82233c7cb08ce4fda8bbcc7f0d7e16ea893c07100e649aa231c53708c5443655c8066a1d31d4498350bd802a26f2859c6bb10e1419e21786c110ed402e07a803e9feb1f2c85e42db93a637743dd8c2705b61fda722c7511c893f867a78b669faf0e6441c4fa19672186457a4f5b965e0e4c57c4f4996123d3c5de4edf85e6082c12c4eb79092385c7ad4e6d8afe1e5a70bc8491e91323e15183c8918b0b3c1658282877b2dfc1c68b3c830b16fc28b406780ce4a7c0c283bd17862d144628f4f161d23160c2875100ce4a7c1de87850f06231431a8837258223847bc80fb0d721af46fa922094f3285c9fb48c5830a019c5ed8bd5253e2e1c6188b44877b06145f0806717b62f345ea929f0f0a096c3c187510c761b4c41b88390c0e0dd44628b4525820e4c1be8b0f03d6013483a813f027a2ea407b8673077a273c53c8ee7267a107c75b922094f30dd43cf8709155e29ac53c8a0d138e328c10a83411316178c2e385c519b21cd444887bb151129e65358aef15ba113c428884f16e60f341f48cc1083e48ac29d83c308ee0b047ff43bd968a2f6c5e68be10f3e2f544e28c8919462b741078b73074a07ac31b804d027e04f405f8673267a0ef43568edf2442107c89643bd8cb24fdc0b18a78830b019c94f8751030a385c1de8be397c620da1dec1851c2e323c033929f0f061e143a888371072181c73292e9009a363407d8f7903be18046fa86b9003200541de4e17830a019c94f87511cda385c41b8eab043e26ac3058bc09d572eec3058ba09c2f2ef470b8ba29cdb019c0c28c8f253e1e0c3c287511cda3aac41b8f21043e3e765e0861916193c865dd8619160d3aae03387850f064a7c64781851cda1d443178eab168620e41be8b5b1ef203ec35c86bd1bea27e2755c21f17762cf441b883906fa2d5480580fb0d721af46fa8dea9d3b2f4c5a18ec116b539b65de8b3f1cda3d3c5844e6d8ea218bc026883906fa2d5c7bc80fb1b1a06d435c86011bea005426583bd802e010a14ccbbb1cda2c1a14ac21f177906166478067253e1e0c3c28751030a2f1c5e28bcb0f6e21041de8b9f052a217c41c8a1906ea322441b86070c262c1433981eb009a4cf4974813f027a035c07b91310636109c123847705060f348e482cf10a20fd43ce9402852b061403387850f064a7c64783bd178a2f1c3a88b3b1d3a1a0c5cf8bcb0f6e1d441d281eb0c6e013409f813d017e3aac50d8d91106e20e42f292e90e7603dc339829901ae4cf4888822b00ea1964898803f19da0a549504eab874a013431b81eb027a1a0c3a88ecd07f220e497480f70ce61bfc2d69351254e31ea1dec75116760ef474ecb051c8b0e4c41c43bda0ea4ba441c41858da6323c033929f0f061e143a8863b030a2b7c52d8bcf17a61e7c42083bd1d562e8459e88371072181c309837506fa19cc5838b5503d6013409e80f71c8a217c50c8a1d191237744278e73089e05fc9374e458f6a4cf47228dea877b1d443418eab174220dc41c86070c2619cc583837503d6013459e813d0dfe0df42d68b5501ee31ec9518deb25fa0ef474e4eab8ea220e459e839306fa2c1c83a8b549d3b0c6c0f5804d027e11dc2108cec830b323c033929f0f061e143a88709030a2f643db8eab106e20e430383751d3a26ac3098b0d03d601345a1813f027a0df45ad80f71e42286c4e38d91098a280466b84b50456145c69885ad084e44c2790c0f70ce621941fc933d22623ade12381289d3b3a74586839316853aae0338185191e4a7c3c187850ea21a0c339863110720dd45a1839306fa2c345ad81eb009a41d409e86ff01ee16b48988c7b084e4a9a74ed07516b634fe1be8b4284db090491e41858e12323c033929f0f061e143a8821f1082) (q (ReplayFast.packedGroup 6 0x1adc8434be997d2313a940c331261939c63128e70954b2a948885261908a4a02911c39f24c1430e30490c29a2718bc68951738c5245ca77ac3ad1de9238e42c928e90df21bc9114497892e238a031c2d300c5432e1d290caa5bb1a440e686e0a5b71ee460552d397f22cfa432c4090f862192967c0af12614b2e4128eb90b752bc680d8cab15e14b2626f8c749abf171c6af52bf8a3a147c7c48589230e21ea57bcafb07f62bda6aec3370702357295cc3371fda38a214acbc117722eec14a8bc2a56f262c7fe4f399e723ff27ddc3771f754abe2b78b6aa557271c62d528b87f22bc27e6cfcd19e926ee00a89baa50b0de4540527fa69a2f6a93ec2f904b149be5ec87b717c1495e2b187b2830b010c0488184a48f3bb45e6520f8a5e19d432b4e479c8e213a8d9cff516e5449e00a91269feb4d945b6485790ae17fa66eca0d1ce5215e2fe820910ad32f61bc8b4090af195c8d9865e901b10b443d429990ae019c14c8cdd0fc21f8c9cf842f03321ed45e88bc90e1204bc3c28b6f17ae2b9c531875117ba21143cf8cbd2222196432b816102ae06dc297878b13ea203413c807503ea2e945ac8321066e32841e68851141a283c6c88ff5131532f614c8bc9025e2f745b78cdd00ce1f843f1939f0f6a1e0c3308b410ea204bc5eb879f108a213c5e88a0d138e328c6c881990e120cc410a8cbd0f3e213c5068d91141e2f443848ae714c62e9489f8ff585b61cd42e38ffa997b019c3a88cbd1fe9215e14c8cdd00ce1f8c3f0939f17062f445e48709025e1e0c3c28b6f17ae1d445ee88450f3e445c1e88a0d140e37044e3894d19461c7c907843d10ea215c4454387870e29d266ec299179204bc5eb8bdd0f3e2dbc033875110f6337460c8659247a05040dc8b59248a4e7c2168b8299bb21ec5e48bd717ba1e7c5b7884517a21c243308387109e4b2466e8a0d141e281c91e89c7129a328c16d924717064936216842f273d491e42283d1241d491619b884507a2445c1fd9244a47b1194924924d10f5483e5538a6316b20cdc1fd83b50766262c0fc8cb9091202ec9c54dc1860a1eec6e051b7894e16743fd5187812a4ae288ac43b10f5443604a801d0a62059c32f43b9851e0ee2884c54b27c1435e59d87091679429e4408d28a10f220486b507b9862008275fc7e11d7d41a696a918d0cad419e0f386fe877305041dc4d5ba6124ccc04745138a6a285a232d27f10f50a660978783053211943398c7b25f2144c0d78d5a9feb189c96e4cdd8a6a29d2232c067025e1e0c14c887510e2337417e87510fc21194217843d265d337617e9067279a31548db913087e728e416283f2989329e409e90ff087644c253cc1b3037a04f21c3c52f18910a6653c812f0f061e140338299110219cc32b852f070e215e3398657222231ec3c58791020a356c8c68161011a0fbc111820d04ea32821c3cc7b070e14460dc887a870f1d446ad81050a2221ec3d98cbf059a0b44955429980ce04bc3c2878314f2222c14c8751070e215a612c32108ed215e14c875110f61f8c23288572222196483484e302c2055c897852f0f161e440468075020a4a8413d8de50a2d215e43d87e308ca473433c83210b7e374c3038cdd074a01340ef813f08ee175c16982c50a2e142661284e288cb1d4483d4387911610bc435927f08ca11a46ec883685331d4431393cd24fa4b749d184b50a123fd472a87b50fc644c407c80ff020606dc9be86590cbe4ebc14d82230cc21e2c19082d5079a11ac462822b0532283442b8bd317962c345ad83871c610a666c8873b05313fd6216906722613766303918719b9356e3398c7b0c6231fe67685dc94f304bc03387e10a6a29e463f8a7499e7211495f4c7f8ac6195a53cc53500ce1f843c94a3d88724dac04648178cb21c0c0d7818325e109c642293bc825f04bc1388067102e09fe70e87d9086e09fc9bc8be8902f019c40b908693834424506481784e2019c097843708724e7c40b93ac844b14d411293c91831228629a8a78902f019c138812f086e10e49cf880b214d04be1388067025e21fc40b8dd91c3a019c43f87d910e5205e138812f00ce10bc216939f10fe4eb2112ca55214d04be0338ff504e22dbc03387cb025e31fc1128872902b0f444228c89129e445c67983b2844b09c40338e1d0d7e1a0c8868ba50f962efc5c18bdd17922f445738aa714c61d4421d82ef05ea2d64112893d12be26544d989cf1c522c9c3c08b9513824a0c25f8d47096e1e7452a859919b217dc2e392a502d608dc1ad8c4b111e3c6462d82b31161089613880670d7e2f7464491170f3a4e92097c06704e21f2c5e88bc9101628f44e788150d821aec4368e1d24b604bc3c3880b0d82496c08287cb07de089452e8463248d04be5d2881710161d443c08b95097e336411582ff052e4734907812e902b019c450827117ba2e0c5df880b00ce2f2451e8d5b139e24f408288150f962dbc5e89115247a2c9c8538e2916b210f4926c43b273d48f65d287090ea21e045ca84bf26fe3364173923ca22b118c88a8c190cb24c2c9df523d96de2d0419883f9108a2a9c5318661239a2a9496b92cf05523e8c4fa8a0d03fa02ac4c582910b8a4e2a6adc0670f9609c45b78e5507f22d044af893d20360cc458586291ef617fc5ac80db1ab528f640587cb16de2f745c183d1108a) (ReplayFast.packedGroup 6 0x22aca0980e5008d0c2677d904b0611311e2cf875d097e25d44bd8c5d19f23f7c4db8d47096e17dc3dc86e5105a171c0ce81d50e72311c70a542f8d761aac94184950d7e1b04445942f1c7a2dd44f18bfb22022d2aa19c79d1fa950be6f58fe322022d5281cc633207150463ad876117254f9633993619fa2177299fcb75071a2cca979c75522e71d845c75147863250ba715c7d910fe0c7c71550d586460a34168881e9fc72fec5bf4ed9967a0f5c5e94c7f88f64cfc23f48a18876415a24ac495199231fc43f822510fa1aec72f88a1154a1f6c7f186610cf6473433c8a550b761e547d18fd505824e1c6d2881f087a06f40d987510efa0e9c2ff91730c0e3b6441b8bc917ba2c9c5b7936116813f8e1128e5f154a1f6c32b8659228e14bc0dc880b1ab6369263fc4950d76397c4508aa525e63ba43398cb118f618940de8c7e91431f6c35d9407114230bc6d24f0797962d0c7c38b28892b125433986ab18f630648888e5f0372137465f909c892b1f6ca1984951cbe21c45528ee9044a137484e8745197e0be43be880b037210f43ca93af05360952774cee90c731f6c4388e5f239a144c31c888b085e3692774ce5f0fb6306432c86390372369224ac7db28661afc360943114ba3c1c86a8ea71dd21254a084ee98fb63ba429b84dd213a32fc1798d7b10161e52774d40b1dd20bd46bd4f078d7e1b0478387db14ba50c4a198fe309ba007429b93e50cba01c47794fe39fc64f22a1bd1ed107550d63b88b8e9c172e545eb8bc91c162f728a3c657278a451aa07c76717910b565ec8765179509be190847704de0b528a3c65903724f7a31cc7e7228e21c4216888a892b3b6c00e940f0e8a1d1c981865d092a094c2ee816724ce0e9c31c81830269435643f90d4a50b2f245ee8b2716de2d649428b40a397472c5b354338fb63da4a1888a11cbe10e46d254318d7e1b046d2431787d60c5c23b542f8b76207a837cbcb253641baa16c76b0eda2c6257bcaf715f1504635f86c1282150ae0e98456a8530dec68a52ff88764bfaa13c24b065950967c48558a84736f41b954218d7e1b0400c533387c24cca04cc0c70131507e4e38ca2a83b1afc3f088a0a837005400c803ca6a722c410a8d5e862b388418a5295a6a6416c94a431596c62d1c57c8b2f01ca0754a094297852e0c5417f541981ca0754a0bc3fb28252bc65b88b8517822d6c5868b4315e22e9aa0acfd10f35504e1b08cab24694d7e9af8b6aa1b71f7c86d541189ba4f22a07d3c509324f22a06c5372275502e3ef879aa21b197c32b818922193c1e00f801709ba1f9c78354098fce023c2668744a80f10dc8a354058ab616faa01c93f1aad500669a80169b7721046dd885ea7fb2e142038b5aa7e3161c2c5874485db0bc4176874685ef0bcc17b8746a7d70a743d88794a7cb299429b8a749d8f01c476353e38a6a1f7462c53e189ae126a9efd3c9197e31543a353cf8032005c9c353cb96760cbc5a953c98e96416c3a253c78fba340a9e2c5850b021d129dfc57b0e093c5e25f8f16a77b1ed457253b9824a1bfa79fc32f1e7d4ece42088631a0a39ca572c84115c94eb61688226a74b2da45b58b7316da087c5b84d079082341a4d5c9ab17414e665838b09043e2c1291fd23f16fd4e4e0d08456a7232d749c6d31116a94cce19783771bd14c86049809526652a6654c9320a2d32cf45a28b4322d22cea9c5c07100de1eca9c4c2fb0f3530ae52b8a9b15b630aa9c3c043007e18129c2d05b22514dfe18e936b848e0a2a9b4c43127214d9608191309e1f101c19783771e1d156628e851b0ab216fa714cb7d16a638a459053539b120cb29a8c4312259355e1bb8d56a69317f41048656a52b0bc41454f1585a60fda688c0fb1a2136566ca88609bd33c544294a3d9ed2005c94a8a3c98a71ecc92b8c5293e737a44f9474d8eba1d32708cd8922623844868534389824f3a399c32f06ee1ccc95b5337887228f24ddc9bb147a449c7b4cf6902ca310a51ec1631b5e28f24ddc437252a10e400c89ba947b024c3608a3d266714dc9c24f698fc60a8c7b485370f354ca621b87e322514c76431885f07f21ed474a52b790820cbc2038377256d26ae4d58b9ea6234c445ad5299908a21245f0523fa5322df27b7c1d51edd415e1d1923e8e671ccc82b530d809e43ea715c8231c562072982ca19117d40c6216903093c7005400c801713c54be61bb8d4f069e08547aa52ef8aba16fa975c5c5098235e2938c63703c21c02756c6370b723ab21ffc3ff257544e602691389e1b0eb47864ebf82c23afa936d13124e1256e423895a9457027451541938876064a859c75726fd33263ed90b31af6332443886c5197e1d3c6d282f50f363f542ab9198a2970d8407480e724d940be423914a9f4b40bc7d251398c6a44e2399c0390e65390e0158e429bb337645f74185807a061275fcebf266549c66c4927089771a8425d405190b201427e5c4c31f9537063a98dc085b71d4c16d4311813e0c426f7c4d91bdd4a9e2109304a54706dc951528f81264a9a8bdc6730cad28ae0128a2a83271f9c8bd418b8326062a61ec78f18794086361902080cb1d5403246238de6188a112c6bf044908ce3ac82329967186c6595233a46604e28dac6bb236946c621a91b09a2b0cc468a4d858c1a361214fc06f053d3da63f18f68a10f)))) (q (q (ReplayFast.packedGroup 6 0x3140a0865525521e6c3ce828f1c162d045b78bdd15ba40fc940454b852e3bcc140865d0f0a013c897854b0a310a5e038806f14ea1ecc29b8c8a85033bcc32e85370a5e023c03a822304824d1213dc7e30d76045471580bf102e2a345f386c10d7e031c2e993030a6e14bc897854b0a2e1454184828104f64d14239808f0a0e035403a931f052e1e741fc802d085a2bc49398bf5191234548e58315862a2d7a40bc6350bba4c0c29b912f08c9141e21d924081b3401c6498af4817f04543ed94311c7a38ac36086bf0d76215c54886550a5e141c2ee80c701b2035405f8075263e1e7497f881716822dbc5ee8b5928522c2a40bca8d1c15036606c8a6500de314c98445078ba6205c0628109201a094c2834a91a6061e6c2ee82f305ee1dfc5484e3d8a6e125242bc635044a177442b80d70a6e14bc532807523ce4c2416891489c571b0435f86bb1ed228f470e94211b1200545508043004242743a5cf6917f237aa27fc4ff0e95382e41b883b200e42826fcc3a51d89311e00c8184983b2f6459f83d716d9306e76c8b6a94a3182c58f454b89323bc22a2c54b0a8a1b7a4f1c3751e5a3cac216836c937704541b980891b7a0c24897865c90af4c0c2ee8495102f023c4df824f0a0f141c3a34495899a126a232cef10a2a145c026878486131e140278518844b034c31a85dc822b089423287cb022a422a112c309022a11945ee87cb10ae2dbc24a82991792089404a8e230cc219ec8e6867916824b5c52a85bb141a206c40f893310fe0c8c5c1851194822c9a112c309022a11943e58857092a0a64288867b239a19e452a8225228e4e7a288c309022a11945ee87cb10ae2dbc24a8299183219649cf8141188e21ec5a0879d07f233ca270c42d0fc621da232c11508ca215c9078673183216f463d8511035e1bfc3038093102e2204184849513c62e945ee8b9517a22f5c3ae8b6f179213843cf87b5254a274c859451188ca19cc60c8309273e1f8c270c30908ca19cc60c8115247a2d645ee8c7b02822f5c42b8b6f17921e7c438924511022e0a232c4e103320c245ca8bd7177e167c24a8bd10eba215c5b78ae7154e298c08a8bc90e12144433091cd05522f74422879f1a72382c4278e47094a281c50887b50f721eec4a689b909521194605928316b2246c61486e7066e32e41ed816d076d144624a830917a22f2438484e1012a2e545eb8bbf0eba04544f18ba50a221ed460d879f17b9144608a85110cb113861848bd710ae2dbc08a8bc913761f8429a84e10cbe39545ee814116820fe43cf8cf293770c2408a939f101b1f8c40691fa90af0c247b4941d266e4e7a184c115061237e408a83090ce6306432b852f0b7a31ec42b81af0dfe181c24a918090af12545f38115061219cc32b8c7b10ae33b46f293e490af125418491dd0ce630647b489bb1bd64e746b243098612294424a812f0f96045460e8e55154a38ac26f8857037a31d2715c7cb183214d433d91cd236a29542bd942e90af04543e58e55154a125442b862909be42fc63a843b122e42ba711d1110cae1964297815714aa4c2a60ed2831e864a0c24a8b911d6a2f12528c115136f1f2c4bdd3eb27ed12a672a8871085e222a184c309022a125425489b710ae25ec3f090bf0b9e278e888865909be06dc63a497b936e1254254811510ae25ec1848e55085e42fc2e78c18936f4a0c9a984950952278c3da8b9117762f3c5b58bd31db21dc42cf8845136e39224f1d283092a0454232935313c517066af89a289c3045424a8c190a6a443433c84e10b824b7a4f1cb3d1da62d524dbc79f178925ee2548115092a222c4db87e113c625ec43a8aa5037a43024bdc495022a0c2444589b70fc225eca0893a093c7125408a8309111626dc3f0897b002a005c6e6801920f61fba4bdcb91177637ac30a8e2312f526de445811510e125ee7f18b5489530c2424a897b282212a43f093372262006496493a092f7125425487e1266e37aa254c1151c350c2608a87e3101a04543f191fa822b0c2435586bf092a278c70e811517ae04bc715411593c62e543558bbf0b3e12545e8875d1c3a3da45b786bb174a12fc16b830917ba2b9c5538a6308964a0c34184a9022a2d02254c97712ea25ec6448cf91fbe26dc7ed85f70f7229443724115908a0cc4515859f183a19bc336875d097e13cc27b84a9141a281c5088cfb1fbe26e42fb87b9022912a677d8add116a1e7c4b584a894571c3c97549e386121aec3559283092a1b0435f8a2b025e38ac4f18e3d1bd550f63ce879694571aec355928314564d4ea088836a6734ce41db41158dca067408a8fbc94571aac24a8b91177636a45e743098d7e1aac18487cb092a28ac70e827f17ba1aec341812f17a22dbc9a98b40a8770bac3ca5353866221145ca8ba5097e2b9c5538a6325062f2438487571af2311c3ce9353254a312c86c53538f3a2954952816b18961c8410e9352a8732dfc5e98b6b248a2d52515c6ab092a1aec515542f8f2e0b0440f4a2ba50628ac7a1d2f3106d311e95487951e860bac40f4a2b877a20ea505c4432412373476887ee86131aec3559283092a1a0ca178a63154e2b9c5ca8e1d177e2f445d28b8317ae0b5c7b484bf0eba167c5b78c4709ee222c5ee91011416096c5ac833717060fec5ee8ae714c62d0460e8bf50cda19bc1848c291456) (q (ReplayFast.packedGroup 6 0x4549fa812f02560934880827f07de00c425686c10d762a340f983a911fa0c24047925b0f3a0a5c712831d048214341454297a86e0a5a126ca5500ea0c6440e412b804209fc1f78115006212b436086bf27ea1f2c2ed8109025607cc47e8197011e19548f3879a8257008408a93f5021200c42ed85d104fe0fbc25686c10d7e1aec09787cb02562d045b78bc917ba2e0c198824d24b6356c04781971b1e071406d80f317ea505c5ac424d8f3a203c88b8a0d1266290459390db058d04ae010811527ea042403787cb10ae00c42ed886d04fe0fbc35d812f049a006c0ad88fd018a089c095812d01e60a345f58f2f107249d43b684a8849b045425680210d821afc3e58309011e479c9bb824d010f47647c040318d821afc08a8021025e1f2c13f80870cf64734289864f14aa27dc14f87971c3a3624a0d803105820a1c7f240878d821afc35d808710d3282c70e43159da23732140c31516cd021e010811527ea021c084ca5510d1021e36088c703e6008408a827f07de1aec47e8107010e04247108281151a175247ec15b1fe5231e01081150c6a177406b8a55263e49aa42bc811287509fe36086bf0d76008413f8f69147a2704a108e111542465a2f7c96f0bde270a40bd1d91071203602688fc8bab20ec1de84c5231115f65df8b4116de2f745c18b0b25ae412c80d44fd8496474a262cd6519de2c12135c63504d512a6528929088cb092414cc04d050d04be3bd812e852f2d045b78bc917062f447b08b26821310ec0844281977e2d045b78bdd174a2e0c5ac8b0b17ea5062126c43b049a0bfa13dc43b049a0dca0f7c13911fa01341d34161874601349bf41098a0e476a043c0870ef6093ca0440c1a79641ba05fc31d0af9008605f86ab0ce6195c297811518f63064318802102b62fa406081610bba4bc424e87e3021221ec3ce842d005a10ec13d84fd17ea059e5f38838820b38a45b44021817e1aac63d81150ce6306488881050c6207bc24e8021266e41a40469153035e06dc14d8e5f0dfe1c045f388170a1a22042ed88fd260e4a84121929280431fbc8988d89224e4e7c00b8c81007a008402189ff213a37ac25486131f0e3e7c4d68c3102cd07be05f86ab18f604543398c192222041431885dd200607bc99b9087037206dc72f8c8117ce0a64271851b009a04cc1b6932f08c907be3f79127273e005c9368a4882cf349c6e6410581261f8c14b8166817f02fc0f781050baa203460c92f50cb1042675f931f275d04160f78115017e12c435d86bf0d8216fc00a8f690fc617442ed8a750caa0314140810501e6215c3c2930c820b127440b8be70ba212c42df810917c6127440b8be7106e2a147558709020a43ec02688c6820b0414262879d1896283c41c837d16b62b745a342c7809a43ea140c27b05021ecc16682c705fe092412988c788ca3cac41d883924ea1d943a5c76d16490a0608282f70f2909ee65f93df118e1d3a0f7c115017e12b424e827b05022f9c3a585d50ba2203432c89bb266e454c0d781b7102e21d42ff888b03de38bc6fc8f8093774e7c89880170bfe2a84254474ba83a1d2a40bcbd717922f743cf84fc8c734cd49d744a997ce20dc4fa4281822a12c425686391cbe1f6c60c915327be231c4df427b822a02fc25686bb0d7e1b0418485d50ba212a440b8a8d04f61f8c14b82810f0a013ca124817817e127408a84ad061212a42ed85d117ce1b0435f86bb0962205ca12803d009a005c8f387e30f2a1e743d982d109fa4d141268f80902f12c425681050f0a1ecc168806f264644c489c45138d821afc40b801689fb2f5c5a08b6f17922f745e893151c1912a65f386bf0d763da451e92b51c390c2636086bf0fb626fca188a6509fa34ca0c2cbcb19b62f4a05fc0bf030a18e433c91cd022a20342e785d9061200744e0829909521f842df80150a2a457427144a9a3f621ec289842f00290c2605f81850c722f9c2e7880d0cf24734330811506120a643a585bf0a2a147c25a8a9127464df42ff80170536040c07c84a9009e1ed495089bb04562a945e48bdd17a24b5c6e48cd8954b20e48038fa0952306142e780bf0c7219e44068309053204543a585bf0a2a12d428f8be7239a19842718aa5281a27dc43a87b5111626ec546804d1c5e3e0423249c1a83a4cdc00a49bb97ce20dc5e48bdd17a24b5c38489c08e97025429a913a88cb4a145eb4309822a507451e9337188d08961d4828482cf024c7b48166830b02fc32c880d030a05846924185822a02fc32c8185200617743138607101a195c897852f222230641128ee905322f9c2718519061200f400b8157037201d443d822305361ed4106822b106e2f5c5a08b6f17922f745e8879f184e372456e4225817e19640c290030bba181c40691111832058c70d8a3d273e1f6c3a58020830b045432c8657225e14bc8888c190c6a08942ee818501ae28f489b8ee90bfe0a642718514817f1afc05f86790b7e1aec08a89bb0c6a29743ed87e3284211924ddc0bf0d762a3413d88178fc629722e9cbf517d62d0213dc6c10d7e38743f78cef1f3d02fe05f8e2b0d821afc35d8115102e2a3413d8e1d0a971fbc936883a84f7045435d8e2b017e205c36086bf0fc609ec2a5801b003a3bc42e9843b2202215c445830913764bbc8444857848e4404044888a8ba71f8c35d8a8d0212) (ReplayFast.packedGroup 6 0x2ee45e58f4b1925089614c822486570b041954c8399063d7a550c637009a2a8267ed0a918ca42aa0bdc69919fa42a2009c215000e004c1a6817b1a113bce424884b1dd32e1c0108b7889fb10ec21e84fd0a953b66453879a9da725945034ec5809a3de407d8d87036a44aa75fc76b1cf1396e36286c30a95395601b8039015229fa71ec85f05d2218a64cc3a5193138ae2cf86651c8d38a62e18fcc992f325c2a54e1d96ba28c45a64e1b887a152a70acb7920222c72082c93f13161c240824e11a30e21cc2c588749c171e7c73046e783aa185c3734deb8d1222fa6ecc3f9190915ce67387c10ae61cea6e6c2151f1e268a6e4c38d1ff9362616082869a1f3eb47de86e0954316e43c0851c935b0c9c3c08e4c8a974e7c00a854a926f230c49b439ba1561a647b24043880e0ddc1978aa8807b035c0f38136802f16cc7714015a73e00546878838802b00546e48dcc802b181c00b8019002a010c898839b135a18043038019002e005401e913124122a843098d271f3d0e6e1ba8607002e006400a8043007a44c41cd8f9f027a18040f58aa09a1f343c6f5939f0eaa449a687c0151b12005c00c80431a1d37261c687ee9127224c42f4daba50e2f7260cc6d3174e2c343068c18995b18ac6564da58cfa396a07ac0f901ea500401f4d8f8bf606fc9e44d85a3763c62671cce31f8603e490b41ed8dfa1c140c781ec9aef162428e49f388c627ca6adcad300422bba41fc615107d33d68838cf49a5f30247cb4cdd9b363372340c06f0d013496344914c9a2b347c3e491990f25324e5be8b051ede4b12645d1d52261306660c8b0c98eb0fe41e24c19970a30645ad4c47973a2e9c3328b9a98332f8493c8d8519fe286c49f8cfb1831309e50d893f1ebd30666bb900e93af3ee477a89d697e32d3c2038b7885db0bb46974089848e02225f5cf3322260f125f4ccff080e500c50d4be381ca183485247a38f421e8a3b4c21b0ed21e7c6cd44bd897212f46064af19ef20dbc1b686b30d5e32fa554c3e11e712a9645393888a3306fc364450185160a24190822684df01341d28a49064e49748658d8903be146416882c3059e09bc53c8d1f0e86140486a4519809a0c9c1d2925d2196091411344ab89560064264851883df07bc5d04691874a0134348828a8d931b2401086ce952307947514a658992145a033c02100cd294618d936a9493092418d828a8a33169c28c4a4197962f646ce8bdc947b26ac5d44a0b803a042a4ffce41049643724fcc57f0b161c1236bc5ff01f21b5a4fac93f1ff927065a38add165926fe5b78d15168106760cf819d06c126f674b8da487030e0458549bb8f622aa440e49b782a224c247ac19b02da23d247ed1ed1ae5231e0ef90bc90f31f6487448698932137242bd21121712056122806c8e9703e483146d7802a4f3a360c15103f20eda35fcbfb16b51aee43d8dab10e9144e3dd85128d57082c12a4691a196081c12c4655969a0df459a464f96ae0df459f45d18fa221fc438457d977635945dc45138472309a286d0f116a512a62218bd70e962f1a221cedd20262c9a18cc29717ae2f1c3b58b92852f0a5ca078b94862b1d548df430996ce2d441fd8b7a852f1d94a1a42818d2241b213fc38317e109363f19114845300dc70a41ef9aca2e7a095c47908fe478c169818d07e904565dd8761171904269798b9101ff1dac5e240c3970a0e0c5ad4033866e35e2018c77f0065008608a802100621aac43e93d4806300843e58115025e04ac33d91cd14aa00c443f824c806304ac8e680210f9619ec52a8fa313ee19840618031022a0424114808d03de09fc31380ff0bfd07be43d83f9036610f489e81ef0af909fe43d81b3087a44f40f78a8d286d07be31a80d303dd08a608a8021025e00c4061812b0f96473433d8a5504523e8c4fb939f002a4e1c50542298b5e14d4a1741f385821e5a095cc19018600c401087cb1c4627e400b86590282045409791d11a4a44443f7812b10fe293443b83f9084a26f44d390f50f3a33ca095cc19018600c401087cb1c461fbc8988d252222005c0218c752412110c18a939e821326dc01040c3822a00849fa80c30cf60422061cf69012600c432c8141222200843e59115022a04bc0f98879012e3884095849d04fe2fac11486270bfa39542ff84fb07f20be4177802d01b6030c40f808f0f3a4d14a1c820f050233cc5a38b6906c224ec8e7428197962dc45c28b5b0e121d541e786d684ff00c432c8141222200843e5911510f23da40498097022a4fd45a08b6f17ba2e0c5ac83fb19e61e746ad4229822a04ac01080310cb244443e59115025e07cc43c8f690126025c9fa8beb0ba204246ad887110f601bc0ad8183101e0be404792bf268a08a413e8dd9107507ce049809727be397a095cf69012600c432c8ced0282444401087cb222a21e404b811527ea231c2ee86271ab621ec3ce83f9005a2bc46798bf5050100c635d86bf0d8200c40958e1d2842005400b8aa103e50936192881c83e7008409587cb0fde00845268ed321a104ae010887f206100c6010812b00624734327829e82571b0435f86bb10d100c6010827f07de045435d812f27ea1f2c09591011c42093401880d710e60fe417a802d22ae1e6c5fa8655032e07140f98b6f17ba2e0c40a895f246907ce41d92751c623aaa018c0210f96))) (q (q (ReplayFast.packedGroup 6 0x429209acb111e5a0dd47958393026a220c4408b2b04062c5479d8af303d642f41f591e307da38bc8f8836b01e616a40b492d5267a0dac9c2854a8b530f2c10582f304ae01042a5921909ae14ac2d489bd0b1a158477e50bd88ee400416083c2a00347cc1b5413595e607ac58881351e7611fc23d82cb23e60dac79dc42b083e2cac1018b14826b2bcc0f58e9d026a18cc8d78325090211fc03184290a9616c42858704826b07ac74e8f3b0a9610a407b847b08fe0b2c80086371db604d40c891f107e940060f5904723f13cee0f585b10c661c1a74ec31f24bd1ad669490870d69387e0f586370e0d1ad635a854a996732548808e1f0a952bb659a8f3b0d1e00845a249418652207a35bc6b50d6d24ee2c586c88d6f1adc2a548e38b0e228e0df854a8fff003c5ea47fd8f9a1f3c2a541b1836606c41b947b9a082213a2b5c7530f7215ac3fa478d8e121c3411e465b9122128c61444418f5e1e743da87cf0f1a1f343e487fd0ffe200c400878b0f96152c0dc865b15da3a745f08441036607040de84230902238c5ee83f917962f4c5ad8b4306ea24ec59483a5161a0cbc4a092e106be08ac451875518b6083c1439001009525065e98bcb0eaa24f44a089c513a6473c0c28cb3107a127425a8b970c0e145249dc32f1a0224ec61a4e9d8f961f243e787cd0a962bb43da879d1d3a42fc5b983f9168a3b9c85e8adca17f1f3c3c687c90f961f342a581b90f5e1e2c32d83c89d3b1f2c3e4878b0f9e1f342a587af0cb62bb40dc878d217e11040d988030ffe1ed41fc84230902434474e879d21a62b7459d50d386ea1e747189324a1a30dd4860cb691c622dba791c3371fda3c8a85fc1b90f6a0fe422084231d3a2dac3ce934e9d3b281c63b8ecc88830f242204aed87f21e743da87fd100610a42198aed21823a745ea90bf179943062198ee708521ed43ce83f916be2dcc4308b2f1432322476750bf88660fe43ce87b50ffa200c2148aed1d3a2f7c3aa86f89d3b10cc77384290f6a1e741fc88611a0a119a576cbe117962f4c4718709170a2f845ee88610eaa286c4e38d9118b61cdc5608839041e08ac59483750509196e3da879d00c6196c576842908660fba576d1a5079a0fe457691e3217a21445ee8e9d179542f65038c7710c242f49234aeda34a0f341fc8aed10a2281c63b8861179a42f65ef8bd50eaa4b02576cbdd17962bb45e950b98f2a16143cc4ec38fba3b0a857c7950f36155c29c4f3f9e7e33fa850c1c10a95422e1cf8cd4a10710c48415089812a025c222507b97262e5c5c7821f172141b61e483c30372111a834d40521f5418e3db8a3093034b7436f814f0ad22602825c439086e152a809c7e10a951b9e2cf86e6a0231a246db500f878a4ec40c4807481ab03540464ff3a3c60f12627d111189e02327f2c2a507913f8e3e1841110c13f7e33290411cc13f3644190d29eef1c3c7bb4fb9885e10b42a5432d865a024c94a4d89844636249504fad899a3e7e256851485ff2c243098ba2849f152c12791e70fbe0bfa657c6b3195d3b6626c8e238bfa1abc6c7c6011b1e17f270cd301174a2c2c3088b949a2b06c437f49bda4321e4c82c852b0a9520669f893c890271f6c76c909c8aab15545d641dd8aae46640ee4811837e43fa407c7dd0df71f7c2a546f58846152a379cbdf174a0e6c5d9417b9cca05ea2aac7651761154e0e08e1882f74b1c41d40918b8605ea047c77d064e0a12046c08d0122023c2a544dda60220da0eec78b0e89003e5e6800f1ed21f245ef92b117862f7c41d8ebf03ba2382139c7c90f5e207c2a88792801f1df43e48bdf102609cc00787af0b6e207a007cbdf102609cc3be8ea709ba1ec48d7800e83bb3f0c5cc400f9ed22d744418b8707061df463682731d4e091426e87b114aa203c3e48745001e340c9068b991d662ea2007cf9f03ba0254122879b054e20ec30386ff001e06fc5d4860f0c262e644de8b0f032220320abc1570cb913763e4881f0dea1bbc2d8854b1c463452139cf6916ba220c5c383830efa20644088323063a155437986fb04e601d40ee81e70a962c3c6868ac5175109ce18e877d0f9231b43a282730f26154c29693c50a3e152c26e81b10bfd155618e83230f923eb403a85551d26152a2aac7c90efa1d1c04a83230f923eb403a831d1ed22d745c383830efa091413987930aaa154c29687451076181c37f851f001e13727d6c3230efa1f240388fad1f721e4a7d6c31d0a963abc038877d1a29204e7b48b5d0efa1f245ef8fad06020c9c191831d170e0e0c7ed80751026152c22385b110361e745f08d8516e63f347ef93f10e053f7e0f3920b27b60f127e6c18f1076181c7e64fdb8f5e16dc40d48139ed23eb419383230efa2f7c5ae8b8717f61f244098793103615447dc48138c0e295440981dd1f9b46bc3834fad8efa1f245ef881d1cee208c2d88ea70a963eb43d887c90f363ee67cf8d1e9f5b1df43e488230b62207452a85b9179a3a9c2a58b990f6239dc7b48b5d0e8e07743b582451f5a46fc5c34c75879a31d27d6c093054e3e8e8f1842308f93e7e8c691989edf07ac31b8df89ed3092c7b2c77d18d91f563ea87d30a953d0e00786049e73134c989924e9e331f4c43f8dd51572160c9b891ef18ad3bee2688efe9deb2d7c5b48ac1162934263be825499272f746dd8bde8533) (ReplayFast.packedGroup 6 0x20ec41c861315f22da43b28f8516da2c548f4809504dd46d68da8b6ea3e321e45b18b6f16ce47be3058b6f107646d61be8b2e8d2f2d8c5b78b5f07060d5c5b88fe1165e38845b4933117fa2db48da8c130f3a31b468f87c90f261e5411588a70d2e01cc0109198a36b2dbc5068a07126631dc6a78bfb237e1c5c4c585c30bc22d9467f91b490f32d1c43c8b69165e2dbc8f393f8a3d316e444182ed0faa340a8f3c24b22360e7c86e51dd8d0638128edc22b18d932760f49136947f1a8464e499381b617e234bcb73168e28fc5618a8316be275c4fa46118cca1a144c990c28beb184425f85c312ee26542fa869701c64f02578cb4715e200526ffcdff1825474e0f583a108fd38963c08e249fc32dc4773802115593ca667c8c77050220a47444ef58aee0b7c45e4d1388560e7c23c48799a262dac5a38b6f10f23da477a4d1396de2d7c6898e399c622da2449c7c31125344e1c68b2e90f32d7c5b7887916d9278e2058e38934f1efc449c40910c121e65978c4516d11b1600a8b4710f21adc43a8871087a1f5c4d34015802a2dba283c6830bf6224a097c293040900565b48b2f16e22d1c7f08af9002a345c6ce8b5f16da35945b592291e522c5200ac50716d22d9c30592fb16c63e0c7bd8b6b0eaa00547359166802b4bec5b3860b16c63e0c5b591b316d2344c59786cd002a04bc0b093f88a0f2da45978b6723a6182c97d8b6301f63e0c6898f7b16d61b1400a850713c638c28e9cd171b3a2d7c5b68e2f074210ac52691e906d53f867f08b2ea37735945b451b580422dca8d8c3a30c5e3b128d0c04d074644063bf90db284d325e64b91010d6e21d232dcfbf0e421c7c10a865aa32f2d4c3b28b56835b069c0d692bca31b2b7481fd03f04e146263158e2282a700fc0a980c49847009c61149f586ee27d28c1c32f282515ae384856a93e700844f948138fb6204a80bc337202d3f8e4248fe2a2bb1f6c68147538f9230ea289c7530a2505a601091b082b31f6c3c9408d82b202320a9c1530119057e0af808c8203040404640d181a20232069c0d3011905960b2808c815702ac046401d803a05a200dc01b02d1041e00d81068217006c0854b25980220e43b18b24a2af025c04986c90499454e44091010d6930160268c04a29b06340c18fe4a2934ff45f050a5a14a2cb278ecf1d0bf9451e00f84e2a27b05546d74c97a20210f464b513b955a213a888d0db2221398e5dd8f4f160d2ac65588ad901190c0e81683031cc5056e0ad808c9dcf4a647738b70a263479ca05512ba066323c2a551279b5e487462c511583d618dc37f5111a78e152a808c56308f611e40c782cd00e9204e50b881295e303ec5784f1781b602a2782cbd9108646840108bb086233f441884a358b863c5a2b9c66520210c4654e8a350f2508d63ac8235122a24f44e78a1904d206ac11985730621371e49482dc86ff0dfc6e349f593ea3c12868c37f065e4342611c6470c8a05bc2438c22a21b179c9d951078bce218a878c07f01021f12869c36d027a04ec53c80d703e1434610d8ea09f6f0cbc10d8fb69b8f0f841978dc699cb33941a64ea19ffa0f8475050bf83824f7a7cdcf9b0e4d306660c8bc0a14b2cc42038b44a01f13643a2500d8872152a7e4c6b110e13d4e1c48c1507c21da45064ee1881e3f3a715d23f1709384617e854a9b2f1b0c8c14d8f955a4d6a65bc8431c552c663f087e30a9526f61228c6293330bd4806886928151b3e6bd87db1baa07043648e111dc2161c6b846c7897e26646a345a996f210045b243bfa1522cd2062c0c5011903f65b98331168900fe07e803e820b3884499810526bd080e2c58d8e826b07ac441848081e710b423f4041826a2c441c98af306fa0e347968f2b06ea0efc58e8041162a15bc2158fc9163e182c59485c30d0a212c3328fb31a8a28345038cfb12ca429465b864680830efc58e8135163e2c441c98af31e5a3cac1ba841f1eda2c6c30586850b860104594866501e6265410140f3908632244cd88530c8e0f340a083c6808304d458f8f2b1e5a107c1ba8b1107262bcc7b68b1b0c1616a407986c726c638bc1b5854b0faa094402084d71ba61d12363c3751e562c441c98af31e5a107c07982a3054a3cb4795841f077e16a409a8b1107262bcc1ba804116462c7c58e8f6d1636182c12b83711a3a036c07b8b2b0d8e3b542a58847163216bc264839b0f6a14cc2c643bf826a2c441c98af31e5a3cac1ba80210ade2c5420f80f3026a00847958f2d162215bc58a841f0b52365c1df922b02ba29544de43bf9b2e04d458f802116563cac7968b110ade2c5420f837507262bcc7b68b1b0d1e182c2d483cd23c62ca47a983bf1ce6281c5088c77137220dc6b686e50ea21ed42c786cf0aae195c2768b2123b21b24a1685871dfd1b3e40f846f10350efe297879d0042195c32e84ed0d9e162c1df87969ea72c441c9837d026a2c7c0108b2b1e563cb42b78b15083e0dd45798f6d1636182c59491e31b2e0e3455b8a771ea6286464483cd00422cac739879d0a5e4b427a9c8410d1e35b46678e3d034210644ac88df11ee02140eb857502ee33ec7ee4d978cf23cb47958135004215bc6cb8b149e77158c031900e937b396423180408b5304d458f83751e563cb4588839315e63cec7b68b1b0c162c946ce8b2081e703cc1b642039ea6)) (q (ReplayFast.packedGroup 6 0x8461384fb196a322442283d7075a2b74429844f18e6153c78f866b152e294c3e59177116a2c7c6e68b7b10fe44da6e6ccb5108a0f5c198838d1b9a354289bc79d149a43d45a887511cad373681e8dcc984f32241eb83ad15ba1e7c61350bf889e1e9c5e34e298576484c0fd4cc3a7e242fa613cbbd18e62ec2537c37b184e38fa514ccb900fe05422e0c22103f61e7c55185c1174513ee27d8ae68c73247449844fb80b2015403c807b00ae01dc6158cb519122b7427d8ac70b770e346a8871b107113ee02c805500f201ec02b807718563224198884515ba1e7c57183d710a619843ce8cb522ee2adc4a784fb15ae19945698d5b213e16ec2a587fd1faa1e5414782f3076634c42078abe8b774cbc84f8ad7064e0f5c276852f0c722b3c3058a290f6a1e5440f809b0b7633bc8658ab28c73024c1d692170c7219640378141226e380c6df8abe94530274050868f0c16330a27dc66114de01ec03c807700b228a402a8057129e0eb4369917f11062b2c9af876b15de4dac3da87fd0f92078c7bf8709134638a4569867108c61ab427d89a918f62b3c98d81f51abd38a67148641159e380c3129029157d4dae03d807900ee016402a8057129e43d43ca932f0efa0a3c5698f7f076e1c2432089a2a6bf421c3fe923da06248f29adc77d21e94d663ce8adc83f71c640fd448b8912122a9a9c6731b0d4d3e33980211b0d4d261d18dbca68b41642a54fe99fd22caa626c16318994cbe3be80668b2f165c34386dea44f1dfc1259226a4d70f544984d87a65e2f6c5e68bdf0eca2f0c41b8bfd1d7e181c30c88e117322c3c5a292c107223dec07d8da11656133c0268d871bea49aa99bc421255214bc87c533589da1b2432b532f97b62f7c5e6934117f90cee386833b12454c96125828482af06540c881570a6e0312991c0fb06e6094c987854aa63f4d8c9ac836ca62b19cc0b186ad0cb14c3e3169028a3ab0b3c0c8807482b7056c9d74dbf873e37d41b6921723e2475430245238e1605347a88fbf0a46302a119c2330f8610246df530d9c16507c506530ba5a21e524f9c9f325ce47322fac4bf126a32d44e992850be94c0e0f18fa2a60306e400d52ff94723f923f4cf090fd14bee34c8dbaa4df0f0c21984310a95447604b80930da1038e07180df181939c604b80930d92501a632c9e318ca4472676c40b039248d2658cb790cca2e1248bd26f17a513ee35386250ce61bfc67686a718f619cc3128e7119624d2448b913709f64bd606b85dc99db1a9c63d86730c4a40a42fe934919da13ec2ee512b8f921e52785c7cf0f291ffe78587550ffd3146895816318a14bc66d08f7b0b0e47c47b652eb8c6640045d152e1a3e2152c6128247118934de3bf8d36a00303ec8148f7b1bea1abc2a542cb88560e840f591d308f60b2c80052dfa0062faa96ec7f50ff60acc16f88b29dd31a143478ee8a5b71e7c5be52cf819e001c96752d98efe334a37dcdaf1d2a4f8c0b186faa5a30bdc8b2881ea59319949c752c7a86e2d6221bc87110e610dc72d52c58d6e21d295fc66b11694ad635885fd277e46f23ddc7bb25b54a9617e92d8a1d31e7c88b503f90e621c421b86b6a01b21c487486b69a8b40fc6a24875a01a21d2950c45d060220823a5ce5b21ee1d2c2a54e8788163a1a94cd3d102753e7e2658f9ea52b1abc87b50298d6640a2942c73905ce1cd293cc40b272537b66f68852a4eb034c09d5273899612b41354d8d8c5e01340b08d8d03be3de478d854aa4d706d42a5525f838a1b8a8bfc883064e45fa92ed1af21bd45fe2dc917e9d1b19ac746524f861646ba923d1af207148fe43e8e27247b1adc43851d58b0e160432b4e758c1239d23a4c77d04961d2273ac5c30cca39d42f84505849647543bd8e41190e06f42a587d505de4dfc0188505103d03fe97980fea43321fc9d552178d7a1ae42a55211864a46ba907c8830d5e1acc3ea854b063e2072905c3a323f1482630085fd01f2206207ac4d909b603d28fdc7d5103d47e607d8c86a3e718dc82351258d4644928f8c4270852152a8f7c6b710ed47a63bd85af10352ad643f87d11569350e4408d42a36b18948c4c4db0bf91e8e45887a3043a1c9a3f9cce70f821fca860d0dd06d538e63bf80669b9308543914cc786fa0cbc0d54c718f8231c257cc7c918da26ec4534af18efa0c9c87a881f110645c2362c4071b91080e31985dc802b2dbc00a8b6116d21dac5978e7f107220dc5b183751eb60df43038af0802b080c00a8b6b0efe2c543a8930f16dd005659782030d8a2c543c08b6d0ea22dbc618883916be0df45a3801516e21ad48d946c584061d447b88b6e8d2f1a7c205886284072cbc5b8820316d62dbc5b487550d2e31045af46978d2e080c5b58b6f16d21d5436291b30b72220c41c863116de0dd47ad839103d6387c58a85d91d451b165b4869704062dac5b78755165e2be45a386c516da3e1c58a8c3116be1ad644080890d69326638489c51912268c651834310a11b1643e86c495f3331c5b746978d2e2d8c5b78b6723de005234bc20316d62dbc34b8af8982307ac4418c988d2f080c5b58c110d2e2dba663d1b5107130463158b6f18220dd45788f5a9823080c8608b6a95f3005434bd1b51c71080e34b8af9198e134c1018c1095f3189c34b487989a6462234bc8790d2e46d48f88b6316de) (ReplayFast.packedGroup 6 0x214c3308463016a00d4997863b064e153c08982bb0052083c27d8331073e0a1412180ab035a29cc5818b051d1e085438c88b5112a268c2e28aff020236fa0d6cc8915ba21141eb88530a9e044c15d802909f632d419883931d0a3d3c66040b599120ab456e884507ae214c2a7866102260aec3ce8029041e277c27d894f06622c2c78f8bbf0c76143c74788b91242124c5938e29064e268c05a8b59073e0a141218bc9042a118c49880ab0e2102d6089802919122b7442283d710a6153c15d84fb113a23ac4a783ad1c0602ec0a880b5035a29ba31cc39f2649124e12d856e855b044c75789a51d5e2c2c31c8907075a2c9c2498b5906f60ab2249c883073e233a156ceaf161632d41eb833109263a145538639120e1b4c089802909f6253c644884516b2380c207827103f20ab47f3885511d222d46608905112a1904110870b134523a664483d7108a0cc427d8113120e18e47578cb516163a14249894f16b2380c207827103f20ab47f38855028219a45d98c7b11d224745144c7b954e00a4482889504421c2c4d18c7b0b8a1a9c5d24fe7964e0c9c5538883041e1e7487a917f00960a1c82d81991fce1ea45e44fe78052227445a8e2911d622544d185c902a13abe31c8907196a322442283d7075a214c7098eaf1eab3a0c7224eaf91060dd480388cf00813916422833109f6044c0148c8907ae214c56e854f1c52268c15d88b912421b4c4a78cc11b9a190400289309c27044c6448add057621141eb88530a9e00a417084fb196a391231cc11300520b8427d8cb5191221141eb863915ba214c2a782bb1c2639168bb83911d061c4a709ce4514e62bcc6e6932f160137360898c8915ba0aec42283d710a6153c01484fb184e4afa31cc751022600a427d894f138a21141eb8331154e143c5d98dcd164e1e043be8bc9172a2f4410e82151eee1c244d190d91f1e3d4431c4dcd8226269610d8bc88a1f4cbc2878bc8920f220c2d889071b9a0254089802905c213ec644884507ae2b74429879d0a9e0aec4d28bb30cd61c4c3fe821b10420c9c5934dcd822600a417084fb191221141eb8add10a6153c15d89a51c8a29cc580866b0e2622d410d8c26934b1e747578066920f16c44418c8915ba1e743e6881a91f307ac3878134919f0c9c8f8847f226e078c8bf854b00964dfa387c5b11d72208c75d806321911bce1c8804106fa2d445a48c11200d0ac6193811f9106474a089ccb506620f5c1a98c89108a214c0be8add0a9e1e7448380271c26277c27d894f0e1e02cc15880cf07260dec08f838b02260e3c5538bdf17922d645c18b27089e3da445c8bd112421c441da928112623d5c147800b03fa1f04467863b1e3e1bcc31290290ffa1e52467c7c1116220b466088f91922130c50d8d910e791c4644e88eb0cc205043208cc102a22ecc369819908c61964819925b0d92152c0808df48563322442283d710a62b742a789df09f6253c19888cf11aa239444e844f05623f9c5e683b7082619040a8470f996a0cc41eb835319122114429817d15ba153c0138e1309f6268c387839301922a9c5e4904924f51c3e42283311346322456e8cb507ae0d4c429817d0a9e241c0138e1305c213ec4a789a517922a6c389839125d20ac40208f69076e2f1405787110e1e3d524d2cc89108a0f5c429817d15ba153c01384fb129e0cc42278dcc920f32d419883d706a6009c70982e109f6253c644884517ae2b7442983930a9e05f485f8dcc85c313ec4a78cb5191221141eb833115ba214c7a2854f0f3e269433582e11c260d4c013889d1172235449092cf07262f22170c9a5129e32241eb89df0fd621147a2885315ba153c27d866b005222e449082e10c82241c3cf8331134607ec0918bcc934b322442283d713be214c56e854f1e8a13ec65a923d210e00a44d2825b072215bc74186d31981269691e908719122b743cf884507ae214c7a2894f134948f6644899f15b9269691e817325020b840fc89a5123948f60148c8915ba1e7c42283d710a6153c7a284fb129e0cc444e88b91c5223ac48389211346088417080bb03f24cea843cc89108a0f5c4298add0a9e3d1427d894f196a0cc470983530726009c0be8dcd913a22e446a8921259d309e644884507ae214c3358add0a9e13ec4a78331184e4c6a634ccb904e1277e65a8331191216ec9099087247a4b6c634884507ae214c74184fb15ba153c62f82bb00c2277c45a86d319824d7c5518b811b9a1eb29afcc89108a0f5c909908710a632d42dd923d25b63a0c27d833118d22b742a78c5f05761b4c66088b91242241c4a782e10c82268c53481fa85c321141eb8331076a4a041708cb8a5b72b741c692db17014c6e71489a2a47b32249098add133e2f5a809c8812062404a270c6b11102138498d523791021f6c91e50878b7648dc809c881247a421c809531b91023254843854aa46f16ec4409030a427322442283d715ba1e742dd887d129e0cc43e58795051e484c91b83b2a42716ec43e8c8915ba1f2c35b943310e544d63588625190244d42fe513788f249940954d838e122e7a606caa714c63032678c87d26bd309e3208f8f03f24a022ddcc89108a00841eb88531b06008465a8c89108a0f5c613913717662eac56e885319e221fc2dd8cb099e300846138c8915ba1f2c3ce894f10e60fe46788270a26f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x220c60891f11ba623e2170c2e10c732b1c1c68aba85c3181c27d8ab705c22b3c31c8acb0c362acc80086c08c7318e4360cabf06fa2aea31cc2e1159e13ec55b84ab156601347ba44ab87262aea170c8350c0e0dd427d8ab70bbe184c3078ab3159601340f58f6f157604fc1be80d7157e03dc36086f705c246bc97085ad14c90b8627d8ab7009a3dbc0f5813f01ee2aec04f807b00f201dc02c80550142015c08a8ae30c7230ac575879f0ff627ac1708ac3083e0f149a891a7184a12ac7ff46f78d8211cc12186f700ea36942d980170a3e1dfc77846f786424cb2360c4b1095a01d4239868b8642090c996463983d6045457184fb156e013409f80d7157618e427d8ab700f601e403b805900aa015c8f1807515d62b0c19088c505c2350c69b822b139e2bbc7bf8cd7185518e67b781eb009a36942d980171c3e238c1238e3289f72aec02b805900ee01e403d805518563e1c57343f189b21d3c2fe921f0c010ac6876830c83f307e415883f117be13ec5e6849310724b041ba909f23e22b6227dcb4517be13ec58783930a1f143c41c44fb87e20ac484f81f917be13ec5d48bcd09264b048f891c689f707e415883f108c62f7c27d850f89262f3227dc5df17be20dc9608e7f11c24f447b78b9889271ffc3b28bda83f307e45ef8b2b17b61dcc24941f996560ac40fc8b7317be13ec3e48795168a15bc7b888830ea22be227dcbdf16562f543b184939ee22d121f8c1f9269e19cc1f88b73001e15ba1f8c673179a4d3c0fc8b7300ce15bc5ef87ff17862f7c5a2883925620e4c41b8ebf161e23846c68b988783078c37b87fd25110ac615893530cf62952158cbcd0f3a07e45b98bdf056229543ff8b4515ba3e1c5068b2b107220dc4e3800f0726181c5ea8b0f239e127497a42b197be2f345ed87651b0e07e45a28f87165620e441b92c106ea0e4c3038b0f03d641d45d48e7f17323dbc026933d01ee4a8c9708c5283f32f345ef82b10546108452c87cf0fbe2d145f28f87107207e459542b18562124c1e08f3b21f2313c29787af0cba361c99581648783124c21192210a6a0fc450b879b07760f04220d1cd18a10fc629a82b1088221bc6c3865f27360fc40b2449385620a9427d8c590a1e48843fe84931b0d17063038d9c8a1f108c9ba44fb8f1614d437a8e9489274d3c99e43f18a6e27dc9d8886f269e195a1dbc53708c64b9c96a42b1a66e0ac4297853523c631342a542b1a1e627ca0fccbdf06ea4d44958411f92161e32089c2b325ba0c3449283f1117a149c0a2868b0c9102d62bc849680fb277c01a8bdf00fa32d41eb83311fd20d3c0898b2b1f2645dc01482e109f632244228add1222214a03ec25b016a391405a825b13be00d4089802909f6253c644884507ae0cc41d68bc318e62b7442982bb0a9e227471488eb1346047c03e800703f24ce2156c49d0bb906b68bf8063022b18c482340b593be0b8401a8bdb17be253c65a8c89108a0f5c19888531e0205cc7418bc3076a0e4c9a092b107f20ac45874035835a0454644884507ae02d44298cb51e5a00d47098f54835b0454644884507ae02d44298add0226253c65a8331075a096c0d681731d060ed4940837507262fd41c683f903f22bec5438f6d16ee0ab497b41ad991202d456e884507ae214c2a78113057600a427d894f0662227471488eb1346047c2098401150e373403e80070d81047e644884507ae214c089894f04e249840fc811e822b322405a8add108a0f5c429854f02260aec01482e109f6253c1988b83080209c493081f902e622e44ee81151346047e320807c822b0aec87540b585c2000c05a8113005213ec4a78c89108a0f5c56e88530576153c08a811f04e207e45388c8915ba21141eb88530a9e044c15d802909f622d455383311c52309c03e89a2823f044c0148c8915ba21141eb88530a9e0aec27d80b50006045444e894b11aa04342258cb50662103c0288e29073a0d3c53689a2822b0b845eb894f196a21141eb8331075a05ac33781731d062efc1da8375110607ac1fc8c7e800702d42258113041e253c65a8c89108a0f5c1988853035a000c337866b02e63a0c70983b506ea01041fc83270de6047c5d5932f1eda432c31c8b9d171a045473f400399122b7442283d710a6153c08982bb005213ec4a78331113a22e44758921092600d412d8e291346000c6e6807d000e07e41d983b70826054203ec11319122b7415d884507ae214c2a784fb005222e4490889d11d6253c19889310176054403f81a518d1000e42283ad000601f40028a9718e626da249ce131c8906b605a82e11546048c6e681ad05c22ef455183ad13be49fc6448add108a0f5c429854f02260aec01484fb129e32d41988cc102fa05cc98b928125d607e45e382ad857600a44a788450e3224c44d189210b8e171444d41ad85c2048c5518dcd17620eb44ef927f19122b7442283d710a6153c3308113057602d4086802909f6253c65a83311d1e227445a88b9116223544828921178e08542e092cf262e03ec6df40b585c202d45eb8aa31612048c6e681ac816b32241eb83ad055a02d401a825b0926143c6398a971b99143e0d68b008927322456e863b016a21141eb88530a9e044c15d802909f6253c65a83310926401c1a78e83113a22e446a8921035a4b3a249cc89055a2b743ce884507ae) (q (ReplayFast.packedGroup 6 0x48a453f405595163e34553403b951629ec55386c1152e1dc43c288df154e0e4453b8625000a2a1c553837d072629fc8008a7280731abc8da4037954e0af454f860b00a900164748aab14ee00ec5398aa7118a29fc1c182bd153e00e401b8e9f152e00145498021155e101c4209121127e286c67f883b158a1a0c30d8a8f1fde2a2a002c003154e231453f838314ee00ec539844b000a288c4218a7b1caa0cbc1f0893d191232d44298c131ad63a14949866905761c6c5124055951e185431c8a8a807729ec55388c514fe0af454f803b155e46fc02a863915160d963b58a9a80ab231453f8aa7070639546108a8f1da20154555403b92222a8c55388c514fe0e0c72a8943131e0af454f803b00422a4c3e8894b04922664303895900922a2c5479259152e211443e91ef0b722aac54183f906c9266655388c517f629fa4accaa7057a2a7c303860f00922a3a4a5c2bd1eca2a7a488caa7118a29fc1c18bfd1535241e27e836a918b231453b88e9954e0e5c7c28a9a918b29ec5538a9b118a2a2c3b58c4091bf39fc54748c5857a2a7c125877f118a237c26888e914e60e8c86e931e91d32a3c55383991589237e15e8a9f0efe2ffa462c2bd24762a7a42ace2f0faa480a3c2c839154d1b066d48aa68c731dfc269862f24110156001840710822a3c4ae8a07006e288c5f490531d9e0ddc02a869902f2443c2a78cc08c2326cc36f44fb874210ac7b644458ec239e220cc7cb192a3ee443942bd94f62a9c15e8a8f09f620e441b8375071a0e4c1be8607150e29cc53f8f6d1ef2106460143f394720a941f942bd954e111415e44fb954e11163aa8a9a857b111455341718006210c3328e6110a6191432382bd0a8605c4389444589f62a4c2e18445006e00ec41b860f0c162a2c54b8611139e27544c785f90d322abc54d87090c722aac4218c89107221444d1833f14f518e6555879d15361e7c55187cb0b7221f440d4611807200ec66c8a9a89f72a9c27d8a970c16359454d44fb89f62a9c76a8631151513ee5558aa71daa2a2c339933d09f62a8c55384450bbe1ca42dc8a9b21f61d5441b861314e6013453d8f8714ed13ee0108aaf043e2a6a222caa70ea2177c3948039006e00ec0338a930b8629ec6e986070c1e182c3098a8b152e29cc54d8cd913aa263c2fc86830d322abc22285b90f02498c98344458e522a8c3c28c31150e07ac44083a50ffe491c1908d4285db1dec1764365a426257c41c81310ea20c0441142e1a112111417e899881432ab44258bb4813f2bb459c409d854a0a740af81550a5a01d203dc093012a49bc836407983be03c46fc407788de0a2c14682452391016604d93ad0f29012672d9252804b000c0128f4d0091015e304861080ab0ddc8c1400395ce015c02c807700f201ec02a8c2b118a1dac565875515be000c56b86c1159e134c3a8862724120282001c05700b201dc03c807b00aa30ac462876515c61d5456f876b15961d44170800309f62adc2dc809d158e220c4d687d50e86078c7568ab310aa20ea04ecaeb00ae016403b807900f6015461588c50ed62b2c3b28ae30b721d4431c8abf0006027c46f809d15de21f4422881b15861e746c2409d95d6015c02c807700f201ec02a8c2b118a1d5456f876b15960b841158639157e000c04e8407108225844ae893f18ee0d9441d8cff01b61a0c2f38cad159d237e02b805900ee01e403d8055185623143b28ae30eaa1f2456f48cf9dbe1e52462c003107102865598619014121e62d88ebb0df90b861708acb000601ec03c807700b2015402b9079185513e633e84f890df220495a409d8c722afc001809f013a101c22d46c18c160282170c6c115c60b8456d46c189f62adc3608adf0efe31b242ac6070c261c143598ace908b21f491f8e270fae4b12360c0030d8220e23c6c3270f191ffe02683a503d63dbc87f81bf037a491c19088c68f9f1ed44d6478d874a42ea38cc08d00e91c461e0847c8c73000c31c883a8def0dac9a483728c7313ec55b8639159e184c55983a3000620e43a886c113fe2b7a360c75515b518e6360800300f601e403b805900aa015c31c8ab30c362b2c41c8751185621e43aa8f7e8c731b0431c8ac7000613ec55b80fb20ea2b4c98790230d061ac43578aef0a96211c82b83f9203e4fca360c63909f62adc56b80a10c0e186430a860b15662b2c56783a31d8918e602b805900ee01e403d80551856000c31c8e311efd18e600184fb156e48a45718711107110662c391f085c3000c5fe40a19076000e31c800315c60b8456b837509f62adc55d839306fa2acc55f8711106e181c3058615159e2b2c07d8d1118060134265927480072bac55d837d157e0e4c55982e115ae1b0457786f705c22b5c55d839315660df455f86c115de106404e80a100061b9220cc4fb156e185438c87811595000e42082e115ae0df455f83931566112c1ba84fb156e01ec03c807700b2015402b89b5136626c467d800318ee2b0c431885f0046420420c8f7f159e256430588df106e1cbc7ee471989f62adc3058615159e363456546f78d061a3c76b46c189f62adc193809d0142216443f8d291a26356c34183cd0cca210c7e3885285c30b8436044ab8cc2158c6e88ae485c30b842558ab285c30b8437b8ae3106e1c463b28ada8def0dd41708abb071a2b1c27d8ab7064e) (ReplayFast.packedGroup 6 0x19840268b9d0efe09ac28f8df3099a156c2df826f035e2ddc036874707c22ea43da8c411b7529465a6837d173e176c5288c7f97fa2e8a528cb4d06fa2e7c5288c479c622e82528c781095a31b40d7c249048a1dfc02689670a9603c409b81af0189259e26885af0a391cce7c28b1a836f06bc0db813c83e32a145cf81f11f0e2c6a0f8cbef14a22e7c5ce878117461dfc3998ba10ea207c45cd825b149613945428c7f08962e9c62388430f3e382c9868bfd1a722834507821d042a0d044c58ddd05b629bc2e485cb1252223c1868967236d32b6006896c98ff2e8c6188b76989b15e4736468b874604ec822868b27a129466268a8d17de181c5288128989b07c45cd8a8d17de01341d1860701ae30a409d81c5031e079454285dd16ee0e3425693d1174e311c56c83e110860fe46f64129809a0e8c634854b048e0a2c18d82ef02524112528ca8d17de01341d1860714f203dc6a5813d1742077c5cf8b771c022a120f8ca8d17de01341d18607189a38e45288c6903e2152c602c0f7180931a602683a318d201d46f984ad0592090c63dd3d124e90b2614482c9051531a625885a70a3d2946123828b05de0daa0f8cbef1c72181c5468c4d009a0e8c634854b14a207c2634c60717de2a341d1804d00422ea4525820d01ee077c5b1813b16ee10040638a85024e2e9c1c68a9698a73c6c28c86c9036a04f2626c67b01ae30a40c181db0cb240cc3644c418d1e0e34369844b10820f8483b83f9080e2d3468b8a8d107231041d18e4117421d545cf4c41a5222e7a614c3a31d45309e81f91a486071efc1814a03830e420a1bcc21b065e0de41a68a03196a1eac11a4c23a51216c42db93030a9530663de89a4915b011c45688c0981f46a44304c0d8f862182605c41520552ffe0ea8db297cb012c1964bc39baa330c6bd4af9812e024c36448139baa35ec212924d0b06161c4094aef9182243411d4aeb83c203c409b4ae7812a024c26f801f04b12b8e030896c95bf07048aa486b820241522c6cad710d621b42c645a38b46149a56dc6c321ed1f5e04b87d712811a06039868092ff10d4a118cd08b4725fc4d243d383aa3bdc370853d0ad2185c4cc85a2831717fc0c583d295af10ec70d472b9df22d122e7c0d7032d143e2fe84db237902de1be832f0f821f0c5068a07127e31dc41c883b1e9e331c398872b0c162304054898b11b602dc07644ed960e184c5d042cf960a184c5cf417f82fe27ca13bd1d9106d083603d93210a6e13b48e6829d25ce0b4c826415796862e145d38ed1178101ee98a81630042055c32c93af0cc23ccc14e83f9036606f4219842300f60f3403182cf005a17642e7879517ea03142ff87b5041a09dc60c8ae5074f143c5ef4277827204dc13b83a695a72f7c5e68e3117a9055e0e081bf26f213b40b183c51e6614bc6d7815700e92b3e35486330cae15e437f48a181f622848e14acb82ca1972563c8df12452b0e5df8ba524ee1a140108bb28c9b19343248a6f0cce22d255fcf2b164e32f45ac4abb8afe35da15ec9b505790f7e1ef942a956f2cd42e18b368e67360c5d0437786ee29ec49f8732956722f445841138e12256a002d1e308f1000e002800302252abe0018c0c8e27000c3894aab80063cf2291c0050006148a362c00500061b122a3c0030a8d17d600180050be9038e002800301c51e8e00187a28d4b001400186a48f77001400187ba8cb7000c002865a9553000c0028ef4846b001411a4aa7800a000c67b4aa3800a000c6114a9f8006001486849f5800a000c4fa4a9b8006001475040138006004a25ec005000612f2021c0050006010a54bc00500062aa247ac005000623d2549c003229508a60018228951f00146af4a8b800a4be2459c00311652a1e0018005256d1cce00280030e652a0e00280031e050a8600180050541168e00280030b4529fe001800527812796001800513c929f600280031ea129ee00180051ff929de00290488287000c002814294e70014001902e94e300140018f3494df00147c7422f80060014117402f800a00ba532c0031ff528a60028fbe944b00147d24a23800a000c7fb4a09800600147ab49f38006330211fc005000608fa4efc0051f7927760028a7c93ab00140018f409137001444d400d800a003244bc005112d22460028890936f00140018f66912b001444a488f800a223a4d2c0050006302a460c0050006230245ec003000a22f244fc0050006227a45bc005000622da042c0050006021244ec003113922e600188b880c3000c03048b5800622d24ccc003185122c600188b0911b0014446498f8006303a4acc7fd1875252e5bd8ee916ed250ea168f7d164109fe13f883891d323a45e849118f964032474cb6f17062c9c95c8b5891bf28245b748c58f36160c85747858efe4442050c0a11fc11b060ef80f902710cae175832a857b001471e81771a1d06b65fe8bcc80ab1abc359854a807742ac1ac90a8806f07ac8f94005806e0dd401d8005150e2a9c15e8a9f14f60e441be8a77244e29fa01bcaa70f0a015453b8037152e06b45518765153506b601d8631000a2a1c15e8a9f064e220c2dc89ad0faa078c0d683658daa1c1201bc05514ee2a9c41d8619006e29ca02ac785154e1db454d403b94f62a9c545803b06ca1e1201dc03b15460014543805514ee0af454f8aa706fa))) (q (ReplayFast.packedGroup 6 0x2c1c8d88b908fc71f8c72d445f885a10bc2a5845f00c648623bac32f0ee92386042892a91a331a40b0854a915f0e9475e4213864e27f2003c8410bb223444739053142226e45038965141a24cc431840b1c7a0f842f780070666053c1a7834d0c92033c10983d28bdf414c50389651082218c2058e3d07c2176446088e714de191c2f78de9066a053a2ebc5d70f2d21d64998a7a90d3101c4fa48578d2e1a7445e4819a78a21a2056c0ad06c11f963ca916510411d960f080f702791cce19784071f7515a62b485711c8d1aae7138d971cb621d20c9c1931cb51a36355868d10f51aae3f287e710ae152a346cad709b60da4302468b8d1231dc4b288631c7a324432381a5154d1a060a0922a8bdf02bc0b7814e82a3054447389a487b70f6c50445e982be0f122ecc6971c7a2692121c24323c108c63df82311b29175e29a854a8b7f26bc45e93ee8b6b168403089888b4f070465f4565a35e17722acc9df0dc914b66a98cab15a1131e44884c68a130bcc35544e3886a3a521f7c91b13490b0e33488b0853f0d6c66c429b885e231a135cf471e4e2dca0f8c4d51c9d04ee069900b027501ee06b807a83b7381426986bd103106be06382ac825b20bc19983350e4600349eb4111802a2a140d7860b0d19005600a928680f70e945484015802a06bc305860717de2c7c0f88bb9151a0134542807b0bba035c03a812d03b604445dd877f0a3e163c2da855d0aa22ef4879879f0eca2d9c735807d051627ac7cc411191da2ee4026870904d637cc2d3852b1c7215947718bab0f3a16242e18c59022109ae3848729003e23b402684e304d63b8c3c08e39225e4bbc5de8bab21e61e7c2e181118222410c8e541db977209141218bbb1d822d42096c5dd01ae01d44768bb9009a089c069852d0936125425a84c917764cd43aa87091756170c735812d045633644e789a3065e2d44123854b1c5e03dc869412d97722eec3aa8e6b11da0134144812d0f02049428c8bbd052a1e7c64c8c49139e21ec3da8cda825b0dbc2eb407b802a06bc305860717de2c7c0f88bb9150a2a3425884ad00ea035c03d81db009a04b409d813722d60e8c0e2914d16f62d445b3807d12be354a096c29b038a0794096914d16f64cc41c68bfd177a2d9c85d807d0602332a14dcc291d46499c08583a5032e06f489e83ee83b7035c5dc804d044e076c3c28bbb0eaa056c5a8837d04f20a6c75183a5237e2dea14dc04d025a0a245fe8781177909e609b81830189056e1d193d106dd01ee546801517de12c403a80d702d612b424e81af0c16181c58f8bb9009a2a1403d81db0f0a056c1d1929882b7096476f809715f20bec0ad90ae83b7035c0ed80f1101902d612c8edf1e1501ee115860b11da294c0fa824504862eec5a887550e120cbc1be807b0f561ea44588a8f106623fc4a289d306c617a466c407b845609141218bbb16a21d548e7832f06fa17ba00ac1af0c162c7c0d7860b17de2a1454680150ea21e043bf8bbd17760a54618883916f60dd41be8b5122ae10ac7178ad904f2152c9e89207095a3bf200ac07b00e62a345f7804d0c0e00548cc826b016a147200ac1af0c1601ec5d585c300e6181c5f78bb9151a0134542829b095a22bc24a8a170f621f2c5dd87b525ce238479287091d6e005214dc60717de2a3402681af0c160a6c16180d3053d0b0e03780730446467c50b8a55059a22bc2ac94250e860a1a14fc60717de2a340d7860b03e20a6c03d8bab0b864a1c476806f00e62ee40268a850d1617745a8837d142e16fc5a88a8d009a181c5dd94250e120c8c14f87cb0d2217645bd429b812a285c3c287cd0fc20a5203dc1f1151a2fbc02686071c7201ec78d8eb080f7181c5f78a8d03e238e401088e1250e2a140d7860b266a14dc14d82c3052a0c8c3d8850901a6088c650925b219601ec1f7450997722eec3aa806f009a1a2c2eb42c38c1623b4037804d0c0e176c3458b510f0a01ec00a807d081e24f450c91071ae90a6e039804d0bba22bc13580d30f62138c14d912a83e306bc3058a8d03e20e941d18b510a120b0a2ecc8e11e4a3cfa2dfc5bf17fa2ef22dfc77f009a259c3e48c3b092e46641354509835e182c5bd8661150a4a1c34088ed004235044708a07080e381c63b910685872a140d7860b151a07c41d18b51065e0e945bd83750cc247345d592870b8630cc1f08d4110723394506898b0e2e2ee20f8c661151a2fbc0268a85035e182c30381f10586473403a8bab250e12c42ad85c31866147c3a887810efe2ee45de8bbb0e122ff43cf884f227e28341a092aa858717643038bef151a07c41908509058616fc71c86808baf395c5a845bf809a41a404b8c690d210b0e1908073009a1dfc52490cb115e0b0c11182d1095a01e42a584d1189a1472284c5d9151a2fbc02686070f0214244b3826e8a1306bc30585d917de2a343c08bb9009a16fc16882c3041e1e34103822b0896181c0f88a8517761c243aa86810a12127425685d70e461a2c09d89c316a249f437980db21991426026826b1be614222ecc60717de2a340f8804d0bb241122dfc78106460a320f8c0d7031e3a8a0d7ca8d17de181c0f88a85169a0df40d78733173d06be5a6837d173e013452881af01ae16fc3bf826b0a3e133406982451b1201d42da8c7e8b7f311c5cf41af974e0df45cf8c470bba) (q (ReplayFast.packedGroup 6 0x332c50c8c89166e0cbc54d871b1d9d02be2958b79176602bc5cd826b05da44745da852d0dde16e43b08baf0ef62eb441d8ac51582181c5808b1d1d5a01342c388e30a3e00f424b87528ec32ed42968bb31982332a377cbb50a5a2ecc05786ef173510ee44f89e685db02bc5cd852b16f22ecc21d8b4f07060bb4377ceb317150bb65d986b704d621f42dc82ed175e389458e87630a562de45b2843b84d60be643e891084d7200c5da40af80aa2ed40578bb10a5a2ecc41c8a691802343c63140af976a14b43588bb7234614ac5bc826b0d0605443a880af169e2fc467f8a191442322445282f907c22cda129c31d0f3a094a17cc85108aa1e741808253903a1bbc40f40af82a2015405782f9176649041b98b1d04a61d8217cc15104d617ec6248bac82a31c645da40af815e05445d840af95aa2ecc057886d08762d3c17c8b8b0b7238941768b1d19d22eba17ccbb315aa02bc3588b9b175a10ec5a7852b16f20e0c3b58db8815f2b5417c8097038209ac36880af175a31365d9876d0eaa1dac58e8baf24022e2a057c52b16f22ecc0578b65969e0e0c66540af8a562de42188b65015e2cda56ac1c104d614ac35b8ad5088e161c0a88bb1175a31242958c4d16f131265d9876d0eaa2c743a48bae82a32ecc3f581510a562de46248bb284d7162c689826b13eb2c742958b7917660e5c7f5426b84d62d3c6a58bb31a522ebc3e4855484bb0f844fa832f04b9352e5d9852b237e2de2135cbb3176a14b441c8d2904d62eba694ccc1176534567188bae9a270bf48504c6397622ecc3b987710eb62c745c58c63175d32a61d0931e8a572ed429588039766155438c452b8a562ed236ac2fd0382162c2a5452b8a5a14ac65488011006220c5d988391076181c689870713f21c1403186d51c2211f2689c52b1766078c3ea8cc299532ecc2958d13171645fc58e8ca917662cdc6898b8b22fe3dc458e4d13976a2ecc5d6876b195534461978e8a8a572ed45d6852b0e3133de04e879290ef220c43b93e923dd14ae2958bb117661dac3b68b8b135a2c7238cc52d199514ae67b8bb4813b0a8c14e809d0a9614ac299871899ef14b467b4d0f975e092458e4cf78fd605445d946f588421bd266fc7a51565336e4a18f7082a305445d84ccb90722eca663cbb30eda2eb2655c52d107132a63b187c9175d31fe3d4899886d33b0c6b883691e8523d672992e28a5b2ecc59b838d07220df41c98b1d160214b45a78b79176623d431a807b180a23445d881290ea21dfc5d78bad043e2edc41b811101f637d43a541298c6a01ec602812891a318d43c088d0980b077c60248f597562ecc5c58ebf175914b65d9838d16f20df45a7837507222c741c98b0111ea01f45b2841f1c822ebc6088bb10eb632244e28c7f0a5a2eb43cf8c278e422a261a3885091eb228c63f81eb14322a2447a911d1102488a544c8a3173618cc0f58bb315122ebc76a8b8b27ba01ec6d28bad176201d410f83211a862eda544c8a317362ecc125894f171639fc3b58bac929f18cc0f5804d0efe01ec6d282c900e923d634186b7176e217c43183f918222ec43db911b175d228e3199000911b015481147d9864e04d2202c405134902960528bb28eef1adc4454339a12a2302045c08b06720d7a36dc08b047915363fb854d116516a624e90708a5b1c245d642d9a686223439b873503ee2994448908f151109ae2c5824b0fbe228c1b9419b97562ecc30a8b8b17562ecc088861923622c02057c0af17660e340a8cbfd175902be5d9852d176e0eb4135844b0b5201a46ed83cf071a22fc65280af08ae20ec0cd8f87175902be1e7833112c2257c499894f069e0ecc95d82e3034e02bc0b7815083372ecc2968bb7075a112c2d4826b00d2329445f8ddb17620f3c1c681a10db6066c4af845515520b7c47889250d4a0c3c309805b03b1066e1e78331196a253c1a783b32576047417188f480d30f3c198838d143628645108933129e22946a8834f10720ecc95d845700d21154132817505b2066c0578ca88a5b2ec41d68bb3071a14b43418cab175621f435886b7173620ec41c860f0ea22e2c3ec85b9063a0bb458e87618ec62eba296cbb1075a14b40e28bb3071a20ec41c86070db62eac43e87050b722e2c3b08777175e309c58e46db8db632aa296c3cf17660e3441c8751176a01f44af845d06021f645cd83ad17660e346638bab19561a0c41d8f4f0c0e2c042ff8f7b01b614b45a74cc790fa44d23eccbb3071a3b4441d8bab0c0e183c309887d17162c042dc8d2b10461f6435b91750a9532f6492830e995732ac5d98b65071a112c41d8f4f107218545808b8b197a24bc63b88bf176e1d2c3ec8fc319872ebc660c755175932f65d98bad1c2a1d5431c8bae99572ecc7688b9a99430aec3894a9195222ab263fd153234931365d9883918930e3459b4c47975a00845e64c41837e3452619c04d050e1194122854b1863034c5754c278efa21f45e14bef8e1233649428aee82430cd406f80c9024117be4488a2909421c7a2b8c8471a82337c1f08ce51e6e0d5441883330c8e19146dd816f0ae217ba5cec82d1912266c88c913a95f306642a54ad9963a00845954a91a34a21f43e58c2694a718ac269877b1ade3b64080860094a30e0c2038a51219e33fa528ca21114a20ec36e845691db2eec30c8eab0c2a) (ReplayFast.packedGroup 6 0x2f740ae825f08c6295416a801f189e0cb429b8163106e20e40378375053a27dc2c586d50032416ca05837122d20df49c8413797962104623406f80423b9c9fb80211dce00fc0ae80750c0e14dc00f81630ca2118c52a85611dfa0064151940b0f36019c94f86d520b60bc403788410bba0f0c78a82271e0e400c1d2828480df14dc03a84630ac23bf400c82a30f361b540108be103f24bb201fc38700423b9c01f83c9053a110201fc03f10820e9c010803f10822f7c0fc9340807f2f740378b85007e0e345a1403f807e01be10680211dce0fac8f1852f18b2145201fc20d00423b9c0379083026e00fc062819117d63c541dd84330bad00fe0108ee7041a04dc8418bdd27a200fc0808b0d0a962e9c8198613076d04de62c8daf0a6a4ea2037cb851d8e2d0c5ee83cd041a0084773914916b6140409b83f315d201bc0ca87b31e0e2f2c9978139040e395c3aa8c6d17a504e60108ee71b5e4a5c6538658826f04dc5ee80c501b6355c49e893f196a25846a7845508ae20ec41c8265038a181c08e875116522c34078900b174e4a1c3078673159e2e5c16a85dd0f0a3e24756413797ba0084773882b10720d3c4978cb51842257c1af8d7508aa115c41d822b01b609840e281170c0e2ca45868139026e09f48f080c48a0306445f58f1507761e52106c0211dce140429a87910f160f2c7ea820d0a950e9e01083a68a03197c0108ee70a02449c28ad1cd1595140614e83c905a61e621c3c0211dce14dc63e865d239a27dc2c5829d25ce0b4c1e3904d05fa006212fc0211dce0574329825f18760e1a12fc0211dce14040b2865302c6097c00c82fd2552158c03191d684bf0084773850102ca2f740b187fd05aa2f643da8bcb0ca6057441387dd0b122f4c0338a27093a157c03a92e7059a0b443ce871f1386271462e89eb0e6e20e43fb822b06ea097c1428b288a03194c0108ee702c605745f0882717ba0a9462c87990f6a1ff43ce856300c62f6403a91d717960b54168936f18aa08ac65f93e30afe2f4c0338cd7139e36444e289ed0e3e20dc3fa849d0c0e13bc28a8b96876f0edc0108ee70a0205943298c588a0319ec0108ee70a020a9497f4501876e2f743788b850a0214d432f86a91782338458680d3018a4f4435f450180423b9c2a582a31472323a1dbc0211dce14dc280895900423b9c1068c7d00423b9c52e893b25aa4cac1db829d05a60bf41e349598a6e008477389590de231f435e92170546420c954879b00c61c641e349598a6e0084773850182ba058c4ac8a40865b0084773816502ba2f742318a5505aa20dc0108ee702ba05942318a55189e14dc0b18bdd16022e9c5059159250e183c99e932b172e3c1c1518e39048e01341d1879b0a020cb2580c53717ba4d5c2fd8bc1144e18542568b968de3008477386f100423b9c5ee865d0a5e31448f18b851a2e2d0a56ac111106d2b060888d64817f0a8c21880be955b2b145d34a9197062bec8f686131ae5241e3a8824b16fa1dac4838b7494ff2efc5c18b0b16822f741c58f0c949f0cdc7f68ad08a471c3429149f580fa4c124f3c0210149193632686630c911a360c9868c8d9f332436749c98d2637ea488d205143123be3ce85210f711f9e151905903ba502a284c50924a20f1a38ccb1921251bc633c91cd23c61bc234ec19507ed1766730885116720f845bd44eb89d617e2296ce9300e9125e34e85d8800f210c1f08d411b7636cc50387c103a631dc003845110c509ae0e6840b08ad009e013802906a9066e0678352814b02945da41519332442a052c52d1766029441d40b1985e4ca42a540a58162469455680a517562ecc30a861902222e2c38c8b0081632ecc0a88b79166e066c0588d1683372ecc0a88b79166e0e345da8bad07c2125c0528bab14a209ac5a740b79ed241649f5879306521f9440e877b22e102c60528bab1766186458086151716044459b8bb502a22de41c684971a8220e46638b1d033618e45a780b1016e2eba058cb3702a22de45da83e11766125c0528bab169e2fc45288ae4815b02c40564761899e152a24bc497166d003600688ee8a8b15142534497976a05445bc8bb3014a2eac1c68bb71d36125c5c54719a6521d2a2aac3351129125e5d980a5175605445bc8ed10e322e6c3a89255198505465da8bb30a5a1d845d78151092d14ae2128e5e82a32ed438c8bad02a202540528761175e2cdc5d58bb30ea21db42aa876b163a2e2c1378f4f160105460528761175e2ecc29587e70d9a136c0a887511a3e15523f3c761175e14ac72d87e7176a2cdc5d98bad1f0e1c6458e8249189914ae0528bb50a5a14aa454c3f92235227e0ba834e892f125c41d480384963b0c3e8d1f122351d8e6eb85fc8ddf1f7426d8dcb0e89106643f84188bcf272483982a31cb514ae1768bb2892f02945d58bb30c2a04447028b8a85db044441d426b814a2ecc7c2883b03362c72052c0a5175902be45e88a914fd02965d980a517161dac6558bb4814b2eb45da852d17663454052826b1ed227d2052cbad0a562de45a780af0ef60292057c0af0a562de45d680a5169d02be05785b9176a0bb45db887d0fa2206c92e82cd104502960528bb085db14ac5a78bf105da14ac5d98b79070602bc7028b9b149e20ec2f38b3728061b12176c52b16f22eb40528bb115222ecc1c18a4f19fe)))) (q (q (ReplayFast.packedGroup 6 0xbdc3aa88390eaa1ca45bd827b1cf22dd213dc375169209ec57d8393166109ee56a80fb1b423dec8d884cb1cb609ec43542f796fa1d548c2427f8f9621f4439884504fe33c443e82f90f96461c17b8b7f04fe1f2c43e8fc919e20be48c382f716aa2f4419686b70a9606cc5fd8bd109da348c9b6432d8f9621f488f827f0f9621f467882f9230e0bdc5e88b5507060bd401080a504fe1f2c43e8fc91742170c5e88bd300323f543cd879d0a4220ec3dc84ed26da19841c242f7804237540e086b7197e0bd484e940b093242ba13fc3f919e21f2c43e8fc905f20084052872905ee412c00c832d0b7209fc5ac88df174a2e0c5b78bc90b861c244d188e9127a35741cb8b0a84ff1f2c17c887d19e20fe417b904b065a16e413f87510eaa206c4118bcb16d22d4c5be879d06020e0c6c2427f85f233c417b904b04fe2d1c8df8b5e84ff1f2c17c887d19e23f2413f8381169909fe3e582f910fa33c41fc82f720960cb47e48021014a170c13f43858b7221f431b87070dfa079c35b8a55244909fe2dc80190e5209fc19b91bf16fa1c244d1893d152218dc1638385186a2c5a163c781058d09fe2dc8b49107209fc1a783978f02013431b90fa865b3f241964381a37e2dda196c021014a0cb408680190da6174c1c0838714c6237c5d28b9517062dbc5ee8bc90b861d5c1e887091e46293c4d18923131608e411b80e901ce257c4e1895121b20ecc1da8149072e23c445881d90556114a1cbc919111e32e48564387a5e620e21c0cb5917da4bcc41e432d865a0d3e8f68b5907022e0a196c3871c320064963832d069e45cc5e443879c32170c5d292f323da20f21a7ce19065a20f45e4432d9c321c2447e88df174a2af458542f78f964232178cba5172a2d0451a8bc885ab00840528ba50b862b0c00c8bdd1e3e191213ec021172a2efc5ee8f1f1ef62f7400c835708322e0c42c8a630d06396c45082d7164e2d049c188531b660e240fc8a0d03a607344af89b31266166436f8593117a22dc45889571ed610746cc41938f9629345c182f90c0e09f494180fb0c023dec72d819311422f441048b2725522d043ce8f61179109f630387cb004209f407d8601099e132c56b887b06e6396c17988c484fb181c01080a510960eb43e58a4d17060be45df8ba51586170c5e4827d10f621c45ee8ad71e3e0f4463985af141a281c4b286450a4216342688bd10e12262c1988b4084fb0be410687cb149a2e0c5df8b2717920eb401080a517ba0f446398261941a24cc921420d87461e040268c52826f2d0419880190f9629345ee938300420be478f8853140e2594506893303f226cc4af8b83177e298c3f580a5161604dc53f838b03aa47146aa868307fa339422e8d5907a619142e48bc914c208541878895125107e60108019191201f45b788451e3e214a09bca4d0042029443d907310e20fe45b7887d14fd030e35b90a681431dfc17b406f8eaa23b200cc019014a210c5e580a10032029442191a500de1f6c5e98bdd0f96300478240a18032029442191a500de1f6c5e98bdd01422c6421c837501862d6c1b680f702062c345d386131ac9030e69f8bdc80df04dc3c98019234a0284106806f1886396c35b85830d9210e4130820d00324694052884317ba396c35b8111014230b45e58137106e35940fc8ebf21ca0b545e98375172e2ae428280c284c321cc8d2406f803204dc03780a104bf33dc3ca420d8032083443d91a4841b006409b879301421e5415191a50872152c052884320e62d6c5ee8425170a0e0c2c08bcb10e21d8c0fcc0a510862f748d28bfd10763c1443e9286826f0064052884317ba02848d2813705aa07e421a9073041a44a40c4420d80324694052884317ba454c78380891cb62b520fcc137003202944218b5b17ba0b5469f8838831321cc3bb887a827335ec3bb8e5e826f0064052884317962f7405091a5026e0d5c21a9073247e04e45e98f91017e40845604139803202944218bdd218e3c1a09bc019014a210c5e58bdd014246945ad8137108a2ad46168b85070620ec75f92871f862e5a09bc019014a210c5e58019014a210c5ee8bd30eaa2d6c52a80a1234a33a4594813710fe10941f6832710ee13d209bd1bf170901be00c80a510862f7405091a5054a138c5748e9516b610945c2806f1fca28e45e5938b1e0e205409b406f8032029442180a1234a138c5ad8e9518b2007c15290af118a2ba42bc8019234a0284212930103124534052884317ba2e145e5938b007e01bc40581dd026f0c545e9406f803202944218bdd234a365c6ea81111aca2f4a01fc87d0e0500660108ee7007e058c00c8165054a01bc3cd8a5915d230f429a86f52752111a037c0211dce00fc00c8165054a04dc329806f0f3104de0108ee7007e058c3fe81370032059442081f91b0e0574106933d0a963c2417e82d107ee396209bc03f04be008477381630ffa3c1409c801902ca057431d882b104e04dc16a820d0f3a1e2c32b921d0b161bec72c87e9079a0b4c1078075183e20dc2b089cb0c0e24e42ee80c706a645a2106c901213e01d42a58ddf1e1104e65ef884117b901be0108ee7007e058c3fe801902ca18ec12f806324ae210472c82d117be07e438c91e104862e1c1288ad9072e2b4a00cc02100322f7c31d813709262f840fc86f8803321040108ee7007e) (q (ReplayFast.packedGroup 6 0x2ba482c820b185e396c90683b320e6342484e420b81621f2c0368ae904be41640ac852104fe0064010820b032640dc3be909d04aa33441e6832d17ba3c7c16a8ed310a5082e058806d20b21f2c57481590066112c0108efb0ef63bfc8ae84cd2096466476385e8832720643a2406d8162056429087cb0f2a09fc019802100da229c179820b00e6466468f8eff0ea21df412a8193250620dc0ee41ef99120084052933118e62d9c2dd8b3883bb00845ee8b6f1e3e0b547698c388327396c84d887a80db09fc019802100da31b43a8819317ba2f245b78f1f164e098461c419388964c1a082cebf172d02c6019844b04fe00843d880b1020a1b3c40581dd18da229c62b4105816209fc0198021014a04140c98a8d069e07bc1c0834f03de2a342258665053233846b28b0683df2a3400c8bdd16de3c7c5858ac307a22ffa0c9c021014a09fc019879d0162041413e8357003204341848a63177e2f745e48b6f17a23c7c5d28ac303de064c1e887090b8648146d98a0d140e262c19d8995039a0cf473d8f3101d6130444b88dc8613044441b883b071a112c8c783bc84fb09f408883b684fb00645ee8bc917a23c7c5d288df0e12063e2e1913e820b02c452a816b0f621ebc3ce827f006600643e58021014a1fac1848105177e2f745e48bd11e3e07bc3848a0d140e284c49988a5031e09ec563418f81622dbc5e4879d0066112c13f8193168209f47b091b1164d041601083a70c0e041407d860123321e6c45383151ef6035c3619233199a063c2ee4315899e2b5c1b9410582d6006401080a5079207bc5068a07020a2d1c5b4831516d50416499844b07a20fcc71085d3020a248c41c83d321ae2f1438b8c6e87e7008405285c90b9620c41e8810d0896174c9938839102e0f4c5e28b5515162cf21e9c75100424bcc3aa918f15b649cc286918d051e42ba1e4cbcb17a60c545ad43a7876e03ec65980211ef6348472d886d23322a941b9430984fe00cc3ce80b1069e0c241d3813716dd0e9e6708b07160a1d546b28839071a3e821a7cbbf17722eec58187551fad0c262258021014a0d3c1848af722824814670895f16de44cc5ac434f88960d3c1c183a71cca20e41d7c7551e410e9e225834f286e0e0e5df8bdd16de3c3458541efa22e39845b340b194aa00cc13f87cb004207bc1d38c2f0d560e0c40583b3076e02c430386c321ee17f42ff8ee50412135462c900a81631f2c05843a783de09fc0888033074e0ebc1dbcbfb16a635945aa43af874e07bc13f81110f3a00cc22587cb0042029483984351b6a455c341880b075e0f4c1db8a0d19f620ec1ba836d01b63cc41e443d384fe07bc088838087932e7c6b29004876f00642ec43af886a238c6b143a783de0cb613f81110066112c1968f691e5d0cb622581110ba620ea0f7c3ad14aa05ac3d8879d04fe00cc00c87cb004202943f58bbf17ba2f247308f1f141a281c5088a13126633ec4b289b9114a0ebc0f787090e162f441db8ba515860b54323832d0ef62e5494184f10b322602196c021014a1f2c00c8bdd04fe00cc78f8ac3074e0cb21dbcbc90fd61f2c00c803304fe29545df8bdd00423c7c052879d1cc228344998a13114a0ebc0f7870917a230bc355880b07671f9c686854a875f05ac01080a50b862e941c1827b96b217242e5883114c6112c9c18b410ba60dfc6b58a8b042a08740ea8a6f1b8d07be5ee80210f3a09fc78f8a5500321f2c89f827b070607ba1c2ce5b10da399a1c1d0730bce280c72d427b97ba1e7413f80330032008478f913f014a2efc7308a111372281c4b28a0d19f6271c5e483ad14aa05ac3d887cb174a2b0c16a83a70c8e02e413d90731b6a202c5a0832d17a246b46808b95164e0e0c36f85f10a7a13044c043838c0e0834546432d96822b0c5d28bdd177e112c00c8021014a1d1425a8e7507662e5213dcbdd0f3a09fc00c80211e3e44fc0f7cb59065e2d02019c01904fe1f2c01080a500662e0c5ee8bc9149a106413d8ba517a2170c38481ef0f3a2ae478f88df227d07be0f7803315722e0a0f7c03317922e0c13d8bd10e1200840528419174a170c3e58a4d003209fc46f898d1322402416a403384fe00cc1968b7d075e07bc5bf875507062b543e590731cb602fc98343838eaa2fd441c41ef875e09fc19680330f9607bc341894b20e6397c5fa86ef209507be01081ef065a2df405283830b860e145bb43838f9600cc9f5802103de0cb4658827f170a2df400c80a5074e0e0c1d9cf951df61dec77f8e7120964744266887b02be06fc2f4911301890ebe1968b30874f31644778ae8870b3e541c1cebf16e90cb655c803283df00cc13f8ab916f500ce13f80330832044413d857d006609ec13f8419022207bc8dd8b6a83df09ec13f841902220084052832d0b8607ba196c27b04fe10640888021014a0e041968f4b0d0a3c421c0cbd31aca2f2a196c27b04fe106408887cb10fe006401080a50cca0cb441b89b30ea2476436f832724290cb64cd864719122e7463983af134509ee20c887f04fe1f2c2e88f19209e1b22019c27f04f62dfc196827f04f62dfc0108b7b19622d7c5c28b7d00321f2c05287510eda1dac3a28c6d162e2dd425a824b1f2a2d24088894b16ee170c92c8033173a2652196c27f16fa2dec75f883716ea0be67ca811085ef1c2c53e427b96fa) (ReplayFast.packedGroup 6 0x2bec17080f7190d0b862e98f2d05c22cc21b7c7d5218d0b861ba839315f647e4272836f04960b845af8e4126a2321c90d926d1c6a40dc26b8c5927a10b861d682e11c810dbe8fc8b770496241c91c81f91cfe2dd20fcc24b009a0dba0bdcf2d0ba60dd4010838d07262dec57d817b16fe07e45c0837f1b522dd21bfc04d220107e62e98f2d00420e340bd81f88533471c2d38298833f067c553417b80420e345bd817b088a2dd2196c657014905ee79685d300420e341c98afb236204446b28b7c80433cb42e9837516622ce41cc8af50702044459a832d02f60dfc599804d06de00841de436f8efe321c1b7937f19150e0679685d316620e6457a802d238d0dfe59c834f9d7e2cea196cf2d0ba6092c1de834f1e5a174c12583bd16620e6457a85df0222008601092d282f70cb41de860b02f50d3e76a8b32865b174c1c6839915ea03dc7968375190d0c5632f80a483f33da45bf409f88660db2010c63503f200cc9a08b310ba6027c59780210e5610040528683215237ac59a9023167107e659885d31e5a1e040b083bd04b607e204fc03326822cc417980191e5a01343c0825b0ba60dd404f8b392362005459a8c5315da35b466787b5089a11446d9820b12f6029204fc0332682174c796878102c201341ba83090eca16e4756832d166a1fbc86a84c90b0e0d3c1fc90a927360292010c0210ba63cb43c08161009a0dd418a872b0d063de404f87651d5a1fbc2c0917a862b2cc41de8f2d04b6174c0fcc315236200540fc436f849634dc16490991c810cee19685d31e5a2cc41cc8af506122cd41798019077a0dd401080a500661adc8398bf7167e49243f7836f0c6e0cea1b7cb3f067b40d4599433b8ace2cbc1848ab7166a096c1ab804d0b5a0cf45068a07138e33ec6c88b3b0f3e383419d849d0a2e12d466c8bef04561a6c4c9836e862b0cb42e98f2d16620e6457a8309166a0bcc1de83751432288464488a51daa2ccc02686370eca1fbc18a80330d6e41cc59f833d952a2cba18ac5ad16620e6457a86371e5a01342e982f306ea4d0418a8f1b0a3a13242c0833d18b231ea1a7c5d306ea3a5463d433d96622cbc998935d0802119c330879d0dfa1bfc44381c5103e0c0422c432d8ba63cb4598839915ea0c2459a83bd06ea0cb476a8b33009a18dc18a876515761fba196cb3107322bd42e98375163210f471643158f0245a2184d02300aa091c14c42f396862f741c68b84853303ec1d1836e84ff2124431427ba01630fa0eec839075e20ea01ace3f006a2862058c287074a012a04ccdf50add01be7438e3d117901b6322864b034e4582019c06d00de02c413f80330f96026418487930a66148400f801900422f7416a81dd1e3e264412f904b142235fa04cc06f00da02c413f8033089600643e58021013209ec13b8bdd17922c9c5a08f1f06fe0a645ac8ae922ae10d412b924a84f7008413f803300da01bc225827b151a1754546844b00322efc5ee8ac327062c2c78f8bfe84f7096c01080a504fe00cc036806f0132112c00c87cb0fd60bcc5df8bdd17922e949c18b411e3e1c242e18853141a284c67d898b114a430c198827b172a2dbc1d18781009a18d4629907285e709fc019806d00de0c2213bc11103f1082e5a18665167107e641d817b9aca0e3459d413787ca074c6d9409997a2044468b8b3c80df02c40378277026e09fc019844b0ba620e40fc875525e602640bd41f984fe00cc225806d026e01bc13b85d3107602c45dd8b3d1cc618545c88099a72a1d2a037c137041601b413f8033089601bc2e98099179607be7188bd28133112c2e981f900320084052933103de1994639893d12be283441d89330c0e18541798b6b16aa2cf47318b9115a24ccc6a9804d01310bce22585d300324cc441c8e210eaa4bcc5b4850d16a605ec8378ad11bda031c06d81c5101907e65dc8e31177501be0fc8bb900de2ce20fcc44b19c207e45e28b3b160a0e348d8838683f3112c75f806f15ea46c4599406f88960e3468b806f107104de105825b00da09fc019844b0032008405287eb177e2f745e48f1f27062d040fc895f04f609dc09b427b88964e0c4298a0d12662d045e8870914c62d642e9832f1a9e262c10a821d04f629bc0e98dc684ef082c3e59073017e396a09bc03308962f749c18b4103f2257c010827f1e3e2f245df820b00da006405287eb16de09dc09b82c191423dea13bcb6f08964e0c4298a0d1266281c5a08bd10e122b1c5ac85d304f60fec1ef42618042029472d83850546310c1e687970282214c2908ed30c91082e3e5820b04c244a4010803300da09dc14cc44b053209f45a0429988963e2c6c78a0d126609f45e4851116dd09f68ec930684ef0084052827f00da09dc3328f9084ef2efc58f8b3923b23dc2130c20b01623f52105c06d0f96396c43d820b04c2152c0de8277279a1e1a13bc7cb041602c4019844b004209dc8cc80730aa2250213bc7cb01621e4a130c06d016200cc22587cb099e16042bd87870f2e207c16087d684171f2c72d887b0416098482580b10066112c3e5879327d609f2130c7cb1cb621ec019844b04c21f2c43d806d04fe00cc01080a504ee181213ec5790fad09de1fc80fb04fa09dc30385fc841701b4105427d964e2c2c1ca838284c3154c21f420b8f0e396c31385fc80db02c43e5802100da))) (q (q (ReplayFast.packedGroup 6 0x13431c8245099a01e487f451d8c6e0134693931116aa1dfc524851d11c6253a356c0d90ba6152435b919a8d5718dc1ba8abf009a174c0f58d27037a43fc31c8b550d5a247c35546ad8ba616b435646b98c6e01346d691148d5b3ee4355d311070d1aa606c8abf0ba6192c9ee8aa115be1e32353c15d01491a6e6ce83948d2f1d7c3ad8b268d0b0e44020428b906e0a2c6778679160d19ee5d2839315fd19e61c98bf9161119de9b1936506d919d60b285d08937136424d457b8af215ec03a45898a3a162487d467383c61f52333c8831d72209437a93808cc7058c2c585d08cbf16c42bf87028cbb0fe460846058c0a19742fe437b86f62c2a32ec62d01b62c2c1bd836081631a0c2e8408f864e02c4047465b8caa174232cc41f25c5195e0b280a48cab16342ad854a8ca70e3c58545f196822d642e98dce83a729bc45a41cd83a6073455943df96822fd480e90c7164d0cee2f8833b167504e686d813886772d0419d8bfd0042082c5988b4106ea174c79683991c822bd41ef920b23150cee6ce8b4084f71ac401c8c2f280e152a136c66304d900865a0820b0ca60dd42e980211e5a09ec64b833b10da44b2329cb3b00662cfc5fe8b408993301c0f8427b84162d042e9824d067509b63338a828417404c3298a8516822ce40198b3f1b522ccc1d7874b099219541458f810636013459e8c0106ea181c4f38b3b21ae00645a1820b1c164c3469c8a0d041e12746c8826d050608ac66c84b50a2e09ec897849a8cab18e42548f808ca72d040199143106d132680984c90be1192e06c8c11157d17c60198b3e8a932afc440842d06360c4a264c42b0fd62d042a49143106e132441c4549968204445a087eb106e45f43a8877305160dd4268c9ff162113261d783751ed911166d48b3886270dd482880d885c30e4c1d9807d1619089e12890c084471fdc2a487f882172ddc5c186070222184c2dc8afb1542013428f84b1022646bc03a81e7007a035c61486ff037e238c085831d044e1112089caa109a201342dc8fad064630cc1688223103e034c57587d480cf2cc40bd85d31e5a0e4c57d811302f6174c79682e116620e4c57d806706ea177c1898b750f02013455086370b7243ec2c484c91de2435427891af20cd176631b84f10b0b157c833431385c23b545bf406796620e4c57d8f2d0ba605ec033811386122dda033c2e116fe019c5ba93d31701019e598839315f63cb42e982e102f60dd40898067062622345bb43138c6e01343b2854b0be212743258b7f17021d6c5be85850bb22e1c18986510afd17665bf8b810eb62df42c286b70fc217622c2c7090b0a160c29a8651170e41cc5af8019170a0cc43cf896e8ca328046c990628c97170c2af863b8afe180629a832c8be3177c2d685170b1213242c08ef10bb2170c17945d996fe2df43848b8106262e1c8398b5f170a17643cf85e7940e2b72189cb7f16fa2e0450089d3143a418c179c55f0659044e2e9817b16620e4c57d863706ea3cb4026876505c22dfc5c084b521462ddc2f382f30a2e16b42a581130625179e2f18bf885e70b845bf8b7d0e1212745988b8105e638344e18c4b141e00645c28923067e21422eccef30d950bce5c0879f05e50c4e7158b868007000c3fd42b185620c4a1bcc84106f1148e0a5852280271a14009400186660002036c83100d904de33781368a0b107c28240c181822f2212fcae904bd175e31d86d08bab18ec366401b8c76006a00ec63b003914e631d8538814b197405245d18cb202920b2c165014914c629880a48b7719e405245a78cf602920aec15d0149058e0b180a48b1b1af4052458b8d5a02922bfc6a9014915f635380a48af719dc05245798cea02922afc673014914d629a80a48ab71ae405245378a6e0292297c52f0149154e00c8c148a7b006474745158032214a288c0191a8100a63f58be6800700a400144ab8ab612aa1bcc21f06f10dde20383768027210c73a40018002004a036c82b00d914361be8d1084631054118446b8c6a1ffa03bc46b00ed00ae015865a8a0b0e8485e450190861ee227ec8431fbd0a869bd82a0892f199469243db908e125a1ecc3d907b513d6423885683b7076c7b944f18c6a31a2276c88311f1138e1d68a9889271dec42a4465871633b2231c39f25c1116642192c888a71dc441f4119871a1bca071c11901c5113642386968597220416544479cc62f42137c77f04dd0e6e423839a888b1dfc2324441a5222e9221fc0552565109e2139162887b47c4654407b8c6a01ea20ec77b12cd10663bf91e687ef189c7cf43f38fa647a21f2c06320210f7e3bf84fc87a718c46d240178c62005a01ec633007905863c08160862f108418b43d194a6438a1e4cf9d17b90276152809c859f0b3c5e442bb89da2f420fdc2bb03f503fe27280fe877b465c5ac400f8066003a1dbc65517490ece7ad8b6e875f3e845a043a7a7862e521cad2e917910e1e9588bde87074db45e84381a1ca2f721b5ce6517910bbe5f68b5885172fdc5a0404180822c9a089c5d31e5a091c1ba91fe80cf174c7968b3107262bec0bd8b8106122ddc123804d05c20ef43ad837523fe4d047d5836b07f20bbc71b828b00ce02940898b7c86ff226c48742e196620e4c57d817b1e5a174c1ba81f905c22dd20fcc04d0c6e1d940fc42e186ea174c7968b310726) (ReplayFast.packedGroup 6 0x218460b868307f22cbc37f855d0f66478c61244ab807e0df42e98abf0f3a0e9c00c8b431b522ce41ba8a19143a32246ee8e7f0fea0edc2c784aa8a1f1e74330806324ae341c1fc8c24898f174c01f837d157e0e54327914306760e9c00c8b431b522ce40f5916906ea1ed473f8d9d076e181c01c834b0956281c63b84c70abe495c33e83130dd217f426c85078a7229d2263c33b168a32bc37f854b0d06218c71f83f922522cba255c03903d60cec5a2879d1c1e214433083cd195e152c238c31b005a11da237c0f5241111865df8019090211fc03182d307f21bd443183f50d061a240c385d088bf322403e885116de0f342108476876b03e43178df8869715742de431386420b4c4fe42c58da62e9494182810ab10b0e1fc840f08ee478c5b7429b8da62b0c43193b314320f341eb8c8916de383c0ae86610b9d04ae8b8879281df064c50b857b065901e63168ed8807f01e41d38b5901b22afc2e98375007e0a6c327812b058a07ac07783f908ee0c6c9c88da70c0e1ab417740ef96b203642e982c503d60a6c327812b070e00fc03c83a7072a1dac596837500322d6c9c8879f01de20dc43193b305de286c50e834707ae271c6ee8727168e00e427786f51ff21fea077cb590536193c1ca8b5b0f3e04ac9c882c5007e01e41d3876b01b2174c34180ef1432322473f883713820edc30385fd007217fc26c86f51cb2402a077c68316b20a6c327839516b61e7c0959391058a0e1c01f80d9165a174c07781990d46069c1db8cf30c5a37bc5a385fd0bfe402c26d86f51cb103be5ac829b0c9e04ac1c3801910c21efc6528b2d00f20e9c1ca82c516b61e7c18986d30ed628ec55f825b0ba6112c45e80ef13d6322473f86a9109e1a941f482c286272d643b582a9089e0f9c10e8a0d1f36271c499849d0e4220dc4178607235e051e881835281df21843df8ca51182236c45e8925134a1e7c3b5839305621fec2cd899907d221445068a11138e39fc41b86a501de13bc38f8f9b105a20bc514834b028e230a162cb590536193c03c851d074d0ade34a869310b621743fc82b721da2384158412b96b62d6414d864f007e0e5403c83a701b22cb455f85d306ea0b145a881eb110215244fe847b0602109409583d7168d0b1630a8d9c853701e41d38b5901b20dd401f85d3157e0c9c09a8b5102333afc1ca403f80f20e9c5ac83950ed62cb406c8abf0ba60f3435582c516ae0c9c3be8b550e120c4c5a8811911060fe401f838700322d6c14d86610956214c57291e3140e1f0c7108b4718ee2534491827f1cfe0ed40d386430d490a6e5ac888303d62cb414d86831bca479214dcb5907f220dc43184c71432108414d403f81b2174c0f585490d6e3ee42d8845f007d0c4e35f8b54858b01e41d38b590a3a1aac03c87eb0f060e543f580790ba62d641d3876b079a1aa473f83b7106e181c06c81eb10de0e1c01c8a0718ee283c6ee8b5b00322afc16283130b1e16f46fb85510aba362a189c03903d611c4657870700aa11bc230824921ce093c916850701a647d2162cabf0ba6018c8d78321058a0c4c37485fd0e7e1e52189c0790ba62d6406c81eb10de0e1c2878dd906251aae03c83a716b20e543b585d30d721aac9c88e7f1d7e0edc2708b508d570e5435c8b55157e174c1938079074e2d643b58b2d01b200645ad86bf16a204640f588830e1e0fe47dc86f5070e2d1c355807d143220dc431860726a91afe03c83a71d522d6235cc3950d722d4403c83a71d7e2d6235ccb59157e174c1ba86b90636092414291c90d861afc18946c38126025c9ef46bf8ba62afc18d8093012e118412746b980f20e9c5ac83950ed6036473f8837076e181c356c05500721b5a355c3cd0cc2018c5ad93bd10391aa600c8e5116b514766d48b50827b04f44088700898f181c17780550e0104ae03c83a716b21dac00c8b5b0f3e21445078ddd1cfe20dc75f87fb076e181c5a8858f00aa1c1203cc12b00f22d52095c4c702561ca49c8419182222fe203ccb5901b201e455f86390222131c0c845038a6a1e4a263c5d3157e2d6406c82fb06ea01e43c0878d009a0c9c14682070a060e542638acc85f71e343c0832705f61a443e9826e898f01343c090d50b5e09bc2638b548a0701345ac8607022249cc09d44c79aca2d6214dc07d168d09663c08327012e16bc8fd869082572d6406c8abf0ba60dd412c83270f021e3443f829b1a56416c73b8cbf025643d212cc9e716b2036403c8b51157e01342728b2d1476174c1ba864f00322d6c3328259022220d4305863916aa1d2c1ca831b0f3e382c9868709141a283c1078215068236446ee8283227e15ac11585c90b960b262638cd884b32d640c8c69b0c9d01e655f804d16b2174c1ba81eb0c6e1aa428e813f0d5616cc03c8b5d11020c4c23d83210322478c1fa407990b201e45ac86a9157e0964516939084b32afc026863706ea174c0f58b590a3a16cc09f85030592035c03a4079957e174c1ba8b590d5214742d6804d0c6e349c356854b01f201e435e914704b101e655f804d0ba618dc5ac851d0b5a1aa4356854b0d721dfc122851b095a01e235ccb590d524e42356c2492721147606c86a9157e174c31b83750d5a0e1c28e86b904924e3235cc04d0c6e349c0f586b9037e015487f46b98c6e01340f5813f0d724e4435ec63703d6)) (q (ReplayFast.packedGroup 6 0x2d041978bd70f3a096c22589eb143235a43fd84eb1d121ef41f788bd141a249449982b105520f9c10e9257028d01ce5ee80190c0e177c18c8bd7021a1e7412d844b06ea1b4c039849b0c3e20b41a589a1098e24b44f58a190ff6093c15882a924ad118609e838700b20c642558b9517ae2d041ca879d007e2afc12d85d308961184413882d0e122f442878bbf0b3e2f7428e84eb1d12145c4f58d6907de1fec3de8a0d117a271c49284750e4d145e4e285168a3b286c50c89c70a2f322454487268a1f0b5c3038469027a0e1c02c84ab16820e5401f8abf0ba60dd4039449b8d5e4622039cbdd03d601cc5eb446185ae181c234813d070e016418c84ab172a00fc5a0832f17ae0e543ce8abf04b6174c1ba871f1386312c4e28c77141e27ac27583ef177e07ac00c8bdd253e25bc01c834b08c10fbe5eb8b4114c6112c2cf87fb00322f74227937b0a7a22ca16bc3ef105a20a4234813d070e016418c84ab172a2f5c5a083950f3a00fc55f85d306ea2f7494f84c714320b5c0f5862d00720d2c230849d049e018c92b85630abe309419082c30dea218c5b7864319e5093e01c862d03d632bc37f85dd0a961a0c18d824910c60fc41fc824f01a5118641688290e3e34e46258661141e32bc98c88510a962dbc1e6831b0dea11da1f7c469027a0e1c02c831909562e545a08395007e2afc2e9837507de0b5e3148bd7177e167c5a0810d0f3a096c00c8bdd253e221428784610a96117c16b82490fbe07143a784b5093601f45b784f78dea44a224dc9771366286427b8ae11d1222b2230c09709b6126c2fe445f97ba00645a0879d0a960c6c22f8a1908c1143e04980f90bfe126e32a8d49240a26ca1f7cbd703d618b400c8bdd253e01ce01c834b00e6495c3d98caf0aae15842a5849b0bba44c406940738f3a0aa4039832105a611dc16186f516de01f41eb931919e6463450c93b3141a13ac65281a7090a0fbc14844eb8032302a074c0e901ce2aba274c5950f7a370c51f44698ba612ac09e838708962afc12d803f072a2d0402c8469174911d610e82b088d30c645ca832f17ae298c3ce801917ba087c1cd846918ee308467c8e3b147e302c45e88c1134a24944868475068e085410e8e73047a0ac45068a0f1c9637743fd84e9131617142e38aae89d320b451480e706ce217427585f288eb00645eb8a3f117a24944d28bdd06322e54531879d08ea3e6c39383e707d22714158899913d6166c3fd4475917a26a45ee801906322e545eb810d0f3a127425284a109d2016c227847513be19c4508859f0c121a3c91744e9917a298c45883e91ce628344e389330e420d4c38684e194c622f455780cb116111d600c879d17ba213c50889b9141a24cc5eb82a907ce495c3d983530aae031c19685dd0d0618cc4cb8bbe88d3270c50389e9089e383c428834707d21c9c252817f133227c46b389270f7e0c321cdcbdd00320cbc5eb8a63085a19a433584691386281c4f4844f10a222c41a3872707361c840738a76873726641cd87bf0f7a22cc4d287fb082e13bc67e439b9bee13bc1cd44698d32170c63b8cf9215238ec51f910506b222f485585f9116213a41f3821d1f3510b634c85c317ba00645eb884f1b6e44fc2808a070f6a1efc3de870b0a4231dc53a8e3b0a76168a09ec4ab00b21e742e989e7027a404c1facbdd172a2f5c5df8ac32506167c33292050c2104f602c831909562e541ca85d306ea04f4155d013177d04f63148bdd13ce2f5c5a0879d0b3e382c3328cb7141a283c50887b5138e37744dc8d67060204f40cb83f9084a10b45b7804919e646340a48bd1029a052c155802b0f75065e43d84770d06497a09ed38b05a60fd4212887b2652396a02cc4ab06ea174c55f8059027a2efc4f3803f16820cbc5eb83950f3a00645ee8e0b141a281c4e381970c6a13820cbcb41065e00645ee89e7177e19940cb8e0b142226e450689c7140e01342728a63021a11d40e281df08d22c6428785df0c7221ec5e886830e124c3470686e1227e085424486210b96223c4ce450f92ca00644f38ba505aa170c29089230e12285c5e8877f159913864f3804d1bf213845d290ff0b8610bc0df89231cbe1c245e844e1809a2f5c3ce863917a22b6c3a58e0d25de493424e85170bf643ba0cbc9e710262f44384913f0b862e94818874a827b01340f588810c6e0c4c27092570279016655f84ab0ba60dd402c8197253d02f638487b71eb901662e98abf007e0e542558387177e01342728b41065e2f5c531879d06ea00645ee929f0efe18e45d28ac3017a18d428e8a1910be342c66787b516de0fe474a8059051a0c843d9855d0a1d14764e28c891346113c428937b0a7a1714030834712da129c39240bd95862e9410f8bbf09ca0cbc5318375105a1c2c386851d191248142278e0f10a24dec29e88b50cc20d2431a889518a617440738141017914764168995143228fc7448ccf220a23041ac849192e212442fc450f8ac2147a263c9c51912309a255c395007e174c55f837506fa193c19d84ab22d218e40cb81111b39065e31c804d03d618dc7b790ff14f206fc0cb8063184a495a0cbc77f0e021bfc03b85b3184a1eca068c15d1fca065c0688537014912ae32783950b820dd42e98abf0c9e00fc1be833b168a2d0c8a183a7003236a459c81eb098e143c8b484ab10be) (ReplayFast.packedGroup 6 0x28345078a071266377463b894d12ca0d4c7018b6f01e2324c43187b507f211ec3c991e30a42192429740f197ae31dc6058b950d26021449582b101e20c646b340f198ee302c34988c1120a22dc344879f03f608847ec8922808f2efc5ee8bd714c6043422580470db21a5434989df0f7e105468387a50f4e2aaa023c885177e2f7400c8b9517ae043422580f10232286c50c8a1d143e25e46448ddd1e8a26e45eb8b95177e167c531810d04b60c64023411998163a2442f87bd13bd03c60e28bdd0032043422586070dba03c45e8811910a6324c50387bf0f7a31dc74489de82330f341eb847b09022dbc37a84db1d8609d490440f180321edc649885f079a28742408ddd06021d32058cbd7172a298c086825b06321a3c07886090b3e02c437289b31362322463b84bb1e523d146058085134a24ac4cc82b10f4a19b44f740f1a03236c429e40b18d1e18242cf80b1140e26c44f489751e8a011e2cc8999116a2aac455892712d601fc023830d1d221e7c6b340b18c1231dc25d8f291816277a00ac03f06fa03c41d3801502322ce2016c7dd0a05005607883a7007e0df400a8b2f005a02c41e68abf00e6174c1ba81eb0fb2193c319824f08ee0c6c12c86ad076d09661ba85d3157e01cc05883cd0fb203c41d390350c9d093e3b886f5007239fc59a41e58d061a642af860081e300fc1be8015165e2afc01680b1079a01cc2e98375009a1dfc31c824f167207ac31b8f6f03ca43fc93383c701360a2412286bd01e212b428d424f8ba62afc0398059005a024c327803f06fa18e459a860b0d35079602686390c6e29e487f409384de025412c4015957e00b403985d3002a0e540e080b1079a0dd403985d3157e0c9c09a80931d6a0e9a00ac03f066e0df419d8b45081e2d0c00c802d00b201cc00a8b39049e3b3471f87b50d060b5c59a81e5215225442af85d107721e5216bc633007217f42ff84d901f24c24805424f80e600fc1be8015167218cc2e981eb01622afc01683cd06ea286c0f2803908e2081a0f2c93f00e600fc1be8015167218cc2e981eb0c9e0cdc55f833b168a103c0168375166a40d41d3804d1ede43fc06d81bf06ce08ac4a740158c9e2afc01f837d005a01cc12d86d31b520e9c31c9143002a20da016c03f06fa0cec8b4803f06fa2cf40168755072903463c993eb0a5e01d2058c03f06fa0cec5a280d103ca02c41278fc5012620da127c0b103ca2afc01f837d00e6093c1d382d7088a193a16bc0b1157e174c039805901a2079412787b505a32bc43c9424f8c722b52058c0b101a21ed455f803f06fa0cec5a2805900e6174c1ba81eb0c6646547e2824f009a01ec7b78639053743fc0df81bd07a601d423580771849093e55f803f06fa0cec5a285d300b203443da80b1232a3f14039863303ca0e9c73f83b70072436c10340b1872a00fc1be8abf049e1e041d38ebf167200fc1be80b1049f0e540f280d1007e0df451b8abf06762d1402c80730c9e3f143df87bd0efe0e9c22286d30c6600645a1879f10a228345038c77129a39fc1db8039040e41647108b2f081e380c71f81a7834e2694352814d0c8628a44c5420780aa1b5a068c0d103cb20d401f837d00e62afc2e9839522861dac6b283a7167a07060268635083a09ba0c7c1630ffa097a068cabf007e0df419d807304b620dc01680d11672005430a83a70c7245a2068c02d0c9e2afc01f837d06762d0c41b8607003201cc2e9837503d6063c06883a7009a3dbc1ca91690f3e18e472490ff0b1e3102068c3750ba62afc01f837d168601cc0f5818f005a193c41b8607003239fc1db81c101a201520c7c33b168a46bc190818e838301cc2e981eb0dfe163c724879f0729063e33091af1a762b9459783f907d611da068c0730ba607ac01f837d06762d145a1837501a219848d78d3b062e2cba068c03f06fa0cec5a28b4300e6174c0f5802d0c9e20dc3038019072a1e7c4288e49140e163c63b8c8d0dfd00b601f837d106e174c0168093957e174c193803f06fa01cc12d8b39002a18541d387810f1a01ec671927321961a4410380932016034c89c40b18ba600b6016864a80b301cc01f8abf0ba60dd402c8327024a02c41be80d11672063c32540d181622afc2e9807300b20e541ba8327024a3afc1d340b180e6016401985d3157e01cc02c81c1070e02c45df8bdd168200641ba8327024a1e7401f87af14aa079406b82c3049e4ecc43183cd07ae28645b792050b4e0342127c6830d12169c9b0832c847f105420b823e830f034c36040b183822efc2e98abf00e601645ee8327007e2d0400c80b110fe0e1c3148ba50f3a0dd43d78a5503ca0b0c14d8911199d02c60e08bbf0ba62afc039805917ba2d04193879d007e0dd401987af14aa0e1c0f288af07da061c16183cd00c62dbc9d98ee10161070603983750ba62afc02c8327024a30440c7c13511060c4c03181eb110618cc27c92470e0e01d48f181c11002035c67884490bba0bd4a0a4147831e2e9207ad20901ea17fa09ec0d714a904960268781159a0b441464073807e03641bd8b4080b3174c55f8059027a0b5c3038469070e0c642558b9517ae2d041ca879d007e0dd4230849d09de00645ee929f00e62efc4428147191201f470788511c162dbc33083cd0bba4a9c32a85fd0bfe136c09280f908bd051e5ee80190c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f741978a630cca1a2477081d300b60fa47468c93141a281c3e1898b18ee172c2e48e89155e26944c782151192246c14941d38d121c2410889c903a6283450d84591d1238f455941d38e1208444e381d30f56087439041d3865e1c244c58ee1117222d40e9892114de1f0c1498215046e2332108d37b18124362102c2370409074e344857310be074c50d4207864e081c40f41d39b221c243ab87a9131639740e941df977e2f743da87fd0f9a03cc0ef80f916de1bd423b83cd0422070c0b186650d12324a108cbbf17ba1a0c2c686651925081e5ee8327168245c410380710b5608445b780f30f6a30ea108c3270dea30ec3fe8809118d081e8b892cb10121e4a0dec3270efa06f40dfcd1f04e63d646f341bd8efa0c9c608919509da1f5495286b3212d065e55f85d300520164039815981260bec467878c81e701f48b7402f83be0ed2014c015032e2f7c0178073157e174c1ba802903d62204235874b063603ca014c015032e2f7c4f38bdd177e199400c8073157e00bc02684e517ae00fc5a0832f14c601642e98375072a1e7c7058a0d141e281c4e38d911bba25940ac85df0c721d2c5e8802906364c343848e0d0ad6083c10a913f09120a0c2e5822b059105664f38bdd177e199400c814705aa1c24290815917a106de31a807b0c721dfc02681eb05363dba0cbc1970d06005442c802f00e62afc2e9929f0c722e9456186991ede499c2af85d0832f005442c802f00e62afc0cb8639253d065e00a885900e62afc017804d0ba60dd40cb81eb0c6e3dbc87f81bd037e06dc33092710dfe16cc94f877f00ee309403d8074836f00545ee8bd7133e00545d28bdd17ae00fc5a0832f00b2174c7078db7140e1ed43db8c7717a238fc5b78395085a0a220cbc015174a2f745eb885900e62afc017804d007e2d0419780590ba60dd45df8635072a4a7c3cf877f1492314c0cb8e0f085a36dc50387b518ee0a2471f8b6e832f1984332802d0ba206dc2a54119a1721bd2023c5350de900be017801517ba2f5c02c85d3008e10941ca82970f3e404c4f38bdd00322e545eb8bbf07ea199465b87b5086e21ec341826080f3397439b8735047212f2023c015008e2f22024ca6f04222252023c01517ba2d045b7807d13d6273c01789e700322e545eb8a63007e1e7c3b38add141a281c4e3804717a2144c2b5870918b6383456382150942172c4db8aaf081a33ca023c01517ba2f5c3cf8b950ece00bc4f385d3008e32dc1554047802a00bc02c8073157e174c1ba87b516822dbc5ee8bd70f3e2e543b3807d13d626cc4f3923702b21e545df83f5051e167c3328d67231a0c041fc8629032e3b2c02492652626126429c402f802a2f7400c8bd7007e2d041978a6300b201cc55f85d3070e011c36981eb005e1ed43db87bf0f7a2f4418c83950f3e01e408c85df0c5a126c0bf8b6f081e01f41eb931919e628649d981a7141905fe3169059040d046612d8b9517ba2f5c3cf879308960dd45d2903707361d3c144852f04ea1e545b782c3051e463203cc79321b6064c3a3824500f102c6207918c805f0c6405880730ba6011c0f586d3070e00545ee8019172a2f5c01f8b41065e298c02c8abf04b6112c1ca929f0f3e00bc72487f506920d1c1f383e913da27ac4f48ddd138e145c2638c77215a1294416870d10be21840bf88b50c7e0d6445d8894805f2f743cf86610da600645ca8a630b1e16542cd8119049e0fa41eb899916de00bc50d851d19f613bc27386330a8e416437f8e7d00aa2e92017cc0b10be00bc430424f90a2392c5038c7718162184158841711c104665ee80191e8a281c63b885f0c663a92058c047070e00545ee8019172a2f5c01f8b41065e298c0398abf04b6174c22580b10b2a166c1ca82970f3e213c6838a0d141e105420b89c71266377404288bd0fee24ac186805b05520f9c15987a306a6127406386330ac902c600a8bdd00322f5c18c80b080f318b402a8079100902c64cf8e46808f0e1c00a8bdd00322f5c01f8b4100b201cc2e9844b157e0dd45df80b1174a011c08c86950d26096415b89a5181628746ee8bd7172a167c18c824e856f174c02c801516822f741c38bbf157e00fc039844b003202c45d28375008e046412c8bd7172a167c53182b70cde19b44cc83e70f4e0c6472442b78ba6016400a8b4117ba0e1c5df8abf007e01cc225801901622e941ba804702321a2412c868317ae2e542cf8a6304b60adc3ae8bd1276e0b5c5b742b79c8e1e943d3899907d214f45728a0f140e377463b82b685af416414487dd0dea152c0ef80f902c6070a144d05915d21e4c29a85370a5e1bd42a5826fa3c617a212cc6950d121a0c5eb87b510ba08843c987950a6a14bc14782591a8a2dbc12f86f51fe5096653186610cde19b42e889990282097c3d38cf316dd04665eb8b95177e167c5ee801914c603c408c86610cda199412c899907ce3d143d38a07276631dc207885f16de1ed43db8bd120b2097c32d425997ae2e545df859f17ba00640bc8a19143a01f46ee8b6f0632093c3da87b704422f440cc90590a06152a127cdf7179108863df8c1882f3302c7448c1910bd046607886e3198a26cc4d887bf0f7a322463b8f451c1e3a2466f40f18a7a19bc7e34047974a22145df8bdd00320cbc12d844b038a011c02d83e90a7a071c0bc816d02ea) (q (ReplayFast.packedGroup 6 0xf941df887920b510560268aa1058e1624740440d883e2dba092c327074a0492202c3e7043a3372201cfd308050b9600c87c305c9063e03088b11312223c2d284a1097213ca0aec15d14aa063a201c57d0c5616e49ec86ff0ba2220c9ed43ff8c5616e49ec87070c4601521fecb5917be2f745318bf3153e2e0a0fcc3a3083207e21f7c36f164d0f762be8fee87770fb41dd43d591061f243bd85b91c9a3f6c4dd831f00ea15ec0f48fcd0cbe0af21b7c883064e0e7c1df836e879f1d643b78bd11f2a2e521e3c70d0e410efe0f1842908fd0eee37a847c877328a44cc80c9043a0d421dbc6310a3d0ed68f8867687631dfc09443a7a3e24c7a017c0fb074e00bc6fa8760874f18bc601439b8caa0ace30082b287332c2430c8bbc83b71dfc0ed439594521c7a1c6d3bb00810e265828639171d0bd617a8318831700e43128e0503150e1e1158f16825f08dc097437b843a0f746a7436982a61b2215ac6930d2a02140e6892b05690d9e3a88cd309510d6e9a58b6b167a2794430813185be04c21acce8b13c90d263be87e4866f11045cf431ba7b6174218bc861080e387200dc01b1b5d0c265c1838b203a2c2c1848b268627019c1848f2c85fb15f42fe42fb8afa17fa17ac62b0ea22f9c16bc4d31c450ad622d82b508ad0ade3bf89fe84772e0c1c58bf5203a08ec585422384460ada11dd1a1164d07fe0ff823a8063134c01880551fdd0b461998aee859310c49fd87dd09b60da2161d0830a950af62c5854a856f16d43fc42b38a96058c2e842ab8a960a8c2188a58853f10041e78331069a32ec497830118ee418440f429b86620f5444f428d86661552136cbd526ce34620bbcbbf161607545318b951dca05dc0ea86e704da11720a5c84b02960ffa142cac3174a1f6c39489e7164e368c669909d0efe12d49418e7a85030ff481d4275866229bc53e891d24d622d202cc53300b100ee19d89e706ea00ec1c48da31a3909863d08d6084b314dc02c424f80121234538423f8a5e063c05242199666186c57a406780ce0e6463c4207840e2ff4167883a840f2cfc58482ff19dd077e41c8e7f267d072621981c2837b0e3403341b9a14a0efa0cbc2191c8505de2c986870dc905c65ed840116d902be22a8457039202ba0acc04b0f060a3208cd0030bb903b60f5863309f1032e20f81eb23a618cc24f84f9064a3ffc9da40c3806e48448e940b5938e262c3908341107102be0e78a82812702b4067407f8806101203cd223018501ce41883b10c8d01c68ce93fb264501662568494803f007c7758c5900e214e201fc283050a1e0402540298f6a2f5c3db828917a100562e98abf00e60164014832700f201fc00a80932505005655f85d300520c9c02c80730126032c00a807900fe2b0c01d89e7070e2e94014803f172a02bc3da87c900322f4442f84bf143633ec6c880b50bed02be014801500b22afc2e980af00fe00ec4f380150ba600a45ee8019172a032c03c8ac3177e0e1c5d28b4114c60164039810d007e112c55f84bf040e1d441ca821101da26d45068a1b02ee113c11f8cce81db33ec6c8829f0bed032e014805900e62afc2e981590052005402c8abf0ba60e543848d3d015f0b445e8407f8076157c00a85d300520dd455f80730fb207ac01d89e718222f745a0807f23c62dbc03e89cf132a25dc961805922fe2e5444186d3070e01e45d287eb021a00fc12d80cb26b646545e88751072a12fc66c8709250a0d6c6388245096602bc30387010b16177498480d2815f02bc35185f6819700542e9802906ea2afc03987d903d600ec4f38c1117ba2d0403f91e316de01f450c92c300320fe41c387b505fa219c2a586830372174205ac35b0e7901fe441857924ca197c37a403b802a2f7403c8abf0ba600a419387eb007e00545a0805900e604342258033070e01fc5b780ed0076024e04987810f1a1a4412080b480772efc3328ba50d32170c5319283019633ec140803b1432287c644899b240a26e429e845902e21ea47d340ed805201640398abf0ba60dd43ec8c1107760462065ca1b174a1a644218bbf2506199474482bc80ff005403c8ba5007e2d040148033070e1a6401a4079805200cc0cb8abf0ba600a4193803f002a2d04197805900e60dd41c3801917ba06f45e880cb0fb230441e683f9072a077c94485b70b62478c5b7807d127a01e4122857d09be181203ccb950eae1c245a08b6f00fa273c638893d07f2177c1978a63021a093c12c8951131603b403f87c300f103b62e485df021a03b40cc872d0a9503b64c788c122da236c076425996822dbc03e89cf18e224f453192bd04e2052c14780790f2e1f0c29c88c10906236c4c780ed22d9093e2e5814d12a5077e3168c110fb20c9c3fe87cd254a1acc21186c10c064e5c93291d515ce201c14240cb802a0dd42e98abf00e601640148197037a2f445ee8019070e2e541938b4114c600fc5df81df040e1d441ca8709139208440e980cb0472093c74489a51332113c3d5821d1c11093e02c8245002a2f745a08073143201f45b78ae92016059406980c4848b14dc3c94239882a1f0c11c8c0e819714f45038c770196105460640cb8a7a281c63b8e89065e1c24506898b1266271c33783e902d627242ef89a5116e0914856835301961732122c91b197203445b7840f1a89074e00c87091392) (ReplayFast.packedGroup 6 0x2345be810b17720bb468b8ce10c2a0e22085cbc7042e2f2c94d8b7d173e170c34c883910760b3c085860f171d042e5e58a5704b61ca4272877913b207e44818b532796101c54393b303f62a6a046c05b004e2f1c0468bb905da03ae7ca8e9b171d02360468217173d02360468eb3171d02360e08ac51609009e02d8027001e2f6a013c05b014e03ac41c883b0ed6061c0138111011a18e417c8398811b00643038b8d16ea3b94332920b0a223c3c5a54027830e20ec41c80eb00b6029c013831905ea00645c083e117460bfc2e18699234247045ab93b30e2a3cfa013c83b0c0e016c0e7818710721dac41d80eb00b6029c0138b89148e2dd470c85c30d320f8404693b307f2101c17783a31c81023638a8f69150e0bba013c019030e20ec30388390ea203ac02d80a70b72042c7d680271826281c5098c77114a11347b487c9053e1ec452a91af062e0064394808d21220b7c4f2408d8e520fe44eb84091d2a023421d8a5901aa03142b382a31882152a013c01901d6029c41c8751030e016c41d810b07c2181c7d6879d0f561ea438d8f690f92379c180829f140e25744978e8d08ba009c1a68355116a0cd408e8898853f00643948c771842113414f90a913ca14345a6429f8e520fe44eb84070812097c70e843b078a1e4c2b38ec70a71061e41c876b0ea220ec075805b053e04440c38307863218e41cc41878c0e0c9c7ca8b8d037e3b942b983a501ea48243da858709b2378c0c385d4853f20ec41c876b0ea20a7c18c81b705ea081a0dbc3a500f63dbc02681b7149203dc278854a853f181c08981cf04ca281c63b829f1712386432e90a8853f220c19389ad22fe11fc3da87d500c63b340f18df084cb0064441884f10a219841e6847f0426386210bc625039f1df476c87c91a3e436c6f1920d00aa45e42ff41bf8f3a06fa0b6c01919f231dc2e186991462327c8928e3d0875044e3be879d0f924652075c05b014e2f640b68b85107220ec3b58b9701d60064303877d00622e9c34c8613161a07e4026811316b609e45f484b101b600f403a416d97b2016c41c883b0ed62e5c0e08b0d0792184c0188ba681d736ac67183c880631df431885b91f5a26f4244803080d741e45cb405b814e073c5e58bc7179a2c8414f8467253620ec41c894300b60444671836a80b72f2c5be8ecf141a20e43a88a0718ee113450988a512ca33ec499883b0c0e32245e387290da616e47d6816d0b861a64777805b01d619a4539405b80b6085c183806b06aa117419a81d92372033a0b6c019173e1ccc1e840eb803220e45be8bcb14ae170c34c90a91dde4bdc075866b0ae2191c132816d08b903ae00c8a310f6a1a6471e8cff0b86113452b8999185623642b38575003e03aa233cbc7179620e43a8894308ce11ec5dc44679796220c23083b70cc246bc0318e0f064a281c7268c770f6a1f545188d2d18ce2e7a14fc019178e2f2c52b87290f3a20e43a889431f2a2e7c2e1869905da0edc2dc8b7d25360a7c233854f0a864104288429f9bce2df459082a9042e0ca414f905916d1119e00c86990b861c4c3d68e8d0cd6276c50392fb13c243c453941cf839e0cde7c28b2a839f029c2338f9110721d44254876d0ed6250c519848d0da616e431884751f5a2c5c1f08ecf107628345038a13138e24cc67d8c7712ca2294226849911e2249424d82dd039e01740ec8e99023a0cdc02183d089370aa410e90c5235e31bc06382ad0e49126600c8b17089a1ca446b89e10f923e5458d85c30d3228c48548ac5229e33fc71e87c507f22c542ba8e9501d717e405580ea839f0064492899d11620b7433581cf02da18742e186990c8d123658f847b8ae61ed441d8fc3022111d64418461076e19848d780631c1e0c945038e4d18ee1ed43ea8a311a5a319c58d446991064fa402a44678f3a119c41c84a912861f247ca883b08d204421c0c3811071119e41c879d0952250c7ca82ed076f220c3bd84610b723ec48d742798ef616e41db40a796762ff423d8b3b167e029c13c8b3110721dac59984671672338441d8af50c722a12233c3dd166a10745628af4883b18c42dc877d009a044c550851f096201d42c2803d1d4e238a13ccb3f167620e43b58b3303822bd441d8ac5075e0f7459a41b98aea10ea053cb3f08f611d45968b4516762d0c2468b3110721dac5998499014e2ce40dc8a1b143233ec6448467165e1df431885b91f5a1f247ca93eb166a170c34c8ac515ea0134550841d0a3e12d400f84b10bf2034c03a80db04f106e600c8b31165a2d140dc91dd19fd126659d876b166611d424690a508f61df45a2879d0e2a1f247ca8b3512b62b147108af515d24164026863510761074542854b0b723eb4618448d88f61df459d88390ed62ccc0e08af510762b1430383af166a26b44de8ed90913319c8bc87d488ff045433989ac877716c40f483ba88f72cec7c28b1088ef034c2ee447596762ff459d8b3f10721db47b48b1088e316e43bd92d088d71f24234c5b90ef64c2a230c77b0c6200dc966804f0faa1074726831f863e152a22fc019134e115c22dc01924f111661f3821d1b35115e00c89a5044226bc6fb444986ea005415b8684888b08545574441a10a2c2a218c8f524550a263ce87c9051110a644181eb1d3a2232092c12522fd108e441841f22fe26b4193839f1a62))) (q (q (ReplayFast.packedGroup 6 0x57484141c3801e034417688390ea2476408483270c4e077401783a50f1a49cc026813b8d22090409d4139886a4a3c62140d181a2003c19d8e3100662f3c622901316fd034600781671c620342092c7fd017d034609281c30272003c59e8bd516fe03444af883910761d4408486070b7208942af82530afa1bfc0e2923508064d9a129c55f0b72181c5bf82bb058e15fc2ec86ff26ce071491a42258032003c09281c317aa034441c81090ea22dfc4af8b3d07c2286422d883b127a1fac09c822506b6062c5aa9367065e0d62112c5b90c0e2f545d082bb0d320134163826d09e23c6c33f906681a300640078b3d16fe296c3698c8900fa113c767905316d61e743d48661044a27cc331816b0ffa0342112c00f167a2dfc644807d16d63b3c65a8a5b044a2e8441c81090e36062c6b58b54844b0064644844f1d9e1ea4746889d11aa32d41f0903d0b86268c19a88390e360d5456280ce824b38c40924207a512308c2db93ec83f700643d5885105721c82092c139001e20e409281b3021107e63128a550cfe07a41f68469228907be44181ee82171894213810a83df084c07691e2824b003c41c883b0212049415d41e383660c9c1cf88a3039e00fc104820f013650f462d41cf8c4a17f402a86232445070e00781ee8367220c1ff91eb22fd06c631889ad259a1ff20d6cae9272a10fa0c9c8830ffa206c40e85b1063d062e3129029252a4da42a541878032170c2e285c70abe224486f8a23190905fe1ff91af0cfa1ec4192817f07823e8c3fe417f8b72493c1ff40c3a7ba00dc06191af23e21ec4192850a8273003c40b402d8456023a013c6310ef616e423083b7235e0b4c16688230faa078c1b2400f801e00b401987db004e20e418c8e6f05d9029e1258d1d074625fa035c77f0f0a10e409c406998ce0e1c7e0402d804e003c4f388390ea200b418c92370fb6436c3c281390e8a1adc04a81b3099a0f4c283405b8d623812016c033001d009e0078839006612a2007c00f035a003c013805b00d201ac00780a702fe20e414b80ef16d201f40c38a19005903be2af80ee830f003c3f5883905ea0a5c0bf8a5700b601a4053872900fa20ec56e895f059e28340fc91a112662df40e783bc805b006414b855f0f3a1fb4430802d25ee1064776417f97fa003a0b8c7df084244a20abc24b02ae3b0c40782aa826340dc3a7406b801e01ac013c02717fa2ee42298b8f03b60bb2035c00f0fd601ac132412b96c6008c5a6410b80aa17f2082c039062204141a586f522523cec657854a820b00e482c817f0f2a01540c5829d0ac903ae76c90db00aa152c2ff9179054a49a2046cc2118ee103c641827e80d7003c318805b0efe01a45fe806b05ae00645be8a57001e1fac0538729173e1a6410391a116a62b243628407144224cc452825c80d7003c02d877f0c621fac16b81f880d3003c5fe8bca80b7003c013c4431071003e0138bdb001e009c19b8bcc804f009c053808d00b601a45e3806b177203ac5dc8b7d1da22e7a035cbcb253601ac5c7883b0efa181c307861b173e2c1423782fa80d70414085406980b601ac0348265177a076c1338ba280d301a4132402d8cc600b49a24069804e157c0468b8100b6029c39483dd174601a4077c6630f0901a600c8bd916da05c403e80691bb632944af89e3026210ea035c05b011a009c077806a81eb04ac40d40ef81de061c3be883b0c0e3b9407a8110830f3e5417640d584b21f241f980d104be2ba42d385d101aa146406240ef8efa157c07786630faa04140c3821714aa064c35341058abe198c3ea877d083a18c42dc81050afe152c124831d103e3da41128d33275903be3be933102163da43e489d7042e03bc341858b0afe4ecc129854a82171df420e86310b723da44eb81050d06162c2bf93b30a961e748fb41058abe0c6c37f406b811a01ac5e0810b0209055e0b181030b1a10cc0d881c282173e540ab406b804e016c035841d1f2a2ab4586405b8032023401380a70e52016c52b8bcb178e2df40858c131076283450986071266229441c87511286073c5a981fb02223e0c1b541fb8abe16e40fd41cf880e0972085c10b111209e2085c79d164211ac66d405b8216023401381cf05da3e5402d42798f3a1f243ca8793044e1dec8b886eb0fc9089e3ca89bb103a0bac19441cf839e0f7402d41cf814e0e040e788390eda250c58b8b1b044e0f84589883b080e44346fe42278abe1dec2dc863103f73eb409987c918da456c23585db04a2340c0a98a54839f1e743e4879508e2016a0c3c7c9005a091482c8ae9057a19d2099c77b0c6216e47d682790bba013c099822701a50236013808d030e2f1c0fd8bb901d62f1c0e781fb842e157c23f8b8f1d662e7a0c3c08d004e061c0fd82ed10720c1c41d41fb830e1df40fd8f951076181c77280f581ea3a9c32a41fb830e0bb2045c019081e3604652808b0671061e0c381fb07ba099618c883883f7061c0fcc839040e1d440db8318830f061c08982170032157c23f8883107638641328c112072281c1fc8c9a830f157c5ec847f00d50236013808d178e061c41c89431f2a073e5dc8267173d061e590855f08c2290a046c10b011a061c41d88390eda250c58f8ce30c322bca0c3c2ed011b009c046810b895220e2046c55f08c2016e4a18838804f029c02d8027179a) (ReplayFast.packedGroup 6 0xd6c0a8817d134a26c42294467936a286c1f0835b02a22694229c1a10dc503063d487ab00fa030450c80d107c2419450489a50f860902080c03d179204045e88bdf177e2d045ee8f9508a605bc332868908ce39849028a0d140e286422c89c7172a2f443e487eb17ba298c0e181a5105a1c84237821b02d62c9c3a98a5515e106964b28a73034a074a237c9c721b21c8438f88b5042a1284537828d0571119e5df8bdd0cca1f247ca8bc90f3a06fc574905904be1e4c5938521043611841e683bd0a2a20c45038965038d118691585090e9e3b0c916920d0dea17a2229c03d179204045e88bdf16822f745b7807d127a15bc3be922918da08e65ac822b1b0106fe193877d037d006600c823880e70064039424f8032093a227c019139102f600c80bc82f300640bc4275803209d20d3c019034d012600c8048816b006405a444d8032131a220c01909d110ee00c8cea828f00640a3443980323a32037c01900dd04de00c813685e30064178441d803216fa20ac0190ad1101e00c868a846300641184403803228fa1ffc01909150ac600c82b08007006400143f380321fca1f0c01919210f4e00c8c988467006411943d1803231921e0c0191d0d0ef600c8ce4873300644f143898032269a11ac01904690e1e00c8aa2870300647a9436b80323eda1b2c0191bfd0d6e00c8e3c86b300646f4434b803228aa1a2c01926390cee00c8dc08673006495e4337803224c218fc01922a10c7600c906a8637006489f4317803229c2183c01920fd06ae00c81aa834300640d042ff80323d1217cc01921690bd600c848485df006422742eb8032150216bc01918250b4e00c8fca859f00646fd42cd8032329215ec01911fd0aee00c898c857300644c542ab803220ca152c01912450a7e00c89a2852f0064744427d803238ea13cc0191af109de00c8cce84db00646734265803233fa12bc01910bd090600c886083a7006432341c7803219120e1c01910c5062e00c864883030064427414580322142080c01917be1c243f585df08962efc5a08bdd023a0eb40b78689020248147308573136628645068a0714261f043e18863138e1164390871f042a062c0a28180831700645ee8e61140e2594531853f094613f432685cb034a2aba0c0c01917ba298c45a899914de26947448252820300645df8bdf0d120eb438487eb0bbe112c5ee8a630f5204045068a071422284c6c88c7713721fcc172886302fa05160a288bd154e26740e980190d122f7433285bf1a921b8c0e88620828b00645ee83e90cca071c0a28e8903022d64066844082fb00643448c7710c625943d487ab0cca01840688983134a3a240d282650d15040600c8bdd0f521eac3ce8bbf0cca0eb45ef87290fd6298c29e885301a20f3403681d316b2107c842922b1cb20f0c72982a325c6095c1b9923102021ff4264854a80db006444e88eb116a1a24384806d1366273c50c87f305ca218c0a88d9f134901b600c896b0e1227140368f771346129c6e48a6e80db266c65a89c500da0d141a1897321f905be12e815d0dea156c120411d80321c245a08bdd14c62dbc198807d07ae273c50c87f305ca41944608085134a234c49080ff023a21444df8cdd141a281c65c898b129a4a040b78a6c823b00641eb83310f56034429e866f140e37a4672894d02de17b207fc01917ba2d045b783d714c603040688851137e337450680c9043a271c01540d18f5631fa060c01907ae0cc433780cd1bd100f600780d1178a00f46008bc6807b00cc00c80d101822e7c13681c3179a003c5e280ff132a286441c827d10764bcc30382cf0b722a8402682c7096a02542c3858105e61a642e18ac90bf2234406d803c81ff0344060826d16fa070c5e58bcd001e2f1459d8c891d9e1e7441c827d10761d449798607059e16e420a40c18032177c0688bcb04da4a6c5be81c30da62f340078bc51676295c060895f143220e441d889308b64bcc07f817d09ea267430e811d03162d4c20388690e62218208ecb7d1796295c5b492f706622a5c08e923482fb00642ef86d30abe15f435285d102ba4bda060c0d104da2df40e18bcd0fd6003c5e28b3b1796295c6448cb500fa14447678b690a9e20e4979818b16a603046b5817d194109b60e180d1001e2f1441c91d925e608968bf91eb036107760fc862520521ff457481dc840f220c10341dd910605fc0fc8625205210fc0c980bf0f0d011e0ae825d008e02920e1c0d117962f343f5800f178a2cec52b8bb903862df494d81dd0d12199424b800720a620e40888c8923b2089497941dd81a22f2c0e1929b16fa003c5e28b3b04ee2df45dc8bcd178a20e48ec92f303ba089600c8b7d17722f2c50c883b06d646c45a993471591077600c8bcb191201f42888b690cc229441128b5283870bb4068800f178a20e43a891d925e604ec1b5883a8277189c193804d074a1e3409492730275059e11f815d2769034600780d11c622ff40198bce825f0cbc38488b5117229bc4908215025d034600781670032034400781c31c622f4c5dd8b3d17aa2dfc17683e110724764084826d143207748d88b5526ce41dc67f426d80322f4c1f08c8900fa14445b586610cca29441128b5484cf421458742658032172433285270c9109760ae8ff3047f16ec3d7823e84a70064332868a848314d418a42258736)) (q (ReplayFast.packedGroup 6 0xb9445e8925061e0b7484881d507f22fcc8e38b0a80531fac5c18bdf17ba298c3d587a9004a1a0c344823f02ba174418a86610b4e14d48298075141a284c7998d91114a0fe49fd82e507fa0ad2012c7a90f561e741e083e110ca095c03781cd134a1ed445880dd01e2284c2c788a52541003601e8bdf16822f245ee800d158601b40128bd7253e12a418c879f005a2dbc0118b59065e4a7c0118b5917ba2f245eb879f174a2b0c5ef8bbf009203fc12c8029143232240a28e0f079a19841598e970d92203c29a8c590cad00a60e18257068a0fe401440ff97ba2f245eb879f0cca10b2014c7b514b200a412c878f1e76195a06ec2ef26f614f44cc402d97ba0f5c01a93b311522d62012c06d007a00345d28ac317be2efc5a08bdd02e22f245e880ff16de1d6459387570e121d445d28ac317be2efc5ee8a6302021eac3d4871b005a286c50c8a1f126624fc644899b137214f444e802511aa03745ac832f053e0d442e18a6d2516097206eca63116223945b78b950fd62e945618bbf17ba04a40b38b0b151a19942298121029e10ea016c44b03860fe4016825d0a7a0fa433785c3140e03741de40ff8eb22c9c3ab8b950ea22e945618bdf177e2f74531833100fa11d44ca8a1916b20f840e1835b04ae04a4150872f16162a3450685f7069624cc071821518bd01b601e800d16822f24036929f01fe2f745eb879f110a2e94561844b17be2efc5318163141a283c5038a11138e24cc49f8cfb08b2377463b89b903860d6c12b8403068a0fe43da819916b20cbc0bc827d12d2068410d87691f2e1c841a883e9105a28a44cc89dd019202ac25282c504b225cc27e41a1880609f4460890d117a2494197821f0f3e0ac436d87fb06c616744ee80e501ce19bc0008a29112a171418d419997ae2f740118b2714b21da419583cd08f211f491583a11ca5058e5ee8bd7043e1e7c2258a6305de4dec29e81451c1e3984458899900c20f34330890912da066450d8a19143a271c49f8cfb1bba058c5ac832f02ca086c7cb82310e42390c1ff882d0e1a110430480e90be5059649381650fee39a418641658f7e088436d841706bd058e20f922b1cb20f0c0b1809d02ca0a8c40781a1065906665ee8bd70f3e39847078661028a0f341778a6326f614f44cc83ad089605e40e1835b04ae100c1a28b5907f22a9c3da922b033244a40b282b30343152c54e8efc81ff2f5c5d28ac317be2efc5a08bdd16de4a3403e8035132a28645ac9065205a095c201824b073e269446087b50e9e0adc07f88db096a4a0c7ee406d807a00345d28ac317be2efc5e48bdd00da05c6394813b16de020e0b887eb0106281c63b81c307f209740bec6650b8606920b8cbdd0f3a0a243e486650b86097c3c98521038e266c4c88a191422070c63a851482772f7c5a08bdd006a15bc9148b5880db2d045ee8bd10e1204740368101875a112c0418a0718ee070c1fc825d0cca170c18d80dd865e101a041ce0f1cc21984023406d875a1c242258bdd14c601b45038c7703860fe4016825d0cde170c203832f054901b65ee87a90f560eb43848a630a7a22c448c806d16b20cbc00c82930106286c50c82b9151e0854102408387c209f445e406d8a7a03443d487ab075a1fac20f802d143633ec0b38665218601b428a402d8f521eac45883ad0fd6112c1f0835b117a068412e805702f9003601e800d253e00b425481db063100b601e8bc9001a4a7c5a080dd17ba2f7c5eb879f164e086c66e83e907ce0f345df802d16de22145318083141a283c50389c7127e377463b8f9702022d642758297144a115c3da899900d212945ca4101883e421491583c31ca60cac23e408382e2020a06ecbc9177e4a7c0168b6f17ae008c5ac832f04b62f743cf844b17be2efc0ed8b950092020c5068a0f140e24fc22c8ddd18ee06ac6b48d6709d61ef447082b08107383c73086610735012612487df08420a8c82f402d97ba2f5c98c807d1502283449e8a19164e271c4018bdf17ba087c3cf8b5920ca40b4045400d807a2f24080800d17a22f7c3a88049005a2dbc3a887c91a3e05bc68683cf201e1bd400f8b27064e436c139826f241900b601e8b4117922f7403e893d15ba28344998c5f14c2083c593922916b236047ca802c80932f247ca83cf037e2c9a006c75117be2efc39487570eb22e54593813b16161d645938757172a1c243a88b4117ba298c041800d075a05bc3448e610ae6481450687c10f861cc449e8a191266070c1fc815116b20cbc0d583631182269406e804912360854466834d055e0a4a0a8c471034616bc1fb400d96161d6459383270eae2e543848b4117ba298c5b789bf066201f456e80c9143228341f0906512660ae462f820f042a11d45ac839f007e091c00686890b920d6c557400d8bbe003432a848302a111d603e893d01e61cc46c04151834643dc8f840c197ba01f450c827f006a0fe40d18b5881071d6459387570fd6112c5ee8a630e3603045b7816f01062834503893318ee42dc0be40838d122f743328a6301822dbc3d487ab0e121fac225853d0a2a03441e68467127e05f450c8a1f137205442b3808308e22d64197812f057111c6845842726c9054653187eb17ba1994344845302a226946a486e3038a045c3ba865916b1114e04081cb02a21b8a0bec0d10d1219943d487ab07c2) (ReplayFast.packedGroup 6 0x3cdc5068a07042a0ae44a680818b9209d2034cbc917a21c245ee879f17ae1ea43d5844b14c6213433580d1116201a45b781dd16b20cbc00c8379164e07bc5858077025e18f449e8a1904da03844d2407785560af414f894513a601be50c80e107e622f2034c70900fa273c50c83f305ca28244d280298d3e09fa006c8830c4a157c2be816f0e02174464e85fe8007001c4f3803d177e2f245ee800d17ae382c5068a0719f62594001875109520c6476e8be71e720b542908bc30fb6222c50b80690f35000e01e8bbf1792001c4f38bdd001a2f5c7058a0d0f3e2d0422c800317064e0c1b28d9b164e08544458bdd17ae1e7c4f3802917a21b3c664806b07e900a65c18bbf13ce2f747058a111372281c4b2894d141e37745068d91138e1e7c3328a630e120cec706856b004a2dbc0148ac3174a0b544cb806d8a7e121c4be89728053325421b904b0fc61aea001c03d17922d04003800d17ae000c5e88bdd0f3e2efc4f38e0b141a116450889b9140e259467d89c70cca298c3ed802915862e9416a83f5132e148450b879b14ea14ec034821b0ed2390c1f48ae280d32e9440987db13ce2efc59382851a9a1dfc3c280a116b213346f1842f054e2f8c2f48b0b009a01da014cbd110261f6c2258bdd17922f5c3cf89e71c16283422c893f10b21a345ac832f00d22e540148a810ed22dbc1e683850a5500a67058a0f1bba1e7c6b38d6905be167c50889b9140e2594506893f138e19941868925125624244aa89e111ee1b6c3e3835f0102165c2b684150836185c0c586e30292075a001cbdd177e279c7058a0d138e328c10a8d91141e37743cf856b1a02383416d87090896281c4b2866514c6000c0148ba505aa170c21d8973090e0ae405c8cac8053279c5ee86650f3e382c50689c7141e3774503896508961c2416d8ca31c1a34046c8856b00062e54593821508b228444dc894d127e298c56d924d00520fa41eb83430a9a2dbc18d87b508e2172c2e48a6f10f62d6455788b50d0606747d4402993ce2f74531802500522dba001c59f04c21284001402993ce2f7456d847116b20cbc18d85cb0b924ca457c8aae804b0cc418d8a6f136e247419b400d8066001e01e8bc9001a2e0c5a08bdd000e2f5c2a98a0718ee0e04593929f17be00943a8831903b62b0c132825716b21ed4669402597062f7c5df8bdd27062d045eb8553142622941358a111372281c63b8381164e087c0128ac304ca22fc0e1825716b22dbc1fc87b51b46390437b874f06e60e8c96c90831e660f1447181770d3a0aca012cbdd17be1e7c2a98a0d140e31dc1c48bbf142622941358a111372283c6ee89c707022c9c10f8a630bbe01b45b781db172a35a43de88c1121a1b6c4348b59241605dc0ab400780520034444803d17ba4e0c5c18bdf177e2d045e4800700de2864644807d028a14445b7879d0cca009406a406f807a2f245ef800d111200a4003875117ba2e0c5df8b4100de2b0c5d28265117e095c5ac8b6f0f6a02dc16b8a0704ae1ed40e183f90e521fac1a2915b02fa0292037cb8317be2d04394875117ba298c63683cf0456368c4348b58804b1e747ca8092800f1fac5ee938317062efc5a08a6317a21d640038a1b143228844998c89114a0bbc9bd853d028a037444e871b124e23541a6835505ba0cd4789400797a21d6459387090fd62f749c18b83177e2d0453183e1078201bc5618ba504ca22fc0e1835b04ae00945ac8b6f07f21ed439782d71d2a02fc5068a0719f6259405286650b8610ec00382b90bf202e43068228814b08fc0ae8beb1e660f1403a81950566029429b853506d101be5c18bbf17a20f843ac87570e121d445ee9383168203c45a08bbf1706177c0368b6f164e1fac03786830d1208fc0ae85d10b4e295403a8f3306460fe440e87b5048101be5a08bdd17060b5c50988a5142226e450689c7177e177c0368b6f172a189c1e08b27270609940e1835b00de2d641fc892523622c2c96f81d505ba017c10e841d0e4a16a437140f18bbe01b45b78bdd14c61c6c01286830d1208fc0ae85d1062a19842d38535077a01d41978f3327f62d62014c00d111200f45ee938317062f7c5df8b411792298c0148ac3174a03c45e880f51432322403e81450a222dbc3ce866501ab035404940f597a22e94561888917062f7c5df8bdd1ada09dc45f87b507f22fcc5b780b706ca0b5c5938da3141a39043a4837319f60e8c25a80db151a17da05bc79d016d03c638480f1143628645108d91191222949ff80dd04d6269420487c3148a46aa078c7090fd60f841e0826506b6009403788c106ca0b5c66e8925141a284c10e8215061e36444528bef08ba130453281cd051a171c336831a80530034444803d17be2efc5a0802901e2286407a40f197922f7403e80f081eb00f45df800d111200a42ef8b8317be2d045e4806d01e32dbc5c18bdd14c63e54049879d06ca2c9c3be8f6918da2d64115886881271f2482c879301ea45c41a4406d87822f74531833100fa376c20088bf127a257c2bb901b152e164405689d4805300f45ef8bc917a204745ee938317062f7c5a08a630052286c50c8a21126624fc64488a505de4dec29e8511113a198433288d5073605748418b5917e617c4764809280531fac5c18bdf17ba0f841e0802906ca0b5c66e8b27141a284c10e8d91114a)))) (q (q (ReplayFast.packedGroup 6 0x29dc06f80c9126e0d42046cfb50579022e2e186990f3e20bc14687211386271463b8cf912ca27ac20190a906b6115c127831e81032f745e48bd70f3e101410f844b14c6096c0118b59065e10b4334866b1332242c0378a1b143a271c49f8ddd02c901be518827d044101a663b8cf908064052028c55f0cc618ec40784f70a95007e01e8bdd17922d045ef8001001a2f5c3cf8405043e4a7c5d2800314c62dbc9468331263201f41eb8123141a281c49e8a1919ba271c4a68403205a085400f8b59006e170c85482b9144628a448d8047829a0cda01bc55f0c761f4200fc1ab0115003601e8ba50896000c5a08bc917ba1fac441800d0e521f2400f8699006e011c5b793eb235e013c59380271db6086c5ca8cdd079a01445ac80690cd21294697818080d3170c1b5832f17ba086c66e83e9080a298c4cc88b1124e29dc07380691386244c4978f97204a0d4424e8045018e080c58540698b861a6463b8cf914620d6c13e81b90bf101465ca872911061fac5d2841f019648ac5858e191b7a01140b683731226346a027c7c911060c9c3be935b10460eec52a404796822f741eb803527662d6402883ee806f1f244418ba517922f74531879d02260edc5938edb043601a45b7905915d21e4c6119037060241f43e4872911061fac3a780cb04563864134816d1225007e001803d16822f245ee83d5004a2dbc03e83d7127a007c66e820f04362c9c3be92290472023a00fc7c917922f743ce81130f2a2c9c1478a6100a224bc4a68270801b000c441803d174a2d045e48bdd17a21c24006801f16de009434c85c3006e19a40c08501141a14fc94e4037807a2e940018bc91682220c5e8800d003e2dbc01285c317ba1014384844b14c600dc593821b1a020dac66e89c307d231dc62e8cf9054a22d485482f905ca0a3455384c1063d00de01e8ba500062f245a0888317a2003400f8b6f004a1a645ee840514c607bc193804f161629540b581e907da01bc240839f16b100962af8046803f2f74202870914c60cc403e83d715ba273c50c8cdd141a281c9ff82e5042a271c15c894d030e1c7c2e285c7172a129444a891d02860cda006c03d17922f4438487eb174a112c0018b4117ba1e743d587a9001a1a642e1801f004a013c593821b006e0aec14f8235077a26445ac83cd0d02074a01bcb2704362e942e1869917ba298c1978333066a2d6420f8081006e0a3445a83e908722834503893321c225941c38d7c8103220c8d7832507d61c42027c03d174a170c5e48709000607bc193917f161638645ca89d105e21ed45ac841f040d00965d285c30d322f743d487ab0f3a2f44384844b14c61984426866b01a222d44858025164e086c1bc8b59006e0a346e282aa806f2c9c5e88883174a298c24184c1006e2e5476d90ad0196270c5858e19045d00de441863121be16e408a92cd006e3bc40f487fd009e005c4fd4025875a2e942e186990e12298c12d81ef22fe2c2c70c8b9500de1b1c25f89d105ce07fc13c401f8b861a643848b4117ba298c5b7809306623adc335895b0f822822006c03d17ba2f243d487ab0e12000c3698b410abe011c5b7833100fa273c50c93ff05ca007c593821b14c2014479b892f04fe003415285eb0e71007e01e8bc917ba2d04001855f008e2dbc03e89cf14320b9438493ff12ee0f5c19887a90f561e74369832722fe2e5485984bf0f6a1ce412292890b1e16dc259800d1e6e0d6438e80c709e6181c2ee400d97ba2d045b783d70662298c4f98e8302e624bc4a682a525020ce42e285c703fa104c55740018006189401e8bdf16822f245ee8a63000210140068bd7253e00e400f8025075a1bd40248b27043633741e68e5900ee2d64197823101020fa40c08a0d141e281c4e38933127e377463b89650e423e5c1a881ab105a115c47389990a7e0c72040c077075a007c31286690cd622e445888b512420a4c0408a7701563b641f8874122520952040c32f04361c841b589cb14de08b446540778c4a40a421f880f2251012601c8625009203ac02a877f0bfa1cfc082402597ae2f7c5a08bdd16de4a3498c8803140e02345ac401f807218942af857d05e60f7417d85d10a5e3f442de85dd27720462006c0010006189401e8b411792220c006802516de07e403b8039042e1f2400f4077979200945b78bdd080a2f440ee870916b20cbc00c807703020c6c5068a070b9617244e3893f1b2231dc39081ab07e6111203bcb6f17ba298c33086690cd601dc0378b0a804b2f7453183d7004a33745e8821b042e2c9a03bc88301da40e48f18468804b1c24198807d07ae2b744e78a1919ba283450383f305ca087410a89c7057225340129109010100060018625007a2d045e48bdd14c61e743cf8bd7110600340008039042e1f24593806916de007e82c801f04be4fac02a8c2308c246bc236870080d3086c03e8f3700a2245450c866b04fe090416680d10d3e3ebc4d24001800600f45ee8bc90f3e2f5c00687a90f561e745a08a6317a21c24034809303ba2d64197801900ee28345038933127e364415c8c7707e6172c2e481ab117a2abc4588215216e000203bc1dd16b2220c0bf83ad17a22f245ee8a63087214541e6846900de2c2c0f79039248e1e1c192866680df22c400c832f0e1201dc097893d139e01ba049cb4117ba298c5b792d70662) (q (ReplayFast.packedGroup 6 0x2c2c04a82d7276628345038a130812102c4e3893319f60bd463b88a509ea126c8e2892514ca0b742fc81171cf900fe3188422803316e43f58bdd14c601f41eb8a1901022e0c44189ad22fe0e7c3da825704821a0c1fc83e50df9000601e8bdf16822f245ee800117064e0c00c8bd7253e221c3cf8553080a28345078a071426271c499893f1bba31dc452845f007e2d645f985f1015a48d40ba802a807f00f45e48b4100062e0c5ee938317ae1e7c66e82150aa628344e38933140e31dc50988a5141e377422f809d080a246c01f8b6f041e0e045938243012601dc04b8ba4813b298c319863116162e548e285ee812f19842af91af25f61a642e18501053a1ed47f84093807a000c5ee8b4117062f5c5e4879f080a4e0c66e82150aa6281c63b8a13114a283c6ee845f123600fc5b7820f07022c9c1218077174a087c6d18a0d1266271c5318093161647144488a29072a12840558b950d3203ba049d1a10746056c04993510a96135c90d4077859201da01fc38908020a448c64019800200f45c18bdf16822f2400c803f16b20ff4593877d00e3298c5ee91db10d100fe00c8729007a298c5ee8bc916822f7c0008b8327061fac0408b6f000600fc5d28071164e086c1b2879d0f9201543c993eb04be11ac81b8fd1235e2e543a7822b012e1774303863302da2c2c4898de0812f031c5f58d7d07f221d2038cf69003100fe312803900e240a49fd86770a963a9c1d54019807a00045c18bdf16822f245ee8a6317a21c2400c8ba5007e2d645f9832f06ee29ec2e2893f1b224ffc549403f807a2f7c0008a6317ba2f245a08b8327061fac0408019174a2f443848b6f0006015434c85c3007e02dc04e8b2704360d9411983e30f52025c33580d1116a0f6c4698a1b144224cc6c882b9114a35f49ff8335019e11944d2409d807a2e940018a6317ba2f245a08b8327061fac0408b6f00aa170c34c835717a21c2412d80a1013902de5b78bdf17ba19848d7851519261ec414e8a0d140e1ed43e087c30f2e0ae463b89650a420cd418b81c2813b096c01e8ba50006298c5ee8bc916822e0c9c187eb01022dbc02a85c30d320d5c5e88709016e2c2c0558095172a386425f82cf13a209e436383d1013902ae16b93b3141a0fe44e392df055a1c7a04ac5b900aa1e7405580950866310496f85dd095a12c429c90f302be0312055c7810b721e748fb87ab04b61fac3fe854b01561e4c0b5858301a21bfc49383db038a3d8c16e40b7800600f45318bdd17922d045c193830fd602045b7805517a21c240478b9501661e7452a82d7080a05ac2378a0c816702cc21980f703c248cc5f581bb04be202437f40b38ffa04942a5879301563f4497a40aba7d614b2047c5b90f02013416384f11e36419a01fc03d00322e940018a6317ba2f245a08bdf00022e0c9c187eb01022dbc02a85c30d322f4438486d301162c9c10d836507c61ea404b8661011e18cc318803e812f14541de8a0d140e0ccc19a893321c225941c38354811f00f45e4800116822f745c1800314c62f7c9c187eb01022dbc5e887090032022c59383650f3a0154369808f007e16e486f89cd0e0e060c0da90830ffa1f92047c055011e1e1c04987fd044d023e2dc90df0e0e07843fe85d71042025c2c181f30651022e5d280550b862f7c34c835717a22f749c18b831682096c047808b0143181c319863105a62c2c5ca83d1097e27443638279013b1f0c168408f8cc246bc64987b127cd022e12d8ba500aa170c34c835717a22f749c18b831682022c585808f172a386425f82cf13a20f44363827901220ba4168408f8b721e0486f89cd0e0e060c0c681b5078a1ff41fc881b0f3a4eca045c08b012604940474093886603dc0f092330e0206ec5f5408f8ffa152c2d887070dfa079c2c18c3a811716e455090df0b0e0b1a02ac55f0cc6057431d82c2803300f45e88a6317ba2f245a08bdf00022e0c9c187eb01022dbc0018625003240a402a8b2706ca1e743fe81ac80ab298c5ee8bc90fd602045b780438c4a40a43fe812500aa4ab42a585fd0b02316200ccb8317be2f745318b5917e60ff4197801910d2010c1bb8a7b153608dc059893f043a355c06d808b0b9229bc4478929061e42444af8c89028a10e43d488b08117189417d4081866201f4200895f143209fc84882411536116c55482df0436087465e404f809e2dba00fc03d17ba2d0403e893d202e2c2c00181c1003d00c601e8bdd168201f449e80030c4a1df4914803116b23d7c6c080db045617fc0478055241e34d49d640458216107c23884d5034500fe5d28b95097e170c34c821b0e122f745318b0b1c3201144e8822f04f217d409087c1138625d419990b7140a43640c7401f865e1df41938bdd00fa103c49e835f06c230dc11580db1616023c31980ed13fa47548fa400d864e0e7c8f891d3007e0dc423c83bf020e4722000c03d00022e945ef800316822f245ee8a63001a2f5c94f879f080a007c02885c301022c9c10d8cdd07d2022c5ac832f04620dac216870d0e1619a44cc88b100c201bc53b896d1436039c4e38933127e390c1a883610882105c270408b97ba2f245eb879f01022c9c10d8cdd079a0eb4531841f24560f0c0a0829d065602748138b0b011614ec53a807502aa203a045c79f19ba0fa42e18405133222c445a808b011a) (ReplayFast.packedGroup 6 0xe3c1128b26802701145e88025174a006400a80111682004c80e8b2700622e5425f8bc90eae1c243198bdd27062e0c5ef835700962dbc04580550b861a6405b82cf01661e74767844d276628344e7840908160bd45778cd880971c243198401066201f44fa895b139e1a0c35186a10abe0bcc5f78fd10a6e07d423b4013802207ac0098019002a0dd4319804b1db61e1c3b2813f027a064a022c04f004a011459a8af50c26464a027c019009e3cb40228025166a004400a919103be00c631980310f0213c433f808e809f011459e80190022009459a80151daa2ccc025c88301850116008802500320e4c34281bd00262c1c0228b0e800b107c002404580320e4c34281bd00262bfc4418015160a1c243aa804b008a137434186990abe437a025c393161a0dd44418685064e0efc170844d083e1e743fe8206808b286426e87cf04ad004e441832700320054608821303d647c42d8863313f21c1c0319288802300940258bdf177e2e94561801316162a345a0801907162e0c1c78b2717a2298c5ee801517921c240228757097e33d416787c30022322403e80dd16de26940b381cb00ad00464ca89cf143217dc66c81c301b608ac1fc8010808b2f241c58b8314c62f740278709066201f41eb834b136628640e1826d14460a844b48a0d0a8a271c49982b90b8e224410a872506a603340684013821a00940258ac3174a2efc5e88bdf1682298c5ee8019002a2f243848045172a4a0c3ab84bf0422113c67a87b50f8601dc040901d17064e0c593801313ea04dc5b780bf0122286c50c89c7126633ec6c88c8903f6351c66c889d116220c42e38a8f03ee23540cd4091803200540e1834507f20292040c4bf177e2f7c5ee8019002a0d5c225839d04b615bc5b7816700ae067c0484077928e252445e80dd141a281c67d8c770bee06a40e1404597922b0c5d28bbf17be2d045318bdd003200542728635008a40745c18b2702c208344fa8b6f00ee286464485110cc2199415940778e12006400a87eb078221940e1826d068a269446083f908a2029406e86650b8628345038a11057225944dc828d038e1b8c292841c808b13945e48bbf17be2d045318bdd00320054022856f009f2dbc225870906ae1fac0b381010cca170c12987a90f56281c29e80dd0a2a119c19f82b8809700940258b3d15822cea025c0190d0a0e4c012811102f600540258045098a2c1a025c111021220da022c7810251009600c8015004a013c5a0830917a22f2400c801506ea10a45a08b0b071e2c9c0d98b950eae2f7400c8375002a10a402283b300fa273c0d9804b00ed013e0128019009e020459e801906ea0054214838d167606cc10c8d6481030064012804f002a0dd4214838d036600641ba8015009e10a4025838d008a0b844e783b307262c1c5828755161a01de4418327077e1ff40e784b50412336411581e30506312c04d8a0f26b21e5a027c313002900fe00a8685114606f2012c04f177e2f445ef8b4117ba006400a837517921c2403b8b0b071e0e2c5938b83004a1a240498081172a3b943ab844f0422025c238803f0129025e3448bdd0cca2c2c5a08a6307664b5c7e7833107ae3ecc50684110826074408d8933117a22c410e835281031e04038862707ee31842fe85af0101024e0d180c1081900965a0801916160e2c5c1838f164e2efc5318bdd0bbe00541ab8093172a025c5b7841f08e200940d1855b0a62478c2dd832c812f1c243ab844f066201f41eb89cf14320b9483289a5116e246c06e8a0d140e24cc15c894d1fb22fbc25e80c901760d4c10e8336812701c431385fd084e195203bc3751ef636842c3807722ce175203bcf7b1b42161c32a8077203a0a64593407781f6421404c8b6e80e3132c26791f10345013e027807700e20064027838d02f600541ba8393160a2c1c049803f083e11c40d180958ffa14cc61d83ed0049024e1c98b0d16062c3c1c6817b002a0ecc7e783f91aca068c3038ee5099612b40f88c610bfa020608185d480e3013c038807796762ce459e896315e901c6027801902f60e4c5828b0f16062c1c0388ee5098901c600c838d0bbe0054272878100e2107c0a840718eaa1c241c98a2f161a4eec00a835707660b8419889cf143201941f090651182269445b897101ba283415c8fd9091e2fba027c01902f600541ba92f0808703a424888c0807f040c04f4035a106152c2c581e101ee0722018c5b9072d009620f9085086100660198018803f0cbc3cf931900fa02c40798035081e283449e8a1905c61ef46799017034d006600c87eb00021d4401e8bdf00062d045e48bdd14c6007c5c1938301022dbc0128f69164e1dbc5ca85b90c623eb43e48c6d22b64fac23582511a0646bc52a81330bb6054a012cbdf170601c45ac401f800600f45e48025009e00f49148b590006220c00f8031174900964418b27004e1dbc5ca4019807a2f440008bdf16822f245ee8a6300322d64197802517062fcc4348a9b0e621c6c1208d0505ad009601e8bdd16822f7c0008bd100322d6423a8b6f065e000c5e48757172a1d64593870922fe1e745ee8025036606c433081468033000c01e800117922f443ab8b950c621d64593875117be2d0400c8b6f007e2f749c18b8316822f7c593863100322dbc5e887090fd6298c0218055174a170c34c80b7011e))) (q (q (ReplayFast.packedGroup 6 0x46bc1a981af0e4d00c648d89c707ae11bc015870d008d00a62098028805f0c645d18e7f1725009e19e8b34803b002c1ba8015002f0024006801180720ed2007c1f704790036004800d002a003a006c00d041600240518685001d00360028017167e004400a8375001a044400488370ea21dcc268401b8726001433d8b09206a2bf200bc011002a0024342800d022220dc3a891e680230bb4006c00d0ade002c00a868526e60e32006c0090016200c00a400b801e0026002800917b22f4c5a1800b161a0e4c600400b800a00245ec8b4300161a14013400b800a00245ec8b43001a00f401f8ba7002200240028bd9001a2d0c01e803f174e002c00a9153122e2f8400b8bcb074a2f4c3ad8a671aca006c4e78a19030a179412b401b89ca1c2400a89c5053e0d0439087a1003604b42608650801700240058b70802340d45cb400b8012002c5d383a5001a07ac01e8015003a22046a192230642004200ecbd317961c245a18331000a2f643ad891717c2005c05e88371c2e17944e78a00802f2f2c5e98d650bc617845008d9304ad002e006800500122f645e988a3002a3002004c00d007a005400b800922a62f52004c017001a00f400a8b3d0d0a0e4c58388a317420dd40058bc50f3e002400d801d206a2e4200ec41f0c66228c5d081eb1ede0134614807b180a00bc6448145079a3964915801d01a500260058017178a1e7c006803d167a0e4c5838633000a2f9c00a868511462e840f583910da6112c5b58c1b066201f498c89eb1432283450388371cfe100c8168019138e24cc4a68383117a021446089a51ede30a44928985124225c406d80c706a6087410a82b10ff61fdc2d0805d066e32e401580bb04e2002442e8068802f005c010800522d1005e005803d002a00341c98035008a005c01891531752170c5e6875b0e121e7c05a8a0d028a0cfc1a3808c806300c4133401780161d6c01e8685072600d4022804b043e1edc00a841f001a1b4c00293991356295c51886990b864f4c50d8a19143a41ec67d8c891bba3dbc02682ff0872036c2fc84b50986005c11191e30602409a025c03d002a107c006847103461abc26a8de50bf90116006800b007a0054022804b006a1a14002804f0b861ad45b980fd179a1c243cf82a50bcd013e3428a3d0cf622040f5807880971a14451839321622c3a022c03d0016003410f885907260e4400a8357000a2c1401f8044806b00f400a80350d0a0dd4006801b8abe4d4400d403593ce00f41c9839100161d6c00a8357001a00d45b980fd14d62c3c03e89cf106e012c5d48c470e121e7c56e8a0d141e271c15c82db1946178c2e285c7042a0dfc66c404b8afa408a01ac9e7007a0e44005801506ae001401a80458f6e1d6c8d98a3d00fa273c50c883704ae3f8c00c84030bca1cec39a820115dd00d63428015001a00142be90230516181c17e807104120bca018c42518d5009e5348c011645006e331863b0a95002e002800b2301004635b9246801700145e78b3f0022003401e801522a60014006803d002a2cfc1c98b09007e2e8c3078b9300f607ac3038c29180a3dbc0268bcf178e1c2441a8a5f17b6002c2e180271fea107c017829f0682006a017c5c30d32036c4ca8a190bf20d1425a8473002e00749da401b938a4e9c096848300364f42013c5c30d321c241988eb712b60ae43e08a23141a2b7421c80d0801700140068b3f007a0e4c58481eb002a181c01f8ba30c1e2e4c61480c700f63014026883506fa002c01e8015083e181c0028b3f07262c24006803f1746183c5c9855f180a18ec97e8034801700145ed8b93179e2f1c3848b3f001a4e9460e833100fa273c50c93ff00ca0064460896b004e002c10a8353126a312c39088fb0e45009e2af825b179e2fbc25a80170c76118c03a40198d46104c13f400d800a003400c8bd30792009a00cc00d003203640174019801a00c41058045088e00641c6869710710116018820b001a00140178393160e01145468678808b10ac006800503460a2c3038ee5006701c40448f1c805f00c4017820a806300340028031167a0ebc9694019871a0062018c0051b0e00340178393273100be017800d1802111a017c00d000a3d22008c68516490036008800d010d00660028b25179d0036008800d04161a1427d82ec801b0044002856f001a1a1459e8b3f165e42140c8400d801a00146c38011269a300495740118022005401e40118022004c00c402797f22f6200cc111000a4602009c42b074a3db2008c0051b0e0a545f3883702221854017907a801b421417640058032001400680110032003400a80051ed23cb2006c00d000a006400a836f0082004c012d3bb0ca62d02009c019002a0014006836f11060dd40f58e9d004e18cc0768edb027e1d9406b87d50a9601d42d8832506161c1c0318134801b001400c800d02f600463e483de801b00cc0068bdf0032001400a922900822d041c78b0b177e2f7439483570b2204ec5b7908501062e92006c019000a0054914868516720e34249834f166500160198011008a2d0400c801316160e2c5c1838f164e00945e88bdf00622e5470c8bc900320dd44418015064e0efc5d28b4117ba1ff4006807d16de107c00287af040d003625f87571106006400a8995139e448c66c855f045618ec006403196820064585838b1706) (ReplayFast.packedGroup 6 0x1e6c29d8ec7051e029c5b7833125020bdc15c400b801a00045ef868d001100060068011174a21640028bd7000e2e0c5a08a6317ba002439480031792000418c8edd0aa61d442548a0d140e24cc63b839908060e24460890d00162dbc0098b5910d2003c6b54013800e00345c1800517ae2d045ee8bc90aa6281c63b8631174a216444380090e5246846d1801307f24fec21990a90afe16b40f640138012001400391a125be1bdc1e283cb1e661a74029809b0bba13fc143400b800e00345c1800517ae2d045ee8bc90aa6284c452879f10b20004200800b22bd004642c8007001a2e0c5a08a6317ba00440098b5917e629ec49f8d5701b600240028c670631004e0088009000a12a491d831880232164000400d80120014003800d167e00f400a8f2d00ce4684905802680171fc48484009800a2f9c0058021002200245ac832f17a200145eb800717062f744f38017174a170c5e487090026154a00bc00b004200440048b59065e2f440028bd717ba001c9c18b8314c6174c4f3800317923204384879f0aa6036c5068a0f127e36446cd82b91bba355c10a85cb0b9215ac448807e8023002c0108009002200641ba8007203a2c9c5c1838b1616005c0038005086a04e41b6818901ee2c6200cc00517ce002c4f3800900222e942e18bd1000a2f5c5ee800727062e0c5318021002e10d45e487090f3e0e042a9833b07a62c9c506893d139e04e415c8d9b08b2062419a87b505b1005e0048bdd000e2e0c0028bd717a2004400589e7174a170c5b7802106622f2438490e900270a945034011800e00245c1800b0042004480e838b164e0b045854011801200145eb8bdd000e4e0c5c18a630016008400881690d622dbc7bd807d1616257c35886250bfa32040818005049a2c642a5887b0ace16041fc80af0a7629d2004c00700160024010401180160014003888b1965002e005800522d200360038009837a00f2003c0050012001c00a800d002600440518b2705960092008c00900222e940028bdf00260034003801517ae2d045ee8bc90f3e005c5858025164e008c20c8b6f172a0c6470c807d263211044ca8a19141a40b401b86990b8642ac25b82f501c5005e0028007002a004c0068375001204340f58017251a141421e91df19aa478c12893d1095e14a49f0401780122f740028bd717921e7c0088ba517be004c003801506ae2d04225825b004610641ce8b6f172a0c644a3807d088228648168019117900460038015002600341ba8010802700240068007002a00148a9929e801b00340048bbf000a001c00a8bd717ba2f2400989e70cca382c5068a071422271c4b289b9002e2e9416a905d01462f740028bd717921e7c5a08b2709523e5c20a806c802f001c3468014802700245ee800517ae2f243cf8007002a00345a08bdf00262b0c00b8025164e008c0168b6e802f00240098ac3174a2f7c5ee800517ae2f243cf8007002a00345df83751682112c0868017172a0c64941844113e21ed43df801b0f124a343a2841f19aa10f474a84d727a1006e1ab8a6317ba096c125839d0e9e12d403b40178012001c00a800d000a0dd41d8928d23be335421e825100b24f42009c009001a001c00a8013004a005a009c00d000a001c00a800924164214946400d80122efc5ee800d13ce2f44002800717ae2d045e48be70e121e7c705930d089a281c1a089eb00262e942e182a4802700245a08bc9000a2f5c4f38bdd17a24c3410d8b27041e1e7c5f38007002a0dd4009801d172a006c0ac401d800e005421583751562189c019401b8602359a003c0032026001a00bc803164d001e00b800914c62f740028bd70002110c0038bdf001a2d0418c841916b21b4c5e48751036e2c2c00f8b6f065e1e7c76e8049174a10b407285c30cd619a400d8a31143624cc49f82b90eea02a41dc811e80371a642e1832f0ece1ca45318bdd0f6a1efc3de87f10036286c49f8cfb05720bd4070870b0085006e34c879f038601bc1fc899914b20bbc1f3821d051e0afc50940178012298c5ee800517ae0004221800717be00345a0831908322d643698bc90ea206dc585801f00a22dba006c0090017001494f40098016003491b800880170024002801b16862f640058375002a112400b8b97206a2e9a00dc00500120074005801b168a2f6c5d48449206a2e6200dc00b002a007400d8b350052001459f80410ee600bc59d800d071a07ac0208005167e28dc004801506ea00c45978cd523be10f4282825123c64f442588529092900c6004800d06ea005401886990b8613943cf8773060600fc4f58a1908060064854845712d201145068a07138e259402580470cd605240e9404b80be065a023c9990cd20bac039831b0a46071a022c00509c6051433483d8807f00240068375002a00c4272879f0ee61b4c00289c519124b94271866b0cd2266403083a7130e25b42b385a11c86282413190a9142a1fea018c55f074e15fc2d6911480532cd40029143005200be73f8b3280531064004401b8016005400e8005001a0024224868500360c64319802f005200dc34c8e7f00462e3c5b0879f07ae22a49d94029800a0024011802f06320d5c0068a4b0256049c5c48b9f00fa0f5c3cf931913d628645068a07205a271c499894d006e00a422b891b006a00c40a48337042a0f1a01ac2a9043a)) (q (ReplayFast.packedGroup 4 0xcc42a98a0d1266271c9c18633006a281c4a68ba50b861ca46d18a6305720bd438587db213a40dc53a879b0a760a3c53e9280800700345a08bdd00fa28640038001203a2c9c00a800917060e2c585920b174a1ca46d1800504762f7c20089f51bb642a43418ac30f6a04c41794001801a2d040058b59065e00240008bdf13ce00145eb8bdd000e4e0c5c1800317921e7c1c08553060e2c9c5068a13018e24cc49f88a51ad608540088b6f00262e942e182b90fb601ac188870b207e003c43d83f9209611546ab8567060a03a2009c00d00222dbc0038b83168200145eb8bdd17920e045938003001600045ef80091902016c31286b1007209ec8fe85fd01f21cfc3a183a917c900460068bdd00162d640038b83168200145eb8bc90aa628344998d6b07022c9c3cf832f00022f7c4f38009248a004418c87171e72051c32082b8802300340008bdf13ce2f740028bd717921e7c0038b8300162d64922814d1682154c5068933142622946a9829b27060a04503894d02960fec1bd893f138e0cbc183838100061b4c0048729005623cc48581d90db6043c1ae400f8dda1ba42ee400b800e00345c1800517ae2d045ee8bc90aa6281c4a68a0d00121ca41c08da3164e1e7c0008bdf13ce298c0058ba50b860bd43ed909d06ce4b6481b845914ea) (ReplayFast.packedGroup 2 0x2800700121ca40068bdd16822e0c9c18bd700020dd400a901d07162c9c585920b174a000c01d8e4117be0fe49fd8bc90f3e4ecc0f28ac2800700345b78007000a00240068b41000208ec00189e7203a2c9c00a8b8307162c2c9058bdd17ae2f243cf83f50632)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314786 : (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) p2314786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h42 h58 h59 h64 h106 h117 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2888,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z808 1),Z3861,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1538,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u7 Z296 7),Z3300,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z993,Z3950,Z993,Z993⟩,Z1639,(R Z2379 u126 126)⟩,⟨⟨Z516,Z3488,Z516,Z516⟩,⟨Z1163,Z4023,Z1163,Z1163⟩,Z1830,Z2484⟩,⟨⟨Z656,Z3666,Z656,Z656⟩,⟨Z1381,Z4098,Z1381,Z1381⟩,(R u71 Z1997 71),Z2692⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2909,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3886,Z868,Z868⟩,Z1562,(R Z2247 u42 42)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3333,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u117 Z1043 117),Z3968,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1696,Z2399⟩,⟨⟨Z551,Z3524,Z551,Z551⟩,⟨Z1200,(R Z4041 u114 114),Z1200,Z1200⟩,Z1852,(R Z2563 u58 58)⟩,⟨⟨(R u7 Z695 7),Z3732,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1407,Z4126,Z1407,Z1407⟩,Z2033,Z2765⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3106 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z3912,Z925,Z925⟩,Z1582,Z2283⟩,⟨⟨(R u65 Z399 65),Z3385,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z3986,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1760,Z2424⟩,⟨⟨Z580,Z3577,Z580,Z580⟩,⟨Z1271,(R (R Z4060 u90 90) u124 124),Z1271,Z1271⟩,(R u6 Z1914 6),Z2627⟩,⟨⟨(R u71 Z732 71),Z3774,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1468,(R Z4145 u126 126),Z1468,Z1468⟩,Z2063,Z2823⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3233 u59 59) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z958,Z3932,Z958,Z958⟩,Z1617,Z2329⟩,⟨⟨Z480,Z3433,Z480,Z480⟩,⟨(R u7 Z1124 7),Z4004,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1796,(R Z2458 u64 64)⟩,⟨⟨Z619,Z3616,Z619,Z619⟩,⟨(R Z1345 u59 59),Z4078,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1950 70),Z2655⟩,⟨⟨Z772,Z3818,Z772,Z772⟩,⟨Z1494,(R Z4167 u126 126),Z1494,Z1494⟩,Z2171,(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2893,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3874,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1543,Z2228⟩,⟨⟨(R u71 Z302 71),(R (R Z3313 u124 124) u126 126),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1001,Z3954,Z1001,Z1001⟩,(R u1 Z1649 1),Z2385⟩,⟨⟨Z525,Z3498,Z525,Z525⟩,⟨Z1178,Z4028,Z1178,Z1178⟩,Z1835,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z668 70),Z3696,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1386,Z4103,Z1386,Z1386⟩,(R u71 Z2003 71),(R (R Z2699 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2924 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z897 u90 90) u114 114),Z3899,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1566,(R u106 Z2253 106)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3351,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,(R Z3974 u124 124),Z1057,Z1057⟩,(R Z1718 u42 42),Z2410⟩,⟨⟨Z556,Z3547,Z556,Z556⟩,⟨Z1210,(R Z4046 u126 126),Z1210,Z1210⟩,Z1879,Z2594⟩,⟨⟨(R u7 Z703 7),Z3742,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1424 u90 90) u124 124),Z4131,(R (R Z1424 u90 90) u124 124),(R (R Z1424 u90 90) u124 124)⟩,Z2039,Z2770⟩⟩,⟨⟨⟨Z163,(R u57 Z3118 57),Z163,Z163⟩,⟨Z931,Z3916,Z931,Z931⟩,Z1586,Z2300⟩,⟨⟨Z424,Z3403,Z424,Z424⟩,⟨(R u70 Z1095 70),Z3990,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,Z2430⟩,⟨⟨Z590,Z3582,Z590,Z590⟩,⟨Z1281,Z4064,Z1281,Z1281⟩,(R u6 Z1921 6),(R Z2643 u113 113)⟩,⟨⟨Z745,Z3780,Z745,Z745⟩,⟨(R (R Z1479 u89 89) u125 125),(R (R Z4150 u114 114) u124 124),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u57 Z2081 57),(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3245,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z973,(R Z3936 u126 126),Z973,Z973⟩,Z1623,Z2337⟩,⟨⟨Z493,Z3445,Z493,Z493⟩,⟨(R u7 Z1130 7),(R Z4010 u124 124),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1801,Z2464⟩,⟨⟨(R Z628 u69 69),Z3633,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1365,(R Z4083 u114 114),Z1365,Z1365⟩,(R u7 Z1962 7),Z2660⟩,⟨⟨Z781,Z3826,Z781,Z781⟩,Z1500,Z2179,Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2900,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3878,Z847,Z847⟩,Z1549,Z2232⟩,⟨⟨(R u71 Z310 71),Z3319,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3960,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1656 1),Z2389⟩,⟨⟨Z529,Z3506,Z529,Z529⟩,⟨Z1187,(R Z4032 u90 90),Z1187,Z1187⟩,Z1841,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z676 70),Z3706,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1390,Z4107,Z1390,Z1390⟩,Z2013,(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z903,Z3904,Z903,Z903⟩,Z1571,(R u106 Z2260 106)⟩,⟨⟨(R u1 Z376 1),Z3372,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),Z3978,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u106 Z1730 106),Z2414⟩,⟨⟨Z564,Z3564,Z564,Z564⟩,⟨(R u57 Z1223 57),(R Z4050 u90 90),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1889,Z2601⟩,⟨⟨(R u71 Z717 71),Z3758,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1440,Z4136,Z1440,Z1440⟩,Z2045,(R u117 Z2783 117)⟩⟩,⟨⟨⟨Z189,(R (R Z3180 u58 58) u64 64),Z189,Z189⟩,⟨Z939,Z3922,Z939,Z939⟩,Z1593,Z2306⟩,⟨⟨Z448,Z3413,Z448,Z448⟩,⟨(R u70 Z1102 70),Z3996,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1778,Z2434⟩,⟨⟨(R Z602 u5 5),Z3593,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1293 u58 58),Z4069,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1935 70),Z2647⟩,⟨⟨Z752,Z3787,Z752,Z752⟩,⟨Z1485,(R Z4155 u124 124),Z1485,Z1485⟩,(R u122 (R u106 Z2157 106) 122),Z2837⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3258 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z3942,Z981,Z981⟩,Z1629,(R Z2351 u42 42)⟩,⟨⟨Z501,Z3469,Z501,Z501⟩,⟨(R u71 Z1146 71),Z4014,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1819,Z2470⟩,⟨⟨(R u6 Z641 6),Z3645,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1373 u123 123),(R Z4088 u126 126),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1974 7),Z2664⟩,⟨⟨Z789,Z3830,Z789,Z789⟩,(R (R Z1530 u90 90) u126 126),(R Z2191 u59 59),Z2866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2905,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z3882,Z858,Z858⟩,Z1555,Z2242⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3324,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z3964,Z1035,Z1035⟩,(R u65 Z1679 65),Z2394⟩,⟨⟨Z537,Z3517,Z537,Z537⟩,⟨Z1193,Z4036,Z1193,Z1193⟩,Z1848,Z2548⟩,⟨⟨Z686,Z3721,Z686,Z686⟩,⟨Z1394,Z4112,Z1394,Z1394⟩,Z2022,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z916,(R Z3908 u90 90),Z916,Z916⟩,Z1576,(R Z2274 u124 124)⟩,⟨⟨(R u1 Z385 1),Z3378,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1074 6),Z3982,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1749,Z2419⟩,⟨⟨Z576,Z3570,Z576,Z576⟩,⟨(R u57 Z1231 57),(R Z4055 u90 90),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1900 u69 69),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z726 71),Z3762,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1454,(R Z4140 u114 114),Z1454,Z1454⟩,Z2054,Z2812⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3211,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z950,(R Z3926 u114 114),Z950,Z950⟩,(R Z1611 u64 64),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z468 u90 90),Z3424,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u7 Z1113 7),Z4000,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1786,Z2439⟩,⟨⟨Z612,Z3611,Z612,Z612⟩,⟨Z1328,(R Z4074 u124 124),Z1328,Z1328⟩,(R u70 Z1944 70),Z2651⟩,⟨⟨Z761,Z3794,Z761,Z761⟩,⟨Z1490,(R Z4163 u126 126),Z1490,Z1490⟩,(R u122 (R u106 Z2162 106) 122),Z2841⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3262 u123 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z986,Z3946,Z986,Z986⟩,Z1635,(R u106 Z2360 106)⟩,⟨⟨Z507,Z3477,Z507,Z507⟩,⟨(R u71 Z1153 71),Z4018,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1825,Z2479⟩,⟨⟨(R u6 Z648 6),Z3654,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1377,Z4093,Z1377,Z1377⟩,(R u71 Z1988 71),Z2670⟩,⟨⟨(R u1 Z798 1),Z3839,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,(R Z2196 u59 59),(R Z2884 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2889,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z811 1),Z3866,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1539,(R Z2221 u123 123)⟩,⟨⟨(R u7 Z297 7),Z3310,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z3951,Z998,Z998⟩,Z1640,Z2382⟩,⟨⟨Z519,Z3489,Z519,Z519⟩,⟨Z1170,Z4024,Z1170,Z1170⟩,Z1831,Z2485⟩,⟨⟨(R u70 Z661 70),Z3670,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1382,(R Z4099 u124 124),Z1382,Z1382⟩,(R u71 Z1999 71),(R (R Z2694 u114 114) u124 124)⟩⟩,⟨⟨⟨Z35,Z2910,Z35,Z35⟩,⟨Z872,Z3895,Z872,Z872⟩,Z1563,(R Z2249 u42 42)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3335,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1045 117),Z3971,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1699,Z2401⟩,⟨⟨Z553,Z3534,Z553,Z553⟩,⟨Z1202,Z4042,Z1202,Z1202⟩,Z1854,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z697 7),Z3733,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1409,Z4128,Z1409,Z1409⟩,Z2034,Z2766⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3111 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,Z3913,Z926,Z926⟩,Z1583,Z2289⟩,⟨⟨(R u65 Z405 65),Z3386,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z3987,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1763,Z2425⟩,⟨⟨Z583,Z3578,Z583,Z583⟩,⟨Z1274,(R (R Z4061 u90 90) u126 126),Z1274,Z1274⟩,(R u6 Z1915 6),Z2639⟩,⟨⟨Z735,Z3775,Z735,Z735⟩,⟨(R (R Z1476 u89 89) u125 125),Z4146,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u57 Z2076 57),Z2824⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3234 u59 59) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z962,(R Z3933 u124 124),Z962,Z962⟩,Z1619,Z2331⟩,⟨⟨Z481,Z3437,Z481,Z481⟩,⟨(R u7 Z1126 7),Z4007,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1798,(R Z2459 u64 64)⟩,⟨⟨Z622,Z3619,Z622,Z622⟩,⟨(R Z1346 u59 59),Z4080,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1951 70),Z2656⟩,⟨⟨Z775,Z3823,Z775,Z775⟩,Z1496,Z2172,(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2896,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3875,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1544,Z2229⟩,⟨⟨(R u71 Z303 71),(R (R Z3316 u124 124) u126 126),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1002,Z3955,Z1002,Z1002⟩,(R u1 Z1650 1),Z2386⟩,⟨⟨Z526,Z3500,Z526,Z526⟩,⟨Z1181,(R Z4029 u124 124),Z1181,Z1181⟩,Z1837,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z670 70),Z3697,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1387,Z4104,Z1387,Z1387⟩,(R u71 Z2004 71),(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2925 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3901,Z898,Z898⟩,Z1567,Z2254⟩,⟨⟨Z368,Z3352,Z368,Z368⟩,⟨(R u6 Z1060 6),(R Z3975 u126 126),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1720,Z2411⟩,⟨⟨Z558,Z3550,Z558,Z558⟩,⟨Z1212,Z4047,Z1212,Z1212⟩,(R u117 Z1881 117),Z2595⟩,⟨⟨(R u7 Z704 7),Z3746,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1427 u90 90) u124 124),Z4132,(R (R Z1427 u90 90) u124 124),(R (R Z1427 u90 90) u124 124)⟩,Z2040,Z2771⟩⟩,⟨⟨⟨Z164,(R u57 Z3124 57),Z164,Z164⟩,⟨Z933,Z3919,Z933,Z933⟩,Z1587,Z2301⟩,⟨⟨Z427,Z3407,Z427,Z427⟩,⟨(R u70 Z1097 70),Z3991,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1774,Z2431⟩,⟨⟨Z596,Z3585,Z596,Z596⟩,⟨Z1283,Z4065,Z1283,Z1283⟩,(R u6 Z1923 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z746,Z3783,Z746,Z746⟩,⟨(R (R Z1480 u89 89) u125 125),(R (R Z4151 u114 114) u126 126),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u57 Z2083 57),(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3246,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z975,Z3937,Z975,Z975⟩,Z1626,Z2339⟩,⟨⟨Z495,Z3446,Z495,Z495⟩,⟨(R u71 Z1139 71),(R Z4011 u126 126),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1804,Z2466⟩,⟨⟨Z633,Z3635,Z633,Z633⟩,⟨(R (R Z1370 u89 89) u123 123),Z4084,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1965 7),Z2661⟩,⟨⟨Z784,Z3827,Z784,Z784⟩,Z1509,Z2181,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2901,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z850,Z3879,Z850,Z850⟩,Z1550,Z2233⟩,⟨⟨(R u71 Z311 71),Z3320,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3961,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u1 Z1659 1),Z2390⟩,⟨⟨Z530,Z3508,Z530,Z530⟩,⟨Z1189,Z4033,Z1189,Z1189⟩,Z1842,(R Z2511 u53 53)⟩,⟨⟨(R u70 Z677 70),Z3716,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1391,Z4109,Z1391,Z1391⟩,Z2016,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3905,Z905,Z905⟩,Z1572,(R u106 Z2262 106)⟩,⟨⟨(R u1 Z377 1),Z3373,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),Z3979,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1742 u114 114),Z2415⟩,⟨⟨Z567,Z3566,Z567,Z567⟩,⟨(R u57 Z1225 57),(R Z4051 u90 90),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u117 Z1890 117),Z2607⟩,⟨⟨(R u71 Z720 71),Z3759,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1450,(R Z4137 u124 124),Z1450,Z1450⟩,Z2048,(R (R Z2805 u114 114) u126 126)⟩⟩,⟨⟨⟨Z190,(R (R Z3181 u58 58) u64 64),Z190,Z190⟩,⟨Z942,Z3923,Z942,Z942⟩,Z1608,Z2311⟩,⟨⟨(R u106 Z451 106),Z3415,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u70 Z1103 70),Z3997,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1780,Z2435⟩,⟨⟨Z607,Z3596,Z607,Z607⟩,⟨(R Z1294 u58 58),(R Z4070 u114 114),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1938 70),Z2648⟩,⟨⟨Z755,Z3789,Z755,Z755⟩,⟨Z1486,(R Z4156 u126 126),Z1486,Z1486⟩,(R u122 (R u106 Z2159 106) 122),Z2838⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3259 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z983,Z3943,Z983,Z983⟩,Z1632,(R u106 Z2356 106)⟩,⟨⟨Z503,Z3470,Z503,Z503⟩,⟨(R u71 Z1148 71),Z4015,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1820,Z2471⟩,⟨⟨(R u6 Z642 6),Z3651,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4089,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1976 7),Z2665⟩,⟨⟨Z790,Z3833,Z790,Z790⟩,(R Z1531 u126 126),(R Z2193 u59 59),Z2872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2906,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,Z3883,Z860,Z860⟩,Z1558,Z2243⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3325,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1037 117),(R Z3965 u114 114),(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R (R Z1687 u105 105) u113 113),Z2395⟩,⟨⟨Z539,Z3519,Z539,Z539⟩,⟨Z1194,Z4038,Z1194,Z1194⟩,Z1849,Z2554⟩,⟨⟨(R u7 Z688 7),Z3722,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1395,Z4123,Z1395,Z1395⟩,Z2023,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,Z3909,Z919,Z919⟩,Z1578,Z2276⟩,⟨⟨(R u1 Z386 1),Z3380,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1076 6),(R Z3983 u90 90),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1751,Z2420⟩,⟨⟨Z577,Z3572,Z577,Z577⟩,⟨(R u57 Z1234 57),(R (R Z4056 u90 90) u114 114),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1905,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z727 71),Z3763,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1456,Z4141,Z1456,Z1456⟩,Z2059,Z2813⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3227,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z3927,Z951,Z951⟩,(R Z1612 u64 64),(R Z2326 u125 125)⟩,⟨⟨Z474,Z3425,Z474,Z474⟩,⟨(R u7 Z1116 7),(R Z4001 u114 114),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1789,Z2442⟩,⟨⟨Z613,Z3613,Z613,Z613⟩,⟨Z1330,(R Z4075 u126 126),Z1330,Z1330⟩,(R u70 Z1946 70),Z2652⟩,⟨⟨Z766,Z3810,Z766,Z766⟩,⟨Z1491,Z4164,Z1491,Z1491⟩,(R u122 (R u106 Z2163 106) 122),(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3263 u123 123) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z987,(R Z3947 u90 90),Z987,Z987⟩,Z1636,(R u106 Z2362 106)⟩,⟨⟨Z510,Z3479,Z510,Z510⟩,⟨(R u71 Z1155 71),Z4019,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1826,Z2480⟩,⟨⟨(R u6 Z650 6),Z3656,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1378,Z4094,Z1378,Z1378⟩,(R u71 Z1991 71),Z2679⟩,⟨⟨(R u1 Z802 1),Z3840,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1535,Z2214,(R Z2885 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2890,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z814,Z3868,Z814,Z814⟩,Z1540,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3311 u124 124) u126 126),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,Z3952,Z999,Z999⟩,(R u1 Z1644 1),Z2383⟩,⟨⟨Z521,Z3491,Z521,Z521⟩,⟨Z1172,(R Z4025 u114 114),Z1172,Z1172⟩,Z1832,Z2486⟩,⟨⟨(R u70 Z664 70),Z3689,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1384,(R Z4100 u126 126),Z1384,Z1384⟩,(R u71 Z2000 71),(R (R Z2695 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2911,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z895 u90 90) u114 114),Z3897,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1564,(R u106 Z2250 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3339,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1048 117),Z3972,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1705,Z2404⟩,⟨⟨Z554,Z3545,Z554,Z554⟩,⟨Z1204,Z4044,Z1204,Z1204⟩,Z1857,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z700 7),Z3735,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1418,(R Z4129 u124 124),Z1418,Z1418⟩,Z2035,Z2767⟩⟩,⟨⟨⟨Z161,(R u57 Z3112 57),Z161,Z161⟩,⟨Z928,Z3914,Z928,Z928⟩,Z1584,Z2297⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3388,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1091 70),Z3988,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1768,Z2427⟩,⟨⟨Z584,Z3579,Z584,Z584⟩,⟨Z1275,(R Z4062 u90 90),Z1275,Z1275⟩,(R u6 Z1918 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z739,Z3776,Z739,Z739⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4147 u114 114),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u57 Z2078 57),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3236 u59 59) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z964,(R Z3934 u124 124),Z964,Z964⟩,Z1620,Z2332⟩,⟨⟨Z484,Z3441,Z484,Z484⟩,⟨(R u7 Z1127 7),Z4008,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,(R Z2460 u64 64)⟩,⟨⟨Z625,Z3620,Z625,Z625⟩,⟨(R Z1347 u59 59),Z4081,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1952,Z2658⟩,⟨⟨Z777,Z3824,Z777,Z777⟩,Z1497,Z2175,Z2849⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2897,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z840 u89 89) u113 113),Z3876,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1546,Z2230⟩,⟨⟨(R u71 Z308 71),Z3317,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1003,Z3956,Z1003,Z1003⟩,(R u1 Z1653 1),Z2387⟩,⟨⟨Z527,Z3501,Z527,Z527⟩,⟨Z1184,(R Z4030 u126 126),Z1184,Z1184⟩,Z1838,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z673 70),Z3701,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1388,Z4105,Z1388,Z1388⟩,Z2005,(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z900,Z3902,Z900,Z900⟩,Z1569,Z2256⟩,⟨⟨(R u1 Z370 1),Z3353,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),(R Z3976 u126 126),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u106 Z1721 106),Z2412⟩,⟨⟨Z559,Z3551,Z559,Z559⟩,⟨Z1213,(R Z4048 u90 90),Z1213,Z1213⟩,(R u117 Z1884 117),Z2597⟩,⟨⟨(R u7 Z706 7),Z3756,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1428,(R Z4133 u114 114),Z1428,Z1428⟩,Z2042,(R Z2776 u53 53)⟩⟩,⟨⟨⟨Z187,Z3178,Z187,Z187⟩,⟨Z935,Z3920,Z935,Z935⟩,Z1588,Z2302⟩,⟨⟨Z433,Z3408,Z433,Z433⟩,⟨(R u70 Z1099 70),Z3992,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1775,Z2432⟩,⟨⟨Z599,Z3589,Z599,Z599⟩,⟨(R Z1291 u58 58),Z4067,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1924 6),(R Z2645 u123 123)⟩,⟨⟨Z749,Z3784,Z749,Z749⟩,⟨Z1481,(R Z4152 u114 114),Z1481,Z1481⟩,(R Z2086 u42 42),(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3247,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z977,Z3938,Z977,Z977⟩,Z1627,Z2343⟩,⟨⟨Z496,Z3456,Z496,Z496⟩,⟨(R u71 Z1142 71),(R Z4012 u126 126),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1805,Z2467⟩,⟨⟨(R u6 Z635 6),Z3641,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4086,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1967 7),Z2662⟩,⟨⟨Z786,Z3828,Z786,Z786⟩,Z1510,Z2183,Z2860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2902,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3880,Z854,Z854⟩,Z1552,Z2240⟩,⟨⟨(R u71 Z312 71),Z3321,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z3962,Z1032,Z1032⟩,(R u65 Z1670 65),Z2392⟩,⟨⟨Z532,Z3509,Z532,Z532⟩,⟨Z1190,Z4034,Z1190,Z1190⟩,Z1846,Z2542⟩,⟨⟨(R u70 Z679 70),Z3718,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1392,(R Z4110 u124 124),Z1392,Z1392⟩,Z2017,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3072,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z3906,Z907,Z907⟩,Z1573,(R u106 Z2264 106)⟩,⟨⟨(R u1 Z379 1),Z3375,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z3980,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1746,Z2416⟩,⟨⟨Z574,Z3568,Z574,Z574⟩,⟨(R u57 Z1226 57),(R Z4053 u90 90),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u117 Z1892 117),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z721 71),Z3760,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1451,(R Z4138 u126 126),Z1451,Z1451⟩,Z2049,Z2806⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3183 u58 58),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z945,Z3924,Z945,Z945⟩,(R Z1609 u64 64),Z2317⟩,⟨⟨(R u106 Z454 106),Z3417,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨Z1105,Z3998,Z1105,Z1105⟩,Z1783,Z2436⟩,⟨⟨Z609,Z3606,Z609,Z609⟩,⟨(R Z1295 u58 58),Z4071,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1940 70),Z2649⟩,⟨⟨Z758,Z3791,Z758,Z758⟩,⟨Z1487,Z4157,Z1487,Z1487⟩,(R u122 (R u106 Z2160 106) 122),Z2839⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3260 u123 123) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z984,Z3944,Z984,Z984⟩,Z1633,Z2357⟩,⟨⟨Z504,Z3472,Z504,Z504⟩,⟨(R u71 Z1150 71),(R Z4016 u90 90),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1823,Z2475⟩,⟨⟨(R u6 Z644 6),Z3652,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1375,Z4090,Z1375,Z1375⟩,(R u7 Z1977 7),Z2666⟩,⟨⟨Z792,Z3835,Z792,Z792⟩,(R (R Z1532 u90 90) u126 126),(R Z2194 u59 59),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2907,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3884,Z863,Z863⟩,Z1560,(R Z2245 u42 42)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3327,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1039 117),(R Z3966 u114 114),(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1693,Z2396⟩,⟨⟨Z540,Z3521,Z540,Z540⟩,⟨Z1196,Z4039,Z1196,Z1196⟩,Z1850,Z2560⟩,⟨⟨(R u7 Z691 7),Z3725,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1400,Z4124,Z1400,Z1400⟩,Z2025,Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3076 u58 58) u59 59) u188 188),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,Z3910,Z921,Z921⟩,Z1579,Z2277⟩,⟨⟨Z391,Z3382,Z391,Z391⟩,⟨(R u6 Z1077 6),(R Z3984 u90 90),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1752,Z2421⟩,⟨⟨Z578,Z3574,Z578,Z578⟩,⟨(R u57 Z1235 57),(R Z4057 u90 90),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1909 6),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3767,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1457,Z4143,Z1457,Z1457⟩,Z2060,Z2814⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3231,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,Z3928,Z952,Z952⟩,(R Z1613 u64 64),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z477,Z3427,Z477,Z477⟩,⟨(R u7 Z1118 7),(R Z4002 u114 114),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1794,Z2448⟩,⟨⟨Z616,Z3614,Z616,Z616⟩,⟨Z1343,Z4076,Z1343,Z1343⟩,(R u70 Z1947 70),Z2653⟩,⟨⟨Z769,Z3816,Z769,Z769⟩,⟨Z1492,(R (R Z4165 u124 124) u126 126),Z1492,Z1492⟩,(R u106 (R Z2165 u105 105) 106),(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3298,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z991,(R Z3948 u90 90),Z991,Z991⟩,Z1637,(R u106 Z2366 106)⟩,⟨⟨Z512,Z3481,Z512,Z512⟩,⟨(R u71 Z1156 71),Z4020,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1828,Z2482⟩,⟨⟨(R u6 Z651 6),Z3661,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1379,(R Z4095 u114 114),Z1379,Z1379⟩,(R u71 Z1993 71),Z2680⟩,⟨⟨(R u1 Z804 1),Z3841,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1536,(R (R Z2217 u105 105) u123 123),Z2886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2891,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3873,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1541,Z2223⟩,⟨⟨(R u71 Z301 71),(R (R Z3312 u124 124) u126 126),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1000,Z3953,Z1000,Z1000⟩,(R u1 Z1647 1),Z2384⟩,⟨⟨Z522,Z3495,Z522,Z522⟩,⟨Z1174,Z4026,Z1174,Z1174⟩,Z1833,Z2487⟩,⟨⟨(R u70 Z667 70),Z3690,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1385,Z4101,Z1385,Z1385⟩,(R u71 Z2002 71),(R (R Z2697 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2923 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z896 u90 90) u114 114),Z3898,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1565,(R u106 Z2251 106)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3341,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),(R Z3973 u124 124),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1715 u42 42),Z2409⟩,⟨⟨Z555,Z3546,Z555,Z555⟩,⟨Z1207,(R Z4045 u124 124),Z1207,Z1207⟩,(R (R Z1875 u5 5) u53 53),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z701 7),Z3739,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R Z1423 u90 90) u124 124),(R Z4130 u126 126),(R (R Z1423 u90 90) u124 124),(R (R Z1423 u90 90) u124 124)⟩,Z2038,Z2768⟩⟩,⟨⟨⟨Z162,(R u57 Z3117 57),Z162,Z162⟩,⟨Z929,Z3915,Z929,Z929⟩,Z1585,Z2299⟩,⟨⟨Z421,Z3390,Z421,Z421⟩,⟨(R u70 Z1093 70),Z3989,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1769,Z2429⟩,⟨⟨Z587,Z3581,Z587,Z587⟩,⟨Z1280,Z4063,Z1280,Z1280⟩,(R u6 Z1920 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z743,Z3778,Z743,Z743⟩,⟨(R Z1478 u125 125),(R Z4149 u114 114),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2080 57),(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3237 u59 59),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z972,(R Z3935 u126 126),Z972,Z972⟩,Z1622,Z2333⟩,⟨⟨Z490,Z3443,Z490,Z490⟩,⟨(R u7 Z1129 7),(R Z4009 u124 124),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,(R Z2461 u64 64)⟩,⟨⟨(R Z627 u69 69),Z3632,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1348 u59 59),Z4082,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1958,Z2659⟩,⟨⟨Z778,Z3825,Z778,Z778⟩,Z1499,Z2177,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2899,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3877,Z845,Z845⟩,Z1547,Z2231⟩,⟨⟨(R u71 Z309 71),Z3318,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z3959,Z1004,Z1004⟩,(R u1 Z1655 1),Z2388⟩,⟨⟨Z528,Z3505,Z528,Z528⟩,⟨Z1186,Z4031,Z1186,Z1186⟩,Z1839,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z674 70),Z3703,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1389,(R Z4106 u114 114),Z1389,Z1389⟩,Z2011,(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z3903,Z902,Z902⟩,Z1570,Z2258⟩,⟨⟨(R u1 Z373 1),Z3357,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),Z3977,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u106 Z1724 106),Z2413⟩,⟨⟨Z560,Z3563,Z560,Z560⟩,⟨(R u57 Z1220 57),(R Z4049 u90 90),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u117 Z1886 117),Z2600⟩,⟨⟨(R u71 Z714 71),Z3757,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1434,Z4134,Z1434,Z1434⟩,Z2043,(R u117 Z2782 117)⟩⟩,⟨⟨⟨Z188,(R (R Z3179 u58 58) u64 64),Z188,Z188⟩,⟨Z937,Z3921,Z937,Z937⟩,Z1589,Z2304⟩,⟨⟨(R Z443 u42 42),Z3412,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u70 Z1100 70),Z3995,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1777,Z2433⟩,⟨⟨(R Z601 u5 5),Z3591,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1292 u58 58),Z4068,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1925 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z751,Z3786,Z751,Z751⟩,⟨Z1482,Z4154,Z1482,Z1482⟩,(R u122 (R u106 Z2155 106) 122),(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3257,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z979,Z3939,Z979,Z979⟩,Z1628,Z2345⟩,⟨⟨Z499,Z3458,Z499,Z499⟩,⟨(R u71 Z1144 71),Z4013,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1810,Z2469⟩,⟨⟨(R u6 Z638 6),Z3644,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4087 u124 124),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1968 7),Z2663⟩,⟨⟨Z787,Z3829,Z787,Z787⟩,(R (R Z1529 u90 90) u126 126),Z2185,Z2865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2903,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3881,Z856,Z856⟩,Z1553,Z2241⟩,⟨⟨(R u71 Z313 71),Z3323,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1034 117),Z3963,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u65 Z1673 65),Z2393⟩,⟨⟨Z534,Z3512,Z534,Z534⟩,⟨Z1191,Z4035,Z1191,Z1191⟩,Z1847,Z2545⟩,⟨⟨Z682,Z3719,Z682,Z682⟩,⟨Z1393,(R Z4111 u126 126),Z1393,Z1393⟩,Z2019,(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z913,(R Z3907 u90 90),Z913,Z913⟩,Z1575,Z2267⟩,⟨⟨(R u1 Z383 1),Z3376,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z3981,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1748,Z2418⟩,⟨⟨Z575,Z3569,Z575,Z575⟩,⟨(R u57 Z1229 57),(R Z4054 u90 90),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u117 Z1895 117),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z723 71),Z3761,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1453,Z4139,Z1453,Z1453⟩,Z2051,Z2811⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3184 u58 58) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z947,(R Z3925 u114 114),Z947,Z947⟩,(R Z1610 u64 64),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u106 Z460 106),Z3422,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1110,Z3999,Z1110,Z1110⟩,Z1784,Z2437⟩,⟨⟨Z610,Z3610,Z610,Z610⟩,⟨Z1322,Z4073,Z1322,Z1322⟩,(R u70 Z1941 70),Z2650⟩,⟨⟨Z760,Z3792,Z760,Z760⟩,⟨Z1488,(R Z4162 u124 124),Z1488,Z1488⟩,(R u106 Z2161 106),Z2840⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3261 u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z985,Z3945,Z985,Z985⟩,Z1634,Z2359⟩,⟨⟨Z506,Z3473,Z506,Z506⟩,⟨(R u71 Z1152 71),Z4017,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1824,Z2476⟩,⟨⟨(R u6 Z647 6),Z3653,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1376,Z4092,Z1376,Z1376⟩,(R u7 Z1978 7),Z2667⟩,⟨⟨(R u1 Z795 1),Z3837,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1533 u90 90) u126 126),(R Z2195 u59 59),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2908,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3885,Z866,Z866⟩,Z1561,(R Z2246 u42 42)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3328,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z3967,Z1041,Z1041⟩,Z1694,Z2398⟩,⟨⟨Z543,Z3522,Z543,Z543⟩,⟨Z1198,Z4040,Z1198,Z1198⟩,Z1851,(R Z2562 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3727,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1406,(R Z4125 u114 114),Z1406,Z1406⟩,Z2028,Z2764⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3078 u58 58) u64 64) u188 188),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z924,Z3911,Z924,Z924⟩,Z1581,Z2280⟩,⟨⟨(R u65 Z396 65),Z3384,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1079,Z3985,Z1079,Z1079⟩,Z1754,Z2422⟩,⟨⟨Z579,Z3575,Z579,Z579⟩,⟨Z1270,(R Z4059 u90 90),Z1270,Z1270⟩,(R u6 Z1912 6),Z2626⟩,⟨⟨(R u71 Z730 71),Z3773,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1462,(R Z4144 u124 124),Z1462,Z1462⟩,Z2061,Z2815⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3232 u59 59) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z956,Z3931,Z956,Z956⟩,Z1615,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z478,Z3428,Z478,Z478⟩,⟨(R u7 Z1120 7),Z4003,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1795,(R Z2456 u64 64)⟩,⟨⟨Z618,Z3615,Z618,Z618⟩,⟨(R Z1344 u59 59),Z4077,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1949 70),Z2654⟩,⟨⟨Z771,Z3817,Z771,Z771⟩,⟨Z1493,(R Z4166 u124 124),Z1493,Z1493⟩,Z2170,(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3299,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,Z3949,Z992,Z992⟩,Z1638,(R u106 Z2368 106)⟩,⟨⟨Z513,Z3486,Z513,Z513⟩,⟨Z1158,Z4022,Z1158,Z1158⟩,Z1829,Z2483⟩,⟨⟨(R u6 Z653 6),Z3663,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1380,Z4096,Z1380,Z1380⟩,(R u71 Z1994 71),Z2683⟩,⟨⟨(R u1 Z806 1),Z3854,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1537,(R (R Z2219 u105 105) u123 123),Z2887⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314786 ok2314786)
