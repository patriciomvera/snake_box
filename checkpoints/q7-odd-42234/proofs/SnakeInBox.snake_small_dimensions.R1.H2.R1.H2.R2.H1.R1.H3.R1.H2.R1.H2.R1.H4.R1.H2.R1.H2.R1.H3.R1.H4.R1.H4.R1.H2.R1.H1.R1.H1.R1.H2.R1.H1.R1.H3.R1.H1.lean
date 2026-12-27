import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129454227529) (lf 155653) (lf 155653)) (node (lf 10805813401) (lf 3211559) (lf 10805813401) (lf 10805813401)) (node (lf 94905178124558541550665754) (lf 105563317338136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6375989319)) (node (node (lf 647185) (lf 69826572574823) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582308) (lf 3342667) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 69823216705583) (lf 119859653066816) (lf 69823216705583) (lf 69823216705583)) (lf 120960574963860)) (node (node (lf 6641530511650192507012) (lf 15168323762) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622121) (lf 3449251) (lf 35737416622121) (lf 35737416622121)) (lf 13624729795) (lf 12839492372788972978204)) (node (node (lf 102814874558611) (lf 8121098305) (lf 102814874558611) (lf 102814874558611)) (node (lf 65425170161687) (lf 12080021511) (lf 65425170161687) (lf 65425170161687)) (lf 48933166948361) (lf 1876195))) (node (node (node (lf 873787397950718084) (lf 132506789388489) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235063971) (lf 3244337) (lf 15235063971) (lf 15235063971)) (node (lf 855787295844155546) (lf 14227767336) (lf 855787295844155546) (lf 855787295844155546)) (lf 12396716465226540220432)) (node (node (lf 139273) (lf 140203907735759) (lf 139273) (lf 139273)) (node (lf 12550791339) (lf 3490135) (lf 12550791339) (lf 12550791339)) (node (lf 105015911309471) (lf 117661971955796) (lf 105015911309471) (lf 105015911309471)) (lf 118211661586583)) (node (node (lf 100615582834835) (lf 8120901689) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187603) (lf 3309953) (lf 3557187603) (lf 3557187603)) (lf 97926681079912863791333380) (lf 139103053717709)) (node (node (lf 2214830101) (lf 3482023) (lf 2214830101) (lf 2214830101)) (node (lf 855785096552431766) (lf 15301640199) (lf 855785096552431766) (lf 855785096552431766)) (lf 1044949476249747652) (lf 13134550210374361710628))) (node (node (node (lf 1237127) (lf 130857723248842) (lf 1237127) (lf 1237127)) (node (lf 88255274378863047984037892) (lf 3359035) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 95507501207548606221221916) (lf 125356405981236) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 5839151123)) (node (node (lf 10134659219) (lf 62129722499121) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 3424613) (lf 15906218155) (lf 15906218155)) (node (lf 4362592305) (lf 126458467762266) (lf 4362592305) (lf 4362592305)) (lf 66526426767385)) (node (node (lf 31338296188951) (lf 8389500989) (lf 31338296188951) (lf 31338296188951)) (node (lf 1482805) (lf 12482723845) (lf 1482805) (lf 1482805)) (lf 1630279) (lf 14967070879)) (node (node (lf 14832607389) (lf 3260687) (lf 14832607389) (lf 14832607389)) (node (lf 31339638497305) (lf 12080021521) (lf 31339638497305) (lf 31339638497305)) (lf 13893198019) (lf 1062977070777794724))) (node (node (node (lf 368669) (lf 16175177933) (lf 368669) (lf 368669)) (node (lf 56628540203047) (lf 3490115) (lf 56628540203047) (lf 56628540203047)) (node (lf 139100905971885) (lf 138550679928886) (lf 139100905971885) (lf 139100905971885)) (lf 51132995625029)) (node (node (lf 29139004497941) (lf 1085498367650955440) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 3285391) (lf 4228243495) (lf 4228243495)) (node (lf 7121298999747529801888) (lf 139654083887216) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 122610245001371)) (node (node (lf 828750302635278484) (lf 115457101795695841518534718) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916265447589) (lf 16107044869) (lf 103916265447589) (lf 103916265447589)) (lf 127008023060679) (lf 14966988961)) (node (node (lf 10671579287) (lf 3490073) (lf 10671579287) (lf 10671579287)) (node (lf 136901614280857) (lf 15301640209) (lf 136901614280857) (lf 136901614280857)) (lf 15906480331) (lf 1071984270166999206)))) (node (node (node (node (lf 548883) (lf 57731139051561) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 3408169) (lf 1335331) (lf 1335331)) (node (lf 105016045559979) (lf 119856968712216) (lf 105016045559979) (lf 105016045559979)) (lf 14027448523)) (node (node (lf 9961593105864873607174) (lf 69826572574767) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678565896) (lf 3244369) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 96114251527134608856825886) (lf 136352327729216) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1761367)) (node (node (lf 7822230220957885309060) (lf 8121147447) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783085) (lf 3187075) (lf 106114751783085) (lf 106114751783085)) (lf 15235375299) (lf 16980353243)) (node (node (lf 120407194820755) (lf 3195139) (lf 120407194820755) (lf 120407194820755)) (node (lf 93696104703966975552176150) (lf 12482723847) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 99135164195684672269221896) (lf 15504007363))) (node (node (node (lf 303109) (lf 1080992019110461640) (lf 303109) (lf 303109)) (node (lf 12013887651) (lf 3391797) (lf 12013887651) (lf 12013887651)) (node (lf 35738222026805) (lf 15435874344) (lf 35738222026805) (lf 35738222026805)) (lf 16174948559)) (node (node (lf 1187977) (lf 16040911023) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 3440987) (lf 3288703019) (lf 3288703019)) (node (lf 140200551833775) (lf 131955623329876) (lf 140200551833775) (lf 140200551833775)) (lf 118211594469526)) (node (node (lf 118209782161559) (lf 2039992) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959840803) (lf 1106053) (lf 3959840803) (lf 3959840803)) (lf 117111747289283) (lf 52232909938767)) (node (node (lf 6241361941) (lf 3178761) (lf 6241361941) (lf 6241361941)) (node (lf 31339772813353) (lf 16107044871) (lf 31339772813353) (lf 31339772813353)) (lf 1044949476249747592) (lf 128108474425541))) (node (node (node (lf 40134926082057) (lf 130857051963562) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229502117) (lf 3178813) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557187741) (lf 138550545711156) (lf 106115557187741) (lf 106115557187741)) (lf 14698586323)) (node (node (lf 10403111059) (lf 132507192107185) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 3359079) (lf 12684992677) (lf 12684992677)) (node (lf 4362477601) (lf 139652607492186) (lf 4362477601) (lf 4362477601)) (lf 104576584825608357357961290)) (node (node (lf 48930482233353) (lf 139104127525053) (lf 48930482233353) (lf 48930482233353)) (node (lf 33538661834773) (lf 13422362629) (lf 33538661834773) (lf 33538661834773)) (lf 56630151028807) (lf 17114587343)) (node (node (lf 2214846487) (lf 3490067) (lf 2214846487) (lf 2214846487)) (node (lf 66524816023593) (lf 12482723857) (lf 66524816023593) (lf 66524816023593)) (lf 1679437) (lf 108203214782563847118798918))) (node (node (node (lf 1286289) (lf 15906676909) (lf 1286289) (lf 1286289)) (node (lf 127005338427555) (lf 3211591) (lf 127005338427555) (lf 127005338427555)) (node (lf 9298010295745849426076) (lf 116560715481146) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 51133264076821)) (node (node (lf 83417800140907063963435012) (lf 974931) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 3441009) (lf 11879702695) (lf 11879702695)) (lf 869299194036617376) (lf 999920078253801626)) (node (node (lf 1269787) (lf 17114579134) (lf 1269787) (lf 1269787)) (node (lf 846777897163571364) (lf 16912449541) (lf 846777897163571364) (lf 846777897163571364)) (lf 127008023109831) (lf 14899970208)) (node (node (lf 14966579351) (lf 3244315) (lf 14966579351) (lf 14966579351)) (node (lf 1116994424628740248) (lf 16107044881) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 14832738501) (lf 1908841)))) (node (node (node (node (lf 1335429) (lf 66527500509225) (lf 1335429) (lf 1335429)) (node (lf 6644080675) (lf 3522857) (lf 6644080675) (lf 6644080675)) (node (lf 103916399583387) (lf 136349643374616) (lf 103916399583387) (lf 103916399583387)) (lf 13893198023)) (node (node (lf 1302663) (lf 13503584177088541343790) (lf 1302663) (lf 1302663)) (node (lf 96218878664867) (lf 3424597) (lf 96218878664867) (lf 96218878664867)) (node (lf 106115691405471) (lf 117661166649416) (lf 106115691405471) (lf 106115691405471)) (lf 47834326425623)) (node (node (lf 30238650343447) (lf 7986798679) (lf 30238650343447) (lf 30238650343447)) (node (lf 864788446912544912) (lf 3416479) (lf 864788446912544912) (lf 864788446912544912)) (lf 55530236715075) (lf 121510733455517)) (node (node (lf 981871590655615122) (lf 3260675) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101717107957911) (lf 13422362631) (lf 101717107957911) (lf 101717107957911)) (lf 99135754527527676485861384) (lf 1876069))) (node (node (node (lf 1351813) (lf 16040960227) (lf 1351813) (lf 1351813)) (node (lf 29139809902627) (lf 3522869) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570860085) (lf 17046683688) (lf 68723570860085) (lf 68723570860085)) (lf 8855378520966094717072)) (node (node (lf 1204243) (lf 140203773452463) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 3342685) (lf 4094042157) (lf 4094042157)) (node (lf 9371810785588751548574) (lf 119861129461846) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 66526426882133)) (node (node (lf 118209782210711) (lf 8523849851) (lf 118209782210711) (lf 118209782210711)) (node (lf 12148170915) (lf 1187973) (lf 12148170915) (lf 12148170915)) (lf 125907840344261) (lf 69825364451359)) (node (node (lf 10537361557) (lf 3195149) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558553) (lf 16912449543) (lf 35737953558553) (lf 35737953558553)) (lf 1486237360290627659) (lf 130307766132933))) (node (node (node (lf 684626317392527492) (lf 62129722662957) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1026919682631049348) (lf 3244351) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 139100906021045) (lf 109963377180726) (lf 139100906021045) (lf 139100906021045)) (lf 14430134467)) (node (node (lf 14161240211) (lf 132507057856721) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 3506535) (lf 1433647) (lf 1433647)) (node (lf 106115691421857) (lf 138553766936676) (lf 106115691421857) (lf 106115691421857)) (lf 122610379350227)) (node (node (lf 84628054252200188107210760) (lf 139104060407996) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11363464596172608782372) (lf 14362001413) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 98530627489893313900199942) (lf 122610245099679)) (node (node (lf 6375596059) (lf 3277077) (lf 6375596059) (lf 6375596059)) (node (lf 106115288719541) (lf 13422362641) (lf 106115288719541) (lf 106115288719541)) (lf 6241787981) (lf 108203214782563297027211302))) (node (node (node (lf 1417349) (lf 132507057823949) (lf 1417349) (lf 1417349)) (node (lf 1035923583015338118) (lf 3375433) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 35738356244527) (lf 126456320278586) (lf 35738356244527) (lf 35738356244527)) (lf 12544200349672429731860)) (node (node (lf 117108257235091) (lf 1007667) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 3424627) (lf 12819226795) (lf 12819226795)) (lf 5033730115) (lf 51133398294605)) (node (node (lf 32437673615379) (lf 8523849841) (lf 32437673615379) (lf 32437673615379)) (node (lf 846777897163456660) (lf 139271) (lf 846777897163456660) (lf 846777897163456660)) (lf 8486466157489772093574) (lf 1859683)) (node (node (lf 35736342732825) (lf 3211553) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638710399003) (lf 16912449553) (lf 34638710399003) (lf 34638710399003)) (lf 1695823) (lf 57731273498665)))) (node (node (node (node (lf 1597575) (lf 136905372803303) (lf 1597575) (lf 1597575)) (node (lf 6644129827) (lf 3260715) (lf 6644129827) (lf 6644129827)) (node (lf 102816351084699) (lf 12214255656) (lf 102816351084699) (lf 102816351084699)) (lf 16040714439)) (node (node (lf 1695903) (lf 16175194287) (lf 1695903) (lf 1695903)) (node (lf 11611234467) (lf 3359063) (lf 11611234467) (lf 11611234467)) (node (lf 140200686117047) (lf 131954818023496) (lf 140200686117047) (lf 140200686117047)) (lf 103367511432038939215052822)) (node (node (lf 47832447049751) (lf 8121147497) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466419) (lf 3383707) (lf 1466419) (lf 1466419)) (lf 55530505183301) (lf 16980353237)) (node (node (lf 1286173) (lf 3326211) (lf 1286173) (lf 1286173)) (node (lf 105015642742935) (lf 14362001415) (lf 105015642742935) (lf 105015642742935)) (lf 114912455614601) (lf 57731139018789))) (node (node (node (lf 188423) (lf 16040878283) (lf 188423) (lf 188423)) (node (lf 55528357437477) (lf 3473719) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738221977629) (lf 109963242962996) (lf 35738221977629) (lf 35738221977629)) (lf 5704933443)) (node (node (lf 1812127763) (lf 7584210993) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 3514795) (lf 7315365933) (lf 7315365933)) (node (lf 1581121) (lf 136353804124246) (lf 1581121) (lf 1581121)) (lf 66526426882073)) (node (node (lf 7896026205551489900678) (lf 8523833403) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282388627) (lf 12080021509) (lf 12282388627) (lf 12282388627)) (lf 8412634141899923931268) (lf 12913288357382309134366)) (node (node (lf 12684894365) (lf 3326221) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136281) (lf 10200743953) (lf 66524279136281) (lf 66524279136281)) (lf 120410282221763) (lf 1062977070778040516))) (node (node (node (lf 630801) (lf 13429734148748914294828) (lf 630801) (lf 630801)) (node (lf 30239724216359) (lf 3440961) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115557138589) (lf 125356540198966) (lf 106115557138589) (lf 106115557138589)) (lf 8043744303020015894674)) (node (node (lf 46730922074131) (lf 1085498367919587536) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 3309933) (lf 7449485359) (lf 7449485359)) (node (lf 106115557171377) (lf 138553901154406) (lf 106115557171377) (lf 106115557171377)) (lf 121510733439131)) (node (node (lf 101715094462601) (lf 8523735135) (lf 101715094462601) (lf 101715094462601)) (node (lf 11363464596172608667668) (lf 15301640197) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 118210990497987) (lf 140202699579551)) (node (node (lf 10805829787) (lf 3277079) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184567) (lf 14362001425) (lf 136902151184567) (lf 136902151184567)) (lf 7315628109) (lf 131407277777063))) (node (node (node (lf 1679533) (lf 139104127590605) (lf 1679533) (lf 1679533)) (node (lf 31338833174565) (lf 3490121) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823350956087) (lf 139650460008506) (lf 69823350956087) (lf 69823350956087)) (lf 121510330785941)) (node (node (lf 99516339658901) (lf 13651140118577370775602) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 3252619) (lf 16040583343) (lf 16040583343)) (lf 13356277955) (lf 68725718605853)) (node (node (lf 10404368998033204142098) (lf 8523751489) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 65424767508503) (lf 10200743943) (lf 65424767508503) (lf 65424767508503)) (lf 40136939708425) (lf 6913024067)) (node (node (lf 106113677910169) (lf 3178789) (lf 106113677910169) (lf 106113677910169)) (node (lf 67624193450011) (lf 10200875032) (lf 67624193450011) (lf 67624193450011)) (lf 7449747535) (lf 66527500755017))))) (node (node (node (node (node (lf 286725) (lf 62129454227497) (lf 286725) (lf 286725)) (node (lf 12953329821) (lf 3227943) (lf 12953329821) (lf 12953329821)) (node (lf 94905178115550791936065562) (lf 109961363914776) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 7449731143)) (node (node (lf 385055) (lf 62129856897103) (lf 385055) (lf 385055)) (node (lf 89464347790445215167578120) (lf 3359055) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 69823216705567) (lf 125357211287616) (lf 69823216705567) (lf 69823216705567)) (lf 117112082825364)) (node (node (lf 7822122132367603810436) (lf 8523817079) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416605737) (lf 3473785) (lf 35737416605737) (lf 35737416605737)) (lf 14161600707) (lf 12839492372788570325020)) (node (node (lf 120407060603027) (lf 1729451534465237056) (lf 120407060603027) (lf 120407060603027)) (node (lf 65424633159703) (lf 12080701492) (lf 65424633159703) (lf 65424633159703)) (lf 57729259970569) (lf 15369789635))) (node (node (node (lf 1089541) (lf 136904835899593) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 3260721) (lf 11476983971) (lf 11476983971)) (node (lf 846779546229620890) (lf 14362001448) (lf 846779546229620890) (lf 846779546229620890)) (lf 132505178595533)) (node (node (lf 270353) (lf 140203907735727) (lf 270353) (lf 270353)) (node (lf 12550758563) (lf 3539287) (lf 12550758563) (lf 12550758563)) (node (lf 140200551866551) (lf 119860995244116) (lf 140200551866551) (lf 140200551866551)) (lf 122609976533143)) (node (node (lf 118207768879251) (lf 13872496543862660726840) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959873587) (lf 57349) (lf 3959873587) (lf 3959873587)) (lf 112713432342723) (lf 139103053717661)) (node (node (lf 4093911069) (lf 3514795) (lf 4093911069) (lf 4093911069)) (node (lf 855784546461073558) (lf 15301927012) (lf 855784546461073558) (lf 855784546461073558)) (lf 936859236700815496) (lf 13134568224772871192612))) (node (node (node (lf 1368199) (lf 130857723248810) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 3391803) (lf 99517413499043) (lf 99517413499043)) (node (lf 95509714830349899919622172) (lf 126455917625396) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 6107586627)) (node (node (lf 10403094675) (lf 111225344864161882050265136) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 3457381) (lf 11879686309) (lf 11879686309)) (node (lf 4362592289) (lf 131956025983066) (lf 4362592289) (lf 4362592289)) (lf 1794139)) (node (node (lf 48930482233367) (lf 8389369917) (lf 48930482233367) (lf 48930482233367)) (node (lf 33538930286643) (lf 12483338298) (lf 33538930286643) (lf 33538930286643)) (lf 47833655337027) (lf 14967038159)) (node (node (lf 8117414157133615939732) (lf 3293455) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279119913) (lf 12080783412) (lf 66524279119913) (lf 66524279119913)) (lf 14698537163) (lf 1892455))) (node (node (node (lf 630813) (lf 16175177901) (lf 630813) (lf 630813)) (node (lf 88858040197222780681601030) (lf 3195205) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139100905971869) (lf 139650191573046) (lf 139100905971869) (lf 139100905971869)) (lf 51132995624981)) (node (node (lf 46731190542357) (lf 1085497268139327664) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 3309935) (lf 7449468967) (lf 7449468967)) (node (lf 869299194305118384) (lf 138555109113976) (lf 869299194305118384) (lf 869299194305118384)) (lf 120410684874907)) (node (node (lf 828746454143238280) (lf 140203773386943) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916265447573) (lf 16107217008) (lf 103916265447573) (lf 103916265447573)) (lf 118211393151171) (lf 14832771233)) (node (node (lf 12819095707) (lf 3522841) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184537) (lf 15302008932) (lf 136902151184537) (lf 136902151184537)) (lf 14027432133) (lf 8781695141208057757862)))) (node (node (node (node (lf 548899) (lf 66528037642313) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 3424553) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559963) (lf 125354526933016) (lf 105016045559963) (lf 105016045559963)) (lf 14027448519)) (node (node (lf 1302673) (lf 69826438291535) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 3342673) (lf 1400875) (lf 1400875)) (node (lf 96114251527134608588390430) (lf 138551351017536) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 48934106587159)) (node (node (lf 1237015) (lf 8523800679) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 3219847) (lf 132503030849709) (lf 132503030849709)) (lf 8338874188302428700867) (lf 14832853149)) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (node (lf 93696104730989123407757334) (lf 12483354682) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 99135754491495030974873608) (lf 15504007331))) (node (node (node (lf 565253) (lf 1117020816129425608) (lf 565253) (lf 565253)) (node (lf 15235113123) (lf 3424565) (lf 15235113123) (lf 15235113123)) (node (lf 68723839311931) (lf 16107044904) (lf 68723839311931) (lf 68723839311931)) (lf 14027432137)) (node (node (lf 1319057) (lf 17114718415) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 3490139) (lf 3020251173) (lf 3020251173)) (node (lf 140200551833759) (lf 136353669906516) (lf 140200551833759) (lf 140200551833759)) (lf 122060220711062)) (node (node (lf 100615985488019) (lf 16712007864) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959840787) (lf 139269) (lf 3959840787) (lf 3959840787)) (lf 125907840311491) (lf 69825364451415)) (node (node (lf 6241624093) (lf 3211529) (lf 6241624093) (lf 6241624093)) (node (lf 31339772813337) (lf 16107233392) (lf 31339772813337) (lf 31339772813337)) (lf 1044949476249731208) (lf 128108474425509))) (node (node (node (lf 79790579942186610048679940) (lf 1941613) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 810742502000967812) (lf 3195197) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 139101174472891) (lf 139650057355316) (lf 139101174472891) (lf 139101174472891)) (lf 14295916739)) (node (node (lf 12013723795) (lf 132507192074449) (lf 12013723795) (lf 12013723795)) (node (lf 15906218149) (lf 3408231) (lf 15906218149) (lf 15906218149)) (node (lf 96716463925156082222497824) (lf 126459138850916) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 104576584825608357357961242)) (node (node (lf 84626873552489231146975240) (lf 16980476124) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 29140480991253) (lf 13422862408) (lf 29140480991253) (lf 29140480991253)) (lf 56630687899719) (lf 17114587295)) (node (node (lf 4228128799) (lf 3522835) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023577) (lf 12483436602) (lf 66524816023577) (lf 66524816023577)) (lf 5436448843) (lf 108203214782563847118798886))) (node (node (node (lf 1417361) (lf 16980484301) (lf 1417361) (lf 1417361)) (node (lf 127005875298467) (lf 3227975) (lf 127005875298467) (lf 127005875298467)) (node (lf 9298023808193998979228) (lf 117660227125306) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 48933972254741)) (node (node (lf 83418980732527781374738436) (lf 974899) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 3482023) (lf 12819243183) (lf 12819243183)) (lf 869298094524989600) (lf 990912328639266970)) (node (node (lf 32437673631771) (lf 140203706269886) (lf 32437673631771) (lf 32437673631771)) (node (lf 846777897163571348) (lf 16912523388) (lf 846777897163571348) (lf 846777897163571348)) (lf 7896134315035445444742) (lf 122060556337312)) (node (node (lf 14966841503) (lf 3277083) (lf 14966841503) (lf 14966841503)) (node (lf 1116998273120780440) (lf 16107315312) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 15906480325) (lf 62129454243941)))) (node (node (node (node (lf 1597573) (lf 132506789404901) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 3162411) (lf 2886000675) (lf 2886000675)) (node (lf 105015911276715) (lf 138548666662936) (lf 105015911276715) (lf 105015911276715)) (lf 14966972619)) (node (node (lf 1433735) (lf 16175194343) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 3473749) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200686117051) (lf 119860189937736) (lf 140200686117051) (lf 140200686117051)) (lf 103367511432038939215151174)) (node (node (lf 47830836387863) (lf 7986798647) (lf 47830836387863) (lf 47830836387863)) (node (lf 1080961229026328720) (lf 3441021) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 55530505150531) (lf 139103053766861)) (node (node (lf 981886983952629915) (lf 3285391) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015777091751) (lf 13422878792) (lf 105015777091751) (lf 105015777091751)) (lf 114912455614661) (lf 59930162520133))) (node (node (node (lf 1613957) (lf 16040960203) (lf 1613957) (lf 1613957)) (node (lf 55528088969251) (lf 3359031) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723570860077) (lf 100067638165556) (lf 68723570860077) (lf 68723570860077)) (lf 1728595)) (node (node (lf 1543675923) (lf 9372026984762097385646) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 3277151) (lf 7315267629) (lf 7315267629)) (node (lf 9371810785588751483038) (lf 125358687682646) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 48934106603545)) (node (node (lf 6715326495144419672198) (lf 8389615707) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 10201636888) (lf 12148170899) (lf 12148170899)) (lf 125908377215173) (lf 69825364418639)) (node (node (lf 12684861595) (lf 3244301) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023607) (lf 16912539772) (lf 66524816023607) (lf 66524816023607)) (lf 113813212455107) (lf 130307766132901))) (node (node (node (lf 900799099506311300) (lf 68727060930605) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1368103) (lf 3277119) (lf 1368103) (lf 1368103)) (node (lf 139100906021037) (lf 116560447045686) (lf 139100906021037) (lf 139100906021037)) (lf 14430134419)) (node (node (lf 7748434236364146507923) (lf 132507057856689) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 3539303) (lf 3288719403) (lf 3288719403)) (node (lf 106115691389105) (lf 139653278580836) (lf 106115691389105) (lf 106115691389105)) (lf 122610379350219)) (node (node (lf 84628054252200188107194376) (lf 139104060407996) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11363464596172608782356) (lf 14362386518) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 98531217785703672605851654) (lf 140202699612367)) (node (node (lf 4228112407) (lf 3162391) (lf 4228112407) (lf 4228112407)) (node (lf 101717107974297) (lf 13422960712) (lf 101717107974297) (lf 101717107974297)) (lf 7315529805) (lf 131407277777123))) (node (node (node (lf 1679493) (lf 132507057823917) (lf 1679493) (lf 1679493)) (node (lf 1035927981061849222) (lf 3408201) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823350956091) (lf 131953878499386) (lf 69823350956091) (lf 69823350956091)) (lf 12544182333624451366932)) (node (node (lf 99516339626131) (lf 811091) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 3473779) (lf 16040452267) (lf 16040452267)) (lf 6644342851) (lf 68725718605909)) (node (node (lf 50031738740763) (lf 8523849793) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 1187847) (lf 1499191) (lf 1499191)) (lf 8486466157489704943750) (lf 6913040483)) (node (node (lf 10625473221738958618640) (lf 3244321) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 33539064487963) (lf 16912621692) (lf 33539064487963) (lf 33539064487963)) (lf 5436465227) (lf 66528037642343)))) (node (node (node (node (lf 1335443) (lf 132506789404873) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 3309867) (lf 11208532131) (lf 11208532131)) (node (lf 7010609527555859234970) (lf 12482723880) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16040845519)) (node (node (lf 1695919) (lf 140203907735783) (lf 1695919) (lf 1695919)) (node (lf 12550774955) (lf 3408215) (lf 12550774955) (lf 12550774955)) (node (lf 140200686117039) (lf 136352864600136) (lf 140200686117039) (lf 140200686117039)) (lf 103367511432038389123694614)) (node (node (lf 84022336846697872777953286) (lf 8121147481) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 3408255) (lf 3691421747) (lf 3691421747)) (lf 55531042054213) (lf 14832803997)) (node (node (lf 2214830107) (lf 3350935) (lf 2214830107) (lf 2214830107)) (node (lf 855785096552530086) (lf 14362402902) (lf 855785096552530086) (lf 855785096552530086)) (lf 128107132035269) (lf 59930162274341))) (node (node (node (lf 319495) (lf 16040878251) (lf 319495) (lf 319495)) (node (lf 55528894308389) (lf 3506487) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723839311925) (lf 116560312827956) (lf 68723839311925) (lf 68723839311925)) (lf 5704933395)) (node (node (lf 3422740499) (lf 7584194665) (lf 3422740499) (lf 3422740499)) (node (lf 11879686315) (lf 3342691) (lf 11879686315) (lf 11879686315)) (node (lf 35738356260913) (lf 138552827412566) (lf 35738356260913) (lf 35738356260913)) (lf 66526426865737)) (node (node (lf 7896026205551422750854) (lf 8255135803) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824099) (lf 12080685108) (lf 12550824099) (lf 12550824099)) (lf 8412670170696942895236) (lf 14967070935)) (node (node (lf 14832378013) (lf 3162383) (lf 14832378013) (lf 14832378013)) (node (lf 35737953542185) (lf 10201735192) (lf 35737953542185) (lf 35737953542185)) (lf 13758980291) (lf 1062977070778040484))) (node (node (node (lf 237573) (lf 13429788193594314162220) (lf 237573) (lf 237573)) (node (lf 56628003282983) (lf 3473729) (lf 56628003282983) (lf 56628003282983)) (node (lf 139101174472885) (lf 126456051843126) (lf 139101174472885) (lf 139101174472885)) (lf 1744981)) (node (node (lf 29139004465171) (lf 1085498367919587504) (lf 29139004465171) (lf 29139004465171)) (node (lf 3154468903) (lf 3342701) (lf 3154468903) (lf 3154468903)) (node (lf 106115557171361) (lf 139653412798566) (lf 106115557171361) (lf 106115557171361)) (lf 121510733373595)) (node (node (lf 101715631349909) (lf 8523735103) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916265447603) (lf 15301910628) (lf 103916265447603) (lf 103916265447603)) (lf 127007083520195) (lf 9371950412022486253726)) (node (node (lf 10805829783) (lf 3375385) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297241) (lf 14362484822) (lf 136901614297241) (lf 136901614297241)) (lf 14027432139) (lf 128108608413863))) (node (node (node (lf 918828892453732484) (lf 139104127590573) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727112241189) (lf 3539273) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576148527) (lf 109964048269376) (lf 34638576148527) (lf 34638576148527)) (lf 117112149942421)) (node (node (lf 117108525703317) (lf 1859795) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 3375481) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13624713411) (lf 68725718556749)) (node (node (lf 87421711769747) (lf 8389599345) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638307680279) (lf 10201653272) (lf 34638307680279) (lf 34638307680279)) (lf 48933703852103) (lf 6913024035)) (node (node (lf 10805829785) (lf 3227941) (lf 10805829785) (lf 10805829785)) (node (lf 32439015923739) (lf 98966247473176) (lf 32439015923739) (lf 32439015923739)) (lf 5302214727) (lf 66527500754985))))) (node (node (node (node (node (lf 548869) (lf 66527500738633) (lf 548869) (lf 548869)) (node (lf 12953329817) (lf 3260711) (lf 12953329817) (lf 12953329817)) (node (lf 94905178124557991190806554) (lf 116558433779736) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 7449862223)) (node (node (lf 647199) (lf 62129856897071) (lf 647199) (lf 647199)) (node (lf 89464347826474012186542088) (lf 3178833) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 69823216672815) (lf 126456722931776) (lf 69823216672815) (lf 69823216672815)) (lf 990909030104334484)) (node (node (lf 7822230218758660702340) (lf 8121147495) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446953) (lf 3506553) (lf 62126769446953) (lf 62126769446953)) (lf 15235342531) (lf 14832853205)) (node (node (lf 120409073885339) (lf 3162371) (lf 120409073885339) (lf 120409073885339)) (node (lf 93696104730989123407855654) (lf 12214255623) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 48933703852041) (lf 15369789603))) (node (node (node (lf 73733) (lf 136905372803273) (lf 73733) (lf 73733)) (node (lf 12013854883) (lf 3309873) (lf 12013854883) (lf 12013854883)) (node (lf 855786745484361882) (lf 14630469672) (lf 855786745484361882) (lf 855786745484361882)) (lf 14027448521)) (node (node (lf 401425) (lf 17114718439) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 3359067) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 140200551866543) (lf 125358553464916) (lf 140200551866543) (lf 140200551866543)) (lf 122060220809414)) (node (node (lf 100615985504407) (lf 2040040) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691405347) (lf 1105925) (lf 3691405347) (lf 3691405347)) (lf 117111478853827) (lf 9298154428528259072156)) (node (node (lf 6241394717) (lf 3547567) (lf 6241394717) (lf 6241394717)) (node (lf 1515577) (lf 15435874311) (lf 1515577) (lf 1515577)) (lf 8560226109437932765320) (lf 13134568226422339960868))) (node (node (node (lf 1630343) (lf 130857723052202) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 3440955) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557187765) (lf 131953475846196) (lf 106115557187765) (lf 106115557187765)) (lf 6107586579)) (node (node (lf 12013707411) (lf 132507192107241) (lf 12013707411) (lf 12013707411)) (node (lf 12685025453) (lf 3506533) (lf 12685025453) (lf 12685025453)) (node (lf 35738221944865) (lf 136354072559706) (lf 35738221944865) (lf 35738221944865)) (lf 52233044189211)) (node (node (lf 48929945346057) (lf 68726792364093) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339638579237) (lf 12885426181) (lf 31339638579237) (lf 31339638579237)) (lf 56629748359235) (lf 17114587351)) (node (node (lf 1302559) (lf 3326223) (lf 1302559) (lf 1302559)) (node (lf 66524279119897) (lf 12214255633) (lf 66524279119897) (lf 66524279119897)) (lf 14698504387) (lf 57731273482311))) (node (node (node (lf 630829) (lf 16980484325) (lf 630829) (lf 630829)) (node (lf 88859811120685952352403462) (lf 3342661) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7084401006900703232156) (lf 105565599039546) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 46734814781461)) (node (node (lf 46732801155093) (lf 1007735) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 3342703) (lf 7449600047) (lf 7449600047)) (node (lf 869299194305118368) (lf 139654620758136) (lf 869299194305118368) (lf 869299194305118368)) (lf 999920078253867210)) (node (node (lf 828750302635278472) (lf 17114710238) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 101716973625493) (lf 16643981317) (lf 101716973625493) (lf 101716973625493)) (lf 127007486173379) (lf 14899970256)) (node (node (lf 14966579355) (lf 3162395) (lf 14966579355) (lf 14966579355)) (node (lf 864792845495992472) (lf 15435874321) (lf 864792845495992472) (lf 864792845495992472)) (lf 14832771277) (lf 1044962122311188646)))) (node (node (node (node (lf 9518817198302440767492) (lf 66528037642281) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2885984291) (lf 3457321) (lf 2885984291) (lf 2885984291)) (node (lf 103916399648939) (lf 126454038577176) (lf 103916399648939) (lf 103916399648939)) (lf 14966989007)) (node (node (lf 1433745) (lf 69826438291503) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 3375445) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 106115691405495) (lf 139650862661696) (lf 106115691405495) (lf 106115691405495)) (lf 52232775720983)) (node (node (lf 30238247673875) (lf 8523800663) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607919) (lf 3375485) (lf 132504104607919) (lf 132504104607919)) (lf 1613893) (lf 121510733455565)) (node (node (lf 120409073868947) (lf 3227907) (lf 120409073868947) (lf 120409073868947)) (node (lf 93696104730988573316399126) (lf 12885426183) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 99135754527523827993837576) (lf 1859779))) (node (node (node (lf 1122437) (lf 1117024664621465800) (lf 1122437) (lf 1122437)) (node (lf 8338730055520019054755) (lf 3473717) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 33539064504365) (lf 16643981352) (lf 33539064504365) (lf 33539064504365)) (lf 16174948557)) (node (node (lf 1450129) (lf 17114718383) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 3195229) (lf 7315234859) (lf 7315234859)) (node (lf 7084410014100092207262) (lf 138552693194836) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 999917328870719638)) (node (node (lf 118208171532435) (lf 16712007864) (lf 118208171532435) (lf 118208171532435)) (node (lf 12282405043) (lf 1187845) (lf 12282405043) (lf 12282405043)) (lf 125908377182403) (lf 52232909938719)) (node (node (lf 85837127663781805736280084) (lf 3227913) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279136309) (lf 16643981319) (lf 66524279136309) (lf 66524279136309)) (lf 1663051) (lf 130307497681093))) (node (node (node (lf 79791760533807327459983364) (lf 68727060930661) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1026915284114751620) (lf 3277117) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 103916399665325) (lf 102266795671606) (lf 103916399665325) (lf 103916399665325)) (lf 14295916691)) (node (node (lf 14161207443) (lf 132507192074417) (lf 14161207443) (lf 14161207443)) (node (lf 15906349229) (lf 3424615) (lf 15906349229) (lf 15906349229)) (node (lf 106115691421881) (lf 131956697071716) (lf 106115691421881) (lf 106115691421881)) (lf 104576584816600607743361050)) (node (node (lf 84628054252200188107210772) (lf 16980476092) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339638464533) (lf 14227767301) (lf 31339638464533) (lf 31339638464533)) (lf 56630687883331) (lf 122610245099727)) (node (node (lf 6375612447) (lf 3178773) (lf 6375612447) (lf 6375612447)) (node (lf 66524279021593) (lf 12885426193) (lf 66524279021593) (lf 66524279021593)) (lf 7315497035) (lf 108203214755541699262988326))) (node (node (node (lf 1679505) (lf 16980484269) (lf 1679505) (lf 1679505)) (node (lf 127005875364007) (lf 3260743) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564735) (lf 119859250413626) (lf 1564735) (lf 1564735)) (lf 51132995510293)) (node (node (lf 86321931657363) (lf 1007715) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 3359091) (lf 16040468655) (lf 16040468655)) (lf 1597507) (lf 999919527894007962)) (node (node (lf 32437539397651) (lf 140203706269886) (lf 32437539397651) (lf 32437539397651)) (node (lf 828761849185206420) (lf 17046683653) (lf 828761849185206420) (lf 828761849185206420)) (lf 8486430125394151096454) (lf 14899871904)) (node (node (lf 8191210140627843104918) (lf 3440925) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1116998273120764056) (lf 16643981329) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 15906611405) (lf 66527500755045)))) (node (node (node (node (lf 1204359) (lf 136904835916005) (lf 1204359) (lf 1204359)) (node (lf 3422871587) (lf 3195179) (lf 3422871587) (lf 3422871587)) (node (lf 105015911276699) (lf 139648178307096) (lf 105015911276699) (lf 105015911276699)) (lf 16040714443)) (node (node (lf 1695879) (lf 17114734831) (lf 1695879) (lf 1695879)) (node (lf 11745468587) (lf 3490133) (lf 11745468587) (lf 11745468587)) (node (lf 106115691372719) (lf 125357748158536) (lf 106115691372719) (lf 106115691372719)) (lf 103367511432038939215151126)) (node (node (lf 47832447000599) (lf 7986667575) (lf 47832447000599) (lf 47832447000599)) (node (lf 1080969475564880016) (lf 3473789) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 55531042021443) (lf 139103053766813)) (node (node (lf 981886983818403986) (lf 3293443) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015777091735) (lf 14227767303) (lf 105015777091735) (lf 105015777091735)) (lf 128106595147973) (lf 59930162520101))) (node (node (node (lf 1105927) (lf 16040960171) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 3408183) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570860061) (lf 102266661453876) (lf 68723570860061) (lf 68723570860061)) (lf 5839167571)) (node (node (lf 1812111379) (lf 1974385) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 3318163) (lf 4094009381) (lf 4094009381)) (node (lf 9371810785588483047582) (lf 126458199326806) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 66526426882121)) (node (node (lf 7895918115861830975622) (lf 8389615675) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550856883) (lf 327685) (lf 12550856883) (lf 12550856883)) (lf 125908377247941) (lf 69825364418591)) (node (node (lf 14832345243) (lf 3260685) (lf 14832345243) (lf 14832345243)) (node (lf 31339772715033) (lf 17046683655) (lf 31339772715033) (lf 31339772715033)) (lf 120410416455883) (lf 128108474179749))) (node (node (node (lf 237585) (lf 68726792429645) (lf 237585) (lf 237585)) (node (lf 30239321546787) (lf 3350935) (lf 30239321546787) (lf 30239321546787)) (node (lf 139100906021021) (lf 117659958689846) (lf 139100906021021) (lf 139100906021021)) (lf 14698569923)) (node (node (lf 1220629) (lf 132507057660081) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 3178861) (lf 3288719399) (lf 3288719399)) (node (lf 106115691389089) (lf 131956831289446) (lf 106115691389089) (lf 106115691389089)) (lf 122610379350171)) (node (node (lf 101715094462613) (lf 139104060407996) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363446580124630417428) (lf 14630469637) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 98531217821735768159698950) (lf 140202699612319)) (node (node (lf 6375596055) (lf 3211543) (lf 6375596055) (lf 6375596055)) (node (lf 136901614297269) (lf 14227767313) (lf 136901614297269) (lf 136901614297269)) (lf 6241755205) (lf 128108608643271))) (node (node (node (lf 1417373) (lf 139104396091597) (lf 1417373) (lf 1417373)) (node (lf 1035927981531652230) (lf 3424585) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 35738356211759) (lf 136351925076026) (lf 35738356211759) (lf 35738356211759)) (lf 12544200348022960848916)) (node (node (lf 117108525670547) (lf 811059) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 3506547) (lf 12819226791) (lf 12819226791)) (lf 6644392003) (lf 51133398294557)) (node (node (lf 50031738707987) (lf 8523817073) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638441930775) (lf 1105937) (lf 34638441930775) (lf 34638441930775)) (lf 1646665) (lf 6778806339)) (node (node (lf 10625612834976808796176) (lf 3277089) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 33539064422427) (lf 17046683665) (lf 33539064422427) (lf 33539064422427)) (lf 5436465223) (lf 62129454243913)))) (node (node (node (node (lf 1597587) (lf 136904835915977) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 3178801) (lf 11476967587) (lf 11476967587)) (node (lf 855787295844221098) (lf 12885426216) (lf 855787295844221098) (lf 855787295844221098)) (lf 8781650092566125297862)) (node (node (lf 927837191354318982) (lf 132507192058063) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 3424599) (lf 102816082649251) (lf 102816082649251)) (node (lf 140200686117023) (lf 138551887888456) (lf 140200686117023) (lf 140200686117023)) (lf 122609976631495)) (node (node (lf 84023517438318590189256710) (lf 8121147449) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 3441023) (lf 3959857203) (lf 3959857203)) (lf 55531042086981) (lf 16980353229)) (node (node (lf 1946378261) (lf 3416479) (lf 1946378261) (lf 1946378261)) (node (lf 855785096552530070) (lf 14630469639) (lf 855785096552530070) (lf 855785096552530070)) (lf 128106595131529) (lf 13134568226422340206660))) (node (node (node (lf 581639) (lf 16040681643) (lf 581639) (lf 581639)) (node (lf 55528894341157) (lf 3522871) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570810925) (lf 117659824472116) (lf 68723570810925) (lf 68723570810925)) (lf 6107619411)) (node (node (lf 5570256915) (lf 7584194641) (lf 5570256915) (lf 5570256915)) (node (lf 11611234469) (lf 3375461) (lf 11611234469) (lf 11611234469)) (node (lf 4362592317) (lf 139652339056726) (lf 4362592317) (lf 4362592317)) (lf 48933972287513)) (node (node (lf 1253401) (lf 2072701) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 12214255621) (lf 12550824083) (lf 12550824083)) (lf 8412670172895966150788) (lf 14967070927)) (node (node (lf 12684861589) (lf 3211535) (lf 12684861589) (lf 12684861589)) (node (lf 35737953542169) (lf 327697) (lf 35737953542169) (lf 35737953542169)) (lf 14698520779) (lf 1044961022799544484))) (node (node (node (lf 368645) (lf 16175177957) (lf 368645) (lf 368645)) (node (lf 56628540153895) (lf 3547567) (lf 56628540153895) (lf 56628540153895)) (node (lf 139101174472877) (lf 131953610063926) (lf 139101174472877) (lf 139101174472877)) (lf 48933972369477)) (node (node (lf 46731190509587) (lf 8892402629997261095088) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243499) (lf 3211631) (lf 4228243499) (lf 4228243499)) (node (lf 106115557105825) (lf 136355548954736) (lf 106115557105825) (lf 106115557105825)) (lf 122610245066955)) (node (node (lf 6789122479188201341064) (lf 8523604031) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973740181) (lf 15435874309) (lf 101716973740181) (lf 101716973740181)) (lf 118211393167559) (lf 14967087313)) (node (node (lf 12819112095) (lf 3408153) (lf 12819112095) (lf 12819112095)) (node (lf 106115288703129) (lf 14630469649) (lf 106115288703129) (lf 106115288703129)) (lf 13758980293) (lf 127008828350631))) (node (node (node (lf 253969) (lf 9298240007367613317292) (lf 253969) (lf 253969)) (node (lf 31338833174537) (lf 3162443) (lf 31338833174537) (lf 31338833174537)) (node (lf 34638576148511) (lf 116561118134336) (lf 34638576148511) (lf 34638576148511)) (lf 121510330671253)) (node (node (lf 117110136316053) (lf 1859763) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 3408249) (lf 1450033) (lf 1450033)) (lf 14161584323) (lf 68725718556701)) (node (node (lf 102815008792731) (lf 8389599297) (lf 102815008792731) (lf 102815008792731)) (node (lf 30239992635415) (lf 327687) (lf 30239992635415) (lf 30239992635415)) (lf 44535120453641) (lf 13060754226330580041762)) (node (node (lf 12953329823) (lf 3309861) (lf 12953329823) (lf 12953329823)) (node (lf 94902964506261946789871642) (lf 100065759117336) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 6375989323) (lf 57731273269289))))) (node (node (node (node (node (lf 286739) (lf 66527500738601) (lf 286739) (lf 286739)) (node (lf 7084274890716363292816) (lf 3375401) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105016045559987) (lf 117657945423896) (lf 105016045559987) (lf 105016045559987)) (lf 100949364644900102929465414)) (node (node (lf 647215) (lf 69826572574799) (lf 647215) (lf 647215)) (node (lf 89464347826477860678582280) (lf 3211601) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 69823216672799) (lf 131954281152576) (lf 69823216672799) (lf 69823216672799)) (lf 120960574849172)) (node (node (lf 7822230220957683957892) (lf 8121147479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91882494649641645491191824) (lf 3539321) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 14161633475) (lf 14832853197)) (node (node (lf 102815008776339) (lf 3187075) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730989123407855638) (lf 12214919222) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 99135754527527676485877828) (lf 1892579))) (node (node (node (lf 172037) (lf 1117024664621465828) (lf 172037) (lf 172037)) (node (lf 15235080355) (lf 3375413) (lf 15235080355) (lf 15235080355)) (node (lf 1548349) (lf 15301640232) (lf 1548349) (lf 1548349)) (lf 132505178595529)) (node (node (lf 663569) (lf 16040911055) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 3391835) (lf 1417261) (lf 1417261)) (node (lf 140200551866527) (lf 126458065109076) (lf 140200551866527) (lf 140200551866527)) (lf 122060220809366)) (node (node (lf 118208171548823) (lf 16712007864) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691405331) (lf 1089543) (lf 3691405331) (lf 3691405331)) (lf 125907571876035) (lf 1826911)) (node (node (lf 4093878293) (lf 3383707) (lf 4093878293) (lf 4093878293)) (node (lf 35737953558581) (lf 15436144742) (lf 35737953558581) (lf 35737953558581)) (lf 1044945627757707400) (lf 130307766132963))) (node (node (node (lf 1122313) (lf 129757540335786) (lf 1122313) (lf 1122313)) (node (lf 125906229436579) (lf 3522875) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557187757) (lf 136351522422836) (lf 106115557187757) (lf 106115557187757)) (lf 14430150867)) (node (node (lf 14161191059) (lf 132507192107217) (lf 14161191059) (lf 14161191059)) (node (lf 15906250925) (lf 3539301) (lf 15906250925) (lf 15906250925)) (node (lf 4362575905) (lf 138553095848026) (lf 4362575905) (lf 4362575905)) (lf 52232909905947)) (node (node (lf 48932092846103) (lf 14020088513050138345532) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339638579221) (lf 12885991488) (lf 31339638579221) (lf 31339638579221)) (lf 47834058006599) (lf 14967038111)) (node (node (lf 2214846491) (lf 3391763) (lf 2214846491) (lf 2214846491)) (node (lf 35737953443865) (lf 12215001142) (lf 35737953443865) (lf 35737953443865)) (lf 981897982156300482) (lf 56631493189671))) (node (node (node (lf 9887797121271134814212) (lf 15906676941) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059360931) (lf 3162439) (lf 100617059360931) (lf 100617059360931)) (node (lf 9298023808194401632412) (lf 109963645616186) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 51133264076869)) (node (node (lf 46732801187861) (lf 974947) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 3408241) (lf 11879702699) (lf 11879702699)) (node (lf 869299194305052832) (lf 139654889193596) (lf 869299194305052832) (lf 869299194305052832)) (lf 999920078253867162)) (node (node (lf 828750302635262088) (lf 17114710206) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 103915996881045) (lf 16644087928) (lf 103915996881045) (lf 103915996881045)) (lf 127008023044291) (lf 122060556337312)) (node (node (lf 12819095703) (lf 3195163) (lf 12819095703) (lf 12819095703)) (node (lf 1116998273120780468) (lf 15436226662) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 15906513101) (lf 1071983720075411622)))) (node (node (node (node (lf 1204357) (lf 62129453998121) (lf 1204357) (lf 1204357)) (node (lf 3422855203) (lf 3506473) (lf 3422855203) (lf 3422855203)) (node (lf 103916399648923) (lf 131951596797976) (lf 103916399648923) (lf 103916399648923)) (lf 16040730831)) (node (node (lf 1695889) (lf 13503521126143398363182) (lf 1695889) (lf 1695889)) (node (lf 1342097980676988962) (lf 3391829) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 106115691405487) (lf 116561655005256) (lf 106115691405487) (lf 106115691405487)) (lf 48934106488855)) (node (node (lf 47830433718291) (lf 8523800631) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607917) (lf 3391869) (lf 132504104607917) (lf 132504104607917)) (lf 46734143692867) (lf 139103053766869)) (node (node (lf 837756402579759250) (lf 3252619) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015777091763) (lf 12886007872) (lf 105015777091763) (lf 105015777091763)) (lf 99135754527527676485877768) (lf 1859747))) (node (node (node (lf 1220741) (lf 1117024664621449416) (lf 1220741) (lf 1220741)) (node (lf 1351717) (lf 3506485) (lf 1351717) (lf 1351717)) (node (lf 33539064504349) (lf 16912449576) (lf 33539064504349) (lf 33539064504349)) (lf 16174948553)) (node (node (lf 1712273) (lf 140203773452495) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 3277149) (lf 3288703013) (lf 3288703013)) (node (lf 9371810785588751548590) (lf 139652204838996) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 48934106603593)) (node (node (lf 118209782145171) (lf 16712007864) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550840499) (lf 1089553) (lf 12550840499) (lf 12550840499)) (lf 117111747322053) (lf 69825364451407)) (node (node (lf 10805813403) (lf 3178765) (lf 10805813403) (lf 10805813403)) (node (lf 35737953558569) (lf 16644104312) (lf 35737953558569) (lf 35737953558569)) (lf 1486230763086635074) (lf 125909316706469))) (node (node (node (lf 79791760605864921497911300) (lf 62129722662989) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1026919682161262724) (lf 3162431) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 103916399665309) (lf 105565330604086) (lf 103916399665309) (lf 103916399665309)) (lf 14698602707)) (node (node (lf 12013756563) (lf 132507191877809) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 3457383) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 106115691421873) (lf 136354743648356) (lf 106115691421873) (lf 106115691421873)) (lf 104576584825607806998102042)) (node (node (lf 84628054252196339615170568) (lf 16980345020) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93089501971846011145191444) (lf 14228168788) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 56630687948871) (lf 140202699612375)) (node (node (lf 2080595991) (lf 3227925) (lf 2080595991) (lf 2080595991)) (node (lf 94300641436780481776779288) (lf 12886089792) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 5436448837) (lf 108203214782563847118569510))) (node (node (node (lf 1286277) (lf 139104396091621) (lf 1286277) (lf 1286277)) (node (lf 819750800901554310) (lf 3342663) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 35738356244535) (lf 125356808634426) (lf 35738356244535) (lf 35738356244535)) (lf 12544200349672429731908)) (node (node (lf 99516071190675) (lf 1007699) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 3391859) (lf 11745452199) (lf 11745452199)) (lf 4765294659) (lf 1810525)) (node (node (lf 50031738724379) (lf 8523849849) (lf 50031738724379) (lf 50031738724379)) (node (lf 846776247694688404) (lf 17046741118) (lf 846776247694688404) (lf 846776247694688404)) (lf 8486466154191170060422) (lf 14765654176)) (node (node (lf 1318945) (lf 3178785) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 16644186232) (lf 1531963) (lf 1531963)) (lf 8707854109071898132676) (lf 57731273498697)))) (node (node (node (node (lf 1335431) (lf 128108608659657) (lf 1335431) (lf 1335431)) (node (lf 6644097059) (lf 3244331) (lf 6644097059) (lf 6644097059)) (node (lf 105015911211163) (lf 12080021544) (lf 105015911211163) (lf 105015911211163)) (lf 14966972615)) (node (node (lf 1433759) (lf 16175194319) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 3539285) (lf 102815948431523) (lf 102815948431523)) (node (lf 106115691372703) (lf 126457259802696) (lf 106115691372703) (lf 106115691372703)) (lf 103367511405016791359471638)) (node (node (lf 47832446984211) (lf 2039929) (lf 47832446984211) (lf 47832446984211)) (node (lf 1080969475564863632) (lf 3359103) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 46734412161093) (lf 14832804045)) (node (node (lf 981886983952621714) (lf 3318163) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101717107859607) (lf 14228185172) (lf 101717107859607) (lf 101717107859607)) (lf 128107132035271) (lf 55531981545509))) (node (node (node (lf 73735) (lf 15906463915) (lf 73735) (lf 73735)) (node (lf 29140078370853) (lf 3424567) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221977645) (lf 105565196386356) (lf 35738221977645) (lf 35738221977645)) (lf 6107603027)) (node (node (lf 3422724115) (lf 7584211053) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 3342687) (lf 7315234853) (lf 7315234853)) (node (lf 9371806279240076607646) (lf 131955757547606) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 48934106505241)) (node (node (lf 7896026202252887867526) (lf 8523833435) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388643) (lf 1089576) (lf 12282388643) (lf 12282388643)) (lf 7822338331541218279556) (lf 12913148743045081579550)) (node (node (lf 10805813397) (lf 3293453) (lf 10805813397) (lf 10805813397)) (node (lf 66524279136297) (lf 17046757502) (lf 66524279136297) (lf 66524279136297)) (lf 13893214411) (lf 130307497435301))) (node (node (node (lf 368657) (lf 68726792429613) (lf 368657) (lf 368657)) (node (lf 56627600613411) (lf 3408193) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115557138605) (lf 119858981978166) (lf 106115557138605) (lf 106115557138605)) (lf 14698569875)) (node (node (lf 29138736029715) (lf 132506789224625) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 3244397) (lf 4228259887) (lf 4228259887)) (node (lf 106115691323553) (lf 136354877866086) (lf 106115691323553) (lf 106115691323553)) (lf 121510733439179)) (node (node (lf 101715631349911) (lf 2089087) (lf 101715631349911) (lf 101715631349911)) (node (lf 11363464594523139899412) (lf 14630821978) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 113812943986883) (lf 140202699579599)) (node (node (lf 6375858207) (lf 3227927) (lf 6375858207) (lf 6375858207)) (node (lf 106115288719513) (lf 14228267092) (lf 106115288719513) (lf 106115288719513)) (lf 7315497029) (lf 131407277777095))) (node (node (node (lf 1679517) (lf 139104396091565) (lf 1679517) (lf 1679517)) (node (lf 8486322024707295297670) (lf 3457353) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356211743) (lf 138550948364346) (lf 35738356211743) (lf 35738356211743)) (lf 12544200349672429617172)) (node (node (lf 117110136283283) (lf 679987) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 3539315) (lf 16040452263) (lf 16040452263)) (lf 97322144410151951708749891) (lf 68725718605901)) (node (node (lf 10404224882845128286226) (lf 8523817025) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339772698647) (lf 1187975) (lf 31339772698647) (lf 31339772698647)) (lf 48933166964805) (lf 6778806307)) (node (node (lf 10805829789) (lf 3293473) (lf 10805829789) (lf 10805829789)) (node (lf 34638576115739) (lf 17046839422) (lf 34638576115739) (lf 34638576115739)) (lf 6376005711) (lf 62129454243881)))) (node (node (node (node (lf 1597603) (lf 136905372803301) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 3211569) (lf 12013838499) (lf 12013838499)) (node (lf 855787295844221082) (lf 13422362664) (lf 855787295844221082) (lf 855787295844221082)) (lf 1712209)) (node (node (lf 1187857) (lf 132507192058031) (lf 1187857) (lf 1187857)) (node (lf 11745452195) (lf 3473751) (lf 11745452195) (lf 11745452195)) (node (lf 105015911309487) (lf 139651399532616) (lf 105015911309487) (lf 105015911309487)) (lf 122609976631447)) (node (node (lf 84023517546408279781031942) (lf 8121032793) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187619) (lf 3211649) (lf 3557187619) (lf 3557187619)) (lf 97926090784102505085681668) (lf 16980353181)) (node (node (lf 4093878299) (lf 3449251) (lf 4093878299) (lf 4093878299)) (node (lf 828762948696850582) (lf 14630838362) (lf 828762948696850582) (lf 828762948696850582)) (lf 128107132035209) (lf 13134568226422340206628))) (node (node (node (lf 1122439) (lf 15235375275) (lf 1122439) (lf 1122439)) (node (lf 88253503491431971867082756) (lf 3211577) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570810909) (lf 119858847760436) (lf 68723570810909) (lf 68723570810909)) (lf 5839151171)) (node (node (lf 82814444134824463330082835) (lf 7584194609) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992683) (lf 3391845) (lf 12684992683) (lf 12684992683)) (node (lf 35738356162593) (lf 125358956118106) (lf 35738356162593) (lf 35738356162593)) (lf 66526426865689)) (node (node (lf 13745439023113) (lf 8389501021) (lf 13745439023113) (lf 13745439023113)) (node (lf 6863008549520194945170) (lf 12214902838) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8412670172896167501956) (lf 17114587355)) (node (node (lf 14832345237) (lf 3244303) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023605) (lf 1187880) (lf 66524816023605) (lf 66524816023605)) (lf 120410416439491) (lf 1062975421309026468))) (node (node (node (lf 630789) (lf 16980517101) (lf 630789) (lf 630789)) (node (lf 56628540137507) (lf 3457347) (lf 56628540137507) (lf 56628540137507)) (node (lf 139101174472861) (lf 136351656640566) (lf 139101174472861) (lf 139101174472861)) (lf 48933972369429)) (node (node (lf 46732801122323) (lf 1085498367919390896) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 3244399) (lf 7449468971) (lf 7449468971)) (node (lf 106115288670369) (lf 138554572243056) (lf 106115288670369) (lf 106115288670369)) (lf 122610245066907)) (node (node (lf 720660063086346376) (lf 69827243663423) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103915996995733) (lf 15436128358) (lf 103915996995733) (lf 103915996995733)) (lf 127007486189767) (lf 14967087265)) (node (node (lf 14966595743) (lf 3473689) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184565) (lf 14630920282) (lf 136902151184565) (lf 136902151184565)) (lf 14832738507) (lf 1071984270166999238))) (node (node (node (lf 385041) (lf 1957999) (lf 385041) (lf 385041)) (node (lf 89462576903014139050622984) (lf 3244363) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 69823216705591) (lf 117660629778496) (lf 69823216705591) (lf 69823216705591)) (lf 120960574963908)) (node (node (lf 117110136348821) (lf 1728691) (lf 117110136348821) (lf 117110136348821)) (node (lf 26941189365801) (lf 3424633) (lf 26941189365801) (lf 26941189365801)) (lf 15235326147) (lf 12839352759550854397980)) (node (node (lf 120407194837147) (lf 8389533761) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307581975) (lf 1105960) (lf 34638307581975) (lf 34638307581975)) (lf 48933166964745) (lf 15504023779)) (node (node (lf 106113677893785) (lf 3162407) (lf 106113677893785) (lf 106113677893785)) (node (lf 94905178124558541550665770) (lf 102264782405656) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 7449731147) (lf 66528037642341))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x28141448a09133a28a46cf8b41066a0e7c1ec8b45098f131c1ac4d9f9b26374459c4d8d863a0d52502cb3d04a6016c595800300022c8c16a8d9f11ca36341328a05011226f44c589e71b4f05dc49d81789b3f094c59e8dc905aa364c59c805b0052009c00180011646367c475891106aa09945138a01134e262c52089e702ee36d41ff4d9f84a62cf46e482d51b262ce402d8b2b000600045918d8d04ca281404489bd1316279c0bb831d1b6a36b41ff8a6b934e2902502cd93167217c45358b45098a28145a0831d1b3e36b447688ef134e2a645648dc2940b0cd450283a29b3f17c45358b45098a12fc6c98b39063a36b458c8dc69b1b016c0008a011316279c0bb81791276372a535cb2d164a0f641d08497092a02724ffc34f028605040148025120e27fc5354a05965a2c94250849f013927fe16a834f022a050c0a081cf16562c8c6d381cf13fe13244838a05134e29b657d8922940b073c02d8b2b00022a646d781791b2e27924ffc2d500062c8c1328d9f13fd0d3e1468253028605040e7810b00b600a4012800300022c8c1a78b3d023e274c4ea89d713b2261c4c5898f1326279c5288a0514da05dc0bc893b1b1a2d946c98b39063a37445138a29134e26745208a0905120b546da8dcb04ca0ffc48584bf0915374618e8dcf8052009c1aa4dcd87b224a26e5c2531b262ce418e8db51b5a269c6e38dc988da12fc1d083d9168936d617e81ef1b69371e17e81ef14820ffc6dac427098a2d141ec84ea9b1b2d440158029004e0094002800316463634474890516ba099404382d50aaa0a245048a0f133a268c5478a790ce616345a68db3969236862b08da29b1b00a40128d8d14d70a241facda114190e0e2c68dab141d0d3e5a8828d04a6050c0a081cf02162cac0158025000a2c8c1be838306fe097412c8b5d1b6a0fd45b28a1916920d3c4768a6b133a29cc6d94a6b805600a40138a29157e0d543d08b3916b220546c88dbc869f0bf45ae81ef00b62cac0158029004e0094002800116460d3c04489bd137e262c4c789e714d605dc2aa858d14e229cc4d3899d148228a46e383fe869f0bf40f78029004e362c5388a73134e26745208a291b920ffc1a78b41167236445a2844507be13aa6e4c2fd03de00a40138dc7884e13145a284eb07be0d5459c4da9902a24921fac10b039e05040a1825304b20e0c12e8db516ba2d441fa8b491b522cac5918da69b57268c53c4da98706050c0a08d8b14ee36864d08d9d9606248a1fdc86512990fd60158029004e36ac2b08afd1b4626745a68a8f157e19cc47987a11b390a3612982db1b4236a412e828d0fd21fec6df428d967a073c14683f507f6050c0a0810b0052009c0128289141228344ce89a114522c0c1a78b391b262d946e2c9051245370e2a786930c0a1f226d4cda1039e0b6c02e8003164636a46e0cb5d04a6050c0a0810b022a0e0c5a88db50fd236dc6dfc92516c936f65a28dbb87be249a6dcc7470ed936de3f4880710222d645a4877f0ac21f926dacb5116ba2cac0158029004a00145918289141a283c4d089a3160629e46d58b491b67362c2c680890aaa26fc6d8caf914d536ae50c8daa9b5f244431e87290a9e1a4a6d6c029004e289c57d834f1672364c6d5c92316c936a61328a01131628541474da1839e36826d3c0891b3e26ea6d2c6370ce5368e32386a89b430b6c02e8003051e284c6cfc9871b1936765ac877f1b37205c3f24d998e8a1db26aac029004e0d3c4918d551451365e4c389ef03e9362e01580251b15365631b8b4c9b270cb41ea839e9b230c145b08d8f903224926c6c9ef00b62cac26481f49b1716342fa85909433158440e87e511f61aa2146c05d00b6000c0008177051a27ac5708a189b130c7421883509b0f0c6c1d4825d06aa1f346c2ca271b072c645644d818bd201ea6bfc51b0f4135f63b9879e9af703dc3404d5d8bbe35726bcc6470d4d35de3de87bb0bd621cc03d4d758f7a1eec2f585369adb18646b64d73854621226b8c2f9113a02726b7c893109135b617c809c9ad70b0403d4d6984a608b26b3c5e10dd535961d387eb11da2394182825d04761f2c6b1c2811ac32b246afcb19140d35762f0894a9ab7129c252809c9ab322844b24d57957e35565888afc9aa7046408b8cfa9aa30e143e58d4f947235365758ace9a9708bc3df4d4981aa0d526a3c41f03d61b9a6a2c18d0dcd350e377894e9a8326845614d3f822a0e1a69ec8ef0a361abc3374d3b874a34e612e83849a6f1a543388d299a522a6269ac413120134ce3aa8753013934c64ce8a2906a534be3c389009a5b22544b34d2b933a2a3c3384d29934e2a32693c24b0f7d34963f489249a17003411e8d0a9a471c4c03d4d2188aa340a68fc33b067a008268ec84310920b342f0807a9a37340c4a64d1985ea08b268bc8ad1156027268ac9bd1363019c4c589b0930b26140064d138f1a17144234d1181be343e0738d0d801a342e0338985161226ba684cb091309341e57d8d05963228ca681c86d10d601ea680c5c30ea61b9267fc32f088a107a67ec5610d4933ee12f826119f300340448989161626f267bc9bd011133d64cf8b1299e713fc27d884099e31944329802099df04a43544ced81fa1a0a675cc4f07923062674cce9199e335c3f58cdc99d333a466587f3199933a63f687ff19a9) (ReplayFast.packedGroup 6 0x14527ca4f093212345b689391681293e5968b25149e2da4499893512622d545a08b6d066a10944b483a305de34ca527cb2d164a293c5a0893912762db45aa896712d222b46994a4f866a112c20f49f780b600046d349979c9e249a3e2c84d0fd635f2002cb45167a07bc02d8b2b000207d44f789f113ee261c4c58997137627945278a67155a2c840bb81790c7a001424c8b6d0e561f145b28d5516d200a47298e271b122ce26aac029004e122c59c831d1cad1f1624c8b6d1c5a07bc24c8b6d121a11b401480270f8a122e5968b25092a125c04e802308b60cb41e884eb06d20e7c161821b049a0c4c138886f0c52204c6b888d8800b2d1459e8029004e00145b283d91c86139459c84271ca60d62002c00516d2382c043c96f16d90016483863d168a2cf402f805b165600a40138b23127a396c59c831d1cb20d541f88a27145e35544d389a315322a9454a8e510e06001439584810d921a4c2fd8088800b24f4483800516462db4245898312d2021c3f9880b0e4e154c3494e5b88b60f442724e598c7a382c5b6872b120e00a40138e150f8b2ce418e8355144e28a44d3899d15322bb458b8afd0d2623e44b089230a821dc43e2887f0fd21f7c5ae4e579ca60d5272ac27f1669391619a839c9c7b130c08a8b3d051a05040b48029004e38f45b28e4516d2389c59c8e5308760d62729c029004a28a44ce8a09124a393e3f48e4e9ca300ac0138e469c8b00a40138e451c4e2ce41aa835906320c742138b411ad72cb40118d6a9c9f0a1459a4e3d9c7a130c08a8b3d165a2c944bb8b6d095212ac04e8e4d8e92392e45589649c9314d403d4e3d898605a40a0828d022a2cf471e8b6d12ee2d940858e43167200a40138e4506b20d5421384290632107c5a04e459c8a2cd2723c6350ce53916514899d141200a401284c904fd390e19683d50739390651682851c7f26845064e3d965a2c944b489670e96345a71dc8f9144e2c645764e0b965a2c944b489670e921d2c04e88b11c162d7271cc74d1c6f170c3764e1d926224dc5b48b550c9e1c2439d86e69bf31d144b44d9190f601ea261cd9108da2d440a18141021600ac0148027004a130c70e8b451c6e2cf41ec8e15073a2ce418c88ff1b6e0d54514899d14e624ac35487e90a8215646fc4e37968a0a340a0837b1c5300a40138025166a38d47148b389c6b0f7c4944e1d96a207bc0858b2d164a38bc5b68e1d1c4538be0e7805b00022c8c239847902ee047c4f38b0b13a9130e6c88b51051a050c0a081cf00b62cac0008b231c5e2d742618e351b2f047c6cb89d29c6b2d9423681ef02d2042c5968b2512122cd41fa87e9101a201c4088b6116b22d243bf85610fbe227c44e809d0e8e07b2719c89b12cd38c62b386ac9c5f2d9414681430282382a716c96f16d138264828e089c571c844a54e0396222c3a6c8cb511c062d9414681430282073c085805b00022c8c6c88b3d023e27544c589e702ee2cd40148027004a389c59c831d1c530d54514899d141234941424e2787aa24a2712cd5f162d388e3a2876d0d4e1aac328860b124a165c2b64da58056009c6d24d9183de2cb46c8890f12262db45ae8e1d8e8a1db435587690c1615842f28925103218c26dece0f1699364670d8b39166a38745ae8dbd070a23d447b8d91168a0f7c71187e9124d388e0158029004a0a14504899d157e1e845ac8e21902a24aa6c8c02b0052009c0128d9104fe2824507899d13462a3c53c86731c3f2d3432386a90a8215845a489250fd216326dec029004a28cc4d38a0704fe0a146c887e91b793876692802b0052009c0128285140e28244d3899d14662b24547838511ea23dc3e686730a82368c5a64e1b8052009c18d8355070a38666828a269c2f124c67f4e05933a2b2a701cb51051a050c0a081cf021600045918e05023e274c4c389ef1c16380c5ae4e15865a0f441ce4e1396c22d24708c62f0ed9383e3238e0d8e8a1a9a701c05b1656380a705c905166a38263fd83f49c0b2cd4484805b1656000470489a714660e14191817713ca261c4f783f50ff638121fac029004a0fd41424e09965a2c940158029004e00945038a8d050a1fa440687fb100e20445b08b5d16b22d243bf85611b461f7c5a6889f113a19cc31b809d0c662d54703c7510d5938165ae8e0383ea3754700c7451bff26046f98b609ba71fe45a487f31ba62d826fac6491be937f644a89649bf717143764df98b1a2d226fbc71f00f537d638286e694632694518428d851a2cd26f9c89b12c937c63ac88a3013937be22e807a9ba707bc6e94ded8ce637ae4d18a949bd315043544de78f4237963398de395862bac5494de1952a377e55c8a2e9bbb2c445474ddb9a8228b26ecc99d151e19cc6ebcb4d0c8e1a9c3a2873b16da24dc5aa4dd592ee2db26e9c62f12ee1db43a28b6c9b972c6458b4dc99aae248a6e3c5490f9136fe3b987a0940b29dc5758b02851b0a343f48a051b7d35ae4a78423129a1c7c2f68d6a940b1fa4129880d0ff6201c5b08b5d140a2d626dbcb2500460ce419b80209b6b2cac0018b23011209944df8a0395f2280a6d6c3d9124d367e129834f16ca1fa4085825d16ba28645a48809101e2d645b08a058efe27fe44987e0869f1fec6db8b5c851b0a3412981430282073c0858029004e00941a78115167a27fc5b28d931672)) (q (ReplayFast.packedGroup 6 0xfce012802702a6277c4d08a0d132e2ce420d89dd133a28a401489bd168a0f645908b4107e60d52590c48d1c89265e01480251b260f541298996869f05a421389d7168210a41a749d7866a128c20f49bd82d225cc5b489bd1682389c59c8429083526f619a8d6b084e114420d8b3887ef045459e86b90d6e051c5b28b4906eb00ac0148025125224941ec87e9104a20744118b35168a2d845ae8b59060a1dcc14487a102832afc5044003800a073c085805b00022c8c5a8814106e6047c4e989d5130e262c54289e702ee000c1ba83f7131f0f3459a43f7804e00940a989dd13be26744d08a29151e29dc6e88b39131e2d1470a849916da25bc4ba83f716d1263e4bb8b6d02d22c8248fc75708e322bc4b243f7965a2c9402f8b2b00560094011832d1c2a0f4422d839f092a125c1b4809d043617c43a18cf10c421ab42a0855d0b122d221f8c5610fbd0dd6001800100b6073c591814106e6047c4ea898b13ce05dc4eb898f137e2d440858b2d164a2cac0148025028e1afc36084c3169a2d245b686471b46158435386170ab22d743a38db7013a0b44044888b06ea11b41fb83f11c5e0e741d18b4507a2094c59c8b3506a21fec7204375965a2c9435f8b4d0c8e1a9c6d186170e8e027439384c316da240c014802712c22c5c4d38a2706ea125470a8d8d16710dd62618b6d12ee2d12001c05b039e0004591814106e6047c4ea898b13ce05dc002810b16ca000c23683f11c862ce41ba8381083700a4013802502a60d641bb89dc86eb042c0a08b65000611b47218b390002016c0e78b2306e6047c4ea898b13ce05dc1f889d7131e26fc5a88b2d164a2cac0148027004a051c1ac8a29133a282449483d9166a2d142388e2f01122db42f88d2505120c145b089671be225a2001cb6500b6073c0008b2302820dcc08f89d51316279c0bb800500060dd41c0c3a512510dee17a809c86eb009c012815313ba26745148dd1069f389c59c400396ca016c0e78001164605041b9811f13aa262c4f38177142a00140a38dcd16ca01740018b451c4e2ce46e8831d0852289c51489a7133a290452b83ff09960b4c147414196a200140e781690216009c0128b3d02822d141a7846d06ea0dfc1c0837b1cea2d9420d815313ba26745148d1708da11fc5a08029004e0d5467f8b38883711b40b4805b1656000459186bf0d82130c5a68b4916da121423f8b4102ee279c4c589bd011217c43238b2d164a00a40138da30d4e15042b085590e8e2d7404e888b08362ce41aa8a27134e2b2448f87ce88372c940118d1f088a106c14e802101ee034a73ace291689279602e805b000205dc4f289871ce729242214e71924a393e01480251c9d399601480271b46249449485410ac21fa441183df16ba2cd45ac8b390ee6361a1bbcb1114510d3e002810b004e00941bc8e6506ee0df4699815313ba27844ce89a314522c146d3834f16c939be3fc8922869f094c491834f166939b63398da50c662d54733c73b0d4d369e01480271ccd34ce6998b6d098636f45b24d339b4e2d9435f86c1169a2d246d185611a65369e1298d55169a1af46d38b489aab00ac01480271af21c9c494892507be1fa46aa8b39166a2d8412e8b5d102a2d641aa8a27145a269c4d08b171586258445b87a486f3042c0148027004a23ac48983791212243c5ae8b6516da396c0a989dd133a28a4733c3551c6a2ce272dce0f1cb5399600281691cca399c735c3a5077224a45b24e6994e62afe5888abe9ccf009c012815313b6269c519838506360c8c59c8b41088a39845b28e671c2e2db2733c025004e054c4ed89a714660e141918b41063225bc6b58b689ccb042c0a38e6116ca1afc3608b4d169239942618b6c9ccb191c7308b65165a008c4b7897516d22d8470d87190c5e2ce43b7867f08b6080c29789551cc721dc03d4e6180520094494892507be1fa459c8b3506360a141c28e5f9a0a281a72ecb051cb32ae44f0414196a2042c0a08e5916a1396e5a686bd16921d1470f4e59965a2c9472d8e5916da130c7078b65169a1af44928b49103a1d1471186ab03ba35b44b24e5b9a2e396671e8e5792ee2d9271ece3d169a1af45a4897916c2394e41289249c7b2c946bc8647124a1aa430b8e2d92e625e45b48b61104a206438c856d09f219fa70fc5610d55382e297867e9b7b37545a486bd1b7937561298da7943234ca57fc4c31ba9267e4cf8afe9ab72c244f24d55903234ce5ae825d1669130e35f8dbc82832cf41d880050216009c012815313b627744ef89a7133a26845198a8f14ee05042618d5b16d225f45b28d5508da00ac01380251a660e1447489130ce6387c5ae4d33965a2c94015802711ee0c8c6994d5b88da12e459e81690056009c5908b6d121e0e1418c88f706360c8c3398b3916822d3422884231af20bc40f584b49a6719cc5a08b4d1ab61d5c6bc44c3821605a426189dd133a2a3c590c02b004e1d147078b4d1b4a19cc33b8b550c661bbc373414193b6269c5198b21028234ca6aac97316d905060b4814116da243c23c838506320c6c1918b391682114420f4d3396d225cc68bcdf916d92c860a084c396da25dc5b2828d93be26845068925166a1fa4014802504ba0a245ae830510322d820a0cb2d164a259c4b487591a2d00160e78169021605040a1828d0986045459e8e3d168a) (ReplayFast.packedGroup 6 0x42c013802513ea050e5b68ab702a607bc3a28143141637fc5ae4a0b920a248c4c087f91c2527d60018e569327021c0018b6514222d141dc8b51165a2c944c98b6d141e2d743a2896512d20be4457849d0139050e0a18afc9327021c0018b65167204445088b45077224245a8813d165a2c9402e805b1656009c01280231a66054c4ba8b6103ea27d44c98a23166a01445058b5d1a860fd412c83071b81350e3f48811169218bc2b085a89a6700ac01389dd133a2a3c4ba896f16c22da422d8d33169a350c33b4d33965a008c32387190d02255407f8e549a2f21d403d4a1196a225dc5b68a1115ff38045ae4ab793ba050e4ce8a8f028516262a0861f0b1129e66d98b5c949f0cbc222836894230ee4507cb351417097470449f78cee369438049c5956e266e044899b1389050e70781431699000e1c08002898b10c42004003810e000c08a8113167a27dc50581ef1c4e2ce40158029004e009449283750fd22d2459a84c505122824507899d134628a45478a7906b2164421d861f16d21dbc37787190cee2d32262c7e90052009c262830506b22d845168819103e26845ae8b59158627924fbcb3d13ee282e6e68b4493ef0094013815313be268453b8a0d167a00ac014892506ea1fa45a48b351b16163414282890602152c6da499791fa210a001c10b16a2000c4cb8b6d126e2d541c1c64f1ccd000e1c08002800b23dc339400396a2021c0858029004e000c5a28e351b9a2ce459e831b13ee2db44878a0b06fe0e0c5a6800506a90e0e6e68b3d005600a401286471cca1aa44928b490a821fa459a8383050927de71a8b391b9a2cf418d802b0052009c4fb8b4d06aa28bc4d18a951b4a19cc5aa86330e9e1a9a4fbce351672373459e831b13ee26845168da6941738d459c8dcd167a0c6c4878e611aaa369c5a68005945e268c54a81428007042c001808716a200145b68997965a2c943a286ab124a25a44b28d6d0fae07747114005932e2d344bc8b61124a1fa44128b49028600ac0138025151a2a3c4d3899d154a277453981530b1a16440f785410c3e1aac354876f0e4e1cec31986ef0009265e3238d790d52185c707899716d927de49287e90c8e1aa42a0802b004a283453b858d16920dd47278dd51679265e4928b251c590fde27c856c869f0c6c1aa414787aa24aa0a1c02b004e39b2043c3f702162d440a1808716ca1afc6eb4087828623c45a8814702160d3c5a28dcd1b4e2cf45148087133a282473844c3831a10920a1cb5102862d944cb84c316892696438807a8987042c2618b6d0d822d2435f89a51699279e22d894e87e70fcc58349a58c8e2cb459280231b461a9c30b8747013a25d44b78b6116d218bc18687190ede19fc101852f0b2a01ec43b88e2932f050c5b2810b15fe2d421f9c28506f32694508414396a2051c1a78b451c6a2ce46e68b3d0636050c1bf8e288287042c0a38e351672050c1bc831b1a6639821a7cb51028e042c1a78b3d07e6265c5b643f39cb60fca4cbc97916c2249440c83f287f32c0450543f39c4e04f4592802306ea2d2435e8b4d0c8e35e435487430ada007427c86830cfe1c6c080434f96a2042c1f98b6d1b7a396c7078b5d169a244c35e8b49124a1d1441288230d562d845ac8b350a821dcc1a743f3821638f21a7c029004a34941828283051b35843e640058d962d52001c10b004e00940b48005000623941468115167a293c5a2834f07e637c45b243f382d2293c5a283f311e200a4013802502a627744ef899d134228a45068355132e2ce21a7c3f7051b073c00189f713ce262c4ea88ef000a042c0158027004a00045918b51023e0d3c1468b650772054c6ec89dc851b0d3c0e7800313ee279c4c589d51646000408f8b5111e200140b48029004e00947358153051a277423683f9133a2d045148355167233fc5a28e2f1a2d386e6f28d7e851b23c4013802502a627744ce8a29051a369c5a2428d91e223944ed89a714660a341c2434f96a2000c0b4810b069e2d942618e1d16d90d3e001810b039e27dc4f3898b16a227545918001023e051c1a78b391c3623c4014802706aa28a44ce8a0906fe39c270dc8e51c36021e0438dd516910d3e085800316a2390c5ae8147039e27dc4f3898b13aa2c8c000811f02d20d3c23683f9168233fc1978b45083e38bc2288b6d16d224cc4b4874f16a9390e0438b491cb615845b686a9126e193c5aa434f966a23c4472825d070a28cc4d38a071ce1021e35e8dd6800700140e7810b0006045459e83f7069e021c5b249e5805600a46df49d78a661ee2043c98f010d106e43888e2810f390c5a28169004e00940a989dd13be26744d08a29141a2cd46b88b391ba2106c5a0842713ca275c0434d7187a20cb45968b250052009470a839f092a125c129809d050a09fc3f487fb101a0bf45ae8b610c5235c44704e5590ea398a722c4991c29390e4838027004a37c61e5815313be27844d089a3141a2c144bb8b6d12462cd43f48029004a1fec408880d100e2d745a48b6116b2226c3bf87e104a609fc17e8db78c5e23824deccf515210d3e08580050006045459e83f7069e389c4de4d8d8ee61f226b5c54b1a3f1dcc3e649bd96720f0459a43f3878e2cd21a7c029004e00940a989df134228344cb8b390836109c1f98b6d069e2d141ec849909c60e8417e82531ca9))) (q (q (ReplayFast.packedGroup 6 0x16a45e94ed781162ddc0668134955b23ec5eb8bdb0c6a02bc05580a901162ddc0358b311dae3b740af81670216033409d83a500420f6c28184fd04962fbc2d187bf120e1ac45e98be30d2a20145508aad12453b5e5ed80ab0152022c5bb848b17de241c3588ed702be059c06683d302753b5e31a80ab0152035476c4ed197ae2f6c31a8727015e02b405580a912c6237c5f58ed717763b445f789070d623b7c06a8edd1db33afc1b18a8d02ca269c0858ed89dbf02ac054808b16ee057c0b383951dbd3b4605580a901162ddc4948ed107b63b740af8edf819a04ea76ec0691662031c0834ed780d601a43598ed717de24a476884cd1786119407284a31d7e2f1c76dca8d122a04544d38ed995321a5276bc6b3084e241c4c08bcf0932116c5e38bc30772045418d80e50d2a3b1676283529dab007c00d86d10e8a1962769c5090b8d3b4649484cd011a022c2288e2709593b3e42f88de9d9b146c3374ecb884e0d42764c6350cdd3b1e43f87c89d8b262c5134ec38cae063a760c87f12c93afe31a86709d7b355c3cf4ebb84d61f9a75cc26b0fc93ade6f186769d6b1c244a749bd937a251a759c323070d33d64a38cf515813ac64038bbe9d5f152c3e64ead87a213aa755c5190f393aa628885430b193a9e31f89849d4b11bc1c34ea38fb20e8a750c25d0f993a7e40c89269d3b28cc58c89da9d3725fc5f54a01801a28044c4cb0b1311345668a80889d3304541c44e9786360e1a74ac0e106a5391e0728e469d272dcc596809f070a0e2c1078327022233e2748c3bf063a10a41a84e8f863a2f2a746c22f109635f24d7c9af00cd3a0605780ad0fd21ffc7404e8b8e4e1daa744c63501ca19c2743c3cd177d3a1640289878a361e724c2c98713093a0e2a586929cfb39f45e34e7f9cfe2c12740c8e317d539fe6f586709cfb12642744e7b815a02ac4be8bcf128e25bc213843117ee139c2498bca9cf303941a94e778a361e746f1866e9c73193c71c4e759202141c71686d7129539c66ed879e9cdb23ac072823b07820d5253ecb0914f939ae27d85dd0a79399e32486e69c5739946f788751c5539964a7894d0e463952731c7731126335a20dc62d0835398606581329bdf117c6f74e5b8bce178c3dc4e578c9e191c3924e4f913e09a43f04e439c861c7443c894a9c8736447174e3d84061c7c3b44e2f9296253438f8dee9c5b35742e34e2992ca25a424e8d6c964715a45914e238bd214da70ec6510ace384c3ef86ad113e2274098809c9c27007c2b387df0fca227c1374e098ffa1fdc3f88ccd0c5e3252700c5e90a79369e6d38e01183e200c64a4e01901e20046134dff913e23826f8c0ab015e1db26eccc9f1012334a6d3cda7199937466de887910f637426ebc7e9006200cc5a587fd10122d7c5ad8dd58efe1ef26e9cdbd10ee21d46e8cd2300f6370622f894e9b7b252c4a6845d1a4536d61e08db38092054a6d3cc99101230aa6d2cd9f192e20246144d9f8fde1fc460f4d9783b6079c2734d238e2a348a6c5c49b114625aa6b8c49912d1355622d836a9a87157c3ef4d338e861d9268bc8930fbd2d464718b4985da236253bcaeb14ed2cd63a1855d0d552c8e44e87de95ff09ac1cf4ab79bba2bf2556c9a316092a76164807a94f30f844934a539bba19da525c253073d288e1d2892694231fa4411881d0005283e58c8abc941b2c0454e49e184ba0a124c7cd290d25262e58c8a98898f0c14144448b87c224a2043cd83157901763f48819103e000e02e8b5c8003000c5b2898f000101764f28b5880b727045708a528003000408a8b3d00062d944838113010e042c5968b25098e2d1402d8b6d09320174491896912ce1d2c3a4809d114622c45b087f316b9017624c8e15167200a4013802515fa2c0c582899d1342268c5148a0d13c20d541ac81530632109c0f783a304a62cd413f82fd09cd016e5a2805d00b62cac0148027004a25d44b78b6116d2122c59c898b169a39445478a95133a268c4ee8a2f02a60d646e881f5088627c44efcb0b1495262e5058b688917009c0128e15091607bc0a989df13422cd45068d70898f00040018b65010e00a4013802512fa26045b48b6113162ce45058b4d1ca22a3c54a899d1346277451784c702a5282e38c89f790be252a4c5cb2d0046262c38e871f00f6264e43b84611299262e5968023129e252c23184611a2d16262a587c88287217c384895080032d440018b65010e042c4c98589167a050c5a2800116da0fd624c8df88003042c043800316ca2d444c98589167a050c5a283c500b62cac013802500022c8c48183f5133a27740a981c91b2d0fd60158029004e28a45478dd106aa2d0418c88f7091a19cc1d18b4d166a094c50583f482870f14013802512ee050a2c4c00316ca0f140438029004e0094484831b06aa289c5148a2f134e26744d18a3313ba29cc57e8a9502a6248c043800316ca2424088810b142216245b68df908da0e146cf8b348b1307bc02f805b165600ac013896f16d207d44f8898b155a283c5ae858913ee2d322c4c02b004a191c38c8da10d521dbc2c48b48942325dc6e98aff16d9264e0018b65131e264a4fac85d0f75264e0018b6513262cf44fa8b4502162ce45a88e1509322db40438027004a25bc6998b6902a607bc2454a0b8ff6204453c49f580062d941e58b51010e) (ReplayFast.packedGroup 6 0x1fa44ba8beb11c621bc7588be29cfb240c37780af015a02ac73e8edf17761afc0728e7f0ce21fa454689a7162e25d45f588e311c2252443f84e708da258276fc0ab01523b7609483d702c939fe35f80e51cfe248a73ec0ab01520e941e28e7c9db301a45fb897712ea2f3c5f5845b1daf217c4a64e7d977604a40b2406980d601b4034873b0e4936fe4b78bee9a532a8455c8a3a8fa72a6c5888aee89fb0f8c5dd408d922218d42a5851b0d2634a4337406b80d62f5c5ed86350e4e1bbc05780ab015213f43e9808d17de2f3c48386b11cfa36fc57d8afd134e267454c8a8f0d263afc337854101aa14340af85a317762f4c76680e50a96146c5e38bc317ce2f8c76ac32d1d1f1dfc4804dbf92ee25f45fb8dbf17e539f605580a9074a0f2c0b28bba9b7f241c05780ad12461fa44c08beb11c2238c44d886f17ce1fb45f1408d97ae2f6c3e98bef0d62241c27e87270dde02b4055806d00d236fc5dd8ed71daa1cfc73e872512463b645e180e5011a3afc08a8a95178e268c24c8a2f09ce109c2258e8f06a53b663f480af015a02ac22d84e712c62efc4708ee69dab023c0458bf70eb61c2476a4ed78d6218d405680ab15f62bf44d3899d15322a3c7668ebf178e03945e183d11c8a13ac5fb845b1dab25bc5f94e7d815a02ac1d283b91cf936fe35889070c6a02bc05580a902ca057c1d280d5177e3afc5468a8f134e267454c8afd0d26248c2a087e910223b623e9c92909fa2f6c5eb87270dde02ac054806916620e943e98bc31b7e2eec0af83db01aa041c5e38bbf003a245418d892517ae2f6c05780a9011e2ddc0368b311daa2f8c29e823b06aa28bc4d18a951d7e1abc5e9881d0ae6168a76ac635104620545e98be70d5e152c4c7c98f1d7d36fe3e98bc3074a18d435980e51d7e2a345478a93152a269c4ce89a113462a645048ac3145e3b345e383d9179e2efc4928dbf0d2624447368be7102a2f8a768c23b06b136fe3f48dbf17ce207440a881917a62f8c5f580490476131a6dfc7e90a8202bc054854b17a6208c2d18be30a1a08ec6df4ecd922a3b823e9c3a50c6a389c77583e107be2f1c5dd8bbf179e0454359869515322a7c4d389a1140e2a3456789250fa62f4c0248ea31d9a2f8a751c7e9102a207c5f38beb04ba3a1e18282868fa71fa405780a9104620745f18be70ee6097433787cd0a1a15042d144fd82162f5c5ed86350e4e1bbc05780ab015213f45e187d317de241c3588695011a2a6406a80e5134e2eec5468afb02ce19bc1d2850d1d451f4e5eb86ef0e4e13f45e1810b00d62f6c31a808b16ee3a1c5dd8139026a1acc07283391d7e2a344d38a990d2a24344888bf717ce249448089290fa60e544b34e87978602ac054806916623a1c09083db020e059a743c10b17ae2f6c31a80af015602a40458b7700da2cc45e3813b122a0c6c00e80c102ce0e941f18bbf179e3a1c51d89a315421a5434d86af0a822f4c2d488230a7a168a743c389070e0974236847917ce2fdc69bc8a512cd13f605580a901162ddc27e8d3717de389c09c83e102cd34de0858bdb0c6a02bc05580a901162ddc48386b10d2a2a644d38a8d15f619bc2868d3702723b440b34d378a1a2f6c35889071a6e04845dd8e8717a62efc1e683929d0f2f6c48380af015216ac3f48e8712453b461d28ea392462efc3f488110b562f4a69bc0ab0152022c5bb813502760f4c0b344fd82162f6c0458b7701aa030409d8e2717de1ac4046c635120e34da035cbd717b618d439386ef015e02ac054808f01162ddc036806916621b44392875b1daa3b94046806b0216033409d8ed70042140c27e85a317a61abc751848b07a62fbc0b3890701aa34da751cbd70d5e18d405580a91dba059c1d283db177e2fbc40889071d03248c34a8aad93162bea035cbd7015602a403586b10d662fbc5dd815f09163b72035cbd711fe2ab41d280af015602a45bb8b3100d62eec0af80d5018e3b7475f802109163bac547850309fa2fbc5df899d0b462bf45e983939022248a035cbd711fe25341c98ebf01aa03945e1836f129a01ac598886504990e4e5eb88ff155a1c9c54689a715323a8c4b18e81072603947758bc29d472a3c4ce8afd151a269c54c8635015a02ac4b384e7083e2f3c5e58ea31dd22f0c2148ede9d47241c48a891117de2f1c5f38ea312493a0654a89a3145e2a344d38a99074a1c9c4b1839311d6241c48a8eeb17de2f1c5e183d909460d4c5e7842917950e4e47d8bd70c6a02bc054806d16621a5434981150a822f1c1c987e717ce152c5e985a30b521ec427e853c955b18d439380af015a02ac054892909d605945f78bcf1776241c35883cb155a3afc5468a8f134e267454c8afd1dc6248c4b187e9130223845f54aad81aa03941b58bc2811b1b4403680690e4a022c047875b1daa23fc47d8bd717b618d439386ef015a02ac4a48ed1155a2eec3598ed7011a24a42748ee317de2f3c54c89070796269c5468afb0cde248c28687e91d021ee45f1408d92ce023c73a8427011a01ac76f8bc308a20a944234eeb920e24545f783d5178d3ba61d2808d16ee1a5408a8bc71c4e0e8c5f78bbf04e2248c44d8ee7901a2faa76fc6b301ca3afc6f08ede9dcb022c03480d103213b8e494839d17de2f1c4838ee1822a1a5276fc08d16ee0e941a9831b178e0e8c45282709db3)) (q (ReplayFast.packedGroup 6 0x377a782cdbf0d253c0e2188f019626251a77fc31b1a7d3bf63f5879c9df71b5c4804a9196022a4277cc33512012b065808ac09def20fc3764ef58ee61fc45eb4a75960229d251eca5d14793bae3c087b89dd320fc2124ee7819e063a76cc32d1201261e3b9884d130d3b1e28d86769d3719f40af4e7b84760d526efc6930f9236fe6a68a9e9abf0cfc4804bf38b8e21025f7c0691be12fae44988dc97cf1e044804be3902a1f825edc5410d252f4e55b866e979f0ccc4804bcb8b8e211a5dfc6470d492a5654a8ddf06a52dce22883fa965b006c00f8658961f34145464acf9042238a1bfc37f0f9d2a661c38d53070926fe4df808894db22544b54a418a961a5a4d3c8130f71268e4528964934321fc46f428d8c8e33f210bc8ff0b8a344c20c86ec813f0a8c212408b8c7a3b32036c3d909d101a676c8bf3011601b45ed80690e4e1bbc04f8bef120e25f44bd8bcf17d61c145ef863d1266085c4d089a7051a2f1c4cec4991a590a36499863d120e0a344ce49a1815e02b457d8b0d13422f0c73d884b112a237a4d0c3a5120e0f745dd8bbf0d72248c4088eeb17a526765528aed0d9623e40b4831b06462f0c70b8bca851b0e9448380af015a2254470899d0fd20a3454c8bd3134e1ad4536499d874a241c05780ad11c2237c3f4884b051a2f4c35a89231d9a2bf45dd899d07ba2c3c73d8bc2851b206c4108be70ee62f8a10bc9330e4e02bc05680ab09d213ac23689630926126421388df17962f1c4258323128e2c344d38a41154a2bb41ff86c911f20a2c2d687711091027e4948ed917e624940368bdb013e24544888bc717ce0f6440c8e9b179d027e03489250fd201b45ed87270dde1c145ef863d013e2f1c71383d907b62f0c5e78bbb177e25fc5f58819104a207c5f38bd317c6152c35b87730d262a6454f89a713422af45678ec71dd1027e499863d0fd2027c5e7897f17d62064412881f177e2f9c5e98be304ba152c3b987cd15962b3c4ce89a115de2a7c47c869b063604545e1848b1775027e499863d0fd20e9425c8e3507c62efc5e18bbb063604541468beb013e2f4c40e882317ce2f8c12e884d071201ac507409f822a0c6c31e8b73165a027c35b80490d2a2a6454d8aa1134e26744d189db154e2bbc51d814f02a21b2447c8389070e035c07081cb09ea085c0fa8d09801a34244f7428d86361fa440c8825103e2f9c5e98be30ee60974024823b011f23e41428d5f15d9022e0368069011e022c382875a80db01a4323874517ee3b645f98ee71b7e2f1c4b7897112e62fbc5f58bcf124a20644128e3512521fa440f8bbf17ce2f4c5e183a507c62f8c12e877304762eec03680490d520a142a0828c9de721fc42588de9de328c41a84eef91662102776c32f083d3bae05780a90fd2201c2d5853317c53b8607e81669b7f1d145fb8ed917e636fc494874517ee3b647708bf29dd302bc05689250fd2206446f881f17ce212c5078be29dcf1d1476c8bf317ee240c4878bef178e24a4770c3d912e62f3a76fc37905113b6638c806880db022c5bb806d166204cc00e80c10a721a0a6f4c10b1bd13ade18d83509d630cd420e4ea3884e212c4a64e9388da259a519c0d5146539f607b836e9ceb04a46d14a338a1a1a0a507c23b1af901ae5078a3280d301ac3a2806897af08ec3d04b1790761092564c81511652b0e425879c951f03941aa44fd84ba1f2a034cbf700d201ac5eb87270dde1cec5ef8637126e39f45f78929124a13f45f38a8f17862b245df8be717c61dcc48587e904762c5c5f5882517a6146c6bf8abd1586269c4d08aed152623e433a831b01ca2f1c1ed8bba962f2f9c5f1877312161fa44408b17178e0c6c702c25d11f21f2c7028aee95931fa4411881f17a62efc5f58ac9178e2c5e1ec8eb69593220448589370c6e09744bc8bcf07c62eec07286bd0ce22a344d38aa515922c5c36487cb0b5a3b7a712cb1d146f2c0451b4a8f92160e9449b8e27091638d45e38bbb179e2efc23c8a8f17c6208c40f8bd317d601244408ea31c4a2582547c25d08f2242c3f489370c6e1dcc4bc8beb104a2f4c28d86bd009219bc5468a8f163226745198aa51592282436487cb0f9a0a142ff888d0a8a3a4a678cb1d159b2c0456644fd924a1fa4494808f16ee2cc440e8819102a2f4c5f58bbf17c63ac4425878709fa0c644808e7519e2211c1518bcb063a0c8c5e18e27178d13f649489250fd220745e9881917d62efc40a8be31d62212c4a68427074a13f45148ed9178528a611d83511bb635fa27ec84b124a1fa449483a50f2a25342138ed917860d44514899d141225e445f8289179e012427e4ed99c6a3ada758ceb11d6f25e45e74eb18a360f7c1f18bc3177608ec07286bd1d6e1e9273ecbf700d61cec5ef893717ae18dc03487270dde240c76c8bc312ee2f3c73e8bc706363ac457d89a7154a2bb458b86c911f216b43b88edf17ce01a4770885f12ea2faa770c84112ea224c5f54edf8ee21dcc5f18865129a2104225887f179611fc4b04eb197ae01a45fb806b0e762f7c31b89371db22f0c3938977179e39f45e383ad0636240c75886bb17a63b7c4ba8beb1dc2206c4108be7177e2f8c3b9823b11f22bb44d38ee5944e2af4771c3550cd61e82770c0af015a217c4714edf815e02a43f485a90ac22f9c3fd8bbe9d63240c05780ad1246) (ReplayFast.packedGroup 6 0x865b1802096132d4c5844b01969e2c0257ccb4715f12bde59f8af695eb2dac57a4af396ce2bca578cb6f15e12bbe5a58aee95db2cec5764aeb96662baa570cb5f15c12aee5ad8aba95732cdc55c4ab596862ad2555cb5715550276598809c954f2cc45534aa5965e2a9201fc02d007d00d6593803494ab008c52a4053805a014a028c02d00a10136050804c80970284025404f8142013a026c0370099012e01b804a809f00dc027409d9652027200cc0190139005e00b809c802b005404e402197560082584cb9b00412c065cb802095f32e3c0104af7970e008257acbb300412bce5d7802095e32edc0104aef97260082576cb8300412bae5bd802095c32e9c0104abb9746008255ccb7f00412ad65c5802095572e7c0104aa796ee0082552cb750041024e0498020812302440104045808a0082021c043004100fe01f8020806b00d40104a55964a008204ac09500410106020802080cf2954033400d94aa0032044cab50111265655a8994936b2b844da499995c226624c8cae11321263657c898c93f72be44fd49cf95f2273a4d6caf9135928565858a1494272c2450949d39612274a4e5cb0113952a865888aee817f2c4405f4a8396222a9a521cb111485272658c89c88c0f2c643034a5d96322a924e0ca5d1381291e52e8a4693c729744f149c39572270a4dccab91371298655c8aaa94bf2ae455044f795d613da47ccaf711f127b657a88f893972bc447c49c995da23e24e3caf311f11df655d877c8c0f2a0c30344f794be13da4e1ca6109ed06b64f681ac817f271c05f49c1939602fa4dcc9c9017d02264e18088936b270404440679372019a4d9c9b300cd26664da8066801b26640064995932a00324c8c991001926364c6800c9ae71e3c6b94a9992262a626c3c9131b0d016e440805a9eab24447aa4a29901228a2043c773010d39de3f78e769c3b006470e4e138032384a6e1c9111b85354e01c8d5299f700ec67d49878fea261a73fc3c51cfd38a60228e289f4f1e047d34f41922a3d027a7c7eb1e9d3cfe0228f3e9e8b0cdc7a24f3787ae3cda507c7f1141d393e3c58e4e823b00e408e4307814a0c1a6b7c7871add07d605181f483e7028c0f940eb804e03aa11fc029047d09060148240823f00e408f411b8072046a131c03b04c5099601d82648aa300f42a84555807a15522a9c03d0aa5148601585208a3f00ac28f404d804a0132025c025009518860538620809f009402740e9804e03a2730c3df149d0fde02283f69c4700cc7114e0180663802318c0411cc115ce02285728ad701142b5456f808a15ba2b8c0450ae115b6022856c8a7700cc29d4053807e014a189c0af0c6104060178100820b00bc0824103805e040a083c02f020d02b60568312862302b41884315815a0c5218bc0ad062d081e055820680a300fc0284d6d808a35b2099c041026504d602081348273010409c4137808204da13ac04304e909be021826e8277010409d4537806614da084c02f02110946018825084e7010c1394277808609da138c04304e114f6019853c8a7300cc29c453f806614fa126c0310499093e018824e849700c41254e6b806639aa7e0c6b91d993efe03c846a9f7b170c3724fbb8b86211a7dcc44b1d693ede2b487e69f6b08143b74fb38b8621027d8c61b0c1a23827d7c8db0c1e238a7d6c5c30f0e229c4204fab8ac21682515cb0114553ea60d784e49f4f219c42085dd0f713e960f2841e9f4718f46504fa190c2218c03d4f9f853610724ddc9bb01113e762db88409f371d244b44f998e7e25a27cbc74912d53e56393896a9f270b9417183849f23038421f83529f1f06a41a94f8d91ee0e224dbc067156a26da7c5c72b1f1318f43494f8791e61e727c2c8ff083d3e0e46d85e711c13e060ef84e89eff0c6c48a811507560e2469486989efb080c2734f7b8ee632924c4c98900193de643f89669eef265c20e4f75889207fc2724f739bee253a531cb0b14c53dc6225894c9edf1bbc4a94f6d844a088c20e4f6b90961e043dd4f69822a30127b3c2bd08393d96452896c9ec7244c12f877b0f95220e1c186a70ca6064202dc883110a022402d84889ec30a8c20e4f5f8a4e1ee27aec5590d493d567aa87c89eb725c46564f598b82142a7abc63d19453d5647986969ea714c43dc4f51884a10740d98d1c934b21cc4d24a679612299a7a7c773121622043e54f4d864611fc2004f4b9e96243c48a8cbc9e9731544868c629e93241c4848c549e8f336c4868cb49e8b09ac1d14f438c921c3c4a78e6709631b9416681b31aba01ea257c4b1012e12ba75cc78b1d713d0608a86b70d2d3cfe2508d6c9e7b1c8c390807a9bef1c746fb4f3b80ee01e42324f3986da0da40de81029e6f125c092839c9aeb35d479ac0330f7939de3b98e769e670ebc1918f3188de0e12577caef11f139a6734858c86f7010c1bd4f2f912a3c8a796c8a3094a259a795c7571ab13ca601780330d053c9e40f87c09e4b12ac4b44f238e8a2592790c31d0636313278fc6470d013c76255875912d13c6e11d8f17141d3c660f386ac8283050414249bb961226ea78bcddb06a1021e3e480870f393c5601781bd1ca91f4e47c87d30d253c4e01780330d093c462a08f089e1f022408d89c115c22762786c31d06a13c2e3378de30f413c2608586969e0f128c1d14ddf9222)))) (q (q (q (ReplayFast.packedGroup 6 0x454216bc2d7050d456610c828e97b718d45ed51578bba1baa8aac7bb0f7e208c29b5153878239e28a8c63f0d252b6656c8858a29f215c4d7514d8c6a1a4a8a5c339066e2be28a4c3c11d2a417c4d84fe79fce1baa89bd1370dc9451e2998821228b21743dc51438f7e45065b58846a27f195c19c8900a27b204c3bf886f0f7544ee024858ca2730794069513783ca1baa89ac33722671e3c480513184da1f9a897c267073544b60d880c3020144ae0d886849f1f0c747c75129902e0fc27c7c42f1f1d449e2a0858ea24b08c41aa4e95863a10bc74a51239a9a1f3a890c28f0809447e241848119ed447642b8b24a0a30c8c8284bc39786005400c801715d9446e3bf89d6a23314cc6ea51178b5e2a040338b71001905e60e780b902f1072e0e981cb02a144563b987f10f41444e16e828e8dff1bfc4cc8aaea223005c55c510f802e2bca886c20d05560a3a885c0d506ad442605986410d29214e42b8853194a32a4883c81f1b59441618788e2a2072e3481b8b78a20304a40b150ff945e39640a750fd8a6619fa87dc2311a1943e632080b90d2943de296867ea1eb039c1ab50f38c9e41aa878c63b01be19c2877cf4f21db35344e350eb8ee628a2874c6030d25439e42b88551a19439662288811885438e0718152a1c31bbc213894ea1bf253c4a6887b1a45437640d83f0a1b71ddc3ba8988823f02e408f50d984460a9286bc63519794356646846f18c5434e54a8ebea1a3272455e879ea19f0cdc19c8af0a19b04a486450cb8c9e431c13586ad0e9a4282864c5610d51431e13585692141431605080a50511430e28d88090cde43064798d7ea17f0b641718280a17b19bc3b8850d0f7d42ee31989c8a173146c3d250b7904624926e0c7151b8142d607290b3a06e2cca858c86516b542be432894aa15b1e3c14c8842a15718d434a50a98c6a272a853c31d085e42960738352a147077c27350a180320054021509f80920a1a84bc77f10ba425a84ec78110d21efa84dc0490b2142663bf909790261eea84ac86519a52b6e11d8773141e223456d509384761e92258c94f129612c43734e2fa0661c4c38a8e2e9e871c3c4a7894b059a19247898f43212206f403d8d5d0dd6030c7f350918c921c3c340508f8ef242363bd8cf8a11721943df50898786417e18e905ea10f0d54332c8f30cca1e82842ce191705420e6ed8354a10320546ea507f8c7218ec4c2507d901235fa83dcc83102a321283cc12902c141de0728bf8a0eb19144c64adb8f4233dc2eb89b08e471c8c681485b90b6019c56d507397ca2e9468a5071847628ca837c811192928ce55f83770f4228cc1aa506d8c8e41ae09486a6a0d3190c550506784b6095c67c50658c3e237a831c7bd0f720b2c125506182520e7282fc42d20bb08dc1a8505b8c8a190c0b98cf8a0b326444ec505784de007c10d8d74a0ab152c6ef5053903e1eea497c3e3125d414623f8386a09f18642b5504d8efe20543ef504b8c9614b428550498906120468a504792520f641ed8c00a08b263450b828ea0870f6c494504182ea34325fbcb6f17ee40f4646503f903a249281ed0330e461c84717cd031c5d154e54186cb0aa61b225efcbdf0032005400b8aaa8a4314840068a64a07728f41c25039863a2a8281bc3e31251154e34986950aa6073c5508177063e26344f445538ee61ddc2a95035927224ec66445ff8bfe33da819c94b129e117c6815031866e09c2537caa11635154e01e85fb0aa60034537502f8cde212c377894aa05b1474337502b8b5e40a64c68a7ea04f1dcc55050258ce22a4455450238c7a1a52810d02107920efc60b5021983a0f0c61b501fa03e0edc1e18c32a03f305c1d68c18970710a45c1501d927224dc636501b86460e1280cc2951089405e27c86a8a02b1d5c3ac8018a0273fc428286a8a0230a8c7a8500f81fe11641b5500d822a1a62805d00b18320f345fe500b87720edc5fc500983ca0642803c3cd00920a22802ccd32007201c6185001934a01ec29a87be9fff0bcc17b822c9ffb09a43f34ffb85463e844214ff99f4221027fbc09b0c263fd64248b7505493fce40d87de9fe3011402086a89fdf07a409c4fed8c2e15ca7f5c0990c2e04cc3544fe988e611fc6274fe783ca063a79ac0311e693f966698c3119b6318c3b989131d413f8e018802f06d93f863c78fdf866224027eec935126231e27edc64b0f1a24027ecc1e902693f5e69483889fab14bc2d14fd38a4a168a7e8c1e902753f3e3c487de9f9b200c4068cce9f970cc4480822106d102a61b5837106620932029c0a900a53f267e48c1907622fe27e4c3c7075e2ff27e3c00f00220cfa7e2cc59172e30ca7e1cc09022a315a78dc01f0452171c4244e1d8f1a1e3c0104e138d0606fc33f4bf3866619344804b9380d21c345c94bb7825e0e725d9c933126a31b25d7c2bb10852eae27d852917352e3e00d8333171d2e9e03b818e974700c40178370973f011402187e68d232a843e6869107112e6e4208b7510f92dae10e8b6a972f08ec6c44b938da61c445ba807a971f03dc5c5c36d06d60b241264b878c9217142de86d30a7219fa5c1c31d07762dfe11d835096f717142854b77904624aa5bac841058221225b5c2bd04952ca667987810a6a2fca592c2391af92c663f88f1a96231e2470e4b0b8f12384a046c6af0119) (ReplayFast.packedGroup 6 0x37ac1c382e11d9a3d0433981d701b22622789c9150ee6152c4f68a5f1e81230649488c1129e109c4a5884b11fe3c4c5a783190026004400783a506b62bb492d8b5b124a2ae43f4823b16320d445af8a2d207e35045a5851b21253b1631a86b301ca3b14766525d86b601c4037833507b21192928cd8f153325e401048c196a6004c008800f0dde1c643848b4f155618d449483a524b62d6c4608aef124a40fc3f4882515c2008455c89110ee6497454c85150a9a49843598b3307b60f8c1f08b3f168e2bb412e83050476358c3e64a998022003c54c86b316660f6c1f183e1168e0cfc928897916dd4976019802d00261d74877cfed0b452a663b989110c6a004c008800f153243bc19a83db16862bac49d925ca1df1dcc4888319167e09749318b6f126e43ba931cb3f074a0c644b4925108da3f1c91883e116652a6648883a506322cbc59380230e521cac5b7896924a211b41c78b43167e24ec90d8a9891832304492525f922a34fa460cb530e322d3c357800f1252496c5ad86ef005e00b492f87270ebe230459983db1fa2057a92fc9290fd21bbc5a98719169e1abc007801300221c24555925b16b6497c5af8d8f0042268c5b7872b11822ccc1f18979168d49863378a931a821e74785884b047625341ad8b3aa4bf18d4357851b0cde2a346c189110ee6152c04687c90e5621fc4b28b6ea4b723f492d48c18c6a146c3378a9314ee38fc6a08a8d13161fa40098011001e02347668b5f15ee20641968ab900422bb4024909b078208ec84988c10511497631a8319002600440078aa113da2a6c6f58ecd1d122bdc1968b3aa4b7004c03980310f2242c48aa525996b621948aa52578a36495611d8f0aa4a7097455c525192d2259417c84a7249f22ac04e524d892625a2925c7cd0226419a924c84d0041491e0098011001e20644128ae1157243ac5a5524580e201bc19783e108ce2e8a921c0e72483147428a8d0ca47f22b404e523d915244c291dc6130dd548e67e3835b125148de008800f08b6112c19f5235915a259a919c8ff1e5148c659880130022003c48a8115070e28ec52f8ecd215618f45808f43155548be4528b5ea45b07744b44e8392223a0a915c86910ce01ea914c25d0ef20e2408b898ca44f244434b92259b7e1f3225fc25d022a24442a587fd00923d0454f8aa31c7e278c51e828702a212fc1c55223904a16aa910c5030c1615ca90fc54d0a9e33e290ec46108c601ea6c0c94d129611842318d80953b25344a587bb03822a7290cc45308aa486290dca3d11f1486679e807b0bd6252a90bcf430e1e253c4a5845308aa17ac03d51698c6a1acc8b4521584021dba909c85d11b1484631a86b301ca2a54339520f8c5e16a2906c4f90ae5482e317876ea4132b2c3e55207836a108a902c6b31d1134c66988a34a407107c15f8424a4031a0c65751ff86361fac3b98a0f1632097455e843b1b0634143e58389070a074c02d51fd92fe32328fdc43b077608ec8fccac1145647de3cf91f591ea0d425c3c649232e1c1489686e7170e1baa8cec7191296253c166919d00f6179c3b2876f09b647ce0ef8206a33b06e40de919ca3e3462c3ce4d0b846a342a68bc7871a2d47be3bb831f154147b61ea839a9c5338a435251eb922634144e48387070a1de4086811119f547a621886f323cf0d4c6f08670a3cb0f7452751e38eae22bc4b651e183c204ca0ebc60103ae33da170c38705c20e228efc63f0a861a5a8eec0d706420d4a724c6810d06070472451db8f661ed42f74ff591fa3fd28ecc017003201028ebc20502cd47560de8468a3a7070423451d1805e00cc3434d338c5234ca8e7c6a9239b185c1fb51cb8d821adc65c51c986aa376c88a51c791a21dba8e2c535134d470e05380a10b222f428e0c72b196546fe316876ea37b37bc016802f167e2ccc8ddc20507ae059a8dcc6370d9546de0608100a36b0c3c46f51b399764604609495190be25428d8c6b121551ffe3ff8c26a35f03940a751ad82a246ae4f18aa2a353084c14051a782f242aa56cc9b715b141e61029078a34b05d40b780eaa0f30f5c83c51a38ce646866f589eca33f08143b44e79877a39e28cec7190d0e1dbc3b4860d0bc624942cd8312a3373c7c34187172333165427c8538a32f19243828680834b06940fa49c5938a1cda8cac5010c2215aa8c9c7690ede183418951918e2e14e28c7cde10ce545fe4f881f497df117c4328bef129540ce819871f22fd46363a387432141462e6a089c6a31300dc01d8ba1230f08ec1424d9190f236428c2d0c504762f8271ec20507ae13926f8c5170b0d117e22f80af8f0238f2034c0691be102ae0178033169e1c643434069815602bc034876ea3071c6478f5181840a3b728bfd0331a3611746fb4e3d806200cc8454b579c7a003c5ab87090c9e45dc37381fd031d45f601e80390d2d45ee4d4804ca2f30a2414282d5060d45de384873b0ed145d636786c902ea05bc3788d0ca1eb0c7421790f49c871474427909288bf0fec22f8e42a2531dfc894517383fa139a8b8c6f10cdd448650d80b9224145be1e183bb191145b638c864721f945ae5c18cbea2d3039433951678f9223cc349512f866e44ba16cc2d905c60a1a8b2c25d2035458e3bd82570f95458627d915f8bba14e288dc817223526b64d689b2a2bb18dc337515b8a86)) (q (ReplayFast.packedGroup 6 0xf0c59b4f359e6a004c008800f03ae2bcc18c892315fa0ddc9338350a50b46f45b792610022003c009858515da109c4a68af508622ad42498f2d12ce25a427288a103be02728ded2611e6a004c008800f03ae2bcc2c28aed166201cc481896f15ea217c4a6894b246e1bbc3848373155618dc73f91bc9e6b004c008800f03ae2bcc47e87e91e6a4a0e5ad9281900e2cda93fc62f0b5549860098011001e16145768b4724c2109c21d8ed715e949ce0f581e5084149860098011001e075c579858515da2d1c1df926116de49e49398b3324f649f404e8f2d09523f1a93ec7491ab149ee017802d03f6079c0ae527992ce25a493bc8a3114249d63a5809ca4e70044007801315da0c6493989651ab2228c04e84a709563f1a939c0130022003c39387450e921d2c5a9809d1d8a12a457b52719fd62592937c0130022003c0eb8af3166200cc017802d0d761afc3588aef16662c2431781671bf21d142d181fb1ada2592930c0130022003c0eb924792ee2bca2c2c58516de48cc2c28b6f0026004400781d715e62e8c22d923992de2bd2919c0130022003c0eb8af312ee2d1a2c2cf2f1bfa2d4c2c2832d167e00bc016800f0e4e3f446f4816316653fae45188a1013937a60098011001e075c5798909063223fc019802f022a0ee41c38a3b14be3f048d8863d16022aac38286848b0b0cb459f832f168611b423f8d2d16dd075e2c28b3b065a075c5d1832f247126863b9825d1226406c51a8a39157e38fc53b8d4d0f3a0a1c2c887cb10960bf430f89a083af24943f4858516760cb459f832f16860f7c5a3846f002600440078ab907c22bac1ad83a503ae48cc5a7831911fe3fac010924716be36a440e8b5b16961af4024851b12fe2bd44a786ef0e122aac31b92610cde239c5468a931a0a29dc1c38de90b19491e2c28b3b07be2d1c0098011001e2ae418289250fd20cb459f832f168611bc1f08aeb074a075c18c825d12260e1451c8e3f1a9a0a1c0248aef10462d6c3b98f4f24de1f2a7f5c58516760cb40eb88ff0026394c40c8feaa48b1dd43bb8984a1c308ec8e44585924a003c0088013248a2bd491988fd00e600c492c8381248e2d2c9198b4f0b0a42cc35e80e50a361fa400780110026491457a831921c2499c8c7c51b1afe0d54479918e9deb004c008800f10322b8477a8ab88b0b48cc5a7800f0022004c9228af506320e042c28b6324ca109c76b525d952a19da870c319158a2b1c6f58a3106a6438433b4585916a2d1c9238b4b03ae48cc5a7851b0f221fa400780110026491457a8319157220a411d830524ba2b145638abf1bd60de45188ae705120d44213894f129a1bbc4258709155618dc3378585118625e4937c87f1e462dba92ec51b068223f4038806f002601cc849884b12962534232840d1086211c45387090b8d491e3f4800f0022004c9228af50632208c40e882512522d6c55c8ae100420e9411d9247158e283c425894d084e49741a88b3f246e28b412e8b471c7e49b61828280a48f0e949198b4f06320de4518835501ca2ccc85983db168e2cfc182825d050149169198b4f0632004c008800f124a1fa41c0924515de208c40e882516b62ae45708021047621346be8b19158e10ec5188af9216b42d41aa5245a4662d3c9228b5b0a360e0449287e90632004c008800f248e10ec57c90b301ca1af455c926d0476251484187a4a48f48cc5a7924516b6146c1c089250fd20c640098011001e491c010884d157208ec78bcf17212549162ba8925002600440078815103e008492281d711fe004c6e690371fd73fac35386a50c6202642b64feb91fe004c0078feb0e8e15b431886a89c5323fc3a28e28a4db146c33b8a9714620d54933c23b166d4406017802d2201498e4b8802091831dd43bb8d0c83af0c640098011001e2d4c1c09233169e075c576926315d623045ad926716c6249407280130022003c40c882515c22d2c55c823b24d60d52460c011001e004c0eb8aed24662d3c9318aeb01ca2d4c35988c115ea18d41c0831911fa00cc01887bd104620545a58ae1157201242a5926b22a610c455a8335167e04547a091ab029d49ae2a580490fd203943598635145a289c5178a77131637ac72c858f1d0619c46da92698c3e1c9c37781ef0ed5499e492800f0022004c4608af5109a075c5769233169e498c57580e516a61acc1c0831924ce10c455a8335167e04549348b5f103a2ae45a5823b009243fe87f8354a4d32d4c00780130022230457a81d715da10c455a8335167e24544268381165e2c9c8ff8b36a4cf004c008800f2422146c577881d15722c6457052638022003c00981d715da48cc5a7838111822bd418c892907c62d1c21d892524ca498c0105265903e491c5ad526392520044007801311822bd41f1924592fe2d1a0ebc8c1005e00b40eb8b33248a0f848eb41d7a4662d3c18c8b53065a2cfc08a891507020cbc5a1892907be2d1c2378387146a377451e80130022003c55c88c115ea24d431a86b311f224940eb8b5b104620545a584bf15c1075e35980130022003c0eb877315de20745af525b8fbe3c4e3f288a904dd075e31a87e9122a2cbc59380130022008c007851b1e262d7c40c8ab9004221348f887750eee075c3d282390ce63b2407180d90df634320ebc635022a24545978b2700462af45628d051316) (ReplayFast.packedGroup 6 0x272455c8a2706aa08ec5d14e71847639c41aa4d098022003c0098031071e48fc5b38e6115da2cfc9278b6f21662c04498831b121e12e45938033005e004c0088023001e4a7c85d868323a2465c57586330c8e1bbc555892516a61cac08a8ab9255a2d2c35b80491d9a2a6c551837715062a844f18a3d1f221b2c364814f02a2499c1c484f5016a07d412a8d08a16748fc5b3924f16de42d4009800f002242cc57792ad24a6498a956c0130022003c873c82524c542ce35e90b2a16b48fc5b3924f16de42d48738b5a9d3b053c74e8388a413097490450e7a1ce249293fc25d0a963dfa873c0130022003c40f9262a16b0044007801300620e3c91f8b671cc22bb459f831b21ce2b1c5188ab9075208ec85a50e78022003c0098031071e48fc5b38e6115da493c5b78b3f24fe2ccc9568b4b166e146c18d8b2f164e008c1d4823b101235fc8c790930eee1dd407380df21cd4ab61f180130022003c93192ab904a24b293fcb3f0022003c0098031071e48fc5b38e6115da0c6c9278b6f075603949558b5f1572463c577881d006600b44b8927f16c5463e11d8809231d4aae59b877301ca0eac18d890f047609743f88355145a289c6a68d050f96256c1c2529984de1f82946c26f0fcd4a0e01980310fd21fec94c5281816a05da91fd24f16de25bc91f5267921e121c0888386a4a700cc016927ea47f0e3c9278b6f002600440078af5089625d476b8b628f3327b447c8aa11bd628c457e867306aa1e6449151bd8c921a12526c0e50d7e2cbc0118e7f0ce606ac2ea8a1988862664526438f967e493c5a1838f1432494c5998b6f002600440078af315ea4a4457683ad0156081449c8323121e00bc0169267146a28f458392811612057c55c928d006600b40098011001e375c491923f15de18bc8de85a29baf00cc01687e924fe375a940c03300621ac431a892315421fa43b887bd2505499e1028011001e004c9488aed075a11fc191890f005e00b41c3810b02bd494e0098011001e2bd40558b6f001e00440098af515e60ee49488aed08fe0c8c48780310d7e039494083852556499c5ad886f2132494c57052ab802600440078af316de4a364ba8020a50328d46ee837706a6109c946894ea4cf499c1aa837715fa4a044914a19801e0044009838f15ea493c5b78a19167d4aa63238f2896af1dcc3e94a19968624e423f832316ae0044007801325222bb4055929f121e42ec57580e5254e27b455089c91bd628d45138387070a0d4c085811504a6109c584894f251a1af45778ab91432097457052a781560044007801325222bb485d8aeb01ca2fbc5ad877316be363c81f8ab91696369c11d86bd06aa376c8c750bb87c64a825abc0ab0026004400786350c6e2c24555873b16ad0e3e5a1924f167e42ec59d92a7071e2d9a953d24f12de2dba85dcb6f0026004400790bb254b25bc57950bb96de24e448780130022003c93180130022003c55c929f064624942188033005e004c008800f103e499440c8b5b16022b845cb86830ee642ec51352a1805e00b48eb529f805e00b41d283ab23ae2cca927d29f2542493c4b352a3947a0e22950c49b093a1d2404e529fa49e25928f4c63723d14a7626a8768a53734141c452999baa2d7a94bc7711201493e9279295893a4a4e3a58968a3d303948f4438f83ae00bc018838ea4c312744b4524f915a493a91bc0130022003c31b863524c13546489825d246e3542948c1d7005e00c422d836ea47f1aec055523783ae0e941d48fe316753f1e6a7901a871f0f7c1b6435b888a10720ebc0130022003c0eb8af306b600844c0897515f22dbc7e3838f246e126c24e924e9f8f004c008800f03ae2bcc1ad802112ea2dbc4c08af9065a35c47e392398e921d2c91f5237871e48e40088013001e075c579835b0042260457c9237129e25d45b789690e921d2c3af809d05da139a1c7c0130022003c0eb8af306b600844ba8b6f13022be41c78966a51f0bb40564fc79f8e259a946c0130022003c3778709155618dc338528b840a057a944c6b11d7d4a1e2e785d11d914a160d581a71d7d49e647f86a6a45f1dcc9174ba387f62d6a1c7d2391f8e48dc1c78ba2a4c32c243a78aaaa473004c008800f06b600840eb8af312f62bd26f4c4931f31117e150884286b737a45b7845f168e004c008800f03ae2bcc4be835b10be2bd2919c97d15e937a622f92328b0b11e41c2435b88be2d1c2c280130022003c0eb8af300e201bc4be8af5129a49e41ad840708c90e3e0098011001e25944b3872703d611b41c78fc709362cfc1ee809d15d61d5c6f48b5288bf004c008800f08be2dbc2c29239065a0f7459f8aeb112a25944b3872703d611b424d8de9013a1d5c584523988be2dbc7e38d2c88bf004c008800f03ae2bcc91c89f70026004400781d715e6240c377896f15ea1c643848b4f155618dc2c280130022003c0eb8af31662217c22f894d16b60d6c91b8aed07ae2bac55c88071cfd46f6351876c9f03224c86e4f359bba2a843c9866e8b0b23fc0078013002216147948b008b0b161493091bd16de3cd47e3896712d2228c45088c91f0202727e3c49309323f1a79ad261237a2dbc79a80130022003c0eb8af31212241457b8b5f24df12647194f35a50a23f401980310f7e2d6c8de8b6f24de004400780130b0a2bb40eb8af31e6a))) (q (q (ReplayFast.packedGroup 6 0xbc018845106dd196632c8b3f071e2d1c23c8e8916dd19660398b3b071e2d1c59f81d700e201bc01780130022003c018836f0cb22d9c55c8b4315ea119c4bf897316c62dbc6c7903b1bae3cb45708b5b0ee6354443f896520bb1d2493a4b4380e62cec0eb802f006241741b784510026003c008836d0cb22d9c1f08aeb071e2d1c59f80ab168600844bc8b6f245e2594393874516a61acc918522fa0ba19645b3838f168e004c008800f004225e45b789250fd201cc59d81d7005e00c41b68ab9060a0f845758b3f245e2d2c024923716b636a4570825d070a397c14352378f222294414522f90fe24943f480130022003c85b903f16b62b849178d50968719645b380ab00e62cec0eb802f006241741b784511686004c007801106da0f845758ab9167e363c81d8dd715c22d6c12e8773070a354451a8a3b10fe297c91b8b6f12722a8442f863712961c2455552379e5e25945a98727246e3a863598ecc8cb341741c78b4700260044007897712fa26045b78af516c602ac923865912463a8459b4659a0ba0e3c5a3800f0022004c4be8af5015626045b1897716de2cfc57e8afb1a0a0e1432c8ae104ba2cda804c56d0d55196632d81d70026003c6f987450e7e48dc8048659252e2a82923c0130022003c35f86b116662c240a1923f8e8a49c282ec0731676075c1d28fe2a077207c4924ea1900e4a0c5ad4d098c6e1bcc33847e38f0e1f8a25ec43720b901ce59f831b071e2d1c1d380130022003c6848b0900e62bd421d897d12fe2d9c5b192a925622d3a0a1c02f005a07ec093815e80e701cc5b7800f002600446848b0902861cec5558937015618dc1c78b47167e11e4487831b074e25dc4bc8b6716c6363c25e8ab915c223e412e903a82870e3c5a38b3f00e62dbc23c890f001e004c0088d0916120c6c1d3814302160e1c51c8d4d247e1a942a0925115c2491c0eb80130022003c492890115721fa43b88ea0a4a3075c4bb8b67124a1f54480523f967e0c6c0398b6f121e0e3c5a383a708f2050c0858387146a003c00980111a122c24319864f155624dc25e8aa0a1630bbc42144bd80260044007897712f22d9c5b189251b1e207c25e414380e62dbc0a18b330156003c00980111a122c2459f831b071e2d1c1d381d700de00bc016815f07061aac0fd8191216212d44bb897916ce2d8c4929265084e10a420f8ab4a16301cc5b7800f002600441c78b47248e026c5b780130022003c8588a98a3a30a8442450b19ca6363c2b64b3185f212d2039c1431666003c00980111a122c240179183167e0c6c3a2896512d23a2417c807315e642c45988157024e48fc3b64b31966200bc016815f0d5607ec6b650b182862ccc007801300220e3c5a3927b1fd63f464c0802080e7004c0088073001e00c49288ab89a13050c5998b3f0636004c0088073001e00c468491d1157242c45b792b31d123f444b29251a56e1dc491792589fa32cfc18d814316664744009800f0d1242c45b792b3124a34245a7838f168e0e9c0eb8033005e00b439f8fd10cb2057c92889010ebe1d847f690b51296168c93287a710513a261c78b47167e075c03780130022003c236846f12d2259c55a87490e961cfc744500983ae01bc0098011001e1d243a5873f20120274555893b156a4ae615084a508494ade49287e900e625944b4887f05f235445af8d8f115e40fc04e8313256b07ec3b652b3802600440078af5071e2d1c21d91d11a122d3c59f831b074e25fc5b192b1a4ca2492858c0130022003c1c78b47216225cc57a50b1871e2d1c59f84790026004400791d10d122ae46848b4f0c6a245418d83a700e600c48588aab0cb224dc9288ae104ba0e1451a8aa10ee21dcc92c525183ae34ba858d1d1071e2d1c59f8479002600440078ab9122a0c6c1d390b1070a09749288b5ea1631c244a590b5146a0ddc1a8823b216111de48a831b074e11dc08c8386a1f708dc87d50a588724292957c74912c94a9e39985470d2547461a0838f02862ccc34483e7254d3ca657d898b160629dc2a58e830b0e1c9c30f87649a13004c008800f0cb602ac57a91d10e0a2aac499863d1e524744377838f168e10ec59f891506360e9c01980130022003c01888fb12fa2d9c6848351157208ec5ad87bd103e4ab64bf8020a54f00bc016800f253f058c0b3923383b604ea684c033002600440078031144e28ac4e48b13128e25fc4258b630f7e363c25ecb5b0ee62b820a1c38f002600440078d0915e6050c3778341168e01c403780130022003c4c0897712fa2d8c5b78af512a2119413dd27d1e5a027425392928287004c008800f1a122bcc59f8909071e0c6c5a383a724662d3c07286bf02862aac31b8e7f0ce22a3454b8d0514620d4c1aa84bd070a09ec59b4143801e0044009838f168e2cfc1d3831b1a122bcc9198b4f12fa2bd41a0807100de1c244c0897716c62dbc39f8143084e119454a8b090c9e37e420586e6a4a70a842125233802600440078d0915e60e3c5a39233249f196c055523f8c1e0272744d009013a0bcc2124a9581ca1acc54a8e88a16b004c008800f084e10ec4a78af4a16720949294ec78d7a3b1a684c13d071e0d045d1c3e512510e3e59f80130022003c018924f16de243c1c7923f16ce3984576831b1a122bd4225929f01563ad485d8aab15d624dc31b80e5254e) (ReplayFast.packedGroup 6 0x10c020831906360c7457b8f071569004e11a831f06a9004608a814c801f0044007801300de00bc5b7807315e625dc57c929115da008c93a8b630c5e00c45ad809d15c21fb43b98143121a1a241fa8ab9078637145818afb1a9a262c01985411fda1f243b289590e321c243498b4f0c6e2aaa039c073002600440079081005e2dbc01189791ca62d8a04ec0230156008c93a8b631036224c037802324ea2d8c317885f11b100be04e8023005e02ae81f8b66813b01cc01181430d1200bc5b390431b9a49c4312927b12ce48e44b4402f80e6004c008800f24ea02745b18af91ae21264017402380de02ac5a5803116b6004c008800f03ae2bcc4028143120e146c31a806f07ea01cc01183a512462bf46ee8673013a2be494883d721162bb204ed275013a2d8a011c0130022003c0eb8af324ea2d8c0118b47013b25dc04e8b6e805f49dc4b340238026004400781d715e600c45ad88050286241c28d863500de0fd494892b315da2dbc0118aeb078a0394491802d956e19ca011c011001e004c037929115da075c579803116b620140a1890707ea00bc016820502ba042c55c83c31b9200c45ad80130022003c0eb8af3100a050c483851b0c6a01bc49e83f5164e008c11d83c321264b0c6bf92d1124623b447a877701be039c57e8afb13223cd44c58aaf0bb24b0438041d780e6075c8218b3283af0044007801324b22bb40188b5b028618d41fa80e515720f04968406f8022003c0098af500de2d1c4b98b6f12fe2d8c04ec895013a259a038c0e525a101be007801100262bd4039806f16de25bc6e68b6680df01cc0098011001e01c4010927516ce0f647f1806e80e301cc24c800f0022004c57a814307ea00c45ad923115da10dc579890700de0e9455c88070476248c57e83771b122ad4796905d12d101be039849902861a240eb807100de003c1ce92bb08d2139471e81db026910de0a1868900e6075c1ec90bb1b5a0e6c963839c8287004c008800f16120044007801300e6050c010927516ce373421c8b4682872cdc009800f0022050c21b8af3165e2dbc009800f002200b40398af923022bac1e6803116b6201c1fa802f12de240c57a89232522460c57e8aed169e2afc6ee8377047603941aa835911ea23dc18e879f0572293221bc013001e00440a192c515f1050e0098011001e050c57a89731e5e2dba0a1c07300622d6c0098011001e050c5758b2f16de25dc5b390b30156389c5a58929124a2bb428d83a501ca3bd455c823b086d2cbe6fc927d24f5050e039802f005a004c008800f0252050c0b183db15e625dc91f8b6e87eb01cc0098011001e0fd45998b2f15e62d4c584910107ae2d1c4be898112ee2bd45b18b6f248e02aa5a9c0130022003c5978af30d6202ac57a897d25422be2597c3f51666410c03943f580e6004c008800f07ea2d3c35986bd0d7e2c245778b672166420421cc0130022003c010897916de1d146fc8965115649ea1fac07300260044007924f15ea0fd45b392a91b9a2d4c4928b470d6e25fc577882516c50fd600780110026493c57a80730d7225f44b78b0915f20fd45b7443780622d6c5978b2700462b145638deb14620d541ac843711ee0c8418f8439216a1bbc9208674a54301cc0098011001e373457986b916660f5c95052d98f0e22a422f52d78092426c6a8858ca5ab078409a52d3918e1daa968c8090a3637948c74437886e08f41ac52cf8ada1ab2966c1130e5a42aa019c031006600b4966527180de00cc01680130b4615cc7f6809924e14b362d185a70c5e209a95ec04925794b2e214831d16314b2621f80e106b14ace03981d7093235c495981e907394ace03981d7093235c41cd896705ee4aca960c63d25814b1e03980710022003c09a8399012e076c13884e9103202b2962cdcd00e5463e11d918f11ea35fa961c5110eea1e8293dd27b00e54b063958694a57f18a446c52bd8a8a163295dc07303ae128c4b3839b12d20bdc82e52b7821611b41ce409d80e612ac254809d20ba392a959c61b01393f8e0eb8fe2a56318d434b529792f60082941c6e52163186c4204feb84e20bdc8584f2787ae04a459040af82520e0a018c0330026004400780311e4e2bcc0578af512f62d8c74480130022003c7938af3015e2bd44bd8b6312fa2be4039896f16de12647f5527b895212ac04e527580e6075c0098011001e26044ba8af916de35c424c905d0e961d144b382f707360e8c1eb81349e4f02bc7935271840e1db2793c0130022003c793802100e62bd44bf90819b9a2be2793d08100e600cc0098011001e00c48838f27168e21bc57a897316de3fac25484ab20ba49c2934c2f504e1420601980312101499617b8270a4b301cc0eb802f00620f541b65251854a212291bc20509c13fae03981d70022259c4b48feb114607a413883a2a46301cc0eb802f00620f441b6522f83fa1d9a845c0e515d5082e10a820b06a13a2e3c0908a9d13204c6ea4dd7864e18ec5504d518bea18825afc50f1a192d0e28d8e8511e619ca59fc70913ed2cee3938dfc8cb3012451a8a391476377453b8e5914be3b2484d815124d242aa1c7c1ef1d1501ce0398b3f001e004c00889151612244c5af890f16de09ee3a289a280e701cc59d838f168e2cfc0098011001e19641918ab516862bd44bf897316c609ec5b74b4383ae)) (q (ReplayFast.packedGroup 6 0x4db609886a69ea301a47a85175927645d25a3c84d168d12fe35b84bea5531e3495452fb8c8e4bea762c31b1d893bfe1d58efe976f0ce45db536b80d206c403d45538c7a154a8bac63722e9463e404918e806700a401941438052050a25fc3af097d487e01e921ea0cf00ec83351679222459a954c5b3255147a618e91e89d8b0eac7624bab89fe2eaa78dc8fd1e3541ce5ae9072a60324349804585921e161277fc9151dfd4b2e1dd92caa54f243495352cd8d664b3225ec3bb0979471643891c49c87200c7214ff78c363fda803c811200d403648a900c9c5723ec715511d8fe24472960c90d258146c648391b09ffb1e2c7fe4f4d92723d3293dc78f24f54c4e452838e823f073c08f5159855a4562825c7832095436617790d8a5bf184498947ad8f5a4b7a592c21d1649478606491e0a6d314342d0536792fe32129b2c069002e005400c8ae0a6c725fc666536180d2005c00a801915f1350e6a1935ea5ab032496a535f80d2005400c8017173d0dee034837a9ea3005c7a8535d93c62a5a9adc3db16ed4d66225894ea6af08bc28687c0a6ab0c8c1c4535388fe406a9a8c01b048e349a9a7c43b1d6f0e9c75b534d867624029a5c0d706a94d2602483c705114d1e19a84a307354d16196812907a60e7a9a1c01b020139060248e41151d4d061968d2725e6006c934533f903e36ea99ec0e507560d4a99dc47921654ce69518ad2a66f0ea411d90931bb63c3299ac21d04994cce2288952a66303541b8532f8546210a7c3cddd157e3e1a996c01b020d3ace2378eb2a3ef2afc1bb91f6a657124c4b353298036086c6934f879f0e19ba993c01f0a794c9618d8388a6470e2472f8284a6430074080531f9b9a40dc099531da44648342d4531b849a0da298cc7730f9547b619691eca62f193c77c531590a226ba989c5010ad94c463298900a61f0cbc480530d88760c6c1a9530b8c7a1cac7414bab8a5a2eaa7aac54b1ea94c264598842a60f1bec28b866ea0630e7481883a0a60b278c0a753039032345a69fc655120134c61d880e508760c6c6988d3ea603044c39a8694a1d318148744d458cae351297fc24706dd131e4078049078e131a97ec22f05094bee47f865325f3040c1b74d3f88f234fa97bc5c50dc94bd61e09210a5e70db40608d26a5e314142b652ef8a0a15ca976c18d08454bae27f853ca5d3063437552e78e4e262c74152e589fe14e25a3c913168d4b8e1d48b18a5c32afc54d52df89fe2a9a96ecaa1146a34fa96dcf6d04dd449618f9124a58f059c0b280c102754b1607e8680a5771e8447a8354a56716a490685aaa553219c29588410c32142a950c48d252206c467f529187a20daa8afccf322bd49a61cf926907394a1600e8102a4f70a8c423525986da0da40de9258a4ef0cbc1b49275889a113c03d527186621e141b683690f761ef40de85eb24b30b3403d4d198f1e20cc1658d191ba5493e19d833d15ed492e6c1898b22ce1a4c34c888b11e618fc320924aa2cf360c4c59166a48f0f8402850558d6e415291fc6470cfd48ee3c287bea473195c32a8af6a46317b40e0807aa0eb190c83a522b835e0642910d2190e3e37bc690921d88a6253290cc94f1296115469052178c6e1aec526446396a6118c4a751ff958228ac8ecd1f50f41467631787649d572154755518d923e45945e3875924c14596458849b12cd2f1e5e38017002a006457b5151a202322c4bb8ce6a20325bc4be8c8c9e63322c63b8f3118c12d0e35d8b42a1bf03f41b550cb805600a43d250c78f2a47d285dc0f701fe064285ac6492476399a7ecc0cd1fb12eee5dd8017003200545754b57863624545ab50b386360e9c1c250a18b5648842d3508b837a0402840d05d122a0e141c3825d022a303282eccb518d6244c8b2503d86da031c6934d8189de4542007c00f1b0140ce0079216a027003c90c5011801e4872800c00f23193fee00791d89b23003c6c84ff9801e48aa68dc00f1a353fc6007903c953b003c54e4e49801e39227f1c00f233912c600784b09f43003c86f4e2f801e38ba6dec00f1b793dce00790c69ea3003c8504f3d801e432a79cc00f20013bd60078ffa9ccb003c8084093801e024a72ac00f1ff12e4e0078b928123003c0484041801e010204ac00f0129010e00780429c7b003c7f84045801e01125cfc00f173d38ae00790129bef003c79e49a5801e26926f7c00f1bed374e0078f509ba3003c6e84d77801e3e82693c00f1e71348e0078e649a43003c72a4d1d801e38aa685c00f1bdd340e0078dd296df003c6914b67801e35da5b1c00f1a4d01ee007807a96b7003c68e4b53801e340a5a7c00f1a412d2e0e081b508412d1e1d491fe954f17ac29c4723801e2ccc5538d0311fe1c8c34081bd129d2cde4328b328e47003c5998aa70e452cce38c894a965f17742e34b27857e211a592c2bd054929365508afd1245270e22d81bb129d16c6007845b154e16c403a8d1a8b63116c2d8894e8c0306dc27345b1801e2a9c6fb4439836a064221bc00f154e340c231886d1ee50fd6126836e871f1e1c3f341d7801e40ca0a1c51d0a2a342a055cdc30a9a16c44e1409d8d2e180434a40319afa2c94018407384b642fc3e5406f8d2a0e3c0a64033847200c61198d0c805f18d4339823b002614541aa835911ea0c84942879f131a0ae44d94023801e) (q (ReplayFast.packedGroup 6 0x1ea068c45311fe2534160843901a2108aa43c8fb10922dd486c54858caa195c570548388a63e7aa40c719129d51fe482890918b547ce3b791f30ec951c6691947128fb25344a58721202151ee09281eca8f31c6c6bb54778516210aa3ac5dd108d51ce4a7894b28e321d4808546d97061dcc71d504f8fc2413c3f25467848e1efaa27c64728ce513c65e54678c8e519c65d864d0c962c24a36897b196e51bea3288a311424a5400b546d8c8e519ca35ccbb12fa31faa34c0510b450a7e14f8016a8cf191c7f88c7f1302282c65b546592ca259c0f587490936005a230c8ff048611841b754638fce1f8440b856aa8c322c44b3545f8892111c03d545d902e350aa2dc95328b31154229807aa8af253c4a584551b21515685d836ea8a70a8c1165451891a0e6aa27c64712de25d44bb8cbb196e347463f544d8a961cac649544b8e564152a24c3af064a09542c25447852e1072a22cb5312a5510e44b88990029510631786a90b52048c028543f81e21a02a1ed43b184e1fec665543b8fda201c614523199a2201c617406980d248c2923c069248d49660349258a4ef01a493b522180d2488290cc069243149c6034927083af01a40eb400f80d2003a819c0692065404e0349012a02301a4808500180d240027fdc0691ff536460348d909ff301a47fc4d1b80d2346a7f8c0691fe138a60348e28953b01a454e4e4980d239227f1c0691fc512c603484b09f4301a47d04f4380d23d0a717c0691c5d36f60348dbc9ee701a47b94f3d80d23cf279cc0691e713bd60348ef49ccb01a47324e5580d2395200bc069002d00560348014803301a400c501580d240526fbc0691bed269603489a49e7f01a479f4def80d237ba6e9c0691ba537460348dd09aef01a46bb4f1580d23c52588c0691621348e0348d229a4301a46904d1d80d23472685c0691a15340e0348d0296df01a45b74b6780d22d9a6b6c0691ad901ee034807a96b701a45ad4b5380d22d4a5a7c069169d10e6211841d03c610e2a1cc81b113a157c3f1543780d23d4400a8019002e01143f154358ee61fb43ce543380d21c44386807aa863191c3414a418d6a2902132c90512120992a17c1b3032150b6165836ea21f01a400c910ea857259c9b783a2a85323ec2f585ed0d09509e6708479190d3fbe3518feea84b244c6c18d0527da23d41c454238ed21db42f28312a8431d146fc896505f212b49c981dd0d56165c3b6541f80d21d146fc8965094e35b435286ab0ca604ca93ac06924e9507616682cb06e102a607c83dd0151506e0348b5310854446034801922214dce034839f0fca4dcc3f05419836a4e42a0bc97b12fa321aa0acfa50d4e191c32981029f4b03040994e7383d63e920a0c141222912ee1d4825d12261fc43b9823b0f422af45638d831a0a0de451893190f9a0e141c4807305020d441aa860303a60ac425d81a7137639caa09c8fd0fca3f3c17b826ea82301a438b871b00f5503e19c801b1b260f540608b8aa81b1c34375540ba812339c4998cc8a81324c449b8cc6a80f337c4988ce0886f01a400a8019086d5016423884105e60a92a01c069002e005400c8ab4a7fb01a423193fd08c237baa00c841108a1e3c9ffc2f105494ff603484630e3e346a9fdcc731276330a9fcc0690e261c548088d1a88c701a4231894aa7ef454467153f598ca25dc63a53f380d225bc0eb8c48a7e301a44378f5315394fbe034853321fa1ee43de8e130bda0b2c03d53ed84ba1ff43e6513991fa23ec0f491389383184428085c682db01a42de807b0e1605fc37340dd9362262406e816d13814fae09783a2a7d30cf419d8aeca7cf007409a53e5916225b29c8c1e127214f8e20b8846a7c306dc10353df85f20bc442153dd90261f829edc6bb100a146c2c353d9902e1f829ebc18508454f562ae86a4a7a719743d053d1895612a45e153cf840a1db2940ca13135d074636686c903a24a029e6c49d09362f0a9e5c30f09d54f263a1874717852ade55b8922a78f01a446d88d9061e18b46f78d0b12a94f160f380d2a787212c30f88d880a301a402853c188fe0c8c1c653bf86261d929dec8ad11324eaa9ddc97318954ee615d8310a76f01a43b082031aee237a9dac97118894e8628d93a0a76709b43f053b188fe2a8458d8960a75f0b2420e4d1980d217142de8185031a01ec68c8092a63b01a44b98971186e3114412862f25560f8c028931ca75b146c35786350ee63a0c9d28a9aa75731149d4c97118954e9e28d86af121a18d43b9854b0fde4e9454d8acb1d0625643e453a5957e37743ce893f0cdd488e03488250c5e4aac3b283e300a2488c2d484f91c014e8e28d854b27431fbc043539f89aa1db29cec6350d5e39da9cdcc35064630ca752c3a71d494e666398c6f183631c45e48c4d17122d1a9cbcc6f0476306a7e2cfc518314e561d383bb18314e4e0f384aca72303240c7538f80d225a49b98964a71b1fbc3f58c98a717311461d8c43130e30e29c4c069002a3fea9c3c23b1d6d3bf63b98efca70b06f42355383884a088c138538183d24dba9bfc4a924694df618d8635022a039435983ab24be28d451d8ddd1cb2297c33886ef00dd4dee71d8b82a6f301a400b8019002a2bd29bbc5a70b52178c29e53758eae392a9b9c1e71ad94dc66598c7f196e308c21d884d07762c629b7c2f71ea1) (ReplayFast.packedGroup 6 0x1cec4c0915119c20d940699183032632bc0da81b3205e25544378cd286cb240c4828cdb120e32f42b08c9f10221b0407b836501e632bc690902f2132334aa74c6a329d9539e4818f3d120e32f48718461120a336c19694e729de2bc4a7493eaa9df3cf4481890519b6241c65e84610f1253bc0f494f10e864e22a78ccdb04da536aa77c903120a3cf466d8907197a438ca73846129db0cb4a75c3a329d309b480054e79e7a11840f594e706f6240c48387431979539e4818f3d08c2438ca72890519b6241c65e87e711f61e24578812f0d5153960f5861b05f2536600a801915e14806a3e87e6a1c7240c4828f3d19b61e2c1358461120e32f42388c15065a245c61890e329b2327c360804929ca15042b486a30d3a0e8c1cf81eb002e0bc4116822f048e0d9466994e7158a36ac2c6850d0a364802a73c8e70f4235fc2869200a9cb1e2c135832d1d721f9c30d947d1e8a07a49c494d31ffe091c41754d992063cf44838cbd120a336c3c5826b08c215843f3947d1e8a533e0f494d4a8fb186c0f582f9002d438e3f488111d72158464f41f183e2438a988c12f0ca61ab2525d4db073d11864818f3d1862240c79e8907197a241466d931129b2247448d891908e2305419684610efe51f42a085690ace158464f804929c232344c08ce1102621bc3dc87bb0a1a08bc12382490b1a2bc46f78a7b025e25541bc836114960a12a3ec6a5065a191c329865115e23ae49a8881307a25342230c9031e7a241c65e890519b64c44a6c847128fa1a9447d86530ca22bc41358eb90fce11844f3894b191a2314a674461997a536435286530ca22bc45df871f1bde040c230547d9e7a240c6698907197a241466d931129b2246c48c8471182a40bc657871928f9538624b94e0a8fb241c79e890308e2305448c891b197a241466d931129b2334c8178caf289e15842b3867f154e51f2817c903120a336c4838cbd0ac2327c024854111d2239c28d858d14e62afc6ee902f1d09538ea2786a6a9c30dec19683d1092a4e241cf54d9865a339c8a8897b07a2125c24a8ce129b215a4a6fc017298d5366a6c86ad073e194c32894dd84d62bc2a6cc12f0732534ca5987e6a623240c4828f3d19b6241c65e832d2622536409794b3120204bca5981310ca22bc413594dba9aa1f9aa6ccf450d5a535e329865115e14c46196856729ae0e8c7a287dd26222bc2a6bc32d025e1a84a598900a9ab22a44539388a9a7227444f9388a9a33234a67c98119c1533647088d9058e0c42a65c9fb13653cf679e929389564a4aa5ec97b196d528644d896a9e7b241448394a109523cf465a94c3202b22bc9574f3da94212a479e8e4508e21d14a5e94c5298e405435688fb0ca622945cf54c78ace15a400a8044a98b09ac3c58017115e3edaa5ec745120a32149b294c70d5a53144be8cd912ca183ca5e84611bde1dac4a794c98372081aa63c7451ada2592a62d0150d5a194c57054c38032005400b8b08a98350dc9af87d511f61ab2a50cf3d065a241448383a3294237e465a54bf92fa3362a2ec26d1ee61ab27fdc80d18513cf6a2e812f0e8a3cf47fd8964a97b4f843b654b9837e040a7fdc8a311423fea6a8c58d1aa21642a5bc0510b513cf64828f3d19aa5174a5b890529721264a5dc981190952e63a288ab12d952dea2e9389095237e28f1c97b19b13cf6a2e812f2956478ca5987e70ad21a8c79e54b580f614d433f54b38f161e2402051e3a8ba04bc1cc826d23c63fea693cd27020601d41264e5d9cba053aa56c7e104da350aa2ec471120e04d40668905196a4f961968d2e9f2f0b0c0564f3da71212a49f24ed58c1615aa238c32d07a63cf476a945d08e20494a5594ad1ff63e5c04a826b0f161f9c30b8964a963504434054af848e0db27cbc471024a3b5419683d31e7a5174a568ffb29561e242b287e707323e5aa56c26d09520e6aa55c8af11624e22a51c05302c911c679e945d07a60cb41cf8ed504d6010c1ce84ab06f61e24a518ff708e152a64c08cb688e33cf4238945ca94f092492c87bea02b405432886aca8bb3cf41e9832d120a241c65a9061025212a42559365120a241c65a87570d5618644b24ed587a60cb400d812124d20f4c1968121073e0e7479e84ab06f612a4077801b294622bc76a88fb1716517402981629dab0f4c1968121073e0e74255837b115e03bc00d80d312ca12ac3a98ed5032601d40d9824d06e111c619683d3073e0e74255847106f53cf6a5183d3065a24144818907197a336c8309345025209b413594a50086194c07790cd01a6014c0f1815d1e7a12cc0ff8192a94b240c4828cdb120e32f40948567294d528e1e9832d120a240c48394a3197a336c8309345025209b413584a11ee6529457894a78ca21aa2a52d34507a60cb483084a104da3dcc09486530d51528e1e9832d09464d1c1ce9061024a32d4a50c26d1ea222bc4b3416d8e8205b2a4fc33306622bc2a4ec7ed075a248aa4dc635121a1f4aa4cc5ed2932139c0dd807b0582108420e81d9067a1c240c854998bda0b1c03d8b4b05ce217c0565287917e251a115c845108208ac1524df1a50e37c2a4bcf2d12ce22849c4549581f20daaa49c32d268a04a48308f37166a0deaa48c6f30d99523e22c845700f5523678f923f037a17ac03d5489a9121b9aa45c6491cce522637281850b7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42ba481c98112f632346e88ce6817f02fc4848902a8ff225c44c9388a883237c17393b8a20344048c6cc8912e6339272bc07b291e52520cac64f0ca606d472b81950bda177c93d4f498bd2523a482c32b1391240e7a4890318c651fc8c689049e7b1e1c45283f0920b241479e8c5ca5271d144b550419be610027e8c0fd28613cf64c08c4e9be705bc82049059206242405f8c6328fe24147a4490785ea09ba482c7451be502fe48380bf120a3cf47e850cf8efe205c9f74fd19fa222bc458929329853f464b38965095212ac3a494c29e7b02fc4828745123e35c44b489651fa212a4255889b298a005479e4905a19e24144838cb5017e37e46b884a9190a51044c08cd4a88325a46ac84ab26c94db6094930587ae0e82900c8a312cd438e456896ca19f241405f89070e8a32d27e8c4a90956006279fc6831c26040279ecfd126c13a262b380449b3752cc1f6804086cb1afc35d8c02817f240c61883651206312c4838cbd120a336c05f94d704d623fc74483a31e7a1f74646869d1b3631e42148561193e0e7c1d28647195e23ec47588e71452334c4c0915119c221bc4098a9d1e76253279ec903120a336c4838cbd017e535c13588ff1d120e8c47d87e7123a1aaa744c903120a336c4838cbd017e535c13588fb02621a84a6d4d9b8ad23cfc24f84a129812476a3e94e492374dbc3f249198262125c1d147dd8ad2125c24a94de87db159c3f340bf9206241466d8907197a0d9405f83ed123233844c08c8d1236006c6cd810900ea06dc0de891d015a139c24b87dc923b0ce4136849527d5246e0828107025243341028077037e1a9c3b78743062524661f680bf123a246c481890519b6241c65e8365123245447448d9b02093a2606a88e9003600746cd810900ee01d4744856110365102744c537193e32bc6258c3104964b447448cd297af123420f491992060fb465780bf01aa247448d83651896241466d8907197a23ac47489190dde06fc338810702122a5c00e90cd14620d541178bd719a639c611d8c3097af1dfc4098d749233240c1f68caf017e035448e891b12320d94625890519b6241c65e88eb11d230c47388955084e06f41a98107021228b4517801b219a35046f58c9f231e19cc669850d0efe204c83143ed817e247448c83651206241466d83ed191a45444c08ce10e32488433f850d1862312c47580d5191a31e42148353145a35044738e7112aa06f423282c921322f5c6694e7191d6239c425886f1ce2334a1f6c903120a336c4838cbd07da366e8668a0180a646022dfc3130edd0fb6481890519b61e1c4818c1506ca241c65e890519b602fc1f68c9f1862012406a891d1236246462588eb11ce16fc500881319a608ec1aa8d9b1e7a28b40858a0914e6350435490070f3e15043eb82fd109641942c74a01964627fc136826b1ea240049b645bf920633844bd8ff119cd1186685895487db15846d0828d026204bc3a193892966422c080826d092a1f943f38075036e139c40d928e817f240c05f8c3084cb04c4a6a40bf923a246c48c83651206312c4828cdb120e32f41f6810b025204c409794b3182a0144132825307320e5c136826b1ea23dcc578846119a6280465780e50b7e02fa817c97b19c116fe474850d0a4e19cc64f8a9700924c1205fc903176a2fd41b28c4b120a336c5b690630a16205c2df8c9f199202fc77c8c78940314b4341446191ce08ec2308abf0f4214347ac446193ba2824142828100920bf464f8461195e03940a681ef099213a46464461851a18347e942659206241c65e83ed02523054097890519b652cc098810b123a246c48c8bb506ca312c5b688e908c23384a6987e70fc243742a085690ace204c64f938915e2334c02482d1041208ec0388caf1b36035c79e8a0914e60a142c682650a22280279ec8eb1c63239c5194d9b91d643fa230c903120e32f41f68129182a04bc4828cdb296604c4085891d12360d9462588e9130225ec6468ce7230632bc072846119a64b4464f856129aa0e3a230c903176a2fd41b28c4b120a336c5b68907197a374477c8cc918f202fc64f85611b3502fe072891d123623ac4748049029e27746ee83770ce219cc74a905f224a1bc428789af130a05d405f43ed9206241466d8907197a0fb486785670d510fb6481890519b6241c65e8365122e118479e902f07da0e7c136826b200238c4578502f9206241466d8907197a40bc135878b1e8a125c24a80170ad24804356502f920611844828cdb120e32f457885670d5a53ac4838903197a125c24a874300313cf6481890519b6241c65e90cd00a63cf41eb839f294a537279ecc8d22a2260467086a70d52057c3a187470ace08043b08af11a423d1400b947d08e30bac46f44619206241466d8907197a006c0698461219a014c05786a70d52057c0f294c7040209b40c9849f27d5118600d8903120a336c4838cbd06ca118423893eb03c612543eec015298e1d0c988447192060d944838cbd120a336c60a801d123a246c48c8c4b11d623a412984710d5a15843ed87dd193e538c65780e51c824b441178d7519a511c6136801b2001118648b83ed073a0e7c0f1826d200251721b2c9051206241c19684711e7a305465e8cdb08c2438ca6b94e70ad21a8c2b385611c7a327c61886c1102253a40f594e106f6531c646839f093e) (ReplayFast.packedGroup 6 0x34d48ab9585012a560c40f881511664f8c4214d358c92455c4b18d351085455e3248e67082a2f9a7dec94f08a61154204947500f52b2648e87a927be3f9c8ab8fbd03d62b24411958295933ef40f58ba7123a1ea49ef91571fce55e4ac6861b1592560a7ded157123a1ea43da8ba725ee3ef42de957922aa2084abd5157923a1ea45d3915712c6563442186dd27c7104c5f35157974e129c249891d0f524f7c3da8fe725ee35147de809515ea16f4abc91551042505c88750e7a4ea0dba48ecba72a02192448e895308a61154205915700f52476a1f95012a8a2e9cac993e32b0a3f9c3f4891d0a4a2bc457a90e72b052476aa295850e4e192423691612b1a1bac43f861b123a105c00c93791262211c57787710f0e4d944858961163a2b342c48e3d298550fe39f9592a7c754043248ba71fce0be424793e32b1a45842cd943f0d0203d48f95519aa323382ac9d5010c921b948b095918b361d92a80cba71fce39aca9b92e91f7a4f8cac689630c360064ac89501108e10244a955918a760254ac1958f904a2074459558d9082211447d84170dd54f8e17c8cf301253ef637286e911f64f8a5d3c94b174e563c2968fe70a6655143d493df0a6a3ef4ac6958f2a8a2e9c3d48fe70a5a14cc29a873f1f7b19249ef8e670dca3ef40c785c300ea06cc0d793ff12a6210c57a959115e225bc5798ac9903e2b22ac8c6e50b862254189876aab1f2e9c3d493df1fce563c0f58ff700320054ac4882310420084ac8894b26f156460f5801512f6443aac7cba70f524f7c7f392f72b12208c410958b1f7a252c8af4fbd8cae3ef400a558b83c6024432b86e6a2bf457c57a5589aaf2562429b515fa52e2bca5d3c94b1fce2e9caa2955722be3f9c5d395452b16563625b84b31b9a560aac5cfe7174e551439f95578c921b9ca978680a2bf3f9c5d3864905f20bc4175958719e6457c2de80930b3650fc34080f701ea01ec12782cf2aae47caa00cce52a9a338a5d3ce6b2a6e561c5d395590dca3fdc30d92eb00f250025d3ce6b174e0064375853d11f6562603c9404ab0f0be480c9400ab0b005430992e98cae4ba273ec3331cf9541605f950519c9560e39e94c500320054952d2a526f1560639e8019002a530c3588b00aaff1ad43588c8eaafb55d4657557ba05e339c671897519bd55e62ee84fb0a6d417662a905d184555dea47836eaa2331d4623831d080147f6a88953523f955d664f86af197955ce18e8429080155c6673890b19b155be04d84acaadb0cb41b65397a72e30d2ab5cc63075a312a043c54b010d55a61e88b8aaacf1a9c5df9389025e158c022556589f215aaab1cc4512fe30daab0c24f059d557e00a8020aabb0104934555b865a3552aacc6550cae02525d3c019002a2e9c29e555789a21dbaaa9c0bf2aa63392aaac0bf19ae242c672502fa05e5534672552f818654baaa9c90d1971554632a86570125553e49484d50edd55364b88cdcaa97166c2f1853e88cf01dc03c8466aa93339c66f89791915551e641843b1881550ea9c8c631226336a858c243059d3f9e8588fe72a8a550c00b527f99aa30ac64c8c5d181e49fc65b502f92de40baaa2c1eb03c6399aaa1c78f27bd55061828c82aa7f080c03d5505817e243c62f4fe7a162007c7f395050f0a1ed4a9e953f002e062c0f586e90b7a0a8c29b8843102e2084459553f86760bd414e822caa7b12942538016aa0b54147f3553592e25442a80c8fb12a6102c3754fe7803e006ca8088fb0f5214f473580771fce1b92a80d0b12a6a166c9ef9501002d54ee7ee893918ed54e6485890f18b55396a728caeaa6b007c29d85370f0a1ed403b85dd2a6a54de0f581e30dd154d600d801706f6063c17886eb11fe08b2a99c4ab0952005a858d0b10c921e3c2e1884128fa1b92a98c3372a5203fc121807aaa5f06c40c744c5863a1312a96c431266d54ae3f38225120142c62e190b0aa47058c0b281b7020d547e05f951f1971543e6548635196d543632786a4a1635434a8787852162548aa94d48f2a4f0f441b4552598d618d463455238132007c00d86e9031e01dc0d785370b361d9aa90c5950d49547e05f891119ad543ea8680991cd6006c00f853d00ee063c03c86e90c3650027a3d50f1e8e32f286fc3dd21bd4fde88093f6aa3b0c4446f551b99a22ec45f88cd9185e318462484bb863612eaa8ccbf5176a30c46698cdb18962d1c63155178f162402a8accd50a963262a89c27504593d1e4858f46aa2333844b98c86aa1f24447a3550d8b8649eaa85d50b122a244c65a550b98aa244462d5509803e14dc2ee927aaa0f0c6c1c255059cd649eaa81c0bf18be245465c55018e8253fe0ee8766a9fb178c29b51eb874a0eb41cf8bc6a11f06140de8422890b47ac4e48485211d33ee67d8384a9f717b442054f980f616f472a54f7865e210c4308d7727af49d49eb54f583ce078421254f383c2032409d53c1921e4f02a78ccd90de633026d5c54b0c6a161c6d589eca9df01dc03c8468a9db014c0b354eb84760eec14254e99042275aa73c33d08495396358873b1979538e1d280bf1246454435f83dd18294bde32a92f6a9bf11ec23e8cf6a9bb0cc419d8c4b086231e2737c0bf078a39baa6dc8fb0efe536635486a70c2e4bc2a6bc7470e86531600b94d8a983178c2f4876ea94b125427449098e1e)) (q (ReplayFast.packedGroup 6 0x38d4b154eefabde4a0c777562b9e7257ec40f9548abdb3ce44118815103e1ea4afd8e232bd958a693596278862454a773cee72a7e0dbc32b95c8ac4b4e6461a552d909a54b2b11cccb185232145c18c42ac430cb41ea956d120208845c5561f990a11bc62d561d984231f461d884d2595586e126821d108d54fe1b7836907c2040a773c8ff0dd644dc7734f399e721c24a9f56199bba3b22a9fcf392a7e57ecabd87051042388ab00c33901253cce12e8f32a87f50fcb008c34a82f04949c453e3a82e4f8ab0bc64f0e761b9279cc94b1e71585646b84e8ac270e6c0aa83a2ab7756ec8e586b91921581e30b856cab97281484d55c38c9e1ceca9040c98192010286ad0d518f1381e3278e06a88707a4a21558988f23192a21c1e10dd1435e86b8cae9e7354fc3d495890a6a57ecb0387b5062a570c324928327ee4a9442195d51e72399ca2191b5057e0c3ca65c76109cd510eae58680a54b2264a2192a49e73532c79c82952b5d570ea9f95890a6a570cb035441a882210aae1c7411cce570c0ec88cb0ed55626a9f960710421ea4abc85372b12210442385e3112e0a7cb08c7410dd207643b5560f81f652c2941c5c32505583614a8309059d582e14f822cac13312c1df8c8cabcb5794a975607abf655eaaf6d5790a6e562442088472bde01dc00d95ed013222cab02c5c30e7a1b92b01c741245d57e665a8ecd1819564e47f83a31ea257e40215113a22632e465586b31821444eac98ca10d723012201c40322261002ae2c9352b89580621d8c649f5306cc7d443e787ce0572affcc6b18aa31fc237905cabfb31447418c5aabf70c547cc55f991fe099c1d155f791fe3ffcaa84601837a1802a65c0750306024c152423fa99608faafacc8708de3172aa0d541184d57ce1918c5eabe34d7c7fe8b9eaa7f56cca9f55dd81820102ad9d5b3129554fea9f88fb0c92195c700853d2a9639ac03b80791082211ca0295ed0e825772af6c18f053e186c374553faa7e57b4abd55ef90820bcc42355edab5a1cfcadc86e50dce166c73587672bd70764aab5263802a4de400b926329894ef69de8c48abd322b480c4e47997632b46248e471825579e1d284e8abcb025c45995c2abc7025c45955e1915a577e14a88428313062404855dd8dd21d9c0ec818eabb725c462e55d98c6a47c2a9fd53f2b6627daae6cc6508f23132a9fd53f11f61924700853d0a7639ac03c8841108e501444b829f0e825642a9fd5ad2b9a54fc89b91612ba307f490555c58862100aa9fd5c52a7e2264a218897254b005c95294c4aa7f571c2cd95cd2ba214bc90591b52a7d575e35480c11c7957563c795d3853e210aae8c53d1cd601e442088450f1e56c415255cf8f1e0a6442355c382fe0624ae1807aab9b57149fb55cb80f60a9407a8092ab931b94ade86eaab8f458441588930f0e2102ae2c895062a259aae1d0ad01214e6e65d8cd91d063272790cf21273557061ce839b0082099c9c455bf88fe314aadec1e52a5d56ee60386b5180548ce44f95b0971f31dc23f8c6082c7059c5c7923302c556e68b085390bd21b92adbcc7708e6322aadac23b189156ce3878e00ab630c3446f55af802a063aad6c7051c0156ae2378c82ab530f7c1b555018e7a18728a5c32f2295165640f88250a710c562ca95010629569e17882eb059d540627f84fb0caa211c9ef8cf3082e1bb40f59500a7c7337c4c08c8a923b0a6c4234315923a1c1418a515792020cf419d8e3ca2970cec12750e791fa1e3c9f14ff7865e439a18ac91d0b2a17a47008e230f52205c41083150e1601ec7ded3df05363eee42188470b8622ca203cb6f08a63e8218ac91d1c02388c41087b50f5216542f484a509260c54385807b0536101c42386d717cd101e2098407059d165648e85e922ae1ea43da93df1f7a3eec2ca4fbd803e357c7fb81eb0031165648e8705123a16548ab8e2310421c24abd4e378da6210430d88b28b2b455c3d487b5123a17a471b8d5f0b2a3eee38291549c6f1b4c4b188408b2b455c3da87a9123a17a4377850d0fd216546af870b0e0a1c2403d8e230b36205c4108e370cae1b5c423829922bd38dea8f807b27be569c7de95a527be3eec71b89009f7b4f7c255914b1f7624047de833929862c043588af2ab4f3b64ad284ad279e523c9cf836906e20ccc08155a583ba1db271bc33f1dce38dc00a4d5f8caa357a8a5c4ab093224047de83370672452ca619111221e2c041e4958caa1b24047f08333012116568ab87a927be247432789011abe1654a1986a703ce032c7dd80409abf00742e28d5e8b2b388c2ca950cab4730c46259153182956864bb8975190d567e385807aab3b32b431a8cbaab370cc41998e3caa9347f4aa45599837e07041b74fe781323f9aacbcc6b022a2ffaacac2f912c954a61969528ab271afc3588c06ab1b2adc7645569aad2505c66e897f19115616624937d182555a66458ce31302337aaa2c3d32ad9540630d8018a2af24748ab86d32b0e07ac38285e91c024bac00f8ff70031455e48e870522ad3eee14c80170f1e3eeaa3ac32d2ad150fe218842b186d4f8e0698090a2af39ac700801d0caa357a238c2f908e13f9e04d84b69f7b0cdc19c80949abf2b243764d35a022357a5d3c76d09aa24a2564c1b503c6063a48ecfe7174e24743d493df1f7a2b2429686492a8a) (ReplayFast.packedGroup 6 0x320c63e8c7f190a4eb463d563d8d5e1acc601563b992a329435e8c0aac734e9c63d4411882213fc27d853a9d33314c74c8c04ab5756ac6375637a9a23394ad0ccdd12f23222a68d5a129a156d661d823b1841542693a841ca50718d47414ceb847630b257ccceb07660edc60e4aed8c1a186c46f453b8caa44dc94195ef0031104618a846715da10444a5853b1a8a1b94ada896908ce17742ca83152a9258ec2238f608a77252c18a8f99062a119cb1884111ece14ecb1b95092c7114ee40f88250b2a458429d85e325d22bd4578897315f23ed45c3563b8bba16547735637862a119cb1896372c734ba47735637ac6e0c54233963108222bb43098ee922c22074af68900ac6f0c54233963108222bb43d48815250657b45f355e58832211aa84c6e1083e0cf4773441195da119c18a84112bca58dca449509088e55a2b1bc94b2c671cfcabd55e592aa3e64abd441195da119c18a963308225224a84844714da4fda208c31508ce2bb4b1996312bca58dc97486eb226e024c208884512962254ac156378bba39ac809945f0e7e4fdaaf2c31508ce2bb4b1987a912961cfcaf293f70bba517ab19cf6112aa58cc6a28af315ea25bc5368af0ac673d84b1992e9226e024c39f9582ac673d84370841f08420cf4150883d0122259cac15631a4f61b8404f4ee991fa1b847744f6186763d82af6c33d081a4c260499308abcb5794375409f8676027aae3c78f1dcd56c645195b0ab6b1b9437385dd030a01eaad6c81b2b8d542657684672912114c4a954f98c2e186c3f352f984d2005a794c29704592bb623383ef1ece0c5428688fb11fe192432b8f2925f253e429d8e6b104a49ecaf78aed0086010455d8035154a0254048948500422ae41d18bc7168e12eaa7cc6491e524be432b88fb08ce0c5440f88232af257b2a2dccdb1862327c65e8c63191a12fc60a533399aa25c466d52f9902a207429d4f29929619247948e6b0cae119c97c93332c61511eada8c2ea667192429e807900ee23eca7c52f9a5f219247948e6b0cae23ec23383152bd94be64a58f290c9214ec40d96372af547aea138c5ca2bf321423c8c5a9e53195c794881312964ccc8af4f298cae193c32488ff0c663d9c233850d0fd2547c97c95792c5a511c5798b0115da010c577804101260254a428b090d5e47ac7948922a88f1924abc927b08cd4cce32484672a124be6233853128b6208432b915f08ce0c5493d88ff0dc6027a7b3c467062a0cbc97c93330bd219f4a1992751ece3fda999d2f92b5a465c07b80ff062a3e6432492c508ce58cc999944722c214e403c85e324f6093473091f2a88f0cbc297882524ea01eca238ee6ac670cbcb0dc7a9120156e6197844521bd56ce29a8ff6ab5b4be4324868101ee119c99983152b6658bcad6881b22c256e489b8f992c361cf4b1955ad862a119c97c86490d0256ccad6882eac5f192434095b32b5a20aab0dc0932b0556b6324868101fe0cbc29795acab6703fc19785352b5b49d47cf807aa5f3119c18a92f91c0256b471152f988ce0c54ad992f90a76586c41292e926663e64b175637862a34dab19c32f0f16005c14e84250dbe2402b0dd2f908ce4cccaa583152b664ba4b0d9631a4f62bcc57a896f15e158be93d8ee6ac5b062c3a086e8a5f3119c18a95b30f524be440f881525d257b67cc9616a5f3119c18a933325f234dc3da90992af54be623383152b664cccaf692e90f6a208429b807725f24fdc41085370bc6586a97cc32f088a479497c561b8e7e1d92a7cc89529f1585e93d80952bf5580e39e95fb908257bc45955ed88ce0c54ad6882cabcb104442355ad8f6a0cbc29892752b5956ce19785dd1cd649d43da95ad883a3bb47fb829b26d5119e48495b308cd510e5c48bc918de306c63884bb18993ce6a2181349dcf024c04a809124c5119e79c84670c922424ad691971dce20749cc55c384da0e6a773cf3908ce465c48495ad0c923b9c41293989dcf119c8cb89092b5a19247739399a2c25722773cf3908ce465c48495ad0c9257ec18a850d0fd2166c2978ee72c5e570c6e696031e8e56443b787270e7a080c102926300f60404184801b04e65794a9d8f21052a0bec43f93bd273233646688c2f18c22e3c3b9823b075225845198b1aa73325c49cc8ccd19aa30ac65b8c5d181e1dcc11d83a908fe497c5198a34abcb334c63c8ce719c230c4625952d18c55616aee92689dcf3ce471a8467232e03fc32489092b5a4b142cd91f288cf119c79c89090a7620744128e6b2a963804afd850d0fd23b9cae18f472b221dbc39e82051b9a579449483a52bda32b46308b8f2b0a32eaaf6cf21263a25c49cc8ca9196e303c21892109dcf3ce4484853b104a58ba233cf39121214f403c80771cd6380471a84672bda3b9c110824cabdb3804735853d00f201dc233961b1dcd5796aa18cd318f2339c66d8ce118c61dcc4268fdd0646585c86b91f09213579448495ecabcb57b438295e4ac5722043e755e5abda14d479c8823102a207c3d495fb2c5a58ac3248dcd1e42550c94183130d020354af28e670e4e1dbc39d82052c6649fc4b88cd9193a30bc65d8c4918c258c4609527f993232dc6228c0f0d6e49fab19d633197958d660b84fd186558ceaa18cdb1862327c6258c63182a58c612e80490752045435b8e9cac5f57ecaa4562d9e72))) (q (q (ReplayFast.packedGroup 6 0x30b466b8bad16ca54ecb3686c318be097423f83a9203628d451c8a3706ee290c6a68b1d1b120d4ca8883ff046202d41458d13108621fc95287cf12c207142a585490a8a1cdc4c88ab2938b28ac2fbcd4b1b1110161f3953b10ba1e04b368821116a55543f493f727e625dc4b78b6917622fc466c8c77185e327418e83c32d2a248c57e8b0315f60ddc5218d4d1a0a262c82f96970bee32ec2a589c510fe256c4ac888b10864e6c34c915b051623cc32084050f9a073c83349c58a96262c8b391630b123d543e7895d0e6a1ccc3bc825b0112448483345f78786248c57e837720be327466c8bf117622da4327873b015e304c74a85f710fe222c44688412d12171496f81c50d5a4c44b4745f780921a241e18923160a396457d8dcb1606353453b8bf117622da4361969912c2381c0e689c50a9217dc2c741cd83aa0732703c2d104b64de43e781310a82381ab4cc3c312462c0c6a6916315fa0ddc74a804920be2c1472c8a770902120cb4485490b1a163c3e485cf0ef245244d9898d13e2035c0fa8152ad1301241e18923160a39645818e3f133602244dd8a8b144a27bcb44830703ea15141438db501ae419ab4bcc61171e34e2b4ac6c10d6a1aec6098cbb195a1cec382919ead27088c7f5569188620c741ff568fabaa0102b46c3c3079a2fea16bc25b05ad5a2e09e811c839b07340a85689879a01244918b0314ee5a1e2c6858f0b9e1882b42c7b10da10f9e1f3957aad07517c5eb5681a9121ba447f8837084559fe22382c108390f9e42e83e697af0cd45eb567d8c6a12fab3dcc9d0a9632eab3cc8a111bd101e31188de87cf0f9c203894a96df114c5b756778942127c00b52ed867a4bb2b3ac6552ce90f9e1f3957aaceb171428588410c3257eab33d4330d09560e2ac850aa11f195437386e5030a16e403d4e5d831a3514901959e88cf567c3b443e7862a0f9c3c0966d08be531484787812cda117ca62818b1cba027c23387be9cbb12449fb446796d6119c12543e79cba0f9aa7ac3dd1cad39763c0966d08be1d0400b958287cf1e0422f966d10420c543f48e5d221e0f9c847c32f0f7e091cb3a43e78f0259b422f910f0f7e062c3c0822f16d6344c42396770b7a092c03d96790676027c847948b29ea128424881dd07ce599ab3ccb6b2cee092c03d833b0382108ab3bc2c9048a108c19e8af2a21f00548874e5d8f020c5472e87bf0492091c4b7959f1a8a4bdc57a567597ce195432b80909cbb1e0422f966d104255549fb896f27e633646178c9d26f20f0c0c5849103fa37d40f68cad02161aec1c98e5d15f6049c4c58cbb2ce718d45205671802e006400a94c30d6a2bbab37c3a315ed493e19a924e88bf226422f559f8e0e567a9d7d3af04954b3e00c9389259d59b62e1889710814c162469304ac87123cb21566b8e0a19fab34c9bb143a0c1a72ec96f195a33646178c9d18260f0c0248e6f01ca3972b33ccd7195630b464d8c4718be3044b32c3a9063609747205659a36a01eab27c62923694bae32786ed031a0a5c14980450ac656b2233c2c9084110461ef8b8a862b1b4418a84110bd21c14b2943158da2119c18a8f6525d556b632a801903161bb2975c4110e121b4497595ad2af54bae36888132af51b4620885e92c9e1b4429e865508ce1c2c73586ed003a552c975818f03b21db2975c4110bd2593c368870b00f639ac975891cabdb322421d8c468da30c547cc86d09213076ca1146d1882217a4233964f0da2242432a84fb2bda594400e87a90dda06d4b2c55ed882257b4368890916de344c15f894c9fd33fa486a43e780a60f9aaf6c6d1121213ec32a801d08ce10442f483150dda06d40c7807b03b257b468982bf0576139cab455ed8da22424af686d1121213ec32a84670dda007420881b5031e02643d495fb0da2242427d865508ce1bb400e8411036a063c0ec85e900f60c546798d13119a0afc27393f68da3119c18a89690da1598e47f86d92405597605f8cd71226317a368c7b50f52593c23384110bd21b4441191552af2195437681b52cb9516e86b945aacbf49d4197953e8da3597c3d4964f08220c54b328b6f0da2598ab32d65f2af51b4629386d0acc755e448e56618ec6139ab2fd64f082217a4410957908ce14dc32a86ed036a1ea4b2ec91d00f5596e610825d18a554063149500acb3063c04c95faaa133fdc19782bd2a11595e3b98588abdb225467946d1923a0a6c36d85c30da2480caf68420acab011402086aaac070c3ca2f82ce88cf10442f484672c9e580cb29c815103a14fab01c4110bd2593c18a96030ea61d544b396552ca614f2b2ad6030ea61d5418a841108ce259c2f4964f0f521ed48aa9653915a0062b01c4110bd2119cb2796512ca64bacb01565388ce10442f4964f2ca21ea4b015651903e209429f564f8e0a1042b18cd4f1e65586ea2f8420ac071b4cb01558198ce307c64b8c511e6631ea7b3c2f305de1f9a233c46709fe104436995ef2c991b4619d82970849119e208831508ce3d9c36986d10dde14343f496312c3623f419e833527d2493c42395ef15e638f40489503075a0a6c584943316025604ac6561b8daa1b44212961b053650cc700564d8e7a1d0400c564b903a014ab24cca9196e31747628c0eac8f0cbc22283df2c8b107417384e2ac870c342735641881e452c167563f92e6) (ReplayFast.packedGroup 6 0x2db45fa86c3195e539486b80ab124536761e683b7182a318c10284952bcd02ae3b98afd16062bec5828abf1c062a846a6898b223a529ca1a832b015614544a38435006119869fb86d318620f9c41585f719a6339466d95550fd21cec39e87410c5e32f4a62830d091e2bc43308705266a482c62582050786283c60a8d410d723672330cc3119a6336c3f494e50cc2312c1e18dc9141d2bc6186884b1132237a330d4e5195e1cf43a094c5091e334c66d87730fd20cbc22296452242538c1e88541160635347f245f78bee340cb5845f7ada617dc1f3919d105502ae3b98aa106520cac55f94a70dfa26bc53e8661015626122fbc6d3195e2bc463c8ce71fba0f9c6698cdb0ee63394aaa87e90bee312c218831d27a630c2482d07f120a26122fbd6b12b3e0c3c37786d3195e0f9c6698cdb0ee63394aaa87e9105630c431785f70eda08140fe8c1500a20f344918afd16062afc6ee8d4d0da2168c2a08fe50f920f44ae0887f197a237c94480d528392bc636996b115e21b4cb5883e70e0e452cacf4af19a8a5ae497b945f15e2580e43096aea297111c431829b2d5a580cb6e914b084517de35f85f6ad634fdcb5896de8cc314543308aa106560ca44c256df9d6a4fda794c33b1e515b7636d818d2b9e2bc2b5ccd4525ee2bc4151833b1ec2108c0f181851aee5ae2b6dc33b08451b4e59f86d2adb31c2490c56b18e12252c46896b11a415a4e3d08ddb1d6d428e0f590a2acd70bc420f46d387ce1b4c9fb966b2d2620aab6bc31d13915a4e31787410e7a443cac28899276e5a4c385920aad9f16d4b6785eeadab1dbc9dbc30d11324edab69c3e7262220aab68c0c1048649a2761c6e51d861ba2b67c8c50c395b366f18a0ead9728f41c5566b8da64fdc1f3882b2b0a59ac44b8899221e07f470856c98e1e27da9e9c23b07860d448438a2d144e2bf46a089c927a6248ab4ec20528d11b4eb6486d2a2431fa427384e3040a0e9402889232d3a168a369d3f722421cf44b7874126f20c341f386d311324edc905882aa2434484b64c6d313ed44864b783e727ee1b4cac2882b0ed259ac0fe889711324de2369c70922421b4c4b7870b0e7a1d04acf93792d8f35dc44c9018ad8b517c24784e6a2430f9c41587092241421e55f8377210e2a82890d3f70e0e18bc4b7966b112e2264890937894a739bc0728a5315f95b0e324867ead6f26acb5b56c1814e02845ec854b0b1d5afe19a848d2b43517cad053db8c0617e49ed56bd9d5623cc98356bb869619caac2c62d2b095ae63c7966d2bab575400b5331845e4cc2aeac8992ba95ade0258590ad6b081427556b38f1a17145ba5681830a567cb4096b183721daab57c5bd24f54f160df807a9cbb0cf472e93c500295ab63c685c52cda117cad656ab837e0dc2b54c1850dd94f5e19793d700f55a9e0c6833d1cba38e4212875105420052732c78f06763992b52d27b1ec216f4a2f56a3867a3972b50c88b0a9e1f22b4fc2710741522ea19948aa1630a6485855838f1a1714ac1569d9aae1b42b4dc32f24ea5682b4cc01522215a561198288ad2735dcb2c568f91320c3424793b709cd568620f841d030a5682ac2c861062a5612ae0c3d1065a15742ac94e1176e57025bdc78d16f55a2612d888d26315a1e2ec879cacd718bcb17966790c646d2b17c07b0406119aad0c29b00f5561643085bd0e0e17ba561c03d00761f32368c7e90a1a2b0c36853358c921c14b17867e857b0af499a54a78a3a21543ce54858e1251caa3dc2051c214fce0ec81af040d2996532851ea6231c148ce4adb91162b6a91cc66d06b1442e085815086cb0d9460286c1191d417ea70839c9f7701e4a5349038c5a01ea1e5c3c907962fe21f3c3e720be33944818fbb19c1417e1f38dd11f765344ad04fbb90de1c244a54f55824201026a5c32d0f7e0db43c187852b0933b63d9886724b12bce3bc87c895c3192467643e787ce55ea566cfeb2d26099c7dd44059096352a1bfc6b50a960dfc7aa43e787ce5a143c0885d080a2b343df8249048e50142e2949f15e2195c4804acd99ce31e44108c9f10ba1e04b42955518960c7421887bf19ca30c462583c32cda1fa41178b6b06a2210c1bb88cb11322bf4a6289230e821b049fb85f7a79e3052202c85d0f020f9cb4284050f7e092412394050b8a17dc82f8af28bef5a14202885d0f021efc12483e7048e50142de807b0b8a20842fb832d27ee25bc1e8948f15ea03cc1b545f7a80a1714aaa85f7138a2b345708ab920bf195c5e74ae188fe1fa41db825d20364fdc4b78a3d193a2c1cb4a8dc4959b52145e78ae08e6f192439b49c5a4722f3c57b473781fe599a2fbc96f18ed10161f3953b10ba1e0441080532d0a55543f4840519ae338c6168c9b188e31d4218831d27ee1cdc2fb905f19724c449f98a2b141a2b344e283c118220814885887f10862dac3df510b874a152c7aa87cf021609e4885815ca7e7311c63a831d2cda291458e83ff0516210c43f88cb113225848878727224307f43b645f7988e31d46718c2d10ba1e04b36846d12ba256c8908cb9262217dc1d283c11822081427484e5061a0c3c234910f03661d04a3d53118d5e32ac952c6492cd517de2a59167144e17da890c85d20bf193c3c087bf12022dac10f83391a262bca703c99b15165a1a39bd55518ea311c18e8ce30862)) (q (ReplayFast.packedGroup 6 0x31c46218431063a5c7c40f8ccb104a325c653851b19b630a465a92f5181a5d6c74c4659ae3e207c70d8ccb104a325c653851b19b237f466d8c2918e21fa4b998e271e8e316c23f86592c2a3a664b98c848cb331c41918cb50d5e30341da81150cb2420270dd52f2e3e207c6fe8e9919a61dcc6738fdd18f2209464f8c310fd232bcac297331e8e55f486b8e1b2e9a312a70dccbd0a96435c7a38caf19a61dcc6188e271c365d0274cd52f2e3e207c74c8cd10ee6209464e8c771bfa54ec48587e9195a5614b998cbb0c6a1abcb138e271c365be2b13cc49288e0c74ba54e99aa5e3a620b1c0fd07c2058a74cd71f1bfa54ec40f88252e6625cc74c8c8318fa58e463f4e99ae3e2094b99881f1d3232546528c6f184e32cc31a96271c6a5d246208c0b2c530c74b145627904a207c64a8cb30a96309c4858c592c2a11fc12e96cb18153a66b8f88252e663a646358c69274e319a74cc773121620943f48e991c6a5d24ba78c1f191e5b7461c8c03144e0c74b13574f8ee65d3cba3c90b0a964e9cba28b4d17aa2e546108c3b180a0f045cb8a2d144e353492589592cad3a663b9890b104a1fa4b0a97472ea21dcc485854b274e3084629965b180a0c8c9f683b51a9e3a62badd7492c295d669359152ad973d0408a83b52d962a8ababcc2318fe30f41dd831d14515d564b98c7caea7297c4f64e1b87be523c70d57519846328462a8c070a361af44d05615904a014c1f1820502ca1db496381e72c295d3e6118ca1180e30f418e8431078228a2ba6c31d04765d2e4e48abd1afd5d261ec882500a608140b281670ed204843858106ae8f300c60f8c8f1922314408a86350646097490d93c0ae8b1abc35b8c04ae87146c4d05331840a059496381e709c9386e28d8e1b0632272455e8a8d1afe4cc43394e1b8a360dac1b480d5045e386ab10c3d51fc20cb4b10890124d21e34aee5741991a5bdc63149a1809211fc1da89a0ae633774b988ec8ae7f0074099552f8c921c146fa87692a5e1a02b9ed2270d2e094c54d839b06322a82adfd5bf18d15cc6b988672ae67193c1c186a525be5062b7ccc77193a30bc64596f918c15c7e055971f2e655cee4559728ae730b0c16484e6ae6702acb9995691c965ce4b948f9881bb0c8c3b98635138e23e48f88d4d0a3a14543e487cb1ec6153c1308d5301ba33dab9cc0ab2e66392cb9bd569252e3e62b9ac6b119514a5e24d849d2dfa005c00a8019252d5cce6fe80aa956f1ac455b92888963192438784b090f321e4389894aae6306a4380572f8c5a523ab96cc7312f631da8f1d1e319a95cae1d48c46a8331b94a0c86eca9f704541da8388a05343c481446d791f61b5ca7d8b9aae53126c24e910ea153547c8548cb8ae4f09243df572598fa30dc5478c00ae473354b90cc8718ba3ccc615556f813255ba748cbc326c23a44a01571f8e121da44b288ab115a56bc374971d9066252ab8dc46f24bd560e3539583025a4e22b8cc7731909560eac1971780821a9ab43c5d52d0d5c56620877318855c4e643842918895c4630c86150a160252b86cff910661c2cb864fb391563ecab87d59f02da1b92b86c17f0dd15bb63c096ed10855c2e1238090ae13170c5ba570785f21274a0193650032005ca618015178e24d45808abb064618d43b989c8ac8b25a417c9644ae0b170c5cd5703999a5c064bf8c82adff07740f38164a493005400b924915755b9ea8796e718b953ee2de94faadfb126c24e9378adf732b465d920518915ba666b965d2dd15be62a596f79e66353c9f656f5894e5a8c048566d8f0259b2b79c6e70ed656be0ec81af2b5d54be0ec952eade331a4b2d901b18a55bbe5e1843128055a4649a9690a37b399c8de81e32a5d5bb659287be9e2b170c78a52e3864610c497156eb9aee59b2b74cf3318bd5b9e1918aa0a8570cd4a15469195f634145818d4d15fa02fc1db825d06461a42b72c3c3172d5b0665686b11975525e5f296c117a150ae251949728555b8e00b801915755b7eb6f8c94adc31f341be89c8adbf332c652928319655b766478c91187218d4b6b56d998e231ac63395251d055b4e6538ca12cae323ab5cc09901362284256896aad6312a44b3564589564de2af3c74f03ce1a9aacdc73f0e165396101876aa9c7129473280928a771e342e2853a9def23ec0c68ef725d9522e42188fd08491cde03a873696f719545bd5485894e54f400c801516015076091804087cf07240f940ab87ce02ac41353f98ee619c45468a931392350419093d38ee64f4a38acb530e2a2d3c4a753d39afa050c3ce4d69851635a299ac8f7151d452e14d92ec84ef0bbc1118276a243063404a5039927240e2822c2db20893d762e280929eb703ec8cb4f49a7f2118a78acb7529152ac67e88ab10a4a566a558cfd1258a3d2486f470180ce2ac43804dc9836e06e41b54d9d8c9e1d942cb86a495e33d74acd46d38e0e18ac3b246619eb632a22fbccb712e232ea055c6d32aaa0f9c67285f7015630c466987e9290a312c1e18af112462bf43308d0319192bc638494e52122348c78a894a8cc35214625837717065b6463c40ab8da6339c2fb83e719ca55544158c310cc23f7463c93f719a6336c3b987e90e761cf43a0862f197a53141868af11b3a02ac382876f040a305435c892315fa2afc368c6d1254902ae65e8cdb176a) (ReplayFast.packedGroup 6 0x2af4565962f0f8a2b0c1539635086213145078947177a306437e80dd02e2050a77dcc3d18464b8c62a4ec198d230ec61092e318a539f63b98c73126a3b049044bcf819619643f486c3179e2da45f88cdf19a232b464e8cbb1d825cc25e7c6590b3a032c5e7952f1f3255bc4b288ad1cd712b467ac1dd28452f3e2ce950b01960c5c32c87e919ea2f3cb738ec12e1d2f3e7608bce99eb1674a8580cb062e19643f4896510fe2f3c4268cf518d631a49d18c6699eb1fa432c83170196259443f8bcf109a25a424e849b0b3a542c79089352e0e1854307959b1d861bbc7358e7d187a32442188cf5130d39f649a87730c6a4e744e58f03187139ae49a8c3b2da610c45658e03128d167606583170cb235c4ac189650b3a2c2645596448b3b5c0c0c7c18f1cd65d044268773126a2c24488863512fe558c60e831d0b3939ae3b98c73196e543c6158c45190e24d4488831d26f5367600a8aba9a9724449d14bcf8ee631cc65b950f1932311449a89112cae0c748764b09987a0c749b8418f9952587463440cf8bee25c43308c992a2a4e82065c6591052032cac880ce81971964aa488290da658bc03a80cb1c0239ac18a801d0caa1bb4163818e95930c74ba5877312e2213461890d70b3b462c50740cf862e1964b8f87e9105255242ce95431b3a1da410280cf18ee33446568c2f19ce32ec6308c4910721dcc31a825d20722b2c98c40cfac72033c4b88ac8819f58e46158ccd18ba31143b983a925c624fc0674aeb996e32a4666939d193127165b48bf119be334464e8cbb2e6220e666f888119cd1cde04c95e2831f0b340c74467a716310219fd6fb182504b62f6887c81971bbc18b86592e3e119c1d2859d2a920f8cacf80cb067e093c1658221043e3becae740cbae3e196418b954907c60e9441487e90036195c13980cb12021dc406786a5070615742cb812d283200549cf8839107e0c2417d40cfaa863c840678c2f19ce304cb7d8b0f2d2d033e0288f212c721cdc31285a30a82033c4b88c4b08622712067cca91856333462e8c0f188a08ec0728d868197195caa18f21019e032c37683830b862c2439bcf212c721cdc6708ac999a630c46318c4b0daf2134971433f8cb20cfc3c695c6867f196418b86ef2a861c2cacf95491e4220a4b8f86d712020cfc57582c7059a063c37685c315920e0c6cb931e95932b24584ccd1195a339c6098cbb2df61dcca9d863523412b26b1c8737189653744e2473792e24c742188736831f2b248b9818e95d73c8441495cf215a170cac780972c1a4ef4099842707061cdc4e28971195a304c54a8cba938b32bc65e8a9518291cde65b8ca9152a303a36bc8ff0caa1b5c77395f70532544a2ced71f08ce19641ec954888cf24a4b8f4317862e119cb4287370b3a119cb42831728661e9e124909c8e6f0c5c23396850e6e19643d347ab8f0a3f7a3d3d6851ff22f3a2ced1bd12d1119e23383172e3e196441487a72b06542c32487e91fc24a9428683150a5e14942ce884b10fa0b3416581631cfa2c2455d8ab915d62ad457b87730f3a0ed408a832304ba4a6c55e47a7862e196441486490f4e0c54297852510fa0b341658e7d1fc23b9a3d3c6592e3e192434180f71fc23b9c7ed835d1251119e18b86492e3e0f5419684672d0a1e9c7dd94330cfd1e9e3d587a71a95119eb8f83170c92588218bd45b08ce5c7c18b88232d0a1e04b998f992a16259445688ab0ae22dec4e284ad2e1a54343df86572e1527167cc846d097240dc93089c5002e0054a61911117762c04577854b0c6a0974b65549f802e557aa2dd71f062e0f5419696850f0233b476c8d4b0cae1954123955c88cf5c7c18b88232d0a196423395432e66516c5e78cad197632746178ce718c23fe431a854b04ba2e3cb6595e71825516eb8f8659062e119c4119685179e21a47fc959f25ee579cb18945b293e0f7c6765631ae3e208cb428bcf1ff2579c233954312e258c26dfcc6b2a4a306c6268bff0a9609747a08dbf0f9d271662789c507be4d461989350ac6331cc65b950f18563264a8a8c5d181e097423f96caabcf0f8407c820129d92f3e3c087bf2cea092412394050b86579caa88bcf0125579e45996ec88cf1e04b4283d5065a3b6467686570caa1efc56682470082364a18bc4672b060c5a967c96912ca579c9ba82f9259d560e3278af18d4e4e3c35244118a36327a18bc4670cb220a4327971f0d4a15642ae8af10d4e5484b108fe112025064ac182732bba20e441f8411095e0bec18b82c3058a0dba233d71f0fd2119c63b8cd119761dcc48896e312ca21fc6178e351c4e322c630963109f95cc631a89110a361abcb2b808715962144427973088cf19642338ccd2e9a5c06a979700ae9b1964666974b92e2334ab87d70f12fe31eab87c84d0a36021c4bf8c7eae0f542c93097070032005c00a8abd00422bbc4c38b00adfb01dc03c85bd0e0e5c3c76144678cb25c7c3f496e31f3238d471389652a1621fc45684ad038a077423382a72dfa5d26639974192fe3192b7ec773126a482442696e712fe2d145e68b8d18fe037462756e792fe31f2b71d71f0cb25b7671a9548ac73386c63c562792d2259445596fca41330ac62e96e7241154be4b489650936127445592f5802a5b8a74cc8ab2805386e4b88c728cb354bc70d8cd92e3e37f441286592e66)))) (q (q (q (ReplayFast.packedGroup 6 0x36ae4888daaa4531dec914437f8ff20dfa529c6bb14a5021e3f78086a8832174a2053ad8fde4eb27b8c0bf2acd25264a48f70a7e320849f840a988b202a2a48c7ef2b895236485959aa1cf1e348734393817e0e4aa39c63729214fae034948ca5430ce49f5524b889e4a824c9c9931bde51ca728c8a512ca1cfc3c3874912ce07ac1bd87e726be0bc442493df0bc2270267dc911070e046408b8cfa890b244c242402f9ca200ba865c911249500c686580309b571abc6d55229922a48a269ad4591a691e6605f879881bb244406e561592225be2348c7fb0d210dfe48a837eac23242cb4b4e5d831a39729bec91526f9485e05f9216ac032454b6540879222021aafcc0752d0151063c094409be31abc6f84e41878239020a0c7f1028157de3b0969cabd7244cb7b4ab7817e2adaaf3d615125d56360529668aacf1ac4ac6552b8c8e559a931c01924c552763c5952aa933244ca4e49499292526268cc8371a31509612e9424815301d40544d31922a34c295ec7fd2579492600c9248a52f4a5c9f155e3921a5a82ae3c48f2c8d5716488965689fb244c27e55bb922259caacdc7f12d11542603c9508ab1707acac550e791f6439a98ec6bd26390e4e35d83928b1324442c44e6f8d8239baa49c3d3292552464999490a7db244c9f65413803e504a21bc017086d290605f8a409d4b0c6c7524e7f817e39faac7c0752d8d2ac63238ab0a5071abc94154e3915a538a43bc8772369560e18e95c49abf357c97b4f3392263cca262c93509895236166948c9d771e2c75d53d58c8e4f529ecc77f27b137163f68dc4a81b1924a065051921e4142892c3c322494a8619692a09ee709b47b94ef58f1e3bd2491c0bf12453fa61f78fe8aabf1cecac1555d8e7e2592aadc70f2d85555e1e8955aaa77245cadd553592ae54d2a6bc74529ad52be19894aea38b1dfc8e253e992ae54ea915c32f27d13f660ec922a8d3f1a7c7ec4b2f89f62cba034c2cd00d154be49c8dfd19c9544e05a8402aa1b4d9c3dd54dd91f619546ba545babf2316a7b4cf69194150666a787cea7a34f443fe87f518554f4664c87f7183d3a9e3208ea6a4e3091c93853698a824da29e6c5e90f714f0e1018768a77b32bc9d5c97119514836497878110ba4e8cb3687b90c5e4834a5b53a9993a318460984bf185d4e8e3c0885d22831ee43dd957922814e863c0885d0f721eecabc8249048e50129cec2471ae94d9eabc90adabde42b28ded56f12d943b6357863512221dcc8765111972e30aa7d0c32307625c6a4f2c77313ca324461e8fa1184527963b989351b4a542c31a963d13922a848de8abd144e29c454d8acb26ce529c4f28fc5292e45f46e1911129be307c8a48c38a717032c492537190c6238a9b3c6350ee62a8451a8acb24be4444628531d878201c26cfcd9f191e3284ba38caea59f1e6c1ab526b92e6336a930cc83241325cc66951bd8ee6300c603863521db43b488851a18646486c79951118c6a1dcc4e38d410a361fbcb2b8dab0f3a21fc9e14103818606c408150ad964a211a7efcc7b180203947634fc78ee6146c5664fbb8bda17944714fa1886228a2798c7fd184d3b0e53b859095d72bac66a4d859b0a3ada760cc2b18e633546668c45190e4214b904e998596253243cc709215d0c5e7d088792021032e06583170e123ad44a582cd1b7e11946e0c1b90ed136fe75a87091b82342c6ae85e72c223b0a566d1a10cdd196628d8f0a862f3d24065c3170196336432c8cd51f32259417c88ab26ca12749b343178cb2032c0c7d33319b1032e0659685254a5c7c0658823159a063cb4283170fd23e64236896510fe36fca858e9918ee32746178cbb189231842a583a904ba3f1c3e74e998cb25c7c0658823159a063c18b96851b7e5c7c411818f1f32259417c9685115615c45bd8e9919ea500a74ccf9912ca22ac7608f2105f2208c2188e991cd53bee1d483c117f93a6693090372986005c00a8e9917753b069e695629b7f410c58489651f3212ac6b682f9115636fc5bd94c327a254ccb77801517760c7474ccb0115de5d6455c4b09961225926dfc96912ca4dfc2558e98979f4e2400a9522959b2b34b8f80cb10465cca566c0cb2d0a4a947a3971f0196208c02983170cb22b3463b8cad193a30bc6738cbb18920c742a586352a9222cc6308b8f1cfa0974b658c12916731246178823193a5a1482183d91166304a566c3172e3e032c41180530cb22f3c5668e7d2a912b367908f470fd22b349d48dbf086225c46578cbd193e30c4bac8c149b7f31e463388811b7d39f610283e3284602649634bcf8cb20c5c5e780ca959b2b346224bcfae3e208c82193ab159a25c463c8caf197a327c6189629182922ce072926b07825d641aa8427045e22cc84e8ff904061394275849501592b366398cb7195230ac64c9629181d22ce3c087bf2cea2b345b588471086170c4598495225e58041cd40dda1da1622065c0cb01ba1c14952859b0ed657ac6fa459d8ade187206ec0cb0c921c14952955722c244da065c0cb2b0603720c7c64f259d037618b859d1e42032c32c950b179e037463b8cd1185e318462483a904ba589c64590851e61037606e970119990376b12950b1e421fa473e884d1d8225a44b2846d10fe063c42687732a161fa449a8efb0c6a47c44e589c915421b4c0158a451626) (ReplayFast.packedGroup 6 0x25847129610a12b10c44b896489a7733444b88ccc916f0d047178d9f0ef61de43b988f3197a2ed45b68bf519ce531466984311a7642dc64f957d25062a6c6ee8377260e22dc84a88671ff20c4c8d3c2030edd425685b88f50ee20d04af7853b0b7a455411791f500a6568c1d282051ab7410c9634d3b9422356a523c73f148e1c244a589f71a76335466d8979190934ee3b9909510ca1dcc64189791999291e39f8a4719b632144b98cd8948f1cfc1a08773148e55246ad961d1a75356eb0e8cd2948f1cfc39e87412a921dcc3b88341148e356c42e8b51904a18bc5a888e30f76005c161824a9ab71dcc69dccd1167f25cc6414a47a98a334c42e8b5093cb032c39f8f470e7a1d044f28ca7196a31c466d8635063a24e44e48a27148e2cfc7178cd8967f329c65a86351e8e31c466d8939063a2724513834108624ccc0908c0d22a630a2523c341190a25e466a903b2c452796065873f1e8e1cf43a0872713ca31ac63c8a471c5e31a4a01952518d60d049f48b3f18ce152c357949b06323c841ec8495073a042cb9e87fd18352cfe63b83411422386a523cc7918d20d046328b1b0e12252c4a782cd08ca06e459f8c6725062a7c6a6885f18e622045234b3f98f2482c4bc8c7296373194564c97318ed2796065873f0e7a1c9c4f28e2f0e12252c4a782cd084e3d1c1a08f3b08ca06e459f85bf1592212c69d8b1b21ae18d4a87897918fd34ee4258939191a219466992cb18612c6e564831d139223e45508abd144e28f458d8d5b234e410c7f48d3b2e41469e18e8925104658bc50788bb1839356e18e8c8d2c8a30c48218f3318c534ee4408960959331f465789791951291e3fa858893cb0c74065873f1e8e1cf43a08727068234ec6cf89e51976339c31a893913da2a8452f8b1b25063274508883912c237345c74a1182422094b2b49e586821d0439e873f0e4e34ec6cf831d1e8e1b0c49a89e52cd218d44f68a5f25062844b1e8c98942324d418e96690c6a271c6a688f9148e27245138abd13da297c218920d0fd2208c5088ac315922fa46708c2b199a578c11d911d294e1e841ab90f5135e41243358d5b234e1002906c92f241a24b2b34ccbd12e232dab1ec971193d48361a083d92c9225c4b3449e5926a0d0469d8d9f063a3d1c09089e50fd2207c412920d2c7a32ca906c93508620c741a0920d197a5d3c648520d8c6a4eb44e48c03183e289c8a949e5926a0c747a383412cae2794b1e920d196558f631a963d13da1f4c52f854b2dbe42ac6019107022a31424f2c31d06821e4449683a507b22792b34d0d71c76568ab2bc62f00a24aca090c20507c64aac02992c702ce05940909389020e0c3424a86009b3f32bc656935712e232a4b3a8caf12e232a418696572cd2367ab3acca52ce7207c9065669840a0f8c2748053092a4b1ab2bc30d104a22646db4d3bac5234eca20ccbd26b731fc4b98cba9a773d1c31a95492cae34ec6458ce719a224e4239903915362c6c9418961193a21fc31794409a7718d418e8431126a27b44e488f914be289c51e92832cd259cc4b98c8318f6207c9ad892d183a3fa469d8c4eace7327cb36d0b719a559a681d962eacaf552431a831d2cae322c67389391392289c5c18c2eacaf18d418e8431126a4eb4b1a89c9144e595c4b98c7b104a2d44496884b183a0e9458c5657991a591e5c18c30ac8b323473c8c14ac6b5314b18c97326c12d46412862f16a158be6418e79181558a663e8caf12e632b2b0ec81f27455786a019235893648d2955c3e32555559e9028c14aa5f30547668c62a6af005400c935695df005400c801715dd4d5e00b8b00a0cb36f454a4fb38f0221749ef4f25992210a4bab4dbd8dde27da45dc429063a39e45c18bf8871b0bf483241718c7e15343e940cb81964e2ca8f8cd718ea0c7479281710ee21dcc6678bef19c610c41c6957b1ae2317c6de820511761da26dfc60f12c936f665c8cab0c6a3044889933d022a0eac5138d0513164c943e3869691771c2cacf8ff92bc23ecc94a910e871b1dcc667877119560d0442e88bb145e37ac1c68cb9182245a4687c50d0f7122ee6678c7517de338c218831d19560d041c6952e916f1bbcacf867121e20a9c68741719e4a4e2c0b88ccf1ba24e2c7928cb91956335ca8f8ce31b7a55ec66e8c75063a18d449a89c71a9a27245138b0d086235c462f933d182208143b486ef128e22dc45d84fd185936f69c58cab2a3e31d418e8cb90c6a24d44e48a27151a10c40b88ccf1e4a032c1a0885d1b7a03948b4935706ad36f6608838da8f64e8a0b8cf25271631d406581711b7e36f20b8c791063a32e4655863519ae2eb4a8f8bed16ca338c49a8431139223e44e38aa1157a2c3451e8a471a9a2a6cb0e8cdd280233a442694a72ace1e744a38d710dfa199c62f89b127a6370ca6f8117071a0984262817119ed58766558cb90c6a272451390ed193651eca97cc11215f454c6164f25ac3a1c249c58c89197232ac0658f25215e333a792c70918ea10a418e8cd72a5e33744bc8ce52aba22b4455910f2c4e304473c8a271a0a3e847928c5eac4f07ec3b4552f8e120c74a9790ed233a326ab0ed38b27ee57166fe956893f726bc4d9898513f6037c1a98357077609020bcc9eb02f1566e0738670aacf214411e8d7c959324d45644adb8fe22b6a018c7f10061)) (q (ReplayFast.packedGroup 6 0x3fe49bec20303854cc61f19330a6131e0414d8ff9108d3ef64148924930f336c65e90d72aea327c6708cd31d064b844c34e7d8e2a5522575ca271d6d13561f1820502c1033eb8d8b6f1cfa033c3618d5b138a1bbc383959f28be452c26a8491091e498c57588fb0f1e5c8a575cd5b1f7a5c14425887f15d625c4b9044d5ab3e452c7b096632e45033e3618b6f1cfa356c4e2971b1a8a4bdc773833b0f1e4c24b8f80cf08da124424792630b86585c3748d731096102c43f860f2e421dac10284d502065a041b585f726fa30e46208d4b1885033e6a292f71dce0a8c3c7833b0d86356c4e28f472d4a374c425887f2e424ccc4b880cf19994cf618d933cad0325c46075309905236b273ed71b2e665a842e18e372d02014c73e93090c6623fcad0846d0922123ca618bc715de4d94b4c8bbb2e77152c12e9600ad434bdc6a287812c2e5a8437457339c6e1e04385959f1ff20a6c7de891d0db6586ab98d59f29115c8e773878d0b8a4bdc383853f17362decb888570ae43336c65e8c9f1a96334a984d2f71a8a1e04b0286e729124d345f3841910d24c229c6c7bd05961ee24e2ccd919a24e344e2571f9ba2318a4e2c9c519b15c6e5b79548a75332ec9d48cd8a88351040c596a3013e0242a20c0970132510279cc18b012e0cd4250926b084a480cb5181252b3e482479c4b6f8e123ad45b794590bce1d92b87c23b210d5c369ab940315de2f1ca62969917764d94ba192f4a76b312c9da8c48ad4f01dc03a887c9a2b2d645d08be11a29397632786a50d4e15742ac91330c9e5954aee96a7091e3972b85cc4918c20c6c6248c6118265bee1d58a8e929325249ac56af82520f6cb5790609fdf336466887732df53bde327832f120244cc022818d1dee1d447f7801501a60d8cb35534d8f0a4d32b35d66b08455c1e47188d905da0c42b81ccad19a2327428d951aae0304c49c456fb8fde35fa899c33b22655b2e32786a50d4e4b7cb6556f9ae4631cab7bcc8318b23ccc6135589870e4144ac456f5a7a23354614880f192d442e88586ac89ff169c27f9376addb0e9c1d78c169d2f0e9c74b56e78092039474e56e384ba3902b65d1e10dd95b1e1648250ad87193c35292df0dc911ae166846a9acf0b346b356af86f60e7a879c64f21e604a498b874d25e21aa2b54c7811dde5a843755629857a10726cfd6291b3d5a5e2e195590dd538deb4b8e36ad4306147fc4e378f02219c2de8e372ab257eab4ec3e316ed5a5e43396aead031e04246833507b234fc89f8b21073601047b696a508923fe2b01c327131953de197878f05465a24a7b8897002e062c211960324e93bde0c688fb1dee5a04376498f8c6a263ab44c899054253dab40c5bd24e9359e43e812d1acd3d4e4388f52aceb1e04197824728a559ce03a824916cd59262a593eca5530f8493b4e378f02219c2de95ef2bf63bbc71b92a90dda0634b0b5277865e49d493b836b049203e403d563d8f7e0c543dd4f079ea200649c48bc7249e3c1a579c9110a9a2bcab14c31b18c5585640f8e1aac23129c4b455db8a1a386aad6cc210776314cb2d831b0b091c5638a8b6eaa5f00f401c803b244d2dbe4a58b6f12994e86253952ea5734e8419e818d257154be0c5809f2a5d3676252953d094e00646ce552f812e1d54a2096f4a9c712942539360a90b1bf475f54418b8a56b29d0c8ad0542538c3c685c510914ace2529484a4d70cd49c183a2a4c311b443f8e649a7f1e3469f520d8b865aa4b7552098b8a0a8c048509589d60bac2724dd1abb631826adc661195d2b2608c811719f128466bb88de93cb0c5c9c5873f189627946e88c49276a59cc18b49e5a7161cfc62583170e7a1d0439389e5188a25c47178c4893cb310461d8c3d1886340c5088c49275a30e218bc317186a31949c5873f1e922b2463c4317a12a279418b938b0e7e55249c5873d103e4e84317892d248e4aca4f2d09513ca32146ad8f4919b1356e9c5873f24d5279684a8f4927161cfca20938b0e7e45144f287731ab548069048cd0a28b24d449c8ce693cb4e2c39f9549228a4e2c39f8f470e4e389c31a920113ca322c6308323154228d47998c2e93cb18d44b98c83189e4eb463d882514f2300435989e4a40332346318323154228d47998c30a28b3d249c5873f2c5142569c5873f189630f484a8879186e25cc6245095986e4e2c39f8c4b1876310c6208fd718921c244a58eb510963cec166807b037242546a58c39241643964bc8c44a12b312c4fb90e49faf25cc61b4e2592d25cec4b24e1b8f0245126cfcc6318623054a97825d076a04547eb4d5ba4c2334269dcecd1a523e82523c9cd01d1279619197531d9912a62549200916f585465d4121861a217444c88da8197032c1a0873f13ca04846388c790ee631bc43c8c77116e59cc70d48b798de21e4459cc7718f225cc63241218e7e1cf43a08727148e38bc4598cd908624ccc9b28cb5194e1c9c1a08121061a30347628c5b07b212549db84e8916738bc47a88ed1e8e0d043b98d9f116e389484a8d3b1ab632ec41c8c9d2506283458e8961171e22cc6d64d5b886225c4b348c9925062a6c1bb80531856454c607820507c6356a69dc7731a7542561a081212c3a33446598c95181610c49418a9b06ee454c6134e259e8e0d045088d3b10463734497892d074a42545c78839185e) (ReplayFast.packedGroup 6 0x17dc35986351db645a2008d3b52e3e3d1c6c395192d0217dc08a86b301ca18d434d91ab0021361e66c8cd12a3630bca2387730cda361a5a4d5a11a7e18ac2f590ee8da7130cb528d131dcd085e0678a6f124a1fa46e68949167e5c7c9da831b07de5a8c369945f2b423d84773892925ee085c1d283e30dde212c19fcd5b1e8e0cfca8c9681126259a499989710d662a54072863517d22ea4666843f27f10cfe66c8cd1185e5b3419f4b3fa16e033a537c0cf1ca639f24f2d66b25da0cec04949c5863629ba2b7cc4f12f2317229fc6351d4114163c187850129130e19e84c2862f1d04a2040cf922e032c06783170a0a0cbc730844507be0dac29f848d267e15bc08186d9857a108a2b7c053266114fe2228cff09ca08140814505862e033c7a3853f0922123424786d900a62d247c285050c52225c963856f13891b6640f927f0db218a439e89c513ca3ebc43989a52b3e080c96946d98db24d5a4e2c6290e7a238418784d72b3e1daa36ccbbb29862bbc9b28bc3178e5a6408a86b301ca0eac024831b04ba3a7229fc0cf0a7e226436c49979b4a2cfc64a46d9819e14fcb0e809b0ae21b6229fc0cf062e14fcb0e8053138a2d242829441132d2dee6598c9519963164b248c2693cb0c3cacf876b09be249a29fc0cf062e587429f89c513c915be31491b5062a567c847876b0ade080cb67807a9693579c3a08e3693cb014cac2945f2b424cc447e88ff0a0a4834a208f84938b0cd41ec904316420e6c96a93828a7f5874497850528823e1431492c711b1141639e87411f090c5e06785051132033c18b89c50a0a14fc17582f113ca5a24a7b95850f1a49d4976809293cb3e0c46d927527ae4bb403a8f388a7f026c2b8853f169249d431689e496930cbc776841d030a063415e953e93cb026c2b889e4967f3cc466549c58a0a033c44c8505019e488418b83ef138a1c9c59f849f05d65c0c9d18b490fd258fa5a4c3ef24425c0c39388e112e658fc6428e0918392cfe282809b0ae2033c18b86d9924a14fe15095850a7e5944a45818d0db1279647088d905ce14fe4308d770a7e0614a7386d8938b14140679221062e0fbc49287e9138a127c178970327462794468841b0c3e210c3b8975512622d2459f851b12e6321463f8dab186d27969638470938b2494282809b0ae2033c18b96a3138a552c36c49c58eca567c149830b11be0bec0348f6d083a0cd413946d99cca2dec0494505862e033c91089c5124a14141978e270db2232c4f284b52d461d94383870b24ea58a4b2f49e5918a0c544658099288215c40ee94f72b0a2dec3b592750122452cacf46d9819e14147139221138a24944f2862d11a21b6425a969a8db349d4197818b0db2108c14d959e9e730b2cb2f49e5a9ee561496392752d36237cb5684b50622452c0484505819e48844e2892513ca14144658f392b4a12d279cc0cf24420c5c4e2850520863ce44cbc8971f0914164f280cf24420c5c4e28505096a062c0ee92090ed64ba4acf82c7058a0aec4cb8422a4130fbc18b80cf2442271449285052e064e8c4f284b503ce062c46886d92b3e0fbcb81829b1086439c49480d5074a5d545a48b3f12e631fc60e8c370c6a1abc9684b4992e631ea36cc18b1a8a58b4373920911f6210a282c33520863ce47c286290db2237c18882c500ea0aec28246d98c524b1a282c20708461dac36d86d92a023be4282856e93cb033c9108317138a24941f796a313ca232ca2087652b3e598c5a49703112e58d25a4c33520863be409a83a3044e09c24f2c0cf24420c5c4e289250fd20fbc4f2970327462d249ac8311058e0b1415d8f76a747336c6578c9f191a334c6318c4b186210ecb76831b21d54d661f7970312624d6430f862925ea530c577935726ca2f1c5e187730a3636ae18d8daaa6b32714974c8df258f57e46bb4b49819e48844e2944093cb5a8c19a90431e722d247c281350c520e8c4f288df04e201a47b649c58e7a1d044e24ec5997632b46688c9d189230bc7628c129f0b2eecb4c92f529862bbc9ab8bc31d8b18d498e4b4986220aec162841c938b4d849bc89732989261eacf908e883731844b98c4e862f033c40f8317130e1cf43a08ec5138a3e145a48b3105d60bc420d88db10e64f5a5a4d2c7030a040c4d2950900f618b45a4841aa58f0cbc776842524ea0b9c20d4f85903e0f944934ec5819e207c53c93a29b3f007c83149e58ed64fcc10386e703723e124c3c987019d27169b094c315de4d5c9b28bc7177659f4b4c4987ac2a2174b568e230a6e18b43b24317819e207c0a393a2819f245c06780cb81960c5c71a89e488cf25c463b40cf819e1cf43a08e7d08ce1d7c38387092b3e498c3cbc3092d89119e067873d0e8239f46e685710e4e3d1c36193591b3e498c6ad971f091e571c4e28987126217dc31a92c72d023a8454d8abf1bba0ddc23391690636039476283ab0a1a2a841aa84270f2e0a845bd8f6125da2aea963c829125d49fe1f1820500a64b1a71bc3e3040a4b1a6cfce7d1c6e517c6cf832f1cc20f7cae382491f2e0dac03d81b709d5367e73e8e3728be033c6e687271e8e49fc0298cdb195e32f486b957518964cc46cf527f9cfa4d6471b945f0f02033c6e6872700a64cc493f92e90dba1714480934d067a25c457a52e99c6e517c3c0873d25d25aa4afd81050dbe))) (q (q (ReplayFast.packedGroup 6 0x3c9461e44b19e2a12c439f93109bd30c2c46d4d0189ce056c271474f978246145de44b18e9e1924382873f1bea12c468095690ed237a491a95aea5d75bdc63752e9900e30aa963c37b1c1246643f352b9985e2134615528d80d250b291dc8170efe4e32911cafd124544fe123923aa217337c622843118e543ce3c4878b01253c569118f150e7e1d3c32496fd0e0a12c468083132ad25bcc871c49b21c53c56879874f25723c549d0910ea1e71cfc6fe873f09621d3c32487051a025cda6b5cc9d197635ac668501398ce31bca488c6a9e2b22ac2e18d731e2905c63bc81709f3352fc642457d8a8215f48854f65990a310cab98c709ebb1fb43fc8c949acf364403d895305921eea6afc0fd06e12e7e809894e97271e243c5809092931ec418a40438efe14b49a68901067a010a3d6c805100e307a3a7c74f207e3e623a9c55b0b411d3e3a9874f0eab35e49c78bbe8ea73e648798649173e1e1c45289491abe1d4c3aa8b9326be55947b3904d0f5a210a6afc8a50f0e3d9489f8d5f0ad64c4ca4e82f525192e4e4a48f990c9234bc45287870ea61d545c98d6726be1a14ae480c51eb94ace2808fcea37b15ac3ef513f915e46f25cfcf990c924ab43c388a51a5e44fc77c8b9f0b8a4dfc7fa52ad866e545a890c3bb17f13c5632487531156170c78a86ed0f1a448294ec78127dd49fe07886829f3349fc4a4c715244643cc7cc89492ab949fe39f938aa49b45843d68844a4471cfc6fe47ada2c21eb4424520d9ffa23dc25f5209990a300463f8c7b183a3ff462748b7916e33628d5d62318e140ce819955a9257006400a8f51002e24aa8a5c0d5029d43ce382873f1f324a7449450ef9ffa152c4798f40a11f12641ec90309ffb152c488825d076a045499c93ec9cfb206473e4f838ad62d5a79ccd7520c6092c03c85369e63141479c83149a4f349c5c54ee79152212273ec89b286d38be2498d369acf007c00b856b11623ff2495c04526251b863c380428dbf032c261ce510a09032e2828787019505663bf88fb0ac213fc354892b02b20142065c0cb0e82141406586df10321b842614d439c9e005a370cfb90dc2005c77346e1913e0c346ff8f830ec25b1236fc0cb0e82130c06586e10dbe193c32b865511fe141439e8d431b9a359c40a881d2aa200fc71b8f851cc2111436c46e18196130c282930f1c5e1cec39e8d43102a207437080531ea24e247c293051c6d350e39e8e0916ae350c39e8f3093cb435c6a544c38196141473e88191f72130c72789e5002d130e28280cb1cfa20647dc88931a2e1d042614fbf991611e463044c39c12130ca1b4fb98c2e186c3ef480199c2334c4008c9e9edb32dca8786929e7317acb294d67802e0a742128e0905f220742b58ffc93cb062c0f5809e8dc34b6445482a110921b842e28d6713c93cc677384c391520a8442484c30b8a0112773c7412c9a005402144d585da0ba43f042f385de0bcc3f040cb8a0a1e1c28284d501953b6e6668c0f18564c7464c4b6f995e559c65e44d59db6170c45397092ab2567c37240cb8a0a363c06543178536218c42140cb8a0a032c00d801f09aa207472e864f0ad60c5c00b891b915257c218bc50501962dbc18b891a9cbb0ceca8b44d58a0a2dbc06584d512352e6e2c98766923751046a144d59c120c5e248954881972dbc06586550cae3b9a065c5051236207440a8b6f01965cc4987831300ea0c5c79881071736397445487d729aa1a9426a8f849e6335148a5801500d24b6272ecb9b11524de49b0801925592e6e5cf85c517350c5ead2831692372dbc2828e5d01965cc448d831709225c6a48dce092d46246c02188690b8a00644548b9a9e5301dc7df4edb8b86229c6b94ea18c2a184475d4297852e108a72ec6550cae010a704cb5706f635b43f04043808601143f24dab8032005cb8b4d8798820c6c62c4d4b995e327c6258c31182a4c74669491bad46510496c8019002e011448d4d439cca22a400b491b923657c25bbc55b28252d5e3f2936f0fbd2d264538d42967f185430887de94df1f8430c87e48a0b004439f938b1f3225949268b6f0a0a2494412894991562522282c0110e7e37f4008873f27162dbc282896510fe3e64aaf88ab094e1294577953d2566006497a801526ca4de4a618021109a352a282d03b00221cfc9c5873f16de3e6425184a5249a2594492968504ea252430787652b3e141447d9559048a3ca2282c615269a1bb40c685052e21252625384a52a7a538c00c8015255a4de2369c54b16ad0cfea2f84e4819701e438394888023004439d938b019640dc6e68e5d2d95032e008873b2716032c39d864f0d4e1a94729892512525b0c96f881f2b3e1bb4975833f2d96055c3b6862911a2235c978964112010cfe39d864f0d4a394c96f86ed262e43cc97893f30c521db2067d47f1aee2112065c0110e765c6c9c54011922e032c0678a6f00224aac41296570e7a42dc911401194de033c008832f1cc211141ef95c71f2e2ddc275836b057a08140818422802329bc7dc80cf0022124424792630e7a18945d34217ad02304a008ca6f019e252459f8317042e1cf493182a10da6212c2618727124a1fa46e6971f276a0c6c6ad83ef12520e941f18051067e1bbc5a488fd11fe0cec77385c50dd6212420782ed09ce07bc00885412bee1434a8d95192d02) (ReplayFast.packedGroup 6 0x814100936112fa2bd4690894aab23005c00c8015007e4e2438c867d26f2057c10292c592fa4d82748c50d0032005c00a92c51786594cb3888210b362aecb4c83c3047644545638a312b221dbc3ad820500464d8474883510876486457a5653802e006400a80452712368ab28d10f002e006400a80452712594457796710d76368c5804e9b8ebe3a6ab28c01700320054022803f241d1b8600b8019002a011401f87e90dc24d94692910f0ff21fccb2846e18fd2006400a80170dc138ae71587e4aca350b49078aeeac93005c00c8015008a00fcb38862f103616a2b22c97d15ea21bc4a556419042386ab1fc1d715e958a69108ab4ac4725cc9bc561d99fe064403b81b10b8e3fdc15e885d1081585e30b855d2d95423634185e91e3d35ee0f481350d3e35ea6a9c1171aa61f3c3e688852119581e624897b188957e60e08724abef178c2f4876aab9b348407f9182ab931a8c0f48b569bb30cb419886311d123762789c77f1e264132a69c0510b55437686490dd024e534aad7c8f7078a0d4aad2c6b31a7555ae3b2876d29c706ec1035437a89e1a02845c7192306422c4aa4b2780d207043c68b26a56701a40e0878d0f7e2c9e2f484fb164e01ea8dec64b0a5a1a1403487bea1e72f742588bf4801324cc00480b528e646e42fe85ae929325249524b93a5662e4c59f91bc97271e2c5c990f3012a50da060cb8b0182349a36cc32f243211444a68d212b3206d436c50d7a1ae12c47ab50d59126236a7abcf5729c632827f4d0d51fd257329adc9610e564d6a7e1cfc31961556668486732a4b327428d8cd09eaf538c7ab538799161bcc63e538597fe319c6358c1b2a4a580298acfe9203537fe26a8dfea5db4e3444e92eca4ff1d1c35351cf8e8a1d92860cb1f07ee02647d24e71a4064e1420f4b9f8e322e7a6ecc1e90d4927864f08fa49a2307a47d2499f9182267c58f4bf7a3d6321c6228e9718b90a5e19d8296963f191c8e78d78933f191c4cf89e1813207a41fb8bbe933f3e940998681003a1c8429c48c18c8e1a0c79f80c1003a35e4b0386a8900330541d5831b06e60d043c88a2b07f22b0461883e507d208ec25c8a8f06a20d5465780d7034e2004670880304762fd45da8b6d2ab22fdc66d8ce7207e10f44268c9f21261e7c28c88c09003394c64f8dd91b1e01244f08cda815f193493f400599a60d042ba899f15222b045fa8bb516da32bc208800519ca201435d89232ad60f1460a80af0ce620041a680e701be1e8485c92451307213c98a40af995e435c31b80af1991200635d899f100a248cad784b915222b045da8b6d0ce619bc1a680df0f4242e486d893f163e260a002c0050aea32bc6698341158256947388c8d19b62064618892f047637648608d4a800b57dc2ba8411195e334c5488ac117ea2ed45b68ce11002001467396bd109a1e743d288f30eee1dd411e8d110ce500166578cd30aea104451581d7191a57240029043270e318aafbccaf0d7a30546698a2b2bce40dcae48c8cabcf410c81b8c63191a4e1e9c38c30ab93109c21d842919ce31e4aa895c5929e21b46f755af8682201435d960912455696ad28575195e334c5158ac118620eec11d8dd923ea35fa002ca2b15223054b2280e50d7a0012738ccaf15821dcc3f78e711afd569621d842919ce488463c55a18252548aacacc6319b6550cac2c25d264955d6124807aaacf28ac1de8caf01ca0d64618823b2cd9557e2a2854919f1557618d8abd158e34141bc8a31264a0a1409f8354aab308ec3e28bf719cd55464a6894b08a637baaa5d075137d54fe2ad85270b4954de47e88ff0a15543e4b88cc2aa031d1435254f78aae168aa73c97b195102ae25880aaa9c718dc31a8cb08bef17dc65e54d5803a04ea9a5c3c506424d2aa68c22f215a1dc43d054bf9296179c3b7549f8c1e186c3b65151a2a2264ca68549d816e069c6864d63875e09746b184fca91318dc6645311929a252c38e90109b37048c6cd4dab8d4e049c6d54f1b8efe20545379310845308a447e8f1b10861784424513791fe1d145784225844a23fc47e8a6f0fc222a44199137002d510645588a50ad94fe63c08ff90f7e092412394052663177c03d50e3a902252c0de8d909c97094c3f1473f98fe1ac463e4411995e104466944c3a66232aa258c4b109861cfa712d74918ed1cfe39f8e4b21c61cfc712896512d222b444a910f288255a2871c73f1c961cfca4493f91bfa1cfc871929528594fe639f93f92b89522e44a942c975f218c5d788daa9131cfc9fc88b5252e25a2a3fc2c7059a139a9fcc73f1bfa4fe44b49441285a2604a31c1d726c15106384955d2e3a54daa16c019293d504e2518968a7f31cfcaae82f912d14f76aca8df8a7af5664a9f53a38a0215aa9d0ca5f0d2d4e3e43988dca71b1dfc40987de87fb0c7421483fc9b5700546d55359910a4d629c5c22304dd4e0e12e8286a69b26cc4d7898d269a045c170535f8f162e2a9abcca912d235642559356a6b3098498c52b1807a00e49588b98a69b26ec4c2811701394cfead58c589017202c4068c1ea5d31ffc66e92e919991ffe7e687ff18594cc664d851b199d4c5e3bf93dc95c72b8c44853118efe518a976c8150efe2d5a8c2cf5126253d7601c8f0e95bf263456f4f2589c613a4a2f948f059a06e42344f159eba325c4028cca9beb)) (q (ReplayFast.packedGroup 6 0x2f0a107cb47178e1b8400c8017002a295401a8b0116a22aec28d8a790fd220649b285052d32244c3b98bdf0c6e349c36c89330de639dc785866f1f8e21541078a8d064e360c52e8dfd27da1c9c2a4854520561b2236ccd270032005c00a8b51157629e440c93650ee65a64580851b00224d845a38bc7154a00d457a8f2f2986152caf58ab509761b645e14d27802e006400a8b0114f220642828bdf0c6e2d4455d93650ee62d1c5e389132d3200449b094c5126e58d457a8d270dde48648d08ab49a4f24dc31b89130dc2006400b80151f8e0c8cb144a798032005c00a8a791556363c2824a79802e006400a969914f22bd49108ab51a4e264c5e14d27968e2f1c191801126c20ebc00c8017002a2d4455d8b01085243ac6c7936494f3005c00c8015160218dc5a88abb2d3220240089361168e2f1c1d7851b0dc21bcc3378a93152e35045188a79178608ec21d91d894f32a4c53b8a8d1b06006400b801516a22aecb4c88091602146c0088b47178e1b846c78a7926ca2eec489825d2632426c43f861f29992d462ba96150032004440f85370bc617ac03c97068023249400c8017002a00fcb4c8b47178e004473e936504ba12c45ef86e10fd2209440f8aef15761dcc5a894c30a9618f491381151c6e2eea5a8cf2f0023006400b80152d322d1c5e386e100222f0c1ef8e9f16a21fa4412881f15de2aec77194c309165644b86922b1a4d3b8e9b287730fd20974a62890f0a96347c5688a5f206e2eec7fe88f71e812d460088dbb178500467718aef002e006400a8b51160200440658bdf0c6e5a641a0803f271240ec55d931d17760f8ca914ee3802e006400a8045007e483a5e7c25d07520c6c08a90ef1a524c925a8d699168e2f1c18d8019002e0054ac8903729862eec7298aef124a363c40f936515761dcc7fe4011968e2f1cb4c83a906360d04a6286e1002e006400a8ab508fe0044ac8903729862eec77f8115146a28ec1bb8a5f25822aac68193792dde0d4c06a919693eb207c4fa4011802e006400a8ab5008a4c0c00b8019002a2c045a38bc7298a11fcb4c83a906360d044879365002209745ef83850c6e28d481c87710ee64bd440f885d16a23ce25a3cdcd27123d446c98bc3002e006400a9361168e5644a6189251b1e5a6440f9365157624443b98bcf298a3b8c91096229dc753149b08019002e00549c48f5109660e8c3919622979f006400b8015096250ac0118bdf156a18f449d937a968f005c00c801516024e247a88d931786410c5dd80e526c20ef45a394c3179e14147298017003200545808bdf0c6e5a649c48f511b262f0c3708aef25a238ae81d92f4979f005c00c8015008a4e247a888191c552d1e00b8019002a2c045a3904317764e247a88d931786011401f8689179e4bb49078f84979f531400b8019002a2c049b2850517be1cac5e7890d01ca1b8400b8019002a011401f898f0a9638f25e7c50517be005c00c801516021bbc37989f715e92d1e9c48f511b262f0c9b0904317760ef43708019002e0054258942b00462f7c55a91e908522bd4797906529851b8633d8ee31776410c7718bbb168e50b400a8017003219ec5e7959129861b845e3891524c64d8492494c51cfa394c492848b26ca2bbc40f9699178609742a58abb1a3e08ec3b98acb15a62afc1bc87a10b0253aa931cee31776005400b80190cf62f3cac8803f1c6d49269b08015002e00645e78b47285a25cc5058af49dc72d1ca168015002e006433d8bcf2b22530c022803f0d6e38f69078aee968f2d1c5778bcf0032005c00a803f27125644a6186b71776595c71e8af50e322d4c4a54e3d979e19ec5a38aef002a005c00c959129861adc5dd903724c52d1e45a8e3d0cf6006400b8015216e40fc55d969926ca3b8c9bc924924c619ec00c8017002a2a9401a8e3507b22f0c5e392e3168d498e4bf93609dc738f445a867b179e005c00c8015008a00fc9c48fd52902594c7f194592022342cb2b84649ac708ec6b14e3d925219ea5e7c67b002e006400a803f160238f4a6186b317763b8c2458bce9dc7005c00a8019007e011433d8b011c7a530c3578aef241e00843598bbb0dc20e941f183db07c24d845e38bc32d320c6c18292631046207455d9365047609743b9828114122afc1bb8ee2a8c719ac1aa52638cf6005c00c8015160238f4a61803f008a1abc57790b726ed483e412920e9c7b19ec00c8015002e2494b2a94d70e8a38f457788250042498c4bc94629c7b005400b80192caa1d14a6b867b1c7a24a4492965111fe1af45dd83e32d5e0f849b09635178e2f0cb4c897915ea0c6ca1692211b1e207c55a9365157610a48755651870219ee00c8017002a443c33d80212ca259544ba94d6acaf03ec100815eaca3443c00b8015003219ec01094c30d622c0435c96511775594ea408719059a252a7eac62b1fa9594600c8017002a25ec4c08af526c2520438c8205297e342ab24c7190d0119ee887801700320054022803f2ca219ec58086b10d76530c577965510423a44a6b853d1c0217ac00c8017002a25bc4a58af48cf7443c00b8019002a01149c4867b1b46592233dd651221e02ac00b8019002a011401f867b1d2259c4ac8c6471c793a4631785a28cf7005c00c80150cf62eec35c94c3289e38f233dd3650032005c00a803f27125644748867b02be) (q (ReplayFast.packedGroup 6 0x6400b80152d321fec37093891ea210dc9bc80231606248c4be803594f24d82011c019002e0054008910f007e2aec3b980bf09622f7c21b937912662a840118bc3157e255cb4c8a55006a4e2471f8d4d0e4644543e28aa515ee39146a94aa58ee61fec05f83b704ba13f4193832500e6347c30184ef15be2242391c019002e0054008910f007e2aec3b980bf09622f7c21b937912662a840118bc3157e5a6488e8e031bba1fec3708aa514aa00d411782330e462c0455c8d530032005400b8323156a008c5e183190962349c22294549573004488793890032005c00a8af71c8a4b12391c9330de63424a53866f0a2a1e6ca4e8946886f0ddc55f8019002e005401f8abb0022443cb4c843717860f0c011823b15711a46432878122850dfe1db80bf15f6341412e901b08f611f4191898b1b5e1a4491489be832f2bec68280bf04ba0edc5818d4d0ff61f2c47a8389070a074c3bc87cf22c6262c71f837f022a045c90f898522f60b5a01fd6990022443c3fd93890032005c7a880151c564d8453c803f032e3fc457a4197ad32004488787fb1c564d8400a8f51002e00649c48a79007e1c8c5e386e112462c0c6a684b115de23d469384fd032e21fc9954aef95de2f0c2588bdf271200547a880170032004488796990ff638ac9b08a79007e383ca61863d12f650b45dd885d112a2ca2577c6e109622f7c008910f2d321fec7159361002a3d4400b8019271229e44918afb131600fc70794c31b5e18f44bd942d12661c8c5e3825d1a0a2c0c6a68afd017e2a9452a803500464c941c28aa103a61dc491489bf10ba3e4ca74837f15dd1c8e008910f002a3d4400b8019271212641d1872312ce4de44bd948a94f30e941db8a7915ed00fe008910f002e006400a8b011c6e4de44bd942d09622f7c37989330c6e5a643fd8e2b26c21b849c4892315fa2c0c6ee8a831a9a19bc286803f178639145e38bbb11ea349c27e8169032e21fc8dc84931f292eeeb4c93891c8a2f1c12e8011221e1fec370892315f6341457e84b117be24cc05f8019002a2a841c2877108da217444a87bf10865874592403f802e006400a8b0109622f7c3708ddd1a12035437986372d32004488787fb007e4e2473f928b177538deb4c8011221e1fec7158bef26c138ae2588bdf2d32004488780bf0dc2006400b801509720f244be898115ea50b4b22886f2442354c3778def0e32253455a8bc316020b2449d8023124618dc57e8d859bba42f45504d53a6c200448878019002e00544be898115ea264ca1649539316341492f811511ee0c9c192921f0d2d1c4e435871312a5349e00c8017002a008c1918bc31c2e2ad2016ce6f01ca00b25a3cdaf0fe618f405f8e830a9629043968d528db32ab46e2420f802225bc88740118032005c00a80110042083c36c94c4841f083c4924ab9941e3a8c1a84a9994122b2c14088b92631083e107892b1531083e00c8017002a12c4495801100424d844bf8af51c5a2ae41b98f07041e20a44328781166e252c85694051c464272107c4b117be006400a801715720dcc7838ab512764d845a38bc3041e530c31e892b26ca244485b969915c22aea55cc01700320054008802126c225fc57a8b4717862ae45a8d551169e571255cd361178e0e9c00b8019002a0044010892b041e530c2588bdf0c7a4d9448886e1156a12b44b487272d320c147998a3b1572297c34a4b47802e005400c8011004238d49b0897f15ea10de21b931092572d1c49594c4968f005c00c80150022008436cc9790db126e618e863d02ea043c06b91dd137228ba570c31d28d92b264888f050f9d2ae610794c30232097400b80150032004401087f7122212c45ef86e1154a295401a8a39147638fc6a68a5f050236bc11d92f5216e2bbc2a593ed0ef2354a54cce35124a2f0c10794c326ca244454c88231b9a40dc5779699178e2f3c5dd4a99841e530c9b289111c6a24943f48bc3002e005400c8011004200fc9c48abb2d32423c11d8bc71c6e0ea412e8bbb2aba1f14b1f4a7989320e82107c0170032005402293890d561d1400c8015002e004401094c5041e1b669b089712c7d083e00c8015002e531454c8011802e006400a8045007e38f400c8017002a2ae41078b511776005400b80192b22530c0228a7925ea4bb49b2854b103e2d1c5e3801126c21b64a628479121e1b8412e8ac92bd64fb455a8ad115a6297c51e930b21662aac5e18ae10a6a4aa2564c25d0ffa0ebc2a5890f0dc2006400b8015154a295401a877111e623d43bd87790b0a28e451d885d1c7e353452f87bb0f9e1a5c953822f217e2b225a8c01700320054107959116a2530a25fd20d11e612fa53cc015002e00641079591298629e45dd8b518db25314107801126c22d1c5e386e10032005c00a8b5115ea5b245ef863d0e5634ecb144b518db25314008963094f3363c9b28773002a005c00c820f2b22530c6c793650a962d1c5e3801126c21b64a628479121e122cb4c8bc304ba4fb46a790b28db3083c0089361168e2f1c00c8017002a39f4ac893652986152c36c8af51a4651c42138bc320762aec3b9969927da08ec6c246d99c5612c45ef89331cfa4d9400a801700321e443b98ab91cfa4d9400a80170032083cac894c30a9612c45ef863d168e542c0089361178e00fc90693ed17762b2c0b18aa10046) (ReplayFast.packedGroup 6 0x23ec47f86510ca602444b68817048e4d448948eb90f760fac028917b0b52231c79e957a92db450c889913906ca45ac32886532392206c4b688ff22a245ecabd496d86ca44e488991430ca2194c04891c90e8a25b470f516b8ca61944048916b1c3e46148ec91c912db4c4c13587d90266079c4b651d9902e4d448948eb907d64a54a5551858ca6194404888ff11f633948c28817048e4d448948eb90f760fac028917b0b52338c463954ca30b19448c291c980a24dda8c2c65311fe206c66e8ce52af625e4644917b88b6279c4a694b9251a37ba8b5c6530ca223ec3a187471237246c00a5143a22644e435486a503d21d0c8a18015296648f40995143866634ba5abc77f102e2d5a815c2cb04992d5e7dc8b569bb33764815503d91fe40f2693c787114a349c9895139a22615841b2c365182232ac35e8c9aa21f1e1c04d88a724a143be7448569002a111424881871dd9404e3c385e11382404a4decd090de626f2873c491083943964548014a17b4ffc178908f89220052832ce890fce024c1bd502b91fe0cc474486a89e33195c32a8090812707ac78c40918122024a04ac9ef03e9024e04a80930029404e41987dea00350443b74fdf90c218b446c4d079a0e248a7d0d45f0922139a7cdc45b15dd3e566578c31182a312c6a583c126693e1607286bd04760ea418d8a8f1bb6463a7a8ccab0de6331244fc89f113a005279cd0010d593c2e3958cc69c73342c272412d9c72170c3a6864f0dca06d445387871f5a2dd4b758b5302593c1e2af8ff293ff1e1c4ff43f387e6248a27ac939127632f42588cb0855b24cc5228aa9162610041ff86c9128e086427a85cd055a37ca782cc71190a316c7d08c0c9dc7301c6118c9119424c746594ed399a2200c6174ea3857602b2045c6b9011539f61e990609c7b37cc3664e379f725722715c11524be34a49604d53a9c61d9269ec10b1c1d34d649c893b191a12c46404d27a1b22122011c7590eae008a68dc03900764c945c24a15942a26245efc17508052f2e94a9235178f393400a4bc384761c64b24867f01aa14348e44bbb88aa37e43a293dd17de55bc7354455aaa2364438f8455129d2dee62d87732a162ca61608928953b1e04432894b0f7217a454e4b0192ce339257bc97919a92bd6255801495df253c38f8d1a91770d04214835115ea22ecada4adf990245ac612495f9c765c92283d0e5186d0b064fb885f0e3a1c7c6f78709129a0b1415f85091132225c00a895f0a0e2b7c4c98abb18962d4461a81d7186e27dc3848c3f0e3230ec42f871d0e3e25346f782c5057e14244498c43112e22643779371103e20946208c39058237d4395808c858300540eb93c90eda07ec9f981db0212439c1608bca92bf1c2438c86331eae1d1c93f8adf03b61db2283c85f13ee1c7438f8709129a37bc16282bf0a121c644c98b510a0e3c8418e83db18d22ffc60d8adf26e2207c4128c6f263a319a283c85f13ee1c7438f8709129a37bc16282bf0a12225c44c8015112621fc55d84270e321bbc4c983a516a2075c56f93710fd220944af881f108e171c00e801f0a0e34d448083db0722352c93f901d154223e44e48acb14622a348d5901315de2bd6b178ca495df5b4c45d8fde92bf217c4fb871d0e3e1c244a68def058a0afc28488971126226455d8adf26e220943f4801510fe109c38c86ef13262d440eb88fb0f1e1e043c692f112be035408495d706a6410c5168a27145e3fa46a68d05139237ac82e8b7b2b0234f4b69495f8f1a1e3c4af81d722721db40fd93f303b6439a56fc8cb124914264228b5b11be142431485c6957727dc6f7885f129a0afc384889524fa2ad255cca3713961dcc9754ab59296210c422871d1da52aaeab78f9a954b17ac33f4a79813612d252ac3d506d510e61ea8c6285831944353421d8cfe1a042f5936a819711444a782c1043a12c438780ca858311444a78b73065e006c68d8075037e0fd210ec451129a253c2f68b73065e10e41608df700f64f5c0df821d07e9286619781912cd612d4776495f812a024c04880108f8b413c28187e48e47319c6488c03191e569462840458e8a4f7200ac713298a005c00c8015008a008c8c293648e2700448878975285a008c9b28017003200540228787112657c2370c35506a2069c15c8a188b63012470340238022443c1079361004625dca62420f80465314b4c8011221e1fec05f86e10032005c00a820f15ea16c45e183c312462c0c57d8d4d1a0a1c8c47688f10e262f1c27e895f1a711c4e00a80170032008ca628723126e2aac1078af50f8a2ad422587132d7d1c8e00b8019002a083c57a87c5156a004488796990ff61b842d88bc30786248c57d8d05017e4e247a8872314f20974a8347238022443cb4c87fb0dc2005400c8017041e2bd42d88bc30786248c57e80bf27123d442368a550e4529e601a8af694ab0c6418d966e8f8b004488796990ff61b8400a8019002e083c57a85b117860f0c4918afd0046531405f8939063a1c8e7f88bef16022aec3b9970e841f008c10794c4886f02fc1db825d26a500fe47a831f0642263483389bf111a1f2a01ac48d249e0e8a011d6990022443c3fd86e12712006400b801509622f7c01a892315fa008c31e86372986383c5804035ad32004488793890032005c7a88015079200d2011c011221e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x320cb6f8ccb1a523ccaa91ccb318d630f463f8c2315c232d2a83cc951872319c60f8c7b15c2325aa7ecca518d230846538c3b15c231f2a71c92510325b2428254d7986630646298bfd263a3142975d2eb1a453b8e7718c3ca99b11fc92f4071986a31a46378c1b00e2319aa5cd27d1a5a12a457a549d945608ec78691f91836202463340d381a60242725c5411c9552264b381eb12c904ae63c831d189501060958040a77f522465752f3996a1cac66051c1a38232fa55ccf2114562ae48d54b7f9e4246ac5bf8d3906a6305a5bfcc3318b22dfc60c5119903e2a727a9c2f705d2236a756c81d0ac233f430d91189c8b53048cc4dc98e8a25943eb86aa9aab508c03b81bb277d29b66158a6d185e25c413d8c3094db30ac13d8c3112f2075c60e49c38c9e24021e5c8211ea50bb653683cb183a38e4805832d074a0bb4618896f12ea30bc61589c3061e37bca458d2111aa37243b749c3865a116c1b48d551d5a138c4e181fd29c23484314948b293a237c6f794b9113e5b42176ca6d079630748058e39074a12646bd8c2b12f630bc22d82ed09c535ee1968499073635ec9bd896b294222849b7827103fa086c27495292682233c38b876a9af71264722832d061a362ca52912f09c61d143b081b90ebe56c46bd89a520564bca536ce3914da30744be8981185e264c6154a6d9c720e941028a6d186225bc4ba8c2f18564f2ca55886f291529b671c8205074a29b4615897b185e116c4f3c9e7129a13aca5ac2c71bdd29b610294c526f629b424e80150c5222843b594b511be01a427554b5899e52d2536c205298a4dec53654c5861a126c27454b5840a139424d849d24fa0052924c5ed00d249229e5d3cb1bdd528e102920b294538e660b83c517f24084102901f074a52d4618896f12ea30bc61594a5298a00543148e39279637bca66876aa79711749e554cd8c52186c43b8def10be25542678aec9c730e9480f9021182e0f145fc94b5186225d46158205294a25bc61794c5002a18a42728e390896117438e88750ed6184c30d822aa98b081424b8e390e3a21d44a554a5861a5292a61c9c9157a2a346bf834d0ce552d6102849905da13a2a2acd71252a5152176c4991ae24a544b3874905da0052a55c20507ba116c27580a9061e34846f7948a842b1dec55082150f99527638c8954a917116c4aa546d827a07caa0ad345282951563a48014a7af109c5774f1da6ea4dfc78e8014977724949eb8823177550b608a83b51d9a34a482846918d2221aa9cec01f0f0a4e72a0acb2d0f554ffe69d8cb6934f1dfc4d353f986620ccc0484213842637ca9f9ccaf1102264c6544b739bde252a007cb7310ca118c1fd800f03824fe2079c0f301214f762c994fca6f71d249bd4e6ba07e37e43a280452516247c73593d79bf21d14255892912ca0e549e4cd6d0d554d5e45a927d095200543a593569e2713e478949f58f0227d29d0c1b722ab139427582eb015921ae3c0886507f6252c0e0807b05924acc8aa469190d6252c6ae85e90d214dee3a58014867b0cf4048504f8c2e07a400a4d9fa74227b2021c04320c51f9653787e5209e55946cf41df91961dbc0ef87649133225c44c8014a6f342b43df4a79813229e29b8c97319014d9697886a6a6c30ea49ac45139312144c4d853598636283c0358d38a66b0cbc21153119a9e13f2969c899112e4b4c00a52f58646486c80d52d383ba07ac463876ca03301a49694fb791f628664218615108d06c64538fb6825b04b419781b125ea1e1c480864725e24834151810306d60f5498841b1825a0cbc04d82a12cd6107424f82f923c206c41b7836b14323bde47d86510c9e178642188490bc2171a50cc09b065e44cc48086a9049a40ac3c68ef700f2171c80c41b1865e59ac150841d093e47842528097018606c40818a190e7635e297ac32f266a0da41b582bd083a108c0f192f500294cd6096832f07aa4c4415e82a306de4bc4480878d01225774061841f266a00540f586a6a66b02649ba84b4a623107421192c503c64c0e9ba8014a5eb030c0d881030322191c3a69621282904b61978e61088a0f7c15e836b083a439c211848d091e005406181b1020647840c886470d5204b4b0b52f18ca6194404852eda4ea0d8c34085e90d05494e24f9252a5d7516439092189ddf026404d84b29acf3bbc2ee8d6722c14046808871d08c54b8e4899358a0b3416408e52c5884610740f184b4a517247c94592a9894e129400a528b923e25a4a3092638eb20052928c8ab0029493e3888504a493107cb3f81b500f548be8a1868121ee03d607a8090a4570c6cb7d4d45a5ee3514048520f865a0f54934809703ce09c48f64b5f8c6e1af4684866f260e038c06c8b5e9bf719546fd520d85465b6a834c77920d1083e24e849b041d46368c68ce2a3b3303c35c8cb6a3930054134829f11520bea8c2c747245d45ee3c582691ffe1f828b5c7890ace1a943a191198d5257243524f3daa7632e460886b7193537664b68f3d18223764326864b0c8e02448e582471936205c88c4dd99e7a30444b690cf1936472c6ec896c9e7b25b479e88172a76191c6ec5143a82252d279ec77f12da3cf48948ff922731eec3dc82490a6a01ea894c0ff1d1f1c6c3404dd98efe3a3c5f98dd89e7b19343258647012254ec123911892db444c89c83652286) (ReplayFast.packedGroup 6 0x2ca4a718925104a014c40c9119011e075c45d92eb1b3e542c0b182c11926560463342c183ae22ec4929119104a014c0478d9f02c60b04a7183af23822aec66943af83ae22ec4929119104a014c0478d9f02c60b0439388192a164bac27a8b2929c61fa4b0a86d3292221fc4b2954d0e560eba462cc250e5630c2369c8bb124a44644128053011e075c6cf816325d6538c56583770da6075c45d892522322094029808f1b3e058c16087271032542c9758b2929c61cacaa689650e3223144a548bb83ae13d40478071124a20943f49119194a323c6108c5318fa1dcc45d8ca11e5e122c6578c3b26b256b245dc54b2bd6488463444f5811e40dc03889251032329c4129119011e014c6cf816309ea22ec66d4d9f811e191cb0b44f580e2249440c8ca7011e538c41280532232058c97982c0811f13d44928819011e01c4a388ca689eb023ca3884f4933f11fc97a44f5811e032c0388b2929c624944129119194a323c6518c2118a63014634965b0ee6244c1da893b06463ff497a8ca11e5e3d92047c0711652538c492882510321fa488c8dbd011e4bac6478ca31842329c6298c05187656d4b2d877312260f04024831b050a4c8c5048f6906ee2a8479789371f29023e03894e3124a209440c9119011e329c4cf95a525e6336c68e88ba811f3c846de80711652538c49288250fd21dcc27a8c8f194630846298c05187631a4ada965b12260f04024893b011d13d66de87731e422ca4a718925104a206488c899f2a1613d460c8c57189a37d461944f5924a20644129119133e542c6de87731e422ca4a7184f5184a307c6118bf91836152c35b81151276367a27ac9251032209488c899f2a1636f43b98f211652538c12e84f5192632446338c391806045449d83a924360e2227ac925104a206488c899f1b7a1dcc79084f517f63ff461e44f5924a20644129119133e542c6de87731e422ca4a7187e904760ea427a8c0917fe37d649d8ae11a3a482227ac25d00923ff41428c6b09ea0de447c4dbd80e224944128819223231046138c951996329462c8c0b133e244c5e78cb280e3075c0384d5999963a5c64b4af5802a049424b903080e301c457a899311752bd603884a91b7a25a46ac8af49b7b01c4254937a91772cec160473188de4bd2038c925104a01c4a718c93193e24dc40c8c971216446459492211326541a038c9930cb62ca4492882522321cc48218df51882309c641963b18160eec91080e500e222ec5178deb1b7a19c26fac73120862ca449288191bea3a5e6218c29263a30326fad119124a2094594865b0e62410c6a5890b2b2122ee18e83bd11751cc659494e3124a20643f491192a860b041d787312442553480e872b2a451cc688c89250fd22064a7183af0582550c594893d1bea2d746218ccb174a316c6428c2919b6457c18d851b244208ec49b873128862ae48d58429148a289cb4984011a0a1dd40ba8e969beb249440c95430fd2446449e92b519062e345e68c1d189e30dc28d825d075237d498a84baa56b446449287e91032538c1d782c10e4e550c59495c51882361c6138c5919a60ea412e9221126e11e455c8c6f1252291421492f507ca27dc1ff87710e3e0a2ca0d88cb256a2262ae2c9250ee62064ae243af997e309462b8cc11992320461f831b04ba0ebc9ac8584965323a44798b28ac43330431b8ca6ac3b32fc31b8ca4a38f309431b8c20a1171c648c1908b27c2471a691cb1f0722348c4808f3b25c9585e4929119091624a416087271af22efc0aa86810d061c848cc561598fe32cc6488c55184632d46358f3326b251c461e55f191ee23cc31e8c93184a302462b8ffd1981572662a863d18ad56fe65e863d199156960eb82c09ecb56fc6574b7b9132237a160d4e3124a206488c82c11e5e550c5bd8c41184e31646418cbf1996334c12e893708f242cc51b89f710be2c744a68961038221fc6f7871d057e0b142844b7ba23224943f48819104a0b047978b7b2a86538cad28b5d18862e946608c5b190a30a466d8937047611e49108c71235628b45138d4114d64b0c7b2817302ea341474bc4790d12512474b892913220f944ec968aab8b550c5944df59472353471f8a35157e1dcc60e8c4f04ba4fb411d83a91bea0a12ad2c92510320b0479795432b231dcc59453599472353471f8a35157e1dcc12e93ed047653ac6fac57922292deeaa18c951872307c63d8c51192e327c18d823b0752097423c858526b228d442583771d962532160ca0b05811b4e61f8adf18d90b0691094e31eae249440c88250fd2446416086d31bea31a46358c6716f631c26facf572a1654ec6fa8c932b0324eca83553b994624eca7e4df59eae1b4ca9d877316f637d463f553b8a363c846218cc118b6321461491ab2c3e24ecb768429144e28a499b8a6b0ee2212c1ff889528ed2dee6de808c8da732946378cb3192a332c35796f71a523a0a160d4e31eae249440c950b104a4464aa6901d29fa541ca9186af2a764464492881929c6542c7ab954d1fd2407455c8b1d12c22914a9188252a0e53f4790893d0a362dec49483a505821b4ca2142c1924a206488c971505811b4e357901d0da62d745f28ba51982321461491ab1eca10a4513817302ea0ffc514898b21b60b7c9538cf6aa9b312c6698c79191a30c466d903515c154ee6138c6f18b2)) (q (ReplayFast.packedGroup 6 0x243c66a8cb718ba20742b081591d724bc41f84bbb986e11e462543f19d5a0fc2199c3310665247e3c4878b012121ee25380148d3f0c1412e87f7074e23c4472823b1aca0a0443f8a0712ce34142368d388d3b515c6fb887b24390bd617a8274808b081c81b80d10f86191c022865380e21a82022c0d1123e1a7c1038651008a321c66f897319c21d1434e8928808b1f0c3298207124a207c4948045177630c4617897318392eee32787c3008a502c48986470c662eec63e8c7b186e320c18d851b0ee608ec4e48abd22292eee3e1804517764eec6244bbb9776226446581fb1b712eee3e18651177615b46fa81270e8e1aaa5ddc6330f860114327940b12264bc43a18a7917763994a834bbb8f860114323864f0ca22eec355856d0c16026c30c876d0eca080439280790bda54725ddc25d074a1fa4489810b264a4d6490040458ca249f43a280450ada005409386aa923f1a7c3298207123e313c62e8c6112e63cbc6314653840e014c329491f80e2246e8218c5c8d3f1a7c32380d1116a1f0c350c9250d2220a234fc8b5040e194449482090e8a1a764b2874526ea5104a1181570d55082645a954881a3081c323864f25e223fc47d80530d3a194c34f8071124a1fa449483a5123e034467091eb1856330c64c8ca919aa31744878937102a333448d851b04122d446394209988a08ec18d8c872e262e0c8ff8a27148a34141ff8d692165034648f820700e2014c32980d10ade318a068c07101a229b461440d18d420c6c48f8929074a24943f492f10412191c32780d1168a2e345e68c7d18f63204646907b0a3608ec5a88aef18ca109c99b91ff145221444278a450eea37cc7a6491f924a01c47358bbb10510346350831b040e24a41d289250fd2014c32992f10412191c327897919b632bc64f8b6d176a2fd40688815000a10446698a450476579c5148a2d11da1dd46a08e430f4a2d444288fe918f255cc6f98cc881a3109c214894f18f203446f746a180e230dc6218e6b12f2312a34fc69d040e247c3508dbd0d3e55226decc8512fe336248fcd8f190a33644b98f2f19b51a866438cd519be1a7c4b98ce08ca7191c32983db2b411a7e6c789250e8a24a46e4891f02ae508a34ed037040f193c3288207124a3734494869d00e2206440f869f0ada1a843a380151b7a094403c85c72b1d36f600a92f111fe23ec80446a180e22494323864f0ca61aac98f81db0ed21db431688d72bf2365a34fc6470c9e194c04c87430c5204cc355876d0eca186426f82030e4a17b446f469d840e24a46e689250ca61a7c5f7882912361a743a186a08d3b3f6497888ff11f60054134822d1ece0a4434e8def2846136c4a7491b84a25b1c74c469f840e3f6449489251b9a36f4329865111f61a7c7ff869d0e86246a7ffc65302661aac35087d71be93f8e6098cad1fc632727ecc09903fa1d1ca11469f9052193c1d286470ca6194447f88fb02661a7c35592df0ada182c9cf876d0eca136c1018fd91c461c9420f85ed26f11a7e32787e90c8e194c97888ff11f61d0c00a869f1bea3ffc1178b291e42063c84593bd1aa73da460a8c9f1896354c63c508b982631246568c9d185e5b8c6304f6992e23bde6618c99181e31146398d538d7a47a25a0d4ef09b657e42df469f853a123c212942f0839081e10387430e8e005434f86530ca22e8cac982f91be9081e1038ba28d4302645a042079b7a4bc447d820704d624943508ef7036259da350c81925e23d1435081311d763da4a4f860f1aa53bde40c8eef1a5733d47b44217842e30520f8c1f10dea34ac4ee45e58bca30048908bfa8bcb17941e083bd1839179661b83c7182d081e3288ef70d5604c42f28f6900e2191c49286511dee1aac09885e51ed2207c00a864f25e223fc47d820700ea0944804cfff1be93f8e6248c2f263a3342103c2070ed21db431687249ed3508c6aa82068bcb36f42f287650ed218a4a64894f2a9117964928dbd0c8e193c7b482070eda18a42f28829071a1c927b4c71f03761db431495489def15b430580992ad536f632892f1161e09ec6de8745008a25947b495330c323bda7b4c745283e4e4cab790089def1aac1cac395125136f66de8e97961e2e8a6fad2f1053e3bda6dec6530ca225a43ac87570d3e564a6cfc8ab1a4722b400a4b418ad204cc3554b0f961e1d643ab923500292ca66048cc11946324c61f8c572cca3092587c969093a126c98148bb961e34e2369c65325e24a546fc874528ca4c7c9e444f5a6ea083a1c6cb37001e1a42199c32d06663a2492d41638f0e0bc489893a31dcd023e0388fe3125101c60478dcd011e389c0478163208601c4492882510320e3465388c1163e04bc098908a871b4884047816320863cbc0388b2929c62494412881922320e3432389291a4623021c6cc69195e242ca9d4163a442023c59494e3124a20643f4911902c613d46328c6f183631b46388c6b0ee6410c4888bff0da64e5c1c694b92a990e3602486b70a962d045c48bc90e564154865887f140e29c442f9349071a163a369c07128e231a227ac163011e01c459494e3124a20643f49119141632946518ca719421dcc49d891129fa410c6508c0526ae4fcca258cae875f0c744f642c18a964894741416380e22ca4a718925104a206488c8c93192e323c6338c9112762444a389506811f) (ReplayFast.packedGroup 6 0x32dc35780d119aa152c48880af0fd214146618cdf0de6239c5f48ba916c230ac24590371252311464383a50876434c0738405146a2b2c48d8c871856335412e90b30f9e11b47bc440588761abc48886f30c6e3f1c6ee8377154241a498384bd0ef627ea18ac0af0732122c3a2804515e102be81b9548804302bc81b8c870042330c2588649080a338434e831516a61c3a34ed037190e008466184b119c21a74387c97319bd1a760108cc30c92101425880af07320344848870f16a603c470e8d668043249434e8ce1015e03441cc88290f6202bc29685350d860e6401094111c9a2cbcaf4937b002a07eca11402192521b0c05783990e42056c100868100f6193401082991f6e2cbcae747218ed21dbc3a483128d3b40dc1cc80d112ae552459b8828880b03ec3888680815f101466f8ff1080a337c821839901a21a7451a8377015d1a7662e8cd512265be434e8fbc815f101466f848b188a410c62e8c2b07520c6c057868301aa0d4c1aa9713047631cc34e8ccc815f101466f955b091631148218c5d18560ea4057831b0c960084390868701aa03ec1a9842728891c8632587211bee21b4ae782991f6e171a202c39900a6034466a93d1015e122c622904318ba326449e88e7123e293c06a94310d061a1c5198cb711f6192c37783e30a960084643843b154e2c345138947080a3ada553cc8718ba3354615825d1226360c68287cf2df249848594a4f923e02bc52786830d0e192c0109411048a4272527c48b188a410c62e8c2b0752034466a825d07324f4418d8913149e40dc4948c8702aa10ec1a98a2d144e353468290b308da259c43f87cf0a8254546d18cb6949f33844b99037190d28cea18929e923f03441cc8fbc91cf337c49994070962330a472d16117562a9c42047dd86361dcc1d487f120e11a8e12e83a90fe2461a348c21311f2250477844c1888a293cae38f9709d50fc631b8ca8873340dc6438c2b07e231743488399216e33340688cd50fe21dcc23684c10916259c622887f1ac50e661cc8c2b01a233541f88c5d04ba321c0ac848b188a10ec8598a3506ee3adc11d90b719991a468fe839887e30fc41cc83db23fa4d1c251896912ce1d2c3a4936e8d1b1b2c364819d09e23432345ce8d04590fc6821815901a2122c85b8ec08733337c1cc848b18890e660ac80d106820e64821869116a23b021ccd043216e0d040ac80d11d820e5ea408453169e37dc4a5439582164b02068d0431ca2338408080d1196e317481b8c87284e36a46668929074a0f846158c45063625cc66f903f1932014c6d38b5118e624e4b898b83072a289c3578dcb1a0a29ac6548bf707fe042c346868b0516595c4b0830310fe1dc4a0d439596c22ea45f4810119c231746438c45047625cc66f8cb7170628b45138d411a0a262c9618bf728924c5423b8117131a09644df85470e664a9c7b6863d2066330a1c1cde321250c0e18d823b13922baa109c31b04764342091c49309c90346068812304f6084a091c81d21920fc409194b28427122c81b8929193236a46d38ce1028e321c615897319be04f41098cc322ee055c1c1421396c22ea40808ce1188a317418d8c87284e36a4666823b12e6337c344893716a231ccb898b83145a289c6a08d0514d64b0ca248bf7080205cc0ba905881a324a41f087c3207e0342080c0bf19ba3384485890d121e335465b8c5d0202051e1ed8129028e23fc57f92f0828f0f6c8358cef0ad2084c0f5814711fa5aba109cbb70d45051e677856920d607acb578d6d066e0ce4832410199c2243c62e890d196e242c66a8159017e33740a38213040e04043bf881506060e46098927e860738245378fb907325172109cce1121e317405f8e2719b9051e0a38ce1121e31744868cb7121633540ac80bf19ba389c10381010d4a1aa43bf88151c6d051e670890f18ba242c66a80bf19ba084c0a387db23d9084e6708213020305646228101195223a476d42139216335405f8da919b90406670890f18ba243465b890b19aa02fc66e86471b7a2054109830320da2efc3ed839123da3cfc8cc80770bd20404340439199c2243465b80bf19ba0c0c4878c5d072a35e2181cce1121633546de8213123e02fc66e890d196e191c4878c5d060653e42b486a9072e24a2181cce11b7a084c4858cd5121a32dc323890f18ba0c0c35186a9026233844878c5d121a32dc323890b19aa36f410980bf19ba0c0c35186a90fba0e4449447dd817e3374670890d196e23ac4858cd51b7a20546668c2b121e31741098303002a09b48f68c450476191c3518cef181e0f0447387e91e7e14343d08ac714620d5406a83512b860f6464391830876337a351ce890d463d12181c91f0c8e07ac00a82f9255a4192109c0bf19ba242c66a8815199a30ac3f4890d196e191c4878c5d02b2326447588e711ca2fa45d48b61025e0ce46bc86a90c2e1f6ca0792a1073e311423687dd03d60e941ed823b1466321c00a8c0f1412127c024828929d631cc1819713170628b4513873b1a8229ac66187a1258655cc1ff8519042536f605f892519b935a60f58e0882b302fc66e8d6919c2242c486890f19aa32dc62e881d0ac205646d18647025e247c1f84d699b7a33544888d69196d37866f092049b7b02fc81f8cdc9ad302fc66e903f19aa244c78e8c5c82b302fc66e890b121a))) (q (q (ReplayFast.packedGroup 6 0x41a048c0f7012106060c0809082f705ec0484187830e0242097c12f012103b6076809081e303c404840ef81de02420c6c18d012103160628090818f031c04843398c9a0242061c0c30121041e19c8090819b033404840b18162024200ec01d020d064600e8190826f007409b401b80360642099c01b026504d600d81348277006c09d4b41878e49b24a9d387190122164c08ca890cf1fec615437f86fe21940c18ce310ba55ec9ba92971bf10dfe432885d19be060c6718cd90fe602fc00b8cc717e22ec45b48cbb0c7a0dfc60986b927c655ec2908c6107722214656892315f6262c7e092cd0e4e219c0cb8c2e910b04541dc885d10ca1ae400b8cc70c7a337c3f980bf1ff222143938e80910b1c6c9e193e290cf21fc442896b08da254a1bfc8651976005c6638cd90306338c42e88691ff24f8c5a0837f10cd1486553957a86ff042c25c820119be1fcc05f8bf117622da43c88b93169232b4617852102c20e941eb83dd124631846248afb0232097418d81971a0a0e1402d893b06fd14866178575040218f466f87f3017e2ec45b480d5037e06f407c8c490786248c55b8afd15f61bc46ee8377131619cc892876922aa1c9c1eb8d8118c2045c2904b938402337c3f98c9d0a962fc45d88b69185e014c0b283a507ae248c0578c60968332ecb6086b516923272553d37f28a9219e7fc820110ca217400b8cc710d2219c5538ce3168255ea5a4c0fb0e3614cc3434b4199be1fcc5a08b49246a4dea5a4d3cf0ed21894034929709c92d0605f83a507ae0f744918c61189230bc57d831b04ba4a6a553c201197618f466f8ce30fe632745208a5f160a2a9c0348923074a455257fc72d023246c2575ccc3198e25c466448bbae1632b20d7c1b9035e48320fbc021181d060e0c181f710ca2174112cdcd2a91060e85b8aff044a07dcaa18865002e502c0c188691ff2219c42e884b2dea080c575818f1176339c6248c61185e20e418d83a904ba34e451c8a371a9a2c743e789610a8251343938cbb008a1a9245dcb4112e200846228c2b181e31746548cc319323bec07286bd063622ec6844b41976a2db45fa8c4b199230c463193bf195e327c379831b075234e451a8ddd1c062a844a3877b084e10f48aa8b5f07c6305257fcb49216e2bfc236822503ee060c00b88691ff2219c432885d1682517c10184e7015a0b9c04d8b4b0b7d2d062368f651682080c8aa83a51726339c6a98cc897273da45c74b41abf206e45c984e916821dbc3068768972702b404d85be969342dc029846d044a3fe40ff83e309ca06f48eb4aff844a2bfc4118533253a5a74323805121412bfe1128ff910ce2174575c71b154f080c8c9422590ca07dc1124a339f7e339a4fdcbbb1865247e640863718f9008e0119611002122b691a872326ea1d640084723a46a25944b488ab093a0042257d50b28b657f434a8e83022a300a0fbc6dd03ee12ae9bf84ab178d07de49586dd1796005c7fc886710ba1e0455581f7040242dc0298d550e421d149bd874b12c606fc178884902be53542e341f783062f2c5d14183802e21a47fc886710ca2174425818312ae247c47f832d065e0cc45e5848b0dba44dc2368aa721ae27ec0fb84ad115a259439390b7095e4ea43918a4f2e8a28ca553c71b245d27ee555895721ae249441183131aaa12bc39393a90e4627ecba28a4f92fe32da4fdc723149e27ec5894a4fa7522ecc51987270ed61bbc4a3842b1c4928ce9d4897f1c4a303c9ff8c5c93f727ec51b8a0d2bfe3a0c78249fb9f92300460e83b5189d24ae36e84a7094a2f1a48fc1831ff2219c42e892510461eccacc8721037206dc1b747b1848e08b236ec96912ce195e456937a895f321463f8c01183a313cb9d8c7a84d32fcc7ed8090844b2174aa4418390ca2174aa48867291e0f7c4348ff910ba36ec3d993a106e105fea788ca681a313ac06884e482db060c04840f3a4e203cc1b54105a28a3f7463b401790ca2174258957b10d2567c7fc8781002e006c00e865703061b9cb02922f0e761d042828815207e3e0a00bc8692b3e1e0400b80910caa4bdc2e2964d245e141440a82f31dcd005e3d884b11ff2219c08280170662091c92c83e107be0f54257816d0a0a03fc8cb416d848e0cc43c08901102a45ec4e186490dba537409b86a103ee07b2082c8692b3e1ec47fc88670f024dac0bf91970a0a205411289010dc605b4453948714dd005e434959f1ff21e0408286490c9e141440a86dd0dd2170c4198b9317c64134134821b002e37540fb8b9a8dbb1d0439e86dd02db24ac14f8ee6820b21a4acf8ff90dd61b9cb02816d10661cec00a82690a0a3d6c082919684d3007c1348f1a820b3fe40db88692b3e5814433885d020a43f42df47b1923e1ec436f491f8962219442e957a9237027ca3e8d728f633fe40c288690c9250cc37585c50ea72f9c19ec33b06791c3e29387528d432d2400a469d955a248a202c5ed09ca138c0dd82c700f50e663c38b751a4d089e47e839f044e49a21bec0f92aad03461758f96815f0edc05f8b0315f6065c6a68d05131650949f6811911e623d491490e91f2626fa010c0af004203441cc848b0d4102be49280af09163114821831b18b90c5647a86af0a96244431b8a9b15964a0c6d786970b121f3439680bb06fa0b8c78740af804232a41cc8c99062a) (ReplayFast.packedGroup 6 0x3d9e7968f65a6f62592467c1fd119e18b47d04f5b921a3e2a79fc6f3131d3ce617580149e3b1c5c78f4f1b861e5042782c89f257e3c12787c49d29413c1644f80151de30c3446d4407a91e133c2034edf892a125c00a4eb7865a417a756d4e10c993a66a4784e509c6080c74bc30f00f53a369bd896a9d13226c99541e19d12078400d4e89819207840c845938eba19fc2c995649d0315a43524e37a79e56c49bd45d18bd214e2289d3730735019603285d90ba2144c84996b69b8f222c6e34e1d87ae5ad26e0d2890cde43c49214c6b92fa319202dc05b18ca38746e08c7880b73a6402d8c6918d631ca712c25313fd31ae4b88c6a9b83394402d44638e32118a6c9c3d5065a09ac1cd8d93026b079c09a4d3d9fc20242686ce350c8e48fc89491f318e3178c6d34c6b9ca231e2634cd8f00b5313610d824a986b3b7c5634b1b821e0364339935d029d1fd6101939088cf1584327873b0d4902165f988f509f9016e04290b700b6021481d8b1a80b7021402d903b18e5072e11789f480b7072c81b8c4d18e230d425c846718d21414636863700b5072e0428bef095631dc4b88c7880b7319c5ff8c1b009231ac2a58c690d5e24443fa8bc9171209741da9597284a3d049c289db153e072c02d9122986b31c463387f508ce31a40428e35206e30d40228dcd18362ffc1e080e5189a3c8402486bd122609747208e9d045e042ca6d86a90d4e060c8e687be88cf119c6e684671a1a12ac63c4d0d810a40ec639897918c923c60978b1e88cf23c4233808516370e3471244679c6a31c460d8c4d11e231cc61a8b1b18f225e4632903717fe021485b8c67179e31ac4608fd9163e3e948c18466963723c40428b1b206e2cdc7124b1b810a42dc6338c1b189a30d46388bff179e3a5c63548f1a0760212459c78301211d563a28754810b22cc04284ab1899052e3f88773157e3aac961814a8eb31adc2a5863d122229cc54d86971b5e044c703414b957e0ddc88e92c923ba3432042c3730eb222cc4928c1b096231b46378c71029620a458d808518d618f44788c771d1a389258dc929074a40dc2458e25186a3c8447886331785052e1b988b312520e9460d8c6f18e2394c633814b206e122c6328c351e42354c5f984c988da1b720a5c8b30eb2394c6338c7118360974489837312520e9463787f117fe01240a58e35186a3c849cb8e891a7a4c8a0a5cc67009231c412e837318ca12fc63586470e8a383c35296b9021615041fb94250d06281c4ed80d5050e13240a548b398e231e46e080711c6e31ac4598c4d1636306c81b8bff1d1230d46dd882518ce1adc7404e8998d62ffc5e78e5318cd3a066388c6f0eb222cc6268e3718d631e43b98c670a964fb45688a5f261631b43249197254a1c149cc48b39b9a370403888b29c6f37040388c791c6e373458d4e378eb231bc6e0807118e231e44858773189a2c6c72990371c6a265c4608c1b17fe30d49cb850d04ba358c3d04dc198f258e46e08c768eb338dc6268dcd0eb23a0271bce370a0a1d6463c901d18e231b45ff8c7918d238747448c649d33075c63b4e8986e6242c31b8c6f0ee638d461a8f211392289c9cb922a9c6f1d6463c903712c51d663ac8e3718ee3a24746ce351b9a394cb124e899c6e1d647298e249c6f31c46378c690a0a31b431b88f18ee621b471b84ab15de319462684271226306c181901118691d667de8c6718d231bc6388e890eb21af45ff807118ee24a41d283e107b6306c61a943f1e4243aa3acc50518da31a40388c770de623c4633851b0c6e31c473b866f10962a344c58a5d1bfa225439389670d925b642d695870eb13a262828c6d18d201c463b86f318de319c28d8637206e2ffc35e866f151a262c39188ad0e4e5b62740c96318f11f1e48988f50f8e0e2273ec23511de47ba6b2c20507ae13a2436c86d11e331dc08284b1176521b643681d718ca370463c8abb09564ff46398c4d186a39f463a894b1ca223c438e871918e221fc4358c6f1aca306a73ecdc118f2075c55d8c73130231926e0c1d712c73874632486d83ae31944368def10be31cc5a9897918f21b7457788f112c63702478c4b1176631dc577842727fa30d463288f1156a212c4328c6f095631341d38e5118e22c6460d4ab595de12c45b982bf255e2ad2735d18315de252c0de8b528b2f2054b1e93670f71021632389251c1a1d1435295210b2e1a0c3b681db1f49002631b89330d961b240048177010a16ba3acc7570eb2500a70fc747024e387a726c32101be0d52477c8ef11e623dc84344ab89564dfc721d37b12d138de94a8e4d2bc1387625c8b1b27ea25e40388c728a27436c3cf879d046a144a6fad4110cfd36f6340833901e1369e189860b0e862efa6c0c71728221d7c3cb4d6d820e2402160c7730581359e48a934c8d1b009c3464b478d6a2d1a01fc8eb007d26863f789a09533244cb7041f181c607c23f5c7eb1531358e1da955c9aab23d491444af8d1212ba160c911058100b635f802c9aa720249ac4d39a5e23ce2693c90f2b1105c64888170873322941cc4cef864653325fbc91326c12fce4898d38979f244c5e7403586e600d25f1d2f12bad1ec619887b0978f19448b54bbb8e3246725dbc71921c52e6e3f592e2832b06549784b93866a494a326c32d1cf90ce632590f6820f192c19c40f7866e)) (q (ReplayFast.packedGroup 6 0x1a7c61f41579e422a844e48a35144e2dfa035c92b12520e9449287e9207e394c02e80dd10fe07cc02d84ab00d6322c6308cd9185e1dcc9888f328277017409d805d01321894a4f956b02ae24a206ec05d0e8a24a406e8301013215743128b35293e1a940ab86d32ad50c0606e8745124a0c04706936512d21b4ca9e953328410c0602e813b9a46079c36e40dd80ba249406e8745027622c44578dc91212005209dc05d124a20a406ec745114622844658015245a1db202ecf2303e604ec02e8e27060231842588c5720b231542458bfd01ba314435b8c19009257245c28b3d124a1fa45ac805b1ca220a4a858c5b12ca22d43b9854b0e4e1f4c3498ddf06560ca454d8a9f157e29dc7558ea90b1e26242fc8303950e1882180d3fd00b904ee06e805d12520e944928e27091638d45ac81f3096204ec728805b096220a46608c97196a3214606863d0d6e2cec69d413b80b60c8c3f487c30ee620a4904807108de22dc5d98301184a2fe409d8c22860310ac5d9846f12261dcc3e1832304ba42043988a35147257c455f8a431c7e32c46488bd91732301c75584010c861914024816f1f7d037636e8b5900ba38d471389251252394c40e80dd03e60e94035830127fa3182180cb5900ba38d471389251252394c40e80dd03e60e94035830127fa3362180cb5900b60c8c2368e351c4e249449483a51ca60374258877306024fec66181f7027632da180c77316b2016c1918e351c4e24943f489291ca6207424580dd2a160e94035896526f60bc417a956f08da1c9c92384b1060209748408a39147628dc71f8d4d14be296468f854127fa322c65d8c13198e0c145a08e870a7e045431e822f195a1a540a484cb084e0c0c2d18fd3165e4fe4424836f0f1e0242181c75d0b361a1c33f835d11f608b4083430192520e9424584b1184a2fe46119059027718f46f640dd96b25082035c4b100b61324a858bb300d630746408c85189e31fc12e863d0ee64bd2035d50b1766293c4bf8cc318ba30ac66a863d0ee61cc202ece5100ba01ac7918cb480d712c4728805d198218f42558c5b122a2d6402d8c4301ba3214214961f03e641645f28b5d174a01ac49489251b0e20a41f28c29157201c41818a4519b21dc4b488dfd05161c9c42182ad11a235dc377921481bb394403580dd1249017603589251ca2017406ec82906021b7202ec1f30ee601ac49483a509562d6402d84b100ba30fc6198c39186e41644898c172bd61cc42a0854b0c66540461e405d83e601ac49483a5124a12ac6c38e5116b212c441483e501ba3cbc02e40dd89622d6402d813b12520e9431988e90c6e18f406e87452526383435296b908da05541fb86832de2471c6298c7d1aa6323a09dcc9318ae30946408d531e65037664895ff18fe31546a98c2280bb1dcc4148071116e2ecca8587e900b6548c4e589c715422724a838a451a8238fc6a68a35144e152c06e805d1d561d3c5618adf1b122e5c7e282e3046a08f460e846f08ee55cc0b78df3136214442ff84f680d724a42558c8712ce5224957801509360f9472889650e8a542c178846d074a24943f48d8716b2016c0f984b112ae2bbc55a842710962d4c0348199040206f43b7859b0b3e1a1c0af90d72a76042ca6a813b1c5a02c4424877100d636746608c4318b641641094d9d89622c6461f8c33186e4164398406b9852305c60c8bbd16fa0e1c03593d2990f24944128929074a1fa42558d871ca22d640f984b10dba25945e5874526f60f940108d9d201230a46178c2518464ae43b98bb30c7a321a804cbcb16b2016c804905f086225fc58c8c84a0bf33649658c8aa0131b744b2937b05e21d14a858bcb16b2016c258884b109a210c6638cd91976322c630877120b218f43984d9da0123122643c91113922af43cf8a0f288e25fc60e4159990e30ac0ac8ae119a9361e5ac84ab1e412d664b38965094a4dea3aac9652d624dea0f9c1f30db912fe12e933909f912f60fe801483e707cc24d937b0e450c0624d849d002a4dec3148ba683e712ac3aa81f31a5a3d9c4508d9c83e74cfc02d84bf0eaa01c466895471882320c62c83a71b0e12c465f905916b22e845d18d8f027a332c61389132dee28d451b8377148641a452c934f097a5a44ab9820d02de05cc0ba8989131a27c450b81f3051e0c04265505782b652fa3aac92b00b612c465f8c8320b2415c52284bf18824cfcab9817502e605bc2148a591252333462c83a716b22e847288ccb0eaa1de43bd898913e255041f2946d09951d5662c8ccb1226320c25f8c410eaa0e9c2588cbf20b21cc46135059927624ac4365057925628dc02d96f71ca2332a3aac4b1197e587431e8755196512fe9fe8cd11c6a320c9b18c271c4e31642458c0b1c6a320c6c78e531996325425f8f2f196537b648a92dc875f1dcc28d8ded075d3bee77d8bfb076a30ca826d0570fc92d7e3798b5ea02330240728ca28e63097439850098936558a43dc87b12d13ffe31e872d02261a527e4c5e925c90b8e3e682e30f913efe019828480473cb479580229f7b1af44898acd0cde0c941938a93130a29dc95e4f9780ee18b42f491f287b70f6c1ea88c08eaf1d5c9314f93a82246727c5d1b528213e0e31b8e7e949b02fc31e86b514993de631496789edb1fc418d823b06a228b45138d4d1a0a3da627e895b17e5) (ReplayFast.packedGroup 6 0x31465e8615010e055c66d88291dfa152c55e8d83109e3f920abc2a3020e3a8c084878711ca24044538413081a00548b98156810f04243c880c5197a18548b0850d193e493443f808719b61e1c4538847002a17ac43e82c702ae1b5e0fe8fa08c2b14343c88c9f0542493443f88a9010e336a2b7c93d0f22327c4768fdd28161b7c32487052c0a4a94062850d22c232f43ce962d157a00546c182a1249a21fc454949119b50dd638b91f28327078c00d4159865e09a41518b5b241904260848c4b124a20949fe96dc8213249441290b7207e30c41a08615191a0eec0ab8af716a204241ba856e821340fc66d90b7124a209430a815719a630c46468b5100b64b2c425894b0e3e2bdc1a09043011e24a459d8f4702b223ec47e878f0f1a04241c8812f0326034a30ac925104a075c6e68c6319c242dc669903f19b630c467386d70c29213e6d681568c2b339c1a090b72a3110e642188470c2a171a1bace5300ba312c21c8375104614cc0c18eea8873017481a940b072e21b21bac05d19a6336c6188c8d02ae1c641cb8e6b00b63d1cadf8ae082b3394c0ac8b3303e50566729805d2a9224941d2881d10461fa4729805d2aa2016c81a856f20860dd40ac83f1176a2fd46468c3119b6312c664843919a64efc6578b3b182a2bbc1828e6d0852559c58c823b129628b4554884f10a21bbc6f78d411c7e0afc88a8281108e145412b85ad1c790fc672989251046207402d805d206a05641d2856f2086257c45b41599986333462283f102b1257e4858979123e320c60e8c370ee608ec18e895e8adf550c7608b3b27ae15ba59dd3bf2a9915be28389790ade320c60e8c850ee63db257bd0330a09127e20e84a1093e005256fc31b13912ae6089810f19f110e602d8323087204aa55ad14d2c322a6a3dec7bd0436418a555ccbd18c63d2ca7d4a6d8c8e3c7c7e4868294b323ec97887df0fc215a497c4a55951a262c9604a4f8a823d6a51dd1ad2581270e4948719173e5204047868720ae5162495c63d07560c6c6f649159a52497a484c7a90d0522e619a8d3f117122fe6e6957a907320e466c48b98c923be489a8d45031a2e4c37590b5002a562c77448b795ee3212328c6510d4a1aa43a3973e916710c499e48b19dbe570c00a43338f0e270c9fc83330b8a159c7989536915f14543d048a3914659ac37386eb0c260052451c18b1a8d02b624c83d7040a359427282c5015a4a3cb5847d588b603441b4475f90220f344914723a2ca390a36ec6572ad11b4e40a882311811a7e1e686c100920fca27bc4f704923924341836b0a5a4fe227bc36d09ee0dc232bc93d03e5194e48b8b332ad113ce07580072a2504fe2a184f323be04fc2c646438e521cb44df46258dbe192448045ff8a961adc806459f85e64ee446e459b865a295227bc8fd237a4fe2264c785116512b629687be88ef36444aa442ba6f621ea1aec9811889056e7108b8682af339c646897f19c103163238005018a1a94354874702ae00747d28f1c82af191c06286a50e8e1d0c00a892502b600146e6882902ae1c5c38d835d0d064b9491e435da6424d0c5f14157800a48fc78f93e10ede53046d340c5924a191c002805d052a03146e6839127c2055c722923e852b191c8cd40c5924a056c3238005052a13e48cc90c100ee1f549a180c512010c266738cd318c6312ca968ce0852b035449483a5124a1fa40ad8647000a017446092a50cfe384c2b487d70ace1f6c377871728221c649a183e50b8e502caee8fd91af200543938d810612016c14a884505f6212c2368a6d06ba339c6698c6318962004781435d9e420d746688c4919be304c64e8c61288e01244878355145a289c71f8dcb051222e44b0435d92e23334622910b293a3c020adc647000a24946868e270e2e20a400e87d50ace01ae9fc8900803b191c35286a90e8e3e94b9f85390d05001624590370042007449287e90602410c49483a502b600145a88f2100d6016c02e8fe90fd225e46418c7b168a2e3460e8c4f18fa4f5c28d823b12724cdc5148f0d23fe214445f87770eea28b45138a451c7e341420083ff0502349c05c9044800b24a41d29043206e01746698c9f189630c411d8caf000a29141ae90b9158e28c49eb95e686bb0174631831b17ea2db45da8c8d10962144427955100b63fa4214894b14521c2447687770eea4104664415ba3061c640ad876f18e248fa180d03703e70174aa4413b80ba502c39d813a803b0074492413bad861c14282406b92f230da00ec81500a6011402e903700d61a9c35494db0e860fdc2b6801f02760074100875f03e61efc5b182c912aa55220f9cd912a91007602e815f0ede06fc00e81578e32552209dc3130bce01e45b1406b9252055481b881500ba55248c1865280bb017409d904312520f8c49288231b5240ec49586dd03061e0455593df00d504ee5e5805d124a208c6d4903b12561b7425581830f0255bc9ef937b1a55037647c8a3122a5031e03d94110eca178c33f406ba6f6031c00a405d80ba195c035805d12d20be46fe9251018f026467a406b80ba195c391805d0dba0be4236813b01ba07cc2588957124a24a4729903f074a01ac9fe892b00b612ac57784ad2a160f9421381dd1d82589c3b6871f0e32167c86b815f01aa007499680c5018e24043b88157127634d46608c57184a)))) (q (q (q (ReplayFast.packedGroup 6 0x164595805500ae3774410881317a241cc35d90690ef643c442c898d15ad248605f83771e6a24848634b3396ee2fb405f8935063a380c5a0896f21e618dc55087710862251c42583770f761ee4117850d1e1a24845994b7796ee2f7431b8935010201fc03e805900aa015c18e805d17ea25c45f48b7f20e6242c550877320762f825bfc05d17ea25c45f48973179a0ddc218831d103224bc5dc915317792dde32d83770d861414879897312e22f345f48b77103203944978bb89683196c1bb86f317ba2d045f6850516ee03540728bb916fe36a45f04b7f86ee2ef45cb8b83074a0ea45e68bc523ae592c6d64b778cb61414040807f00fa016402a805708620c741a98357074a388468a823b17792d8e1e08bbc96831bcc59dc96f21e52cce6ee866f12de18dc8794adf8a661a0c34388fb0dde08943df4a578bae17544a342b18f4a1e7c28c91f5248a190c15889ae88e30c3410296b509d201a42384a2580f201d439249b9865a4a424afc7fb1022327c88d8cda91e31afc60a48ed82123392472cf37113122fe0848c310786339245ecc63076e30c245bc813015521461969526909f005cb1e48298eee200619489c889e326644d989eb131a13c40e847ddab86505c1ce47598e0a062c3a08e668c87068c0d381528c2b03c434145eb803e1e3c21c459b8bee1cac4b88cc68adf502c36f8104898f18ac29885aa89833c64480440d867a24021f3c32d16ee4fe2096c64725da04b214bc7fd052d082e16a885510ae26cc4db8a25060e10ec8ee820b13190916122807a86eb03f427b43098f0e455a182c155163d055e6c78e351181052e3ee8aca821330c40848c9f010e33841828d8f19b61ff40a58e2718c6122c60a82971c6a2494323903b125232348948cd30ee6055c00e8541052a57ac1b1812d18d1055e31683748297042464f8c31010e33841828d8f19b61ff40388ce71896249440f8cd304760c2465e854b029630548218c6302ae3f946468acb06ee4d3a0a5cce11b1e336c65e854b1e8e249440f8cd30ee608ec0388ce70ffa2fd45b68bb500921adc14b83c11b9a323421d83db0a1a4a9466483fd06a20c7c0a58acb07cd0ff62a58a2d06ee35341f3c2e30eb10f6e3fe8e6922290c266188c4b010e33841828925103e334c11d807119ce363c66d8109193e191c49483a50612305446080490a1a050488a825d158e318c5188dcd172e3e5c63492e51df10c261828647010e33846c78cdb124a207c6698773186208ec0848c9f0ffa01c4673903720863234631843b0fba5a4c5048acb0d4615e47f24305810e33846c78305189614149df808719c201c4a058cdb021230c481d8cd30822352c11d8773222a2af48218c632a862b7a182ccaf010e33840388ce70a0a332437993bf2816336c0848c9f18622fd45b68bb51c4e318c2458e3520760e0460a8c8d19a6104402486bd0ee639dc0f88fbd10aa453a112c84b128d04ee0788680810f22d40438cd3071a0894084808719a636a466d813b197a22d41c68c312a92055e6318157193d0a5e6318cbd0d6e0a5c479820991ee3ff20abd0371c6a30545e78c4a8277021c66981571b52336c45a838d19ce042464f8c31101e0014323813b125230541d28049060a318caa1820904ba38d47ec8c4b11820c6c2968b1f0ea6042c7d2805b07123c7c2188a3514721bbc7018e3f250e0a1a182c9290c8e36a41ed852d226a23c20abc8b5010e334c1c68225010e334c1828da90a0a332449483a50306336c0848c9f195e055c60a86bd186201241c68ce70f02203c631954304ba082471a8c4b008a0c6c07291e91c823a7402d822f02161d4c80b87be860b22d40438cd3071a552486b8cbd0212327c6578157182a1af46188049010e334c1c68ce7101e0c146d683d9102a336c7a385050a96502c66486f30612312c1969351241e49a49f3810b2bba1a5c2cd8a9b153e109c7018a77128e22f42c743098de60f641e091e9240a016c5468b2113163c22182d0d70212327c6578157182a1af40438cd30f0230c4407829719b620546dd87e5209a1ef417795791dcd0a5e65e8c63022a152c12e8f41244e2a8c47a8a3d1555055e0438cd3071a40dc1044087916a042464f8c31101e014c5b68bb5010e339c5a881d715de4ff402d8c8d084e312c182823b07762e0c5168a2706ee350471f8d0514d6295c96184c705023054821800518c63fa47a58cbd1d4a095412c84cb0216045c0f7815f130a26540de89ef143611941f382a703360a3c1fe40878f22042464f8c31101e22d44268657010e38d40ab80c51862312c11d8791193e32bc7ca8ddb2171055e45a90370cad021e45a8657206e22d432b879102ae0a5c19783df1cc21114ad484c1057a4cd40fe81032176021c9524297916a055c65e8109193e305435b8c310092195c407884d0ade24f43c88c4b13ca08ec1e088bf010e2e1c631831b022a24a44008b130612109c87f80d50d0e1a0ca08871b11fe041c14d829703261072184c351128e28bc3778e5922961a1a0abccbd0212327c60a86b7116a195c618880f109a15bc49e879117ea2db45da805b02ae312c4f2812b047610c41e088bf1b122e1c6318f4b0612289c66495bf042604542888d05131626e43bb869505c226343214157916a38d432b40878a1a22d40848c9f1862203c426893d0f22) (ReplayFast.packedGroup 6 0x14cc41085a08f2b05fc21883771e1a32cc3ca8c5f075230b23cac31d126a05fc5ae843106ee3c341ab80d517ca32cc6678ce5175a440401383a51c0630b41e08c11040a41e4a52955302c2049438986291f6a1bbc4a3884b113246d4acf9411198a32ac7ab879498e3081463896b499670d041e18e3898e318a47d788e11f624062634c89910852f965ae817f205d2f7e5ae817f127a22d4abd4b5d82fe24f42c98bcb2ad127d64528ad6916753149bd4593896205fc7018935086222cc42589470dde164c5998b7f0c7a2d744fa8bde96bb3c8c46391ce8eab2d745d64593926a22cc2c9897d1c0610c44258947112a12c449e875515ae254a3aac935063a22cc2c980bf154225f470184311096251c44a86ef17ca31c46348d8b12d612743aa4c69a6f631a4b6a4c878ee632ca634d37b0936179c46a876118d131c6642877310ba320a634d47f00f61804340946f020d2f9649a831d1166164c05f8aa10ee225f41bb8dfd0e924dec69b8d690936204c60e96e519051d5600a86290ec9164e18e817f1c0610c449a884b128e22542588f511e461d5458094890b252c0666b951f154221743b98cce8b2740540bf8015185a2c046ff8d431c121f7c083859312d52c064ab817f06ee204c6678b9722de5ca458047558ee22a843aa950297bf2dfc31e8c7e973f2eb45b28cf896ff33144be8c8096bb25f45c649f982fe0ddc6628c252dca32fa4fac97d197122ce258817f08620c7459988951e4622cc6628cb9191218f43aa817f148624d418e950318be2a84237877128ee5a42459c8951e4624d452184b1017e25f46408c7f0c7a2a843b888b31085242642288b385163a4c1ff417f82fe1b1e02e810885b723ec484429592262fcc12e941882ff05fc16d8dcd13ea36a4a9c90b706ee10c418e86c706a603548cb8d891b9e0a544ab8a43126a24f481b89250fd222cc4b88aeb031e08c40fb8ba918ba326483491dd08fe0974024898d2d222fcc50b8a391c7e0a1c169910c93eb1b1c14a837712e2444466646c785b6373414a8957127a5c7c1d5897103ed0b6e32b829592e60a5416d903b19050b6e4b9829506ee30745cb83c10752411c627429582fe363c1088a4306ee24d4218831d06823734a9c9037039636241a9822f01aa465c4598b97207632fc16d8ba11f8a3d3423f82952d210b6e83489f519950a561bb8dcd206e072c1a980b5033a08c406a822f1b9e363ca9c8e0321f626342e486f7142e251c425910d05b60b7c1c28a37163a25843638aa10ee2414c8cb8dcd206e47044928e53052a0072459c37708620c740e583531b12373ca9c82111486380c49a8c1917f22df46148c251e9a11fc06b90692d220aac1068df3130a1bdc4fc894710aa09020e5c3411df630641d58bf882ff05fc28288b3039636a465241cb9166072c0bf850506ee25c46548819125e288e6028a2307823082459c1cb02fe14144b8837711660c742188927103207dc8a98c2a916710c418e83a507c60f646c48353144608bc0728b5d1815072e0bf86650a0905fe0bf81cb0ccb363c32b41cb82fe0ddc218831d0cca072c1d283d91b1208bc51188b316bb20543bf8dd5207e35d400f8f12944710c418e83531b120d045cb90772b69072e0bf8957039610c418e8e21116625c474f89571c0624d42188ca916fe2d845d481010de61e544a348b396ba3292332c92f103225c401041cb86ee24f40e5892f10322baa0e5cca308620c74459417f92e60ddc218831d02fe072c6518cbf19021994459cc0922a63092332c92f103e543a0e5c17f12e60ddc3328c7d194a4eac40f910718a624bc60283ab039519964b983770c6e25c433290390ee2288c32b81f71166373462e4a2388621bcc18e8a2319062d761bb8c2722a640dc6054a239c0610c449a894710960ddc40f87bb045e288c786466592ae242c08095431996441c642417f92e6255c7018935086224f43328b5d194e2e94660817f2c4232144a387951b9a550a3cac85510ae08445218377126a10c418e903923de1dd43ca8df3080643d4940466592e624d4218831d12161dcc550891f16fe328c8e38377157e08ec3f8866506ad2dfe7ab837708620c741a086372b6a3084786835707520f0406a8c5320f2301259dcca91cf207da108c21117da2cec5e68b7792e62d020e5c1cb1b112cee1088bed06ee2ddc59d8d89045e2ef411d89f517c12dde1088bed16c72fa44b88b4180ba2fd259dd03716c62ee2599d29511322b5e91a8f6484230ddc02c805500fe020402b807d04223454b728bbc8423084459d49218f0258f2108c21112f62fa2108c21112fa2f32108c2110c7a2f644908bd50c660ddc218831d16662b5c06a8f1f0d065044299830f12de2fd470787451ef2362c5df93891e1e0fda56bcad706a52cce43989a52822080c4b787690e8a2fd2108c92117aa02fc1bb8e03126a10c418e8aa10ee208444a3897b0dde2fa456b8d8906a608bc06a8adf1e3e21745e88bd90d6a1eec84c87e912462814a4b4211909602fc49a831d15421e445b8808100fe01f402c8b2b00aa015c5218377086225ec5f48ad71b1208bc108909920e641a442c8ad514262f7c4c24ad787862ef2490ce03126a10c418e8b41128e2ddc5f680bf12de25ec8798637154224845f08b3317c202fc31b8aa117d22dc4040807f00fa)) (q (ReplayFast.packedGroup 6 0x1eae2c78a0512451e563f480a1014e091c3d587630b1e29dc5818923074a0f341db94af19da2ee45e280fd2c7a50523b1c6bb0d6a513c5ea471392024bc4281856b0c222dd488742698142029cb3a832f261e09a49788bd517b21ac41c98a050b1d1bfe342850d29a1181e3c082490f7513ce8b182571a3e180c2a844018f0e3e0216ec1fd0ec62dea169c3dd2d6908de14d8422841b1e342e2853b123a567a09fc07b2822382a06dc9a510e6583a067c93508620c747018377148608440bf8b5d17be1e541178029041a33945da8ce1017e30c445f96e504620d4c66980d5046e033c0cc8f8f1d2a429c0ce80db134a251c60a8caf0802560c4af820515be0b748cb8c9f00a64264664815f2376336c0858c6320d2565412e847d131a28e4aaf8a171a9a45643e640cf846e0ddc218831d16ba083445f835301aa05fc6728c312dca334c3ca8231211202fc5ef8ce1176a00a411782111506290c7018ddd126a0b4c06789b71366286c4e7907515422b644a386ef0de632bc56f8c9f1e3e204465e86b512462c0c57d8a771316100c279813f1be5033e36188bf06a603541a08a570dee251c42585d30b9a033c65793bf2b461b2433787270d7651ec64f40cf8f0222fc6188adf12be327c02987bf213214b42a48c15040a057c8dd810b2b2a28f458389230d6a32f4a279437283a049ca58871b0532226418780cf11be182459745498d82572c3af42d386ee2d74106817f19ca30c4b728cd317be33843ca822f0dfe332211bc17f16ba4402112c50d0d0d08365ae817f220205fc4b78c2d0862380c541821102fe2f7c3ca822f005208344b78b5d047608dc1bb831d044a0e941a980d514860f5c62f8f4d033a11fcb48860700a6326c14580b519ba333c1698231040a04f46ee893502be21743c085490cb61c4c6628f51128e248456c47138476333c3c08cdd10ba22dc42187131131248631b93070d5e32e40938c688a9321745d680eb12422734662854913091c4e029815f0476333c1178e0303d21da43778f6b128d181e667820519ba24d4317947b104233e49058adf0e4e1bbc4a3884b11c60c3418787132b3e1d1c6628f570d92173456c422582fe1e541068bdf12de337411d8ccf040a0ddc701893508620c741128c5f07520d4c06a816129da18bca3d882119f2482c23881e90e2508960bf8b5d0f2a08bc1068bdf12de337449e823b199e0b4c1188237040a2eb401482111506290c701893508620c741a083ef294a181c65c8225116e20844098cc500a6335c31e872b17ca41a450a85f1223e33d426289470d9217346f94225886224d4701820d02fe2f7c4b78cdd127a08141a083ef1602014c5f2862918e20894187900097cb0814a528edf0e2635942728125061e47540ae4b01840a24f467c920b1dbe3594272830f23a5181e8c0805328f6208467c87470e250b4eaa995052aaa04a483c83d710261dfca5181bf16cd08365ae817f127a55ec3ca822f17be2d740bf821106ee24d4218831d041a25bc60882d304760f048a98ccf06a632ac06a86072aa6555478f90990e362692303cc111c0608bc11d8ccf06ee454c1e091dd1f22181c7b589470dee331437fc85d1241181e11d8ccf046e2eb4014822f1c0643ec2a486ff15b2251a2a4d069212e335a169c17f12de30b2106c96f041a05fc6088c2d02fe1e5445b8cc50fd22d7410883771c0624d4218831d04760f046678f9123ba20844098be51936335c52b86f70092251c2e985cd05a61524397888b0c0e29c42c542d382fe1e5445b8377063a10c411d8ccf1c0624d4662821116ba0f047c891dd17ca1bdc4a3884b045e1e043df8b2f046e00a45d682311026555466b9069131a285c521840302e626244108c9b00921fa488f9067173e5a4416882d3111a0a2c00a8287108a07f450388cb1b962584393876c841b1e540bf8e03126a10c42f88b0112de08344a38cf5198a22de45b8ceb199d33d60bf8bad0f2a00a41088a43126a10c418e86f90dee33d420095830556412267ac6f70df205fc3ca8b5d042224d418e8175185a2f965d68029047643ec66788132aaa41a466b420d8c522c044b7817f18222eb43f485f101321e540148b5d04220ddc49a8431063a212c49f8be5198a08340b9817502de33d442a8ccf1132208440988df236a30b464d955519ae0bf41e09153009241a41a98cab20ce0354a0882871e3e281c65c8f3d13164c2a106c795005208445418a43126a10c418e84012b0625742418481041a552c3654cf58f2a0adc0bf802917be08446758ad897cb212c7d680aa960325bc0bf837708620c746088b01215e32aa580c17f0f2a2d7449a831d0c5208bc616823b199e2f9439e861b0e86331446c9553197218f45508b010ee23ee25f2c62917ca3ebc3e0830f0a6a5044a72807a8f2b05fc1bb84311e1a32cc3ca8c11078230b25f2c873134a5044a7247958f2a2d740bf831d126a10c41bb8f0d06ae03545f28cb319ca2eb48808027074a2a0c7018ddd040a30b40b083a918be41e4a5281252aa632e438985f119ea32ac31a8aa1044a22dc4108813198a3d4464d8cd70e561b244a386af0ef21dec2e690290b5d089649a86291c0608943b286ef128e212c44b88d8844b18a439e861b1ea2089267cc62928f63ed430d86ef044b089446c4cf58c5246ec9e780530c2e) (ReplayFast.packedGroup 6 0x8b40518bf1014e2f3436e897d1b1e2fb2053cdbb0f562fb2051c22d17e2028c5f48971051a1b72051c0a70146425c5f040a384ca086c5e08893045a2fc4066878713fe0bcc129822304de093c1088bcd0876028a108c22d17e203344ff8253049e28241088bc9066a1e1c744848d17ae2fd44b78bed0c4a0f6459082cb9f520782051ce3f14b6029405183bb099625cc236896717e9099610d82bf019a27fc86c840904ca38cc5fa4265819a08b45f8889312e62f347ef945e8437224c5e0822d17e203343c3808100fe01f402c805500ae1e5468a826504360b2c712824e8597109c05280a3141238fc1088a5b1792374c5ad846d08922f341dd84ca84cb015c02c807d00fe020402a80cd0f2a34541168bf11a2e27fc6b7850104a60cf41278bc9019e282210dc05700b201f403f808100aa03343ca8d1511262f041168bf10f0e086c129824f141208445e484231ade210c6bb81852025093e11d80a5014209fc14183bb07860f044048bcd17da2ee49558bd0843703344ff40a797821e1c040807f00fa016402a805716d6099468a824f04a25b1c10f821b0596029c1348be8814f08b45f880cd0f0e0294053884d100625ec5f687e114de21fc45488c300222ba457391fb02fe2f348738bc88f2b21743ca426596d6033413287b71c362fa23dbcb6b04ca08b45f880cd0f0e25ec5f687bd0fc222941fc4265845a2fc43db879504ca2fa23cac78704d3224c421422d845a2fa40eb8bcd130225e45a08bec845b0334114c7871126217c421884111b623645d782e70bb60c446858ed6819b08b43ca80cd17da075c9fe8bcd0bca410c9ca8bc0819b1e5411683a5019a1e1c1e483cd076e0f0c5e68bb9178a2f0422d955701520cb41b48b531e6e0af411482690fae506a3cacbf1045a1e545f683c9179a1eae4fa896f17e91e5640c8b6287f325c4084422d845a2fb440c83f927fa140e71a81f287f308b45f6881917d2015c02c807d00fe020402a80cd1a2a1fa45e0874f14120fe41bb8ae90a062fc40eb8bcd0ec701744bc81088e270afc6f74503814a029c5cb884d1792230c43f897116b22fd2132c97f179a25c45e58bf4845b015c02c807d00fe020402a80cd1a2a1fa405280a1122e140c5818e3f14ee1d3c14390c5045a094c1178bc5065a213c5f4882f04ca1d8c1b787950f560da2132c91704ca2f6435c87132a8a2ee2132c787268a15844b687e704ca368a427c81b126a2f4435a86c117b24d145dc45038fd2248c2818be910362f4435a86bb17b22f5413d8a0b109d140e4c08975179a0a364fa8bf4845b033448b87e9014a02843a78287218a094c117822d051a248c5818a77126a2fa441785030ec60dba281d3f90ab64c4c28149358fd21e1c05080a71126206c3f3912717a11d8e4c08bcd08b62482146c917051a0db4697876317a2206c5f48981179a0f745dc896d0d72513a146c8ff27f20a345ec86b50d622f445ea83638a4a1a0a146c78706c508b605280a10fd20a1c12990c5019a1d3c02b805900fa01fc04080551a2a1e1c11688ff27f20a343898bd906c7159c3f386a5299e1aa2146c0d50fd20284051892315fa2c1455f8ddd1cb2054c5dc80fd17aa24d4425879b0cee19cc37786370a762f72116c0d50fd2431411780a501420a1c12980cd0e9e0dcc02b805900fa01fc04080551a2a1e1c051828d06c608b44918afd160a2afc6ee8e5902a62ee407e8bd5126a1e6c3398633120124d65a18bd110362fa44bd898117e222de0eb8bcc845b1e1c3898bd9036234bc9788763289e40f41168bd11c3e0a7a427cbf50fb725bc5f8428d8fd2431411780a501420a1c12980cd0e9e015c02c807d00fe020402a8d150f0e0da43ca87ab0e262f640d887db01fa2ee43608bd11b42344414647db8e262f6448b878717aa25b435d815517a2432470f960b25e11eae06a87e90142028c4918afd160a2afc6ee8e5902a62ee407e83dd17aa2f345a18bd1103626045f4479581aa1fa405080a310961e6c3ca892315fa2c0c5828ddd14ee39648e1815310362ee45f480fd109a2f545f88f6f0ced1e5648b87870e262f640d8879517aa25b435d8bd10ac2387c87287e68f2b1c4c3c3944f12011c4e35c86b109ef2f5407e8bb8819b033440b8bd1102620545f687e909ee2f041e1871317a22fa45f686b50ec62f6435287450a0725d45fa44f7819a20545f6881717a2204c3f485030e26376435d86b50ec62f545ec80fd2c921a9427b8bf10e8a0f745fa89731799140e40a8bed079a140c5dc471397da029405080a712462c0c71f8a77050e43142c88253045e14349898e8b2af5140e066881517da0e941e483b7179a2f141968ced1e6e09a43ec826b04da08a400a836d06d60924222948f054a16dc42242698f0e292a114c7870fb209ac13680ef002a170442040cd902e014c5e8881517da1fa43c385410fae1f6c389822917821e542a0930f04d2140c1e483cd076e03345e68bb9260a2f12389c7db0fae150440b805317a220545f687e90f0e08a45e087950e26150405080a727f20cb42b38bc517b20edc35a87aa8f2b2fb41988794845315045f68787078622dc35d86c10d6a1d8c5ea8bb917b224042b381b1126a08a410f884e926b03c4a0e86150d023a6c93c492192f62fc23cac7e90f2a2f041e188b70ec6240245bc0a1014e))) (q (q (ReplayFast.packedGroup 6 0x2ea45c88ba112de10ec5d846d1833e445a33dcba10fe22df2007c6d1173a18f400789110f8600ec01b8039007a1ecc5d6867b0d362a7c53b8d4d1a3e1f343e78ba10ee221fc0c187b90a1a01745da88811752236430f862f0b162e423d9c6d1173a18f400789110d121ecc5ca86b1256254bc54d87731bba2e843de8a9d17611ef6358897b0de62ea4aed8ec88f671ecc5da896f12ea2ec45058ba88f671ecc5d887190f7a27dc5d447bd8f662ec44c087b79fe22e323d9c9170da22e7431e891112f61d545d487b717221ecc5be8b790d720f3431247b792f62ea43688b9d0c7a003c01b8039007a1ad4520952f153e1dcc53b8ba12bb616323d9c20528f618bc905937b1c6e504424d947e8f5725bc5d846d185b62eb42588bb50da22ec44ba89771752340c5c6474f92ea2ea2368c2db175a12c44b78bb4877f0efc5c042db801e2492043c9791719003e48887c3007600f43f4800f175a021c5d087731a3e2b2c5688abf14be0b6c5d488251722164c5ca874f0da22e723a7c00f175a00f401d87e91222021c5d08d1f15a2297c01c863d0d3619ee39586c685b7021c16d8b81001e2eb402e8bb512e24ff45d84087801e2eb44118b91103e2ea43f48911007600e401e805d010e22043e78ad114be164c5ca89490cf50b6e0078bad0fd2244401d803d1742347c569837905b519ee5ce863d0e561a6a2c9c6890d5e4ac216dcba10fd200ec01b80ab96fa53ac8c483c12205003e3f489110f8600ec01c803d122e02ac5ce863d05b61ad435886b917222e545bc800f1742347c5688a5f0d361c9c3a789170f86209a007c2db0d722de43588b950d6a2e440078b810f86245c0558b9d0c7a208429985930cf50b6e0078b810f86245c0558b9d0c7a1fa4488862507862df2007c00f0f86245c0558b9d0c7a1fa4488803b007200f435a86b10d722e445ca8b7905b62e8468f8ad114be1a6c39388270e9f18bc5dd93cf0d271d545d842db8d622e5435c8b790d6a2e443e1891701562e7431e88210a66164c16d400f8f86245c0558b9d0c7a1fa4488803b007200f491386250ee62e840078bb112f625bc3aa8ba9176a0a345be83b7170919ee3e1891701562e7431e87e912222df441683c30a66189435c8b7916923fe43df865391f61e143c186148c4b248c556917c85b703f434182db0d0e23fc3df928d2821164e3f4822f0f66164c5c0824701fa041c341459396fa2ea4488803b006e00e401e83c3050a281c682898b1a361a6c4ba87270ca625ec5da8bef161112ce1929602805f0154349898f15361bc455f8ddd06ee00ba0b1ceef09660be40b144f790da2ecc49d8cc6899755fc64886bb19411226151829b030e05f42dd807a88771e049f8442ba1e2045c52a4265998601c4662424b9e1632ea10dc6fb2059009602a8025135a013a0edc717237d033647d87c4814f3d9c79688a1085502960c0807a81471bcc76440a185ba139a040c8051245015602a8bbc80ff4f2c90540578e4e51ea02ac05504962fb402b87da80fb0cd4a284059865a116ca93405784962fb402a8977116d01561258bed014e2f040508bcd17ea086c5f480a517e201f403f80570102015402c80a320e61feca5c9221178a2f241328e5f1e65029e1258bed0142029c5e640a1814a2fc410d8be917ea34745ea807d00fe015c040805500b2028c839824b17da1fec050899329722fbc5e08bc5203e34543a7825d063608ec50483f302820ddca3140a584362fa45fa807d00fe015c040805500b2028c839824b17da1fec4be8bcd014a2f041e1843b1246076c0668bb8887702945e0824b17da25f45e6821b17d22fd403e807f00ae020402a8059014641cc3fd8b031c7e09944ce8bc4819b092c5f680a517820f0c4be8bcd04362fa45fa807d00fe015c040805500b2028c83987fb017e2dc459580cd07ae2f1412e831b04ca282450385931b0634145e49325070a124c2448df914a22f646aa868f0f9903361258bed12fa2f34102821b17d22fd4a62937b28f64f3c5e880530c521ad40b2867b024e2f62052c24b17da25f45e6821b17d22fd403e807f00ae020402a8059014641cc3fd80a501420a345e283b704ba0a1c71f8b031246076c5dc83dd0199076e5f686c10d721afc5e88bd917aa18bc707874527aa36646c581db0cf503361258bed17ea086c5f4897d179a0a345e283b700fa01fc02b808100aa016405190730ff6029412e80a1050e38fc5818923040a53149bd947b17a2014c0668166851b0f446bd8d7126f60814a52421b84962fb4490824b17da086c4c08bcc84373e6c5fa807d00fe015c040805500b2028c839824b17da1fec5e083c31302086c5e6874f1c7e3fc45878b0317aa2f643588922849701745fa824b17e201c45f48979116d092e1258b62849f039435e8db484972ddc5e6824b049d099603e807f00ae020402a8059014641cc05280a107524e0a127ce5300fa01fc02b808100aa016405190731b9a2f1412e891317820c6c1d480a501422f443fe8287140e360c68283890216093c5ec9037040e1aa44928541103e347c68a424f978a01f403f80570102015402c80a320e62f3c81b8bb884972ddc71a8bcc845b149433f4223ae72092a10dc97b13022fc45f78bcc8423201c49140a792fa029c5f840cd8d761b0427b40a79302264c5f440a3819a) (ReplayFast.packedGroup 6 0x342c317895511c60c3c6f740599e6e00ee44f94ac806f021c5da8b9500462eb405f803717321ac431a862512ea25bc4bb83a5076e0f341e18ba917622e345c28b7917020df422d820529564f2c23b403780462eb40078ba5006e0edc1e683c307922e145bc8b81171a04a47569345013615a41358d38806f003c5d28087176a2e540118bad006e25d41c9892317522e4435f89770ac2206c5bc8b8d040a18bc7d5947b1c3e2f1c9058b571c0100de0438bb5172a008c5d6803b006e2bf45818b051c7e3964142822f01562e1402c8b81231209ec5bc82e9001e2e940438bb500462eb47938b89019e25d45d8913d175109ee0118bad006e00e435f91ae80b302ac5c2803700762c0c71f8285045e021c5da8023175a09ec5c680590f5509ee0438bb502b7008c4bb8bac815700dc01d8b031c7e0a1414382fd160a396457d8d05010e2ed40118bad017e003c5d2803927824c941c4838b17122e0418c846d08f22e3422280ab12da0f7491b40ab845e2e245c68445006e00e41b791e501aa053c5bc4087810e2e64007827b1749021e5ca8023175a02ac5c287c50d12008c5d680bf0d624ac45518a3d001e2e9401d80390716021c236946126f502ae0118bad01562e340a3c98129722ea2055c00f174a126439140878d12008c5d680bf0d624ac45518a3d007600e41c5846d12d100f614680ac8047008c5c8800f207e2e92011c14700ba2ed40558b9900461adc01e4023828e01745da8023007b2de481b8086804701745da80230aea02ac5cc800f174a00dc01c803d027a0eb43958b9d254a465c28680d51a4a163453d89e306f2053c1d383a502b50eb60558b9900ba2ed44868039007a1a6454f8e3f075a2e041d3c147007600dc71a8b8d16fa0f1c1d343ad807a02ac5cc805d176a243401c8699153e38fc0a3803b006e3dfc5c28dcd171a0ef45be83a7901e3a1a0a3c00f075a2e92011c0ab173200dc01e8b950d5e008c5d0851b00ba2ed44868593153e29dc2c6880916f902ae0078ba5007600dc01e8023174240fc5c880ab16f2051c5c68b7d10120f1c1d38b950d7a146c2c68a7b06f23a1c1d6cd8f17510e9e0078ba5207e008c16dcd8f0189051e5be800f174a40fc0558e351702081c0a38dcd1709083e35e80e5231d051e011800f174a40fc5c88ba1101202ac5bc83c12312281c6828a09047600ec01c831b1f0a0e247188b94815702ac81b8b8c8157122c5c0800f174a051c5c283a7063640fc5c88023174200ec01b803916fa20248c4823b14124c8c1bb890f17060424945805a8047003c6d48ba4801f083c007890b0f65003e007867b041e003c85b8b910ffa2df2007c00f1732083c3e1803b007a008c3b887731742060c16d87cf10fe02ac5da888120762ea2055c96712ca4f7c3ab4023841e00ec01b8ac315a60de416d8ba10156083c5c08ac315a62df40118e271709008e0078b99041e122c5bc8a3d06f200ec01b8039076a0e241c58285064608bc01142db95a628f41bc800f1732083c01d803700720b6c5c08b7d075a0a141178e27170a0e241c583230047016c7308b8d1d0e11e45d4802317690eb6107848b16f22df41e38e3517190b6e5698a3d06f2083c01d8037124a24a440f83a517522df468d8e8707b22e32107cbad05b62ed41d6820f0eaa2aec5d8420f85b62ed41d6800f1732225410743ad85b62ed40078b99175226045c68df9001e13d45cc420fa6ea083c4b342db8e9e0b6c5c283ad16f20ee41f98ba116fa1ef421d86c110422e4221dc58b07e702fc01d803d0fda347c5698a3d0c990eb616d8b85075a10ec1f9458b97422a743d543f38b160fca3e2c3b716f9193601c803b017e25bc9928bb113262e022c5c0bf007600dc01e8e3f1a9a347c3e78ba110fe217446f82fd16fa0edc14343ad801e2e6416d8b85017e00ec01b803d0c3e18bc5c887f90c9a38fc53b8d4d0b1e162c68f87cd0d7614345d08771172a21747e887bf170208bc1d6828516f919365c283f3807600e451c93c1171225bc9108bb0877f225c73242db801e2e641f982db0f8a2df402987bd079246045c642e992ee2e3216dc3f3077e003c5cc8129166a0ba43268015072207ec3a388ff1c223cdc5be8ba905b62e32326c3f3001e2e641df8129166a25d44bb8ba9171a3b7c1868d648b3318bc4109212877f003c5cc87c317221aec5ca944f20da39d43a183f70cfe1c643d542e9874a003c5cc8129166a0ba40fd874702ca1db42cc86aa85d3003c5cc8015077e1934810936d05d235921dfcedf06f62e349a283be8faf1d1cb1347c587e625bc4ba897717622ea45c6862f040a0f5c9e58fb487e7003c5cc8b7916fa0f341f98b810f7a1afc5ca897512de25dc5d48bb1171a1c64ae6948a8f7b1fec05f803b006e00f44918b031c7e29dc6a682870f7a347c3e782fd17522e8443f885d11b6237c41087d687e72de41e687fb017e00ec01b8039007a1f1449183f316062c1411d8e3f14ee353472c8ba1050e1ef456187cf029e0bf45d4877110fe039442e8b9529d2237c3ebcb910c3e163a3e2cb79079a003c5cc86c10d7e2e445ca944f12ea25bc5d48bb122da48845d08b89063a2f0a3dec0bf007600f43f9962a85b7242c01d8037007a22043fb87cf1ac23a1a007c2db001d1ece02e8bb4801f2eb400787fb16f910ee3f987f90fda)) (q (ReplayFast.packedGroup 6 0x227c9d98014939f03ec0e149bf8f1e211a4ddd2752cd505560aa8682936f3c640c686ea936b0d8cb2e89c89367407c616972b18bd26c612391e4935f2bec4c58b031a9a2a6434b4299853201ea4d6c7ad13d5267661e863d187d266e7bd8ca6931f321c65a418f931e5bd40c740859b063414042426592f209924cac995190126663918552931b1ff44c6499592e6331a11fc51b1afe1e7415b823e932319ec2a948c592f2320a2ffcc23118a305c5fc8c1f1dfe34a42ff498f931230ba4c6c54b04ba045435b83b51e82489c55188f52545262665d8c9d18262f3c624418f82122bac0c784b304ba0424b3489710e5618f40fb8c992a2a1adcb00895b1591166e2fb872b0b36330a259cc2b12e230ba007c00f096500be007802e80ab01545cf498580aa2b62158c055001e0ac2278c00f00aa13c2032c00f00aa01921fec055001e0ff24c1c00f00aa2ae24bfc055001e37024b4c00f1f790c56007805506291a3600780550d1902be0078055015d257e02a8982926b015400790fa9243003c02a955e855b003c02a82ac9213003c02a8b5e832f003c02a8196920b01540078b46807f0154007803e9187003c02a92408dc3015437045b1801e01542d8423f80aa08fa45bc00f00aa359a459c05519f522a602a8f5c9143003c753485b80aa216a440c00f12091c0602a870090df015400793d290cf003cac6484f80aa003c703482f80aa003ca6f482d801e01546f94827801e4912242c00f00aa121225dc055001e12ea407c00f20e9200e02a800f219500ce00780550065050e0078055028500c602a800f00611ffe007805522e91fde02a921e8fb7003c83f47d780aa45223eac00f21b51f1602a800f15b51ef60078055223d1ede02a800f20911ece0078994801b003c00647ad801e26423d5c00f13111d56007805520b51d3e007898c8e47003c4c24699801e015467b4693801e01544df467b80aa003c4dd464d801e01544cd462b801e01544da4089801e0154044462580aa26622c9c055136d019e02a80668b1701544d9458980aa26c22a9c055135d0b0600785528417015483341cb80aa003c395854b0ee6306411d8931167a072c5fe80490d6e0ff41ed82c10fa6432c96485190a220c8455e8a070062082c14444f58ffa162224cc61b0eb511e622290e688ef1eb48378c2688b749ec2ef85ea86fb0df466b4135873e04d41cd443b887619fa228d4111e3d10ee7cb853887e707dc6158cc30d6e0f2631e872b28590df663a8c89185a468462f4363abe631d2176c8490c2617820a3d2852bb900de1ee803702520bb448b8147096255ea0a3c037122e051a094c2050252482a0a3c2ed040a2ac41ee8147144a04a4abd91551b3218aca4742e98ff6335213dc48f08410936993824c84430784354415ba92a01ea091d0dd0ac22c2c354878b2839034611080ef0f06093201bc2ed006d02ae25883dd088a0cbc70b849301563ea40fc8191003603bc1b5407f85ce3a8a01bc15b09620df401b83dd00fe290c102835f015613dcb96832301a2109ca4784570c564f3c7da874900d2177c94b84e9251e2422068c4b122aa03441b184e5144a569c9bd876881571114091407f87ba01fc0ad803715fa09ec54d84b11eae02fc102835f0792248c3f482e90156478c3f98866815749c43bf80ab24b603bc2a08f0902c109ee1af827b07935b044bd83c7ae6a32da13dc91712461ffc6158211199900de1ee80fd2b7209ec01b42e99846203465b415b85da245c0ad957a845732ec55b8cac82b70bb4174862b02b63ed42ef85ed040a53043b68079045623642d0949f11264bbc7f683ad803e5012115c15b07ba0eb417682e90c563ed4102876d0bbe17b403c822b113223340f584e882b70f741d682ed05d218ac102876d1f6a17b438b807902b611142728491002a186c46c8821088a0f748f2824d165a3f2a174d48f074e056c10283dd078e18bc90582e9144a0cbca7a43c7922e55ea0adc205122e0f1c0ad947b291e3ad4abd43c787ba245c39e8741002a0eb47cd9632875b0814317847124150df61ee82ed06f90e9e13d90de86fb0df463042ed88b60f7410289e682b718ac383876680ff0bb41db815b00fe31841ee837c86bf08141af437d840a25bc4bd8c6318ba0d7e459947a82b70bb41db815b18c625bc4ba8c61132631720adc20527f20f741be8ad702c2527c1af815a86fb38a494a94d486c713ac163915485d3081490593cf08e21394094937b1fce07ac3ad427ba7f223fc07e836282b74a542758f3909c9051e10283dd0ed21f5c7da87430c560054a479094825318bc9e7847101e71d0c3a3801480ff08141ee807f0fa902ae3c188170ab6496a01cc205241500de86f836d291e14bc341868711f617b42ef90ac8047428c3b6400f80462eb401b8bb100722e340078ba512de27d45da4087a7f203ca01bc0370f6e00e625c80230d26008c5d68087170a0ecc01b80bf007202ac51c8e3f006e1c645be8023175a021c5c283b3290204a45c4921908a211545d48b811f9a4622094c0370e32252c51a837716fa008c5d689811752264c4378b8117062e82055cd1b1d662e045c484512901021e0ad8bb50046051c5d6403796fa021c5da8023175a0ba401b87e900462eb44088b91100e2e844068ba9001e2e943bf8087176a0f2c4b78bb110de) (q (ReplayFast.packedGroup 6 0x1fbc036863704120c9c617804904ba050411f81f100661bc43378e771526174c761423fa57a15145388d8327d90826099812d195a549464e86bd0a320174282806d0c6e334466c87ef0ee60ec4673890f0ade2da41048aa11f8e27240718a350de22af42c2867b04be08fa28cc05d19ce243c0968cad01ca0c6c10443db98c2304c103818e86071f5434c42b19f0a30ba104c05d025a15bc656813319a23364282877300da18dc8d14207993a04cc668812d195a38d46178f85189104b60968e53056104b60998c9d0412081c18182b10f520cdc0ab8929124a318461783db0c320c8c0968c7682af055c52b892487b70c0c63087a919b209741038c13076a32741048337026633443b9805d19ce322c2c28717147200746a6854127d908261818c61026633443d48cd90ee60174ab88207182632ec617820913190c0e0998cd10f5233643b9805d2ae20ac445a82071826339c5b487e51c4e394c6249447193a36946178049102a32ecb3d86b707b614342888519254a01b4125863d10061f4c82a8a71063e0c84445858f0f560c0a40ac2b1185e04cc66887a91ca637346458e27288e31241038cd90c8e23042868f97222a4b945638a3117063be463b47e5a7d2502419a88b90eb2192469f924f2866226489a8d77053606344228b930b8600523d4cd8f0563081c609813319a201746738b6919be55246e68e35124a24a46308c490fd20e94487831b185e511c3d48cbb022a12fc81f8c9d00921adc87f80d501ae03848cb806d281618f49608a9b153e2a8c55f8377154238fc4f188270512257c15844bf99ce243c66c88390ee612fa3d4c05d2a9230bc49287e91c6a31246e68c610266334432380c5207e336441c814a8da7019c545414b8ee6052c27e4207a08640dc1038925091618666458c2f18c2336412e805d19ce243c0998cd11892552499d88251aa63272103d037031f249440c81f282670174099903b2a9104ce6d48cd900ba04cc10390b70c32207c6e690371c6a063c6304619985e36a466c8133216e36ec4978dad13123182103c2070a072524492420780ba339c0998cbb121a42dc64e8cad0a0a1b7c35788150efe36ec4978c2f124e36b462487e518260e946308f2104a60454b734133a07636a428190b7000a304c64e8c2f0092017466c9571026632b435e8c4907820394103810b029e276c68295491b9a56146304207a16e001402e82070d524b7caa48dcd0c3104ce85b81f31c6a24946e680050da620547ec87a9163e18c40998d6c88cf119c282455f89621e1c45287e10fbe157c2ad85e105df0bbc9c54aeb8a823632574cd490d0d0cc619892fe95cf21c49e640439cba1dfc40a804295bf146c6f290b89333037c073899895b72bf457d90691a0a22ca47fc7fb032e248a345c8ff11f652442a5887f1a3e210c129868a95b30f746af4ad7846a0d422b1c5631eb12b4663d8977193d2ab606a822494cb23d418f83210f42003453246538a66194ca744a9991f61a02347c3890d1e347a53dc55f0c4e16a24fcc9f51981265602e806c84cb0f04107406d84ca38d44ca8cc704ca01b402d8c25140630fc4fc831d146a0fe4661903718120f04036805b021230946e68d8f18ae3304537c47f17e526560eb8265932a0994084406d82122d44663937116a22bac54c844928be109c53d8c3f021230945018cbf155a01b426c8a6f1fbe3bd440c8cc115860c34138807d18ad2b0e3b98ab987523db2537c8cd125901b6430862d14de30945018cbf187e08ec46f8a9d11c6226441281fd00da13a41f181db16512ab6a2f88610922123c26788990dad2a6653d8c3f184a280c65f8a99155a315c568884b157211b45fb8ac2957304245a88cc7155a4dc454c8ad11aee080cb21886325b6139c17e88d3157227fc6604ad182122d446638a7b26e22a645018ab115ae2b4424782a11eed2b5e0848b51198e4dc454c8899112612440fe8cc109ce0bf455c4ad1940629ec54c810916a2331c9b88ab10dae0bf455c8ac39b1e330255cca7b187e30945568c5707520c6c084890f153229bc5018cbf0476297c3b9825d0502282455f90871542445465186330a1a37d236bc8df0c5218b436b8014956301e4187829b0bd65582556cb51198e04241659370953b206486a42cb87b22c8424682cb17ad2a665a88aea94f72d4466381091c6a4dc2537cc25140632fc4048e531925297e084940b16a2407219bd23f066e3c7a4cac99502111b1e4b986c693c314044f042278f0a1dfc1134a5b96d64eba132cc81122e0992501c05d0212280c640891714b609946634a5b80ba042450193708953128c4b3861b095250ac0f481e524d5280e02e8925103e2fbc57549e18ac657ea3ecd53706790d6e197835a8733268c69b84932e52184c30b839884c71a4c50182628cf70ed45f941a1a1b221143ec926482a3053c0a8867b012b068404a433793c22c7a09ac3370269182e07b812f24d1169e29985a70b56182c97790a127dd295e2f49199003918663c0818310822404afd87370c6218643544a55857a2122528c32f054635b2113c7831eaa089a525c3312a2d2896048868086eb1e1c51240fd81fa0dd4a578106944b229c424406b820e01aa161c075271e0b0c5b345f38bf617cc2c74a17aaea54a250ac0ff09925c9c03d4a0591f6519c08349e79646) (ReplayFast.packedGroup 6 0x1146e6810084eb003c0f081830cb603743c0914083c336a4007c1e11c6a122c02e810912e625c406e893d0cb615bca9a8c7b168a320c60e8c010596363c28d880900921414642891f12a6242c3b98e77159a4e9442a8a731c4e354495e8c4f001e2a220f0c05d021225cc4b880dd127a196c2b78381060614144cb89950c6e078409e8275206e31ec6418c1d190a1dcc11d890b1afe2af44e4831b208e106a13ad037186d078632d893d00ba042406e897107020c0c28289950de618dc4cb89730ade35640f08b39187230dc620971517f6305c28d86bd009239dc9d28dcd10aa29cca6b8d5112d22a120f0c05d0212037449e897107020c0c32d8505132a18dc6ac890b0de625cc2b781e1192a58ec6058c2701ca01241e0955923d22a3454b805b1316278c985814f1dc6042c02282750d521a9c93f92df0e8622648e8801483c3196c28289950c6e1dcc1c68c0318f6307c1e0823b03c238ec54741e18a0a07821c6c7730cb614144ca86370a360e346008bf90476445455e89c903c30c6418e831b03c2016a1c6c51b0ee6196c28289950c6e039498e86bd075e3074566805b06320c6c0f0c1e129ad0e066228021181e326466684b31db6039435e823b078223dc841918e86070c0c74f4333967e4e8a181c05d021225c406e893d0cca0f8c1ec8d8f188a303c64c8ccd18ba3e1425942f58f161e24077935e85bf02cc1c342cb98021af463d427591f65362139c1bf0edd09a60fd812502c9092e00a86290e864f3a103c355144e28bc4e48deb0f2619d2080d03b00ba1e040c1840d13c2194206ed0b71ca6081c02d893d0cb601742b781092dba092c23389950c6e40fc11f831d086225c42599333020200846078ccd0ee60372125c05d021254d449e805d2dba081c02d8109047e25c4b3484b303ee196c0bf8a3500ba04241e08cef0d6647a462e89951b5a2074282423f80ba4ed2103ce53040d0866906841f08460a6c85e420984e609d417a82f71cc907861ec848d05960e741cd844903c2027c5c98270840f40fc02e8109040e3734a9a4207927a196c103805d276a1b7c4ca86370ade0424b8f954312e20822107c05d07f1082618d8cd50042303c6668c2b04761dcc71d922a840f017472996dc81d305bc07481778f5a27420a0cf2d1e561d5c43d4133927a1b7208ccc451dee0f0461540178a0a1dfc36f8016811f02d40ce8176802f005c2cb4071a6560f64a09807d1642186c9c0406da826128c71984a8800b01b43b18005005e01c49fe8c44800b046402d806d005e04cc02e810900e200143c8887914061d8c0808c99166e07dc1de8b6108520c74239893919522cec0a0863701ca1af45138a2f23ce372c5358deb2ae60ffc339817302ea1b1410c850f12c21eac00682df0d32222c3be400580da1d8c036811900b610a418e802f026600140388ccd03ee32641de808f19522cec5168d41041e30aa0a0cca9167618dc71d411996a200ba036c02f16a200bc09981d700b6001463d8c0100da21e47a18eb519063d2463e8427186e039418e85e5183a0d4c6ed820e80db4ff40028c7b186e30045778f3b011e21ac48f8c7d19064c7460e400580ba0424038848b000a410c01089291e960e941f1838d028208240368a5f040e2d146278c1d186e31fc18d823b0c7a1cac5778b51084e016c7f48f0d144e372c68289c912c2349c44488870232045c181420992520f8c24580710e121c5475a894b1e762d4c10087690ede1cf4189420780e21d8c010414192520f8c02e807100422314084413380ba04240178071207e249449488230266122c1f1904300422314038805d0212141c0a08929074a08ec3b18c4f190a097418d8f4f15960ddc7658aee828301740848979183904ce017812d1b9a389c494903f15ee01740848b51011e0fc2096c1d712524ff41f2402f8282394c0968cad00ba00bc0a0846700da18dc66f856f02663344aa4903f1c6a55c466c8c2f288e3124104877304ba0e0418d8aa10fd500be0a0812d0266334402e8ce7197600bc28286df103a016caa48dbb125a24bc6d69447074a304c63088bb1c3233ba017c1f300ba32ec66f813319a230bcb6e8ed318920c04609802f040e08266e68c60840f0f0408a831b097d00be096814100ba5b746248cad0602304c0728c2f026633440368cbb2b3a337c76986b319ce092c48683c1005e150402881f3103a36b49bb84ff003e496a0f8c187083d058e28e86f11d9105060a09043025a32b402e816300da18dc0998fe31c4e05020b1c13319a2327402e812d185e20240b194470dbe016c624831d0a0a32b4a92856f19ce1e1c0f88c8b2b6e0eec2148b8323fe28b45228d4107fe25e4849828b19be212c13441f19b9a05020b1c12d0a0a0ccc096850502820cb40b18d930f0e13020b1c05d00a605041ea832d025a141436f8e350f0e1304135839b2dfe058a0a0cc2f03e23184099812d195a549464e8cd11012081c0a08c8b03e620644ff82530266334411d83a9063601746738585146a28e455f8e3f21260a0442582fd1539050681b8140840f081c0a041f182823184099812d195a549402e856f19a2339c66c850500da18dc61781f1040f122c62441f184ba1dcc48783a9133e12ea0a0cc61026604b46569525193a334402e8c130d7a081c6458a3307620f6c66c85050ee6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12fc64984ff15fa033c6368f611eee21045b580a5083e0cf467987be897f18bc41088d88977133c661849d0042331c4ca8cc510263c14a448466893b32fc24d84cf1986008466382eb132a33141468c3f184a127457e80cf18da119c4b5968f1d19127624d8021198e12ec2678cc305d62654662821112de33249498e8d19620c3435c849d09cd126e0108cc7099e330c175828d187e126c317862d1926517c63680cf15fa12fc27fc4bb132a3314491896f0d6a33249498cb0897f133c661849b0c5e324c4ca85071989126e21384cf1986126c4258069097e32fc8d389a4897f30940108cc709760bac4ca8cc5051a30fc403823b12de33249498cb123ee2bf449186b90ede12761028c088937133c6618021198e0bac4ca8cc511be0c34746846689132fbc65f402185d6133c661802109361274244876111aa139a24ec49b099e127466144a38422201c11d8ebc8937133c6618d0b0e3a18b443a88df09ba1dba010c0211a161c7431688750ed6137446f40218042122469088d51ef9122631693c708c2235cb30402180422554a728d20814b0a8414d8489002a16dc2e080a485d72654662828d187e128c4ca8cc51796332424d82eb097e133c7678cc2899f2f2c27f8cc8897f2f2c664846d132a331425f8edf18ae15bc685862d099d15be27f8cc31a3a328c1468c3f06362654662862f1926217c35d93c712aa1fa4377892315fa2bec55f8ddd1a0a15bc6608bf3184915be4ca8cc50d76204c65f8c250476430a284c48f211d12fe4ca8cc50c52133a175c2eb1eca332425f8995198a142446b88d5278e126a267c975198512fe2678995198a12fc661856f12f6331a2b7c94f296a2532284ccc309ff26544ba8cc4897f1424175937b1992133c4ca8cc512de331c24ec02112a1126e4b78cc688cf25bc664428d932a331425f896f199227e427f8cc3132a331425f896f1992225427f8cc3132a331425f896f19920a3462b84bb0b0a127424d855f26f6167c2b78a3d160e119c284c4d70ed9119e4ca8cc5097e25bc664849b26f613fc661849d0abe0a3425d850911be248c233876528f2328a2cfc4ff1986265466284bf12de3324146859f18ad165e4d789228b0b13fc6618995198a12fc4b78cc9051a315c25d896b1d1a4a4c393830d196214242cb8c090d72248c57d8d05131616142cfc25d1849165e1ee8205298916166588c57132a331405f8c091f863e347e0456f932a331405f846d0926406c636455f8c5218b400a948f1b16126c18694ca8a67125c74c452f8ff6224c660451990aa1622284c7e909fe330c4ca8cc51b6e324c283c811184913fe25f899512f63312260c10317ad12fe7cd8cc6874f08140ed8ee1291e0e9c02944bb89522654662897b12de2dfc6618cc9051a315c1db8c24895330fc4ca8cc509470f0c61241418282332223ad493006d11ce26e84df06e1119e4ca8cc50d761afc649803718110cee19d94528877227c98b4101a19e14cc91d810128221a1a080c8170efe275c08088170efe275c299923b1baa10ec62693d908e6119c33c8107268606f44a788a52af636b40f944738a66269446380fb29a5119e5db90b72af6205c2af443b8a66041c1238dd48837041c33f86810a5e03d403d43f9820e28920e5c97d189d055e2338005083611d462d8473127a37447298c5107f231644b8953918321fc421d8e3518662e1c62b815718aa57240e5415782ae0cda239c48b18c211cc81d8c5c891724f40024475800a363c62e847392e2119e02e8c6281af0c8408780d721fd10ee81b841b989e001402e897318c50fe662983f1801e00121f2caad06b10f6e84296e88777251c88084b11ea10ec66ca880e875f098423a8384871b0f140728a8f26960d6418f8723087a154a1c0c77f0f2a224c2cf4303879a427a165c20507a6111424684e484eb158440d8eb9178e4bc409786a883c31b1c002417fa8221c6c6bb91b482970c3c7d041198c5e56c49bd8f930eda0c3c0fe8f790029040607d8ff881bb2084299862f29a501161e8862d0c523b7c74c402190ee37ba00bc05d021254d4022805d02121b1c6428b45002e22d481d8e53190624a48238c1d18f6265c1d2804901ba040449483a504761dcc8218e5320760174084890b12620d045c38021132a016c0bf831d172e28245658a27050a371ca468a6b1392095c3aa84c4820301243b9890b168a191c324810718fe2654395854b0d6e0ff47ad8803172e2a7c55e805b0546353434540dd9ca631ec60e9047009224a41d2903b19061dcc45a805d0212242c23680dd0c66191c324810718fe265439583fd20aa2e5c43f8e6500b5037606e8e5318f63074823804912520e9481d8c8304761dcc45a805d0212242c1a088570042016c0bf84810906282456582891b8e219a06ece53183a24a41d2903b19060d045078ac714622e5c010805a808b017408486c7190a242c00b8931189e307432b903b1ca6320c4cb8773158625045fb821312b618cc0a54021866a3f6c01090431df210ec38b871b28224b946bb829b0d0644b4212842309420b1444c850880431c1495291970c9222e49cc401780ba0424baa800f802e003c02e81091c6a40eca9a401783c2196c06e800f002e265402e810912e209d440f8c452a6a00846078c992666039435e81191a122a344c5930b2cd2) (ReplayFast.packedGroup 6 0x39946b68fdb01862a62038c0111cca01c4065813b9fb6030c21240cb81960044732810711fa0cf442484fb0cfd032e03880111696032403d80cb059a2d4c6bb841d08420cbc180912c819739947bb884324ea5164a2f88fd0f1a030c7384071819601c4064c5ed0bbe2112038c01101962d2c732810700e23fc4a2f841d1eee0cf46bb80c88197004473281070d0101c60088e65020e01ec038840d28360c5c064cbab0d0501c6008807b2a12399403688fd0f1a1e1c3c0948300ba04e2008c397019201b40088417082a3f6c0388107031a030c0c081e30ade07cc6bb88450196171c59785df0d09032e53c861312c90326008841500e235b43c387711fb60634010810717ce060406480c3082e102c236806d02ae3fc428484932b52502caa180cb028204ec7298d77249a2ac442293310d0904ee084802f276a04ec2fb4141966a29b209dc31b0c7a23e44b88a3d1dfe07da065cff128160424010846d10fe050444b8d790b3617dc9da89610c7a2712038c011082a3f6c20b91330f1e19240c98077087201c47f8850901964b4c45381832d4d032e89980710c9200440c984150a1206d40d7878f1fb6105c6b982ed0c121d9a038c011082e44cc32484151fb61e3c0f1806d0ade178402e8a78802301c400891330f1e0a8c90680d3019617ac93d849d27be3edc2ed947d29fe0052065c0710022483406982a30f1e032c224945f09a22d6c2f3947d0ed5032e008920d169e032c23581af1e5201c406982a30f1e007c036805d14f2171c2f0891b0ade4b4c3b387372d4e040418940d3854601a422d4011872e04ec7ed84130f1a034c0088849108e4b4c0f94011805e04ec06980cb0b82004408489730a5d004625384a5002104ee1cb805d01a601b4083840d0f0e1d4c0658139805e041c00b93b51746394c09d91910c29034e09c80d3099a24a209cc5091fb61e342e08413109205043078ba681a701b40ab849300e23fc42488509020e032c19e840d08461dc43c3829b107e20ec0ac80d3206e114409c4159a816008423680f52bba03c403d81590c1a5044aa741599af205649da8217125617da0acce530c461672065c32f1fb6032c22295a9241a0242065c071019601b41fa88fb020e29449069275089e0564a3e856f03ba102422d927b0bb61d9a204cd7703e50fd61978fdb00da44cc987844b1a7a034c0f385070ade174c14d840907e9174e99a8845285249d22b7cd9f1661141e41f933524ea177c2ee868480e301b425886490eb244cc28384b500e20bc499a92750b7a5032283c6490a125a5c2e1870d28661bb4a2f829b0282108c47e970880e31924899806d0e0a1bac2e2813b174501b6283856f00da01c40f94507872e141a09dc10702750cee3c7833a8adf15bc002459f820e161619a8d2e8adf04244b98dcd127a389c297cc37031f063c00b4507891600bc02e8109001e25cc6e68c7c899f3e7403d44bb80b631d2256cdf7045912a6196839f265249a224ec78f265d0b7e05b82de893713243d795b289331e143bf8f5507a649a2244c7830959119e3e3869688c30c843a7445d8c562aca225c32f17cd106e222832f07e90f0e0ec84e687370f44196839a871b3d8404f81e50366006a010c995198a00846408981132a33140108c81198625f44bb8cc715763322175c6c11b6508b6083822d08350a36083822d07f1008601084cf1985043e1eb83350fb90086010810f051a1274663428d918e232443a8d211a161c7c10184e70ed6050617c811983d6186c00a410f932a33140108c250a5e043c377844b198e0bac649862f051a30fc08c8afd1bba0ddc0678c6d071a0504a08830f088e238c4108ab0871b112c6638995198a0bac649862f1c6e119a0a0cca3132a331461283c30c5e302402890111cfe1afc33b88f70a1a2a3c2d5823b104232fa08cc44b198e2654662828d187e0bac6498c25078618bc4b789231992046471b8ca30d7e3022087c44b198e2654662828d187e0bac6498c25078618bc7da8c0908c2043c4b7892319921afc08c8ca2821f1174660846105d6324c3178fb50896331c6128021051a30fc57e80cf18da05040878119241646740fe8498821f30241468c3f2022043a0a0c44b198e2654662896f0281043e4ca8cc519461afc5828e5915f6262c5818d4d15fa0ddc1468c3f0786008443f80bf16aa32c47ab8af3156e01bc37d86fd021e24d41c6445d8896331c4ca8cc508ba0082230c44b198e30940108995198a1fec660845d9136119a225c995198a0a3461f82eb192630941e1862f08ba25547da8427089630245058c6d19460c7435f915306ee2bf4108848888bb2654662828d187e0bac6498c25078618bc01086ef0e3237bc651845d061e238c3f48821103632fc660846112461afc3588c0919620814a3d849b09cd11863b9828d187e08ec4ca8cc50786008443f80bf15fa2c0c4778d4d1cfe13f46048e1d18ad0bae1468c3f132a33141758cbf100a127466384bb19821dcc2548c250476118438c8ca31afe355c1c9446185d612ec4ca857510561274663895508c218b447184dd237d13fe0f584b689530a3425444bb9126008224ec995198a119c44a802089370be407942eb804226546628bef112a119c6634021851a30fc4ca8cc505d6133c6618021198e126c24e8c2510ba1e0425d8cc10ff6)) (q (ReplayFast.packedGroup 6 0xa6c78c959f1145017600284b1020a01749fb945f0b7a35cc38389b680bb00142588105067a01742e1883d084a14249fb405d8962041402e86ed0dd23c6415189bf00d2483202ec4b1020a0cf402e891b2b3e26da02ec29b2406108c17c82cd108e23ec08c86ec80335acc30d878d05362474166842124e60be400c405b83162264abd402f9aee236200bc9370d9d004635f866f0ce2038c461400f800a32e48e58ecc800b005c71a805b00220014007820f1951004600b8011206e01c40178575170d0046008805b9b1e01b2008c017018600bc008805b00ba00146e681092cd2055c4b883f2818701c4017857505b601b2038cda900db01b4282802f0aea005c2819037170d01b603883f1002e0174084806d194e3734a9c80c280db0174084801707e200bc2ba890b018604b4654903b206e265c036412d841e0012036c3f1180a004402d80051876033c5048431063a0174084890b002e008401784b9027232a481d899b194a308451195b500920f045618a27050a2c640ab89c904ae214c1d8806c8187001402e8109002e00bc2ba801100b624a481b89251b9a030c1d288c102ae3c8438b8a570a5a2c7c23f859502160e1c4b88a35019e3112038c021005e15d400b801100b601740848071187a310c4ce90370e5637345fd81570d6e11fca1685fe80e301740848005004200bc2ba80170022016c0678a9b00e218f4395812d206e373460686b7095d04b6017805d0212004402d8005019e28d418e8575002e40dc6e6892902ae0e9423f90810bfd01c6008805b000a033c51a805d0212005c81b8dcd180e055c23f83ab20b900be038802f07e2323a017c05d00e204b400b8dad104a122c017412d80e2005c729802f206e04b2017c02f001e356a038c07100ba40fc85b813a80e3005c0388c91115a042400b801100b600146e68e35206e055c7908c39180611fc0678a35183e19ec4b88c971b1e3262038c0170022016c038805d000a373481b8e350212055c4948c031e4230e423f83a5019e28d492f4071a07e005c344892907c60144038805d0277005c729892907b200441ef815707c6016c0848005025a08fc99984b312e210c45618ccc8273004402d8917127624e401084b111d904462588020803b23f417a40178022016c02e8005127a003c0f081f318fa363c81d8e53002e32146418c1d18f624a461b8773074a0f841ea81571fd20c8c5f9920914720cdc6a6871727da150400e40d384ce03ca061c6470d0248fc182833680e3208c2d3406d944245e2008c011000a003c036805d021240ec9d5406d800a003c008805d02121b7c03680c3194e01c49d540c58a1245ca038c787112620647ef87df00e21f82061c005001e004402e81092eaa00140078b5100ba04240088661194a30843f8806d2cb62d340ab890f1c6a394c61d90372b6a323c18d83a91586301421f843d0092358c3519323140e04446c187c5263101c617789c11091010e1778907084100460088043020e027c3248f610366006c0ec80d3071a1da2021c071002201b489980c500860cf43a9840d0186061c3c3883b1b3e107409d89c32822111ca848138827744cc02180c501862a642064043818a00447ed878d083204ec42384fb00862d2c8954043818a3f6c20c878d0276211c27d832f00861a0a09dc0c51fb6103c20c801102762d2c2f68b531aee01ec163814103e6465c1e18190828300440628fdb083204ec5a5832f16a635dc0a0413b8cfe14a4296813b16a635dc3408fdb065e05061809320827701c4062807502fa22641cb887c818b01c400881e3018a20d421082cd00d219fc294807b037a1a02062c01100e2078c7ed813b018a1a0c294815500f50316008807103c604ec7ed832f008703549908fdb018a01c443f820d0042270c02e940b00da3d2c0849037000a0cbc0218a271b964d6c0c789fa80870cbc036815700865bb4021805d021240dc002832f00da055c9868fd6808740dc002832f063201b40ab8c37002e010c60e8c83075239ea09dc01100e2078c03b8e8f037a06fc0db84210542384c292813b002a16fc0ef89248277186c3078766818b01c4008806d0c8e44cc062813b0302078a09dc6471c2601d403b85250a5a13e4b07801c818b0314323913300e2004409d807b211a05040c981e3867a2c5c2064193827601ec2949411247d05060618fdb0f1a16ecaf2413b818a191c89980110536050433f8f1f0276055647e833d09f624720a0c0110c8e03140a0806d0326480c47e833d123a2c9c28086a90ca2055449441938022191c0628141088e114c226913300e201b42078fdb17ce0c240c38d9f0271050614d841d084223f419e891d1a26140411040c58c8e44cc0388011106220d441993eb1ada103421081411aee3fe40c987d90ab203120c9c5250189050603a8b4b0439032e2f68aa480e301c4065833d11fa0044732829b020e05040c1c84119e616ec709807a8283050403880111cca0a6c08394b082830e5c03888370282032c197806d03e623f472a80fb1745050603880cb067a0cbc0088e650536041c7f89411124a40dc33f868126422eac67988d30c01032e0088e6500e20a6c0838fdb1ada2f9c065841f03060fe433f822d25ca270c79481412981060e038829b2821056631e97530d29050626d8928819701c414d94110022) (ReplayFast.packedGroup 6 0x1d42f04653901244ea328c77f1026279a327c5970b3a01ea17bc30d05ee237a326c8131e09192e02483b5050d19262de81fd0ed118ae31485b50ed50c2e2d3876885770aec18592c48c47590c00a4619830e07b230ac62f159d16fe18d822f040a48fca18941101aa5ce41aa846d144e34145f942f3879659cc72b4191867a00546a182f3032113c62788b110b7e279a212c7830a5a1ee20c8c18d0849006e0c8801b01dd048e40d81228c1f16fc2bd80148c1b0e941e09061032518261e081928c0f176cade80208c031e2c8ab45ff8366087610e820c8bef05cc0b7c16f1321144e2a68515156910265418aa123720ca441643d3901630ac4088c98803b0f4c00e435d81860d7206ec0dd16922694329435d836610241ae8c3688772bec3bc898b1b062412204c0c303ae10221bdc37b087500763bf801c85c71e2c135851284c704448a84201840216743b340078f9a0b8c1318007115117b62be85da828334d4b6b406591e6050202fc05f00c90ab647a82ac83071e340c1400b8fe2002a1c0c813070102be2a580ae8bd718dcaac4123a19a048a281c6b30a0501c624e807089331e0c24c446b8e8611aa2f3c07526111796361875a8bc31b0c392401b8d86006a0c8c6c30321171e36185c680431bac01045db8dca00822eac6e7004106260c48020831b0634010416d82da00822e9c70d0041174638880208b8b1b6c0104185830a00820c5c18b0041170e37180208b7316e401045bf8ea200822dec741004116d639e80208b4f1cec010459d8e1600822cdc7090041165e38380208b2b1c14010457d8b8600822bdc74d0041158e2da80208a931714010453b8b7a0082297cf19004114a632780208a4b192401044f18f12007c2b3925a828323d40a04027804e13c2032c5d500c90026379800887fb24441fe45218af615f20c1c64b030513ce4898e048017002c279438190ba0e02283c3b711fd14164049256815f1ad4057422b8456077a02cc81b00b1140e31d8b1a8a0323a447744fb87ae2bd227bc71d297d136e1f18fe48607204418142eb879a0baa1d7c913075d13460138998899b244c4c644c390221522000c001130512d64858dc68967204434f44b18f0e1a82014c029126900ae01588c2895f03cca954499a7f21262087cedf021d0e9e1ee83a6894f1e342b144a5903629ea1f6c78907d9127e487935288f30cbc23c448b866a127a235c6471d01116e360875e88a70f4475b440580d21012227c8170e1d10e644e8f0683631e1c0d84423902e54fa210c0790f2d10663c38ee6882f226c98b441595a20762209c8690c0d103e80188ec88171e143d843a987520c02204d60703650fd639f81f287e75b040ef43f1a3c6063a1f5d60911d90fa691881de87c7401447643e189f24f721efce3904190f6e374802087b31bb401043bb91fa1e2c1368789025e0e8a002c00507750f5600283da878700144d943b3800a4ba21d8c00513690e66002839886c700141b14055800a01521d5c0052c6d0ea60028520871b00148c64387800a3cf21bec00512d90d960028364866f00146ec4333800a130a189c00521510c26002965c860b0014af64301800a55a217cc0052a090bd6002957a85e30014aaa42ed800a500216dc0052aa5099e0029510847f0014889422d800a540a110c00527ed0876002916e842f0014731420f800a0faa106c005185907de0028b6483e7001464441f1800a0fa20f1c00518bd07860028cdc83bf001467141d9800a326a0e5c005197106de0028caa836700146234193800a30420c7c00519ad055e0028cce82ab0014415413b800a33a205dd0230c7a02ec87c89ed14c21b2a096c10701220fe42e8868282330ccc3ef41058f5a2762061c00501862254258802129723c8ca818b331576006408280a71c6604ec08c8c8918ca320c6278c7f06461dcc3f6863d154228d45658afd15f230746e2825d0d1d04660028895018652e47918b33157604140538e3302760064a8184b1004204b40aa8c7719763184668863d076604620aac97d025b001444a80c329723c8c5998abb020a029c719813b0032540c258812d004104ee0028154820b029c0028105112a2ccca5c956f027605567cc8cd682831dd43bb88b6827712c43c389a303d64dec1bd82f126263b9c28085e0820b001459988951e4652e4a8180c3096200843e1927d25522aec00c8105025b32e4667863d0ee60df2082cb3324fa4aa455d810518d631da082c89516662aec791946b112a030ca5c8b3308da2aec79184b1004218f400280192a060414191812d19061dcc5508a3515f204e65f98c1c825b00641d9897d19a204663b98731185d042635a854b0b2d04160e58c60818722546968fb31ec902963a78a2080bb0cf40f84019800a0064010893328160174671889511ce367c4c09295191501c642180a51081017600c805d00e2259ca054071800a006427b940b092655a202ec01909ee3d9ca05405b9122193457240198962041400c818b00ba0cf40c682a30f1e016c4248dd3093a34642e185092cee12d202dc0050962041402d801880bb12c4082801903160174002878d096255ec4c3806d91320c5a02ec0050962041400c81850daa14ec6bb957a803312c4082805d00da37ec2e2801880db017432a85c52b3e1baa02ec4b1020a0cf402e8423241a))) (q (q (ReplayFast.packedGroup 6 0x7243eb917e83bb31746228cd50636409a0ebc1ab0e0106e631b8fa28007075c0014141822e4b02049c9151d99023e2ee85c680cb377404790f11359000e9fe80650006044422a83fb1e7621943c0814112962dcc45582bf0591000e03284ab00ca04440dc8003036e18dc0ab81f303ee4ff41ae81e307860c6c0618e5116a2078409d818f061212ec39483af0ee627244e5846f08522af45138a4506a63c341ff90a501be44344378a1312bd000e03284ab00ca04440dc80030186024c3a28df91e464dd4578856f25e2077427b8aef003e1da42e38def00d2573a049c3f5110a1ac4a54400387d64ff40329021017e04444ab81b9018604ec4918afd160635345a88f210e52000c6fc8f230ade21fc1148aa10c6618dc0498ca515d6329a114c2290ee6166c66a40038276248c57e8abf00062bec4c58d05017e435c39c8afb13162bf405f8aa1131e166c62c8ccb2b5636bc56d459b8ee652ea1f5ce5100c90eae61a879e8453320c4c08ccc8383224c98b4105820a046a02dc60500b5023e31b8ddd011d058e31d86391606353457e8abf0aa600cc53387db1afe002a047ca830ce2023c8dc414190ca252c1fd81c10f02210c42082bf1aba01ea032c1b9075601940a081f311da06dc42f81631326055c0d9875b05e2063c3b084bb0dd60fac2cd863704510fae4c981b309761bac0c781cb0c6a08a6570820c828301941d581b9017e217c4c981630282334c6468caf189608a435884630ec232f466d8c790b3618dc389422982820eac0b18cd3081e264c62583eb191a248c57e83770ec2591c63c41418756058c4c9885f017e01940dc87630ebe1aec114876112ee320c6428c65186e40841fa87730fda0c7460e823b0b3618dc0a08ee48b37166c29485a70cf2255220ac8af007d08a61d58229103610523afc3ab0ec6058c4c980bf0ebe48843758977190632146328c3720421fb43b98dc5063a2bf4843823b18391d8e0dc897718f9058e42f816288c71ac435d8cbd04ea327a1eac6370dea566a032c3ab00ca217c1ea81639296058c2cd43d5932606cc0f981570eb6488425d83d5041904e62de8c6880cb0be41d581b900ca264c3af846302c604e46468caf19b6312c6698637244231e4389c93b15c230c20b1c99310be48843c083fb12961c4c79d81631bdd0b2642385c705924aca09cc3ab00ca1d7c231893713260f0c17c81b912ee31f46418c4f190a30dc31b877306362a8451a92211fd204e23afc3ab0eb7217c449878710861c4e4fb871315dd118e2cd85a708c6467496f86a481031aec04040658756217c4c9806524421e041fd894b1e7637bc2cd82bf02c70b2450c88472566171a032c3ab13260f0c0dc876100ca32346578cd3197a31e4625840f0d62248c57e83772c8d01961d589930ec23c847f483c305f206e44bb89630dd62d1463e8c8318fe0fd46278c3700ca5c643ad40658756217c449878710860a2c3af806512461fa440288d90c5e1052032c63515fa2bec6ee837714862a84682898b02c6429c1ff8aff085a01923b0d22107551d7e2cd89f68eb706e44bb896318fa320c63f83f5189e3214191863513261fb455083c324451d660c585bd0ba917ee49b872f0bf61b22352c5290b4e1a923abc5d70bb23b223aac52919f91d363938bda8e972afc6ee8aa12d7635fa3a4c4d10e02434a390cb9300291c662de80148dd724e443644ad8c6e14748b8446585460172231c5a70b360e5e29485da8373118c1cb94811e761bac08887192ca611940de81b90e421da42568a990e921d2c00f829f0b8e367c4244721a9020e5c23186eb0186594c23281b90e323cec39046eb94160eaa044c69301122b8c3754461863e118239ccc73196e335462e874d127636bc83488b28c2318442e343af9736353c1d7445d88ba1ce23a9c169013d180635286a70ace1804a0e47518a7600840c6c18d03162262394c93b10d9151e2a387291f111d36afa8c728e833a841ba473f9fb634f41b7473d8b72024239dc20503b51cde24682051aca46ec0ed830f26d65a0a2a8c0391e36359209ac26b0269082e0fb869300aa082c6d891630fa21ff42a8473183c6255c17c84bb06c64ec2392c625155d06be314801f067a3bd46b982a3035e112430992070ed51c7e00f8ef51ae601dc2e3471d8f021e3c98d427380f609cc1b547158b2e193ca47830f10c60b7427547118a76211a387c07119fd1c3622286b725b2142400a818b1dd906360c287091dea0632385c6ef247d1c262a4878d10811c1e42b823d0f3d1c16a4f86d68d871adc29d94050042176c0f286c28b8b0a6c48e85090b8a586a376c57d0a111bae7b182610ef21d3a130cf630f961f2413089208dd33d8c49087ce8dcf127496c92f10db51a862be85e724f61a82372d2d90f0e1274420857d0a9214ec28480150dc7517c02e46b78f0e229c35b46df8b2a17b236ec841062e14ec03d46db81e636aa36acc4b12de3122363c6f30c551b1607d8d768d87005414f84188d7b3dd44d246b78afa2102359c77f16451a86327852f0d3f15f42da85da8d2b111c22491428d1f0614010440b8b2a149487e4291812244a4205829122851a2e3a78a88873b570c1ce40d38d520e8c35580d325e10e76b80839c8cf341ac1c894c90ed1199600a889f2261198639592828caf2004440465580f2) (ReplayFast.packedGroup 6 0x226202fd135025d0026061805f036e06cc0bd800902460ccc13282f90786078c18d838302ae048c13281e306360be40ec820d047609fc10388f30cbe420c83e4207840e055a13fc0030719081e001812303b20c6c106823b04fe202402981df040a081c37786f30615081e00187750eee077c18d842b0476081c8498abd158a2b1c6828deb146219d48fa8b9701aa109c25d815f2c86042c0939325002a094c0d8420780322154268820687070834001812303b206cc0ab81df070618cc47986371452169c218860109750e0e404842b04764b4413f87770eea0e0a13fc019231641f2132c00300a64604110400980be06cc0ab817b001209941e18003036e072c35781d90c6a0b6c47681df04fe25cc1fa427f8006083411d88930f0e078c18d862f103606dc0ef81f7007251ec3ad8db71fbe23643778727061a17844258069036a09fc15c84bb241a4a6215cc431172e11fc51582ac84ff00644e48abd144e518c3d142658006017c0db81cb00121abc0ec881b057205ea004c05f036e072c16d81b302ae05ec004833304ca0f0c0f1831b041a000c19981d9036e18d40ab81df10124b4413f87770eea10ac1c1c4d110aa0e0c10d442b8476215c21e8f1684ff000c00c81d902ae20240db863503be141451489450bb90996001801903b2224c0e5863505b623b40ef81f7041a08ec40482c104fe03543398adf151a2a4c54b884b10ae21544c58a5d1a8228c413292a71afe4b0c379872b11ea1ddc36586c906ae43e436842c18006088213fc053112618d410283d7294a05740858125002a06643378a8d1526262c6a092c12172212c13241998dde1b1a004c05f0366055c0bd853d0786083400181e303960b6c47681b703be07dc004897303e50026001823b063618bc40d8575112604f401c947b0eb636dc7ef86ef0e4e10ac17e85e103320b043bb8775104e00343d689a9150227ac026800914122a6c13f8e4b1eb5002631a8ddd1506033c10d80091d7d0b0600c863529364da456642b991261e1c9d98ff30962156c11080f71e6d017e06180030efa000c0bd805f0d760ae40918c9d12de327a15cc00300be1ac41f9896f1979017e36a8cb3017e05ec02f812308ee248c57e82b90ebe1b54659817b00be048c23b892315fa02fc15c83771bba2afc4b78411193e30c411d90931afe430c4a291f48573000c00c83771bba2afc6688c9d2a4a39f40018c2f288e463c8498d7f21864b0c8fa85d90572134202fc05f0ebe0b0402f86d5196625bc2078cbd082230c44918f7104762bf449f894323ed0b0602f86d502f61d7c00180190c5e206c2ba8cb3112602fc110896f11b200e4a3d875b16da103c65e8c31109635dc377872712462adc251819915fa2bec06f8775019e262c160453d8006224c3c38ff30ab603dc02c822080bf000c00c86d5196602fc0bd813d19ce32ec668959d0a7a318418d856b193a549440280811ee22bf45818abf1bba0ddc8f78aa114ee19cc3ba80e701be017c268823d23ea0ae43d2456b80061b546598ce70a7a3184449817b027a15d440d862f0006006418d8cd116d202fc1f48c2f288e248c57e8b0306ee2a8471f8e4d104e26a4026828905fa238229ec00319a22da445a83e9185e511c4918afd15f62afc6ee8377131614f464e92d11afe42e407390c70eae0ae442d453d91261e1c29e8a4f1fe5099635b87090ad603dc75d82648a7b224c3c3881b1fe627fc2ad826b01ee09962978d2e84a3169c29486a68247387c40d8123113e29620bdc0c302f609940ab81b3036e064c20081d904a2078c7c2820c84a3000c20081d90366055c0ef8251041a12ec1e0931d063a10c44798a28856300648d1426580061df4001876102f61b5413282b10a7a25bc60a453d880225bc6188c631f0a327a158c0030802318460982b119390b262d3875484cb000c0bd827506ca1b543be8275059211dc4918afd04a2000c1328c6f019e3342132cabf04ca033c9cb8c1b17fe319c280931c84a3224c3c38585062e4bc4128826b067509960018c13193a0994617417b800605ec1e1853d03be055c0d981b7032623b40e581e31a6207cc394820c8f1311242e2472980060c6c0ef823b1f0a1ca40ec86f30eb51df6657876392de32b23b0ccd10ebf25bc669475b91261e1c40d862f1b6e3f7c5d7830d00f6193c10194e50c561c620bdc0030442000c16d823f0a7a077c0ab81b3036e064c0e580e50c6a08341e092d10f0e224c0ec84391fe6206c3178edf0a82156c4ff93b311b209ac2588d77008205ec0fe81ed0e4e3cfc2de45ab83161924901864e8a7b000c29e8ec512de279229ec05111261e1c40d862f1fe63f7c2ad853d0b551b5600186d48e7325bc625401980060062394cde1151d0b7e18e8afd15f60ddc6828f0d06aa10bc16f80eb139a209c81c47138c523b7a375c6bf01ca1e6233cc509002a07f4272460587ae04a22f6c47d08f620bc43396950f55179e0ba817300a9056649b81588bbb055c0db83332bb10566395815889d307f424b84e88b8b1424273459b830a586a0ffc3dd03fe03e40b3421f95b2437c10f902a8adf14b40b644f7878a46ba237cedf073911563c085c50afa179a214cedf0fb90fae294860f07d50fee2a483d887d717b42ea818b00290ebe3ea879c85935a341ef42bf8e564b0495b89608453)) (q (ReplayFast.packedGroup 6 0x8d43a781d5047a081c37d858a83ab10fc37e925c83a7420c6bf40df8006006445a81f703be23b402f86370c6a072c2d386390c7618cc3f7877301ca198c0c9906b03c6037c3ce82211a824f3c1028b150c521da44a3864f084e10c418785c50975037e00c80e501ce215c42a858909a2275473e825f146a4c941c281d30239017e00c87ef0ee6017c7e38383139247c41588a7315961bec55e885701be12d46bf823500cd00163f78773036e0754002821b818623b20eac8f7068a0d1c6f340058fde1dcc47581b711ee017c56584b514e622d400292d10419001600180190636078c190831f11ee1fbc3b981b703be07dc06a80e701ca0d2c1a481930cb247fc37d8b1300ce215c00293a720f2072a009c0c30012001c0c781b70366055c17888ed00260e941e181d5043618cc31a86370396169c1c886a504a241ac2ac855d032604bc00a83bd225e12540f9421b800600643b981b303be272455e80250e0e000c00c81df036e1dcc4e48a8d0436289c5868abd15422b2c50483c306e615d40d988b505060ac433886ef06160c1496780048507000c3b981df03ee039c07280df069a16243d089ab143e28fc015804d12e60f3ca468257060e0a0a0eac18f004a07521a1c01913790756001801906860d1c1a28321063e23dc3b981b703be379c0ea802b10ae21bc5628d411bd62c5433880050dde0c2e01c81d783260f0410641d5800600640fb877311ee0d141a38de70a2a118453f851d063a12ec18c88ed03be1bf43388a8d1b062974110848d041a18341e081cb0326578ca3d80391aca16bc393830f0d92193a0a1c8630c9d004e0038009031e055c0db8013004b1fc4106401380060bc40c781b302ae077c0ea8143044200940098857087a08f41a88ddb1af9009600180190c5e077c21f86fd01ce0e0c1a986371456169c589919d0eda251c327884b061e0b72009c00300321a2431785750ee6077c0fb81d70c6e169ca3d919d0eda064c37781ef01ca081c73e801313ba2b2c51681531a82529c2c4802514d2002a103c63b0fb600ac2a986771bc6529a0a1c00302ae06cc0ea818f0ee6077c47b831b063e0c840f182210c0a064c072830b040e00ac0a18857087a0d646ed886e840f006421f86fd040e19c201fc6ef0de600fa185c1a50ce50756001801905e2063c3b981df039618d411081d513922af45468a2706160e0c437885703ad0e0e21f86fd01ce479a0ebc0190ee627245468a2706162af443781d712822b5a185c0df21e2250c1a941d780321dcc4e48abd10de00ac49f8acc83ab000c00c877303be07dc18f832103aa145423081d700c2215c21e823d10de47e45638b13146248e44a341d78032147428a858b09a2075c21f86fd040f2a5c5488a3116260d643cd894683af162c268948483ab18d40ea819300721bbc92a820c83ab45a40d2ca931a821e840c6c23b0419019e033855315161c8c31085110a8a161a003c007031a030c657418d80061d8a003c0c30006001c3b0404b830a35dc0c6403f8b4e4672003c6d5001200fc78a8007009609943b9896f193e104435d81a515fa22fc6e241a58d7602fc55f8ddd00be529c7428d7f0c72215c49f823509a219da025c0031e2a3274a9286bb0442012c65989228097000c66c87730d762da405f8afd16062afc1bb805f14ee3fbc74286370c7618e411d8235047a169c39189a9034a304c02593cf0c3e16420d2c0030c6e2da40728a532b5e17640eb40079e2a02fc26581a504ca1dcc4b78cbd21ae327c208854b275a00b402f8a7315362b2c57e858d2b76370c68f89232932075413e8006834b000c673959d193a549466c8cbb0ee6017c54d8acb1d062564a48405f80321d2a01fc0092876000c00c80090daa00fc02f82070c5e02fc4b78cdb0ee60884a3d86050b4e03cc6318637061a069461842078006006431780bf19b21fb43b9822128f618142d380f318c218dc1868c2f034b0c6c1098ef309e5017e36a803f1966002402f830b0032000c05f896f16da336c65e90d70d62371457e8abf1bba39f411080390dde25fc88e8c3080bf1b5465980190006002466c87730fda32ecace83f319ce00fc36a80bf1b8a2bf45818afb157e2a846a6898b0636578c630805f0e6a08848d8820500720f5c08581610dde0354115405f80061dcc5b48c2f288e105201fc5750daa002401f805f07860694103830b8fda09964b78cda840f00642ba81a5017e25bc5b68cdb182a318c3b986bf01ca0c6c6e2879915fa18ec31c8501157e0ddc73e874f047a529c7c8858a834b000c00c80bf16d2304c66c8c610d7e03943f6877329320c6c57e8b050dd6421c55f8ddd06ee39f46eb8e590c7256bc3ed823b047a1d3c4d4804f0c86162c0a196870ced017e001862f00be339c66d8c15078a1afc0728dc515fa2c146ee8e591a12169c128876d021607bc0a6405f92de000c6098cd90fda08840bd86ef00be39fa0bdc62f233a1dbc9db80f2807f000c00c823f007e339c66d8c1521ae1fb43b983c501ca39fc3758dc50dfa0c8457e8943274a0ddc0a18358807f25bc0018019047e2da4609959d19b232ec1e280e50fda1dcc6e286eb156e2bf45818afb160a0c7c1908ddd1a9a262c72c8e472bc64c0428a803f08c21eac4f989ab12ee013c0d2815280bf18cc31b86a504a2156402f412389d2) (q (ReplayFast.packedGroup 6 0x212c49f894110ae0024420835106b218f42d6831f06421b340ce802680c7000c728896f16da088425c82f5116a02fc0678afd0422116c35a8c15197a513c1028edd08d6318c36d82d100c623cc3bb80bd0b2a169c8cf40bd8032394465e823b172e28b46a092c314562c4c5138a5d14d610c45b680bd2126251c286870a817b006449f885710aa20b426286cb0d9a11f42fe845c80c7006411d8b97145a35049618a2714d6033c5048431063a1e7c3d089c910ae1604142917904aa28745098723017a100a003c0031ca20014624944700060fa4617878705ea088467388b51126008c64e8053000e191c23580e118ee0c5ca0881d100c6116c60980df8e76037a031cafd16062afc1bb8a831c7e4b0c031879f212623d42868ae880c7000c63b84b916d206b403186e081c3000c235864711261e1c18e80e10d82304c102873b1dba1b6c6308097061a03ac51a83771e1a0d5421380d509ce4b1c34140eb88d6191c36d80971126127c828825302160fb4128815f2cae171c0788d77053e2112070c00307de12e445a8b69017e196c1088afd16062afc1bb8e3f2586422407088f30eee029460982051dba31845c782de814b01249a580a522f1001e0018c9d0972224c3c3865b19761ad41088afd16062bec55f83771c7e262c961814918ee0c5ca08818d11ea47d41aa842701aa03ac0038d77030a4df2075c003034e1ad447992a70eee2da405f872b2582442441389cd149203ac221900705fe00020c6c6b504222bec4c58b031c7e2bf455f84a30f42038442582b3000e0a242bc8f5a8293000c64e8cbb0d6a084457d898b160638fc57e8377097222d45b487c3063a42241aa80d50292165407088f3031a304c102873b233e46ec343815f0b7a535429c418d8d6a4a9c259900726020b5443340e184222bf455f84a30f42175c070414980321ad41088afb1316372c5818e3f017e1cac31e8a4d22124a9c3ea87bd15ba258485f888e81bf517c0c44023903618bc06f818d28220b3416388e1113e07f401140e180062da445a865b15fa2c141bb8e590292216c0f98c610346165407080e70d82304a0f9c31b069e069c1a841e18e56022a0eac843175e236c173831083a7224c00941d1800e0fac4308d77091e0a842cd41ad80062da425c831b08c231845108f271826012480382b322f106ae3b2919f0ed2159c31682030a7246dc34340e18006165407380e118263b440248642834b017400a4189840a590c36d40b5ad1e03ca031c01900c6175c2ec85cd0f424aec47987770eea074436689e9016a1d3a0a4c00316d206240a441a38032000c5828e5915fa2a0c1bb80e106b20d540cf81a311ee1b2c175872b2365038600180d501c246ec609418d9036037c3179105282106260d481ab06b1052639287028277080c3c440e787ae0814a52862b04d2005206fc81b00725744028889f094a36dc03ec30d002900fe0c481ec802718bc40d88d8800b000c002801302ae00fc176813b0032000c0ef81b7022218dc0c7877303c221340d9805f0612078c109820c807f000c00981df000a0bd41cc81328027000c002801329ce32b2009c003000a0c040028013199a000c4bd8cd08027004c01f84ab078500fe00c8005007e004c088863706ba02fc03e897b19aa017c0ee8afd1b8a2c3c1e3407d8032000c0888637017e33643b9805f18c20c6c4e48afb1b8a2c3c1f9405f80060ea201fc9f50027000c00282f48013212c003c8930dc9001600381b3036e001400983c3001207641b286af0396280410e40098026001c0d9821d007e004c1d28005000e06dc0d98157001208341e0805f06be064a02fc00300320bc41d2818f0ee6077c11d87f10782064c09481cb0c6a272455e8a270f421e7c335894106ad00fe00980070366087400381b300260f0c004831d0976123431783a5041a0f040c98fb5040a11c420284e528be177c93d827100f9004e0618003000a001c0ab800905e2004c1998221036e076435781cb031e0d940d9803f009b0c7418d84bb1e4e078a023c41d2c3618c444140138032004c003800905e200140ab818f0ee606dc0d980470cba19ac4e48a27031a0d52023c01300120bc4002800702ae063c0db81b3007f083400c8773047644548708abd0cbe2722009c0050012001c0c78157004a000c0d98321063e15d4476818f0ee606dc0fb80130a2a1c8c4d4803f008e04f402682210636078c18e84bb091a359410682fd04760eaa023c003031e23b401f81b70cd6077c0c9818d06420c7c6be8ac714620d64964843d005500fe001831f064207dc0db85150e4626a42308a210cce19ac286831b03c60c7425d83190c5e15d40ef88b510ae1e6c015843f06b228b45158e3f1a9a25cc0f9820d291a45e41838047009a0a042d1813d0292094c11f81ad123215740b48720802706cc0db818f0ee6004c47b803f04fe00e4377805e807f000c47b81b703be08fc01f805f834a19d2009c01900060c6c0f188ed03be07dc45a80d501ce0394334834b0692064c3d091ff158e2c4c1bc894712e6215c42a82210b1246ec50f820d008e45e2002c00702ae00240c78773036e06cc00981d906661fbc00280c305e2017c1e180df0c6618d431b81cb0b4e41ac0eb40df8032530a02fc003031e1fbc3b981df03ee22d417888ed00be18ec31c80df03a6) (ReplayFast.packedGroup 6 0x2c640f1884b07222264075814902a905ae04d88970dad002600285950a4a001c0d9815703be00240ce84bb02d6063c12b820d172e28b46a090930a1a19fa16ac1d90396064c1c38049254e4c04142828901ae0b5402a42578eb6224c3c3869f02ae077c4258843108208341459195172e289c53596912b0611fc0b481e30baa16f4332416b800e077c0d984bb08620c740ab816b163208320b5c00702ae1dcc0ef81b30976033c56581cb2bc6282418e8971097207dc002865b10aa083411d8b9700e628b45138d4114d60bb488a863f0c820c1c0b58a630f56147c12b8eae82d7077c0d984bb08621ef434c816b04cd0c1e5cb8a2714d608ec42a8857019e28240c487b70aa6287cb4888a1060e46a2164c48d1d6101763c385250b2a1d6434f8015054201720cec59503390286a08830f088e028215fd19d0c5e482cae880391fda080c44c80511faa59620d5c0050b2a169c16486a503560942004c6470b2a169c00487690baa1fd4353405d8832152420640438f0e2f5c02187e703620fb4a63850900b9006600c82be80cb006403243f5803236121f9c0190cad0fc600c87308007000c32a43eb803210221f4c0030bc102ee00c80ba8213006408443b180320ec21f2c01910510f3e001967a8457000c11543c7803237b21e0c01914990ef600c868c8427006410943ab803241a21d4c01925e9085600c82148733000c2f5438d80323f1a1c2c0032a490e0e001959c86bf000c792435d800635aa0b8c01902e10d660018fee86af00645664355803243b21a7c01911010d3600183f28697000c1f8431380320c4a180c00306010bd600182f484cf0064133434980064e6a1a3c003171d0d160018e4686430064242431980060fa20cac00303290c4600c9216861700646eb4309803246e2182c019138d0bfe00c88f885db00644e442e780322a8216fc0190fa50b460018b68859b006436542c780321b22159c0190d9d0ac600c89608537000c63041df8006077a141c00319150a060018c4884ff000c609423d800632b211ac00319bd08960018cd88443000c6734207800632720f9c00319750776001846883a300641ff41ad800633420d3c019128d068e0018c2e830b000c63b40098c8e061402585090af600220c4c8570a31001e001800719a206244bd8ccc8313030c0c4419d8a4a012c0c286ed004106362ca86a50b4e1da43b2919f233a080c31483f70ada4c8434341898006001c3b0418581e2012ca2f961b083e0a6c19e807b0a92174401040f18ba621843a840ad8096107cb3585090c1e00262be83d8800f000c0c2830100122c3c00c8189030a001c004835d01e21dcc3f68111017e063457e8dc512f630ac65b91d9047618f40568c5d06361a420c6c1890012061400381110956063431e94bc831b006405f897b03b906260048185000e03c4001835d031a337c0888c2f288e062431e8b0f19750636001831b095631820c4c01900061dcc05f8aa10956318412e87ea830b030c00440f18006030c1f840bd91be1b5c31682a128be3dda052c6b52615009e6bb871b0406112405a87688013000c0038005287a002405e82f5044225bc66d8c310ee6009c5048acb15fa37140528cbd289e03c40a48053193e39bc60a918118c6136c2bf86a281e321fc44c84fd0722318a052c6b50d72327c60a862f28f600e4a088863236a21fc44c84fd03d615446314027800600644b78c310476336c11082f5157e0ddc54180cf141e447488a8c79109624fc4a08855014a0d4476888f706360c7c1908c63004e1a349648727182a51ec0298736814b14942ca80a50eb20554075c89911b2236c314807c817b1ce400440a58a4a16543ac919d241616d49db80148013000c003943d000a312466c8c2f288e339c3b982f5044225dc4ba80bd18ee00240528acb15fa37140708c9d01e23184a8d857727d903860bd94110e2e218c18780eb05ba3e8444c40a58006191c63b8c2f19b22da455f8377141e445442585d70dc20c6c63083911132127407584af02aa3bc2004c00319b21dcc6178cbb001228d45658afd1b8a0384630831b1ed100260018cbb19b225d405e8c7712ee30bc5b4865b157e0ddc50791150bae1b8447b831b18c212340708dc516062bec6a6898b014a00244ac939a817b000c61780bd146a2bf421b8dc518c2038465d944f07222264078814982f651e407540f18006014c64e91811cde304a075c62f1f1605ea070c0030d6a1ae464e8c1301bf51ec01c855128223b7c431830f15d902f60018b69157e0ddc507911521123c342eb842f10b502963b984f515e62992031ca21060d00260018cbb063631842868b690cb615d42a88a6500a2304c27684ef1d221ae47ad85731fda149436f40078006001c668896f12fa334c4fa8c82800f000c72882f5112608843c38005004611dc029800712de312c6188c9f00c631e418b9411001232f4a27846b014a1b0406f8c14814b000c11d896f16da088425c82f5116a084457e8b03157e0ddc71f92c3017a1ddc8fa8427087a06240528c14817b084457e8377157e08ec25187a112820f92004c0031ca20bd4449878712de31e418b941104761ad41088afd157e0ddc00488f523ea0d544a080d5044a424a004c00300321ad41088afd15060ddc55f896f18f208ec17a889304421e1c25187a11d56))))) (q (q (q (ReplayFast.packedGroup 6 0xaea066c77f0a5e0334135904c84171dfc08c85da832318bc22781378efe10e40c8411f83aa047c10581fd0b7a12440c585ab03da0cf419a81368417204c44f820b0406084a08fc1d510261dfc102811f041608642cb814b0c9d08660c585bd0eca0f6c46781188417204c44f820b0427269446c88db0c5a3a5a105c59d089218ac31141d590261dfc2948b2309e206443ac859d1126217436e419190261dfc1bd81908357009409082c083374714292859501b61a0484c8dbd01f60912090c0d7000d00fe409877f1646169c3288edf09e207f40988f45007d035e409879510ba04845929098804b0b0406b8025000d0666246820507ae4c14a52815d09ca09c40de932c823f51ec10280390b6a16f43278421002900963c0885d00961a842848025013e226429787590b2e115432740d781ae001c08f8cdb189631e41608caf11da08840678afd027205360d28c9e82731fe435d8922823f035c09c84bb0582047c0db81cb0c6a077c0d980cf1536001c0d281d90d5e063c2a5869702164a0c3938acb146a2774218831d12ba25640a68193152a1bbc3b481ef049e08320a6c1b703b206ac102854b0d5e077c1eb820d02c21ff406a87cf21a6094c0cc8edf0741047e0db85290b4e1a2400381b3097606940ec81df019e2b2c51a89dd08620c740c781f70f2222d43c0885d03aa082c109819301ca0d4c5138a2f145629ac6f58b1304ce5a440b4828b0baa210c377864f10fe479c33b81a7054e23cc31c8517130a21640cd8ad502a605344e9834f0b063d8c08f4213831e41ac0d5c1ab03c5082e42e85290b4e1a240ec81df019e2b2c218831d031e12044ad847f0906078c835812f03261bbc07291e7041a23cc31c863b0ffa12d410541d583be06cc0678a35063a063c1b2906b03a3078c23f81ab97e6083209cc0d7027206ac265896f05a20a04112823d040e07cc1c18185079e1fe44918afd16062bec6ee8377148640e453b898b1be2429c3bc877b250625740e8842d0e02134411541d1a14e0c741688f0d0e920aac0e841ab8582001c0d2c8210c5e217404a861503fa16f4187864f0ed504e609c82c081ef169c8ce80f70b3a269209cc139031b25bc140412f8a52169c34f85db25be152435681312baa04ba09cc00710ba03dc25c85290b4e035c4b782d1044a08f410381850ff21aec4918afd16062bec582837714ee341472c90a700a6068c84484370536460413f824f009213dc08581c90d5a07d42a089f12276145c2c4411d90ba1e04a868e1a81ef169c8ce8615061e193a06bc0d70581039e3fd87f9183d035e2ca800701ba14940c6819d01ae12ec0ef81b3031e07640e580cf0a9629cc10687fd10ba1a7c073919f1b7a16f4aea40e790ba1e0410680dd03b216542928193070e44ec28686850f7e44b45b581390ba9035e003819d031a165406e88b501ae0b441108281044a081c0f98185079e1fe435a892315fa2c0c57d837714ee34140d18053086e422414d80e704fe01244018e952276163c39985cf0da6188206bc007033a063406e896f19b6312c050cc9f197a31e43fc86b5019e488a04ac85d01d5023e44981d4804f204c3bf88930f2a2174372884116d62cfc3e08cf3011d0096025809f1086210436e8709054215f422481a48013012c1ec85490afa0cf410c400781860b0400482f105b6001c4768157000a06ac04a80268013030c004800702ae001401282c1012b0834011880903b10096004800702ae00940c7400980120b0201ac317099d002600388ed0366055c00284b905ea00241098027006a12ec05081e3041a008c0298095040a1cec05c8075061e10847d0889f1aee1b5a04ac1d904760c6c0e5863d0e5607dc0c983870092045404980d702b228ec87f8487104e025205cd411040a1ceca2f807b2cae53cc4e740a1800e23b417a8009042600d425d8005091a224c732859e808f1234102873b07ae0cfa01ac007004e072c31e872b0366055c0ef81f7000a033c51a803503c633bc82881930216045c39d820d00460bfc02982b9104e595c37b86f900f60a9c2a94035800e077c0d980cf153628240ab8005041a008c11d82ff00a6085c3bb877505aa081439d91bb07ae03ec13494a51aee01ecb278014804f001c00280b90976191c23580350a12224c01386e701424b640798046806b14241c8889f002a0eec186913104da0bec2b38035053a04ba05cc00508d6191c34480070366055c0ef81f7063a033c2188a09146a0834011823b172e07645168a271a8229ac96180f703c611fc828849f1e9a074405c825504b205cc3d587b313aa286c08e828f00920aa414440f78f0e0e4476f8665002a159c7b9830d01ee0e8c8e4812e808f34cc3b48765040607f4316801528be01ec14980468427001c0ab818f0ee623b417a800903be25c40d98005041a095c0e5863d05fe12ec10981e3091a0cd416f82bf2492028216fc1df0ee608340e5863d05fe12ec029873705bd084e3b98ac31282084a16fc1cb03b2152c31e872b04761dcc0ef81f703260e1c024905510060b7c1fe80d711162af4538831f259244747558066857f18bc90595d10072467410180510bca185c6bb8fd3057d0bfe18e8b9714620bfa12bc2570976038601380e102aa03ac0fe8747092202843b442578c8e08340ab818f0ee6077c18e84311572) (ReplayFast.packedGroup 6 0x11c39d814b017104ee02382050e76014ca2f80b92c8621cc1878705002900b60af84b901420094003879102760714248818b032225bc13f82d1044a081c0d1823d1cde03943fc863715fa2c1473f802d06ee396437a850f224a05c412741b5892207f431688cf28be01c4272968303e106463a381fd024e4f3c3b481ed0c5a06d41f4418b8e8e07f40ed87691e363e8209dc15f0972028401280070f2225bc1688225040e04ec11e863702721aec57e8b051bba0ddc72c83d502ea09fc072802d0a1e068c1278049224a13dc0e4817183ea05c423089f282eb092c04d80bc82771a24a27869502e902f644c80150a120c3409d89a50179034e344944f0d2a34cc19c9437002a142419e856d061a3404271813b236e034c0f841758f02217405a8095023e226422f876511ae1b5a0afc0a107de0094003862f104203744b782d1044a08f406681f3069a1cac42e8095097e07140d1887f0ff6248c57e8b0315f637746a6916722c62bcc2a080650b421bbc28680390689033609b8821019a057c02881290256517c26c8fba82bf033406e88210c5e16a4263855d07d20054186813a825751ec102964301e50286160812b0976077c0d980cf153628d418e818f11da028401281fd02be07640c581cb0e5618f42a5930b0d360e1c08581748317077c0678a35063a063c476818b031e23b4323839103a1057e0fe84bb03be06cc0678a3508620c740c7800701ba04dc0db81cb0de62a540c9803928f6000c0f481eb041a29bc0f183d702c213940df81dc82570b040508099000e04ac66d8221189631e40678afd02be327c3fc81391cde248c6578c150d6a32f4a278747024e0e4406d86ab18c615b41fb84890b7e30c20afccdb01ba04dc6578cbd0d62248c3fd8c30825704ac0c6413783fa18bc6dc412b814207f425c81c501320094003879102560c7409b896f05a2089411e863702be081c3fc819102721aec18881f315fa1dc43bd87471bba0f5442e817104fe049c3b486ab00064b7c1d6856c82e304e45828e5915fa0ddc072802d151e0d4c28b82b50b12164c4f889fd03ea093c120415f826e25bc11e8637044a0b440fe862f1b7207cc1a6872b02be1bbc42e84bf034621fc3fd8507156e39fc14d80d504fe04941eb816082bf0c740af842d085e07f43178db903e608941a68171047a0b4401c827f01ca068c3fd8ab712461bc457e8afb0aa60ddc541898b14fa44943ff8daf0b5d057e0fe862f1b720d340f9823d044a0b440af86ef21a62a5442e80d504fe12fca3d81a310fe07a4283816107ae0a6a0afc1fd0c5e36e40f98821047a00e413f878110ba343c908413783fa026432d80dd12de0894103819103e6513c3a383910ed20a6c38d9411134a0c3c09b84271b2e1e0435592df0ada42b42444137840e06440f980530346057c21b827f147a2c1c737412b92de0612050c0a109760b040038025036604dc0ec81df019e2a6c51a831d031e23b409581b70cc2072c0c5c177041a014c537918103c505de0db81df03260d948f4412b800e00940d9813703b2077c0678a9b146a0c740c788ed0256072c395863d0a964c2c34d8387021608140bac20d00a605941eb8a6f03c504ae0038025026e062c08fc71b134a50443c08899236a18a4aef80148143009405086ef023e04ac1108281044a0614103831d0ff206440f98175047a18dc09c86bb06222bf43bc877b1bba0ddc33786710a2e134484481a282eb001c01280a1023e04ac110828105825044187871b134a06141038225012a014c0d18175084e05dc13f8e6f15f6341421b829b061e226416e91b50e26139a0bbc2052302139c14d84b72b4e1ed42df41758346191c32d8185063a08840af827f1cde2bf41bb835301aa1a0c28684c30c3e22648da415f863a0b4409e9181053610dc51a837714860eac78683531e9a08c40ba8177234904ae39c811f0142001c4b78cdb18f204ac64f80cf0ff228d457e897d124639bc09c8c8d0d6a30546578205197a513ca0880db00a630c476e959518c6042c5f994db02be11b433e97390f7d074e38d8b66826f046416040a1804a047c09b86d50356336c0508220835725bc0cdc22503e6081c0c8c7f90d6a1a74985413785821b5408f8025000e064466d822118f2327c0678afd1cde04e460a8caf067234cc39d8f1f0ada04da0c8c4b9023e0094003896f05a208940c28207031608f431b81390d762bf457d8b051bba0ddc6828e5907aa014c0d184370536460413f80e5005a01241758517045213da0c5c6471e3e19fc19c8d3307ee14d409bc5c710ba2264422829f17c5047e16080070233208404a40cd8c5e482c3b2820301e626941868614804b001c01288130356075408c85bd0316047c0668200823f001c42e81d28233047c0ea8813113e04dc06681190b2a167432789a5043237a400a40cd902614bc2928e4f0199046609b889f0232075440985b5041504de3178051084604da08fc11f03aa204c0cd8191012e16f40c581fb019a08061ec91951a2d07ee0fd818b0b7a204c317844f04021d9c19e89a50c9e480c250821317d506460cd8813113e064410c8015045604642ce864f134a37a2115cd430a5d046644f877f102600540ea822b02321a3a115c8130efe269426a88da84330754409877f013618a42da80cd04160b0c3274213858a)) (q (ReplayFast.packedGroup 6 0x50f41e882f512de01346578b6d18f2305435f892315fa2bec55f8ddd1862447407280db01961044a1a40e58d7e02fc31b86f31a120f9406c801081bf212c5bd40db800a14a41c895c10d49032e00283d101961c540bd40cb800a0f444258715025d018e002943d00c608940c28221035a068c3b980cb053610dc4ba8a39147a08d41608d4d160e0e9c27e8dc504fe21fc3608149040d032e16080c705e9018e002943d0c8e44a434480bf05820bd44be896f12f6036c1d38cdb16da31e46698c31182a031c63183230196371422d8c9f027e0a9c06f825d0ee62b2c56982e706f228f41c48145050e0a14119880f17e60b5c03140df98c6336c6698773186213f443f81488197318c1918cdb19a61dcc6188b6d15fa2c0c57d8abf07560b9c71f8d4d1a0a447432284db09fa2fcc172860308fa17b434c869300921eac005cdb10015031e002864722520e440658edf092a1d0c699952b018e1c5c12195288197001402283d10c8e44a41cd8e9900f2032c06382f701e5036e32385950cfe169c17a8d330d4a46741fb40cf800a0cb489a8fdb012251d205cc341000b001405c8300817b111c7cf404380860a8413d402d8fe61ad4016843b124502e60028bcb05e902c629485a720d5027e2a4904a80cb124c6fc40078eb21a7c00a4005800e00142ff80072042001600383df000a5a3430481b2800b001c1e18065074a027c1028005294a008c39d805302ce09a407d889f002a01ec314830f236a1dbc03496b480cb030c00380b10366075c16080650162072c0c788ed0366077c178800707860e9445a83df0172089c05e81d900a6036c0db80e5019e12ec24686bd01bd039631a86af0ffa152c5398a9b15964534953873512b21f3c12d827d109d037e00383a507860814a52848d033213940928449002a226401a40db840a529439d826902ce005407d8629293e2694b2c40bd800e0f0c1d280b9044e208401c80dd040a02540d28125000605841e593c48173081400383c3074a001406f805302aa09a40b386c501d502c636a8cb3000d01960038065036608740d9800707860e9402681d680cb1b5400383a520420f0c02683c5117e25bc13f404d82522802003c0c3000d00fe3fc8108805b1fe41e040258a96034a003c2c1004a0b6c178800705f219443a3881304ea02fc01f802d013e07f424b8b11009a0192050c8130efe227ca5693b3271a00542b286171daa1d943b688d90376269204fc20507ae529404f8099092e049427484e502c20c3c0de810f03b9027e409877f113e00543f0938d0c5209ac2b288d91eaa2694076816080db08841a3896f03e609fc715829a804b00941604065836605dc25d40278c5e1584a5b4025804a001c0138120809b04c47a28618805b204c359877f238a191c016889f002a194470487e1061a3d4c06d81f106bd00b632388130efe07f43a387690d4e50440e981e72e71009601282c0805316b416340258052063c47681b303ee077c05083ef004a001c01681cb0e5618f402681b70de601b40ec854b0d5e4a0c55a8a9b153e143c5418d4d058e16b410687fd042a01943c0885d038a2264420406d83be06dc37988ed03961cac0d98821013e064c9028a8d012a29740fe830902d201b204fd47b040a04640f2806d8922208442e809f04461f0429885270dc501360128029005a072c31e88ed0e56063c0508007116a03740ec854b009a064c1c3930b15362a7c5418e3f14ee353403681c5092208343fe84cd009244ec06981e30a1a17cc19a878110ba1efc159875314b501b606e81d911da063c0e5804d070e4c2c54f8a770326152c31e820d0ffa133489d81e30a1a0cd4246878110ba02f43df83bf14b5013606e813b00a602e2016c029031e23b40d981df0142009400388b5019a076401681b70de601340c9836501ca34245468a93152e360c52e8e3f14ee278c3c0885d08be01b407981c503fa12440da876b041a000c3fe8049029e042c0f6816902fa0654184947300f61cbc2d695f701a649ec2a0850b030d01b652e863703ee077c3c0885d017a22642f88035035e01c4420820d08922f5c2d685c1049e078ca3980b1038e0c6c190404d836e18dc026806d05ce1dc442e845f049612440c8406d946a013479381e3041a2fcc236819102e900b600380a1031600b2014c0290581011e04b8131094240c2016c64710ba2264016849d08a2450c0c180f4805b1e0403640298142009400388b5005a336c5b68c4b005232f431e811f038a30c43fd814b193e014c2a586b512462c0c57d80af1c7e29dc6a6898b18c636bc520810b01a630540238198829718f4110862f1042037465786f30d623dc473f89230a1a305457d85a128f6262c3a6411f997a18f45b6822119b6046464f87f90d6a248c57e8b0315f6377471f8a771a9a262c6d78a411d06042c396811f195e1bcc55b8b6f01aa08140b08c3107ae02bc631411f99b632f464f854b116a04ec60a8c3101a716c4024825b05b21f3a014c02d1896088466d80a1004a001c0668c9f0ff200a4248818b032232bc60a86f31f0500a60168cdb000e009405080cd193e1fe4625822101a632bc379863702721aec73f8afd182a37741bb8f27040a092c1ea930721e219bc6318c312c86143c18d842700520d42069c11f01a500b60c6802502be00b40d540b983fa) (ReplayFast.packedGroup 6 0x327cabe8f71156e04e42a5850f15fa2c0c57d8e3f14ee35344c582151b5e3e24add872d0166034c0824109800a25bc0068c3116da336c0848c63004a32f406e83a7193e3054057845a821301f4006409f85ea25bc63c8b6d19b6003461887fb0212318c04f8caf021e32f43588923015e0532087cc3104ba0c8c3fd88b516da12e405f80f7193e014c09c86bb16062bec71f8a771a9a34145f9935508f611f40858125182a043c2594125800a08141ee8164821f0c0c0868049055e219c37486030bf2163a04fc0250816027a084c00512de003466d810f195e019c0848045023232f486b8c9f2afa285c090c1390b2e2bec973876480eb001403b807504061164139411f800a01141e887650bde16ec3098edf0bca025c020969e809f001402283d1104203ec028804f00ee11640438e990a4e3b7c2ab85a4809f0014410804f142d01f6002832d07a2011480789a5142e14d438b8a05227e1a142f784c9012216cc3df8edf06ce139427181fd00f9004600285250b2a048408f89a500221a1426481248023001429a852d0f6a0042092c0050b2a14943df8685142a024431685b923b5048600285950a4a080c22c80ff03861a14198856e823f00144d29139084a1e141fc409f800a165429287811fc21a7c0358571013d046600283d100ee080c2ce8e990c563b7a087c005008a0f441968525201e16544d28a170a6a44fc2f7873d0d09042600283d1104249c429787811db103ee00283d110420cb424c82f281eb0ba461540e781ce325c4088c2881db0014a498a008163001404a885d291e01ec124830f0f4e583485892fb2af214dc27c80f3250a55dc7fa86ad1b2e226204ac821026e0252041c00507a20114026935109524d04978860b0262217404a88990f6a237c253807c80df17542a4816c80cf00142d383d101620114254934126a2182c124864f29ca285c9c885b907b5018e002801f048e0cc49fc95990206175202dc00500f214a43c0853b2bde5014307801f227e388c2ed404f8a62386a012c0050c8e44a48a18079142e115c12489a5061e122416793f904ee55dc1488a1501e619f469984bd0ed100469fc80912aed0036160800500c602fc0088225030a08840d681f30ee61fb4006829b12ea08d400b827f074e00dc1c1803f040d005e35c8d0719dd00360028011035a08943f6877300c607cc110818505a202fc1e88025047a0e0c1a6892315fa2c0c57d8ddd15060b9c6a68dcb13160f9419595e305ea011402d800d0e9e1eac54087bd009e1cac25682b1111a1a4c2d78173002d013e002822503e60b443a7834d07061c5402780ed0691013e3b995e3007209fc980804f0d25016e2a68af312b24532012c005002206b411287ed0ee6018c0f98221030a02fc17a83a704fe1ae44918afd16062bec55f8d4d1316578c012863d1eb64b041f2854d0002013ea4681a2804b08943f680668023001403180bf05ea25bc4bd8cdb16da32f463c8cd30ee61fb40088c63004a30541d3803721ae00fc64f4025864602fc35c811512462bf45818afb05ce3534682898b0c82497c9aa82e108fa097c3fb87c900b64032008c00512de334c66d87ed0ee631e40318cbd05ea02fc1e88045004a435c65786b112462bf457d8abf1c064e941f294a70a2a104402786ef00c2004442b80578866069a008c0bf05ce0cac6ee8b6d00220fac02b8c1480c31c54002404f817e1fb4358892315f61dcc1f28b6d0a2a0d3c4f789a915fa0b9c19587ab13162c0c6a68dc30a362afca538b051cb2380c6ee84b900723054037808301ea018488e8857086607d402781a70cda054a07ac5530dfa0042037c51b0a2a1ac405f80010d3246c403781cd01c6013c88e802a804b001417a896f19a6336c3f68063197a0e9c60a86b912462c0c57d8e3f14ee35344c58025000a25bc6698cdb0fda018c65e82f5074e305435c892315fa2afc03340ed8e4e1d92065c28d0009009600283d1065a403c65e80bf008a0e9c6bb8c150d723ffc6d78025011313a45bd4025800a0e9c60a88b5197a0c3c6189411057e009464f4067800a14942ca869f1dbe0f44196900f1aee3a6400285250ba614ec30386ff06d9018e0318067058202241128185035a08f406580e5800a371409c86bf040e00dc13f40cb853608941108afb1a0a10dc0d140898582019c03180bf12de336c6578c7919a6318c3b9832301962bf4044863705cd032e0028dc502721afc64f8037182902264b78c7900ce318c1918cdb00c60bd41608afb1a0a02245f98c3081132c0c6a68a7719a6336c3b98caf017e2bf4185832305ce1fb45b688b508fa11ec0658c9f04c24f6c04440cb99a61dcc57e8abf294e380c2d38b6d0d12032c8ce86ef0c9e069c153843502c630c206fc233257a1a2c96b40db800a169c10283dd0e2a1da2065c0050b4e18bc09b817b0eda037c26f871480cf001403180bf01b608940c28221035a08f43f682c105ea25d41e8804d008a09fc35f892315fa2afc03394350a1a0e1409b95c128d1019e0028b031a9a29dc57e8ddd157e2bec1e8804d04fe06b4112877304420b440658637095a0f94173832b01ca081c1cc8359096a038c15b806681cb001457e8ddd095a18dc55f83d1009a09fc022877305a204dcae080510b4614343d08673056e038c42d40db85821d7c132800500c6))) (q (q (ReplayFast.packedGroup 6 0x209c0d48a46803300140f982070d6a06b4402892315f6262c6e58b031c7e2bf46ee80bf065a0f440d18053013a006431e872b0a8e4b041f2915b021604ec13f804905b2000209dc005074e081411e815d01aa0e6204ec00503460f4419681f3040e1ad40d6880512462c1472c8afd1bba02741d3859504fe04d40248b8b01aa0bac09d814e813b07cc11e809d070a1bbc764406d800a009c08682f505820034011834d030a00ec14d8037064601b43ad410d804e088416082f5030a003409f829b068e04b42008207028a0c8c45a822105a202fc0d6880512462bf45818afb1bba29dc6e58d05093e414408582510346014c12c812504fe499c0868049029608f41c28637095a0b9c96b87d5150d052e34480bf289e1a9c35487270a820ac42c785f9109d051600286bb0d8208f41d3827e827f00142008207065a031c1e8823d034620441c98afd16062afc6ee8a77027e204c359846e827f100407681a3018e0d9413f823d040e06b41c286530a821a941cc84ad01c60e1410381ad116a0b4413f80d903464b5c5428a87104e0ebc2c482b720f904ee08581ef0c56114a09cc62502f1009e0068027008103f600283dd01f9009e013812d0019025e00288130efe105c9378096807b00141e8803d092e1392098c1e908a500f600288130efe1ee4a478e5b0a56236444e803d113d025e13780970abe37fa097c00503fe0cda008c005238a523c409805700f603fc1988010825b204c02b879521b20702090c00507a20cb41cf8e150d5a125c7b940d3800a0f741698205061a0c3c31584e5002a079c2de815d0eca03e4481409d800a0cb41e880450eca16f42da88b0804f003402080270117030c1604027801a009c020ce5105e9009e02080270186034c0908005013a2184a478d7701a6003406188930082009c07f8477043e26e41c3892312de2bec38d8c79193e30c465e8c63182a34144c5863d01163d041918aab0e4e150412994e511a21f8a04ec0d301860104013809d0243132c23b892315fa3774087c96f014732bc20880a31979027600280d3018612e40208027017e043c4b783a718f2327c6188cbd18c630541c3845b0c7a0c8c08a804915f62c14682898b1cb20b847ff809d02a1043e00680d3020b00141e8832d201e224c1d38045026a48cc8da9475054a01ec04885bb1089034e06980c30082009c4b78caf193e30c4208863707261bcc35d8bd281a700140698d7710c603fc22840d3801a009c06380a9800a02a40698717291d034e00288930152504418791b521621d740968567177d02a6002864711261e1c2358f1f0cfe458442282ef13fe1f9c1f691990122178c8c2829e8083044417a800504c60444013800d014201046bb80a912de080c2ce876f193e30c42088105182902a605480048083034c013800d11261e1c420884300824654084c2ef0fcd028600288930a4a02846bb80ff0ba21a02050c0050f0e02844218709057a4fe4abb80ff05320242069c005116a0444013800d0f861a2429480d308ee25bc06d85a719a632bc64f8c31082230541be83930092130c57e8b03160a187c55f8ddd14ee3964b5e913b1aa217d42908a8503de299c3b585550dde18e433741058c3e130a020c00507a20cb402086b70851034e002852911261e1c0698fe100d60fb42a482ef1add034e9f28004804f009c728800c804f009c17a40a18a4a1e1c03c85d30d85010600283d1065a1adc76f84530736570c1ce92d504d60054297804103d20fea013c0c3004e0b0202bc0050efe59ca013c00d13ea00140068023014200dc1be802712de31e465e90d7182a015c06b8cd280af008c65780bf11261d6c20780130de6248c55b884b1ee22bf457d80e301b2380c1f280570055009e40d8026814300ec0064059800a0f4413a877f01420f2c299403b800a206c19683d105c61e1c68b84390076156c01ec04108a500b6002832d003a0162006c105005a00f40f9800d01a60614180827f0d72044431e8235044a1fcc553829b022a0c8c05f892315fa2bec09082e6807b034c0068b0f060100b60698105044a06140068301046a0b440888109007a043c103829b005a07ca090cd051316119a087c2050e8a4f3c6df9422807b00f40024109800a00f401b410581a60414099402d864600b2082cbcb0019034e061800c813f001407d8036801b00341604067800a21743c0870910824fe4480852f048e44fc3dd88212af1003617a809f04420614112800d03461fec069823d00ce0a6c21b8a3d160e04e44918207012a0d32033c09f00ce003406982210106013c0cd40d3800a027c00681a300ce089401280dd074e01f40f9820704fe0a6c059c63d0999019e17a809f04420614112800d034602cc11e8067053610dc51e8b07034a04e41034067800a003404f80b3047a0894022804f0232019c1038a17099607cc1c18120816700142928fe10021027e04f82f4815f001437989b901aa342494486bf197a03b460a409f813e25bc63c8b6d19b6003461887fb021232bc37980b318c6034c65e86b11246141c057887f0b32327a069cc3118c609741918caf0c6e02fc04a8c9f00a604e435d8afd15f637741738d050cde1dc49aa885d0a1a1efc085822f024a12cc60a40b3813e25bc0848caf0c6e1bcc66d800d18621fec45a8b6d017e0dcc041804f197a) (ReplayFast.packedGroup 6 0x49d4002411fa496001208bd00f0009043e7f08004821b0f44002410588b2001207fc0ff000903e607c800481f70cb400240ef86d2001205cc0b9088103a61b7800481a30dc400240c1865e0012056c44d000902ae2228004813f0d84002409184920012040c3dd000901fe002802d0a5e112a010c64f004101e600d82c080430014197804b005a14bc01080070a7626ea01bc5a7072d00b6002804b054648343c7927510c21c4200dc005001a02ac17a8005006e0884006801b07ba49dc197844506d626c4077852b10e2027c4d3802d040a0b2c272964301221244125819a806f0bd4002801b07ba003493b832f088a0dac4d880ef0a560354adc8871013e269c0738205059618b4b2184e50cf212442d9824b0bde25bc3778cbd195e22f455b402d800a006c0068445065e0f7493b836b136201e41b480d10a5e240200dc00d005a0bd400283dd088a044470b849306b60af403f837109c203e40fc801a805b0014006802d006e0b2c0484037800a0034055802d059604b2016c005001a56e41ee8445015602b411081ad047a00b40298207006e020410282d32c861394248824b03e6030406940ad800a003405595b907ba1114016805308ee00dc4918afd1bba0814169964309ca1244125810f01a500de002800d2b7211142658205024a590c093824a805b001400683dd088a0cbc01b848d249600b405e8f611aee1c741b58feb2c25028e0028529088a0cbc056400d801a028c180400d97960032051c0c3001b003417a409b8fe63fea04cc8a70afa2dd200ec6472285003600e800d117a25bc048402985360ee413f401d858200141968029001a0e94022801d0efe204c02b807500f6269457388d90eca2274098889e803b001404c8029001a0e94026832d017e00741108cbd013a435c657802d0852052c231889d01462a344c5809b04d63aec788839e81370014196800d074a10a444e80450136042c7aa91b10aca1704393861c813700141968429113a0814022839f02c203e4077856501d23f3a00ec00d003a25bc05d401d800a0264014800d074a0134022832d017e00b400e8429040a052c265889d12de08f40f9872b01362a6c8a692c10a82042c3ef8ebb0fce058407c80ef01d335dc2e091b50341026e002823d005a0e1400683a5009a07cc0a581b9065a10a444e809b00a6132c0228ddd027619cc76480d50dde1d948278ebb28e9030657e8afb1bba262c1ca813a81330014014800d074a0134196807d201e02266bb8104809b0014196804d018e022404c889d0ad21d0c3288ebb25e203040904089800a0cb42374029858200340148089017709fc1e681a2814b2264508408980520034044809185360edc0d14089800a00a4112800d074a061404482070ff2088405f832d074e081402280ed0296051411e94a503e60e0c0528a9b153e2afc6ee8d4d034602441bf8075142e01e40748e1b227e02ec15280c9119a048a074c0050a1a14ac33980d502c252bc7aa40bb800a44fc08f4091840e08941ac827906b90226002813d0442089416880bf006e03ec1b981a3035a1dcc1d3820508ea51ec01c814b047a07cc1a683830e4e1bbc289808915362b2c6d780bb2582523408588a902c2073c06a90250599022605c80bf1bba2a0c173928906120cac19480e880530034096800d00520432018c005008a00c4a08871708ae3a64a9489b91dbe090c33e94f7012100c6002919d0196007c7f68fd5291e54c44dc4029800a0114196814f022e00341d280bf027a0e9c10281b9294a00c42658153044e01d44d28a1700f225bc66d8cbd193e32bc37980290bd22b9c89f82a5011223340644089800a011404440298a961dac3939283156a2a6c2868a83005217ba0a9c4cb01ce05544b78cdb197a334c64f8caf01460d546ee8314806300140a78117074e06e4102800d074a02fc708809f00721c9ca1e86ef12de336c5b68c79186232f46698caf0ee61ac4289815302ba17240af843508660fac2a98a9b07e602ec55e803082bf1ac43b980bf034e0d0c5898b0d1582283452e83e5223a50d405d83bc82bb0014102948f07d203e40b08371021608bc81192e10f3d054e002800d074a054c35883a70072000c37782051c221c9c04f8045065a02fc425885710aa05441f594c10bbe2a6c8d8914d021615042d088cd108a43641cf41538072081470894a509d25ad400a806915d9054600283a700060cb4a478e9907d21c7476f80f914320af41b8414f801a053c09640d3800a0c34187813f0c9e034cb978764829f00341d2814b02190536002814b02320cb4186830f027e193c03d87690c92137400a856307b6040c1b5414b800a011410294a5027e1dac2cb864f291e0c3c169413f8b6a1c6208bc00d022e04b64b788bc822f0034076810d92de0272079c00501da014406381372b823a4407980030bd2523c1f4824d2d5503ce00281372b8203b40288e91233a34cc0798edf225e3a64291860a813b30c41e68c1480db14a42d385950d4a467469983f70cfd009e0028edf09f6114c8978f54803320847af40178c4e225c46e400d801a005c00c89f5060100660618017804e061400682f505820884086806d025a001405c81f3040e1ad416880bf035a20144918afd15f63774682801905360c8c00b905104fe045c1d3823d07060e141738ec90ce6)) (q (ReplayFast.packedGroup 6 0x64c2ca8525031e055c3b9810f019607647fe820c802f1494067400d801207da005c1df0013002400b800b046a20340d1400b81860b0400b800b0012003400d81a31022081c08080988037005c18c8008802f005c180800b001a38bc17a8017801a029c160800d002e002c0258017001600a400b800b00121fa400d800d018204041e991c5005a04840c5802b013a083a015c0730015005e00483b3018600244b783e28017002c00480c30135002e160800b0056023c00b40198f06006200bc00900160034073809b01561fa43c080f502fa082442e83cb028a006403d8087030a060400a818309a6005a016c0ff02f226940ae402b801600243c0809b228e039a005d43d00130024728800a801300ac0168235008200ac00d827f00f208f435f822505a2003400580090156059c01f810303460a6c0c8878106fe01c4048887f0a0e07ca03cc07f00f10246978816c80f301e4005402b8056002a03fc009001a002c2498781018202ac7b08d6c805b030c005c2f501220024005809d058100a6047806480170bd4160801b001609fc016823d0d7e0244014892315f6262c5818e3f053608941108009001a02ac0d1825d06fe03d403f81e103e60334103830305fa1b5c0b580c5113102460168009011e0b02016c2c10122002401682f5013b012c006409180e600b6160800b044a006c13f8009001a068c17a807d01ba009414d820703e602cc016400b801200344b782c105ea02440058cdb0133023c025400b92de006c004800d0582027417a80910016248c57e8ddd195e30c40558c150182026437986371a1202bc33780d518c61434074825d045e12ccb208c9e8133003401082f481230034618801b182a01f402580dd193e01f466d8025052d023e00680ab0036043408f81950246051c59040658efe204c44983811c360f843ef405f8efe204c42e808e80971dfc3ca881310ba224c1778e1b038a21043f18fa719e6184200ec64702c6007201fc00d0156006c2608194805b14940e681bd02f202443424009805a002401f8301003600340b38103092602ac0608f61017a06e201fc0c3001300241604021804202b401f400980120bd2003c78701ea030404f81c5000e492432780990a11002602f8787001a03d405580090442006c13f802d047a1afc0d68893007e012c06c81a301760a6c137821115f6262c0f081f302be1f9a02fc009044a0bd40068009035a1dcc0558221005a08f400d827f017e00fc025829b005203945818afb1a9a34144c581e103e602d40d1825d09fa347c4ad85410716042c355404b801a02ac05b403f8182012c11b8020805b0024016803f046a01064c08282807f003401f8e2f00bd00fe020800d015600240d6801b018202fc112877300be124c5538065053600a40f9863d007e081c05e8f612822032a02fc02d05e90106016811105e900b600d800904fe003406080c30442017c0208073005a0a6c01481f30d721a740f0404181860b04004822500be030c110800d035a006c13f80bb02760a6c07081f3030e1b640f0400981e2010400440f18186003416080ab05ea25bc004801b0f0e224c07a8317013a008406c8035029e32bc05b89230de609bc57e8ddd22ba104440d89fe806b0c5c01a81b901fe35da06cc1af0e3d02de00d800d17ae0b240868103057a034204fc0ab0a5e0a8c9068f610b860dd42844073801a03040168787003635b4151826b026a1d0419d809f0915017e078800c80871e1c0558071093a010a01ac317037e127428481b901fe00d2016c7870c8e066c6b64009801200ae4bd801b001a030c099805f069630ac5b0849301ea019462e8e8d23b232dc43f85068017006c015400985ea052c005800912de006c11f80bf195e30c46698b6d19b6305404e8cbd0de63dc455b82110ee6147428a80e301b22bf45818afb00662afc71f8d4d13161e7c03992cd1b5e062434c400985820034016852f015603d409f80088017002c160402b91e232ba005c6890296006c00680bf014625bc6578c3119a62db466d8c15013a18dc3b986bf12462bf45818abf1bba4e941738d4d223a529c684851b01c602dc015800b0b15052e0bf82c081e3030429280f1009604840a582bd038105fe006801b0276402c4b78c3116da336c60a8c63033a03840c38cbd052e248c0cb8c9f10fe18bc0bf82be830b02ac0c2849108c9061e006801b01820e1c0ce82bf28220c3c43180bd02d6142209dc0ab05920af40c340f5891e0a840cc407981860c0200dc01b00f20c0204dc09b01e902462e985d10276024403d41cd818214944804079818601e2002c1ff000907261398004838f1c7400241c58e1a00120e0c73f000906fe387800480d701ac00241bd893600120ddc473000906e620d8004836b0e6c0024045808a00120d9c2cb000906ae1d3800483531e9c002419b949600120ccc35b000906564dc800483230cc4002415b82b60012043c08700090636169800483170dac002418790a200120c2c4790009060e67f800482fb104c0024179899200120bbc3e7000905d674c800482e3101c002416da61e00120b3ce17000905969fc800482c744a4002415fa1de00120aed1390009054e9ce8004829f0df4002414ba66a00120a2d675000904f6ab6800482773fdc0024131a91e0012096d4f50009048e9a880048243) (q (ReplayFast.packedGroup 6 0x6402980d3031a0414098862d0b2e1d942de80a480330204317947b007211c409f40078012005c0ab801100021004199800900160034000840103b2083440481e301b6064c1da8011029e169c08888ed036e001c25d8019003615043298a7314e22afc6ee8a431f0e3414b5e8ec710ae250482880e302723d3200dc00111261e1c29485a70d5a1f9c8f082ef0baa050c42140198012002c0c9852903c6044447686ef128617540b491e11e9a1ab4522854114ea194a00bc0110035005601d800080230044000805f002900460048001002a4714409805700f600b40808011026208340298191032a04bc083809703c623b407e801d2822080c0c981cb0d0a070c1e4852d030212ea00ac0c30582005400080170f0e224c06c8034802f000402e80158582002410684bb11da00540c980010046005c0f1801903960e1c1e480a08033005c32381630002008c6bb80a8802f000407d810d009a045c0444015818606ac160400181860b0400a80ab0182000400b889903fa233c739876c802f03d442e8781015603044208317037e1b5c28484d709a618a42db81c8802b0b04004801511da007c0e5872b0002083400b81b70c6e12ec178818f10ba009400c81d90d5e19843fe854b141a2b2458e825304ba0ac40f1846d036900660048001002a005c00f885d0f0223b40e5872b036e18dc25d8821009e0f2c00c817d03c60d8c098807b02ca11fc043812d074a064c11f8092804b002c004872b0de618dc43f888b111a12fc0ec86af0cc21ff42a58a9b153e2ad45418d4d0a1e0c2410a85e6803f002c0048001041a005400b81b70de618dc25d88ed05e2063c42e8025010602540f1836303b2014c23f825d0ffa00140c9836500920ed433d8085146a281c97e83f4800b002400581b70de618dc1028005003e1c9c3b493cf0c5a0fa2012c009001a002c000820d002a005c0db86f30c6e12ec47682f1031e020c04a81e306c60764029847f04ba256400f8193076a19ec1d48a35146e1dec1568ddd0866242200fc00b001a11fc0408205024a042c09393c1049628d451b830d05ce13ac21382ac802f0b040048001002a063c00b81cb0c7a00243c0885d29d2076410680fd00fa064c26681e2802f0094000401580420b040048001041a12ec00a81cb11da063c00b801f10fe22640d2801b0b7a076408e81e306c61ff42a588cb08fe0a543b283a500c1007e00b80670001005e000885d0f021494087806b0a5a15240d49404802b0b04051800100da03dc2d3852910ba036c02d813101621674031806f006d0006160800911da0bc40c780170002009c00a80090016072c39581b70de6055c04681d90c6e08343f88773003e078c0018193047e14fc08a815915360c941938abf1bba2a0c9d2911d294e0ef4338400381ea18bc05580c101023ed4a3d86790006186c30981c71caa01dc0ad401f8156043424681b305922f5c27184e5057a040c0dd4015802e009c00082f1002a0024005800d02aa0ccc0ec81b70c6e1bcc0c78157041a1fc43b988b50052078c015819306ca007c018865922ba2154193803f152500ae05580b501ea02049e786290cf100a6086811f008e35dc0754015815604ac02881370c5e02ac07a80b502f600543b680030aba080c03d85e91d21009e004818f002e000410688ed0356064c07081cb0c7a1cac01581e3099a076431780c1057e3f6ca08871b030a0c3c052401f801200bc0db40018012002c0068017031e055c3b988ed097600a40db86f30c6e08343f8804103961cac04681d90002007c1b183b107e20c4c55e888b111a2aa488e94a70bee0c22000c00b001223b40e5872b031e055c3f881b70c6e1bcc3b982f1032608fc28980551bbe153c0348027060a05646a69163000101a6240948d19e20ac202ac009001600340c781cb11da1cac17881570de6144c31b877311162234013831305da05641ab8aa9157a044c28e8309223a05ba013c00b00121cac379832b0652000402a92c102e62a6c5418308803f18bc7da947b000603ec472810d01f6007c6bb840500d203e476f81c701a2184c52a401f821a0814a5280fb02a203241528b2521b2007c013813d01de05c4b0940418012083400b8029036e18dc25d818f02ae1dcc47682f10082078c1b1847f04ba0b9c1d48a35074a0ed49e08193021604a4029812480830024005800d031e055c10687f1036e18dc3798773116a043407980ed03b20ccc1b28193006219648ae8e7706562a4c42a803f94ee037a018c009036e07641b2838c805f07641b28e768053002425d8017031e055c3b988ed0356064c01481cb0c7a1cac106802b03c60d8c23f83b5078d00ae004818f02ae08343f881ab00a2072c0c9877301f604340228117006207640aa905510fe00ba014c0090356064c25d818f02ae1dcc47680c70c8e078c1b1816308fe08343f8825d0cf628e471f8d4d09fa21fc6bb814903b2055432582fd11b5005e0108009002e06dc0c781570ee623b417884bb0052078c1b1847f041a1fc412e802b039618d417383a915960e941da87cd00c2064c2a5803903b100ae004818f0012055c3f8847f0ee6036c0c9867b1472353427e887f005607641998365134100ae317817b2cce193a014c01700370434022811900c219240a680a4802f0084004806d002e0d8c0f181cb0356) (ReplayFast.packedGroup 5 0x106022f2c17a8001802200040018065000a00040018813002203ec02c810d008a054c03a89a50c9a07f401e40058006000402580d68007030c16080090436002c0048003002a003411681cb000a078c00881b7000e1bcc31b81570e56004c0ec833322ba2ad45468a910a86262c52e8b13001e42ac0a082cd034e064c0858427033e020410296b502c2083418780d501f2202456f807b0b9200ca009c00b0012000440d8007001a072c3958003002a078c00881b70de618dc4498db7041a0c3400981930a7e0f2454d84bb15060364166826f02d250e4284818280270004449801310c6206c0bb8fdf0259000e00480110002053c040800d039606dc35781d90c5e08149058471018651ec40d8015000e224c0018fdf09fe05d2006c00113ea002c0048157001a00440db80070de60004200833322ba2a4c6a0800503b22a4458981a7084e0834404879d0eea085c3b887a504722a5c4f18a77151a29746828689097200540f186370f8623b400b8193076a012432986430a8217ec3f3855504a629a424f89df0171005e000840100a60204b5a8205024a00ac18684e5024e12da006c0090016001400881b7000e1bcc31b8001029e020420082050666003406a867515222c4c0d384272d6a139418680532dfe092a006c2050002100404094ec800b002c0048015002206dc00386f30c6e000442580c30f0e224c47682f900260764199800503961abc395915d156a2a342a08a5d058e16b40848844800b002c004800d1282004400088931096004c199801501860be4476815710aa215c0f181b7000e1bcc31b804309760d8c002814f22ba0d5c54687750eee29ac4168f4c800b002400a80011126212c02183630976004c02980c305f223b43c381e3000e00440928005024e094c0d895d31b35005604580090436002c004800d0022005c0db80070de600540ec80191626069c5548333021a0dcc31b81570002255c02681cb05b61cac357820d156a0b34163915d1012150c0cf8a8d1526262c6a08a77258243e43d281cf075e00cc4ea85cb2136046a00cca910016002400881b7000e1bcc31b80010076014c199915d0cea053c06a91ba802f002c004810d000200440db80070de618dc4258e51112600ec47681d90666013402281cb05b623648da872b0d5e3b2455a8a8d0a82262c52e8ebb071e4b04163810b0b5a2c840d0400782220b04004811111da055c0088001002e001c0e580190326053c00d81d9066608340108009001a002c00881b703c60ed40248503101218d445a84bb06c611fc67783c7146a28e44138abf1bba29dc54296bd25ad006e3ad80008033))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466246 : (runProg 6 (evenMask 217) (s2466246,get4 s2466246 0) p2466246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h58 h64 h84 h108 h112 h117 h122 h123 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2659,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u112 Z778 112),Z3500,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1451,Z4019,Z1451,Z1451⟩,(R u7 Z1976 7)⟩,⟨⟨(R u7 Z287 7),Z2811,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z973,Z3670,Z973,Z973⟩,⟨Z1549,Z4093,Z1549,Z1549⟩,(R (R Z2166 u108 108) u122 122)⟩,⟨⟨Z468,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z468,Z468⟩,⟨Z1168,Z3861,Z1168,Z1168⟩,(R u65 Z1679 65),(R Z2353 u48 48)⟩,⟨⟨Z612,(R u64 Z3282 64),Z612,Z612⟩,⟨Z1341,Z3947,Z1341,Z1341⟩,Z1814,(R u121 (R u117 Z2519 117) 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2685,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z828 65),Z3547,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1478 u125 125),(R Z4037 u84 84),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2035 u48 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2840,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1045 117),Z3722,(R u117 Z1045 117),(R u117 Z1045 117)⟩,⟨Z1572,Z4113,Z1572,Z1572⟩,Z2211⟩,⟨⟨Z503,(R u64 Z3071 64),Z503,Z503⟩,⟨(R u57 Z1226 57),Z3891,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1716,Z2372⟩,⟨⟨(R u6 Z644 6),Z3335,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1373 u123 123),Z3965,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z1846 u108 108),(R Z2565 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u117 Z2747 117) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z868,Z3589,Z868,Z868⟩,⟨Z1502,Z4056,Z1502,Z1502⟩,(R u57 Z2080 57)⟩,⟨⟨(R u65 Z396 65),Z2875,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z3778,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R u64 Z1596 64),Z4134,(R u64 Z1596 64),(R u64 Z1596 64)⟩,Z2243⟩,⟨⟨Z533,(R u64 Z3173 64),Z533,Z533⟩,⟨Z1269,Z3911,Z1269,Z1269⟩,Z1746,(R u112 Z2412 112)⟩,⟨⟨(R u70 Z679 70),Z3386,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1389,Z3983,Z1389,Z1389⟩,(R u117 Z1890 117),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u117 Z2782 117),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z916,Z3629,Z916,Z916⟩,⟨Z1525,Z4075,Z1525,Z1525⟩,Z2122⟩,⟨⟨Z433,(R Z2910 u128 128),Z433,Z433⟩,⟨(R u7 Z1127 7),Z3823,(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨Z1634,Z4164,Z1634,Z1634⟩,Z2317⟩,⟨⟨(R Z576 u108 108),Z3237,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1306,Z3931,Z1306,Z1306⟩,Z1780,(R u112 Z2470 112)⟩,⟨⟨(R u71 Z723 71),Z3437,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1417,Z4001,Z1417,Z1417⟩,(R u70 Z1941 70),(R Z2642 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2663,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z792,Z3509,Z792,Z792⟩,⟨Z1456,Z4023,Z1456,Z1456⟩,(R u71 Z1988 71)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2815,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z977,Z3691,Z977,Z977⟩,⟨Z1558,Z4099,Z1558,Z1558⟩,Z2170⟩,⟨⟨Z473,(R u57 Z3003 57),Z473,Z473⟩,⟨Z1191,Z3866,Z1191,Z1191⟩,(R u65 Z1685 65),(R u112 Z2358 112)⟩,⟨⟨Z619,Z3319,Z619,Z619⟩,⟨Z1346,Z3951,Z1346,Z1346⟩,Z1821,(R u121 Z2528 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2696 u84 84),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z835 65),Z3564,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1482,(R Z4042 u84 84),Z1482,Z1482⟩,(R u112 Z2045 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u117 Z2845 117),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z3737,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1578,Z4119,Z1578,Z1578⟩,(R (R Z2220 u108 108) u123 123)⟩,⟨⟨Z510,(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),Z510,Z510⟩,⟨(R u57 Z1234 57),Z3898,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1724,Z2393⟩,⟨⟨(R u6 Z651 6),Z3351,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1377,Z3971,Z1377,Z1377⟩,(R Z1850 u108 108),Z2570⟩⟩,⟨⟨⟨Z161,(R (R u117 Z2752 117) u125 125),Z161,Z161⟩,⟨Z889,Z3598,Z889,Z889⟩,⟨Z1510,Z4061,Z1510,Z1510⟩,(R u121 Z2096 121)⟩,⟨⟨(R u65 Z405 65),Z2889,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z3784,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R u64 Z1607 64),Z4139,(R u64 Z1607 64),(R u64 Z1607 64)⟩,Z2297⟩,⟨⟨Z545,Z3204,Z545,Z545⟩,⟨Z1275,Z3915,Z1275,Z1275⟩,Z1752,(R u112 Z2416 112)⟩,⟨⟨(R u7 Z691 7),Z3408,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1393,Z3987,Z1393,Z1393⟩,Z1905,Z2615⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u117 Z2786 117),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z937,Z3644,Z937,Z937⟩,⟨Z1532,Z4079,Z1532,Z1532⟩,Z2130⟩,⟨⟨Z442,(R u57 Z2921 57),Z442,Z442⟩,⟨(R u71 Z1142 71),Z3828,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1638 u128 128),(R Z2326 u125 125)⟩,⟨⟨Z580,(R (R (R Z3260 u123 123) u125 125) u128 128),Z580,Z580⟩,⟨(R Z1317 u122 122),Z3935,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1789,(R (R u112 (R Z2484 u108 108) 112) u128 128)⟩,⟨⟨(R u71 Z730 71),Z3445,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1425 u84 84),Z4007,(R Z1425 u84 84),(R Z1425 u84 84)⟩,(R u70 Z1949 70),Z2647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2667,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z802 1),Z3515,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1462,Z4029,Z1462,Z1462⟩,(R u71 Z1997 71)⟩,⟨⟨(R u71 Z308 71),(R Z2830 u53 53),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1031,Z3710,Z1031,Z1031⟩,⟨Z1563,Z4103,Z1563,Z1563⟩,Z2185⟩,⟨⟨Z480,(R u57 Z3013 57),Z480,Z480⟩,⟨(R Z1210 u84 84),Z3875,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1696,Z2362⟩,⟨⟨(R Z628 u69 69),Z3323,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1351,Z3955,Z1351,Z1351⟩,Z1825,Z2541⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u117 Z2727 117),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z847,Z3570,Z847,Z847⟩,⟨Z1488,(R Z4047 u84 84),Z1488,Z1488⟩,Z2060⟩,⟨⟨Z368,Z2850,Z368,Z368⟩,⟨(R u6 Z1071 6),Z3749,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1583,Z4123,Z1583,Z1583⟩,Z2226⟩,⟨⟨Z519,(R u57 Z3106 57),Z519,Z519⟩,⟨(R u121 Z1251 121),Z3902,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1731,Z2398⟩,⟨⟨(R u70 Z664 70),Z3373,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1381,Z3975,Z1381,Z1381⟩,(R (R Z1876 u5 5) u53 53),Z2579⟩⟩,⟨⟨⟨(R Z188 u84 84),Z2766,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z897 u84 84),Z3609,(R Z897 u84 84),(R Z897 u84 84)⟩,⟨Z1514,Z4065,Z1514,Z1514⟩,(R u121 Z2104 121)⟩,⟨⟨(R u65 Z412 65),Z2897,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1110,Z3791,Z1110,Z1110⟩,⟨Z1616,Z4151,Z1616,Z1616⟩,Z2303⟩,⟨⟨Z552,(R (R Z3208 u125 125) u128 128),Z552,Z552⟩,⟨(R Z1291 u58 58),Z3919,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1768,Z2421⟩,⟨⟨(R u7 Z701 7),Z3417,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1402,Z3991,Z1402,Z1402⟩,(R u6 Z1920 6),Z2620⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2791,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z947 u84 84),Z3652,(R Z947 u84 84),(R Z947 u84 84)⟩,⟨Z1536,Z4084,Z1536,Z1536⟩,(R Z2140 u58 58)⟩,⟨⟨Z451,(R u57 Z2925 57),Z451,Z451⟩,⟨(R u71 Z1150 71),Z3837,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u1 Z1647 1),Z2334⟩,⟨⟨Z592,(R u64 Z3266 64),Z592,Z592⟩,⟨(R Z1321 u122 122),Z3939,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1797,Z2488⟩,⟨⟨Z751,Z3470,Z751,Z751⟩,⟨Z1431,Z4011,Z1431,Z1431⟩,Z1958,Z2651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2678,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z811 1),Z3522,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1471,(R Z4033 u84 84),Z1471,Z1471⟩,(R u71 Z2003 71)⟩,⟨⟨(R u71 Z312 71),(R u117 Z2836 117),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u117 Z1037 117),Z3716,(R u117 Z1037 117),(R u117 Z1037 117)⟩,⟨Z1567,Z4109,Z1567,Z1567⟩,Z2195⟩,⟨⟨Z493,(R u64 Z3057 64),Z493,Z493⟩,⟨Z1216,Z3881,Z1216,Z1216⟩,Z1705,(R u112 Z2367 112)⟩,⟨⟨Z633,Z3327,Z633,Z633⟩,⟨Z1365,Z3959,Z1365,Z1365⟩,Z1832,Z2557⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u117 Z2738 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z858,Z3577,Z858,Z858⟩,⟨Z1493,Z4051,Z1493,Z1493⟩,(R u57 Z2072 57)⟩,⟨⟨(R u1 Z379 1),(R u64 Z2868 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z3763,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1587,Z4129,Z1587,Z1587⟩,Z2233⟩,⟨⟨Z525,(R u57 Z3118 57),Z525,Z525⟩,⟨(R u121 Z1258 121),Z3907,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1742,(R Z2407 u48 48)⟩,⟨⟨(R u70 Z673 70),Z3380,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1385,Z3979,Z1385,Z1385⟩,Z1883,(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2776 u53 53),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z903,Z3616,Z903,Z903⟩,⟨Z1519,Z4070,Z1519,Z1519⟩,Z2112⟩,⟨⟨Z425,(R Z2906 u128 128),Z425,Z425⟩,⟨(R u7 Z1120 7),Z3816,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨Z1624,Z4156,Z1624,Z1624⟩,Z2309⟩,⟨⟨Z561,(R u64 Z3219 64),Z561,Z561⟩,⟨(R Z1295 u58 58),Z3925,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1774,Z2427⟩,⟨⟨(R u71 Z714 71),Z3427,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1408,Z3995,Z1408,Z1408⟩,(R u6 Z1925 6),Z2627⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2796,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z953,Z3658,Z953,Z953⟩,⟨Z1541,Z4089,Z1541,Z1541⟩,Z2150⟩,⟨⟨Z459,(R (R u57 Z2929 57) u58 58),Z459,Z459⟩,⟨(R u71 Z1156 71),Z3854,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u65 Z1670 65),Z2339⟩,⟨⟨(R Z602 u5 5),(R u64 Z3273 64),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1332,Z3943,Z1332,Z1332⟩,Z1803,(R u57 Z2502 57)⟩,⟨⟨Z771,Z3488,Z771,Z771⟩,⟨Z1444,(R Z4015 u84 84),Z1444,Z1444⟩,(R u7 Z1968 7),Z2655⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2660,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u112 Z781 112),Z3501,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1453,Z4020,Z1453,Z1453⟩,(R u7 Z1977 7)⟩,⟨⟨(R u7 Z295 7),Z2812,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z974,Z3680,Z974,Z974⟩,⟨Z1550,Z4095,Z1550,Z1550⟩,(R (R Z2167 u108 108) u122 122)⟩,⟨⟨Z469,(R u57 Z3000 57),Z469,Z469⟩,⟨Z1174,Z3862,Z1174,Z1174⟩,(R u65 Z1681 65),(R Z2355 u48 48)⟩,⟨⟨Z613,(R u64 (R Z3288 u48 48) 64),Z613,Z613⟩,⟨Z1342,Z3948,Z1342,Z1342⟩,Z1815,(R u121 Z2522 121)⟩⟩,⟨⟨⟨Z35,Z2687,Z35,Z35⟩,⟨(R u65 Z830 65),Z3548,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1479 u125 125),(R Z4038 u84 84),(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2040⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2841,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1048 117),Z3724,(R u117 Z1048 117),(R u117 Z1048 117)⟩,⟨Z1573,Z4114,Z1573,Z1573⟩,Z2214⟩,⟨⟨Z504,(R Z3076 u58 58),Z504,Z504⟩,⟨(R u57 Z1229 57),Z3895,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1720,Z2374⟩,⟨⟨(R u6 Z647 6),Z3337,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1374 u123 123),Z3966,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R Z1847 u108 108),(R Z2566 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u117 Z2748 117) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z876,Z3591,Z876,Z876⟩,⟨Z1505,Z4057,Z1505,Z1505⟩,(R u57 Z2081 57)⟩,⟨⟨(R u65 Z399 65),Z2882,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z3780,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨(R u64 Z1597 64),Z4136,(R u64 Z1597 64),(R u64 Z1597 64)⟩,Z2276⟩,⟨⟨Z534,(R u64 Z3174 64),Z534,Z534⟩,⟨Z1270,Z3912,Z1270,Z1270⟩,Z1748,(R u112 Z2413 112)⟩,⟨⟨Z682,Z3388,Z682,Z682⟩,⟨Z1390,Z3984,Z1390,Z1390⟩,(R u117 Z1892 117),Z2594⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u117 Z2783 117),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z919,Z3633,Z919,Z919⟩,⟨Z1526,Z4076,Z1526,Z1526⟩,Z2124⟩,⟨⟨Z434,(R Z2911 u128 128),Z434,Z434⟩,⟨(R u7 Z1129 7),Z3824,(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨(R Z1635 u128 128),Z4165,(R Z1635 u128 128),(R Z1635 u128 128)⟩,Z2320⟩,⟨⟨(R Z577 u108 108),Z3257,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1307,Z3932,Z1307,Z1307⟩,Z1783,(R u112 Z2476 112)⟩,⟨⟨(R u71 Z726 71),Z3439,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1420,Z4002,Z1420,Z1420⟩,(R u70 Z1944 70),Z2643⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2664,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z795 1),Z3510,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1457,Z4025,Z1457,Z1457⟩,(R u71 Z1991 71)⟩,⟨⟨(R u71 Z301 71),Z2823,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z3696,Z1004,Z1004⟩,⟨Z1559,Z4100,Z1559,Z1559⟩,Z2174⟩,⟨⟨Z474,(R u57 Z3010 57),Z474,Z474⟩,⟨Z1193,Z3868,Z1193,Z1193⟩,Z1687,(R u112 Z2359 112)⟩,⟨⟨Z622,Z3320,Z622,Z622⟩,⟨Z1347,Z3952,Z1347,Z1347⟩,Z1822,(R u121 Z2529 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2697 u84 84),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z837 65),Z3566,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1485,(R Z4044 u84 84),Z1485,Z1485⟩,(R u112 Z2048 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u117 Z2846 117),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z3739,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1579,Z4120,Z1579,Z1579⟩,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨Z512,(R (R (R Z3102 u108 108) u122 122) u123 123),Z512,Z512⟩,⟨(R u57 Z1235 57),Z3899,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1725,Z2394⟩,⟨⟨(R u6 Z653 6),Z3352,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1378,Z3972,Z1378,Z1378⟩,(R Z1851 u108 108),Z2571⟩⟩,⟨⟨⟨Z162,Z2753,Z162,Z162⟩,⟨(R Z892 u84 84),Z3599,(R Z892 u84 84),(R Z892 u84 84)⟩,⟨Z1511,Z4062,Z1511,Z1511⟩,(R u121 Z2098 121)⟩,⟨⟨(R u65 Z408 65),Z2891,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1102 70),Z3786,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1608,Z4147,Z1608,Z1608⟩,Z2299⟩,⟨⟨Z548,(R (R (R Z3205 u122 122) u125 125) u128 128),Z548,Z548⟩,⟨Z1277,Z3916,Z1277,Z1277⟩,Z1754,(R u112 Z2418 112)⟩,⟨⟨(R u7 Z694 7),Z3410,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1394,Z3988,Z1394,Z1394⟩,(R u6 Z1909 6),Z2616⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u117 Z2787 117),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z939,Z3645,Z939,Z939⟩,⟨Z1533,Z4080,Z1533,Z1533⟩,Z2132⟩,⟨⟨Z443,(R u57 Z2922 57),Z443,Z443⟩,⟨(R u71 Z1144 71),Z3830,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1639 u128 128),(R Z2327 u125 125)⟩,⟨⟨Z583,(R (R Z3262 u123 123) u128 128),Z583,Z583⟩,⟨(R Z1318 u122 122),Z3936,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1794,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u71 Z732 71),Z3446,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1426 u84 84),Z4008,(R Z1426 u84 84),(R Z1426 u84 84)⟩,(R u70 Z1950 70),Z2648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2674,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z804 1),Z3517,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1465,Z4030,Z1465,Z1465⟩,(R u71 Z1999 71)⟩,⟨⟨(R u71 Z309 71),(R u117 Z2833 117),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3712,Z1032,Z1032⟩,⟨Z1564,Z4104,Z1564,Z1564⟩,Z2191⟩,⟨⟨Z481,(R u57 Z3014 57),Z481,Z481⟩,⟨(R Z1212 u84 84),Z3876,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1699,Z2363⟩,⟨⟨(R Z630 u69 69),Z3324,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1353,Z3956,Z1353,Z1353⟩,Z1826,Z2547⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u117 Z2729 117),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z849,Z3572,Z849,Z849⟩,⟨Z1490,Z4048,Z1490,Z1490⟩,Z2064⟩,⟨⟨(R u1 Z370 1),Z2857,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z3754,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1584,Z4125,Z1584,Z1584⟩,Z2227⟩,⟨⟨Z521,(R u57 Z3111 57),Z521,Z521⟩,⟨(R u121 Z1252 121),Z3904,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1733,Z2399⟩,⟨⟨(R u70 Z667 70),Z3375,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1382,Z3976,Z1382,Z1382⟩,Z1879,Z2580⟩⟩,⟨⟨⟨(R Z190 u84 84),Z2768,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z898,Z3610,Z898,Z898⟩,⟨Z1516,Z4066,Z1516,Z1516⟩,(R u121 Z2106 121)⟩,⟨⟨Z417,Z2898,Z417,Z417⟩,⟨(R u7 Z1113 7),Z3792,(R u7 Z1113 7),(R u7 Z1113 7)⟩,⟨Z1618,Z4152,Z1618,Z1618⟩,Z2304⟩,⟨⟨Z553,(R (R Z3209 u122 122) u125 125),Z553,Z553⟩,⟨(R Z1292 u58 58),Z3920,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1769,Z2422⟩,⟨⟨(R u7 Z703 7),Z3422,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1404,Z3992,Z1404,Z1404⟩,(R u6 Z1921 6),Z2621⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2792,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z948 u84 84),Z3653,(R Z948 u84 84),(R Z948 u84 84)⟩,⟨Z1538,Z4086,Z1538,Z1538⟩,(R Z2141 u58 58)⟩,⟨⟨Z453,(R u57 Z2926 57),Z453,Z453⟩,⟨(R u71 Z1152 71),Z3839,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u1 Z1650 1),Z2335⟩,⟨⟨Z596,(R u64 Z3268 64),Z596,Z596⟩,⟨Z1322,Z3940,Z1322,Z1322⟩,Z1798,(R u57 Z2490 57)⟩,⟨⟨(R Z761 u48 48),Z3471,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1434,Z4012,Z1434,Z1434⟩,(R u7 Z1962 7),Z2652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2679,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z821 65),Z3524,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1475,(R Z4034 u84 84),Z1475,Z1475⟩,(R u71 Z2004 71)⟩,⟨⟨(R u71 Z313 71),Z2837,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1039 117),Z3718,(R u117 Z1039 117),(R u117 Z1039 117)⟩,⟨Z1569,Z4110,Z1569,Z1569⟩,Z2196⟩,⟨⟨Z495,(R u64 Z3058 64),Z495,Z495⟩,⟨(R u57 Z1220 57),Z3882,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1707,(R u112 Z2368 112)⟩,⟨⟨(R u6 Z635 6),Z3328,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1370 u123 123),Z3960,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1837,Z2560⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u117 Z2739 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z860,Z3578,Z860,Z860⟩,⟨Z1494,Z4052,Z1494,Z1494⟩,(R u57 Z2074 57)⟩,⟨⟨(R u1 Z382 1),(R u64 Z2870 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1086 70),Z3774,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1589,Z4130,Z1589,Z1589⟩,Z2237⟩,⟨⟨Z526,(R u57 Z3124 57),Z526,Z526⟩,⟨(R u121 Z1260 121),Z3908,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1743,(R u112 Z2409 112)⟩,⟨⟨(R u70 Z674 70),Z3382,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1386,Z3980,Z1386,Z1386⟩,(R u117 Z1884 117),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2777 u53 53),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z905,Z3617,Z905,Z905⟩,⟨Z1520,Z4071,Z1520,Z1520⟩,Z2117⟩,⟨⟨Z427,(R Z2907 u128 128),Z427,Z427⟩,⟨(R u7 Z1122 7),Z3817,(R u7 Z1122 7),(R u7 Z1122 7)⟩,⟨Z1625,Z4157,Z1625,Z1625⟩,Z2311⟩,⟨⟨Z565,(R u64 Z3220 64),Z565,Z565⟩,⟨Z1296,Z3926,Z1296,Z1296⟩,Z1775,Z2434⟩,⟨⟨(R u71 Z717 71),Z3432,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1411,Z3996,Z1411,Z1411⟩,(R u70 Z1935 70),Z2630⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2797,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z955,Z3660,Z955,Z955⟩,⟨Z1545,Z4090,Z1545,Z1545⟩,Z2152⟩,⟨⟨Z460,(R u121 Z2942 121),Z460,Z460⟩,⟨Z1158,Z3858,Z1158,Z1158⟩,(R u65 Z1673 65),Z2346⟩,⟨⟨Z607,(R u64 Z3275 64),Z607,Z607⟩,⟨Z1334,Z3944,Z1334,Z1334⟩,Z1804,(R u57 Z2503 57)⟩,⟨⟨(R u112 Z772 112),Z3491,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1445,Z4016,Z1445,Z1445⟩,(R u7 Z1971 7),Z2656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2661,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u112 Z784 112),Z3503,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1454,Z4021,Z1454,Z1454⟩,(R u7 Z1978 7)⟩,⟨⟨(R u7 Z296 7),Z2813,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z975,Z3689,Z975,Z975⟩,⟨Z1552,Z4096,Z1552,Z1552⟩,(R Z2168 u122 122)⟩,⟨⟨Z471,(R u57 Z3001 57),Z471,Z471⟩,⟨Z1181,Z3863,Z1181,Z1181⟩,(R u65 Z1682 65),(R u112 Z2356 112)⟩,⟨⟨Z616,Z3317,Z616,Z616⟩,⟨Z1344,Z3949,Z1344,Z1344⟩,Z1817,(R u121 Z2523 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2690,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z832 65),Z3550,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1480 u125 125),(R Z4039 u84 84),(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u112 Z2042 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u117 Z2843 117),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z3733,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1575,Z4116,Z1575,Z1575⟩,(R (R Z2217 u108 108) u123 123)⟩,⟨⟨Z506,(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),Z506,Z506⟩,⟨(R u57 Z1231 57),Z3896,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1721,Z2380⟩,⟨⟨(R u6 Z648 6),Z3339,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1375,Z3967,Z1375,Z1375⟩,Z1848,(R Z2567 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u117 Z2750 117) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z878,Z3593,Z878,Z878⟩,⟨Z1508,Z4059,Z1508,Z1508⟩,(R u57 Z2083 57)⟩,⟨⟨(R u65 Z402 65),Z2886,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1097 70),Z3782,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1601,Z4137,Z1601,Z1601⟩,Z2280⟩,⟨⟨Z536,Z3178,Z536,Z536⟩,⟨Z1271,Z3913,Z1271,Z1271⟩,Z1749,(R u112 Z2414 112)⟩,⟨⟨Z686,Z3390,Z686,Z686⟩,⟨Z1391,Z3985,Z1391,Z1391⟩,(R u117 Z1895 117),Z2597⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u117 Z2784 117),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z924,Z3641,Z924,Z924⟩,⟨Z1528,Z4077,Z1528,Z1528⟩,Z2126⟩,⟨⟨Z437,(R u57 Z2919 57),Z437,Z437⟩,⟨(R u7 Z1130 7),Z3825,(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨(R Z1636 u128 128),Z4166,(R Z1636 u128 128),(R Z1636 u128 128)⟩,(R Z2323 u125 125)⟩,⟨⟨(R Z578 u108 108),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1309,Z3933,Z1309,Z1309⟩,Z1784,(R (R u112 (R Z2482 u108 108) 112) u128 128)⟩,⟨⟨(R u71 Z727 71),Z3441,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1422 u84 84),Z4003,(R Z1422 u84 84),(R Z1422 u84 84)⟩,(R u70 Z1946 70),(R Z2644 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2665,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z798 1),Z3512,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1459,Z4026,Z1459,Z1459⟩,(R u71 Z1993 71)⟩,⟨⟨(R u71 Z302 71),Z2824,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z3707,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1561,Z4101,Z1561,Z1561⟩,Z2177⟩,⟨⟨Z477,(R u57 Z3011 57),Z477,Z477⟩,⟨Z1198,Z3873,Z1198,Z1198⟩,Z1693,Z2360⟩,⟨⟨Z625,Z3321,Z625,Z625⟩,⟨Z1348,Z3953,Z1348,Z1348⟩,Z1823,(R u121 (R u117 Z2531 117) 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2698 u84 84),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z840,Z3568,Z840,Z840⟩,⟨Z1486,(R Z4045 u84 84),Z1486,Z1486⟩,(R u112 Z2051 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u117 Z2847 117),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z3743,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1581,Z4121,Z1581,Z1581⟩,(R Z2222 u123 123)⟩,⟨⟨Z513,(R (R (R Z3103 u108 108) u123 123) u128 128),Z513,Z513⟩,⟨(R u121 Z1246 121),Z3900,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1727,Z2395⟩,⟨⟨Z656,Z3353,Z656,Z656⟩,⟨Z1379,Z3973,Z1379,Z1379⟩,Z1852,Z2573⟩⟩,⟨⟨⟨Z163,Z2764,Z163,Z163⟩,⟨(R Z894 u84 84),Z3602,(R Z894 u84 84),(R Z894 u84 84)⟩,⟨Z1512,Z4063,Z1512,Z1512⟩,(R u121 Z2100 121)⟩,⟨⟨(R u65 Z409 65),Z2892,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1103 70),Z3787,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1614,Z4149,Z1614,Z1614⟩,Z2301⟩,⟨⟨Z550,(R (R (R Z3206 u122 122) u125 125) u128 128),Z550,Z550⟩,⟨Z1283,Z3917,Z1283,Z1283⟩,Z1760,Z2419⟩,⟨⟨(R u7 Z695 7),Z3412,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1395,Z3989,Z1395,Z1395⟩,(R u6 Z1915 6),Z2618⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u117 Z2788 117),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z942,Z3647,Z942,Z942⟩,⟨Z1534,Z4081,Z1534,Z1534⟩,Z2135⟩,⟨⟨Z448,(R u57 Z2923 57),Z448,Z448⟩,⟨(R u71 Z1146 71),Z3833,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1640,(R Z2328 u125 125)⟩,⟨⟨Z586,(R (R Z3263 u123 123) u125 125),Z586,Z586⟩,⟨(R Z1319 u122 122),Z3937,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1795,(R (R u112 (R Z2486 u108 108) 112) u128 128)⟩,⟨⟨Z735,Z3454,Z735,Z735⟩,⟨(R Z1427 u84 84),Z4009,(R Z1427 u84 84),(R Z1427 u84 84)⟩,(R u70 Z1951 70),Z2649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z806 1),Z3519,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1466,Z4031,Z1466,Z1466⟩,(R u71 Z2000 71)⟩,⟨⟨(R u71 Z310 71),(R u117 Z2834 117),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u117 Z1034 117),Z3713,(R u117 Z1034 117),(R u117 Z1034 117)⟩,⟨Z1565,Z4106,Z1565,Z1565⟩,Z2193⟩,⟨⟨Z484,(R u57 Z3015 57),Z484,Z484⟩,⟨(R Z1214 u84 84),Z3877,(R Z1214 u84 84),(R Z1214 u84 84)⟩,Z1701,Z2365⟩,⟨⟨(R Z631 u69 69),Z3325,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1354,Z3957,Z1354,Z1354⟩,Z1828,Z2548⟩⟩,⟨⟨⟨Z88,(R u117 Z2730 117),Z88,Z88⟩,⟨Z854,Z3574,Z854,Z854⟩,⟨Z1491,Z4049,Z1491,Z1491⟩,(R u57 Z2067 57)⟩,⟨⟨(R u1 Z373 1),Z2859,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z3756,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1585,Z4126,Z1585,Z1585⟩,Z2231⟩,⟨⟨Z522,(R u57 Z3112 57),Z522,Z522⟩,⟨(R u121 Z1255 121),(R Z3905 u84 84),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1736,Z2401⟩,⟨⟨(R u70 Z668 70),Z3376,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1383,Z3977,Z1383,Z1383⟩,Z1880,Z2583⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2770,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z900,Z3613,Z900,Z900⟩,⟨Z1517,Z4067,Z1517,Z1517⟩,(R u121 Z2107 121)⟩,⟨⟨Z421,Z2901,Z421,Z421⟩,⟨(R u7 Z1116 7),Z3810,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨Z1619,Z4154,Z1619,Z1619⟩,Z2306⟩,⟨⟨Z556,(R (R Z3210 u122 122) u128 128),Z556,Z556⟩,⟨(R Z1293 u58 58),Z3921,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1772,Z2424⟩,⟨⟨(R u7 Z704 7),Z3424,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1405,Z3993,Z1405,Z1405⟩,(R u6 Z1923 6),Z2623⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2793,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z949 u84 84),Z3654,(R Z949 u84 84),(R Z949 u84 84)⟩,⟨Z1539,Z4087,Z1539,Z1539⟩,(R Z2142 u58 58)⟩,⟨⟨Z454,(R u57 Z2927 57),Z454,Z454⟩,⟨(R u71 Z1153 71),Z3840,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u1 Z1659 1),Z2336⟩,⟨⟨Z599,(R u64 Z3269 64),Z599,Z599⟩,⟨Z1328,Z3941,Z1328,Z1328⟩,Z1799,(R u57 Z2496 57)⟩,⟨⟨(R Z763 u48 48),Z3472,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1436,Z4013,Z1436,Z1436⟩,(R u7 Z1965 7),Z2653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2681,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z824 65),Z3545,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1476 u125 125),(R Z4035 u84 84),(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2005⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2838,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3719,Z1041,Z1041⟩,⟨Z1570,Z4111,Z1570,Z1570⟩,Z2207⟩,⟨⟨Z496,(R u64 Z3059 64),Z496,Z496⟩,⟨(R u57 Z1223 57),Z3883,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1710,(R u112 Z2369 112)⟩,⟨⟨(R u6 Z638 6),Z3331,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1371 u123 123),Z3961,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1841,(R Z2562 u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u117 Z2742 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z863,Z3579,Z863,Z863⟩,⟨Z1499,Z4053,Z1499,Z1499⟩,(R u57 Z2076 57)⟩,⟨⟨(R u1 Z386 1),(R u64 Z2873 64),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1089 70),Z3775,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R u64 Z1591 64),Z4131,(R u64 Z1591 64),(R u64 Z1591 64)⟩,Z2238⟩,⟨⟨Z527,Z3158,Z527,Z527⟩,⟨(R u121 Z1261 121),Z3909,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1744,(R u112 Z2410 112)⟩,⟨⟨(R u70 Z676 70),Z3384,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1387,(R Z3981 u84 84),Z1387,Z1387⟩,(R u117 Z1886 117),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u117 Z2780 117),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z907,Z3620,Z907,Z907⟩,⟨Z1522,Z4073,Z1522,Z1522⟩,Z2119⟩,⟨⟨Z428,Z2908,Z428,Z428⟩,⟨(R u7 Z1124 7),Z3820,(R u7 Z1124 7),(R u7 Z1124 7)⟩,⟨Z1627,Z4162,Z1627,Z1627⟩,Z2313⟩,⟨⟨Z574,(R u64 Z3221 64),Z574,Z574⟩,⟨Z1298,Z3927,Z1298,Z1298⟩,Z1777,(R u112 Z2463 112)⟩,⟨⟨(R u71 Z720 71),Z3433,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1413,Z3997,Z1413,Z1413⟩,(R u70 Z1938 70),Z2636⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2805,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z959,Z3661,Z959,Z959⟩,⟨Z1546,Z4091,Z1546,Z1546⟩,Z2161⟩,⟨⟨Z463,(R u121 Z2943 121),Z463,Z463⟩,⟨Z1163,Z3859,Z1163,Z1163⟩,(R u65 Z1675 65),Z2348⟩,⟨⟨Z609,(R u64 Z3277 64),Z609,Z609⟩,⟨Z1336,(R Z3945 u84 84),Z1336,Z1336⟩,Z1806,(R Z2511 u53 53)⟩,⟨⟨(R u112 Z775 112),Z3495,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1449,Z4017,Z1449,Z1449⟩,(R u7 Z1973 7),Z2657⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2662,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z786,Z3508,Z786,Z786⟩,⟨Z1455,Z4022,Z1455,Z1455⟩,Z1979⟩,⟨⟨(R u7 Z297 7),Z2814,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z976,Z3690,Z976,Z976⟩,⟨Z1553,Z4098,Z1553,Z1553⟩,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨Z472,(R u57 Z3002 57),Z472,Z472⟩,⟨Z1187,Z3864,Z1187,Z1187⟩,(R u65 Z1684 65),(R u112 Z2357 112)⟩,⟨⟨Z618,Z3318,Z618,Z618⟩,⟨Z1345,Z3950,Z1345,Z1345⟩,Z1820,(R u121 (R u117 Z2525 117) 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2695 u84 84),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z834 65),Z3563,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1481,(R Z4041 u84 84),Z1481,Z1481⟩,Z2043⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u117 Z2844 117),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3735,Z1057,Z1057⟩,⟨Z1576,Z4117,Z1576,Z1576⟩,(R (R Z2219 u108 108) u123 123)⟩,⟨⟨Z507,(R (R (R Z3100 u122 122) u123 123) u128 128),Z507,Z507⟩,⟨(R u57 Z1232 57),Z3897,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1722,Z2382⟩,⟨⟨(R u6 Z650 6),Z3341,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1376,Z3968,Z1376,Z1376⟩,(R Z1849 u108 108),Z2568⟩⟩,⟨⟨⟨Z141,(R (R u117 Z2751 117) u125 125),Z141,Z141⟩,⟨Z880,Z3596,Z880,Z880⟩,⟨Z1509,Z4060,Z1509,Z1509⟩,(R u121 Z2093 121)⟩,⟨⟨(R u65 Z403 65),Z2888,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1099 70),Z3783,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨(R u64 Z1603 64),Z4138,(R u64 Z1603 64),(R u64 Z1603 64)⟩,Z2289⟩,⟨⟨Z537,(R Z3183 u58 58),Z537,Z537⟩,⟨Z1272,Z3914,Z1272,Z1272⟩,Z1751,(R u112 Z2415 112)⟩,⟨⟨(R u7 Z688 7),Z3403,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1392,Z3986,Z1392,Z1392⟩,(R Z1900 u69 69),Z2610⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u117 Z2785 117),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z935,Z3642,Z935,Z935⟩,⟨Z1531,Z4078,Z1531,Z1531⟩,Z2128⟩,⟨⟨Z440,(R u57 Z2920 57),Z440,Z440⟩,⟨(R u71 Z1139 71),Z3827,(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨(R Z1637 u128 128),Z4167,(R Z1637 u128 128),(R Z1637 u128 128)⟩,(R Z2325 u125 125)⟩,⟨⟨(R Z579 u108 108),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1312,Z3934,Z1312,Z1312⟩,Z1786,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u71 Z729 71),Z3443,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1423 u84 84),Z4004,(R Z1423 u84 84),(R Z1423 u84 84)⟩,(R u70 Z1947 70),(R Z2646 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2666,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z800 1),Z3514,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1460,Z4028,Z1460,Z1460⟩,(R u71 Z1994 71)⟩,⟨⟨(R u71 Z303 71),(R Z2829 u53 53),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3708,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,⟨Z1562,Z4102,Z1562,Z1562⟩,Z2179⟩,⟨⟨Z478,(R u57 Z3012 57),Z478,Z478⟩,⟨Z1204,Z3874,Z1204,Z1204⟩,Z1695,Z2361⟩,⟨⟨(R Z627 u69 69),Z3322,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1349,Z3954,Z1349,Z1349⟩,Z1824,(R u121 (R u117 Z2532 117) 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2699 u84 84),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z845,Z3569,Z845,Z845⟩,⟨Z1487,(R Z4046 u84 84),Z1487,Z1487⟩,(R u112 Z2054 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2849,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z3746,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1582,Z4122,Z1582,Z1582⟩,Z2225⟩,⟨⟨Z516,(R (R (R Z3104 u108 108) u122 122) u128 128),Z516,Z516⟩,⟨(R u121 Z1249 121),Z3901,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1730,Z2396⟩,⟨⟨(R u70 Z661 70),Z3372,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1380,Z3974,Z1380,Z1380⟩,(R (R Z1875 u5 5) u53 53),Z2577⟩⟩,⟨⟨⟨Z164,Z2765,Z164,Z164⟩,⟨(R Z895 u84 84),Z3606,(R Z895 u84 84),(R Z895 u84 84)⟩,⟨Z1513,Z4064,Z1513,Z1513⟩,(R u121 Z2102 121)⟩,⟨⟨(R u65 Z411 65),Z2895,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1105,Z3789,Z1105,Z1105⟩,⟨Z1615,Z4150,Z1615,Z1615⟩,Z2302⟩,⟨⟨Z551,(R (R (R Z3207 u122 122) u125 125) u128 128),Z551,Z551⟩,⟨Z1290,Z3918,Z1290,Z1290⟩,Z1763,Z2420⟩,⟨⟨(R u7 Z697 7),Z3415,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1400,Z3990,Z1400,Z1400⟩,(R u6 Z1918 6),Z2619⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2790,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z945 u84 84),Z3651,(R Z945 u84 84),(R Z945 u84 84)⟩,⟨Z1535,Z4083,Z1535,Z1535⟩,(R Z2138 u58 58)⟩,⟨⟨Z450,(R u57 Z2924 57),Z450,Z450⟩,⟨(R u71 Z1148 71),Z3835,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u1 Z1644 1),Z2329⟩,⟨⟨Z590,(R u64 Z3265 64),Z590,Z590⟩,⟨(R Z1320 u122 122),Z3938,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1796,(R (R u112 (R Z2487 u108 108) 112) u128 128)⟩,⟨⟨Z739,Z3469,Z739,Z739⟩,⟨Z1428,Z4010,Z1428,Z1428⟩,Z1952,Z2650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2676,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z808 1),Z3521,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1468,(R Z4032 u84 84),Z1468,Z1468⟩,(R u71 Z2002 71)⟩,⟨⟨(R u71 Z311 71),(R u117 Z2835 117),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3715,Z1035,Z1035⟩,⟨Z1566,Z4107,Z1566,Z1566⟩,Z2194⟩,⟨⟨Z490,Z3052,Z490,Z490⟩,⟨(R Z1215 u84 84),Z3880,(R Z1215 u84 84),(R Z1215 u84 84)⟩,Z1704,(R u112 Z2366 112)⟩,⟨⟨(R Z632 u69 69),Z3326,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1356,Z3958,Z1356,Z1356⟩,Z1831,Z2551⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u117 Z2736 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z856,Z3575,Z856,Z856⟩,⟨Z1492,Z4050,Z1492,Z1492⟩,(R u57 Z2070 57)⟩,⟨⟨(R u1 Z376 1),(R u64 Z2861 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z3757,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1586,Z4128,Z1586,Z1586⟩,Z2232⟩,⟨⟨Z524,(R u57 Z3117 57),Z524,Z524⟩,⟨(R u121 Z1257 121),(R Z3906 u84 84),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1741,(R Z2404 u48 48)⟩,⟨⟨(R u70 Z670 70),Z3378,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1384,Z3978,Z1384,Z1384⟩,(R u117 Z1881 117),Z2586⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2771,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z902,Z3615,Z902,Z902⟩,⟨Z1518,Z4068,Z1518,Z1518⟩,(R u121 Z2109 121)⟩,⟨⟨Z424,Z2904,Z424,Z424⟩,⟨(R u7 Z1118 7),Z3813,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨Z1621,Z4155,Z1621,Z1621⟩,Z2307⟩,⟨⟨Z559,Z3211,Z559,Z559⟩,⟨(R Z1294 u58 58),Z3922,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1773,Z2425⟩,⟨⟨(R u7 Z706 7),Z3425,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1407,Z3994,Z1407,Z1407⟩,(R u6 Z1924 6),Z2626⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2794,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z950,Z3656,Z950,Z950⟩,⟨Z1540,Z4088,Z1540,Z1540⟩,(R Z2143 u58 58)⟩,⟨⟨Z457,(R u57 Z2928 57),Z457,Z457⟩,⟨(R u71 Z1155 71),Z3841,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1661,Z2337⟩,⟨⟨(R Z601 u5 5),(R u64 Z3271 64),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1330,Z3942,Z1330,Z1330⟩,Z1801,(R u57 Z2497 57)⟩,⟨⟨(R u112 Z769 112),Z3473,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1440,Z4014,Z1440,Z1440⟩,(R u7 Z1967 7),Z2654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2684,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z826 65),Z3546,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1477 u125 125),(R Z4036 u84 84),(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2011⟩,⟨⟨Z315,Z2839,Z315,Z315⟩,⟨(R u117 Z1043 117),Z3721,(R u117 Z1043 117),(R u117 Z1043 117)⟩,⟨Z1571,Z4112,Z1571,Z1571⟩,Z2209⟩,⟨⟨Z500,(R u64 Z3069 64),Z500,Z500⟩,⟨(R u57 Z1225 57),Z3888,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1715,(R u112 Z2371 112)⟩,⟨⟨(R u6 Z641 6),Z3333,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1372 u123 123),Z3962,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1844,(R Z2563 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u117 Z2745 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z866,Z3582,Z866,Z866⟩,⟨Z1500,Z4054,Z1500,Z1500⟩,(R u57 Z2078 57)⟩,⟨⟨Z391,(R u64 Z2874 64),Z391,Z391⟩,⟨(R u70 Z1091 70),Z3776,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1595,Z4133,Z1595,Z1595⟩,Z2239⟩,⟨⟨Z529,(R u64 Z3172 64),Z529,Z529⟩,⟨Z1263,Z3910,Z1263,Z1263⟩,Z1745,(R u112 Z2411 112)⟩,⟨⟨(R u70 Z677 70),Z3385,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1388,(R Z3982 u84 84),Z1388,Z1388⟩,Z1889,(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u117 Z2781 117),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z913,Z3627,Z913,Z913⟩,⟨Z1523,Z4074,Z1523,Z1523⟩,Z2121⟩,⟨⟨Z431,(R Z2909 u128 128),Z431,Z431⟩,⟨(R u7 Z1126 7),Z3821,(R u7 Z1126 7),(R u7 Z1126 7)⟩,⟨Z1630,Z4163,Z1630,Z1630⟩,Z2315⟩,⟨⟨(R Z575 u108 108),Z3226,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1301,Z3928,Z1301,Z1301⟩,Z1778,(R u112 Z2465 112)⟩,⟨⟨(R u71 Z721 71),Z3436,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1414,Z3998,Z1414,Z1414⟩,(R u70 Z1940 70),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2806,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z972,Z3665,Z972,Z972⟩,⟨Z1547,Z4092,Z1547,Z1547⟩,(R (R Z2164 u108 108) u122 122)⟩,⟨⟨Z466,(R u121 Z2944 121),Z466,Z466⟩,⟨Z1164,Z3860,Z1164,Z1164⟩,(R u65 Z1676 65),(R Z2351 u48 48)⟩,⟨⟨Z610,(R u64 Z3279 64),Z610,Z610⟩,⟨Z1339,(R Z3946 u84 84),Z1339,Z1339⟩,Z1808,(R u121 Z2516 121)⟩,⟨⟨Z777,Z3498,Z777,Z777⟩,⟨Z1450,Z4018,Z1450,Z1450⟩,(R u7 Z1974 7),Z2658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
