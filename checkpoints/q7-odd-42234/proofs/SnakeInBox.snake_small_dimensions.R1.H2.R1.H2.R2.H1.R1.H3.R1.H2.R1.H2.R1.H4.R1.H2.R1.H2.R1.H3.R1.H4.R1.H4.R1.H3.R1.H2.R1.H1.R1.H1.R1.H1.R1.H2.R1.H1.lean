import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2457314 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (lf 15906250925) (lf 14966972615) (lf 110016382146554406048989228)) (node (node (lf 118208171548823) (lf 139650057355316) (lf 118208171548823) (lf 118208171548823)) (lf 855785096552431766) (lf 123709622509769) (lf 679987)) (node (node (lf 2214846487) (lf 139652339056726) (lf 2214846487) (lf 2214846487)) (lf 105015911309487) (lf 69825498701903) (lf 3227907)) (node (lf 56628540203047) (lf 12101532530700077023300) (lf 130857454854310) (lf 3350935))) (node (node (node (lf 1679517) (lf 3473791) (lf 1679517) (lf 1679517)) (lf 11745452199) (lf 123709085556937) (lf 62129856929839)) (node (node (lf 101715631349911) (lf 116560715481146) (lf 101715631349911) (lf 101715631349911)) (lf 101717107974297) (lf 1794139) (lf 991288)) (node (node (lf 12819095703) (lf 126459138850916) (lf 12819095703) (lf 12819095703)) (lf 6644359235) (lf 122610245099679) (lf 3162383)) (node (lf 26940786663461) (lf 8560262142083443753096) (lf 62129454227497) (lf 3342673))) (node (node (node (lf 10134659219) (lf 131951596797976) (lf 10134659219) (lf 10134659219)) (lf 131953275027624) (lf 51132995624981) (lf 132507192058031)) (node (node (lf 102815008792731) (lf 2031736) (lf 102815008792731) (lf 102815008792731)) (lf 11584825526706189451290) (lf 53332555817045) (lf 2072813)) (node (node (lf 6644080675) (lf 138554572243056) (lf 6644080675) (lf 6644080675)) (lf 112713432342723) (lf 15101304993) (lf 3244315)) (node (lf 8560118009301034107016) (lf 5167996997) (lf 136904835915945) (lf 3318163))) (node (node (node (lf 117108525670547) (lf 136350717116456) (lf 117108525670547) (lf 117108525670547)) (lf 11363464594523139899412) (lf 1761367) (lf 13577312605488510992432)) (node (node (lf 4093911069) (lf 123159530176596) (lf 4093911069) (lf 4093911069)) (lf 11658617006051033448476) (lf 123709890977949) (lf 17114833121)) (node (lf 99517145063587) (lf 113812943986883) (lf 13134550210374361710628) (lf 3211569)) (node (lf 1053944579064430763) (lf 15906611405) (lf 130857723322538) (lf 3424615)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 8707709976289488486564) (lf 1712209) (lf 130307900350637)) (node (node (lf 118209782210711) (lf 116560447045686) (lf 118209782210711) (lf 118209782210711)) (lf 31339772813337) (lf 119311441666201) (lf 2040021)) (node (node (lf 4228112411) (lf 128657491050586) (lf 4228112411) (lf 4228112411)) (lf 140200551866527) (lf 69825364451359) (lf 3350935)) (node (lf 127004935774371) (lf 128106595147973) (lf 1908841) (lf 3342661))) (node (node (node (lf 647199) (lf 98966247473176) (lf 647199) (lf 647199)) (lf 16040452263) (lf 1080978823360118984) (lf 69826572574799)) (node (node (lf 6789122479188201341064) (lf 136351925076026) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297241) (lf 12765570287955625000986) (lf 2040025)) (node (node (lf 1318945) (lf 138553766936676) (lf 1318945) (lf 1318945)) (lf 13624729795) (lf 140202699579551) (lf 3293455)) (node (lf 89464347826477860678565896) (lf 120410416455883) (lf 66528037642313) (lf 3473749))) (node (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 1531270608053633044) (lf 131407411994831)) (node (node (lf 120409073885339) (lf 117661166649416) (lf 120409073885339) (lf 120409073885339)) (lf 104466222637210) (lf 68725718605901) (lf 2089087)) (node (node (lf 11476967587) (lf 139654889193596) (lf 11476967587) (lf 11476967587)) (lf 125907840344261) (lf 7181475939) (lf 3227941)) (node (lf 96218878664867) (lf 7315529805) (lf 136905372803273) (lf 3490145))) (node (node (node (lf 954862087519248530) (lf 1474612) (lf 954862087519248530) (lf 954862087519248530)) (lf 1499191) (lf 1540278906820018198) (lf 16175194349)) (node (node (lf 6241624093) (lf 131955623329876) (lf 6241624093) (lf 6241624093)) (lf 139100906021021) (lf 139103053766861) (lf 16980582641)) (node (lf 125906229469349) (lf 127007486189767) (lf 1062977070777794724) (lf 3473717)) (node (lf 7315234859) (lf 7449747535) (lf 1941613) (lf 3342701)))) (node (node (node (node (lf 110512261243017) (lf 3441021) (lf 110512261243017) (lf 110512261243017)) (lf 4228243499) (lf 62127843418185) (lf 132507057823917)) (node (node (lf 963870386419851410) (lf 125356540198966) (lf 963870386419851410) (lf 963870386419851410)) (lf 66524279136281) (lf 123709622493337) (lf 2072757)) (node (node (lf 6375858207) (lf 139652607492186) (lf 6375858207) (lf 6375858207)) (lf 1144019321196298414) (lf 123710025195727) (lf 3514795)) (node (lf 100617059360931) (lf 119310502125705) (lf 57731273498665) (lf 3424585))) (node (node (node (lf 1695903) (lf 109961363914776) (lf 1695903) (lf 1695903)) (lf 62125695672361) (lf 5704933443) (lf 69826438291503)) (node (node (lf 7969822190145161576584) (lf 1736788) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614182553) (lf 121510733373595) (lf 16712016089)) (node (node (lf 88521357631641) (lf 136354877866086) (lf 88521357631641) (lf 88521357631641)) (lf 55530505150531) (lf 1843297) (lf 3227925)) (node (lf 97318121824393) (lf 129207314784459) (lf 132506789404901) (lf 3424599))) (node (node (node (lf 29139004497941) (lf 116559507521576) (lf 29139004497941) (lf 29139004497941)) (lf 3959840803) (lf 14832836821) (lf 140203773452495)) (node (node (lf 120409073868947) (lf 126457259802696) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 53332555767837) (lf 210015244501054)) (node (lf 29139809902627) (lf 1026937276964839618) (lf 6913024067) (lf 3424553)) (node (lf 129204227498147) (lf 14027432139) (lf 1925227) (lf 3228003))) (node (node (node (lf 47830836371475) (lf 119858847760436) (lf 47830836371475) (lf 47830836371475)) (lf 11437260579666835947542) (lf 122060287959238) (lf 16175177961)) (node (node (lf 14832345243) (lf 119861129461846) (lf 14832345243) (lf 14832345243)) (lf 1135011022027194524) (lf 9298167940976408625308) (lf 139654890193136)) (node (lf 1026919682631049378) (lf 127008023044291) (lf 13208364209916567371846) (lf 3506487)) (node (lf 7315234853) (lf 7449862223) (lf 68726792478765) (lf 3408241)))) (node (node (node (node (lf 368669) (lf 3359103) (lf 368669) (lf 368669)) (lf 11879702699) (lf 12396716465226540220488) (lf 9298240007367613317292)) (node (node (lf 10330428900450345582600) (lf 138550679928886) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279021593) (lf 136904298930329) (lf 1135043460841767092)) (node (node (lf 14966595743) (lf 131956428636256) (lf 14966595743) (lf 14966595743)) (lf 4765294659) (lf 140202833862871) (lf 3244301)) (node (lf 819750800968704162) (lf 7969930299079227113608) (lf 66527500755017) (lf 3195211))) (node (node (node (lf 3422724115) (lf 123155503644696) (lf 3422724115) (lf 3422724115)) (lf 132503030849705) (lf 5839151123) (lf 132507192090831)) (node (node (lf 50031738740763) (lf 1867876) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 122060556427418) (lf 208915598770268)) (node (node (lf 123156108132508) (lf 136355146301546) (lf 123156108132508) (lf 123156108132508)) (lf 55531042054213) (lf 1585320401457348640) (lf 3424537)) (node (lf 8560118009301034123428) (lf 129207314768067) (lf 136905372803303) (lf 3391835))) (node (node (node (lf 10182981046451145187346) (lf 125355600674856) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 29140480991253) (lf 121510330671253) (lf 1974385)) (node (node (lf 1946378261) (lf 138551887888456) (lf 1946378261) (lf 1946378261)) (lf 68723570860077) (lf 68725718556701) (lf 17114587327)) (node (lf 55528894308389) (lf 56630687883331) (lf 59930162520133) (lf 3244331)) (node (lf 129205167055019) (lf 14027432133) (lf 13355938164705535475786) (lf 3457381))) (node (node (node (lf 87421443301523) (lf 128654940913716) (lf 87421443301523) (lf 87421443301523)) (lf 105015642742935) (lf 122060220711062) (lf 16174948529)) (node (node (lf 14832345237) (lf 128657222615126) (lf 14832345237) (lf 14832345237)) (lf 69823216705567) (lf 69825498701915) (lf 3162371)) (node (lf 56628003282983) (lf 1035945575865442498) (lf 13208364209366475784230) (lf 3391803)) (node (lf 12684992683) (lf 16040730831) (lf 68727060930637) (lf 3359091))))) (node (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (lf 12684992677) (lf 16040714439) (lf 132507057873125)) (node (node (lf 118209782161559) (lf 102266795671606) (lf 118209782161559) (lf 118209782161559)) (lf 104465886920854) (lf 136904298930391) (lf 203416228479026)) (node (node (lf 4228128799) (lf 123159932829786) (lf 4228128799) (lf 4228128799)) (lf 105015911309471) (lf 69825498701855) (lf 3260675)) (node (lf 10847144912193109418018) (lf 12101532530700077023240) (lf 1071984270166769830) (lf 3547567))) (node (node (node (lf 1679533) (lf 3506559) (lf 1679533) (lf 1679533)) (lf 12819226795) (lf 132505178579145) (lf 69826572574823)) (node (node (lf 119309428007063) (lf 117660227125306) (lf 119309428007063) (lf 119309428007063)) (lf 136901614297269) (lf 52233044189211) (lf 8121024568)) (node (node (lf 14966579351) (lf 128658162139236) (lf 14966579351) (lf 14966579351)) (lf 6644392003) (lf 140202699612367) (lf 3211535)) (node (lf 57728186064937) (lf 1663051) (lf 66527500738633) (lf 3375445))) (node (node (node (lf 10403094675) (lf 136349643374616) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 46734814781461) (lf 140203907735759)) (node (node (lf 120407194837147) (lf 2064508) (lf 120407194837147) (lf 120407194837147)) (lf 105016045559963) (lf 68725987057755) (lf 2072797)) (node (node (lf 2886000675) (lf 139654083887216) (lf 2886000675) (lf 2886000675)) (lf 117111478853827) (lf 15101272225) (lf 3277083)) (node (lf 1400875) (lf 7315497035) (lf 128108608430249) (lf 3375457))) (node (node (node (lf 99516339658901) (lf 138549740404776) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608667668) (lf 52232641372183) (lf 13577312605488510795824)) (node (node (lf 6241394717) (lf 125358553464916) (lf 6241394717) (lf 6241394717)) (lf 103916399665325) (lf 121510733455565) (lf 17114800369)) (node (lf 125905424130211) (lf 118210990497987) (lf 13134568224772871192612) (lf 3375413)) (node (lf 1053944578930204834) (lf 8707854109071898132676) (lf 1071986469458493610) (lf 3457383)))) (node (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 53331750412361) (lf 139104127639757)) (node (node (lf 819742003801809042) (lf 117659958689846) (lf 819742003801809042) (lf 819742003801809042)) (lf 66524279136309) (lf 136903762043033) (lf 2039989)) (node (node (lf 6375596059) (lf 131956025983066) (lf 6375596059) (lf 6375596059)) (lf 140200551833775) (lf 69825364418639) (lf 3416479)) (node (lf 100617059377319) (lf 110514274869385) (lf 62129454243941) (lf 3162439))) (node (node (node (lf 647215) (lf 100065759117336) (lf 647215) (lf 647215)) (lf 16040583343) (lf 1080987069898670284) (lf 69826572574767)) (node (node (lf 7969714099905612644488) (lf 138550948364346) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973658265) (lf 12765570287405265141786) (lf 2039993)) (node (node (lf 53328528793625) (lf 139653278580836) (lf 53328528793625) (lf 53328528793625)) (lf 111063963566275) (lf 8265145767599913156766) (lf 3326223)) (node (lf 97318121824421) (lf 129206509478091) (lf 66528037642281) (lf 3490133))) (node (node (node (lf 29138736029715) (lf 100066832859176) (lf 29138736029715) (lf 29138736029715)) (lf 3959873587) (lf 12544200348022960848916) (lf 131407411994799)) (node (node (lf 102815008776339) (lf 119860189937736) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844155546) (lf 68725718605853) (lf 69826438225983)) (node (lf 11476983971) (lf 125908377215173) (lf 6778806339) (lf 3309861)) (node (lf 102816082665643) (lf 6241755205) (lf 132506789159081) (lf 3514795))) (node (node (node (lf 954862087519273109) (lf 109963242962996) (lf 954862087519273109) (lf 954862087519273109)) (lf 31339772796951) (lf 1540282755446259734) (lf 16175194345)) (node (node (lf 10805813403) (lf 136353669906516) (lf 10805813403) (lf 10805813403)) (lf 1135011022429913260) (lf 139103053766813) (lf 16980582625)) (node (lf 810742502202319010) (lf 127008023060679) (lf 1892455) (lf 3506485)) (node (lf 4094042157) (lf 5302214727) (lf 62129722712165) (lf 3285391)))) (node (node (node (node (lf 11275534473) (lf 3473789) (lf 11275534473) (lf 11275534473)) (lf 7449468971) (lf 62128917192781) (lf 9298240007368016167116)) (node (node (lf 1253401) (lf 126456051843126) (lf 1253401) (lf 1253401)) (lf 31339638497305) (lf 119311307448473) (lf 1876181)) (node (node (lf 10805829787) (lf 125359358771296) (lf 10805829787) (lf 10805829787)) (lf 1144019321196298398) (lf 140202833862875) (lf 3383707)) (node (lf 127005338427555) (lf 114912455598217) (lf 66528037642343) (lf 3457353))) (node (node (node (lf 1695919) (lf 116558433779736) (lf 1695919) (lf 1695919)) (lf 1369121227842879528) (lf 5704933395) (lf 110620845065368920025317422)) (node (node (lf 7969822190145161560200) (lf 1753174) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116994424628740264) (lf 122610245001371) (lf 16712016057)) (node (node (lf 123705863954585) (lf 138553901154406) (lf 123705863954585) (lf 123705863954585)) (lf 55531042021443) (lf 53332690051153) (lf 3277077)) (node (lf 101716705222821) (lf 120410416439491) (lf 136904835916005) (lf 3473751))) (node (node (node (lf 46732801155093) (lf 117659019165736) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 14564368581) (lf 140203773452463)) (node (node (lf 837756402579759250) (lf 128656283091016) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504365) (lf 68725987057741) (lf 1720444884026638398)) (node (lf 55528894275619) (lf 1026937276964864197) (lf 6913024035) (lf 3457321)) (node (lf 129205167038635) (lf 13758980293) (lf 59930565173291) (lf 3375461))) (node (node (node (lf 47832446984211) (lf 123157382692916) (lf 47832446984211) (lf 47832446984211)) (lf 11437233557518980268054) (lf 122060287959190) (lf 16175177937)) (node (node (lf 10805813397) (lf 123159664394326) (lf 10805813397) (lf 10805813397)) (lf 1564735) (lf 1826911) (lf 139654890193120)) (node (lf 1026919682631073957) (lf 127008023109831) (lf 13208364209916567371814) (lf 3211577)) (node (lf 7315365933) (lf 14027448523) (lf 68727060930661) (lf 3441009)))) (node (node (node (node (lf 630829) (lf 3383707) (lf 630829) (lf 630829)) (lf 11879702695) (lf 114912858317001) (lf 1957999)) (node (node (lf 101715094462613) (lf 139650191573046) (lf 101715094462613) (lf 101715094462613)) (lf 11511025036863824265240) (lf 136903761928345) (lf 2039929)) (node (node (lf 10671579287) (lf 136354475212896) (lf 10671579287) (lf 10671579287)) (lf 5033730115) (lf 123710025162911) (lf 3260685)) (node (lf 1035923583082487970) (lf 8560226109437932765320) (lf 66527500754985) (lf 3342667))) (node (node (node (lf 5570207763) (lf 125354526933016) (lf 5570207763) (lf 5570207763)) (lf 132503030833321) (lf 6107586627) (lf 132507192090799)) (node (node (lf 50031738707987) (lf 1884262) (lf 50031738707987) (lf 50031738707987)) (lf 34638576115739) (lf 120960977551514) (lf 208915598770236)) (node (node (lf 123156108132504) (lf 138554169589866) (lf 123156108132504) (lf 123156108132504)) (lf 55531042086981) (lf 12986944728738600452128) (lf 3490073)) (node (lf 8560081976655523119240) (lf 981897982156300482) (lf 132506789404873) (lf 3440987))) (node (node (node (lf 86321931657363) (lf 126455112319016) (lf 86321931657363) (lf 86321931657363)) (lf 11363464596172608782372) (lf 14832803989) (lf 62129856946281)) (node (node (lf 4093878299) (lf 139651399532616) (lf 4093878299) (lf 4093878299)) (lf 68723570860061) (lf 105180088500219139439820828) (lf 140203706269886)) (node (lf 55528894341157) (lf 56630687948871) (lf 59930162520101) (lf 3260715)) (node (lf 129205167022243) (lf 14832771277) (lf 13355938164705535475754) (lf 3506533))) (node (node (node (lf 100615582834835) (lf 131953475846196) (lf 100615582834835) (lf 100615582834835)) (lf 104465954168998) (lf 123709622509781) (lf 8892402629997261095088)) (node (node (lf 14832607389) (lf 131955757547606) (lf 14832607389) (lf 14832607389)) (lf 69823216672815) (lf 53332690034719) (lf 3187075)) (node (lf 56628540153895) (lf 1646665) (lf 131407277777063) (lf 3522875)) (node (lf 15906218155) (lf 13893198023) (lf 68727060930605) (lf 3391859))))) (node (node (node (node (node (lf 141841429446674) (lf 3449251) (lf 141841429446674) (lf 141841429446674)) (lf 15906218149) (lf 16040845519) (lf 132507057873101)) (node (node (lf 118208171532435) (lf 1490998) (lf 118208171532435) (lf 118208171532435)) (lf 1515577) (lf 123709622509721) (lf 2072825)) (node (node (lf 6375612447) (lf 125358956118106) (lf 6375612447) (lf 6375612447)) (lf 140200551866551) (lf 69825364451415) (lf 3293443)) (node (lf 96218610196643) (lf 12101532530700077006856) (lf 127558852591782) (lf 3178821))) (node (node (node (lf 13691617436) (lf 3539327) (lf 13691617436) (lf 13691617436)) (lf 16040452267) (lf 132506252353737) (lf 62129856897103)) (node (node (lf 88520954912905) (lf 125356808634426) (lf 88520954912905) (lf 88520954912905)) (lf 101717107875993) (lf 51133398278171) (lf 8121024568)) (node (node (lf 14966841503) (lf 131956697071716) (lf 14966841503) (lf 14966841503)) (lf 13356277955) (lf 140202699612319) (lf 3244303)) (node (lf 89464347826477860678582308) (lf 50032947060803) (lf 66527500738601) (lf 3391829))) (node (node (node (lf 10403111059) (lf 138548666662936) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 1531274456545771588) (lf 140203907735727)) (node (node (lf 102814874558611) (lf 2080894) (lf 102814874558611) (lf 102814874558611)) (lf 105015911211163) (lf 53332555816989) (lf 2072765)) (node (node (lf 6644129827) (lf 138555109113976) (lf 6644129827) (lf 6644129827)) (lf 125907571876035) (lf 8302034753247350751392) (lf 3178785)) (node (lf 32438747488291) (lf 5436448837) (lf 132506789388489) (lf 3408225))) (node (node (node (lf 117108525703317) (lf 100067638165556) (lf 117108525703317) (lf 117108525703317)) (lf 103915996881045) (lf 1540282755446358086) (lf 13577312605488242360368)) (node (node (lf 4093878293) (lf 126458065109076) (lf 4093878293) (lf 4093878293)) (lf 103916399665309) (lf 139103053766869) (lf 17114800353)) (node (lf 99517413499043) (lf 127007083520195) (lf 13134568226422339960868) (lf 3391797)) (node (lf 1053944579064422562) (lf 5436465223) (lf 129758144315562) (lf 3359083)))) (node (node (node (node (lf 13020446866) (lf 3391869) (lf 13020446866) (lf 13020446866)) (lf 4228259887) (lf 62128917192783) (lf 139104127639725)) (node (node (lf 963857191877664914) (lf 119858981978166) (lf 963857191877664914) (lf 963857191877664914)) (lf 31339772715033) (lf 123709622493385) (lf 2072805)) (node (node (lf 4228112407) (lf 136354072559706) (lf 4228112407) (lf 4228112407)) (lf 140200551833759) (lf 69825364418591) (lf 3449251)) (node (lf 127005338443943) (lf 119311039013063) (lf 66527500755045) (lf 3211591))) (node (node (node (lf 148439304618014) (lf 102264782405656) (lf 148439304618014) (lf 148439304618014)) (lf 8781505959783715651750) (lf 5839167571) (lf 69826438324327)) (node (node (lf 7969822190145161576596) (lf 139650460008506) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280873) (lf 122610379350219) (lf 16712016089)) (node (node (lf 1297054836638056472) (lf 128658296356966) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1613893) (lf 9371954918371161129118) (lf 3178773)) (node (lf 101716168335525) (lf 120410282221763) (lf 62129453998121) (lf 3359063))) (node (node (node (lf 29139004465171) (lf 1376296) (lf 29139004465171) (lf 29139004465171)) (lf 3691405347) (lf 1531274456545656852) (lf 140203773485263)) (node (node (lf 120407194820755) (lf 123158724870216) (lf 120407194820755) (lf 120407194820755)) (lf 103366643761306) (lf 53332555767885) (lf 210015244632158)) (node (lf 93469629776035) (lf 954875284611965122) (lf 6778806307) (lf 3227943)) (node (lf 129204361732267) (lf 7315497029) (lf 136904835670185) (lf 3162467))) (node (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (lf 30239992635415) (lf 12617996332616565440534) (lf 16175194321)) (node (node (lf 10537361557) (lf 138552693194836) (lf 10537361557) (lf 10537361557)) (lf 1135011022429913244) (lf 123709890928845) (lf 16980517089)) (node (lf 1026915284316102818) (lf 118211393151171) (lf 57731273482311) (lf 3408183)) (node (lf 7315267629) (lf 7449731147) (lf 68727060930667) (lf 3309935)))) (node (node (node (node (lf 13423018121) (lf 3506557) (lf 13423018121) (lf 13423018121)) (lf 4228243495) (lf 62128917192777) (lf 9298240007368016167084)) (node (node (lf 18143619768341) (lf 131953610063926) (lf 18143619768341) (lf 18143619768341)) (lf 66524279119913) (lf 136904298930377) (lf 1876149)) (node (node (lf 10805829783) (lf 126458870415456) (lf 10805829783) (lf 10805829783)) (lf 1144019321196232862) (lf 123710025195679) (lf 3178765)) (node (lf 127005875298467) (lf 119311039013001) (lf 62129454243913) (lf 3490121))) (node (node (node (lf 13825851550) (lf 117657945423896) (lf 13825851550) (lf 13825851550)) (lf 1369155862660497452) (lf 6107619411) (lf 132507192090855)) (node (node (lf 1269787) (lf 1785946) (lf 1269787) (lf 1269787)) (lf 1116994424628740248) (lf 122060556427466) (lf 16711884985)) (node (node (lf 123705863938201) (lf 139653412798566) (lf 123705863938201) (lf 123705863938201)) (lf 46734412161093) (lf 53332555735073) (lf 3326231)) (node (lf 97318121808009) (lf 129206509461699) (lf 128108608659657) (lf 3490135))) (node (node (node (lf 46732801187861) (lf 119858042454056) (lf 46732801187861) (lf 46732801187861)) (lf 31339638579221) (lf 14564368533) (lf 8855513644349823500462)) (node (node (lf 981871590655615122) (lf 131954818023496) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504349) (lf 68725987057693) (lf 17114718431)) (node (lf 29140078370853) (lf 1630279) (lf 106993846205060452603936802) (lf 3162411)) (node (lf 102816082649251) (lf 14832738507) (lf 61030076801099) (lf 3391845))) (node (node (node (lf 47832447049751) (lf 125356405981236) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579116744491030) (lf 118761685827734) (lf 16175177905)) (node (node (lf 14832378013) (lf 125358687682646) (lf 14832378013) (lf 14832378013)) (lf 69823216705591) (lf 53332690034775) (lf 139654890127584)) (node (lf 1368103) (lf 963883583378350274) (lf 13208337187768711561254) (lf 3227961)) (node (lf 11879686315) (lf 14027448519) (lf 62129722662989) (lf 3457393)))) (node (node (node (node (lf 147339658756124) (lf 3408255) (lf 147339658756124) (lf 147339658756124)) (lf 12819243183) (lf 123709085573321) (lf 62129856929895)) (node (node (lf 119307280507029) (lf 1523770) (lf 119307280507029) (lf 119307280507029)) (lf 11511308765289750265880) (lf 9150593986187843141784) (lf 991336)) (node (node (lf 12819095707) (lf 138553498501216) (lf 12819095707) (lf 12819095707)) (lf 6644342851) (lf 122610245099727) (lf 3293453)) (node (lf 1035927981531652258) (lf 8560262138234951729288) (lf 66528037642341) (lf 3178833))) (node (node (node (lf 1812127763) (lf 126454038577176) (lf 1812127763) (lf 1812127763)) (lf 97318457409704) (lf 6107586579) (lf 140203907735783)) (node (node (lf 10404224882845128286226) (lf 1917034) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834534455804051498) (lf 122060489179290) (lf 208915598639164)) (node (node (lf 2885984291) (lf 139653681234026) (lf 2885984291) (lf 2885984291)) (lf 11953868503918762827842) (lf 15101321437) (lf 3162395)) (node (lf 8560118005452542083208) (lf 1053955576194228418) (lf 132506789404841) (lf 3490139))) (node (node (node (lf 99516071190675) (lf 128654135607336) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608782356) (lf 14295802005) (lf 62129856946225)) (node (node (lf 6241361947) (lf 117661971955796) (lf 6241361947) (lf 6241361947)) (lf 68723570810925) (lf 123709890978005) (lf 17114833145)) (node (lf 10773348923201055662114) (lf 12027664488512367419458) (lf 13134568226422340206660) (lf 3309867)) (node (lf 837765199746654370) (lf 14832738501) (lf 131407411765419) (lf 3359079))) (node (node (node (lf 118207768879251) (lf 136351522422836) (lf 118207768879251) (lf 118207768879251)) (lf 104465954168982) (lf 119311441764553) (lf 811091)) (node (node (lf 8117414157133615939732) (lf 136353804124246) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216672799) (lf 69825498701911) (lf 3195139)) (node (lf 56628003266595) (lf 44535120453701) (lf 131407143297191) (lf 3277117)) (node (lf 11879686309) (lf 14966972619) (lf 68726792429645) (lf 3424627))))) (node (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 8781650092566125297862) (lf 132507057873069)) (node (node (lf 118209782145171) (lf 109963377180726) (lf 118209782145171) (lf 118209782145171)) (lf 31339772813353) (lf 136903762043081) (lf 2040037)) (node (node (lf 2080595991) (lf 126458467762266) (lf 2080595991) (lf 2080595991)) (lf 140200551866543) (lf 69825364451407) (lf 3326211)) (node (lf 100616656707747) (lf 119310502125765) (lf 130857387475110) (lf 3195205))) (node (node (node (lf 385055) (lf 92369177608216) (lf 385055) (lf 385055)) (lf 12819226791) (lf 1008921229322191048) (lf 62129856897071)) (node (node (lf 101715094446217) (lf 131953878499386) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297257) (lf 12765570287955625001034) (lf 2040041)) (node (node (lf 8191210140627843104918) (lf 136354743648356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13624713411) (lf 140202699579599) (lf 3260687)) (node (lf 89464347790445215167578120) (lf 12175328513094859710530) (lf 57731139051561) (lf 3424597))) (node (node (node (lf 84672462880915) (lf 139648178307096) (lf 84672462880915) (lf 84672462880915)) (lf 3557187619) (lf 1531274456545771540) (lf 140203773485287)) (node (node (lf 120407060603027) (lf 116561655005256) (lf 120407060603027) (lf 120407060603027)) (lf 104466222637226) (lf 68725718605909) (lf 16980484317)) (node (node (lf 11208532131) (lf 139654620758136) (lf 11208532131) (lf 11208532131)) (lf 117111747322053) (lf 6913040483) (lf 3277089)) (node (lf 10994736874783114616866) (lf 6241787981) (lf 128108474212521) (lf 3440993))) (node (node (node (lf 810733705035423890) (lf 102266661453876) (lf 810733705035423890) (lf 810733705035423890)) (lf 846777897163456660) (lf 1540282755446358038) (lf 13577312604388730732592)) (node (node (lf 6241361941) (lf 128657088397396) (lf 6241361941) (lf 6241361941)) (lf 139100906021037) (lf 121510733455517) (lf 17114734817)) (node (lf 99517413531813) (lf 118211393167559) (lf 15369543845) (lf 3424565)) (node (lf 3020251173) (lf 6376005711) (lf 130857655943338) (lf 3391851)))) (node (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (lf 3154468903) (lf 53331750395977) (lf 132507057823949)) (node (node (lf 963870386419859607) (lf 123157516910646) (lf 963870386419859607) (lf 963870386419859607)) (lf 66524279136297) (lf 136904298930389) (lf 2072789)) (node (node (lf 6375596055) (lf 138553095848026) (lf 6375596055) (lf 6375596055)) (lf 860289795624386718) (lf 123710025195735) (lf 3482023)) (node (lf 127005875314855) (lf 128107668906183) (lf 57731273498697) (lf 3342663))) (node (node (node (lf 1433759) (lf 1245208) (lf 1433759) (lf 1433759)) (lf 62125695688745) (lf 6107603027) (lf 69826438291535)) (node (node (lf 7969822186296669536392) (lf 1638472) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 122610379350171) (lf 16712016057)) (node (node (lf 1297089471455674396) (lf 131956831289446) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 55530236715075) (lf 9371954918370892693662) (lf 3195157)) (node (lf 92919941079177) (lf 129206375243971) (lf 66527500509225) (lf 3408215))) (node (node (node (lf 46732801122323) (lf 109962437656616) (lf 46732801122323) (lf 46732801122323)) (lf 3691405331) (lf 121510599237829) (lf 140203773485231)) (node (node (lf 120409073901723) (lf 125357748158536) (lf 120409073901723) (lf 120409073901723)) (lf 104466155389082) (lf 68725987057749) (lf 210015244632126)) (node (lf 1351717) (lf 1026932878649893058) (lf 7181492323) (lf 3408169)) (node (lf 102815948431523) (lf 7315628109) (lf 9150666052578913616040) (lf 3195235))) (node (node (node (lf 47832447000599) (lf 117659824472116) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579666835947558) (lf 122609976533143) (lf 16175194289)) (node (node (lf 12684861595) (lf 139652204838996) (lf 12684861595) (lf 12684861595)) (lf 1135011022429847708) (lf 123709890928797) (lf 16712081633)) (node (lf 1026919682362613922) (lf 127007486173379) (lf 61029942616135) (lf 3424567)) (node (lf 4094009381) (lf 6375989319) (lf 68726792478821) (lf 3375473)))) (node (node (node (node (lf 13423149193) (lf 3539325) (lf 13423149193) (lf 13423149193)) (lf 7449600047) (lf 12396644407632502292552) (lf 9298226494919463764140)) (node (node (lf 10330428900450345598984) (lf 136351656640566) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279119897) (lf 123709622395033) (lf 1745077)) (node (node (lf 12819112095) (lf 128657893703776) (lf 12819112095) (lf 12819112095)) (lf 1144019320927797406) (lf 123710025162959) (lf 3195149)) (node (lf 127005875364007) (lf 8560262142083443769540) (lf 62129454243881) (lf 3162443))) (node (node (node (lf 1812111379) (lf 119856968712216) (lf 1812111379) (lf 1812111379)) (lf 132503030849709) (lf 5839151171) (lf 140203907735787)) (node (node (lf 50031738724379) (lf 1835104) (lf 50031738724379) (lf 50031738724379)) (lf 1116994424494424216) (lf 999920078253801626) (lf 2072701)) (node (node (lf 88521290514584) (lf 131957099724906) (lf 88521290514584) (lf 88521290514584)) (lf 55530505183301) (lf 1585320401457348688) (lf 3408153)) (node (lf 101716705222793) (lf 129207314800843) (lf 128108608659625) (lf 3359067))) (node (node (node (lf 10182836931263069331474) (lf 123156577386536) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 33538661834789) (lf 14832804037) (lf 9372026984762365821102)) (node (node (lf 1286173) (lf 136352864600136) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 68725718556749) (lf 17114718399)) (node (lf 55528357437477) (lf 56630687899719) (lf 1876069) (lf 3195179)) (node (lf 129204361715875) (lf 15906480331) (lf 61030076801067) (lf 3424613))) (node (node (node (lf 10256632915856673923090) (lf 126455917625396) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 105015777091735) (lf 999917878962077846) (lf 16175145137)) (node (node (lf 12684861589) (lf 126458199326806) (lf 12684861589) (lf 12684861589)) (lf 69823216705583) (lf 53332690034767) (lf 138555110064352)) (node (lf 56627600613411) (lf 1035941177416278210) (lf 13208364209916567142438) (lf 3359035)) (node (lf 11611234469) (lf 14966989007) (lf 62129722662957) (lf 3482023)))) (node (node (node (node (lf 1417373) (lf 3441023) (lf 1417373) (lf 1417373)) (lf 16040468655) (lf 132505178595529) (lf 69826572574827)) (node (node (lf 88520954929289) (lf 109963645616186) (lf 88520954929289) (lf 88520954929289)) (lf 101717107974313) (lf 9150593986187708924056) (lf 8121024568)) (node (node (lf 14966579355) (lf 139653010145376) (lf 14966579355) (lf 14966579355)) (lf 5033746499) (lf 140202699612375) (lf 3326221)) (node (lf 1384489) (lf 8560262142083443769480) (lf 62129454227529) (lf 3211601))) (node (node (node (lf 5570256915) (lf 128653061865496) (lf 5570256915) (lf 5570256915)) (lf 131953275027628) (lf 1744981) (lf 132507192058063)) (node (node (lf 10404368998033204142098) (lf 1966192) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584834534455804051482) (lf 1810525) (lf 1711436585126035516)) (node (node (lf 3422855203) (lf 136355548954736) (lf 3422855203) (lf 3422855203)) (lf 11953940561512800755778) (lf 15101321425) (lf 3195163)) (node (lf 8560118009301034123400) (lf 1053962173398212802) (lf 136904835915977) (lf 3277149))) (node (node (node (lf 117108257235091) (lf 131952670539816) (lf 117108257235091) (lf 117108257235091)) (lf 11363446580124630417428) (lf 990910679573102740) (lf 13577312605488510992464)) (node (node (lf 2214830101) (lf 119860995244116) (lf 2214830101) (lf 2214830101)) (lf 68723570810909) (lf 123709890977997) (lf 17114833137)) (node (lf 95119098552483) (lf 12027736546106405347394) (lf 13134568226422340206628) (lf 3178801)) (node (lf 1053937981860438178) (lf 15906480325) (lf 130857723322570) (lf 3408231))) (node (node (node (lf 100615985504407) (lf 138550545711156) (lf 100615985504407) (lf 100615985504407)) (lf 101167352037526) (lf 119311441764505) (lf 811059)) (node (node (lf 2214846491) (lf 138552827412566) (lf 2214846491) (lf 2214846491)) (lf 11732412989545260630046) (lf 53332690001951) (lf 3219847)) (node (lf 56628540137507) (lf 44535120437257) (lf 130857454854342) (lf 3277119)) (node (lf 12685025453) (lf 16040714443) (lf 68726792429613) (lf 3473779))))))
set_option maxRecDepth 524288 in
private def p2457314 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8c1784ab3802202c2558c3b70bbd2abe1be865e946309bc51886ce955b0edc32485de955700440594767900a1d9a3f3c80f0fcd2aa608f82c8954f10d446e4aa58c0a181c01247218e4200b2551c5030da12a8602882df04b92a7e073825c8e3b00743e0871c953b141421a8464953717b435d4a998986237a54bc24300de0a2413987b508d51bf637e80048dff08cc00e86ff0ec12a560c6858495270764163478790121e1a548c04301da01a2547c14902e12a3600880a89517052c1634a898022126c0584a8789861ae2542c6470db505fe0bf85530ae52a0e31686cc9503147c36d4a4b8d0e238a3eeca4b0fb929fe21a88de94fb0d841a2839c94f7198435d8a79937a1fc230ac2cf058e03bc4bc460f8c22183a309c613004618523c5c8070f1529de0c7827a92db25b44424313832a0a0a188c313005e0c4253ac5990d39297e40887c709aa297c35e4a7385fa14343684a7186ea0fd4201867a94df105430e85950bda197a3f6c42f0fd91fee3fd868292ff10bc4bf4883848a090c441492d8a8e15244964721900e1c82536c32707791dfe2b8877f0ab928b63418a2d08c929ae122825a8fb311143ec85609303090c4c0495d8bde1ae23ebc55d12ba1f5a534c58b0ab9299e2f98a668f4f20143d34a6786721114532c95d0f4d1c2e32f870b0fe1118e231838294c7167c35c870d0abd293640287d68e73201439c49d38be6274c52686b88f2320143c84a6188fa25aa52fc0e10a7128d62a7862d1469287e0048045143d29760048371011611e252dc5470be62822226c3390899296623285710fc61eca3d8c6b9102220143d884648fef208433287f58fee1fd21c0c4150701293e1ab8a33149e119252bc5eb0a92157a392c7250059295601687270fd61d1c09647c98f961f224c5c5ed0d71203600480d1143d176e4c585da8e171c2c40686b893b3276412d4a5385ae1af2528c5890d39293e4f287c2949b266c4054a4b90361fba524c9ef0d79291e4f786cc948b14e435e8a43937a1f12520c61d0a9e15c251fc159132d28f62ce869c9477207c36641a18342198251cc5a90d3928de029825e946b05ec2b94a33882a14da518c81f0edf20143b747e1900a1f82517c08301611ed63da87cb0ee128b63d7880f0ff528ae2168357067211944be844493cf279c51247ad80de119a389c7a300de1c4c3d68466945310b42224a278c3e1b32512c42d088d288e0ca8586944306542c24a1f877a12f250ec3bd0975286e27e86cc8e1b1c343eb4a19882a197a50bc58d0d39285626786b8942717bc35d46fd90121bf2391c72300592846028825c8e2b1c5400e4a0f850a1a82506c42d1417014c2234a098672157237dc5a30d391be637d86f8940f014c12e47ed8aba1f642224633805a18cc39487c10fd91e5e403879685db0c9c1e9835085d70bb400f82ea940b063c0df4a038c8228060c9858093e70dcc4f9434d87ba0d324ffc9ff119a120c46449ff890e125447949fd87ba0d424fbc9f713fa213c2d088ce93fb16b42cf885893f723d42c588f693ef27dc49249f98526003c04c49f791aa169c42f497b89d625ea4f6c3690afd1d964f6876493eb16ec2c047938fee1e4a4f9c63f0afd27c635c89ef9032202a4f6c80f0e9d27ae4e489a3934611924f4c8050f61279e4be846493cb206c3d6477f93361f4a17fc02d05fe1c9c3f5877e93c70a5c35043e987ce0fa2395c2910d411c2601687090e55278616b82be8f4b1e9440787c493bf0c941bb49dd8c5e1b324edc0d1059d183e30780248ea320143a849d98d7a275e386876693ab1c343d349d38c4627462a38570939f151c311858b0ae527360c7858093970c1416449c989fa1b424e3c36b0afd1cde4e18736938b089c01a43e987d21b324e1c80f0ec9270628784728fab203c3ea473b8f961cea2bcc62d0af11cf6403873c87e31b441f886ce8e7f202439f47538be6162c4cb470f8e1e1d4a4dfc51d076e12f24dec80f101926ee0c7827e8a3311ec28c84729373148423c49b7854e09fa4dac3b909791eae26e84b88e231c443d549b388921f663ec87f70f5126c612f89af8f561f2c3b549ad901e1e924d5c9830ed1206640d88189353147c23c49a789861af23a6c8030e99269615e87778e261dda4d0c36b13411e56388879493471ec4402881e934311f423a499f8e861d6e3f5875a933b091416b825a9337206c3ee4999867215824cbc5470abd26262018988932b194c4c9c403006926460ed85e6931f06242e08584931b15242f785d89317202c3f2c81b0fc92626115803483030f5c25d407380ea01cc0c047e38fee1f8a4c3c3090a521b6a4c2c0d10971260e38787d8930301bc138497f867211124bec7ad0e261e8a306c00502b618324bdc4e9004925e62f085e7040e0f5c01247238e461c5e00e86ff8dfe1c5a37cc6f9000925de1dc85e492eb013c02a8973800a183600e86f9100e1c52305c60d0c1600924b8c3b712df148c25a496d85ea1b3a4b5c36b08e125a619c88cc92cf0d844b2c3b30655258e36184b4830305fc0c08961800a00b437e88090e45257e391802c92bb1ae4386c70d1021256e0c4858492b3020c23a4957831e16124aac59d0d3d254e45f89518b261a724a7c885051621a24a6c94b124e24c42c5893e9297252c49085931249252e2c6859d125d) (ReplayFast.packedGroup 6 0x21a23fbc7f70d9d16be2d7869c82ef154c0bb8572965b0c9c1e9834e8a771f2429d4b2181be2312269c145167d037e06f88b68863056459a873a82ab1c743ae82d7048a055206fc84d16b20b5c5a182451682037c26988b1099e294c405877710320afc36883f10d9e042c00c4213901620643678019848a202c3bb82bd04260afc4088767005a1c6c4af875d0e8600642198431017e054459949d793ae294a06fc2d7048a0be417b88b1157a133c5298811101620543d3876710321f24503882f16422a6459680df09e613f45984a078526281a5b2c31d08892d764eb825c82ab26740aa8b5c96c710dc2324a8391762a0c45e42d3800200dc16981c696c308c42fd866096bf294c521853696bb0b040a881c696b702bc05880f302712d665a18b578d0a230a5aac42d08c92d4e2df89c68f1b1e341ae4b51890e25aa5a7c2931422096c38b4b418d122d0a169c24505a62d02572cb4f096913162628b50882714e429b8101025a104c5724b51816e12a2255c3a709552d3e08f84ba969b065c2c34b4b832209ea5a4c0ed0086019a54fc24505aa2a7a5a3cad70d412d1642486a09423091416a8a1096872b744264af98d8612e256ecaf911812b6e1428b1e95430b6435d81e905792a6617c82f712bd055e2ff815680c3018407e47bf8da20bdc17c86bd0d7214dc59082d907921c8a15dc81110161e0c25484a701760aec1f68adb0f991d961e884268e6f025429c43a5874a129a26dc4cf1531037e59085390e42037c56e44d3898613e452981ed93de1b4201ec107007a02fa0aac1091675038e349892a8133091416b8a530d760f3c0aa81a901c6039c5508737013106a626d87070f7d05560aa825b03da1d940d4440f89a6103a2ebc71b0bae1ccc0008058968305541304b3f8ba6071a2ebc71b12be1ccc5888059007600dc3e685d705812cf621c803d08cd2cee122825b04ba1c1c01b8743017d2ce63498926966f040c29c4019848a204440587670f9a1ddc15f82bd028a175c0e3801902aa02fc59ac04f04c12cbe12282d7134a0fc440f881d0ece26f43bc8b1304b6294c15f84d7165e1cf438a49a5848a0b5c38d87210e862cd452986bb09ae136438a825b03d226943b14b35848a204440587670eee2cbc15f4b31966222ca599c05504c12cc62458afa965f0914589825d009e02fa596c261088e05442184b238866013c22349a38a16268c4ee4b218a022c824fcc5bb138d1cee2a6854b0df914d627e8b14886310c421986fc870b1dac39d87110ed21e4c4c18053001e0ce459189f90a6a0e12595c14b03b92ca62168900964f12241b58474964b0dcc01a4b238672169c222867d13312c861f48536963f1a844604b1d8672159258dc62311752c6645e861f117d23e62a488f8962f07442f04b15885a119a589c24505aa015412e4b118e7e1d5c0e382c1006e02fa587c00f07092c360ac856496170ff45364b05960a0afa584c2950b4a1a7a583c6350afd2c163bd8824899b1344266871684b7091412d4b0384be19f422185609363014c4d88a0a960310c421986f895ff28cc4204afd80a6209a21ec43d0e0111fe23f8afb810611ca207c40f0a6d2be614a86a095ef020c13e425b85a6055412d478b8f161e1205cc43d087602e44b047a58f4a111257ac81d0d992bce2d9857e95e30be417b872295df244c47a84f512092ba619f80050f110c8619083e5088e1114027837d078a2ba2576c2450f952bae2a3854d15c52ba619f87850f161be42a9835e95c315342a58547088a289419c804f15c12b9e0968ae58e0e1d1a571c3eb15c30d7c002878e95bf133419d844495b7152c56d4add8e8a04b256dc54d12c12b6621a846695af213414a886890932124147829510c92126424828b10952b56125826e95a707342f14ad18a4e2b3e2948034959b0fdc200839e959721342d088be9593076c30a4ac7882610343914ac58326161a561caa50bbd2b062dd857e811f048c047482d905a206c4154abf88020de255dcabb11392af617a88849577206c4424ab9927a17bc4954a63823e034a49bc5490ab9201640289370bde249240dc2f50da119ae33586710bbd203e091808c9013048c04848078b4216ac49348058bda17cc49147eb89c61faa401c08704f9200616b85f30ff21ffe4eb86ba8ffb177c3e786188f8305243e047fb8b561a7a3fcc15913391fae25684e70f9e00923e8c3b906551f3e2ef81fb0bcd1f060fb816a82af055c4cb478184322ae200ec781003900163c080048e6b1e0439a402d8f8200b2382c7c10e091c6e3f5871a8e0f1fac38347038fd61c0a38fc8030e3d1c0640187008eeb200c3ba474990061d22398c8030e61155640485548f3320243cc475790121d5a397c8090e5d1c9e40387268eab201c3aa47cd900a1f3a3e5c80f0ff51ee640787b88ef3203c3bc47b790361f323c1c81b0f6d1dee3c1877a8f7b1f2c3de468390021a0a3e7c7fd0d051f363fc86828e531ffc34145558f9e1552393c7cd0aa91c7e3e88554805b1ca4016471b8e4e00b200ec71f00391c6638c801c8e0f1c6c00e40058e0e0012382c70500091c0e38180048e031c0400249d38b16274a52dc5f314c51dfe2a3877e8b2b165452d45798a9e15e2544c2b1151128fe2c88a3e951f07dc5474a6d87a629b255cc1f5047d2ade07d84f1156b)) (q (ReplayFast.packedGroup 6 0xcde3ff825c822b02cc057811502710b562168a4e85a7015415dc33b066625ca12dc7b7101508c621687ad12fa282a117c3fd0975085608e830e842702a4107c119027107e6010801f0c2d07be192837883d70b3c0fc82f083cf0b240fc82ce834f1f543f841a38a921ca452b41a1897212f407d83d50049060e2a682470f9905560a9860c82a30b742ff86ba8223153412387ca816f17cc2a3858b0c46060c36786cd0222054405b85710efe274c3ef87e107961f544de87f3132e1aec32f80e903de1c541f48720816f188c0c186cf02a21b342c585470be605543f987f1149a26f44cb855d0d721aec1e580e903de02da0aac62303061b341f781550d9e0544088858b0a8e17cc32f87210e121e743c781a10aba260c40986b9078e14cc20b41a187de0c641e2835d09fa105a0c1c6230b16151c2f9881f103a208452687e1137a1fd44cb855d139e068435c86bb0cc207bc1e5820b01d21bfa0aac6230b16151c2f981550d9a207c4108a4d0fea2abc2ae415582aa188c2c585470be61fcc3f887ef149a26f440c89970aba1ae435d86cf03de0cdc0748151016f1c5c05b41558c46162c2a385f30cbe1984208837d0aba1f4c4c1881910261b3c35c86bb02a202dc07481eb0e2d0546311858b0be6085410689cf0fba19820a2c2d7098e09744d784468283149c32886da8217046c04540b787de04444af40998b8e025e008839c809b18d42c0403d8d2622e2016c50511e900ae21784a88053000c426401b827a079c0e340198b3a2162007c14102b9000e5878b210a621fec00d88bf0052000c24c848f0906125412282d700320a4c41988351062003c28685050079006612282d7009a003c015881110161d9c3bb8819140e0afc36788350216141400c402b85ae09145298097098e135c26c8763140e20d428689a48007026416b8245000605642d085f30d7620444058a4d0ece1ddc40c855f057e28441f8810b0862257a001c09905ae0914001881110161e9c3bb8819057a0afc50886cf07e2042c30f86230032257c251842f0f9a05145b28554800700b41438293013213cc16b82450a62294c35d82d90a0e135c26c85ed0e0e007438b87150e861e8405b850d0a1610b44af862b045e284440f881d10421f843e687790fea0af415f802b041e02fc00187270b2e19942bb8357082d02de41783cd1165026616b82450a62026440e8a1107e2050c0ac85a10be61aec408880b149a1d9c3bb855f04c20af415f81450a96042c01b896081330b5c12289bd0ef2294c35d82d90a0e0afc2fc80dd0351025e52984c70cc5003e28583ef07ce27fc41a85ad001e281c3b58382809b20cc46e88c70a0a16b400780991022204c40587390ece1e443fa8819012d00a600d86cb117e14c4014802d02aa2044409880b149a1d9c3fa8819017205642d085f305aa118c5b081a3161a1c5c1f483390f3e105a016c801017100a645f801b00521b2c16b8245028605642d085f30d7629ec4088813101608c452687670fea20642af8b0d04c2068c1f483c515321c5c026873a805322fc400814280370b5c1228531117e006c368881f103a1e9c3b387e1137a1de452986bb05b20af415f85f90be617b406e87070e3a1c5c38a87430eba1e7c0a184c7005200ac0e38b01004e18ac10787cd017e000c02787270b2e15dc3fb841706fa1122015c76702a2051413084410f9900a6014802b05a602fa00dc8bf02aa006c40588190d9a18a412282d710221d9c52682f705f2257c05c81590b4217cc218855e8037202c40c86cd0c52188c513802d05260bdc17a82f905ae050c2f98811149a16840ac855f0a9619f45868767048a098440587830eee204c3fa895f00361cbc3cc82bb016e0f2c255401b949a16840ac855f0a9615345868767048a09843a8895f0e4a1e1c39d874d009a060c2eb801b04620cf4333837f034d055616b86bb0be602e634388b8805b0bdc17c82d7048a00b4408880b0ece1ddc3c18819133a097412d86cd144e0544314895f0eae071c16080d9006e1c5c58886fd099202e41d2402d85ae1aec2f685f914a60b6440082f7005a2bc431486cd103e20743b3877902aa131c0a1c689149500b617b82f9048a2a7c06e87690ec61c3c3bb881905821b34314865d0cb6050c0e3802d0eb9050e0a88143034900f6109842d05ae091452986bb05b2136426b85f30bda1c1c38c87170e86257c508881f103a27a43e68779057a0afc0e280bf007a000c23483570e3d141e284850705ae091452982d90946132426582bf0e2e1dec4af88251421269616b8245165e2cec5828a108cc70b5c122877710320afc50883f1021626920d1c65f0346198a5a7c69311d52d0e4058783094d205e3bd8816816f02ec05b80588d071c4434147f792be2a643fb4b418b42295a587cb0f16421bac4614a5782b2295a599c9af08912c3e3fd884c8e53260c3944a1185ee1e5631586ce8ed71e543b54747803a1e8216ac24505aa2cca231c33b0bea2c321e6cafb110904be2428afa812f2844007825b0a1a142c1e686cf0c561c6c4af8747169e04bc2088463012d0f363658af10822197c1e68b0e967f014c2244b35890225aa3fdc8c1052a1fec45f47f78c5608bc3fb44d589aa0b6c35e42d985b22cc62fd86ba812b27a43d38b15012a28920d0c9cf0be606844cb4b219642) (q (ReplayFast.packedGroup 6 0x11cc35383bf16ea2de40a183fb12fa0ca41d083370db604844e28b59006a088c10e872300fa0044006814d02e6008c1028b4b07791c8e238832907f611cc35586a70d121a1c342868b0e46004c0858007037212e40b883d50bbb007c27843378d0a1a242388473077e050c19483fb08c22d5c34586d70fe600bc0448081023619542ee82cf066e02e4599c5f3117d0cde4348883166620bc458889d0512014c19b47f3806a193c11283bd0042008c1ea82f109720b1c3c8c04501a50efe3448b5709b611c41aa86870d1629a440883bf0fe61e421dfc4db14d22044239847107f60ca41df83bb07ae2d2c327803501022df44344b4b8db617840908223006929a635c88bf147f17cc45c47f38bd229a405c47918d122d5c0a184db0d561a9c1aa86870d0a1a2c35c8811149a1e443f08b4b0c2602e45b287f3006a100c5b585e7151e1e042ca8a3f11ca245449788d10703167c19c8380947f28fc5bf858f0b1623525bfc5470aba15d40ba81b9109e0ce4428459590f621b443b859510d51fce3f084730242020436d861b16fa21ec3f9887696fb1e9c26d882f116a22c42178a0a96cb193c36d82230bcd2d2e34388b916ae050c34484db0d7220441aa8a698fc222fc45d85470b1615c4520861b0bbe22f24c9c54714d11fce2a3858b0ae1136e26d88e1098e240a391c035001a022c5ac8b4a828711cc5ab86890d0e1a1434584bd096a046c02280f1097e2adc27880d307c2264c0a1836706c62df401a414396ae1a243438b651242244c4928143119e1fcc49187230bbd2d965bf892f123223a43f488d4932720145b287238e46264a5bfc8bb115e22c42c5854706721f5a5bec00d060e2dee0ea82c696f32ddc25e84b501e20f6c2784b7787e60f442154b7585da12f425a80f107ba13c25b9c18b04f52dc609c813b01e600440574b6f83b2185207bc0f705e12db60e185e696d7149c5b4c36708e12d9e1ce839f07b20d425b2c5e90bbe20125b1c21d037d2d86090898896b30c341858034967700440df4b37845200d2599c8b308e602244424ae389b61ae2190c67d06412b862168ae08fbb163c3ee4003833e000a3f4c58f0fd10d76149835c828b10bc0a240298d9200a24c0c28913011f762a387dc834f167c0d340038d92000a4ebc59f13ad0cf62d3833c86bb169c1ae4145848a0512014c253005117662a485d888c71684231431f863e2b8a575c32315d5055e2c881568e37152438d440f8c82103a598c6470b0d134e0f484d296570884595497d87f625f20fbc14903ed042e022810a965f0e741fa83a09623299c44349ed93da00d23a8c0450ea12c3e02f8046960b0bd456a4af189aa2bc2580c4f9098614da557c9ad14512a8e182827a94f7020c150827e8d4716243514a6f8cb21bda19bc2d7066d296e029828904b9295e28089dc92b70dd44ad4a4f85ae1aea3f4c5470fd1292e2168a669413076c2f04a07830e09ea4ffc00700d127d62e683a093af0ce426787d693a718f44fa49b394921b3a3d8c4fd085a133c3d849af8a8e15ca0b6c14702d926962fb871492fb0ca41bb497389b21af219ac4d7066a11124abc4a70d720e8c2f485de906b27543064825877212d2410c5b712ad1ffe06882cc8e8f1d1c20c47d78be61f5a3fdc4c70d711c6e2cf871a8fef034425d47f394de133c3f889bd1315069e20a83390cbe069c2ae47e9899e1f7619c87d68f5b02440554795816602c4020809083df0e7c0f783a08bb317ac2ec42e585c60b940124723860e193c36d420d841a1e5216dc6b90d7a17e416d87148e3717ac504443d8a42033425c443b87c203ec0124251887610f2015c7b9094e00ac36883ed021200dc06c82170e361c944af87430e021cec05e82510f95103e2de840b831a1602070c40f0a6e14e420580e10e451e861b2800c8c0300743f48600845f08bc25c4431848610c2033c0f700cd0c6618c8b628f3f03ec07882ca8f0f1414366477f87ae0ef23bec49301550f4e1e983ba8ef703bc069476b83ca08220fbc1f703b91da627e853682ab0cec19981548ec7054c123825e8e73014c39c475793ae26721d2c64b07491d4608d808c8e9b16f44e647398b4e0ce44d9833c8e5310d427a84648e4f1484239471f81120a0a028c2df00a2098a389c9e90a6914ce0cd82290a650cf60ac833d0cfe26622b0c62d0d9d0cbe197854b0ac119e633c81c08e1f14143684467886a13d42334709899e28a231cc6390bbd1bfe2a885530e01041632685230db5040e08181050da11b2e10e823e8d6b020c24289c08ccb0c1436d4663844e066a32ec06f1629196e26386bc8c1b10bc26384468baf1ad405445c7860e0b1a2d6c4cf14a5165e31b86f68ab316f42c045558e920572299c2210bc1142e0ec85e68a1308ac18b450783b20c1c16744c986661c02255c42f141a1414389435d80a60d72251c15914b50cf60ac85a7067909c60cc8586821f0bf4138810f0da1123e16e8b30889313e436884a905e602d416444318a8e28b220bc4d70d710fc627f8b3680eb01d423342e18e0e1df417043e9819e12f42ee82ce834716840d143e785f22a8a074c0e901ca28921e6c48908e50f1e27a8a32874b07642f04383937a0e0c35c43858c6a27e21c1c9ad0f961564222437f8a96153437c435d82b20e1412f433d8672266412f867d1665) (ReplayFast.packedGroup 6 0x33863538c7698cf1494068850718cd337e0c2822c989700d406782ce8bdb312c0c980348bb717b42ed8a9a999b33344744cdd83b60b3a66dc8b919b317bc45e4cd7899e239a66ac0350322312e625803499a7033c01a44b78c6e309a046c4b7011933460cb827a999f32041178a6d0062010a3abc1590ead33364a084cf1231329e6538932999732c435e4cc980fe00d2663c96d1139331658d86cc99872314660c89d005221a265fc27b01360a0a65ec8a7005221ea65dc045001912de091811b096d2ca659488ee9973075c0a64b1b963622fa65bc8b1118622dc38488b2996b0af408480be838f0b0415f8211038d32ce01a80c7194932c6638889c995f0ffc01a4a2d849628b2656c8f3099e2372655c035158a0032020c041001932a61258884994f133c48a4ca5839a0092651cc89001932860af814c993f04e43be4c9d914e294c43d41cd8c9e07342f04c9b819a003264cc5f3149d315e62b8034992f1c345274c57831609ec14182a518ad3256329818d0b0d324e36d8c8d0969143e28784709923224405b8894991f22ec45c88c3016e22fa646c3ff14d9322e16b82c09913075c2f04c87818603346438024990312d464084ba990f2c5c0064b8791062e1a642c27b001a064401a4c8382b2212a640c11f00852cb623d89c0869f2cb41a783dd096931fe45c895d11790d461ee845706a131f645e85ed117d31ee448828b10e931e60e985e498ef16246204c6d824a31b247cc8f911e9205e638881698d700241dc8c6a98eb231c4708a3311d131ce2708024902f294c40b82bc98e30b5c4344c6f95ae2302636c031023a29b425e4c6b897a03c408e80d298d32244148883a98cf00d41fe87f6983b091460e410b88f211c4245810a98cb24f42f6894298c702ac13b80b2915b2c844564c6180660c3a62fc89b0516220262ec36d0019316e4578c5994ea22ea62bc045011931560b7820898a703440064c518b8209c2627c81d0da130f64a788c08087010c61e4805900a1aea626cb21113931164028c451251312e0ea814c98930c1c623c3090069311649d85eb1281310e5f3869e98831a744604c3f8456088c2f04c3d81da034a61dc24513c130e605780b101e601a261bc8e9085a23ea450c8a3085a2282619cc3311c52126424869e8d4b2b5c352492d929223fc27e891c86af0d5c4574923925a248c2a789209613217c492893f161221ea61ac67f16d530ce267891298632d044284c2f8d7230b64588c2b899e22da614c3e10bbd309e01283b11585309611383169847046c0228090845f08bc53684ba973705845cd4c2188e211cc1b98081006916de2db858097e30dac5f84bb385da0e6a567c5270db21b54567819705062ecc2378ac4983f09e42c34c1d85ae293c40b82be983713045054c1988fa2da260bc18b050530561528c109817300c2948c0a9827061c38f4bd58ca22f52608c30d181f01fc14045598c7a15620a2c053113a05144614c0d86e20032605cc030a4e00d25d9c71f17662fb4604cc0500191c7e186871e980f30042c34c0586e2161a601c08708f1300631f864100692ffe3a4871897fb14a4044857d08f12fee14f8a7697f31b7c4994bf7837e06f40fe823e97eb26f45434bf38b02065c4f64bf18b86160a5f7c197061609ea5f6c6510ca600d22a1c0af015203ac2a18138976f14545db4beb847219ea33bc6770ce208225f4c4b9096a03241d8802497cf20bc14888848f4b130419c87a516f92f961858bae83af075c01a45b58b0e16042da837485d316d44f642e785d20b9c0124be3860a2a8c36d8283054a203a5f0cbe110b2166c4904be18b1a169442d4bdf9252169443142e183e60b825eecbdd12521a144934bdd8d1a1a1c4a24bdb970221f434a892697b30b1c16481d3019200925ebc5bb0c7e2f561b4858297a718f44e9857f06d22712517c2a5145d2f4627384e300492f3e1018170979b0a9457b4bcb8a46149401a47dd8bde1f725e4c0fb05dd2f1e267895c978b16fc1cd83970936004a5e1c60b0bc12d8613f858516c216025e0c95111752efe1ff8bbd897a26a425a8aa981e21e42277c125155113b627684ef0049077611181dc97770fec19483ba9773002c1da81de976f0ec401284e1018612e25dac5c10b012ece0438282976300bc0198375001202325d7c6530db51e4608d8790975b03241664b3b8b962cea5d5c04700192ea6092811d097127ae21689ea8ed3145c28d8034810b021400647478242011a072c4cf09fa28ac216881f103a208c3d389e9137a1f245148a2508ca1ae435e8769067603941ad85ff0e8d06de0db80128ecb0fcc3b241438dca1aa40a14ba78cfa299a03cc07900192e96066831300192e8e52386b8974302dc43d4b9f8246049413e4b9d890e25f25cdc18903792e6604280cd008d2e5e2418470972b065c2c04b93948e25725bfc48716fd2e4609285810afe10044e24b8f8d4e15fa286c203058d11b628686d1021a11b2319c8190f061b4436684a7042e0fb43194b8d832605325c5c6a70b012e2612587f2970f219c1258864970b1b8c43d4b8387aa0ef25c0c68b10d12dfe4b5814296fb13d429b4b6b917622dc45f88b9116222cc5b2c547099e17cc5a5c42d0fe7096c35c472382420c3a1dfc4bd096a03c40694337872e0ca41bc41438d121a1c342868b08e2)))) (q (q (ReplayFast.packedGroup 6 0x21a48ac8b7116613f46a5486788e62e7423c47e38092289445945eb890e11cc69b8470834f22dc45e88af0bd6069a3b8ca351229021e34380868eb7294c4ea8a0c8e730cb4384412798c21b6a07ac0f5024d16566158cca810f230c45c88bb010e16543728d728cef0d5420483968b2b1bbc043456185261ce2280c289105d021e461868b010d13565a588b2810f22ec280808709aa2dfc3df848b116222dc45c84cf0ac2204464e8aa9115d15862678a4d0f4e267c2ca4501916e22ec26a8c3509aa22c42678ccb10221e9c52685010d0235bc45388a510ce1d4c12c84468a03133c3f144d58dc6021e04386f48867247448989150cee247a156cba713ad055e4a488ff125a352a043c8bb116e230c04381571162133c2b04157850a0a8c15688b1113a231455e84cf11722214426854702ae16440bd8a1515aa1db43b8876f137a1f2440f84d50a01021e45b88bb11861d6c345843319c222c4267896d08e611c45c084b9096a1e4419483fb0042035c04383bc92db133c243848b16251d6e45d875b11851f76576881c8eb71a2c45884cf1afd18c626788af0fba22f2221c4cf116110ce45d88b7097e33846c0868b0d521aac5c087bf08e211cc5b483630fde0f541de84f101ae021e44e8b21117222c44628547010e230c55e8547048a17442508ccb102e204440581c30f9a20643bb843307ce25b44f080bf0c3618c43a185e10eb617a400d8442810f11cc0438089001a321418a89c51a8208e40dc85e9029e230c221c245199631c43f98811149a1d9c2b1844304c12c4e45c8b1310d1360625f88b10d1635fe44e88b90a8e21a412287e311851586250889d11620a1459082a71172151c2b088c4962722c44618ccb10221e9c4cfc8af105e014c22647e3999620443e6842d116515864618abd170e332c638881110161d9c3e688190eee10cc2b083e70d9e0af415f88690fc618c400d8b13133d35ee2a383391af528d648988e1123e21cc42b8917111e164451a4d7d801235c425e4d7b8d0611126bcc287052620aa6bbc287100115062a080ac8b2b165443a4d519aa221126bac3e10c3135ce45f80b711892aa62f987e892fb051c00649378d162c823dfc97d08e5140628087be8e1b2f1c386893692fb11c44be87ef896a2aa425e47e58fca1fba5a5c4cf16952b4e56988689ae30ffc1de4d6f848a21a202ec05d001935b645f8a3d117131860188c609ad70c2c36d499f933e02fa6b4c88910ca282c4154d6790ea151c43b4d65806200bc32a4d63890a022a6b0c7cf18e612d2558c64d15612ede6398bb70969357e09a8544977f100c5df4a1f808a287c25e83d5097135766448cb300191f3e1db87ce9ab70edc3fe4d59822e04840584c29876230a26abc11d0db53556021845e9aa70f8425a4d5191da23fc506887e9a9f0c2468d800c975b044c01a463987aa12f2078c3b70aea03c44b842e3876e2eb20b2c2e302c915d6552863884db15d413687b699af26f44618b1598fe30cc66b88b1178e22da4d7c307159200323f1c99d10d1198603e800c84171f8c3fa8627135e082c330441388262c526a6c547132e05542ae4d4b885a2bd26a4c82f13c621a26a3c1d30ffd351643d89e310812bd65768af480c7125c1558063026a2aaa5d6c7cf0ae119de05b8918839f23ec05b88fe82cb073c0b28676946b090c2a38159050e28d428187de96072eb40648af184460b22569c2450f6d1f5621688888ebf2a9431d8ad28a071f544e18b030f951406280850309aa2bc438a875f0d9d350e0a887149a8318e401a863b191134fe1dc87ce8e8f346c3a380349a7b032425e4d39819e079c694479d81a2346c4df82cf0a42076401a415782ae17fc3ce4a158bfa34e43cec70d142915c65e88be8883318141d88423068e138c1f143c987ca15c2081c5390a6e040c390879d08320cec1e4855c82f305e431889ae8d6b1ad44424d3b92f62fa24b9c2df12e534e619d85fd0ab934de0438363001934d64348a4f1185135e26c84d70e2934ce03d800c9a63293c43440f181e212f2697c0c7097134b616b8245057934ae14a8299105134a65e884b89a47348c46c4d27877a1fda692c0c905e1348e46384cf1199348618183010069347e167822d19a527c64f886ce9a17034468589848d6b1ad44174d1d801a12e425a80c9075a009268dc0d1130a079c16484bd17a231cc07d83d509e134660678d1783ce0684164496792ce003268acc7317d12a4e61f8a9298e7137c6394d13987e343a688c97d08f1343e31d8b6e8c730edc31c475f8c621c8211ac7210ebe08d2686c3b30069177601185dc9a1712f41ea82e51a130b24166822303bd080e10182f09a0f00d406784bc94bb11c42428a5c9727323c462419b9726066a682cabd118933be4708415118d2e4e1108cee8c5b18b45c94d03937a31fc4614d01895e079c5e8408d8552023267dccfb10fd33fe28e8521006933f628a803499f723644768863125224741ae884499af335c48b4cf9988a207c52688b910bb217449b887890bb24dc586885c99ef008453184ba99eb0adc13e4cf383be0884112858690a321b40ac8850992b32542e74cf193aa1c22677c21b041133b60e582c699d722f451388be8cbb19744174ce9831608b2673c6a119cb2214671c28f1099333643d88fb11d2333444a82311081) (ReplayFast.packedGroup 6 0xb1c16781ff1a4915d62ba884490cf07ec3ff486380e21bac5c9465d916222cc32e88848fd314540a140e581ca080a3eac8ff11da24a446c887f10c6211421685608f3b08f40fa81ff058d09ce102817080df10b43e5876d04e601bc4174771805e00cc1128b37059e0b1c0dd80c904051c060fd8a59059918c64c281d5039634722f5c7d51115073e0e788f68af3090c52d4575907a210405b883a86af0d5c459451d913624544494143810e033c68d8cdd0019021e0178031135d01c603880870dc6147c0a1450d80621d1a285c877110221fc5d088748603014c13041ed8042007c30c4173979e0b1a043c173010e13cc345868506021a2c0b981ed1899140e04182a914762bda0f6c6850d0e01c40b980870a42147427982a7006a062c13d850d05e600d446288c303da30fa221c239031606fa180c8c5118622dc55d881d137a110c6654173977201c4318868517021a2c3438173060213cc462850311862d743b845038a421474279850b116222ec46188b7099e1c04442884d117200341218159050e151c2c884310a062072180c1730d0a1a1c34580710aea121c3188bb910ce11c4461877106aa231445887e910221f8445d8885109a22f40bd857882e71a14343868b177215d403884870c620c040b984f30a1b2ef446241738d0e1a2c34284870bd62da43a38d2119aa2a3c286817286030c0467f88668c772bc4166450b877233fc31d850a8e031e7401a82f303b21b4438087fe86030c04687435d916e2214457882f109a22e4434824306b92b7e476884519f621fc494886311b21a042b04631918a1a1c0388bb90aea2b7c342863117a62c6a5decbbd116d2c6e34284870d162c6c5b4847108e60ac43a3836300fa00d40068239030a2cea5e9c8b709e62ef64618b5d9162133c316c8bb117218b445e4adf80e22ee42ba84870d161a1443384f30a3a148446180351a1e344c17981ec90cf2b7c5b48bd28c63121c1538bbd10ce2d745b48089006915d6345868717721ba42ba88b10c6222ea3f4c8bd178e22e22bac6e900e215d428e8521116222ec46187e9116d07b62f481ec8fd322bc45c87e9006915d656f8574936f05c43ee46318c6222da433cbbd054e26dc23c886704fa061c25e8303138a034462e45758aea2f4e3a38034977b0a9c5ae8cfe8c63230c31888b88857053c0dd43d9873e0e741ec842a9707206455d48cd92262464466871b122d2dae25e8b8309712c6e2398b69143e2c6a5aec30116e5069e45f81a711712c6e2398b690e8e022a581c21f037d296610382f08303081c0c04a3b938a09fa1adc35b18f128ae5ae86bc8d071a0c50544c98f4e1f34222824f049a132250dccd91185279e1828a06939f10b44f3470185a2292229ac507099b1c4c01a41818c3235d40c040718d1601c2231c2e5004a0324684435b89620b2a12dc1e703bd01c6343807082ef01cc44240e581920b3a039c2430f9901c643488b91162039412d88bb1166231445b88bf163613f4039884d1476162c27e8547085a29641ac835b149a1e9c4f487e10bee118c26684d10a6a05e40bb871912be01c43804073916622ec07288bf0b1622c445b825b118a2c6c27e8547085a29641ac835b147627a43f08535139e01b40398175136e221212dc6dd04b621a2389c3091435141e38980d10a0d286e0678cdd005e14946a789af8772341a389c64f03b226bc1dc85e687e3148c08283b70c9a25bc25e85dd1aea0b142f1425b918622e445988bb116210b407288b716d622fc12485f30b1630bc4088a4d0f4e13446a6410d8486096a081c5dd1ae903963748869118622cc37188c5116222e432c869b0ae60ae445b88bb099e040c07289c907e2043438987c68fa713bc0f380f7008d040e21684cf134603944e48a1b042e040c17f44318da21b34179861b1591040e4e484fd145610b44d18547048610c43e687b70ade0bec3e387d3020507b60f68c2e8aeb0edc69e8574957323bc48f8b291292226c55c84cf04861fca56fcd130c0e2a945f48ab716051fa63f485e91a251d1e01780cf097212f41ea8ab70bba13c416680f90e8e2b7c1de800b03bd2b7e1dc81db0019073e0e788f4922b324444c45738ae623023eec1c1037a086c0ce45739702230456f889d0ae6245428984f3116222cc21686ef0fb9245648a8adf95be22ea5dcc6850de92b7e2a380b8932f19f412984cf19962d7c40887a713d20c8423249159176227456f88b1132e24523eec8c50fba331248ac8c5117e188c48a4997932e1b744614adf932e1ba44614997913a22c4459842d0c4e22da268c05509a2111a266cadf0bee1c5c2668055088d17de2fb815b132d00ae217802a85b70b6416d4ba78022327a558c0cd1561205e12988168a87010c2a1474781a21d1a3d2c42d0f492ac65588cb2902f091440b49a386b6268a105c58b041529761b88a5c8007094c00140f18a4603c20bcc59102f12e7622c8cce96ff1b945bf4b7d89822df2589c51f17792bb62dd8bd28ebf007c3af49af8c9e26ba56acc6713092af61228c8a955311ec2874a3598d6209250ac42f183527860cb8b2493ab094c61e43d380662ee2193c32707a510ee103843a82fb1c5c38a895f02fa1be2313c245099e096c5294573810e23020bec62702fa15ca4b6c037038d24b636d827d0c8a190c66440878d0a)) (q (ReplayFast.packedGroup 6 0xd20a4c07100de02340a4802f019e049412d41498b7203941ed8149001a00d40b9c60713b505262dc80e500121bbc29f40e5880210142bf408d8d0a023403784f300e21a2c0b9868701ca16242e085bf0292033c0928cdd09d10526038806f011a1a2c0b9868701ca16fc2e0858909e600d40c084e881cb039401780cf024a337432b835c81cb0f6c01a85ed03aa0604072814882e733840b94181874a192c0ec85e70966060431d44e9917222c446284e919d505ce0b986f48a7f14bc6068b1a87c7048c09287d284b7096c167417380e20234037851507b633f4104868702e5082632581d90bce276c1dc800c82e701c4046806f0a2a0f6c58d868b006a181c4ed800d064a0d9419486ad02e605bc3098c4500de13cc30588c30d72201425f82d10976082406480250a7e0f8a356c21f04361602305c8111016293440c8ceb11de250c49e892b0e36236a303c221044a16020b9c06f00e21454046803507b62c6c345818d176a08944ed800d06ca08940b9860a811b01c40378401080a33842bf406f811a1bbc037456191ea22444c0883a85cf0b9c43d44e999f20ce4457435b91720d4652588ae85cf23a461b8143924a210442f856111a9021e52687a710ba0ce44648a0d106101be3538071011a021c26f806f0d0e2e0400582e70dd6218c5788189032a12d425f835106b6050a26fc373172d0d6e20e835a80df338404686eb00e2021c34582e70062218c57884b5097a12fc26f80d1001a13a41b7832b065a01bc34388c3188a181c35c406f831e02440c7817517021a1c1a98495135e22e445888b3117a22142a482430a0201ba303c811149a22e4565885c8ac729342b182590f990b9e1db86491ac1021e04686ef010d08ae0e986070bc105260a381490b0208ac16341cb96322312043c1cb011a021c03886a700162dac067803503aa1a2c37583db058e002c3ce83bd096a12f427080cf05cd13a66068b9683971a9c0e542039172263445e41cb810e0234375807104520fe4606800d0d5a0ca41b284bf1a0e00bc1ed84e90d0e02343758c730396138425f82c700e2160434582031702182c0a1828304f60aa45d8460b843e1dc40dc82b1002913a60cb818d0d0e2e040a1c8b1118622fc459842d11722214525824311a6068c42740878d4e021c0ed808d0dd601c468a801f02860bcc1ed80cf097213a416641438286182c10285ec810f1a9c0434609801a0ee43fe4087811a1bac0388a3b1a2a021c1ed8d1b0c16003430483b9006a192c3fe4087811a1bac68a801f03a6021c3f4800d17520bcc6a384e9897e0b444bc861b118626cc46243f981a213a44c2408d80e22ee42dc808d0e8e280c1fc803110c6065418b479d80422ad23a3c071177216e41fc863f15e215fc25e836f18a50fe65dc86e9011a01c42dc83f88c83220449e892b0a922ae207dc5dd09e2077c07d87fe8c730edc32489908a1b0ffc1fd8a2289d318e440643f987b61a2c28643db963627144c48580845708ac32b408d80e202342dc83f913e60f6a1fcc08d0dd2346c03885b907f200c4019863f10c627b42bf836f001a06240a58a8b059e03242dc879d14e21a2c52c43f980e216e41edc3db14060f8668c803487b71ba468d80710b7213a400686ad07f20ca468384bd0c8203242c084f104360f841ed867a8d5b12d425c80cf16360ca400644e99a36182c552800d019226d21fcc6e90bba01c42dc85850afe190459b81df019e1a2c1eacab705950d6e1b48bc482170dbc4b2408d80e21a1c046810b0d0a346c0818b7507aa00c41b98aad08e211e41ad848b01161ab451043d580e202343428d1b0d0e2dd408581030c160d6c3458747156e2dec01a435b8bba0034606832b07aa13c4679879e8217261425a84b906b60dcc27583ff0216288c006435b930a12e434586850192033c1ad80350c620b1c10185ed181a11c4356822886b712e406480cf096a261441283b1001a2f64173c2030bd90236274803300621a1c038808d0b7e0da44f683f905ce1a1468d835b0016263c4fe8bc486b72dd44b342e789d201c404685bf01672bc425a408d89d200cc018868700e21a143458d1701922a4409c808d05ce177455b82c703be052c43185c10d5a1abc00b80b2811b13a40188d17019204e43458a910d0a346c343807109d612d400683fb15e2263c04686ad06b6005c3d642e7955a0b9c08144eb806600c468684b4816702cc13d835a811b0654511831304f60ffc04644e98d0e01c4342868b1a361d1c27585bf09d2040c55b860b058e00d411481d50f4113a603884eb0b7e345c06486850d161d1c68d84e9006a08a43188365001a0b1c1018b8c89d71a1434587471a2e032409c868700e213ac55b82c7006a08841128bb5152a1602275c6850d161d1c68b80c90272346c343807109d212d401a8631058e080c2f6800d065208a42758a958d5a1abc00b8cd10f2a0d6a305c143074a00d2114c5850afe08a432b44eb8b822a52274cd1b00e2050c412800d1592192c01a435d8b02064c0a58c4a86b70d7445842e789d20b9c4bd84eb0c16074c1ad4b69854e29da5aec8b1034f22e445e8549034d2c6e2c28b370afd2bc61ff83fb0afd218e2c084030b0901c643186e500e1218e03886ef10c5296e1fd83969477008c26f8be8935f00441588c3890c71a1c43149159a3e) (q (ReplayFast.packedGroup 6 0x16644674427929a1a721aec67b069f17a446942e38c8a0c1c36d40b38d12230434980b304e322e450b869d0b462342102c94f0d4105ce11d81c1040a19ea078c03503aa312416340b38d2605cc05982e301e21b9c28f86df04e2191c344834f097e139c5e884e3154a109c2f081f50cf61a5c2c485bd18de1a74493894510c222a43ab887c869f03c45428a350c8e12d425c849d076204743388d5c85c71a4c05981730a3e2a141388a35069e081c26e8b2d0f5611ec0908d5484e3191c28f863905c6261c01a41fb8fca197a059c1730a3e07ec31e8a81016600bc4bc85bd04e102ce0b980b303f618f4274835d0c13147c0198373024e300c3d0435d9502271428f835d0b0d13a60fd81730c7a2a0428f868918ee1272272c0cd16d50d761b887e908a211ca0fdc173040e147c59687ab1552046c1b98371132a1fa46248a8082e707ec0b984dd0a261eac4b88825150a04741ba89c5166105ce34981fb0c8e219c0b98a85146a081c0788375166215fc4e282270b7a19c408e830d0bc234a40e8819882e707ec32388670d12148c2928bcb0fd605cc207835d0853191c33583b906ea2cc411086710bc105ce291852502e607ec32387eb1796219c344842906ea1a3c00483b919ee1822214cc95163507ee349894303f61a2427284dd0f5612d424e8baf0db61b9c3288035175a033421489f7188110a626e84e906520eb42c28429031e15142488881918220365f386a089cb203427289650c7a22024c6c5a9119d259634489650d2e26024c4c6db024e0f6a4c0cb47118125960fd894312f2219c4ad896492f300c43e9495b8db6256c185818f006a0fec2c1496583f61b6c4a18867097a04744e6895b88160c3a406c94303f6127436d863d040d127625a8af109391f9e2cf892689d3256c006449d897204741ed428f800e0bac0f24271806204741868b6b097a002c194827084071f9c10189411276176449441fb8d26203431e86890a2614942918943006a102c24e8bd109c608dc2138c410cf61b640fd822d032e0a3c46b89270b4e2182147c85d0d4221641478890893b203429285230c7a250c01a86890a26102c433835d89d2005c004835d0afe160464084bb064a065c22f80d318461a5c159849d01d602a24a1c68918ed102e329840a91b7249c4a288611152225c6bb887c91a7230c60e889c90cf02cc323850717960b8c6238a848217042c01a4849860e3402059cce10165081e34482068d5b194401a42078d1e1bda059c6890d5a18e44a188d30c7a1b7c36d8309006a0dbc0598693006a12fc5e882070b021a5c434818913aa1a8446b8939124e251443085ef0a9225742d388491021081e00680d1097a0fcc1fd8583033208ec33d820710cd234e35688d311b5250e31c8665060a194469c803491a718e426e88d30f55236e35686391102139425c88d3896a033c578803491031a2437b46ad8a461494289880d0c7a00d436f86d90d2e181c35682cf058e032452c879d084e19ea431ca1b117117be49c89270bde251242ec5a30b4a213a406c6890d1e2032424ca4d0abe21240ac887c901b144c37b47e98fde0ef45b580210f2113a6291852509d11f560c685828fa71b6c08e8b6b097a0ca42bf47ad805e1b6c08e8b6b097a002c1948c50824f194409344a38a92128a0f2c1e518a91e861df8d0d0a1a00323cfc5230a4a1b645b980348ee329343a945a18b421f5a3a3c035166e2c0a375cc61061e27145b146b3917a195e30e88ba8baf039457884bc8ac3192c205453f8c92356a274c37516350f8e0c782a707ab2d8453b435d95e20ca458d42a387720efa043c06f010e14941848d188303033c07dc3090301021e03786e300de01c41f18087060a0f541ae800901a203ec1648523006a1b745f7850705460d4a1eac19517da2a8c359858086bb01bc043807106ba195c29180350d662fba1aec08700de01c42748523006a194c5ca40878d4e021a0b9c00b006a0dd43298ac4810f01bc29f852300e20d740438035060e05ca1aec0351892194c1ae40878d0e01bc36e83e300de14fc28f86eb0122148c2798071006a194c1838507001a15fc1aa83290b02181c3458175031a005c1ea8561010e2e0446e8889152e20ca1eac3d5097515860648a910ac2083c2eb408793ee311466687d5117a2e046178811149a22e4043871b1a451bae037853f0a4601c401a86e98ca600341b2857e8a7f0f8c03780710c7203ec353853e8caf01c42d983e301f601c40378639006a01bc038800d02161b745ba40fb80e201bc31c800701a2261401a84bd076e0ea436e80fa8c730c1c5d7453f8d0e1a2c29f460b94ce22ba29fc4e9006a01c403786510afe0dcc0488863031227b436d82f30dba18e4578853e8ac303245488139015514fe4fb8c45002e2e0435486ab096a30e425f87d505ce22f435c8811149a1dbc2b08087186113a60378071001a0dbc1ed8baf00690dbe328836f0afd0f8e372806e86a71e7455b8d26841325ec55b4181805e096a0a4ca490d9902361ee835280df01bc038808d0b721ba407281490016280c01a8515019e04942778cdd0d162adc3ce8a1c829301c4037808d0b720394374868b029218d4583822b06aa309c06481810a2a14841f1800d0772177c2f488c5041222c21d2c6b91185082646188b70f6222ca0c0c3db0412) (ReplayFast.packedGroup 6 0x18f419b40978d12026c02080eb17a20fe404b888081d7011402084b50972033c65786890082025c3328880812f010404d80b30d1231dc0228493012e2f441fc80ea82df0c2436d40eb840a230204bc4b50972033c01a8067883e296a022c689013601040598033005e191402284e700ce35ac04b8009143e2dac0218881014b04e4249816e812f1a4c34480b3013631dc3228045005e010403383bf09ce034c4a1857f1ad607ac440808f8926025a033c09b00820b8a022c0410136191401780330d1202cc63b86df096a12e434986db043a0c2c1838aed0086117c24982b503d60cac37580d3072a00243bf867a80831a5c02284570081011604d85230a4a019c01a80b3008208bc06380eb008a2c2c64086890c8a083c229808f03362202047c34b0efa02b45d3838b050a0acc5a6834f1181010634986970136148c2928067006a01045e882370012212425784bf0d121b7c322851f09e602cc228845b008e0294047830b032231dc55f839d072e004c204818b071a0a14350891b10fa22a45af89448323065c4e940a580ce0104257845b008e01b422885230a4a00d4004809b0dbe12fc34486450a3e13cc059807b014a31dc55f839d002207aa052cac1081e0d5468187af08d62d1447e40418a46019c292803501d602cc335809b0c8a0024003851f0d120644185819b0ea2010425d845f077a0294011842318ee2afc0f1839b03a2004a0cdc30b0335064634488c100ce02cc335880c81d7002404d86df01a21fdc18382c90f3a0ef2033c697179602cc03383430d12026c28f8645001a03ac2738bd108b208dc0e480ed041e075444040ed8616064411640eb80ce02cc1a1800d0d12147c075880f11020c2c0c8828281d7019c11780b30686003404d864506961a2428f80ed173a33845318a0101d607541c781eb851e23020eac493101203c6056877d00220aca076c0b30926026c32285250a46147c36f8689060e03c406481d514b20bc4107891519c208dc0c881850cf60acc1c9879480cf149429180350d2602cc04d8067095a1a2463b851f09ce14944608207051e07ac1c7880f01d907ae0f5880c871f0a94008844283d7124c107880908b605be5d382b30159019e04d86890166064c63b806702de07ac460416f81361b7c175851f01661a24185816f101e066e0768cf482df124c22f8c8100ca32fc1e58191001a062c1cb816f075a19cc0cd802483d71a2463b851f016607ac406438d83722a3c116432b8472007c0fc867b072a26dc0c281be83d7124c22f8c8107960e620c9c9d30b76064c37440678d122304059806708be147c249880f060e07ac1678221050620320f5c51f0166019c22f8493101e0c1c29285230d1207ac62b8cf483d702cc04d85230a4a019c22f81eb060e191436f832b001a075448a8185051d0cae059849317ce1a2415a84b3013631dc322800b06560e341c8834f02e626da0f5c6450fca2b04194820680cf07ac5a480670c7507ae183809b0dbe01941c781eb0c750e3e04d80b30966081c1c74399873a0044147438f8d12230428f83070a4a148c1028c57051d0d3e5f0869e851f2f8435242078eae274c0c9800c83a308e467440a78b1a22e204dc09b040e144c26e84b507621b843d580b512e2029c56a80cd006a1a5c327857b026f1b6c179834f10d1029e34b809b040e144c3d580b30d261b8426e8971104a04dc344848d014e0cb401a8713176e00345d48113023607445428545129a10741c9845d0efa1a9465081871885029e04d82070a261eac05986930dc213744b88825026e1a24246845f169200d4389811d02362a1428c894d19c20de41ce8011014e09f41cc838e826f00bc3278137051d15ee55881cd1a51115600881ee8843169442f441d927e249c4a285f3127e21f44548927128a24c464b899287131494291864719562f2c006838914010ee601883b7077d0e3e46d893e851f00bc28380d2826f008400f87fd0c320ee465140ed8616305a052c4550fca011c0478b4d032e0e3a04dc0b30d12081c26e8513091a1eac34986e1096a184c04d8347191a29b46708031006610741fd8545073e03ac09b80250d2e004412080a5051e034a052cb090cca30f445c89551181026e103851309ba12d434480b30f56123422f869701da2d2404d80430f2200bc099893b023a151436d84211ae2002c1b2857b014a23022bdccbf04fa15ec053839c814b253c34f85890b0a0e740088198813702cc10384dd0a26123425a845f0f561a5c5a486890d26033c052894d01360e64460409b88fe026a1ccc94f0d3d029628987ab019e02cc24684dd08be1a5c5a484b50c72042c4b283bd083a0da42a280a5073125962898639075200d24a1c3fb06522daa49dcd651aad030e4b3893b004a030c01a493b875a0032318c30719d9171e31885c690cf2f0445f412b82562b1a1e5c329157d0f161e583c50a6d1fae49d854912511f960068cab03260e3e1c785808eaf0d94195468f80260e6a335c05f0926117a2b8c825096a12e41d880c3154a321a274c637045615c223dc69508f5138e2f181f50cf51276283803489230a8413e409b8cca0c141ff8c8d166e09ec62b8283056e026c248845e87f30c1424e41678476059c0e041ff81a20fe46be84bd07e619ec0fa81ff0ffd127633281e70c8a190c669447b8b1a))))) (q (q (q (ReplayFast.packedGroup 6 0x16d40594197947a22fa078c00901e2161a0b8cbc30d8e34ba078c329077d00865e5802101e205c402080710c9e065c5c541718a3e22cc0b8804109e6148c29280210a0e193c07880710dc603f444e869b085a22dc45f8885099e092c0cd835516aa1ebc4de838314a62f6a0cdcaf3163622e42df835082e32d5c07841378b821582078c0410a3e008428384f301e215cc09b86f718ee03f445b88b3113a230c45d842d142e05c443489970c4d05c634e8a170d42166c23d828502d104de36f80f1026e1a344a641378042141c28f804101e21a742b940f181e22304010840f0c9e1a74350858919c616040cb888481e31bdc46080210d3a16242b08691168d008607886e3026e147c02080210ae605c40788c7703361a8434e82851176285c2cd81699172213411c8169038206e4008818b1019066e02081370a3e00840d68572830b2b4c44e4021918203c418381710a3e04dc63b86450a4a06b40cd86950d421a741428be104720674406809100222cec0b381c10442061423182c70042099410941ad968e1a84142879f129d05c64608171026e1a5413841718a3e04dc020817118b615ca0b8c8c101e2148c0b880f10a3e19145a386a1129e06760c58be2826f03c409b840f0d2a260209bc0410a3e03c427986df026e22c4322819d03470d54560419d91662d5466b87ae8337191418380d113b60b2410c82e5084619ec21d83d70fed04de07886df008204dc0cd892710b216bc467419b9162066c46b88610b4e246c46b89450bde0ce438689388337217434e41918dbe24a20b8c0090082034436f83530c7504de2de840a81e303c434388bf117a03c402080710a3e021c07e868b0ca613cc0c885bf026e2e540b8419390de23d4429880111fd05c6459842d02e1064636e88af188a22740c88983102634d20c8c71b00c221d4494841518662d7a0b8cb8710d221340d188b8827706345da41378b82102a07ec041116103c637b80ed8d1a02ce6b688c0814b22fc2ce88b88143170c3ea409f922e244c4398b4110ad026e67788e880c32334470404591c22894479404181361b9c34b809f17a2026c020863709ce2a9458b8d3f00c2011434480b30142029400688c10db6045c1868723101a124c02f80f0814b010434480b3013631dc030809f0c6e2f442738aa5006a107c1db84e2814313a404d409f808225c40308045013618dc047c57100690186059809b0082106403084e7011d018634b806080cb00bc01983db150901860208507005e011425c80b5104a026c31b80330166106436f81371ab9011634b804101362f2c0228bd1095a1d7a022c09b0dbe011417580b300ca0d0c29285230082106431b845d011e027c09d806101fa003425981d70bcd027e34488c1013601040598419011e007c31b806700ca117436c86df008a0bac1a5868918ee029400380c700c2011c0b8809f014207045a340a581660d0c1a5809b0a4a148c31b8389001a075c66f80ed0359019604d804100ca2f44256875f179501962928523006a026c059804108320194047caa519490196292804100ca04ec04d80b30dbe011417586890d2601840c9819c80c3031c0304065813602cc249845f00ca2a940e684b680cf19d410c85e0808b1494291849d00831a5c059804506860d2c020809b0d1207245ce80a50c7a32343228643097a1fbc5d6803503d6019c636800d0322023c0c38282832300443be40a5816601141a58689008231dc052808f1ad61b6c636819a814b01140c8844f09ce07245ce80b306860d2c020868918ee1b6c6368139014a0c2c631803507160e4c008840703d612c45ea87a104f22c3a052cc610fd202920c8c04501660d2c344804118ee12d453681d1032201040db41d18166010402284b514da026c20f803300620fec1a5868918ee124c1cf801113da07aa0e4c0450082026c0e48c8d0c8a190c68341c9816601141a38689008231dc33281c909ce2f4422c816f03a20294332808e83a3199404d86df0166074418380351832308c048870103fd07463328d1b150202420e4c0410cca06de059804506961a2404d8c77096a29b41fd8af1083e2204249839f002223040d6c94f069d0116349804480cf139401a404580ce010404d8689008a1b6c31e819d81862302022c067011e011434480b318ee0c340cdc035032323045a38097018722ec0cd8a1710e9025e0c78bd4811f1a2444040678d2602cc249804500821a2404d8c7700ce11fc0478035061a1b6c31e866d08aa07aa047c41f07420e5c008836903d5019e05984930d12026c63b80670c7a07ac008866d0741019e0598097008a01043448c77018600c44bc81eb011e0044033811d01d7250c25e40678136019c5e8868903d608ec0228c7715020de4005819d15b606fa061c30f0db5019e04b809b0dbe0bac02280410d1202cc63b84b50972019c5a4845f08fa1d4407581910c8600d4066811d050609f4334866f056e061c0d6876b018506460758041097202cc04d868918ee025c25a80671692117c23e87510d2602d436f80450db60bcc18688691a1a064401a841f07520fec012839b002608ec1ae419b942e278c41d41918042007c0fc83bd083e0fec33d839b036e08f40d8827e81d702cc02084b901361a2463b8097096a2204033c49308be019c03280430f22047423986db0cda) (ReplayFast.packedGroup 6 0x33c4d48b131816020c13c83f3076600340db80d1029a07840fa86110cf503462b381630d1d033e0108bbf19c200c4078804106ce0fec1b683f5077e12d425e87ef0bba0d34063860f0cf615a411e81b3035609fa061c08b004203b40448bbf1502028c04686f702de03246708041006203c45ba80cf13522c4c605808304ee0ea41f981b70736004c06884b90bba2f24278861701f2030a068c01300861dec06981f9018719ec0da82670185033e5df8a81019200c4020836707f606dc1df84b5097a1fbc00385dd1792010c0638699027229ec1508267015206bc33140c980621822051c02101da0224067808b8082023404480ed0042022c18286651a36050432183ff080612d425e89a908e2032404184f1093e0f74213869512ce351418286a112a20a146958a0710b5022e116808a813b16c42bf408b811a02240768041011619341db89bf020a0fc44c880c901a20b140068aa512ed022e0e8804101da02340108b75011200c4078814106e6194408589a908e21bdc07e8007180e051c045857f0d32028c04e816504ce0b0c0d040fd81e20084020800d130a17740ef8d0b04121ffa046c68d0119033e5df8c611501023636f8427011203b40a083730ca226a460f80ed004202241b989a9006203c4093808d01161b0c4c2408d86e611c44d486510dbe00c403e8489011a173c2bf408981e2008401a8089019e03f418682a2836f010424f87be81fb03b401080f1006a022406782a302421c4c51a81b713520ddc07e880c836f022401080f101da00d40678041150a191c0908117023a1bdc4fc89a908e612f425c849f076213c407c8b99181a05ac00b8a0f015106062d188b882d706242ac40cf8d1a033c0db40fd81020f32067c02101e2022401a8a850d862ea2066c8b7037222fa044c02101e203b401a804101fa2a04067818119c2195433481dd011226a42398213046e17740b58363070e2dac2b480cd12fa0a0a0b5c04113be0ddc24f86950ad2002c5e6816a846f02244d480fd087a324c5728569065225f438f421381da0084078803503ba02244d4818104e20d8c5b580cd001a304c103cbe10d390776109818181da0084078803501fa033c10340fd8242047407589a8819f03c40768a8100421b7c32a861b019e03f40c087e913520dac34681a6830303c40768a8100421b7c32a803506e226e408d8af8819f03c40108035019e06040058b6a81db03b4460416f876e19341dc84bd018e2b0a076c02101da05bc11b864d020a0edc3e785e703ba001c1dc423b817e04f41604237804203c4076823704750a3e16c84d705b508ee116802101e203b41478237846e08ec151c5970db50a3e0e88041046e05bc07680f100422a14323803505e628d439181170dee22c4459842d051e2c1c2c0837502ea081445b88c3110a22e444e84cf04961cac1c1882f0eda09bc1428ce303120174546428f8c8e16ec2de867106ea1784598819982960662132ca8504770c3401a42378d1a1b7c6b6416f81da03c4010804102de08ec266416f846e00d418483e902dd08ee32683b712de12f42ee80c91852009211bc64d076e25bc69d86c703a6178a10ec0bf058103b607688c0840f1b6c31e86f681db22cc11b821d01da03f421681d10d2a22ec6158ccb101622f42a7818481db03b41038a510dee18f411d81eb0d2a2d1a11dc63d00421b6c186869d139a2bb411cc85d117108de07688c2845f1b6c186895b12dd087610380ed01e2008433283050dee190c1f04207840e084e11681d0840f084c0788021040e049c45f863d0db60c3c34e85890fa5081e459820701da03f434e821d045b1a54102421d81e218f401086db061200d410e88bd01e218f401086db0612162401a88b7110a22e43958bc70b4a168c4178811109a22bc00887a706d2107c39c839a843b16240108041113224a45ef872b0b46211446c801106d2107c5ba839a842703b453742078dee03b636f80ec83ff20840c781eb182a26520f5c18f0b6d078e03f849083ab16a42d5884e811b023400681890b0e0fec4b1408d808213ac046810a8033006449f842112490066403801910c106760ce893f124a168c46a419d83aa1f9c46b419b91c225a448941698d5211ca078c04101e201c4010808702d105c64618885049613520b4c02f0ca62ebc18586a7131103c6460802101e219146b5817119c222ec0b481d082e3066c45980f10c8a2a04019802f0d3a16241ed40f18dee00840ce86df01e207ac0b881e283d7193c01780330d8232220b8c64f0db6088c0b88c3e83c700bc151800c837322bc1c088b881e322fc5e081b9033a00bc0198021175e194c11380f10fd226a41b5868d03af22fc34e81d58b3a26320cec19b060e06743228a811165067637b80210d8a06720dcc8b3033723040dc802119c207540cd86451ad622ec0b4c5570d3a1a842cc859b129e1a841428169115d066e0cd86f683ab06e40e8c8bb039b285c45c41c9814e22ea03ac4ff00e906e6020819b08c200bc0198021175e1bdc31c86530616089c07885b5039206e448d88eb115224e44938945112e17bc2168549099e2e220e4cbaf044e00cc03289d3085106e634e8589131106de36f84268337066c36f88bb12a623020d6cb77176506762e3863112f5066e230802f006600845d786390ca61b7c059c22701e2)) (q (ReplayFast.packedGroup 6 0xd76461859511610d6e4138339167d0a8e44689051196215443888370546237a1a9c8f70a0a241a016c02d12090d4624385bf06d62d441a7c40505b10d36435871b10d90b2e4de87b90d7a12a416880b5059508261048832825714e4095853685ab13d416a434b83f211c21a0c401024600d219ec18f0b7a0f5219bc2a5181d0cc65a186b88657162c31283c90cbd084e018821286531bf41988716861f1b3c4f78d30861717842f383d707750c1e33e842f1206242c48788cb13ae2412175c8d511b2233c05b88d084b329343d387cd1332096422542e9941620ba166c8d512fe249208ec2cd058e047418b4231916621a44428231105d0b9e1218682824f2a44093409b91de238446f809b16010b9641a87fa85c7130c5a18a8683772fdc017874682bf057c0dd8ca085b70dc4238851705b311d40e784708587039458d42b79256244c27c890485230adc3508a3d112a0a4442042b798d21a8215ac6350c0a19ec1e885de8567063c2de804c8547014c0ac8287048628dc4d5833c854323ac263890c85330da45604277804223c2050c5270a520dac05080348497228c125888a84df0a8457b41d5892e00440ea4265885e1fca120c8c5046f008445a409786160c3404b8034845f004457d8083145e04645b842178d9a085c368422d912a22442c58892842b15e4442421380660c5a104c3391061080636e88c483f700444fa41f9959a0f620f5c5f3150d07964ee862f07de15da0f0c201047d06ee0fa81ba83bb130421789b083ab10942e5839e839f11bc0918b1a805700ac36641b9964e27e40408c00836f13f427a889b004222320dacb83101506ce4a484f9121d06ae55787ae834f2f5c01a41a18986230a0c9c8c502e313f44f5416f8a0a2d520a6cb29004203460a680d111b90596682889c82c3236419c8928829b034453f41479186131c45841418a36120c239412783ce03dc164410b8bea2692082c4db121e247426088ec82072bec13f827d0a36145c4e240fd8b820f8a07cc12301a503c61a2839a819f0d0401a8361019d034e29580210a5d0346217842d11e1033e20d839a8193073c48040c382c2061c0de408d94ee063c5b0407d80fa3022020cabb13de332a010c0210dca0102032c50104dd010646080210dce22fc020806500421b843738bc10066030c01880210a261934082830f011a07ac17481d50d39030e1db864d0042144c4c88d15097a34fc629406580421b9c45f804100ca00842898bc1150a0c2c132406580421b9c43380210dce22fc442802100821b8429a8513163e0a145f38ce30d3a2a142c485a900ca0f6c4578723022e125c559404180822302059ca39115d022651c88be8083008437388bf1782010435080210dce22fc04480b3006a194434e85890b56273442640b3850a0c34059886915ae0a5c0c78c11105d02ce5fd81e30147213414c882e81130084373894f0d2a35b2023c5f9082d010646080210dce144c020830b175e219a020c04100421b9c0238867005e00cc010851314ba1fa44e084851019011e45e80210dce22fc01086e10a2600bc02083071a3602241aa88c30146164c52087df137a011a051c0210a2618e445d40898042144c4d48d6308e101ee56d8aa28083230402080210dce219a023c0210a26262c54d84bf05a2171a020c0210dce00bc01985130c72194c0598bae8043022434380890042010403880470c8e2a1437180a3010e03c404682150e4601ec25c847301861ac42c0407b8082022404380f1004201c40238a850c8e028c371808d042a01ec2df85810972030e2ee810316561782046c265076e2ab46a9853e80f70104044802100e2011c3238087150a28d403d8375171d011e0448687008d01ee0208087024e01c2023c0a3008202240388021008e0324061863d188a186c5a8808d008202240388021008e0324061863d014631145a8807a8193032436b80cf014602243718c45008e0104043807100422dd45bc80d301a103b654880ac81a700c406987e9174a2daa069c5bf06ca0f8c5e240d1916222dc45e889d117215240b8408d897e2b941d181a7011901ee30d81a711da23a4471809b00f6231a067c0410192186c04486e316b9032604480470042030e36d830d0062010403887ad0fa5011e0208089010e01c40788047019200d2023c0c30112010403880f10dae011c063c5bf13d9011e0208089010e03c4061830f0dae1b8c051807100422dd40858047097e12d4063850d16b1011e0208047116101ee2cf870a808f0104044807101e2028c0108b7502161b8c5bc808701860c3c36b80cf1446031c01a8407001a0ea425884f101f21a2c023827900f6160c45f85c111660d6c56f40c78c26010404384b9096a00d400683a9018e0094069868b05d60342069c041010e01c42e0822e81a309040f240cf8082022404380a30dc6033c03880f100422dd40858c4501860c3c179837501d60fec3f7868b01a60aa415380d110762b7c47a875b10e9034e05a80a30112010404380711376005c2a18b81183a2b7a068c28505520a9c1738adf0c1610b40c940cf9142229c45288ab14ce227a061c089008201c407880210d5a1b6a051c6dd0111023647388e911c6026c463859f03f61762045cbfd0e3d022646080ed01e20084044808d01162efc54080a30dee05bc0648ce10186) (q (ReplayFast.packedGroup 6 0x141405b890e838312a42f986b91016206440887a70d9a1b4410b86290212257c3cc81c107820ccc1d341c18b42112c01b873a836710cc15b81c109f206cc05b89068383242c27c8918836f06dc45a418d94520cb429b867716a903b60f58771102103ae44e82d71455027e040814080c30f5c04f80611165027e0768b1907ba027c0e0820101fa226c632893d116e0dec030856b0d1205340c680eb122103b607683dd013e08041518021038222dc1bd856b18fa22d445e824d11090a8e04b8b688403070463e88b701da2c641ee809f0546186c10088c485472c6415186890042021c34588ac8547070404f83dd116a221445e843506f615ac0c6424d886a063210fc033005e034c31c4201972a27b4355830d173e1b6a0e5c09717f5070610f88c2835706ac5aa40f3919223fc46e8a6711e9027e03088b3013e186c45f83dd03961b7401080f2831b13d454383b105c62044127824d13d20c7c23240f3917a22d445b88af1186068412083c70f8e1f144f489bd08ca25741aa8af31171027e03081cb004222cc21a88b480c31a1c58c88c5013e03b435483dd17021a14345861b0afe0dcc5a985810d12008437281f90a522b440e789e1031a005c03080f3016101860828c45055e0704151806106c60b3445841f98afe0dcc23986db02420f6a04fc6870d16072c372821f00421a240828201117a0f7430d8c45055e027c0fc834d038222c4183c307071107e60508b50813f080410f81cb00421b94344868b188a0abc45e83dd117e03b4009809f07c60dac24381f916a10abe08287db13061c4440986b9121e247443f8845142a23b210fc6dd0395080658c82011632231430d83dd16a60ac415788bd117e008437288b7109a1a1c1f040ed9632231436e80ed043e22f430f80ed07d20efc45343e987ba17040148b8081db03b41ebc6e5039503b645e83dd0b6617041eb88bf01da22dc1f1c84d07c30f840d0c1a111690f8645c88c3115e128c43440ed87ba16cc1eb85c1116e213462288b9116a22bc2a480ed0d2e22c21eec6b3117d0f5e45f88bd0b7e195a1eac6b7102220543d387c901360c1c22343cd810e24dc44e408f8b8204dc31a89f319fe023a075c68701d50f2e2e18a04848313d427e8240879317cc01e438380b200044b64197804222d4458867f0cfa22fc0cb88c10dca22dc26084f50dba230c16b86bd07062d7c40887af081a1e9c5708464877f1a2404343bd8dc622fa107c4f50e6e119a079c0af01e6083a1ddc08711390ee62658718876f0b4416b82c711390a366bc8829051a21921d9c5c113990ec6261843505c617543f9405f80be02ba1d6c4c7139d0ea631f8298874b294433d40d5854a0352161c47508e2020416140d5810626ea003c0d50236001a06accbb02360352085c7150216056c2b2439d96c209ea1ccc9bd12e50e5e2428958869f271c1b5834f12d50b4e512844516460b4a1cac36b0a1d0b5626082d487231aac13e43298d120aa409d848b01062bdc038847515f61004092852c845f0a94244822e84bf0924027825e82a71cec2af855d02a60ca21bec37d08890db648e841512810cae2a3832a843f00844624067843e019a065c58b0bed031632385de801b031400640698196003202dc05b0019017e02f800c8013002403440d580120352003c00701a90246003809086a30c344e24313828e22d211ac367091211da114c90f123a13d447f421b8a0a22d20d6c831107206b457f4203916a10bc45841e5918622cc6788a8683c328644574045923a299402241c18f4e20441d241b78a0a22ca0d6c83909f220da0d2c0350c9227b20bcc2431af5040e0418102821f16440bd874f0eda1f7c40e81a5021e05e40f2823482af16fc0c2413b8552122c57d895902ae200c09d4157891625641b98afb024a140a09dcc0d08de0c4a076c4c10672169c3f64023838206f43c0821b047e078401185e5177606b2075c689008501be1b6888480cb223c0db888a808701c42e0815702762734010806f00e2170403280eb006a010c1c8868b0d0a00844f982028087170415884990a222bc42eb84b50fde010c2a040eb80ca0ac403885c1004200c41a884990dde04cc28a868b045203ac08d80ec86a30084032839300de1a143458021040719040b288b719ae20744e488b282af0194038802100de1a1430d82030dde1a2c600835102ae0e4e24580810e4d055e3208cc7103a26f458a815686a30ac4187c07f1375080e03880fd004201bc1c888c5004205943428c451702331c40e820311a60e8c05a84bd0a7a12ea0c2c351138d01961878071030a01941c98b5117e2148460043938d160c3c34286ef1172230c58a88110f4e22dc43488b1099e267a032c02100de01c434580fd02ca2e1c187868502ea1bbc4618b1510221dbc442806510d10616342868b061e008403786ef1172230c58a880b117a152445888b3085a0612187c68b00e20084037868501fa231462288c316320c3a1c8c68500421bd2187c165061e22720abc7eb11da22ac0ab887e871b0dc42bf438b8dde22fa1c4ca0b088a082441d43878aea211a1c0c82f06ef21a4149884c86eb290c32d42e985d222c21b1c363122d0516458882f10d2051445a434d90f60d3443a42cd89822854166883b0e3620c21b1c36311cd0db6280886886c720fc4848a1510f1) (ReplayFast.packedGroup 6 0x1e92022c6c9029a008408280f30d92053401081050c8e16040ba857f06aa02fc279806515de2a1412185f305e60c2401a8af106de179c162804500922eac03684690f6a09d2022c241008902fe05f846481bb2c4444840bf8f6627a43c987c7019a31d202cc011034a008c6ac8a8f0c29012e01088b50c8e0ecc442882f0b82191c09b8581007e05d42bf83550dca22dc4598b8109ea2a5a01fc64715a21aa40fc403d95a23082011c01100450036006802480770a7c0c78bfb0b862d82013c20d0465006e4878a9d11fd003e4a5869c800712041ca400186a623144de800f033e000c4b98000801f009c4de82d70d7a270c1298ad701be038c01d4003804e26f416b831d0d7a293c0018779138609140cf800101ba2a7c15f8abd050a0a5c4ea82f3027a20bc4588af71166012c01e4001937a293c16b86bd079e000c0f88779048a1c1c14687430f9600fc17c800f0036000411d403f937a0b5c35e80030ef234b461d813d094a006a013c31d1181006e00189bd149e07c416b86bd079e1c743ae87190e921c1c3a18779048a057450981c7007e02fc01381090035012e0f88779137a284c2ad81c70f961d7421c84370e0900ee54f8245000626f416b86bd149e0f3c14687cb03e214c44e1825d088206a4007c003137a293c0f882d70d7a0f3c12883b88007270c12282d704c229ac0018779137a293c35e83cf01ce012c2ab803b001e1c1c30087430e66016414b87cb0ba60af41608109006e044405f4059800626f416b86bd149e0f3c4e1824504c2012c2ab80e7001e180401d8353063a1de44a38151112e1f2c17a805882a3091418e82d71386098402581511086014c5a74151812609a44de82d70d7a293c1e789c3048a0984073800f0e2e1dcc535829d01c70c7456e40598ba634b2007c9c3048a0b5c13089bd0d7a039c5278a6b06a60c743bc81e915420b04084803701c6131c18080bf0e821dd4007894705ea0162007c9c3048a0b5c13089bd0d7a039c3bc8a4f03d20b0401b8aa10212038c26380bf0e7e0c042f8803b001e29ac1a9825305162b5c0a8882f087e1adc10888c5062622f435a82b3153222cc4d188ba8423133c21f82f30d6e247c48b82b31532329c5e689a319590546145888481c7012c34988b080b32b7414e403b8096270c12282d704c226f435e80e7149e29ac18e8779088200ec07181e915420b0408484a5017e1d04398805881c700ec22080e7079e1c1c399805980b20a5c5a7404b9386091416b8261137a1af40738a6b063a012c220803b01c6016414b88c081c726f416b86bd149e0f3c1a98779048a1cb4399873d0e0e05440f48aa112560b0417c84a5017d012e4e1824505ae09844de86bd01ce293c1e78a6b063a1f2c07182970096249c1bf8d4281c709143e589bd149e336c2e889c305ae098435e80e7079e003c535800306a60c743bc825301c6249c495860118f607a45508ad705660b0449080370aa6154438187050e861ccc3ae821d0223196c02c40e3937a0b5c35e80e7149e0f3c3bc824502a20444383871d0e861ccc3ae8383038e131c1a6400f917e000e18e8779138626f416b8245149e1af454d848f079e17cc147843f052a132c0018a6b04c21c1c38e87330eba0e0c14b8b3880070a543bc89bd05ae0d4c32c8a9b091e1af452783cf09961c743ae8211094a1d2c14785f3048a1f2c007800301c50a56147843f137a0b5c1a986bd149e0f3c24789c304a60a8417b819f052a2c8454f853103510bde15082f7137a293c2f982d70d7a123c54d877907610a864de831d149e17cc59c828f937a0c741c583530cb223ac14787550e7a25cc4a382a105ae1af4527877913860914001838904c21104027834d0f96087415f438b854226f41a98659149e17cc24782d715361af43bc82f7071623bc00183b18712037455e8211027a15543ac4389937a293c2f982d70d7a0f3c2478a9b0ef20914383871d051a1d0c3a5875d0f960574108803f07110e2e17b89bd149e17cc16b86bd079e123c54d8779138609144b9828f0e3a1cf43aa874b04220d3412e829502ba00041c4c13d19690d364de897305ae1af45278779048a110402787cb017e04241a642f7937a0b5c1a986bd149e0f3c2478a9b0ef2270c122825314d60984142829701ce2b5c383871d0e321d0c399875d0706110402787cb069a0bcc10e8c5f14ee1bfc49a421d85ee0be4269821c869b34b461d834d09a50a864de82d7063a0d4c32c86bd149e0f3c2478a9b0ef2270c12284a10cb6132c15088ef0e0e1c7438c87330eba000c1288a6b04c20a5c1c14251937a0b5c35e84cb149e0f3c3bc824504a20e2200dc01b1a59084616b8245057e2af4108801a86a726f41a9802105ae1af452786b7117e0f241894389851a1f2a1b1c54711e90d4e373835286bb18dc2f04251894a094409e8abc86a700844de82d70d6e0d4c48181a10d790d4e4de82d7134e22da146c1f117fe003a144c253051a212c1448826869b009c05f431d8d1226f435b825305720d7405c8c9907150b3616b824504ba267412987f915fa2142007c55b001d0ade18e84a716aa0f0457583eb067e1e2c1af406b8cc22702004c06b001234cc13e42af881a13dc29b424d99a2332413e421b893606320dac1b514d108064f488b3043619720dbc1b70d9900b6064802d06a6)))) (q (q (ReplayFast.packedGroup 6 0x25fc4574041919e28cc300400b8d0e22dc005804100e61964462843f00e222d434588bb1172151c21788690122196c0bb88108123151c16e8885109a090c14381590f96043a039c8c5087e01c445a84f90d6e133c343868b0a3a142c1218073012622fc05b828701c6188c0bd8ba302921b3451885fb0bf20b7c41182fb05fa2b9c563853a80e71adc28e824309f210bc26783870512014c505868303ba0b9451587a3135a156c0f882df10321f14095892480831a1c0ab85bf0ad60dec45b88c5087e133c0608041036a1a2c04388b3117222fc45a80d103d617cc40882e310d21ec403982e4808315ac462843f099e1a2c45988b9008210b404388b5005605bc1aa8b0719b631fc171886905ca2044039c04f03060c7a005c8b7118a1adc21f84cf0b9a1a1c5c0825302be021c45a842f00e6002c0ae849b0562004400a86f5081e31fc08c880b006a20643c181131ab211240f3825b024e0244178400b80e622dc462843f02be021c45a84f91702094c34385cd099e057424d82b1002218b4217843f017e002c21881db16ce20741bc8213059502fe3ee8bcf04e62a3c06e4073887e057c04388b5085e2e043438157017e207c45d88851172151c03940bf82ae22dc462843f02be021c45a84f917021a1c5418431118a13e454186cd0c36094c2e688b91176151c0b082b1002202fc3ee4161885e133c41782e71109057e5c088b7118a10fc44e831d103a057c0b084f9116a055c0384161957623120afc8b7170223142d688110f4e10fc18e881d0f8a1ebc12985cd099e030440d85eb1ad2086c445415d84a622dc26780c1046104ae10b812a8237151c2f987a30f521e9c3db898310221d4c12b86be8047008c08d415186b6213a015c7af13d226b440f8a29088e0ccc015414180d20b2209ec3cd008701c400a80428007000c03841378b161f7c3f889d102fe0cac37e878c8237008432385810afe0da41b2830b04420662077c0ef000d02460088aab015e04c404840c991fe23d447d80c903d609da08cc369083e0e7a089c113023602c202fc011054a04640128b2f068604740c38d3300bd04760de81fd037d04661a3841b074103ae40888150f4e27a407540f5806600bc06940ab8d02266c4f280f480f304cc03c80aa822327e453089a10b7618fc0e7401d803a1e22085c243190503d6136846881d71f240c640e98e061d0a073c36311ed038e04b892081bb2a4c08e40b790b602dc42c402d81921414016890a818322dc12088b2813703a41704097898e10bc2f983310d72202c40c8783144e0702047c09704f502166008bf28103170c1b58489058501be2df834e80cb076c0e9806901820ebc012405b850609f41528532808b0194079403f81ba226200dc105060d005634280230d122e0434388c5026e170400a8b070afe22fc32480350036061416c84830916016c022852116ea1f4200dc5c1002a15fc30d80fd00461a2458388bf118a012c40e89bd01cd005634280230d1203f43458b810d0e23142e08355003601bc00a803f009a05d404083bf1186021441788b3116222d418984aa810b222c4158889111a014c28283ac807f01bc46288bf007e186c2c0817501020efc07182011021020644e88c3063a1db45828884807f22fc461804b103a26f418e83bb01bd005600d81370b820dc41b98185006a005401f8045028202140c486ab17ed011607e80230d0a1a2c34488bf0b82061400a806f17021a1c462813700b6021c0228883118632c40c4815f185a276411f842a80b704144618059102a0f543e4809b00a606b2022c08500de021c64d8883118632c45d58c2d009228aa01fc137006a03f434486850046170431a804d031202140a0803f010e14840478c9b062230a407a84f0807f1a1404281410c6a1a2c0378689020a230c0b486890d162e043428b91023e2eac0248127110603aa00dc35501fa008c09b85c1056200fc00d858103120114377810b071a2c942458393010211cc08f8119175602c402d81b115860ad45dd410b8d0a1a2434388c5118622cc45888b9115e22dc19c84fd099e06aa022c3550d0a1a245c08687118a22fc02280e71022202c52687a713d22064025862b0c52230c08888b3116222e4457842d14e6042a088c88b0bd62224448888708da042e19a83390b3e292c39084d90215039e342868917021a1c0718087113a230c64c88b881c7037c4614045808a2c9200dc3550d0a1a245c08687118a186c31a8649117e00d4022804b103e20744f489bd0036021c44e831d1185006e00d80df8626016651f86b8809706dc0438cc6808b1a1404081410de900fe15885c100220d941b4803f0c6a15f40dd403f80220ac424d85c1026e06946ac86890d161a1434380230b02062403c8a89015e04c409981270dea2b0c55282ed0bc207ec0fb8678804704dc2e080210dca191c1d9857f0b020d540c4803f0dba012c34482b10dc622fc022868717021a2c02c8023017f2a3c13985e080b3220c44e86c9029a0084372810500b229a407988110f9a02fc0cb8aee819b1ea43c980cc80cb11940d587af13d2066c4de87c71466232c0f588ce80b3041447f822911da05840d540458096170432382b10dc622fc34486dd026e0ecc2c08189007e1b94010869b0d0e2e0434586a900b2011446c88ff123a243c4768bdd06da) (ReplayFast.packedGroup 6 0x924116889501da046c3eb814f1ad20554158801101ae1f744ff8114805f002c01088b5085e22dc2678b330fe500ae21784cf0a8e00ac40881eb112a05e446a402b885e1e9c3e6824300e5008e00d800b004222d421788b7099e22fc2a385f301da042c3f94005803a1184009801b0016008445a88b710ca21dc6b38875170a10bc26781eb055a17cc2c580ed1022204c4de87f30fae04fc3f087f50416093c199833b000a1bf419581370f36257c30e84fb074e0b8a00ec0130036002c01088b5085e22dc26786b7018200ac049868701a21964011801d10ca21dc6b3887503d617cc5b2858b1022204c40582e313d2132410580ab07d601d4392401d885e133c00e8811101620543d389e90f061f2422387091646119c25384a9146614e418c802f02021f343138091048e03a2017cb5516462bac065401d83d6248416a801c8047222c43780c901ce043200ec42f099e008c4d689bd0f720e64222848f008e129c18d801d067d008e21784cf0f5e1f1401184470f4e204452f848f0825008e26787c50a721ebc233810116aa0d6402a804f082604b416e8745006e154c37c4013803622dc26780230026030434582308057030400d88b7099e08c2009c013116e002c0158687017d00ae243836b08e21b5405040138016008c009802b0dc622dc34380bc805716fc243836b0dc60d2a011c02b0b7e126c1a780c1116e002c01585bf0936006c01184cf0d0e22cc0758c7e8057006c0058021116a22dc3438b810056030437188bf0d4e10fc2178021099e1adc02280f3007e0d54121857f0c8e336c63f82e31696204440a83eb0f4e27a43e48ae1019500ae5c0802b0016008445a88b7091600f437186a7175e181c45f84f3076e0334457402b8016008445b84cf01160254245803d006600bc329822704460f6c3718c05061600ac45f409581161a1c0058021116a10bc45b84cf01821b8c36b86a7117e15fc1aa804481171a1c00d800b004222dc267843f0b7e008c66d8ae310221e9c2df849b02ae1b5c355857f0b020da44e2811702421f8c0564045887e1adc022402b8b66018463f8a790b1216cc063401b8016022c36c808b00560aa400d86a701ca0932045c01b00560aa4005808b0ca22d64126408b8016022c00d8be5116e133c37180d9102a1f2404a40c799b6078204ac02b00161b8c45f88b7003604ec06084cf14660c3406388ae81171b6c005402b8036002c04a8acf0016006c04a868b01fa008404586650055022e3288653011600d206cc68714d1025645b800b012a1b8c01088b5117e07ac05c409580160ef445b84cf102a1f2406088b30a6e102429c800b1022006c20a8021116a10bc3d38445065a27a404a8b5510620d542df82a3178903461de800a819b133c1ba8a32806f10bc267865b148a204440588150f4e1e0c3e48447088a129c25482af078a28cc01b831b01fe0cfc57487850e7a1e5c3908091074e18840e285da81972d541908b7c803702ec005801b0182008445a842f116e133c3438b81117e0334068865b10161ddc3c184a70746032c17983050dae22743138d2d16da248a065c27d00da032a068c8b9117603442f9854704ae1fca065c42f099e196c52288111016205452687a713d21f843c187c9088a2c8c2688467094e12a415783c50636039c47b88f513f603fc065817c819b1a1c34580bb054e0332068c8bf117203b445d40cd8016008445a88b7117e22e445d8869109a056407640bf8dc602f626788bf11720ab4457402b870200aa00dc0bd0d0e1aa45c0800b004210fc35b80bf08e20d543718b7f019a006a05fc6ab001602fc5c08021116a10fc35b852715a211bc5ac86e304f6062c1108013076e1a9c32d83d910221e9c00d40bf88e6149c5ac8390817b002c154848b01062bec57b827f0a4e0d4205dc6e3001500ae21f86b70289002e05e800b04d222dc462843f099e1a1c5c080bb113a021c45a842f09f222e406885b9017e1e8c3e182e912fe0ca445788b3093600aa05fc8190f061b4405f86cc81a3231421f889d010e22d427c842f17021a1c13488bb117203443d187c305d225fc19488af1166126c2e4802b80560632068c4f910321e0c368821714ae12a408482fe817f085c25384a902120fb417f40bb970202f432c800b116e133c21f831d0b5a207440580bf0f062e0412286870d16231459083e70f6e03f40218923116a174427c84a7095218cc10b83230176295c2a98960817f1a1c345843f017d02f621f868b0d0e034444e80bd017f10bc5908043116902f645b84cf1702002c05f88110f4e282c45f80d1113a0b5c4058783118a1adc21f868b0d0e02f45088b2107ce03f402181b3116a1b34262862914aa2912068c8b7001602fc4058783118a10fc34380bd04d2133c15c8087116a22fc21784f909521b443668217021218a417f40bf917e1a1c2678058817b133c40e89bd14d102de43580531061002e343800a812300dc06c80bc80e7221c4bf8890808301845238c7e801722dc21f800b008204f445a404180822314267842f09f222e4457897f0f4626b43d387830f8a204425485390d721af407f81f3042e0382020c4cf103a26f40398041116901ce21f86bd010e1a2c6584041899e231440e89bd18fe174435e86b903e6208c3e487b9103e1e9c21784f9094e12a41e180db0082)) (q (ReplayFast.packedGroup 6 0x27402d820480670c14102402d8c6e180c01186df003e00ac2ef83a3004222d436486930d2a0534082802d09e60ff406984ef094e0b443dd87bd0f4e205435e8d50805b199440640238d26008c00a81c30c6e008434a868d113a1b6c08282f310d2205c4614023803e00ac31b86030bbe005401083fd01ea0c9c0fb8a510ad1007e01586370c06177c00a802d00461d9400f80670749007e31b8603002a177c00f802300422b440fb86db00660c9c01a8569024216c468840338c6e1b6c30180150bbe007c1fd8c61010611e200fc9871412076401a8ad1003d00b634a802c80471714010848900460f441f98bbb064e02642b486950f81008e244867b043207d411e8011073e0e841b38326803f0ed41fd866108f10056301835c800f0c14003803304f9001e1828021000e00541634007804600841828007044200da003c25b03be007c0034037954600ce1428003163d008e0018021060a008c03d401380061624460859b109a0e3c00882f3092e122424980350026227418288c5083e22dc06088b3116216240c983550ade0e6c369832d103e1e9c3468cb68027000c34a88690b120e3c24b88c105720c5400986a0805f12244598493116210b424b88b701821624152808d11761a544348031005e0bcc5ac8303118a22740b8856f0ada2bd2017c2a504f900260088693071e1a540178037030e00cc5ad80b1015e04c4004403380fe00ca01bc011037a0a0419b8163006700d453e8d32805f0e3c0088d59006a2d6c20f8b2f04f20e7c19281bd02c634ca009c003050a275456b802f1176008445b8951117e1b7c46181a1002500be2c481ff031e22e42d1808f115d004e00189d5004222d42c488b715ae0a144a8858d0b3222fc45c88af045e00441c788b30182004c1688cb1060a272c4f3892d023e09f4069834107ee03c46994013886a166445782850d7a2914408812913d21ca4233856d00da004c0588493116100b66a4802b80062302014c0030de1009e2f483a30661000e34480028047052c00a8a8a803b2a1c45b40038d0a000c461401b84de2d6404185270469005e32483730d4615fa00ac0ef059d00360ec81d300ca00d41d583d3001900060008c4e80271e9c3e682551449001633e89bd0f72255a001c8b10d1600143778002801704cc03f80b080070014009849917021a1c00188bf0016007404f802d006a005435782db07b6181c1db8a3f004e006c500806b061500560028013003a027c005802d006a008c0018015002e12645c086e5087e1adc015802903860884112802f00fa02bc4e08127116a22740b284c7102d00be0028013003a027c005802d006a00a411080150f821a1c2f68cb91962336c00d402d8a2e137a014cb8100560edc001800b117e1a1c01380290bd2178466d4029800a1b9446280030d0e2e0400a88bf0016009c015801b16de00a444e401b8d7620445268687000622bc00d88be804f192c013880480571adc21f80050006004c00a800b003a008c34388bf002e12643728d59042614246128311062e3014043822301be0c2c013c811115e293400dc01b1171007645f8015000a1a1c372801d1985008e00988bf002a001424c86870dca23141548103003a3302005c687001500560028b810d0e000c35b843f0dca23140cf80430dde22d445f842f098e02e42f987fb1022204c4058a4d0f4e1fd440c801505d60ce42cf844b04b22c7402a804f0306152c0ad815312ea1d8420880270ccd0056002843f0d0e010c45a86ef117e02e42f987fb102229340018015115e006e38d88bc80271a1c45c843f0d0e004c02188b500360b9421f8687008622d42638003000a17cc01188110f4e113401540238d0e336c00a85f3087e010c45a84c7085e2e0400180050d7a008c19c802b8dde2352011c6ef11aa24bc2c785470fb2095c6bd401b887e1a1c0098043116a10bc5c08003016e014c19c801b0ff620442b185490a8e20fc00a883c80372e0402980050be61bbc420401397021a1c00180050172004c45a842f098e006c40887fb0be61bbc0a1401b949a1e9c3b3815102b2006c029829308961d8c131825f00a20b7415d401b82b210fc41882090b4e2c342258999065e008a009c0b91702000c21f8087113a091416b801b102229343b380131062209c10485a702b22c344cc832f04c2008e2ff85fd0a9a25d2009c0b90036004c408401b887e021c44e8b81000a1b944628c990dde32f2009cb81087e021c44e80b90ece0ddc16640038d0e001437780050dca004c44e88c5170200a40098b81000a10fc00d8003116a1adc372868b1962231432d880b103220443b38c8f0dca231459a808101fa13cc10a882c80371a2c43486b7087e0014372868b0026231444e831d1986207401180710055004e35b843f000a1b9400986ef010e22d426388c5003622fc02c880b1032008c015c02d1989008e46280fd002a0184025401b800a1b94462843f00261bbc04388b5003622fa00ec0050dca231421f8087116a131c21786b700b2202c40c87831166141438787870082129c25482f30c360e8c05a85df059207b452c401b916622e428280971099004e00286ef000a1254037800b8d6e00143728b92800b1a2c3438013117622dc0058021116a006c009801d000a02ec45c842f099e10fc2a3802300561734243802f0486) (q (ReplayFast.packedGroup 6 0xc00080a30d41000e02a80030d3a008402c800100760a42001c0550d3a013c0008059004e2032000c0550d3a029402a80030dce010c0008003000a001c11b86c919b6074431e8009043e014c023814d009a1a7401786a11016162467280c10f0605ac25480b501f627b2004c1d1037200ba001c0030d2a002402d800919ce00040048207000616ec042830303c50026017801f0d3a00240e4400180061a5445c80230006000400586a111720054051802d002d002e001869500060004350800b19ca00cc005805b0d42002c0008ce5050a1a742c48be1010a0ea4186824c801700bc6b6800306f6002c0218001046e00143738cdb0d2e00740238811101620543d389e90f061f24006856b0102030402084a9001e1edc01f88f9088a2cf415b400f800208dc02086a10086011c06084a904962b641358107111e00c4444400d800208dc0218cdb1162248c01e8ca91139002e00681d700161b9c000400d8006000400586e7005a003a005c00b03ae002c00082710c7a1d32005c003000200340018001005a011400180110d420a142e5816700260004016800500161a5c11b8b150d3a20443d380290c1a012400d800300960094133801900fe033c699401b80060144000801b046e1a5c0208047000a2c5440887a7005a00dc34e802912461fcc306803904d2067c04986a101ae015c3978773053500a6472858d11c5000601480030d2a1a840008059003e339400a8009005f013c34e4009800616f4031802f154a00d2000c0030d2a1a841428059067a007c0518043118a016c00182850b76109424b83a9010a0024126813300fe049417980ad0a8a017425f83650afe2c1c30d800113e1016e11c869c80b3000c34a81d0809f06044574047898e013a01dc03b000500d60018425092e1a54155801102ce0e841ef8046805f000c21285bb092e0aac00881d5173600bc1b2803500ba01e201acc0117d600d2013c003031e0a7c013401b8036000a02ac6950005014e34b800280a3094c001c02b00061a82026ca870d72131c4704045808a285c026404f89862382000c00110c500a60008028803f000400f404d800224ca025c00105dd011e0008616808b000449440438002230a020c42f154d00c62608445088e13d4394846716fa083c18c837d006100ce0eb800d801a1a72000c02b00661a84348800080671bb4019403f91ce152447140338d1a00ca00cc27d04fe0c340b68139035e02a2006c019005a003201ec4c704c900de66d819119b61a742c68bf8806735b4015403187ca10d41af878f0e6a01dc59e84a8804f16ec1ce4009832a0e72001c8690002000c56b8297105e009c000800315ae002445d8869052e20bc01e803f050a118402088af0b9600440ea8497084a0e840f7840306c22afc0198173065a1b9c4628043006e011401884ed1abd01164588147035500de24b8011006e0e82021c82f084a125c00885cb0742141401bc037004a1a741a480a6806f04d401b85448083002462c403f86aa0e5c0ea8356804f009c459403d8012219a01bc4e1116900c6249805e805f16ec08c402d8b86072a009c29f0185002e2e5838e801321a414b882f00022b5c00182850012004c45740098022125c005800880270a140018ad710d20a5c417830f00062b5c0448c010e9900260c780110079000656b8003050a21a414b882f001222ec00088bf016600442e1802c8003000c56b8869001222ec0c78297105e1d3406a863d180203044628337006e00044614009801229d4457400994a22b5c0018869052e20bc01f818b030e002403f80351a660d840088953083e0e6c1a281cc8013254c004886915ae000c14b882f050a00c40088b5b142e1a7445c801304f9002601f8ad70006062c01a895315ae000c4348297105e0a1450b869d117200bc004400185e60c0c000889c807f21a414b882f050a000c56b827f12a60e3c00881bd00fe00d420f81cd0022058c699836101e100f62e1802d0886069a01bcad700060a1414b882f00fe00dc4dd88ba806f1a340e640338b961bb400481cc805b063c1e5811d0d9629da013c12f0ed2062c04182a504fd000e0018c3c8033000c00c40218006067200fc0030de50036001894c800b000c36f88c1001a22e40028017942e22ea002c003006e1b9c0028637003e13cc0608665150a275400b8c48803f008400688b9116a007c21a802d1165007e31b8005045600cc01b82530042007c0d086e71186003445c88b5004e008c08882991582087c624803506ca1b6c0348123028203dc5d540338dce003445c86fb115e285c45d83850182003445c86fb115e0e1400f88b10042080c01b81a11186003445c8637116a22cc01985e90bfe03141d184a70f761e9c0c182d2806f008400f81a10dce230c00688b9000a0ae431b88b510d2285c45d802d018222cc21a8697116200cc2f485fd018a0e8c25387bb0f7a1e9c40a809b0d7900ce45988c317ea07943d783390e52068c45740279322009c504402d870a008e37d88ae803f1b9c45b40058d3a003437381cd1176008445b81a1113a230c45c8637116a16242d285a30afe013442688af06aa063c1c28885018222cc21a8729145a00143d7401580062f9c460400d8dce18dc30185df002a0084015801f00461b7c504800d005a1a5401986db05920ff407c879d1776) (ReplayFast.packedGroup 0 0x56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457314 : (runProg 6 (evenMask 217) (s2457314,get4 s2457314 0) p2457314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h96 h122 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2457314 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1099 70),(R u71 Z2002 71),Z2776⟩,⟨⟨Z507,Z4062,Z507,Z507⟩,(R Z1373 u123 123),Z2254,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z691 7),Z4131,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1571,Z2390,Z3321⟩,⟨Z916,(R Z1820 u44 44),(R (R Z2642 u113 113) u123 123),Z3613⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3884,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1148 71),Z2048,Z2810⟩,⟨⟨Z559,Z4079,Z559,Z559⟩,Z1404,Z2276,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z729 71),Z4147,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u1 Z1656 1),Z2421,Z3382⟩,⟨Z952,Z1851,Z2660,Z3696⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4028,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1214 u72 72) u96 96),Z2124,Z2839⟩,⟨⟨Z609,(R (R Z4099 u32 32) u96 96),Z609,Z609⟩,(R Z1453 u61 61),Z2330,(R u128 (R u122 Z3195 122) 128)⟩,⟨⟨(R u1 Z802 1),Z4163,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1720,(R u128 Z2477 128),Z3445⟩,⟨Z1003,(R u6 Z1912 6),Z2682,Z3756⟩⟩,⟨⟨⟨Z454,Z4045,Z454,Z454⟩,(R Z1294 u58 58),Z2170,(R Z2881 u64 64)⟩,⟨⟨(R u6 Z647 6),Z4115,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1502 u32 32),Z2359,(R u128 Z3293 128)⟩,⟨Z873,Z1773,(R Z2565 u58 58),Z3546⟩,⟨(R Z1054 u69 69),(R u70 Z1951 70),(R (R Z2748 u113 113) u125 125),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,Z2011,Z2786⟩,⟨⟨Z519,Z4066,Z519,Z519⟩,Z1378,Z2258,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u7 Z700 7),Z4135,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1576,Z2398,Z3328⟩,⟨Z928,Z1828,Z2647,Z3641⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4016,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1155 71),(R Z2060 u72 72),Z2814⟩,⟨⟨Z574,Z4087,Z574,Z574⟩,Z1411,(R Z2299 u61 61),(R u128 (R u122 Z3090 122) 128)⟩,⟨⟨Z739,Z4151,Z739,Z739⟩,(R u65 Z1679 65),Z2427,Z3388⟩,⟨Z977,Z1880,Z2664,Z3712⟩⟩,⟨⟨⟨Z421,Z4032,Z421,Z421⟩,(R u57 Z1226 57),(R (R Z2141 u44 44) u58 58),Z2844⟩,⟨⟨Z616,Z4103,Z616,Z616⟩,(R (R Z1477 u89 89) u125 125),Z2337,Z3211⟩,⟨⟨(R u65 Z824 65),Z4167,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1731,(R u57 Z2493 57),Z3491⟩,⟨Z1031,(R u6 Z1921 6),Z2690,Z3762⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4050 u32 32) u96 96),(R Z472 u66 66),(R Z472 u66 66)⟩,Z1322,(R (R Z2194 u44 44) u59 59),(R u128 Z2887 128)⟩,⟨⟨(R u6 Z653 6),Z4119,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1517,Z2363,(R u128 Z3301 128)⟩,⟨Z886,Z1778,(R Z2590 u113 113),Z3568⟩,⟨(R u6 Z1067 6),(R u7 Z1968 7),Z2753,Z3817⟩⟩⟩,⟨⟨⟨⟨Z187,Z3876,Z187,Z187⟩,(R u7 Z1124 7),Z2023,Z2792⟩,⟨⟨(R Z526 u67 67),Z4070,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1385,Z2262,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u7 Z706 7),Z4139,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1582 u96 96),Z2410,Z3337⟩,⟨Z935,Z1834,Z2651,Z3654⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4020,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1176,(R u57 Z2072 57),Z2824⟩,⟨⟨Z578,(R (R Z4091 u32 32) u96 96),Z578,Z578⟩,Z1421,Z2311,(R u128 Z3095 128)⟩,⟨⟨Z766,Z4155,Z766,Z766⟩,Z1699,Z2435,Z3415⟩,⟨Z983,Z1886,Z2674,Z3719⟩⟩,⟨⟨⟨Z433,Z4037,Z433,Z433⟩,(R u57 Z1234 57),(R u122 Z2155 122),Z2849⟩,⟨⟨Z625,Z4107,Z625,Z625⟩,Z1481,Z2342,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z847,(R Z1744 u66 66),(R u57 Z2502 57),Z3510⟩,⟨Z1037,(R u70 Z1935 70),Z2700,Z3769⟩⟩,⟨⟨⟨Z487,Z4054,Z487,Z487⟩,(R Z1345 u59 59),(R (R Z2217 u105 105) u123 123),(R u128 Z2896 128)⟩,⟨⟨(R u70 Z668 70),Z4123,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1533 u96 96),Z2381,(R u128 (R Z3312 u96 96) 128)⟩,⟨(R Z896 u66 66),Z1786,(R Z2615 u59 59),Z3578⟩,⟨(R u6 Z1076 6),(R u7 Z1978 7),Z2762,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3880,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1139 71),(R Z2034 u8 8),Z2805⟩,⟨⟨(R Z553 u44 44),Z4075,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1395,Z2268,(R u122 Z2998 122)⟩,⟨⟨(R u71 Z721 71),Z4143,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u1 Z1644 1),Z2414,Z3375⟩,⟨(R Z945 u67 67),Z1847,Z2655,Z3663⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4024,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1196,(R u57 Z2080 57),Z2835⟩,⟨⟨Z596,(R (R Z4095 u32 32) u96 96),Z596,Z596⟩,Z1428,(R (R Z2325 u105 105) u125 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4159,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1707,(R (R Z2458 u44 44) u64 64),Z3434⟩,⟨Z999,Z1895,Z2678,Z3735⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4041,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1277,Z2161,Z2859⟩,⟨⟨(R u6 Z638 6),Z4111,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1490,Z2348,(R u128 Z3247 128)⟩,⟨Z860,Z1760,Z2547,Z3521⟩,⟨Z1045,(R u70 Z1944 70),(R Z2721 u61 61),Z3780⟩⟩,⟨⟨⟨Z501,Z4058,Z501,Z501⟩,Z1365,(R (R Z2222 u105 105) u123 123),(R u128 Z2905 128)⟩,⟨⟨(R u70 Z677 70),Z4127,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1550,Z2385,Z3317⟩,⟨Z905,(R Z1798 u67 67),(R Z2620 u59 59),Z3591⟩,⟨(R u70 Z1091 70),(R u71 Z1994 71),Z2767,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1100 70),(R u71 Z2003 71),Z2780⟩,⟨⟨Z510,Z4063,Z510,Z510⟩,(R (R Z1374 u89 89) u123 123),Z2255,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z694 7),Z4132,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1572,Z2392,Z3323⟩,⟨(R Z924 u3 3),(R Z1824 u44 44),(R Z2643 u113 113),Z3620⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3885,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1150 71),Z2049,Z2811⟩,⟨⟨Z563,Z4080,Z563,Z563⟩,Z1405,Z2280,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨(R u71 Z730 71),Z4148,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u1 Z1659 1),Z2422,Z3384⟩,⟨Z969,Z1852,Z2661,Z3707⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4029,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1220 57),Z2126,Z2840⟩,⟨⟨Z610,(R (R Z4100 u32 32) u96 96),Z610,Z610⟩,Z1457,Z2332,(R u128 (R u122 Z3196 122) 128)⟩,⟨⟨(R u1 Z804 1),Z4164,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1721,(R u128 Z2480 128),Z3446⟩,⟨Z1004,(R u6 Z1915 6),Z2683,Z3758⟩⟩,⟨⟨⟨Z459,Z4046,Z459,Z459⟩,(R Z1295 u58 58),Z2188,(R Z2883 u64 64)⟩,⟨⟨(R u6 Z648 6),Z4116,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1512,Z2360,(R u128 Z3295 128)⟩,⟨Z875,Z1774,(R Z2566 u58 58),Z3563⟩,⟨(R Z1055 u69 69),Z1952,(R Z2750 u125 125),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1116 7),Z2016,Z2787⟩,⟨⟨(R Z521 u67 67),Z4067,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1379,Z2259,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u7 Z701 7),Z4136,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1578,Z2399,Z3331⟩,⟨Z929,Z1829,Z2648,Z3642⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4017,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1156 71),(R Z2061 u72 72),Z2815⟩,⟨⟨Z575,Z4088,Z575,Z575⟩,Z1415,(R Z2302 u61 61),(R u128 (R u122 Z3091 122) 128)⟩,⟨⟨Z746,Z4152,Z746,Z746⟩,(R (R Z1687 u105 105) u113 113),Z2430,Z3390⟩,⟨Z978,Z1881,Z2665,Z3713⟩⟩,⟨⟨⟨Z424,Z4033,Z424,Z424⟩,(R u57 Z1229 57),(R Z2142 u58 58),Z2845⟩,⟨⟨Z618,Z4104,Z618,Z618⟩,(R Z1478 u125 125),Z2339,Z3231⟩,⟨(R u65 Z830 65),Z1733,(R u57 Z2496 57),Z3495⟩,⟨Z1032,(R u6 Z1923 6),Z2692,Z3763⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4051,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1325,(R (R Z2195 u44 44) u59 59),(R u128 Z2890 128)⟩,⟨⟨(R u70 Z661 70),Z4120,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1529 u96 96),Z2365,(R u128 Z3302 128)⟩,⟨(R Z892 u66 66),Z1780,Z2594,Z3569⟩,⟨(R u6 Z1071 6),(R u7 Z1971 7),Z2754,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3877,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1126 7),Z2025,Z2800⟩,⟨⟨Z527,Z4071,Z527,Z527⟩,Z1389,Z2264,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u71 Z714 71),Z4140,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1583 u96 96),Z2411,Z3341⟩,⟨Z937,Z1838,Z2652,Z3656⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4021,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1184 u8 8) u32 32),(R u57 Z2074 57),Z2829⟩,⟨⟨Z579,(R (R Z4092 u32 32) u96 96),Z579,Z579⟩,(R Z1423 u96 96),Z2317,(R u128 Z3096 128)⟩,⟨⟨Z772,Z4156,Z772,Z772⟩,Z1701,Z2437,Z3417⟩,⟨Z988,Z1889,Z2675,Z3721⟩⟩,⟨⟨⟨Z437,Z4038,Z437,Z437⟩,Z1269,(R u122 Z2157 122),Z2850⟩,⟨⟨(R Z627 u69 69),Z4108,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1486,Z2343,(R (R Z3236 u59 59) u64 64)⟩,⟨Z854,(R Z1745 u66 66),(R u57 Z2503 57),Z3512⟩,⟨Z1039,(R u70 Z1938 70),Z2707,Z3775⟩⟩,⟨⟨⟨Z490,Z4055,Z490,Z490⟩,(R Z1346 u59 59),(R (R Z2219 u105 105) u123 123),(R u128 Z2899 128)⟩,⟨⟨(R u70 Z670 70),Z4124,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1534,Z2382,(R u128 (R Z3313 u96 96) 128)⟩,⟨(R Z897 u66 66),Z1789,(R Z2616 u59 59),Z3582⟩,⟨(R u6 Z1077 6),(R u71 Z1988 71),Z2764,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3881,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1142 71),Z2038,Z2806⟩,⟨⟨Z556,Z4076,Z556,Z556⟩,(R Z1396 u32 32),Z2269,Z3052⟩,⟨⟨(R u71 Z723 71),Z4144,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u1 Z1647 1),Z2415,Z3376⟩,⟨(R Z947 u67 67),Z1848,Z2656,Z3670⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4025,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1202,(R u57 Z2081 57),Z2836⟩,⟨⟨Z599,(R (R Z4096 u32 32) u96 96),Z599,Z599⟩,Z1440,(R (R Z2327 u105 105) u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4160,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1710,(R Z2459 u64 64),Z3437⟩,⟨Z1000,(R Z1900 u69 69),Z2679,Z3737⟩⟩,⟨⟨⟨Z448,Z4042,Z448,Z448⟩,(R Z1291 u58 58),(R u122 Z2162 122),Z2860⟩,⟨⟨(R u6 Z641 6),Z4112,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1491,Z2351,(R (R Z3263 u123 123) u125 125)⟩,⟨Z863,Z1763,Z2548,Z3522⟩,⟨Z1048,(R u70 Z1946 70),(R Z2722 u61 61),Z3782⟩⟩,⟨⟨⟨Z503,Z4059,Z503,Z503⟩,(R (R Z1370 u89 89) u123 123),Z2250,Z2908⟩,⟨⟨(R u70 Z679 70),Z4128,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1552,Z2386,Z3318⟩,⟨Z907,Z1799,Z2627,Z3596⟩,⟨(R u70 Z1093 70),(R u71 Z1997 71),Z2768,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3861,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1102 70),(R u71 Z2004 71),Z2782⟩,⟨⟨Z513,(R (R Z4064 u32 32) u96 96),Z513,Z513⟩,Z1375,Z2256,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u7 Z695 7),Z4133,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1573,Z2394,Z3325⟩,⟨Z925,(R Z1825 u44 44),(R (R Z2644 u113 113) u123 123),Z3632⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3886,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1152 71),Z2054,Z2812⟩,⟨⟨Z564,Z4083,Z564,Z564⟩,Z1409,Z2283,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z732 71),Z4149,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u65 Z1670 65),Z2424,Z3385⟩,⟨Z973,Z1857,Z2662,Z3708⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4030,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1223 57),(R (R Z2138 u44 44) u58 58),Z2841⟩,⟨⟨Z612,(R (R Z4101 u32 32) u96 96),Z612,Z612⟩,Z1468,Z2333,(R u128 (R u122 Z3197 122) 128)⟩,⟨⟨(R u1 Z811 1),Z4165,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1722,Z2483,Z3469⟩,⟨Z1015,(R u6 Z1918 6),Z2685,Z3759⟩⟩,⟨⟨⟨Z460,Z4048,Z460,Z460⟩,Z1312,(R (R Z2191 u44 44) u59 59),(R Z2884 u64 64)⟩,⟨⟨(R u6 Z650 6),Z4117,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1513,Z2361,(R u128 Z3296 128)⟩,⟨Z876,Z1775,(R Z2567 u58 58),Z3564⟩,⟨(R Z1056 u69 69),(R u7 Z1965 7),(R (R Z2751 u113 113) u125 125),Z3801⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3874,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1118 7),Z2019,Z2788⟩,⟨⟨(R Z522 u67 67),Z4068,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1383,Z2260,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u7 Z703 7),Z4137,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1579,Z2401,Z3333⟩,⟨Z931,Z1830,Z2649,Z3644⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4018,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1158,(R u57 Z2067 57),Z2817⟩,⟨⟨Z576,Z4089,Z576,Z576⟩,Z1416,Z2304,(R u122 Z3092 122)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4153,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1693,Z2432,Z3412⟩,⟨Z979,Z1883,Z2666,Z3716⟩⟩,⟨⟨⟨Z427,(R (R Z4035 u32 32) u96 96),Z427,Z427⟩,(R u57 Z1231 57),(R (R Z2143 u44 44) u58 58),Z2846⟩,⟨⟨Z619,Z4105,Z619,Z619⟩,(R (R Z1479 u89 89) u125 125),Z2340,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1741 u66 66),(R u57 Z2497 57),Z3501⟩,⟨Z1034,(R u6 Z1924 6),Z2693,Z3765⟩⟩,⟨⟨⟨Z474,Z4052,Z474,Z474⟩,Z1336,(R Z2196 u59 59),(R u128 Z2893 128)⟩,⟨⟨(R u70 Z664 70),Z4121,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1530 u96 96),Z2366,(R u128 Z3304 128)⟩,⟨(R Z894 u66 66),Z1783,Z2597,Z3574⟩,⟨(R u6 Z1073 6),(R u7 Z1974 7),Z2755,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3878,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1127 7),Z2028,Z2801⟩,⟨⟨Z528,Z4073,Z528,Z528⟩,Z1390,Z2266,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u71 Z717 71),Z4141,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1584 u96 96),Z2412,Z3372⟩,⟨Z939,Z1843,Z2653,Z3658⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4022,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1187 u8 8) u32 32),(R u57 Z2076 57),Z2833⟩,⟨⟨Z580,(R (R Z4093 u32 32) u96 96),Z580,Z580⟩,(R Z1424 u96 96),(R (R Z2323 u105 105) u125 125),(R u128 Z3097 128)⟩,⟨⟨Z778,Z4157,Z778,Z778⟩,Z1704,Z2450,Z3430⟩,⟨Z989,Z1890,Z2676,Z3722⟩⟩,⟨⟨⟨Z440,Z4039,Z440,Z440⟩,Z1272,(R u122 Z2159 122),Z2855⟩,⟨⟨(R Z628 u69 69),Z4109,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1487,Z2345,(R u128 Z3245 128)⟩,⟨Z856,Z1746,Z2511,Z3517⟩,⟨Z1041,(R u70 Z1940 70),Z2712,Z3776⟩⟩,⟨⟨⟨Z493,Z4056,Z493,Z493⟩,(R Z1348 u59 59),(R (R Z2220 u105 105) u123 123),(R u128 Z2900 128)⟩,⟨⟨(R u70 Z674 70),Z4125,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1547,Z2383,(R u128 (R Z3314 u96 96) 128)⟩,⟨Z898,(R Z1794 u67 67),(R Z2618 u59 59),Z3583⟩,⟨(R u70 Z1086 70),(R u71 Z1991 71),Z2765,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3882,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1144 71),Z2042,Z2807⟩,⟨⟨Z557,(R (R Z4077 u32 32) u96 96),Z557,Z557⟩,(R Z1400 u32 32),Z2274,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z726 71),Z4145,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u1 Z1650 1),Z2419,Z3378⟩,⟨(R Z950 u67 67),Z1849,Z2658,Z3689⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4026,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1210 u72 72) u96 96),(R u57 Z2083 57),Z2837⟩,⟨⟨(R Z601 u5 5),(R (R Z4097 u32 32) u96 96),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1450 u61 61),(R (R Z2328 u105 105) u125 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4161,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1715 u2 2),(R u128 Z2464 128),Z3441⟩,⟨Z1001,(R Z1901 u69 69),Z2680,Z3739⟩⟩,⟨⟨⟨Z450,Z4043,Z450,Z450⟩,(R Z1292 u58 58),(R u122 Z2163 122),Z2863⟩,⟨⟨(R u6 Z642 6),Z4113,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1499,Z2356,(R u128 Z3291 128)⟩,⟨(R Z868 u2 2),(R Z1768 u3 3),(R Z2562 u58 58),Z3524⟩,⟨(R Z1051 u69 69),(R u70 Z1949 70),Z2742,Z3784⟩⟩,⟨⟨⟨Z504,Z4060,Z504,Z504⟩,(R (R Z1371 u89 89) u123 123),Z2251,(R u57 Z2926 57)⟩,⟨⟨Z682,Z4129,Z682,Z682⟩,Z1553,Z2388,Z3319⟩,⟨Z911,Z1800,Z2639,Z3602⟩,⟨(R u70 Z1095 70),(R u71 Z1999 71),Z2770,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1103 70),Z2005,Z2783⟩,⟨⟨Z516,Z4065,Z516,Z516⟩,Z1377,Z2257,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u7 Z697 7),Z4134,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1575,Z2396,Z3327⟩,⟨Z926,Z1827,(R (R Z2646 u113 113) u123 123),Z3633⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4015,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1153 71),(R Z2059 u72 72),Z2813⟩,⟨⟨Z567,Z4086,Z567,Z567⟩,Z1410,(R Z2297 u61 61),(R u128 (R u122 Z3089 122) 128)⟩,⟨⟨Z735,Z4150,Z735,Z735⟩,(R u65 Z1673 65),Z2425,Z3386⟩,⟨Z974,(R Z1875 u5 5),Z2663,Z3710⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4031,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1225 57),(R (R Z2140 u44 44) u58 58),Z2843⟩,⟨⟨Z613,Z4102,Z613,Z613⟩,(R (R Z1476 u89 89) u125 125),Z2335,(R u128 Z3198 128)⟩,⟨⟨(R u65 Z821 65),Z4166,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1730,(R u57 Z2490 57),Z3472⟩,⟨(R Z1027 u5 5),(R u6 Z1920 6),Z2689,Z3760⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4049,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1316 u89 89),(R (R Z2193 u44 44) u59 59),(R Z2885 u64 64)⟩,⟨⟨(R u6 Z651 6),Z4118,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1516,Z2362,(R u128 Z3298 128)⟩,⟨Z882,Z1777,(R u122 Z2587 122),Z3566⟩,⟨(R u6 Z1063 6),(R u7 Z1967 7),(R (R Z2752 u113 113) u125 125),Z3803⟩⟩⟩,⟨⟨⟨⟨Z161,Z3875,Z161,Z161⟩,(R u7 Z1122 7),Z2022,Z2791⟩,⟨⟨(R Z525 u67 67),Z4069,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1384,Z2261,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u7 Z704 7),Z4138,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1581 u96 96),Z2409,Z3335⟩,⟨Z933,Z1833,Z2650,Z3651⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4019 u32 32) u96 96),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1170,(R u57 Z2070 57),Z2823⟩,⟨⟨Z577,(R (R Z4090 u32 32) u96 96),Z577,Z577⟩,Z1417,Z2306,(R u122 Z3093 122)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4154,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1696,Z2433,Z3413⟩,⟨Z980,Z1884,Z2667,Z3718⟩⟩,⟨⟨⟨Z431,Z4036,Z431,Z431⟩,(R u57 Z1232 57),Z2154,Z2847⟩,⟨⟨Z622,Z4106,Z622,Z622⟩,(R (R Z1480 u89 89) u125 125),Z2341,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z845,(R Z1742 u66 66),(R u57 Z2499 57),Z3509⟩,⟨Z1035,(R u6 Z1925 6),Z2699,Z3767⟩⟩,⟨⟨⟨Z484,Z4053,Z484,Z484⟩,(R Z1344 u59 59),Z2214,(R u128 Z2894 128)⟩,⟨⟨(R u70 Z667 70),Z4122,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1531 u96 96),Z2368,(R u128 Z3307 128)⟩,⟨(R Z895 u66 66),Z1784,Z2600,Z3575⟩,⟨(R u6 Z1074 6),(R u7 Z1976 7),Z2758,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3879,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1130 7),(R Z2033 u8 8),Z2804⟩,⟨⟨(R Z552 u44 44),Z4074,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1391,Z2267,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u71 Z720 71),Z4142,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1585 u96 96),Z2413,Z3373⟩,⟨Z942,Z1846,Z2654,Z3661⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4023,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1193,(R u57 Z2078 57),Z2834⟩,⟨⟨Z590,(R (R Z4094 u32 32) u96 96),Z590,Z590⟩,(R Z1427 u96 96),(R Z2324 u105 105),Z3158⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4158,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1705,(R (R Z2456 u44 44) u64 64),Z3433⟩,⟨Z994,Z1892,Z2677,Z3733⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4040,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1274,(R u122 Z2160 122),Z2856⟩,⟨⟨Z633,Z4110,Z633,Z633⟩,Z1488,Z2346,(R u128 Z3246 128)⟩,⟨Z858,Z1754,Z2541,Z3519⟩,⟨Z1043,(R u70 Z1941 70),Z2713,Z3778⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4057,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1354,(R Z2221 u123 123),(R u128 Z2903 128)⟩,⟨⟨(R u70 Z676 70),Z4126,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1549,Z2384,(R u128 (R Z3316 u96 96) 128)⟩,⟨Z902,(R Z1795 u67 67),(R Z2619 u59 59),Z3589⟩,⟨(R u70 Z1089 70),(R u71 Z1993 71),Z2766,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3883,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1146 71),Z2043,Z2808⟩,⟨⟨Z558,Z4078,Z558,Z558⟩,Z1403,Z2275,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z727 71),Z4146,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u1 Z1653 1),Z2420,Z3380⟩,⟨Z951,Z1850,Z2659,Z3690⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4027,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1213 u72 72) u96 96),Z2117,Z2838⟩,⟨⟨(R Z602 u5 5),(R (R Z4098 u32 32) u96 96),(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1451 u61 61),Z2329,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u1 Z800 1),Z4162,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1716 u2 2),(R u128 Z2469 128),Z3443⟩,⟨Z1002,(R Z1904 u69 69),Z2681,Z3746⟩⟩,⟨⟨⟨Z451,Z4044,Z451,Z451⟩,(R Z1293 u58 58),(R Z2165 u105 105),(R Z2880 u64 64)⟩,⟨⟨(R u6 Z644 6),Z4114,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1500,Z2357,(R u128 Z3292 128)⟩,⟨Z872,(R Z1769 u3 3),(R Z2563 u58 58),Z3545⟩,⟨(R Z1053 u69 69),(R u70 Z1950 70),(R (R Z2747 u113 113) u125 125),Z3786⟩⟩,⟨⟨⟨Z506,Z4061,Z506,Z506⟩,(R (R Z1372 u89 89) u123 123),Z2253,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z688 7),Z4130,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1555 u32 32),Z2389,Z3320⟩,⟨Z913,Z1812,(R (R Z2641 u113 113) u123 123),Z3610⟩,⟨(R u70 Z1097 70),(R u71 Z2000 71),Z2771,Z3839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457314 ok2457314)
